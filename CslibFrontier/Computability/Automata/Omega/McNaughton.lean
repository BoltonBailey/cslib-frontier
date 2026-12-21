/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DA.ToNA
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Languages.OmegaRegularLanguage
import Cslib.Computability.Automata.DA.Buchi
import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
import CslibFrontier.Computability.Automata.Omega.Konig
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# McNaughton's Theorem and Safra's Determinization of Büchi Automata

Formalizes Safra's tree determinization construction [Safra1988] and proves McNaughton's theorem
[McNaughton1966] (see also [Thomas1990], [Thomas1997]) over arbitrary alphabets `Symbol : Type*`
(without finiteness or nonemptiness assumptions on `Symbol`), resolving the `proof_wanted`
statement `Cslib.ωLanguage.IsRegular.iff_da_muller` in upstream CSLib.

## Main definitions

* `Cslib.Automata.DA.Muller.toNAMuller`: view a deterministic Muller automaton as a
  nondeterministic Muller automaton.
* `Cslib.Automata.DA.Muller.compl`: complement a deterministic Muller automaton by complementing
  its acceptance family.
* `Cslib.Automata.DA.Rabin.toMuller`: convert a deterministic Rabin automaton into an equivalent
  deterministic Muller automaton on the same state space.
* `Cslib.Automata.DA.Buchi.toMuller`: convert a deterministic Büchi automaton into an equivalent
  deterministic Muller automaton on the same state space.

## Main results

* `Cslib.Automata.DA.Muller.toNAMuller_language_eq`, `Cslib.Automata.DA.Muller.compl_language_eq`,
  `Cslib.Automata.DA.Rabin.toMuller_language_eq`, `Cslib.Automata.DA.Buchi.toMuller_language_eq`:
  language preservation for deterministic acceptance conversions and Muller complementation.
* `Cslib.ωLanguage.IsRegular.iff_da_rabin`: **Safra's determinization theorem** — an ω-language is
  ω-regular iff it is accepted by a finite-state deterministic Rabin automaton [Safra1988],
  [Thomas1990], [Thomas1997].
* `Cslib.ωLanguage.IsRegular.iff_da_muller`: **McNaughton's theorem** — an ω-language is ω-regular
  iff it is accepted by a finite-state deterministic Muller automaton [McNaughton1966], [Safra1988],
  [Thomas1990], [Thomas1997].
* `Cslib.ωLanguage.IsRegular.iff_fin_iSup_omegaLim_inf_compl`: Boolean-of-`G_δ` normal form — an
  ω-language is ω-regular iff it is a finite union of intersections `Lᵢ↗ω ⊓ (Mᵢ↗ω)ᶜ` of regular
  ω-limits and complements of regular ω-limits [McNaughton1966], [Thomas1990], [Thomas1997].

## References

* [R. McNaughton, *Testing and generating infinite sequences by a finite automaton*][McNaughton1966]
* [S. Safra, *On the Complexity of ω-Automata*][Safra1988]
* [W. Thomas, *Automata on Infinite Objects*][Thomas1990]
* [W. Thomas, *Languages, Automata, and Logic*][Thomas1997]
-/

public section

open Filter Set Finset

namespace Cslib.Automata.DA

open ωSequence ωLanguage ωAcceptor

variable {State Symbol : Type*}

namespace Muller

/-- View a deterministic Muller automaton as a nondeterministic Muller automaton. -/
@[expose] def toNAMuller (a : DA.Muller State Symbol) : NA.Muller State Symbol :=
  { a.toNA with accept := a.accept }

/-- `a.toNAMuller` accepts the exact ω-language of `a`. -/
@[simp] theorem toNAMuller_language_eq (a : DA.Muller State Symbol) :
    language a.toNAMuller = language a :=
  ωLanguage.mem_ext fun _ => by
    simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, toNAMuller, DA.toNA_run,
      eq_comm (a := a.run _), exists_eq_left]

/-- Complement a deterministic Muller automaton by complementing its acceptance table. -/
@[expose] def compl (a : DA.Muller State Symbol) : DA.Muller State Symbol :=
  { a.toDA with accept := a.acceptᶜ }

/-- `a.compl` accepts the exact complement of `language a`. -/
@[simp] theorem compl_language_eq (a : DA.Muller State Symbol) :
    language a.compl = (language a)ᶜ :=
  ωLanguage.mem_ext fun _ => Iff.rfl

end Muller

namespace Rabin

/-- Convert a deterministic Rabin automaton into a deterministic Muller automaton on the same
state space. -/
@[expose] def toMuller (a : DA.Rabin State Symbol) : DA.Muller State Symbol :=
  { a.toDA with
    accept := {S | ∃ p ∈ a.pairs, (S ∩ p.1).Nonempty ∧ Disjoint S p.2} }

/-- Over a finite state space, `a.toMuller` accepts the exact ω-language of `a`. -/
@[simp] theorem toMuller_language_eq [Finite State] (a : DA.Rabin State Symbol) :
    language a.toMuller = language a :=
  ωLanguage.mem_ext fun _ => by
    simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, toMuller, Set.mem_ofPred_eq,
      ← Filter.not_frequently, frequently_mem_iff_infOcc_inter,
      Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]

end Rabin

namespace Buchi

/-- Convert a deterministic Büchi automaton into a deterministic Muller automaton on the same
state space. -/
@[expose] def toMuller (a : DA.Buchi State Symbol) : DA.Muller State Symbol :=
  { a.toDA with accept := {S | (S ∩ a.accept).Nonempty} }

/-- Over a finite state space, `a.toMuller` accepts the exact ω-language of `a`. -/
@[simp] theorem toMuller_language_eq [Finite State] (a : DA.Buchi State Symbol) :
    language a.toMuller = language a :=
  ωLanguage.mem_ext fun xs => (frequently_mem_iff_infOcc_inter (a.run xs) a.accept).symm

end Buchi

end Cslib.Automata.DA

/-! ### Safra's determinization construction (`NA.Buchi → DA.Rabin`) -/

namespace Cslib.Automata.Omega.Safra

open ωSequence ωLanguage ωAcceptor

section SafraTree

/-- Safra tree state for an `n`-state nondeterministic Büchi automaton, using node names in
`Fin (2 * n)` and an explicit duplicate-free creation order `order`. -/
private structure SafraTree (n : ℕ) where
  label : Fin (2 * n) → Finset (Fin n)
  parent : Fin (2 * n) → Option (Fin (2 * n))
  order : List (Fin (2 * n))
  nodup : order.Nodup
  marked : Finset (Fin (2 * n))

private theorem finite_safraTree (n : ℕ) : Finite (SafraTree n) := by
  refine Finite.of_injective (fun T : SafraTree n =>
    (T.label, T.parent, fun i : Fin (2 * n) => T.order[i.val]?, T.marked)) ?_
  rintro ⟨l₁, p₁, o₁, nd₁, m₁⟩ ⟨l₂, p₂, o₂, nd₂, m₂⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, ho, rfl⟩ := h
  have ho_eq : o₁ = o₂ := List.ext_getElem? fun k =>
    if hk : k < 2 * n then congrFun ho ⟨k, hk⟩
    else by
      have h1 : o₁.length ≤ 2 * n := by simpa only [Fintype.card_fin] using nd₁.length_le_card
      have h2 : o₂.length ≤ 2 * n := by simpa only [Fintype.card_fin] using nd₂.length_le_card
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst ho_eq
  rfl

/-- Well-formedness invariant preserved by every Safra transition. -/
private structure WellFormed {n : ℕ} (T : SafraTree n) : Prop where
  active_iff : ∀ v, v ∈ T.order ↔ (T.label v).Nonempty
  parent_inactive : ∀ v, v ∉ T.order → T.parent v = none
  parent_lt : ∀ v p, T.parent v = some p → p ∈ T.order ∧ T.order.idxOf p < T.order.idxOf v
  label_subset_parent : ∀ v p, T.parent v = some p → T.label v ⊆ T.label p
  disjoint_siblings : ∀ u v p, u ≠ v → T.parent u = some p → T.parent v = some p →
    Disjoint (T.label u) (T.label v)
  root_unique : ∀ u v, u ∈ T.order → v ∈ T.order →
    T.parent u = none → T.parent v = none → u = v
  strict_children : ∀ v ∈ T.order, ∃ q ∈ T.label v, ∀ c, T.parent c = some v → q ∉ T.label c

private theorem order_length_le {n : ℕ} {T : SafraTree n} (hT : WellFormed T) :
    T.order.length ≤ n := by
  classical
  choose priv hpriv_mem hpriv_out using
    fun v : {x // x ∈ T.order} => hT.strict_children v.val v.property
  have hinj : Function.Injective priv := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
    by_contra hne
    have huv : u ≠ v := fun h => hne (Subtype.ext h)
    set q := priv ⟨u, hu⟩
    let S : Finset (Fin (2 * n)) := T.order.toFinset.filter (q ∈ T.label ·)
    let R : Finset (Fin (2 * n)) := S.filter (T.parent · = none)
    have hmemS {x} : x ∈ S ↔ x ∈ T.order ∧ q ∈ T.label x := by
      simp only [S, Finset.mem_filter, List.mem_toFinset]
    have hmemR {x} : x ∈ R ↔ x ∈ S ∧ T.parent x = none := by simp only [R, Finset.mem_filter]
    have huS : u ∈ S := hmemS.mpr ⟨hu, hpriv_mem ⟨u, hu⟩⟩
    have hvS : v ∈ S := hmemS.mpr ⟨hv, heq ▸ hpriv_mem ⟨v, hv⟩⟩
    have hR : R.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      hT.root_unique a b (hmemS.mp (hmemR.mp ha).1).1 (hmemS.mp (hmemR.mp hb).1).1
        (hmemR.mp ha).2 (hmemR.mp hb).2
    have hle : (S \ R).card ≤ (((S.erase u).erase v).image some).card :=
      Finset.card_le_card_of_injOn T.parent
        (fun x hx => by
          obtain ⟨hxS, hxR⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp fun h => hxR (hmemR.mpr ⟨hxS, h⟩)
          have hxl := (hmemS.mp hxS).2
          exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr
            ⟨fun h => hpriv_out ⟨v, hv⟩ x (h ▸ hp) (heq.symm ▸ hxl), Finset.mem_erase.mpr
              ⟨fun h => hpriv_out ⟨u, hu⟩ x (h ▸ hp) hxl,
                hmemS.mpr ⟨(hT.parent_lt x p hp).1, hT.label_subset_parent x p hp hxl⟩⟩⟩, hp.symm⟩)
        (fun x hx y hy hxy => by
          obtain ⟨hxS, hxR⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp fun h => hxR (hmemR.mpr ⟨hxS, h⟩)
          exact by_contra fun hxy' => Finset.disjoint_left.mp
            (hT.disjoint_siblings x y p hxy' hp (hxy.symm.trans hp))
            (hmemS.mp hxS).2 (hmemS.mp (Finset.mem_sdiff.mp hy).1).2)
    have := hle.trans Finset.card_image_le
    have := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvS⟩)
    have := Finset.card_erase_of_mem huS
    have := Finset.le_card_sdiff R S
    have := Finset.one_lt_card.mpr ⟨u, huS, v, hvS, huv⟩
    omega
  have hcard : Fintype.card {x // x ∈ T.order} ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective priv hinj
  rwa [← List.toFinset_card_of_nodup T.nodup, ← Fintype.card_coe,
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset)]

/-! #### Initial tree and single-step Safra transition -/

section Transition

variable {n : ℕ} {Symbol : Type*} (A : NA.Buchi (Fin n) Symbol)

/-- One-step NBA image of a subset of states on letter `a`. -/
private noncomputable def post (S : Finset (Fin n)) (a : Symbol) : Finset (Fin n) :=
  letI := Classical.decPred fun q' : Fin n => ∃ q ∈ S, A.Tr q a q'
  Finset.univ.filter fun q' => ∃ q ∈ S, A.Tr q a q'

private theorem mem_post {S : Finset (Fin n)} {a : Symbol} {q' : Fin n} :
    q' ∈ post A S a ↔ ∃ q ∈ S, A.Tr q a q' := by
  simp only [post, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Accepting states of `A` as a `Finset`. -/
private noncomputable def accSet : Finset (Fin n) :=
  letI := Classical.decPred (· ∈ A.accept)
  Finset.univ.filter (· ∈ A.accept)

private theorem mem_accSet {q : Fin n} : q ∈ accSet A ↔ q ∈ A.accept := by
  simp only [accSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Initial Safra tree for `A` (requires `0 < n` to name the root node `⟨0, _⟩`). -/
private noncomputable def initTree (hn : 0 < n) : SafraTree n :=
  letI := Classical.decPred (· ∈ A.start)
  let initS : Finset (Fin n) := Finset.univ.filter (· ∈ A.start)
  let r₀ : Fin (2 * n) := ⟨0, by omega⟩
  if initS.Nonempty then
    { label := fun v => if v = r₀ then initS else ∅
      parent := fun _ => none
      order := [r₀]
      nodup := List.nodup_singleton r₀
      marked := ∅ }
  else
    { label := fun _ => ∅
      parent := fun _ => none
      order := []
      nodup := List.nodup_nil
      marked := ∅ }

private theorem wellFormed_initTree (hn : 0 < n) : WellFormed (initTree A hn) := by
  classical
  dsimp only [initTree]
  split_ifs with hne
  · refine ⟨fun v => ?_, fun _ _ => rfl, fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ _ _ h _ => (by cases h),
      fun _ _ hu hv _ _ => (List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm,
      fun _ hv => hne.imp fun q hq =>
        ⟨by simpa only [List.mem_singleton.mp hv, ↓reduceIte] using hq, fun _ h => (by cases h)⟩⟩
    rw [List.mem_singleton]
    exact ⟨fun h => by simpa only [h, ↓reduceIte] using hne,
      fun h => by_contra fun hne' => by
        simp only [hne', ↓reduceIte, Finset.not_nonempty_empty] at h⟩
  · exact ⟨fun _ => by simp only [List.not_mem_nil, Finset.not_nonempty_empty],
      fun _ _ => rfl, fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ _ _ h _ => (by cases h), fun _ _ hu => (List.not_mem_nil hu).elim,
      fun _ hv => (List.not_mem_nil hv).elim⟩

/-- Intermediate stage after Substeps 1–2 (advance labels and spawn accepting children). -/
private structure SpawnData (n : ℕ) where
  ord₂ : List (Fin (2 * n))
  par₂ : Fin (2 * n) → Option (Fin (2 * n))
  L₂ : Fin (2 * n) → Finset (Fin n)

private noncomputable def mkSpawn (T : SafraTree n) (a : Symbol) : SpawnData n :=
  let free : List (Fin (2 * n)) := (List.finRange (2 * n)).filter fun v => decide (v ∉ T.order)
  { ord₂ := T.order ++ free.take T.order.length
    par₂ := fun u =>
      if u ∈ T.order then T.parent u else T.order[free.idxOf u]?
    L₂ := fun u =>
      if u ∈ T.order then post A (T.label u) a
      else match T.order[free.idxOf u]? with
        | some v => post A (T.label v) a ∩ accSet A
        | none => ∅ }

/-- Substep 3: top-down horizontal deduplication along `ord₂`. -/
private noncomputable def dedupLabels (S : SpawnData n) (v : Fin (2 * n)) : Finset (Fin n) :=
  if v ∉ S.ord₂ then ∅
  else match S.par₂ v with
    | none => S.L₂ v
    | some p =>
      if S.ord₂.idxOf p < S.ord₂.idxOf v then
        letI := Classical.decPred fun q : Fin n =>
          ∃ u ∈ S.ord₂, S.par₂ u = some p ∧ S.ord₂.idxOf u < S.ord₂.idxOf v ∧ q ∈ S.L₂ u
        (S.L₂ v ∩ dedupLabels S p) \ Finset.univ.filter fun q =>
          ∃ u ∈ S.ord₂, S.par₂ u = some p ∧ S.ord₂.idxOf u < S.ord₂.idxOf v ∧ q ∈ S.L₂ u
      else ∅
termination_by S.ord₂.idxOf v

/-- Substep 4–5: green test and strict-ancestor pruning along `ord₂`. -/
private noncomputable def isGreenNode (S : SpawnData n) (L₃ : Fin (2 * n) → Finset (Fin n))
    (v : Fin (2 * n)) : Bool :=
  letI := Classical.dec ((L₃ v).Nonempty ∧ ∀ q ∈ L₃ v, ∃ c ∈ S.ord₂, S.par₂ c = some v ∧ q ∈ L₃ c)
  decide ((L₃ v).Nonempty ∧ ∀ q ∈ L₃ v, ∃ c ∈ S.ord₂, S.par₂ c = some v ∧ q ∈ L₃ c)

private noncomputable def prunedNodes (S : SpawnData n) (L₃ : Fin (2 * n) → Finset (Fin n))
    (v : Fin (2 * n)) : Bool :=
  match S.par₂ v with
  | none => false
  | some p =>
    if S.ord₂.idxOf p < S.ord₂.idxOf v then
      isGreenNode S L₃ p || prunedNodes S L₃ p
    else false
termination_by S.ord₂.idxOf v

private noncomputable def survivesNode (S : SpawnData n) (v : Fin (2 * n)) : Bool :=
  decide (dedupLabels S v).Nonempty && !prunedNodes S (dedupLabels S) v

private theorem spawn_ord₂_nodup (T : SafraTree n) (a : Symbol) :
    (mkSpawn A T a).ord₂.Nodup := by
  refine List.nodup_append.mpr ⟨T.nodup, ((List.nodup_finRange _).filter _).take,
    fun u hu v hv heq => ?_⟩
  have hmem := List.mem_of_mem_take hv
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
  exact hmem (heq ▸ hu)

/-- Single transition step of Safra's deterministic automaton. -/
private noncomputable def safraStep (T : SafraTree n) (a : Symbol) : SafraTree n :=
  let S := mkSpawn A T a
  { label := fun v => if survivesNode S v then dedupLabels S v else ∅
    parent := fun v => if survivesNode S v then S.par₂ v else none
    order := S.ord₂.filter (survivesNode S)
    nodup := (spawn_ord₂_nodup A T a).filter (survivesNode S)
    marked := Finset.univ.filter fun v => survivesNode S v && isGreenNode S (dedupLabels S) v }

/-! #### Structural properties of `mkSpawn`, `dedupLabels`, `prunedNodes`, and `safraStep` -/

private theorem spawn_parent_lt {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    {u p : Fin (2 * n)} (hpar : (mkSpawn A T a).par₂ u = some p) :
    p ∈ (mkSpawn A T a).ord₂ ∧
      (mkSpawn A T a).ord₂.idxOf p < (mkSpawn A T a).ord₂.idxOf u := by
  dsimp only [mkSpawn] at hpar ⊢
  by_cases huo : u ∈ T.order
  · simp only [huo, ↓reduceIte] at hpar
    obtain ⟨hp_mem, hp_lt⟩ := hT.parent_lt u p hpar
    rw [List.idxOf_append_of_mem hp_mem, List.idxOf_append_of_mem huo]
    exact ⟨List.mem_append_left _ hp_mem, hp_lt⟩
  · simp only [huo, ↓reduceIte] at hpar
    have hp_mem : p ∈ T.order := List.mem_of_getElem? hpar
    rw [List.idxOf_append_of_mem hp_mem, List.idxOf_append_of_notMem huo]
    exact ⟨List.mem_append_left _ hp_mem,
      lt_of_lt_of_le (List.idxOf_lt_length_of_mem hp_mem) (Nat.le_add_right _ _)⟩

private theorem mem_dedup_some {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    {v p : Fin (2 * n)} (hv : v ∈ (mkSpawn A T a).ord₂)
    (hpar : (mkSpawn A T a).par₂ v = some p) {q : Fin n} :
    q ∈ dedupLabels (mkSpawn A T a) v ↔
      q ∈ (mkSpawn A T a).L₂ v ∧ q ∈ dedupLabels (mkSpawn A T a) p ∧
      ∀ u ∈ (mkSpawn A T a).ord₂, (mkSpawn A T a).par₂ u = some p →
        (mkSpawn A T a).ord₂.idxOf u < (mkSpawn A T a).ord₂.idxOf v →
        q ∉ (mkSpawn A T a).L₂ u := by
  rw [dedupLabels]
  simp only [hv, not_true_eq_false, ↓reduceIte, hpar, (spawn_parent_lt A hT a hpar).2,
    Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    not_exists, not_and, and_assoc]

private theorem dedup_subset_L₂ (S : SpawnData n) (v : Fin (2 * n)) :
    dedupLabels S v ⊆ S.L₂ v := by
  rw [dedupLabels]
  split_ifs
  · cases S.par₂ v with
    | none => exact Finset.Subset.refl _
    | some p =>
      dsimp only
      split_ifs
      · exact Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_left
      · exact Finset.empty_subset _
  · exact Finset.empty_subset _

private theorem pruned_apply_some {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    {v p : Fin (2 * n)} (hpar : (mkSpawn A T a).par₂ v = some p) :
    prunedNodes (mkSpawn A T a) (dedupLabels (mkSpawn A T a)) v =
      (isGreenNode (mkSpawn A T a) (dedupLabels (mkSpawn A T a)) p ||
       prunedNodes (mkSpawn A T a) (dedupLabels (mkSpawn A T a)) p) := by
  rw [prunedNodes, hpar]
  simp only [(spawn_parent_lt A hT a hpar).2, ↓reduceIte]

private theorem survivesNode_mem_ord₂ (S : SpawnData n) {v : Fin (2 * n)}
    (hv : survivesNode S v = true) : v ∈ S.ord₂ := by
  by_contra hnot
  have hne : (dedupLabels S v).Nonempty := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  rw [dedupLabels] at hne
  simp only [hnot, not_false_eq_true, ↓reduceIte, Finset.not_nonempty_empty] at hne

private theorem survivesNode_parent {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    {v p : Fin (2 * n)} (hv : survivesNode (mkSpawn A T a) v = true)
    (hpar : (mkSpawn A T a).par₂ v = some p) :
    survivesNode (mkSpawn A T a) p = true ∧
      isGreenNode (mkSpawn A T a) (dedupLabels (mkSpawn A T a)) p = false := by
  set S := mkSpawn A T a
  have hv_mem := survivesNode_mem_ord₂ S hv
  have hv_ne : (dedupLabels S v).Nonempty := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  have hv_np : prunedNodes S (dedupLabels S) v = false := by
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp hv).2
  rw [pruned_apply_some A hT a hpar, Bool.or_eq_false_iff] at hv_np
  obtain ⟨q, hq⟩ := hv_ne
  have hp_ne : (dedupLabels S p).Nonempty := ⟨q, ((mem_dedup_some A hT a hv_mem hpar).mp hq).2.1⟩
  exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hp_ne, by rw [hv_np.2]; rfl⟩, hv_np.1⟩

private theorem safraStep_order_idxOf (T : SafraTree n) (a : Symbol) {u : Fin (2 * n)}
    (hu : survivesNode (mkSpawn A T a) u = true) :
    (safraStep A T a).order.idxOf u ≤ (mkSpawn A T a).ord₂.idxOf u ∧
    ∀ v, (mkSpawn A T a).ord₂.idxOf u < (mkSpawn A T a).ord₂.idxOf v →
      (safraStep A T a).order.idxOf u < (safraStep A T a).order.idxOf v := by
  let p := survivesNode (mkSpawn A T a)
  suffices ∀ l : List (Fin (2 * n)),
      (l.filter p).idxOf u ≤ l.idxOf u ∧
      ∀ v, l.idxOf u < l.idxOf v → (l.filter p).idxOf u < (l.filter p).idxOf v from
    this (mkSpawn A T a).ord₂
  intro l
  induction l with
  | nil => exact ⟨le_rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | cons x tl ih =>
    have : p u = true := hu
    grind

private theorem wellFormed_safraStep {T : SafraTree n} (hT : WellFormed T) (a : Symbol) :
    WellFormed (safraStep A T a) := by
  refine ⟨fun v => ?_, fun v hv => ?_, fun v p hpar => ?_, fun v p hpar => ?_,
    fun u v p huv hpu hpv => ?_, fun u v hu hv hpu hpv => ?_, fun v hv => ?_⟩
  all_goals dsimp only [safraStep] at *
  all_goals set S := mkSpawn A T a
  · simp only [List.mem_filter]
    by_cases hsv : survivesNode S v = true
    · simp only [hsv, survivesNode_mem_ord₂ S hsv, and_self, ↓reduceIte, true_iff]
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hsv).1
    · simp only [Bool.eq_false_iff.mpr hsv, Bool.false_eq_true, and_false, ↓reduceIte,
        Finset.not_nonempty_empty]
  · simp only [Bool.eq_false_iff.mpr fun h =>
        hv (List.mem_filter.mpr ⟨survivesNode_mem_ord₂ S h, h⟩),
      Bool.false_eq_true, ↓reduceIte]
  · split_ifs at hpar with hsv
    obtain ⟨hp_mem, hp_lt⟩ := spawn_parent_lt A hT a hpar
    have hp_surv : survivesNode S p = true := (survivesNode_parent A hT a hsv hpar).1
    exact ⟨List.mem_filter.mpr ⟨hp_mem, hp_surv⟩, (safraStep_order_idxOf A T a hp_surv).2 v hp_lt⟩
  · split_ifs at hpar with hsv
    have hp_surv : survivesNode S p = true := (survivesNode_parent A hT a hsv hpar).1
    simp only [hsv, hp_surv, ↓reduceIte]
    exact fun _ hq => ((mem_dedup_some A hT a (survivesNode_mem_ord₂ S hsv) hpar).mp hq).2.1
  · split_ifs at hpu with hsu
    split_ifs at hpv with hsv
    simp only [hsu, hsv, ↓reduceIte, Finset.disjoint_left]
    have hu_mem := survivesNode_mem_ord₂ S hsu
    have hv_mem := survivesNode_mem_ord₂ S hsv
    intro q hqu hqv
    rcases lt_or_gt_of_ne (mt (List.idxOf_inj hu_mem).mp huv) with hlt | hgt
    · exact ((mem_dedup_some A hT a hv_mem hpv).mp hqv).2.2 u hu_mem hpu hlt
        (dedup_subset_L₂ S u hqu)
    · exact ((mem_dedup_some A hT a hu_mem hpu).mp hqu).2.2 v hv_mem hpv hgt
        (dedup_subset_L₂ S v hqv)
  · simp only [List.mem_filter] at hu hv
    simp only [hu.2, hv.2, ↓reduceIte] at hpu hpv
    have hold {w} (hw : w ∈ S.ord₂) (hpw : S.par₂ w = none) : w ∈ T.order ∧ T.parent w = none := by
      by_cases hwo : w ∈ T.order
      · exact ⟨hwo, by simpa only [S, mkSpawn, hwo, ↓reduceIte] using hpw⟩
      · have hwt := (List.mem_append.mp hw).resolve_left hwo
        have hlt := (List.mem_take_iff_idxOf_lt (List.mem_of_mem_take hwt)).mp hwt
        simp only [S, mkSpawn, hwo, ↓reduceIte, List.getElem?_eq_getElem hlt] at hpw
        cases hpw
    exact hT.root_unique u v (hold hu.1 hpu).1 (hold hv.1 hpv).1 (hold hu.1 hpu).2 (hold hv.1 hpv).2
  · simp only [List.mem_filter] at hv
    have hv_ne : (dedupLabels S v).Nonempty := of_decide_eq_true (Bool.and_eq_true_iff.mp hv.2).1
    by_cases hgr : isGreenNode S (dedupLabels S) v = true
    · obtain ⟨q, hq⟩ := hv_ne
      refine ⟨q, by simpa only [hv.2, ↓reduceIte] using hq, fun c hcpar => ?_⟩
      split_ifs at hcpar with hsc
      exact absurd (survivesNode_parent A hT a hsc hcpar).2 (Bool.ne_false_iff.mpr hgr)
    · simp only [isGreenNode, decide_eq_true_eq, not_and, not_forall, not_exists] at hgr
      obtain ⟨q, hq, hnoc⟩ := hgr hv_ne
      refine ⟨q, by simpa only [hv.2, ↓reduceIte] using hq, fun c hcpar => ?_⟩
      split_ifs at hcpar with hsc
      simpa only [hsc, ↓reduceIte] using hnoc c (survivesNode_mem_ord₂ S hsc) hcpar

/-- Safra's deterministic Rabin automaton for an `n`-state NBA `A` (`n > 0`). -/
private noncomputable def safraRabin (hn : 0 < n) : DA.Rabin (SafraTree n) Symbol where
  tr := safraStep A
  start := initTree A hn
  pairs := Set.range fun v : Fin (2 * n) =>
    ({T : SafraTree n | v ∈ T.marked}, {T : SafraTree n | v ∉ T.order})

private theorem safraRabin_wellFormed (hn : 0 < n) (xs : ωSequence Symbol) (t : ℕ) :
    WellFormed ((safraRabin A hn).run xs t) := by
  induction t with
  | zero => exact wellFormed_initTree A hn
  | succ t ih => exact wellFormed_safraStep A ih (xs t)

/-! #### Soundness of Safra's construction (`language (safraRabin A hn) ≤ language A`) -/

private theorem label_reachable_from_start (hn : 0 < n) (xs : ωSequence Symbol) :
    ∀ t : ℕ, ∀ u : Fin (2 * n), ∀ q ∈ ((safraRabin A hn).run xs t).label u,
      ∃ q₀ ∈ A.start, HasRunSeg A xs 0 t q₀ q := fun t => by
  induction t with
  | zero =>
    intro u q hq
    simp only [DA.run_zero, safraRabin, initTree] at hq
    split_ifs at hq
    · dsimp only at hq
      split_ifs at hq
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨q, hq, hasRunSeg_refl A xs 0 q⟩
      · exact (Finset.notMem_empty _ hq).elim
    · exact (Finset.notMem_empty _ hq).elim
  | succ t ih =>
    intro u q' hq'
    set T := (safraRabin A hn).run xs t
    rw [DA.run_succ] at hq'
    simp only [safraRabin, safraStep] at hq'
    split_ifs at hq' with hsu
    · have hL₂ := dedup_subset_L₂ (mkSpawn A T (xs t)) u hq'
      dsimp only [mkSpawn] at hL₂
      split_ifs at hL₂
      · obtain ⟨q, hq, htr⟩ := (mem_post A).mp hL₂
        exact (ih u q hq).imp fun _ ⟨h1, h2⟩ => ⟨h1, hasRunSeg_step (Nat.zero_le t) h2 htr⟩
      · cases hget :
            T.order[((List.finRange (2 * n)).filter fun v => decide (v ∉ T.order)).idxOf u]? with
        | none => simp only [hget, Finset.notMem_empty] at hL₂
        | some p =>
          rw [hget] at hL₂
          obtain ⟨q, hq, htr⟩ := (mem_post A).mp (Finset.mem_inter.mp hL₂).1
          exact (ih p q hq).imp fun _ ⟨h1, h2⟩ => ⟨h1, hasRunSeg_step (Nat.zero_le t) h2 htr⟩
    · exact (Finset.notMem_empty _ hq').elim

private theorem label_reachable_between (hn : 0 < n) (xs : ωSequence Symbol)
    {v : Fin (2 * n)} {K t₁ : ℕ} (hK : K ≤ t₁)
    (hact : ∀ s ≥ K, v ∈ ((safraRabin A hn).run xs s).order) :
    ∀ t ≥ t₁, ∀ q' ∈ ((safraRabin A hn).run xs t).label v,
      ∃ q ∈ ((safraRabin A hn).run xs t₁).label v, HasRunSeg A xs t₁ t q q' := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun q' hq' => ⟨q', hq', hasRunSeg_refl A xs t₁ q'⟩
  | succ t ht ih =>
    intro q' hq'
    rw [DA.run_succ] at hq'
    simp only [safraRabin, safraStep] at hq'
    split_ifs at hq' with hsv
    · have hL₂ := dedup_subset_L₂ (mkSpawn A ((safraRabin A hn).run xs t) (xs t)) v hq'
      simp only [mkSpawn, hact t (le_trans hK ht), ↓reduceIte, mem_post] at hL₂
      obtain ⟨q'', hq'', htr⟩ := hL₂
      obtain ⟨q, hq, hseg⟩ := ih q'' hq''
      exact ⟨q, hq, hasRunSeg_step ht hseg htr⟩
    · exact (Finset.notMem_empty q' hq').elim

private theorem marked_step_hasAccSeg (hn : 0 < n) (xs : ωSequence Symbol)
    {v : Fin (2 * n)} {K t₁ t₂ : ℕ} (hK : K ≤ t₁) (ht12 : t₁ < t₂)
    (hact : ∀ s ≥ K, v ∈ ((safraRabin A hn).run xs s).order)
    (hm₁ : v ∈ ((safraRabin A hn).run xs t₁).marked)
    (hm₂ : v ∈ ((safraRabin A hn).run xs t₂).marked) :
    ∀ q' ∈ ((safraRabin A hn).run xs t₂).label v,
      ∃ q ∈ ((safraRabin A hn).run xs t₁).label v, HasAccSeg A xs t₁ t₂ q q' := by
  let Good (t : ℕ) (q' : Fin n) : Prop :=
    ∃ q ∈ ((safraRabin A hn).run xs t₁).label v, HasAccSeg A xs t₁ t q q'
  have hstep_L₃ {t : ℕ} (ht : t₁ ≤ t)
      (ih : ∀ c, ((safraRabin A hn).run xs t).parent c = some v →
        ∀ q' ∈ ((safraRabin A hn).run xs t).label c, Good t q')
      {c} (hcpar : (mkSpawn A ((safraRabin A hn).run xs t) (xs t)).par₂ c = some v)
      {q'} (hq' : q' ∈ dedupLabels (mkSpawn A ((safraRabin A hn).run xs t) (xs t)) c) :
      Good (t + 1) q' := by
    set T := (safraRabin A hn).run xs t
    have hL₂ := dedup_subset_L₂ (mkSpawn A T (xs t)) c hq'
    by_cases hco : c ∈ T.order
    · simp only [mkSpawn, hco, ↓reduceIte, mem_post] at hcpar hL₂
      obtain ⟨q'', hq'', htr⟩ := hL₂
      exact (ih c hcpar q'' hq'').imp fun _ ⟨h1, h2⟩ => ⟨h1, hasAccSeg_step h2 htr⟩
    · simp only [mkSpawn, hco, ↓reduceIte] at hcpar hL₂
      simp only [hcpar, Finset.mem_inter, mem_post, mem_accSet] at hL₂
      obtain ⟨⟨q'', hq'', htr⟩, hacc⟩ := hL₂
      exact (label_reachable_between A hn xs hK hact t ht q'' hq'').imp
        fun _ ⟨h1, h2⟩ => ⟨h1, hasAccSeg_of_run_step ht h2 htr hacc⟩
  have hinv : ∀ t ≥ t₁, ∀ c, ((safraRabin A hn).run xs t).parent c = some v →
      ∀ q' ∈ ((safraRabin A hn).run xs t).label c, Good t q' := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base =>
      intro c hcpar
      cases t₁ with
      | zero =>
        simp only [DA.run_zero, safraRabin, initTree] at hm₁
        split_ifs at hm₁ <;> exact (Finset.notMem_empty _ hm₁).elim
      | succ s =>
        rw [DA.run_succ] at hm₁ hcpar
        simp only [safraRabin, safraStep, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_true] at hm₁ hcpar
        split_ifs at hcpar with hsc
        exact absurd (survivesNode_parent A (safraRabin_wellFormed A hn xs s) (xs s) hsc hcpar).2
          (Bool.ne_false_iff.mpr hm₁.2)
    | succ t ht ih =>
      intro c hcpar q' hq'
      rw [DA.run_succ] at hcpar hq'
      simp only [safraRabin, safraStep] at hcpar hq'
      split_ifs at hcpar with hsc
      simp only [hsc, ↓reduceIte] at hq'
      exact hstep_L₃ ht ih hcpar hq'
  cases t₂ with
  | zero => omega
  | succ t =>
    intro q' hq'
    rw [DA.run_succ] at hm₂ hq'
    simp only [safraRabin, safraStep, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, isGreenNode, decide_eq_true_eq] at hm₂ hq'
    simp only [hm₂.1, ↓reduceIte] at hq'
    obtain ⟨_, _, hcpar, hqc⟩ := hm₂.2.2 q' hq'
    exact hstep_L₃ (by omega) (hinv t (by omega)) hcpar hqc

private theorem safraRabin_sound (hn : 0 < n) {xs : ωSequence Symbol}
    (hacc : xs ∈ language (safraRabin A hn)) : xs ∈ language A := by
  obtain ⟨_, ⟨v, rfl⟩, hinf, hev⟩ := hacc
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  have hact : ∀ s ≥ K, v ∈ ((safraRabin A hn).run xs s).order := fun s hs =>
    not_not.mp (hK s hs)
  have hinfK : ∃ᶠ k in atTop, K ≤ k ∧ v ∈ ((safraRabin A hn).run xs k).marked :=
    (hinf.and_eventually (eventually_ge_atTop K)).mono fun _ h => ⟨h.2, h.1⟩
  obtain ⟨m, hm_mono, hm_prop⟩ := ωSequence.frequently_iff_strictMono.mp hinfK
  obtain ⟨q, hqL, hqE⟩ := exists_inf_chain
    (L := fun j => (((safraRabin A hn).run xs (m j)).label v : Set (Fin n)))
    (E := fun j q₁ q₂ => HasAccSeg A xs (m j) (m (j + 1)) q₁ q₂)
    (fun j => Finset.coe_nonempty.mpr
      (((safraRabin_wellFormed A hn xs (m j)).active_iff v).mp (hact (m j) (hm_prop j).1)))
    (fun j q' hq' => marked_step_hasAccSeg A hn xs (hm_prop j).1 (hm_mono (Nat.lt_succ_self j))
      hact (hm_prop j).2 (hm_prop (j + 1)).2 q' hq')
  obtain ⟨q₀, hq₀, hinit⟩ := label_reachable_from_start A hn xs (m 0) v (q 0) (hqL 0)
  exact run_of_inf_accSegs hq₀ hinit hqE

/-! #### Completeness of Safra's construction (`language A ≤ language (safraRabin A hn)`) -/

private theorem root_contains_run (hn : 0 < n) {xs : ωSequence Symbol} {ss : ωSequence (Fin n)}
    (hrun : A.Run xs ss) :
    let r₀ : Fin (2 * n) := ⟨0, by omega⟩
    ∀ t : ℕ, r₀ ∈ ((safraRabin A hn).run xs t).order ∧
      ((safraRabin A hn).run xs t).parent r₀ = none ∧
      ss t ∈ ((safraRabin A hn).run xs t).label r₀ := by
  intro r₀ t
  induction t with
  | zero =>
    let _ := Classical.decPred (· ∈ A.start)
    have h0 : ss 0 ∈ (Finset.univ.filter (· ∈ A.start) : Finset (Fin n)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrun.start⟩
    have hne : (Finset.univ.filter (· ∈ A.start) : Finset (Fin n)).Nonempty := ⟨ss 0, h0⟩
    simp only [DA.run_zero, safraRabin, initTree, hne, ↓reduceIte]
    exact ⟨List.mem_singleton_self r₀, trivial, by simpa only [r₀, ↓reduceIte] using h0⟩
  | succ t ih =>
    obtain ⟨hr_ord, hr_par, hss⟩ := ih
    rw [DA.run_succ]
    set T := (safraRabin A hn).run xs t
    simp only [safraRabin, safraStep]
    set S := mkSpawn A T (xs t)
    have hr_ord₂ : r₀ ∈ S.ord₂ := List.mem_append_left _ hr_ord
    have hpar₂ : S.par₂ r₀ = none := by simp only [S, mkSpawn, hr_ord, ↓reduceIte, hr_par]
    have hss_L₃ : ss (t + 1) ∈ dedupLabels S r₀ := by
      rw [dedupLabels]
      simp only [hr_ord₂, not_true_eq_false, ↓reduceIte, hpar₂]
      simp only [S, mkSpawn, hr_ord, ↓reduceIte, mem_post]
      exact ⟨ss t, hss, hrun.trans t⟩
    have hsurv : survivesNode S r₀ = true := Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨ss (t + 1), hss_L₃⟩, by rw [prunedNodes, hpar₂]; rfl⟩
    exact ⟨List.mem_filter.mpr ⟨hr_ord₂, hsurv⟩,
      by simp only [hsurv, ↓reduceIte, hpar₂], by simpa only [hsurv, ↓reduceIte] using hss_L₃⟩

private theorem surviving_child_of_L₂ (hn : 0 < n) {xs : ωSequence Symbol} {v c₀ : Fin (2 * n)}
    {t : ℕ} {q : Fin n}
    (hv_t1 : q ∈ ((safraRabin A hn).run xs (t + 1)).label v)
    (hunm : v ∉ ((safraRabin A hn).run xs (t + 1)).marked)
    (hc₀_ord₂ : c₀ ∈ (mkSpawn A ((safraRabin A hn).run xs t) (xs t)).ord₂)
    (hc₀_par : (mkSpawn A ((safraRabin A hn).run xs t) (xs t)).par₂ c₀ = some v)
    (hc₀_L₂ : q ∈ (mkSpawn A ((safraRabin A hn).run xs t) (xs t)).L₂ c₀) :
    ∃ c ∈ ((safraRabin A hn).run xs (t + 1)).order,
      ((safraRabin A hn).run xs (t + 1)).parent c = some v ∧
      q ∈ ((safraRabin A hn).run xs (t + 1)).label c ∧
      c ∈ (mkSpawn A ((safraRabin A hn).run xs t) (xs t)).ord₂ ∧
      (mkSpawn A ((safraRabin A hn).run xs t) (xs t)).ord₂.idxOf c ≤
        (mkSpawn A ((safraRabin A hn).run xs t) (xs t)).ord₂.idxOf c₀ := by
  classical
  have hT := safraRabin_wellFormed A hn xs t
  rw [DA.run_succ] at hv_t1 hunm ⊢
  set T := (safraRabin A hn).run xs t
  simp only [safraRabin, safraStep, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true] at hv_t1 hunm ⊢
  set S := mkSpawn A T (xs t)
  split_ifs at hv_t1 with hsurv
  · have hv_np : prunedNodes S (dedupLabels S) v = false := by
      simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp hsurv).2
    have hv_ng : isGreenNode S (dedupLabels S) v = false :=
      Bool.eq_false_iff.mpr fun h => hunm ⟨hsurv, h⟩
    have hex : ∃ k, ∃ u ∈ S.ord₂, S.ord₂.idxOf u = k ∧ S.par₂ u = some v ∧ q ∈ S.L₂ u :=
      ⟨S.ord₂.idxOf c₀, c₀, hc₀_ord₂, rfl, hc₀_par, hc₀_L₂⟩
    obtain ⟨c, hc_ord₂, hc_idx, hc_par, hc_L₂⟩ := Nat.find_spec hex
    have hc_le : S.ord₂.idxOf c ≤ S.ord₂.idxOf c₀ :=
      hc_idx ▸ Nat.find_min' hex ⟨c₀, hc₀_ord₂, rfl, hc₀_par, hc₀_L₂⟩
    have hc_L₃ : q ∈ dedupLabels S c := (mem_dedup_some A hT (xs t) hc_ord₂ hc_par).mpr
      ⟨hc_L₂, hv_t1, fun u hu hup hult huL₂ =>
        Nat.find_min hex (hc_idx ▸ hult) ⟨u, hu, rfl, hup, huL₂⟩⟩
    have hc_pr : prunedNodes S (dedupLabels S) c = false := by
      rw [pruned_apply_some A hT (xs t) hc_par, hv_ng, hv_np]; rfl
    have hc_surv : survivesNode S c = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨q, hc_L₃⟩, by rw [hc_pr]; rfl⟩
    exact ⟨c, List.mem_filter.mpr ⟨hc_ord₂, hc_surv⟩,
      by simp only [hc_surv, ↓reduceIte, hc_par],
      by simp only [hc_surv, ↓reduceIte]; exact hc_L₃, hc_ord₂, hc_le⟩
  · exact (Finset.notMem_empty _ hv_t1).elim

private theorem exists_child_at_accept (hn : 0 < n) {xs : ωSequence Symbol} {ss : ωSequence (Fin n)}
    (hrun : A.Run xs ss) {v : Fin (2 * n)} {t : ℕ}
    (hss_t : ss t ∈ ((safraRabin A hn).run xs t).label v)
    (hss_t1 : ss (t + 1) ∈ ((safraRabin A hn).run xs (t + 1)).label v)
    (hacc : ss (t + 1) ∈ A.accept)
    (hunm : v ∉ ((safraRabin A hn).run xs (t + 1)).marked) :
    ∃ c, ((safraRabin A hn).run xs (t + 1)).parent c = some v ∧
      ss (t + 1) ∈ ((safraRabin A hn).run xs (t + 1)).label c := by
  have hT := safraRabin_wellFormed A hn xs t
  set T := (safraRabin A hn).run xs t
  have hv_ord : v ∈ T.order := (hT.active_iff v).mpr ⟨ss t, hss_t⟩
  let free := (List.finRange (2 * n)).filter fun w => decide (w ∉ T.order)
  have hfree_nd : free.Nodup := (List.nodup_finRange _).filter _
  have hlen_le : T.order.length ≤ free.length := by
    have h1 : free.toFinset = Finset.univ \ T.order.toFinset := Finset.ext fun _ => by
      simp only [free, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_univ]
    have h2 : free.length = 2 * n - T.order.length := by
      rw [← List.toFinset_card_of_nodup hfree_nd, h1, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup T.nodup]
    have := order_length_le hT
    omega
  have hv_lt : T.order.idxOf v < T.order.length := List.idxOf_lt_length_of_mem hv_ord
  let c₀ : Fin (2 * n) := free[T.order.idxOf v]'(lt_of_lt_of_le hv_lt hlen_le)
  have hc₀_free : c₀ ∈ free := List.getElem_mem _
  have hc₀_not : c₀ ∉ T.order := by
    simpa only [free, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      using hc₀_free
  have hc₀_idx : free.idxOf c₀ = T.order.idxOf v := hfree_nd.idxOf_getElem _ _
  have hc₀_get : T.order[free.idxOf c₀]? = some v := by
    rw [hc₀_idx, List.getElem?_eq_getElem hv_lt, List.getElem_idxOf hv_lt]
  obtain ⟨c, -, h2, h3, -, -⟩ := surviving_child_of_L₂ A hn hss_t1 hunm
    (List.mem_append_right _ ((List.mem_take_iff_idxOf_lt hc₀_free).mpr (hc₀_idx ▸ hv_lt)))
    (show (mkSpawn A T (xs t)).par₂ c₀ = some v by
      simp only [mkSpawn, hc₀_not, ↓reduceIte]
      exact hc₀_get)
    (show ss (t + 1) ∈ (mkSpawn A T (xs t)).L₂ c₀ by
      simp only [mkSpawn, hc₀_not, ↓reduceIte]
      change ss (t + 1) ∈ match T.order[free.idxOf c₀]? with | some v => _ | none => ∅
      rw [hc₀_get]
      exact Finset.mem_inter.mpr
        ⟨(mem_post A).mpr ⟨ss t, hss_t, hrun.trans t⟩, (mem_accSet A).mpr hacc⟩)
  exact ⟨c, h2, h3⟩

private theorem child_step_older (hn : 0 < n) {xs : ωSequence Symbol} {ss : ωSequence (Fin n)}
    (hrun : A.Run xs ss) {v c : Fin (2 * n)} {t : ℕ}
    (hv_t1 : ss (t + 1) ∈ ((safraRabin A hn).run xs (t + 1)).label v)
    (hunm : v ∉ ((safraRabin A hn).run xs (t + 1)).marked)
    (hc_par : ((safraRabin A hn).run xs t).parent c = some v)
    (hc_ss : ss t ∈ ((safraRabin A hn).run xs t).label c) :
    ∃ c', ((safraRabin A hn).run xs (t + 1)).parent c' = some v ∧
      ss (t + 1) ∈ ((safraRabin A hn).run xs (t + 1)).label c' ∧
      ((safraRabin A hn).run xs (t + 1)).order.idxOf c' ≤
        ((safraRabin A hn).run xs t).order.idxOf c ∧
      (c' ≠ c → ((safraRabin A hn).run xs (t + 1)).order.idxOf c' <
        ((safraRabin A hn).run xs t).order.idxOf c) := by
  set T := (safraRabin A hn).run xs t
  have hc_ord : c ∈ T.order := ((safraRabin_wellFormed A hn xs t).active_iff c).mpr ⟨ss t, hc_ss⟩
  obtain ⟨c', hc'_mem, hc'_par, hc'_ss, hc'_ord₂, hc'_idx_le⟩ :=
    surviving_child_of_L₂ A hn hv_t1 hunm (List.mem_append_left _ hc_ord)
      (show (mkSpawn A T (xs t)).par₂ c = some v by simp only [mkSpawn, hc_ord, ↓reduceIte, hc_par])
      (show ss (t + 1) ∈ (mkSpawn A T (xs t)).L₂ c by
        simpa only [mkSpawn, hc_ord, ↓reduceIte, mem_post] using ⟨ss t, hc_ss, hrun.trans t⟩)
  have hidx_filt := (safraStep_order_idxOf A T (xs t)
    (List.mem_filter.mp (by rwa [DA.run_succ] at hc'_mem)).2).1
  have hidx_c : (mkSpawn A T (xs t)).ord₂.idxOf c = T.order.idxOf c :=
    List.idxOf_append_of_mem hc_ord
  exact ⟨c', hc'_par, hc'_ss, le_trans hidx_filt (hidx_c ▸ hc'_idx_le), fun hne =>
    lt_of_le_of_lt hidx_filt
      (lt_of_le_of_ne (hidx_c ▸ hc'_idx_le) (hidx_c ▸ mt (List.idxOf_inj hc'_ord₂).mp hne))⟩

private theorem exists_stable_child (hn : 0 < n) {xs : ωSequence Symbol} {ss : ωSequence (Fin n)}
    (hrun : A.Run xs ss) (hinf : ∃ᶠ k in atTop, ss k ∈ A.accept)
    {v : Fin (2 * n)} {T₀ : ℕ}
    (hss : ∀ t ≥ T₀, ss t ∈ ((safraRabin A hn).run xs t).label v)
    (hunm : ∀ t ≥ T₀, v ∉ ((safraRabin A hn).run xs t).marked) :
    ∃ (c : Fin (2 * n)) (T₁ : ℕ), T₀ ≤ T₁ ∧
      ∀ t ≥ T₁, ((safraRabin A hn).run xs t).parent c = some v ∧
        ss t ∈ ((safraRabin A hn).run xs t).label c := by
  classical
  obtain ⟨t_acc, ht_acc, hacc⟩ := frequently_atTop.mp hinf (T₀ + 1)
  cases t_acc with
  | zero => omega
  | succ t₀ =>
    let base := exists_child_at_accept A hn hrun
      (hss t₀ (by omega)) (hss (t₀ + 1) (by omega)) hacc (hunm (t₀ + 1) (by omega))
    let next (d : ℕ) (p : {c // ((safraRabin A hn).run xs (t₀ + 1 + d)).parent c = some v ∧
        ss (t₀ + 1 + d) ∈ ((safraRabin A hn).run xs (t₀ + 1 + d)).label c}) :=
      child_step_older A hn hrun (hss (t₀ + 1 + d + 1) (by omega))
        (hunm (t₀ + 1 + d + 1) (by omega)) p.property.1 p.property.2
    let seq : (d : ℕ) → {c // ((safraRabin A hn).run xs (t₀ + 1 + d)).parent c = some v ∧
        ss (t₀ + 1 + d) ∈ ((safraRabin A hn).run xs (t₀ + 1 + d)).label c} :=
      Nat.rec ⟨base.choose, base.choose_spec⟩ fun d p =>
        ⟨(next d p).choose, (next d p).choose_spec.1, (next d p).choose_spec.2.1⟩
    let idx (d : ℕ) : ℕ := ((safraRabin A hn).run xs (t₀ + 1 + d)).order.idxOf (seq d).val
    have hstep (d : ℕ) :
        idx (d + 1) ≤ idx d ∧ ((seq (d + 1)).val ≠ (seq d).val → idx (d + 1) < idx d) :=
      (next d (seq d)).choose_spec.2.2
    have hmin : ∃ m, ∃ d, idx d = m := ⟨_, 0, rfl⟩
    obtain ⟨d₁, hd₁⟩ := Nat.find_spec hmin
    have hconst (d : ℕ) (hd : d₁ ≤ d) : (seq d).val = (seq d₁).val ∧ idx d = idx d₁ :=
      Nat.le_induction ⟨rfl, rfl⟩ (fun d _ ih => by
        have := (hstep d).1
        have := hd₁ ▸ Nat.find_min' hmin ⟨d + 1, rfl⟩
        refine ⟨by_contra fun hne => ?_, by omega⟩
        have := (hstep d).2 (ih.1 ▸ hne)
        omega) d hd
    refine ⟨(seq d₁).val, t₀ + 1 + d₁, by omega, fun t ht => ?_⟩
    have hteq : t = t₀ + 1 + (t - (t₀ + 1)) := by omega
    rw [hteq, ← (hconst (t - (t₀ + 1)) (by omega)).1]
    exact (seq (t - (t₀ + 1))).property

private theorem safraRabin_complete (hn : 0 < n) {xs : ωSequence Symbol}
    (hmem : xs ∈ language A) : xs ∈ language (safraRabin A hn) := by
  obtain ⟨ss, hrun, hinf⟩ := hmem
  by_contra hnot
  have hfin_mark (v : Fin (2 * n)) (hact : ∀ᶠ t in atTop, v ∈ ((safraRabin A hn).run xs t).order) :
      ∃ T, ∀ t ≥ T, v ∉ ((safraRabin A hn).run xs t).marked :=
    by_contra fun hall => by
      push Not at hall
      exact hnot ⟨_, ⟨v, rfl⟩, frequently_atTop.mpr hall, hact.mono fun _ => not_not.mpr⟩
  have hdepth : ∀ d : ℕ, ∃ (v : Fin (2 * n)) (Td : ℕ),
      (∀ t ≥ Td, d ≤ ((safraRabin A hn).run xs t).order.idxOf v) ∧
      (∀ t ≥ Td, ss t ∈ ((safraRabin A hn).run xs t).label v) ∧
      (∀ t ≥ Td, v ∉ ((safraRabin A hn).run xs t).marked) := fun d => by
    induction d with
    | zero =>
      have hroot := root_contains_run A hn hrun
      obtain ⟨T₀, hT₀⟩ := hfin_mark ⟨0, by omega⟩ (.of_forall fun t => (hroot t).1)
      exact ⟨⟨0, by omega⟩, T₀, fun _ _ => Nat.zero_le _, fun t _ => (hroot t).2.2, hT₀⟩
    | succ d ih =>
      obtain ⟨v, Td, hge, hss, hunm⟩ := ih
      obtain ⟨c, T₁, hT₁, hc⟩ := exists_stable_child A hn hrun hinf hss hunm
      obtain ⟨T₂, hT₂⟩ := hfin_mark c (eventually_atTop.mpr ⟨T₁, fun t ht =>
        ((safraRabin_wellFormed A hn xs t).active_iff c).mpr ⟨ss t, (hc t ht).2⟩⟩)
      exact ⟨c, max T₁ T₂, fun t ht =>
          Nat.succ_le_of_lt (lt_of_le_of_lt (hge t (le_trans hT₁ (le_trans (le_max_left _ _) ht)))
            ((safraRabin_wellFormed A hn xs t).parent_lt c v
              (hc t (le_trans (le_max_left _ _) ht)).1).2),
        fun t ht => (hc t (le_trans (le_max_left _ _) ht)).2,
        fun t ht => hT₂ t (le_trans (le_max_right _ _) ht)⟩
  obtain ⟨v, Tn, hge, hss, _⟩ := hdepth n
  have hWf := safraRabin_wellFormed A hn xs Tn
  have := List.idxOf_lt_length_of_mem ((hWf.active_iff v).mpr ⟨ss Tn, hss Tn le_rfl⟩)
  have := order_length_le hWf
  have := hge Tn le_rfl
  omega

private theorem safraRabin_language_eq (hn : 0 < n) :
    language (safraRabin A hn) = language A :=
  ωLanguage.mem_ext fun _ => ⟨safraRabin_sound A hn, safraRabin_complete A hn⟩

end Transition

end SafraTree

end Cslib.Automata.Omega.Safra

/-! ### McNaughton's theorem and Boolean-of-`G_δ` normal form -/

namespace Cslib.ωLanguage

open ωSequence Automata ωAcceptor

/-- **Safra's determinization theorem** [Safra1988, Thomas1990, Thomas1997]:
an ω-language over any alphabet `Symbol : Type*` is ω-regular if and only if it is accepted by a
finite-state deterministic Rabin automaton. -/
theorem IsRegular.iff_da_rabin {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (da : DA.Rabin State Symbol), language da = p := by
  constructor
  · rintro ⟨State, hfin, na, rfl⟩
    have : Fintype State := Fintype.ofFinite State
    by_cases hn : 0 < Fintype.card State
    · let e := Fintype.equivFin State
      let A : NA.Buchi (Fin (Fintype.card State)) Symbol :=
        { Tr s x t := na.Tr (e.symm s) x (e.symm t)
          start := e.symm ⁻¹' na.start
          accept := e.symm ⁻¹' na.accept }
      have hA : language A = language na := ωLanguage.mem_ext fun _ =>
        ⟨fun ⟨ss, ⟨h₀, hstep⟩, hacc⟩ => ⟨ss.map e.symm, ⟨h₀, hstep⟩, hacc⟩,
         fun ⟨ss, ⟨h₀, hstep⟩, hacc⟩ => ⟨ss.map e,
           ⟨by simpa only [A, get_map, Set.mem_preimage, Equiv.symm_apply_apply] using h₀,
            fun k => by simpa only [A, get_map, Equiv.symm_apply_apply] using hstep k⟩,
           by simpa only [A, get_map, Set.mem_preimage, Equiv.symm_apply_apply] using hacc⟩⟩
      exact ⟨_, Automata.Omega.Safra.finite_safraTree _, Automata.Omega.Safra.safraRabin A hn,
        (Automata.Omega.Safra.safraRabin_language_eq A hn).trans hA⟩
    · have hempty : IsEmpty State := Fintype.card_eq_zero_iff.mp (by omega)
      refine ⟨Unit, inferInstance, { tr := fun _ _ => (), start := (), pairs := ∅ },
        ωLanguage.mem_ext fun _ => ?_⟩
      simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, Set.mem_empty_iff_false, false_and,
        exists_false, false_iff, not_exists]
      exact fun ss _ => hempty.false (ss 0)
  · rintro ⟨State, hfin, da, rfl⟩
    exact IsRegular.iff_na_rabin.mpr ⟨State, hfin, da.toNARabin, da.toNARabin_language_eq⟩

/-- **McNaughton's theorem** [McNaughton1966, Safra1988, Thomas1990, Thomas1997]:
an ω-language over any alphabet `Symbol : Type*` is ω-regular if and only if it is accepted by a
finite-state deterministic Muller automaton. -/
theorem IsRegular.iff_da_muller {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (da : DA.Muller State Symbol), language da = p :=
  ⟨fun h =>
    let ⟨State, hfin, da, hda⟩ := IsRegular.iff_da_rabin.mp h
    ⟨State, hfin, da.toMuller, da.toMuller_language_eq.trans hda⟩,
   fun ⟨State, hfin, da, hda⟩ =>
    IsRegular.iff_na_muller.mpr ⟨State, hfin, da.toNAMuller, da.toNAMuller_language_eq.trans hda⟩⟩

/-- **Boolean-of-`G_δ` normal form for ω-regular languages** [McNaughton1966, Thomas1990,
Thomas1997]: an ω-language over any alphabet `Symbol : Type*` is ω-regular if and only if it is a
finite union of intersections `Lᵢ↗ω ⊓ (Mᵢ↗ω)ᶜ`, where every `Lᵢ` and `Mᵢ` is a regular language
of finite words (so `Lᵢ↗ω` and `Mᵢ↗ω` are deterministic Büchi / `G_δ` languages). -/
theorem IsRegular.iff_fin_iSup_omegaLim_inf_compl {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (n : ℕ) (L M : Fin n → Language Symbol),
        (∀ i, (L i).IsRegular ∧ (M i).IsRegular) ∧
        p = ⨆ i, (L i)↗ω ⊓ ((M i)↗ω)ᶜ := by
  constructor
  · intro h
    obtain ⟨State, hfin, da, rfl⟩ := IsRegular.iff_da_rabin.mp h
    let e : Fin (Nat.card da.pairs) ≃ da.pairs := (Finite.equivFin da.pairs).symm
    let L i : Language Symbol := Acceptor.language (DA.FinAcc.mk da.toDA (e i).val.1)
    let M i : Language Symbol := Acceptor.language (DA.FinAcc.mk da.toDA (e i).val.2)
    refine ⟨Nat.card da.pairs, L, M, fun i =>
      ⟨Language.IsRegular.iff_dfa.mpr ⟨State, hfin, _, rfl⟩,
       Language.IsRegular.iff_dfa.mpr ⟨State, hfin, _, rfl⟩⟩, ωLanguage.mem_ext fun xs => ?_⟩
    simp only [ωLanguage.mem_iSup, ωLanguage.mem_inf, ωLanguage.mem_compl, L, M,
      ← DA.buchi_eq_finAcc_omegaLim, ωAcceptor.mem_language, ωAcceptor.Accepts,
      Filter.not_frequently]
    exact ⟨fun ⟨p, hp, h1, h2⟩ => ⟨e.symm ⟨p, hp⟩,
        by simpa only [Equiv.apply_symm_apply] using h1,
        by simpa only [Equiv.apply_symm_apply] using h2⟩,
      fun ⟨i, h1, h2⟩ => ⟨(e i).val, (e i).property, h1, h2⟩⟩
  · rintro ⟨n, L, M, hreg, rfl⟩
    rw [← iSup_univ]
    refine IsRegular.iSup fun i _ => (IsRegular.regular_omegaLim (hreg i).1).inf ?_
    obtain ⟨State, hfin, dfa, hM⟩ := Language.IsRegular.iff_dfa.mp (hreg i).2
    let db : DA.Buchi State Symbol := DA.Buchi.mk dfa.toDA dfa.accept
    have hdb : (M i)↗ω = language db := by rw [← hM, ← DA.buchi_eq_finAcc_omegaLim]
    rw [hdb, ← db.toMuller_language_eq, ← db.toMuller.compl_language_eq]
    exact IsRegular.iff_da_muller.mpr ⟨State, hfin, db.toMuller.compl, rfl⟩

/-! ### Boundary and non-vacuity witnesses -/

/-- Witness 1: the classical non-DBA ω-regular language `{xs : ωSequence Bool | ∀ᶠ k, xs k = false}`
is accepted by a 2-state deterministic Muller automaton and satisfies both `IsRegular.iff_da_rabin`
and `IsRegular.iff_da_muller`. -/
private example :
    let p : ωLanguage Bool := ⟨{xs | ∀ᶠ k in atTop, xs k = false}⟩
    p.IsRegular ∧
      (∃ (State : Type) (_ : Finite State) (da : DA.Rabin State Bool), language da = p) ∧
      (∃ (State : Type) (_ : Finite State) (da : DA.Muller State Bool), language da = p) := by
  intro p
  let M : DA.Muller Bool Bool := { tr := fun _ a => a, start := false, accept := {{false}} }
  have hM : language M = p := ωLanguage.mem_ext fun xs => by
    change (M.run xs).infOcc = {false} ↔ ∀ᶠ k in atTop, xs k = false
    constructor
    · intro h
      have hnt : true ∉ (M.run xs).infOcc := by
        rw [h]
        exact Set.notMem_singleton_iff.mpr Bool.false_ne_true.symm
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.not_frequently.mp hnt)
      exact eventually_atTop.mpr ⟨N, fun k hk => Bool.eq_false_iff.mpr (hN (k + 1) (by omega))⟩
    · intro hev
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      ext b
      cases b
      · exact ⟨fun _ => rfl, fun _ => frequently_atTop.mpr fun K =>
          ⟨max K N + 1, by omega, hN (max K N) (le_max_right _ _)⟩⟩
      · simp only [Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
        exact Filter.not_frequently.mpr (eventually_atTop.mpr ⟨N + 1, fun k hk =>
          match k with
          | 0 => by omega
          | k + 1 => fun h => Bool.false_ne_true ((hN k (by omega)).symm.trans h)⟩)
  have hreg : p.IsRegular := IsRegular.iff_da_muller.mpr ⟨Bool, inferInstance, M, hM⟩
  exact ⟨hreg, IsRegular.iff_da_rabin.mp hreg, ⟨Bool, inferInstance, M, hM⟩⟩

/-- Witness 2: empty alphabet (`PEmpty`) boundary — confirms no `[Inhabited Symbol]` or
`[Finite Symbol]` assumption is needed. -/
private example :
    (⊥ : ωLanguage PEmpty).IsRegular ∧
      (∃ (State : Type) (_ : Finite State) (da : DA.Muller State PEmpty), language da = ⊥) ∧
      (∃ (n : ℕ) (L M : Fin n → Language PEmpty),
        (∀ i, (L i).IsRegular ∧ (M i).IsRegular) ∧
        (⊥ : ωLanguage PEmpty) = ⨆ i, (L i)↗ω ⊓ ((M i)↗ω)ᶜ) :=
  ⟨IsRegular.bot, IsRegular.iff_da_muller.mp IsRegular.bot,
    IsRegular.iff_fin_iSup_omegaLim_inf_compl.mp IsRegular.bot⟩

end Cslib.ωLanguage
