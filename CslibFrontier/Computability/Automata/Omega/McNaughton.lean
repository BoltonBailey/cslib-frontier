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
    language a.toNAMuller = language a := by
  apply ωLanguage.mem_ext
  intro xs
  simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, toNAMuller, DA.toNA_run,
    eq_comm (a := a.run xs), exists_eq_left]

/-- Complement a deterministic Muller automaton by complementing its acceptance table. -/
@[expose] def compl (a : DA.Muller State Symbol) : DA.Muller State Symbol :=
  { a.toDA with accept := a.acceptᶜ }

/-- `a.compl` accepts the exact complement of `language a`. -/
@[simp] theorem compl_language_eq (a : DA.Muller State Symbol) :
    language a.compl = (language a)ᶜ := by
  apply ωLanguage.mem_ext
  intro xs
  rfl

end Muller

namespace Rabin

/-- Convert a deterministic Rabin automaton into a deterministic Muller automaton on the same
state space. -/
@[expose] def toMuller (a : DA.Rabin State Symbol) : DA.Muller State Symbol :=
  { a.toDA with
    accept := {S | ∃ p ∈ a.pairs, (S ∩ p.1).Nonempty ∧ Disjoint S p.2} }

/-- Over a finite state space, `a.toMuller` accepts the exact ω-language of `a`. -/
@[simp] theorem toMuller_language_eq [Finite State] (a : DA.Rabin State Symbol) :
    language a.toMuller = language a := by
  apply ωLanguage.mem_ext
  intro xs
  change (∃ p ∈ a.pairs,
      ((a.run xs).infOcc ∩ p.1).Nonempty ∧ Disjoint (a.run xs).infOcc p.2) ↔
    (∃ p ∈ a.pairs,
      (∃ᶠ k in atTop, a.run xs k ∈ p.1) ∧ (∀ᶠ k in atTop, a.run xs k ∉ p.2))
  simp only [← Filter.not_frequently, frequently_mem_iff_infOcc_inter,
    Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]

end Rabin

namespace Buchi

/-- Convert a deterministic Büchi automaton into a deterministic Muller automaton on the same
state space. -/
@[expose] def toMuller (a : DA.Buchi State Symbol) : DA.Muller State Symbol :=
  { a.toDA with accept := {S | (S ∩ a.accept).Nonempty} }

/-- Over a finite state space, `a.toMuller` accepts the exact ω-language of `a`. -/
@[simp] theorem toMuller_language_eq [Finite State] (a : DA.Buchi State Symbol) :
    language a.toMuller = language a := by
  apply ωLanguage.mem_ext
  intro xs
  exact (frequently_mem_iff_infOcc_inter (a.run xs) a.accept).symm

end Buchi

end Cslib.Automata.DA

/-! ### Safra's determinization construction (`NA.Buchi → DA.Rabin`) -/

namespace Cslib.Automata.Omega.Safra

open ωSequence ωLanguage ωAcceptor

section Helpers

/-- Sequential pointwise update fold along a list of distinct keys. -/
private def foldUpdate {α β : Type*} [DecidableEq α]
    (f : (α → β) → α → β) (init : α → β) (l : List α) : α → β :=
  l.foldl (fun acc v => Function.update acc v (f acc v)) init

private theorem foldUpdate_notMem {α β : Type*} [DecidableEq α]
    (f : (α → β) → α → β) (init : α → β) {l : List α} {v : α} (hv : v ∉ l) :
    foldUpdate f init l v = init v := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.mem_cons, not_or] at hv
    rw [foldUpdate, List.foldl_cons]
    change foldUpdate f (Function.update init a (f init a)) tl v = init v
    rw [ih _ hv.2, Function.update_of_ne hv.1]

private theorem foldUpdate_append {α β : Type*} [DecidableEq α]
    (f : (α → β) → α → β) (init : α → β) (l₁ l₂ : List α) :
    foldUpdate f init (l₁ ++ l₂) = foldUpdate f (foldUpdate f init l₁) l₂ :=
  List.foldl_append

private theorem foldUpdate_split {α β : Type*} [DecidableEq α]
    (f : (α → β) → α → β) (init : α → β) {l₁ l₂ : List α} {v : α} (hv₂ : v ∉ l₂) :
    foldUpdate f init (l₁ ++ v :: l₂) v = f (foldUpdate f init l₁) v := by
  rw [foldUpdate_append, foldUpdate, List.foldl_cons]
  rw [show List.foldl (fun acc x => Function.update acc x (f acc x))
      (Function.update (foldUpdate f init l₁) v (f (foldUpdate f init l₁) v)) l₂ =
      foldUpdate f (Function.update (foldUpdate f init l₁) v (f (foldUpdate f init l₁) v)) l₂
      from rfl]
  rw [foldUpdate_notMem _ _ hv₂, Function.update_self]

private theorem list_split_idxOf {α : Type*} [DecidableEq α] {l : List α} {v : α} (hv : v ∈ l) :
    l = l.take (l.idxOf v) ++ v :: l.drop (l.idxOf v + 1) := by
  have hlt : l.idxOf v < l.length := List.idxOf_lt_length_of_mem hv
  have hget : l[l.idxOf v] = v := List.getElem_idxOf hlt
  conv_lhs => rw [← List.take_append_drop (l.idxOf v) l]
  rw [List.drop_eq_getElem_cons hlt, hget]

private theorem foldUpdate_apply_mem {α β : Type*} [DecidableEq α]
    (f : (α → β) → α → β) (init : α → β) {l : List α} (hnd : l.Nodup) {v : α} (hv : v ∈ l) :
    foldUpdate f init l v = f (foldUpdate f init (l.take (l.idxOf v))) v := by
  have hsplit := list_split_idxOf hv
  have hnd' : (l.take (l.idxOf v) ++ v :: l.drop (l.idxOf v + 1)).Nodup := hsplit ▸ hnd
  have hv₂ : v ∉ l.drop (l.idxOf v + 1) := by
    rw [List.nodup_append] at hnd'
    exact (List.nodup_cons.mp hnd'.2.1).1
  conv_lhs => rw [hsplit]
  exact foldUpdate_split f init hv₂

private theorem foldUpdate_prefix_apply {α β : Type*} [DecidableEq α]
    (f : (α → β) → α → β) (init : α → β) {l : List α} (hnd : l.Nodup) {u v : α} :
    foldUpdate f init (l.take (l.idxOf v)) u =
      if u ∈ l ∧ l.idxOf u < l.idxOf v then foldUpdate f init l u else init u := by
  by_cases h : u ∈ l ∧ l.idxOf u < l.idxOf v
  · rw [show (if u ∈ l ∧ l.idxOf u < l.idxOf v then foldUpdate f init l u else init u) =
        foldUpdate f init l u from by simp only [h.1, h.2, and_self, ↓reduceIte]]
    have hu_take : u ∈ l.take (l.idxOf v) := (List.mem_take_iff_idxOf_lt h.1).mpr h.2
    have hu_drop : u ∉ l.drop (l.idxOf v) := by
      have hnd' : (l.take (l.idxOf v) ++ l.drop (l.idxOf v)).Nodup := by
        rwa [List.take_append_drop]
      rw [List.nodup_append] at hnd'
      exact fun hmem => hnd'.2.2 u hu_take u hmem rfl
    conv_rhs => rw [← List.take_append_drop (l.idxOf v) l, foldUpdate_append]
    exact (foldUpdate_notMem _ _ hu_drop).symm
  · simp only [h, ↓reduceIte]
    have hu_not : u ∉ l.take (l.idxOf v) := fun hmem =>
      let hu := List.mem_of_mem_take hmem
      h ⟨hu, (List.mem_take_iff_idxOf_lt hu).mp hmem⟩
    exact foldUpdate_notMem _ _ hu_not

private theorem idxOf_filter_le {α : Type*} [DecidableEq α] (p : α → Bool) {l : List α}
    {u : α} (hpu : p u = true) : (l.filter p).idxOf u ≤ l.idxOf u := by
  induction l with
  | nil => exact le_rfl
  | cons a tl ih =>
    rcases eq_or_ne a u with rfl | hau
    · simp only [List.filter_cons, hpu, ↓reduceIte, List.idxOf_cons_self, le_refl]
    · rw [List.filter_cons, List.idxOf_cons_ne _ hau]
      split_ifs
      · rw [List.idxOf_cons_ne _ hau]
        exact Nat.succ_le_succ ih
      · exact Nat.le_succ_of_le ih

private theorem map_snd_zip_sublist {α β : Type*} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Sublist ((l₁.zip l₂).map Prod.snd) l₂
  | [], _ => List.nil_sublist _
  | _ :: _, [] => List.nil_sublist _
  | _ :: t₁, b :: t₂ => List.Sublist.cons_cons b (map_snd_zip_sublist (l₁ := t₁) (l₂ := t₂))

private theorem idxOf_filter_lt {α : Type*} [DecidableEq α] (p : α → Bool) {l : List α}
    {u v : α} (hpu : p u = true) (hlt : l.idxOf u < l.idxOf v) :
    (l.filter p).idxOf u < (l.filter p).idxOf v := by
  induction l with
  | nil => exact (Nat.not_lt_zero _ hlt).elim
  | cons a tl ih =>
    have hav : a ≠ v := fun h =>
      Nat.not_lt_zero _ (by simpa only [h, List.idxOf_cons_self] using hlt)
    rcases eq_or_ne a u with rfl | hau
    · simp only [List.filter_cons, hpu, ↓reduceIte, List.idxOf_cons_self,
        List.idxOf_cons_ne _ hav, Nat.zero_lt_succ]
    · simp only [List.idxOf_cons_ne _ hau, List.idxOf_cons_ne _ hav,
        Nat.succ_lt_succ_iff] at hlt
      rw [List.filter_cons]
      split_ifs
      · simpa only [List.idxOf_cons_ne _ hau, List.idxOf_cons_ne _ hav,
          Nat.succ_lt_succ_iff] using ih hlt
      · exact ih hlt

end Helpers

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
  let enc : SafraTree n →
      (Fin (2 * n) → Finset (Fin n)) × (Fin (2 * n) → Option (Fin (2 * n))) ×
      (Fin (2 * n) → Option (Fin (2 * n))) × Finset (Fin (2 * n)) :=
    fun T => (T.label, T.parent, fun i => T.order[i.val]?, T.marked)
  refine Finite.of_injective enc fun T₁ T₂ h => ?_
  rcases T₁ with ⟨l₁, p₁, o₁, nd₁, m₁⟩
  rcases T₂ with ⟨l₂, p₂, o₂, nd₂, m₂⟩
  simp only [enc, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, ho, rfl⟩ := h
  have ho_eq : o₁ = o₂ := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < 2 * n
    · exact congrFun ho ⟨k, hk⟩
    · have h1 : o₁.length ≤ 2 * n := by
        simpa only [Fintype.card_fin] using nd₁.length_le_card
      have h2 : o₂.length ≤ 2 * n := by
        simpa only [Fintype.card_fin] using nd₂.length_le_card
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

/-- Ancestor relation in a Safra tree: `IsAnc T u v` means `u` is an ancestor of `v`. -/
private abbrev IsAnc {n : ℕ} (T : SafraTree n) (u v : Fin (2 * n)) : Prop :=
  Relation.ReflTransGen (fun a b => T.parent b = some a) u v

private theorem isAnc_label_subset {n : ℕ} {T : SafraTree n} (hT : WellFormed T)
    {u v : Fin (2 * n)} (h : IsAnc T u v) : T.label v ⊆ T.label u := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hpar ih => exact Finset.Subset.trans (hT.label_subset_parent _ _ hpar) ih

private theorem isAnc_exists_child {n : ℕ} {T : SafraTree n}
    {u v : Fin (2 * n)} (h : IsAnc T u v) (hne : u ≠ v) :
    ∃ c, T.parent c = some u ∧ IsAnc T c v := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact (hne heq).elim
  | inr hstep => exact hstep

private theorem isAnc_chain_of_mem_label {n : ℕ} {T : SafraTree n} (hT : WellFormed T)
    {q : Fin n} : ∀ k : ℕ, ∀ u v : Fin (2 * n),
      u ∈ T.order → v ∈ T.order → q ∈ T.label u → q ∈ T.label v →
      T.order.idxOf u + T.order.idxOf v ≤ k →
      IsAnc T u v ∨ IsAnc T v u := by
  intro k
  induction k with
  | zero =>
    intro u v hu _ _ _ hle
    exact Or.inl (((List.idxOf_inj hu (y := v)).mp (by omega)) ▸ Relation.ReflTransGen.refl)
  | succ k ih =>
    have step : ∀ u v pv, u ∈ T.order → v ∈ T.order → q ∈ T.label u → q ∈ T.label v →
        T.order.idxOf u + T.order.idxOf v ≤ k + 1 → T.parent v = some pv →
        IsAnc T u v ∨ IsAnc T v u := by
      intro u v pv hu _ hqu hqv hle hpv
      obtain ⟨hpv_mem, hpv_lt⟩ := hT.parent_lt v pv hpv
      rcases ih u pv hu hpv_mem hqu (hT.label_subset_parent v pv hpv hqv) (by omega) with
        hup | hpu'
      · exact Or.inl (Relation.ReflTransGen.tail hup hpv)
      · by_cases hpvu : pv = u
        · exact Or.inl (hpvu ▸ Relation.ReflTransGen.single hpv)
        · obtain ⟨c, hcpar, hcu⟩ := isAnc_exists_child hpu' hpvu
          have hcv : c = v := by
            by_contra hne
            exact Finset.disjoint_left.mp (hT.disjoint_siblings c v pv hne hcpar hpv)
              (isAnc_label_subset hT hcu hqu) hqv
          exact Or.inr (hcv ▸ hcu)
    intro u v hu hv hqu hqv hle
    rcases hpv : T.parent v with _ | pv
    · rcases hpu : T.parent u with _ | pu
      · exact Or.inl ((hT.root_unique u v hu hv hpu hpv) ▸ Relation.ReflTransGen.refl)
      · exact (step v u pu hv hu hqv hqu (by omega) hpu).symm
    · exact step u v pv hu hv hqu hqv hle hpv

private theorem order_length_le {n : ℕ} {T : SafraTree n} (hT : WellFormed T) :
    T.order.length ≤ n := by
  classical
  have hpriv : ∀ v : {x // x ∈ T.order}, ∃ q ∈ T.label v.val,
      ∀ c, T.parent c = some v.val → q ∉ T.label c := fun v => hT.strict_children v.val v.property
  choose priv hpriv_mem hpriv_out using hpriv
  have hinj : Function.Injective priv := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ heq
    by_contra hne
    have huv : u ≠ v := fun h => hne (Subtype.ext h)
    have hqv : priv ⟨u, hu⟩ ∈ T.label v := heq ▸ hpriv_mem ⟨v, hv⟩
    rcases isAnc_chain_of_mem_label hT _ u v hu hv (hpriv_mem ⟨u, hu⟩) hqv le_rfl with h | h
    · obtain ⟨c, hcpar, hcv⟩ := isAnc_exists_child h huv
      exact hpriv_out ⟨u, hu⟩ c hcpar (isAnc_label_subset hT hcv hqv)
    · obtain ⟨c, hcpar, hcu⟩ := isAnc_exists_child h huv.symm
      have hqu : priv ⟨v, hv⟩ ∈ T.label u := heq.symm ▸ hpriv_mem ⟨u, hu⟩
      exact hpriv_out ⟨v, hv⟩ c hcpar (isAnc_label_subset hT hcu hqu)
  have hcard := Fintype.card_le_of_injective priv hinj
  simp only [Fintype.card_fin] at hcard
  rw [← List.toFinset_card_of_nodup T.nodup, ← Fintype.card_coe,
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset)]
  exact hcard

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
  · refine ⟨?_, fun _ _ => rfl, fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ _ _ h => (by cases h), fun u v hu hv _ _ => ?_, fun v hv => ?_⟩
    · intro v
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; simpa only [↓reduceIte] using hne
      · intro h; by_contra hne'; simp only [hne', ↓reduceIte, Finset.not_nonempty_empty] at h
    · simp only [List.mem_singleton] at hu hv
      exact hu.trans hv.symm
    · simp only [List.mem_singleton] at hv
      subst hv
      obtain ⟨q, hq⟩ := hne
      exact ⟨q, by simpa only [↓reduceIte] using hq, fun _ h => (by cases h)⟩
  · refine ⟨?_, fun _ _ => rfl, fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ _ _ h => (by cases h), fun _ _ hu => (by simp only [List.not_mem_nil] at hu),
      fun _ hv => (by simp only [List.not_mem_nil] at hv)⟩
    intro v
    simp only [List.not_mem_nil, Finset.not_nonempty_empty]

/-- Intermediate stage after Substeps 1–2 (advance labels and spawn accepting children). -/
private structure SpawnData (n : ℕ) where
  pairs : List (Fin (2 * n) × Fin (2 * n))
  ord₂ : List (Fin (2 * n))
  par₂ : Fin (2 * n) → Option (Fin (2 * n))
  L₂ : Fin (2 * n) → Finset (Fin n)

private noncomputable def mkSpawn (T : SafraTree n) (a : Symbol) : SpawnData n :=
  let L₁ : Fin (2 * n) → Finset (Fin n) := fun v => post A (T.label v) a
  let F : Finset (Fin n) := accSet A
  let freeList : List (Fin (2 * n)) := (List.finRange (2 * n)).filter fun v => decide (v ∉ T.order)
  let pairs := (T.order.zip freeList).filter fun p => decide (L₁ p.1 ∩ F).Nonempty
  { pairs := pairs
    ord₂ := T.order ++ pairs.map Prod.snd
    par₂ := fun u =>
      match pairs.find? (fun p => p.2 == u) with
      | some p => some p.1
      | none => T.parent u
    L₂ := fun u =>
      match pairs.find? (fun p => p.2 == u) with
      | some p => L₁ p.1 ∩ F
      | none => L₁ u }

/-- Substep 3: top-down horizontal deduplication along `ord₂`. -/
private noncomputable def dedupLabels (S : SpawnData n) : Fin (2 * n) → Finset (Fin n) :=
  foldUpdate (fun acc v =>
    match S.par₂ v with
    | none => S.L₂ v
    | some p =>
      letI := Classical.decPred fun q : Fin n => ∃ u : Fin (2 * n), S.par₂ u = some p ∧ q ∈ acc u
      (S.L₂ v ∩ acc p) \ Finset.univ.filter fun q => ∃ u, S.par₂ u = some p ∧ q ∈ acc u)
    (fun _ => ∅) S.ord₂

/-- Substep 4–5: green test and strict-ancestor pruning along `ord₂`. -/
private noncomputable def isGreenNode (S : SpawnData n) (L₃ : Fin (2 * n) → Finset (Fin n))
    (v : Fin (2 * n)) : Bool :=
  letI := Classical.dec ((L₃ v).Nonempty ∧ ∀ q ∈ L₃ v, ∃ c ∈ S.ord₂, S.par₂ c = some v ∧ q ∈ L₃ c)
  decide ((L₃ v).Nonempty ∧ ∀ q ∈ L₃ v, ∃ c ∈ S.ord₂, S.par₂ c = some v ∧ q ∈ L₃ c)

private theorem isGreenNode_eq_true_iff (S : SpawnData n) (L₃ : Fin (2 * n) → Finset (Fin n))
    (v : Fin (2 * n)) :
    isGreenNode S L₃ v = true ↔
      (L₃ v).Nonempty ∧ ∀ q ∈ L₃ v, ∃ c ∈ S.ord₂, S.par₂ c = some v ∧ q ∈ L₃ c := by
  simp only [isGreenNode, decide_eq_true_eq]

private noncomputable def prunedNodes (S : SpawnData n) (L₃ : Fin (2 * n) → Finset (Fin n)) :
    Fin (2 * n) → Bool :=
  foldUpdate (fun acc v =>
    match S.par₂ v with
    | none => false
    | some p => isGreenNode S L₃ p || acc p) (fun _ => false) S.ord₂

private noncomputable def survivesNode (S : SpawnData n) (v : Fin (2 * n)) : Bool :=
  decide (dedupLabels S v).Nonempty && !prunedNodes S (dedupLabels S) v

private theorem spawn_snd_nodup (T : SafraTree n) (a : Symbol) :
    ((mkSpawn A T a).pairs.map Prod.snd).Nodup := by
  have hfree : ((List.finRange (2 * n)).filter fun v => decide (v ∉ T.order)).Nodup :=
    (List.nodup_finRange (2 * n)).filter _
  have hsub : ((mkSpawn A T a).pairs.map Prod.snd).Sublist
      ((List.finRange (2 * n)).filter fun v => decide (v ∉ T.order)) := by
    refine List.Sublist.trans (List.Sublist.map Prod.snd (List.filter_sublist)) ?_
    exact map_snd_zip_sublist
  exact hfree.sublist hsub

private theorem spawn_disjoint_order (T : SafraTree n) (a : Symbol) :
    ∀ u ∈ T.order, u ∉ (mkSpawn A T a).pairs.map Prod.snd := by
  intro u hu hmem
  rw [List.mem_map] at hmem
  obtain ⟨⟨v, c⟩, hvc, rfl⟩ := hmem
  have hzip : (v, c) ∈ T.order.zip
      ((List.finRange (2 * n)).filter fun w => decide (w ∉ T.order)) :=
    (List.mem_filter.mp hvc).1
  have hc_free := (List.of_mem_zip hzip).2
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc_free
  exact hc_free hu

private theorem spawn_ord₂_nodup (T : SafraTree n) (a : Symbol) :
    (mkSpawn A T a).ord₂.Nodup := by
  rw [mkSpawn, List.nodup_append]
  exact ⟨T.nodup, spawn_snd_nodup A T a, fun u hu v hv heq =>
    spawn_disjoint_order A T a u hu (heq ▸ hv)⟩

/-- Single transition step of Safra's deterministic automaton. -/
private noncomputable def safraStep (T : SafraTree n) (a : Symbol) : SafraTree n :=
  let S := mkSpawn A T a
  { label := fun v => if survivesNode S v then dedupLabels S v else ∅
    parent := fun v => if survivesNode S v then S.par₂ v else none
    order := S.ord₂.filter (survivesNode S)
    nodup := (spawn_ord₂_nodup A T a).filter (survivesNode S)
    marked := Finset.univ.filter fun v => survivesNode S v && isGreenNode S (dedupLabels S) v }

/-! #### Structural properties of `mkSpawn`, `dedupLabels`, `prunedNodes`, and `safraStep` -/

private theorem find?_pair_of_mem (T : SafraTree n) (a : Symbol)
    {v c : Fin (2 * n)} (hvc : (v, c) ∈ (mkSpawn A T a).pairs) :
    (mkSpawn A T a).pairs.find? (fun p => p.2 == c) = some (v, c) := by
  have hnd := spawn_snd_nodup A T a
  cases hf : (mkSpawn A T a).pairs.find? (fun p => p.2 == c) with
  | none =>
    have hfalse := List.find?_eq_none.mp hf (v, c) hvc
    simp only [beq_self_eq_true] at hfalse
    exact (hfalse trivial).elim
  | some p =>
    obtain ⟨hp_mem, hp_eq⟩ := List.mem_of_find?_eq_some hf, List.find?_some hf
    simp only [beq_iff_eq] at hp_eq
    have hpeq : p = (v, c) := by
      have huniq : ∀ {l : List (Fin (2 * n) × Fin (2 * n))}, (l.map Prod.snd).Nodup →
          ∀ {x y : Fin (2 * n) × Fin (2 * n)}, x ∈ l → y ∈ l → x.2 = y.2 → x = y := by
        intro l
        induction l with
        | nil => intro _ _ _ h; cases h
        | cons z tl ih =>
          intro hnd' x y hx hy hxy
          rw [List.map_cons, List.nodup_cons] at hnd'
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact (hnd'.1 (List.mem_map.mpr ⟨y, hy', hxy.symm⟩)).elim
          · exact (hnd'.1 (List.mem_map.mpr ⟨x, hx', hxy⟩)).elim
          · exact ih hnd'.2 hx' hy' hxy
      exact huniq hnd hp_mem hvc hp_eq
    rw [hpeq]

private theorem find?_pair_none_of_notMem (T : SafraTree n) (a : Symbol)
    {u : Fin (2 * n)} (hu : u ∉ (mkSpawn A T a).pairs.map Prod.snd) :
    (mkSpawn A T a).pairs.find? (fun p => p.2 == u) = none := by
  rw [List.find?_eq_none]
  intro p hp hbeq
  simp only [beq_iff_eq] at hbeq
  exact hu (List.mem_map.mpr ⟨p, hp, hbeq⟩)

private theorem spawn_old_par₂ (T : SafraTree n) (a : Symbol) {u : Fin (2 * n)}
    (hu : u ∈ T.order) :
    (mkSpawn A T a).par₂ u = T.parent u ∧ (mkSpawn A T a).L₂ u = post A (T.label u) a := by
  have hnot := spawn_disjoint_order A T a u hu
  have hnone := find?_pair_none_of_notMem A T a hnot
  simp only [mkSpawn] at hnone ⊢
  rw [hnone]
  exact ⟨rfl, rfl⟩

private theorem spawn_new_par₂ (T : SafraTree n) (a : Symbol) {v c : Fin (2 * n)}
    (hvc : (v, c) ∈ (mkSpawn A T a).pairs) :
    (mkSpawn A T a).par₂ c = some v ∧
      (mkSpawn A T a).L₂ c = post A (T.label v) a ∩ accSet A := by
  have hsome := find?_pair_of_mem A T a hvc
  simp only [mkSpawn] at hsome ⊢
  rw [hsome]
  exact ⟨rfl, rfl⟩

private theorem spawn_mem_pairs_of_acc {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    {v : Fin (2 * n)} (hv : v ∈ T.order) (hacc : (post A (T.label v) a ∩ accSet A).Nonempty) :
    ∃ c, (v, c) ∈ (mkSpawn A T a).pairs := by
  let freeList := (List.finRange (2 * n)).filter fun w => decide (w ∉ T.order)
  have hlen_le : T.order.length ≤ freeList.length := by
    have hcard_free : freeList.length = 2 * n - T.order.length := by
      have hnd_free : freeList.Nodup := (List.nodup_finRange (2 * n)).filter _
      have h1 : freeList.toFinset = (Finset.univ \ T.order.toFinset) := by
        ext x
        simp only [freeList, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_univ]
      have h2 : freeList.length = (Finset.univ \ T.order.toFinset).card := by
        rw [← List.toFinset_card_of_nodup hnd_free, h1]
      rw [h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup T.nodup]
    have hord := order_length_le hT
    omega
  have hfst : (T.order.zip freeList).map Prod.fst = T.order := List.map_fst_zip hlen_le
  have hv_map : v ∈ (T.order.zip freeList).map Prod.fst := by rwa [hfst]
  obtain ⟨⟨v', c⟩, hmem, hv'⟩ := List.mem_map.mp hv_map
  dsimp only at hv'
  subst hv'
  refine ⟨c, ?_⟩
  simp only [mkSpawn, List.mem_filter, decide_eq_true_eq]
  exact ⟨hmem, hacc⟩

private theorem spawn_parent_lt {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    {u p : Fin (2 * n)} (hu : u ∈ (mkSpawn A T a).ord₂)
    (hpar : (mkSpawn A T a).par₂ u = some p) :
    p ∈ (mkSpawn A T a).ord₂ ∧
      (mkSpawn A T a).ord₂.idxOf p < (mkSpawn A T a).ord₂.idxOf u := by
  rw [mkSpawn, List.mem_append] at hu
  rcases hu with hu_old | hu_new
  · have hpar' := (spawn_old_par₂ A T a hu_old).1
    rw [hpar'] at hpar
    obtain ⟨hp_mem, hp_lt⟩ := hT.parent_lt u p hpar
    refine ⟨List.mem_append_left _ hp_mem, ?_⟩
    rw [mkSpawn, List.idxOf_append_of_mem hp_mem, List.idxOf_append_of_mem hu_old]
    exact hp_lt
  · obtain ⟨⟨v, c⟩, hvc, rfl⟩ := List.mem_map.mp hu_new
    have hpar' := (spawn_new_par₂ A T a hvc).1
    rw [hpar'] at hpar
    injection hpar with hvp
    subst hvp
    have hv_old : v ∈ T.order := (List.of_mem_zip (List.mem_filter.mp hvc).1).1
    have hc_not : c ∉ T.order := fun h => spawn_disjoint_order A T a c h hu_new
    refine ⟨List.mem_append_left _ hv_old, ?_⟩
    rw [mkSpawn, List.idxOf_append_of_mem hv_old, List.idxOf_append_of_notMem hc_not]
    exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem hv_old) (Nat.le_add_right _ _)

private theorem spawn_root_unique {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    {u v : Fin (2 * n)} (hu : u ∈ (mkSpawn A T a).ord₂) (hv : v ∈ (mkSpawn A T a).ord₂)
    (hpu : (mkSpawn A T a).par₂ u = none) (hpv : (mkSpawn A T a).par₂ v = none) : u = v := by
  have hold : ∀ {w}, w ∈ (mkSpawn A T a).ord₂ → (mkSpawn A T a).par₂ w = none →
      w ∈ T.order ∧ T.parent w = none := by
    intro w hw hpw
    rcases List.mem_append.mp hw with hw_old | hw_new
    · exact ⟨hw_old, (spawn_old_par₂ A T a hw_old).1 ▸ hpw⟩
    · obtain ⟨⟨p, c⟩, hpc, rfl⟩ := List.mem_map.mp hw_new
      rw [(spawn_new_par₂ A T a hpc).1] at hpw
      cases hpw
  obtain ⟨hu1, hu2⟩ := hold hu hpu
  obtain ⟨hv1, hv2⟩ := hold hv hpv
  exact hT.root_unique u v hu1 hv1 hu2 hv2

private theorem dedup_notMem (S : SpawnData n) {v : Fin (2 * n)} (hv : v ∉ S.ord₂) :
    dedupLabels S v = ∅ :=
  foldUpdate_notMem _ _ hv

private theorem dedup_apply_none {T : SafraTree n} (a : Symbol) {v : Fin (2 * n)}
    (hv : v ∈ (mkSpawn A T a).ord₂) (hnone : (mkSpawn A T a).par₂ v = none) :
    dedupLabels (mkSpawn A T a) v = (mkSpawn A T a).L₂ v := by
  rw [dedupLabels, foldUpdate_apply_mem _ _ (spawn_ord₂_nodup A T a) hv, hnone]

private theorem mem_dedup_some {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    {v p : Fin (2 * n)} (hv : v ∈ (mkSpawn A T a).ord₂)
    (hpar : (mkSpawn A T a).par₂ v = some p) {q : Fin n} :
    q ∈ dedupLabels (mkSpawn A T a) v ↔
      q ∈ (mkSpawn A T a).L₂ v ∧ q ∈ dedupLabels (mkSpawn A T a) p ∧
      ∀ u ∈ (mkSpawn A T a).ord₂, (mkSpawn A T a).par₂ u = some p →
        (mkSpawn A T a).ord₂.idxOf u < (mkSpawn A T a).ord₂.idxOf v →
        q ∉ dedupLabels (mkSpawn A T a) u := by
  set S := mkSpawn A T a
  have hnd := spawn_ord₂_nodup A T a
  obtain ⟨hp_mem, hp_lt⟩ := spawn_parent_lt A hT a hv hpar
  let f : (Fin (2 * n) → Finset (Fin n)) → Fin (2 * n) → Finset (Fin n) := fun acc w =>
    match S.par₂ w with
    | none => S.L₂ w
    | some p' =>
      letI := Classical.decPred fun q : Fin n => ∃ u : Fin (2 * n), S.par₂ u = some p' ∧ q ∈ acc u
      (S.L₂ w ∩ acc p') \ Finset.univ.filter fun q => ∃ u, S.par₂ u = some p' ∧ q ∈ acc u
  change q ∈ foldUpdate f (fun _ => ∅) S.ord₂ v ↔ _
  rw [foldUpdate_apply_mem f (fun _ => ∅) hnd hv]
  dsimp only [f]
  rw [hpar]
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    not_exists, not_and]
  have hp_eq : foldUpdate f (fun _ => ∅) (S.ord₂.take (S.ord₂.idxOf v)) p = dedupLabels S p := by
    rw [foldUpdate_prefix_apply f (fun _ => ∅) hnd]
    simp only [hp_mem, hp_lt, and_self, ↓reduceIte]
    rfl
  rw [hp_eq]
  refine ⟨fun ⟨⟨hq1, hq2⟩, hdisj⟩ => ⟨hq1, hq2, fun u hu hup hult hqu => ?_⟩,
    fun ⟨hq1, hq2, hdisj⟩ => ⟨⟨hq1, hq2⟩, fun u hup hqu => ?_⟩⟩
  · refine hdisj u hup ?_
    rw [foldUpdate_prefix_apply f (fun _ => ∅) hnd]
    split_ifs with hcond
    · exact hqu
    · exact (hcond ⟨hu, hult⟩).elim
  · rw [foldUpdate_prefix_apply f (fun _ => ∅) hnd] at hqu
    split_ifs at hqu with hu
    · exact hdisj u hu.1 hup hu.2 hqu
    · exact Finset.notMem_empty q hqu

private theorem dedup_subset_L₂ {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    (v : Fin (2 * n)) : dedupLabels (mkSpawn A T a) v ⊆ (mkSpawn A T a).L₂ v := by
  by_cases hv : v ∈ (mkSpawn A T a).ord₂
  · rcases hpar : (mkSpawn A T a).par₂ v with _ | p
    · rw [dedup_apply_none A a hv hpar]
    · intro q hq
      exact ((mem_dedup_some A hT a hv hpar).mp hq).1
  · rw [dedup_notMem _ hv]
    exact Finset.empty_subset _

private theorem dedup_cover_child {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    {p c : Fin (2 * n)} {q : Fin n} (hc : c ∈ (mkSpawn A T a).ord₂)
    (hpar : (mkSpawn A T a).par₂ c = some p) (hqp : q ∈ dedupLabels (mkSpawn A T a) p)
    (hqc : q ∈ (mkSpawn A T a).L₂ c) :
    ∃ c' ∈ (mkSpawn A T a).ord₂, (mkSpawn A T a).par₂ c' = some p ∧
      (mkSpawn A T a).ord₂.idxOf c' ≤ (mkSpawn A T a).ord₂.idxOf c ∧
      q ∈ dedupLabels (mkSpawn A T a) c' := by
  classical
  set S := mkSpawn A T a
  have hex : ∃ k : ℕ, ∃ u ∈ S.ord₂, S.ord₂.idxOf u = k ∧ S.par₂ u = some p ∧ q ∈ S.L₂ u :=
    ⟨S.ord₂.idxOf c, c, hc, rfl, hpar, hqc⟩
  obtain ⟨c', hc'_mem, hc'_idx, hc'_par, hc'_L₂⟩ := Nat.find_spec hex
  have hle : S.ord₂.idxOf c' ≤ S.ord₂.idxOf c := hc'_idx ▸ Nat.find_min' hex ⟨c, hc, rfl, hpar, hqc⟩
  refine ⟨c', hc'_mem, hc'_par, hle, (mem_dedup_some A hT a hc'_mem hc'_par).mpr
    ⟨hc'_L₂, hqp, fun u hu hup hult hqu => ?_⟩⟩
  have huL₂ : q ∈ S.L₂ u := dedup_subset_L₂ A hT a u hqu
  have hlt : S.ord₂.idxOf u < Nat.find hex := hc'_idx ▸ hult
  exact Nat.find_min hex hlt ⟨u, hu, rfl, hup, huL₂⟩

private theorem pruned_apply_none {T : SafraTree n} (a : Symbol) {v : Fin (2 * n)}
    (hv : v ∈ (mkSpawn A T a).ord₂) (hnone : (mkSpawn A T a).par₂ v = none) :
    prunedNodes (mkSpawn A T a) (dedupLabels (mkSpawn A T a)) v = false := by
  rw [prunedNodes, foldUpdate_apply_mem _ _ (spawn_ord₂_nodup A T a) hv, hnone]

private theorem pruned_apply_some {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    {v p : Fin (2 * n)} (hv : v ∈ (mkSpawn A T a).ord₂)
    (hpar : (mkSpawn A T a).par₂ v = some p) :
    prunedNodes (mkSpawn A T a) (dedupLabels (mkSpawn A T a)) v =
      (isGreenNode (mkSpawn A T a) (dedupLabels (mkSpawn A T a)) p ||
       prunedNodes (mkSpawn A T a) (dedupLabels (mkSpawn A T a)) p) := by
  set S := mkSpawn A T a
  have hnd := spawn_ord₂_nodup A T a
  obtain ⟨hp_mem, hp_lt⟩ := spawn_parent_lt A hT a hv hpar
  let g : (Fin (2 * n) → Bool) → Fin (2 * n) → Bool := fun acc w =>
    match S.par₂ w with
    | none => false
    | some p' => isGreenNode S (dedupLabels S) p' || acc p'
  change foldUpdate g (fun _ => false) S.ord₂ v = _
  rw [foldUpdate_apply_mem g (fun _ => false) hnd hv]
  dsimp only [g]
  rw [hpar]
  dsimp only
  have hp_eq : foldUpdate g (fun _ => false) (S.ord₂.take (S.ord₂.idxOf v)) p =
      prunedNodes S (dedupLabels S) p := by
    rw [foldUpdate_prefix_apply g (fun _ => false) hnd]
    simp only [hp_mem, hp_lt, and_self, ↓reduceIte]
    rfl
  rw [hp_eq]

private theorem survivesNode_mem_ord₂ (S : SpawnData n) {v : Fin (2 * n)}
    (hv : survivesNode S v = true) : v ∈ S.ord₂ := by
  by_contra hnot
  have hne : (dedupLabels S v).Nonempty :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  rw [dedup_notMem S hnot] at hne
  exact Finset.not_nonempty_empty hne

private theorem survivesNode_parent {T : SafraTree n} (hT : WellFormed T) (a : Symbol)
    {v p : Fin (2 * n)} (hv : survivesNode (mkSpawn A T a) v = true)
    (hpar : (mkSpawn A T a).par₂ v = some p) :
    survivesNode (mkSpawn A T a) p = true ∧
      isGreenNode (mkSpawn A T a) (dedupLabels (mkSpawn A T a)) p = false := by
  let S := mkSpawn A T a
  have hv_mem := survivesNode_mem_ord₂ S hv
  have hv_ne : (dedupLabels S v).Nonempty := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  have hv_np : prunedNodes S (dedupLabels S) v = false := by
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp hv).2
  rw [pruned_apply_some A hT a hv_mem hpar, Bool.or_eq_false_iff] at hv_np
  have hp_ne : (dedupLabels S p).Nonempty := by
    obtain ⟨q, hq⟩ := hv_ne
    exact ⟨q, ((mem_dedup_some A hT a hv_mem hpar).mp hq).2.1⟩
  refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hp_ne, ?_⟩, hv_np.1⟩
  rw [hv_np.2]
  rfl

private theorem wellFormed_safraStep {T : SafraTree n} (hT : WellFormed T) (a : Symbol) :
    WellFormed (safraStep A T a) := by
  let S := mkSpawn A T a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [safraStep, List.mem_filter]
    by_cases hsv : survivesNode (mkSpawn A T a) v = true
    · simp only [hsv, survivesNode_mem_ord₂ (mkSpawn A T a) hsv, and_self, ↓reduceIte, true_iff]
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hsv).1
    · simp only [Bool.not_eq_true] at hsv
      simp only [hsv, Bool.false_eq_true, and_false, ↓reduceIte, Finset.not_nonempty_empty]
  · intro v hv
    simp only [safraStep, List.mem_filter] at hv ⊢
    have hsv : survivesNode (mkSpawn A T a) v = false :=
      Bool.eq_false_iff.mpr fun h => hv ⟨survivesNode_mem_ord₂ S h, h⟩
    simp only [hsv, Bool.false_eq_true, ↓reduceIte]
  · intro v p hpar
    simp only [safraStep] at hpar
    split_ifs at hpar with hsv
    obtain ⟨hp_mem, hp_lt⟩ := spawn_parent_lt A hT a (survivesNode_mem_ord₂ S hsv) hpar
    have hp_surv := (survivesNode_parent A hT a hsv hpar).1
    exact ⟨List.mem_filter.mpr ⟨hp_mem, hp_surv⟩, idxOf_filter_lt (survivesNode S) hp_surv hp_lt⟩
  · intro v p hpar
    simp only [safraStep] at hpar ⊢
    split_ifs at hpar with hsv
    simp only [hsv, (survivesNode_parent A hT a hsv hpar).1, ↓reduceIte]
    exact fun q hq => ((mem_dedup_some A hT a (survivesNode_mem_ord₂ S hsv) hpar).mp hq).2.1
  · intro u v p huv hpu hpv
    simp only [safraStep] at hpu hpv ⊢
    split_ifs at hpu with hsu
    split_ifs at hpv with hsv
    simp only [hsu, hsv, ↓reduceIte, Finset.disjoint_left]
    have hu_mem := survivesNode_mem_ord₂ S hsu
    have hv_mem := survivesNode_mem_ord₂ S hsv
    intro q hqu hqv
    rcases lt_or_gt_of_ne (mt (List.idxOf_inj hu_mem).mp huv) with hlt | hgt
    · exact ((mem_dedup_some A hT a hv_mem hpv).mp hqv).2.2 u hu_mem hpu hlt hqu
    · exact ((mem_dedup_some A hT a hu_mem hpu).mp hqu).2.2 v hv_mem hpv hgt hqv
  · intro u v hu hv hpu hpv
    simp only [safraStep, List.mem_filter] at hu hv hpu hpv
    simp only [hu.2, hv.2, ↓reduceIte] at hpu hpv
    exact spawn_root_unique A hT a hu.1 hv.1 hpu hpv
  · intro v hv
    simp only [safraStep, List.mem_filter] at hv ⊢
    have hv_ne : (dedupLabels S v).Nonempty := of_decide_eq_true (Bool.and_eq_true_iff.mp hv.2).1
    by_cases hgr : isGreenNode S (dedupLabels S) v = true
    · obtain ⟨q, hq⟩ := hv_ne
      refine ⟨q, by simpa only [hv.2, ↓reduceIte] using hq, fun c hcpar => ?_⟩
      split_ifs at hcpar with hsc
      exact absurd (survivesNode_parent A hT a hsc hcpar).2
        (by rw [show isGreenNode _ _ v = true from hgr]; exact Bool.noConfusion)
    · rw [isGreenNode_eq_true_iff] at hgr
      push Not at hgr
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
      ∃ q₀ ∈ A.start, HasRunSeg A xs 0 t q₀ q := by
  intro t
  induction t with
  | zero =>
    intro u q hq
    simp only [DA.run_zero, safraRabin, initTree] at hq
    split_ifs at hq with hne
    · dsimp only at hq
      split_ifs at hq with hu
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨q, hq, hasRunSeg_refl A xs 0 q⟩
      · exact (Finset.notMem_empty q hq).elim
    · exact (Finset.notMem_empty q hq).elim
  | succ t ih =>
    intro u q' hq'
    have hT := safraRabin_wellFormed A hn xs t
    set T := (safraRabin A hn).run xs t
    rw [DA.run_succ] at hq'
    simp only [safraRabin, safraStep] at hq'
    split_ifs at hq' with hsu
    · have hL₂ : q' ∈ (mkSpawn A T (xs t)).L₂ u := dedup_subset_L₂ A hT (xs t) u hq'
      by_cases hnew : u ∈ (mkSpawn A T (xs t)).pairs.map Prod.snd
      · obtain ⟨⟨p, c⟩, hpc, rfl⟩ := List.mem_map.mp hnew
        rw [(spawn_new_par₂ A T (xs t) hpc).2] at hL₂
        obtain ⟨q, hq, htr⟩ := (mem_post A).mp (Finset.mem_inter.mp hL₂).1
        obtain ⟨q₀, hq₀, hseg⟩ := ih p q hq
        exact ⟨q₀, hq₀, hasRunSeg_step (Nat.zero_le t) hseg htr⟩
      · have hnone := find?_pair_none_of_notMem A T (xs t) hnew
        simp only [mkSpawn] at hL₂ hnone
        rw [hnone] at hL₂
        obtain ⟨q, hq, htr⟩ := (mem_post A).mp hL₂
        obtain ⟨q₀, hq₀, hseg⟩ := ih u q hq
        exact ⟨q₀, hq₀, hasRunSeg_step (Nat.zero_le t) hseg htr⟩
    · exact (Finset.notMem_empty q' hq').elim

private theorem label_step_subset_of_active (hn : 0 < n) (xs : ωSequence Symbol)
    {v : Fin (2 * n)} {t : ℕ}
    (hv : v ∈ ((safraRabin A hn).run xs t).order) :
    ((safraRabin A hn).run xs (t + 1)).label v ⊆
      post A (((safraRabin A hn).run xs t).label v) (xs t) := by
  have hT := safraRabin_wellFormed A hn xs t
  set T := (safraRabin A hn).run xs t
  intro q' hq'
  rw [DA.run_succ] at hq'
  simp only [safraRabin, safraStep] at hq'
  split_ifs at hq' with hsv
  · have hL₂ := dedup_subset_L₂ A hT (xs t) v hq'
    rwa [(spawn_old_par₂ A T (xs t) hv).2] at hL₂
  · exact (Finset.notMem_empty q' hq').elim

private theorem label_reachable_between (hn : 0 < n) (xs : ωSequence Symbol)
    {v : Fin (2 * n)} {K t₁ : ℕ} (hK : K ≤ t₁)
    (hact : ∀ s ≥ K, v ∈ ((safraRabin A hn).run xs s).order) :
    ∀ t ≥ t₁, ∀ q' ∈ ((safraRabin A hn).run xs t).label v,
      ∃ q ∈ ((safraRabin A hn).run xs t₁).label v, HasRunSeg A xs t₁ t q q' := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro q' hq'
    exact ⟨q', hq', hasRunSeg_refl A xs t₁ q'⟩
  | succ t ht ih =>
    intro q' hq'
    have hsub := label_step_subset_of_active A hn xs (hact t (le_trans hK ht))
    obtain ⟨q'', hq'', htr⟩ := (mem_post A).mp (hsub hq')
    obtain ⟨q, hq, hseg⟩ := ih q'' hq''
    exact ⟨q, hq, hasRunSeg_step ht hseg htr⟩

private theorem no_children_of_marked (hn : 0 < n) (xs : ωSequence Symbol)
    {v : Fin (2 * n)} {t : ℕ} (hmark : v ∈ ((safraRabin A hn).run xs t).marked) :
    ∀ c, ((safraRabin A hn).run xs t).parent c ≠ some v := by
  cases t with
  | zero =>
    simp only [DA.run_zero, safraRabin, initTree] at hmark
    split_ifs at hmark <;> exact (Finset.notMem_empty v hmark).elim
  | succ t =>
    intro c hcpar
    have hT := safraRabin_wellFormed A hn xs t
    rw [DA.run_succ] at hmark hcpar
    set T := (safraRabin A hn).run xs t
    simp only [safraRabin, safraStep, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true] at hmark hcpar
    split_ifs at hcpar with hsc
    exact absurd (survivesNode_parent A hT (xs t) hsc hcpar).2
      (by simp only [hmark.2, Bool.true_eq_false, not_false_eq_true])

private theorem marked_step_hasAccSeg (hn : 0 < n) (xs : ωSequence Symbol)
    {v : Fin (2 * n)} {K t₁ t₂ : ℕ} (hK : K ≤ t₁) (ht12 : t₁ < t₂)
    (hact : ∀ s ≥ K, v ∈ ((safraRabin A hn).run xs s).order)
    (hm₁ : v ∈ ((safraRabin A hn).run xs t₁).marked)
    (hm₂ : v ∈ ((safraRabin A hn).run xs t₂).marked) :
    ∀ q' ∈ ((safraRabin A hn).run xs t₂).label v,
      ∃ q ∈ ((safraRabin A hn).run xs t₁).label v, HasAccSeg A xs t₁ t₂ q q' := by
  let Good : ℕ → Fin n → Prop := fun t q' =>
    ∃ q ∈ ((safraRabin A hn).run xs t₁).label v, HasAccSeg A xs t₁ t q q'
  have hstep_L₃ : ∀ {t : ℕ} (ht : t₁ ≤ t),
      (∀ c, ((safraRabin A hn).run xs t).parent c = some v →
        ∀ q' ∈ ((safraRabin A hn).run xs t).label c, Good t q') →
      ∀ c ∈ (mkSpawn A ((safraRabin A hn).run xs t) (xs t)).ord₂,
        (mkSpawn A ((safraRabin A hn).run xs t) (xs t)).par₂ c = some v →
        ∀ q' ∈ dedupLabels (mkSpawn A ((safraRabin A hn).run xs t) (xs t)) c,
          Good (t + 1) q' := by
    intro t ht ih c hc hcpar q' hq'
    have hT := safraRabin_wellFormed A hn xs t
    set T := (safraRabin A hn).run xs t
    have hL₂ := dedup_subset_L₂ A hT (xs t) c hq'
    rcases List.mem_append.mp hc with hc_old | hc_new
    · obtain ⟨hpar_eq, hL₂_eq⟩ := spawn_old_par₂ A T (xs t) hc_old
      rw [hpar_eq] at hcpar
      rw [hL₂_eq] at hL₂
      obtain ⟨q'', hq'', htr⟩ := (mem_post A).mp hL₂
      obtain ⟨q, hq, hseg⟩ := ih c hcpar q'' hq''
      exact ⟨q, hq, hasAccSeg_step hseg htr⟩
    · obtain ⟨⟨p, c'⟩, hpc, rfl⟩ := List.mem_map.mp hc_new
      obtain ⟨hpar_eq, hL₂_eq⟩ := spawn_new_par₂ A T (xs t) hpc
      rw [hpar_eq] at hcpar
      injection hcpar with hpv
      subst hpv
      rw [hL₂_eq, Finset.mem_inter, mem_post, mem_accSet] at hL₂
      obtain ⟨⟨q'', hq'', htr⟩, hacc⟩ := hL₂
      obtain ⟨q, hq, hseg⟩ := label_reachable_between A hn xs hK hact t ht q'' hq''
      exact ⟨q, hq, hasAccSeg_of_run_step ht hseg htr hacc⟩
  have hinv : ∀ t ≥ t₁, ∀ c, ((safraRabin A hn).run xs t).parent c = some v →
      ∀ q' ∈ ((safraRabin A hn).run xs t).label c, Good t q' := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro c hcpar
      exact (no_children_of_marked A hn xs hm₁ c hcpar).elim
    | succ t ht ih =>
      intro c hcpar q' hq'
      rw [DA.run_succ] at hcpar hq'
      set T := (safraRabin A hn).run xs t
      simp only [safraRabin, safraStep] at hcpar hq'
      split_ifs at hcpar with hsc
      simp only [hsc, ↓reduceIte] at hq'
      exact hstep_L₃ ht ih c (survivesNode_mem_ord₂ _ hsc) hcpar q' hq'
  cases t₂ with
  | zero => omega
  | succ t =>
    intro q' hq'
    have ht : t₁ ≤ t := by omega
    rw [DA.run_succ] at hm₂ hq'
    set T := (safraRabin A hn).run xs t
    simp only [safraRabin, safraStep, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true] at hm₂ hq'
    simp only [hm₂.1, ↓reduceIte] at hq'
    have hgr := (isGreenNode_eq_true_iff _ _ _).mp hm₂.2
    obtain ⟨c, hc_mem, hcpar, hqc⟩ := hgr.2 q' hq'
    exact hstep_L₃ ht (hinv t ht) c hc_mem hcpar q' hqc

private theorem safraRabin_sound (hn : 0 < n) {xs : ωSequence Symbol}
    (hacc : xs ∈ language (safraRabin A hn)) : xs ∈ language A := by
  obtain ⟨p, hp_mem, hinf, hev⟩ := hacc
  obtain ⟨v, rfl⟩ := hp_mem
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  have hact : ∀ s ≥ K, v ∈ ((safraRabin A hn).run xs s).order := fun s hs => by
    have := hK s hs
    simpa only [Set.mem_ofPred_eq, not_not] using this
  have hinfK : ∃ᶠ k in atTop, K ≤ k ∧ v ∈ ((safraRabin A hn).run xs k).marked :=
    hinf.and_eventually (eventually_ge_atTop K) |>.mono fun _ ⟨h1, h2⟩ => ⟨h2, h1⟩
  obtain ⟨m, hm_mono, hm_prop⟩ := ωSequence.frequently_iff_strictMono.mp hinfK
  let L : ℕ → Set (Fin n) := fun j => (((safraRabin A hn).run xs (m j)).label v : Set (Fin n))
  let E : ℕ → Fin n → Fin n → Prop := fun j q₁ q₂ => HasAccSeg A xs (m j) (m (j + 1)) q₁ q₂
  have hL_ne : ∀ j, (L j).Nonempty := fun j =>
    Finset.coe_nonempty.mpr
      ((safraRabin_wellFormed A hn xs (m j)).active_iff v |>.mp (hact (m j) (hm_prop j).1))
  have hpred : ∀ j q', q' ∈ L (j + 1) → ∃ q ∈ L j, E j q q' := fun j q' hq' =>
    marked_step_hasAccSeg A hn xs (hm_prop j).1 (hm_mono (Nat.lt_succ_self j)) hact
      (hm_prop j).2 (hm_prop (j + 1)).2 q' hq'
  obtain ⟨q, hqL, hqE⟩ := exists_inf_chain hL_ne hpred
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
    have h0 : ss 0 ∈ (Finset.univ.filter (· ∈ A.start) : Finset (Fin n)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hrun.start
    have hne : (Finset.univ.filter (· ∈ A.start) : Finset (Fin n)).Nonempty := ⟨ss 0, h0⟩
    simp only [DA.run_zero, safraRabin, initTree, hne, ↓reduceIte]
    exact ⟨List.mem_singleton_self r₀, trivial, by simpa only [r₀, ↓reduceIte] using h0⟩
  | succ t ih =>
    obtain ⟨hr_ord, hr_par, hss⟩ := ih
    rw [DA.run_succ]
    let T := (safraRabin A hn).run xs t
    let S := mkSpawn A T (xs t)
    have hr_ord₂ : r₀ ∈ S.ord₂ := List.mem_append_left _ hr_ord
    obtain ⟨hpar₂, hL₂⟩ := spawn_old_par₂ A T (xs t) hr_ord
    rw [hr_par] at hpar₂
    have hL₃ : dedupLabels S r₀ = S.L₂ r₀ := dedup_apply_none A (xs t) hr_ord₂ hpar₂
    have hss_L₃ : ss (t + 1) ∈ dedupLabels S r₀ := by
      rw [hL₃, hL₂, mem_post]
      exact ⟨ss t, hss, hrun.trans t⟩
    have hpr : prunedNodes S (dedupLabels S) r₀ = false :=
      pruned_apply_none A (xs t) hr_ord₂ hpar₂
    have hsurv : survivesNode S r₀ = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨ss (t + 1), hss_L₃⟩, by rw [hpr]; rfl⟩
    refine ⟨List.mem_filter.mpr ⟨hr_ord₂, hsurv⟩, ?_, ?_⟩
    · change (if survivesNode S r₀ = true then S.par₂ r₀ else none) = none
      simp only [hsurv, ↓reduceIte]
      exact hpar₂
    · change ss (t + 1) ∈ if survivesNode S r₀ = true then dedupLabels S r₀ else ∅
      simp only [hsurv, ↓reduceIte]
      exact hss_L₃

private theorem not_pruned_of_active_succ (hn : 0 < n) (xs : ωSequence Symbol)
    {v : Fin (2 * n)} {t : ℕ}
    (hv_next : v ∈ ((safraRabin A hn).run xs (t + 1)).order)
    (hv_unmarked : v ∉ ((safraRabin A hn).run xs (t + 1)).marked) :
    let S := mkSpawn A ((safraRabin A hn).run xs t) (xs t)
    isGreenNode S (dedupLabels S) v = false ∧ prunedNodes S (dedupLabels S) v = false := by
  rw [DA.run_succ] at hv_next hv_unmarked
  set T := (safraRabin A hn).run xs t
  set S := mkSpawn A T (xs t)
  simp only [safraRabin, safraStep, List.mem_filter, Finset.mem_filter, Finset.mem_univ,
    true_and, Bool.and_eq_true] at hv_next hv_unmarked
  have hsurv : survivesNode S v = true := hv_next.2
  have hpr : prunedNodes S (dedupLabels S) v = false := by
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp hsurv).2
  have hgr : isGreenNode S (dedupLabels S) v = false := by
    by_contra h
    exact hv_unmarked ⟨hsurv, Bool.eq_true_of_not_eq_false h⟩
  exact ⟨hgr, hpr⟩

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
  have hT := safraRabin_wellFormed A hn xs t
  have hT1 := safraRabin_wellFormed A hn xs (t + 1)
  have hv_ord1 : v ∈ ((safraRabin A hn).run xs (t + 1)).order := (hT1.active_iff v).mpr ⟨q, hv_t1⟩
  obtain ⟨hv_ng, hv_np⟩ := not_pruned_of_active_succ A hn xs hv_ord1 hunm
  rw [DA.run_succ] at hv_t1 ⊢
  set T := (safraRabin A hn).run xs t
  set S := mkSpawn A T (xs t)
  have hv_L₃ : q ∈ dedupLabels S v := by
    simp only [safraRabin, safraStep] at hv_t1
    split_ifs at hv_t1
    · exact hv_t1
    · exact (Finset.notMem_empty _ hv_t1).elim
  obtain ⟨c, hc_ord₂, hc_par, hc_idx_le, hc_L₃⟩ :=
    dedup_cover_child A hT (xs t) hc₀_ord₂ hc₀_par hv_L₃ hc₀_L₂
  have hc_pr : prunedNodes S (dedupLabels S) c = false := by
    rw [pruned_apply_some A hT (xs t) hc_ord₂ hc_par, hv_ng, hv_np]; rfl
  have hc_surv : survivesNode S c = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨q, hc_L₃⟩, by rw [hc_pr]; rfl⟩
  refine ⟨c, List.mem_filter.mpr ⟨hc_ord₂, hc_surv⟩, ?_, ?_, hc_ord₂, hc_idx_le⟩
  · simp only [safraRabin, safraStep]
    rw [show survivesNode (mkSpawn A T (xs t)) c = true from hc_surv]
    simp only [↓reduceIte]; exact hc_par
  · simp only [safraRabin, safraStep]
    rw [show survivesNode (mkSpawn A T (xs t)) c = true from hc_surv]
    simp only [↓reduceIte]; exact hc_L₃

private theorem exists_child_at_accept (hn : 0 < n) {xs : ωSequence Symbol} {ss : ωSequence (Fin n)}
    (hrun : A.Run xs ss) {v : Fin (2 * n)} {t : ℕ}
    (hss_t : ss t ∈ ((safraRabin A hn).run xs t).label v)
    (hss_t1 : ss (t + 1) ∈ ((safraRabin A hn).run xs (t + 1)).label v)
    (hacc : ss (t + 1) ∈ A.accept)
    (hunm : v ∉ ((safraRabin A hn).run xs (t + 1)).marked) :
    ∃ c ∈ ((safraRabin A hn).run xs (t + 1)).order,
      ((safraRabin A hn).run xs (t + 1)).parent c = some v ∧
      ss (t + 1) ∈ ((safraRabin A hn).run xs (t + 1)).label c := by
  have hT := safraRabin_wellFormed A hn xs t
  set T := (safraRabin A hn).run xs t
  have hv_ord : v ∈ T.order := (hT.active_iff v).mpr ⟨ss t, hss_t⟩
  have hacc_mem : ss (t + 1) ∈ post A (T.label v) (xs t) ∩ accSet A :=
    Finset.mem_inter.mpr ⟨(mem_post A).mpr ⟨ss t, hss_t, hrun.trans t⟩, (mem_accSet A).mpr hacc⟩
  obtain ⟨c₀, hvc₀⟩ := spawn_mem_pairs_of_acc A hT (xs t) hv_ord ⟨ss (t + 1), hacc_mem⟩
  have hc₀_ord₂ : c₀ ∈ (mkSpawn A T (xs t)).ord₂ :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(v, c₀), hvc₀, rfl⟩)
  obtain ⟨hc₀_par, hc₀_L₂⟩ := spawn_new_par₂ A T (xs t) hvc₀
  obtain ⟨c, hc_mem, hc_par, hc_ss, _, _⟩ :=
    surviving_child_of_L₂ A hn hss_t1 hunm hc₀_ord₂ hc₀_par (hc₀_L₂ ▸ hacc_mem)
  exact ⟨c, hc_mem, hc_par, hc_ss⟩

private theorem child_step_older (hn : 0 < n) {xs : ωSequence Symbol} {ss : ωSequence (Fin n)}
    (hrun : A.Run xs ss) {v c : Fin (2 * n)} {t : ℕ}
    (hv_t1 : ss (t + 1) ∈ ((safraRabin A hn).run xs (t + 1)).label v)
    (hunm : v ∉ ((safraRabin A hn).run xs (t + 1)).marked)
    (hc_par : ((safraRabin A hn).run xs t).parent c = some v)
    (hc_ss : ss t ∈ ((safraRabin A hn).run xs t).label c) :
    ∃ c' ∈ ((safraRabin A hn).run xs (t + 1)).order,
      ((safraRabin A hn).run xs (t + 1)).parent c' = some v ∧
      ss (t + 1) ∈ ((safraRabin A hn).run xs (t + 1)).label c' ∧
      ((safraRabin A hn).run xs (t + 1)).order.idxOf c' ≤
        ((safraRabin A hn).run xs t).order.idxOf c ∧
      (c' ≠ c → ((safraRabin A hn).run xs (t + 1)).order.idxOf c' <
        ((safraRabin A hn).run xs t).order.idxOf c) := by
  have hT := safraRabin_wellFormed A hn xs t
  set T := (safraRabin A hn).run xs t
  have hc_ord : c ∈ T.order := (hT.active_iff c).mpr ⟨ss t, hc_ss⟩
  have hc_ord₂ : c ∈ (mkSpawn A T (xs t)).ord₂ := List.mem_append_left _ hc_ord
  obtain ⟨hc_par₂, hc_L₂⟩ := spawn_old_par₂ A T (xs t) hc_ord
  have hss_L₂ : ss (t + 1) ∈ (mkSpawn A T (xs t)).L₂ c := by
    rw [hc_L₂, mem_post]; exact ⟨ss t, hc_ss, hrun.trans t⟩
  obtain ⟨c', hc'_mem, hc'_par, hc'_ss, hc'_ord₂, hc'_idx_le⟩ :=
    surviving_child_of_L₂ A hn hv_t1 hunm hc_ord₂ (hc_par₂.trans hc_par) hss_L₂
  have hidx_filt : ((safraRabin A hn).run xs (t + 1)).order.idxOf c' ≤
      (mkSpawn A T (xs t)).ord₂.idxOf c' := by
    rw [DA.run_succ] at hc'_mem ⊢
    exact idxOf_filter_le _ (List.mem_filter.mp hc'_mem).2
  have hidx_c : (mkSpawn A T (xs t)).ord₂.idxOf c = T.order.idxOf c :=
    List.idxOf_append_of_mem hc_ord
  refine ⟨c', hc'_mem, hc'_par, hc'_ss, le_trans hidx_filt (hidx_c ▸ hc'_idx_le), fun hne => ?_⟩
  have hidx_ne : (mkSpawn A T (xs t)).ord₂.idxOf c' ≠ (mkSpawn A T (xs t)).ord₂.idxOf c :=
    mt (List.idxOf_inj hc'_ord₂).mp hne
  exact lt_of_le_of_lt hidx_filt (lt_of_le_of_ne (hidx_c ▸ hc'_idx_le) (hidx_c ▸ hidx_ne))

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
  cases ht_eq : t_acc with
  | zero => omega
  | succ t₀ =>
    have ht₀ : T₀ ≤ t₀ := by omega
    obtain ⟨c₀, _, hc₀_par, hc₀_ss⟩ := exists_child_at_accept A hn hrun
      (hss t₀ ht₀) (hss (t₀ + 1) (by omega)) (ht_eq ▸ hacc) (hunm (t₀ + 1) (by omega))
    let stepChild : (d : ℕ) →
        {c : Fin (2 * n) // ((safraRabin A hn).run xs (t₀ + 1 + d)).parent c = some v ∧
          ss (t₀ + 1 + d) ∈ ((safraRabin A hn).run xs (t₀ + 1 + d)).label c} :=
      Nat.rec ⟨c₀, hc₀_par, hc₀_ss⟩ fun d prev =>
        let hex := child_step_older A hn hrun (hss _ (by omega))
          (hunm _ (by omega)) prev.property.1 prev.property.2
        ⟨Classical.choose hex, (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).2.2.1⟩
    let cseq : ℕ → Fin (2 * n) := fun d => (stepChild d).val
    let f : ℕ → ℕ := fun d => ((safraRabin A hn).run xs (t₀ + 1 + d)).order.idxOf (cseq d)
    have hf_step : ∀ d, f (d + 1) ≤ f d ∧ (cseq (d + 1) ≠ cseq d → f (d + 1) < f d) := by
      intro d
      have hspec := Classical.choose_spec (child_step_older A hn hrun
        (hss (t₀ + 1 + d + 1) (by omega))
        (hunm (t₀ + 1 + d + 1) (by omega)) (stepChild d).property.1 (stepChild d).property.2)
      exact ⟨hspec.2.2.2.1, hspec.2.2.2.2⟩
    have hmin_ex : ∃ m : ℕ, ∃ d : ℕ, f d = m := ⟨f 0, 0, rfl⟩
    obtain ⟨d₁, hd₁⟩ := Nat.find_spec hmin_ex
    have hconst : ∀ k : ℕ, cseq (d₁ + k) = cseq d₁ ∧ f (d₁ + k) = f d₁ := by
      intro k
      induction k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k ih =>
        rw [← Nat.add_assoc]
        have hle : f (d₁ + k + 1) ≤ f (d₁ + k) := (hf_step (d₁ + k)).1
        have hmin : f d₁ ≤ f (d₁ + k + 1) := hd₁ ▸ Nat.find_min' hmin_ex ⟨d₁ + k + 1, rfl⟩
        refine ⟨by_contra fun hne => ?_, by omega⟩
        have hlt := (hf_step (d₁ + k)).2 (ih.1 ▸ hne)
        omega
    refine ⟨cseq d₁, t₀ + 1 + d₁, by omega, fun t ht => ?_⟩
    set k := t - (t₀ + 1 + d₁)
    have hdiff : t₀ + 1 + (d₁ + k) = t := by omega
    have hprop := (stepChild (d₁ + k)).property
    have hc_eq : (stepChild (d₁ + k)).val = cseq d₁ := (hconst k).1
    rw [hc_eq] at hprop
    rwa [hdiff] at hprop

private theorem safraRabin_complete (hn : 0 < n) {xs : ωSequence Symbol}
    (hmem : xs ∈ language A) : xs ∈ language (safraRabin A hn) := by
  obtain ⟨ss, hrun, hinf⟩ := hmem
  by_contra hnot
  have hfin_mark : ∀ v : Fin (2 * n),
      (∀ᶠ t in atTop, v ∈ ((safraRabin A hn).run xs t).order) →
      ∃ T, ∀ t ≥ T, v ∉ ((safraRabin A hn).run xs t).marked := by
    intro v hact
    by_contra hall
    push Not at hall
    refine hnot ⟨({T | v ∈ T.marked}, {T | v ∉ T.order}), ⟨v, rfl⟩,
      frequently_atTop.mpr hall, hact.mono fun _ h => not_not.mpr h⟩
  have hchain : ∀ d : ℕ, ∃ (vs : Fin (d + 1) → Fin (2 * n)) (Td : ℕ),
      (∀ t ≥ Td, ∀ i : Fin (d + 1), ss t ∈ ((safraRabin A hn).run xs t).label (vs i)) ∧
      (∀ t ≥ Td, ∀ i : Fin d,
        ((safraRabin A hn).run xs t).parent (vs i.succ) = some (vs i.castSucc)) ∧
      (∀ t ≥ Td, vs (Fin.last d) ∉ ((safraRabin A hn).run xs t).marked) := by
    intro d
    induction d with
    | zero =>
      let r₀ : Fin (2 * n) := ⟨0, by omega⟩
      have hroot := root_contains_run A hn hrun
      obtain ⟨T₀, hT₀⟩ := hfin_mark r₀ (Eventually.of_forall fun t => (hroot t).1)
      refine ⟨fun _ => r₀, T₀, fun t _ _ => (hroot t).2.2, fun _ _ i => i.elim0, hT₀⟩
    | succ d ih =>
      obtain ⟨vs, Td, hss, hpar, hunm⟩ := ih
      obtain ⟨c, T₁, hT₁, hc⟩ := exists_stable_child A hn hrun hinf
        (fun t ht => hss t ht (Fin.last d)) hunm
      obtain ⟨T₂, hT₂⟩ := hfin_mark c (eventually_atTop.mpr ⟨T₁, fun t ht =>
        (safraRabin_wellFormed A hn xs t).active_iff c |>.mpr ⟨ss t, (hc t ht).2⟩⟩)
      refine ⟨Fin.snoc vs c, max T₁ T₂,
        fun t ht => Fin.lastCases
          (by simpa only [Fin.snoc_last] using (hc t (le_trans (le_max_left _ _) ht)).2)
          (fun j => by
            simpa only [Fin.snoc_castSucc] using
              hss t (le_trans hT₁ (le_trans (le_max_left _ _) ht)) j),
        fun t ht => Fin.lastCases
          (by
            simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] using
              (hc t (le_trans (le_max_left _ _) ht)).1)
          (fun j => by
            simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using
              hpar t (le_trans hT₁ (le_trans (le_max_left _ _) ht)) j),
        fun t ht => by simpa only [Fin.snoc_last] using hT₂ t (le_trans (le_max_right _ _) ht)⟩
  obtain ⟨vs, Tn, hss, hpar, _⟩ := hchain n
  have hWf := safraRabin_wellFormed A hn xs Tn
  set T := (safraRabin A hn).run xs Tn
  have hidx_ge : ∀ (k : ℕ) (hk : k ≤ n), k ≤ T.order.idxOf (vs ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : T.order.idxOf (vs ⟨k, by omega⟩) < T.order.idxOf (vs ⟨k + 1, by omega⟩) :=
        (hWf.parent_lt _ _ (hpar Tn le_rfl ⟨k, by omega⟩)).2
      have := ih (by omega)
      omega
  have hge := hidx_ge n le_rfl
  have hlt := List.idxOf_lt_length_of_mem
    ((hWf.active_iff _).mpr ⟨ss Tn, hss Tn le_rfl ⟨n, Nat.lt_succ_self n⟩⟩)
  have hbound := order_length_le hWf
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

private theorem bot_eq_da_rabin (Symbol : Type*) :
    ∃ (State : Type) (_ : Finite State) (da : DA.Rabin State Symbol),
      language da = (⊥ : ωLanguage Symbol) := by
  refine ⟨Unit, inferInstance, { tr := fun _ _ => (), start := (), pairs := ∅ }, ?_⟩
  apply ωLanguage.mem_ext
  intro xs
  simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, Set.mem_empty_iff_false, false_and,
    exists_false, ωLanguage.notMem_bot]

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
      let A : NA.Buchi (Fin (Fintype.card State)) Symbol := {
        Tr := fun s x t => na.Tr (e.symm s) x (e.symm t)
        start := e.symm ⁻¹' na.start
        accept := e.symm ⁻¹' na.accept
      }
      have hA : language A = language na := by
        apply ωLanguage.mem_ext
        intro xs
        constructor
        · rintro ⟨ss, ⟨h₀, hstep⟩, hacc⟩
          exact ⟨ss.map e.symm, ⟨h₀, fun k => hstep k⟩, hacc⟩
        · rintro ⟨ss, ⟨h₀, hstep⟩, hacc⟩
          exact ⟨ss.map e, ⟨by simpa [A] using h₀, fun k => by simpa [A] using hstep k⟩,
            by simpa [A] using hacc⟩
      refine ⟨Automata.Omega.Safra.SafraTree (Fintype.card State),
        Automata.Omega.Safra.finite_safraTree _,
        Automata.Omega.Safra.safraRabin A hn, ?_⟩
      rw [Automata.Omega.Safra.safraRabin_language_eq A hn, hA]
    · have hempty : IsEmpty State := Fintype.card_eq_zero_iff.mp (by omega)
      have hbot : language na = ⊥ := by
        apply ωLanguage.mem_ext
        intro xs
        simp only [ωLanguage.notMem_bot, iff_false]
        rintro ⟨ss, -, -⟩
        exact hempty.false (ss 0)
      rw [hbot]
      exact bot_eq_da_rabin Symbol
  · rintro ⟨State, hfin, da, rfl⟩
    exact IsRegular.iff_na_rabin.mpr ⟨State, hfin, da.toNARabin, da.toNARabin_language_eq⟩

/-- **McNaughton's theorem** [McNaughton1966, Safra1988, Thomas1990, Thomas1997]:
an ω-language over any alphabet `Symbol : Type*` is ω-regular if and only if it is accepted by a
finite-state deterministic Muller automaton. -/
theorem IsRegular.iff_da_muller {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (da : DA.Muller State Symbol), language da = p := by
  constructor
  · intro h
    obtain ⟨State, hfin, da, rfl⟩ := IsRegular.iff_da_rabin.mp h
    exact ⟨State, hfin, da.toMuller, da.toMuller_language_eq⟩
  · rintro ⟨State, hfin, da, rfl⟩
    exact IsRegular.iff_na_muller.mpr ⟨State, hfin, da.toNAMuller, da.toNAMuller_language_eq⟩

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
    let L : Fin (Nat.card da.pairs) → Language Symbol := fun i =>
      Acceptor.language (DA.FinAcc.mk da.toDA (e i).val.1)
    let M : Fin (Nat.card da.pairs) → Language Symbol := fun i =>
      Acceptor.language (DA.FinAcc.mk da.toDA (e i).val.2)
    refine ⟨Nat.card da.pairs, L, M, fun i =>
      ⟨Language.IsRegular.iff_dfa.mpr ⟨State, hfin, _, rfl⟩,
       Language.IsRegular.iff_dfa.mpr ⟨State, hfin, _, rfl⟩⟩, ?_⟩
    apply ωLanguage.mem_ext
    intro xs
    simp only [ωLanguage.mem_iSup, ωLanguage.mem_inf, ωLanguage.mem_compl, L, M,
      ← DA.buchi_eq_finAcc_omegaLim]
    change (∃ p ∈ da.pairs, (∃ᶠ k in atTop, da.run xs k ∈ p.1) ∧
        ∀ᶠ k in atTop, da.run xs k ∉ p.2) ↔
      ∃ i, (∃ᶠ k in atTop, da.run xs k ∈ (e i).val.1) ∧
        ¬ ∃ᶠ k in atTop, da.run xs k ∈ (e i).val.2
    simp only [Filter.not_frequently]
    exact ⟨fun ⟨p, hp, h1, h2⟩ => ⟨e.symm ⟨p, hp⟩,
        by simpa only [Equiv.apply_symm_apply] using h1,
        by simpa only [Equiv.apply_symm_apply] using h2⟩,
      fun ⟨i, h1, h2⟩ => ⟨(e i).val, (e i).property, h1, h2⟩⟩
  · rintro ⟨n, L, M, hreg, rfl⟩
    rw [← iSup_univ]
    refine IsRegular.iSup fun i _ => (IsRegular.regular_omegaLim (hreg i).1).inf ?_
    obtain ⟨State, hfin, dfa, hM⟩ := Language.IsRegular.iff_dfa.mp (hreg i).2
    let db : DA.Buchi State Symbol := DA.Buchi.mk dfa.toDA dfa.accept
    have hdb : (M i)↗ω = language db := by
      rw [← hM, ← DA.buchi_eq_finAcc_omegaLim]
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
  let M : DA.Muller Bool Bool :=
    { tr := fun _ a => a, start := false, accept := {{false}} }
  have hM : language M = p := by
    apply ωLanguage.mem_ext
    intro xs
    change (M.run xs).infOcc = {false} ↔ ∀ᶠ k in atTop, xs k = false
    have hrun : ∀ k, M.run xs (k + 1) = xs k := fun _ => rfl
    constructor
    · intro h
      have hnt : true ∉ (M.run xs).infOcc := by rw [h]; simp only [Set.mem_singleton_iff,
        Bool.true_eq_false, not_false_eq_true]
      simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.not_frequently,
        eventually_atTop] at hnt
      obtain ⟨N, hN⟩ := hnt
      refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
      have := hN (k + 1) (by omega)
      rw [hrun k] at this
      cases hxk : xs k
      · rfl
      · exact (this hxk).elim
    · intro hev
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      ext b
      simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      cases b
      · simp only [iff_true]
        exact frequently_atTop.mpr fun K =>
          ⟨max K N + 1, by omega, by rw [hrun]; exact hN (max K N) (le_max_right _ _)⟩
      · simp only [Bool.true_eq_false, iff_false, Filter.not_frequently]
        refine eventually_atTop.mpr ⟨N + 1, fun k hk => ?_⟩
        cases k with
        | zero => omega
        | succ k => rw [hrun k, hN k (by omega)]; exact Bool.false_ne_true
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
