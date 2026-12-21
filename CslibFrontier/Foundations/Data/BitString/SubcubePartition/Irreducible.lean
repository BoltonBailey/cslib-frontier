/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Reindex
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Seed
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Select
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tight irreducible partitions with logarithmic codimension

Choose a partition of a cube of selector bits and give each of its cells one private data
bit. Replace one bit of a starting partition by the data bit chosen by the selectors.
A cell that leaves the replaced bit free still has a single copy. Every other cell has one
copy per selector cell. A subcube closed under taking intersecting cells can constrain at
most one data bit, and constraining even one determines the corresponding selector cell.

## Main definitions

* `Irreducible` means that every subcube which is a union of cells is the whole cube or a cell.

## Main results

* `IsPartition.irreducible_iff` characterizes irreducibility by the unions of subfamilies.
* `exists_irreducible` gives, on any cube of at least three coordinates, a tight irreducible
  partition with exactly `2 * n - 1` cells, each of codimension at most `Nat.clog 2 n + 3`.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment

variable {ι κ : Type*}

/-- In a partition, a subcube is a union of cells exactly when every cell it meets is
contained in it. Irreducibility requires every such subcube to be the whole cube or one cell. -/
@[expose] def Irreducible (P : Finset (PartialAssignment ι)) : Prop :=
  ∀ σ : PartialAssignment ι, (∀ ρ ∈ P, ∀ x, ρ.Agrees x → σ.Agrees x → ρ.Extends σ) →
    σ = PartialAssignment.empty ∨ σ ∈ P

private theorem extends_of_agrees {ρ σ : PartialAssignment ι}
    (h : ∀ x, ρ.Agrees x → σ.Agrees x) : ρ.Extends σ := fun i b hi => by
  have := h _ (ρ.agrees_fill fun _ => !b) i b hi
  cases he : ρ i <;> simp_all [fill]

private theorem eq_of_extends_agrees {ρ σ : PartialAssignment ι} (h : ρ.Extends σ)
    (ha : ∀ x, σ.Agrees x → ρ.Agrees x) : σ = ρ :=
  funext fun i => by cases he : σ i <;> cases hf : ρ i <;> grind [extends_of_agrees ha, Extends]

/-- Irreducibility is equivalent to forbidding a proper union of two or more cells from
being a subcube. The partial assignment fixing nothing represents the whole cube. -/
theorem IsPartition.irreducible_iff {P : Finset (PartialAssignment ι)} (hp : IsPartition P) :
    Irreducible P ↔ ∀ U ⊆ P, 2 ≤ U.card → ∀ σ : PartialAssignment ι,
      (∀ x, σ.Agrees x ↔ ∃ ρ ∈ U, ρ.Agrees x) → σ = PartialAssignment.empty := by
  classical
  refine ⟨fun hi U hu hn σ he => (hi σ fun ρ hρ x hx hs => extends_of_agrees fun y hy =>
      let ⟨_, ht, hz⟩ := (he x).1 hs
      (he y).2 ⟨ρ, (hp x).unique ⟨hρ, hx⟩ ⟨hu ht, hz⟩ ▸ ht, hy⟩).resolve_right fun hm =>
      Nat.not_le_of_gt (by omega : 1 < U.card) <| (card_le_card fun ρ hρ => mem_singleton.2 <|
        (hp _).unique ⟨hu hρ, ρ.agrees_fill fun _ => false⟩
          ⟨hm, (he _).2 ⟨ρ, hρ, ρ.agrees_fill fun _ => false⟩⟩).trans_eq (card_singleton σ),
    fun h σ hσ => ?_⟩
  let U := P.filter (·.Extends σ)
  have he (x) : σ.Agrees x ↔ ∃ ρ ∈ U, ρ.Agrees x :=
    ⟨fun hx => (hp x).elim fun ρ ⟨hρ, hy⟩ _ => ⟨ρ, mem_filter.2 ⟨hρ, hσ ρ hρ x hy hx⟩, hy⟩,
     fun ⟨_, hρ, hx⟩ => (mem_filter.1 hρ).2.agrees hx⟩
  exact if hn : 2 ≤ U.card then .inl (h U (filter_subset _ _) hn σ he)
  else let ⟨ρ, hρ, _⟩ := (he _).1 (σ.agrees_fill fun _ => false)
    .inr <| (eq_of_extends_agrees (mem_filter.1 hρ).2 fun x hx =>
      let ⟨τ, ht, hy⟩ := (he x).1 hx
      card_le_one.1 (by omega) ρ hρ τ ht ▸ hy) ▸ (mem_filter.1 hρ).1

-- The two points on a side of the square can be merged into one cell.
private example : ¬Irreducible seedTwo := by
  intro h
  have hs := h ![some false, none] (by decide)
  revert hs
  decide

private theorem irreducible_reindex {P : Finset (PartialAssignment ι)} (h : Irreducible P)
    (e : ι ≃ κ) : Irreducible (reindex e P) := fun σ hσ =>
  (h (σ ∘ e) fun ρ hρ x hx hs i b hi => by
    simpa using hσ (ρ ∘ e.symm) (by simp [Function.comp_assoc, hρ]) (x ∘ e.symm)
      (fun j => hx (e.symm j)) (fun j => by simpa using hs (e.symm j)) (e i) b hi).imp
    (fun he => funext fun j => by simpa using congrFun he (e.symm j)) mem_reindex.2

namespace Selector

variable {P : Finset (PartialAssignment (Option ι))} {S : Finset (PartialAssignment κ)}

/-- Project a word or subcube onto the original coordinates using data bit `l`. -/
private def project {α : Type*} (l : ↥S) (x : ι ⊕ κ ⊕ ↥S → α) : Option ι → α
  | some i => x (.inl i)
  | none => x (.inr (.inr l))

open Classical in
/-- One copy of an old cell. If the old bit is free, all copies coincide. -/
private noncomputable def copy (ρ : PartialAssignment (Option ι)) (l : ↥S) :
    PartialAssignment (ι ⊕ κ ⊕ ↥S)
  | .inl i => ρ (some i)
  | .inr (.inl j) => if ρ none = none then none else l.val j
  | .inr (.inr k) => if k = l then ρ none else none

open Classical in
private noncomputable def expand (P : Finset (PartialAssignment (Option ι)))
    (S : Finset (PartialAssignment κ)) : Finset (PartialAssignment (ι ⊕ κ ⊕ ↥S)) :=
  P.biUnion fun ρ => univ.image (copy (S := S) ρ)

private theorem mem_expand {τ : PartialAssignment (ι ⊕ κ ⊕ ↥S)} :
    τ ∈ expand P S ↔ ∃ ρ ∈ P, ∃ l : ↥S, copy ρ l = τ := by
  simp [expand]

private theorem copy_eq_of_free {ρ : PartialAssignment (Option ι)} (h : ρ none = none)
    (k l : ↥S) : copy ρ k = copy ρ l :=
  funext fun j => by rcases j with _ | _ | _ <;> simp [copy, h]

private theorem copy_agrees {ρ : PartialAssignment (Option ι)} {l : ↥S}
    {y : ι ⊕ κ ⊕ ↥S → Bool} :
    (copy ρ l).Agrees y ↔ ρ.Agrees (project l y) ∧
      (ρ none ≠ none → l.val.Agrees (fun j => y (.inr (.inl j)))) := by
  simp only [Agrees, Sum.forall, Option.forall, copy, project]
  grind

private theorem isPartition_expand (hP : IsPartition P) (hS : IsPartition S) :
    IsPartition (expand P S) := fun y => by
  obtain ⟨s, ⟨hs, hsy⟩, hu⟩ := hS fun j => y (.inr (.inl j))
  obtain ⟨ρ, ⟨hρ, hρy⟩, hv⟩ := hP (project ⟨s, hs⟩ y)
  refine ⟨copy ρ ⟨s, hs⟩, ⟨mem_expand.2 ⟨ρ, hρ, _, rfl⟩, copy_agrees.2 ⟨hρy, fun _ => hsy⟩⟩,
    fun _ ⟨hτ, hτy⟩ => ?_⟩
  obtain ⟨σ, hσ, k, rfl⟩ := mem_expand.1 hτ
  have hk : copy σ k = copy σ ⟨s, hs⟩ := if hn : σ none = none then copy_eq_of_free hn _ _
    else congrArg (copy σ) <| Subtype.ext <| hu _ ⟨k.property, (copy_agrees.1 hτy).2 hn⟩
  exact hk.trans <| congrArg (copy · ⟨s, hs⟩) <| hv _ ⟨hσ, (copy_agrees.1 (hk ▸ hτy)).1⟩

private theorem tight_expand (hP : Tight P) (hS : Tight S) (hne : S.Nonempty) :
    Tight (expand P S) := fun c => by
  obtain ⟨ρ, hρ, hn⟩ := hP none
  rcases c with i | j | k
  · obtain ⟨σ, hσ, hi⟩ := hP (some i)
    exact ⟨copy σ ⟨hne.choose, hne.choose_spec⟩, mem_expand.2 ⟨σ, hσ, _, rfl⟩, hi⟩
  · obtain ⟨s, hs, hj⟩ := hS j
    exact ⟨copy ρ ⟨s, hs⟩, mem_expand.2 ⟨ρ, hρ, _, rfl⟩, by simp [copy, hn, hj]⟩
  · exact ⟨copy ρ k, mem_expand.2 ⟨ρ, hρ, k, rfl⟩, by simp [copy, hn]⟩

private theorem project_copy (ρ : PartialAssignment (Option ι)) (l : ↥S) :
    project l (copy ρ l) = ρ :=
  funext fun | some _ => rfl | none => by simp [project, copy]

private theorem project_extends {l : ↥S} {ρ : PartialAssignment (Option ι)}
    {σ : PartialAssignment (ι ⊕ κ ⊕ ↥S)} (h : (copy ρ l).Extends σ) :
    ρ.Extends (project l σ) := fun
  | none, b, hb => by simpa [copy] using h (.inr (.inr l)) b hb
  | some i, b, hb => h (.inl i) b hb

/-- Once a union contains one copy at label `l`, every old cell meeting its projection
has its copy at `l` contained in the union. -/
private theorem copies_over_projection {σ : PartialAssignment (ι ⊕ κ ⊕ ↥S)}
    (hσ : ∀ δ ∈ expand P S, ∀ y, δ.Agrees y → σ.Agrees y → δ.Extends σ)
    {τ : PartialAssignment (Option ι)} {l : ↥S} (ht : (copy τ l).Extends σ)
    (ρ : PartialAssignment (Option ι)) (hρ : ρ ∈ P) (x : Option ι → Bool) (hx : ρ.Agrees x)
    (hp : Agrees (project l σ) x) : (copy ρ l).Extends σ := by
  let y := Sum.elim (x ∘ some) (Sum.elim (l.val.fill fun _ => false) fun _ : ↥S => x none)
  exact hσ _ (mem_expand.2 ⟨ρ, hρ, l, rfl⟩) y
    (copy_agrees.2 ⟨(funext fun | some _ => rfl | none => rfl : project l y = x) ▸ hx,
      fun _ => l.val.agrees_fill _⟩) fun
    | .inl i, b, hb => hp (some i) b hb
    | .inr (.inl j), b, hb =>
      l.val.agrees_fill (fun _ => false) j b (by grind [ht (.inr (.inl j)) b hb, copy])
    | .inr (.inr k), b, hb =>
      have hk : k = l := by grind [ht (.inr (.inr k)) b hb, copy]
      hp none b (hk ▸ hb)

/-- A constrained data bit forces the selector part of the union to use its label. -/
private theorem selector_of_fixed {σ : PartialAssignment (ι ⊕ κ ⊕ ↥S)} {l : ↥S}
    (h : IsPartition (expand P S))
    (hσ : ∀ δ ∈ expand P S, ∀ y, δ.Agrees y → σ.Agrees y → δ.Extends σ)
    (hn : project l σ none ≠ none) {y : ι ⊕ κ ⊕ ↥S → Bool} (hy : σ.Agrees y) :
    l.val.Agrees (fun j => y (.inr (.inl j))) := by
  obtain ⟨_, ⟨hd, hdy⟩, _⟩ := h y
  obtain ⟨_, _, k, rfl⟩ := mem_expand.1 hd
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hn
  have he := hσ _ hd y hdy hy (.inr (.inr l)) b hb
  exact (by grind [copy] : k = l) ▸ (copy_agrees.1 hdy).2 (by grind [copy])

private theorem irreducible_expand (hp : IsPartition P) (hs : IsPartition S)
    (hi : Irreducible P) (hstar : ∃ γ ∈ P, γ none = none) :
    Irreducible (expand P S) := fun σ hσ => by
  have h := isPartition_expand hp hs
  obtain ⟨_, ⟨hd, ha⟩, _⟩ := h (σ.fill fun _ => false)
  obtain ⟨_, _, l, rfl⟩ := mem_expand.1 hd
  have hf := copies_over_projection hσ (hσ _ hd _ ha (σ.agrees_fill _))
  exact (hi (project l σ) fun ρ hρ x hx hx' => project_extends (hf ρ hρ x hx hx')).imp
    (fun he => let ⟨γ, hg, hn⟩ := hstar
      have hext := hf _ hg _ (γ.agrees_fill fun _ => false) (he ▸ agrees_empty _)
      funext fun
        | .inl i => congrFun he (some i)
        | .inr j => Option.eq_none_iff_forall_ne_some.2 fun b hb => by
            cases j <;> simpa [copy, hn] using hext _ b hb)
    (fun hm => mem_expand.2 ⟨_, hm, l, (eq_of_extends_agrees
      (hf _ hm _ (agrees_fill (project l σ) fun _ => false) (agrees_fill _ _)) fun y hy =>
      copy_agrees.2
        ⟨fun | none, b, hb => hy (.inr (.inr l)) b hb | some i, b, hb => hy (.inl i) b hb,
         fun hn => selector_of_fixed h hσ hn hy⟩).symm⟩)

private theorem copy_eq_iff {ρ τ : PartialAssignment (Option ι)} {l k : ↥S} :
    copy ρ l = copy τ k ↔ ρ = τ ∧ (ρ none = none ∨ l = k) :=
  ⟨fun h =>
    have hor : ρ none = none ∨ l = k := by grind [congrFun h (.inr (.inr l)), copy]
    have hlk : copy ρ l = copy ρ k := hor.elim (copy_eq_of_free · l k) (· ▸ rfl)
    ⟨by simpa [project_copy] using congrArg (project k) (hlk.symm.trans h), hor⟩,
   fun ⟨rfl, h⟩ => h.elim (copy_eq_of_free · l k) (· ▸ rfl)⟩

private theorem card_expand (P : Finset (PartialAssignment (Option ι))) (hne : S.Nonempty) :
    (expand P S).card = (P.filter fun ρ => ρ none = none).card +
      (P.filter fun ρ => ρ none ≠ none).card * S.card := by
  classical
  rw [expand, card_biUnion fun ρ _ τ _ hn => disjoint_left.2 fun _ hρ ht => by grind [copy_eq_iff],
    ← sum_filter_add_sum_filter_not _ fun ρ => ρ none = none,
    sum_const_nat (m := 1) fun ρ h => by
      rw [show copy (S := S) ρ = fun _ => copy ρ ⟨hne.choose, hne.choose_spec⟩ from
        funext fun k => copy_eq_of_free (mem_filter.1 h).2 k _,
        image_const ⟨⟨hne.choose, hne.choose_spec⟩, mem_univ _⟩, card_singleton],
    Nat.mul_one,
    sum_const_nat (m := S.card) fun ρ h => by
      rw [card_image_of_injective _ fun _ _ he =>
        (copy_eq_iff.1 he).2.resolve_left (mem_filter.1 h).2, card_univ, Fintype.card_coe]]

private theorem support_card_copy [Fintype ι] [Fintype κ]
    (ρ : PartialAssignment (Option ι)) (l : ↥S) :
    (copy ρ l).support.card ≤ Fintype.card ι + (l.val.support.card + 1) := by
  simpa using card_le_card (show (copy ρ l).support ⊆ univ.disjSum (l.val.support.disjSum {l}) from
    fun | .inl _, _ => by simp
        | .inr (.inl _), h => by grind [mem_support, copy, mem_disjSum]
        | .inr (.inr _), h => by grind [mem_support, copy, mem_disjSum])

end Selector

private theorem support_card_comp [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (σ : PartialAssignment κ) : (support (σ ∘ e)).card = σ.support.card :=
  card_equiv e (fun _ => by simp)

/-- A balanced binary tree with `m` leaves partitions its `m - 1` selector bits into
`m` subcubes. Every leaf is reached after at most `d` decisions when `m ≤ 2 ^ d`. -/
private theorem balanced : ∀ m d : ℕ, 1 ≤ m → m ≤ 2 ^ d →
    ∃ S : Finset (PartialAssignment (Fin (m - 1))), IsPartition S ∧ Tight S ∧ S.card = m ∧
      ∀ ρ ∈ S, ρ.support.card ≤ d
  | 0, _, hm, _ => by omega
  | 1, _, _, _ => ⟨{PartialAssignment.empty},
      fun _ => ⟨_, ⟨mem_singleton_self _, agrees_empty _⟩, fun _ h => mem_singleton.1 h.1⟩,
      fun i => Fin.elim0 i, by simp, by simp⟩
  | m + 2, 0, _, hd => by simp at hd
  | m + 2, d + 1, _, hd => by
    rw [pow_succ] at hd
    obtain ⟨L, hL, tL, cL, dL⟩ := balanced ((m + 2) / 2) d (by omega) (by omega)
    obtain ⟨R, hR, tR, cR, dR⟩ := balanced (m + 2 - (m + 2) / 2) d (by omega) (by omega)
    have e : Option (Fin ((m + 2) / 2 - 1) ⊕ Fin (m + 2 - (m + 2) / 2 - 1)) ≃ Fin (m + 1) :=
      Fintype.equivOfCardEq (by grind [Fintype.card_option, Fintype.card_sum, Fintype.card_fin])
    exact ⟨reindex e (select L R), (hL.select hR).reindex e,
      (tL.select tR (.inl (card_pos.1 (by omega)))).reindex e,
      by grind [card_reindex, card_select],
      fun ρ hρ => support_card_comp e ρ ▸ support_card_le_of_mem_select (mem_reindex.1 hρ) dL dR⟩

/-- To disprove closure it suffices to test the point obtained by filling first from
the proposed union, then from the intersecting cell. -/
private theorem irreducible_of_fill {P : Finset (PartialAssignment ι)}
    (h : ∀ σ : PartialAssignment ι,
      (∀ ρ ∈ P, σ.Agrees (ρ.fill (σ.fill (fun _ => false))) → ρ.Extends σ) →
        σ = PartialAssignment.empty ∨ σ ∈ P) : Irreducible P :=
  fun σ hs => h σ fun ρ hρ hx => hs ρ hρ _ (ρ.agrees_fill _) hx

private theorem seed (k : ℕ) (hk : k = 2 ∨ k = 3) :
    ∃ P : Finset (PartialAssignment (Option (Fin k))),
      IsPartition P ∧ Tight P ∧ Irreducible P ∧ P.card = 2 * k + 1 ∧
      (P.filter fun ρ => ρ none ≠ none).card = 4 := by
  obtain ⟨P, hp, ht, hi, hc, hf⟩ : ∃ P : Finset (PartialAssignment (Fin (k + 1))),
      IsPartition P ∧ Tight P ∧ Irreducible P ∧ P.card = 2 * k + 1 ∧
      (P.filter fun ρ => ρ (Fin.last k) ≠ none).card = 4 := hk.elim
    (fun h => h.symm ▸ ⟨seedThree, isPartition_seedThree, nonsingular_seedThree.tight,
      irreducible_of_fill (ι := Fin 3) (P := seedThree) (by decide +kernel),
      card_seedThree, by decide⟩)
    (fun h => h.symm ▸ ⟨seedFour, isPartition_seedFour, nonsingular_seedFour.tight,
      irreducible_of_fill (ι := Fin 4) (P := seedFour) (by decide +kernel),
      card_seedFour, by decide⟩)
  exact ⟨reindex finSuccEquivLast P, hp.reindex _, ht.reindex _, irreducible_reindex hi _,
    by rw [card_reindex, hc], by simpa [filter_reindex] using hf⟩

open Selector

/-- The unchanged coordinates number two or three. The remaining block consists of
`m - 1` selector bits and `m` data bits. -/
private theorem exists_of_block [Fintype ι] {m k d : ℕ} (hk : k = 2 ∨ k = 3)
    (hm : 1 ≤ m) (hd : m ≤ 2 ^ d) (hn : Fintype.card ι = k + (m - 1 + m)) :
    ∃ Q : Finset (PartialAssignment ι), IsPartition Q ∧ Tight Q ∧ Irreducible Q ∧
      Q.card = 2 * Fintype.card ι - 1 ∧ ∀ σ ∈ Q, σ.support.card ≤ k + (d + 1) := by
  obtain ⟨P, hp, ht, hi, hc, hf⟩ := seed k hk
  obtain ⟨S, hs, ts, cs, ds⟩ := balanced m d hm hd
  have hne : S.Nonempty := card_pos.1 (by omega)
  have ha := hf ▸ hc ▸ card_filter_add_card_filter_not (s := P) fun ρ => ρ none = none
  obtain ⟨γ, hγ⟩ := card_pos.1 (show 0 < (P.filter fun ρ => ρ none = none).card by omega)
  have e : (Fin k ⊕ Fin (m - 1) ⊕ ↥S) ≃ ι := Fintype.equivOfCardEq (by simp [cs, hn])
  exact ⟨reindex e (expand P S), (isPartition_expand hp hs).reindex e,
    (tight_expand ht ts hne).reindex e,
    irreducible_reindex (irreducible_expand hp hs hi ⟨γ, mem_filter.1 hγ⟩) e,
    by grind [card_reindex, card_expand P hne], fun σ hσ =>
      let ⟨ρ, _, l, he⟩ := mem_expand.1 (mem_reindex.1 hσ)
      by grind [support_card_comp e σ, support_card_copy ρ l, ds _ l.property, Fintype.card_fin]⟩

/-- Every cube of dimension `n ≥ 3` has a tight irreducible partition into `2 * n - 1` cells,
all of dimension at least `n - ⌈log₂ n⌉ - 3`. -/
theorem exists_irreducible [Fintype ι] (hn : 3 ≤ Fintype.card ι) :
    ∃ Q : Finset (PartialAssignment ι), IsPartition Q ∧ Tight Q ∧ Irreducible Q ∧
      Q.card = 2 * Fintype.card ι - 1 ∧
      ∀ σ ∈ Q, σ.support.card ≤ Nat.clog 2 (Fintype.card ι) + 3 := by
  set n := Fintype.card ι
  have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  rw [← Nat.sub_add_cancel hpos, pow_succ] at h
  obtain ⟨Q, hp, ht, hi, hc, hs⟩ := exists_of_block (ι := ι) (m := (n - 1) / 2)
    (k := n - ((n - 1) / 2 - 1 + (n - 1) / 2)) (d := Nat.clog 2 n - 1)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨Q, hp, ht, hi, hc, fun σ hσ => (hs σ hσ).trans (by omega)⟩

-- At dimension seventeen the chosen depth-three selector gives dimension at least eleven.
private example : ∃ Q : Finset (PartialAssignment (Fin 17)),
    IsPartition Q ∧ Tight Q ∧ Irreducible Q ∧ Q.card = 33 ∧
    ∀ σ ∈ Q, 11 ≤ σ.free.card := by
  obtain ⟨Q, hp, ht, hi, hc, hs⟩ := exists_of_block (ι := Fin 17) (k := 2) (m := 8) (d := 3)
    (.inl rfl) (by decide) (by decide) (by simp)
  refine ⟨Q, hp, ht, hi, by simpa using hc, fun σ hσ => ?_⟩
  rw [← compl_support, card_compl, Fintype.card_fin]
  have := hs σ hσ
  omega

end Cslib.BitString.SubcubePartition
