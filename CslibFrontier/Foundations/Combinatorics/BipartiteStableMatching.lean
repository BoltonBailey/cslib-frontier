/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card

/-!
# Stable Matchings on Finite Bipartite Edge Sets

Purely combinatorial existence of a stable matching on a finite bipartite edge set
`E : Finset (A × B)` equipped with strict total preferences on the incident edges of each vertex
(zero `Real` dependency, checked by `assert_not_exists Real`).

The proof proceeds by strong induction on `E.card` following the proposal-elimination argument of
`[GaleShapley1962]` and `[Galvin1995]`: if every left vertex's top-choice edges are already
disjoint on the right, they form a stable matching; otherwise some right vertex receives two
top-choice proposals, and deleting the less preferred edge preserves stability of any stable
matching of the smaller edge set.

## Main definitions

* `Cslib.Combinatorics.IsBipartiteMatching`: a subset `M ⊆ E` of pairwise vertex-disjoint edges.
* `Cslib.Combinatorics.IsStableBipartiteMatching`: a bipartite matching in which every unmatched
  edge of `E` is dominated by a matched edge at one of its endpoints.

## Main results

* `Cslib.Combinatorics.exists_isStableBipartiteMatching`: every finite bipartite edge set with
  strict total vertex preferences admits a stable bipartite matching.

## References

* [GaleShapley1962]
* [Galvin1995]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics

/-- A subset `M ⊆ E` of bipartite edges is a **bipartite matching** if distinct edges in `M` share
neither a left endpoint nor a right endpoint. -/
@[expose] def IsBipartiteMatching {A B : Type*} (E M : Finset (A × B)) : Prop :=
  M ⊆ E ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁.2 = e₂.2) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁.1 = e₂.1)

/-- A bipartite matching `M ⊆ E` is **stable** for strict preference relations `ltA` (where
`ltA a b₁ b₂` means `a` strictly prefers `b₂` to `b₁`) and `ltB` (where `ltB b a₁ a₂` means `b`
strictly prefers `a₂` to `a₁`) if every unmatched edge `(a, b) ∈ E \ M` is dominated by a matched
edge sharing either `a` or `b`. -/
@[expose] def IsStableBipartiteMatching {A B : Type*} (E : Finset (A × B))
    (ltA : A → B → B → Prop) (ltB : B → A → A → Prop) (M : Finset (A × B)) : Prop :=
  IsBipartiteMatching E M ∧
    ∀ e ∈ E, e ∉ M →
      (∃ b', (e.1, b') ∈ M ∧ ltA e.1 e.2 b') ∨ (∃ a', (a', e.2) ∈ M ∧ ltB e.2 e.1 a')

private lemma exists_maximal_of_strictTotal {α : Type*} {r : α → α → Prop} {s : Finset α}
    (hs : s.Nonempty) (htrans : ∀ x y z, r x y → r y z → r x z)
    (htotal : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r x y ∨ r y x) :
    ∃ m ∈ s, ∀ x ∈ s, x ≠ m → r x m := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_cons_self a ∅, fun x hx hxa => absurd (Finset.mem_singleton.1 hx) hxa⟩
    · obtain ⟨m, hm, hmax⟩ := ih ht fun x hx y hy =>
        htotal x (Finset.mem_cons_of_mem hx) y (Finset.mem_cons_of_mem hy)
      rcases htotal a (Finset.mem_cons_self a t) m (Finset.mem_cons_of_mem hm)
          (fun h => hat (h ▸ hm)) with hlt | hgt
      · exact ⟨m, Finset.mem_cons_of_mem hm, fun x hx hxm =>
          (Finset.mem_cons.1 hx).elim (· ▸ hlt) fun hxt => hmax x hxt hxm⟩
      · exact ⟨a, Finset.mem_cons_self a t, fun x hx hxa =>
          (Finset.mem_cons.1 hx).elim (absurd · hxa) fun hxt =>
            (eq_or_ne x m).elim (· ▸ hgt) fun hxm => htrans x m a (hmax x hxt hxm) hgt⟩

/-- **Gale–Shapley / Galvin stable bipartite matching existence** (`[GaleShapley1962]`,
`[Galvin1995]`): every finite bipartite edge set `E : Finset (A × B)` equipped with strict total
preferences on the incident edges of each vertex admits a stable bipartite matching. -/
theorem exists_isStableBipartiteMatching {A B : Type*}
    (E : Finset (A × B)) {ltA : A → B → B → Prop} {ltB : B → A → A → Prop}
    (hA_irrefl : ∀ a b, ¬ ltA a b b)
    (hA_trans : ∀ a b₁ b₂ b₃, ltA a b₁ b₂ → ltA a b₂ b₃ → ltA a b₁ b₃)
    (hA_total : ∀ a b₁ b₂, (a, b₁) ∈ E → (a, b₂) ∈ E → b₁ ≠ b₂ → ltA a b₁ b₂ ∨ ltA a b₂ b₁)
    (hB_trans : ∀ b a₁ a₂ a₃, ltB b a₁ a₂ → ltB b a₂ a₃ → ltB b a₁ a₃)
    (hB_total : ∀ b a₁ a₂, (a₁, b) ∈ E → (a₂, b) ∈ E → a₁ ≠ a₂ → ltB b a₁ a₂ ∨ ltB b a₂ a₁) :
    ∃ M : Finset (A × B), IsStableBipartiteMatching E ltA ltB M := by
  classical
  suffices ∀ n (E : Finset (A × B)), E.card = n →
      (∀ a b₁ b₂, (a, b₁) ∈ E → (a, b₂) ∈ E → b₁ ≠ b₂ → ltA a b₁ b₂ ∨ ltA a b₂ b₁) →
      (∀ b a₁ a₂, (a₁, b) ∈ E → (a₂, b) ∈ E → a₁ ≠ a₂ → ltB b a₁ a₂ ∨ ltB b a₂ a₁) →
      ∃ M : Finset (A × B), IsStableBipartiteMatching E ltA ltB M from
    this E.card E rfl hA_total hB_total
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E hcard hAt hBt
    let P : Finset (A × B) := E.filter fun e => ∀ b, (e.1, b) ∈ E → b ≠ e.2 → ltA e.1 b e.2
    have hPE : P ⊆ E := Finset.filter_subset _ E
    have hP1 : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁.1 = e₂.1 → e₁.2 = e₂.2 := fun e₁ he₁ e₂ he₂ h1 => by
      by_contra h2
      exact hA_irrefl e₁.1 e₂.2 (hA_trans e₁.1 e₂.2 e₁.2 e₂.2
        ((Finset.mem_filter.1 he₁).2 e₂.2 (h1 ▸ hPE he₂) (Ne.symm h2))
        (h1 ▸ (Finset.mem_filter.1 he₂).2 e₁.2 (h1.symm ▸ hPE he₁) h2))
    by_cases hP2 : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁.2 = e₂.2 → e₁.1 = e₂.1
    · refine ⟨P, ⟨hPE, hP1, hP2⟩, fun e heE heP => Or.inl ?_⟩
      let s : Finset B := (E.filter fun x => x.1 = e.1).image Prod.snd
      have hs_iff (b : B) : b ∈ s ↔ (e.1, b) ∈ E := by
        simp only [s, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨x, ⟨hxE, hx1⟩, hx2⟩ => by rwa [← hx1, ← hx2],
          fun hb => ⟨(e.1, b), ⟨hb, rfl⟩, rfl⟩⟩
      obtain ⟨m, hm, hmax⟩ := exists_maximal_of_strictTotal ⟨e.2, (hs_iff e.2).2 heE⟩ (hA_trans e.1)
        fun b₁ hb₁ b₂ hb₂ => hAt e.1 b₁ b₂ ((hs_iff b₁).1 hb₁) ((hs_iff b₂).1 hb₂)
      have hmP : (e.1, m) ∈ P := Finset.mem_filter.2
        ⟨(hs_iff m).1 hm, fun b hb hbm => hmax b ((hs_iff b).2 hb) hbm⟩
      exact ⟨m, hmP, hmax e.2 ((hs_iff e.2).2 heE) fun h =>
        heP (by simpa only [← h, Prod.mk.eta] using hmP)⟩
    · push Not at hP2
      obtain ⟨e₁, he₁P, e₂, he₂P, h2eq, h1ne⟩ := hP2
      obtain ⟨u, v, huP, hvP, huv2, huv1, hltuv⟩ :
          ∃ u v : A × B, u ∈ P ∧ v ∈ P ∧ u.2 = v.2 ∧ u.1 ≠ v.1 ∧ ltB u.2 u.1 v.1 :=
        (hBt e₁.2 e₁.1 e₂.1 (hPE he₁P) (h2eq ▸ hPE he₂P) h1ne).elim
          (fun h => ⟨e₁, e₂, he₁P, he₂P, h2eq, h1ne, h⟩)
          (fun h => ⟨e₂, e₁, he₂P, he₁P, h2eq.symm, h1ne.symm, h2eq ▸ h⟩)
      obtain ⟨M, ⟨hME', hM1, hM2⟩, hstab'⟩ := ih (E.erase u).card
        (hcard ▸ Finset.card_erase_lt_of_mem (hPE huP)) (E.erase u) rfl
        (fun a b₁ b₂ h1 h2 => hAt a b₁ b₂ (Finset.erase_subset u E h1) (Finset.erase_subset u E h2))
        (fun b a₁ a₂ h1 h2 => hBt b a₁ a₂ (Finset.erase_subset u E h1) (Finset.erase_subset u E h2))
      refine ⟨M, ⟨hME'.trans (Finset.erase_subset u E), hM1, hM2⟩, fun e heE heM => ?_⟩
      rcases eq_or_ne e u with rfl | heu
      · have hvE' : v ∈ E.erase e :=
          Finset.mem_erase.2 ⟨fun h => huv1 (congrArg Prod.fst h).symm, hPE hvP⟩
        by_cases hvM : v ∈ M
        · exact Or.inr ⟨v.1, by rw [huv2]; exact hvM, hltuv⟩
        · rcases hstab' v hvE' hvM with ⟨b', hb'M, hltb'⟩ | ⟨a', ha'M, hlta'⟩
          · exact absurd (hA_trans v.1 v.2 b' v.2 hltb' <|
              (Finset.mem_filter.1 hvP).2 b' (Finset.erase_subset e E (hME' hb'M))
                fun h => hA_irrefl v.1 v.2 (h ▸ hltb')) (hA_irrefl v.1 v.2)
          · exact Or.inr ⟨a', by rw [huv2]; exact ha'M,
              hB_trans e.2 e.1 v.1 a' hltuv (by rw [huv2]; exact hlta')⟩
      · exact hstab' e (Finset.mem_erase.2 ⟨heu, heE⟩) heM

end Cslib.Combinatorics
