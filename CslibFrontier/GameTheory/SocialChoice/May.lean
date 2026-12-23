/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.SocialChoice.Condorcet
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.GroupTheory.Perm.Counting

/-!
# May's theorem characterizing majority rule

Kenneth May ([May1952]; see also [Fey2004], §1, p. 1, and §2, Definitions 1–2, pp. 5, 7) proved
that on two alternatives with a finite electorate, simple majority rule is the unique aggregation
rule satisfying three axioms:

1. **Anonymity** (`IsAnonymous`): permuting the voters does not change the social ranking.
2. **Neutrality** (`IsNeutral`): relabelling the alternatives relabels the social ranking in the
   same way.
3. **Positive responsiveness** (`IsPositivelyResponsive`): if society ranks `a` at least as high as
   `b` and a single voter strictly improves `a` relative to `b` while all other voters keep their
   ballots, society strictly prefers `a` to `b`.

We prove May's characterization on both preference models of social choice, for any finite
electorate `V` (odd, even, or empty):

* **Strict individual rankings** (`SocialWelfareFunction V A`): voters report linear orders
  `Ranking A` ([Fey2004], §2, p. 5) and `SocialWelfareFunction.twoAltMajority` compares `support`.
* **Weak individual rankings** (`WeakSocialWelfareFunction V A`): voters report complete preorders
  `WeakRanking A` (matching May's three-valued `{-1, 0, +1}` ballots with individual indifference
  [May1952]) and `WeakSocialWelfareFunction.twoAltMajority` compares `weakSupport`.

Both uniqueness proofs share a single ballot-agnostic symmetry-and-counting argument: if `a` has
strictly more votes than `b` yet society ranks `b` at least as high as `a`, reversing
`|V_a| - |V_b|` supporters of `a` produces a profile with swapped vote counts, which anonymity and
neutrality relate to `P`, contradicting positive responsiveness along those reversals.

## Main definitions

* `WeakRanking.reverse`, `WeakRanking.relabel`: relabelling and reversal on weak rankings.
* `WeakProfile V A`, `WeakSocialWelfareFunction V A`, `weakSupport`: profiles of weak individual
  rankings, social welfare functions on them, and strict pairwise support.
* `SocialWelfareFunction.IsAnonymous`, `SocialWelfareFunction.IsNeutral`,
  `SocialWelfareFunction.IsPositivelyResponsive`, `SocialWelfareFunction.twoAltMajority`.
* `WeakSocialWelfareFunction.IsAnonymous`, `WeakSocialWelfareFunction.IsNeutral`,
  `WeakSocialWelfareFunction.IsPositivelyResponsive`, `WeakSocialWelfareFunction.twoAltMajority`.

## Main results

* `SocialWelfareFunction.isAnonymous_and_isNeutral_and_isPositivelyResponsive_iff`: **May's
  theorem** on strict profiles (`Fintype.card A = 2`).
* `WeakSocialWelfareFunction.isAnonymous_and_isNeutral_and_isPositivelyResponsive_iff`: **May's
  theorem** allowing individual indifference (`Fintype.card A = 2`).

## References

* [K. O. May, *A set of independent necessary and sufficient conditions for simple majority
  decisions*][May1952]
* [M. Fey, *May's theorem with an infinite population*][Fey2004]
-/

public section

namespace Cslib.GameTheory.SocialChoice

variable {V A B : Type*}

/-! ### Relabelling and reversal of weak rankings -/

/-- Reverse a weak ranking. -/
def WeakRanking.reverse (R : WeakRanking A) : WeakRanking A where
  AtLeast a b := R.AtLeast b a
  total a b := (R.total a b).symm
  trans _ _ _ hab hbc := R.trans _ _ _ hbc hab

@[simp] theorem WeakRanking.reverse_atLeast (R : WeakRanking A) {a b : A} :
    R.reverse.AtLeast a b ↔ R.AtLeast b a := Iff.rfl

@[simp] theorem WeakRanking.reverse_prefers (R : WeakRanking A) {a b : A} :
    R.reverse.Prefers a b ↔ R.Prefers b a := Iff.rfl

/-- Transport a weak ranking along an equivalence of alternatives. -/
def WeakRanking.relabel (R : WeakRanking A) (e : A ≃ B) : WeakRanking B where
  AtLeast x y := R.AtLeast (e.symm x) (e.symm y)
  total _ _ := R.total _ _
  trans _ _ _ := R.trans _ _ _

@[simp] theorem WeakRanking.relabel_atLeast (R : WeakRanking A) (e : A ≃ B) {x y : B} :
    (R.relabel e).AtLeast x y ↔ R.AtLeast (e.symm x) (e.symm y) := Iff.rfl

@[simp] theorem WeakRanking.relabel_prefers (R : WeakRanking A) (e : A ≃ B) {x y : B} :
    (R.relabel e).Prefers x y ↔ R.Prefers (e.symm x) (e.symm y) := Iff.rfl

/-- On a type with at most two elements, any three elements contain a duplicate. -/
theorem eq_or_eq_of_card_le_two [Fintype A] (hA : Fintype.card A ≤ 2) (x y z : A) :
    x = y ∨ y = z ∨ x = z := by
  by_contra! hne
  exact absurd (Fintype.two_lt_card_iff.2 ⟨x, y, z, hne.1, hne.2.2, hne.2.1⟩) (by omega)

/-! ### Shared symmetry and counting machinery -/

section SharedCore

open Classical in
private theorem card_filter_comp_perm [Fintype V] (σ : Equiv.Perm V) (p : V → Prop) :
    (Finset.univ.filter fun i => p (σ i)).card = (Finset.univ.filter p).card := by
  rw [← Finset.card_map σ.toEmbedding]
  refine congrArg Finset.card (Finset.ext fun j => ?_)
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hj => ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩⟩

open Classical in
private theorem card_filter_le_of_off [Fintype V] {p q : V → Prop} {i : V}
    (hoff : ∀ j, j ≠ i → (p j ↔ q j)) (hnp : ¬ p i) :
    (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
  Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact if hji : j = i then absurd (hji ▸ hj) hnp else (hoff j hji).1 hj

open Classical in
private theorem not_or_le_of_single_improve [Fintype V] {a b : A} (hab : a ≠ b)
    {p₁ q₁ p₂ q₂ : V → Prop} {i : V}
    (hle : a = b ∨ (Finset.univ.filter q₁).card ≤ (Finset.univ.filter p₁).card)
    (hoff₁ : ∀ j, j ≠ i → (p₁ j ↔ p₂ j)) (hoff₂ : ∀ j, j ≠ i → (q₁ j ↔ q₂ j))
    (himp : (¬ p₁ i ∧ p₂ i ∧ ¬ q₂ i) ∨ (q₁ i ∧ ¬ q₂ i ∧ ¬ p₁ i)) :
    ¬ (b = a ∨ (Finset.univ.filter p₂).card ≤ (Finset.univ.filter q₂).card) := by
  have h0 := hle.resolve_left hab
  rintro (rfl | hge)
  · exact hab rfl
  · rcases himp with ⟨hnp₁, hp₂, hnq₂⟩ | ⟨hq₁, hnq₂, hnp₁⟩
    · have h1 := Cslib.ForMathlib.Finset.card_filter_insert_of_off Finset.univ (Finset.mem_univ i)
        hnp₁ hp₂ fun j _ hj => (hoff₁ j hj).symm
      have h2 := card_filter_le_of_off (fun j hj => (hoff₂ j hj).symm) hnq₂
      omega
    · have h1 := Cslib.ForMathlib.Finset.card_filter_insert_of_off Finset.univ (Finset.mem_univ i)
        hnq₂ hq₁ fun j _ hj => hoff₂ j hj
      have h2 := card_filter_le_of_off hoff₁ hnp₁
      omega

open Classical in
/-- Ballot-agnostic core of May's theorem on a distinct pair `(a, b)` covering `A`. -/
private theorem may_atLeast_iff_card_le [Fintype V] {B : Type*}
    (pref : B → A → A → Prop) (rev : B → B) (relab : Equiv.Perm A → B → B)
    (F : (V → B) → WeakRanking A) {a b : A}
    (hasymm : ∀ (x : B) {u v : A}, pref x u v → ¬ pref x v u)
    (hrev : ∀ (x : B) (u v : A), pref (rev x) u v ↔ pref x v u)
    (hswap : ∀ x : B, relab (Equiv.swap a b) x = rev x)
    (hext : ∀ x y : B, (pref x a b ↔ pref y a b) → (pref x b a ↔ pref y b a) → x = y)
    (hanon : ∀ (σ : Equiv.Perm V) (P : V → B), F (P ∘ σ) = F P)
    (hneut : ∀ (e : Equiv.Perm A) (P : V → B), F (fun i => relab e (P i)) = (F P).relabel e)
    (hpr : ∀ (P Q : V → B) (u v : A) (i : V), (∀ j, j ≠ i → P j = Q j) →
      ¬ pref (P i) u v → pref (Q i) u v → (F P).AtLeast u v → (F Q).Prefers u v)
    (P : V → B) :
    (F P).AtLeast a b ↔
      (Finset.univ.filter fun i => pref (P i) b a).card ≤
        (Finset.univ.filter fun i => pref (P i) a b).card := by
  -- Repeated single-voter improvements along a nonempty finset `S`.
  have hpr_finset {P₀ Q : V → B} {u v : A} {S : Finset V}
      (hS : S.Nonempty) (hagree : ∀ j, j ∉ S → P₀ j = Q j)
      (himp : ∀ i ∈ S, ¬ pref (P₀ i) u v ∧ pref (Q i) u v) (hF₀ : (F P₀).AtLeast u v) :
      (F Q).Prefers u v := by
    let step : Finset V → V → B := fun t j => if j ∈ t then Q j else P₀ j
    have hkey {t : Finset V} (ht : t.Nonempty) : t ⊆ S → (F (step t)).Prefers u v := by
      induction ht using Finset.Nonempty.cons_induction with
      | singleton i =>
        intro hiS
        have hi := himp i (hiS (Finset.mem_singleton_self i))
        exact hpr P₀ (step {i}) u v i (fun j hj => by simp [step, hj]) hi.1 (by simp [step, hi.2])
          hF₀
      | cons i t hit _ ih =>
        intro hsub
        have hi := himp i (hsub (Finset.mem_cons_self i t))
        have hprev := (F (step t)).atLeast_of_prefers
          (ih fun _ hj => hsub (Finset.mem_cons_of_mem hj))
        exact hpr (step t) (step (Finset.cons i t hit)) u v i
          (fun j hj => by simp [step, hj]) (by simp [step, hit, hi.1]) (by simp [step, hi.2]) hprev
    have hstepS : step S = Q := funext fun j => by by_cases hj : j ∈ S <;> simp [step, hj, hagree j]
    exact hstepS ▸ hkey hS Finset.Subset.rfl
  -- Two profiles with swapped `(a, b)` and `(b, a)` support counts have swapped social rankings.
  have hswap_counts {Q₁ Q₂ : V → B}
      (hc₁ : (Finset.univ.filter fun i => pref (Q₁ i) a b).card =
        (Finset.univ.filter fun i => pref (Q₂ i) b a).card)
      (hc₂ : (Finset.univ.filter fun i => pref (Q₁ i) b a).card =
        (Finset.univ.filter fun i => pref (Q₂ i) a b).card) :
      ((F Q₂).AtLeast a b ↔ (F Q₁).AtLeast b a) ∧
        ((F Q₂).AtLeast b a ↔ (F Q₁).AtLeast a b) := by
    have hd (Q : V → B) : Disjoint (Finset.univ.filter fun i => pref (Q i) a b)
        (Finset.univ.filter fun i => pref (Q i) b a) :=
      Finset.disjoint_left.2 fun i hi₁ hi₂ =>
        hasymm (Q i) (Finset.mem_filter.1 hi₁).2 (Finset.mem_filter.1 hi₂).2
    obtain ⟨σ, hσ₁, hσ₂⟩ := Equiv.Perm.exists_map_disjoint_eq hc₂.symm hc₁.symm (hd Q₂) (hd Q₁).symm
    have hm₁ (i : V) : σ i ∈ Finset.univ.filter (fun j => pref (Q₁ j) b a) ↔
        i ∈ Finset.univ.filter (fun j => pref (Q₂ j) a b) := hσ₁ ▸ Finset.mem_map' σ.toEmbedding
    have hm₂ (i : V) : σ i ∈ Finset.univ.filter (fun j => pref (Q₁ j) a b) ↔
        i ∈ Finset.univ.filter (fun j => pref (Q₂ j) b a) := hσ₂ ▸ Finset.mem_map' σ.toEmbedding
    have hrel : (fun i => relab (Equiv.swap a b) (Q₁ (σ i))) = Q₂ := funext fun i =>
      (hswap _).trans <| hext _ _
        (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hrev] using hm₁ i)
        (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hrev] using hm₂ i)
    have hFQ : F Q₂ = (F Q₁).relabel (Equiv.swap a b) :=
      (congrArg F hrel.symm).trans ((hneut (Equiv.swap a b) (Q₁ ∘ σ)).trans (by rw [hanon σ Q₁]))
    simp only [hFQ, WeakRanking.relabel_atLeast, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right, and_self]
  -- Strict majority in either direction forces strict social preference.
  have hstrict {u v : A} (huv : u = a ∧ v = b ∨ u = b ∧ v = a)
      (hlt : (Finset.univ.filter fun i => pref (P i) v u).card <
        (Finset.univ.filter fun i => pref (P i) u v).card) :
      (F P).Prefers u v := fun hvu => by
    set s_uv := Finset.univ.filter fun i => pref (P i) u v
    set s_vu := Finset.univ.filter fun i => pref (P i) v u
    obtain ⟨S, hSsub, hScard⟩ :=
      Finset.exists_subset_card_eq (s := s_uv) (Nat.sub_le s_uv.card s_vu.card)
    let P₀ : V → B := fun i => if i ∈ S then rev (P i) else P i
    have hi_uv : ∀ i ∈ S, pref (P i) u v := fun i hi => (Finset.mem_filter.1 (hSsub hi)).2
    have hd_P : Disjoint s_uv s_vu :=
      Finset.disjoint_left.2 fun i hi₁ hi₂ =>
        hasymm (P i) (Finset.mem_filter.1 hi₁).2 (Finset.mem_filter.1 hi₂).2
    have hcnt_uv : (Finset.univ.filter fun i => pref (P₀ i) u v) = s_uv \ S :=
      Finset.ext fun i => by
        by_cases hi : i ∈ S <;>
          simp [s_uv, P₀, hi, hrev, fun h : i ∈ S => hasymm (P i) (hi_uv i h)]
    have hcnt_vu : (Finset.univ.filter fun i => pref (P₀ i) v u) = s_vu ∪ S :=
      Finset.ext fun i => by
        by_cases hi : i ∈ S <;> simp [s_vu, P₀, hi, hrev, hi_uv]
    have hc_uv : (Finset.univ.filter fun i => pref (P₀ i) u v).card = s_vu.card := by
      rw [hcnt_uv, Finset.card_sdiff_of_subset hSsub, hScard]
      omega
    have hc_vu : (Finset.univ.filter fun i => pref (P₀ i) v u).card = s_uv.card := by
      rw [hcnt_vu, Finset.card_union_of_disjoint (hd_P.symm.mono_right hSsub), hScard]
      omega
    have hP₀_uv : (F P₀).AtLeast u v := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hswap_counts hc_vu.symm hc_uv.symm).1.2 hvu
      · exact (hswap_counts hc_uv.symm hc_vu.symm).2.2 hvu
    refine hpr_finset ((Finset.card_pos (s := S)).1 (by omega)) (fun j hj => by simp [P₀, hj])
      (fun i hi => ?_) hP₀_uv hvu
    simpa only [P₀, hi, ite_true, hrev] using ⟨hasymm (P i) (hi_uv i hi), hi_uv i hi⟩
  rcases lt_trichotomy
      (Finset.univ.filter fun i => pref (P i) b a).card
      (Finset.univ.filter fun i => pref (P i) a b).card
    with hlt | heq | hgt
  · exact iff_of_true ((F P).atLeast_of_prefers (hstrict (Or.inl ⟨rfl, rfl⟩) hlt)) hlt.le
  · exact iff_of_true
      (((F P).total a b).elim id (hswap_counts (Q₁ := P) (Q₂ := P) heq.symm heq).1.2) heq.le
  · exact iff_of_false (hstrict (Or.inr ⟨rfl, rfl⟩) hgt) (not_le_of_gt hgt)

open Classical in
/-- Ballot-agnostic uniqueness of two-alternative majority rule (`Fintype.card A = 2`), shared by
strict (`Ranking`) and weak (`WeakRanking`) individual preference profiles. -/
private theorem may_eq_twoAltMajority [Fintype V] [Fintype A] {B : Type*}
    (rel pref : B → A → A → Prop) (rev : B → B) (relab : Equiv.Perm A → B → B)
    (F G : (V → B) → WeakRanking A) (h2 : Fintype.card A = 2)
    (hG : ∀ P a b, (G P).AtLeast a b ↔
      a = b ∨ (Finset.univ.filter fun i => pref (P i) b a).card ≤
        (Finset.univ.filter fun i => pref (P i) a b).card)
    (hext_rel : ∀ {r s : B}, (∀ u v, rel r u v ↔ rel s u v) → r = s)
    (hdiag : ∀ (r s : B) (u v : A), rel r u u ↔ rel s v v)
    (hrel_relab : ∀ (e : Equiv.Perm A) (r : B) (u v : A),
      rel (relab e r) u v ↔ rel r (e.symm u) (e.symm v))
    (hrel_rev : ∀ (r : B) (u v : A), rel (rev r) u v ↔ rel r v u)
    (hpref_rel : ∀ {r s : B} {u v : A},
      (pref r u v ↔ pref s u v) → (pref r v u ↔ pref s v u) → (rel r u v ↔ rel s u v))
    (hasymm : ∀ (x : B) {u v : A}, pref x u v → ¬ pref x v u)
    (hpref_rev : ∀ (x : B) (u v : A), pref (rev x) u v ↔ pref x v u)
    (hanon : ∀ (σ : Equiv.Perm V) (P : V → B), F (P ∘ σ) = F P)
    (hneut : ∀ (e : Equiv.Perm A) (P : V → B), F (fun i => relab e (P i)) = (F P).relabel e)
    (hpr : ∀ (P Q : V → B) (u v : A) (i : V), (∀ j, j ≠ i → P j = Q j) →
      ¬ pref (P i) u v → pref (Q i) u v → (F P).AtLeast u v → (F Q).Prefers u v) :
    F = G := by
  ext P x y
  rw [hG P x y]
  rcases eq_or_ne x y with rfl | hxy
  · exact iff_of_true ((F P).refl x) (Or.inl rfl)
  have hcover (z : A) : z = x ∨ z = y :=
    (eq_or_eq_of_card_le_two h2.le z x y).elim Or.inl
      fun h => h.elim (fun h' => absurd h' hxy) Or.inr
  have hswap (r : B) : relab (Equiv.swap x y) r = rev r := hext_rel fun u v => by
    rw [hrel_relab, hrel_rev, Equiv.symm_swap]
    rcases hcover u with rfl | rfl <;> rcases hcover v with rfl | rfl
    exacts [by simpa only [Equiv.swap_apply_left] using hdiag r r _ _, by simp, by simp,
      by simpa only [Equiv.swap_apply_right] using hdiag r r _ _]
  have hext (r s : B)
      (h1 : pref r x y ↔ pref s x y) (h2 : pref r y x ↔ pref s y x) : r = s :=
    hext_rel fun u v => by
      rcases hcover u with rfl | rfl <;> rcases hcover v with rfl | rfl
      exacts [hdiag r s _ _, hpref_rel h1 h2, hpref_rel h2 h1, hdiag r s _ _]
  exact (may_atLeast_iff_card_le pref rev relab F hasymm hpref_rev hswap hext
    hanon hneut hpr P).trans ⟨Or.inr, fun h => h.resolve_left hxy⟩

end SharedCore

/-! ### May's theorem on strict profiles (`SocialWelfareFunction`) -/

namespace SocialWelfareFunction

variable (F : SocialWelfareFunction V A)

/-- `F` is **anonymous**: permuting the voters leaves the social ranking unchanged
([May1952]; [Fey2004], Definition 2, p. 7). -/
@[expose] def IsAnonymous : Prop :=
  ∀ (σ : Equiv.Perm V) (P : Profile V A), F (P ∘ σ) = F P

/-- `F` is **neutral**: relabelling the alternatives relabels the social ranking in the same way
([May1952]; [Fey2004], Definition 1, p. 5). -/
@[expose] def IsNeutral : Prop :=
  ∀ (e : Equiv.Perm A) (P : Profile V A), F (fun i => (P i).relabel e) = (F P).relabel e

/-- `F` is **positively responsive**: if society ranks `a` at least as high as `b`, and a single
voter changes their ballot to rank `a` strictly above `b` while all other voters keep their
rankings, then society strictly prefers `a` to `b` ([May1952]; [Fey2004], Definition 1, p. 5). -/
@[expose] def IsPositivelyResponsive : Prop :=
  ∀ (P Q : Profile V A) (a b : A) (i : V),
    (∀ j, j ≠ i → P j = Q j) →
    ¬ (P i).Prefers a b → (Q i).Prefers a b →
    (F P).AtLeast a b → (F Q).Prefers a b

/-- **Simple majority rule** on a domain of at most two alternatives: `a` is ranked at least as
high as `b` when `a = b` or at least as many voters prefer `a` to `b` as `b` to `a`. -/
@[expose] noncomputable def twoAltMajority [Fintype V]
    (hA : ∀ x y z : A, x = y ∨ y = z ∨ x = z) : SocialWelfareFunction V A :=
  fun P =>
  { AtLeast := fun a b => a = b ∨ support P b a ≤ support P a b
    total := fun a b => by
      by_cases hab : a = b
      · exact Or.inl (Or.inl hab)
      · exact (le_total (support P b a) (support P a b)).imp Or.inr Or.inr
    trans := fun a b c => by
      rintro (rfl | hab) (rfl | hbc)
      · exact Or.inl rfl
      · exact Or.inr hbc
      · exact Or.inr hab
      · by_cases h1 : a = b
        · subst h1; exact Or.inr hbc
        by_cases h2 : b = c
        · subst h2; exact Or.inr hab
        exact Or.inl (((hA a b c).resolve_left h1).resolve_left h2) }

theorem isAnonymous_twoAltMajority [Fintype V] (hA : ∀ x y z : A, x = y ∨ y = z ∨ x = z) :
    (twoAltMajority (V := V) hA).IsAnonymous := fun σ P => by
  ext a b
  simp only [twoAltMajority, support, Function.comp_apply]
  rw [card_filter_comp_perm σ fun i => (P i).Prefers b a,
    card_filter_comp_perm σ fun i => (P i).Prefers a b]

theorem isNeutral_twoAltMajority [Fintype V] (hA : ∀ x y z : A, x = y ∨ y = z ∨ x = z) :
    (twoAltMajority (V := V) hA).IsNeutral := fun e P => by
  ext a b
  have hsup (x y : A) :
      support (fun i => (P i).relabel e) x y = support P (e.symm x) (e.symm y) := by
    classical
    unfold support
    exact congrArg Finset.card (Finset.filter_congr fun i _ => (P i).relabel_prefers e)
  simp only [twoAltMajority, WeakRanking.relabel_atLeast, hsup]
  exact or_congr e.symm.injective.eq_iff.symm Iff.rfl

theorem isPositivelyResponsive_twoAltMajority [Fintype V]
    (hA : ∀ x y z : A, x = y ∨ y = z ∨ x = z) :
    (twoAltMajority (V := V) hA).IsPositivelyResponsive :=
  fun _ Q _ _ i hPQ hnP hQ hFP =>
    not_or_le_of_single_improve ((Q i).ne_of_prefers hQ) hFP
      (fun j hj => by rw [hPQ j hj]) (fun j hj => by rw [hPQ j hj])
      (Or.inl ⟨hnP, hQ, (Q i).asymm hQ⟩)

variable {F}

/-- Uniqueness direction of **May's theorem** on strict profiles ([May1952]; [Fey2004], §1, p. 1):
with finitely many voters and two alternatives, every anonymous, neutral, positively responsive
social welfare function is `twoAltMajority`. -/
theorem eq_twoAltMajority [Fintype V] [Fintype A] (h2 : Fintype.card A = 2)
    (hanon : F.IsAnonymous) (hneut : F.IsNeutral) (hpr : F.IsPositivelyResponsive) :
    F = twoAltMajority (eq_or_eq_of_card_le_two h2.le) :=
  may_eq_twoAltMajority Ranking.Prefers Ranking.Prefers Ranking.reverse (fun e r => r.relabel e) F _
    h2 (fun _ _ _ => Iff.rfl) (fun h => Ranking.ext (funext₂ fun u v => propext (h u v)))
    (fun r s u v => iff_of_false (r.irrefl u) (s.irrefl v))
    (fun e r _ _ => r.relabel_prefers e) (fun r _ _ => r.reverse_prefers) (fun h _ => h)
    (fun r _ _ => r.asymm) (fun r _ _ => r.reverse_prefers) hanon hneut hpr

/-- **May's theorem** on strict profiles ([May1952]; [Fey2004], §1, p. 1): on two alternatives with
finitely many voters, simple majority rule is the unique anonymous, neutral, positively responsive
social welfare function. -/
theorem isAnonymous_and_isNeutral_and_isPositivelyResponsive_iff [Fintype V] [Fintype A]
    (h2 : Fintype.card A = 2) :
    F.IsAnonymous ∧ F.IsNeutral ∧ F.IsPositivelyResponsive ↔
      F = twoAltMajority (eq_or_eq_of_card_le_two h2.le) :=
  ⟨fun ⟨ha, hn, hp⟩ => eq_twoAltMajority h2 ha hn hp,
    fun h => h ▸ ⟨isAnonymous_twoAltMajority _, isNeutral_twoAltMajority _,
      isPositivelyResponsive_twoAltMajority _⟩⟩

end SocialWelfareFunction

/-! ### May's theorem with individual indifference (`WeakSocialWelfareFunction`) -/

/-- A **weak preference profile**: one weak ranking (allowing ties) for each voter. -/
abbrev WeakProfile (V A : Type*) := V → WeakRanking A

/-- A **social welfare function on weak profiles**: aggregates weak individual rankings into a
social weak ranking. -/
abbrev WeakSocialWelfareFunction (V A : Type*) := WeakProfile V A → WeakRanking A

open Classical in
/-- Strict pairwise support in a weak profile: the number of voters who strictly prefer `a` to
`b` (indifferent voters contribute to neither `weakSupport P a b` nor `weakSupport P b a`). -/
@[expose] noncomputable def weakSupport [Fintype V] (P : WeakProfile V A) (a b : A) : ℕ :=
  (Finset.univ.filter fun i => (P i).Prefers a b).card

namespace WeakSocialWelfareFunction

variable (G : WeakSocialWelfareFunction V A)

/-- `G` is **anonymous**: permuting the voters leaves the social ranking unchanged ([May1952]). -/
@[expose] def IsAnonymous : Prop :=
  ∀ (σ : Equiv.Perm V) (P : WeakProfile V A), G (P ∘ σ) = G P

/-- `G` is **neutral**: relabelling the alternatives relabels the social ranking in the same way
([May1952]). -/
@[expose] def IsNeutral : Prop :=
  ∀ (e : Equiv.Perm A) (P : WeakProfile V A), G (fun i => (P i).relabel e) = (G P).relabel e

/-- `G` is **positively responsive** on weak ballots ([May1952]): if society ranks `a` at least as
high as `b` and a single voter `i` strictly improves `a` relative to `b` (either moving to
strict preference `a ≻_i b` from indifference or `b ≻_i a`, or moving from `b ≻_i a` to
indifference or `a ≻_i b`) while all other voters keep their ballots, then society strictly
prefers `a` to `b`. -/
@[expose] def IsPositivelyResponsive : Prop :=
  ∀ (P Q : WeakProfile V A) (a b : A) (i : V),
    (∀ j, j ≠ i → P j = Q j) →
    ((¬ (P i).Prefers a b ∧ (Q i).Prefers a b) ∨ ((P i).Prefers b a ∧ ¬ (Q i).Prefers b a)) →
    (G P).AtLeast a b → (G Q).Prefers a b

/-- **Simple majority rule** on weak individual profiles over at most two alternatives ([May1952]):
`a` is ranked at least as high as `b` when `a = b` or at least as many voters strictly prefer `a`
to `b` as strictly prefer `b` to `a`. -/
@[expose] noncomputable def twoAltMajority [Fintype V]
    (hA : ∀ x y z : A, x = y ∨ y = z ∨ x = z) : WeakSocialWelfareFunction V A :=
  fun P =>
  { AtLeast := fun a b => a = b ∨ weakSupport P b a ≤ weakSupport P a b
    total := fun a b => by
      by_cases hab : a = b
      · exact Or.inl (Or.inl hab)
      · exact (le_total (weakSupport P b a) (weakSupport P a b)).imp Or.inr Or.inr
    trans := fun a b c => by
      rintro (rfl | hab) (rfl | hbc)
      · exact Or.inl rfl
      · exact Or.inr hbc
      · exact Or.inr hab
      · by_cases h1 : a = b
        · subst h1; exact Or.inr hbc
        by_cases h2 : b = c
        · subst h2; exact Or.inr hab
        exact Or.inl (((hA a b c).resolve_left h1).resolve_left h2) }

theorem isAnonymous_twoAltMajority [Fintype V] (hA : ∀ x y z : A, x = y ∨ y = z ∨ x = z) :
    (twoAltMajority (V := V) hA).IsAnonymous := fun σ P => by
  ext a b
  simp only [twoAltMajority, weakSupport, Function.comp_apply]
  rw [card_filter_comp_perm σ fun i => (P i).Prefers b a,
    card_filter_comp_perm σ fun i => (P i).Prefers a b]

theorem isNeutral_twoAltMajority [Fintype V] (hA : ∀ x y z : A, x = y ∨ y = z ∨ x = z) :
    (twoAltMajority (V := V) hA).IsNeutral := fun e P => by
  ext a b
  exact or_congr e.symm.injective.eq_iff.symm Iff.rfl

theorem isPositivelyResponsive_twoAltMajority [Fintype V]
    (hA : ∀ x y z : A, x = y ∨ y = z ∨ x = z) :
    (twoAltMajority (V := V) hA).IsPositivelyResponsive := by
  intro P Q a b i hPQ himp hGP
  rcases himp with ⟨hnP, hQ⟩ | ⟨hP, hnQ⟩
  · exact not_or_le_of_single_improve (fun (h : a = b) => (Q i).prefers_irrefl a (h ▸ hQ)) hGP
      (fun j hj => by rw [hPQ j hj]) (fun j hj => by rw [hPQ j hj])
      (Or.inl ⟨hnP, hQ, (Q i).prefers_asymm hQ⟩)
  · exact not_or_le_of_single_improve (fun (h : a = b) => (P i).prefers_irrefl b (h ▸ hP)) hGP
      (fun j hj => by rw [hPQ j hj]) (fun j hj => by rw [hPQ j hj])
      (Or.inr ⟨hP, hnQ, (P i).prefers_asymm hP⟩)

variable {G}

/-- Uniqueness direction of **May's theorem** allowing individual indifference ([May1952]): with
finitely many voters and two alternatives, every anonymous, neutral, positively responsive rule on
weak profiles is `twoAltMajority`. -/
theorem eq_twoAltMajority [Fintype V] [Fintype A] (h2 : Fintype.card A = 2)
    (hanon : G.IsAnonymous) (hneut : G.IsNeutral) (hpr : G.IsPositivelyResponsive) :
    G = twoAltMajority (eq_or_eq_of_card_le_two h2.le) :=
  may_eq_twoAltMajority WeakRanking.AtLeast WeakRanking.Prefers WeakRanking.reverse
    (fun e R => R.relabel e) G _ h2 (fun _ _ _ => Iff.rfl)
    (fun h => WeakRanking.ext (funext₂ fun u v => propext (h u v)))
    (fun R S u v => iff_of_true (R.refl u) (S.refl v))
    (fun e R _ _ => R.relabel_atLeast e) (fun R _ _ => R.reverse_atLeast)
    (fun _ h => not_iff_not.1 h) (fun R _ _ => R.prefers_asymm) (fun R _ _ => R.reverse_prefers)
    hanon hneut (fun P₁ P₂ u v i h12 hn1 h2 => hpr P₁ P₂ u v i h12 (Or.inl ⟨hn1, h2⟩))

/-- **May's theorem** allowing individual indifference ([May1952]): on two alternatives with
finitely many voters, simple majority rule is the unique anonymous, neutral, positively responsive
social welfare function on weak individual rankings. -/
theorem isAnonymous_and_isNeutral_and_isPositivelyResponsive_iff [Fintype V] [Fintype A]
    (h2 : Fintype.card A = 2) :
    G.IsAnonymous ∧ G.IsNeutral ∧ G.IsPositivelyResponsive ↔
      G = twoAltMajority (eq_or_eq_of_card_le_two h2.le) :=
  ⟨fun ⟨ha, hn, hp⟩ => eq_twoAltMajority h2 ha hn hp,
    fun h => h ▸ ⟨isAnonymous_twoAltMajority _, isNeutral_twoAltMajority _,
      isPositivelyResponsive_twoAltMajority _⟩⟩

end WeakSocialWelfareFunction

end Cslib.GameTheory.SocialChoice
