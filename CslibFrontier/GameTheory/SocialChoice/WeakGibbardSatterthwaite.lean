/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.SocialChoice.GibbardSatterthwaite
public import CslibFrontier.GameTheory.SocialChoice.May

/-!
# Gibbard–Satterthwaite allowing individual indifference

Extends the Gibbard–Satterthwaite theorem
(`CslibFrontier.GameTheory.SocialChoice.GibbardSatterthwaite`) from strict individual rankings
(`Profile V A`) to complete preorders (`WeakProfile V A`), allowing voters to express indifference
between alternatives.

A *weak social choice function* (`WeakSocialChoiceFunction V A`) picks one alternative from every
profile of weak rankings. It is *strategy-proof* (`WeakSocialChoiceFunction.IsStrategyProof`) when
no voter can obtain an outcome that they strictly prefer, by their true weak ranking, by
misreporting while the other voters keep their ballots—equivalently, the truthful outcome is always
ranked at least as high as any unilateral deviation's outcome. Voter `i` is a *dictator*
(`WeakSocialChoiceFunction.IsDictator`) when the chosen outcome is always weakly top-ranked by `i`
among all alternatives in `Set.range f`.

**Proof.** Restricting a strategy-proof weak social choice function `f` to strict profiles via
`Ranking.toWeakRanking` yields a strategy-proof `SocialChoiceFunction V A`. Moving any outcome
`x ∈ Set.range f` strictly to the top of every voter's ranking preserves the outcome `x` by
strategy-proofness, so the restriction has the exact same range as `f`. When `Set.range f` contains
at least three alternatives and `V` is finite, strict-profile Gibbard–Satterthwaite produces a
dictator `i` on strict profiles. If `i` ever strictly preferred some `a ∈ Set.range f` to `f P`
at a weak profile `P`, then replacing `P i` by a strict ranking with `a` on top cannot produce `a`
(by strategy-proofness from `P`), so it produces some `x ≠ a`; subsequently moving `x` strictly to
the top for every other voter `j ≠ i` preserves the outcome `x` and reaches a strict profile where
`i` ranks `a` strictly above `x`, contradicting that `i` dictates on strict profiles.

**Tie-breaking under indifference.** Unlike the strict-profile setting, a strategy-proof rule onto
at least three alternatives is no longer determined by its dictator alone: when dictator `i` is
indifferent among several top alternatives, subsequent voters may break ties without sacrificing
strategy-proofness (`WeakSocialChoiceFunction.serialDictatorship`).

## Main definitions

* `WeakSocialChoiceFunction`: functions from weak preference profiles to alternatives.
* `WeakSocialChoiceFunction.IsStrategyProof`: no voter strictly gains by misreporting.
* `WeakSocialChoiceFunction.IsDictator`, `WeakSocialChoiceFunction.IsDictatorial`: voter `i` always
  gets an outcome weakly top-ranked among `Set.range f`.
* `WeakSocialChoiceFunction.lexRanking`: lexicographic composition of a list of voters' weak
  rankings broken at the end by a strict ranking.
* `WeakSocialChoiceFunction.serialDictatorship`: lexicographic serial dictatorship along a voter
  priority list with a fixed strict tie-breaking ranking.

## Main results

* `WeakSocialChoiceFunction.isDictatorial_of_isStrategyProof`: **Gibbard–Satterthwaite allowing
  individual indifference**, for a range of at least three alternatives.
* `WeakSocialChoiceFunction.existsUnique_isDictator_of_isStrategyProof`: uniqueness of the dictator.
* `WeakSocialChoiceFunction.isDictatorial_of_isStrategyProof_of_surjective`: the onto form.
* `WeakSocialChoiceFunction.isStrategyProof_serialDictatorship`,
  `WeakSocialChoiceFunction.isDictator_serialDictatorship`,
  `WeakSocialChoiceFunction.surjective_serialDictatorship`,
  `WeakSocialChoiceFunction.serialDictatorship_depends_on_second`: serial dictatorship is
  strategy-proof, surjective, dictated by its first voter, and genuinely depends on its second
  voter on indifferent profiles.

## References

* [A. Gibbard, *Manipulation of voting schemes: a general result*][Gibbard1973] (primary paper not
  inspected; no theorem number claimed)
* [M. A. Satterthwaite, *Strategy-proofness and Arrow's conditions*][Satterthwaite1975] (primary
  paper not inspected; no theorem number claimed)
-/

public section

namespace Cslib.GameTheory.SocialChoice

variable {V A : Type*}

/-- A **social choice function on weak profiles**: chooses one alternative from every profile of
weak individual rankings (complete preorders allowing indifference). -/
abbrev WeakSocialChoiceFunction (V A : Type*) := WeakProfile V A → A

namespace WeakSocialChoiceFunction

variable (f : WeakSocialChoiceFunction V A)

/-- `f` is **strategy-proof** on weak profiles: no voter can strictly gain by misreporting their
weak ranking while the other voters keep theirs, i.e. voter `i` always ranks `f P` at least as high
as `f Q` whenever `P` and `Q` agree off `i`. -/
@[expose] def IsStrategyProof : Prop :=
  ∀ (P Q : WeakProfile V A) (i : V), (∀ j, j ≠ i → P j = Q j) → (P i).AtLeast (f P) (f Q)

/-- Voter `i` is a **dictator** for `f` on weak profiles: at every profile `P`, the outcome `f P` is
weakly top-ranked by `i` among all alternatives in `Set.range f`. -/
@[expose] def IsDictator (i : V) : Prop :=
  ∀ (P : WeakProfile V A) (x : A), x ∈ Set.range f → (P i).AtLeast (f P) x

/-- `f` is **dictatorial** if it has a dictator. -/
@[expose] def IsDictatorial : Prop := ∃ i, f.IsDictator i

variable {f}

/-- Strategy-proofness on weak profiles, phrased with `Function.update`. -/
theorem isStrategyProof_iff [DecidableEq V] :
    f.IsStrategyProof ↔ ∀ (P : WeakProfile V A) (i : V) (r : WeakRanking A),
      (P i).AtLeast (f P) (f (Function.update P i r)) := by
  refine ⟨fun h P i r => h P _ i fun j hj => (Function.update_of_ne hj r P).symm,
    fun h P Q i hPQ => ?_⟩
  have hQ : Q = Function.update P i (Q i) := funext fun j => by
    by_cases hj : j = i
    · subst hj
      exact (Function.update_self j (Q j) P).symm
    · rw [Function.update_of_ne hj, hPQ j hj]
  rw [hQ]
  exact h P i (Q i)

/-- Restrict a weak-profile social choice function to strict profiles via `Ranking.toWeakRanking`.
-/
private def toStrict (f : WeakSocialChoiceFunction V A) : SocialChoiceFunction V A :=
  fun P => f fun j => (P j).toWeakRanking

private theorem isStrategyProof_toStrict (hf : f.IsStrategyProof) : (toStrict f).IsStrategyProof :=
  fun P Q i hPQ hman =>
    (P i).toWeakRanking_prefers.2 hman
      (hf (fun j => (P j).toWeakRanking) (fun j => (Q j).toWeakRanking) i
        fun j hj => congrArg Ranking.toWeakRanking (hPQ j hj))

/-- Moving the current outcome `f P` strictly to the top of one voter's weak ranking preserves the
outcome. -/
private theorem IsStrategyProof.apply_update_of_isTop [DecidableEq V] (hf : f.IsStrategyProof)
    {P : WeakProfile V A} {j : V} {r : WeakRanking A} (hr : r.IsTop (f P)) :
    f (Function.update P j r) = f P := by
  by_contra hne
  have hle : r.AtLeast (f (Function.update P j r)) (f P) := by
    have := hf (Function.update P j r) P j fun k hk => Function.update_of_ne hk r P
    simpa only [Function.update_self] using this
  exact hr (f (Function.update P j r)) hne hle

/-- Moving the current outcome `f P` strictly to the top of every voter in `S` preserves the
outcome. -/
private theorem IsStrategyProof.apply_ite_of_isTop [DecidableEq V] (hf : f.IsStrategyProof)
    {P : WeakProfile V A} (S : Finset V) (R : WeakProfile V A)
    (hR : ∀ j ∈ S, (R j).IsTop (f P)) :
    f (fun j => if j ∈ S then R j else P j) = f P := by
  induction S using Finset.induction_on with
  | empty => exact congrArg f (funext fun _ => by simp)
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, (R j).IsTop (f P) := fun j hj => hR j (Finset.mem_insert_of_mem hj)
    have hprev := ih hs
    have hupd : (fun j => if j ∈ insert i s then R j else P j) =
        Function.update (fun j => if j ∈ s then R j else P j) i (R i) := funext fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [Finset.mem_insert_self, ite_true, Function.update_self]
      · simp only [Finset.mem_insert, hji, false_or, Function.update_of_ne hji]
    rw [hupd]
    exact (hf.apply_update_of_isTop (hprev.symm ▸ hR i (Finset.mem_insert_self i s))).trans hprev

private theorem range_toStrict [Finite V] (hf : f.IsStrategyProof) :
    Set.range (toStrict f) = Set.range f := by
  classical
  have := Fintype.ofFinite V
  refine Set.Subset.antisymm (fun _ ⟨P, hP⟩ => ⟨fun j => (P j).toWeakRanking, hP⟩) ?_
  rintro x ⟨P, rfl⟩
  obtain ⟨r₀⟩ := Ranking.nonempty A
  have htop : (r₀.toTop (f P)).toWeakRanking.IsTop (f P) := fun y hy =>
    (r₀.toTop (f P)).toWeakRanking_prefers.2 (r₀.isTop_toTop (f P) y hy)
  have h := hf.apply_ite_of_isTop Finset.univ (fun _ => (r₀.toTop (f P)).toWeakRanking)
    fun _ _ => htop
  refine ⟨fun _ => r₀.toTop (f P), ?_⟩
  simpa only [toStrict, Finset.mem_univ, ite_true] using h

/-- With at least two alternatives in the range of `f`, a weak-profile rule has at most one
dictator. -/
theorem IsDictator.unique (h2 : (Set.range f).Nontrivial) {i j : V}
    (hi : f.IsDictator i) (hj : f.IsDictator j) : i = j := by
  classical
  by_contra hij
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  obtain ⟨r₀⟩ := Ranking.nonempty A
  let P : WeakProfile V A :=
    fun k => if k = i then (r₀.toTop a).toWeakRanking else (r₀.toTop b).toWeakRanking
  have hfa : f P = a := by
    by_contra hne
    have hle : (r₀.toTop a).toWeakRanking.AtLeast (f P) a := by
      simpa only [P, ite_true] using hi P a ha
    exact ((r₀.toTop a).toWeakRanking_prefers.2 (r₀.isTop_toTop a (f P) hne)) hle
  have hfb : f P = b := by
    by_contra hne
    have hle : (r₀.toTop b).toWeakRanking.AtLeast (f P) b := by
      simpa only [P, Ne.symm hij, ite_false] using hj P b hb
    exact ((r₀.toTop b).toWeakRanking_prefers.2 (r₀.isTop_toTop b (f P) hne)) hle
  exact hab (hfa.symm.trans hfb)

/-- **Gibbard–Satterthwaite theorem allowing individual indifference** ([Gibbard1973],
[Satterthwaite1975]): with finitely many voters, every strategy-proof social choice function on weak
individual rankings whose range has at least three alternatives has a dictator (whose weakly
top-ranked alternative in the range is always chosen). -/
theorem isDictatorial_of_isStrategyProof [Finite V] (hf : f.IsStrategyProof)
    (h3 : 3 ≤ (Set.range f).encard) : f.IsDictatorial := by
  classical
  have := Fintype.ofFinite V
  have h3' : 3 ≤ (Set.range (toStrict f)).encard := by rwa [range_toStrict hf]
  obtain ⟨i, hi⟩ :=
    SocialChoiceFunction.isDictatorial_of_isStrategyProof (isStrategyProof_toStrict hf) h3'
  refine ⟨i, fun P a ha => ?_⟩
  by_contra hnot
  obtain ⟨r₀⟩ := Ranking.nonempty A
  let P₁ : WeakProfile V A := Function.update P i (r₀.toTop a).toWeakRanking
  have hne : f P₁ ≠ a := by
    intro hfa
    have hle := hf P P₁ i fun j hj => (Function.update_of_ne hj _ P).symm
    exact hnot (hfa ▸ hle)
  set x := f P₁
  have htopx : (r₀.toTop x).toWeakRanking.IsTop x := fun y hy =>
    (r₀.toTop x).toWeakRanking_prefers.2 (r₀.isTop_toTop x y hy)
  have hfix : f (fun j => if j ∈ Finset.univ.erase i then (r₀.toTop x).toWeakRanking else P₁ j) =
      x :=
    hf.apply_ite_of_isTop (Finset.univ.erase i) (fun _ => (r₀.toTop x).toWeakRanking)
      fun _ _ => htopx
  let Qs : Profile V A := fun j => if j = i then r₀.toTop a else r₀.toTop x
  have hQs : (fun j => if j ∈ Finset.univ.erase i then (r₀.toTop x).toWeakRanking else P₁ j) =
      fun j => (Qs j).toWeakRanking := funext fun j => by
    by_cases hji : j = i
    · subst hji
      simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ite_false, P₁,
        Function.update_self, Qs, ite_true]
    · simp only [Finset.mem_erase, ne_eq, hji, not_false_eq_true, Finset.mem_univ, and_self,
        ite_true, Qs, ite_false]
  rw [hQs] at hfix
  have ha' : a ∈ Set.range (toStrict f) := (range_toStrict hf).symm ▸ ha
  have hpref : (Qs i).Prefers (toStrict f Qs) a :=
    hi Qs a ha' (by rw [toStrict, hfix]; exact hne.symm)
  rw [toStrict, hfix] at hpref
  simp only [Qs, ite_true] at hpref
  exact (r₀.toTop a).asymm (r₀.isTop_toTop a x hne) hpref

/-- Under the hypotheses of weak-order Gibbard–Satterthwaite, the dictator is unique. -/
theorem existsUnique_isDictator_of_isStrategyProof [Finite V] (hf : f.IsStrategyProof)
    (h3 : 3 ≤ (Set.range f).encard) : ∃! i, f.IsDictator i := by
  obtain ⟨t, ht, ht3⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨a, b, _, hab, _, _, rfl⟩ := Set.encard_eq_three.1 ht3
  have h2 : (Set.range f).Nontrivial := ⟨a, ht (by simp), b, ht (by simp), hab⟩
  obtain ⟨i, hi⟩ := isDictatorial_of_isStrategyProof hf h3
  exact ⟨i, hi, fun j hj => hj.unique h2 hi⟩

/-- **Gibbard–Satterthwaite allowing individual indifference** for rules onto `A`: with finitely
many voters and at least three alternatives, every surjective strategy-proof rule on weak profiles
is dictatorial. -/
theorem isDictatorial_of_isStrategyProof_of_surjective [Finite V] (hf : f.IsStrategyProof)
    (hs : Function.Surjective f) (h3 : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    f.IsDictatorial := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
  refine isDictatorial_of_isStrategyProof hf ?_
  rw [hs.range_eq, ← Set.encard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
  exact Set.encard_le_encard (Set.subset_univ _)

/-! ### Lexicographic serial dictatorship -/

section SerialDictatorship

/-- Restrict a weak ranking to a subset of alternatives. -/
private def restrictWeak (R : WeakRanking A) (S : Set A) : WeakRanking S where
  AtLeast x y := R.AtLeast x y
  total x y := R.total x y
  trans x y z := R.trans x y z

/-- Refine a weak ranking `R` by breaking ties with a strict ranking `rest`. -/
private def lexCons (R : WeakRanking A) (rest : Ranking A) : Ranking A where
  Prefers a b := R.Prefers a b ∨ (R.AtLeast a b ∧ R.AtLeast b a ∧ rest.Prefers a b)
  irrefl a h := h.elim (R.prefers_irrefl a) fun ⟨_, _, hr⟩ => rest.irrefl a hr
  trans a b c := by
    rintro (h1 | ⟨hab, hba, hr1⟩) (h2 | ⟨hbc, hcb, hr2⟩)
    · exact Or.inl (R.prefers_trans h1 h2)
    · exact Or.inl fun hca => h1 (R.trans _ _ _ hbc hca)
    · exact Or.inl fun hca => h2 (R.trans _ _ _ hca hab)
    · exact Or.inr ⟨R.trans _ _ _ hab hbc, R.trans _ _ _ hcb hba, rest.trans _ _ _ hr1 hr2⟩
  total a b hab := by
    by_cases h1 : R.Prefers a b
    · exact Or.inl (Or.inl h1)
    by_cases h2 : R.Prefers b a
    · exact Or.inr (Or.inl h2)
    have hba : R.AtLeast b a := not_not.1 h1
    have hab' : R.AtLeast a b := not_not.1 h2
    exact (rest.total a b hab).imp (fun h => Or.inr ⟨hab', hba, h⟩)
      fun h => Or.inr ⟨hba, hab', h⟩

/-- Lexicographic composition of a list of voters' weak rankings broken at the end by a strict
ranking `t`: earlier voters take strict precedence, and ties pass to the remaining voters and
finally to `t`. -/
def lexRanking (P : WeakProfile V A) (order : List V) (t : Ranking A) : Ranking A :=
  match order with
  | [] => t
  | v :: vs => lexCons (P v) (lexRanking P vs t)

@[simp] theorem lexRanking_nil (P : WeakProfile V A) (t : Ranking A) :
    lexRanking P [] t = t := by rfl

@[simp] theorem lexRanking_cons_prefers (P : WeakProfile V A) (v : V) (vs : List V) (t : Ranking A)
    {a b : A} :
    (lexRanking P (v :: vs) t).Prefers a b ↔
      (P v).Prefers a b ∨
        ((P v).AtLeast a b ∧ (P v).AtLeast b a ∧ (lexRanking P vs t).Prefers a b) := by
  rfl

private theorem lexRanking_restrict (P : WeakProfile V A) (S : Set A) (order : List V)
    (t : Ranking A) :
    lexRanking (fun i => restrictWeak (P i) S) order (t.restrict S) =
      (lexRanking P order t).restrict S := by
  induction order with
  | nil => rfl
  | cons v vs ih =>
    ext x y
    simp only [lexRanking_cons_prefers, Ranking.restrict_prefers, ih]
    rfl

/-- **Serial (lexicographic) dictatorship** along a priority list `order : List V` with final strict
tie-breaker `t : Ranking A`: picks the top alternative of `lexRanking P order t`. -/
@[expose] noncomputable def serialDictatorship [Finite A] [Nonempty A]
    (order : List V) (t : Ranking A) : WeakSocialChoiceFunction V A :=
  fun P => (lexRanking P order t).top

private theorem serialDictatorship_atLeast_head [Finite A] [Nonempty A]
    (v : V) (vs : List V) (t : Ranking A) (P : WeakProfile V A) (x : A) :
    (P v).AtLeast (serialDictatorship (v :: vs) t P) x := by
  by_cases hx : x = serialDictatorship (v :: vs) t P
  · exact hx ▸ (P v).refl _
  · have htop := (lexRanking P (v :: vs) t).isTop_top x hx
    rcases (lexRanking_cons_prefers P v vs t).1 htop with h | ⟨h, _, _⟩
    · exact (P v).atLeast_of_prefers h
    · exact h

/-- Serial dictatorship is strategy-proof on weak profiles for every priority list `order` and
tie-breaking ranking `t`. -/
theorem isStrategyProof_serialDictatorship [Finite A] [Nonempty A]
    (order : List V) (t : Ranking A) :
    (serialDictatorship (V := V) order t).IsStrategyProof := by
  induction order generalizing A with
  | nil =>
    intro P Q _ _
    simp only [serialDictatorship, lexRanking_nil]
    exact (P _).refl _
  | cons v vs ih =>
    intro P Q i hPQ
    by_cases hi : i = v
    · subst hi
      exact serialDictatorship_atLeast_head i vs t P (serialDictatorship (i :: vs) t Q)
    · have hPvQ : P v = Q v := hPQ v (Ne.symm hi)
      let T : Set A := {x | ∀ y, (P v).AtLeast x y}
      have haT : serialDictatorship (v :: vs) t P ∈ T :=
        serialDictatorship_atLeast_head v vs t P
      have hbT : serialDictatorship (v :: vs) t Q ∈ T := fun y =>
        hPvQ ▸ serialDictatorship_atLeast_head v vs t Q y
      have : Nonempty T := ⟨⟨_, haT⟩⟩
      let P' : WeakProfile V T := fun k => restrictWeak (P k) T
      let Q' : WeakProfile V T := fun k => restrictWeak (Q k) T
      have htop_eq (R : WeakProfile V A) (hRv : R v = P v)
          (hmem : serialDictatorship (v :: vs) t R ∈ T) :
          (⟨serialDictatorship (v :: vs) t R, hmem⟩ : T) =
            serialDictatorship vs (t.restrict T) (fun k => restrictWeak (R k) T) := by
        refine ((lexRanking (fun k => restrictWeak (R k) T) vs (t.restrict T)).isTop_iff_eq_top).1
          fun y hy => ?_
        have hne : (y : A) ≠ serialDictatorship (v :: vs) t R := fun h => hy (Subtype.ext h)
        have htop := (lexRanking R (v :: vs) t).isTop_top y hne
        rw [lexRanking_cons_prefers, hRv] at htop
        have hlex : (lexRanking R vs t).Prefers (serialDictatorship (v :: vs) t R) y :=
          htop.elim (fun h => absurd (y.property _) h) fun ⟨_, _, h⟩ => h
        rw [lexRanking_restrict, Ranking.restrict_prefers]
        exact hlex
      have hP' := htop_eq P rfl haT
      have hQ' := htop_eq Q hPvQ.symm hbT
      have hih := ih (t.restrict T) P' Q' i fun j hj => by
        simp only [P', Q', hPQ j hj]
      change (P' i).AtLeast ⟨serialDictatorship (v :: vs) t P, haT⟩
        ⟨serialDictatorship (v :: vs) t Q, hbT⟩
      rw [hP', hQ']
      exact hih

/-- The first voter in a nonempty priority list is a dictator for `serialDictatorship`. -/
theorem isDictator_serialDictatorship [Finite A] [Nonempty A]
    (v : V) (vs : List V) (t : Ranking A) :
    (serialDictatorship (V := V) (v :: vs) t).IsDictator v :=
  fun P x _ => serialDictatorship_atLeast_head v vs t P x

/-- A serial dictatorship with a nonempty priority list is surjective. -/
theorem surjective_serialDictatorship [Finite A] [Nonempty A]
    (v : V) (vs : List V) (t : Ranking A) :
    Function.Surjective (serialDictatorship (V := V) (v :: vs) t) := by
  intro a
  obtain ⟨r₀⟩ := Ranking.nonempty A
  refine ⟨fun _ => (r₀.toTop a).toWeakRanking, ?_⟩
  refine ((lexRanking _ (v :: vs) t).isTop_iff_eq_top.1 fun x hx => ?_).symm
  rw [lexRanking_cons_prefers]
  exact Or.inl ((r₀.toTop a).toWeakRanking_prefers.2 (r₀.isTop_toTop a x hx))

/-- On weak profiles with at least two voters and two alternatives, `serialDictatorship [i, j] t`
genuinely depends on voter `j`'s ballot when `i` is indifferent, separating weak-order
Gibbard–Satterthwaite from strict-profile uniqueness of pure dictatorships. -/
theorem serialDictatorship_depends_on_second [Finite A] [Nontrivial A]
    {i j : V} (hij : i ≠ j) (t : Ranking A) :
    ∃ P Q : WeakProfile V A, (∀ k, k ≠ j → P k = Q k) ∧
      serialDictatorship [i, j] t P ≠ serialDictatorship [i, j] t Q := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  obtain ⟨r₀⟩ := Ranking.nonempty A
  let indiff : WeakRanking A := ⟨fun _ _ => True, fun _ _ => .inl trivial, fun _ _ _ _ _ => trivial⟩
  let P : WeakProfile V A :=
    fun k => if k = i then indiff else (r₀.toTop a).toWeakRanking
  have hP : serialDictatorship [i, j] t P = a := by
    refine ((lexRanking P [i, j] t).isTop_iff_eq_top.1 fun x hx => ?_).symm
    rw [lexRanking_cons_prefers]
    refine Or.inr ⟨by simp [P, indiff], by simp [P, indiff], ?_⟩
    rw [lexRanking_cons_prefers]
    refine Or.inl ?_
    simp only [P, Ne.symm hij, ite_false, Ranking.toWeakRanking_prefers]
    exact r₀.isTop_toTop a x hx
  refine ⟨P, Function.update P j (r₀.toTop b).toWeakRanking,
    fun k hk => (Function.update_of_ne hk _ P).symm, ?_⟩
  have hQ : serialDictatorship [i, j] t (Function.update P j (r₀.toTop b).toWeakRanking) = b := by
    refine ((lexRanking _ [i, j] t).isTop_iff_eq_top.1 fun x hx => ?_).symm
    rw [lexRanking_cons_prefers]
    refine Or.inr ⟨by simp [P, hij, indiff], by simp [P, hij, indiff], ?_⟩
    rw [lexRanking_cons_prefers]
    refine Or.inl ?_
    simp only [Function.update_self, Ranking.toWeakRanking_prefers]
    exact r₀.isTop_toTop b x hx
  rw [hP, hQ]
  exact hab

end SerialDictatorship

end WeakSocialChoiceFunction

end Cslib.GameTheory.SocialChoice
