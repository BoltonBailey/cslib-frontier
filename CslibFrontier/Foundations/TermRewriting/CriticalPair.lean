/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.TermRewriting.Unification
public import Cslib.Foundations.Relation.Confluence
public import Cslib.Foundations.Syntax.Congruence
import Cslib.Foundations.Relation.Termination

/-!
# Term Rewriting and the Critical-Pair Theorem

This module defines first-order term rewriting systems (TRSs), single-step contextual reduction,
critical pairs via disjoint variable renaming and most general unifiers, and proves the
Knuth–Bendix / Huet critical-pair theorem (Jantzen [Jantzen1997], Vol. III, Ch. 5, §3,
Definition 3.2 and Theorem 3.1, p. 280; [Baader1998], §6.2, Definition 6.2.1 and Theorem 6.2.4).
Combining local confluence with CSLib's generic Newman's lemma
(`Relation.LocallyConfluent.terminating_toConfluent`) yields the confluence characterization for
terminating term rewriting systems.

## Main definitions

* `Cslib.TermRewriting.Rule`: a first-order rewrite rule `lhs → rhs`.
* `Cslib.TermRewriting.Step`: single-step term rewriting at a position under a substitution.
* `Cslib.TermRewriting.IsCriticalPair`: critical pairs formed by overlapping two rules (renamed
  apart into `α ⊕ α` via `Sum.inl` and `Sum.inr`) at a non-variable position with an MGU,
  excluding trivial self-root overlaps (`r₁ = r₂ ∧ p = []`) [Jantzen1997, Definition 3.2].
* `Cslib.TermRewriting.criticalPairsOfList`: computable enumeration of critical pairs for a finite
  list of rewrite rules using Martelli–Montanari unification (`unify`).

## Main results

* `Cslib.TermRewriting.step_iff_exists_context`: equivalence between position-based rewriting and
  CSLib single-hole contexts (`HasContext`), together with `LawfulCongruence` for equational
  closure (`Relation.EqvGen (Step R)`).
* `Cslib.TermRewriting.locallyConfluent_of_criticalPairs_joinable`: if every rule satisfies
  `termVars r.rhs ⊆ termVars r.lhs` and all critical pairs are joinable, then `Step R` is locally
  confluent on `L.Term β` for every variable type `β` (including ground terms).
* `Cslib.TermRewriting.locallyConfluent_sum_iff_criticalPairs_joinable`,
  `Cslib.TermRewriting.locallyConfluent_iff_criticalPairs_joinable`: critical-pair theorem
  characterizing local confluence by joinability of all critical pairs [Jantzen1997, Theorem 3.1].
* `Cslib.TermRewriting.termVars_rhs_subset_of_terminating`: termination over a nonempty term
  algebra automatically implies `termVars r.rhs ⊆ termVars r.lhs` for every rule `r ∈ R`.
* `Cslib.TermRewriting.confluent_of_terminating_of_criticalPairs_joinable`,
  `Cslib.TermRewriting.confluent_iff_criticalPairs_joinable`: Knuth–Bendix confluence theorem for
  terminating TRSs via CSLib's Newman's lemma (without an extra variable-inclusion hypothesis).
* `Cslib.TermRewriting.isCriticalPair_of_mem_criticalPairsOfList`,
  `Cslib.TermRewriting.criticalPairs_joinable_of_criticalPairsOfList`: soundness and completeness
  of `criticalPairsOfList` for finite TRSs (every enumerated pair is a critical pair, and
  joinability of the enumerated pairs suffices for joinability of all critical pairs).

## References

* [F. Baader, T. Nipkow, *Term Rewriting and All That*][Baader1998]
* [M. Jantzen, *Basics of Term Rewriting*][Jantzen1997]
-/

public section

namespace Cslib.TermRewriting

open FirstOrder FirstOrder.Language Relation

universe u v w w' w''

variable {L : FirstOrder.Language.{u, v}} {α : Type w} {β : Type w'} {γ : Type w''}

/-! ### Rewrite Rules and Single-Step Reduction -/

/-- A first-order rewrite rule `lhs → rhs` over signature `L` and variable type `α`. -/
structure Rule (L : FirstOrder.Language.{u, v}) (α : Type w) : Type max u w where
  /-- Left-hand side pattern of the rule. -/
  lhs : L.Term α
  /-- Right-hand side replacement template of the rule. -/
  rhs : L.Term α

instance [DecidableEq α] [∀ n, DecidableEq (L.Functions n)] : DecidableEq (Rule L α) :=
  fun r₁ r₂ =>
    decidable_of_iff (r₁.lhs = r₂.lhs ∧ r₁.rhs = r₂.rhs) <| by
      cases r₁; cases r₂; simp

/-- Single-step term rewriting `Step R s t`: there exist a rule `r ∈ R`, a position `p`, and a
substitution `σ : α → L.Term β` matching `r.lhs` at `p` in `s` and replacing that subterm with
`r.rhs.subst σ`. -/
@[expose] def Step (R : Set (Rule L α)) (s t : L.Term β) : Prop :=
  ∃ r ∈ R, ∃ (p : Position) (σ : α → L.Term β),
    atPos? s p = some (r.lhs.subst σ) ∧ replaceAt? s p (r.rhs.subst σ) = some t

/-- Applying a rule at the root position yields a single rewrite step. -/
theorem step_root {R : Set (Rule L α)} {r : Rule L α} (hr : r ∈ R) (σ : α → L.Term β) :
    Step R (r.lhs.subst σ) (r.rhs.subst σ) :=
  ⟨r, hr, [], σ, rfl, rfl⟩

/-- Rewriting a subterm at a valid position `p` lifts to a rewrite step on the outer term. -/
theorem Step.replaceAt? {R : Set (Rule L α)} {s u v t : L.Term β} {p : Position}
    (hp : atPos? s p = some u) (hstep : Step R u v) (hrep : replaceAt? s p v = some t) :
    Step R s t := by
  obtain ⟨r, hr, q, σ, hq, hqv⟩ := hstep
  refine ⟨r, hr, p ++ q, σ, ?_, ?_⟩
  · rw [atPos?_append, hp]
    exact hq
  · rw [replaceAt?_append hp hqv]
    exact hrep

/-- Rewriting is closed under single-hole term contexts. -/
theorem Step.context {R : Set (Rule L α)} (c : Context L β) {u v : L.Term β} (h : Step R u v) :
    Step R (c.fill u) (c.fill v) :=
  h.replaceAt? (atPos?_fill_holePos c u) (replaceAt?_fill_holePos c u v)

/-- Rewriting the `i`-th argument of a function application lifts to a single rewrite step. -/
theorem Step.func_update {R : Set (Rule L α)} {n : ℕ} (f : L.Functions n)
    (args : Fin n → L.Term β) (i : Fin n) {u v : L.Term β} (h : Step R u v) :
    Step R (.func f (Function.update args i u)) (.func f (Function.update args i v)) :=
  h.context (.func f i .hole args)

/-- Rewriting the argument of a unary function application lifts to a single rewrite step. -/
theorem Step.apply₁ {R : Set (Rule L α)} (f : L.Functions 1) {u v : L.Term β}
    (h : Step R u v) : Step R (f.apply₁ u) (f.apply₁ v) := by
  have hup (w : L.Term β) : Function.update ![u] 0 w = ![w] :=
    funext (Fin.cases (Function.update_self ..) fun i => i.elim0)
  simpa only [Functions.apply₁, hup] using h.func_update f ![u] 0

/-- Rewriting the second argument of a binary function application lifts to a single rewrite
step. -/
theorem Step.apply₂_right {R : Set (Rule L α)} (f : L.Functions 2) (a : L.Term β)
    {u v : L.Term β} (h : Step R u v) : Step R (f.apply₂ a u) (f.apply₂ a v) := by
  have hup (w : L.Term β) : Function.update ![a, u] 1 w = ![a, w] :=
    funext (Fin.cases (Function.update_of_ne (Fin.succ_ne_zero 0).symm ..)
      (Fin.cases (Function.update_self ..) fun i => i.elim0))
  simpa only [Functions.apply₂, hup] using h.func_update f ![a, u] 1

/-- Position-based rewriting coincides with contextual rewriting via `Context` (`HasContext`). -/
theorem step_iff_exists_context {R : Set (Rule L α)} {s t : L.Term β} :
    Step R s t ↔
      ∃ r ∈ R, ∃ (c : Context L β) (σ : α → L.Term β),
        s = c.fill (r.lhs.subst σ) ∧ t = c.fill (r.rhs.subst σ) := by
  constructor
  · rintro ⟨r, hr, p, σ, hp, hrep⟩
    obtain ⟨c, _, hcfill, hcrep⟩ := exists_context_of_atPos? hp
    have ht : t = c.fill (r.rhs.subst σ) := Option.some.inj (hrep.symm.trans (hcrep _))
    exact ⟨r, hr, c, σ, hcfill.symm, ht⟩
  · rintro ⟨r, hr, c, σ, rfl, rfl⟩
    exact (step_root hr σ).context c

/-- Multi-step rewriting is closed under single-hole contexts. -/
theorem reflTransGen_step_context {R : Set (Rule L α)} (c : Context L β) {u v : L.Term β}
    (h : ReflTransGen (Step R) u v) : ReflTransGen (Step R) (c.fill u) (c.fill v) :=
  ReflTransGen.lift c.fill (fun _ _ hstep => hstep.context c) _ _ h

/-- Multi-step joinability is closed under single-hole contexts. -/
theorem join_reflTransGen_step_context {R : Set (Rule L α)} (c : Context L β) {u v : L.Term β}
    (h : Join (ReflTransGen (Step R)) u v) :
    Join (ReflTransGen (Step R)) (c.fill u) (c.fill v) := by
  obtain ⟨w, hu, hv⟩ := h
  exact ⟨c.fill w, reflTransGen_step_context c hu, reflTransGen_step_context c hv⟩

/-- Single-step rewriting is closed under arbitrary substitutions. -/
theorem Step.subst {R : Set (Rule L α)} (τ : β → L.Term γ) {s t : L.Term β} (h : Step R s t) :
    Step R (s.subst τ) (t.subst τ) := by
  obtain ⟨r, hr, p, σ, hp, hrep⟩ := h
  refine ⟨r, hr, p, substComp τ σ, ?_, ?_⟩
  · rw [← subst_subst]
    exact atPos?_subst_of_atPos? τ hp
  · rw [← subst_subst]
    exact replaceAt?_subst τ hrep

/-- Multi-step rewriting is closed under arbitrary substitutions. -/
theorem reflTransGen_step_subst {R : Set (Rule L α)} (τ : β → L.Term γ) {s t : L.Term β}
    (h : ReflTransGen (Step R) s t) : ReflTransGen (Step R) (s.subst τ) (t.subst τ) :=
  ReflTransGen.lift (fun u => u.subst τ) (fun _ _ hstep => hstep.subst τ) _ _ h

/-- Multi-step joinability is closed under arbitrary substitutions. -/
theorem join_reflTransGen_step_subst {R : Set (Rule L α)} (τ : β → L.Term γ) {s t : L.Term β}
    (h : Join (ReflTransGen (Step R)) s t) :
    Join (ReflTransGen (Step R)) (s.subst τ) (t.subst τ) := by
  obtain ⟨w, hs, ht⟩ := h
  exact ⟨w.subst τ, reflTransGen_step_subst τ hs, reflTransGen_step_subst τ ht⟩

/-- Single-step rewriting is closed under arbitrary variable relabellings. -/
theorem Step.relabel {R : Set (Rule L α)} (f : β → γ) {s t : L.Term β} (h : Step R s t) :
    Step R (s.relabel f) (t.relabel f) := by
  simpa only [relabel_eq_subst] using h.subst (fun x => .var (f x))

/-- Multi-step joinability is closed under arbitrary variable relabellings. -/
theorem join_reflTransGen_step_relabel {R : Set (Rule L α)} (f : β → γ) {s t : L.Term β}
    (h : Join (ReflTransGen (Step R)) s t) :
    Join (ReflTransGen (Step R)) (s.relabel f) (t.relabel f) := by
  simpa only [relabel_eq_subst] using join_reflTransGen_step_subst (fun x => .var (f x)) h

/-- Equational closure of single-step rewriting is preserved by single-hole contexts. -/
theorem eqvGen_step_context {R : Set (Rule L α)} (c : Context L β) {u v : L.Term β}
    (h : EqvGen (Step R) u v) : EqvGen (Step R) (c.fill u) (c.fill v) :=
  Quot.eqvGen_exact <|
    congrArg (Quot.lift (fun t => Quot.mk (Step R) (c.fill t))
      fun _ _ hr => Quot.sound (hr.context c)) (Quot.eqvGen_sound h)

/-- Register equational closure `EqvGen (Step R)` as a congruence relation for `≡[·]` notation. -/
scoped instance instCongruenceEqvGenStep (R : Set (Rule L α)) :
    Cslib.Congruence (EqvGen (Step (β := β) R)) := ⟨⟩

/-- Equational closure `EqvGen (Step R)` is a lawful congruence under single-hole term contexts. -/
scoped instance instLawfulCongruenceEqvGenStep (R : Set (Rule L α)) :
    Cslib.LawfulCongruence (EqvGen (Step (β := β) R)) where
  refl := EqvGen.refl
  symm := fun _ _ => EqvGen.symm _ _
  trans := fun _ _ _ => EqvGen.trans _ _ _
  elim := fun c _ _ h => eqvGen_step_context c h

/-! ### Parallel Argument and Substitution Rewriting -/

private theorem reflTransGen_step_func {R : Set (Rule L α)} {n : ℕ} (f : L.Functions n)
    {ts us : Fin n → L.Term β} (h : ∀ i, ReflTransGen (Step R) (ts i) (us i)) :
    ReflTransGen (Step R) (.func f ts) (.func f us) := by
  suffices ∀ k (hk : k ≤ n),
      ReflTransGen (Step R) (.func f ts) (.func f fun i => if i.val < k then us i else ts i) by
    have hfull := this n le_rfl
    have heq : (fun i : Fin n => if i.val < n then us i else ts i) = us := by
      funext i
      simp [i.isLt]
    rwa [heq] at hfull
  intro k hk
  induction k with
  | zero => simpa using ReflTransGen.refl
  | succ k ih =>
    have hlt : k < n := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_lt hlt)
    let args : Fin n → L.Term β := fun i => if i.val < k then us i else ts i
    let c : Context L β := .func f ⟨k, hlt⟩ .hole args
    have hfill1 : c.fill (ts ⟨k, hlt⟩) = .func f args := by
      simp only [c, Context.fill_func, Context.fill_hole]
      congr 1
      funext i
      by_cases hi : i = ⟨k, hlt⟩
      · subst hi
        simp [args]
      · simp [Function.update_of_ne hi]
    have hfill2 : c.fill (us ⟨k, hlt⟩) =
        .func f (fun i => if i.val < k + 1 then us i else ts i) := by
      simp only [c, Context.fill_func, Context.fill_hole]
      congr 1
      funext i
      by_cases hi : i = ⟨k, hlt⟩
      · subst hi
        simp
      · have hne : i.val ≠ k := fun hval => hi (Fin.ext hval)
        simp only [Function.update_of_ne hi, args]
        have hiff : i.val < k ↔ i.val < k + 1 := by omega
        simp [hiff]
    refine hprev.trans ?_
    rw [← hfill1, ← hfill2]
    exact reflTransGen_step_context c (h ⟨k, hlt⟩)

/-- If `σ₁ x →* σ₂ x` for every variable `x`, then `t.subst σ₁ →* t.subst σ₂`. -/
theorem reflTransGen_step_subst_of_forall {R : Set (Rule L α)} {σ₁ σ₂ : α → L.Term β}
    (h : ∀ x, ReflTransGen (Step R) (σ₁ x) (σ₂ x)) (t : L.Term α) :
    ReflTransGen (Step R) (t.subst σ₁) (t.subst σ₂) := by
  induction t with
  | var x => exact h x
  | func f ts ih => exact reflTransGen_step_func f ih

private theorem reflTransGen_step_replaceAt?_var_subst {R : Set (Rule L α)} {σ₁ σ₂ : α → L.Term β}
    (hσ : ∀ y, ReflTransGen (Step R) (σ₁ y) (σ₂ y))
    {t : L.Term α} {q₁ : Position} {x : α} {u : L.Term β}
    (hvar : atPos? t q₁ = some (.var x))
    (hrep : replaceAt? (t.subst σ₁) q₁ (σ₂ x) = some u) :
    ReflTransGen (Step R) u (t.subst σ₂) := by
  induction q₁ generalizing t u with
  | nil =>
    cases t <;> cases hvar
    exact Option.some.inj hrep ▸ .refl
  | cons i q₁ ih =>
    rcases t with _ | ⟨f, ts⟩
    · cases hvar
    · simp only [atPos?_func_cons] at hvar
      split_ifs at hvar with hi
      simp only [Term.subst, replaceAt?_func_cons, hi, ↓reduceDIte] at hrep
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp hrep
      refine reflTransGen_step_func f fun j => if hji : j = ⟨i, hi⟩ then ?_ else ?_
      · exact hji.symm ▸ (Function.update_self (f := fun k => (ts k).subst σ₁) ⟨i, hi⟩ s').symm ▸
          ih hvar hs'
      · exact (Function.update_of_ne (f := fun k => (ts k).subst σ₁) hji s').symm ▸
          reflTransGen_step_subst_of_forall hσ (ts j)

/-! ### Critical Pairs and the Critical-Pair Theorem -/

/-- A critical pair of a term rewriting system `R` (Jantzen [Jantzen1997], Vol. III, Ch. 5, §3,
Definition 3.2, p. 280; [Baader1998], Definition 6.2.1).

Rules `r₁, r₂ ∈ R` are renamed apart canonically into `α ⊕ α` via `Sum.inl` and `Sum.inr`. For any
non-variable position `p` of `r₁.lhs.relabel Sum.inl`, excluding the trivial self-root overlap
(`r₁ = r₂ ∧ p = []`), and any MGU `μ` of `(r₁.lhs.relabel Sum.inl)|_p` and
`r₂.lhs.relabel Sum.inr`, the resulting critical pair is `((r₁.rhs.relabel Sum.inl).subst μ,
t₂'.subst μ)` where `t₂'` replaces position `p` of `r₁.lhs.relabel Sum.inl` by
`r₂.rhs.relabel Sum.inr`. -/
@[expose] def IsCriticalPair (R : Set (Rule L α)) (t₁ t₂ : L.Term (α ⊕ α)) : Prop :=
  ∃ r₁ ∈ R, ∃ r₂ ∈ R, ∃ (p : Position) (u : L.Term (α ⊕ α))
    (μ : α ⊕ α → L.Term (α ⊕ α)) (t₂' : L.Term (α ⊕ α)),
      (r₁ ≠ r₂ ∨ p ≠ []) ∧
      IsNonVarPos (r₁.lhs.relabel (Sum.inl : α → α ⊕ α)) p ∧
      atPos? (r₁.lhs.relabel (Sum.inl : α → α ⊕ α)) p = some u ∧
      IsMGU μ u (r₂.lhs.relabel (Sum.inr : α → α ⊕ α)) ∧
      replaceAt? (r₁.lhs.relabel (Sum.inl : α → α ⊕ α)) p
        (r₂.rhs.relabel (Sum.inr : α → α ⊕ α)) = some t₂' ∧
      t₁ = (r₁.rhs.relabel (Sum.inl : α → α ⊕ α)).subst μ ∧
      t₂ = t₂'.subst μ

/-- Every critical pair arises from a single-step peak `t₁ ←_R s →_R t₂` in `L.Term (α ⊕ α)`. -/
theorem IsCriticalPair.exists_peak {R : Set (Rule L α)} {t₁ t₂ : L.Term (α ⊕ α)}
    (h : IsCriticalPair R t₁ t₂) :
    ∃ s : L.Term (α ⊕ α), Step R s t₁ ∧ Step R s t₂ := by
  obtain ⟨r₁, hr₁, r₂, hr₂, p, u, μ, t₂', _, _, hpos, hμ, hrep, rfl, rfl⟩ := h
  refine ⟨(r₁.lhs.relabel Sum.inl).subst μ, ?_, ?_⟩
  · rw [subst_relabel, subst_relabel]
    exact step_root hr₁ (μ ∘ Sum.inl)
  · refine ⟨r₂, hr₂, p, μ ∘ Sum.inr, ?_, ?_⟩
    · rw [atPos?_subst_of_atPos? μ hpos, hμ.1, subst_relabel]
    · rw [← subst_relabel]
      exact replaceAt?_subst μ hrep

private theorem join_nested_peak {R : Set (Rule L α)}
    (hvars : ∀ r ∈ R, termVars r.rhs ⊆ termVars r.lhs)
    (hcp : ∀ t₁ t₂, IsCriticalPair R t₁ t₂ → Join (ReflTransGen (Step R)) t₁ t₂)
    {s t₁ t₂ : L.Term β} {r₁ r₂ : Rule L α} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    {p q : Position} {σ₁ σ₂ : α → L.Term β}
    (hp₁ : atPos? s p = some (r₁.lhs.subst σ₁))
    (hrep₁ : replaceAt? s p (r₁.rhs.subst σ₁) = some t₁)
    (hp₂ : atPos? s (p ++ q) = some (r₂.lhs.subst σ₂))
    (hrep₂ : replaceAt? s (p ++ q) (r₂.rhs.subst σ₂) = some t₂) :
    Join (ReflTransGen (Step R)) t₁ t₂ := by
  obtain ⟨c, _, _, hcrep⟩ := exists_context_of_atPos? hp₁
  rw [atPos?_append, hp₁] at hp₂
  obtain ⟨w, hw⟩ := (exists_replaceAt?_iff (r₁.lhs.subst σ₁) (r₂.rhs.subst σ₂) q).mpr ⟨_, hp₂⟩
  rw [Option.some.inj (hrep₁.symm.trans (hcrep _)),
    Option.some.inj (hrep₂.symm.trans ((replaceAt?_append hp₁ hw).trans (hcrep w)))]
  refine join_reflTransGen_step_context c ?_
  by_cases hnv : IsNonVarPos r₁.lhs q
  · by_cases hself : r₁ = r₂ ∧ q = []
    · obtain ⟨rfl, rfl⟩ := hself
      rw [subst_eq_of_eq_on_termVars fun x hx =>
        eq_on_termVars_of_subst_eq (Option.some.inj hp₂) x (hvars r₁ hr₁ hx)]
      exact Option.some.inj hw ▸ ⟨_, .refl, .refl⟩
    · obtain ⟨n, f, ts, hu₀⟩ := hnv
      have hpos := atPos?_relabel_of_atPos? (Sum.inl : α → α ⊕ α) hu₀
      let σ := Sum.elim σ₁ σ₂
      have hunif : IsUnifier σ ((Term.func f ts).relabel Sum.inl) (r₂.lhs.relabel Sum.inr) := by
        simpa only [IsUnifier, subst_relabel, σ, Sum.elim_comp_inl, Sum.elim_comp_inr] using
          Option.some.inj ((atPos?_subst_of_atPos? σ₁ hu₀).symm.trans hp₂)
      obtain ⟨μ, hμ, habsorb⟩ := exists_isMGU_of_isUnifier hunif
      obtain ⟨t₂', ht₂'⟩ := (exists_replaceAt?_iff _ (r₂.rhs.relabel Sum.inr) q).mpr ⟨_, hpos⟩
      have hjoin := join_reflTransGen_step_subst σ (hcp _ _ ⟨r₁, hr₁, r₂, hr₂, q, _, μ, t₂',
        not_and_or.mp hself, ⟨n, f, _, hpos⟩, hpos, hμ, ht₂', rfl, rfl⟩)
      have hrepσ := replaceAt?_subst σ ht₂'
      simp only [subst_relabel, σ, Sum.elim_comp_inl, Sum.elim_comp_inr] at hrepσ
      rw [subst_subst, subst_subst, show substComp σ μ = σ from funext habsorb] at hjoin
      simpa only [subst_relabel, σ, Sum.elim_comp_inl, Option.some.inj (hrepσ.symm.trans hw)]
        using hjoin
  · classical
    obtain ⟨q₁, q₂, x, rfl, hvar, hσx⟩ :=
      exists_var_prefix_of_atPos?_subst_not_isNonVarPos hp₂ hnv
    obtain ⟨v, hv⟩ := (exists_replaceAt?_iff (σ₁ x) (r₂.rhs.subst σ₂) q₂).mpr ⟨_, hσx⟩
    rw [replaceAt?_append (atPos?_subst_of_atPos? σ₁ hvar) hv] at hw
    have hσstep : ∀ y, ReflTransGen (Step R) (σ₁ y) (Function.update σ₁ x v y) := fun y =>
      if hyx : y = x then
        hyx.symm ▸ (Function.update_self x v σ₁).symm ▸ .single ⟨r₂, hr₂, q₂, σ₂, hσx, hv⟩
      else
        (Function.update_of_ne hyx v σ₁).symm ▸ .refl
    exact ⟨r₁.rhs.subst (Function.update σ₁ x v),
      reflTransGen_step_subst_of_forall hσstep r₁.rhs,
      (reflTransGen_step_replaceAt?_var_subst hσstep hvar
        ((Function.update_self x v σ₁).symm ▸ hw)).tail (step_root hr₁ _)⟩

/-- **Critical-pair lemma (sufficient direction of Jantzen [Jantzen1997], Theorem 3.1, p. 280):**
if every rule satisfies `termVars r.rhs ⊆ termVars r.lhs` and all critical pairs of `R` are
joinable, then `Step R` is locally confluent on `L.Term β` for every variable type `β` (including
ground terms `β = Empty`). -/
theorem locallyConfluent_of_criticalPairs_joinable {R : Set (Rule L α)}
    (hvars : ∀ r ∈ R, termVars r.rhs ⊆ termVars r.lhs)
    (hcp : ∀ t₁ t₂, IsCriticalPair R t₁ t₂ → Join (ReflTransGen (Step R)) t₁ t₂) :
    LocallyConfluent (Step (β := β) R) := by
  intro s t₁ t₂ ⟨r₁, hr₁, p₁, σ₁, hp₁, hrep₁⟩ ⟨r₂, hr₂, p₂, σ₂, hp₂, hrep₂⟩
  rcases prefix_or_prefix_or_disjointPos p₁ p₂ with ⟨q, rfl⟩ | ⟨q, rfl⟩ | hdisj
  · exact join_nested_peak hvars hcp hr₁ hr₂ hp₁ hrep₁ hp₂ hrep₂
  · exact Join₂.swap_iff.mp (join_nested_peak hvars hcp hr₂ hr₁ hp₂ hrep₂ hp₁ hrep₁)
  · obtain ⟨t₃, h13, h23⟩ := replaceAt?_comm_of_disjointPos hdisj hrep₁ hrep₂
    have hp₂' : atPos? t₁ p₂ = some (r₂.lhs.subst σ₂) :=
      (atPos?_replaceAt?_of_disjointPos hdisj hrep₁).trans hp₂
    have hp₁' : atPos? t₂ p₁ = some (r₁.lhs.subst σ₁) :=
      (atPos?_replaceAt?_of_disjointPos hdisj.symm hrep₂).trans hp₁
    exact ⟨t₃, .single ⟨r₂, hr₂, p₂, σ₂, hp₂', h13⟩, .single ⟨r₁, hr₁, p₁, σ₁, hp₁', h23⟩⟩

/-- **Critical-pair theorem on `L.Term (α ⊕ α)`:** local confluence on `L.Term (α ⊕ α)` is
equivalent to joinability of all critical pairs (without requiring `[Infinite α]`). -/
theorem locallyConfluent_sum_iff_criticalPairs_joinable {R : Set (Rule L α)}
    (hvars : ∀ r ∈ R, termVars r.rhs ⊆ termVars r.lhs) :
    LocallyConfluent (Step (β := α ⊕ α) R) ↔
      ∀ t₁ t₂, IsCriticalPair R t₁ t₂ → Join (ReflTransGen (Step R)) t₁ t₂ := by
  refine ⟨fun hlc t₁ t₂ hcp => ?_, locallyConfluent_of_criticalPairs_joinable hvars⟩
  obtain ⟨s, hs₁, hs₂⟩ := hcp.exists_peak
  exact hlc hs₁ hs₂

private theorem exists_relabel_leftInv_on_finset [Infinite α] (S : Finset (α ⊕ α)) :
    ∃ (g : α ⊕ α → α) (h : α → α ⊕ α), ∀ x ∈ S, h (g x) = x := by
  classical
  induction S using Finset.induction with
  | empty =>
    obtain ⟨a₀⟩ := Infinite.nonempty (α := α)
    exact ⟨fun _ => a₀, fun _ => Sum.inl a₀, fun _ hx => (Finset.notMem_empty _ hx).elim⟩
  | @insert x S hx ih =>
    obtain ⟨g, h, hgh⟩ := ih
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (S.image g)
    refine ⟨Function.update g x a, Function.update h a x, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · simp
    · have hyx : y ≠ x := fun heq => hx (heq ▸ hyS)
      have hga : g y ≠ a := fun heq => ha (Finset.mem_image.mpr ⟨y, hyS, heq⟩)
      rw [Function.update_of_ne hyx, Function.update_of_ne hga]
      exact hgh y hyS

/-- **Critical-pair theorem (Jantzen [Jantzen1997], Vol. III, Ch. 5, §3, Theorem 3.1, p. 280;
[Baader1998], Theorem 6.2.4):** over an infinite supply of variables `α`, a term rewriting system
`R` with `termVars r.rhs ⊆ termVars r.lhs` for every `r ∈ R` is locally confluent on `L.Term α` if
and only if all its critical pairs are joinable. -/
theorem locallyConfluent_iff_criticalPairs_joinable [Infinite α] {R : Set (Rule L α)}
    (hvars : ∀ r ∈ R, termVars r.rhs ⊆ termVars r.lhs) :
    LocallyConfluent (Step (β := α) R) ↔
      ∀ t₁ t₂, IsCriticalPair R t₁ t₂ → Join (ReflTransGen (Step R)) t₁ t₂ := by
  refine ⟨fun hlc t₁ t₂ hcp => ?_, locallyConfluent_of_criticalPairs_joinable hvars⟩
  classical
  obtain ⟨s, hs₁, hs₂⟩ := hcp.exists_peak
  obtain ⟨g, h, hgh⟩ := exists_relabel_leftInv_on_finset (t₁.varFinset ∪ t₂.varFinset)
  have hjoin := join_reflTransGen_step_relabel h (hlc (hs₁.relabel g) (hs₂.relabel g))
  have ht₁ : (t₁.relabel g).relabel h = t₁ := by
    rw [Term.relabel_relabel]
    conv_rhs => rw [← Term.relabel_id t₁]
    refine relabel_eq_of_eq_on_termVars fun x hx => ?_
    exact hgh x (Finset.mem_union_left _ ((mem_termVars_iff_mem_varFinset t₁ x).mp hx))
  have ht₂ : (t₂.relabel g).relabel h = t₂ := by
    rw [Term.relabel_relabel]
    conv_rhs => rw [← Term.relabel_id t₂]
    refine relabel_eq_of_eq_on_termVars fun x hx => ?_
    exact hgh x (Finset.mem_union_right _ ((mem_termVars_iff_mem_varFinset t₂ x).mp hx))
  rwa [ht₁, ht₂] at hjoin

/-- In a terminating term rewriting system over a nonempty term algebra, every rule satisfies
`termVars r.rhs ⊆ termVars r.lhs`. -/
theorem termVars_rhs_subset_of_terminating {R : Set (Rule L α)} (hne : Nonempty (L.Term β))
    (hterm : Terminating (Step (β := β) R)) :
    ∀ r ∈ R, termVars r.rhs ⊆ termVars r.lhs := by
  classical
  obtain ⟨t₀⟩ := hne
  intro r hr x hx
  by_contra hnot
  let σ₀ : α → L.Term β := fun _ => t₀
  let s : L.Term β := r.lhs.subst σ₀
  let σ : α → L.Term β := Function.update σ₀ x s
  have hlhs : r.lhs.subst σ = s :=
    subst_eq_of_eq_on_termVars fun y hy =>
      Function.update_of_ne (fun h : y = x => hnot (h ▸ hy)) s σ₀
  obtain ⟨p, hp⟩ := exists_atPos?_of_mem_termVars hx
  have hpos : atPos? (r.rhs.subst σ) p = some s := by
    simpa only [Term.subst, σ, Function.update_self] using atPos?_subst_of_atPos? σ hp
  obtain ⟨c, _, hcfill, _⟩ := exists_context_of_atPos? hpos
  have hstep : Step R s (c.fill s) := by
    simpa only [hlhs, ← hcfill] using step_root hr σ
  have hchain : ∀ n, Step R (c.fill^[n] s) (c.fill^[n + 1] s) := by
    intro n
    induction n with
    | zero => exact hstep
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.context c
  exact (Terminating.iff_isEmpty_chain.mp hterm).false ⟨fun n => c.fill^[n] s, hchain⟩

/-- **Knuth–Bendix confluence theorem (sufficient direction, via CSLib's Newman's lemma):** a
terminating term rewriting system whose critical pairs are all joinable is confluent on `L.Term β`
for every variable type `β` (the variable condition `termVars r.rhs ⊆ termVars r.lhs` follows
automatically from termination on any nonempty term algebra). -/
theorem confluent_of_terminating_of_criticalPairs_joinable {R : Set (Rule L α)}
    (hterm : Terminating (Step (β := β) R))
    (hcp : ∀ t₁ t₂, IsCriticalPair R t₁ t₂ → Join (ReflTransGen (Step R)) t₁ t₂) :
    Confluent (Step (β := β) R) :=
  fun {s _ _} =>
    LocallyConfluent.terminating_toConfluent
      (locallyConfluent_of_criticalPairs_joinable
        (termVars_rhs_subset_of_terminating ⟨s⟩ hterm) hcp)
      hterm

/-- **Knuth–Bendix confluence characterization (Jantzen [Jantzen1997], Ch. 5, §3; [Baader1998],
Corollary 6.2.5):** over an infinite variable type `α`, a terminating term rewriting system is
confluent if and only if all its critical pairs are joinable. -/
theorem confluent_iff_criticalPairs_joinable [Infinite α] {R : Set (Rule L α)}
    (hterm : Terminating (Step (β := α) R)) :
    Confluent (Step (β := α) R) ↔
      ∀ t₁ t₂, IsCriticalPair R t₁ t₂ → Join (ReflTransGen (Step R)) t₁ t₂ := by
  obtain ⟨a⟩ := Infinite.nonempty (α := α)
  exact ⟨fun hc =>
      (locallyConfluent_iff_criticalPairs_joinable
        (termVars_rhs_subset_of_terminating ⟨.var a⟩ hterm)).mp hc.to_locallyConfluent,
    confluent_of_terminating_of_criticalPairs_joinable hterm⟩

/-! ### Computable Critical-Pair Enumeration for Finite TRSs -/

/-- Computable enumeration of critical pairs for a finite list of rewrite rules, using
Martelli–Montanari unification (`unify`) for each non-trivial overlap. -/
@[expose] def criticalPairsOfList [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (R : List (Rule L α)) : List (L.Term (α ⊕ α) × L.Term (α ⊕ α)) :=
  R.flatMap fun r₁ =>
    let l₁ := r₁.lhs.relabel Sum.inl
    let rhs₁ := r₁.rhs.relabel Sum.inl
    (nonVarPositions l₁).flatMap fun p =>
      R.filterMap fun r₂ =>
        if r₁ = r₂ ∧ p = [] then
          none
        else
          match atPos? l₁ p with
          | none => none
          | some u =>
            match unify u (r₂.lhs.relabel Sum.inr) with
            | none => none
            | some μ =>
              (replaceAt? l₁ p (r₂.rhs.relabel Sum.inr)).map fun t₂' =>
                (rhs₁.subst μ, t₂'.subst μ)

/-- Every pair enumerated by `criticalPairsOfList R` is a critical pair of `{r | r ∈ R}`. -/
theorem isCriticalPair_of_mem_criticalPairsOfList [DecidableEq α]
    [∀ n, DecidableEq (L.Functions n)] {R : List (Rule L α)}
    {p : L.Term (α ⊕ α) × L.Term (α ⊕ α)} (hp : p ∈ criticalPairsOfList R) :
    IsCriticalPair {r | r ∈ R} p.1 p.2 := by
  simp only [criticalPairsOfList, List.mem_flatMap, List.mem_filterMap] at hp
  obtain ⟨r₁, hr₁, pos, hpos, r₂, hr₂, hmatch⟩ := hp
  split at hmatch
  · cases hmatch
  · rename_i hself
    split at hmatch
    · cases hmatch
    · rename_i u hat
      split at hmatch
      · cases hmatch
      · rename_i μ hunif
        obtain ⟨t₂', ht₂', rfl⟩ := Option.map_eq_some_iff.mp hmatch
        exact ⟨r₁, hr₁, r₂, hr₂, pos, u, μ, t₂', not_and_or.mp hself,
          (mem_nonVarPositions_iff _ _).mp hpos, hat, unify_isMGU hunif, ht₂', rfl, rfl⟩

/-- For a finite TRS `{r | r ∈ R}`, joinability of every pair in `criticalPairsOfList R` implies
joinability of all critical pairs (under arbitrary MGUs). -/
theorem criticalPairs_joinable_of_criticalPairsOfList [DecidableEq α]
    [∀ n, DecidableEq (L.Functions n)] {R : List (Rule L α)}
    (hjoin : ∀ p ∈ criticalPairsOfList R,
      Join (ReflTransGen (Step {r | r ∈ R})) p.1 p.2) :
    ∀ t₁ t₂, IsCriticalPair {r | r ∈ R} t₁ t₂ →
      Join (ReflTransGen (Step {r | r ∈ R})) t₁ t₂ := by
  intro t₁ t₂ hcp
  obtain ⟨r₁, hr₁, r₂, hr₂, p, u, μ, t₂', hne, hnv, hpos, hμ, hrep, rfl, rfl⟩ := hcp
  obtain ⟨μ₀, hμ₀⟩ := Option.isSome_iff_exists.mp (unify_complete hμ.1)
  have hnotself : ¬ (r₁ = r₂ ∧ p = []) := by
    rintro ⟨rfl, rfl⟩
    exact hne.elim (fun h => h rfl) (fun h => h rfl)
  have hmem : ((r₁.rhs.relabel Sum.inl).subst μ₀, t₂'.subst μ₀) ∈ criticalPairsOfList R := by
    simp only [criticalPairsOfList, List.mem_flatMap, List.mem_filterMap]
    refine ⟨r₁, hr₁, p, (mem_nonVarPositions_iff _ _).mpr hnv, r₂, hr₂, ?_⟩
    simp [hnotself, hpos, hμ₀, hrep]
  have hinst := join_reflTransGen_step_subst μ (hjoin _ hmem)
  have hcomp : substComp μ μ₀ = μ := funext (unify_mgu_general hμ₀ hμ.1)
  simpa only [subst_subst, hcomp] using hinst

/-! ### Checked Finite TRS Demonstration and Boundary Witnesses -/

section Examples

private abbrev assocLang : FirstOrder.Language.{0, 0} where
  Functions
    | 2 => Unit
    | _ => Empty
  Relations _ := Empty

private noncomputable def assocLangDecEq : ∀ n, DecidableEq (assocLang.Functions n)
  | 2 => inferInstanceAs (DecidableEq Unit)
  | 0 | 1 | _ + 3 => inferInstanceAs (DecidableEq Empty)

private abbrev mulTerm (s t : assocLang.Term β) : assocLang.Term β :=
  Functions.apply₂ (L := assocLang) () s t

private def assocRule : Rule assocLang ℕ :=
  ⟨mulTerm (mulTerm (.var 0) (.var 1)) (.var 2),
   mulTerm (.var 0) (mulTerm (.var 1) (.var 2))⟩

private noncomputable def assocWeight : assocLang.Term β → ℕ
  | .var _ => 1
  | @Term.func _ _ 2 _ ts => 2 * assocWeight (ts 0) + assocWeight (ts 1)
  | @Term.func _ _ 0 f _ => Empty.elim f
  | @Term.func _ _ 1 f _ => Empty.elim f
  | @Term.func _ _ (_ + 3) f _ => Empty.elim f

private theorem assocWeight_pos (t : assocLang.Term β) : 1 ≤ assocWeight t := by
  cases t with
  | var _ => simp [assocWeight]
  | @func n f ts =>
    match n, f with
    | 2, () =>
      have h0 := assocWeight_pos (ts 0)
      have h1 := assocWeight_pos (ts 1)
      simp only [assocWeight]
      omega

private theorem assocWeight_fill_lt (c : Context assocLang β) {u v : assocLang.Term β}
    (h : assocWeight v < assocWeight u) : assocWeight (c.fill v) < assocWeight (c.fill u) := by
  induction c with
  | hole => exact h
  | @func n f i ctx args ih =>
    match n, f with
    | 2, () =>
      have hle (j : Fin 2) : assocWeight (Function.update args i (ctx.fill v) j) ≤
          assocWeight (Function.update args i (ctx.fill u) j) := by
        by_cases hji : j = i
        · subst hji
          simpa only [Function.update_self] using Nat.le_of_lt ih
        · simp only [Function.update_of_ne hji, le_rfl]
      have hlt : assocWeight (Function.update args i (ctx.fill v) i) <
          assocWeight (Function.update args i (ctx.fill u) i) := by
        simpa only [Function.update_self] using ih
      have h0 := hle 0
      have h1 := hle 1
      have hi : i = 0 ∨ i = 1 := by
        obtain ⟨k, hk⟩ := i
        match k, hk with
        | 0, _ => exact Or.inl rfl
        | 1, _ => exact Or.inr rfl
      change 2 * assocWeight (Function.update args i (ctx.fill v) 0) +
          assocWeight (Function.update args i (ctx.fill v) 1) <
        2 * assocWeight (Function.update args i (ctx.fill u) 0) +
          assocWeight (Function.update args i (ctx.fill u) 1)
      rcases hi with rfl | rfl <;> omega

private theorem assoc_terminating : Terminating (Step (β := β) ({assocRule} : Set _)) := by
  refine Subrelation.wf (r := InvImage (· < ·) assocWeight) ?_ (measure assocWeight).wf
  intro t s hstep
  obtain ⟨r, hr, c, σ, rfl, rfl⟩ := step_iff_exists_context.mp hstep
  cases hr
  apply assocWeight_fill_lt
  have hpos := assocWeight_pos (σ 0)
  simp only [assocRule, Term.subst, Functions.apply₂, assocWeight,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

private theorem assoc_step_mul (a b c : assocLang.Term β) :
    Step ({assocRule} : Set _) (mulTerm (mulTerm a b) c) (mulTerm a (mulTerm b c)) := by
  let σ : ℕ → assocLang.Term β
    | 0 => a
    | 1 => b
    | _ => c
  simpa only [assocRule, subst_apply₂, Term.subst, σ] using
    step_root (R := ({assocRule} : Set _)) (Set.mem_singleton _) σ

private theorem assoc_pentagon_join (a b c d : assocLang.Term β) :
    Join (ReflTransGen (Step ({assocRule} : Set _)))
      (mulTerm (mulTerm a b) (mulTerm c d))
      (mulTerm (mulTerm a (mulTerm b c)) d) :=
  ⟨mulTerm a (mulTerm b (mulTerm c d)), .single (assoc_step_mul a b (mulTerm c d)),
    .head (assoc_step_mul a (mulTerm b c) d)
      (.single ((assoc_step_mul b c d).apply₂_right () a))⟩

private theorem assoc_criticalPairs_joinable :
    ∀ t₁ t₂, IsCriticalPair ({assocRule} : Set _) t₁ t₂ →
      Join (ReflTransGen (Step ({assocRule} : Set _))) t₁ t₂ := by
  let _ := assocLangDecEq
  have hset : ({r | r ∈ [assocRule]} : Set _) = {assocRule} := Set.ext fun _ => List.mem_singleton
  rw [← hset]
  refine criticalPairs_joinable_of_criticalPairsOfList (R := [assocRule]) fun p hp => ?_
  simp only [criticalPairsOfList, assocRule, relabel_apply₂, Term.relabel,
    nonVarPositions_apply₂, nonVarPositions_var, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.filterMap_cons, List.filterMap_nil,
    true_and, ↓reduceIte, List.cons_ne_nil, atPos?_apply₂_zero, atPos?_nil,
    replaceAt?_apply₂_zero, replaceAt?_nil, unify, unifyList_apply₂_apply₂_same,
    unifyList_var_apply₂, unifyList_var_var, unifyList_nil, Term.varFinset, Finset.mem_union,
    Finset.mem_singleton, reduceCtorEq, or_self, Term.subst, singleSubst, Function.update_of_ne,
    ne_eq, Sum.inl.injEq, Nat.one_ne_zero, not_false_eq_true, Option.map_some,
    List.mem_singleton] at hp
  subst hp
  rw [hset]
  simpa only [subst_apply₂, Term.subst, substComp_apply, singleSubst, Function.update_self,
    Function.update_of_ne, ne_eq, Sum.inl.injEq, reduceCtorEq, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, Nat.one_ne_zero, not_false_eq_true] using
    assoc_pentagon_join (.var (Sum.inr 0)) (.var (Sum.inr 1)) (.var (Sum.inr 2))
      (.var (Sum.inl 2))

/-- Positive finite TRS demonstration: the single associativity rule `(x · y) · z → x · (y · z)`
has its sole critical pair computed via `criticalPairsOfList` (the Mac Lane pentagon, joining in 1
vs 2 steps); combined with termination via Newman's lemma, right-association is confluent on
`Term β` for every variable type `β`. -/
private example : Confluent (Step (β := β) ({assocRule} : Set _)) :=
  confluent_of_terminating_of_criticalPairs_joinable assoc_terminating assoc_criticalPairs_joinable

/-- External `module`-boundary check of `unify` with non-trivial substitution propagation across
equations: unifying `x · y` with `(u · v) · x` propagates `x ↦ u · v` into `y =? x`, yielding an
MGU mapping both `x` and `y` to `u · v`. -/
private example :
    letI := assocLangDecEq
    ∃ μ, unify (mulTerm (.var 0) (.var 1)) (mulTerm (mulTerm (.var 2) (.var 3)) (.var 0)) =
        some μ ∧
      μ 0 = mulTerm (.var 2) (.var 3) ∧ μ 1 = mulTerm (.var 2) (.var 3) := by
  let _ := assocLangDecEq
  let μ : ℕ → assocLang.Term ℕ :=
    substComp (substComp Term.var (singleSubst 1 (mulTerm (.var 2) (.var 3))))
      (singleSubst 0 (mulTerm (.var 2) (.var 3)))
  refine ⟨μ, ?_, ?_, ?_⟩
  · rw [unify, unifyList_apply₂_apply₂_same, unifyList_var_apply₂]
    simp only [Term.varFinset, Finset.mem_union, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      or_self, ↓reduceIte, List.map_cons, List.map_nil, Term.subst, singleSubst,
      Function.update_of_ne, Function.update_self, ne_eq, Nat.one_ne_zero, not_false_eq_true]
    rw [unifyList_var_apply₂]
    simp [μ, Term.varFinset, singleSubst]
  · simp [μ, substComp_apply, singleSubst]
  · simp [μ, substComp_apply, singleSubst]

private abbrev testLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => Fin 3
    | 1 => Unit
    | _ => Empty
  Relations _ := Empty

private noncomputable def testLangDecEq : ∀ n, DecidableEq (testLang.Functions n)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | 1 => inferInstanceAs (DecidableEq Unit)
  | _ + 2 => inferInstanceAs (DecidableEq Empty)

private abbrev constTerm (i : Fin 3) : testLang.Term β :=
  Constants.term (L := testLang) i

private abbrev unaryTerm (t : testLang.Term β) : testLang.Term β :=
  Functions.apply₁ (L := testLang) () t

/-- External `module`-boundary failure checks for `unify`: occurs check (`x =? f(x)`),
same-arity symbol clash (`a =? b`), and arity mismatch (`a =? f(x)`) all return `none`. -/
private example :
    letI := testLangDecEq
    unify (.var 0) (unaryTerm (.var 0)) = none ∧
    unify (constTerm (β := ℕ) 0) (constTerm 1) = none ∧
    unify (constTerm (β := ℕ) 0) (unaryTerm (.var 0)) = none := by
  let _ := testLangDecEq
  refine ⟨?_, unifyList_constants_term_ne (L := testLang) (by decide : (0 : Fin 3) ≠ 1) [],
    unifyList_constants_term_apply₁ _ _ _ []⟩
  simp [unify, unifyList_var_apply₁]

/-- Negative witness: `{ f(a) → b, f(x) → c }` has a non-joinable critical pair `(b, c)` and is
not locally confluent. -/
private example :
    let R : Set (Rule testLang ℕ) :=
      {⟨unaryTerm (constTerm 0), constTerm 1⟩, ⟨unaryTerm (.var 0), constTerm 2⟩}
    ¬ LocallyConfluent (Step (β := ℕ) R) := by
  intro R hlc
  have h1 : Step R (unaryTerm (constTerm 0) : testLang.Term ℕ) (constTerm 1) := by
    simpa only [subst_apply₁, subst_constants_term] using
      step_root (R := R) (Set.mem_insert _ _) (fun _ => (.var 0 : testLang.Term ℕ))
  have h2 : Step R (unaryTerm (constTerm 0) : testLang.Term ℕ) (constTerm 2) := by
    simpa only [subst_apply₁, subst_constants_term, Term.subst] using
      step_root (R := R) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        (fun _ => (constTerm 0 : testLang.Term ℕ))
  obtain ⟨w, hw1, hw2⟩ := hlc h1 h2
  have hnorm : ∀ i : Fin 3, Normal (Step (β := ℕ) R) (constTerm i) := by
    intro i ⟨u, r, hr, p, σ, hp, _⟩
    cases p with
    | nil =>
      rcases hr with rfl | rfl <;>
        simp [Constants.term, Functions.apply₁] at hp
    | cons j q =>
      simp at hp
  exact (by decide : (1 : Fin 3) ≠ 2) (constants_term_inj.mp <|
    ((hnorm 1).reflTransGen_eq hw1).trans ((hnorm 2).reflTransGen_eq hw2).symm)

/-- Boundary witness confirming that `hvars : ∀ r ∈ R, termVars r.rhs ⊆ termVars r.lhs` is
essential: `{ a → x }` has no critical pairs (since self-root overlap is excluded), yet is not
locally confluent because `b ← a → c` for distinct constants `b ≠ c`. -/
private example :
    let R : Set (Rule testLang ℕ) := {⟨constTerm 0, .var 0⟩}
    (∀ t₁ t₂, ¬ IsCriticalPair R t₁ t₂) ∧ ¬ LocallyConfluent (Step (β := ℕ) R) := by
  intro R
  refine ⟨?_, ?_⟩
  · intro t₁ t₂ ⟨r₁, hr₁, r₂, hr₂, p, _, _, _, hne, hnv, _, _, _, _, _⟩
    cases hr₁
    cases hr₂
    rcases hne with hneq | hpne
    · exact hneq rfl
    · cases p with
      | nil => exact hpne rfl
      | cons i q =>
        obtain ⟨_, _, _, h⟩ := hnv
        simp at h
  · intro hlc
    have h1 : Step R (constTerm (β := ℕ) 0) (constTerm 1) := by
      simpa only [subst_constants_term, Term.subst] using
        step_root (R := R) (Set.mem_singleton _) (fun _ => (constTerm 1 : testLang.Term ℕ))
    have h2 : Step R (constTerm (β := ℕ) 0) (constTerm 2) := by
      simpa only [subst_constants_term, Term.subst] using
        step_root (R := R) (Set.mem_singleton _) (fun _ => (constTerm 2 : testLang.Term ℕ))
    obtain ⟨w, hw1, hw2⟩ := hlc h1 h2
    have hnorm : ∀ i : Fin 3, i ≠ 0 → Normal (Step (β := ℕ) R) (constTerm i) := by
      intro i hi ⟨u, r, hr, p, σ, hp, _⟩
      cases hr
      cases p with
      | nil =>
        simp [hi] at hp
      | cons j q =>
        simp at hp
    exact (by decide : (1 : Fin 3) ≠ 2) (constants_term_inj.mp <|
      ((hnorm 1 (by decide)).reflTransGen_eq hw1).trans
        ((hnorm 2 (by decide)).reflTransGen_eq hw2).symm)

end Examples

end Cslib.TermRewriting
