/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.CDCL
import CslibFrontier.Logics.Propositional.CNF.Vars
import Mathlib.Tactic.Ring.RingNF

/-!
# CDCL polynomially simulates resolution

Pipatsrisawat and Darwiche showed that conflict-driven clause learning with restarts, any asserting
learning scheme and unit propagation run to completion p-simulates general resolution
[PipatsrisawatDarwiche2011, Theorem 1 and Corollary 1]. Here: if `φ` has `n` variables and a
resolution refutation with `s` lines, then for every `P` that allows an asserting clause at every
conflict above decision level zero
(`Cslib.Algorithms.Lean.CDCL.IsLearningScheme`) the system `Cslib.Algorithms.Lean.CDCL.EagerStep P`
has a run of at most `4 n² (n + 1) (n + 2) s + 2 n + 3` steps from `φ` to `fail`
(`Cslib.Algorithms.Lean.CDCL.relatesWithinSteps_fail_of_refutableInSize`). Both decisions and
restarts require unit propagation to have run to completion without conflict (`NoConflict` and
`Propagated`, matching the 1-consistency check before restarting in Algorithm 1 of
[PipatsrisawatDarwiche2011], preprint, pp. 6–7, lines 4–14). The run chooses the
decisions, the restarts and the order of the unit propagations, and learns only clauses that `P`
allows. First-UIP fixes the learned clause. A conflict at level zero ends the run.

Sizes count steps. Clauses are lists, so a learned clause may repeat literals, and the number of
literals of the database is not bounded here. The bound is on the length of the run: the
Cook–Reckhow packaging of the two systems, with encodings and a polynomial-time translation, is
not included, and neither is their polynomial-time construction of the branching sequence
(Theorem 2).

**Absorption.** `F` *absorbs* a clause `C` at a literal `l` of `C` if unit propagation on `F` from
the negations of the other literals refutes `F` or derives `l`
(`Cslib.Algorithms.Lean.CDCL.AbsorbsAt`). This is the unit-propagation form of the absorption of
Atserias, Fichte and Thurley [AtseriasFichteThurley2011, Definition 3], who state it through rounds
of the solver; by their Lemma 7, a consequence of `F` that is not absorbed at `l` is exactly one
that is *1-empowering* via `l`, the notion of Pipatsrisawat and Darwiche.
A clause is *1-provable* if unit propagation from its negation refutes `F`
(`Cslib.Algorithms.Lean.CDCL.OneProvable`). The resolvent of two absorbed clauses is 1-provable
(`Cslib.Algorithms.Lean.CDCL.oneProvable_resolvent`).

**The construction.** Take the lines of the refutation in order. For a 1-provable line that is not
absorbed at `l`: restart, decide the negations of its other literals and then of `l`, propagating
after each decision. This ends in a conflict, and learning the asserting clause makes unit
propagation from the negations of the other literals derive one literal more. So after at most `2n`
conflicts the line is absorbed at `l`. Once all lines are absorbed, the empty line is 1-provable,
that is, unit propagation alone refutes the database.

## Main definitions

* `Cslib.Algorithms.Lean.CDCL.UnitDerives`, `Cslib.Algorithms.Lean.CDCL.UnitRefutes`: unit
  propagation from assumed literals.
* `Cslib.Algorithms.Lean.CDCL.AbsorbsAt`, `Cslib.Algorithms.Lean.CDCL.Absorbs`,
  `Cslib.Algorithms.Lean.CDCL.OneProvable`: absorbed and 1-provable clauses.

## Main results

* `Cslib.Algorithms.Lean.CDCL.relatesWithinSteps_fail_of_refutableInSize`: CDCL polynomially
  simulates resolution.
* `Cslib.Algorithms.Lean.CDCL.relatesWithinSteps_fail_firstUIP`: with first-UIP learning.
* `Cslib.Algorithms.Lean.CDCL.reflTransGen_eagerStep_fail_iff`: with any learning scheme, some run
  reaches `fail` exactly when `φ` is unsatisfiable.

## References

* [K. Pipatsrisawat, A. Darwiche, *On the power of clause-learning SAT solvers as resolution
  engines*][PipatsrisawatDarwiche2011]
* [A. Atserias, J. K. Fichte, M. Thurley, *Clause-learning algorithms with many restarts and
  bounded-width resolution*][AtseriasFichteThurley2011]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL Relation

/-! ### Unit propagation from assumed literals -/

/-- Unit propagation on `F` from the literals `A` derives `l`. -/
inductive UnitDerives (F : CNF ℕ) (A : List (Literal ℕ)) : Literal ℕ → Prop
  /-- An assumed literal. -/
  | assume {l : Literal ℕ} (h : l ∈ A) : UnitDerives F A l
  /-- A literal of a clause whose other literals are false. -/
  | propagate {r : Clause ℕ} {l : Literal ℕ} (hr : r ∈ F) (hl : l ∈ r)
      (h : ∀ x ∈ r, x ≠ l → UnitDerives F A x.negate) : UnitDerives F A l

/-- Unit propagation from `A` refutes `F`: it falsifies a clause, or derives a literal and its
negation. -/
def UnitRefutes (F : CNF ℕ) (A : List (Literal ℕ)) : Prop :=
  (∃ r ∈ F, ∀ x ∈ r, UnitDerives F A x.negate) ∨ ∃ l, UnitDerives F A l ∧ UnitDerives F A l.negate

/-- The negations of the literals of `C` other than `l`. -/
def negationsExcept (C : Clause ℕ) (l : Literal ℕ) : List (Literal ℕ) :=
  (C.filter (· ≠ l)).map Std.Internal.Sat.Literal.negate

/-- `F` **absorbs** `C` at `l`: unit propagation from the negations of the other literals of `C`
refutes `F` or derives `l`. -/
def AbsorbsAt (F : CNF ℕ) (C : Clause ℕ) (l : Literal ℕ) : Prop :=
  UnitRefutes F (negationsExcept C l) ∨ UnitDerives F (negationsExcept C l) l

/-- `F` absorbs `C` if it absorbs it at every literal. -/
def Absorbs (F : CNF ℕ) (C : Clause ℕ) : Prop := ∀ l ∈ C, AbsorbsAt F C l

/-- `C` is **1-provable** from `F`: unit propagation from the negation of `C` refutes `F`. -/
def OneProvable (F : CNF ℕ) (C : Clause ℕ) : Prop :=
  UnitRefutes F (C.map Std.Internal.Sat.Literal.negate)

private theorem mem_negationsExcept {C : Clause ℕ} {l x : Literal ℕ} :
    x ∈ negationsExcept C l ↔ ∃ y ∈ C, y ≠ l ∧ y.negate = x := by
  simp [negationsExcept, and_assoc]

private theorem UnitDerives.mono {F F' : CNF ℕ} {A A' : List (Literal ℕ)} {l : Literal ℕ}
    (h : UnitDerives F A l) (hF : F ⊆ F') (hA : A ⊆ A') : UnitDerives F' A' l := by
  induction h with
  | assume h => exact .assume (hA h)
  | propagate hr hl _ ih => exact .propagate (hF hr) hl ih

private theorem UnitRefutes.mono {F F' : CNF ℕ} {A A' : List (Literal ℕ)} (h : UnitRefutes F A)
    (hF : F ⊆ F') (hA : A ⊆ A') : UnitRefutes F' A' :=
  h.imp (fun ⟨r, hr, h⟩ => ⟨r, hF hr, fun x hx => (h x hx).mono hF hA⟩)
    (fun ⟨l, h, h'⟩ => ⟨l, h.mono hF hA, h'.mono hF hA⟩)

private theorem AbsorbsAt.mono {F F' : CNF ℕ} {C : Clause ℕ} {l : Literal ℕ} (h : AbsorbsAt F C l)
    (hF : F ⊆ F') : AbsorbsAt F' C l :=
  h.imp (·.mono hF (List.Subset.refl _)) (·.mono hF (List.Subset.refl _))

private theorem OneProvable.mono {F F' : CNF ℕ} {C : Clause ℕ} (h : OneProvable F C) (hF : F ⊆ F') :
    OneProvable F' C := UnitRefutes.mono h hF (List.Subset.refl _)

/-- The resolvent of two absorbed clauses is 1-provable. -/
theorem oneProvable_resolvent {F : CNF ℕ} {c₁ c₂ : Clause ℕ} {v : ℕ} (h₁ : Absorbs F c₁)
    (h₂ : Absorbs F c₂) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    OneProvable F (c₁.resolvent c₂ v) := by
  have hsub (c : Clause ℕ) (l : Literal ℕ) (h : ∀ y ∈ c, y ≠ l → y ∈ c₁.resolvent c₂ v) :
      negationsExcept c l ⊆ (c₁.resolvent c₂ v).map Std.Internal.Sat.Literal.negate :=
    fun x hx => by
    obtain ⟨y, hy, hne, rfl⟩ := mem_negationsExcept.1 hx
    exact List.mem_map_of_mem (h y hy hne)
  have hsub₁ := hsub c₁ (v, true) fun _ hy hne => Clause.mem_resolvent.2 (.inl ⟨hy, hne⟩)
  have hsub₂ := hsub c₂ (v, false) fun _ hy hne => Clause.mem_resolvent.2 (.inr ⟨hy, hne⟩)
  rcases h₁ _ hv₁ with h | h
  · exact h.mono (List.Subset.refl _) hsub₁
  rcases h₂ _ hv₂ with h' | h'
  · exact h'.mono (List.Subset.refl _) hsub₂
  exact .inr ⟨(v, true), h.mono (List.Subset.refl _) hsub₁, h'.mono (List.Subset.refl _) hsub₂⟩

/-! ### Unit propagation and trails -/

/-- Every literal of a trail follows by unit propagation from its decisions. -/
private theorem EagerTrail.unitDerives {F : CNF ℕ} {M : Trail} (h : EagerTrail F M)
    {A : List (Literal ℕ)} (hA : ∀ l, (⟨l, true⟩ : Entry) ∈ M → l ∈ A) :
    ∀ l ∈ Trail.lits M, UnitDerives F A l := by
  induction h with
  | nil => simp [Trail.lits]
  | implied _ hr hreason _ ih =>
    have ih := ih fun l hl => hA l (List.mem_cons_of_mem _ hl)
    exact fun _ hl => (List.mem_cons.1 hl).elim
      (· ▸ .propagate hr hreason.1 fun _ hx hne => ih _ (hreason.2 _ hx hne)) (ih _)
  | decision _ _ _ _ _ ih =>
    exact fun _ hl => (List.mem_cons.1 hl).elim (· ▸ .assume (hA _ List.mem_cons_self))
      (ih (fun _ hl => hA _ (List.mem_cons_of_mem _ hl)) _)

/-- A trail without conflict on which no unit propagation applies contains everything that unit
propagation derives from literals on it. -/
private theorem mem_lits_of_unitDerives {F : CNF ℕ} {M : Trail} (hconf : NoConflict F M)
    (hprop : Propagated F M) {A : List (Literal ℕ)} (hA : A ⊆ Trail.lits M) {l : Literal ℕ}
    (h : UnitDerives F A l) : l ∈ Trail.lits M := by
  induction h with
  | assume h => exact hA h
  | @propagate r l hr hl _ ih =>
    refine (Trail.mem_lits_or_negate_mem (hprop r hr l ⟨hl, ih⟩)).resolve_right fun hneg =>
      hconf r hr fun x hx => ?_
    exact if hxl : x = l then hxl ▸ hneg else ih x hx hxl

/-- Unit propagation from literals on such a trail does not refute `F`. -/
private theorem not_unitRefutes_of_propagated {F : CNF ℕ} {M : Trail} (hconf : NoConflict F M)
    (hprop : Propagated F M) (hnodup : (Trail.vars M).Nodup) {A : List (Literal ℕ)}
    (hA : A ⊆ Trail.lits M) : ¬ UnitRefutes F A := by
  rintro (⟨r, hr, h⟩ | ⟨l, h, h'⟩)
  · exact hconf r hr fun x hx => mem_lits_of_unitDerives hconf hprop hA (h x hx)
  · exact Trail.negate_not_mem hnodup (mem_lits_of_unitDerives hconf hprop hA h)
      (mem_lits_of_unitDerives hconf hprop hA h')

/-! ### Runs -/

variable {P : Trail → CNF ℕ → Clause ℕ → Prop}

/-- Unit propagation can be run until a clause is false or no propagation applies. -/
private theorem exists_propagate {F : CNF ℕ} {V : Finset ℕ} (hV : ∀ x ∈ F.vars, x ∈ V) {M : Trail}
    (h : EagerTrail F M) :
    ∃ K : Trail, RelatesInSteps (EagerStep P) (.run M F) (.run (K ++ M) F) K.length ∧
      EagerTrail F (K ++ M) ∧ (∀ e ∈ K, e.decision = false) ∧
      (NoConflict F (K ++ M) → Propagated F (K ++ M)) := by
  induction hm : V.card - M.length using Nat.strong_induction_on generalizing M with
  | _ m ih =>
    by_cases hstop : NoConflict F M → Propagated F M
    · exact ⟨[], .refl _, h, by simp, hstop⟩
    simp only [Propagated, not_imp, not_forall] at hstop
    obtain ⟨hconf, r, hr, l, hreason, hundef⟩ := hstop
    have h' : EagerTrail F (⟨l, false⟩ :: M) := .implied h hr hreason hundef
    have hlen := h'.length_le hV
    obtain ⟨K, hrun, hK, hdec, hdone⟩ :=
      ih _ (by simp only [List.length_cons] at hlen ⊢; omega) h' rfl
    have happ : K ++ ⟨l, false⟩ :: M = (K ++ [⟨l, false⟩]) ++ M := by simp
    rw [happ] at hrun hK hdone
    refine ⟨K ++ [⟨l, false⟩], ?_, hK, fun e he => (List.mem_append.1 he).elim (hdec e)
      (fun h => by simp [List.mem_singleton.1 h]), hdone⟩
    rw [List.length_append]
    exact .head _ _ _ _ (.unitPropagate hconf hr hreason hundef) hrun

/-- Literals that unit propagation from `A` does not refute can be decided one after another,
propagating after each. -/
private theorem exists_assume {F : CNF ℕ} {V : Finset ℕ} (hV : ∀ x ∈ F.vars, x ∈ V)
    {A : List (Literal ℕ)} (hA : ¬ UnitRefutes F A) {M : Trail} (h : EagerTrail F M)
    (hconf : NoConflict F M) (hprop : Propagated F M)
    (hdec : ∀ l, (⟨l, true⟩ : Entry) ∈ M → l ∈ A) (T : List (Literal ℕ)) (hT : T ⊆ A)
    (hTvars : ∀ t ∈ T, t.1 ∈ F.vars) :
    ∃ K : Trail, RelatesInSteps (EagerStep P) (.run M F) (.run (K ++ M) F) K.length ∧
      EagerTrail F (K ++ M) ∧ NoConflict F (K ++ M) ∧ Propagated F (K ++ M) ∧
      (∀ l, (⟨l, true⟩ : Entry) ∈ K ++ M → l ∈ A) ∧ T ⊆ Trail.lits (K ++ M) := by
  induction T with
  | nil => exact ⟨[], .refl _, h, hconf, hprop, hdec, List.nil_subset _⟩
  | cons t T ih =>
    obtain ⟨K, hrun, hK, hKconf, hKprop, hKdec, hKT⟩ :=
      ih (fun _ hx => hT (List.mem_cons_of_mem _ hx))
        (fun _ hx => hTvars _ (List.mem_cons_of_mem _ hx))
    by_cases ht : t ∈ Trail.lits (K ++ M)
    · exact ⟨K, hrun, hK, hKconf, hKprop, hKdec, List.cons_subset.2 ⟨ht, hKT⟩⟩
    have htA : t ∈ A := hT List.mem_cons_self
    have hundef : t.1 ∉ Trail.vars (K ++ M) := fun hvar =>
      hA (.inr ⟨t, .assume htA, hK.unitDerives hKdec _
        ((Trail.mem_lits_or_negate_mem hvar).resolve_left ht)⟩)
    have htF := hTvars t List.mem_cons_self
    have hd : EagerTrail F (⟨t, true⟩ :: (K ++ M)) := .decision hK hKconf hKprop hundef htF
    obtain ⟨K', hrun', hK', hK'dec, hdone⟩ := exists_propagate (P := P) hV hd
    have happ : K' ++ ⟨t, true⟩ :: (K ++ M) = (K' ++ ⟨t, true⟩ :: K) ++ M := by simp
    have hdec' : ∀ l, (⟨l, true⟩ : Entry) ∈ K' ++ ⟨t, true⟩ :: (K ++ M) → l ∈ A := fun l hl => by
      rcases List.mem_append.1 hl with hl | hl
      · exact absurd (hK'dec _ hl) (by simp)
      · exact (List.mem_cons.1 hl).elim (fun h => (Entry.mk.inj h).1 ▸ htA) (hKdec l)
    have hconf' : NoConflict F (K' ++ ⟨t, true⟩ :: (K ++ M)) := fun r hr hfalse =>
      hA (.inl ⟨r, hr, fun x hx => hK'.unitDerives hdec' _ (hfalse x hx)⟩)
    have hsub : t :: T ⊆ Trail.lits (K' ++ ⟨t, true⟩ :: (K ++ M)) := by
      rw [lits_append]
      exact List.cons_subset.2 ⟨List.mem_append_right _ List.mem_cons_self,
        fun _ hx => List.mem_append_right _ (List.mem_cons_of_mem _ (hKT hx))⟩
    have hall := hrun.trans (.head _ _ _ _ (.decide hKconf hKprop hundef htF) hrun')
    rw [happ] at hall hK' hconf' hdone hdec' hsub
    refine ⟨K' ++ ⟨t, true⟩ :: K, ?_, hK', hconf', hdone hconf', hdec', hsub⟩
    exact (by simp only [List.length_append, List.length_cons]; omega :
      K.length + (K'.length + 1) = (K' ++ ⟨t, true⟩ :: K).length) ▸ hall

/-- A conflict-learning step strictly decreases the decision level of the trail. -/
private theorem level_lt_of_learn {M M' : Trail} {F F' : CNF ℕ}
    (hconf : ¬ NoConflict F M) (hstep : EagerStep P (.run M F) (.run M' F')) :
    Trail.level M' < Trail.level M := by
  generalize hS₁ : (State.run M F : State) = S₁ at hstep
  generalize hS₂ : (State.run M' F' : State) = S₂ at hstep
  cases hstep with
  | unitPropagate hnc | decide hnc | restart hnc =>
    cases hS₁; exact absurd hnc hconf
  | fail => cases hS₂
  | @learn N M₀ _ d _ _ _ _ _ _ _ _ _ =>
    cases hS₁; cases hS₂
    have h1 := Trail.level_le_level_append N (⟨d, true⟩ :: M₀)
    simp only [Trail.level_cons, ↓reduceIte, Bool.false_eq_true, add_zero] at h1 ⊢
    omega

/-- One conflict: for a 1-provable clause not absorbed at `l`, either the run fails, or it learns a
clause after which unit propagation from the other negations derives a new literal. -/
private theorem exists_round (hP : IsLearningScheme P) {F : CNF ℕ} {V : Finset ℕ}
    (hV : ∀ x ∈ F.vars, x ∈ V) {C : Clause ℕ} {l : Literal ℕ} (hC : OneProvable F C)
    (hCvars : ∀ x ∈ C, x.1 ∈ F.vars) (hl : l ∈ C) (habs : ¬ AbsorbsAt F C l) {M : Trail}
    (hM : NoConflict F M) (hprop : Propagated F M) :
    RelatesWithinSteps (EagerStep P) (.run M F) .fail (V.card + 2) ∨
      ∃ (M' : Trail) (C' : Clause ℕ) (u : Literal ℕ),
        RelatesWithinSteps (EagerStep P) (.run M F) (.run M' (C' :: F)) (V.card + 2) ∧
        EagerTrail (C' :: F) M' ∧ Trail.level M' < V.card ∧ (∀ x ∈ C', x.1 ∈ F.vars) ∧ u ∈ C' ∧
        ¬ UnitDerives F (negationsExcept C l) u ∧
        UnitDerives (C' :: F) (negationsExcept C l) u := by
  obtain ⟨Ka, hruna, hKa, hKadec, hdonea⟩ := exists_propagate (P := P) hV (F := F) .nil
  rw [List.append_nil] at hruna hKa hdonea
  have hstart := RelatesInSteps.head _ _ _ _ (.restart (P := P) hM hprop) hruna
  by_cases hconfa : NoConflict F Ka
  swap
  · obtain ⟨c, hc, hfalse⟩ : ∃ c ∈ F, Trail.Falsifies Ka c := by simpa [NoConflict] using hconfa
    have hlen := hKa.length_le hV
    exact .inl ⟨_, by omega, hstart.tail _ _ _ _ (.fail hc hfalse hKadec)⟩
  have hAvars : ∀ t ∈ negationsExcept C l, t.1 ∈ F.vars := fun _ ht =>
    (mem_negationsExcept.1 ht).elim fun y ⟨hy, _, heq⟩ => heq ▸ hCvars y hy
  obtain ⟨Kb, hrunb, hB, hBconf, hBprop, hBdec, hBA⟩ := exists_assume (P := P) hV
    (fun h => habs (.inl h)) hKa hconfa (hdonea hconfa)
    (fun _ hl => absurd (hKadec _ hl) (by simp)) _ (List.Subset.refl _) hAvars
  generalize hBdef : Kb ++ Ka = B at hrunb hB hBconf hBprop hBdec hBA
  have hCsub : ∀ T : Trail, Trail.lits B ⊆ Trail.lits T → l.negate ∈ Trail.lits T →
      C.map Std.Internal.Sat.Literal.negate ⊆ Trail.lits T := fun T hsub hneg _ hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact if hyl : y = l then hyl ▸ hneg else hsub (hBA (mem_negationsExcept.2 ⟨y, hy, hyl, rfl⟩))
  have hundef : l.1 ∉ Trail.vars B := fun hvar =>
    (Trail.mem_lits_or_negate_mem hvar).elim (fun h => habs (.inr (hB.unitDerives hBdec _ h)))
      (fun h => not_unitRefutes_of_propagated hBconf hBprop hB.nodup
        (hCsub B (List.Subset.refl _) h) hC)
  have hd : EagerTrail F (⟨l.negate, true⟩ :: B) := .decision hB hBconf hBprop hundef (hCvars l hl)
  obtain ⟨Kc, hrunc, hT, hKcdec, hdonec⟩ := exists_propagate (P := P) hV hd
  have hBT : Trail.lits B ⊆ Trail.lits (Kc ++ ⟨l.negate, true⟩ :: B) := fun _ hx =>
    lits_append Kc _ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  have hconfc : ¬ NoConflict F (Kc ++ ⟨l.negate, true⟩ :: B) := fun hconf =>
    not_unitRefutes_of_propagated hconf (hdonec hconf) hT.nodup
      (hCsub _ hBT (lits_append Kc _ ▸ List.mem_append_right _ List.mem_cons_self)) hC
  obtain ⟨C', hPC, hC'⟩ := hP F _ hT ⟨⟨l.negate, true⟩, by simp, rfl⟩ hconfc
  obtain ⟨u, hu, _, hrest, M₀, hlearn, _⟩ := exists_eagerStep_learn hT hconfc hPC hC'
  rw [Trail.beforeDecision_append hKcdec] at hrest
  have hall := (hstart.trans hrunb).trans
    ((RelatesInSteps.head _ _ _ _ (.decide hBconf hBprop hundef (hCvars l hl)) hrunc).tail
      _ _ _ _ hlearn)
  have hTlen := hT.length_le hV
  simp only [← hBdef, List.length_append, List.length_cons] at hTlen
  refine .inr ⟨_, C', u, ⟨_, by omega, hall⟩, hlearn.eagerTrail hT,
    (level_lt_of_learn hconfc hlearn).trans_le ((Trail.level_le_length _).trans (hT.length_le hV)),
    fun x hx => hT.mem_vars (Trail.mem_vars_of_mem_lits (l := x.negate) (hC'.falsifies x hx)),
    hu, fun hder => Trail.negate_not_mem hT.nodup
      (hBT (mem_lits_of_unitDerives hBconf hBprop hBA hder)) (hC'.falsifies u hu),
    .propagate List.mem_cons_self hu fun x hx hne =>
      (hB.unitDerives hBdec _ (hrest x hx hne)).mono (List.subset_cons_self _ _)
        (List.Subset.refl _)⟩

/-! ### The simulation -/

/-- A running state between conflicts: no clause is false, no unit propagation applies, the clauses
of `φ` are kept, and no new variable appears. -/
private structure Between (φ : CNF ℕ) (M : Trail) (F : CNF ℕ) : Prop where
  noConflict : NoConflict F M
  propagated : Propagated F M
  subset : φ ⊆ F
  vars : ∀ x ∈ F.vars, x ∈ φ.vars

/-- A run of at most `k` steps that fails, or reaches a state between conflicts with a larger
database satisfying `Q`. -/
private def Reaches (P : Trail → CNF ℕ → Clause ℕ → Prop) (φ : CNF ℕ) (M : Trail) (F : CNF ℕ)
    (k : ℕ) (Q : CNF ℕ → Prop) : Prop :=
  RelatesWithinSteps (EagerStep P) (.run M F) .fail k ∨
    ∃ M' F', RelatesWithinSteps (EagerStep P) (.run M F) (.run M' F') k ∧ Between φ M' F' ∧
      F ⊆ F' ∧ Q F'

private theorem Reaches.mono {φ : CNF ℕ} {M : Trail} {F : CNF ℕ} {k k' : ℕ} {Q : CNF ℕ → Prop}
    (h : Reaches P φ M F k Q) (hk : k ≤ k') : Reaches P φ M F k' Q :=
  h.imp (fun h => RelatesWithinSteps.mono hk h)
    fun ⟨M', F', h, hrest⟩ => ⟨M', F', RelatesWithinSteps.mono hk h, hrest⟩

private theorem Reaches.bind {φ : CNF ℕ} {M : Trail} {F : CNF ℕ} {k k' : ℕ}
    {Q R : CNF ℕ → Prop} (h : Reaches P φ M F k Q)
    (hnext : ∀ M' F', Between φ M' F' → F ⊆ F' → Q F' → Reaches P φ M' F' k' R) :
    Reaches P φ M F (k + k') R := by
  rcases h with h | ⟨M', F', h, hb, hsub, hQ⟩
  · exact .inl (RelatesWithinSteps.mono (Nat.le_add_right _ _) h)
  exact (hnext M' F' hb hsub hQ).imp (h.trans ·)
    fun ⟨M'', F'', h', hb', hsub', hR⟩ => ⟨M'', F'', h.trans h', hb', hsub.trans hsub', hR⟩

private theorem Reaches.weaken {φ : CNF ℕ} {M : Trail} {F : CNF ℕ} {k : ℕ} {Q R : CNF ℕ → Prop}
    (h : Reaches P φ M F k Q) (hQR : ∀ F', F ⊆ F' → Q F' → R F') : Reaches P φ M F k R :=
  h.imp id fun ⟨M', F', h, hb, hsub, hQ⟩ => ⟨M', F', h, hb, hsub, hQR F' hsub hQ⟩

/-- Runs unit propagation and resolves cascading conflicts until either the run fails or reaches a
state between conflicts. -/
private theorem exists_settle (hP : IsLearningScheme P) {φ : CNF ℕ} {M : Trail} {F : CNF ℕ}
    (h : EagerTrail F M) (hφ : φ ⊆ F) (hvars : ∀ x ∈ F.vars, x ∈ φ.vars) :
    Reaches P φ M F ((Trail.level M + 1) * (φ.vars.toFinset.card + 1)) fun _ => True := by
  let V := φ.vars.toFinset
  induction hk : Trail.level M using Nat.strong_induction_on generalizing M F with
  | _ k ih =>
    have hV : ∀ x ∈ F.vars, x ∈ V := fun _ hx => List.mem_toFinset.2 (hvars _ hx)
    obtain ⟨K, hrunK, hKM, hKdec, hdone⟩ := exists_propagate (P := P) hV h
    have hKlen : K.length ≤ V.card := by
      have := hKM.length_le hV
      simp only [List.length_append] at this
      omega
    by_cases hconf : NoConflict F (K ++ M)
    · exact .inr ⟨K ++ M, F,
        ⟨K.length, hKlen.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))),
          hrunK⟩,
        ⟨hconf, hdone hconf, hφ, hvars⟩, List.Subset.refl _, trivial⟩
    by_cases hdec : ∃ e ∈ K ++ M, e.decision = true
    swap
    · obtain ⟨c, hc, hfalse⟩ : ∃ c ∈ F, Trail.Falsifies (K ++ M) c :=
        by_contra fun h => hconf fun c hc hfalse => h ⟨c, hc, hfalse⟩
      exact .inl ⟨K.length + 1,
        (Nat.add_le_add_right hKlen 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
        hrunK.tail _ _ _ _ (.fail hc hfalse fun e he =>
          Bool.eq_false_iff.2 fun hd => hdec ⟨e, he, hd⟩)⟩
    obtain ⟨C, hPC, hC⟩ := hP F (K ++ M) hKM hdec hconf
    obtain ⟨u, _, _, _, M₀, hlearn, _⟩ := exists_eagerStep_learn hKM hconf hPC hC
    have hlevK : Trail.level (K ++ M) = k := by
      have hnil : K.filter Entry.decision = [] :=
        List.filter_eq_nil_iff.2 fun e he => by simp [hKdec e he]
      simp only [Trail.level, List.filter_append, hnil, List.nil_append]
      exact hk
    have hlt : Trail.level (⟨u, false⟩ :: M₀) < k := hlevK ▸ level_lt_of_learn hconf hlearn
    have hvars₁ : ∀ x ∈ CNF.vars (C :: F), x ∈ φ.vars := fun x hx =>
      (CNF.mem_vars_cons.1 hx).elim
        (fun ⟨b, hxc⟩ => hvars x (hKM.mem_vars
          (Trail.mem_vars_of_mem_lits (l := Std.Internal.Sat.Literal.negate (x, b))
            (hC.falsifies _ hxc))))
        (hvars x)
    have hstep : RelatesWithinSteps (EagerStep P) (.run M F)
        (.run (⟨u, false⟩ :: M₀) (C :: F)) (V.card + 1) :=
      ⟨K.length + 1, by omega, hrunK.tail _ _ _ _ hlearn⟩
    have hbound : V.card + 1 + (Trail.level (⟨u, false⟩ :: M₀) + 1) * (V.card + 1) ≤
        (k + 1) * (V.card + 1) := by
      rw [Nat.add_comm (V.card + 1), ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (ih _ hlt (hlearn.eagerTrail hKM) (hφ.trans (List.subset_cons_self C F)) hvars₁ rfl).imp
      (fun hfail => RelatesWithinSteps.mono hbound (hstep.trans hfail))
      fun ⟨M', F', hrun', hb', hsub', _⟩ =>
        ⟨M', F', RelatesWithinSteps.mono hbound (hstep.trans hrun'), hb',
          (List.subset_cons_self C F).trans hsub', trivial⟩

/-- Repeating conflicts until the clause is absorbed at `l`. -/
private theorem reaches_absorbsAt (hP : IsLearningScheme P) {φ : CNF ℕ} {C : Clause ℕ}
    (hCvars : ∀ x ∈ C, x.1 ∈ φ.vars) {l : Literal ℕ} (hl : l ∈ C) {M : Trail} {F : CNF ℕ}
    (hb : Between φ M F) (hC : OneProvable F C) :
    Reaches P φ M F
      (2 * φ.vars.toFinset.card * ((φ.vars.toFinset.card + 1) * (φ.vars.toFinset.card + 2)))
      (AbsorbsAt · C l) := by
  classical
  let n := φ.vars.toFinset.card
  let r := (n + 1) * (n + 2)
  let box : Finset (Literal ℕ) := φ.vars.toFinset ×ˢ Finset.univ
  let derived (F : CNF ℕ) : Finset (Literal ℕ) := box.filter (UnitDerives F (negationsExcept C l))
  have hbox : box.card = 2 * n := by simp [box, n, Nat.mul_comm]
  have hle (F) : (derived F).card ≤ 2 * n := hbox ▸ Finset.card_filter_le _ _
  suffices ∀ m M F, Between φ M F → OneProvable F C → 2 * n - (derived F).card = m →
      Reaches P φ M F (m * r) (AbsorbsAt · C l) from
    (this _ M F hb hC rfl).mono (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M F hb hC hm
    by_cases habs : AbsorbsAt F C l
    · exact .inr ⟨M, F, RelatesWithinSteps.mono (Nat.zero_le _) (.refl _), hb,
        List.Subset.refl _, habs⟩
    have hlt : (derived F).card < 2 * n := hbox ▸ Finset.card_lt_card
      ⟨Finset.filter_subset _ _, fun h => habs (.inr (Finset.mem_filter.1 (h (Finset.mem_product.2
        ⟨List.mem_toFinset.2 (hCvars l hl), Finset.mem_univ _⟩))).2)⟩
    have hFvars : ∀ x ∈ φ.vars, x ∈ F.vars := fun _ hx =>
      let ⟨c, hc, b, hb'⟩ := CNF.mem_vars.1 hx
      CNF.mem_vars.2 ⟨c, hb.subset hc, b, hb'⟩
    rcases exists_round hP (V := φ.vars.toFinset) (fun _ hx => List.mem_toFinset.2 (hb.vars _ hx))
        hC (fun _ hx => hFvars _ (hCvars _ hx)) hl habs hb.noConflict hb.propagated with
      h | ⟨M₁, C', u, hrun, hM₁, hlev₁, hC'vars, hu, hnot, hder⟩
    · exact .inl (RelatesWithinSteps.mono ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_left _ (by omega))) h)
    have hsub₁ : F ⊆ C' :: F := List.subset_cons_self _ _
    have hvars₁ : ∀ x ∈ CNF.vars (C' :: F), x ∈ φ.vars := fun x hx =>
      (CNF.mem_vars_cons.1 hx).elim (fun ⟨_, hxc⟩ => hb.vars x (hC'vars _ hxc)) (hb.vars x)
    have hround : n + 2 + (Trail.level M₁ + 1) * (n + 1) ≤ r :=
      (Nat.add_le_add_left (Nat.mul_le_mul hlev₁ (Nat.le_succ _)) _).trans_eq
        (by rw [Nat.add_comm, ← Nat.succ_mul])
    rcases exists_settle hP hM₁ (hb.subset.trans hsub₁) hvars₁ with
      hfail | ⟨M', F', hsettle, hb', hsub', _⟩
    · exact .inl (RelatesWithinSteps.mono (hround.trans (Nat.le_mul_of_pos_left _ (by omega)))
        (hrun.trans hfail))
    have hsub : F ⊆ F' := hsub₁.trans hsub'
    have hgrow : (derived F).card < (derived F').card := Finset.card_lt_card
      ⟨Finset.monotone_filter_right box fun _ _ hd => hd.mono hsub (List.Subset.refl _),
      fun h => hnot (Finset.mem_filter.1 (h (Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨List.mem_toFinset.2 (hb.vars _ (hC'vars u hu)), Finset.mem_univ _⟩,
          hder.mono hsub' (List.Subset.refl _)⟩))).2⟩
    have hmono := hle F'
    have hcost : r + (2 * n - (derived F').card) * r ≤ m * r := by
      rw [Nat.add_comm r, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have hstep := RelatesWithinSteps.mono hround (hrun.trans hsettle)
    exact (ih (2 * n - (derived F').card) (by omega) M' F' hb' (hC.mono hsub) rfl).imp
      (fun h => RelatesWithinSteps.mono hcost (hstep.trans h))
      fun ⟨M'', F'', hr, hb'', hs, habs'⟩ =>
        ⟨M'', F'', RelatesWithinSteps.mono hcost (hstep.trans hr), hb'', hsub.trans hs, habs'⟩

/-- Repeating conflicts until the whole clause is absorbed. -/
private theorem reaches_absorbs (hP : IsLearningScheme P) {φ : CNF ℕ} {C : Clause ℕ}
    (hCvars : ∀ x ∈ C, x.1 ∈ φ.vars) (hwidth : C.width ≤ 2 * φ.vars.toFinset.card) {M : Trail}
    {F : CNF ℕ} (hb : Between φ M F) (hC : OneProvable F C) :
    Reaches P φ M F
      (4 * φ.vars.toFinset.card ^ 2 * (φ.vars.toFinset.card + 1) * (φ.vars.toFinset.card + 2))
      (Absorbs · C) := by
  classical
  have hlen : C.dedup.length ≤ 2 * φ.vars.toFinset.card := List.card_toFinset C ▸ hwidth
  generalize hn : φ.vars.toFinset.card = n at hlen ⊢
  let k := 2 * n * ((n + 1) * (n + 2))
  suffices ∀ ls : List (Literal ℕ), (∀ x ∈ ls, x ∈ C) → ∀ M F, Between φ M F → OneProvable F C →
      Reaches P φ M F (ls.length * k) fun F' => ∀ x ∈ ls, AbsorbsAt F' C x by
    refine ((this C.dedup (fun _ hx => List.mem_dedup.1 hx) M F hb hC).mono ?_).weaken
      fun _ _ h x hx => h x (List.mem_dedup.2 hx)
    calc C.dedup.length * k ≤ 2 * n * k := Nat.mul_le_mul_right _ hlen
      _ = 4 * n ^ 2 * (n + 1) * (n + 2) := by dsimp only [k]; ring
  intro ls
  induction ls with
  | nil =>
    exact fun _ M F hb _ => .inr ⟨M, F, RelatesWithinSteps.mono (Nat.zero_le _) (.refl _), hb,
      List.Subset.refl _, by simp⟩
  | cons x ls ih =>
    intro hls M F hb hC
    refine ((ih (fun _ hy => hls _ (List.mem_cons_of_mem _ hy)) M F hb hC).bind
      (R := fun F' => ∀ y ∈ x :: ls, AbsorbsAt F' C y)
      fun M' F' hb' hsub habs => ?_).mono (Nat.succ_mul ls.length _).ge
    have hx := hn ▸ reaches_absorbsAt hP hCvars (hls x List.mem_cons_self) hb' (hC.mono hsub)
    exact hx.weaken fun _ hsub' hx y hy =>
      (List.mem_cons.1 hy).elim (· ▸ hx) fun hy => (habs y hy).mono hsub'

/-- All lines of a resolution proof can be made absorbed and 1-provable, one after another. -/
private theorem reaches_lines (hP : IsLearningScheme P) {φ : CNF ℕ} {ls : List (Clause ℕ)}
    (hls : φ.IsProof ls) {M : Trail} {F : CNF ℕ} (hb : Between φ M F) :
    Reaches P φ M F
      (ls.length *
        (4 * φ.vars.toFinset.card ^ 2 * (φ.vars.toFinset.card + 1) * (φ.vars.toFinset.card + 2)))
      fun F' => ∀ c ∈ ls, Absorbs F' c ∧ OneProvable F' c := by
  induction hls with
  | nil =>
    exact .inr ⟨M, F, RelatesWithinSteps.mono (Nat.zero_le _) (.refl _), hb, List.Subset.refl _,
      by simp⟩
  | mem _ hc ih =>
    exact (ih.weaken fun _ hsub h c' hc' =>
      (List.mem_cons.1 hc').elim
        (· ▸ ⟨fun _ hl => .inr (.propagate (hsub (hb.subset hc)) hl fun x hx hne =>
            .assume (mem_negationsExcept.2 ⟨x, hx, hne, rfl⟩)),
          .inl ⟨_, hsub (hb.subset hc), fun _ hx => .assume (List.mem_map_of_mem hx)⟩⟩)
        (h c')).mono (Nat.mul_le_mul_right _ (by simp))
  | @resolvent ls c₁ c₂ v hls h₁ h₂ hv₁ hv₂ ih =>
    refine (ih.bind
      (R := fun F' => ∀ c ∈ c₁.resolvent c₂ v :: ls, Absorbs F' c ∧ OneProvable F' c)
      fun M' F' hb' _ h => ?_).mono (Nat.succ_mul ls.length _).ge
    have hprov := oneProvable_resolvent (h c₁ h₁).1 (h c₂ h₂).1 hv₁ hv₂
    have hres := hls.resolvent v h₁ h₂ hv₁ hv₂
    exact (reaches_absorbs hP (fun _ hx => hres.fst_mem_vars List.mem_cons_self hx)
      (hres.width_le List.mem_cons_self) hb' hprov).weaken fun _ hsub habs c hc =>
      (List.mem_cons.1 hc).elim (· ▸ ⟨habs, hprov.mono hsub⟩)
        fun hc => ⟨fun _ hl => ((h c hc).1 _ hl).mono hsub, (h c hc).2.mono hsub⟩

/-- **CDCL polynomially simulates resolution** [PipatsrisawatDarwiche2011, Theorem 1]: if
`φ` has `n` variables and a resolution refutation with at most `s` lines, then for every `P` that
allows an asserting clause at every conflict above decision level zero, some run of eager CDCL
learning only clauses allowed by `P` (with unit propagation run to completion before every decision
and every restart) reaches `fail` within `4 n² (n + 1) (n + 2) s + 2 n + 3` steps.
The bound counts steps. Clauses are lists that may repeat literals, and their total length is
not bounded here. -/
theorem relatesWithinSteps_fail_of_refutableInSize (hP : IsLearningScheme P) {φ : CNF ℕ} {s : ℕ}
    (h : φ.RefutableInSize s) :
    RelatesWithinSteps (EagerStep P) (.run [] φ) .fail
      (4 * φ.vars.toFinset.card ^ 2 * (φ.vars.toFinset.card + 1) * (φ.vars.toFinset.card + 2) * s +
        (2 * φ.vars.toFinset.card + 3)) := by
  obtain ⟨ls, hls, hnil, hlen⟩ := h
  have h0 : (Trail.level [] + 1) * (φ.vars.toFinset.card + 1) = φ.vars.toFinset.card + 1 := by
    simp [Trail.level]
  rcases h0 ▸ exists_settle (P := P) hP (φ := φ) .nil (List.Subset.refl _) (fun _ h => h) with
    h | ⟨M₀, F₀, hinit, hb, _, _⟩
  · exact RelatesWithinSteps.mono (by omega) h
  have hbound : ls.length *
      (4 * φ.vars.toFinset.card ^ 2 * (φ.vars.toFinset.card + 1) * (φ.vars.toFinset.card + 2)) ≤
      4 * φ.vars.toFinset.card ^ 2 * (φ.vars.toFinset.card + 1) * (φ.vars.toFinset.card + 2) * s :=
    Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ hlen
  rcases reaches_lines hP hls hb with h | ⟨M', F', hrun, hb', _, hlines⟩
  · exact RelatesWithinSteps.mono (by omega) (hinit.trans h)
  have hV : ∀ x ∈ F'.vars, x ∈ φ.vars.toFinset := fun _ hx => List.mem_toFinset.2 (hb'.vars _ hx)
  obtain ⟨K, hrunK, hK, hKdec, hdone⟩ := exists_propagate (P := P) hV (F := F') .nil
  rw [List.append_nil] at hrunK hK hdone
  have hconf : ¬ NoConflict F' K := fun hconf => not_unitRefutes_of_propagated hconf (hdone hconf)
    hK.nodup (List.nil_subset _) (hlines [] hnil).2
  obtain ⟨c, hc, hfalse⟩ : ∃ c ∈ F', Trail.Falsifies K c := by simpa [NoConflict] using hconf
  have hKlen := hK.length_le hV
  exact RelatesWithinSteps.mono (by omega) ((hinit.trans hrun).trans
    ⟨_, (by omega : K.length + 2 ≤ φ.vars.toFinset.card + 2),
      (RelatesInSteps.head _ _ _ _ (.restart hb'.noConflict hb'.propagated) hrunK).tail
        _ _ _ _ (.fail hc hfalse hKdec)⟩)

/-- CDCL with **first-UIP** learning polynomially simulates resolution
[PipatsrisawatDarwiche2011, Corollary 1], with unit propagation run to completion before every
decision and every restart. -/
theorem relatesWithinSteps_fail_firstUIP {φ : CNF ℕ} {s : ℕ} (h : φ.RefutableInSize s) :
    RelatesWithinSteps (EagerStep fun M F C => C = firstUIP M F) (.run [] φ) .fail
      (4 * φ.vars.toFinset.card ^ 2 * (φ.vars.toFinset.card + 1) * (φ.vars.toFinset.card + 2) * s +
        (2 * φ.vars.toFinset.card + 3)) :=
  relatesWithinSteps_fail_of_refutableInSize isLearningScheme_firstUIP h

/-- With any learning scheme, some run of eager CDCL reaches `fail` exactly on the unsatisfiable
formulas. -/
theorem reflTransGen_eagerStep_fail_iff (hP : IsLearningScheme P) {φ : CNF ℕ} :
    ReflTransGen (EagerStep P) (.run [] φ) .fail ↔ ¬ φ.Satisfiable := by
  refine ⟨not_satisfiable_of_reflTransGen_eagerStep, fun h => ?_⟩
  obtain ⟨s, hs⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 h
  obtain ⟨_, _, hrun⟩ := relatesWithinSteps_fail_of_refutableInSize hP hs
  exact hrun.reflTransGen

end Cslib.Algorithms.Lean.CDCL
