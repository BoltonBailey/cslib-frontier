/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.ResS
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Logics.Propositional.DNF.ModelCount
import CslibFrontier.Logics.Propositional.Frege.MatchingTree
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `k`-DNF Resolution (`Res(k)`), decision-tree bottleneck, and tree-like weak PHP lower bound

**`k`-DNF Resolution** (`Res(k)`, [Krajicek2001], [EstebanGalesiMessner2004],
[SegerlindBussImpagliazzo2004]) extends propositional resolution (`Res(1)`) by allowing lines to be
disjunctions of terms with at most `k` distinct literals (`DNF.termWidth F ≤ k`, matching
`Clause.width` on clauses rather than `Term.varWidth` in `DNF/ModelCount`, which counts distinct
variables). It has five inference rules: CNF axioms (`axiom_`), excluded-middle tautology axioms
`v ∨ ¬v` (`taut`), subterm/DNF weakening (`weaken`, subsuming DNF weakening, `∧`-elimination, and
reordering/deduplication), conjunction introduction (`andIntro`), and cut on a term against the
disjunction of its negated literals (`cut`).

Compared with `Cslib.Logic.PL.ResSIsProof` in `CslibFrontier/Logics/Propositional/ResS.lean` (which
follows [DantchevGalesiMartin2019] by bounding raw list length `t.length ≤ s` without `taut`),
`ResK.IsProof` uses the distinct-literal width bound `t.toFinset.card ≤ k` and includes `taut` and
unified subterm weakening. `Cslib.Logic.PL.ResSIsProof.toResK` and
`Cslib.Logic.PL.ResSRefutableInSize.toResK` embed every `ResSIsProof` into `ResK.IsProof` at the
same width bound with at most a factor-of-2 line blowup, so lower bounds for `ResK` transfer
directly to `ResS`.

This module formalizes:

1. **DAG-like `Res(k)` (`ResK.IsProof`, `ResK.RefutableInSize`):**
   soundness (`ResK.IsProof.sound`), term-width preservation (`ResK.IsProof.termWidth_le`),
   monotonicity in `k` and in the axiom CNF (`ResK.IsProof.mono_k`, `ResK.IsProof.mono_cnf`),
   tree-to-DAG embedding (`ResK.TreeDerivation.exists_isProof`), embedding from `ResS`
   (`ResSIsProof.toResK`, `ResSRefutableInSize.toResK`), and two-way linear simulation between
   `Res(1)` and canonical resolution (`CNF.IsProof.toResK`, `CNF.RefutableInSize.toResK`,
   `ResK.IsProof.toCNFRefutation`, `ResK.RefutableInSize.toCNF`).
2. **Decision-tree-to-narrow-resolution bottleneck
   (`ResK.exists_refutableInWidth_restrictBy_of_decisionTree`):**
   in the style of [SegerlindBussImpagliazzo2004, Section 5, Theorem 5.1], if every line `F` of a
   `Res(k)` refutation of `φ` admits an ordinary Boolean decision tree of depth at most `h`
   computing `x ↦ F.eval (ρ.fill x)`, and every clause of `φ.restrictBy ρ` has width at most `w`,
   then `φ.restrictBy ρ` has a canonical resolution refutation of width at most `max w (3 * h)`
   (independent of `k`; [SegerlindBussImpagliazzo2004, Theorem 5.1] bounds resolution width by
   `k * h` from strong-representation decision-tree height `h`).
3. **Tree-like `Res(k)` exponential lower bound on arbitrary weak `PHP^m_n`
   (`ResK.TreeDerivation`, `ResK.TreeDerivation.pigeonhole_leafCount_ge`,
   `ResK.TreeDerivation.pow_le_pow_mul_leafCount_pigeonhole`):**
   via an asymmetric Prover–Delayer potential `((k + 1) / k) ^ (n - k - ρ.size)` over partial
   matchings (`Cslib.Logic.PL.PHP.PartialMatching`) and Bernoulli's inequality, every tree-like
   `Res(k)` refutation of `CNF.pigeonhole m n` (with `1 ≤ k` in the real form, and without side
   hypotheses in the natural-number form) has at least `((k + 1) / k) ^ (n - k)` leaves,
   independent of `m` (cf. [EstebanGalesiMessner2004]).

## Main definitions

* `Cslib.Logic.PL.DNF.termWidth`: maximum number of distinct literals of any term in a DNF formula.
* `Cslib.Logic.PL.ResK.IsProof`, `Cslib.Logic.PL.ResK.RefutableInSize`: DAG-like `Res(k)` proofs
  and refutation size.
* `Cslib.Logic.PL.ResK.TreeDerivation`, `Cslib.Logic.PL.ResK.TreeDerivation.leafCount`: tree-like
  `Res(k)` derivations and leaf count.

## Main results

* `Cslib.Logic.PL.ResK.IsProof.termWidth_le`, `Cslib.Logic.PL.ResK.IsProof.sound`: width
  preservation and soundness of `Res(k)`.
* `Cslib.Logic.PL.ResSIsProof.toResK`, `Cslib.Logic.PL.ResSRefutableInSize.toResK`: linear
  embedding of syntactic `Res(s)` (`ResS`) into `ResK`.
* `Cslib.Logic.PL.CNF.IsProof.toResK`, `Cslib.Logic.PL.ResK.IsProof.toCNFRefutation`,
  `Cslib.Logic.PL.ResK.RefutableInSize.toCNF`, `Cslib.Logic.PL.ResK.TreeDerivation.exists_isProof`:
  two-way linear simulation between canonical resolution and `Res(1)`, and tree-to-DAG embedding.
* `Cslib.Logic.PL.ResK.exists_refutableInWidth_restrictBy_of_decisionTree`: decision-tree-to-narrow
  resolution bottleneck (`max w (3 * h)`), after
  [SegerlindBussImpagliazzo2004, Section 5, Theorem 5.1].
* `Cslib.Logic.PL.ResK.TreeDerivation.pigeonhole_leafCount_ge`,
  `Cslib.Logic.PL.ResK.TreeDerivation.pow_le_pow_mul_leafCount_pigeonhole`: exponential
  `((k + 1) / k) ^ (n - k)` tree-like `Res(k)` lower bound on weak `PHP^m_n` for all `m, n`.

## References

* [J. Krajíček, *On the Weak Pigeonhole Principle*][Krajicek2001]
* [J. L. Esteban, N. Galesi, and J. Messner, *On the Complexity of Resolution with Bounded
  Conjunctions*][EstebanGalesiMessner2004]
* [N. Segerlind, S. Buss, and R. Impagliazzo, *A Switching Lemma for Small Restrictions and Lower
  Bounds for `k`-DNF Resolution*, Section 5, Theorem 5.1][SegerlindBussImpagliazzo2004]
* [S. Dantchev, N. Galesi, and B. Martin, *Resolution and the Binary Encoding of Combinatorial
  Principles*][DantchevGalesiMartin2019]
-/

public section

namespace Cslib.Logic.PL

open Cslib.BitString Finset

variable {V : Type*} [DecidableEq V]

/-! ### Part 1: Term width of DNF formulas -/

/-- The maximum number of distinct literals (`t.toFinset.card`) of any term occurring in a DNF
formula (`0` for the empty DNF). -/
@[expose] def DNF.termWidth : DNF V → ℕ
  | [] => 0
  | t :: F => max t.toFinset.card (DNF.termWidth F)

@[simp] theorem DNF.termWidth_nil : DNF.termWidth ([] : DNF V) = 0 := rfl

@[simp] theorem DNF.termWidth_cons (t : Term V) (F : DNF V) :
    DNF.termWidth (t :: F) = max t.toFinset.card (DNF.termWidth F) := rfl

/-- `DNF.termWidth F ≤ k` iff every term in `F` has at most `k` distinct literals. -/
theorem DNF.termWidth_le_iff {F : DNF V} {k : ℕ} :
    DNF.termWidth F ≤ k ↔ ∀ t ∈ F, t.toFinset.card ≤ k := by
  induction F with
  | nil => simp
  | cons t F ih =>
    simp only [DNF.termWidth_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

theorem DNF.termWidth_append (F G : DNF V) :
    DNF.termWidth (F ++ G) = max (DNF.termWidth F) (DNF.termWidth G) := by
  induction F with
  | nil => simp
  | cons t F ih =>
    simp only [List.cons_append, DNF.termWidth_cons, ih, Nat.max_assoc]

theorem DNF.termWidth_map_singleton_le (c : Clause V) :
    DNF.termWidth (c.map fun l => [l]) ≤ 1 :=
  DNF.termWidth_le_iff.2 fun _ ht => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ht
    simp

omit [DecidableEq V] in
private theorem DNF.eval_map_singleton (σ : V → Bool) (c : Clause V) :
    DNF.eval σ (c.map fun l => [l]) = c.eval σ := by
  induction c with
  | nil => rfl
  | cons l c ih => simp [Clause.eval_cons, DNF.eval_cons, Term.eval_cons, ih]

omit [DecidableEq V] in
private theorem Term.eval_append (σ : V → Bool) (t₁ t₂ : Term V) :
    Term.eval σ (t₁ ++ t₂) = (Term.eval σ t₁ && Term.eval σ t₂) := by
  simp [Term.eval, List.all_append]

omit [DecidableEq V] in
private theorem Term.eval_of_subset {σ : V → Bool} {t' t : Term V}
    (hsub : ∀ l ∈ t', l ∈ t) (ht : Term.eval σ t = true) : Term.eval σ t' = true :=
  (Term.eval_eq_true_iff σ t').2 fun l hl => (Term.eval_eq_true_iff σ t).1 ht l (hsub l hl)

omit [DecidableEq V] in
private theorem DNF.eval_taut (σ : V → Bool) (v : V) :
    DNF.eval σ [[(v, true)], [(v, false)]] = true := by
  cases h : σ v <;> simp [DNF.eval_cons, Term.eval_cons, Literal.eval, h]

omit [DecidableEq V] in
private theorem DNF.eval_weaken_true {σ : V → Bool} {A F : DNF V}
    (hsub : ∀ t ∈ A, ∃ t' ∈ F, ∀ l ∈ t', l ∈ t) (hA : A.eval σ = true) : F.eval σ = true := by
  obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff σ A).1 hA
  obtain ⟨t', ht'F, hsub_t⟩ := hsub t ht
  exact (DNF.eval_eq_true_iff σ F).2 ⟨t', ht'F, Term.eval_of_subset hsub_t hte⟩

omit [DecidableEq V] in
private theorem DNF.eval_andIntro_true {σ : V → Bool} {t₁ t₂ : Term V} {A B : DNF V}
    (e₁ : DNF.eval σ (t₁ :: A) = true) (e₂ : DNF.eval σ (t₂ :: B) = true) :
    DNF.eval σ ((t₁ ++ t₂) :: (A ++ B)) = true := by
  simp only [DNF.eval_cons, DNF.eval_append, Term.eval_append, Bool.or_eq_true,
    Bool.and_eq_true] at e₁ e₂ ⊢
  grind

omit [DecidableEq V] in
private theorem DNF.eval_cut_true {σ : V → Bool} {t : Term V} {A B : DNF V}
    (e₁ : DNF.eval σ (t :: A) = true)
    (e₂ : DNF.eval σ (t.negate.map (fun l => [l]) ++ B) = true) :
    DNF.eval σ (A ++ B) = true := by
  simp only [DNF.eval_cons, DNF.eval_append, DNF.eval_map_singleton, Term.eval_negate,
    Bool.or_eq_true, Bool.not_eq_true'] at e₁ e₂ ⊢
  grind

/-! ### Part 2: DAG-like `Res(k)` proofs and simulations with `ResS` and canonical resolution -/

namespace ResK

/-- A DAG-like **`Res(k)` (`k`-DNF Resolution) proof** from `φ`, listed from its last line to its
first (matching `CNF.IsProof`): every line is a `k`-DNF derived by an axiom clause of `φ`, an
excluded-middle tautology `v ∨ ¬v` (`taut`), subterm/DNF weakening (`weaken`, subsuming DNF
weakening, `∧`-elimination, and literal deduplication/reordering), conjunction introduction
(`andIntro` under distinct-literal width `(t₁ ++ t₂).toFinset.card ≤ k`), or cut on a term `t`
against `t.negate.map ([·])`. -/
inductive IsProof (k : ℕ) (φ : CNF V) : List (DNF V) → Prop
  /-- The empty proof. -/
  | nil : IsProof k φ []
  /-- An axiom clause `c ∈ φ`, viewed as a `1`-DNF of singleton terms. -/
  | axiom_ {ls : List (DNF V)} {c : Clause V} (h : IsProof k φ ls) (hc : c ∈ φ)
      (hax : DNF.termWidth (c.map fun l => [l]) ≤ k) :
      IsProof k φ ((c.map fun l => [l]) :: ls)
  /-- Excluded-middle tautology axiom `v ∨ ¬v` (`[[(v, true)], [(v, false)]]`, valid whenever
  `1 ≤ k`). -/
  | taut {ls : List (DNF V)} (h : IsProof k φ ls) (v : V) (hk : 1 ≤ k) :
      IsProof k φ ([[(v, true)], [(v, false)]] :: ls)
  /-- Subterm and DNF weakening (covering both `A ⊢ A ∨ B` and `∧`-elimination
  `(C₁ ∧ C₂) ∨ A ⊢ C₁ ∨ A`): every term `t ∈ A` has a subterm `t' ∈ F` (`∀ l ∈ t', l ∈ t`). -/
  | weaken {ls : List (DNF V)} {A F : DNF V} (h : IsProof k φ ls) (hA : A ∈ ls)
      (hsub : ∀ t ∈ A, ∃ t' ∈ F, ∀ l ∈ t', l ∈ t) (hF : DNF.termWidth F ≤ k) :
      IsProof k φ (F :: ls)
  /-- Conjunction introduction: from `t₁ :: A` and `t₂ :: B` with
  `(t₁ ++ t₂).toFinset.card ≤ k`, derive `(t₁ ++ t₂) :: (A ++ B)`. -/
  | andIntro {ls : List (DNF V)} {t₁ t₂ : Term V} {A B : DNF V} (h : IsProof k φ ls)
      (h₁ : (t₁ :: A) ∈ ls) (h₂ : (t₂ :: B) ∈ ls) (hlen : (t₁ ++ t₂).toFinset.card ≤ k) :
      IsProof k φ (((t₁ ++ t₂) :: (A ++ B)) :: ls)
  /-- Cut: from `t :: A` and `t.negate.map ([·]) ++ B`, derive `A ++ B`. -/
  | cut {ls : List (DNF V)} {t : Term V} {A B : DNF V} (h : IsProof k φ ls)
      (h₁ : (t :: A) ∈ ls) (h₂ : (t.negate.map (fun l => [l]) ++ B) ∈ ls) :
      IsProof k φ ((A ++ B) :: ls)

/-- `φ` has a DAG-like `Res(k)` refutation with at most `s` lines. -/
@[expose] def RefutableInSize (k : ℕ) (φ : CNF V) (s : ℕ) : Prop :=
  ∃ ls, IsProof k φ ls ∧ [] ∈ ls ∧ ls.length ≤ s

/-- Every line of a `Res(k)` proof has term width at most `k`. -/
theorem IsProof.termWidth_le {k : ℕ} {φ : CNF V} {ls : List (DNF V)} (h : IsProof k φ ls) :
    ∀ F ∈ ls, DNF.termWidth F ≤ k := by
  induction h with
  | nil => simp
  | axiom_ _ _ hax ih | weaken _ _ _ hax ih => exact List.forall_mem_cons.2 ⟨hax, ih⟩
  | taut _ _ hk ih => exact List.forall_mem_cons.2 ⟨by simp [hk], ih⟩
  | andIntro _ h₁ h₂ _ ih | cut _ h₁ h₂ ih =>
    exact List.forall_mem_cons.2
      ⟨by grind [DNF.termWidth_cons, DNF.termWidth_append, ih _ h₁, ih _ h₂], ih⟩

/-- Soundness of `Res(k)`: every line in a `Res(k)` proof from `φ` is satisfied by every
assignment satisfying `φ`. -/
theorem IsProof.sound {k : ℕ} {φ : CNF V} {ls : List (DNF V)} (h : IsProof k φ ls)
    {σ : V → Bool} (hσ : φ.eval σ = true) :
    ∀ F ∈ ls, F.eval σ = true := by
  induction h with
  | nil => simp
  | axiom_ _ hc _ ih =>
    exact List.forall_mem_cons.2
      ⟨(DNF.eval_map_singleton σ _).trans ((CNF.eval_eq_true_iff σ φ).1 hσ _ hc), ih⟩
  | taut _ v _ ih => exact List.forall_mem_cons.2 ⟨DNF.eval_taut σ v, ih⟩
  | weaken _ hA hsub _ ih => exact List.forall_mem_cons.2 ⟨DNF.eval_weaken_true hsub (ih _ hA), ih⟩
  | andIntro _ h₁ h₂ _ ih =>
    exact List.forall_mem_cons.2 ⟨DNF.eval_andIntro_true (ih _ h₁) (ih _ h₂), ih⟩
  | cut _ h₁ h₂ ih => exact List.forall_mem_cons.2 ⟨DNF.eval_cut_true (ih _ h₁) (ih _ h₂), ih⟩

/-- Monotonicity of `Res(k)` proofs in the conjunction bound `k`. -/
theorem IsProof.mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {φ : CNF V} {ls : List (DNF V)}
    (h : IsProof k₁ φ ls) : IsProof k₂ φ ls := by
  induction h with
  | nil => exact .nil
  | axiom_ _ hc hax ih => exact ih.axiom_ hc (hax.trans hk)
  | taut _ v hk' ih => exact ih.taut v (hk'.trans hk)
  | weaken _ hA hsub hF ih => exact ih.weaken hA hsub (hF.trans hk)
  | andIntro _ h₁ h₂ hlen ih => exact ih.andIntro h₁ h₂ (hlen.trans hk)
  | cut _ h₁ h₂ ih => exact ih.cut h₁ h₂

/-- Monotonicity of `Res(k)` proofs in the axiom formula `φ`. -/
theorem IsProof.mono_cnf {k : ℕ} {φ ψ : CNF V} (hφψ : φ ⊆ ψ) {ls : List (DNF V)}
    (h : IsProof k φ ls) : IsProof k ψ ls := by
  induction h with
  | nil => exact .nil
  | axiom_ _ hc hax ih => exact ih.axiom_ (hφψ hc) hax
  | taut _ v hk ih => exact ih.taut v hk
  | weaken _ hA hsub hF ih => exact ih.weaken hA hsub hF
  | andIntro _ h₁ h₂ hlen ih => exact ih.andIntro h₁ h₂ hlen
  | cut _ h₁ h₂ ih => exact ih.cut h₁ h₂

end ResK

/-- Every syntactic `Res(s)` proof (`ResSIsProof`, bounding list length without `taut`) embeds
into `ResK.IsProof s` with at most a factor-of-2 line blowup, preserving every derived line. -/
theorem ResSIsProof.toResK {s : ℕ} {φ : CNF V} {ls : List (DNF V)} (h : ResSIsProof s φ ls) :
    ∃ ls', ResK.IsProof s φ ls' ∧ ls'.length ≤ 2 * ls.length ∧ ∀ D ∈ ls, D ∈ ls' := by
  induction h
  · exact ⟨[], .nil, by simp, by simp⟩
  all_goals obtain ⟨ls', hpf, hlen, hmem⟩ := ‹∃ _, _›
  · rename_i c _ hc hs _
    exact ⟨_, hpf.axiom_ hc ((DNF.termWidth_map_singleton_le c).trans hs),
      by simp only [List.length_cons]; omega, by grind⟩
  · rename_i h₁ h₂ hlen_t _
    exact ⟨_, hpf.andIntro (hmem _ h₁) (hmem _ h₂) ((List.toFinset_card_le _).trans hlen_t),
      by simp only [List.length_cons]; omega, by grind⟩
  · rename_i D₁ D₂ J _ h₁ h₂ _ _
    have hneg : Term.negate (J.map Std.Internal.Sat.Literal.negate) = J :=
      List.map_map.trans (List.map_id'' (fun ⟨_, b⟩ => by cases b <;> rfl) J)
    have hpf1 : ResK.IsProof s φ ((D₂ ++ D₁) :: ls') := hpf.cut (hmem _ h₂) (hneg.symm ▸ hmem _ h₁)
    exact ⟨_, hpf1.weaken (F := D₁ ++ D₂) (.head _) (fun t ht => ⟨t, by grind, fun _ h => h⟩)
      (by grind [DNF.termWidth_append, hpf1.termWidth_le _ (.head _)]),
      by simp only [List.length_cons]; omega, by grind⟩
  · rename_i D t _ hD ht _
    exact ⟨(t :: D) :: ls', hpf.weaken (hmem D hD) (fun u hu => ⟨u, .tail _ hu, fun _ h => h⟩)
      (max_le ((List.toFinset_card_le t).trans ht) (hpf.termWidth_le D (hmem D hD))),
      by simp only [List.length_cons]; omega, by grind⟩
  · rename_i D t₁ t₂ _ hD hsub ht₂ _
    exact ⟨(t₂ :: D) :: ls', hpf.weaken (hmem _ hD)
      (fun u hu => (List.mem_cons.1 hu).elim (· ▸ ⟨t₂, .head _, hsub⟩)
        fun h => ⟨u, .tail _ h, fun _ h => h⟩)
      (max_le ((List.toFinset_card_le t₂).trans ht₂)
        (max_le_iff.1 (hpf.termWidth_le _ (hmem _ hD))).2),
      by simp only [List.length_cons]; omega, by grind⟩
  · rename_i D₁ D₂ _ h₁ heqv _
    exact ⟨D₂ :: ls', hpf.weaken (hmem D₁ h₁) (fun t ht => ⟨t, (heqv t).1 ht, fun _ h => h⟩)
      (DNF.termWidth_le_iff.2 fun t ht =>
        DNF.termWidth_le_iff.1 (hpf.termWidth_le D₁ (hmem D₁ h₁)) t ((heqv t).2 ht)),
      by simp only [List.length_cons]; omega, by grind⟩

/-- Every syntactic `Res(s)` refutation (`ResSRefutableInSize`) embeds into `ResK.RefutableInSize`
at the same width bound with at most a factor-of-2 line blowup. -/
theorem ResSRefutableInSize.toResK {s N : ℕ} {φ : CNF V} (h : ResSRefutableInSize s φ N) :
    ResK.RefutableInSize s φ (2 * N) :=
  let ⟨_, hpf, hnil, hlen⟩ := h
  let ⟨ls', hpf', hlen', hmem⟩ := hpf.toResK
  ⟨ls', hpf', hmem [] hnil, by omega⟩

private theorem weaken_filter_lit (c : Clause V) (l₀ : Literal V) :
    (∀ t ∈ c.map (fun l => [l]),
      ∃ t' ∈ ([l₀] :: (c.filter (· ≠ l₀)).map fun l => [l]), ∀ l ∈ t', l ∈ t) ∧
    DNF.termWidth ([l₀] :: (c.filter (· ≠ l₀)).map fun l => [l]) ≤ 1 :=
  ⟨fun t ht => ⟨t, by
      simp only [List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht ⊢
      grind, fun _ h => h⟩,
    max_le (by simp) (DNF.termWidth_map_singleton_le _)⟩

/-- Canonical resolution is simulated by `Res(1)` with at most a factor-of-3 line blowup. -/
theorem CNF.IsProof.toResK {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) :
    ∃ ls', ResK.IsProof 1 φ ls' ∧ ls'.length ≤ 3 * ls.length ∧
      ∀ c ∈ ls, (c.map fun l => [l]) ∈ ls' := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @mem ls c _ hc ih =>
    obtain ⟨ls', hpf, hlen, hmem⟩ := ih
    exact ⟨_, hpf.axiom_ hc (DNF.termWidth_map_singleton_le c),
      by simp only [List.length_cons]; omega, by grind⟩
  | @resolvent ls c₁ c₂ v _ h₁ h₂ _ _ ih =>
    obtain ⟨ls', hpf, hlen, hmem⟩ := ih
    let B : DNF V := (c₂.filter (· ≠ (v, false))).map fun l => [l]
    have hpf2 := (hpf.weaken (hmem c₁ h₁) (weaken_filter_lit c₁ (v, true)).1
      (weaken_filter_lit c₁ (v, true)).2).weaken (.tail _ (hmem c₂ h₂))
      (weaken_filter_lit c₂ (v, false)).1 (weaken_filter_lit c₂ (v, false)).2
    exact ⟨_, hpf2.cut (.tail _ (.head _))
        (show (Term.negate [(v, true)]).map (fun l => [l]) ++ B ∈ _ from .head _),
      by simp only [List.length_cons]; omega, fun d hd => (List.mem_cons.1 hd).elim
        (fun h => h ▸ by simp [Clause.resolvent, List.map_append, B])
        fun h => .tail _ (.tail _ (.tail _ (hmem d h)))⟩

/-- Canonical resolution refutations embed into `Res(1)` with at most a factor-of-3 line blowup. -/
theorem CNF.RefutableInSize.toResK {φ : CNF V} {s : ℕ} (h : φ.RefutableInSize s) :
    ResK.RefutableInSize 1 φ (3 * s) :=
  let ⟨_, hpf, hnil, hlen⟩ := h
  let ⟨ls', hpf', hlen', hmem'⟩ := hpf.toResK
  ⟨ls', hpf', by simpa using hmem' [] hnil, by omega⟩

section ResOneConverse

private def dnfToClause (F : DNF V) : Clause V := F.filterMap List.head?

omit [DecidableEq V] in
@[local simp]
private theorem dnfToClause_cons_cons (l : Literal V) (r : Term V) (F : DNF V) :
    dnfToClause ((l :: r) :: F) = l :: dnfToClause F := rfl

omit [DecidableEq V] in
private theorem dnfToClause_append (F G : DNF V) :
    dnfToClause (F ++ G) = dnfToClause F ++ dnfToClause G :=
  List.filterMap_append

private def DnfCov (ls_res : List (Clause V)) (F : DNF V) : Prop :=
  (∃ σ : V → Bool, F.eval σ = false) → ∃ c ∈ ls_res, ∀ l ∈ c, l ∈ dnfToClause F

omit [DecidableEq V] in
private theorem DnfCov.mono {ls₁ ls₂ : List (Clause V)} {F : DNF V}
    (hsub : ∀ c ∈ ls₁, c ∈ ls₂) (h : DnfCov ls₁ F) : DnfCov ls₂ F := fun hnt =>
  let ⟨c, hc, hs⟩ := h hnt
  ⟨c, hsub c hc, hs⟩

private theorem eq_of_mem_of_card_le_one {t : Term V} (hw : t.toFinset.card ≤ 1)
    {l₁ l₂ : Literal V} (h₁ : l₁ ∈ t) (h₂ : l₂ ∈ t) : l₁ = l₂ :=
  Finset.card_le_one.1 hw _ (List.mem_toFinset.2 h₁) _ (List.mem_toFinset.2 h₂)

private theorem mem_dnfToClause_iff {F : DNF V} (hw : DNF.termWidth F ≤ 1) {l : Literal V} :
    l ∈ dnfToClause F ↔ ∃ t ∈ F, l ∈ t := by
  simp only [dnfToClause, List.mem_filterMap]
  refine ⟨fun ⟨t, ht, hh⟩ => ⟨t, ht, List.mem_of_head? hh⟩, fun ⟨t, ht, hl⟩ => ?_⟩
  cases t with
  | nil => cases hl
  | cons l₀ _ =>
    exact ⟨_, ht, by simp [eq_of_mem_of_card_le_one (DNF.termWidth_le_iff.1 hw _ ht) hl (.head _)]⟩

private theorem resolve_subclauses {ψ : CNF V} {ls : List (Clause V)} {E c₁ c₂ : Clause V} {v : V}
    (hpf : ψ.IsProof ls) (hc₁ : c₁ ∈ ls) (hc₂ : c₂ ∈ ls)
    (h₁ : ∀ l ∈ c₁, l = (v, true) ∨ l ∈ E) (h₂ : ∀ l ∈ c₂, l = (v, false) ∨ l ∈ E) :
    ∃ ls', ψ.IsProof ls' ∧ ls'.length ≤ ls.length + 1 ∧ (∀ c ∈ ls, c ∈ ls') ∧
      (∀ c ∈ ls', c ∈ ls ∨ c.width ≤ E.width) ∧ ∃ c ∈ ls', ∀ l ∈ c, l ∈ E := by
  if h1 : (v, true) ∈ c₁ then
    if h2 : (v, false) ∈ c₂ then
      have hsub : ∀ l ∈ c₁.resolvent c₂ v, l ∈ E := fun l hl =>
        (Clause.mem_resolvent.1 hl).elim (fun ⟨hm, hn⟩ => (h₁ l hm).resolve_left hn)
          fun ⟨hm, hn⟩ => (h₂ l hm).resolve_left hn
      exact ⟨c₁.resolvent c₂ v :: ls, hpf.resolvent v hc₁ hc₂ h1 h2, le_rfl, fun _ => .tail _,
        fun _ hc => (List.mem_cons.1 hc).elim (· ▸ .inr (Clause.width_le_width hsub)) .inl,
        _, .head _, hsub⟩
    else exact ⟨ls, hpf, Nat.le_succ _, fun _ h => h, fun _ => .inl, c₂, hc₂,
      fun l hl => (h₂ l hl).resolve_left fun e => h2 (e ▸ hl)⟩
  else exact ⟨ls, hpf, Nat.le_succ _, fun _ h => h, fun _ => .inl, c₁, hc₁,
    fun l hl => (h₁ l hl).resolve_left fun e => h1 (e ▸ hl)⟩

omit [DecidableEq V] in
private theorem notMem_nil_of_eval_false {F : DNF V} {σ : V → Bool} (h : F.eval σ = false) :
    [] ∉ F := fun hnil =>
  Bool.noConfusion (h.symm.trans ((DNF.eval_eq_true_iff σ F).2 ⟨[], hnil, rfl⟩))

private theorem term_eval_eq_head_of_card_le_one {l : Literal V} {rest : Term V}
    (hw : (l :: rest).toFinset.card ≤ 1) (σ : V → Bool) :
    Term.eval σ (l :: rest) = Literal.eval σ l := by
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, Literal.eval, beq_iff_eq]
  exact ⟨fun h => h l (.head _), fun hl x hx => eq_of_mem_of_card_le_one hw hx (.head _) ▸ hl⟩

private theorem eval_dnfToClause_of_termWidth_le_one {F : DNF V} (hw : DNF.termWidth F ≤ 1)
    (hnil : [] ∉ F) (σ : V → Bool) : (dnfToClause F).eval σ = F.eval σ := by
  induction F with
  | nil => rfl
  | cons t F ih =>
    cases t with
    | nil => exact absurd (.head _) hnil
    | cons l rest =>
      simp only [DNF.termWidth_cons, max_le_iff] at hw
      simp only [dnfToClause_cons_cons, Clause.eval_cons, DNF.eval_cons,
        term_eval_eq_head_of_card_le_one hw.1, ih hw.2 (fun h => hnil (.tail _ h))]

omit [DecidableEq V] in
private theorem dnfToClause_map_singleton (c : Clause V) :
    dnfToClause (c.map fun l => [l]) = c := by
  induction c with
  | nil => rfl
  | cons l c ih => simpa using congrArg (l :: ·) ih

omit [DecidableEq V] in
private theorem exists_eval_false_cons_of_notMem {C : Clause V} {v : V} {b : Bool}
    (hx : ∃ x : V → Bool, C.eval x = false)
    (h1 : (v, true) ∉ C) (h2 : (v, false) ∉ C) :
    ∃ x : V → Bool, Clause.eval x ((v, b) :: C) = false := by
  classical
  obtain ⟨x, hx⟩ := hx
  refine ⟨Function.update x v (!b), Bool.eq_false_iff.2 fun ht => ?_⟩
  obtain ⟨⟨u, a⟩, hl, hle⟩ := (Clause.eval_eq_true_iff _ _).1 ht
  rcases List.mem_cons.1 hl with h | hl'
  · simp_all
  · have hne : u ≠ v := fun e => by subst e; cases a <;> first | exact h2 hl' | exact h1 hl'
    rw [Function.update_of_ne hne] at hle
    exact Bool.noConfusion (hx.symm.trans ((Clause.eval_eq_true_iff x C).2 ⟨(u, a), hl', hle⟩))

private theorem cnf_subclauses_weaken {φ : CNF V} {ls₁ : List (DNF V)} {ls_res : List (Clause V)}
    {A F : DNF V} (hprev : ResK.IsProof 1 φ ls₁) (hA : A ∈ ls₁)
    (hsub : ∀ t ∈ A, ∃ t' ∈ F, ∀ l ∈ t', l ∈ t)
    (hcov : ∀ G ∈ ls₁, DnfCov ls_res G)
    {σ : V → Bool} (hσ : F.eval σ = false) :
    ∃ c ∈ ls_res, ∀ l ∈ c, l ∈ dnfToClause F := by
  obtain ⟨c', hc', hc'sub⟩ := hcov A hA ⟨σ, Bool.eq_false_iff.2 fun h =>
    Bool.noConfusion (hσ.symm.trans (DNF.eval_weaken_true hsub h))⟩
  refine ⟨c', hc', fun l hl => ?_⟩
  obtain ⟨t, htA, hlt⟩ := (mem_dnfToClause_iff (hprev.termWidth_le A hA)).1 (hc'sub l hl)
  obtain ⟨t', ht'F, ht'sub⟩ := hsub t htA
  cases t' with
  | nil => exact absurd ht'F (notMem_nil_of_eval_false hσ)
  | cons l₁ _ =>
    have heq := eq_of_mem_of_card_le_one (DNF.termWidth_le_iff.1 (hprev.termWidth_le A hA) _ htA)
      (ht'sub l₁ (.head _)) hlt
    exact List.mem_filterMap.2 ⟨l₁ :: _, ht'F, by simp [heq]⟩

omit [DecidableEq V] in
private theorem eq_of_literal_eval_not_false {σ : V → Bool} {v : V} {b : Bool}
    (h : Literal.eval σ (v, !b) = false) : σ v = b := by
  cases h0 : σ v <;> cases b <;> simp_all [Literal.eval]

private theorem cnf_subclauses_andIntro {φ : CNF V} {ls₁ : List (DNF V)} {ls_res : List (Clause V)}
    {t₁ t₂ : Term V} {A B : DNF V} (hp : ResK.IsProof 1 φ ls₁)
    (h₁ : (t₁ :: A) ∈ ls₁) (h₂ : (t₂ :: B) ∈ ls₁)
    (hlen_t : (t₁ ++ t₂).toFinset.card ≤ 1)
    (hcov : ∀ G ∈ ls₁, DnfCov ls_res G)
    {σ : V → Bool} (hσ : DNF.eval σ ((t₁ ++ t₂) :: (A ++ B)) = false) :
    ∃ c ∈ ls_res, ∀ l ∈ c, l ∈ dnfToClause ((t₁ ++ t₂) :: (A ++ B)) := by
  have hFw : DNF.termWidth ((t₁ ++ t₂) :: (A ++ B)) ≤ 1 := by
    grind [DNF.termWidth_cons, DNF.termWidth_append, hp.termWidth_le _ h₁, hp.termWidth_le _ h₂]
  simp only [DNF.eval_cons, DNF.eval_append, Term.eval_append, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff] at hσ
  have finish {t : Term V} {C : DNF V} (hm : (t :: C) ∈ ls₁) (htf : t.eval σ = false)
      (hCf : C.eval σ = false) (htsub : ∀ l ∈ t, l ∈ t₁ ++ t₂) (hCsub : ∀ u ∈ C, u ∈ A ++ B) :
      ∃ c ∈ ls_res, ∀ l ∈ c, l ∈ dnfToClause ((t₁ ++ t₂) :: (A ++ B)) :=
    let ⟨c', hc', hs⟩ := hcov _ hm ⟨σ, by simp [DNF.eval_cons, htf, hCf]⟩
    ⟨c', hc', fun l hl => (mem_dnfToClause_iff hFw).2 <|
      let ⟨u, hu, hlu⟩ := (mem_dnfToClause_iff (hp.termWidth_le _ hm)).1 (hs l hl)
      (List.mem_cons.1 hu).elim (fun h => ⟨t₁ ++ t₂, .head _, htsub l (h ▸ hlu)⟩)
        fun h => ⟨u, .tail _ (hCsub u h), hlu⟩⟩
  exact hσ.1.elim
    (fun h => finish h₁ h hσ.2.1 (fun _ => List.mem_append_left _) fun _ => List.mem_append_left _)
    fun h => finish h₂ h hσ.2.2 (fun _ => List.mem_append_right _) fun _ => List.mem_append_right _

omit [DecidableEq V] in
private theorem literal_eval_false_of_mem_clause_false {σ : V → Bool} {C : Clause V}
    {l : Literal V} (hl : l ∈ C) (hC : C.eval σ = false) : Literal.eval σ l = false :=
  Bool.eq_false_iff.2 fun ht =>
    Bool.noConfusion (hC.symm.trans ((Clause.eval_eq_true_iff σ C).2 ⟨l, hl, beq_iff_eq.1 ht⟩))

private theorem cnf_subclauses_cut_cons {φ : CNF V} {ls₁ : List (DNF V)} {ls_res : List (Clause V)}
    {v : V} {b : Bool} {rest : Term V} {A B : DNF V}
    (hp : ResK.IsProof 1 φ ls₁) (h₁ : (((v, b) :: rest) :: A) ∈ ls₁)
    (h₂ : ((Term.negate ((v, b) :: rest)).map (fun x => [x]) ++ B) ∈ ls₁)
    (hpf : φ.IsProof ls_res) (hcov : ∀ G ∈ ls₁, DnfCov ls_res G)
    {σ₀ : V → Bool} (hσ₀ : (A ++ B).eval σ₀ = false) :
    ∃ ls_new : List (Clause V), φ.IsProof ls_new ∧ ls_new.length ≤ ls_res.length + 1 ∧
      (∀ c ∈ ls_res, c ∈ ls_new) ∧ ∃ c ∈ ls_new, ∀ l ∈ c, l ∈ dnfToClause (A ++ B) := by
  have ht_w : ((v, b) :: rest).toFinset.card ≤ 1 := (max_le_iff.1 (hp.termWidth_le _ h₁)).1
  have hC_eval := eval_dnfToClause_of_termWidth_le_one (by
      grind [DNF.termWidth_cons, DNF.termWidth_append, hp.termWidth_le _ h₁, hp.termWidth_le _ h₂])
    (notMem_nil_of_eval_false hσ₀)
  have get₁ {σ} (h : Clause.eval σ ((v, b) :: dnfToClause (A ++ B)) = false) :
      ∃ c ∈ ls_res, ∀ l ∈ c, l = (v, b) ∨ l ∈ dnfToClause (A ++ B) := by
    rw [Clause.eval_cons, Bool.or_eq_false_iff, hC_eval, DNF.eval_append, Bool.or_eq_false_iff] at h
    obtain ⟨c, hc, hs⟩ := hcov _ h₁
      ⟨σ, by simp [DNF.eval_cons, term_eval_eq_head_of_card_le_one ht_w, h.1, h.2.1]⟩
    exact ⟨c, hc, fun l hl => by grind [hs l hl, dnfToClause_cons_cons, dnfToClause_append]⟩
  have get₂ {σ} (h : Clause.eval σ ((v, !b) :: dnfToClause (A ++ B)) = false) :
      ∃ c ∈ ls_res, ∀ l ∈ c, l = (v, !b) ∨ l ∈ dnfToClause (A ++ B) := by
    rw [Clause.eval_cons, Bool.or_eq_false_iff, hC_eval, DNF.eval_append, Bool.or_eq_false_iff] at h
    obtain ⟨c, hc, hs⟩ := hcov _ h₂ ⟨σ, by
      simp [DNF.eval_append, DNF.eval_map_singleton, Term.eval_negate,
        term_eval_eq_head_of_card_le_one ht_w, eq_of_literal_eval_not_false h.1, h.2.2]⟩
    exact ⟨c, hc, fun l hl => (List.mem_append.1 (dnfToClause_append _ _ ▸ hs l hl)).imp
      (fun hm => let ⟨_, hx, h⟩ := List.mem_map.1 (dnfToClause_map_singleton _ ▸ hm)
        h ▸ congrArg Std.Internal.Sat.Literal.negate (eq_of_mem_of_card_le_one ht_w hx (.head _)))
      (dnfToClause_append A B ▸ List.mem_append_right _)⟩
  have hC₀ : (dnfToClause (A ++ B)).eval σ₀ = false := (hC_eval σ₀).trans hσ₀
  if hvb : (v, b) ∈ dnfToClause (A ++ B) then
    obtain ⟨c, hc, hs⟩ := get₁ (σ := σ₀)
      (by rw [Clause.eval_cons, literal_eval_false_of_mem_clause_false hvb hC₀, hC₀]; rfl)
    exact ⟨ls_res, hpf, Nat.le_succ _, fun _ h => h, c, hc, fun l hl => (hs l hl).elim (· ▸ hvb) id⟩
  else if hnb : (v, !b) ∈ dnfToClause (A ++ B) then
    obtain ⟨c, hc, hs⟩ := get₂ (σ := σ₀)
      (by rw [Clause.eval_cons, literal_eval_false_of_mem_clause_false hnb hC₀, hC₀]; rfl)
    exact ⟨ls_res, hpf, Nat.le_succ _, fun _ h => h, c, hc, fun l hl => (hs l hl).elim (· ▸ hnb) id⟩
  else
    have hvT : (v, true) ∉ dnfToClause (A ++ B) := by cases b <;> assumption
    have hvF : (v, false) ∉ dnfToClause (A ++ B) := by cases b <;> assumption
    obtain ⟨c₁, hc₁, hs₁⟩ := get₁ (exists_eval_false_cons_of_notMem ⟨σ₀, hC₀⟩ hvT hvF).choose_spec
    obtain ⟨c₂, hc₂, hs₂⟩ := get₂ (exists_eval_false_cons_of_notMem ⟨σ₀, hC₀⟩ hvT hvF).choose_spec
    cases b
    · exact (resolve_subclauses hpf hc₂ hc₁ hs₂ hs₁).imp
        fun _ ⟨h1, h2, h3, _, c, hc, h4⟩ => ⟨h1, h2, h3, c, hc, h4⟩
    · exact (resolve_subclauses hpf hc₁ hc₂ hs₁ hs₂).imp
        fun _ ⟨h1, h2, h3, _, c, hc, h4⟩ => ⟨h1, h2, h3, c, hc, h4⟩

private theorem ResK.IsProof.exists_cnf_subclauses {φ : CNF V} {ls : List (DNF V)}
    (h : ResK.IsProof 1 φ ls) :
    ∃ ls_res : List (Clause V), φ.IsProof ls_res ∧ ls_res.length ≤ ls.length ∧
      ∀ F ∈ ls, DnfCov ls_res F := by
  have keep {ls : List (DNF V)} {ls_res : List (Clause V)} {F : DNF V}
      (hpf : φ.IsProof ls_res) (hlen : ls_res.length ≤ ls.length)
      (hcov : ∀ G ∈ ls, DnfCov ls_res G) (hF : DnfCov ls_res F) :
      ∃ ls', φ.IsProof ls' ∧ ls'.length ≤ (F :: ls).length ∧ ∀ G ∈ F :: ls, DnfCov ls' G :=
    ⟨ls_res, hpf, hlen.trans (Nat.le_succ _), List.forall_mem_cons.2 ⟨hF, hcov⟩⟩
  induction h
  · exact ⟨[], .nil, le_rfl, by simp⟩
  all_goals obtain ⟨ls_res, hpf, hlen, hcov⟩ := ‹∃ _, _›
  · rename_i d _ hd _ _
    exact ⟨d :: ls_res, hpf.mem hd, Nat.succ_le_succ hlen, List.forall_mem_cons.2
      ⟨fun _ => ⟨d, .head _, fun _ hl => by simpa [dnfToClause_map_singleton] using hl⟩,
        fun F hF => (hcov F hF).mono fun _ => .tail _⟩⟩
  · exact keep hpf hlen hcov fun ⟨_, hσ⟩ => Bool.noConfusion (hσ.symm.trans (DNF.eval_taut _ _))
  · rename_i hprev hA hsub _ _
    exact keep hpf hlen hcov fun ⟨_, hσ⟩ => cnf_subclauses_weaken hprev hA hsub hcov hσ
  · rename_i hprev h₁ h₂ hlen_t _
    exact keep hpf hlen hcov fun ⟨_, hσ⟩ => cnf_subclauses_andIntro hprev h₁ h₂ hlen_t hcov hσ
  · rename_i t A B hprev h₁ h₂ _
    if hAB_nt : ∃ σ : V → Bool, (A ++ B).eval σ = false then
      obtain ⟨σ₀, hσ₀⟩ := hAB_nt
      cases t with
      | nil =>
        obtain ⟨c', hc', hc'sub⟩ := hcov B (by simpa [Term.negate] using h₂)
          ⟨σ₀, (Bool.or_eq_false_iff.1 (DNF.eval_append σ₀ A B ▸ hσ₀)).2⟩
        exact keep hpf hlen hcov fun _ =>
          ⟨c', hc', fun l hl => dnfToClause_append A B ▸ List.mem_append_right _ (hc'sub l hl)⟩
      | cons _ _ =>
        obtain ⟨ls_new, hpf_new, _, hsub_new, c, hc, hcsub⟩ :=
          cnf_subclauses_cut_cons hprev h₁ h₂ hpf hcov hσ₀
        exact ⟨ls_new, hpf_new, by simp only [List.length_cons]; omega, List.forall_mem_cons.2
          ⟨fun _ => ⟨c, hc, hcsub⟩, fun G hG => (hcov G hG).mono hsub_new⟩⟩
    else exact keep hpf hlen hcov (absurd · hAB_nt)

/-- **Converse `Res(1)` → canonical resolution refutation bridge:** every `Res(1)` refutation of `φ`
converts to a canonical `CNF.IsProof` refutation of `φ` with **no line-count increase**
(`ls'.length ≤ ls.length`), even in the presence of excluded-middle `taut`, subterm `weaken`, and
overlapping `andIntro`. -/
theorem ResK.IsProof.toCNFRefutation {φ : CNF V} {ls : List (DNF V)}
    (h : ResK.IsProof 1 φ ls) (hbot : [] ∈ ls) :
    ∃ ls' : List (Clause V), φ.IsProof ls' ∧ [] ∈ ls' ∧ ls'.length ≤ ls.length := by
  obtain ⟨ls_res, hpf, hlen, hcov⟩ := h.exists_cnf_subclauses
  obtain ⟨c, hc, hs⟩ := hcov [] hbot ⟨fun _ => false, rfl⟩
  exact ⟨ls_res, hpf,
    (List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa [dnfToClause] using hs l hl) ▸ hc, hlen⟩

/-- `Res(1)` refutation size is upper-bounded by canonical resolution up to at most `1×` in the
converse direction (`ResK.RefutableInSize 1 φ s → φ.RefutableInSize s`). -/
theorem ResK.RefutableInSize.toCNF {φ : CNF V} {s : ℕ} (h : ResK.RefutableInSize 1 φ s) :
    φ.RefutableInSize s :=
  let ⟨_, hpf, hbot, hlen⟩ := h
  let ⟨ls', hpf', hbot', hlen'⟩ := hpf.toCNFRefutation hbot
  ⟨ls', hpf', hbot', hlen'.trans hlen⟩

end ResOneConverse

/-! ### Part 3: Decision-tree-to-narrow-resolution bottleneck -/

section Bottleneck

/-- The clauses corresponding to all `false`-leaves of a Boolean decision tree: along a root-to-leaf
path reaching `false`, branching `ifFalse` on `v` contributes `(v, true)` and branching `ifTrue`
contributes `(v, false)`. -/
private def dtFalseClauses : DecisionTree V Bool → List (Clause V)
  | .leaf true => []
  | .leaf false => [[]]
  | .node v t₀ t₁ =>
    (dtFalseClauses t₀).map ((v, true) :: ·) ++ (dtFalseClauses t₁).map ((v, false) :: ·)

private def ClauseCov (ls : List (Clause V)) (C : Clause V) : Prop :=
  (∃ x : V → Bool, C.eval x = false) → ∃ c' ∈ ls, ∀ l ∈ c', l ∈ C

omit [DecidableEq V] in
private theorem ClauseCov.mono {ls₁ ls₂ : List (Clause V)} {C : Clause V}
    (hsub : ∀ c ∈ ls₁, c ∈ ls₂) (h : ClauseCov ls₁ C) : ClauseCov ls₂ C := fun hnt =>
  let ⟨c', hc', hs⟩ := h hnt
  ⟨c', hsub c' hc', hs⟩

private def TreeCov (h : ℕ) (ρ : BitString.PartialAssignment V) (ls : List (Clause V))
    (F : DNF V) : Prop :=
  ∃ T : DecisionTree V Bool, T.depth ≤ h ∧ T.Computes (fun x => F.eval (ρ.fill x)) ∧
    ∀ C ∈ dtFalseClauses T, ClauseCov ls C

omit [DecidableEq V] in
private theorem TreeCov.mono {h : ℕ} {ρ : BitString.PartialAssignment V}
    {ls₁ ls₂ : List (Clause V)} {F : DNF V} (hsub : ∀ c ∈ ls₁, c ∈ ls₂)
    (ht : TreeCov h ρ ls₁ F) : TreeCov h ρ ls₂ F :=
  let ⟨T, hTd, hTc, hcov⟩ := ht
  ⟨T, hTd, hTc, fun C hC => (hcov C hC).mono hsub⟩

private def WidthExt (ψ : CNF V) (W : ℕ) (ls : List (Clause V)) (E : Clause V) : Prop :=
  ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧ (∀ c ∈ ls', c.width ≤ W) ∧
    ∃ c' ∈ ls', ∀ l ∈ c', l ∈ E

private theorem dtFalseClauses_width_le {T : DecisionTree V Bool} {C : Clause V}
    (hC : C ∈ dtFalseClauses T) : C.width ≤ T.depth := by
  induction T generalizing C with
  | leaf b => cases b <;> simp_all [dtFalseClauses]
  | node v t₀ t₁ ih₀ ih₁ =>
    have hcons (l : Literal V) (D : Clause V) := Clause.width_le_width_add_one
      (c := l :: D) (d := D) (x := l) fun _ hl => (List.mem_cons.1 hl).symm
    simp only [dtFalseClauses, List.mem_append, List.mem_map, DecisionTree.depth_node] at hC ⊢
    rcases hC with ⟨C₀, hC₀, rfl⟩ | ⟨C₁, hC₁, rfl⟩ <;> grind

omit [DecidableEq V] in
private theorem eval_eq_false_of_mem_dtFalseClauses {T : DecisionTree V Bool} {C : Clause V}
    (hC : C ∈ dtFalseClauses T) {x : V → Bool} (hx : C.eval x = false) :
    T.eval x = false := by
  induction T generalizing C with
  | leaf b => cases b <;> simp [dtFalseClauses] at hC ⊢
  | node v t₀ t₁ ih₀ ih₁ =>
    simp only [dtFalseClauses, List.mem_append, List.mem_map] at hC
    rcases hC with ⟨C₀, hC₀, rfl⟩ | ⟨C₁, hC₁, rfl⟩ <;>
      simp only [Clause.eval_cons, Bool.or_eq_false_iff, Literal.eval, beq_eq_false_iff_ne] at hx
    · simpa [DecisionTree.eval_node, Bool.eq_false_iff.2 hx.1] using ih₀ hC₀ hx.2
    · simpa [DecisionTree.eval_node, Bool.eq_true_of_not_eq_false hx.1] using ih₁ hC₁ hx.2

omit [DecidableEq V] in
private theorem TreeCov.of_eval_true {h : ℕ} {ρ : BitString.PartialAssignment V}
    {ls : List (Clause V)} {F : DNF V} {T : DecisionTree V Bool}
    (hTd : T.depth ≤ h) (hTc : T.Computes fun x => F.eval (ρ.fill x))
    (htrue : ∀ x, F.eval (ρ.fill x) = true) : TreeCov h ρ ls F :=
  ⟨T, hTd, hTc, fun _ hC ⟨x, hx⟩ =>
    Bool.noConfusion ((eval_eq_false_of_mem_dtFalseClauses hC hx).symm.trans
      ((hTc x).trans (htrue x)))⟩

omit [DecidableEq V] in
private theorem dtFalseClauses_child_cov {ls : List (Clause V)} {v : V}
    {t₀ t₁ : DecisionTree V Bool} {E : Clause V}
    (hcov : ∀ C ∈ dtFalseClauses (.node v t₀ t₁), ClauseCov ls (C ++ E)) (b : Bool) :
    ∀ C ∈ dtFalseClauses (if b then t₀ else t₁), ClauseCov ls (C ++ (v, b) :: E) := by
  intro C hC ⟨x, hx⟩
  have hmem : ((v, b) :: C) ∈ dtFalseClauses (.node v t₀ t₁) := by
    cases b <;> simp only [dtFalseClauses, Bool.false_eq_true, ↓reduceIte, List.mem_append,
      List.mem_map] at hC ⊢ <;> grind
  obtain ⟨c', hc', hsub⟩ := hcov _ hmem ⟨x, by
    simp only [Clause.eval, List.any_append, List.any_cons, Bool.or_eq_false_iff] at hx ⊢
    grind⟩
  exact ⟨c', hc', fun l hl => by
    have := hsub l hl
    simp only [List.mem_append, List.mem_cons] at this ⊢
    grind⟩

/-- Unified narrow-resolution derivation along a decision tree `T` with an arbitrary `leaf true`
handler `hbase` (depth budget `B`). Taking `B = 0` and `P = fun _ => False` yields the one-tree
rule; taking `B = T₂.depth` and `P = fun x => T₂.eval x = false` yields the two-tree rule. -/
private theorem exists_subclause_of_tree_gen {ψ : CNF V} {W B : ℕ} {P : (V → Bool) → Prop}
    (hbase : ∀ (ls : List (Clause V)) (E : Clause V), ψ.IsProof ls → (∀ c ∈ ls, c.width ≤ W) →
      (∃ x, Clause.eval x E = false) → (∀ x, Clause.eval x E = false → P x) →
      Clause.width E + B ≤ W → WidthExt ψ W ls E) :
    ∀ (T : DecisionTree V Bool) {ls : List (Clause V)}, ψ.IsProof ls →
      (∀ c ∈ ls, c.width ≤ W) → ∀ (E : Clause V),
      (∀ C ∈ dtFalseClauses T, ClauseCov ls (C ++ E)) →
      (∃ x : V → Bool, E.eval x = false) →
      (∀ x : V → Bool, E.eval x = false → T.eval x = true → P x) →
      E.width + T.depth + B ≤ W →
      WidthExt ψ W ls E
  | .leaf true, ls, hpf, hW, E, _, hnt, himp, hwid =>
    hbase ls E hpf hW hnt (fun x hx => himp x hx rfl) (by simpa using hwid)
  | .leaf false, ls, hpf, hW, E, hcov, hnt, _, _ =>
    let ⟨c', hc', hsub⟩ := hcov [] (by simp [dtFalseClauses]) hnt
    ⟨ls, hpf, fun _ h => h, hW, c', hc', hsub⟩
  | .node v t₀ t₁, ls, hpf, hW, E, hcov, hnt, himp, hwid => by
    have go (b : Bool) {ls₀} (hpf₀ : ψ.IsProof ls₀) (hW₀ : ∀ c ∈ ls₀, c.width ≤ W)
        (hsub : ∀ c ∈ ls, c ∈ ls₀) (hnt₀ : ∃ x, Clause.eval x ((v, b) :: E) = false)
        (hwid₀ : Clause.width ((v, b) :: E) + (if b then t₀ else t₁).depth + B ≤ W) :
        WidthExt ψ W ls₀ ((v, b) :: E) := by
      have himp' x (hx : Clause.eval x ((v, b) :: E) = false)
          (ht : (if b then t₀ else t₁).eval x = true) : P x := by
        simp only [Clause.eval_cons, Bool.or_eq_false_iff] at hx
        exact himp x hx.2
          (by cases b <;> cases h : x v <;> simp_all [DecisionTree.eval_node, Literal.eval])
      have hcov' C hC := (dtFalseClauses_child_cov hcov b C hC).mono hsub
      cases b
      · exact exists_subclause_of_tree_gen hbase t₁ hpf₀ hW₀ _ hcov' hnt₀ himp' hwid₀
      · exact exists_subclause_of_tree_gen hbase t₀ hpf₀ hW₀ _ hcov' hnt₀ himp' hwid₀
    have branchMem (b : Bool) (hmem : (v, b) ∈ E) : WidthExt ψ W ls E := by
      have hsub : ∀ l ∈ (v, b) :: E, l ∈ E := fun _ hl => (List.mem_cons.1 hl).elim (· ▸ hmem) id
      have := Clause.width_le_width hsub
      obtain ⟨x, hx⟩ := hnt
      obtain ⟨ls', hpf', hs, hW', c', hc', hsc⟩ := go b hpf hW (fun _ h => h)
        ⟨x, by simp [Clause.eval_cons, literal_eval_false_of_mem_clause_false hmem hx, hx]⟩
        (by cases b <;>
          simp only [DecisionTree.depth_node, Bool.false_eq_true, ↓reduceIte] at hwid ⊢ <;> omega)
      exact ⟨ls', hpf', hs, hW', c', hc', fun l hl => hsub l (hsc l hl)⟩
    if hvT : (v, true) ∈ E then exact branchMem true hvT
    else if hvF : (v, false) ∈ E then exact branchMem false hvF
    else
      have hw (b : Bool) : Clause.width ((v, b) :: E) + (if b then t₀ else t₁).depth + B ≤ W := by
        have := Clause.width_le_width_add_one (c := (v, b) :: E) (d := E) (x := (v, b))
          fun _ h => (List.mem_cons.1 h).symm
        cases b <;>
          simp only [DecisionTree.depth_node, Bool.false_eq_true, ↓reduceIte] at hwid ⊢ <;> omega
      obtain ⟨ls₁, hpf₁, hsub₁, hW₁, c₀, hc₀, hsc₀⟩ :=
        go true hpf hW (fun _ h => h) (exists_eval_false_cons_of_notMem hnt hvT hvF) (hw true)
      obtain ⟨ls₂, hpf₂, hsub₂, hW₂, c₁, hc₁, hsc₁⟩ :=
        go false hpf₁ hW₁ hsub₁ (exists_eval_false_cons_of_notMem hnt hvT hvF) (hw false)
      obtain ⟨ls', hpf', _, hsub', hW', c', hc', hsubc⟩ := resolve_subclauses hpf₂ (hsub₂ _ hc₀) hc₁
        (fun _ hl => List.mem_cons.1 (hsc₀ _ hl)) (fun _ hl => List.mem_cons.1 (hsc₁ _ hl))
      exact ⟨ls', hpf', fun c hc => hsub' c (hsub₂ c (hsub₁ c hc)),
        fun c hc => (hW' c hc).elim (hW₂ c) (·.trans (by omega)), c', hc', hsubc⟩

private theorem exists_subclause_of_tree {ψ : CNF V} {W : ℕ}
    (T : DecisionTree V Bool) {ls : List (Clause V)} (hpf : ψ.IsProof ls)
    (hW : ∀ c ∈ ls, c.width ≤ W) (D : Clause V)
    (hcov : ∀ C ∈ dtFalseClauses T, ClauseCov ls C)
    (hnt : ∃ x : V → Bool, D.eval x = false)
    (himp : ∀ x : V → Bool, D.eval x = false → T.eval x = false)
    (hwid : D.width + T.depth ≤ W) :
    WidthExt ψ W ls D :=
  exists_subclause_of_tree_gen (P := fun _ => False) (B := 0)
    (fun _ _ _ _ ⟨x, hx⟩ hf _ => (hf x hx).elim) T hpf hW D
    (fun C hC ⟨x, hx⟩ =>
      let ⟨c', hc', hs⟩ := hcov C hC
        ⟨x, (Bool.or_eq_false_iff.1 (by simpa only [Clause.eval, List.any_append] using hx)).1⟩
      ⟨c', hc', fun l hl => List.mem_append_left D (hs l hl)⟩)
    hnt (fun x hx ht => Bool.noConfusion ((himp x hx).symm.trans ht)) (by simpa using hwid)

private theorem exists_subclause_of_two_trees {ψ : CNF V} {W : ℕ}
    (T₁ T₂ : DecisionTree V Bool) {ls : List (Clause V)} (hpf : ψ.IsProof ls)
    (hW : ∀ c ∈ ls, c.width ≤ W) (D : Clause V)
    (hcov₁ : ∀ C ∈ dtFalseClauses T₁, ClauseCov ls C)
    (hcov₂ : ∀ C ∈ dtFalseClauses T₂, ClauseCov ls C)
    (hnt : ∃ x : V → Bool, D.eval x = false)
    (himp : ∀ x : V → Bool, D.eval x = false → T₁.eval x = true → T₂.eval x = false)
    (hwid : D.width + T₁.depth + T₂.depth ≤ W) :
    WidthExt ψ W ls D :=
  exists_subclause_of_tree_gen (P := fun x => T₂.eval x = false) (B := T₂.depth)
    (fun ls₀ E hpf₀ hW₀ hnt₀ himp₀ hwid₀ =>
      let ⟨ls', hpf', hsub', hW', c', hc', hsubc⟩ :=
        exists_subclause_of_tree T₂ (hpf.append hpf₀)
          (fun c hc => (List.mem_append.1 hc).elim (hW c) (hW₀ c)) E
          (fun C hC => (hcov₂ C hC).mono fun _ => List.mem_append_left ls₀) hnt₀ himp₀ hwid₀
      ⟨ls', hpf', fun c hc => hsub' c (List.mem_append_right ls hc), hW', c', hc', hsubc⟩)
    T₁ hpf hW D
    (fun C hC ⟨x, hx⟩ =>
      let ⟨c', hc', hs⟩ := hcov₁ C hC
        ⟨x, (Bool.or_eq_false_iff.1 (by simpa only [Clause.eval, List.any_append] using hx)).1⟩
      ⟨c', hc', fun l hl => List.mem_append_left D (hs l hl)⟩)
    hnt himp hwid

private theorem extend_proof_two_premise {ψ : CNF V} {W h : ℕ}
    {ls_res : List (Clause V)} (hres_pf : ψ.IsProof ls_res) (hres_W : ∀ c ∈ ls_res, c.width ≤ W)
    {T₁ T₂ TF : DecisionTree V Bool} (hT₁d : T₁.depth ≤ h) (hT₂d : T₂.depth ≤ h)
    (hTFd : TF.depth ≤ h) (hW3 : 3 * h ≤ W)
    (hcov₁ : ∀ C ∈ dtFalseClauses T₁, ClauseCov ls_res C)
    (hcov₂ : ∀ C ∈ dtFalseClauses T₂, ClauseCov ls_res C)
    (hsem : ∀ x, T₁.eval x = true → T₂.eval x = true → TF.eval x = true) :
    ∃ ls_new, ψ.IsProof ls_new ∧ (∀ c ∈ ls_res, c ∈ ls_new) ∧ (∀ c ∈ ls_new, c.width ≤ W) ∧
      ∀ C ∈ dtFalseClauses TF, ClauseCov ls_new C := by
  suffices ∀ Cs, (∀ C ∈ Cs, C ∈ dtFalseClauses TF) →
      ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls_res, c ∈ ls') ∧ (∀ c ∈ ls', c.width ≤ W) ∧
        ∀ C ∈ Cs, ClauseCov ls' C from this _ fun _ h => h
  intro Cs
  induction Cs with
  | nil => exact fun _ => ⟨ls_res, hres_pf, fun _ h => h, hres_W, by simp⟩
  | cons C Cs ih =>
    intro hCs
    obtain ⟨ls₁', hpf₁', hsub₁', hW₁', hcovCs⟩ := ih fun D hD => hCs D (.tail _ hD)
    if hnt : ∃ x, C.eval x = false then
      obtain ⟨ls₂', hpf₂', hsub₂', hW₂', c', hc', hsubc⟩ :=
        exists_subclause_of_two_trees T₁ T₂ hpf₁' hW₁' C
          (fun D hD => (hcov₁ D hD).mono hsub₁') (fun D hD => (hcov₂ D hD).mono hsub₁')
          hnt (fun x hx e₁ => Bool.eq_false_iff.2 fun e₂ =>
            have hf := eval_eq_false_of_mem_dtFalseClauses (hCs C (.head _)) hx
            Bool.noConfusion (hf.symm.trans (hsem x e₁ e₂)))
          (by grind [dtFalseClauses_width_le (hCs C (.head _))])
      exact ⟨ls₂', hpf₂', fun c hc => hsub₂' c (hsub₁' c hc), hW₂',
        List.forall_mem_cons.2 ⟨fun _ => ⟨c', hc', hsubc⟩, fun D hD => (hcovCs D hD).mono hsub₂'⟩⟩
    else exact ⟨ls₁', hpf₁', hsub₁', hW₁', List.forall_mem_cons.2 ⟨(absurd · hnt), hcovCs⟩⟩

omit [DecidableEq V] in
private theorem bottleneck_axiom_unsat {ρ : BitString.PartialAssignment V} {c C : Clause V}
    {T : DecisionTree V Bool}
    (hTc : T.Computes fun x => DNF.eval (ρ.fill x) (c.map fun l => [l]))
    (hC : C ∈ dtFalseClauses T) (hnt : ∃ x, C.eval x = false) :
    ∀ l ∈ c.filter fun l => decide (ρ l.1 = none), l ∈ C := fun ⟨v, b⟩ hl => by
  obtain ⟨hlc, hlfree⟩ := List.mem_filter.1 hl
  have hcontra (y : V → Bool) (hyC : C.eval y = false) (hyl : y v = b) : False :=
    have hf := (DNF.eval_map_singleton _ _).symm.trans
      ((hTc y).symm.trans (eval_eq_false_of_mem_dtFalseClauses hC hyC))
    Bool.noConfusion <| hf.symm.trans <| (Clause.eval_eq_true_iff _ c).2
      ⟨(v, b), hlc, by simp [PartialAssignment.fill_of_eq_none (of_decide_eq_true hlfree), hyl]⟩
  by_contra hlnotC
  obtain ⟨x, hx⟩ := hnt
  if hneg : (v, !b) ∈ C then
    exact hcontra x hx
      (eq_of_literal_eval_not_false (literal_eval_false_of_mem_clause_false hneg hx))
  else
    obtain ⟨y, hy⟩ := exists_eval_false_cons_of_notMem (v := v) (b := !b) ⟨x, hx⟩
      (by cases b <;> assumption) (by cases b <;> assumption)
    obtain ⟨hy1, hy2⟩ := Bool.or_eq_false_iff.1 (Clause.eval_cons y (v, !b) C ▸ hy)
    exact hcontra y hy2 (eq_of_literal_eval_not_false hy1)

private theorem bottleneck_extend_step {ψ : CNF V} {W h : ℕ} {ρ : BitString.PartialAssignment V}
    {ls₁ : List (DNF V)} {ls_res : List (Clause V)} {G₁ G₂ F : DNF V} {TF : DecisionTree V Bool}
    (hres_pf : ψ.IsProof ls_res) (hres_W : ∀ c ∈ ls_res, c.width ≤ W)
    (hcov_prev : ∀ G ∈ ls₁, TreeCov h ρ ls_res G)
    (hcov₁ : TreeCov h ρ ls_res G₁) (hcov₂ : TreeCov h ρ ls_res G₂)
    (hTFd : TF.depth ≤ h) (hTFc : TF.Computes fun x => F.eval (ρ.fill x)) (hW3 : 3 * h ≤ W)
    (hsem : ∀ σ, G₁.eval σ = true → G₂.eval σ = true → F.eval σ = true) :
    ∃ ls_new : List (Clause V), ψ.IsProof ls_new ∧ (∀ c ∈ ls_new, c.width ≤ W) ∧
      ∀ G ∈ F :: ls₁, TreeCov h ρ ls_new G := by
  obtain ⟨T₁, hT₁d, hT₁c, hc₁⟩ := hcov₁
  obtain ⟨T₂, hT₂d, hT₂c, hc₂⟩ := hcov₂
  obtain ⟨ls_new, hnew_pf, hsub_new, hnew_W, hcovF⟩ :=
    extend_proof_two_premise hres_pf hres_W hT₁d hT₂d hTFd hW3 hc₁ hc₂ fun x e₁ e₂ =>
      (hTFc x).trans (hsem _ ((hT₁c x).symm.trans e₁) ((hT₂c x).symm.trans e₂))
  exact ⟨ls_new, hnew_pf, hnew_W,
    List.forall_mem_cons.2 ⟨⟨TF, hTFd, hTFc, hcovF⟩, fun G hG => (hcov_prev G hG).mono hsub_new⟩⟩

private theorem bottleneck_axiom_step {φ : CNF V} {h w : ℕ} {ρ : BitString.PartialAssignment V}
    {ls₁ : List (DNF V)} {c : Clause V} {ls_res : List (Clause V)}
    (hc : c ∈ φ) (hw : ∀ d ∈ φ.restrictBy ρ, d.width ≤ w)
    (hres_pf : (φ.restrictBy ρ).IsProof ls_res)
    (hres_W : ∀ d ∈ ls_res, d.width ≤ max w (3 * h))
    (hcov_prev : ∀ G ∈ ls₁, TreeCov h ρ ls_res G)
    {T : DecisionTree V Bool} (hTd : T.depth ≤ h)
    (hTc : T.Computes fun x => DNF.eval (ρ.fill x) (c.map fun l => [l])) :
    ∃ ls_new : List (Clause V), (φ.restrictBy ρ).IsProof ls_new ∧
      (∀ d ∈ ls_new, d.width ≤ max w (3 * h)) ∧
      ∀ F ∈ (c.map fun l => [l]) :: ls₁, TreeCov h ρ ls_new F := by
  by_cases hsat : ∀ l ∈ c, ρ l.1 ≠ some l.2
  · have hc_ρ_mem : (c.filter fun l => decide (ρ l.1 = none)) ∈ φ.restrictBy ρ :=
      CNF.mem_restrictBy.2 ⟨c, hc, hsat, rfl⟩
    exact ⟨_, hres_pf.mem hc_ρ_mem,
      List.forall_mem_cons.2 ⟨(hw _ hc_ρ_mem).trans (le_max_left _ _), hres_W⟩,
      List.forall_mem_cons.2 ⟨⟨T, hTd, hTc, fun _ hC hnt =>
          ⟨_, .head _, bottleneck_axiom_unsat hTc hC hnt⟩⟩,
        fun F hF => (hcov_prev F hF).mono fun _ => .tail _⟩⟩
  · push Not at hsat
    obtain ⟨l, hlc, hρl⟩ := hsat
    exact ⟨ls_res, hres_pf, hres_W, List.forall_mem_cons.2 ⟨TreeCov.of_eval_true hTd hTc fun x =>
      (DNF.eval_map_singleton _ _).trans <| (Clause.eval_eq_true_iff _ c).2
        ⟨l, hlc, by simp [BitString.PartialAssignment.fill_of_eq_some hρl]⟩, hcov_prev⟩⟩

private theorem bottleneck_build {k h w : ℕ} {φ : CNF V} {ρ : BitString.PartialAssignment V}
    (hw : ∀ c ∈ φ.restrictBy ρ, c.width ≤ w) :
    ∀ {ls₀ : List (DNF V)}, ResK.IsProof k φ ls₀ →
      (∀ F ∈ ls₀, ∃ T : DecisionTree V Bool,
        T.depth ≤ h ∧ T.Computes (fun x => F.eval (ρ.fill x))) →
      ∃ ls_res : List (Clause V), (φ.restrictBy ρ).IsProof ls_res ∧
        (∀ c ∈ ls_res, c.width ≤ max w (3 * h)) ∧
        ∀ F ∈ ls₀, TreeCov h ρ ls_res F := by
  intro ls₀ hpf₀
  induction hpf₀
  · exact fun _ => ⟨[], .nil, by simp, by simp⟩
  all_goals
    intro hdt₁
    obtain ⟨ls_res, hpf, hW, hcov⟩ := ‹∀ _, _› fun G hG => hdt₁ G (.tail _ hG)
    obtain ⟨T, hTd, hTc⟩ := hdt₁ _ (.head _)
  · exact bottleneck_axiom_step ‹_ ∈ φ› hw hpf hW hcov hTd hTc
  · exact ⟨ls_res, hpf, hW,
      List.forall_mem_cons.2 ⟨TreeCov.of_eval_true hTd hTc fun _ => DNF.eval_taut _ _, hcov⟩⟩
  · rename_i hA hsub _ _
    exact bottleneck_extend_step hpf hW hcov (hcov _ hA) (hcov _ hA) hTd hTc (le_max_right _ _)
      fun _ e _ => DNF.eval_weaken_true hsub e
  · rename_i h₁ h₂ _ _
    exact bottleneck_extend_step hpf hW hcov (hcov _ h₁) (hcov _ h₂) hTd hTc (le_max_right _ _)
      fun _ => DNF.eval_andIntro_true
  · rename_i h₁ h₂ _
    exact bottleneck_extend_step hpf hW hcov (hcov _ h₁) (hcov _ h₂) hTd hTc (le_max_right _ _)
      fun _ => DNF.eval_cut_true

/-- **Decision-tree-to-narrow-resolution bottleneck** (after
[SegerlindBussImpagliazzo2004, Section 5, Theorem 5.1]): if every line `F` in a `Res(k)` refutation
of `φ` has an ordinary Boolean decision tree of depth at most `h` computing `x ↦ F.eval (ρ.fill x)`,
and every clause of `φ.restrictBy ρ` has width at most `w`, then `φ.restrictBy ρ` has a canonical
resolution refutation of width at most `max w (3 * h)` (independent of `k`, strengthening the
`k * h` bound from strong-representation height in [SegerlindBussImpagliazzo2004, Theorem 5.1]
whenever `k ≥ 3`). -/
theorem ResK.exists_refutableInWidth_restrictBy_of_decisionTree
    {k h w : ℕ} {φ : CNF V} {ls : List (DNF V)} {ρ : BitString.PartialAssignment V}
    (hpf : ResK.IsProof k φ ls) (hbot : [] ∈ ls)
    (hw : ∀ c ∈ φ.restrictBy ρ, c.width ≤ w)
    (hdt : ∀ F ∈ ls, ∃ T : DecisionTree V Bool,
      T.depth ≤ h ∧ T.Computes (fun x => F.eval (ρ.fill x))) :
    (φ.restrictBy ρ).RefutableInWidth (max w (3 * h)) := by
  classical
  obtain ⟨ls_res, hres_pf, hres_W, hcov⟩ := bottleneck_build hw hpf hdt
  obtain ⟨Tbot, hTd, hTc, hcovBot⟩ := hcov [] hbot
  obtain ⟨ls_final, hfinal_pf, _, hfinal_W, c', hc', hsubc⟩ :=
    exists_subclause_of_tree Tbot hres_pf hres_W [] hcovBot ⟨fun _ => false, rfl⟩
      (fun x _ => by simpa using hTc x) (by simp only [Clause.width_nil, zero_add]; omega)
  exact ⟨ls_final, hfinal_pf,
    (List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hsubc l hl) ▸ hc', hfinal_W⟩

end Bottleneck

/-! ### Part 4: Tree-like `Res(k)` and exponential lower bound on weak `PHP^m_n` -/

namespace ResK

/-- A **tree-like `Res(k)` derivation** of a `k`-DNF `F` from `φ`. -/
inductive TreeDerivation (k : ℕ) (φ : CNF V) : DNF V → Type _
  /-- Axiom leaf `c ∈ φ`. -/
  | axiom_ {c : Clause V} (hc : c ∈ φ) (hax : DNF.termWidth (c.map fun l => [l]) ≤ k) :
      TreeDerivation k φ (c.map fun l => [l])
  /-- Excluded-middle tautology leaf `v ∨ ¬v` (`[[(v, true)], [(v, false)]]`, valid whenever
  `1 ≤ k`). -/
  | taut (v : V) (hk : 1 ≤ k) :
      TreeDerivation k φ [[(v, true)], [(v, false)]]
  /-- Subterm and DNF weakening step (covering DNF weakening and `∧`-elimination). -/
  | weaken {A F : DNF V} (d : TreeDerivation k φ A)
      (hsub : ∀ t ∈ A, ∃ t' ∈ F, ∀ l ∈ t', l ∈ t)
      (hF : DNF.termWidth F ≤ k) :
      TreeDerivation k φ F
  /-- Conjunction introduction step. -/
  | andIntro {t₁ t₂ : Term V} {A B : DNF V} (d₁ : TreeDerivation k φ (t₁ :: A))
      (d₂ : TreeDerivation k φ (t₂ :: B)) (hlen : (t₁ ++ t₂).toFinset.card ≤ k) :
      TreeDerivation k φ ((t₁ ++ t₂) :: (A ++ B))
  /-- Cut step. -/
  | cut {t : Term V} {A B : DNF V} (d₁ : TreeDerivation k φ (t :: A))
      (d₂ : TreeDerivation k φ (t.negate.map (fun l => [l]) ++ B)) :
      TreeDerivation k φ (A ++ B)

/-- The number of axiom/tautology leaves in a tree-like `Res(k)` derivation. -/
@[expose] def TreeDerivation.leafCount {k : ℕ} {φ : CNF V} :
    {F : DNF V} → TreeDerivation k φ F → ℕ
  | _, .axiom_ _ _ => 1
  | _, .taut _ _ => 1
  | _, .weaken d _ _ => d.leafCount
  | _, .andIntro d₁ d₂ _ => d₁.leafCount + d₂.leafCount
  | _, .cut d₁ d₂ => d₁.leafCount + d₂.leafCount

private theorem TreeDerivation.extend_isProof {k : ℕ} {φ : CNF V} {F : DNF V}
    (d : TreeDerivation k φ F) :
    ∀ {ls₀ : List (DNF V)}, IsProof k φ ls₀ →
      ∃ ls₁, IsProof k φ ls₁ ∧ F ∈ ls₁ ∧ ∀ G ∈ ls₀, G ∈ ls₁ := by
  induction d
  · exact fun h₀ => ⟨_, h₀.axiom_ ‹_› ‹_›, .head _, fun _ => .tail _⟩
  · exact fun h₀ => ⟨_, h₀.taut ‹_› ‹_›, .head _, fun _ => .tail _⟩
  · rename_i hsub hF ih
    exact fun h₀ =>
      let ⟨_, h₁, hA, hm⟩ := ih h₀
      ⟨_, h₁.weaken hA hsub hF, .head _, fun _ h => .tail _ (hm _ h)⟩
  all_goals
    rename_i ih₁ ih₂
    intro _ h₀
    obtain ⟨_, h₁, hm₁, hm₁'⟩ := ih₁ h₀
    obtain ⟨_, h₂, hm₂, hm₂'⟩ := ih₂ h₁
  · exact ⟨_, h₂.andIntro (hm₂' _ hm₁) hm₂ ‹_›, .head _, fun _ h => .tail _ (hm₂' _ (hm₁' _ h))⟩
  · exact ⟨_, h₂.cut (hm₂' _ hm₁) hm₂, .head _, fun _ h => .tail _ (hm₂' _ (hm₁' _ h))⟩

/-- Every tree-like `Res(k)` derivation embeds into a DAG-like `Res(k)` proof. -/
theorem TreeDerivation.exists_isProof {k : ℕ} {φ : CNF V} {F : DNF V}
    (d : TreeDerivation k φ F) : ∃ ls, IsProof k φ ls ∧ F ∈ ls :=
  let ⟨ls, hls, hF, _⟩ := d.extend_isProof .nil
  ⟨ls, hls, hF⟩

/-- Every tree-like `Res(k)` derivation has at least one leaf. -/
theorem TreeDerivation.one_le_leafCount {k : ℕ} {φ : CNF V} {F : DNF V}
    (d : TreeDerivation k φ F) : 1 ≤ d.leafCount := by
  induction d with
  | axiom_ _ _ | taut _ _ => exact le_rfl
  | weaken _ _ _ ih => exact ih
  | andIntro _ _ _ ih₁ _ | cut _ _ ih₁ _ => exact ih₁.trans (Nat.le_add_right _ _)

/-- Every derived `k`-DNF in a tree-like `Res(k)` derivation has term width at most `k`. -/
theorem TreeDerivation.termWidth_le {k : ℕ} {φ : CNF V} {F : DNF V}
    (d : TreeDerivation k φ F) : DNF.termWidth F ≤ k :=
  let ⟨_, h, hF⟩ := d.exists_isProof
  h.termWidth_le F hF

/-- Soundness of tree-like `Res(k)` derivations. -/
theorem TreeDerivation.sound {k : ℕ} {φ : CNF V} {F : DNF V} (d : TreeDerivation k φ F)
    {σ : V → Bool} (hσ : φ.eval σ = true) : F.eval σ = true :=
  let ⟨_, h, hF⟩ := d.exists_isProof
  h.sound hσ F hF

/-! #### Asymmetric Prover–Delayer lower bound on weak `PHP^m_n` (`∀ m, n`) -/

section WeakPHP

open PHP

private def matchingAssign {m n : ℕ} (M : PartialMatching (bipartiteGraph m n)) :
    Fin m × Fin n → Bool :=
  fun p => decide (M.toFun (toLex (Sum.inl p.1)) = some (toLex (Sum.inr p.2)))

private def AllFullExtFalsify {m n : ℕ} (ρ : PartialMatching (bipartiteGraph m n))
    (F : DNF (Fin m × Fin n)) : Prop :=
  ∀ M : PartialMatching (bipartiteGraph m n), M.Extends ρ → M.size = n →
    F.eval (matchingAssign M) = false

private theorem exists_full_extension {m n : ℕ} (hnm : n ≤ m)
    (ρ : PartialMatching (bipartiteGraph m n)) :
    ∃ M : PartialMatching (bipartiteGraph m n), M.Extends ρ ∧ M.size = n := by
  obtain ⟨M, hM⟩ := PartialMatching.bipartite_extensions_nonempty hnm ρ (Nat.zero_le _)
  exact ⟨M, by simpa using PartialMatching.mem_extensions_iff.1 hM⟩

private theorem exists_ext_force_pair {m n : ℕ} (ρ M : PartialMatching (bipartiteGraph m n))
    (hMext : M.Extends ρ) {i : Fin m} {j : Fin n}
    (hMij : M.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j))) :
    ∃ ρ' : PartialMatching (bipartiteGraph m n), ρ'.Extends ρ ∧ M.Extends ρ' ∧
      ρ'.size ≤ ρ.size + 1 ∧ ρ'.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j)) := by
  by_cases hρi : ρ.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j))
  · exact ⟨ρ, .refl ρ, hMext, Nat.le_succ _, hρi⟩
  · have hi_none := hMext.toFun_eq_none_of_ne hMij hρi
    have hj_none :=
      (PartialMatching.Consistent.of_extends hMext (.refl M)).toFun_partner_none hMij hi_none
    exact ⟨ρ.insertEdge _ _ (M.adj hMij) hi_none hj_none,
      PartialMatching.extends_insertEdge _ hi_none hj_none,
      hMext.of_insertEdge_eq _ hi_none hj_none hMij,
      (PartialMatching.size_insertEdge ρ _ hi_none hj_none).le,
      PartialMatching.insertEdge_toFun_left ρ _ hi_none hj_none⟩

private theorem exists_ext_force_lit_true {m n : ℕ} (ρ M : PartialMatching (bipartiteGraph m n))
    (hMext : M.Extends ρ) (hMsz : M.size = n) (l : Literal (Fin m × Fin n))
    (hl : Literal.eval (matchingAssign M) l = true) :
    ∃ ρ' : PartialMatching (bipartiteGraph m n), ρ'.Extends ρ ∧ M.Extends ρ' ∧
      ρ'.size ≤ ρ.size + 1 ∧
      ∀ M' : PartialMatching (bipartiteGraph m n), M'.Extends ρ' → M'.size = n →
        Literal.eval (matchingAssign M') l = true := by
  rcases l with ⟨⟨i, j⟩, _ | _⟩
  · have hMne : M.toFun (toLex (Sum.inl i)) ≠ some (toLex (Sum.inr j)) := by
      simpa [Literal.eval, matchingAssign] using hl
    obtain ⟨u, hMu⟩ := Option.ne_none_iff_exists'.1
      fun (hnone : M.toFun (toLex (Sum.inr j)) = none) => by
      have := M.card_freeRight_add_size
      exact absurd (Finset.card_pos.2 ⟨j, PartialMatching.mem_freeRight_iff.2 hnone⟩) (by omega)
    obtain ⟨i', rfl⟩ := bipartiteGraph_adj_inr_iff.1 (M.adj hMu)
    obtain ⟨ρ', h1, h2, hsz, hρ'⟩ := exists_ext_force_pair ρ M hMext (M.symm hMu)
    exact ⟨ρ', h1, h2, hsz, fun M' hM' _ => by
      have hne : M'.toFun (toLex (Sum.inl i)) ≠ some (toLex (Sum.inr j)) := fun h =>
        hMne ((Sum.inl.inj (toLex.injective (M'.inj (hM' _ _ hρ') h))) ▸ M.symm hMu)
      simp [Literal.eval, matchingAssign, hne]⟩
  · obtain ⟨ρ', h1, h2, hsz, hρ'⟩ := exists_ext_force_pair ρ M hMext
      (by simpa [Literal.eval, matchingAssign] using hl)
    exact ⟨ρ', h1, h2, hsz, fun M' hM' _ => by simp [Literal.eval, matchingAssign, hM' _ _ hρ']⟩

private theorem exists_ext_force_term_true {m n : ℕ} (ρ M : PartialMatching (bipartiteGraph m n))
    (hMext : M.Extends ρ) (hMsz : M.size = n) (t : Term (Fin m × Fin n))
    (ht : t.eval (matchingAssign M) = true) :
    ∃ ρ₁ : PartialMatching (bipartiteGraph m n), ρ₁.Extends ρ ∧ M.Extends ρ₁ ∧
      ρ₁.size ≤ ρ.size + t.length ∧
      ∀ M' : PartialMatching (bipartiteGraph m n), M'.Extends ρ₁ → M'.size = n →
        t.eval (matchingAssign M') = true := by
  induction t generalizing ρ with
  | nil => exact ⟨ρ, .refl ρ, hMext, by simp, fun _ _ _ => rfl⟩
  | cons l t ih =>
    simp only [Term.eval_cons, Bool.and_eq_true] at ht
    obtain ⟨ρ', hρ', hM', _, hl⟩ := exists_ext_force_lit_true ρ M hMext hMsz l ht.1
    obtain ⟨ρ₁, hρ₁, hM₁, _, ht'⟩ := ih ρ' hM' ht.2
    exact ⟨ρ₁, hρ₁.trans hρ', hM₁, by simp only [List.length_cons]; omega, fun M' hM' hsz => by
      simp [Term.eval_cons, hl M' (hM'.trans hρ₁) hsz, ht' M' hM' hsz]⟩

private theorem exists_ext_force_lit_false {m n : ℕ} {ρ : PartialMatching (bipartiteGraph m n)}
    {l : Literal (Fin m × Fin n)}
    (hnot : ∃ M : PartialMatching (bipartiteGraph m n), M.Extends ρ ∧ M.size = n ∧
      Literal.eval (matchingAssign M) l = false) :
    ∃ ρ₂ : PartialMatching (bipartiteGraph m n), ρ₂.Extends ρ ∧ ρ₂.size ≤ ρ.size + 1 ∧
      ∀ M' : PartialMatching (bipartiteGraph m n), M'.Extends ρ₂ → M'.size = n →
        Literal.eval (matchingAssign M') l = false := by
  obtain ⟨M, hMext, hMsz, hMf⟩ := hnot
  obtain ⟨ρ₂, h1, _, hsz, htrue⟩ := exists_ext_force_lit_true ρ M hMext hMsz l.negate
    (by rw [Literal.eval_negate, hMf]; rfl)
  exact ⟨ρ₂, h1, hsz, fun M' hM' hsz' => by
    rw [← Bool.not_eq_true', ← Literal.eval_negate]
    exact htrue M' hM' hsz'⟩

private theorem egm_bernoulli_step {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ k + (k : ℝ) / (k + 1 : ℝ) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbase : (k : ℝ) / (k + 1 : ℝ) = 1 + -(1 / ((k : ℝ) + 1)) := by
    rw [← sub_eq_add_neg, one_sub_div hk1.ne', add_sub_cancel_right]
  have hge : (-2 : ℝ) ≤ -(1 / ((k : ℝ) + 1)) := by
    linarith [(div_le_one hk1).2 (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)]
  linarith [hbase ▸ one_add_mul_le_pow hge k,
    (by ring : (k : ℝ) * -(1 / ((k : ℝ) + 1)) + (k : ℝ) / ((k : ℝ) + 1) = 0)]

private theorem egm_combine_bernoulli {k r r₁ r₂ : ℕ} (hk : 1 ≤ k) (_hr : 1 ≤ r)
    (hr₁ : r - k ≤ r₁) (hr₂ : r - 1 ≤ r₂) {a b : ℝ}
    (ha : (((k : ℝ) + 1) / (k : ℝ)) ^ r₂ ≤ a)
    (hb : (((k : ℝ) + 1) / (k : ℝ)) ^ r₁ ≤ b) :
    (((k : ℝ) + 1) / (k : ℝ)) ^ r ≤ a + b := by
  set q : ℝ := ((k : ℝ) + 1) / (k : ℝ)
  have hq_ge : (1 : ℝ) ≤ q := (one_le_div (by exact_mod_cast hk)).2 (by linarith)
  have hstep (m r' : ℕ) (hm : r - m ≤ r') : q⁻¹ ^ m * q ^ r ≤ q ^ r' := by
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ hq_ge (by omega)
  have hsum := mul_le_mul_of_nonneg_right (egm_bernoulli_step hk) (by positivity : (0 : ℝ) ≤ q ^ r)
  rw [show (k : ℝ) / ((k : ℝ) + 1) = q⁻¹ by simp [q], one_mul, add_mul] at hsum
  linarith [show q⁻¹ * q ^ r ≤ q ^ r₂ by simpa only [pow_one] using hstep 1 r₂ hr₂, hstep k r₁ hr₁]

private theorem egm_split_term {k m n : ℕ} (hk : 1 ≤ k)
    (ρ : PartialMatching (bipartiteGraph m n))
    (t : Term (Fin m × Fin n)) (ht_le : t.toFinset.card ≤ k) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h_false : ∀ ρ' : PartialMatching (bipartiteGraph m n), ρ'.Extends ρ →
      (∀ M : PartialMatching (bipartiteGraph m n), M.Extends ρ' → M.size = n →
        t.eval (matchingAssign M) = false) →
      (((k : ℝ) + 1) / (k : ℝ)) ^ (n - k - ρ'.size) ≤ (a : ℝ))
    (h_true : ∀ ρ' : PartialMatching (bipartiteGraph m n), ρ'.Extends ρ →
      (∀ M : PartialMatching (bipartiteGraph m n), M.Extends ρ' → M.size = n →
        t.eval (matchingAssign M) = true) →
      (((k : ℝ) + 1) / (k : ℝ)) ^ (n - k - ρ'.size) ≤ (b : ℝ)) :
    (((k : ℝ) + 1) / (k : ℝ)) ^ (n - k - ρ.size) ≤ ((a + b : ℕ) : ℝ) := by
  by_cases hbig : n - k ≤ ρ.size
  · rw [Nat.sub_eq_zero_of_le hbig, pow_zero]
    exact_mod_cast (by omega : 1 ≤ a + b)
  by_cases hall : ∀ M : PartialMatching (bipartiteGraph m n), M.Extends ρ → M.size = n →
      t.eval (matchingAssign M) = false
  · exact (h_false ρ (.refl ρ) hall).trans (by exact_mod_cast Nat.le_add_right a b)
  push Not at hall
  obtain ⟨M_t, hMt_ext, hMt_sz, hMt_true⟩ := hall
  obtain ⟨ρ₁, h1, _, hs1, ht1⟩ := exists_ext_force_term_true ρ M_t hMt_ext hMt_sz t.dedup
    (by rw [Term.eval_dedup]; exact Bool.eq_true_of_not_eq_false hMt_true)
  rw [← List.card_toFinset] at hs1
  by_cases hall_true : ∀ l ∈ t, ∀ M : PartialMatching (bipartiteGraph m n),
      M.Extends ρ → M.size = n → Literal.eval (matchingAssign M) l = true
  · exact (h_true ρ (.refl ρ) fun M hM hMsz =>
      (Term.eval_eq_true_iff _ _).2 fun l hl => beq_iff_eq.1 (hall_true l hl M hM hMsz)).trans
      (by exact_mod_cast Nat.le_add_left b a)
  push Not at hall_true
  obtain ⟨l, hl, M_f, hMf_ext, hMf_sz, hMf_ne⟩ := hall_true
  obtain ⟨ρ₂, hρ₂_ext, hρ₂_sz, hρ₂_false⟩ :=
    exists_ext_force_lit_false ⟨M_f, hMf_ext, hMf_sz, Bool.eq_false_iff.2 hMf_ne⟩
  push_cast
  exact egm_combine_bernoulli hk (by omega) (by omega) (by omega)
    (h_false ρ₂ hρ₂_ext fun M hM hMsz => Bool.eq_false_iff.2 fun htt => by
      grind [Literal.eval, hρ₂_false M hM hMsz, (Term.eval_eq_true_iff _ _).1 htt l hl])
    (h_true ρ₁ h1 fun M' hM' hM'sz => (Term.eval_dedup _ _).symm.trans (ht1 M' hM' hM'sz))

private theorem egm_axiom_contradiction {k m n : ℕ} (hk : 1 ≤ k) (hnm : n < m)
    {c : Clause (Fin m × Fin n)} (hc : c ∈ CNF.pigeonhole m n)
    {ρ : PartialMatching (bipartiteGraph m n)} (hsmall : ¬ n - k ≤ ρ.size)
    (hF : AllFullExtFalsify ρ (c.map fun l => [l])) : False := by
  rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
  · have done {M : PartialMatching (bipartiteGraph m n)} {j : Fin n} (hMext : M.Extends ρ)
        (hsz : M.size = n) (hij : M.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j))) : False :=
      Bool.noConfusion <| (DNF.eval_map_singleton _ _ ▸ hF M hMext hsz).symm.trans <|
        (CNF.eval_pigeonClause (matchingAssign M) i).2 ⟨j, by simp [matchingAssign, hij]⟩
    cases hi : ρ.toFun (toLex (Sum.inl i)) with
    | some v =>
      obtain ⟨j, rfl⟩ := bipartiteGraph_adj_inl_iff.1 (ρ.adj hi)
      obtain ⟨M, hMext, hMsz⟩ := exists_full_extension hnm.le ρ
      exact done hMext hMsz (hMext _ _ hi)
    | none =>
      have hpos : 0 < ρ.freeRight.card := by
        have := ρ.card_freeRight_add_size
        omega
      obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
      have hjf := PartialMatching.mem_freeRight_iff.1 hj
      obtain ⟨M, hMext, hMsz⟩ := exists_full_extension hnm.le
        (ρ.insertEdge _ _ (bipartiteGraph_adj_inl_inr i j) hi hjf)
      exact done (hMext.trans (PartialMatching.extends_insertEdge _ hi hjf)) hMsz
        (hMext _ _ (PartialMatching.insertEdge_toFun_left ρ _ hi hjf))
  · obtain ⟨M, h1, h2⟩ := exists_full_extension hnm.le ρ
    refine Bool.noConfusion ((DNF.eval_map_singleton _ _ ▸ hF M h1 h2).symm.trans (?_ : _ = true))
    rw [CNF.eval_holeClause]
    exact if h1 : M.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j)) then
      .inr (decide_eq_false_iff_not.2 fun h => hii'.ne (Sum.inl.inj (toLex.injective (M.inj h1 h))))
    else .inl (decide_eq_false_iff_not.2 h1)

private theorem egm_potential_le_leafCount {k m n : ℕ} (hk : 1 ≤ k) (hnm : n < m)
    {F : DNF (Fin m × Fin n)} (d : TreeDerivation k (CNF.pigeonhole m n) F) :
    ∀ (ρ : PartialMatching (bipartiteGraph m n)), AllFullExtFalsify ρ F →
      (((k : ℝ) + 1) / (k : ℝ)) ^ (n - k - ρ.size) ≤ (d.leafCount : ℝ) := by
  induction d with
  | @axiom_ c hc _ =>
    exact fun ρ hF => if hbig : n - k ≤ ρ.size then
      by simp [Nat.sub_eq_zero_of_le hbig, TreeDerivation.leafCount]
    else (egm_axiom_contradiction hk hnm hc hbig hF).elim
  | taut _ _ =>
    exact fun ρ hF => let ⟨M, h1, h2⟩ := exists_full_extension hnm.le ρ
      Bool.noConfusion ((hF M h1 h2).symm.trans (DNF.eval_taut _ _))
  | weaken _ hsub _ ih =>
    exact fun ρ hF => ih ρ fun M hM hsz => Bool.eq_false_iff.2 fun hAt =>
      Bool.noConfusion ((hF M hM hsz).symm.trans (DNF.eval_weaken_true hsub hAt))
  | @andIntro t₁ t₂ A B d₁ d₂ hlen ih₁ ih₂ =>
    exact fun ρ hF => egm_split_term hk ρ t₁
      ((Finset.card_le_card fun _ h =>
        List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 h))).trans hlen)
      d₁.one_le_leafCount d₂.one_le_leafCount
      (fun ρ' hρ' hf => ih₁ ρ' fun M hM hsz => by
        grind [DNF.eval_cons, DNF.eval_append, hF M (hM.trans hρ') hsz, hf M hM hsz])
      (fun ρ' hr ht => ih₂ ρ' fun M hM hs => by
        grind [DNF.eval_cons, DNF.eval_append, Term.eval_append, hF M (hM.trans hr) hs, ht M hM hs])
  | @cut t A B d₁ d₂ ih₁ ih₂ =>
    exact fun ρ hF => egm_split_term hk ρ t (max_le_iff.1 d₁.termWidth_le).1
      d₁.one_le_leafCount d₂.one_le_leafCount
      (fun ρ' hρ' hf => ih₁ ρ' fun M hM hsz => by
        grind [DNF.eval_cons, DNF.eval_append, hF M (hM.trans hρ') hsz, hf M hM hsz])
      (fun ρ' hρ' ht => ih₂ ρ' fun M hM hsz => by
        grind [DNF.eval_append, DNF.eval_map_singleton, Term.eval_negate,
          hF M (hM.trans hρ') hsz, ht M hM hsz])

private theorem no_zero_treeDerivation_pigeonhole {m n : ℕ} (hn : 1 ≤ n)
    {F : DNF (Fin m × Fin n)} (d : TreeDerivation 0 (CNF.pigeonhole m n) F) : False := by
  induction d with
  | @axiom_ c hc hax =>
    have ⟨l, hl⟩ : ∃ l, l ∈ c := by
      rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, _, rfl⟩
      · exact ⟨((i, ⟨0, hn⟩), true), List.mem_map.2 ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩⟩
      · exact ⟨_, .head _⟩
    simpa using DNF.termWidth_le_iff.1 hax [l] (List.mem_map.2 ⟨l, hl, rfl⟩)
  | taut _ hk => omega
  | weaken _ _ _ ih | andIntro _ _ _ ih _ | cut _ _ ih _ => exact ih

/-- **Exponential tree-like `Res(k)` lower bound on arbitrary weak `PHP^m_n`** (cf.
[EstebanGalesiMessner2004]): for every `k ≥ 1` and all `m, n`, every tree-like `Res(k)` refutation
of `CNF.pigeonhole m n` has at least `((k + 1) / k) ^ (n - k)` leaves (independent of `m`; the
condition `n < m` follows automatically from soundness and `CNF.satisfiable_pigeonhole_iff`). -/
theorem TreeDerivation.pigeonhole_leafCount_ge {k m n : ℕ} (hk : 1 ≤ k)
    (d : TreeDerivation k (CNF.pigeonhole m n) []) :
    (((k : ℝ) + 1) / (k : ℝ)) ^ (n - k) ≤ (d.leafCount : ℝ) := by
  have hnm : n < m := by_contra fun h =>
    let ⟨_, hσ⟩ := CNF.satisfiable_pigeonhole_iff.2 (not_lt.1 h)
    Bool.noConfusion (d.sound hσ)
  simpa using egm_potential_le_leafCount hk hnm d PartialMatching.empty (fun _ _ _ => rfl)

/-- Natural-number form of the exponential tree-like `Res(k)` lower bound on arbitrary weak
`PHP^m_n` (cf. [EstebanGalesiMessner2004]): `(k + 1) ^ (n - k) ≤ k ^ (n - k) * d.leafCount` for all
`k, m, n`. -/
theorem TreeDerivation.pow_le_pow_mul_leafCount_pigeonhole {k m n : ℕ}
    (d : TreeDerivation k (CNF.pigeonhole m n) []) :
    (k + 1) ^ (n - k) ≤ k ^ (n - k) * d.leafCount := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using d.one_le_leafCount
    · exact (no_zero_treeDerivation_pigeonhole hn d).elim
  · have hk_pos : (0 : ℝ) < (k : ℝ) ^ (n - k) := by positivity
    have hmul := mul_le_mul_of_nonneg_right (d.pigeonhole_leafCount_ge hk) hk_pos.le
    rw [div_pow, div_mul_cancel₀ _ hk_pos.ne', mul_comm (d.leafCount : ℝ)] at hmul
    exact_mod_cast hmul

end WeakPHP

end ResK

end Cslib.Logic.PL
