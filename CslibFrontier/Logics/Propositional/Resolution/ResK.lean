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
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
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
    DNF.termWidth (c.map fun l => [l]) ≤ 1 := by
  rw [DNF.termWidth_le_iff]
  intro t ht
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
  simp

omit [DecidableEq V] in
private theorem DNF.eval_map_singleton (σ : V → Bool) (c : Clause V) :
    DNF.eval σ (c.map fun l => [l]) = c.eval σ := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp [Clause.eval_cons, DNF.eval_cons, Term.eval_cons, ih]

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
  rcases e₁ with ht₁ | hA
  · rcases e₂ with ht₂ | hB
    · exact Or.inl ⟨ht₁, ht₂⟩
    · exact Or.inr (Or.inr hB)
  · exact Or.inr (Or.inl hA)

omit [DecidableEq V] in
private theorem DNF.eval_cut_true {σ : V → Bool} {t : Term V} {A B : DNF V}
    (e₁ : DNF.eval σ (t :: A) = true)
    (e₂ : DNF.eval σ (t.negate.map (fun l => [l]) ++ B) = true) :
    DNF.eval σ (A ++ B) = true := by
  simp only [DNF.eval_cons, DNF.eval_append, DNF.eval_map_singleton, Term.eval_negate,
    Bool.or_eq_true] at e₁ e₂ ⊢
  cases ht : Term.eval σ t with
  | true =>
    simp only [ht, Bool.not_true, Bool.false_eq_true, false_or] at e₂
    exact Or.inr e₂
  | false =>
    simp only [ht, Bool.false_eq_true, false_or] at e₁
    exact Or.inl e₁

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
  | axiom_ _ _ hax ih =>
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · exact hax
    · exact ih F hF
  | taut _ _ hk ih =>
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · simp [hk]
    · exact ih F hF
  | weaken _ _ _ hF ih =>
    intro G hG
    rcases List.mem_cons.1 hG with rfl | hG
    · exact hF
    · exact ih G hG
  | andIntro _ h₁ h₂ hlen ih =>
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · have hA : _ ≤ k := (max_le_iff.1 (ih _ h₁)).2
      have hB : _ ≤ k := (max_le_iff.1 (ih _ h₂)).2
      rw [DNF.termWidth_cons, DNF.termWidth_append]
      exact max_le hlen (max_le hA hB)
    · exact ih F hF
  | cut _ h₁ h₂ ih =>
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · have hA : _ ≤ k := (max_le_iff.1 (ih _ h₁)).2
      have hB : _ ≤ k := (max_le_iff.1 (by simpa [DNF.termWidth_append] using ih _ h₂)).2
      rw [DNF.termWidth_append]
      exact max_le hA hB
    · exact ih F hF

/-- Soundness of `Res(k)`: every line in a `Res(k)` proof from `φ` is satisfied by every
assignment satisfying `φ`. -/
theorem IsProof.sound {k : ℕ} {φ : CNF V} {ls : List (DNF V)} (h : IsProof k φ ls)
    {σ : V → Bool} (hσ : φ.eval σ = true) :
    ∀ F ∈ ls, F.eval σ = true := by
  induction h with
  | nil => simp
  | axiom_ _ hc _ ih =>
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · rw [DNF.eval_map_singleton]
      exact (CNF.eval_eq_true_iff σ φ).1 hσ _ hc
    · exact ih F hF
  | taut _ v _ ih =>
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · exact DNF.eval_taut σ v
    · exact ih F hF
  | weaken _ hA hsub _ ih =>
    intro G hG
    rcases List.mem_cons.1 hG with rfl | hG
    · exact DNF.eval_weaken_true hsub (ih _ hA)
    · exact ih G hG
  | andIntro _ h₁ h₂ _ ih =>
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · exact DNF.eval_andIntro_true (ih _ h₁) (ih _ h₂)
    · exact ih F hF
  | cut _ h₁ h₂ ih =>
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · exact DNF.eval_cut_true (ih _ h₁) (ih _ h₂)
    · exact ih F hF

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

private theorem mem_cons_extend {α : Type*} {x : α} {ls ls' : List α}
    (hmem : ∀ y ∈ ls, y ∈ ls') : ∀ y ∈ x :: ls, y ∈ x :: ls' := fun _ hy =>
  (List.mem_cons.1 hy).elim (fun h => h ▸ List.mem_cons_self) fun h =>
    List.mem_cons_of_mem _ (hmem _ h)

/-- Every syntactic `Res(s)` proof (`ResSIsProof`, bounding list length without `taut`) embeds
into `ResK.IsProof s` with at most a factor-of-2 line blowup, preserving every derived line. -/
theorem ResSIsProof.toResK {s : ℕ} {φ : CNF V} {ls : List (DNF V)} (h : ResSIsProof s φ ls) :
    ∃ ls', ResK.IsProof s φ ls' ∧ ls'.length ≤ 2 * ls.length ∧ ∀ D ∈ ls, D ∈ ls' := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @mem ls c _ hc hs ih =>
    obtain ⟨ls', hpf, hlen, hmem⟩ := ih
    refine ⟨(c.map fun l => [l]) :: ls',
      hpf.axiom_ hc ((DNF.termWidth_map_singleton_le c).trans hs),
      by simp only [List.length_cons]; omega, mem_cons_extend hmem⟩
  | @andIntro ls D₁ D₂ t₁ t₂ _ h₁ h₂ hlen_t ih =>
    obtain ⟨ls', hpf, hlen, hmem⟩ := ih
    refine ⟨((t₁ ++ t₂) :: (D₁ ++ D₂)) :: ls',
      hpf.andIntro (hmem _ h₁) (hmem _ h₂) ((List.toFinset_card_le _).trans hlen_t),
      by simp only [List.length_cons]; omega, mem_cons_extend hmem⟩
  | @cut ls D₁ D₂ J _ h₁ h₂ _ ih =>
    obtain ⟨ls', hpf, hlen, hmem⟩ := ih
    have hneg : Term.negate (J.map Std.Sat.Literal.negate) = J := by
      rw [Term.negate, List.map_map]
      exact List.map_id'' (fun ⟨_, b⟩ => by cases b <;> rfl) J
    have hpf1 : ResK.IsProof s φ ((D₂ ++ D₁) :: ls') :=
      hpf.cut (hmem _ h₂) (hneg.symm ▸ hmem _ h₁)
    have hD12_w : DNF.termWidth (D₁ ++ D₂) ≤ s := by
      have h21 := hpf1.termWidth_le _ List.mem_cons_self
      rw [DNF.termWidth_append] at h21 ⊢
      exact max_le (max_le_iff.1 h21).2 (max_le_iff.1 h21).1
    have hpf2 : ResK.IsProof s φ ((D₁ ++ D₂) :: (D₂ ++ D₁) :: ls') :=
      hpf1.weaken List.mem_cons_self
        (fun t ht => ⟨t, List.mem_append.2 (List.mem_append.1 ht).symm, fun _ hl => hl⟩) hD12_w
    refine ⟨_, hpf2, by simp only [List.length_cons]; omega, fun D hD => ?_⟩
    rcases List.mem_cons.1 hD with rfl | hD
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem D hD))
  | @weakenAdd ls D t _ hD ht ih =>
    obtain ⟨ls', hpf, hlen, hmem⟩ := ih
    have hDw := hpf.termWidth_le D (hmem D hD)
    refine ⟨(t :: D) :: ls',
      hpf.weaken (hmem D hD) (fun u hu => ⟨u, List.mem_cons_of_mem _ hu, fun _ hl => hl⟩)
        (by rw [DNF.termWidth_cons]; exact max_le ((List.toFinset_card_le t).trans ht) hDw),
      by simp only [List.length_cons]; omega, mem_cons_extend hmem⟩
  | @weakenDrop ls D t₁ t₂ _ hD hsub ht₂ ih =>
    obtain ⟨ls', hpf, hlen, hmem⟩ := ih
    have hDw := (max_le_iff.1 (hpf.termWidth_le _ (hmem _ hD))).2
    refine ⟨(t₂ :: D) :: ls',
      hpf.weaken (hmem _ hD) (fun u hu => (List.mem_cons.1 hu).elim
        (fun h => h ▸ ⟨t₂, List.mem_cons_self, hsub⟩)
        (fun h => ⟨u, List.mem_cons_of_mem _ h, fun _ hl => hl⟩))
        (by rw [DNF.termWidth_cons]; exact max_le ((List.toFinset_card_le t₂).trans ht₂) hDw),
      by simp only [List.length_cons]; omega, mem_cons_extend hmem⟩
  | @weakenEquiv ls D₁ D₂ _ h₁ heqv ih =>
    obtain ⟨ls', hpf, hlen, hmem⟩ := ih
    have hD₂w : DNF.termWidth D₂ ≤ s := DNF.termWidth_le_iff.2 fun t ht =>
      DNF.termWidth_le_iff.1 (hpf.termWidth_le D₁ (hmem D₁ h₁)) t ((heqv t).2 ht)
    refine ⟨D₂ :: ls',
      hpf.weaken (hmem D₁ h₁) (fun t ht => ⟨t, (heqv t).1 ht, fun _ hl => hl⟩) hD₂w,
      by simp only [List.length_cons]; omega, mem_cons_extend hmem⟩

/-- Every syntactic `Res(s)` refutation (`ResSRefutableInSize`) embeds into `ResK.RefutableInSize`
at the same width bound with at most a factor-of-2 line blowup. -/
theorem ResSRefutableInSize.toResK {s N : ℕ} {φ : CNF V} (h : ResSRefutableInSize s φ N) :
    ResK.RefutableInSize s φ (2 * N) := by
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  obtain ⟨ls', hpf', hlen', hmem⟩ := hpf.toResK
  exact ⟨ls', hpf', hmem [] hnil, by omega⟩

private theorem weaken_filter_lit (c : Clause V) (l₀ : Literal V) :
    (∀ t ∈ c.map (fun l => [l]),
      ∃ t' ∈ ([l₀] :: (c.filter (· ≠ l₀)).map fun l => [l]), ∀ l ∈ t', l ∈ t) ∧
    DNF.termWidth ([l₀] :: (c.filter (· ≠ l₀)).map fun l => [l]) ≤ 1 := by
  refine ⟨fun t ht => ?_, ?_⟩
  · refine ⟨t, ?_, fun _ h => h⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
    by_cases hlv : l = l₀
    · subst hlv
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _
        (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, by simp [hlv]⟩, rfl⟩)
  · rw [DNF.termWidth_cons]
    exact max_le (by simp) (DNF.termWidth_map_singleton_le _)

/-- Canonical resolution is simulated by `Res(1)` with at most a factor-of-3 line blowup. -/
theorem CNF.IsProof.toResK {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) :
    ∃ ls', ResK.IsProof 1 φ ls' ∧ ls'.length ≤ 3 * ls.length ∧
      ∀ c ∈ ls, (c.map fun l => [l]) ∈ ls' := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @mem ls c _ hc ih =>
    obtain ⟨ls', hpf, hlen, hmem⟩ := ih
    refine ⟨(c.map fun l => [l]) :: ls',
      hpf.axiom_ hc (DNF.termWidth_map_singleton_le c),
      by simp only [List.length_cons]; omega, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hmem d hd)
  | @resolvent ls c₁ c₂ v _ h₁ h₂ _ _ ih =>
    obtain ⟨ls', hpf, hlen, hmem⟩ := ih
    let A : DNF V := (c₁.filter (· ≠ (v, true))).map fun l => [l]
    let B : DNF V := (c₂.filter (· ≠ (v, false))).map fun l => [l]
    let D₁ : DNF V := [(v, true)] :: A
    let D₂ : DNF V := [(v, false)] :: B
    obtain ⟨hD₁_sub, hD₁_w⟩ := weaken_filter_lit c₁ (v, true)
    obtain ⟨hD₂_sub, hD₂_w⟩ := weaken_filter_lit c₂ (v, false)
    have hpf1 : ResK.IsProof 1 φ (D₁ :: ls') := hpf.weaken (hmem c₁ h₁) hD₁_sub hD₁_w
    have hpf2 : ResK.IsProof 1 φ (D₂ :: D₁ :: ls') :=
      hpf1.weaken (List.mem_cons_of_mem _ (hmem c₂ h₂)) hD₂_sub hD₂_w
    have hD₂_eq : (Term.negate [(v, true)]).map (fun l => [l]) ++ B = D₂ := by
      simp [Term.negate, D₂]
    have hpf3 : ResK.IsProof 1 φ ((A ++ B) :: D₂ :: D₁ :: ls') :=
      hpf2.cut (List.mem_cons_of_mem _ List.mem_cons_self) (hD₂_eq.symm ▸ List.mem_cons_self)
    have hAB_eq : (c₁.resolvent c₂ v).map (fun l => [l]) = A ++ B := by
      simp [Clause.resolvent, A, B, List.map_append]
    refine ⟨(A ++ B) :: D₂ :: D₁ :: ls', hpf3,
      by simp only [List.length_cons]; omega, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · rw [hAB_eq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem d hd)))

/-- Canonical resolution refutations embed into `Res(1)` with at most a factor-of-3 line blowup. -/
theorem CNF.RefutableInSize.toResK {φ : CNF V} {s : ℕ} (h : φ.RefutableInSize s) :
    ResK.RefutableInSize 1 φ (3 * s) := by
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  obtain ⟨ls', hpf', hlen', hmem'⟩ := hpf.toResK
  exact ⟨ls', hpf', by simpa using hmem' [] hnil, by omega⟩

section ResOneConverse

private def dnfToClause (F : DNF V) : Clause V := F.filterMap List.head?

private theorem eq_of_mem_of_card_le_one {t : Term V} (hw : t.toFinset.card ≤ 1)
    {l₁ l₂ : Literal V} (h₁ : l₁ ∈ t) (h₂ : l₂ ∈ t) : l₁ = l₂ := by
  by_contra hne
  have hsub : ({l₁, l₂} : Finset (Literal V)) ⊆ t.toFinset := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact List.mem_toFinset.2 h₁
    · rw [Finset.mem_singleton.1 hx]
      exact List.mem_toFinset.2 h₂
  have hcard := (Finset.card_le_card hsub).trans hw
  rw [Finset.card_pair hne] at hcard
  omega

omit [DecidableEq V] in
private theorem notMem_nil_of_eval_false {F : DNF V} {σ : V → Bool} (h : F.eval σ = false) :
    [] ∉ F := by
  intro hnil
  have ht : F.eval σ = true := (DNF.eval_eq_true_iff σ F).2 ⟨[], hnil, rfl⟩
  rw [h] at ht
  exact Bool.noConfusion ht

private theorem term_eval_eq_head_of_card_le_one {l : Literal V} {rest : Term V}
    (hw : (l :: rest).toFinset.card ≤ 1) (σ : V → Bool) :
    Term.eval σ (l :: rest) = Literal.eval σ l := by
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, Literal.eval, beq_iff_eq]
  refine ⟨fun h => h l List.mem_cons_self, fun hl x hx => ?_⟩
  rw [eq_of_mem_of_card_le_one hw hx List.mem_cons_self]
  exact hl

private theorem eval_dnfToClause_of_termWidth_le_one {F : DNF V} (hw : DNF.termWidth F ≤ 1)
    (hnil : [] ∉ F) (σ : V → Bool) : (dnfToClause F).eval σ = F.eval σ := by
  induction F with
  | nil => rfl
  | cons t F ih =>
    cases t with
    | nil => exact absurd List.mem_cons_self hnil
    | cons l rest =>
      rw [DNF.termWidth_cons] at hw
      have htw : (l :: rest).toFinset.card ≤ 1 := (max_le_iff.1 hw).1
      have hFw : DNF.termWidth F ≤ 1 := (max_le_iff.1 hw).2
      have hnil' : [] ∉ F := fun h => hnil (List.mem_cons_of_mem _ h)
      simp only [dnfToClause, List.filterMap_cons, List.head?_cons, Clause.eval_cons,
        DNF.eval_cons, term_eval_eq_head_of_card_le_one htw]
      rw [← dnfToClause, ih hFw hnil']

omit [DecidableEq V] in
private theorem dnfToClause_map_singleton (c : Clause V) :
    dnfToClause (c.map fun l => [l]) = c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [dnfToClause, List.map_cons, List.filterMap_cons, List.head?_cons]
    exact congrArg (l :: ·) ih

omit [DecidableEq V] in
private theorem exists_eval_false_cons_of_notMem {C : Clause V} {v : V} {b : Bool}
    (hx : ∃ x : V → Bool, C.eval x = false)
    (h1 : (v, true) ∉ C) (h2 : (v, false) ∉ C) :
    ∃ x : V → Bool, Clause.eval x ((v, b) :: C) = false := by
  classical
  obtain ⟨x, hx⟩ := hx
  refine ⟨Function.update x v (!b), ?_⟩
  rw [Clause.eval_cons, Bool.or_eq_false_iff]
  refine ⟨by simp [Literal.eval], ?_⟩
  rw [Bool.eq_false_iff]
  intro hctrue
  obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ C).1 hctrue
  have hne : l.1 ≠ v := by
    intro heq
    rcases l with ⟨u, a⟩
    dsimp only at heq
    subst heq
    cases a
    · exact h2 hl
    · exact h1 hl
  rw [Function.update_of_ne hne] at hle
  have htrue : C.eval x = true := (Clause.eval_eq_true_iff x C).2 ⟨l, hl, hle⟩
  rw [hx] at htrue
  exact Bool.noConfusion htrue

private theorem cnf_subclauses_weaken {φ : CNF V} {ls₁ : List (DNF V)} {ls_res : List (Clause V)}
    {A F : DNF V} (hprev : ResK.IsProof 1 φ ls₁) (hA : A ∈ ls₁)
    (hsub : ∀ t ∈ A, ∃ t' ∈ F, ∀ l ∈ t', l ∈ t)
    (hcov : ∀ G ∈ ls₁, (∃ σ : V → Bool, G.eval σ = false) →
      ∃ c ∈ ls_res, ∀ l ∈ c, l ∈ dnfToClause G)
    {σ : V → Bool} (hσ : F.eval σ = false) :
    ∃ c ∈ ls_res, ∀ l ∈ c, l ∈ dnfToClause F := by
  have hA_false : A.eval σ = false := by
    rw [Bool.eq_false_iff]
    intro hAt
    obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff σ A).1 hAt
    obtain ⟨t', ht'F, hsub_t⟩ := hsub t ht
    have hFt := (DNF.eval_eq_true_iff σ F).2 ⟨t', ht'F, Term.eval_of_subset hsub_t hte⟩
    rw [hσ] at hFt
    exact Bool.noConfusion hFt
  have hF_nonil : [] ∉ F := notMem_nil_of_eval_false hσ
  have hAw : DNF.termWidth A ≤ 1 := hprev.termWidth_le A hA
  obtain ⟨c', hc', hc'sub⟩ := hcov A hA ⟨σ, hA_false⟩
  refine ⟨c', hc', fun l hl => ?_⟩
  obtain ⟨t, htA, hthead⟩ := List.mem_filterMap.1 (hc'sub l hl)
  cases t with
  | nil => cases hthead
  | cons l₀ rest =>
    simp only [List.head?_cons, Option.some.injEq] at hthead
    subst l₀
    obtain ⟨t', ht'F, ht'sub⟩ := hsub _ htA
    cases t' with
    | nil => exact absurd ht'F hF_nonil
    | cons l₁ rest' =>
      have htw : (l :: rest).toFinset.card ≤ 1 := DNF.termWidth_le_iff.1 hAw _ htA
      have heq : l₁ = l :=
        eq_of_mem_of_card_le_one htw (ht'sub l₁ List.mem_cons_self) List.mem_cons_self
      subst heq
      exact List.mem_filterMap.2 ⟨l₁ :: rest', ht'F, rfl⟩

private theorem cnf_subclauses_andIntro {ls₁ : List (DNF V)} {ls_res : List (Clause V)}
    {t₁ t₂ : Term V} {A B : DNF V} (h₁ : (t₁ :: A) ∈ ls₁) (h₂ : (t₂ :: B) ∈ ls₁)
    (hlen_t : (t₁ ++ t₂).toFinset.card ≤ 1)
    (hcov : ∀ G ∈ ls₁, (∃ σ : V → Bool, G.eval σ = false) →
      ∃ c ∈ ls_res, ∀ l ∈ c, l ∈ dnfToClause G)
    {σ : V → Bool} (hσ : DNF.eval σ ((t₁ ++ t₂) :: (A ++ B)) = false) :
    ∃ c ∈ ls_res, ∀ l ∈ c, l ∈ dnfToClause ((t₁ ++ t₂) :: (A ++ B)) := by
  simp only [DNF.eval_cons, DNF.eval_append, Term.eval_append, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff] at hσ
  rcases hσ with ⟨ht₁f | ht₂f, hAf, hBf⟩
  · cases t₁ with
    | nil => simp at ht₁f
    | cons l₁ r₁ =>
      have h₁_false : DNF.eval σ ((l₁ :: r₁) :: A) = false := by
        simp [DNF.eval_cons, ht₁f, hAf]
      obtain ⟨c', hc', hc'sub⟩ := hcov _ h₁ ⟨σ, h₁_false⟩
      refine ⟨c', hc', fun l hl => ?_⟩
      have hmem := hc'sub l hl
      simp only [dnfToClause, List.filterMap_cons, List.head?_cons, List.cons_append,
        List.filterMap_append, List.mem_cons, List.mem_append] at hmem ⊢
      rcases hmem with rfl | hA_mem
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hA_mem)
  · cases t₂ with
    | nil => simp at ht₂f
    | cons l₂ r₂ =>
      have h₂_false : DNF.eval σ ((l₂ :: r₂) :: B) = false := by
        simp [DNF.eval_cons, ht₂f, hBf]
      obtain ⟨c', hc', hc'sub⟩ := hcov _ h₂ ⟨σ, h₂_false⟩
      refine ⟨c', hc', fun l hl => ?_⟩
      have hmem := hc'sub l hl
      have hhead : (t₁ ++ l₂ :: r₂).head? = some l₂ := by
        cases t₁ with
        | nil => rfl
        | cons l₁ r₁ =>
          have heq : l₁ = l₂ := eq_of_mem_of_card_le_one hlen_t
            (List.mem_append_left _ List.mem_cons_self)
            (List.mem_append_right _ List.mem_cons_self)
          simp [heq]
      simp only [dnfToClause, List.filterMap_cons, List.head?_cons, List.mem_cons] at hmem
      simp only [dnfToClause, List.filterMap_cons, hhead, List.filterMap_append,
        List.mem_cons, List.mem_append]
      rcases hmem with rfl | hB_mem
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hB_mem)

private theorem cnf_subclauses_cut_resolve {φ : CNF V} {ls_res : List (Clause V)}
    {A B : DNF V} {v : V} {b : Bool} {c₁ c₂ : Clause V}
    (hpf : φ.IsProof ls_res) (hc₁ : c₁ ∈ ls_res) (hc₂ : c₂ ∈ ls_res)
    (hc₁sub : ∀ l ∈ c₁, l = (v, b) ∨ l ∈ dnfToClause A)
    (hc₂sub : ∀ l ∈ c₂, l = (v, !b) ∨ l ∈ dnfToClause B) :
    ∃ ls_new : List (Clause V), φ.IsProof ls_new ∧ ls_new.length ≤ ls_res.length + 1 ∧
      (∀ c ∈ ls_res, c ∈ ls_new) ∧ ∃ c ∈ ls_new, ∀ l ∈ c, l ∈ dnfToClause (A ++ B) := by
  by_cases hc₁v : (v, b) ∈ c₁
  · by_cases hc₂v : (v, !b) ∈ c₂
    · let c_res := if b then c₁.resolvent c₂ v else c₂.resolvent c₁ v
      have hpf_res : φ.IsProof (c_res :: ls_res) := by
        cases b
        · exact hpf.resolvent v hc₂ hc₁ (by simpa using hc₂v) hc₁v
        · exact hpf.resolvent v hc₁ hc₂ hc₁v (by simpa using hc₂v)
      have hres_sub : ∀ l ∈ c_res, l ∈ dnfToClause (A ++ B) := by
        intro l hl
        have hmem_of (l : Literal V) :
            (l ∈ c₁ ∧ l ≠ (v, b)) ∨ (l ∈ c₂ ∧ l ≠ (v, !b)) → l ∈ dnfToClause (A ++ B) := by
          rintro (⟨hl₁, hne⟩ | ⟨hl₂, hne⟩)
          · rcases hc₁sub l hl₁ with rfl | hm
            · exact absurd rfl hne
            · simp only [dnfToClause, List.filterMap_append, List.mem_append]
              exact Or.inl hm
          · rcases hc₂sub l hl₂ with rfl | hm
            · exact absurd rfl hne
            · simp only [dnfToClause, List.filterMap_append, List.mem_append]
              exact Or.inr hm
        cases b
        · simp only [c_res, Bool.false_eq_true, ↓reduceIte] at hl
          exact hmem_of l (Clause.mem_resolvent.1 hl).symm
        · simp only [c_res, ↓reduceIte] at hl
          exact hmem_of l (Clause.mem_resolvent.1 hl)
      exact ⟨c_res :: ls_res, hpf_res, le_rfl, fun _ hc => List.mem_cons_of_mem _ hc,
        c_res, List.mem_cons_self, hres_sub⟩
    · refine ⟨ls_res, hpf, Nat.le_succ _, fun _ h => h, c₂, hc₂, fun l hl => ?_⟩
      rcases hc₂sub l hl with rfl | hm
      · exact absurd hl hc₂v
      · simp only [dnfToClause, List.filterMap_append, List.mem_append]
        exact Or.inr hm
  · refine ⟨ls_res, hpf, Nat.le_succ _, fun _ h => h, c₁, hc₁, fun l hl => ?_⟩
    rcases hc₁sub l hl with rfl | hm
    · exact absurd hl hc₁v
    · simp only [dnfToClause, List.filterMap_append, List.mem_append]
      exact Or.inl hm

omit [DecidableEq V] in
private theorem literal_eval_false_of_mem_clause_false {σ : V → Bool} {C : Clause V}
    {l : Literal V} (hl : l ∈ C) (hC : C.eval σ = false) : Literal.eval σ l = false := by
  rw [Bool.eq_false_iff]
  intro ht
  have hct := (Clause.eval_eq_true_iff σ C).2 ⟨l, hl, beq_iff_eq.1 ht⟩
  rw [hC] at hct
  exact Bool.noConfusion hct

private theorem cnf_subclauses_cut_lift {φ : CNF V} {ls_res : List (Clause V)} {A B : DNF V}
    {c : Clause V} {l₀ : Literal V} (hpf : φ.IsProof ls_res) (hc : c ∈ ls_res)
    (hl₀ : l₀ ∈ dnfToClause (A ++ B))
    (hsub : ∀ l ∈ c, l = l₀ ∨ l ∈ dnfToClause A ∨ l ∈ dnfToClause B) :
    ∃ ls_new : List (Clause V), φ.IsProof ls_new ∧ ls_new.length ≤ ls_res.length + 1 ∧
      (∀ d ∈ ls_res, d ∈ ls_new) ∧ ∃ d ∈ ls_new, ∀ l ∈ d, l ∈ dnfToClause (A ++ B) :=
  ⟨ls_res, hpf, Nat.le_succ _, fun _ h => h, c, hc, fun l hl => by
    rcases hsub l hl with rfl | hm | hm
    · exact hl₀
    · simp only [dnfToClause, List.filterMap_append, List.mem_append]
      exact Or.inl hm
    · simp only [dnfToClause, List.filterMap_append, List.mem_append]
      exact Or.inr hm⟩

private theorem cnf_subclauses_cut_cons {φ : CNF V} {ls₁ : List (DNF V)} {ls_res : List (Clause V)}
    {v : V} {b : Bool} {rest : Term V} {A B : DNF V}
    (hprev : ResK.IsProof 1 φ ls₁) (h₁ : (((v, b) :: rest) :: A) ∈ ls₁)
    (h₂ : ((Term.negate ((v, b) :: rest)).map (fun x => [x]) ++ B) ∈ ls₁)
    (hpf : φ.IsProof ls_res)
    (hcov : ∀ G ∈ ls₁, (∃ σ : V → Bool, G.eval σ = false) →
      ∃ c ∈ ls_res, ∀ l ∈ c, l ∈ dnfToClause G)
    {σ₀ : V → Bool} (hσ₀ : (A ++ B).eval σ₀ = false) :
    ∃ ls_new : List (Clause V), φ.IsProof ls_new ∧ ls_new.length ≤ ls_res.length + 1 ∧
      (∀ c ∈ ls_res, c ∈ ls_new) ∧ ∃ c ∈ ls_new, ∀ l ∈ c, l ∈ dnfToClause (A ++ B) := by
  have htA_w : DNF.termWidth (((v, b) :: rest) :: A) ≤ 1 := hprev.termWidth_le _ h₁
  have ht_w : ((v, b) :: rest).toFinset.card ≤ 1 := (max_le_iff.1 htA_w).1
  have hB_w : DNF.termWidth B ≤ 1 :=
    (max_le_iff.1 (by simpa [DNF.termWidth_append] using hprev.termWidth_le _ h₂)).2
  have hAB_w : DNF.termWidth (A ++ B) ≤ 1 := by
    rw [DNF.termWidth_append]
    exact max_le (max_le_iff.1 htA_w).2 hB_w
  have hC_eval : ∀ τ : V → Bool, (dnfToClause (A ++ B)).eval τ = (A ++ B).eval τ :=
    eval_dnfToClause_of_termWidth_le_one hAB_w (notMem_nil_of_eval_false hσ₀)
  have h₁_sub_h {c₁ : Clause V} (hc₁ : ∀ l ∈ c₁, l ∈ dnfToClause (((v, b) :: rest) :: A)) :
      ∀ l ∈ c₁, l = (v, b) ∨ l ∈ dnfToClause A := fun l hl => by simpa [dnfToClause] using hc₁ l hl
  have h₂_sub_h {c₂ : Clause V}
      (hc₂ : ∀ l ∈ c₂, l ∈ dnfToClause ((Term.negate ((v, b) :: rest)).map (fun x => [x]) ++ B)) :
      ∀ l ∈ c₂, l = (v, !b) ∨ l ∈ dnfToClause B := fun l hl => by
    have hm := hc₂ l hl
    simp only [dnfToClause, List.filterMap_append, List.mem_append] at hm
    rcases hm with hm | hm
    · rw [← dnfToClause, dnfToClause_map_singleton] at hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
      exact Or.inl (by simp [eq_of_mem_of_card_le_one ht_w hx List.mem_cons_self])
    · exact Or.inr hm
  have mk_h₁_f {σ : V → Bool} (hl : Literal.eval σ (v, b) = false) (hA : A.eval σ = false) :
      DNF.eval σ (((v, b) :: rest) :: A) = false := by
    rw [DNF.eval_cons, term_eval_eq_head_of_card_le_one ht_w, hl, hA]
    rfl
  have mk_h₂_f {σ : V → Bool} (hl : Literal.eval σ (v, !b) = false) (hB : B.eval σ = false) :
      DNF.eval σ ((Term.negate ((v, b) :: rest)).map (fun x => [x]) ++ B) = false := by
    rw [DNF.eval_append, DNF.eval_map_singleton, Term.eval_negate,
      term_eval_eq_head_of_card_le_one ht_w, Bool.or_eq_false_iff]
    refine ⟨?_, hB⟩
    simp only [Literal.eval] at hl ⊢
    cases h0 : σ v <;> cases b <;> simp_all
  have hσ₀_split : A.eval σ₀ = false ∧ B.eval σ₀ = false := by
    simpa [DNF.eval_append, Bool.or_eq_false_iff] using hσ₀
  by_cases hvb_mem : (v, b) ∈ dnfToClause (A ++ B)
  · obtain ⟨c₁, hc₁, hc₁sub⟩ := hcov _ h₁ ⟨σ₀,
      mk_h₁_f (literal_eval_false_of_mem_clause_false hvb_mem ((hC_eval σ₀).trans hσ₀)) hσ₀_split.1⟩
    exact cnf_subclauses_cut_lift hpf hc₁ hvb_mem fun l hl =>
      (h₁_sub_h hc₁sub l hl).imp_right Or.inl
  · by_cases hvnb_mem : (v, !b) ∈ dnfToClause (A ++ B)
    · obtain ⟨c₂, hc₂, hc₂sub⟩ := hcov _ h₂ ⟨σ₀,
        mk_h₂_f (literal_eval_false_of_mem_clause_false hvnb_mem ((hC_eval σ₀).trans hσ₀))
          hσ₀_split.2⟩
      exact cnf_subclauses_cut_lift hpf hc₂ hvnb_mem fun l hl =>
        (h₂_sub_h hc₂sub l hl).imp_right Or.inr
    · have hvT : (v, true) ∉ dnfToClause (A ++ B) := by cases b <;> simpa using ‹_›
      have hvF : (v, false) ∉ dnfToClause (A ++ B) := by cases b <;> simpa using ‹_›
      have hC_nt : ∃ σ, (dnfToClause (A ++ B)).eval σ = false := ⟨σ₀, (hC_eval σ₀).trans hσ₀⟩
      obtain ⟨σ₁, hσ₁⟩ := exists_eval_false_cons_of_notMem (b := b) hC_nt hvT hvF
      obtain ⟨σ₂, hσ₂⟩ := exists_eval_false_cons_of_notMem (b := !b) hC_nt hvT hvF
      rw [Clause.eval_cons, Bool.or_eq_false_iff, hC_eval, DNF.eval_append,
        Bool.or_eq_false_iff] at hσ₁ hσ₂
      obtain ⟨c₁, hc₁, hc₁sub⟩ := hcov _ h₁ ⟨σ₁, mk_h₁_f hσ₁.1 hσ₁.2.1⟩
      obtain ⟨c₂, hc₂, hc₂sub⟩ := hcov _ h₂ ⟨σ₂, mk_h₂_f hσ₂.1 hσ₂.2.2⟩
      exact cnf_subclauses_cut_resolve hpf hc₁ hc₂ (h₁_sub_h hc₁sub) (h₂_sub_h hc₂sub)

private theorem ResK.IsProof.exists_cnf_subclauses {φ : CNF V} {ls : List (DNF V)}
    (h : ResK.IsProof 1 φ ls) :
    ∃ ls_res : List (Clause V), φ.IsProof ls_res ∧ ls_res.length ≤ ls.length ∧
      ∀ F ∈ ls, (∃ σ : V → Bool, F.eval σ = false) →
        ∃ c ∈ ls_res, ∀ l ∈ c, l ∈ dnfToClause F := by
  induction h with
  | nil => exact ⟨[], .nil, le_rfl, by simp⟩
  | @axiom_ ls₁ d _ hd _ ih =>
    obtain ⟨ls_res, hpf, hlen, hcov⟩ := ih
    refine ⟨d :: ls_res, hpf.mem hd, by simp only [List.length_cons]; omega, fun F hF hnt => ?_⟩
    rcases List.mem_cons.1 hF with rfl | hF
    · exact ⟨d, List.mem_cons_self, fun l hl => by simpa [dnfToClause_map_singleton] using hl⟩
    · obtain ⟨c', hc', hsub⟩ := hcov F hF hnt
      exact ⟨c', List.mem_cons_of_mem _ hc', hsub⟩
  | @taut ls₁ _ _ _ ih =>
    obtain ⟨ls_res, hpf, hlen, hcov⟩ := ih
    refine ⟨ls_res, hpf, by simp only [List.length_cons]; omega, fun F hF ⟨σ, hσ⟩ => ?_⟩
    rcases List.mem_cons.1 hF with rfl | hF
    · rw [DNF.eval_taut] at hσ
      exact Bool.noConfusion hσ
    · exact hcov F hF ⟨σ, hσ⟩
  | @weaken ls₁ A F hprev hA hsub _ ih =>
    obtain ⟨ls_res, hpf, hlen, hcov⟩ := ih
    refine ⟨ls_res, hpf, by simp only [List.length_cons]; omega, fun G hG ⟨σ, hσ⟩ => ?_⟩
    rcases List.mem_cons.1 hG with rfl | hG
    · exact cnf_subclauses_weaken hprev hA hsub hcov hσ
    · exact hcov G hG ⟨σ, hσ⟩
  | @andIntro ls₁ t₁ t₂ A B _ h₁ h₂ hlen_t ih =>
    obtain ⟨ls_res, hpf, hlen, hcov⟩ := ih
    refine ⟨ls_res, hpf, by simp only [List.length_cons]; omega, fun G hG ⟨σ, hσ⟩ => ?_⟩
    rcases List.mem_cons.1 hG with rfl | hG
    · exact cnf_subclauses_andIntro h₁ h₂ hlen_t hcov hσ
    · exact hcov G hG ⟨σ, hσ⟩
  | @cut ls₁ t A B hprev h₁ h₂ ih =>
    obtain ⟨ls_res, hpf, hlen, hcov⟩ := ih
    by_cases hAB_nt : ∃ σ : V → Bool, (A ++ B).eval σ = false
    · obtain ⟨σ₀, hσ₀⟩ := hAB_nt
      cases t with
      | nil =>
        have hBf : B.eval σ₀ = false := by
          simp only [DNF.eval_append, Bool.or_eq_false_iff] at hσ₀
          exact hσ₀.2
        obtain ⟨c', hc', hc'sub⟩ := hcov B (by simpa [Term.negate] using h₂) ⟨σ₀, hBf⟩
        refine ⟨ls_res, hpf, by simp only [List.length_cons]; omega, fun G hG hnt => ?_⟩
        rcases List.mem_cons.1 hG with rfl | hG
        · refine ⟨c', hc', fun l hl => ?_⟩
          simp only [dnfToClause, List.filterMap_append, List.mem_append]
          exact Or.inr (hc'sub l hl)
        · exact hcov G hG hnt
      | cons lv rest =>
        obtain ⟨ls_new, hpf_new, hlen_new, hsub_new, c, hc, hcsub⟩ :=
          cnf_subclauses_cut_cons hprev h₁ h₂ hpf hcov hσ₀
        refine ⟨ls_new, hpf_new, by simp only [List.length_cons]; omega, fun G hG hnt => ?_⟩
        rcases List.mem_cons.1 hG with rfl | hG
        · exact ⟨c, hc, hcsub⟩
        · obtain ⟨d, hd, hdsub⟩ := hcov G hG hnt
          exact ⟨d, hsub_new d hd, hdsub⟩
    · refine ⟨ls_res, hpf, by simp only [List.length_cons]; omega, fun G hG hnt => ?_⟩
      rcases List.mem_cons.1 hG with rfl | hG
      · exact absurd hnt hAB_nt
      · exact hcov G hG hnt

/-- **Converse `Res(1)` → canonical resolution refutation bridge:** every `Res(1)` refutation of `φ`
converts to a canonical `CNF.IsProof` refutation of `φ` with **no line-count increase**
(`ls'.length ≤ ls.length`), even in the presence of excluded-middle `taut`, subterm `weaken`, and
overlapping `andIntro`. -/
theorem ResK.IsProof.toCNFRefutation {φ : CNF V} {ls : List (DNF V)}
    (h : ResK.IsProof 1 φ ls) (hbot : [] ∈ ls) :
    ∃ ls' : List (Clause V), φ.IsProof ls' ∧ [] ∈ ls' ∧ ls'.length ≤ ls.length := by
  obtain ⟨ls_res, hpf, hlen, hcov⟩ := h.exists_cnf_subclauses
  obtain ⟨c, hc, hsub⟩ := hcov [] hbot ⟨fun _ => false, rfl⟩
  have hc_nil : c = [] := by
    cases c with
    | nil => rfl
    | cons l _ => exact absurd (hsub l List.mem_cons_self) (by simp [dnfToClause])
  exact ⟨ls_res, hpf, hc_nil ▸ hc, hlen⟩

/-- `Res(1)` refutation size is upper-bounded by canonical resolution up to at most `1×` in the
converse direction (`ResK.RefutableInSize 1 φ s → φ.RefutableInSize s`). -/
theorem ResK.RefutableInSize.toCNF {φ : CNF V} {s : ℕ} (h : ResK.RefutableInSize 1 φ s) :
    φ.RefutableInSize s := by
  obtain ⟨ls, hpf, hbot, hlen⟩ := h
  obtain ⟨ls', hpf', hbot', hlen'⟩ := hpf.toCNFRefutation hbot
  exact ⟨ls', hpf', hbot', hlen'.trans hlen⟩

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

private theorem dtFalseClauses_width_le {T : DecisionTree V Bool} {C : Clause V}
    (hC : C ∈ dtFalseClauses T) : C.width ≤ T.depth := by
  induction T generalizing C with
  | leaf b =>
    cases b
    · simp only [dtFalseClauses, List.mem_singleton] at hC
      subst hC
      simp
    · simp [dtFalseClauses] at hC
  | node v t₀ t₁ ih₀ ih₁ =>
    simp only [dtFalseClauses, List.mem_append, List.mem_map] at hC
    rcases hC with ⟨C₀, hC₀, rfl⟩ | ⟨C₁, hC₁, rfl⟩
    · have h1 := Clause.width_le_width_add_one (c := (v, true) :: C₀) (d := C₀) (x := (v, true))
        (fun l hl => (List.mem_cons.1 hl).elim (fun h => Or.inr h) fun h => Or.inl h)
      have h2 := ih₀ hC₀
      simp only [DecisionTree.depth_node]
      omega
    · have h1 := Clause.width_le_width_add_one (c := (v, false) :: C₁) (d := C₁) (x := (v, false))
        (fun l hl => (List.mem_cons.1 hl).elim (fun h => Or.inr h) fun h => Or.inl h)
      have h2 := ih₁ hC₁
      simp only [DecisionTree.depth_node]
      omega

omit [DecidableEq V] in
private theorem eval_eq_false_of_mem_dtFalseClauses {T : DecisionTree V Bool} {C : Clause V}
    (hC : C ∈ dtFalseClauses T) {x : V → Bool} (hx : C.eval x = false) :
    T.eval x = false := by
  induction T generalizing C with
  | leaf b =>
    cases b
    · rfl
    · simp [dtFalseClauses] at hC
  | node v t₀ t₁ ih₀ ih₁ =>
    simp only [dtFalseClauses, List.mem_append, List.mem_map] at hC
    rcases hC with ⟨C₀, hC₀, rfl⟩ | ⟨C₁, hC₁, rfl⟩
    · simp only [Clause.eval_cons, Bool.or_eq_false_iff, Literal.eval, beq_eq_false_iff_ne] at hx
      have hxv : x v = false := Bool.eq_false_iff.2 hx.1
      simp only [DecisionTree.eval_node, hxv, Bool.cond_false]
      exact ih₀ hC₀ hx.2
    · simp only [Clause.eval_cons, Bool.or_eq_false_iff, Literal.eval, beq_eq_false_iff_ne] at hx
      have hxv : x v = true := Bool.eq_true_of_not_eq_false hx.1
      simp only [DecisionTree.eval_node, hxv, Bool.cond_true]
      exact ih₁ hC₁ hx.2

omit [DecidableEq V] in
private theorem dtFalseClauses_child_cov {ls : List (Clause V)} {v : V}
    {t₀ t₁ : DecisionTree V Bool} {acc : Clause V}
    (hcov : ∀ C ∈ dtFalseClauses (.node v t₀ t₁), (∃ x, Clause.eval x (C ++ acc) = false) →
      ∃ c' ∈ ls, ∀ l ∈ c', l ∈ C ++ acc) (b : Bool) :
    ∀ C ∈ dtFalseClauses (if b then t₀ else t₁),
      (∃ x, Clause.eval x (C ++ (v, b) :: acc) = false) →
      ∃ c' ∈ ls, ∀ l ∈ c', l ∈ C ++ (v, b) :: acc := by
  intro C hC hnt'
  have hmem : ((v, b) :: C) ∈ dtFalseClauses (.node v t₀ t₁) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hC
      simp only [dtFalseClauses, List.mem_append, List.mem_map]
      exact Or.inr ⟨C, hC, rfl⟩
    · simp only [↓reduceIte] at hC
      simp only [dtFalseClauses, List.mem_append, List.mem_map]
      exact Or.inl ⟨C, hC, rfl⟩
  have hnt'' : ∃ x, Clause.eval x (((v, b) :: C) ++ acc) = false := by
    obtain ⟨x, hx⟩ := hnt'
    refine ⟨x, ?_⟩
    simp only [Clause.eval, List.any_append, List.any_cons, Bool.or_eq_false_iff] at hx ⊢
    exact ⟨⟨hx.2.1, hx.1⟩, hx.2.2⟩
  obtain ⟨c', hc', hsub⟩ := hcov _ hmem hnt''
  refine ⟨c', hc', fun l hl => ?_⟩
  have h := hsub l hl
  simp only [List.mem_append, List.mem_cons] at h ⊢
  rcases h with (rfl | hC') | hacc
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl hC'
  · exact Or.inr (Or.inr hacc)

omit [DecidableEq V] in
private theorem tree_child_imp {v : V} {t₀ t₁ : DecisionTree V Bool} {D acc : Clause V}
    {P : (V → Bool) → Prop}
    (himp : ∀ x, Clause.eval x (D ++ acc) = false → (DecisionTree.node v t₀ t₁).eval x = true → P x)
    (b : Bool) :
    ∀ x, Clause.eval x (D ++ (v, b) :: acc) = false →
      (if b then t₀ else t₁).eval x = true → P x := by
  intro x hx htb
  simp only [Clause.eval, List.any_append, List.any_cons, Bool.or_eq_false_iff] at hx
  have hxv : x v = !b := by
    have h := hx.2.1
    simp only [Literal.eval, beq_eq_false_iff_ne] at h
    cases h1 : x v <;> cases b <;> simp_all
  refine himp x (by simp [Clause.eval, List.any_append, hx.1, hx.2.2]) ?_
  cases b <;> simp_all [DecisionTree.eval_node]

private theorem tree_resolve_children {ψ : CNF V} {W : ℕ} {v : V} {D acc c₀ c₁ : Clause V}
    {ls ls₁ ls₂ : List (Clause V)} (hpf₂ : ψ.IsProof ls₂)
    (hsub₁ : ∀ c ∈ ls, c ∈ ls₁) (hsub₂ : ∀ c ∈ ls₁, c ∈ ls₂)
    (hW₂ : ∀ c ∈ ls₂, c.width ≤ W) (hDacc : Clause.width (D ++ acc) ≤ W)
    (hc₀ : c₀ ∈ ls₁) (hc₁ : c₁ ∈ ls₂)
    (hsubc₀ : ∀ l ∈ c₀, l ∈ D ++ (v, true) :: acc)
    (hsubc₁ : ∀ l ∈ c₁, l ∈ D ++ (v, false) :: acc) :
    ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧ (∀ c ∈ ls', c.width ≤ W) ∧
      ∃ c' ∈ ls', ∀ l ∈ c', l ∈ D ++ acc := by
  have strip {c : Clause V} {b : Bool} (hsub : ∀ l ∈ c, l ∈ D ++ (v, b) :: acc)
      {l : Literal V} (hl : l ∈ c) (hne : l ≠ (v, b)) : l ∈ D ++ acc := by
    have h := hsub l hl
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with hD | rfl | hacc
    · exact List.mem_append_left _ hD
    · exact absurd rfl hne
    · exact List.mem_append_right _ hacc
  by_cases h0v : (v, true) ∈ c₀
  · by_cases h1v : (v, false) ∈ c₁
    · have hres_sub : ∀ l ∈ c₀.resolvent c₁ v, l ∈ D ++ acc := fun l hl =>
        (Clause.mem_resolvent.1 hl).elim
          (fun ⟨hl₀, hne⟩ => strip hsubc₀ hl₀ hne)
          (fun ⟨hl₁, hne⟩ => strip hsubc₁ hl₁ hne)
      have hres_w : Clause.width (c₀.resolvent c₁ v) ≤ W :=
        (Clause.width_le_width hres_sub).trans hDacc
      refine ⟨c₀.resolvent c₁ v :: ls₂, hpf₂.resolvent v (hsub₂ c₀ hc₀) hc₁ h0v h1v,
        fun c hc => List.mem_cons_of_mem _ (hsub₂ c (hsub₁ c hc)),
        fun c hc => (List.mem_cons.1 hc).elim (fun h => h ▸ hres_w) (hW₂ c),
        c₀.resolvent c₁ v, List.mem_cons_self, hres_sub⟩
    · exact ⟨ls₂, hpf₂, fun c hc => hsub₂ c (hsub₁ c hc), hW₂, c₁, hc₁,
        fun l hl => strip hsubc₁ hl fun h => h1v (h ▸ hl)⟩
  · exact ⟨ls₂, hpf₂, fun c hc => hsub₂ c (hsub₁ c hc), hW₂, c₀, hsub₂ c₀ hc₀,
      fun l hl => strip hsubc₀ hl fun h => h0v (h ▸ hl)⟩

private theorem tree_branch_prep_mem {W B : ℕ} {v : V} {t₀ t₁ : DecisionTree V Bool}
    {D acc : Clause V} {b : Bool} (hmem : (v, b) ∈ D ++ acc)
    (hnt : ∃ x : V → Bool, Clause.eval x (D ++ acc) = false)
    (hwid : Clause.width (D ++ acc) + (DecisionTree.node v t₀ t₁).depth + B ≤ W) :
    (∀ l ∈ D ++ (v, b) :: acc, l ∈ D ++ acc) ∧
    (∃ x : V → Bool, Clause.eval x (D ++ (v, b) :: acc) = false) ∧
    Clause.width (D ++ (v, b) :: acc) + (if b then t₀ else t₁).depth + B ≤ W := by
  have hsub : ∀ l ∈ D ++ (v, b) :: acc, l ∈ D ++ acc := fun l hl => by
    simp only [List.mem_append, List.mem_cons] at hl
    rcases hl with hD | rfl | hacc
    · exact List.mem_append_left _ hD
    · exact hmem
    · exact List.mem_append_right _ hacc
  refine ⟨hsub, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hnt
    refine ⟨x, ?_⟩
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff x _).1 ht
    have hct := (Clause.eval_eq_true_iff x _).2 ⟨l, hsub l hl, hle⟩
    rw [hx] at hct
    exact Bool.noConfusion hct
  · have hsubw := Clause.width_le_width hsub
    simp only [DecisionTree.depth_node] at hwid
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem tree_branch_prep_notMem {W B : ℕ} {v : V} {t₀ t₁ : DecisionTree V Bool}
    {D acc : Clause V} (hnt : ∃ x : V → Bool, Clause.eval x (D ++ acc) = false)
    (hvT : (v, true) ∉ D ++ acc) (hvF : (v, false) ∉ D ++ acc)
    (hwid : Clause.width (D ++ acc) + (DecisionTree.node v t₀ t₁).depth + B ≤ W) (b : Bool) :
    (∃ x : V → Bool, Clause.eval x (D ++ (v, b) :: acc) = false) ∧
    Clause.width (D ++ (v, b) :: acc) + (if b then t₀ else t₁).depth + B ≤ W := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_eval_false_cons_of_notMem (b := b) hnt hvT hvF
    refine ⟨x, ?_⟩
    simp only [Clause.eval, List.any_cons, List.any_append, Bool.or_eq_false_iff] at hx ⊢
    exact ⟨hx.2.1, hx.1, hx.2.2⟩
  · have hsubw : Clause.width (D ++ (v, b) :: acc) ≤ Clause.width (D ++ acc) + 1 :=
      Clause.width_le_width_add_one (x := (v, b)) fun l hl => by
        simp only [List.mem_append, List.mem_cons] at hl
        rcases hl with hD | rfl | hacc
        · exact Or.inl (List.mem_append_left _ hD)
        · exact Or.inr rfl
        · exact Or.inl (List.mem_append_right _ hacc)
    simp only [DecisionTree.depth_node] at hwid
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Unified narrow-resolution derivation along a decision tree `T` with an arbitrary `leaf true`
handler `hbase` (depth budget `B`). Taking `B = 0` and `P = fun _ => False` yields the one-tree
rule; taking `B = T₂.depth` and `P = fun x => T₂.eval x = false` yields the two-tree rule. -/
private theorem exists_subclause_of_tree_gen {ψ : CNF V} {W B : ℕ} {P : (V → Bool) → Prop}
    (hbase : ∀ (ls : List (Clause V)) (E : Clause V), ψ.IsProof ls → (∀ c ∈ ls, c.width ≤ W) →
      (∃ x, Clause.eval x E = false) → (∀ x, Clause.eval x E = false → P x) →
      Clause.width E + B ≤ W →
      ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧ (∀ c ∈ ls', c.width ≤ W) ∧
        ∃ c' ∈ ls', ∀ l ∈ c', l ∈ E) :
    ∀ (T : DecisionTree V Bool) {ls : List (Clause V)}, ψ.IsProof ls →
      (∀ c ∈ ls, c.width ≤ W) → ∀ (D acc : Clause V),
      (∀ C ∈ dtFalseClauses T, (∃ x, Clause.eval x (C ++ acc) = false) →
        ∃ c' ∈ ls, ∀ l ∈ c', l ∈ C ++ acc) →
      (∃ x : V → Bool, Clause.eval x (D ++ acc) = false) →
      (∀ x : V → Bool, Clause.eval x (D ++ acc) = false → T.eval x = true → P x) →
      Clause.width (D ++ acc) + T.depth + B ≤ W →
      ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧ (∀ c ∈ ls', c.width ≤ W) ∧
        ∃ c' ∈ ls', ∀ l ∈ c', l ∈ D ++ acc
  | .leaf true, ls, hpf, hW, D, acc, _, hnt, himp, hwid =>
    hbase ls (D ++ acc) hpf hW hnt (fun x hx => himp x hx rfl) (by simpa using hwid)
  | .leaf false, ls, hpf, hW, D, acc, hcov, hnt, _, _ => by
    have hnt_acc : ∃ x, Clause.eval x ([] ++ acc) = false := by
      obtain ⟨x, hx⟩ := hnt
      refine ⟨x, ?_⟩
      simp only [Clause.eval, List.any_append, Bool.or_eq_false_iff] at hx
      simpa [Clause.eval] using hx.2
    obtain ⟨c', hc', hsub⟩ := hcov [] (by simp [dtFalseClauses]) hnt_acc
    exact ⟨ls, hpf, fun _ h => h, hW, c', hc', fun l hl =>
      List.mem_append_right D (by simpa using hsub l hl)⟩
  | .node v t₀ t₁, ls, hpf, hW, D, acc, hcov, hnt, himp, hwid => by
    by_cases hvT : (v, true) ∈ D ++ acc
    · obtain ⟨hsub, hnt_b, hwid_b⟩ := tree_branch_prep_mem hvT hnt hwid
      obtain ⟨ls', hpf', hsub_ls, hW', c', hc', hsubc⟩ :=
        exists_subclause_of_tree_gen hbase t₀ hpf hW D ((v, true) :: acc)
          (by simpa using dtFalseClauses_child_cov hcov true) hnt_b
          (by simpa using tree_child_imp himp true) (by simpa using hwid_b)
      exact ⟨ls', hpf', hsub_ls, hW', c', hc', fun l hl => hsub l (hsubc l hl)⟩
    · by_cases hvF : (v, false) ∈ D ++ acc
      · obtain ⟨hsub, hnt_b, hwid_b⟩ := tree_branch_prep_mem hvF hnt hwid
        obtain ⟨ls', hpf', hsub_ls, hW', c', hc', hsubc⟩ :=
          exists_subclause_of_tree_gen hbase t₁ hpf hW D ((v, false) :: acc)
            (by simpa using dtFalseClauses_child_cov hcov false) hnt_b
            (by simpa using tree_child_imp himp false) (by simpa using hwid_b)
        exact ⟨ls', hpf', hsub_ls, hW', c', hc', fun l hl => hsub l (hsubc l hl)⟩
      · obtain ⟨hnt₀, hwid₀⟩ := tree_branch_prep_notMem hnt hvT hvF hwid true
        obtain ⟨hnt₁, hwid₁⟩ := tree_branch_prep_notMem hnt hvT hvF hwid false
        obtain ⟨ls₁, hpf₁, hsub₁, hW₁, c₀, hc₀, hsubc₀⟩ :=
          exists_subclause_of_tree_gen hbase t₀ hpf hW D ((v, true) :: acc)
            (by simpa using dtFalseClauses_child_cov hcov true) hnt₀
            (by simpa using tree_child_imp himp true) (by simpa using hwid₀)
        have hcov₁ : ∀ C ∈ dtFalseClauses t₁,
            (∃ x, Clause.eval x (C ++ (v, false) :: acc) = false) →
            ∃ c' ∈ ls₁, ∀ l ∈ c', l ∈ C ++ (v, false) :: acc := fun C hC hnt' => by
          obtain ⟨c', hc', hsub⟩ := dtFalseClauses_child_cov hcov false C hC hnt'
          exact ⟨c', hsub₁ c' hc', hsub⟩
        obtain ⟨ls₂, hpf₂, hsub₂, hW₂, c₁, hc₁, hsubc₁⟩ :=
          exists_subclause_of_tree_gen hbase t₁ hpf₁ hW₁ D ((v, false) :: acc)
            hcov₁ hnt₁ (by simpa using tree_child_imp himp false) (by simpa using hwid₁)
        exact tree_resolve_children hpf₂ hsub₁ hsub₂ hW₂ (by omega) hc₀ hc₁ hsubc₀ hsubc₁

private theorem exists_subclause_of_tree {ψ : CNF V} {W : ℕ}
    (T : DecisionTree V Bool) {ls : List (Clause V)} (hpf : ψ.IsProof ls)
    (hW : ∀ c ∈ ls, c.width ≤ W) (D : Clause V)
    (hcov : ∀ C ∈ dtFalseClauses T, (∃ x, C.eval x = false) → ∃ c' ∈ ls, ∀ l ∈ c', l ∈ C)
    (hnt : ∃ x : V → Bool, D.eval x = false)
    (himp : ∀ x : V → Bool, D.eval x = false → T.eval x = false)
    (hwid : D.width + T.depth ≤ W) :
    ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧ (∀ c ∈ ls', c.width ≤ W) ∧
      ∃ c' ∈ ls', ∀ l ∈ c', l ∈ D := by
  have hbase : ∀ (ls₀ : List (Clause V)) (E : Clause V), ψ.IsProof ls₀ →
      (∀ c ∈ ls₀, c.width ≤ W) → (∃ x, Clause.eval x E = false) →
      (∀ x, Clause.eval x E = false → False) → Clause.width E + 0 ≤ W →
      ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls₀, c ∈ ls') ∧ (∀ c ∈ ls', c.width ≤ W) ∧
        ∃ c' ∈ ls', ∀ l ∈ c', l ∈ E :=
    fun _ _ _ _ ⟨x, hx⟩ hf _ => (hf x hx).elim
  have hcov' : ∀ C ∈ dtFalseClauses T, (∃ x, Clause.eval x (C ++ []) = false) →
      ∃ c' ∈ ls, ∀ l ∈ c', l ∈ C ++ [] := fun C hC hnt' => by
    obtain ⟨c', hc', hsub⟩ := hcov C hC (by simpa using hnt')
    exact ⟨c', hc', fun l hl => by simpa using hsub l hl⟩
  obtain ⟨ls', hpf', hsub, hW', c', hc', hsubc⟩ :=
    exists_subclause_of_tree_gen hbase T hpf hW D [] hcov' (by simpa using hnt)
      (fun x hx ht => by
        have hf := himp x (by simpa using hx)
        rw [hf] at ht
        exact Bool.noConfusion ht)
      (by simpa using hwid)
  exact ⟨ls', hpf', hsub, hW', c', hc', fun l hl => by simpa using hsubc l hl⟩

private theorem exists_subclause_of_two_trees {ψ : CNF V} {W : ℕ}
    (T₁ T₂ : DecisionTree V Bool) {ls : List (Clause V)} (hpf : ψ.IsProof ls)
    (hW : ∀ c ∈ ls, c.width ≤ W) (D : Clause V)
    (hcov₁ : ∀ C ∈ dtFalseClauses T₁, (∃ x, C.eval x = false) → ∃ c' ∈ ls, ∀ l ∈ c', l ∈ C)
    (hcov₂ : ∀ C ∈ dtFalseClauses T₂, (∃ x, C.eval x = false) → ∃ c' ∈ ls, ∀ l ∈ c', l ∈ C)
    (hnt : ∃ x : V → Bool, D.eval x = false)
    (himp : ∀ x : V → Bool, D.eval x = false → T₁.eval x = true → T₂.eval x = false)
    (hwid : D.width + T₁.depth + T₂.depth ≤ W) :
    ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls, c ∈ ls') ∧ (∀ c ∈ ls', c.width ≤ W) ∧
      ∃ c' ∈ ls', ∀ l ∈ c', l ∈ D := by
  have hcov₁' : ∀ C ∈ dtFalseClauses T₁, (∃ x, Clause.eval x (C ++ []) = false) →
      ∃ c' ∈ ls, ∀ l ∈ c', l ∈ C ++ [] := fun C hC hnt' => by
    obtain ⟨c', hc', hsub⟩ := hcov₁ C hC (by simpa using hnt')
    exact ⟨c', hc', fun l hl => by simpa using hsub l hl⟩
  have hstep_base : ∀ (ls₀ : List (Clause V)) (E : Clause V), ψ.IsProof ls₀ →
      (∀ c ∈ ls₀, c.width ≤ W) → (∃ x, Clause.eval x E = false) →
      (∀ x, Clause.eval x E = false → T₂.eval x = false) → Clause.width E + T₂.depth ≤ W →
      ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls₀, c ∈ ls') ∧ (∀ c ∈ ls', c.width ≤ W) ∧
        ∃ c' ∈ ls', ∀ l ∈ c', l ∈ E := by
    intro ls₀ E hpf₀ hW₀ hnt₀ himp₀ hwid₀
    have hW_join : ∀ c ∈ ls ++ ls₀, c.width ≤ W := fun c hc =>
      (List.mem_append.1 hc).elim (hW c) (hW₀ c)
    obtain ⟨ls', hpf', hsub', hW', c', hc', hsubc⟩ :=
      exists_subclause_of_tree T₂ (hpf.append hpf₀) hW_join E
        (fun C hC hntC => by
          obtain ⟨c', hc', hs⟩ := hcov₂ C hC hntC
          exact ⟨c', List.mem_append_left ls₀ hc', hs⟩)
        hnt₀ himp₀ hwid₀
    exact ⟨ls', hpf', fun c hc => hsub' c (List.mem_append_right ls hc), hW', c', hc', hsubc⟩
  obtain ⟨ls', hpf', hsub, hW', c', hc', hsubc⟩ :=
    exists_subclause_of_tree_gen hstep_base T₁ hpf hW D [] hcov₁' (by simpa using hnt)
      (fun x hx ht₁ => himp x (by simpa using hx) ht₁) (by simpa using hwid)
  exact ⟨ls', hpf', hsub, hW', c', hc', fun l hl => by simpa using hsubc l hl⟩

private theorem extend_proof_two_premise {ψ : CNF V} {W h : ℕ}
    {ls_res : List (Clause V)} (hres_pf : ψ.IsProof ls_res) (hres_W : ∀ c ∈ ls_res, c.width ≤ W)
    {T₁ T₂ TF : DecisionTree V Bool} (hT₁d : T₁.depth ≤ h) (hT₂d : T₂.depth ≤ h)
    (hTFd : TF.depth ≤ h) (hW3 : 3 * h ≤ W)
    (hcov₁ : ∀ C ∈ dtFalseClauses T₁, (∃ x, C.eval x = false) → ∃ c' ∈ ls_res, ∀ l ∈ c', l ∈ C)
    (hcov₂ : ∀ C ∈ dtFalseClauses T₂, (∃ x, C.eval x = false) → ∃ c' ∈ ls_res, ∀ l ∈ c', l ∈ C)
    (hsem : ∀ x, T₁.eval x = true → T₂.eval x = true → TF.eval x = true) :
    ∃ ls_new, ψ.IsProof ls_new ∧ (∀ c ∈ ls_res, c ∈ ls_new) ∧ (∀ c ∈ ls_new, c.width ≤ W) ∧
      ∀ C ∈ dtFalseClauses TF, (∃ x, C.eval x = false) → ∃ c' ∈ ls_new, ∀ l ∈ c', l ∈ C := by
  have hloop : ∀ (Cs : List (Clause V)), (∀ C ∈ Cs, C ∈ dtFalseClauses TF) →
      ∀ (ls_cur : List (Clause V)), ψ.IsProof ls_cur → (∀ c ∈ ls_cur, c.width ≤ W) →
        (∀ c ∈ ls_res, c ∈ ls_cur) →
      ∃ ls', ψ.IsProof ls' ∧ (∀ c ∈ ls_cur, c ∈ ls') ∧ (∀ c ∈ ls', c.width ≤ W) ∧
        ∀ C ∈ Cs, (∃ x, C.eval x = false) → ∃ c' ∈ ls', ∀ l ∈ c', l ∈ C := by
    intro Cs
    induction Cs with
    | nil =>
      intro _ ls_cur hcur_pf hcur_W _
      exact ⟨ls_cur, hcur_pf, fun _ h => h, hcur_W, by simp⟩
    | cons C Cs ihCs =>
      intro hCs ls_cur hcur_pf hcur_W hsub_cur
      obtain ⟨ls₁', hpf₁', hsub₁', hW₁', hcovCs⟩ :=
        ihCs (fun D hD => hCs D (List.mem_cons_of_mem _ hD)) ls_cur hcur_pf hcur_W hsub_cur
      by_cases hnt : ∃ x, C.eval x = false
      · have hcov₁' : ∀ D ∈ dtFalseClauses T₁, (∃ x, D.eval x = false) →
            ∃ c' ∈ ls₁', ∀ l ∈ c', l ∈ D := fun D hD hntD => by
          obtain ⟨c', hc', hsubc⟩ := hcov₁ D hD hntD
          exact ⟨c', hsub₁' c' (hsub_cur c' hc'), hsubc⟩
        have hcov₂' : ∀ D ∈ dtFalseClauses T₂, (∃ x, D.eval x = false) →
            ∃ c' ∈ ls₁', ∀ l ∈ c', l ∈ D := fun D hD hntD => by
          obtain ⟨c', hc', hsubc⟩ := hcov₂ D hD hntD
          exact ⟨c', hsub₁' c' (hsub_cur c' hc'), hsubc⟩
        have himp : ∀ x, C.eval x = false → T₁.eval x = true → T₂.eval x = false := by
          intro x hx e₁
          rw [Bool.eq_false_iff]
          intro e₂
          have hTFt := hsem x e₁ e₂
          have hTFf := eval_eq_false_of_mem_dtFalseClauses (hCs C List.mem_cons_self) hx
          rw [hTFf] at hTFt
          exact Bool.noConfusion hTFt
        have hwid : C.width + T₁.depth + T₂.depth ≤ W := by
          have hCw := dtFalseClauses_width_le (hCs C List.mem_cons_self)
          omega
        obtain ⟨ls₂', hpf₂', hsub₂', hW₂', c', hc', hsubc⟩ :=
          exists_subclause_of_two_trees T₁ T₂ hpf₁' hW₁' C hcov₁' hcov₂' hnt himp hwid
        refine ⟨ls₂', hpf₂', fun c hc => hsub₂' c (hsub₁' c hc), hW₂', fun D hD hntD => ?_⟩
        rcases List.mem_cons.1 hD with rfl | hD
        · exact ⟨c', hc', hsubc⟩
        · obtain ⟨d', hd', hsubd⟩ := hcovCs D hD hntD
          exact ⟨d', hsub₂' d' hd', hsubd⟩
      · refine ⟨ls₁', hpf₁', hsub₁', hW₁', fun D hD hntD => ?_⟩
        rcases List.mem_cons.1 hD with rfl | hD
        · exact absurd hntD hnt
        · exact hcovCs D hD hntD
  exact hloop (dtFalseClauses TF) (fun _ h => h) ls_res hres_pf hres_W (fun _ h => h)

omit [DecidableEq V] in
private theorem bottleneck_axiom_unsat {ρ : BitString.PartialAssignment V} {c C : Clause V}
    {T : DecisionTree V Bool}
    (hTc : T.Computes fun x => DNF.eval (ρ.fill x) (c.map fun l => [l]))
    (hC : C ∈ dtFalseClauses T) (hnt : ∃ x, C.eval x = false) :
    ∀ l ∈ c.filter fun l => decide (ρ l.1 = none), l ∈ C := by
  classical
  intro l hl
  obtain ⟨hlc, hlfree⟩ := List.mem_filter.1 hl
  have hρl : ρ l.1 = none := of_decide_eq_true hlfree
  by_contra hlnotC
  obtain ⟨x, hx⟩ := hnt
  have hnot_neg : (l.1, !l.2) ∉ C := by
    intro hneg
    have hTfalse : T.eval x = false := eval_eq_false_of_mem_dtFalseClauses hC hx
    have hcfalse : c.eval (ρ.fill x) = false := by
      have h1 := hTc x
      dsimp only at h1
      rw [DNF.eval_map_singleton] at h1
      exact h1.symm.trans hTfalse
    have hxl : x l.1 = l.2 := by
      have hf : Literal.eval x (l.1, !l.2) = false := by
        rw [Bool.eq_false_iff]
        intro ht
        have hct := (Clause.eval_eq_true_iff x C).2 ⟨(l.1, !l.2), hneg, beq_iff_eq.1 ht⟩
        rw [hx] at hct
        exact Bool.noConfusion hct
      simp only [Literal.eval, beq_eq_false_iff_ne] at hf
      cases hxv : x l.1 <;> cases hl2 : l.2 <;> simp_all
    have hctrue : c.eval (ρ.fill x) = true :=
      (Clause.eval_eq_true_iff _ c).2
        ⟨l, hlc, by simp [BitString.PartialAssignment.fill_of_eq_none hρl, hxl]⟩
    rw [hcfalse] at hctrue
    exact Bool.noConfusion hctrue
  let x' := Function.update x l.1 l.2
  have hx'C : C.eval x' = false := by
    rw [Bool.eq_false_iff]
    intro hctrue
    obtain ⟨l', hl', hl'e⟩ := (Clause.eval_eq_true_iff x' C).1 hctrue
    have hne : l'.1 ≠ l.1 := by
      intro heq
      rcases l with ⟨v, b⟩
      rcases l' with ⟨u, a⟩
      dsimp only at heq hlnotC hnot_neg
      subst heq
      cases b <;> cases a <;> first | exact hlnotC hl' | exact hnot_neg hl'
    dsimp only [x'] at hl'e
    rw [Function.update_of_ne hne] at hl'e
    have hct := (Clause.eval_eq_true_iff x C).2 ⟨l', hl', hl'e⟩
    rw [hx] at hct
    exact Bool.noConfusion hct
  have hTfalse : T.eval x' = false := eval_eq_false_of_mem_dtFalseClauses hC hx'C
  have hcfalse : c.eval (ρ.fill x') = false := by
    have h1 := hTc x'
    dsimp only at h1
    rw [DNF.eval_map_singleton] at h1
    exact h1.symm.trans hTfalse
  have hctrue : c.eval (ρ.fill x') = true :=
    (Clause.eval_eq_true_iff _ c).2
      ⟨l, hlc, by simp [BitString.PartialAssignment.fill_of_eq_none hρl, x']⟩
  rw [hcfalse] at hctrue
  exact Bool.noConfusion hctrue

private theorem bottleneck_extend_step {ψ : CNF V} {W h : ℕ} {ρ : BitString.PartialAssignment V}
    {ls₁ : List (DNF V)} {ls_res : List (Clause V)} {F : DNF V}
    {T₁ T₂ TF : DecisionTree V Bool}
    (hres_pf : ψ.IsProof ls_res) (hres_W : ∀ c ∈ ls_res, c.width ≤ W)
    (hcov_prev : ∀ G ∈ ls₁, ∃ T : DecisionTree V Bool,
      T.depth ≤ h ∧ T.Computes (fun x => G.eval (ρ.fill x)) ∧
      ∀ C ∈ dtFalseClauses T, (∃ x, C.eval x = false) → ∃ c' ∈ ls_res, ∀ l ∈ c', l ∈ C)
    (hT₁d : T₁.depth ≤ h) (hT₂d : T₂.depth ≤ h) (hTFd : TF.depth ≤ h)
    (hTFc : TF.Computes fun x => F.eval (ρ.fill x)) (hW3 : 3 * h ≤ W)
    (hcov₁ : ∀ C ∈ dtFalseClauses T₁, (∃ x, C.eval x = false) → ∃ c' ∈ ls_res, ∀ l ∈ c', l ∈ C)
    (hcov₂ : ∀ C ∈ dtFalseClauses T₂, (∃ x, C.eval x = false) → ∃ c' ∈ ls_res, ∀ l ∈ c', l ∈ C)
    (hsem : ∀ x, T₁.eval x = true → T₂.eval x = true → TF.eval x = true) :
    ∃ ls_new : List (Clause V), ψ.IsProof ls_new ∧ (∀ c ∈ ls_new, c.width ≤ W) ∧
      ∀ G ∈ F :: ls₁, ∃ T : DecisionTree V Bool,
        T.depth ≤ h ∧ T.Computes (fun x => G.eval (ρ.fill x)) ∧
        ∀ C ∈ dtFalseClauses T, (∃ x, C.eval x = false) → ∃ c' ∈ ls_new, ∀ l ∈ c', l ∈ C := by
  obtain ⟨ls_new, hnew_pf, hsub_new, hnew_W, hcovF⟩ :=
    extend_proof_two_premise hres_pf hres_W hT₁d hT₂d hTFd hW3 hcov₁ hcov₂ hsem
  refine ⟨ls_new, hnew_pf, hnew_W, fun G hG => ?_⟩
  rcases List.mem_cons.1 hG with rfl | hG
  · exact ⟨TF, hTFd, hTFc, hcovF⟩
  · obtain ⟨TG, hTGd, hTGc, hcovG⟩ := hcov_prev G hG
    exact ⟨TG, hTGd, hTGc, fun C hC hnt => by
      obtain ⟨d', hd', hsubd⟩ := hcovG C hC hnt
      exact ⟨d', hsub_new d' hd', hsubd⟩⟩

private theorem bottleneck_axiom_step {φ : CNF V} {h w : ℕ} {ρ : BitString.PartialAssignment V}
    {ls₁ : List (DNF V)} {c : Clause V} {ls_res : List (Clause V)}
    (hc : c ∈ φ) (hw : ∀ d ∈ φ.restrictBy ρ, d.width ≤ w)
    (hres_pf : (φ.restrictBy ρ).IsProof ls_res)
    (hres_W : ∀ d ∈ ls_res, d.width ≤ max w (3 * h))
    (hcov_prev : ∀ G ∈ ls₁, ∃ T : DecisionTree V Bool,
      T.depth ≤ h ∧ T.Computes (fun x => G.eval (ρ.fill x)) ∧
      ∀ C ∈ dtFalseClauses T, (∃ x, C.eval x = false) → ∃ c' ∈ ls_res, ∀ l ∈ c', l ∈ C)
    {T : DecisionTree V Bool} (hTd : T.depth ≤ h)
    (hTc : T.Computes fun x => DNF.eval (ρ.fill x) (c.map fun l => [l])) :
    ∃ ls_new : List (Clause V), (φ.restrictBy ρ).IsProof ls_new ∧
      (∀ d ∈ ls_new, d.width ≤ max w (3 * h)) ∧
      ∀ F ∈ (c.map fun l => [l]) :: ls₁, ∃ T' : DecisionTree V Bool,
        T'.depth ≤ h ∧ T'.Computes (fun x => DNF.eval (ρ.fill x) F) ∧
        ∀ C ∈ dtFalseClauses T', (∃ x, C.eval x = false) → ∃ c' ∈ ls_new, ∀ l ∈ c', l ∈ C := by
  by_cases hsat : ∀ l ∈ c, ρ l.1 ≠ some l.2
  · let c_ρ : Clause V := c.filter fun l => decide (ρ l.1 = none)
    have hc_ρ_mem : c_ρ ∈ φ.restrictBy ρ := CNF.mem_restrictBy.2 ⟨c, hc, hsat, rfl⟩
    have hc_ρ_W : c_ρ.width ≤ max w (3 * h) := (hw c_ρ hc_ρ_mem).trans (le_max_left _ _)
    refine ⟨c_ρ :: ls_res, hres_pf.mem hc_ρ_mem,
      fun d hd => (List.mem_cons.1 hd).elim (fun h => h ▸ hc_ρ_W) (hres_W d), fun F hF => ?_⟩
    rcases List.mem_cons.1 hF with rfl | hF
    · exact ⟨T, hTd, hTc, fun C hC hnt =>
        ⟨c_ρ, List.mem_cons_self, bottleneck_axiom_unsat hTc hC hnt⟩⟩
    · obtain ⟨T', hTd', hTc', hcov'⟩ := hcov_prev F hF
      exact ⟨T', hTd', hTc', fun C hC hnt => by
        obtain ⟨d', hd', hsubd⟩ := hcov' C hC hnt
        exact ⟨d', List.mem_cons_of_mem _ hd', hsubd⟩⟩
  · push Not at hsat
    obtain ⟨l, hlc, hρl⟩ := hsat
    refine ⟨ls_res, hres_pf, hres_W, fun F hF => ?_⟩
    rcases List.mem_cons.1 hF with rfl | hF
    · refine ⟨T, hTd, hTc, fun C hC ⟨x, hx⟩ => ?_⟩
      have hTfalse := eval_eq_false_of_mem_dtFalseClauses hC hx
      have hctrue : c.eval (ρ.fill x) = true :=
        (Clause.eval_eq_true_iff _ c).2
          ⟨l, hlc, by simp [BitString.PartialAssignment.fill_of_eq_some hρl]⟩
      have hTtrue : T.eval x = true := by
        have h1 := hTc x
        dsimp only at h1
        rw [h1, DNF.eval_map_singleton, hctrue]
      rw [hTfalse] at hTtrue
      exact Bool.noConfusion hTtrue
    · exact hcov_prev F hF

private theorem bottleneck_build {k h w : ℕ} {φ : CNF V} {ρ : BitString.PartialAssignment V}
    (hw : ∀ c ∈ φ.restrictBy ρ, c.width ≤ w) :
    ∀ {ls₀ : List (DNF V)}, ResK.IsProof k φ ls₀ →
      (∀ F ∈ ls₀, ∃ T : DecisionTree V Bool,
        T.depth ≤ h ∧ T.Computes (fun x => F.eval (ρ.fill x))) →
      ∃ ls_res : List (Clause V), (φ.restrictBy ρ).IsProof ls_res ∧
        (∀ c ∈ ls_res, c.width ≤ max w (3 * h)) ∧
        ∀ F ∈ ls₀, ∃ T : DecisionTree V Bool,
          T.depth ≤ h ∧ T.Computes (fun x => F.eval (ρ.fill x)) ∧
          ∀ C ∈ dtFalseClauses T, (∃ x, C.eval x = false) →
            ∃ c' ∈ ls_res, ∀ l ∈ c', l ∈ C := by
  intro ls₀ hpf₀
  induction hpf₀ with
  | nil =>
    intro _
    exact ⟨[], .nil, by simp, by simp⟩
  | @axiom_ ls₁ c _ hc _ ih =>
    intro hdt₁
    obtain ⟨ls_res, hres_pf, hres_W, hcov_prev⟩ :=
      ih fun F hF => hdt₁ F (List.mem_cons_of_mem _ hF)
    obtain ⟨T, hTd, hTc⟩ := hdt₁ _ List.mem_cons_self
    exact bottleneck_axiom_step hc hw hres_pf hres_W hcov_prev hTd hTc
  | @taut ls₁ _ _ _ ih =>
    intro hdt₁
    obtain ⟨ls_res, hres_pf, hres_W, hcov_prev⟩ :=
      ih fun G hG => hdt₁ G (List.mem_cons_of_mem _ hG)
    obtain ⟨T, hTd, hTc⟩ := hdt₁ _ List.mem_cons_self
    refine ⟨ls_res, hres_pf, hres_W, fun F hF => ?_⟩
    rcases List.mem_cons.1 hF with rfl | hF
    · refine ⟨T, hTd, hTc, fun C hC ⟨x, hx⟩ => ?_⟩
      have hTfalse := eval_eq_false_of_mem_dtFalseClauses hC hx
      have hTtrue : T.eval x = true := by
        have h1 := hTc x
        dsimp only at h1
        rw [h1, DNF.eval_taut]
      rw [hTfalse] at hTtrue
      exact Bool.noConfusion hTtrue
    · exact hcov_prev F hF
  | @weaken ls₁ A F _ hA hsub _ ih =>
    intro hdt₁
    obtain ⟨ls_res, hres_pf, hres_W, hcov_prev⟩ :=
      ih fun G hG => hdt₁ G (List.mem_cons_of_mem _ hG)
    obtain ⟨TA, hTAd, hTAc, hcovA⟩ := hcov_prev A hA
    obtain ⟨TF, hTFd, hTFc⟩ := hdt₁ F List.mem_cons_self
    exact bottleneck_extend_step hres_pf hres_W hcov_prev hTAd hTAd hTFd hTFc
      (le_max_right _ _) hcovA hcovA fun x e₁ _ => by
        rw [hTFc x]
        exact DNF.eval_weaken_true hsub ((hTAc x).symm.trans e₁)
  | @andIntro ls₁ t₁ t₂ A B _ h₁ h₂ _ ih =>
    intro hdt₁
    obtain ⟨ls_res, hres_pf, hres_W, hcov_prev⟩ :=
      ih fun G hG => hdt₁ G (List.mem_cons_of_mem _ hG)
    obtain ⟨T₁, hT₁d, hT₁c, hcov₁⟩ := hcov_prev _ h₁
    obtain ⟨T₂, hT₂d, hT₂c, hcov₂⟩ := hcov_prev _ h₂
    obtain ⟨TF, hTFd, hTFc⟩ := hdt₁ _ List.mem_cons_self
    exact bottleneck_extend_step hres_pf hres_W hcov_prev hT₁d hT₂d hTFd hTFc
      (le_max_right _ _) hcov₁ hcov₂ fun x e₁ e₂ => by
        rw [hTFc x]
        exact DNF.eval_andIntro_true ((hT₁c x).symm.trans e₁) ((hT₂c x).symm.trans e₂)
  | @cut ls₁ t A B _ h₁ h₂ ih =>
    intro hdt₁
    obtain ⟨ls_res, hres_pf, hres_W, hcov_prev⟩ :=
      ih fun G hG => hdt₁ G (List.mem_cons_of_mem _ hG)
    obtain ⟨T₁, hT₁d, hT₁c, hcov₁⟩ := hcov_prev _ h₁
    obtain ⟨T₂, hT₂d, hT₂c, hcov₂⟩ := hcov_prev _ h₂
    obtain ⟨TF, hTFd, hTFc⟩ := hdt₁ _ List.mem_cons_self
    exact bottleneck_extend_step hres_pf hres_W hcov_prev hT₁d hT₂d hTFd hTFc
      (le_max_right _ _) hcov₁ hcov₂ fun x e₁ e₂ => by
        rw [hTFc x]
        exact DNF.eval_cut_true ((hT₁c x).symm.trans e₁) ((hT₂c x).symm.trans e₂)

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
      (fun x _ => by simpa using hTc x)
      (by simp only [Clause.width_nil, zero_add]; omega)
  have hc'_nil : c' = [] := by
    cases c' with
    | nil => rfl
    | cons l _ => exact absurd (hsubc l List.mem_cons_self) (by simp)
  exact ⟨ls_final, hfinal_pf, hc'_nil ▸ hc', hfinal_W⟩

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
  induction d with
  | axiom_ hc hax =>
    intro ls₀ h₀
    exact ⟨_, h₀.axiom_ hc hax, List.mem_cons_self, fun _ hG => List.mem_cons_of_mem _ hG⟩
  | taut v hk =>
    intro ls₀ h₀
    exact ⟨_, h₀.taut v hk, List.mem_cons_self, fun _ hG => List.mem_cons_of_mem _ hG⟩
  | weaken _ hsub hF ih =>
    intro ls₀ h₀
    obtain ⟨ls₁, h₁, hA, hmono⟩ := ih h₀
    exact ⟨_, h₁.weaken hA hsub hF, List.mem_cons_self,
      fun G hG => List.mem_cons_of_mem _ (hmono G hG)⟩
  | andIntro _ _ hlen ih₁ ih₂ =>
    intro ls₀ h₀
    obtain ⟨ls₁, h₁, hm₁, hmono₁⟩ := ih₁ h₀
    obtain ⟨ls₂, h₂, hm₂, hmono₂⟩ := ih₂ h₁
    exact ⟨_, h₂.andIntro (hmono₂ _ hm₁) hm₂ hlen, List.mem_cons_self,
      fun G hG => List.mem_cons_of_mem _ (hmono₂ G (hmono₁ G hG))⟩
  | cut _ _ ih₁ ih₂ =>
    intro ls₀ h₀
    obtain ⟨ls₁, h₁, hm₁, hmono₁⟩ := ih₁ h₀
    obtain ⟨ls₂, h₂, hm₂, hmono₂⟩ := ih₂ h₁
    exact ⟨_, h₂.cut (hmono₂ _ hm₁) hm₂, List.mem_cons_self,
      fun G hG => List.mem_cons_of_mem _ (hmono₂ G (hmono₁ G hG))⟩

/-- Every tree-like `Res(k)` derivation embeds into a DAG-like `Res(k)` proof. -/
theorem TreeDerivation.exists_isProof {k : ℕ} {φ : CNF V} {F : DNF V}
    (d : TreeDerivation k φ F) : ∃ ls, IsProof k φ ls ∧ F ∈ ls := by
  obtain ⟨ls, hls, hF, -⟩ := d.extend_isProof .nil
  exact ⟨ls, hls, hF⟩

/-- Every tree-like `Res(k)` derivation has at least one leaf. -/
theorem TreeDerivation.one_le_leafCount {k : ℕ} {φ : CNF V} {F : DNF V}
    (d : TreeDerivation k φ F) : 1 ≤ d.leafCount := by
  induction d with
  | axiom_ _ _ => exact le_rfl
  | taut _ _ => exact le_rfl
  | weaken _ _ _ ih => exact ih
  | andIntro _ _ _ ih₁ _ =>
    simp only [leafCount]
    omega
  | cut _ _ ih₁ _ =>
    simp only [leafCount]
    omega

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
  obtain ⟨hMext, hMsz⟩ := PartialMatching.mem_extensions_iff.1 hM
  exact ⟨M, hMext, by simpa using hMsz⟩

private theorem exists_ext_force_pair {m n : ℕ} (ρ M : PartialMatching (bipartiteGraph m n))
    (hMext : M.Extends ρ) {i : Fin m} {j : Fin n}
    (hMij : M.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j))) :
    ∃ ρ' : PartialMatching (bipartiteGraph m n), ρ'.Extends ρ ∧ M.Extends ρ' ∧
      ρ'.size ≤ ρ.size + 1 ∧ ρ'.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j)) := by
  by_cases hρi : ρ.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j))
  · exact ⟨ρ, PartialMatching.Extends.refl ρ, hMext, by omega, hρi⟩
  · have hi_none := hMext.toFun_eq_none_of_ne hMij hρi
    have hj_none :=
      (PartialMatching.Consistent.of_extends hMext (.refl M)).toFun_partner_none hMij hi_none
    have hadj := M.adj hMij
    exact ⟨ρ.insertEdge _ _ hadj hi_none hj_none,
      PartialMatching.extends_insertEdge hadj hi_none hj_none,
      hMext.of_insertEdge_eq hadj hi_none hj_none hMij,
      (PartialMatching.size_insertEdge ρ hadj hi_none hj_none).le,
      PartialMatching.insertEdge_toFun_left ρ hadj hi_none hj_none⟩

private theorem exists_ext_force_lit_true {m n : ℕ} (ρ M : PartialMatching (bipartiteGraph m n))
    (hMext : M.Extends ρ) (hMsz : M.size = n) (l : Literal (Fin m × Fin n))
    (hl : Literal.eval (matchingAssign M) l = true) :
    ∃ ρ' : PartialMatching (bipartiteGraph m n), ρ'.Extends ρ ∧ M.Extends ρ' ∧
      ρ'.size ≤ ρ.size + 1 ∧
      ∀ M' : PartialMatching (bipartiteGraph m n), M'.Extends ρ' → M'.size = n →
        Literal.eval (matchingAssign M') l = true := by
  rcases l with ⟨⟨i, j⟩, b⟩
  cases b with
  | true =>
    have hMij : M.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j)) := by
      simpa [Literal.eval, matchingAssign] using hl
    obtain ⟨ρ', h1, h2, hsz, hρ'⟩ := exists_ext_force_pair ρ M hMext hMij
    exact ⟨ρ', h1, h2, hsz, fun M' hM' _ => by
      simp [Literal.eval, matchingAssign, hM' _ _ hρ']⟩
  | false =>
    have hMne : M.toFun (toLex (Sum.inl i)) ≠ some (toLex (Sum.inr j)) := by
      simpa [Literal.eval, matchingAssign] using hl
    have hj_ne_none : M.toFun (toLex (Sum.inr j)) ≠ none := by
      intro hnone
      have hcard := M.card_freeRight_add_size
      have hpos : 0 < M.freeRight.card :=
        Finset.card_pos.2 ⟨j, PartialMatching.mem_freeRight_iff.2 hnone⟩
      omega
    obtain ⟨u, hMu⟩ := Option.ne_none_iff_exists'.1 hj_ne_none
    obtain ⟨i', rfl⟩ := bipartiteGraph_adj_inr_iff.1 (M.adj hMu)
    have hMi' := M.symm hMu
    have hi'_ne : i' ≠ i := fun heq => hMne (heq ▸ hMi')
    obtain ⟨ρ', h1, h2, hsz, hρ'⟩ := exists_ext_force_pair ρ M hMext hMi'
    exact ⟨ρ', h1, h2, hsz, fun M' hM' _ => by
      have hM'ne : M'.toFun (toLex (Sum.inl i)) ≠ some (toLex (Sum.inr j)) := fun h =>
        hi'_ne (Sum.inl.inj (toLex.injective (M'.inj (hM' _ _ hρ') h)))
      simp [Literal.eval, matchingAssign, hM'ne]⟩

private theorem exists_ext_force_term_true {m n : ℕ} (ρ M : PartialMatching (bipartiteGraph m n))
    (hMext : M.Extends ρ) (hMsz : M.size = n) (t : Term (Fin m × Fin n))
    (ht : t.eval (matchingAssign M) = true) :
    ∃ ρ₁ : PartialMatching (bipartiteGraph m n), ρ₁.Extends ρ ∧ M.Extends ρ₁ ∧
      ρ₁.size ≤ ρ.size + t.length ∧
      ∀ M' : PartialMatching (bipartiteGraph m n), M'.Extends ρ₁ → M'.size = n →
        t.eval (matchingAssign M') = true := by
  induction t generalizing ρ with
  | nil => exact ⟨ρ, PartialMatching.Extends.refl ρ, hMext, by simp, fun _ _ _ => rfl⟩
  | cons l t ih =>
    simp only [Term.eval_cons, Bool.and_eq_true] at ht
    obtain ⟨ρ', hρ'ext, hMext', hρ'sz, hl_true⟩ :=
      exists_ext_force_lit_true ρ M hMext hMsz l ht.1
    obtain ⟨ρ₁, hρ₁ext, hMext₁, hρ₁sz, ht_true⟩ := ih ρ' hMext' ht.2
    refine ⟨ρ₁, hρ₁ext.trans hρ'ext, hMext₁, by simp only [List.length_cons]; omega,
      fun M' hM' hM'sz => ?_⟩
    rw [Term.eval_cons, Bool.and_eq_true]
    exact ⟨hl_true M' (hM'.trans hρ₁ext) hM'sz, ht_true M' hM' hM'sz⟩

private theorem exists_ext_force_lit_false {m n : ℕ} {ρ : PartialMatching (bipartiteGraph m n)}
    {l : Literal (Fin m × Fin n)}
    (hnot : ∃ M : PartialMatching (bipartiteGraph m n), M.Extends ρ ∧ M.size = n ∧
      Literal.eval (matchingAssign M) l = false) :
    ∃ ρ₂ : PartialMatching (bipartiteGraph m n), ρ₂.Extends ρ ∧ ρ₂.size ≤ ρ.size + 1 ∧
      ∀ M' : PartialMatching (bipartiteGraph m n), M'.Extends ρ₂ → M'.size = n →
        Literal.eval (matchingAssign M') l = false := by
  obtain ⟨M, hMext, hMsz, hMf⟩ := hnot
  have hneg : Literal.eval (matchingAssign M) (l.1, !l.2) = true := by
    simp only [Literal.eval] at hMf ⊢
    cases h1 : matchingAssign M l.1 <;> cases h2 : l.2 <;> simp_all
  obtain ⟨ρ₂, h1, _, hsz, htrue⟩ := exists_ext_force_lit_true ρ M hMext hMsz (l.1, !l.2) hneg
  refine ⟨ρ₂, h1, hsz, fun M' hM' hM'sz => ?_⟩
  have ht := htrue M' hM' hM'sz
  simp only [Literal.eval] at ht ⊢
  cases h3 : matchingAssign M' l.1 <;> cases h4 : l.2 <;> simp_all

private theorem egm_bernoulli_step {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ k + (k : ℝ) / (k + 1 : ℝ) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbase : (k : ℝ) / (k + 1 : ℝ) = 1 + (-(1 / ((k : ℝ) + 1))) := by
    field_simp
    ring
  have hge : (-2 : ℝ) ≤ -(1 / ((k : ℝ) + 1)) := by
    have hle1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hk1_pos]
      linarith
    linarith
  have hbern := one_add_mul_le_pow hge k
  rw [← hbase] at hbern
  have hsimp : (1 : ℝ) + (k : ℝ) * (-(1 / ((k : ℝ) + 1))) + (k : ℝ) / ((k : ℝ) + 1) = 1 := by
    field_simp
    ring
  linarith

private theorem egm_combine_bernoulli {k r r₁ r₂ : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hr₁ : r - k ≤ r₁) (hr₂ : r - 1 ≤ r₂) {a b : ℝ}
    (ha : (((k : ℝ) + 1) / (k : ℝ)) ^ r₂ ≤ a)
    (hb : (((k : ℝ) + 1) / (k : ℝ)) ^ r₁ ≤ b) :
    (((k : ℝ) + 1) / (k : ℝ)) ^ r ≤ a + b := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set q : ℝ := ((k : ℝ) + 1) / (k : ℝ)
  set invq : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  have hq_ge : (1 : ℝ) ≤ q := by
    rw [one_le_div hk_pos]
    linarith
  have hq_inv : invq * q = 1 := by
    dsimp only [q, invq]
    field_simp
  have h1 : invq * q ^ r ≤ q ^ r₂ := by
    have hpow : q ^ (r - 1) ≤ q ^ r₂ := pow_le_pow_right₀ hq_ge hr₂
    have heq : invq * q ^ r = q ^ (r - 1) := by
      have hr' : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr', pow_succ, mul_comm (q ^ (r - 1)) q, ← mul_assoc, hq_inv, one_mul]
    rw [heq]
    exact hpow
  have hk' : invq ^ k * q ^ r ≤ q ^ r₁ := by
    by_cases hrk : k ≤ r
    · have hpow : q ^ (r - k) ≤ q ^ r₁ := pow_le_pow_right₀ hq_ge hr₁
      have heq : invq ^ k * q ^ r = q ^ (r - k) := by
        have hr' : r = (r - k) + k := by omega
        conv_lhs =>
          rw [hr', pow_add, mul_left_comm, ← mul_pow, hq_inv, one_pow, mul_one]
      rw [heq]
      exact hpow
    · have h1le : (1 : ℝ) ≤ q ^ r₁ := one_le_pow₀ hq_ge
      have hle1 : invq ^ k * q ^ r ≤ 1 := by
        have hk'' : k = (k - r) + r := by omega
        conv_lhs => rw [hk'', pow_add, mul_assoc, ← mul_pow, hq_inv, one_pow, mul_one]
        exact pow_le_one₀ (by positivity)
          (by
            dsimp only [invq]
            rw [div_le_one (by positivity)]
            linarith)
      exact hle1.trans h1le
  have hbern : (1 : ℝ) ≤ invq ^ k + invq := egm_bernoulli_step hk
  have hpow_nonneg : (0 : ℝ) ≤ q ^ r := by positivity
  have hsum := mul_le_mul_of_nonneg_right hbern hpow_nonneg
  simp only [one_mul, add_mul] at hsum
  linarith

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
  · by_cases hall : ∀ M : PartialMatching (bipartiteGraph m n), M.Extends ρ → M.size = n →
        t.eval (matchingAssign M) = false
    · exact (h_false ρ (PartialMatching.Extends.refl ρ) hall).trans
        (by exact_mod_cast Nat.le_add_right a b)
    · push Not at hall
      obtain ⟨M_t, hMt_ext, hMt_sz, hMt_true⟩ := hall
      have hMt_t : Term.eval (matchingAssign M_t) t.dedup = true := by
        rw [Term.eval_dedup]
        exact Bool.eq_true_of_not_eq_false hMt_true
      obtain ⟨ρ₁, hρ₁_ext, _, hρ₁_sz_dedup, hρ₁_true_dedup⟩ :=
        exists_ext_force_term_true ρ M_t hMt_ext hMt_sz t.dedup hMt_t
      have hρ₁_sz : ρ₁.size ≤ ρ.size + t.toFinset.card := by
        rwa [← List.card_toFinset] at hρ₁_sz_dedup
      have hρ₁_true : ∀ M' : PartialMatching (bipartiteGraph m n), M'.Extends ρ₁ → M'.size = n →
          t.eval (matchingAssign M') = true := fun M' hM' hM'sz => by
        rw [← Term.eval_dedup]
        exact hρ₁_true_dedup M' hM' hM'sz
      by_cases hall_true : ∀ l ∈ t, ∀ M : PartialMatching (bipartiteGraph m n),
          M.Extends ρ → M.size = n → Literal.eval (matchingAssign M) l = true
      · exact (h_true ρ (PartialMatching.Extends.refl ρ) fun M hM hMsz =>
          (Term.eval_eq_true_iff _ _).2 fun l hl => beq_iff_eq.1 (hall_true l hl M hM hMsz)).trans
          (by exact_mod_cast Nat.le_add_left b a)
      · push Not at hall_true
        obtain ⟨l, hl, M_f, hMf_ext, hMf_sz, hMf_ne⟩ := hall_true
        obtain ⟨ρ₂, hρ₂_ext, hρ₂_sz, hρ₂_false⟩ :=
          exists_ext_force_lit_false ⟨M_f, hMf_ext, hMf_sz, Bool.eq_false_iff.2 hMf_ne⟩
        have hρ₂_tf : ∀ M : PartialMatching (bipartiteGraph m n), M.Extends ρ₂ → M.size = n →
            t.eval (matchingAssign M) = false := fun M hM hMsz => by
          rw [Bool.eq_false_iff]
          intro htt
          have hlf : Literal.eval (matchingAssign M) l = true :=
            beq_iff_eq.2 ((Term.eval_eq_true_iff _ _).1 htt l hl)
          rw [hρ₂_false M hM hMsz] at hlf
          exact Bool.noConfusion hlf
        push_cast
        exact egm_combine_bernoulli hk (by omega) (by omega) (by omega)
          (h_false ρ₂ hρ₂_ext hρ₂_tf) (h_true ρ₁ hρ₁_ext hρ₁_true)

private theorem egm_axiom_contradiction {k m n : ℕ} (hk : 1 ≤ k) (hnm : n < m)
    {c : Clause (Fin m × Fin n)} (hc : c ∈ CNF.pigeonhole m n)
    {ρ : PartialMatching (bipartiteGraph m n)} (hsmall : ¬ n - k ≤ ρ.size)
    (hF : AllFullExtFalsify ρ (c.map fun l => [l])) : False := by
  rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
  · cases hi : ρ.toFun (toLex (Sum.inl i)) with
    | some v =>
      obtain ⟨j, rfl⟩ := bipartiteGraph_adj_inl_iff.1 (ρ.adj hi)
      obtain ⟨M, hMext, hMsz⟩ := exists_full_extension hnm.le ρ
      have htrue : (CNF.pigeonClause n i).eval (matchingAssign M) = true :=
        (CNF.eval_pigeonClause (matchingAssign M) i).2
          ⟨j, by simp [matchingAssign, hMext _ _ hi]⟩
      have hfalse := hF M hMext hMsz
      rw [DNF.eval_map_singleton, htrue] at hfalse
      exact Bool.noConfusion hfalse
    | none =>
      have hfh_pos : 0 < ρ.freeRight.card := by
        have := ρ.card_freeRight_add_size
        omega
      obtain ⟨j, hj⟩ := Finset.card_pos.1 hfh_pos
      have hj_free := PartialMatching.mem_freeRight_iff.1 hj
      have hadj := bipartiteGraph_adj_inl_inr i j
      let ρ' := ρ.insertEdge _ _ hadj hi hj_free
      obtain ⟨M, hMext, hMsz⟩ := exists_full_extension hnm.le ρ'
      have hMext' : M.Extends ρ :=
        hMext.trans (PartialMatching.extends_insertEdge hadj hi hj_free)
      have hMij : M.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j)) :=
        hMext _ _ (PartialMatching.insertEdge_toFun_left ρ hadj hi hj_free)
      have htrue : (CNF.pigeonClause n i).eval (matchingAssign M) = true :=
        (CNF.eval_pigeonClause (matchingAssign M) i).2 ⟨j, by simp [matchingAssign, hMij]⟩
      have hfalse := hF M hMext' hMsz
      rw [DNF.eval_map_singleton, htrue] at hfalse
      exact Bool.noConfusion hfalse
  · obtain ⟨M, hMext, hMsz⟩ := exists_full_extension hnm.le ρ
    have hfalse := hF M hMext hMsz
    rw [DNF.eval_map_singleton] at hfalse
    have htrue : (CNF.holeClause i i' j).eval (matchingAssign M) = true := by
      rw [CNF.eval_holeClause]
      by_cases h1 : M.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j))
      · right
        have h2 : M.toFun (toLex (Sum.inl i')) ≠ some (toLex (Sum.inr j)) := fun h =>
          hii'.ne (Sum.inl.inj (toLex.injective (M.inj h1 h)))
        simp [matchingAssign, h2]
      · left
        simp [matchingAssign, h1]
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

private theorem egm_potential_le_leafCount {k m n : ℕ} (hk : 1 ≤ k) (hnm : n < m)
    {F : DNF (Fin m × Fin n)} (d : TreeDerivation k (CNF.pigeonhole m n) F) :
    ∀ (ρ : PartialMatching (bipartiteGraph m n)), AllFullExtFalsify ρ F →
      (((k : ℝ) + 1) / (k : ℝ)) ^ (n - k - ρ.size) ≤ (d.leafCount : ℝ) := by
  induction d with
  | @axiom_ c hc _ =>
    intro ρ hF
    by_cases hbig : n - k ≤ ρ.size
    · rw [Nat.sub_eq_zero_of_le hbig, pow_zero]
      simp [TreeDerivation.leafCount]
    · exact (egm_axiom_contradiction hk hnm hc hbig hF).elim
  | taut _ _ =>
    intro ρ hF
    obtain ⟨M, hMext, hMsz⟩ := exists_full_extension hnm.le ρ
    have hfalse := hF M hMext hMsz
    rw [DNF.eval_taut] at hfalse
    exact Bool.noConfusion hfalse
  | weaken _ hsub _ ih =>
    intro ρ hF
    refine ih ρ fun M hMext hMsz => ?_
    rw [Bool.eq_false_iff]
    intro hAt
    obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff _ _).1 hAt
    obtain ⟨t', ht'F, hsub_t⟩ := hsub t ht
    have hFt := (DNF.eval_eq_true_iff _ _).2 ⟨t', ht'F, Term.eval_of_subset hsub_t hte⟩
    rw [hF M hMext hMsz] at hFt
    exact Bool.noConfusion hFt
  | @andIntro t₁ t₂ A B d₁ d₂ hlen ih₁ ih₂ =>
    intro ρ hF
    have ht₁_le : t₁.toFinset.card ≤ k :=
      (Finset.card_le_card fun l hl =>
        List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 hl))).trans hlen
    exact egm_split_term hk ρ t₁ ht₁_le d₁.one_le_leafCount d₂.one_le_leafCount
      (fun ρ' hρ' ht₁f => ih₁ ρ' fun M hM hMsz => by
        have h := hF M (hM.trans hρ') hMsz
        simp only [DNF.eval_cons, DNF.eval_append, Bool.or_eq_false_iff] at h ⊢
        exact ⟨ht₁f M hM hMsz, h.2.1⟩)
      (fun ρ' hρ' ht₁t => ih₂ ρ' fun M hM hMsz => by
        have h := hF M (hM.trans hρ') hMsz
        simp only [DNF.eval_cons, DNF.eval_append, Term.eval_append, Bool.or_eq_false_iff,
          Bool.and_eq_false_iff] at h ⊢
        rcases h.1 with hf | hf
        · rw [ht₁t M hM hMsz] at hf
          exact Bool.noConfusion hf
        · exact ⟨hf, h.2.2⟩)
  | @cut t A B d₁ d₂ ih₁ ih₂ =>
    intro ρ hF
    have ht_le : t.toFinset.card ≤ k := (max_le_iff.1 d₁.termWidth_le).1
    exact egm_split_term hk ρ t ht_le d₁.one_le_leafCount d₂.one_le_leafCount
      (fun ρ' hρ' htf => ih₁ ρ' fun M hM hMsz => by
        have h := hF M (hM.trans hρ') hMsz
        simp only [DNF.eval_cons, DNF.eval_append, Bool.or_eq_false_iff] at h ⊢
        exact ⟨htf M hM hMsz, h.1⟩)
      (fun ρ' hρ' htt => ih₂ ρ' fun M hM hMsz => by
        have h := hF M (hM.trans hρ') hMsz
        simp only [DNF.eval_append, DNF.eval_map_singleton, Term.eval_negate,
          Bool.or_eq_false_iff] at h ⊢
        exact ⟨by simp [htt M hM hMsz], h.2⟩)

private theorem no_zero_treeDerivation_pigeonhole {m n : ℕ} (hn : 1 ≤ n)
    {F : DNF (Fin m × Fin n)} (d : TreeDerivation 0 (CNF.pigeonhole m n) F) : False := by
  induction d with
  | @axiom_ c hc hax =>
    rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, _, rfl⟩
    · have hmem : [((i, ⟨0, hn⟩), true)] ∈ (CNF.pigeonClause n i).map fun l => [l] :=
        List.mem_map.2 ⟨((i, ⟨0, hn⟩), true),
          List.mem_map.2 ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩, rfl⟩
      have hcard := DNF.termWidth_le_iff.1 hax _ hmem
      simp at hcard
    · have hmem : [((i, j), false)] ∈ (CNF.holeClause i i' j).map fun l => [l] :=
        List.mem_map.2 ⟨((i, j), false), List.mem_cons_self, rfl⟩
      have hcard := DNF.termWidth_le_iff.1 hax _ hmem
      simp at hcard
  | taut _ hk => omega
  | weaken _ _ _ ih => exact ih
  | andIntro _ _ _ ih₁ _ => exact ih₁
  | cut _ _ ih₁ _ => exact ih₁

/-- **Exponential tree-like `Res(k)` lower bound on arbitrary weak `PHP^m_n`** (cf.
[EstebanGalesiMessner2004]): for every `k ≥ 1` and all `m, n`, every tree-like `Res(k)` refutation
of `CNF.pigeonhole m n` has at least `((k + 1) / k) ^ (n - k)` leaves (independent of `m`; the
condition `n < m` follows automatically from soundness and `CNF.satisfiable_pigeonhole_iff`). -/
theorem TreeDerivation.pigeonhole_leafCount_ge {k m n : ℕ} (hk : 1 ≤ k)
    (d : TreeDerivation k (CNF.pigeonhole m n) []) :
    (((k : ℝ) + 1) / (k : ℝ)) ^ (n - k) ≤ (d.leafCount : ℝ) := by
  have hnm : n < m := by
    by_contra! hmn
    obtain ⟨σ, hσ⟩ := CNF.satisfiable_pigeonhole_iff.2 hmn
    exact Bool.noConfusion (d.sound hσ)
  have h := egm_potential_le_leafCount hk hnm d PartialMatching.empty (fun _ _ _ => rfl)
  simpa using h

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
  · have h := d.pigeonhole_leafCount_ge hk
    have hk_pos : (0 : ℝ) < (k : ℝ) ^ (n - k) := by positivity
    have hmul : (((k : ℝ) + 1) / (k : ℝ)) ^ (n - k) * (k : ℝ) ^ (n - k) ≤
        (d.leafCount : ℝ) * (k : ℝ) ^ (n - k) :=
      mul_le_mul_of_nonneg_right h hk_pos.le
    rw [div_pow, div_mul_cancel₀ _ hk_pos.ne', mul_comm (d.leafCount : ℝ)] at hmul
    exact_mod_cast hmul

end WeakPHP

end ResK

end Cslib.Logic.PL
