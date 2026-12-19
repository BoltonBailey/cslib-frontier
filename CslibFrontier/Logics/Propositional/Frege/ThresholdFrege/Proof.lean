/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Formula
public import CslibFrontier.Logics.Propositional.LineProof

/-!
# One-sided Tait-style `TC⁰`-Frege (`TC0Frege`): rules, soundness, `DMFrege` embedding, and CNF
completeness

This module defines the one-sided Tait-style bounded-depth threshold Frege proof system
(`Cslib.Logic.PL.TC0Frege.IsProof`) directly via `Cslib.Logic.PL.LineProof` over
`Cslib.Logic.PL.TC0Frege.rules`, extending `PHP.DMFrege` with six one-sided recursive defining
axiom schemata for `TCFormula.atLeast`, and proves soundness, exact depth- and size-preserving
embedding of `PHP.DMFrege`, depth-`1` linear-line simulation of Resolution, and depth-`1`
refutational completeness on CNFs.

## Model, resource conventions, and source attribution

* **Proof system (`TC0Frege.IsProof` / `TC0Frege.rules`):** One-sided Tait-style disjunction
  calculus over ordered-input `TCFormula`s with pushed-down negation, extending
  `PHP.DMFrege.IsProof` (`excludedMiddle`, `weaken`, `orMerge`, `orUnmerge`, `andIntro`, `cut`)
  with six one-sided recursive threshold axiom schemata (`atLeastZero`, `atLeastNil`,
  `atLeastConsIntroRight`, `atLeastConsIntroLeft`, `atLeastConsElimHead`, `atLeastConsElimTail`).
  `TC0Frege.IsProof` is defined directly as
  `Cslib.Logic.PL.LineProof (TC0Frege.rules V) {f | f ∈ Γ} L`, supplying soundness
  (`TC0Frege.IsProof.eval`), linear-line depth-`1` simulation of Resolution via
  `CNF.IsProof.dmFrege` (`CNF.IsProof.tc0frege`), and depth-`1` completeness on unsatisfiable CNFs
  (`CNF.exists_tc0frege_refutation_iff_not_satisfiable`).
* **Resource conventions:** `TCFormula.subSize` counts syntax-tree nodes treating each indexed
  threshold gate `atLeast k fs` as a single symbol, `TC0Frege.proofSize` sums `TCFormula.subSize`
  over all lines of a proof, and `TCFormula.depth` counts nesting of non-empty connectives.
* **Source attribution:** The threshold-Frege calculus and its recursive threshold axiomatization
  are inspired by [Bonet, Pitassi, and Raz][BonetPitassiRaz2000] (§2, Definitions 2.1–2.2,
  pp. 1944–1945), which defines a two-sided calculus with unordered multiset gate inputs, separate
  negation and binary parity (`⊕_0`, `⊕_1`) connectives, and left/right threshold inference rules
  rather than this one-sided Tait-style presentation.

## Main definitions

* `Cslib.Logic.PL.TC0Frege.IsRule`, `Cslib.Logic.PL.TC0Frege.rules`,
  `Cslib.Logic.PL.TC0Frege.IsProof`: one-sided Tait-style `TC⁰`-Frege rules and `LineProof`-backed
  derivations.
* `Cslib.Logic.PL.TC0Frege.proofSize`, `Cslib.Logic.PL.TC0Frege.RefutableInDepthAndSize`: total
  syntax-tree node count and bounded-depth/bounded-size refutability.

## Main results

* `Cslib.Logic.PL.TC0Frege.rules_sound`, `Cslib.Logic.PL.TC0Frege.IsProof.eval`,
  `Cslib.Logic.PL.TC0Frege.RefutableInDepthAndSize.not_exists_eval`: soundness of `TC0Frege`.
* `Cslib.Logic.PL.PHP.DMFrege.IsProof.toTC0Frege`: exact embedding of `AC⁰`-Frege (`PHP.DMFrege`)
  into `TC0Frege` preserving depth and total tree-node size.
* `Cslib.Logic.PL.CNF.not_satisfiable_of_tc0frege`, `Cslib.Logic.PL.CNF.IsProof.tc0frege`,
  `Cslib.Logic.PL.CNF.exists_tc0frege_refutation_iff_not_satisfiable`: CNF soundness, depth-`1`
  linear-line simulation of Resolution, and depth-`1` completeness on unsatisfiable CNFs.

## References

* [M. L. Bonet, T. Pitassi, R. Raz, *On interpolation and automatization for Frege systems*]
  [BonetPitassiRaz2000]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Logic.PL.PHP

namespace TC0Frege

variable {V : Type*}

/-- Inference rules and zero-premise axiom schemata of one-sided Tait-style `TC0Frege` presented as
`Cslib.Logic.PL.LineRule`s. Extends `PHP.DMFrege` with six one-sided recursive defining axiom
schemata for `TCFormula.atLeast`, inspired by [Bonet, Pitassi, and Raz][BonetPitassiRaz2000] (§2,
Definitions 2.1–2.2; see the module docstring for the differences from their two-sided
unordered-multiset calculus with separate negation and binary parity `⊕_0, ⊕_1`). -/
inductive IsRule : LineRule (TCFormula V) → Prop
  /-- Excluded middle axiom `f ∨ ¬f`. -/
  | excludedMiddle (f : TCFormula V) : IsRule ⟨[], .or [f, f.neg]⟩
  /-- Weakening, permutation, and contraction of a disjunction. -/
  | weaken {fs gs : List (TCFormula V)} (hsub : ∀ x ∈ fs, x ∈ gs) : IsRule ⟨[.or fs], .or gs⟩
  /-- Disjunction merge. -/
  | orMerge (fs₁ fs₂ fs₃ : List (TCFormula V)) :
      IsRule ⟨[.or (fs₁ ++ [.or fs₂] ++ fs₃)], .or (fs₁ ++ fs₂ ++ fs₃)⟩
  /-- Disjunction unmerge. -/
  | orUnmerge (fs₁ fs₂ fs₃ : List (TCFormula V)) :
      IsRule ⟨[.or (fs₁ ++ fs₂ ++ fs₃)], .or (fs₁ ++ [.or fs₂] ++ fs₃)⟩
  /-- Conjunction introduction with side disjuncts `fs`. -/
  | andIntro (fs gs : List (TCFormula V)) :
      IsRule ⟨gs.map fun g => .or (g :: fs), .or (.and gs :: fs)⟩
  /-- Cut rule. -/
  | cut (fs gs : List (TCFormula V)) (a : TCFormula V) :
      IsRule ⟨[.or (a :: fs), .or (a.neg :: gs)], .or (fs ++ gs)⟩
  /-- Threshold base axiom `Th₀(fs)`. -/
  | atLeastZero (fs : List (TCFormula V)) : IsRule ⟨[], .or [.atLeast 0 fs]⟩
  /-- Threshold base axiom `¬Th_{k+1}([])`. -/
  | atLeastNil (k : ℕ) : IsRule ⟨[], .or [(TCFormula.atLeast (k + 1) []).neg]⟩
  /-- Threshold recursive intro (right). -/
  | atLeastConsIntroRight (k : ℕ) (a : TCFormula V) (fs : List (TCFormula V)) :
      IsRule ⟨[], .or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)]⟩
  /-- Threshold recursive intro (left). -/
  | atLeastConsIntroLeft (k : ℕ) (a : TCFormula V) (fs : List (TCFormula V)) :
      IsRule ⟨[], .or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)]⟩
  /-- Threshold recursive elim (head). -/
  | atLeastConsElimHead (k : ℕ) (a : TCFormula V) (fs : List (TCFormula V)) :
      IsRule ⟨[], .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, a]⟩
  /-- Threshold recursive elim (tail). -/
  | atLeastConsElimTail (k : ℕ) (a : TCFormula V) (fs : List (TCFormula V)) :
      IsRule ⟨[],
        .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, .atLeast k fs]⟩

/-- The rule set of `TC0Frege` as a `Set (LineRule (TCFormula V))`. -/
@[expose] def rules (V : Type*) : Set (LineRule (TCFormula V)) :=
  {r | IsRule r}

/-- One-sided Tait-style **threshold Frege (`TC⁰`-Frege)** proof system, defined directly as a
`Cslib.Logic.PL.LineProof` over `TC0Frege.rules` listed from the last line to the first. -/
@[expose] def IsProof (Γ L : List (TCFormula V)) : Prop :=
  LineProof (rules V) {f | f ∈ Γ} L

/-- The empty `TC0Frege` proof. -/
theorem IsProof.nil {Γ : List (TCFormula V)} : IsProof Γ [] :=
  LineProof.nil

/-- A hypothesis from `Γ`. -/
theorem IsProof.hyp {Γ L : List (TCFormula V)} {f : TCFormula V}
    (h : IsProof Γ L) (hf : f ∈ Γ) : IsProof Γ (f :: L) :=
  LineProof.hyp h hf

/-- Excluded middle axiom `f ∨ ¬f`. -/
theorem IsProof.excludedMiddle {Γ L : List (TCFormula V)} (h : IsProof Γ L) (f : TCFormula V) :
    IsProof Γ (.or [f, f.neg] :: L) :=
  LineProof.step h (IsRule.excludedMiddle f) (by simp)

/-- Arbitrary-arity weakening, permutation, and contraction of a disjunction. -/
theorem IsProof.weaken {Γ L : List (TCFormula V)} {fs gs : List (TCFormula V)}
    (h : IsProof Γ L) (hmem : .or fs ∈ L) (hsub : ∀ x ∈ fs, x ∈ gs) :
    IsProof Γ (.or gs :: L) :=
  LineProof.step h (IsRule.weaken hsub) (by simp [hmem])

/-- Merging a nested disjunction `fs₁ ∨ (⋁ fs₂) ∨ fs₃ ⊢ fs₁ ∨ fs₂ ∨ fs₃`. -/
theorem IsProof.orMerge {Γ L : List (TCFormula V)} {fs₁ fs₂ fs₃ : List (TCFormula V)}
    (h : IsProof Γ L) (hmem : .or (fs₁ ++ [.or fs₂] ++ fs₃) ∈ L) :
    IsProof Γ (.or (fs₁ ++ fs₂ ++ fs₃) :: L) :=
  LineProof.step h (IsRule.orMerge fs₁ fs₂ fs₃) fun _ hp => (List.mem_singleton.mp hp) ▸ hmem

/-- Unmerging a disjunction `fs₁ ∨ fs₂ ∨ fs₃ ⊢ fs₁ ∨ (⋁ fs₂) ∨ fs₃`. -/
theorem IsProof.orUnmerge {Γ L : List (TCFormula V)} {fs₁ fs₂ fs₃ : List (TCFormula V)}
    (h : IsProof Γ L) (hmem : .or (fs₁ ++ fs₂ ++ fs₃) ∈ L) :
    IsProof Γ (.or (fs₁ ++ [.or fs₂] ++ fs₃) :: L) :=
  LineProof.step h (IsRule.orUnmerge fs₁ fs₂ fs₃) fun _ hp => (List.mem_singleton.mp hp) ▸ hmem

/-- Unbounded-fan-in conjunction introduction with arbitrary side disjuncts `fs`. -/
theorem IsProof.andIntro {Γ L : List (TCFormula V)} {fs gs : List (TCFormula V)}
    (h : IsProof Γ L) (hprem : ∀ g ∈ gs, .or (g :: fs) ∈ L) :
    IsProof Γ (.or (.and gs :: fs) :: L) :=
  LineProof.step h (IsRule.andIntro fs gs) fun _ hp => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    exact hprem g hg

/-- Cut rule: from `a ∨ fs` and `¬a ∨ gs`, infer `fs ∨ gs`. -/
theorem IsProof.cut {Γ L : List (TCFormula V)} {fs gs : List (TCFormula V)} {a : TCFormula V}
    (h : IsProof Γ L) (h1 : .or (a :: fs) ∈ L) (h2 : .or (a.neg :: gs) ∈ L) :
    IsProof Γ (.or (fs ++ gs) :: L) :=
  LineProof.step h (IsRule.cut fs gs a) (by simp [h1, h2])

/-- Threshold base axiom: `Th₀(fs)` always holds. -/
theorem IsProof.atLeastZero {Γ L : List (TCFormula V)} (h : IsProof Γ L)
    (fs : List (TCFormula V)) : IsProof Γ (.or [.atLeast 0 fs] :: L) :=
  LineProof.step h (IsRule.atLeastZero fs) (by simp)

/-- Threshold base axiom: `¬Th_{k+1}([])` always holds. -/
theorem IsProof.atLeastNil {Γ L : List (TCFormula V)} (h : IsProof Γ L) (k : ℕ) :
    IsProof Γ (.or [(TCFormula.atLeast (k + 1) []).neg] :: L) :=
  LineProof.step h (IsRule.atLeastNil k) (by simp)

/-- Threshold recursive intro: `Th_{k+1}(fs) → Th_{k+1}(a :: fs)`. -/
theorem IsProof.atLeastConsIntroRight {Γ L : List (TCFormula V)} (h : IsProof Γ L) (k : ℕ)
    (a : TCFormula V) (fs : List (TCFormula V)) :
    IsProof Γ (.or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)] :: L) :=
  LineProof.step h (IsRule.atLeastConsIntroRight k a fs) (by simp)

/-- Threshold recursive intro: `a ∧ Th_k(fs) → Th_{k+1}(a :: fs)`. -/
theorem IsProof.atLeastConsIntroLeft {Γ L : List (TCFormula V)} (h : IsProof Γ L) (k : ℕ)
    (a : TCFormula V) (fs : List (TCFormula V)) :
    IsProof Γ (.or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)] :: L) :=
  LineProof.step h (IsRule.atLeastConsIntroLeft k a fs) (by simp)

/-- Threshold recursive elim (head): `Th_{k+1}(a :: fs) → Th_{k+1}(fs) ∨ a`. -/
theorem IsProof.atLeastConsElimHead {Γ L : List (TCFormula V)} (h : IsProof Γ L) (k : ℕ)
    (a : TCFormula V) (fs : List (TCFormula V)) :
    IsProof Γ (.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, a] :: L) :=
  LineProof.step h (IsRule.atLeastConsElimHead k a fs) (by simp)

/-- Threshold recursive elim (tail): `Th_{k+1}(a :: fs) → Th_{k+1}(fs) ∨ Th_k(fs)`. -/
theorem IsProof.atLeastConsElimTail {Γ L : List (TCFormula V)} (h : IsProof Γ L) (k : ℕ)
    (a : TCFormula V) (fs : List (TCFormula V)) :
    IsProof Γ
      (.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, .atLeast k fs] :: L) :=
  LineProof.step h (IsRule.atLeastConsElimTail k a fs) (by simp)

/-- Every `TC0Frege` rule preserves truth under every Boolean assignment. -/
theorem rules_sound {r : LineRule (TCFormula V)} (hr : r ∈ rules V) {σ : V → Bool}
    (hp : ∀ f ∈ r.premises, f.eval σ = true) : r.concl.eval σ = true := by
  cases hr with
  | excludedMiddle g => cases hg : g.eval σ <;> simp [hg]
  | weaken hsub =>
    obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp (by simpa using hp (.or _) List.mem_cons_self)
    simpa [List.any_eq_true] using ⟨x, hsub x hx, hxe⟩
  | orMerge _ _ _ | orUnmerge _ _ _ =>
    simpa [TCFormula.eval_or] using hp _ List.mem_cons_self
  | andIntro fs gs =>
    by_cases hfs : fs.any (TCFormula.eval σ) = true
    · simp [hfs]
    · simp only [Bool.not_eq_true] at hfs
      simp only [TCFormula.eval_or, List.any_cons, TCFormula.eval_and, hfs, Bool.or_false,
        List.all_eq_true]
      intro g hg
      simpa [TCFormula.eval_or, hfs] using hp (.or (g :: fs)) (List.mem_map_of_mem hg)
  | cut fs gs a =>
    have h1 := hp (.or (a :: fs)) List.mem_cons_self
    have h2 := hp (.or (a.neg :: gs)) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [TCFormula.eval_or, List.any_cons, List.any_append, TCFormula.eval_neg] at h1 h2 ⊢
    cases ha : a.eval σ <;> simp_all
  | atLeastZero _ | atLeastNil _ => simp
  | atLeastConsIntroRight k a fs | atLeastConsIntroLeft k a fs
  | atLeastConsElimHead k a fs | atLeastConsElimTail k a fs =>
    simp only [TCFormula.eval_or, List.any_cons, List.any_nil, Bool.or_false, TCFormula.eval_neg,
      TCFormula.eval_atLeast, List.countP_cons, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    cases a.eval σ <;> simp <;> omega

/-- Total tree-node size (sum of `TCFormula.subSize`, counting each indexed threshold gate as a
single symbol) of a `TC0Frege` proof. -/
@[expose] def proofSize (L : List (TCFormula V)) : ℕ :=
  (L.map TCFormula.subSize).sum

@[simp] theorem proofSize_nil : proofSize ([] : List (TCFormula V)) = 0 := rfl

@[simp] theorem proofSize_cons (f : TCFormula V) (L : List (TCFormula V)) :
    proofSize (f :: L) = f.subSize + proofSize L := rfl

@[simp] theorem proofSize_append (L₁ L₂ : List (TCFormula V)) :
    proofSize (L₁ ++ L₂) = proofSize L₁ + proofSize L₂ := by
  simp [proofSize, List.map_append, List.sum_append]

/-- `Γ` has a `TC0Frege` refutation of depth at most `d` and total tree-node size at most `s`. -/
@[expose] def RefutableInDepthAndSize (Γ : List (TCFormula V)) (d s : ℕ) : Prop :=
  ∃ L, IsProof Γ L ∧ .or [] ∈ L ∧ (∀ f ∈ L, f.depth ≤ d) ∧ proofSize L ≤ s

theorem RefutableInDepthAndSize.mono {Γ : List (TCFormula V)} {d d' s s' : ℕ}
    (h : RefutableInDepthAndSize Γ d s) (hd : d ≤ d') (hs : s ≤ s') :
    RefutableInDepthAndSize Γ d' s' := by
  obtain ⟨L, hL, href, hdep, hsz⟩ := h
  exact ⟨L, hL, href, fun f hf => (hdep f hf).trans hd, hsz.trans hs⟩

/-- **Soundness of `TC0Frege`**: under any assignment satisfying every hypothesis in `Γ`, every
line of a `TC0Frege.IsProof Γ L` evaluates to `true`. -/
theorem IsProof.eval {Γ L : List (TCFormula V)} (h : IsProof Γ L) {σ : V → Bool}
    (hσ : ∀ γ ∈ Γ, γ.eval σ = true) : ∀ f ∈ L, f.eval σ = true :=
  h.holds hσ fun _ hr => rules_sound hr

/-- A `TC0Frege` refutation of `Γ` rules out any assignment satisfying every formula of `Γ`. -/
theorem RefutableInDepthAndSize.not_exists_eval {Γ : List (TCFormula V)} {d s : ℕ}
    (h : RefutableInDepthAndSize Γ d s) :
    ¬ ∃ σ : V → Bool, ∀ γ ∈ Γ, γ.eval σ = true := by
  rintro ⟨σ, hσ⟩
  obtain ⟨L, hL, hbot, -, -⟩ := h
  have := hL.eval hσ (.or []) hbot
  simp at this

end TC0Frege

/-! ### Exact embedding of `AC⁰`-Frege (`PHP.DMFrege`) into `TC⁰`-Frege -/

/-- **Exact embedding `AC⁰-Frege ⊆ TC⁰-Frege`**: every unbounded-fan-in De Morgan `DMFrege` proof
embeds line-for-line into `TC0Frege` with identical depth and identical total tree-node size. -/
theorem PHP.DMFrege.IsProof.toTC0Frege {V : Type*} {Γ L : List (DMFormula V)}
    (h : PHP.DMFrege.IsProof Γ L) :
    TC0Frege.IsProof (Γ.map TCFormula.ofDM) (L.map TCFormula.ofDM) := by
  have mem_or : ∀ {fs L₀ : List (DMFormula V)}, DMFormula.or fs ∈ L₀ →
      TCFormula.or (fs.map TCFormula.ofDM) ∈ L₀.map TCFormula.ofDM := fun hm => by
    simpa only [TCFormula.ofDM_or] using List.mem_map_of_mem (f := TCFormula.ofDM) hm
  induction h with
  | nil => exact .nil
  | hyp _ hγ ih => exact ih.hyp (List.mem_map_of_mem hγ)
  | excludedMiddle f _ ih =>
    simpa only [List.map_cons, TCFormula.ofDM_or, List.map_nil, TCFormula.ofDM_neg] using
      ih.excludedMiddle (TCFormula.ofDM f)
  | weaken _ hmem hsub ih =>
    simpa only [List.map_cons, TCFormula.ofDM_or] using
      ih.weaken (mem_or hmem) fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact List.mem_map_of_mem (hsub y hy)
  | orMerge _ hmem ih =>
    simpa only [List.map_cons, TCFormula.ofDM_or, List.map_append] using
      ih.orMerge (by simpa only [List.map_append, List.map_cons, List.map_nil,
        TCFormula.ofDM_or] using mem_or hmem)
  | orUnmerge _ hmem ih =>
    simpa only [List.map_cons, TCFormula.ofDM_or, List.map_append, List.map_nil] using
      ih.orUnmerge (by simpa only [List.map_append] using mem_or hmem)
  | andIntro _ hprem ih =>
    simpa only [List.map_cons, TCFormula.ofDM_or, TCFormula.ofDM_and] using
      ih.andIntro fun g hg => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
        simpa only [List.map_cons] using mem_or (hprem y hy)
  | cut _ h1 h2 ih =>
    simpa only [List.map_cons, TCFormula.ofDM_or, List.map_append] using
      ih.cut (by simpa only [List.map_cons] using mem_or h1)
        (by simpa only [List.map_cons, TCFormula.ofDM_neg] using mem_or h2)

@[simp] theorem TC0Frege.proofSize_map_ofDM {V : Type*} (L : List (DMFormula V)) :
    TC0Frege.proofSize (L.map TCFormula.ofDM) = PHP.DMFrege.proofSize L := by
  simp [TC0Frege.proofSize, PHP.DMFrege.proofSize, List.map_map, Function.comp_def]

/-! ### CNF soundness, linear-line Resolution simulation, and depth-`1` completeness -/

section CNFCompleteness

variable {V : Type*}

/-- **CNF refutation soundness for `TC0Frege`**: if `φ.map TCFormula.ofClause` is refutable in
`TC0Frege`, then `φ` is unsatisfiable. -/
theorem CNF.not_satisfiable_of_tc0frege {φ : CNF V} {d s : ℕ}
    (h : TC0Frege.RefutableInDepthAndSize (φ.map TCFormula.ofClause) d s) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  refine h.not_exists_eval ⟨σ, fun γ hγ => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
  rw [TCFormula.eval_ofClause]
  exact (CNF.eval_eq_true_iff σ φ).1 hσ c hc

/-- **Depth-`1`, linear-line simulation of Resolution in `TC0Frege`**: every resolution proof `ls`
from `φ` compiles into a depth-`1` `TC0Frege` proof containing `TCFormula.ofClause c` for every
`c ∈ ls`, with at most `4 * ls.length` lines (via `CNF.IsProof.dmFrege` and
`PHP.DMFrege.IsProof.toTC0Frege`). -/
theorem CNF.IsProof.tc0frege [DecidableEq V] {φ : CNF V} {ls : List (Clause V)} (h : φ.IsProof ls) :
    ∃ L, TC0Frege.IsProof (φ.map TCFormula.ofClause) L ∧
      (∀ c ∈ ls, TCFormula.ofClause c ∈ L) ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      L.length ≤ 4 * ls.length := by
  obtain ⟨L, hL, hmem, hdep, hlen⟩ := h.dmFrege
  refine ⟨L.map TCFormula.ofDM, ?_, fun c hc => List.mem_map_of_mem (hmem c hc), ?_,
    by simpa using hlen⟩
  · have hmap : φ.map TCFormula.ofClause = (φ.map DMFormula.ofClause).map TCFormula.ofDM := by
      simp [TCFormula.ofClause, List.map_map, Function.comp_def]
    exact hmap ▸ hL.toTC0Frege
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    simpa [TCFormula.depth_ofDM] using hdep g hg

/-- **Depth-`1` soundness and completeness of `TC0Frege` on CNFs**: `φ.map TCFormula.ofClause` has
a depth-`1` `TC0Frege` refutation iff `φ` is unsatisfiable. -/
theorem CNF.exists_tc0frege_refutation_iff_not_satisfiable {φ : CNF V} :
    (∃ s, TC0Frege.RefutableInDepthAndSize (φ.map TCFormula.ofClause) 1 s) ↔
      ¬ φ.Satisfiable := by
  classical
  refine ⟨fun ⟨_, h⟩ => CNF.not_satisfiable_of_tc0frege h, fun h => ?_⟩
  obtain ⟨_, ls, hls, hnil, -⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.mpr h
  obtain ⟨L, hL, hmem, hdep, -⟩ := hls.tc0frege
  have hbot : TCFormula.or [] ∈ L := by
    simpa [TCFormula.ofClause_eq_or] using hmem [] hnil
  exact ⟨TC0Frege.proofSize L, L, hL, hbot, hdep, le_rfl⟩

end CNFCompleteness

end Cslib.Logic.PL
