/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege
public import CslibFrontier.Logics.Propositional.TseitinCNF
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Symbol-size bounds and Kalmár completeness for Frege proofs

This module extends `CslibFrontier.Logics.Propositional.Frege` with three ingredients needed for
proof-complexity upper bounds such as Buss's polynomial-size Frege proofs of the pigeonhole
principle:

1. **Formula and proof symbol size** (`Cslib.Logic.PL.Frege.proofSize`,
   `Cslib.Logic.PL.Frege.DerivableInSizeAndWidth`). Reusing `Cslib.Logic.PL.Proposition.size`, the
   symbol size of a Frege proof `L` is the sum of the node counts of its lines. Tracking both the
   line count `n` and the maximum line size `w` yields an explicit total symbol-size bound
   `proofSize L ≤ n * w` (`DerivableInSizeAndWidth.exists_proofSize_le`) and carries through the
   deduction theorem (`DerivableInSizeAndWidth.deduction`).
2. **Kalmár evaluation and quantitative truth-table completeness**
   (`Cslib.Logic.PL.Frege.kalmar_eval`, `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_of_valid`,
   `Cslib.Logic.PL.Frege.exists_isProof_iff_forall_eval`). For any template proposition `T` over a
   duplicate-free list `A` of atoms and any substitution `σ`, if `T` is a Boolean tautology then
   `T.subst σ` has a Frege proof whose line count is `O(2 ^ A.length * (A.length + 1) * T.size)`
   and whose line widths are `O(proofSize (A.map σ) + A.length + (T.subst σ).size)`. In particular,
   the Hilbert-style Frege system of `Frege.lean` is implicationally complete
   (`exists_isProof_iff_forall_eval`), and for logarithmically many template atoms this yields
   polynomial-size Frege derivations of substituted tautologies.
3. **Biconditional congruence toolkit** (`Cslib.Logic.PL.Frege.Formula.iff`,
   `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_iff_subst`): reflexivity, symmetry, transitivity,
   connective congruences, and structural replacement inside substituted templates with explicit
   additive line and linear width bounds.

## Main definitions

* `Cslib.Logic.PL.Frege.proofSize`: total symbol size of a Frege proof (sum of `Proposition.size`
  over its lines).
* `Cslib.Logic.PL.Frege.DerivableInSizeAndWidth`: derivability tracking both line count and
  maximum formula symbol size.
* `Cslib.Logic.PL.Frege.Formula.iff`, `Cslib.Logic.PL.Frege.Formula.signed`: biconditional and
  Boolean-signed formulas.

## Main results

* `Cslib.Logic.PL.Frege.DerivableInSizeAndWidth.exists_proofSize_le`: symbol-size bound `n * w`.
* `Cslib.Logic.PL.Frege.DerivableInSizeAndWidth.deduction`: deduction theorem with explicit line
  and formula-size bounds.
* `Cslib.Logic.PL.Frege.kalmar_eval`,
  `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_of_valid`: quantitative Kalmár completeness over
  substituted formula templates.
* `Cslib.Logic.PL.Frege.exists_isProof_iff_forall_eval`: soundness and implicational completeness
  of `Cslib.Logic.PL.Frege`.
* `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_iff_subst`: structural biconditional replacement.

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
-/

public section

namespace Cslib.Logic.PL.Frege

open Formula

variable {V : Type*}

/-! ### Formula and proof symbol sizes -/

/-- Total symbol size of a list of formulas: the sum of `Proposition.size` over its lines. -/
@[expose] def proofSize (L : List (Formula V)) : ℕ :=
  (L.map Proposition.size).sum

@[simp] theorem proofSize_nil : proofSize ([] : List (Formula V)) = 0 := rfl

@[simp] theorem proofSize_cons (φ : Formula V) (L : List (Formula V)) :
    proofSize (φ :: L) = φ.size + proofSize L := rfl

@[simp] theorem proofSize_append (L M : List (Formula V)) :
    proofSize (L ++ M) = proofSize L + proofSize M := by
  simp [proofSize]

/-- The total symbol size of a proof of at most `n` lines of width at most `w` is at most
`n * w`. -/
theorem proofSize_le_mul {L : List (Formula V)} {w : ℕ} (hw : ∀ φ ∈ L, φ.size ≤ w) :
    proofSize L ≤ L.length * w := by
  simpa [proofSize] using
    List.sum_le_length_nsmul (L.map Proposition.size) w fun x hx => by
      rcases List.mem_map.mp hx with ⟨φ, hφ, rfl⟩
      exact hw φ hφ

/-- The symbol size of `Δ ⇒ φ` is `proofSize Δ + Δ.length + φ.size`. -/
@[simp] theorem Formula.size_imps (Δ : List (Formula V)) (φ : Formula V) :
    (imps Δ φ).size = proofSize Δ + Δ.length + φ.size := by
  induction Δ with
  | nil => simp
  | cons a Δ ih =>
    simp only [imps_cons, Proposition.size, ih, proofSize_cons, List.length_cons]
    omega

private theorem subst_and {α : Type*} (σ : α → Formula V) (A B : Formula α) :
    (Proposition.and A B).subst σ = .and (A.subst σ) (B.subst σ) := rfl

private theorem subst_or {α : Type*} (σ : α → Formula V) (A B : Formula α) :
    (Proposition.or A B).subst σ = .or (A.subst σ) (B.subst σ) := rfl

private theorem subst_imp {α : Type*} (σ : α → Formula V) (A B : Formula α) :
    (Proposition.imp A B).subst σ = .imp (A.subst σ) (B.subst σ) := rfl

/-- Biconditional `φ ↔ ψ`, encoded as `(φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def Formula.iff (φ ψ : Formula V) : Formula V :=
  Proposition.and (imp φ ψ) (imp ψ φ)

@[simp] theorem Formula.size_iff (φ ψ : Formula V) :
    (Formula.iff φ ψ).size = 2 * φ.size + 2 * ψ.size + 3 := by
  simp only [Formula.iff, Proposition.size]
  omega

/-- Evaluation of `Formula.iff` in `Bool`: both sides take the same truth value. -/
@[simp] theorem Formula.eval_iff (v : V → Bool) (φ ψ : Formula V) :
    (Formula.iff φ ψ).eval v = decide (φ.eval v = ψ.eval v) := by
  simp only [Formula.iff, Proposition.eval_and_bool, Proposition.eval_imp_bool]
  cases φ.eval v <;> cases ψ.eval v <;> rfl

/-- Boolean-signed formula: `φ` when `b = true`, and `¬φ` when `b = false`. -/
@[expose] def Formula.signed (b : Bool) (φ : Formula V) : Formula V :=
  if b then φ else Proposition.neg φ

@[simp] theorem Formula.signed_true (φ : Formula V) : Formula.signed true φ = φ := rfl

@[simp] theorem Formula.signed_false (φ : Formula V) :
    Formula.signed false φ = Proposition.neg φ := rfl

/-- The symbol size of `Formula.signed b φ` is at most `φ.size + 2`. -/
theorem Formula.size_signed_le (b : Bool) (φ : Formula V) :
    (Formula.signed b φ).size ≤ φ.size + 2 := by
  cases b <;> simp [Formula.signed, Proposition.size]

/-- Evaluation of `Formula.signed b φ` in `Bool`: `φ.eval v = b`. -/
@[simp] theorem Formula.eval_signed (v : V → Bool) (b : Bool) (φ : Formula V) :
    (Formula.signed b φ).eval v = decide (φ.eval v = b) := by
  cases b <;> cases h : φ.eval v <;> simp [Formula.signed, Proposition.neg, h]

/-- Substituting the identity `Formula.var` leaves every proposition unchanged. -/
private theorem subst_var (T : Formula V) : T.subst Formula.var = T := by
  induction T with
  | atom _ | falsum => rfl
  | and A B ihA ihB => simp only [subst_and, ihA, ihB]
  | or A B ihA ihB => simp only [subst_or, ihA, ihB]
  | imp A B ihA ihB => simp only [subst_imp, ihA, ihB]

/-- Evaluation of `imps Δ φ` in `Bool`. -/
private theorem eval_imps (v : V → Bool) (Δ : List (Formula V)) (φ : Formula V) :
    (imps Δ φ).eval v = true ↔ (∀ δ ∈ Δ, δ.eval v = true) → φ.eval v = true := by
  induction Δ with
  | nil => simp
  | cons a Δ ih =>
    simp only [imps_cons, Proposition.eval_imp_bool, Bool.or_eq_true, Bool.not_eq_true',
      ih, List.mem_cons, forall_eq_or_imp]
    cases a.eval v <;> simp

/-- Total symbol size of a list of signed substituted formulas is bounded by the original
substitutions plus `2` per entry. -/
private theorem proofSize_map_signed_le {α : Type*} (A : List α) (σ : α → Formula V)
    (v : α → Bool) :
    proofSize (A.map fun a => Formula.signed (v a) (σ a)) ≤
      proofSize (A.map σ) + 2 * A.length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have hsz := Formula.size_signed_le (v a) (σ a)
    simp only [List.map_cons, proofSize_cons, List.length_cons]
    omega

/-! ### Line- and width-bounded derivability -/

/-- `φ` is derivable from `Γ` in at most `n` lines, each of symbol size at most `w`. -/
@[expose] def DerivableInSizeAndWidth (Γ : List (Formula V)) (φ : Formula V) (n w : ℕ) : Prop :=
  ∃ L, IsProof Γ L ∧ φ ∈ L ∧ L.length ≤ n ∧ ∀ ψ ∈ L, ψ.size ≤ w

/-- `L'` extends the proof `L` by prepending at most `n` lines, each of symbol size at most `w`. -/
private def GrowsWithWidth (Γ L L' : List (Formula V)) (n w : ℕ) : Prop :=
  ∃ M, L' = M ++ L ∧ IsProof Γ L' ∧ M.length ≤ n ∧ ∀ ψ ∈ M, ψ.size ≤ w

namespace DerivableInSizeAndWidth

variable {Γ Γ' : List (Formula V)}

/-- Every line- and width-bounded derivation is a line-bounded derivation. -/
theorem derivableInSize {n w : ℕ} {φ : Formula V} (h : DerivableInSizeAndWidth Γ φ n w) :
    DerivableInSize Γ φ n :=
  let ⟨L, hL, hφ, hlen, _⟩ := h
  ⟨L, hL, hφ, hlen⟩

/-- Every line- and width-bounded derivation has total symbol size at most `n * w`. -/
theorem exists_proofSize_le {n w : ℕ} {φ : Formula V} (h : DerivableInSizeAndWidth Γ φ n w) :
    ∃ L, IsProof Γ L ∧ φ ∈ L ∧ L.length ≤ n ∧ proofSize L ≤ n * w :=
  let ⟨L, hL, hφ, hlen, hw⟩ := h
  ⟨L, hL, hφ, hlen, (proofSize_le_mul hw).trans (Nat.mul_le_mul_right w hlen)⟩

/-- Monotonicity in both the line budget and the formula-width budget. -/
theorem mono {n n' w w' : ℕ} {φ : Formula V} (h : DerivableInSizeAndWidth Γ φ n w)
    (hn : n ≤ n') (hw : w ≤ w') : DerivableInSizeAndWidth Γ φ n' w' :=
  let ⟨L, hL, hφ, hlen, hLw⟩ := h
  ⟨L, hL, hφ, hlen.trans hn, fun ψ hψ => (hLw ψ hψ).trans hw⟩

/-- Monotonicity in the hypothesis list. -/
theorem mono_hyp {n w : ℕ} {φ : Formula V} (h : DerivableInSizeAndWidth Γ φ n w)
    (hΓ : Γ ⊆ Γ') : DerivableInSizeAndWidth Γ' φ n w :=
  let ⟨L, hL, hφ, hlen, hw⟩ := h
  ⟨L, hL.mono hΓ, hφ, hlen, hw⟩

/-- An axiom instance in one line of width `φ.size`. -/
theorem ax {φ : Formula V} (h : IsAxiom φ) : DerivableInSizeAndWidth Γ φ 1 φ.size :=
  ⟨[φ], IsProof.nil.ax h, List.mem_cons_self, le_rfl, fun ψ hψ => by
    rw [List.mem_singleton.mp hψ]⟩

/-- A hypothesis in one line of width `φ.size`. -/
theorem hyp {φ : Formula V} (h : φ ∈ Γ) : DerivableInSizeAndWidth Γ φ 1 φ.size :=
  ⟨[φ], IsProof.nil.hyp h, List.mem_cons_self, le_rfl, fun ψ hψ => by
    rw [List.mem_singleton.mp hψ]⟩

/-- Modus ponens, stacking the two derivations and taking the maximum line width. -/
theorem mp {m n w₁ w₂ : ℕ} {φ ψ : Formula V}
    (h₁ : DerivableInSizeAndWidth Γ (imp φ ψ) m w₁)
    (h₂ : DerivableInSizeAndWidth Γ φ n w₂) :
    DerivableInSizeAndWidth Γ ψ (m + n + 1) (max w₁ w₂) := by
  obtain ⟨L₁, hL₁, hφψ, hlen₁, hw₁⟩ := h₁
  obtain ⟨L₂, hL₂, hφ, hlen₂, hw₂⟩ := h₂
  have hψ_le : ψ.size ≤ w₁ := by
    have := hw₁ (imp φ ψ) hφψ
    simp only [Proposition.size] at this
    omega
  refine ⟨ψ :: (L₂ ++ L₁),
    (hL₁.append hL₂).mp (List.mem_append_left _ hφ) (List.mem_append_right _ hφψ),
    List.mem_cons_self, by simp; omega, fun χ hχ => ?_⟩
  rcases List.mem_cons.mp hχ with rfl | hχ
  · exact le_trans hψ_le (le_max_left _ _)
  · rcases List.mem_append.mp hχ with hχ | hχ
    · exact le_trans (hw₂ χ hχ) (le_max_right _ _)
    · exact le_trans (hw₁ χ hχ) (le_max_left _ _)

/-- `φ → φ` in five lines of width at most `9 * φ.size + 8`. -/
theorem id (φ : Formula V) : DerivableInSizeAndWidth Γ (imp φ φ) 5 (9 * φ.size + 8) :=
  (((ax (IsAxiom.s φ (imp φ φ) φ)).mp (ax (IsAxiom.k φ (imp φ φ)))).mp
    (ax (IsAxiom.k φ φ))).mono (by omega) (by simp only [Proposition.size]; omega)

/-- Weakening under an antecedent `a`. -/
theorem lift {n w : ℕ} {φ : Formula V} (a : Formula V)
    (h : DerivableInSizeAndWidth Γ φ n w) :
    DerivableInSizeAndWidth Γ (imp a φ) (n + 2) (max w (2 * φ.size + a.size + 2)) :=
  ((ax (IsAxiom.k φ a)).mp h).mono (by omega) (by simp only [Proposition.size]; omega)

/-- Hypothetical syllogism with explicit line and width bounds. -/
theorem trans {m n w₁ w₂ : ℕ} {P Q R : Formula V}
    (h₁ : DerivableInSizeAndWidth Γ (imp P Q) m w₁)
    (h₂ : DerivableInSizeAndWidth Γ (imp Q R) n w₂) :
    DerivableInSizeAndWidth Γ (imp P R) (m + n + 5)
      (max (max w₁ w₂) (3 * P.size + 2 * Q.size + 2 * R.size + 6)) :=
  (((ax (IsAxiom.s P Q R)).mp (h₂.lift P)).mp h₁).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- `a → (b₁ → ⋯ → bₖ → a)` with explicit line and width bounds. -/
private theorem imp_imps_self (a : Formula V) (Δ : List (Formula V)) :
    DerivableInSizeAndWidth Γ (imp a (imps Δ a)) (5 + 6 * Δ.length)
      (9 * (proofSize Δ + Δ.length + a.size) + 8) := by
  induction Δ with
  | nil =>
    exact (id a).mono (by simp) (by simp)
  | cons b Δ ih =>
    refine (((ax (.s a (imps Δ a) (imp b (imps Δ a)))).mp
      ((ax (.k (imps Δ a) b)).lift a)).mp ih).mono (by simp; omega) ?_
    simp only [Proposition.size, size_imps, proofSize_cons, List.length_cons]
    omega

/-- `b₁ → ⋯ → bₖ → a` for `a ∈ Δ`, with explicit line and width bounds. -/
private theorem imps_mem {a : Formula V} {Δ : List (Formula V)} (h : a ∈ Δ) :
    DerivableInSizeAndWidth Γ (imps Δ a) (5 + 8 * Δ.length)
      (9 * (proofSize Δ + Δ.length) + 8) := by
  induction Δ with
  | nil => simp at h
  | cons b Δ ih =>
    by_cases hab : a = b
    · subst hab
      refine (imp_imps_self a Δ).mono (by simp; omega) ?_
      simp only [proofSize_cons, List.length_cons]
      omega
    · have ha' : a ∈ Δ := (List.mem_cons.1 h).resolve_left hab
      have hsz : a.size ≤ proofSize Δ := List.le_sum_of_mem (List.mem_map_of_mem ha')
      refine ((ih ha').lift b).mono (by simp; omega) ?_
      simp only [size_imps, proofSize_cons, List.length_cons]
      omega

/-- Distribution of `b₁ → ⋯ → bₖ →` over implication with explicit line and width bounds. -/
private theorem imps_dist (Δ : List (Formula V)) (φ ψ : Formula V) :
    DerivableInSizeAndWidth Γ (imp (imps Δ (imp φ ψ)) (imp (imps Δ φ) (imps Δ ψ)))
      (5 + 10 * Δ.length) (12 * (proofSize Δ + Δ.length + φ.size + ψ.size) + 24) := by
  induction Δ with
  | nil =>
    refine (id (imp φ ψ)).mono (by simp) ?_
    simp only [Proposition.size, proofSize_nil, List.length_nil]
    omega
  | cons a Δ ih =>
    refine (((ax (.s a (imps Δ (imp φ ψ)) (imp (imps Δ φ) (imps Δ ψ)))).mp (ih.lift a)).trans
      (ax (.s a (imps Δ φ) (imps Δ ψ)))).mono (by simp; omega) ?_
    simp only [Proposition.size, size_imps, proofSize_cons, List.length_cons]
    omega

end DerivableInSizeAndWidth

namespace GrowsWithWidth

variable {Γ : List (Formula V)} {L₁ L₂ L₃ : List (Formula V)}

/-- Zero prepended lines. -/
private theorem refl (h : IsProof Γ L₁) : GrowsWithWidth Γ L₁ L₁ 0 0 :=
  ⟨[], rfl, h, le_rfl, fun _ hψ => nomatch hψ⟩

/-- Growth composes, adding line counts and taking maximum width. -/
private theorem trans {m n w₁ w₂ : ℕ} (h₁ : GrowsWithWidth Γ L₁ L₂ m w₁)
    (h₂ : GrowsWithWidth Γ L₂ L₃ n w₂) :
    GrowsWithWidth Γ L₁ L₃ (m + n) (max w₁ w₂) := by
  obtain ⟨M₁, rfl, -, hm₁, hw₁⟩ := h₁
  obtain ⟨M₂, rfl, hp, hm₂, hw₂⟩ := h₂
  refine ⟨M₂ ++ M₁, by simp, hp, by simp; omega, fun ψ hψ => ?_⟩
  rcases List.mem_append.mp hψ with hψ | hψ
  · exact le_trans (hw₂ ψ hψ) (le_max_right _ _)
  · exact le_trans (hw₁ ψ hψ) (le_max_left _ _)

/-- The extended list is a valid Frege proof. -/
private theorem proof {n w : ℕ} (h : GrowsWithWidth Γ L₁ L₂ n w) : IsProof Γ L₂ :=
  let ⟨_, _, hp, _, _⟩ := h
  hp

/-- Growth preserves all earlier lines. -/
private theorem subset {n w : ℕ} (h : GrowsWithWidth Γ L₁ L₂ n w) : L₁ ⊆ L₂ :=
  let ⟨_, e, _, _, _⟩ := h
  e ▸ List.subset_append_right _ _

/-- Monotonicity in line count and width. -/
private theorem mono {m n w₁ w₂ : ℕ} (h : GrowsWithWidth Γ L₁ L₂ m w₁)
    (hmn : m ≤ n) (hw : w₁ ≤ w₂) : GrowsWithWidth Γ L₁ L₂ n w₂ :=
  let ⟨M, e, hp, hm, hMw⟩ := h
  ⟨M, e, hp, hm.trans hmn, fun ψ hψ => (hMw ψ hψ).trans hw⟩

/-- Adding an axiom instance. -/
private theorem ax (h : IsProof Γ L₁) {φ : Formula V} (hφ : IsAxiom φ) :
    GrowsWithWidth Γ L₁ (φ :: L₁) 1 φ.size :=
  ⟨[φ], rfl, h.ax hφ, le_rfl, fun _ hψ => by rw [List.mem_singleton.mp hψ]⟩

/-- Adding a hypothesis. -/
private theorem hyp (h : IsProof Γ L₁) {φ : Formula V} (hφ : φ ∈ Γ) :
    GrowsWithWidth Γ L₁ (φ :: L₁) 1 φ.size :=
  ⟨[φ], rfl, h.hyp hφ, le_rfl, fun _ hψ => by rw [List.mem_singleton.mp hψ]⟩

/-- Adding a modus ponens line. -/
private theorem mp (h : IsProof Γ L₁) {φ ψ : Formula V} (h₁ : φ ∈ L₁) (h₂ : imp φ ψ ∈ L₁) :
    GrowsWithWidth Γ L₁ (ψ :: L₁) 1 ψ.size :=
  ⟨[ψ], rfl, h.mp h₁ h₂, le_rfl, fun _ hχ => by rw [List.mem_singleton.mp hχ]⟩

/-- Appending a line- and width-bounded derivation onto an existing proof. -/
private theorem of_derivableInSizeAndWidth (h : IsProof Γ L₁) {n w : ℕ} {φ : Formula V}
    (hd : DerivableInSizeAndWidth Γ φ n w) :
    ∃ L₂, GrowsWithWidth Γ L₁ L₂ n w ∧ φ ∈ L₂ :=
  let ⟨M, hM, hφ, hlen, hw⟩ := hd
  ⟨M ++ L₁, ⟨M, rfl, h.append hM, hlen, hw⟩, List.mem_append_left _ hφ⟩

/-- Weakening an available line under antecedents `Δ`, tracking line count and formula width. -/
private theorem imps_of_mem (hL : IsProof Γ L₁) {φ : Formula V} (hφ : φ ∈ L₁)
    (Δ : List (Formula V)) :
    ∃ L₂, GrowsWithWidth Γ L₁ L₂ (2 * Δ.length) (2 * (proofSize Δ + Δ.length + φ.size) + 2) ∧
      imps Δ φ ∈ L₂ := by
  induction Δ with
  | nil => exact ⟨L₁, (refl hL).mono (by simp) (by omega), hφ⟩
  | cons a Δ ih =>
    obtain ⟨L₂, g₁, h₁⟩ := ih
    have g₂ := ax g₁.proof (IsAxiom.k (imps Δ φ) a)
    have g₃ := mp g₂.proof (List.mem_cons_of_mem _ h₁) List.mem_cons_self
    refine ⟨_, ((g₁.trans g₂).trans g₃).mono (by simp; omega) ?_, List.mem_cons_self⟩
    simp only [Proposition.size, size_imps, proofSize_cons, List.length_cons]
    omega

end GrowsWithWidth

/-- **Deduction theorem with linear line overhead and explicit formula-width bound**: every line
of a proof `M` from `Γ ++ Δ` whose formulas have size at most `w` becomes `Δ ⇒ φ` in a proof from
`Γ` growing by at most `10 * (Δ.length + 1) * M.length` lines, each of symbol size at most
`12 * (proofSize Δ + Δ.length + 2 * w) + 24`. -/
private theorem IsProof.deduction_withWidth {Γ Δ M : List (Formula V)} (hM : IsProof (Γ ++ Δ) M)
    {w : ℕ} (hMw : ∀ φ ∈ M, φ.size ≤ w) {L : List (Formula V)} (hL : IsProof Γ L) :
    ∃ L', GrowsWithWidth Γ L L' (10 * (Δ.length + 1) * M.length)
      (12 * (proofSize Δ + Δ.length + 2 * w) + 24) ∧ ∀ φ ∈ M, imps Δ φ ∈ L' := by
  induction hM with
  | nil =>
    exact ⟨L, (GrowsWithWidth.refl hL).mono (by simp) (by omega), by simp⟩
  | @hyp M' φ _ hφ ih =>
    have hφw : φ.size ≤ w := hMw φ List.mem_cons_self
    obtain ⟨L₁, g₁, h₁⟩ := ih fun ψ hψ => hMw ψ (List.mem_cons_of_mem _ hψ)
    rcases List.mem_append.mp hφ with hφΓ | hφΔ
    · obtain ⟨L₃, g₃, h₃⟩ := GrowsWithWidth.imps_of_mem
        (GrowsWithWidth.hyp g₁.proof hφΓ).proof List.mem_cons_self Δ
      refine ⟨L₃, ((g₁.trans (GrowsWithWidth.hyp g₁.proof hφΓ)).trans g₃).mono
        (by simp; nlinarith) (by omega), ?_⟩
      exact List.forall_mem_cons.2 ⟨h₃, fun ψ hψ => g₃.subset (List.mem_cons_of_mem _ (h₁ ψ hψ))⟩
    · obtain ⟨L₂, g₂, h₂⟩ := GrowsWithWidth.of_derivableInSizeAndWidth g₁.proof
        (DerivableInSizeAndWidth.imps_mem (Γ := Γ) hφΔ)
      refine ⟨L₂, (g₁.trans g₂).mono (by simp; nlinarith) (by omega), ?_⟩
      exact List.forall_mem_cons.2 ⟨h₂, fun ψ hψ => g₂.subset (h₁ ψ hψ)⟩
  | @ax M' φ _ hax ih =>
    have hφw : φ.size ≤ w := hMw φ List.mem_cons_self
    obtain ⟨L₁, g₁, h₁⟩ := ih fun ψ hψ => hMw ψ (List.mem_cons_of_mem _ hψ)
    let g₂ := GrowsWithWidth.ax g₁.proof hax
    obtain ⟨L₃, g₃, h₃⟩ := GrowsWithWidth.imps_of_mem g₂.proof List.mem_cons_self Δ
    exact ⟨L₃, ((g₁.trans g₂).trans g₃).mono (by simp; nlinarith) (by omega),
      List.forall_mem_cons.2 ⟨h₃, fun ψ hψ => g₃.subset (g₂.subset (h₁ ψ hψ))⟩⟩
  | @mp M' φ ψ _ hφ hφψ ih =>
    have hφw : φ.size ≤ w := hMw φ (List.mem_cons_of_mem _ hφ)
    have hψw : ψ.size ≤ w := hMw ψ List.mem_cons_self
    obtain ⟨L₁, g₁, h₁⟩ := ih fun χ hχ => hMw χ (List.mem_cons_of_mem _ hχ)
    obtain ⟨L₂, g₂, h₂⟩ := GrowsWithWidth.of_derivableInSizeAndWidth g₁.proof
      (DerivableInSizeAndWidth.imps_dist (Γ := Γ) Δ φ ψ)
    have g₃ := GrowsWithWidth.mp g₂.proof (g₂.subset (h₁ _ hφψ)) h₂
    have g₄ := GrowsWithWidth.mp g₃.proof
      (List.mem_cons_of_mem _ (g₂.subset (h₁ _ hφ))) List.mem_cons_self
    refine ⟨_, (((g₁.trans g₂).trans g₃).trans g₄).mono (by simp; nlinarith) ?_, ?_⟩
    · simp only [Proposition.size, size_imps]
      omega
    · exact List.forall_mem_cons.2
        ⟨List.mem_cons_self, fun χ hχ => g₄.subset (g₃.subset (g₂.subset (h₁ χ hχ)))⟩

/-- Deduction theorem on `DerivableInSizeAndWidth`: discharge all hypotheses `Δ` simultaneously. -/
theorem DerivableInSizeAndWidth.deduction {Γ Δ : List (Formula V)} {φ : Formula V} {n w : ℕ}
    (h : DerivableInSizeAndWidth (Γ ++ Δ) φ n w) :
    DerivableInSizeAndWidth Γ (imps Δ φ) (10 * (Δ.length + 1) * n)
      (12 * (proofSize Δ + Δ.length + 2 * w) + 24) := by
  obtain ⟨M, hM, hφ, hlen, hMw⟩ := h
  obtain ⟨L', g, hmem⟩ := hM.deduction_withWidth hMw (L := []) IsProof.nil
  obtain ⟨M', rfl, hp, hM'len, hM'w⟩ := g
  simp only [List.append_nil] at hp hmem ⊢
  exact ⟨M', hp, hmem φ hφ, hM'len.trans (Nat.mul_le_mul_left _ hlen), hM'w⟩

/-- Single-hypothesis deduction theorem on `DerivableInSizeAndWidth`. -/
private theorem DerivableInSizeAndWidth.deduction_single {Γ : List (Formula V)} {α φ : Formula V}
    {n w : ℕ} (h : DerivableInSizeAndWidth (Γ ++ [α]) φ n w) :
    DerivableInSizeAndWidth Γ (imp α φ) (20 * n) (12 * (α.size + 1 + 2 * w) + 24) := by
  simpa only [imps_cons, imps_nil, List.length_singleton, proofSize_cons, proofSize_nil,
    Nat.add_zero] using h.deduction

/-! ### Classical propositional combinators and Kalmár connective rules -/

section Combinators

open DerivableInSizeAndWidth

variable {Γ : List (Formula V)}

/-- Ex falso quodlibet: `⊥ → φ`. -/
private theorem DerivableInSizeAndWidth.exFalso (φ : Formula V) :
    DerivableInSizeAndWidth Γ (imp ⊥ φ) 8 (5 * φ.size + 18) := by
  have hk : DerivableInSizeAndWidth Γ (imp ⊥ (Proposition.neg (Proposition.neg φ))) 1
      (Proposition.size (imp ⊥ (Proposition.neg (Proposition.neg φ)))) :=
    ax (IsAxiom.k ⊥ (Proposition.neg φ))
  exact (hk.trans (ax (IsAxiom.dne φ))).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- Classical case split: `(α → φ) → ((¬α → φ) → φ)`. -/
private theorem DerivableInSizeAndWidth.caseSplit (α φ : Formula V) :
    DerivableInSizeAndWidth Γ (imp (imp α φ) (imp (imp (Proposition.neg α) φ) φ))
      6700 (3000 * (α.size + φ.size) + 8000) := by
  set Γ₁ := Γ ++ [imp α φ, imp (Proposition.neg α) φ]
  have h1 : DerivableInSizeAndWidth (Γ₁ ++ [Proposition.neg φ]) (imp α φ) 1 (imp α φ).size :=
    hyp (by simp [Γ₁])
  have h2 : DerivableInSizeAndWidth (Γ₁ ++ [Proposition.neg φ]) (imp (Proposition.neg α) φ) 1
      (imp (Proposition.neg α) φ).size := hyp (by simp [Γ₁])
  have h3 : DerivableInSizeAndWidth (Γ₁ ++ [Proposition.neg φ]) (Proposition.neg φ) 1
      (Proposition.neg φ).size := hyp (by simp)
  have hd := ((ax (IsAxiom.dne φ)).mp (h3.mp (h2.mp (h1.trans h3))).deduction_single).deduction
  refine hd.mono (by simp only [List.length_cons, List.length_nil]; omega) ?_
  simp only [Proposition.size, proofSize_cons, proofSize_nil, List.length_cons, List.length_nil]
  omega

/-- Classical case split applied directly to derivations of `α → φ` and `¬α → φ`. -/
private theorem DerivableInSizeAndWidth.byCases {n₁ n₂ w₁ w₂ : ℕ} {α φ : Formula V}
    (h₁ : DerivableInSizeAndWidth Γ (imp α φ) n₁ w₁)
    (h₂ : DerivableInSizeAndWidth Γ (imp (Proposition.neg α) φ) n₂ w₂) :
    DerivableInSizeAndWidth Γ φ (n₁ + n₂ + 6702)
      (max (max w₁ w₂) (3000 * (α.size + φ.size) + 8000)) :=
  (((caseSplit α φ).mp h₁).mp h₂).mono (by omega) (by omega)

/-- Tautology `φ → (¬ψ → ¬(φ → ψ))` in constant line count and linear width. -/
private theorem imp_tf_taut (φ ψ : Formula V) :
    DerivableInSizeAndWidth Γ (imp φ (imp (Proposition.neg ψ) (Proposition.neg (imp φ ψ))))
      200 (80 * (φ.size + ψ.size) + 200) := by
  set Δ := [φ, Proposition.neg ψ, imp φ ψ]
  have hφ : DerivableInSizeAndWidth (Γ ++ Δ) φ 1 φ.size := hyp (by simp [Δ])
  have hnψ : DerivableInSizeAndWidth (Γ ++ Δ) (Proposition.neg ψ) 1 (Proposition.neg ψ).size :=
    hyp (by simp [Δ])
  have himp : DerivableInSizeAndWidth (Γ ++ Δ) (imp φ ψ) 1 (imp φ ψ).size := hyp (by simp [Δ])
  refine (hnψ.mp (himp.mp hφ)).deduction.mono (by simp [Δ]) ?_
  simp only [Δ, Proposition.size, proofSize_cons, proofSize_nil, List.length_cons, List.length_nil]
  omega

/-- From `φ` and `ψ`, derive `φ ∧ ψ`. -/
private theorem and_tt {n₁ n₂ w₁ w₂ : ℕ} {φ ψ : Formula V}
    (h₁ : DerivableInSizeAndWidth Γ φ n₁ w₁) (h₂ : DerivableInSizeAndWidth Γ ψ n₂ w₂) :
    DerivableInSizeAndWidth Γ (.and φ ψ) (n₁ + n₂ + 3)
      (max (max w₁ w₂) (2 * φ.size + 2 * ψ.size + 3)) :=
  (((ax (IsAxiom.andIntro φ ψ)).mp h₁).mp h₂).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- From `¬φ`, derive `¬(φ ∧ ψ)`. -/
private theorem and_fl {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInSizeAndWidth Γ (Proposition.neg φ) n w) :
    DerivableInSizeAndWidth Γ (Proposition.neg (.and φ ψ)) (n + 6)
      (max w (5 * φ.size + 3 * ψ.size + 11)) :=
  ((ax (IsAxiom.andElimL φ ψ)).trans h).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- From `¬ψ`, derive `¬(φ ∧ ψ)`. -/
private theorem and_fr {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInSizeAndWidth Γ (Proposition.neg ψ) n w) :
    DerivableInSizeAndWidth Γ (Proposition.neg (.and φ ψ)) (n + 6)
      (max w (3 * φ.size + 5 * ψ.size + 11)) :=
  ((ax (IsAxiom.andElimR φ ψ)).trans h).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- From `φ`, derive `φ ∨ ψ`. -/
private theorem or_tl {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInSizeAndWidth Γ φ n w) :
    DerivableInSizeAndWidth Γ (.or φ ψ) (n + 2) (max w (2 * φ.size + ψ.size + 2)) :=
  ((ax (IsAxiom.orIntroL φ ψ)).mp h).mono (by omega) (by simp only [Proposition.size]; omega)

/-- From `ψ`, derive `φ ∨ ψ`. -/
private theorem or_tr {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInSizeAndWidth Γ ψ n w) :
    DerivableInSizeAndWidth Γ (.or φ ψ) (n + 2) (max w (φ.size + 2 * ψ.size + 2)) :=
  ((ax (IsAxiom.orIntroR φ ψ)).mp h).mono (by omega) (by simp only [Proposition.size]; omega)

/-- From `¬φ` and `¬ψ`, derive `¬(φ ∨ ψ)`. -/
private theorem or_ff {n₁ n₂ w₁ w₂ : ℕ} {φ ψ : Formula V}
    (h₁ : DerivableInSizeAndWidth Γ (Proposition.neg φ) n₁ w₁)
    (h₂ : DerivableInSizeAndWidth Γ (Proposition.neg ψ) n₂ w₂) :
    DerivableInSizeAndWidth Γ (Proposition.neg (.or φ ψ)) (n₁ + n₂ + 3)
      (max (max w₁ w₂) (2 * φ.size + 2 * ψ.size + 10)) :=
  (((ax (IsAxiom.orElim φ ψ ⊥)).mp h₁).mp h₂).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- From `¬φ`, derive `φ → ψ`. -/
private theorem imp_fl {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInSizeAndWidth Γ (Proposition.neg φ) n w) :
    DerivableInSizeAndWidth Γ (imp φ ψ) (n + 13) (max w (5 * φ.size + 5 * ψ.size + 18)) :=
  (h.trans (exFalso ψ)).mono (by omega) (by simp only [Proposition.size]; omega)

/-- From `ψ`, derive `φ → ψ`. -/
private theorem imp_tr {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInSizeAndWidth Γ ψ n w) :
    DerivableInSizeAndWidth Γ (imp φ ψ) (n + 2) (max w (φ.size + 2 * ψ.size + 2)) :=
  (h.lift φ).mono (by omega) (by omega)

/-- From `φ` and `¬ψ`, derive `¬(φ → ψ)` with constant additive line overhead. -/
private theorem imp_tf {n₁ n₂ w₁ w₂ : ℕ} {φ ψ : Formula V}
    (h₁ : DerivableInSizeAndWidth Γ φ n₁ w₁)
    (h₂ : DerivableInSizeAndWidth Γ (Proposition.neg ψ) n₂ w₂) :
    DerivableInSizeAndWidth Γ (Proposition.neg (imp φ ψ)) (n₁ + n₂ + 202)
      (max (max w₁ w₂) (80 * (φ.size + ψ.size) + 200)) :=
  (((imp_tf_taut φ ψ).mp h₁).mp h₂).mono (by omega) (by omega)

end Combinators

/-! ### Kalmár evaluation and quantitative truth-table completeness -/

/-- **Kalmár evaluation**: under the signed hypotheses `A.map (signed (v ·) ∘ σ)` covering all
atoms of `T`, `signed (T.eval v) (T.subst σ)` is derivable with linear line count `202 * T.size`
and linear formula width `80 * (T.subst σ).size + 200`. -/
theorem kalmar_eval {α : Type*} (A : List α) (σ : α → Formula V) (v : α → Bool) (T : Formula α)
    (hA : ∀ a ∈ T.atoms, a ∈ A) :
    DerivableInSizeAndWidth (A.map fun a => Formula.signed (v a) (σ a))
      (Formula.signed (T.eval v) (T.subst σ))
      (202 * T.size) (80 * (T.subst σ).size + 200) := by
  induction T with
  | atom a =>
    have hmem : Formula.signed (v a) (σ a) ∈ A.map fun x => Formula.signed (v x) (σ x) :=
      List.mem_map.2 ⟨a, hA a List.mem_cons_self, rfl⟩
    have hsz := Formula.size_signed_le (v a) (σ a)
    exact (DerivableInSizeAndWidth.hyp hmem).mono (by simp [Proposition.size])
      (by simp only [Proposition.subst]; omega)
  | falsum =>
    exact (DerivableInSizeAndWidth.id ⊥).mono (by simp [Proposition.size])
      (by simp [Proposition.subst, Proposition.size])
  | and P Q ihP ihQ =>
    have hP := ihP fun a ha => hA a (List.mem_append_left _ ha)
    have hQ := ihQ fun a ha => hA a (List.mem_append_right _ ha)
    have hS : (Proposition.and P Q).size = P.size + Q.size + 1 := rfl
    have hsub : ((P.subst σ).and (Q.subst σ)).size = (P.subst σ).size + (Q.subst σ).size + 1 := rfl
    cases hPv : P.eval v with
    | false =>
      rw [hPv, Formula.signed_false] at hP
      simpa only [subst_and, Proposition.eval_and_bool, hPv, Bool.false_and,
        Formula.signed_false] using (and_fl hP).mono (by omega) (by omega)
    | true =>
      rw [hPv, Formula.signed_true] at hP
      cases hQv : Q.eval v with
      | false =>
        rw [hQv, Formula.signed_false] at hQ
        simpa only [subst_and, Proposition.eval_and_bool, hPv, hQv, Bool.true_and,
          Formula.signed_false] using (and_fr hQ).mono (by omega) (by omega)
      | true =>
        rw [hQv, Formula.signed_true] at hQ
        simpa only [subst_and, Proposition.eval_and_bool, hPv, hQv, Bool.true_and,
          Formula.signed_true] using (and_tt hP hQ).mono (by omega) (by omega)
  | or P Q ihP ihQ =>
    have hP := ihP fun a ha => hA a (List.mem_append_left _ ha)
    have hQ := ihQ fun a ha => hA a (List.mem_append_right _ ha)
    have hS : (Proposition.or P Q).size = P.size + Q.size + 1 := rfl
    have hsub : ((P.subst σ).or (Q.subst σ)).size = (P.subst σ).size + (Q.subst σ).size + 1 := rfl
    cases hPv : P.eval v with
    | true =>
      rw [hPv, Formula.signed_true] at hP
      simpa only [subst_or, Proposition.eval_or_bool, hPv, Bool.true_or, Formula.signed_true] using
        (or_tl hP).mono (by omega) (by omega)
    | false =>
      rw [hPv, Formula.signed_false] at hP
      cases hQv : Q.eval v with
      | true =>
        rw [hQv, Formula.signed_true] at hQ
        simpa only [subst_or, Proposition.eval_or_bool, hPv, hQv, Bool.false_or,
          Formula.signed_true] using (or_tr hQ).mono (by omega) (by omega)
      | false =>
        rw [hQv, Formula.signed_false] at hQ
        simpa only [subst_or, Proposition.eval_or_bool, hPv, hQv, Bool.false_or,
          Formula.signed_false] using (or_ff hP hQ).mono (by omega) (by omega)
  | imp P Q ihP ihQ =>
    have hP := ihP fun a ha => hA a (List.mem_append_left _ ha)
    have hQ := ihQ fun a ha => hA a (List.mem_append_right _ ha)
    have hS : (Proposition.imp P Q).size = P.size + Q.size + 1 := rfl
    have hsub : ((P.subst σ).imp (Q.subst σ)).size = (P.subst σ).size + (Q.subst σ).size + 1 := rfl
    cases hPv : P.eval v with
    | false =>
      rw [hPv, Formula.signed_false] at hP
      simpa only [subst_imp, Proposition.eval_imp_bool, hPv, Bool.not_false, Bool.true_or,
        Formula.signed_true] using (imp_fl hP).mono (by omega) (by omega)
    | true =>
      rw [hPv, Formula.signed_true] at hP
      cases hQv : Q.eval v with
      | true =>
        rw [hQv, Formula.signed_true] at hQ
        simpa only [subst_imp, Proposition.eval_imp_bool, hPv, hQv, Bool.not_true, Bool.false_or,
          Formula.signed_true] using (imp_tr hQ).mono (by omega) (by omega)
      | false =>
        rw [hQv, Formula.signed_false] at hQ
        simpa only [subst_imp, Proposition.eval_imp_bool, hPv, hQv, Bool.not_true, Bool.false_or,
          Formula.signed_false] using (imp_tf hP hQ).mono (by omega) (by omega)

/-- Eliminating all `A.length` signed antecedents by classical case splitting over a duplicate-free
atom list `A`. -/
private theorem caseSplit_elim {α : Type*} {Γ : List (Formula V)}
    (A : List α) (hnd : A.Nodup) (σ : α → Formula V) (φ : Formula V) {L₀ W₀ : ℕ}
    (hleaf : ∀ v : α → Bool,
      DerivableInSizeAndWidth Γ (imps (A.map fun a => Formula.signed (v a) (σ a)) φ) L₀ W₀) :
    DerivableInSizeAndWidth Γ φ (2 ^ A.length * (L₀ + 6702))
      (max W₀ (3000 * (proofSize (A.map σ) + 3 * A.length + φ.size) + 8000)) := by
  classical
  induction A generalizing L₀ W₀ with
  | nil =>
    have h0 := hleaf fun _ => false
    simpa only [List.map_nil, imps_nil, List.length_nil, pow_zero, one_mul] using
      h0.mono (by omega) (le_max_left _ _)
  | cons a A ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not, hnd'⟩ := hnd
    have hstep (v : α → Bool) :
        DerivableInSizeAndWidth Γ (imps (A.map fun x => Formula.signed (v x) (σ x)) φ)
          (2 * L₀ + 6702)
          (max W₀
            (3000 * ((σ a).size + (proofSize (A.map σ) + 3 * A.length + φ.size)) + 8000)) := by
      have hbranch (b : Bool) :
          DerivableInSizeAndWidth Γ
            (imp (Formula.signed b (σ a)) (imps (A.map fun x => Formula.signed (v x) (σ x)) φ))
            L₀ W₀ := by
        let vb : α → Bool := fun x => if x = a then b else v x
        have hmb : A.map (fun x => Formula.signed (vb x) (σ x)) =
            A.map (fun x => Formula.signed (v x) (σ x)) :=
          List.map_congr_left fun x hx => by
            have hne : x ≠ a := fun h => ha_not (h ▸ hx)
            simp [vb, hne]
        simpa only [List.map_cons, imps_cons, vb, ↓reduceIte, hmb] using hleaf vb
      have ht := hbranch true
      rw [Formula.signed_true] at ht
      have hf := hbranch false
      rw [Formula.signed_false] at hf
      have hsz := proofSize_map_signed_le A σ v
      refine (ht.byCases hf).mono (by omega) ?_
      simp only [size_imps, List.length_map]
      omega
    have hrec := ih hnd' hstep
    refine hrec.mono ?_ ?_
    · rw [List.length_cons, pow_succ, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    · simp only [List.map_cons, proofSize_cons, List.length_cons]
      omega

/-- **Quantitative Kalmár completeness over substituted templates**: if `T` is a Boolean tautology
whose atoms all appear in a duplicate-free list `A`, then for any substitution `σ` and hypotheses
`Γ`, `T.subst σ` is derivable in at most `2 ^ A.length * (2020 * (A.length + 1) * T.size + 6702)`
lines of maximum symbol size
`3000 * (proofSize (A.map σ) + 3 * A.length + (T.subst σ).size) + 8000`. -/
theorem derivableInSizeAndWidth_of_valid {α : Type*} {Γ : List (Formula V)}
    (A : List α) (hnd : A.Nodup) (σ : α → Formula V) (T : Formula α)
    (hA : ∀ a ∈ T.atoms, a ∈ A) (hvalid : ∀ v : α → Bool, T.eval v = true) :
    DerivableInSizeAndWidth Γ (T.subst σ)
      (2 ^ A.length * (2020 * (A.length + 1) * T.size + 6702))
      (3000 * (proofSize (A.map σ) + 3 * A.length + (T.subst σ).size) + 8000) := by
  have hleaf (v : α → Bool) :
      DerivableInSizeAndWidth Γ
        (imps (A.map fun a => Formula.signed (v a) (σ a)) (T.subst σ))
        (2020 * (A.length + 1) * T.size)
        (3000 * (proofSize (A.map σ) + 3 * A.length + (T.subst σ).size) + 8000) := by
    have hk := kalmar_eval A σ v T hA
    rw [hvalid v, Formula.signed_true] at hk
    have hk' : DerivableInSizeAndWidth (Γ ++ A.map fun a => Formula.signed (v a) (σ a))
        (T.subst σ) (202 * T.size) (80 * (T.subst σ).size + 200) :=
      hk.mono_hyp (List.subset_append_right _ _)
    have hd := hk'.deduction
    have hsz := proofSize_map_signed_le A σ v
    refine hd.mono ?_ ?_
    · rw [List.length_map]
      nlinarith
    · rw [List.length_map]
      omega
  refine (caseSplit_elim A hnd σ (T.subst σ) hleaf).mono le_rfl ?_
  omega

/-- **Soundness and implicational completeness of `Cslib.Logic.PL.Frege`**: `φ` is derivable from
`Γ` if and only if every Boolean valuation satisfying every formula in `Γ` satisfies `φ`. -/
theorem exists_isProof_iff_forall_eval {Γ : List (Formula V)} {φ : Formula V} :
    (∃ L, IsProof Γ L ∧ φ ∈ L) ↔
      (∀ v : V → Bool, (∀ γ ∈ Γ, γ.eval v = true) → φ.eval v = true) := by
  classical
  constructor
  · rintro ⟨L, hL, hφ⟩ v hv
    exact hL.eval hv φ hφ
  · intro hsem
    set ψ : Formula V := imps Γ φ
    have hvalid : ∀ v : V → Bool, ψ.eval v = true := fun v => (eval_imps v Γ φ).2 (hsem v)
    obtain ⟨L₁, hL₁, hψ, -, -⟩ := derivableInSizeAndWidth_of_valid (Γ := Γ) ψ.atoms.dedup
      (List.nodup_dedup _) Formula.var ψ (fun a ha => List.mem_dedup.2 ha) hvalid
    rw [subst_var] at hψ
    obtain ⟨L₂, g₂, hΓ⟩ := Grows.collect hL₁ (Δ := Γ) fun δ hδ => Or.inl hδ
    obtain ⟨L₃, g₃, hφ⟩ := Grows.imps_elim g₂.proof (g₂.subset hψ) hΓ
    exact ⟨L₃, g₃.proof, hφ⟩

/-! ### Biconditional congruence and structural replacement toolkit -/

section Biconditional

variable {Γ : List (Formula V)}

/-- Reflexivity of biconditional: `φ ↔ φ`. -/
theorem DerivableInSizeAndWidth.iff_refl (φ : Formula V) :
    DerivableInSizeAndWidth Γ (Formula.iff φ φ) 13 (9 * φ.size + 8) :=
  (and_tt (id φ) (id φ)).mono (by omega) (by simp only [Proposition.size]; omega)

/-- Left projection of a biconditional: from `φ ↔ ψ`, derive `φ → ψ`. -/
theorem DerivableInSizeAndWidth.iff_mp_imp {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInSizeAndWidth Γ (Formula.iff φ ψ) n w) :
    DerivableInSizeAndWidth Γ (imp φ ψ) (n + 2) (max w (3 * φ.size + 3 * ψ.size + 5)) :=
  ((ax (IsAxiom.andElimL (imp φ ψ) (imp ψ φ))).mp h).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- Right projection of a biconditional: from `φ ↔ ψ`, derive `ψ → φ`. -/
theorem DerivableInSizeAndWidth.iff_mpr_imp {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInSizeAndWidth Γ (Formula.iff φ ψ) n w) :
    DerivableInSizeAndWidth Γ (imp ψ φ) (n + 2) (max w (3 * φ.size + 3 * ψ.size + 5)) :=
  ((ax (IsAxiom.andElimR (imp φ ψ) (imp ψ φ))).mp h).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- Forward modus ponens across a biconditional: from `φ ↔ ψ` and `φ`, derive `ψ`. -/
theorem DerivableInSizeAndWidth.iff_mp {n₁ n₂ w₁ w₂ : ℕ} {φ ψ : Formula V}
    (hiff : DerivableInSizeAndWidth Γ (Formula.iff φ ψ) n₁ w₁)
    (hφ : DerivableInSizeAndWidth Γ φ n₂ w₂) :
    DerivableInSizeAndWidth Γ ψ (n₁ + n₂ + 3)
      (max (max w₁ w₂) (3 * φ.size + 3 * ψ.size + 5)) :=
  (hiff.iff_mp_imp.mp hφ).mono (by omega) (by omega)

/-- Backward modus ponens across a biconditional: from `φ ↔ ψ` and `ψ`, derive `φ`. -/
theorem DerivableInSizeAndWidth.iff_mpr {n₁ n₂ w₁ w₂ : ℕ} {φ ψ : Formula V}
    (hiff : DerivableInSizeAndWidth Γ (Formula.iff φ ψ) n₁ w₁)
    (hψ : DerivableInSizeAndWidth Γ ψ n₂ w₂) :
    DerivableInSizeAndWidth Γ φ (n₁ + n₂ + 3)
      (max (max w₁ w₂) (3 * φ.size + 3 * ψ.size + 5)) :=
  (hiff.iff_mpr_imp.mp hψ).mono (by omega) (by omega)

/-- Symmetry of biconditional: from `φ ↔ ψ`, derive `ψ ↔ φ`. -/
theorem DerivableInSizeAndWidth.iff_symm {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInSizeAndWidth Γ (Formula.iff φ ψ) n w) :
    DerivableInSizeAndWidth Γ (Formula.iff ψ φ) (2 * n + 7)
      (max w (4 * φ.size + 4 * ψ.size + 7)) :=
  (and_tt h.iff_mpr_imp h.iff_mp_imp).mono (by omega) (by simp only [Proposition.size]; omega)

/-- Transitivity of biconditional: from `φ ↔ ψ` and `ψ ↔ χ`, derive `φ ↔ χ`. -/
theorem DerivableInSizeAndWidth.iff_trans {n₁ n₂ w₁ w₂ : ℕ} {φ ψ χ : Formula V}
    (h₁ : DerivableInSizeAndWidth Γ (Formula.iff φ ψ) n₁ w₁)
    (h₂ : DerivableInSizeAndWidth Γ (Formula.iff ψ χ) n₂ w₂) :
    DerivableInSizeAndWidth Γ (Formula.iff φ χ) (2 * n₁ + 2 * n₂ + 21)
      (max (max w₁ w₂) (4 * φ.size + 4 * ψ.size + 4 * χ.size + 8)) :=
  (and_tt (h₁.iff_mp_imp.trans h₂.iff_mp_imp) (h₂.iff_mpr_imp.trans h₁.iff_mpr_imp)).mono
    (by omega) (by simp only [Proposition.size]; omega)

/-- Binary connective congruence derived via `derivableInSizeAndWidth_of_valid`: from
`A ↔ A'` and `B ↔ B'`, derive `op A B ↔ op A' B'`. -/
private theorem iff_congr_binary
    (op : Formula (Fin 4) → Formula (Fin 4) → Formula (Fin 4))
    (op' : Formula V → Formula V → Formula V)
    (f : Bool → Bool → Bool)
    (hop : ∀ (σ : Fin 4 → Formula V) (a b : Formula (Fin 4)),
      (op a b).subst σ = op' (a.subst σ) (b.subst σ))
    (heval : ∀ (v : Fin 4 → Bool) (a b : Formula (Fin 4)),
      (op a b).eval v = f (a.eval v) (b.eval v))
    (hTsize : (imp (Formula.iff (var 0) (var 2))
      (imp (Formula.iff (var 1) (var 3))
        (Formula.iff (op (var 0) (var 1)) (op (var 2) (var 3))))).size ≤ 35)
    (hsub : ∀ (a b : Formula V), (op' a b).size = a.size + b.size + 1)
    {n₁ n₂ w₁ w₂ : ℕ} {A B A' B' : Formula V}
    (hA : DerivableInSizeAndWidth Γ (Formula.iff A A') n₁ w₁)
    (hB : DerivableInSizeAndWidth Γ (Formula.iff B B') n₂ w₂) :
    DerivableInSizeAndWidth Γ (Formula.iff (op' A B) (op' A' B')) (n₁ + n₂ + 6000002)
      (max (max w₁ w₂) (16000 * (A.size + B.size + A'.size + B'.size) + 100000)) := by
  let T := imp (Formula.iff (var 0) (var 2))
    (imp (Formula.iff (var 1) (var 3))
      (Formula.iff (op (var 0) (var 1)) (op (var 2) (var 3))))
  let σ : Fin 4 → Formula V
    | 0 => A
    | 1 => B
    | 2 => A'
    | 3 => B'
  have hvalid : ∀ v : Fin 4 → Bool, T.eval v = true := fun v => by
    simp only [T, Proposition.eval_imp_bool, Formula.eval_iff, heval, Proposition.eval_atom_bool]
    rcases Bool.eq_false_or_eq_true (v 0) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (v 1) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (v 2) with h2 | h2 <;>
      rcases Bool.eq_false_or_eq_true (v 3) with h3 | h3 <;>
      simp [h0, h1, h2, h3]
  have hT_subst : T.subst σ =
      imp (Formula.iff A A') (imp (Formula.iff B B') (Formula.iff (op' A B) (op' A' B'))) := by
    simp only [T, Formula.iff, subst_imp, subst_and, hop]
    rfl
  have hd := derivableInSizeAndWidth_of_valid (Γ := Γ) (List.finRange 4) (List.nodup_finRange 4)
    σ T (fun a _ => List.mem_finRange a) hvalid
  rw [hT_subst] at hd
  have ht : DerivableInSizeAndWidth Γ
      (imp (Formula.iff A A') (imp (Formula.iff B B') (Formula.iff (op' A B) (op' A' B'))))
      6000000 (16000 * (A.size + B.size + A'.size + B'.size) + 100000) := by
    refine hd.mono ?_ ?_
    · have hTsz : T.size ≤ 35 := hTsize
      simp only [List.length_finRange]
      omega
    · have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
      have hps : proofSize ((List.finRange 4).map σ) = A.size + B.size + A'.size + B'.size := by
        rw [hfr]
        simp only [List.map_cons, List.map_nil, proofSize_cons, proofSize_nil, σ]
        omega
      have hsz : (imp (Formula.iff A A')
          (imp (Formula.iff B B') (Formula.iff (op' A B) (op' A' B')))).size =
          4 * A.size + 4 * B.size + 4 * A'.size + 4 * B'.size + 15 := by
        simp only [Proposition.size, Formula.size_iff, hsub]
        omega
      rw [hps, hsz, List.length_finRange]
      omega
  exact ((ht.mp hA).mp hB).mono (by omega) (by omega)

/-- Biconditional congruence for conjunction: from `A ↔ A'` and `B ↔ B'`, derive
`A ∧ B ↔ A' ∧ B'`. -/
theorem DerivableInSizeAndWidth.iff_congr_and {n₁ n₂ w₁ w₂ : ℕ} {A B A' B' : Formula V}
    (hA : DerivableInSizeAndWidth Γ (Formula.iff A A') n₁ w₁)
    (hB : DerivableInSizeAndWidth Γ (Formula.iff B B') n₂ w₂) :
    DerivableInSizeAndWidth Γ (Formula.iff (.and A B) (.and A' B')) (n₁ + n₂ + 6000002)
      (max (max w₁ w₂) (16000 * (A.size + B.size + A'.size + B'.size) + 100000)) :=
  iff_congr_binary Proposition.and Proposition.and (· && ·)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by decide) (fun _ _ => rfl) hA hB

/-- Biconditional congruence for disjunction: from `A ↔ A'` and `B ↔ B'`, derive
`A ∨ B ↔ A' ∨ B'`. -/
theorem DerivableInSizeAndWidth.iff_congr_or {n₁ n₂ w₁ w₂ : ℕ} {A B A' B' : Formula V}
    (hA : DerivableInSizeAndWidth Γ (Formula.iff A A') n₁ w₁)
    (hB : DerivableInSizeAndWidth Γ (Formula.iff B B') n₂ w₂) :
    DerivableInSizeAndWidth Γ (Formula.iff (.or A B) (.or A' B')) (n₁ + n₂ + 6000002)
      (max (max w₁ w₂) (16000 * (A.size + B.size + A'.size + B'.size) + 100000)) :=
  iff_congr_binary Proposition.or Proposition.or (· || ·)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by decide) (fun _ _ => rfl) hA hB

/-- Biconditional congruence for implication: from `A ↔ A'` and `B ↔ B'`, derive
`(A → B) ↔ (A' → B')`. -/
theorem DerivableInSizeAndWidth.iff_congr_imp {n₁ n₂ w₁ w₂ : ℕ} {A B A' B' : Formula V}
    (hA : DerivableInSizeAndWidth Γ (Formula.iff A A') n₁ w₁)
    (hB : DerivableInSizeAndWidth Γ (Formula.iff B B') n₂ w₂) :
    DerivableInSizeAndWidth Γ (Formula.iff (imp A B) (imp A' B')) (n₁ + n₂ + 6000002)
      (max (max w₁ w₂) (16000 * (A.size + B.size + A'.size + B'.size) + 100000)) :=
  iff_congr_binary Proposition.imp Proposition.imp (fun a b => !a || b)
    (fun _ _ _ => rfl) (fun v a b => Proposition.eval_imp_bool v a b)
    (by decide) (fun _ _ => rfl) hA hB

/-- Biconditional congruence for negation: from `A ↔ A'`, derive `¬A ↔ ¬A'`. -/
theorem DerivableInSizeAndWidth.iff_congr_neg {n w : ℕ} {A A' : Formula V}
    (hA : DerivableInSizeAndWidth Γ (Formula.iff A A') n w) :
    DerivableInSizeAndWidth Γ (Formula.iff (Proposition.neg A) (Proposition.neg A'))
      (n + 6000015) (max w (16000 * (A.size + A'.size + 2) + 100000)) :=
  (hA.iff_congr_imp (iff_refl ⊥)).mono (by omega) (by simp only [Proposition.size]; omega)

/-- **Structural biconditional replacement**: if `σ a ↔ σ' a` is derivable for every atom `a` of
a template `T` in at most `n₀` lines of width `w₀`, then `T.subst σ ↔ T.subst σ'` is derivable in
`T.size * (n₀ + 6000002)` lines of width
`max w₀ (16000 * ((T.subst σ).size + (T.subst σ').size) + 100000)`. -/
theorem derivableInSizeAndWidth_iff_subst {α : Type*} {Γ : List (Formula V)}
    {σ σ' : α → Formula V} {n₀ w₀ : ℕ} (T : Formula α)
    (h : ∀ a ∈ T.atoms, DerivableInSizeAndWidth Γ (Formula.iff (σ a) (σ' a)) n₀ w₀) :
    DerivableInSizeAndWidth Γ (Formula.iff (T.subst σ) (T.subst σ'))
      (T.size * (n₀ + 6000002))
      (max w₀ (16000 * ((T.subst σ).size + (T.subst σ').size) + 100000)) := by
  induction T with
  | atom a =>
    exact (h a List.mem_cons_self).mono (by simp [Proposition.size]) (le_max_left _ _)
  | falsum =>
    exact (DerivableInSizeAndWidth.iff_refl ⊥).mono (by simp [Proposition.size])
      (by simp [Proposition.subst, Proposition.size])
  | and A B ihA ihB =>
    have hA := ihA fun a ha => h a (List.mem_append_left _ ha)
    have hB := ihB fun a ha => h a (List.mem_append_right _ ha)
    refine (hA.iff_congr_and hB).mono ?_ ?_
    · simp only [Proposition.size]
      nlinarith
    · simp only [subst_and, Proposition.size]
      omega
  | or A B ihA ihB =>
    have hA := ihA fun a ha => h a (List.mem_append_left _ ha)
    have hB := ihB fun a ha => h a (List.mem_append_right _ ha)
    refine (hA.iff_congr_or hB).mono ?_ ?_
    · simp only [Proposition.size]
      nlinarith
    · simp only [subst_or, Proposition.size]
      omega
  | imp A B ihA ihB =>
    have hA := ihA fun a ha => h a (List.mem_append_left _ ha)
    have hB := ihB fun a ha => h a (List.mem_append_right _ ha)
    refine (hA.iff_congr_imp hB).mono ?_ ?_
    · simp only [Proposition.size]
      nlinarith
    · simp only [subst_imp, Proposition.size]
      omega

end Biconditional

end Cslib.Logic.PL.Frege
