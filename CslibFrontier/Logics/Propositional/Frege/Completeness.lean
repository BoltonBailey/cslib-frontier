/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege
public import CslibFrontier.Logics.Propositional.TseitinCNF
public import CslibFrontier.Tactic.CircuitBound.Init
import CslibFrontier.Tactic.CircuitBound

/-!
# Symbol-size bounds and Kalmár completeness for Frege proofs

This module extends `CslibFrontier.Logics.Propositional.Frege` with four ingredients needed for
proof-complexity upper bounds such as Buss's polynomial-size Frege proofs of the pigeonhole
principle and carry-save binary arithmetic:

1. **Formula and proof symbol size** (`Cslib.Logic.PL.Frege.proofSize`,
   `Cslib.Logic.PL.Frege.Formula.one_le_size`, `Cslib.Logic.PL.Frege.size_subst_le`,
   `Cslib.Logic.PL.Frege.DerivableInLinesAndFormulaSize`). Reusing
   `Cslib.Logic.PL.Proposition.size`, the symbol size of a Frege proof `L` is the sum of the node
   counts of its lines. Tracking both the line count `n` and the maximum line symbol size `w`
   yields an explicit total symbol-size bound `proofSize L ≤ n * w`
   (`DerivableInLinesAndFormulaSize.exists_proofSize_le`) and carries through the deduction
   theorem (`DerivableInLinesAndFormulaSize.deduction`).
2. **Kalmár evaluation and quantitative truth-table completeness**
   (`Cslib.Logic.PL.Frege.kalmar_eval`,
   `Cslib.Logic.PL.Frege.derivableInLinesAndFormulaSize_of_valid`,
   `Cslib.Logic.PL.Frege.exists_isProof_iff_forall_eval`). For any template proposition `T` over a
   duplicate-free list `A` of atoms and any substitution `σ`, if `T` is a Boolean tautology then
   `T.subst σ` has a Frege proof whose line count is `O(2 ^ A.length * (A.length + 1) * T.size)`
   and whose line formula sizes are `O(proofSize (A.map σ) + A.length + (T.subst σ).size)`. In
   particular, the Hilbert-style Frege system of `Frege.lean` is implicationally complete
   (`exists_isProof_iff_forall_eval`), and for logarithmically many template atoms this yields
   polynomial-size Frege derivations of substituted tautologies.
3. **Biconditional congruence toolkit** (`Cslib.Logic.PL.Frege.Formula.iff`,
   `Cslib.Logic.PL.Frege.derivableInLinesAndFormulaSize_iff_subst`): reflexivity, symmetry,
   transitivity, connective congruences, and structural replacement inside substituted templates
   with explicit additive line and linear formula-size bounds.
4. **Symbol-size-tracked derivability and tautology compilation**
   (`Cslib.Logic.PL.Frege.DerivableInSymbolSize`, `Cslib.Logic.PL.Frege.RefutableInSymbolSize`,
   `Cslib.Logic.PL.Frege.GrowsSize`, `Cslib.Logic.PL.Frege.derivableInSymbolSize_tautSubst`,
   `Cslib.Logic.PL.Frege.GrowsSize.addTaut`,
   `Cslib.Logic.PL.Frege.DerivableInSymbolSize.of_taut`, `Cslib.Logic.PL.Frege.GrowsSize.cut`,
   `Cslib.Logic.PL.Frege.allBool`): additive total symbol-size tracking and linear-in-`M`
   compilation of fixed-atom propositional tautologies directly from
   `derivableInLinesAndFormulaSize_of_valid`.

## Main definitions

* `Cslib.Logic.PL.Frege.proofSize`: total symbol size of a Frege proof (sum of `Proposition.size`
  over its lines).
* `Cslib.Logic.PL.Frege.DerivableInLinesAndFormulaSize`: derivability tracking both line count and
  maximum formula symbol size.
* `Cslib.Logic.PL.Frege.DerivableInSymbolSize`, `Cslib.Logic.PL.Frege.RefutableInSymbolSize`,
  `Cslib.Logic.PL.Frege.GrowsSize`: total-symbol-size-tracked Frege derivability, refutability,
  and proof extension.
* `Cslib.Logic.PL.Frege.Formula.iff`, `Cslib.Logic.PL.Frege.Formula.signed`,
  `Cslib.Logic.PL.Frege.boolConst`: biconditional, Boolean-signed, and constant formulas.
* `Cslib.Logic.PL.Frege.tautBound`, `Cslib.Logic.PL.Frege.allBool`: explicit tautology
  compilation multiplier and kernel-decidable Boolean quantifier over `Fin k → Bool`.

## Main results

* `Cslib.Logic.PL.Frege.DerivableInLinesAndFormulaSize.exists_proofSize_le`: symbol-size bound
  `n * w`.
* `Cslib.Logic.PL.Frege.DerivableInLinesAndFormulaSize.deduction`: deduction theorem with explicit
  line and formula-size bounds.
* `Cslib.Logic.PL.Frege.kalmar_eval`,
  `Cslib.Logic.PL.Frege.derivableInLinesAndFormulaSize_of_valid`: quantitative Kalmár completeness
  over substituted formula templates.
* `Cslib.Logic.PL.Frege.exists_isProof_iff_forall_eval`: soundness and implicational completeness
  of `Cslib.Logic.PL.Frege`.
* `Cslib.Logic.PL.Frege.derivableInLinesAndFormulaSize_iff_subst`: structural biconditional
  replacement.
* `Cslib.Logic.PL.Frege.derivableInSymbolSize_tautSubst`,
  `Cslib.Logic.PL.Frege.GrowsSize.addTaut`, `Cslib.Logic.PL.Frege.DerivableInSymbolSize.of_taut`,
  `Cslib.Logic.PL.Frege.GrowsSize.cut`: linear-in-`M` compilation of substituted tautologies,
  `k`-ary tautology detachment, and size-preserving proof replay.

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

@[simp, circuit_simps] theorem proofSize_nil : proofSize ([] : List (Formula V)) = 0 := rfl

@[simp, circuit_simps] theorem proofSize_cons (φ : Formula V) (L : List (Formula V)) :
    proofSize (φ :: L) = φ.size + proofSize L := rfl

@[simp, circuit_simps] theorem proofSize_append (L M : List (Formula V)) :
    proofSize (L ++ M) = proofSize L + proofSize M := by
  simp [proofSize]

/-- The total symbol size of a proof of at most `n` lines of width at most `w` is at most
`n * w`. -/
@[circuit_bound] theorem proofSize_le_mul {L : List (Formula V)} {w : ℕ}
    (hw : ∀ φ ∈ L, φ.size ≤ w) :
    proofSize L ≤ L.length * w := by
  circuit_bound [proofSize]

/-- The symbol size of `Δ ⇒ φ` is `proofSize Δ + Δ.length + φ.size`. -/
@[simp, circuit_simps] theorem Formula.size_imps (Δ : List (Formula V)) (φ : Formula V) :
    (imps Δ φ).size = proofSize Δ + Δ.length + φ.size := by
  induction Δ with
  | nil => simp
  | cons a Δ ih =>
    simp only [imps_cons, Proposition.size, ih, proofSize_cons, List.length_cons]
    omega

/-- The symbol size of an atomic formula `var v` is `1`. -/
theorem Formula.size_var (v : V) : (var v).size = 1 := rfl

/-- The symbol size of `⊥` is `1`. -/
theorem Formula.size_bot : (⊥ : Formula V).size = 1 := rfl

/-- The symbol size of `¬φ` (`φ → ⊥`) is `φ.size + 2`. -/
theorem Formula.size_neg (φ : Formula V) : (Proposition.neg φ).size = φ.size + 2 := rfl

/-- Every formula has symbol size at least `1`. -/
theorem Formula.one_le_size (φ : Formula V) : 1 ≤ φ.size := by
  cases φ <;> simp [Proposition.size]

/-- Substitution on an atomic variable returns the substituted formula. -/
theorem subst_atom {α : Type*} (σ : α → Formula V) (a : α) :
    (var a).subst σ = σ a := rfl

/-- Substitution fixes `⊥`. -/
theorem subst_falsum {α : Type*} (σ : α → Formula V) :
    (⊥ : Formula α).subst σ = ⊥ := rfl

/-- Substitution commutes with negation. -/
theorem subst_neg {α : Type*} (σ : α → Formula V) (A : Formula α) :
    (Proposition.neg A).subst σ = Proposition.neg (A.subst σ) := rfl

/-- Substitution commutes with conjunction. -/
theorem subst_and {α : Type*} (σ : α → Formula V) (A B : Formula α) :
    (Proposition.and A B).subst σ = .and (A.subst σ) (B.subst σ) := rfl

/-- Substitution commutes with disjunction. -/
theorem subst_or {α : Type*} (σ : α → Formula V) (A B : Formula α) :
    (Proposition.or A B).subst σ = .or (A.subst σ) (B.subst σ) := rfl

/-- Substitution commutes with implication. -/
theorem subst_imp {α : Type*} (σ : α → Formula V) (A B : Formula α) :
    (Proposition.imp A B).subst σ = .imp (A.subst σ) (B.subst σ) := rfl

/-- Symbol size of a substituted formula: if every atom occurring in `φ` is substituted by a
formula of size at most `M`, then `(φ.subst f).size ≤ φ.size * max 1 M`. -/
theorem size_subst_le {α β : Type*} {f : α → Formula β} {M : ℕ} {φ : Formula α}
    (hf : ∀ a ∈ φ.atoms, (f a).size ≤ M) :
    (φ.subst f).size ≤ φ.size * max 1 M := by
  induction φ with
  | atom a =>
    have := hf a (by simp [Proposition.atoms])
    simp only [Proposition.subst, Proposition.size, one_mul]
    omega
  | falsum =>
    simp only [Proposition.subst, Proposition.size, one_mul]
    omega
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    have hA := ihA fun a ha => hf a (List.mem_append_left _ ha)
    have hB := ihB fun a ha => hf a (List.mem_append_right _ ha)
    have h1 : 1 ≤ max 1 M := le_max_left 1 M
    simp only [subst_and, subst_or, subst_imp, Proposition.size, Nat.add_mul, one_mul]
    omega

/-- Biconditional `φ ↔ ψ`, encoded as `(φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def Formula.iff (φ ψ : Formula V) : Formula V :=
  Proposition.and (imp φ ψ) (imp ψ φ)

@[simp, circuit_simps] theorem Formula.size_iff (φ ψ : Formula V) :
    (Formula.iff φ ψ).size = 2 * φ.size + 2 * ψ.size + 3 := by
  simp only [Formula.iff, Proposition.size]
  omega

/-- Evaluation of `Formula.iff` in `Bool`: both sides take the same truth value. -/
@[simp] theorem Formula.eval_iff (v : V → Bool) (φ ψ : Formula V) :
    (Formula.iff φ ψ).eval v = decide (φ.eval v = ψ.eval v) := by
  simp only [Formula.iff, Proposition.eval_and_bool, Proposition.eval_imp_bool]
  cases φ.eval v <;> cases ψ.eval v <;> rfl

/-- Substitution commutes with `Formula.iff`. -/
@[simp] theorem subst_iff {α : Type*} (σ : α → Formula V) (A B : Formula α) :
    Proposition.subst σ (Formula.iff A B) =
      Formula.iff (Proposition.subst σ A) (Proposition.subst σ B) := rfl

/-- Boolean-signed formula: `φ` when `b = true`, and `¬φ` when `b = false`. -/
@[expose] def Formula.signed (b : Bool) (φ : Formula V) : Formula V :=
  if b then φ else Proposition.neg φ

@[simp] theorem Formula.signed_true (φ : Formula V) : Formula.signed true φ = φ := rfl

@[simp] theorem Formula.signed_false (φ : Formula V) :
    Formula.signed false φ = Proposition.neg φ := rfl

/-- The symbol size of `Formula.signed b φ` is at most `φ.size + 2`. -/
@[circuit_bound] theorem Formula.size_signed_le (b : Bool) (φ : Formula V) :
    (Formula.signed b φ).size ≤ φ.size + 2 := by
  cases b <;> simp [Formula.signed, Proposition.size]

/-- Evaluation of `Formula.signed b φ` in `Bool`: `φ.eval v = b`. -/
@[simp] theorem Formula.eval_signed (v : V → Bool) (b : Bool) (φ : Formula V) :
    (Formula.signed b φ).eval v = decide (φ.eval v = b) := by
  cases b <;> cases h : φ.eval v <;> simp [Formula.signed, Proposition.neg, h]

/-- Substituting the identity `Formula.var` leaves every proposition unchanged. -/
theorem subst_var (T : Formula V) : T.subst Formula.var = T := by
  induction T with
  | atom _ | falsum => rfl
  | and _ _ ihA ihB | or _ _ ihA ihB | imp _ _ ihA ihB =>
    simp only [subst_and, subst_or, subst_imp, ihA, ihB]

/-- An atom occurs in `Formula.iff φ ψ` iff it occurs in `φ` or in `ψ`. -/
theorem Formula.mem_atoms_iff {φ ψ : Formula V} {v : V} :
    v ∈ (Formula.iff φ ψ).atoms ↔ v ∈ φ.atoms ∨ v ∈ ψ.atoms := by
  simp only [Formula.iff, Proposition.atoms, List.mem_append]
  tauto

/-- Substitution distributes over iterated implication `imps`. -/
theorem subst_imps {α : Type*} (σ : α → Formula V) (Δ : List (Formula α)) (φ : Formula α) :
    (imps Δ φ).subst σ = imps (Δ.map (Proposition.subst σ)) (φ.subst σ) := by
  induction Δ with
  | nil => rfl
  | cons a Δ ih => exact congrArg (Proposition.imp (a.subst σ)) ih

/-- Two substitutions agreeing on every atom occurring in `φ` produce the same formula. -/
theorem subst_congr {α : Type*} {ρ₁ ρ₂ : α → Formula V} {φ : Formula α}
    (h : ∀ a ∈ φ.atoms, ρ₁ a = ρ₂ a) : φ.subst ρ₁ = φ.subst ρ₂ := by
  induction φ with
  | atom a => exact h a List.mem_cons_self
  | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [subst_and, subst_or, subst_imp,
      ihA fun a ha => h a (List.mem_append_left _ ha),
      ihB fun a ha => h a (List.mem_append_right _ ha)]

/-- An atom occurs in `φ.subst σ` iff it occurs in `σ a` for some atom `a` of `φ`. -/
theorem mem_atoms_subst_iff {α : Type*} (σ : α → Formula V) (φ : Formula α) (v : V) :
    v ∈ (φ.subst σ).atoms ↔ ∃ a ∈ φ.atoms, v ∈ (σ a).atoms := by
  induction φ with
  | atom a => simp [Proposition.subst, Proposition.atoms]
  | falsum => simp [Proposition.subst, Proposition.atoms]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [subst_and, subst_or, subst_imp, Proposition.atoms, List.mem_append, ihA, ihB]
    exact ⟨by rintro (⟨a, ha, hv⟩ | ⟨a, ha, hv⟩) <;> exact ⟨a, by tauto, hv⟩,
      fun ⟨a, hab, hv⟩ => hab.elim (fun ha => .inl ⟨a, ha, hv⟩) (fun hb => .inr ⟨a, hb, hv⟩)⟩

/-- Variable renaming preserves formula symbol size. -/
theorem size_subst_var_eq {α : Type*} (f : α → V) (φ : Formula α) :
    (φ.subst (var ∘ f)).size = φ.size := by
  induction φ with
  | atom _ | falsum => rfl
  | and _ _ ihA ihB | or _ _ ihA ihB | imp _ _ ihA ihB =>
    simp only [subst_and, subst_or, subst_imp, Proposition.size, ihA, ihB]

/-- Variable renaming preserves total proof symbol size (`proofSize`). -/
theorem proofSize_map_var {α : Type*} (f : α → V) (L : List (Formula α)) :
    proofSize (L.map (Proposition.subst (var ∘ f))) = proofSize L := by
  induction L with
  | nil => rfl
  | cons φ L ih => simp only [List.map_cons, proofSize_cons, size_subst_var_eq, ih]

/-- Substituting into any canonical Frege axiom instance yields a Frege axiom instance. -/
theorem IsAxiom.subst {α : Type*} (σ : α → Formula V) {φ : Formula α} (h : IsAxiom φ) :
    IsAxiom (φ.subst σ) := by
  cases h with
  | k A B => exact .k (A.subst σ) (B.subst σ)
  | s A B C => exact .s (A.subst σ) (B.subst σ) (C.subst σ)
  | dne A => exact .dne (A.subst σ)
  | andElimL A B => exact .andElimL (A.subst σ) (B.subst σ)
  | andElimR A B => exact .andElimR (A.subst σ) (B.subst σ)
  | andIntro A B => exact .andIntro (A.subst σ) (B.subst σ)
  | orIntroL A B => exact .orIntroL (A.subst σ) (B.subst σ)
  | orIntroR A B => exact .orIntroR (A.subst σ) (B.subst σ)
  | orElim A B C => exact .orElim (A.subst σ) (B.subst σ) (C.subst σ)

/-- Applying any substitution `σ` across hypotheses and lines preserves `Frege.IsProof`. -/
theorem IsProof.subst {α : Type*} (σ : α → Formula V) {Γ L : List (Formula α)}
    (h : IsProof Γ L) : IsProof (Γ.map (Proposition.subst σ)) (L.map (Proposition.subst σ)) := by
  induction h with
  | nil => exact .nil
  | hyp _ hψ ih => exact ih.hyp (List.mem_map_of_mem hψ)
  | ax _ hax ih => exact ih.ax (hax.subst σ)
  | mp _ h₁ h₂ ih => exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)

/-- Propositional Boolean constant (`⊤` for `true`, `⊥` for `false`). -/
@[expose] def boolConst (b : Bool) : Formula V :=
  if b then ⊤ else ⊥

/-- Boolean evaluation of `boolConst b` equals `b`. -/
@[simp] theorem eval_boolConst (σ : V → Bool) (b : Bool) :
    (boolConst b : Formula V).eval σ = b := by
  cases b <;> rfl

/-- Exact symbol size of `boolConst b`: `3` for `true` (`⊤`), `1` for `false` (`⊥`). -/
theorem size_boolConst (b : Bool) :
    (boolConst b : Formula V).size = if b then 3 else 1 := by
  cases b <;> rfl

/-- Upper bound on the formula size of `boolConst b`. -/
theorem size_boolConst_le (b : Bool) : (boolConst b : Formula V).size ≤ 3 := by
  rw [size_boolConst]
  cases b <;> decide

/-- Substitution fixes `boolConst b`. -/
@[simp] theorem subst_boolConst {α : Type*} (f : α → Formula V) (b : Bool) :
    (boolConst b : Formula α).subst f = boolConst b := by
  cases b <;> rfl

/-- `boolConst b` contains no propositional atoms. -/
@[simp] theorem atoms_boolConst (b : Bool) :
    (boolConst b : Formula V).atoms = [] := by
  cases b <;> simp [boolConst, Top.top, Proposition.verum, Proposition.atoms]

/-- Composing two substitutions distributes over a formula. -/
theorem subst_subst {α β : Type*} (f : α → Formula β) (g : β → Formula V) (φ : Formula α) :
    (φ.subst f).subst g = φ.subst (fun a => (f a).subst g) := by
  induction φ with
  | atom _ | falsum => rfl
  | and _ _ ihA ihB | or _ _ ihA ihB | imp _ _ ihA ihB =>
    simp only [subst_and, subst_or, subst_imp, ihA, ihB]

/-- Boolean evaluation commutes with formula substitution. -/
theorem eval_subst_bool {α : Type*} (σ : α → Formula V) (τ : V → Bool) (φ : Formula α) :
    (φ.subst σ).eval τ = φ.eval (fun a => (σ a).eval τ) := by
  induction φ with
  | atom _ | falsum => rfl
  | and _ _ ihA ihB | or _ _ ihA ihB | imp _ _ ihA ihB =>
    simp only [subst_and, subst_or, subst_imp, Proposition.eval_and_bool,
      Proposition.eval_or_bool, Proposition.eval_imp_bool, ihA, ihB]

/-- Substituting formulas of symbol size at most `M` multiplies `proofSize L` by at most
`max 1 M`. -/
theorem proofSize_map_subst_le {α : Type*} {σ : α → Formula V} {M : ℕ} {L : List (Formula α)}
    (hM : ∀ φ ∈ L, ∀ a ∈ φ.atoms, (σ a).size ≤ M) :
    proofSize (L.map (Proposition.subst σ)) ≤ proofSize L * max 1 M := by
  induction L with
  | nil => simp
  | cons φ L ih =>
    have hφ := size_subst_le (hM φ List.mem_cons_self)
    have hL := ih fun ψ hψ => hM ψ (List.mem_cons_of_mem _ hψ)
    simp only [List.map_cons, proofSize_cons, Nat.add_mul]
    omega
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
@[circuit_bound] private theorem proofSize_map_signed_le {α : Type*} (A : List α)
    (σ : α → Formula V) (v : α → Bool) :
    proofSize (A.map fun a => Formula.signed (v a) (σ a)) ≤
      proofSize (A.map σ) + 2 * A.length := by
  induction A with
  | nil => simp
  | cons a A ih => circuit_bound [List.map_cons, List.length_cons]

/-! ### Line- and formula-size-bounded derivability -/

/-- `φ` is derivable from `Γ` in at most `n` proof lines, each of formula symbol size
(`Proposition.size`) at most `w`. -/
@[expose] def DerivableInLinesAndFormulaSize (Γ : List (Formula V)) (φ : Formula V) (n w : ℕ) :
    Prop :=
  ∃ L, IsProof Γ L ∧ φ ∈ L ∧ L.length ≤ n ∧ ∀ ψ ∈ L, ψ.size ≤ w

/-- `L'` extends the proof `L` by prepending at most `n` lines, each of symbol size at most `w`. -/
private abbrev GrowsWithWidth (Γ L L' : List (Formula V)) (n w : ℕ) : Prop :=
  LineProof.GrowsWith (rules V) {φ | φ ∈ Γ} (fun ψ => ψ.size ≤ w) L L' n

namespace DerivableInLinesAndFormulaSize

variable {Γ Γ' : List (Formula V)}

/-- Every line- and width-bounded derivation is a line-bounded derivation. -/
theorem derivableInLines {n w : ℕ} {φ : Formula V} (h : DerivableInLinesAndFormulaSize Γ φ n w) :
    DerivableInLines Γ φ n :=
  let ⟨L, hL, hφ, hlen, _⟩ := h
  ⟨L, hL, hφ, hlen⟩

/-- Every line- and width-bounded derivation has total symbol size at most `n * w`. -/
theorem exists_proofSize_le {n w : ℕ} {φ : Formula V} (h : DerivableInLinesAndFormulaSize Γ φ n w) :
    ∃ L, IsProof Γ L ∧ φ ∈ L ∧ L.length ≤ n ∧ proofSize L ≤ n * w :=
  let ⟨L, hL, hφ, hlen, hw⟩ := h
  ⟨L, hL, hφ, hlen, (proofSize_le_mul hw).trans (Nat.mul_le_mul_right w hlen)⟩

/-- Monotonicity in both the line budget and the formula-width budget. -/
theorem mono {n n' w w' : ℕ} {φ : Formula V} (h : DerivableInLinesAndFormulaSize Γ φ n w)
    (hn : n ≤ n') (hw : w ≤ w') : DerivableInLinesAndFormulaSize Γ φ n' w' :=
  let ⟨L, hL, hφ, hlen, hLw⟩ := h
  ⟨L, hL, hφ, hlen.trans hn, fun ψ hψ => (hLw ψ hψ).trans hw⟩

/-- Monotonicity in the hypothesis list. -/
theorem mono_hyp {n w : ℕ} {φ : Formula V} (h : DerivableInLinesAndFormulaSize Γ φ n w)
    (hΓ : Γ ⊆ Γ') : DerivableInLinesAndFormulaSize Γ' φ n w :=
  let ⟨L, hL, hφ, hlen, hw⟩ := h
  ⟨L, hL.mono hΓ, hφ, hlen, hw⟩

/-- An axiom instance in one line of width `φ.size`. -/
theorem ax {φ : Formula V} (h : IsAxiom φ) : DerivableInLinesAndFormulaSize Γ φ 1 φ.size :=
  ⟨[φ], IsProof.nil.ax h, List.mem_cons_self, le_rfl, fun ψ hψ => by
    rw [List.mem_singleton.mp hψ]⟩

/-- A hypothesis in one line of width `φ.size`. -/
theorem hyp {φ : Formula V} (h : φ ∈ Γ) : DerivableInLinesAndFormulaSize Γ φ 1 φ.size :=
  ⟨[φ], IsProof.nil.hyp h, List.mem_cons_self, le_rfl, fun ψ hψ => by
    rw [List.mem_singleton.mp hψ]⟩

/-- Modus ponens, stacking the two derivations and taking the maximum line width. -/
theorem mp {m n w₁ w₂ : ℕ} {φ ψ : Formula V}
    (h₁ : DerivableInLinesAndFormulaSize Γ (imp φ ψ) m w₁)
    (h₂ : DerivableInLinesAndFormulaSize Γ φ n w₂) :
    DerivableInLinesAndFormulaSize Γ ψ (m + n + 1) (max w₁ w₂) := by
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
theorem id (φ : Formula V) : DerivableInLinesAndFormulaSize Γ (imp φ φ) 5 (9 * φ.size + 8) :=
  (((ax (IsAxiom.s φ (imp φ φ) φ)).mp (ax (IsAxiom.k φ (imp φ φ)))).mp
    (ax (IsAxiom.k φ φ))).mono (by omega) (by simp only [Proposition.size]; omega)

/-- Weakening under an antecedent `a`. -/
theorem lift {n w : ℕ} {φ : Formula V} (a : Formula V)
    (h : DerivableInLinesAndFormulaSize Γ φ n w) :
    DerivableInLinesAndFormulaSize Γ (imp a φ) (n + 2) (max w (2 * φ.size + a.size + 2)) :=
  ((ax (IsAxiom.k φ a)).mp h).mono (by omega) (by simp only [Proposition.size]; omega)

/-- Hypothetical syllogism with explicit line and width bounds. -/
theorem trans {m n w₁ w₂ : ℕ} {P Q R : Formula V}
    (h₁ : DerivableInLinesAndFormulaSize Γ (imp P Q) m w₁)
    (h₂ : DerivableInLinesAndFormulaSize Γ (imp Q R) n w₂) :
    DerivableInLinesAndFormulaSize Γ (imp P R) (m + n + 5)
      (max (max w₁ w₂) (3 * P.size + 2 * Q.size + 2 * R.size + 6)) :=
  (((ax (IsAxiom.s P Q R)).mp (h₂.lift P)).mp h₁).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- `a → (b₁ → ⋯ → bₖ → a)` with explicit line and width bounds. -/
private theorem imp_imps_self (a : Formula V) (Δ : List (Formula V)) :
    DerivableInLinesAndFormulaSize Γ (imp a (imps Δ a)) (5 + 6 * Δ.length)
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
    DerivableInLinesAndFormulaSize Γ (imps Δ a) (5 + 8 * Δ.length)
      (9 * (proofSize Δ + Δ.length) + 8) := by
  induction Δ with
  | nil => simp at h
  | cons b Δ ih =>
    rcases List.mem_cons.1 h with rfl | ha'
    · refine (imp_imps_self a Δ).mono (by simp; omega) ?_
      simp only [proofSize_cons, List.length_cons]
      omega
    · have hsz : a.size ≤ proofSize Δ := List.le_sum_of_mem (List.mem_map_of_mem ha')
      refine ((ih ha').lift b).mono (by simp; omega) ?_
      simp only [size_imps, proofSize_cons, List.length_cons]
      omega

/-- Distribution of `b₁ → ⋯ → bₖ →` over implication with explicit line and width bounds. -/
private theorem imps_dist (Δ : List (Formula V)) (φ ψ : Formula V) :
    DerivableInLinesAndFormulaSize Γ (imp (imps Δ (imp φ ψ)) (imp (imps Δ φ) (imps Δ ψ)))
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

end DerivableInLinesAndFormulaSize

namespace GrowsWithWidth

variable {Γ : List (Formula V)} {L₁ L₂ L₃ : List (Formula V)}

/-- Zero prepended lines. -/
private theorem refl (h : IsProof Γ L₁) : GrowsWithWidth Γ L₁ L₁ 0 0 :=
  LineProof.GrowsWith.refl (isProof_iff_lineProof.1 h)

/-- Growth composes, adding line counts and taking maximum width. -/
private theorem trans {m n w₁ w₂ : ℕ} (h₁ : GrowsWithWidth Γ L₁ L₂ m w₁)
    (h₂ : GrowsWithWidth Γ L₂ L₃ n w₂) :
    GrowsWithWidth Γ L₁ L₃ (m + n) (max w₁ w₂) :=
  (h₁.mono_pred fun _ h => h.trans (le_max_left _ _)).trans
    (h₂.mono_pred fun _ h => h.trans (le_max_right _ _))

/-- The extended list is a valid Frege proof. -/
private theorem proof {n w : ℕ} (h : GrowsWithWidth Γ L₁ L₂ n w) : IsProof Γ L₂ :=
  isProof_iff_lineProof.2 h.lineProof

/-- Monotonicity in line count and width. -/
private theorem mono {m n w₁ w₂ : ℕ} (h : GrowsWithWidth Γ L₁ L₂ m w₁)
    (hmn : m ≤ n) (hw : w₁ ≤ w₂) : GrowsWithWidth Γ L₁ L₂ n w₂ :=
  (LineProof.GrowsWith.mono h hmn).mono_pred fun _ hψ => hψ.trans hw

/-- Adding an axiom instance. -/
private theorem ax (h : IsProof Γ L₁) {φ : Formula V} (hφ : IsAxiom φ) :
    GrowsWithWidth Γ L₁ (φ :: L₁) 1 φ.size :=
  LineProof.GrowsWith.step (r := ⟨[], φ⟩) (isProof_iff_lineProof.1 h) (Or.inl ⟨rfl, hφ⟩)
    (by simp) le_rfl

/-- Adding a hypothesis. -/
private theorem hyp (h : IsProof Γ L₁) {φ : Formula V} (hφ : φ ∈ Γ) :
    GrowsWithWidth Γ L₁ (φ :: L₁) 1 φ.size :=
  LineProof.GrowsWith.hyp (isProof_iff_lineProof.1 h) hφ le_rfl

/-- Adding a modus ponens line. -/
private theorem mp (h : IsProof Γ L₁) {φ ψ : Formula V} (h₁ : φ ∈ L₁) (h₂ : imp φ ψ ∈ L₁) :
    GrowsWithWidth Γ L₁ (ψ :: L₁) 1 ψ.size :=
  LineProof.GrowsWith.step (r := ⟨[φ, imp φ ψ], ψ⟩) (isProof_iff_lineProof.1 h)
    (Or.inr ⟨φ, ψ, rfl⟩) (by simp [h₁, h₂]) le_rfl

/-- Appending a line- and width-bounded derivation onto an existing proof. -/
private theorem of_derivableInLinesAndFormulaSize (h : IsProof Γ L₁) {n w : ℕ} {φ : Formula V}
    (hd : DerivableInLinesAndFormulaSize Γ φ n w) :
    ∃ L₂, GrowsWithWidth Γ L₁ L₂ n w ∧ φ ∈ L₂ :=
  let ⟨M, hM, hφ, hlen, hw⟩ := hd
  ⟨M ++ L₁, LineProof.GrowsWith.of_append (isProof_iff_lineProof.1 (h.append hM)) hlen hw,
    List.mem_append_left _ hφ⟩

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
      (12 * (proofSize Δ + Δ.length + 2 * w) + 24) ∧ ∀ φ ∈ M, imps Δ φ ∈ L' :=
  LineProof.GrowsWith.simulate (imps Δ) (10 * (Δ.length + 1))
    (isProof_iff_lineProof.1 hM) (isProof_iff_lineProof.1 hL)
    (fun h' φ hφ hφM => by
      have hφw : φ.size ≤ w := hMw φ hφM
      rcases List.mem_append.mp hφ with hφΓ | hφΔ
      · have g₂ := GrowsWithWidth.hyp (isProof_iff_lineProof.2 h') hφΓ
        obtain ⟨L₃, g₃, h₃⟩ := GrowsWithWidth.imps_of_mem g₂.proof List.mem_cons_self Δ
        exact ⟨L₃, (g₂.trans g₃).mono (by omega) (by omega), h₃⟩
      · obtain ⟨L₂, g₂, h₂⟩ := GrowsWithWidth.of_derivableInLinesAndFormulaSize
          (isProof_iff_lineProof.2 h') (DerivableInLinesAndFormulaSize.imps_mem (Γ := Γ) hφΔ)
        exact ⟨L₂, g₂.mono (by omega) (by omega), h₂⟩)
    fun h' r hr hrc hp => by
      rcases hr with ⟨-, hax⟩ | ⟨φ, ψ, rfl⟩
      · have hφw : r.concl.size ≤ w := hMw r.concl hrc
        have g₂ := GrowsWithWidth.ax (isProof_iff_lineProof.2 h') hax
        obtain ⟨L₃, g₃, h₃⟩ := GrowsWithWidth.imps_of_mem g₂.proof List.mem_cons_self Δ
        exact ⟨L₃, (g₂.trans g₃).mono (by omega) (by omega), h₃⟩
      · have hφw : φ.size ≤ w := hMw φ (hp φ (by simp)).1
        have hψw : ψ.size ≤ w := hMw ψ hrc
        obtain ⟨L₂, g₂, h₂⟩ := GrowsWithWidth.of_derivableInLinesAndFormulaSize
          (isProof_iff_lineProof.2 h') (DerivableInLinesAndFormulaSize.imps_dist (Γ := Γ) Δ φ ψ)
        have g₃ := GrowsWithWidth.mp g₂.proof (g₂.subset (hp (imp φ ψ) (by simp)).2) h₂
        have g₄ := GrowsWithWidth.mp g₃.proof
          (List.mem_cons_of_mem _ (g₂.subset (hp φ (by simp)).2)) List.mem_cons_self
        refine ⟨_, ((g₂.trans g₃).trans g₄).mono (by omega) ?_, List.mem_cons_self⟩
        simp only [Proposition.size, size_imps]
        omega

/-- Deduction theorem on `DerivableInLinesAndFormulaSize`: discharge all hypotheses `Δ`
simultaneously. -/
theorem DerivableInLinesAndFormulaSize.deduction {Γ Δ : List (Formula V)} {φ : Formula V} {n w : ℕ}
    (h : DerivableInLinesAndFormulaSize (Γ ++ Δ) φ n w) :
    DerivableInLinesAndFormulaSize Γ (imps Δ φ) (10 * (Δ.length + 1) * n)
      (12 * (proofSize Δ + Δ.length + 2 * w) + 24) := by
  obtain ⟨M, hM, hφ, hlen, hMw⟩ := h
  obtain ⟨L', g, hmem⟩ := hM.deduction_withWidth hMw (L := []) IsProof.nil
  exact ⟨L', g.proof, hmem φ hφ, g.length_of_nil.trans (Nat.mul_le_mul_left _ hlen),
    g.forall_mem (by simp)⟩

/-- Single-hypothesis deduction theorem on `DerivableInLinesAndFormulaSize`. -/
private theorem DerivableInLinesAndFormulaSize.deduction_single {Γ : List (Formula V)}
    {α φ : Formula V} {n w : ℕ} (h : DerivableInLinesAndFormulaSize (Γ ++ [α]) φ n w) :
    DerivableInLinesAndFormulaSize Γ (imp α φ) (20 * n) (12 * (α.size + 1 + 2 * w) + 24) := by
  simpa only [imps_cons, imps_nil, List.length_singleton, proofSize_cons, proofSize_nil,
    Nat.add_zero] using h.deduction

/-! ### Classical propositional combinators and Kalmár connective rules -/

section Combinators

open DerivableInLinesAndFormulaSize

variable {Γ : List (Formula V)}

/-- Ex falso quodlibet: `⊥ → φ`. -/
theorem DerivableInLinesAndFormulaSize.exFalso (φ : Formula V) :
    DerivableInLinesAndFormulaSize Γ (imp ⊥ φ) 8 (5 * φ.size + 18) :=
  ((ax (IsAxiom.k ⊥ (Proposition.neg φ))).trans (ax (IsAxiom.dne φ))).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- Classical case split: `(α → φ) → ((¬α → φ) → φ)`. -/
private theorem DerivableInLinesAndFormulaSize.caseSplit (α φ : Formula V) :
    DerivableInLinesAndFormulaSize Γ (imp (imp α φ) (imp (imp (Proposition.neg α) φ) φ))
      6700 (3000 * (α.size + φ.size) + 8000) := by
  set Γ₁ := Γ ++ [imp α φ, imp (Proposition.neg α) φ]
  have h1 : DerivableInLinesAndFormulaSize (Γ₁ ++ [Proposition.neg φ]) (imp α φ) 1 (imp α φ).size :=
    hyp (by simp [Γ₁])
  have h2 : DerivableInLinesAndFormulaSize (Γ₁ ++ [Proposition.neg φ]) (imp (Proposition.neg α) φ) 1
      (imp (Proposition.neg α) φ).size := hyp (by simp [Γ₁])
  have h3 : DerivableInLinesAndFormulaSize (Γ₁ ++ [Proposition.neg φ]) (Proposition.neg φ) 1
      (Proposition.neg φ).size := hyp (by simp)
  have hd := ((ax (IsAxiom.dne φ)).mp (h3.mp (h2.mp (h1.trans h3))).deduction_single).deduction
  refine hd.mono (by simp only [List.length_cons, List.length_nil]; omega) ?_
  simp only [Proposition.size, proofSize_cons, proofSize_nil, List.length_cons, List.length_nil]
  omega

/-- Classical case split applied directly to derivations of `α → φ` and `¬α → φ`. -/
private theorem DerivableInLinesAndFormulaSize.byCases {n₁ n₂ w₁ w₂ : ℕ} {α φ : Formula V}
    (h₁ : DerivableInLinesAndFormulaSize Γ (imp α φ) n₁ w₁)
    (h₂ : DerivableInLinesAndFormulaSize Γ (imp (Proposition.neg α) φ) n₂ w₂) :
    DerivableInLinesAndFormulaSize Γ φ (n₁ + n₂ + 6702)
      (max (max w₁ w₂) (3000 * (α.size + φ.size) + 8000)) :=
  (((caseSplit α φ).mp h₁).mp h₂).mono (by omega) (by omega)

/-- Tautology `φ → (¬ψ → ¬(φ → ψ))` in constant line count and linear width. -/
private theorem imp_tf_taut (φ ψ : Formula V) :
    DerivableInLinesAndFormulaSize Γ (imp φ (imp (Proposition.neg ψ) (Proposition.neg (imp φ ψ))))
      200 (80 * (φ.size + ψ.size) + 200) := by
  set Δ := [φ, Proposition.neg ψ, imp φ ψ]
  have hφ : DerivableInLinesAndFormulaSize (Γ ++ Δ) φ 1 φ.size := hyp (by simp [Δ])
  have hnψ : DerivableInLinesAndFormulaSize (Γ ++ Δ) (Proposition.neg ψ) 1
      (Proposition.neg ψ).size := hyp (by simp [Δ])
  have himp : DerivableInLinesAndFormulaSize (Γ ++ Δ) (imp φ ψ) 1 (imp φ ψ).size :=
    hyp (by simp [Δ])
  refine (hnψ.mp (himp.mp hφ)).deduction.mono (by simp [Δ]) ?_
  simp only [Δ, Proposition.size, proofSize_cons, proofSize_nil, List.length_cons, List.length_nil]
  omega

/-- From `φ` and `ψ`, derive `φ ∧ ψ`. -/
private theorem and_tt {n₁ n₂ w₁ w₂ : ℕ} {φ ψ : Formula V}
    (h₁ : DerivableInLinesAndFormulaSize Γ φ n₁ w₁)
    (h₂ : DerivableInLinesAndFormulaSize Γ ψ n₂ w₂) :
    DerivableInLinesAndFormulaSize Γ (.and φ ψ) (n₁ + n₂ + 3)
      (max (max w₁ w₂) (2 * φ.size + 2 * ψ.size + 3)) :=
  (((ax (IsAxiom.andIntro φ ψ)).mp h₁).mp h₂).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- Combine signed derivations of `φ` and `ψ` into a signed derivation of `χ` for a binary
connective whose truth value is `out` whenever `b₁ = d₁` or `b₂ = d₂`, and `!out` otherwise. -/
private theorem kalmar_binary {Γ : List (Formula V)} {φ ψ χ : Formula V}
    {n₁ n₂ w₁ w₂ n w : ℕ} {b₁ b₂ b : Bool} (d₁ d₂ out : Bool)
    (hb : b = if b₁ == d₁ || b₂ == d₂ then out else !out)
    (hP : DerivableInLinesAndFormulaSize Γ (Formula.signed b₁ φ) n₁ w₁)
    (hQ : DerivableInLinesAndFormulaSize Γ (Formula.signed b₂ ψ) n₂ w₂)
    (hL : DerivableInLinesAndFormulaSize Γ (Formula.signed d₁ φ) n₁ w₁ →
      DerivableInLinesAndFormulaSize Γ (Formula.signed out χ) n w)
    (hR : DerivableInLinesAndFormulaSize Γ (Formula.signed d₂ ψ) n₂ w₂ →
      DerivableInLinesAndFormulaSize Γ (Formula.signed out χ) n w)
    (hB : DerivableInLinesAndFormulaSize Γ (Formula.signed (!d₁) φ) n₁ w₁ →
      DerivableInLinesAndFormulaSize Γ (Formula.signed (!d₂) ψ) n₂ w₂ →
      DerivableInLinesAndFormulaSize Γ (Formula.signed (!out) χ) n w) :
    DerivableInLinesAndFormulaSize Γ (Formula.signed b χ) n w := by
  subst hb
  cases b₁ <;> cases b₂ <;> cases d₁ <;> cases d₂
  all_goals first | exact hL hP | exact hR hQ | exact hB hP hQ

end Combinators

/-! ### Kalmár evaluation and quantitative truth-table completeness -/

/-- **Kalmár evaluation**: under the signed hypotheses `A.map (signed (v ·) ∘ σ)` covering all
atoms of `T`, `signed (T.eval v) (T.subst σ)` is derivable with linear line count `202 * T.size`
and linear formula width `80 * (T.subst σ).size + 200`. -/
theorem kalmar_eval {α : Type*} (A : List α) (σ : α → Formula V) (v : α → Bool) (T : Formula α)
    (hA : ∀ a ∈ T.atoms, a ∈ A) :
    DerivableInLinesAndFormulaSize (A.map fun a => Formula.signed (v a) (σ a))
      (Formula.signed (T.eval v) (T.subst σ))
      (202 * T.size) (80 * (T.subst σ).size + 200) := by
  open DerivableInLinesAndFormulaSize in
  induction T with
  | atom a =>
    have hmem : Formula.signed (v a) (σ a) ∈ A.map fun x => Formula.signed (v x) (σ x) :=
      List.mem_map.2 ⟨a, hA a List.mem_cons_self, rfl⟩
    exact (hyp hmem).mono (by simp [Proposition.size]) (by circuit_bound [Proposition.subst])
  | falsum =>
    exact (id ⊥).mono (by simp [Proposition.size]) (by simp [Proposition.subst, Proposition.size])
  | and P Q ihP ihQ | or P Q ihP ihQ | imp P Q ihP ihQ =>
    have hP := ihP fun a ha => hA a (List.mem_append_left _ ha)
    have hQ := ihQ fun a ha => hA a (List.mem_append_right _ ha)
    first
      | refine kalmar_binary false false false ?_ hP hQ
          (fun h => ((ax (.andElimL _ _)).trans h).mono ?_ ?_)
          (fun h => ((ax (.andElimR _ _)).trans h).mono ?_ ?_)
          (fun h₁ h₂ => (and_tt h₁ h₂).mono ?_ ?_)
      | refine kalmar_binary true true true ?_ hP hQ
          (fun h => ((ax (.orIntroL _ _)).mp h).mono ?_ ?_)
          (fun h => ((ax (.orIntroR _ _)).mp h).mono ?_ ?_)
          (fun h₁ h₂ => (((ax (.orElim _ _ ⊥)).mp h₁).mp h₂).mono ?_ ?_)
      | refine kalmar_binary false true true ?_ hP hQ
          (fun h => (h.trans (exFalso _)).mono ?_ ?_)
          (fun h => (h.lift _).mono ?_ ?_)
          (fun h₁ h₂ => (((imp_tf_taut _ _).mp h₁).mp h₂).mono ?_ ?_)
    · cases hP : P.eval v <;> cases hQ : Q.eval v <;> simp [hP, hQ]
    all_goals
      simp only [Formula.signed, Bool.not_false, ↓reduceIte,
        subst_and, subst_or, subst_imp, Proposition.size]
      omega

/-- Eliminating all `A.length` signed antecedents by classical case splitting over a duplicate-free
atom list `A`. -/
private theorem caseSplit_elim {α : Type*} {Γ : List (Formula V)}
    (A : List α) (hnd : A.Nodup) (σ : α → Formula V) (φ : Formula V) {L₀ W₀ : ℕ}
    (hleaf : ∀ v : α → Bool,
      DerivableInLinesAndFormulaSize Γ (imps (A.map fun a => Formula.signed (v a) (σ a)) φ) L₀ W₀) :
    DerivableInLinesAndFormulaSize Γ φ (2 ^ A.length * (L₀ + 6702))
      (max W₀ (3000 * (proofSize (A.map σ) + 3 * A.length + φ.size) + 8000)) := by
  classical
  induction A generalizing L₀ W₀ with
  | nil =>
    have h0 := hleaf fun _ => false
    simpa only [List.map_nil, imps_nil, List.length_nil, pow_zero, one_mul] using
      h0.mono (by omega) (le_max_left _ _)
  | cons a A ih =>
    obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hstep (v : α → Bool) :
        DerivableInLinesAndFormulaSize Γ (imps (A.map fun x => Formula.signed (v x) (σ x)) φ)
          (2 * L₀ + 6702)
          (max W₀
            (3000 * ((σ a).size + (proofSize (A.map σ) + 3 * A.length + φ.size)) + 8000)) := by
      have hbranch (b : Bool) :
          DerivableInLinesAndFormulaSize Γ
            (imp (Formula.signed b (σ a)) (imps (A.map fun x => Formula.signed (v x) (σ x)) φ))
            L₀ W₀ := by
        let vb : α → Bool := fun x => if x = a then b else v x
        have hmb : A.map (fun x => Formula.signed (vb x) (σ x)) =
            A.map (fun x => Formula.signed (v x) (σ x)) :=
          List.map_congr_left fun x hx => by
            have hne : x ≠ a := fun h => ha_not (h ▸ hx)
            simp [vb, hne]
        simpa only [List.map_cons, imps_cons, vb, ↓reduceIte, hmb] using hleaf vb
      exact ((Formula.signed_true (σ a) ▸ hbranch true).byCases
        (Formula.signed_false (σ a) ▸ hbranch false)).mono (by omega)
        (by circuit_bound [List.length_map])
    refine (ih hnd' hstep).mono ?_ ?_
    · rw [List.length_cons, pow_succ, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    · simp only [List.map_cons, proofSize_cons, List.length_cons]
      omega

/-- **Quantitative Kalmár completeness over substituted templates**: if `T` is a Boolean tautology
whose atoms all appear in a duplicate-free list `A`, then for any substitution `σ` and hypotheses
`Γ`, `T.subst σ` is derivable in at most `2 ^ A.length * (2020 * (A.length + 1) * T.size + 6702)`
lines of maximum symbol size
`3000 * (proofSize (A.map σ) + 3 * A.length + (T.subst σ).size) + 8000`. -/
theorem derivableInLinesAndFormulaSize_of_valid {α : Type*} {Γ : List (Formula V)}
    (A : List α) (hnd : A.Nodup) (σ : α → Formula V) (T : Formula α)
    (hA : ∀ a ∈ T.atoms, a ∈ A) (hvalid : ∀ v : α → Bool, T.eval v = true) :
    DerivableInLinesAndFormulaSize Γ (T.subst σ)
      (2 ^ A.length * (2020 * (A.length + 1) * T.size + 6702))
      (3000 * (proofSize (A.map σ) + 3 * A.length + (T.subst σ).size) + 8000) := by
  have hleaf (v : α → Bool) :
      DerivableInLinesAndFormulaSize Γ
        (imps (A.map fun a => Formula.signed (v a) (σ a)) (T.subst σ))
        (2020 * (A.length + 1) * T.size)
        (3000 * (proofSize (A.map σ) + 3 * A.length + (T.subst σ).size) + 8000) := by
    have hk := kalmar_eval A σ v T hA
    rw [hvalid v, Formula.signed_true] at hk
    have hk' : DerivableInLinesAndFormulaSize (Γ ++ A.map fun a => Formula.signed (v a) (σ a))
        (T.subst σ) (202 * T.size) (80 * (T.subst σ).size + 200) :=
      hk.mono_hyp (List.subset_append_right _ _)
    exact hk'.deduction.mono (by circuit_bound [List.length_map])
      (by circuit_bound [List.length_map])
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
    obtain ⟨L₁, hL₁, hψ, -, -⟩ := derivableInLinesAndFormulaSize_of_valid (Γ := Γ) ψ.atoms.dedup
      (List.nodup_dedup _) Formula.var ψ (fun a ha => List.mem_dedup.2 ha) hvalid
    rw [subst_var] at hψ
    obtain ⟨L₂, g₂, hΓ⟩ := Grows.collect hL₁ (Δ := Γ) fun δ hδ => Or.inl hδ
    obtain ⟨L₃, g₃, hφ⟩ := Grows.imps_elim g₂.proof (g₂.subset hψ) hΓ
    exact ⟨L₃, g₃.proof, hφ⟩

/-! ### Biconditional congruence and structural replacement toolkit -/

section Biconditional

variable {Γ : List (Formula V)}

/-- Reflexivity of biconditional: `φ ↔ φ`. -/
theorem DerivableInLinesAndFormulaSize.iff_refl (φ : Formula V) :
    DerivableInLinesAndFormulaSize Γ (Formula.iff φ φ) 13 (9 * φ.size + 8) :=
  (and_tt (id φ) (id φ)).mono (by omega) (by simp only [Proposition.size]; omega)

/-- Left projection of a biconditional: from `φ ↔ ψ`, derive `φ → ψ`. -/
theorem DerivableInLinesAndFormulaSize.iff_mp_imp {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInLinesAndFormulaSize Γ (Formula.iff φ ψ) n w) :
    DerivableInLinesAndFormulaSize Γ (imp φ ψ) (n + 2) (max w (3 * φ.size + 3 * ψ.size + 5)) :=
  ((ax (IsAxiom.andElimL (imp φ ψ) (imp ψ φ))).mp h).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- Right projection of a biconditional: from `φ ↔ ψ`, derive `ψ → φ`. -/
theorem DerivableInLinesAndFormulaSize.iff_mpr_imp {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInLinesAndFormulaSize Γ (Formula.iff φ ψ) n w) :
    DerivableInLinesAndFormulaSize Γ (imp ψ φ) (n + 2) (max w (3 * φ.size + 3 * ψ.size + 5)) :=
  ((ax (IsAxiom.andElimR (imp φ ψ) (imp ψ φ))).mp h).mono (by omega)
    (by simp only [Proposition.size]; omega)

/-- Forward modus ponens across a biconditional: from `φ ↔ ψ` and `φ`, derive `ψ`. -/
theorem DerivableInLinesAndFormulaSize.iff_mp {n₁ n₂ w₁ w₂ : ℕ} {φ ψ : Formula V}
    (hiff : DerivableInLinesAndFormulaSize Γ (Formula.iff φ ψ) n₁ w₁)
    (hφ : DerivableInLinesAndFormulaSize Γ φ n₂ w₂) :
    DerivableInLinesAndFormulaSize Γ ψ (n₁ + n₂ + 3)
      (max (max w₁ w₂) (3 * φ.size + 3 * ψ.size + 5)) :=
  (hiff.iff_mp_imp.mp hφ).mono (by omega) (by omega)

/-- Backward modus ponens across a biconditional: from `φ ↔ ψ` and `ψ`, derive `φ`. -/
theorem DerivableInLinesAndFormulaSize.iff_mpr {n₁ n₂ w₁ w₂ : ℕ} {φ ψ : Formula V}
    (hiff : DerivableInLinesAndFormulaSize Γ (Formula.iff φ ψ) n₁ w₁)
    (hψ : DerivableInLinesAndFormulaSize Γ ψ n₂ w₂) :
    DerivableInLinesAndFormulaSize Γ φ (n₁ + n₂ + 3)
      (max (max w₁ w₂) (3 * φ.size + 3 * ψ.size + 5)) :=
  (hiff.iff_mpr_imp.mp hψ).mono (by omega) (by omega)

/-- Symmetry of biconditional: from `φ ↔ ψ`, derive `ψ ↔ φ`. -/
theorem DerivableInLinesAndFormulaSize.iff_symm {n w : ℕ} {φ ψ : Formula V}
    (h : DerivableInLinesAndFormulaSize Γ (Formula.iff φ ψ) n w) :
    DerivableInLinesAndFormulaSize Γ (Formula.iff ψ φ) (2 * n + 7)
      (max w (4 * φ.size + 4 * ψ.size + 7)) :=
  (and_tt h.iff_mpr_imp h.iff_mp_imp).mono (by omega) (by simp only [Proposition.size]; omega)

/-- Transitivity of biconditional: from `φ ↔ ψ` and `ψ ↔ χ`, derive `φ ↔ χ`. -/
theorem DerivableInLinesAndFormulaSize.iff_trans {n₁ n₂ w₁ w₂ : ℕ} {φ ψ χ : Formula V}
    (h₁ : DerivableInLinesAndFormulaSize Γ (Formula.iff φ ψ) n₁ w₁)
    (h₂ : DerivableInLinesAndFormulaSize Γ (Formula.iff ψ χ) n₂ w₂) :
    DerivableInLinesAndFormulaSize Γ (Formula.iff φ χ) (2 * n₁ + 2 * n₂ + 21)
      (max (max w₁ w₂) (4 * φ.size + 4 * ψ.size + 4 * χ.size + 8)) :=
  (and_tt (h₁.iff_mp_imp.trans h₂.iff_mp_imp) (h₂.iff_mpr_imp.trans h₁.iff_mpr_imp)).mono
    (by omega) (by simp only [Proposition.size]; omega)

/-- Binary connective congruence derived via `derivableInLinesAndFormulaSize_of_valid`: from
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
    (hA : DerivableInLinesAndFormulaSize Γ (Formula.iff A A') n₁ w₁)
    (hB : DerivableInLinesAndFormulaSize Γ (Formula.iff B B') n₂ w₂) :
    DerivableInLinesAndFormulaSize Γ (Formula.iff (op' A B) (op' A' B')) (n₁ + n₂ + 6000002)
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
    by_cases h0 : v 0 = v 2 <;> by_cases h1 : v 1 = v 3 <;> simp [h0, h1]
  have hT_subst : T.subst σ =
      imp (Formula.iff A A') (imp (Formula.iff B B') (Formula.iff (op' A B) (op' A' B'))) := by
    simp only [T, Formula.iff, subst_imp, subst_and, hop]
    rfl
  have hd := derivableInLinesAndFormulaSize_of_valid (Γ := Γ) (List.finRange 4)
    (List.nodup_finRange 4) σ T (fun a _ => List.mem_finRange a) hvalid
  rw [hT_subst] at hd
  have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
  refine ((hd.mp hA).mp hB).mono (by circuit_bound [List.length_finRange]) ?_
  circuit_bound [hfr, List.map_cons, List.map_nil, List.length_finRange, Proposition.size, hsub, σ]

/-- Biconditional congruence for conjunction: from `A ↔ A'` and `B ↔ B'`, derive
`A ∧ B ↔ A' ∧ B'`. -/
theorem DerivableInLinesAndFormulaSize.iff_congr_and {n₁ n₂ w₁ w₂ : ℕ} {A B A' B' : Formula V}
    (hA : DerivableInLinesAndFormulaSize Γ (Formula.iff A A') n₁ w₁)
    (hB : DerivableInLinesAndFormulaSize Γ (Formula.iff B B') n₂ w₂) :
    DerivableInLinesAndFormulaSize Γ (Formula.iff (.and A B) (.and A' B')) (n₁ + n₂ + 6000002)
      (max (max w₁ w₂) (16000 * (A.size + B.size + A'.size + B'.size) + 100000)) :=
  iff_congr_binary Proposition.and Proposition.and (· && ·)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by decide) (fun _ _ => rfl) hA hB

/-- Biconditional congruence for disjunction: from `A ↔ A'` and `B ↔ B'`, derive
`A ∨ B ↔ A' ∨ B'`. -/
theorem DerivableInLinesAndFormulaSize.iff_congr_or {n₁ n₂ w₁ w₂ : ℕ} {A B A' B' : Formula V}
    (hA : DerivableInLinesAndFormulaSize Γ (Formula.iff A A') n₁ w₁)
    (hB : DerivableInLinesAndFormulaSize Γ (Formula.iff B B') n₂ w₂) :
    DerivableInLinesAndFormulaSize Γ (Formula.iff (.or A B) (.or A' B')) (n₁ + n₂ + 6000002)
      (max (max w₁ w₂) (16000 * (A.size + B.size + A'.size + B'.size) + 100000)) :=
  iff_congr_binary Proposition.or Proposition.or (· || ·)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by decide) (fun _ _ => rfl) hA hB

/-- Biconditional congruence for implication: from `A ↔ A'` and `B ↔ B'`, derive
`(A → B) ↔ (A' → B')`. -/
theorem DerivableInLinesAndFormulaSize.iff_congr_imp {n₁ n₂ w₁ w₂ : ℕ} {A B A' B' : Formula V}
    (hA : DerivableInLinesAndFormulaSize Γ (Formula.iff A A') n₁ w₁)
    (hB : DerivableInLinesAndFormulaSize Γ (Formula.iff B B') n₂ w₂) :
    DerivableInLinesAndFormulaSize Γ (Formula.iff (imp A B) (imp A' B')) (n₁ + n₂ + 6000002)
      (max (max w₁ w₂) (16000 * (A.size + B.size + A'.size + B'.size) + 100000)) :=
  iff_congr_binary Proposition.imp Proposition.imp (fun a b => !a || b)
    (fun _ _ _ => rfl) (fun v a b => Proposition.eval_imp_bool v a b)
    (by decide) (fun _ _ => rfl) hA hB

/-- Biconditional congruence for negation: from `A ↔ A'`, derive `¬A ↔ ¬A'`. -/
theorem DerivableInLinesAndFormulaSize.iff_congr_neg {n w : ℕ} {A A' : Formula V}
    (hA : DerivableInLinesAndFormulaSize Γ (Formula.iff A A') n w) :
    DerivableInLinesAndFormulaSize Γ (Formula.iff (Proposition.neg A) (Proposition.neg A'))
      (n + 6000015) (max w (16000 * (A.size + A'.size + 2) + 100000)) :=
  (hA.iff_congr_imp (iff_refl ⊥)).mono (by omega) (by simp only [Proposition.size]; omega)

/-- **Structural biconditional replacement**: if `σ a ↔ σ' a` is derivable for every atom `a` of
a template `T` in at most `n₀` lines of width `w₀`, then `T.subst σ ↔ T.subst σ'` is derivable in
`T.size * (n₀ + 6000002)` lines of width
`max w₀ (16000 * ((T.subst σ).size + (T.subst σ').size) + 100000)`. -/
theorem derivableInLinesAndFormulaSize_iff_subst {α : Type*} {Γ : List (Formula V)}
    {σ σ' : α → Formula V} {n₀ w₀ : ℕ} (T : Formula α)
    (h : ∀ a ∈ T.atoms, DerivableInLinesAndFormulaSize Γ (Formula.iff (σ a) (σ' a)) n₀ w₀) :
    DerivableInLinesAndFormulaSize Γ (Formula.iff (T.subst σ) (T.subst σ'))
      (T.size * (n₀ + 6000002))
      (max w₀ (16000 * ((T.subst σ).size + (T.subst σ').size) + 100000)) := by
  induction T with
  | atom a =>
    exact (h a List.mem_cons_self).mono (by simp [Proposition.size]) (le_max_left _ _)
  | falsum =>
    exact (DerivableInLinesAndFormulaSize.iff_refl ⊥).mono (by simp [Proposition.size])
      (by simp [Proposition.subst, Proposition.size])
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    have hA := ihA fun a ha => h a (List.mem_append_left _ ha)
    have hB := ihB fun a ha => h a (List.mem_append_right _ ha)
    first
      | refine (hA.iff_congr_and hB).mono ?_ ?_
      | refine (hA.iff_congr_or hB).mono ?_ ?_
      | refine (hA.iff_congr_imp hB).mono ?_ ?_
    · circuit_bound [Proposition.size]
    · circuit_bound [subst_and, subst_or, subst_imp, Proposition.size]

end Biconditional

/-! ### Symbol-size-tracked Frege derivability and tautology compilation -/

section SizedFrege

/-- `φ` has a pure Frege proof from `Γ` of total symbol size (sum of `Proposition.size` over all
lines, `Frege.proofSize`) at most `s`. -/
@[expose] def DerivableInSymbolSize (Γ : List (Formula V)) (φ : Formula V) (s : ℕ) : Prop :=
  ∃ M, IsProof Γ M ∧ φ ∈ M ∧ proofSize M ≤ s

/-- `Γ` has a pure Frege refutation (a proof of `⊥`) of total symbol size (sum of
`Proposition.size` over all lines, `Frege.proofSize`) at most `s`. -/
abbrev RefutableInSymbolSize (Γ : List (Formula V)) (s : ℕ) : Prop :=
  DerivableInSymbolSize Γ ⊥ s

/-- `L'` extends a Frege proof `L` from `Γ` by prepending lines of total symbol size at most `s`. -/
@[expose] def GrowsSize (Γ L L' : List (Formula V)) (s : ℕ) : Prop :=
  ∃ M, L' = M ++ L ∧ IsProof Γ L' ∧ proofSize M ≤ s

/-- Every line- and formula-size-bounded derivation gives a `DerivableInSymbolSize` bound of
`n * w`. -/
theorem DerivableInLinesAndFormulaSize.derivableInSymbolSize {Γ : List (Formula V)}
    {φ : Formula V} {n w : ℕ}
    (h : DerivableInLinesAndFormulaSize Γ φ n w) : DerivableInSymbolSize Γ φ (n * w) :=
  let ⟨L, hL, hφ, _, hps⟩ := h.exists_proofSize_le
  ⟨L, hL, hφ, hps⟩

theorem DerivableInSymbolSize.mono {Γ : List (Formula V)} {φ : Formula V} {s t : ℕ}
    (h : DerivableInSymbolSize Γ φ s) (hst : s ≤ t) : DerivableInSymbolSize Γ φ t :=
  let ⟨M, hM, hφ, hs⟩ := h
  ⟨M, hM, hφ, hs.trans hst⟩

theorem DerivableInSymbolSize.dAx {Γ : List (Formula V)} {φ : Formula V} (h : IsAxiom φ) :
    DerivableInSymbolSize Γ φ φ.size :=
  ⟨[φ], IsProof.nil.ax h, List.mem_cons_self, by simp⟩

theorem DerivableInSymbolSize.dHyp {Γ : List (Formula V)} {φ : Formula V} (h : φ ∈ Γ) :
    DerivableInSymbolSize Γ φ φ.size :=
  ⟨[φ], IsProof.nil.hyp h, List.mem_cons_self, by simp⟩

theorem DerivableInSymbolSize.dMp {Γ : List (Formula V)} {φ ψ : Formula V} {s₁ s₂ : ℕ}
    (h₁ : DerivableInSymbolSize Γ (imp φ ψ) s₁) (h₂ : DerivableInSymbolSize Γ φ s₂) :
    DerivableInSymbolSize Γ ψ (ψ.size + s₁ + s₂) := by
  obtain ⟨M₁, hM₁, h1, hs₁⟩ := h₁
  obtain ⟨M₂, hM₂, h2, hs₂⟩ := h₂
  refine ⟨ψ :: (M₂ ++ M₁), (hM₁.append hM₂).mp (List.mem_append_left _ h2)
    (List.mem_append_right _ h1), List.mem_cons_self, ?_⟩
  simp only [proofSize_cons, proofSize_append]
  omega

/-- Apply modus ponens twice to a curried implication `φ → ψ → χ`. -/
theorem DerivableInSymbolSize.dMp2 {Γ : List (Formula V)} {φ ψ χ : Formula V} {s₁ s₂ s₃ : ℕ}
    (h₁ : DerivableInSymbolSize Γ (imp φ (imp ψ χ)) s₁)
    (h₂ : DerivableInSymbolSize Γ φ s₂) (h₃ : DerivableInSymbolSize Γ ψ s₃) :
    DerivableInSymbolSize Γ χ (ψ.size + 2 * χ.size + 1 + s₁ + s₂ + s₃) :=
  ((h₁.dMp h₂).dMp h₃).mono (by simp only [Proposition.size]; omega)

/-- Hypothetical syllogism in `DerivableInSymbolSize`: chain proofs of `A → B` and `B → C` into a
proof of `A → C` via `K` and `S` with explicit linear symbol-size overhead. -/
theorem DerivableInSymbolSize.trans {Γ : List (Formula V)} {A B C : Formula V} {s₁ s₂ : ℕ}
    (h₁ : DerivableInSymbolSize Γ (imp A B) s₁) (h₂ : DerivableInSymbolSize Γ (imp B C) s₂) :
    DerivableInSymbolSize Γ (imp A C) (s₁ + s₂ + 8 * A.size + 6 * B.size + 7 * C.size + 16) :=
  (((DerivableInSymbolSize.dAx (.s A B C)).dMp
    ((DerivableInSymbolSize.dAx (.k (imp B C) A)).dMp h₂)).dMp h₁).mono
    (by simp only [Proposition.size]; omega)

/-- **Closed atom-free evaluation in `Frege`**: every atom-free formula `φ` (`φ.atoms = []`) has
a `Frege` proof of `Formula.signed (φ.eval (fun _ => false)) φ` of total symbol size at most
`202 * φ.size * (80 * φ.size + 200)`, proved via `kalmar_eval`. -/
theorem DerivableInSymbolSize.eval_closed {Γ : List (Formula V)} {φ : Formula V}
    (hφ : φ.atoms = []) :
    DerivableInSymbolSize Γ (Formula.signed (φ.eval (fun _ => false)) φ)
      (202 * φ.size * (80 * φ.size + 200)) := by
  simpa only [subst_var] using
    ((kalmar_eval ([] : List V) var (fun _ => false) φ (by simp [hφ])).mono_hyp
      (List.nil_subset Γ)).derivableInSymbolSize

theorem GrowsSize.refl {Γ L : List (Formula V)} (hL : IsProof Γ L) : GrowsSize Γ L L 0 :=
  ⟨[], rfl, hL, le_rfl⟩

theorem GrowsSize.proof {Γ L L' : List (Formula V)} {s : ℕ} (h : GrowsSize Γ L L' s) :
    IsProof Γ L' :=
  let ⟨_, _, hL', _⟩ := h
  hL'

theorem GrowsSize.subset {Γ L L' : List (Formula V)} {s : ℕ} (h : GrowsSize Γ L L' s) :
    ∀ φ ∈ L, φ ∈ L' := by
  obtain ⟨M, rfl, -, -⟩ := h
  exact fun _ hφ => List.mem_append_right M hφ

theorem GrowsSize.mono {Γ L L' : List (Formula V)} {s t : ℕ} (h : GrowsSize Γ L L' s)
    (hst : s ≤ t) : GrowsSize Γ L L' t :=
  let ⟨M, hEq, hL', hs⟩ := h
  ⟨M, hEq, hL', hs.trans hst⟩

theorem GrowsSize.trans {Γ L L₁ L₂ : List (Formula V)} {s₁ s₂ : ℕ}
    (h₁ : GrowsSize Γ L L₁ s₁) (h₂ : GrowsSize Γ L₁ L₂ s₂) :
    GrowsSize Γ L L₂ (s₁ + s₂) := by
  obtain ⟨M₁, rfl, -, hs₁⟩ := h₁
  obtain ⟨M₂, rfl, hL₂, hs₂⟩ := h₂
  refine ⟨M₂ ++ M₁, by simp [List.append_assoc], by simpa [List.append_assoc] using hL₂, ?_⟩
  rw [proofSize_append]
  omega

/-- Replay a `DerivableInSymbolSize (Γ ++ Δ)` proof on top of a `Frege.IsProof Γ L` containing
`Δ`, keeping the exact symbol-size budget `s`. -/
theorem GrowsSize.cut {Γ Δ L : List (Formula V)} {φ : Formula V} {s : ℕ}
    (hL : IsProof Γ L) (hΔ : ∀ δ ∈ Δ, δ ∈ L) (hφ : DerivableInSymbolSize (Γ ++ Δ) φ s) :
    ∃ L', GrowsSize Γ L L' s ∧ φ ∈ L' := by
  obtain ⟨M, hM, hφM, hsM⟩ := hφ
  obtain ⟨M', hM', hmem, hsub, -, -⟩ := (isProof_iff_lineProof.1 hM).comp
    (isProof_iff_lineProof.1 hL) fun x hx => (List.mem_append.1 hx).imp_right (hΔ x)
  exact ⟨M' ++ L, ⟨M', rfl, isProof_iff_lineProof.2 hM',
    ((hsub.map Proposition.size).sum_le_sum fun _ _ => Nat.zero_le _).trans hsM⟩, hmem φ hφM⟩

/-- Append a `DerivableInSymbolSize Γ φ s` proof onto `L`. -/
theorem GrowsSize.of_derivableInSymbolSize {Γ L : List (Formula V)} (hL : IsProof Γ L)
    {φ : Formula V} {s : ℕ} (hφ : DerivableInSymbolSize Γ φ s) :
    ∃ L', GrowsSize Γ L L' s ∧ φ ∈ L' := by
  obtain ⟨M, hM, hφM, hsM⟩ := hφ
  exact ⟨M ++ L, ⟨M, rfl, hL.append hM, hsM⟩, List.mem_append_left L hφM⟩

/-- Append a single modus ponens step onto `L`. -/
theorem GrowsSize.mp {Γ L : List (Formula V)} (hL : IsProof Γ L) {φ ψ : Formula V}
    (h₁ : imp φ ψ ∈ L) (h₂ : φ ∈ L) : GrowsSize Γ L (ψ :: L) ψ.size :=
  ⟨[ψ], rfl, hL.mp h₂ h₁, by simp⟩

/-- Explicit constant multiplier for compiling a `k`-atom tautology of template size `t`
via `Cslib.Logic.PL.Frege.derivableInLinesAndFormulaSize_of_valid`. -/
@[expose] def tautBound (k t : ℕ) : ℕ :=
  2 ^ k * (2020 * (k + 1) * t + 6702) * (3000 * (3 * k + t) + 8000)

/-- **Sized Frege tautology compilation**: every propositional tautology `ψ : Formula (Fin k)`,
instantiated with arbitrary formulas `A : Fin k → Formula V` of size at most `M`, has a pure Frege
proof of total symbol size at most `tautBound k ψ.size * (M + 1)`. -/
theorem derivableInSymbolSize_tautSubst {Γ : List (Formula V)} {k : ℕ} (ψ : Formula (Fin k))
    (hψ : ∀ σ : Fin k → Bool, ψ.eval σ = true)
    (A : Fin k → Formula V) {M : ℕ} (hA : ∀ i, (A i).size ≤ M) :
    DerivableInSymbolSize Γ (Proposition.subst A ψ) (tautBound k ψ.size * (M + 1)) := by
  have hd := derivableInLinesAndFormulaSize_of_valid (Γ := Γ) (List.finRange k)
    (List.nodup_finRange k) A ψ (fun a _ => List.mem_finRange a) hψ
  obtain ⟨L, hL, hmem, -, hsz⟩ := hd.exists_proofSize_le
  refine ⟨L, hL, hmem, hsz.trans ?_⟩
  have hmap : proofSize ((List.finRange k).map A) ≤ k * M := by
    refine (proofSize_le_mul (w := M) fun φ hφ => ?_).trans (by simp)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    exact hA i
  have hsub : (Proposition.subst A ψ).size ≤ ψ.size * (M + 1) :=
    (size_subst_le fun a _ => hA a).trans (Nat.mul_le_mul_left _ (by omega))
  have h1 : proofSize ((List.finRange k).map A) + 3 * k + (Proposition.subst A ψ).size ≤
      (3 * k + ψ.size) * (M + 1) := by
    have hk : k * M ≤ 3 * k * M := Nat.mul_le_mul_right M (by omega)
    simp only [Nat.add_mul, Nat.mul_add, mul_one] at hsub ⊢
    omega
  have hw : 3000 * (proofSize ((List.finRange k).map A) + 3 * (List.finRange k).length +
      (Proposition.subst A ψ).size) + 8000 ≤ (3000 * (3 * k + ψ.size) + 8000) * (M + 1) := by
    rw [List.length_finRange, Nat.add_mul, Nat.mul_assoc]
    have := Nat.mul_le_mul_left 3000 h1
    have h8 : 8000 ≤ 8000 * (M + 1) := Nat.le_mul_of_pos_right 8000 (Nat.succ_pos M)
    omega
  calc _ ≤ (2 ^ k * (2020 * (k + 1) * ψ.size + 6702)) *
        ((3000 * (3 * k + ψ.size) + 8000) * (M + 1)) := by
          simpa only [List.length_finRange] using Nat.mul_le_mul_left _ hw
    _ = tautBound k ψ.size * (M + 1) := by simp only [tautBound, Nat.mul_assoc]

/-- Apply a propositional tautology `imps prems concl` to premises already present in a Frege proof
`L`, extending `L` by total symbol size at most
`(tautBound k (imps prems concl).size + (imps prems concl).size * prems.length) * (M + 1)`. -/
theorem GrowsSize.addTaut {Γ L : List (Formula V)} (hL : IsProof Γ L)
    {k : ℕ} (prems : List (Formula (Fin k))) (concl : Formula (Fin k))
    (htaut : ∀ σ : Fin k → Bool, (imps prems concl).eval σ = true)
    (A : Fin k → Formula V) {M : ℕ} (hA : ∀ i, (A i).size ≤ M)
    (hprems : ∀ p ∈ prems, Proposition.subst A p ∈ L) :
    ∃ L', GrowsSize Γ L L'
      ((tautBound k (imps prems concl).size + (imps prems concl).size * prems.length) * (M + 1)) ∧
      Proposition.subst A concl ∈ L' := by
  have hsubst_imps : ∀ (ps : List (Formula (Fin k))) (c : Formula (Fin k)),
      Proposition.subst A (imps ps c) =
        imps (ps.map (Proposition.subst A)) (Proposition.subst A c) := by
    intro ps c
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [imps_cons, subst_imp, ih]
  obtain ⟨L₁, g₁, h₁⟩ :=
    GrowsSize.of_derivableInSymbolSize hL
      (derivableInSymbolSize_tautSubst (imps prems concl) htaut A hA)
  rw [hsubst_imps] at h₁
  have hdet : ∀ (ps : List (Formula (Fin k))) (L₀ : List (Formula V)) (hL₀ : IsProof Γ L₀),
      imps (ps.map (Proposition.subst A)) (Proposition.subst A concl) ∈ L₀ →
      (∀ p ∈ ps, Proposition.subst A p ∈ L₀) →
      (imps ps concl).size ≤ (imps prems concl).size →
      ∃ L₂, GrowsSize Γ L₀ L₂ ((imps prems concl).size * ps.length * (M + 1)) ∧
        Proposition.subst A concl ∈ L₂ := by
    intro ps
    induction ps with
    | nil =>
      intro L₀ hL₀ hmem _ _
      exact ⟨L₀, (GrowsSize.refl hL₀).mono (Nat.zero_le _), hmem⟩
    | cons p ps ih =>
      intro L₀ hL₀ hmem hp hsz
      simp only [List.map_cons, imps_cons] at hmem
      have gstep := GrowsSize.mp hL₀ hmem (hp p List.mem_cons_self)
      have hsz_tail : (imps ps concl).size ≤ (imps prems concl).size := by
        simp only [imps_cons, Proposition.size] at hsz; omega
      obtain ⟨L₂, g₂, h₂⟩ := ih _ gstep.proof List.mem_cons_self
        (fun q hq => List.mem_cons_of_mem _ (hp q (List.mem_cons_of_mem _ hq))) hsz_tail
      have hsz_head : (imps (ps.map (Proposition.subst A)) (Proposition.subst A concl)).size ≤
          (imps prems concl).size * (M + 1) := by
        rw [← hsubst_imps]
        exact (size_subst_le fun a _ => hA a).trans (Nat.mul_le_mul hsz_tail (by omega))
      refine ⟨L₂, (gstep.trans g₂).mono ?_, h₂⟩
      rw [List.length_cons, Nat.mul_add (imps prems concl).size, mul_one, Nat.add_mul, Nat.add_comm]
      exact Nat.add_le_add_left hsz_head _
  obtain ⟨L₂, g₂, h₂⟩ := hdet prems L₁ g₁.proof h₁
    (fun p hp => g₁.subset _ (hprems p hp)) le_rfl
  exact ⟨L₂, (g₁.trans g₂).mono (by rw [Nat.add_mul]), h₂⟩

/-- Derive `concl.subst A` in `Frege` from a `k`-atom tautology `imps (hyps ++ prems) concl`,
direct hypothesis memberships `hhyps` in `Γ`, and `DerivableInSymbolSize` proofs of the remaining
premises `prems`, summing the derived premise budgets with the tautology, hypothesis, and
detachment overhead `(tautBound k t + t * ((hyps ++ prems).length + 1)) * (M + 1)` where
`t = (imps (hyps ++ prems) concl).size`. -/
theorem DerivableInSymbolSize.of_taut {Γ : List (Formula V)}
    {k : ℕ} (hyps prems : List (Formula (Fin k))) (concl : Formula (Fin k))
    (htaut : ∀ σ : Fin k → Bool, (imps (hyps ++ prems) concl).eval σ = true)
    (A : Fin k → Formula V) {M : ℕ} (hA : ∀ i, (A i).size ≤ M)
    (hhyps : ∀ h ∈ hyps, Proposition.subst A h ∈ Γ)
    {budgets : List ℕ}
    (hprems : List.Forall₂
      (fun p s => DerivableInSymbolSize Γ (Proposition.subst A p) s) prems budgets) :
    DerivableInSymbolSize Γ (Proposition.subst A concl)
      (budgets.sum +
        (tautBound k (imps (hyps ++ prems) concl).size +
          (imps (hyps ++ prems) concl).size * ((hyps ++ prems).length + 1)) * (M + 1)) := by
  have hbase : ∀ (ps : List (Formula (Fin k))) (bs : List ℕ),
      List.Forall₂ (fun p s => DerivableInSymbolSize Γ (Proposition.subst A p) s) ps bs →
      ∃ L₁, IsProof Γ L₁ ∧ (∀ p ∈ ps, Proposition.subst A p ∈ L₁) ∧ proofSize L₁ ≤ bs.sum := by
    intro ps bs h
    induction h with
    | nil => exact ⟨[], .nil, by simp, le_rfl⟩
    | cons hp _ ih =>
      obtain ⟨L₁, hL₁, hmem₁, hs₁⟩ := hp
      obtain ⟨L₂, hL₂, hmem₂, hs₂⟩ := ih
      refine ⟨L₁ ++ L₂, hL₂.append hL₁, fun q hq => ?_, ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq'
        · exact List.mem_append_left _ hmem₁
        · exact List.mem_append_right _ (hmem₂ q hq')
      · rw [proofSize_append, List.sum_cons]
        omega
  obtain ⟨L₁, hL₁, hmem₁, hsz₁⟩ := hbase prems budgets hprems
  have haddHyps : ∀ (hs : List (Formula (Fin k))), (∀ h ∈ hs, Proposition.subst A h ∈ Γ) →
      ∃ L₂, IsProof Γ L₂ ∧ (∀ h ∈ hs, Proposition.subst A h ∈ L₂) ∧ (∀ φ ∈ L₁, φ ∈ L₂) ∧
        proofSize L₂ ≤ proofSize L₁ + (hs.map Proposition.size).sum * (M + 1) := by
    intro hs
    induction hs with
    | nil => exact fun _ => ⟨L₁, hL₁, by simp, fun _ h => h, by simp⟩
    | cons h hs ih =>
      intro hhs
      obtain ⟨L₂, hL₂, hmem₂, hsub₂, hsz₂⟩ := ih fun q hq => hhs q (List.mem_cons_of_mem _ hq)
      refine ⟨Proposition.subst A h :: L₂, hL₂.hyp (hhs h List.mem_cons_self), fun q hq => ?_,
        fun φ hφ => List.mem_cons_of_mem _ (hsub₂ φ hφ), ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem₂ q hq')
      · have hsub_sz : (Proposition.subst A h).size ≤ h.size * (M + 1) :=
          (size_subst_le fun a _ => hA a).trans (Nat.mul_le_mul_left _ (by omega))
        rw [proofSize_cons, List.map_cons, List.sum_cons, Nat.add_mul]
        omega
  obtain ⟨L₂, hL₂, hmemH, hsub₁, hsz₂⟩ := haddHyps hyps hhyps
  have hsum_hyps : ∀ (hs : List (Formula (Fin k))),
      (hs.map Proposition.size).sum ≤ (imps (hs ++ prems) concl).size := by
    intro hs
    induction hs with
    | nil => exact Nat.zero_le _
    | cons h hs ih => simp only [List.cons_append, imps_cons, Proposition.size, List.map_cons,
        List.sum_cons]; omega
  obtain ⟨L', ⟨M', rfl, hL', hszM⟩, hconcl⟩ := GrowsSize.addTaut hL₂ (hyps ++ prems) concl htaut A
    hA fun p hp => (List.mem_append.1 hp).elim (hmemH p) (fun hp' => hsub₁ _ (hmem₁ p hp'))
  refine ⟨M' ++ L₂, hL', hconcl, ?_⟩
  have hhyps_le := Nat.mul_le_mul_right (M + 1) (hsum_hyps hyps)
  rw [proofSize_append, Nat.mul_add (imps (hyps ++ prems) concl).size, mul_one,
    ← Nat.add_assoc, Nat.add_mul]
  omega

/-- Fast kernel-decidable universal quantifier over `Fin k → Bool` for compiling fixed-atom
tautology templates. -/
@[expose] def allBool : (k : ℕ) → ((Fin k → Bool) → Bool) → Bool
  | 0, f => f Fin.elim0
  | k + 1, f =>
    allBool k (fun σ => f (Fin.cons false σ)) && allBool k (fun σ => f (Fin.cons true σ))

theorem allBool_eq_true_iff : ∀ {k : ℕ} {f : (Fin k → Bool) → Bool},
    allBool k f = true ↔ ∀ σ, f σ = true
  | 0, f => ⟨fun h σ => by rw [Subsingleton.elim σ Fin.elim0]; exact h, fun h => h Fin.elim0⟩
  | k + 1, f => by
    simp only [allBool, Bool.and_eq_true, allBool_eq_true_iff]
    constructor
    · rintro ⟨hF, hT⟩ σ
      have heq : σ = Fin.cons (σ 0) (fun i => σ i.succ) := (Fin.cons_self_tail σ).symm
      rw [heq]
      cases σ 0
      · exact hF _
      · exact hT _
    · intro h
      exact ⟨fun σ => h _, fun σ => h _⟩

end SizedFrege

end Cslib.Logic.PL.Frege
