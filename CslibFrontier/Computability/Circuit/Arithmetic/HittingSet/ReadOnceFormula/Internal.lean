/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
import CslibFrontier.Foundations.Data.MvPolynomial.DisjointVars
import CslibFrontier.Foundations.Data.MvPolynomial.SubstituteOne
import Mathlib.Tactic.FinCases

/-!
# Internal helpers for read-once arithmetic formulas

Shared Layer-A helpers imported privately by `DerivRank`, `WhiteBox`, `Generator`, `OneSparse`,
and `Hardness` (never publicly exported by `ReadOnceFormula`): raw binary-gate normal forms,
variable-support / `pderiv` / multilinear Taylor-splitting lemmas, and `svRankBin` combinatorics.
-/

open Finset MvPolynomial
open Cslib.ForMathlib.MvPolynomial
  (C_mem_restrictDegree X_mem_restrictDegree aeval_update_X_C_monomial
    mul_mem_restrictDegree_of_disjoint_vars)

public section

namespace Cslib.Circuits.ReadOnceFormula.Internal

/-! ### Binary gate normal forms and support bounds -/

private theorem gate_bin_eq_gate₂ {F : Type*} {n : ℕ} {op : ArithOp F}
    (hop : (arithSignature F).Arity op = 2)
    (args : Fin ((arithSignature F).Arity op) → Formula (arithSignature F) n) :
    Formula.gate (σ := arithSignature F) op args =
      Formula.gate₂ (σ := arithSignature F) op hop (args (hop ▸ 0)) (args (hop ▸ 1)) := by
  cases op with
  | const _ => cases hop
  | add | mul =>
    dsimp only [Formula.gate₂]
    congr 1
    funext a
    fin_cases a <;> rfl

/-- Rewrite a raw `.add` gate as `Formula.gate₂`. -/
theorem gate_add_eq_gate₂ {F : Type*} {n : ℕ} (args : Fin 2 → Formula (arithSignature F) n) :
    Formula.gate (σ := arithSignature F) .add args =
      Formula.gate₂ (σ := arithSignature F) .add rfl (args 0) (args 1) :=
  gate_bin_eq_gate₂ (op := .add) rfl args

/-- Rewrite a raw `.mul` gate as `Formula.gate₂`. -/
theorem gate_mul_eq_gate₂ {F : Type*} {n : ℕ} (args : Fin 2 → Formula (arithSignature F) n) :
    Formula.gate (σ := arithSignature F) .mul args =
      Formula.gate₂ (σ := arithSignature F) .mul rfl (args 0) (args 1) :=
  gate_bin_eq_gate₂ (op := .mul) rfl args

/-- Variable support of a raw `.add` gate. -/
theorem varSupport_gate_add {F : Type*} {n : ℕ} (args : Fin 2 → Formula (arithSignature F) n) :
    (Formula.gate (σ := arithSignature F) .add args).varSupport =
      (args 0).varSupport ∪ (args 1).varSupport := by
  rw [gate_add_eq_gate₂, Formula.varSupport_gate₂]

/-- Variable support of a raw `.mul` gate. -/
theorem varSupport_gate_mul {F : Type*} {n : ℕ} (args : Fin 2 → Formula (arithSignature F) n) :
    (Formula.gate (σ := arithSignature F) .mul args).varSupport =
      (args 0).varSupport ∪ (args 1).varSupport := by
  rw [gate_mul_eq_gate₂, Formula.varSupport_gate₂]

/-- Read-once characterization on a raw `.add` gate. -/
theorem isReadOnce_gate_add_iff {F : Type*} {n : ℕ} {args : Fin 2 → Formula (arithSignature F) n} :
    (Formula.gate (σ := arithSignature F) .add args).IsReadOnce ↔
      Disjoint (args 0).varSupport (args 1).varSupport ∧ (args 0).IsReadOnce ∧
        (args 1).IsReadOnce := by
  rw [gate_add_eq_gate₂, Formula.isReadOnce_add_iff]

/-- Read-once characterization on a raw `.mul` gate. -/
theorem isReadOnce_gate_mul_iff {F : Type*} {n : ℕ} {args : Fin 2 → Formula (arithSignature F) n} :
    (Formula.gate (σ := arithSignature F) .mul args).IsReadOnce ↔
      Disjoint (args 0).varSupport (args 1).varSupport ∧ (args 0).IsReadOnce ∧
        (args 1).IsReadOnce := by
  rw [gate_mul_eq_gate₂, Formula.isReadOnce_mul_iff]

/-- `0`-justification characterization on a raw `.add` gate. -/
theorem isZeroJustified_gate_add_iff {F : Type*} [CommSemiring F] {n : ℕ}
    {args : Fin 2 → Formula (arithSignature F) n} :
    (Formula.gate (σ := arithSignature F) .add args).IsZeroJustified ↔
      (args 0).IsZeroJustified ∧ (args 1).IsZeroJustified := by
  rw [gate_add_eq_gate₂, Formula.isZeroJustified_add_iff]

/-- `0`-justification characterization on a raw `.mul` gate. -/
theorem isZeroJustified_gate_mul_iff {F : Type*} [CommSemiring F] {n : ℕ}
    {args : Fin 2 → Formula (arithSignature F) n} :
    (Formula.gate (σ := arithSignature F) .mul args).IsZeroJustified ↔
      (args 0).arithPoly.eval 0 ≠ 0 ∧ (args 1).arithPoly.eval 0 ≠ 0 ∧
        (args 0).IsZeroJustified ∧ (args 1).IsZeroJustified := by
  rw [gate_mul_eq_gate₂, Formula.isZeroJustified_mul_iff]

/-- Semantic polynomial of a binary addition gate. -/
theorem arithPoly_gate₂_add {F : Type*} [CommSemiring F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).arithPoly =
      Φ₁.arithPoly + Φ₂.arithPoly := rfl

/-- Semantic polynomial of a binary multiplication gate. -/
theorem arithPoly_gate₂_mul {F : Type*} [CommSemiring F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).arithPoly =
      Φ₁.arithPoly * Φ₂.arithPoly := rfl

/-- Every variable appearing in `Φ.arithPoly` lies in `Φ.varSupport`. -/
theorem arithPoly_vars_subset_varSupport {F : Type*} [CommSemiring F] {n : ℕ}
    (Φ : Formula (arithSignature F) n) : Φ.arithPoly.vars ⊆ Φ.varSupport := by
  induction Φ with
  | input _ => exact MvPolynomial.vars_X_subset
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.arithPoly_const]
    | add =>
      rw [Formula.arithPoly_add, varSupport_gate_add]
      exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset_union (ih 0) (ih 1))
    | mul =>
      rw [Formula.arithPoly_mul, varSupport_gate_mul]
      exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union (ih 0) (ih 1))

/-- A formula with empty variable support computes a constant polynomial. -/
theorem arithPoly_eq_C_of_varSupport_eq_empty {F : Type*} [CommSemiring F] {n : ℕ}
    {Φ : Formula (arithSignature F) n} (h : Φ.varSupport = ∅) :
    Φ.arithPoly = C (Φ.arithPoly.coeff 0) :=
  MvPolynomial.vars_eq_empty_iff_eq_C.mp
    (Finset.subset_empty.mp ((arithPoly_vars_subset_varSupport _).trans h.subset))

/-- Differentiating with respect to a variable outside `Φ.varSupport` gives zero. -/
theorem pderiv_eq_zero_of_notMem_varSupport {F : Type*} [CommSemiring F] {n : ℕ}
    {Φ : Formula (arithSignature F) n} {i : Fin n} (hi : i ∉ Φ.varSupport) :
    pderiv i Φ.arithPoly = 0 :=
  MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hm => hi (arithPoly_vars_subset_varSupport _ hm)

/-- Differentiating `Φ₁` with respect to a variable in a disjoint `Φ₀.varSupport` gives zero. -/
theorem pderiv_eq_zero_of_disjoint {F : Type*} [CommSemiring F] {n : ℕ}
    {Φ₀ Φ₁ : Formula (arithSignature F) n} (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport)
    {i : Fin n} (hi : i ∈ Φ₀.varSupport) :
    pderiv i Φ₁.arithPoly = 0 :=
  pderiv_eq_zero_of_notMem_varSupport (Finset.disjoint_left.mp hdisj hi)

/-! ### Multilinear degree bounds and Taylor splitting -/

private theorem arithPoly_mem_restrictDegree_one {F : Type*} [CommSemiring F] {n : ℕ}
    {Φ : Formula (arithSignature F) n} (h : Φ.IsSyntacticallyMultilinear) :
    Φ.arithPoly ∈ MvPolynomial.restrictDegree (Fin n) F 1 := by
  induction Φ with
  | input j => exact X_mem_restrictDegree le_rfl j
  | gate op args ih =>
    rcases h with ⟨hdisj, hargs⟩
    cases op with
    | const c => exact C_mem_restrictDegree 1 c
    | add => exact Submodule.add_mem _ (ih 0 (hargs 0)) (ih 1 (hargs 1))
    | mul =>
      exact mul_mem_restrictDegree_of_disjoint_vars (ih 0 (hargs 0)) (ih 1 (hargs 1))
        (Disjoint.mono (arithPoly_vars_subset_varSupport _) (arithPoly_vars_subset_varSupport _)
          (hdisj rfl (by decide : (0 : Fin 2) ≠ 1)))

/-- Every syntactically multilinear formula has individual degree at most `1` in every variable. -/
theorem degreeOf_arithPoly_le_one {F : Type*} [CommSemiring F] {n : ℕ}
    {Φ : Formula (arithSignature F) n} (h : Φ.IsSyntacticallyMultilinear) (i : Fin n) :
    Φ.arithPoly.degreeOf i ≤ 1 :=
  MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
    (MvPolynomial.mem_restrictDegree _ _ _).mp (arithPoly_mem_restrictDegree_one h) m hm i

private theorem tsub_single_add_of_eq_one {n : ℕ} {m : Fin n →₀ ℕ} {j : Fin n} (hmj : m j = 1) :
    m - Finsupp.single j 1 + Finsupp.single j 1 = m ∧
      (m - Finsupp.single j 1 : Fin n →₀ ℕ) j = 0 := by
  refine ⟨Finsupp.ext fun k => ?_, by simp [hmj]⟩
  by_cases hk : k = j <;> simp [hk, hmj]

/-- A non-constant multilinear polynomial has at least one nonzero partial derivative. -/
theorem exists_pderiv_ne_zero_of_not_const {F : Type*} [CommSemiring F] {n : ℕ}
    {p : MvPolynomial (Fin n) F} (hml : ∀ i, p.degreeOf i ≤ 1) (hnc : ∀ c : F, p ≠ C c) :
    ∃ j : Fin n, pderiv j p ≠ 0 := by
  by_contra hall
  push Not at hall
  have hvars : p.vars = ∅ := by
    by_contra hne
    obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hne
    obtain ⟨m, hm, hmj_sup⟩ := (MvPolynomial.mem_vars_iff_mem_support j).mp hj
    have hmj_ne : m j ≠ 0 := Finsupp.mem_support_iff.mp hmj_sup
    have hmj_le : m j ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support j hm).trans (hml j)
    obtain ⟨hadd, hval⟩ := tsub_single_add_of_eq_one (by omega : m j = 1)
    have h0 := congrArg (fun q => q.coeff (m - Finsupp.single j 1)) (hall j)
    rw [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_pderiv, hadd, hval,
      Nat.cast_zero, zero_add, mul_one] at h0
    exact MvPolynomial.mem_support_iff.mp hm h0
  exact hnc (p.coeff 0) (MvPolynomial.vars_eq_empty_iff_eq_C.mp hvars)

private theorem coeff_aeval_update_zero {F : Type*} [CommSemiring F] {n : ℕ}
    (j : Fin n) (p : MvPolynomial (Fin n) F) (m : Fin n →₀ ℕ) :
    (MvPolynomial.aeval (Function.update (X (R := F)) j 0) p).coeff m =
      if m j = 0 then p.coeff m else 0 := by
  classical
  have hupd : Function.update (X (R := F)) j (0 : MvPolynomial (Fin n) F) =
      Function.update (X (R := F)) j (C 0) :=
    congrArg (Function.update (X (R := F)) j) (map_zero C).symm
  rw [hupd]
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp₁, hp₂,
      AddMonoidAlgebra.coeff_add, add_apply]
    split_ifs <;> simp
  | monomial d a =>
    rw [aeval_update_X_C_monomial]
    by_cases hdj : d j = 0
    · have herase : d.erase j = d := Finsupp.erase_of_notMem_support (by simp [hdj])
      rw [hdj, pow_zero, mul_one, herase, MvPolynomial.coeff_monomial]
      split_ifs with hdm hm0 <;> try rfl
      subst hdm
      exact absurd hdj hm0
    · rw [zero_pow hdj, mul_zero, map_zero, AddMonoidAlgebra.coeff_zero, zero_apply,
        MvPolynomial.coeff_monomial]
      split_ifs with hm0 hdm <;> try rfl
      subst hdm
      exact absurd hm0 hdj

/-- Multilinear degree-`1` splitting `p = p|_{X_j = 0} + X_j * ∂_j p` with both pieces
independent of `j`. -/
theorem eq_aeval_update_zero_add_X_mul_pderiv {F : Type*} [CommSemiring F] {n : ℕ}
    (j : Fin n) {p : MvPolynomial (Fin n) F} (hdeg : p.degreeOf j ≤ 1) :
    p = MvPolynomial.aeval (Function.update (X (R := F)) j 0) p + X j * pderiv j p ∧
      j ∉ (MvPolynomial.aeval (Function.update (X (R := F)) j 0) p).vars ∧
      j ∉ (pderiv j p).vars := by
  classical
  have hpd_zero : ∀ m : Fin n →₀ ℕ, m j ≠ 0 → (pderiv j p).coeff m = 0 := fun m hm0 => by
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.notMem_support_iff.mp
      (MvPolynomial.notMem_support_of_degreeOf_lt j (by
        simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        omega)), zero_mul]
  refine ⟨?_, fun hm => ?_, fun hm => ?_⟩
  · ext m
    rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_aeval_update_zero, mul_comm (X j),
      MvPolynomial.coeff_mul_X']
    by_cases hm0 : m j = 0
    · rw [ite_eq_left hm0, ite_eq_right (fun h => Finsupp.mem_support_iff.mp h hm0), add_zero]
    · rw [ite_eq_right hm0, zero_add]
      by_cases hm1 : m j = 1
      · obtain ⟨hsub, hmj0⟩ := tsub_single_add_of_eq_one hm1
        rw [ite_eq_left (Finsupp.mem_support_iff.mpr hm0), MvPolynomial.coeff_pderiv, hsub, hmj0]
        simp
      · rw [MvPolynomial.notMem_support_iff.mp
          (MvPolynomial.notMem_support_of_degreeOf_lt j (by omega : p.degreeOf j < m j))]
        split_ifs
        · exact (hpd_zero (m - Finsupp.single j 1) (by
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega)).symm
        · rfl
  · rcases (MvPolynomial.mem_vars_iff_mem_support j).mp hm with ⟨m, hms, hmj⟩
    have hc := MvPolynomial.mem_support_iff.mp hms
    rw [coeff_aeval_update_zero, ite_eq_right (Finsupp.mem_support_iff.mp hmj)] at hc
    exact hc rfl
  · rcases (MvPolynomial.mem_vars_iff_mem_support j).mp hm with ⟨m, hms, hmj⟩
    exact MvPolynomial.mem_support_iff.mp hms (hpd_zero m (Finsupp.mem_support_iff.mp hmj))

/-! ### Horton–Strahler rank combinatorics -/

/-- Binary Horton–Strahler rank combiner on child supports and ranks. -/
abbrev svRankBin {α : Type*} [DecidableEq α] (s₀ s₁ : Finset α) (r₀ r₁ : ℕ) : ℕ :=
  if s₀ = ∅ then r₁
  else if s₁ = ∅ then r₀
  else if r₀ = r₁ then r₀ + 1
  else max r₀ r₁

private theorem svRankBin_comm {α : Type*} [DecidableEq α] {s₀ s₁ : Finset α} {r₀ r₁ : ℕ}
    (hz₀ : s₀ = ∅ → r₀ = 0) (hz₁ : s₁ = ∅ → r₁ = 0) :
    svRankBin s₀ s₁ r₀ r₁ = svRankBin s₁ s₀ r₁ r₀ := by
  dsimp only [svRankBin]
  grind

private theorem svRankBin_pos {α : Type*} [DecidableEq α] {s₀ s₁ : Finset α} {r₀ r₁ : ℕ}
    (hne : (s₀ ∪ s₁).Nonempty) (h0 : s₀.Nonempty → 1 ≤ r₀) (h1 : s₁.Nonempty → 1 ≤ r₁) :
    1 ≤ svRankBin s₀ s₁ r₀ r₁ := by
  dsimp only [svRankBin]
  by_cases hem0 : s₀ = ∅
  · rw [ite_eq_left hem0]
    exact h1 (by simpa [hem0] using hne)
  · have hr0 := h0 (Finset.ne_empty_iff_nonempty.mp hem0)
    rw [ite_eq_right hem0]
    split_ifs <;> omega

/-- Left lower bound `r₀ ≤ svRankBin s₀ s₁ r₀ r₁`. -/
theorem le_svRankBin_left {α : Type*} [DecidableEq α] {s₀ s₁ : Finset α} {r₀ r₁ : ℕ}
    (hz₀ : s₀ = ∅ → r₀ = 0) : r₀ ≤ svRankBin s₀ s₁ r₀ r₁ := by
  dsimp only [svRankBin]
  grind

/-- Right lower bound `r₁ ≤ svRankBin s₀ s₁ r₀ r₁`. -/
theorem le_svRankBin_right {α : Type*} [DecidableEq α] {s₀ s₁ : Finset α} {r₀ r₁ : ℕ}
    (hz₀ : s₀ = ∅ → r₀ = 0) (hz₁ : s₁ = ∅ → r₁ = 0) : r₁ ≤ svRankBin s₀ s₁ r₀ r₁ := by
  rw [svRankBin_comm hz₀ hz₁]
  exact le_svRankBin_left hz₁

/-- Monotonicity of `svRankBin` in its left arguments. -/
theorem svRankBin_mono_left {α : Type*} [DecidableEq α] {s₀' s₀ s₁ : Finset α} {r₀' r₀ r₁ : ℕ}
    (hs : s₀' ⊆ s₀) (hr : r₀' ≤ r₀) (hz₁ : s₁ = ∅ → r₁ = 0) :
    svRankBin s₀' s₁ r₀' r₁ ≤ svRankBin s₀ s₁ r₀ r₁ := by
  have hem : s₀ = ∅ → s₀' = ∅ := fun h => Finset.subset_empty.mp (hs.trans h.subset)
  dsimp only [svRankBin]
  grind

/-- Monotonicity of `svRankBin` in its right arguments. -/
theorem svRankBin_mono_right {α : Type*} [DecidableEq α] {s₀ s₁' s₁ : Finset α} {r₀ r₁' r₁ : ℕ}
    (hs : s₁' ⊆ s₁) (hr : r₁' ≤ r₁) (hz₀ : s₀ = ∅ → r₀ = 0)
    (hz₁' : s₁' = ∅ → r₁' = 0) (hz₁ : s₁ = ∅ → r₁ = 0) :
    svRankBin s₀ s₁' r₀ r₁' ≤ svRankBin s₀ s₁ r₀ r₁ := by
  rw [svRankBin_comm hz₀ hz₁', svRankBin_comm hz₀ hz₁]
  exact svRankBin_mono_left hs hr hz₀

/-- Rank increase when `r₀ ≤ r₁` in the nonempty binary combiner. -/
theorem svRankBin_succ_le_of_le {r₀ r₁ : ℕ} (h : r₀ ≤ r₁) :
    r₀ + 1 ≤ if r₀ = r₁ then r₀ + 1 else max r₀ r₁ := by
  split_ifs <;> omega

/-- Inductive Horton–Strahler cardinality step for `svRankBin`. -/
theorem two_pow_sub_one_le_card_svRankBin {α : Type*} [DecidableEq α]
    {s₀ s₁ : Finset α} {r₀ r₁ : ℕ} (hdisj : Disjoint s₀ s₁) (hne : (s₀ ∪ s₁).Nonempty)
    (ih0 : s₀.Nonempty → 2 ^ (r₀ - 1) ≤ s₀.card)
    (ih1 : s₁.Nonempty → 2 ^ (r₁ - 1) ≤ s₁.card)
    (hr0 : s₀.Nonempty → 1 ≤ r₀) :
    2 ^ (svRankBin s₀ s₁ r₀ r₁ - 1) ≤ (s₀ ∪ s₁).card := by
  rw [Finset.card_union_of_disjoint hdisj]
  dsimp only [svRankBin]
  by_cases h0 : s₀ = ∅
  · rw [ite_eq_left h0]
    exact (ih1 (by simpa [h0] using hne)).trans (Nat.le_add_left _ _)
  · have hne0 := Finset.ne_empty_iff_nonempty.mp h0
    rw [ite_eq_right h0]
    by_cases h1 : s₁ = ∅
    · rw [ite_eq_left h1]
      exact (ih0 hne0).trans (Nat.le_add_right _ _)
    · have hne1 := Finset.ne_empty_iff_nonempty.mp h1
      rw [ite_eq_right h1]
      have hle0 := ih0 hne0
      have hle1 := ih1 hne1
      have hpos0 := hr0 hne0
      split_ifs with heq
      · have hpow0 : 2 ^ r₀ = 2 * 2 ^ (r₀ - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos0, pow_succ']
        rw [← heq] at hle1
        rw [Nat.add_sub_cancel, hpow0]
        omega
      · rcases Nat.le_total r₀ r₁ with hle | hle
        · rw [max_eq_right hle]
          exact hle1.trans (Nat.le_add_left _ _)
        · rw [max_eq_left hle]
          exact hle0.trans (Nat.le_add_right _ _)

/-- A formula with empty variable support has Horton–Strahler rank `0`. -/
theorem svRank_eq_zero_of_varSupport_eq_empty {F : Type*} {n : ℕ}
    {Φ : Formula (arithSignature F) n} (h : Φ.varSupport = ∅) : Φ.svRank = 0 := by
  induction Φ with
  | input _ => simp at h
  | gate op args ih =>
    cases op with
    | const _ => exact Formula.svRank_const _ _
    | add | mul =>
      simp only [varSupport_gate_add, varSupport_gate_mul, Finset.union_eq_empty] at h
      simp only [gate_add_eq_gate₂, gate_mul_eq_gate₂, Formula.svRank_add, Formula.svRank_mul,
        ite_eq_left h.1]
      exact ih 1 h.2

/-- Every formula with nonempty variable support has Horton–Strahler rank at least `1`. -/
theorem one_le_svRank_of_nonempty {F : Type*} {n : ℕ}
    {Φ : Formula (arithSignature F) n} (h : Φ.varSupport.Nonempty) : 1 ≤ Φ.svRank := by
  induction Φ with
  | input _ => rw [Formula.svRank_input]
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.varSupport, supportInterpretation] at h
    | add | mul =>
      simp only [varSupport_gate_add, varSupport_gate_mul] at h
      simp only [gate_add_eq_gate₂, gate_mul_eq_gate₂, Formula.svRank_add, Formula.svRank_mul]
      exact svRankBin_pos h (ih 0) (ih 1)

/-- Left child rank monotonicity at a multiplication gate. -/
theorem svRank_le_mul_left {F : Type*} {n : ℕ} (Φ₀ Φ₁ : Formula (arithSignature F) n) :
    Φ₀.svRank ≤ (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₀ Φ₁).svRank := by
  rw [Formula.svRank_mul]
  exact le_svRankBin_left svRank_eq_zero_of_varSupport_eq_empty

/-- Right child rank monotonicity at a multiplication gate. -/
theorem svRank_le_mul_right {F : Type*} {n : ℕ} (Φ₀ Φ₁ : Formula (arithSignature F) n) :
    Φ₁.svRank ≤ (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₀ Φ₁).svRank := by
  rw [Formula.svRank_mul]
  exact le_svRankBin_right svRank_eq_zero_of_varSupport_eq_empty
    svRank_eq_zero_of_varSupport_eq_empty

end Cslib.Circuits.ReadOnceFormula.Internal
