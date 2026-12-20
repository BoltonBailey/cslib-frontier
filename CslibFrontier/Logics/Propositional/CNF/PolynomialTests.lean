/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
public import CslibFrontier.Logics.Propositional.CNF.ParityTests
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Tactic.FinsetCard

/-!
# Polynomial compilation of CNF parity tests over `𝔽₂`

For a propositional clause `c : Clause V`, its violation bit `!c.eval σ` on an assignment
`σ : V → Bool` expands over `𝔽₂ = ZMod 2` into a multilinear sum of monomials
(`Cslib.Logic.PL.Clause.falsifyMonomials`): a tautological clause expands to `∅` (`0`), the empty
clause expands to `{∅}` (`1`), and a nontautological clause with positive variables `P` and
negative variables `N` expands to `{S ∪ N | S ⊆ P}`, using the identity
`∏_{v ∈ P} (1 + x_v) ∏_{v ∈ N} x_v = ∑_{S ⊆ P} ∏_{v ∈ S ∪ N} x_v` over `ZMod 2`. Repeated literals
within `c` collapse automatically, so every monomial has support in `(c.map Prod.fst).toFinset`
and degree at most `c.length`, and there are at most `2 ^ c.length` monomials.

Given a formula `φ : CNF V` with `m = φ.length` clauses and a binary parity-check row
`r : Fin φ.length → Bool`, equation (6.1) of [OpenAI2026ETH] specifies the `𝔽₂` polynomial equation
`P_r(σ) = ∑_{e : r e = true} v_e(σ) = 0`. Retaining the monomials that occur in an odd number of
active clauses (`Cslib.Logic.PL.CNF.parityRowMonomials`) cancels duplicate monomials modulo `2`:
adding rows in the Boolean ring corresponds to taking the symmetric difference of their monomial
sets (`Cslib.Logic.PL.CNF.parityRowMonomials_add`), evaluating the compiled monomial sum agrees
with the parity check `∑ e, r e * φ.violations σ e` (`Cslib.Logic.PL.CNF.sum_parityRowMonomials`),
and when every clause has length at most `k`, each retained monomial has degree at most `k` and
there are at most `weight r * 2 ^ k` monomials (`≤ P * 2 ^ k` for `r = testRow γ` of length `P`).

On a finite variable type `V`, the common zeros of `{φ.parityRowMonomials r | r ∈ rows}` are
therefore the assignments accepted by `PassesTests φ.violations rows`, decomposing as
`numPassing φ.violations rows = φ.modelCountOn Finset.univ + D(rows)` where `D(rows)` counts
accepted nonsatisfying assignments, and equaling `φ.modelCountOn Finset.univ` after the
`3 * Fintype.card V` greedy rounds of `CNF.numPassing_greedy` [OpenAI2026ETH, Lemma 6.2, §6.3].

## Main definitions

* `Cslib.Logic.PL.Clause.falsifyMonomials`: canonical `𝔽₂` multilinear monomial set of `!c.eval`.
* `Cslib.Logic.PL.CNF.parityRowMonomials`: mod-`2` cancelled `𝔽₂` monomial set of a parity row on
  clause violations.

## Main results

* `Cslib.Logic.PL.Clause.sum_falsifyMonomials`: semantic agreement of `Clause.falsifyMonomials`
  with `bitVal (ZMod 2) (!c.eval σ)`.
* `Cslib.Logic.PL.Clause.subset_vars_of_mem_falsifyMonomials`,
  `Cslib.Logic.PL.Clause.card_le_length_of_mem_falsifyMonomials`,
  `Cslib.Logic.PL.Clause.card_falsifyMonomials_le`: support, degree, and `2 ^ c.length` sparsity
  bounds for one clause.
* `Cslib.Logic.PL.CNF.sum_parityRowMonomials`,
  `Cslib.Logic.PL.CNF.sum_parityRowMonomials_eq_zero_iff`: semantic agreement of a compiled parity
  row with `∑ e, r e * φ.violations σ e`.
* `Cslib.Logic.PL.CNF.parityRowMonomials_add`: mod-`2` symmetric-difference cancellation across
  added parity rows.
* `Cslib.Logic.PL.CNF.card_parityRowMonomials_le`,
  `Cslib.Logic.PL.CNF.card_parityRowMonomials_testRow_le`: sparsity bounds `weight r * 2 ^ k` and
  `P * 2 ^ k`.
* `Cslib.Logic.PL.CNF.commonZero_parityRowMonomials_iff_passesTests`,
  `Cslib.Logic.PL.CNF.numPassing_violations_eq_modelCountOn_add`,
  `Cslib.Logic.PL.CNF.card_commonZeros_greedy`,
  `Cslib.Logic.PL.CNF.greedy_system_bounds`: common-zero equivalence, `N(A) = #F + D(A)`
  decomposition, exact `CNF.modelCountOn Finset.univ` recovery after `3 n` greedy rounds, and
  candidate-system size, degree, and sparsity bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6 (eq. 6.1), §6.2
  (Lemma 6.2), and §6.3, pp. 39–40, 42–43
-/

@[expose] public section

namespace Cslib.Logic.PL

open Finset Cslib.BitString

variable {V : Type*}

/-! ### Clause-falsification monomials over `ZMod 2` -/

section Clause

variable [DecidableEq V]

/-- The canonical multilinear `𝔽₂` monomials whose sum evaluates to `!c.eval σ` over `ZMod 2`.
If some variable occurs both positively and negatively in `c`, the clause is tautological and the
set is empty; otherwise it consists of `S ∪ neg` as `S` ranges over subsets of the positive
variables `pos` of `c`, expanding `∏_{v ∈ pos} (1 + x_v) ∏_{v ∈ neg} x_v` modulo `2`. -/
def Clause.falsifyMonomials (c : Clause V) : Finset (Finset V) :=
  let pos := (c.map Prod.fst).toFinset.filter fun v => (v, true) ∈ c
  let neg := (c.map Prod.fst).toFinset.filter fun v => (v, false) ∈ c
  if Disjoint pos neg then
    pos.powerset.image fun S => S ∪ neg
  else
    ∅

/-- The empty clause is always falsified, so its falsification polynomial is the constant `1`
(`{∅}`). -/
@[simp] theorem Clause.falsifyMonomials_nil :
    Clause.falsifyMonomials ([] : Clause V) = {∅} := by
  simp [Clause.falsifyMonomials]

/-- A tautological clause containing both `(v, true)` and `(v, false)` has empty falsification
monomial set. -/
theorem Clause.falsifyMonomials_eq_empty_of_tautology {c : Clause V} {v : V}
    (hpos : (v, true) ∈ c) (hneg : (v, false) ∈ c) :
    c.falsifyMonomials = ∅ := by
  simpa [Clause.falsifyMonomials, not_disjoint_iff] using
    ⟨v, ⟨Or.inr hpos, hpos⟩, ⟨Or.inl hneg, hneg⟩⟩

/-- Every monomial in `c.falsifyMonomials` uses only variables occurring in `c`. -/
theorem Clause.subset_vars_of_mem_falsifyMonomials {c : Clause V} {M : Finset V}
    (hM : M ∈ c.falsifyMonomials) : M ⊆ (c.map Prod.fst).toFinset := by
  simp only [Clause.falsifyMonomials, apply_ite (M ∈ ·), notMem_empty, ite_false_right, mem_image,
    mem_powerset] at hM
  obtain ⟨-, S, hS, rfl⟩ := hM
  exact union_subset (hS.trans (filter_subset _ _)) (filter_subset _ _)

/-- Every monomial in `c.falsifyMonomials` has degree at most the number of distinct variables in
`c`. -/
theorem Clause.card_le_card_vars_of_mem_falsifyMonomials {c : Clause V} {M : Finset V}
    (hM : M ∈ c.falsifyMonomials) : #M ≤ (c.map Prod.fst).toFinset.card :=
  Finset.card_le_card (Clause.subset_vars_of_mem_falsifyMonomials hM)

/-- Every monomial in `c.falsifyMonomials` has degree at most `c.length`. -/
theorem Clause.card_le_length_of_mem_falsifyMonomials {c : Clause V} {M : Finset V}
    (hM : M ∈ c.falsifyMonomials) : #M ≤ c.length :=
  (Clause.card_le_card_vars_of_mem_falsifyMonomials hM).trans
    ((List.toFinset_card_le _).trans_eq (List.length_map _))

/-- A clause on `d` distinct variables expands to at most `2 ^ d` falsification monomials. -/
theorem Clause.card_falsifyMonomials_le_two_pow_card_vars (c : Clause V) :
    #c.falsifyMonomials ≤ 2 ^ (c.map Prod.fst).toFinset.card := by
  dsimp only [Clause.falsifyMonomials]
  split_ifs
  · exact card_image_le.trans <| (card_powerset _).trans_le
      (Nat.pow_le_pow_right two_pos (card_filter_le _ _))
  · simp

/-- A clause `c` expands to at most `2 ^ c.length` falsification monomials. -/
theorem Clause.card_falsifyMonomials_le (c : Clause V) :
    #c.falsifyMonomials ≤ 2 ^ c.length :=
  (Clause.card_falsifyMonomials_le_two_pow_card_vars c).trans <|
    Nat.pow_le_pow_right two_pos ((List.toFinset_card_le _).trans_eq (List.length_map _))

/-- **Clause-falsification polynomial identity over `𝔽₂`** [OpenAI2026ETH, §6]. For every clause
`c` and truth assignment `σ`, the sum over `c.falsifyMonomials` in `ZMod 2` equals the violation
bit `!c.eval σ` read in `ZMod 2`. -/
theorem Clause.sum_falsifyMonomials (c : Clause V) (σ : V → Bool) :
    ∑ M ∈ c.falsifyMonomials, monomial (ZMod 2) M σ = bitVal (ZMod 2) (!c.eval σ) := by
  dsimp only [Clause.falsifyMonomials]
  split_ifs with hdisj
  · rw [sum_image fun S₁ hS₁ S₂ hS₂ h => by
      rw [← union_sdiff_cancel_right (hdisj.mono_left (mem_powerset.1 hS₁)), h,
        union_sdiff_cancel_right (hdisj.mono_left (mem_powerset.1 hS₂))]]
    simp_rw [← monomial_mul, Pi.mul_apply, ← sum_mul, monomial, ← prod_one_add]
    have h1 : ∀ b : Bool, (1 : ZMod 2) + (if b = true then 1 else 0) = if b = false then 1 else 0 :=
      by decide
    simp only [bitVal, h1, prod_boole, ite_zero_mul_ite_zero, one_mul, Bool.not_eq_true']
    refine if_congr ?_ rfl rfl
    simp +contextual [Clause.eval_eq_false_iff, Prod.forall, Bool.forall_bool, forall_and, and_comm]
  · obtain ⟨v, ⟨-, hp⟩, ⟨-, hn⟩⟩ := by simpa only [not_disjoint_iff, mem_filter] using hdisj
    simp [(Clause.eval_eq_true_iff σ c).2
      (match h : σ v with | true => ⟨_, hp, h⟩ | false => ⟨_, hn, h⟩)]

/-- The falsification polynomial of `c` vanishes at `σ` over `ZMod 2` if and only if `σ` satisfies
`c`. -/
theorem Clause.sum_falsifyMonomials_eq_zero_iff (c : Clause V) (σ : V → Bool) :
    ∑ M ∈ c.falsifyMonomials, monomial (ZMod 2) M σ = 0 ↔ c.eval σ = true := by
  rw [Clause.sum_falsifyMonomials]
  cases c.eval σ <;> decide

/-- The falsification polynomial of `c` has multilinear degree at most `c.length` over `ZMod 2`. -/
theorem Clause.sum_falsifyMonomials_mem_lowDegree (c : Clause V) :
    (fun σ => ∑ M ∈ c.falsifyMonomials, monomial (ZMod 2) M σ) ∈
      lowDegree (ZMod 2) V c.length := by
  rw [← Finset.sum_fn]
  exact sum_mem_lowDegree _ fun _ hM =>
    monomial_mem_lowDegree (Clause.card_le_length_of_mem_falsifyMonomials hM)

end Clause

/-! ### Parity-check row compilation and mod-`2` cancellation -/

section ParityRow

variable [DecidableEq V]

/-- The canonical `𝔽₂` monomial set of the linear parity-check equation (6.1) for row
`r : Fin φ.length → Bool` on `φ : CNF V`: a monomial `M` is retained precisely when it belongs to
`(φ.get e).falsifyMonomials` for an odd number of active clauses `e` (`r e = true`), cancelling
duplicate monomials modulo `2`. -/
def CNF.parityRowMonomials (φ : CNF V) (r : Fin φ.length → Bool) : Finset (Finset V) :=
  (({e : Fin φ.length | r e = true} : Finset (Fin φ.length)).biUnion
    fun e => (φ.get e).falsifyMonomials).filter
    fun M => #{e : Fin φ.length | r e = true ∧ M ∈ (φ.get e).falsifyMonomials} % 2 = 1

/-- A monomial belongs to `φ.parityRowMonomials r` if and only if it appears in an odd number of
active clauses `e` with `r e = true`. -/
@[simp] theorem CNF.mem_parityRowMonomials {φ : CNF V} {r : Fin φ.length → Bool} {M : Finset V} :
    M ∈ φ.parityRowMonomials r ↔
      #{e : Fin φ.length | r e = true ∧ M ∈ (φ.get e).falsifyMonomials} % 2 = 1 := by
  simp only [CNF.parityRowMonomials, mem_filter, mem_biUnion, mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hodd
  obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < #{e | r e = true ∧ M ∈ (φ.get e).falsifyMonomials})
  exact ⟨e, (mem_filter.1 he).2⟩

/-- The zero parity row compiles to the empty monomial set. -/
@[simp] theorem CNF.parityRowMonomials_zero (φ : CNF V) :
    φ.parityRowMonomials 0 = ∅ :=
  eq_empty_of_forall_notMem fun _ => by simp [Bool.zero_eq_false]

/-- A unit parity row selecting only clause `e` compiles to `(φ.get e).falsifyMonomials`. -/
theorem CNF.parityRowMonomials_single (φ : CNF V) (e : Fin φ.length) :
    φ.parityRowMonomials (Pi.single e true) = (φ.get e).falsifyMonomials := by
  ext M
  have hs : univ.filter (fun i : Fin φ.length =>
      (Pi.single e true : Fin φ.length → Bool) i = true) = {e} := by
    ext i
    simp [Pi.single_apply, Bool.zero_eq_false]
  rw [CNF.mem_parityRowMonomials, ← filter_filter, hs, filter_singleton]
  split_ifs with hM <;> simpa using hM

/-- **Mod-`2` monomial cancellation across rows.** Adding two parity-check rows in the Boolean ring
takes the symmetric difference of their compiled monomial sets. -/
theorem CNF.parityRowMonomials_add (φ : CNF V) (r₁ r₂ : Fin φ.length → Bool) :
    φ.parityRowMonomials (r₁ + r₂) =
      symmDiff (φ.parityRowMonomials r₁) (φ.parityRowMonomials r₂) := by
  ext M
  simp only [CNF.mem_parityRowMonomials, mem_symmDiff]
  rw [show ({e : Fin φ.length | (r₁ + r₂) e = true ∧ M ∈ (φ.get e).falsifyMonomials} : Finset _) =
      symmDiff ({e | r₁ e = true ∧ M ∈ (φ.get e).falsifyMonomials} : Finset _)
        ({e | r₂ e = true ∧ M ∈ (φ.get e).falsifyMonomials} : Finset _) from Finset.ext fun e => by
      cases h₁ : r₁ e <;> cases h₂ : r₂ e <;> simp [mem_symmDiff, Bool.add_eq_xor, h₁, h₂],
    Finset.symmDiff_def]
  finset_card

/-- Every monomial in `φ.parityRowMonomials r` is supported on the variables of `φ`. -/
theorem CNF.subset_vars_of_mem_parityRowMonomials {φ : CNF V} {r : Fin φ.length → Bool}
    {M : Finset V} (hM : M ∈ φ.parityRowMonomials r) : M ⊆ φ.vars.toFinset := by
  obtain ⟨⟨e, -, hMe⟩, -⟩ := by
    simpa only [CNF.parityRowMonomials, mem_filter, mem_biUnion] using hM
  exact (Clause.subset_vars_of_mem_falsifyMonomials hMe).trans fun v hv => by
    simpa [CNF.mem_vars] using ⟨_, List.get_mem φ e, by simpa using hv⟩

/-- When every clause of `φ` has length at most `k`, every monomial in `φ.parityRowMonomials r` has
degree at most `k`. -/
theorem CNF.card_le_of_mem_parityRowMonomials {φ : CNF V} {k : ℕ}
    (hk : ∀ c ∈ φ, c.length ≤ k) {r : Fin φ.length → Bool} {M : Finset V}
    (hM : M ∈ φ.parityRowMonomials r) : #M ≤ k := by
  obtain ⟨⟨e, -, hMe⟩, -⟩ := by
    simpa only [CNF.parityRowMonomials, mem_filter, mem_biUnion] using hM
  exact (Clause.card_le_length_of_mem_falsifyMonomials hMe).trans (hk _ (List.get_mem φ e))

/-- When every clause of `φ` has length at most `k`, the compiled polynomial of row `r` has
multilinear degree at most `k` over `ZMod 2`. -/
theorem CNF.sum_parityRowMonomials_mem_lowDegree {φ : CNF V} {k : ℕ}
    (hk : ∀ c ∈ φ, c.length ≤ k) (r : Fin φ.length → Bool) :
    (fun σ => ∑ M ∈ φ.parityRowMonomials r, monomial (ZMod 2) M σ) ∈
      lowDegree (ZMod 2) V k := by
  rw [← Finset.sum_fn]
  exact sum_mem_lowDegree _ fun _ hM =>
    monomial_mem_lowDegree (CNF.card_le_of_mem_parityRowMonomials hk hM)

/-- **Sparsity of a compiled parity row** [OpenAI2026ETH, §6.2]. When every clause of `φ` has
length at most `k`, `φ.parityRowMonomials r` contains at most `weight r * 2 ^ k` monomials. -/
theorem CNF.card_parityRowMonomials_le {φ : CNF V} {k : ℕ}
    (hk : ∀ c ∈ φ, c.length ≤ k) (r : Fin φ.length → Bool) :
    #(φ.parityRowMonomials r) ≤ weight r * 2 ^ k :=
  (card_filter_le _ _).trans <| card_biUnion_le_card_mul _ _ _ fun e _ =>
    (Clause.card_falsifyMonomials_le (φ.get e)).trans
      (Nat.pow_le_pow_right two_pos (hk _ (List.get_mem φ e)))

/-- **Sparsity of a compiled test-list row** [OpenAI2026ETH, Lemma 6.2]. For any test list
`γ : Fin P → Fin φ.length × Bool` on a `k`-CNF formula `φ`, `φ.parityRowMonomials (testRow γ)`
contains at most `P * 2 ^ k` monomials. -/
theorem CNF.card_parityRowMonomials_testRow_le {φ : CNF V} {k P : ℕ}
    (hk : ∀ c ∈ φ, c.length ≤ k) (γ : Fin P → Fin φ.length × Bool) :
    #(φ.parityRowMonomials (testRow γ)) ≤ P * 2 ^ k :=
  (CNF.card_parityRowMonomials_le hk (testRow γ)).trans
    (Nat.mul_le_mul_right _ (weight_testRow_le γ))

/-- **Compiled parity-row evaluation identity** [OpenAI2026ETH, eq. (6.1)]. Evaluating the sum of
`φ.parityRowMonomials r` at `σ` over `ZMod 2` equals the parity `∑ e, r e * φ.violations σ e` read
in `ZMod 2`. -/
theorem CNF.sum_parityRowMonomials (φ : CNF V) (r : Fin φ.length → Bool) (σ : V → Bool) :
    ∑ M ∈ φ.parityRowMonomials r, monomial (ZMod 2) M σ =
      bitVal (ZMod 2) (∑ e : Fin φ.length, r e * φ.violations σ e) := by
  conv_lhs => rw [← univ_sum_single r]
  rw [← bitEquiv_symm_apply]
  induction (univ : Finset (Fin φ.length)) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    cases h : r a
    · simpa [sum_insert ha, h, ← Bool.zero_eq_false] using ih
    · rw [sum_insert ha, h, CNF.parityRowMonomials_add, CNF.parityRowMonomials_single,
        sum_insert ha, h, Bool.mul_eq_and, Bool.true_and, map_add, ← ih, bitEquiv_symm_apply,
        CNF.violations, ← Clause.sum_falsifyMonomials, symmDiff_def,
        sum_union disjoint_sdiff_sdiff, ← sdiff_inter_self_left,
        sum_sdiff_eq_sub inter_subset_left, ← sdiff_inter_self_left,
        sum_sdiff_eq_sub inter_subset_left, inter_comm]
      exact (by decide : ∀ x y z : ZMod 2, (x - z) + (y - z) = x + y) _ _ _

/-- **Parity-row zero criterion** [OpenAI2026ETH, eq. (6.1)]. An assignment `σ` is a zero of the
compiled `ZMod 2` polynomial of row `r` if and only if the violation parity
`∑ e, r e * φ.violations σ e` is `false`. -/
theorem CNF.sum_parityRowMonomials_eq_zero_iff (φ : CNF V) (r : Fin φ.length → Bool)
    (σ : V → Bool) :
    ∑ M ∈ φ.parityRowMonomials r, monomial (ZMod 2) M σ = 0 ↔
      (∑ e : Fin φ.length, r e * φ.violations σ e) = false := by
  rw [CNF.sum_parityRowMonomials]
  cases ∑ e : Fin φ.length, r e * φ.violations σ e <;> decide

/-- Dot-product form of `CNF.sum_parityRowMonomials_eq_zero_iff`. -/
theorem CNF.sum_parityRowMonomials_eq_zero_iff_dotProduct (φ : CNF V) (r : Fin φ.length → Bool)
    (σ : V → Bool) :
    ∑ M ∈ φ.parityRowMonomials r, monomial (ZMod 2) M σ = 0 ↔
      r ⬝ᵥ φ.violations σ = false :=
  CNF.sum_parityRowMonomials_eq_zero_iff φ r σ

/-- For a test list `γ`, the compiled `ZMod 2` polynomial of `testRow γ` vanishes at `σ` if and
only if `testParity γ (φ.violations σ) = false`. -/
theorem CNF.sum_parityRowMonomials_testRow_eq_zero_iff {P : ℕ} (φ : CNF V)
    (γ : Fin P → Fin φ.length × Bool) (σ : V → Bool) :
    ∑ M ∈ φ.parityRowMonomials (testRow γ), monomial (ZMod 2) M σ = 0 ↔
      testParity γ (φ.violations σ) = false := by
  rw [CNF.sum_parityRowMonomials_eq_zero_iff_dotProduct, testRow_dotProduct]

/-- **Common-zero characterization.** An assignment `σ` vanishes on every compiled equation in
`rows` if and only if `PassesTests φ.violations rows σ`. -/
theorem CNF.commonZero_parityRowMonomials_iff_passesTests (φ : CNF V)
    (rows : List (Fin φ.length → Bool)) (σ : V → Bool) :
    (∀ r ∈ rows, ∑ M ∈ φ.parityRowMonomials r, monomial (ZMod 2) M σ = 0) ↔
      PassesTests φ.violations rows σ :=
  forall₂_congr fun r _ => CNF.sum_parityRowMonomials_eq_zero_iff_dotProduct φ r σ

/-- Common-zero characterization phrased over the compiled equation list
`rows.map φ.parityRowMonomials`. -/
theorem CNF.commonZero_map_parityRowMonomials_iff_passesTests (φ : CNF V)
    (rows : List (Fin φ.length → Bool)) (σ : V → Bool) :
    (∀ eq ∈ rows.map φ.parityRowMonomials, ∑ M ∈ eq, monomial (ZMod 2) M σ = 0) ↔
      PassesTests φ.violations rows σ :=
  List.forall_mem_map.trans (CNF.commonZero_parityRowMonomials_iff_passesTests φ rows σ)

end ParityRow

/-! ### Common-zero counts and exact bridge to `CNF.modelCountOn` -/

section ModelCountBridge

variable [Fintype V] [DecidableEq V]

/-- On a finite variable type `V`, `φ.modelCountOn Finset.univ` counts all satisfying assignments
`σ : V → Bool`. -/
@[simp] theorem CNF.modelCountOn_univ (φ : CNF V) :
    φ.modelCountOn Finset.univ = #{σ : V → Bool | φ.eval σ = true} :=
  Finset.card_nbij' (fun σ v => σ ⟨v, mem_univ v⟩) (fun τ v => τ v.val)
    (fun _ h => by simpa [dite_true] using h) (fun _ h => by simpa [dite_true] using h)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The number of common zeros of `{φ.parityRowMonomials r | r ∈ rows}` on `V → Bool` equals
`numPassing φ.violations rows`. -/
theorem CNF.card_commonZeros_parityRowMonomials (φ : CNF V)
    (rows : List (Fin φ.length → Bool)) :
    #{σ : V → Bool |
        ∀ r ∈ rows, ∑ M ∈ φ.parityRowMonomials r, monomial (ZMod 2) M σ = 0} =
      numPassing φ.violations rows := by
  simp only [numPassing, CNF.commonZero_parityRowMonomials_iff_passesTests]

/-- **`N(A) = #F + D(A)` decomposition** [OpenAI2026ETH, §6, p. 40]. The number of assignments
passing `rows` equals `φ.modelCountOn Finset.univ` plus the number of nonsatisfying assignments
still accepted by `rows`. -/
theorem CNF.numPassing_violations_eq_modelCountOn_add (φ : CNF V)
    (rows : List (Fin φ.length → Bool)) :
    numPassing φ.violations rows =
      φ.modelCountOn Finset.univ +
        #{σ : V → Bool | φ.eval σ = false ∧ PassesTests φ.violations rows σ} := by
  rw [numPassing_eq, CNF.modelCountOn_univ]
  simp only [ne_eq, CNF.violations_eq_zero_iff, Bool.not_eq_true, and_comm]

/-- **`N(P_A) = #F + D(A)` for compiled `𝔽₂` equations** [OpenAI2026ETH, §6, p. 40]. -/
theorem CNF.card_commonZeros_eq_modelCountOn_add (φ : CNF V)
    (rows : List (Fin φ.length → Bool)) :
    #{σ : V → Bool |
        ∀ r ∈ rows, ∑ M ∈ φ.parityRowMonomials r, monomial (ZMod 2) M σ = 0} =
      φ.modelCountOn Finset.univ +
        #{σ : V → Bool | φ.eval σ = false ∧ PassesTests φ.violations rows σ} := by
  rw [CNF.card_commonZeros_parityRowMonomials, CNF.numPassing_violations_eq_modelCountOn_add]

/-- **Exact common-zero count after `3 n` greedy parity-test rounds**
[OpenAI2026ETH, Lemma 6.2 & §6.3]. Under the hypotheses of `CNF.numPassing_greedy`, the common
zeros of the compiled `𝔽₂` polynomial system `A (3 * Fintype.card V)` number exactly
`φ.modelCountOn Finset.univ` (`#F`). -/
theorem CNF.card_commonZeros_greedy (φ : CNF V) {P : ℕ}
    (hn : 1 ≤ Fintype.card V) (hP : 1 ≤ P) (A : ℕ → List (Fin φ.length → Bool))
    (hinit : ∀ σ, PassesTests φ.violations (A 0) σ → φ.eval σ = false →
      φ.length ≤ P * weight (φ.violations σ))
    (γ : ℕ → Fin P → Fin φ.length × Bool) (hA : ∀ i, A (i + 1) = A i ++ [testRow (γ i)])
    (hγ : ∀ i (γ' : Fin P → Fin φ.length × Bool),
      numPassing φ.violations (A i ++ [testRow (γ i)]) ≤
        numPassing φ.violations (A i ++ [testRow γ'])) :
    #{σ : V → Bool |
        ∀ r ∈ A (3 * Fintype.card V),
          ∑ M ∈ φ.parityRowMonomials r, monomial (ZMod 2) M σ = 0} =
      φ.modelCountOn Finset.univ := by
  rw [CNF.card_commonZeros_parityRowMonomials,
    CNF.numPassing_greedy φ hn hP A hinit γ hA hγ, CNF.modelCountOn_univ]

/-- **Quantitative bounds on compiled greedy systems** [OpenAI2026ETH, Lemma 6.2, p. 42]. If every
clause of `φ` has length at most `k`, the initial matrix `A 0` has at most `3 n` rows each of
weight at most `D₀`, and each round appends `testRow (γ i)` of list length `P`, then at any stage
`i ≤ 3 n` the compiled system `(A i).map φ.parityRowMonomials` has at most `6 n` equations, each
of degree at most `k`, supported on `φ.vars.toFinset`, and containing at most
`max D₀ P * 2 ^ k` monomials. -/
theorem CNF.greedy_system_bounds (φ : CNF V) {k D₀ P : ℕ}
    (hk : ∀ c ∈ φ, c.length ≤ k) (A : ℕ → List (Fin φ.length → Bool))
    (hA₀_len : (A 0).length ≤ 3 * Fintype.card V)
    (hA₀_wt : ∀ r ∈ A 0, weight r ≤ D₀)
    (γ : ℕ → Fin P → Fin φ.length × Bool)
    (hA : ∀ i, A (i + 1) = A i ++ [testRow (γ i)]) {i : ℕ}
    (hi : i ≤ 3 * Fintype.card V) :
    ((A i).map φ.parityRowMonomials).length ≤ 6 * Fintype.card V ∧
      ∀ eq ∈ (A i).map φ.parityRowMonomials,
        (∀ M ∈ eq, M ⊆ φ.vars.toFinset ∧ #M ≤ k) ∧ #eq ≤ max D₀ P * 2 ^ k := by
  have hstep : ∀ j, (A j).length ≤ 3 * Fintype.card V + j ∧ ∀ r ∈ A j, weight r ≤ max D₀ P :=
    Nat.rec ⟨by omega, fun r hr => (hA₀_wt r hr).trans (le_max_left _ _)⟩ fun j ih => by
      simp only [hA, List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      exact ⟨by omega, fun r hr => hr.elim (ih.2 r)
        fun h => h ▸ (weight_testRow_le (γ j)).trans (le_max_right _ _)⟩
  exact ⟨((List.length_map _).trans_le (hstep i).1).trans (by omega),
    List.forall_mem_map.2 fun r hr =>
    ⟨fun _ hM => ⟨CNF.subset_vars_of_mem_parityRowMonomials hM,
      CNF.card_le_of_mem_parityRowMonomials hk hM⟩,
      (CNF.card_parityRowMonomials_le hk r).trans (Nat.mul_le_mul_right _ ((hstep i).2 r hr))⟩⟩

end ModelCountBridge

end Cslib.Logic.PL
