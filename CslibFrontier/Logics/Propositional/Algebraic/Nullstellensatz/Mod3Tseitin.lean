/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.ModQIncidence
public import CslibFrontier.Logics.Propositional.CNF.Parity
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Logics.Propositional.Algebraic.CNF.Parity
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Tseitin
import CslibFrontier.Tactic.TotalDegree

/-!
# `Mod₃`-Tseitin formulas and all-field hard constant-width CNFs for Nullstellensatz

For any finite multigraph `ends : E → Sym2 V` and vertex charge `χ : V → ZMod 3`, the 2-bit
**`Mod₃`-Tseitin formula** (`Cslib.Logic.PL.CNF.mod3TseitinFormula`) introduces two Boolean
variables `(e, 0), (e, 1)` per edge encoding `0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (0, 1)`, excludes
`(1, 1)` via 2-clauses, and at each vertex `v` excludes every assignment to the non-loop incident
edges whose oriented `ZMod 3` sum differs from `χ v`.

Over any field `K` with `(3 : K) ≠ 0` (in particular fixed `𝔽₂ = ZMod 2`), embedding `K` into a
field `L` with a root `ω` of `X² + X + 1 = 0` and mapping `MvPolynomial (E × Fin 2) L` into the
group algebra `AddMonoidAlgebra L (E → ZMod 3)` (`z_e³ = 1`) proves the exact-cut static
Nullstellensatz degree lower bound `Multigraph.minBalancedCut ends ≤ d`
(`Cslib.Logic.PL.Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree`). This formalizes
the static Nullstellensatz lower bound for `Mod₃`-Tseitin (whereas
[BussGrigorievImpagliazzoPitassi2001] proves dynamic Polynomial Calculus for mod-`p` Tseitin and
[Grigoriev1998] proves mod-2 Nullstellensatz; no characteristic-3 upper bound is formalized here).

Combining `CNF.tseitinFormula` (`char K ≠ 2`) and `CNF.mod3TseitinFormula` (`char K ≠ 3`) on the
same `120`-regular expander from `Cslib.Multigraph.exists_expander` via a single selector bit yields
a **field-independent linear-size constant-width CNF family** (width `≤ 241`, pairwise distinct
variables per clause) whose Nullstellensatz refutation degree is `Ω(m)` simultaneously over
**every** field `K : Type u` (`Cslib.Logic.PL.CNF.exists_forall_univ_ns_refutableInDegree_le`).

## Main definitions

* `Cslib.Logic.PL.CNF.mod3TseitinFormula`: 2-bit `Mod₃`-Tseitin CNF on a finite multigraph.

## Main results

* `Cslib.Logic.PL.CNF.mem_mod3TseitinFormula`,
  `Cslib.Logic.PL.CNF.eval_mod3TseitinFormula_eq_true_iff`: exact clause membership and Boolean
  evaluation semantics for `CNF.mod3TseitinFormula`.
* `Cslib.Logic.PL.CNF.not_satisfiable_mod3TseitinFormula`: unsatisfiability when `∑ v, χ v ≠ 0`.
* `Cslib.Logic.PL.CNF.length_le_of_mem_mod3TseitinFormula`,
  `Cslib.Logic.PL.CNF.nodup_vars_of_mem_mod3TseitinFormula`,
  `Cslib.Logic.PL.CNF.length_mod3TseitinFormula_le`: width, variable-`Nodup`, and clause-count
  bounds.
* `Cslib.Logic.PL.Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree`: over every field
  `K` with `(3 : K) ≠ 0` (including `ZMod 2`), on a connected multigraph with `|V| ≥ 2`, every
  Nullstellensatz refutation of `mod3TseitinFormula ends χ` with Boolean axioms has degree at least
  `Multigraph.minBalancedCut ends`.
* `Cslib.Logic.PL.CNF.exists_forall_univ_ns_refutableInDegree_le`: for every `n ≥ 2`, an
  unsatisfiable CNF `φ : CNF (Fin m)` (`n ≤ m ≤ 360 * n + 1`) with `O(m)` clauses of width at most
  `241` and pairwise distinct variables per clause requiring Nullstellensatz degree `Ω(m)`
  simultaneously over every field `K : Type u`.

## References

* [S. Buss, D. Grigoriev, R. Impagliazzo, T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*][BussGrigorievImpagliazzoPitassi2001]
* [D. Grigoriev, *Tseitin's tautologies and lower bounds for Nullstellensatz
  proofs*][Grigoriev1998]
-/

public section

namespace Cslib.Logic.PL

open Finset MvPolynomial Cslib.BitString Cslib.Logic.PL.Algebraic
open scoped Polynomial

/-! ### 1. Multigraph orientation and 2-bit `Mod₃`-Tseitin CNF -/

section Orientation

variable {V E : Type*}

private noncomputable def coboundary [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (u : V → ZMod 3) (e : E) : ZMod 3 :=
  ∑ v : V, modQIncSign 3 ends v e * u v

private theorem coboundary_apply [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (u : V → ZMod 3) (e : E) :
    coboundary ends u e =
      if (ends e).IsDiag then 0
      else u (modQEndpointPair ends e).1 - u (modQEndpointPair ends e).2 :=
  sum_modQIncSign_mul 3 ends u e

private theorem coboundary_zero [Fintype V] [DecidableEq V] (ends : E → Sym2 V) :
    coboundary ends 0 = 0 := by
  funext e
  simp only [coboundary, Pi.zero_apply, mul_zero, sum_const_zero]

private theorem coboundary_add [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (u₁ u₂ : V → ZMod 3) :
    coboundary ends (u₁ + u₂) = coboundary ends u₁ + coboundary ends u₂ := by
  funext e
  simp only [coboundary, Pi.add_apply, mul_add, sum_add_distrib]

private theorem coboundary_single [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (v : V) (c : ZMod 3) :
    coboundary ends (Pi.single v c) = fun e => modQIncSign 3 ends v e * c := by
  funext e
  simp [coboundary, Pi.single_apply]

private theorem edgeCut_supp_subset_supp_coboundary [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (u : V → ZMod 3) :
    Multigraph.edgeCut ends (univ.filter fun v => u v ≠ 0) ⊆
      univ.filter fun e => coboundary ends u e ≠ 0 := by
  intro e he
  have hs := modQEndpointPair_spec ends e
  rw [Multigraph.mem_edgeCut_of_ends_eq hs] at he
  simp only [mem_filter, mem_univ, true_and, coboundary_apply] at he ⊢
  have hne : u (modQEndpointPair ends e).1 ≠ u (modQEndpointPair ends e).2 := fun heq =>
    not_iff_self (heq ▸ he).symm
  have hnd : ¬(ends e).IsDiag := by
    rw [hs, Sym2.mk_isDiag_iff]
    exact fun h => hne (congrArg u h)
  rw [ite_eq_right hnd]
  exact sub_ne_zero.2 hne

private theorem eq_of_coboundary_eq_of_small [Fintype V] [DecidableEq V] [Finite E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    {u₁ u₂ : V → ZMod 3} (hcob : coboundary ends u₁ = coboundary ends u₂)
    (h₁ : 3 * #(univ.filter fun v => u₁ v ≠ 0) < Fintype.card V)
    (h₂ : 3 * #(univ.filter fun v => u₂ v ≠ 0) < Fintype.card V) : u₁ = u₂ := by
  let _ := Fintype.ofFinite E
  let w : V → ZMod 3 := u₁ - u₂
  have hcw (e : E) : coboundary ends w e = 0 := by
    have hce := congrFun hcob e
    simp only [coboundary_apply, w, Pi.sub_apply] at hce ⊢
    split_ifs at hce ⊢ <;> grind
  have hcut : Multigraph.edgeCut ends (univ.filter fun v => w v ≠ 0) = ∅ :=
    Finset.subset_empty.1 ((edgeCut_supp_subset_supp_coboundary ends w).trans (by simp [hcw]))
  have hS_sub : (univ.filter fun v => w v ≠ 0) ⊆
      (univ.filter fun v => u₁ v ≠ 0) ∪ (univ.filter fun v => u₂ v ≠ 0) := fun v hv => by
    simp only [mem_filter, mem_univ, true_and, mem_union, w, Pi.sub_apply] at hv ⊢
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hv (by rw [h.1, h.2, sub_zero])
  have hS_lt : #(univ.filter fun v => w v ≠ 0) < Fintype.card V :=
    (card_le_card hS_sub).trans_lt ((card_union_le _ _).trans_lt (by omega))
  rcases Multigraph.eq_empty_or_eq_univ_of_edgeCut_eq_empty hG hcut with hemp | huniv
  · funext v
    exact sub_eq_zero.1 (by_contra fun hv => notMem_empty v (hemp ▸ mem_filter.2 ⟨mem_univ v, hv⟩))
  · exact absurd (huniv ▸ hS_lt) (by simp)

end Orientation

section Mod3Encoding

private def mod3Bit0 (t : ZMod 3) : Bool := decide (t = 1)
private def mod3Bit1 (t : ZMod 3) : Bool := decide (t = 2)
private def decodeMod3 (b0 b1 : Bool) : ZMod 3 :=
  if b0 then 1 else if b1 then 2 else 0

private theorem mod3Bits_decode {b0 b1 : Bool} (h : ¬(b0 = true ∧ b1 = true)) :
    mod3Bit0 (decodeMod3 b0 b1) = b0 ∧ mod3Bit1 (decodeMod3 b0 b1) = b1 := by
  cases b0 <;> cases b1 <;> first | decide | exact absurd ⟨rfl, rfl⟩ h

private def mod3Assign {E : Type*} (b : E → ZMod 3) (p : E × Fin 2) : Bool :=
  if p.2 = 0 then mod3Bit0 (b p.1) else mod3Bit1 (b p.1)

private noncomputable def edgeExclClause {E : Type*} [DecidableEq E] (e : E) : Clause (E × Fin 2) :=
  Clause.exclude ({(e, 0), (e, 1)} : Finset (E × Fin 2)) (fun _ => true)

/-- The **2-bit `Mod₃`-Tseitin CNF** of a finite multigraph `ends : E → Sym2 V` with vertex
charges `χ : V → ZMod 3`: two Boolean variables `(e, 0), (e, 1)` per edge with exclusivity
2-clauses forbidding `(1, 1)`, and at each vertex `v` an exclusion clause for every `ZMod 3`
assignment to `Multigraph.incidence ends v` whose oriented sum differs from `χ v`. -/
@[expose] noncomputable def CNF.mod3TseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (ends : E → Sym2 V) (χ : V → ZMod 3) : CNF (E × Fin 2) :=
  ((univ : Finset E).toList.map fun e =>
    Clause.exclude ({(e, 0), (e, 1)} : Finset (E × Fin 2)) (fun _ => true)) ++
  ((univ : Finset V).toList.flatMap fun v =>
    let inc := Multigraph.incidence ends v
    let bad : Finset (inc → ZMod 3) :=
      univ.filter fun b => ∑ e : inc, modQIncSign 3 ends v e.val * b e ≠ χ v
    bad.toList.map fun b =>
      Clause.exclude (inc ×ˢ (univ : Finset (Fin 2))) fun p =>
        if p.2 = 0 then decide ((if h : p.1 ∈ inc then b ⟨p.1, h⟩ else 0) = 1)
        else decide ((if h : p.1 ∈ inc then b ⟨p.1, h⟩ else 0) = 2))

/-- A clause belongs to `CNF.mod3TseitinFormula ends χ` iff it is either the exclusivity 2-clause
forbidding `(true, true)` on some edge `e` or an exclusion clause at some vertex `v` for a `ZMod 3`
assignment to `Multigraph.incidence ends v` whose oriented sum differs from `χ v`. -/
theorem CNF.mem_mod3TseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → ZMod 3}
    {cl : Clause (E × Fin 2)} :
    cl ∈ CNF.mod3TseitinFormula ends χ ↔
      (∃ e : E, cl = Clause.exclude ({(e, 0), (e, 1)} : Finset (E × Fin 2)) (fun _ => true)) ∨
      ∃ (v : V) (b : Multigraph.incidence ends v → ZMod 3),
        ∑ e : Multigraph.incidence ends v, modQIncSign 3 ends v e.val * b e ≠ χ v ∧
        cl = Clause.exclude (Multigraph.incidence ends v ×ˢ (univ : Finset (Fin 2))) fun p =>
          if p.2 = 0 then
            decide ((if h : p.1 ∈ Multigraph.incidence ends v then b ⟨p.1, h⟩ else 0) = 1)
          else
            decide ((if h : p.1 ∈ Multigraph.incidence ends v then b ⟨p.1, h⟩ else 0) = 2) := by
  simp only [CNF.mod3TseitinFormula, List.mem_append, List.mem_map, List.mem_flatMap,
    mem_toList, mem_univ, true_and, mem_filter, eq_comm]

private theorem nodup_vars_exclude {ι : Type*} (B : Finset ι) (y : ι → Bool) :
    ((Clause.exclude B y).map Prod.fst).Nodup := by
  rw [Clause.exclude, List.map_map]
  simpa [Function.comp_def] using B.nodup_toList

/-- Every clause of `CNF.mod3TseitinFormula ends χ` has pairwise distinct variables. -/
theorem CNF.nodup_vars_of_mem_mod3TseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → ZMod 3}
    {cl : Clause (E × Fin 2)} (hcl : cl ∈ CNF.mod3TseitinFormula ends χ) :
    (cl.map Prod.fst).Nodup := by
  rcases CNF.mem_mod3TseitinFormula.1 hcl with ⟨e, rfl⟩ | ⟨v, b, -, rfl⟩ <;>
    exact nodup_vars_exclude _ _

private theorem edgePair_ne {E : Type*} (e : E) : ((e, 0) : E × Fin 2) ≠ (e, 1) :=
  fun h => absurd (congrArg Prod.snd h) (by simp)

/-- If every vertex has at most `k` non-loop incident edges (`k ≥ 1`), every clause of
`CNF.mod3TseitinFormula ends χ` has length at most `2 * k`. -/
theorem CNF.length_le_of_mem_mod3TseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → ZMod 3} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k)
    {cl : Clause (E × Fin 2)} (hcl : cl ∈ CNF.mod3TseitinFormula ends χ) :
    cl.length ≤ 2 * k := by
  rcases CNF.mem_mod3TseitinFormula.1 hcl with ⟨e, rfl⟩ | ⟨v, b, -, rfl⟩
  · rw [Clause.length_exclude, card_pair (edgePair_ne e)]
    omega
  · rw [Clause.length_exclude, card_product, card_univ, Fintype.card_fin]
    have := hk v
    omega

/-- Clause-count bound for `CNF.mod3TseitinFormula ends χ`. -/
theorem CNF.length_mod3TseitinFormula_le {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → ZMod 3} {k : ℕ}
    (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k) :
    (CNF.mod3TseitinFormula ends χ).length ≤ Fintype.card E + Fintype.card V * 3 ^ k := by
  rw [CNF.mod3TseitinFormula, List.length_append, List.length_map, length_toList, card_univ]
  refine Nat.add_le_add_left ?_ _
  rw [List.length_flatMap, ← card_univ, ← length_toList]
  refine List.sum_map_le_length_mul fun v _ => ?_
  dsimp only
  rw [List.length_map, length_toList]
  calc
    #(univ.filter fun b : Multigraph.incidence ends v → ZMod 3 =>
        ∑ e : Multigraph.incidence ends v, modQIncSign 3 ends v e.val * b e ≠ χ v)
        ≤ Fintype.card (Multigraph.incidence ends v → ZMod 3) := card_le_univ _
    _ = 3 ^ #(Multigraph.incidence ends v) := by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (hk v)

/-- **Local falsified-clause extraction for `CNF.mod3TseitinFormula`**: if vertex `v`'s oriented
`ZMod 3` sum under the 2-bit edge decoding differs from `χ v`, then `CNF.mod3TseitinFormula ends χ`
contains a clause supported solely on edges incident to `v` that is falsified by `σ`. -/
theorem CNF.exists_local_falsified_clause_mod3TseitinFormula
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} {χ : V → ZMod 3} (σ : E × Fin 2 → Bool) (v : V)
    (hne : ∑ e ∈ Multigraph.incidence ends v,
      modQIncSign 3 ends v e *
        (if σ (e, 0) then (1 : ZMod 3) else if σ (e, 1) then 2 else 0) ≠ χ v) :
    ∃ c ∈ CNF.mod3TseitinFormula ends χ,
      (∀ e j pol, ((e, j), pol) ∈ c → e ∈ Multigraph.incidence ends v) ∧ c.eval σ = false := by
  classical
  by_cases hbad : ∃ e ∈ Multigraph.incidence ends v, σ (e, 0) = true ∧ σ (e, 1) = true
  · obtain ⟨e, he, h0, h1⟩ := hbad
    refine ⟨edgeExclClause e, CNF.mem_mod3TseitinFormula.2 (Or.inl ⟨e, rfl⟩), ?_, ?_⟩
    · intro e' j pol hl
      simp only [edgeExclClause, Clause.exclude, List.mem_map, mem_toList, mem_insert,
        mem_singleton, Prod.mk.injEq] at hl
      rcases hl with ⟨_, rfl | rfl, ⟨rfl, _⟩, _⟩ <;> exact he
    · rw [Bool.eq_false_iff, ne_eq, edgeExclClause, Clause.eval_exclude_eq_true_iff]
      rintro ⟨p, hp, hneq⟩
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hneq h0
      · exact hneq h1
  · push Not at hbad
    let b : Multigraph.incidence ends v → ZMod 3 :=
      fun e => decodeMod3 (σ (e.val, 0)) (σ (e.val, 1))
    have hsum_ne : ∑ e : Multigraph.incidence ends v, modQIncSign 3 ends v e.val * b e ≠ χ v := by
      rwa [Finset.sum_coe_sort (Multigraph.incidence ends v) (fun e =>
        modQIncSign 3 ends v e * decodeMod3 (σ (e, 0)) (σ (e, 1)))]
    let c := Clause.exclude (Multigraph.incidence ends v ×ˢ (univ : Finset (Fin 2)))
      (mod3Assign fun e => if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
    refine ⟨c, CNF.mem_mod3TseitinFormula.2 (Or.inr ⟨v, b, hsum_ne, rfl⟩), ?_, ?_⟩
    · intro e' j pol hl
      simp only [c, Clause.exclude, List.mem_map, mem_toList, mem_product, Prod.mk.injEq] at hl
      obtain ⟨_, ⟨h1, _⟩, ⟨rfl, _⟩, _⟩ := hl
      exact h1
    · rw [Bool.eq_false_iff, ne_eq]
      dsimp only [c]
      rw [Clause.eval_exclude_eq_true_iff]
      rintro ⟨⟨e, j⟩, hp, hneq⟩
      have he := (mem_product.mp hp).1
      have hbits := mod3Bits_decode fun ⟨h0, h1⟩ => absurd h1 (hbad e he h0)
      fin_cases j <;> simp [mod3Assign, he, b, hbits.1, hbits.2] at hneq

/-- An assignment satisfies `CNF.mod3TseitinFormula ends χ` if and only if no edge is assigned
`(true, true)` and at every vertex `v` the oriented `ZMod 3` sum of the decoded incident edges
equals `χ v`. -/
theorem CNF.eval_mod3TseitinFormula_eq_true_iff
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} {χ : V → ZMod 3} (σ : E × Fin 2 → Bool) :
    (CNF.mod3TseitinFormula ends χ).eval σ = true ↔
      (∀ e : E, ¬(σ (e, 0) = true ∧ σ (e, 1) = true)) ∧
      ∀ v : V, ∑ e ∈ Multigraph.incidence ends v,
        modQIncSign 3 ends v e *
          (if σ (e, 0) then (1 : ZMod 3) else if σ (e, 1) then 2 else 0) = χ v := by
  rw [CNF.eval_eq_true_iff]
  refine ⟨fun hσ => ⟨fun e ⟨h0, h1⟩ => ?_, fun v => by_contra fun hne => ?_⟩,
    fun ⟨hexcl, hv⟩ cl hcl => ?_⟩
  · obtain ⟨p, hp, hneq⟩ := (Clause.eval_exclude_eq_true_iff _ _ σ).1
      (hσ _ (CNF.mem_mod3TseitinFormula.2 (Or.inl ⟨e, rfl⟩)))
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hneq h0
    · exact hneq h1
  · obtain ⟨c, hc, -, hfalse⟩ := CNF.exists_local_falsified_clause_mod3TseitinFormula σ v hne
    exact absurd (hσ c hc) (by rw [hfalse]; decide)
  · rcases CNF.mem_mod3TseitinFormula.1 hcl with ⟨e, rfl⟩ | ⟨v, b, hne, rfl⟩
    · rw [Clause.eval_exclude_eq_true_iff]
      by_cases h0 : σ (e, 0) = true
      · exact ⟨(e, 1), by simp, fun h1 => hexcl e ⟨h0, h1⟩⟩
      · exact ⟨(e, 0), by simp, h0⟩
    · rw [Clause.eval_exclude_eq_true_iff]
      by_contra! hall
      have hdec : ∀ t : ZMod 3,
          (if decide (t = 1) then (1 : ZMod 3) else if decide (t = 2) then 2 else 0) = t := by
        decide
      have hbeq (e : Multigraph.incidence ends v) :
          (if σ (e.val, 0) then (1 : ZMod 3) else if σ (e.val, 1) then 2 else 0) = b e := by
        have h0 := hall (e.val, 0) (mem_product.2 ⟨e.property, mem_univ _⟩)
        have h1 := hall (e.val, 1) (mem_product.2 ⟨e.property, mem_univ _⟩)
        simp only [e.property, ↓reduceDIte, ↓reduceIte, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one] at h0 h1
        rw [h0, h1, hdec]
      refine hne ?_
      rw [← hv v, ← Finset.sum_coe_sort (Multigraph.incidence ends v)]
      exact sum_congr rfl fun e _ => by rw [hbeq e]

/-- **`Mod₃`-Tseitin formulas with nonzero total charge are unsatisfiable.** -/
theorem CNF.not_satisfiable_mod3TseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → ZMod 3}
    (hχ : ∑ v : V, χ v ≠ 0) : ¬ (CNF.mod3TseitinFormula ends χ).Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hv_eq := ((CNF.eval_mod3TseitinFormula_eq_true_iff σ).1 hσ).2
  let val : E → ZMod 3 := fun e => if σ (e, 0) then (1 : ZMod 3) else if σ (e, 1) then 2 else 0
  refine hχ ?_
  calc
    ∑ v : V, χ v = ∑ v : V, ∑ e ∈ Multigraph.incidence ends v, modQIncSign 3 ends v e * val e :=
      sum_congr rfl fun v _ => (hv_eq v).symm
    _ = ∑ v : V, ∑ e : E, modQIncSign 3 ends v e * val e :=
      sum_congr rfl fun v _ => sum_subset (subset_univ _) fun e _ he => by
        rw [not_ne_iff.1 fun hne => he ((modQIncSign_ne_zero_iff (by omega) ends v e).1 hne),
          zero_mul]
    _ = ∑ e : E, (∑ v : V, modQIncSign 3 ends v e) * val e := by
      rw [sum_comm]
      exact sum_congr rfl fun e _ => (sum_mul univ _ _).symm
    _ = 0 := sum_eq_zero fun e _ => by rw [sum_modQIncSign_eq_zero 3 ends e, zero_mul]

end Mod3Encoding

/-! ### 2. Field extension with a primitive cube root of unity -/

section CubeRoot

universe u

private theorem exists_cubeRoot_extension (K : Type u) [Field K] (h3 : (3 : K) ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : K →+* L) (ω : L),
      ω ^ 2 + ω + 1 = 0 ∧ (3 : L) ≠ 0 := by
  let q : K[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hq_deg : q.natDegree = 2 := by
    rw [show q = Polynomial.X ^ 2 + (Polynomial.X + 1) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt
        ((Polynomial.natDegree_add_le _ _).trans_lt (by simp)), Polynomial.natDegree_X_pow]
  obtain ⟨p, hp, r, hr⟩ := WfDvdMonoid.exists_irreducible_factor (a := q)
    (fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega)
    (fun h => by simp [h] at hq_deg)
  have : Fact (Irreducible p) := ⟨hp⟩
  refine ⟨AdjoinRoot p, inferInstance, AdjoinRoot.of p, AdjoinRoot.root p, ?_,
    fun h3L => h3 ((AdjoinRoot.of p).injective (by simpa only [map_ofNat, map_zero] using h3L))⟩
  have h0 := congrArg (Polynomial.eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p)) hr
  rw [Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul] at h0
  simpa [q] using h0

private theorem cubeRoot_pow_three {L : Type*} [CommRing L] {ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

private theorem inv_sub_zPow {L : Type*} [CommRing L] {inv3 ω : L}
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : 3 * inv3 = 1) {a b : ZMod 3} (hab : a ≠ b) :
    (inv3 * (zPow ω (-a) - zPow ω (-b))) * (zPow ω a - zPow ω b) = 1 := by
  have hmul (x y : ZMod 3) : zPow ω x * zPow ω y = zPow ω (x + y) :=
    (zPow_add (by omega) (cubeRoot_pow_three hω) x y).symm
  have hsum : zPow ω (a - b) + zPow ω (-(a - b)) = -1 := by
    have hd : a - b ≠ 0 := sub_ne_zero.2 hab
    generalize a - b = d at hd ⊢
    fin_cases d
    · exact absurd rfl hd
    · change ω ^ 1 + ω ^ 2 = -1
      linear_combination hω
    · change ω ^ 2 + ω ^ 1 = -1
      linear_combination hω
  have h3eq : (zPow ω (-a) - zPow ω (-b)) * (zPow ω a - zPow ω b) = 3 := by
    rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul, neg_add_cancel, neg_add_cancel,
      zPow_zero, show -a + b = -(a - b) by ring, show -b + a = a - b by ring]
    linear_combination -hsum
  rw [mul_assoc, h3eq, mul_comm, h3]

end CubeRoot

/-! ### 3. Group-algebra Nullstellensatz degree lower bound (`char K ≠ 3`) -/

section DegreeLowerBound

universe u

variable {V E L : Type*} [CommRing L]

private noncomputable def zVar {L : Type*} [CommSemiring L] [DecidableEq E] (e : E) :
    AddMonoidAlgebra L (E → ZMod 3) :=
  AddMonoidAlgebra.single (Pi.single e (1 : ZMod 3)) (1 : L)

private theorem zVar_pow {L : Type*} [CommSemiring L] [DecidableEq E] (e : E) (n : ℕ) :
    (zVar (L := L) e) ^ n = AddMonoidAlgebra.single (Pi.single e (n : ZMod 3)) 1 := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, ih, zVar, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add,
      Nat.cast_succ]

private theorem zVar_pow_three {L : Type*} [CommSemiring L] [DecidableEq E] (e : E) :
    (zVar (L := L) e) ^ 3 = 1 := by
  rw [zVar_pow]
  have h : ((3 : ℕ) : ZMod 3) = 0 := rfl
  rw [h, Pi.single_zero, AddMonoidAlgebra.one_def]

private noncomputable def imgBit0 [DecidableEq E] (inv3 ω : L) (e : E) :
    AddMonoidAlgebra L (E → ZMod 3) :=
  inv3 • (1 + ω ^ 2 • zVar e + ω • zVar e ^ 2)

private noncomputable def imgBit1 [DecidableEq E] (inv3 ω : L) (e : E) :
    AddMonoidAlgebra L (E → ZMod 3) :=
  inv3 • (1 + ω • zVar e + ω ^ 2 • zVar e ^ 2)

private noncomputable def mod3AlgHom [DecidableEq E] (inv3 ω : L) :
    MvPolynomial (E × Fin 2) L →ₐ[L] AddMonoidAlgebra L (E → ZMod 3) :=
  MvPolynomial.aeval fun p => if p.2 = 0 then imgBit0 inv3 ω p.1 else imgBit1 inv3 ω p.1

private theorem imgBit_rels [DecidableEq E] {inv3 ω : L}
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : 3 * inv3 = 1) (e : E) :
    imgBit0 inv3 ω e ^ 2 - imgBit0 inv3 ω e = 0 ∧
    imgBit1 inv3 ω e ^ 2 - imgBit1 inv3 ω e = 0 ∧
    imgBit0 inv3 ω e * imgBit1 inv3 ω e = 0 ∧
    zVar e * imgBit0 inv3 ω e = ω • imgBit0 inv3 ω e ∧
    zVar e * imgBit1 inv3 ω e = ω ^ 2 • imgBit1 inv3 ω e ∧
    zVar e * ((1 - imgBit0 inv3 ω e) * (1 - imgBit1 inv3 ω e)) =
      (1 - imgBit0 inv3 ω e) * (1 - imgBit1 inv3 ω e) := by
  set a : AddMonoidAlgebra L (E → ZMod 3) := algebraMap L _ inv3
  set w : AddMonoidAlgebra L (E → ZMod 3) := algebraMap L _ ω
  set z : AddMonoidAlgebra L (E → ZMod 3) := zVar e
  have hw : w ^ 2 + w + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using
      congrArg (algebraMap L (AddMonoidAlgebra L (E → ZMod 3))) hω
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have ha : 3 * a = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap L (AddMonoidAlgebra L (E → ZMod 3))) h3
  have hz : z ^ 3 = 1 := zVar_pow_three e
  simp only [imgBit0, imgBit1, Algebra.smul_def, map_pow]
  have h01 : (a * (1 + w ^ 2 * z + w * z ^ 2)) * (a * (1 + w * z + w ^ 2 * z ^ 2)) = 0 := by
    linear_combination
      a ^ 2 * ((w ^ 4 + w ^ 2 + w ^ 3 * z) * hz + (w + z + z ^ 2) * hw3 + (1 + z + z ^ 2) * hw)
  refine ⟨?_, ?_, h01, ?_, ?_, ?_⟩
  · linear_combination a ^ 2 * ((2 * w ^ 3 + w ^ 2 * z) * hz + (2 + w * z ^ 2) * hw3) +
      a * (1 + w ^ 2 * z + w * z ^ 2) * ha
  · linear_combination a ^ 2 * ((2 * w ^ 3 + w ^ 4 * z) * hz + (2 + w * z) * hw3) +
      a * (1 + w * z + w ^ 2 * z ^ 2) * ha
  · linear_combination a * (w * hz - z * hw3)
  · linear_combination a * (w ^ 2 * hz - (z + w * z ^ 2) * hw3)
  · have hsum : (1 - a * (1 + w ^ 2 * z + w * z ^ 2)) *
        (1 - a * (1 + w * z + w ^ 2 * z ^ 2)) = a * (1 + z + z ^ 2) := by
      linear_combination h01 - ha - a * (z + z ^ 2) * hw
    rw [hsum]
    linear_combination a * hz

private theorem zVar_pow_mul_edge_factor [DecidableEq E] {inv3 ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : 3 * inv3 = 1) (e : E) (s t : ZMod 3) :
    let fac : AddMonoidAlgebra L (E → ZMod 3) :=
      (if mod3Bit0 t then imgBit0 inv3 ω e else 1 - imgBit0 inv3 ω e) *
      (if mod3Bit1 t then imgBit1 inv3 ω e else 1 - imgBit1 inv3 ω e)
    zVar e ^ s.val * fac = zPow ω (s * t) • fac := by
  intro fac
  have ⟨_, _, h01, hz0, hz1, hz01⟩ := imgBit_rels hω h3 e
  have hstep : zVar e * fac = zPow ω t • fac := by
    fin_cases t
    · change zVar e * ((1 - imgBit0 inv3 ω e) * (1 - imgBit1 inv3 ω e)) =
        ω ^ 0 • ((1 - imgBit0 inv3 ω e) * (1 - imgBit1 inv3 ω e))
      simpa only [pow_zero, one_smul] using hz01
    · rw [show fac = imgBit0 inv3 ω e by
        change imgBit0 inv3 ω e * (1 - imgBit1 inv3 ω e) = imgBit0 inv3 ω e
        rw [mul_sub, mul_one, h01, sub_zero]]
      change zVar e * imgBit0 inv3 ω e = ω ^ 1 • imgBit0 inv3 ω e
      simpa only [pow_one] using hz0
    · rw [show fac = imgBit1 inv3 ω e by
        change (1 - imgBit0 inv3 ω e) * imgBit1 inv3 ω e = imgBit1 inv3 ω e
        rw [sub_mul, one_mul, h01, sub_zero]]
      exact hz1
  have hpow : ∀ n : ℕ, zVar e ^ n * fac = zPow ω ((n : ZMod 3) * t) • fac := fun n => by
    induction n with
    | zero => simp [zPow_zero]
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, hstep, smul_smul,
        ← zPow_add (by omega) (cubeRoot_pow_three hω)]
      congr 2
      push_cast
      ring
  simpa only [ZMod.natCast_zmod_val] using hpow s.val

private theorem single_prod_eq {L : Type*} [CommSemiring L] [DecidableEq E]
    (s : Finset E) (f : E → ZMod 3) :
    ∏ e ∈ s, (zVar (L := L) e) ^ (f e).val =
      AddMonoidAlgebra.single (fun e => if e ∈ s then f e else 0) 1 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, notMem_empty, ↓reduceIte, AddMonoidAlgebra.one_def]
    rfl
  | insert e s he ih =>
    rw [prod_insert he, ih, zVar_pow, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    funext e'
    by_cases h' : e' = e
    · subst h'
      simp [Pi.single_eq_same, he]
    · simp [h']

private theorem mod3AlgHom_vertexClause_mul [Fintype E] [DecidableEq V] [DecidableEq E]
    {inv3 ω : L} (hω : ω ^ 2 + ω + 1 = 0) (h3 : 3 * inv3 = 1)
    (ends : E → Sym2 V) (v : V) (b : Multigraph.incidence ends v → ZMod 3) :
    let cl := Clause.exclude (Multigraph.incidence ends v ×ˢ (univ : Finset (Fin 2)))
      (mod3Assign fun e => if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
    AddMonoidAlgebra.single (fun e => modQIncSign 3 ends v e) 1 *
        mod3AlgHom inv3 ω (cl.toBoolPoly L) =
      zPow ω (∑ e : Multigraph.incidence ends v, modQIncSign 3 ends v e.val * b e) •
        mod3AlgHom inv3 ω (cl.toBoolPoly L) := by
  intro cl
  let bv (e : E) : ZMod 3 := if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0
  have hcl : mod3AlgHom inv3 ω (cl.toBoolPoly L) =
      ∏ e ∈ Multigraph.incidence ends v,
        ((if mod3Bit0 (bv e) then imgBit0 inv3 ω e else 1 - imgBit0 inv3 ω e) *
         (if mod3Bit1 (bv e) then imgBit1 inv3 ω e else 1 - imgBit1 inv3 ω e)) := by
    rw [Clause.toBoolPoly_exclude, map_prod, Finset.prod_product]
    refine prod_congr rfl fun e _ => ?_
    rw [Fin.prod_univ_two]
    simp only [mod3AlgHom, mod3Assign, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, bv]
    congr 1 <;> split_ifs <;> simp [map_sub, map_one, aeval_X]
  have hsingle : AddMonoidAlgebra.single (fun e => modQIncSign 3 ends v e) (1 : L) =
      ∏ e ∈ Multigraph.incidence ends v, (zVar (L := L) e) ^ (modQIncSign 3 ends v e).val := by
    rw [single_prod_eq]
    congr 1
    funext e
    split_ifs with he
    · rfl
    · exact not_ne_iff.1 fun hne => he ((modQIncSign_ne_zero_iff (by omega) ends v e).1 hne)
  rw [hcl, hsingle, ← prod_mul_distrib,
    prod_congr rfl fun e _ => zVar_pow_mul_edge_factor hω h3 e (modQIncSign 3 ends v e) (bv e)]
  simp only [Algebra.smul_def, prod_mul_distrib]
  rw [← map_prod, ← zPow_sum (by omega) (cubeRoot_pow_three hω),
    ← Finset.sum_coe_sort (Multigraph.incidence ends v)]
  congr 3
  exact sum_congr rfl fun e _ => by simp only [bv, e.property, ↓reduceDIte]

private theorem filter_ne_zero_add_subset [Fintype E] [DecidableEq E] (β γ : E → ZMod 3) :
    (univ.filter fun e => (β + γ) e ≠ 0) ⊆
      (univ.filter fun e => β e ≠ 0) ∪ (univ.filter fun e => γ e ≠ 0) := by
  intro e he
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at he ⊢
  by_contra h
  rw [not_or, not_not, not_not] at h
  exact he (by rw [h.1, h.2, add_zero])

private theorem supp_subset_of_mem_support_imgBit [Fintype E] [DecidableEq E]
    (inv3 ω : L) (e : E) (j : Fin 2) :
    ∀ β ∈ (if j = 0 then imgBit0 inv3 ω e else imgBit1 inv3 ω e).coeff.support,
      ({e' | β e' ≠ 0} : Finset E) ⊆ {e} := by
  intro β hβ e' he'
  rw [mem_singleton]
  by_contra hne
  have hsingle (k : ℕ) : ((zVar (L := L) e) ^ k).coeff β = 0 := by
    rw [zVar_pow, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    intro h
    exact (mem_filter.1 he').2 (by simpa [Pi.single_eq_of_ne hne] using congrFun h e')
  have h1 : ((1 : AddMonoidAlgebra L (E → ZMod 3))).coeff β = 0 := by
    simpa only [pow_zero] using hsingle 0
  have hz : (zVar (L := L) e).coeff β = 0 := by simpa only [pow_one] using hsingle 1
  have h0 : (if j = 0 then imgBit0 inv3 ω e else imgBit1 inv3 ω e).coeff β = 0 := by
    split_ifs <;> simp [imgBit0, imgBit1, h1, hz, hsingle 2]
  exact (Finsupp.mem_support_iff.1 hβ) h0

private theorem supp_card_mul_le {L : Type*} [Semiring L] [Fintype E]
    (A B : AddMonoidAlgebra L (E → ZMod 3)) (a b : ℕ)
    (hA : ∀ β ∈ A.coeff.support, #(univ.filter fun e => β e ≠ 0) ≤ a)
    (hB : ∀ γ ∈ B.coeff.support, #(univ.filter fun e => γ e ≠ 0) ≤ b) :
    ∀ δ ∈ (A * B).coeff.support, #(univ.filter fun e => δ e ≠ 0) ≤ a + b := by
  classical
  intro δ hδ
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset A B hδ)
  exact (card_le_card (filter_ne_zero_add_subset β γ)).trans
    ((card_union_le _ _).trans (Nat.add_le_add (hA β hβ) (hB γ hγ)))

private theorem supp_card_mod3AlgHom_X_pow [Fintype E] [DecidableEq E]
    (inv3 ω : L) (p : E × Fin 2) :
    ∀ n : ℕ, ∀ γ ∈ (mod3AlgHom inv3 ω (X p) ^ n).coeff.support,
      #(univ.filter fun e => γ e ≠ 0) ≤ n
  | 0, γ, hγ => by
    rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hγ
    simp [mem_singleton.1 (Finsupp.support_single_subset hγ)]
  | n + 1, γ, hγ => by
    rw [pow_succ] at hγ
    exact supp_card_mul_le _ _ n 1 (supp_card_mod3AlgHom_X_pow inv3 ω p n) (fun δ hδ => by
      rw [mod3AlgHom, aeval_X] at hδ
      exact (card_le_card (supp_subset_of_mem_support_imgBit inv3 ω p.1 p.2 δ hδ)).trans
        (by simp)) γ hγ

private theorem supp_card_mod3AlgHom_monomial [Fintype E] [DecidableEq E]
    (inv3 ω : L) (m : (E × Fin 2) →₀ ℕ) (c : L) :
    ∀ β ∈ (mod3AlgHom inv3 ω (monomial m c)).coeff.support,
      #(univ.filter fun e => β e ≠ 0) ≤ m.degree := by
  induction m using Finsupp.induction with
  | zero =>
    intro β hβ
    rw [monomial_zero', mod3AlgHom, aeval_C, Algebra.algebraMap_eq_smul_one,
      AddMonoidAlgebra.coeff_smul] at hβ
    have hsub := Finsupp.support_smul hβ
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hsub
    simp [mem_singleton.1 (Finsupp.support_single_subset hsub)]
  | single_add p k m hp hk ih =>
    intro β hβ
    rw [show monomial (Finsupp.single p k + m) c = X p ^ k * monomial m c by
      rw [X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul], map_mul, map_pow] at hβ
    rw [map_add, Finsupp.degree_apply, Finsupp.support_single p hk, sum_singleton,
      Finsupp.single_eq_same]
    exact supp_card_mul_le _ _ k m.degree (supp_card_mod3AlgHom_X_pow inv3 ω p k) ih β hβ

private theorem supp_card_of_mem_support_mod3AlgHom [Fintype E] [DecidableEq E]
    (inv3 ω : L) (P : MvPolynomial (E × Fin 2) L) :
    ∀ β ∈ (mod3AlgHom inv3 ω P).coeff.support,
      #(univ.filter fun e => β e ≠ 0) ≤ P.totalDegree := by
  intro β hβ
  rw [P.as_sum, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.mem_support_iff,
    show (∑ i ∈ P.support, ((mod3AlgHom inv3 ω) (monomial i (P.coeff i))).coeff) β =
      ∑ i ∈ P.support, ((mod3AlgHom inv3 ω) (monomial i (P.coeff i))).coeff β from
      map_sum (FunLike.evalAddMonoidHom ((E → ZMod 3) →₀ L) β) _ _] at hβ
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  exact (supp_card_mod3AlgHom_monomial inv3 ω m (P.coeff m) β
    (Finsupp.mem_support_iff.2 hne)).trans (le_totalDegree hm)

private theorem supp_subset_of_mem_support_exclude [Fintype E] [DecidableEq E]
    (inv3 ω : L) (S : Finset E) (y : E × Fin 2 → Bool) :
    ∀ β ∈ (mod3AlgHom inv3 ω
        ((Clause.exclude (S ×ˢ (univ : Finset (Fin 2))) y).toBoolPoly L)).coeff.support,
      ({e | β e ≠ 0} : Finset E) ⊆ S := by
  classical
  rw [Clause.toBoolPoly_exclude, map_prod]
  suffices h : ∀ T : Finset (E × Fin 2), T ⊆ S ×ˢ (univ : Finset (Fin 2)) →
      ∀ β ∈ (∏ p ∈ T, mod3AlgHom inv3 ω (if y p then X p else 1 - X p)).coeff.support,
        (univ.filter fun e => β e ≠ 0) ⊆ S from
    h _ Subset.rfl
  intro T hsub
  induction T using Finset.induction_on with
  | empty =>
    intro β hβ
    rw [prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hβ
    simp [mem_singleton.1 (Finsupp.support_single_subset hβ)]
  | insert p T hp ih =>
    intro δ hδ
    rw [prod_insert hp] at hδ
    obtain ⟨β, hβ, γ, hγ, rfl⟩ :=
      Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ hδ)
    refine (filter_ne_zero_add_subset β γ).trans (union_subset ?_
      (ih ((subset_insert p T).trans hsub) γ hγ))
    have hp1 : p.1 ∈ S := (mem_product.1 (hsub (mem_insert_self p T))).1
    split_ifs at hβ with hy
    · rw [mod3AlgHom, aeval_X] at hβ
      exact (supp_subset_of_mem_support_imgBit inv3 ω p.1 p.2 β hβ).trans
        (singleton_subset_iff.2 hp1)
    · simp only [map_sub, map_one, mod3AlgHom, aeval_X, AddMonoidAlgebra.coeff_sub] at hβ
      rcases mem_union.1 (Finsupp.support_sub hβ) with h1 | h2
      · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at h1
        simp [mem_singleton.1 (Finsupp.support_single_subset h1)]
      · exact (supp_subset_of_mem_support_imgBit inv3 ω p.1 p.2 β h2).trans
          (singleton_subset_iff.2 hp1)

open scoped Classical in
private noncomputable def mod3CutWeight [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (χ : V → ZMod 3) (ω : L) (β : E → ZMod 3) : L :=
  if h : ∃ u : V → ZMod 3, 3 * #(univ.filter fun v => u v ≠ 0) < Fintype.card V ∧
      coboundary ends u = β
  then zPow ω (∑ v : V, h.choose v * χ v)
  else 0

private theorem mod3CutWeight_zero [Fintype V] [DecidableEq V] [Finite E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (χ : V → ZMod 3) (ω : L) : mod3CutWeight ends χ ω 0 = 1 := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 hG.nonempty
  have hex : ∃ u : V → ZMod 3, 3 * #(univ.filter fun v => u v ≠ 0) < Fintype.card V ∧
      coboundary ends u = 0 := ⟨0, by simpa using hpos, coboundary_zero ends⟩
  simp only [mod3CutWeight, hex, ↓reduceDIte]
  have heq : hex.choose = 0 :=
    eq_of_coboundary_eq_of_small hG (hex.choose_spec.2.trans (coboundary_zero ends).symm)
      hex.choose_spec.1 (by simpa using hpos)
  simp [heq, zPow_zero]

private theorem small_add_single_of_coboundary_lt [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hV2 : 2 ≤ Fintype.card V) {u : V → ZMod 3} (v : V) (c : ZMod 3)
    (hu : 3 * #(univ.filter fun w => u w ≠ 0) < Fintype.card V)
    (hcut : (#(univ.filter fun e => coboundary ends (u + (Pi.single v c : V → ZMod 3)) e ≠ 0) :
        ℕ∞) < Multigraph.minBalancedCut ends) :
    3 * #(univ.filter fun w => (u + (Pi.single v c : V → ZMod 3)) w ≠ 0) < Fintype.card V := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hsupp_sub : (univ.filter fun w => (u + (Pi.single v c : V → ZMod 3)) w ≠ 0) ⊆
      insert v (univ.filter fun w => u w ≠ 0) := fun w hw => by
    by_cases hwv : w = v <;> simp_all [Pi.single_apply]
  have hcard_le := (card_le_card hsupp_sub).trans (card_insert_le _ _)
  exact Multigraph.three_mul_card_lt_of_card_edgeCut_lt
    ((Nat.cast_le.2 (card_le_card (edgeCut_supp_subset_supp_coboundary ends _))).trans_lt hcut)
    (by omega)

private theorem mod3CutWeight_add_incSign [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV2 : 2 ≤ Fintype.card V) (χ : V → ZMod 3) {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (v : V) (β : E → ZMod 3)
    (hβ : (#(univ.filter fun e => β e ≠ 0) : ℕ∞) < Multigraph.minBalancedCut ends)
    (hβ' : (#(univ.filter fun e => (β + fun e => modQIncSign 3 ends v e) e ≠ 0) : ℕ∞) <
      Multigraph.minBalancedCut ends) :
    mod3CutWeight ends χ ω (β + fun e => modQIncSign 3 ends v e) =
      zPow ω (χ v) * mod3CutWeight ends χ ω β := by
  have hδ : (fun e => modQIncSign 3 ends v e) = coboundary ends (Pi.single v 1) := by
    rw [coboundary_single]
    funext e
    rw [mul_one]
  by_cases h1 : ∃ u : V → ZMod 3, 3 * #(univ.filter fun w => u w ≠ 0) < Fintype.card V ∧
      coboundary ends u = β
  · have ⟨u, hu, hcu⟩ := h1
    let u' : V → ZMod 3 := u + Pi.single v 1
    have hcu' : coboundary ends u' = β + fun e => modQIncSign 3 ends v e := by
      rw [coboundary_add, hcu, ← hδ]
    have hu' := small_add_single_of_coboundary_lt hV2 v 1 hu (hcu' ▸ hβ')
    have h2 : ∃ u : V → ZMod 3, 3 * #(univ.filter fun w => u w ≠ 0) < Fintype.card V ∧
        coboundary ends u = β + fun e => modQIncSign 3 ends v e := ⟨u', hu', hcu'⟩
    simp only [mod3CutWeight, h1, h2, ↓reduceDIte]
    rw [eq_of_coboundary_eq_of_small hG (h1.choose_spec.2.trans hcu.symm) h1.choose_spec.1 hu,
      eq_of_coboundary_eq_of_small hG (h2.choose_spec.2.trans hcu'.symm) h2.choose_spec.1 hu',
      ← zPow_add (by omega) (cubeRoot_pow_three hω)]
    congr 1
    simp only [u', Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
      zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, add_comm]
  · have h2 : ¬ ∃ u' : V → ZMod 3, 3 * #(univ.filter fun w => u' w ≠ 0) < Fintype.card V ∧
        coboundary ends u' = β + fun e => modQIncSign 3 ends v e := by
      rintro ⟨u', hu', hcu'⟩
      have hcu : coboundary ends (u' + Pi.single v (-1)) = β := by
        rw [coboundary_add, hcu', coboundary_single]
        funext e
        simp only [Pi.add_apply, mul_neg_one, add_neg_cancel_right]
      exact h1 ⟨_, small_add_single_of_coboundary_lt hV2 v (-1) hu' (hcu ▸ hβ), hcu⟩
    simp only [mod3CutWeight, h1, h2, ↓reduceDIte, mul_zero]

private noncomputable def mod3LinForm [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (χ : V → ZMod 3) (ω : L) :
    AddMonoidAlgebra L (E → ZMod 3) →ₗ[L] L :=
  (Finsupp.linearCombination L (mod3CutWeight ends χ ω)).comp
    (AddMonoidAlgebra.coeffLinearEquiv L).toLinearMap

private theorem mod3LinForm_single [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (χ : V → ZMod 3) (ω : L) (β : E → ZMod 3) (c : L) :
    mod3LinForm ends χ ω (AddMonoidAlgebra.single β c) = c * mod3CutWeight ends χ ω β := by
  simp [mod3LinForm, Finsupp.linearCombination_single, smul_eq_mul]

private theorem mod3LinForm_one [Fintype V] [DecidableEq V] [Finite E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (χ : V → ZMod 3) (ω : L) : mod3LinForm ends χ ω 1 = 1 := by
  rw [AddMonoidAlgebra.one_def, mod3LinForm_single, one_mul, mod3CutWeight_zero hG]

private theorem mod3LinForm_single_mul_sub_eq_zero [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV2 : 2 ≤ Fintype.card V) (χ : V → ZMod 3) {ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (v : V) (H : AddMonoidAlgebra L (E → ZMod 3))
    (hH : ∀ β ∈ H.coeff.support,
      (#(univ.filter fun e => β e ≠ 0) : ℕ∞) < Multigraph.minBalancedCut ends ∧
      (#(univ.filter fun e => (β + fun e => modQIncSign 3 ends v e) e ≠ 0) : ℕ∞) <
        Multigraph.minBalancedCut ends) :
    mod3LinForm ends χ ω
      ((AddMonoidAlgebra.single (fun e => modQIncSign 3 ends v e) 1 -
          algebraMap L _ (zPow ω (χ v))) * H) = 0 := by
  have hH_sum : H = H.coeff.sum AddMonoidAlgebra.single := by
    apply (AddMonoidAlgebra.coeffEquiv (R := L) (M := E → ZMod 3)).injective
    simp [AddMonoidAlgebra.coeffEquiv]
  rw [sub_mul, map_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
    smul_eq_mul]
  conv_lhs => rw [hH_sum]
  rw [Finsupp.mul_sum, map_finsuppSum, map_finsuppSum, Finsupp.mul_sum]
  refine sub_eq_zero.2 (Finsupp.sum_congr fun β hβ => ?_)
  rw [AddMonoidAlgebra.single_mul_single, one_mul, add_comm, mod3LinForm_single,
    mod3LinForm_single, mod3CutWeight_add_incSign hG hV2 χ hω v β (hH β hβ).1 (hH β hβ).2]
  ring

private theorem ns_refutableInDegree_map {σ K L : Type*} [CommRing K] [CommRing L] [Fintype σ]
    (ι : K →+* L) {φ : CNF σ} {d : ℕ}
    (h : NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms σ K) d) :
    NS.RefutableInDegree (φ.toBoolPolys L ++ boolAxioms σ L) d := by
  obtain ⟨P, hP, hdeg⟩ := h
  rw [NS.degree_le_iff] at hdeg
  have hmap_clause (c : Clause σ) : MvPolynomial.map ι (c.toBoolPoly K) = c.toBoolPoly L := by
    induction c with
    | nil => simp
    | cons l c ih =>
      rw [Clause.toBoolPoly_cons, Clause.toBoolPoly_cons, map_mul, ih]
      obtain ⟨v, b⟩ := l
      cases b <;> simp [Literal.truthPoly]
  have hmem (i : Fin (φ.toBoolPolys K ++ boolAxioms σ K).length) :
      MvPolynomial.map ι ((φ.toBoolPolys K ++ boolAxioms σ K).get i) ∈
        φ.toBoolPolys L ++ boolAxioms σ L := by
    rcases List.mem_append.1 (List.get_mem _ i) with hc | hb
    · obtain ⟨c, hc, heq⟩ := List.mem_map.1 hc
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, heq ▸ (hmap_clause c).symm⟩)
    · obtain ⟨v, hv⟩ := mem_boolAxioms.1 hb
      rw [← hv]
      exact List.mem_append_right _ (by simpa [boolAxiom] using boolAxiom_mem_boolAxioms (R := L) v)
  obtain ⟨Q, hQ, hQd⟩ := NS.exists_isProof_of_sum univ
    (fun i => MvPolynomial.map ι ((φ.toBoolPolys K ++ boolAxioms σ K).get i))
    (fun i => MvPolynomial.map ι (P i)) (fun i _ => hmem i) fun i _ hne =>
    (Nat.add_le_add (MvPolynomial.totalDegree_map_le ι _)
      (MvPolynomial.totalDegree_map_le ι _)).trans (hdeg i fun h0 => hne (by simp [h0]))
  have h1 := congrArg (MvPolynomial.map ι) hP
  simp only [map_sum, map_mul, map_one] at h1
  exact ⟨Q, hQ.trans h1, hQd⟩

private theorem mod3AlgHom_edgeExclClause [DecidableEq E]
    {inv3 ω : L} (hω : ω ^ 2 + ω + 1 = 0) (h3 : 3 * inv3 = 1) (e : E) :
    mod3AlgHom inv3 ω ((edgeExclClause e).toBoolPoly L) = 0 := by
  rw [edgeExclClause, Clause.toBoolPoly_exclude, prod_pair (edgePair_ne e)]
  simp only [↓reduceIte, map_mul, mod3AlgHom, aeval_X, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  exact (imgBit_rels hω h3 e).2.2.1

private theorem mod3AlgHom_boolAxiom [DecidableEq E]
    {inv3 ω : L} (hω : ω ^ 2 + ω + 1 = 0) (h3 : 3 * inv3 = 1) (e : E) (j : Fin 2) :
    mod3AlgHom inv3 ω (boolAxiom (e, j) : MvPolynomial (E × Fin 2) L) = 0 := by
  rw [boolAxiom, map_sub, map_pow]
  fin_cases j
  · simp only [Fin.zero_eta, mod3AlgHom, aeval_X, ↓reduceIte]
    exact (imgBit_rels hω h3 e).1
  · simp only [Fin.mk_one, mod3AlgHom, aeval_X, Fin.one_eq_zero_iff]
    exact (imgBit_rels hω h3 e).2.1

private theorem mod3LinForm_vertexClause_mul_eq_zero
    [IsDomain L] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV2 : 2 ≤ Fintype.card V) {χ : V → ZMod 3} {inv3 ω : L} (hω : ω ^ 2 + ω + 1 = 0)
    (h3L : 3 * inv3 = 1) {v : V} {b : Multigraph.incidence ends v → ZMod 3}
    (hsum_ne : ∑ e : Multigraph.incidence ends v, modQIncSign 3 ends v e.val * b e ≠ χ v)
    {p : MvPolynomial (E × Fin 2) L} {d : ℕ} (hd_lt : (d : ℕ∞) < Multigraph.minBalancedCut ends)
    (hdi : (Clause.toBoolPoly L (Clause.exclude
        (Multigraph.incidence ends v ×ˢ (univ : Finset (Fin 2)))
        (mod3Assign fun e =>
          if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0))).totalDegree +
      p.totalDegree ≤ d) :
    mod3LinForm ends χ ω (mod3AlgHom inv3 ω
      (Clause.toBoolPoly L (Clause.exclude
        (Multigraph.incidence ends v ×ˢ (univ : Finset (Fin 2)))
        (mod3Assign fun e => if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)) * p)) =
      0 := by
  let s_b : ZMod 3 := ∑ e : Multigraph.incidence ends v, modQIncSign 3 ends v e.val * b e
  let cl₀ := Clause.exclude (Multigraph.incidence ends v ×ˢ (univ : Finset (Fin 2)))
    (mod3Assign fun e => if h : e ∈ Multigraph.incidence ends v then b ⟨e, h⟩ else 0)
  have hP_deg : p.totalDegree + #(Multigraph.incidence ends v) ≤ d := by
    have hdeg_cl : (cl₀.toBoolPoly L).totalDegree = 2 * #(Multigraph.incidence ends v) := by
      rw [Clause.totalDegree_toBoolPoly_exclude, card_product, card_univ,
        Fintype.card_fin, mul_comm]
    change (cl₀.toBoolPoly L).totalDegree + p.totalDegree ≤ d at hdi
    omega
  let c : L := inv3 * (zPow ω (-s_b) - zPow ω (-χ v))
  let H : AddMonoidAlgebra L (E → ZMod 3) :=
    c • (mod3AlgHom inv3 ω (cl₀.toBoolPoly L) * mod3AlgHom inv3 ω p)
  have hfac : mod3AlgHom inv3 ω (cl₀.toBoolPoly L * p) =
      (AddMonoidAlgebra.single (fun e => modQIncSign 3 ends v e) 1 -
        algebraMap L _ (zPow ω (χ v))) * H := by
    rw [map_mul, mul_smul_comm, ← mul_assoc, sub_mul,
      mod3AlgHom_vertexClause_mul hω h3L ends v b,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← sub_smul,
      smul_mul_assoc, smul_smul, inv_sub_zPow hω h3L hsum_ne, one_smul]
  rw [hfac]
  refine mod3LinForm_single_mul_sub_eq_zero hG hV2 χ hω v H fun β hβ => ?_
  rw [AddMonoidAlgebra.coeff_smul] at hβ
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := Finset.mem_add.1
    (AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.support_smul hβ))
  have hsub1 := supp_subset_of_mem_support_exclude inv3 ω _ _ γ₁ hγ₁
  have hcard2 := supp_card_of_mem_support_mod3AlgHom inv3 ω p γ₂ hγ₂
  have hcard_union : #(Multigraph.incidence ends v ∪ (univ.filter fun e => γ₂ e ≠ 0)) ≤ d :=
    (card_union_le _ _).trans (by omega)
  have hsub_a := (filter_ne_zero_add_subset γ₁ γ₂).trans (union_subset_union hsub1 Subset.rfl)
  have hsub_b := (filter_ne_zero_add_subset (γ₁ + γ₂) _).trans (union_subset hsub_a fun e he =>
    mem_union_left _ ((modQIncSign_ne_zero_iff (by omega) ends v e).1 (mem_filter.1 he).2))
  exact ⟨(Nat.cast_le.2 ((card_le_card hsub_a).trans hcard_union)).trans_lt hd_lt,
    (Nat.cast_le.2 ((card_le_card hsub_b).trans hcard_union)).trans_lt hd_lt⟩

/-- **Exact-cut Nullstellensatz degree lower bound for `Mod₃`-Tseitin formulas**: over every field
`K` with `(3 : K) ≠ 0` (including fixed `𝔽₂ = ZMod 2`), on a connected multigraph with at least `2`
vertices and any charge `χ : V → ZMod 3`, every Nullstellensatz refutation of
`CNF.mod3TseitinFormula ends χ` with Boolean axioms has degree at least
`Multigraph.minBalancedCut ends`. -/
theorem Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV2 : 2 ≤ Fintype.card V) {χ : V → ZMod 3}
    {K : Type u} [Field K] (h3 : (3 : K) ≠ 0) {d : ℕ}
    (h : NS.RefutableInDegree
      ((CNF.mod3TseitinFormula ends χ).toBoolPolys K ++ boolAxioms (E × Fin 2) K) d) :
    Multigraph.minBalancedCut ends ≤ d := by
  by_contra hlt
  have hd_lt : (d : ℕ∞) < Multigraph.minBalancedCut ends := not_le.1 hlt
  obtain ⟨L, _, ι, ω, hω, h3L⟩ := exists_cubeRoot_extension K h3
  have hinv3 : (3 : L) * (3 : L)⁻¹ = 1 := mul_inv_cancel₀ h3L
  obtain ⟨P, hP, hdeg⟩ := ns_refutableInDegree_map ι h
  rw [NS.degree_le_iff] at hdeg
  have h0 : mod3LinForm ends χ ω (mod3AlgHom (3 : L)⁻¹ ω 1) = 0 := by
    rw [← hP, map_sum, map_sum]
    refine sum_eq_zero fun i _ => ?_
    by_cases hPi : P i = 0
    · rw [hPi, mul_zero, map_zero, map_zero]
    · have hdi := hdeg i hPi
      rcases List.mem_append.1 (List.get_mem _ i) with hcl_mem | hbool_mem
      · obtain ⟨cl, hcl, hcl_eq⟩ := List.mem_map.1 hcl_mem
        rw [← hcl_eq] at hdi ⊢
        rcases CNF.mem_mod3TseitinFormula.1 hcl with ⟨e, rfl⟩ | ⟨v, b, hb, rfl⟩
        · rw [map_mul, ← edgeExclClause, mod3AlgHom_edgeExclClause hω hinv3 e, zero_mul, map_zero]
        · exact mod3LinForm_vertexClause_mul_eq_zero hG hV2 hω hinv3 hb hd_lt hdi
      · obtain ⟨⟨e, j⟩, hbeq⟩ := mem_boolAxioms.1 hbool_mem
        rw [← hbeq, map_mul, mod3AlgHom_boolAxiom hω hinv3 e j, zero_mul, map_zero]
  rw [map_one, mod3LinForm_one hG χ ω] at h0
  exact one_ne_zero h0

end DegreeLowerBound

/-! ### 4. Universal linear-size constant-width CNF hard over every field -/

section UniversalCNF

universe u

private theorem nodup_vars_of_mem_tseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → Bool}
    {c : Clause E} (hc : c ∈ CNF.tseitinFormula ends χ) : (c.map Prod.fst).Nodup := by
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc
  obtain ⟨A, -, rfl⟩ := List.mem_map.1 hv
  exact nodup_vars_exclude _ _

private theorem card_le_two_mul_card_edges_of_connected {V E : Type*} [Fintype V]
    [Fintype E] {ends : E → Sym2 V}
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV2 : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ 2 * Fintype.card E := by
  classical
  have h1 (v : V) : 1 ≤ #(Multigraph.incidence ends v) := by
    have hne : ({v} : Finset V) ≠ univ := fun h => by
      have := congrArg Finset.card h
      simp only [card_singleton, card_univ] at this
      omega
    obtain ⟨e, he⟩ := ((Multigraph.connected_toSimpleGraph_iff ends).1 hG).2 {v}
      (singleton_nonempty v) hne
    rw [Multigraph.edgeCut_singleton] at he
    exact card_pos.2 ⟨e, he⟩
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, #(Multigraph.incidence ends v) := sum_le_sum fun v _ => h1 v
    _ = ∑ v : V, ∑ e : E, if e ∈ Multigraph.incidence ends v then 1 else 0 :=
      sum_congr rfl fun v _ => by
        simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
    _ = ∑ e : E, ∑ v : V, if e ∈ Multigraph.incidence ends v then 1 else 0 := sum_comm
    _ ≤ ∑ _e : E, 2 := sum_le_sum fun e _ => by
      have hs := modQEndpointPair_spec ends e
      have hsub : ({v : V | e ∈ Multigraph.incidence ends v} : Finset V) ⊆
          {(modQEndpointPair ends e).1, (modQEndpointPair ends e).2} := fun v hv => by
        rw [mem_filter, Multigraph.mem_incidence_of_ends_eq hs] at hv
        simpa only [mem_insert, mem_singleton] using hv.2.1
      simpa only [sum_boole, Nat.cast_id] using (card_le_card hsub).trans card_le_two
    _ = 2 * Fintype.card E := by simp [mul_comm]

private theorem aeval_toBoolPoly_map_vars {α β K : Type*} [CommRing K]
    (f : α → β) (g : β → MvPolynomial α K) (hg : ∀ a, g (f a) = X a) (c : Clause α) :
    MvPolynomial.aeval g (Clause.toBoolPoly K (c.map fun l => (f l.1, l.2))) =
      c.toBoolPoly K := by
  induction c with
  | nil => simp
  | cons l c ih =>
    rw [List.map_cons, Clause.toBoolPoly_cons, Clause.toBoolPoly_cons, map_mul, ih]
    obtain ⟨v, b⟩ := l
    cases b <;> simp [Literal.truthPoly, hg]

private theorem ns_refutableInDegree_of_aeval {V₁ V₂ K : Type*} [CommSemiring K]
    {L₀ : List (MvPolynomial V₁ K)} {target : List (MvPolynomial V₂ K)} {d : ℕ}
    (g : V₁ → MvPolynomial V₂ K) (hg : ∀ u, (g u).totalDegree ≤ 1)
    (hmem : ∀ p ∈ L₀, MvPolynomial.aeval g p ≠ 0 → MvPolynomial.aeval g p ∈ target)
    (h : NS.RefutableInDegree L₀ d) :
    NS.RefutableInDegree target d := by
  classical
  let σ : MvPolynomial V₁ K →ₐ[K] MvPolynomial V₂ K := MvPolynomial.aeval g
  have hdeg_σ (p : MvPolynomial V₁ K) : (σ p).totalDegree ≤ p.totalDegree := by total_degree
  obtain ⟨P, hP, hdeg⟩ := h
  rw [NS.degree_le_iff] at hdeg
  let active := (univ : Finset (Fin L₀.length)).filter fun i => σ (L₀.get i) ≠ 0
  obtain ⟨Q, hQ, hQd⟩ := NS.exists_isProof_of_sum active (fun i => σ (L₀.get i)) (fun i => σ (P i))
    (fun i hi => hmem _ (List.get_mem L₀ i) (mem_filter.1 hi).2) fun i _ hne =>
    (Nat.add_le_add (hdeg_σ _) (hdeg_σ _)).trans (hdeg i fun h0 => hne (by rw [h0, map_zero]))
  have h1 := congrArg σ hP
  simp only [map_sum, map_mul, map_one] at h1
  have hsub : ∑ i ∈ active, σ (L₀.get i) * σ (P i) = ∑ i, σ (L₀.get i) * σ (P i) :=
    sum_subset (filter_subset _ _) fun i _ hi => by
      rw [not_ne_iff.1 fun hne => hi (mem_filter.2 ⟨mem_univ i, hne⟩), zero_mul]
  exact ⟨Q, hQ.trans (hsub.trans h1), hQd⟩

private theorem ns_refutableInDegree_rename {α β K : Type*} [CommRing K] [Fintype α] [Fintype β]
    (e : α ≃ β) {φ : CNF α} {d : ℕ}
    (h : NS.RefutableInDegree
      (CNF.toBoolPolys K (φ.map fun c => c.map fun l => (e l.1, l.2)) ++ boolAxioms β K) d) :
    NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms α K) d :=
  ns_refutableInDegree_of_aeval (fun b => X (e.symm b)) (fun _ => MvPolynomial.totalDegree_X_le _)
    (fun p hp _ => by
      rcases List.mem_append.1 hp with hc | hb
      · obtain ⟨_, hc', rfl⟩ := List.mem_map.1 hc
        obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 hc'
        rw [aeval_toBoolPoly_map_vars e _ (fun a => by simp) c]
        exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc0, rfl⟩)
      · obtain ⟨b, rfl⟩ := mem_boolAxioms.1 hb
        exact List.mem_append_right _
          (by simpa [boolAxiom] using boolAxiom_mem_boolAxioms (e.symm b))) h

private def selectorCNF {α β : Type*} (φ₁ : CNF α) (φ₂ : CNF β) : CNF ((α ⊕ β) ⊕ Unit) :=
  (φ₁.map fun c => (Sum.inr (), true) :: c.map fun l => (Sum.inl (Sum.inl l.1), l.2)) ++
  (φ₂.map fun c => (Sum.inr (), false) :: c.map fun l => (Sum.inl (Sum.inr l.1), l.2))

private theorem ns_refutableInDegree_selector_side {α β γ K : Type*} [CommRing K]
    [Fintype α] [Fintype β] [Fintype γ] {φ₁ : CNF α} {φ₂ : CNF β} {φ : CNF γ} {d : ℕ}
    (g : (α ⊕ β) ⊕ Unit → MvPolynomial γ K) (hg : ∀ u, (g u).totalDegree ≤ 1)
    (h1 : ∀ c ∈ φ₁,
      let q := MvPolynomial.aeval g (Clause.toBoolPoly K
        ((Sum.inr (), true) :: c.map fun l => (Sum.inl (Sum.inl l.1), l.2)))
      q = 0 ∨ q ∈ φ.toBoolPolys K)
    (h2 : ∀ c ∈ φ₂,
      let q := MvPolynomial.aeval g (Clause.toBoolPoly K
        ((Sum.inr (), false) :: c.map fun l => (Sum.inl (Sum.inr l.1), l.2)))
      q = 0 ∨ q ∈ φ.toBoolPolys K)
    (hbool : ∀ u, MvPolynomial.aeval g (boolAxiom u : MvPolynomial ((α ⊕ β) ⊕ Unit) K) = 0 ∨
      MvPolynomial.aeval g (boolAxiom u : MvPolynomial ((α ⊕ β) ⊕ Unit) K) ∈ boolAxioms γ K)
    (h : NS.RefutableInDegree
      ((selectorCNF φ₁ φ₂).toBoolPolys K ++ boolAxioms ((α ⊕ β) ⊕ Unit) K) d) :
    NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms γ K) d :=
  ns_refutableInDegree_of_aeval g hg (fun p hp hne => by
    rcases List.mem_append.1 hp with hc | hb
    · obtain ⟨_, hc', rfl⟩ := List.mem_map.1 hc
      rcases List.mem_append.1 hc' with hl | hr
      · obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 hl
        exact List.mem_append_left _ ((h1 c hc0).resolve_left hne)
      · obtain ⟨c, hc0, rfl⟩ := List.mem_map.1 hr
        exact List.mem_append_left _ ((h2 c hc0).resolve_left hne)
    · obtain ⟨u, rfl⟩ := mem_boolAxioms.1 hb
      exact List.mem_append_right _ ((hbool u).resolve_left hne)) h

private theorem aeval_toBoolPoly_selector_active {α γ K : Type*} [CommRing K]
    (inj : α → γ) (g : γ → MvPolynomial α K) (s : γ) (pol : Bool)
    (hmap : ∀ a, g (inj a) = X a)
    (hsel : MvPolynomial.aeval g (1 - Literal.truthPoly K (s, pol)) = 1)
    {φ : CNF α} {c : Clause α} (hc : c ∈ φ) :
    MvPolynomial.aeval g
      (Clause.toBoolPoly K ((s, pol) :: c.map fun l => (inj l.1, l.2))) ∈ φ.toBoolPolys K := by
  rw [Clause.toBoolPoly_cons, map_mul, hsel, one_mul, aeval_toBoolPoly_map_vars inj g hmap]
  exact List.mem_map.2 ⟨c, hc, rfl⟩

private theorem ns_refutableInDegree_selector_left {α β K : Type*} [CommRing K]
    [Fintype α] [Fintype β] {φ₁ : CNF α} {φ₂ : CNF β} {d : ℕ}
    (h : NS.RefutableInDegree
      ((selectorCNF φ₁ φ₂).toBoolPolys K ++ boolAxioms ((α ⊕ β) ⊕ Unit) K) d) :
    NS.RefutableInDegree (φ₁.toBoolPolys K ++ boolAxioms α K) d := by
  let g : (α ⊕ β) ⊕ Unit → MvPolynomial α K :=
    Sum.elim (Sum.elim X (fun _ => 0)) (fun _ => 0)
  refine ns_refutableInDegree_selector_side g
    (fun u => by
      dsimp only [g]
      rcases u with (a | b) | ⟨⟩ <;> total_degree [Sum.elim_inl, Sum.elim_inr])
    (fun c hc => Or.inr (aeval_toBoolPoly_selector_active (fun a => Sum.inl (Sum.inl a)) g
      (Sum.inr ()) true (fun _ => rfl) (by simp [Literal.truthPoly, g]) hc))
    (fun c _ => Or.inl (by rw [Clause.toBoolPoly_cons, map_mul]; simp [Literal.truthPoly, g]))
    (fun u => ?_) h
  rcases u with (a | b) | ⟨⟩
  · exact Or.inr (by simpa [boolAxiom, g] using boolAxiom_mem_boolAxioms (R := K) a)
  · exact Or.inl (by simp [boolAxiom, g])
  · exact Or.inl (by simp [boolAxiom, g])

private theorem ns_refutableInDegree_selector_right {α β K : Type*} [CommRing K]
    [Fintype α] [Fintype β] {φ₁ : CNF α} {φ₂ : CNF β} {d : ℕ}
    (h : NS.RefutableInDegree
      ((selectorCNF φ₁ φ₂).toBoolPolys K ++ boolAxioms ((α ⊕ β) ⊕ Unit) K) d) :
    NS.RefutableInDegree (φ₂.toBoolPolys K ++ boolAxioms β K) d := by
  let g : (α ⊕ β) ⊕ Unit → MvPolynomial β K :=
    Sum.elim (Sum.elim (fun _ => 0) X) (fun _ => 1)
  refine ns_refutableInDegree_selector_side g
    (fun u => by
      dsimp only [g]
      rcases u with (a | b) | ⟨⟩ <;> total_degree [Sum.elim_inl, Sum.elim_inr])
    (fun c _ => Or.inl (by rw [Clause.toBoolPoly_cons, map_mul]; simp [Literal.truthPoly, g]))
    (fun c hc => Or.inr (aeval_toBoolPoly_selector_active (fun b => Sum.inl (Sum.inr b)) g
      (Sum.inr ()) false (fun _ => rfl) (by simp [Literal.truthPoly, g]) hc))
    (fun u => ?_) h
  rcases u with (a | b) | ⟨⟩
  · exact Or.inl (by simp [boolAxiom, g])
  · exact Or.inr (by simpa [boolAxiom, g] using boolAxiom_mem_boolAxioms (R := K) b)
  · exact Or.inl (by simp [boolAxiom, g])

private theorem nodup_vars_selector_clause {α γ : Type*} {inj : α → γ}
    (hinj : Function.Injective inj) {s : γ} (hne : ∀ a, inj a ≠ s) (pol : Bool)
    {c : Clause α} (hnd : (c.map Prod.fst).Nodup) :
    (((s, pol) :: c.map fun l => (inj l.1, l.2)).map Prod.fst).Nodup := by
  rw [List.map_cons, List.nodup_cons, List.map_map]
  refine ⟨fun hm => ?_, ?_⟩
  · obtain ⟨l, -, hcontra⟩ := List.mem_map.1 hm
    exact hne l.1 hcontra
  · rw [show (Prod.fst ∘ fun l : Literal α => (inj l.1, l.2)) = inj ∘ Prod.fst from rfl,
      ← List.map_map]
    exact (List.nodup_map_iff hinj).2 hnd

private theorem satisfiable_of_selector_eval {α β γ : Type*} {e : β ≃ γ}
    {φ : CNF γ} {ψ : CNF α} {σ : γ → Bool} {inj : α → β} {s : β} {pol : Bool}
    (hσ : ∀ c ∈ φ, c.eval σ = true) (hsel : σ (e s) = !pol)
    (hmem : ∀ c ∈ ψ, (((s, pol) :: c.map fun l => (inj l.1, l.2)).map fun l => (e l.1, l.2)) ∈ φ) :
    ψ.Satisfiable := by
  refine ⟨fun i => σ (e (inj i)), (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
  obtain ⟨l', hl', hl'e⟩ := (Clause.eval_eq_true_iff _ _).1 (hσ _ (hmem c hc))
  rcases List.mem_cons.1 (by simpa only [List.map_cons] using hl') with rfl | hl'
  · cases pol <;> simp [hsel] at hl'e
  · obtain ⟨_, hl₀, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl₀
    exact (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, hl'e⟩

/-- **Field-independent linear-size constant-width CNFs requiring linear Nullstellensatz degree
over every field `K : Type u`** (including fixed `𝔽₂ = ZMod 2`, `𝔽₃ = ZMod 3`, and `ℚ`): for
every `n ≥ 2`, there exist `m` (`n ≤ m ≤ 360 * n + 1`) and an unsatisfiable formula
`φ : CNF (Fin m)` with at most `(2 ^ 120 + 3 ^ 120 + 120) * m` clauses, each of length at most
`241` with pairwise distinct variables, such that over **every** field `K : Type u`, every
Nullstellensatz refutation of `φ.toBoolPolys K ++ boolAxioms (Fin m) K` has degree `d` satisfying
`m ≤ 12996000 * d`. -/
theorem CNF.exists_forall_univ_ns_refutableInDegree_le :
    ∀ n ≥ 2, ∃ m, n ≤ m ∧ m ≤ 360 * n + 1 ∧ ∃ φ : CNF (Fin m),
      φ.length ≤ (2 ^ 120 + 3 ^ 120 + 120) * m ∧
      (∀ c ∈ φ, c.length ≤ 241 ∧ (c.map Prod.fst).Nodup) ∧
      ¬ φ.Satisfiable ∧
      ∀ (K : Type u) [Field K] (d : ℕ),
        NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms (Fin m) K) d →
        m ≤ 12996000 * d := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m₁, hm₁, ends, hdeg, hG, he⟩ := Multigraph.exists_expander n hn
  have hn_le_2m1 : n ≤ 2 * m₁ := by
    simpa only [Fintype.card_fin] using
      card_le_two_mul_card_edges_of_connected hG (by simpa using hn)
  let χ₁ : Fin n → Bool := fun v => decide (v = 0)
  let χ₂ : Fin n → ZMod 3 := fun v => if v = 0 then 1 else 0
  let φ₁ : CNF (Fin m₁) := CNF.tseitinFormula ends χ₁
  let φ₂ : CNF (Fin m₁ × Fin 2) := CNF.mod3TseitinFormula ends χ₂
  let raw : CNF ((Fin m₁ ⊕ (Fin m₁ × Fin 2)) ⊕ Unit) := selectorCNF φ₁ φ₂
  let m : ℕ := Fintype.card ((Fin m₁ ⊕ (Fin m₁ × Fin 2)) ⊕ Unit)
  have hm_eq : m = 3 * m₁ + 1 := by
    simp only [m, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  let e : ((Fin m₁ ⊕ (Fin m₁ × Fin 2)) ⊕ Unit) ≃ Fin m := Fintype.equivFin _
  let φ : CNF (Fin m) := raw.map fun c => c.map fun l => (e l.1, l.2)
  refine ⟨m, by omega, by omega, φ, ?_, ?_, ?_, ?_⟩
  · have hlen1 : φ₁.length ≤ n * 2 ^ 120 := by
      simpa only [Fintype.card_fin] using CNF.length_tseitinFormula_le (χ := χ₁) hdeg
    have hlen2 : φ₂.length ≤ m₁ + n * 3 ^ 120 := by
      simpa only [Fintype.card_fin] using CNF.length_mod3TseitinFormula_le (χ := χ₂) hdeg
    rw [show φ.length = φ₁.length + φ₂.length by simp [φ, raw, selectorCNF]]
    calc
      φ₁.length + φ₂.length ≤ n * 2 ^ 120 + (120 * n + n * 3 ^ 120) := by omega
      _ = (2 ^ 120 + 3 ^ 120 + 120) * n := by ring
      _ ≤ (2 ^ 120 + 3 ^ 120 + 120) * m := Nat.mul_le_mul_left _ (by omega)
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [List.length_map, List.map_map,
      show (Prod.fst ∘ fun l : Literal _ => (e l.1, l.2)) = e ∘ Prod.fst from rfl,
      ← List.map_map, List.nodup_map_iff e.injective]
    rcases List.mem_append.1 hc₀ with h1 | h2
    · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.1 h1
      have := CNF.length_le_of_mem_tseitinFormula hdeg hc₁
      exact ⟨by simp; omega, nodup_vars_selector_clause
        (Sum.inl_injective.comp Sum.inl_injective) (fun _ h => by cases h) true
        (nodup_vars_of_mem_tseitinFormula hc₁)⟩
    · obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.1 h2
      have := CNF.length_le_of_mem_mod3TseitinFormula (by omega) hdeg hc₂
      exact ⟨by simp; omega, nodup_vars_selector_clause
        (Sum.inl_injective.comp Sum.inr_injective) (fun _ h => by cases h) false
        (CNF.nodup_vars_of_mem_mod3TseitinFormula hc₂)⟩
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    cases hsel : σ (e (Sum.inr ())) with
    | false =>
      exact CNF.not_satisfiable_tseitinFormula (ends := ends) (χ := χ₁)
        (by simp [χ₁, parityOn, filter_eq'])
        (satisfiable_of_selector_eval (e := e) (inj := fun i => Sum.inl (Sum.inl i))
          (s := Sum.inr ()) (pol := true) hσ hsel fun c₁ hc₁ =>
          List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨c₁, hc₁, rfl⟩), rfl⟩)
    | true =>
      exact CNF.not_satisfiable_mod3TseitinFormula (ends := ends) (χ := χ₂)
        (by simp [χ₂])
        (satisfiable_of_selector_eval (e := e) (inj := fun i => Sum.inl (Sum.inr i))
          (s := Sum.inr ()) (pol := false) hσ hsel fun c₂ hc₂ =>
          List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨c₂, hc₂, rfl⟩), rfl⟩)
  · intro K _ d hns
    have hraw := ns_refutableInDegree_rename e hns
    have hnd : n ≤ 36000 * d := by
      by_cases h2 : (2 : K) ≠ 0
      · have hcut := Tseitin.minBalancedCut_le_two_mul_of_ns_refutableInDegree h2 hG
          (by simpa using hn) (ns_refutableInDegree_selector_left hraw)
        have hmul : (n : ℕ∞) ≤ 18000 * (2 * (d : ℕ∞)) := he.trans (by gcongr)
        have hnat : n ≤ 18000 * (2 * d) := by exact_mod_cast hmul
        omega
      · have h3 : (3 : K) ≠ 0 := fun h3z =>
          one_ne_zero (by linear_combination h3z - not_not.1 h2 : (1 : K) = 0)
        have hcut := Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree hG
          (by simpa using hn) h3 (ns_refutableInDegree_selector_right hraw)
        have hmul : (n : ℕ∞) ≤ 18000 * (d : ℕ∞) := he.trans (by gcongr)
        have hnat : n ≤ 18000 * d := by exact_mod_cast hmul
        omega
    omega

end UniversalCNF

end Cslib.Logic.PL
