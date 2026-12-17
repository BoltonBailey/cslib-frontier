/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Logics.Propositional.CuttingPlanes.Interpolation
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Cutting planes lower bounds for clique–colouring formulas

The clique–colouring formula `Clique_{n,k}(p, q) ∧ Color_{n,r}(p, z)`
(`Cslib.Logic.PL.CNF.cliqueColoring`) is unsatisfiable for `r < k`, and its interpolants are the
Boolean functions of the edges separating the graphs with a `k`-clique from the `r`-colourable
graphs. Its clauses translate to the integer inequalities of `Cslib.Logic.PL.Clause.toIneq`. The
edge variables occur only positively in the clique clauses, so they have nonnegative coefficients
there. So Krajíček's monotone interpolation theorem for cutting planes
(`Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monotone_circuit_of_abs_coeff_le`) turns a cutting
planes refutation of the formula with `L` lines, all of whose coefficients are at most `M` in
absolute value, into a monotone circuit with at most `(L · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates
separating the two classes of graphs
(`Cslib.Logic.PL.CuttingPlanes.IsProof.exists_separates_cliqueColoring`). Here `t` is at least
`⌈log₂ (2 M k n + 1)⌉ + 1` and `⌈log₂ N⌉ (⌈log₂ (2 M N + 1)⌉ + 1)`, for `N = n.choose 2` the number
of edges. The bound of Alon and Boppana on such circuits, which gives the resolution bound
`Cslib.Logic.PL.CNF.two_pow_lt_two_mul_of_refutableInSize_cliqueColoring_of_sqrt_lt`, then bounds
`L` from below. For `n ≥ 2 ^ 40` and `⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, such as `k = ⌈√n⌉ + 1`, every cutting
planes refutation of `Clique_{n,k} ∧ Color_{n,k-1}` with all coefficients at most `M` has more than
`2 ^ ⌊⌊√⌊√n⌋⌋ / 2⌋ / 2 ^ (4 T + 2)` lines, where `T = ⌈log₂ N⌉ (⌈log₂ (2 M N + 1)⌉ + 1)`
(`Cslib.Logic.PL.CuttingPlanes.IsProof.two_pow_lt_mul_length_of_sqrt_lt`). Since `2 ^ T` is at most
`(4 (2 M N + 1)) ^ ⌈log₂ N⌉`, this is `2 ^ Ω(n^{1/4}) / M ^ O(log n)` lines
(`Cslib.Logic.PL.CuttingPlanes.IsProof.two_pow_lt_pow_mul_length_of_sqrt_lt`). The factor
`4 (4 (2 M N + 1)) ^ (4 ⌈log₂ N⌉)` is `M ^ O(log n) · 2 ^ O(log² n)`, and `2 ^ O(log² n)` is
absorbed into `2 ^ (n^{1/4} / 16)` for large `n`. This gives
[Krajíček, Corollary 7.3(2)][Krajicek1997] as stated: with `ξ = ⌈√n⌉` and `ω = ξ + 1`, at least
`2 ^ Ω(n^{1/4}) / M ^ O(log n)` inequalities, and `2 ^ Ω(n^{1/4})` for `M ≤ 2 ^ ⌊n ^ (1 / 8)⌋`
(`Cslib.Logic.PL.CuttingPlanes.IsProof.exists_two_pow_le_pow_mul_length_ceil_sqrt`). It is proved
for every `k` with `⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, which contains `ω = ⌈√n⌉ + 1`.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_separates_cliqueColoring`: monotone interpolation
  for the clique–colouring formula in cutting planes.
* `Cslib.Logic.PL.CuttingPlanes.IsProof.two_pow_lt_mul_length_of_sqrt_lt`,
  `Cslib.Logic.PL.CuttingPlanes.IsProof.two_pow_lt_pow_mul_length_of_sqrt_lt`: the lower bound for
  cutting planes refutations of the clique–colouring formula with bounded coefficients, with
  explicit constants.
* `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_two_pow_le_pow_mul_length_ceil_sqrt`,
  `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_two_pow_le_pow_mul_length`: **the lower bound for
  cutting planes refutations of the clique–colouring formula with bounded coefficients**
  [Krajíček, Corollary 7.3(2)][Krajicek1997], in the asymptotic form of the source, for the
  source's `k = ⌈√n⌉ + 1` and for every `k` in the range of the Alon–Boppana bound.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]; Theorem 6.4 and Corollary 7.3 are numbered as in the
  author's preprint.
* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
-/

public section

open Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique

namespace Cslib.Logic.PL

/-! ### The inequalities of a formula with shared variables -/

section Translation

variable {V X Y Z : Type*}

/-- The inequalities of a concatenation of formulas are those of the two formulas. -/
private theorem CNF.toIneqs_append [DecidableEq V] (φ ψ : CNF V) :
    (φ ++ ψ).toIneqs = φ.toIneqs ∪ ψ.toIneqs := by
  ext I
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases List.mem_append.1 hc with h | h
    · exact Or.inl ⟨c, h, rfl⟩
    · exact Or.inr ⟨c, h, rfl⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact ⟨c, List.mem_append_left _ hc, rfl⟩
    · exact ⟨c, List.mem_append_right _ hc, rfl⟩

/-- The inequalities of `A.appendShared B` are those of `A` and of `B`, renamed into the shared
layout `X ⊕ (Y ⊕ Z)`. -/
theorem CNF.toIneqs_appendShared [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (A : CNF (X ⊕ Y)) (B : CNF (X ⊕ Z)) :
    (A.appendShared B).toIneqs =
      Ineq.relabel (Sum.map id Sum.inl) '' A.toIneqs ∪
        Ineq.relabel (Sum.map id Sum.inr) '' B.toIneqs := by
  rw [CNF.appendShared, CNF.toIneqs_append,
    CNF.toIneqs_relabel (Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩),
    CNF.toIneqs_relabel (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩)]

/-- Every clause of `CNF.clique n k` has shared edge coefficients either all `0` or a single `1`
at one shared edge variable. -/
private theorem CNF.coeff_toIneq_clique (n k : ℕ)
    {c : Clause (Fin (edgeCount n) ⊕ Fin k × Fin n)} (hc : c ∈ CNF.clique n k) :
    (∀ i, c.toIneq.coeff (.inl i) = 0) ∨
      ∃ i₀, ∀ i, c.toIneq.coeff (.inl i) = if i = i₀ then 1 else 0 := by
  have hzero : ∀ {c : Clause (Fin (edgeCount n) ⊕ Fin k × Fin n)},
      (∀ l ∈ c, ∀ e b, l ≠ (.inl e, b)) → ∀ e, c.toIneq.coeff (.inl e) = 0 := by
    intro c hc e
    simp only [Clause.toIneq, Ineq.coeff_add, Ineq.coeff_contra, Ineq.coeff_sum, zero_add,
      sum_apply]
    refine Finset.sum_eq_zero fun ⟨v, b⟩ hl => ?_
    rcases v with e' | w
    · exact absurd rfl (hc _ (List.mem_toFinset.1 hl) e' b)
    · cases b <;> simp [Literal.toIneq]
  rcases CNF.mem_clique.1 hc with ⟨u, rfl⟩ | ⟨u, v, _, i, rfl⟩ | ⟨u, v, _, i, j, hij, rfl⟩
  · refine Or.inl (hzero fun l hl e b => ?_)
    simp only [CNF.cliqueMemberClause, List.mem_map] at hl
    rcases hl with ⟨_, _, rfl⟩
    simp
  · refine Or.inl (hzero fun l hl e b => ?_)
    simp only [CNF.cliqueDistinctClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp
  · refine Or.inr ⟨edgeEquiv n (edge hij), fun e => ?_⟩
    simp only [Clause.toIneq, Ineq.coeff_add, Ineq.coeff_contra, Ineq.coeff_sum, zero_add,
      sum_apply]
    rw [Finset.sum_eq_single (.inl (edgeEquiv n (edge hij)), true)]
    · simp only [Literal.toIneq_true, Ineq.coeff_nonneg, Finsupp.single_apply, Sum.inl.injEq]
    · intro l hl hne
      have hlm := List.mem_toFinset.1 hl
      simp only [CNF.cliqueEdgeClause, List.mem_cons, List.not_mem_nil, or_false] at hlm
      rcases hlm with rfl | rfl | rfl
      · simp [Literal.toIneq]
      · simp [Literal.toIneq]
      · exact absurd rfl hne
    · exact fun hnot => absurd (List.mem_toFinset.2 (by simp [CNF.cliqueEdgeClause])) hnot

/-- Every clause inequality of `CNF.clique n k` has nonnegative shared edge coefficients supported
on at most one shared edge variable. -/
theorem CNF.clique_toIneqs_unit_monotone (n k : ℕ) :
    (∀ E ∈ (CNF.clique n k).toIneqs, ∀ i : Fin (edgeCount n), 0 ≤ E.coeff (.inl i)) ∧
    (∀ E ∈ (CNF.clique n k).toIneqs, ∀ i₁ i₂ : Fin (edgeCount n),
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) := by
  constructor
  · rintro _ ⟨c, hc, rfl⟩ i
    rcases CNF.coeff_toIneq_clique n k hc with h0 | ⟨i₀, hi₀⟩
    · rw [h0 i]
    · rw [hi₀ i]
      split_ifs <;> omega
  · rintro _ ⟨c, hc, rfl⟩ i₁ i₂ h1 h2
    rcases CNF.coeff_toIneq_clique n k hc with h0 | ⟨i₀, hi₀⟩
    · exact absurd (h0 i₁) h1
    · rw [hi₀ i₁] at h1
      rw [hi₀ i₂] at h2
      have e1 : i₁ = i₀ := by
        by_contra hne
        simp [hne] at h1
      have e2 : i₂ = i₀ := by
        by_contra hne
        simp [hne] at h2
      exact e1.trans e2.symm

end Translation

/-! ### Every inequality of the formula has a variable -/

section NonzeroCoefficient

variable {V : Type*}

/-- A variable that occurs in a clause with one sign only has a nonzero coefficient in the
inequality of the clause. -/
private theorem Clause.coeff_toIneq_ne_zero [DecidableEq V] {c : Clause V} {v : V} {b : Bool}
    (hb : (v, b) ∈ c) (h : (v, !b) ∉ c) : c.toIneq.coeff v ≠ 0 := by
  simp only [Clause.toIneq, Ineq.coeff_add, Ineq.coeff_contra, Ineq.coeff_sum, zero_add,
    sum_apply]
  rw [Finset.sum_eq_single (v, b)]
  · cases b <;> simp [Literal.toIneq]
  · rintro ⟨w, b'⟩ hl hne
    have hl' := List.mem_toFinset.1 hl
    by_cases hw : w = v
    · subst hw
      have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
      exact absurd (hb' ▸ hl') h
    · cases b' <;> simp [Literal.toIneq, hw]
  · exact fun hn => absurd (List.mem_toFinset.2 hb) hn

variable {n k r : ℕ}

/-- The inequality of every clause of the clique formula has a variable with a nonzero
coefficient. -/
private theorem CNF.exists_coeff_toIneq_ne_zero_clique (hn : 0 < n)
    {c : Clause (Fin (edgeCount n) ⊕ Fin k × Fin n)} (hc : c ∈ CNF.clique n k) :
    ∃ w, c.toIneq.coeff w ≠ 0 := by
  rcases CNF.mem_clique.1 hc with ⟨u, rfl⟩ | ⟨u, u', -, i, rfl⟩ | ⟨u, u', -, i, j, hij, rfl⟩
  · exact ⟨_, Clause.coeff_toIneq_ne_zero (b := true) (v := .inr (u, ⟨0, hn⟩))
      (by simp [CNF.cliqueMemberClause]) (by simp [CNF.cliqueMemberClause])⟩
  · exact ⟨_, Clause.coeff_toIneq_ne_zero (b := false) (v := .inr (u, i))
      (by simp [CNF.cliqueDistinctClause]) (by simp [CNF.cliqueDistinctClause])⟩
  · exact ⟨_, Clause.coeff_toIneq_ne_zero (b := false) (v := .inr (u, i))
      (by simp [CNF.cliqueEdgeClause]) (by simp [CNF.cliqueEdgeClause])⟩

/-- The inequality of every clause of the colouring formula has a variable with a nonzero
coefficient. -/
private theorem CNF.exists_coeff_toIneq_ne_zero_coloring (hr : 0 < r)
    {c : Clause (Fin (edgeCount n) ⊕ Fin n × Fin r)} (hc : c ∈ CNF.coloring n r) :
    ∃ w, c.toIneq.coeff w ≠ 0 := by
  rcases CNF.mem_coloring.1 hc with ⟨i, rfl⟩ | ⟨i, a, b, -, rfl⟩ | ⟨a, i, j, hij, rfl⟩
  · exact ⟨_, Clause.coeff_toIneq_ne_zero (b := true) (v := .inr (i, ⟨0, hr⟩))
      (by simp [CNF.colorVertexClause]) (by simp [CNF.colorVertexClause])⟩
  · exact ⟨_, Clause.coeff_toIneq_ne_zero (b := false) (v := .inr (i, a))
      (by simp [CNF.colorUniqueClause]) (by simp [CNF.colorUniqueClause])⟩
  · exact ⟨_, Clause.coeff_toIneq_ne_zero (b := false) (v := .inr (i, a))
      (by simp [CNF.colorEdgeClause]) (by simp [CNF.colorEdgeClause])⟩

/-- For `0 < n` and `0 < r`, every inequality of the clique–colouring formula has a variable with
a nonzero coefficient. -/
private theorem CNF.exists_coeff_ne_zero_cliqueColoring (hn : 0 < n) (hr : 0 < r)
    {I : Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))}
    (hI : I ∈ (CNF.cliqueColoring n k r).toIneqs) : ∃ w, I.coeff w ≠ 0 := by
  rw [CNF.cliqueColoring, CNF.toIneqs_appendShared] at hI
  rcases hI with ⟨_, ⟨c, hc, rfl⟩, rfl⟩ | ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  · obtain ⟨w, hw⟩ := CNF.exists_coeff_toIneq_ne_zero_clique hn hc
    exact ⟨Sum.map id Sum.inl w, by
      rwa [Ineq.coeff_relabel_apply (Sum.map_injective.2 ⟨Function.injective_id,
        Sum.inl_injective⟩)]⟩
  · obtain ⟨w, hw⟩ := CNF.exists_coeff_toIneq_ne_zero_coloring hr hc
    exact ⟨Sum.map id Sum.inr w, by
      rwa [Ineq.coeff_relabel_apply (Sum.map_injective.2 ⟨Function.injective_id,
        Sum.inr_injective⟩)]⟩

end NonzeroCoefficient

/-! ### Monotone interpolation for the clique–colouring formula -/

namespace CuttingPlanes

variable {n k r : ℕ}

/-- **Monotone interpolation for the clique–colouring formula in cutting planes**
[Krajíček, Theorem 6.4][Krajicek1997]. A cutting planes refutation of the clique–colouring formula
with `L` lines and all coefficients at most `M` in absolute value gives a monotone circuit with at
most `(L · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates separating the graphs with a `k`-clique from the
`r`-colourable graphs, for `t` at least `⌈log₂ (2 M k n + 1)⌉ + 1` and
`⌈log₂ N⌉ (⌈log₂ (2 M N + 1)⌉ + 1)`, where `N = n.choose 2` is the number of edges. -/
theorem IsProof.exists_separates_cliqueColoring
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)))} {M t : ℕ}
    (h : IsProof (CNF.cliqueColoring n k r).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * (k * n) + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * M * edgeCount n + 1) + 1) ≤ t) :
    ∃ C : Circuit Monotone.signature (edgeCount n) 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
        Separates k r fun x => C.eval Monotone.interpretation x 0 := by
  rw [CNF.cliqueColoring, CNF.toIneqs_appendShared] at h
  obtain ⟨C, hsize, hU, hV⟩ := h.exists_monotone_circuit_of_abs_coeff_le hc
    (CNF.clique_toIneqs_unit_monotone n k).1 hM
    (by simpa only [Fintype.card_prod, Fintype.card_fin] using ht₂) ht₃
  refine ⟨C, hsize, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq⟩ := (CNF.exists_eval_clique_iff x).2 hx
    exact hU x q fun E hE => (CNF.holds_toIneqs_iff _ _).2 hq E hE
  · obtain ⟨z, hz⟩ := (CNF.exists_eval_coloring_iff x).2 hx
    exact hV x z fun E hE => (CNF.holds_toIneqs_iff _ _).2 hz E hE

/-! ### The coefficient bound is positive -/

/-- A cutting planes proof from inequalities that each have a nonzero coefficient, all of whose
lines have only zero coefficients, is empty: the first line is a hypothesis or a box axiom. -/
private theorem IsProof.eq_nil_of_coeff_eq_zero {V : Type*} {Γ : Set (Ineq V)}
    (hΓ : ∀ I ∈ Γ, ∃ w, I.coeff w ≠ 0) {ls : List (Ineq V)} (h : IsProof Γ ls) :
    (∀ I ∈ ls, ∀ w, I.coeff w = 0) → ls = [] := by
  induction h with
  | nil => exact fun _ => rfl
  | hyp _ hI _ =>
    exact fun h0 => absurd (h0 _ List.mem_cons_self _) (hΓ _ hI).choose_spec
  | nonneg _ v _ => exact fun h0 => by simpa using h0 _ List.mem_cons_self v
  | leOne _ v _ => exact fun h0 => by simpa using h0 _ List.mem_cons_self v
  | add _ hI _ ih =>
    exact fun h0 => by
      simp [ih fun K hK => h0 K (List.mem_cons_of_mem _ hK)] at hI
  | smul _ _ _ hI ih =>
    exact fun h0 => by
      simp [ih fun K hK => h0 K (List.mem_cons_of_mem _ hK)] at hI
  | div _ _ _ _ hI ih =>
    exact fun h0 => by
      simp [ih fun K hK => h0 K (List.mem_cons_of_mem _ hK)] at hI

/-- A cutting planes refutation of the clique–colouring formula, for `0 < n` and `0 < r`, has a
line with a nonzero coefficient, so its coefficients are not all bounded by `0`. -/
private theorem IsProof.one_le_of_cliqueColoring (hn : 0 < n) (hr : 0 < r)
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)))} {M : ℕ}
    (h : IsProof (CNF.cliqueColoring n k r).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M) : 1 ≤ M := by
  by_contra hM1
  have h0 : ∀ I ∈ ls, ∀ w, I.coeff w = 0 := fun I hI w => by
    have := hM I hI w
    rwa [show M = 0 by omega, Nat.cast_zero, abs_nonpos_iff] at this
  have hls := h.eq_nil_of_coeff_eq_zero
    (fun _ hI => CNF.exists_coeff_ne_zero_cliqueColoring hn hr hI) h0
  simp [hls] at hc

/-! ### The lower bound -/

/-- With `n ≥ 2 ^ 40` and `⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, every clique has fewer than `n.choose 2 / n`
vertices to pair with, so `k n` is at most the number of edges. -/
private theorem mul_le_edgeCount (hn : 2 ^ 40 ≤ n) (hk' : k ≤ n.sqrt + 2) :
    k * n ≤ edgeCount n := by
  rw [edgeCount_eq_choose, Nat.choose_two_right]
  have hs : 2 ^ 20 ≤ n.sqrt := Nat.le_sqrt.2 (le_trans (by norm_num) hn)
  have hss : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
  have h2 : 2 * n.sqrt + 5 ≤ n.sqrt * n.sqrt := by
    nlinarith [Nat.mul_le_mul_right n.sqrt hs]
  have h3 : 2 * k ≤ n - 1 := by omega
  refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
  calc k * n * 2 = n * (2 * k) := by ring
    _ ≤ n * (n - 1) := Nat.mul_le_mul_left n h3

/-- The arithmetic of the size bound: `(L P + 1) (2 P) ≤ 4 P² L` for `L, P ≥ 1`. -/
private theorem size_bound_le {L P : ℕ} (hL : 1 ≤ L) (hP : 1 ≤ P) :
    (L * P + 1) * (P * 2) ≤ 4 * (P * P) * L := by
  have h : 1 ≤ L * P := Nat.mul_pos hL hP
  nlinarith [Nat.mul_le_mul_right P h]

/-- **Lower bound for cutting planes refutations of the clique–colouring formula, with explicit
constants** [Krajíček, Corollary 7.3(2)][Krajicek1997]. For `n ≥ 2 ^ 40` and
`⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, every cutting planes refutation of `Clique_{n,k} ∧ Color_{n,k-1}` with `L`
lines, all of whose coefficients are at most `M` in absolute value, satisfies
`2 ^ ⌊⌊√⌊√n⌋⌋ / 2⌋ < 2 ^ (4 T + 2) · L`, where `T = ⌈log₂ N⌉ (⌈log₂ (2 M N + 1)⌉ + 1)` and
`N = n.choose 2`. -/
theorem IsProof.two_pow_lt_mul_length_of_sqrt_lt
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))))} {M : ℕ}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    (h : IsProof (CNF.cliqueColoring n k (k - 1)).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M) :
    2 ^ (n.sqrt.sqrt / 2) <
      2 ^ (4 * (Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * M * edgeCount n + 1) + 1)) + 2) *
        ls.length := by
  have hkn : k * n ≤ edgeCount n := mul_le_edgeCount hn hk'
  have hN2 : 1 < edgeCount n := by
    have hn1 : 1 < n := lt_of_lt_of_le (by norm_num) hn
    have hk1 : 1 ≤ k := by omega
    have : n ≤ k * n := Nat.le_mul_of_pos_left n hk1
    omega
  have hclog : 1 ≤ Nat.clog 2 (edgeCount n) := Nat.clog_pos (by norm_num) hN2
  have ht₂ : Nat.clog 2 (2 * M * (k * n) + 1) + 1 ≤
      Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * M * edgeCount n + 1) + 1) := by
    have h1 : Nat.clog 2 (2 * M * (k * n) + 1) ≤ Nat.clog 2 (2 * M * edgeCount n + 1) :=
      Nat.clog_mono_right 2 (by have := Nat.mul_le_mul_left (2 * M) hkn; omega)
    have h2 := Nat.mul_le_mul_right (Nat.clog 2 (2 * M * edgeCount n + 1) + 1) hclog
    omega
  obtain ⟨C, hsize, hC⟩ := h.exists_separates_cliqueColoring hc hM ht₂ le_rfl
  have hlow := Monotone.two_pow_lt_size_of_separates_sqrt hn hk hk' hC
  have hL : 1 ≤ ls.length := List.length_pos_of_mem hc
  generalize Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * M * edgeCount n + 1) + 1) = T at hsize ⊢
  calc 2 ^ (n.sqrt.sqrt / 2) < C.size := hlow
    _ ≤ (ls.length * 2 ^ (2 * T) + 1) * 2 ^ (2 * T + 1) := hsize
    _ = (ls.length * 2 ^ (2 * T) + 1) * (2 ^ (2 * T) * 2) := by rw [pow_succ]
    _ ≤ 4 * (2 ^ (2 * T) * 2 ^ (2 * T)) * ls.length := size_bound_le hL Nat.one_le_two_pow
    _ = 2 ^ (4 * T + 2) * ls.length := by ring

/-- **The same lower bound, with the cost of the coefficients as a power.** Under the hypotheses of
`CuttingPlanes.IsProof.two_pow_lt_mul_length_of_sqrt_lt`,
`2 ^ ⌊⌊√⌊√n⌋⌋ / 2⌋ < 4 · (4 (2 M N + 1)) ^ (4 ⌈log₂ N⌉) · L`, where `N = n.choose 2`. As
`⌈log₂ N⌉` is of order `log n`, this is `L > 2 ^ Ω(n^{1/4}) / M ^ O(log n)`. -/
theorem IsProof.two_pow_lt_pow_mul_length_of_sqrt_lt
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))))} {M : ℕ}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    (h : IsProof (CNF.cliqueColoring n k (k - 1)).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M) :
    2 ^ (n.sqrt.sqrt / 2) <
      4 * (4 * (2 * M * edgeCount n + 1)) ^ (4 * Nat.clog 2 (edgeCount n)) * ls.length := by
  refine (h.two_pow_lt_mul_length_of_sqrt_lt hn hk hk' hc hM).trans_le
    (Nat.mul_le_mul_right _ ?_)
  have hbase : 2 ^ (Nat.clog 2 (2 * M * edgeCount n + 1) + 1) ≤ 4 * (2 * M * edgeCount n + 1) := by
    have := Nat.pow_clog_le_mul Nat.one_lt_two (Nat.add_one_ne_zero (2 * M * edgeCount n))
    rw [pow_succ]
    omega
  calc 2 ^ (4 * (Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * M * edgeCount n + 1) + 1)) + 2)
      = 4 * (2 ^ (Nat.clog 2 (2 * M * edgeCount n + 1) + 1)) ^ (4 * Nat.clog 2 (edgeCount n)) := by
        ring
    _ ≤ 4 * (4 * (2 * M * edgeCount n + 1)) ^ (4 * Nat.clog 2 (edgeCount n)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)

/-! ### The asymptotic form -/

/-- `4 (16 (4 L + 6) ^ 2 + 2) ≤ 2 ^ L` for `L ≥ 20`. -/
private theorem four_mul_poly_le_two_pow {L : ℕ} (hL : 20 ≤ L) :
    4 * (16 * (4 * L + 6) ^ 2 + 2) ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ 2 L]; nlinarith [Nat.mul_le_mul hL hL]

/-- `4096 L + 3648 ≤ 2 ^ L` for `L ≥ 17`. -/
private theorem linear_le_two_pow {L : ℕ} (hL : 17 ≤ L) : 4096 * L + 3648 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ 2 L]; omega

/-- Taking a square root at most halves the binary logarithm. -/
private theorem log_lt_two_mul_log_sqrt_add_two (m : ℕ) :
    Nat.log 2 m < 2 * Nat.log 2 m.sqrt + 2 := by
  have : m < (m.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' m
  nat_log

/-- The polylogarithmic factors are below `2 ^ (a / 2 - a / 16)` for `a ≥ 2 ^ 20`. -/
private theorem poly_log_add_div_le {a : ℕ} (ha : 2 ^ 20 ≤ a) :
    16 * (4 * Nat.log 2 a + 6) ^ 2 + 2 + a / 16 ≤ a / 2 := by
  have hL : 20 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by norm_num) ha
  have h1 := four_mul_poly_le_two_pow hL
  have h2 : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
  omega

/-- The factor `4 (4 (2 M N + 1)) ^ (4 ⌈log₂ N⌉)` of the explicit bound, for `N = n.choose 2`, is at
most `M ^ (16 log₂ n)` times `2 ^ (16 (log₂ n + 3) ^ 2 + 2)`. -/
private theorem four_mul_pow_le {n M E : ℕ} (hE : E = n.choose 2) (hn : 2 ≤ n) (hM : 1 ≤ M) :
    4 * (4 * (2 * M * E + 1)) ^ (4 * Nat.clog 2 E) ≤
      M ^ (16 * Nat.log 2 n) * 2 ^ (16 * (Nat.log 2 n + 3) ^ 2 + 2) := by
  have hlog1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have hE1 : 1 ≤ E := hE ▸ Nat.choose_pos hn
  have hEn : E ≤ n ^ 2 := hE ▸ Nat.choose_le_pow n 2
  have hcE : Nat.clog 2 E ≤ 2 * (Nat.log 2 n + 1) := by nat_log
  have h4 : 4 * (2 * M * E + 1) ≤ M * (12 * E) := by
    have : 1 ≤ M * E := Nat.mul_pos hM hE1
    nlinarith
  have hA : (4 * (2 * M * E + 1)) ^ (4 * Nat.clog 2 E) ≤
      M ^ (16 * Nat.log 2 n) * (12 * E) ^ (4 * Nat.clog 2 E) :=
    calc (4 * (2 * M * E + 1)) ^ (4 * Nat.clog 2 E) ≤ (M * (12 * E)) ^ (4 * Nat.clog 2 E) :=
          Nat.pow_le_pow_left h4 _
      _ = M ^ (4 * Nat.clog 2 E) * (12 * E) ^ (4 * Nat.clog 2 E) := mul_pow _ _ _
      _ ≤ M ^ (16 * Nat.log 2 n) * (12 * E) ^ (4 * Nat.clog 2 E) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM (by omega))
  have hB : (12 * E) ^ (4 * Nat.clog 2 E) ≤ 2 ^ (16 * (Nat.log 2 n + 3) ^ 2) := by
    have : (4 + (Nat.log 2 n + 1) * 2) * (4 * Nat.clog 2 E) ≤
        16 * (Nat.log 2 n + 3) ^ 2 := by nlinarith
    nat_log
  refine (Nat.mul_le_mul_left 4 (hA.trans (Nat.mul_le_mul_left _ hB))).trans ?_
  rw [← mul_assoc, mul_comm 4, mul_assoc]
  exact Nat.mul_le_mul_left _ (by nat_log)

/-- **Absorbing the logarithmic factors.** For `n ≥ 2 ^ 80` and `M ≥ 1`, the factor of the explicit
bound times `2 ^ (⌊n ^ (1 / 4)⌋ / 16)` is at most `M ^ (16 log₂ n) · 2 ^ (⌊n ^ (1 / 4)⌋ / 2)`. -/
private theorem four_mul_pow_mul_le {n M E : ℕ} (hE : E = n.choose 2) (hn : 2 ^ 80 ≤ n)
    (hM : 1 ≤ M) :
    4 * (4 * (2 * M * E + 1)) ^ (4 * Nat.clog 2 E) * 2 ^ (n.sqrt.sqrt / 16) ≤
      M ^ (16 * Nat.log 2 n) * 2 ^ (n.sqrt.sqrt / 2) := by
  have hs : 2 ^ 40 ≤ n.sqrt := Nat.le_sqrt.2 (le_trans (by norm_num) hn)
  have ha : 2 ^ 20 ≤ n.sqrt.sqrt := Nat.le_sqrt.2 (le_trans (by norm_num) hs)
  have hlogn := log_lt_two_mul_log_sqrt_add_two n
  have hlogs := log_lt_two_mul_log_sqrt_add_two n.sqrt
  have hkey := poly_log_add_div_le ha
  have hsq : 16 * (Nat.log 2 n + 3) ^ 2 ≤ 16 * (4 * Nat.log 2 n.sqrt.sqrt + 6) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  calc 4 * (4 * (2 * M * E + 1)) ^ (4 * Nat.clog 2 E) * 2 ^ (n.sqrt.sqrt / 16)
      ≤ M ^ (16 * Nat.log 2 n) * 2 ^ (16 * (Nat.log 2 n + 3) ^ 2 + 2) * 2 ^ (n.sqrt.sqrt / 16) :=
        Nat.mul_le_mul_right _ (four_mul_pow_le hE (by omega) hM)
    _ = M ^ (16 * Nat.log 2 n) *
          2 ^ (16 * (Nat.log 2 n + 3) ^ 2 + 2 + n.sqrt.sqrt / 16) := by
        rw [mul_assoc, ← pow_add]
    _ ≤ M ^ (16 * Nat.log 2 n) * 2 ^ (n.sqrt.sqrt / 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- For `n ≥ 2 ^ 136` and `M ≤ 2 ^ ⌊n ^ (1 / 8)⌋`, `M ^ (16 log₂ n)` is at most the difference of
`2 ^ (⌊n ^ (1 / 4)⌋ / 16)` and `2 ^ (⌊n ^ (1 / 4)⌋ / 32)` in the exponent. -/
private theorem pow_mul_two_pow_div_le {n M : ℕ} (hn : 2 ^ 136 ≤ n)
    (hM : M ≤ 2 ^ n.sqrt.sqrt.sqrt) :
    M ^ (16 * Nat.log 2 n) * 2 ^ (n.sqrt.sqrt / 32) ≤ 2 ^ (n.sqrt.sqrt / 16) := by
  have hs : 2 ^ 68 ≤ n.sqrt := Nat.le_sqrt.2 (le_trans (by norm_num) hn)
  have ha : 2 ^ 34 ≤ n.sqrt.sqrt := Nat.le_sqrt.2 (le_trans (by norm_num) hs)
  have hb : 2 ^ 17 ≤ n.sqrt.sqrt.sqrt := Nat.le_sqrt.2 (le_trans (by norm_num) ha)
  have hlogn := log_lt_two_mul_log_sqrt_add_two n
  have hlogs := log_lt_two_mul_log_sqrt_add_two n.sqrt
  have hloga := log_lt_two_mul_log_sqrt_add_two n.sqrt.sqrt
  have hL : 17 ≤ Nat.log 2 n.sqrt.sqrt.sqrt := Nat.le_log_of_pow_le (by norm_num) hb
  have hpoly := linear_le_two_pow hL
  have hpow : 2 ^ Nat.log 2 n.sqrt.sqrt.sqrt ≤ n.sqrt.sqrt.sqrt := Nat.pow_log_le_self 2 (by omega)
  have hlin : 512 * Nat.log 2 n + 64 ≤ n.sqrt.sqrt.sqrt := by omega
  have hmul : n.sqrt.sqrt.sqrt * (512 * Nat.log 2 n + 64) ≤ n.sqrt.sqrt :=
    (Nat.mul_le_mul_left _ hlin).trans (Nat.sqrt_le _)
  have hexp : 512 * (n.sqrt.sqrt.sqrt * Nat.log 2 n) + 64 ≤ n.sqrt.sqrt := by
    have : n.sqrt.sqrt.sqrt * (512 * Nat.log 2 n + 64) =
        512 * (n.sqrt.sqrt.sqrt * Nat.log 2 n) + 64 * n.sqrt.sqrt.sqrt := by ring
    omega
  have : n.sqrt.sqrt.sqrt * (16 * Nat.log 2 n) = 16 * (n.sqrt.sqrt.sqrt * Nat.log 2 n) := by ring
  nat_log

/-- The explicit bound, with the factor `M ^ (16 log₂ n)` for the coefficients. -/
private theorem two_pow_div_sixteen_le {n k M : ℕ}
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))))}
    (hn : 2 ^ 80 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2) (hM : 1 ≤ M)
    (h : IsProof (CNF.cliqueColoring n k (k - 1)).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hMls : ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M) :
    2 ^ (n.sqrt.sqrt / 16) ≤ M ^ (16 * Nat.log 2 n) * ls.length := by
  have h1 := h.two_pow_lt_pow_mul_length_of_sqrt_lt (le_trans (by norm_num) hn) hk hk' hc hMls
  have h2 := four_mul_pow_mul_le (edgeCount_eq_choose n) hn hM
  have hP : 0 < M ^ (16 * Nat.log 2 n) := Nat.pow_pos hM
  refine Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (a := 4 * (4 * (2 * M * edgeCount n + 1)) ^
    (4 * Nat.clog 2 (edgeCount n))) ?_)
  calc 4 * (4 * (2 * M * edgeCount n + 1)) ^ (4 * Nat.clog 2 (edgeCount n)) *
        2 ^ (n.sqrt.sqrt / 16) ≤ M ^ (16 * Nat.log 2 n) * 2 ^ (n.sqrt.sqrt / 2) := h2
    _ < M ^ (16 * Nat.log 2 n) * (4 * (4 * (2 * M * edgeCount n + 1)) ^
          (4 * Nat.clog 2 (edgeCount n)) * ls.length) := Nat.mul_lt_mul_of_pos_left h1 hP
    _ = 4 * (4 * (2 * M * edgeCount n + 1)) ^ (4 * Nat.clog 2 (edgeCount n)) *
        (M ^ (16 * Nat.log 2 n) * ls.length) := by ring

/-- **Lower bound for cutting planes refutations of the clique–colouring formula, asymptotic form**
[Krajíček, Corollary 7.3(2)][Krajicek1997]. There are `c > 0` and `n₀` such that for all `n ≥ n₀`
and every `k` with `⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, every cutting planes refutation `ls` of
`Clique_{n,k} ∧ Color_{n,k-1}` all of whose coefficients are at most `M` in absolute value
satisfies:

* `2 ^ (⌊n ^ (1 / 4)⌋ / c) ≤ M ^ (c log₂ n) · |ls|`, that is, `ls` has at least
  `2 ^ Ω(n^{1/4}) / M ^ O(log n)` inequalities (`M ≥ 1` always holds, since a line of the formula
  or a box axiom has a nonzero coefficient);
* if `M ≤ 2 ^ ⌊n ^ (1 / 8)⌋`, then `2 ^ (⌊n ^ (1 / 4)⌋ / c) ≤ |ls|`, so `ls` has at least
  `2 ^ Ω(n^{1/4})` inequalities. -/
theorem IsProof.exists_two_pow_le_pow_mul_length :
    ∃ c n₀ : ℕ, 0 < c ∧ ∀ n, n₀ ≤ n → ∀ k, n.sqrt < k → k ≤ n.sqrt + 2 →
      ∀ {M : ℕ} {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))))},
        IsProof (CNF.cliqueColoring n k (k - 1)).toIneqs ls → Ineq.contra ∈ ls →
        (∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M) →
          2 ^ (n.sqrt.sqrt / c) ≤ M ^ (c * Nat.log 2 n) * ls.length ∧
          (M ≤ 2 ^ n.sqrt.sqrt.sqrt → 2 ^ (n.sqrt.sqrt / c) ≤ ls.length) := by
  refine ⟨32, 2 ^ 136, by norm_num, ?_⟩
  intro n hn k hk hk' M ls h hc hMls
  have hn80 : 2 ^ 80 ≤ n := le_trans (by norm_num) hn
  have hs : 1 ≤ n.sqrt := Nat.le_sqrt.2 (le_trans (by norm_num) hn80)
  have hM : 1 ≤ M := h.one_le_of_cliqueColoring (by omega) (by omega) hc hMls
  refine ⟨?_, fun hM2 => ?_⟩
  · calc 2 ^ (n.sqrt.sqrt / 32) ≤ 2 ^ (n.sqrt.sqrt / 16) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ M ^ (16 * Nat.log 2 n) * ls.length := two_pow_div_sixteen_le hn80 hk hk' hM h hc hMls
      _ ≤ M ^ (32 * Nat.log 2 n) * ls.length :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM (by omega))
  · have h1 := two_pow_div_sixteen_le hn80 hk hk' hM h hc hMls
    have h2 := pow_mul_two_pow_div_le hn hM2
    have hP : 0 < M ^ (16 * Nat.log 2 n) := Nat.pow_pos hM
    refine Nat.le_of_mul_le_mul_left (c := M ^ (16 * Nat.log 2 n)) ?_ hP
    exact h2.trans h1

/-- `⌈√n⌉ + 1` is in the range of the bound: `⌊√n⌋ < ⌈√n⌉ + 1 ≤ ⌊√n⌋ + 2`. -/
private theorem ceil_sqrt_succ_mem (n : ℕ) :
    n.sqrt < ⌈Real.sqrt n⌉₊ + 1 ∧ ⌈Real.sqrt n⌉₊ + 1 ≤ n.sqrt + 2 := by
  have h1 : ⌊Real.sqrt n⌋₊ = n.sqrt := Real.nat_floor_real_sqrt_eq_nat_sqrt
  have h2 : ⌊Real.sqrt n⌋₊ ≤ ⌈Real.sqrt n⌉₊ := Nat.floor_le_ceil _
  have h3 : ⌈Real.sqrt n⌉₊ ≤ ⌊Real.sqrt n⌋₊ + 1 := Nat.ceil_le_floor_add_one _
  omega

/-- **Cutting planes lower bound for the clique–colouring formula**
[Krajíček, Corollary 7.3(2)][Krajicek1997]. There are `c > 0` and `n₀` such that for all `n ≥ n₀`,
with `ξ = ⌈√n⌉` and `ω = ξ + 1`, every cutting planes refutation `ls` of
`Clique_{n,ω} ∧ Color_{n,ξ}` all of whose coefficients are at most `M` in absolute value satisfies
`2 ^ (⌊n ^ (1 / 4)⌋ / c) ≤ M ^ (c log₂ n) · |ls|`, so it has at least
`2 ^ Ω(n^{1/4}) / M ^ O(log n)` inequalities, and `2 ^ (⌊n ^ (1 / 4)⌋ / c) ≤ |ls|` for
`M ≤ 2 ^ ⌊n ^ (1 / 8)⌋`, so `2 ^ Ω(n^{1/4})` inequalities. -/
theorem IsProof.exists_two_pow_le_pow_mul_length_ceil_sqrt :
    ∃ c n₀ : ℕ, 0 < c ∧ ∀ n, n₀ ≤ n → ∀ {M : ℕ}
      {ls : List (Ineq (Fin (edgeCount n) ⊕
        (Fin (⌈Real.sqrt n⌉₊ + 1) × Fin n ⊕ Fin n × Fin ⌈Real.sqrt n⌉₊)))},
        IsProof (CNF.cliqueColoring n (⌈Real.sqrt n⌉₊ + 1) ⌈Real.sqrt n⌉₊).toIneqs ls →
        Ineq.contra ∈ ls → (∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M) →
          2 ^ (n.sqrt.sqrt / c) ≤ M ^ (c * Nat.log 2 n) * ls.length ∧
          (M ≤ 2 ^ n.sqrt.sqrt.sqrt → 2 ^ (n.sqrt.sqrt / c) ≤ ls.length) := by
  obtain ⟨c, n₀, hc, h⟩ := IsProof.exists_two_pow_le_pow_mul_length
  refine ⟨c, n₀, hc, ?_⟩
  intro n hn M ls hp hcon hMls
  exact h n hn (⌈Real.sqrt n⌉₊ + 1) (ceil_sqrt_succ_mem n).1 (ceil_sqrt_succ_mem n).2 hp hcon hMls

end CuttingPlanes

end Cslib.Logic.PL
