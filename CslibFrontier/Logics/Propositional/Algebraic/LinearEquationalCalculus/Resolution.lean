/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus.MonotoneRight
public import CslibFrontier.Logics.Propositional.Resolution.Interpolation
import CslibFrontier.Computability.Communication.Announce
import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus.Internal
import CslibFrontier.Logics.Propositional.Resolution.SemanticDerivation

/-!
# Krajíček Theorem 6.1 — Resolution Feasible Interpolation via `SemanticDerivation`

Clause communication bounds (`CNF.sharedVars`, `CNF.ecomplexity_*_clause_le`) and general plus
monotone (`𝒜`-side and `ℬ`-side) Resolution feasible interpolation via `SemanticDerivation`
[Krajíček, Theorem 6.1][Krajicek1997].

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/

public section

open Cslib.Communication Cslib.Circuits Cslib.Logic.PL.SemanticDerivation
open Cslib.Logic.PL.LinearEquationalCalculus.Internal

namespace Cslib.Logic.PL

variable {X Y Z : Type*}

/-- The model set of a relabelled clause on `X ⊕ Y` is the left cylinder over its model set. -/
theorem CNF.setOf_eval_relabel_inl (c : Clause (X ⊕ Y)) :
    {σ : X ⊕ (Y ⊕ Z) → Bool | (c.relabel (Sum.map id Sum.inl)).eval σ = true} =
      leftCylinder {σ | c.eval σ = true} :=
  Set.ext fun _ => by simp [leftCylinder, Clause.eval_relabel]

/-- The model set of a relabelled clause on `X ⊕ Z` is the right cylinder over its model set. -/
theorem CNF.setOf_eval_relabel_inr (c : Clause (X ⊕ Z)) :
    {σ : X ⊕ (Y ⊕ Z) → Bool | (c.relabel (Sum.map id Sum.inr)).eval σ = true} =
      rightCylinder {σ | c.eval σ = true} :=
  Set.ext fun _ => by simp [rightCylinder, Clause.eval_relabel]

private theorem isSemanticRefutation_appendShared [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {φ : CNF (X ⊕ Y)} {ψ : CNF (X ⊕ Z)} {ls : List (Clause (X ⊕ (Y ⊕ Z)))}
    (h : (φ.appendShared ψ).IsProof ls) (hnil : [] ∈ ls) :
    IsSemanticRefutation (initSets ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ}))
      fun j : Fin ls.reverse.length => {σ | ls.reverse[j].eval σ = true} := by
  refine h.isSemanticRefutation (fun c hc => ?_) hnil
  simp only [CNF.appendShared, List.mem_append, CNF.relabel, List.mem_map] at hc
  rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
  · exact Or.inl ⟨_, ⟨c₀, hc₀, rfl⟩, (CNF.setOf_eval_relabel_inl c₀).symm⟩
  · exact Or.inr ⟨_, ⟨c₀, hc₀, rfl⟩, (CNF.setOf_eval_relabel_inr c₀).symm⟩

/-- Deciding `MemRight` for a clause costs at most `2` bits: Alice sends `1` bit reporting whether
`q` satisfies any `Y`-literal of `c`, and Bob announces the disjunction. -/
theorem CNF.ecomplexity_memRight_clause_le {n : ℕ} (c : Clause (Fin n ⊕ (Y ⊕ Z)))
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | c.eval σ = true})) A B ≤ 2 := by
  classical
  let P (a : (Fin n → Bool) × (Y → Bool)) : Prop := ∃ y b, (.inr (.inl y), b) ∈ c ∧ a.2 y = b
  let Q (b : (Fin n → Bool) × (Z → Bool)) : Prop :=
    (∃ i p, (.inl i, p) ∈ c ∧ b.1 i = p) ∨ ∃ z p, (.inr (.inr z), p) ∈ c ∧ b.2 z = p
  refine (Protocol.ecomplexity_le_depth (p := .alice (fun a => decide (P a))
    (.bob (fun b => decide (Q b)) (.output false) (.output true)) (.output true))
    fun a _ b _ => ?_).trans (by simp)
  have hiff : MemRight {σ | c.eval σ = true} a b ↔ P a ∨ Q b := by
    simp only [MemRight, Set.mem_ofPred_eq, Clause.eval_eq_true_iff, P, Q]
    constructor
    · rintro ⟨⟨i | (y | z), p⟩, hm, hev⟩
      · exact Or.inr (Or.inl ⟨i, p, hm, hev⟩)
      · exact Or.inl ⟨y, p, hm, hev⟩
      · exact Or.inr (Or.inr ⟨z, p, hm, hev⟩)
    · rintro (⟨y, p, hm, hev⟩ | ⟨i, p, hm, hev⟩ | ⟨z, p, hm, hev⟩) <;> exact ⟨_, hm, hev⟩
  by_cases hP : P a <;> by_cases hQ : Q b <;> simp [Decides, hiff, hP, hQ]

/-- Deciding `MemLeft` for a clause costs at most `2` bits (dual to
`ecomplexity_memRight_clause_le`, with Bob sending `1` bit for the `Z`-literals of `c`). -/
theorem CNF.ecomplexity_memLeft_clause_le {n : ℕ} (c : Clause (Fin n ⊕ (Y ⊕ Z)))
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemLeft {σ | c.eval σ = true})) A B ≤ 2 :=
  ecomplexity_memLeft_of_memRight_swap
    (D' := {σ | (c.relabel (Sum.map id Sum.swap)).eval σ = true})
    (fun u q r => by simp only [Set.mem_ofPred_eq, Clause.eval_relabel, sumElim_comp_swap])
    (CNF.ecomplexity_memRight_clause_le (c.relabel (Sum.map id Sum.swap)) B A)

/-- The finite set of shared variables occurring in a one-sided clause `c : Clause (Fin n ⊕ W)`. -/
@[expose] def CNF.sharedVars {n : ℕ} {W : Type*} (c : Clause (Fin n ⊕ W)) : Finset (Fin n) :=
  (c.filterMap fun l => match l.1 with | .inl i => some i | .inr _ => none).toFinset

/-- Searching for a differing shared variable in a clause `c : Clause (Fin n ⊕ Y)` takes at most
`⌈log₂ #(sharedVars c)⌉` bits (and `0` bits whenever `#(sharedVars c) ≤ 1`): Alice sends an
encoding of a satisfied shared literal in `c`, with no reply needed from Bob. -/
theorem CNF.ecomplexity_search_clause_le {n : ℕ} (c : Clause (Fin n ⊕ Y))
    {R : (Fin n → Bool) → (Fin n → Bool) → Fin n → Prop}
    (hR : ∀ u v i b, (.inl i, b) ∈ c → u i = b → v i ≠ b → R u v i)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Search {σ | c.eval σ = true} R) A B ≤
      Nat.clog 2 (CNF.sharedVars c).card := by
  classical
  have hshared_of : ∀ (a : (Fin n → Bool) × (Y → Bool)) (b : (Fin n → Bool) × (Z → Bool)),
      c.eval (Sum.elim a.1 a.2) = true → ¬ c.eval (Sum.elim b.1 a.2) = true →
      ∃ i, (.inl i, a.1 i) ∈ c := fun a b h1 h2 => by
    obtain ⟨⟨i | y, p⟩, hv, hev⟩ := (Clause.eval_eq_true_iff _ _).mp h1
    · obtain rfl : a.1 i = p := hev
      exact ⟨i, hv⟩
    · exact absurd ((Clause.eval_eq_true_iff _ _).mpr ⟨(.inr y, p), hv, hev⟩) h2
  by_cases hne : (CNF.sharedVars c).Nonempty
  · have : Nonempty (CNF.sharedVars c) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    let pick (a : (Fin n → Bool) × (Y → Bool)) : CNF.sharedVars c :=
      if h : ∃ i, (.inl i, a.1 i) ∈ c then
        ⟨h.choose, List.mem_toFinset.mpr (List.mem_filterMap.mpr
          ⟨(.inl h.choose, a.1 h.choose), h.choose_spec, rfl⟩)⟩
      else ⟨hne.choose, hne.choose_spec⟩
    obtain ⟨q, hqd, hqrun⟩ :=
      Protocol.exists_run_eq_left (Y := (Fin n → Bool) × (Z → Bool)) pick
    refine (Protocol.ecomplexity_le_depth (p := q.map fun x => some x.val) ?_).trans
      (by simpa [Fintype.card_coe] using hqd)
    intro a _ b _ h1 h2
    have hex := hshared_of a b h1 h2
    refine ⟨hex.choose, by simp [hqrun, pick, hex], hR a.1 b.1 _ _ hex.choose_spec rfl fun hv =>
      h2 ((Clause.eval_eq_true_iff _ _).mpr ⟨(.inl hex.choose, a.1 hex.choose),
        hex.choose_spec, hv⟩)⟩
  · refine (Protocol.ecomplexity_le_depth (p := .output none) ?_).trans (by simp)
    intro a _ b _ h1 h2
    obtain ⟨i, hv⟩ := hshared_of a b h1 h2
    exact absurd ⟨i, List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨(.inl i, a.1 i), hv, rfl⟩)⟩ hne

/-- Dual `ℬ`-side clause search (`SearchRight`): at most `⌈log₂ #(sharedVars c)⌉` bits, and `0`
bits when `#(sharedVars c) ≤ 1`. -/
theorem CNF.ecomplexity_searchRight_clause_le {n : ℕ} (c : Clause (Fin n ⊕ Z))
    {R : (Fin n → Bool) → (Fin n → Bool) → Fin n → Prop}
    (hR : ∀ u v i b, (.inl i, b) ∈ c → v i = b → u i ≠ b → R u v i)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (SearchRight {σ | c.eval σ = true} R) A B ≤
      Nat.clog 2 (CNF.sharedVars c).card :=
  (ecomplexity_swap fun _ _ _ _ _ ho => ho).trans
    (CNF.ecomplexity_search_clause_le (Y := Z) (Z := Y) c (R := fun v u i => R u v i)
      (fun v u i b hm hv hu => hR u v i b hm hv hu) B A)

/-- **Krajíček Theorem 6.1 — Resolution feasible interpolation via `SemanticDerivation.lean`**
[Krajíček, Theorem 6.1][Krajicek1997]: every Resolution refutation `ls` of `φ.appendShared ψ`
where each clause of `φ` has at most `w` shared variables yields a De Morgan circuit of size at
most `(ls.length * 2 ^ (2 * t) + 1) · 2 ^ (2 * t + 1)` with `t = max 2 ⌈log₂ w⌉` (purely linear
`O(|ls|)` when `w ≤ 1`, polynomial `O(|ls| · n ^ 4)` for arbitrary CNFs via `w = n`). -/
theorem CNF.IsProof.exists_circuit_via_semanticDerivation {n w t : ℕ} [DecidableEq Y]
    [DecidableEq Z] {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (φ.appendShared ψ).IsProof ls) (hnil : [] ∈ ls)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (ht2 : 2 ≤ t) (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Boolean.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_interpolant_of_circuit <|
    (isSemanticRefutation_appendShared h hnil).exists_circuit (t := t)
      (fun _ => (CNF.ecomplexity_memRight_clause_le _ _ _).trans (by exact_mod_cast ht2))
      (fun _ _ ⟨c, hc, hS⟩ _ => hS ▸ (CNF.ecomplexity_search_clause_le c (R := DiffersAt)
        (fun _ _ _ _ _ hu hv hEq => hv (hEq ▸ hu)) _ _).trans
        (by exact_mod_cast (Nat.clog_mono_right 2 (hw c hc)).trans htw))

/-- **Krajíček Theorem 6.1 — Monotone `𝒜`-side Resolution feasible interpolation via
`SemanticDerivation.lean`** [Krajíček, Theorem 6.1][Krajicek1997]. -/
theorem CNF.IsProof.exists_monotone_circuit_of_positive_via_semanticDerivation {n w t : ℕ}
    [DecidableEq Y] [DecidableEq Z] {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (φ.appendShared ψ).IsProof ls) (hnil : [] ∈ ls)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (ht2 : 2 ≤ t) (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_interpolant_of_circuit <|
    (isSemanticRefutation_appendShared h hnil).exists_monotone_circuit (t := t)
      (fun _ => (CNF.ecomplexity_memRight_clause_le _ _ _).trans (by exact_mod_cast ht2))
      (fun _ _ ⟨c, hc, hS⟩ _ => hS ▸ (CNF.ecomplexity_search_clause_le c (R := ExceedsAt)
        (fun _ _ i b hm hu hv => by
          obtain rfl := hpos c hc i b hm
          exact ⟨hu, Bool.eq_false_iff.mpr hv⟩) _ _).trans
        (by exact_mod_cast (Nat.clog_mono_right 2 (hw c hc)).trans htw))

/-- **Krajíček Theorem 6.1 — Monotone `ℬ`-side Resolution feasible interpolation via
`SemanticDerivation.lean`** (using Part 1 `exists_monotone_circuit_right`)
[Krajíček, Theorem 6.1][Krajicek1997]. -/
theorem CNF.IsProof.exists_monotone_circuit_of_negative_via_semanticDerivation {n w t : ℕ}
    [DecidableEq Y] [DecidableEq Z] {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (φ.appendShared ψ).IsProof ls) (hnil : [] ∈ ls)
    (hneg : ∀ c ∈ ψ, ∀ i b, (.inl i, b) ∈ c → b = false)
    (hw : ∀ c ∈ ψ, (CNF.sharedVars c).card ≤ w)
    (ht2 : 2 ≤ t) (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_interpolant_of_circuit <|
    (isSemanticRefutation_appendShared h hnil).exists_monotone_circuit_right (t := t)
      (fun _ => (CNF.ecomplexity_memLeft_clause_le _ _ _).trans (by exact_mod_cast ht2))
      (fun _ _ ⟨c, hc, hS⟩ _ => hS ▸ (CNF.ecomplexity_searchRight_clause_le c (R := ExceedsAt)
        (fun _ _ i b hm hv hu => by
          obtain rfl := hneg c hc i b hm
          exact ⟨Bool.eq_true_of_not_eq_false hu, hv⟩) _ _).trans
        (by exact_mod_cast (Nat.clog_mono_right 2 (hw c hc)).trans htw))

end Cslib.Logic.PL
