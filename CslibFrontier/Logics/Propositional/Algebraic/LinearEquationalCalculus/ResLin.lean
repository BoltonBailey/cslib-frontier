/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus.BoundedWeight
public import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus.Resolution
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus.Internal

/-!
# Bounded Multi-Variable Width `Res(lin_R)` Feasible Interpolation and Clique–Coloring Lower Bounds

General and monotone (`𝒜`-side and `ℬ`-side) feasible interpolation for bounded multi-variable width
`Res(lin_R)` (`ZMod p`, `ℤ`, `ℚ`), non-vacuous zero-multi-variable compilation of Resolution proofs,
and unconditional exponential `2 ^ Ω(n^{1/4})` `CNF.cliqueColoring` lower bounds
[AlonBoppana1987; Krajicek1997].

## References

* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/

public section

open Finset Cslib Cslib.Communication Cslib.Circuits Cslib.Circuits.Clique
open Cslib.BitString.Graph Cslib.Logic.PL.SemanticDerivation
open Cslib.Logic.PL.LinearEquationalCalculus.Internal

namespace Cslib.Logic.PL

namespace ResLin

/-! ### General and monotone feasible interpolation for bounded multi-variable width `Res(lin_R)` -/

private theorem linClause_mem_bound_le {e : ℕ∞} {k d c t : ℕ}
    (he : e ≤ k * c + 2) (hk : k ≤ d) (ht : d * c + 2 ≤ t) : e ≤ t :=
  he.trans <| by exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right c hk) 2).trans ht

private theorem exists_monotone_circuit_of_semRef {n k w t : ℕ} {Y Z : Type*}
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)} {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ})) D)
    (hmem : ∀ j, Protocol.ecomplexity (Decides (MemRight (D j)))
      (Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ}))
      (Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ})) ≤ t)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w) (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 :=
  cnf_exists_interpolant_of_circuit <| hD.exists_monotone_circuit (t := t) hmem
    fun _ _ ⟨c, hc, hS⟩ _ => hS ▸ (CNF.ecomplexity_search_clause_le c (R := ExceedsAt)
      (fun _ _ i b hm hu hv => by
        obtain rfl := hpos c hc i b hm
        exact ⟨hu, Bool.eq_false_iff.mpr hv⟩) _ _).trans
      (by exact_mod_cast (Nat.clog_mono_right 2 (hw c hc)).trans htw)

/-- **General feasible interpolation for bounded multi-variable width `Res(lin_R)` over a finite
ring `R`** [Krajíček][Krajicek1997]: every `s`-line `ResLin.IsProof` refutation of
`φ.appendShared ψ` with at most `d` multi-variable equations (`2 ≤ e.coeff.support.card`) per line
yields a De Morgan circuit of size at most `(s · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)`. -/
theorem IsProof.exists_circuit_of_fintype {n d w t : ℕ} {Y Z R : Type*}
    [DecidableEq Y] [DecidableEq Z] [Finite Y] [Finite Z]
    [CommRing R] [DecidableEq R] [Nontrivial R] [Fintype R]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)} {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) R)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls) (hbot : (∅ : LinClause _ R) ∈ ls)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht₂ : d * Nat.clog 2 (Fintype.card R) + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Boolean.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_interpolant_of_circuit <|
    (h.isSemanticRefutation hbot).exists_circuit (t := t)
      (fun j => linClause_mem_bound_le (ecomplexity_memRight_linClause_le _ _ _)
        (hd _ (List.mem_reverse.1 (List.getElem_mem j.isLt))) ht₂)
      (fun _ _ ⟨c, hc, hS⟩ _ => hS ▸ (CNF.ecomplexity_search_clause_le c (R := DiffersAt)
        (fun _ _ _ _ _ hu hv hEq => hv (hEq ▸ hu)) _ _).trans
        (by exact_mod_cast (Nat.clog_mono_right 2 (hw c hc)).trans htw))

/-- **Monotone `𝒜`-side feasible interpolation for bounded multi-variable width `Res(lin_R)` over
a finite ring `R`** (e.g., `ZMod p`, `p ≥ 2`). -/
theorem IsProof.exists_monotone_circuit_of_fintype {n d w t : ℕ} {Y Z R : Type*}
    [DecidableEq Y] [DecidableEq Z] [Finite Y] [Finite Z]
    [CommRing R] [DecidableEq R] [Nontrivial R] [Fintype R]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)} {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) R)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls) (hbot : (∅ : LinClause _ R) ∈ ls)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht₂ : d * Nat.clog 2 (Fintype.card R) + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using exists_monotone_circuit_of_semRef
    (h.isSemanticRefutation hbot)
    (fun j => linClause_mem_bound_le (ecomplexity_memRight_linClause_le _ _ _)
      (hd _ (List.mem_reverse.1 (List.getElem_mem j.isLt))) ht₂) hpos hw htw

/-- **Monotone `ℬ`-side feasible interpolation for bounded multi-variable width `Res(lin_R)` over
a finite ring `R`** (shared variables negative-only in `ψ`, using Part 1
`exists_monotone_circuit_right`). -/
theorem IsProof.exists_monotone_circuit_right_of_fintype {n d w t : ℕ} {Y Z R : Type*}
    [DecidableEq Y] [DecidableEq Z] [Finite Y] [Finite Z]
    [CommRing R] [DecidableEq R] [Nontrivial R] [Fintype R]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)} {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) R)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls) (hbot : (∅ : LinClause _ R) ∈ ls)
    (hneg : ∀ c ∈ ψ, ∀ i b, (.inl i, b) ∈ c → b = false)
    (hw : ∀ c ∈ ψ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht₁ : d * Nat.clog 2 (Fintype.card R) + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_interpolant_of_circuit <|
    (h.isSemanticRefutation hbot).exists_monotone_circuit_right (t := t)
      (fun j => linClause_mem_bound_le (ecomplexity_memLeft_linClause_le _ _ _)
        (hd _ (List.mem_reverse.1 (List.getElem_mem j.isLt))) ht₁)
      (fun _ _ ⟨c, hc, hS⟩ _ => hS ▸ (CNF.ecomplexity_searchRight_clause_le c (R := ExceedsAt)
        (fun _ _ i b hm hv hu => by
          obtain rfl := hneg c hc i b hm
          exact ⟨Bool.eq_true_of_not_eq_false hu, hv⟩) _ _).trans
        (by exact_mod_cast (Nat.clog_mono_right 2 (hw c hc)).trans htw))

/-- **Monotone `𝒜`-side feasible interpolation for bounded multi-variable width
`Res(lin_{ZMod p})`** (`NeZero p`, `2 ≤ p`). -/
theorem IsProof.exists_monotone_circuit_zmod {n p d w t : ℕ} [NeZero p] (hp : 2 ≤ p)
    {Y Z : Type*} [DecidableEq Y] [DecidableEq Z] [Finite Y] [Finite Z]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)}
    {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) (ZMod p))}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls)
    (hbot : (∅ : LinClause _ (ZMod p)) ∈ ls)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht₂ : d * Nat.clog 2 p + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  have : Fact (1 < p) := ⟨by omega⟩
  exact h.exists_monotone_circuit_of_fintype hbot hpos hw hd
    (by simpa [ZMod.card] using ht₂) htw

/-- **Semantic 2-premise `Res(lin_{ZMod p})` monotone interpolation**: holds for ANY semantic
refutation whose lines are `ResLin.LinClause`s over `ZMod p` with at most `d` multi-variable
equations (`2 ≤ e.coeff.support.card`), independent of syntactic rules. -/
theorem exists_monotone_circuit_of_semanticRefutation_linClause_zmod {n k p d w t : ℕ} [NeZero p]
    (hp : 2 ≤ p) {Y Z : Type*} [Finite Y] [Finite Z]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)}
    {L : Fin k → LinClause (Fin n ⊕ (Y ⊕ Z)) (ZMod p)}
    (hD : IsSemanticRefutation (initSets ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ}))
      fun j => {σ | (L j).Holds σ})
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ j, ((L j).filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht₂ : d * Nat.clog 2 p + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  have : Fact (1 < p) := ⟨by omega⟩
  exact exists_monotone_circuit_of_semRef hD
    (fun j => linClause_mem_bound_le (ecomplexity_memRight_linClause_le (L j) _ _) (hd j)
      (by simpa [ZMod.card] using ht₂)) hpos hw htw

/-- **Monotone feasible interpolation for bounded multi-variable width `Res(lin_ℤ)`** (at most `d`
multi-variable equations per line, `Y`-variable coefficients bounded by `M` on multi-variable
equations). -/
theorem IsProof.exists_monotone_circuit_int {n d w M t : ℕ} {Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z] [Fintype Y] [Finite Z]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)} {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) ℤ)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls) (hbot : (∅ : LinClause _ ℤ) ∈ ls)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (hM : ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card → ∀ y, |e.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : d * Nat.clog 2 (2 * M * Fintype.card Y + 1) + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using exists_monotone_circuit_of_semRef
    (h.isSemanticRefutation hbot)
    (fun j =>
      let hmem := List.mem_reverse.1 (List.getElem_mem j.isLt)
      linClause_mem_bound_le (ecomplexity_memRight_linClause_int_le _ (hM _ hmem) _ _)
        (hd _ hmem) ht₂) hpos hw htw

/-- **Monotone feasible interpolation for bounded multi-variable width `Res(lin_ℚ)`** (at most `d`
multi-variable equations per line, cleared integer weight `≤ M` on `Y`-variables for multi-variable
equations). -/
theorem IsProof.exists_monotone_circuit_rat {n d w M t : ℕ} {Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z] [Fintype Y] [Finite Z]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)} {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) ℚ)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls) (hbot : (∅ : LinClause _ ℚ) ∈ ls)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (hM : ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card →
      e.HasClearedWeight (fun w => ∃ y, w = .inr (.inl y)) M)
    (ht₂ : d * Nat.clog 2 (2 * M * Fintype.card Y + 1) + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using exists_monotone_circuit_of_semRef
    (h.isSemanticRefutation hbot)
    (fun j =>
      let hmem := List.mem_reverse.1 (List.getElem_mem j.isLt)
      linClause_mem_bound_le (ecomplexity_memRight_linClause_rat_le _ (hM _ hmem) _ _)
        (hd _ hmem) ht₂) hpos hw htw

/-! ### Non-vacuous zero-multi-variable compilation of Resolution proofs into `Res(lin_R)` -/

private theorem lit_eq_lit_iff {V R : Type*} [Ring R] [Nontrivial R] {v w : V} {b₁ b₂ : Bool} :
    (LinEq.lit v b₁ : LinEq V R) = LinEq.lit w b₂ ↔ v = w ∧ b₁ = b₂ := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨rfl, rfl⟩ => rfl⟩
  · have hv := congrFun (congrArg (fun e : LinEq V R => (e.coeff : V → R)) h) v
    by_contra hne
    cases b₁ <;> cases b₂ <;> simp [LinEq.lit, Finsupp.single_eq_of_ne hne] at hv
  · have hc := congrArg LinEq.const h
    cases b₁ <;> cases b₂ <;> simp [LinEq.lit] at hc ⊢

private theorem clauseToLinClause_resolvent {V R : Type*} [DecidableEq V] [Ring R] [DecidableEq R]
    [Nontrivial R] (c₁ c₂ : Clause V) (v : V) :
    (clauseToLinClause (R := R) c₁).erase (LinEq.lit v true) ∪
      (clauseToLinClause (R := R) c₂).erase (LinEq.lit v false) =
      clauseToLinClause (R := R) (c₁.resolvent c₂ v) := by
  ext e
  simp only [Finset.mem_union, Finset.mem_erase, clauseToLinClause, List.mem_toFinset,
    List.mem_map, Clause.mem_resolvent, Prod.exists]
  have h (b' : Bool) (c : Clause V) :
      (e ≠ LinEq.lit v b' ∧ ∃ w b, (w, b) ∈ c ∧ LinEq.lit w b = e) ↔
        ∃ w b, ((w, b) ∈ c ∧ (w, b) ≠ (v, b')) ∧ LinEq.lit w b = e := by
    constructor <;> rintro h' <;> grind [lit_eq_lit_iff]
  simp only [h, ← exists_or, or_and_right]

private theorem sim_resolution_card_le_one {V R : Type*} [DecidableEq V]
    [CommRing R] [DecidableEq R] [Nontrivial R] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) :
    ∃ ls' : List (LinClause V R),
      IsProof (cnfToLinClauses φ) ls' ∧
      (∀ c ∈ ls, clauseToLinClause (R := R) c ∈ ls') ∧
      ls'.length ≤ 2 * ls.length ∧
      ∀ C ∈ ls', ∀ e ∈ C, e.coeff.support.card ≤ 1 := by
  have hcl_card (c : Clause V) :
      ∀ e ∈ (clauseToLinClause (R := R) c), e.coeff.support.card ≤ 1 := by
    rintro _ he
    obtain ⟨⟨_, b⟩, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    cases b <;> simp [LinEq.lit]
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp⟩
  | mem _ hc ih =>
    obtain ⟨ls', hls', hmem, hlen', hcard'⟩ := ih
    refine ⟨clauseToLinClause _ :: ls', hls'.hyp ⟨_, hc, rfl⟩,
      fun c hc' => by rcases List.mem_cons.mp hc' with rfl | hm <;> simp [*],
      by grind, fun C hC => ?_⟩
    rcases List.mem_cons.mp hC with rfl | hC'
    · exact hcl_card _
    · exact hcard' C hC'
  | @resolvent ls₁ c₁ c₂ v _ hc₁ hc₂ hv₁ hv₂ ih =>
    obtain ⟨ls', hls', hmem, hlen', hcard'⟩ := ih
    have hins {c : Clause V} {b : Bool} (hc : c ∈ ls₁) (hv : (v, b) ∈ c) :
        insert (LinEq.lit v b) ((clauseToLinClause (R := R) c).erase (LinEq.lit v b)) ∈ ls' := by
      rw [Finset.insert_erase (s := clauseToLinClause (R := R) c)
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, b), hv, rfl⟩))]
      exact hmem c hc
    have hcomb_eq : (1 : R) • (LinEq.lit v true : LinEq V R) +
        (-1 : R) • (LinEq.lit v false) = LinEq.ofConst (-1) := by
      ext x <;> simp [LinEq.lit, LinEq.ofConst]
    have hStep1 := hls'.linComb (1 : R) (-1 : R) (hins hc₁ hv₁) (hins hc₂ hv₂)
    rw [hcomb_eq] at hStep1
    have hsub := clauseToLinClause_resolvent (R := R) c₁ c₂ v
    refine ⟨_, hsub ▸ hStep1.simplify (neg_ne_zero.mpr one_ne_zero) List.mem_cons_self,
      fun c hc => by rcases List.mem_cons.mp hc with rfl | hm <;> simp [*],
      by grind, fun C hC e he => ?_⟩
    rcases List.mem_cons.mp hC with rfl | hC1
    · exact hcl_card _ e he
    · rcases List.mem_cons.mp hC1 with rfl | hC2
      · rcases Finset.mem_insert.mp he with rfl | he'
        · simp [LinEq.ofConst]
        · exact hcl_card (c₁.resolvent c₂ v) e (hsub ▸ he')
      · exact hcard' C hC2 e he

/-- **Non-vacuity compilation**: every Resolution refutation `φ.IsProof ls` (`[] ∈ ls`) compiles
over any nontrivial commutative ring `R` into a `ResLin.IsProof (cnfToLinClauses φ) ls'` of length
at most `2 * ls.length` whose every line contains **zero** multi-variable equations
(`(C.filter fun e => 2 ≤ e.coeff.support.card).card = 0`). -/
theorem exists_isProof_multiVar_zero_of_isProof {V R : Type*} [DecidableEq V]
    [CommRing R] [DecidableEq R] [Nontrivial R]
    {φ : CNF V} {ls : List (Clause V)} (h : φ.IsProof ls) (hbot : [] ∈ ls) :
    ∃ ls' : List (LinClause V R),
      IsProof (cnfToLinClauses φ) ls' ∧ ∅ ∈ ls' ∧ ls'.length ≤ 2 * ls.length ∧
      ∀ C ∈ ls', (C.filter fun e => 2 ≤ e.coeff.support.card).card = 0 := by
  obtain ⟨ls', hls', hmem, hlen', hcard'⟩ := sim_resolution_card_le_one (R := R) h
  refine ⟨ls', hls', by simpa [clauseToLinClause] using hmem [] hbot, hlen', fun C hC =>
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he => ?_)⟩
  have := hcard' C hC e he
  omega

/-- **Unconditional non-vacuity on `CNF.cliqueColoring`**: for all `n, k, r` with `r < k` and every
nontrivial commutative ring `R`, there exists a `ResLin.IsProof` refutation `ls` of
`CNF.cliqueColoring n k r` over `R` whose every line has **zero** multi-variable equations (hence
satisfying the bounded multi-variable width hypotheses of all Part 4 lower bounds for every
`d ≥ 0` and every `M ≥ 0`). -/
theorem exists_isProof_multiVar_zero_cliqueColoring {n k r : ℕ} (hrk : r < k)
    (R : Type*) [CommRing R] [DecidableEq R] [Nontrivial R] :
    ∃ ls : List (LinClause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)) R),
      IsProof (cnfToLinClauses (CNF.cliqueColoring n k r)) ls ∧ (∅ : LinClause _ R) ∈ ls ∧
      ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card = 0 := by
  obtain ⟨_, lsR, hlsR, hnilR, -⟩ :=
    CNF.exists_refutableInSize_iff_not_satisfiable.2 (CNF.not_satisfiable_cliqueColoring hrk)
  obtain ⟨ls', hls', hbot, -, hzero⟩ := exists_isProof_multiVar_zero_of_isProof (R := R) hlsR hnilR
  exact ⟨ls', hls', hbot, hzero⟩

/-! ### Unconditional exponential bounded multi-variable width `Res(lin_R)` lower bounds on
`CNF.cliqueColoring` -/

private theorem sharedVars_clique_le_one (n k : ℕ) :
    ∀ c ∈ CNF.clique n k, (CNF.sharedVars c).card ≤ 1 := by
  intro c hc
  rcases CNF.mem_clique.mp hc with ⟨u, rfl⟩ | ⟨u, v, -, i, rfl⟩ | ⟨u, v, -, i, j, hij, rfl⟩
  · suffices CNF.sharedVars (CNF.cliqueMemberClause n u) = ∅ by simp [this]
    ext e
    simp [CNF.sharedVars, CNF.cliqueMemberClause]
  · simp [CNF.sharedVars, CNF.cliqueDistinctClause]
  · simp [CNF.sharedVars, CNF.cliqueEdgeClause]

private theorem two_pow_div_eight_lt_of_separates_bound {n k s : ℕ}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    {C : Circuit Monotone.signature (edgeCount n) 1}
    (hsize : C.size ≤ (s * 2 ^ (2 * (n.sqrt.sqrt / 16)) + 1) * 2 ^ (2 * (n.sqrt.sqrt / 16) + 1))
    (hsep : Separates k (k - 1) fun x => C.eval Monotone.interpretation x 0) :
    2 ^ (n.sqrt.sqrt / 8) < s := by
  have hq : 1024 ≤ n.sqrt.sqrt := Nat.le_sqrt.2 (Nat.le_sqrt.2 (by omega))
  set t := n.sqrt.sqrt / 16
  set l := n.sqrt.sqrt / 2
  have hlb : 2 ^ l < (s * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) :=
    (Monotone.two_pow_lt_size_of_separates_sqrt hn hk hk' hsep).trans_le hsize
  refine (Nat.pow_le_pow_right (by omega)
    (by omega : n.sqrt.sqrt / 8 ≤ l - (4 * t + 2))).trans_lt ?_
  by_contra hle
  push Not at hle
  have h1 : s * 2 ^ (2 * t) + 1 ≤ 2 * (2 ^ (l - (4 * t + 2)) * 2 ^ (2 * t)) := by
    have := Nat.mul_pos (Nat.two_pow_pos (l - (4 * t + 2))) (Nat.two_pow_pos (2 * t))
    have := Nat.mul_le_mul_right (2 ^ (2 * t)) hle
    omega
  have h2 : (s * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ≤ 2 ^ l := by
    refine (Nat.mul_le_mul_right _ h1).trans_eq ?_
    rw [mul_left_comm, mul_assoc, ← pow_succ', ← pow_add, ← pow_add]
    congr 1
    omega
  omega

/-- **Monotone feasible interpolation for bounded multi-variable width `Res(lin_{ZMod p})` on
`CNF.cliqueColoring`**. -/
theorem exists_separates_of_isProof_cliqueColoring_zmod {n k r p d t : ℕ} [NeZero p] (hp : 2 ≤ p)
    {ls : List (LinClause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)) (ZMod p))}
    (h : IsProof (cnfToLinClauses (CNF.cliqueColoring n k r)) ls)
    (hbot : (∅ : LinClause _ (ZMod p)) ∈ ls)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht : d * Nat.clog 2 p + 2 ≤ t) :
    ∃ C : Circuit Monotone.signature (edgeCount n) 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      Separates k r fun x => C.eval Monotone.interpretation x 0 := by
  obtain ⟨C, hsize, hint⟩ := h.exists_monotone_circuit_zmod (w := 1) (t := t) hp hbot
    (fun _ hc _ _ hm => CNF.eq_true_of_mem_clique hc hm) (sharedVars_clique_le_one n k) hd ht
    (by simp)
  exact ⟨C, hsize, CNF.isInterpolant_clique_coloring_iff.mp hint⟩

/-- **Explicit `2 ^ Ω(n^{1/4})` exponential bounded multi-variable width `Res(lin_{ZMod p})` lower
bound on `CNF.cliqueColoring`** [Krajíček][Krajicek1997]: for every `n ≥ 2 ^ 40`,
`⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, modulus `p ≥ 2`, and multi-variable width `d` with
`d * ⌈log₂ p⌉ + 2 ≤ ⌊n^{1/4}⌋ / 16`, every `ResLin.IsProof` refutation `ls` of
`CNF.cliqueColoring n k (k - 1)` over `ZMod p` having at most `d` multi-variable equations per
clause has strictly more than `2 ^ (⌊n^{1/4}⌋ / 8)` lines. Non-vacuous for all `d ≥ 0` via
`exists_isProof_multiVar_zero_cliqueColoring`. -/
theorem two_pow_div_eight_lt_length_cliqueColoring_zmod {n k p d : ℕ} [NeZero p] (hp : 2 ≤ p)
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    {ls : List (LinClause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))) (ZMod p))}
    (h : IsProof (cnfToLinClauses (CNF.cliqueColoring n k (k - 1))) ls)
    (hbot : (∅ : LinClause _ (ZMod p)) ∈ ls)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (hdt : d * Nat.clog 2 p + 2 ≤ n.sqrt.sqrt / 16) :
    2 ^ (n.sqrt.sqrt / 8) < ls.length := by
  obtain ⟨C, hsize, hsep⟩ := exists_separates_of_isProof_cliqueColoring_zmod hp h hbot hd hdt
  exact two_pow_div_eight_lt_of_separates_bound hn hk hk' hsize hsep

private theorem two_pow_div_eight_lt_of_cliqueColoring_interpolant {n k s : ℕ}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    (hex : ∃ C : Circuit Monotone.signature (edgeCount n) 1,
      C.size ≤ (s * 2 ^ (2 * (n.sqrt.sqrt / 16)) + 1) * 2 ^ (2 * (n.sqrt.sqrt / 16) + 1) ∧
      (CNF.clique n k).IsInterpolant (CNF.coloring n (k - 1))
        fun u => C.eval Monotone.interpretation u 0) :
    2 ^ (n.sqrt.sqrt / 8) < s :=
  let ⟨_, hsize, hint⟩ := hex
  two_pow_div_eight_lt_of_separates_bound hn hk hk' hsize
    (CNF.isInterpolant_clique_coloring_iff.mp hint)

private theorem pow_four_sixteen_sqrt_bounds {r : ℕ} (hr : 64 ≤ r) :
    ((16 * r) ^ 4).sqrt = (16 * r) ^ 2 ∧
      ((16 * r) ^ 4).sqrt.sqrt = 16 * r ∧ 2 ^ 40 ≤ (16 * r) ^ 4 := by
  have hsqrt : ((16 * r) ^ 4).sqrt = (16 * r) ^ 2 := by
    rw [show (16 * r) ^ 4 = (16 * r) ^ 2 * (16 * r) ^ 2 from by rw [← sq, ← pow_mul], Nat.sqrt_eq]
  have hssqrt : ((16 * r) ^ 4).sqrt.sqrt = 16 * r := by
    rw [hsqrt, sq, Nat.sqrt_eq]
  exact ⟨hsqrt, hssqrt,
    (show (2 ^ 40 : ℕ) = 1024 ^ 4 by decide) ▸ Nat.pow_le_pow_left (by omega : 1024 ≤ 16 * r) 4⟩

/-- **Explicit `2 ^ Ω(n^{1/4})` exponential bounded multi-variable width `Res(lin_ℤ)` lower bound
on `CNF.cliqueColoring`**: for every `n ≥ 2 ^ 40`, `⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, multi-variable width `d`,
and `Y`-coefficient bound `M` on multi-variable equations with
`d * ⌈log₂ (2 M k n + 1)⌉ + 2 ≤ ⌊n^{1/4}⌋ / 16`, every `ResLin.IsProof` refutation `ls` of
`CNF.cliqueColoring n k (k - 1)` over `ℤ` has strictly more than `2 ^ (⌊n^{1/4}⌋ / 8)` lines.
Non-vacuous for all `d ≥ 0, M ≥ 0` via `exists_isProof_multiVar_zero_cliqueColoring`. -/
theorem two_pow_div_eight_lt_length_cliqueColoring_int {n k d M : ℕ}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    {ls : List (LinClause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))) ℤ)}
    (h : IsProof (cnfToLinClauses (CNF.cliqueColoring n k (k - 1))) ls)
    (hbot : (∅ : LinClause _ ℤ) ∈ ls)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (hM : ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card → ∀ y, |e.coeff (.inr (.inl y))| ≤ M)
    (hdt : d * Nat.clog 2 (2 * M * (k * n) + 1) + 2 ≤ n.sqrt.sqrt / 16) :
    2 ^ (n.sqrt.sqrt / 8) < ls.length :=
  two_pow_div_eight_lt_of_cliqueColoring_interpolant hn hk hk' <|
    h.exists_monotone_circuit_int (w := 1) (t := n.sqrt.sqrt / 16) hbot
      (fun _ hc _ _ hm => CNF.eq_true_of_mem_clique hc hm) (sharedVars_clique_le_one n k) hd hM
      (by simpa [Fintype.card_prod] using hdt) (by simp)

/-- **Explicit `2 ^ Ω(n^{1/4})` exponential bounded multi-variable width `Res(lin_ℚ)` lower bound
on `CNF.cliqueColoring`** (for multi-variable equations with cleared integer weight `≤ M` on
`Y`-variables). Non-vacuous for all `d ≥ 0, M ≥ 0` via
`exists_isProof_multiVar_zero_cliqueColoring`. -/
theorem two_pow_div_eight_lt_length_cliqueColoring_rat {n k d M : ℕ}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    {ls : List (LinClause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))) ℚ)}
    (h : IsProof (cnfToLinClauses (CNF.cliqueColoring n k (k - 1))) ls)
    (hbot : (∅ : LinClause _ ℚ) ∈ ls)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (hM : ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card →
      e.HasClearedWeight (fun w => ∃ y, w = .inr (.inl y)) M)
    (hdt : d * Nat.clog 2 (2 * M * (k * n) + 1) + 2 ≤ n.sqrt.sqrt / 16) :
    2 ^ (n.sqrt.sqrt / 8) < ls.length :=
  two_pow_div_eight_lt_of_cliqueColoring_interpolant hn hk hk' <|
    h.exists_monotone_circuit_rat (w := 1) (t := n.sqrt.sqrt / 16) hbot
      (fun _ hc _ _ hm => CNF.eq_true_of_mem_clique hc hm) (sharedVars_clique_le_one n k) hd hM
      (by simpa [Fintype.card_prod] using hdt) (by simp)

private theorem exists_cliqueColoring_param_of_poly {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) (d : ℕ) :
    ∃ n : ℕ, 2 ^ 40 ≤ n ∧
      d * Nat.clog 2 (2 * g n * ((n.sqrt + 1) * n) + 1) + 2 ≤ n.sqrt.sqrt / 16 ∧
      f n < 2 ^ (n.sqrt.sqrt / 8) := by
  let N (k : ℕ) : ℕ := (16 * ((d + 1) * (k + 1))) ^ 4
  have hN : PolynomiallyBounded N := by
    dsimp only [N]
    fun_prop
  have hf' : PolynomiallyBounded fun k => f (N k) := hf.comp hN
  have hh' : PolynomiallyBounded fun k =>
      2 * g (N k) * (((16 * ((d + 1) * (k + 1))) ^ 2 + 1) * N k) + 1 := by
    have : PolynomiallyBounded fun k => g (N k) := hg.comp hN
    fun_prop
  obtain ⟨k, ⟨hfk, hhk⟩, hk64⟩ :=
    ((hf'.eventually_lt_two_pow.and hh'.eventually_lt_two_pow).and
      (Filter.eventually_ge_atTop 64)).exists
  set r := (d + 1) * (k + 1)
  have hr64 : 64 ≤ r := (by omega : 64 ≤ k + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))
  obtain ⟨hsqrt, hssqrt, hn40⟩ := pow_four_sixteen_sqrt_bounds hr64
  refine ⟨N k, hn40, ?_, ?_⟩
  · have hclog : Nat.clog 2 (2 * g (N k) * (((N k).sqrt + 1) * N k) + 1) ≤ k :=
      hsqrt ▸ Nat.clog_le_of_le_pow (le_of_lt hhk)
    have hmul := Nat.mul_le_mul_left d hclog
    have hr_eq : r = d * k + d + k + 1 := by
      simp only [r, Nat.add_mul, Nat.mul_add, one_mul, mul_one]
      omega
    rw [hssqrt]
    omega
  · rw [hssqrt]
    have hkr : k ≤ r := (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))
    exact hfk.trans_le (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 16 * r / 8))

/-- **No polynomial-size fixed multi-variable width `Res(lin_{ZMod p})` refutations of
`CNF.cliqueColoring`**. -/
theorem not_exists_polynomiallyBounded_refutation_cliqueColoring_zmod (p d : ℕ) [NeZero p]
    (hp : 2 ≤ p) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ n, ∃ ls : List (LinClause (Fin (edgeCount n) ⊕
          (Fin (n.sqrt + 1) × Fin n ⊕ Fin n × Fin n.sqrt)) (ZMod p)),
        IsProof (cnfToLinClauses (CNF.cliqueColoring n (n.sqrt + 1) n.sqrt)) ls ∧
        (∅ : LinClause _ (ZMod p)) ∈ ls ∧ ls.length ≤ f n ∧
        ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d := by
  rintro ⟨f, hf, hfam⟩
  obtain ⟨n, hn40, hdt, hfn⟩ :=
    exists_cliqueColoring_param_of_poly hf (by fun_prop : PolynomiallyBounded fun _ => p) d
  obtain ⟨ls, hls, hbot, hlen, hd⟩ := hfam n
  have hclog : Nat.clog 2 p ≤ Nat.clog 2 (2 * p * ((n.sqrt + 1) * n) + 1) :=
    Nat.clog_mono_right 2 <| (by omega : p ≤ 2 * p).trans <|
      (Nat.le_mul_of_pos_right (2 * p) (Nat.mul_pos (Nat.succ_pos _) (by omega))).trans
        (Nat.le_succ _)
  have hlb := two_pow_div_eight_lt_length_cliqueColoring_zmod hp hn40 (Nat.lt_succ_self _)
    (by omega) hls hbot hd
    ((Nat.add_le_add_right (Nat.mul_le_mul_left d hclog) 2).trans hdt)
  omega

/-- **No polynomial-size, polynomial-weight fixed multi-variable width `Res(lin_ℤ)` refutations of
`CNF.cliqueColoring`**. -/
theorem not_exists_polynomiallyBounded_refutation_cliqueColoring_int (d : ℕ) :
    ¬ ∃ (f g : ℕ → ℕ), PolynomiallyBounded f ∧ PolynomiallyBounded g ∧
      ∀ n, ∃ ls : List (LinClause (Fin (edgeCount n) ⊕
          (Fin (n.sqrt + 1) × Fin n ⊕ Fin n × Fin n.sqrt)) ℤ),
        IsProof (cnfToLinClauses (CNF.cliqueColoring n (n.sqrt + 1) n.sqrt)) ls ∧
        (∅ : LinClause _ ℤ) ∈ ls ∧ ls.length ≤ f n ∧
        (∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d) ∧
        ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card →
          ∀ y, |e.coeff (.inr (.inl y))| ≤ g n := by
  rintro ⟨f, g, hf, hg, hfam⟩
  obtain ⟨n, hn40, hdt, hfn⟩ := exists_cliqueColoring_param_of_poly hf hg d
  obtain ⟨ls, hls, hbot, hlen, hd, hM⟩ := hfam n
  have hlb := two_pow_div_eight_lt_length_cliqueColoring_int hn40 (Nat.lt_succ_self _)
    (by omega) hls hbot hd hM hdt
  omega

/-- **No polynomial-size, polynomial-cleared-weight fixed multi-variable width `Res(lin_ℚ)`
refutations of `CNF.cliqueColoring`**. -/
theorem not_exists_polynomiallyBounded_refutation_cliqueColoring_rat (d : ℕ) :
    ¬ ∃ (f g : ℕ → ℕ), PolynomiallyBounded f ∧ PolynomiallyBounded g ∧
      ∀ n, ∃ ls : List (LinClause (Fin (edgeCount n) ⊕
          (Fin (n.sqrt + 1) × Fin n ⊕ Fin n × Fin n.sqrt)) ℚ),
        IsProof (cnfToLinClauses (CNF.cliqueColoring n (n.sqrt + 1) n.sqrt)) ls ∧
        (∅ : LinClause _ ℚ) ∈ ls ∧ ls.length ≤ f n ∧
        (∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d) ∧
        ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card →
          e.HasClearedWeight (fun w => ∃ y, w = .inr (.inl y)) (g n) := by
  rintro ⟨f, g, hf, hg, hfam⟩
  obtain ⟨n, hn40, hdt, hfn⟩ := exists_cliqueColoring_param_of_poly hf hg d
  obtain ⟨ls, hls, hbot, hlen, hd, hM⟩ := hfam n
  have hlb := two_pow_div_eight_lt_length_cliqueColoring_rat hn40 (Nat.lt_succ_self _)
    (by omega) hls hbot hd hM hdt
  omega

end ResLin

end Cslib.Logic.PL
