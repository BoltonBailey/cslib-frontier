/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import CslibFrontier.Tactic.LinarithCast

/-!
# Semantic decision-tree refutation width obstruction from Atserias–Dalmau consistency

This module proves two original proof-complexity results building directly on `Cslib.DecisionTree`,
`Cslib.Logic.PL.IsSemanticRefutation` [Krajicek1997], `Cslib.Logic.PL.CNF.DuplicatorStrategy`
[AtseriasDalmau2008], `Cslib.Multigraph.graphWithout` / `compOf` / `exists_giant_compOf`, and
`Cslib.Logic.PL.CNF.tseitinFormula` [Tseitin1983, BenSassonWigderson2001]:

1. **Semantic decision-tree refutation width obstruction
   (`CNF.DuplicatorStrategy.not_isSemanticRefutation_of_depth_le`):**
   Upgrades `DuplicatorStrategy.not_refutableInWidth` from syntactic Resolution proofs to arbitrary
   finite 2-premise semantic refutations (`Cslib.Logic.PL.IsSemanticRefutation`) whose initial sets
   are implied by clauses of `φ` and whose lines are each decided by a deterministic
   `Cslib.DecisionTree` of depth at most `w`. Whenever `φ` admits a `3 * w`-pebble Atserias–Dalmau
   `DuplicatorStrategy`, no such semantic refutation of `φ` exists (regardless of size).
2. **Direct connected-component-parity Atserias–Dalmau strategy for expander Tseitin formulas
   (`Tseitin.duplicatorStrategyOfLtMinBalancedCut`):**
   For every connected finite multigraph `ends : E → Sym2 V` with `2 ≤ |V|`, every charge function
   `χ : V → Bool`, and every `k < Multigraph.minBalancedCut ends`, deleting at most `k` edge labels
   from `ends` leaves a unique giant connected component of size `> 2 |V| / 3`
   (`Multigraph.exists_giant_compOf`). Consequently, the partial assignments of size `≤ k`
   satisfying the Tseitin parity constraint on every small connected component (`2 * |C| ≤ |V|`)
   form an explicit `k`-pebble `CNF.DuplicatorStrategy` for `CNF.tseitinFormula ends χ`—without
   any clause-width exclusion. Combining both parts yields unconditional nonexistence of depth-`w`
   semantic decision-tree refutations for every connected multigraph with
   `3 * w < Multigraph.minBalancedCut ends`, for every finite multigraph of edge expansion
   `h(G) ≥ h₀` with `3 * w < h₀ * |V| / 3`, and for the canonical expander Tseitin family
   `Tseitin.exists_expander_tseitinFormula`.

## Main definitions

* `Cslib.Logic.PL.Tseitin.duplicatorStrategyOfLtMinBalancedCut`: explicit connected-component
  parity `CNF.DuplicatorStrategy` for `CNF.tseitinFormula ends χ` with `k < minBalancedCut ends`.

## Main results

* `Cslib.Logic.PL.CNF.DuplicatorStrategy.walk_decisionTree`: simulating any depth-`≤ d` decision
  tree along an Atserias–Dalmau Duplicator strategy so all queried variables lie in the extended
  domain (`t.queries σ' ⊆ d'`).
* `Cslib.Logic.PL.CNF.DuplicatorStrategy.not_isSemanticRefutation_of_depth_le`: `3 * w`-pebble
  Duplicator strategies rule out all semantic refutations (`IsSemanticRefutation`) whose lines are
  decided by depth-`≤ w` decision trees.
* `Cslib.Logic.PL.Tseitin.not_isSemanticRefutation_of_three_mul_lt_minBalancedCut`,
  `Cslib.Logic.PL.Tseitin.not_isSemanticRefutation_of_edgeExpansion`,
  `Cslib.Logic.PL.Tseitin.exists_expander_duplicatorStrategy_and_not_isSemanticRefutation`:
  semantic decision-tree refutation width lower bounds for expander Tseitin formulas.

## References

* [A. Atserias and V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [E. Ben-Sasson and A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

public section

open Finset Function

namespace Cslib.Logic.PL

/-! ### Part 1: Semantic decision-tree refutation width obstruction from `3w`-consistency -/

namespace CNF.DuplicatorStrategy

variable {V : Type*} [DecidableEq V] {φ : CNF V}

/-- Walking a deterministic decision tree `t` starting from any Duplicator position `(σ, d)` with
`#d + t.depth ≤ k` extends `(σ, d)` to a position `(σ', d')` (`#d' ≤ #d + t.depth`) containing all
variables queried along the path of `σ'` (`t.queries σ' ⊆ d'`). Callers obtain
`#(t.queries σ') ≤ t.depth`, `S.Mem σ' (t.queries σ')`, and constant evaluation via
`DecisionTree.card_queries_le_depth`, `S.restrict`, and
`DecisionTree.eval_eq_of_forall_mem_queries`. -/
theorem walk_decisionTree {β : Type*} {k : ℕ} (S : DuplicatorStrategy φ k) :
    ∀ (t : DecisionTree V β) {σ : V → Bool} {d : Finset V},
      S.Mem σ d → #d + t.depth ≤ k →
      ∃ (σ' : V → Bool) (d' : Finset V),
        d ⊆ d' ∧ (∀ x ∈ d, σ' x = σ x) ∧ S.Mem σ' d' ∧ #d' ≤ #d + t.depth ∧
        t.queries σ' ⊆ d'
  | .leaf _, σ, d, hσ, _ =>
    ⟨σ, d, Subset.rfl, fun _ _ => rfl, hσ, by simp, empty_subset d⟩
  | .node i t₀ t₁, σ, d, hσ, hcard => by
    simp only [DecisionTree.depth_node] at hcard ⊢
    obtain ⟨σ₁, d₁, hd₁sub, hd₁ag, hi₁, hσ₁, hd₁c⟩ : ∃ σ₁ d₁,
        d ⊆ d₁ ∧ (∀ x ∈ d, σ₁ x = σ x) ∧ i ∈ d₁ ∧ S.Mem σ₁ d₁ ∧ #d₁ ≤ #d + 1 :=
      if hi : i ∈ d then ⟨σ, d, Subset.rfl, fun _ _ => rfl, hi, hσ, Nat.le_succ _⟩
      else let ⟨σ₁, hag, hmem⟩ := S.extend hσ (by omega) i
        ⟨σ₁, insert i d, subset_insert i d, hag, mem_insert_self i d, hmem, card_insert_le i d⟩
    obtain ⟨σ', d', hd'sub, hd'ag, hσ', hd'c, hq'⟩ :=
      S.walk_decisionTree (if σ₁ i then t₁ else t₀) hσ₁ (by split_ifs <;> omega)
    refine ⟨σ', d', hd₁sub.trans hd'sub, fun x hx => (hd'ag x (hd₁sub hx)).trans (hd₁ag x hx),
      hσ', by split_ifs at hd'c <;> omega, ?_⟩
    simp only [DecisionTree.queries_node, hd'ag i hi₁]
    exact insert_subset (hd'sub hi₁) (by
      cases h : σ₁ i <;>
        simpa only [h, Bool.false_eq_true, ↓reduceIte, Bool.cond_false, Bool.cond_true] using hq')
termination_by t => t
decreasing_by split_ifs <;> decreasing_tactic

private theorem not_cube_falsifies_clause {k : ℕ} (S : DuplicatorStrategy φ k)
    {σ : V → Bool} {d : Finset V} (hσ : S.Mem σ d) {c : Clause V} (hc : c ∈ φ)
    (hfal : ∀ z : V → Bool, (∀ x ∈ d, z x = σ x) → c.eval z = false) : False := by
  obtain ⟨l, hl, hnl⟩ : ∃ l ∈ c, l.1 ∈ d → ¬ σ l.1 ≠ l.2 := by
    simpa only [Falsifies, not_forall, not_and, exists_prop] using S.not_falsifies hσ c hc
  exact Bool.noConfusion (((Clause.eval_eq_true_iff (fun x => if x ∈ d then σ x else l.2) c).2
    ⟨l, hl, by grind⟩).symm.trans (hfal _ fun x hx => by simp [hx]))

/-- **Semantic decision-tree refutation width obstruction from Atserias–Dalmau `3w`-consistency:**
if `φ` admits a `3 * w`-pebble `DuplicatorStrategy`, then no finite 2-premise semantic refutation
(`Cslib.Logic.PL.IsSemanticRefutation`) from initial sets implied by clauses of `φ` can have every
line decided by a deterministic `Cslib.DecisionTree` of depth at most `w`. -/
theorem not_isSemanticRefutation_of_depth_le {w s : ℕ} (S : DuplicatorStrategy φ (3 * w))
    {init : Set (Set (V → Bool))} {D : Fin s → Set (V → Bool)}
    (hinit : ∀ A ∈ init, ∃ c ∈ φ, ∀ z : V → Bool, c.eval z = true → z ∈ A)
    (hD : IsSemanticRefutation init D)
    (hcomp : ∀ v : Fin s, ∃ t : DecisionTree V Bool, t.depth ≤ w ∧
      ∀ z : V → Bool, z ∈ D v ↔ t.eval z = true) : False := by
  have hno : ∀ n (hn : n < s), ¬ ∃ (σ : V → Bool) (d : Finset V), S.Mem σ d ∧ #d ≤ w ∧
      ∀ z : V → Bool, (∀ x ∈ d, z x = σ x) → z ∉ D ⟨n, hn⟩ := fun n =>
    Nat.strongRecOn n fun n ih hn ⟨σ, d, hσ, hdc, hfalse⟩ => by
      have hstep (i : Fin s) (hi : i.val < n) {t : DecisionTree V Bool} (htd : t.depth ≤ w)
          (htc : ∀ z, z ∈ D i ↔ t.eval z = true) {σ' d'} (hσ' : S.Mem σ' d')
          (hq : t.queries σ' ⊆ d') (hval : t.eval σ' = false) : False :=
        ih i.val hi i.isLt ⟨σ', t.queries σ', S.restrict hσ' hq,
          (t.card_queries_le_depth σ').trans htd,
          fun z hz hzm => Bool.false_ne_true
            (hval.symm.trans ((t.eval_eq_of_forall_mem_queries hz).symm.trans ((htc z).1 hzm)))⟩
      rcases hD.1 ⟨n, hn⟩ with hmem | huniv | ⟨i₁, i₂, hi₁, hi₂, hsub⟩
      · obtain ⟨c, hc, hcs⟩ := hinit _ hmem
        exact S.not_cube_falsifies_clause hσ hc fun z hz =>
          Bool.eq_false_iff.2 fun hct => hfalse z hz (hcs z hct)
      · exact hfalse σ (fun _ _ => rfl) (huniv.symm ▸ Set.mem_univ σ)
      · obtain ⟨t₁, ht₁d, ht₁c⟩ := hcomp i₁
        obtain ⟨σ₁, d₁, hd₁sub, hd₁ag, hσ₁, hd₁c, hq₁sub⟩ := S.walk_decisionTree t₁ hσ (by omega)
        cases hval₁ : t₁.eval σ₁ with
        | false => exact hstep i₁ hi₁ ht₁d ht₁c hσ₁ hq₁sub hval₁
        | true =>
          obtain ⟨t₂, ht₂d, ht₂c⟩ := hcomp i₂
          obtain ⟨σ₂, _, _, hd₂ag, hσ₂, _, hq₂sub⟩ := S.walk_decisionTree t₂ hσ₁ (by omega)
          exact hstep i₂ hi₂ ht₂d ht₂c hσ₂ hq₂sub (Bool.eq_false_iff.2 fun ht₂ =>
            hfalse σ₂ (fun x hx => (hd₂ag x (hd₁sub hx)).trans (hd₁ag x hx))
              (hsub ⟨(ht₁c σ₂).2 <| (t₁.eval_eq_of_forall_mem_queries fun x hx =>
                hd₂ag x (hq₁sub hx)).trans hval₁, (ht₂c σ₂).2 ht₂⟩))
  obtain ⟨⟨r, hr⟩, ⟨σ₀, d₀, hσ₀⟩⟩ := And.intro hD.2 S.nonempty
  exact hno r.val r.isLt ⟨σ₀, ∅, S.restrict hσ₀ (empty_subset d₀), by simp, fun _ _ => by simp [hr]⟩

end CNF.DuplicatorStrategy

/-! ### Part 2: Connected-component-parity expander Tseitin `DuplicatorStrategy` -/

namespace Tseitin

section MultigraphComponents

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V)

omit [Fintype E] in
private theorem exists_update_parityOn_eq [DecidableEq E] {S : Finset E} {e : E} (he : e ∈ S)
    (σ : E → Bool) (target : Bool) :
    ∃ b : Bool, parityOn S (update σ e b) = target :=
  if h : parityOn S σ = target then ⟨σ e, by simpa [Function.update_eq_self] using h⟩
  else ⟨!σ e, by
    rw [parityOn_update_not he]
    cases hp : parityOn S σ <;> cases target <;> simp_all⟩

/-- Small-component Tseitin parity invariant for partial assignments `(σ, D)` of size `#D ≤ k`:
every connected component `C` of `Multigraph.graphWithout ends D` with `2 * #C ≤ |V|` satisfies
`parityOn C χ = parityOn (Multigraph.edgeCut ends C) σ`. -/
private def smallCompParity (χ : V → Bool) (k : ℕ) (σ : E → Bool) (D : Finset E) : Prop :=
  #D ≤ k ∧ ∀ v : V, 2 * #(Multigraph.compOf ends D v) ≤ Fintype.card V →
    parityOn (Multigraph.compOf ends D v) χ =
      parityOn (Multigraph.edgeCut ends (Multigraph.compOf ends D v)) σ

private theorem smallCompParity_restrict {χ : V → Bool} {k : ℕ} {σ : E → Bool}
    {D D' : Finset E} (h : smallCompParity ends χ k σ D) (hsub : D' ⊆ D) :
    smallCompParity ends χ k σ D' := by
  classical
  refine ⟨(card_le_card hsub).trans h.1, fun v hv => ?_⟩
  set C' := Multigraph.compOf ends D' v
  have hclosed : ∀ w ∈ C', Multigraph.compOf ends D w ⊆ C' := fun w hw =>
    (Multigraph.compOf_subset_of_subset hsub w).trans (Multigraph.compOf_eq_of_mem hw).subset
  have hTdisj : ((C'.image (Multigraph.compOf ends D) : Finset (Finset V)) :
      Set (Finset V)).PairwiseDisjoint id := fun _ h₁ _ h₂ hne => by
    rcases mem_image.1 h₁, mem_image.1 h₂ with ⟨⟨u, _, rfl⟩, ⟨w, _, rfl⟩⟩
    exact (Multigraph.compOf_eq_or_disjoint ends D u w).resolve_left hne
  have hTunion : (C'.image (Multigraph.compOf ends D)).biUnion id = C' := Finset.ext fun u => by
    simpa using ⟨fun ⟨w, hw, h⟩ => hclosed w hw h, fun h => ⟨u, h, Multigraph.self_mem_compOf ..⟩⟩
  rw [← hTunion, Multigraph.parityOn_edgeCut_eq_parityOn_incidence, parityOn_biUnion hTdisj,
    parityOn_biUnion hTdisj]
  exact parityOn_congr fun C hCT =>
    let ⟨u, hu, hCu⟩ := mem_image.1 hCT
    hCu ▸ (Multigraph.parityOn_edgeCut_eq_parityOn_incidence ends _ σ).symm ▸
      h.2 u ((Nat.mul_le_mul_left 2 (card_le_card (hclosed u hu))).trans hv)

variable [DecidableEq E]

private theorem smallCompParity_extend {χ : V → Bool} {k : ℕ} {σ : E → Bool} {D : Finset E}
    (hk : (k : ℕ∞) < Multigraph.minBalancedCut ends)
    (h : smallCompParity ends χ k σ D) (hlt : #D < k) (e : E) :
    ∃ τ : E → Bool, (∀ e' ∈ D, τ e' = σ e') ∧ smallCompParity ends χ k τ (insert e D) := by
  by_cases heD : e ∈ D
  · exact ⟨σ, fun _ _ => rfl, by rwa [insert_eq_of_mem heD]⟩
  obtain ⟨x, y, he⟩ : ∃ x y, ends e = s(x, y) := Sym2.ind (fun x y => ⟨x, y, rfl⟩) (ends e)
  by_cases hreach : (Multigraph.graphWithout ends (insert e D)).Reachable x y
  · exact ⟨σ, fun _ _ => rfl, (card_insert_le e D).trans (by omega), fun v hv =>
      Multigraph.compOf_insert_of_reachable he hreach v ▸
        h.2 v (Multigraph.compOf_insert_of_reachable he hreach v ▸ hv)⟩
  obtain ⟨hunion, hdisj⟩ := Multigraph.compOf_insert_union_of_not_reachable he heD hreach
  let Kx := Multigraph.compOf ends (insert e D) x
  let Ky := Multigraph.compOf ends (insert e D) y
  let Kt := if 2 * #Kx ≤ Fintype.card V then Kx else Ky
  have heKt : e ∈ Multigraph.edgeCut ends Kt := by
    by_cases hKx : 2 * #Kx ≤ Fintype.card V <;> simp only [Kt, hKx, ↓reduceIte]
    · exact (Multigraph.mem_edgeCut_of_ends_eq he).2
        ⟨fun _ hb => hreach (Multigraph.mem_compOf.1 hb), fun _ => Multigraph.self_mem_compOf ..⟩
    · exact (Multigraph.mem_edgeCut_of_ends_eq (he.trans Sym2.eq_swap)).2
        ⟨fun _ h => hreach (Multigraph.mem_compOf.1 h).symm, fun _ => Multigraph.self_mem_compOf ..⟩
  obtain ⟨bval, hbval⟩ := exists_update_parityOn_eq heKt σ (parityOn Kt χ)
  let τ := update σ e bval
  have hτD e' (he' : e' ∈ D) := update_of_ne (fun (h' : e' = e) => heD (h' ▸ he')) bval σ
  have hτ_cut (u : V) := parityOn_congr (s := Multigraph.edgeCut ends (Multigraph.compOf ends D u))
    fun e' he' => hτD e' (Multigraph.edgeCut_compOf_subset ends D u he')
  refine ⟨τ, hτD, (card_insert_le e D).trans (by omega), fun v hv => ?_⟩
  by_cases hvK : v ∈ Multigraph.compOf ends D x
  · rcases mem_union.1 (hunion.symm ▸ hvK) with hvx | hvy
    · rw [Multigraph.compOf_eq_of_mem hvx] at hv ⊢
      simpa only [Kt, Kx, hv, ↓reduceIte] using hbval.symm
    · rw [Multigraph.compOf_eq_of_mem hvy] at hv ⊢
      by_cases hKx : 2 * #Kx ≤ Fintype.card V
      · have : Nonempty V := ⟨x⟩
        obtain ⟨v₀, hv₀⟩ := Multigraph.exists_giant_compOf ends
          (lt_of_le_of_lt (ENat.natCast_le_natCast.mpr ((card_insert_le e D).trans (by omega))) hk)
        have hdisjK := (Multigraph.compOf_eq_or_disjoint ends D v₀ x).resolve_left fun heq => by
          rcases mem_union.1 (hunion.symm ▸ heq ▸ Multigraph.self_mem_compOf _ _ v₀) with h | h <;>
            · rw [Multigraph.compOf_eq_of_mem (by assumption)] at hv₀
              dsimp only [Kx] at hKx
              omega
        have := (card_le_card (Multigraph.compOf_subset_of_subset (subset_insert e D) v₀)).trans
          (Nat.le_sub_of_add_le ((card_union_of_disjoint hdisjK).symm.trans_le (card_le_univ _)))
        have hKpar := (h.2 x (by omega)).trans (hτ_cut x).symm
        simp only [Kt, hKx, ↓reduceIte] at hbval
        rw [← hunion, ← hdisj.symmDiff_eq_sup, parityOn_symmDiff,
          Multigraph.edgeCut_symmDiff, parityOn_symmDiff, hbval] at hKpar
        exact Bool.xor_right_inj.1 hKpar
      · simpa only [Kt, hKx, ↓reduceIte] using hbval.symm
  · rw [Multigraph.compOf_insert_eq_of_not_mem_compOf he hvK] at hv ⊢
    exact (h.2 v hv).trans (hτ_cut v).symm

private theorem smallCompParity_not_falsifies {χ : V → Bool} {k : ℕ} {σ : E → Bool}
    {D : Finset E} (hV : 2 ≤ Fintype.card V) (h : smallCompParity ends χ k σ D)
    {c : Clause E} (hc : c ∈ CNF.tseitinFormula ends χ) :
    ¬ CNF.Falsifies σ D c := fun hfal => by
  simp only [CNF.tseitinFormula, List.mem_flatMap, mem_toList, mem_univ, true_and,
    CNF.parityOnEq, List.mem_map, mem_filter, mem_powerset] at hc
  obtain ⟨v, A, ⟨_, hApar⟩, rfl⟩ := hc
  have hcomp : Multigraph.compOf ends D v = {v} := Finset.ext fun u =>
    Multigraph.mem_compOf.trans ⟨fun ⟨p⟩ => match p with
      | .nil => mem_singleton_self v
      | .cons ⟨hne, e, heD, heq⟩ _ => absurd (hfal (e, !decide (e ∈ A)) (Clause.mem_exclude.2
          ⟨(Multigraph.mem_incidence_of_ends_eq heq).2 ⟨.inl rfl, hne⟩, rfl⟩)).1 heD,
      fun h => mem_singleton.1 h ▸ .rfl⟩
  have hpar := h.2 v (by simp only [hcomp, card_singleton]; omega)
  rw [hcomp, parityOn_singleton, Multigraph.edgeCut_singleton, parityOn_congr fun e he => by
    simpa using (hfal (e, !decide (e ∈ A)) (Clause.mem_exclude.2 ⟨he, rfl⟩)).2] at hpar
  exact hApar hpar.symm

/-- **Explicit connected-component-parity Atserias–Dalmau strategy for Tseitin formulas:**
for every connected finite multigraph `ends : E → Sym2 V` with `2 ≤ |V|`, every charge function
`χ : V → Bool`, and every `k < Multigraph.minBalancedCut ends`, the small-component parity
invariant forms a winning `k`-pebble `CNF.DuplicatorStrategy` on `CNF.tseitinFormula ends χ`. -/
def duplicatorStrategyOfLtMinBalancedCut {χ : V → Bool} {k : ℕ}
    (hconn : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V)
    (hk : (k : ℕ∞) < Multigraph.minBalancedCut ends) :
    CNF.DuplicatorStrategy (CNF.tseitinFormula ends χ) k where
  Mem := smallCompParity ends χ k
  nonempty := ⟨fun _ => false, ∅, Nat.zero_le k, fun v hv => by
    have hall : Multigraph.compOf ends ∅ v = univ := Finset.ext fun u => by
      simpa [Multigraph.mem_compOf, Multigraph.graphWithout_empty] using hconn v u
    simp only [hall, card_univ] at hv
    omega⟩
  card_le h := h.1
  restrict h hsub := smallCompParity_restrict ends h hsub
  extend h hlt e := smallCompParity_extend ends hk h hlt e
  not_falsifies h _ hc := smallCompParity_not_falsifies ends hV h hc

/-- **Semantic decision-tree refutation width obstruction for multigraph Tseitin formulas:**
if `3 * w < Multigraph.minBalancedCut ends` on a connected multigraph with `2 ≤ |V|`, then no
finite semantic refutation (`IsSemanticRefutation`) of `CNF.tseitinFormula ends χ` can have every
line decided by a depth-`≤ w` decision tree. -/
theorem not_isSemanticRefutation_of_three_mul_lt_minBalancedCut {χ : V → Bool} {w s : ℕ}
    (hconn : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V)
    (hw : (3 * w : ℕ∞) < Multigraph.minBalancedCut ends)
    {init : Set (Set (E → Bool))} {D : Fin s → Set (E → Bool)}
    (hinit : ∀ A ∈ init, ∃ c ∈ CNF.tseitinFormula ends χ, ∀ z : E → Bool, c.eval z = true → z ∈ A)
    (hD : IsSemanticRefutation init D)
    (hcomp : ∀ v : Fin s, ∃ t : DecisionTree E Bool, t.depth ≤ w ∧
      ∀ z : E → Bool, z ∈ D v ↔ t.eval z = true) : False :=
  (duplicatorStrategyOfLtMinBalancedCut ends hconn hV hw).not_isSemanticRefutation_of_depth_le
    hinit hD hcomp

/-- **Edge-expansion to semantic decision-tree refutation width lower bound:**
if a finite multigraph `ends : E → Sym2 V` with `2 ≤ |V|` has edge expansion at least `h₀`
(i.e. `h₀ * #S ≤ #(Multigraph.edgeCut ends S)` for every `S` with `1 ≤ #S` and `2 * #S ≤ |V|`),
then for every `w` satisfying `3 * w < h₀ * |V| / 3`, `CNF.tseitinFormula ends χ` admits a
`3 * w`-pebble Atserias–Dalmau `DuplicatorStrategy` and has no depth-`w` semantic decision-tree
refutation of any size. -/
theorem not_isSemanticRefutation_of_edgeExpansion {χ : V → Bool} {h₀ : ℝ} {w : ℕ}
    (hV : 2 ≤ Fintype.card V)
    (hexp : ∀ S : Finset V, 1 ≤ #S → 2 * #S ≤ Fintype.card V →
      h₀ * (#S : ℝ) ≤ #(Multigraph.edgeCut ends S))
    (hw : (3 * w : ℝ) < h₀ * (Fintype.card V : ℝ) / 3) :
    Nonempty (CNF.DuplicatorStrategy (CNF.tseitinFormula ends χ) (3 * w)) ∧
      ∀ (s : ℕ) (init : Set (Set (E → Bool))) (D : Fin s → Set (E → Bool)),
        (∀ A ∈ init, ∃ c ∈ CNF.tseitinFormula ends χ, ∀ z : E → Bool, c.eval z = true → z ∈ A) →
        IsSemanticRefutation init D →
        (∀ v : Fin s, ∃ t : DecisionTree E Bool, t.depth ≤ w ∧
          ∀ z : E → Bool, z ∈ D v ↔ t.eval z = true) → False := by
  have hh₀ : 0 < h₀ := by nlinarith [show (0 : ℝ) < Fintype.card V by cast_linarith]
  have hcut_ge (S : Finset V) {r : ℝ} (hr : 0 < r) (h1 : r ≤ #S)
      (h2 : r + #S ≤ Fintype.card V) : h₀ * r ≤ #(Multigraph.edgeCut ends S) := by
    by_cases hle : 2 * #S ≤ Fintype.card V
    · nlinarith [hexp S (by cast_linarith) hle]
    · rw [← Multigraph.edgeCut_compl]
      have := card_compl_add_card S
      nlinarith [hexp Sᶜ (by cast_linarith) (by omega), show r ≤ (#Sᶜ : ℝ) by cast_linarith]
  have hconn : (Multigraph.toSimpleGraph ends).Connected :=
    (Multigraph.connected_toSimpleGraph_iff ends).2
      ⟨Fintype.card_pos_iff.1 (by omega), fun S hSne hSuniv => by
        have := lt_of_le_of_ne (card_le_univ S) fun h => hSuniv (eq_univ_of_card S h)
        have := hcut_ge S (r := 1) zero_lt_one (by exact_mod_cast hSne.card_pos) (by cast_linarith)
        exact card_pos.1 (by cast_linarith)⟩
  obtain ⟨S, h1, h2, hcut⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut ends hV
  have hmb := hcut_ge S (r := (Fintype.card V : ℝ) / 3)
    (by cast_linarith) (by cast_linarith) (by cast_linarith)
  let ds := duplicatorStrategyOfLtMinBalancedCut ends (χ := χ) hconn hV
    (hcut ▸ ENat.natCast_lt_natCast.2 (show 3 * w < #(Multigraph.edgeCut ends S) by cast_linarith))
  exact ⟨⟨ds⟩, fun _ _ _ => ds.not_isSemanticRefutation_of_depth_le⟩

/-- **Unconditional expander Tseitin semantic decision-tree refutation lower bound family:**
for every `n ≥ 2` and `w : ℕ` with `54000 * w < n`, there exist a connected multigraph
`ends : Fin m → Sym2 (Fin n)` (`m ≤ 120 * n`) and charge `χ : Fin n → Bool` whose Tseitin formula
`φ = CNF.tseitinFormula ends χ` is unsatisfiable, has at most `2 ^ 120 * n` clauses of length at
most `120`, admits a `3 * w`-pebble Atserias–Dalmau `DuplicatorStrategy`, and has no depth-`w`
`IsSemanticRefutation` of any size. -/
theorem exists_expander_duplicatorStrategy_and_not_isSemanticRefutation (n w : ℕ)
    (hn : 2 ≤ n) (hw : 54000 * w < n) :
    ∃ m ≤ 120 * n, ∃ (ends : Fin m → Sym2 (Fin n)) (χ : Fin n → Bool),
      let φ := CNF.tseitinFormula ends χ
      (Multigraph.toSimpleGraph ends).Connected ∧
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.length ≤ 120) ∧ ¬ φ.Satisfiable ∧
      Nonempty (CNF.DuplicatorStrategy φ (3 * w)) ∧
      ∀ (s : ℕ) (init : Set (Set (Fin m → Bool))) (D : Fin s → Set (Fin m → Bool)),
        (∀ A ∈ init, ∃ c ∈ φ, ∀ z : Fin m → Bool, c.eval z = true → z ∈ A) →
        IsSemanticRefutation init D →
        (∀ v : Fin s, ∃ t : DecisionTree (Fin m) Bool, t.depth ≤ w ∧
          ∀ z : Fin m → Bool, z ∈ D v ↔ t.eval z = true) → False := by
  obtain ⟨m, hm, ends, χ, _, hc, hmb, hlen, hcl, _, hu⟩ := exists_expander_tseitinFormula n hn
  have hV : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨S, -, -, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut ends hV
  have hmb_nat : n ≤ 18000 * #(Multigraph.edgeCut ends S) := by exact_mod_cast hS ▸ hmb
  let ds := duplicatorStrategyOfLtMinBalancedCut ends (χ := χ) hc hV
    (hS ▸ ENat.natCast_lt_natCast.2 (show 3 * w < #(Multigraph.edgeCut ends S) by omega))
  exact ⟨m, hm, ends, χ, hc, hlen, hcl, hu, ⟨ds⟩,
    fun _ _ _ => ds.not_isSemanticRefutation_of_depth_le⟩

end MultigraphComponents

end Tseitin

end Cslib.Logic.PL

end
