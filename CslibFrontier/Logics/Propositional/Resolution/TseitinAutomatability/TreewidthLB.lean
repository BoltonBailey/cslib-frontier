/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
public import CslibFrontier.Logics.Propositional.Resolution.Regular.DecisionDAG
public import CslibFrontier.Logics.Propositional.Resolution.TotalSpace
import CslibFrontier.Logics.Propositional.Resolution.SpaceWidth
import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace
import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.SingleDefect
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Tactic.FinsetCard

/-!
# Treewidth lower bounds for Resolution and regular Resolution on Tseitin formulas

Treewidth-parameterized proof-complexity lower bounds for canonical Tseitin formulas
`Cslib.Logic.PL.CNF.tseitinFormula ends χ` on **arbitrary connected finite multigraphs**,
following [ItsyksonSmirnov2026] and generalizing the expander-only bounds of
`CslibFrontier.Logics.Propositional.Resolution.TseitinExpander`:

1. **Unconditional Resolution width lower bound (`treewidth_le_four_mul_of_refutableInWidth`):**
   On every connected finite multigraph `ends : E → Sym2 V` with no maximum-degree or
   bridgelessness restriction, every unrestricted Resolution refutation of `tseitinFormula ends χ`
   of width `w` satisfies `(toSimpleGraph ends).treewidth ≤ 4 * w`.
2. **Space, total-space, tree-like size, and subgraph-BSW general Resolution lower bounds:**
   - Clause space: `tw(G) ≤ 4 * (s + Δ - 3)` in `ℕ` (when `s + Δ < 3`, truncated `ℕ`-subtraction
     evaluates to `0`, and width `0` forces `tw(G) = 0`; equivalently `tw(G) + 12 ≤ 4 * (s + Δ)`
     when `3 ≤ s + Δ`) (`treewidth_le_of_refutableInSpace`);
   - Total space: `tw(G) ≤ 4 * (2 * Δ + Nat.sqrt (8 * t))`
     (`treewidth_le_of_refutableInTotalSpace`);
   - Tree-like Resolution size: `2 ^ ((tw(G) + 3) / 4 - Δ) ≤ d.size + 1`
     (`two_pow_treewidth_le_treeLike_size`);
   - Connected-subgraph monotonicity for both general and regular Resolution
     (`refutableInSize_of_subgraph`, `regularRefutableInSize_of_subgraph`), yielding the
     subgraph-compressed Ben-Sasson–Wigderson lower bound
     `exp (((tw(H) + 3) / 4 - Δ_H - 2)² / (8 * |E_H|)) ≤ s` for every connected subgraph `H`
     (`exp_subgraph_treewidth_le_of_refutableInSize`).
3. **Unconditional `2 ^ Ω(tw(G))` regular Resolution size lower bound on arbitrary connected
   multigraphs (`two_pow_treewidth_le_of_regularRefutableInSize`):**
   Every regular Resolution refutation (`CNF.RegularRefutableInSize`) of an odd-charge Tseitin
   formula on any connected multigraph `ends` has size at least
   `2 ^ (((toSimpleGraph ends).treewidth - 1) / 12)` — with **no** maximum-degree loss, **no**
   `1 / log |V|` loss, and **no** bridgelessness assumption. Proved by bridge-block reduction
   (`treewidth_le_max_of_bridgeCut` + `regularRefutableInSize_of_subgraph`) to bridgeless blocks,
   followed by top-down exact coset counting over single-defect Tseitin assignments
   (`singleDefectExt`, `two_pow_cycleRank_mul_card_cycleSpace`, and
   `lt_three_mul_cycleRank_of_bridgeless`).

### Source → Lean mapping

* **Canonical models:** `Cslib.Logic.PL.CNF.tseitinFormula ends χ` over connected finite
  multigraphs `ends : E → Sym2 V` (`Multigraph.toSimpleGraph ends`, `Multigraph.incidence`),
  `SimpleGraph.treewidth`, general Resolution (`CNF.RefutableInWidth`, `CNF.RefutableInSpace`,
  `CNF.RefutableInTotalSpace`, `CNF.Derivation`, `CNF.RefutableInSize`), and regular Resolution
  (`CNF.ResolutionDAG` with `IsRegular` / `CNF.RegularRefutableInSize`).
* **Exact proved constants and degree dependence:**
  - Width: `tw(G) ≤ 4 * w` (degree-free);
  - Clause space: `tw(G) ≤ 4 * (s + Δ - 3)` in `ℕ` (truncated to `0` when `s + Δ < 3`, forcing
    `tw(G) = 0`; linear in max non-loop degree `Δ`);
  - Total space: `tw(G) ≤ 4 * (2 * Δ + Nat.sqrt (8 * t))`;
  - Tree-like size: `2 ^ ((tw(G) + 3) / 4 - Δ) ≤ d.size + 1`;
  - Subgraph Ben-Sasson–Wigderson size: `exp (((tw(H) + 3) / 4 - Δ_H - 2)² / (8 * #ES)) ≤ s`;
  - Regular Resolution size: `2 ^ ((tw(G) - 1) / 12) ≤ s` (degree-free, no bridgelessness
    assumption).

### Scope note

This module proves the unconditional width lower bound `tw(G) / 4` (and space / total-space /
tree-like size / subgraph-BSW size bounds) for unrestricted Resolution, and the unconditional
degree-free `2 ^ ((tw(G) - 1) / 12)` size lower bound for **regular** Resolution on arbitrary
connected multigraphs. An unconditional `2 ^ Ω(tw(G))` size lower bound for unrestricted DAG
Resolution on arbitrary non-expanding (e.g. planar) graphs is not proved in this module.

## Main results

* `Cslib.Logic.PL.Tseitin.treewidth_le_four_mul_of_refutableInWidth`
* `Cslib.Logic.PL.Tseitin.treewidth_le_of_refutableInSpace`
* `Cslib.Logic.PL.Tseitin.treewidth_le_of_refutableInTotalSpace`
* `Cslib.Logic.PL.Tseitin.two_pow_treewidth_le_treeLike_size`
* `Cslib.Logic.PL.Tseitin.refutableInSize_of_subgraph`
* `Cslib.Logic.PL.Tseitin.regularRefutableInSize_of_subgraph`
* `Cslib.Logic.PL.Tseitin.exp_treewidth_le_of_refutableInSize`
* `Cslib.Logic.PL.Tseitin.exp_subgraph_treewidth_le_of_refutableInSize`
* `Cslib.Logic.PL.Tseitin.two_pow_treewidth_le_of_regularRefutableInSize`

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [A. Atserias, V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [J. L. Esteban, J. Torán, *Space bounds for resolution*][EstebanToran2001]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset SimpleGraph Cslib.Multigraph

/-! ### 1. Unconditional Resolution width, space, and tree-like lower bounds via treewidth -/

section WidthBounds

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Minimum number of `W`-vertices in a vertex subset whose parity constraints imply `c`. -/
private noncomputable def μOn (ends : E → Sym2 V) (χ : V → Bool) (W : Finset V) (c : Clause E) :
    ℕ :=
  sInf {m | ∃ S : Finset V, (S ∩ W).card = m ∧ Implies ends χ S c}

omit [Fintype V] [DecidableEq E] in
private theorem μOn_le {ends : E → Sym2 V} {χ : V → Bool} {W S : Finset V} {c : Clause E}
    (h : Implies ends χ S c) : μOn ends χ W c ≤ (S ∩ W).card :=
  Nat.sInf_le ⟨S, rfl, h⟩

omit [DecidableEq E] in
private theorem exists_min_of_implies_univ {ends : E → Sym2 V} {χ : V → Bool} {W : Finset V}
    {c : Clause E} (h : Implies ends χ Finset.univ c) :
    ∃ S : Finset V, (S ∩ W).card = μOn ends χ W c ∧ Implies ends χ S c ∧
      ∀ v ∈ S, ¬ Implies ends χ (S.erase v) c := by
  classical
  obtain ⟨S₀, hS₀W, hS₀imp⟩ :=
    Nat.sInf_mem (s := {m | ∃ S : Finset V, (S ∩ W).card = m ∧ Implies ends χ S c})
      ⟨_, Finset.univ, rfl, h⟩
  let cand := Finset.univ.filter fun S => (S ∩ W).card = μOn ends χ W c ∧ Implies ends χ S c
  obtain ⟨S, hScand, hSmin⟩ := Finset.exists_min_image cand Finset.card
    ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₀W, hS₀imp⟩⟩
  obtain ⟨-, hSW, hSimp⟩ := Finset.mem_filter.1 hScand
  refine ⟨S, hSW, hSimp, fun v hv hvimp => ?_⟩
  have hle := μOn_le (W := W) hvimp
  have hsub : (S.erase v ∩ W).card ≤ (S ∩ W).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset v S))
  have hcard : S.card ≤ (S.erase v).card :=
    hSmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, hvimp⟩)
  finset_card

private theorem implies_univ_of_isProof {ends : E → Sym2 V} {χ : V → Bool}
    {ls : List (Clause E)} (h : (CNF.tseitinFormula ends χ).IsProof ls)
    {c : Clause E} (hc : c ∈ ls) : Implies ends χ Finset.univ c :=
  fun σ hσ => (h.derives hc).eval_eq_true
    ((CNF.eval_tseitinFormula_eq_true_iff σ).2 fun v => hσ v (Finset.mem_univ v))

private theorem one_le_width_of_pos_treewidth {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {w : ℕ}
    (h : (CNF.tseitinFormula ends χ).RefutableInWidth w)
    (htw : 0 < (toSimpleGraph ends).treewidth) : 1 ≤ w := by
  by_contra hw0
  have hwz : w = 0 := by omega
  subst hwz
  obtain ⟨ls, hpf, hnil, hwidth⟩ := h
  have hmem_ax : ∀ {ls₀ : List (Clause E)}, (CNF.tseitinFormula ends χ).IsProof ls₀ →
      ls₀ ≠ [] → ∃ c ∈ CNF.tseitinFormula ends χ, c ∈ ls₀ := by
    intro ls₀ hpf₀
    induction hpf₀ with
    | nil => exact fun h => absurd rfl h
    | @mem _ c _ hc _ => exact fun _ => ⟨c, hc, List.mem_cons_self⟩
    | @resolvent _ c₁ _ _ _ h₁ _ _ _ ih₀ =>
      intro _
      obtain ⟨c, hcφ, hcls⟩ := ih₀ (List.ne_nil_of_mem h₁)
      exact ⟨c, hcφ, List.mem_cons_of_mem _ hcls⟩
  obtain ⟨c, hcφ, hcls⟩ := hmem_ax hpf (List.ne_nil_of_mem hnil)
  have hc0 : c.toFinset = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hwidth c hcls))
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hcφ
  obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
  have hsub : ∀ x : V, x = v := fun x => by
    obtain ⟨p⟩ := hG.preconnected v x
    cases p with
    | nil => rfl
    | @cons _ u _ hvu _ =>
      obtain ⟨⟨e, heends⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hvu
      have hmem : (e, !y e) ∈ Clause.exclude (incidence ends v) y :=
        Clause.mem_exclude.2 ⟨(mem_incidence_of_ends_eq heends).2 ⟨Or.inl rfl, hne⟩, rfl⟩
      exact absurd (hc0 ▸ List.mem_toFinset.2 hmem) (Finset.notMem_empty _)
  have hGbot : toSimpleGraph ends = ⊥ := by
    ext x y
    simp [hsub x, hsub y]
  rw [hGbot, SimpleGraph.treewidth_bot] at htw
  omega

private theorem exists_mid_μOn_of_isProof {ends : E → Sym2 V} {χ : V → Bool} {W : Finset V}
    {w : ℕ} (hw_pos : 1 ≤ w) {ls : List (Clause E)}
    (hpf : (CNF.tseitinFormula ends χ).IsProof ls) :
    (∀ c ∈ ls, μOn ends χ W c ≤ w) ∨
      ∃ c ∈ ls, w < μOn ends χ W c ∧ μOn ends χ W c ≤ 2 * w := by
  induction hpf with
  | nil => exact Or.inl (by simp)
  | @mem ls' c _ hc ih =>
    refine ih.elim (fun hall => ?_) fun ⟨d, hd, hd'⟩ =>
      Or.inr ⟨d, List.mem_cons_of_mem _ hd, hd'⟩
    obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc
    have hμ1 : μOn ends χ W c ≤ 1 :=
      (μOn_le fun σ hσ => (CNF.eval_eq_true_iff σ _).1
        ((CNF.eval_parityOnEq_eq_true_iff _ _ σ).2 (hσ v (Finset.mem_singleton_self v))) c hv).trans
        ((Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_singleton v).le)
    exact Or.inl (List.forall_mem_cons.2 ⟨hμ1.trans hw_pos, hall⟩)
  | @resolvent ls' c₁ c₂ e hp h₁ h₂ _ _ ih =>
    refine ih.elim (fun hall => ?_) fun ⟨d, hd, hd'⟩ =>
      Or.inr ⟨d, List.mem_cons_of_mem _ hd, hd'⟩
    obtain ⟨S₁, hS₁W, hi₁, -⟩ :=
      exists_min_of_implies_univ (W := W) (implies_univ_of_isProof hp h₁)
    obtain ⟨S₂, hS₂W, hi₂, -⟩ :=
      exists_min_of_implies_univ (W := W) (implies_univ_of_isProof hp h₂)
    have hsub : μOn ends χ W (c₁.resolvent c₂ e) ≤ μOn ends χ W c₁ + μOn ends χ W c₂ := by
      rw [← hS₁W, ← hS₂W]
      exact (μOn_le (hi₁.resolvent hi₂ e)).trans
        (by rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _)
    have h1 := hall c₁ h₁
    have h2 := hall c₂ h₂
    by_cases hw : μOn ends χ W (c₁.resolvent c₂ e) ≤ w
    · exact Or.inl (List.forall_mem_cons.2 ⟨hw, hall⟩)
    · exact Or.inr ⟨_, List.mem_cons_self, by omega, by omega⟩

/-- **Unconditional Resolution width lower bound in terms of treewidth**, following
[ItsyksonSmirnov2026]: on every connected finite multigraph `ends` (with no degree or
bridgelessness restriction), every Resolution refutation of `CNF.tseitinFormula ends χ` of width
`w` satisfies `(toSimpleGraph ends).treewidth ≤ 4 * w`. -/
theorem treewidth_le_four_mul_of_refutableInWidth {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {w : ℕ}
    (h : (CNF.tseitinFormula ends χ).RefutableInWidth w) :
    (toSimpleGraph ends).treewidth ≤ 4 * w := by
  classical
  by_contra! hlt
  obtain ⟨W, hW⟩ := SimpleGraph.exists_isInseparable_of_lt_treewidth hlt
  have hw_pos : 1 ≤ w := one_le_width_of_pos_treewidth hG h (by omega)
  obtain ⟨ls, hpf, hnil, hwidth⟩ := h
  rcases exists_mid_μOn_of_isProof (W := W) hw_pos hpf with hall | ⟨c, hc, hlo, hhi⟩
  · obtain ⟨S, hSW, himp, -⟩ :=
      exists_min_of_implies_univ (W := W) (implies_univ_of_isProof hpf hnil)
    have hSuniv : S = Finset.univ := by
      by_contra hne
      obtain ⟨σ, hσ⟩ := exists_forall_mem_parityOn_incidence_eq hG χ hne
      exact Bool.false_ne_true (himp σ hσ)
    have hle := hall [] hnil
    rw [← hSW, hSuniv, Finset.univ_inter, hW.1] at hle
    omega
  · obtain ⟨S, hSW, himp, hmin⟩ :=
      exists_min_of_implies_univ (W := W) (implies_univ_of_isProof hpf hc)
    have hcut_sub : edgeCut ends S ⊆ CNF.clauseVars c := fun e he => by
      obtain ⟨b, hb⟩ := exists_mem_of_mem_edgeCut himp hmin he
      exact CNF.fst_mem_clauseVars hb
    have hcut_le : (edgeCut ends S).card ≤ w :=
      (Finset.card_le_card hcut_sub).trans (Finset.card_image_le.trans (hwidth c hc))
    exact absurd hcut_le
      (not_le.2 (lt_card_edgeCut_of_isInseparable hW (hSW.symm ▸ hlo) (hSW.symm ▸ hhi)))

/-- **Clause-space lower bound via treewidth**: on every connected multigraph of max degree `Δ`,
every Resolution refutation of `tseitinFormula ends χ` in clause space `s` satisfies the
`ℕ`-truncated bound `tw(G) ≤ 4 * (s + Δ - 3)`. When `s + Δ < 3`, Lean's truncated `ℕ`-subtraction
gives `4 * (s + Δ - 3) = 0`, which still holds because `h.refutableInWidth` yields refutation
width `0` and forces `tw(G) = 0`; when `3 ≤ s + Δ`, this is `tw(G) + 12 ≤ 4 * (s + Δ)`. -/
theorem treewidth_le_of_refutableInSpace {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {Δ s : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ)
    (h : (CNF.tseitinFormula ends χ).RefutableInSpace s) :
    (toSimpleGraph ends).treewidth ≤ 4 * (s + Δ - 3) :=
  treewidth_le_four_mul_of_refutableInWidth hG <| h.refutableInWidth fun _ hc =>
    (List.toFinset_card_le _).trans (CNF.length_le_of_mem_tseitinFormula hΔ hc)

/-- **Total-space lower bound via treewidth**: on every connected multigraph of max degree `Δ`,
every Resolution refutation of `tseitinFormula ends χ` in total space `t` satisfies
`tw(G) ≤ 4 * (2 * Δ + Nat.sqrt (8 * t))`. -/
theorem treewidth_le_of_refutableInTotalSpace {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {Δ t : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ)
    (h : (CNF.tseitinFormula ends χ).RefutableInTotalSpace t) :
    (toSimpleGraph ends).treewidth ≤ 4 * (2 * Δ + Nat.sqrt (8 * t)) :=
  treewidth_le_four_mul_of_refutableInWidth hG <| h.refutableInWidth fun _ hc =>
    (List.toFinset_card_le _).trans (CNF.length_le_of_mem_tseitinFormula hΔ hc)

/-- **Exponential tree-like Resolution size lower bound via treewidth**: on every connected
multigraph of max degree `Δ`, every tree-like refutation `d` of `tseitinFormula ends χ` satisfies
`2 ^ ((tw(G) + 3) / 4 - Δ) ≤ d.size + 1`. -/
theorem two_pow_treewidth_le_treeLike_size {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {Δ : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ)
    (d : (CNF.tseitinFormula ends χ).Derivation []) :
    2 ^ (((toSimpleGraph ends).treewidth + 3) / 4 - Δ) ≤ d.size + 1 := by
  by_cases hpos : ((toSimpleGraph ends).treewidth + 3) / 4 - Δ = 0
  · rw [hpos, pow_zero]; omega
  · refine d.two_pow_le_size_add_one fun hspace => ?_
    have htw := treewidth_le_of_refutableInSpace hG hΔ hspace
    omega

/-- **Ben-Sasson–Wigderson size lower bound via treewidth** on any connected multigraph `ends`
with max degree `Δ` and `Δ + 2 ≤ (tw(G) + 3) / 4`. -/
theorem exp_treewidth_le_of_refutableInSize {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (toSimpleGraph ends).Connected) {Δ N s : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ) (hN : Fintype.card E ≤ N)
    (hke : Δ + 2 ≤ ((toSimpleGraph ends).treewidth + 3) / 4)
    (hs : (CNF.tseitinFormula ends χ).RefutableInSize s) :
    Real.exp (((((toSimpleGraph ends).treewidth + 3) / 4 : ℕ) - Δ - 2 : ℝ) ^ 2 / (8 * N)) ≤ s :=
  CNF.exp_le_of_refutableInSize
    (fun c hc => (List.toFinset_card_le c).trans (CNF.length_le_of_mem_tseitinFormula hΔ hc))
    (CNF.card_toFinset_vars_tseitinFormula_le.trans hN)
    (fun w hw => by have := treewidth_le_four_mul_of_refutableInWidth hG hw; omega)
    hke hs

end WidthBounds

/-! ### 2. Connected-subgraph monotonicity for general and regular Resolution -/

section SubgraphMonotonicity

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Helper: if every clause of `φ₁` contains a clause of `φ₂` as a subset of literals, then any
general Resolution refutation of `φ₁` yields one of `φ₂` of at most the same size. -/
private theorem refutableInSize_of_subsumed {W : Type*} [DecidableEq W]
    {φ₁ φ₂ : CNF W} {s : ℕ} (hsub : ∀ c ∈ φ₁, ∃ d ∈ φ₂, ∀ l ∈ d, l ∈ c)
    (h : φ₁.RefutableInSize s) : φ₂.RefutableInSize s := by
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  have htr : ∀ {ls : List (Clause W)}, φ₁.IsProof ls →
      ∃ ls' : List (Clause W), φ₂.IsProof ls' ∧ ls'.length ≤ ls.length ∧
        ∀ c ∈ ls, ∃ c' ∈ ls', ∀ l ∈ c', l ∈ c := by
    intro ls hpf
    induction hpf with
    | nil => exact ⟨[], .nil, le_rfl, by simp⟩
    | @mem _ c _ hc ih =>
      obtain ⟨ls', hp', hlen', hmap⟩ := ih
      obtain ⟨d, hd, hdc⟩ := hsub c hc
      refine ⟨d :: ls', hp'.mem hd, Nat.succ_le_succ hlen', List.forall_mem_cons.2
        ⟨⟨d, List.mem_cons_self, hdc⟩, fun x hx => ?_⟩⟩
      obtain ⟨c', hc', hsub'⟩ := hmap x hx
      exact ⟨c', List.mem_cons_of_mem d hc', hsub'⟩
    | @resolvent _ c₁ c₂ v _ h₁ h₂ _ _ ih =>
      obtain ⟨ls', hp', hlen', hmap⟩ := ih
      obtain ⟨d₁, hd₁, hsub₁⟩ := hmap c₁ h₁
      obtain ⟨d₂, hd₂, hsub₂⟩ := hmap c₂ h₂
      by_cases hv₁ : (v, true) ∈ d₁
      · by_cases hv₂ : (v, false) ∈ d₂
        · refine ⟨d₁.resolvent d₂ v :: ls', hp'.resolvent v hd₁ hd₂ hv₁ hv₂,
            Nat.succ_le_succ hlen', List.forall_mem_cons.2
              ⟨⟨_, List.mem_cons_self, Clause.resolvent_subset_resolvent hsub₁ hsub₂⟩,
               fun x hx => ?_⟩⟩
          obtain ⟨c', hc', hsub'⟩ := hmap x hx
          exact ⟨c', List.mem_cons_of_mem _ hc', hsub'⟩
        · exact ⟨ls', hp', hlen'.trans (Nat.le_succ _), List.forall_mem_cons.2
            ⟨⟨d₂, hd₂, Clause.subset_resolvent_right hsub₂ hv₂⟩, hmap⟩⟩
      · exact ⟨ls', hp', hlen'.trans (Nat.le_succ _), List.forall_mem_cons.2
          ⟨⟨d₁, hd₁, Clause.subset_resolvent_left hsub₁ hv₁⟩, hmap⟩⟩
  obtain ⟨ls', hp', hlen', hmap⟩ := htr hpf
  obtain ⟨c', hc', hsub'⟩ := hmap [] hnil
  have hc'_nil : c' = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil (hsub' l hl)
  exact ⟨ls', hp', hc'_nil ▸ hc', hlen'.trans hlen⟩

private theorem parityOn_univ_eq_true_of_refutableInSize {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) {χ : V → Bool} {s : ℕ}
    (h : (CNF.tseitinFormula ends χ).RefutableInSize s) :
    Cslib.parityOn Finset.univ χ = true := by
  by_contra hne
  obtain ⟨σ, hσ⟩ := (CNF.satisfiable_tseitinFormula_iff hG).2 (Bool.eq_false_iff.2 hne)
  obtain ⟨_, hpf, hnil, -⟩ := h
  exact Bool.false_ne_true ((hpf.derives hnil).eval_eq_true hσ)

/-- Restrict a Read-Once `DecisionDAG` to edge subset `ES`, fixing all variables outside `ES`
according to `fixVal : E → Bool` and remapping leaf outputs via `mapLeaf`. -/
private def restrictDecisionTarget {E α β : Type*} [DecidableEq E]
    (D : DecisionDAG E α) (ES : Finset E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β)
    (i : Fin D.size) : DecisionStep {e // e ∈ ES} β i.val × { t : Fin D.size // t.val ≤ i.val } :=
  match D.step i with
  | .leaf a => (.leaf (mapLeaf a), ⟨i, le_rfl⟩)
  | .branch e zero one =>
    let tz := (restrictDecisionTarget D ES fixVal mapLeaf b₀
      ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩).2
    let to_ := (restrictDecisionTarget D ES fixVal mapLeaf b₀
      ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩).2
    if he : e ∈ ES then
      (.branch ⟨e, he⟩
        ⟨tz.val.val, Nat.lt_of_le_of_lt tz.property zero.isLt⟩
        ⟨to_.val.val, Nat.lt_of_le_of_lt to_.property one.isLt⟩,
       ⟨i, le_rfl⟩)
    else if fixVal e then
      (.leaf b₀, ⟨to_.val, Nat.le_trans to_.property (Nat.le_of_lt one.isLt)⟩)
    else
      (.leaf b₀, ⟨tz.val, Nat.le_trans tz.property (Nat.le_of_lt zero.isLt)⟩)
termination_by i.val

/-- Restricted `DecisionDAG` on `{e // e ∈ ES}` of the exact same size `D.size`. -/
private def restrictDecisionDAG {E α β : Type*} [DecidableEq E]
    (D : DecisionDAG E α) (ES : Finset E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β) :
    DecisionDAG {e // e ∈ ES} β where
  size := D.size
  step i := (restrictDecisionTarget D ES fixVal mapLeaf b₀ i).1
  start := (restrictDecisionTarget D ES fixVal mapLeaf b₀ D.start).2.val

private theorem restrictDecisionDAG_eval {E α β : Type*} [DecidableEq E]
    (D : DecisionDAG E α) (ES : Finset E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β)
    (σ' : {e // e ∈ ES} → Bool) :
    let σ : E → Bool := fun e => if he : e ∈ ES then σ' ⟨e, he⟩ else fixVal e
    ∀ i : Fin D.size,
      (restrictDecisionDAG D ES fixVal mapLeaf b₀).evalFrom
        (restrictDecisionTarget D ES fixVal mapLeaf b₀ i).2.val σ' =
        mapLeaf (D.evalFrom i σ) := by
  intro σ i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    let D' := restrictDecisionDAG D ES fixVal mapLeaf b₀
    change decisionDAGEval D'.step (restrictDecisionTarget D ES fixVal mapLeaf b₀ i).2.val σ' =
      mapLeaf (decisionDAGEval D.step i σ)
    have hdef := restrictDecisionTarget.eq_def D ES fixVal mapLeaf b₀ i
    cases hst : D.step i with
    | leaf a =>
      simp only [hst] at hdef
      rw [show (restrictDecisionTarget D ES fixVal mapLeaf b₀ i).2.val = i from
        congrArg (fun p => p.2.val) hdef,
        decisionDAGEval_leaf D'.step (congrArg Prod.fst hdef), decisionDAGEval_leaf D.step hst]
    | branch e zero one =>
      simp only [hst] at hdef
      rw [decisionDAGEval_branch D.step hst]
      by_cases he : e ∈ ES
      · simp only [he, ↓reduceDIte] at hdef
        rw [show (restrictDecisionTarget D ES fixVal mapLeaf b₀ i).2.val = i from
          congrArg (fun p => p.2.val) hdef, decisionDAGEval_branch D'.step (congrArg Prod.fst hdef)]
        simp only [σ, he, ↓reduceDIte]
        split_ifs
        · exact ih ⟨one.val, one.isLt.trans i.isLt⟩ one.isLt
        · exact ih ⟨zero.val, zero.isLt.trans i.isLt⟩ zero.isLt
      · simp only [he, ↓reduceDIte] at hdef
        simp only [σ, he, ↓reduceDIte]
        cases hf : fixVal e <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdef ⊢ <;>
          rw [congrArg (fun p => p.2.val) hdef]
        · exact ih ⟨zero.val, zero.isLt.trans i.isLt⟩ zero.isLt
        · exact ih ⟨one.val, one.isLt.trans i.isLt⟩ one.isLt

private theorem restrictDecisionDAG_isReadOnce {E α β : Type*} [DecidableEq E]
    (D : DecisionDAG E α) (ES : Finset E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β)
    (hro : D.IsReadOnce) :
    (restrictDecisionDAG D ES fixVal mapLeaf b₀).IsReadOnce := by
  let D' := restrictDecisionDAG D ES fixVal mapLeaf b₀
  let t (i : Fin D.size) := (restrictDecisionTarget D ES fixVal mapLeaf b₀ i).2.val
  have hlift : ∀ (i : Fin D.size) (k : Fin D'.size), k = t i →
      ∀ vs : List {e // e ∈ ES}, D'.Path k vs →
        ∃ ws : List E, D.Path i ws ∧ List.Sublist (vs.map Subtype.val) ws := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      intro k hk vs hp
      have hdef := restrictDecisionTarget.eq_def D ES fixVal mapLeaf b₀ i
      cases hst : D.step i with
      | leaf a =>
        simp only [hst] at hdef
        have hki : k = i := hk.trans (congrArg (fun p => p.2.val) hdef)
        have hstep : D'.step k = .leaf (mapLeaf a) := hki ▸ congrArg Prod.fst hdef
        cases hp with
        | leaf _ => exact ⟨[], .leaf hst, .slnil⟩
        | branch_zero hm _ => rw [hstep] at hm; cases hm
        | branch_one hm _ => rw [hstep] at hm; cases hm
      | branch e zero one =>
        simp only [hst] at hdef
        by_cases he : e ∈ ES
        · simp only [he, ↓reduceDIte] at hdef
          have hki : k = i := hk.trans (congrArg (fun p => p.2.val) hdef)
          subst hki
          have hstep : D'.step k = _ := congrArg Prod.fst hdef
          cases hp with
          | leaf hm => rw [hstep] at hm; cases hm
          | @branch_zero _ _ l' _ vs' hm hp' =>
            rw [hstep] at hm
            injection hm with hveq hleq _
            subst hveq
            obtain ⟨ws, hws, hsub⟩ := ih ⟨zero.val, zero.isLt.trans k.isLt⟩ zero.isLt _
              (Fin.ext (congrArg Fin.val hleq).symm) vs' hp'
            exact ⟨e :: ws, .branch_zero hst hws, List.Sublist.cons_cons e hsub⟩
          | @branch_one _ _ _ r' vs' hm hp' =>
            rw [hstep] at hm
            injection hm with hveq _ hreq
            subst hveq
            obtain ⟨ws, hws, hsub⟩ := ih ⟨one.val, one.isLt.trans k.isLt⟩ one.isLt _
              (Fin.ext (congrArg Fin.val hreq).symm) vs' hp'
            exact ⟨e :: ws, .branch_one hst hws, List.Sublist.cons_cons e hsub⟩
        · simp only [he, ↓reduceDIte] at hdef
          cases hf : fixVal e
          · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdef
            obtain ⟨ws, hws, hsub⟩ := ih ⟨zero.val, zero.isLt.trans i.isLt⟩ zero.isLt k
              (hk.trans (congrArg (fun p => p.2.val) hdef)) vs hp
            exact ⟨e :: ws, .branch_zero hst hws, List.Sublist.cons e hsub⟩
          · simp only [hf, ↓reduceIte] at hdef
            obtain ⟨ws, hws, hsub⟩ := ih ⟨one.val, one.isLt.trans i.isLt⟩ one.isLt k
              (hk.trans (congrArg (fun p => p.2.val) hdef)) vs hp
            exact ⟨e :: ws, .branch_one hst hws, List.Sublist.cons e hsub⟩
  intro vs hp
  obtain ⟨ws, hws, hsub⟩ := hlift D.start D'.start rfl vs hp
  exact List.Nodup.of_map Subtype.val ((hro ws hws).sublist hsub)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Contracting a nonempty subset `S` to `none` and dropping internal edges `ES` preserves
connectedness. -/
private theorem connected_contract_complement {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) {S : Finset V} (hSne : S.Nonempty) {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) :
    let proj : V → Option {v : V // v ∉ S} := fun v => if hv : v ∈ S then none else some ⟨v, hv⟩
    (toSimpleGraph (fun e : {e : E // e ∉ ES} => (ends e.val).map proj)).Connected := by
  intro proj
  have : Nonempty (Option {v : V // v ∉ S}) := ⟨none⟩
  have hwalk : ∀ {a b : V}, (toSimpleGraph ends).Walk a b →
      (toSimpleGraph (fun e : {e : E // e ∉ ES} => (ends e.val).map proj)).Reachable
        (proj a) (proj b) := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u w _ huw _ ih =>
      obtain ⟨⟨e, heends⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).1 huw
      by_cases hpeq : proj u = proj w
      · exact hpeq ▸ ih
      · have heNotES : e ∉ ES := fun heES =>
          hpeq (by simp [proj, hES e heES u (heends ▸ Sym2.mem_mk_left u w),
            hES e heES w (heends ▸ Sym2.mem_mk_right u w)])
        have hadj : (toSimpleGraph (fun e : {e : E // e ∉ ES} => (ends e.val).map proj)).Adj
            (proj u) (proj w) :=
          (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨⟨e, heNotES⟩, by dsimp only; rw [heends]; rfl⟩, hpeq⟩
        exact hadj.reachable.trans ih
  have htoNone : ∀ z : Option {v : V // v ∉ S},
      (toSimpleGraph (fun e : {e : E // e ∉ ES} => (ends e.val).map proj)).Reachable z none := by
    rintro (_ | ⟨v, hv⟩)
    · exact SimpleGraph.Reachable.refl none
    · obtain ⟨s₀, hs₀⟩ := hSne
      obtain ⟨p⟩ := hG.preconnected v s₀
      simpa [proj, hv, hs₀] using hwalk p
  exact SimpleGraph.Connected.mk fun x y => (htoNone x).trans (htoNone y).symm

omit [Fintype V] in
private theorem parityOn_incidence_contract_eq {ends : E → Sym2 V}
    {S : Finset V} {ES : Finset E} (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S)
    (σ' : {e : E // e ∉ ES} → Bool) {v : V} (hv : v ∉ S) :
    let proj : V → Option {v : V // v ∉ S} := fun v => if hv : v ∈ S then none else some ⟨v, hv⟩
    let ends' : {e : E // e ∉ ES} → Sym2 (Option {v : V // v ∉ S}) :=
      fun e => (ends e.val).map proj
    let αOut : E → Bool := fun e => if he : e ∈ ES then false else σ' ⟨e, he⟩
    Cslib.parityOn (incidence ends v) αOut =
      Cslib.parityOn (incidence ends' (some ⟨v, hv⟩)) σ' := by
  classical
  intro proj ends' αOut
  have hproj_iff : ∀ x : V, proj x = some ⟨v, hv⟩ ↔ x = v := fun x => by
    by_cases hxS : x ∈ S
    · simp [proj, hxS, show x ≠ v from fun h => hv (h ▸ hxS)]
    · simp [proj, hxS]
  have hmem_iff : ∀ e : {e : E // e ∉ ES},
      e ∈ incidence ends' (some ⟨v, hv⟩) ↔ e.val ∈ incidence ends v := fun e => by
    induction hab : ends e.val using Sym2.ind with
    | _ a b =>
      have hab' : ends' e = s(proj a, proj b) := by simp [ends', hab]
      rw [mem_incidence_of_ends_eq hab', mem_incidence_of_ends_eq hab]
      grind
  simp only [Cslib.parityOn_eq_sum]
  refine Finset.sum_bij (fun e he => ⟨e, fun heES => hv (hES e heES v (mem_incidence.1 he).1)⟩)
    (fun e he => (hmem_iff _).2 he) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun e he => ⟨e.val, (hmem_iff e).1 he, rfl⟩)
    (fun e he => dite_eq_right fun heES => hv (hES e heES v (mem_incidence.1 he).1))

omit [DecidableEq E] in
/-- **External-vertex satisfaction lemma**: given a connected multigraph `ends : E → Sym2 V` with
odd total charge `χ` and any nonempty vertex subset `S` with internal edge set `ES`, there exist
an external assignment `αOut` vanishing on `ES` and an odd induced charge `χS` on `S`. -/
private theorem exists_external_odd_charge {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {χ : V → Bool} (hodd : Cslib.parityOn Finset.univ χ = true)
    {S : Finset V} (hSne : S.Nonempty) {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) :
    ∃ (αOut : E → Bool) (χS : {v // v ∈ S} → Bool),
      (∀ e ∈ ES, αOut e = false) ∧
      (∀ v : V, v ∉ S → Cslib.parityOn (incidence ends v) αOut = χ v) ∧
      (∀ v : {v // v ∈ S}, χS v = (χ v.val ^^ Cslib.parityOn (incidence ends v.val) αOut)) ∧
      Cslib.parityOn Finset.univ χS = true := by
  classical
  let proj (v : V) : Option {v : V // v ∉ S} := if hv : v ∈ S then none else some ⟨v, hv⟩
  let χ' : Option {v : V // v ∉ S} → Bool := fun o => o.elim false fun v => χ v.val
  obtain ⟨σ', hσ'⟩ :=
    exists_forall_parityOn_incidence_eq (connected_contract_complement hG hSne hES) χ' none
  let αOut : E → Bool := fun e => if he : e ∈ ES then false else σ' ⟨e, he⟩
  have hαext : ∀ v : V, v ∉ S → Cslib.parityOn (incidence ends v) αOut = χ v := fun v hv => by
    rw [parityOn_incidence_contract_eq hES σ' hv, hσ' (some ⟨v, hv⟩)]
    simp [χ']
  let f : V → Bool := fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut
  have hsplit : Cslib.parityOn Finset.univ f = true := by
    have hadd : f = χ + fun v => Cslib.parityOn (incidence ends v) αOut := rfl
    rw [hadd, Cslib.parityOn_add, hodd, parityOn_univ_parityOn_incidence_eq_false]
    rfl
  rw [← Finset.union_compl S, Cslib.parityOn_union disjoint_compl_right] at hsplit
  have hcompl : Cslib.parityOn Sᶜ f = false := by
    rw [Cslib.parityOn_eq_sum]
    exact Finset.sum_eq_zero fun v hv => by
      rw [show f v = false by simp [f, hαext v (Finset.mem_compl.1 hv)]]
      rfl
  refine ⟨αOut, fun v => f v.val, fun e he => dite_eq_left he, hαext, fun _ => rfl, ?_⟩
  rw [Cslib.parityOn_eq_sum, Finset.sum_coe_sort S f, ← Cslib.parityOn_eq_sum]
  simpa [hcompl] using hsplit

omit [Fintype V] in
/-- Project a wrong-parity vertex clause of `tseitinFormula ends χ` whose assignment agrees with
`αOut` outside `ES` onto a clause of `tseitinFormula (subgraphEnds hES) χS`. -/
private theorem exists_subgraph_clause_of_agree {ends : E → Sym2 V} {χ : V → Bool}
    {S : Finset V} {ES : Finset E} (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S)
    {αOut : E → Bool} {χS : {v // v ∈ S} → Bool}
    (hαES : ∀ e ∈ ES, αOut e = false)
    (hαext : ∀ v : V, v ∉ S → Cslib.parityOn (incidence ends v) αOut = χ v)
    (hχS : ∀ v : {v // v ∈ S}, χS v = (χ v.val ^^ Cslib.parityOn (incidence ends v.val) αOut))
    {v : V} {g : E → Bool}
    (hg_neq : Cslib.parityOn (incidence ends v) g ≠ χ v)
    (hagree_out : ∀ e ∈ incidence ends v, e ∉ ES → g e = αOut e) :
    ∃ (hvS : v ∈ S) (A' : Finset {e // e ∈ ES}),
      Clause.exclude (incidence (subgraphEnds hES) ⟨v, hvS⟩) (fun e => decide (e ∈ A')) ∈
        CNF.tseitinFormula (subgraphEnds hES) χS ∧
      ∀ e ∈ incidence (subgraphEnds hES) ⟨v, hvS⟩, decide (e ∈ A') = g e.val := by
  classical
  have hvS : v ∈ S := by
    by_contra hvnot
    have heq := Cslib.parityOn_congr fun e he =>
      hagree_out e he fun heES => hvnot (hES e heES v (mem_incidence.1 he).1)
    exact hg_neq (heq.trans (hαext v hvnot))
  have hpart : incidence ends v = (incidence ends v ∩ ES) ∪ (incidence ends v \ ES) := by
    ext e
    by_cases e ∈ ES <;> simp
  have hdisj : Disjoint (incidence ends v ∩ ES) (incidence ends v \ ES) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
  have hout_eq : Cslib.parityOn (incidence ends v \ ES) g =
      Cslib.parityOn (incidence ends v \ ES) αOut :=
    Cslib.parityOn_congr fun e he =>
      hagree_out e (Finset.mem_sdiff.1 he).1 (Finset.mem_sdiff.1 he).2
  let A' : Finset {e // e ∈ ES} :=
    (incidence (subgraphEnds hES) ⟨v, hvS⟩).filter fun e => g e.val = true
  have hin_eq : Cslib.parityOn (incidence ends v ∩ ES) g =
      Cslib.parityOn (incidence (subgraphEnds hES) ⟨v, hvS⟩) (fun e => decide (e ∈ A')) := by
    simp only [Cslib.parityOn_eq_sum]
    refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_inter.1 he).2⟩)
      (fun e he => (mem_incidence_subgraphEnds hES ⟨v, hvS⟩ _).2 (Finset.mem_inter.1 he).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨e, heES⟩ heinc => ⟨e, Finset.mem_inter.2
        ⟨(mem_incidence_subgraphEnds hES ⟨v, hvS⟩ ⟨e, heES⟩).1 heinc, heES⟩, rfl⟩)
      (fun e he => by
        simp [A', (mem_incidence_subgraphEnds hES ⟨v, hvS⟩ ⟨e, (Finset.mem_inter.1 he).2⟩).2
          (Finset.mem_inter.1 he).1])
  have hα_out : Cslib.parityOn (incidence ends v) αOut =
      Cslib.parityOn (incidence ends v \ ES) αOut := by
    have hzero : Cslib.parityOn (incidence ends v ∩ ES) αOut = false :=
      (Cslib.parityOn_eq_sum _ _).trans (sum_eq_zero fun e he => hαES e (mem_inter.1 he).2)
    conv_lhs => rw [hpart]
    rw [Cslib.parityOn_union hdisj, hzero, Bool.false_xor]
  have hA'neq : Cslib.parityOn (incidence (subgraphEnds hES) ⟨v, hvS⟩)
      (fun e => decide (e ∈ A')) ≠ χS ⟨v, hvS⟩ := fun heq => hg_neq <| by
    rw [hpart, Cslib.parityOn_union hdisj, hin_eq, heq, hχS ⟨v, hvS⟩, hout_eq, hα_out]
    cases χ v <;> cases Cslib.parityOn (incidence ends v \ ES) αOut <;> rfl
  refine ⟨hvS, A', CNF.mem_tseitinFormula.2 ⟨⟨v, hvS⟩, ?_⟩, fun e he => by simp [A', he]⟩
  simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_powerset]
  exact ⟨A', ⟨Finset.filter_subset _ _, hA'neq⟩, rfl⟩

/-- **Subgraph monotonicity for general Resolution**: if `ends` is a connected multigraph and `S`
is a nonempty vertex subset with internal edge subset `ES`, then any Resolution refutation of
`tseitinFormula ends χ` of size `s` restricts to a Resolution refutation of
`tseitinFormula (subgraphEnds hES) χS` of size `s` for some odd charge `χS` on `S`. -/
theorem refutableInSize_of_subgraph {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {χ : V → Bool} {S : Finset V} (hSne : S.Nonempty) {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) {s : ℕ}
    (h : (CNF.tseitinFormula ends χ).RefutableInSize s) :
    ∃ χS : {v // v ∈ S} → Bool, Cslib.parityOn Finset.univ χS = true ∧
      (CNF.tseitinFormula (subgraphEnds hES) χS).RefutableInSize s := by
  classical
  obtain ⟨αOut, χS, hαES, hαext, hχS, hoddS'⟩ :=
    exists_external_odd_charge hG (parityOn_univ_eq_true_of_refutableInSize hG h) hSne hES
  refine ⟨χS, hoddS', ?_⟩
  let ρ : E → Option Bool := fun e => if e ∈ ES then none else some (αOut e)
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  obtain ⟨ls', hpf', hsub_nil, ks, hks, -, hF2⟩ := hpf.restrictBy ρ
  obtain ⟨c0, hc0, hc0_sub⟩ := hsub_nil [] hnil (by simp)
  have hres_size : ((CNF.tseitinFormula ends χ).restrictBy ρ).RefutableInSize s :=
    ⟨ls', hpf', List.sublist_nil.1 hc0_sub ▸ hc0, hF2.length_eq.le.trans (hks.length_le.trans hlen)⟩
  refine (refutableInSize_of_subsumed (fun c hc => ?_) hres_size).of_relabel Subtype.val_injective
  obtain ⟨c₀, hc₀, hnsat, rfl⟩ := CNF.mem_restrictBy.1 hc
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc₀
  simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_powerset] at hv
  obtain ⟨A, ⟨_, hAneq⟩, rfl⟩ := hv
  have hagree_out : ∀ e ∈ incidence ends v, e ∉ ES → decide (e ∈ A) = αOut e := by
    intro e he heES
    have hne := hnsat (e, !decide (e ∈ A)) (Clause.mem_exclude.2 ⟨he, rfl⟩)
    simp only [ρ, heES, ↓reduceIte, ne_eq, Option.some.injEq] at hne
    revert hne
    cases decide (e ∈ A) <;> cases αOut e <;> decide
  obtain ⟨hvS, A', hcl_mem, hval⟩ :=
    exists_subgraph_clause_of_agree hES hαES hαext hχS hAneq hagree_out
  refine ⟨Clause.relabel Subtype.val (Clause.exclude (incidence (subgraphEnds hES) ⟨v, hvS⟩)
      (fun e => decide (e ∈ A'))), List.mem_map.2 ⟨_, hcl_mem, rfl⟩, fun l hl => ?_⟩
  obtain ⟨⟨⟨e, heES⟩, b⟩, hl', rfl⟩ := List.mem_map.1 hl
  have hm := Clause.mem_exclude.1 hl'
  exact List.mem_filter.2 ⟨Clause.mem_exclude.2
    ⟨(mem_incidence_subgraphEnds hES ⟨v, hvS⟩ ⟨e, heES⟩).1 hm.1,
     by dsimp at hm ⊢; rw [hm.2, hval ⟨e, heES⟩ hm.1]⟩, by simp [ρ, heES]⟩

/-- **Subgraph monotonicity for regular Resolution**: if `ends` is connected, any regular
Resolution refutation of `tseitinFormula ends χ` of size `s` restricts to a regular Resolution
refutation of `tseitinFormula (subgraphEnds hES) χS` of size `s` for some odd charge `χS` on `S`. -/
theorem regularRefutableInSize_of_subgraph {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {χ : V → Bool} {S : Finset V} (hSne : S.Nonempty) {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) {s : ℕ}
    (h : (CNF.tseitinFormula ends χ).RegularRefutableInSize s) :
    ∃ χS : {v // v ∈ S} → Bool, Cslib.parityOn Finset.univ χS = true ∧
      (CNF.tseitinFormula (subgraphEnds hES) χS).RegularRefutableInSize s := by
  classical
  obtain ⟨αOut, χS, hαES, hαext, hχS, hoddS'⟩ := exists_external_odd_charge hG
    (parityOn_univ_eq_true_of_refutableInSize hG h.refutableInSize) hSne hES
  refine ⟨χS, hoddS', ?_⟩
  obtain ⟨D, hro, hfind, hDsz⟩ :=
    (CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG _ _).1 h
  let φS := CNF.tseitinFormula (subgraphEnds hES) χS
  have hφS_ne : ∃ d₀, d₀ ∈ φS := by
    by_contra! hnone
    exact CNF.not_satisfiable_tseitinFormula hoddS'
      ⟨fun _ => false, (CNF.eval_eq_true_iff _ _).2 fun c hc => absurd hc (hnone c)⟩
  obtain ⟨d₀, -⟩ := hφS_ne
  let mapLeaf (c : Clause E) : Clause {e // e ∈ ES} :=
    if h : ∃ d ∈ φS, ∀ l ∈ d, (l.1.val, l.2) ∈ c then Classical.choose h else d₀
  rw [CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG]
  refine ⟨restrictDecisionDAG D ES αOut mapLeaf d₀,
    restrictDecisionDAG_isReadOnce D ES αOut mapLeaf d₀ hro, fun σ' => ?_, hDsz⟩
  let σ : E → Bool := fun e => if he : e ∈ ES then σ' ⟨e, he⟩ else αOut e
  have hev : (restrictDecisionDAG D ES αOut mapLeaf d₀).eval σ' = mapLeaf (D.eval σ) :=
    restrictDecisionDAG_eval D ES αOut mapLeaf d₀ σ' D.start
  obtain ⟨hc_mem, hc_false⟩ := hfind σ
  have hex_d : ∃ d ∈ φS, ∀ l ∈ d, (l.1.val, l.2) ∈ D.eval σ := by
    obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc_mem
    simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_powerset] at hv
    obtain ⟨A, ⟨_, hAneq⟩, hc_eq⟩ := hv
    have hσy : ∀ e ∈ incidence ends v, σ e = decide (e ∈ A) := fun e he => by
      by_contra hne
      have ht : (D.eval σ).eval σ = true := by
        rw [← hc_eq, Clause.eval_exclude_eq_true_iff]
        exact ⟨e, he, hne⟩
      exact Bool.false_ne_true (hc_false.symm.trans ht)
    have hσ_neq : Cslib.parityOn (incidence ends v) σ ≠ χ v := by
      rwa [Cslib.parityOn_congr fun e he => hσy e he]
    obtain ⟨hvS, A', hcl_mem, hval⟩ :=
      exists_subgraph_clause_of_agree hES hαES hαext hχS hσ_neq fun e _ henot => by simp [σ, henot]
    refine ⟨_, hcl_mem, fun l hl => ?_⟩
    have hm := Clause.mem_exclude.1 hl
    have heinc : l.1.val ∈ incidence ends v := (mem_incidence_subgraphEnds hES ⟨v, hvS⟩ l.1).1 hm.1
    exact hc_eq ▸ Clause.mem_exclude.2 ⟨heinc, by rw [hm.2, hval l.1 hm.1, hσy l.1.val heinc]⟩
  rw [hev, show mapLeaf (D.eval σ) = Classical.choose hex_d from dite_eq_left hex_d]
  obtain ⟨hd_mem, hd_sub⟩ := Classical.choose_spec hex_d
  refine ⟨hd_mem, (Clause.eval_eq_false_iff _ _).2 fun l hl => ?_⟩
  simpa [σ, l.1.property] using
    (Clause.eval_eq_false_iff _ _).1 hc_false (l.1.val, l.2) (hd_sub l hl)

/-- **Subgraph-compressed Ben-Sasson–Wigderson lower bound**: for any connected multigraph `ends`
and any connected subgraph `(S, ES)` with max degree `Δ_H` and `Δ_H + 2 ≤ (tw(H) + 3) / 4`, every
unrestricted Resolution refutation of `tseitinFormula ends χ` has size at least
`exp (((tw(H) + 3) / 4 - Δ_H - 2)² / (8 * #ES))`. -/
theorem exp_subgraph_treewidth_le_of_refutableInSize {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) {χ : V → Bool}
    {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S)
    (hHconn : (toSimpleGraph (subgraphEnds hES)).Connected)
    {ΔH s : ℕ} (hΔH : ∀ v : {v // v ∈ S}, (incidence (subgraphEnds hES) v).card ≤ ΔH)
    (hke : ΔH + 2 ≤ ((toSimpleGraph (subgraphEnds hES)).treewidth + 3) / 4)
    (hs : (CNF.tseitinFormula ends χ).RefutableInSize s) :
    Real.exp (((((toSimpleGraph (subgraphEnds hES)).treewidth + 3) / 4 : ℕ) - ΔH - 2 : ℝ) ^ 2 /
      (8 * ES.card)) ≤ s := by
  obtain ⟨⟨v, hv⟩⟩ := hHconn.nonempty
  obtain ⟨χS, -, hs'⟩ := refutableInSize_of_subgraph hG ⟨v, hv⟩ hES hs
  exact exp_treewidth_le_of_refutableInSize hHconn hΔH (by simp) hke hs'

end SubgraphMonotonicity

/-! ### 3. Unconditional `2 ^ Ω(tw(G))` regular Resolution size lower bound -/

section RegularLowerBound

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Reachability of node `j` below node `i` along the DAG steps of `P`, tracking resolved pivots. -/
private inductive DAGReach {φ : CNF E} (P : CNF.ResolutionDAG φ) :
    Fin P.size → Fin P.size → List E → Prop
  | refl (i : Fin P.size) : DAGReach P i i []
  | left {i j : Fin P.size} {e : E} {l r : Fin i.val} {vs : List E} :
      P.step i = .resolve e l r →
      DAGReach P ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ j vs →
      DAGReach P i j (e :: vs)
  | right {i j : Fin P.size} {e : E} {l r : Fin i.val} {vs : List E} :
      P.step i = .resolve e l r →
      DAGReach P ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ j vs →
      DAGReach P i j (e :: vs)

omit [Fintype E] in
private theorem dagReach_append_path {φ : CNF E} {P : CNF.ResolutionDAG φ}
    {i j : Fin P.size} {us vs : List E}
    (hr : DAGReach P i j us) (hp : P.DAGPath j vs) : P.DAGPath i (us ++ vs) := by
  induction hr with
  | refl _ => exact hp
  | left hm _ ih => exact .resolve_left hm (ih hp)
  | right hm _ ih => exact .resolve_right hm (ih hp)

omit [Fintype E] in
private theorem dagReach_trans {φ : CNF E} {P : CNF.ResolutionDAG φ}
    {i j k : Fin P.size} {us vs : List E}
    (h1 : DAGReach P i j us) (h2 : DAGReach P j k vs) : DAGReach P i k (us ++ vs) := by
  induction h1 with
  | refl _ => exact h2
  | left hm _ ih => exact .left hm (ih h2)
  | right hm _ ih => exact .right hm (ih h2)

omit [Fintype E] in
private theorem not_mem_pre_of_step_resolve {φ : CNF E} {P : CNF.ResolutionDAG φ}
    (hreg : P.IsRegular) {u : Fin P.size} {pre : List E}
    (hpre : DAGReach P P.root u pre) {e : E} {l r : Fin u.val}
    (hm : P.step u = .resolve e l r) : e ∉ pre := by
  intro he
  obtain ⟨tail, hpath⟩ := P.toDecisionDAG.exists_path_from ⟨l.val, Nat.lt_trans l.isLt u.isLt⟩
  have htail := (P.dagPath_iff_toDecisionDAG_path _ tail).mpr hpath
  have hnd := List.nodup_append.1 (hreg _ (dagReach_append_path hpre (.resolve_left hm htail)))
  exact hnd.2.2 e he e List.mem_cons_self rfl

omit [Fintype E] in
/-- Regularity invariant: if `P` is regular and a prefix from `P.root` to `u` resolves edge set `F`,
then no edge in `F` is ever resolved below `u`, and consequently every literal `(f, b)` with
`f ∈ F` appearing in any clause reachable below `u` must survive in `P.clause u`. -/
private theorem mem_clause_of_dagReach_regular {φ : CNF E} {P : CNF.ResolutionDAG φ}
    (hreg : P.IsRegular) {u w : Fin P.size} {pre mid : List E}
    (hpre : DAGReach P P.root u pre) (hmid : DAGReach P u w mid)
    {l : Literal E} (hl : l ∈ P.clause w) (hlF : l.1 ∈ pre) : l ∈ P.clause u := by
  have hstep : ∀ {i : Fin P.size} {e : E} {l' r' : Fin i.val} {pre' : List E},
      DAGReach P P.root i pre' → P.step i = .resolve e l' r' → l.1 ∈ pre' →
      (l ∈ P.clause ⟨l'.val, Nat.lt_trans l'.isLt i.isLt⟩ ∨
        l ∈ P.clause ⟨r'.val, Nat.lt_trans r'.isLt i.isLt⟩) → l ∈ P.clause i := by
    intro i e l' r' pre' hpre' hm hlF' hlr
    have hne : l.1 ≠ e := fun heq => not_mem_pre_of_step_resolve hreg hpre' hm (heq ▸ hlF')
    rw [CNF.ResolutionDAG.clause, dagClause_resolve _ hm, Clause.mem_resolvent]
    exact hlr.elim (fun h => Or.inl ⟨h, fun he => hne (congrArg Prod.fst he)⟩)
      (fun h => Or.inr ⟨h, fun he => hne (congrArg Prod.fst he)⟩)
  induction hmid generalizing pre with
  | refl _ => exact hl
  | @left _ _ _ _ _ _ hm _ ih =>
    exact hstep hpre hm hlF
      (Or.inl (ih (dagReach_trans hpre (.left hm (.refl _))) hl (List.mem_append_left _ hlF)))
  | @right _ _ _ _ _ _ hm _ ih =>
    exact hstep hpre hm hlF
      (Or.inr (ih (dagReach_trans hpre (.right hm (.refl _))) hl (List.mem_append_left _ hlF)))

open scoped Classical in
/-- Vertices whose axioms appear as leaves reachable below node `u` in `P`. -/
private noncomputable def vertsBelow {ends : E → Sym2 V} {χ : V → Bool}
    (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) (u : Fin P.size) : Finset V :=
  Finset.univ.filter fun v =>
    ∃ (w : Fin P.size) (mid : List E) (c : Clause E),
      DAGReach P u w mid ∧ P.step w = .mem c ∧ c ∈ CNF.parityOnEq (incidence ends v) (χ v)

/-- The constraints of `vertsBelow P u` semantically imply `P.clause u`. -/
private theorem implies_vertsBelow {ends : E → Sym2 V} {χ : V → Bool}
    (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) (u : Fin P.size) :
    Implies ends χ (vertsBelow P u) (P.clause u) := by
  classical
  induction u using WellFoundedLT.induction with
  | _ u ih =>
    have hval := P.valid u
    cases hst : P.step u with
    | mem c =>
      simp only [DAGStepValid, hst] at hval
      obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hval
      have hv_mem : v ∈ vertsBelow P u :=
        Finset.mem_filter.2 ⟨Finset.mem_univ v, u, [], c, .refl u, hst, hv⟩
      intro σ hσ
      rw [CNF.ResolutionDAG.clause, dagClause_mem _ hst]
      exact (CNF.eval_eq_true_iff σ _).1
        ((CNF.eval_parityOnEq_eq_true_iff _ _ σ).2 (hσ v hv_mem)) c hv
    | resolve e l r =>
      have hmono : ∀ {j : Fin P.size} {us : List E}, DAGReach P u j us →
          vertsBelow P j ⊆ vertsBelow P u := fun hr v hv => by
        obtain ⟨-, w, mid, c, hr', hsw, hc⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ v, w, _, c, dagReach_trans hr hr', hsw, hc⟩
      rw [CNF.ResolutionDAG.clause, dagClause_resolve _ hst]
      exact ((ih ⟨l.val, l.isLt.trans u.isLt⟩ l.isLt).mono
        (hmono (.left hst (.refl _)))).resolvent
        ((ih ⟨r.val, r.isLt.trans u.isLt⟩ r.isLt).mono (hmono (.right hst (.refl _)))) e |>.mono
        (Finset.union_subset Finset.Subset.rfl Finset.Subset.rfl)

omit [Fintype E] [DecidableEq E] in
private theorem compOf_eq_of_mem_components {ends : E → Sym2 V} {F : Finset E} {U : Finset V}
    {x : V} (hU : U ∈ components ends F) (hx : x ∈ U) : compOf ends F x = U := by
  obtain ⟨u₀, -, rfl⟩ := Finset.mem_image.1 hU
  exact compOf_eq_of_mem hx

omit [DecidableEq E] in
private theorem edgeCut_subset_of_mem_components {ends : E → Sym2 V} {F : Finset E}
    {U : Finset V} (hU : U ∈ components ends F) : edgeCut ends U ⊆ F := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
  exact edgeCut_compOf_subset ends F x

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem eval_eq_false_of_falsified {F : Finset E} {α σ : E → Bool} {c : Clause E}
    (hfals : ∀ l ∈ c, l.1 ∈ F ∧ α l.1 = !l.2) (hag : ∀ e ∈ F, σ e = α e) :
    c.eval σ = false :=
  (Clause.eval_eq_false_iff σ c).2 fun l hl => by
    have hfl := hfals l hl
    rw [hag l.1 hfl.1, hfl.2]

private theorem singleDefectExt_insert_update_subset {ends : E → Sym2 V} {χ : V → Bool}
    {v₀ : V} {F : Finset E} {α : E → Bool} {e : E} (heF : e ∉ F) (bit : Bool) :
    singleDefectExt ends χ v₀ (insert e F) (Function.update α e bit) ⊆
      singleDefectExt ends χ v₀ F α := fun σ hσ => by
  obtain ⟨hset, hag⟩ := Finset.mem_filter.1 hσ
  refine Finset.mem_filter.2 ⟨hset, fun f hf => ?_⟩
  have hne : f ≠ e := fun h => heF (h ▸ hf)
  simpa [hne] using hag f (Finset.mem_insert_of_mem hf)

/-- `Ubig` is the unique odd-charge component of `graphWithout ends F` under `α`, and contains
more than `2 * k` vertices of `W`. -/
private def HasUniqueOddComp (ends : E → Sym2 V) (χ : V → Bool) (W : Finset V) (k : ℕ)
    (F : Finset E) (α : E → Bool) (Ubig : Finset V) : Prop :=
  Ubig ∈ components ends F ∧ 2 * k < (Ubig ∩ W).card ∧
    residualCharge ends χ Ubig α = true ∧
    ∀ U ∈ components ends F, U ≠ Ubig → residualCharge ends χ U α = false

/-- Every clause falsified by an assignment `σ` matches its literal polarity on `clauseVars c`. -/
private theorem singleDefectExt_subset_of_eval_false {ends : E → Sym2 V} {χ : V → Bool}
    (v₀ : V) (c : Clause E) :
    ((singleDefectSet ends χ v₀).filter fun σ => c.eval σ = false).card ≤
      (cycleSpace ends (CNF.clauseVars c)).card := by
  classical
  rcases ((singleDefectSet ends χ v₀).filter fun σ => c.eval σ = false).eq_empty_or_nonempty with
    hemp | ⟨σ₀, hσ₀⟩
  · simp [hemp]
  · refine (Finset.card_le_card fun σ hσ => ?_).trans (card_singleDefectExt_le ends χ v₀ _ σ₀)
    obtain ⟨hσ_set, hσ_f⟩ := Finset.mem_filter.1 hσ
    refine Finset.mem_filter.2 ⟨hσ_set, fun e he => ?_⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 he
    have hl' := List.mem_toFinset.1 hl
    exact ((Clause.eval_eq_false_iff σ c).1 hσ_f l hl').trans
      ((Clause.eval_eq_false_iff σ₀ c).1 (Finset.mem_filter.1 hσ₀).2 l hl').symm

/-- Lifting lemma for walks in `graphWithout ends (insert e Fc)` starting inside a component
`Ubig ∈ components ends F`: when every edge of `F` incident to `Ubig` lies in `Fc`, any walk
starting in `Ubig` stays in `Ubig` and avoids `insert e F`. -/
private theorem walk_lift_insert_of_inc_sub {ends : E → Sym2 V} {F Fc : Finset E} {e : E}
    {Ubig : Finset V} (hUbig : Ubig ∈ components ends F)
    (hF_inc_sub : ∀ x ∈ Ubig, ∀ f ∈ incidence ends x, f ∈ F → f ∈ Fc)
    {r s : V} (q : (graphWithout ends (insert e Fc)).Walk r s) (hr : r ∈ Ubig) :
    (graphWithout ends (insert e F)).Reachable r s ∧ s ∈ Ubig := by
  induction q with
  | nil => exact ⟨SimpleGraph.Reachable.refl _, hr⟩
  | @cons r' s' _ hrs' _ ihq =>
    obtain ⟨hner, f, hfNot, hfends⟩ := hrs'
    have hfNotF : f ∉ F := fun hfF =>
      hfNot (Finset.mem_insert_of_mem
        (hF_inc_sub r' hr f ((mem_incidence_of_ends_eq hfends).2 ⟨Or.inl rfl, hner⟩) hfF))
    have hfNotIns : f ∉ insert e F := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hfNot (h ▸ Finset.mem_insert_self e Fc), hfNotF⟩
    have hs'U : s' ∈ Ubig := compOf_eq_of_mem_components hUbig hr ▸
      mem_compOf.2 (SimpleGraph.Adj.reachable (G := graphWithout ends F) ⟨hner, f, hfNotF, hfends⟩)
    obtain ⟨hreach', ht'U⟩ := ihq hs'U
    exact ⟨(SimpleGraph.Adj.reachable (G := graphWithout ends (insert e F))
      ⟨hner, f, hfNotIns, hfends⟩).trans hreach', ht'U⟩

private theorem not_step_mem_of_big_odd_comp {ends : E → Sym2 V} {χ : V → Bool}
    {W Ubig : Finset V} {k : ℕ} (hk1 : 1 ≤ k)
    {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)} {u : Fin P.size}
    {F : Finset E} {α : E → Bool} {c : Clause E} (hst : P.step u = .mem c)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ F ∧ α l.1 = !l.2)
    (hU : HasUniqueOddComp ends χ W k F α Ubig) : False := by
  obtain ⟨-, hUcard, -, hUeven⟩ := hU
  have hval := P.valid u
  simp only [DAGStepValid, hst] at hval
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hval
  have hcu : P.clause u = c := by rw [CNF.ResolutionDAG.clause, dagClause_mem _ hst]
  have hinc_sub : incidence ends v ⊆ F := fun e he => by
    obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
    exact (hfals (e, !y e) (hcu ▸ Clause.mem_exclude.2 ⟨he, rfl⟩)).1
  have hcomp_v : compOf ends F v = {v} := by
    ext x
    rw [mem_compOf, Finset.mem_singleton]
    refine ⟨fun ⟨p⟩ => ?_, by rintro rfl; exact SimpleGraph.Reachable.refl _⟩
    cases p with
    | nil => rfl
    | @cons _ _ _ hvy _ =>
      obtain ⟨hne, e, heF, hab⟩ := hvy
      exact absurd (hinc_sub ((mem_incidence_of_ends_eq hab).2 ⟨Or.inl rfl, hne⟩)) heF
  have hne_big : compOf ends F v ≠ Ubig := fun heq => by
    have h1 : (Ubig ∩ W).card ≤ 1 := by
      rw [← heq, hcomp_v]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_singleton v).le
    omega
  have heven_v : residualCharge ends χ {v} α = false :=
    hcomp_v ▸ hUeven _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)) hne_big
  rw [residualCharge, edgeCut_singleton, Cslib.parityOn_singleton] at heven_v
  have hpar_eq : Cslib.parityOn (incidence ends v) α = χ v := by
    revert heven_v
    cases χ v <;> cases Cslib.parityOn (incidence ends v) α <;> decide
  have ht := (CNF.eval_eq_true_iff α _).1 ((CNF.eval_parityOnEq_eq_true_iff _ _ α).2 hpar_eq) c hv
  have hf := eval_eq_false_of_falsified (c := c) (fun l hl => hfals l (hcu ▸ hl)) (fun _ _ => rfl)
  exact Bool.false_ne_true (hf.symm.trans ht)

omit [Fintype E] in
private theorem falsified_child_of_resolve {φ : CNF E} {P : CNF.ResolutionDAG φ}
    {u : Fin P.size} {e : E} {l r : Fin u.val} (hst : P.step u = .resolve e l r)
    {pre : List E} {α : E → Bool} (heNot : e ∉ pre.toFinset)
    (hfals : ∀ lit ∈ P.clause u, lit.1 ∈ pre.toFinset ∧ α lit.1 = !lit.2)
    (side : Bool) :
    let child : Fin P.size := if side then ⟨r.val, Nat.lt_trans r.isLt u.isLt⟩
      else ⟨l.val, Nat.lt_trans l.isLt u.isLt⟩
    ∀ lit ∈ P.clause child,
      lit.1 ∈ (pre ++ [e]).toFinset ∧ Function.update α e side lit.1 = !lit.2 := by
  intro child lit hlit
  rw [show (pre ++ [e]).toFinset = insert e pre.toFinset by ext x; simp]
  by_cases hle : lit = (e, !side)
  · subst hle
    exact ⟨Finset.mem_insert_self e _, by simp⟩
  · have hlitU : lit ∈ P.clause u := by
      rw [CNF.ResolutionDAG.clause, dagClause_resolve _ hst, Clause.mem_resolvent]
      cases side <;> [exact Or.inl ⟨hlit, hle⟩; exact Or.inr ⟨hlit, hle⟩]
    have h1 := hfals lit hlitU
    have hne : lit.1 ≠ e := fun h => heNot (h ▸ h1.1)
    exact ⟨Finset.mem_insert_of_mem h1.1, by simp [hne, h1.2]⟩

@[local grind =]
private theorem residualCharge_update_of_notMem_edgeCut {ends : E → Sym2 V} {χ : V → Bool}
    {U : Finset V} {α : E → Bool} {e : E} (b : Bool) (heU : e ∉ edgeCut ends U) :
    residualCharge ends χ U (Function.update α e b) = residualCharge ends χ U α := by
  simp only [residualCharge]
  congr 1
  exact Cslib.parityOn_congr fun f hf => by simp [show f ≠ e from fun h => heU (h ▸ hf)]

@[local grind =]
private theorem residualCharge_update_of_mem_edgeCut {ends : E → Sym2 V} {χ : V → Bool}
    {U : Finset V} {α : E → Bool} {e : E} (heU : e ∈ edgeCut ends U) (bit : Bool) :
    residualCharge ends χ U (Function.update α e bit) =
      (residualCharge ends χ U (Function.update α e false) ^^ bit) := by
  simp only [residualCharge]
  rw [← Finset.insert_erase heU, Cslib.parityOn_insert (Finset.notMem_erase e _),
    Cslib.parityOn_insert (Finset.notMem_erase e _)]
  have her : Cslib.parityOn ((edgeCut ends U).erase e) (Function.update α e bit) =
      Cslib.parityOn ((edgeCut ends U).erase e) (Function.update α e false) :=
    Cslib.parityOn_congr fun f hf => by simp [(Finset.mem_erase.1 hf).1]
  rw [her, Function.update_self, Function.update_self, Bool.false_xor, Bool.xor_comm bit,
    Bool.xor_assoc]

private theorem residualCharge_union_bridge {ends : E → Sym2 V} {χ : V → Bool}
    {Ca Cb Cab : Finset V} {α : E → Bool} {e : E}
    (hdisj : Disjoint Ca Cb) (hunion : Ca ∪ Cb = Cab) (heNotCab : e ∉ edgeCut ends Cab)
    (bit : Bool) :
    (residualCharge ends χ Ca (Function.update α e bit) ^^
      residualCharge ends χ Cb (Function.update α e bit)) =
      residualCharge ends χ Cab α := by
  have hcut_sd : edgeCut ends Cab = symmDiff (edgeCut ends Ca) (edgeCut ends Cb) := by
    rw [← hunion, ← hdisj.symmDiff_eq_sup, edgeCut_symmDiff]
  rw [← residualCharge_update_of_notMem_edgeCut bit heNotCab, residualCharge, residualCharge,
    residualCharge, ← hunion, Cslib.parityOn_union hdisj, hunion, hcut_sd,
    Cslib.parityOn_symmDiff, Bool.xor_assoc, Bool.xor_assoc,
    Bool.xor_left_comm (Cslib.parityOn (edgeCut ends Ca) _)]

private theorem count_step_nonBridge {ends : E → Sym2 V} {χ : V → Bool} {W Ubig : Finset V}
    {F : Finset E} {α : E → Bool} {e : E} {a b : V} {k : ℕ}
    {hitsHeavy : (E → Bool) → Prop} [DecidablePred hitsHeavy]
    (heF : e ∉ F) (hab : ends e = s(a, b))
    (hreach : (graphWithout ends (insert e F)).Reachable a b)
    (hside : ∀ bit : Bool, (2 * k + 1) * (cycleSpace ends (insert e F)).card ≤
      ∑ v₀ ∈ Ubig ∩ W,
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e bit)).filter
          hitsHeavy).card) :
    (2 * k + 1) * (cycleSpace ends F).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
  have hstep_cs : (cycleSpace ends F).card = 2 * (cycleSpace ends (insert e F)).card :=
    (insert_edge_of_reachable heF hab hreach).2
  have hsum_le :
      (∑ v₀ ∈ Ubig ∩ W,
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e false)).filter
          hitsHeavy).card) +
      (∑ v₀ ∈ Ubig ∩ W,
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e true)).filter
          hitsHeavy).card) ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v₀ _ => ?_
    have hdisj : Disjoint
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e false)).filter hitsHeavy)
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e true)).filter hitsHeavy) :=
      Finset.disjoint_left.2 fun σ hL hR => by
        have hL0 : σ e = false := by
          simpa using (mem_filter.1 (mem_filter.1 hL).1).2 e (mem_insert_self e F)
        have hR1 : σ e = true := by
          simpa using (mem_filter.1 (mem_filter.1 hR).1).2 e (mem_insert_self e F)
        exact Bool.false_ne_true (hL0.symm.trans hR1)
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset_filter _ (singleDefectExt_insert_update_subset heF false))
      (Finset.filter_subset_filter _ (singleDefectExt_insert_update_subset heF true)))
  rw [hstep_cs, Nat.mul_left_comm, two_mul]
  exact (Nat.add_le_add (hside false) (hside true)).trans hsum_le

private theorem isHeavy_of_bridge_shatter {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (hbr : IsBridgeless ends) {χ : V → Bool}
    {k : ℕ} {W Ubig : Finset V} (hW : (toSimpleGraph ends).IsInseparable k W)
    {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)} (hreg : P.IsRegular)
    {u : Fin P.size} {pre : List E} {α : E → Bool} {e : E} {a b : V}
    (hpre : DAGReach P P.root u pre) (heF : e ∉ pre.toFinset) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e pre.toFinset)).Reachable a b)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ pre.toFinset ∧ α l.1 = !l.2)
    (hU : HasUniqueOddComp ends χ W k pre.toFinset α Ubig)
    (hCab_eq : compOf ends pre.toFinset a = Ubig)
    (hCa_big : (compOf ends (insert e pre.toFinset) a ∩ W).card ≤ 2 * k)
    (hCb_big : (compOf ends (insert e pre.toFinset) b ∩ W).card ≤ 2 * k) :
    k < 3 * cycleRank ends (CNF.clauseVars (P.clause u)) := by
  classical
  obtain ⟨hUbig, hUcard, hUodd, hUeven⟩ := hU
  let F : Finset E := pre.toFinset
  let Fc := CNF.clauseVars (P.clause u)
  obtain ⟨hCa_union_Cb, -⟩ := compOf_insert_union_of_not_reachable hab heF hreach
  have hUbig_below : Ubig ⊆ vertsBelow P u := fun x hx => by
    have hcx : compOf ends F x = Ubig := compOf_eq_of_mem_components hUbig hx
    obtain ⟨σx, hσx⟩ := singleDefectExt_nonempty_of_residualCharge
      (ends := ends) (χ := χ) (v₀ := x) (F := F) (α := α)
      (hcx ▸ hUodd) (fun U hU hne => hUeven U hU (hcx ▸ hne))
    obtain ⟨hσx_set, hσx_ag⟩ := Finset.mem_filter.1 hσx
    by_contra hxnot
    have ht := implies_vertsBelow P u σx fun v hv => by
      simpa [show v ≠ x from fun h => hxnot (h ▸ hv)] using (Finset.mem_filter.1 hσx_set).2 v
    exact Bool.false_ne_true ((eval_eq_false_of_falsified hfals hσx_ag).symm.trans ht)
  have hF_inc_sub : ∀ x ∈ Ubig, ∀ f ∈ incidence ends x, f ∈ F → f ∈ Fc := fun x hx f hf hfF => by
    obtain ⟨-, w, _, c, hreach_w, hstep_w, hc_par⟩ := Finset.mem_filter.1 (hUbig_below hx)
    obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hc_par
    have hlit_w : (f, !y f) ∈ P.clause w := by
      rw [CNF.ResolutionDAG.clause, dagClause_mem _ hstep_w]
      exact Clause.mem_exclude.2 ⟨hf, rfl⟩
    exact CNF.fst_mem_clauseVars
      (mem_clause_of_dagReach_regular hreg hpre hreach_w hlit_w (List.mem_toFinset.1 hfF))
  have hshat_c : ∀ x : V, (compOf ends (insert e Fc) x ∩ W).card ≤ 2 * k := fun x => by
    by_cases hxU : x ∈ Ubig
    · have hsub_in : compOf ends (insert e Fc) x ⊆ compOf ends (insert e F) x := fun y hy =>
        mem_compOf.2 (walk_lift_insert_of_inc_sub hUbig hF_inc_sub (mem_compOf.1 hy).some hxU).1
      rw [← hCab_eq, ← hCa_union_Cb] at hxU
      rcases Finset.mem_union.1 hxU with hxa | hxb
      · exact (Finset.card_le_card
          (Finset.inter_subset_inter_right (compOf_eq_of_mem hxa ▸ hsub_in))).trans hCa_big
      · exact (Finset.card_le_card
          (Finset.inter_subset_inter_right (compOf_eq_of_mem hxb ▸ hsub_in))).trans hCb_big
    · have hsubW : compOf ends (insert e Fc) x ∩ W ⊆ W \ (Ubig ∩ W) := fun y hy =>
        Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hy).2, fun h =>
          hxU (walk_lift_insert_of_inc_sub hUbig hF_inc_sub
            (mem_compOf.1 (Finset.mem_inter.1 hy).1).symm.some (Finset.mem_inter.1 h).1).2⟩
      have hWcard : W.card = 3 * k + 1 := hW.1
      finset_card
  have hrk_ins := lt_three_mul_cycleRank_of_bridgeless hbr hW hshat_c
  have heNotFc : e ∉ Fc := fun h => by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
    exact heF (hfals l (List.mem_toFinset.1 hl)).1
  have hreach_ab_Fc : ¬ (graphWithout ends (insert e Fc)).Reachable a b := fun ⟨p⟩ =>
    hreach (walk_lift_insert_of_inc_sub hUbig hF_inc_sub p (hCab_eq ▸ self_mem_compOf ends F a)).1
  have hle := numComponents_le_card_add_one hG Fc
  have h0 := numComponents_empty hG
  have hnc := (insert_edge_of_not_reachable heNotFc hab hreach_ab_Fc).1
  change k < 3 * cycleRank ends Fc
  simp only [cycleRank, Finset.card_insert_of_notMem heNotFc, hnc, h0] at hrk_ins ⊢
  omega

private theorem card_hitsHeavy_of_stopping_node {ends : E → Sym2 V} {χ : V → Bool}
    {k : ℕ} {W Ubig : Finset V} {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)}
    {u : Fin P.size} {F : Finset E} {α : E → Bool}
    {hitsHeavy : (E → Bool) → Prop} [DecidablePred hitsHeavy]
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ F ∧ α l.1 = !l.2)
    (hU : HasUniqueOddComp ends χ W k F α Ubig)
    (hHeavy : ∀ σ, (P.clause u).eval σ = false → hitsHeavy σ) :
    (2 * k + 1) * (cycleSpace ends F).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
  obtain ⟨hUbig, hUcard, hUodd, hUeven⟩ := hU
  have hterm : ∀ v₀ ∈ Ubig ∩ W,
      ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card = (cycleSpace ends F).card := by
    intro v₀ hv₀
    have hceqv := compOf_eq_of_mem_components hUbig (Finset.mem_inter.1 hv₀).1
    have hne_ext := singleDefectExt_nonempty_of_residualCharge
      (ends := ends) (χ := χ) (v₀ := v₀) (F := F) (α := α)
      (hceqv ▸ hUodd) (fun U hU hne => hUeven U hU (hceqv ▸ hne))
    have hfilt_eq : (singleDefectExt ends χ v₀ F α).filter hitsHeavy =
        singleDefectExt ends χ v₀ F α :=
      Finset.filter_eq_self.2 fun σ hσ =>
        hHeavy σ (eval_eq_false_of_falsified hfals (Finset.mem_filter.1 hσ).2)
    rw [hfilt_eq, card_singleDefectExt_eq_of_nonempty hne_ext]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hUcard

private theorem bridge_other_component_eq {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (heF : e ∉ F) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b)
    {U : Finset V} (hU : U ∈ components ends (insert e F))
    (hneA : U ≠ compOf ends (insert e F) a) (hneB : U ≠ compOf ends (insert e F) b) :
    U ∈ components ends F ∧ U ≠ compOf ends F a ∧ e ∉ edgeCut ends U := by
  obtain ⟨hunion, -⟩ := compOf_insert_union_of_not_reachable hab heF hreach
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
  have hxNot : x ∉ compOf ends F a := fun hx => by
    rw [← hunion] at hx
    exact (Finset.mem_union.1 hx).elim (fun h => hneA (compOf_eq_of_mem h))
      (fun h => hneB (compOf_eq_of_mem h))
  have hceq := compOf_insert_eq_of_not_mem_compOf hab hxNot
  exact ⟨hceq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x),
    fun heq => hxNot (heq ▸ self_mem_compOf ends (insert e F) x),
    fun heU => heF (edgeCut_compOf_subset ends F x (hceq ▸ heU))⟩

/-- Across any bridge `e` that does not shatter the unique odd giant component `Ubig`, there is a
Boolean assignment `bit` to `e` and a surviving subcomponent `U' ⊆ Ubig` preserving
`HasUniqueOddComp`. -/
private theorem exists_bridge_branch {ends : E → Sym2 V} {χ : V → Bool}
    {k : ℕ} {W Ubig : Finset V} {F : Finset E} {α : E → Bool} {e : E} {a b : V}
    (heF : e ∉ F) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b)
    (hU : HasUniqueOddComp ends χ W k F α Ubig)
    (hns : compOf ends F a ≠ Ubig ∨
      2 * k < (compOf ends (insert e F) a ∩ W).card ∨
      2 * k < (compOf ends (insert e F) b ∩ W).card) :
    ∃ (bit : Bool) (U' : Finset V), U' ⊆ Ubig ∧
      HasUniqueOddComp ends χ W k (insert e F) (Function.update α e bit) U' := by
  obtain ⟨hUbig, hUcard, hUodd, hUeven⟩ := hU
  let Ca := compOf ends (insert e F) a
  let Cb := compOf ends (insert e F) b
  let Cab := compOf ends F a
  obtain ⟨hCa_union_Cb, hCa_disj_Cb⟩ := compOf_insert_union_of_not_reachable hab heF hreach
  have he_in_Ca : e ∈ edgeCut ends Ca :=
    (mem_edgeCut_of_ends_eq hab).2 ⟨fun _ hb => hreach (mem_compOf.1 hb),
      fun _ => self_mem_compOf ends (insert e F) a⟩
  have hsum_CaCb := residualCharge_union_bridge (χ := χ) (α := α) hCa_disj_Cb hCa_union_Cb
    (fun heCab => heF (edgeCut_compOf_subset ends F a heCab))
  have hchoose : ∀ wantA : Bool, ∃ bit : Bool,
      residualCharge ends χ Ca (Function.update α e bit) = wantA ∧
      residualCharge ends χ Cb (Function.update α e bit) =
        (residualCharge ends χ Cab α ^^ wantA) := by
    intro wantA
    let bit := residualCharge ends χ Ca (Function.update α e false) ^^ wantA
    have hs := hsum_CaCb bit
    exact ⟨bit, by grind, by grind⟩
  have hother : ∀ (bit : Bool) {U : Finset V}, U ∈ components ends (insert e F) →
      U ≠ Ca → U ≠ Cb → U ≠ Ubig →
      residualCharge ends χ U (Function.update α e bit) = false := fun bit U hU hA hB hneU => by
    obtain ⟨hUF, _, heNotU⟩ := bridge_other_component_eq heF hab hreach hU hA hB
    grind
  by_cases hCab_eq : Cab = Ubig
  · have hsplit : ∀ (side : Bool), 2 * k < ((if side then Cb else Ca) ∩ W).card →
        ∃ (bit : Bool) (U' : Finset V), U' ⊆ Ubig ∧
          HasUniqueOddComp ends χ W k (insert e F) (Function.update α e bit) U' := by
      intro side hbig
      obtain ⟨bit, hCa_val, hCb_val⟩ := hchoose (!side)
      have hCb_eq : residualCharge ends χ Cb (Function.update α e bit) = side := by grind
      refine ⟨bit, if side then Cb else Ca, ?_, ?_, hbig, ?_, fun U hU hneK => ?_⟩
      · cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, ← hCab_eq, Ca, Cb, Cab,
          ← hCa_union_Cb, Finset.subset_union_left, Finset.subset_union_right]
      · cases side <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · cases side <;> [exact hCa_val; exact hCb_eq]
      · by_cases hA : U = Ca
        · subst hA
          cases side <;> [exact absurd rfl hneK; exact hCa_val]
        · by_cases hB : U = Cb
          · subst hB
            cases side <;> [exact hCb_eq; exact absurd rfl hneK]
          · exact hother bit hU hA hB
              (hCab_eq ▸ (bridge_other_component_eq heF hab hreach hU hA hB).2.1)
    exact hns.elim (absurd hCab_eq) fun h => h.elim (hsplit false) (hsplit true)
  · obtain ⟨bit, hCa_ev, hCb_ev⟩ := hchoose false
    have hCab_ev := hUeven Cab (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hCab_eq
    obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.1 hUbig
    have hu₀Not : u₀ ∉ Cab := fun h => hCab_eq (hu₀ ▸ (compOf_eq_of_mem h).symm)
    have hUbig_ins : Ubig ∈ components ends (insert e F) :=
      ((compOf_insert_eq_of_not_mem_compOf hab hu₀Not).trans hu₀) ▸
        Finset.mem_image_of_mem _ (Finset.mem_univ u₀)
    have heNotUbig : e ∉ edgeCut ends Ubig := fun heU =>
      heF (edgeCut_subset_of_mem_components hUbig heU)
    refine ⟨bit, Ubig, Finset.Subset.rfl, hUbig_ins, hUcard, by grind, fun U hU hneU => ?_⟩
    by_cases hA : U = Ca
    · exact hA ▸ hCa_ev
    · by_cases hB : U = Cb
      · rw [hB]; grind
      · exact hother bit hU hA hB hneU

private theorem heavy_union_bound {ends : E → Sym2 V} {χ : V → Bool} {k : ℕ} {W : Finset V}
    (hWcard : W.card = 3 * k + 1) (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) :
    let IsHeavy (w : Fin P.size) : Prop := k < 3 * cycleRank ends (CNF.clauseVars (P.clause w))
    let hitsHeavy (σ : E → Bool) : Prop := ∃ w : Fin P.size, IsHeavy w ∧ (P.clause w).eval σ = false
    2 ^ (k / 3 + 1) *
      (∑ v₀ ∈ W, ((singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy).card) ≤
      (3 * k + 1) * P.size * (cycleSpace ends ∅).card := by
  intro IsHeavy hitsHeavy
  let H := Finset.univ.filter IsHeavy
  rw [Finset.mul_sum]
  calc ∑ v₀ ∈ W, 2 ^ (k / 3 + 1) *
          ((singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy).card
      ≤ ∑ _v₀ ∈ W, P.size * (cycleSpace ends ∅).card := by
        refine Finset.sum_le_sum fun v₀ _ => ?_
        let S (w : Fin P.size) :=
          (singleDefectSet ends χ v₀).filter fun σ => (P.clause w).eval σ = false
        have hsub : (singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy ⊆
            H.biUnion S := by
          intro σ hσ
          obtain ⟨hext, w, hwH, hwF⟩ := Finset.mem_filter.1 hσ
          exact Finset.mem_biUnion.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hwH⟩,
            Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hext).1, hwF⟩⟩
        calc 2 ^ (k / 3 + 1) *
              ((singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy).card
            ≤ 2 ^ (k / 3 + 1) * ∑ w ∈ H, (S w).card :=
              Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
          _ = ∑ w ∈ H, 2 ^ (k / 3 + 1) * (S w).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _w ∈ H, (cycleSpace ends ∅).card := Finset.sum_le_sum fun w hw => by
              have hHeavy : k < 3 * cycleRank ends (CNF.clauseVars (P.clause w)) :=
                (Finset.mem_filter.1 hw).2
              exact (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega))
                (singleDefectExt_subset_of_eval_false v₀ (P.clause w))).trans_eq
                (two_pow_cycleRank_mul_card_cycleSpace _)
          _ ≤ P.size * (cycleSpace ends ∅).card := by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
    _ = (3 * k + 1) * P.size * (cycleSpace ends ∅).card := by simp [hWcard, mul_assoc]

open scoped Classical in
private theorem count_hitsHeavy_ge {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (hbr : IsBridgeless ends) {χ : V → Bool}
    {k : ℕ} (hk1 : 1 ≤ k) {W : Finset V} (hW : (toSimpleGraph ends).IsInseparable k W)
    (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) (hreg : P.IsRegular)
    (u : Fin P.size) (pre : List E) (α : E → Bool) (Ubig : Finset V)
    (hpre : DAGReach P P.root u pre)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ pre.toFinset ∧ α l.1 = !l.2)
    (hU : HasUniqueOddComp ends χ W k pre.toFinset α Ubig) :
    let hitsHeavy (σ : E → Bool) : Prop :=
      ∃ w : Fin P.size, k < 3 * cycleRank ends (CNF.clauseVars (P.clause w)) ∧
        (P.clause w).eval σ = false
    (2 * k + 1) * (cycleSpace ends pre.toFinset).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ pre.toFinset α).filter hitsHeavy).card := by
  intro hitsHeavy
  induction u using WellFoundedLT.induction generalizing pre α Ubig with
  | _ u ih =>
    let F : Finset E := pre.toFinset
    cases hst : P.step u with
    | mem c => exact absurd (not_step_mem_of_big_odd_comp hk1 hst hfals hU) id
    | resolve e l r =>
      have heF : e ∉ F := by simpa [F] using not_mem_pre_of_step_resolve hreg hpre hst
      have hFins : (pre ++ [e]).toFinset = insert e F := by
        simp [F, List.toFinset_append]
      have hih_side : ∀ (side : Bool) (U' : Finset V),
          HasUniqueOddComp ends χ W k (insert e F) (Function.update α e side) U' →
          (2 * k + 1) * (cycleSpace ends (insert e F)).card ≤
            ∑ v₀ ∈ U' ∩ W,
              ((singleDefectExt ends χ v₀ (insert e F)
                (Function.update α e side)).filter hitsHeavy).card := fun side U' hU' => by
        have hfals' := falsified_child_of_resolve hst heF hfals side
        cases side
        · simpa only [hFins] using ih ⟨l.val, l.isLt.trans u.isLt⟩ l.isLt (pre ++ [e])
            (Function.update α e false) U' (dagReach_trans hpre (.left hst (.refl _))) hfals'
            (hFins ▸ hU')
        · simpa only [hFins] using ih ⟨r.val, r.isLt.trans u.isLt⟩ r.isLt (pre ++ [e])
            (Function.update α e true) U' (dagReach_trans hpre (.right hst (.refl _))) hfals'
            (hFins ▸ hU')
      induction hab : ends e using Sym2.ind with
      | _ a b =>
        by_cases hreach : (graphWithout ends (insert e F)).Reachable a b
        · have hcomps_eq : components ends (insert e F) = components ends F :=
            congrArg Finset.univ.image (funext (compOf_insert_of_reachable hab hreach))
          have heNotCut : ∀ U ∈ components ends F, e ∉ edgeCut ends U := fun U hUF heU =>
            heF (edgeCut_subset_of_mem_components hUF heU)
          refine count_step_nonBridge heF hab hreach fun bit => hih_side bit Ubig
            ⟨hcomps_eq ▸ hU.1, hU.2.1, by grind [heNotCut Ubig hU.1, hU.2.2.1],
              fun U hUF hne => by
                grind [heNotCut U (hcomps_eq ▸ hUF), hU.2.2.2 U (hcomps_eq ▸ hUF) hne]⟩
        · by_cases hshat : compOf ends F a = Ubig ∧
              (compOf ends (insert e F) a ∩ W).card ≤ 2 * k ∧
              (compOf ends (insert e F) b ∩ W).card ≤ 2 * k
          · have hHeavyU := isHeavy_of_bridge_shatter hG hbr hW hreg hpre heF hab hreach hfals
              hU hshat.1 hshat.2.1 hshat.2.2
            exact card_hitsHeavy_of_stopping_node hfals hU fun _ hF => ⟨u, hHeavyU, hF⟩
          · obtain ⟨bit, U', hU'sub, hU'⟩ := exists_bridge_branch heF hab hreach hU (by grind)
            rw [(insert_edge_of_not_reachable heF hab hreach).2]
            exact (hih_side bit U' hU').trans
              ((Finset.sum_le_sum fun v₀ _ => Finset.card_le_card
                (filter_subset_filter _ (singleDefectExt_insert_update_subset heF bit))).trans
                (Finset.sum_le_sum_of_subset (Finset.inter_subset_inter_right hU'sub)))

/-- **Bridgeless `2 ^ Ω(tw(G))` regular Resolution size lower bound**: on every connected
bridgeless multigraph `ends` with `4 * k < (toSimpleGraph ends).treewidth` and `1 ≤ k`, every
regular Resolution refutation `P` of `CNF.tseitinFormula ends χ` satisfies
`2 ^ (k / 3) ≤ P.size`. -/
private theorem two_pow_le_of_bridgeless_regular {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (hbr : IsBridgeless ends) {χ : V → Bool}
    (hodd : Cslib.parityOn Finset.univ χ = true) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 4 * k < (toSimpleGraph ends).treewidth)
    (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) (hreg : P.IsRegular) :
    2 ^ (k / 3) ≤ P.size := by
  classical
  obtain ⟨W, hW⟩ := SimpleGraph.exists_isInseparable_of_lt_treewidth hk
  obtain ⟨v₀⟩ := hG.nonempty
  have huniv_comp : ∀ x : V, compOf ends ∅ x = Finset.univ := fun x => by
    ext w
    simp only [mem_compOf, graphWithout_empty, Finset.mem_univ, iff_true]
    exact hG.preconnected x w
  have hcut_univ : edgeCut ends Finset.univ = ∅ := by
    ext f
    induction hab : ends f using Sym2.ind with
    | _ a b => simp [mem_edgeCut_of_ends_eq hab]
  have hlow := count_hitsHeavy_ge hG hbr hk1 hW P hreg P.root [] (fun _ => false) Finset.univ
    (.refl P.root)
    (fun l hl => by rw [CNF.ResolutionDAG.clause, P.root_eq_nil] at hl; cases hl)
    ⟨by simpa using (huniv_comp v₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v₀)),
     by rw [Finset.univ_inter, hW.1]; omega,
     by simp [residualCharge, hodd, hcut_univ],
     fun U hU hne => by
       simp only [List.toFinset_nil] at hU
       obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
       exact absurd (huniv_comp x) hne⟩
  simp only [List.toFinset_nil, Finset.univ_inter] at hlow
  have hup := heavy_union_bound hW.1 P
  have hcomb : (2 * k + 1) * 2 ^ (k / 3 + 1) * (cycleSpace ends ∅).card ≤
      (3 * k + 1) * P.size * (cycleSpace ends ∅).card :=
    (by grind : (2 * k + 1) * 2 ^ (k / 3 + 1) * (cycleSpace ends ∅).card =
        2 ^ (k / 3 + 1) * ((2 * k + 1) * (cycleSpace ends ∅).card)).trans_le
      ((Nat.mul_le_mul_left _ (by convert hlow)).trans (by convert hup))
  have hcancel : (2 * k + 1) * (2 ^ (k / 3) * 2) ≤ (3 * k + 1) * P.size := by
    simpa [pow_succ] using Nat.le_of_mul_le_mul_right hcomb (card_cycleSpace_pos ends ∅)
  have hlt_coef : (3 * k + 1) * 2 ^ (k / 3) ≤ (2 * k + 1) * (2 ^ (k / 3) * 2) :=
    (Nat.mul_le_mul_right _ (by omega : 3 * k + 1 ≤ (2 * k + 1) * 2)).trans_eq (by grind)
  exact Nat.le_of_mul_le_mul_left (hlt_coef.trans hcancel) (by omega)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem adj_subgraphEnds_of_adj {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ f ∈ ES, ∀ v : V, v ∈ ends f → v ∈ S)
    (hfull : ∀ f : E, (∀ v : V, v ∈ ends f → v ∈ S) → f ∈ ES)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : (toSimpleGraph ends).Adj a b) :
    (toSimpleGraph (subgraphEnds hES)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨⟨f, hfends⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hab
  have hfES : f ∈ ES := hfull f fun w hw => by
    rw [hfends, Sym2.mem_iff] at hw
    exact hw.elim (· ▸ ha) (· ▸ hb)
  rw [toSimpleGraph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨⟨f, hfES⟩, Sym2.map.injective Subtype.val_injective
    ((subgraphEnds_map hES ⟨f, hfES⟩).trans hfends)⟩, fun h => hne (congrArg Subtype.val h)⟩

omit [DecidableEq E] in
/-- Helper: if `edgeCut ends S = {e}` on a connected multigraph `ends`, then the induced
sub-multigraph on `S` is connected. -/
private theorem connected_of_bridge_side {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {S : Finset V} (hSne : S.Nonempty) {e : E} (hcut : edgeCut ends S = {e}) :
    let ES := Finset.univ.filter fun f : E => ∀ v : V, v ∈ ends f → v ∈ S
    (toSimpleGraph (subgraphEnds (ends := ends) (S := S) (ES := ES)
      fun _ hf => (Finset.mem_filter.1 hf).2)).Connected := by
  classical
  intro ES
  have hES : ∀ f ∈ ES, ∀ v : V, v ∈ ends f → v ∈ S := fun _ hf => (Finset.mem_filter.1 hf).2
  obtain ⟨s₀, hs₀⟩ := hSne
  have : Nonempty {v // v ∈ S} := ⟨⟨s₀, hs₀⟩⟩
  have hleave : ∀ {x y : V}, (toSimpleGraph ends).Adj x y → x ∈ S → y ∉ S → s(x, y) = ends e := by
    intro x y hxy hx hy
    obtain ⟨⟨f, hfends⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hxy
    have hfcut : f ∈ edgeCut ends S := (mem_edgeCut_of_ends_eq hfends).2 ⟨fun _ => hy, fun _ => hx⟩
    rw [hcut, Finset.mem_singleton] at hfcut
    exact hfends.symm.trans (congrArg ends hfcut)
  have hcross_out : ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b),
      a ∈ S → b ∉ S → ends e ∈ q.edges := fun q => by
    induction q with
    | nil => exact fun ha hb => absurd ha hb
    | @cons x y _ hxy _ ih =>
      exact fun hx hz => if hy : y ∈ S then List.mem_cons_of_mem _ (ih hy hz)
        else hleave hxy hx hy ▸ List.mem_cons_self
  have hno_leave : ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b),
      q.edges.Nodup → a ∈ S → b ∈ S → ∀ x ∈ q.support, x ∈ S := fun q => by
    induction q with
    | nil => exact fun _ ha _ _ hx => (List.mem_singleton.1 hx) ▸ ha
    | @cons x y _ hxy q' ih =>
      intro hnd hx hz w hw
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      by_cases hy : y ∈ S
      · exact (List.mem_cons.1 hw).elim (· ▸ hx) (ih hnd.2 hy hz w)
      · have hin := hcross_out q'.reverse hz hy
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hin
        exact absurd (hleave hxy hx hy ▸ hin) hnd.1
  have hlift : ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b) (hq : ∀ x ∈ q.support, x ∈ S),
      (toSimpleGraph (subgraphEnds hES)).Reachable
        ⟨a, hq a q.start_mem_support⟩ ⟨b, hq b q.end_mem_support⟩ := fun q => by
    induction q with
    | nil => exact fun _ => SimpleGraph.Reachable.refl _
    | @cons r s _ hrs q' ih =>
      exact fun hq => (adj_subgraphEnds_of_adj hES
        (fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ f, hf⟩)
        (hq r List.mem_cons_self) (hq s (List.mem_cons_of_mem r q'.start_mem_support))
        hrs).reachable.trans (ih fun x hx => hq x (List.mem_cons_of_mem r hx))
  refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
  obtain ⟨p, hp⟩ := hG.exists_isPath u v
  exact hlift p (hno_leave p hp.edges_nodup hu hv)

omit [DecidableEq E] in
private theorem treewidth_induce_le_subgraphEnds {ends : E → Sym2 V} (T : Finset V) :
    let ET := Finset.univ.filter fun f : E => ∀ v : V, v ∈ ends f → v ∈ T
    ((toSimpleGraph ends).induce (T : Set V)).treewidth ≤
      (toSimpleGraph (subgraphEnds (ends := ends) (S := T) (ES := ET)
        fun _ hf => (Finset.mem_filter.1 hf).2)).treewidth := by
  classical
  exact SimpleGraph.treewidth_mono fun ⟨_, ha⟩ ⟨_, hb⟩ hab =>
    adj_subgraphEnds_of_adj (fun _ hf => (Finset.mem_filter.1 hf).2)
      (fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ f, hf⟩) ha hb hab

/-- **Unconditional `2 ^ Ω(tw(G))` regular Resolution size lower bound on arbitrary connected
multigraphs**, following [ItsyksonSmirnov2026]: for every connected finite multigraph `ends` and
charge `χ`, every regular Resolution refutation of `CNF.tseitinFormula ends χ` of size `s`
satisfies `2 ^ (((toSimpleGraph ends).treewidth - 1) / 12) ≤ s`, with no maximum-degree or
bridgelessness assumption. -/
theorem two_pow_treewidth_le_of_regularRefutableInSize.{uV, uE}
    {V : Type uV} {E : Type uE} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected) {χ : V → Bool} {s : ℕ}
    (h : (CNF.tseitinFormula ends χ).RegularRefutableInSize s) :
    2 ^ (((toSimpleGraph ends).treewidth - 1) / 12) ≤ s := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ (V' : Type uV) (E' : Type uE) [Fintype V'] [DecidableEq V']
      [Fintype E'] [DecidableEq E'] (ends' : E' → Sym2 V') (χ' : V' → Bool),
      Fintype.card V' ≤ n → (toSimpleGraph ends').Connected →
      (CNF.tseitinFormula ends' χ').RegularRefutableInSize s →
      2 ^ (((toSimpleGraph ends').treewidth - 1) / 12) ≤ s from
    hgen (Fintype.card V) V E ends χ le_rfl hG h
  intro n
  induction n with
  | zero =>
    intro V' _ _ _ _ _ _ _ hcard hG' _
    have := Fintype.card_pos_iff.2 hG'.nonempty
    omega
  | succ n ih =>
    intro V' E' _ _ _ _ ends' χ' hcard hG' hreg
    set tw := (toSimpleGraph ends').treewidth
    by_cases hsmall : tw ≤ 12
    · obtain ⟨P, _, hsize⟩ := hreg
      have hpos : 0 < P.size := Fin.pos P.root
      rw [show (tw - 1) / 12 = 0 by omega, pow_zero]
      omega
    · by_cases hbr : IsBridgeless ends'
      · have hodd' := parityOn_univ_eq_true_of_refutableInSize hG' hreg.refutableInSize
        obtain ⟨P, hP_reg, hP_sz⟩ := hreg
        have hdiv : (tw - 1) / 4 / 3 = (tw - 1) / 12 := Nat.div_div_eq_div_mul _ _ _
        exact (hdiv ▸ two_pow_le_of_bridgeless_regular hG' hbr hodd'
          (by omega) (by omega) P hP_reg).trans hP_sz
      · simp only [IsBridgeless, not_forall, not_le] at hbr
        obtain ⟨S, hSne, hSneU, hcut_lt⟩ := hbr
        have hcut_pos := card_pos.2 (((connected_toSimpleGraph_iff ends').1 hG').2 S hSne hSneU)
        obtain ⟨e, he_cut⟩ := Finset.card_eq_one.1 (by omega : (edgeCut ends' S).card = 1)
        have htw_max := treewidth_le_max_of_bridgeCut he_cut
        have hSc_ne : Sᶜ.Nonempty :=
          Finset.ne_empty_iff_nonempty.1 (mt (Finset.compl_eq_empty_iff S).1 hSneU)
        have hrecurse : ∀ (T : Finset V'), T.Nonempty → Tᶜ.Nonempty → edgeCut ends' T = {e} →
            tw ≤ ((toSimpleGraph ends').induce (T : Set V')).treewidth →
            2 ^ ((tw - 1) / 12) ≤ s := by
          intro T hTne ⟨x, hx⟩ hcutT htwT
          have hlt : T.card < Fintype.card V' := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.2
              ⟨Finset.subset_univ T, fun h => Finset.mem_compl.1 hx (h ▸ Finset.mem_univ x)⟩)
          let ET := Finset.univ.filter fun f : E' => ∀ v : V', v ∈ ends' f → v ∈ T
          have hET : ∀ f ∈ ET, ∀ v : V', v ∈ ends' f → v ∈ T := fun _ hf => (mem_filter.1 hf).2
          obtain ⟨χT, -, hregT⟩ := regularRefutableInSize_of_subgraph hG' hTne hET hreg
          have htw_sub := treewidth_induce_le_subgraphEnds (ends := ends') T
          exact (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right (by omega))).trans
            (ih {v // v ∈ T} {e // e ∈ ET} (subgraphEnds hET) χT
              (by rw [Fintype.card_coe]; omega) (connected_of_bridge_side hG' hTne hcutT) hregT)
        by_cases hside : tw ≤ ((toSimpleGraph ends').induce (S : Set V')).treewidth
        · exact hrecurse S hSne hSc_ne he_cut hside
        · exact hrecurse Sᶜ hSc_ne (by simpa using hSne) (by rw [edgeCut_compl, he_cut])
            (by rw [Finset.coe_compl]; omega)

end RegularLowerBound

end Cslib.Logic.PL.Tseitin
