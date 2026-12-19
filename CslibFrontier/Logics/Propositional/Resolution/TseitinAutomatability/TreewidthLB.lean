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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
  have hne : {m | ∃ S : Finset V, (S ∩ W).card = m ∧ Implies ends χ S c}.Nonempty :=
    ⟨_, Finset.univ, rfl, h⟩
  obtain ⟨S₀, hS₀W, hS₀imp⟩ := Nat.sInf_mem hne
  let cand : Finset (Finset V) :=
    Finset.univ.filter fun S => (S ∩ W).card = μOn ends χ W c ∧ Implies ends χ S c
  obtain ⟨S, hScand, hSmin⟩ := Finset.exists_min_image cand Finset.card
    ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₀W, hS₀imp⟩⟩
  obtain ⟨-, hSW, hSimp⟩ := Finset.mem_filter.1 hScand
  refine ⟨S, hSW, hSimp, fun v hv hvimp => ?_⟩
  have hle := μOn_le (W := W) hvimp
  have hsub : (S.erase v ∩ W).card ≤ (S ∩ W).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset v S))
  have heq : (S.erase v ∩ W).card = μOn ends χ W c := by omega
  have hmem : S.erase v ∈ cand := Finset.mem_filter.2 ⟨Finset.mem_univ _, heq, hvimp⟩
  have hcard : S.card ≤ (S.erase v).card := hSmin (S.erase v) hmem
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
      ∀ d ∈ ls₀, ∃ c ∈ CNF.tseitinFormula ends χ, c ∈ ls₀ := by
    intro ls₀ hpf₀
    induction hpf₀ with
    | nil => intro _ hd; cases hd
    | @mem _ c _ hc _ => intro _ _; exact ⟨c, hc, List.mem_cons_self⟩
    | @resolvent _ c₁ _ _ _ h₁ _ _ _ ih₀ =>
      intro _ _
      obtain ⟨c, hcφ, hcls⟩ := ih₀ c₁ h₁
      exact ⟨c, hcφ, List.mem_cons_of_mem _ hcls⟩
  obtain ⟨c, hcφ, hcls⟩ := hmem_ax hpf [] hnil
  have hc0 : c.toFinset.card = 0 := Nat.le_zero.1 (hwidth c hcls)
  rw [Finset.card_eq_zero] at hc0
  have hcnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
    Finset.notMem_empty l (hc0 ▸ List.mem_toFinset.2 hl)
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hcφ
  obtain ⟨y, hy⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
  have hinc_empty : incidence ends v = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    have hmem : (e, !y e) ∈ c := hy ▸ Clause.mem_exclude.2 ⟨he, rfl⟩
    rw [hcnil] at hmem
    cases hmem
  have hGbot : toSimpleGraph ends = ⊥ := by
    ext x y
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hxy
    have hzv : ∃ z : V, z ≠ v := by
      by_cases hx : x = v
      · exact ⟨y, fun hy => hxy.ne (hx.trans hy.symm)⟩
      · exact ⟨x, hx⟩
    obtain ⟨z, hzv⟩ := hzv
    obtain ⟨p⟩ := hG.preconnected v z
    cases p with
    | nil => exact hzv rfl
    | @cons _ u _ hvu _ =>
      obtain ⟨⟨e, heends⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hvu
      have heinc : e ∈ incidence ends v := (mem_incidence_of_ends_eq heends).2 ⟨Or.inl rfl, hne⟩
      rw [hinc_empty] at heinc
      exact Finset.notMem_empty e heinc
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
    have hvimp : Implies ends χ {v} c := fun σ hσ =>
      (CNF.eval_eq_true_iff σ _).1
        ((CNF.eval_parityOnEq_eq_true_iff _ _ σ).2 (hσ v (Finset.mem_singleton_self v))) c hv
    have hμ1 : μOn ends χ W c ≤ 1 :=
      (μOn_le hvimp).trans ((Finset.card_le_card Finset.inter_subset_left).trans
        (Finset.card_singleton v).le)
    exact Or.inl (List.forall_mem_cons.2 ⟨hμ1.trans hw_pos, hall⟩)
  | @resolvent ls' c₁ c₂ e hp h₁ h₂ _ _ ih =>
    refine ih.elim (fun hall => ?_) fun ⟨d, hd, hd'⟩ =>
      Or.inr ⟨d, List.mem_cons_of_mem _ hd, hd'⟩
    obtain ⟨S₁, hS₁W, hi₁, -⟩ :=
      exists_min_of_implies_univ (W := W) (implies_univ_of_isProof hp h₁)
    obtain ⟨S₂, hS₂W, hi₂, -⟩ :=
      exists_min_of_implies_univ (W := W) (implies_univ_of_isProof hp h₂)
    have hsub : μOn ends χ W (c₁.resolvent c₂ e) ≤ μOn ends χ W c₁ + μOn ends χ W c₂ := by
      calc μOn ends χ W (c₁.resolvent c₂ e)
          ≤ ((S₁ ∪ S₂) ∩ W).card := μOn_le (hi₁.resolvent hi₂ e)
        _ = ((S₁ ∩ W) ∪ (S₂ ∩ W)).card := by rw [Finset.union_inter_distrib_right]
        _ ≤ (S₁ ∩ W).card + (S₂ ∩ W).card := Finset.card_union_le _ _
        _ = μOn ends χ W c₁ + μOn ends χ W c₂ := by rw [hS₁W, hS₂W]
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
  by_contra hlt
  push Not at hlt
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
    let f (e : E) : Literal E :=
      if he : e ∈ edgeCut ends S then
        (e, Classical.choose (exists_mem_of_mem_edgeCut himp hmin he))
      else (e, false)
    have hcut_le : (edgeCut ends S).card ≤ w :=
      (Finset.card_le_card_of_injOn f
        (fun e he => by
          have he' : e ∈ edgeCut ends S := Finset.mem_coe.1 he
          simp only [f, he', ↓reduceDIte]
          exact List.mem_toFinset.2
            (Classical.choose_spec (exists_mem_of_mem_edgeCut himp hmin he')))
        (fun e₁ he₁ e₂ he₂ heq => by
          have he₁' : e₁ ∈ edgeCut ends S := Finset.mem_coe.1 he₁
          have he₂' : e₂ ∈ edgeCut ends S := Finset.mem_coe.1 he₂
          simp only [f, he₁', he₂', ↓reduceDIte] at heq
          exact congrArg Prod.fst heq)).trans (hwidth c hc)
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
    | @mem rest c _ hc ih =>
      obtain ⟨ls', hp', hlen', hmap⟩ := ih
      obtain ⟨d, hd, hdc⟩ := hsub c hc
      exact ⟨d :: ls', hp'.mem hd, Nat.succ_le_succ hlen', fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact ⟨d, List.mem_cons_self, hdc⟩
        · obtain ⟨c', hc', hsub'⟩ := hmap x hx'
          exact ⟨c', List.mem_cons_of_mem d hc', hsub'⟩⟩
    | @resolvent rest c₁ c₂ v _ h₁ h₂ _ _ ih =>
      obtain ⟨ls', hp', hlen', hmap⟩ := ih
      obtain ⟨d₁, hd₁, hsub₁⟩ := hmap c₁ h₁
      obtain ⟨d₂, hd₂, hsub₂⟩ := hmap c₂ h₂
      by_cases hv₁ : (v, true) ∈ d₁
      · by_cases hv₂ : (v, false) ∈ d₂
        · refine ⟨d₁.resolvent d₂ v :: ls', hp'.resolvent v hd₁ hd₂ hv₁ hv₂,
            Nat.succ_le_succ hlen', fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact ⟨_, List.mem_cons_self, Clause.resolvent_subset_resolvent hsub₁ hsub₂⟩
          · obtain ⟨c', hc', hsub'⟩ := hmap x hx'
            exact ⟨c', List.mem_cons_of_mem _ hc', hsub'⟩
        · refine ⟨ls', hp', hlen'.trans (Nat.le_succ _), fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact ⟨d₂, hd₂, Clause.subset_resolvent_right hsub₂ hv₂⟩
          · exact hmap x hx'
      · refine ⟨ls', hp', hlen'.trans (Nat.le_succ _), fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact ⟨d₁, hd₁, Clause.subset_resolvent_left hsub₁ hv₁⟩
        · exact hmap x hx'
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
  have hfalse : Cslib.parityOn Finset.univ χ = false := Bool.eq_false_iff.2 hne
  obtain ⟨σ, hσ⟩ := (CNF.satisfiable_tseitinFormula_iff hG).2 hfalse
  obtain ⟨ls, hpf, hnil, -⟩ := h
  have := (hpf.derives hnil).eval_eq_true hσ
  simp [Clause.eval] at this

private theorem extend_some_eq_some_iff {E E' : Type*} {emb : E' → E} (hemb : emb.Injective)
    {e : E} {e' : E'} :
    Function.extend emb some (fun _ => none) e = some e' ↔ emb e' = e := by
  constructor
  · intro h
    by_cases hex : ∃ x : E', emb x = e
    · obtain ⟨x, rfl⟩ := hex
      rw [hemb.extend_apply] at h
      exact congrArg emb (Option.some.inj h).symm
    · rw [Function.extend_apply' _ _ _ hex] at h
      cases h
  · rintro rfl
    exact hemb.extend_apply _ _ _

open scoped Classical in
/-- Restrict a Read-Once `DecisionDAG` along an injective embedding `emb : E' → E`, fixing all
variables outside `Set.range emb` according to `fixVal : E → Bool` and remapping leaf outputs via
`mapLeaf`. -/
private noncomputable def restrictDecisionTarget {E E' α β : Type*}
    (D : DecisionDAG E α) (emb : E' → E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β)
    (i : Fin D.size) : DecisionStep E' β i.val × { t : Fin D.size // t.val ≤ i.val } :=
  match D.step i with
  | .leaf a => (.leaf (mapLeaf a), ⟨i, le_rfl⟩)
  | .branch e zero one =>
    let tz := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩).2
    let to_ := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩).2
    match Function.extend emb some (fun _ => none) e with
    | some e' =>
      (.branch e'
        ⟨tz.val.val, Nat.lt_of_le_of_lt tz.property zero.isLt⟩
        ⟨to_.val.val, Nat.lt_of_le_of_lt to_.property one.isLt⟩,
       ⟨i, le_rfl⟩)
    | none =>
      if fixVal e then
        (.leaf b₀, ⟨to_.val, Nat.le_trans to_.property (Nat.le_of_lt one.isLt)⟩)
      else
        (.leaf b₀, ⟨tz.val, Nat.le_trans tz.property (Nat.le_of_lt zero.isLt)⟩)
termination_by i.val

/-- Restricted `DecisionDAG` on `E'` of the exact same size `D.size`. -/
private noncomputable def restrictDecisionDAG {E E' α β : Type*}
    (D : DecisionDAG E α) (emb : E' → E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β) :
    DecisionDAG E' β where
  size := D.size
  step i := (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).1
  start := (restrictDecisionTarget D emb fixVal mapLeaf b₀ D.start).2.val

private theorem restrictDecisionTarget_leaf {E E' α β : Type*}
    (D : DecisionDAG E α) (emb : E' → E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β)
    {i : Fin D.size} {a : α} (hst : D.step i = .leaf a) :
    restrictDecisionTarget D emb fixVal mapLeaf b₀ i = (.leaf (mapLeaf a), ⟨i, le_rfl⟩) := by
  rw [restrictDecisionTarget, hst]

private theorem restrictDecisionTarget_branch_some {E E' α β : Type*}
    (D : DecisionDAG E α) (emb : E' → E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β)
    {i : Fin D.size} {e : E} {zero one : Fin i.val} (hst : D.step i = .branch e zero one)
    {e' : E'} (hpre : Function.extend emb some (fun _ => none) e = some e') :
    let tz := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩).2
    let to_ := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩).2
    restrictDecisionTarget D emb fixVal mapLeaf b₀ i =
      (.branch e'
        ⟨tz.val.val, Nat.lt_of_le_of_lt tz.property zero.isLt⟩
        ⟨to_.val.val, Nat.lt_of_le_of_lt to_.property one.isLt⟩,
       ⟨i, le_rfl⟩) := by
  intro tz to_
  conv_lhs => rw [restrictDecisionTarget]
  rw [hst]
  simp only [hpre]
  rfl

private theorem restrictDecisionTarget_branch_none {E E' α β : Type*}
    (D : DecisionDAG E α) (emb : E' → E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β)
    {i : Fin D.size} {e : E} {zero one : Fin i.val} (hst : D.step i = .branch e zero one)
    (hpre : Function.extend emb some (fun _ => none) e = none) :
    let tz := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩).2
    let to_ := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩).2
    restrictDecisionTarget D emb fixVal mapLeaf b₀ i =
      if fixVal e then
        (.leaf b₀, ⟨to_.val, Nat.le_trans to_.property (Nat.le_of_lt one.isLt)⟩)
      else
        (.leaf b₀, ⟨tz.val, Nat.le_trans tz.property (Nat.le_of_lt zero.isLt)⟩) := by
  intro tz to_
  conv_lhs => rw [restrictDecisionTarget]
  rw [hst]
  simp only [hpre]
  rfl

private theorem restrictDecisionDAG_eval {E E' α β : Type*}
    (D : DecisionDAG E α) {emb : E' → E} (hemb : emb.Injective)
    (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β) (σ' : E' → Bool) (σ : E → Bool)
    (hagree : ∀ e' : E', σ (emb e') = σ' e')
    (hfix : ∀ e : E, (∀ e' : E', emb e' ≠ e) → σ e = fixVal e) :
    ∀ i : Fin D.size,
      (restrictDecisionDAG D emb fixVal mapLeaf b₀).evalFrom
        (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val σ' =
        mapLeaf (D.evalFrom i σ) := by
  intro i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    let D' := restrictDecisionDAG D emb fixVal mapLeaf b₀
    change decisionDAGEval D'.step (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val σ' =
      mapLeaf (decisionDAGEval D.step i σ)
    cases hst : D.step i with
    | leaf a =>
      have hres := restrictDecisionTarget_leaf D emb fixVal mapLeaf b₀ hst
      have hstep : D'.step i = .leaf (mapLeaf a) := congrArg Prod.fst hres
      rw [show (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val = i from
        congrArg (fun p => p.2.val) hres,
        decisionDAGEval_leaf D'.step hstep, decisionDAGEval_leaf D.step hst]
    | branch e zero one =>
      let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
      let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
      have ihz := ih iz zero.isLt
      have iho := ih io one.isLt
      rw [decisionDAGEval_branch D.step hst]
      cases hpre : Function.extend emb some (fun _ => none) e with
      | some e' =>
        have hres := restrictDecisionTarget_branch_some D emb fixVal mapLeaf b₀ hst hpre
        have hstep : D'.step i = _ := congrArg Prod.fst hres
        rw [show (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val = i from
          congrArg (fun p => p.2.val) hres, decisionDAGEval_branch D'.step hstep]
        have hσe : σ e = σ' e' :=
          (congrArg σ ((extend_some_eq_some_iff hemb).1 hpre)).symm.trans (hagree e')
        rw [hσe]
        cases σ' e'
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihz
        · simp only [↓reduceIte]; exact iho
      | none =>
        have hres := restrictDecisionTarget_branch_none D emb fixVal mapLeaf b₀ hst hpre
        have hσe : σ e = fixVal e := hfix e fun e' h => by
          rw [← h, hemb.extend_apply] at hpre
          cases hpre
        rw [hσe]
        cases hf : fixVal e
        · have htgt : (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val =
              (restrictDecisionTarget D emb fixVal mapLeaf b₀ iz).2.val := by
            rw [hres, hf]; rfl
          simpa only [htgt, Bool.false_eq_true, ↓reduceIte] using ihz
        · have htgt : (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val =
              (restrictDecisionTarget D emb fixVal mapLeaf b₀ io).2.val := by
            rw [hres, hf]; rfl
          simpa only [htgt, ↓reduceIte] using iho

private theorem restrictDecisionDAG_isReadOnce {E E' α β : Type*}
    (D : DecisionDAG E α) {emb : E' → E} (hemb : emb.Injective)
    (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β) (hro : D.IsReadOnce) :
    (restrictDecisionDAG D emb fixVal mapLeaf b₀).IsReadOnce := by
  let D' := restrictDecisionDAG D emb fixVal mapLeaf b₀
  have hlift : ∀ (i : Fin D.size) (k : Fin D'.size),
      k = (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val →
      ∀ vs : List E', D'.Path k vs →
        ∃ ws : List E, D.Path i ws ∧ List.Sublist (vs.map emb) ws := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      intro k hk vs hp
      cases hst : D.step i with
      | leaf a =>
        have hres := restrictDecisionTarget_leaf D emb fixVal mapLeaf b₀ hst
        have hki : k = i := hk.trans (congrArg (fun p => p.2.val) hres)
        have hstep : D'.step k = .leaf (mapLeaf a) := hki ▸ congrArg Prod.fst hres
        cases hp with
        | leaf _ => exact ⟨[], .leaf hst, .slnil⟩
        | branch_zero hm _ => rw [hstep] at hm; cases hm
        | branch_one hm _ => rw [hstep] at hm; cases hm
      | branch e zero one =>
        let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
        let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
        cases hpre : Function.extend emb some (fun _ => none) e with
        | some e' =>
          have hres := restrictDecisionTarget_branch_some D emb fixVal mapLeaf b₀ hst hpre
          have hki : k = i := hk.trans (congrArg (fun p => p.2.val) hres)
          subst hki
          have hstep : D'.step k = _ := congrArg Prod.fst hres
          have hemb_e : emb e' = e := (extend_some_eq_some_iff hemb).1 hpre
          have hbranch : ∀ {c : Fin k.val} {ic : Fin D.size} {vs' : List E'},
              ic.val < k.val →
              c.val = (restrictDecisionTarget D emb fixVal mapLeaf b₀ ic).2.val.val →
              D'.Path ⟨c.val, Nat.lt_trans c.isLt k.isLt⟩ vs' →
              (∀ ws, D.Path ic ws → D.Path k (e :: ws)) →
              ∃ ws : List E, D.Path k ws ∧ List.Sublist ((e' :: vs').map emb) ws := by
            intro c ic vs' hic hcv hp' hmk
            obtain ⟨ws, hws, hsub⟩ := ih ic hic _ (Fin.ext hcv) vs' hp'
            refine ⟨e :: ws, hmk ws hws, ?_⟩
            rw [List.map_cons, hemb_e]
            exact List.Sublist.cons_cons e hsub
          cases hp with
          | leaf hm => rw [hstep] at hm; cases hm
          | @branch_zero _ v l' r' vs' hm hp' =>
            rw [hstep] at hm
            injection hm with hveq hleq _
            subst hveq
            exact hbranch zero.isLt (congrArg Fin.val hleq).symm hp' (fun _ => .branch_zero hst)
          | @branch_one _ v l' r' vs' hm hp' =>
            rw [hstep] at hm
            injection hm with hveq _ hreq
            subst hveq
            exact hbranch one.isLt (congrArg Fin.val hreq).symm hp' (fun _ => .branch_one hst)
        | none =>
          have hres := restrictDecisionTarget_branch_none D emb fixVal mapLeaf b₀ hst hpre
          cases hf : fixVal e
          · have hkt : k = (restrictDecisionTarget D emb fixVal mapLeaf b₀ iz).2.val :=
              hk.trans (by rw [hres, hf]; rfl)
            obtain ⟨ws, hws, hsub⟩ := ih iz zero.isLt k hkt vs hp
            exact ⟨e :: ws, .branch_zero hst hws, List.Sublist.cons e hsub⟩
          · have hkt : k = (restrictDecisionTarget D emb fixVal mapLeaf b₀ io).2.val :=
              hk.trans (by rw [hres, hf]; rfl)
            obtain ⟨ws, hws, hsub⟩ := ih io one.isLt k hkt vs hp
            exact ⟨e :: ws, .branch_one hst hws, List.Sublist.cons e hsub⟩
  intro vs hp
  obtain ⟨ws, hws, hsub⟩ := hlift D.start D'.start rfl vs hp
  exact List.Nodup.of_map emb ((hro ws hws).sublist hsub)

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
  refine SimpleGraph.Connected.mk fun x y => ?_
  have htoNone : ∀ z : Option {v : V // v ∉ S},
      (toSimpleGraph (fun e : {e : E // e ∉ ES} => (ends e.val).map proj)).Reachable z none := by
    rintro (_ | ⟨v, hv⟩)
    · exact SimpleGraph.Reachable.refl none
    · obtain ⟨s₀, hs₀⟩ := hSne
      obtain ⟨p⟩ := hG.preconnected v s₀
      suffices ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b),
          (toSimpleGraph (fun e : {e : E // e ∉ ES} => (ends e.val).map proj)).Reachable
            (proj a) (proj b) by
        have hr := this p
        have hpv : proj v = some ⟨v, hv⟩ := by simp [proj, hv]
        have hps : proj s₀ = none := by simp [proj, hs₀]
        rwa [hpv, hps] at hr
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u w t huw q' ih =>
        obtain ⟨⟨e, heends⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).1 huw
        by_cases hpeq : proj u = proj w
        · exact hpeq ▸ ih
        · have heNotES : e ∉ ES := fun heES => by
            have huS : u ∈ S := hES e heES u (heends ▸ Sym2.mem_mk_left u w)
            have hwS : w ∈ S := hES e heES w (heends ▸ Sym2.mem_mk_right u w)
            exact hpeq (by simp [proj, huS, hwS])
          have hadj : (toSimpleGraph (fun e : {e : E // e ∉ ES} => (ends e.val).map proj)).Adj
              (proj u) (proj w) := by
            rw [toSimpleGraph, SimpleGraph.fromEdgeSet_adj]
            exact ⟨⟨⟨e, heNotES⟩, by dsimp only; rw [heends]; rfl⟩, hpeq⟩
          exact hadj.reachable.trans ih
  exact (htoNone x).trans (htoNone y).symm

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
  have hproj_eq_some : ∀ {x : V}, proj x = some ⟨v, hv⟩ → x = v := fun {x} hx => by
    by_cases hxS : x ∈ S
    · simp [proj, hxS] at hx
    · simp only [proj, hxS, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hx
      exact hx
  simp only [Cslib.parityOn_eq_sum]
  refine Finset.sum_bij (fun e he => ⟨e, fun heES => hv (hES e heES v (mem_incidence.1 he).1)⟩)
    ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_ ?_
  · intro e he
    rw [mem_incidence] at he ⊢
    obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
    have hvab : v = a ∨ v = b := by simpa [hab] using he.1
    have hne : a ≠ b := by simpa [hab] using he.2
    have hproj : proj v = some ⟨v, hv⟩ := by simp [proj, hv]
    dsimp only [ends']
    rw [hab]
    refine ⟨hvab.elim (fun h => h ▸ hproj ▸ Sym2.mem_mk_left _ _)
        (fun h => h ▸ hproj ▸ Sym2.mem_mk_right _ _), ?_⟩
    dsimp only [Sym2.map_mk]
    rw [Sym2.mk_isDiag_iff]
    intro hpeq
    rcases hvab with rfl | rfl
    · exact hne (hproj_eq_some (hpeq.symm.trans hproj)).symm
    · exact hne (hproj_eq_some (hpeq.trans hproj))
  · intro ⟨e, heNotES⟩ heinc
    rw [mem_incidence] at heinc
    obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
    dsimp only [ends'] at heinc
    rw [hab] at heinc
    have hne_ab : a ≠ b := fun h => heinc.2 (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have hmem_ab : some ⟨v, hv⟩ = proj a ∨ some ⟨v, hv⟩ = proj b := by simpa using heinc.1
    refine ⟨e, (mem_incidence_of_ends_eq hab).2
      ⟨hmem_ab.elim (fun h => Or.inl (hproj_eq_some h.symm).symm)
        (fun h => Or.inr (hproj_eq_some h.symm).symm), hne_ab⟩, rfl⟩
  · intro e he
    exact dite_eq_right (fun heES => hv (hES e heES v (mem_incidence.1 he).1))

omit [DecidableEq E] in
/-- **External-vertex satisfaction lemma**: given a connected multigraph `ends : E → Sym2 V` with
odd total charge `χ` and any nonempty vertex subset `S` with internal edge set `ES` (every edge in
`ES` has both endpoints in `S`), there exists a fixed assignment `αOut : E → Bool` (zero on `ES`)
satisfying every vertex `v ∉ S`, leaving an odd induced charge `χS` on `S`. -/
private theorem exists_external_satisfying_assignment {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) {χ : V → Bool}
    (hodd : Cslib.parityOn Finset.univ χ = true)
    {S : Finset V} (hSne : S.Nonempty) {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) :
    ∃ (αOut : E → Bool),
      (∀ e ∈ ES, αOut e = false) ∧
      (∀ v : V, v ∉ S → Cslib.parityOn (incidence ends v) αOut = χ v) ∧
      Cslib.parityOn S (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut) = true := by
  classical
  let proj (v : V) : Option {v : V // v ∉ S} := if hv : v ∈ S then none else some ⟨v, hv⟩
  let ends' : {e : E // e ∉ ES} → Sym2 (Option {v : V // v ∉ S}) := fun e => (ends e.val).map proj
  let χ' : Option {v : V // v ∉ S} → Bool
    | none => false
    | some v => χ v.val
  obtain ⟨σ', hσ'⟩ :=
    exists_forall_parityOn_incidence_eq (connected_contract_complement hG hSne hES) χ' none
  let αOut : E → Bool := fun e => if he : e ∈ ES then false else σ' ⟨e, he⟩
  have hαext : ∀ v : V, v ∉ S → Cslib.parityOn (incidence ends v) αOut = χ v := fun v hv => by
    rw [parityOn_incidence_contract_eq hES σ' hv, hσ' (some ⟨v, hv⟩)]
    simp [χ']
  refine ⟨αOut, fun e he => dite_eq_left he, hαext, ?_⟩
  have hhand := parityOn_univ_parityOn_incidence_eq_false (ends := ends) αOut
  have hsplit :
      Cslib.parityOn Finset.univ (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut) =
      true := by
    have hxor := map_add (Cslib.parityOnAddMonoidHom (Finset.univ : Finset V))
      χ (fun v => Cslib.parityOn (incidence ends v) αOut)
    change Cslib.parityOn Finset.univ (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut) =
      (Cslib.parityOn Finset.univ χ ^^
        Cslib.parityOn Finset.univ (fun v => Cslib.parityOn (incidence ends v) αOut)) at hxor
    rw [hxor, hodd, hhand]; rfl
  have hpart : (Finset.univ : Finset V) = S ∪ Sᶜ := (Finset.union_compl S).symm
  rw [hpart, Cslib.parityOn_union disjoint_compl_right] at hsplit
  have hcompl_zero : Cslib.parityOn Sᶜ (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut) =
      false := by
    rw [Cslib.parityOn_eq_sum]
    exact Finset.sum_eq_zero fun v hv => by
      rw [hαext v (Finset.mem_compl.1 hv), Bool.xor_self]; rfl
  simpa [hcompl_zero] using hsplit

omit [Fintype V] in
/-- Parity splitting on `incidence ends v` between internal edges `ES` and external edges `E \ ES`
when `αOut` vanishes on `ES` and `g` agrees with `αOut` outside `ES`. -/
private theorem parityOn_incidence_split_subgraph {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) {v : V} (hvS : v ∈ S)
    {g αOut : E → Bool} (hαES : ∀ e ∈ ES, αOut e = false)
    (hagree_out : ∀ e ∈ incidence ends v, e ∉ ES → g e = αOut e) :
    Cslib.parityOn (incidence ends v) g =
      (Cslib.parityOn (incidence (subgraphEnds hES) ⟨v, hvS⟩)
        (fun e =>
          decide (e ∈ (incidence (subgraphEnds hES) ⟨v, hvS⟩).filter fun e => g e.val = true)) ^^
        Cslib.parityOn (incidence ends v) αOut) := by
  classical
  have hpart : incidence ends v = (incidence ends v ∩ ES) ∪ (incidence ends v \ ES) := by
    ext e; by_cases he : e ∈ ES <;> simp
  have hdisj : Disjoint (incidence ends v ∩ ES) (incidence ends v \ ES) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
  rw [hpart, Cslib.parityOn_union hdisj, Cslib.parityOn_union hdisj]
  have hES_zero : Cslib.parityOn (incidence ends v ∩ ES) αOut = false := by
    rw [Cslib.parityOn_eq_sum]
    exact Finset.sum_eq_zero fun e he => hαES e (Finset.mem_inter.1 he).2
  have hout_eq : Cslib.parityOn (incidence ends v \ ES) g =
      Cslib.parityOn (incidence ends v \ ES) αOut :=
    Cslib.parityOn_congr fun e he =>
      hagree_out e (Finset.mem_sdiff.1 he).1 (Finset.mem_sdiff.1 he).2
  have hin_eq : Cslib.parityOn (incidence ends v ∩ ES) g =
      Cslib.parityOn (incidence (subgraphEnds hES) ⟨v, hvS⟩)
        (fun e =>
          decide (e ∈ (incidence (subgraphEnds hES) ⟨v, hvS⟩).filter fun e => g e.val = true)) := by
    simp only [Cslib.parityOn_eq_sum]
    refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_inter.1 he).2⟩) ?_ ?_ ?_ ?_
    · intro e he; exact (mem_incidence_subgraphEnds hES ⟨v, hvS⟩ _).2 (Finset.mem_inter.1 he).1
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro ⟨e, heES⟩ heinc
      exact ⟨e, Finset.mem_inter.2
        ⟨(mem_incidence_subgraphEnds hES ⟨v, hvS⟩ ⟨e, heES⟩).1 heinc, heES⟩, rfl⟩
    · intro e he
      have heinc := (mem_incidence_subgraphEnds hES ⟨v, hvS⟩ ⟨e, (Finset.mem_inter.1 he).2⟩).2
        (Finset.mem_inter.1 he).1
      simp [heinc]
  rw [hES_zero, Bool.false_xor, hout_eq, hin_eq]

omit [DecidableEq E] in
private theorem exists_external_odd_charge {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {χ : V → Bool} (hodd : Cslib.parityOn Finset.univ χ = true)
    {S : Finset V} (hSne : S.Nonempty) {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) :
    ∃ (αOut : E → Bool) (χS : {v // v ∈ S} → Bool),
      (∀ e ∈ ES, αOut e = false) ∧
      (∀ v : V, v ∉ S → Cslib.parityOn (incidence ends v) αOut = χ v) ∧
      (∀ v : {v // v ∈ S}, χS v = (χ v.val ^^ Cslib.parityOn (incidence ends v.val) αOut)) ∧
      Cslib.parityOn Finset.univ χS = true := by
  obtain ⟨αOut, hαES, hαext, hoddS⟩ := exists_external_satisfying_assignment hG hodd hSne hES
  let χS : {v // v ∈ S} → Bool := fun v => χ v.val ^^ Cslib.parityOn (incidence ends v.val) αOut
  have hoddS' : Cslib.parityOn Finset.univ χS = true := by
    have heq : Cslib.parityOn Finset.univ χS =
        Cslib.parityOn S (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut) := by
      rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum]
      exact Finset.sum_coe_sort S (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut)
    rw [heq]; exact hoddS
  exact ⟨αOut, χS, hαES, hαext, fun _ => rfl, hoddS'⟩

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
    have heq : Cslib.parityOn (incidence ends v) g = Cslib.parityOn (incidence ends v) αOut :=
      Cslib.parityOn_congr fun e he =>
        hagree_out e he fun heES => hvnot (hES e heES v (mem_incidence.1 he).1)
    exact hg_neq (heq.trans (hαext v hvnot))
  let A' : Finset {e // e ∈ ES} :=
    (incidence (subgraphEnds hES) ⟨v, hvS⟩).filter fun e => g e.val = true
  have hpar_split := parityOn_incidence_split_subgraph hES hvS hαES hagree_out
  have hA'neq : Cslib.parityOn (incidence (subgraphEnds hES) ⟨v, hvS⟩)
      (fun e => decide (e ∈ A')) ≠ χS ⟨v, hvS⟩ := by
    intro heq
    apply hg_neq
    rw [hpar_split, heq, hχS ⟨v, hvS⟩]
    cases χ v <;> cases Cslib.parityOn (incidence ends v) αOut <;> rfl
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
  have hodd := parityOn_univ_eq_true_of_refutableInSize hG h
  obtain ⟨αOut, χS, hαES, hαext, hχS, hoddS'⟩ := exists_external_odd_charge hG hodd hSne hES
  refine ⟨χS, hoddS', ?_⟩
  let ρ : E → Option Bool := fun e => if e ∈ ES then none else some (αOut e)
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  obtain ⟨ls', hpf', hsub_nil, ks, hks, -, hF2⟩ := hpf.restrictBy ρ
  obtain ⟨c0, hc0, hc0_sub⟩ := hsub_nil [] hnil (by simp)
  have hc0_eq : c0 = [] := List.sublist_nil.1 hc0_sub
  have hres_size : ((CNF.tseitinFormula ends χ).restrictBy ρ).RefutableInSize s :=
    ⟨ls', hpf', hc0_eq ▸ hc0, hF2.length_eq.le.trans (hks.length_le.trans hlen)⟩
  have hsubsumed : ∀ c ∈ (CNF.tseitinFormula ends χ).restrictBy ρ,
      ∃ d ∈ (CNF.tseitinFormula (subgraphEnds hES) χS).relabel (Subtype.val : {e // e ∈ ES} → E),
        ∀ l ∈ d, l ∈ c := by
    intro c hc
    obtain ⟨c₀, hc₀, hnsat, rfl⟩ := CNF.mem_restrictBy.1 hc
    obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc₀
    simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_powerset] at hv
    obtain ⟨A, ⟨_, hAneq⟩, rfl⟩ := hv
    let y : E → Bool := fun e => decide (e ∈ A)
    have hagree_out : ∀ e ∈ incidence ends v, e ∉ ES → y e = αOut e := by
      intro e he heES
      have hne := hnsat (e, !y e) (Clause.mem_exclude.2 ⟨he, rfl⟩)
      simp only [ρ, heES, ↓reduceIte, ne_eq, Option.some.injEq] at hne
      revert hne
      cases y e <;> cases αOut e <;> decide
    obtain ⟨hvS, A', hcl_mem, hval⟩ :=
      exists_subgraph_clause_of_agree hES hαES hαext hχS hAneq hagree_out
    refine ⟨Clause.relabel Subtype.val (Clause.exclude (incidence (subgraphEnds hES) ⟨v, hvS⟩)
        (fun e => decide (e ∈ A'))), List.mem_map.2 ⟨_, hcl_mem, rfl⟩, fun l hl => ?_⟩
    simp only [Clause.relabel, List.mem_map] at hl
    obtain ⟨⟨⟨e, heES⟩, b⟩, hl', rfl⟩ := hl
    have hm := Clause.mem_exclude.1 hl'
    rw [List.mem_filter]
    refine ⟨Clause.mem_exclude.2 ⟨(mem_incidence_subgraphEnds hES ⟨v, hvS⟩ ⟨e, heES⟩).1 hm.1,
      by dsimp at hm ⊢; rw [hm.2, hval ⟨e, heES⟩ hm.1]⟩, by simp [ρ, heES]⟩
  exact (refutableInSize_of_subsumed hsubsumed hres_size).of_relabel Subtype.val_injective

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
  have hodd := parityOn_univ_eq_true_of_refutableInSize hG h.refutableInSize
  obtain ⟨αOut, χS, hαES, hαext, hχS, hoddS'⟩ := exists_external_odd_charge hG hodd hSne hES
  refine ⟨χS, hoddS', ?_⟩
  obtain ⟨D, hro, hfind, hDsz⟩ :=
    (CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG _ _).1 h
  let φS := CNF.tseitinFormula (subgraphEnds hES) χS
  have hφS_ne : ∃ d₀, d₀ ∈ φS := by
    have hunsat : ¬ φS.Satisfiable := CNF.not_satisfiable_tseitinFormula hoddS'
    by_contra hnone
    push Not at hnone
    exact hunsat ⟨fun _ => false, (CNF.eval_eq_true_iff _ _).2 fun c hc => absurd hc (hnone c)⟩
  obtain ⟨d₀, hd₀⟩ := hφS_ne
  let mapLeaf (c : Clause E) : Clause {e // e ∈ ES} :=
    if h : ∃ d ∈ φS, ∀ l ∈ d, (l.1.val, l.2) ∈ c then Classical.choose h else d₀
  let D' := restrictDecisionDAG D (Subtype.val : {e // e ∈ ES} → E) αOut mapLeaf d₀
  rw [CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG]
  refine ⟨D', restrictDecisionDAG_isReadOnce D Subtype.val_injective αOut mapLeaf d₀ hro, ?_, hDsz⟩
  intro σ'
  let σ : E → Bool := fun e => if he : e ∈ ES then σ' ⟨e, he⟩ else αOut e
  have hagree : ∀ e' : {e // e ∈ ES}, σ e'.val = σ' e' := fun ⟨e, he⟩ => by simp [σ, he]
  have hfix : ∀ e : E, (∀ e' : {e // e ∈ ES}, e'.val ≠ e) → σ e = αOut e := fun e hne => by
    have he : e ∉ ES := fun he => hne ⟨e, he⟩ rfl
    simp [σ, he]
  have hev : D'.eval σ' = mapLeaf (D.eval σ) :=
    restrictDecisionDAG_eval D Subtype.val_injective αOut mapLeaf d₀ σ' σ hagree hfix D.start
  obtain ⟨hc_mem, hc_false⟩ := hfind σ
  have hex_d : ∃ d ∈ φS, ∀ l ∈ d, (l.1.val, l.2) ∈ D.eval σ := by
    obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc_mem
    simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_powerset] at hv
    obtain ⟨A, ⟨_, hAneq⟩, hc_eq⟩ := hv
    let y : E → Bool := fun e => decide (e ∈ A)
    have hσy : ∀ e ∈ incidence ends v, σ e = y e := fun e he => by
      by_contra hne
      have ht : (D.eval σ).eval σ = true := by
        rw [← hc_eq, Clause.eval_exclude_eq_true_iff]
        exact ⟨e, he, hne⟩
      rw [ht] at hc_false
      exact Bool.false_ne_true hc_false.symm
    have hσ_neq : Cslib.parityOn (incidence ends v) σ ≠ χ v := by
      rwa [Cslib.parityOn_congr fun e he => hσy e he]
    obtain ⟨hvS, A', hcl_mem, hval⟩ :=
      exists_subgraph_clause_of_agree hES hαES hαext hχS hσ_neq fun e _ henot => by simp [σ, henot]
    refine ⟨_, hcl_mem, fun l hl => ?_⟩
    have hm := Clause.mem_exclude.1 hl
    rw [← hc_eq]
    have heinc : l.1.val ∈ incidence ends v := (mem_incidence_subgraphEnds hES ⟨v, hvS⟩ l.1).1 hm.1
    exact Clause.mem_exclude.2 ⟨heinc, by rw [hm.2, hval l.1 hm.1, hσy l.1.val heinc]⟩
  rw [hev, show mapLeaf (D.eval σ) = Classical.choose hex_d from dite_eq_left hex_d]
  obtain ⟨hd_mem, hd_sub⟩ := Classical.choose_spec hex_d
  refine ⟨hd_mem, ?_⟩
  rw [Clause.eval_eq_false_iff] at hc_false ⊢
  intro l hl
  simpa [hagree l.1] using hc_false (l.1.val, l.2) (hd_sub l hl)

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
  have hSne : S.Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := hHconn.nonempty
    exact ⟨v, hv⟩
  obtain ⟨χS, -, hs'⟩ := refutableInSize_of_subgraph hG hSne hES hs
  have hcard : Fintype.card {e // e ∈ ES} ≤ ES.card := by simp
  exact exp_treewidth_le_of_refutableInSize hHconn hΔH hcard hke hs'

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
private theorem dagReach_append_left {φ : CNF E} {P : CNF.ResolutionDAG φ}
    {r i : Fin P.size} {e : E} {l' r' : Fin i.val} {pre : List E}
    (hpre : DAGReach P r i pre) (hm : P.step i = .resolve e l' r') :
    DAGReach P r ⟨l'.val, Nat.lt_trans l'.isLt i.isLt⟩ (pre ++ [e]) := by
  induction hpre with
  | refl _ => exact .left hm (.refl _)
  | left hm' _ ih => exact .left hm' (ih hm)
  | right hm' _ ih => exact .right hm' (ih hm)

omit [Fintype E] in
private theorem dagReach_append_right {φ : CNF E} {P : CNF.ResolutionDAG φ}
    {r i : Fin P.size} {e : E} {l' r' : Fin i.val} {pre : List E}
    (hpre : DAGReach P r i pre) (hm : P.step i = .resolve e l' r') :
    DAGReach P r ⟨r'.val, Nat.lt_trans r'.isLt i.isLt⟩ (pre ++ [e]) := by
  induction hpre with
  | refl _ => exact .right hm (.refl _)
  | left hm' _ ih => exact .left hm' (ih hm)
  | right hm' _ ih => exact .right hm' (ih hm)

omit [Fintype E] in
private theorem not_mem_pre_of_step_resolve {φ : CNF E} {P : CNF.ResolutionDAG φ}
    (hreg : P.IsRegular) {u : Fin P.size} {pre : List E}
    (hpre : DAGReach P P.root u pre) {e : E} {l r : Fin u.val}
    (hm : P.step u = .resolve e l r) : e ∉ pre := by
  intro he
  let i : Fin P.size := ⟨l.val, Nat.lt_trans l.isLt u.isLt⟩
  obtain ⟨tail, hpath⟩ := P.toDecisionDAG.exists_path_from i
  have htail := (P.dagPath_iff_toDecisionDAG_path i tail).mpr hpath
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
      (Or.inl (ih (dagReach_append_left hpre hm) hl (List.mem_append_left _ hlF)))
  | @right _ _ _ _ _ _ hm _ ih =>
    exact hstep hpre hm hlF
      (Or.inr (ih (dagReach_append_right hpre hm) hl (List.mem_append_left _ hlF)))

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
  induction u using WellFoundedLT.induction with
  | _ u ih =>
    have hval := P.valid u
    cases hst : P.step u with
    | mem c =>
      simp only [DAGStepValid, hst] at hval
      obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hval
      have hv_mem : v ∈ vertsBelow P u := by
        classical
        exact Finset.mem_filter.2 ⟨Finset.mem_univ v, u, [], c, .refl u, hst, hv⟩
      intro σ hσ
      rw [CNF.ResolutionDAG.clause, dagClause_mem _ hst]
      exact (CNF.eval_eq_true_iff σ _).1
        ((CNF.eval_parityOnEq_eq_true_iff _ _ σ).2 (hσ v hv_mem)) c hv
    | resolve e l r =>
      let il : Fin P.size := ⟨l.val, Nat.lt_trans l.isLt u.isLt⟩
      let ir : Fin P.size := ⟨r.val, Nat.lt_trans r.isLt u.isLt⟩
      have hsubL : vertsBelow P il ⊆ vertsBelow P u := fun v hv => by
        classical
        obtain ⟨-, w, mid, c, hr, hsw, hc⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ v, w, e :: mid, c, .left hst hr, hsw, hc⟩
      have hsubR : vertsBelow P ir ⊆ vertsBelow P u := fun v hv => by
        classical
        obtain ⟨-, w, mid, c, hr, hsw, hc⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ v, w, e :: mid, c, .right hst hr, hsw, hc⟩
      rw [CNF.ResolutionDAG.clause, dagClause_resolve _ hst]
      exact ((ih il l.isLt).mono hsubL).resolvent ((ih ir r.isLt).mono hsubR) e |>.mono
        (Finset.union_subset Finset.Subset.rfl Finset.Subset.rfl)

/-- Every clause falsified by an assignment `σ` matches its literal polarity on `clauseVars c`. -/
private theorem singleDefectExt_subset_of_eval_false {ends : E → Sym2 V} {χ : V → Bool}
    (v₀ : V) (c : Clause E) :
    ((singleDefectSet ends χ v₀).filter fun σ => c.eval σ = false).card ≤
      (cycleSpace ends (CNF.clauseVars c)).card := by
  classical
  rcases ((singleDefectSet ends χ v₀).filter fun σ => c.eval σ = false).eq_empty_or_nonempty with
    hemp | ⟨σ₀, hσ₀⟩
  · simp [hemp]
  · have hσ₀_f : c.eval σ₀ = false := (Finset.mem_filter.1 hσ₀).2
    have hsub : ((singleDefectSet ends χ v₀).filter fun σ => c.eval σ = false) ⊆
        singleDefectExt ends χ v₀ (CNF.clauseVars c) σ₀ := by
      intro σ hσ
      obtain ⟨hσ_set, hσ_f⟩ := Finset.mem_filter.1 hσ
      rw [singleDefectExt, Finset.mem_filter]
      refine ⟨hσ_set, fun e he => ?_⟩
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 he
      have hl' : l ∈ c := List.mem_toFinset.1 hl
      have h1 := (Clause.eval_eq_false_iff σ c).1 hσ_f l hl'
      have h0 := (Clause.eval_eq_false_iff σ₀ c).1 hσ₀_f l hl'
      exact h1.trans h0.symm
    exact (Finset.card_le_card hsub).trans (card_singleDefectExt_le ends χ v₀ _ σ₀)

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
  | @cons r' s' t' hrs' q' ihq =>
    obtain ⟨hner, f, hfNot, hfends⟩ := hrs'
    have hfNotF : f ∉ F := fun hfF =>
      hfNot (Finset.mem_insert_of_mem
        (hF_inc_sub r' hr f ((mem_incidence_of_ends_eq hfends).2 ⟨Or.inl rfl, hner⟩) hfF))
    have hfNotIns : f ∉ insert e F := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hfNot (h ▸ Finset.mem_insert_self e Fc), hfNotF⟩
    have hs'U : s' ∈ Ubig := by
      obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.1 hUbig
      rw [← hu₀] at hr ⊢
      exact mem_compOf.2 ((mem_compOf.1 hr).trans
        (SimpleGraph.Adj.reachable (G := graphWithout ends F) ⟨hner, f, hfNotF, hfends⟩))
    obtain ⟨hreach', ht'U⟩ := ihq hs'U
    exact ⟨(SimpleGraph.Adj.reachable (G := graphWithout ends (insert e F))
      ⟨hner, f, hfNotIns, hfends⟩).trans hreach', ht'U⟩

private theorem not_step_mem_of_big_odd_comp {ends : E → Sym2 V} {χ : V → Bool}
    {W Ubig : Finset V} {k : ℕ} (hk1 : 1 ≤ k)
    {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)} {u : Fin P.size}
    {F : Finset E} {α : E → Bool} {c : Clause E} (hst : P.step u = .mem c)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ F ∧ α l.1 = !l.2)
    (hUcard : 2 * k < (Ubig ∩ W).card)
    (hUeven : ∀ U ∈ components ends F, U ≠ Ubig → residualCharge ends χ U α = false) : False := by
  have hval := P.valid u
  simp only [DAGStepValid, hst] at hval
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hval
  have hinc_sub : incidence ends v ⊆ F := fun e he => by
    obtain ⟨y, hy⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
    have hl : (e, !y e) ∈ P.clause u := by
      rw [CNF.ResolutionDAG.clause, dagClause_mem _ hst, hy]
      exact Clause.mem_exclude.2 ⟨he, rfl⟩
    exact (hfals _ hl).1
  have hcomp_v : compOf ends F v = {v} := by
    ext x
    rw [mem_compOf, Finset.mem_singleton]
    refine ⟨fun ⟨p⟩ => ?_, by rintro rfl; exact SimpleGraph.Reachable.refl _⟩
    cases p with
    | nil => rfl
    | @cons _ y _ hvy _ =>
      obtain ⟨hne, e, heF, hab⟩ := hvy
      exact absurd (hinc_sub ((mem_incidence_of_ends_eq hab).2 ⟨Or.inl rfl, hne⟩)) heF
  have hne_big : compOf ends F v ≠ Ubig := fun heq => by
    have h1 : (Ubig ∩ W).card ≤ 1 := by
      rw [← heq, hcomp_v]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_singleton v).le
    omega
  have heven_v : residualCharge ends χ {v} α = false := by
    rw [← hcomp_v]
    exact hUeven _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)) hne_big
  have hc_f : c.eval α = false := by
    rw [Clause.eval_eq_false_iff]
    intro l hl
    exact (hfals l (by rw [CNF.ResolutionDAG.clause, dagClause_mem _ hst]; exact hl)).2
  have hneq : Cslib.parityOn (incidence ends v) α ≠ χ v := fun heq => by
    have ht := (CNF.eval_eq_true_iff α _).1
      ((CNF.eval_parityOnEq_eq_true_iff _ _ α).2 heq) c hv
    rw [ht] at hc_f
    exact Bool.false_ne_true hc_f.symm
  have hodd_v : residualCharge ends χ {v} α = true := by
    rw [residualCharge, edgeCut_singleton, Cslib.parityOn_singleton]
    cases h1 : χ v <;> cases h2 : Cslib.parityOn (incidence ends v) α <;> simp_all
  rw [heven_v] at hodd_v
  exact Bool.false_ne_true hodd_v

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
  have hFins : (pre ++ [e]).toFinset = insert e pre.toFinset := by ext x; simp
  rw [hFins]
  by_cases hle : lit = (e, !side)
  · subst hle
    exact ⟨Finset.mem_insert_self e _, by simp⟩
  · have hlitU : lit ∈ P.clause u := by
      rw [CNF.ResolutionDAG.clause, dagClause_resolve _ hst, Clause.mem_resolvent]
      cases side
      · exact Or.inl ⟨hlit, hle⟩
      · exact Or.inr ⟨hlit, hle⟩
    have h1 := hfals lit hlitU
    have hne : lit.1 ≠ e := fun h => heNot (h ▸ h1.1)
    exact ⟨Finset.mem_insert_of_mem h1.1, by simp [hne, h1.2]⟩

private theorem residualCharge_update_of_notMem_edgeCut {ends : E → Sym2 V} {χ : V → Bool}
    {U : Finset V} {α : E → Bool} {e : E} (b : Bool) (heU : e ∉ edgeCut ends U) :
    residualCharge ends χ U (Function.update α e b) = residualCharge ends χ U α := by
  simp only [residualCharge]
  congr 1
  exact Cslib.parityOn_congr fun f hf => by
    have hne : f ≠ e := fun h => heU (h ▸ hf)
    simp [hne]

private theorem residualCharge_update_of_mem_edgeCut {ends : E → Sym2 V} {χ : V → Bool}
    {U : Finset V} {α : E → Bool} {e : E} (heU : e ∈ edgeCut ends U) (bit : Bool) :
    residualCharge ends χ U (Function.update α e bit) =
      (residualCharge ends χ U (Function.update α e false) ^^ bit) := by
  simp only [residualCharge]
  rw [← Finset.insert_erase heU, Cslib.parityOn_insert (Finset.notMem_erase e _),
    Cslib.parityOn_insert (Finset.notMem_erase e _)]
  have her : Cslib.parityOn ((edgeCut ends U).erase e) (Function.update α e bit) =
      Cslib.parityOn ((edgeCut ends U).erase e) (Function.update α e false) :=
    Cslib.parityOn_congr fun f hf => by
      have hne : f ≠ e := (Finset.mem_erase.1 hf).1
      simp [hne]
  rw [her, Function.update_self, Function.update_self]
  cases Cslib.parityOn U χ <;> cases bit <;>
    cases Cslib.parityOn ((edgeCut ends U).erase e) (Function.update α e false) <;> rfl

private theorem residualCharge_union_bridge {ends : E → Sym2 V} {χ : V → Bool}
    {Ca Cb Cab : Finset V} {α : E → Bool} {e : E}
    (hdisj : Disjoint Ca Cb) (hunion : Ca ∪ Cb = Cab) (heNotCab : e ∉ edgeCut ends Cab)
    (bit : Bool) :
    (residualCharge ends χ Ca (Function.update α e bit) ^^
      residualCharge ends χ Cb (Function.update α e bit)) =
      residualCharge ends χ Cab α := by
  have hsd : Cab = symmDiff Ca Cb := by
    rw [← hunion]
    ext x
    simp only [Finset.mem_union, Finset.mem_symmDiff]
    exact ⟨fun h => h.elim (fun h1 => Or.inl ⟨h1, Finset.disjoint_left.1 hdisj h1⟩)
        (fun h2 => Or.inr ⟨h2, Finset.disjoint_right.1 hdisj h2⟩),
      fun h => h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)⟩
  have hcut_sd : edgeCut ends Cab = symmDiff (edgeCut ends Ca) (edgeCut ends Cb) := by
    rw [hsd, edgeCut_symmDiff]
  rw [← residualCharge_update_of_notMem_edgeCut bit heNotCab, residualCharge, residualCharge,
    residualCharge, ← hunion, Cslib.parityOn_union hdisj, hunion, hcut_sd,
    Cslib.parityOn_symmDiff]
  cases Cslib.parityOn Ca χ <;> cases Cslib.parityOn Cb χ <;>
    cases Cslib.parityOn (edgeCut ends Ca) (Function.update α e bit) <;>
    cases Cslib.parityOn (edgeCut ends Cb) (Function.update α e bit) <;> rfl

private theorem count_step_nonBridge {ends : E → Sym2 V} {χ : V → Bool} {W Ubig : Finset V}
    {F : Finset E} {α : E → Bool} {e : E} {a b : V} {k : ℕ}
    {hitsHeavy : (E → Bool) → Prop} [DecidablePred hitsHeavy]
    (heF : e ∉ F) (hab : ends e = s(a, b))
    (hreach : (graphWithout ends (insert e F)).Reachable a b)
    (h0 : (2 * k + 1) * (cycleSpace ends (insert e F)).card ≤
      ∑ v₀ ∈ Ubig ∩ W,
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e false)).filter
          hitsHeavy).card)
    (h1 : (2 * k + 1) * (cycleSpace ends (insert e F)).card ≤
      ∑ v₀ ∈ Ubig ∩ W,
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e true)).filter
          hitsHeavy).card) :
    (2 * k + 1) * (cycleSpace ends F).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
  have hstep_cs : (cycleSpace ends F).card = 2 * (cycleSpace ends (insert e F)).card :=
    (insert_edge_of_reachable heF hab hreach).2
  have hsub_side : ∀ (bit : Bool) (v₀ : V),
      (singleDefectExt ends χ v₀ (insert e F) (Function.update α e bit)).filter hitsHeavy ⊆
        (singleDefectExt ends χ v₀ F α).filter hitsHeavy := by
    intro bit v₀ σ hσ
    obtain ⟨hext, hhit⟩ := Finset.mem_filter.1 hσ
    obtain ⟨hset, hag⟩ := Finset.mem_filter.1 hext
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hset, fun f hf => ?_⟩, hhit⟩
    have hne : f ≠ e := fun h => heF (h ▸ hf)
    simpa [hne] using hag f (Finset.mem_insert_of_mem hf)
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
        ((singleDefectExt ends χ v₀ (insert e F) (Function.update α e true)).filter hitsHeavy) := by
      rw [Finset.disjoint_left]
      intro σ hL hR
      have hL0 : σ e = false := by
        simpa using
          (Finset.mem_filter.1 (Finset.mem_filter.1 hL).1).2 e (Finset.mem_insert_self e F)
      have hR1 : σ e = true := by
        simpa using
          (Finset.mem_filter.1 (Finset.mem_filter.1 hR).1).2 e (Finset.mem_insert_self e F)
      rw [hL0] at hR1
      exact Bool.false_ne_true hR1
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (hsub_side false v₀) (hsub_side true v₀))
  rw [hstep_cs]
  linarith

private theorem isHeavy_of_bridge_shatter {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (hbr : IsBridgeless ends) {χ : V → Bool}
    {k : ℕ} {W Ubig : Finset V} (hW : (toSimpleGraph ends).IsInseparable k W)
    {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)} (hreg : P.IsRegular)
    {u : Fin P.size} {pre : List E} {α : E → Bool} {e : E} {a b : V}
    (hpre : DAGReach P P.root u pre) (heF : e ∉ pre.toFinset) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e pre.toFinset)).Reachable a b)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ pre.toFinset ∧ α l.1 = !l.2)
    (hUbig : Ubig ∈ components ends pre.toFinset) (hCab_eq : compOf ends pre.toFinset a = Ubig)
    (hUcard : 2 * k < (Ubig ∩ W).card) (hUodd : residualCharge ends χ Ubig α = true)
    (hUeven : ∀ U ∈ components ends pre.toFinset, U ≠ Ubig → residualCharge ends χ U α = false)
    (hCa_big : (compOf ends (insert e pre.toFinset) a ∩ W).card ≤ 2 * k)
    (hCb_big : (compOf ends (insert e pre.toFinset) b ∩ W).card ≤ 2 * k) :
    k < 3 * cycleRank ends (CNF.clauseVars (P.clause u)) := by
  classical
  let F : Finset E := pre.toFinset
  let Ca := compOf ends (insert e F) a
  let Cb := compOf ends (insert e F) b
  obtain ⟨hCa_union_Cb, -⟩ := compOf_insert_union_of_not_reachable hab heF hreach
  have hUbig_below : Ubig ⊆ vertsBelow P u := by
    intro x hx
    have hcx : compOf ends F x = Ubig := by
      obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.1 hUbig
      exact hu₀ ▸ compOf_eq_of_mem (hu₀ ▸ hx)
    obtain ⟨σx, hσx⟩ := singleDefectExt_nonempty_of_residualCharge
      (ends := ends) (χ := χ) (v₀ := x) (F := F) (α := α)
      (hcx ▸ hUodd) (fun U hU hne => hUeven U hU (hcx ▸ hne))
    obtain ⟨hσx_set, hσx_ag⟩ := Finset.mem_filter.1 hσx
    have hσx_par := (Finset.mem_filter.1 hσx_set).2
    have hcu_false : (P.clause u).eval σx = false := by
      rw [Clause.eval_eq_false_iff]
      intro lit hlit
      have hfl := hfals lit hlit
      rw [hσx_ag lit.1 hfl.1]
      exact hfl.2
    by_contra hxnot
    have hsat : ∀ v ∈ vertsBelow P u, Cslib.parityOn (incidence ends v) σx = χ v := fun v hv => by
      have hne : v ≠ x := fun h => hxnot (h ▸ hv)
      simpa [hne] using hσx_par v
    have ht := implies_vertsBelow P u σx hsat
    rw [ht] at hcu_false
    exact Bool.false_ne_true hcu_false.symm
  have hF_inc_sub : ∀ x ∈ Ubig, ∀ f ∈ incidence ends x, f ∈ F →
      f ∈ CNF.clauseVars (P.clause u) := by
    intro x hx f hf hfF
    obtain ⟨-, w, mid, c, hreach_w, hstep_w, hc_par⟩ := Finset.mem_filter.1 (hUbig_below hx)
    obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hc_par
    have hlit_w : (f, !y f) ∈ P.clause w := by
      rw [CNF.ResolutionDAG.clause, dagClause_mem _ hstep_w]
      exact Clause.mem_exclude.2 ⟨hf, rfl⟩
    exact CNF.fst_mem_clauseVars
      (mem_clause_of_dagReach_regular hreg hpre hreach_w hlit_w (List.mem_toFinset.1 hfF))
  let Fc := CNF.clauseVars (P.clause u)
  have hFc_sub_F : Fc ⊆ F := fun f hf => by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hf
    exact (hfals l (List.mem_toFinset.1 hl)).1
  have hshat_c : ∀ x : V, (compOf ends (insert e Fc) x ∩ W).card ≤ 2 * k := by
    intro x
    by_cases hxU : x ∈ Ubig
    · have hsub_in : compOf ends (insert e Fc) x ⊆ compOf ends (insert e F) x := fun y hy => by
        obtain ⟨p⟩ := mem_compOf.1 hy
        exact mem_compOf.2 (walk_lift_insert_of_inc_sub hUbig hF_inc_sub p hxU).1
      rw [← hCab_eq, ← hCa_union_Cb] at hxU
      rcases Finset.mem_union.1 hxU with hxa | hxb
      · exact (Finset.card_le_card
          (Finset.inter_subset_inter_right (compOf_eq_of_mem hxa ▸ hsub_in))).trans hCa_big
      · exact (Finset.card_le_card
          (Finset.inter_subset_inter_right (compOf_eq_of_mem hxb ▸ hsub_in))).trans hCb_big
    · have hdisj_U : Disjoint (compOf ends (insert e Fc) x) Ubig := by
        rw [Finset.disjoint_left]
        intro y hy hyU
        obtain ⟨p⟩ := (mem_compOf.1 hy).symm
        exact hxU (walk_lift_insert_of_inc_sub hUbig hF_inc_sub p hyU).2
      have hsubW : compOf ends (insert e Fc) x ∩ W ⊆ W \ (Ubig ∩ W) := fun y hy =>
        Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hy).2, fun h =>
          Finset.disjoint_left.1 hdisj_U (Finset.mem_inter.1 hy).1 (Finset.mem_inter.1 h).1⟩
      have hWcard : W.card = 3 * k + 1 := hW.1
      finset_card
  have hrk_ins : k < 3 * cycleRank ends (insert e Fc) :=
    lt_three_mul_cycleRank_of_bridgeless hbr hW hshat_c
  have heNotFc : e ∉ Fc := fun h => heF (hFc_sub_F h)
  have hreach_ab_Fc : ¬ (graphWithout ends (insert e Fc)).Reachable a b := by
    intro ⟨p⟩
    exact hreach (walk_lift_insert_of_inc_sub hUbig hF_inc_sub p
      (hCab_eq ▸ self_mem_compOf ends F a)).1
  have hrk_eq_Fc : cycleRank ends Fc = cycleRank ends (insert e Fc) := by
    have hle := numComponents_le_card_add_one hG Fc
    have h0 := numComponents_empty hG
    have hnc := (insert_edge_of_not_reachable heNotFc hab hreach_ab_Fc).1
    simp only [cycleRank, Finset.card_insert_of_notMem heNotFc, hnc, h0]
    omega
  rwa [hrk_eq_Fc]

private theorem card_hitsHeavy_of_stopping_node {ends : E → Sym2 V} {χ : V → Bool}
    {k : ℕ} {W Ubig : Finset V} {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)}
    {u : Fin P.size} {F : Finset E} {α : E → Bool}
    {hitsHeavy : (E → Bool) → Prop} [DecidablePred hitsHeavy]
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ F ∧ α l.1 = !l.2)
    (hUbig : Ubig ∈ components ends F) (hUcard : 2 * k < (Ubig ∩ W).card)
    (hUodd : residualCharge ends χ Ubig α = true)
    (hUeven : ∀ U ∈ components ends F, U ≠ Ubig → residualCharge ends χ U α = false)
    (hHeavy : ∀ σ, (P.clause u).eval σ = false → hitsHeavy σ) :
    (2 * k + 1) * (cycleSpace ends F).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
  have hterm : ∀ v₀ ∈ Ubig ∩ W,
      ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card = (cycleSpace ends F).card := by
    intro v₀ hv₀
    have hceqv : compOf ends F v₀ = Ubig := by
      obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.1 hUbig
      exact hu₀ ▸ compOf_eq_of_mem (hu₀ ▸ (Finset.mem_inter.1 hv₀).1)
    have hne_ext : (singleDefectExt ends χ v₀ F α).Nonempty :=
      singleDefectExt_nonempty_of_residualCharge (hceqv ▸ hUodd)
        (fun U hU hne => hUeven U hU (hceqv ▸ hne))
    have hfilt_eq : (singleDefectExt ends χ v₀ F α).filter hitsHeavy =
        singleDefectExt ends χ v₀ F α := by
      rw [Finset.filter_eq_self]
      intro σ hσ
      apply hHeavy σ
      rw [Clause.eval_eq_false_iff]
      intro lit hlit
      have hfl := hfals lit hlit
      rw [(Finset.mem_filter.1 hσ).2 lit.1 hfl.1]
      exact hfl.2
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
    rcases Finset.mem_union.1 hx with hxa | hxb
    · exact hneA (compOf_eq_of_mem hxa)
    · exact hneB (compOf_eq_of_mem hxb)
  have hceq := compOf_insert_eq_of_not_mem_compOf hab hxNot
  exact ⟨hceq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x),
    fun heq => hxNot (heq ▸ self_mem_compOf ends (insert e F) x),
    fun heU => heF (edgeCut_compOf_subset ends F x (hceq ▸ heU))⟩

private theorem count_step_bridge_small {ends : E → Sym2 V} {χ : V → Bool}
    {k : ℕ} {W Ubig : Finset V} {F : Finset E} {α : E → Bool} {e : E} {a b : V}
    (heF : e ∉ F) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b)
    (hUbig : Ubig ∈ components ends F) (hCab_ne : compOf ends F a ≠ Ubig)
    (hUcard : 2 * k < (Ubig ∩ W).card) (hUodd : residualCharge ends χ Ubig α = true)
    (hUeven : ∀ U ∈ components ends F, U ≠ Ubig → residualCharge ends χ U α = false)
    {hitsHeavy : (E → Bool) → Prop} [DecidablePred hitsHeavy]
    (hstep_branch : ∀ (bit : Bool) (U' : Finset V),
      U' ⊆ Ubig → U' ∈ components ends (insert e F) → 2 * k < (U' ∩ W).card →
      residualCharge ends χ U' (Function.update α e bit) = true →
      (∀ U ∈ components ends (insert e F), U ≠ U' →
        residualCharge ends χ U (Function.update α e bit) = false) →
      (2 * k + 1) * (cycleSpace ends F).card ≤
        ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card) :
    (2 * k + 1) * (cycleSpace ends F).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
  let Ca := compOf ends (insert e F) a
  let Cb := compOf ends (insert e F) b
  let Cab := compOf ends F a
  have hCa_union : Ca ∪ Cb = Cab ∧ Disjoint Ca Cb :=
    compOf_insert_union_of_not_reachable hab heF hreach
  obtain ⟨hCa_union_Cb, hCa_disj_Cb⟩ := hCa_union
  have he_in_Ca : e ∈ edgeCut ends Ca :=
    (mem_edgeCut_of_ends_eq hab).2 ⟨fun _ hb => hreach (mem_compOf.1 hb),
      fun _ => self_mem_compOf ends (insert e F) a⟩
  let bit : Bool := residualCharge ends χ Ca (Function.update α e false)
  have hCa_even : residualCharge ends χ Ca (Function.update α e bit) = false := by
    dsimp only [bit]
    rw [residualCharge_update_of_mem_edgeCut he_in_Ca]
    cases residualCharge ends χ Ca (Function.update α e false) <;> rfl
  have hCb_even : residualCharge ends χ Cb (Function.update α e bit) = false := by
    have hs := residualCharge_union_bridge (χ := χ) (α := α) hCa_disj_Cb hCa_union_Cb
      (fun heCab => heF (edgeCut_compOf_subset ends F a heCab)) bit
    have hCab_ev := hUeven Cab (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hCab_ne
    rw [hCab_ev, hCa_even, Bool.false_xor] at hs
    exact hs
  obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.1 hUbig
  have hu₀Not : u₀ ∉ Cab := fun h => hCab_ne (hu₀ ▸ (compOf_eq_of_mem h).symm)
  have hUbig_ins : Ubig ∈ components ends (insert e F) :=
    ((compOf_insert_eq_of_not_mem_compOf hab hu₀Not).trans hu₀) ▸
      Finset.mem_image_of_mem _ (Finset.mem_univ u₀)
  have heNotUbig : e ∉ edgeCut ends Ubig := fun heU =>
    heF (edgeCut_compOf_subset ends F u₀ (hu₀.symm ▸ heU))
  refine hstep_branch bit Ubig Finset.Subset.rfl hUbig_ins hUcard
    (by rw [residualCharge_update_of_notMem_edgeCut bit heNotUbig]; exact hUodd)
    fun U hU hneU => ?_
  by_cases hU_Ca : U = Ca
  · exact hU_Ca ▸ hCa_even
  · by_cases hU_Cb : U = Cb
    · exact hU_Cb ▸ hCb_even
    · obtain ⟨hUF, _, heNotU⟩ := bridge_other_component_eq heF hab hreach hU hU_Ca hU_Cb
      rw [residualCharge_update_of_notMem_edgeCut bit heNotU]
      exact hUeven U hUF hneU

private theorem count_step_bridge {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (hbr : IsBridgeless ends) {χ : V → Bool}
    {k : ℕ} {W Ubig : Finset V} (hW : (toSimpleGraph ends).IsInseparable k W)
    {P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)} (hreg : P.IsRegular)
    {u : Fin P.size} {pre : List E} {α : E → Bool} {e : E} {a b : V}
    (hpre : DAGReach P P.root u pre) (heF : e ∉ pre.toFinset) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e pre.toFinset)).Reachable a b)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ pre.toFinset ∧ α l.1 = !l.2)
    (hUbig : Ubig ∈ components ends pre.toFinset) (hUcard : 2 * k < (Ubig ∩ W).card)
    (hUodd : residualCharge ends χ Ubig α = true)
    (hUeven : ∀ U ∈ components ends pre.toFinset, U ≠ Ubig → residualCharge ends χ U α = false)
    {hitsHeavy : (E → Bool) → Prop} [DecidablePred hitsHeavy]
    (hHeavy : ∀ σ, k < 3 * cycleRank ends (CNF.clauseVars (P.clause u)) →
      (P.clause u).eval σ = false → hitsHeavy σ)
    (hih_branch : ∀ (bit : Bool) (U' : Finset V),
      U' ∈ components ends (insert e pre.toFinset) →
      2 * k < (U' ∩ W).card →
      residualCharge ends χ U' (Function.update α e bit) = true →
      (∀ U ∈ components ends (insert e pre.toFinset), U ≠ U' →
        residualCharge ends χ U (Function.update α e bit) = false) →
      (2 * k + 1) * (cycleSpace ends (insert e pre.toFinset)).card ≤
        ∑ v₀ ∈ U' ∩ W,
          ((singleDefectExt ends χ v₀ (insert e pre.toFinset)
            (Function.update α e bit)).filter hitsHeavy).card) :
    (2 * k + 1) * (cycleSpace ends pre.toFinset).card ≤
      ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ pre.toFinset α).filter hitsHeavy).card := by
  let F : Finset E := pre.toFinset
  let Ca := compOf ends (insert e F) a
  let Cb := compOf ends (insert e F) b
  let Cab := compOf ends F a
  have hstep_cs : (cycleSpace ends F).card = (cycleSpace ends (insert e F)).card :=
    (insert_edge_of_not_reachable heF hab hreach).2
  have hCa_union : Ca ∪ Cb = Cab ∧ Disjoint Ca Cb :=
    compOf_insert_union_of_not_reachable hab heF hreach
  obtain ⟨hCa_union_Cb, hCa_disj_Cb⟩ := hCa_union
  have he_in_Ca : e ∈ edgeCut ends Ca :=
    (mem_edgeCut_of_ends_eq hab).2 ⟨fun _ hb => hreach (mem_compOf.1 hb),
      fun _ => self_mem_compOf ends (insert e F) a⟩
  have hflip_Ca := residualCharge_update_of_mem_edgeCut (χ := χ) (α := α) he_in_Ca
  have hsum_CaCb := residualCharge_union_bridge (χ := χ) (α := α) hCa_disj_Cb hCa_union_Cb
    (fun heCab => heF (edgeCut_compOf_subset ends F a heCab))
  have hstep_branch : ∀ (bit : Bool) (U' : Finset V),
      U' ⊆ Ubig → U' ∈ components ends (insert e F) → 2 * k < (U' ∩ W).card →
      residualCharge ends χ U' (Function.update α e bit) = true →
      (∀ U ∈ components ends (insert e F), U ≠ U' →
        residualCharge ends χ U (Function.update α e bit) = false) →
      (2 * k + 1) * (cycleSpace ends F).card ≤
        ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
    intro bit U' hU'sub hU'mem hU'card hU'odd hU'even
    rw [hstep_cs]
    refine (hih_branch bit U' hU'mem hU'card hU'odd hU'even).trans ?_
    refine (Finset.sum_le_sum fun v₀ _ => Finset.card_le_card fun σ hσ => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.inter_subset_inter_right hU'sub))
    obtain ⟨hext, hhit⟩ := Finset.mem_filter.1 hσ
    obtain ⟨hset, hag⟩ := Finset.mem_filter.1 hext
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hset, fun f hf => ?_⟩, hhit⟩
    have hne : f ≠ e := fun h => heF (h ▸ hf)
    simpa [hne] using hag f (Finset.mem_insert_of_mem hf)
  by_cases hCab_eq : Cab = Ubig
  · have hsplit_big : ∀ (side : Bool),
        let Ckeep := if side then Cb else Ca
        let Cdrop := if side then Ca else Cb
        2 * k < (Ckeep ∩ W).card →
        (2 * k + 1) * (cycleSpace ends F).card ≤
          ∑ v₀ ∈ Ubig ∩ W, ((singleDefectExt ends χ v₀ F α).filter hitsHeavy).card := by
      intro side Ckeep Cdrop hbig
      let bit : Bool :=
        if side then residualCharge ends χ Ca (Function.update α e false)
        else !(residualCharge ends χ Ca (Function.update α e false))
      have hCa_val : residualCharge ends χ Ca (Function.update α e bit) = !side := by
        dsimp only [bit]; rw [hflip_Ca]
        cases side <;> cases residualCharge ends χ Ca (Function.update α e false) <;> rfl
      have hCb_val : residualCharge ends χ Cb (Function.update α e bit) = side := by
        have hs := hsum_CaCb bit
        rw [hCab_eq, hUodd, hCa_val] at hs
        revert hs
        cases side <;> cases residualCharge ends χ Cb (Function.update α e bit) <;> decide
      refine hstep_branch bit Ckeep
        (by
          cases side
          · exact hCab_eq ▸ hCa_union_Cb ▸ Finset.subset_union_left
          · exact hCab_eq ▸ hCa_union_Cb ▸ Finset.subset_union_right)
        (by cases side <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        hbig (by cases side <;> [exact hCa_val; exact hCb_val]) fun U hU hneK => ?_
      by_cases hneD : U = Cdrop
      · subst hneD; cases side <;> [exact hCb_val; exact hCa_val]
      · have hneAB : U ≠ Ca ∧ U ≠ Cb := by cases side <;> [exact ⟨hneK, hneD⟩; exact ⟨hneD, hneK⟩]
        obtain ⟨hUF, hneCab, heNotU⟩ :=
          bridge_other_component_eq heF hab hreach hU hneAB.1 hneAB.2
        rw [residualCharge_update_of_notMem_edgeCut bit heNotU]
        exact hUeven U hUF (hCab_eq ▸ hneCab)
    by_cases hCa_big : 2 * k < (Ca ∩ W).card
    · exact hsplit_big false hCa_big
    · by_cases hCb_big : 2 * k < (Cb ∩ W).card
      · exact hsplit_big true hCb_big
      · push Not at hCa_big hCb_big
        have hHeavyU := isHeavy_of_bridge_shatter hG hbr hW hreg hpre heF hab hreach hfals
          hUbig hCab_eq hUcard hUodd hUeven hCa_big hCb_big
        exact card_hitsHeavy_of_stopping_node hfals hUbig hUcard hUodd hUeven
          fun σ hσ => hHeavy σ hHeavyU hσ
  · exact count_step_bridge_small heF hab hreach hUbig hCab_eq hUcard hUodd hUeven hstep_branch

private theorem heavy_union_bound {ends : E → Sym2 V} {χ : V → Bool} {k : ℕ} {W : Finset V}
    (hWcard : W.card = 3 * k + 1) (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) :
    let IsHeavy (w : Fin P.size) : Prop := k < 3 * cycleRank ends (CNF.clauseVars (P.clause w))
    let hitsHeavy (σ : E → Bool) : Prop := ∃ w : Fin P.size, IsHeavy w ∧ (P.clause w).eval σ = false
    2 ^ (k / 3 + 1) *
      (∑ v₀ ∈ W, ((singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy).card) ≤
      (3 * k + 1) * P.size * (cycleSpace ends ∅).card := by
  intro IsHeavy hitsHeavy
  rw [Finset.mul_sum]
  calc ∑ v₀ ∈ W, 2 ^ (k / 3 + 1) *
          ((singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy).card
      ≤ ∑ _v₀ ∈ W, P.size * (cycleSpace ends ∅).card := by
        refine Finset.sum_le_sum fun v₀ _ => ?_
        have hsub_union : (singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy ⊆
            (Finset.univ.filter IsHeavy).biUnion fun w =>
              (singleDefectSet ends χ v₀).filter fun σ => (P.clause w).eval σ = false := by
          intro σ hσ
          obtain ⟨hext, w, hwH, hwF⟩ := Finset.mem_filter.1 hσ
          exact Finset.mem_biUnion.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hwH⟩,
            Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hext).1, hwF⟩⟩
        calc 2 ^ (k / 3 + 1) *
              ((singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter hitsHeavy).card
            ≤ 2 ^ (k / 3 + 1) *
                ((Finset.univ.filter IsHeavy).biUnion fun w =>
                  (singleDefectSet ends χ v₀).filter fun σ =>
                    (P.clause w).eval σ = false).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hsub_union)
          _ ≤ 2 ^ (k / 3 + 1) * ∑ w ∈ Finset.univ.filter IsHeavy,
                ((singleDefectSet ends χ v₀).filter fun σ =>
                  (P.clause w).eval σ = false).card :=
              Nat.mul_le_mul_left _ Finset.card_biUnion_le
          _ = ∑ w ∈ Finset.univ.filter IsHeavy,
                2 ^ (k / 3 + 1) *
                  ((singleDefectSet ends χ v₀).filter fun σ =>
                    (P.clause w).eval σ = false).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _w ∈ Finset.univ.filter IsHeavy, (cycleSpace ends ∅).card := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hHeavy : k < 3 * cycleRank ends (CNF.clauseVars (P.clause w)) :=
                (Finset.mem_filter.1 hw).2
              calc 2 ^ (k / 3 + 1) *
                    ((singleDefectSet ends χ v₀).filter fun σ =>
                      (P.clause w).eval σ = false).card
                  ≤ 2 ^ (cycleRank ends (CNF.clauseVars (P.clause w))) *
                      (cycleSpace ends (CNF.clauseVars (P.clause w))).card :=
                    Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega))
                      (singleDefectExt_subset_of_eval_false v₀ (P.clause w))
                _ = (cycleSpace ends ∅).card := two_pow_cycleRank_mul_card_cycleSpace _
          _ = (Finset.univ.filter IsHeavy).card * (cycleSpace ends ∅).card := by simp
          _ ≤ P.size * (cycleSpace ends ∅).card :=
              Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
    _ = W.card * (P.size * (cycleSpace ends ∅).card) := by simp
    _ = (3 * k + 1) * P.size * (cycleSpace ends ∅).card := by rw [hWcard, mul_assoc]

open scoped Classical in
private theorem count_hitsHeavy_ge {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (hbr : IsBridgeless ends) {χ : V → Bool}
    {k : ℕ} (hk1 : 1 ≤ k) {W : Finset V} (hW : (toSimpleGraph ends).IsInseparable k W)
    (P : CNF.ResolutionDAG (CNF.tseitinFormula ends χ)) (hreg : P.IsRegular)
    (u : Fin P.size) (pre : List E) (α : E → Bool) (Ubig : Finset V)
    (hpre : DAGReach P P.root u pre)
    (hfals : ∀ l ∈ P.clause u, l.1 ∈ pre.toFinset ∧ α l.1 = !l.2)
    (hUbig : Ubig ∈ components ends pre.toFinset)
    (hUcard : 2 * k < (Ubig ∩ W).card)
    (hUodd : residualCharge ends χ Ubig α = true)
    (hUeven : ∀ U ∈ components ends pre.toFinset, U ≠ Ubig → residualCharge ends χ U α = false) :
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
    | mem c => exact absurd (not_step_mem_of_big_odd_comp hk1 hst hfals hUcard hUeven) id
    | resolve e l r =>
      have heF : e ∉ F := by
        simpa [F] using not_mem_pre_of_step_resolve hreg hpre hst
      have hFins : (pre ++ [e]).toFinset = insert e F := by ext x; simp [F]
      have hih_side : ∀ (side : Bool) (U' : Finset V),
          U' ∈ components ends (insert e F) → 2 * k < (U' ∩ W).card →
          residualCharge ends χ U' (Function.update α e side) = true →
          (∀ U ∈ components ends (insert e F), U ≠ U' →
            residualCharge ends χ U (Function.update α e side) = false) →
          (2 * k + 1) * (cycleSpace ends (insert e F)).card ≤
            ∑ v₀ ∈ U' ∩ W,
              ((singleDefectExt ends χ v₀ (insert e F)
                (Function.update α e side)).filter hitsHeavy).card := by
        intro side U' hU'mem hU'card hU'odd hU'even
        have hfals' := falsified_child_of_resolve hst heF hfals side
        cases side
        · simpa only [hFins] using
            ih ⟨l.val, Nat.lt_trans l.isLt u.isLt⟩ l.isLt (pre ++ [e])
              (Function.update α e false) U' (dagReach_append_left hpre hst) hfals'
              (hFins ▸ hU'mem) hU'card hU'odd (fun U hU hne => hU'even U (hFins ▸ hU) hne)
        · simpa only [hFins] using
            ih ⟨r.val, Nat.lt_trans r.isLt u.isLt⟩ r.isLt (pre ++ [e])
              (Function.update α e true) U' (dagReach_append_right hpre hst) hfals'
              (hFins ▸ hU'mem) hU'card hU'odd (fun U hU hne => hU'even U (hFins ▸ hU) hne)
      obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
        Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
      by_cases hreach : (graphWithout ends (insert e F)).Reachable a b
      · have hcomps_eq : components ends (insert e F) = components ends F := by
          ext U; simp [components, compOf_insert_of_reachable hab hreach]
        have heNotCut : ∀ U ∈ components ends F, e ∉ edgeCut ends U := fun U hU heU => by
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
          exact heF (edgeCut_compOf_subset ends F x heU)
        have hside : ∀ bit : Bool,
            (2 * k + 1) * (cycleSpace ends (insert e F)).card ≤
              ∑ v₀ ∈ Ubig ∩ W,
                ((singleDefectExt ends χ v₀ (insert e F)
                  (Function.update α e bit)).filter hitsHeavy).card := fun bit =>
          hih_side bit Ubig (hcomps_eq ▸ hUbig) hUcard
            (by rw [residualCharge_update_of_notMem_edgeCut bit (heNotCut Ubig hUbig)]; exact hUodd)
            (fun U hU hne => by
              rw [hcomps_eq] at hU
              rw [residualCharge_update_of_notMem_edgeCut bit (heNotCut U hU)]
              exact hUeven U hU hne)
        exact count_step_nonBridge heF hab hreach (hside false) (hside true)
      · exact count_step_bridge hG hbr hW hreg hpre heF hab hreach hfals hUbig hUcard hUodd
          hUeven (fun _ hH hF => ⟨u, hH, hF⟩) hih_side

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
    obtain ⟨a, b, hab⟩ : ∃ a b, ends f = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends f)
    simp [mem_edgeCut_of_ends_eq hab]
  have hlow := count_hitsHeavy_ge hG hbr hk1 hW P hreg P.root [] (fun _ => false) Finset.univ
    (.refl P.root)
    (fun l hl => by rw [CNF.ResolutionDAG.clause, P.root_eq_nil] at hl; cases hl)
    (by simpa using (huniv_comp v₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v₀)))
    (by rw [Finset.univ_inter, hW.1]; omega)
    (by simp [residualCharge, hodd, hcut_univ])
    (fun U hU hne => by
      simp only [List.toFinset_nil] at hU
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
      exact absurd (huniv_comp x) hne)
  simp only [List.toFinset_nil, Finset.univ_inter] at hlow
  have hup := heavy_union_bound hW.1 P
  have hcomb : (2 * k + 1) * 2 ^ (k / 3 + 1) * (cycleSpace ends ∅).card ≤
      (3 * k + 1) * P.size * (cycleSpace ends ∅).card := by
    calc (2 * k + 1) * 2 ^ (k / 3 + 1) * (cycleSpace ends ∅).card
        = 2 ^ (k / 3 + 1) * ((2 * k + 1) * (cycleSpace ends ∅).card) := by ring
      _ ≤ 2 ^ (k / 3 + 1) * (∑ v₀ ∈ W,
            ((singleDefectExt ends χ v₀ ∅ (fun _ => false)).filter fun σ =>
              ∃ w : Fin P.size, k < 3 * cycleRank ends (CNF.clauseVars (P.clause w)) ∧
                (P.clause w).eval σ = false).card) :=
          Nat.mul_le_mul_left _ (by convert hlow)
      _ ≤ (3 * k + 1) * P.size * (cycleSpace ends ∅).card := by convert hup
  have hcancel : (2 * k + 1) * 2 ^ (k / 3 + 1) ≤ (3 * k + 1) * P.size :=
    Nat.le_of_mul_le_mul_right hcomb (card_cycleSpace_pos ends ∅)
  rw [pow_succ] at hcancel
  have hlt_coef : (3 * k + 1) * 2 ^ (k / 3) ≤ (2 * k + 1) * (2 ^ (k / 3) * 2) := by
    calc (3 * k + 1) * 2 ^ (k / 3)
        ≤ ((2 * k + 1) * 2) * 2 ^ (k / 3) := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * k + 1) * (2 ^ (k / 3) * 2) := by ring
  exact Nat.le_of_mul_le_mul_left (hlt_coef.trans hcancel) (by omega)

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
  refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
  obtain ⟨p, hp⟩ := hG.exists_isPath u v
  have hstay : ∀ x ∈ p.support, x ∈ S := by
    have hcross_out : ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b),
        a ∈ S → b ∉ S → ends e ∈ q.edges := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact absurd ha hb
      | @cons x y z hxy q' ih =>
        intro hx hz
        by_cases hy : y ∈ S
        · exact List.mem_cons_of_mem _ (ih hy hz)
        · obtain ⟨⟨f, hfends⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hxy
          have hfcut : f ∈ edgeCut ends S :=
            (mem_edgeCut_of_ends_eq hfends).2 ⟨fun _ => hy, fun _ => hx⟩
          rw [hcut, Finset.mem_singleton] at hfcut
          subst hfcut
          exact hfends.symm ▸ List.mem_cons_self
    have hcross_in : ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b),
        a ∉ S → b ∈ S → ends e ∈ q.edges := fun q ha hb => by
      have h := hcross_out q.reverse hb ha
      rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h
    have hno_leave : ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b),
        q.edges.Nodup → a ∈ S → b ∈ S → ∀ x ∈ q.support, x ∈ S := by
      intro a b q
      induction q with
      | nil =>
        intro _ ha _ x hx
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ ha
      | @cons x y z hxy q' ih =>
        intro hnd hx hz w hw
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        by_cases hy : y ∈ S
        · rcases List.mem_cons.1 hw with rfl | hw'
          · exact hx
          · exact ih hnd.2 hy hz w hw'
        · exfalso
          obtain ⟨⟨f, hfends⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hxy
          have hfcut : f ∈ edgeCut ends S :=
            (mem_edgeCut_of_ends_eq hfends).2 ⟨fun _ => hy, fun _ => hx⟩
          rw [hcut, Finset.mem_singleton] at hfcut
          subst hfcut
          exact hnd.1 (hfends ▸ hcross_in q' hy hz)
    exact hno_leave p hp.edges_nodup hu hv
  have hlift : ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b) (hq : ∀ x ∈ q.support, x ∈ S),
      (toSimpleGraph (subgraphEnds hES)).Reachable
        ⟨a, hq a q.start_mem_support⟩ ⟨b, hq b q.end_mem_support⟩ := by
    intro a b q
    induction q with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons r s t hrs q' ih =>
      intro hq
      obtain ⟨⟨f, hfends⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hrs
      have hrS : r ∈ S := hq r List.mem_cons_self
      have hsS : s ∈ S := hq s (List.mem_cons_of_mem r q'.start_mem_support)
      have hfES : f ∈ ES := Finset.mem_filter.2 ⟨Finset.mem_univ f, fun w hw => by
        rw [hfends, Sym2.mem_iff] at hw
        exact hw.elim (· ▸ hrS) (· ▸ hsS)⟩
      have hadj : (toSimpleGraph (subgraphEnds hES)).Adj ⟨r, hrS⟩ ⟨s, hsS⟩ := by
        rw [toSimpleGraph, SimpleGraph.fromEdgeSet_adj]
        refine ⟨⟨⟨f, hfES⟩, ?_⟩, fun h => hne (congrArg Subtype.val h)⟩
        have hm := subgraphEnds_map hES ⟨f, hfES⟩
        rw [hfends] at hm
        exact Sym2.map.injective Subtype.val_injective hm
      exact hadj.reachable.trans (ih fun x hx => hq x (List.mem_cons_of_mem r hx))
  exact hlift p hstay

omit [DecidableEq E] in
private theorem treewidth_induce_le_subgraphEnds {ends : E → Sym2 V} (T : Finset V) :
    let ET := Finset.univ.filter fun f : E => ∀ v : V, v ∈ ends f → v ∈ T
    ((toSimpleGraph ends).induce (T : Set V)).treewidth ≤
      (toSimpleGraph (subgraphEnds (ends := ends) (S := T) (ES := ET)
        fun _ hf => (Finset.mem_filter.1 hf).2)).treewidth := by
  classical
  intro ET
  have hET : ∀ f ∈ ET, ∀ v : V, v ∈ ends f → v ∈ T := fun _ hf => (Finset.mem_filter.1 hf).2
  refine SimpleGraph.treewidth_mono fun ⟨a, ha⟩ ⟨b, hb⟩ hab => ?_
  obtain ⟨⟨f, hfends⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hab
  have hfET : f ∈ ET := Finset.mem_filter.2 ⟨Finset.mem_univ f, fun w hw => by
    rw [hfends, Sym2.mem_iff] at hw
    exact hw.elim (· ▸ ha) (· ▸ hb)⟩
  rw [toSimpleGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨⟨⟨f, hfET⟩, ?_⟩, fun h => hne (congrArg Subtype.val h)⟩
  have hm := subgraphEnds_map hET ⟨f, hfET⟩
  rw [hfends] at hm
  exact Sym2.map.injective Subtype.val_injective hm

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
      Fintype.card V' ≤ n →
      (toSimpleGraph ends').Connected →
      (CNF.tseitinFormula ends' χ').RegularRefutableInSize s →
      2 ^ (((toSimpleGraph ends').treewidth - 1) / 12) ≤ s from
    hgen (Fintype.card V) V E ends χ le_rfl hG h
  intro n
  induction n with
  | zero =>
    intro V' E' _ _ _ _ ends' χ' hcard hG' _
    obtain ⟨v⟩ := hG'.nonempty
    have := Fintype.card_pos_iff.2 ⟨v⟩
    omega
  | succ n ih =>
    intro V' E' _ _ _ _ ends' χ' hcard hG' hreg
    set tw := (toSimpleGraph ends').treewidth
    by_cases hsmall : tw ≤ 12
    · have h0 : (tw - 1) / 12 = 0 := by omega
      rw [h0, pow_zero]
      obtain ⟨P, _, hsize⟩ := hreg
      have hpos : 0 < P.size := Fin.pos P.root
      omega
    · by_cases hbr : IsBridgeless ends'
      · have hodd' := parityOn_univ_eq_true_of_refutableInSize hG' hreg.refutableInSize
        obtain ⟨P, hP_reg, hP_sz⟩ := hreg
        let k := (tw - 1) / 4
        have hdiv : k / 3 = (tw - 1) / 12 := by
          dsimp only [k]; rw [Nat.div_div_eq_div_mul]
        exact (hdiv ▸ two_pow_le_of_bridgeless_regular hG' hbr hodd'
          (by dsimp [k]; omega) (by dsimp [k]; omega) P hP_reg).trans hP_sz
      · simp only [IsBridgeless, not_forall, not_le] at hbr
        obtain ⟨S, hSne, hSneU, hcut_lt⟩ := hbr
        have hcut_ne : (edgeCut ends' S).Nonempty :=
          ((connected_toSimpleGraph_iff ends').1 hG').2 S hSne hSneU
        have hcut_one : (edgeCut ends' S).card = 1 := by
          have := Finset.card_pos.2 hcut_ne
          omega
        obtain ⟨e, he_cut⟩ := Finset.card_eq_one.1 hcut_one
        have htw_max := treewidth_le_max_of_bridgeCut he_cut
        have hSc_ne : Sᶜ.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
          exact hSneU hemp
        have hrecurse : ∀ (T : Finset V'), T.Nonempty → Tᶜ.Nonempty → edgeCut ends' T = {e} →
            tw ≤ ((toSimpleGraph ends').induce (T : Set V')).treewidth →
            2 ^ ((tw - 1) / 12) ≤ s := by
          intro T hTne hTcne hcutT htwT
          have hcardT : Fintype.card {v // v ∈ T} ≤ n := by
            rw [Fintype.card_coe]
            obtain ⟨x, hx⟩ := hTcne
            have hlt : T.card < Fintype.card V' := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.2
                ⟨Finset.subset_univ T, fun h => Finset.mem_compl.1 hx (h ▸ Finset.mem_univ x)⟩)
            omega
          let ET := Finset.univ.filter fun f : E' => ∀ v : V', v ∈ ends' f → v ∈ T
          have hET : ∀ f ∈ ET, ∀ v : V', v ∈ ends' f → v ∈ T :=
            fun _ hf => (Finset.mem_filter.1 hf).2
          obtain ⟨χT, -, hregT⟩ := regularRefutableInSize_of_subgraph hG' hTne hET hreg
          have htw_sub := treewidth_induce_le_subgraphEnds (ends := ends') T
          have hih := ih {v // v ∈ T} {e // e ∈ ET} (subgraphEnds hET) χT
            hcardT (connected_of_bridge_side hG' hTne hcutT) hregT
          exact (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right (by omega))).trans hih
        by_cases hside : tw ≤ ((toSimpleGraph ends').induce (S : Set V')).treewidth
        · exact hrecurse S hSne hSc_ne he_cut hside
        · have hcut_Sc : edgeCut ends' Sᶜ = {e} := by
            rw [edgeCut_compl, he_cut]
          have htw_Sc :
              tw ≤ ((toSimpleGraph ends').induce ((Sᶜ : Finset V') : Set V')).treewidth := by
            rw [Finset.coe_compl]; omega
          exact hrecurse Sᶜ hSc_ne (by simpa using hSne) hcut_Sc htw_Sc

end RegularLowerBound

end Cslib.Logic.PL.Tseitin
