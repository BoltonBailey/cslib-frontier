/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Basis.U2.Compression
public import CslibFrontier.Computability.Circuit.Frontier.Correlation.Circuit
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.WeightedMatching
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Support
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Nat.Card
import CslibFrontier.Foundations.Data.Nat.IntermediateValue
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Order.Prod.Lex.Basic

/-!
# `3`-state pair-compressed branching programs for `U₂` circuits

Compiles a `U₂` circuit network equipped with clean matched-pair layout data (`U2PairData`) into an
unambiguous layered `ReadOnceNBP` (`U2PairData.branchingProgram`). Whenever both high-score outer
wires `(b_e, d_e)` of an equal-key clean matched pair `e` cross the frontier, the compiler replaces
their `4` wire assignments with `Fin 3` indexing the unambiguous `3`-rectangle cover from
`CslibFrontier.Computability.Circuit.Frontier.Basis.PairAtlas`, reducing the frontier width at step
`t` from `2^{|cut|}` to `2^{|cut| - 2 |active|} · 3^{|active|}`.

## Main definitions

* `Cslib.Circuits.Frontier.Compiler.U2PairData`: saturated compression, clean matching, edge scores,
  and `PairNode` layout of a `U₂` circuit.
* `Cslib.Circuits.Frontier.Compiler.U2PairData.branchingProgram`: the `3`-state pair-compressed
  layered `ReadOnceNBP`.

## Main results

* `Cslib.Circuits.Frontier.Compiler.U2PairData.accepted_branchingProgram`,
  `Cslib.Circuits.Frontier.Compiler.U2PairData.unambiguous_branchingProgram`: exact acceptance and
  path uniqueness of `U2PairData.branchingProgram`.
* `Cslib.Circuits.Frontier.Compiler.U2PairData.size_branchingProgram_le`,
  `Cslib.Circuits.Frontier.Compiler.U2PairData.mul_size_branchingProgram_le_rpow`: total edge-count
  bounds in terms of the `(2 - log₂ 3)`-discounted effective cut.
* `Cslib.Circuits.Frontier.Compiler.U2PairData.sq_correlation_quadForm_le`: single-circuit
  quadratic-form correlation bound from `U2PairData`.
-/

public section

namespace Cslib.Circuits.Frontier.Compiler

open Set Matrix Cslib.Circuits.Frontier.Basis

section U2BranchingProgram

variable {σ : Signature} {m_in m_out : ℕ}

/-- Clean matched-pair layout data on a budget-`3` saturated compression of `Compiler.graph c`. -/
structure U2PairData (c : Circuit σ m_in m_out) (I : Interpretation σ Bool) where
  /-- Underlying budget-`3` edge-contraction compression of `Compiler.graph c`. -/
  Q : (graph c).Compression 3
  /-- Proof that `Q` cannot contract any remaining low-degree block. -/
  hsat : Q.Saturated
  /-- Clean edge matching in the quotient multigraph `Q.quotient`. -/
  M : Set Q.external
  /-- Cubic regularity of `Q.quotient` whenever `M` is nonempty. -/
  h3 : M.Nonempty → ∀ B : Q.blocks, (Q.quotient.incidenceSet B).ncard = 3
  /-- Vertex disjointness of the matched edges `M`. -/
  hM : Q.quotient.IsMatching M
  /-- Cleanliness (`COPY` or `U₂` gate) of both endpoint blocks of every edge in `M`. -/
  hclean : ∀ e ∈ M, CleanBlock3 I {v | v ∈ (Q.quotient.src e).val} ∧
    CleanBlock3 I {v | v ∈ (Q.quotient.tgt e).val}
  /-- Real score function on external quotient wires orienting each clean pair's outer wires. -/
  score : Q.external → ℝ
  /-- Linear layout of singletons and equal-key clean pairs of `Q.quotient`. -/
  pairLay : Layout (Q.quotient.PairNode M M score)

private theorem ncard_le_card_of_subset_range {α β : Type*} [Finite α] {s : Set β}
    (φ : α → β) (hsub : s ⊆ range φ) : s.ncard ≤ Nat.card α :=
  (ncard_le_ncard hsub (toFinite _)).trans <|
    image_univ ▸ (ncard_image_le (toFinite _)).trans (ncard_univ _).le

namespace U2PairData

variable {c : Circuit σ m_in m_out} {I : Interpretation σ Bool} (D : U2PairData c I)

/-- Equal-key clean matched pairs of `D`. -/
noncomputable def eqPairs : Set D.Q.external :=
  D.Q.quotient.equalKeyPairs D.M D.M D.score

private theorem isMatching_eqPairs : D.Q.quotient.IsMatching D.eqPairs :=
  fun _ h₁ _ h₂ hne => D.hM h₁.1 h₂.1 hne

private def pairVerts (e : D.eqPairs) : Set (Vertex c) :=
  {v | v ∈ (D.Q.quotient.src e.val).val} ∪ {v | v ∈ (D.Q.quotient.tgt e.val).val}

private theorem mem_pairVerts_iff (e : D.eqPairs) (v : Vertex c) :
    v ∈ D.pairVerts e ↔
      D.Q.blockOf v = D.Q.quotient.src e.val ∨ D.Q.blockOf v = D.Q.quotient.tgt e.val := by
  simp only [pairVerts, mem_union, mem_ofPred_eq, D.Q.mem_iff_blockOf_eq]

private theorem isCleanVertex_of_mem_pairVerts (e : D.eqPairs) {v : Vertex c}
    (hv : v ∈ D.pairVerts e) : IsCleanVertex v := by
  rcases hv with hv₁ | hv₂
  · exact (D.hclean e.val e.property.1).1.1 v hv₁
  · exact (D.hclean e.val e.property.1).2.1 v hv₂

private theorem disjoint_pairVerts {e₁ e₂ : D.eqPairs} (hne : e₁ ≠ e₂) :
    Disjoint (D.pairVerts e₁) (D.pairVerts e₂) := by
  refine disjoint_left.mpr fun v hv₁ hv₂ => ?_
  have hne_val : e₁.val ≠ e₂.val := fun h => hne (Subtype.ext h)
  exact disjoint_left.mp (D.isMatching_eqPairs e₁.property e₂.property hne_val)
    ((D.mem_pairVerts_iff e₁ v).mp hv₁) ((D.mem_pairVerts_iff e₂ v).mp hv₂)

private noncomputable def pinA (e : D.eqPairs) : D.Q.external :=
  D.Q.quotient.outerLow D.score (D.Q.quotient.src e.val) e.val

private noncomputable def pinB (e : D.eqPairs) : D.Q.external :=
  D.Q.quotient.outerHigh D.score (D.Q.quotient.src e.val) e.val

private noncomputable def pinC (e : D.eqPairs) : D.Q.external :=
  D.Q.quotient.outerLow D.score (D.Q.quotient.tgt e.val) e.val

private noncomputable def pinD (e : D.eqPairs) : D.Q.external :=
  D.Q.quotient.outerHigh D.score (D.Q.quotient.tgt e.val) e.val

private theorem block_edgeCut_sdiff (hM_ne : D.M.Nonempty) (B : D.Q.blocks) (f : D.Q.external)
    (hf : f ∈ D.Q.quotient.incidenceSet B) :
    (D.Q.quotient.outerLow D.score B f).val ≠ (D.Q.quotient.outerHigh D.score B f).val ∧
      (graph c).edgeCut {v | v ∈ B.val} \ {f.val} =
        {(D.Q.quotient.outerLow D.score B f).val, (D.Q.quotient.outerHigh D.score B f).val} := by
  have := Fintype.ofFinite (Edge c)
  have hspec := Multigraph.outerLow_outerHigh_spec (D.h3 hM_ne) D.score hf
  refine ⟨fun h => hspec.1 (Subtype.ext h), ?_⟩
  rw [D.Q.edgeCut_block,
    ← Set.image_singleton (f := Subtype.val) (a := f),
    ← Set.image_sdiff Subtype.val_injective, hspec.2.1, Set.image_insert_eq, Set.image_singleton]

private theorem edgeCut_src_inter_tgt (e : D.eqPairs) :
    (graph c).edgeCut {v | v ∈ (D.Q.quotient.src e.val).val} ∩
      (graph c).edgeCut {v | v ∈ (D.Q.quotient.tgt e.val).val} = {e.val.val} := by
  rw [D.Q.edgeCut_block, D.Q.edgeCut_block, ← Set.image_inter Subtype.val_injective,
    ← Set.image_singleton]
  congr 1
  ext f
  simp only [mem_inter_iff, Multigraph.mem_incidenceSet, mem_singleton_iff]
  refine ⟨fun hf => D.hsat.injective_ends_quotient ?_, fun h => h ▸ ⟨.inl rfl, .inr rfl⟩⟩
  have := D.Q.quotient_loopless e.val
  simp only [Multigraph.ends, Sym2.eq_iff]
  grind

private theorem edgeCut_pairVerts (e : D.eqPairs) :
    (graph c).edgeCut (D.pairVerts e) =
      {(D.pinA e).val, (D.pinB e).val, (D.pinC e).val, (D.pinD e).val} := by
  obtain ⟨hc_u, _⟩ := edgeCut_union_of_inter_singleton
    (D.Q.disjoint_of_ne (D.Q.quotient_loopless e.val)) (D.edgeCut_src_inter_tgt e)
  dsimp only [pairVerts, pinA, pinB, pinC, pinD]
  rw [hc_u,
    (D.block_edgeCut_sdiff ⟨e.val, e.property.1⟩ (D.Q.quotient.src e.val) e.val (.inl rfl)).2,
    (D.block_edgeCut_sdiff ⟨e.val, e.property.1⟩ (D.Q.quotient.tgt e.val) e.val (.inr rfl)).2,
    insert_union, singleton_union]

private theorem exists_rect_cover (e : D.eqPairs) :
    ∃ (row col : Fin 3 → Bool × Bool → Bool),
      (∀ α, GateSatisfies I (D.pairVerts e) α →
        ∃! r : Fin 3, (row r (α (D.pinB e).val, α (D.pinD e).val) &&
          col r (α (D.pinA e).val, α (D.pinC e).val)) = true) ∧
      (∀ (r : Fin 3) (α : Edge c → Bool),
        (row r (α (D.pinB e).val, α (D.pinD e).val) &&
          col r (α (D.pinA e).val, α (D.pinC e).val)) = true →
        ∃ β, EqOn β α (internalEdges c (D.pairVerts e))ᶜ ∧ GateSatisfies I (D.pairVerts e) β) := by
  set B₁ := D.Q.quotient.src e.val
  set B₂ := D.Q.quotient.tgt e.val
  have hd : Disjoint {v | v ∈ B₁.val} {v | v ∈ B₂.val} :=
    D.Q.disjoint_of_ne (D.Q.quotient_loopless e.val)
  have hint := D.edgeCut_src_inter_tgt e
  have he_cut : e.val.val ∈ (graph c).edgeCut {v | v ∈ B₁.val} ∩
      (graph c).edgeCut {v | v ∈ B₂.val} := hint.symm ▸ mem_singleton _
  obtain ⟨hne₁, hs₁⟩ := D.block_edgeCut_sdiff ⟨e.val, e.property.1⟩ B₁ e.val (.inl rfl)
  obtain ⟨hne₂, hs₂⟩ := D.block_edgeCut_sdiff ⟨e.val, e.property.1⟩ B₂ e.val (.inr rfl)
  obtain ⟨hb₁, hb₂⟩ := D.hclean e.val e.property.1
  obtain ⟨rel₁, hU₁, hsd₁, hrl₁⟩ :=
    (hb₁.2.2 _ _ e.val.val hne₁ hs₁ he_cut.1).1 (D.Q.mem_blockOf (src e.val.val))
  obtain ⟨rel₂, hI₂, hsd₂, hrl₂⟩ :=
    (hb₂.2.2 _ _ e.val.val hne₂ hs₂ he_cut.2).2 (D.Q.mem_blockOf (tgt e.val.val))
  obtain ⟨row, col, hcov⟩ := hasUnambiguousRectangles_u2 hU₁ hI₂
  refine ⟨row, col, fun α hsat => ?_, fun r α hr => ?_⟩
  · have h1 := hsd₁ α fun v hv => hsat v (.inl hv)
    have h2 := hsd₂ α fun v hv => hsat v (.inr hv)
    have hpm : pairMatrix rel₁ rel₂ (α (D.pinB e).val, α (D.pinD e).val)
        (α (D.pinA e).val, α (D.pinC e).val) = true := by
      dsimp only [pinA, pinB, pinC, pinD, B₁, B₂] at h1 h2 ⊢
      cases hα : α e.val.val <;>
        simp only [pairMatrix, hα ▸ h1, hα ▸ h2, Bool.and_self, Bool.true_or, Bool.or_true]
    have hcard := hcov (α (D.pinB e).val, α (D.pinD e).val) (α (D.pinA e).val, α (D.pinC e).val)
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (by simpa only [hpm, ↓reduceIte] using hcard)
    exact ⟨r₀, (Finset.mem_filter.mp (show r₀ ∈ _ from hr₀ ▸ Finset.mem_singleton_self r₀)).2,
      fun r' hr' => Finset.mem_singleton.mp (hr₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩)⟩
  · classical
    have hpm : pairMatrix rel₁ rel₂ (α (D.pinB e).val, α (D.pinD e).val)
        (α (D.pinA e).val, α (D.pinC e).val) = true := by
      by_contra hfalse
      have hcard := hcov (α (D.pinB e).val, α (D.pinD e).val) (α (D.pinA e).val, α (D.pinC e).val)
      simp only [Bool.eq_false_iff.mpr hfalse, Bool.false_eq_true, ↓reduceIte,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      exact hcard (Finset.mem_univ r) hr
    obtain ⟨val_e, hv₁, hv₂⟩ : ∃ val_e : Bool,
        rel₁ (α (D.pinA e).val) (α (D.pinB e).val) val_e = true ∧
        rel₂ (α (D.pinC e).val) (α (D.pinD e).val) val_e = true := by
      simp only [pairMatrix, Bool.or_eq_true, Bool.and_eq_true] at hpm
      exact hpm.elim (⟨false, ·⟩) (⟨true, ·⟩)
    let α₀ : Edge c → Bool := fun g => if g = e.val.val then val_e else α g
    refine patch_union hd hint α α₀ (fun _ hne => ite_eq_right hne)
      (hrl₁ α₀ (by
        have hA : α₀ (D.pinA e).val = α (D.pinA e).val :=
          ite_eq_right (hs₁ ▸ Or.inl rfl :
            (D.pinA e).val ∈ (graph c).edgeCut {v | v ∈ B₁.val} \ {e.val.val}).2
        have hB : α₀ (D.pinB e).val = α (D.pinB e).val :=
          ite_eq_right (hs₁ ▸ Or.inr rfl :
            (D.pinB e).val ∈ (graph c).edgeCut {v | v ∈ B₁.val} \ {e.val.val}).2
        dsimp only [pinA, pinB, B₁] at hA hB hv₁ ⊢
        rwa [hA, hB, show α₀ e.val.val = val_e from ite_eq_left rfl]))
      fun β₁ hβ₁ => hrl₂ β₁ (by
        have hc : (D.pinC e).val ∈ (graph c).edgeCut {v | v ∈ B₂.val} \ {e.val.val} :=
          hs₂ ▸ Or.inl rfl
        have hd' : (D.pinD e).val ∈ (graph c).edgeCut {v | v ∈ B₂.val} \ {e.val.val} :=
          hs₂ ▸ Or.inr rfl
        have hC : β₁ (D.pinC e).val = α (D.pinC e).val := (hβ₁ hc.1).trans (ite_eq_right hc.2)
        have hD : β₁ (D.pinD e).val = α (D.pinD e).val := (hβ₁ hd'.1).trans (ite_eq_right hd'.2)
        have hE : β₁ e.val.val = val_e := (hβ₁ he_cut.2).trans (ite_eq_left rfl)
        dsimp only [pinC, pinD, B₂] at hC hD hv₂ ⊢
        rwa [hC, hD, hE])

private noncomputable def rowPred (e : D.eqPairs) : Fin 3 → Bool × Bool → Bool :=
  (D.exists_rect_cover e).choose

private noncomputable def colPred (e : D.eqPairs) : Fin 3 → Bool × Bool → Bool :=
  (D.exists_rect_cover e).choose_spec.choose

private noncomputable def rectIdxAux (e : D.eqPairs) (b d a c_val : Bool) : Fin 3 :=
  letI := Classical.dec
  if h : ∃ r : Fin 3, (D.rowPred e r (b, d) && D.colPred e r (a, c_val)) = true then
    h.choose
  else 0

private noncomputable def rectIdx (e : D.eqPairs) (α : Edge c → Bool) : Fin 3 :=
  D.rectIdxAux e (α (D.pinB e).val) (α (D.pinD e).val) (α (D.pinA e).val) (α (D.pinC e).val)

private theorem rectIdx_congr (e : D.eqPairs) {α β : Edge c → Bool}
    (hA : α (D.pinA e).val = β (D.pinA e).val) (hB : α (D.pinB e).val = β (D.pinB e).val)
    (hC : α (D.pinC e).val = β (D.pinC e).val) (hD : α (D.pinD e).val = β (D.pinD e).val) :
    D.rectIdx e α = D.rectIdx e β := by
  simp only [rectIdx, hA, hB, hC, hD]

private theorem rectIdx_congr_edgeCut (e : D.eqPairs) {α β : Edge c → Bool}
    (h : EqOn α β ((graph c).edgeCut (D.pairVerts e))) :
    D.rectIdx e α = D.rectIdx e β := by
  rw [D.edgeCut_pairVerts] at h
  exact D.rectIdx_congr e (h (.inl rfl)) (h (.inr (.inl rfl)))
    (h (.inr (.inr (.inl rfl)))) (h (.inr (.inr (.inr rfl))))

private theorem rectIdx_spec_of_sat (e : D.eqPairs) {α : Edge c → Bool}
    (hsat : GateSatisfies I (D.pairVerts e) α) :
    D.rowPred e (D.rectIdx e α) (α (D.pinB e).val, α (D.pinD e).val) = true ∧
      D.colPred e (D.rectIdx e α) (α (D.pinA e).val, α (D.pinC e).val) = true := by
  obtain ⟨r, hr, _⟩ := (D.exists_rect_cover e).choose_spec.choose_spec.1 α hsat
  have hex : ∃ r' : Fin 3, (D.rowPred e r' (α (D.pinB e).val, α (D.pinD e).val) &&
      D.colPred e r' (α (D.pinA e).val, α (D.pinC e).val)) = true := ⟨r, hr⟩
  dsimp only [rectIdx, rectIdxAux]
  rw [dite_eq_left hex]
  exact Bool.and_eq_true_iff.mp hex.choose_spec

private theorem rectIdx_eq_and_realize (e : D.eqPairs) {r : Fin 3} {α : Edge c → Bool}
    (hrc : D.rowPred e r (α (D.pinB e).val, α (D.pinD e).val) = true ∧
      D.colPred e r (α (D.pinA e).val, α (D.pinC e).val) = true) :
    D.rectIdx e α = r ∧
      ∃ β, EqOn β α (internalEdges c (D.pairVerts e))ᶜ ∧ GateSatisfies I (D.pairVerts e) β := by
  obtain ⟨β, hβ_eq, hβ_sat⟩ :=
    (D.exists_rect_cover e).choose_spec.choose_spec.2 r α (Bool.and_eq_true_iff.mpr hrc)
  have hcut : EqOn β α ((graph c).edgeCut (D.pairVerts e)) := fun _ hg =>
    hβ_eq fun hin => hg (iff_of_true hin.1 hin.2)
  refine ⟨?_, β, hβ_eq, hβ_sat⟩
  rw [← D.rectIdx_congr_edgeCut e hcut]
  obtain ⟨_, _, huniq⟩ := (D.exists_rect_cover e).choose_spec.choose_spec.1 β hβ_sat
  rw [D.edgeCut_pairVerts] at hcut
  exact (huniq _ (Bool.and_eq_true_iff.mpr (D.rectIdx_spec_of_sat e hβ_sat))).trans (huniq r <| by
    dsimp only
    rwa [hcut (.inl rfl), hcut (.inr (.inl rfl)), hcut (.inr (.inr (.inl rfl))),
      hcut (.inr (.inr (.inr rfl))), Bool.and_eq_true]).symm

/-- Individual vertices outside equal-key clean pairs, plus one super-node per `e : D.eqPairs`. -/
private abbrev SingleVert :=
  {v : Vertex c // D.Q.blockOf v ∉ D.Q.quotient.matchedVertices D.eqPairs}

private abbrev StepNode := D.SingleVert ⊕ D.eqPairs

private instance : Finite D.StepNode := by
  have := Finite.of_injective (fun u : D.SingleVert => u.val) Subtype.val_injective
  have := Fintype.ofFinite (Edge c)
  infer_instance

private noncomputable def stepPairNode : D.StepNode → D.Q.quotient.PairNode D.M D.M D.score
  | .inl u => .inl ⟨D.Q.blockOf u.val, u.property⟩
  | .inr e => .inr e

open Classical in
private noncomputable def stepSubIdx : D.StepNode → ℕ
  | .inl u => (D.Q.blockOf u.val).val.idxOf u.val
  | .inr _ => 0

private noncomputable def stepKey (x : D.StepNode) : ℕ ×ₗ ℕ :=
  toLex ((D.pairLay (D.stepPairNode x) : ℕ), D.stepSubIdx x)

private theorem stepKey_injective : Function.Injective D.stepKey := by
  classical
  intro x y h
  obtain ⟨hp, hi⟩ := Prod.mk.inj (toLex.injective h)
  have hp' := D.pairLay.injective (Fin.ext hp)
  rcases x with u₁ | e₁ <;> rcases y with u₂ | e₂ <;>
    simp only [stepPairNode, reduceCtorEq] at hp'
  · have hb := Subtype.mk.inj (Sum.inl.inj hp')
    exact congrArg Sum.inl (Subtype.ext ((List.idxOf_inj (D.Q.mem_iff_blockOf_eq.mpr hb)).mp
      (by simpa only [stepSubIdx, hb] using hi)))
  · exact congrArg Sum.inr (Sum.inr.inj hp')

private noncomputable def stepLayout : Layout D.StepNode :=
  (Layout.exists_lt_iff D.stepKey_injective).choose

private theorem stepLayout_lt_iff (x y : D.StepNode) :
    D.stepLayout x < D.stepLayout y ↔ D.stepKey x < D.stepKey y :=
  (Layout.exists_lt_iff D.stepKey_injective).choose_spec x y

private def nodeVerts : D.StepNode → Set (Vertex c)
  | .inl u => {u.val}
  | .inr e => D.pairVerts e

private theorem pairwiseDisjoint_nodeVerts :
    (univ : Set D.StepNode).PairwiseDisjoint D.nodeVerts := by
  have hdisj (u : D.SingleVert) (e : D.eqPairs) : Disjoint {u.val} (D.pairVerts e) :=
    disjoint_singleton_left.mpr fun hm =>
      u.property ⟨e.val, e.property, (D.mem_pairVerts_iff e u.val).mp hm |>.imp Eq.symm Eq.symm⟩
  rintro (u₁ | e₁) - (u₂ | e₂) - hne
  · exact disjoint_singleton.mpr fun h => hne (congrArg Sum.inl (Subtype.ext h))
  · exact hdisj u₁ e₂
  · exact (hdisj u₂ e₁).symm
  · exact D.disjoint_pairVerts fun h => hne (congrArg Sum.inr h)

private theorem card_stepNode_le : Nat.card D.StepNode ≤ Nat.card (Vertex c) := by
  let rep : D.StepNode → Vertex c
    | .inl u => u.val
    | .inr e => (D.Q.quotient.src e.val).val.head (D.Q.ne_nil _ (D.Q.quotient.src e.val).property)
  have hmem : ∀ x, rep x ∈ D.nodeVerts x
    | .inl _ => rfl
    | .inr _ => .inl (List.head_mem _)
  exact Nat.card_le_card_of_injective rep fun x y h => by_contra fun hne =>
    disjoint_left.mp (D.pairwiseDisjoint_nodeVerts trivial trivial hne) (hmem x) (h ▸ hmem y)

private theorem exists_mem_nodeVerts (v : Vertex c) : ∃ x : D.StepNode, v ∈ D.nodeVerts x := by
  by_cases hv : D.Q.blockOf v ∈ D.Q.quotient.matchedVertices D.eqPairs
  · obtain ⟨e, he, hev⟩ := hv
    exact ⟨.inr ⟨e, he⟩, (D.mem_pairVerts_iff ⟨e, he⟩ v).mpr (hev.imp Eq.symm Eq.symm)⟩
  · exact ⟨.inl ⟨v, hv⟩, rfl⟩

private noncomputable def pastVerts (t : ℕ) : Set (Vertex c) :=
  ⋃ x ∈ D.stepLayout.initial t, D.nodeVerts x

private theorem pastVerts_zero : D.pastVerts 0 = ∅ := by
  simp only [pastVerts, Layout.initial_zero, mem_empty_iff_false, iUnion_of_empty, iUnion_empty]

private theorem pastVerts_of_card_le {t : ℕ} (ht : Nat.card D.StepNode ≤ t) :
    D.pastVerts t = univ := by
  ext v
  simp only [pastVerts, D.stepLayout.initial_of_card_le ht, mem_iUnion, mem_univ, exists_prop,
    true_and, iff_true]
  exact D.exists_mem_nodeVerts v

private theorem pastVerts_mono : Monotone D.pastVerts :=
  fun _ _ hst => biUnion_mono (fun _ hx => lt_of_lt_of_le hx hst) fun _ _ => subset_rfl

/-- An edge with an endpoint in `P` that touches `Pᶜ` crosses `P`. -/
private theorem mem_edgeCut_of_touching {P : Set (Vertex c)} {g : Edge c}
    (hend : src g ∈ P ∨ tgt g ∈ P) (htc : g ∈ (graph c).touching Pᶜ) :
    g ∈ (graph c).edgeCut P := fun hiff => by
  rcases hend with h | h <;> rcases htc with hc | hc
  exacts [hc h, hc (hiff.mp h), hc (hiff.mpr h), hc h]

/-- An edge crossing `P` touches `Qᶜ` for every `Q ⊆ P`. -/
private theorem mem_touching_compl_of_mem_edgeCut {P Q : Set (Vertex c)} (hQP : Q ⊆ P)
    {g : Edge c} (hg : g ∈ (graph c).edgeCut P) : g ∈ (graph c).touching Qᶜ :=
  by_contra fun hnt => by
    rw [Multigraph.mem_touching, mem_compl_iff, mem_compl_iff, not_or, not_not, not_not] at hnt
    exact hg (iff_of_true (hQP hnt.1) (hQP hnt.2))

/-- An edge crossing `P` has an endpoint in `P`. -/
private theorem end_mem_of_mem_edgeCut {P : Set (Vertex c)} {g : Edge c}
    (hg : g ∈ (graph c).edgeCut P) : src g ∈ P ∨ tgt g ∈ P :=
  by_contra fun h => hg (iff_of_false (fun hs => h (.inl hs)) fun ht => h (.inr ht))

/-- An edge crossing `P` with an endpoint in `Q ⊆ P` crosses `Q`. -/
private theorem mem_edgeCut_of_subset {P Q : Set (Vertex c)} (hQP : Q ⊆ P) {g : Edge c}
    (hend : src g ∈ Q ∨ tgt g ∈ Q) (hg : g ∈ (graph c).edgeCut P) : g ∈ (graph c).edgeCut Q :=
  mem_edgeCut_of_touching hend (mem_touching_compl_of_mem_edgeCut hQP hg)

/-- An edge crossing `A` that does not cross `A ∪ B` (for `Disjoint A B`) crosses `B`. -/
private theorem mem_edgeCut_of_sdiff_union {A B : Set (Vertex c)} (hdisj : Disjoint A B)
    {g : Edge c} (hA : g ∈ (graph c).edgeCut A) (hAB : g ∉ (graph c).edgeCut (A ∪ B)) :
    g ∈ (graph c).edgeCut B := by
  rw [Multigraph.mem_edgeCut, not_not] at hAB
  intro hB
  exact hA ⟨fun hs => (hAB.mp (.inl hs)).resolve_right fun ht =>
      disjoint_left.mp hdisj hs (hB.mpr ht),
    fun ht => (hAB.mpr (.inl ht)).resolve_right fun hs => disjoint_left.mp hdisj ht (hB.mp hs)⟩

private theorem disjoint_nodeVerts_pastVerts {x : D.StepNode} {t : ℕ}
    (hx : x ∉ D.stepLayout.initial t) : Disjoint (D.nodeVerts x) (D.pastVerts t) :=
  disjoint_iUnion₂_right.mpr fun _ _ =>
    D.pairwiseDisjoint_nodeVerts trivial trivial fun heq => hx (by rwa [heq])

private theorem pastVerts_succ_sdiff {t : ℕ} (ht : t < Nat.card D.StepNode) :
    D.pastVerts (t + 1) \ D.pastVerts t = D.nodeVerts (D.stepLayout.symm ⟨t, ht⟩) ∧
      D.pastVerts (t + 1) = D.nodeVerts (D.stepLayout.symm ⟨t, ht⟩) ∪ D.pastVerts t ∧
      Disjoint (D.nodeVerts (D.stepLayout.symm ⟨t, ht⟩)) (D.pastVerts t) := by
  set x := D.stepLayout.symm ⟨t, ht⟩
  have hx_not : x ∉ D.stepLayout.initial t := by
    simp only [x, Layout.mem_initial, Equiv.apply_symm_apply, lt_irrefl, not_false_eq_true]
  have hun : D.pastVerts (t + 1) = D.nodeVerts x ∪ D.pastVerts t := by
    simp only [pastVerts, D.stepLayout.initial_succ ht, biUnion_insert]
    rfl
  have hdisj := D.disjoint_nodeVerts_pastVerts hx_not
  exact ⟨hun ▸ union_sdiff_right.trans (hdisj.sdiff_eq_left), hun, hdisj⟩

private theorem pairVerts_subset_pastVerts_iff (e : D.eqPairs) (t : ℕ) :
    D.pairVerts e ⊆ D.pastVerts t ↔ .inr e ∈ D.stepLayout.initial t := by
  refine ⟨fun hsub => ?_, fun hm v hv => mem_biUnion hm hv⟩
  have hv : _ ∈ D.pairVerts e :=
    .inl (List.head_mem (D.Q.ne_nil _ (D.Q.quotient.src e.val).property))
  obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.mp (hsub hv)
  exact (by_contra fun hne =>
    disjoint_left.mp (D.pairwiseDisjoint_nodeVerts trivial trivial hne) hvy hv : y = .inr e) ▸ hy

private theorem end_mem_pastVerts {e : D.eqPairs} {t : ℕ} (he : .inr e ∈ D.stepLayout.initial t)
    {g : Edge c} (hend : src g ∈ D.pairVerts e ∨ tgt g ∈ D.pairVerts e) :
    src g ∈ D.pastVerts t ∨ tgt g ∈ D.pastVerts t :=
  hend.imp (fun h => mem_biUnion he h) fun h => mem_biUnion he h

private noncomputable def actPairs (t : ℕ) : Set D.eqPairs :=
  {e | .inr e ∈ D.stepLayout.initial t ∧
    (D.pinB e).val ∈ (graph c).edgeCut (D.pastVerts t) ∧
    (D.pinD e).val ∈ (graph c).edgeCut (D.pastVerts t)}

private noncomputable def singleCut (t : ℕ) : Set (Edge c) :=
  (graph c).edgeCut (D.pastVerts t) \ ⋃ e ∈ D.actPairs t, {(D.pinB e).val, (D.pinD e).val}

private theorem pinB_ne_pinD (e : D.eqPairs) : (D.pinB e).val ≠ (D.pinD e).val := by
  have := Fintype.ofFinite (Edge c)
  intro h
  exact Multigraph.outerHigh_src_ne_tgt D.Q.quotient_loopless
    D.hsat.injective_ends_quotient (D.h3 ⟨e.val, e.property.1⟩) D.score e.val (Subtype.ext h)

private theorem pin_end_in_pairVerts (e : D.eqPairs) (g : Edge c)
    (hg : g ∈ ({(D.pinA e).val, (D.pinB e).val, (D.pinC e).val, (D.pinD e).val} : Set (Edge c))) :
    src g ∈ D.pairVerts e ∨ tgt g ∈ D.pairVerts e :=
  end_mem_of_mem_edgeCut (D.edgeCut_pairVerts e ▸ hg)

private theorem pinA_end (e : D.eqPairs) :
    src (D.pinA e).val ∈ D.pairVerts e ∨ tgt (D.pinA e).val ∈ D.pairVerts e :=
  D.pin_end_in_pairVerts e (D.pinA e).val (Or.inl rfl)

private theorem pinB_end (e : D.eqPairs) :
    src (D.pinB e).val ∈ D.pairVerts e ∨ tgt (D.pinB e).val ∈ D.pairVerts e :=
  D.pin_end_in_pairVerts e (D.pinB e).val (Or.inr (Or.inl rfl))

private theorem pinC_end (e : D.eqPairs) :
    src (D.pinC e).val ∈ D.pairVerts e ∨ tgt (D.pinC e).val ∈ D.pairVerts e :=
  D.pin_end_in_pairVerts e (D.pinC e).val (Or.inr (Or.inr (Or.inl rfl)))

private theorem pinD_end (e : D.eqPairs) :
    src (D.pinD e).val ∈ D.pairVerts e ∨ tgt (D.pinD e).val ∈ D.pairVerts e :=
  D.pin_end_in_pairVerts e (D.pinD e).val (Or.inr (Or.inr (Or.inr rfl)))

private theorem pinBD_end (e : D.eqPairs) {g : Edge c}
    (hg : g ∈ ({(D.pinB e).val, (D.pinD e).val} : Set (Edge c))) :
    src g ∈ D.pairVerts e ∨ tgt g ∈ D.pairVerts e :=
  hg.elim (· ▸ D.pinB_end e) (· ▸ D.pinD_end e)

private theorem mem_edgeCut_of_mem_pinBD {t : ℕ} {e : D.eqPairs} (he : e ∈ D.actPairs t)
    {g : Edge c} (hg : g ∈ ({(D.pinB e).val, (D.pinD e).val} : Set (Edge c))) :
    g ∈ (graph c).edgeCut (D.pastVerts t) :=
  hg.elim (· ▸ he.2.1) (· ▸ he.2.2)

/-- An edge with endpoints in two distinct pairs inside `D.pastVerts t` does not cross it. -/
private theorem notMem_edgeCut_of_ends {e₁ e₂ : D.eqPairs} (hne : e₁ ≠ e₂) {t : ℕ}
    (h₁ : .inr e₁ ∈ D.stepLayout.initial t) (h₂ : .inr e₂ ∈ D.stepLayout.initial t) {g : Edge c}
    (hend₁ : src g ∈ D.pairVerts e₁ ∨ tgt g ∈ D.pairVerts e₁)
    (hend₂ : src g ∈ D.pairVerts e₂ ∨ tgt g ∈ D.pairVerts e₂) :
    g ∉ (graph c).edgeCut (D.pastVerts t) := by
  have hsub₁ := (D.pairVerts_subset_pastVerts_iff e₁ t).mpr h₁
  have hsub₂ := (D.pairVerts_subset_pastVerts_iff e₂ t).mpr h₂
  rcases hend₁ with hs₁ | ht₁ <;> rcases hend₂ with hs₂ | ht₂
  · exact (disjoint_left.mp (D.disjoint_pairVerts hne) hs₁ hs₂).elim
  · exact fun h => h (iff_of_true (hsub₁ hs₁) (hsub₂ ht₂))
  · exact fun h => h (iff_of_true (hsub₂ hs₂) (hsub₁ ht₁))
  · exact (disjoint_left.mp (D.disjoint_pairVerts hne) ht₁ ht₂).elim

/-- A pair active at `t` whose vertices lie in `D.pastVerts s` for some `s ≤ t` is active at `s`. -/
private theorem mem_actPairs_of_le {s t : ℕ} (hst : s ≤ t) {e : D.eqPairs}
    (he : e ∈ D.actPairs t) (hs : .inr e ∈ D.stepLayout.initial s) : e ∈ D.actPairs s :=
  ⟨hs, mem_edgeCut_of_subset (D.pastVerts_mono hst) (D.end_mem_pastVerts hs (D.pinB_end e)) he.2.1,
    mem_edgeCut_of_subset (D.pastVerts_mono hst) (D.end_mem_pastVerts hs (D.pinD_end e)) he.2.2⟩

private theorem pairwiseDisjoint_actPairs (t : ℕ) :
    (D.actPairs t).PairwiseDisjoint fun e => ({(D.pinB e).val, (D.pinD e).val} : Set (Edge c)) := by
  intro e₁ he₁ e₂ he₂ hne
  exact disjoint_left.mpr fun g hg₁ hg₂ => D.notMem_edgeCut_of_ends hne he₁.1 he₂.1
    (D.pinBD_end e₁ hg₁) (D.pinBD_end e₂ hg₂) (D.mem_edgeCut_of_mem_pinBD he₁ hg₁)

/-- If `S` is a set of pairs whose `{pinB, pinD}` wires are pairwise disjoint, each crosses `A`,
and no pair keeps both wires in `edgeCut (A ∪ B)` (with `Disjoint A B`), then
`S.ncard ≤ ((graph c).edgeCut B).ncard`. -/
private theorem ncard_le_edgeCut_of_lost_pinBD {A B : Set (Vertex c)} (hdisj : Disjoint A B)
    {S : Set D.eqPairs}
    (hpd : S.PairwiseDisjoint fun e => ({(D.pinB e).val, (D.pinD e).val} : Set (Edge c)))
    (hB : ∀ e ∈ S, (D.pinB e).val ∈ (graph c).edgeCut A)
    (hD : ∀ e ∈ S, (D.pinD e).val ∈ (graph c).edgeCut A)
    (hlost : ∀ e ∈ S,
      ¬ ((D.pinB e).val ∈ (graph c).edgeCut (A ∪ B) ∧
        (D.pinD e).val ∈ (graph c).edgeCut (A ∪ B))) :
    S.ncard ≤ ((graph c).edgeCut B).ncard := by
  have := Fintype.ofFinite (Edge c)
  have hwit : ∀ e : S, ∃ g ∈ (graph c).edgeCut B,
      g ∈ ({(D.pinB e.val).val, (D.pinD e.val).val} : Set (Edge c)) := fun e =>
    (not_and_or.mp (hlost e.val e.property)).elim
      (fun h => ⟨(D.pinB e.val).val, mem_edgeCut_of_sdiff_union hdisj (hB e.val e.property) h,
        .inl rfl⟩)
      (fun h => ⟨(D.pinD e.val).val, mem_edgeCut_of_sdiff_union hdisj (hD e.val e.property) h,
        .inr rfl⟩)
  choose g_of hg_cut hg_pin using hwit
  simpa only [Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective (fun e : S => (⟨g_of e, hg_cut e⟩ : (graph c).edgeCut B))
      fun e₁ e₂ heq => by_contra fun hne =>
        disjoint_left.mp (hpd e₁.property e₂.property (fun h => hne (Subtype.ext h)))
          (hg_pin e₁) ((Subtype.mk.inj heq).symm ▸ hg_pin e₂)

private theorem ncard_singleCut_add_actPairs (t : ℕ) :
    (D.singleCut t).ncard + 2 * (D.actPairs t).ncard =
      ((graph c).edgeCut (D.pastVerts t)).ncard := by
  classical
  have := Fintype.ofFinite (Edge c)
  have := Fintype.ofFinite D.eqPairs
  set U := ⋃ e ∈ D.actPairs t, ({(D.pinB e).val, (D.pinD e).val} : Set (Edge c))
  have hU_sub : U ⊆ (graph c).edgeCut (D.pastVerts t) :=
    iUnion₂_subset fun _ he _ hg => D.mem_edgeCut_of_mem_pinBD he hg
  have hU_eq : U = (((D.actPairs t).toFinset.biUnion
      fun e => ({(D.pinB e).val, (D.pinD e).val} : Finset (Edge c))) : Set (Edge c)) := by
    ext g
    simp only [U, Finset.coe_biUnion, Finset.mem_coe, mem_toFinset, mem_iUnion,
      Finset.coe_insert, Finset.coe_singleton]
  have hU_card : U.ncard = 2 * (D.actPairs t).ncard := by
    rw [hU_eq, ncard_coe_finset, Finset.card_biUnion fun e₁ h₁ e₂ h₂ hne => by
      simpa only [Function.onFun, ← Finset.disjoint_coe, Finset.coe_insert, Finset.coe_singleton]
        using D.pairwiseDisjoint_actPairs t (mem_toFinset.mp h₁) (mem_toFinset.mp h₂) hne]
    simp only [Finset.card_pair (D.pinB_ne_pinD _), Finset.sum_const, smul_eq_mul,
      mul_comm _ 2, ncard_eq_toFinset_card']
  simpa only [singleCut, hU_card] using ncard_sdiff_add_ncard_of_subset hU_sub

private theorem pinAC_notMem_masked (t : ℕ) {e : D.eqPairs} (he : e ∈ D.actPairs t) :
    (D.pinA e).val ∉ (⋃ e' ∈ D.actPairs t, ({(D.pinB e').val, (D.pinD e').val} : Set (Edge c))) ∧
      (D.pinC e).val ∉
        (⋃ e' ∈ D.actPairs t, ({(D.pinB e').val, (D.pinD e').val} : Set (Edge c))) := by
  classical
  have check (g : Edge c) (hend₁ : src g ∈ D.pairVerts e ∨ tgt g ∈ D.pairVerts e)
      (hB : g ≠ (D.pinB e).val) (hD : g ≠ (D.pinD e).val) :
      g ∉ ⋃ e' ∈ D.actPairs t, ({(D.pinB e').val, (D.pinD e').val} : Set (Edge c)) := fun hM =>
    let ⟨e', he', hmem⟩ := mem_iUnion₂.mp hM
    if hee' : e = e' then (hee' ▸ hmem).elim hB hD
    else D.notMem_edgeCut_of_ends hee' he.1 he'.1 hend₁ (D.pinBD_end e' hmem)
      (D.mem_edgeCut_of_mem_pinBD he' hmem)
  obtain ⟨hne₁, hs₁⟩ :=
    D.block_edgeCut_sdiff ⟨e.val, e.property.1⟩ (D.Q.quotient.src e.val) e.val (.inl rfl)
  obtain ⟨hne₂, hs₂⟩ :=
    D.block_edgeCut_sdiff ⟨e.val, e.property.1⟩ (D.Q.quotient.tgt e.val) e.val (.inr rfl)
  have no_cross {x : Edge c} (hx : x ∈ ({(D.pinA e).val, (D.pinB e).val} : Set (Edge c)))
      (hy : x ∈ ({(D.pinC e).val, (D.pinD e).val} : Set (Edge c))) : False :=
    (hs₁ ▸ hx).2 (D.edgeCut_src_inter_tgt e ▸ ⟨(hs₁ ▸ hx).1, (hs₂ ▸ hy).1⟩)
  exact ⟨check _ (D.pinA_end e) hne₁ fun h => no_cross (.inl rfl) (h ▸ .inr rfl),
    check _ (D.pinC_end e) (fun h => no_cross (h ▸ .inr rfl) (.inl rfl)) hne₂⟩

/-- No boundary pin of a pair `e` is internal to any pair `e'`. -/
private theorem notMem_internalEdges_of_mem_edgeCut {e e' : D.eqPairs} {g : Edge c}
    (hg : g ∈ (graph c).edgeCut (D.pairVerts e)) : g ∉ internalEdges c (D.pairVerts e') := by
  rintro ⟨hs, ht⟩
  rcases eq_or_ne e e' with rfl | hne
  · exact hg (iff_of_true hs ht)
  · exact (end_mem_of_mem_edgeCut hg).elim
      (fun h => disjoint_left.mp (D.disjoint_pairVerts hne) h hs)
      (fun h => disjoint_left.mp (D.disjoint_pairVerts hne) h ht)

open Classical in
private noncomputable def intraPrefix : D.StepNode → Set (Vertex c)
  | .inl u => {v | v ∈ (D.Q.blockOf u.val).val.take ((D.Q.blockOf u.val).val.idxOf u.val)}
  | .inr _ => ∅

private theorem disjoint_preimage_intraPrefix (x : D.StepNode) :
    Disjoint (D.Q.blockOf ⁻¹' D.Q.quotient.pairNodeVerts D.M D.M D.score
      (D.pairLay.initial (D.pairLay (D.stepPairNode x) : ℕ))) (D.intraPrefix x) := by
  classical
  rcases x with u | e
  · refine disjoint_left.mpr fun v hvP hvT => ?_
    have hB : D.Q.blockOf v = D.Q.blockOf u.val :=
      D.Q.mem_iff_blockOf_eq.mp (List.mem_of_mem_take hvT)
    rw [mem_preimage, hB, Multigraph.mem_pairNodeVerts_of_notMem u.property,
      Layout.mem_initial] at hvP
    exact lt_irrefl _ hvP
  · exact disjoint_empty _

private theorem ncard_edgeCut_intraPrefix_le (x : D.StepNode) :
    ((graph c).edgeCut (D.intraPrefix x)).ncard ≤ 3 * Nat.log 2 (Nat.card (Vertex c)) := by
  classical
  have := Fintype.ofFinite (Vertex c)
  rcases x with u | e
  · dsimp only [intraPrefix]
    refine (D.Q.ncard_edgeCut_take_le _ (D.Q.blockOf u.val).property _
      (List.idxOf_lt_length_of_mem (D.Q.mem_blockOf u.val))).trans
      (Nat.mul_le_mul_left 3 (Nat.log_mono_right ?_))
    rw [Nat.card_eq_fintype_card]
    exact (D.Q.nodup _ (D.Q.blockOf u.val).property).length_le_card
  · simp only [intraPrefix, Multigraph.edgeCut_empty, ncard_empty, Nat.zero_le]

private theorem pastVerts_eq_preimage_union {t : ℕ} (ht : t < Nat.card D.StepNode) :
    let x := D.stepLayout.symm ⟨t, ht⟩
    let s := (D.pairLay (D.stepPairNode x) : ℕ)
    D.pastVerts t =
      D.Q.blockOf ⁻¹' D.Q.quotient.pairNodeVerts D.M D.M D.score (D.pairLay.initial s) ∪
        D.intraPrefix x := by
  classical
  dsimp only
  set x := D.stepLayout.symm ⟨t, ht⟩ with hx_def
  ext v
  simp only [pastVerts, Layout.initial_eq_of_lt_iff D.stepLayout_lt_iff ht, ← hx_def,
    mem_iUnion, mem_ofPred_eq, stepKey, Prod.Lex.toLex_lt_toLex, mem_union, mem_preimage]
  constructor
  · rintro ⟨y, hlt | ⟨hp_eq, hsub_lt⟩, hvy⟩
    · left
      rcases y with u' | e'
      · exact hvy ▸ (Multigraph.mem_pairNodeVerts_of_notMem u'.property).mpr hlt
      · exact (Multigraph.mem_pairNodeVerts_of_mem D.hM Subset.rfl e'
          ((D.mem_pairVerts_iff e' v).mp hvy |>.imp Eq.symm Eq.symm)).mpr hlt
    · right
      have hp_node := D.pairLay.injective (Fin.ext hp_eq)
      rcases x with u | e
      · rcases y with u' | e'
        · have hb := Subtype.mk.inj (Sum.inl.inj hp_node)
          exact hvy ▸ (List.mem_take_iff_idxOf_lt (D.Q.mem_iff_blockOf_eq.mpr hb)).mpr
            (by simpa only [stepSubIdx, hb] using hsub_lt)
        · cases hp_node
      · exact absurd hsub_lt (Nat.not_lt_zero _)
  · rintro (hvP | hvT)
    · by_cases hv_mat : D.Q.blockOf v ∈ D.Q.quotient.matchedVertices D.eqPairs
      · obtain ⟨e₀, he₀, hev⟩ := hv_mat
        exact ⟨.inr ⟨e₀, he₀⟩, .inl
          ((Multigraph.mem_pairNodeVerts_of_mem D.hM Subset.rfl ⟨e₀, he₀⟩ hev).mp hvP),
          (D.mem_pairVerts_iff ⟨e₀, he₀⟩ v).mpr (hev.imp Eq.symm Eq.symm)⟩
      · exact ⟨.inl ⟨v, hv_mat⟩, .inl ((Multigraph.mem_pairNodeVerts_of_notMem hv_mat).mp hvP), rfl⟩
    · rcases x with u | e
      · have hv_mem : v ∈ (D.Q.blockOf u.val).val := List.mem_of_mem_take hvT
        have hblk : D.Q.blockOf v = D.Q.blockOf u.val := D.Q.mem_iff_blockOf_eq.mp hv_mem
        exact ⟨.inl ⟨v, hblk ▸ u.property⟩, .inr ⟨congrArg (fun p => (D.pairLay p : ℕ))
          (congrArg Sum.inl (Subtype.ext hblk)),
          by simpa only [stepSubIdx, hblk] using (List.mem_take_iff_idxOf_lt hv_mem).mp hvT⟩, rfl⟩
      · exact hvT.elim

/-- Effective real cut of `D` at step `t`, bounded by `D.pairLay`'s whole-block bound plus at most
`6 log₂ |Vertex c|` from the single unmatched block being expanded. -/
private theorem effective_cut_le {lam B_sup : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hsup : ∀ s : ℕ,
      let P := D.Q.quotient.pairNodeVerts D.M D.M D.score (D.pairLay.initial s)
      ((D.Q.quotient.edgeCut P).ncard : ℝ) -
          (1 - lam) * ((D.Q.quotient.activeCleanPairs D.M D.M D.score P).ncard : ℝ) ≤ B_sup)
    (t : ℕ) :
    ((D.singleCut t).ncard : ℝ) + (1 + lam) * ((D.actPairs t).ncard : ℝ) ≤
      B_sup + 6 * Nat.log 2 (Nat.card (Vertex c)) := by
  classical
  have := Fintype.ofFinite (Vertex c)
  have := Fintype.ofFinite (Edge c)
  rw [show ((D.singleCut t).ncard : ℝ) + (1 + lam) * ((D.actPairs t).ncard : ℝ) =
      (((graph c).edgeCut (D.pastVerts t)).ncard : ℝ) -
        (1 - lam) * ((D.actPairs t).ncard : ℝ) by cast_linarith [D.ncard_singleCut_add_actPairs t]]
  rcases lt_or_ge t (Nat.card D.StepNode) with ht | ht
  · let x := D.stepLayout.symm ⟨t, ht⟩
    let s := (D.pairLay (D.stepPairNode x) : ℕ)
    let P_s := D.Q.quotient.pairNodeVerts D.M D.M D.score (D.pairLay.initial s)
    let T_part := D.intraPrefix x
    have hpast_eq : D.pastVerts t = D.Q.blockOf ⁻¹' P_s ∪ T_part := D.pastVerts_eq_preimage_union ht
    have hcut_le : ((graph c).edgeCut (D.pastVerts t)).ncard ≤
        (D.Q.quotient.edgeCut P_s).ncard + ((graph c).edgeCut T_part).ncard :=
      hpast_eq ▸ D.Q.ncard_edgeCut_preimage P_s ▸ (graph c).ncard_edgeCut_union_le _ _
    let Lost : Set D.eqPairs :=
      {e | e.val ∈ D.Q.quotient.activeCleanPairs D.M D.M D.score P_s ∧ e ∉ D.actPairs t}
    have hact_split : (D.Q.quotient.activeCleanPairs D.M D.M D.score P_s).ncard ≤
        (D.actPairs t).ncard + Lost.ncard :=
      (ncard_le_ncard (s := D.Q.quotient.activeCleanPairs D.M D.M D.score P_s)
        (t := Subtype.val '' (D.actPairs t ∪ Lost)) fun e₀ he₀ =>
        ⟨⟨e₀, ⟨he₀.1, he₀.2.1⟩⟩,
          (em ((⟨e₀, ⟨he₀.1, he₀.2.1⟩⟩ : D.eqPairs) ∈ D.actPairs t)).imp_right (⟨he₀, ·⟩),
          rfl⟩).trans <|
        (ncard_image_of_injective _ Subtype.val_injective).symm ▸ ncard_union_le _ _
    have hLost_le : Lost.ncard ≤ ((graph c).edgeCut T_part).ncard :=
      D.ncard_le_edgeCut_of_lost_pinBD (D.disjoint_preimage_intraPrefix x)
        (fun e₁ he₁ e₂ he₂ hne => by
          simpa only [pinB, pinD, image_pair] using
            (Multigraph.pairwiseDisjoint_activeCleanPairs D.hM Subset.rfl
              (D.h3 ⟨e₁.val, he₁.1.1⟩) D.score P_s he₁.1 he₂.1 (fun h => hne (Subtype.ext h))).image
              Subtype.val_injective.injOn (subset_univ _) (subset_univ _))
        (fun _ he => he.1.2.2.2.2.1) (fun _ he => he.1.2.2.2.2.2)
        fun e he ⟨hB_t, hD_t⟩ => he.2 ⟨by
          simp only [Layout.initial_eq_of_lt_iff D.stepLayout_lt_iff ht, mem_ofPred_eq, stepKey,
            Prod.Lex.toLex_lt_toLex]
          exact .inl
            ((Multigraph.mem_pairNodeVerts_of_mem D.hM Subset.rfl e (.inl rfl)).mp he.1.2.2.1),
          hpast_eq ▸ hB_t, hpast_eq ▸ hD_t⟩
    have hsup_s := hsup s
    dsimp only at hsup_s
    have h1 : (((graph c).edgeCut (D.pastVerts t)).ncard : ℝ) ≤
        ((D.Q.quotient.edgeCut P_s).ncard : ℝ) + ((graph c).edgeCut T_part).ncard := by
      exact_mod_cast hcut_le
    have h2 : ((D.Q.quotient.activeCleanPairs D.M D.M D.score P_s).ncard : ℝ) ≤
        ((D.actPairs t).ncard : ℝ) + ((graph c).edgeCut T_part).ncard := by
      exact_mod_cast hact_split.trans (Nat.add_le_add_left hLost_le _)
    have h3 : (((graph c).edgeCut T_part).ncard : ℝ) ≤ 3 * Nat.log 2 (Nat.card (Vertex c)) := by
      exact_mod_cast D.ncard_edgeCut_intraPrefix_le x
    nlinarith only [hlam0, hlam1, hsup_s, h1, h2, h3,
      Nat.cast_nonneg (α := ℝ) ((graph c).edgeCut T_part).ncard]
  · have hP0 : D.Q.quotient.pairNodeVerts D.M D.M D.score (D.pairLay.initial 0) = ∅ := by
      ext B
      simp only [Multigraph.pairNodeVerts, Layout.initial_zero, mem_ofPred_eq,
        mem_empty_iff_false, exists_false, and_false, or_self]
    have ha0 : D.Q.quotient.activeCleanPairs D.M D.M D.score ∅ = ∅ := by
      ext g
      simp only [Multigraph.activeCleanPairs, Multigraph.edgeCut_empty, mem_ofPred_eq,
        mem_empty_iff_false, and_false]
    have hB0 : 0 ≤ B_sup := by
      simpa only [hP0, Multigraph.edgeCut_empty, ha0, ncard_empty, Nat.cast_zero, mul_zero,
        sub_zero] using hsup 0
    have hc0 : (graph c).edgeCut (D.pastVerts t) = ∅ := by
      rw [D.pastVerts_of_card_le ht, Multigraph.edgeCut_univ]
    have ha_t : D.actPairs t = ∅ := by
      ext e
      simp only [actPairs, hc0, mem_ofPred_eq, mem_empty_iff_false, and_false]
    simp only [hc0, ha_t, ncard_empty, Nat.cast_zero, mul_zero, sub_zero]
    positivity

/-- State of `D.branchingProgram` at layer `t` induced by an edge assignment `α`. -/
private noncomputable def stateAt (t : ℕ) (α : Edge c → Bool) :
    (Edge c → Option Bool) × (D.eqPairs → Option (Fin 3)) :=
  letI := Classical.propDecidable
  (fun f => if f ∈ D.singleCut t then some (α f) else none,
    fun e => if e ∈ D.actPairs t then some (D.rectIdx e α) else none)

private theorem stateAt_eq_none_of_edgeCut_eq_empty {t : ℕ}
    (hc0 : (graph c).edgeCut (D.pastVerts t) = ∅) (α : Edge c → Bool) :
    D.stateAt t α = (fun _ => none, fun _ => none) := by
  have hs0 : D.singleCut t = ∅ := by simp only [singleCut, hc0, empty_sdiff]
  have ha0 : D.actPairs t = ∅ := by
    ext e
    simp only [actPairs, hc0, mem_ofPred_eq, mem_empty_iff_false, and_false]
  exact Prod.ext (funext fun f => by simp only [stateAt, hs0, mem_empty_iff_false, ↓reduceIte])
    (funext fun e => by simp only [stateAt, ha0, mem_empty_iff_false, ↓reduceIte])

private theorem stateAt_zero (α : Edge c → Bool) :
    D.stateAt 0 α = (fun _ => none, fun _ => none) :=
  D.stateAt_eq_none_of_edgeCut_eq_empty (by rw [D.pastVerts_zero, Multigraph.edgeCut_empty]) α

private theorem stateAt_of_card_le {t : ℕ} (ht : Nat.card D.StepNode ≤ t) (α : Edge c → Bool) :
    D.stateAt t α = (fun _ => none, fun _ => none) :=
  D.stateAt_eq_none_of_edgeCut_eq_empty
    (by rw [D.pastVerts_of_card_le ht, Multigraph.edgeCut_univ]) α

private theorem stateAt_eq_iff {t : ℕ} {α β : Edge c → Bool} :
    D.stateAt t α = D.stateAt t β ↔
      EqOn α β (D.singleCut t) ∧ ∀ e ∈ D.actPairs t, D.rectIdx e α = D.rectIdx e β := by
  classical
  simp only [stateAt, Prod.mk.injEq, funext_iff]
  refine and_congr
    ⟨fun h f hf => by simpa only [hf, ↓reduceIte, Option.some.injEq] using h f,
      fun h f => if hf : f ∈ D.singleCut t then by simp only [hf, ↓reduceIte, h hf]
        else by simp only [hf, ↓reduceIte]⟩
    ⟨fun h e he => by simpa only [he, ↓reduceIte, Option.some.injEq] using h e,
      fun h e => if he : e ∈ D.actPairs t then by simp only [he, ↓reduceIte, h e he]
        else by simp only [he, ↓reduceIte]⟩

/-- **`3`-state pair-compressed read-once branching program** associated with `D` and a constraint
network `N` on `Compiler.graph c`. -/
noncomputable def branchingProgram {ι : Type*}
    (N : Network Bool ι (Vertex c) (Edge c)) :
    ReadOnceNBP ι Bool ((Edge c → Option Bool) × (D.eqPairs → Option (Fin 3))) where
  length := Nat.card D.StepNode + 1
  revealed t := if t ≤ Nat.card D.StepNode then N.readIn (D.pastVerts t) else univ
  revealed_zero := by
    rw [ite_eq_left (Nat.zero_le _), D.pastVerts_zero, Network.readIn_empty]
  revealed_length := ite_eq_right (Nat.not_succ_le_self _)
  revealed_mono s t hst := by
    dsimp only
    split_ifs with hs ht ht
    · rintro i ⟨v, hv, hi⟩
      exact ⟨v, D.pastVerts_mono hst hv, hi⟩
    · exact subset_univ _
    · exact absurd (hst.trans ht) hs
    · exact le_rfl
  start := (fun _ => none, fun _ => none)
  accept := (fun _ => none, fun _ => none)
  Edge t m a m' := ∃ (β : Edge c → Bool) (y : ι → Bool),
    m = D.stateAt t β ∧ m' = D.stateAt (t + 1) β ∧
    ((if t + 1 ≤ Nat.card D.StepNode then N.readIn (D.pastVerts (t + 1)) else univ) \
      (if t ≤ Nat.card D.StepNode then N.readIn (D.pastVerts t) else univ)).domRestrict y = a ∧
    (∀ v ∈ D.pastVerts (t + 1) \ D.pastVerts t, N.Constraint v y β) ∧
    (∀ e ∈ D.actPairs t, GateSatisfies I (D.pairVerts e) β)

/-- `D.branchingProgram N` always has positive length. -/
theorem length_branchingProgram_pos {ι : Type*}
    (N : Network Bool ι (Vertex c) (Edge c)) : 0 < (D.branchingProgram N).length :=
  Nat.succ_pos _

private theorem state_count_le_rpow {B_sup : ℝ}
    (hsup : ∀ s : ℕ,
      let P := D.Q.quotient.pairNodeVerts D.M D.M D.score (D.pairLay.initial s)
      ((D.Q.quotient.edgeCut P).ncard : ℝ) -
          (2 - Real.logb 2 3) *
            ((D.Q.quotient.activeCleanPairs D.M D.M D.score P).ncard : ℝ) ≤ B_sup)
    (t : ℕ) :
    ((2 ^ (D.singleCut t).ncard * 3 ^ (D.actPairs t).ncard : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (B_sup + 6 * Nat.log 2 (Nat.card (Vertex c))) := by
  have hlog23 : (1 : ℝ) ≤ Real.logb 2 3 ∧ Real.logb 2 3 ≤ 2 :=
    ⟨(Real.le_logb_iff_rpow_le one_lt_two (by norm_num)).mpr (by norm_num),
      (Real.logb_le_iff_le_rpow one_lt_two (by norm_num)).mpr (by norm_num)⟩
  have heff := D.effective_cut_le (lam := Real.logb 2 3 - 1) (by linarith) (by linarith)
    (fun s => by
      change _ - (1 - (Real.logb 2 3 - 1)) * _ ≤ B_sup
      rw [show 1 - (Real.logb 2 3 - 1) = 2 - Real.logb 2 3 by ring]
      exact hsup s) t
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have heff' := mul_le_mul_of_nonneg_right heff hlog2.le
  rw [add_sub_cancel, Real.logb] at heff'
  field_simp [hlog2.ne'] at heff'
  push_cast
  real_log

section NetworkProps

variable {ι : Type*} (N : Network Bool ι (Vertex c) (Edge c))
  (hG : N.toMultigraph = graph c)
  (hclean_N : ∀ v, IsCleanVertex v →
    (∀ x α, N.Constraint v x α ↔ Constraint I (fun _ => univ) v (fun _ => false) α) ∧
      N.readAt v = ∅)

include hG hclean_N

omit hG in
private theorem isAcceptingPath_stateAt {x : ι → Bool} {α : Edge c → Bool}
    (hα : N.Satisfies x α) :
    (D.branchingProgram N).IsAcceptingPath x fun t => D.stateAt t α where
  start := D.stateAt_zero α
  accept := D.stateAt_of_card_le (Nat.le_succ _) α
  edge _ _ := ⟨α, x, rfl, rfl, rfl, fun v _ => hα v,
    fun e _ v hv => (hclean_N v (D.isCleanVertex_of_mem_pairVerts e hv)).1 x α |>.mp (hα v)⟩

/-- **Three-region prefix gluing.** An accepting path of `D.branchingProgram N` comes from a global
satisfying assignment `α` whose `stateAt` matches the path at every layer. -/
private theorem exists_satisfies_of_isAcceptingPath {x : ι → Bool}
    {γ : ℕ → (Edge c → Option Bool) × (D.eqPairs → Option (Fin 3))}
    (hγ : (D.branchingProgram N).IsAcceptingPath x γ) :
    ∃ α, N.Satisfies x α ∧ ∀ s ≤ Nat.card D.StepNode + 1, γ s = D.stateAt s α := by
  classical
  suffices ∀ t ≤ Nat.card D.StepNode + 1, ∃ (α : Edge c → Bool) (x_t : ι → Bool),
      EqOn x_t x ((D.branchingProgram N).revealed t) ∧
      (∀ v ∈ D.pastVerts t, N.Constraint v x_t α) ∧ (∀ s ≤ t, γ s = D.stateAt s α) by
    obtain ⟨α, x_T, hx_T, hsat_T, hγ_T⟩ := this (Nat.card D.StepNode + 1) le_rfl
    have hx_eq : x_T = x :=
      funext fun i => hx_T ((D.branchingProgram N).revealed_length.symm ▸ trivial)
    rw [hx_eq, D.pastVerts_of_card_le (Nat.le_succ _)] at hsat_T
    exact ⟨α, fun v => hsat_T v trivial, hγ_T⟩
  intro t ht_all
  induction t with
  | zero =>
    exact ⟨fun _ => false, x, eqOn_refl _ _, fun _ hv => (D.pastVerts_zero ▸ hv).elim,
      fun s hs => Nat.eq_zero_of_le_zero hs ▸ hγ.start.trans (D.stateAt_zero _).symm⟩
  | succ t ih =>
    obtain ⟨α_t, x_t, hx_t, hsat_t, hγ_t⟩ := ih (Nat.le_of_succ_le ht_all)
    obtain ⟨β, y, hm, hm', hdom, hcon_step, hgate_β⟩ := hγ.edge t ht_all
    obtain ⟨heq_single, heq_rect⟩ := D.stateAt_eq_iff.mp ((hγ_t t le_rfl).symm.trans hm)
    let x' : ι → Bool := fun i => if i ∈ (D.branchingProgram N).revealed t then x_t i else y i
    have hx'_on_rev : EqOn x' x_t ((D.branchingProgram N).revealed t) := fun _ hi => ite_eq_left hi
    have hx'_on_compl : EqOn x' y ((D.branchingProgram N).revealed t)ᶜ :=
      fun _ hi => ite_eq_right hi
    have hx'_eq : EqOn x' x ((D.branchingProgram N).revealed (t + 1)) := fun i hi =>
      if hit : i ∈ (D.branchingProgram N).revealed t then (hx'_on_rev hit).trans (hx_t hit)
      else (hx'_on_compl hit).trans (congrFun hdom ⟨i, hi, hit⟩)
    have hrev (ht : t ≤ Nat.card D.StepNode) :
        (D.branchingProgram N).revealed t = N.readIn (D.pastVerts t) := ite_eq_left ht
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht_all) with rfl | ht_lt
    · refine ⟨α_t, x', hx'_eq, fun v _ => N.constraint_congr v x_t x' α_t α_t
          (fun _ hs =>
            (hx'_on_rev
              ((hrev le_rfl).symm ▸ ⟨v, D.pastVerts_of_card_le le_rfl ▸ trivial, hs⟩)).symm)
          (fun _ _ => rfl) (hsat_t v (D.pastVerts_of_card_le le_rfl ▸ trivial)), fun s hs => ?_⟩
      exact (Nat.of_le_succ hs).elim (hγ_t s)
        (· ▸ hγ.accept.trans (D.stateAt_of_card_le (Nat.le_succ _) α_t).symm)
    let γ₀ : Edge c → Bool := fun g =>
      if g ∈ (graph c).touching (D.pastVerts t)ᶜ then β g else α_t g
    have hγ₀_eq {g : Edge c} (hend : src g ∈ D.pastVerts t ∨ tgt g ∈ D.pastVerts t)
        (hnotM : g ∈ (graph c).edgeCut (D.pastVerts t) →
          g ∉ ⋃ e' ∈ D.actPairs t, ({(D.pinB e').val, (D.pinD e').val} : Set (Edge c))) :
        γ₀ g = α_t g :=
      if htc : g ∈ (graph c).touching (D.pastVerts t)ᶜ then
        (ite_eq_left htc).trans
          (heq_single
            ⟨mem_edgeCut_of_touching hend htc, hnotM (mem_edgeCut_of_touching hend htc)⟩).symm
      else ite_eq_right htc
    have hex_patch (e : D.actPairs t) : D.rectIdx e.val γ₀ = D.rectIdx e.val α_t ∧
        ∃ β_e : Edge c → Bool, EqOn β_e γ₀ (internalEdges c (D.pairVerts e.val))ᶜ ∧
          GateSatisfies I (D.pairVerts e.val) β_e := by
      obtain ⟨hA_notM, hC_notM⟩ := D.pinAC_notMem_masked t e.property
      have hrc_α := D.rectIdx_spec_of_sat e.val fun v hv =>
        (hclean_N v (D.isCleanVertex_of_mem_pairVerts e.val hv)).1 x_t α_t |>.mp
          (hsat_t v (mem_biUnion e.property.1 hv))
      have hrc_β :=
        heq_rect e.val e.property ▸ D.rectIdx_spec_of_sat e.val (hgate_β e.val e.property)
      have hB : γ₀ (D.pinB e.val).val = β (D.pinB e.val).val :=
        ite_eq_left (mem_touching_compl_of_mem_edgeCut subset_rfl e.property.2.1)
      have hD : γ₀ (D.pinD e.val).val = β (D.pinD e.val).val :=
        ite_eq_left (mem_touching_compl_of_mem_edgeCut subset_rfl e.property.2.2)
      exact D.rectIdx_eq_and_realize e.val (r := D.rectIdx e.val α_t)
        ⟨hB ▸ hD ▸ hrc_β.1,
         hγ₀_eq (D.end_mem_pastVerts e.property.1 (D.pinA_end e.val)) (fun _ => hA_notM) ▸
          hγ₀_eq (D.end_mem_pastVerts e.property.1 (D.pinC_end e.val)) (fun _ => hC_notM) ▸ hrc_α.2⟩
    choose hrect_γ₀ β_patch hβ_eq hβ_sat using hex_patch
    let α' : Edge c → Bool := fun g =>
      if h : ∃ e : D.actPairs t, g ∈ internalEdges c (D.pairVerts e.val) then
        β_patch h.choose g
      else γ₀ g
    have hα'_eq_α {g : Edge c}
        (hn : ¬∃ e : D.actPairs t, g ∈ internalEdges c (D.pairVerts e.val))
        (hend : src g ∈ D.pastVerts t ∨ tgt g ∈ D.pastVerts t)
        (hnotM : g ∈ (graph c).edgeCut (D.pastVerts t) →
          g ∉ ⋃ e' ∈ D.actPairs t, ({(D.pinB e').val, (D.pinD e').val} : Set (Edge c))) :
        α' g = α_t g := (dite_eq_right hn).trans (hγ₀_eq hend hnotM)
    have hα'_on_pair (e : D.actPairs t) :
        EqOn α' (β_patch e) ((graph c).touching (D.pairVerts e.val)) := fun g hg => by
      dsimp only [α']
      split_ifs with hex
      · suffices hex.choose = e by rw [this]
        exact by_contra fun hne => hg.elim
          (disjoint_left.mp (D.disjoint_pairVerts (fun h => hne (Subtype.ext h))) hex.choose_spec.1)
          (disjoint_left.mp (D.disjoint_pairVerts (fun h => hne (Subtype.ext h))) hex.choose_spec.2)
      · exact (hβ_eq e fun hin => hex ⟨e, hin⟩).symm
    have hα'_touch_compl : EqOn α' β ((graph c).touching (D.pastVerts t)ᶜ) := fun g hg =>
      (dite_eq_right (fun ⟨⟨e, he⟩, hin⟩ =>
        let hsub := (D.pairVerts_subset_pastVerts_iff e t).mpr he.1
        hg.elim (· (hsub hin.1)) (· (hsub hin.2)) :
          ¬∃ e : D.actPairs t, g ∈ internalEdges c (D.pairVerts e.val))).trans (ite_eq_left hg)
    have hrect_α' (e : D.eqPairs) : D.rectIdx e α' = D.rectIdx e γ₀ :=
      D.rectIdx_congr_edgeCut e fun _ hg =>
        dite_eq_right fun ⟨_, hin⟩ => D.notMem_internalEdges_of_mem_edgeCut hg hin
    refine ⟨α', x', hx'_eq, ?_, fun s hs_le => ?_⟩
    · obtain ⟨hsdiff, hun, hdisj_t⟩ := D.pastVerts_succ_sdiff ht_lt
      rw [hun]
      rintro v (hv_new | hv_old)
      · have hv_compl : v ∈ (D.pastVerts t)ᶜ := disjoint_left.mp hdisj_t hv_new
        refine N.constraint_congr v y x' β α'
          (fun _ hsite => (hx'_on_compl fun hi => by
            obtain ⟨u, hu, husite⟩ := (hrev ht_lt.le) ▸ hi
            exact hv_compl (Option.some.inj (husite.symm.trans hsite) ▸ hu)).symm)
          (fun g hg => by
            rw [hG] at hg
            exact (hα'_touch_compl (hg.imp (fun hs => hs.symm ▸ hv_compl)
              (fun ht => ht.symm ▸ hv_compl))).symm)
          (hcon_step v (hsdiff ▸ hv_new))
      · by_cases hv_act : ∃ e : D.actPairs t, v ∈ D.pairVerts e.val
        · obtain ⟨e, hve⟩ := hv_act
          rw [(hclean_N v (D.isCleanVertex_of_mem_pairVerts e.val hve)).1 x' α']
          exact gateSatisfies_congr (fun _ hg => (hα'_on_pair e hg).symm) (hβ_sat e) v hve
        · refine N.constraint_congr v x_t x' α_t α'
            (fun _ hsite => (hx'_on_rev ((hrev ht_lt.le).symm ▸ ⟨v, hv_old, hsite⟩)).symm)
            (fun g hg => by
              rw [hG] at hg
              exact (hα'_eq_α (fun ⟨e', hin⟩ => hv_act ⟨e', hg.elim (· ▸ hin.1) (· ▸ hin.2)⟩)
                (hg.elim (fun hs => .inl (show (graph c).src g ∈ _ from hs ▸ hv_old))
                  (fun ht => .inr (show (graph c).tgt g ∈ _ from ht ▸ hv_old))) fun hg_cut hM => by
                  obtain ⟨e', he', hmem⟩ := mem_iUnion₂.mp hM
                  have hsub := (D.pairVerts_subset_pastVerts_iff e' t).mpr he'.1
                  refine hv_act ⟨⟨e', he'⟩, ?_⟩
                  rcases hg with hs | ht <;> rcases D.pinBD_end e' hmem with hs' | ht'
                  exacts [hs ▸ hs', (hg_cut (iff_of_true (hs.symm ▸ hv_old) (hsub ht'))).elim,
                    (hg_cut (iff_of_true (hsub hs') (ht.symm ▸ hv_old))).elim, ht ▸ ht']).symm)
            (hsat_t v hv_old)
    · rcases Nat.of_le_succ hs_le with hs_lt | rfl
      · rw [hγ_t s hs_lt, eq_comm, D.stateAt_eq_iff]
        have hpast_sub : D.pastVerts s ⊆ D.pastVerts t := D.pastVerts_mono hs_lt
        refine ⟨fun g hg => hα'_eq_α (fun ⟨⟨e', _⟩, hin⟩ =>
            if hinr_s : .inr e' ∈ D.stepLayout.initial s then
              let hsub_s := (D.pairVerts_subset_pastVerts_iff e' s).mpr hinr_s
              hg.1 (iff_of_true (hsub_s hin.1) (hsub_s hin.2))
            else
              let hdisj_s := D.disjoint_nodeVerts_pastVerts (x := .inr e') hinr_s
              hg.1 (iff_of_false (disjoint_left.mp hdisj_s hin.1) (disjoint_left.mp hdisj_s hin.2)))
          ((end_mem_of_mem_edgeCut hg.1).imp (hpast_sub ·) (hpast_sub ·)) fun hg_cut_t hM => by
            obtain ⟨e', he'_t, hmem⟩ := mem_iUnion₂.mp hM
            refine hg.2 (mem_biUnion
              (D.mem_actPairs_of_le hs_lt he'_t (by_contra fun hnot_s => ?_)) hmem)
            have hdisj_s := D.disjoint_nodeVerts_pastVerts (x := .inr e') hnot_s
            have hsub_t := (D.pairVerts_subset_pastVerts_iff e' t).mpr he'_t.1
            exact (D.pinBD_end e' hmem).elim
              (fun hp => hg.1 (iff_of_false (disjoint_left.mp hdisj_s hp)
                fun ht_in => hg_cut_t (iff_of_true (hsub_t hp) (hpast_sub ht_in))))
              (fun hp => hg.1 (iff_of_false
                (fun hs_in => hg_cut_t (iff_of_true (hpast_sub hs_in) (hsub_t hp)))
                (disjoint_left.mp hdisj_s hp))),
          fun e he_s => by
            have hinr_t : .inr e ∈ D.stepLayout.initial t := lt_of_lt_of_le he_s.1 hs_lt
            rw [hrect_α']
            exact if he_t : e ∈ D.actPairs t then hrect_γ₀ ⟨e, he_t⟩
            else D.rectIdx_congr_edgeCut e fun g hg =>
              hγ₀_eq (D.end_mem_pastVerts hinr_t (end_mem_of_mem_edgeCut hg)) fun hg_cut_t hM =>
                let ⟨e', he'_t, hmem⟩ := mem_iUnion₂.mp hM
                D.notMem_edgeCut_of_ends (fun (hee' : e = e') => he_t (hee' ▸ he'_t))
                  hinr_t he'_t.1 (end_mem_of_mem_edgeCut hg) (D.pinBD_end e' hmem) hg_cut_t⟩
      · rw [hm', eq_comm, D.stateAt_eq_iff]
        refine ⟨fun _ hg => hα'_touch_compl
            (mem_touching_compl_of_mem_edgeCut (D.pastVerts_mono (Nat.le_succ t)) hg.1),
          fun e he_t1 => ?_⟩
        by_cases hinr_t : .inr e ∈ D.stepLayout.initial t
        · have he_t := D.mem_actPairs_of_le (Nat.le_succ t) he_t1 hinr_t
          rw [hrect_α', hrect_γ₀ ⟨e, he_t⟩, heq_rect e he_t]
        · have hdisj_e := D.disjoint_nodeVerts_pastVerts hinr_t
          exact D.rectIdx_congr_edgeCut e fun _ hg => hα'_touch_compl
            ((end_mem_of_mem_edgeCut hg).imp
              (disjoint_left.mp hdisj_e ·) (disjoint_left.mp hdisj_e ·))

theorem accepted_branchingProgram : (D.branchingProgram N).accepted = N.accepted := by
  ext x
  exact ⟨fun ⟨γ, hγ⟩ => by
      obtain ⟨α, hα, -⟩ := D.exists_satisfies_of_isAcceptingPath N hG hclean_N hγ
      exact ⟨α, hα⟩,
    fun ⟨α, hα⟩ => ⟨_, D.isAcceptingPath_stateAt N hclean_N hα⟩⟩

theorem unambiguous_branchingProgram
    (hunique : ∀ x α β, N.Satisfies x α → N.Satisfies x β → α = β) :
    (D.branchingProgram N).Unambiguous := by
  intro x γ δ hγ hδ t ht
  obtain ⟨α, hα, hγα⟩ := D.exists_satisfies_of_isAcceptingPath N hG hclean_N hγ
  obtain ⟨β, hβ, hδβ⟩ := D.exists_satisfies_of_isAcceptingPath N hG hclean_N hδ
  rw [hγα t ht, hδβ t ht, hunique x α β hα hβ]

omit hG in
private theorem ncard_newly_le [Finite ι] (hm : ∀ v, (N.readAt v).ncard ≤ 1)
    {t : ℕ} (ht : t < Nat.card D.StepNode) :
    ((D.branchingProgram N).newly t).ncard ≤ 1 := by
  have hsub : (D.branchingProgram N).newly t ⊆
      N.readIn (D.nodeVerts (D.stepLayout.symm ⟨t, ht⟩)) := fun i ⟨hi₁, hi₂⟩ => by
    rw [show (D.branchingProgram N).revealed (t + 1) = N.readIn (D.pastVerts (t + 1)) from
      ite_eq_left (Nat.succ_le_of_lt ht)] at hi₁
    rw [show (D.branchingProgram N).revealed t = N.readIn (D.pastVerts t) from
      ite_eq_left ht.le] at hi₂
    obtain ⟨v, hv, hsite⟩ := hi₁
    exact ((D.pastVerts_succ_sdiff ht).2.1 ▸ hv).elim (⟨v, ·, hsite⟩) fun ho =>
      (hi₂ ⟨v, ho, hsite⟩).elim
  refine (ncard_le_ncard hsub).trans ?_
  rcases D.stepLayout.symm ⟨t, ht⟩ with u | e
  · exact (show N.readIn {u.val} = N.readAt u.val by ext; simp [Network.readIn, Network.readAt]) ▸
      hm u.val
  · dsimp only [nodeVerts]
    rw [show N.readIn (D.pairVerts e) = ∅ from eq_empty_iff_forall_notMem.mpr fun i ⟨v, hv, hs⟩ =>
      ((hclean_N v (D.isCleanVertex_of_mem_pairVerts e hv)).2 ▸ hs : i ∈ (∅ : Set ι)), ncard_empty]
    exact Nat.zero_le 1

omit hG in
private theorem exists_ncard_revealed_eq [Finite ι] (hm : ∀ v, (N.readAt v).ncard ≤ 1)
    {k : ℕ} (hk : k ≤ N.read.ncard) :
    ∃ t ≤ Nat.card D.StepNode, ((D.branchingProgram N).revealed t).ncard = k := by
  have hlast : (D.branchingProgram N).revealed (Nat.card D.StepNode) = N.read :=
    (ite_eq_left le_rfl).trans (by rw [D.pastVerts_of_card_le le_rfl]; rfl)
  refine Cslib.ForMathlib.Nat.exists_eq_of_forall_le_add_one
    (a := fun t => ((D.branchingProgram N).revealed t).ncard)
    (by rw [(D.branchingProgram N).revealed_zero, ncard_empty]; exact Nat.zero_le k)
    (hlast ▸ hk) fun t ht => ?_
  rw [← union_sdiff_cancel ((D.branchingProgram N).revealed_mono (Nat.le_succ t))]
  exact (ncard_union_le _ _).trans (Nat.add_le_add_left (D.ncard_newly_le N hclean_N hm ht) _)

private theorem ncard_image_path_le {t : ℕ} (ht : t ≤ Nat.card D.StepNode + 1) :
    ((fun x => (D.branchingProgram N).path x t) '' N.accepted).ncard ≤
      2 ^ (D.singleCut t).ncard * 3 ^ (D.actPairs t).ncard := by
  classical
  have := Fintype.ofFinite (Edge c)
  have := Fintype.ofFinite D.eqPairs
  set F := D.singleCut t
  set A := D.actPairs t
  let φ : (F → Bool) × (A → Fin 3) →
      (Edge c → Option Bool) × (D.eqPairs → Option (Fin 3)) := fun sr =>
    (fun f => if hf : f ∈ F then some (sr.1 ⟨f, hf⟩) else none,
      fun e => if he : e ∈ A then some (sr.2 ⟨e, he⟩) else none)
  refine (ncard_le_card_of_subset_range φ ?_).trans_eq ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [← D.accepted_branchingProgram N hG hclean_N] at hx
    obtain ⟨α, -, hα⟩ := D.exists_satisfies_of_isAcceptingPath N hG hclean_N
      ((D.branchingProgram N).isAcceptingPath_path hx)
    refine ⟨(F.domRestrict α, A.domRestrict (D.rectIdx · α)), ?_⟩
    dsimp only [φ]
    rw [hα t ht]
    ext f <;> simp only [stateAt, domRestrict_apply] <;> split_ifs <;> rfl
  · simp only [Nat.card_prod, Nat.card_fun, Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin]

omit hG hclean_N in
private theorem ncard_edges_last_le [Finite ι] :
    ((D.branchingProgram N).edges (Nat.card D.StepNode)).ncard ≤ 2 ^ N.readᶜ.ncard := by
  have hnewly : (D.branchingProgram N).newly (Nat.card D.StepNode) = N.readᶜ := by
    change (if Nat.card D.StepNode + 1 ≤ Nat.card D.StepNode then _ else univ) \
      (if Nat.card D.StepNode ≤ Nat.card D.StepNode then _ else univ) = _
    rw [ite_eq_right (Nat.not_succ_le_self _), ite_eq_left le_rfl, D.pastVerts_of_card_le le_rfl,
      compl_eq_univ_sdiff]
    rfl
  let φ : ((D.branchingProgram N).newly (Nat.card D.StepNode) → Bool) →
      ((Edge c → Option Bool) × (D.eqPairs → Option (Fin 3))) ×
        ((D.branchingProgram N).newly (Nat.card D.StepNode) → Bool) ×
        ((Edge c → Option Bool) × (D.eqPairs → Option (Fin 3))) := fun a =>
    ((fun _ => none, fun _ => none), a, (fun _ => none, fun _ => none))
  refine (ncard_le_card_of_subset_range φ ?_).trans_eq ?_
  · rintro ⟨m, a, m'⟩ ⟨β, y, rfl, rfl, -, -, -⟩
    exact ⟨a, by
      dsimp only [φ]
      rw [D.stateAt_of_card_le le_rfl, D.stateAt_of_card_le (Nat.le_succ _)]⟩
  · simp only [Nat.card_fun, Nat.card_coe_set_eq, hnewly,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

omit hG in
private theorem ncard_edges_step_le [Finite ι] (hdeg : (graph c).MaxDegreeLE 3)
    (hm : ∀ v, (N.readAt v).ncard ≤ 1) {t : ℕ} (ht : t < Nat.card D.StepNode) :
    ((D.branchingProgram N).edges t).ncard ≤
      24576 * (2 ^ (D.singleCut t).ncard * 3 ^ (D.actPairs t).ncard) := by
  classical
  have := Fintype.ofFinite (Edge c)
  have := Fintype.ofFinite D.eqPairs
  set x := D.stepLayout.symm ⟨t, ht⟩
  obtain ⟨_, hun, hdisj⟩ := D.pastVerts_succ_sdiff ht
  set E_touch : Set (Edge c) := (graph c).edgeCut (D.nodeVerts x)
  have htouch_le : E_touch.ncard ≤ 4 := by
    rcases x with u | e
    · dsimp only [E_touch, nodeVerts]
      rw [Multigraph.edgeCut_singleton _ loopless]
      exact (hdeg u.val).trans (by decide)
    · rw [show E_touch = {(D.pinA e).val, (D.pinB e).val, (D.pinC e).val, (D.pinD e).val} from
        D.edgeCut_pairVerts e]
      refine (ncard_insert_le _ _).trans <| Nat.add_le_add_right ((ncard_insert_le _ _).trans <|
        Nat.add_le_add_right ((ncard_insert_le _ _).trans <|
          Nat.add_le_add_right (ncard_singleton _).le 1) 1) 1
  set A_lost : Set D.eqPairs := D.actPairs t \ D.actPairs (t + 1)
  have hAlost_le : A_lost.ncard ≤ 4 :=
    (D.ncard_le_edgeCut_of_lost_pinBD hdisj.symm
      ((D.pairwiseDisjoint_actPairs t).subset sdiff_subset)
      (fun _ he => he.1.2.1) (fun _ he => he.1.2.2)
      (fun _ ⟨he_t, he_not⟩ ⟨hB₁, hD₁⟩ =>
        he_not ⟨lt_of_lt_of_le he_t.1 (Nat.le_succ t),
          by rwa [hun, union_comm], by rwa [hun, union_comm]⟩)).trans htouch_le
  set E_unmask : Set (Edge c) := ⋃ e ∈ A_lost, ({(D.pinB e).val, (D.pinD e).val} : Set (Edge c))
  have hEunmask_le : E_unmask.ncard ≤ 8 := by
    have hsub : E_unmask ⊆ ((fun e => (D.pinB e).val) '' A_lost) ∪
        ((fun e => (D.pinD e).val) '' A_lost) :=
      iUnion₂_subset fun e he _ hg => hg.elim (· ▸ .inl ⟨e, he, rfl⟩) (· ▸ .inr ⟨e, he, rfl⟩)
    have := (ncard_le_ncard hsub).trans ((ncard_union_le _ _).trans
      (Nat.add_le_add (ncard_image_le (toFinite _)) (ncard_image_le (toFinite _))))
    omega
  set E_extra : Set (Edge c) := E_touch ∪ E_unmask
  have hEextra_le : E_extra.ncard ≤ 12 := (ncard_union_le _ _).trans (by omega)
  set A_gain : Set D.eqPairs := D.actPairs (t + 1) \ D.actPairs t
  have hAgain_le : A_gain.ncard ≤ 1 :=
    (ncard_le_ncard (s := A_gain) (t := {e | (.inr e : D.StepNode) = x}) fun e ⟨h1, h0⟩ =>
      (D.stepLayout.initial_succ ht ▸ h1.1).resolve_right fun ht' =>
        h0 (D.mem_actPairs_of_le (Nat.le_succ t) h1 ht')).trans
      (ncard_le_one_iff_subsingleton.mpr fun _ ha _ hb => Sum.inr_injective (ha.trans hb.symm))
  have hpersist_single {f : Edge c} (hf₁ : f ∈ D.singleCut (t + 1)) (hnot_ex : f ∉ E_extra) :
      f ∈ D.singleCut t :=
    ⟨((graph c).edgeCut_union_subset _ _ (hun ▸ hf₁.1)).resolve_left (hnot_ex ∘ .inl), fun hM =>
      let ⟨e', he'_t, hmem⟩ := mem_iUnion₂.mp hM
      if he'_1 : e' ∈ D.actPairs (t + 1) then hf₁.2 (mem_biUnion he'_1 hmem)
      else hnot_ex (.inr (mem_biUnion ⟨he'_t, he'_1⟩ hmem))⟩
  set F := D.singleCut t
  set A := D.actPairs t
  set Nw := (D.branchingProgram N).newly t
  let Dom := ((F → Bool) × (A → Fin 3)) × (E_extra → Bool) × (Nw → Bool) × (A_gain → Fin 3)
  let ψ : Dom → ((Edge c → Option Bool) × (D.eqPairs → Option (Fin 3))) ×
      (Nw → Bool) × ((Edge c → Option Bool) × (D.eqPairs → Option (Fin 3))) :=
    fun ⟨⟨fs, ar⟩, ex, nw, gn⟩ =>
      ((fun f => if hf : f ∈ F then some (fs ⟨f, hf⟩) else none,
          fun e => if he : e ∈ A then some (ar ⟨e, he⟩) else none),
        nw,
        (fun f =>
            if hf₁ : f ∈ D.singleCut (t + 1) then
              if hex : f ∈ E_extra then some (ex ⟨f, hex⟩)
              else some (fs ⟨f, hpersist_single hf₁ hex⟩)
            else none,
          fun e =>
            if he₁ : e ∈ D.actPairs (t + 1) then
              if he₀ : e ∈ A then some (ar ⟨e, he₀⟩)
              else some (gn ⟨e, ⟨he₁, he₀⟩⟩)
            else none))
  have hsub : (D.branchingProgram N).edges t ⊆ range ψ := by
    rintro ⟨m, a, m'⟩ ⟨β, y, rfl, rfl, ha, -, -⟩
    refine ⟨((F.domRestrict β, A.domRestrict (D.rectIdx · β)),
      E_extra.domRestrict β, a, A_gain.domRestrict (D.rectIdx · β)), ?_⟩
    subst ha
    dsimp only [ψ]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;>
      ext f <;> simp only [stateAt, domRestrict_apply] <;> split_ifs <;> rfl
  have hNw_le : Nw.ncard ≤ 1 := D.ncard_newly_le N hclean_N hm ht
  calc ((D.branchingProgram N).edges t).ncard
      ≤ Nat.card Dom := ncard_le_card_of_subset_range ψ hsub
    _ = (2 ^ F.ncard * 3 ^ A.ncard) * (2 ^ E_extra.ncard * (2 ^ Nw.ncard * 3 ^ A_gain.ncard)) := by
        dsimp only [Dom]
        simp only [Nat.card_prod, Nat.card_fun, Nat.card_coe_set_eq,
          Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
          Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin]
    _ ≤ (2 ^ F.ncard * 3 ^ A.ncard) * (2 ^ 12 * (2 ^ 1 * 3 ^ 1)) := by gcongr
    _ = 24576 * (2 ^ F.ncard * 3 ^ A.ncard) := by ring

omit hG in
theorem size_branchingProgram_le [Finite ι] (hdeg : (graph c).MaxDegreeLE 3)
    (hm : ∀ v, (N.readAt v).ncard ≤ 1) {B_sup : ℝ}
    (hsup : ∀ s : ℕ,
      let P := D.Q.quotient.pairNodeVerts D.M D.M D.score (D.pairLay.initial s)
      ((D.Q.quotient.edgeCut P).ncard : ℝ) -
          (2 - Real.logb 2 3) *
            ((D.Q.quotient.activeCleanPairs D.M D.M D.score P).ncard : ℝ) ≤ B_sup) :
    ((D.branchingProgram N).size : ℝ) ≤
      24576 * (Nat.card (Vertex c) : ℝ) *
        (2 : ℝ) ^ (B_sup + 6 * Nat.log 2 (Nat.card (Vertex c))) +
      (2 : ℝ) ^ N.readᶜ.ncard := by
  rw [ReadOnceNBP.size, show (D.branchingProgram N).length = Nat.card D.StepNode + 1 from rfl,
    Finset.sum_range_succ, Nat.cast_add, Nat.cast_sum]
  refine add_le_add ?_ (by exact_mod_cast D.ncard_edges_last_le N)
  calc ∑ t ∈ Finset.range (Nat.card D.StepNode), (((D.branchingProgram N).edges t).ncard : ℝ)
      ≤ ∑ _t ∈ Finset.range (Nat.card D.StepNode),
          24576 * (2 : ℝ) ^ (B_sup + 6 * Nat.log 2 (Nat.card (Vertex c))) :=
        Finset.sum_le_sum fun t ht =>
          (show (((D.branchingProgram N).edges t).ncard : ℝ) ≤
              24576 * ((2 ^ (D.singleCut t).ncard * 3 ^ (D.actPairs t).ncard : ℕ) : ℝ) by
            exact_mod_cast D.ncard_edges_step_le N hclean_N hdeg hm (Finset.mem_range.mp ht)).trans
            (mul_le_mul_of_nonneg_left (D.state_count_le_rpow hsup t) (by norm_num))
    _ = 24576 * (Nat.card D.StepNode : ℝ) *
          (2 : ℝ) ^ (B_sup + 6 * Nat.log 2 (Nat.card (Vertex c))) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ 24576 * (Nat.card (Vertex c) : ℝ) *
          (2 : ℝ) ^ (B_sup + 6 * Nat.log 2 (Nat.card (Vertex c))) := by
        have : (Nat.card D.StepNode : ℝ) ≤ Nat.card (Vertex c) := by
          exact_mod_cast D.card_stepNode_le
        gcongr

omit hG in
/-- Exponential bound on `(K - 1)² · (D.branchingProgram N).size` from an effective-cut bound. -/
theorem mul_size_branchingProgram_le_rpow [Finite ι]
    (hV_pos : 1 ≤ Nat.card (Vertex c)) (hdeg : (graph c).MaxDegreeLE 3)
    (hm : ∀ v, (N.readAt v).ncard ≤ 1) {K : ℕ}
    (hu : 2 ^ N.readᶜ.ncard ≤ K) {B_sup : ℝ}
    (hsup : ∀ s : ℕ,
      let P := D.Q.quotient.pairNodeVerts D.M D.M D.score (D.pairLay.initial s)
      ((D.Q.quotient.edgeCut P).ncard : ℝ) -
          (2 - Real.logb 2 3) *
            ((D.Q.quotient.activeCleanPairs D.M D.M D.score P).ncard : ℝ) ≤ B_sup) :
    (((K - 1) ^ 2 * (D.branchingProgram N).size : ℕ) : ℝ) ≤
      (2 : ℝ) ^
        (max 0 B_sup + 15 + 3 * Real.logb 2 K + 7 * Real.logb 2 (Nat.card (Vertex c))) := by
  set V := Nat.card (Vertex c)
  set B' := max 0 B_sup
  have hsize := D.size_branchingProgram_le N hclean_N hdeg hm
    fun s => (hsup s).trans (le_max_right 0 B_sup)
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV_pos
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_two_pow.trans hu
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (B' + 6 * Nat.log 2 V) :=
    Real.one_le_rpow (by norm_num) (add_nonneg (le_max_left 0 B_sup) (by positivity))
  have hhu : (2 : ℝ) ^ N.readᶜ.ncard ≤ K := by exact_mod_cast hu
  have hsize' : ((D.branchingProgram N).size : ℝ) ≤
      24577 * K * V * (2 : ℝ) ^ (B' + 6 * Nat.log 2 V) := by
    have h1 : (K : ℝ) ≤ K * (V * (2 : ℝ) ^ (B' + 6 * Nat.log 2 V)) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hV1 hpow1)
    have h2 : 24576 * (V : ℝ) * (2 : ℝ) ^ (B' + 6 * Nat.log 2 V) ≤
        24576 * (V : ℝ) * (2 : ℝ) ^ (B' + 6 * Nat.log 2 V) * K :=
      le_mul_of_one_le_right (by positivity) hK1
    linarith only [hsize, hhu, h1, h2]
  have hKsq : (((K - 1 : ℕ) ^ 2 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le K 1) 2
  have hprod : (((K - 1) ^ 2 * (D.branchingProgram N).size : ℕ) : ℝ) ≤
      24577 * (K : ℝ) ^ 3 * V * (2 : ℝ) ^ (B' + 6 * Nat.log 2 V) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hKsq hsize' (by positivity) (by positivity)).trans_eq (by ring)
  have h15 : (24577 : ℝ) ≤ (2 : ℝ) ^ (15 : ℝ) := by norm_num
  have hV_pow : (2 : ℝ) ^ Nat.log 2 V ≤ V := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  refine hprod.trans ?_
  rw [Real.logb, Real.logb]
  real_log [h15, hV_pow]

end NetworkProps

/-- Bound squared correlation of `c` with `BitString.quadForm Q` via `D.branchingProgram`. -/
theorem sq_correlation_quadForm_le {n : ℕ} {c : Circuit σ n 1}
    {I : Interpretation σ Bool} (D : U2PairData c I) (Acc : Set Bool)
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) {e B_sup : ℝ}
    (hQ : ∀ U : Set (Fin n), U.ncard = n / 2 → ((n / 2 : ℕ) : ℝ) ≤ (Q + Qᵀ).cutRank U + e)
    (hread : n / 2 ≤ (network c I fun _ => Acc).read.ncard)
    (hsup : ∀ s : ℕ,
      let P := D.Q.quotient.pairNodeVerts D.M D.M D.score (D.pairLay.initial s)
      ((D.Q.quotient.edgeCut P).ncard : ℝ) -
          (2 - Real.logb 2 3) *
            ((D.Q.quotient.activeCleanPairs D.M D.M D.score P).ncard : ℝ) ≤ B_sup) :
    correlation {x | BitString.quadForm Q x} {x | c.eval I x 0 ∈ Acc} ^ 2 ≤
      (2 : ℝ) ^ (B_sup - (n : ℝ) / 2 + 6 * Nat.log 2 (Nat.card (Vertex c)) + e + 3 / 2) := by
  classical
  set N₁ := network c I fun _ => Acc
  set N₀ := network c I fun _ => Accᶜ
  have hclean (A : Set Bool) (v : Vertex c) (hv : IsCleanVertex v) :
      (∀ x α, (network c I fun _ => A).Constraint v x α ↔
        Constraint I (fun _ => univ) v (fun _ => false) α) ∧
      (network c I fun _ => A).readAt v = ∅ :=
    ⟨constraint_iff_of_isCleanVertex I _ hv, readAt_eq_empty_of_isCleanVertex I _ hv⟩
  obtain ⟨t, ht, hX⟩ :=
    D.exists_ncard_revealed_eq N₁ (hclean Acc) (ncard_readAt_le I _) hread
  have htP : t ≤ (D.branchingProgram N₁).length := Nat.le_succ_of_le ht
  have hpath (A : Set Bool) :
      ((fun x => (D.branchingProgram (network c I fun _ => A)).path x t) ''
        (D.branchingProgram (network c I fun _ => A)).accepted).ncard ≤
        2 ^ (D.singleCut t).ncard * 3 ^ (D.actPairs t).ncard :=
    (D.accepted_branchingProgram _ rfl (hclean A)).symm ▸ D.ncard_image_path_le _ rfl (hclean A) htP
  have H := (sq_correlation_quadForm_mul_le_of_branchingPrograms Q _ (D.branchingProgram N₁)
      (D.branchingProgram N₀)
      (D.unambiguous_branchingProgram N₁ rfl (hclean Acc) fun _ _ _ => satisfies_unique)
      (D.unambiguous_branchingProgram N₀ rfl (hclean Accᶜ) fun _ _ _ => satisfies_unique)
      ((D.accepted_branchingProgram N₁ rfl (hclean Acc)).trans (accepted_network_eq_eval I Acc c))
      ((D.accepted_branchingProgram N₀ rfl (hclean Accᶜ)).trans (accepted_network_eq_eval I Accᶜ c))
      htP htP rfl rfl).trans (show ((_ + _ : ℕ) : ℝ) ≤
        2 * ((2 ^ (D.singleCut t).ncard * 3 ^ (D.actPairs t).ncard : ℕ) : ℝ) by
          exact_mod_cast (Nat.add_le_add (hpath Acc) (hpath Accᶜ)).trans_eq (two_mul _).symm)
  have hmul : correlation {x | BitString.quadForm Q x} {x | c.eval I x 0 ∈ Acc} ^ 2 *
      2 ^ (Q + Qᵀ).cutRank ((D.branchingProgram N₁).revealed t) ≤
      (2 : ℝ) ^ (1 + B_sup + 6 * Nat.log 2 (Nat.card (Vertex c))) :=
    H.trans ((mul_le_mul_of_nonneg_left (D.state_count_le_rpow hsup t) two_pos.le).trans_eq <| by
      rw [add_assoc 1 B_sup _, Real.rpow_add two_pos 1, Real.rpow_one])
  refine ((le_div_iff₀ (by positivity)).mpr hmul).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (by
      cast_linarith [hQ ((D.branchingProgram N₁).revealed t) hX,
        show n ≤ 2 * (n / 2) + 1 by omega])

end U2PairData

end U2BranchingProgram

end Cslib.Circuits.Frontier.Compiler
