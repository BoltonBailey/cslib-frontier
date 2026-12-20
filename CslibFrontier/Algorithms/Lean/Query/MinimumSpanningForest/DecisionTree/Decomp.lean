/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.DecisionTree.Canonical
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Tactic.FinIndex
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Additive Decomposition of Optimal MSF Decision-Tree Depth

A step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), formalizing the additive
decomposition theory of Section 5.1 (pp. 25–26): Property 5.3 cut-vertex sufficiency
(`msfDecomposes_of_card_inter_le_one`), intra-block pruning and adversary lower bound (Lemma 5.4
and Lemma 5.5 binary additivity `optDepth_edgeUnion_eq_add`), general list decomposition
`optDepth_edgeUnionList_eq_sum` (Lemma 5.5), `sum_optDepth_le_optDepthMN` (Corollary 5.6, p. 26),
and the doubling inequality `two_mul_optDepthMN_le` (Corollary 5.7, p. 26).

## Main definitions

* `Cslib.Query.MinimumSpanningForest.edgeUnion`,
  `Cslib.Query.MinimumSpanningForest.edgeUnionList`: disjoint edge unions sharing a common vertex
  set `Fin n`.
* `Cslib.Query.MinimumSpanningForest.MSFDecomposes`,
  `Cslib.Query.MinimumSpanningForest.ValidDecomp`: components sharing at most one vertex whose
  optimal MSFs decompose independently (Property 5.3).

## Main results

* `Cslib.Query.MinimumSpanningForest.msfDecomposes_of_card_inter_le_one`: subgraphs sharing at
  most one vertex satisfy Property 5.3 (`MSFDecomposes`).
* `Cslib.Query.MinimumSpanningForest.optDepth_edgeUnion_eq_add`: binary additivity
  `optDepth (edgeUnion ends₁ ends₂) = optDepth ends₁ + optDepth ends₂` (Lemma 5.4 / Lemma 5.5).
* `Cslib.Query.MinimumSpanningForest.optDepth_edgeUnionList_eq_sum`: Lemma 5.5 of
  [PettieRamachandran2002].
* `Cslib.Query.MinimumSpanningForest.sum_optDepth_le_optDepthMN`: Corollary 5.6 of
  [PettieRamachandran2002] (Section 5.1, p. 26).
* `Cslib.Query.MinimumSpanningForest.two_mul_optDepthMN_le`: Corollary 5.7 of
  [PettieRamachandran2002], `2 * optDepthMN m n ≤ optDepthMN (2 * m) (2 * n)`.
-/

public section

namespace Cslib.Query.MinimumSpanningForest

/-! ## Disjoint Edge Unions and Property 5.3 -/

/-- Disjoint union on the same vertex set `Fin n` of edge-indexed multigraphs `ends₁` and
`ends₂`. -/
@[expose] def edgeUnion {e₁ e₂ n : ℕ} (ends₁ : Fin e₁ → Sym2 (Fin n))
    (ends₂ : Fin e₂ → Sym2 (Fin n)) : Fin (e₁ + e₂) → Sym2 (Fin n) :=
  fun i => if h : i.val < e₁ then ends₁ ⟨i.val, h⟩ else ends₂ ⟨i.val - e₁, by omega⟩

theorem edgeUnion_castAdd {e₁ e₂ n : ℕ} (ends₁ : Fin e₁ → Sym2 (Fin n))
    (ends₂ : Fin e₂ → Sym2 (Fin n)) (i : Fin e₁) :
    edgeUnion ends₁ ends₂ (Fin.castAdd e₂ i) = ends₁ i := by
  simp [edgeUnion]

theorem edgeUnion_natAdd {e₁ e₂ n : ℕ} (ends₁ : Fin e₁ → Sym2 (Fin n))
    (ends₂ : Fin e₂ → Sym2 (Fin n)) (j : Fin e₂) :
    edgeUnion ends₁ ends₂ (Fin.natAdd e₁ j) = ends₂ j := by
  simp [edgeUnion]

private def blockPerm {e₁ e₂ : ℕ} (p₁ : Equiv.Perm (Fin e₁)) (p₂ : Equiv.Perm (Fin e₂)) :
    Equiv.Perm (Fin (e₁ + e₂)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr p₁ p₂)).trans finSumFinEquiv

private theorem blockPerm_castAdd {e₁ e₂ : ℕ} (p₁ : Equiv.Perm (Fin e₁)) (p₂ : Equiv.Perm (Fin e₂))
    (i : Fin e₁) : blockPerm p₁ p₂ (Fin.castAdd e₂ i) = Fin.castAdd e₂ (p₁ i) := by
  simp [blockPerm]

private theorem blockPerm_natAdd {e₁ e₂ : ℕ} (p₁ : Equiv.Perm (Fin e₁)) (p₂ : Equiv.Perm (Fin e₂))
    (j : Fin e₂) : blockPerm p₁ p₂ (Fin.natAdd e₁ j) = Fin.natAdd e₁ (p₂ j) := by
  simp [blockPerm]

/-- Property 5.3 of [PettieRamachandran2002] for `(ends₁, ends₂)`: for every permutation on
`Fin (e₁ + e₂)`, `msf (edgeUnion ends₁ ends₂)` decomposes disjointly into the two component MSFs. -/
def MSFDecomposes {e₁ e₂ n : ℕ} (ends₁ : Fin e₁ → Sym2 (Fin n))
    (ends₂ : Fin e₂ → Sym2 (Fin n)) : Prop :=
  ∀ p : Equiv.Perm (Fin (e₁ + e₂)),
    Cslib.Multigraph.msf (edgeUnion ends₁ ends₂) p Finset.univ =
      (Cslib.Multigraph.msf ends₁ (fun i => p (Fin.castAdd e₂ i)) Finset.univ).map
          ⟨Fin.castAdd e₂, Fin.castAdd_injective _ _⟩ ∪
        (Cslib.Multigraph.msf ends₂ (fun j => p (Fin.natAdd e₁ j)) Finset.univ).map
          ⟨Fin.natAdd e₁, Fin.natAdd_injective _ _⟩

theorem msfDecomposes_iff {e₁ e₂ n : ℕ} (ends₁ : Fin e₁ → Sym2 (Fin n))
    (ends₂ : Fin e₂ → Sym2 (Fin n)) :
    MSFDecomposes ends₁ ends₂ ↔ ∀ p : Equiv.Perm (Fin (e₁ + e₂)),
      Cslib.Multigraph.msf (edgeUnion ends₁ ends₂) p Finset.univ =
        (Cslib.Multigraph.msf ends₁ (fun i => p (Fin.castAdd e₂ i)) Finset.univ).map
            ⟨Fin.castAdd e₂, Fin.castAdd_injective _ _⟩ ∪
          (Cslib.Multigraph.msf ends₂ (fun j => p (Fin.natAdd e₁ j)) Finset.univ).map
            ⟨Fin.natAdd e₁, Fin.natAdd_injective _ _⟩ :=
  Iff.rfl

private theorem joins_inter_eq {E V : Type*} (ends : E → Sym2 V)
    (E₁ E₂ S : Set E) (V₁ V₂ : Set V)
    (hcover : ∀ e ∈ S, e ∈ E₁ ∨ e ∈ E₂)
    (hV₁ : ∀ e ∈ E₁, ∀ v ∈ ends e, v ∈ V₁)
    (hV₂ : ∀ e ∈ E₂, ∀ v ∈ ends e, v ∈ V₂)
    (hinter : (V₁ ∩ V₂).Subsingleton)
    {u v : V} (hu : u ∈ V₁) (hv : v ∈ V₁) :
    Cslib.Multigraph.Joins ends S u v ↔ Cslib.Multigraph.Joins ends (S ∩ E₁) u v := by
  classical
  refine ⟨fun hc => ?_, Cslib.Multigraph.Joins.mono Set.inter_subset_left⟩
  let z : V := if hne : (V₁ ∩ V₂).Nonempty then hne.some else u
  let proj : V → V := fun x => if x ∈ V₁ then x else z
  have hp_eq : ∀ x ∈ V₂, proj x = z := fun x hx₂ => by
    by_cases hx₁ : x ∈ V₁
    · have hne : (V₁ ∩ V₂).Nonempty := ⟨x, hx₁, hx₂⟩
      simpa [proj, z, hx₁, hne] using hinter ⟨hx₁, hx₂⟩ hne.some_mem
    · simp [proj, hx₁]
  simpa [proj, hu, hv] using Cslib.Multigraph.Joins.lift proj (fun e heS a b hab =>
    (hcover e heS).elim
      (fun he₁ => by
        simp only [proj, hV₁ e he₁ a (hab ▸ Sym2.mem_mk_left a b),
          hV₁ e he₁ b (hab ▸ Sym2.mem_mk_right a b), ↓reduceIte]
        exact Cslib.Multigraph.Joins.of_mem ⟨heS, he₁⟩ hab)
      (fun he₂ => by
        rw [hp_eq a (hV₂ e he₂ a (hab ▸ Sym2.mem_mk_left a b)),
          hp_eq b (hV₂ e he₂ b (hab ▸ Sym2.mem_mk_right a b))])) hc

private theorem joins_emb_iff {E₁ E₂ V : Type*} (ends₁ : E₁ → Sym2 V) (ends₂ : E₂ → Sym2 V)
    (ι : E₁ → E₂) (hEnds : ∀ i : E₁, ends₂ (ι i) = ends₁ i)
    (V₁ V₂ : Set V)
    (hV₁ : ∀ i : E₁, ∀ v ∈ ends₁ i, v ∈ V₁)
    (hV₂ : ∀ e : E₂, e ∉ Set.range ι → ∀ v ∈ ends₂ e, v ∈ V₂)
    (hinter : (V₁ ∩ V₂).Subsingleton)
    (S : Set E₂) {u v : V} (hu : u ∈ V₁) (hv : v ∈ V₁) :
    Cslib.Multigraph.Joins ends₂ S u v ↔ Cslib.Multigraph.Joins ends₁ (ι ⁻¹' S) u v := by
  rw [joins_inter_eq ends₂ (Set.range ι) (Set.range ι)ᶜ S V₁ V₂
    (fun e _ => em (e ∈ Set.range ι))
    (fun _ ⟨i, hi⟩ v hv => hV₁ i v (hEnds i ▸ hi ▸ hv)) hV₂ hinter hu hv]
  exact ⟨Cslib.Multigraph.Joins.lift id fun _ ⟨heS, i, hi⟩ _ _ hab =>
      Cslib.Multigraph.Joins.of_mem (hi ▸ heS) (hEnds i ▸ hi ▸ hab),
    Cslib.Multigraph.Joins.lift id fun i hi _ _ hab =>
      Cslib.Multigraph.Joins.of_mem ⟨hi, i, rfl⟩ (hab ▸ hEnds i)⟩

private theorem mem_msf_emb_iff {E₁ E₂ V W : Type*} [Fintype E₁] [Fintype E₂] [LinearOrder W]
    (ends₁ : E₁ → Sym2 V) (ends₂ : E₂ → Sym2 V)
    (ι : E₁ → E₂) (hEnds : ∀ i : E₁, ends₂ (ι i) = ends₁ i)
    (V₁ V₂ : Set V)
    (hV₁ : ∀ i : E₁, ∀ v ∈ ends₁ i, v ∈ V₁)
    (hV₂ : ∀ e : E₂, e ∉ Set.range ι → ∀ v ∈ ends₂ e, v ∈ V₂)
    (hinter : (V₁ ∩ V₂).Subsingleton)
    (w : E₂ → W) (i : E₁) :
    ι i ∈ Cslib.Multigraph.msf ends₂ w Finset.univ ↔
      i ∈ Cslib.Multigraph.msf ends₁ (w ∘ ι) Finset.univ := by
  induction hi : ends₁ i using Sym2.ind with
  | _ a b =>
    have hconn := joins_emb_iff ends₁ ends₂ ι hEnds V₁ V₂ hV₁ hV₂ hinter
      {f | f ∈ (Finset.univ : Finset E₂) ∧ w f < w (ι i)}
      (hV₁ i a (hi ▸ Sym2.mem_mk_left a b)) (hV₁ i b (hi ▸ Sym2.mem_mk_right a b))
    rw [Cslib.Multigraph.mem_msf_iff w ((hEnds i).trans hi),
      Cslib.Multigraph.mem_msf_iff (w ∘ ι) hi, hconn]
    simp

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), Property 5.3 (§5.1, p. 25):
if vertex supports `V₁`, `V₂` share at most one vertex, then `MSFDecomposes ends₁ ends₂` holds. -/
theorem msfDecomposes_of_card_inter_le_one {e₁ e₂ n : ℕ}
    (ends₁ : Fin e₁ → Sym2 (Fin n)) (ends₂ : Fin e₂ → Sym2 (Fin n))
    (V₁ V₂ : Finset (Fin n))
    (hV₁ : ∀ i : Fin e₁, ∀ v ∈ ends₁ i, v ∈ V₁)
    (hV₂ : ∀ j : Fin e₂, ∀ v ∈ ends₂ j, v ∈ V₂)
    (hinter : (V₁ ∩ V₂).card ≤ 1) :
    MSFDecomposes ends₁ ends₂ := fun p => by
  have hsub12 : ((V₁ : Set (Fin n)) ∩ (V₂ : Set (Fin n))).Subsingleton := fun x hx y hy =>
    Finset.card_le_one.mp hinter x (Finset.mem_inter.mpr hx) y (Finset.mem_inter.mpr hy)
  ext e
  refine Fin.addCases (fun i => ?_) (fun j => ?_) e
  · rw [mem_msf_emb_iff ends₁ (edgeUnion ends₁ ends₂) (Fin.castAdd e₂) (edgeUnion_castAdd _ _)
        V₁ V₂ hV₁ (Fin.addCases (fun i h => absurd ⟨i, rfl⟩ h)
          (fun j _ v hv => hV₂ j v (by simpa [edgeUnion_natAdd] using hv)))
        hsub12 p i]
    simp [Function.comp_def, fun j => (Fin.castAdd_ne_natAdd i j).symm]
  · rw [mem_msf_emb_iff ends₂ (edgeUnion ends₁ ends₂) (Fin.natAdd e₁) (edgeUnion_natAdd _ _)
        V₂ V₁ hV₂ (Fin.addCases (fun i _ v hv => hV₁ i v (by simpa [edgeUnion_castAdd] using hv))
          (fun j h => absurd ⟨j, rfl⟩ h))
        (Set.inter_comm (V₁ : Set (Fin n)) V₂ ▸ hsub12) p j]
    simp [Function.comp_def, fun i => Fin.castAdd_ne_natAdd i j]

/-! ## Intra-Block Pruning, Adversary Lower Bound, and Grafting -/

/-- Prune inter-component comparisons on block-ordered permutations
([PettieRamachandran2002], Lemma 5.4). -/
def MSFTree.restrictBlock (e₁ e₂ : ℕ) {α : Type} :
    MSFTree (e₁ + e₂) α → MSFTree (e₁ + e₂) α
  | .leaf a => .leaf a
  | .node i j l r =>
    if i.val < e₁ ∧ e₁ ≤ j.val then l.restrictBlock e₁ e₂
    else if e₁ ≤ i.val ∧ j.val < e₁ then r.restrictBlock e₁ e₂
    else .node i j (l.restrictBlock e₁ e₂) (r.restrictBlock e₁ e₂)

/-- Predicate asserting all internal comparisons stay within block `[0, e₁)` or `[e₁, e₁ + e₂)`. -/
def MSFTree.IsIntraBlock (e₁ e₂ : ℕ) {α : Type} : MSFTree (e₁ + e₂) α → Prop
  | .leaf _ => True
  | .node i j l r =>
    ((i.val < e₁ ∧ j.val < e₁) ∨ (e₁ ≤ i.val ∧ e₁ ≤ j.val)) ∧
      l.IsIntraBlock e₁ e₂ ∧ r.IsIntraBlock e₁ e₂

theorem MSFTree.restrictBlock_isIntraBlock {e₁ e₂ : ℕ} {α : Type} (T : MSFTree (e₁ + e₂) α) :
    (T.restrictBlock e₁ e₂).IsIntraBlock e₁ e₂ := by
  induction T with
  | leaf _ => trivial
  | node i j l r ihl ihr =>
    dsimp only [MSFTree.restrictBlock]
    split_ifs <;> first | exact ihl | exact ihr | exact ⟨by omega, ihl, ihr⟩

theorem MSFTree.restrictBlock_depth_le {e₁ e₂ : ℕ} {α : Type} (T : MSFTree (e₁ + e₂) α) :
    (T.restrictBlock e₁ e₂).depth ≤ T.depth := by
  induction T with
  | leaf _ => rfl
  | node i j l r ihl ihr =>
    dsimp only [MSFTree.restrictBlock]
    split_ifs <;> dsimp only [MSFTree.depth] <;> omega

private theorem blockPerm_val_lt {e₁ e₂ : ℕ} (p₁ : Equiv.Perm (Fin e₁))
    (p₂ : Equiv.Perm (Fin e₂)) {i j : Fin (e₁ + e₂)} (hi : i.val < e₁) (hj : e₁ ≤ j.val) :
    (blockPerm p₁ p₂ i).val < (blockPerm p₁ p₂ j).val := by
  have hie : Fin.castAdd e₂ ⟨i.val, hi⟩ = i := Fin.ext rfl
  have hje : Fin.natAdd e₁ ⟨j.val - e₁, by omega⟩ = j := Fin.ext (by simp; omega)
  rw [← hie, ← hje, blockPerm_castAdd, blockPerm_natAdd]
  fin_index

private theorem MSFTree.restrictBlock_eval {e₁ e₂ : ℕ} {α : Type} (T : MSFTree (e₁ + e₂) α)
    (p₁ : Equiv.Perm (Fin e₁)) (p₂ : Equiv.Perm (Fin e₂)) :
    (T.restrictBlock e₁ e₂).eval (blockPerm p₁ p₂) = T.eval (blockPerm p₁ p₂) := by
  induction T with
  | leaf _ => rfl
  | node i j l r ihl ihr =>
    dsimp only [MSFTree.restrictBlock]
    split_ifs with h1 h2
    · simpa only [MSFTree.eval, blockPerm_val_lt p₁ p₂ h1.1 h1.2, ↓reduceIte] using ihl
    · simpa only [MSFTree.eval, not_lt_of_gt (blockPerm_val_lt p₁ p₂ h2.2 h2.1), ↓reduceIte]
        using ihr
    · simp only [MSFTree.eval, ihl, ihr]

theorem MSFTree.IsIntraBlock.mapLeaves {e₁ e₂ : ℕ} {α β : Type} {f : α → β} :
    ∀ {T : MSFTree (e₁ + e₂) α}, T.IsIntraBlock e₁ e₂ →
      (T.mapLeaves f).IsIntraBlock e₁ e₂
  | .leaf _, _ => trivial
  | .node _ _ _ _, ⟨hblk, hl, hr⟩ => ⟨hblk, hl.mapLeaves, hr.mapLeaves⟩

private theorem adversary_branch {e eQ eR : ℕ} {α αQ : Type}
    {fQ : Equiv.Perm (Fin eQ) → αQ}
    {combine : Equiv.Perm (Fin eQ) → Equiv.Perm (Fin eR) → Equiv.Perm (Fin e)}
    {target : Equiv.Perm (Fin eQ) → Equiv.Perm (Fin eR) → α}
    {Q : Finset (Equiv.Perm (Fin eQ))} {R : Finset (Equiv.Perm (Fin eR))}
    (hQ : Q.Nonempty) {i j : Fin e} (i' j' : Fin eQ) {l r : MSFTree e α} {other : ℕ}
    (hbr : ∀ q s, (combine q s i).val < (combine q s j).val ↔ (q i').val < (q j').val)
    (hAg : ∀ q ∈ Q, ∀ s ∈ R, (MSFTree.node i j l r).eval (combine q s) = target q s)
    (hL_rec : ∀ P' : Finset (Equiv.Perm (Fin eQ)), P'.Nonempty →
      (∀ q ∈ P', ∀ s ∈ R, l.eval (combine q s) = target q s) →
      optDepthOn fQ P' + other ≤ l.depth)
    (hR_rec : ∀ P' : Finset (Equiv.Perm (Fin eQ)), P'.Nonempty →
      (∀ q ∈ P', ∀ s ∈ R, r.eval (combine q s) = target q s) →
      optDepthOn fQ P' + other ≤ r.depth) :
    optDepthOn fQ Q + other ≤ 1 + max l.depth r.depth := by
  have hL_eval : ∀ P' ⊆ Q, (∀ q ∈ P', (q i').val < (q j').val) →
      ∀ q ∈ P', ∀ s ∈ R, l.eval (combine q s) = target q s := fun P' hsub hlt q hq s hs => by
    simpa [MSFTree.eval, (hbr q s).mpr (hlt q hq)] using hAg q (hsub hq) s hs
  have hR_eval : ∀ P' ⊆ Q, (∀ q ∈ P', ¬ (q i').val < (q j').val) →
      ∀ q ∈ P', ∀ s ∈ R, r.eval (combine q s) = target q s := fun P' hsub hge q hq s hs => by
    simpa [MSFTree.eval, mt (hbr q s).mp (hge q hq)] using hAg q (hsub hq) s hs
  let PL := Q.filter fun p => decide ((p i').val < (p j').val)
  let PR := Q.filter fun p => !decide ((p i').val < (p j').val)
  by_cases hL : PL.Nonempty
  · by_cases hR : PR.Nonempty
    · have := hL_rec PL hL (hL_eval PL (Finset.filter_subset _ _) fun _ hp =>
        of_decide_eq_true (Finset.mem_filter.mp hp).2)
      have := hR_rec PR hR (hR_eval PR (Finset.filter_subset _ _) fun _ hp => by
        simpa using (Finset.mem_filter.mp hp).2)
      obtain ⟨TL, hAgL, hdL⟩ := exists_opt_msfTree fQ PL
      obtain ⟨TR, hAgR, hdR⟩ := exists_opt_msfTree fQ PR
      have hoptQ : optDepthOn fQ Q ≤ 1 + max (optDepthOn fQ PL) (optDepthOn fQ PR) := by
        rw [← hdL, ← hdR]
        exact optDepthOn_le_of_agrees (T := .node i' j' TL TR)
          ((MSFTree.agreesOn_iff _ _ _).mpr fun p hp => by
            dsimp only [MSFTree.eval]
            split_ifs with hlt
            · exact (MSFTree.agreesOn_iff _ _ _).mp hAgL p
                (Finset.mem_filter.mpr ⟨hp, decide_eq_true hlt⟩)
            · exact (MSFTree.agreesOn_iff _ _ _).mp hAgR p
                (Finset.mem_filter.mpr ⟨hp, by simp [hlt]⟩))
      omega
    · have := hL_rec Q hQ (hL_eval Q Finset.Subset.rfl fun p hp => by_contra fun hnot =>
        hR ⟨p, Finset.mem_filter.mpr ⟨hp, by simp [hnot]⟩⟩)
      omega
  · have := hR_rec Q hQ (hR_eval Q Finset.Subset.rfl fun p hp hlt =>
      hL ⟨p, Finset.mem_filter.mpr ⟨hp, decide_eq_true hlt⟩⟩)
    omega

private theorem adversary_pair {e₁ e₂ : ℕ} {α₁ α₂ : Type}
    (f₁ : Equiv.Perm (Fin e₁) → α₁) (f₂ : Equiv.Perm (Fin e₂) → α₂)
    (T : MSFTree (e₁ + e₂) (α₁ × α₂)) (hintra : T.IsIntraBlock e₁ e₂)
    {P₁ : Finset (Equiv.Perm (Fin e₁))} {P₂ : Finset (Equiv.Perm (Fin e₂))}
    (hP₁ : P₁.Nonempty) (hP₂ : P₂.Nonempty)
    (hAg : ∀ p₁ ∈ P₁, ∀ p₂ ∈ P₂, T.eval (blockPerm p₁ p₂) = (f₁ p₁, f₂ p₂)) :
    optDepthOn f₁ P₁ + optDepthOn f₂ P₂ ≤ T.depth := by
  induction T generalizing P₁ P₂ with
  | leaf ans =>
    have h1 := optDepthOn_le_of_agrees (f := f₁) (P := P₁) (T := .leaf ans.1)
      ((MSFTree.agreesOn_iff _ _ _).mpr fun p₁ hp₁ => by
        simpa [MSFTree.eval] using congrArg Prod.fst (hAg p₁ hp₁ hP₂.choose hP₂.choose_spec))
    have h2 := optDepthOn_le_of_agrees (f := f₂) (P := P₂) (T := .leaf ans.2)
      ((MSFTree.agreesOn_iff _ _ _).mpr fun p₂ hp₂ => by
        simpa [MSFTree.eval] using congrArg Prod.snd (hAg hP₁.choose hP₁.choose_spec p₂ hp₂))
    dsimp only [MSFTree.depth] at h1 h2 ⊢
    omega
  | node i j l r ihl ihr =>
    obtain ⟨hblk, hl, hr⟩ := hintra
    dsimp only [MSFTree.depth]
    induction i using Fin.addCases with
    | left i₁ =>
      induction j using Fin.addCases with
      | left j₁ =>
        exact adversary_branch hP₁ i₁ j₁ (fun p₁ p₂ => by simp [blockPerm_castAdd]) hAg
          (fun _ hP' => ihl hl hP' hP₂) (fun _ hP' => ihr hr hP' hP₂)
      | right j₂ => fin_index
    | right i₂ =>
      induction j using Fin.addCases with
      | left j₁ => fin_index
      | right j₂ =>
        rw [Nat.add_comm]
        exact adversary_branch (combine := fun p₂ p₁ => blockPerm p₁ p₂) hP₂ i₂ j₂
          (fun p₂ p₁ => by simp [blockPerm_natAdd]) (fun p₂ hp₂ p₁ hp₁ => hAg p₁ hp₁ p₂ hp₂)
          (fun _ hP' h => Nat.add_comm _ _ ▸ ihl hl hP₁ hP' fun p₁ hp₁ p₂ hp₂ => h p₂ hp₂ p₁ hp₁)
          (fun _ hP' h => Nat.add_comm _ _ ▸ ihr hr hP₁ hP' fun p₁ hp₁ p₂ hp₂ => h p₂ hp₂ p₁ hp₁)

/-- Compose sequential decision trees for two components by grafting `T₂` onto every leaf of
`T₁`. -/
def graftTree {e₁ e₂ : ℕ} (T₁ : MSFDT e₁) (T₂ : MSFDT e₂) : MSFDT (e₁ + e₂) :=
  match T₁ with
  | .leaf A =>
    (T₂.mapLeaves fun B =>
      A.map ⟨Fin.castAdd e₂, Fin.castAdd_injective _ _⟩ ∪
        B.map ⟨Fin.natAdd e₁, Fin.natAdd_injective _ _⟩).liftEmb (Fin.natAdd e₁)
  | .node i j l r =>
    .node (Fin.castAdd e₂ i) (Fin.castAdd e₂ j) (graftTree l T₂) (graftTree r T₂)

theorem graftTree_depth_le {e₁ e₂ : ℕ} (T₁ : MSFDT e₁) (T₂ : MSFDT e₂) :
    (graftTree T₁ T₂).depth ≤ T₁.depth + T₂.depth := by
  induction T₁ with
  | leaf A => simp [graftTree, MSFTree.depth]
  | node i j l r ihl ihr =>
    simp only [graftTree, MSFTree.depth]
    omega

theorem graftTree_eval {e₁ e₂ : ℕ} (T₁ : MSFDT e₁) (T₂ : MSFDT e₂)
    (p : Equiv.Perm (Fin (e₁ + e₂))) :
    (graftTree T₁ T₂).eval p =
      (T₁.eval (orderPerm (fun i => p (Fin.castAdd e₂ i))
          (p.injective.comp (Fin.castAdd_injective _ _)))).map
          ⟨Fin.castAdd e₂, Fin.castAdd_injective _ _⟩ ∪
        (T₂.eval (orderPerm (fun j => p (Fin.natAdd e₁ j))
          (p.injective.comp (Fin.natAdd_injective _ _)))).map
          ⟨Fin.natAdd e₁, Fin.natAdd_injective _ _⟩ := by
  let p₂ := orderPerm (fun j => p (Fin.natAdd e₁ j))
    (p.injective.comp (Fin.natAdd_injective _ _))
  induction T₁ with
  | leaf A =>
    dsimp only [graftTree]
    rw [MSFTree.liftEmb_eval (Fin.natAdd e₁) _ p₂ p (fun a b => orderPerm_lt_iff _ _ a b),
      MSFTree.mapLeaves_eval]
    rfl
  | node i j l r ihl ihr =>
    simp only [graftTree, MSFTree.eval, ← Fin.lt_def, orderPerm_lt_iff]
    split_ifs
    exacts [ihl, ihr]

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), Lemma 5.5 (§5.1, p. 26):
binary additivity `T*(G₁ ∪ G₂) = T*(G₁) + T*(G₂)` under Property 5.3 (`MSFDecomposes`). -/
theorem optDepth_edgeUnion_eq_add {e₁ e₂ n : ℕ} (ends₁ : Fin e₁ → Sym2 (Fin n))
    (ends₂ : Fin e₂ → Sym2 (Fin n)) (h53 : MSFDecomposes ends₁ ends₂) :
    optDepth (edgeUnion ends₁ ends₂) = optDepth ends₁ + optDepth ends₂ := by
  classical
  have hlb : optDepth ends₁ + optDepth ends₂ ≤ optDepth (edgeUnion ends₁ ends₂) := by
    obtain ⟨T, hcorr, hd⟩ := exists_opt_msfDT (edgeUnion ends₁ ends₂)
    let splitF : Finset (Fin (e₁ + e₂)) → Finset (Fin e₁) × Finset (Fin e₂) := fun S =>
      (S.preimage (Fin.castAdd e₂) (Fin.castAdd_injective _ _).injOn,
       S.preimage (Fin.natAdd e₁) (Fin.natAdd_injective _ _).injOn)
    let Tr := (T.restrictBlock e₁ e₂).mapLeaves splitF
    have hAg : ∀ p₁ ∈ (Finset.univ : Finset (Equiv.Perm (Fin e₁))),
        ∀ p₂ ∈ (Finset.univ : Finset (Equiv.Perm (Fin e₂))),
        Tr.eval (blockPerm p₁ p₂) =
          (Cslib.Multigraph.msf ends₁ p₁ Finset.univ,
           Cslib.Multigraph.msf ends₂ p₂ Finset.univ) := fun p₁ _ p₂ _ => by
      dsimp only [Tr]
      rw [MSFTree.mapLeaves_eval, MSFTree.restrictBlock_eval,
        (MSFDT.correct_iff _ _).mp hcorr (blockPerm p₁ p₂), h53 (blockPerm p₁ p₂),
        msf_congr_lt ends₁ _ p₁ _ (fun _ _ => by simp only [blockPerm_castAdd, Fin.lt_def,
          Fin.val_castAdd]),
        msf_congr_lt ends₂ _ p₂ _ (fun _ _ => by simp only [blockPerm_natAdd, Fin.lt_def,
          Fin.val_natAdd, Nat.add_lt_add_iff_left])]
      ext1 <;> ext x <;>
        simp only [splitF, Finset.mem_preimage, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
      · simp [fun j => (Fin.castAdd_ne_natAdd x j).symm]
      · simp [fun i => Fin.castAdd_ne_natAdd i x]
    have hadv := adversary_pair _ _ Tr T.restrictBlock_isIntraBlock.mapLeaves
      Finset.univ_nonempty Finset.univ_nonempty hAg
    rw [optDepth_eq_optDepthOn, optDepth_eq_optDepthOn]
    exact hadv.trans (by simpa [Tr] using T.restrictBlock_depth_le.trans hd.le)
  have hub : optDepth (edgeUnion ends₁ ends₂) ≤ optDepth ends₁ + optDepth ends₂ := by
    obtain ⟨T₁, hcorr₁, hd₁⟩ := exists_opt_msfDT ends₁
    obtain ⟨T₂, hcorr₂, hd₂⟩ := exists_opt_msfDT ends₂
    have hcorr : MSFDT.Correct (edgeUnion ends₁ ends₂) (graftTree T₁ T₂) :=
      (MSFDT.correct_iff _ _).mpr fun p => by
        rw [graftTree_eval, (MSFDT.correct_iff _ _).mp hcorr₁ _,
          (MSFDT.correct_iff _ _).mp hcorr₂ _, h53 p,
          msf_congr_lt ends₁ _ _ _ (orderPerm_lt_iff _ _),
          msf_congr_lt ends₂ _ _ _ (orderPerm_lt_iff _ _)]
    exact (optDepth_le_of_correct hcorr).trans ((graftTree_depth_le T₁ T₂).trans (by omega))
  exact le_antisymm hub hlb

/-! ## List Decomposition, Lemma 5.5, Corollary 5.6, and Corollary 5.7 -/

/-- Total edge count across a list of component subgraphs (definitionally recursive on `cons`). -/
abbrev edgeCountList {n : ℕ} : List (Σ e, Fin e → Sym2 (Fin n)) → ℕ
  | [] => 0
  | c :: rest => c.1 + edgeCountList rest

theorem edgeCountList_eq_sum {n : ℕ} (Cs : List (Σ e, Fin e → Sym2 (Fin n))) :
    edgeCountList Cs = (Cs.map Sigma.fst).sum := by
  induction Cs with
  | nil => rfl
  | cons c rest ih => simp [edgeCountList, ih]

/-- Disjoint edge union of a list of edge-indexed subgraphs on common vertex set `Fin n`. -/
@[expose] def edgeUnionList {n : ℕ} :
    (Cs : List (Σ e, Fin e → Sym2 (Fin n))) → Fin (edgeCountList Cs) → Sym2 (Fin n)
  | [] => Fin.elim0
  | ⟨_, ends₁⟩ :: rest => edgeUnion ends₁ (edgeUnionList rest)

/-- Vertex support of an edge-indexed multigraph `ends : Fin e → Sym2 (Fin n)`. -/
@[expose] def compVerts {e n : ℕ} (ends : Fin e → Sym2 (Fin n)) : Finset (Fin n) :=
  Finset.univ.biUnion fun i => (ends i).toFinset

theorem ends_mem_compVerts {e n : ℕ} (ends : Fin e → Sym2 (Fin n)) (i : Fin e) :
    ∀ v ∈ ends i, v ∈ compVerts ends := fun v hv => by
  simp only [compVerts, Finset.mem_biUnion, Finset.mem_univ, Sym2.mem_toFinset, true_and]
  exact ⟨i, hv⟩

/-- Cumulative vertex support across a list of component subgraphs on `Fin n`. -/
@[expose] def compVertsList {n : ℕ} : List (Σ e, Fin e → Sym2 (Fin n)) → Finset (Fin n)
  | [] => ∅
  | c :: rest => compVerts c.2 ∪ compVertsList rest

theorem edgeUnionList_ends_mem_compVertsList {n : ℕ}
    (Cs : List (Σ e, Fin e → Sym2 (Fin n))) (i : Fin (edgeCountList Cs)) :
    ∀ v ∈ edgeUnionList Cs i, v ∈ compVertsList Cs := by
  induction Cs with
  | nil => exact Fin.elim0 i
  | cons c rest ih =>
    rcases c with ⟨e₁, ends₁⟩
    refine Fin.addCases (fun j v hv => ?_) (fun j v hv => ?_) i
    · exact Finset.mem_union_left _
        (ends_mem_compVerts ends₁ j v (by simpa [edgeUnionList, edgeUnion_castAdd] using hv))
    · exact Finset.mem_union_right _
        (ih j v (by simpa [edgeUnionList, edgeUnion_natAdd] using hv))

/-- Valid sequential Partition decomposition (Property 5.3 hypothesis of [PettieRamachandran2002]
in `cons` order): every component shares at most one vertex with the union of the rest. -/
def ValidDecomp {n : ℕ} : List (Σ e, Fin e → Sym2 (Fin n)) → Prop
  | [] => True
  | c :: rest => (compVerts c.2 ∩ compVertsList rest).card ≤ 1 ∧ ValidDecomp rest

@[simp]
theorem validDecomp_nil {n : ℕ} : ValidDecomp ([] : List (Σ e, Fin e → Sym2 (Fin n))) := trivial

theorem validDecomp_cons {n : ℕ} (c : Σ e, Fin e → Sym2 (Fin n))
    (rest : List (Σ e, Fin e → Sym2 (Fin n))) :
    ValidDecomp (c :: rest) ↔ (compVerts c.2 ∩ compVertsList rest).card ≤ 1 ∧ ValidDecomp rest :=
  Iff.rfl

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), Lemma 5.5 (§5.1, p. 26):
for any valid Property 5.3 decomposition `Cs`,
`optDepth (edgeUnionList Cs) = ∑ c ∈ Cs, optDepth c.2`. -/
theorem optDepth_edgeUnionList_eq_sum {n : ℕ}
    (Cs : List (Σ e, Fin e → Sym2 (Fin n))) (h : ValidDecomp Cs) :
    optDepth (edgeUnionList Cs) = (Cs.map fun c => optDepth c.2).sum := by
  induction Cs with
  | nil => exact optDepth_eq_zero_of_le_one (Nat.zero_le 1) (edgeUnionList [])
  | cons c rest ih =>
    obtain ⟨hinter, hrest⟩ := (validDecomp_cons c rest).mp h
    rcases c with ⟨e₁, ends₁⟩
    simp only [edgeUnionList, List.map_cons, List.sum_cons,
      optDepth_edgeUnion_eq_add ends₁ (edgeUnionList rest)
        (msfDecomposes_of_card_inter_le_one ends₁ (edgeUnionList rest) (compVerts ends₁)
          (compVertsList rest) (ends_mem_compVerts ends₁)
          (edgeUnionList_ends_mem_compVertsList rest) hinter),
      ih hrest]

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), Corollary 5.6 (§5.1, p. 26):
if `Cs` is a valid Property 5.3 decomposition whose union `edgeUnionList Cs` is simple and has at
most `m` edges on `n` vertices, then `(Cs.map fun c => optDepth c.2).sum ≤ optDepthMN m n`. -/
theorem sum_optDepth_le_optDepthMN {m n : ℕ} (Cs : List (Σ e, Fin e → Sym2 (Fin n)))
    (hV : ValidDecomp Cs) (hsimp : IsSimple (edgeUnionList Cs))
    (hm : (Cs.map Sigma.fst).sum ≤ m) :
    (Cs.map fun c => optDepth c.2).sum ≤ optDepthMN m n := by
  rw [← optDepth_edgeUnionList_eq_sum Cs hV]
  rw [← edgeCountList_eq_sum] at hm
  exact optDepth_le_optDepthMN_of_isSimple (edgeUnionList Cs) hsimp hm

private theorem isSimple_map_sym2 {e n m : ℕ} {ends : Fin e → Sym2 (Fin n)}
    (hG : IsSimple ends) (φ : Fin n ↪ Fin m) :
    IsSimple (fun i => Sym2.map φ (ends i)) := by
  rw [isSimple_iff] at hG ⊢
  exact ⟨fun i hc => hG.1 i ((Sym2.isDiag_map φ.injective).mp hc),
    fun _ _ he => hG.2 (Sym2.map.injective φ.injective he)⟩

private theorem isSimple_edgeUnion {e₁ e₂ n : ℕ}
    {ends₁ : Fin e₁ → Sym2 (Fin n)} {ends₂ : Fin e₂ → Sym2 (Fin n)}
    (h₁ : IsSimple ends₁) (h₂ : IsSimple ends₂)
    (hdisj : ∀ i j, ends₁ i ≠ ends₂ j) :
    IsSimple (edgeUnion ends₁ ends₂) := by
  rw [isSimple_iff] at h₁ h₂ ⊢
  refine ⟨Fin.addCases (fun i => by simpa [edgeUnion_castAdd] using h₁.1 i)
      (fun j => by simpa [edgeUnion_natAdd] using h₂.1 j), fun i₁ i₂ => ?_⟩
  induction i₁ using Fin.addCases <;> induction i₂ using Fin.addCases <;>
    simp only [edgeUnion_castAdd, edgeUnion_natAdd]
  exacts [fun h => congrArg (Fin.castAdd e₂) (h₁.2 h), fun h => absurd h (hdisj _ _),
    fun h => absurd h.symm (hdisj _ _), fun h => congrArg (Fin.natAdd e₁) (h₂.2 h)]

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), Corollary 5.7 (§5.1, p. 26):
`2 * optDepthMN m n ≤ optDepthMN (2 * m) (2 * n)`. -/
theorem two_mul_optDepthMN_le (m n : ℕ) : 2 * optDepthMN m n ≤ optDepthMN (2 * m) (2 * n) := by
  obtain ⟨mask, hmask, hlen, heq⟩ := exists_endsOfMask_eq_optDepthMN m n
  let G := endsOfMask n mask
  let castN : Fin n ↪ Fin (2 * n) :=
    ⟨fun x => ⟨x.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let shiftN : Fin n ↪ Fin (2 * n) := ⟨fun x => ⟨n + x.val, by omega⟩, by fin_index⟩
  let C₁ : Fin _ → Sym2 (Fin (2 * n)) := fun i => Sym2.map castN (G i)
  let C₂ : Fin _ → Sym2 (Fin (2 * n)) := fun i => Sym2.map shiftN (G i)
  have hmem (φ : Fin n ↪ Fin (2 * n)) (i : Fin _) (v : Fin (2 * n))
      (hv : v ∈ Sym2.map φ (G i)) : v ∈ Finset.univ.map φ := by
    obtain ⟨w, _, rfl⟩ := Sym2.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨w, Finset.mem_univ _, rfl⟩
  have hemp : Finset.univ.map castN ∩ Finset.univ.map shiftN = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp <| Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h2
      have : n + b.val = a.val := congrArg Fin.val hb
      omega
  have h53 : MSFDecomposes C₁ C₂ :=
    msfDecomposes_of_card_inter_le_one C₁ C₂ _ _ (hmem castN) (hmem shiftN) (by simp [hemp])
  have hu_simp : IsSimple (edgeUnion C₁ C₂) :=
    isSimple_edgeUnion (isSimple_map_sym2 (endsOfMask_isSimple n mask) castN)
      (isSimple_map_sym2 (endsOfMask_isSimple n mask) shiftN) fun i j hij => by
        obtain ⟨⟨a, b⟩, hGi⟩ := Quot.exists_rep (G i)
        have hca : castN a ∈ C₁ i := by simp [C₁, ← hGi]
        have hcb : castN a ∈ Sym2.map shiftN (G j) := Eq.mp (congrArg (castN a ∈ ·) hij) hca
        exact Finset.notMem_empty _ (hemp ▸ Finset.mem_inter.mpr
          ⟨hmem castN i _ hca, hmem shiftN j _ hcb⟩)
  rw [show 2 * optDepthMN m n = optDepth (edgeUnion C₁ C₂) by
    rw [optDepth_edgeUnion_eq_add C₁ C₂ h53,
      ← optDepth_reindex G C₁ (Equiv.refl _) castN (fun _ => rfl),
      ← optDepth_reindex G C₂ (Equiv.refl _) shiftN (fun _ => rfl), heq, Nat.two_mul]]
  exact optDepth_le_optDepthMN_of_isSimple (edgeUnion C₁ C₂) hu_simp (by omega)

end Cslib.Query.MinimumSpanningForest
