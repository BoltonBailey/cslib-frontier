/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.CutRank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.Finiteness

/-!
# Plotkin–Centroid Branch-Width Lower Bound

Proves that any binary systematic matroid `M([-I_m | M])` over `ZMod 2` with `1 ≤ m + n` and
primal girth `g(M_M)` and dual girth `g*(M_M)` satisfying `d = min(g, g*) ≥ 3` (which implies
`2 ≤ m`, `2 ≤ n`, and finite girths) has branch-width at least
`min(⌈(m + n) / 3⌉, d - 2 + (d mod 2)) + 1`.

The proof combines:
1. A centroid-rotation and subtree-descent argument on any optimal valid `BranchTree`
   (following [RobertsonSeymour1991] and [Oum2005]), locating a subtree `S_e` whose leaf set `A`
   lies either below `d - 1` or in `[d - 1, 2d - 2]`.
2. Code orthogonality between `primalCode M` and `dualCode M` (handling the parity bonus at
   `|A| = d` when `d` is odd).
3. The binary linear Plotkin bound [Plotkin1960] applied to the subcodes of `primalCode M` and
   `dualCode M` supported on `A`, together with the cut-rank identity from
   `CslibFrontier/Computability/Circuit/Linear/MatroidGirthLB/CutRank.lean`.

## Main results

* `Cslib.Circuits.Linear.MatroidGirthLB.plotkin_centroid_branchwidth_bound`: Theorem 5.1,
  establishing `min ((m + n + 2) / 3) (d - 2 + d % 2) + 1 ≤ matroidBranchWidth M`.

## References

* [M. Plotkin, *Binary Codes with Specified Minimum Distance*][Plotkin1960]
* [S. Oum, *Rank-width and Vertex-minors*][Oum2005]
* [N. Robertson and P. D. Seymour, *Graph Minors. X. Obstructions to Tree-Decomposition*]
  [RobertsonSeymour1991]
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-! ## Basic Leaf, Connectivity, and `ZMod 2` Lemmas -/

/-- The leaf set of an internal `BranchTree` node is the union of its children's leaf sets. -/
theorem BranchTree.leaves_node {α : Type*} [DecidableEq α] (l r : BranchTree α) :
    (BranchTree.node l r).leaves = l.leaves ∪ r.leaves := by
  simp only [BranchTree.leaves, BranchTree.leavesList, List.toFinset_append]

/-- The leaf set of a single-element `BranchTree.leaf` is the corresponding singleton. -/
theorem BranchTree.leaves_leaf {α : Type*} [DecidableEq α] (a : α) :
    (BranchTree.leaf a).leaves = {a} := by
  simp [BranchTree.leaves, BranchTree.leavesList]

/-- Matroid connectivity of any subset `A` is at most its cardinality `|A|`. -/
theorem matroidConnectivity_le_card {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (A : Finset (Fin m ⊕ Fin n)) :
    matroidConnectivity M A ≤ A.card := by
  have h := (matroid_cut_rank_identities M A).2.2
  omega

/-- Matroid connectivity of the full ground set `Finset.univ` is `0`. -/
theorem matroidConnectivity_univ {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) :
    matroidConnectivity M Finset.univ = 0 := by
  have h1 := (matroid_cut_rank_identities M Finset.univ).1
  rw [Finset.compl_univ] at h1
  exact Nat.le_zero.mp (h1.trans_le (matroidConnectivity_le_card M ∅))

/-- A nonzero element of `ZMod 2` equals `1`. -/
theorem zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a
  decide

/-! ## BranchTree Centroid and Descent Lemmas -/

private lemma branchTree_conn_le_width {α : Type*} [DecidableEq α]
    (conn : Finset α → ℕ) (t : BranchTree α) :
    conn t.leaves + 1 ≤ t.width conn := by
  cases t with
  | leaf a => simp only [BranchTree.width, BranchTree.leaves_leaf, le_refl]
  | node l r => simp only [BranchTree.width, le_max_iff, le_refl, true_or]

private lemma branchTree_leaves_card_pos {α : Type*} [DecidableEq α] (t : BranchTree α) :
    1 ≤ t.leaves.card := by
  induction t with
  | leaf a => simp only [BranchTree.leaves_leaf, Finset.card_singleton, le_refl]
  | node l r ihl _ =>
    rw [BranchTree.leaves_node]
    exact le_trans ihl (Finset.card_le_card Finset.subset_union_left)

private lemma branchTree_nodup_node_iff {α : Type*} [DecidableEq α] (l r : BranchTree α) :
    (BranchTree.node l r).leavesList.Nodup ↔
      l.leavesList.Nodup ∧ r.leavesList.Nodup ∧ Disjoint l.leaves r.leaves := by
  simp only [BranchTree.leavesList, List.nodup_append, BranchTree.leaves, Finset.disjoint_left,
    List.mem_toFinset]
  exact ⟨fun ⟨hl, hr, hd⟩ => ⟨hl, hr, fun x hx hxr => hd x hx x hxr rfl⟩,
    fun ⟨hl, hr, hd⟩ => ⟨hl, hr, fun _ ha _ hb hab => hd ha (hab ▸ hb)⟩⟩

private lemma branchTree_card_node_of_nodup {α : Type*} [DecidableEq α] {l r : BranchTree α}
    (h : (BranchTree.node l r).leavesList.Nodup) :
    (BranchTree.node l r).leaves.card = l.leaves.card + r.leaves.card := by
  rw [BranchTree.leaves_node,
    Finset.card_union_of_disjoint ((branchTree_nodup_node_iff l r).mp h).2.2]

private lemma branchTree_valid_card_sum {α : Type*} [Fintype α] [DecidableEq α]
    {l r : BranchTree α} (h : (BranchTree.node l r).IsValid) :
    l.leaves.card + r.leaves.card = Fintype.card α := by
  rw [← branchTree_card_node_of_nodup h.1, BranchTree.leaves, h.2, Finset.card_univ]

private lemma branchTree_swap_valid {α : Type*} [Fintype α] [DecidableEq α]
    {l r : BranchTree α} (h : (BranchTree.node l r).IsValid) :
    (BranchTree.node r l).IsValid := by
  have ⟨hl, hr, hd⟩ := (branchTree_nodup_node_iff l r).mp h.1
  exact ⟨(branchTree_nodup_node_iff r l).mpr ⟨hr, hl, hd.symm⟩, by
    simpa only [BranchTree.leavesList, List.toFinset_append, Finset.union_comm] using h.2⟩

private lemma branchTree_swap_width {α : Type*} [DecidableEq α]
    (conn : Finset α → ℕ) (l r : BranchTree α) :
    (BranchTree.node r l).width conn = (BranchTree.node l r).width conn := by
  simp only [BranchTree.width, BranchTree.leaves_node, Finset.union_comm, max_comm (r.width conn)]

private lemma branchTree_leaves_left_eq_compl {α : Type*} [Fintype α] [DecidableEq α]
    {l r : BranchTree α} (h : (BranchTree.node l r).IsValid) :
    l.leaves = r.leavesᶜ := by
  have hd := ((branchTree_nodup_node_iff l r).mp h.1).2.2
  have hu : l.leaves ∪ r.leaves = Finset.univ := by
    simpa only [BranchTree.leaves, BranchTree.leavesList, List.toFinset_append] using h.2
  ext x
  have hx := hu ▸ Finset.mem_univ x
  simp only [Finset.mem_compl, Finset.mem_union] at hx ⊢
  exact ⟨fun hl hr => Finset.disjoint_left.mp hd hl hr, hx.resolve_right⟩

private lemma branchTree_rotateRight_valid {α : Type*} [Fintype α] [DecidableEq α]
    {a b c : BranchTree α} (h : (BranchTree.node (BranchTree.node a b) c).IsValid) :
    (BranchTree.node a (BranchTree.node b c)).IsValid := by
  have hlist : (BranchTree.node a (BranchTree.node b c)).leavesList =
      (BranchTree.node (BranchTree.node a b) c).leavesList := by
    simp only [BranchTree.leavesList, List.append_assoc]
  exact ⟨hlist ▸ h.1, hlist ▸ h.2⟩

private lemma branchTree_rotateRight_width {α : Type*} [Fintype α] [DecidableEq α]
    (conn : Finset α → ℕ) (hconn_symm : ∀ A, conn A = conn Aᶜ)
    {a b c : BranchTree α} (hvalid : (BranchTree.node (BranchTree.node a b) c).IsValid) :
    (BranchTree.node a (BranchTree.node b c)).width conn =
      (BranchTree.node (BranchTree.node a b) c).width conn := by
  have hleaves_eq : (BranchTree.node a (BranchTree.node b c)).leaves =
      (BranchTree.node (BranchTree.node a b) c).leaves := by
    simp only [BranchTree.leaves, BranchTree.leavesList, List.append_assoc]
  have hle_c : conn (BranchTree.node a b).leaves + 1 ≤ c.width conn := by
    rw [branchTree_leaves_left_eq_compl hvalid, ← hconn_symm]
    exact branchTree_conn_le_width conn c
  have hle_a : conn (BranchTree.node b c).leaves + 1 ≤ a.width conn := by
    rw [branchTree_leaves_left_eq_compl
      (branchTree_swap_valid (branchTree_rotateRight_valid hvalid)), ← hconn_symm]
    exact branchTree_conn_le_width conn a
  simp only [BranchTree.width, hleaves_eq]
  omega

private def branchTreeMeasure {α : Type*} [DecidableEq α] : BranchTree α → ℕ
  | .leaf _ => 1
  | .node l r => max l.leaves.card r.leaves.card

private lemma exists_centroid_subtree_aux {α : Type*} [Fintype α] [DecidableEq α]
    (conn : Finset α → ℕ) (hconn_symm : ∀ A, conn A = conn Aᶜ)
    (hN : 3 ≤ Fintype.card α) :
    ∀ k : ℕ, ∀ t : BranchTree α, t.IsValid →
      branchTreeMeasure t ≤ k →
      ∃ S : BranchTree α, S.leavesList.Nodup ∧ S.width conn ≤ t.width conn ∧
        (Fintype.card α + 2) / 3 ≤ S.leaves.card ∧ S.leaves.card ≤ Fintype.card α / 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t hvalid hmeas
    let Goal (w : ℕ) : Prop :=
      ∃ S : BranchTree α, S.leavesList.Nodup ∧ S.width conn ≤ w ∧
        (Fintype.card α + 2) / 3 ≤ S.leaves.card ∧ S.leaves.card ≤ Fintype.card α / 2
    cases t with
    | leaf a =>
      have hcard : (BranchTree.leaf a).leaves.card = Fintype.card α := by
        simpa only [BranchTree.leaves, Finset.card_univ] using congrArg Finset.card hvalid.2
      rw [BranchTree.leaves_leaf, Finset.card_singleton] at hcard
      omega
    | node l r =>
      have hstep : ∀ (L R : BranchTree α), (BranchTree.node L R).IsValid →
          branchTreeMeasure (BranchTree.node L R) ≤ k → R.leaves.card ≤ L.leaves.card →
          Goal ((BranchTree.node L R).width conn) := by
        intro L R hLR hLR_meas hRL
        have hLR_sum := branchTree_valid_card_sum hLR
        have hLR_nd := (branchTree_nodup_node_iff L R).mp hLR.1
        by_cases hbal : L.leaves.card ≤ Fintype.card α / 2
        · exact ⟨L, hLR_nd.1, le_trans (le_max_left _ _) (le_max_right _ _), by omega, hbal⟩
        · cases L with
          | leaf a =>
            simp only [BranchTree.leaves_leaf, Finset.card_singleton] at hbal
            omega
          | node l₁ l₂ =>
            have hinner : ∀ (A B : BranchTree α),
                (BranchTree.node (BranchTree.node A B) R).IsValid →
                (BranchTree.node A B).leaves.card = (BranchTree.node l₁ l₂).leaves.card →
                B.leaves.card ≤ A.leaves.card →
                Goal ((BranchTree.node (BranchTree.node A B) R).width conn) := by
              intro A B hAB hAB_card hBA
              have hAB_nd := (branchTree_nodup_node_iff (BranchTree.node A B) R).mp hAB.1
              have hnd_ab := (branchTree_nodup_node_iff A B).mp hAB_nd.1
              have hAB_sum := branchTree_card_node_of_nodup hAB_nd.1
              by_cases hA_le : A.leaves.card ≤ Fintype.card α / 2
              · by_cases hA_lo : (Fintype.card α + 2) / 3 ≤ A.leaves.card
                · exact ⟨A, hnd_ab.1,
                    le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
                      (le_trans (le_max_left _ _) (le_max_right _ _)), hA_lo, hA_le⟩
                · exact ⟨R, hAB_nd.2.1, le_trans (le_max_right _ _) (le_max_right _ _),
                    by omega, by omega⟩
              · let t' := BranchTree.node A (BranchTree.node B R)
                have ht'_valid := branchTree_rotateRight_valid hAB
                have ht'_sum := branchTree_valid_card_sum ht'_valid
                have hB_pos := branchTree_leaves_card_pos B
                have hlt : branchTreeMeasure t' < k := by
                  dsimp only [branchTreeMeasure, t'] at hLR_meas ⊢
                  omega
                rw [← branchTree_rotateRight_width conn hconn_symm hAB]
                exact ih _ hlt t' ht'_valid le_rfl
            by_cases h12 : l₂.leaves.card ≤ l₁.leaves.card
            · exact hinner l₁ l₂ hLR rfl h12
            · have hle_eq : (BranchTree.node l₂ l₁).leaves = (BranchTree.node l₁ l₂).leaves := by
                simp only [BranchTree.leaves_node, Finset.union_comm]
              have hnd_l := (branchTree_nodup_node_iff l₁ l₂).mp hLR_nd.1
              have hswap_valid : (BranchTree.node (BranchTree.node l₂ l₁) R).IsValid := by
                refine ⟨(branchTree_nodup_node_iff _ _).mpr
                  ⟨(branchTree_nodup_node_iff l₂ l₁).mpr ⟨hnd_l.2.1, hnd_l.1, hnd_l.2.2.symm⟩,
                    hLR_nd.2.1, hle_eq ▸ hLR_nd.2.2⟩, ?_⟩
                simpa only [BranchTree.leavesList, List.toFinset_append,
                  Finset.union_comm l₂.leavesList.toFinset] using hLR.2
              have hswap_w : (BranchTree.node (BranchTree.node l₂ l₁) R).width conn =
                  (BranchTree.node (BranchTree.node l₁ l₂) R).width conn := by
                simp only [BranchTree.width, BranchTree.leaves_node, Finset.union_comm l₂.leaves,
                  max_comm (l₂.width conn)]
              rw [← hswap_w]
              exact hinner l₂ l₁ hswap_valid (congrArg Finset.card hle_eq) (by omega)
      by_cases hlr : r.leaves.card ≤ l.leaves.card
      · exact hstep l r hvalid hmeas hlr
      · rw [← branchTree_swap_width conn l r]
        exact hstep r l (branchTree_swap_valid hvalid)
          (by simpa only [branchTreeMeasure, max_comm] using hmeas) (by omega)

private lemma exists_bounded_subtree {α : Type*} [DecidableEq α]
    (conn : Finset α → ℕ) (d : ℕ) (hd : 2 ≤ d) :
    ∀ S : BranchTree α, S.leavesList.Nodup → d - 1 ≤ S.leaves.card →
      ∃ Se : BranchTree α, Se.leavesList.Nodup ∧ Se.width conn ≤ S.width conn ∧
        d - 1 ≤ Se.leaves.card ∧ Se.leaves.card ≤ 2 * d - 2 := by
  intro S
  induction S with
  | leaf a =>
    intro hnd hcard
    exact ⟨.leaf a, hnd, le_refl _, hcard, by
      simp only [BranchTree.leaves_leaf, Finset.card_singleton]
      omega⟩
  | node l r ihl ihr =>
    intro hnd hcard
    by_cases hle : (BranchTree.node l r).leaves.card ≤ 2 * d - 2
    · exact ⟨.node l r, hnd, le_refl _, hcard, hle⟩
    · have hsum := branchTree_card_node_of_nodup hnd
      have hnd' := (branchTree_nodup_node_iff l r).mp hnd
      by_cases hl : d - 1 ≤ l.leaves.card
      · obtain ⟨Se, h1, h2, h3, h4⟩ := ihl hnd'.1 hl
        exact ⟨Se, h1, le_trans h2 (le_trans (le_max_left _ _) (le_max_right _ _)), h3, h4⟩
      · obtain ⟨Se, h1, h2, h3, h4⟩ := ihr hnd'.2.1 (by omega)
        exact ⟨Se, h1, le_trans h2 (le_trans (le_max_right _ _) (le_max_right _ _)), h3, h4⟩

/-! ## Code Weights, Orthogonality, and Linear Plotkin Bound Over `ZMod 2` -/

open scoped Classical in
private noncomputable def codeWeight {α : Type*} [Fintype α] {F : Type*} [Zero F]
    (v : α → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

private lemma codeWeight_sum_elim {m n : ℕ} {F : Type*} [Zero F]
    (u : Fin m → F) (x : Fin n → F) :
    codeWeight (Sum.elim u x) = hammingWeight u + hammingWeight x := by
  classical
  simp only [codeWeight, hammingWeight, Finset.card_filter, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  congr 1

private lemma hammingWeight_neg {m : ℕ} {F : Type*} [Ring F] (c : Fin m → F) :
    hammingWeight (-c) = hammingWeight c := by
  classical
  simp only [hammingWeight, Finset.card_filter, Pi.neg_apply, ne_eq, neg_eq_zero]

private lemma primalCode_minWeight {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) {v : Fin m ⊕ Fin n → F}
    (hv : v ∈ primalCode M) (hne : v ≠ 0) :
    matroidGirth M ≤ (codeWeight v : ℕ∞) := by
  rcases hv with ⟨x, rfl⟩
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hne ⊢
  have hx : x ≠ 0 := fun h0 => hne (funext fun k => by cases k <;> simp [h0])
  rw [codeWeight_sum_elim, add_comm]
  exact matroidGirth_le M hx

private lemma dualCode_minWeight {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) {v : Fin m ⊕ Fin n → F}
    (hv : v ∈ dualCode M) (hne : v ≠ 0) :
    matroidCogirth M ≤ (codeWeight v : ℕ∞) := by
  rcases hv with ⟨c, rfl⟩
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hne ⊢
  have hc : c ≠ 0 := fun h0 => hne (funext fun k => by cases k <;> simp [h0])
  rw [codeWeight_sum_elim, hammingWeight_neg]
  exact matroidGirth_le M.transpose hc

private lemma primalCode_dualCode_orthogonal {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) {v w : Fin m ⊕ Fin n → F}
    (hv : v ∈ primalCode M) (hw : w ∈ dualCode M) :
    dotProduct v w = 0 := by
  rcases hv with ⟨x, rfl⟩
  rcases hw with ⟨c, rfl⟩
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [show (∑ i, M.mulVec x i * (-c) i) = -(M.mulVec x ⬝ᵥ c) by simp [dotProduct],
    show (∑ j, x j * M.transpose.mulVec c j) = x ⬝ᵥ M.transpose.mulVec c from rfl,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, neg_add_cancel]

private lemma finrank_eq_zero_of_card_lt_minWeight {α : Type*} [Fintype α]
    {F : Type*} [Field F] (A : Finset α) (d : ℕ) (V : Submodule F (α → F))
    (hsupp : V ≤ supportedOn A)
    (hmin : ∀ v ∈ V, v ≠ 0 → d ≤ codeWeight v)
    (hcard : A.card < d) :
    Module.finrank F ↥V = 0 := by
  rw [show V = ⊥ from (Submodule.eq_bot_iff V).mpr fun v hv => by_contra fun hne => by
    have h1 := hmin v hv hne
    have h2 : codeWeight v ≤ A.card := by
      classical
      exact Finset.card_le_card fun i hi =>
        by_contra fun hni => (Finset.mem_filter.mp hi).2 (hsupp hv i hni)
    omega, finrank_bot]

private lemma card_submodule_zmod2 {α : Type*}
    (V : Submodule (ZMod 2) (α → ZMod 2)) [Fintype ↥V] :
    Fintype.card ↥V = 2 ^ Module.finrank (ZMod 2) ↥V := by
  simpa only [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥V)

private lemma codeWeight_eq_card_filter {α : Type*} [Fintype α] {F : Type*} [Zero F]
    (v : α → F) [DecidablePred (fun i => v i ≠ 0)] :
    codeWeight v = (Finset.univ.filter (fun i => v i ≠ 0)).card := by
  unfold codeWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma finrank_le_one_and_ind_of_card_eq_minWeight {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (V : Submodule (ZMod 2) (α → ZMod 2))
    (hsupp : V ≤ supportedOn A)
    (hmin : ∀ v ∈ V, v ≠ 0 → A.card ≤ codeWeight v) :
    Module.finrank (ZMod 2) ↥V ≤ 1 ∧
      (Module.finrank (ZMod 2) ↥V = 1 →
        (fun i => if i ∈ A then (1 : ZMod 2) else 0) ∈ V) := by
  classical
  set indA : α → ZMod 2 := fun i => if i ∈ A then 1 else 0
  have heq_ind : ∀ v ∈ V, v ≠ 0 → v = indA := fun v hv hne => by
    have hfilt_eq : Finset.univ.filter (fun i => v i ≠ 0) = A :=
      Finset.eq_of_subset_of_card_le
        (fun i hi => by_contra fun hni => (Finset.mem_filter.mp hi).2 (hsupp hv i hni))
        (codeWeight_eq_card_filter v ▸ hmin v hv hne)
    ext i
    by_cases hi : i ∈ A
    · have hmem : i ∈ Finset.univ.filter (fun i => v i ≠ 0) := hfilt_eq ▸ hi
      simp only [indA, hi, ↓reduceIte, (zmod2_ne_zero_iff (v i)).mp (Finset.mem_filter.mp hmem).2]
    · simp only [indA, hi, ↓reduceIte, hsupp hv i hi]
  have hcard_le : Fintype.card ↥V ≤ 2 := by
    have hinj : Function.Injective (fun v : ↥V => decide (v.val = 0)) := fun u w h => by
      by_cases hu : u.val = 0 <;> by_cases hw : w.val = 0
      · exact Subtype.ext (hu.trans hw.symm)
      · simp [hu, hw] at h
      · simp [hu, hw] at h
      · exact Subtype.ext ((heq_ind u.val u.property hu).trans (heq_ind w.val w.property hw).symm)
    exact (Fintype.card_le_of_injective _ hinj).trans_eq Fintype.card_bool
  have hfr_le : Module.finrank (ZMod 2) ↥V ≤ 1 := by
    by_contra hgt
    have := card_submodule_zmod2 V
    have : 2 ^ 2 ≤ 2 ^ Module.finrank (ZMod 2) ↥V := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hfr_le, fun h1 => ?_⟩
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V) fun hbot => by
    rw [hbot, finrank_bot] at h1
    omega
  rwa [← heq_ind v hv hvne]

private lemma linear_plotkin_bound_zmod2 {α : Type*} [Fintype α]
    (A : Finset α) (d : ℕ) (V : Submodule (ZMod 2) (α → ZMod 2))
    (hsupp : V ≤ supportedOn A)
    (hmin : ∀ v ∈ V, v ≠ 0 → d ≤ codeWeight v)
    (hL : A.card ≤ 2 * d) :
    2 ^ Module.finrank (ZMod 2) ↥V * (2 * d - A.card) ≤ 2 * d := by
  classical
  set k := Module.finrank (ZMod 2) ↥V
  by_cases hk0 : k = 0
  · rw [hk0, pow_zero, one_mul]
    omega
  have hcardV : Fintype.card ↥V = 2 ^ k := card_submodule_zmod2 V
  have hcoord : ∀ i ∈ A, 2 * (Finset.univ.filter (fun v : ↥V => v.val i ≠ 0)).card ≤ 2 ^ k := by
    intro i _
    by_cases hex : ∃ v₀ : ↥V, v₀.val i ≠ 0
    · obtain ⟨v₀, hv₀⟩ := hex
      have hbij : (Finset.univ.filter (fun v : ↥V => v.val i ≠ 0)).card =
          (Finset.univ.filter (fun v : ↥V => v.val i = 0)).card := by
        refine Finset.card_bij (fun v _ => v + v₀) (fun v hv => ?_)
          (fun _ _ _ _ h => add_right_cancel h) (fun w hw => ⟨w + v₀, ?_, ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.coe_add,
            Pi.add_apply] at hv ⊢
          rw [(zmod2_ne_zero_iff (v.val i)).mp hv, (zmod2_ne_zero_iff (v₀.val i)).mp hv₀]
          exact CharTwo.add_self_eq_zero (1 : ZMod 2)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.coe_add,
            Pi.add_apply] at hw ⊢
          rwa [hw, zero_add]
        · ext j
          simp only [Submodule.coe_add, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ↥V)) (p := fun v => v.val i = 0)
      simp only [Finset.card_univ, ← ne_eq] at hpart
      omega
    · push Not at hex
      rw [Finset.filter_eq_empty_iff.mpr fun v _ => not_not.mpr (hex v), Finset.card_empty]
      omega
  have hsum_le : 2 * ∑ i ∈ A, (Finset.univ.filter (fun v : ↥V => v.val i ≠ 0)).card ≤
      A.card * 2 ^ k := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hcoord).trans_eq (by simp only [Finset.sum_const, smul_eq_mul])
  have hswap : ∑ i ∈ A, (Finset.univ.filter (fun v : ↥V => v.val i ≠ 0)).card =
      ∑ v : ↥V, codeWeight v.val := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [codeWeight_eq_card_filter v.val, Finset.card_filter]
    exact Finset.sum_subset (Finset.subset_univ A) fun i _ hi => by
      simp only [hsupp v.property i hi, ne_eq, not_true_eq_false, ↓reduceIte]
  have hsum_ge : (2 ^ k - 1) * d ≤ ∑ v : ↥V, codeWeight v.val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ↥V))]
    have hge : ∑ _v ∈ (Finset.univ : Finset ↥V).erase 0, d ≤
        ∑ v ∈ (Finset.univ : Finset ↥V).erase 0, codeWeight v.val :=
      Finset.sum_le_sum fun v hv =>
        hmin v.val v.property fun h0 => (Finset.mem_erase.mp hv).1 (Subtype.ext h0)
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcardV] at hge
    omega
  rw [hswap] at hsum_le
  have hsub : 2 * ((2 ^ k - 1) * d) + 2 * d = 2 ^ k * (2 * d) := by
    rw [← Nat.mul_left_comm, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel Nat.one_le_two_pow]
  have hmul_sub : 2 ^ k * (2 * d - A.card) + A.card * 2 ^ k = 2 ^ k * (2 * d) := by
    rw [Nat.mul_comm A.card, ← Nat.mul_add, Nat.sub_add_cancel hL]
  omega

private lemma two_mul_lt_two_pow {k : ℕ} (hk : 3 ≤ k) : 2 * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

private lemma plotkin_nat_arith (d L k : ℕ) (hd : 3 ≤ d) (hL1 : d + 1 ≤ L) (hL2 : L ≤ 2 * d - 2)
    (hk : 2 ^ k * (2 * d - L) ≤ 2 * d) :
    2 * k + (d - 2 + d % 2) ≤ L := by
  match k with
  | 0 | 1 => omega
  | 2 =>
    norm_num at hk
    omega
  | k' + 3 =>
    set t := 2 * d - L
    have hpow : 2 * (k' + 3) < 2 ^ (k' + 3) := two_mul_lt_two_pow (by omega)
    by_contra hbad
    by_cases h2k : d ≤ 2 * (k' + 3)
    · have := Nat.mul_le_mul_left (2 ^ (k' + 3)) (show 2 ≤ t by omega)
      omega
    · set x := d - 2 * (k' + 3)
      have h1 := Nat.mul_le_mul_left (2 ^ (k' + 3)) (show x + 2 ≤ t by omega)
      have h2 := Nat.mul_le_mul_right x (show 2 ≤ 2 ^ (k' + 3) by omega)
      have h3 : 2 ^ (k' + 3) * (x + 2) = 2 ^ (k' + 3) * x + 2 * 2 ^ (k' + 3) := by ring
      omega

/-! ## Main Theorem -/

/-- **Theorem 5.1 (Plotkin–Centroid Branch-Width Lower Bound):** For any binary matrix
`M ∈ (ZMod 2)^{m × n}` with `1 ≤ m + n` and `d = min(g(M_M), g*(M_M)) ≥ 3` (which implies
`2 ≤ m`, `2 ≤ n`, and finite primal and dual girths), the branch-width of the systematic
matroid `M([-I_m | M])` obeys `min(⌈(m + n) / 3⌉, d - 2 + (d mod 2)) + 1 ≤ bw(M_M)`. -/
theorem plotkin_centroid_branchwidth_bound {m n : ℕ}
    (hmn : 1 ≤ m + n) (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (hd : 3 ≤ min (matroidGirth M) (matroidCogirth M)) :
    let d := (min (matroidGirth M) (matroidCogirth M)).toNat
    min ((m + n + 2) / 3) (d - 2 + d % 2) + 1 ≤ matroidBranchWidth M := by
  dsimp only
  have hge_g : (3 : ℕ∞) ≤ matroidGirth M := hd.trans (min_le_left _ _)
  have hge_gs : (3 : ℕ∞) ≤ matroidCogirth M := hd.trans (min_le_right _ _)
  have hm1 : 1 ≤ m := by_contra fun h =>
    have : 3 ≤ m + 1 := Nat.cast_le.mp (hge_g.trans (matroidGirth_le_add_one (by omega) M))
    by omega
  have hn : 2 ≤ n := by
    have : 3 ≤ n + 1 :=
      Nat.cast_le.mp (hge_gs.trans (matroidGirth_le_add_one hm1 M.transpose))
    omega
  have hm : 2 ≤ m := by
    have : 3 ≤ m + 1 := Nat.cast_le.mp (hge_g.trans (matroidGirth_le_add_one (by omega) M))
    omega
  have hfin : min (matroidGirth M) (matroidCogirth M) ≠ ⊤ :=
    ne_top_of_le_ne_top (mt (matroidGirth_eq_top_iff M).mp (by omega)) (min_le_left _ _)
  set d := (min (matroidGirth M) (matroidCogirth M)).toNat
  have hd_eq : (d : ℕ∞) = min (matroidGirth M) (matroidCogirth M) := ENat.natCast_toNat hfin
  have hd3 : 3 ≤ d := Nat.cast_le.mp (hd_eq.symm ▸ hd)
  obtain ⟨t, ht_valid, ht_w⟩ := matroidBranchWidth_exists (by omega : 2 ≤ m + n) M
  have hcardE : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  obtain ⟨S, hS_nd, hS_w, hS_lo, _⟩ :=
    exists_centroid_subtree_aux (matroidConnectivity M)
      (fun A => (matroid_cut_rank_identities M A).1) (by omega)
      (branchTreeMeasure t) t ht_valid (le_refl _)
  rw [hcardE] at hS_lo
  have hmin_primal : ∀ A (v : Fin m ⊕ Fin n → ZMod 2),
      v ∈ primalCode M ⊓ supportedOn A → v ≠ 0 → d ≤ codeWeight v := fun _ v hv hne =>
    Nat.cast_le.mp ((hd_eq ▸ min_le_left _ _).trans (primalCode_minWeight M hv.1 hne))
  have hmin_dual : ∀ A (v : Fin m ⊕ Fin n → ZMod 2),
      v ∈ dualCode M ⊓ supportedOn A → v ≠ 0 → d ≤ codeWeight v := fun _ v hv hne =>
    Nat.cast_le.mp ((hd_eq ▸ min_le_right _ _).trans (dualCode_minWeight M hv.1 hne))
  have hconn_eq_card (B : Finset (Fin m ⊕ Fin n)) (hB : B.card < d) :
      matroidConnectivity M B = B.card := by
    have := finrank_eq_zero_of_card_lt_minWeight B d _ inf_le_right (hmin_primal B) hB
    have := finrank_eq_zero_of_card_lt_minWeight B d _ inf_le_right (hmin_dual B) hB
    have := (matroid_cut_rank_identities M B).2.2
    omega
  rw [← ht_w]
  by_cases hsmall : S.leaves.card ≤ d - 2
  · have := hconn_eq_card S.leaves (by omega)
    have := branchTree_conn_le_width (matroidConnectivity M) S
    omega
  · obtain ⟨Se, _, hSe_w, hSe_lo, hSe_hi⟩ :=
      exists_bounded_subtree (matroidConnectivity M) d (by omega) S hS_nd (by omega)
    set A := Se.leaves with hA_eq
    set L := A.card with hL_eq
    have hcr := (matroid_cut_rank_identities M A).2.2
    rw [← hL_eq] at hcr
    have hconn_ge : d - 2 + d % 2 ≤ matroidConnectivity M A := by
      by_cases hL1 : L = d - 1
      · have := hconn_eq_card A (by omega)
        omega
      · by_cases hL2 : L = d
        · have hAd : d = A.card := hL2.symm.trans hL_eq
          have h1 := finrank_le_one_and_ind_of_card_eq_minWeight A (primalCode M ⊓ supportedOn A)
            inf_le_right (fun v hv hne => hAd ▸ hmin_primal A v hv hne)
          have h2 := finrank_le_one_and_ind_of_card_eq_minWeight A (dualCode M ⊓ supportedOn A)
            inf_le_right (fun v hv hne => hAd ▸ hmin_dual A v hv hne)
          by_cases hodd : d % 2 = 1
          · have hnotboth : ¬ (Module.finrank (ZMod 2) ↥(primalCode M ⊓ supportedOn A) = 1 ∧
                Module.finrank (ZMod 2) ↥(dualCode M ⊓ supportedOn A) = 1) := by
              rintro ⟨hf1, hf2⟩
              have horth := primalCode_dualCode_orthogonal M (h1.2 hf1).1 (h2.2 hf2).1
              simp only [dotProduct, mul_boole, ← ite_and, and_self, Finset.sum_boole,
                Finset.filter_mem_eq_inter, Finset.univ_inter, ← hL_eq, hL2] at horth
              exact mt (ZMod.natCast_eq_zero_iff d 2).mp (by omega) horth
            omega
          · omega
        · have hp1 := linear_plotkin_bound_zmod2 A d (primalCode M ⊓ supportedOn A)
            inf_le_right (hmin_primal A) (by omega)
          have hp2 := linear_plotkin_bound_zmod2 A d (dualCode M ⊓ supportedOn A)
            inf_le_right (hmin_dual A) (by omega)
          rw [← hL_eq] at hp1 hp2
          set k₁ := Module.finrank (ZMod 2) ↥(primalCode M ⊓ supportedOn A)
          set k₂ := Module.finrank (ZMod 2) ↥(dualCode M ⊓ supportedOn A)
          have hpk : 2 ^ max k₁ k₂ * (2 * d - L) ≤ 2 * d := by
            rcases le_total k₁ k₂ with h | h
            · rwa [max_eq_right h]
            · rwa [max_eq_left h]
          have := plotkin_nat_arith d L (max k₁ k₂) hd3 (by omega) hSe_hi hpk
          omega
    have := hA_eq ▸ branchTree_conn_le_width (matroidConnectivity M) Se
    omega

end Cslib.Circuits.Linear.MatroidGirthLB

end
