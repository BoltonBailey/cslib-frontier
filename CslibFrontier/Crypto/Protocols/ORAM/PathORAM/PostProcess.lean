/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.Core
public import CslibFrontier.Init

/-!
# Post-Processing Coupling (Lemma 1) and Rooted-Subtree Characterization (Lemma 2)

Deterministic reduction from capacity-`Z` Path ORAM to bottom-up post-processing of infinite-bucket
ORAM (`pathORAM_eq_postProcess_infORAM`, corresponding to Lemma 1 of [StefanovEtAl2013] /
[StefanovEtAl2018], `arXiv:1202.5150v3` §5.1, pp. 11–12), together with the exact rooted-subtree
characterization of post-processed stash overflow (`postProcess_stash_gt_iff_exists_rootSubtree`,
corresponding to Lemma 2, `arXiv:1202.5150v3` §5.2, p. 12).

## Main definitions

* `Cslib.Crypto.Protocols.ORAM.PathORAM.postProcessPool`, `postProcess`: bottom-up greedy
  re-bucketing capping each node at `Z` and pushing overflow toward the root/stash.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.initPathORAMState`: capacity-`Z` initial state obtained by
  post-processing `initInfState`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.subtreeOverflow`, `overflow`: numeric bottom-up overflow
  counts matching `(postProcess Z st).stash.length`.

## Main results

* `Cslib.Crypto.Protocols.ORAM.PathORAM.postProcess_stash_gt_iff_exists_rootSubtree`: bottom-up
  overflow exceeds `R` iff some nonempty rooted subtree `T` has total load strictly exceeding
  `Z * T.card + R` (`arXiv:1202.5150v3` §5.2, Lemma 2, p. 12).
* `Cslib.Crypto.Protocols.ORAM.PathORAM.initPathORAMState_invariant`: `initPathORAMState`
  satisfies `PathORAMInvariant`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAM_eq_postProcess_infORAM`: step-by-step equality of
  accesses, outputs, position maps, bucket lengths, and stash length between `Z`-Path ORAM and
  post-processed infinite-bucket ORAM (`arXiv:1202.5150v3` §5.1, Lemma 1, pp. 11–12).

## Scope

In `arXiv:1202.5150v3` §3.4 (p. 6) and §5 (p. 10), the server tree and client stash start empty and
blocks are inserted lazily on first access. Here `initPathORAMState Z pm₀ mem₀` instead initializes
the capacity-`Z` state by post-processing the pre-populated `initInfState pm₀ mem₀` (which places
all `N` blocks at their mapped leaves, so `initPathORAMState` may start with a nonempty stash when
leaf collisions exceed capacity), and Lemma 1 (`pathORAM_eq_postProcess_infORAM`) couples the two
protocols from these pre-populated initial states.

## References

* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher,
  Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM
  Protocol*, ACM CCS 2013, pp. 299–310.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan,
  Christopher W. Fletcher, Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely
  Simple Oblivious RAM Protocol*, J. ACM 65(4), Art. 18, 2018 (`arXiv:1202.5150v3` §§5.1–5.2).
-/

public section

namespace Cslib.Crypto.Protocols.ORAM.PathORAM

open scoped BigOperators

/-! ### Bottom-Up Post-Processing and Overflow Counts -/

/-- Bottom-up overflow pool at node `v` when capping every descendant bucket at `Z`. -/
@[expose] def postProcessPool {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) (v : PathNode L) : List (Block N Val) :=
  if h : v.level.val < L then
    tree v ++ (postProcessPool Z tree (leftChild v h)).drop Z ++
      (postProcessPool Z tree (rightChild v h)).drop Z
  else
    tree v
termination_by L - v.level.val
decreasing_by
  all_goals
    simp only [leftChild, rightChild]
    omega

private lemma postProcessPool_of_lt {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) {v : PathNode L} (h : v.level.val < L) :
    postProcessPool Z tree v = tree v ++ (postProcessPool Z tree (leftChild v h)).drop Z ++
      (postProcessPool Z tree (rightChild v h)).drop Z := by
  rw [postProcessPool]
  simp only [h, ↓reduceDIte]

private lemma postProcessPool_of_eq {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) {v : PathNode L} (h : v.level.val = L) :
    postProcessPool Z tree v = tree v := by
  rw [postProcessPool]
  simp [Nat.not_lt.mpr h.ge]

/-- Bottom-up deterministic post-processing capping each bucket at `Z` and pushing excess up. -/
@[expose] def postProcess {L N : ℕ} {Val : Type*} (Z : ℕ)
    (st : PathORAMState L N Val) : PathORAMState L N Val where
  posMap := st.posMap
  tree := fun v => (postProcessPool Z st.tree v).take Z
  stash := st.stash ++ (postProcessPool Z st.tree (rootNode L)).drop Z

/-- Initial capacity-`Z` Path ORAM state obtained by post-processing `initInfState`. -/
@[expose] def initPathORAMState {L N : ℕ} {Val : Type*} (Z : ℕ)
    (posMap₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val) : PathORAMState L N Val :=
  postProcess Z (initInfState posMap₀ mem₀)

/-- Overflow count exiting node `v` toward its parent for bucket-count assignment `c`. -/
@[expose] def subtreeOverflow {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) (v : PathNode L) : ℕ :=
  if h : v.level.val < L then
    (c v + subtreeOverflow Z c (leftChild v h) + subtreeOverflow Z c (rightChild v h)) - Z
  else
    c v - Z
termination_by L - v.level.val
decreasing_by
  all_goals
    simp only [leftChild, rightChild]
    omega

/-- Unfolding equation for `subtreeOverflow` at an internal node. -/
theorem subtreeOverflow_of_lt {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) {v : PathNode L}
    (h : v.level.val < L) :
    subtreeOverflow Z c v =
      (c v + subtreeOverflow Z c (leftChild v h) + subtreeOverflow Z c (rightChild v h)) - Z := by
  rw [subtreeOverflow]
  simp only [h, ↓reduceDIte]

/-- Unfolding equation for `subtreeOverflow` at a leaf node. -/
theorem subtreeOverflow_of_eq {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) {v : PathNode L}
    (h : v.level.val = L) :
    subtreeOverflow Z c v = c v - Z := by
  rw [subtreeOverflow]
  simp [Nat.not_lt.mpr h.ge]

/-- Total stash overflow count produced by bottom-up post-processing on `c`. -/
@[expose] def overflow {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) : ℕ :=
  subtreeOverflow Z c (rootNode L)

private lemma postProcessPool_drop_length {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) (v : PathNode L) :
    ((postProcessPool Z tree v).drop Z).length =
      subtreeOverflow Z (fun u => (tree u).length) v := by
  induction v using PathNode.ind with
  | leaf v hvL => simp [postProcessPool_of_eq Z tree hvL, subtreeOverflow_of_eq Z _ hvL]
  | node v hvL ihL ihR =>
    simp [postProcessPool_of_lt Z tree hvL, subtreeOverflow_of_lt Z _ hvL, ihL, ihR, add_assoc]

/-- When the input state has an empty stash, the post-processed stash length equals `overflow`. -/
theorem postProcess_stash_length_eq_overflow {L N : ℕ} {Val : Type*} (Z : ℕ)
    (st : PathORAMState L N Val) (hstash : st.stash = []) :
    (postProcess Z st).stash.length = overflow Z (fun v => (st.tree v).length) := by
  simp only [postProcess, hstash, List.nil_append, overflow]
  exact postProcessPool_drop_length Z _ _

/-! ### Rooted-Subtree Characterization of Overflow (Lemma 2) -/

private lemma subtreeClosed_insert {L : ℕ} {v : PathNode L} (hvL : v.level.val < L)
    {SL SR : Finset (PathNode L)} (hSL : SubtreeClosed (leftChild v hvL) SL)
    (hSR : SubtreeClosed (rightChild v hvL) SR) :
    Disjoint SL SR ∧ v ∉ SL ∪ SR ∧ SubtreeClosed v (insert v (SL ∪ SR)) := by
  have hdisj : Disjoint SL SR := Finset.disjoint_left.mpr fun u huL huR =>
    isAncestor_leftChild_disjoint_rightChild v hvL u
      ⟨hSL.isAncestor_root u huL, hSR.isAncestor_root u huR⟩
  have hni : v ∉ SL ∪ SR := fun hm => (Finset.mem_union.mp hm).elim
    (fun h => by simpa [isAncestor, leftChild] using hSL.isAncestor_root v h)
    (fun h => by simpa [isAncestor, rightChild] using hSR.isAncestor_root v h)
  refine ⟨hdisj, hni, ⟨fun u hu => (Finset.mem_insert.mp hu).elim (· ▸ isAncestor_refl _)
      fun huLR => (Finset.mem_union.mp huLR).elim
        (fun h => isAncestor_trans (isAncestor_leftChild v hvL) (hSL.isAncestor_root u h))
        (fun h => isAncestor_trans (isAncestor_rightChild v hvL) (hSR.isAncestor_root u h)),
    fun u hu hne => (Finset.mem_insert.mp hu).elim (absurd · hne) fun huLR =>
      (Finset.mem_union.mp huLR).elim
        (fun huL => if he : u = leftChild v hvL then by simp [he, parentNode_leftChild] else
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (hSL.closed_parent u huL he)))
        (fun huR => if he : u = rightChild v hvL then by simp [he, parentNode_rightChild] else
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (hSR.closed_parent u huR he)))⟩⟩

private lemma subtreeOverflow_ge_sub {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) (v : PathNode L) :
    ∀ S : Finset (PathNode L), SubtreeClosed v S →
      (∑ u ∈ S, c u) ≤ Z * S.card + subtreeOverflow Z c v := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    intro S hScl
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · simp only [Finset.eq_singleton_iff_unique_mem.mpr ⟨hScl.mem_root hSne, fun u hu =>
          isAncestor_leaf_eq hvL (hScl.isAncestor_root u hu)⟩,
        subtreeOverflow_of_eq Z c hvL, Finset.sum_singleton, Finset.card_singleton, mul_one]
      omega
  | node v hvL ihL ihR =>
    intro S hScl
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · set SL := S.filter (isAncestor (leftChild v hvL) · = true)
      set SR := S.filter (isAncestor (rightChild v hvL) · = true)
      have hcl_ch (ch : PathNode L) (hch : ch.level.val = v.level.val + 1) :
          SubtreeClosed ch (S.filter (isAncestor ch · = true)) :=
        ⟨fun _ hu => (Finset.mem_filter.mp hu).2, fun u hu hune => by
          simp only [Finset.mem_filter] at hu ⊢
          exact ⟨hScl.closed_parent u hu.1 fun heq => by simpa [isAncestor, heq, hch] using hu.2,
            isAncestor_parent_of_ne hu.2 hune⟩⟩
      have hL := ihL SL (hcl_ch _ rfl)
      have hR := ihR SR (hcl_ch _ rfl)
      obtain ⟨hdisj, hv_notin, _⟩ := subtreeClosed_insert hvL (hcl_ch _ rfl) (hcl_ch _ rfl)
      have hSunion : S = insert v (SL ∪ SR) := Finset.ext fun u => by
        simp only [Finset.mem_insert, Finset.mem_union, SL, SR, Finset.mem_filter]
        exact ⟨fun hu => if heq : u = v then Or.inl heq else Or.inr
          (((isAncestor_sub_cases hvL).mp ⟨hScl.isAncestor_root u hu, heq⟩).imp
            (⟨hu, ·⟩) (⟨hu, ·⟩)),
          by rintro (rfl | ⟨hu, _⟩ | ⟨hu, _⟩) <;> [exact hScl.mem_root hSne; exact hu; exact hu]⟩
      rw [subtreeOverflow_of_lt Z c hvL, hSunion, Finset.card_insert_of_notMem hv_notin,
        Finset.card_union_of_disjoint hdisj, Finset.sum_insert hv_notin, Finset.sum_union hdisj,
        Nat.mul_add, Nat.mul_add, mul_one]
      dsimp only [SL, SR] at hL hR
      omega

private lemma exists_subtree_ge_subtreeOverflow {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ)
    (v : PathNode L) :
    ∃ S : Finset (PathNode L), (0 < subtreeOverflow Z c v → S.Nonempty) ∧ SubtreeClosed v S ∧
      Z * S.card + subtreeOverflow Z c v ≤ ∑ u ∈ S, c u := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    rw [subtreeOverflow_of_eq Z c hvL]
    by_cases hpos : c v ≤ Z
    · exact ⟨∅, fun h => by omega, ⟨by simp, by simp⟩, by simp; omega⟩
    · exact ⟨{v}, fun _ => Finset.singleton_nonempty v,
        ⟨fun u hu => Finset.mem_singleton.mp hu ▸ isAncestor_refl v,
          fun u hu => absurd (Finset.mem_singleton.mp hu)⟩, by simp; omega⟩
  | node v hvL ihL ihR =>
    rw [subtreeOverflow_of_lt Z c hvL]
    obtain ⟨SL, _, hSLcl, hSLsum⟩ := ihL
    obtain ⟨SR, _, hSRcl, hSRsum⟩ := ihR
    by_cases hpos : c v + subtreeOverflow Z c (leftChild v hvL) +
        subtreeOverflow Z c (rightChild v hvL) ≤ Z
    · exact ⟨∅, fun h => by omega, ⟨by simp, by simp⟩, by simp; omega⟩
    · obtain ⟨hdisj, hv_notin, hcl⟩ := subtreeClosed_insert hvL hSLcl hSRcl
      refine ⟨insert v (SL ∪ SR), fun _ => Finset.insert_nonempty _ _, hcl, ?_⟩
      rw [Finset.card_insert_of_notMem hv_notin, Finset.card_union_of_disjoint hdisj,
        Finset.sum_insert hv_notin, Finset.sum_union hdisj, Nat.mul_add, Nat.mul_add, mul_one]
      omega

/-- **Rooted-subtree overflow characterization** (`arXiv:1202.5150v3` §5.2, Lemma 2, p. 12):
bottom-up post-processing overflows capacity `Z` by more than `R` iff some nonempty rooted
subtree `T` has total block load strictly greater than `Z * T.card + R`. -/
theorem postProcess_stash_gt_iff_exists_rootSubtree {L : ℕ} (Z : ℕ) (c : PathNode L → ℕ) (R : ℕ) :
    overflow Z c > R ↔ ∃ T : RootSubtree L, (∑ v ∈ T.nodes, c v) > Z * T.card + R := by
  rw [overflow]
  refine ⟨fun hgt => ?_, fun ⟨T, hsum⟩ => ?_⟩
  · obtain ⟨S, hSne, hcl, hsum⟩ := exists_subtree_ge_subtreeOverflow Z c (rootNode L)
    exact ⟨⟨S, hSne (by omega), fun v hv => if hvrt : v = rootNode L then
      by simpa [hvrt, parentNode, rootNode] using hv else hcl.closed_parent v hv hvrt⟩,
      by dsimp only [RootSubtree.card]; omega⟩
  · have := subtreeOverflow_ge_sub Z c (rootNode L) T.nodes T.subtreeClosed
    dsimp only [RootSubtree.card] at hsum
    omega

/-! ### Post-Processing Coupling with Infinite-Bucket ORAM (Lemma 1) -/

private structure CoupledStates {L N : ℕ} {Val : Type*} (Z : ℕ) (mem : Fin N → Val)
    (zSt infSt : PathORAMState L N Val) : Prop where
  zInv : ORAMInvariant (some Z) mem zSt
  infInv : ORAMInvariant none mem infSt
  infStash : infSt.stash = []
  posMap_eq : zSt.posMap = infSt.posMap
  anc : ∀ a uInf uZ, inBucket infSt a uInf → inBucket zSt a uZ → isAncestor uZ uInf = true
  full : ∀ a uInf v, inBucket infSt a uInf → isAncestor v uInf = true →
    (inStash zSt a ∨ ∃ uZ, inBucket zSt a uZ ∧ uZ ≠ v ∧ isAncestor uZ v = true) →
    (zSt.tree v).length = Z

private lemma sum_isAncestor_leaf {L : ℕ} {v : PathNode L} (hvL : v.level.val = L)
    (f : PathNode L → ℕ) : (∑ u : PathNode L, if isAncestor v u then f u else 0) = f v := by
  simpa [isAncestor_refl] using Finset.sum_eq_single v
    (fun u _ hne => ite_eq_right_iff.mpr fun hc => absurd (isAncestor_leaf_eq hvL hc) hne)
    (fun h => absurd (Finset.mem_univ v) h)

private lemma sum_isAncestor_split {L : ℕ} (v : PathNode L) (h : v.level.val < L)
    (f : PathNode L → ℕ) :
    (∑ u : PathNode L, if isAncestor v u then f u else 0) = f v +
      (∑ u : PathNode L, if isAncestor (leftChild v h) u then f u else 0) +
      (∑ u : PathNode L, if isAncestor (rightChild v h) u then f u else 0) := by
  rw [show f v = ∑ u : PathNode L, if u = v then f u else 0 by simp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases huv : u = v
  · subst huv
    simp [isAncestor, leftChild, rightChild]
  · by_cases hL : isAncestor (leftChild v h) u = true <;>
      by_cases hR : isAncestor (rightChild v h) u = true
    · exact absurd ⟨hL, hR⟩ (isAncestor_leftChild_disjoint_rightChild v h u)
    · simp [huv, isAncestor_trans (isAncestor_leftChild v h) hL, hL, hR]
    · simp [huv, isAncestor_trans (isAncestor_rightChild v h) hR, hL, hR]
    · have hvf : isAncestor v u = false := Bool.eq_false_iff.mpr fun hc =>
        ((isAncestor_sub_cases h).mp ⟨hc, huv⟩).elim hL hR
      simp [huv, hvf, hL, hR]

private lemma postProcessPool_mem_subtree {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) (v : PathNode L) :
    ∀ b ∈ postProcessPool Z tree v, ∃ u, isAncestor v u = true ∧ b ∈ tree u := by
  induction v using PathNode.ind with
  | leaf v hvL => exact fun b hb => ⟨v, isAncestor_refl v, postProcessPool_of_eq Z tree hvL ▸ hb⟩
  | node v hvL ihL ihR =>
    intro b hb
    simp only [postProcessPool_of_lt Z tree hvL, List.mem_append] at hb
    rcases hb with (hbv | hbL) | hbR
    · exact ⟨v, isAncestor_refl v, hbv⟩
    · exact (ihL b (List.mem_of_mem_drop hbL)).imp fun _ h =>
        ⟨isAncestor_trans (isAncestor_leftChild v hvL) h.1, h.2⟩
    · exact (ihR b (List.mem_of_mem_drop hbR)).imp fun _ h =>
        ⟨isAncestor_trans (isAncestor_rightChild v hvL) h.1, h.2⟩

private lemma postProcessPool_descendant_placed {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) (v : PathNode L) :
    ∀ u b, isAncestor v u = true → b ∈ tree u →
      (∃ w, isAncestor v w = true ∧ b ∈ (postProcessPool Z tree w).take Z) ∨
        b ∈ postProcessPool Z tree v := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    exact fun u b hvu hbu =>
      Or.inr (postProcessPool_of_eq Z tree hvL ▸ isAncestor_leaf_eq hvL hvu ▸ hbu)
  | node v hvL ihL ihR =>
    intro u b hvu hbu
    rw [postProcessPool_of_lt Z tree hvL]
    have hch {ch : PathNode L} (hvc : isAncestor v ch = true)
        (hres : (∃ w, isAncestor ch w = true ∧ b ∈ (postProcessPool Z tree w).take Z) ∨
          b ∈ postProcessPool Z tree ch) :
        (∃ w, isAncestor v w = true ∧ b ∈ (postProcessPool Z tree w).take Z) ∨
          b ∈ (postProcessPool Z tree ch).drop Z :=
      hres.elim (fun ⟨w, hcw, hbw⟩ => Or.inl ⟨w, isAncestor_trans hvc hcw, hbw⟩) fun hbch =>
        open Classical in
        if hm : b ∈ (postProcessPool Z tree ch).take Z then Or.inl ⟨ch, hvc, hm⟩
        else Or.inr ((List.mem_append.mp
          ((List.take_append_drop Z (postProcessPool Z tree ch)).symm ▸ hbch)).resolve_left hm)
    exact if heq : u = v then Or.inr (List.mem_append_left _ (List.mem_append_left _ (heq ▸ hbu)))
      else ((isAncestor_sub_cases hvL).mp ⟨hvu, heq⟩).elim
        (fun hLu => (hch (isAncestor_leftChild v hvL) (ihL u b hLu hbu)).imp_right
          (List.mem_append_left _ ∘ List.mem_append_right _))
        (fun hRu => (hch (isAncestor_rightChild v hvL) (ihR u b hRu hbu)).imp_right
          (List.mem_append_right _))

private lemma postProcessPool_countP_sum {L N : ℕ} {Val : Type*} (Z : ℕ)
    (tree : PathNode L → List (Block N Val)) (v : PathNode L) (q : Block N Val → Bool) :
    ((postProcessPool Z tree v).drop Z).countP q +
      ∑ u : PathNode L, (if isAncestor v u then
        ((postProcessPool Z tree u).take Z).countP q else 0) =
    ∑ u : PathNode L, if isAncestor v u then (tree u).countP q else 0 := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    rw [sum_isAncestor_leaf hvL, sum_isAncestor_leaf hvL, postProcessPool_of_eq Z tree hvL,
      add_comm, ← List.countP_append, List.take_append_drop]
  | node v hvL ihL ihR =>
    rw [sum_isAncestor_split v hvL (fun u => ((postProcessPool Z tree u).take Z).countP q),
      sum_isAncestor_split v hvL (fun u => (tree u).countP q)]
    have hcnt := congrArg (List.countP q) (List.take_append_drop Z (postProcessPool Z tree v))
    have hpl := congrArg (List.countP q) (postProcessPool_of_lt Z tree hvL)
    simp only [List.countP_append] at hcnt hpl
    omega

private lemma postProcess_coupled {L N : ℕ} {Val : Type*} (Z : ℕ) {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant none mem st) (hstash : st.stash = []) :
    CoupledStates Z mem (postProcess Z st) st := by
  have hzInv : ORAMInvariant (some Z) mem (postProcess Z st) :=
    ⟨fun _ hZ _ => Option.some.inj hZ ▸ List.length_take_le _ _,
     fun a => by
       have h4 := postProcessPool_countP_sum Z st.tree (rootNode L) (fun b => b.addr == a)
       have h1 := hinv.count_eq_one a
       simp only [isAncestor_rootNode, ↓reduceIte, hstash, List.countP_nil, zero_add] at h4 h1
       simpa [postProcess, hstash] using h4.trans h1,
     fun b hb => by
       simp only [postProcess, hstash, List.nil_append] at hb
       obtain ⟨u, _, hbu⟩ := postProcessPool_mem_subtree Z st.tree (rootNode L) b
         (List.mem_of_mem_drop hb)
       exact (hinv.tree_mem u b hbu).2,
     fun v b hb => by
       obtain ⟨u, hvu, hbu⟩ := postProcessPool_mem_subtree Z st.tree v b (List.mem_of_mem_take hb)
       exact ⟨onPath_of_isAncestor hvu (hinv.tree_mem u b hbu).1, (hinv.tree_mem u b hbu).2⟩⟩
  refine ⟨hzInv, hinv, hstash, rfl,
    fun a uInf uZ ⟨bI, hbI, hI⟩ ⟨bZ, hbZ, hZ⟩ => by
      obtain ⟨u', huZ, hbu'⟩ :=
        postProcessPool_mem_subtree Z st.tree uZ bZ (List.mem_of_mem_take hbZ)
      rwa [← oramInv_bucket_eq hinv ⟨bZ, hbu', hZ⟩ ⟨bI, hbI, hI⟩],
    fun a uInf v ⟨b, hb, hba⟩ hvu hby => ?_⟩
  subst hba
  have hnb {w} (hvw : isAncestor v w = true) (hbw : b ∈ (postProcessPool Z st.tree w).take Z) :
      False := hby.elim (fun hst => oramInv_not_stash_and_bucket hzInv hst ⟨b, hbw, rfl⟩)
    fun ⟨uZ, huZ, hne, huv⟩ =>
      hne (isAncestor_antisymm huv (oramInv_bucket_eq hzInv huZ ⟨b, hbw, rfl⟩ ▸ hvw))
  rcases postProcessPool_descendant_placed Z st.tree v uInf b hvu hb with ⟨w, hvw, hbw⟩ | hbv
  · exact False.elim (hnb hvw hbw)
  · have hpos := List.length_pos_of_mem ((List.mem_append.mp
      ((List.take_append_drop Z (postProcessPool Z st.tree v)).symm ▸ hbv)).resolve_left
      (hnb (isAncestor_refl v)))
    simp only [postProcess, List.length_take, List.length_drop] at hpos ⊢
    omega

/-- `initPathORAMState Z pm₀ mem₀` satisfies the capacity-`Z` Path ORAM invariant. -/
theorem initPathORAMState_invariant {L N : ℕ} {Val : Type*} (Z : ℕ)
    (pm₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val) :
    PathORAMInvariant Z mem₀ (initPathORAMState Z pm₀ mem₀) :=
  (postProcess_coupled Z (initInfState_invariant pm₀ mem₀) rfl).zInv

private lemma oramStep_coupled_anc {L N Z : ℕ} {Val : Type*} [Inhabited Val]
    {mem : Fin N → Val} {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt)
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) :
    let zSt' := (oramStep (some Z) zSt op newLeaf).state
    let infSt' := (oramStep none infSt op newLeaf).state
    ∀ a uI' uZ', inBucket infSt' a uI' → inBucket zSt' a uZ' → isAncestor uZ' uI' = true := by
  obtain ⟨_, hzInv', _⟩ := oramStep_invariant_preserved hc.zInv op newLeaf
  obtain ⟨_, hiInv', _⟩ := oramStep_invariant_preserved hc.infInv op newLeaf
  set oldLeaf := infSt.posMap op.addr
  set pm' := Function.update infSt.posMap op.addr newLeaf
  set zSt' := (oramStep (some Z) zSt op newLeaf).state
  set infSt' := (oramStep none infSt op newLeaf).state
  dsimp only
  rintro a uI' uZ' ⟨bI, hbI, rfl⟩ ⟨bZ, hbZ, hbZa⟩
  by_cases huZ : onPath oldLeaf uZ' = true
  · have htrZ : onPath (pm' bI.addr) uZ' = true := by
      simpa [hbZa, zSt', oramStep, hc.posMap_eq] using (hzInv'.tree_mem uZ' bZ hbZ).1
    have htrI : onPath (pm' bI.addr) uI' = true := (hiInv'.tree_mem uI' bI hbI).1
    refine isAncestor_of_onPath_of_le htrZ htrI ?_
    by_cases huI : onPath oldLeaf uI' = true
    · dsimp only [infSt', oramStep] at hbI
      exact (evictPath_spec (Val := Val) none oldLeaf pm' _ _ fun _ => by
          simp [oldLeaf]).deepest_none
        rfl bI uI'.level (List.mem_finRange _) (eq_pathNode_of_onPath huI ▸ hbI)
        uZ'.level (List.mem_finRange _) (eq_pathNode_of_onPath huZ ▸ htrZ)
    · exact by_contra fun hgt => huI
        (onPath_of_isAncestor (isAncestor_of_onPath_of_le htrI htrZ (by omega)) huZ)
  · rw [oramStep_out (some Z) zSt op newLeaf (hc.posMap_eq.symm ▸ Bool.eq_false_iff.mpr huZ)] at hbZ
    have huIf : onPath oldLeaf uI' = false := Bool.eq_false_iff.mpr fun huI =>
      (oramStep_src none infSt op newLeaf (Or.inr ⟨uI', huI, hbI⟩)).elim
        (fun ⟨_, hqs, _⟩ => by simp [hc.infStash] at hqs)
        fun ⟨u0, hu0, hu0b⟩ => huZ (onPath_of_isAncestor (hc.anc _ u0 uZ' hu0b ⟨bZ, hbZ, hbZa⟩) hu0)
    exact hc.anc _ uI' uZ' ⟨bI, oramStep_out none infSt op newLeaf huIf ▸ hbI, rfl⟩ ⟨bZ, hbZ, hbZa⟩

private lemma oramStep_coupled_full {L N Z : ℕ} {Val : Type*} [Inhabited Val]
    {mem : Fin N → Val} {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt)
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) :
    let zSt' := (oramStep (some Z) zSt op newLeaf).state
    let infSt' := (oramStep none infSt op newLeaf).state
    ∀ a uI' v, inBucket infSt' a uI' → isAncestor v uI' = true →
      (inStash zSt' a ∨ ∃ uZ', inBucket zSt' a uZ' ∧ uZ' ≠ v ∧ isAncestor uZ' v = true) →
      (zSt'.tree v).length = Z := by
  obtain ⟨_, hiInv', _⟩ := oramStep_invariant_preserved hc.infInv op newLeaf
  set oldLeaf := infSt.posMap op.addr
  set pm' := Function.update infSt.posMap op.addr newLeaf
  set zSt' := (oramStep (some Z) zSt op newLeaf).state
  set infSt' := (oramStep none infSt op newLeaf).state
  dsimp only
  rintro a uI' v ⟨bI, hbI, rfl⟩ hvu hby
  by_cases hv : onPath oldLeaf v = true
  · have hvpos : onPath (pm' bI.addr) (pathNode oldLeaf v.level) = true :=
      eq_pathNode_of_onPath hv ▸ onPath_of_isAncestor hvu (hiInv'.tree_mem uI' bI hbI).1
    dsimp only [zSt', oramStep, inStash, inBucket] at hby ⊢
    rw [hc.posMap_eq] at hby ⊢
    rw [eq_pathNode_of_onPath hv]
    have hby' := fun pool => (evictPath_spec (some Z) oldLeaf pm' pool
      (fun u => if onPath oldLeaf u then [] else zSt.tree u) fun _ => by simp).bypass_full Z rfl
    exact hby.elim
      (fun ⟨bZ, hbZ, hbZa⟩ =>
        hby' _ bZ v.level (List.mem_finRange _) (hbZa.symm ▸ hvpos) (Or.inl hbZ))
      fun ⟨uZ', ⟨bZ, hbZ, hbZa⟩, hne, huv⟩ => hby' _ bZ v.level (List.mem_finRange _)
        (hbZa.symm ▸ hvpos) (Or.inr ⟨uZ'.level, List.mem_finRange _,
          lt_of_le_of_ne (by simpa [isAncestor] using huv : _ ∧ _).1
            fun he => hne (isAncestor_eq_of_level_eq huv he),
          eq_pathNode_of_onPath (onPath_of_isAncestor huv hv) ▸ hbZ⟩)
  · rw [oramStep_out none infSt op newLeaf
      (Bool.eq_false_iff.mpr fun h => hv (onPath_of_isAncestor hvu h))] at hbI
    rw [oramStep_out (some Z) zSt op newLeaf (hc.posMap_eq.symm ▸ Bool.eq_false_iff.mpr hv)]
    refine hc.full _ uI' v ⟨bI, hbI, rfl⟩ hvu ?_
    have hsrc {bZ : Block N Val} (hbZa : bZ.addr = bI.addr)
        (hs : bZ ∈ zSt'.stash ∨ ∃ u0, onPath (zSt.posMap op.addr) u0 = true ∧ bZ ∈ zSt'.tree u0) :
        inStash zSt bI.addr ∨ ∃ u0, inBucket zSt bI.addr u0 ∧ u0 ≠ v ∧ isAncestor u0 v = true :=
      (hbZa ▸ oramStep_src (some Z) zSt op newLeaf hs : inStash zSt bI.addr ∨ _).imp_right
        fun ⟨u0, hu0, hb0⟩ =>
          let hu0I := hc.anc _ uI' u0 ⟨bI, hbI, rfl⟩ hb0
          let hlt : u0.level.val < v.level.val := by_contra fun hge =>
            hv (onPath_of_isAncestor (isAncestor_total_of_ancestor hvu hu0I (by omega))
              (by rwa [hc.posMap_eq] at hu0))
          ⟨u0, hb0, fun h => hlt.ne (congrArg (·.level.val) h),
            isAncestor_total_of_ancestor hu0I hvu hlt.le⟩
    exact hby.elim (fun ⟨_, hbZ, hbZa⟩ => hsrc hbZa (Or.inl hbZ))
      fun ⟨uZ', ⟨bZ, hbZ, hbZa⟩, hne, huv⟩ => if huZ : onPath oldLeaf uZ' = true then
        hsrc hbZa (Or.inr ⟨uZ', hc.posMap_eq.symm ▸ huZ, hbZ⟩)
      else Or.inr ⟨uZ', ⟨bZ, oramStep_out (some Z) zSt op newLeaf
        (by simpa [oldLeaf, hc.posMap_eq] using Bool.eq_false_iff.mpr huZ) ▸ hbZ, hbZa⟩, hne, huv⟩

private lemma oramStep_coupled_preserved {L N Z : ℕ} {Val : Type*} [Inhabited Val]
    {mem : Fin N → Val} {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt)
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) :
    let zRes := oramStep (some Z) zSt op newLeaf
    let infRes := oramStep none infSt op newLeaf
    zSt.posMap op.addr = infSt.posMap op.addr ∧ zRes.outVal = infRes.outVal ∧
      CoupledStates Z (Function.update mem op.addr (op.writeVal.getD (mem op.addr)))
        zRes.state infRes.state := by
  obtain ⟨hzOut, hzInv', _⟩ := oramStep_invariant_preserved hc.zInv op newLeaf
  obtain ⟨hiOut, hiInv', hiSt'⟩ := oramStep_invariant_preserved hc.infInv op newLeaf
  exact ⟨congrFun hc.posMap_eq _, hzOut.trans hiOut.symm,
    ⟨hzInv', hiInv', hiSt' rfl, by simp only [oramStep, hc.posMap_eq],
      oramStep_coupled_anc hc op newLeaf, oramStep_coupled_full hc op newLeaf⟩⟩

open Classical in
private lemma inSub_eq_ite {L N : ℕ} {Val : Type*} {cap : Option ℕ} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st) (v : PathNode L) (a : Fin N) :
    (∑ u : PathNode L, if isAncestor v u then (st.tree u).countP (fun b => b.addr == a) else 0) =
      if ∃ u, isAncestor v u = true ∧ inBucket st a u then 1 else 0 := by
  split_ifs with h
  · obtain ⟨u, hvu, b, hb, hba⟩ := h
    have hpos : 0 < (st.tree u).countP (fun q => q.addr == a) :=
      List.countP_pos_iff.mpr ⟨b, hb, by simp [hba]⟩
    have hlo := Finset.single_le_sum (f := fun w : PathNode L =>
        if isAncestor v w then (st.tree w).countP (fun b => b.addr == a) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have hhi := Finset.sum_le_sum (s := Finset.univ) fun w _ =>
      show (if isAncestor v w then (st.tree w).countP (fun b => b.addr == a) else 0) ≤
        (st.tree w).countP (fun b => b.addr == a) by split_ifs <;> omega
    have := hinv.count_eq_one a
    simp only [hvu, ↓reduceIte] at hlo
    omega
  · exact Finset.sum_eq_zero fun u _ => by
      split_ifs with hvu
      · exact List.countP_eq_zero.mpr fun b hb => by simpa using fun hba => h ⟨u, hvu, b, hb, hba⟩
      · rfl

private def subtreeCount {L N : ℕ} {Val : Type*} (st : PathORAMState L N Val)
    (v : PathNode L) : ℕ :=
  ∑ u : PathNode L, if isAncestor v u then (st.tree u).length else 0

private lemma subtreeCount_eq_sum_countP {L N : ℕ} {Val : Type*}
    (st : PathORAMState L N Val) (v : PathNode L) :
    subtreeCount st v = ∑ a : Fin N, ∑ u : PathNode L,
      if isAncestor v u then (st.tree u).countP (fun b => b.addr == a) else 0 := by
  dsimp only [subtreeCount]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [length_eq_sum_countP]

private lemma coupled_subtreeCount_le {L N Z : ℕ} {Val : Type*} {mem : Fin N → Val}
    {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt) (v : PathNode L) :
    subtreeCount zSt v ≤ subtreeCount infSt v := by
  rw [subtreeCount_eq_sum_countP, subtreeCount_eq_sum_countP]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [inSub_eq_ite hc.zInv, inSub_eq_ite hc.infInv]
  split_ifs with hz hi <;> try omega
  obtain ⟨uZ, hvuZ, hbuZ⟩ := hz
  exact (oramInv_exists_loc hc.infInv a).elim (fun ⟨_, hb, _⟩ => by simp [hc.infStash] at hb)
    fun ⟨uI, hbuI⟩ => absurd ⟨uI, isAncestor_trans hvuZ (hc.anc a uI uZ hbuI hbuZ), hbuI⟩ hi

private lemma coupled_subtreeCount_lt_full {L N Z : ℕ} {Val : Type*} {mem : Fin N → Val}
    {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt) (v : PathNode L)
    (hlt : subtreeCount zSt v < subtreeCount infSt v) :
    (zSt.tree v).length = Z := by
  rw [subtreeCount_eq_sum_countP, subtreeCount_eq_sum_countP] at hlt
  obtain ⟨a, _, ha⟩ := Finset.exists_lt_of_sum_lt hlt
  rw [inSub_eq_ite hc.zInv, inSub_eq_ite hc.infInv] at ha
  split_ifs at ha with hz _ hi <;> try omega
  obtain ⟨uI, hvuI, hbuI⟩ := hi
  refine hc.full a uI v hbuI hvuI <| (oramInv_exists_loc hc.zInv a).imp_right fun ⟨uZ, hbuZ⟩ => ?_
  have huZI := hc.anc a uI uZ hbuI hbuZ
  have hlt' : uZ.level.val < v.level.val := by_contra fun hge =>
    hz ⟨uZ, isAncestor_total_of_ancestor hvuI huZI (by omega), hbuZ⟩
  exact ⟨uZ, hbuZ, fun h => hlt'.ne (congrArg (·.level.val) h),
    isAncestor_total_of_ancestor huZI hvuI hlt'.le⟩

private lemma coupled_subtree_ind {L N Z : ℕ} {Val : Type*} {mem : Fin N → Val}
    {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt) (v : PathNode L) :
    (zSt.tree v).length = ((postProcess Z infSt).tree v).length ∧
      subtreeCount infSt v - subtreeCount zSt v =
        ((postProcessPool Z infSt.tree v).drop Z).length := by
  have hfinish (u : PathNode L)
      (hs : (zSt.tree u).length + (subtreeCount infSt u - subtreeCount zSt u) =
        (postProcessPool Z infSt.tree u).length) :
      (zSt.tree u).length = ((postProcess Z infSt).tree u).length ∧
        subtreeCount infSt u - subtreeCount zSt u =
          ((postProcessPool Z infSt.tree u).drop Z).length := by
    have := coupled_subtreeCount_le hc u
    have := hc.zInv.bucket_le Z rfl u
    simp only [postProcess, List.length_take, List.length_drop]
    rcases lt_or_ge (subtreeCount zSt u) (subtreeCount infSt u) with h | h
    · have := coupled_subtreeCount_lt_full hc u h
      omega
    · omega
  induction v using PathNode.ind with
  | leaf v hvL =>
    refine hfinish v ?_
    have := coupled_subtreeCount_le hc v
    simp only [postProcessPool_of_eq Z infSt.tree hvL, subtreeCount,
      sum_isAncestor_leaf hvL] at this ⊢
    omega
  | node v hvL ihL ihR =>
    refine hfinish v ?_
    have hsz := sum_isAncestor_split v hvL (fun u => (zSt.tree u).length)
    have hsi := sum_isAncestor_split v hvL (fun u => (infSt.tree u).length)
    have := coupled_subtreeCount_le hc (leftChild v hvL)
    have := coupled_subtreeCount_le hc (rightChild v hvL)
    have := coupled_subtreeCount_le hc v
    simp only [postProcessPool_of_lt Z infSt.tree hvL, List.length_append, ← ihL.2, ← ihR.2]
    dsimp only [subtreeCount] at *
    omega

private lemma coupled_counts_eq {L N Z : ℕ} {Val : Type*} {mem : Fin N → Val}
    {zSt infSt : PathORAMState L N Val} (hc : CoupledStates Z mem zSt infSt) :
    (∀ v : PathNode L, (zSt.tree v).length = ((postProcess Z infSt).tree v).length) ∧
      zSt.stash.length = (postProcess Z infSt).stash.length := by
  refine ⟨fun v => (coupled_subtree_ind hc v).1, ?_⟩
  have htot : ∀ {cap} {st : PathORAMState L N Val}, ORAMInvariant cap mem st →
      st.stash.length + subtreeCount st (rootNode L) = N := @fun _ st hi => by
    rw [length_eq_sum_countP, subtreeCount_eq_sum_countP, ← Finset.sum_add_distrib]
    simpa [isAncestor_rootNode] using
      Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hi.count_eq_one a
  have := (coupled_subtree_ind hc (rootNode L)).2
  have := htot hc.zInv
  have := htot hc.infInv
  simp only [postProcess, hc.infStash, List.nil_append, List.length_nil] at *
  omega

/-- **Post-processing equivalence** (`arXiv:1202.5150v3` §5.1, Lemma 1, pp. 11–12): deterministic
step-by-step equivalence between `Z`-Path ORAM (initialized via `initPathORAMState Z pm₀ mem₀`) and
bottom-up post-processing of infinite-bucket ORAM (initialized via `initInfState pm₀ mem₀`): access
patterns, read outputs, position maps, bucket lengths, and stash length agree identically at every
step. -/
theorem pathORAM_eq_postProcess_infORAM {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (pm₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val)
    (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L)) :
    let zRes := oramRun (some Z) (initPathORAMState Z pm₀ mem₀) ops fresh
    let infRes := oramRun none (initInfState pm₀ mem₀) ops fresh
    zRes.accesses = infRes.accesses ∧ zRes.outputs = infRes.outputs ∧
      zRes.finalState.posMap = infRes.finalState.posMap ∧
      (∀ v : PathNode L,
        (zRes.finalState.tree v).length = ((postProcess Z infRes.finalState).tree v).length) ∧
      zRes.finalState.stash.length =
        overflow Z (fun v => (infRes.finalState.tree v).length) := by
  have hrun : ∀ {q'} {mem} {zSt infSt : PathORAMState L N Val}, CoupledStates Z mem zSt infSt →
      ∀ (ops' : Fin q' → ORAMOp N Val) (fresh' : Fin q' → Fin (2 ^ L)),
      (oramRun (some Z) zSt ops' fresh').accesses = (oramRun none infSt ops' fresh').accesses ∧
      (oramRun (some Z) zSt ops' fresh').outputs = (oramRun none infSt ops' fresh').outputs ∧
      CoupledStates Z (evalMem mem ops').finalMem
        (oramRun (some Z) zSt ops' fresh').finalState
        (oramRun none infSt ops' fresh').finalState := by
    intro q'
    induction q' with
    | zero => exact fun hc _ _ => ⟨rfl, rfl, hc⟩
    | succ q' ih =>
      intro _ _ _ hc ops' fresh'
      obtain ⟨hacc0, hout0, hc1⟩ := oramStep_coupled_preserved hc (ops' 0) (fresh' 0)
      obtain ⟨hp, hv, hc'⟩ := ih hc1 (fun i => ops' i.succ) (fun i => fresh' i.succ)
      exact ⟨funext (Fin.cases hacc0 fun j => congrFun hp j),
        funext (Fin.cases hout0 fun j => congrFun hv j), hc'⟩
  obtain ⟨hp, hv, hc⟩ :=
    hrun (postProcess_coupled Z (initInfState_invariant pm₀ mem₀) rfl) ops fresh
  obtain ⟨htree, hstash⟩ := coupled_counts_eq hc
  exact ⟨hp, hv, hc.posMap_eq, htree,
    hstash.trans (postProcess_stash_length_eq_overflow Z _ hc.infStash)⟩

end Cslib.Crypto.Protocols.ORAM.PathORAM
