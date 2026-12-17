/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.ForestTrace
public import CslibFrontier.DataStructure.DisjointSet.UnionFind
import CslibFrontier.Tactic.FinsetCard

/-!
# Concrete `UnionFind.run` Trace Coupling and Pure-Query Potential

This module bridges abstract colored-forest executions to concrete `UnionFind.run`
executions:

1. **Execution-to-Client Coupling (`ufPolicy`, `exec_to_unionFind_client`):** replays any
   `IsValidRankedForestExec` under full path compression (`ufPolicy N`) as an explicit
   `(spec N).Client PUnit` whose `UnionFind.run` step cost is at least `2 * q + c`.
2. **Pure-Query Potential (`runSameList`, `deepSet`, `runSameList_total_add_deepSet_le`):** tracks
   the number of nodes at depth `≥ 2` (`deepSet uf`) across sequences of pure `DisjointSet.same`
   queries, yielding the linear `4 * qs.length + n` pure-query upper bound in
   `CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound`.

## Main definitions

* `Cslib.DataStructure.DisjointSet.LowerBound.ufPolicy`: full-path-compression adversarial policy
  matching `Batteries.UnionFind` tie-breaking.
* `Cslib.DataStructure.DisjointSet.LowerBound.runSameList`: client executing a sequence of pure
  equivalence queries via `DisjointSet.same`.
* `Cslib.DataStructure.DisjointSet.LowerBound.deepSet`: finset of nodes at depth `≥ 2` in a
  `Batteries.UnionFind` forest.

## Main results

* `Cslib.DataStructure.DisjointSet.LowerBound.exec_to_unionFind_client`: compiles any
  `IsValidRankedForestExec (ufPolicy N)` into a concrete `UnionFind.run` client with cost
  `≥ 2 * q + c`.
* `Cslib.DataStructure.DisjointSet.LowerBound.runSameList_total_add_deepSet_le`: amortized
  potential bound `total + |deepSet final| ≤ 4 * qs.length + |deepSet init|`.
* `Cslib.DataStructure.DisjointSet.LowerBound.deepSet_card_le`: cardinality bound
  `(deepSet uf).card ≤ uf.size`.

## Implementation notes

Coupling lemmas translate `Fin N` indices directly via `⟨v.val, hsz.symm ▸ v.isLt⟩` (avoiding
statement-level `let` bindings), and `uf_step_union_coupled` reduces `UnionFind.compressWithSteps`
via `UnionFind.compressWithSteps_eq` to simplify its forest and root fields simultaneously. The
pure-query potential drop is discharged via `finset_card`.

## References

* [CLRS2009]
* [Tarjan1975]
* [Tarjan1979]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.DisjointSet.LowerBound

open Cslib.DataStructure Cslib.DataStructure.DisjointSet

/-! ### Coupling ranked executions to `UnionFind.run` -/

private theorem uf_parent_compress_chain {N : ℕ} (uf : Batteries.UnionFind)
    (F : ColoredPointerForest N N) (hsz : uf.size = N)
    (hpar : ∀ u : Fin N, uf.parent u.val = (F.parent u).val) :
    ∀ (f : ℕ) (v : Fin N),
      uf.rankMax - uf.rank v.val ≤ f →
      F.parent (F.parent^[f] v) = F.parent^[f] v →
      UnionFind.findSteps uf ⟨v.val, hsz.symm ▸ v.isLt⟩ = (rootChain F f v).length ∧
      uf.rootD v.val = (F.parent^[f] v).val ∧
      ∀ u : Fin N, (uf.find ⟨v.val, hsz.symm ▸ v.isLt⟩).1.parent u.val =
        (if u ∈ rootChain F f v then F.parent^[f] v else F.parent u).val
  | 0, v, hle, _ => absurd hle (by
      have := uf.lt_rankMax v.val
      omega)
  | f + 1, v, hle, hfix => by
    have hvlt : v.val < uf.size := hsz.symm ▸ v.isLt
    have harr : uf.arr[v.val].parent = (F.parent v).val :=
      (Batteries.UnionFind.parentD_eq hvlt).symm.trans (hpar v)
    by_cases hp : F.parent v = v
    · have harr_self : uf.arr[v.val].parent = v.val := by rw [harr, hp]
      have hrt : uf.rootD v.val = v.val :=
        Batteries.UnionFind.rootD_eq_self.mpr ((hpar v).trans (congrArg Fin.val hp))
      have hfix_it : F.parent^[f + 1] v = v := Function.iterate_fixed hp (f + 1)
      refine ⟨?_, by rw [hrt, hfix_it], fun u => ?_⟩
      · rw [UnionFind.findSteps_eq]
        simp only [harr_self, ↓reduceIte, rootChain, hp, List.length_singleton]
      · rw [UnionFind.find_parent_eq_parentD_findAux, Batteries.UnionFind.findAux_s,
          ite_eq_left harr_self, rootChain, ite_eq_left hp, hfix_it]
        by_cases huv : u = v
        · subst huv
          simp only [List.mem_singleton, ↓reduceIte, hpar u, hp]
        · simp only [List.mem_singleton, huv, ↓reduceIte, hpar u]
    · have harr_ne : uf.arr[v.val].parent ≠ v.val := fun h => hp (Fin.ext (harr.symm.trans h))
      have hrank := uf.rank'_lt v.val hvlt harr_ne
      have hmax := uf.lt_rankMax v.val
      have hfuel : uf.rankMax - uf.rank (F.parent v).val ≤ f := by
        rw [← harr]
        omega
      have hfix' : F.parent (F.parent^[f] (F.parent v)) = F.parent^[f] (F.parent v) := by
        simpa only [← Function.iterate_succ_apply] using hfix
      obtain ⟨hsteps, hrt_p, hpar'⟩ :=
        uf_parent_compress_chain uf F hsz hpar f (F.parent v) hfuel hfix'
      have hy_eq : (⟨uf.arr[v.val].parent, uf.parent'_lt v.val hvlt⟩ : Fin uf.size) =
          ⟨(F.parent v).val, hsz.symm ▸ (F.parent v).isLt⟩ := Fin.ext harr
      have hrt_v : uf.rootD v.val = (F.parent^[f + 1] v).val := by
        rw [← Batteries.UnionFind.rootD_parent, hpar v, hrt_p, ← Function.iterate_succ_apply]
      refine ⟨?_, hrt_v, fun u => ?_⟩
      · rw [UnionFind.findSteps_eq]
        simp only [harr_ne, ↓reduceIte, hy_eq, hsteps, rootChain, hp, List.length_cons]
      · rw [UnionFind.find_parent_eq_parentD_findAux, Batteries.UnionFind.parentD_findAux,
          rootChain, ite_eq_right hp]
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte, List.mem_cons_self, hrt_v]
        · have huv_val : u.val ≠ v.val := Fin.val_ne_of_ne huv
          simp only [huv_val, ↓reduceIte, List.mem_cons, huv, false_or, hy_eq]
          rw [← UnionFind.find_parent_eq_parentD_findAux, hpar' u, Function.iterate_succ_apply]

private theorem uf_compress_coupled {N : ℕ} (uf : Batteries.UnionFind)
    (F : ColoredPointerForest N N) (hsz : uf.size = N)
    (hpar : ∀ u : Fin N, uf.parent u.val = (F.parent u).val) (v : Fin N) :
    UnionFind.findSteps uf ⟨v.val, hsz.symm ▸ v.isLt⟩ = (rootChain F N v).length ∧
    uf.rootD v.val = (F.parent^[N] v).val ∧
    ∀ u : Fin N, (UnionFind.compressWithSteps uf ⟨v.val, hsz.symm ▸ v.isLt⟩).forest.parent u.val =
      (fullCompressParent F v u).val := by
  let f := max N (uf.rankMax - uf.rank v.val)
  have hit_eq : F.parent^[f] v = F.parent^[N] v :=
    iterate_eq_of_fixed_le (F.acyclic v) (Nat.le_max_left _ _)
  have hfix_f : F.parent (F.parent^[f] v) = F.parent^[f] v := by
    rw [hit_eq]
    exact F.acyclic v
  have hch_eq : rootChain F f v = rootChain F N v :=
    rootChain_indep F f N v hfix_f (F.acyclic v)
  obtain ⟨hs, hr, hp⟩ := uf_parent_compress_chain uf F hsz hpar f v (Nat.le_max_right _ _) hfix_f
  exact ⟨hs.trans (congrArg List.length hch_eq), hr.trans (congrArg Fin.val hit_eq), fun u => by
    rw [UnionFind.compressWithSteps_forest, hp u, hch_eq, hit_eq]
    rfl⟩

private theorem uf_compress_of_root {N : ℕ} (uf : Batteries.UnionFind)
    (F : ColoredPointerForest N N) (hsz : uf.size = N)
    (hpar : ∀ u : Fin N, uf.parent u.val = (F.parent u).val)
    {r : Fin N} (hr : F.parent r = r) :
    uf.rootD r.val = r.val ∧
    ∀ u : Fin N, (UnionFind.compressWithSteps uf ⟨r.val, hsz.symm ▸ r.isLt⟩).forest.parent u.val =
      (F.parent u).val := by
  obtain ⟨_, hrt, hp⟩ := uf_compress_coupled uf F hsz hpar r
  refine ⟨by rw [hrt, Function.iterate_fixed hr N], fun u => ?_⟩
  rw [hp u]
  simp only [fullCompressParent, rootChain_eq_of_parent_eq F hr,
    Function.iterate_fixed hr N, List.mem_singleton]
  by_cases hu : u = r
  · subst hu
    simp only [↓reduceIte, hr]
  · simp only [hu, ↓reduceIte]

private theorem prepend_op_client {N : ℕ} (o : Op N) (s : UnionFind.State N) (p : Partition N)
    {targetLen targetCost stepLb : ℕ}
    (hstep : stepLb ≤ (UnionFind.step s o).trace)
    (hrest : ∃ rc : (spec N).Client PUnit,
      ((spec N).clientHistory ((spec N).stepFn p o).1 rc).length = targetLen ∧
      targetCost ≤ total id (UnionFind.run (UnionFind.step s o).state rc).traces) :
    ∃ client : (spec N).Client PUnit,
      ((spec N).clientHistory p client).length = targetLen + 1 ∧
      stepLb + targetCost ≤ total id (UnionFind.run s client).traces := by
  obtain ⟨rc, hlen, hcost⟩ := hrest
  refine ⟨PFunctor.FreeM.lift (P := (spec N).signature) o >>= fun _ => rc, ?_, ?_⟩
  · simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift_bind',
      List.length_cons]
    exact congrArg (· + 1) hlen
  · change stepLb + targetCost ≤
      (UnionFind.step s o).trace + total id (UnionFind.run (UnionFind.step s o).state rc).traces
    exact Nat.add_le_add hstep hcost

/-- Adversarial policy matching `Batteries.UnionFind` equal-rank tie-breaking (`r₂` wins) and full
path compression. -/
@[expose] def ufPolicy (N : ℕ) : AdversaryPolicy N N where
  firstWins _ _ _ := false
  rewire F v := (fullCompressParent_valid F v).toForest
  valid_rewire F v := (fullCompressParent_valid F v).isValidPathRewire

private theorem uf_step_union_coupled {N : ℕ} (s : UnionFind.State N)
    (F : ColoredPointerForest N N) {grk : Fin N → ℕ} {r₁ r₂ : Fin N}
    (hr₁ : F.parent r₁ = r₁) (hr₂ : F.parent r₂ = r₂) (hne : r₁ ≠ r₂)
    (hgrk : grk r₁ = grk r₂)
    (hpar_s : ∀ u : Fin N, s.uf.parent u.val = (F.parent u).val)
    (hrank_s : ∀ u : Fin N, s.uf.rank u.val = grk u) :
    (∀ u : Fin N, (UnionFind.step s (.union r₁ r₂)).state.uf.parent u.val =
      (Function.update F.parent r₁ r₂ u).val) ∧
    (∀ u : Fin N, (UnionFind.step s (.union r₁ r₂)).state.uf.rank u.val =
      Function.update grk r₂ (grk r₂ + 1) u) := by
  dsimp only [UnionFind.step]
  obtain ⟨hrt₁, hpar₁⟩ := uf_compress_of_root s.uf F s.size_eq hpar_s hr₁
  obtain ⟨hrt₂, hpar₂⟩ := uf_compress_of_root _ F
    ((UnionFind.compressWithSteps_size _ _).trans s.size_eq) hpar₁ hr₂
  have hrt₂' : (s.uf.find ⟨r₁.val, s.size_eq.symm ▸ r₁.isLt⟩).1.rootD r₂.val = r₂.val := by
    simpa only [UnionFind.compressWithSteps_forest] using hrt₂
  have hrk_eq : s.uf.rank r₁.val = s.uf.rank r₂.val := by
    rw [hrank_s r₁, hrank_s r₂, hgrk]
  have hne_val : r₁.val ≠ r₂.val := Fin.val_ne_of_ne hne
  refine ⟨fun u => ?_, fun u => ?_⟩
  · rw [Batteries.UnionFind.parent_link]
    simp only [UnionFind.compressWithSteps_eq, hrt₁, hrt₂', hne_val, UnionFind.find_rank, hrk_eq,
      Nat.lt_irrefl, ↓reduceIte]
    rw [← UnionFind.compressWithSteps_forest, hpar₂ u]
    by_cases hu : u = r₁
    · subst hu
      simp only [↓reduceIte, Function.update_self]
    · simp only [Ne.symm (Fin.val_ne_of_ne hu), ↓reduceIte, Function.update_of_ne hu]
  · rw [UnionFind.rank_link]
    simp only [UnionFind.compressWithSteps_eq, hrt₁, hrt₂', ne_eq, hne_val, not_false_eq_true,
      UnionFind.find_rank, hrk_eq, true_and, hrank_s]
    by_cases hu : u = r₂
    · subst hu
      simp only [↓reduceIte, Function.update_self]
    · simp only [Ne.symm (Fin.val_ne_of_ne hu), ↓reduceIte, Function.update_of_ne hu]

private theorem uf_step_same_self_coupled {N : ℕ} (s : UnionFind.State N)
    (F : ColoredPointerForest N N) {grk : Fin N → ℕ}
    (hpar_s : ∀ u : Fin N, s.uf.parent u.val = (F.parent u).val)
    (hrank_s : ∀ u : Fin N, s.uf.rank u.val = grk u) (v : Fin N) :
    (∀ u : Fin N, (UnionFind.step s (.same v v)).state.uf.parent u.val =
      (fullCompressParent F v u).val) ∧
    (∀ u : Fin N, (UnionFind.step s (.same v v)).state.uf.rank u.val = grk u) ∧
    colorCrossings F.col (rootChain F N v) + 2 ≤ (UnionFind.step s (.same v v)).trace := by
  dsimp only [UnionFind.step]
  obtain ⟨hsteps₁, _, hpar₁⟩ := uf_compress_coupled s.uf F s.size_eq hpar_s v
  have hsz₁ : (UnionFind.compressWithSteps s.uf ⟨v.val, s.size_eq.symm ▸ v.isLt⟩).forest.size = N :=
    (UnionFind.compressWithSteps_size _ _).trans s.size_eq
  let F' : ColoredPointerForest N N := (fullCompressParent_valid F v).toForest
  obtain ⟨hsteps₂, _, hpar₂⟩ := uf_compress_coupled _ F' hsz₁ hpar₁ v
  refine ⟨fun u => (hpar₂ u).trans (congrArg Fin.val (fullCompressParent_idempotent F v u)),
    fun u => by simp only [UnionFind.compressWithSteps_forest, UnionFind.find_rank, hrank_s u], ?_⟩
  have hmap : colorCrossings F.col (rootChain F N v) ≤ colorCrossings id (rootChain F N v) :=
    colorCrossings_map_le id F.col (rootChain F N v)
  have hid := colorCrossings_id_nodup (rootChain_nodup F N v)
  have hlen₁ := rootChain_length_pos F N v
  have hlen₂ := rootChain_length_pos F' N v
  change colorCrossings F.col (rootChain F N v) + 2 ≤
    UnionFind.findSteps s.uf _ + UnionFind.findSteps _ _
  omega

/-- Replay a ranked full-path-compression execution under `ufPolicy N` as a concrete
`(spec N).Client PUnit` with `UnionFind.run` step cost at least `2 * q + c`. -/
theorem exec_to_unionFind_client {N : ℕ} :
    ∀ {F₀ F₁ : ColoredPointerForest N N} {grk₀ grk₁ : Fin N → ℕ}
      {nl q c : ℕ},
      IsValidRankedForestExec (ufPolicy N) F₀ grk₀ F₁ grk₁ nl q c →
      ∀ (s : UnionFind.State N) (p : Partition N),
        (∀ u : Fin N, s.uf.parent u.val = (F₀.parent u).val) →
        (∀ u : Fin N, s.uf.rank u.val = grk₀ u) →
        ∃ client : (spec N).Client PUnit,
          ((spec N).clientHistory p client).length = nl + q ∧
          2 * q + c ≤ total id (UnionFind.run s client).traces := by
  intro F₀ F₁ grk₀ grk₁ nl q c ht
  induction ht with
  | refl =>
    intro s p _ _
    exact ⟨pure PUnit.unit, rfl, Nat.le_refl 0⟩
  | @link F F_mid _ grk _ r₁ r₂ _ _ _ hr₁ hr₂ hne hgrk _ hpar _ ih =>
    intro s p hpar_s hrank_s
    simp only [ufPolicy, Bool.false_eq_true, ↓reduceIte] at hpar ⊢
    obtain ⟨hpar_st, hrank_st⟩ :=
      uf_step_union_coupled s F hr₁ hr₂ hne hgrk hpar_s hrank_s
    obtain ⟨client, hlen, hcost⟩ := prepend_op_client (.union r₁ r₂) s p (Nat.zero_le _)
      (ih _ _
        (fun u => (hpar_st u).trans (congrArg (fun f => (f u).val) hpar.symm)) hrank_st)
    exact ⟨client, by omega, by simpa only [Nat.zero_add] using hcost⟩
  | @find F _ grk _ v _ _ _ _ ih =>
    intro s p hpar_s hrank_s
    obtain ⟨hpar_st, hrank_st, htrace_ge⟩ :=
      uf_step_same_self_coupled s F hpar_s hrank_s v
    obtain ⟨client, hlen, hcost⟩ := prepend_op_client (.same v v) s p htrace_ge
      (ih _ _ hpar_st hrank_st)
    exact ⟨client, by omega, by omega⟩

/-! ### Pure-query potential -/

/-- Execute a list of pure equivalence queries via `DisjointSet.same`. -/
@[expose] def runSameList {n : ℕ} : List (Fin n × Fin n) → (spec n).Client PUnit
  | [] => pure PUnit.unit
  | (x, y) :: rest => same x y >>= fun _ => runSameList rest

/-- Finset of nodes at depth `≥ 2` (neither root nor child of a root) in `uf`. -/
@[expose] def deepSet (uf : Batteries.UnionFind) : Finset ℕ :=
  (Finset.range uf.size).filter fun i =>
    uf.parent i ≠ i ∧ uf.parent (uf.parent i) ≠ uf.parent i

/-- The number of depth-`≥ 2` nodes in `uf` is at most `uf.size`. -/
theorem deepSet_card_le (uf : Batteries.UnionFind) : (deepSet uf).card ≤ uf.size :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

private def ufChain (uf : Batteries.UnionFind) : ℕ → Fin uf.size → List ℕ
  | 0, x => [x.val]
  | f + 1, x =>
    let y := uf.arr[x.val].parent
    if y = x.val then [x.val]
    else x.val :: ufChain uf f ⟨y, uf.parent'_lt x.val x.isLt⟩

private theorem ufChain_length (uf : Batteries.UnionFind) :
    ∀ (f : ℕ) (x : Fin uf.size), (ufChain uf f x).length = (UnionFind.findGo uf f x).2
  | 0, _ => rfl
  | f + 1, x => by
    rw [ufChain, UnionFind.findGo]
    dsimp only
    split
    · rfl
    · simp only [List.length_cons, ufChain_length uf f _]

private theorem ufChain_rank_ge (uf : Batteries.UnionFind) :
    ∀ (f : ℕ) (x : Fin uf.size) {u : ℕ}, u ∈ ufChain uf f x → uf.rank x.val ≤ uf.rank u
  | 0, x, _, hu => List.mem_singleton.mp hu ▸ Nat.le_refl _
  | f + 1, x, _, hu => by
    rw [ufChain] at hu
    dsimp only at hu
    split at hu
    · exact List.mem_singleton.mp hu ▸ Nat.le_refl _
    · next h =>
      rcases List.mem_cons.mp hu with rfl | ht
      · exact Nat.le_refl _
      · exact (Nat.le_of_lt (uf.rank'_lt x.val x.isLt h)).trans (ufChain_rank_ge uf f _ ht)

private theorem ufChain_nodup (uf : Batteries.UnionFind) :
    ∀ (f : ℕ) (x : Fin uf.size), (ufChain uf f x).Nodup
  | 0, _ => List.nodup_singleton _
  | f + 1, x => by
    rw [ufChain]
    dsimp only
    split
    · exact List.nodup_singleton _
    · next h =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ufChain_nodup uf f _⟩
      exact Nat.lt_irrefl _ ((uf.rank'_lt x.val x.isLt h).trans_le (ufChain_rank_ge uf f _ hm))

private theorem ufChain_deepPrefix (uf : Batteries.UnionFind) :
    ∀ (f : ℕ) (x : Fin uf.size),
      ∀ u ∈ (ufChain uf f x).dropLast.dropLast, u ∈ deepSet uf
  | 0, _, _, hu => nomatch hu
  | f + 1, x, u, hu => by
    rw [ufChain] at hu
    dsimp only at hu
    split at hu
    · exact nomatch hu
    · next hne₁ =>
      let y : Fin uf.size := ⟨uf.arr[x.val].parent, uf.parent'_lt x.val x.isLt⟩
      have hpy : uf.parent x.val = y.val := Batteries.UnionFind.parentD_eq x.isLt
      cases hl : ufChain uf f y with
      | nil =>
        rw [hl] at hu
        exact nomatch hu
      | cons z rest =>
        rw [hl] at hu
        cases rest with
        | nil => exact nomatch hu
        | cons w rest' =>
          have hcons : (x.val :: z :: w :: rest').dropLast.dropLast =
              x.val :: (z :: w :: rest').dropLast.dropLast := by
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
          rw [hcons] at hu
          rcases List.mem_cons.mp hu with rfl | htail
          · have hy_ne : uf.parent y.val ≠ y.val := by
              cases f with
              | zero =>
                simp only [ufChain] at hl
                nomatch hl
              | succ f' =>
                rw [ufChain] at hl
                dsimp only at hl
                split at hl
                · nomatch hl
                · next hne₂ =>
                  exact fun h => hne₂ ((Batteries.UnionFind.parentD_eq y.isLt).symm.trans h)
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr x.isLt, by rwa [hpy], by rwa [hpy]⟩
          · exact ufChain_deepPrefix uf f y u (hl.symm ▸ htail)

private theorem ufChain_parent_after (uf : Batteries.UnionFind) :
    ∀ (f : ℕ) (x : Fin uf.size), uf.rankMax - uf.rank x.val ≤ f →
      ∀ u ∈ ufChain uf f x, (uf.find x).1.parent u = uf.rootD x.val
  | 0, x, hle, _, _ => absurd hle (by
      have := uf.lt_rankMax x.val
      omega)
  | f + 1, x, hle, u, hu => by
    rw [ufChain] at hu
    dsimp only at hu
    split at hu
    · rw [List.mem_singleton.mp hu, Batteries.UnionFind.find_parent_1]
    · next hne =>
      rw [UnionFind.find_parent_eq, ite_eq_right hne]
      by_cases hux : u = x.val
      · simp only [hux, ↓reduceIte]
      · simp only [hux, ↓reduceIte]
        rcases List.mem_cons.mp hu with rfl | ht
        · exact absurd rfl hux
        · have hfy : uf.rankMax - uf.rank uf.arr[x.val].parent ≤ f := by
            have := uf.rank'_lt x.val x.isLt hne
            have := uf.lt_rankMax x.val
            omega
          rw [ufChain_parent_after uf f ⟨_, uf.parent'_lt x.val x.isLt⟩ hfy u ht]
          change uf.rootD uf.arr[x.val].parent = uf.rootD x.val
          rw [← Batteries.UnionFind.parentD_eq x.isLt, Batteries.UnionFind.rootD_parent]

private theorem deepSet_find_subset (uf : Batteries.UnionFind) (x : Fin uf.size) :
    deepSet (uf.find x).1 ⊆ deepSet uf := by
  have hfix_root : ∀ r : ℕ, uf.parent r = r → (uf.find x).1.parent r = r := fun r hr => by
    rcases Batteries.UnionFind.find_parent_or uf x r with ⟨h1, _⟩ | h1
    · rw [h1, Batteries.UnionFind.rootD_eq_self.mpr hr]
    · exact h1.trans hr
  intro i hi
  obtain ⟨hmem, hp1, hp2⟩ := Finset.mem_filter.mp hi
  rw [Finset.mem_range, Batteries.UnionFind.find_size] at hmem
  have hpi : (uf.find x).1.parent i = uf.parent i := by
    rcases Batteries.UnionFind.find_parent_or uf x i with ⟨h1, _⟩ | h1
    · exfalso
      apply hp2
      rw [h1]
      exact hfix_root _ (Batteries.UnionFind.parent_rootD uf i)
    · exact h1
  rw [hpi] at hp1 hp2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem, hp1,
    fun hroot => hp2 (hfix_root _ hroot)⟩

private theorem findSteps_add_deepSet_card (uf : Batteries.UnionFind) (x : Fin uf.size) :
    UnionFind.findSteps uf x + (deepSet (UnionFind.compressWithSteps uf x).forest).card ≤
      2 + (deepSet uf).card := by
  rw [UnionFind.compressWithSteps_forest]
  let pref := (ufChain uf (UnionFind.rankBound uf) x).dropLast.dropLast
  have hnd : pref.Nodup :=
    (ufChain_nodup uf (UnionFind.rankBound uf) x).sublist
      ((List.dropLast_sublist _).trans (List.dropLast_sublist _))
  have hpref_sub : pref.toFinset ⊆ deepSet uf := fun u hu =>
    ufChain_deepPrefix uf (UnionFind.rankBound uf) x u (List.mem_toFinset.mp hu)
  have hdisj : Disjoint pref.toFinset (deepSet (uf.find x).1) := by
    refine Finset.disjoint_left.mpr fun u hu hd => ?_
    have hmem_ch : u ∈ ufChain uf (UnionFind.rankBound uf) x :=
      List.dropLast_subset _ (List.dropLast_subset _ (List.mem_toFinset.mp hu))
    have hrank_le : uf.rankMax - uf.rank x.val ≤ UnionFind.rankBound uf := by
      rw [UnionFind.rankBound_eq_rankMax]
      exact Nat.sub_le _ _
    have hpu := ufChain_parent_after uf (UnionFind.rankBound uf) x hrank_le u hmem_ch
    have hr := Batteries.UnionFind.parent_rootD uf x.val
    have hpr : (uf.find x).1.parent (uf.rootD x.val) = uf.rootD x.val := by
      rcases Batteries.UnionFind.find_parent_or uf x (uf.rootD x.val) with ⟨h1, _⟩ | h1
      · rw [h1, Batteries.UnionFind.rootD_rootD]
      · exact h1.trans hr
    obtain ⟨_, _, hpp⟩ := Finset.mem_filter.mp hd
    exact hpp (hpu.symm ▸ hpr)
  have hcard_eq : pref.toFinset.card = pref.length := List.toFinset_card_of_nodup hnd
  have hlen : pref.length = UnionFind.findSteps uf x - 2 := by
    simp only [pref, List.length_dropLast, ufChain_length, UnionFind.findSteps]
    omega
  finset_card [deepSet_find_subset uf x]

/-- Amortized potential bound for pure equivalence queries: each `same` query has amortized step
cost at most `4` with respect to the `deepSet` cardinality potential. -/
theorem runSameList_total_add_deepSet_le {n : ℕ} :
    ∀ (qs : List (Fin n × Fin n)) (s : UnionFind.State n),
      total id (UnionFind.run s (runSameList qs)).traces +
          (deepSet (UnionFind.run s (runSameList qs)).state.uf).card ≤
        4 * qs.length + (deepSet s.uf).card
  | [], s => by
    change 0 + (deepSet s.uf).card ≤ 4 * 0 + (deepSet s.uf).card
    exact Nat.le_refl _
  | (x, y) :: rest, s => by
    let st := UnionFind.step s (.same x y)
    have hstep : st.trace + (deepSet st.state.uf).card ≤ 4 + (deepSet s.uf).card := by
      dsimp only [st, UnionFind.step]
      have h1 := findSteps_add_deepSet_card s.uf ⟨x.val, s.size_eq.symm ▸ x.isLt⟩
      have h2 := findSteps_add_deepSet_card
        (UnionFind.compressWithSteps s.uf ⟨x.val, s.size_eq.symm ▸ x.isLt⟩).forest
        ⟨y.val, ((UnionFind.compressWithSteps_size _ _).trans s.size_eq).symm ▸ y.isLt⟩
      change UnionFind.findSteps s.uf _ + UnionFind.findSteps _ _ + _ ≤ _
      omega
    have ih := runSameList_total_add_deepSet_le rest st.state
    change st.trace + total id (UnionFind.run st.state (runSameList rest)).traces +
        (deepSet (UnionFind.run st.state (runSameList rest)).state.uf).card ≤
      4 * (rest.length + 1) + (deepSet s.uf).card
    omega

end Cslib.DataStructure.DisjointSet.LowerBound
