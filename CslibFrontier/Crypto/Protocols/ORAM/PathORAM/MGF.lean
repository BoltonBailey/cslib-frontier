/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.Core
public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.SubtreeCount
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Infinite-Bucket Subtree Load and Coupon-Collector MGF Bound

Proves an exponential moment-generating function upper bound for the number of blocks stored in any
nonempty rooted subtree `T` of infinite-bucket Path ORAM ([StefanovEtAl2013], [StefanovEtAl2018],
corresponding to the MGF step inside the proof of Lemma 5 in `arXiv:1202.5150v3` §5.6, pp. 16–17):
under a uniform initial position map and independent uniform fresh leaves, for `N ≤ 2 ^ L` and
`0 ≤ lam < log 2`,
`E[exp(lam * subtreeLoad T st)] ≤ (2 - exp lam) ^ (-(T.card + 1 : ℤ))`.

## Main definitions

* `Cslib.Crypto.Protocols.ORAM.PathORAM.subtreeLoad`: total number of blocks stored in the nodes
  of rooted subtree `T`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.infORAMRunDist`: distribution of the infinite-bucket ORAM
  state after running `ops` from a uniform initial position map and independent uniform fresh
  leaves.

## Main results

* `Cslib.Crypto.Protocols.ORAM.PathORAM.infORAM_subtree_mgf_le`: direct uniform suffix-avoidance
  MGF upper bound `E[exp(lam * subtreeLoad T st)] ≤ (2 - Real.exp lam) ^ (-(T.card + 1 : ℤ))`
  for arbitrary operation sequences `ops` (corresponding to the MGF step in the proof of Lemma 5,
  `arXiv:1202.5150v3` §5.6, pp. 16–17).

## Scope

In `arXiv:1202.5150v3` §5.6 (p. 16), Lemma 5 states the `Z = 5` per-subtree tail probability bound
`Pr[u^T(ORAM^∞_L[s]) > 5n + R] ≤ 4^{-n} · 0.9332^n · e^{-0.5105 R}` for a distinct-address sequence
of length `N`, and its proof (pp. 16–17) bounds the MGF as `exp(l(e^t - 1)) · (2 - e^t)^{-(n - l)}`
via Lemmas 3–4 and the infinite eviction game. Here `infORAM_subtree_mgf_le` instead proves the
streamlined uniform suffix-avoidance bound `(2 - Real.exp lam) ^ (-(T.card + 1 : ℤ))` directly for
arbitrary (possibly repeating) operation sequences `ops` starting from the pre-populated
`initInfState pm₀ mem₀`.

## References

* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher,
  Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM
  Protocol*, ACM CCS 2013, pp. 299–310.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan,
  Christopher W. Fletcher, Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely
  Simple Oblivious RAM Protocol*, J. ACM 65(4), Art. 18, 2018 (`arXiv:1202.5150v3` §5.6).
-/

public section

namespace Cslib.Crypto.Protocols.ORAM.PathORAM

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply tsum_map_mul tsum_bind_mul)

/-- Total number of blocks stored inside the nodes of rooted subtree `T`. -/
@[expose] def subtreeLoad {L N : ℕ} {Val : Type*} (T : RootSubtree L)
    (st : PathORAMState L N Val) : ℕ :=
  ∑ v ∈ T.nodes, (st.tree v).length

/-- Distribution of the infinite-bucket ORAM state after running `ops` from a uniform initial
`posMap` and independent uniform fresh leaves (`initInfState pm₀ mem₀`). -/
@[expose] noncomputable def infORAMRunDist {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) : PMF (PathORAMState L N Val) :=
  (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
    (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
      (oramRun none (initInfState pm₀ mem₀) ops fresh).finalState

/-! ### Infinite-Bucket Block Placement vs. Last-Access Suffixes -/

private lemma infORAM_exists_bucket {L N : ℕ} {Val : Type*} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant none mem st) (hst : st.stash = [])
    (a : Fin N) : ∃ u, inBucket st a u :=
  (oramInv_exists_loc hinv a).resolve_left fun ⟨_, hb, _⟩ => by simp [hst] at hb

private lemma infORAM_step_ancestor {L N : ℕ} {Val : Type*} [Inhabited Val] {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant none mem st) (hst : st.stash = [])
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) {a : Fin N} {u₀ u' : PathNode L}
    (hb0 : inBucket st a u₀)
    (hb' : inBucket (oramStep none st op newLeaf).state a u') :
    let st' := (oramStep none st op newLeaf).state
    (op.addr ≠ a → st'.posMap a = st.posMap a ∧ isAncestor u₀ u' = true ∧
      ∀ w, onPath (st.posMap op.addr) w = true → onPath (st.posMap a) w = true →
        isAncestor w u' = true) ∧
    (op.addr = a → st'.posMap a = newLeaf ∧
      ∀ w, onPath (st.posMap op.addr) w = true → onPath newLeaf w = true →
        isAncestor w u' = true) := by
  obtain ⟨_, hiInv', _⟩ := oramStep_invariant_preserved hinv op newLeaf
  set oldLeaf := st.posMap op.addr
  set pm' := Function.update st.posMap op.addr newLeaf
  set st' := (oramStep none st op newLeaf).state
  obtain ⟨b', hb'_mem, rfl⟩ := hb'
  have hon' : onPath (pm' b'.addr) u' = true := (hiInv'.tree_mem u' b' hb'_mem).1
  have hanc_w : ∀ w, onPath oldLeaf w = true → onPath (pm' b'.addr) w = true →
      isAncestor w u' = true := fun w hw1 hw2 => isAncestor_of_onPath_of_le hw2 hon' <|
    if hu' : onPath oldLeaf u' = true then
      (evictPath_spec (Val := Val) none oldLeaf pm' _ _ fun _ => by simp [oldLeaf]).deepest_none
        rfl b' u'.level (List.mem_finRange _) (eq_pathNode_of_onPath hu' ▸ hb'_mem)
        w.level (List.mem_finRange _) (eq_pathNode_of_onPath hw1 ▸ hw2)
    else by_contra fun hgt => hu'
      (onPath_of_isAncestor (isAncestor_of_onPath_of_le hon' hw2 (by omega)) hw1)
  refine ⟨fun hne => ?_, fun heq => ⟨heq ▸ Function.update_self _ _ _, fun w hw1 hw2 =>
    hanc_w w hw1 (by simpa [pm', heq] using hw2)⟩⟩
  have hpm : pm' b'.addr = st.posMap b'.addr := Function.update_of_ne (Ne.symm hne) _ _
  refine ⟨hpm, ?_, fun w hw1 hw2 => hanc_w w hw1 (hpm ▸ hw2)⟩
  by_cases hu' : onPath oldLeaf u' = true
  · exact (oramStep_src none st op newLeaf (Or.inr ⟨u', hu', hb'_mem⟩)).elim
      (fun ⟨_, hs, _⟩ => by simp [hst] at hs)
      fun ⟨u1, hu1, hb1⟩ =>
        let ⟨b0, hb0_mem, hba0⟩ := hb0
        hanc_w u₀ (oramInv_bucket_eq hinv hb1 hb0 ▸ hu1)
          (by simpa [hpm, hba0] using (hinv.tree_mem _ _ hb0_mem).1)
  · exact oramInv_bucket_eq hinv
      ⟨b', oramStep_out none st op newLeaf (Bool.eq_false_iff.mpr hu') ▸ hb'_mem, rfl⟩ hb0 ▸
      isAncestor_refl _

private def lastAccess? {N : ℕ} : ∀ {q : ℕ}, (Fin q → Fin N) → Fin N → Option (Fin q)
  | 0, _, _ => none
  | _ + 1, addrs, a =>
    match lastAccess? (fun i => addrs i.succ) a with
    | some j => some j.succ
    | none => if addrs 0 = a then some 0 else none

private lemma lastAccess?_inj {N : ℕ} : ∀ {q : ℕ} {addrs : Fin q → Fin N} {a : Fin N} {i : Fin q},
    lastAccess? addrs a = some i → addrs i = a
  | 0, _, _, _, h => nomatch h
  | _ + 1, addrs, a, i, h => by
    simp only [lastAccess?] at h
    cases hj : lastAccess? (fun k => addrs k.succ) a with
    | some j =>
      simp only [hj, Option.some.injEq] at h
      exact h ▸ lastAccess?_inj (addrs := fun k => addrs k.succ) hj
    | none =>
      simp only [hj] at h
      split_ifs at h with h0
      exact Option.some.inj h ▸ h0

private lemma infORAM_run_none_prop {L N q : ℕ} {Val : Type*} [Inhabited Val] :
    ∀ (mem₀ : Fin N → Val) (st₀ : PathORAMState L N Val), ORAMInvariant none mem₀ st₀ →
      st₀.stash = [] → ∀ (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L))
      {a : Fin N}, lastAccess? (fun i => (ops i).addr) a = none →
      let res := oramRun none st₀ ops fresh
      res.finalState.posMap a = st₀.posMap a ∧
      (∀ u₀ u, inBucket st₀ a u₀ → inBucket res.finalState a u → isAncestor u₀ u = true) ∧
      (∀ k w u, onPath (res.accesses k) w = true → onPath (res.finalState.posMap a) w = true →
        inBucket res.finalState a u → isAncestor w u = true) := by
  induction q with
  | zero => exact fun _ _ hinv₀ _ _ _ _ _ => ⟨rfl,
      fun _ _ h0 hu => oramInv_bucket_eq hinv₀ h0 hu ▸ isAncestor_refl _, fun k => Fin.elim0 k⟩
  | succ q ih =>
    intro _ st₀ hinv₀ hst₀ ops fresh a hn
    simp only [lastAccess?] at hn
    cases htail : lastAccess? (fun i => (ops i.succ).addr) a with
    | some _ => simp [htail] at hn
    | none =>
      simp only [htail] at hn
      split_ifs at hn with h0
      obtain ⟨_, hinv₁, hst₁_fn⟩ := oramStep_invariant_preserved hinv₀ (ops 0) (fresh 0)
      obtain ⟨ihPos, ihAnc, ihPath⟩ :=
        ih _ _ hinv₁ (hst₁_fn rfl) (fun i => ops i.succ) (fun i => fresh i.succ) htail
      obtain ⟨u₁, hbu₁⟩ := infORAM_exists_bucket hinv₁ (hst₁_fn rfl) a
      have hpm : (oramRun none st₀ ops fresh).finalState.posMap a = st₀.posMap a :=
        ihPos.trans (Function.update_of_ne (Ne.symm h0) _ _)
      refine ⟨hpm, fun u₀ u hbu₀ hbu => isAncestor_trans
          ((infORAM_step_ancestor hinv₀ hst₀ (ops 0) (fresh 0) hbu₀ hbu₁).1 h0).2.1
          (ihAnc u₁ u hbu₁ hbu),
        fun k w u hwk hwa hbu => Fin.cases (fun hw0 => ?_)
          (fun k' hk => ihPath k' w u hk hwa hbu) k hwk⟩
      obtain ⟨u₀, hbu₀⟩ := infORAM_exists_bucket hinv₀ hst₀ a
      exact isAncestor_trans (((infORAM_step_ancestor hinv₀ hst₀ (ops 0) (fresh 0) hbu₀ hbu₁).1
        h0).2.2 w hw0 (hpm ▸ hwa)) (ihAnc u₁ u hbu₁ hbu)

private lemma infORAM_run_some_prop {L N q : ℕ} {Val : Type*} [Inhabited Val] :
    ∀ (mem₀ : Fin N → Val) (st₀ : PathORAMState L N Val), ORAMInvariant none mem₀ st₀ →
      st₀.stash = [] → ∀ (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L))
      {a : Fin N} {i₀ : Fin q}, lastAccess? (fun i => (ops i).addr) a = some i₀ →
      let res := oramRun none st₀ ops fresh
      ∀ j, i₀ ≤ j → ∀ w u, inBucket res.finalState a u → onPath (res.accesses j) w = true →
        onPath (res.finalState.posMap a) w = true → isAncestor w u = true := by
  induction q with
  | zero => exact fun _ _ _ _ _ _ _ i₀ => Fin.elim0 i₀
  | succ q ih =>
    intro _ st₀ hinv₀ hst₀ ops fresh a i₀ hi₀
    obtain ⟨_, hinv₁, hst₁_fn⟩ := oramStep_invariant_preserved hinv₀ (ops 0) (fresh 0)
    simp only [lastAccess?] at hi₀
    cases h' : lastAccess? (fun i => (ops i.succ).addr) a with
    | some j₀ =>
      simp only [h', Option.some.injEq] at hi₀
      subst hi₀
      have ih' := ih _ _ hinv₁ (hst₁_fn rfl) (fun i => ops i.succ) (fun i => fresh i.succ) h'
      exact fun j hj => Fin.cases
        (fun h => False.elim ((Fin.lt_def.mpr (Fin.succ_pos j₀)).not_ge h))
        (fun k hk => ih' k (Fin.succ_le_succ_iff.mp hk)) j hj
    | none =>
      simp only [h'] at hi₀
      split_ifs at hi₀ with h0
      cases hi₀
      obtain ⟨hnPos, hnAnc, hnPath⟩ := infORAM_run_none_prop _ _ hinv₁ (hst₁_fn rfl)
        (fun i => ops i.succ) (fun i => fresh i.succ) h'
      exact fun j _ w u hbu hwj hwa => Fin.cases (fun hw0 => by
        obtain ⟨u₀, hbu₀⟩ := infORAM_exists_bucket hinv₀ hst₀ a
        obtain ⟨u₁, hbu₁⟩ := infORAM_exists_bucket hinv₁ (hst₁_fn rfl) a
        have hpm : (oramRun none st₀ ops fresh).finalState.posMap a = fresh 0 := by
          simpa [oramRun, oramStep, h0] using hnPos
        exact isAncestor_trans
          (((infORAM_step_ancestor hinv₀ hst₀ (ops 0) (fresh 0) hbu₀ hbu₁).2 h0).2
            w hw0 (hpm ▸ hwa))
          (hnAnc u₁ u hbu₁ hbu)) (fun k hwk => hnPath k w u hwk hwa hbu) j hwj

private def loadInd {L N q : ℕ} (T : RootSubtree L) (addrs : Fin q → Fin N)
    (ps : Fin q → Fin (2 ^ L)) (pm : Fin N → Fin (2 ^ L)) (a : Fin N) : ℕ :=
  if pm a ∈ subtreeLeaves T ∨ (∃ i₀, lastAccess? addrs a = some i₀ ∧ ∃ w ∈ outerBoundary T,
      onPath (pm a) w = true ∧ ∀ j, i₀ ≤ j → onPath (ps j) w = false) then 1 else 0

private lemma subtreeLoad_le_sum_loadInd {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (T : RootSubtree L) (mem₀ : Fin N → Val) (pm₀ : Fin N → Fin (2 ^ L))
    (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L)) :
    let res := oramRun none (initInfState pm₀ mem₀) ops fresh
    subtreeLoad T res.finalState ≤
      ∑ a : Fin N, loadInd T (fun i => (ops i).addr) res.accesses res.finalState.posMap a := by
  set st₀ := initInfState pm₀ mem₀
  set res := oramRun none st₀ ops fresh
  have hinv₀ : ORAMInvariant none mem₀ st₀ := initInfState_invariant (L := L) pm₀ mem₀
  obtain ⟨_, hinvF, hnil⟩ := oramRun_correct hinv₀ ops fresh
  have hst : res.finalState.stash = [] := by
    cases q with | zero => rfl | succ _ => exact hnil (Nat.succ_pos _) rfl
  dsimp only [subtreeLoad]
  simp_rw [length_eq_sum_countP]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  obtain ⟨u, hbu⟩ := infORAM_exists_bucket hinvF hst a
  by_cases huT : u ∈ T.nodes
  · have := Finset.sum_le_univ_sum_of_nonneg (s := T.nodes)
      (f := fun v : PathNode L => (res.finalState.tree v).countP (fun b => b.addr == a))
      fun _ => Nat.zero_le _
    have := hinvF.count_eq_one a
    suffices loadInd T (fun i => (ops i).addr) res.accesses res.finalState.posMap a = 1 by
      dsimp only [res] at *
      omega
    refine ite_eq_left_iff.mpr fun hnot => False.elim ?_
    obtain ⟨w, hwO, hwy⟩ := exists_outerBoundary_of_notMem T fun hm => hnot (Or.inl hm)
    cases hl : lastAccess? (fun i => (ops i).addr) a with
    | none =>
      obtain ⟨hnPos, hnAnc, _⟩ := infORAM_run_none_prop mem₀ st₀ hinv₀ rfl ops fresh hl
      have hbu₀ : inBucket st₀ a (leafNode L (pm₀ a)) :=
        ⟨⟨a, mem₀ a⟩, by simp [st₀, initInfState, leafNode], rfl⟩
      exact hnot (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hnPos ▸ isAncestor_leaf_eq (by simp [leafNode]) (hnAnc _ u hbu₀ hbu) ▸ huT⟩))
    | some i₀ =>
      have ⟨j, hj, hwt⟩ : ∃ j, i₀ ≤ j ∧ onPath (res.accesses j) w = true := by_contra fun h =>
        hnot (Or.inr ⟨i₀, hl, w, hwO, hwy,
          fun j hj => Bool.eq_false_iff.mpr fun ht => h ⟨j, hj, ht⟩⟩)
      exact (Finset.mem_filter.mp hwO).2.1 (T.mem_of_isAncestor
        (infORAM_run_some_prop mem₀ st₀ hinv₀ rfl ops fresh hl j hj w u hbu hwt hwy) huT)
  · have hz : ∑ v ∈ T.nodes, (res.finalState.tree v).countP (fun b => b.addr == a) = 0 :=
      Finset.sum_eq_zero fun v hv => List.countP_eq_zero.mpr fun b hb => by
        simpa using fun (hba : b.addr = a) => huT (oramInv_bucket_eq hinvF hbu ⟨b, hb, hba⟩ ▸ hv)
    omega

/-! ### Coupon-Collector Recursion over Outer-Boundary Suffix Avoidance -/

private lemma F_le_one {L : ℕ} (S : Finset (PathNode L)) (p : PathNode L → ℝ)
    (hp : ∀ w, 0 ≤ p w) {α : ℝ} (hα : 0 ≤ α) :
    (1 - α) * (∑ w₀ ∈ S, p w₀ * ∏ w ∈ S.erase w₀, (1 + α * p w)) +
      (1 - ∑ w₀ ∈ S, p w₀) * ∏ w ∈ S, (1 + α * p w) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert z S hz ih =>
    set P := ∏ w ∈ S, (1 + α * p w)
    have hP1 : 1 ≤ P := Finset.one_le_prod₀ fun w _ => by nlinarith [hp w]
    have hA_ins : ∑ w₀ ∈ insert z S, p w₀ * ∏ w ∈ (insert z S).erase w₀, (1 + α * p w) =
        p z * P + (1 + α * p z) * ∑ w₀ ∈ S, p w₀ * ∏ w ∈ S.erase w₀, (1 + α * p w) := by
      rw [Finset.sum_insert hz, Finset.erase_insert hz, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w₀ hw₀ => ?_
      rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hw₀ hz).symm,
        Finset.prod_insert fun hm => hz (Finset.mem_of_mem_erase hm)]
      ring
    rw [Finset.prod_insert hz, hA_ins, Finset.sum_insert hz]
    have hαp : 0 ≤ α * p z := mul_nonneg hα (hp z)
    nlinarith [hp z, ih, hP1, mul_nonneg hαp (hp z)]

private def suffixAvoidCount {L q : ℕ} (w : PathNode L) (ps : Fin q → Fin (2 ^ L)) : ℕ :=
  (Finset.univ.filter fun i : Fin q => ∀ j : Fin q, i ≤ j → onPath (ps j) w = false).card

private noncomputable abbrev leafProb {L : ℕ} (w : PathNode L) : ℝ :=
  (2 ^ w.level.val : ℝ)⁻¹

private def onPathLeaves {L : ℕ} (w : PathNode L) : Finset (Fin (2 ^ L)) :=
  Finset.univ.filter fun y => onPath y w = true

private def avoidAllLeaves {L : ℕ} (S : Finset (PathNode L)) : Finset (Fin (2 ^ L)) :=
  Finset.univ.filter fun y => ∀ w ∈ S, onPath y w = false

private noncomputable abbrev suffixAvoidProd {L q : ℕ} (α : ℝ) (ps : Fin q → Fin (2 ^ L))
    (R : Finset (PathNode L)) : ℝ :=
  ∏ w ∈ R, (1 + α * leafProb w) ^ suffixAvoidCount w ps

private lemma suffixAvoidCount_snoc {L q : ℕ} (w : PathNode L) (ps : Fin q → Fin (2 ^ L))
    (y : Fin (2 ^ L)) :
    suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps y) =
      if onPath y w then 0 else suffixAvoidCount w ps + 1 := by
  dsimp only [suffixAvoidCount]
  by_cases hy : onPath y w = true
  · simp only [hy, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    simpa [hy] using h (Fin.last q) (Fin.le_last i)
  · have hyf : onPath y w = false := Bool.eq_false_iff.mpr hy
    simp only [hy, Bool.false_eq_true, ↓reduceIte, Finset.card_filter, Fin.sum_univ_castSucc]
    have hlast : ∀ j, Fin.last q ≤ j →
        onPath (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps y j) w = false := fun j hj => by
      simpa [le_antisymm (Fin.le_last j) hj] using hyf
    rw [ite_eq_left_iff.mpr fun hc => absurd hlast hc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => if_congr
      ⟨fun h j hj => by simpa using h j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hj),
        fun h j hj => Fin.lastCases (fun _ => by simpa using hyf)
          (fun j' hj' => by simpa using h j' (Fin.castSucc_le_castSucc_iff.mp hj')) j hj⟩
      rfl rfl

private lemma card_leaves_onPath_real {L : ℕ} (w : PathNode L) :
    ((onPathLeaves w).card : ℝ) * (2 ^ L : ℝ)⁻¹ = leafProb w := by
  dsimp only [onPathLeaves, leafProb]
  rw [card_leaves_onPath w, ← show (2 : ℝ) ^ w.level.val * (2 : ℝ) ^ (L - w.level.val) = 2 ^ L by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp w.level.isLt)]]
  push_cast
  field_simp

private lemma suffixAvoid_sum_fibers {L q : ℕ} (T : RootSubtree L) {S : Finset (PathNode L)}
    (hS : S ⊆ outerBoundary T) (α : ℝ) :
    (∑ ps : Fin (q + 1) → Fin (2 ^ L), suffixAvoidProd α ps S) =
      (∑ w₀ ∈ S, ((onPathLeaves w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * leafProb w)) *
          ∑ ps' : Fin q → Fin (2 ^ L), suffixAvoidProd α ps' (S.erase w₀)) +
        ((avoidAllLeaves S).card : ℝ) * (∏ w ∈ S, (1 + α * leafProb w)) *
          ∑ ps' : Fin q → Fin (2 ^ L), suffixAvoidProd α ps' S ∧
    ((avoidAllLeaves S).card : ℝ) * (2 ^ L : ℝ)⁻¹ = 1 - ∑ w₀ ∈ S, leafProb w₀ := by
  have hdisjA : (S : Set (PathNode L)).PairwiseDisjoint onPathLeaves := fun w₁ hw₁ w₂ hw₂ hne =>
    Finset.disjoint_left.mpr fun y hy1 hy2 => hne (outerBoundary_antichain (hS hw₁) (hS hw₂)
      (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2)
  have hdisjAB : Disjoint (S.biUnion onPathLeaves) (avoidAllLeaves S) :=
    Finset.disjoint_left.mpr fun y hy1 hy2 => by
      obtain ⟨w, hwS, hyw⟩ := Finset.mem_biUnion.mp hy1
      simp [onPathLeaves, (Finset.mem_filter.mp hy2).2 w hwS] at hyw
  have huniv : Finset.univ = S.biUnion onPathLeaves ∪ avoidAllLeaves S := Finset.ext fun y => by
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, onPathLeaves, avoidAllLeaves,
      Finset.mem_filter, true_and, true_iff, Bool.eq_false_iff]
    exact or_iff_not_imp_left.mpr fun h w hw hc => h ⟨w, hw, hc⟩
  refine ⟨?_, ?_⟩
  · rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (q + 1) => Fin (2 ^ L))),
      Fintype.sum_prod_type]
    change ∑ y : Fin (2 ^ L), ∑ ps' : Fin q → Fin (2 ^ L),
      suffixAvoidProd α (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y) S = _
    rw [huniv, Finset.sum_union hdisjAB, Finset.sum_biUnion hdisjA]
    have hstep {R : Finset (PathNode L)} {y : Fin (2 ^ L)} (hy : ∀ w ∈ R, onPath y w = false) :
        ∑ ps' : Fin q → Fin (2 ^ L),
            suffixAvoidProd α (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y) R =
          (∏ w ∈ R, (1 + α * leafProb w)) *
            ∑ ps' : Fin q → Fin (2 ^ L), suffixAvoidProd α ps' R := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ps' _ => ?_
      rw [suffixAvoidProd, suffixAvoidProd, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w hw => by
        simp only [suffixAvoidCount_snoc, hy w hw, Bool.false_eq_true, ↓reduceIte, pow_succ']
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w₀ hw₀ => ?_) ?_
    · refine (Finset.sum_congr rfl (g := fun _ => (∏ w ∈ S.erase w₀, (1 + α * leafProb w)) *
          ∑ ps' : Fin q → Fin (2 ^ L), suffixAvoidProd α ps' (S.erase w₀))
        fun y hy => ?_).trans (by simp [mul_assoc])
      have hy0 := (Finset.mem_filter.mp hy).2
      have heq (ps' : Fin q → Fin (2 ^ L)) :
          suffixAvoidProd α (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y) S =
            suffixAvoidProd α (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y) (S.erase w₀) := by
        rw [suffixAvoidProd, ← Finset.mul_prod_erase _ _ hw₀, suffixAvoidCount_snoc, hy0]
        simp [suffixAvoidProd]
      simpa [heq] using hstep (R := S.erase w₀) fun w hw => Bool.eq_false_iff.mpr fun hc =>
        (Finset.mem_erase.mp hw).1
          (outerBoundary_antichain (hS (Finset.mem_of_mem_erase hw)) (hS hw₀) hc hy0)
    · exact (Finset.sum_congr rfl fun y hy =>
        hstep (R := S) (Finset.mem_filter.mp hy).2).trans (by simp [avoidAllLeaves, mul_assoc])
  · have hcnt : (∑ w₀ ∈ S, (onPathLeaves w₀).card) + (avoidAllLeaves S).card = 2 ^ L := by
      simp [← Finset.card_biUnion hdisjA, ← Finset.card_union_of_disjoint hdisjAB, ← huniv]
    rw [show ((avoidAllLeaves S).card : ℝ) =
        (2 ^ L : ℝ) - ∑ w₀ ∈ S, ((onPathLeaves w₀).card : ℝ) by cast_linarith [hcnt],
      sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun w _ => card_leaves_onPath_real w]
    simp [show (2 ^ L : ℝ) ≠ 0 by positivity]

private lemma avg_prod_suffixAvoidCount_le {L : ℕ} (T : RootSubtree L) {S : Finset (PathNode L)}
    (hS : S ⊆ outerBoundary T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ q : ℕ, ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps : Fin q → Fin (2 ^ L), suffixAvoidProd α ps S ≤
      (1 - α) ^ (-(S.card : ℤ))
  | 0 => by
    simp only [pow_zero, inv_one, one_mul, Fintype.sum_unique, suffixAvoidProd]
    rw [Finset.prod_eq_one fun w _ => by simp [suffixAvoidCount], ← zpow_zero (1 - α)]
    exact zpow_le_zpow_right_of_le_one₀ (by linarith) (by linarith) (by omega)
  | q + 1 => by
    obtain ⟨hsplit, hB_card⟩ := suffixAvoid_sum_fibers (q := q) T hS α
    rw [hsplit, pow_succ, mul_inv, mul_add, Finset.mul_sum]
    refine (add_le_add (b := (1 - α) ^ (-(S.card : ℤ)) *
        ((1 - α) * ∑ w₀ ∈ S, leafProb w₀ * ∏ w ∈ S.erase w₀, (1 + α * leafProb w)))
      (d := (1 - α) ^ (-(S.card : ℤ)) *
        ((1 - ∑ w₀ ∈ S, leafProb w₀) * ∏ w ∈ S, (1 + α * leafProb w))) ?_ ?_).trans (by
      rw [← mul_add]
      simpa using mul_le_mul_of_nonneg_left (F_le_one S leafProb (fun _ => by positivity) hα0)
        (zpow_nonneg (by linarith : (0 : ℝ) ≤ 1 - α) (-(S.card : ℤ))))
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun w₀ hw₀ => ?_
      have hih := avg_prod_suffixAvoidCount_le T ((Finset.erase_subset w₀ S).trans hS) hα0 hα1 q
      have hcard : -((S.erase w₀).card : ℤ) = 1 + (-(S.card : ℤ)) := by
        have := Finset.card_pos.mpr ⟨w₀, hw₀⟩
        rw [Finset.card_erase_of_mem hw₀]
        omega
      rw [hcard, zpow_add₀ (by linarith), zpow_one] at hih
      have hle := mul_le_mul_of_nonneg_left hih
        (show 0 ≤ leafProb w₀ * ∏ w ∈ S.erase w₀, (1 + α * leafProb w) by positivity)
      rw [← card_leaves_onPath_real w₀] at hle ⊢
      convert hle using 1 <;> ring
    · have hle := mul_le_mul_of_nonneg_left (avg_prod_suffixAvoidCount_le T hS hα0 hα1 q)
        (show 0 ≤ ((avoidAllLeaves S).card : ℝ) * (2 ^ L : ℝ)⁻¹ *
          ∏ w ∈ S, (1 + α * leafProb w) by positivity)
      rw [← hB_card]
      convert hle using 1 <;> ring

/-! ### Conditional and Unconditional MGF Bounds -/

private def avoidWindow {L N q : ℕ} (T : RootSubtree L) (addrs : Fin q → Fin N)
    (ps : Fin q → Fin (2 ^ L)) (a : Fin N) : Finset (PathNode L) :=
  match lastAccess? addrs a with
  | some i₀ => (outerBoundary T).filter fun w => ∀ j, i₀ ≤ j → onPath (ps j) w = false
  | none => ∅

private lemma mgf_single_addr_factor_le {L : ℕ} (T : RootSubtree L) (Wa : Finset (PathNode L))
    {α : ℝ} (hα0 : 0 ≤ α) :
    ((2 ^ L : ℝ)⁻¹ * ∑ y : Fin (2 ^ L), (1 + α *
      (if y ∈ subtreeLeaves T ∨ (∃ w ∈ Wa, onPath y w = true) then (1 : ℝ) else 0))) ≤
    (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) *
      ∏ w ∈ Wa, (1 + α * leafProb w) := by
  have hsub_ind : (∑ y : Fin (2 ^ L), (if y ∈ subtreeLeaves T ∨
        (∃ w ∈ Wa, onPath y w = true) then (1 : ℝ) else 0)) ≤
      (subtreeLeaves T).card + ∑ w ∈ Wa, ((onPathLeaves w).card : ℝ) := by
    rw [Finset.sum_boole, show Finset.univ.filter (fun y => y ∈ subtreeLeaves T ∨
        ∃ w ∈ Wa, onPath y w = true) = subtreeLeaves T ∪ Wa.biUnion onPathLeaves from
      Finset.ext fun y => by simp [onPathLeaves]]
    exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  refine (?_ : _ ≤ 1 + α * (((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹ +
      ∑ w ∈ Wa, leafProb w)).trans ?_
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, mul_add,
      inv_mul_cancel₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hsub_ind (show 0 ≤ (2 ^ L : ℝ)⁻¹ by positivity)
    conv_rhs at hmul =>
      rw [add_mul, Finset.sum_mul]
      simp only [card_leaves_onPath_real]
    nlinarith
  · clear hsub_ind
    induction Wa using Finset.induction_on with
    | empty => simp [mul_assoc]
    | insert z W hz ih =>
      rw [Finset.sum_insert hz, Finset.prod_insert hz]
      have hge1 : 1 ≤ (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) *
          ∏ w ∈ W, (1 + α * leafProb w) := le_trans
        (by linarith [show 0 ≤ α * (((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹ +
          ∑ w ∈ W, leafProb w) by positivity]) ih
      nlinarith [show 0 ≤ α * leafProb z by positivity]

private lemma mgf_boundary_swap_le {L N q : ℕ} (T : RootSubtree L) (addrs : Fin q → Fin N)
    (ps : Fin q → Fin (2 ^ L)) {α : ℝ} (hα0 : 0 ≤ α) :
    ∏ a : Fin N, ∏ w ∈ avoidWindow T addrs ps a, (1 + α * leafProb w) ≤
      suffixAvoidProd α ps (outerBoundary T) := by
  have hrewrite : ∀ a, ∏ w ∈ avoidWindow T addrs ps a, (1 + α * leafProb w) =
      ∏ w ∈ outerBoundary T, if w ∈ avoidWindow T addrs ps a then 1 + α * leafProb w else 1 := by
    intro a
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr]
    cases h : lastAccess? addrs a <;> simp [avoidWindow, h, Finset.filter_subset]
  simp_rw [hrewrite]
  rw [Finset.prod_comm]
  dsimp only [suffixAvoidProd]
  gcongr with w _
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  refine pow_le_pow_right₀ (by linarith [show 0 ≤ α * leafProb w by positivity]) <|
    (Finset.card_le_card (t := (Finset.univ.filter fun i : Fin q =>
      ∀ j, i ≤ j → onPath (ps j) w = false).image addrs) fun a ha => ?_).trans Finset.card_image_le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  cases hl : lastAccess? addrs a with
  | none => simp [avoidWindow, hl] at ha
  | some i₀ =>
    simp only [avoidWindow, hl, Finset.mem_filter] at ha
    exact Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩,
      lastAccess?_inj hl⟩

private lemma infORAM_mgf_cond_le {L N q : ℕ} (hN : N ≤ 2 ^ L) (T : RootSubtree L)
    (addrs : Fin q → Fin N) (ps : Fin q → Fin (2 ^ L)) {lam : ℝ} (hlam0 : 0 ≤ lam) :
    let α := Real.exp lam - 1
    ((2 ^ L : ℝ) ^ N)⁻¹ * ∑ pm : Fin N → Fin (2 ^ L),
        ∏ a : Fin N, Real.exp (lam * (loadInd T addrs ps pm a : ℝ)) ≤
      Real.exp (α * (subtreeLeaves T).card) * suffixAvoidProd α ps (outerBoundary T) := by
  intro α
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Real.one_le_exp hlam0)
  have hprod_sum : ∑ pm : Fin N → Fin (2 ^ L),
        ∏ a : Fin N, Real.exp (lam * (loadInd T addrs ps pm a : ℝ)) =
      ∏ a : Fin N, ∑ y : Fin (2 ^ L), (1 + α *
        (if y ∈ subtreeLeaves T ∨ (∃ w ∈ avoidWindow T addrs ps a, onPath y w = true)
          then (1 : ℝ) else 0)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun pm _ => Finset.prod_congr rfl fun a _ => ?_
    have heqv : (∃ i₀, lastAccess? addrs a = some i₀ ∧ ∃ w ∈ outerBoundary T,
        onPath (pm a) w = true ∧ ∀ j, i₀ ≤ j → onPath (ps j) w = false) ↔
        ∃ w ∈ avoidWindow T addrs ps a, onPath (pm a) w = true := by
      cases h : lastAccess? addrs a <;> simp [avoidWindow, h]
      tauto
    dsimp only [loadInd]
    simp_rw [heqv]
    split_ifs <;> simp [α]
  rw [hprod_sum, show ((2 ^ L : ℝ) ^ N)⁻¹ = ∏ _ : Fin N, (2 ^ L : ℝ)⁻¹ by simp,
    ← Finset.prod_mul_distrib]
  calc _ ≤ ∏ a : Fin N, ((1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) *
        ∏ w ∈ avoidWindow T addrs ps a, (1 + α * leafProb w)) := by
        gcongr 1 with a _
        exact mgf_single_addr_factor_le T (avoidWindow T addrs ps a) hα0
    _ = (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) ^ N *
        ∏ a : Fin N, ∏ w ∈ avoidWindow T addrs ps a, (1 + α * leafProb w) := by
        simp [Finset.prod_mul_distrib]
    _ ≤ _ := by
      refine mul_le_mul ?_ (mgf_boundary_swap_le T addrs ps hα0) (by positivity) (by positivity)
      refine (pow_le_pow_left₀ (b := Real.exp (α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹))
        (by positivity)
        (by linarith [Real.add_one_le_exp (α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹)])
        N).trans ?_
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hN' : (N : ℝ) * (2 ^ L : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact_mod_cast hN
      nlinarith [show 0 ≤ α * ((subtreeLeaves T).card : ℝ) by positivity]

private lemma infORAM_mgf_law_rewrite {L N q : ℕ} (addrs : Fin q → Fin N)
    (T : RootSubtree L) (lam : ℝ) :
    (((2 ^ L : ℝ) ^ N)⁻¹ * ((2 ^ L : ℝ) ^ q)⁻¹) *
        ∑ pm₀ : Fin N → Fin (2 ^ L), ∑ fresh : Fin q → Fin (2 ^ L),
          ∏ a : Fin N, Real.exp (lam * (loadInd T addrs
            (posMapTrace addrs pm₀ fresh).accesses
            (posMapTrace addrs pm₀ fresh).finalPosMap a : ℝ)) =
      ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps : Fin q → Fin (2 ^ L),
        ((2 ^ L : ℝ) ^ N)⁻¹ * ∑ pm : Fin N → Fin (2 ^ L),
          ∏ a : Fin N, Real.exp (lam * (loadInd T addrs ps pm a : ℝ)) := by
  let _ : Fintype (PosMapTraceResult L N q) :=
    Fintype.ofEquiv ((Fin q → Fin (2 ^ L)) × (Fin N → Fin (2 ^ L)))
      ⟨fun p => ⟨p.1, p.2⟩, fun r => (r.accesses, r.finalPosMap),
        fun _ => rfl, fun _ => rfl⟩
  let score : PosMapTraceResult L N q → ℝ := fun r =>
    ∏ a : Fin N, Real.exp (lam * (loadInd T addrs r.accesses r.finalPosMap a : ℝ))
  have hpm := congrArg (fun p => (∑ r, (p r).toReal * score r))
    (posMapTrace_pmf_eq (L := L) addrs)
  simp only [Bind.bind, Pure.pure, Cslib.Probability.PMF.sum_bind_mul,
    Cslib.Probability.PMF.sum_pure_toReal_mul (Finset.mem_univ _),
    uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum] at hpm
  simpa [score, Finset.mul_sum, mul_assoc] using hpm

/-- **Uniform Suffix-Avoidance MGF Bound** (corresponding to the MGF step inside the proof of
Lemma 5 in `arXiv:1202.5150v3` §5.6, pp. 16–17): under `infORAMRunDist` with `N ≤ 2 ^ L`, for any
operation sequence `ops` and `0 ≤ lam < log 2`, the extended-real MGF of `subtreeLoad T` is at most
`ENNReal.ofReal ((2 - Real.exp lam) ^ (-(T.card + 1 : ℤ)))`. -/
theorem infORAM_subtree_mgf_le {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (hN : N ≤ 2 ^ L) (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val)
    (T : RootSubtree L) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam < Real.log 2) :
    (∑' st, infORAMRunDist (L := L) mem₀ ops st *
        ENNReal.ofReal (Real.exp (lam * (subtreeLoad T st : ℝ)))) ≤
      ENNReal.ofReal ((2 - Real.exp lam) ^ (-(T.card + 1 : ℤ))) := by
  set α := Real.exp lam - 1
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Real.one_le_exp hlam0)
  have hα1 : α < 1 := by linarith [show Real.exp lam < 2 by real_log]
  dsimp only [infORAMRunDist]
  rw [tsum_bind_mul]
  simp_rw [tsum_map_mul, tsum_fintype]
  rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top
    (PMF.apply_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top))]
  refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [uniformOfFintype_apply]
  ennreal_to_real
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum,
    ← mul_assoc]
  have hexp_le : Real.exp (α * (subtreeLeaves T).card) ≤
      (1 - α) ^ (-((subtreeLeaves T).card : ℤ)) := by
    rw [mul_comm, Real.exp_natCast_mul, zpow_neg, zpow_natCast, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [← inv_inv (Real.exp α), ← Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-α)])
  calc _ ≤ ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps : Fin q → Fin (2 ^ L),
          ((2 ^ L : ℝ) ^ N)⁻¹ * ∑ pm : Fin N → Fin (2 ^ L),
            ∏ a : Fin N, Real.exp (lam * (loadInd T (fun i => (ops i).addr) ps pm a : ℝ)) := by
        rw [← infORAM_mgf_law_rewrite]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pm₀ _ =>
          Finset.sum_le_sum fun fresh _ => ?_) (by positivity)
        have htr := oramRun_posMap_eq_posMapTrace none (initInfState pm₀ mem₀) ops fresh
        dsimp only [initInfState] at htr
        rw [← congrArg PosMapTraceResult.accesses htr, ← congrArg PosMapTraceResult.finalPosMap htr,
          ← Real.exp_sum, ← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by exact_mod_cast subtreeLoad_le_sum_loadInd T mem₀ pm₀ ops fresh) hlam0)
    _ ≤ Real.exp (α * (subtreeLeaves T).card) * (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps,
          suffixAvoidProd α ps (outerBoundary T)) := by
        conv_rhs => rw [mul_left_comm, Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ps _ =>
          infORAM_mgf_cond_le hN T (fun i => (ops i).addr) ps hlam0) (by positivity)
    _ ≤ (1 - α) ^ (-((subtreeLeaves T).card : ℤ)) *
          (1 - α) ^ (-((outerBoundary T).card : ℤ)) :=
        mul_le_mul hexp_le (avg_prod_suffixAvoidCount_le T Finset.Subset.rfl hα0 hα1 q)
          (by positivity) (zpow_nonneg (by linarith) _)
    _ ≤ (2 - Real.exp lam) ^ (-(T.card + 1 : ℤ)) := by
        rw [← zpow_add₀ (by linarith), show 1 - α = 2 - Real.exp lam by dsimp only [α]; ring]
        have := outerBoundary_card_le T
        exact zpow_le_zpow_right_of_le_one₀ (by linarith) (by linarith) (by omega)

end Cslib.Crypto.Protocols.ORAM.PathORAM
