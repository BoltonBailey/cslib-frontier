/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.Internal
import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.LocalApprox
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Known Single-Minded Wrapper Subprocedure (`KSM-PROC`)

Formalizes the known single-minded warm-up from [Lavi2007] §12.5 (Definition 12.40,
Proposition 12.41, Claim 12.43, and the game-theoretic core of Theorem 12.45, pp. 323–324):
wrapping any abstract feasible `c`-approximation `alg` yields a dominant-strategy
`O(log(v_max) · c)`-approximation (`ksmProc_isDominantStrategyImpl_of_alg`).

## References

* [R. Lavi, *Computationally Efficient Approximation Mechanisms*, Chapter 12, §12.5,
  pp. 321–327][Lavi2007]
-/

public section

namespace Cslib.GameTheory.Mechanism.Wrapper

open Finset Internal

variable {N M : Type*} [Fintype N] [LinearOrder N] [DecidableEq M]

/-- Full-history strategy for the KSM wrapper (`true` doubles, `false` permanently retires). -/
abbrev KsmStrategy (N M : Type*) :=
  List (WrapperState N M) → WrapperState N M → Finset N → (N → Finset M) → Bool

/-- Greedy Pareto-maximizing extension for KSM players ([Lavi2007], p. 323). -/
@[expose] def ksmExtendPareto (bundle : N → Finset M) (L W : Finset N) : Finset N :=
  (Finset.univ.sort (· ≤ ·)).foldl
    (fun acc i =>
      if i ∉ L ∧ i ∉ acc ∧ ∀ k ∈ acc, Disjoint (bundle i) (bundle k) then insert i acc else acc)
    W

private structure KsmParetoProps (bundle : N → Finset M) (L W W' : Finset N) : Prop where
  sub : W ⊆ W'
  disj : Disjoint W' L
  pw : (W' : Set N).PairwiseDisjoint bundle
  pareto : ∀ i, i ∉ W' ∪ L → ∃ l ∈ W', ¬ Disjoint (bundle i) (bundle l)

private theorem ksmExtendPareto_props (bundle : N → Finset M) (L W : Finset N)
    (hdisj : Disjoint W L) (hpw : (W : Set N).PairwiseDisjoint bundle) :
    KsmParetoProps bundle L W (ksmExtendPareto bundle L W) := by
  let step : Finset N → N → Finset N := fun acc i =>
    if i ∉ L ∧ i ∉ acc ∧ ∀ k ∈ acc, Disjoint (bundle i) (bundle k) then insert i acc else acc
  have hfold (xs : List N) (acc : Finset N) (hd : Disjoint acc L)
      (hp : (acc : Set N).PairwiseDisjoint bundle) :
      acc ⊆ xs.foldl step acc ∧ Disjoint (xs.foldl step acc) L ∧
      (((xs.foldl step acc : Finset N) : Set N).PairwiseDisjoint bundle) ∧
      (∀ i ∈ xs, i ∉ xs.foldl step acc ∪ L →
        ∃ l ∈ xs.foldl step acc, ¬ Disjoint (bundle i) (bundle l)) := by
    induction xs generalizing acc with
    | nil => exact ⟨Subset.rfl, hd, hp, fun _ h => absurd h List.not_mem_nil⟩
    | cons a tl ih =>
      by_cases hc : a ∉ L ∧ a ∉ acc ∧ ∀ k ∈ acc, Disjoint (bundle a) (bundle k)
      · have hstep : step acc a = insert a acc := ite_eq_left hc
        obtain ⟨hcL, _, hcD⟩ := hc
        obtain ⟨hsub, hdt, hpt, hpar⟩ := ih (insert a acc)
          (Finset.disjoint_insert_left.2 ⟨hcL, hd⟩)
          (Finset.coe_insert a acc ▸ hp.insert fun k hk _ => hcD k hk)
        rw [List.foldl_cons, hstep]
        exact ⟨(Finset.subset_insert a acc).trans hsub, hdt, hpt, fun i hi hnot =>
          (List.mem_cons.1 hi).elim
            (fun h => absurd (Finset.mem_union_left _ (hsub (h ▸ Finset.mem_insert_self a acc)))
              hnot)
            fun htl => hpar i htl hnot⟩
      · have hstep : step acc a = acc := ite_eq_right hc
        obtain ⟨hsub, hdt, hpt, hpar⟩ := ih acc hd hp
        rw [List.foldl_cons, hstep]
        refine ⟨hsub, hdt, hpt, fun i hi hnot =>
          (List.mem_cons.1 hi).elim (fun h => by
            subst h
            obtain ⟨hiF, hiL⟩ := Finset.notMem_union.1 hnot
            push Not at hc
            obtain ⟨l, hl, hnd⟩ := hc hiL fun ha => hiF (hsub ha)
            exact ⟨l, hsub hl, hnd⟩) fun htl => hpar i htl hnot⟩
  obtain ⟨h1, h2, h3, h4⟩ := hfold (Finset.univ.sort (· ≤ ·)) W hdisj hpw
  exact ⟨h1, h2, h3, fun i hi => h4 i ((Finset.mem_sort (· ≤ ·)).2 (Finset.mem_univ i)) hi⟩

/-- **The `KSM-PROC` subprocedure** ([Lavi2007], Definition 12.40, p. 323). -/
@[expose] def ksmProc (bundle : N → Finset M) (alg : (N → ℝ) → Finset N) :
    WrapperProc N M (KsmStrategy N M) where
  initBundle := bundle
  proc _ _ st :=
    let wAlg := (alg fun i => (st.val i : ℝ)).filter fun i => 0 < st.val i
    let wBase := if ∑ i ∈ st.winners, st.val i ≤ ∑ i ∈ wAlg, st.val i then wAlg else st.winners
    (ksmExtendPareto bundle st.losers wBase, st.bundle)
  chooseDouble s past st W' s' := s past st W' s'

/-- Canonical dominant strategy for a KSM player with true value `v` ([Lavi2007], Proposition
12.41, p. 323): double iff `2 * v_i^j < v`, else permanently retire. -/
@[expose] noncomputable def ksmDominantStrategy (i : N) (v : ℝ) : KsmStrategy N M :=
  fun _ st _ _ => by classical exact decide (2 * (st.val i : ℝ) < v)

/-- Value-respecting KSM strategies for player `i` with value `v`. -/
@[expose] def ksmDominantSet (i : N) (v : ℝ) : Set (KsmStrategy N M) :=
  {s | ∀ past st W' s',
    (v < 2 * (st.val i : ℝ) → s past st W' s' = false) ∧
    (2 * (st.val i : ℝ) < v → s past st W' s' = true)}

omit [Fintype N] [LinearOrder N] [DecidableEq M] in
/-- The canonical dominant strategy `ksmDominantStrategy i v` belongs to `ksmDominantSet i v`. -/
theorem ksmDominantStrategy_mem (i : N) (v : ℝ) :
    ksmDominantStrategy (M := M) i v ∈ ksmDominantSet i v := fun _ _ _ _ => by
  classical
  simp only [ksmDominantStrategy, decide_eq_false_iff_not, decide_eq_true_eq]
  exact ⟨fun h => not_lt.2 h.le, id⟩

private theorem ksmProc_bundle_eq (bundle : N → Finset M) (alg : (N → ℝ) → Finset N)
    (σ : N → KsmStrategy N M) (j : ℕ) :
    (wrapperState (ksmProc bundle alg) σ j).bundle = bundle :=
  wrapperState_ind (P := ksmProc bundle alg) (σ := σ) (Q := fun st => st.bundle = bundle) rfl
    (fun _ ht ih => (wrapperState_succ_bundle ht).trans ih) j

private structure KsmStepProps (bundle : N → Finset M) (alg : (N → ℝ) → Finset N)
    (st : WrapperState N M) (W' : Finset N) : Prop where
  disj : Disjoint W' st.losers
  pw : (W' : Set N).PairwiseDisjoint bundle
  pareto : ∀ i, i ∉ W' ∪ st.losers → ∃ l ∈ W', ¬ Disjoint (bundle i) (bundle l)
  imp : ∑ i ∈ st.winners, st.val i ≤ ∑ i ∈ W', st.val i
  alg_le : ∑ i ∈ (alg fun i => (st.val i : ℝ)).filter (fun i => 0 < st.val i), st.val i ≤
    ∑ i ∈ W', st.val i

private theorem ksmProc_step_props (bundle : N → Finset M) {alg : (N → ℝ) → Finset N}
    (halg_feas : ∀ v : N → ℝ, (∀ i, 0 ≤ v i) → (alg v : Set N).PairwiseDisjoint bundle)
    {σ : N → KsmStrategy N M} {j : ℕ}
    (hdisj : Disjoint (wrapperState (ksmProc bundle alg) σ j).winners
      (wrapperState (ksmProc bundle alg) σ j).losers)
    (hpw : ((wrapperState (ksmProc bundle alg) σ j).winners : Set N).PairwiseDisjoint bundle) :
    KsmStepProps bundle alg (wrapperState (ksmProc bundle alg) σ j)
      (wrapperProcRes (ksmProc bundle alg) σ j).1 := by
  set st := wrapperState (ksmProc bundle alg) σ j
  let wAlg := (alg fun i => (st.val i : ℝ)).filter fun i => 0 < st.val i
  have hwAlg_disj : Disjoint wAlg st.losers := Finset.disjoint_left.2 fun i hi hiL =>
    (Finset.mem_filter.1 hi).2.ne' ((mem_losers_iff_val_eq_zero _ σ j i).1 hiL)
  have hwAlg_pw : (wAlg : Set N).PairwiseDisjoint bundle :=
    (halg_feas _ fun _ => Nat.cast_nonneg _).subset (by exact_mod_cast Finset.filter_subset _ _)
  let wBase := if ∑ i ∈ st.winners, st.val i ≤ ∑ i ∈ wAlg, st.val i then wAlg else st.winners
  obtain ⟨hbd, hbpw, hbw, hba⟩ :
      Disjoint wBase st.losers ∧ (wBase : Set N).PairwiseDisjoint bundle ∧
      ∑ i ∈ st.winners, st.val i ≤ ∑ i ∈ wBase, st.val i ∧
      ∑ i ∈ wAlg, st.val i ≤ ∑ i ∈ wBase, st.val i := by
    dsimp only [wBase]
    split_ifs with h
    exacts [⟨hwAlg_disj, hwAlg_pw, h, le_rfl⟩, ⟨hdisj, hpw, le_rfl, (not_le.1 h).le⟩]
  have hp := ksmExtendPareto_props bundle st.losers wBase hbd hbpw
  exact ⟨hp.disj, hp.pw, hp.pareto, hbw.trans (Finset.sum_le_sum_of_subset hp.sub),
    hba.trans (Finset.sum_le_sum_of_subset hp.sub)⟩

private theorem ksmProc_isProperOn_and_hasImprovementOn (bundle : N → Finset M)
    {alg : (N → ℝ) → Finset N}
    (halg_feas : ∀ v : N → ℝ, (∀ i, 0 ≤ v i) → (alg v : Set N).PairwiseDisjoint bundle)
    (σ : N → KsmStrategy N M) :
    (ksmProc bundle alg).IsProperOn σ ∧ (ksmProc bundle alg).HasImprovementOn σ := by
  set P := ksmProc bundle alg
  have hinv (j : ℕ) : Disjoint (wrapperState P σ j).winners (wrapperState P σ j).losers ∧
      ((wrapperState P σ j).winners : Set N).PairwiseDisjoint bundle :=
    wrapperState_ind (P := P) (σ := σ)
      (Q := fun st : WrapperState N M =>
        Disjoint st.winners st.losers ∧ (st.winners : Set N).PairwiseDisjoint bundle)
      ⟨Finset.disjoint_empty_left _, by simp only [initState, Finset.coe_empty,
        Set.pairwiseDisjoint_empty]⟩
      (fun m ht ih =>
        let hs := ksmProc_step_props bundle halg_feas ih.1 ih.2
        ⟨disjoint_succ_winners_losers ht hs.disj, wrapperState_succ_winners ht ▸ hs.pw⟩) j
  refine ⟨fun j _ => ?_, fun j _ =>
    (ksmProc_step_props bundle halg_feas (hinv j).1 (hinv j).2).imp⟩
  have hs := ksmProc_step_props bundle halg_feas (hinv j).1 (hinv j).2
  change _ ∧ _ ∧ _ ∧ _
  rw [show (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).2 = bundle from
    ksmProc_bundle_eq bundle alg σ j]
  exact ⟨hs.pw, hs.disj, hs.pareto,
    fun _ => (congrFun (ksmProc_bundle_eq bundle alg σ j) _).symm.subset⟩

omit [Fintype N] [LinearOrder N] [DecidableEq M] in
/-- **Proposition 12.41 (retirement threshold)** ([Lavi2007], §12.5, p. 323). -/
theorem ksmDominantStrategy_retire_iff (i : N) {v : ℝ} (past : List (WrapperState N M))
    (st : WrapperState N M) (W' : Finset N) (s' : N → Finset M) (hle : (st.val i : ℝ) ≤ v) :
    ksmDominantStrategy i v past st W' s' = false ↔
      v / 2 ≤ (st.val i : ℝ) ∧ (st.val i : ℝ) ≤ v := by
  classical
  simp only [ksmDominantStrategy, decide_eq_false_iff_not, not_lt]
  exact ⟨fun h => ⟨by linarith, hle⟩, fun ⟨h, _⟩ => by linarith⟩

/-- **Proposition 12.41 (dominant strategy)** ([Lavi2007], §12.5, p. 323). -/
theorem ksmDominantStrategy_isDominant (bundle : N → Finset M) (alg : (N → ℝ) → Finset N)
    (halg_feas : ∀ v : N → ℝ, (∀ i, 0 ≤ v i) → (alg v : Set N).PairwiseDisjoint bundle)
    (i : N) (p : SingleValuePlayer M) (hb : bundle i ∈ p.desired) :
    (ksmProc bundle alg).IsDominantStrategy p i (ksmDominantStrategy i p.value) := fun st σ =>
  utility_le_of_first_divergence
    (utility_nonneg_of_desired_of_val_le p
      (fun j => (congrFun (ksmProc_bundle_eq bundle alg _ j) i).symm ▸ hb)
      (val_le_of_not_double_above p.one_le_value fun past st' W' s' =>
        ((show Function.update σ i (ksmDominantStrategy i p.value) i ∈ ksmDominantSet i p.value by
          simpa only [Function.update_self] using ksmDominantStrategy_mem (M := M) i p.value)
          past st' W' s').1))
    fun j hj_eq hm_ne hnotT =>
      utility_le_zero_of_step_divergence (fun _ h => by simp only [Function.update_of_ne h])
        (ksmProc_isProperOn_and_hasImprovementOn bundle halg_feas _).1
        hj_eq hm_ne hnotT rfl fun _ hdom_false => by
          simpa only [ksmProc, Function.update_self, ksmDominantStrategy,
            decide_eq_false_iff_not, not_lt] using hdom_false

/-- **Claim 12.43** ([Lavi2007], §12.5, p. 324): `ksmProc bundle alg` is a
`c`-local-approximation with respect to `ksmDominantSet`. -/
theorem ksmProc_isLocalApproxOn [Fintype M] (bundle : N → Finset M)
    (hbundle : ∀ i, (bundle i).Nonempty) (v : N → ℝ) (hv : ∀ i, 1 ≤ v i)
    {alg : (N → ℝ) → Finset N} {c : ℝ} (hc : 0 ≤ c)
    (halg_feas : ∀ w : N → ℝ, (∀ i, 0 ≤ w i) → (alg w : Set N).PairwiseDisjoint bundle)
    (halg_approx : ∀ (w : N → ℝ), (∀ i, 0 ≤ w i) → ∀ W : Finset N,
      (W : Set N).PairwiseDisjoint bundle → ∑ i ∈ W, w i ≤ c * ∑ i ∈ alg w, w i) :
    let players := fun i => SingleValuePlayer.singleMinded (bundle i) (hbundle i) (v i) (hv i)
    (ksmProc bundle alg).IsLocalApproxOn players (fun i => ksmDominantSet i (v i)) c := by
  intro players σ hσ
  obtain ⟨hproper, himp⟩ := ksmProc_isProperOn_and_hasImprovementOn bundle halg_feas σ
  refine ⟨hproper, himp, fun j hnotT => ?_,
    fun j i => (congrFun (ksmProc_bundle_eq bundle alg σ j) i).symm.subset,
    fun j i => val_le_of_not_double_above (hv i) (fun past st' W' s' => (hσ i past st' W' s').1) j,
    fun j i hi => half_le_val_of_retiredAt (fun past st' W' s' => (hσ i past st' W' s').2) hi⟩
  classical
  refine optWelfareOn_le fun alloc hfeas => ?_
  set st := wrapperState (ksmProc bundle alg) σ j
  let Wopt := (retiredAt (ksmProc bundle alg) σ j).filter fun i =>
    alloc i ∈ restrictedDesired (fun k => (players k).desired) st.bundle i
  have hWopt_pw : (Wopt : Set N).PairwiseDisjoint bundle := fun _ h1 _ h2 hne => by
    obtain ⟨_, h1des, _⟩ := Finset.mem_filter.1 h1
    obtain ⟨_, h2des, _⟩ := Finset.mem_filter.1 h2
    exact (hfeas hne).mono h1des h2des
  have hfilter_eq : ∑ i ∈ alg (fun i => (st.val i : ℝ)), (st.val i : ℝ) =
      ∑ i ∈ (alg fun i => (st.val i : ℝ)).filter (fun i => 0 < st.val i), (st.val i : ℝ) :=
    (Finset.sum_filter_of_ne fun _ _ h => Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 h)).symm
  have hleW1 : ∑ i ∈ (alg fun i => (st.val i : ℝ)).filter (fun i => 0 < st.val i), (st.val i : ℝ) ≤
      ∑ i ∈ (wrapperState (ksmProc bundle alg) σ (j + 1)).winners, (st.val i : ℝ) := by
    rw [wrapperState_succ_winners hnotT]
    have hs := ksmProc_step_props bundle halg_feas
      (disjoint_winners_losers_of_isProperOn hproper j)
      (by simpa only [ksmProc_bundle_eq] using winners_pairwiseDisjoint_of_isProperOn hproper j)
    exact_mod_cast hs.alg_le
  rw [welfareOn_eq_sum_filter]
  exact (halg_approx _ (fun _ => Nat.cast_nonneg _) Wopt hWopt_pw).trans
    (mul_le_mul_of_nonneg_left (hfilter_eq.trans_le hleW1) hc)

/-- Intermediate game-theoretic step toward [Lavi2007], Theorem 12.45 (§12.5, p. 324; models `alg`
as an abstract mathematical function without machine-model running-time bounds, `#7789`). -/
theorem ksmProc_isDominantStrategyImpl_of_alg [Fintype M] (bundle : N → Finset M)
    (hbundle : ∀ i, (bundle i).Nonempty) (v : N → ℝ) (hv : ∀ i, 1 ≤ v i)
    {v_max : ℝ} (hv_le : ∀ i, v i ≤ v_max)
    {alg : (N → ℝ) → Finset N} {c : ℝ} (hc : 0 ≤ c)
    (halg_feas : ∀ w : N → ℝ, (∀ i, 0 ≤ w i) → (alg w : Set N).PairwiseDisjoint bundle)
    (halg_approx : ∀ (w : N → ℝ), (∀ i, 0 ≤ w i) → ∀ W : Finset N,
      (W : Set N).PairwiseDisjoint bundle → ∑ i ∈ W, w i ≤ c * ∑ i ∈ alg w, w i) :
    let players := fun i => SingleValuePlayer.singleMinded (bundle i) (hbundle i) (v i) (hv i)
    (ksmProc bundle alg).IsDominantStrategyImpl players (fun i => ksmDominantStrategy i (v i))
      (1 + 2 * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 1) * c) := by
  intro players
  set P := ksmProc bundle alg
  set σStar : N → KsmStrategy N M := fun i => ksmDominantStrategy i (v i)
  have hloc := ksmProc_isLocalApproxOn bundle hbundle v hv hc halg_feas halg_approx
  have hσStar_mem (i : N) : σStar i ∈ ksmDominantSet i (v i) := ksmDominantStrategy_mem i (v i)
  obtain ⟨hT, _, _, hrBar⟩ := P.optWelfare_rBar_le hloc hc hv_le hσStar_mem
  obtain ⟨hproper, _, _, hdes, _, _⟩ := hloc σStar hσStar_mem
  have hopt_losers : optWelfareOn (wrapperState P σStar (termRound P σStar)).losers
      (fun i => (players i).value) (fun i => (players i).desired) ≤
      optWelfareOn (wrapperState P σStar (termRound P σStar)).losers
        (fun i => (players i).value) (rBarDesired P σStar players) :=
    optWelfareOn_le fun alloc hfeas => by
      classical
      let alloc' : N → Finset M := fun i => if bundle i ⊆ alloc i then bundle i else ∅
      have hfeas' : IsFeasibleAlloc alloc' := isFeasibleAlloc_ite_empty fun _ _ hne h1 h2 =>
        (hfeas hne).mono h1 h2
      have hw_eq : welfareOn (wrapperState P σStar (termRound P σStar)).losers
            (fun i => (players i).value) (fun i => (players i).desired) alloc =
          welfareOn (wrapperState P σStar (termRound P σStar)).losers
            (fun i => (players i).value) (rBarDesired P σStar players) alloc' :=
        Finset.sum_congr rfl fun i _ => by
          have hbun : (wrapperState P σStar (retireRound P σStar i)).bundle i = bundle i :=
            congrFun (ksmProc_bundle_eq bundle alg σStar _) i
          have hiff : alloc' i ∈ rBarDesired P σStar players i ↔ alloc i ∈ (players i).desired := by
            simp only [rBarDesired, restrictedDesired, hbun, alloc', players,
              SingleValuePlayer.singleMinded, Set.mem_ofPred_eq]
            split_ifs with hsub
            · exact ⟨fun _ => hsub, fun _ => ⟨Subset.rfl, Subset.rfl⟩⟩
            · exact ⟨fun h => ((hbundle i).ne_empty (Finset.subset_empty.1 h.1)).elim,
                fun h => (hsub h).elim⟩
          simp only [hiff]
      exact hw_eq.le.trans (welfareOn_le_optWelfareOn _ _ _ hfeas')
  have hsplit := optWelfare_le_socialWelfare_add_losers hT fun i _ => hdes (termRound P σStar) i
  exact ⟨fun i => ksmDominantStrategy_isDominant bundle alg halg_feas i (players i) Subset.rfl,
    hT, P.isFeasibleAlloc_of_isProperOn hproper, by linarith⟩

end Cslib.GameTheory.Mechanism.Wrapper
