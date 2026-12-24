/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.DeferredAcceptance
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import Mathlib.Data.Set.Finite.Basic

/-!
# Blocking lemma, incentives, and comparative statics with incomplete lists

This module extends the blocking lemma and incentive theory of
`CslibFrontier.Algorithms.Lean.StableMatching.Blocking` and `Incentives` to one-to-one markets
with **strict, possibly incomplete preference lists and unequal sides** (`IncompleteInstance m n`),
without assuming preference lists are duplicate-free (`Nodup`).

1. **Blocking lemma (Hwang; [GaleSotomayor1985])**: `IncompleteInstance.exists_isBlockingPair_of_lt`
   generalizes the blocking lemma to arbitrary receiver-individually-rational partial matchings `μ`.
2. **Weak Pareto optimality & coalitional strategy-proofness**: under proposer-proposing
   deferred acceptance in `IncompleteInstance m n`, no coalition of proposers can misreport
   (including truncating lists or declaring new partners acceptable) so that every member gets a
   strictly preferred outcome under *any* stable matching of the reported market (cf.
   [DubinsFreedman1981], Theorems (9) and (17), and [Roth1982], Theorem 5, for classical
   strategy-proofness results in two-sided matching).
3. **Impossibility of mutually strategy-proof stable mechanisms on `IncompleteInstance m n`**:
   with incomplete lists (allowing truncation) and preference scores ranking unacceptable partners
   strictly below staying unmatched (`propScore` / `recvScore`), **no** stable
   `PartialMatchingMechanism m n` is strategy-proof for both proposers and receivers whenever
   **`2 ≤ m ∧ 2 ≤ n`** — contrasting with the complete-list threshold `n ≥ 3`
   (`RothImpossibility.lean`; cf. [Roth1982], Theorem 3, for the classical impossibility of a
   mutually strategy-proof stable mechanism). Conversely, when **`m ≤ 1 ∨ n ≤ 1`**,
   proposer-proposing (and receiver-proposing) deferred acceptance is strategy-proof for **both**
   sides.
4. **Entry comparative statics ([GaleSotomayor1985])**: adding a new receiver to a market leaves
   every original proposer weakly better off and every original receiver weakly worse off under
   **both** proposer-optimal (`deferredAcceptance`) and receiver-optimal
   (`receiverDeferredAcceptance`) deferred acceptance, with dual results for adding a proposer.

## Main definitions

* `Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.updatePropPref`,
  `Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.updateRecvPref`: single-agent
  misreports (allowing truncation and reordering).
* `Cslib.Algorithms.Lean.StableMatching.PartialMatchingMechanism`: direct mechanism returning a
  partial matching (`IncompleteInstance m n → PartialMatching m n`), with `IsStable`,
  `IsProposerStrategyProof`, and `IsReceiverStrategyProof`.
* `Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.ExtendsByReceiver`: witness that
  `I' : IncompleteInstance m (n + 1)` extends `I : IncompleteInstance m n` by one added receiver
  preserving existing receivers' lists and existing proposers' relative preferences over `Fin n`.

## Main results

* `IncompleteInstance.propRank_deferredAcceptance_eq_finalState`: exact rank equality
  (holds even if `propPref` contains repeated entries).
* `IncompleteInstance.exists_isBlockingPair_of_lt`: blocking lemma for incomplete lists and
  unequal sides.
* `IncompleteInstance.not_forall_propRank_lt_deferredAcceptance`: weak Pareto optimality for
  proposers (among receiver-individually-rational matchings).
* `IncompleteInstance.not_forall_mem_propRank_lt_of_isStable`: coalitional strategy-proofness of
  `deferredAcceptance` on `IncompleteInstance m n` (cf. [DubinsFreedman1981], Theorem (17)).
* `PartialMatchingMechanism.isProposerStrategyProof_deferredAcceptance`,
  `PartialMatchingMechanism.isReceiverStrategyProof_receiverDeferredAcceptance`: individual
  strategy-proofness of `deferredAcceptance` and `receiverDeferredAcceptance` under
  `propScore` / `recvScore` (including list truncation; cf. [DubinsFreedman1981], Theorem (9),
  and [Roth1982], Theorem 5).
* `PartialMatchingMechanism.not_isStable_and_strategyProof`: no stable
  `PartialMatchingMechanism m n` is strategy-proof for both sides when `2 ≤ m ∧ 2 ≤ n`
  (cf. [Roth1982], Theorem 3).
* `PartialMatchingMechanism.isReceiverStrategyProof_deferredAcceptance_of_le_one`: sharp converse
  when `m ≤ 1 ∨ n ≤ 1`.
* `IncompleteInstance.ExtendsByReceiver.deferredAcceptance_propRank_le`,
  `IncompleteInstance.ExtendsByReceiver.deferredAcceptance_recvRank_le`,
  `IncompleteInstance.ExtendsByReceiver.receiverDeferredAcceptance_recvRank_le`,
  `IncompleteInstance.ExtendsByReceiver.receiverDeferredAcceptance_propRank_le`: comparative
  statics under adding a receiver ([GaleSotomayor1985]).

## References

* [DubinsFreedman1981]
* [GaleSotomayor1985]
* [Roth1982]
* [RothSotomayor1990]
* [SchummerVohra2007]
-/

public section

namespace Cslib.Algorithms.Lean.StableMatching

namespace IncompleteInstance

variable {m n : ℕ} (I : IncompleteInstance m n)

/-! ### Misreports -/

/-- The instance in which proposer `p` reports list `l` (possibly truncated or reordered) and
everyone else reports truthfully. -/
@[expose] def updatePropPref (p : Fin m) (l : List (Fin n)) : IncompleteInstance m n :=
  ⟨Function.update I.propPref p l, I.recvPref⟩

/-- The instance in which receiver `r` reports list `l` and everyone else reports truthfully. -/
@[expose] def updateRecvPref (r : Fin n) (l : List (Fin m)) : IncompleteInstance m n :=
  ⟨I.propPref, Function.update I.recvPref r l⟩

theorem swap_updateRecvPref (r : Fin n) (l : List (Fin m)) :
    (I.updateRecvPref r l).swap = I.swap.updatePropPref r l := rfl

/-! ### Run monotonicity & exact final rank -/

private theorem run_mono_step (k : ℕ) (p : Fin m) : I.run k p ≤ I.run (k + 1) p := by
  rw [run_succ]
  rcases I.step_cases (I.run k) with ⟨h, -⟩ | ⟨q, -, h⟩
  · rw [h]
  · by_cases hpq : p = q <;> simp [h, hpq]

private theorem run_mono {j k : ℕ} (hjk : j ≤ k) (p : Fin m) : I.run j p ≤ I.run k p := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (I.run_mono_step k p)

private theorem run_le_finalState (k : ℕ) (p : Fin m) : I.run k p ≤ I.finalState p := by
  rcases le_total k I.totalLength with h | h
  · exact I.run_mono h p
  · exact le_of_eq (congrFun (I.run_fixed_of_le h I.step_run_fixed) p)

private theorem turnsDown_run_mono {j k : ℕ} (hjk : j ≤ k) {p : Fin m} {r : Fin n}
    (h : I.TurnsDown (I.run j) r p) : I.TurnsDown (I.run k) r p := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    rw [run_succ]
    rcases I.step_cases (I.run k) with ⟨hfix, -⟩ | ⟨q, ⟨r', hr', hd⟩, hupd⟩
    · rwa [hfix]
    · rw [hupd]
      rcases ih with hnot | ⟨x, hx, hxp⟩
      · exact Or.inl hnot
      · rcases eq_or_ne x q with rfl | hxq
        · rcases Option.some.inj (hr'.symm.trans hx) with rfl
          rcases hd with hnot | ⟨y, hy, hyx⟩
          · exact absurd (hxp.trans_le (I.recvRank_le_recvRank_none r' (some p)))
              (not_lt.2 (List.idxOf_eq_length_iff.2 hnot).ge)
          · exact Or.inr ⟨y,
              by
                simpa only [target,
                  Function.update_of_ne (fun e : y = x => hyx.ne (e ▸ rfl))] using hy,
              hyx.trans hxp⟩
        · exact Or.inr ⟨x, by simpa only [target, Function.update_of_ne hxq] using hx, hxp⟩

/-- For every proposer `p`, the final state index of deferred acceptance equals the rank of
`p`'s final outcome (`idxOf` when matched, `length` when unmatched), even with duplicate entries. -/
theorem propRank_deferredAcceptance_eq_finalState (p : Fin m) :
    I.propRank p (I.deferredAcceptance p) = I.finalState p := by
  refine le_antisymm (I.propRank_deferredAcceptance_le p) (not_lt.1 fun hlt => ?_)
  cases hd : I.deferredAcceptance p with
  | none => exact not_lt.2 (I.inv_finalState.le_length p) (by simpa [hd] using hlt)
  | some r =>
    exact I.not_rejected_finalState p ⟨r, hd,
      I.inv_finalState.turnsDown p _ r (by simpa [hd] using hlt)
        (List.getElem?_idxOf (I.isIndividuallyRational_deferredAcceptance p r hd).1)⟩

/-! ### The blocking lemma for incomplete lists -/

private theorem recvRank_deferredAcceptance_lt {q : Fin m} {r : Fin n}
    (hq_lt : I.propRank q (some r) < I.propRank q (I.deferredAcceptance q))
    (hqr : q ∈ I.recvPref r) :
    ∃ x : Fin m, I.deferredAcceptance x = some r ∧
      I.recvRank r (some x) < I.recvRank r (some q) := by
  have hr_mem : r ∈ I.propPref q :=
    (I.propRank_some_lt_none_iff q r).1 (hq_lt.trans_le (I.propRank_le_propRank_none q _))
  exact (I.inv_finalState.turnsDown q _ r (I.propRank_deferredAcceptance_eq_finalState q ▸ hq_lt)
    (List.getElem?_idxOf hr_mem)).resolve_left (not_not.2 hqr)

private theorem exists_last_change (B : Finset (Fin m)) {p₀ : Fin m} (hp₀ : p₀ ∈ B)
    (hpos : 0 < I.finalState p₀) :
    ∃ t < I.totalLength, ∃ p ∈ B, I.run t p ≠ I.run (t + 1) p ∧
      ∀ q ∈ B, I.run (t + 1) q = I.finalState q := by
  obtain ⟨t₀, -, ht₀N, ht₀0, ht₀1⟩ :=
    Nat.exists_and_not_succ (P := fun k => I.run k p₀ = 0) (Nat.zero_le I.totalLength) rfl
      (show I.finalState p₀ ≠ 0 by omega)
  obtain ⟨t, -, htN, ⟨p, hpB, hp⟩, hmax⟩ :=
    Nat.exists_greatest_between (P := fun k => ∃ p ∈ B, I.run k p ≠ I.run (k + 1) p)
      (Nat.le_sub_one_of_lt ht₀N) ⟨p₀, hp₀, fun h => ht₀1 (h.symm.trans ht₀0)⟩
  refine ⟨t, by omega, p, hpB, hp, fun q hq => by_contra fun hne => ?_⟩
  obtain ⟨k, htk, hkN, hk1, hk2⟩ :=
    Nat.exists_and_not_succ (P := fun k => I.run k q = I.run (t + 1) q) (by omega) rfl (Ne.symm hne)
  exact hmax k (by omega) (by omega) ⟨q, hq, fun h => hk2 (h.symm.trans hk1)⟩

private theorem run_succ_eq_update_of_ne {t : ℕ} {p₀ : Fin m}
    (h : I.run t p₀ ≠ I.run (t + 1) p₀) :
    I.Rejected (I.run t) p₀ ∧
      I.run (t + 1) = Function.update (I.run t) p₀ (I.run t p₀ + 1) := by
  rw [run_succ] at h ⊢
  rcases I.step_cases (I.run t) with ⟨hs, -⟩ | ⟨p, hp, hs⟩
  · exact absurd rfl (hs ▸ h)
  · obtain rfl : p₀ = p := by_contra fun hne => h (by rw [hs, Function.update_of_ne hne])
    exact ⟨hp, hs⟩

/-- **The blocking lemma for incomplete lists** (Hwang; [GaleSotomayor1985]): let `μ` be any
partial matching that is individually rational for the receivers (`μ p = some r → p ∈ recvPref r`).
If some proposer `q₀` strictly prefers `μ q₀` to `I.deferredAcceptance q₀`, then `μ` is blocked by
a pair `(x, r)` where `μ q = some r` for some proposer `q` who strictly prefers `μ`, and `x`
weakly prefers `I.deferredAcceptance x` to `μ x`. -/
theorem exists_isBlockingPair_of_lt {μ : PartialMatching m n}
    (hrecIR : ∀ p r, μ p = some r → p ∈ I.recvPref r) {q₀ : Fin m}
    (hq₀ : I.propRank q₀ (μ q₀) < I.propRank q₀ (I.deferredAcceptance q₀)) :
    ∃ (x q : Fin m) (r : Fin n), μ q = some r ∧
      I.propRank q (some r) < I.propRank q (I.deferredAcceptance q) ∧
      I.propRank x (I.deferredAcceptance x) ≤ I.propRank x (μ x) ∧
      I.IsBlockingPair μ x r := by
  classical
  set D := I.deferredAcceptance
  let B : Finset (Fin m) := Finset.univ.filter fun q => I.propRank q (μ q) < I.propRank q (D q)
  have hB (q : Fin m) : q ∈ B ↔ I.propRank q (μ q) < I.propRank q (D q) := by simp [B]
  by_cases hclosed_all : ∀ q ∈ B, ∀ r x,
      μ q = some r → D x = some r → I.recvRank r (some x) < I.recvRank r (some q) → x ∈ B
  · have hclosed (q : Fin m) (hq : q ∈ B) : ∃ x ∈ B, ∃ r, μ q = some r ∧ D x = some r := by
      cases h : μ q with
      | none => exact absurd (h ▸ (hB q).1 hq) (not_lt.2 (I.propRank_le_propRank_none q _))
      | some r =>
        obtain ⟨x, hxD, hxlt⟩ := I.recvRank_deferredAcceptance_lt (h ▸ (hB q).1 hq) (hrecIR q r h)
        exact ⟨x, hclosed_all q hq r x h hxD hxlt, r, rfl, hxD⟩
    let f : B → B := fun ⟨q, hq⟩ => ⟨(hclosed q hq).choose, (hclosed q hq).choose_spec.1⟩
    have hinj : Function.Injective f := fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq => by
      obtain ⟨r₁, hμ₁, hD₁⟩ := (hclosed q₁ hq₁).choose_spec.2
      obtain ⟨r₂, hμ₂, hD₂⟩ := (hclosed q₂ hq₂).choose_spec.2
      have hx : (hclosed q₁ hq₁).choose = (hclosed q₂ hq₂).choose := congrArg Subtype.val heq
      exact Subtype.ext (μ.inj hμ₁ (Option.some.inj ((hx ▸ hD₁).symm.trans hD₂) ▸ hμ₂))
    obtain ⟨t, ht, p₀, hp₀B, hch, hfin⟩ := I.exists_last_change B ((hB q₀).2 hq₀)
      (lt_of_le_of_lt (Nat.zero_le _) (I.propRank_deferredAcceptance_eq_finalState q₀ ▸ hq₀))
    obtain ⟨_, hupd⟩ := I.run_succ_eq_update_of_ne hch
    obtain ⟨⟨q, hqB⟩, hfq⟩ := (Finite.injective_iff_bijective.1 hinj).2 ⟨p₀, hp₀B⟩
    obtain ⟨r₀, hμq, hDp₀⟩ := (hclosed q hqB).choose_spec.2
    replace hDp₀ : D p₀ = some r₀ :=
      (show (hclosed q hqB).choose = p₀ from congrArg Subtype.val hfq) ▸ hDp₀
    have hqp : q ≠ p₀ := fun h => lt_irrefl _ (h ▸ hμq.trans hDp₀.symm ▸ (hB q).1 hqB)
    have hrun_ne (y : Fin m) (hy : y ≠ p₀) : I.run (t + 1) y = I.run t y := by
      rw [hupd, Function.update_of_ne hy]
    have hq_mem : r₀ ∈ I.propPref q := (I.propRank_some_lt_none_iff q r₀).1
      ((hμq ▸ (hB q).1 hqB).trans_le (I.propRank_le_propRank_none q _))
    have hk_q : (I.propPref q).idxOf r₀ < I.run t q := by
      simpa only [D, hμq, propRank_some, I.propRank_deferredAcceptance_eq_finalState q,
        ← hfin q hqB, hrun_ne q hqp] using (hB q).1 hqB
    obtain ⟨x, hx, hxq⟩ := ((I.inv_run t).turnsDown q _ r₀ hk_q
      (List.getElem?_idxOf hq_mem)).resolve_left (not_not.2 (hrecIR q r₀ hμq))
    have hxp : x ≠ p₀ := fun h => I.not_rejected_finalState p₀ ⟨r₀, hDp₀,
      I.turnsDown_run_mono ht ((I.inv_run (t + 1)).turnsDown p₀ (I.run t p₀) r₀
        (by simp [hupd]) (h ▸ hx))⟩
    have hx' : I.target (I.run (t + 1)) x = some r₀ := by simpa [target, hrun_ne x hxp] using hx
    have hxne : I.run (t + 1) x ≠ I.finalState x := fun heq => hxp <|
      I.target_finalState_inj x p₀ r₀ (by simpa only [target, heq] using hx') hDp₀
    have hxle : I.propRank x (D x) ≤ I.propRank x (μ x) :=
      le_of_not_gt fun h => hxne (hfin x ((hB x).2 h))
    have hxlt_rank : I.propRank x (some r₀) < I.propRank x (D x) := by
      rw [propRank_some, I.propRank_deferredAcceptance_eq_finalState x]
      obtain ⟨_, hka⟩ := List.getElem?_eq_some_iff.1 hx'
      exact lt_of_le_of_lt (not_lt.1 fun hlt => by
        simpa [hka] using List.not_of_lt_findIdx (p := (· == r₀)) hlt)
        (lt_of_le_of_ne (I.run_le_finalState (t + 1) x) hxne)
    exact ⟨x, q, r₀, hμq, hμq ▸ (hB q).1 hqB, hxle, hxlt_rank.trans_le hxle,
      μ.eq_some_iff.2 hμq ▸ hxq⟩
  · push Not at hclosed_all
    obtain ⟨q, hqB, r, x, hqr, hxD, hxlt, hxnot⟩ := hclosed_all
    have hxle : I.propRank x (D x) ≤ I.propRank x (μ x) := le_of_not_gt (mt (hB x).2 hxnot)
    have hprop_lt : I.propRank x (some r) < I.propRank x (μ x) :=
      lt_of_le_of_ne (hxD ▸ hxle) fun heq => hxnot <| (μ.inj
        (I.eq_of_propRank_eq (I.isIndividuallyRational_deferredAcceptance x r hxD).1 heq) hqr) ▸ hqB
    exact ⟨x, q, r, hqr, hqr ▸ (hB q).1 hqB, hxle, hprop_lt, μ.eq_some_iff.2 hqr ▸ hxlt⟩

/-! ### Weak Pareto optimality and coalitional strategy-proofness -/

/-- Weak Pareto optimality for proposers in `IncompleteInstance m n` (cf. [Roth1982]): if
`m ≥ 1`, no receiver-individually-rational partial matching makes every proposer strictly better
off than `deferredAcceptance`. -/
theorem not_forall_propRank_lt_deferredAcceptance [NeZero m] {μ : PartialMatching m n}
    (hrecIR : ∀ p r, μ p = some r → p ∈ I.recvPref r) :
    ¬ ∀ p, I.propRank p (μ p) < I.propRank p (I.deferredAcceptance p) := by
  intro h
  obtain ⟨x, -, -, -, -, hx, -⟩ := I.exists_isBlockingPair_of_lt hrecIR (h 0)
  exact absurd (h x) (not_lt_of_ge hx)

/-- Coalitional strategy-proofness of `deferredAcceptance` in `IncompleteInstance m n`
(cf. [DubinsFreedman1981], Theorem (17)): if proposers in a nonempty coalition `C` jointly submit
arbitrary lists (including truncations or reorderings), then in **no** matching `μ` stable for the
reported instance `J` can every member of `C` strictly improve over its true `deferredAcceptance`
outcome. -/
theorem not_forall_mem_propRank_lt_of_isStable {J : IncompleteInstance m n} {C : Set (Fin m)}
    (hrecv : J.recvPref = I.recvPref) (hprop : ∀ p ∉ C, J.propPref p = I.propPref p)
    (hC : C.Nonempty) {μ : PartialMatching m n} (hμ : J.IsStable μ) :
    ¬ ∀ p ∈ C, I.propRank p (μ p) < I.propRank p (I.deferredAcceptance p) := by
  intro h
  obtain ⟨p₀, hp₀⟩ := hC
  obtain ⟨x, -, r, -, -, hx, hbx⟩ :=
    I.exists_isBlockingPair_of_lt (fun p r hpr => hrecv ▸ (hμ.1 p r hpr).2) (h p₀ hp₀)
  have hxC : x ∉ C := fun hxC => absurd (h x hxC) (not_lt_of_ge hx)
  exact hμ.2 x r ⟨by simpa only [propRank, hprop x hxC] using hbx.1,
    by simpa only [recvRank, hrecv] using hbx.2⟩

theorem propRank_deferredAcceptance_le_of_isStable_updatePropPref (p : Fin m)
    (l : List (Fin n)) {μ : PartialMatching m n} (hμ : (I.updatePropPref p l).IsStable μ) :
    I.propRank p (I.deferredAcceptance p) ≤ I.propRank p (μ p) :=
  le_of_not_gt fun h =>
    I.not_forall_mem_propRank_lt_of_isStable (J := I.updatePropPref p l) (C := {p}) rfl
      (fun _ hq => Function.update_of_ne hq _ _) ⟨p, rfl⟩ hμ fun _ hq => hq ▸ h

theorem propRank_deferredAcceptance_le_updatePropPref (p : Fin m) (l : List (Fin n)) :
    I.propRank p (I.deferredAcceptance p) ≤
      I.propRank p ((I.updatePropPref p l).deferredAcceptance p) :=
  I.propRank_deferredAcceptance_le_of_isStable_updatePropPref p l
    (isStable_deferredAcceptance _)

/-! ### Comparative statics: adding a receiver (`GaleSotomayor1985`) -/

/-- `I' : IncompleteInstance m (n + 1)` **extends `I : IncompleteInstance m n` by adding a new
receiver** (`Fin.last n`): original receivers keep their exact preference lists, and every
proposer preserves both membership and relative order over the original `n` receivers. -/
structure ExtendsByReceiver (I : IncompleteInstance m n)
    (I' : IncompleteInstance m (n + 1)) : Prop where
  /-- Original receivers keep their exact preference lists. -/
  recvPref_castSucc : ∀ r : Fin n, I'.recvPref r.castSucc = I.recvPref r
  /-- Original receiver acceptability is preserved for every proposer. -/
  mem_propPref_castSucc_iff :
    ∀ (p : Fin m) (r : Fin n), r.castSucc ∈ I'.propPref p ↔ r ∈ I.propPref p
  /-- Relative ranking between original receivers is preserved for every proposer. -/
  propRank_castSucc_lt_iff :
    ∀ (p : Fin m) (r₁ r₂ : Fin n),
      I'.propRank p (some r₁.castSucc) < I'.propRank p (some r₂.castSucc) ↔
        I.propRank p (some r₁) < I.propRank p (some r₂)

namespace ExtendsByReceiver

private def liftMatching (μ : PartialMatching m n) : PartialMatching m (n + 1) :=
  PartialMatching.ofInjOn (fun p => (μ p).map Fin.castSucc) fun p q r hp hq => by
    cases hμp : μ p with
    | none => simp [hμp] at hp
    | some rp =>
      cases hμq : μ q with
      | none => simp [hμq] at hq
      | some rq =>
        simp only [hμp, hμq, Option.map_some, Option.some.injEq] at hp hq
        have heq : rp = rq := Fin.castSucc_injective _ (hp.trans hq.symm)
        exact μ.inj hμp (heq ▸ hμq)

private theorem liftMatching_symm_castSucc (μ : PartialMatching m n) (r : Fin n) :
    (liftMatching μ).symm r.castSucc = μ.symm r :=
  Option.ext fun p => by
    rw [(liftMatching μ).eq_some_iff, μ.eq_some_iff]
    dsimp only [liftMatching]
    rw [PartialMatching.ofInjOn_apply]
    cases μ p <;> simp [(Fin.castSucc_injective n).eq_iff]

private def restrictMatching (μ' : PartialMatching m (n + 1)) : PartialMatching m n :=
  PartialMatching.ofInjOn
    (fun p => match μ' p with
      | some r => if h : r.val < n then some ⟨r.val, h⟩ else none
      | none => none)
    fun p q r hp hq => by
      cases hμp : μ' p with
      | none => simp [hμp] at hp
      | some rp =>
        cases hμq : μ' q with
        | none => simp [hμq] at hq
        | some rq =>
          simp only [hμp, hμq] at hp hq
          split_ifs at hp with h1
          split_ifs at hq with h2
          have hrp : rp = r.castSucc :=
            Fin.ext (congrArg Fin.val (Option.some_injective (Fin n) hp) : rp.val = r.val)
          have hrq : rq = r.castSucc :=
            Fin.ext (congrArg Fin.val (Option.some_injective (Fin n) hq) : rq.val = r.val)
          exact μ'.inj (hrp ▸ hμp) (hrq ▸ hμq)

private theorem restrictMatching_symm (μ' : PartialMatching m (n + 1)) (r : Fin n) :
    (restrictMatching μ').symm r = μ'.symm r.castSucc :=
  Option.ext fun p => by
    rw [(restrictMatching μ').eq_some_iff, μ'.eq_some_iff]
    dsimp only [restrictMatching]
    rw [PartialMatching.ofInjOn_apply]
    cases μ' p with
    | none => simp
    | some r' =>
      dsimp only
      split_ifs with hr'
      · simp [Fin.ext_iff]
      · simp only [false_iff, Option.some.injEq, Fin.ext_iff, Fin.val_castSucc]
        omega

private theorem propRank_lt_of_castSucc {I : IncompleteInstance m n}
    {I' : IncompleteInstance m (n + 1)} (hE : ExtendsByReceiver I I')
    {p : Fin m} {r : Fin n} {o : Option (Fin n)}
    (h : I'.propRank p (some r.castSucc) < I'.propRank p (o.map Fin.castSucc)) :
    I.propRank p (some r) < I.propRank p o := by
  cases o with
  | none =>
    exact (I.propRank_some_lt_none_iff p r).2
      ((hE.mem_propPref_castSucc_iff p r).1 ((I'.propRank_some_lt_none_iff p r.castSucc).1 h))
  | some s => exact (hE.propRank_castSucc_lt_iff p r s).1 h

private theorem recvRank_castSucc {I : IncompleteInstance m n}
    {I' : IncompleteInstance m (n + 1)} (hE : ExtendsByReceiver I I') (r : Fin n)
    (o : Option (Fin m)) : I'.recvRank r.castSucc o = I.recvRank r o := by
  cases o <;> simp [recvRank, hE.recvPref_castSucc r]

/-- **Gale–Sotomayor comparative statics (proposer side, proposer-DA)** ([GaleSotomayor1985]):
adding a receiver makes every proposer weakly better off under `deferredAcceptance`. -/
theorem deferredAcceptance_propRank_le {I : IncompleteInstance m n}
    {I' : IncompleteInstance m (n + 1)} (hE : ExtendsByReceiver I I') (p : Fin m) :
    I'.propRank p (I'.deferredAcceptance p) ≤
      I'.propRank p ((I.deferredAcceptance p).map Fin.castSucc) := by
  by_contra! hlt
  let μl := liftMatching I.deferredAcceptance
  have hrecIR : ∀ q r', μl q = some r' → q ∈ I'.recvPref r' := fun q _ hq => by
    obtain ⟨r, h, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact hE.recvPref_castSucc r ▸ (I.isIndividuallyRational_deferredAcceptance q r h).2
  obtain ⟨x, q, _, hμq, -, -, hbp⟩ := I'.exists_isBlockingPair_of_lt (μ := μl) hrecIR hlt
  obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.1 hμq
  refine I.isStable_deferredAcceptance.2 x r ⟨hE.propRank_lt_of_castSucc hbp.1, ?_⟩
  simpa only [μl, liftMatching_symm_castSucc, hE.recvRank_castSucc] using hbp.2

/-- **Gale–Sotomayor comparative statics (receiver side, proposer-DA)** ([GaleSotomayor1985]):
adding a receiver makes every original receiver weakly worse off under `deferredAcceptance`. -/
theorem deferredAcceptance_recvRank_le {I : IncompleteInstance m n}
    {I' : IncompleteInstance m (n + 1)} (hE : ExtendsByReceiver I I') (r : Fin n) :
    I.recvRank r (I.deferredAcceptance.symm r) ≤
      I.recvRank r (I'.deferredAcceptance.symm r.castSucc) := by
  cases h : I'.deferredAcceptance.symm r.castSucc with
  | none => exact I.recvRank_le_recvRank_none r _
  | some p =>
    refine not_lt.1 fun hlt => ?_
    have hD'p : I'.deferredAcceptance p = some r.castSucc := I'.deferredAcceptance.eq_some_iff.1 h
    have hplt : I'.propRank p (some r.castSucc) <
        I'.propRank p ((I.deferredAcceptance p).map Fin.castSucc) :=
      lt_of_le_of_ne (hD'p ▸ hE.deferredAcceptance_propRank_le p) fun heq => by
        obtain ⟨r₀, hDp, hr₀⟩ := Option.map_eq_some_iff.1
          (I'.eq_of_propRank_eq
            (I'.isIndividuallyRational_deferredAcceptance p r.castSucc hD'p).1 heq)
        exact lt_irrefl _ ((I.deferredAcceptance.eq_some_iff.2
          (Fin.castSucc_injective _ hr₀ ▸ hDp)) ▸ hlt)
    exact I.isStable_deferredAcceptance.2 p r ⟨hE.propRank_lt_of_castSucc hplt, hlt⟩

/-- **Gale–Sotomayor comparative statics (receiver side, receiver-DA)** ([GaleSotomayor1985]):
adding a receiver makes every original receiver weakly worse off under
`receiverDeferredAcceptance`. -/
theorem receiverDeferredAcceptance_recvRank_le {I : IncompleteInstance m n}
    {I' : IncompleteInstance m (n + 1)} (hE : ExtendsByReceiver I I') (r : Fin n) :
    I.recvRank r (I.receiverDeferredAcceptance.symm r) ≤
      I.recvRank r (I'.receiverDeferredAcceptance.symm r.castSucc) := by
  refine not_lt.1 fun hlt => ?_
  let νr := restrictMatching I'.receiverDeferredAcceptance
  have hpropIR (q : Fin n) (p : Fin m) (hqp : νr.symm q = some p) : q ∈ I.swap.recvPref p :=
    (hE.mem_propPref_castSucc_iff p q).1 (I'.isStable_receiverDeferredAcceptance.1 p q.castSucc
      (I'.receiverDeferredAcceptance.eq_some_iff.1 (restrictMatching_symm _ q ▸ hqp))).1
  obtain ⟨r_b, q, p, hνq, -, -, hbp⟩ := I.swap.exists_isBlockingPair_of_lt (μ := νr.symm) hpropIR
    ((restrictMatching_symm _ r).symm ▸ hlt)
  have hν'p : I'.receiverDeferredAcceptance p = some q.castSucc :=
    I'.receiverDeferredAcceptance.eq_some_iff.1 (restrictMatching_symm _ q ▸ hνq)
  refine I'.isStable_receiverDeferredAcceptance.2 p r_b.castSucc ⟨?_, ?_⟩
  · rw [hν'p]
    have hq_symm : νr p = some q := (restrictMatching _).eq_some_iff.1 hνq
    exact (hE.propRank_castSucc_lt_iff p r_b q).2 <| by
      simpa only [swap_recvRank, PEquiv.symm_symm, hq_symm] using hbp.2
  · have h1 : I.recvRank r_b (some p) < I.recvRank r_b (νr.symm r_b) := hbp.1
    simpa only [νr, hE.recvRank_castSucc, restrictMatching_symm] using h1

/-- **Gale–Sotomayor comparative statics (proposer side, receiver-DA)** ([GaleSotomayor1985]):
adding a receiver makes every proposer weakly better off under `receiverDeferredAcceptance`. -/
theorem receiverDeferredAcceptance_propRank_le {I : IncompleteInstance m n}
    {I' : IncompleteInstance m (n + 1)} (hE : ExtendsByReceiver I I') (p : Fin m) :
    I'.propRank p (I'.receiverDeferredAcceptance p) ≤
      I'.propRank p ((I.receiverDeferredAcceptance p).map Fin.castSucc) := by
  cases h : I.receiverDeferredAcceptance p with
  | none => exact I'.propRank_le_propRank_none p _
  | some r =>
    refine not_lt.1 fun hlt => ?_
    have hrlt : I.recvRank r (some p) <
        I.recvRank r (I'.receiverDeferredAcceptance.symm r.castSucc) :=
      lt_of_le_of_ne (I.receiverDeferredAcceptance.eq_some_iff.2 h ▸
        hE.receiverDeferredAcceptance_recvRank_le r) fun heq =>
        lt_irrefl _ (I'.receiverDeferredAcceptance.eq_some_iff.1
          (I.eq_of_recvRank_eq (I.isStable_receiverDeferredAcceptance.1 p r h).2 heq) ▸ hlt)
    exact I'.isStable_receiverDeferredAcceptance.2 p r.castSucc
      ⟨hlt, by simpa only [hE.recvRank_castSucc] using hrlt⟩

end ExtendsByReceiver

end IncompleteInstance

/-! ### Direct matching mechanisms with incomplete lists -/

/-- A direct matching mechanism on markets with `m` proposers, `n` receivers, and possibly
incomplete preference lists. -/
abbrev PartialMatchingMechanism (m n : ℕ) := IncompleteInstance m n → PartialMatching m n

namespace PartialMatchingMechanism

variable {m n : ℕ}

/-- A partial matching mechanism is stable when it returns a stable partial matching on every
reported market. -/
@[expose] def IsStable (M : PartialMatchingMechanism m n) : Prop :=
  ∀ I : IncompleteInstance m n, I.IsStable (M I)

/-- A mechanism is strategy-proof for the proposers when no proposer can strictly improve its
outcome (lower its preference score `propScore`) by reporting any preference list `l` (including
truncating acceptable receivers or adding unacceptable ones). Equivalently,
`∀ I p l, ¬ I.PropPrefers p (M (I.updatePropPref p l) p) (M I p)`. Note that `IncompleteInstance`
does not order distinct unacceptable partners: every unacceptable partner scores `length + 1`,
strictly worse than staying unmatched (`length`). -/
@[expose] def IsProposerStrategyProof (M : PartialMatchingMechanism m n) : Prop :=
  ∀ (I : IncompleteInstance m n) (p : Fin m) (l : List (Fin n)),
    I.propScore p (M I p) ≤ I.propScore p (M (I.updatePropPref p l) p)

/-- A mechanism is strategy-proof for the receivers when no receiver can strictly improve its
outcome (lower its preference score `recvScore`) by misreporting its preference list. Equivalently,
`∀ I r l, ¬ I.RecvPrefers r ((M (I.updateRecvPref r l)).symm r) ((M I).symm r)`. Note that
`IncompleteInstance` does not order distinct unacceptable partners: every unacceptable partner
scores `length + 1`, strictly worse than staying unmatched (`length`). -/
@[expose] def IsReceiverStrategyProof (M : PartialMatchingMechanism m n) : Prop :=
  ∀ (I : IncompleteInstance m n) (r : Fin n) (l : List (Fin m)),
    I.recvScore r ((M I).symm r) ≤ I.recvScore r ((M (I.updateRecvPref r l)).symm r)

/-- Proposer-proposing deferred acceptance is a stable partial matching mechanism. -/
theorem isStable_deferredAcceptance :
    IsStable (IncompleteInstance.deferredAcceptance (m := m) (n := n)) :=
  fun I => I.isStable_deferredAcceptance

/-- Receiver-proposing deferred acceptance is a stable partial matching mechanism. -/
theorem isStable_receiverDeferredAcceptance :
    IsStable (IncompleteInstance.receiverDeferredAcceptance (m := m) (n := n)) :=
  fun I => I.isStable_receiverDeferredAcceptance

/-- For an individually rational mechanism, proposer strategy-proofness is equivalent to the
`propRank` inequality. -/
theorem isProposerStrategyProof_iff_propRank_of_isIndividuallyRational
    {M : PartialMatchingMechanism m n}
    (hir : ∀ I : IncompleteInstance m n, I.IsIndividuallyRational (M I)) :
    M.IsProposerStrategyProof ↔
      ∀ (I : IncompleteInstance m n) (p : Fin m) (l : List (Fin n)),
        I.propRank p (M I p) ≤ I.propRank p (M (I.updatePropPref p l) p) :=
  forall₃_congr fun I p _ =>
    I.propScore_le_iff_propRank_le_of_acceptable (fun r hr => (hir I p r hr).1) _

/-- For an individually rational mechanism, receiver strategy-proofness is equivalent to the
`recvRank` inequality. -/
theorem isReceiverStrategyProof_iff_recvRank_of_isIndividuallyRational
    {M : PartialMatchingMechanism m n}
    (hir : ∀ I : IncompleteInstance m n, I.IsIndividuallyRational (M I)) :
    M.IsReceiverStrategyProof ↔
      ∀ (I : IncompleteInstance m n) (r : Fin n) (l : List (Fin m)),
        I.recvRank r ((M I).symm r) ≤ I.recvRank r ((M (I.updateRecvPref r l)).symm r) :=
  forall₃_congr fun I r _ =>
    I.recvScore_le_iff_recvRank_le_of_acceptable
      (fun p hp => (hir I p r ((M I).eq_some_iff.1 hp)).2) _

/-- In the `IncompleteInstance m n` model, proposer-proposing deferred acceptance is strategy-proof
for proposers under `propScore` with respect to arbitrary reported preference lists
`l : List (Fin n)` (including truncations and lists with duplicates; cf. [DubinsFreedman1981],
Theorem (9), and [Roth1982], Theorem 5, for classical strategy-proofness results in two-sided
matching). -/
theorem isProposerStrategyProof_deferredAcceptance :
    IsProposerStrategyProof (IncompleteInstance.deferredAcceptance (m := m) (n := n)) :=
  (isProposerStrategyProof_iff_propRank_of_isIndividuallyRational
    fun I => I.isStable_deferredAcceptance.1).2 fun I p l =>
    I.propRank_deferredAcceptance_le_updatePropPref p l

/-- In the `IncompleteInstance m n` model, receiver-proposing deferred acceptance is strategy-proof
for receivers under `recvScore` with respect to arbitrary reported preference lists
`l : List (Fin m)` (by role-swap duality from `isProposerStrategyProof_deferredAcceptance`). -/
theorem isReceiverStrategyProof_receiverDeferredAcceptance :
    IsReceiverStrategyProof (IncompleteInstance.receiverDeferredAcceptance (m := m) (n := n)) :=
  (isReceiverStrategyProof_iff_recvRank_of_isIndividuallyRational
    fun I => I.isStable_receiverDeferredAcceptance.1).2 fun I r l =>
    I.swap.propRank_deferredAcceptance_le_updatePropPref r l

/-! ### Impossibility of two-sided strategy-proofness for `2 ≤ m ∧ 2 ≤ n` -/

/-- Embedded `2 × 2` symmetric-cycle market with `m - 2` empty-list dummy proposers and `n - 2`
empty-list dummy receivers (`2 ≤ m, 2 ≤ n`). Truncating a list to a single agent turns either of
its two stable matchings into the unique stable matching of the truncated market. -/
@[expose] def truncationWitness (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IncompleteInstance m n where
  propPref p :=
    if p.val = 0 then [⟨0, by omega⟩, ⟨1, by omega⟩]
    else if p.val = 1 then [⟨1, by omega⟩, ⟨0, by omega⟩]
    else []
  recvPref r :=
    if r.val = 0 then [⟨1, by omega⟩, ⟨0, by omega⟩]
    else if r.val = 1 then [⟨0, by omega⟩, ⟨1, by omega⟩]
    else []

private theorem ne_none_of_two_by_two_cycle {m n : ℕ} {K : IncompleteInstance m n}
    {μ : PartialMatching m n} (hK : K.IsStable μ) {p0 p1 : Fin m} {r0 r1 : Fin n}
    (hrne : r0 ≠ r1) (hp0 : r0 ∈ K.propPref p0) (hp1 : K.propPref p1 = [r1, r0])
    (hr0 : K.recvPref r0 = [p1, p0]) (hr1 : K.recvPref r1 = [p0, p1]) :
    μ p0 ≠ none := by
  intro h0
  cases hsym0 : μ.symm r0 with
  | none =>
    exact hK.2 p0 r0 ⟨h0 ▸ (K.propRank_some_lt_none_iff p0 r0).2 hp0,
      hsym0 ▸ (K.recvRank_some_lt_none_iff r0 p0).2 (by simp [hr0])⟩
  | some q =>
    rcases (by simpa [hr0] using (hK.1 q r0 (μ.eq_some_iff.1 hsym0)).2 : q = p1 ∨ q = p0) with
      hqp1 | hqp0
    · have hp1_eq : μ p1 = some r0 := hqp1 ▸ μ.eq_some_iff.1 hsym0
      have hsym1 : μ.symm r1 = none := by
        cases hr1_eq : μ.symm r1 with
        | none => rfl
        | some x =>
          rcases (by simpa [hr1] using (hK.1 x r1 (μ.eq_some_iff.1 hr1_eq)).2 :
              x = p0 ∨ x = p1) with hxp0 | hxp1
          · exact absurd (h0 ▸ hxp0 ▸ μ.eq_some_iff.1 hr1_eq) (by simp)
          · exact absurd (Option.some.inj (hp1_eq ▸ hxp1 ▸ μ.eq_some_iff.1 hr1_eq)) hrne
      exact hK.2 p1 r1 ⟨by simp [IncompleteInstance.propRank, hp1_eq, hp1, hrne.symm],
        hsym1 ▸ (K.recvRank_some_lt_none_iff r1 p1).2 (by simp [hr1])⟩
    · exact absurd (h0 ▸ hqp0 ▸ μ.eq_some_iff.1 hsym0) (by simp)

/-- In the `IncompleteInstance m n` model (where arbitrary reported lists, including truncations,
are permitted and strategy-proofness is measured by `propScore` / `recvScore`), no stable
`PartialMatchingMechanism m n` is strategy-proof for both proposers and receivers whenever
`2 ≤ m` and `2 ≤ n` (compare with the `n ≥ 3` threshold for complete lists in
`RothImpossibility.lean`; cf. [Roth1982], Theorem 3, for the classical impossibility of a mutually
strategy-proof stable mechanism). -/
theorem not_isStable_and_strategyProof {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (M : PartialMatchingMechanism m n) :
    ¬ (M.IsStable ∧ M.IsProposerStrategyProof ∧ M.IsReceiverStrategyProof) := by
  rintro ⟨hs, hp, hr⟩
  have hp' := (isProposerStrategyProof_iff_propRank_of_isIndividuallyRational
    fun K => (hs K).1).1 hp
  have hr' := (isReceiverStrategyProof_iff_recvRank_of_isIndividuallyRational
    fun K => (hs K).1).1 hr
  let p0 : Fin m := ⟨0, by omega⟩
  let p1 : Fin m := ⟨1, by omega⟩
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, by omega⟩
  have hpne : p0 ≠ p1 := by simp [p0, p1]
  have hrne : r0 ≠ r1 := by simp [r0, r1]
  let I := truncationWitness m n hm hn
  have hp0 : I.propPref p0 = [r0, r1] := by simp [I, truncationWitness, p0, r0, r1]
  have hp1 : I.propPref p1 = [r1, r0] := by simp [I, truncationWitness, p1, r0, r1]
  have hr0 : I.recvPref r0 = [p1, p0] := by simp [I, truncationWitness, p0, p1, r0]
  have hr1 : I.recvPref r1 = [p0, p1] := by simp [I, truncationWitness, p0, p1, r1]
  obtain ⟨r_init, h0_init⟩ := Option.ne_none_iff_exists'.1
    (ne_none_of_two_by_two_cycle (hs I) hrne (by simp [hp0]) hp1 hr0 hr1)
  rcases (by simpa [hp0] using ((hs I).1 p0 r_init h0_init).1 : r_init = r0 ∨ r_init = r1) with
    rfl | rfl
  · let J := I.updateRecvPref r0 [p1]
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
      (ne_none_of_two_by_two_cycle ((J.isStable_swap_iff (M J)).2 (hs J)) hpne.symm
        (by simp [J, IncompleteInstance.updateRecvPref, IncompleteInstance.swap])
        (by simp [J, IncompleteInstance.updateRecvPref, IncompleteInstance.swap, hrne.symm, hr1])
        hp1 hp0)
    have hxp1 : x = p1 := by
      simpa [J, IncompleteInstance.updateRecvPref] using ((hs J).1 x r0 ((M J).eq_some_iff.1 hx)).2
    have hsp := hr' I r0 [p1]
    rw [(M I).eq_some_iff.2 h0_init, show (M J).symm r0 = some p1 from hxp1 ▸ hx] at hsp
    exact not_le_of_gt
      (by simp [hr0, hpne.symm] : I.recvRank r0 (some p1) < I.recvRank r0 (some p0)) hsp
  · let J := I.updatePropPref p0 [r0]
    obtain ⟨s, hs_eq⟩ := Option.ne_none_iff_exists'.1
      (ne_none_of_two_by_two_cycle (hs J) hrne
        (by simp [J, IncompleteInstance.updatePropPref])
        (by simp [J, IncompleteInstance.updatePropPref, hpne.symm, hp1]) hr0 hr1)
    have hsr0 : s = r0 := by
      simpa [J, IncompleteInstance.updatePropPref] using ((hs J).1 p0 s hs_eq).1
    have hsp := hp' I p0 [r0]
    rw [h0_init, show M J p0 = some r0 from hsr0 ▸ hs_eq] at hsp
    exact not_le_of_gt (by simp [hp0, hrne] : I.propRank p0 (some r0) < I.propRank p0 (some r1)) hsp

/-- Sharp positive converse for incomplete lists: when `m ≤ 1` or `n ≤ 1`, proposer-proposing
deferred acceptance is **also** strategy-proof for the receivers. -/
theorem isReceiverStrategyProof_deferredAcceptance_of_le_one {m n : ℕ} (h : m ≤ 1 ∨ n ≤ 1) :
    IsReceiverStrategyProof (IncompleteInstance.deferredAcceptance (m := m) (n := n)) := by
  have huniq_n1 {k : ℕ} (K : IncompleteInstance k 1) {μ ν : PartialMatching k 1}
      (hμ : K.IsStable μ) (hν : K.IsStable ν) : μ = ν := by
    have hle {α β : PartialMatching k 1} (hα : K.IsStable α) (hβ : K.IsStable β) :
        K.recvRank 0 (α.symm 0) ≤ K.recvRank 0 (β.symm 0) := by
      refine not_lt.1 fun hlt => ?_
      cases hβ0 : β.symm 0 with
      | none => exact not_lt.2 (K.recvRank_le_recvRank_none 0 _) (hβ0 ▸ hlt)
      | some q =>
        have hαq : α q = none := by
          cases hαq' : α q with
          | none => rfl
          | some s =>
            obtain rfl := Subsingleton.elim s 0
            exact absurd (hβ0 ▸ (α.eq_some_iff.2 hαq' ▸ hlt)) (lt_irrefl _)
        exact hα.2 q 0 ⟨hαq ▸ (K.propRank_some_lt_none_iff q 0).2
            (hβ.1 q 0 (β.eq_some_iff.1 hβ0)).1, hβ0 ▸ hlt⟩
    have hsym : μ.symm 0 = ν.symm 0 := by
      have heq := le_antisymm (hle hμ hν) (hle hν hμ)
      cases hμ0 : μ.symm 0 with
      | some q =>
        exact (K.eq_of_recvRank_eq (hμ.1 q 0 (μ.eq_some_iff.1 hμ0)).2 (hμ0 ▸ heq)).symm
      | none =>
        cases hν0 : ν.symm 0 with
        | none => rfl
        | some q =>
          exact (K.eq_of_recvRank_eq (hν.1 q 0 (ν.eq_some_iff.1 hν0)).2 (hμ0 ▸ hν0 ▸ heq.symm))
    ext p r
    obtain rfl := Subsingleton.elim r 0
    rw [← μ.eq_some_iff, ← ν.eq_some_iff, hsym]
  have hda_eq (K : IncompleteInstance m n) :
      K.deferredAcceptance = K.receiverDeferredAcceptance := by
    rcases h with hm | hn
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · exact PEquiv.ext fun p => p.elim0
      · exact PEquiv.symm_injective <| huniq_n1 K.swap
          ((K.isStable_swap_iff _).2 K.isStable_deferredAcceptance)
          ((K.isStable_swap_iff _).2 K.isStable_receiverDeferredAcceptance)
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · exact PEquiv.ext fun _ => Option.ext fun r => r.elim0
      · exact huniq_n1 K K.isStable_deferredAcceptance K.isStable_receiverDeferredAcceptance
  intro I r l
  rw [hda_eq I, hda_eq (I.updateRecvPref r l)]
  exact isReceiverStrategyProof_receiverDeferredAcceptance I r l

end PartialMatchingMechanism

end Cslib.Algorithms.Lean.StableMatching
