/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Extensive.SequenceForm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Alternating delayed-information binary trees and doubly-exponential reduced strategies

This module formalizes the family of depth-`L` alternating delayed-information binary extensive
games ([vonStengel2007], Exercise 3.12, p. 78; after von Stengel, van den Elzen, and Talman 2002):

* Two players (`false` at even depths `0, 2, …`, `true` at odd depths `1, 3, …`) alternate binary
  moves down a complete binary tree of depth `L` (`2^L` terminal leaves,
  `delayedInfoTree_card_terminal`).
* At depth `d < L`, the moving player observes all `d - 1` moves prior to the opponent's immediately
  preceding move (`DelayedInfoSet L i`). Both players have perfect recall
  (`delayedInfoTree_perfectRecall`), and every information set occurs
  (`delayedInfoTree_occursInfoSet`).
* The sequence form has **linear** size in the number of leaves: for `L ≥ 1`, the two players have
  `Fintype.card (SeqVar T false) + Fintype.card (SeqVar T true) = 2^L + 2` sequences in total
  (`delayedInfoTree_card_seqVar_add`).
* In contrast, the number of **reduced strategies** (`ExtensiveTree.ReducedStrategy`, equivalence
  classes of pure strategies under `ExtensiveTree.ReducedEquiv`) is **doubly exponential in `L`**
  (exponential in `√(2^L)`):
  * Player `false` (first mover): `1` for `L = 0`, and `2 ^ (2 ^ ((L - 1) / 2))` for `L ≥ 1`
    (`delayedInfoTree_card_reducedStrategy_false`).
  * Player `true` (second mover): `2 ^ (2 ^ (L / 2) - 1)` for all `L`
    (`delayedInfoTree_card_reducedStrategy_true`).

## Main definitions

* `Cslib.GameTheory.Extensive.ExtensiveTree.reducedSetoid`,
  `Cslib.GameTheory.Extensive.ExtensiveTree.ReducedStrategy`: quotient of pure strategies by
  reduced strategic-form equivalence `ExtensiveTree.ReducedEquiv` ([vonStengel2007], §3.9).
* `Cslib.GameTheory.Extensive.DelayedInfoSet`, `Cslib.GameTheory.Extensive.DelayedAct`,
  `Cslib.GameTheory.Extensive.delayedInfoTree`: depth-`L` alternating delayed-information binary
  extensive game ([vonStengel2007], Exercise 3.12, p. 78).

## Main results

* `Cslib.GameTheory.Extensive.delayedInfoTree_card_terminal`: `delayedInfoTree L payoff` has `2^L`
  terminal leaves.
* `Cslib.GameTheory.Extensive.delayedInfoTree_perfectRecall`: both players have perfect recall.
* `Cslib.GameTheory.Extensive.delayedInfoTree_card_seqVar_add`: total sequence-form size is
  `2^L + 2` for `L ≥ 1` (linear in the tree size).
* `Cslib.GameTheory.Extensive.delayedInfoTree_card_reducedStrategy_false`,
  `Cslib.GameTheory.Extensive.delayedInfoTree_card_reducedStrategy_true`: **Exercise 3.12**
  ([vonStengel2007], p. 78) — exact doubly-exponential reduced-strategy counts for both players.

## References

* [B. von Stengel, *Equilibrium Computation for Two-Player Games in Strategic and Extensive
  Form*][vonStengel2007], Sections 3.9–3.10 (pp. 69–72) and Exercise 3.12 (p. 78).
-/

public section

namespace Cslib.GameTheory.Extensive

open Finset

universe u v

section ReducedStrategyQuotient

variable {ι : Type u} {H : ι → Type v} {Act : ∀ i, H i → Type}

/-- Setoid of pure strategies of player `i` under reduced strategic-form equivalence
`T.ReducedEquiv i` ([vonStengel2007], Section 3.9). -/
@[expose] def ExtensiveTree.reducedSetoid [DecidableEq ι]
    (T : ExtensiveTree ι H Act) (i : ι) : Setoid (PureStrategy H Act i) where
  r := T.ReducedEquiv i
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- **Reduced pure strategies** of player `i` in `T` ([vonStengel2007], Section 3.9): equivalence
classes of pure strategies under `T.ReducedEquiv i`. -/
abbrev ExtensiveTree.ReducedStrategy [DecidableEq ι]
    (T : ExtensiveTree ι H Act) (i : ι) : Type v :=
  Quotient (T.reducedSetoid i)

/-- Canonical bijection between reduced pure strategies of player `i` and pure realization plans
`Set.range (T.pureToRealizationPlan i)` ([vonStengel2007], §§3.9–3.10). -/
noncomputable def ExtensiveTree.reducedStrategyEquivRange [DecidableEq ι]
    (T : ExtensiveTree ι H Act) (i : ι) :
    T.ReducedStrategy i ≃ Set.range (T.pureToRealizationPlan i) :=
  Equiv.ofBijective
    (Quotient.lift (fun s => ⟨T.pureToRealizationPlan i s, ⟨s, rfl⟩⟩) fun _ _ h => Subtype.ext h)
    ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂ (fun _ _ h' =>
        Quotient.sound (congrArg Subtype.val h')) h,
      fun ⟨_, s, hs⟩ => ⟨Quotient.mk _ s, Subtype.ext hs⟩⟩

open Classical in
noncomputable instance ExtensiveTree.ReducedStrategy.instFintype [DecidableEq ι] {i : ι}
    [Fintype (H i)] [∀ h, Fintype (Act i h)] (T : ExtensiveTree ι H Act) :
    Fintype (T.ReducedStrategy i) :=
  let _ : DecidableRel (T.reducedSetoid i).r := fun _ _ => Classical.dec _
  Quotient.fintype (T.reducedSetoid i)

end ReducedStrategyQuotient

section DelayedInfoTree

private theorem mod_two_eq_of_decide {a b : ℕ}
    (h : decide (a % 2 = 1) = decide (b % 2 = 1)) : a % 2 = b % 2 := by
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1
  · omega
  · simp [ha, hb] at h
  · simp [ha, hb] at h
  · omega

private theorem mod_two_eq_one_of_decide_true {a : ℕ} (h : decide (a % 2 = 1) = true) :
    a % 2 = 1 :=
  of_decide_eq_true h

private theorem mod_two_eq_zero_of_decide_false {a : ℕ} (h : decide (a % 2 = 1) = false) :
    a % 2 = 0 := by
  have := of_decide_eq_false h
  omega

private theorem fin_pi_apply_eq {m : ℕ} (f : ∀ j : Fin m, (Fin j.val → Bool) → Bool)
    {j₁ j₂ : Fin m} (hj : j₁ = j₂) {v₁ : Fin j₁.val → Bool} {v₂ : Fin j₂.val → Bool}
    (hv : ∀ t : Fin j₁.val, v₁ t = v₂ ⟨t.val, hj ▸ t.isLt⟩) :
    f j₁ v₁ = f j₂ v₂ := by
  subst hj
  congr 1
  funext t
  exact hv t

/-- Information sets of player `i` in the depth-`L` alternating delayed-information binary game
([vonStengel2007], Exercise 3.12, p. 78): a decision depth `depth < L` belonging to player `i`
(`decide (depth % 2 = 1) = i`) together with the visible prefix of the first `depth - 1` moves
(all past moves except the opponent's immediately preceding move). -/
structure DelayedInfoSet (L : ℕ) (i : Bool) where
  /-- Decision depth in `{0, …, L - 1}`. -/
  depth : ℕ
  /-- Bound `depth < L`. -/
  depth_lt : depth < L
  /-- Parity witness: player `false` acts at even depths, player `true` at odd depths. -/
  turn : decide (depth % 2 = 1) = i
  /-- Visible history of all past moves strictly before depth `depth - 1`. -/
  visible : Fin (depth - 1) → Bool

/-- Extensionality helper for `DelayedInfoSet` avoiding dependent `HEq` projections. -/
private theorem DelayedInfoSet.mk_eq_mk {L : ℕ} {i : Bool}
    {d₁ d₂ : ℕ} {hd₁ : d₁ < L} {hd₂ : d₂ < L}
    {t₁ : decide (d₁ % 2 = 1) = i} {t₂ : decide (d₂ % 2 = 1) = i}
    {v₁ : Fin (d₁ - 1) → Bool} {v₂ : Fin (d₂ - 1) → Bool}
    (hd : d₁ = d₂)
    (hv : ∀ k : Fin (d₁ - 1), v₁ k = v₂ ⟨k.val, hd ▸ k.isLt⟩) :
    (⟨d₁, hd₁, t₁, v₁⟩ : DelayedInfoSet L i) = ⟨d₂, hd₂, t₂, v₂⟩ := by
  subst hd
  congr 1
  funext k
  exact hv k

private theorem DelayedInfoSet.eq_of_fields {L : ℕ} {i : Bool}
    {h₁ h₂ : DelayedInfoSet L i} (hd : h₁.depth = h₂.depth)
    (hv : ∀ k : Fin (h₁.depth - 1), h₁.visible k = h₂.visible ⟨k.val, hd ▸ k.isLt⟩) :
    h₁ = h₂ := by
  rcases h₁ with ⟨d₁, hd₁, t₁, v₁⟩
  rcases h₂ with ⟨d₂, hd₂, t₂, v₂⟩
  exact DelayedInfoSet.mk_eq_mk hd hv

/-- Equivalence decomposing `DelayedInfoSet L i` into depth and visible history. -/
def DelayedInfoSet.equivSigma (L : ℕ) (i : Bool) :
    DelayedInfoSet L i ≃
      Σ d : {d : Fin L // decide (d.val % 2 = 1) = i}, (Fin (d.val.val - 1) → Bool) where
  toFun h := ⟨⟨⟨h.depth, h.depth_lt⟩, h.turn⟩, h.visible⟩
  invFun p := ⟨p.fst.val.val, p.fst.val.isLt, p.fst.property, p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance DelayedInfoSet.instDecidableEq (L : ℕ) (i : Bool) : DecidableEq (DelayedInfoSet L i) :=
  (DelayedInfoSet.equivSigma L i).decidableEq

instance DelayedInfoSet.instFintype (L : ℕ) (i : Bool) : Fintype (DelayedInfoSet L i) :=
  Fintype.ofEquiv _ (DelayedInfoSet.equivSigma L i).symm

/-- Binary actions (`Bool`) at every information set of the delayed-information tree. -/
abbrev DelayedAct (L : ℕ) : ∀ i : Bool, DelayedInfoSet L i → Type := fun _ _ => Bool

/-- Append a Boolean move `a` to a history prefix `hist : Fin d → Bool`. -/
private def snocBool {d : ℕ} (hist : Fin d → Bool) (a : Bool) : Fin (d + 1) → Bool :=
  fun k => if hk : k.val < d then hist ⟨k.val, hk⟩ else a

private theorem snocBool_lt {d : ℕ} (hist : Fin d → Bool) (a : Bool) (k : Fin (d + 1))
    (hk : k.val < d) : snocBool hist a k = hist ⟨k.val, hk⟩ := by
  simp [snocBool, hk]

private theorem snocBool_last {d : ℕ} (hist : Fin d → Bool) (a : Bool) :
    snocBool hist a ⟨d, Nat.lt_succ_self d⟩ = a := by
  simp [snocBool]

/-- Subtree of the depth-`L` alternating delayed-information binary game after history `hist`. -/
private def delayedInfoSubtree (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ) :
    (d : ℕ) → (hd : d ≤ L) → (Fin d → Bool) →
    ExtensiveTree Bool (DelayedInfoSet L) (DelayedAct L)
  | d, hd, hist =>
      if hlt : d < L then
        let h : DelayedInfoSet L (decide (d % 2 = 1)) :=
          ⟨d, hlt, rfl, fun k => hist ⟨k.val, by have := k.isLt; omega⟩⟩
        .decision (decide (d % 2 = 1)) h fun a =>
          delayedInfoSubtree L payoff (d + 1) hlt (snocBool hist a)
      else
        .leaf (payoff (fun k => hist ⟨k.val, by have := k.isLt; omega⟩))
termination_by d _ _ => L - d

private theorem delayedInfoSubtree_of_lt (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ)
    {d : ℕ} (hlt : d < L) (hist : Fin d → Bool) :
    delayedInfoSubtree L payoff d hlt.le hist =
      .decision (decide (d % 2 = 1))
        ⟨d, hlt, rfl, fun k => hist ⟨k.val, by have := k.isLt; omega⟩⟩
        (fun a => delayedInfoSubtree L payoff (d + 1) hlt (snocBool hist a)) := by
  rw [delayedInfoSubtree]
  simp [hlt]

private theorem delayedInfoSubtree_of_eq (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ)
    (hist : Fin L → Bool) :
    delayedInfoSubtree L payoff L le_rfl hist = .leaf (payoff hist) := by
  rw [delayedInfoSubtree]
  simp

/-- **Depth-`L` alternating delayed-information binary extensive game**
([vonStengel2007], Exercise 3.12, p. 78): complete binary tree of depth `L` (`2^L` leaves) in
which player `false` moves at even depths and player `true` moves at odd depths, each observing all
past moves except the opponent's immediately preceding move. -/
def delayedInfoTree (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ) :
    ExtensiveTree Bool (DelayedInfoSet L) (DelayedAct L) :=
  delayedInfoSubtree L payoff 0 (Nat.zero_le L) Fin.elim0

/-! ### Terminal leaves, occurring information sets, and perfect recall -/

private theorem card_terminal_delayedInfoSubtree (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ) :
    ∀ (r : ℕ) (d : ℕ) (hdr : d + r = L) (hist : Fin d → Bool),
      Fintype.card (Terminal (delayedInfoSubtree L payoff d (by omega) hist)) = 2 ^ r
  | 0, d, hdr, hist => by
      have hdL : d = L := by omega
      subst hdL
      have htree : delayedInfoSubtree d payoff d le_rfl hist = .leaf (payoff hist) :=
        delayedInfoSubtree_of_eq d payoff hist
      let e : Terminal (delayedInfoSubtree d payoff d le_rfl hist) ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => htree ▸ Terminal.leaf
          left_inv := fun z => by
            generalize hT : delayedInfoSubtree d payoff d le_rfl hist = T at z htree
            subst htree
            cases z
            rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]
      simp
  | r + 1, d, hdr, hist => by
      have hlt : d < L := by omega
      have htree : delayedInfoSubtree L payoff d (by omega) hist =
          .decision (decide (d % 2 = 1))
            ⟨d, hlt, rfl, fun k => hist ⟨k.val, by have := k.isLt; omega⟩⟩
            (fun a => delayedInfoSubtree L payoff (d + 1) hlt (snocBool hist a)) :=
        delayedInfoSubtree_of_lt L payoff hlt hist
      let e : Terminal (delayedInfoSubtree L payoff d (by omega) hist) ≃
          Σ a : Bool, Terminal (delayedInfoSubtree L payoff (d + 1) hlt (snocBool hist a)) :=
        { toFun := fun z => match htree ▸ z with | .decision a sub => ⟨a, sub⟩
          invFun := fun p => htree ▸ Terminal.decision p.fst p.snd
          left_inv := fun z => by
            generalize hT : delayedInfoSubtree L payoff d (by omega) hist = T at z htree
            subst htree
            cases z
            rfl
          right_inv := fun ⟨a, sub⟩ => by
            generalize hT : delayedInfoSubtree L payoff d (by omega) hist = T at htree
            subst htree
            rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      have hih : ∀ a : Bool,
          Fintype.card (Terminal (delayedInfoSubtree L payoff (d + 1) hlt (snocBool hist a))) =
            2 ^ r := fun a => card_terminal_delayedInfoSubtree L payoff r (d + 1) (by omega) _
      simp_rw [hih]
      simp only [Fintype.sum_bool, pow_succ]
      ring

/-- `delayedInfoTree L payoff` has exactly `2^L` terminal leaves
([vonStengel2007], Exercise 3.12, p. 78). -/
theorem delayedInfoTree_card_terminal (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ) :
    Fintype.card (Terminal (delayedInfoTree L payoff)) = 2 ^ L := by
  exact card_terminal_delayedInfoSubtree L payoff L 0 (by omega) Fin.elim0

/-- The unique player-`i` sequence strictly preceding any decision node in information set `h`
from depth `d` onward, computed solely from `h.visible`. -/
private def delayedInfoExpectedSeq (L : ℕ) (i : Bool) (h : DelayedInfoSet L i) :
    ℕ → Seq (DelayedInfoSet L) (DelayedAct L) i
  | d =>
      if hd : d < h.depth then
        if hr : decide (d % 2 = 1) = i then
          have hlt2 : d + 2 ≤ h.depth := by
            have hp := mod_two_eq_of_decide (hr.trans h.turn.symm)
            omega
          let h_d : DelayedInfoSet L i :=
            ⟨d, by have := h.depth_lt; omega, hr,
              fun k => h.visible ⟨k.val, by have := k.isLt; omega⟩⟩
          ⟨h_d, h.visible ⟨d, by omega⟩⟩ :: delayedInfoExpectedSeq L i h (d + 1)
        else
          delayedInfoExpectedSeq L i h (d + 1)
      else
        []
termination_by d => h.depth - d

private theorem delayedInfoExpectedSeq_ge (L : ℕ) (i : Bool) (h : DelayedInfoSet L i)
    {d : ℕ} (hd : h.depth ≤ d) :
    delayedInfoExpectedSeq L i h d = [] := by
  rw [delayedInfoExpectedSeq]
  have hnot : ¬ d < h.depth := by omega
  simp [hnot]

private theorem delayedInfoSubtree_node_spec (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ) :
    ∀ (r : ℕ) (d : ℕ) (hdr : d + r = L) (hist : Fin d → Bool)
      {i : Bool} {h : DelayedInfoSet L i}
      (v : Node (delayedInfoSubtree L payoff d (by omega) hist)),
      v.IsDecisionOf i h →
        d ≤ h.depth ∧
        (∀ (k : Fin (h.depth - 1)) (hk : k.val < d), h.visible k = hist ⟨k.val, hk⟩) ∧
        v.playerSeq i = delayedInfoExpectedSeq L i h d
  | 0, d, hdr, hist, i, h, v, hv => by
      have hdL : d = L := by omega
      subst hdL
      have htree : delayedInfoSubtree d payoff d le_rfl hist = .leaf (payoff hist) :=
        delayedInfoSubtree_of_eq d payoff hist
      generalize hT : delayedInfoSubtree d payoff d le_rfl hist = T at v hv htree
      subst htree
      cases v
      exact False.elim hv
  | r + 1, d, hdr, hist, i, h, v, hv => by
      have hlt : d < L := by omega
      have htree : delayedInfoSubtree L payoff d (by omega) hist =
          .decision (decide (d % 2 = 1))
            ⟨d, hlt, rfl, fun k => hist ⟨k.val, by have := k.isLt; omega⟩⟩
            (fun a => delayedInfoSubtree L payoff (d + 1) hlt (snocBool hist a)) :=
        delayedInfoSubtree_of_lt L payoff hlt hist
      generalize hT : delayedInfoSubtree L payoff d (by omega) hist = T at v hv htree
      subst htree
      cases v with
      | here =>
        have hi : decide (d % 2 = 1) = i := (Sigma.mk.inj_iff.1 hv).1
        subst hi
        have hh : (⟨d, hlt, rfl, fun k => hist ⟨k.val, by have := k.isLt; omega⟩⟩ :
            DelayedInfoSet L (decide (d % 2 = 1))) = h :=
          eq_of_heq (Sigma.mk.inj_iff.1 hv).2
        subst hh
        refine ⟨le_rfl, fun k _ => rfl, ?_⟩
        rw [Node.playerSeq_here, delayedInfoExpectedSeq_ge L _ _ le_rfl]
      | decision a sub =>
        obtain ⟨hd1, hvis1, hseq1⟩ :=
          delayedInfoSubtree_node_spec L payoff r (d + 1) (by omega) (snocBool hist a) sub hv
        refine ⟨by omega, fun k hk => ?_, ?_⟩
        · have h1 := hvis1 k (by omega)
          rwa [snocBool_lt hist a ⟨k.val, by omega⟩ hk] at h1
        · have hd_lt : d < h.depth := by omega
          rw [delayedInfoExpectedSeq]
          simp only [hd_lt, ↓reduceDIte]
          by_cases hturn : decide (d % 2 = 1) = i
          · subst hturn
            rw [Node.playerSeq_decision_self, hseq1]
            simp only [↓reduceDIte]
            have hlt2 : d + 2 ≤ h.depth := by
              have hp := mod_two_eq_of_decide h.turn.symm
              omega
            have ha_eq : a = h.visible ⟨d, by omega⟩ := by
              have h1 := hvis1 ⟨d, by omega⟩ (Nat.lt_succ_self d)
              rw [snocBool_last] at h1
              exact h1.symm
            have hhd_eq :
                (⟨d, hlt, rfl, fun k => hist ⟨k.val, by have := k.isLt; omega⟩⟩ :
                  DelayedInfoSet L (decide (d % 2 = 1))) =
                ⟨d, by have := h.depth_lt; omega, rfl,
                  fun k => h.visible ⟨k.val, by have := k.isLt; omega⟩⟩ := by
              refine DelayedInfoSet.mk_eq_mk rfl fun k => ?_
              have hklt : k.val < d - 1 := k.isLt
              have h1 := hvis1 ⟨k.val, by omega⟩ (by dsimp only; omega)
              rw [snocBool_lt hist a ⟨k.val, by omega⟩ (by dsimp only; omega)] at h1
              exact h1.symm
            rw [hhd_eq, ha_eq]
          · rw [Node.playerSeq_decision_ne hturn, hseq1]
            simp [hturn]

private theorem exists_node_delayedInfoSubtree (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ) :
    ∀ (r : ℕ) (d : ℕ) (hdr : d + r = L) (hist : Fin d → Bool)
      {i : Bool} (h : DelayedInfoSet L i),
      d ≤ h.depth →
      (∀ (k : Fin (h.depth - 1)) (hk : k.val < d), h.visible k = hist ⟨k.val, hk⟩) →
      ∃ v : Node (delayedInfoSubtree L payoff d (by omega) hist), v.IsDecisionOf i h
  | 0, d, hdr, _, _, h, hd, _ => by
      have := h.depth_lt
      omega
  | r + 1, d, hdr, hist, i, h, hd, hvis => by
      have hlt : d < L := by omega
      have htree : delayedInfoSubtree L payoff d (by omega) hist =
          .decision (decide (d % 2 = 1))
            ⟨d, hlt, rfl, fun k => hist ⟨k.val, by have := k.isLt; omega⟩⟩
            (fun a => delayedInfoSubtree L payoff (d + 1) hlt (snocBool hist a)) :=
        delayedInfoSubtree_of_lt L payoff hlt hist
      by_cases heq : d = h.depth
      · have hturn : decide (d % 2 = 1) = i := by rw [heq]; exact h.turn
        refine ⟨htree ▸ Node.here, ?_⟩
        generalize hT : delayedInfoSubtree L payoff d (by omega) hist = T at htree
        subst htree
        subst hturn
        have hheq : (⟨d, hlt, rfl, fun k => hist ⟨k.val, by have := k.isLt; omega⟩⟩ :
            DelayedInfoSet L (decide (d % 2 = 1))) = h := by
          refine DelayedInfoSet.eq_of_fields heq fun k => ?_
          have hklt : k.val < d - 1 := k.isLt
          exact (hvis ⟨k.val, by omega⟩ (by omega)).symm
        simp [hheq]
      · have hd1 : d + 1 ≤ h.depth := by omega
        let a : Bool := if ha : d < h.depth - 1 then h.visible ⟨d, ha⟩ else false
        have hvis1 : ∀ (k : Fin (h.depth - 1)) (hk : k.val < d + 1),
            h.visible k = snocBool hist a ⟨k.val, hk⟩ := fun k hk => by
          by_cases hkd : k.val < d
          · rw [snocBool_lt hist a ⟨k.val, hk⟩ hkd]
            exact hvis k hkd
          · have hkeq : k.val = d := by omega
            have ha : d < h.depth - 1 := by have := k.isLt; omega
            have hk_eq : (⟨k.val, hk⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hkeq
            rw [hk_eq, snocBool_last]
            simp only [a, ha, ↓reduceDIte]
            congr 1; exact Fin.ext hkeq
        obtain ⟨sub, hsub⟩ := exists_node_delayedInfoSubtree L payoff r (d + 1) (by omega)
          (snocBool hist a) h hd1 hvis1
        refine ⟨htree ▸ Node.decision a sub, ?_⟩
        generalize hT : delayedInfoSubtree L payoff d (by omega) hist = T at htree
        subst htree
        exact hsub

/-- Every information set `h : DelayedInfoSet L i` occurs in `delayedInfoTree L payoff`. -/
theorem delayedInfoTree_occursInfoSet (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ)
    (i : Bool) (h : DelayedInfoSet L i) :
    (delayedInfoTree L payoff).OccursInfoSet i h :=
  exists_node_delayedInfoSubtree L payoff L 0 (by omega) Fin.elim0 h (Nat.zero_le _)
    fun _ hk => False.elim (Nat.not_lt_zero _ hk)

/-- Both players have **perfect recall** in `delayedInfoTree L payoff`
([vonStengel2007], Exercise 3.12, p. 78). -/
theorem delayedInfoTree_perfectRecall (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ) (i : Bool) :
    (delayedInfoTree L payoff).PerfectRecall i := fun h v₁ v₂ hv₁ hv₂ => by
  obtain ⟨_, _, h1⟩ := delayedInfoSubtree_node_spec L payoff L 0 (by omega) Fin.elim0 v₁ hv₁
  obtain ⟨_, _, h2⟩ := delayedInfoSubtree_node_spec L payoff L 0 (by omega) Fin.elim0 v₂ hv₂
  exact h1.trans h2.symm

private theorem delayedInfoTree_infoSeq (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ)
    (i : Bool) (h : DelayedInfoSet L i) :
    (delayedInfoTree L payoff).infoSeq i h = delayedInfoExpectedSeq L i h 0 := by
  obtain ⟨v, hv⟩ := delayedInfoTree_occursInfoSet L payoff i h
  rw [← (delayedInfoTree_perfectRecall L payoff i).playerSeq_eq_infoSeq hv]
  obtain ⟨_, _, hseq⟩ := delayedInfoSubtree_node_spec L payoff L 0 (by omega) Fin.elim0 v hv
  exact hseq

/-! ### Exact sequence-form cardinalities (linear in `2^L`) -/

private theorem sum_pow_sub_one : ∀ L : ℕ, 1 ≤ L →
    (∑ d : Fin L, 2 ^ (d.val - 1)) = 2 ^ (L - 1)
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_pow_sub_one (n + 1) (Nat.succ_pos n)
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel] at ih ⊢
      rw [ih, show n + 2 - 1 = n + 1 by omega, pow_succ]
      ring

/-- Total number of information sets across both players is `2^(L - 1)` for `L ≥ 1`. -/
theorem delayedInfoSet_card_add {L : ℕ} (hL : 1 ≤ L) :
    Fintype.card (DelayedInfoSet L false) + Fintype.card (DelayedInfoSet L true) =
      2 ^ (L - 1) := by
  let e : DelayedInfoSet L false ⊕ DelayedInfoSet L true ≃
      Σ d : Fin L, (Fin (d.val - 1) → Bool) :=
    { toFun := fun
        | .inl h => ⟨⟨h.depth, h.depth_lt⟩, h.visible⟩
        | .inr h => ⟨⟨h.depth, h.depth_lt⟩, h.visible⟩
      invFun := fun ⟨d, vis⟩ =>
        if hp : decide (d.val % 2 = 1) = false then
          .inl ⟨d.val, d.isLt, hp, vis⟩
        else
          .inr ⟨d.val, d.isLt, by cases h : decide (d.val % 2 = 1) <;> simp_all, vis⟩
      left_inv := fun x => by
        cases x with
        | inl h => simp [h.turn]
        | inr h => simp [h.turn]
      right_inv := fun ⟨d, vis⟩ => by
        by_cases hp : decide (d.val % 2 = 1) = false <;> simp [hp] }
  rw [← Fintype.card_sum, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact sum_pow_sub_one L hL

/-- Exact sequence count for player `i` in `delayedInfoTree L payoff`: `1 + 2 * |H_i|`. -/
theorem delayedInfoTree_card_seqVar (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ) (i : Bool) :
    Fintype.card (SeqVar (delayedInfoTree L payoff) i) =
      1 + 2 * Fintype.card (DelayedInfoSet L i) := by
  classical
  rw [card_seqVar (delayedInfoTree_perfectRecall L payoff i)]
  have heq : Fintype.card {h : DelayedInfoSet L i // (delayedInfoTree L payoff).OccursInfoSet i h} =
      Fintype.card (DelayedInfoSet L i) :=
    Fintype.card_congr
      { toFun := Subtype.val
        invFun := fun h => ⟨h, delayedInfoTree_occursInfoSet L payoff i h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  simp only [Fintype.card_bool, sum_const, smul_eq_mul, card_univ, heq, Nat.mul_comm]

/-- **Linear sequence-form size** ([vonStengel2007], §3.10 & Exercise 3.12): for `L ≥ 1`, the two
players together have `2^L + 2` sequences, linear in the `2^L` leaves of `delayedInfoTree L payoff`.
-/
theorem delayedInfoTree_card_seqVar_add {L : ℕ} (hL : 1 ≤ L)
    (payoff : (Fin L → Bool) → Bool → ℝ) :
    Fintype.card (SeqVar (delayedInfoTree L payoff) false) +
      Fintype.card (SeqVar (delayedInfoTree L payoff) true) = 2 ^ L + 2 := by
  rw [delayedInfoTree_card_seqVar, delayedInfoTree_card_seqVar]
  have hsum := delayedInfoSet_card_add hL
  have hpow : 2 * 2 ^ (L - 1) = 2 ^ L := by
    cases L with
    | zero => omega
    | succ n => simp [pow_succ, Nat.mul_comm]
  omega

/-! ### Exact doubly-exponential reduced-strategy counts (Exercise 3.12) -/

private theorem mem_delayedInfoExpectedSeq_iff (L : ℕ) (i : Bool) (h : DelayedInfoSet L i) :
    ∀ (d : ℕ) (p : Choice (DelayedInfoSet L) (DelayedAct L) i),
      p ∈ delayedInfoExpectedSeq L i h d ↔
        ∃ (r : ℕ) (_hr_ge : d ≤ r) (hr_lt : r < h.depth) (hr_turn : decide (r % 2 = 1) = i),
          have hlt2 : r + 2 ≤ h.depth := by
            have hp := mod_two_eq_of_decide (hr_turn.trans h.turn.symm)
            omega
          p = ⟨⟨r, by have := h.depth_lt; omega, hr_turn,
                fun k => h.visible ⟨k.val, by have := k.isLt; omega⟩⟩,
               h.visible ⟨r, by omega⟩⟩ := by
  intro d
  induction hn : h.depth - d generalizing d with
  | zero =>
    intro p
    rw [delayedInfoExpectedSeq_ge L i h (by omega)]
    simp only [List.not_mem_nil, false_iff, not_exists]
    intro r hr_ge hr_lt
    omega
  | succ m ih =>
    intro p
    have hd : d < h.depth := by omega
    rw [delayedInfoExpectedSeq]
    simp only [hd, ↓reduceDIte]
    split_ifs with hr
    · rw [List.mem_cons, ih (d + 1) (by omega)]
      constructor
      · rintro (rfl | ⟨r, hr_ge, hr_lt, hr_turn, hp⟩)
        · exact ⟨d, le_rfl, hd, hr, rfl⟩
        · exact ⟨r, by omega, hr_lt, hr_turn, hp⟩
      · rintro ⟨r, hr_ge, hr_lt, hr_turn, hp⟩
        by_cases hrd : r = d
        · subst hrd
          exact Or.inl hp
        · exact Or.inr ⟨r, by omega, hr_lt, hr_turn, hp⟩
    · rw [ih (d + 1) (by omega)]
      constructor
      · rintro ⟨r, hr_ge, hr_lt, hr_turn, hp⟩
        exact ⟨r, by omega, hr_lt, hr_turn, hp⟩
      · rintro ⟨r, hr_ge, hr_lt, hr_turn, hp⟩
        have hrd : r ≠ d := fun h' => hr (h' ▸ hr_turn)
        exact ⟨r, by omega, hr_lt, hr_turn, hp⟩

private theorem matchesSeq_delayedInfoTree_iff (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ)
    (i : Bool) (s : PureStrategy (DelayedInfoSet L) (DelayedAct L) i) (h : DelayedInfoSet L i) :
    MatchesSeq s ((delayedInfoTree L payoff).infoSeq i h) ↔
      ∀ (r : ℕ) (hr_lt : r < h.depth) (hr_turn : decide (r % 2 = 1) = i),
        have hlt2 : r + 2 ≤ h.depth := by
          have hp := mod_two_eq_of_decide (hr_turn.trans h.turn.symm)
          omega
        s ⟨r, by have := h.depth_lt; omega, hr_turn,
            fun k => h.visible ⟨k.val, by have := k.isLt; omega⟩⟩ =
          h.visible ⟨r, by omega⟩ := by
  rw [delayedInfoTree_infoSeq, MatchesSeq]
  constructor
  · intro hm r hr_lt hr_turn
    have hlt2 : r + 2 ≤ h.depth := by
      have hp := mod_two_eq_of_decide (hr_turn.trans h.turn.symm)
      omega
    have hmem : (⟨⟨r, by have := h.depth_lt; omega, hr_turn,
        fun k => h.visible ⟨k.val, by have := k.isLt; omega⟩⟩,
        h.visible ⟨r, by omega⟩⟩ : Choice (DelayedInfoSet L) (DelayedAct L) i) ∈
        delayedInfoExpectedSeq L i h 0 :=
      (mem_delayedInfoExpectedSeq_iff L i h 0 _).2 ⟨r, Nat.zero_le r, hr_lt, hr_turn, rfl⟩
    exact hm _ hmem
  · intro hall p hp
    obtain ⟨r, _, hr_lt, hr_turn, rfl⟩ := (mem_delayedInfoExpectedSeq_iff L i h 0 p).1 hp
    exact hall r hr_lt hr_turn

private theorem sum_pow_two_fin : ∀ m : ℕ, (∑ j : Fin m, 2 ^ j.val) = 2 ^ m - 1
  | 0 => by simp
  | m + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_pow_two_fin m]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]
      omega

private abbrev CanonicalPlanTrue (L : ℕ) : Type :=
  ∀ j : Fin (L / 2), (Fin j.val → Bool) → Bool

private theorem card_canonicalPlanTrue (L : ℕ) :
    Fintype.card (CanonicalPlanTrue L) = 2 ^ (2 ^ (L / 2) - 1) := by
  dsimp only [CanonicalPlanTrue]
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, sum_pow_two_fin]

/-- Reconstruct player `true`'s unique reachable visible history of length `2 * j` under pure
strategy `s` given opponent's first `j` moves `opp : Fin j → Bool`. -/
private def reachVisTrue {L : ℕ} (s : PureStrategy (DelayedInfoSet L) (DelayedAct L) true) :
    (j : ℕ) → 2 * j ≤ L → (Fin j → Bool) → (Fin (2 * j) → Bool)
  | 0, _, _ => Fin.elim0
  | j + 1, hj, opp =>
      let prev := reachVisTrue s j (by omega) (fun t => opp ⟨t.val, by have := t.isLt; omega⟩)
      let h_j : DelayedInfoSet L true :=
        ⟨2 * j + 1, by omega, by simp, fun k => prev ⟨k.val, by have := k.isLt; omega⟩⟩
      snocBool (snocBool prev (opp ⟨j, Nat.lt_succ_self j⟩)) (s h_j)

private theorem reachVisTrue_even {L : ℕ}
    (s : PureStrategy (DelayedInfoSet L) (DelayedAct L) true) :
    ∀ (j : ℕ) (hj : 2 * j ≤ L) (opp : Fin j → Bool) (t : Fin j),
      reachVisTrue s j hj opp ⟨2 * t.val, by have := t.isLt; omega⟩ = opp t
  | 0, _, _, t => Fin.elim0 t
  | j + 1, hj, opp, t => by
      rw [reachVisTrue]
      dsimp only [snocBool]
      simp only [Nat.mul_eq]
      by_cases ht : t.val < j
      · split_ifs <;> try omega
        exact reachVisTrue_even s j (by omega)
          (fun t' => opp ⟨t'.val, by have := t'.isLt; omega⟩) ⟨t.val, ht⟩
      · have hteq : t.val = j := by have := t.isLt; omega
        split_ifs <;> try omega
        congr 1; exact Fin.ext hteq.symm

private theorem reachVisTrue_prefix {L : ℕ}
    (s : PureStrategy (DelayedInfoSet L) (DelayedAct L) true) :
    ∀ (j : ℕ) (hj : 2 * j ≤ L) (opp : Fin j → Bool) (r : ℕ) (hr : r ≤ j) (k : Fin (2 * r)),
      reachVisTrue s j hj opp ⟨k.val, by have := k.isLt; omega⟩ =
        reachVisTrue s r (by omega) (fun t => opp ⟨t.val, by have := t.isLt; omega⟩) k
  | 0, _, _, r, hr, k => by
      have : r = 0 := by omega
      subst this; exact Fin.elim0 k
  | j + 1, hj, opp, r, hr, k => by
      by_cases heq : r = j + 1
      · subst heq; rfl
      · have hr' : r ≤ j := by omega
        have hklt : k.val < 2 * r := k.isLt
        rw [reachVisTrue]
        dsimp only [snocBool]
        simp only [Nat.mul_eq]
        split_ifs <;> try omega
        exact reachVisTrue_prefix s j (by omega)
          (fun t => opp ⟨t.val, by have := t.isLt; omega⟩) r hr' k

private theorem reachVisTrue_odd {L : ℕ} (s : PureStrategy (DelayedInfoSet L) (DelayedAct L) true) :
    ∀ (j : ℕ) (hj : 2 * j ≤ L) (opp : Fin j → Bool) (t : Fin j),
      reachVisTrue s j hj opp ⟨2 * t.val + 1, by have := t.isLt; omega⟩ =
        s ⟨2 * t.val + 1, by have := t.isLt; omega, by simp,
           fun k => reachVisTrue s t.val (by have := t.isLt; omega)
             (fun u => opp ⟨u.val, by have := u.isLt; omega⟩)
             ⟨k.val, by have := k.isLt; omega⟩⟩
  | 0, _, _, t => Fin.elim0 t
  | j + 1, hj, opp, t => by
      rw [reachVisTrue]
      dsimp only [snocBool]
      simp only [Nat.mul_eq]
      by_cases ht : t.val < j
      · split_ifs <;> try omega
        exact reachVisTrue_odd s j (by omega)
          (fun u => opp ⟨u.val, by have := u.isLt; omega⟩) ⟨t.val, ht⟩
      · have hteq : t.val = j := by have := t.isLt; omega
        split_ifs <;> try omega
        congr 1
        rcases t with ⟨tv, htv⟩
        dsimp only at hteq
        subst hteq
        rfl

private theorem matchesSeq_reachVisTrue (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ)
    (s : PureStrategy (DelayedInfoSet L) (DelayedAct L) true)
    (j : ℕ) (hj : 2 * j + 1 < L) (opp : Fin j → Bool) :
    MatchesSeq s ((delayedInfoTree L payoff).infoSeq true
      ⟨2 * j + 1, hj, by simp,
        fun k => reachVisTrue s j (by omega) opp ⟨k.val, by have := k.isLt; omega⟩⟩) := by
  rw [matchesSeq_delayedInfoTree_iff]
  intro r hr_lt hr_turn
  dsimp only at hr_lt ⊢
  have hodd : r % 2 = 1 := mod_two_eq_one_of_decide_true hr_turn
  let t : Fin j := ⟨r / 2, by omega⟩
  have hreq : r = 2 * t.val + 1 := by dsimp [t]; omega
  have hodd_val := reachVisTrue_odd s j (by omega) opp t
  have hvis_eq :
      (⟨r, by omega, hr_turn,
        fun k => reachVisTrue s j (by omega) opp ⟨k.val, by have := k.isLt; omega⟩⟩ :
          DelayedInfoSet L true) =
      ⟨2 * t.val + 1, by omega, by simp,
        fun k => reachVisTrue s t.val (by omega)
          (fun u => opp ⟨u.val, by have := u.isLt; have := t.isLt; omega⟩)
          ⟨k.val, by have := k.isLt; omega⟩⟩ := by
    refine DelayedInfoSet.mk_eq_mk hreq fun k => ?_
    exact reachVisTrue_prefix s j (by omega) opp t.val (by have := t.isLt; omega)
      ⟨k.val, by have := k.isLt; omega⟩
  rw [hvis_eq, ← hodd_val]
  congr 1; exact Fin.ext hreq.symm

private def pureToPlanTrue {L : ℕ}
    (s : PureStrategy (DelayedInfoSet L) (DelayedAct L) true) : CanonicalPlanTrue L :=
  fun j opp =>
    s ⟨2 * j.val + 1, by have := j.isLt; omega, by simp,
      fun k => reachVisTrue s j.val (by have := j.isLt; omega) opp
        ⟨k.val, by have := k.isLt; omega⟩⟩

private def planTrueToPure {L : ℕ} (g : CanonicalPlanTrue L) :
    PureStrategy (DelayedInfoSet L) (DelayedAct L) true :=
  fun h =>
    have hodd : h.depth % 2 = 1 := mod_two_eq_one_of_decide_true h.turn
    g ⟨h.depth / 2, by have := h.depth_lt; omega⟩
      (fun t => h.visible ⟨2 * t.val, by have := t.isLt; dsimp only at this; omega⟩)

private theorem pureToPlanTrue_planTrueToPure {L : ℕ} (g : CanonicalPlanTrue L) :
    pureToPlanTrue (planTrueToPure g) = g := by
  funext j opp
  dsimp only [pureToPlanTrue, planTrueToPure]
  refine fin_pi_apply_eq g (Fin.ext (by dsimp only; omega)) fun t => ?_
  have ht : t.val < j.val := by have := t.isLt; dsimp only at this; omega
  exact reachVisTrue_even (planTrueToPure g) j.val (by have := j.isLt; omega) opp ⟨t.val, ht⟩

private theorem reachVisTrue_eq_of_matches (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ)
    (s : PureStrategy (DelayedInfoSet L) (DelayedAct L) true) (h : DelayedInfoSet L true)
    (hm : MatchesSeq s ((delayedInfoTree L payoff).infoSeq true h)) :
    have hodd : h.depth % 2 = 1 := mod_two_eq_one_of_decide_true h.turn
    ∀ (k : Fin (h.depth - 1)),
      h.visible k =
        reachVisTrue s (h.depth / 2) (by have := h.depth_lt; omega)
          (fun t => h.visible ⟨2 * t.val, by have := t.isLt; omega⟩)
          ⟨k.val, by have := k.isLt; omega⟩ := by
  intro hodd k
  have hm' := (matchesSeq_delayedInfoTree_iff L payoff true s h).1 hm
  have hstrong : ∀ m : ℕ, (hm_lt : m < h.depth - 1) →
      h.visible ⟨m, hm_lt⟩ =
        reachVisTrue s (h.depth / 2) (by have := h.depth_lt; omega)
          (fun t => h.visible ⟨2 * t.val, by have := t.isLt; omega⟩) ⟨m, by omega⟩ := fun m => by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm_lt
      by_cases heven : m % 2 = 0
      · have hev := reachVisTrue_even s (h.depth / 2) (by have := h.depth_lt; omega)
          (fun t => h.visible ⟨2 * t.val, by have := t.isLt; omega⟩) ⟨m / 2, by omega⟩
        have hm2 : 2 * (m / 2) = m := by omega
        have hfin1 : (⟨m, by omega⟩ : Fin (2 * (h.depth / 2))) =
            ⟨2 * (m / 2), by omega⟩ := Fin.ext hm2.symm
        rw [hfin1, hev]
        congr 1; exact Fin.ext hm2.symm
      · have hodd_m : m % 2 = 1 := by omega
        let t : Fin (h.depth / 2) := ⟨m / 2, by omega⟩
        have hm2 : 2 * t.val + 1 = m := by dsimp [t]; omega
        have hfin1 : (⟨m, by omega⟩ : Fin (2 * (h.depth / 2))) =
            ⟨2 * t.val + 1, by omega⟩ := Fin.ext hm2.symm
        rw [hfin1, reachVisTrue_odd s (h.depth / 2) (by have := h.depth_lt; omega) _ t]
        have hs := hm' m (by omega) (by simp [hodd_m])
        rw [← hs]
        congr 1
        refine DelayedInfoSet.mk_eq_mk hm2.symm fun k₁ => ?_
        have hrec := ih k₁.val (by have := k₁.isLt; omega) (by have := k₁.isLt; omega)
        have hpref := reachVisTrue_prefix s (h.depth / 2) (by have := h.depth_lt; omega)
          (fun u => h.visible ⟨2 * u.val, by have := u.isLt; omega⟩) t.val
          (by have := t.isLt; omega) ⟨k₁.val, by have := k₁.isLt; omega⟩
        exact hrec.trans hpref
  exact hstrong k.val k.isLt

private theorem reducedEquiv_planTrueToPure (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ)
    (s : PureStrategy (DelayedInfoSet L) (DelayedAct L) true) :
    (delayedInfoTree L payoff).ReducedEquiv true s (planTrueToPure (pureToPlanTrue s)) := by
  rw [reducedEquiv_iff_agree_on_reachable (delayedInfoTree_perfectRecall L payoff true)]
  intro h _ hm
  have hodd : h.depth % 2 = 1 := mod_two_eq_one_of_decide_true h.turn
  have hvis := reachVisTrue_eq_of_matches L payoff s h hm
  dsimp only [planTrueToPure, pureToPlanTrue]
  congr 1
  refine DelayedInfoSet.eq_of_fields (by dsimp only; omega) fun k => ?_
  exact hvis k

private theorem pureToPlanTrue_congr (L : ℕ) (payoff : (Fin L → Bool) → Bool → ℝ)
    {s₁ s₂ : PureStrategy (DelayedInfoSet L) (DelayedAct L) true}
    (heq : (delayedInfoTree L payoff).ReducedEquiv true s₁ s₂) :
    pureToPlanTrue s₁ = pureToPlanTrue s₂ := by
  have hagree := (reducedEquiv_iff_agree_on_reachable
    (delayedInfoTree_perfectRecall L payoff true) s₁ s₂).1 heq
  have hvis_eq : ∀ (j : ℕ) (hj : 2 * j ≤ L) (opp : Fin j → Bool),
      reachVisTrue s₁ j hj opp = reachVisTrue s₂ j hj opp := fun j => by
    induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro hj opp
      have hprev := ih (by omega) (fun t => opp ⟨t.val, by have := t.isLt; omega⟩)
      dsimp only [reachVisTrue]
      rw [hprev]
      let h_j : DelayedInfoSet L true :=
        ⟨2 * j + 1, by omega, by simp,
          fun k => reachVisTrue s₂ j (by omega)
            (fun t => opp ⟨t.val, by have := t.isLt; omega⟩) ⟨k.val, by have := k.isLt; omega⟩⟩
      have hm1 : MatchesSeq s₁ ((delayedInfoTree L payoff).infoSeq true h_j) := by
        have hm := matchesSeq_reachVisTrue L payoff s₁ j (by omega)
          (fun t => opp ⟨t.val, by have := t.isLt; omega⟩)
        simpa [h_j, hprev] using hm
      have hs := hagree h_j (delayedInfoTree_occursInfoSet L payoff true h_j) hm1
      rw [hs]
  funext j opp
  dsimp only [pureToPlanTrue]
  have hv := hvis_eq j.val (by have := j.isLt; omega) opp
  have hm1 := matchesSeq_reachVisTrue L payoff s₁ j.val (by have := j.isLt; omega) opp
  have hs := hagree _ (delayedInfoTree_occursInfoSet L payoff true _) hm1
  refine hs.trans ?_
  congr 1
  refine DelayedInfoSet.mk_eq_mk rfl fun k => ?_
  exact congrFun hv ⟨k.val, by have := k.isLt; omega⟩

/-- **Exercise 3.12 (Player 2)** ([vonStengel2007], p. 78): in the depth-`L` alternating
delayed-information binary tree, player `true` (moving at odd depths) has exactly
`2 ^ (2 ^ (L / 2) - 1)` reduced pure strategies. -/
theorem delayedInfoTree_card_reducedStrategy_true (L : ℕ)
    (payoff : (Fin L → Bool) → Bool → ℝ) :
    Fintype.card ((delayedInfoTree L payoff).ReducedStrategy true) =
      2 ^ (2 ^ (L / 2) - 1) := by
  let e : (delayedInfoTree L payoff).ReducedStrategy true ≃ CanonicalPlanTrue L :=
    { toFun := Quotient.lift pureToPlanTrue fun _ _ h => pureToPlanTrue_congr L payoff h
      invFun := fun g => Quotient.mk _ (planTrueToPure g)
      left_inv := fun q => Quotient.inductionOn q fun s =>
        Quotient.sound (reducedEquiv_planTrueToPure L payoff s).symm
      right_inv := fun g => pureToPlanTrue_planTrueToPure g }
  rw [Fintype.card_congr e, card_canonicalPlanTrue]

/-! ### Player 1 (`false`) reduced-strategy count -/

private abbrev CanonicalPlanFalse (L' : ℕ) : Type :=
  Bool × ∀ j : Fin (L' / 2), (Fin j.val → Bool) → Bool

private theorem card_canonicalPlanFalse (L' : ℕ) :
    Fintype.card (CanonicalPlanFalse L') = 2 ^ (2 ^ (L' / 2)) := by
  have hpos : 1 ≤ 2 ^ (L' / 2) := Nat.one_le_two_pow
  dsimp only [CanonicalPlanFalse]
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, sum_pow_two_fin, ← pow_succ', Nat.sub_add_cancel hpos]

/-- Reconstruct player `false`'s unique reachable visible history of length `2 * j + 1` (for depth
`2 * j + 2`) under pure strategy `s` given opponent's first `j` moves `opp : Fin j → Bool`. -/
private def reachVisFalse {L' : ℕ}
    (s : PureStrategy (DelayedInfoSet (L' + 1)) (DelayedAct (L' + 1)) false) :
    (j : ℕ) → 2 * j + 1 ≤ L' + 1 → (Fin j → Bool) → (Fin (2 * j + 1) → Bool)
  | 0, _, _ => fun _ => s ⟨0, Nat.zero_lt_succ L', by simp, Fin.elim0⟩
  | j + 1, hj, opp =>
      let prev := reachVisFalse s j (by omega) (fun t => opp ⟨t.val, by have := t.isLt; omega⟩)
      let h_j : DelayedInfoSet (L' + 1) false :=
        ⟨2 * j + 2, by omega, by simp, fun k => prev ⟨k.val, by have := k.isLt; omega⟩⟩
      snocBool (snocBool prev (opp ⟨j, Nat.lt_succ_self j⟩)) (s h_j)

private theorem reachVisFalse_zero {L' : ℕ}
    (s : PureStrategy (DelayedInfoSet (L' + 1)) (DelayedAct (L' + 1)) false) :
    ∀ (j : ℕ) (hj : 2 * j + 1 ≤ L' + 1) (opp : Fin j → Bool),
      reachVisFalse s j hj opp ⟨0, Nat.zero_lt_succ _⟩ =
        s ⟨0, Nat.zero_lt_succ L', by simp, Fin.elim0⟩
  | 0, _, _ => rfl
  | j + 1, hj, opp => by
      rw [reachVisFalse]
      dsimp only [snocBool]
      simp only [Nat.mul_eq]
      split_ifs <;> try omega
      exact reachVisFalse_zero s j (by omega) (fun t => opp ⟨t.val, by have := t.isLt; omega⟩)

private theorem reachVisFalse_odd {L' : ℕ}
    (s : PureStrategy (DelayedInfoSet (L' + 1)) (DelayedAct (L' + 1)) false) :
    ∀ (j : ℕ) (hj : 2 * j + 1 ≤ L' + 1) (opp : Fin j → Bool) (t : Fin j),
      reachVisFalse s j hj opp ⟨2 * t.val + 1, by have := t.isLt; omega⟩ = opp t
  | 0, _, _, t => Fin.elim0 t
  | j + 1, hj, opp, t => by
      rw [reachVisFalse]
      dsimp only [snocBool]
      simp only [Nat.mul_eq]
      by_cases ht : t.val < j
      · split_ifs <;> try omega
        exact reachVisFalse_odd s j (by omega)
          (fun u => opp ⟨u.val, by have := u.isLt; omega⟩) ⟨t.val, ht⟩
      · have hteq : t.val = j := by have := t.isLt; omega
        split_ifs <;> try omega
        congr 1; exact Fin.ext hteq.symm

private theorem reachVisFalse_prefix {L' : ℕ}
    (s : PureStrategy (DelayedInfoSet (L' + 1)) (DelayedAct (L' + 1)) false) :
    ∀ (j : ℕ) (hj : 2 * j + 1 ≤ L' + 1) (opp : Fin j → Bool) (r : ℕ) (hr : r ≤ j)
      (k : Fin (2 * r + 1)),
      reachVisFalse s j hj opp ⟨k.val, by have := k.isLt; omega⟩ =
        reachVisFalse s r (by omega) (fun t => opp ⟨t.val, by have := t.isLt; omega⟩) k
  | 0, _, _, r, hr, k => by
      have : r = 0 := by omega
      subst this; rfl
  | j + 1, hj, opp, r, hr, k => by
      by_cases heq : r = j + 1
      · subst heq; rfl
      · have hr' : r ≤ j := by omega
        have hklt : k.val < 2 * r + 1 := k.isLt
        rw [reachVisFalse]
        dsimp only [snocBool]
        simp only [Nat.mul_eq]
        split_ifs <;> try omega
        exact reachVisFalse_prefix s j (by omega)
          (fun t => opp ⟨t.val, by have := t.isLt; omega⟩) r hr' k

private theorem reachVisFalse_even_succ {L' : ℕ}
    (s : PureStrategy (DelayedInfoSet (L' + 1)) (DelayedAct (L' + 1)) false) :
    ∀ (j : ℕ) (hj : 2 * j + 1 ≤ L' + 1) (opp : Fin j → Bool) (t : Fin j),
      reachVisFalse s j hj opp ⟨2 * t.val + 2, by have := t.isLt; omega⟩ =
        s ⟨2 * t.val + 2, by have := t.isLt; omega, by simp,
           fun k => reachVisFalse s t.val (by have := t.isLt; omega)
             (fun u => opp ⟨u.val, by have := u.isLt; omega⟩)
             ⟨k.val, by have := k.isLt; omega⟩⟩
  | 0, _, _, t => Fin.elim0 t
  | j + 1, hj, opp, t => by
      rw [reachVisFalse]
      dsimp only [snocBool]
      simp only [Nat.mul_eq]
      by_cases ht : t.val < j
      · split_ifs <;> try omega
        exact reachVisFalse_even_succ s j (by omega)
          (fun u => opp ⟨u.val, by have := u.isLt; omega⟩) ⟨t.val, ht⟩
      · have hteq : t.val = j := by have := t.isLt; omega
        split_ifs <;> try omega
        congr 1
        rcases t with ⟨tv, htv⟩
        dsimp only at hteq
        subst hteq
        rfl

private theorem matchesSeq_reachVisFalse (L' : ℕ) (payoff : (Fin (L' + 1) → Bool) → Bool → ℝ)
    (s : PureStrategy (DelayedInfoSet (L' + 1)) (DelayedAct (L' + 1)) false)
    (j : ℕ) (hj : 2 * j + 2 < L' + 1) (opp : Fin j → Bool) :
    MatchesSeq s ((delayedInfoTree (L' + 1) payoff).infoSeq false
      ⟨2 * j + 2, hj, by simp,
        fun k => reachVisFalse s j (by omega) opp ⟨k.val, by have := k.isLt; omega⟩⟩) := by
  rw [matchesSeq_delayedInfoTree_iff]
  intro r hr_lt hr_turn
  dsimp only at hr_lt ⊢
  have heven : r % 2 = 0 := mod_two_eq_zero_of_decide_false hr_turn
  by_cases hr0 : r = 0
  · subst hr0
    have hz := reachVisFalse_zero s j (by omega) opp
    rw [hz]
    congr 1
    exact DelayedInfoSet.mk_eq_mk rfl fun k => Fin.elim0 k
  · let t : Fin j := ⟨r / 2 - 1, by omega⟩
    have hreq : r = 2 * t.val + 2 := by dsimp [t]; omega
    have hev_val := reachVisFalse_even_succ s j (by omega) opp t
    have hvis_eq :
        (⟨r, by omega, hr_turn,
          fun k => reachVisFalse s j (by omega) opp ⟨k.val, by have := k.isLt; omega⟩⟩ :
            DelayedInfoSet (L' + 1) false) =
        ⟨2 * t.val + 2, by omega, by simp,
          fun k => reachVisFalse s t.val (by omega)
            (fun u => opp ⟨u.val, by have := u.isLt; have := t.isLt; omega⟩)
            ⟨k.val, by have := k.isLt; omega⟩⟩ := by
      refine DelayedInfoSet.mk_eq_mk hreq fun k => ?_
      exact reachVisFalse_prefix s j (by omega) opp t.val (by have := t.isLt; omega)
        ⟨k.val, by have := k.isLt; omega⟩
    rw [hvis_eq, ← hev_val]
    congr 1; exact Fin.ext hreq.symm

private def pureToPlanFalse {L' : ℕ}
    (s : PureStrategy (DelayedInfoSet (L' + 1)) (DelayedAct (L' + 1)) false) :
    CanonicalPlanFalse L' :=
  (s ⟨0, Nat.zero_lt_succ L', by simp, Fin.elim0⟩,
    fun j opp =>
      s ⟨2 * j.val + 2, by have := j.isLt; omega, by simp,
        fun k => reachVisFalse s j.val (by have := j.isLt; omega) opp
          ⟨k.val, by have := k.isLt; omega⟩⟩)

private def planFalseToPure {L' : ℕ} (p : CanonicalPlanFalse L') :
    PureStrategy (DelayedInfoSet (L' + 1)) (DelayedAct (L' + 1)) false :=
  fun h =>
    if hz : h.depth = 0 then p.1
    else
      have heven : h.depth % 2 = 0 := mod_two_eq_zero_of_decide_false h.turn
      p.2 ⟨h.depth / 2 - 1, by have := h.depth_lt; omega⟩
        (fun t => h.visible ⟨2 * t.val + 1, by have := t.isLt; dsimp only at this; omega⟩)

private theorem pureToPlanFalse_planFalseToPure {L' : ℕ} (p : CanonicalPlanFalse L') :
    pureToPlanFalse (planFalseToPure p) = p := by
  apply Prod.ext
  · simp [pureToPlanFalse, planFalseToPure]
  · funext j opp
    dsimp only [pureToPlanFalse, planFalseToPure]
    rw [dite_eq_right (by omega : 2 * j.val + 2 ≠ 0)]
    refine fin_pi_apply_eq p.2 (Fin.ext (by dsimp only; omega)) fun t => ?_
    have ht : t.val < j.val := by have := t.isLt; dsimp only at this; omega
    exact reachVisFalse_odd (planFalseToPure p) j.val (by have := j.isLt; omega) opp ⟨t.val, ht⟩

private theorem reachVisFalse_eq_of_matches (L' : ℕ) (payoff : (Fin (L' + 1) → Bool) → Bool → ℝ)
    (s : PureStrategy (DelayedInfoSet (L' + 1)) (DelayedAct (L' + 1)) false)
    (h : DelayedInfoSet (L' + 1) false)
    (hm : MatchesSeq s ((delayedInfoTree (L' + 1) payoff).infoSeq false h)) :
    have heven : h.depth % 2 = 0 := mod_two_eq_zero_of_decide_false h.turn
    ∀ (k : Fin (h.depth - 1)),
      h.visible k =
        reachVisFalse s (h.depth / 2 - 1) (by have := h.depth_lt; omega)
          (fun t => h.visible ⟨2 * t.val + 1, by have := t.isLt; omega⟩)
          ⟨k.val, by have := k.isLt; omega⟩ := by
  intro heven k
  have hm' := (matchesSeq_delayedInfoTree_iff (L' + 1) payoff false s h).1 hm
  have hstrong : ∀ m : ℕ, (hm_lt : m < h.depth - 1) →
      h.visible ⟨m, hm_lt⟩ =
        reachVisFalse s (h.depth / 2 - 1) (by have := h.depth_lt; omega)
          (fun t => h.visible ⟨2 * t.val + 1, by have := t.isLt; omega⟩)
          ⟨m, by omega⟩ := fun m => by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm_lt
      by_cases hm0 : m = 0
      · subst hm0
        rw [reachVisFalse_zero]
        have hs0 := hm' 0 (by omega) (by simp)
        rw [← hs0]
        congr 1
        exact DelayedInfoSet.mk_eq_mk rfl fun k₁ => Fin.elim0 k₁
      · by_cases hodd_m : m % 2 = 1
        · let t : Fin (h.depth / 2 - 1) := ⟨m / 2, by omega⟩
          have hm2 : 2 * t.val + 1 = m := by dsimp [t]; omega
          have hfin1 : (⟨m, by omega⟩ : Fin (2 * (h.depth / 2 - 1) + 1)) =
              ⟨2 * t.val + 1, by omega⟩ := Fin.ext hm2.symm
          rw [hfin1, reachVisFalse_odd s (h.depth / 2 - 1) (by have := h.depth_lt; omega) _ t]
          congr 1; exact Fin.ext hm2.symm
        · have heven_m : m % 2 = 0 := by omega
          let t : Fin (h.depth / 2 - 1) := ⟨m / 2 - 1, by omega⟩
          have hm2 : 2 * t.val + 2 = m := by dsimp [t]; omega
          have hfin1 : (⟨m, by omega⟩ : Fin (2 * (h.depth / 2 - 1) + 1)) =
              ⟨2 * t.val + 2, by omega⟩ := Fin.ext hm2.symm
          rw [hfin1, reachVisFalse_even_succ s (h.depth / 2 - 1)
            (by have := h.depth_lt; omega) _ t]
          have hs := hm' m (by omega) (by simp [heven_m])
          rw [← hs]
          congr 1
          refine DelayedInfoSet.mk_eq_mk hm2.symm fun k₁ => ?_
          have hrec := ih k₁.val (by have := k₁.isLt; omega) (by have := k₁.isLt; omega)
          have hpref := reachVisFalse_prefix s (h.depth / 2 - 1)
            (by have := h.depth_lt; omega)
            (fun u => h.visible ⟨2 * u.val + 1, by have := u.isLt; omega⟩) t.val
            (by have := t.isLt; omega) ⟨k₁.val, by have := k₁.isLt; omega⟩
          exact hrec.trans hpref
  exact hstrong k.val k.isLt

private theorem reducedEquiv_planFalseToPure (L' : ℕ) (payoff : (Fin (L' + 1) → Bool) → Bool → ℝ)
    (s : PureStrategy (DelayedInfoSet (L' + 1)) (DelayedAct (L' + 1)) false) :
    (delayedInfoTree (L' + 1) payoff).ReducedEquiv false s
      (planFalseToPure (pureToPlanFalse s)) := by
  rw [reducedEquiv_iff_agree_on_reachable (delayedInfoTree_perfectRecall (L' + 1) payoff false)]
  intro h _ hm
  by_cases hz : h.depth = 0
  · simp only [planFalseToPure, pureToPlanFalse, hz, ↓reduceDIte]
    congr 1
    exact DelayedInfoSet.eq_of_fields hz fun k =>
      False.elim (Nat.not_lt_zero _ (by have := k.isLt; omega : k.val < 0))
  · have heven : h.depth % 2 = 0 := mod_two_eq_zero_of_decide_false h.turn
    have hvis := reachVisFalse_eq_of_matches L' payoff s h hm
    dsimp only [planFalseToPure, pureToPlanFalse]
    rw [dite_eq_right hz]
    congr 1
    refine DelayedInfoSet.eq_of_fields (by dsimp only; omega) fun k => ?_
    exact hvis k

private theorem pureToPlanFalse_congr (L' : ℕ) (payoff : (Fin (L' + 1) → Bool) → Bool → ℝ)
    {s₁ s₂ : PureStrategy (DelayedInfoSet (L' + 1)) (DelayedAct (L' + 1)) false}
    (heq : (delayedInfoTree (L' + 1) payoff).ReducedEquiv false s₁ s₂) :
    pureToPlanFalse s₁ = pureToPlanFalse s₂ := by
  have hagree := (reducedEquiv_iff_agree_on_reachable
    (delayedInfoTree_perfectRecall (L' + 1) payoff false) s₁ s₂).1 heq
  let h₀ : DelayedInfoSet (L' + 1) false := ⟨0, Nat.zero_lt_succ L', by simp, Fin.elim0⟩
  have hs0 : s₁ h₀ = s₂ h₀ := by
    refine hagree h₀ (delayedInfoTree_occursInfoSet (L' + 1) payoff false h₀) ?_
    rw [matchesSeq_delayedInfoTree_iff]
    intro r hr
    exact False.elim (Nat.not_lt_zero r hr)
  have hvis_eq : ∀ (j : ℕ) (hj : 2 * j + 1 ≤ L' + 1) (opp : Fin j → Bool),
      reachVisFalse s₁ j hj opp = reachVisFalse s₂ j hj opp := fun j => by
    induction j with
    | zero =>
      intro _ _
      funext _
      exact hs0
    | succ j ih =>
      intro hj opp
      have hprev := ih (by omega) (fun t => opp ⟨t.val, by have := t.isLt; omega⟩)
      dsimp only [reachVisFalse]
      rw [hprev]
      let h_j : DelayedInfoSet (L' + 1) false :=
        ⟨2 * j + 2, by omega, by simp,
          fun k => reachVisFalse s₂ j (by omega)
            (fun t => opp ⟨t.val, by have := t.isLt; omega⟩) ⟨k.val, by have := k.isLt; omega⟩⟩
      have hm1 : MatchesSeq s₁ ((delayedInfoTree (L' + 1) payoff).infoSeq false h_j) := by
        have hm := matchesSeq_reachVisFalse L' payoff s₁ j (by omega)
          (fun t => opp ⟨t.val, by have := t.isLt; omega⟩)
        simpa [h_j, hprev] using hm
      have hs := hagree h_j (delayedInfoTree_occursInfoSet (L' + 1) payoff false h_j) hm1
      rw [hs]
  apply Prod.ext hs0
  funext j opp
  dsimp only [pureToPlanFalse]
  have hv := hvis_eq j.val (by have := j.isLt; omega) opp
  have hm1 := matchesSeq_reachVisFalse L' payoff s₁ j.val (by have := j.isLt; omega) opp
  have hs := hagree _ (delayedInfoTree_occursInfoSet (L' + 1) payoff false _) hm1
  refine hs.trans ?_
  congr 1
  refine DelayedInfoSet.mk_eq_mk rfl fun k => ?_
  exact congrFun hv ⟨k.val, by have := k.isLt; omega⟩

/-- **Exercise 3.12 (Player 1)** ([vonStengel2007], p. 78): in the depth-`L` alternating
delayed-information binary tree, player `false` (moving at even depths) has `1` reduced strategy
when `L = 0`, and exactly `2 ^ (2 ^ ((L - 1) / 2))` reduced pure strategies when `L ≥ 1`. -/
theorem delayedInfoTree_card_reducedStrategy_false (L : ℕ)
    (payoff : (Fin L → Bool) → Bool → ℝ) :
    Fintype.card ((delayedInfoTree L payoff).ReducedStrategy false) =
      if L = 0 then 1 else 2 ^ (2 ^ ((L - 1) / 2)) := by
  cases L with
  | zero =>
    simp only [↓reduceIte]
    have hempty : IsEmpty (DelayedInfoSet 0 false) := ⟨fun h => Nat.not_lt_zero _ h.depth_lt⟩
    let e : (delayedInfoTree 0 payoff).ReducedStrategy false ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => Quotient.mk _ fun h => False.elim (hempty.false h)
        left_inv := fun q => Quotient.inductionOn q fun s =>
          Quotient.sound (by
            have hseq : (fun h => False.elim (hempty.false h)) = s :=
              funext fun h => False.elim (hempty.false h)
            rw [hseq])
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_unit]
  | succ L' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let e : (delayedInfoTree (L' + 1) payoff).ReducedStrategy false ≃ CanonicalPlanFalse L' :=
      { toFun := Quotient.lift pureToPlanFalse fun _ _ h => pureToPlanFalse_congr L' payoff h
        invFun := fun p => Quotient.mk _ (planFalseToPure p)
        left_inv := fun q => Quotient.inductionOn q fun s =>
          Quotient.sound (reducedEquiv_planFalseToPure L' payoff s).symm
        right_inv := fun p => pureToPlanFalse_planFalseToPure p }
    rw [Fintype.card_congr e, card_canonicalPlanFalse]

end DelayedInfoTree

end Cslib.GameTheory.Extensive
