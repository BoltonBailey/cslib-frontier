/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.GameTheory.Extensive.ZeroSum

/-!
# Extensive-form games, backward induction, sequence form, and Kuhn's theorem

Non-vacuous checked examples exercising finite extensive-form games and [vonStengel2007], Chapter 3:

* Entry deterrence (`entryTree`): classic finite deterministic perfect-information game with
  distinct leaf payoffs. Backward induction ([vonStengel2007], Algorithm 3.9) and uniqueness yield
  the unique subgame-perfect equilibrium `(Enter, Accommodate)` with payoff `(2, 1)`, whereas the
  non-credible threat `(Out, Fight)` is a pure Nash equilibrium of `entryTree.toCostGame` that
  fails to be subgame-perfect.
* Chance tree with distinct leaf payoffs (`chanceTieTree`): distinct leaf payoffs alone do not
  rule out continuation ties once chance nodes are present, so `IsDeterministic` cannot be dropped
  from `existsUnique_isPureSPE`; Zermelo's existence theorem (`exists_isPureSPE`) still applies.
* Sequential hidden-move game (`seqGame`): two-player extensive game with perfect recall
  ([vonStengel2007], Sections 3.7, 3.9–3.10). Checks reduced strategic-form equivalence
  (`ReducedEquiv`, `evalPure_eq_of_reducedEquiv`), sequence count (`card_seqVar`), flow
  conservation (`IsRealizationPlan`), mixed realization equivalence
  (`realizationEquivMixed_iff_mixedToRealizationPlan_eq`, Proposition 3.11), behavioral uniqueness
  (`realizationPlanToBehavior_unique`, Proposition 3.10), explicit behavioral reconstruction via
  Kuhn's theorem (`kuhn_theorem`), two-player bilinear sequence form
  (`evalBehavior_eq_seqPayoffMat`, `evalMixed_eq_seqPayoffMat`), and extreme-point / vertex
  separation (`isVertex_seqPolyMat_iff`).
* Imperfect-recall counterexample (`forgetfulGame`): a single-player game violating
  `PerfectRecall` (while still satisfying `NoRepeatedInfoSet`, so not absent-mindedness in the
  repeated-information-set sense) in which a mixed strategy `½(false, false) + ½(true, true)` has no
  realization-equivalent behavior strategy, showing perfect recall cannot be dropped from Kuhn's
  theorem.
* Zero-sum sequence-form LP optimality witnesses (`zeroSumTieTree`, `zeroSumChoiceTree`):
  verifies that on a 2-action zero-sum tree with multiple optimal LP solutions, both distinct
  optimal realization plans are certified as sequence-form Nash equilibria
  (`isSeqNash_of_seq_lp_eq`, `exists_seq_lp_minimax`, `isSeqNash_iff_exists_seq_lp_optimal`), and
  on an asymmetric 2-action zero-sum tree a feasible suboptimal pair with `q none < p none` fails
  `IsSeqNash`, whereas closing the duality gap certifies `IsSeqNash` with payoff `1`.
-/

namespace CslibFrontierTests.GameTheory.Extensive

open Cslib.GameTheory Cslib.GameTheory.Extensive Finset Matrix

/-! ### 1. Perfect-information entry deterrence and non-credible threats -/

/-- Entry-deterrence game: player `0` (Entrant) chooses `Out` (`false`, payoff `(1, 2)`) or
`Enter` (`true`); upon entry, player `1` (Incumbent) chooses `Accommodate` (`false`, payoff
`(2, 1)`) or `Fight` (`true`, payoff `(0, 0)`). -/
abbrev entryTree : PerfectInfoTree (Fin 2) :=
  .decision 0 fun
    | false => .leaf ![1, 2]
    | true => .decision 1 fun
        | false => .leaf ![2, 1]
        | true => .leaf ![0, 0]

/-- Unique subgame-perfect equilibrium strategy profile: `(Enter, Accommodate)`. -/
abbrev entrySPE : ∀ i : Fin 2, PerfectInfoTree.PureStrategy i entryTree :=
  fun _ => .decision (fun _ => true) fun
    | false => .leaf
    | true => .decision (fun _ => false) fun
        | false => .leaf
        | true => .leaf

/-- Non-credible threat profile `(Out, Fight)`. -/
abbrev entryThreat : ∀ i : Fin 2, PerfectInfoTree.PureStrategy i entryTree :=
  fun _ => .decision (fun _ => false) fun
    | false => .leaf
    | true => .decision (fun _ => true) fun
        | false => .leaf
        | true => .leaf

theorem entryTree_isDeterministic : entryTree.IsDeterministic := by
  intro b
  cases b
  · trivial
  · intro f
    cases f <;> trivial

theorem entryTree_hasDistinctLeafPayoffs : entryTree.HasDistinctLeafPayoffs := by
  intro z₁ z₂ hne i
  rcases z₁ with _ | ⟨b₁, sub₁⟩ | ⟨⟩
  rcases z₂ with _ | ⟨b₂, sub₂⟩ | ⟨⟩
  cases b₁ <;> cases b₂
  · cases sub₁
    cases sub₂
    exact absurd rfl hne
  · cases sub₁
    rcases sub₂ with _ | ⟨f₂, leaf₂⟩ | ⟨⟩
    cases f₂ <;> cases leaf₂ <;> fin_cases i <;> simp
  · rcases sub₁ with _ | ⟨f₁, leaf₁⟩ | ⟨⟩
    cases sub₂
    cases f₁ <;> cases leaf₁ <;> fin_cases i <;> simp
  · rcases sub₁ with _ | ⟨f₁, leaf₁⟩ | ⟨⟩
    rcases sub₂ with _ | ⟨f₂, leaf₂⟩ | ⟨⟩
    cases f₁ <;> cases f₂ <;> cases leaf₁ <;> cases leaf₂
    · exact absurd rfl hne
    · fin_cases i <;> simp
    · fin_cases i <;> simp
    · exact absurd rfl hne

theorem entrySPE_isPureSPE : entryTree.IsPureSPE entrySPE := by
  rw [PerfectInfoTree.isPureSPE_iff_oneShot]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · cases a
    · dsimp only [entrySPE]
      rw [PerfectInfoTree.PureStrategy.headChoice_decision]
      simp only [PerfectInfoTree.PureStrategy.childDecision_decision,
        PerfectInfoTree.expectedPayoff_decision]
      rw [PerfectInfoTree.PureStrategy.headChoice_decision]
      simp
    · dsimp only [entrySPE]
      rw [PerfectInfoTree.PureStrategy.headChoice_decision]
  · cases b
    · trivial
    · refine ⟨fun f => ?_, fun f => ?_⟩
      · dsimp only [entrySPE]
        rw [PerfectInfoTree.PureStrategy.childDecision_decision,
          PerfectInfoTree.PureStrategy.headChoice_decision]
        cases f <;> simp
      · cases f <;> trivial

/-- Every pure SPE (in particular backward induction) equals `entrySPE`, with payoff `(2, 1)`. -/
theorem entryTree_unique_spe :
    entryTree.backwardInduction.strategy = entrySPE ∧
      (∀ s, entryTree.IsPureSPE s → s = entrySPE) ∧
      entryTree.expectedPayoff entrySPE = ![2, 1] := by
  obtain ⟨u, _, hu_uniq⟩ :=
    PerfectInfoTree.existsUnique_isPureSPE entryTree_isDeterministic
      entryTree_hasDistinctLeafPayoffs
  have hbi : entryTree.backwardInduction.strategy = entrySPE := by
    rw [hu_uniq _ (PerfectInfoTree.isPureSPE_backwardInduction entryTree),
      hu_uniq _ entrySPE_isPureSPE]
  refine ⟨hbi, fun s hs => ?_, ?_⟩
  · rw [hu_uniq s hs, hu_uniq entrySPE entrySPE_isPureSPE]
  · ext i
    rw [PerfectInfoTree.expectedPayoff_decision]
    dsimp only [entrySPE]
    rw [PerfectInfoTree.PureStrategy.headChoice_decision]
    simp only [PerfectInfoTree.PureStrategy.childDecision_decision,
      PerfectInfoTree.expectedPayoff_decision]
    rw [PerfectInfoTree.PureStrategy.headChoice_decision]
    fin_cases i <;> simp

/-- `(Out, Fight)` is a pure Nash equilibrium of the strategic form yet fails `IsPureSPE`. -/
theorem entryThreat_isPureNash_not_isPureSPE :
    entryTree.toCostGame.IsPureNash entryThreat ∧ ¬ entryTree.IsPureSPE entryThreat := by
  constructor
  · intro i s'
    match i with
    | ⟨0, hi⟩ =>
      simp only [PerfectInfoTree.toCostGame_cost, neg_le_neg_iff]
      have hupd0 : (Function.update entryThreat ⟨0, hi⟩ s' 0).headChoice = s'.headChoice := by
        simp
      rw [PerfectInfoTree.expectedPayoff_decision, hupd0, PerfectInfoTree.expectedPayoff_decision]
      dsimp only [entryThreat]
      rw [PerfectInfoTree.PureStrategy.headChoice_decision]
      cases s'.headChoice
      · simp [Function.update]
      · simp only [PerfectInfoTree.PureStrategy.childDecision_decision,
          PerfectInfoTree.expectedPayoff_decision]
        have h1 : (Function.update entryThreat ⟨0, hi⟩ s' 1).childDecision true =
            (entryThreat 1).childDecision true := by
          simp [Function.update]
        dsimp only [entryThreat] at h1 ⊢
        rw [h1, PerfectInfoTree.PureStrategy.childDecision_decision,
          PerfectInfoTree.PureStrategy.headChoice_decision]
        simp
    | ⟨1, hi⟩ =>
      simp only [PerfectInfoTree.toCostGame_cost, neg_le_neg_iff]
      rw [PerfectInfoTree.expectedPayoff_decision, PerfectInfoTree.expectedPayoff_decision]
      have h0 : (Function.update entryThreat ⟨1, hi⟩ s' 0).headChoice = false := by
        have hne : (0 : Fin 2) ≠ ⟨1, hi⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
        rw [Function.update_of_ne hne]
        simp [entryThreat]
      have h0' : (entryThreat 0).headChoice = false := by
        simp [entryThreat]
      rw [h0, h0']
      simp [Function.update]
  · intro hspe
    exact absurd (entryTree_unique_spe.2.1 entryThreat hspe) (by
      intro heq
      have hhc := congrArg PerfectInfoTree.PureStrategy.headChoice (congrFun heq 0)
      simp at hhc)

/-! ### 2. Chance nodes can cause continuation ties despite distinct leaf payoffs -/

private theorem fairCoin_isMixed : IsMixedStrategy (fun _ : Bool => (1 / 2 : ℝ)) :=
  isMixedStrategy_iff.2 ⟨fun _ => by norm_num, by norm_num⟩

/-- Deterministic-leaf game with a chance move in each branch: all 4 leaves have pairwise
distinct payoffs, yet both root actions yield expected payoff `2` to player `0`. -/
@[reducible] noncomputable def chanceTieTree : PerfectInfoTree (Fin 2) :=
  .decision 0 fun
    | false =>
      .chance (fun _ : Bool => (1 / 2 : ℝ)) fairCoin_isMixed fun
        | false => .leaf ![4, 1]
        | true => .leaf ![0, 2]
    | true =>
      .chance (fun _ : Bool => (1 / 2 : ℝ)) fairCoin_isMixed fun
        | false => .leaf ![3, 4]
        | true => .leaf ![1, 5]

/-- Pure strategy profile for `chanceTieTree` picking root branch `choice0 : Bool`. -/
@[reducible] noncomputable def chanceTieStrat (choice0 : Bool) :
    ∀ i : Fin 2, PerfectInfoTree.PureStrategy i chanceTieTree :=
  fun _ => .decision (fun _ => choice0) fun
    | false => .chance fun
        | false => .leaf
        | true => .leaf
    | true => .chance fun
        | false => .leaf
        | true => .leaf

theorem chanceTieTree_hasDistinctLeafPayoffs : chanceTieTree.HasDistinctLeafPayoffs := by
  intro z₁ z₂ hne i
  rcases z₁ with _ | ⟨b₁, sub₁⟩ | ⟨⟩
  rcases z₂ with _ | ⟨b₂, sub₂⟩ | ⟨⟩
  cases b₁ <;> cases b₂
  · rcases sub₁ with _ | _ | ⟨c₁, l₁⟩
    rcases sub₂ with _ | _ | ⟨c₂, l₂⟩
    cases c₁ <;> cases c₂ <;> cases l₁ <;> cases l₂
    · exact absurd rfl hne
    · fin_cases i <;> simp
    · fin_cases i <;> simp
    · exact absurd rfl hne
  · rcases sub₁ with _ | _ | ⟨c₁, l₁⟩
    rcases sub₂ with _ | _ | ⟨c₂, l₂⟩
    cases c₁ <;> cases c₂ <;> cases l₁ <;> cases l₂ <;> fin_cases i <;> simp
  · rcases sub₁ with _ | _ | ⟨c₁, l₁⟩
    rcases sub₂ with _ | _ | ⟨c₂, l₂⟩
    cases c₁ <;> cases c₂ <;> cases l₁ <;> cases l₂ <;> fin_cases i <;> simp
  · rcases sub₁ with _ | _ | ⟨c₁, l₁⟩
    rcases sub₂ with _ | _ | ⟨c₂, l₂⟩
    cases c₁ <;> cases c₂ <;> cases l₁ <;> cases l₂
    · exact absurd rfl hne
    · fin_cases i <;> simp
    · fin_cases i <;> simp
    · exact absurd rfl hne

theorem chanceTieStrat_isPureSPE (b : Bool) : chanceTieTree.IsPureSPE (chanceTieStrat b) := by
  rw [PerfectInfoTree.isPureSPE_iff_oneShot]
  refine ⟨fun a => ?_, fun br => ?_⟩
  · dsimp only [chanceTieStrat]
    rw [PerfectInfoTree.PureStrategy.headChoice_decision]
    cases b <;> cases a <;>
      simp [PerfectInfoTree.PureStrategy.childDecision_decision] <;> norm_num
  · cases br <;> intro c <;> cases c <;> trivial

theorem chanceTieTree_not_hasNoContinuationTies : ¬ chanceTieTree.HasNoContinuationTies := by
  intro htie
  have heq : chanceTieStrat false = chanceTieStrat true := by
    rw [PerfectInfoTree.eq_backwardInduction_of_isPureSPE htie (chanceTieStrat_isPureSPE false),
      PerfectInfoTree.eq_backwardInduction_of_isPureSPE htie (chanceTieStrat_isPureSPE true)]
  have hhc := congrArg PerfectInfoTree.PureStrategy.headChoice (congrFun heq 0)
  simp [chanceTieStrat] at hhc

/-! ### 3. Imperfect information, sequence form, and Kuhn's theorem -/

/-- Information sets for `seqGame`: player `false` acts at `false` (Stay/Play) and `true` (L/R);
player `true` acts at `()` without observing player `false`'s L/R choice. -/
abbrev seqH : Bool → Type
  | false => Bool
  | true => Unit

instance (i : Bool) : Fintype (seqH i) := by cases i <;> infer_instance
instance (i : Bool) : DecidableEq (seqH i) := by cases i <;> infer_instance

/-- Actions in `seqGame`: binary at every information set. -/
abbrev seqAct : ∀ i : Bool, seqH i → Type := fun _ _ => Bool

instance (i : Bool) (h : seqH i) : Fintype (seqAct i h) := by
  dsimp [seqAct]; infer_instance
instance (i : Bool) (h : seqH i) : DecidableEq (seqAct i h) := by
  dsimp [seqAct]; infer_instance
instance (i : Bool) (h : seqH i) : Nonempty (seqAct i h) := by
  dsimp [seqAct]; exact ⟨false⟩

/-- Two-player imperfect-information extensive game with perfect recall ([vonStengel2007], §3.7).
Player `false` moves `Stay` (`false`) for payoff `(1, 1)` or `Play` (`true`), then players
`false` and `true` play simultaneous matching pennies with payoffs `(2, 0)` on match and `(0, 2)`
on mismatch. -/
abbrev seqGame : ExtensiveTree Bool seqH seqAct :=
  .decision false (false : Bool) fun
    | false => .leaf (fun _ => 1)
    | true =>
      .decision false (true : Bool) fun a₁ =>
        .decision true () fun a₂ =>
          .leaf (fun
            | false => if a₁ == a₂ then 2 else 0
            | true => if a₁ == a₂ then 0 else 2)

private theorem seqGame_perfectRecall_false : seqGame.PerfectRecall false := by
  intro h v₁ v₂ hv₁ hv₂
  cases h
  · rcases v₁ with _ | ⟨⟩ | ⟨_ | _, sub₁⟩
    · rcases v₂ with _ | ⟨⟩ | ⟨_ | _, sub₂⟩
      · rfl
      · cases sub₂
        simp at hv₂
      · rcases sub₂ with _ | ⟨⟩ | ⟨c₂, sub₂'⟩
        · simp at hv₂
        · rcases sub₂' with _ | ⟨⟩ | ⟨d₂, sub₂''⟩
          · simp at hv₂
          · cases sub₂''
            simp at hv₂
    · cases sub₁
      simp at hv₁
    · rcases sub₁ with _ | ⟨⟩ | ⟨c₁, sub₁'⟩
      · simp at hv₁
      · rcases sub₁' with _ | ⟨⟩ | ⟨d₁, sub₁''⟩
        · simp at hv₁
        · cases sub₁''
          simp at hv₁
  · rcases v₁ with _ | ⟨⟩ | ⟨_ | _, sub₁⟩
    · simp at hv₁
    · cases sub₁
      simp at hv₁
    · rcases v₂ with _ | ⟨⟩ | ⟨_ | _, sub₂⟩
      · simp at hv₂
      · cases sub₂
        simp at hv₂
      · rcases sub₁ with _ | ⟨⟩ | ⟨c₁, sub₁'⟩
        · rcases sub₂ with _ | ⟨⟩ | ⟨c₂, sub₂'⟩
          · rfl
          · rcases sub₂' with _ | ⟨⟩ | ⟨d₂, sub₂''⟩
            · simp at hv₂
            · cases sub₂''
              simp at hv₂
        · rcases sub₁' with _ | ⟨⟩ | ⟨d₁, sub₁''⟩
          · simp at hv₁
          · cases sub₁''
            simp at hv₁

private theorem seqGame_perfectRecall_true : seqGame.PerfectRecall true := by
  intro h v₁ v₂ hv₁ hv₂
  cases h
  have hseq : ∀ (v : Node seqGame), v.IsDecisionOf true () → v.playerSeq true = [] := by
    intro v hv
    rcases v with _ | ⟨⟩ | ⟨_ | _, sub⟩
    · simp at hv
    · cases sub
      simp at hv
    · rcases sub with _ | ⟨⟩ | ⟨c, sub'⟩
      · simp at hv
      · rcases sub' with _ | ⟨⟩ | ⟨d, sub''⟩
        · rfl
        · cases sub''
          simp at hv
  rw [hseq v₁ hv₁, hseq v₂ hv₂]

/-- Concrete mixed strategy for player `false`: weights `1/2` on `(Stay, L)`, `0` on `(Stay, R)`,
`1/6` on `(Play, L)`, `1/3` on `(Play, R)`. -/
noncomputable def seqMixed : PureStrategy seqH seqAct false → ℝ := fun s =>
  if !s false then if !s true then 1 / 2 else 0
  else if !s true then 1 / 6 else 1 / 3

private theorem sum_bool_fun_cases (P : (Bool → Bool) → ℝ) :
    (∑ s : Bool → Bool, P s) =
      P (fun _ => false) + P (fun b => b) + P (fun b => !b) + P (fun _ => true) := by
  have huniv : (univ : Finset (Bool → Bool)) =
      {(fun _ => false), (fun b => b), (fun b => !b), (fun _ => true)} := by
    ext f
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    cases hf0 : f false <;> cases hf1 : f true
    · exact Or.inl (funext fun b => by cases b <;> assumption)
    · exact Or.inr (Or.inl (funext fun b => by cases b <;> assumption))
    · exact Or.inr (Or.inr (Or.inl (funext fun b => by cases b <;> assumption)))
    · exact Or.inr (Or.inr (Or.inr (funext fun b => by cases b <;> assumption)))
  rw [huniv]
  rw [Finset.sum_insert (by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => Bool.false_ne_true (congrFun h true),
      fun h => Bool.false_ne_true (congrFun h false),
      fun h => Bool.false_ne_true (congrFun h false)⟩)]
  rw [Finset.sum_insert (by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => Bool.false_ne_true (congrFun h false),
      fun h => Bool.false_ne_true (congrFun h false)⟩)]
  rw [Finset.sum_insert (by
    simp only [mem_singleton]
    exact fun h => Bool.false_ne_true (congrFun h true))]
  rw [Finset.sum_singleton]
  ring

theorem seqMixed_isMixed : IsMixedStrategy seqMixed := by
  refine isMixedStrategy_iff.2 ⟨fun s => ?_, ?_⟩
  · dsimp [seqMixed]
    cases s false <;> cases s true <;> norm_num
  · change (∑ s : Bool → Bool, seqMixed s) = 1
    rw [sum_bool_fun_cases]
    norm_num [seqMixed]

/-- Player `false`'s strategies `(Stay, L)` and `(Stay, R)` differ at `true`, yet agree in the
reduced strategic form (`ReducedEquiv`). -/
theorem seqGame_reducedEquiv_stay :
    seqGame.ReducedEquiv false (fun _ => false) (fun b => b) := by
  rw [reducedEquiv_iff_agree_on_reachable seqGame_perfectRecall_false]
  intro h _ hm
  cases h
  · rfl
  · exfalso
    have hv : (Node.decision (true : Bool) (Node.here (T := _)) : Node seqGame).IsDecisionOf
        false (true : Bool) := rfl
    have hinf := seqGame_perfectRecall_false.playerSeq_eq_infoSeq hv
    rw [← hinf] at hm
    have hp := hm ⟨false, true⟩ (by simp [Node.playerSeq])
    simp at hp

/-- Under `seqGame_reducedEquiv_stay`, `(Stay, L)` and `(Stay, R)` yield identical payoffs
against any opponent strategy (`evalPure_eq_of_reducedEquiv`), and the corresponding pure mixed
strategies are realization-equivalent (`realizationEquivMixed_iff_mixedToRealizationPlan_eq`). -/
theorem seqGame_reduced_and_prop311 :
    (∀ s : ∀ j, PureStrategy seqH seqAct j, ∀ k,
      seqGame.evalPure (Function.update s false fun _ => false) k =
        seqGame.evalPure (Function.update s false fun b => b) k) ∧
    seqGame.RealizationEquivMixed false
      (Pi.single (fun _ : Bool => false) (1 : ℝ))
      (Pi.single (fun b : Bool => b) (1 : ℝ)) := by
  refine ⟨fun s k => evalPure_eq_of_reducedEquiv seqGame_reducedEquiv_stay s k, ?_⟩
  have hpos : seqGame.HasPositiveChance := by
    intro b
    cases b
    · trivial
    · intro a₁ a₂
      trivial
  have hnr : ∀ j ≠ false, seqGame.NoRepeatedInfoSet j := by
    intro j hj
    cases j
    · exact absurd rfl hj
    · exact seqGame_perfectRecall_true.noRepeatedInfoSet
  rw [realizationEquivMixed_iff_mixedToRealizationPlan_eq hpos hnr]
  rw [← pureToRealizationPlan_eq_mixedToRealizationPlan,
    ← pureToRealizationPlan_eq_mixedToRealizationPlan]
  exact seqGame_reducedEquiv_stay

open Classical in
/-- For player `false` in `seqGame`, the 2 occurring binary information sets yield `1 + 4 = 5`
realized sequences (`card_seqVar`). -/
theorem seqGame_card_seqVar : Fintype.card (SeqVar seqGame false) = 5 := by
  rw [card_seqVar seqGame_perfectRecall_false]
  have hocc : ∀ h : seqH false, seqGame.OccursInfoSet false h := by
    intro h
    cases h
    · exact ⟨Node.here, rfl⟩
    · exact ⟨Node.decision true Node.here, rfl⟩
  let e : {h : seqH false // seqGame.OccursInfoSet false h} ≃ Bool :=
    { toFun := fun h => h.val
      invFun := fun b => ⟨b, hocc b⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e _ (fun _ => Fintype.card Bool) (fun _ => rfl)]
  simp [Fintype.card_bool]

/-- Kuhn's theorem produces an explicit behavioral realization-equivalent strategy `β` for
`seqMixed`, matching its realization plan `x`, bilinear sequence-form payoffs, and separating
pure polytope vertices from strictly mixed realization plans (`isVertex_seqPolyMat_iff`). -/
theorem seqGame_kuhn_and_sequenceForm :
    let x := seqGame.mixedToRealizationPlan false seqMixed
    let β := seqGame.realizationPlanToBehavior false seqGame_perfectRecall_false x
    let βOpp : ∀ _ : seqH true, seqAct true () → ℝ := fun _ _ => 1 / 2
    let profB : ∀ i, ∀ h : seqH i, seqAct i h → ℝ := fun
      | false => β
      | true => βOpp
    let profM : ∀ i, PureStrategy seqH seqAct i → ℝ := fun
      | false => seqMixed
      | true => behaviorToMixed βOpp
    seqGame.IsRealizationPlan false x ∧
      IsBehaviorStrategy β ∧
      seqGame.RealizationEquivMixedBehavior false seqMixed β ∧
      β false false = 1 / 2 ∧
      β true false = 1 / 3 ∧
      β true true = 2 / 3 ∧
      seqGame.evalBehavior profB false = 1 ∧
      seqGame.evalMixed profM false = 1 ∧
      (seqGame.behaviorToRealizationPlan false β ⬝ᵥ
        seqGame.seqPayoffMat false *ᵥ seqGame.behaviorToRealizationPlan true βOpp) = 1 ∧
      (x ⬝ᵥ seqGame.seqPayoffMat false *ᵥ seqGame.mixedToRealizationPlan true (profM true)) =
        1 ∧
      (∀ β' : ∀ h : seqH false, seqAct false h → ℝ,
        seqGame.behaviorToRealizationPlan false β' = x →
        β' false = β false ∧ β' true = β true) ∧
      Matrix.IsVertex (seqPolyMat seqGame false) (seqPolyRhs seqGame false)
        (seqGame.pureToRealizationPlan false fun _ => false) ∧
      ¬ Matrix.IsVertex (seqPolyMat seqGame false) (seqPolyRhs seqGame false) x := by
  intro x β βOpp profB profM
  have hk := kuhn_theorem seqGame_perfectRecall_false seqMixed_isMixed
  have hx : seqGame.IsRealizationPlan false x :=
    isRealizationPlan_mixedToRealizationPlan seqGame_perfectRecall_false seqMixed_isMixed
  have hv0 : (Node.here (T := seqGame)).IsDecisionOf false (false : Bool) := rfl
  have hinfo0 : seqGame.infoSeq false false = [] :=
    (seqGame_perfectRecall_false.playerSeq_eq_infoSeq hv0).symm
  have hv1 :
      (Node.decision (true : Bool) (Node.here (T := _)) : Node seqGame).IsDecisionOf false true :=
    rfl
  have hinfo1 : seqGame.infoSeq false true = [⟨false, true⟩] := by
    simpa [Node.playerSeq] using (seqGame_perfectRecall_false.playerSeq_eq_infoSeq hv1).symm
  have hnil : realizationProbMixed seqMixed [] = 1 :=
    realizationProbMixed_nil seqMixed_isMixed
  have hx1_val : realizationProbMixed seqMixed [⟨false, true⟩] = 1 / 2 := by
    rw [realizationProbMixed_def]
    change (∑ s : Bool → Bool, _) = 1 / 2
    rw [sum_bool_fun_cases]
    norm_num [seqMixed, MatchesSeq]
  have hx0f_val : realizationProbMixed seqMixed [⟨false, false⟩] = 1 / 2 := by
    rw [realizationProbMixed_def]
    change (∑ s : Bool → Bool, _) = 1 / 2
    rw [sum_bool_fun_cases]
    norm_num [seqMixed, MatchesSeq]
  have hx1f_val : realizationProbMixed seqMixed [⟨false, true⟩, ⟨true, false⟩] = 1 / 6 := by
    rw [realizationProbMixed_def]
    change (∑ s : Bool → Bool, _) = 1 / 6
    rw [sum_bool_fun_cases]
    norm_num [seqMixed, MatchesSeq]
  have hx1t_val : realizationProbMixed seqMixed [⟨false, true⟩, ⟨true, true⟩] = 1 / 3 := by
    rw [realizationProbMixed_def]
    change (∑ s : Bool → Bool, _) = 1 / 3
    rw [sum_bool_fun_cases]
    norm_num [seqMixed, MatchesSeq]
  have hh0 : seqGame.OccursInfoSet false false := ⟨_, hv0⟩
  have hh1 : seqGame.OccursInfoSet false true := ⟨_, hv1⟩
  have hpos0 : 0 < x (SeqVar.infoSeq seqGame_perfectRecall_false hh0) := by
    dsimp only [x]
    rw [ExtensiveTree.mixedToRealizationPlan_def, SeqVar.infoSeq_val, hinfo0, hnil]
    norm_num
  have hpos1 : 0 < x (SeqVar.infoSeq seqGame_perfectRecall_false hh1) := by
    dsimp only [x]
    rw [ExtensiveTree.mixedToRealizationPlan_def, SeqVar.infoSeq_val, hinfo1, hx1_val]
    norm_num
  have hβ0f : β false false = 1 / 2 := by
    dsimp only [β]
    rw [ExtensiveTree.realizationPlanToBehavior_eq_div seqGame_perfectRecall_false hh0 hpos0 false]
    simp only [x, ExtensiveTree.mixedToRealizationPlan_def, SeqVar.infoSeq_val,
      SeqVar.infoSeqExt_val, hinfo0, List.nil_append, hnil, hx0f_val]
    norm_num
  have hβ1f : β true false = 1 / 3 := by
    dsimp only [β]
    rw [ExtensiveTree.realizationPlanToBehavior_eq_div seqGame_perfectRecall_false hh1 hpos1 false]
    simp only [x, ExtensiveTree.mixedToRealizationPlan_def, SeqVar.infoSeq_val,
      SeqVar.infoSeqExt_val, hinfo1, List.cons_append, List.nil_append, hx1_val, hx1f_val]
    norm_num
  have hβ1t : β true true = 2 / 3 := by
    dsimp only [β]
    rw [ExtensiveTree.realizationPlanToBehavior_eq_div seqGame_perfectRecall_false hh1 hpos1 true]
    simp only [x, ExtensiveTree.mixedToRealizationPlan_def, SeqVar.infoSeq_val,
      SeqVar.infoSeqExt_val, hinfo1, List.cons_append, List.nil_append, hx1_val, hx1t_val]
    norm_num
  have hβ0t : β false true = 1 / 2 := by
    have hsum := (hk.1 false).sum_eq_one
    rw [Fintype.sum_bool] at hsum
    change β false true + β false false = 1 at hsum
    rw [hβ0f] at hsum
    linarith
  have hevalB : seqGame.evalBehavior profB false = 1 := by
    simp only [profB, ExtensiveTree.evalBehavior, Fintype.sum_bool]
    rw [hβ0f, hβ0t, hβ1f, hβ1t]
    norm_num [βOpp]
  have hevalM : seqGame.evalMixed profM false = 1 := by
    have hβOpp : IsBehaviorStrategy βOpp := fun _ => fairCoin_isMixed
    have hprofM : profM = Function.update
        (fun j : Bool => match j with
          | false => behaviorToMixed β
          | true => behaviorToMixed βOpp : ∀ j, PureStrategy seqH seqAct j → ℝ)
        false seqMixed := by
      ext i s
      cases i <;> simp [profM, Function.update]
    rw [hprofM, hk.2.2.evalMixed_eq _ false]
    have hother :
        (∑ z : Terminal seqGame,
          (z.chanceWeight * realizationProbBehavior β (z.seq false) *
            ∏ j ∈ univ.erase false,
              realizationProbMixed ((fun j : Bool => match j with
                | false => behaviorToMixed β
                | true => behaviorToMixed βOpp : ∀ j, PureStrategy seqH seqAct j → ℝ) j)
                (z.seq j)) * z.payoff false) =
          seqGame.evalBehavior profB false := by
      rw [seqGame.evalBehavior_eq_sum_terminal profB false]
      refine sum_congr rfl fun z _ => ?_
      rw [terminalProbBehavior_eq, ← mul_prod_erase univ _ (mem_univ false)]
      congr 1
      have herase : (univ.erase false : Finset Bool) = {true} := by decide
      rw [herase, prod_singleton, prod_singleton]
      have hnodup : ((z.seq true).map Sigma.fst).Nodup :=
        seqGame_perfectRecall_true.noRepeatedInfoSet z
      rw [realizationProbMixed_behaviorToMixed hβOpp hnodup]
      simp [profB]
      ring
    rw [hother, hevalB]
  have hbilinB :
      (seqGame.behaviorToRealizationPlan false β ⬝ᵥ
        seqGame.seqPayoffMat false *ᵥ seqGame.behaviorToRealizationPlan true βOpp) = 1 := by
    have hb := evalBehavior_eq_seqPayoffMat seqGame profB false
    change seqGame.evalBehavior profB false =
      seqGame.behaviorToRealizationPlan false β ⬝ᵥ
        seqGame.seqPayoffMat false *ᵥ seqGame.behaviorToRealizationPlan true βOpp at hb
    rw [hevalB] at hb
    exact hb.symm
  have hbilin :
      (x ⬝ᵥ seqGame.seqPayoffMat false *ᵥ seqGame.mixedToRealizationPlan true (profM true)) =
        1 := by
    have hm := evalMixed_eq_seqPayoffMat seqGame profM false
    have hmx0 : seqGame.mixedToRealizationPlan false (profM false) = x := by
      simp [profM, x]
    rw [hmx0, hevalM] at hm
    exact hm.symm
  have huniqB :
      ∀ β' : ∀ h : seqH false, seqAct false h → ℝ,
        seqGame.behaviorToRealizationPlan false β' = x →
        β' false = β false ∧ β' true = β true := fun β' hreal =>
    ⟨realizationPlanToBehavior_unique seqGame_perfectRecall_false hreal hh0 hpos0,
     realizationPlanToBehavior_unique seqGame_perfectRecall_false hreal hh1 hpos1⟩
  have hvtx_pure : Matrix.IsVertex (seqPolyMat seqGame false) (seqPolyRhs seqGame false)
      (seqGame.pureToRealizationPlan false fun _ => false) :=
    (isVertex_seqPolyMat_iff seqGame_perfectRecall_false _).2 ⟨fun _ => false, rfl⟩
  have hnot_vtx_x : ¬ Matrix.IsVertex (seqPolyMat seqGame false) (seqPolyRhs seqGame false) x := by
    intro hvtx
    obtain ⟨s, hs⟩ := (isVertex_seqPolyMat_iff seqGame_perfectRecall_false x).1 hvtx
    let σ1 : SeqVar seqGame false := SeqVar.infoSeqExt seqGame_perfectRecall_false hh0 true
    have hval := congrFun hs σ1
    have hlhs : x σ1 = 1 / 2 := by
      dsimp only [x]
      rw [ExtensiveTree.mixedToRealizationPlan_def, SeqVar.infoSeqExt_val, hinfo0, List.nil_append,
        hx1_val]
    rw [ExtensiveTree.pureToRealizationPlan_def, SeqVar.infoSeqExt_val, hinfo0,
      List.nil_append, hlhs] at hval
    split_ifs at hval <;> norm_num at hval
  refine ⟨hx, hk.1, hk.2.2, hβ0f, hβ1f, hβ1t, hevalB, hevalM, hbilinB, hbilin, huniqB,
    hvtx_pure, hnot_vtx_x⟩

/-! ### 4. Imperfect-recall counterexample to Kuhn's theorem -/

/-- Information sets for `forgetfulGame`. -/
abbrev forgetfulH : Unit → Type := fun _ => Bool

/-- Actions for `forgetfulGame`. -/
abbrev forgetfulAct : ∀ i : Unit, forgetfulH i → Type := fun _ _ => Bool

/-- Classic one-player imperfect-recall counterexample to Kuhn's theorem: at root information set
`false` the player picks `false`/`true`, then at second information set `true` forgets the first
choice and picks `false`/`true`. Payoff is `1` when the two choices agree and `0` otherwise. -/
abbrev forgetfulGame : ExtensiveTree Unit forgetfulH forgetfulAct :=
  .decision () false fun a₀ =>
    .decision () true fun a₁ =>
      .leaf fun _ => if a₀ == a₁ then 1 else 0

theorem forgetfulGame_not_perfectRecall : ¬ forgetfulGame.PerfectRecall () := by
  intro hpr
  have hv₁ : (Node.decision false (Node.here (T := _)) : Node forgetfulGame).IsDecisionOf () true :=
    rfl
  have hv₂ : (Node.decision true (Node.here (T := _)) : Node forgetfulGame).IsDecisionOf () true :=
    rfl
  have heq := hpr hv₁ hv₂
  simp [Node.playerSeq] at heq

theorem forgetfulGame_noRepeatedInfoSet : forgetfulGame.NoRepeatedInfoSet () := by
  intro z
  rcases z with _ | ⟨⟩ | ⟨a₀, sub⟩
  rcases sub with _ | ⟨⟩ | ⟨a₁, leaf⟩
  cases leaf
  simp

/-- Mixed strategy `½(false, false) + ½(true, true)` in `forgetfulGame`. -/
noncomputable def forgetfulMixed : PureStrategy forgetfulH forgetfulAct () → ℝ :=
  fun s => if s false == s true then 1 / 2 else 0

theorem forgetfulMixed_isMixed : IsMixedStrategy forgetfulMixed := by
  refine isMixedStrategy_iff.2 ⟨fun s => ?_, ?_⟩
  · dsimp [forgetfulMixed]
    split_ifs <;> norm_num
  · change (∑ s : Bool → Bool, forgetfulMixed s) = 1
    rw [sum_bool_fun_cases]
    norm_num [forgetfulMixed]

/-- Perfect recall cannot be dropped in Kuhn's theorem: no behavior strategy is
realization-equivalent to `forgetfulMixed` in `forgetfulGame`. -/
theorem forgetfulGame_no_realizationEquiv_behavior :
    ¬ ∃ β : ∀ h : forgetfulH (), forgetfulAct () h → ℝ,
      IsBehaviorStrategy β ∧ forgetfulGame.RealizationEquivMixedBehavior () forgetfulMixed β := by
  rintro ⟨β, _, heq⟩
  let s₀ : ∀ _ : Unit, PureStrategy forgetfulH forgetfulAct () := fun _ _ => false
  let zff : Terminal forgetfulGame := .decision false (.decision false .leaf)
  let zft : Terminal forgetfulGame := .decision false (.decision true .leaf)
  let ztf : Terminal forgetfulGame := .decision true (.decision false .leaf)
  let ztt : Terminal forgetfulGame := .decision true (.decision true .leaf)
  have eq_of_z : ∀ z : Terminal forgetfulGame,
      realizationProbMixed forgetfulMixed (z.seq ()) = realizationProbBehavior β (z.seq ()) := by
    intro z
    have h := heq s₀ z
    rw [terminalProbWithFactor_def, terminalProbWithFactor_def] at h
    have hcw : z.chanceWeight = 1 := by
      rcases z with _ | ⟨⟩ | ⟨a₀, sub⟩
      rcases sub with _ | ⟨⟩ | ⟨a₁, leaf⟩
      cases leaf
      rfl
    have herase : (univ.erase () : Finset Unit) = ∅ := by decide
    simp only [hcw, one_mul, herase, Finset.prod_empty, mul_one] at h
    exact h
  have hff : (1 / 2 : ℝ) = β false false * β true false := by
    have h := eq_of_z zff
    rw [realizationProbMixed_def] at h
    change (∑ s : Bool → Bool, _) = _ at h
    rw [sum_bool_fun_cases] at h
    simp only [zff, Terminal.seq_decision_self, Terminal.seq_leaf] at h
    simp only [realizationProbBehavior_cons, realizationProbBehavior_nil, mul_one,
      forgetfulMixed] at h
    norm_num at h
    exact h
  have hft : (0 : ℝ) = β false false * β true true := by
    have h := eq_of_z zft
    rw [realizationProbMixed_def] at h
    change (∑ s : Bool → Bool, _) = _ at h
    rw [sum_bool_fun_cases] at h
    simp only [zft, Terminal.seq_decision_self, Terminal.seq_leaf] at h
    simp only [realizationProbBehavior_cons, realizationProbBehavior_nil, mul_one,
      forgetfulMixed] at h
    norm_num at h
    rcases h with h0 | h0 <;> simp [h0]
  have htf : (0 : ℝ) = β false true * β true false := by
    have h := eq_of_z ztf
    rw [realizationProbMixed_def] at h
    change (∑ s : Bool → Bool, _) = _ at h
    rw [sum_bool_fun_cases] at h
    simp only [ztf, Terminal.seq_decision_self, Terminal.seq_leaf] at h
    simp only [realizationProbBehavior_cons, realizationProbBehavior_nil, mul_one,
      forgetfulMixed] at h
    norm_num at h
    rcases h with h0 | h0 <;> simp [h0]
  have htt : (1 / 2 : ℝ) = β false true * β true true := by
    have h := eq_of_z ztt
    rw [realizationProbMixed_def] at h
    change (∑ s : Bool → Bool, _) = _ at h
    rw [sum_bool_fun_cases] at h
    simp only [ztt, Terminal.seq_decision_self, Terminal.seq_leaf] at h
    simp only [realizationProbBehavior_cons, realizationProbBehavior_nil, mul_one,
      forgetfulMixed] at h
    norm_num at h
    exact h
  have hcontra : (1 / 4 : ℝ) = 0 := by
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ = (β false false * β true false) * (β false true * β true true) := by rw [← hff, ← htt]
      _ = (β false false * β true true) * (β false true * β true false) := by ring
      _ = 0 * 0 := by rw [← hft, ← htf]
      _ = 0 := by norm_num
  norm_num at hcontra

/-! ### 5. Zero-sum sequence-form LP optimality witnesses -/

/-- Single information set per player for the 2-action zero-sum LP witnesses. -/
abbrev zeroSumLpH : Bool → Type := fun _ => Unit

/-- Binary actions at every information set for the 2-action zero-sum LP witnesses. -/
abbrev zeroSumLpAct : ∀ i : Bool, zeroSumLpH i → Type := fun _ _ => Bool

/-- Zero-payoff 2-action extensive-form tree: player `false` picks `false` or `true`, both yielding
payoff `(0, 0)`. -/
abbrev zeroSumTieTree : ExtensiveTree Bool zeroSumLpH zeroSumLpAct :=
  .decision false () fun _ => .leaf (fun _ => 0)

/-- Asymmetric 2-action zero-sum tree: player `false` picks `false` for payoff `(1, -1)` or `true`
for payoff `(0, 0)`. -/
abbrev zeroSumChoiceTree : ExtensiveTree Bool zeroSumLpH zeroSumLpAct :=
  .decision false () fun a => .leaf fun i =>
    match a, i with
    | false, false => 1
    | false, true => -1
    | true, _ => 0

private theorem decision_leaf_perfectRecall (pay : Bool → Bool → ℝ) :
    ∀ i, (ExtensiveTree.decision (H := zeroSumLpH) (Act := zeroSumLpAct) false ()
      fun a => .leaf (pay a)).PerfectRecall i := by
  intro i h v₁ v₂ hv₁ hv₂
  cases i
  · rcases v₁ with _ | ⟨⟩ | ⟨_, s₁⟩
    · rcases v₂ with _ | ⟨⟩ | ⟨_, s₂⟩
      · rfl
      · cases s₂; simp at hv₂
    · cases s₁; simp at hv₁
  · rcases v₁ with _ | ⟨⟩ | ⟨_, s₁⟩
    · simp at hv₁
    · cases s₁; simp at hv₁

private theorem decision_leaf_seqVar_true_eq_nil (pay : Bool → Bool → ℝ)
    (τ : SeqVar (ExtensiveTree.decision (H := zeroSumLpH) (Act := zeroSumLpAct) false ()
      fun a => .leaf (pay a)) true) :
    τ = SeqVar.nil _ true := by
  obtain ⟨z, rem, hz⟩ := τ.property
  rcases z with _ | ⟨⟩ | ⟨_, l⟩
  cases l
  change τ.val ++ rem = [] at hz
  exact Subtype.ext (List.append_eq_nil_iff.1 hz).1

private theorem decision_leaf_infoSeq_false (pay : Bool → Bool → ℝ) :
    (ExtensiveTree.decision (H := zeroSumLpH) (Act := zeroSumLpAct) false ()
      fun a => .leaf (pay a)).infoSeq false () = [] := by
  have hpr := decision_leaf_perfectRecall pay false
  simpa [Node.playerSeq] using (hpr.playerSeq_eq_infoSeq (v := Node.here) rfl).symm

open Classical in
/-- Positive witness: on `zeroSumTieTree`, both distinct primal-optimal realization plans `x₁`
(playing `false`) and `x₂` (playing `true`) paired with `y` are certified as sequence-form Nash
equilibria with payoff `0`, exercising `seq_weak_duality_lower`, `dotProduct_le`, `le_dotProduct`,
the universal clause of `exists_seq_lp_minimax`, `isSeqNash_of_seq_lp_eq`, and both directions of
`isSeqNash_iff_exists_seq_lp_optimal`. -/
theorem zeroSumTieTree_both_optimal_isSeqNash :
    let x₁ := zeroSumTieTree.pureToRealizationPlan false (fun _ => false)
    let x₂ := zeroSumTieTree.pureToRealizationPlan false (fun _ => true)
    let y := zeroSumTieTree.pureToRealizationPlan true (fun _ => false)
    x₁ ≠ x₂ ∧
      zeroSumTieTree.IsSeqNash x₁ y ∧
      zeroSumTieTree.IsSeqNash x₂ y ∧
      x₁ ⬝ᵥ (zeroSumTieTree.seqPayoffMat false *ᵥ y) = 0 ∧
      x₂ ⬝ᵥ (zeroSumTieTree.seqPayoffMat false *ᵥ y) = 0 := by
  intro x₁ x₂ y
  have hpr : ∀ i, zeroSumTieTree.PerfectRecall i := decision_leaf_perfectRecall _
  have hzs : zeroSumTieTree.IsZeroSum := fun z => by
    rcases z with _ | ⟨⟩ | ⟨_, l⟩
    cases l
    norm_num
  have hA0 : zeroSumTieTree.seqPayoffMat false = 0 := by
    ext σ₀ σ₁
    rw [seqPayoffMat_apply]
    exact sum_eq_zero fun z _ => by
      rcases z with _ | ⟨⟩ | ⟨_, l⟩
      cases l
      simp
  have hx₁ : zeroSumTieTree.IsRealizationPlan false x₁ :=
    isRealizationPlan_pureToRealizationPlan (hpr false) _
  have hx₂ : zeroSumTieTree.IsRealizationPlan false x₂ :=
    isRealizationPlan_pureToRealizationPlan (hpr false) _
  have hy : zeroSumTieTree.IsRealizationPlan true y :=
    isRealizationPlan_pureToRealizationPlan (hpr true) _
  let q₀ : Option {h : zeroSumLpH true // zeroSumTieTree.OccursInfoSet true h} → ℝ := 0
  let p₀ : Option {h : zeroSumLpH false // zeroSumTieTree.OccursInfoSet false h} → ℝ := 0
  have hq₁ : (seqMat zeroSumTieTree true)ᵀ *ᵥ q₀ ≤
      (zeroSumTieTree.seqPayoffMat false)ᵀ *ᵥ x₁ := by
    simp [q₀, hA0]
  have hq₂ : (seqMat zeroSumTieTree true)ᵀ *ᵥ q₀ ≤
      (zeroSumTieTree.seqPayoffMat false)ᵀ *ᵥ x₂ := by
    simp [q₀, hA0]
  have hp : zeroSumTieTree.seqPayoffMat false *ᵥ y ≤
      (seqMat zeroSumTieTree false)ᵀ *ᵥ p₀ := by
    simp [p₀, hA0]
  have _ : q₀ none ≤ x₁ ⬝ᵥ (zeroSumTieTree.seqPayoffMat false *ᵥ y) :=
    ExtensiveTree.IsZeroSum.seq_weak_duality_lower hy hq₁
  have _ : x₁ ⬝ᵥ (zeroSumTieTree.seqPayoffMat false *ᵥ y) ≤ p₀ none := hx₁.dotProduct_le hp
  have _ : q₀ none ≤ y ⬝ᵥ ((zeroSumTieTree.seqPayoffMat false)ᵀ *ᵥ x₁) := hy.le_dotProduct hq₁
  obtain ⟨v, _, _, _, _, _, _, _, _, _, _, _, _, hmaxV, hminV, hall⟩ :=
    hzs.exists_seq_lp_minimax hpr
  have hv0 : v = 0 := by
    have hle : (0 : ℝ) ≤ v := hmaxV.2 ⟨(x₁, q₀), ⟨hx₁, hq₁⟩, rfl⟩
    have hge : v ≤ 0 := hminV.2 ⟨(y, p₀), ⟨hy, hp⟩, rfl⟩
    linarith
  have h1 := hall x₁ y q₀ p₀ hx₁ hy hq₁ hp hv0.symm hv0.symm
  have h2_eq := hzs.isSeqNash_of_seq_lp_eq hpr hx₂ hy hq₂ hp rfl
  have h1_nash : zeroSumTieTree.IsSeqNash x₁ y :=
    (hzs.isSeqNash_iff_exists_seq_lp_optimal hpr x₁ y).2
      ((hzs.isSeqNash_iff_exists_seq_lp_optimal hpr x₁ y).1 h1.1)
  have hq₀v : v = q₀ none := hv0
  have hp₀v : v = p₀ none := hv0
  have h2_nash : zeroSumTieTree.IsSeqNash x₂ y :=
    (hzs.isSeqNash_iff_exists_seq_lp_optimal hpr x₂ y).2
      ⟨⟨q₀, hx₂, hq₂, hq₀v ▸ hmaxV⟩, ⟨p₀, hy, hp, hp₀v ▸ hminV⟩⟩
  have hne : x₁ ≠ x₂ := by
    intro heq
    have hocc : zeroSumTieTree.OccursInfoSet false () := ⟨Node.here, rfl⟩
    let σ := SeqVar.infoSeqExt (hpr false) hocc false
    have hval := congrFun heq σ
    simp only [x₁, x₂, σ, ExtensiveTree.pureToRealizationPlan_def, SeqVar.infoSeqExt_val,
      decision_leaf_infoSeq_false, List.nil_append, MatchesSeq] at hval
    norm_num at hval
  exact ⟨hne, h1_nash, h2_nash, h1.2.trans hv0, h2_eq.2⟩

private theorem zeroSumChoiceTree_isZeroSum : zeroSumChoiceTree.IsZeroSum := fun z => by
  rcases z with _ | ⟨⟩ | ⟨a, l⟩
  cases a <;> cases l <;> norm_num

open Classical in
private theorem zeroSumChoiceTree_dual_feasible :
    let y := zeroSumChoiceTree.pureToRealizationPlan true (fun _ => false)
    let p : Option {h : zeroSumLpH false // zeroSumChoiceTree.OccursInfoSet false h} → ℝ :=
      fun _ => 1
    zeroSumChoiceTree.seqPayoffMat false *ᵥ y ≤ (seqMat zeroSumChoiceTree false)ᵀ *ᵥ p := by
  intro y p σ
  have hpr : zeroSumChoiceTree.PerfectRecall false := decision_leaf_perfectRecall _ false
  have hocc : zeroSumChoiceTree.OccursInfoSet false () := ⟨Node.here, rfl⟩
  have hinfo : zeroSumChoiceTree.infoSeq false () = [] := decision_leaf_infoSeq_false _
  have hE : ((seqMat zeroSumChoiceTree false)ᵀ *ᵥ p) σ = if σ.val = [] then 0 else 1 := by
    have huniv :
        (univ : Finset {h : zeroSumLpH false // zeroSumChoiceTree.OccursInfoSet false h}) =
          {⟨(), hocc⟩} := by
      ext ⟨h, hh⟩
      cases h
      simp
    rw [Matrix.mulVec, dotProduct, Fintype.sum_option, huniv, sum_singleton]
    simp only [Matrix.transpose_apply, p, mul_one, seqMat, hinfo, List.nil_append]
    by_cases hnil : σ.val = []
    · simp [hnil]
    · obtain ⟨⟨h₀, _⟩, a₀, ha₀⟩ := exists_infoSeqExt_of_seqVar_ne_nil hpr σ hnil
      cases h₀
      have hσ : σ.val = [⟨(), a₀⟩] := by
        simpa [SeqVar.infoSeqExt_val, hinfo] using congrArg Subtype.val ha₀
      simp [hσ]
  rw [hE, Matrix.mulVec, dotProduct, sum_eq_single (SeqVar.nil zeroSumChoiceTree true)
    (fun τ _ hne => absurd (decision_leaf_seqVar_true_eq_nil _ τ) hne)
    (fun h => absurd (mem_univ _) h)]
  have hy_nil : y (SeqVar.nil zeroSumChoiceTree true) = 1 := by
    simp [y, ExtensiveTree.pureToRealizationPlan_def, SeqVar.nil, MatchesSeq]
  rw [hy_nil, mul_one, seqPayoffMat_apply]
  by_cases hnil : σ.val = []
  · simp only [hnil, ↓reduceIte]
    refine (sum_eq_zero fun z _ => ?_).le
    rcases z with _ | ⟨⟩ | ⟨_, l⟩
    cases l
    simp
  · simp only [hnil, ↓reduceIte]
    refine (sum_le_sum (g := fun z : Terminal zeroSumChoiceTree =>
      if z = .decision false .leaf then (1 : ℝ) else 0) fun z _ => ?_).trans_eq (by simp)
    rcases z with _ | ⟨⟩ | ⟨a, l⟩
    cases a <;> cases l <;> simp only [↓reduceIte] <;> split_ifs <;> norm_num

open Classical in
private theorem zeroSumChoiceTree_payoff_eval (b : Bool) :
    zeroSumChoiceTree.pureToRealizationPlan false (fun _ => b) ⬝ᵥ
        (zeroSumChoiceTree.seqPayoffMat false *ᵥ
          zeroSumChoiceTree.pureToRealizationPlan true (fun _ => false)) =
      if b then 0 else 1 := by
  let β : ∀ i, ∀ h : zeroSumLpH i, zeroSumLpAct i h → ℝ := fun
    | false => pureToBehavior (fun _ => b)
    | true => pureToBehavior (fun _ => false)
  have h := evalBehavior_eq_seqPayoffMat zeroSumChoiceTree β false
  rw [← pureToRealizationPlan_eq_behaviorToRealizationPlan,
    ← pureToRealizationPlan_eq_behaviorToRealizationPlan] at h
  rw [← h]
  cases b <;> simp [β, ExtensiveTree.evalBehavior]

open Classical in
/-- Negative witness: on `zeroSumChoiceTree`, playing `true` with `q = 0` is primal-feasible and
`p = 1` is dual-feasible with strict duality gap `q none = 0 < 1 = p none`, and the suboptimal
pair fails `IsSeqNash`. -/
theorem zeroSumChoiceTree_suboptimal_not_isSeqNash :
    let xSub := zeroSumChoiceTree.pureToRealizationPlan false (fun _ => true)
    let y := zeroSumChoiceTree.pureToRealizationPlan true (fun _ => false)
    let q : Option {h : zeroSumLpH true // zeroSumChoiceTree.OccursInfoSet true h} → ℝ :=
      fun _ => 0
    let p : Option {h : zeroSumLpH false // zeroSumChoiceTree.OccursInfoSet false h} → ℝ :=
      fun _ => 1
    zeroSumChoiceTree.IsRealizationPlan false xSub ∧
      zeroSumChoiceTree.IsRealizationPlan true y ∧
      (seqMat zeroSumChoiceTree true)ᵀ *ᵥ q ≤ (zeroSumChoiceTree.seqPayoffMat false)ᵀ *ᵥ xSub ∧
      zeroSumChoiceTree.seqPayoffMat false *ᵥ y ≤ (seqMat zeroSumChoiceTree false)ᵀ *ᵥ p ∧
      q none < p none ∧
      ¬ zeroSumChoiceTree.IsSeqNash xSub y := by
  intro xSub y q p
  have hpr : ∀ i, zeroSumChoiceTree.PerfectRecall i := decision_leaf_perfectRecall _
  have hxSub : zeroSumChoiceTree.IsRealizationPlan false xSub :=
    isRealizationPlan_pureToRealizationPlan (hpr false) _
  have hxOpt : zeroSumChoiceTree.IsRealizationPlan false
      (zeroSumChoiceTree.pureToRealizationPlan false (fun _ => false)) :=
    isRealizationPlan_pureToRealizationPlan (hpr false) _
  have hy : zeroSumChoiceTree.IsRealizationPlan true y :=
    isRealizationPlan_pureToRealizationPlan (hpr true) _
  have hA_nn : ∀ σ₀ σ₁, 0 ≤ zeroSumChoiceTree.seqPayoffMat false σ₀ σ₁ := fun σ₀ σ₁ => by
    rw [seqPayoffMat_apply]
    refine sum_nonneg fun z _ => ?_
    split_ifs
    · rcases z with _ | ⟨⟩ | ⟨a, l⟩
      cases a <;> cases l <;> norm_num
    · exact le_rfl
  have hq : (seqMat zeroSumChoiceTree true)ᵀ *ᵥ q ≤
      (zeroSumChoiceTree.seqPayoffMat false)ᵀ *ᵥ xSub := by
    intro τ
    have hlhs : ((seqMat zeroSumChoiceTree true)ᵀ *ᵥ q) τ = 0 := by
      simp [q, Matrix.mulVec, dotProduct]
    rw [hlhs, Matrix.mulVec, dotProduct]
    exact sum_nonneg fun σ _ => mul_nonneg (hA_nn σ τ) (hxSub.1 σ)
  have hnotNash : ¬ zeroSumChoiceTree.IsSeqNash xSub y := by
    intro hN
    have h0 := zeroSumChoiceTree_payoff_eval true
    have h1 := zeroSumChoiceTree_payoff_eval false
    simp only [↓reduceIte, Bool.false_eq_true] at h0 h1
    linarith [hN.1.2 _ hxOpt]
  exact ⟨hxSub, hy, hq, zeroSumChoiceTree_dual_feasible, by norm_num [q, p], hnotNash⟩

open Classical in
/-- Positive contrast on `zeroSumChoiceTree`: playing `false` with `q = 1` closes the duality gap
against `p = 1` (`q none = 1 = p none`), certifying `IsSeqNash` with payoff `1` via
`isSeqNash_of_seq_lp_eq`. -/
theorem zeroSumChoiceTree_optimal_isSeqNash :
    let xOpt := zeroSumChoiceTree.pureToRealizationPlan false (fun _ => false)
    let y := zeroSumChoiceTree.pureToRealizationPlan true (fun _ => false)
    zeroSumChoiceTree.IsSeqNash xOpt y ∧
      xOpt ⬝ᵥ (zeroSumChoiceTree.seqPayoffMat false *ᵥ y) = 1 := by
  intro xOpt y
  have hpr : ∀ i, zeroSumChoiceTree.PerfectRecall i := decision_leaf_perfectRecall _
  have hxOpt : zeroSumChoiceTree.IsRealizationPlan false xOpt :=
    isRealizationPlan_pureToRealizationPlan (hpr false) _
  have hy : zeroSumChoiceTree.IsRealizationPlan true y :=
    isRealizationPlan_pureToRealizationPlan (hpr true) _
  have hτ_nil : ∀ τ : SeqVar zeroSumChoiceTree true, τ = SeqVar.nil zeroSumChoiceTree true :=
    decision_leaf_seqVar_true_eq_nil _
  let qOpt : Option {h : zeroSumLpH true // zeroSumChoiceTree.OccursInfoSet true h} → ℝ :=
    fun _ => 1
  have hqOpt : (seqMat zeroSumChoiceTree true)ᵀ *ᵥ qOpt ≤
      (zeroSumChoiceTree.seqPayoffMat false)ᵀ *ᵥ xOpt := by
    intro τ
    rw [hτ_nil τ]
    have hempty : IsEmpty {h : zeroSumLpH true // zeroSumChoiceTree.OccursInfoSet true h} :=
      ⟨fun ⟨_, v, hv⟩ => by
        rcases v with _ | ⟨⟩ | ⟨_, s⟩
        · simp at hv
        · cases s
          simp at hv⟩
    have hlhs : ((seqMat zeroSumChoiceTree true)ᵀ *ᵥ qOpt) (SeqVar.nil zeroSumChoiceTree true) =
        1 := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
      simp [qOpt, seqMat, SeqVar.nil]
    have hy_single : y = Pi.single (SeqVar.nil zeroSumChoiceTree true) (1 : ℝ) := by
      ext τ'
      rw [hτ_nil τ']
      simp [y, ExtensiveTree.pureToRealizationPlan_def, SeqVar.nil, MatchesSeq]
    have hrhs : xOpt ⬝ᵥ (zeroSumChoiceTree.seqPayoffMat false *ᵥ y) = 1 :=
      zeroSumChoiceTree_payoff_eval false
    rw [hy_single, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
      single_dotProduct, one_mul] at hrhs
    rw [hlhs, hrhs]
  exact zeroSumChoiceTree_isZeroSum.isSeqNash_of_seq_lp_eq hpr hxOpt hy hqOpt
    zeroSumChoiceTree_dual_feasible rfl

end CslibFrontierTests.GameTheory.Extensive
