/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases

/-!
# Pre-delivery unpredictability and tightness of ideal coin tossing `fcoin`

This module is **original library infrastructure** (no cited result entry) proving
information-theoretic pre-delivery unpredictability for the ideal single-bit two-party coin-tossing
functionality `fcoin` (`CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing`):

* **Pre-delivery `1 / 2` unpredictability (`coinGuessGame`,
  `succProbability_coinGuessGame_le_half`):** When committer `0` is honest (`(0 : Fin 2) ∉ C`,
  allowing `1 ∈ C`), no adversary or environment—with no resource bound on either—can guess
  `s.coin` before `deliver0` with probability above `1 / 2`.
* **Tightness (`coinGuessAttack`, `succProbability_coinGuessAttack_eq_half`):** Against
  `dummyAdversary` at `C = ∅`, `coinGuessAttack b` achieves guessing probability exactly `1 / 2`.

## Scope and model conventions

Results live in the static-corruption, pull-port UC model (`#6043`) with unbounded local
computation and no resource budget hypotheses (`IsPPT` or call bounds).

## Main definitions

* `Cslib.Crypto.Protocols.UC.coinGuessGame`: pre-delivery coin-guessing game on `fcoin`.
* `Cslib.Crypto.Protocols.UC.coinGuessAttack`: guessing strategy attaining probability `1 / 2`.

## Main results

* `Cslib.Crypto.Protocols.UC.succProbability_coinGuessGame_le_half`: information-theoretic `1 / 2`
  pre-delivery unpredictability whenever `(0 : Fin 2) ∉ C`.
* `Cslib.Crypto.Protocols.UC.succProbability_coinGuessAttack_eq_half`: tightness at `1 / 2`.

## References

* [M. Blum, *Coin Flipping by Telephone*][Blum1983]: coin-flipping ideal-functionality context.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-- Pre-delivery coin-guessing game for `fcoin`: the environment interacts with `A` and `C`, then
outputs a Boolean guess `g`, winning iff `coin = some g` while `deliv0 = false`. -/
@[expose] noncomputable def coinGuessGame {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) (κ : ℕ) : Game :=
  (Machine.closeEval do
    let s ← ProbOracleComp.sample (execMachine fcoin.toProtocol A κ C).init
    (execMachine fcoin.toProtocol A κ C).runFrom (Z κ z) s).map
    fun ⟨g, _, sF⟩ => match sF.coin with
      | some c => decide (g = c && !sF.deliv0)
      | none => false

private def flipCoinBaseState (s : CoinTossState) : CoinTossState :=
  { s with coin := s.coin.map Bool.not }

private theorem flipCoinBaseState_involutive (s : CoinTossState) :
    flipCoinBaseState (flipCoinBaseState s) = s := by
  cases s
  simp [flipCoinBaseState, Option.map_map, Function.comp_def, Bool.not_not]

private structure FcoinInputStep (x : CoinTossInput) (s s' : CoinTossState)
    (r : Option CoinTossOutput) : Prop where
  corrupt0 : s'.corrupt0 = s.corrupt0
  deliv0 : s'.deliv0 = s.deliv0
  deliv1 : s'.deliv1 = s.deliv1

private theorem fcoin_onInput_support_inv (i : Fin 2) (x : CoinTossInput) (s : CoinTossState)
    {r : Option CoinTossOutput} {s' : CoinTossState}
    (hp : (r, s') ∈ (ProbComp.eval ((fcoin.onInput i x).run s)).support) :
    FcoinInputStep x s s' r := by
  fin_cases i <;> cases x <;> simp only [fcoin, StateT.run] at hp <;>
    split_ifs at hp <;> supp_cases hp <;> exact ⟨rfl, rfl, rfl⟩

private def maskBeforeDeliv0 {α sA : Type} (res : α × (sA × CoinTossState)) :
    Option (α × Option Bool) :=
  if res.2.2.deliv0 then none else some (res.1, res.2.2.coin)

private def maskNetBeforeDeliv0 {α : Type} (res : α × CoinTossState) :
    Option (α × CoinTossState) :=
  if res.2.deliv0 then none else some res

private theorem fcoin_single_preserves_deliv0 (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ CoinTossBackdoor) (s : (fcoin.toProtocol κ C).State)
    (r : protocolSpec 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) q ×
      (fcoin.toProtocol κ C).State)
    (hr : r ∈ (Machine.closeEval (((fcoin.toProtocol κ C).handle q).run s)).support)
    (hd : s.deliv0 = true) : r.2.deliv0 = true := by
  rcases q with ⟨i, x⟩ | q <;>
    dsimp only [IdealFunctionality.toProtocol, StateT.run] at hr <;>
    rw [Machine.closeEval_sample] at hr
  · exact (fcoin_onInput_support_inv i x s hr).deliv0.trans hd
  · cases q <;>
      simp only [fcoin] at hr <;>
      supp_cases hr <;>
      dsimp only
    · exact hd
    · cases s.started0 <;> cases s.started1 <;> cases s.aborted0 <;> simp [hd]
    · cases s.aborted1 <;> cases s.corrupt0 <;> cases s.started0 <;> simp [hd]
    · cases s.corrupt1 <;> simp [hd]
    · cases s.corrupt0 <;> cases s.deliv1 <;> simp [hd]

private theorem maskNetBeforeDeliv0_of_deliv0 {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
        (RoutedNetR CoinTossOutput (Option CoinTossStatus))) α)
    (sF : CoinTossState) (hs : sF.deliv0 = true) :
    (Machine.closeEval ((corruptRouter C (fcoin.toProtocol κ C)).runFrom (liftNet prog) sF)).map
        maskNetBeforeDeliv0 =
      PMF.pure none := by
  refine PMF.map_eq_pure_iff.2 fun res hres => ?_
  have hInv := corruptRouter_invariant_of_mem_support_runFrom C (fcoin.toProtocol κ C)
    (fun a b => a.deliv0 = true → b.deliv0 = true) (fun _ h => h)
    (fun h₁ h₂ h => h₂ (h₁ h)) (fun q s r hr hd => fcoin_single_preserves_deliv0 κ C q s r hr hd)
    (liftNet prog) sF hres hs
  simp [maskNetBeforeDeliv0, hInv]

private theorem maskBeforeDeliv0_of_deliv0 {AdvQ AdvR α : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ)
    (prog : ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (sA : (A κ C).State) (sF : CoinTossState) (hs : sF.deliv0 = true) :
    (Machine.closeEval ((execMachine fcoin.toProtocol A κ C).runFrom prog (sA, sF))).map
        maskBeforeDeliv0 =
      PMF.pure none := by
  refine PMF.map_eq_pure_iff.2 fun res hres => ?_
  have hInv := execMachine_invariant_of_mem_support_runFrom fcoin.toProtocol A κ C
    (fun a b => a.deliv0 = true → b.deliv0 = true) (fun _ h => h)
    (fun h₁ h₂ h => h₂ (h₁ h)) (fun q s r hr hd => fcoin_single_preserves_deliv0 κ C q s r hr hd)
    prog (sA, sF) hres hs
  simp [maskBeforeDeliv0, hInv]

private def PreDelivInv (s : CoinTossState) : Prop :=
  s.corrupt0 = false ∧ s.deliv0 = false ∧ s.deliv1 = false

private def CoinSafeInv (s : CoinTossState) : Prop :=
  s.corrupt0 = false ∧ (s.deliv1 = true → s.deliv0 = true)

private theorem CoinSafeInv.to_preDeliv {s : CoinTossState} (hs : CoinSafeInv s)
    (hd0 : s.deliv0 = false) : PreDelivInv s :=
  ⟨hs.1, hd0, Bool.eq_false_iff.mpr fun h => absurd (hs.2 h) (by simp [hd0])⟩

private theorem eval_unifBool_bind_not {α : Type} (g : Bool → PMF α) :
    unifBool.eval.bind g = unifBool.eval.bind (fun c => g (!c)) := by
  have hxor : ∀ c : Bool, (!c) = (c ^^ true) := by decide
  simpa only [hxor] using (eval_unifBool_bind_xor true g).symm

private theorem preDeliv_onInput_eq (i : Fin 2) (x : CoinTossInput) {s : CoinTossState}
    (hd0 : s.deliv0 = false) (hd1 : s.deliv1 = false) :
    (fcoin.onInput i x s).eval =
      (fcoin.onInput i x (flipCoinBaseState s)).eval.map
        (fun p => (p.1, flipCoinBaseState p.2)) := by
  rcases s with ⟨c0, c1, st0, st1, mc, d0, d1, ab0, ab1⟩
  subst hd0 hd1
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
    simp only [fcoin, flipCoinBaseState, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]
  · cases st0 <;> cases st1 <;> cases mc
    case false.true.none =>
      simp only [↓reduceIte, Option.isNone_none, Option.map_none, Bool.and_true,
        Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      exact eval_unifBool_bind_not _
    all_goals simp [ProbComp.eval_pure, PMF.pure_map, Bool.not_not]
  · cases mc <;> simp [ProbComp.eval_pure, PMF.pure_map]
  · cases st1 <;> cases st0 <;> cases mc
    case false.true.none =>
      simp only [↓reduceIte, Option.isNone_none, Option.map_none, Bool.and_true,
        Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      exact eval_unifBool_bind_not _
    all_goals simp [ProbComp.eval_pure, PMF.pure_map, Bool.not_not]
  · cases mc <;> simp [ProbComp.eval_pure, PMF.pure_map]

private theorem fcoin_coinSafeInv_single (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ CoinTossBackdoor) (s : (fcoin.toProtocol κ C).State)
    (r : protocolSpec 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) q ×
      (fcoin.toProtocol κ C).State)
    (hr : r ∈ (Machine.closeEval (((fcoin.toProtocol κ C).handle q).run s)).support)
    (hs : CoinSafeInv s) : CoinSafeInv r.2 := by
  rcases hs with ⟨hc0, hd1⟩
  rcases q with ⟨i, x⟩ | q <;>
    dsimp only [IdealFunctionality.toProtocol, StateT.run] at hr <;>
    rw [Machine.closeEval_sample] at hr
  · have hinv := fcoin_onInput_support_inv i x s hr
    exact ⟨hinv.corrupt0.trans hc0, fun h => hinv.deliv0.trans (hd1 (hinv.deliv1 ▸ h))⟩
  · cases q <;>
      simp only [fcoin] at hr <;>
      supp_cases hr <;>
      dsimp only
    · exact ⟨hc0, hd1⟩
    · cases s.started0 <;> cases s.started1 <;> cases s.aborted0 <;> simp_all [CoinSafeInv]
    · cases s.aborted1 <;> cases s.started0 <;>
        by_cases hd0 : s.deliv0 = true <;> simp_all [CoinSafeInv]
    · cases s.corrupt1 <;> by_cases hd0 : s.deliv0 = true <;> simp_all [CoinSafeInv]
    · simp_all [CoinSafeInv]

private theorem maskNetBeforeDeliv0_sym {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
        (RoutedNetR CoinTossOutput (Option CoinTossStatus))) α)
    (sF : CoinTossState) (hs : PreDelivInv sF) :
    (Machine.closeEval ((corruptRouter C (fcoin.toProtocol κ C)).runFrom (liftNet prog) sF)).map
        maskNetBeforeDeliv0 =
      ((Machine.closeEval ((corruptRouter C (fcoin.toProtocol κ C)).runFrom (liftNet prog)
          (flipCoinBaseState sF))).map maskNetBeforeDeliv0).map
        (Option.map (Prod.map _root_.id flipCoinBaseState)) := by
  rw [closeEval_runFrom_liftNet (corruptRouter C (fcoin.toProtocol κ C)) prog sF,
    closeEval_runFrom_liftNet (corruptRouter C (fcoin.toProtocol κ C)) prog (flipCoinBaseState sF)]
  refine ProbOracleComp.runWith_mask_eq_map_of_invariant
    (fun q t =>
      Machine.closeEval (((corruptRouter C (fcoin.toProtocol κ C)).handle (.inr q)).run t))
    CoinTossState.deliv0 PreDelivInv _root_.id flipCoinBaseState flipCoinBaseState
    flipCoinBaseState_involutive (fun _ => rfl) (fun _ => rfl) flipCoinBaseState_involutive
    (fun q s _ _ _ hs hmem hd' => by
      have hs' : CoinSafeInv s := ⟨hs.1, fun h => by simp [hs.2.2] at h⟩
      rcases q with ⟨i, x⟩ | bq
      · by_cases hi : i ∈ C
        · supp_cases hmem [closeEval_corruptRouter_inr_inl_mem C (fcoin.toProtocol κ C) hi x s]
          exact (fcoin_coinSafeInv_single κ C (.inl (i, x)) s _ ‹_› hs').to_preDeliv hd'
        · supp_cases hmem
            [closeEval_corruptRouter_inr_inl_notMem C (fcoin.toProtocol κ C) hi x s]
          exact hs
      · supp_cases hmem [closeEval_corruptRouter_inr_inr C (fcoin.toProtocol κ C) bq s]
        exact (fcoin_coinSafeInv_single κ C (.inr bq) s _ ‹_› hs').to_preDeliv hd')
    (fun p s hds => by
      have h1 := maskNetBeforeDeliv0_of_deliv0 κ C p s hds
      rw [closeEval_runFrom_liftNet] at h1
      exact h1)
    (fun q s _ hpre => ?_) prog sF hs.2.1 hs
  rcases hpre with ⟨hc0, hd0, hd1⟩
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inr_inl_mem C (fcoin.toProtocol κ C) hi x s,
        closeEval_corruptRouter_inr_inl_mem C (fcoin.toProtocol κ C) hi x (flipCoinBaseState s)]
      uc_norm [PMF.map_comp, IdealFunctionality.toProtocol, StateT.run]
      rw [preDeliv_onInput_eq i x hd0 hd1]
      uc_norm [PMF.map_comp, Function.comp_def, flipCoinBaseState_involutive,
        show ∀ s : CoinTossState, (flipCoinBaseState s).deliv0 = s.deliv0 from fun _ => rfl]
    · rw [closeEval_corruptRouter_inr_inl_notMem C (fcoin.toProtocol κ C) hi x s,
        closeEval_corruptRouter_inr_inl_notMem C (fcoin.toProtocol κ C) hi x
          (flipCoinBaseState s)]
      uc_norm
      rcases s with ⟨c0, c1, st0, st1, mc, d0, d1, ab0, ab1⟩
      dsimp only at hd0
      subst hd0
      simp only [flipCoinBaseState, Option.map_map, Function.comp_def, Bool.not_not,
        Bool.false_eq_true, ↓reduceIte]
      cases mc <;> rfl
  · rw [closeEval_corruptRouter_inr_inr C (fcoin.toProtocol κ C) bq s,
      closeEval_corruptRouter_inr_inr C (fcoin.toProtocol κ C) bq (flipCoinBaseState s)]
    uc_norm [PMF.map_comp, IdealFunctionality.toProtocol, StateT.run]
    rcases s with ⟨c0, c1, st0, st1, mc, d0, d1, ab0, ab1⟩
    obtain ⟨rfl, rfl⟩ := And.intro hc0 hd0
    have hmc : (mc.map Bool.not).map Bool.not = mc := by cases mc <;> simp
    cases bq <;> dsimp only [fcoin, StateT.run, flipCoinBaseState] <;>
      simp only [ProbComp.eval_pure, PMF.pure_map, Bool.false_or, Bool.false_eq_true,
        Bool.false_and, Bool.not_false, Bool.and_true, ↓reduceIte] <;>
      (try split_ifs) <;> (try rw [hmc]) <;> rfl

private theorem execMachine_coinSafeInv {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ) (q : (Fin 2 × CoinTossInput) ⊕ AdvQ)
    (t : (execMachine fcoin.toProtocol A κ C).State)
    (r : execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR q)
    (t' : (execMachine fcoin.toProtocol A κ C).State) (ht : PreDelivInv t.2)
    (hmem : (r, t') ∈
      (Machine.closeEval (((execMachine fcoin.toProtocol A κ C).handle q).run t)).support)
    (hd' : t'.2.deliv0 = false) : PreDelivInv t'.2 := by
  have hs : CoinSafeInv t.2 := ⟨ht.1, fun h => by simp [ht.2.2] at h⟩
  rcases q with ⟨i, x⟩ | a
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem fcoin.toProtocol A κ C hi] at hmem
      exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)).2 ▸ ht
    · rw [execMachine_handle_inl_of_notMem fcoin.toProtocol A κ C hi] at hmem
      supp_cases hmem [Machine.closeEval_map]
      exact (fcoin_coinSafeInv_single _ _ _ _ _ ‹_› hs).to_preDeliv hd'
  · rw [execMachine_handle_inr fcoin.toProtocol A κ C a] at hmem
    supp_cases hmem [Machine.closeEval_map] with ⟨⟨⟨_, _⟩, _⟩, hp', hmk⟩
    cases hmk
    exact (corruptRouter_invariant_of_mem_support_runFrom C (fcoin.toProtocol κ C)
      (fun s s' => CoinSafeInv s → CoinSafeInv s') (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
      (fcoin_coinSafeInv_single κ C) _ t.2 hp' hs).to_preDeliv hd'

private theorem maskBeforeDeliv0_sym {AdvQ AdvR α : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ)
    (prog : ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (sA : (A κ C).State) (sF : CoinTossState) (hs : PreDelivInv sF) :
    (Machine.closeEval ((execMachine fcoin.toProtocol A κ C).runFrom prog (sA, sF))).map
        maskBeforeDeliv0 =
      ((Machine.closeEval ((execMachine fcoin.toProtocol A κ C).runFrom prog
          (sA, flipCoinBaseState sF))).map maskBeforeDeliv0).map
        (Option.map (Prod.map _root_.id (Option.map Bool.not))) := by
  rw [Machine.closeEval_runFrom (execMachine fcoin.toProtocol A κ C) prog (sA, sF),
    Machine.closeEval_runFrom (execMachine fcoin.toProtocol A κ C) prog (sA, flipCoinBaseState sF)]
  let flipExec : (execMachine fcoin.toProtocol A κ C).State →
      (execMachine fcoin.toProtocol A κ C).State := fun t => (t.1, flipCoinBaseState t.2)
  refine ProbOracleComp.runWith_mask_eq_map_of_invariant
    (fun q t => Machine.closeEval (((execMachine fcoin.toProtocol A κ C).handle q).run t))
    (fun t => t.2.deliv0) (fun t => PreDelivInv t.2) (fun t => t.2.coin)
    flipExec (Option.map Bool.not)
    (fun t => Prod.ext rfl (flipCoinBaseState_involutive t.2))
    (fun _ => rfl) (fun _ => rfl) (fun mc => by cases mc <;> simp)
    (fun q t r t' _ ht hmem hd' => execMachine_coinSafeInv A C κ q t r t' ht hmem hd')
    (fun p t hdt => by
      have h1 := maskBeforeDeliv0_of_deliv0 A C κ p t.1 t.2 hdt
      rwa [Machine.closeEval_runFrom (execMachine fcoin.toProtocol A κ C) p (t.1, t.2)] at h1)
    (fun q t _ ht => ?_) prog (sA, sF) hs.2.1 hs
  rcases t with ⟨tA, tF⟩
  dsimp only [flipExec]
  rcases q with ⟨i, x⟩ | a
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem fcoin.toProtocol A κ C hi]
      uc_norm
      have hd0 : tF.deliv0 = false := ht.2.1
      uc_norm! [hd0, flipCoinBaseState_involutive,
        show ∀ s : CoinTossState, (flipCoinBaseState s).deliv0 = s.deliv0 from fun _ => rfl]
    · rw [execMachine_handle_inl_of_notMem fcoin.toProtocol A κ C hi x (tA, tF),
        execMachine_handle_inl_of_notMem fcoin.toProtocol A κ C hi x
          (tA, flipCoinBaseState tF)]
      uc_norm [PMF.map_comp, IdealFunctionality.toProtocol, StateT.run]
      rw [preDeliv_onInput_eq i x ht.2.1 ht.2.2]
      uc_norm [PMF.map_comp, Function.comp_def, flipCoinBaseState_involutive,
        show ∀ s : CoinTossState, (flipCoinBaseState s).deliv0 = s.deliv0 from fun _ => rfl]
  · rw [execMachine_handle_inr fcoin.toProtocol A κ C a (tA, tF),
      execMachine_handle_inr fcoin.toProtocol A κ C a (tA, flipCoinBaseState tF)]
    have hln := congrArg (PMF.map (Option.map fun p : (_ × _) × _ => (p.1.1, (p.1.2, p.2))))
      (maskNetBeforeDeliv0_sym κ C (((A κ C).handle a).run tA) tF ht)
    uc_norm [PMF.map_comp] at hln
    uc_norm [PMF.map_comp]
    refine (congrArg (fun f => PMF.map f _) (funext fun ⟨⟨_, _⟩, sF'⟩ => ?_)).trans
      (hln.trans (congrArg (fun f => PMF.map f _) (funext fun ⟨⟨_, _⟩, sF'⟩ => ?_))) <;>
      · cases h : sF'.deliv0 <;> simp only [maskNetBeforeDeliv0, h] <;> rfl

private theorem preDeliv_coinGuess_eq_flip {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    {C : Finset (Fin 2)} (hC0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (g c : Bool) :
    let run := Machine.closeEval do
      let s ← ProbOracleComp.sample (execMachine fcoin.toProtocol A κ C).init
      (execMachine fcoin.toProtocol A κ C).runFrom (Z κ z) s
    (run.map maskBeforeDeliv0) (some (g, some c)) =
      (run.map maskBeforeDeliv0) (some (g, some (!c))) := by
  intro run
  have hrun : run.map maskBeforeDeliv0 = (run.map maskBeforeDeliv0).map
      (Option.map (Prod.map _root_.id (Option.map Bool.not))) := by
    dsimp only [run]
    uc_norm [PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨sA, sF⟩ hs => ?_
    obtain rfl : sF = { corrupt0 := false, corrupt1 := decide ((1 : Fin 2) ∈ C) } :=
      mem_support_execMachine_ideal_init_of_pure (F := fcoin) (by simp [fcoin, hC0]) hs
    exact (maskBeforeDeliv0_sym A C κ (Z κ z) sA _ ⟨rfl, rfl, rfl⟩).trans (PMF.map_comp _ _ _)
  have hpt := congrArg (fun p => p (some (g, some (!c)))) hrun
  rw [PMF.map_apply, tsum_eq_single (some (g, some c))] at hpt
  · simpa using hpt.symm
  · rintro (_ | ⟨g', _ | c'⟩) hx <;> split_ifs with heq <;> try rfl
    all_goals simp only [Option.map_none, Option.map_some, Prod.map_apply, _root_.id_eq,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at heq
    exact absurd (congrArg₂ (fun a b => some (a, some b)) heq.1 (Bool.not_inj heq.2)).symm hx

/-- **Information-theoretic `1 / 2` pre-delivery unpredictability.** Whenever committer `0` is
honest (`(0 : Fin 2) ∉ C`, allowing party `1 ∈ C`), every adversary `A` and environment `Z`
succeeds in `coinGuessGame` with probability at most `1 / 2`. -/
theorem succProbability_coinGuessGame_le_half {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    {C : Finset (Fin 2)} (hC0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) (κ : ℕ) :
    Game.succProbability (coinGuessGame A C z Z κ) ≤ 1 / 2 := by
  let run := Machine.closeEval do
    let s ← ProbOracleComp.sample (execMachine fcoin.toProtocol A κ C).init
    (execMachine fcoin.toProtocol A κ C).runFrom (Z κ z) s
  let μ := run.map maskBeforeDeliv0
  let test : Option (Bool × Option Bool) → Bool
    | some (b, some c) => decide (b = c)
    | _ => false
  have hGame : coinGuessGame A C z Z κ = μ.map test := by
    dsimp only [coinGuessGame, μ, run]
    uc_norm [PMF.map_comp]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (fun f => PMF.map f _) ?_)
    funext ⟨g, st⟩
    dsimp only [execMachine, Machine.comp, liftAdversary, corruptRouter] at st
    rcases st with ⟨sA, sF⟩
    dsimp only [Function.comp_def, maskBeforeDeliv0, test]
    cases hc : sF.coin <;> cases hd : sF.deliv0 <;> simp
  have hμ : (μ.map test) true = μ (some (true, some true)) + μ (some (false, some false)) := by
    rw [PMF.map_apply, tsum_fintype]
    simp [Fintype.sum_option, Fintype.sum_prod_type, test]
  have hsum_le :
      μ (some (true, some true)) + μ (some (true, some false)) +
        μ (some (false, some false)) + μ (some (false, some true)) ≤ 1 := by
    let S : Finset (Option (Bool × Option Bool)) :=
      {some (true, some true), some (true, some false), some (false, some false),
        some (false, some true)}
    have hle : S.sum μ ≤ ∑' x, μ x := sum_le_tsum S
    rw [μ.tsum_coe] at hle
    simpa [S, add_assoc] using hle
  have h2 : 2 * (μ.map test) true ≤ 1 := by
    rw [hμ, two_mul]
    have hf1 := preDeliv_coinGuess_eq_flip A hC0 Z κ z true true
    have hf2 := preDeliv_coinGuess_eq_flip A hC0 Z κ z false false
    simp only [Bool.not_true, Bool.not_false] at hf1 hf2
    calc (μ (some (true, some true)) + μ (some (false, some false))) +
          (μ (some (true, some true)) + μ (some (false, some false)))
        = μ (some (true, some true)) + μ (some (true, some false)) +
            μ (some (false, some false)) + μ (some (false, some true)) := by
          rw [hf1, hf2]
          abel
      _ ≤ 1 := hsum_le
  have hle_enn : (coinGuessGame A C z Z κ) true ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [hGame, ← one_mul ((μ.map test) true),
      ← ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num), mul_assoc]
    exact (mul_le_mul_right h2 _).trans (mul_one _).le
  ennreal_to_nnreal [Game.succProbability, one_div] using hle_enn

/-- Guessing environment against `fcoin`: triggers `toss` on party `0` and party `1`, then
immediately outputs constant guess `b` before any delivery. -/
@[expose] def coinGuessAttack (b : Bool) :
    Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) :=
  fun _ _ => do
    let _ ← queryParty 0 .toss
    let _ ← queryParty 1 .toss
    pure b

/-- Tightness at `1 / 2`: against honest `fcoin`, `coinGuessAttack b` achieves guessing probability
exactly `1 / 2` whenever `C = ∅`. -/
theorem succProbability_coinGuessAttack_eq_half (b : Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability (coinGuessGame (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) =
      1 / 2 := by
  have hrun : coinGuessGame (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ =
      unifBool.eval.map (fun c => decide (b = c)) := by
    simp only [coinGuessGame, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
    refine (eval_execMachine_dummyAdversary_runFrom fcoin.toProtocol κ ∅ (coinGuessAttack b κ z)
      fun (g, (sF : CoinTossState)) => match sF.coin with
        | some c => decide (g = c && !sF.deliv0)
        | none => false).trans ?_
    have hq (i : Fin 2) (x : CoinTossInput)
        (s : (corruptRouter ∅ (fcoin.toProtocol κ ∅)).State) :
        ((corruptRouter ∅ (fcoin.toProtocol κ ∅)).handle (.inl (i, x))).run s =
          ProbOracleComp.sample (fcoin.onInput i x s) := by
      rw [corruptRouter_handle_inl_of_notMem ∅ (fcoin.toProtocol κ ∅) (Finset.notMem_empty i)]
      rfl
    uc_norm! [coinGuessAttack, queryParty, hq]
    uc_norm! [fcoin, IdealFunctionality.toProtocol, show ((1 : Fin 2) = 0) ↔ False by decide]
    simp only [Finset.notMem_empty, decide_false, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    uc_norm [Bool.false_eq_true, Bool.true_and, Option.isNone_none, Bool.not_false, Bool.and_true,
      decide_eq_true_eq, ↓reduceIte, PMF.bind_pure_comp]
  refine Game.succProbability_eq_iff_apply_true_eq.mpr ?_
  rw [hrun, PMF.map_apply, tsum_eq_single b]
  · simp [one_div]
  · intro c hc
    simp [Ne.symm hc]

end Cslib.Crypto.Protocols.UC
