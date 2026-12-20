/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimCore
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.HonestCommitterCore
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Exact Simulation of `hComProtocol0` When Committer `0` Is Honest (`0 ∉ C`)

This module proves exact distributional equality (`advantage = 0`) between `hComProtocol0 cap`
with `dummyAdversary` and `fHCom 0 cap` with `hComSim0 cap` whenever committer `0` is honest
(`0 ∉ C`, covering both the both-honest case `C = ∅` and the corrupted-verifier case `C = {1}`),
building on the invariant, coupling kernel, and disintegration lemmas of `HCom.HonestCommitterCore`.

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.eval_exec_honestCommitter`: exact equality for `0 ∉ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open scoped ENNReal

/-! ### Single-step coupling helpers -/

private def StepHC (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComExecQ)
    (sS : HComSimState (cap κ) κ) (sF : HComState) : Prop :=
  (kernelHC C (sS, sF)).bind (fun t => realStep cap κ C q t) =
    (idealStep cap κ C q (sS, sF)).bind (fun y => (kernelHC C y.2).map (y.1, ·)) ∧
  ∀ y ∈ (idealStep cap κ C q (sS, sF)).support, InvHCState (cap κ) κ C y.2

private theorem realStep_sub_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {sid : ℕ}
    {rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor}
    {sH : HComHybridState} {sub sub' : ℕ → FixedLenOTState}
    {r : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply}
    (hpair : (routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sub sid)).1 = r ∧
      (routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sub sid)).2 = sub' sid)
    (hne : ∀ sid', sid' ≠ sid → sub sid' = sub' sid') :
    realStep cap κ C (.inr (.inr (.sub sid rq))) (sH, sub) =
      PMF.pure (.inr (.inr r), (sH, sub')) := by
  rw [realStep_sub]
  refine congrArg PMF.pure (Prod.ext (congrArg (Sum.inr ∘ Sum.inr) hpair.1)
    (Prod.ext rfl (funext fun sid' => ?_)))
  by_cases heq : sid' = sid
  · simpa [heq] using hpair.2
  · simp [Function.update_of_ne heq, hne sid' heq]

private noncomputable def setupLawHC {c κ : ℕ} (sS : HComSimState c κ) (sF : HComState) :
    PMF ((BitString c × BitString κ) × (Fin (4 * κ) → BitString c × BitString κ)) :=
  (PMF.uniformOfFinset (affSet (sentDSet c sS.sentD) (rMainKnown c sS.sentD sF.bits))
    (affSet_nonempty _ _)).bind fun rMain =>
  (rMaskLaw c κ sS.setupResp rMain).bind fun rMask =>
  (Probability.PMF.pi (m0SessLaw sS rMain rMask)).map fun m0 => ((rMain, rMask), m0)

private theorem uniformOfFinset_univ_eq {α : Type} [Fintype α] [Nonempty α] :
    PMF.uniformOfFinset (Finset.univ : Finset α) Finset.univ_nonempty =
      PMF.uniformOfFintype α := rfl

private theorem uniformOfFinset_congr {α : Type} {s t : Finset α}
    {hs : s.Nonempty} {ht : t.Nonempty} (h : s = t) :
    PMF.uniformOfFinset s hs = PMF.uniformOfFinset t ht := by
  subst h
  rfl

private theorem stepHC_of_ideal_map {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComExecQ}
    {α : Type} {sS : HComSimState (cap κ) κ} {sF : HComState}
    (μ : PMF α) (r : α → HComExecSpec q)
    (sS' : α → HComSimState (cap κ) κ) (sF' : α → HComState)
    (hideal : idealStep cap κ C q (sS, sF) = μ.map fun a => (r a, (sS' a, sF' a)))
    (hinv : ∀ a ∈ μ.support, InvHC (cap κ) κ C (sS' a) (sF' a))
    (hcoup : (kernelHC C (sS, sF)).bind (fun t => realStep cap κ C q t) =
      μ.bind fun a => (kernelHC C (sS' a, sF' a)).map (r a, ·)) :
    StepHC cap κ C q sS sF :=
  ⟨by rw [hideal, PMF.bind_map]
      exact hcoup,
    fun y hy => by
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).mp (hideal ▸ hy)
      exact hinv a ha⟩

private theorem stepHC_of_ideal_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComExecQ}
    {sS sS' : HComSimState (cap κ) κ} {sF sF' : HComState} (r : HComExecSpec q)
    (hideal : idealStep cap κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hinv : InvHC (cap κ) κ C sS' sF')
    (hcoup : (kernelHC C (sS, sF)).bind (fun t => realStep cap κ C q t) =
      (kernelHC C (sS', sF')).map (r, ·)) : StepHC cap κ C q sS sF :=
  stepHC_of_ideal_map (PMF.pure ()) (fun _ => r) (fun _ => sS') (fun _ => sF')
    (by simpa [PMF.pure_map] using hideal) (fun _ _ => hinv) (by simpa [PMF.pure_bind] using hcoup)

private theorem stepHC_committer_active {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComExecQ}
    {α : Type} {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hcsT : sS.committerSetup = true) (μ : PMF α) (r : α → HComExecSpec q)
    (sS' : α → HComSimState (cap κ) κ)
    (hideal : idealStep cap κ C q (sS, sF) = μ.map fun a => (r a, (sS' a, sF)))
    (hinv : ∀ a ∈ μ.support, InvHC (cap κ) κ C (sS' a) sF)
    (hstep : ∀ optΔ,
      (setupLawHC sS sF).bind (fun p => realStep cap κ C q (realStateHC C sS sF (some p) optΔ)) =
        μ.bind fun a => (setupLawHC (sS' a) sF).map fun p =>
          (r a, realStateHC C (sS' a) sF (some p) optΔ))
    (hvs : ∀ a, (sS' a).verifierSetup = sS.verifierSetup := by intro _; rfl)
    (hcs' : ∀ a, (sS' a).committerSetup = sS.committerSetup := by intro _; rfl) :
    StepHC cap κ C q sS sF := by
  refine stepHC_of_ideal_map μ r sS' (fun _ => sF) hideal hinv ?_
  have hker (s : HComSimState (cap κ) κ) (hcs : s.committerSetup = true) :
      kernelHC C (s, sF) = (deltaLawHC C s).bind fun optΔ =>
        (setupLawHC s sF).map fun p => realStateHC C s sF (some p) optΔ := by
    simp [kernelHC_eq, setupOptLawHC, setupLawHC, hcs, pmf_norm]
  rw [hker sS hcsT]
  simp only [show ∀ a, kernelHC C (sS' a, sF) = _ from fun a => hker (sS' a) ((hcs' a).trans hcsT),
    show ∀ a, deltaLawHC C (sS' a) = deltaLawHC C sS from fun a => by simp [deltaLawHC, hvs a],
    pmf_norm]
  pmf_hoist (deltaLawHC C sS)
  exact Probability.PMF.bind_congr_on_support _ _ _ fun optΔ _ => hstep optΔ

private theorem stepHC_committer_rMain {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComExecQ}
    {α : Type} {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hcsT : sS.committerSetup = true) (μ : PMF α) (r : α → HComExecSpec q)
    (sS' : α → HComSimState (cap κ) κ)
    (hideal : idealStep cap κ C q (sS, sF) = μ.map fun a => (r a, (sS' a, sF)))
    (hinv : ∀ a ∈ μ.support, InvHC (cap κ) κ C (sS' a) sF)
    (hstep : ∀ optΔ rMain,
      rMain ∈ affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) →
      ((rMaskLaw (cap κ) κ sS.setupResp rMain).bind fun rMask =>
        (Probability.PMF.pi (m0SessLaw sS rMain rMask)).bind fun m0 =>
          realStep cap κ C q (realStateHC C sS sF (some ((rMain, rMask), m0)) optΔ)) =
      μ.bind fun a => (rMaskLaw (cap κ) κ (sS' a).setupResp rMain).bind fun rMask =>
        (Probability.PMF.pi (m0SessLaw (sS' a) rMain rMask)).map fun m0 =>
          (r a, realStateHC C (sS' a) sF (some ((rMain, rMask), m0)) optΔ))
    (hvs : ∀ a, (sS' a).verifierSetup = sS.verifierSetup := by intro _; rfl)
    (hcs' : ∀ a, (sS' a).committerSetup = sS.committerSetup := by intro _; rfl)
    (hsd : ∀ a, (sS' a).sentD = sS.sentD := by intro _; rfl) :
    StepHC cap κ C q sS sF := by
  refine stepHC_committer_active hcsT μ r sS' hideal hinv (fun optΔ => ?_) hvs hcs'
  simp only [setupLawHC, hsd, pmf_norm]
  pmf_hoist (PMF.uniformOfFinset (affSet (sentDSet (cap κ) sS.sentD)
    (rMainKnown (cap κ) sS.sentD sF.bits)) (affSet_nonempty _ _))
  exact Probability.PMF.bind_congr_on_support _ _ _ fun rMain hrM =>
    hstep optΔ rMain ((PMF.mem_support_uniformOfFinset_iff _ _).mp hrM)

private theorem stepHC_committer_m0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComExecQ}
    {α : Type} {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hcsT : sS.committerSetup = true) (μ : PMF α) (r : α → HComExecSpec q)
    (sS' : α → HComSimState (cap κ) κ)
    (hideal : idealStep cap κ C q (sS, sF) = μ.map fun a => (r a, (sS' a, sF)))
    (hinv : ∀ a ∈ μ.support, InvHC (cap κ) κ C (sS' a) sF)
    (hstep : ∀ optΔ rMain,
      rMain ∈ affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) →
      ∀ rMask ∈ (rMaskLaw (cap κ) κ sS.setupResp rMain).support,
        (Probability.PMF.pi (m0SessLaw sS rMain rMask)).bind (fun m0 =>
          realStep cap κ C q (realStateHC C sS sF (some ((rMain, rMask), m0)) optΔ)) =
        μ.bind fun a => (Probability.PMF.pi (m0SessLaw (sS' a) rMain rMask)).map fun m0 =>
          (r a, realStateHC C (sS' a) sF (some ((rMain, rMask), m0)) optΔ))
    (hsr : ∀ a, (sS' a).setupResp = sS.setupResp := by intro _; rfl)
    (hvs : ∀ a, (sS' a).verifierSetup = sS.verifierSetup := by intro _; rfl)
    (hcs' : ∀ a, (sS' a).committerSetup = sS.committerSetup := by intro _; rfl)
    (hsd : ∀ a, (sS' a).sentD = sS.sentD := by intro _; rfl) :
    StepHC cap κ C q sS sF := by
  refine stepHC_committer_rMain hcsT μ r sS' hideal hinv (fun optΔ rMain hrM => ?_) hvs hcs' hsd
  simp only [hsr]
  pmf_hoist (rMaskLaw (cap κ) κ sS.setupResp rMain)
  exact Probability.PMF.bind_congr_on_support _ _ _ fun rMask hrK => hstep optΔ rMain hrM rMask hrK

private theorem m0_dis_outer_step {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {nq : HComNetQ}
    {α : Type} {sS : HComSimState (cap κ) κ} {sF : HComState}
    {rMain : BitString (cap κ)} {rMask : BitString κ}
    {optΔ : Option (BitString (4 * κ))}
    {obs : (Fin (4 * κ) → BitString (cap κ) × BitString κ) → α}
    {μ : PMF α} {r : α → HComNetR} {sS' : α → HComSimState (cap κ) κ}
    (hdis : (Probability.PMF.pi (m0SessLaw sS rMain rMask)).map (fun m0 => (obs m0, m0)) =
      μ.bind fun a => (Probability.PMF.pi (m0SessLaw (sS' a) rMain rMask)).map (a, ·))
    (hreal : ∀ m0,
      ((hComHybrid0 cap κ C).handle (.inr nq)).run
          (realStateHC C sS sF (some ((rMain, rMask), m0)) optΔ).1 =
        pure (r (obs m0), (realStateHC C (sS' (obs m0)) sF (some ((rMain, rMask), m0)) optΔ).1))
    (hsub : ∀ a, (sS' a).sub = sS.sub := by intro _; rfl) :
    (Probability.PMF.pi (m0SessLaw sS rMain rMask)).bind (fun m0 =>
        realStep cap κ C (.inr (.inr (.outer nq)))
          (realStateHC C sS sF (some ((rMain, rMask), m0)) optΔ)) =
      μ.bind fun a => (Probability.PMF.pi (m0SessLaw (sS' a) rMain rMask)).map fun m0 =>
        (.inr (.inl (r a)), realStateHC C (sS' a) sF (some ((rMain, rMask), m0)) optΔ) := by
  trans (((Probability.PMF.pi (m0SessLaw sS rMain rMask)).map fun m0 => (obs m0, m0)).map
      fun p => (.inr (.inl (r p.1)), realStateHC C (sS' p.1) sF (some ((rMain, rMask), p.2)) optΔ))
  · rw [PMF.map_comp, PMF.map]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ =>
      (realStep_outer_pure (sub := (realStateHC C sS sF (some ((rMain, rMask), m0)) optΔ).2)
        (hreal m0)).trans (congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl
          (by simp only [Function.comp_def, realStateHC, hsub]))))
  · rw [hdis, PMF.map_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => (PMF.map_comp ..)

private theorem stepHC_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComExecQ}
    {sS sS' : HComSimState (cap κ) κ} {sF sF' : HComState} (r : HComExecSpec q)
    (hideal : idealStep cap κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : ∀ optΔ optS,
      (sS.committerSetup = true ↔ optS.isSome = true) →
      ((1 : Fin 2) ∉ C ∧ sS.verifierSetup = true ↔ optΔ.isSome = true) →
      (∀ rp m0, optS = some (rp, m0) →
        rp.1 ∈ affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) ∧
        rp.2 ∈ (rMaskLaw (cap κ) κ sS.setupResp rp.1).support ∧
        ∀ j : Fin (4 * κ), m0 j ∈ (m0SessLaw sS rp.1 rp.2 j).support) →
      realStep cap κ C q (realStateHC C sS sF optS optΔ) =
        PMF.pure (r, realStateHC C sS' sF' optS optΔ))
    (hI' : InvHC (cap κ) κ C sS' sF')
    (hvs : sS'.verifierSetup = sS.verifierSetup := by rfl)
    (hcs : sS'.committerSetup = sS.committerSetup := by rfl)
    (haff : affSet (sentDSet (cap κ) sS'.sentD) (rMainKnown (cap κ) sS'.sentD sF'.bits) =
      affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) := by rfl)
    (hsr : sS'.setupResp = sS.setupResp := by rfl)
    (hm0 : ∀ rMain rMask j, m0SessLaw sS' rMain rMask j = m0SessLaw sS rMain rMask j :=
      by intro _ _ _; rfl) : StepHC cap κ C q sS sF := by
  refine stepHC_of_ideal_pure r hideal hI' ?_
  simp only [kernelHC_eq, deltaLawHC, setupOptLawHC, hvs, hcs, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ hΔ => ?_
  have hΔiff : ((1 : Fin 2) ∉ C ∧ sS.verifierSetup = true ↔ optΔ.isSome = true) := by
    split_ifs at hΔ with h1
    · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hΔ
      simp [h1]
    · simp [(PMF.mem_support_pure_iff ..).mp hΔ, h1]
  cases hcsB : sS.committerSetup
  · simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm]
    exact hreal optΔ none (by simp [hcsB]) hΔiff fun _ _ h => by cases h
  · simp only [↓reduceIte, pmf_norm, hsr]
    rw [uniformOfFinset_congr haff]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain hrM =>
      Probability.PMF.bind_congr_on_support _ _ _ fun rMask hrK => ?_
    rw [congrArg Probability.PMF.pi (funext (hm0 rMain rMask))]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun m0 hm0s =>
      hreal optΔ (some ((rMain, rMask), m0)) (by simp [hcsB]) hΔiff fun rp m0' heq => by
        rcases Prod.mk.inj (Option.some.inj heq) with ⟨rfl, rfl⟩
        exact ⟨(PMF.mem_support_uniformOfFinset_iff _ _).mp hrM, hrK,
          (Probability.PMF.mem_support_pi_iff _ _).mp hm0s⟩

private theorem stepHC_outer_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {nq : HComNetQ}
    {sS sS' : HComSimState (cap κ) κ} {sF sF' : HComState} (r : HComNetR)
    (hideal : ProbOracleComp.runWith (hComIdealOracle cap C) (simOuter C nq sS) sF =
      PMF.pure ((r, sS'), sF'))
    (hreal : ∀ optΔ optS,
      (sS.committerSetup = true ↔ optS.isSome = true) →
      ((1 : Fin 2) ∉ C ∧ sS.verifierSetup = true ↔ optΔ.isSome = true) →
      (∀ rp m0, optS = some (rp, m0) →
        rp.1 ∈ affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) ∧
        rp.2 ∈ (rMaskLaw (cap κ) κ sS.setupResp rp.1).support ∧
        ∀ j : Fin (4 * κ), m0 j ∈ (m0SessLaw sS rp.1 rp.2 j).support) →
      ((hComHybrid0 cap κ C).handle (.inr nq)).run (realStateHC C sS sF optS optΔ).1 =
        pure (r, (realStateHC C sS' sF' optS optΔ).1))
    (hI' : InvHC (cap κ) κ C sS' sF')
    (hsub : sS'.sub = sS.sub := by rfl)
    (hvs : sS'.verifierSetup = sS.verifierSetup := by rfl)
    (hcs : sS'.committerSetup = sS.committerSetup := by rfl)
    (haff : affSet (sentDSet (cap κ) sS'.sentD) (rMainKnown (cap κ) sS'.sentD sF'.bits) =
      affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) := by rfl)
    (hsr : sS'.setupResp = sS.setupResp := by rfl)
    (hm0 : ∀ rMain rMask j, m0SessLaw sS' rMain rMask j = m0SessLaw sS rMain rMask j :=
      by intro _ _ _; rfl) : StepHC cap κ C (.inr (.inr (.outer nq))) sS sF :=
  stepHC_pure (sS' := sS') (sF' := sF') (.inr (.inl r))
    (by rw [idealStep_outer, hideal, PMF.pure_map])
    (fun optΔ optS hcsI hΔI hsupp =>
      (realStep_outer_pure (sub := (realStateHC C sS sF optS optΔ).2)
        (hreal optΔ optS hcsI hΔI hsupp)).trans
      (congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (by simp only [realStateHC, hsub])))))
    hI' hvs hcs haff hsr hm0

private theorem stepHC_outer_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {nq : HComNetQ}
    {sS : HComSimState (cap κ) κ} {sF : HComState} (r : HComNetR) (hI : InvHC (cap κ) κ C sS sF)
    (hsim : simOuter C nq sS = pure (r, sS))
    (hreal : ∀ optΔ optS,
      (sS.committerSetup = true ↔ optS.isSome = true) →
      ((1 : Fin 2) ∉ C ∧ sS.verifierSetup = true ↔ optΔ.isSome = true) →
      ((hComHybrid0 cap κ C).handle (.inr nq)).run (realStateHC C sS sF optS optΔ).1 =
        pure (r, (realStateHC C sS sF optS optΔ).1)) :
    StepHC cap κ C (.inr (.inr (.outer nq))) sS sF :=
  stepHC_outer_pure r (by rw [hsim, ProbOracleComp.runWith_pure])
    (fun optΔ optS hcsI hΔI _ => hreal optΔ optS hcsI hΔI) hI

private theorem optS_eq_none_of_cs_false {c κ : ℕ} {sS : HComSimState c κ}
    {optS : Option ((BitString c × BitString κ) × (Fin (4 * κ) → BitString c × BitString κ))}
    (hcs : sS.committerSetup = false) (hcsI : sS.committerSetup = true ↔ optS.isSome = true) :
    optS = none := by
  cases optS with
  | none => rfl
  | some _ => exact absurd (hcsI.mpr rfl) (by simp [hcs])

private theorem optΔ_eq_none_of_vs_false {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComSimState c κ}
    {optΔ : Option (BitString (4 * κ))} (hvs : sS.verifierSetup = false)
    (hΔI : (1 : Fin 2) ∉ C ∧ sS.verifierSetup = true ↔ optΔ.isSome = true) :
    optΔ = none := by
  cases optΔ with
  | none => rfl
  | some _ => exact absurd (hΔI.mpr rfl).2 (by simp [hvs])

/-! ### Committer-side sampling and disintegration steps (`0 ∉ C`) -/

private theorem pi_m0SessLaw_init {c κ : ℕ} {sS : HComSimState c κ}
    (hsr : sS.setupResp = none) (hoe : ∀ j, sS.openEqs j = [] ∧ sS.delQ j = none)
    (rM : BitString c) (rK : BitString κ) :
    Probability.PMF.pi (m0SessLaw sS rM rK) =
      (PMF.uniformOfFintype (Fin (4 * κ) → BitString (c + κ))).map
        (fun f j => (Fin.appendEquiv c κ).symm (f j)) := by
  rw [← Probability.PMF.pi_uniformOfFintype, ← Probability.PMF.pi_map]
  refine congrArg Probability.PMF.pi (funext fun j => ?_)
  simp only [m0SessLaw, m0MainLaw, m0MaskLaw, (hoe j).1, (hoe j).2, hsr, List.map_nil, linSol_nil,
    Finset.univ_nonempty, ↓reduceDIte, uniformOfFinset_univ_eq]
  relabel_uniform (Fin.appendEquiv c κ)
  exact (Equiv.symm_apply_apply _ _).symm

private theorem stepHC_startCommitterSetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer .startCommitterSetup))) sS sF := by
  by_cases hcs : sS.committerSetup = true
  · exact stepHC_outer_noop .ack hI (by simp [simOuter, h0, hcs])
      fun _ _ hcsI _ => by simp [hComHybrid0, realStateHC, h0, hcsI.mp hcs, StateT.run]
  · have hcsF : sS.committerSetup = false := Bool.eq_false_iff.mpr hcs
    obtain ⟨hsrNone, hsdNone, _, hoeNil⟩ := hI.not_cs hcsF
    let sub' := fun sid => if sid < 4 * κ && (sS.sub sid).ot.senderMsgs.isNone then
      { sS.sub sid with ot := { (sS.sub sid).ot with
        senderMsgs := some ⟨List.replicate (cap κ + κ) false, List.replicate (cap κ + κ) false⟩ } }
      else sS.sub sid
    let sS' : HComSimState (cap κ) κ := { sS with committerSetup := true, sub := sub' }
    refine stepHC_of_ideal_pure (sS' := sS') (sF' := sF) (.inr (.inl .ack))
      (by simp [idealStep_outer, simOuter, h0, hcsF, sS', sub'])
      (hI.of_startCommitterSetup hcsF) ?_
    simp only [kernelHC_eq, show deltaLawHC C sS' = deltaLawHC C sS from rfl, setupOptLawHC, hcsF,
      Bool.false_eq_true, ↓reduceIte, show sS'.committerSetup = true from rfl,
      show sS'.sentD = sS.sentD from rfl, show sS'.setupResp = none from hsrNone,
      show affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) = Finset.univ
        from Finset.eq_univ_iff_forall.mpr fun _ => by simp [mem_affSet_iff, sentDSet, hsdNone],
      rMaskLaw, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ _ => ?_
    rw [realStep_outer]
    simp only [hComHybrid0, realStateHC, hComOTCount, hComOTLen, StateT.run, h0, decide_false,
      Option.map_none, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      closeEval_runFrom_liftDynParty_sample_bind, eval_uniformBits, uniformList,
      ProbComp.eval_replicate_of_uniform (4 * κ) _ List.ofFn (eval_uniformBits _), pmf_norm,
      uniformOfFinset_univ_eq]
    relabel_uniform ← (Fin.appendEquiv (cap κ) κ) with rP
    rcases rP with ⟨rM, rK⟩
    dsimp only
    rw [pi_m0SessLaw_init (sS := sS') hsrNone hoeNil rM rK, PMF.map_comp, PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun m0Vec _ => ?_
    dsimp only [Function.comp_def]
    rw [runFrom_eagerFixed_liftDynParty_bind_of_pure (runFrom_eagerFixed_sendLoop h0 ..),
      runFrom_eagerFixed_liftDynParty_pure]
    uc_norm
    have hrW : List.ofFn (Fin.appendEquiv (cap κ) κ (rM, rK)) = mkWord (rM, rK) :=
      List.ofFn_fin_append rM rK
    have hm0L : (List.ofFn fun j : Fin (4 * κ) => List.ofFn (m0Vec j)) =
        List.ofFn fun j => mkWord ((Fin.appendEquiv (cap κ) κ).symm (m0Vec j)) :=
      congrArg List.ofFn (funext fun j => (congrArg List.ofFn
        (Equiv.apply_symm_apply (Fin.appendEquiv (cap κ) κ) (m0Vec j)).symm).trans
        (List.ofFn_fin_append _ _))
    refine congrArg PMF.pure (Prod.ext rfl (Prod.ext (congrArg₂ HComHybridState.mk
      (by simp [sS', hrW, hm0L]) ?_) (funext fun sid => ?_)))
    · by_cases h1 : (1 : Fin 2) ∈ C
      · simp [h1]
      · cases hch : sS.chalEs <;> simp [sS', h1]
        obtain rfl : κ = 0 := Nat.eq_zero_of_not_pos fun h => hcs ((hI.honVer_chal h1 _ hch).1 h)
        cases optΔ <;> simp [realReadyQs]
    · by_cases hlt : sid < 4 * κ
      · simp only [sendFixedLenSubState, sS', sub', hlt, ↓reduceIte, ↓reduceDIte,
          Option.isSome_eq_false_iff.mp (hcsF ▸ hI.sub_sm ⟨sid, hlt⟩), Option.isNone_none,
          hI.msgLen_eq sid, hm0L, hrW, Bool.and_self, decide_true, Option.map_some]
        rw [List.getD_ofFn _ ⟨sid, hlt⟩ [], fitOTMessages_eq (length_mkWord _) (by simp)]
      · simp [sendFixedLenSubState, sS', sub', hlt]

private theorem stepHC_sendCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (id : ℕ) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.sendCommit id)))) sS sF := by
  cases hsd : sS.sentD id with
  | some d =>
    exact stepHC_outer_noop (.commitBit (some d)) hI (by simp [simOuter, h0, hsd])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h0, hsd, StateT.run]
  | none =>
    cases hcs : sS.committerSetup with
    | false =>
      exact stepHC_outer_noop (.commitBit none) hI (by simp [simOuter, h0, hsd, hcs])
        fun _ optS hcsI _ => by
          simp [hComHybrid0, realStateHC, h0, hsd, optS_eq_none_of_cs_false hcs hcsI, StateT.run]
    | true =>
      cases hb : sF.bits id with
      | none =>
        exact stepHC_outer_pure (.commitBit none)
          (by simp [simOuter, h0, hsd, hcs, runWith_qIdeal_backdoor, HComState.stepBackdoor, hb])
          (fun _ optS _ _ _ => by
            cases optS <;> simp [hComHybrid0, realStateHC, h0, hsd, hb, StateT.run]) hI
      | some b =>
        have hid : id < cap κ := hI.bits_lt id (by simp [hb])
        let idx : Fin (cap κ) := ⟨id, hid⟩
        let sS' (d : Bool) : HComSimState (cap κ) κ :=
          { sS with sentD := Function.update sS.sentD id (some d) }
        refine stepHC_committer_active hcs (PMF.uniformOfFintype Bool)
          (fun d => .inr (.inl (.commitBit (some d)))) sS'
          (by simp [idealStep_outer, simOuter, h0, hsd, hcs, runWith_qIdeal_backdoor,
                HComState.stepBackdoor, hb, ProbOracleComp.runWith_sample, eval_unifBool,
                PMF.map_comp, Function.comp_def, sS'])
          (fun d _ => hI.of_sendCommit hcs hsd hb d) fun optΔ => ?_
        simp only [setupLawHC, sS', pmf_norm]
        rw [uniform_affSet_eq_bind_insert (by simp [sentDSet, idx, hsd] : idx ∉ _), PMF.bind_bind]
        relabel_uniform (Equiv.addLeft b) with rBit
        simp only [Equiv.coe_addLeft, Bool.add_eq_xor]
        let sd' := Function.update sS.sentD id (some (b ^^ rBit))
        rw [uniformOfFinset_congr (show affSet (sentDSet (cap κ) sd')
              (rMainKnown (cap κ) sd' sF.bits) = affSet (insert idx (sentDSet (cap κ) sS.sentD))
              (Function.update (rMainKnown (cap κ) sS.sentD sF.bits) idx rBit) by
          ext rM
          simp only [mem_affSet_iff, Finset.mem_insert, sentDSet, Finset.mem_filter,
            Finset.mem_univ, true_and, rMainKnown, sd']
          refine forall_congr' fun i => ?_
          rcases eq_or_ne i idx with rfl | hi
          · simp [idx, hb, Bool.xor_comm]
          · simp [hi, Function.update_of_ne (show i.val ≠ id from fun e => hi (Fin.ext e)),
              rMainKnown])]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain hrM =>
          Probability.PMF.bind_congr_on_support _ _ _ fun rMask _ =>
          Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ => realStep_outer_pure (by
            have hri : rMain idx = rBit := by
              simpa using (mem_affSet_iff.mp ((PMF.mem_support_uniformOfFinset_iff _ _).mp hrM))
                idx (Finset.mem_insert_self _ _)
            simp [hComHybrid0, h0, hsd, hb, (List.getD_eq_getElem?_getD ..).symm.trans
              (getD_mkWord_lt (rMain, rMask) hid), idx, hri, StateT.run])

private theorem stepHC_sendSetupResponse {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (es : List (List Bool)) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.sendSetupResponse es)))) sS sF := by
  cases hsr : sS.setupResp with
  | some p =>
    exact stepHC_outer_noop (.setupResp (some p.2)) hI (by simp [simOuter, h0, hsr])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h0, hsr, StateT.run]
  | none =>
    let authOk := if (1 : Fin 2) ∈ C then true else sS.chalEs == some es
    by_cases hcond : (sS.committerSetup && authOk && (es.length == κ)) = true
    · obtain ⟨hcsT, hauth, hlen⟩ : sS.committerSetup = true ∧ authOk = true ∧ es.length = κ := by
        grind
      have hchalEq : (1 : Fin 2) ∉ C → sS.chalEs = some es := fun h1 => by
        simpa [authOk, h1] using hauth
      let mkResp (p : BitString κ × (Fin (4 * κ) → BitString κ)) : SetupResp :=
        { ys := List.ofFn p.1
          tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) => p.2 j t }
      let sS' (p) := { sS with setupResp := some (es, mkResp p) }
      let μ := (PMF.uniformOfFintype (BitString κ)).bind fun ys =>
        (Probability.PMF.pi (setupColLaw es ys sS.delQ)).map (ys, ·)
      refine stepHC_committer_rMain hcsT μ (fun p => .inr (.inl (.setupResp (some (mkResp p))))) sS'
        (by simp only [idealStep_outer, simOuter, h0, hsr, hcsT, hlen, Bool.true_and,
              beq_self_eq_true, ↓reduceIte,
              show (if (1 : Fin 2) ∈ C then true else sS.chalEs == some es) = true from hauth,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, eval_uniformBits,
              uniformList, eval_simSetupTagsLoop, ProbOracleComp.runWith_pure, μ, pmf_norm, PMF.map,
              Function.comp_def, sS', mkResp])
        (fun ⟨_, _⟩ hp => by
          supp_cases hp [μ] with ⟨_, _, hcols, hEq⟩
          rcases hEq with ⟨rfl, rfl⟩
          exact hI.of_sendSetupResponse hcsT hlen hchalEq hcols) fun optΔ rMain _ => ?_
      simp only [rMaskLaw, hsr, μ, sS', pmf_norm]
      let shiftR := Equiv.addRight (fun t : Fin κ => ofList (cap κ) (es.getD t.val []) ⬝ᵥ rMain)
      relabel_uniform shiftR with rMask
      simp only [show ∀ cols, (fun t : Fin κ => (mkResp (shiftR rMask, cols)).ys.getD t.val false
          ^^ (ofList (cap κ) (es.getD t.val []) ⬝ᵥ rMain)) = rMask from
        fun _ => funext fun t => by simp [mkResp, shiftR, Bool.add_eq_xor]]
      exact m0_dis_outer_step (sS' := fun cols => sS' (shiftR rMask, cols))
        (sendSetupResponse_m0_dis es (shiftR rMask) hsr rMain rMask
          (funext fun t => by simp [shiftR, Bool.add_eq_xor])) fun m0 => by
            by_cases h1 : (1 : Fin 2) ∈ C <;>
              simp [hComHybrid0, realStateHC, h0, hsr, hlen, h1, hchalEq, mkSetupResp, mkResp,
                checkVal_mkWord, shiftR, Pi.add_def, Bool.add_eq_xor, sS', StateT.run]
    · refine stepHC_outer_noop (.setupResp none) hI
        (by simp only [simOuter, h0, hsr, ↓reduceIte, show (sS.committerSetup &&
              (if (1 : Fin 2) ∈ C then true else sS.chalEs == some es) && (es.length == κ)) = false
              from Bool.eq_false_iff.mpr hcond]
            rfl) fun _ optS hcsI _ => by
        cases optS <;> simp [hComHybrid0, realStateHC, h0, hsr, StateT.run]
        have hcsT : sS.committerSetup = true := hcsI.mpr rfl
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp [h1, show es.length ≠ κ by grind]
        · cases hch : sS.chalEs <;> simp [h1]
          grind

private theorem stepHC_sendOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (ids : List ℕ) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.sendOpen ids)))) sS sF := by
  cases hso : sS.sentOpen ids with
  | some msg =>
    exact stepHC_outer_noop (.openMsg (some msg)) hI (by simp [simOuter, h0, hso])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h0, hso, StateT.run]
  | none =>
    by_cases hg : (!sS.committerSetup || !ids.all fun id => (sS.sentD id).isSome) = true
    · exact stepHC_outer_noop (.openMsg none) hI (by simp [simOuter, h0, hso, hg])
        fun _ optS hcsI _ => by
          cases optS with
          | none => cases sF.opened ids <;> simp [hComHybrid0, realStateHC, h0, hso, StateT.run]
          | some _ =>
            have : sS.committerSetup = true := hcsI.mpr rfl
            cases hop : sF.opened ids <;> simp [hComHybrid0, realStateHC, h0, hso, hop,
              show ids.all (fun id => (sS.sentD id).isSome) = false by grind, StateT.run]
    · obtain ⟨hcsT, hallD⟩ : sS.committerSetup = true ∧
          ids.all (fun id => (sS.sentD id).isSome) = true := by grind
      cases hop : sF.opened ids with
      | none =>
        exact stepHC_outer_pure (.openMsg none)
          (by simp [simOuter, h0, hso, hcsT, hallD, runWith_qIdeal_backdoor, HComState.stepBackdoor,
            hop])
          (fun _ optS _ _ _ => by
            cases optS <;> simp [hComHybrid0, realStateHC, h0, hso, hop, StateT.run]) hI
      | some v =>
        have hids_sd : ∀ id ∈ ids, (sS.sentD id).isSome = true := List.all_eq_true.mp hallD
        have hids_lt : ∀ id ∈ ids, id < cap κ := fun id hid => (hI.sentD_imp id (hids_sd id hid)).1
        let a := linVec (cap κ) ids
        let sS' (tag : BitString (4 * κ)) : HComSimState (cap κ) κ :=
          { sS with sentOpen := Function.update sS.sentOpen ids (some (v, List.ofFn tag))
                    openEqs := updateOpenEqs a v sS.delQ sS.openEqs tag }
        refine stepHC_committer_m0 hcsT
          (Probability.PMF.pi (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs))
          (fun tag => .inr (.inl (.openMsg (some (v, List.ofFn tag))))) sS'
          (by simp [idealStep_outer, simOuter, h0, hso, hcsT, hallD, runWith_qIdeal_backdoor,
                HComState.stepBackdoor, hop, ProbOracleComp.runWith_sample, eval_simOpenTagLoop,
                PMF.map_comp, Function.comp_def, sS', a])
          (fun _ htag => hI.of_sendOpen hcsT hop hids_sd htag) fun optΔ rMain hrM rMask _ => ?_
        have ha_rMain : a ⬝ᵥ rMain = (xorBits sS.sentD ids ^^ v) := by
          simpa only [a, linVec_dotProduct_eq_xorBits sS.sentD hids_lt] using
            dotProduct_openEq_rMain hrM (e := { vec := a, idealVal := v, tagBit := false })
              (fun i hi => Classical.byContradiction fun hnot => by
                simp [a, linVec_apply_of_notMem fun h => hnot (hids_sd i.val h)] at hi)
              ((linVec_dotProduct_eq_xorBits sF.bits hids_lt).trans (hI.opened_eq ids v hop).2.symm)
        exact m0_dis_outer_step (sS' := sS')
          (sendOpen_m0_dis ids v hI.openEqs_ne rMain rMask ha_rMain) fun m0 => by
            simp [hComHybrid0, realStateHC, h0, hso, hop, hallD, mkOpenTag,
              xorList_mkWord _ hids_lt, sS', StateT.run]

private noncomputable def qMaskLawHC {c : ℕ} (κ : ℕ)
    (setupResp : Option (List (List Bool) × SetupResp)) (sid : ℕ) (δ : Bool)
    (qMain : BitString c) : PMF (BitString κ) :=
  match setupResp with
  | some (es, resp) => PMF.pure fun t : Fin κ => (resp.tags.getD t.val []).getD sid false ^^
      (ofList c (es.getD t.val []) ⬝ᵥ qMain) ^^ (δ && resp.ys.getD t.val false)
  | none => PMF.uniformOfFintype (BitString κ)

private theorem deliver_pi_m0_eq {c κ : ℕ} {sS : HComSimState c κ} {j₀ : Fin (4 * κ)}
    (hdelNone : sS.delQ j₀ = none) (δ : Bool) (rMain : BitString c) (rMask : BitString κ)
    (hrK : rMask ∈ (rMaskLaw c κ sS.setupResp rMain).support)
    (hne0 : (linSol c ((sS.openEqs j₀).map fun e => (e.vec, e.tagBit))).Nonempty)
    {qEqs : List (BitString c × Bool)} (hneQ : (linSol c qEqs).Nonempty)
    (hqEqs : ((sS.openEqs j₀).map fun e => (e.vec, e.tagBit)).map
        (fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ if δ then rMain else 0))) = qEqs)
    (sS' : BitString c × BitString κ → HComSimState c κ)
    (hdel' : ∀ q,
      (sS' q).delQ = Function.update sS.delQ j₀ (some { choice := δ, main := q.1, mask := q.2 }) :=
      by intro _; rfl)
    (hsr' : ∀ q, (sS' q).setupResp = sS.setupResp := by intro _; rfl)
    (hoe' : ∀ q, (sS' q).openEqs = sS.openEqs := by intro _; rfl) :
    Probability.PMF.pi (m0SessLaw sS rMain rMask) =
      ((PMF.uniformOfFinset (linSol c qEqs) hneQ).bind fun qMain =>
        (qMaskLawHC κ sS.setupResp j₀.val δ qMain).map (qMain, ·)).bind fun q =>
          Probability.PMF.pi (m0SessLaw (sS' q) rMain rMask) := by
  rw [← Probability.PMF.pi_bind_update (m0SessLaw sS rMain rMask) j₀,
    show m0SessLaw sS rMain rMask j₀ =
        ((PMF.uniformOfFinset (linSol c qEqs) hneQ).bind fun qMain =>
          (qMaskLawHC κ sS.setupResp j₀.val δ qMain).map (qMain, ·)).map fun q =>
            (q.1 + if δ then rMain else 0, q.2 + if δ then rMask else 0) by
      have h := congrArg (PMF.map Prod.snd)
        (deliver_j0_shift hdelNone δ rMain rMask hrK hne0 hneQ hqEqs)
      rcases hsr : sS.setupResp with _ | ⟨es, resp⟩ <;>
        simpa [qMaskLawHC, hsr, pmf_norm, PMF.map] using h, PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun q _ =>
    congrArg Probability.PMF.pi (funext fun j => by
      by_cases hj : j = j₀ <;>
        simp [hj, m0SessLaw, m0MainLaw, m0MaskLaw, hdel' q, hsr' q, hoe' q])

private theorem stepHC_sub_deliver_corruptVerifier {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  have hack (st : FixedLenOTState) :
      (routedPure C fotFixedLenInput fotFixedLenBackdoor (.inr .deliver) st).1 = .inr .ack := by
    simp only [routedPure_inr, fotFixedLenBackdoor]
    split_ifs <;> rfl
  by_cases hact : ∃ (hsid : sid < 4 * κ) (δ : Bool), sS.committerSetup = true ∧
      (sS.sub sid).ot.delivered = false ∧ (sS.sub sid).ot.aborted = false ∧
      (sS.sub sid).ot.receiverChoice = some δ
  · obtain ⟨hsid, δ, hcsT, hnd, hna, hrc⟩ := hact
    let j₀ : Fin (4 * κ) := ⟨sid, hsid⟩
    have hneQ := hI.linSol_qEqs_nonempty j₀ δ
    let sS' (p : BitString (cap κ) × BitString κ) : HComSimState (cap κ) κ :=
      { sS with
        sub := Function.update sS.sub sid { sS.sub sid with ot := { (sS.sub sid).ot with
          senderMsgs := some ⟨mkWord p, mkWord p⟩, delivered := true } }
        delQ := Function.update sS.delQ j₀ (some { choice := δ, main := p.1, mask := p.2 }) }
    let μ := (PMF.uniformOfFinset _ hneQ).bind fun qMain : BitString (cap κ) =>
      (qMaskLawHC κ sS.setupResp j₀.val δ qMain).map (qMain, ·)
    refine stepHC_committer_m0 hcsT μ (fun _ => .inr (.inr (.inr .ack))) sS'
      (by cases hsr : sS.setupResp <;> simp [idealStep_inr, hComSim0, h0, h1,
            ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, simSubCorruptVerifier, hsid,
            hcsT, hnd, hna, hrc, j₀, (gf2ConsistentBitString_eq_true_iff _ _).mpr hneQ,
            ProbComp.eval_sampleFinset, μ, qMaskLawHC, hsr, eval_uniformBits, uniformList, pmf_norm,
            PMF.map, sS', mkWord, ofList_ofFn])
      (fun ⟨_, _⟩ hp => by
        supp_cases hp [μ] with ⟨_, hqM, _, hqK, hEq⟩
        rcases hEq with ⟨rfl, rfl⟩
        exact hI.of_deliver_corruptVerifier h1 hsid hcsT hnd hna hrc
          ((PMF.mem_support_uniformOfFinset_iff _ _).mp hqM) fun es resp hsr => by
            simpa [qMaskLawHC, hsr, j₀] using hqK) fun optΔ rMain hrM rMask hrK => ?_
    let st0 m0 := realStateHC C (sS' (0, 0)) sF (some ((rMain, rMask), m0)) optΔ
    have hstateEq (q m0) : realStateHC C (sS' q) sF (some ((rMain, rMask), m0)) optΔ = st0 m0 :=
      Prod.ext rfl (funext fun sid' => by
        by_cases heq : sid' = sid <;> simp [heq, realStateHC, sS', st0, hsid, h1])
    have hrealP (m0) : realStep cap κ C (.inr (.inr (.sub sid (.inr .deliver))))
          (realStateHC C sS sF (some ((rMain, rMask), m0)) optΔ) =
        PMF.pure (.inr (.inr (.inr .ack)), st0 m0) :=
      realStep_sub_eq ⟨hack _, by simp [routedPure_inr, fotFixedLenBackdoor, sS', hsid, h1, hrc,
        hna]⟩ fun _ heq => by simp [sS', Function.update_of_ne heq]
    simp_rw [hrealP, hstateEq]
    simpa only [μ, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
      congrArg (PMF.map fun m0 => (Sum.inr (Sum.inr (Sum.inr OTBackdoorReply.ack)), st0 m0))
        (deliver_pi_m0_eq (((hI.delQ_iff j₀).2 h1).1.mpr hnd) δ rMain rMask hrK (hI.openEqs_ne j₀)
          hneQ (hI.openEqs_shift j₀ δ hrM) sS')
  · refine stepHC_pure (.inr (.inr (.inr .ack))) ?_ (fun optΔ optS hcsI _ _ => ?_) hI
    · simp only [idealStep_inr, hComSim0, h0, h1, not_false_eq_true, decide_true, Bool.and_self,
        ↓reduceIte, simSubCorruptVerifier]
      split_ifs <;> first
      | simp [show (sS.sub sid).ot.receiverChoice = none from
          Option.eq_none_iff_forall_ne_some.mpr fun _ _ => by grind]
      | simp
    · refine realStep_sub_eq ⟨hack _, ?_⟩ fun _ _ => rfl
      by_cases hsid : sid < 4 * κ
      · simp only [routedPure_inr, fotFixedLenBackdoor, hsid, ↓reduceDIte, h1, Option.isSome_map,
          show optS.isSome = sS.committerSetup from Bool.eq_iff_iff.mpr hcsI.symm]
        cases hrc : (sS.sub sid).ot.receiverChoice <;> grind
      · simp [routedPure_inr, fotFixedLenBackdoor, hsid,
          (hI.sub_ge_none sid (Nat.le_of_not_lt hsid)).1]

/-! ### Remaining exact steps (`party0`, `sub`, honest-verifier outer steps, `party1`) -/

private theorem stepHC_party0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : HComInput) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) : StepHC cap κ C (.inl (0, x)) sS sF := by
  have hstep {sF' : HComState} (hs : sF.stepSender x = (none, sF'))
      (hr : ∀ optΔ optS, ((hComHybrid0 cap κ C).handle (.inl (0, x))).run
        (realStateHC C sS sF optS optΔ).1 = pure (none, (realStateHC C sS sF' optS optΔ).1))
      (hI' : InvHC (cap κ) κ C sS sF') (haff := by rfl) : StepHC cap κ C (.inl (0, x)) sS sF :=
    stepHC_pure (sF' := sF') none (by simp [idealStep_inl_of_notMem cap κ h0, HComState.stepInput,
      hs]) (fun optΔ optS _ _ _ => realStep_inl_pure h0 (hr optΔ optS)) hI' (haff := haff)
  cases x with
  | queryCommit _ | queryOpen _ =>
    exact hstep rfl (fun _ _ => by simp [hComHybrid0, StateT.run]) hI
  | commit id b =>
    by_cases hc : (id < cap κ && (sF.bits id).isNone) = true
    · obtain ⟨hid, hbn⟩ : id < cap κ ∧ sF.bits id = none := by grind [Option.isNone_iff_eq_none]
      exact hstep (sF' := { sF with bits := Function.update sF.bits id (some b) })
        (by simp [HComState.stepSender, hI.cap_eq, hid, hbn])
        (fun _ _ => by simp [hComHybrid0, realStateHC, h0, hid, hbn, StateT.run])
        (hI.of_commit hid hbn b)
        (by ext rM
            simp only [mem_affSet_iff, sentDSet, Finset.mem_filter, Finset.mem_univ, true_and,
              rMainKnown]
            exact forall_congr' fun i => by
              have := hI.sentD_imp i.val
              grind [Function.update_apply, Option.isSome_none])
    · exact hstep (by simp [HComState.stepSender, hI.cap_eq, Bool.eq_false_iff.mpr hc])
        (fun _ _ => by simp [hComHybrid0, realStateHC, h0, Bool.eq_false_iff.mpr hc, StateT.run]) hI
  | openLin ids =>
    by_cases hc : ids.all (fun id => (sF.bits id).isSome) = true
    · exact hstep
        (sF' := { sF with opened := Function.update sF.opened ids (some (xorBits sF.bits ids)) })
        (by simp [HComState.stepSender, HComState.allCommitted, hc])
        (fun _ _ => by simp [hComHybrid0, realStateHC, h0, hc, StateT.run]) (hI.of_openLin hc)
    · exact hstep (by simp [HComState.stepSender, HComState.allCommitted, Bool.eq_false_iff.mpr hc])
        (fun _ _ => by simp [hComHybrid0, realStateHC, h0, Bool.eq_false_iff.mpr hc, StateT.run]) hI

private theorem stepHC_sub_other {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (sid : ℕ) (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (hnot : ¬((1 : Fin 2) ∈ C ∧ rq = .inr .deliver))
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.sub sid rq))) sS sF := by
  let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sS.sub sid)
  let sS' : HComSimState (cap κ) κ := { sS with sub := Function.update sS.sub sid p.2 }
  refine stepHC_pure (sS' := sS') (.inr (.inr p.1)) ?_ (fun optΔ optS hcsI hΔI hsupp => ?_)
    (hI.of_sub_step h0 sid rq hnot)
  · rw [idealStep_inr]
    by_cases h1 : (1 : Fin 2) ∈ C
    · rcases rq with ⟨i, x⟩ | bq
      · fin_cases i <;> simp [hComSim0, h0, h1, simSubCorruptVerifier, p, routedPure_inl, sS',
          Function.update_eq_self]
      · cases bq <;> simp_all [hComSim0, simSubCorruptVerifier, p, routedPure_inr,
          fotFixedLenBackdoor, sS', Function.update_eq_self]
    · simp [hComSim0, h0, h1, ProbOracleComp.runWith_pure, p, sS']
  · refine realStep_sub_eq ?_ fun _ heq => by simp [sS', Function.update_of_ne heq]
    by_cases hlt : sid < 4 * κ
    · let j : Fin (4 * κ) := ⟨sid, hlt⟩
      have hopt_isSome : optS.isSome = (sS.sub sid).ot.senderMsgs.isSome :=
        (Bool.eq_iff_iff.mpr hcsI.symm).trans (hI.sub_sm j).symm
      simp only [hlt, ↓reduceDIte, sS', p, Function.update_self]
      rcases rq with ⟨i, x⟩ | bq
      · simp only [routedPure_inl]
        by_cases hi : i ∈ C
        · obtain rfl : i = 1 := by fin_cases i <;> simp_all
          simp only [hi, ↓reduceIte, fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide]
          cases x with
          | send _ => simp
          | choose _ => cases hrc : (sS.sub sid).ot.receiverChoice <;> simp [hrc]
          | query =>
            refine ⟨?_, by simp⟩
            cases hab : (sS.sub sid).ot.aborted <;>
              cases hdel : (sS.sub sid).ot.delivered <;> simp [OTState.receiverOutput, hab, hdel]
            obtain ⟨entry, hent⟩ := Option.ne_none_iff_exists'.mp fun hn => by
              simpa [j, hdel] using ((hI.delQ_iff j).2 hi).1.mp hn
            obtain ⟨⟨rp, m0⟩, rfl⟩ :=
              Option.isSome_iff_exists.mp (hcsI.mp (hI.sub_del_imp j hdel).1)
            have hm0J : m0 j = (entry.main + if entry.choice then rp.1 else 0,
                entry.mask + if entry.choice then rp.2 else 0) := by
              simpa [m0SessLaw, m0MainLaw, m0MaskLaw, hent, pmf_norm, PMF.mem_support_pure_iff]
                using (hsupp rp m0 rfl).2.2 j
            cases hc : entry.choice <;> simp [j, ((hI.delQ_iff j).2 hi).2 entry hent, hm0J, hc,
              OTMessages.select, listXor_mkWord_pair, BitString.add_cancel_right]
        · simp [hi]
      · simp only [routedPure_inr]
        have hΔs (h1 : (1 : Fin 2) ∉ C) : optΔ.isSome = sS.verifierSetup :=
          Bool.eq_iff_iff.mpr (by simpa [h1] using hΔI.symm)
        cases bq with
        | query =>
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp [fotFixedLenBackdoor, OTState.status, Option.isSome_map, hopt_isSome, h1]
          · cases hvs : sS.verifierSetup <;> simp [fotFixedLenBackdoor, OTState.status,
              Option.isSome_map, hopt_isSome, h1, hI.honVer_rc h1 j, hΔs h1, hvs, j]
        | abort => cases hdel : (sS.sub sid).ot.delivered <;> simp [fotFixedLenBackdoor, hdel]
        | deliver =>
          have h1not : (1 : Fin 2) ∉ C := fun h1 => hnot ⟨h1, rfl⟩
          simp only [fotFixedLenBackdoor, h1not, ↓reduceIte, Option.isSome_map, hopt_isSome,
            show (sS.sub sid).ot.receiverChoice = _ from hI.honVer_rc h1not j, hΔs h1not]
          grind
    · simp [hlt, p, sS']

private theorem pollFixedLenSubState_realStateHC {c κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState c κ} {sF : HComState}
    (hI : InvHC c κ C sS sF) (hvsT : sS.verifierSetup = true)
    {optS : Option ((BitString c × BitString κ) × (Fin (4 * κ) → BitString c × BitString κ))}
    {optΔ : Option (BitString (4 * κ))}
    (hcsI : sS.committerSetup = true ↔ optS.isSome = true)
    (hΔI : sS.verifierSetup = true ↔ optΔ.isSome = true) :
    (pollFixedLenSubState sS.sub (4 * κ) = .aborted →
      pollFixedLenSubState (realStateHC C sS sF optS optΔ).2 (4 * κ) = .aborted) ∧
    (pollFixedLenSubState sS.sub (4 * κ) = .pending →
      pollFixedLenSubState (realStateHC C sS sF optS optΔ).2 (4 * κ) = .pending) ∧
    (∀ qs, pollFixedLenSubState sS.sub (4 * κ) = .ready qs →
      pollFixedLenSubState (realStateHC C sS sF optS optΔ).2 (4 * κ) =
        .ready (realReadyQs c κ optS optΔ) ∧
      (0 < κ → sS.committerSetup = true) ∧
      ∀ j : Fin (4 * κ),
        (sS.sub j.val).ot.delivered = true ∧ (sS.sub j.val).ot.aborted = false) := by
  have hrel := pollFixedLenSubState_rel (sub₁ := sS.sub)
    (sub₂ := (realStateHC C sS sF optS optΔ).2) (k := 4 * κ) (qsR := realReadyQs c κ optS optΔ)
    (fun i hi => by simp [realStateHC, hi]) (fun i hi => by simp [realStateHC, hi])
    (fun hall => ⟨_, pollFixedLenSubState_eq_ready (qs := fun i =>
        if h : i < 4 * κ then simSelectOT sS.sub ⟨i, h⟩ false else []) fun i hi => by
      obtain ⟨hcsT, _⟩ := hI.sub_del_imp ⟨i, hi⟩ (hall i hi).2
      obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hI.sub_sm ⟨i, hi⟩ ▸ hcsT)
      simp [OTState.receiverOutput, (hall i hi).1, (hall i hi).2, hm, hI.honVer_rc h1 ⟨i, hi⟩,
        hvsT, simSelectOT, hi]⟩)
    (fun hall => by
      by_cases hκ0 : κ = 0
      · subst hκ0
        cases optS <;> cases optΔ <;> simp [pollFixedLenSubState, realReadyQs]
      · obtain ⟨⟨rp, m0⟩, rfl⟩ := Option.isSome_iff_exists.mp
          (hcsI.mp (hI.sub_del_imp ⟨0, by omega⟩ (hall 0 (by omega)).2).1)
        obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp hvsT)
        simpa only [realReadyQs, Fin.is_lt, ↓reduceDIte] using
          pollFixedLenSubState_eq_ready (sub := (realStateHC C sS sF (some (rp, m0)) (some Δ)).2)
            (k := 4 * κ) (qs := fun i =>
            if h : i < 4 * κ then
              if Δ ⟨i, h⟩ then listXor (c + κ) [mkWord (m0 ⟨i, h⟩), mkWord rp]
              else mkWord (m0 ⟨i, h⟩)
            else []) fun i hi => by
          simp [OTState.receiverOutput, realStateHC, hi, h1, (hall i hi).1, (hall i hi).2,
            OTMessages.select])
  exact ⟨hrel.1, hrel.2.1, fun qs hq =>
    let ⟨hr, hall⟩ := hrel.2.2 qs hq
    ⟨hr, fun hpos => (hI.sub_del_imp ⟨0, by omega⟩ (hall 0 (by omega)).1).1,
      fun j => hall j.val j.isLt⟩⟩

private theorem stepHC_honVer_startVerifierSetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer .startVerifierSetup))) sS sF := by
  by_cases hvs : sS.verifierSetup = true
  · exact stepHC_outer_noop .ack hI (by simp [simOuter, h1, hvs])
      fun _ _ _ hΔI => by simp [hComHybrid0, realStateHC, h1, hΔI.mp ⟨h1, hvs⟩, StateT.run]
  · have hvsF : sS.verifierSetup = false := Bool.eq_false_iff.mpr hvs
    have hchalNone : sS.chalEs = none := Option.eq_none_iff_forall_ne_some.mpr fun es h =>
      hvs (hI.honVer_chal h1 es h).2.1
    let sub' := fun sid => if sid < 4 * κ && (sS.sub sid).ot.receiverChoice.isNone then
      { sS.sub sid with ot := { (sS.sub sid).ot with receiverChoice := some false } }
      else sS.sub sid
    let sS' : HComSimState (cap κ) κ := { sS with verifierSetup := true, sub := sub' }
    have hrcNone (j : Fin (4 * κ)) : (sS.sub j.val).ot.receiverChoice = none := by
      simpa [hvsF] using hI.honVer_rc h1 j
    have hsubJ (j : Fin (4 * κ)) : sub' j.val =
        { sS.sub j.val with ot := { (sS.sub j.val).ot with receiverChoice := some false } } := by
      simp [sub', j.isLt, hrcNone j]
    refine stepHC_of_ideal_pure (sS' := sS') (sF' := sF) (.inr (.inl .ack))
      (by simp [idealStep_outer, simOuter, h1, hvsF, sS', sub'])
      { hI with
        msgLen_eq := fun sid => by grind [hI.msgLen_eq sid]
        sub_ge_none := fun sid hge => by grind [hI.sub_ge_none sid hge]
        sub_sm := fun j => by grind [hsubJ j, hI.sub_sm j]
        sub_not_both := fun j => by grind [hsubJ j, hI.sub_not_both j]
        sub_del_imp := fun j hd => by
          have := hI.sub_del_imp j
          grind [hsubJ j]
        delQ_iff := fun j => ⟨(hI.delQ_iff j).1, fun h1' => absurd h1' h1⟩
        honVer_rc := fun _ j => by simp [sS', hsubJ j]
        honVer_chal := fun _ es hch => by simp [sS', hchalNone] at hch
        honVer_sp := fun _ hsp => ⟨rfl, (hI.honVer_sp h1 hsp).2⟩ } ?_
    simp only [kernelHC_eq, deltaLawHC, h1, not_false_eq_true, hvsF, Bool.false_eq_true, and_false,
      and_true, ↓reduceIte, show sS'.verifierSetup = true from rfl,
      show setupOptLawHC sS' sF = setupOptLawHC sS sF from rfl, pmf_norm]
    pmf_hoist (setupOptLawHC sS sF)
    refine Probability.PMF.bind_congr_on_support _ _ _ fun optS _ => ?_
    simp only [realStep_outer, hComHybrid0, realStateHC, hComOTCount, hComOTLen, StateT.run, h1,
      decide_false, Option.map_none, Option.isSome_none, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, closeEval_runFrom_liftDynParty_sample_bind, eval_uniformBits, uniformList,
      pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_
    rw [runFrom_eagerFixed_liftDynParty_bind_of_pure (runFrom_eagerFixed_chooseLoop h1 ..),
      runFrom_eagerFixed_liftDynParty_pure]
    uc_norm
    refine congrArg PMF.pure (Prod.ext rfl (Prod.ext (by simp [sS', hchalNone])
      (funext fun sid => ?_)))
    by_cases hlt : sid < 4 * κ
    · simp [chooseFixedLenSubState, sS', sub', hlt, List.getD_eq_getElem?_getD, hrcNone ⟨sid, hlt⟩]
    · simp [chooseFixedLenSubState, sS', sub', hlt]

private theorem realStep_honVer_poll {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hchal : sS.chalEs = none) (habF : sS.aborted = false)
    {optΔ : Option (BitString (4 * κ))} (hΔs : optΔ.isSome = true)
    (optS : Option ((BitString (cap κ) × BitString κ) ×
      (Fin (4 * κ) → BitString (cap κ) × BitString κ))) :
    let st := realStateHC C sS sF optS optΔ
    realStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) st =
      (Machine.closeEval ((eagerFixedLenRouter (hComOTLen cap κ) C).runFrom
        (liftDynParty (match pollFixedLenSubState st.2 (4 * κ) with
          | .ready qs => do
              let es ← ProbOracleComp.sample (OracleComp.replicate κ (uniformBits (cap κ)))
              pure (.challenge (some es),
                { st.1 with receiver := { st.1.receiver with chal := some (qs, es) } })
          | .aborted => pure (.challenge none,
              { st.1 with receiver := { st.1.receiver with aborted := true } })
          | .pending => pure (.challenge none, st.1)))
        st.2)).map fun ((r, sH'), sub') => (.inr (.inl r), (sH', sub')) := by
  intro st
  rw [realStep_outer]
  dsimp only [st, hComHybrid0, realStateHC, hComOTCount, hComOTLen, StateT.run]
  simp only [h1, hchal, habF, Option.map_none, Option.isNone_map,
    Option.isNone_eq_false_iff.mpr hΔs, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    runFrom_eagerFixed_liftDynParty_bind_of_pure (runFrom_eagerFixed_pollLoop h1 ..)]
  rfl

private theorem stepHC_honVer_sendSetupChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer .sendSetupChallenge))) sS sF := by
  cases hchal : sS.chalEs with
  | some es =>
    exact stepHC_outer_noop (.challenge (some es)) hI (by simp [simOuter, h1, hchal])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h1, hchal, StateT.run]
  | none =>
    by_cases hg : (sS.aborted || !sS.verifierSetup) = true
    · exact stepHC_outer_noop (.challenge none) hI (by simp [simOuter, h1, hchal, hg])
        fun optΔ _ _ hΔI => by
          cases sS.aborted <;> cases sS.verifierSetup <;> cases optΔ <;>
            simp_all [hComHybrid0, realStateHC, StateT.run]
    · obtain ⟨habF, hvsT⟩ : sS.aborted = false ∧ sS.verifierSetup = true := by grind
      cases hpoll : pollFixedLenSubState sS.sub (4 * κ) with
      | aborted =>
        exact stepHC_pure (sS' := { sS with aborted := true }) (sF' := { sF with aborted := true })
          (.inr (.inl (.challenge none)))
          (by simp [idealStep_outer, simOuter, h1, hchal, habF, hvsT, hpoll,
            runWith_qIdeal_backdoor, HComState.stepBackdoor])
          (fun optΔ optS hcsI hΔI _ => by
            rw [realStep_honVer_poll h1 hchal habF (hΔI.mp ⟨h1, hvsT⟩) optS,
              (pollFixedLenSubState_realStateHC h1 hI hvsT hcsI (by simpa [h1] using hΔI)).1 hpoll,
              runFrom_eagerFixed_liftDynParty_pure]
            uc_norm
            simp [realStateHC, h1]) { hI with honVer_ab := fun _ => rfl }
      | pending =>
        exact stepHC_pure (.inr (.inl (.challenge none)))
          (by simp [idealStep_outer, simOuter, h1, hchal, habF, hvsT, hpoll])
          (fun optΔ optS hcsI hΔI _ => by
            rw [realStep_honVer_poll h1 hchal habF (hΔI.mp ⟨h1, hvsT⟩) optS,
              (pollFixedLenSubState_realStateHC h1 hI hvsT hcsI
                (by simpa [h1] using hΔI)).2.1 hpoll, runFrom_eagerFixed_liftDynParty_pure]
            uc_norm) hI
      | ready qs =>
        have hready := ((pollFixedLenSubState_realStateHC h1 hI hvsT
            (optS := if sS.committerSetup then some ((0, 0), 0) else none) (optΔ := some 0)
            (by cases sS.committerSetup <;> simp) (by simp [hvsT])).2.2 qs hpoll).2
        let esOf (esVec : Fin κ → BitString (cap κ)) := List.ofFn fun t => List.ofFn (esVec t)
        let mkS (esVec) := { sS with chalEs := some (esOf esVec), extractedU := none }
        exact stepHC_of_ideal_map (PMF.uniformOfFintype (Fin κ → BitString (cap κ)))
          (fun esVec => .inr (.inl (.challenge (some (esOf esVec))))) mkS (fun _ => sF)
          (by simp [idealStep_outer, simOuter, h0, h1, hchal, habF, hvsT, hpoll,
                ProbOracleComp.runWith_sample,
                ProbComp.eval_replicate_of_uniform κ _ List.ofFn (eval_uniformBits _),
                PMF.map, Function.comp_def, esOf, mkS])
          (fun esVec _ => hI.of_honVer_sendSetupChallenge h1 hchal hvsT hready.1 hready.2 esVec)
          (kernelHC_bind_indep h1 hvsT _ mkS (fun _ _ => ⟨hvsT, rfl, rfl, rfl, rfl, rfl⟩) _ _
            fun Δ optS hcsI => by
              rw [realStep_honVer_poll h1 hchal habF (optΔ := some Δ) rfl optS,
                ((pollFixedLenSubState_realStateHC h1 hI hvsT hcsI (optΔ := some Δ)
                  (by simp [hvsT])).2.2 qs hpoll).1, closeEval_runFrom_liftDynParty_sample_bind,
                ProbComp.eval_replicate_of_uniform κ _ List.ofFn (eval_uniformBits _)]
              simp only [pmf_norm, runFrom_eagerFixed_liftDynParty_pure, PMF.map]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun esVec _ => ?_
              uc_norm
              cases optS <;> simp [realStateHC, realReadyQs, h1, esOf, mkS])

private theorem stepHC_honVer_verifySetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (resp : SetupResp)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.verifySetup resp)))) sS sF := by
  by_cases hg : (sS.aborted || sS.setupPassed || !sS.verifierSetup || sS.chalEs.isNone) = true
  · simp only [Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hg
    rcases hg with ((h | h) | h) | h <;> exact stepHC_outer_noop .ack hI
      (by simp [simOuter, h1, h]) fun optΔ _ _ hΔI => by
        first
        | simp [hComHybrid0, realStateHC, h1, optΔ_eq_none_of_vs_false h hΔI, StateT.run]
        | (cases optΔ <;> simp [hComHybrid0, realStateHC, h1, h, StateT.run])
  · obtain ⟨habF, hspF, hvsT, es, hchal⟩ : sS.aborted = false ∧ sS.setupPassed = false ∧
        sS.verifierSetup = true ∧ ∃ es, sS.chalEs = some es := by cases h : sS.chalEs <;> grind
    by_cases hauth : (sS.setupResp.map Prod.snd == some resp) = true
    · obtain ⟨⟨es', resp'⟩, hsr, rfl⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp hauth)
      obtain rfl : es' = es := Option.some.inj
        (((hI.setupResp_wf es' resp' hsr).2.2.2.2.1 h1).symm.trans hchal)
      refine stepHC_outer_pure (sS' := { sS with setupPassed := true }) .ack
        (by simp [simOuter, h0, h1, habF, hspF, hvsT, hchal, hsr])
        (fun optΔ optS hcsI hΔI hsupp => ?_)
        { hI with honVer_sp := fun _ _ => ⟨hvsT, by simp [hchal]⟩ }
      obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp ⟨h1, hvsT⟩)
      have hcsT : sS.committerSetup = true := Bool.eq_true_of_not_eq_false fun hcs => by
        simpa [hsr] using (hI.not_cs hcs).1
      obtain ⟨⟨⟨rMain, rMask⟩, m0⟩, rfl⟩ := Option.isSome_iff_exists.mp (hcsI.mp hcsT)
      obtain ⟨_, hrK, hm0S⟩ := hsupp (rMain, rMask) m0 rfl
      have hpass := (mkSetupResp_eq_of_support h1 hI hsr hrK hm0S).symm ▸
        checkSetupResp_honest (delta := List.ofFn Δ)
          (qs := realReadyQs (cap κ) κ (some ((rMain, rMask), m0)) (some Δ)) fun j => by
            simp [realReadyQs]
      simp [hComHybrid0, realStateHC, h0, h1, habF, hspF, hchal, hsr, hpass, StateT.run]
    · exact stepHC_outer_noop .ack hI
        (by simp [simOuter, h0, h1, habF, hspF, hvsT, hchal, Bool.eq_false_iff.mpr hauth])
        fun optΔ _ _ hΔI => by
          obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp ⟨h1, hvsT⟩)
          simp [hComHybrid0, realStateHC, h0, h1, habF, hspF, hchal,
            Bool.eq_false_iff.mpr hauth, StateT.run]

private theorem stepHC_honVer_recvCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (id : ℕ) (d : Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.recvCommit id d)))) sS sF := by
  by_cases hg : (sS.aborted || !sS.setupPassed || !decide (id < cap κ) || (sS.recvD id).isSome) =
      true
  · exact stepHC_outer_noop .ack hI (by simp [simOuter, h1, hg])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h1, hg, StateT.run]
  · obtain ⟨habF, hspT, hid, hrdNone⟩ : sS.aborted = false ∧ sS.setupPassed = true ∧
        id < cap κ ∧ sS.recvD id = none := by
      grind [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
    by_cases hauth : (sS.sentD id == some d) = true
    · exact stepHC_outer_pure (sS' := { sS with recvD := Function.update sS.recvD id (some d) })
        (sF' := { sF with comDelivered := Function.update sF.comDelivered id true }) .ack
        (by simp [simOuter, h0, h1, habF, hspT, hid, hrdNone, hauth, runWith_qIdeal_backdoor,
          HComState.stepBackdoor, (hI.honVer_ab h1).trans habF,
          (hI.sentD_imp id (by simp [beq_iff_eq.mp hauth])).2])
        (fun _ _ _ _ _ => by
          simp [hComHybrid0, realStateHC, h0, h1, habF, hspT, hid, hrdNone, hauth, StateT.run])
        { hI with
          honVer_recvD := fun _ id' => by
            grind [Function.update_apply, hI.honVer_recvD h1 id'] }
    · exact stepHC_outer_noop .ack hI
        (by simp [simOuter, h0, h1, habF, hspT, hid, hrdNone, Bool.eq_false_iff.mpr hauth])
        fun _ _ _ _ => by
          simp [hComHybrid0, realStateHC, h0, h1, habF, hspT, hid, hrdNone,
            Bool.eq_false_iff.mpr hauth, StateT.run]

private theorem stepHC_honVer_recvOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (ids : List ℕ) (y : Bool) (tag : List Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) sS sF := by
  by_cases hg : (sS.aborted || !sS.setupPassed || (sS.recvOpen ids).isSome ||
      !ids.all fun id => (sS.recvD id).isSome) = true
  · exact stepHC_outer_noop .ack hI (by simp [simOuter, h1, hg])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h1, hg, StateT.run]
  · obtain ⟨habF, hspT, hroNone, hallD⟩ : sS.aborted = false ∧ sS.setupPassed = true ∧
        sS.recvOpen ids = none ∧ ids.all (fun id => (sS.recvD id).isSome) = true := by
      grind [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
    obtain ⟨es, hchal⟩ := Option.isSome_iff_exists.mp (hI.honVer_sp h1 hspT).2
    by_cases hauth : (sS.sentOpen ids == some (y, tag)) = true
    · obtain ⟨hop, hids_sd, htagLen, htagMem⟩ := hI.sentOpen_wf ids y tag (beq_iff_eq.mp hauth)
      have hcsT : sS.committerSetup = true := Bool.eq_true_of_not_eq_false fun hcs => by
        simpa [beq_iff_eq.mp hauth] using (hI.not_cs hcs).2.2.1 ids
      have hids_lt : ∀ id ∈ ids, id < cap κ := fun id hid => (hI.sentD_imp id (hids_sd id hid)).1
      let sS' := { sS with recvOpen := Function.update sS.recvOpen ids (some y) }
      let sF' := { sF with openDelivered := Function.update sF.openDelivered ids true }
      refine stepHC_outer_pure (sS' := sS') (sF' := sF') .ack
        (by simp [simOuter, h0, h1, habF, hspT, hroNone, hallD, hauth, runWith_qIdeal_backdoor,
          HComState.stepBackdoor, (hI.honVer_ab h1).trans habF, hop, sS', sF'])
        (fun optΔ optS hcsI hΔI hsupp => ?_)
        { hI with
          honVer_recvOpen := fun _ ids' => by
            grind [Function.update_apply, hI.honVer_recvOpen h1 ids'] }
      obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp ⟨h1, (hI.honVer_sp h1 hspT).1⟩)
      obtain ⟨⟨⟨rMain, rMask⟩, m0⟩, rfl⟩ := Option.isSome_iff_exists.mp (hcsI.mp hcsT)
      obtain ⟨hrM, _, hm0S⟩ := hsupp (rMain, rMask) m0 rfl
      have htagEq : tag = mkOpenTag κ (List.ofFn fun j : Fin (4 * κ) => mkWord (m0 j)) ids :=
        List.ext_getElem (by simpa [mkOpenTag] using htagLen) fun i hi _ => by
          let j : Fin (4 * κ) := ⟨i, htagLen ▸ hi⟩
          have hm0j := hm0S j
          supp_cases hm0j [m0SessLaw, m0MainLaw, (hI.delQ_iff j).1 h1, hI.openEqs_ne j] with
            ⟨m0M, hm0M, _, _, hpairEq⟩
          simpa [mkOpenTag, j, List.getD_eq_getElem?_getD, hi, List.getD_ofFn,
            xorList_mkWord (m0 j) hids_lt, (Prod.mk.inj hpairEq).1] using
            ((mem_linSol_iff.mp ((PMF.mem_support_uniformOfFinset_iff _ _).mp hm0M))
              (linVec (cap κ) ids, tag.getD j.val false)
              (List.mem_map.mpr ⟨_, (hI.delQ_iff j).1 h1 ▸ htagMem j, rfl⟩)).symm
      have hdMatch (id) (hid : id ∈ ids) : sS.recvD id =
          some ((sF.bits id).getD false ^^ (mkWord (rMain, rMask)).getD id false) := by
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((List.all_eq_true.mp hallD) id hid)
        obtain ⟨hlt, hsd⟩ := (hI.honVer_recvD h1 id).2 d hd
        have hri : rMain ⟨id, hlt⟩ = _ :=
          (mem_affSet_iff.mp hrM) ⟨id, hlt⟩ (by simp [sentDSet, hsd])
        simp only [hd, getD_mkWord_lt _ hlt, hri, rMainKnown, hsd, Option.getD_some,
          Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]
      have hpass := (hI.opened_eq ids y hop).2 ▸ htagEq ▸
        checkOpenMsg_honest (delta := List.ofFn Δ)
          (qs := realReadyQs (cap κ) κ (some ((rMain, rMask), m0)) (some Δ)) hids_lt hdMatch
          fun j => by simp [realReadyQs]
      simp [hComHybrid0, realStateHC, h0, h1, habF, hspT, hroNone, hallD, hchal,
        hauth, hpass, sS', sF', StateT.run]
    · exact stepHC_outer_noop .ack hI
        (by simp [simOuter, h0, h1, habF, hspT, hroNone, hallD, Bool.eq_false_iff.mpr hauth])
        fun optΔ _ _ hΔI => by
          obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp ⟨h1, (hI.honVer_sp h1 hspT).1⟩)
          simp [hComHybrid0, realStateHC, h0, h1, habF, hspT, hroNone, hallD, hchal,
            Bool.eq_false_iff.mpr hauth, StateT.run]

private theorem stepHC_party1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (x : HComInput) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) : StepHC cap κ C (.inl (1, x)) sS sF := by
  have hsF : (sF.stepReceiver x).2 = sF := by cases x <;> rfl
  refine stepHC_pure (sF.stepReceiver x).1
    (by simp [idealStep_inl_of_notMem cap κ h1, HComState.stepInput, show (1 : Fin 2) ≠ 0 by decide,
      hsF]) (fun _ _ _ _ _ => realStep_inl_pure h1 ?_) hI
  simp only [hComHybrid0, h1, show (1 : Fin 2) ≠ 0 by decide, StateT.run]
  cases x with
  | commit _ _ | openLin _ => rfl
  | queryCommit id =>
    simp [HComState.stepReceiver, hI.honVer_ab h1,
      Bool.eq_iff_iff.mpr (hI.honVer_recvD h1 id).1.symm]
  | queryOpen ids =>
    cases hro : sS.recvOpen ids with
    | some y =>
      simp [HComState.stepReceiver, hro, ((hI.honVer_recvOpen h1 ids).1 y).mp hro]
    | none => simp [HComState.stepReceiver, hI.honVer_ab h1, hro, (hI.honVer_recvOpen h1 ids).2 hro]

/-! ### Main exact simulation theorem for `0 ∉ C` -/

/-- Exact `0`-error simulation whenever committer `0` is honest (`0 ∉ C`, covering both `C = ∅`
and `C = {1}`). -/
theorem eval_exec_honestCommitter (cap : ℕ → ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval := by
  have hstepAll : ∀ q (sS : HComSimState (cap κ) κ) (sF : HComState), InvHC (cap κ) κ C sS sF →
      StepHC cap κ C q sS sF := by
    intro q sS sF hI
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, rq⟩))
    · fin_cases i
      · exact stepHC_party0 h0 x hI
      · by_cases h1 : (1 : Fin 2) ∈ C
        · exact stepHC_pure none (idealStep_inl_of_mem cap κ h1 x sS sF)
            (fun _ _ _ _ _ => by simp [realStep_inl, h1]) hI
        · exact stepHC_party1 h1 x hI
    · exact stepHC_pure (.inl none) (idealStep_inr_inl cap κ C i x sS sF)
        (fun optΔ optS _ _ _ => realStep_inr_inl cap κ C i x (realStateHC C sS sF optS optΔ)) hI
    · by_cases h1 : (1 : Fin 2) ∈ C
      · cases nq with
        | startCommitterSetup => exact stepHC_startCommitterSetup h0 hI
        | sendSetupResponse es => exact stepHC_sendSetupResponse h0 es hI
        | sendCommit id => exact stepHC_sendCommit h0 id hI
        | sendOpen ids => exact stepHC_sendOpen h0 ids hI
        | _ =>
          exact stepHC_outer_noop _ hI
            (by simp only [simOuter, h1, decide_true, Bool.true_or, ↓reduceIte]
                rfl)
            fun _ _ _ _ => by simp [hComHybrid0, h1, StateT.run]
      · cases nq with
        | startCommitterSetup => exact stepHC_startCommitterSetup h0 hI
        | sendSetupResponse es => exact stepHC_sendSetupResponse h0 es hI
        | sendCommit id => exact stepHC_sendCommit h0 id hI
        | sendOpen ids => exact stepHC_sendOpen h0 ids hI
        | startVerifierSetup => exact stepHC_honVer_startVerifierSetup h1 hI
        | sendSetupChallenge => exact stepHC_honVer_sendSetupChallenge h0 h1 hI
        | verifySetup resp => exact stepHC_honVer_verifySetup h0 h1 resp hI
        | recvCommit id d => exact stepHC_honVer_recvCommit h0 h1 id d hI
        | recvOpen ids y tag => exact stepHC_honVer_recvOpen h0 h1 ids y tag hI
        | abort =>
          exact stepHC_outer_pure (sS' := { sS with aborted := true })
            (sF' := { sF with aborted := true }) .ack
            (by simp [simOuter, h1, runWith_qIdeal_backdoor, HComState.stepBackdoor])
            (fun _ _ _ _ _ => by simp [hComHybrid0, realStateHC, h1, StateT.run])
            { hI with honVer_ab := fun _ => rfl }
    · by_cases hdel : (1 : Fin 2) ∈ C ∧ rq = .inr .deliver
      · rcases hdel with ⟨h1, rfl⟩
        exact stepHC_sub_deliver_corruptVerifier h0 h1 sid hI
      · exact stepHC_sub_other h0 sid rq hdel hI
  exact eval_exec_hCom_of_kernel cap κ C (InvHCState (cap κ) κ C) (kernelHC C)
    (fun q sS sF hI => (hstepAll q sS sF hI).1)
    (fun q sS sF hI y hy => (hstepAll q sS sF hI).2 y hy)
    (by simp only [kernelHC_eq, deltaLawHC, setupOptLawHC, Bool.false_eq_true, and_false,
          ↓reduceIte, pmf_norm]
        exact congrArg PMF.pure (Prod.ext
          (by by_cases h1 : (1 : Fin 2) ∈ C <;> simp [realStateHC, h1])
          (funext fun sid => by
            by_cases h1 : (1 : Fin 2) ∈ C <;> simp [realStateHC, h1, hComOTLen])))
    (InvHC.init (cap κ) κ C) Z z

end Cslib.Crypto.Protocols.UC.HCom
