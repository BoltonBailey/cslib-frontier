/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Sampling.Internal
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Sampling.Protocol
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Simulator Sampling Bridge and Corrupt-Both Identity for Fair-Coin (`sampleExp`) PVW08 OT

Connects the fair-coin (`PrimeOrderGroupFamily.sampleExp`), state-sanitized simulator `pvwOTSim`
for a shifted-key variant of [PeikertVaikuntanathanWaters2008] (Sections 3–5; locator not
verified) to its exact-sampling counterpart `pvwOTSimIdeal` (`pvwUnifExp`) against `fot Bool` via
one-pass `Machine.closeTo_eval_run`, and establishes exact execution identity with `pvwOTProtocol`
when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`) in the static-corruption, pull-based,
single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_corruptBoth`: exact execution identity between
  `pvwOTProtocol` (`dummyAdversary`) and `fot Bool` (`pvwOTSim`) when `0 ∈ C ∧ 1 ∈ C`.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_exec_pvwOTSim_ideal`: `CloseTo` distance bound between
  `pvwOTSim` and `pvwOTSimIdeal` against `fot Bool`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified; dual-mode
  cryptosystems, generic UC OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability PVWOTInternal
open scoped ENNReal NNReal

/-! ### Simulator initialization, canonical invariant, and step evaluators -/

section SimCore

private abbrev FotSimM :=
  ProbOracleComp
    (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply))

private abbrev PVWNetReply := RoutedNetR (OTOutput Bool) PVWFullNetR

private noncomputable def pvwSimFromInit (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState) :
    Machine OracleSpec.empty PVWExecSpec where
  State := PVWSimState × OTState Bool
  init := pure (s₀, {})
  handle := (execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).handle

private theorem eval_exec_pvwSim_eq_bind_init {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec α) :
    ((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).run prog).eval =
      (pvwOTSimAt F (d κ) κ C).init.eval.bind fun s₀ =>
        ((pvwSimFromInit F d κ C s₀).run prog).eval := by
  change Machine.closeEval ((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).link prog) = _
  simp only [Machine.link, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
    corruptRouter, IdealFunctionality.toProtocol, fot, pvwOTSim, Machine.closeEval_bind,
    Machine.closeEval_sample, Machine.closeEval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun s₀ => ?_)
  let M := pvwSimFromInit F d κ C s₀
  change (Machine.closeEval (M.runFrom prog ((s₀, {}) : M.State))).map Prod.fst = _
  rw [← Machine.closeEval_map]
  rfl

private structure PVWSimCanonInv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (st : PVWSimState) : Prop where
  hcrs : ∃ α y z : ZMod (F.order desc),
    st.crs = crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  hcrsH : st.crs.h = F.encode desc ((st.alpha : ZMod (F.order desc)) • F.generator desc)
  halpha : st.alpha < F.order desc
  hy : st.y < F.order desc
  hpk : ∀ sp, st.simPK = some sp →
    (∃ ga gb : F.Carrier desc, sp.pk = { a := F.encode desc ga, b := F.encode desc gb }) ∧
      sp.trap < F.order desc
  hct : ∀ ct, st.simCT = some ct →
    pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc) ct = ct

private noncomputable def pvwSimInitState (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) : PVWSimState :=
  { crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y z, alpha := α.val, y := y.val }

variable {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}

private theorem PVWSimCanonInv.clampCRS {st : PVWSimState} (hst : PVWSimCanonInv F desc st) :
    clampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc) st.crs = st.crs := by
  obtain ⟨α, y, z, hcrs⟩ := hst.hcrs
  exact hcrs ▸ clampCRS_crsOfExponents F.toPrimeOrderGroupFamily desc α y z

private theorem PVWSimCanonInv.sanitize {st : PVWSimState} (hst : PVWSimCanonInv F desc st) :
    sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) st = st := by
  cases st with
  | mk crs alpha y simPK simCT recDone =>
    simp only [sanitizePVWSimState, PVWSimState.mk.injEq, and_true]
    refine ⟨hst.clampCRS, Nat.mod_eq_of_lt hst.halpha, Nat.mod_eq_of_lt hst.hy, ?_, ?_⟩
    · cases simPK with
      | none => rfl
      | some sp =>
        obtain ⟨⟨ga, gb, hpkEq⟩, htr⟩ := hst.hpk sp rfl
        have hpc : pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound desc) sp.pk = sp.pk :=
          hpkEq ▸ pvwClampRecvMsg_encode F.toPrimeOrderGroupFamily desc ga gb
        simp only [Option.map_some, hpc, Nat.mod_eq_of_lt htr]
    · cases simCT with
      | none => rfl
      | some ct => simp only [Option.map_some, hst.hct ct rfl]

private theorem sanitize_simCT_canon {stS : PVWSimState} (hst : PVWSimCanonInv F desc stS)
    (ct : PVWSendMsg) :
    sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
        { stS with simCT := some ct } =
      { stS with simCT := some (pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        ct) } := by
  have hcl := hst.sanitize
  cases stS
  simp only [sanitizePVWSimState, PVWSimState.mk.injEq] at hcl ⊢
  obtain ⟨hcrs, hα, hy, hpk, -, -⟩ := hcl
  exact ⟨hcrs, hα, hy, hpk, rfl, trivial⟩

private theorem pvwSimInitState_canonInv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) : PVWSimCanonInv F desc (pvwSimInitState F desc α y z) :=
  ⟨⟨α, y, z, rfl⟩, by simp [pvwSimInitState, crsOfExponents], α.val_lt, y.val_lt,
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem pvwSimInitState_eq_of_val (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) :
    (⟨⟨F.smul (desc, α.val, F.encode desc (F.generator desc)),
        F.smul (desc, y.val, F.encode desc (F.generator desc)),
        F.smul (desc, z.val, F.encode desc (F.generator desc))⟩,
      α.val, y.val, none, none, false⟩ : PVWSimState) = pvwSimInitState F desc α y z := by
  simp only [pvwSimInitState, crsOfExponents, F.toPrimeOrderGroupFamily.smul_encode,
    ZMod.natCast_zmod_val]

private theorem pvwSimInitState_eq_ddh (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) :
    (⟨⟨F.smul (desc, α.val, F.encode desc (F.generator desc)),
        F.smul (desc, y.val, F.encode desc (F.generator desc)),
        F.smul (desc, y.val, F.smul (desc, α.val, F.encode desc (F.generator desc)))⟩,
      α.val, y.val, none, none, false⟩ : PVWSimState) = pvwSimInitState F desc α y (α * y) := by
  simp only [pvwSimInitState, ddhCRS_eq_crsOfExponents F.toPrimeOrderGroupFamily desc,
    ZMod.natCast_zmod_val]

private theorem simStep_closeEval_eq (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (s₀ : PVWSimState) (nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (stS : PVWSimState)
    (fSt : OTState Bool) :
    Machine.closeEval (((pvwSimFromInit F d κ C s₀).handle (.inr nq)).run (stS, fSt)) =
      (evalFotSimProg C (((pvwOTSimAt F (d κ) κ C).handle nq).run stS) fSt).map
        (fun ((r, stS'), fSt') => (r, (stS', fSt'))) := by
  dsimp only [pvwSimFromInit]
  erw [execMachine_handle_inr (fot Bool).toProtocol (pvwOTSim F d) κ C nq (stS, fSt),
    Machine.closeEval_map]
  rfl

private theorem idealStep_closeEval_eq (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (s₀ : PVWSimState) (nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (stS : PVWSimState)
    (fSt : OTState Bool) :
    Machine.closeEval (((pvwIdealFromInit F d κ C s₀).handle (.inr nq)).run (stS, fSt)) =
      (evalFotSimProg C (((pvwOTSimAtIdeal F (d κ) C).handle nq).run stS) fSt).map
        (fun ((r, stS'), fSt') => (r, (stS', fSt'))) := by
  change pvwIdealStep F d κ C (.inr nq) (stS, fSt) = _
  rw [pvwIdealStep_inr]
  rfl

/-! ### Exact corrupt-both execution identity (`0 ∈ C ∧ 1 ∈ C`) -/

private theorem eval_pvwOT_corruptBoth_step (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) (s₀ : PVWSimState)
    (hs₀ : PVWSimCanonInv F (d κ) s₀)
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) :
    ∃ r,
      Machine.closeEval (((pvwFixedCRSMachineSampled F (d κ) s₀.crs κ C).handle q).run {}) =
        PMF.pure (r, {}) ∧
      Machine.closeEval (((pvwSimFromInit F d κ C s₀).handle q).run (s₀, {})) =
        PMF.pure (r, (s₀, {})) := by
  have hsanP : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) ({} : PVWState) = {} := rfl
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | ⟨i, ⟨⟩⟩ | ⟨⟩
  · have hi : i ∈ C := by fin_cases i <;> assumption
    refine ⟨none, ?_, ?_⟩
    · uc_norm [pvwFixedCRSMachineSampled, pvwStep, hi, ↓reduceIte, hsanP, StateT.run]
    · change pvwIdealStep F d κ C (.inl (i, x)) (s₀, {}) = _
      exact pvwIdealStep_inl_of_mem F d κ hi x s₀ {}
  · refine ⟨.inl none, ?_, ?_⟩
    · uc_norm [pvwFixedCRSMachineSampled, StateT.run, hsanP]
    · rw [simStep_closeEval_eq]
      simp only [pvwOTSimAt, hs₀.sanitize, StateT.run, evalFotSimProg_pure, PMF.pure_map]
      rfl
  · let r : PVWNetReply := match nq with
      | .readPK => .inr (.inl (.pk none))
      | .readCT => .inr (.inl (.ct none))
      | _ => .inr (.inl .ack)
    refine ⟨r, ?_, ?_⟩
    · cases nq <;>
        (simp only [r, pvwFixedCRSMachineSampled, pvwStep, hsanP, StateT.run]
         try simp only [h0, ↓reduceIte]
         try simp only [h1, ↓reduceIte]
         uc_norm [hsanP])
    · rw [simStep_closeEval_eq]
      cases nq <;>
        (simp only [r, pvwOTSimAt, hs₀.sanitize, StateT.run]
         try simp only [h0, ↓reduceIte]
         try simp only [h1, decide_true, Bool.true_or, ↓reduceIte]
         simp only [evalFotSimProg_pure, PMF.pure_map]
         rfl)
  · have hi : i ∈ C := by fin_cases i <;> assumption
    refine ⟨.inr (.inr (.inl (some s₀.crs))), ?_, ?_⟩
    · uc_norm [pvwFixedCRSMachineSampled, hsanP, hs₀.clampCRS, hi, ↓reduceIte, StateT.run]
    · rw [simStep_closeEval_eq]
      simp only [pvwOTSimAt, hs₀.sanitize, hi, ↓reduceIte, StateT.run, evalFotSimProg_pure,
        PMF.pure_map]
      rfl
  · refine ⟨.inr (.inr (.inr s₀.crs)), ?_, ?_⟩
    · uc_norm [pvwFixedCRSMachineSampled, hsanP, hs₀.clampCRS, StateT.run]
    · rw [simStep_closeEval_eq]
      simp only [pvwOTSimAt, hs₀.sanitize, StateT.run, evalFotSimProg_pure, PMF.pure_map]
      rfl

end SimCore

/-- When both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`), running `pvwOTProtocol` with `dummyAdversary`
is identically distributed to running `fot Bool` with `pvwOTSim`. -/
theorem eval_exec_pvwOT_corruptBoth (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval := by
  have hnot' : (decide ((0 : Fin 2) ∉ C) && decide ((1 : Fin 2) ∈ C)) = false := by
    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not]
    exact Or.inl h0
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS, exec, eval_exec_pvwSim_eq_bind_init]
  dsimp only [pvwOTSimAt]
  simp only [hnot', Bool.false_eq_true, ↓reduceIte, pvwCRS, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun y => ?_))
  let q := F.order (d κ)
  let s₀ := pvwSimInitState F (d κ) (α : ZMod q) (y : ZMod q) ((α : ZMod q) * (y : ZMod q))
  have hs₀ : PVWSimCanonInv F (d κ) s₀ := pvwSimInitState_canonInv F (d κ) _ _ _
  simp_rw [← ZMod.val_natCast (n := F.order (d κ)), pvwSimInitState_eq_ddh F (d κ)]
  rw [ddhCRS_eq_crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y]
  refine Machine.eval_run_eq_of_kernel (pvwFixedCRSMachineSampled F (d κ) s₀.crs κ C)
    (pvwSimFromInit F d κ C s₀) (fun st => st = (s₀, {})) (fun _ => PMF.pure {})
    (fun q _ hEq => by
      subst hEq
      obtain ⟨r, h₁, h₂⟩ := eval_pvwOT_corruptBoth_step d κ h0 h1 s₀ hs₀ q
      erw [PMF.pure_bind, h₁, h₂, PMF.pure_bind, PMF.pure_map])
    (fun q _ hEq _ hy => by
      subst hEq
      obtain ⟨_, _, h₂⟩ := eval_pvwOT_corruptBoth_step d κ h0 h1 s₀ hs₀ q
      erw [h₂, PMF.mem_support_pure_iff] at hy
      cases hy
      rfl)
    (by simp [pvwSimFromInit, pvwFixedCRSMachineSampled])
    (fun _ hst => by
      dsimp only [pvwSimFromInit] at hst
      simp only [ProbComp.eval_pure, PMF.support_pure] at hst
      exact hst)
    (Z κ z)

/-! ### Simulator draw budget and compositional `SimProgClose` combinators -/

section SimCloseHelpers

private noncomputable def pvwSimBudget (C : Finset (Fin 2)) (κ : ℕ) (stS : PVWSimState) :
    ℝ≥0∞ :=
  ((((if (1 : Fin 2) ∈ C then (0 : ℝ≥0)
      else if stS.simPK.isSome then 0
      else if (0 : Fin 2) ∈ C then 1 else 2) +
    (if (0 : Fin 2) ∈ C then (0 : ℝ≥0)
      else if stS.simCT.isSome then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞)

private abbrev SimContOk {α : Type} (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2))
    (k₁ k₂ : PVWNetReply × (PVWSimState × OTState Bool) → PMF α) : Prop :=
  ∀ r st' fSt', PVWSimCanonInv F desc st' →
    CloseTo (k₁ (r, (st', fSt'))) (k₂ (r, (st', fSt'))) (pvwSimBudget C κ st')

private theorem pvwSimBudget_add_simPK_eq {C : Finset (Fin 2)} {κ : ℕ}
    (h1 : (1 : Fin 2) ∉ C) (stS : PVWSimState) (hpk : stS.simPK = none) (sp : PVWSimPK) :
    (((if (0 : Fin 2) ∈ C then (1 : ℝ≥0) else 2) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) +
        pvwSimBudget C κ { stS with simPK := some sp } =
      pvwSimBudget C κ stS := by
  simp only [pvwSimBudget, h1, ↓reduceIte, hpk, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, coe_div_two_pow_add]
  congr 1
  split_ifs <;> ring

private theorem pvwSimBudget_add_simCT_eq {C : Finset (Fin 2)} {κ : ℕ}
    (h0 : (0 : Fin 2) ∉ C) (stS : PVWSimState) (hct : stS.simCT = none) (ct : PVWSendMsg) :
    (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + pvwSimBudget C κ { stS with simCT := some ct } =
      pvwSimBudget C κ stS := by
  simp only [pvwSimBudget, h0, ↓reduceIte, hct, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, coe_div_two_pow_add]
  congr 1
  ring

private structure SimProgClose {α : Type} (C : Finset (Fin 2)) (fSt : OTState Bool)
    (k₁ k₂ : PVWNetReply × (PVWSimState × OTState Bool) → PMF α)
    (p₁ p₂ : FotSimM (PVWNetReply × PVWSimState)) (b : ℝ≥0∞) : Prop where
  out : CloseTo
    ((evalFotSimProg C p₁ fSt).bind fun ((r, stS), fSt') => k₁ (r, (stS, fSt')))
    ((evalFotSimProg C p₂ fSt).bind fun ((r, stS), fSt') => k₂ (r, (stS, fSt'))) b

variable {α : Type} {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc} {κ : ℕ}
  {C : Finset (Fin 2)} {fSt : OTState Bool}
  {k₁ k₂ : RoutedNetR (OTOutput Bool) PVWFullNetR × (PVWSimState × OTState Bool) → PMF α}

private theorem SimProgClose.pure_eq {r : PVWNetReply} {stS stS' : PVWSimState}
    (hst' : PVWSimCanonInv F desc stS') (hk : SimContOk F desc κ C k₁ k₂)
    (hle : pvwSimBudget C κ stS' ≤ pvwSimBudget C κ stS := by simp [pvwSimBudget]) :
    SimProgClose C fSt k₁ k₂ (pure (r, stS')) (pure (r, stS')) (pvwSimBudget C κ stS) := by
  refine ⟨?_⟩
  simp only [evalFotSimProg_pure, PMF.pure_bind]
  exact (hk r stS' fSt hst').mono hle

private theorem SimProgClose.pure_san {r : PVWNetReply} {stS stS' : PVWSimState}
    (hst' : PVWSimCanonInv F desc stS') (hk : SimContOk F desc κ C k₁ k₂)
    (hle : pvwSimBudget C κ stS' ≤ pvwSimBudget C κ stS := by simp [pvwSimBudget]) :
    SimProgClose C fSt k₁ k₂
      (pure (r, sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (F.order desc) stS'))
      (pure (r, stS')) (pvwSimBudget C κ stS) := by
  rw [hst'.sanitize]
  exact SimProgClose.pure_eq hst' hk hle

private theorem SimProgClose.bind_same {γ : Type} {b : ℝ≥0∞} (p : FotSimM γ)
    (f₁ f₂ : γ → FotSimM (PVWNetReply × PVWSimState))
    (hf : ∀ x fSt', SimProgClose C fSt' k₁ k₂ (f₁ x) (f₂ x) b) :
    SimProgClose C fSt k₁ k₂ (p >>= f₁) (p >>= f₂) b := by
  refine ⟨?_⟩
  simp only [evalFotSimProg_bind, PMF.bind_bind]
  exact CloseTo.bind_right _ fun ⟨x, fSt'⟩ _ => (hf x fSt').out

private theorem SimProgClose.queryStatus {r : PVWNetReply} {stS : PVWSimState}
    (hst : PVWSimCanonInv F desc stS) (cond : OTStatus → Bool)
    (p₁ p₂ : FotSimM (PVWNetReply × PVWSimState)) (hk : SimContOk F desc κ C k₁ k₂)
    (hp : ∀ fSt', SimProgClose C fSt' k₁ k₂ p₁ p₂ (pvwSimBudget C κ stS)) :
    SimProgClose C fSt k₁ k₂
      (queryNet (.inr .query) >>= fun
        | .inr (.status s) => if cond s then p₁ else pure (r, stS)
        | _ => pure (r, stS))
      (queryNet (.inr .query) >>= fun
        | .inr (.status s) => if cond s then p₂ else pure (r, stS)
        | _ => pure (r, stS))
      (pvwSimBudget C κ stS) := by
  refine SimProgClose.bind_same _ _ _ fun resp fSt' => ?_
  rcases resp with _ | br
  · exact SimProgClose.pure_eq hst hk
  · cases br with
    | status s =>
      cases hc : cond s
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact SimProgClose.pure_eq hst hk
      · simp only [hc, ↓reduceIte]
        exact hp fSt'
    | ack => exact SimProgClose.pure_eq hst hk

private theorem SimProgClose.sampleEncPair (h0 : (0 : Fin 2) ∉ C) {stS : PVWSimState}
    (hst : PVWSimCanonInv F desc stS) (hct : stS.simCT = none) (ga gb : F.Carrier desc)
    (msgs : OTMessages Bool) (hk : SimContOk F desc κ C k₁ k₂) :
    let Fp := F.toPrimeOrderGroupFamily
    let pk : PVWRecvMsg := { a := F.encode desc ga, b := F.encode desc gb }
    SimProgClose C fSt k₁ k₂
      (ProbOracleComp.sample (pvwSampleEncPairSampled Fp desc κ stS.crs pk msgs) >>= fun ct =>
        pure (.inr (.inl .ack), sanitizePVWSimState (Fp.elemLenBound desc) (F.order desc)
          { stS with simCT := some ct }))
      (ProbOracleComp.sample (pvwSampleEncPair Fp desc stS.crs pk msgs) >>= fun ct =>
        pure (.inr (.inl .ack), { stS with simCT := some ct }))
      (pvwSimBudget C κ stS) := by
  refine ⟨?_⟩
  simp only [evalFotSimProg_bind, evalFotSimProg_sample, evalFotSimProg_pure,
    pmf_norm, sanitize_simCT_canon hst]
  rw [← pvwSimBudget_add_simCT_eq h0 stS hct ⟨⟨[], []⟩, ⟨[], []⟩⟩]
  exact closeTo_pvwSampleEncPairSampled F.toPrimeOrderGroupFamily desc κ hst.hcrs ga gb msgs
    (ε := pvwSimBudget C κ { stS with simCT := some ⟨⟨[], []⟩, ⟨[], []⟩⟩ })
    (fun ct => k₁ (.inr (.inl .ack), ({ stS with simCT := some ct }, fSt)))
    (fun ct => k₂ (.inr (.inl .ack), ({ stS with simCT := some ct }, fSt)))
    fun ct hbd => hk _ { stS with simCT := some ct } fSt
      { hst with hct := fun _ hc => Option.some.inj hc ▸ hbd }

private theorem smul_mul_mod_eq_smul_h {stS : PVWSimState} (hst : PVWSimCanonInv F desc stS)
    (w : ZMod (F.order desc)) :
    F.smul (desc, (w.val * stS.alpha) % F.order desc, F.encode desc (F.generator desc)) =
      F.smul (desc, w.val, stS.crs.h) := by
  rw [hst.hcrsH, ← ZMod.val_natCast (n := F.order desc),
    F.toPrimeOrderGroupFamily.smul_encode, F.toPrimeOrderGroupFamily.smul_encode,
    ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val, smul_smul]

private theorem PVWSimCanonInv.with_pk_corrupt0 {stS : PVWSimState}
    (hst : PVWSimCanonInv F desc stS) (w : ZMod (F.order desc)) :
    PVWSimCanonInv F desc
      { stS with simPK := some ⟨{
          a := F.smul (desc, w.val, F.encode desc (F.generator desc)),
          b := F.smul (desc, w.val, stS.crs.h) }, w.val⟩ } :=
  { hst with hpk := fun _ h => Option.some.inj h ▸
      ⟨⟨w • F.generator desc, (w * (stS.alpha : ZMod (F.order desc))) • F.generator desc, by
          rw [hst.hcrsH, F.toPrimeOrderGroupFamily.smul_encode,
            F.toPrimeOrderGroupFamily.smul_encode, ZMod.natCast_zmod_val, smul_smul]⟩, w.val_lt⟩ }

private theorem PVWSimCanonInv.with_pk_honest0 {stS : PVWSimState}
    (hst : PVWSimCanonInv F desc stS) (w₁ w₂ : ZMod (F.order desc)) :
    PVWSimCanonInv F desc
      { stS with simPK := some ⟨{
          a := F.smul (desc, w₁.val, F.encode desc (F.generator desc)),
          b := F.smul (desc, w₂.val, F.encode desc (F.generator desc)) }, 0⟩ } :=
  { hst with hpk := fun _ h => Option.some.inj h ▸
      ⟨⟨w₁ • F.generator desc, w₂ • F.generator desc, by
          simp only [F.toPrimeOrderGroupFamily.smul_encode, ZMod.natCast_zmod_val]⟩,
        (F.prime_order desc).pos⟩ }

private theorem SimProgClose.sample_one (h1 : (1 : Fin 2) ∉ C) (h0 : (0 : Fin 2) ∈ C)
    {stS : PVWSimState} (hpk : stS.simPK = none)
    {g₁ g₂ : ℕ → FotSimM (PVWNetReply × PVWSimState)}
    (hmod : ∀ w : ℕ, g₁ w = g₁ (w % F.order desc))
    (hf : ∀ w : ZMod (F.order desc),
      SimProgClose C fSt k₁ k₂ (g₁ w.val) (g₂ w.val)
        (pvwSimBudget C κ { stS with simPK := some ⟨{ a := [], b := [] }, 0⟩ })) :
    SimProgClose C fSt k₁ k₂
      (ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleExp κ desc) >>= g₁)
      (ProbOracleComp.sample (pvwUnifExp (F.order desc)) >>= g₂)
      (pvwSimBudget C κ stS) := by
  refine ⟨?_⟩
  simp only [evalFotSimProg_bind, evalFotSimProg_sample, pmf_norm, bind_eval_pvwUnifExp]
  have hL :
      (fun w : ℕ => (evalFotSimProg C (g₁ w) fSt).bind fun ((r, st), fSt') => k₁ (r, (st, fSt'))) =
      (fun w : ℕ => (evalFotSimProg C (g₁ (w : ZMod (F.order desc)).val) fSt).bind
        fun ((r, st), fSt') => k₁ (r, (st, fSt'))) :=
    funext fun w => by rw [ZMod.val_natCast, ← hmod w]
  rw [hL, ← pvwSimBudget_add_simPK_eq h1 stS hpk ⟨{ a := [], b := [] }, 0⟩]
  simp only [h0, ↓reduceIte]
  exact closeTo_sampleExp_bind F.toPrimeOrderGroupFamily desc κ
    (ε := pvwSimBudget C κ { stS with simPK := some ⟨{ a := [], b := [] }, 0⟩ })
    (fun w => (evalFotSimProg C (g₁ w.val) fSt).bind fun ((r, st), fSt') => k₁ (r, (st, fSt')))
    (fun w => (evalFotSimProg C (g₂ w.val) fSt).bind fun ((r, st), fSt') => k₂ (r, (st, fSt')))
    fun w => (hf w).out

private theorem SimProgClose.sample_two (h1 : (1 : Fin 2) ∉ C) (h0 : (0 : Fin 2) ∉ C)
    {stS : PVWSimState} (hpk : stS.simPK = none)
    {g₁ g₂ : ℕ → ℕ → FotSimM (PVWNetReply × PVWSimState)}
    (hmod : ∀ w₁ w₂ : ℕ, g₁ w₁ w₂ = g₁ (w₁ % F.order desc) (w₂ % F.order desc))
    (hf : ∀ w₁ w₂ : ZMod (F.order desc),
      SimProgClose C fSt k₁ k₂ (g₁ w₁.val w₂.val) (g₂ w₁.val w₂.val)
        (pvwSimBudget C κ { stS with simPK := some ⟨{ a := [], b := [] }, 0⟩ })) :
    SimProgClose C fSt k₁ k₂
      (ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleExp κ desc) >>= fun w₁ =>
        ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleExp κ desc) >>= fun w₂ => g₁ w₁ w₂)
      (ProbOracleComp.sample (pvwUnifExp (F.order desc)) >>= fun w₁ =>
        ProbOracleComp.sample (pvwUnifExp (F.order desc)) >>= fun w₂ => g₂ w₁ w₂)
      (pvwSimBudget C κ stS) := by
  refine ⟨?_⟩
  simp only [evalFotSimProg_bind, evalFotSimProg_sample, pmf_norm, bind_eval_pvwUnifExp]
  have hL :
      (fun w₁ : ℕ => (F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun w₂ =>
        (evalFotSimProg C (g₁ w₁ w₂) fSt).bind fun ((r, st), fSt') => k₁ (r, (st, fSt'))) =
      (fun w₁ : ℕ => (F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.bind fun w₂ =>
        (evalFotSimProg C (g₁ (w₁ : ZMod (F.order desc)).val (w₂ : ZMod (F.order desc)).val)
          fSt).bind fun ((r, st), fSt') => k₁ (r, (st, fSt'))) :=
    funext fun w₁ => congrArg _ (funext fun w₂ => by
      rw [ZMod.val_natCast, ZMod.val_natCast, ← hmod w₁ w₂])
  rw [hL, ← pvwSimBudget_add_simPK_eq h1 stS hpk ⟨{ a := [], b := [] }, 0⟩]
  simp only [h0, ↓reduceIte]
  exact closeTo_sampleExp_bind2 F.toPrimeOrderGroupFamily desc κ
    (ε := pvwSimBudget C κ { stS with simPK := some ⟨{ a := [], b := [] }, 0⟩ })
    (fun w₁ w₂ =>
      (evalFotSimProg C (g₁ w₁.val w₂.val) fSt).bind fun ((r, st), fSt') => k₁ (r, (st, fSt')))
    (fun w₁ w₂ =>
      (evalFotSimProg C (g₂ w₁.val w₂.val) fSt).bind fun ((r, st), fSt') => k₂ (r, (st, fSt')))
    fun w₁ w₂ => (hf w₁ w₂).out

/-! ### Per-query simulator closeness steps -/

private theorem closeTo_simStep_readPK (stS : PVWSimState) (hst : PVWSimCanonInv F desc stS)
    (hk : SimContOk F desc κ C k₁ k₂) :
    SimProgClose C fSt k₁ k₂
      (((pvwOTSimAt F desc κ C).handle (.inr (.inl .readPK))).run stS)
      (((pvwOTSimAtIdeal F desc C).handle (.inr (.inl .readPK))).run stS)
      (pvwSimBudget C κ stS) := by
  simp only [pvwOTSimAt, pvwOTSimAtIdeal, hst.sanitize, StateT.run]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
  · exact SimProgClose.pure_eq hst hk
  · cases hpk : stS.simPK with
    | some _ => exact SimProgClose.pure_eq hst hk
    | none =>
      refine SimProgClose.queryStatus hst (·.receiverReady) _ _ hk fun _ => ?_
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
      · refine SimProgClose.sample_one h1 h0 hpk (fun _ => by simp only [Nat.mod_mod]) fun w => ?_
        simp only [Nat.mod_eq_of_lt w.val_lt, smul_mul_mod_eq_smul_h hst w]
        exact SimProgClose.pure_san (hst.with_pk_corrupt0 w) hk
      · refine SimProgClose.sample_two h1 h0 hpk (fun _ _ => by simp only [Nat.mod_mod])
          fun w₁ w₂ => ?_
        simp only [Nat.mod_eq_of_lt w₁.val_lt, Nat.mod_eq_of_lt w₂.val_lt]
        exact SimProgClose.pure_san (hst.with_pk_honest0 w₁ w₂) hk

private theorem closeTo_simStep_deliverPK_honest1 (h0 : (0 : Fin 2) ∉ C) (pk : PVWRecvMsg)
    (stS : PVWSimState) (hst : PVWSimCanonInv F desc stS) {sp : PVWSimPK}
    (hpk : stS.simPK = some sp) (hct : stS.simCT = none) (hk : SimContOk F desc κ C k₁ k₂) :
    let Fp := F.toPrimeOrderGroupFamily
    SimProgClose C fSt k₁ k₂
      (if pk = sp.pk then
          ProbOracleComp.sample (pvwSampleEncPairSampled Fp desc κ stS.crs sp.pk ⟨false, false⟩) >>=
            fun ct => pure (.inr (.inl .ack),
              sanitizePVWSimState (Fp.elemLenBound desc) (F.order desc)
                { stS with simCT := some ct })
        else pure (.inr (.inl .ack),
          sanitizePVWSimState (Fp.elemLenBound desc) (F.order desc) stS))
      (if pk = sp.pk then
          ProbOracleComp.sample (pvwSampleEncPair Fp desc stS.crs sp.pk ⟨false, false⟩) >>=
            fun ct => pure (.inr (.inl .ack), { stS with simCT := some ct })
        else pure (.inr (.inl .ack), stS))
      (pvwSimBudget C κ stS) := by
  by_cases heq : pk = sp.pk
  · obtain ⟨⟨ga, gb, hpkEq⟩, _⟩ := hst.hpk sp hpk
    simp only [heq, ↓reduceIte, hpkEq]
    exact SimProgClose.sampleEncPair h0 hst hct ga gb ⟨false, false⟩ hk
  · simp only [heq, ↓reduceIte]
    exact SimProgClose.pure_san hst hk

private theorem closeTo_simStep_deliverPK (pk : PVWRecvMsg) (stS : PVWSimState)
    (hst : PVWSimCanonInv F desc stS) (hk : SimContOk F desc κ C k₁ k₂) :
    SimProgClose C fSt k₁ k₂
      (((pvwOTSimAt F desc κ C).handle (.inr (.inl (.deliverPK pk)))).run stS)
      (((pvwOTSimAtIdeal F desc C).handle (.inr (.inl (.deliverPK pk)))).run stS)
      (pvwSimBudget C κ stS) := by
  simp only [pvwOTSimAt, pvwOTSimAtIdeal, hst.sanitize, StateT.run]
  by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
  · exact SimProgClose.pure_eq hst hk
  · cases hct : stS.simCT with
    | some _ => exact SimProgClose.pure_eq hst hk
    | none =>
      by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
      · by_cases hv : (F.isElem (desc, pk.a) && F.isElem (desc, pk.b)) = true
        · obtain ⟨ga, gb, rfl⟩ := exists_encode_of_isElem_recvMsg F desc hv
          simp only [hv, ↓reduceIte]
          exact SimProgClose.queryStatus hst (·.senderReady) _ _ hk fun _ =>
            SimProgClose.bind_same _ _ _ fun _ _ =>
              SimProgClose.bind_same _ _ _ fun _ _ =>
                SimProgClose.bind_same _ _ _ fun _ _ =>
                  SimProgClose.sampleEncPair h0 hst hct ga gb _ hk
        · simp only [Bool.eq_false_iff.mpr hv, Bool.false_eq_true, ↓reduceIte]
          exact SimProgClose.pure_eq hst hk
      · refine SimProgClose.queryStatus hst (fun s => s.senderReady && s.receiverReady) _ _ hk
          fun _ => ?_
        cases hpk : stS.simPK with
        | some _ =>
          simp only [pure_bind]
          exact closeTo_simStep_deliverPK_honest1 h0 pk stS hst hpk hct hk
        | none =>
          simp only [pure_bind]
          refine SimProgClose.sample_two h1 h0 hpk (fun _ _ => by simp only [Nat.mod_mod])
            fun w₁ w₂ => ?_
          simp only [Nat.mod_eq_of_lt w₁.val_lt, Nat.mod_eq_of_lt w₂.val_lt, ← hct]
          exact closeTo_simStep_deliverPK_honest1 h0 pk _ (hst.with_pk_honest0 w₁ w₂) rfl hct hk

private theorem closeTo_simStep_deliverCT (ct : PVWSendMsg) (stS : PVWSimState)
    (hst : PVWSimCanonInv F desc stS) (hk : SimContOk F desc κ C k₁ k₂) :
    SimProgClose C fSt k₁ k₂
      (((pvwOTSimAt F desc κ C).handle (.inr (.inl (.deliverCT ct)))).run stS)
      (((pvwOTSimAtIdeal F desc C).handle (.inr (.inl (.deliverCT ct)))).run stS)
      (pvwSimBudget C κ stS) := by
  simp only [pvwOTSimAt, pvwOTSimAtIdeal, hst.sanitize, StateT.run]
  by_cases hg : (decide ((1 : Fin 2) ∈ C) || stS.recDone) = true
  · simp only [hg, ↓reduceIte]
    exact SimProgClose.pure_eq hst hk
  · have hgF : (decide ((1 : Fin 2) ∈ C) || stS.recDone) = false := Bool.eq_false_iff.mpr hg
    have h1 : (1 : Fin 2) ∉ C := decide_eq_false_iff_not.mp (Bool.or_eq_false_iff.mp hgF).1
    simp only [hgF, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    · refine SimProgClose.queryStatus hst (·.receiverReady) _ _ hk fun _ => ?_
      cases hpk : stS.simPK with
      | some _ =>
        simp only [pure_bind]
        exact SimProgClose.bind_same _ _ _ fun _ _ => SimProgClose.bind_same _ _ _ fun _ _ =>
          SimProgClose.pure_san { hst with hpk := hst.hpk } hk
      | none =>
        simp only [pure_bind]
        refine SimProgClose.sample_one h1 h0 hpk (fun _ => by simp only [Nat.mod_mod]) fun w => ?_
        simp only [Nat.mod_eq_of_lt w.val_lt, smul_mul_mod_eq_smul_h hst w]
        let hinv := hst.with_pk_corrupt0 w
        exact SimProgClose.bind_same _ _ _ fun _ _ => SimProgClose.bind_same _ _ _ fun _ _ =>
          SimProgClose.pure_san { hinv with hpk := hinv.hpk } hk le_rfl
    · cases hmatch : stS.simCT == some ct
      · exact SimProgClose.pure_eq hst hk
      · exact SimProgClose.bind_same _ _ _ fun _ _ =>
          SimProgClose.pure_san { hst with hpk := hst.hpk } hk

private theorem closeTo_eval_run_pvwSimFromInit {β : Type} (d : ℕ → F.Desc) (κ : ℕ)
    (C : Finset (Fin 2)) (s₀ : PVWSimState) (hs₀ : PVWSimCanonInv F (d κ) s₀)
    (prog : ProbOracleComp PVWExecSpec β) :
    CloseTo ((pvwSimFromInit F d κ C s₀).run prog).eval
      ((pvwIdealFromInit F d κ C s₀).run prog).eval
      (pvwSimBudget C κ s₀) := by
  refine Machine.closeTo_eval_run (pvwSimFromInit F d κ C s₀) (pvwIdealFromInit F d κ C s₀)
    (fun s₁ s₂ => s₁ = s₂ ∧ PVWSimCanonInv F (d κ) s₂.1)
    (fun s => pvwSimBudget C κ s.1) (pvwSimBudget C κ s₀) prog ?_ ?_
  · intro k₁ k₂ hk
    dsimp only [pvwSimFromInit, pvwIdealFromInit] at k₁ k₂ hk ⊢
    simpa only [ProbComp.eval_pure, PMF.pure_bind] using hk (s₀, {}) (s₀, {}) ⟨rfl, hs₀⟩
  · intro q s₁ ⟨stS, fSt⟩ k₁ k₂ ⟨hEq, hst⟩ hk
    dsimp only [pvwSimFromInit, pvwIdealFromInit] at s₁ k₁ k₂ hEq hk
    subst s₁
    have hk' : ∀ r st' fSt', PVWSimCanonInv F (d κ) st' →
        CloseTo (k₁ (r, (st', fSt'))) (k₂ (r, (st', fSt'))) (pvwSimBudget C κ st') :=
      fun r st' fSt' hi => hk r (st', fSt') (st', fSt') ⟨rfl, hi⟩
    rcases q with ⟨i, x⟩ | nq
    · change CloseTo ((pvwIdealStep F d κ C (.inl (i, x)) (stS, fSt)).bind k₁)
        ((pvwIdealStep F d κ C (.inl (i, x)) (stS, fSt)).bind k₂) (pvwSimBudget C κ stS)
      by_cases hi : i ∈ C
      · rw [pvwIdealStep_inl_of_mem F d κ hi, PMF.pure_bind, PMF.pure_bind]
        exact hk' none stS fSt hst
      · rw [pvwIdealStep_inl_of_notMem F d κ hi]
        erw [PMF.bind_map, PMF.bind_map]
        exact CloseTo.bind_right _ fun p _ => hk' p.1 stS p.2 hst
    · dsimp only [PVWExecSpec, execSpec, protocolSpec] at k₁ k₂ hk' ⊢
      rw [simStep_closeEval_eq, idealStep_closeEval_eq]
      erw [PMF.bind_map, PMF.bind_map]
      suffices h : SimProgClose C fSt k₁ k₂
          (((pvwOTSimAt F (d κ) κ C).handle nq).run stS)
          (((pvwOTSimAtIdeal F (d κ) C).handle nq).run stS)
          (pvwSimBudget C κ stS) from h.out
      rcases nq with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
      case inr.inl.readPK => exact closeTo_simStep_readPK stS hst hk'
      case inr.inl.deliverPK => exact closeTo_simStep_deliverPK pk stS hst hk'
      case inr.inl.deliverCT => exact closeTo_simStep_deliverCT ct stS hst hk'
      case inr.inl.abort =>
        simp only [pvwOTSimAt, pvwOTSimAtIdeal, hst.sanitize, StateT.run]
        cases decide ((1 : Fin 2) ∈ C) || stS.recDone
        · exact SimProgClose.bind_same _ _ _ fun _ _ =>
            SimProgClose.pure_san { hst with hpk := hst.hpk } hk'
        · exact SimProgClose.pure_eq hst hk'
      all_goals
        simp only [pvwOTSimAt, pvwOTSimAtIdeal, hst.sanitize, StateT.run]
        exact SimProgClose.pure_eq hst hk'

end SimCloseHelpers

/-! ### Simulator initialization switching and headline theorem -/

/-- Switching the fair-coin (`sampleExp`) sanitized simulator `pvwOTSim` to `pvwOTSimIdeal` against
`fot Bool` yields `CloseTo` distance at most
`((if 0 ∉ C ∧ 1 ∈ C then 3 else 2) + (if 1 ∈ C then 0 else if 0 ∈ C then 1 else 2) +
  (if 0 ∈ C then 0 else 4)) / 2 ^ κ`
(`8 / 2 ^ κ`, `3 / 2 ^ κ`, `7 / 2 ^ κ`, `2 / 2 ^ κ` on `∅`, `{0}`, `{1}`, `{0, 1}`). -/
-- game-spelling: exempt[ennreal-in-signature] (Probability.CloseTo uses ℝ≥0∞; moved verbatim)
theorem closeTo_eval_exec_pvwOTSim_ideal (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    CloseTo (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval
      (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval
      ((((if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then (3 : ℝ≥0) else 2) +
        (if (1 : Fin 2) ∈ C then 0 else if (0 : Fin 2) ∈ C then 1 else 2) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  let desc := d κ
  let Fp := F.toPrimeOrderGroupFamily
  let q := F.order desc
  let sOf := pvwSimInitState F desc
  have hbud (n : ℝ≥0) :
      (((n + (if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else if (0 : Fin 2) ∈ C then 1 else 2) +
          (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
        (((n / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) + pvwSimBudget C κ (sOf 0 0 0) := by
    simp only [pvwSimBudget, sOf, pvwSimInitState, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, coe_div_two_pow_add, add_assoc]
  rw [exec, eval_exec_pvwSim_eq_bind_init, exec, eval_exec_pvwIdeal_eq_bind_init]
  dsimp only [pvwOTSimAt, pvwOTSimAtIdeal]
  by_cases hC : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
  · have hC' : (decide ((0 : Fin 2) ∉ C) && decide ((1 : Fin 2) ∈ C)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true_iff.mpr hC.1, decide_eq_true_iff.mpr hC.2⟩
    simp only [hC', ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, bind_eval_pvwUnifExp]
    simp_rw [← ZMod.val_natCast (n := F.order (d κ)), pvwSimInitState_eq_of_val F (d κ)]
    rw [show (if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then (3 : ℝ≥0) else 2) = 3 by simp [hC],
      hbud 3, show (((3 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
        (((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + (((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) by
      rw [coe_div_two_pow_add]
      norm_num, add_assoc]
    exact closeTo_sampleExp_bind Fp desc κ
      (fun α => (Fp.sampleExp κ desc).eval.bind fun y => (Fp.sampleExp κ desc).eval.bind fun z' =>
        ((pvwSimFromInit F d κ C (sOf α (y : ZMod q) (z' : ZMod q))).run (Z κ z)).eval)
      (fun α => (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        (PMF.uniformOfFintype (ZMod q)).bind fun z' =>
          ((pvwIdealFromInit F d κ C (sOf α y z')).run (Z κ z)).eval)
      fun α => closeTo_sampleExp_bind2 Fp desc κ
        (fun y z' => ((pvwSimFromInit F d κ C (sOf α y z')).run (Z κ z)).eval)
        (fun y z' => ((pvwIdealFromInit F d κ C (sOf α y z')).run (Z κ z)).eval)
        fun y z' => closeTo_eval_run_pvwSimFromInit d κ C (sOf α y z')
          (pvwSimInitState_canonInv F desc α y z') (Z κ z)
  · have hC' : (decide ((0 : Fin 2) ∉ C) && decide ((1 : Fin 2) ∈ C)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      tauto
    simp only [hC', Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, bind_eval_pvwUnifExp]
    simp_rw [← ZMod.val_natCast (n := F.order (d κ)), pvwSimInitState_eq_ddh F (d κ)]
    rw [show (if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then (3 : ℝ≥0) else 2) = 2 by simp [hC],
      hbud 2]
    exact closeTo_sampleExp_bind2 Fp desc κ
      (fun α y => ((pvwSimFromInit F d κ C (sOf α y (α * y))).run (Z κ z)).eval)
      (fun α y => ((pvwIdealFromInit F d κ C (sOf α y (α * y))).run (Z κ z)).eval)
      fun α y => closeTo_eval_run_pvwSimFromInit d κ C (sOf α y (α * y))
        (pvwSimInitState_canonInv F desc α y (α * y)) (Z κ z)

end Cslib.Crypto.Protocols.UC
