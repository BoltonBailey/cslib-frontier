/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# PVW08 Dual-Mode DDH UC Oblivious Transfer: Exact Corrupted-Sender Simulation (`0 ∈ C`)

Proves **exact `0`-error** simulation (`eval_exec_pvwOT_corruptSender_ideal`) for the
ideal-sampling protocol `pvwOTProtocolIdeal` (a shifted-key variant of the dual-mode DDH
cryptosystem of [PeikertVaikuntanathanWaters2008], Sections 3–5, locator not verified) against
`fot Bool` with unified simulator `pvwOTSimIdeal` and the dummy adversary whenever sender `0` is
corrupted (`0 ∈ C`,
covering `C = {0}` and `C = {0, 1}`), in the single-session local $\mathcal{F}_{\mathrm{crs}}$-
hybrid UC port model (#8377 / #5293).

In Decryption Mode `(α • g, y • g, (α * y) • g)`, `pvwOTSimIdeal` posts `(w • g, w • h)` for
uniform `w ← ZMod q` and holds the dual decryption trapdoor `(w, w - y)`. Since `r ↦ r + b * y` is
a bijection on `ZMod q`, `(w • g, w • h)` matches `pvwChoosePK crs b r`, and dual-trapdoor
extraction recovers the exact bit an honest receiver with `r = w - b * y` outputs on **any**
adversarial ciphertext `ct : PVWSendMsg` (including non-canonical words).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_corruptSender_ideal`: exact `0`-error PMF equality
  for every `C` with `0 ∈ C` and any (even unbounded) environment `Z`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified; dual-mode
  cryptosystems, generic UC OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability PVWOTInternal

attribute [local uc_norm]
  evalFotSimProg_bind evalFotSimProg_sample evalFotSimProg_query_inr evalFotSimProg_pure
  pvwIdealStep_inr

local syntax "cs_step" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| cs_step) => `(tactic| cs_step [])
  | `(tactic| cs_step [$xs,*]) =>
    `(tactic| uc_norm [↓reduceIte, Bool.false_eq_true, Option.isNone_none, Option.isNone_some,
      Option.isSome_some, Option.isSome_none, Bool.not_false, Bool.not_true, Bool.false_or,
      Bool.true_or, Bool.or_true, Bool.or_false, Bool.and_self, Bool.true_and, Bool.and_true,
      decide_true, decide_false, beq_self_eq_true, ← PMF.bind_pure_comp, $xs,*])

/-- **Dual-trapdoor extraction (Decryption Mode):** for `w = if b then r + y else r` in `ZMod q`,
extracting branch `false` with `w.val` and branch `true` with `(w.val + q - y.val) % q` matches
decrypting branch `b` with `r.val` on **any** `ct : PVWSendMsg` (including non-canonical words). -/
private theorem pvw_dual_trapdoor_extract (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (y r : ZMod (F.order desc)) (b : Bool) (ct : PVWSendMsg) :
    let q := F.order desc
    let w : ZMod q := if b then r + y else r
    let msgs : OTMessages Bool :=
      { m₀ := pvwDecrypt F desc false w.val ct
        m₁ := pvwDecrypt F desc true ((w.val + q - y.val) % q) ct }
    msgs.select b = pvwDecrypt F desc b r.val ct := by
  cases b
  · rfl
  · simp only [OTMessages.select, ↓reduceIte]
    rw [← ZMod.val_sub_eq_mod (r + y) y, add_sub_cancel_right]

private def pvwExtractMsgs (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (y w : ZMod (F.order desc)) (ct : PVWSendMsg) : OTMessages Bool :=
  { m₀ := pvwDecrypt F desc false w.val ct
    m₁ := pvwDecrypt F desc true ((w.val + F.order desc - y.val) % F.order desc) ct }

private theorem pvwExtractMsgs_select (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (y w : ZMod (F.order desc)) (b : Bool) (ct : PVWSendMsg) :
    (pvwExtractMsgs F desc y w ct).select b =
      pvwDecrypt F desc b (if b then w - y else w).val ct := by
  have h := pvw_dual_trapdoor_extract F desc y (if b then w - y else w) b ct
  cases b <;>
    simp only [pvwExtractMsgs, Bool.false_eq_true, ↓reduceIte, sub_add_cancel] at h ⊢ <;>
    exact h

/-! ### Kernel intertwining for `0 ∈ C` -/

private def decPK (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α w : ZMod (F.order desc)) : PVWRecvMsg :=
  { a := F.encode desc (w • F.generator desc)
    b := F.encode desc ((α * w) • F.generator desc) }

private theorem decPK_eq_smul (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y w : ZMod (F.order desc)) :
    ({ a := F.smul (desc, w.val, F.encode desc (F.generator desc))
       b := F.smul (desc, w.val, (crsOfExponents F desc α y (α * y)).h) } : PVWRecvMsg) =
      decPK F desc α w := by
  simp only [crsOfExponents, decPK, F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm]

private def simInitDec (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) : PVWSimState :=
  { crs := crsOfExponents F desc α y (α * y), alpha := α.val, y := y.val }

private structure CSInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (C : Finset (Fin 2)) (s : PVWSimState × OTState Bool) : Prop where
  hcrs : s.1.crs = crsOfExponents F desc α y (α * y)
  hy : s.1.y = y.val
  hct : s.1.simCT = none
  hdone : s.1.recDone = (s.2.delivered || s.2.aborted)
  hdel : s.2.delivered = true →
    s.2.senderMsgs.isSome ∧ s.2.receiverChoice.isSome ∧ s.2.aborted = false ∧ s.1.simPK.isSome
  hab : s.2.aborted = true → s.2.delivered = false
  hmsg : s.2.senderMsgs.isSome → s.2.delivered = true
  hpk : match s.1.simPK with
    | none => True
    | some sp =>
      sp.trap < F.order desc ∧ s.2.receiverChoice.isSome ∧
        sp.pk = decPK F desc α (sp.trap : ZMod (F.order desc))
  hcor1 : (1 : Fin 2) ∈ C → s.1.simPK = none ∧ s.1.recDone = false ∧ s.2 = {}

private theorem CSInv.init (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (C : Finset (Fin 2)) :
    CSInv F desc α y C (simInitDec F desc α y, {}) where
  hcrs := rfl; hy := rfl; hct := rfl; hdone := rfl
  hdel h := Bool.noConfusion h; hab h := Bool.noConfusion h; hmsg h := Bool.noConfusion h
  hpk := trivial; hcor1 _ := ⟨rfl, rfl, rfl⟩

private theorem CSInv.out_none {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {C : Finset (Fin 2)} {stS : PVWSimState} {fSt : OTState Bool}
    (h : CSInv F desc α y C (stS, fSt)) (hd : stS.recDone = false) :
    fSt.delivered = false ∧ fSt.aborted = false ∧ fSt.senderMsgs = none ∧
      fSt.receiverOutput = none := by
  obtain ⟨hdel, hab⟩ := Bool.or_eq_false_iff.mp (h.hdone.symm.trans hd)
  dsimp only at hdel hab
  have hmsg : fSt.senderMsgs = none := by
    cases hm : fSt.senderMsgs with
    | none => rfl
    | some _ => have := h.hmsg (by simp [hm]); rw [hdel] at this; cases this
  exact ⟨hdel, hab, hmsg, by simp [OTState.receiverOutput, hdel, hab]⟩

private theorem CSInv.out_some {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {C : Finset (Fin 2)} {stS : PVWSimState} {fSt : OTState Bool}
    (h : CSInv F desc α y C (stS, fSt)) (hd : stS.recDone = true) :
    ∃ o, fSt.receiverOutput = some o :=
  otState_receiverOutput_exists (h.hdone.symm.trans hd) fun hdel =>
    let ⟨hm, hc, hab, _⟩ := h.hdel hdel; ⟨hm, hc, hab⟩

private def realStateCS (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (b : Bool) (w : ZMod (F.order desc))
    (fSt : OTState Bool) : PVWState :=
  { recvChoice := some ⟨b, (if b then w - y else w).val, decPK F desc α w⟩
    recvOut := fSt.receiverOutput }

private noncomputable def csKernel (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) : PVWSimState × OTState Bool → PMF PVWState
  | (stS, fSt) =>
    match fSt.receiverChoice with
    | none => PMF.pure { recvOut := fSt.receiverOutput }
    | some b =>
      match stS.simPK with
      | some sp => PMF.pure (realStateCS F desc α y b (sp.trap : ZMod (F.order desc)) fSt)
      | none => (PMF.uniformOfFintype (ZMod (F.order desc))).map fun w =>
          realStateCS F desc α y b w fSt

private theorem csKernel_recvOut {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {stS : PVWSimState} {fSt : OTState Bool} {st : PVWState}
    (hst : st ∈ (csKernel F desc α y (stS, fSt)).support) :
    st.recvOut = fSt.receiverOutput := by
  cases hrc : fSt.receiverChoice
  · supp_cases hst [csKernel, hrc]
    rfl
  · cases hpk : stS.simPK <;> supp_cases hst [csKernel, hrc, hpk] <;> rfl

private abbrev CSStepProp (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (α y : ZMod (F.order (d κ)))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (s : PVWSimState × OTState Bool) : Prop :=
  let Fp := F.toPrimeOrderGroupFamily
  let crs := crsOfExponents Fp (d κ) α y (α * y)
  ((csKernel Fp (d κ) α y s).bind fun st => pvwFixedStep F (d κ) crs C q st) =
    (pvwIdealStep F d κ C q s).bind (fun z => (csKernel Fp (d κ) α y z.2).map (z.1, ·)) ∧
    ∀ z ∈ (pvwIdealStep F d κ C q s).support, CSInv Fp (d κ) α y C z.2

private theorem cs_noop {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {C : Finset (Fin 2)} {α y : ZMod (F.order (d κ))}
    {q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ}
    (r : PVWExecSpec q) {s : PVWSimState × OTState Bool}
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C s)
    (h1 : ∀ st ∈ (csKernel F.toPrimeOrderGroupFamily (d κ) α y s).support,
      pvwFixedStep F (d κ) (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) C q st =
        PMF.pure (r, st))
    (h2 : pvwIdealStep F d κ C q s = PMF.pure (r, s)) :
    CSStepProp F d κ C α y q s := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [h2, PMF.pure_bind, ← PMF.bind_pure_comp]
    exact Probability.PMF.bind_congr_on_support _ _ _ h1
  · supp_cases hz [h2]
    exact hs

private theorem cs_step_choose_none (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) (α y : ZMod (F.order (d κ)))
    (b : Bool) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt))
    (hrc : fSt.receiverChoice = none) :
    CSStepProp F d κ C α y (.inl (1, .choose b)) (stS, fSt) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hpkNone : stS.simPK = none := by
    have := hs.hpk
    cases hpk : stS.simPK <;> simp_all
  have hdelF : fSt.delivered = false := by
    cases hd : fSt.delivered
    · rfl
    · have := (hs.hdel hd).2.1
      simp [hrc] at this
  have hs' : CSInv F.toPrimeOrderGroupFamily (d κ) α y C
      (stS, { fSt with receiverChoice := some b }) :=
    { hs with hdel := fun hd => by simp [hdelF] at hd
              hpk := by
                rw [hpkNone]
                trivial
              hcor1 := fun h => (h1 h).elim }
  have hideal : pvwIdealStep F d κ C (.inl (1, .choose b)) (stS, fSt) =
      PMF.pure (none, (stS, { fSt with receiverChoice := some b })) := by
    rw [pvwIdealStep_inl_of_notMem _ _ _ h1]
    cs_step [fot, h10, hrc]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [hideal]
    cs_step [csKernel, pvwFixedStep, hrc, hpkNone, pvwFixedCRSMachine, h1, h10, StateT.run,
      bind_eval_pvwUnifExp]
    let e : ZMod (F.order (d κ)) ≃ ZMod (F.order (d κ)) :=
      if b then Equiv.addRight (-y) else Equiv.refl _
    relabel_uniform ← e with w
    have hpkEq := pvwChoosePK_decMode F.toPrimeOrderGroupFamily (d κ) α y (if b then w - y else w) b
    have houtEq : fSt.receiverOutput =
        ({ fSt with receiverChoice := some b } : OTState Bool).receiverOutput := by
      simp only [OTState.receiverOutput, hdelF, Bool.false_eq_true, ↓reduceIte]
    cases b <;>
      simp only [e, Equiv.coe_addRight, Equiv.refl_apply, realStateCS, decPK, ← sub_eq_add_neg,
        Bool.false_eq_true, ↓reduceIte, sub_add_cancel, houtEq] at hpkEq ⊢ <;>
      rw [hpkEq]
  · supp_cases hz [hideal]
    exact hs'

private theorem cs_step_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (α y : ZMod (F.order (d κ)))
    (i : Fin 2) (x : OTInput Bool) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt)) :
    CSStepProp F d κ C α y (.inl (i, x)) (stS, fSt) := by
  by_cases hi : i ∈ C
  · exact cs_noop none hs
      (fun _ _ => by cs_step [pvwFixedStep, pvwFixedCRSMachine, hi, StateT.run])
      (pvwIdealStep_inl_of_mem _ _ _ hi _ _ _)
  · obtain rfl : i = 1 := by fin_cases i <;> [exact (hi h0).elim; rfl]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    cases x with
    | send _ =>
      exact cs_noop none hs
        (fun _ _ => by cs_step [pvwFixedStep, pvwFixedCRSMachine, hi, h10, StateT.run])
        (by cs_step [pvwIdealStep_inl_of_notMem _ _ _ hi, fot, h10])
    | query =>
      exact cs_noop fSt.receiverOutput hs
        (fun st hst => by
          cs_step [pvwFixedStep, pvwFixedCRSMachine, hi, h10, StateT.run, csKernel_recvOut hst])
        (by cs_step [pvwIdealStep_inl_of_notMem _ _ _ hi, fot, h10])
    | choose b =>
      cases hrc : fSt.receiverChoice with
      | none => exact cs_step_choose_none F d κ hi α y b stS fSt hs hrc
      | some _ =>
        refine cs_noop none hs (fun st hst => ?_)
          (by cs_step [pvwIdealStep_inl_of_notMem _ _ _ hi, fot, h10, hrc])
        cases hpk : stS.simPK <;> supp_cases hst [csKernel, hrc, hpk] <;>
          cs_step [pvwFixedStep, pvwFixedCRSMachine, hi, h10, StateT.run, realStateCS]

private theorem cs_step_readPK (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (α y : ZMod (F.order (d κ)))
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt)) :
    CSStepProp F d κ C α y (.inr (.inr (.inl .readPK))) (stS, fSt) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact cs_noop (Sum.inr (.inl (.pk none))) hs
      (fun _ _ => by cs_step [pvwFixedStep, pvwFixedCRSMachine, h1, StateT.run])
      (by cs_step [pvwOTSimAtIdeal, StateT.run, h1])
  · cases hpk : stS.simPK with
    | some sp =>
      have hinfo := hs.hpk
      rw [hpk] at hinfo
      cases hrc : fSt.receiverChoice with
      | none => simp [hrc] at hinfo
      | some _ =>
        exact cs_noop (Sum.inr (.inl (.pk (some sp.pk)))) hs
          (fun st hst => by
            supp_cases hst [csKernel, hrc, hpk]
            cs_step [pvwFixedStep, pvwFixedCRSMachine, h1, StateT.run, realStateCS, hinfo.2.2])
          (by cs_step [pvwOTSimAtIdeal, StateT.run, h1, hpk])
    | none =>
      cases hrc : fSt.receiverChoice with
      | none =>
        exact cs_noop (Sum.inr (.inl (.pk none))) hs
          (fun st hst => by
            supp_cases hst [csKernel, hrc]
            cs_step [pvwFixedStep, pvwFixedCRSMachine, h1, StateT.run])
          (by cs_step [pvwOTSimAtIdeal, StateT.run, h1, hpk, fot, OTState.status, hrc])
      | some _ =>
        have hcrs : stS.crs = crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
        have hideal : pvwIdealStep F d κ C (.inr (.inr (.inl .readPK))) (stS, fSt) =
            (PMF.uniformOfFintype (ZMod (F.order (d κ)))).map fun w =>
              (.inr (.inl (.pk (some (decPK F.toPrimeOrderGroupFamily (d κ) α w)))),
                ({ stS with simPK := some ⟨decPK F.toPrimeOrderGroupFamily (d κ) α w, w.val⟩ },
                  fSt)) := by
          cs_step [pvwOTSimAtIdeal, StateT.run, h1, h0, hpk, hcrs, fot, OTState.status, hrc,
            bind_eval_pvwUnifExp, decPK_eq_smul]
        refine ⟨by
            rw [hideal]
            cs_step [csKernel, pvwFixedStep, hrc, hpk, pvwFixedCRSMachine, h1, StateT.run,
              realStateCS, ZMod.natCast_zmod_val],
          fun z hz => by
            supp_cases hz [hideal] with ⟨w, -, rfl⟩
            exact { hs with
              hdel := fun hd => let h := hs.hdel hd; ⟨h.1, h.2.1, h.2.2.1, rfl⟩
              hpk := ⟨w.val_lt, by simp [hrc], by simp⟩
              hcor1 := fun h => (h1 h).elim }⟩

private theorem cs_step_deliverCT_active (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (α y : ZMod (F.order (d κ))) (ct : PVWSendMsg) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt))
    (hd : stS.recDone = false) {b : Bool} (hrc : fSt.receiverChoice = some b) :
    CSStepProp F d κ C α y (.inr (.inr (.inl (.deliverCT ct)))) (stS, fSt) := by
  obtain ⟨hdel, hab, hmsg, _⟩ := hs.out_none hd
  let Fp := F.toPrimeOrderGroupFamily
  let q := F.order (d κ)
  have hy : stS.y = y.val := hs.hy
  have hcrs : stS.crs = crsOfExponents Fp (d κ) α y (α * y) := hs.hcrs
  let wDist : PMF (ZMod q) := match stS.simPK with
    | none => PMF.uniformOfFintype (ZMod q)
    | some sp => PMF.pure (sp.trap : ZMod q)
  let nextS : ZMod q → PVWSimState × OTState Bool := fun w =>
    ({ stS with simPK := some ⟨decPK Fp (d κ) α w, w.val⟩, recDone := true },
     { fSt with senderMsgs := some (pvwExtractMsgs Fp (d κ) y w ct), delivered := true })
  have hker : csKernel Fp (d κ) α y (stS, fSt) =
      wDist.map fun w => realStateCS Fp (d κ) α y b w fSt := by
    cases hpk : stS.simPK <;> simp [csKernel, wDist, hrc, hpk, q, Fp]
  have hideal : pvwIdealStep F d κ C (.inr (.inr (.inl (.deliverCT ct)))) (stS, fSt) =
      wDist.map fun w => (.inr (.inl .ack), nextS w) := by
    cases hpk : stS.simPK with
    | none =>
      cs_step [wDist, nextS, pvwOTSimAtIdeal, StateT.run, h1, hd, h0, hpk, hy, hcrs,
        evalFotSimProg_query_inl_of_mem h0, fot, OTState.status, hrc, hmsg, hab,
        bind_eval_pvwUnifExp, decPK_eq_smul, pvwExtractMsgs, q, Fp]
    | some sp =>
      have hinfo := hs.hpk
      dsimp only at hinfo
      rw [hpk] at hinfo
      let w : ZMod q := (sp.trap : ZMod q)
      have hwv : w.val = sp.trap := ZMod.val_natCast_of_lt hinfo.1
      have hst : { stS with simPK := some ⟨decPK Fp (d κ) α w, w.val⟩, recDone := true } =
          { stS with recDone := true } := by
        cases sp
        dsimp only at hwv hinfo
        rw [hpk, hinfo.2.2, hwv]
      dsimp only [wDist, nextS]
      rw [hpk, PMF.pure_map, hst]
      cs_step [pvwOTSimAtIdeal, StateT.run, h1, hd, h0, hpk, hy, ← hwv, ZMod.natCast_zmod_val,
        evalFotSimProg_query_inl_of_mem h0, fot, OTState.status, hrc, hmsg, hab, pvwExtractMsgs,
        q, Fp]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [hker, hideal]
    cs_step [pvwFixedStep, pvwFixedCRSMachine, csKernel, nextS, hrc, h1, h0, StateT.run,
      realStateCS, ZMod.natCast_zmod_val, OTState.receiverOutput, hdel, hab,
      pvwExtractMsgs_select, Fp]
  · supp_cases hz [hideal] with ⟨w, -, rfl⟩
    dsimp only [nextS]
    exact { hs with
      hdone := rfl
      hdel := fun _ => ⟨rfl, by simp [hrc], hab, rfl⟩
      hab := fun h => by simp [hab] at h
      hmsg := fun _ => rfl
      hpk := ⟨w.val_lt, by simp [hrc], by simp [Fp]⟩
      hcor1 := fun h => (h1 h).elim }

private theorem cs_step_abort (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (α y : ZMod (F.order (d κ)))
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt)) :
    CSStepProp F d κ C α y (.inr (.inr (.inl .abort))) (stS, fSt) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact cs_noop (Sum.inr (.inl .ack)) hs
      (fun _ _ => by cs_step [pvwFixedStep, pvwFixedCRSMachine, h1, StateT.run])
      (by cs_step [pvwOTSimAtIdeal, h1, StateT.run])
  · cases hd : stS.recDone with
    | true =>
      obtain ⟨o, ho⟩ := hs.out_some hd
      exact cs_noop (Sum.inr (.inl .ack)) hs
        (fun st hst => by
          cs_step [pvwFixedStep, pvwFixedCRSMachine, h1, StateT.run, csKernel_recvOut hst, ho])
        (by cs_step [pvwOTSimAtIdeal, hd, StateT.run])
    | false =>
      obtain ⟨hdel, hab, _, _⟩ := hs.out_none hd
      have hideal : pvwIdealStep F d κ C (.inr (.inr (.inl .abort))) (stS, fSt) =
          PMF.pure (.inr (.inl .ack), ({ stS with recDone := true },
            { fSt with aborted := true })) := by
        cs_step [pvwOTSimAtIdeal, StateT.run, h1, hd, fot, hdel]
      refine ⟨?_, fun z hz => ?_⟩
      · rw [hideal]
        cases hrc : fSt.receiverChoice with
        | none =>
          cs_step [csKernel, pvwFixedStep, hrc, pvwFixedCRSMachine, h1, StateT.run, hdel, hab,
            OTState.receiverOutput]
        | some _ =>
          cases hpk : stS.simPK <;>
            cs_step [csKernel, pvwFixedStep, hrc, hpk, pvwFixedCRSMachine, h1, StateT.run,
              realStateCS, hdel, hab, OTState.receiverOutput]
      · supp_cases hz [hideal]
        exact { hs with
          hdone := by simp
          hdel := fun h => by simp [hdel] at h
          hab := fun _ => hdel
          hcor1 := fun h => (h1 h).elim }

private theorem cs_step_inr (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (α y : ZMod (F.order (d κ)))
    (qNet : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt)) :
    CSStepProp F d κ C α y (.inr qNet) (stS, fSt) := by
  have hcrs : stS.crs = crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
  have hpure : ∀ (r : RoutedNetR (OTOutput Bool) PVWFullNetR),
      (((pvwOTSimAtIdeal F (d κ) C).handle qNet).run stS) = pure (r, stS) →
      pvwIdealStep F d κ C (.inr qNet) (stS, fSt) = PMF.pure (r, (stS, fSt)) := fun r h => by
    cs_step [h]
  rcases qNet with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · exact cs_noop (Sum.inl none) hs (fun _ _ => rfl) (hpure _ rfl)
  · exact cs_step_readPK F d κ h0 α y stS fSt hs
  · exact cs_noop (Sum.inr (.inl .ack)) hs
      (fun _ _ => by cs_step [pvwFixedStep, pvwFixedCRSMachine, h0, StateT.run])
      (hpure _ (by simp [pvwOTSimAtIdeal, h0, StateT.run]))
  · exact cs_noop (Sum.inr (.inl (.ct none))) hs
      (fun _ _ => by cs_step [pvwFixedStep, pvwFixedCRSMachine, h0, StateT.run])
      (hpure _ (by simp [pvwOTSimAtIdeal, h0, StateT.run]))
  · by_cases h1 : (1 : Fin 2) ∈ C
    · exact cs_noop (Sum.inr (.inl .ack)) hs
        (fun _ _ => by cs_step [pvwFixedStep, pvwFixedCRSMachine, h1, StateT.run])
        (hpure _ (by simp [pvwOTSimAtIdeal, h1, StateT.run]))
    · cases hd : stS.recDone with
      | true =>
        obtain ⟨o, ho⟩ := hs.out_some hd
        exact cs_noop (Sum.inr (.inl .ack)) hs
          (fun st hst => by
            cs_step [pvwFixedStep, pvwFixedCRSMachine, h1, StateT.run, csKernel_recvOut hst, ho])
          (hpure _ (by simp [pvwOTSimAtIdeal, hd, StateT.run]))
      | false =>
        cases hrc : fSt.receiverChoice with
        | none =>
          exact cs_noop (Sum.inr (.inl .ack)) hs
            (fun st hst => by
              supp_cases hst [csKernel, hrc]
              cases fSt.receiverOutput <;>
                cs_step [pvwFixedStep, pvwFixedCRSMachine, h1, StateT.run])
            (by cs_step [pvwOTSimAtIdeal, StateT.run, h1, hd, h0, fot, OTState.status, hrc])
        | some _ => exact cs_step_deliverCT_active F d κ h0 h1 α y ct stS fSt hs hd hrc
  · exact cs_step_abort F d κ α y stS fSt hs
  · exact cs_noop (Sum.inr (.inr (.inl (if i ∈ C then
        some (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) else none)))) hs
      (fun _ _ => by cs_step [pvwFixedStep, pvwFixedCRSMachine, StateT.run])
      (hpure _ (by simp [pvwOTSimAtIdeal, hcrs, StateT.run]))
  · exact cs_noop (Sum.inr (.inr (.inr
        (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y))))) hs
      (fun _ _ => by cs_step [pvwFixedStep, pvwFixedCRSMachine, StateT.run])
      (hpure _ (by simp [pvwOTSimAtIdeal, hcrs, StateT.run]))

/-- Library construction (no cited result; ideal-sampling concrete step towards
[PeikertVaikuntanathanWaters2008] in this library's static-corruption port model): exact `0`-error
simulation of `pvwOTProtocolIdeal` against `fot Bool` with simulator `pvwOTSimIdeal` for the dummy
adversary whenever sender `0` is corrupted (`0 ∈ C`, covering `C = {0}` and `C = {0, 1}`), in the
static-corruption, pull-based `fcrs`-hybrid port model with exact uniform exponent sampling
(`pvwUnifExp`). Holds for every environment `Z` (no call bound or computational bound is assumed),
security parameter `κ`, and auxiliary input `z`. Follow-up work tracked in #8377 / #5293 will
switch `pvwUnifExp` to `PrimeOrderGroupFamily.sampleExp` (replacing `pvwOTProtocolIdeal` and
turning exact `0` error into a statistical term). -/
theorem eval_exec_pvwOT_corruptSender_ideal (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval := by
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS, pvwRealCRS_eval, exec,
    eval_exec_pvwIdeal_eq_bind_init]
  simp only [pvwOTSimAtIdeal, h0, not_true_eq_false, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
    PMF.bind_bind, PMF.pure_bind, F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm]
  refine congrArg _ (funext fun α => congrArg _ (funext fun y => ?_))
  have hstep : ∀ q (s : PVWSimState × OTState Bool),
      CSInv F.toPrimeOrderGroupFamily (d κ) α y C s → CSStepProp F d κ C α y q s
    | .inl (i, x), (stS, fSt), hs => cs_step_inl F d κ h0 α y i x stS fSt hs
    | .inr qNet, (stS, fSt), hs => cs_step_inr F d κ h0 α y qNet stS fSt hs
  exact Machine.eval_run_eq_of_kernel
    (pvwFixedCRSMachine F (d κ) (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) C)
    (pvwIdealFromInit F d κ C (simInitDec F.toPrimeOrderGroupFamily (d κ) α y))
    (CSInv F.toPrimeOrderGroupFamily (d κ) α y C) (csKernel F.toPrimeOrderGroupFamily (d κ) α y)
    (fun q s hs => (hstep q s hs).1) (fun q s hs => (hstep q s hs).2)
    (by simp [pvwFixedCRSMachine, pvwIdealFromInit, csKernel, OTState.receiverOutput])
    (fun s hs => by
      supp_cases hs [pvwIdealFromInit]
      exact CSInv.init _ _ _ _ _)
    (Z κ z)

end Cslib.Crypto.Protocols.UC
