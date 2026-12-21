/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.HidingSteps
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.GameHop

/-!
# Shared-CRS Multi-Session Dual-Mode DDH Commitment: Concrete DDH Advantage Reduction

This module proves the concrete static-corruption DDH advantage reduction for
`Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocol F d m` against
`(fcom.multiSession (Fin m)).toProtocol` with unified simulator `jucCRSSim F d m` across all
`m` commitment sessions sharing one `fcrs` instance (#1212, #8377, #5293).

Building on `UCJointStateCRS.Simulation` (corrupted-committer cases `0 ∈ C`) and
`UCJointStateCRS.HidingSteps` (`m`-step exponent pre-sampling reductions), this module reduces the
honest-committer distinguishing advantage (`0 ∉ C`, covering both `C = ∅` and `C = {1}`) to
`PrimeOrderGroupFamily.ddhRealGame` vs. `PrimeOrderGroupFamily.ddhRandomGame` on the concrete
distinguisher `jucFixedCRSRun F m C Z draw` plus `(2 * m + 5) / 2 ^ κ`, via 6 hops:

1. `Real → H₁` (`≤ 3 / 2 ^ κ`): replace `fcrs`'s three `F.sampleExp` draws with uniform `ZMod q`.
2. `H₁ → H₂` (`= DDHAdv`): switch the random CRS triple `(x • g, s • g, t • g)` to the real DDH
   triple `(x • g, s • g, (x * s) • g)` via a single call to `jucFixedCRSRun`.
3. `H₂ → H₃` (`≤ m / 2 ^ κ`): replace the `m` honest committer `F.sampleExp` draws with uniform
   `ZMod q` (`advantage_jucFixedCRS_sampleExp_uniform_le`).
4. `H₃ = H₄` (`= 0`): exact PMF equality via
   `runWith_map_fst_simulation_of_invariant` lifting single-session
   `CRSCommitmentInternal.eval_H4_step` coordinatewise across `Fin m` via `PMF.piFin`.
5. `H₄ → H₅` (`≤ m / 2 ^ κ`): replace `jucCRSSim`'s `m` uniform equivocation draws with
   `F.sampleExp` (`advantage_jucIdealSim_uniform_sampleExp_le`).
6. `H₅ → Ideal` (`≤ 2 / 2 ^ κ`): replace `jucCRSSim`'s two uniform CRS exponents `(x, s)` with
   `F.sampleExp`.

## Model boundary

All theorems in this module are concrete advantage reductions in this library's fixed-`m`,
single-committer (`0 → 1`), single static corruption set `C`, pull-based UC port model with
selected-slot authenticated channels and approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`). They hold for arbitrary environments `Z` and auxiliary-input
samplers `draw` with no efficiency premise; the uniform strict-PPT certificate for `jucFixedCRSRun`
and the `Computational.EmulatesOn` theorem live in `UCJointStateCRS.Realize`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucFixedCRSRun`: concrete DDH distinguisher executing an
  arbitrary `m`-session environment `Z` (with auxiliary input drawn from `draw`) against
  `jucFixedCRSMachine` on an encoded DDH challenge triple.

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.advantage_jucCRS_honestCommitter_le`: concrete
  `DDHAdv + (2 * m + 5) / 2 ^ κ` advantage reduction for `0 ∉ C` (`C = ∅` and `C = {1}`) across
  arbitrary session count `m` and auxiliary-input sampler `draw`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.advantage_jucCRS_dummy_le`: unified concrete advantage
  bound across all four static corruption sets `C ⊆ Fin 2` and all `m : ℕ`.

## References

* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO 2003.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: CRS model
  and $\mathcal{F}_{\mathrm{com}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5, Attack Game 10.6 (DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC CRSCommitmentInternal JointStateCRSInternal
open scoped ENNReal NNReal

/-- Concrete DDH distinguisher executing an arbitrary `m`-session environment `Z` (with auxiliary
input drawn from `draw`) against `jucFixedCRSMachine` on the encoded challenge triple
`{ h, u, v }`. The definition carries no efficiency premise; `isPPT_jucFixedCRSRun` in
`UCJointStateCRS.Realize` certifies it as uniform strict PPT when `Z` and `draw` are strict PPT
(#1212, #8377, #5293). -/
@[expose] noncomputable def jucFixedCRSRun (F : PrimeOrderGroupFamily) (m : ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (draw : ℕ → ProbComp (List Bool)) : F.DDHDistinguisher :=
  fun κ desc h u v => do
    let z ← draw κ
    (jucFixedCRSMachine F desc m
      { h := F.encode desc h, u := F.encode desc u, v := F.encode desc v } κ C).run (Z κ z)

/-! ### Coordinatewise `PMF.piFin` simulation lifting and Hop 4 (`H₃ = H₄`) -/

private theorem piFin_prod_erase {τ : Type} {m : ℕ} (j₀ : Fin m) (p : Fin m → PMF τ)
    (v w : Fin m → τ) (h : ∀ i ≠ j₀, v i = w i) :
    ∏ i : Fin m, p i (v i) = (∏ i ∈ Finset.univ.erase j₀, p i (w i)) * p j₀ (v j₀) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i => p i (v i)) (Finset.mem_univ j₀), mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_erase.mp hi).1]

private theorem piFin_coord_step {α σ τ : Type} {m : ℕ} (j₀ : Fin m)
    (rel : σ → PMF τ) (s : Fin m → σ)
    (step₁ : PMF (α × σ)) (step₂ : τ → PMF (α × τ))
    (hstep : step₁.bind (fun (a, s') => (rel s').map (a, ·)) = (rel (s j₀)).bind step₂) :
    (step₁.map fun (a, s') => (a, Function.update s j₀ s')).bind
        (fun (a, st') => (PMF.piFin fun j => rel (st' j)).map (a, ·)) =
      (PMF.piFin fun j => rel (s j)).bind fun t =>
        (step₂ (t j₀)).map fun (a, t') => (a, Function.update t j₀ t') := by
  classical
  ext ⟨a, w⟩
  have hterm (t : Fin m → τ) :
      ((step₂ (t j₀)).map fun (a', t') => (a', Function.update t j₀ t')) (a, w) =
        if t = Function.update w j₀ (t j₀) then step₂ (t j₀) (a, w j₀) else 0 := by
    rw [PMF.map_apply]
    split_ifs with ht
    · rw [tsum_eq_single (a, w j₀)]
      · have hupd : Function.update t j₀ (w j₀) = w := by
          rw [ht, Function.update_idem, Function.update_eq_self]
        simp [hupd]
      · intro ⟨a', t'⟩ hne
        refine ite_eq_right fun h => (hne ?_).elim
        exact Prod.ext (Prod.mk.inj h).1.symm (by simpa using (congrFun (Prod.mk.inj h).2 j₀).symm)
    · refine tsum_eq_zero_iff.mpr fun ⟨a', t'⟩ =>
        ite_eq_right fun h => (ht (funext fun i => ?_)).elim
      by_cases hi : i = j₀
      · subst hi
        simp
      · simpa [Function.update_of_ne hi] using (congrFun (Prod.mk.inj h).2 i).symm
  calc ((step₁.map fun (a, s') => (a, Function.update s j₀ s')).bind
          (fun (a, st') => (PMF.piFin fun j => rel (st' j)).map (a, ·))) (a, w)
      = (∏ i ∈ Finset.univ.erase j₀, rel (s i) (w i)) *
          (step₁.bind fun (a', s') => (rel s').map (a', ·)) (a, w j₀) := by
        rw [PMF.bind_map, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun ⟨a', s'⟩ => ?_
        simp only [Function.comp_def, PMF.map_apply, Prod.mk.injEq]
        by_cases ha : a' = a
        · subst ha
          simp only [true_and, tsum_ite_eq', PMF.piFin_apply]
          rw [piFin_prod_erase j₀ (fun i => rel (Function.update s j₀ s' i)) w w fun _ _ => rfl,
            Function.update_self, Finset.prod_congr rfl fun i hi => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]]
          ring
        · simp only [Ne.symm ha, false_and, ↓reduceIte, tsum_zero, mul_zero]
    _ = (∏ i ∈ Finset.univ.erase j₀, rel (s i) (w i)) *
          ((rel (s j₀)).bind step₂) (a, w j₀) := by rw [hstep]
    _ = ((PMF.piFin fun j => rel (s j)).bind fun t =>
          (step₂ (t j₀)).map fun (a', t') => (a', Function.update t j₀ t')) (a, w) := by
        rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
        simp_rw [hterm, mul_ite, mul_zero]
        have hinj : Function.Injective (Function.update w j₀) := fun x y h => by
          simpa using congrFun h j₀
        have hsupp : Function.support (fun t : Fin m → τ =>
            if t = Function.update w j₀ (t j₀) then
              (PMF.piFin fun j => rel (s j)) t * step₂ (t j₀) (a, w j₀) else 0) ⊆
            Set.range (Function.update w j₀) := fun t ht =>
          ⟨t j₀, by_contra fun hne => ht (ite_eq_right fun h => (hne h.symm).elim)⟩
        rw [← hinj.tsum_eq hsupp]
        refine tsum_congr fun x => ?_
        simp only [Function.update_self, ↓reduceIte, PMF.piFin_apply]
        rw [piFin_prod_erase j₀ (fun i => rel (s i)) (Function.update w j₀ x) w
          (fun i hi => Function.update_of_ne hi x w), Function.update_self]
        ring

private def slotToCRSSimState {m : ℕ} (st : JucCRSSimState m) (j : Fin m) : CRSSimState :=
  { x := st.x, s := st.s, wh := st.wh, wu := st.wu, wv := st.wv, wDelta := st.wDelta,
    simCommit := (st.slots j).simCommit, recState := (st.slots j).recState,
    extracted := (st.slots j).extracted }

private def slotProj {m : ℕ}
    (p : JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState) (j : Fin m) :
    CRSSimState × CommitmentState :=
  (slotToCRSSimState p.1 j, (p.2.sessions j).getD .idle)

private structure JucHonestInv (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (x s : ZMod (F.order desc)) (C : Finset (Fin 2))
    (stS : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState) : Prop where
  hx : stS.x = x.val
  hs : stS.s = s.val
  hwh : stS.wh = (crsOfExponents F desc x s (x * s)).h
  hwu : stS.wu = (crsOfExponents F desc x s (x * s)).u
  hwv : stS.wv = (crsOfExponents F desc x s (x * s)).v
  hwDelta : stS.wDelta = []
  hslot : ∀ j : Fin m,
    HonestInv F desc x s C (slotToCRSSimState stS j) ((fSt.sessions j).getD .idle)

private theorem JucHonestInv.sanitize_eq {F : PrimeOrderGroupFamily} {desc : F.Desc} {m : ℕ}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)}
    {stS : JucCRSSimState m} {fSt : MultiSessionState 2 (Fin m) CommitmentState}
    (h : JucHonestInv F desc x s C stS fSt) :
    sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stS = stS := by
  have hx : stS.x % F.order desc = stS.x := Nat.mod_eq_of_lt (h.hx ▸ x.val_lt)
  have hs : stS.s % F.order desc = stS.s := Nat.mod_eq_of_lt (h.hs ▸ s.val_lt)
  have hwh : clampWord (F.elemLenBound desc) stS.wh = stS.wh :=
    h.hwh ▸ clampWord_of_le (F.length_encode_le_elemLenBound desc _)
  have hwu : clampWord (F.elemLenBound desc) stS.wu = stS.wu :=
    h.hwu ▸ clampWord_of_le (F.length_encode_le_elemLenBound desc _)
  have hwv : clampWord (F.elemLenBound desc) stS.wv = stS.wv :=
    h.hwv ▸ clampWord_of_le (F.length_encode_le_elemLenBound desc _)
  have hwd : clampWord (F.elemLenBound desc) stS.wDelta = stS.wDelta := by
    simp [h.hwDelta, clampWord]
  have hslots : (fun j => sanitizeJucCRSSimSlot (F.elemLenBound desc) (F.order desc)
      (stS.slots j)) = stS.slots := by
    funext j
    have hsan := (h.hslot j).sanitize_eq
    have h1 := congrArg CRSSimState.simCommit hsan
    have h2 := congrArg CRSSimState.recState hsan
    have h3 := congrArg CRSSimState.extracted hsan
    cases hsl : stS.slots j
    simp only [sanitizeJucCRSSimSlot, sanitizeSimState, slotToCRSSimState, hsl,
      JucCRSSimSlot.mk.injEq] at h1 h2 h3 ⊢
    exact ⟨h1, h2, h3⟩
  cases stS
  simp only [sanitizeJucCRSSimState, JucCRSSimState.mk.injEq] at hx hs hwh hwu hwv hwd hslots ⊢
  exact ⟨hx, hs, hwh, hwu, hwv, hwd, hslots⟩

private noncomputable def jucHonestRelate (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (x s : ZMod (F.order desc))
    (p : JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState) : PMF (JucCRSState m) :=
  PMF.piFin fun j => (honestRelate F desc x s (slotProj p j)).map JucCRSSlot.ofPair

private theorem slotProj_applySlotUpd_eq {F : PrimeOrderGroupFamily} {desc : F.Desc} {m : ℕ}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)}
    {stS : JucCRSSimState m} {fSt : MultiSessionState 2 (Fin m) CommitmentState}
    (h : JucHonestInv F desc x s C stS fSt) (j₀ : Fin m)
    (upd : Option JucCRSSimSlot × Option CommitmentState) :
    let p := applySlotUpd j₀ stS fSt upd
    let st' := sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) p.1
    (st'.x = stS.x ∧ st'.s = stS.s ∧ st'.wh = stS.wh ∧ st'.wu = stS.wu ∧ st'.wv = stS.wv ∧
      st'.wDelta = stS.wDelta) ∧
      slotProj (st', p.2) = Function.update (slotProj (stS, fSt)) j₀
        (sanitizeSimState (F.elemLenBound desc) (F.order desc)
          { slotToCRSSimState stS j₀ with
            simCommit := (upd.1.getD (stS.slots j₀)).simCommit
            recState := (upd.1.getD (stS.slots j₀)).recState
            extracted := (upd.1.getD (stS.slots j₀)).extracted },
          upd.2.getD ((fSt.sessions j₀).getD .idle)) := by
  have hsan := h.sanitize_eq
  have hsanBase : stS.x % F.order desc = stS.x ∧ stS.s % F.order desc = stS.s ∧
      clampWord (F.elemLenBound desc) stS.wh = stS.wh ∧
      clampWord (F.elemLenBound desc) stS.wu = stS.wu ∧
      clampWord (F.elemLenBound desc) stS.wv = stS.wv ∧
      clampWord (F.elemLenBound desc) stS.wDelta = stS.wDelta :=
    ⟨congrArg JucCRSSimState.x hsan, congrArg JucCRSSimState.s hsan,
      congrArg JucCRSSimState.wh hsan, congrArg JucCRSSimState.wu hsan,
      congrArg JucCRSSimState.wv hsan, congrArg JucCRSSimState.wDelta hsan⟩
  have hslEq : ∀ j, sanitizeJucCRSSimSlot (F.elemLenBound desc) (F.order desc) (stS.slots j) =
      stS.slots j := fun j => congrFun (congrArg JucCRSSimState.slots hsan) j
  have hupd_san (sl' : JucCRSSimSlot) :
      sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc)
        { stS with slots := Function.update stS.slots j₀ sl' } =
        { stS with
          slots := Function.update stS.slots j₀
            (sanitizeJucCRSSimSlot (F.elemLenBound desc) (F.order desc) sl') } := by
    cases stS
    simp only [sanitizeJucCRSSimState, JucCRSSimState.mk.injEq] at hsanBase hslEq ⊢
    refine ⟨hsanBase.1, hsanBase.2.1, hsanBase.2.2.1, hsanBase.2.2.2.1, hsanBase.2.2.2.2.1,
      hsanBase.2.2.2.2.2, funext fun i => ?_⟩
    by_cases hi : i = j₀
    · subst hi
      simp
    · simp [Function.update_of_ne hi, hslEq i]
  have hnone : slotToCRSSimState stS j₀ =
      sanitizeSimState (F.elemLenBound desc) (F.order desc) (slotToCRSSimState stS j₀) :=
    (h.hslot j₀).sanitize_eq.symm
  rcases upd with ⟨_ | sl', _ | cs'⟩ <;>
    simp only [applySlotUpd, Option.getD_none, Option.getD_some, hsan, hupd_san] <;>
    refine ⟨by simp, funext fun j => ?_⟩ <;>
    by_cases hj : j = j₀
  · subst hj
    simpa [Function.update_self, slotProj, slotToCRSSimState] using hnone
  · simp [Function.update_of_ne hj, slotProj, slotToCRSSimState]
  · subst hj
    simpa [Function.update_self, slotProj, slotToCRSSimState] using hnone
  · simp [Function.update_of_ne hj, slotProj, slotToCRSSimState]
  · subst hj
    simp only [Function.update_self, slotProj, slotToCRSSimState, sanitizeSimState,
      sanitizeJucCRSSimSlot, hsanBase.1, hsanBase.2.1, hsanBase.2.2.1,
      hsanBase.2.2.2.1, hsanBase.2.2.2.2.1, hsanBase.2.2.2.2.2]
    rfl
  · simp [Function.update_of_ne hj, slotProj, slotToCRSSimState]
  · subst hj
    simp only [Function.update_self, slotProj, slotToCRSSimState, sanitizeSimState,
      sanitizeJucCRSSimSlot, Option.getD_some, hsanBase.1, hsanBase.2.1, hsanBase.2.2.1,
      hsanBase.2.2.2.1, hsanBase.2.2.2.2.1, hsanBase.2.2.2.2.2]
    rfl
  · simp [Function.update_of_ne hj, slotProj, slotToCRSSimState]

private theorem slotNet_pure_eq {F : PrimeOrderGroupFamily} {desc : F.Desc} {m : ℕ}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)}
    {stS : JucCRSSimState m} {fSt : MultiSessionState 2 (Fin m) CommitmentState}
    (h : JucHonestInv F desc x s C stS fSt) (j₀ : Fin m)
    {r : CRSCommitNetR} {upd : Option JucCRSSimSlot × Option CommitmentState}
    {st₁ : CRSSimState} {cs₁ : CommitmentState}
    (h1 : sanitizeSimState (F.elemLenBound desc) (F.order desc)
        { x := stS.x, s := stS.s, wh := stS.wh, wu := stS.wu, wv := stS.wv, wDelta := stS.wDelta,
          simCommit := (upd.1.getD (stS.slots j₀)).simCommit
          recState := (upd.1.getD (stS.slots j₀)).recState
          extracted := (upd.1.getD (stS.slots j₀)).extracted } = st₁)
    (h2 : upd.2.getD ((fSt.sessions j₀).getD .idle) = cs₁) :
    (PMF.pure (r, upd)).map
        (fun (y : CRSCommitNetR × Option JucCRSSimSlot × Option CommitmentState) =>
          let p := applySlotUpd j₀ stS fSt y.2
          ((Sum.inr (Sum.inl y.1) : JucCRSRoutedR),
            slotProj (sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) p.1, p.2))) =
      (PMF.pure ((Sum.inr (Sum.inl r) : JucCRSRoutedR), (st₁, cs₁))).map
        fun (a, s') => (a, Function.update (slotProj (stS, fSt)) j₀ s') := by
  simp only [PMF.pure_map, (slotProj_applySlotUpd_eq h j₀ upd).2, slotToCRSSimState, h1, h2]

private theorem map_slotProj_jucIdealSlotNet {F : PrimeOrderGroupFamily} {desc : F.Desc} {m : ℕ}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)}
    {stS : JucCRSSimState m} {fSt : MultiSessionState 2 (Fin m) CommitmentState}
    (h : JucHonestInv F desc x s C stS fSt) (j₀ : Fin m) (nq : CRSCommitNetQ) :
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    (jucIdealSimStepWithPMFs F desc C (fun _ => uQ) (.inr (.inr (.inl ⟨j₀, nq⟩))) (stS, fSt)).map
        (fun (a, p') => (a, slotProj p')) =
      (idealSimStepWithPMF F desc C uQ (.inr (.inr (.inl nq))) (slotProj (stS, fSt) j₀)).map
        fun (a, s') => (a, Function.update (slotProj (stS, fSt)) j₀ s') := by
  intro uQ
  have hsanJ := (h.hslot j₀).sanitize_eq
  have hmodS : stS.s % F.order desc = stS.s := Nat.mod_eq_of_lt (h.hs ▸ s.val_lt)
  dsimp only [jucIdealSimStepWithPMFs, idealSimStepWithPMF]
  rw [h.sanitize_eq, PMF.map_comp]
  simp only [slotProj, hsanJ]
  have hN := fun {r cs? cs₁} h2 => slotNet_pure_eq h j₀ (r := r)
    (upd := (none, cs?)) (st₁ := slotToCRSSimState stS j₀) (cs₁ := cs₁)
    (by simpa only [Option.getD_none, slotToCRSSimState] using hsanJ) h2
  rcases hslot : stS.slots j₀ with ⟨sc0, rec0, ex0⟩
  simp only [jucIdealSlotNet, slotToCRSSimState, hslot] at hN ⊢
  cases nq with
  | readCommit =>
    cases sc0 <;> try exact hN rfl
    cases (fSt.sessions j₀).getD .idle <;> try exact hN rfl
    simp only [PMF.map_comp, Function.comp_def, (slotProj_applySlotUpd_eq h j₀ _).2,
      slotToCRSSimState, hslot, Option.getD_some]
  | readOpen =>
    rcases (fSt.sessions j₀).getD .idle with _ | ⟨b, ph⟩ <;> try exact hN rfl
    cases hop : ph.opened <;> simp only [hop, Bool.false_eq_true, ↓reduceIte, hmodS]
    · exact hN rfl
    · cases sc0
      · simp only [PMF.map_comp, Function.comp_def, (slotProj_applySlotUpd_eq h j₀ _).2,
          slotToCRSSimState, hslot, Option.getD_some]
      · exact hN rfl
  | deliverCommit c =>
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
    · exact hN rfl
    · cases rec0 <;> try exact hN rfl
      rcases sc0 with _ | sc
      · cases (fSt.sessions j₀).getD .idle <;> try exact hN rfl
        simp only [PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.map · uQ) (funext fun r₀ => ?_)
        by_cases hcc : c = simCommitPair F desc stS.x r₀ <;>
          simp only [hcc, ↓reduceIte, (slotProj_applySlotUpd_eq h j₀ _).2, slotToCRSSimState,
            hslot, Option.getD_some]
      · by_cases hcc : c = sc.msg <;> simp only [hcc, ↓reduceIte]
        · exact slotNet_pure_eq h j₀ (by simp [hslot]) rfl
        · exact hN rfl
  | deliverOpen o =>
    have hO := fun {cs? cs₁} h2 => slotNet_pure_eq h j₀ (r := .ack)
      (upd := (none, cs?)) (cs₁ := cs₁) rfl h2
    simp only [hslot] at hO
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> try exact hO rfl
    rcases rec0 with _ | c? | _ <;> try exact hO rfl
    rcases sc0 with _ | sc <;> try exact hO rfl
    rcases (fSt.sessions j₀).getD .idle with _ | ⟨b', ph⟩ <;> try exact hO rfl
    cases hop : ph.opened <;> simp only [hop, Bool.false_eq_true, ↓reduceIte, hmodS]
    · exact hO rfl
    · let rO := if b' then (sc.rand + F.order desc - stS.s) % F.order desc else sc.rand
      by_cases hoo : o = { bit := b', rand := rO } <;> simp only [hoo, rO, ↓reduceIte]
      · simp only [ValComState.stepBackdoor, ValComState.applyDeliverOpen, hop, Bool.true_and]
        exact slotNet_pure_eq h j₀ (by simp [hslot])
          (by cases ph.recDelivered <;> rfl)
      · exact hO rfl

private theorem jucHonestInv_of_slotProj_update {F : PrimeOrderGroupFamily} {desc : F.Desc} {m : ℕ}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)}
    {stS stS' : JucCRSSimState m} {fSt fSt' : MultiSessionState 2 (Fin m) CommitmentState}
    (h : JucHonestInv F desc x s C stS fSt) (j₀ : Fin m)
    (hcrs : stS'.x = stS.x ∧ stS'.s = stS.s ∧ stS'.wh = stS.wh ∧ stS'.wu = stS.wu ∧
      stS'.wv = stS.wv ∧ stS'.wDelta = stS.wDelta)
    {s' : CRSSimState × CommitmentState}
    (hupd : slotProj (stS', fSt') = Function.update (slotProj (stS, fSt)) j₀ s')
    (hs' : HonestInv F desc x s C s'.1 s'.2) :
    JucHonestInv F desc x s C stS' fSt' :=
  { hx := hcrs.1.trans h.hx
    hs := hcrs.2.1.trans h.hs
    hwh := hcrs.2.2.1.trans h.hwh
    hwu := hcrs.2.2.2.1.trans h.hwu
    hwv := hcrs.2.2.2.2.1.trans h.hwv
    hwDelta := hcrs.2.2.2.2.2.trans h.hwDelta
    hslot := fun j => by
      have hj := congrFun hupd j
      by_cases hjj : j = j₀
      · subst hjj
        simp only [Function.update_self, slotProj] at hj
        exact (Prod.mk.inj hj).1 ▸ (Prod.mk.inj hj).2 ▸ hs'
      · simp only [Function.update_of_ne hjj, slotProj] at hj
        exact (Prod.mk.inj hj).1 ▸ (Prod.mk.inj hj).2 ▸ h.hslot j }

private theorem eval_juc_H4_step_coord {F : PrimeOrderGroupFamily} {desc : F.Desc} {m : ℕ}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {stS : JucCRSSimState m} {fSt : MultiSessionState 2 (Fin m) CommitmentState}
    (h : JucHonestInv F desc x s C stS fSt) (j₀ : Fin m) (fq : CRSExecQ)
    (stepJuc : PMF (CRSExecSpec fq ×
      (JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState)))
    (hcrs : ∀ a p', (a, p') ∈ stepJuc.support →
      p'.1.x = stS.x ∧ p'.1.s = stS.s ∧ p'.1.wh = stS.wh ∧ p'.1.wu = stS.wu ∧
        p'.1.wv = stS.wv ∧ p'.1.wDelta = stS.wDelta)
    (hproj : stepJuc.map (fun (a, p') => (a, slotProj p')) =
      (idealSimStepWithPMF F desc C (PMF.uniformOfFintype (ZMod (F.order desc))) fq
          (slotProj (stS, fSt) j₀)).map
        fun (a, s') => (a, Function.update (slotProj (stS, fSt)) j₀ s')) :
    (∀ a p', (a, p') ∈ stepJuc.support → JucHonestInv F desc x s C p'.1 p'.2) ∧
      stepJuc.bind (fun (a, p') => (jucHonestRelate F desc x s p').map (a, ·)) =
      (jucHonestRelate F desc x s (stS, fSt)).bind fun st =>
        (fixedCRSStepWithPMF F desc (crsOfExponents F desc x s (x * s)) C
          (PMF.uniformOfFintype (ZMod (F.order desc))) fq (st j₀).toPair).map
          fun p => (p.1, Function.update st j₀ (JucCRSSlot.ofPair p.2)) := by
  have hsingle := eval_H4_step h0 fq (slotToCRSSimState stS j₀) ((fSt.sessions j₀).getD .idle)
    (h.hslot j₀)
  refine ⟨fun a p' hp' => ?_, ?_⟩
  · have hm : (a, slotProj p') ∈ (stepJuc.map fun (a, p') => (a, slotProj p')).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(a, p'), hp', rfl⟩
    rw [hproj, PMF.mem_support_map_iff] at hm
    obtain ⟨⟨a', s'⟩, hs', heq⟩ := hm
    obtain ⟨rfl, hupd⟩ := Prod.mk.inj heq
    exact jucHonestInv_of_slotProj_update h j₀ (hcrs a' p' hp') hupd.symm (hsingle.1 a' s' hs')
  · have hbindL :
        stepJuc.bind (fun (a, p') => (jucHonestRelate F desc x s p').map (a, ·)) =
          (stepJuc.map fun (a, p') => (a, slotProj p')).bind fun (a, tbl') =>
            (PMF.piFin fun j => (honestRelate F desc x s (tbl' j)).map JucCRSSlot.ofPair).map
              (a, ·) := by
      rw [PMF.bind_map]
      rfl
    rw [hbindL, hproj]
    have hstep2 := congrArg (PMF.map fun (a, p) => (a, JucCRSSlot.ofPair p)) hsingle.2
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hstep2
    have hcoord := piFin_coord_step j₀
      (fun u => (honestRelate F desc x s u).map JucCRSSlot.ofPair)
      (slotProj (stS, fSt))
      (idealSimStepWithPMF F desc C (PMF.uniformOfFintype (ZMod (F.order desc))) fq
        (slotProj (stS, fSt) j₀))
      (fun sl => (fixedCRSStepWithPMF F desc (crsOfExponents F desc x s (x * s)) C
        (PMF.uniformOfFintype (ZMod (F.order desc))) fq sl.toPair).map
        fun p => (p.1, JucCRSSlot.ofPair p.2))
      (by
        simpa only [PMF.bind_map, PMF.map_comp, Function.comp_def, slotProj,
          JucCRSSlot.toPair, JucCRSSlot.ofPair] using hstep2)
    simpa only [PMF.map_comp, Function.comp_def, jucHonestRelate] using hcoord

private theorem jucHonestStep_noop {F : PrimeOrderGroupFamily} {desc : F.Desc} {m : ℕ}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} {α : Type} {a : α}
    {stS : JucCRSSimState m} {fSt : MultiSessionState 2 (Fin m) CommitmentState}
    {fstep : JucCRSState m → PMF (α × JucCRSState m)}
    (hp : JucHonestInv F desc x s C stS fSt) (hf : ∀ st, fstep st = PMF.pure (a, st)) :
    (∀ a' p', (a', p') ∈ (PMF.pure (a, (stS, fSt))).support →
      JucHonestInv F desc x s C p'.1 p'.2) ∧
      (PMF.pure (a, (stS, fSt))).bind (fun (a', p') => (jucHonestRelate F desc x s p').map
        (a', ·)) = (jucHonestRelate F desc x s (stS, fSt)).bind fstep :=
  ⟨fun _ _ hm => by
    rw [PMF.mem_support_pure_iff] at hm
    cases hm
    exact hp,
   by
     rw [PMF.pure_bind, show fstep = fun st => PMF.pure (a, st) from funext hf]
     exact (PMF.bind_pure_comp _ _).symm⟩

private theorem eval_juc_H4_step {F : PrimeOrderGroupFamily} {desc : F.Desc} {m : ℕ}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (q : JucCRSExecQ m) (p : JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState)
    (hp : JucHonestInv F desc x s C p.1 p.2) :
    (∀ a' p', (a', p') ∈ (jucIdealSimStepWithPMFs F desc C
        (fun _ => PMF.uniformOfFintype (ZMod (F.order desc))) q p).support →
      JucHonestInv F desc x s C p'.1 p'.2) ∧
    (jucIdealSimStepWithPMFs F desc C
        (fun _ => PMF.uniformOfFintype (ZMod (F.order desc))) q p).bind
        (fun (a, p') => (jucHonestRelate F desc x s p').map (a, ·)) =
      (jucHonestRelate F desc x s p).bind
        (jucFixedCRSStepWithPMFs F desc (crsOfExponents F desc x s (x * s)) C
          (fun _ => PMF.uniformOfFintype (ZMod (F.order desc))) q) := by
  rcases p with ⟨stS, fSt⟩
  dsimp only at hp
  rcases q with ⟨i, req⟩ | qAdv
  · refine eval_juc_H4_step_coord h0 hp req.ssid (.inl (i, req.input)) _ ?_ ?_
    · intro a p' hm
      dsimp only [jucIdealSimStepWithPMFs] at hm
      by_cases hi : i ∈ C <;>
        simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm <;>
        exact hm.2 ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [jucIdealSimStepWithPMFs, idealSimStepWithPMF]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte, PMF.pure_map, Function.update_eq_self]
      · simp only [hi, ↓reduceIte, fcom, fcomVal, ProbComp.eval_pure, PMF.pure_map, slotProj]
        refine congrArg PMF.pure (Prod.ext rfl (funext fun j => ?_))
        by_cases hj : j = req.ssid <;> simp [slotProj, hj]
  · rcases qAdv with _ | ⟨j₀, nq⟩ | ⟨i, ⟨⟩⟩ | u
    · dsimp only [jucIdealSimStepWithPMFs]
      rw [hp.sanitize_eq]
      exact jucHonestStep_noop hp fun _ => rfl
    · refine eval_juc_H4_step_coord h0 hp j₀ (.inr (.inr (.inl nq))) _ ?_
        (map_slotProj_jucIdealSlotNet hp j₀ nq)
      intro a p' hm
      dsimp only [jucIdealSimStepWithPMFs] at hm
      rw [hp.sanitize_eq, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨_, upd⟩, -, heq⟩ := hm
      cases heq
      exact (slotProj_applySlotUpd_eq hp j₀ upd).1
    · dsimp only [jucIdealSimStepWithPMFs]
      by_cases hi : i ∈ C <;> simp only [hp.sanitize_eq, hi, ↓reduceIte]
      · exact jucHonestStep_noop hp fun _ => by
          simp only [jucFixedCRSStepWithPMFs, hi, ↓reduceIte, clampCRS_crsOfExponents]
          simp only [hp.hwh, hp.hwu, hp.hwv, crsOfExponents]
      · exact jucHonestStep_noop hp fun _ => by simp only [jucFixedCRSStepWithPMFs, hi, ↓reduceIte]
    · cases u
      dsimp only [jucIdealSimStepWithPMFs]
      rw [hp.sanitize_eq]
      exact jucHonestStep_noop hp fun _ => by
        simp only [jucFixedCRSStepWithPMFs, clampCRS_crsOfExponents]
        simp only [hp.hwh, hp.hwu, hp.hwv, crsOfExponents]

/-- Exact PMF equality (Hop 4, `H₃ = H₄`) between the uniform-exponent multi-session simulator
kernel `jucIdealSimStepWithPMFs` and the uniform-exponent fixed-CRS kernel
`jucFixedCRSStepWithPMFs` when committer `0` is honest (`0 ∉ C`). Lifts single-session
`CRSCommitmentInternal.eval_H4_step` coordinatewise across `Fin m` via `PMF.piFin`. -/
private theorem eval_juc_H4_eq_H3 {F : PrimeOrderGroupFamily} {desc : F.Desc} {m : ℕ}
    (κ : ℕ) {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (prog : ProbOracleComp (JucCRSExecSpec m) Bool) :
    (ProbOracleComp.runWith
        (jucIdealSimStepWithPMFs F desc C
          (fun _ => PMF.uniformOfFintype (ZMod (F.order desc))))
        prog (jucSimInitHonest F desc m x s,
          { secParam := κ, corrupted := C, sessions := fun _ => none })).map Prod.fst =
      (ProbOracleComp.runWith
        (jucFixedCRSStepWithPMFs F desc (crsOfExponents F desc x s (x * s)) C
          (fun _ => PMF.uniformOfFintype (ZMod (F.order desc))))
        prog (JucCRSState.empty m)).map Prod.fst := by
  have hrel0 : jucHonestRelate F desc x s (jucSimInitHonest F desc m x s,
      { secParam := κ, corrupted := C, sessions := fun _ => none }) =
      PMF.pure (JucCRSState.empty m) := by
    ext st
    simp only [jucHonestRelate, slotProj, Option.getD_none, honestRelate, PMF.pure_map,
      PMF.piFin_apply, PMF.pure_apply]
    by_cases hst : st = JucCRSState.empty m
    · subst hst
      simp [JucCRSState.empty, JucCRSSlot.ofPair]
    · simp only [hst, ↓reduceIte]
      obtain ⟨j, hj⟩ : ∃ j, st j ≠ JucCRSSlot.ofPair (.idle, .waiting) := by
        by_contra h
        push Not at h
        exact hst (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant _ _
    (jucHonestRelate F desc x s) (fun p => JucHonestInv F desc x s C p.1 p.2)
    (fun q p hp => (eval_juc_H4_step h0 q p hp).1)
    (fun q p hp => (eval_juc_H4_step h0 q p hp).2) prog
    (jucSimInitHonest F desc m x s, { secParam := κ, corrupted := C, sessions := fun _ => none })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl⟩⟩
  rw [hsim, hrel0, PMF.pure_bind]

/-! ### Exponent-pulling and main 6-hop DDH advantage bound (`0 ∉ C`) -/

private theorem eval_exec_jucCRS_real_bind_draw (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    ((draw κ).eval.bind fun z =>
      (exec (jucCRSProtocol F d m) (dummyAdversary 2 _ _) C Z κ z).eval) =
    (F.sampleExp κ (d κ)).eval.bind fun x =>
      (F.sampleExp κ (d κ)).eval.bind fun s =>
        (F.sampleExp κ (d κ)).eval.bind fun t =>
          (draw κ).eval.bind fun z =>
            ((jucFixedCRSMachine F (d κ) m (crsOfExponents F (d κ) x s t) κ C).run
              (Z κ z)).eval := by
  simp only [exec_dummyAdversary, eval_exec_jucCRSProtocol_eq_bind_exponents]
  peel_binds x s t z
  rfl

private theorem eval_exec_jucCRS_ideal_honest_bind_draw (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    ((draw κ).eval.bind fun z =>
      (exec (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) C Z κ z).eval) =
    (F.sampleExp κ (d κ)).eval.bind fun x =>
      (F.sampleExp κ (d κ)).eval.bind fun s =>
        (draw κ).eval.bind fun z =>
          (ProbOracleComp.runWith
            (fun q st => Machine.closeEval
              (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
                q).run st))
            (Z κ z) (jucSimInitHonest F (d κ) m x s,
              { secParam := κ, corrupted := C, sessions := fun _ => none })).map Prod.fst := by
  simp only [exec, SSP.eval_run_eq_runWith, execIdeal_juc_init_honest F d m κ h0, pmf_norm]
  peel_binds x s z
  exact PMF.pure_bind _ _

/-- Concrete static-corruption DDH advantage reduction for `jucCRSProtocol F d m` against
`(fcom.multiSession (Fin m)).toProtocol` with simulator `jucCRSSim F d m` whenever committer `0`
is honest (`0 ∉ C`, covering `C = ∅` and `C = {1}`), for any session count `m : ℕ` and any
auxiliary-input sampler `draw` (#1212, #8377, #5293). The distinguishing advantage is at most the
DDH advantage of `jucFixedCRSRun F m C Z draw` plus `(2 * m + 5) / 2 ^ κ`. -/
theorem advantage_jucCRS_honestCommitter_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
        ((draw κ).eval.bind fun z =>
          (exec (jucCRSProtocol F d m) (dummyAdversary 2 _ _) C Z κ z).eval)
        ((draw κ).eval.bind fun z =>
          (exec (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) C Z κ z).eval) ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n)) (jucFixedCRSRun F m C Z draw) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n)) (jucFixedCRSRun F m C Z draw) κ) +
      ((2 * m + 5 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  let uQ : PMF (ZMod (F.order (d κ))) := PMF.uniformOfFintype _
  let runFixed (crs : CRSTriple) (z : List Bool) : PMF Bool :=
    ((jucFixedCRSMachine F (d κ) m crs κ C).run (Z κ z)).eval
  let idealRun (x s : ZMod (F.order (d κ))) (z : List Bool) : Game :=
    (ProbOracleComp.runWith (fun q st => Machine.closeEval
      (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
        q).run st))
      (Z κ z) (jucSimInitHonest F (d κ) m x s,
        { secParam := κ, corrupted := C, sessions := fun _ => none })).map Prod.fst
  let bindXSZ (body : ZMod (F.order (d κ)) → ZMod (F.order (d κ)) → List Bool → Game) : Game :=
    uQ.bind fun x => uQ.bind fun s => (draw κ).eval.bind fun z => body x s z
  let gH1 : Game := uQ.bind fun x => uQ.bind fun s => uQ.bind fun t =>
    (draw κ).eval.bind fun z => runFixed (crsOfExponents F (d κ) x s t) z
  let gH2 : Game := bindXSZ fun x s z => runFixed (crsOfExponents F (d κ) x s (x * s)) z
  let gH3 : Game := bindXSZ fun x s z => (ProbOracleComp.runWith
    (jucFixedCRSStepWithPMFs F (d κ) (crsOfExponents F (d κ) x s (x * s)) C (fun _ => uQ))
    (Z κ z) (JucCRSState.empty m)).map Prod.fst
  let gH4 : Game := bindXSZ fun x s z => (ProbOracleComp.runWith
    (jucIdealSimStepWithPMFs F (d κ) C (fun _ => uQ))
    (Z κ z) (jucSimInitHonest F (d κ) m x s,
      { secParam := κ, corrupted := C, sessions := fun _ => none })).map Prod.fst
  let gH5 : Game := bindXSZ idealRun
  have hH1_ddh : F.ddhRandomGame (fun n => PMF.pure (d n)) (jucFixedCRSRun F m C Z draw) κ = gH1 :=
    by simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup_pure,
      eval_ddhRandomExperiment, jucFixedCRSRun, ProbComp.eval_bind, gH1, runFixed,
      crsOfExponents, uQ]
  have hH2_ddh : F.ddhRealGame (fun n => PMF.pure (d n)) (jucFixedCRSRun F m C Z draw) κ = gH2 :=
    by simp only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup_pure, eval_ddhRealExperiment,
      jucFixedCRSRun, ProbComp.eval_bind, gH2, bindXSZ, runFixed, crsOfExponents, uQ]
  have hop1 : Game.advantage ((draw κ).eval.bind fun z =>
      (exec (jucCRSProtocol F d m) (dummyAdversary 2 _ _) C Z κ z).eval) gH1 ≤ 3 / (2 : ℝ≥0) ^ κ :=
    (eval_exec_jucCRS_real_bind_draw F d m C Z draw κ) ▸
      F.advantage_bind_sampleExp_triple_le κ (d κ) fun x s t =>
        (draw κ).eval.bind fun z => runFixed (crsOfExponents F (d κ) x s t) z
  have hop6 : Game.advantage gH5 ((draw κ).eval.bind fun z =>
      (exec (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) C Z κ z).eval) ≤
      2 / (2 : ℝ≥0) ^ κ := by
    rw [eval_exec_jucCRS_ideal_honest_bind_draw F d m h0 Z draw κ, Game.advantage_comm]
    exact F.advantage_bind_sampleExp_pair_le κ (d κ) fun x s =>
      (draw κ).eval.bind fun z => idealRun x s z
  rw [hH1_ddh, hH2_ddh]
  game_trans [gH1, gH2, gH3, gH4, gH5] using [hop1, le_rfl,
    by
      dsimp only [gH2, gH3, bindXSZ, runFixed]
      peel_binds x s z
      rw [SSP.eval_run_eq_runWith_of_pure_init _ (JucCRSState.empty m) (ProbComp.eval_pure _),
        Game.advantage_comm]
      exact advantage_jucFixedCRS_sampleExp_uniform_le F (d κ) _ κ C (Z κ z),
    by
      dsimp only [gH3, gH4, bindXSZ]
      peel_binds x s z
      exact (eval_juc_H4_eq_H3 κ h0 (Z κ z)).symm,
    by
      dsimp only [gH4, gH5, bindXSZ, idealRun]
      peel_binds x s z
      exact advantage_jucIdealSim_uniform_sampleExp_le F d m κ h0 x s (Z κ z),
    hop6]
  rw [Game.advantage_comm gH1 gH2]
  push_cast
  exact le_of_eq (by ring)

/-- Unified concrete static-corruption distinguishing advantage reduction for `jucCRSProtocol F d m`
against `(fcom.multiSession (Fin m)).toProtocol` with simulator `jucCRSSim F d m` across all four
static corruption sets `C ⊆ Fin 2` (`∅`, `{0}`, `{1}`, `{0, 1}`), arbitrary session count `m : ℕ`,
and any auxiliary-input sampler `draw` (#1212, #8377, #5293). -/
theorem advantage_jucCRS_dummy_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
        ((draw κ).eval.bind fun z =>
          (exec (jucCRSProtocol F d m) (dummyAdversary 2 _ _) C Z κ z).eval)
        ((draw κ).eval.bind fun z =>
          (exec (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) C Z κ z).eval) ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ
      else
        Game.advantage
          (F.ddhRealGame (fun n => PMF.pure (d n)) (jucFixedCRSRun F m C Z draw) κ)
          (F.ddhRandomGame (fun n => PMF.pure (d n)) (jucFixedCRSRun F m C Z draw) κ) +
        ((2 * m + 5 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  rcases finset_fin2_cases C with rfl | rfl | rfl | rfl
  · simp only [Finset.notMem_empty, ↓reduceIte]
    exact advantage_jucCRS_honestCommitter_le F d m (by decide) Z draw κ
  · have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
    have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    simp only [h0, h1, ↓reduceIte]
    peel_binds z
    exact advantage_jucCRS_corruptCommitter_le F d m h0 h1 Z κ z
  · have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    simp only [h0, ↓reduceIte]
    exact advantage_jucCRS_honestCommitter_le F d m h0 Z draw κ
  · have h0 : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
    have h1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
    simp only [h0, h1, ↓reduceIte]
    peel_binds z
    rw [eval_exec_jucCRS_corruptBoth F d m h0 h1 Z κ z, Game.advantage_self]

end Cslib.Crypto.Protocols.UC.JointStateCRS
