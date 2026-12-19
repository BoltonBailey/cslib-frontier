/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Binding
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.HidingSteps
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.GameHop

/-!
# CRS-Hybrid Dual-Mode DDH Commitment: Honest-Committer DDH Advantage Bound

This module proves the concrete static-corruption DDH advantage reduction for
`Cslib.Crypto.Protocols.UC.crsCommitProtocol` against `Cslib.Crypto.Protocols.UC.fcom` with
simulator `Cslib.Crypto.Protocols.UC.crsCommitSim`, in the single-session local
$\mathcal{F}_{\mathrm{crs}}$-hybrid port model (#8377).

Building on `CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Binding` (which proves
honest completeness and the corrupted-committer cases `0 ∈ C`), this module reduces the
honest-committer distinguishing advantage (`0 ∉ C`, covering both `C = ∅` and `C = {1}`) to
`PrimeOrderGroupFamily.ddhRealGame` vs. `PrimeOrderGroupFamily.ddhRandomGame` on the concrete
distinguisher program `fixedCRSRun` plus `7 / 2 ^ κ`, via 6 hops:

1. `Real → H₁` (`≤ 3 / 2 ^ κ`): replace `fcrs`'s three `F.sampleExp` draws with uniform `ZMod q`.
2. `H₁ → H₂` (`= DDHAdv`): switch the random CRS triple `(x • g, s • g, t • g)` to the real DDH
   triple `(x • g, s • g, (x * s) • g)` via a single call to `fixedCRSRun`.
3. `H₂ → H₃` (`≤ 1 / 2 ^ κ`): replace honest committer `0`'s single `F.sampleExp` draw `r` with
   uniform `ZMod q`.
4. `H₃ = H₄` (`= 0`): exact PMF equality via `ProbOracleComp.runWith_simulation_of_invariant`,
   reparameterizing `.commit b` by `Equiv.subRight (if b then s else 0)` and
   `dualModeCommit_equivocate`.
5. `H₄ → H₅` (`≤ 1 / 2 ^ κ`): replace `crsCommitSim`'s single uniform draw `r₀` with `F.sampleExp`.
6. `H₅ → Ideal` (`≤ 2 / 2 ^ κ`): replace `crsCommitSim`'s two uniform CRS exponents `(x, s)` with
   `F.sampleExp`.

## Scope notes

All theorems in this module are **concrete advantage reductions** (`DDHAdv + 7 / 2 ^ κ`) in the
single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid port model (#8377) with an authenticated
`0 → 1` commitment channel and approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`).
They are inequalities for an arbitrary environment `Z` and auxiliary-input sampler `draw`, with no
efficiency premise. The strict-PPT certificate `isPPT_fixedCRSRun` of `fixedCRSRun` and the
emulation theorem `crsCommit_emulatesOn_admissible_of_ddh` (`UC.Computational.EmulatesOn`) are in
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize` (#5293, #8377).

## Main definitions

* `Cslib.Crypto.Protocols.UC.fixedCRSRun`: concrete DDH distinguisher program executing an
  arbitrary environment `Z` (with auxiliary input drawn from `draw`) against `fixedCRSMachine` on
  an encoded challenge triple (its strict-PPT certificate is `isPPT_fixedCRSRun`, #5293, #8377).

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_crsCommit_honestCommitter_le`: concrete `DDHAdv + 7 / 2 ^ κ`
  advantage reduction for `0 ∉ C` (`C = ∅` and `C = {1}`) under any auxiliary-input sampler `draw`.
* `Cslib.Crypto.Protocols.UC.advantage_crsCommit_dummy_le`: unified concrete advantage bound across
  all four static corruption sets `C ⊆ Fin 2`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]:
  CRS model ($\mathcal{F}_{\mathrm{crs}}$) and Section 2.2, Figure 2 ($\mathcal{F}_{\mathrm{com}}$).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability
open Cslib.Crypto
open scoped ENNReal NNReal

open CRSCommitmentInternal

/-- Concrete DDH distinguisher program executing an arbitrary environment `Z` (with auxiliary input
drawn from `draw`) against `fixedCRSMachine` on the encoded challenge triple `{ h, u, v }`. The
definition carries no efficiency premise; `isPPT_fixedCRSRun` in
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize` certifies it as strict PPT
when `Z` is a strict-PPT environment over `fcomPartyPort` and `crsCommitRealNetPort` and `draw` is
strict PPT (#5293, #8377). -/
@[expose] noncomputable def fixedCRSRun (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (draw : ℕ → ProbComp (List Bool)) : F.DDHDistinguisher :=
  fun κ desc h u v => do
    let z ← draw κ
    (fixedCRSMachine F desc
      { h := F.encode desc h, u := F.encode desc u, v := F.encode desc v } κ C).run (Z κ z)

/-! ### Exact PMF equivalence between `H₃` and `H₄` (Hop 4) -/

private structure HonestInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s : ZMod (F.order desc)) (C : Finset (Fin 2))
    (stS : CRSSimState) (fSt : CommitmentState) : Prop where
  hx : stS.x = x.val
  hs : stS.s = s.val
  hwh : stS.wh = (crsOfExponents F desc x s (x * s)).h
  hwu : stS.wu = (crsOfExponents F desc x s (x * s)).u
  hwv : stS.wv = (crsOfExponents F desc x s (x * s)).v
  hwDelta : stS.wDelta = []
  hextracted : stS.extracted = none
  hsimCommit : match stS.simCommit with
    | none => True
    | some sc =>
      sc.rand < F.order desc ∧
      sc.msg = dualModeCommit F desc (crsOfExponents F desc x s (x * s)) false sc.rand ∧
      fSt ≠ .idle
  hrec : match fSt with
    | .idle => stS.recState = .waiting
    | .active _ ph =>
      (ph.openDelivered = true → ph.opened = true ∧ ph.recDelivered = true) ∧
      (ph.recDelivered = true → stS.simCommit.isSome ∧ (1 : Fin 2) ∉ C) ∧
      stS.recState =
        if ph.openDelivered then .opened
        else if ph.recDelivered then .committed none
        else .waiting

private theorem HonestInv.sanitize_eq {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} {stS : CRSSimState} {fSt : CommitmentState}
    (h : HonestInv F desc x s C stS fSt) :
    sanitizeSimState (F.elemLenBound desc) (F.order desc) stS = stS := by
  rcases stS with ⟨sx, ss, swh, swu, swv, swD, ssc, srec, sext⟩
  rcases h with ⟨hx, hs, hwh, hwu, hwv, hwD, _, hsc, hrec⟩
  dsimp only at hx hs hwh hwu hwv hwD hsc hrec
  subst hx hs hwh hwu hwv hwD
  have hcl : ∀ y : F.Carrier desc, clampWord (F.elemLenBound desc) (F.encode desc y) =
      F.encode desc y := fun y => clampWord_of_le (F.length_encode_le_elemLenBound desc y)
  have hrec_cases : srec = .waiting ∨ srec = .committed none ∨ srec = .opened := by
    cases fSt with
    | idle => exact Or.inl hrec
    | active _ ph =>
      rw [hrec.2.2]
      cases ph.openDelivered <;> cases ph.recDelivered <;> simp
  have hsc' : (ssc.map fun sc =>
      ({ msg := { c₁ := clampWord (F.elemLenBound desc) sc.msg.c₁,
                  c₂ := clampWord (F.elemLenBound desc) sc.msg.c₂ },
         rand := sc.rand % F.order desc } : CRSSimCommit)) = ssc := by
    cases ssc with
    | none => rfl
    | some sc =>
      obtain ⟨hr₀, hc, _⟩ := hsc
      have hlen := hc ▸ length_dualModeCommit_le F desc x s (x * s) false sc.rand
      simp only [Option.map_some, clampWord_of_le hlen.1, clampWord_of_le hlen.2,
        Nat.mod_eq_of_lt hr₀]
  rcases hrec_cases with rfl | rfl | rfl <;>
    simp only [sanitizeSimState, crsOfExponents, Nat.mod_eq_of_lt x.val_lt,
      Nat.mod_eq_of_lt s.val_lt, hcl,
      clampWord_of_le (w := []) (Nat.zero_le (F.elemLenBound desc)), hsc']

private theorem HonestInv.withSimCommit {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} {stS : CRSSimState} {b : Bool}
    {ph : CommitmentPhase} (hp : HonestInv F desc x s C stS (.active b ph))
    (r₀ : ZMod (F.order desc)) :
    HonestInv F desc x s C
      { stS with simCommit := some { msg := simCommitPair F desc stS.x r₀, rand := r₀.val } }
      (.active b ph) :=
  { hp with
    hsimCommit := ⟨r₀.val_lt,
      by rw [hp.hx]; exact simCommitPair_eq_dualModeCommit_false F desc x s r₀,
      fun hc => by cases hc⟩
    hrec := ⟨hp.hrec.1, fun h => ⟨rfl, (hp.hrec.2.1 h).2⟩, hp.hrec.2.2⟩ }

private theorem HonestInv.phase_of_recState {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} {stS : CRSSimState} {b : Bool}
    {ph : CommitmentPhase} (hp : HonestInv F desc x s C stS (.active b ph)) :
    match stS.recState with
    | .waiting => ph.openDelivered = false ∧ ph.recDelivered = false
    | .committed _ => ph.openDelivered = false ∧ ph.recDelivered = true
    | .opened => ph.openDelivered = true := by
  rw [hp.hrec.2.2]
  cases ph.openDelivered <;> cases ph.recDelivered <;> simp

private theorem HonestInv.withRecDelivered {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} {stS : CRSSimState} {b : Bool}
    {ph : CommitmentPhase} (hp : HonestInv F desc x s C stS (.active b ph))
    (h1 : (1 : Fin 2) ∉ C) (hrec : stS.recState = .waiting) {sc : CRSSimCommit}
    (hsc : stS.simCommit = some sc) :
    HonestInv F desc x s C { stS with recState := .committed none }
      (.active b { ph with recDelivered := true }) := by
  have hph := hp.phase_of_recState; rw [hrec] at hph
  have hscInfo := hp.hsimCommit; rw [hsc] at hscInfo
  exact { hp with
    hsimCommit := by rw [hsc]; exact ⟨hscInfo.1, hscInfo.2.1, fun hc => by cases hc⟩
    hrec := ⟨fun h => by rw [hph.1] at h; exact Bool.noConfusion h,
      fun _ => ⟨by rw [hsc]; rfl, h1⟩, by simp only [hph.1, Bool.false_eq_true, ↓reduceIte]⟩ }

private def realStateOf (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s : ZMod (F.order desc)) (b : Bool) (ph : CommitmentPhase) (r₀ : ZMod (F.order desc)) :
    CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState :=
  let qOrd := F.order desc
  let c := dualModeCommit F desc (crsOfExponents F desc x s (x * s)) false r₀.val
  let o : CRSOpenMsg :=
    { bit := b, rand := if b then (r₀.val + qOrd - s.val) % qOrd else r₀.val }
  (if ph.opened then .opened c o else .committed c o,
    if ph.openDelivered then .opened b else if ph.recDelivered then .committed c else .waiting)

private noncomputable def honestRelate (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s : ZMod (F.order desc)) :
    CRSSimState × CommitmentState →
      PMF (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)
  | (_, .idle) => PMF.pure (.idle, .waiting)
  | (stS, .active b ph) => match stS.simCommit with
    | some sc => PMF.pure (realStateOf F desc x s b ph (sc.rand : ZMod (F.order desc)))
    | none => (PMF.uniformOfFintype (ZMod (F.order desc))).map fun r₀ =>
        realStateOf F desc x s b ph r₀

private theorem mem_honestRelate_active {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {x s : ZMod (F.order desc)} {stS : CRSSimState} {b : Bool} {ph : CommitmentPhase}
    {st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState}
    (hst : st ∈ (honestRelate F desc x s (stS, .active b ph)).support) :
    ∃ r₀ : ZMod (F.order desc), st = realStateOf F desc x s b ph r₀ := by
  dsimp only [honestRelate] at hst
  cases hsc : stS.simCommit with
  | some sc =>
    rw [hsc, PMF.mem_support_pure_iff] at hst
    exact ⟨(sc.rand : ZMod (F.order desc)), hst⟩
  | none =>
    rw [hsc, PMF.mem_support_map_iff] at hst
    obtain ⟨r₀, _, heq⟩ := hst; exact ⟨r₀, heq.symm⟩

private theorem honestStep_pure {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} {α : Type} {a : α}
    {stS' : CRSSimState} {fSt' : CommitmentState}
    {rhs : PMF (α × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState))}
    (hinv' : HonestInv F desc x s C stS' fSt')
    (heq : (honestRelate F desc x s (stS', fSt')).map (a, ·) = rhs) :
    (∀ a' s', (a', s') ∈ (PMF.pure (a, (stS', fSt'))).support →
      HonestInv F desc x s C s'.1 s'.2) ∧
    (PMF.pure (a, (stS', fSt'))).bind (fun (p₁, p₂) =>
      (honestRelate F desc x s p₂).map (p₁, ·)) = rhs :=
  ⟨fun _ _ hm => by rw [PMF.mem_support_pure_iff] at hm; cases hm; exact hinv',
    by rw [PMF.pure_bind]; exact heq⟩

private theorem honestStep_noop {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} {α : Type} {a : α}
    {stS : CRSSimState} {fSt : CommitmentState}
    {g : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState →
      PMF (α × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState))}
    (hp : HonestInv F desc x s C stS fSt)
    (h : ∀ st ∈ (honestRelate F desc x s (stS, fSt)).support, g st = PMF.pure (a, st)) :
    (∀ a' s', (a', s') ∈ (PMF.pure (a, (stS, fSt))).support →
      HonestInv F desc x s C s'.1 s'.2) ∧
    (PMF.pure (a, (stS, fSt))).bind (fun (p₁, p₂) =>
      (honestRelate F desc x s p₂).map (p₁, ·)) =
      (honestRelate F desc x s (stS, fSt)).bind g :=
  honestStep_pure hp <| by
    rw [← PMF.bind_pure_comp]
    exact PMF.bind_congr_on_support _ _ _ fun x hx => (h x hx).symm

private theorem honestStep_noop_idle {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} {α : Type} {a : α} {stS : CRSSimState}
    {g : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState →
      PMF (α × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState))}
    (hp : HonestInv F desc x s C stS .idle)
    (h : g (.idle, .waiting) = PMF.pure (a, (.idle, .waiting))) :
    (∀ a' s', (a', s') ∈ (PMF.pure (a, (stS, .idle))).support →
      HonestInv F desc x s C s'.1 s'.2) ∧
    (PMF.pure (a, (stS, .idle))).bind (fun (p₁, p₂) =>
      (honestRelate F desc x s p₂).map (p₁, ·)) =
      (honestRelate F desc x s (stS, .idle)).bind g :=
  honestStep_noop hp fun _ hst => by
    dsimp only [honestRelate] at hst; rw [PMF.mem_support_pure_iff] at hst; subst hst; exact h

private theorem honestStep_noop_active {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} {α : Type} {a : α}
    {stS : CRSSimState} {b : Bool} {ph : CommitmentPhase}
    {g : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState →
      PMF (α × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState))}
    (hp : HonestInv F desc x s C stS (.active b ph))
    (h : ∀ r₀ : ZMod (F.order desc),
      g (realStateOf F desc x s b ph r₀) = PMF.pure (a, realStateOf F desc x s b ph r₀)) :
    (∀ a' s', (a', s') ∈ (PMF.pure (a, (stS, .active b ph))).support →
      HonestInv F desc x s C s'.1 s'.2) ∧
    (PMF.pure (a, (stS, .active b ph))).bind (fun (p₁, p₂) =>
      (honestRelate F desc x s p₂).map (p₁, ·)) =
      (honestRelate F desc x s (stS, .active b ph)).bind g :=
  honestStep_noop hp fun _ hst => let ⟨r₀, hr⟩ := mem_honestRelate_active hst; hr ▸ h r₀

private theorem honestStep_lazyDraw {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {x s : ZMod (F.order desc)} {C : Finset (Fin 2)} {α : Type}
    {stS : CRSSimState} {b : Bool} {ph : CommitmentPhase}
    (hp : HonestInv F desc x s C stS (.active b ph)) (hsc : stS.simCommit = none)
    (reply : ZMod (F.order desc) → α)
    {g : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState →
      PMF (α × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState))}
    (hg : ∀ r₀ : ZMod (F.order desc),
      g (realStateOf F desc x s b ph r₀) = PMF.pure (reply r₀, realStateOf F desc x s b ph r₀)) :
    let out := (PMF.uniformOfFintype (ZMod (F.order desc))).map fun r₀ =>
      (reply r₀,
        (sanitizeSimState (F.elemLenBound desc) (F.order desc)
          { stS with simCommit := some { msg := simCommitPair F desc stS.x r₀, rand := r₀.val } },
          (.active b ph : CommitmentState)))
    (∀ a' s', (a', s') ∈ out.support → HonestInv F desc x s C s'.1 s'.2) ∧
      out.bind (fun (p₁, p₂) => (honestRelate F desc x s p₂).map (p₁, ·)) =
        (honestRelate F desc x s (stS, .active b ph)).bind g := by
  refine ⟨fun _ _ hm => ?_, ?_⟩
  · rw [PMF.mem_support_map_iff] at hm; obtain ⟨r₀, _, heq⟩ := hm; cases heq
    rw [(hp.withSimCommit r₀).sanitize_eq]; exact hp.withSimCommit r₀
  · simp only [honestRelate, hsc, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun r₀ => ?_)
    rw [(hp.withSimCommit r₀).sanitize_eq, hg r₀]
    simp only [PMF.pure_map, ZMod.natCast_zmod_val]

private theorem rOpen_mod_eq {qOrd r₀ sVal : ℕ} (hr₀ : r₀ < qOrd) (b : Bool) :
    (if b then (r₀ + qOrd - sVal) % qOrd else r₀) % qOrd =
      if b then (r₀ + qOrd - sVal) % qOrd else r₀ := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod, Nat.mod_eq_of_lt hr₀]

private theorem dualModeVerify_equivocate (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s : ZMod (F.order desc)) (b : Bool) {r₀ : ℕ} (hr₀ : r₀ < F.order desc) :
    let qOrd := F.order desc
    let rOpen := if b then (r₀ + qOrd - s.val) % qOrd else r₀
    dualModeVerify F desc (crsOfExponents F desc x s (x * s))
      (dualModeCommit F desc (crsOfExponents F desc x s (x * s)) false r₀)
      { bit := b, rand := rOpen } = true := by
  have heq := dualModeCommit_equivocate F desc x s (r₀ : ZMod (F.order desc)) b
  have hrOpenLt :
      (if b then (r₀ + F.order desc - s.val) % F.order desc else r₀) < F.order desc := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hr₀
    · exact Nat.mod_lt _ (NeZero.pos (F.order desc))
  have hcEq : dualModeCommit F desc (crsOfExponents F desc x s (x * s)) false r₀ =
      dualModeCommit F desc (crsOfExponents F desc x s (x * s)) b
        (if b then (r₀ + F.order desc - s.val) % F.order desc else r₀) := by
    have h1' := heq.1; rw [heq.2, ZMod.val_natCast_of_lt hr₀] at h1'; exact h1'.symm
  rw [hcEq]
  exact dualModeVerify_dualModeCommit F desc _ b hrOpenLt

private theorem eval_H4_step_party (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (x s : ZMod (F.order desc)) (i : Fin 2) (inp : CommitmentInput)
    (stS : CRSSimState) (fSt : CommitmentState) (hp : HonestInv F desc x s C stS fSt) :
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    let f₁ := idealSimStepWithPMF F desc C uQ (.inl (i, inp)) (stS, fSt)
    let f₂ := fixedCRSStepWithPMF F desc (crsOfExponents F desc x s (x * s)) C uQ (.inl (i, inp))
    (∀ a' s', (a', s') ∈ f₁.support → HonestInv F desc x s C s'.1 s'.2) ∧
      f₁.bind (fun (p₁, p₂) => (honestRelate F desc x s p₂).map (p₁, ·)) =
        (honestRelate F desc x s (stS, fSt)).bind f₂ := by
  dsimp only [idealSimStepWithPMF]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    exact honestStep_noop hp fun _ _ => by simp only [fixedCRSStepWithPMF, hi, ↓reduceIte]
  · simp only [hi, ↓reduceIte, fcom, fcomVal, ProbComp.eval_pure, PMF.pure_map]
    by_cases hi0 : i = 0
    · subst hi0
      cases inp with
      | commit b =>
        simp only [ValComState.stepInput, ↓reduceIte]
        cases fSt with
        | idle =>
          have hscNone : stS.simCommit = none := by
            cases h : stS.simCommit
            · rfl
            · exact absurd rfl (h ▸ hp.hsimCommit).2.2
          have hinv' : HonestInv F desc x s C stS (.committed b false) :=
            { hp with
              hsimCommit := by rw [hscNone]; trivial
              hrec := ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, hp.hrec⟩ }
          refine honestStep_pure hinv' ?_
          simp only [honestRelate, ValComState.committed, hscNone, fixedCRSStepWithPMF, hi,
            ↓reduceIte, PMF.pure_bind, clampCRS_crsOfExponents, PMF.map_comp, Function.comp_def]
          let e : ZMod (F.order desc) ≃ ZMod (F.order desc) :=
            if b then Equiv.subRight s else Equiv.refl _
          relabel_uniform e with r₀
          have heq := dualModeCommit_equivocate F desc x s r₀ b
          cases b <;> simp only [e, Equiv.subRight_apply, Equiv.refl_apply, realStateOf,
            Bool.false_eq_true, ↓reduceIte] at heq ⊢
          rw [heq.1, heq.2]
        | active _ ph =>
          exact honestStep_noop_active hp fun _ => by
            cases hop : ph.opened <;>
              simp only [realStateOf, hop, fixedCRSStepWithPMF, hi, Bool.false_eq_true, ↓reduceIte]
      | openCom =>
        simp only [ValComState.stepInput, ValComState.applyOpen, ↓reduceIte]
        cases fSt with
        | idle =>
          exact honestStep_noop_idle hp (by simp only [fixedCRSStepWithPMF, hi, ↓reduceIte])
        | active b ph =>
          have hinv' : HonestInv F desc x s C stS (.active b { ph with opened := true }) :=
            { hp with
              hsimCommit := by
                cases h : stS.simCommit with
                | none => trivial
                | some _ =>
                  have hs₀ := h ▸ hp.hsimCommit; exact ⟨hs₀.1, hs₀.2.1, fun hc => by cases hc⟩
              hrec := ⟨fun h => ⟨rfl, (hp.hrec.1 h).2⟩, hp.hrec.2.1, hp.hrec.2.2⟩ }
          refine honestStep_pure hinv' ?_
          cases hsc : stS.simCommit <;> cases hop : ph.opened <;>
            simp only [honestRelate, hsc, realStateOf, fixedCRSStepWithPMF, hi, hop,
              Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, Function.comp_def,
              ← PMF.bind_pure_comp, PMF.bind_bind]
      | query =>
        simp only [ValComState.stepInput, ↓reduceIte]
        exact honestStep_noop hp fun st _ => by
          cases st.1 <;> simp only [fixedCRSStepWithPMF, hi, ↓reduceIte]
    · cases inp with
      | query =>
        cases fSt with
        | idle =>
          simp only [ValComState.stepInput, ValComState.receiverView, hi0, ↓reduceIte]
          exact honestStep_noop_idle hp (by simp only [fixedCRSStepWithPMF, hi, hi0, ↓reduceIte])
        | active _ ph =>
          cases hOD : ph.openDelivered <;> cases hRD : ph.recDelivered <;> (
            simp only [ValComState.stepInput, ValComState.receiverView, hi0, hOD, hRD,
              Bool.false_eq_true, ↓reduceIte]
            exact honestStep_noop_active hp fun _ => by
              simp only [realStateOf, fixedCRSStepWithPMF, hi, hi0, hOD, hRD,
                Bool.false_eq_true, ↓reduceIte])
      | commit _ | openCom =>
        simp only [ValComState.stepInput, hi0, ↓reduceIte]
        exact honestStep_noop hp fun _ _ => by simp only [fixedCRSStepWithPMF, hi, hi0, ↓reduceIte]

private theorem eval_H4_step_readCommit (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (x s : ZMod (F.order desc)) (stS : CRSSimState) (fSt : CommitmentState)
    (hp : HonestInv F desc x s C stS fSt) :
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    let q := Sum.inr (Sum.inr (Sum.inl PlainNetQ.readCommit))
    let f₁ := idealSimStepWithPMF F desc C uQ q (stS, fSt)
    let f₂ := fixedCRSStepWithPMF F desc (crsOfExponents F desc x s (x * s)) C uQ q
    (∀ a' s', (a', s') ∈ f₁.support → HonestInv F desc x s C s'.1 s'.2) ∧
      f₁.bind (fun (p₁, p₂) => (honestRelate F desc x s p₂).map (p₁, ·)) =
        (honestRelate F desc x s (stS, fSt)).bind f₂ := by
  dsimp only [idealSimStepWithPMF]; rw [hp.sanitize_eq]
  cases hsc : stS.simCommit with
  | some sc =>
    have hscInfo := hp.hsimCommit; rw [hsc] at hscInfo
    obtain ⟨hr₀, hwc, hneIdle⟩ := hscInfo
    cases fSt with
    | idle => exact absurd rfl hneIdle
    | active _ ph =>
      rw [hp.sanitize_eq]; refine honestStep_pure hp ?_
      have hlen := hwc ▸ length_dualModeCommit_le F desc x s (x * s) false sc.rand
      cases hop : ph.opened <;> simp only [honestRelate, hsc, realStateOf, fixedCRSStepWithPMF,
        hop, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.pure_map,
        ZMod.val_natCast_of_lt hr₀, ← hwc, clampWord_of_le hlen.1, clampWord_of_le hlen.2]
  | none =>
    cases fSt with
    | idle => rw [hp.sanitize_eq]; exact honestStep_noop_idle hp rfl
    | active _ ph =>
      dsimp only
      refine honestStep_lazyDraw hp hsc (fun r₀ => Sum.inr (Sum.inl (PlainNetR.commitMsg
        (some (simCommitPair F desc stS.x r₀))))) fun r₀ => ?_
      have hpair : simCommitPair F desc stS.x r₀ =
          dualModeCommit F desc (crsOfExponents F desc x s (x * s)) false r₀.val := by
        rw [hp.hx]; exact simCommitPair_eq_dualModeCommit_false F desc x s r₀
      have hlen := length_dualModeCommit_le F desc x s (x * s) false r₀.val
      cases hop : ph.opened <;> simp only [realStateOf, fixedCRSStepWithPMF, hop,
        Bool.false_eq_true, ↓reduceIte, hpair, clampWord_of_le hlen.1, clampWord_of_le hlen.2]

private theorem eval_H4_step_readOpen (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (x s : ZMod (F.order desc)) (stS : CRSSimState) (fSt : CommitmentState)
    (hp : HonestInv F desc x s C stS fSt) :
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    let q := Sum.inr (Sum.inr (Sum.inl PlainNetQ.readOpen))
    let f₁ := idealSimStepWithPMF F desc C uQ q (stS, fSt)
    let f₂ := fixedCRSStepWithPMF F desc (crsOfExponents F desc x s (x * s)) C uQ q
    (∀ a' s', (a', s') ∈ f₁.support → HonestInv F desc x s C s'.1 s'.2) ∧
      f₁.bind (fun (p₁, p₂) => (honestRelate F desc x s p₂).map (p₁, ·)) =
        (honestRelate F desc x s (stS, fSt)).bind f₂ := by
  dsimp only [idealSimStepWithPMF]; rw [hp.sanitize_eq]
  cases fSt with
  | idle => rw [hp.sanitize_eq]; exact honestStep_noop_idle hp rfl
  | active b ph =>
    cases hop : ph.opened with
    | false =>
      simp only [hop, Bool.false_eq_true, ↓reduceIte]; rw [hp.sanitize_eq]
      exact honestStep_noop_active hp fun _ => by
        simp only [realStateOf, fixedCRSStepWithPMF, hop, Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [hop, ↓reduceIte]
      cases hsc : stS.simCommit with
      | some sc =>
        have hscInfo := hp.hsimCommit; rw [hsc] at hscInfo
        rw [hp.sanitize_eq]; refine honestStep_pure hp ?_
        simp only [honestRelate, hsc, realStateOf, fixedCRSStepWithPMF, hop, ↓reduceIte,
          PMF.pure_bind, PMF.pure_map, ZMod.val_natCast_of_lt hscInfo.1, hp.hs,
          rOpen_mod_eq hscInfo.1 b]
      | none =>
        dsimp only
        refine honestStep_lazyDraw hp hsc (fun r₀ => Sum.inr (Sum.inl (PlainNetR.openMsg (some
          ({ bit := b,
             rand := if b then (r₀.val + F.order desc - stS.s) % F.order desc else r₀.val } :
            CRSOpenMsg))))) fun r₀ => by
            simp only [realStateOf, fixedCRSStepWithPMF, hop, ↓reduceIte, hp.hs,
              rOpen_mod_eq r₀.val_lt b]

private theorem fixedCRSStep_deliverCommit_realState (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (x s r₀ : ZMod (F.order desc)) (b : Bool) (ph : CommitmentPhase)
    (hOD : ph.openDelivered = false) (hRD : ph.recDelivered = false) (c : CRSCommitMsg) :
    fixedCRSStepWithPMF F desc (crsOfExponents F desc x s (x * s)) C
        (PMF.uniformOfFintype (ZMod (F.order desc)))
        (.inr (.inr (.inl (.deliverCommit c)))) (realStateOf F desc x s b ph r₀) =
      PMF.pure (.inr (.inl .ack),
        realStateOf F desc x s b
          (if c = dualModeCommit F desc (crsOfExponents F desc x s (x * s)) false r₀.val
           then { ph with recDelivered := true } else ph) r₀) := by
  by_cases hcc : c = dualModeCommit F desc (crsOfExponents F desc x s (x * s)) false r₀.val <;>
    cases hop : ph.opened <;>
    simp only [realStateOf, fixedCRSStepWithPMF, h1, h0, hOD, hRD, hop, hcc,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem eval_H4_step_deliverCommit (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (x s : ZMod (F.order desc)) (c : CRSCommitMsg)
    (stS : CRSSimState) (fSt : CommitmentState) (hp : HonestInv F desc x s C stS fSt) :
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    let q := Sum.inr (Sum.inr (Sum.inl (PlainNetQ.deliverCommit c)))
    let f₁ := idealSimStepWithPMF F desc C uQ q (stS, fSt)
    let f₂ := fixedCRSStepWithPMF F desc (crsOfExponents F desc x s (x * s)) C uQ q
    (∀ a' s', (a', s') ∈ f₁.support → HonestInv F desc x s C s'.1 s'.2) ∧
      f₁.bind (fun (p₁, p₂) => (honestRelate F desc x s p₂).map (p₁, ·)) =
        (honestRelate F desc x s (stS, fSt)).bind f₂ := by
  dsimp only [idealSimStepWithPMF]; rw [hp.sanitize_eq]; simp only [h1, ↓reduceIte]
  cases hrec : stS.recState with
  | committed _ | opened =>
    rw [hp.sanitize_eq]
    cases fSt with
    | idle => exact CRSSimRec.noConfusion (hrec ▸ hp.hrec)
    | active _ _ =>
      have hph := hp.phase_of_recState; rw [hrec] at hph
      exact honestStep_noop_active hp fun _ => by
        simp only [realStateOf, fixedCRSStepWithPMF, h1, hph, Bool.false_eq_true, ↓reduceIte]
  | waiting =>
    cases hsc : stS.simCommit with
    | some sc =>
      have hscInfo := hp.hsimCommit; rw [hsc] at hscInfo
      obtain ⟨hr₀, hwc, hneIdle⟩ := hscInfo
      cases fSt with
      | idle => exact absurd rfl hneIdle
      | active b ph =>
        have hph := hp.phase_of_recState; rw [hrec] at hph
        have hstep := fixedCRSStep_deliverCommit_realState F desc h0 h1 x s
          (sc.rand : ZMod (F.order desc)) b ph hph.1 hph.2 c
        rw [ZMod.val_natCast_of_lt hr₀, ← hwc] at hstep
        by_cases hcc : c = sc.msg
        · have hinv' := hp.withRecDelivered h1 hrec hsc
          have hsan' := hinv'.sanitize_eq; rw [hsc] at hsan'
          simp only [hcc, ↓reduceIte, ValComState.applyDeliverCommit]; rw [hsan']
          refine honestStep_pure (by simpa only [hsc] using hinv') ?_
          simp only [honestRelate, hsc, PMF.pure_bind, hstep, hcc, ↓reduceIte, PMF.pure_map]
        · simp only [hcc, ↓reduceIte]; rw [hp.sanitize_eq]; refine honestStep_pure hp ?_
          simp only [honestRelate, hsc, PMF.pure_bind, hstep, hcc, ↓reduceIte, PMF.pure_map]
    | none =>
      cases fSt with
      | idle =>
        rw [hp.sanitize_eq]
        exact honestStep_noop_idle hp (by
          simp only [fixedCRSStepWithPMF, h1, h0, Bool.false_eq_true, ↓reduceIte])
      | active b ph =>
        have hph := hp.phase_of_recState; rw [hrec] at hph
        have hinvYes := fun r₀ => (hp.withSimCommit r₀).withRecDelivered h1 hrec rfl
        refine ⟨fun _ _ hm => ?_, ?_⟩
        · rw [PMF.mem_support_map_iff] at hm; obtain ⟨r₀, _, heq⟩ := hm
          by_cases hcc : c = simCommitPair F desc stS.x r₀ <;>
            (simp only [hcc, ↓reduceIte] at heq; cases heq; dsimp only)
          · rw [(hinvYes r₀).sanitize_eq]; exact hinvYes r₀
          · have hsanNo := (hp.withSimCommit r₀).sanitize_eq; rw [hrec] at hsanNo
            rw [hsanNo]; simpa only [hrec] using hp.withSimCommit r₀
        · simp only [honestRelate, hsc, PMF.bind_map, Function.comp_def]
          refine congrArg _ (funext fun r₀ => ?_)
          have hpair : simCommitPair F desc stS.x r₀ =
              dualModeCommit F desc (crsOfExponents F desc x s (x * s)) false r₀.val := by
            rw [hp.hx]; exact simCommitPair_eq_dualModeCommit_false F desc x s r₀
          rw [fixedCRSStep_deliverCommit_realState F desc h0 h1 x s r₀ b ph hph.1 hph.2 c, ← hpair]
          by_cases hcc : c = simCommitPair F desc stS.x r₀ <;> simp only [hcc, ↓reduceIte]
          · rw [(hinvYes r₀).sanitize_eq]
            simp only [PMF.pure_map, ZMod.natCast_zmod_val]
          · have hsanNo := (hp.withSimCommit r₀).sanitize_eq; rw [hrec] at hsanNo
            rw [hsanNo]; simp only [PMF.pure_map, ZMod.natCast_zmod_val]

private theorem eval_H4_step_deliverOpen (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (x s : ZMod (F.order desc)) (o : CRSOpenMsg)
    (stS : CRSSimState) (fSt : CommitmentState) (hp : HonestInv F desc x s C stS fSt) :
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    let q := Sum.inr (Sum.inr (Sum.inl (PlainNetQ.deliverOpen o)))
    let f₁ := idealSimStepWithPMF F desc C uQ q (stS, fSt)
    let f₂ := fixedCRSStepWithPMF F desc (crsOfExponents F desc x s (x * s)) C uQ q
    (∀ a' s', (a', s') ∈ f₁.support → HonestInv F desc x s C s'.1 s'.2) ∧
      f₁.bind (fun (p₁, p₂) => (honestRelate F desc x s p₂).map (p₁, ·)) =
        (honestRelate F desc x s (stS, fSt)).bind f₂ := by
  dsimp only [idealSimStepWithPMF]; rw [hp.sanitize_eq]; simp only [h1, ↓reduceIte]
  cases hrec : stS.recState with
  | waiting | opened =>
    dsimp only; rw [← hrec, hp.sanitize_eq]
    cases fSt with
    | idle =>
      first
      | exact CRSSimRec.noConfusion (hrec ▸ hp.hrec)
      | exact honestStep_noop_idle hp (by simp only [fixedCRSStepWithPMF, h1, ↓reduceIte])
    | active _ _ =>
      have hph := hp.phase_of_recState; rw [hrec] at hph
      exact honestStep_noop_active hp fun _ => by
        simp only [realStateOf, fixedCRSStepWithPMF, h1, hph, Bool.false_eq_true, ↓reduceIte]
  | committed _ =>
    cases fSt with
    | idle => exact CRSSimRec.noConfusion (hrec ▸ hp.hrec)
    | active b ph =>
      have hph := hp.phase_of_recState; rw [hrec] at hph
      have hscSome : stS.simCommit.isSome := (hp.hrec.2.1 hph.2).1
      cases hsc : stS.simCommit with
      | none => rw [hsc] at hscSome; exact absurd hscSome (by decide)
      | some sc =>
        have hscInfo := hp.hsimCommit; rw [hsc] at hscInfo
        obtain ⟨hr₀, hwc, _⟩ := hscInfo
        cases hop : ph.opened with
        | false =>
          simp only [hop, Bool.false_eq_true, ↓reduceIte]; rw [← hrec, ← hsc, hp.sanitize_eq]
          refine honestStep_pure hp ?_
          simp only [honestRelate, hsc, realStateOf, fixedCRSStepWithPMF, h1, h0, hph.1, hph.2,
            hop, Bool.false_eq_true, ↓reduceIte, Bool.false_and, PMF.pure_bind, PMF.pure_map]
        | true =>
          simp only [hop, hp.hs, ↓reduceIte]
          let rOpen := if b then (sc.rand + F.order desc - s.val) % F.order desc else sc.rand
          by_cases hoo : o = { bit := b, rand := rOpen }
          · have hinv' : HonestInv F desc x s C { stS with recState := .opened }
                (.active b { ph with openDelivered := true }) :=
              { hp with
                hsimCommit := by rw [hsc]; exact ⟨hr₀, hwc, fun hc => by cases hc⟩
                hrec := ⟨fun _ => ⟨hop, hph.2⟩, fun _ => ⟨by rw [hsc]; rfl, h1⟩,
                  by simp only [↓reduceIte]⟩ }
            have hsan' := hinv'.sanitize_eq; rw [hsc] at hsan'
            simp only [hoo, rOpen, hph.2, ↓reduceIte]; rw [← hp.hs, hsan']
            refine honestStep_pure (by simpa only [hsc, hop, hph.2] using hinv') ?_
            have hver := dualModeVerify_equivocate F desc x s b hr₀
            simp only [honestRelate, hsc, realStateOf, fixedCRSStepWithPMF, h1, h0, hph.1, hph.2,
              hop, hoo, rOpen, clampCRS_crsOfExponents, ZMod.val_natCast_of_lt hr₀,
              Bool.false_eq_true, decide_true, Bool.true_and, hver, ↓reduceIte,
              PMF.pure_bind, PMF.pure_map]
          · simp only [hoo, rOpen, ↓reduceIte]; rw [← hrec, ← hsc, ← hp.hs, hp.sanitize_eq]
            refine honestStep_pure hp ?_
            simp only [honestRelate, hsc, realStateOf, fixedCRSStepWithPMF, h1, h0, hph.1, hph.2,
              hop, ZMod.val_natCast_of_lt hr₀, rOpen, hoo, decide_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.pure_map]

private theorem eval_H4_eq_H3 (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (x s : ZMod (F.order desc))
    (prog : ProbOracleComp CRSExecSpec Bool) :
    (ProbOracleComp.runWith
        (idealSimStepWithPMF F desc C (PMF.uniformOfFintype (ZMod (F.order desc))))
        prog (simInitHonest F desc x s, (ValComState.idle : CommitmentState))).map Prod.fst =
      (ProbOracleComp.runWith
        (fixedCRSStepWithPMF F desc (crsOfExponents F desc x s (x * s)) C
          (PMF.uniformOfFintype (ZMod (F.order desc))))
        prog ((.idle, .waiting) :
          CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)).map Prod.fst := by
  let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
  let f₁ := idealSimStepWithPMF F desc C uQ
  let f₂ := fixedCRSStepWithPMF F desc (crsOfExponents F desc x s (x * s)) C uQ
  have hinit : HonestInv F desc x s C (simInitHonest F desc x s) .idle :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl⟩
  suffices hstep : ∀ q p, HonestInv F desc x s C p.1 p.2 →
      (∀ a' s', (a', s') ∈ (f₁ q p).support → HonestInv F desc x s C s'.1 s'.2) ∧
      (f₁ q p).bind (fun (p₁, p₂) => (honestRelate F desc x s p₂).map (p₁, ·)) =
        (honestRelate F desc x s p).bind (f₂ q) by
    have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant f₁ f₂
      (honestRelate F desc x s)
      (fun p => HonestInv F desc x s C p.1 p.2)
      (fun q p hp => (hstep q p hp).1) (fun q p hp => (hstep q p hp).2)
      prog (simInitHonest F desc x s, .idle) hinit
    rw [hsim]; simp only [honestRelate, PMF.pure_bind]; rfl
  intro q ⟨stS, fSt⟩ hp
  dsimp only at hp
  rcases q with ⟨i, inp⟩ | ⟨_ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · exact eval_H4_step_party F desc x s i inp stS fSt hp
  · dsimp only [f₁, idealSimStepWithPMF]; rw [hp.sanitize_eq, hp.sanitize_eq]
    exact honestStep_noop hp fun _ _ => rfl
  · cases nq with
    | readCommit => exact eval_H4_step_readCommit F desc x s stS fSt hp
    | readOpen => exact eval_H4_step_readOpen F desc x s stS fSt hp
    | deliverCommit c =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · dsimp only [f₁, idealSimStepWithPMF]; rw [hp.sanitize_eq]; simp only [h1, ↓reduceIte]
        rw [hp.sanitize_eq]
        exact honestStep_noop hp fun _ _ => by simp only [f₂, fixedCRSStepWithPMF, h1, ↓reduceIte]
      · exact eval_H4_step_deliverCommit F desc h0 h1 x s c stS fSt hp
    | deliverOpen o =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · dsimp only [f₁, idealSimStepWithPMF]; rw [hp.sanitize_eq]; simp only [h1, ↓reduceIte]
        rw [hp.sanitize_eq]
        exact honestStep_noop hp fun _ _ => by simp only [f₂, fixedCRSStepWithPMF, h1, ↓reduceIte]
      · exact eval_H4_step_deliverOpen F desc h0 h1 x s o stS fSt hp
  · dsimp only [f₁, idealSimStepWithPMF]; rw [hp.sanitize_eq]
    by_cases hi : i ∈ C <;> (
      simp only [hi, ↓reduceIte]; rw [hp.sanitize_eq]
      exact honestStep_noop hp fun _ _ => by
        simp only [f₂, fixedCRSStepWithPMF, hi, ↓reduceIte, clampCRS_crsOfExponents,
          hp.hwh, hp.hwu, hp.hwv])
  · dsimp only [f₁, idealSimStepWithPMF]; rw [hp.sanitize_eq, hp.sanitize_eq]
    exact honestStep_noop hp fun _ _ => by
      simp only [f₂, fixedCRSStepWithPMF, clampCRS_crsOfExponents, hp.hwh, hp.hwu, hp.hwv]

/-! ### Exponent-pulling and single-draw sampling hops (Hops 1, 3, 5, 6) -/

private theorem eval_exec_crsCommit_real_bind_draw (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    ((draw κ).eval.bind fun z =>
      (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval) =
    (F.sampleExp κ (d κ)).eval.bind fun x =>
      (F.sampleExp κ (d κ)).eval.bind fun s =>
        (F.sampleExp κ (d κ)).eval.bind fun t =>
          (draw κ).eval.bind fun z =>
            ((fixedCRSMachine F (d κ) (crsOfExponents F (d κ) x s t) κ C).run (Z κ z)).eval := by
  have hstep : ∀ z, (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            ((fixedCRSMachine F (d κ) (crsOfExponents F (d κ) x s t) κ C).run (Z κ z)).eval :=
    fun z => by
      rw [exec_dummyAdversary]
      exact eval_exec_crsCommitProtocol_eq_bind_exponents F d κ C (Z κ z)
  simp only [hstep]
  peel_binds x s t z; rfl

private theorem eval_exec_crsCommit_ideal_honest_bind_draw (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    ((draw κ).eval.bind fun z => (exec fcom.toProtocol (crsCommitSim F d) C Z κ z).eval) =
    (F.sampleExp κ (d κ)).eval.bind fun x =>
      (F.sampleExp κ (d κ)).eval.bind fun s =>
        (draw κ).eval.bind fun z =>
          (ProbOracleComp.runWith
            (fun q st => Machine.closeEval
              (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
            (Z κ z) (simInitHonest F (d κ) x s, (ValComState.idle : CommitmentState))).map
            Prod.fst := by
  have hstep : ∀ z, (exec fcom.toProtocol (crsCommitSim F d) C Z κ z).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (ProbOracleComp.runWith
            (fun q st => Machine.closeEval
              (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
            (Z κ z) (simInitHonest F (d κ) x s, (ValComState.idle : CommitmentState))).map
            Prod.fst := fun z => by
    rw [exec, SSP.eval_run_eq_runWith]
    refine (congrArg (fun μ : PMF (CRSSimState × CommitmentState) =>
      μ.bind fun st => (ProbOracleComp.runWith
        (fun q st' => Machine.closeEval
          (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st'))
        (Z κ z) st).map Prod.fst) (execIdeal_init_honest F d κ h0)).trans ?_
    simp only [PMF.bind_bind, PMF.pure_bind]; rfl
  simp only [hstep]
  peel_binds x s z; rfl

private theorem advantage_fixedCRS_sampleExp_uniform_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp CRSExecSpec Bool) :
    Game.advantage
      ((fixedCRSMachine F desc crs κ C).run prog).eval
      ((ProbOracleComp.runWith
        (fixedCRSStepWithPMF F desc crs C (PMF.uniformOfFintype (ZMod (F.order desc))))
        prog ((.idle, .waiting) :
          CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)).map Prod.fst) ≤
      1 / (2 : ℝ≥0) ^ κ := by
  let sExp := (F.sampleExp κ desc).eval
  let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
  have hfun : (fun (q : CRSExecQ)
        (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) =>
        Machine.closeEval (((fixedCRSMachine F desc crs κ C).handle q).run st)) =
      fixedCRSStepWithPMF F desc crs C (sExp.map (Nat.cast : ℕ → ZMod (F.order desc))) :=
    funext fun q => funext fun st => closeEval_fixedCRSMachine_eq_stepWithPMF F desc crs κ C q st
  have hL : ((fixedCRSMachine F desc crs κ C).run prog).eval =
      sExp.bind fun r =>
        (ProbOracleComp.runWith
          (fixedCRSStepWithPMF F desc crs C (PMF.pure (r : ZMod (F.order desc))))
          prog ((.idle, .waiting) :
            CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)).map Prod.fst := by
    rw [SSP.eval_run_eq_runWith_of_pure_init _ (.idle, .waiting) (ProbComp.eval_pure _)]
    refine (congrArg (fun f => (ProbOracleComp.runWith f prog ((.idle, .waiting) :
      CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)).map Prod.fst) hfun).trans ?_
    rw [runWith_fixedCRSStepWithPMF_eq_bind, PMF.bind_map]; rfl
  rw [hL, runWith_fixedCRSStepWithPMF_eq_bind F desc crs C uQ prog]
  exact F.advantage_bind_sampleExp_le κ desc fun r =>
    (ProbOracleComp.runWith (fixedCRSStepWithPMF F desc crs C (PMF.pure r))
      prog ((.idle, .waiting) :
        CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)).map Prod.fst

private theorem advantage_idealSim_uniform_sampleExp_le (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (x s : ZMod (F.order (d κ))) (prog : ProbOracleComp CRSExecSpec Bool) :
    Game.advantage
      ((ProbOracleComp.runWith
        (idealSimStepWithPMF F (d κ) C (PMF.uniformOfFintype (ZMod (F.order (d κ)))))
        prog (simInitHonest F (d κ) x s, (ValComState.idle : CommitmentState))).map Prod.fst)
      ((ProbOracleComp.runWith
        (fun q st => Machine.closeEval
          (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
        prog (simInitHonest F (d κ) x s, (ValComState.idle : CommitmentState))).map Prod.fst) ≤
      1 / (2 : ℝ≥0) ^ κ := by
  let sExp := (F.sampleExp κ (d κ)).eval
  let uQ := PMF.uniformOfFintype (ZMod (F.order (d κ)))
  have hsan0 : (sanitizeSimState (F.elemLenBound (d κ)) (F.order (d κ))
      (simInitHonest F (d κ) x s)).simCommit = none := by
    simp only [sanitizeSimState, simInitHonest, Option.map_none]
  have hfun : (fun (q : CRSExecQ) (st : CRSSimState × CommitmentState) =>
        Machine.closeEval
          (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st)) =
      idealSimStepWithPMF F (d κ) C (sExp.map (Nat.cast : ℕ → ZMod (F.order (d κ)))) :=
    funext fun q => funext fun st => closeEval_execIdeal_eq_idealSimStepWithPMF F d κ h0 q st
  have hR : (ProbOracleComp.runWith
        (fun q st => Machine.closeEval
          (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
        prog (simInitHonest F (d κ) x s, (ValComState.idle : CommitmentState))).map Prod.fst =
      sExp.bind fun r₀ =>
        (ProbOracleComp.runWith
          (idealSimStepWithPMF F (d κ) C (PMF.pure (r₀ : ZMod (F.order (d κ)))))
          prog (simInitHonest F (d κ) x s, (ValComState.idle : CommitmentState))).map Prod.fst := by
    refine (congrArg (fun f => (ProbOracleComp.runWith f prog
      (simInitHonest F (d κ) x s, (ValComState.idle : CommitmentState))).map Prod.fst)
      hfun).trans ?_
    rw [runWith_idealSimStepWithPMF_eq_bind F (d κ) C _ _ .idle hsan0 prog, PMF.bind_map]; rfl
  rw [runWith_idealSimStepWithPMF_eq_bind F (d κ) C uQ _ .idle hsan0 prog, hR, Game.advantage_comm]
  exact F.advantage_bind_sampleExp_le κ (d κ) fun r₀ =>
    (ProbOracleComp.runWith (idealSimStepWithPMF F (d κ) C (PMF.pure r₀))
      prog (simInitHonest F (d κ) x s, (ValComState.idle : CommitmentState))).map Prod.fst

/-! ### Main 6-hop DDH advantage bound (`0 ∉ C`) and unified 4-case corollary -/

/-- Concrete static-corruption DDH advantage reduction for `crsCommitProtocol` against `fcom` with
simulator `crsCommitSim` whenever committer `0` is honest (`0 ∉ C`, covering both `C = ∅` and
`C = {1}`), in the single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid port model (#8377) with
approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`). Under any auxiliary-input
sampler `draw`, the distinguishing advantage is at most the DDH advantage of `fixedCRSRun F C Z
draw` plus `7 / 2 ^ κ`. This is a concrete inequality on arbitrary `Z` and `draw` with no
efficiency premise; `isPPT_fixedCRSRun` certifies `fixedCRSRun`, and
`crsCommit_emulatesOn_admissible_of_ddh` derives `UC.Computational.EmulatesOn` from the bound, in
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize` (#5293, #8377). -/
theorem advantage_crsCommit_honestCommitter_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
        ((draw κ).eval.bind fun z =>
          (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
        ((draw κ).eval.bind fun z =>
          (exec fcom.toProtocol (crsCommitSim F d) C Z κ z).eval) ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n)) (fixedCRSRun F C Z draw) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n)) (fixedCRSRun F C Z draw) κ) +
      7 / (2 : ℝ≥0) ^ κ := by
  let desc := d κ; let uQ : PMF (ZMod (F.order desc)) := PMF.uniformOfFintype _
  let runFixed (crs : CRSTriple) (z : List Bool) : PMF Bool :=
    ((fixedCRSMachine F desc crs κ C).run (Z κ z)).eval
  let gReal : Game := (draw κ).eval.bind fun z =>
    (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval
  let gH1 : Game := uQ.bind fun x => uQ.bind fun s => uQ.bind fun t =>
    (draw κ).eval.bind fun z => runFixed (crsOfExponents F desc x s t) z
  let gH2 : Game := uQ.bind fun x => uQ.bind fun s =>
    (draw κ).eval.bind fun z => runFixed (crsOfExponents F desc x s (x * s)) z
  let gH3 : Game := uQ.bind fun x => uQ.bind fun s => (draw κ).eval.bind fun z =>
    (ProbOracleComp.runWith (fixedCRSStepWithPMF F desc (crsOfExponents F desc x s (x * s)) C uQ)
      (Z κ z) ((.idle, .waiting) :
        CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)).map Prod.fst
  let gH4 : Game := uQ.bind fun x => uQ.bind fun s => (draw κ).eval.bind fun z =>
    (ProbOracleComp.runWith (idealSimStepWithPMF F desc C uQ)
      (Z κ z) (simInitHonest F desc x s, (ValComState.idle : CommitmentState))).map Prod.fst
  let gH5 : Game := uQ.bind fun x => uQ.bind fun s => (draw κ).eval.bind fun z =>
    (ProbOracleComp.runWith (fun q st => Machine.closeEval
        (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
      (Z κ z) (simInitHonest F desc x s, (ValComState.idle : CommitmentState))).map Prod.fst
  let gIdeal : Game :=
    (draw κ).eval.bind fun z => (exec fcom.toProtocol (crsCommitSim F d) C Z κ z).eval
  have hH1_ddh : F.ddhRandomGame (fun n => PMF.pure (d n)) (fixedCRSRun F C Z draw) κ = gH1 := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame_eq,
      Game.withSetup_pure, eval_ddhRandomExperiment,
      fixedCRSRun, ProbComp.eval_bind, gH1, runFixed, crsOfExponents, uQ, desc]
  have hH2_ddh : F.ddhRealGame (fun n => PMF.pure (d n)) (fixedCRSRun F C Z draw) κ = gH2 := by
    simp only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup_pure, eval_ddhRealExperiment,
      fixedCRSRun, ProbComp.eval_bind, gH2, runFixed, crsOfExponents, uQ, desc]
  have hop1 : Game.advantage gReal gH1 ≤ 3 / (2 : ℝ≥0) ^ κ := by
    rw [show gReal = _ from eval_exec_crsCommit_real_bind_draw F d C Z draw κ]
    exact F.advantage_bind_sampleExp_triple_le κ desc fun x s t =>
      (draw κ).eval.bind fun z => runFixed (crsOfExponents F desc x s t) z
  have hop6 : Game.advantage gH5 gIdeal ≤ 2 / (2 : ℝ≥0) ^ κ := by
    rw [show gIdeal = _ from eval_exec_crsCommit_ideal_honest_bind_draw F d h0 Z draw κ,
      Game.advantage_comm]
    exact F.advantage_bind_sampleExp_pair_le κ desc fun x s =>
      (draw κ).eval.bind fun z =>
        (ProbOracleComp.runWith (fun q st => Machine.closeEval
            (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
          (Z κ z) (simInitHonest F desc x s, (ValComState.idle : CommitmentState))).map Prod.fst
  rw [hH1_ddh, hH2_ddh]
  game_trans [gH1, gH2, gH3, gH4, gH5] using [hop1, le_rfl,
    by dsimp only [gH2, gH3, runFixed]; peel_binds x s z
       exact advantage_fixedCRS_sampleExp_uniform_le F desc _ κ C (Z κ z),
    by dsimp only [gH3, gH4]; peel_binds x s z
       exact (eval_H4_eq_H3 F desc h0 x s (Z κ z)).symm,
    by dsimp only [gH4, gH5]; peel_binds x s z
       exact advantage_idealSim_uniform_sampleExp_le F d κ h0 x s (Z κ z),
    hop6]

/-- Unified concrete static-corruption distinguishing advantage reduction across all four
corruption sets `C ⊆ Fin 2` (`∅`, `{0}`, `{1}`, `{0, 1}`) under any auxiliary-input sampler `draw`,
in the single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid port model (#8377) with approximate
exponent sampling (`PrimeOrderGroupFamily.sampleExp`). For `0 ∉ C`, `fixedCRSRun` runs an arbitrary
environment, with no efficiency premise; its strict-PPT certificate `isPPT_fixedCRSRun` and the
emulation theorem `crsCommit_emulatesOn_admissible_of_ddh` (`UC.Computational.EmulatesOn`) are in
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize` (#5293, #8377). -/
theorem advantage_crsCommit_dummy_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
        ((draw κ).eval.bind fun z =>
          (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
        ((draw κ).eval.bind fun z =>
          (exec fcom.toProtocol (crsCommitSim F d) C Z κ z).eval) ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ
      else
        Game.advantage
          (F.ddhRealGame (fun n => PMF.pure (d n)) (fixedCRSRun F C Z draw) κ)
          (F.ddhRandomGame (fun n => PMF.pure (d n)) (fixedCRSRun F C Z draw) κ) +
        7 / (2 : ℝ≥0) ^ κ := by
  rcases finset_fin2_cases C with rfl | rfl | rfl | rfl
  · simp only [Finset.notMem_empty, ↓reduceIte]
    exact advantage_crsCommit_honestCommitter_le F d (by decide) Z draw κ
  · have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
    have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    simp only [h0, h1, ↓reduceIte]
    peel_binds z
    exact advantage_crsCommit_corruptCommitter_le F d h0 h1 Z κ z
  · have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    simp only [h0, ↓reduceIte]
    exact advantage_crsCommit_honestCommitter_le F d h0 Z draw κ
  · have h0 : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
    have h1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
    simp only [h0, h1, ↓reduceIte]
    peel_binds z
    rw [eval_exec_crsCommit_corruptBoth F d h0 h1 Z κ z, Game.advantage_self]

end Cslib.Crypto.Protocols.UC
