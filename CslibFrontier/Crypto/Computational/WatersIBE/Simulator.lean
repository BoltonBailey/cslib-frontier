/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.WatersIBE.Partition
public import CslibFrontier.Crypto.Computational.WatersIBE.Scheme
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# Decision BDH Simulator and Reduction Efficiency for Waters-Style IBE

This module defines the adaptive-ID Decision BDH distinguisher `watersDBDHDistinguisher` for
`watersEncodedIBE` (in the style of Waters 2005 with Bellare–Ristenpart 2009 non-aborting
partitioning), proves that it is uniform strict PPT (`isPPT_watersDBDHDistinguisher`), and proves
that in the random Decision BDH world the distinguisher's output distribution is independent of the
challenge bit (`dbdhRandomGame_watersDBDHDistinguisher_eq`). This is an internal component of the
unregistered adaptive-ID security development step in `WatersIBE.Security` (primary-source locator
verification and registration tracked in `#5293`).

## Main definitions

* `Cslib.Crypto.WatersIBE.choiceId`, `Cslib.Crypto.WatersIBE.choiceMsg₀`,
  `Cslib.Crypto.WatersIBE.choiceMsg₁`, `Cslib.Crypto.WatersIBE.choiceState`: named accessors for
  stage-1 adaptive IBE adversary outputs.
* `Cslib.Crypto.WatersIBE.WatersSimState`, `Cslib.Crypto.WatersIBE.WatersSimCaller`: simulator
  oracle state and embedded DBDH caller parameters.
* `Cslib.Crypto.WatersIBE.watersSimKeyWord`, `Cslib.Crypto.WatersIBE.watersSimKeyHandler`,
  `Cslib.Crypto.WatersIBE.watersSimBuild`, `Cslib.Crypto.WatersIBE.watersSimSetup`,
  `Cslib.Crypto.WatersIBE.watersSimChallengeCT`: deterministic and probabilistic simulator
  components.
* `Cslib.Crypto.WatersIBE.watersDBDHDistinguisher`: adaptive-ID Decision BDH distinguisher.

## Main results

* `Cslib.Crypto.WatersIBE.isPPT_watersDBDHDistinguisher`: uniform strict-PPT certificate for
  `watersDBDHDistinguisher`.
* `Cslib.Crypto.WatersIBE.dbdhRandomGame_watersDBDHDistinguisher_eq`: the random Decision BDH
  world hides the challenge bit whenever `isElemT` admits only canonical `G_T` words.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, EUROCRYPT 2005
  (unregistered step; tracked in `#5293`).
* Mihir Bellare and Thomas Ristenpart, *Simulation without the Artificial Abort: Simplified Proof
  and Improved Concrete Security for Waters' IBE Scheme*, EUROCRYPT 2009 (unregistered step;
  tracked in `#5293`).
-/

public section

namespace Cslib.Crypto.WatersIBE

open Cslib Probability Turing.MultiTapeTM Encryption
open scoped PairingGroupFamily

/-! ### Stage-1 Output Accessors and Simulator Data Structures -/

/-- Challenge identity of a stage-1 adaptive IBE adversary run output. -/
abbrev choiceId {Msg S : Type} (out : ((List Bool × Msg × Msg) × List Bool) × S) : List Bool :=
  out.1.1.1

/-- First challenge message of a stage-1 adaptive IBE adversary run output. -/
abbrev choiceMsg₀ {Msg S : Type} (out : ((List Bool × Msg × Msg) × List Bool) × S) : Msg :=
  out.1.1.2.1

/-- Second challenge message of a stage-1 adaptive IBE adversary run output. -/
abbrev choiceMsg₁ {Msg S : Type} (out : ((List Bool × Msg × Msg) × List Bool) × S) : Msg :=
  out.1.1.2.2

/-- Carried adversary state of a stage-1 adaptive IBE adversary run output. -/
abbrev choiceState {Msg S : Type} (out : ((List Bool × Msg × Msg) × List Bool) × S) : List Bool :=
  out.1.2

/-- Stateful oracle state tracking whether any key query triggered an abort and all queried
identities. -/
structure WatersSimState where
  /-- Whether a length-`ℓ n` key query evaluated `watersSimFMod = 0`. -/
  aborted : Bool
  /-- List of all queried identity words. -/
  queried : List (List Bool)
  deriving DecidableEq

private enc_structure encWatersSimState : WatersSimState where
  aborted : encBool,
  queried : (encList encBits)

/-- Embedded Decision BDH simulator parameters passed to the simulated key-extraction oracle. -/
structure WatersSimCaller (P : PairingGroupFamily) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d n`. -/
  desc : P.G₀.Desc
  /-- Encoded DBDH element `v₀ = β • g₀`. -/
  rightZeroWord : List Bool
  /-- Packed master public key word. -/
  mpk : List Bool
  /-- Partition index `kIdx < dyadicSize (ℓ n)`. -/
  kIdx : ℕ
  /-- Partition modulus `mMod = dyadicSize (M_bound n)`. -/
  mMod : ℕ
  /-- Partition head coefficient `xH < mMod`. -/
  xH : ℕ
  /-- Partition tail coefficients `xT`. -/
  xT : List ℕ
  /-- Blinding head exponent `yH`. -/
  yH : ℕ
  /-- Blinding tail exponents `yT`. -/
  yT : List ℕ
  /-- Encoded `G₀`-side Waters hash parameter list `u'_0 :: u₀`. -/
  u0Words : List (List Bool)

private enc_structure encWatersSimCaller (P : PairingGroupFamily) : WatersSimCaller P where
  secParam : encUnary,
  desc : (P.G₀.encDesc),
  rightZeroWord : encBits,
  mpk : encBits,
  kIdx : encNat,
  mMod : encNat,
  xH : encNat,
  xT : (encList encNat),
  yH : encNat,
  yT : (encList encNat),
  u0Words : (encList encBits)

/-! ### Simulator Algorithms and Decision BDH Distinguisher -/

/-- Deterministic simulated Waters key extraction step given randomness exponent `r`. -/
@[expose]
noncomputable def watersSimKeyWord (P : PairingGroupFamily) (c : WatersSimCaller P)
    (ident : List Bool) (r : ℕ) : List Bool × Bool :=
  let q := P.G₀.order c.desc
  let fMod := watersSimFMod q c.kIdx c.mMod c.xH c.xT ident
  if fMod == 0 then
    ([], true)
  else
    let invF := BinaryGcd.modInv fMod q
    let coeff2 := (q - invF % q) % q
    let jMod := (c.yH + watersSumXT c.yT ident) % q
    let coeff1 := (q - (jMod * invF) % q) % q
    let h0Word := watersHashWord P.G₀ c.desc c.u0Words ident
    let g0Word := P.G₀.encode c.desc (P.G₀.generator c.desc)
    let d1Word := P.G₀.add (c.desc, P.G₀.smul (c.desc, r, h0Word),
      P.G₀.smul (c.desc, coeff1, c.rightZeroWord))
    let d2Word := P.G₀.add (c.desc, P.G₀.smul (c.desc, r, g0Word),
      P.G₀.smul (c.desc, coeff2, c.rightZeroWord))
    (packSK d1Word d2Word, false)

/-- Stateful simulated key-extraction oracle handler for Waters IBE. -/
@[expose]
noncomputable def watersSimKeyHandler (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (c : WatersSimCaller P) (request : Unit × List Bool) (state : WatersSimState) :
    ProbComp (List Bool × WatersSimState) :=
  if request.2.length == ℓ c.secParam then do
    let r ← P.G₀.sampleExp c.secParam c.desc
    let res := watersSimKeyWord P c request.2 r
    return (res.1, ⟨state.aborted || res.2, request.2 :: state.queried⟩)
  else
    return ([], ⟨state.aborted, request.2 :: state.queried⟩)

/-- Pure assembly of `WatersSimCaller P` from DBDH public inputs and sampled partition seeds. -/
@[expose]
noncomputable def watersSimBuild (P : PairingGroupFamily) (M_bound : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) (u0Word u1Word v0Word : List Bool)
    (kIdx xH : ℕ) (xT : List ℕ) (yH : ℕ) (yT : List ℕ) : WatersSimCaller P :=
  let q := P.G₀.order desc
  let mMod := Cslib.Probability.dyadicSize (M_bound n)
  let g0Word := P.G₀.encode desc (P.G₀.generator desc)
  let g1Word := P.G₁.encode desc (P.G₁.generator desc)
  let fH := (xH + (q - (kIdx * mMod) % q)) % q
  let u0Head := P.G₀.add (desc, P.G₀.smul (desc, fH, u0Word), P.G₀.smul (desc, yH, g0Word))
  let u1Head := P.G₁.add (desc, P.G₁.smul (desc, fH, u1Word), P.G₁.smul (desc, yH, g1Word))
  let u0Tail := (xT.zip yT).map fun p =>
    P.G₀.add (desc, P.G₀.smul (desc, p.1, u0Word), P.G₀.smul (desc, p.2, g0Word))
  let u1Tail := (xT.zip yT).map fun p =>
    P.G₁.add (desc, P.G₁.smul (desc, p.1, u1Word), P.G₁.smul (desc, p.2, g1Word))
  ⟨n, desc, v0Word, packMPK u1Word v0Word (u0Head :: u0Tail) (u1Head :: u1Tail),
    kIdx, mMod, xH, xT, yH, yT, u0Head :: u0Tail⟩

/-- Stage-1 Waters simulation setup sampling `(kIdx, xH, xT, yH, yT)` from DBDH `(u₀, u₁, v₀)`. -/
@[expose]
noncomputable def watersSimSetup (P : PairingGroupFamily) (ℓ M_bound : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) (u0Word u1Word v0Word : List Bool) :
    ProbComp (WatersSimCaller P) := do
  let kIdx ← ProbComp.sampleDyadicIndex (ℓ n)
  let xH ← ProbComp.sampleDyadicIndex (M_bound n)
  let xT ← OracleComp.replicate (ℓ n) (ProbComp.sampleDyadicIndex (M_bound n))
  let yH ← P.G₀.sampleExp n desc
  let yT ← OracleComp.replicate (ℓ n) (P.G₀.sampleExp n desc)
  return watersSimBuild P M_bound n desc u0Word u1Word v0Word kIdx xH xT yH yT

/-- Deterministic Waters challenge ciphertext embedded from `w₁` (`c • g₁`) and `z` (DBDH target).
-/
@[expose]
def watersSimChallengeCT (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (w1Word zWord mWord : List Bool) (yH : ℕ) (yT : List ℕ) (ident : List Bool) : List Bool :=
  let ySum := (yH + watersSumXT yT ident) % P.G₀.order desc
  let c0 := P.GT.add (desc, mWord, zWord)
  let c2 := P.G₁.smul (desc, ySum, w1Word)
  packCT c0 w1Word c2

/-- Decision BDH distinguisher wrapping an adaptive encoded-message IBE adversary (Waters 2005;
Bellare–Ristenpart 2009 non-aborting variant). -/
@[expose]
noncomputable def watersDBDHDistinguisher (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (bit : Bool) : P.DBDHDistinguisher :=
  fun n desc u0 u1 v0 w1 z => do
    let u0Word := P.G₀.encode desc u0
    let u1Word := P.G₁.encode desc u1
    let v0Word := P.G₀.encode desc v0
    let w1Word := P.G₁.encode desc w1
    let zWord := P.GT.encode desc z
    let caller ← watersSimSetup P ℓ M_bound n desc u0Word u1Word v0Word
    let out1 ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (watersSimKeyHandler P ℓ caller))
      (adv.choose n caller.mpk)).run ⟨false, []⟩
    let ident := choiceId out1
    let m0 := choiceMsg₀ out1
    let m1 := choiceMsg₁ out1
    let state1 := choiceState out1
    let ct := watersSimChallengeCT P desc w1Word zWord (if bit then m1 else m0)
      caller.yH caller.yT ident
    let out2 ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (watersSimKeyHandler P ℓ caller))
      (adv.guess n state1 ct)).run out1.2
    let fZero := watersSimFMod (P.G₀.order desc) caller.kIdx caller.mMod caller.xH caller.xT
      ident == 0
    return !out2.2.aborted &&
      watersValidEncoded P d ℓ isElemT n caller.mpk (ident, m0) (ident, m1) &&
      !(out2.2.queried.contains ident) && fZero && out2.1

/-! ### Uniform Strict-PPT Efficiency of the Distinguisher -/

private noncomputable def watersSimKeyReply (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (c : WatersSimCaller P) (w : List Bool) : ProbComp (List Bool × Bool) :=
  if w.length == ℓ c.secParam then
    (fun r => watersSimKeyWord P c w r) <$> P.G₀.sampleExp c.secParam c.desc
  else
    pure ([], false)

private theorem watersSimKeyHandler_eq (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (c : WatersSimCaller P) (request : Unit × List Bool) (state : WatersSimState) :
    watersSimKeyHandler P ℓ c request state =
      (fun res => (res.1, ⟨state.aborted || res.2, request.2 :: state.queried⟩)) <$>
        watersSimKeyReply P ℓ c request.2 := by
  unfold watersSimKeyHandler watersSimKeyReply
  split_ifs <;> simp

private theorem computableInPolyTime_watersSimFMod :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × List ℕ × List Bool =>
        watersSimFMod p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encNat (encProd encNat (encProd encNat (encProd encNat
        (encProd (encList encNat) encBits))))) encNat := by
  realize_ppt [watersSimFMod]

private theorem computableInPolyTime_watersSimChallengeCT (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × ℕ × List ℕ × List Bool =>
        watersSimChallengeCT P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits (encProd encBits
        (encProd encNat (encProd (encList encNat) encBits)))))) encBits := by
  realize_ppt [watersSimChallengeCT]

private theorem isPPTOn_watersSimKeyReply (P : PairingGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encProd (encWatersSimCaller P) encBits) (encProd encBits encBool)
      (fun p : WatersSimCaller P × List Bool => watersSimKeyReply P ℓ p.1 p.2) := by
  have _ : ComputableInPolyTime
      (fun p : WatersSimCaller P × List Bool × ℕ => watersSimKeyWord P p.1 p.2.1 p.2.2)
      (encProd (encWatersSimCaller P) (encProd encBits encNat)) (encProd encBits encBool) := by
    have _ := computableInPolyTime_watersSimFMod
    realize_ppt [watersSimKeyWord]
  realize_ppt [watersSimKeyReply]

@[local fun_prop]
private theorem isPPTOn_run_watersSimKeyHandler (P : PairingGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {α β γ : Type}
    {encIn : γ ↪ List Bool} {encArg : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Unit β}
    (hprogram : IsOraclePPTOn encArg output program)
    {caller : γ → WatersSimCaller P} {arg : γ → α} {init : γ → WatersSimState}
    (hcaller : ComputableInPolyTime caller encIn (encWatersSimCaller P))
    (harg : ComputableInPolyTime arg encIn encArg)
    (hinit : ComputableInPolyTime init encIn encWatersSimState) :
    IsPPTOn encIn (encProd output encWatersSimState)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (watersSimKeyHandler P ℓ (caller a)))
        (program (arg a))).run (init a)) := by
  obtain ⟨cR, dR, hR⟩ := (isPPTOn_watersSimKeyReply P hℓ).length_le
  let resources (a : γ) (w : List Bool) : ℕ :=
    cR * ((encProd (encWatersSimCaller P) encBits (caller a, w)).length + 1) ^ dR + 2 * w.length + 4
  have _ := isPPTOn_watersSimKeyReply P hℓ
  have hhandler : IsPPTOn (encHandlerCall encIn encUnit encWatersSimState)
      (encProd encBits encWatersSimState)
      (fun x => watersSimKeyHandler P ℓ (caller x.1) x.2.1 x.2.2) :=
    ((by realize_ppt [encHandlerCall] :
      IsPPTOn (encHandlerCall encIn encUnit encWatersSimState)
        (encProd encBits encWatersSimState)
        fun x => (fun res => (res.1, ⟨x.2.2.aborted || res.2, x.2.1.2 :: x.2.2.queried⟩)) <$>
          watersSimKeyReply P ℓ (caller x.1) x.2.1.2).congr
      fun x => by rw [watersSimKeyHandler_eq])
  have hrun := hprogram.run_interpret_preprocess (operationEncoding := encUnit)
    (prepare := arg) (handler := fun a => watersSimKeyHandler P ℓ (caller a))
    (initial := init) (resources := resources)
    harg hhandler hinit (fun _ _ => True) (fun _ => trivial) (by realize_ppt [resources])
  refine hrun fun a req st _ res hres => ?_
  rw [watersSimKeyHandler_eq, ProbComp.eval_map, PMF.mem_support_map_iff] at hres
  rcases hres with ⟨r, hr, rfl⟩
  have hrlen := hR (caller a, req.2) r hr
  have hbool (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
  refine ⟨trivial, ?_, ?_⟩
  · dsimp only [resources]
    rw [length_encProd, encBits_apply] at hrlen
    omega
  · dsimp only [resources]
    rw [encWatersSimState_apply, encWatersSimState_apply, length_encProd, length_encProd,
      hbool, hbool, encList_cons, List.length_append, length_delimit, encBits_apply]
    dsimp only
    omega

@[local fun_prop]
private theorem isPPTOn_run_watersSimKeyHandler_choose (P : PairingGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {β γ : Type}
    {encIn : γ ↪ List Bool} {output : β ↪ List Bool}
    {program : ℕ → List Bool → FunctionOracleComp Unit β}
    (hprogram : IsOraclePPTOn (encProd encUnary encBits) output (fun p => program p.1 p.2))
    {caller : γ → WatersSimCaller P} {nFn : γ → ℕ} {mpkFn : γ → List Bool}
    {init : γ → WatersSimState}
    (hcaller : ComputableInPolyTime caller encIn (encWatersSimCaller P))
    (hn : ComputableInPolyTime nFn encIn encUnary)
    (hmpk : ComputableInPolyTime mpkFn encIn encBits)
    (hinit : ComputableInPolyTime init encIn encWatersSimState) :
    IsPPTOn encIn (encProd output encWatersSimState)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (watersSimKeyHandler P ℓ (caller a)))
        (program (nFn a) (mpkFn a))).run (init a)) :=
  isPPTOn_run_watersSimKeyHandler P hℓ hprogram hcaller (hn.prod hmpk) hinit

@[local fun_prop]
private theorem isPPTOn_run_watersSimKeyHandler_guess (P : PairingGroupFamily) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {β γ : Type}
    {encIn : γ ↪ List Bool} {output : β ↪ List Bool}
    {program : ℕ → List Bool → List Bool → FunctionOracleComp Unit β}
    (hprogram : IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) output
      (fun p => program p.1 p.2.1 p.2.2))
    {caller : γ → WatersSimCaller P} {nFn : γ → ℕ} {stFn ctFn : γ → List Bool}
    {init : γ → WatersSimState}
    (hcaller : ComputableInPolyTime caller encIn (encWatersSimCaller P))
    (hn : ComputableInPolyTime nFn encIn encUnary)
    (hst : ComputableInPolyTime stFn encIn encBits)
    (hct : ComputableInPolyTime ctFn encIn encBits)
    (hinit : ComputableInPolyTime init encIn encWatersSimState) :
    IsPPTOn encIn (encProd output encWatersSimState)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (watersSimKeyHandler P ℓ (caller a)))
        (program (nFn a) (stFn a) (ctFn a))).run (init a)) :=
  isPPTOn_run_watersSimKeyHandler P hℓ hprogram hcaller (hn.prod (hst.prod hct)) hinit

private theorem computableInPolyTime_watersSimBuild (P : PairingGroupFamily) {M_bound : ℕ → ℕ}
    (hM : ComputableInPolyTime M_bound encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool ×
          ℕ × ℕ × List ℕ × ℕ × List ℕ =>
        watersSimBuild P M_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
          p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2)
      (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits (encProd encBits
        (encProd encNat (encProd encNat (encProd (encList encNat)
          (encProd encNat (encList encNat))))))))))
      (encWatersSimCaller P) := by
  have _ : ComputableInPolyTime (fun n => Cslib.Probability.dyadicSize (M_bound n))
      encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_dyadicSize.comp hM)
  realize_ppt [watersSimBuild]

@[local fun_prop]
private theorem isPPTOn_watersSimSetup (P : PairingGroupFamily) {ℓ M_bound : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      (encWatersSimCaller P)
      (fun p => watersSimSetup P ℓ M_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have _ := computableInPolyTime_watersSimBuild P hM
  have _ : IsPPTOn encUnary encNat (fun n => ProbComp.sampleDyadicIndex (ℓ n)) :=
    ((isPPTOn_sampleDyadicIndex hℓ).map ComputableInPolyTime.unary_to_binary).congr fun n => by
      simp only [ProbComp.eval_map]; exact PMF.map_id _
  have _ : IsPPTOn encUnary encNat (fun n => ProbComp.sampleDyadicIndex (M_bound n)) :=
    ((isPPTOn_sampleDyadicIndex hM).map ComputableInPolyTime.unary_to_binary).congr fun n => by
      simp only [ProbComp.eval_map]; exact PMF.map_id _
  realize_ppt [watersSimSetup]

/-- **The adaptive Waters Decision BDH distinguisher is uniform strict PPT** whenever `d`, `ℓ`,
`M_bound`, and `isElemT` are polynomial-time and `adv` is uniform strict oracle PPT. -/
theorem isPPT_watersDBDHDistinguisher (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} {ℓ M_bound : ℕ → ℕ}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    {adv : IBEAdversaryOf (List Bool)}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hM : ComputableInPolyTime M_bound encUnary encUnary)
    (hisElem : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hadv : adv.IsPPT encBits) (bit : Bool) :
    (watersDBDHDistinguisher P d ℓ M_bound isElemT adv bit).IsPPT := by
  have _ := computableInPolyTime_watersSimFMod
  have _ := computableInPolyTime_watersSimChallengeCT P
  have _ := isPPTOn_watersSimSetup P hℓ hM
  have _ := hadv.choose.on
  have _ := hadv.guess
  realize_ppt [PairingGroupFamily.DBDHDistinguisher.IsPPT, watersDBDHDistinguisher,
    choiceId, choiceMsg₀, choiceMsg₁, choiceState]

/-! ### Random Decision BDH World Hides the Challenge Bit -/

private theorem eval_dbdhRandom_mask (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) (isElemT : P.G₀.Desc × List Bool → Bool)
    (adv : IBEAdversaryOf (List Bool)) (n : ℕ)
    (caller : WatersSimCaller P) (st1 : WatersSimState) (state1 ident m0 m1 : List Bool)
    (c : ZMod (P.G₀.order (d n))) {mWord : List Bool} (mLog : ZMod (P.G₀.order (d n)))
    (hmW : mWord = P.GT.encode (d n) (mLog • P.GT.generator (d n))) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
        fun zS : ZMod (P.G₀.order (d n)) =>
      ProbComp.eval (do
        let ct := watersSimChallengeCT P (d n)
          (P.G₁.encode (d n) (c • P.G₁.generator (d n)))
          (P.GT.encode (d n) (zS • P.GT.generator (d n)))
          mWord caller.yH caller.yT ident
        let out2 ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ caller))
          (adv.guess n state1 ct)).run st1
        let fZero := watersSimFMod (P.G₀.order (d n)) caller.kIdx caller.mMod caller.xH caller.xT
          ident == 0
        return !out2.2.aborted &&
          watersValidEncoded P d ℓ isElemT n caller.mpk (ident, m0) (ident, m1) &&
          !(out2.2.queried.contains ident) && fZero && out2.1)) =
    ((PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
        fun zS : ZMod (P.G₀.order (d n)) =>
      ProbComp.eval (do
        let ct := packCT (P.GT.encode (d n) (zS • P.GT.generator (d n)))
          (P.G₁.encode (d n) (c • P.G₁.generator (d n)))
          (P.G₁.smul (d n, (caller.yH + watersSumXT caller.yT ident) % P.G₀.order (d n),
            P.G₁.encode (d n) (c • P.G₁.generator (d n))))
        let out2 ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (watersSimKeyHandler P ℓ caller))
          (adv.guess n state1 ct)).run st1
        let fZero := watersSimFMod (P.G₀.order (d n)) caller.kIdx caller.mMod caller.xH caller.xT
          ident == 0
        return !out2.2.aborted &&
          watersValidEncoded P d ℓ isElemT n caller.mpk (ident, m0) (ident, m1) &&
          !(out2.2.queried.contains ident) && fZero && out2.1)) := by
  conv_rhs => rw [← PMF.uniformOfFintype_bind_equiv (Equiv.addLeft mLog)]
  simp only [watersSimChallengeCT, hmW, P.GT.add_encode, Equiv.coe_addLeft, add_smul]

/-- **Random Decision BDH world hides the challenge bit**: when `isElemT` admits only canonical
`G_T` words, a uniform target `z • g_T` masks both challenge messages identically. -/
theorem dbdhRandomGame_watersDBDHDistinguisher_eq (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (ℓ M_bound : ℕ → ℕ)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hisElem_sound : ∀ dn w, isElemT (dn, w) = true → ∃ m : P.GT.Carrier dn, w = P.GT.encode dn m)
    (adv : IBEAdversaryOf (List Bool)) (n : ℕ) :
    P.dbdhRandomGame (fun k => PMF.pure (d k))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv false) n =
      P.dbdhRandomGame (fun k => PMF.pure (d k))
        (watersDBDHDistinguisher P d ℓ M_bound isElemT adv true) n := by
  simp only [PairingGroupFamily.dbdhRandomGame, Game.withSetup, eval_dbdhRandomExperiment,
    PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b =>
    congrArg (PMF.bind _) (funext fun c => ?_)))
  simp only [watersDBDHDistinguisher, ProbComp.eval_bind]
  conv_lhs => rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun caller => ?_)
  conv_lhs => rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun out1 => ?_)
  rcases out1 with ⟨⟨⟨ident, m0, m1⟩, state1⟩, st1⟩
  dsimp only [choiceId, choiceMsg₀, choiceMsg₁, choiceState]
  by_cases hvalid :
      watersValidEncoded P d ℓ isElemT n caller.mpk (ident, m0) (ident, m1) = true
  · have hv' := hvalid
    simp only [watersValidEncoded, Bool.and_eq_true] at hv'
    obtain ⟨m0G, hm0⟩ := hisElem_sound (d n) m0 hv'.1.2
    obtain ⟨m1G, hm1⟩ := hisElem_sound (d n) m1 hv'.2
    obtain ⟨m0Log, rfl⟩ := P.GT.toFamily.smul_generator_surjective (d n) m0G
    obtain ⟨m1Log, rfl⟩ := P.GT.toFamily.smul_generator_surjective (d n) m1G
    simp only [Bool.false_eq_true, ↓reduceIte]
    simpa only [ProbComp.eval_bind] using
      (eval_dbdhRandom_mask P d ℓ isElemT adv n caller st1 state1 ident m0 m1 c m0Log hm0).trans
        (eval_dbdhRandom_mask P d ℓ isElemT adv n caller st1 state1 ident m0 m1 c m1Log hm1).symm
  · have hvf : watersValidEncoded P d ℓ isElemT n caller.mpk (ident, m0) (ident, m1) = false :=
      Bool.eq_false_iff.mpr hvalid
    simp only [hvf, Bool.and_false, Bool.false_and, ProbComp.eval_pure, PMF.bind_const]

end Cslib.Crypto.WatersIBE
