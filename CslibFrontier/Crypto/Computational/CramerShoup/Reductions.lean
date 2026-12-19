/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CramerShoup.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified PPT Reductions and Probabilistic Operations for Cramer–Shoup

This module constructs the uniform strict-PPT (`IsPPTOn`) operations and security reductions for the
**Multiplicative Cramer–Shoup public-key encryption scheme** ($\mathcal{E}_{\mathrm{MCS}}$,
[Boneh and Shoup, Exercise 12.27, printed pp. 521–522][BonehShoup2023], with associated data
$\mathcal{D}$ as in Section 12.7, Definition 12.7, printed pp. 501–502) over a
`PrimeOrderGroupFamily`, following the Games 0–4 reduction structure of [Boneh and Shoup,
Section 12.5.3, Theorem 12.9, printed pp. 488–493][BonehShoup2023]:

1. **Approximate exponent sampling via `sampleModNat`**: `sampleExp`,
   `sampleCramerShoupPair`, `sampleCramerShoupTripleExponents`, and `sampleCramerShoupSK`, together
   with their `IsPPTOn` certificates and `Game.advantage` bounds (`1 / 2 ^ n` per exponent draw)
   relative to exact uniform sampling on `ZMod (F.order d)`.
2. **Phase 1/2 and collision-tracking decryption oracle handlers**: `cramerShoupPhase1Oracle`,
   `cramerShoupPhase2Reply`, `cramerShoupPhase2Oracle`, and `cramerShoupCollisionPhase2Oracle`.
3. **Certified strict-PPT DDH distinguishers (`Game 1 → Game 2`, eq. (12.22), printed p. 492)**:
   `cramerShoupMsgToDDHDistinguisher`, `cramerShoupADToDDHDistinguisher`, and
   `cramerShoupToDDHDistinguisher`, with `DDHDistinguisher.IsPPT` certificates
   `isPPT_cramerShoupMsgToDDHDistinguisher`, `isPPT_cramerShoupADToDDHDistinguisher`, and
   `isPPT_cramerShoupToDDHDistinguisher`.
4. **Certified strict-PPT CRHF collision finders (`Game 3 → Game 4`, eqs. (12.24)–(12.25), printed
   p. 492)**: `cramerShoupMsgToCollisionFinder`, `cramerShoupADToCollisionFinder`, and
   `cramerShoupToCollisionFinder`, with `IsPPTOn` certificates
   `isPPTOn_cramerShoupMsgToCollisionFinder`, `isPPTOn_cramerShoupADToCollisionFinder`, and
   `isPPTOn_cramerShoupToCollisionFinder`.
5. **Certified strict-PPT `Encryption.cca2ADGameOn` and `Encryption.cca2GameOn` operations with a
   keyed hash**: `cramerShoupValid`, `cramerShoupKeyGenProb`, `cramerShoupADEncryptProb`,
   `cramerShoupEncryptProb`, `cramerShoupADDecryptOpt`, and `cramerShoupDecryptOpt`, together with
   their `ComputableInPolyTime` and `IsPPTOn` certificates. Key generation draws a uniform
   `keyLen n`-bit hash key `hk` and publishes it in the public key ([CramerShoup2003], Section 6.1,
   Figure 1); the algorithms run the word-level scheme over the parameters `(d n, hk)` of
   `F.withKey`, and the hash `H` reads both the group and the key. `isElemWithKey` and
   `cramerShoupPkHashKey` read the group and the key back.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM ProjectiveHash Encryption Game
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

attribute [local fun_prop] computableInPolyTime_decodeCramerShoupPublicKeyWords
  computableInPolyTime_splitCramerShoupQuery computableInPolyTime_extractCramerShoupTuple
  computableInPolyTime_encodeCramerShoupPublicKey

@[local fun_prop]
private theorem computableInPolyTime_decodeCramerShoup_comp
    {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc}
    {sk : γ → CramerShoupSK ℕ} {ct ad : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encCramerShoupSK)
    (hct : ComputableInPolyTime ct encIn encBits)
    (had : ComputableInPolyTime ad encIn encBits) :
    ComputableInPolyTime
      (fun a => F.decodeCramerShoup H isElem (d a) (sk a) (ct a) (ad a))
      encIn (encSilentOption encBits) :=
  (F.computableInPolyTime_decodeCramerShoup hH hisElem).comp
    (g := fun a => (d a, sk a, ct a, ad a)) (by realize_ppt)

/-! ### Approximate exponent sampling via `sampleModNat` -/

/-- Sample a pair of approximate exponents modulo `F.order d`. -/
noncomputable def sampleCramerShoupPair (n : ℕ) (d : F.Desc) : ProbComp (ℕ × ℕ) := do
  let s ← F.sampleExp n d
  let t ← F.sampleExp n d
  return (s, t)

/-- Sample a 3-tuple of approximate exponents `⟨a, b, c⟩` modulo `F.order d`. -/
noncomputable def sampleCramerShoupTripleExponents (n : ℕ) (d : F.Desc) :
    ProbComp CramerShoupTripleExponents := do
  let a ← F.sampleExp n d
  let bc ← F.sampleCramerShoupPair n d
  return ⟨a, bc.1, bc.2⟩

/-- Sample a 6-exponent secret key `⟨s, t, s₁, t₁, s₂, t₂⟩` of approximate exponents modulo
`F.order d`. -/
noncomputable def sampleCramerShoupSK (n : ℕ) (d : F.Desc) :
    ProbComp (CramerShoupSK ℕ) := do
  let p ← F.sampleCramerShoupPair n d
  let p₁ ← F.sampleCramerShoupPair n d
  let p₂ ← F.sampleCramerShoupPair n d
  return ⟨p.1, p.2, p₁.1, p₁.2, p₂.1, p₂.2⟩

/-- Replacing `sampleCramerShoupPair n d` by two independent uniform draws on `ZMod (F.order d)`
changes `Game.advantage` by at most `2 / 2 ^ n`. -/
theorem advantage_bind_sampleCramerShoupPair_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleCramerShoupPair n d)).bind fun p =>
        k (p.1 : ZMod (F.order d)) (p.2 : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun σ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ => k σ τ) ≤
      2 / 2 ^ n := by
  simp only [sampleCramerShoupPair, pmf_norm]
  exact F.advantage_bind_sampleExp_pair_le n d k

/-- Replacing `sampleCramerShoupTripleExponents n d` by three independent uniform draws on
`ZMod (F.order d)` changes `Game.advantage` by at most `3 / 2 ^ n`. -/
theorem advantage_bind_sampleCramerShoupTripleExponents_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleCramerShoupTripleExponents n d)).bind fun p =>
        k (p.a : ZMod (F.order d)) (p.b : ZMod (F.order d)) (p.c : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ => k α β γ) ≤
      3 / 2 ^ n := by
  have hbind :
      ((ProbComp.eval (F.sampleCramerShoupTripleExponents n d)).bind fun p =>
        k (p.a : ZMod (F.order d)) (p.b : ZMod (F.order d)) (p.c : ZMod (F.order d))) =
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleCramerShoupPair n d)).bind fun bc =>
          k (a : ZMod (F.order d)) (bc.1 : ZMod (F.order d)) (bc.2 : ZMod (F.order d)) := by
    simp only [sampleCramerShoupTripleExponents, pmf_norm]
  rw [hbind]
  let midCont (α : ZMod (F.order d)) : Game :=
    (ProbComp.eval (F.sampleCramerShoupPair n d)).bind fun bc =>
      k α (bc.1 : ZMod (F.order d)) (bc.2 : ZMod (F.order d))
  game_trans using [F.advantage_bind_sampleExp_le n d midCont, by
      dsimp only [midCont]
      peel_binds α
      exact F.advantage_bind_sampleCramerShoupPair_le n d (k α)]

/-- Replacing `sampleCramerShoupSK n d` by six independent uniform draws on `ZMod (F.order d)`
changes `Game.advantage` by at most `6 / 2 ^ n`. -/
theorem advantage_bind_sampleCramerShoupSK_le (n : ℕ) (d : F.Desc)
    (k : CramerShoupSK ℕ → Game)
    (kZMod : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) →
      ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game)
    (hcast : ∀ s t s₁ t₁ s₂ t₂ : ℕ,
      k ⟨s, t, s₁, t₁, s₂, t₂⟩ =
        kZMod (s : ZMod (F.order d)) (t : ZMod (F.order d))
          (s₁ : ZMod (F.order d)) (t₁ : ZMod (F.order d))
          (s₂ : ZMod (F.order d)) (t₂ : ZMod (F.order d))) :
    Game.advantage
      ((ProbComp.eval (F.sampleCramerShoupSK n d)).bind k)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun σ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun σ₁ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₁ =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun σ₂ =>
                (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
                  kZMod σ τ σ₁ τ₁ σ₂ τ₂) ≤
      6 / 2 ^ n := by
  have hbind :
      (ProbComp.eval (F.sampleCramerShoupSK n d)).bind k =
      (ProbComp.eval (F.sampleCramerShoupPair n d)).bind fun p =>
        (ProbComp.eval (F.sampleCramerShoupPair n d)).bind fun p₁ =>
          (ProbComp.eval (F.sampleCramerShoupPair n d)).bind fun p₂ =>
            kZMod (p.1 : ZMod (F.order d)) (p.2 : ZMod (F.order d))
              (p₁.1 : ZMod (F.order d)) (p₁.2 : ZMod (F.order d))
              (p₂.1 : ZMod (F.order d)) (p₂.2 : ZMod (F.order d)) := by
    simp only [sampleCramerShoupSK, pmf_norm]
    peel_binds p p₁ p₂
    exact hcast p.1 p.2 p₁.1 p₁.2 p₂.1 p₂.2
  rw [hbind]
  let u := PMF.uniformOfFintype (ZMod (F.order d))
  let mid1Cont (σ τ : ZMod (F.order d)) : Game :=
    (ProbComp.eval (F.sampleCramerShoupPair n d)).bind fun p₁ =>
      (ProbComp.eval (F.sampleCramerShoupPair n d)).bind fun p₂ =>
        kZMod σ τ (p₁.1 : ZMod (F.order d)) (p₁.2 : ZMod (F.order d))
          (p₂.1 : ZMod (F.order d)) (p₂.2 : ZMod (F.order d))
  let mid2Cont (σ τ σ₁ τ₁ : ZMod (F.order d)) : Game :=
    (ProbComp.eval (F.sampleCramerShoupPair n d)).bind fun p₂ =>
      kZMod σ τ σ₁ τ₁ (p₂.1 : ZMod (F.order d)) (p₂.2 : ZMod (F.order d))
  game_trans [_,
      u.bind fun σ => u.bind fun τ => u.bind fun σ₁ => u.bind fun τ₁ => mid2Cont σ τ σ₁ τ₁]
    using [F.advantage_bind_sampleCramerShoupPair_le n d mid1Cont, by
      dsimp only [u, mid1Cont, mid2Cont]
      peel_binds σ τ
      exact F.advantage_bind_sampleCramerShoupPair_le n d (mid2Cont σ τ), by
      dsimp only [u, mid2Cont]
      peel_binds σ τ σ₁ τ₁
      exact F.advantage_bind_sampleCramerShoupPair_le n d (kZMod σ τ σ₁ τ₁)]

/-- Phase 1 decryption oracle handler for Cramer–Shoup (`hasAD = true` for `cca2ADPhase1Oracle`,
`hasAD = false` for `cca2Phase1Oracle`). -/
def cramerShoupPhase1Oracle (hasAD : Bool) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (sk : CramerShoupSK ℕ) (request : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) :=
  fun s => pure (F.cramerShoupPhase1Reply hasAD H isElem d sk request.2, s)

/-- Stateless Phase 2 decryption reply for Cramer–Shoup, rejecting the challenge `(ct, ad)`
with `[]`. -/
def cramerShoupPhase2Reply (hasAD : Bool) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (sk : CramerShoupSK ℕ) (ct ad req : List Bool) : List Bool :=
  let q := splitCramerShoupQuery hasAD req
  if (q.1 == ct) && (q.2 == ad) then
    []
  else
    encSilentOption encBits (F.decodeCramerShoup H isElem d sk q.1 q.2)

/-- Phase 2 decryption oracle handler for Cramer–Shoup, rejecting the challenge `(ct, ad)`. -/
def cramerShoupPhase2Oracle (hasAD : Bool) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (sk : CramerShoupSK ℕ) (ct ad : List Bool) (request : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) :=
  fun s => pure (F.cramerShoupPhase2Reply hasAD H isElem d sk ct ad request.2, s)

/-- Phase 2 collision-tracking oracle handler for `cramerShoupMsgToCollisionFinder`: replies with
`cramerShoupCollisionPhase2Reply` and records the hashed tuple
`some (extractCramerShoupTuple q.1 q.2)` of a query `q = splitCramerShoupQuery hasAD req` whenever
that tuple collides with the challenge's (`isCramerShoupCollision H d q.1 q.2 ct ad`) and is a
well-formed hash input (`isCramerShoupHashInput hasAD isElem d`). Queries whose tuple is not
well-formed are rejected by decryption anyway, so recording only well-formed collisions loses
nothing ([BonehShoup2023], Section 12.5.3, Fig. 12.3, printed p. 491, takes decryption queries in
$\mathbb{G}^3 \times \mathcal{C}$). -/
def cramerShoupCollisionPhase2Oracle (hasAD : Bool) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (sk : CramerShoupSK ℕ) (ct ad : List Bool) (request : Unit × List Bool) :
    StateT (Option (List Bool)) ProbComp (List Bool) :=
  finderPhase2Oracle (F.cramerShoupCollisionPhase2Reply hasAD H isElem d sk ct ad)
    (fun req =>
      let q := splitCramerShoupQuery hasAD req
      F.isCramerShoupCollision H d q.1 q.2 ct ad &&
        F.isCramerShoupHashInput hasAD isElem d (extractCramerShoupTuple q.1 q.2))
    (fun req =>
      let q := splitCramerShoupQuery hasAD req
      extractCramerShoupTuple q.1 q.2) request

@[local fun_prop]
private theorem computableInPolyTime_cramerShoupPhase1Reply
    (hasAD : Bool) {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc}
    {sk : γ → CramerShoupSK ℕ} {req : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encCramerShoupSK)
    (hreq : ComputableInPolyTime req encIn encBits) :
    ComputableInPolyTime
      (fun a => F.cramerShoupPhase1Reply hasAD H isElem (d a) (sk a) (req a)) encIn encBits := by
  realize_ppt [cramerShoupPhase1Reply]

@[local fun_prop]
private theorem computableInPolyTime_cramerShoupPhase2Reply
    (hasAD : Bool) {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc}
    {sk : γ → CramerShoupSK ℕ} {ct ad req : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encCramerShoupSK)
    (hct : ComputableInPolyTime ct encIn encBits)
    (had : ComputableInPolyTime ad encIn encBits)
    (hreq : ComputableInPolyTime req encIn encBits) :
    ComputableInPolyTime
      (fun a => F.cramerShoupPhase2Reply hasAD H isElem (d a) (sk a) (ct a) (ad a) (req a))
      encIn encBits := by
  realize_ppt [cramerShoupPhase2Reply]

@[local fun_prop]
private theorem computableInPolyTime_cramerShoupCollisionPhase2Reply
    (hasAD : Bool) {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc}
    {sk : γ → CramerShoupSK ℕ} {ct ad req : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encCramerShoupSK)
    (hct : ComputableInPolyTime ct encIn encBits)
    (had : ComputableInPolyTime ad encIn encBits)
    (hreq : ComputableInPolyTime req encIn encBits) :
    ComputableInPolyTime
      (fun a => F.cramerShoupCollisionPhase2Reply hasAD H isElem (d a) (sk a) (ct a) (ad a) (req a))
      encIn encBits := by
  realize_ppt [cramerShoupCollisionPhase2Reply, isCramerShoupCollision]

@[local fun_prop]
private theorem isPPTOn_run_cramerShoupPhase1Oracle
    (hasAD : Bool) {Msg AD : Type} {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
    {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    {adversary : ADCCA2AdversaryOf Msg AD}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hA : adversary.IsPPT encMsg encAD)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    {sk : γ → CramerShoupSK ℕ} {pk : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encCramerShoupSK)
    (hpk : ComputableInPolyTime pk encIn encBits) :
    IsPPTOn encIn
      (encProd (encADChoiceOut encMsg encAD) (encFinEnum Unit))
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (F.cramerShoupPhase1Oracle hasAD H isElem (d a) (sk a)))
        (adversary.choose (n a) (pk a))).run ()) := by
  refine hA.choose.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (prepare := fun a : γ => (n a, pk a)) (initial := fun _ => ())
    (resources := fun a req => (F.cramerShoupPhase1Reply hasAD H isElem (d a) (sk a) req).length)
    (by fun_prop) ?_ (.const ()) (fun _ _ => True)
    (fun _ => trivial) (by fun_prop)
    (fun _ _ _ _ result hresult => by
      obtain rfl : result = _ := by simpa [cramerShoupPhase1Oracle] using hresult
      exact ⟨trivial, le_rfl, Nat.le_add_right _ _⟩)
  realize_ppt [cramerShoupPhase1Oracle]

@[local fun_prop]
private theorem isPPTOn_run_cramerShoupPhase2Oracle
    (hasAD : Bool) {Msg AD : Type} {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
    {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    {adversary : ADCCA2AdversaryOf Msg AD}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hA : adversary.IsPPT encMsg encAD)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    {sk : γ → CramerShoupSK ℕ} {state ct ad : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encCramerShoupSK)
    (hstate : ComputableInPolyTime state encIn encBits)
    (hct : ComputableInPolyTime ct encIn encBits)
    (had : ComputableInPolyTime ad encIn encBits) :
    IsPPTOn encIn (encProd encBool (encFinEnum Unit))
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (F.cramerShoupPhase2Oracle hasAD H isElem (d a) (sk a) (ct a) (ad a)))
        (adversary.guess (n a) (state a) (ct a))).run ()) := by
  refine hA.guess.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (prepare := fun a : γ => (n a, state a, ct a)) (initial := fun _ => ())
    (resources := fun a req =>
      (F.cramerShoupPhase2Reply hasAD H isElem (d a) (sk a) (ct a) (ad a) req).length)
    (by fun_prop) ?_
    (ComputableInPolyTime.const ()) (fun _ _ => True)
    (fun _ => trivial) (by fun_prop)
    (fun _ _ _ _ result hresult => by
      obtain rfl : result = _ := by simpa [cramerShoupPhase2Oracle] using hresult
      exact ⟨trivial, le_rfl, Nat.le_add_right _ _⟩)
  realize_ppt [cramerShoupPhase2Oracle]

@[local fun_prop]
private theorem isPPTOn_run_cramerShoupCollisionPhase2Oracle
    (hasAD : Bool) {Msg AD : Type} {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
    {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    {adversary : ADCCA2AdversaryOf Msg AD}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hA : adversary.IsPPT encMsg encAD)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    {sk : γ → CramerShoupSK ℕ} {state ct ad : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encCramerShoupSK)
    (hstate : ComputableInPolyTime state encIn encBits)
    (hct : ComputableInPolyTime ct encIn encBits)
    (had : ComputableInPolyTime ad encIn encBits) :
    IsPPTOn encIn (encProd encBool (encSilentOption encBits))
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (F.cramerShoupCollisionPhase2Oracle hasAD H isElem (d a) (sk a) (ct a) (ad a)))
        (adversary.guess (n a) (state a) (ct a))).run none) := by
  have := F.computableInPolyTime_isCramerShoupHashInput hasAD hisElem
  refine hA.guess.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (prepare := fun a : γ => (n a, state a, ct a)) (initial := fun _ => none)
    (resources := fun a req =>
      let q := splitCramerShoupQuery hasAD req
      (F.cramerShoupCollisionPhase2Reply hasAD H isElem (d a) (sk a) (ct a) (ad a) req).length +
      (encSilentOption encBits (some (extractCramerShoupTuple q.1 q.2))).length)
    (by fun_prop) ?_
    (ComputableInPolyTime.const (none : Option (List Bool))) (fun _ _ => True)
    (fun _ => trivial) (by realize_ppt)
    (fun _ _ _ _ result hresult => by
      obtain rfl : result = _ := by
        simpa [cramerShoupCollisionPhase2Oracle, finderPhase2Oracle] using hresult
      refine ⟨trivial, Nat.le_add_right _ _, ?_⟩
      dsimp only
      split_ifs <;> omega)
  realize_ppt [cramerShoupCollisionPhase2Oracle, finderPhase2Oracle, isCramerShoupCollision]

/-- The DDH distinguisher constructed from an `ADCCA2AdversaryOf Msg AD` with message-to-group-word
encoding `encodeMsg : F.Desc × Msg → List Bool` and associated-data encoding
`encodeAD : F.Desc × AD → List Bool` ([BonehShoup2023], proof of Theorem 12.9, Game 1 $\to$ Game 2,
equation (12.22), printed pp. 490, 492, adapted to $\mathcal{E}_{\mathrm{MCS}}$ with associated
data). It encodes the DDH elements `(u, v, w)` of group `d` and runs the word-level game on
them. -/
noncomputable def cramerShoupMsgToDDHDistinguisher
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool)
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let sk ← F.sampleCramerShoupSK n d
    let pk := F.encodeCramerShoupPublicKey d (F.encode d u) sk
    let (choice, _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (F.cramerShoupPhase1Oracle hasAD H isElem d sk))
      (adversary.choose n pk)).run ()
    let m₀ := encodeMsg (d, choice.msg₀)
    let m₁ := encodeMsg (d, choice.msg₁)
    let ad := encodeAD (d, choice.ad)
    if isElem (d, m₀) && isElem (d, m₁) then
      let m := if bit then m₁ else m₀
      let ct := F.encodeCramerShoupChallenge H d sk (F.encode d v) (F.encode d w) m ad
      let (guessBit, _) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (F.cramerShoupPhase2Oracle hasAD H isElem d sk ct ad))
        (adversary.guess n choice.state ct)).run ()
      return guessBit
    else
      return false

/-- The DDH distinguisher constructed from a group-message 1CCA adversary with associated data
(`Msg = List Bool`, `encodeMsg = Prod.snd`, `encodeAD = fun p => encAD p.2`). -/
noncomputable abbrev cramerShoupADToDDHDistinguisher
    {AD : Type} (encAD : AD ↪ List Bool)
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (adversary : ADCCA2AdversaryOf (List Bool) AD) (bit : Bool) : F.DDHDistinguisher :=
  F.cramerShoupMsgToDDHDistinguisher true Prod.snd (fun p => encAD p.2) H isElem adversary bit

/-- The DDH distinguisher constructed from an associated-data-free group-message 1CCA adversary
(`Msg = List Bool`, `encodeMsg = Prod.snd`, `ad = []`). -/
noncomputable abbrev cramerShoupToDDHDistinguisher
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (adversary : CCA2AdversaryOf (List Bool)) (bit : Bool) : F.DDHDistinguisher :=
  F.cramerShoupMsgToDDHDistinguisher false Prod.snd (fun _ => []) H isElem adversary.toADUnit bit

/-- `cramerShoupMsgToDDHDistinguisher` is uniform strict PPT whenever `encodeMsg`, `encodeAD`, `H`,
and `isElem` are computable in polynomial time and `adversary` is a strict oracle PPT 1CCA
adversary with associated data. -/
theorem isPPT_cramerShoupMsgToDDHDistinguisher
    (hasAD : Bool) {Msg AD : Type} {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
    {encodeMsg : F.Desc × Msg → List Bool} {encodeAD : F.Desc × AD → List Bool}
    {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    {adversary : ADCCA2AdversaryOf Msg AD}
    (hencMsg : ComputableInPolyTime encodeMsg (encProd F.encDesc encMsg) encBits)
    (hencAD : ComputableInPolyTime encodeAD (encProd F.encDesc encAD) encBits)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hA : adversary.IsPPT encMsg encAD) (bit : Bool) :
    (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary bit).IsPPT := by
  have _ := F.computableInPolyTime_encodeCramerShoupChallenge hH
  realize_ppt [DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith, cramerShoupMsgToDDHDistinguisher,
    sampleCramerShoupSK, sampleCramerShoupPair]

/-- `cramerShoupADToDDHDistinguisher` is uniform strict PPT whenever `H` and `isElem` are
computable in polynomial time and `adversary` is a strict oracle PPT 1CCA adversary with associated
data. -/
theorem isPPT_cramerShoupADToDDHDistinguisher
    {AD : Type} {encAD : AD ↪ List Bool}
    {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    {adversary : ADCCA2AdversaryOf (List Bool) AD}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hA : adversary.IsPPT encBits encAD) (bit : Bool) :
    (F.cramerShoupADToDDHDistinguisher encAD H isElem adversary bit).IsPPT :=
  F.isPPT_cramerShoupMsgToDDHDistinguisher true (by realize_ppt) (by realize_ppt) hH hisElem hA bit

/-- `cramerShoupToDDHDistinguisher` is uniform strict PPT whenever `H` and `isElem` are computable
in polynomial time and `adversary` is a strict oracle PPT 1CCA adversary. -/
theorem isPPT_cramerShoupToDDHDistinguisher
    {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    {adversary : CCA2AdversaryOf (List Bool)}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hA : adversary.IsPPT encBits) (bit : Bool) :
    (F.cramerShoupToDDHDistinguisher H isElem adversary bit).IsPPT :=
  F.isPPT_cramerShoupMsgToDDHDistinguisher false (by realize_ppt) (by realize_ppt)
    hH hisElem hA.toADUnit bit

/-- The setup-parameterized collision finder constructed from an `ADCCA2AdversaryOf Msg AD` with
message-to-group-word encoding `encodeMsg : F.Desc × Msg → List Bool` and associated-data encoding
`encodeAD : F.Desc × AD → List Bool` ([BonehShoup2023], proof of Theorem 12.9, Game 4, equations
(12.24)–(12.25), printed p. 492, adapted to $\mathcal{E}_{\mathrm{MCS}}$ with associated data). It
plays Game 3 and outputs the challenge's hashed tuple together with the last Phase 2 query tuple
that `cramerShoupCollisionPhase2Oracle` recorded, a well-formed hash input that collides with it,
or the challenge's tuple twice if there is none. -/
noncomputable def cramerShoupMsgToCollisionFinder
    (hasAD : Bool) {Msg AD : Type} (encodeMsg : F.Desc × Msg → List Bool)
    (encodeAD : F.Desc × AD → List Bool)
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (adversary : ADCCA2AdversaryOf Msg AD) (bit : Bool) :
    CollisionFinderFor F.Desc :=
  fun n d => do
    let abc ← F.sampleCramerShoupTripleExponents n d
    let sk ← F.sampleCramerShoupSK n d
    let gen := F.encode d (F.generator d)
    let u := F.smul (d, abc.a, gen)
    let v := F.smul (d, abc.b, gen)
    let w := F.smul (d, abc.c, gen)
    let pk := F.encodeCramerShoupPublicKey d u sk
    let (choice, _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (F.cramerShoupPhase1Oracle hasAD H isElem d sk))
      (adversary.choose n pk)).run ()
    let m₀ := encodeMsg (d, choice.msg₀)
    let m₁ := encodeMsg (d, choice.msg₁)
    let ad := encodeAD (d, choice.ad)
    if isElem (d, m₀) && isElem (d, m₁) then
      let m := if bit then m₁ else m₀
      let ct := F.encodeCramerShoupChallenge H d sk v w m ad
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (F.cramerShoupCollisionPhase2Oracle hasAD H isElem d sk ct ad))
        (adversary.guess n choice.state ct)).run none
      let target := extractCramerShoupTuple ct ad
      return (out.2.getD target, target)
    else
      return ([], [])

/-- The setup-parameterized collision finder constructed from a group-message 1CCA adversary with
associated data (`Msg = List Bool`, `encodeMsg = Prod.snd`, `encodeAD = fun p => encAD p.2`). -/
noncomputable abbrev cramerShoupADToCollisionFinder
    {AD : Type} (encAD : AD ↪ List Bool)
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (adversary : ADCCA2AdversaryOf (List Bool) AD) (bit : Bool) :
    CollisionFinderFor F.Desc :=
  F.cramerShoupMsgToCollisionFinder true Prod.snd (fun p => encAD p.2) H isElem adversary bit

/-- The setup-parameterized collision finder constructed from an associated-data-free group-message
1CCA adversary (`Msg = List Bool`, `encodeMsg = Prod.snd`, `ad = []`). -/
noncomputable abbrev cramerShoupToCollisionFinder
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (adversary : CCA2AdversaryOf (List Bool)) (bit : Bool) :
    CollisionFinderFor F.Desc :=
  F.cramerShoupMsgToCollisionFinder false Prod.snd (fun _ => []) H isElem adversary.toADUnit bit

/-- `cramerShoupMsgToCollisionFinder` is uniform strict PPT whenever `encodeMsg`, `encodeAD`, `H`,
and `isElem` are computable in polynomial time and `adversary` is a strict oracle PPT 1CCA
adversary with associated data. -/
theorem isPPTOn_cramerShoupMsgToCollisionFinder
    (hasAD : Bool) {Msg AD : Type} {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
    {encodeMsg : F.Desc × Msg → List Bool} {encodeAD : F.Desc × AD → List Bool}
    {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    {adversary : ADCCA2AdversaryOf Msg AD}
    (hencMsg : ComputableInPolyTime encodeMsg (encProd F.encDesc encMsg) encBits)
    (hencAD : ComputableInPolyTime encodeAD (encProd F.encDesc encAD) encBits)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hA : adversary.IsPPT encMsg encAD) (bit : Bool) :
    IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      (fun p =>
        F.cramerShoupMsgToCollisionFinder hasAD encodeMsg encodeAD H isElem adversary bit
          p.1 p.2) := by
  have _ := F.computableInPolyTime_encodeCramerShoupChallenge hH
  realize_ppt [cramerShoupMsgToCollisionFinder, sampleCramerShoupTripleExponents,
    sampleCramerShoupSK, sampleCramerShoupPair]

/-- `cramerShoupADToCollisionFinder` is uniform strict PPT whenever `H` and `isElem` are computable
in polynomial time and `adversary` is a strict oracle PPT 1CCA adversary with associated data. -/
theorem isPPTOn_cramerShoupADToCollisionFinder
    {AD : Type} {encAD : AD ↪ List Bool}
    {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    {adversary : ADCCA2AdversaryOf (List Bool) AD}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hA : adversary.IsPPT encBits encAD) (bit : Bool) :
    IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      (fun p => F.cramerShoupADToCollisionFinder encAD H isElem adversary bit p.1 p.2) :=
  F.isPPTOn_cramerShoupMsgToCollisionFinder true (by realize_ppt) (by realize_ppt) hH hisElem hA bit

/-- `cramerShoupToCollisionFinder` is uniform strict PPT whenever `H` and `isElem` are computable
in polynomial time and `adversary` is a strict oracle PPT 1CCA adversary. -/
theorem isPPTOn_cramerShoupToCollisionFinder
    {H : F.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    {adversary : CCA2AdversaryOf (List Bool)}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hA : adversary.IsPPT encBits) (bit : Bool) :
    IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      (fun p => F.cramerShoupToCollisionFinder H isElem adversary bit p.1 p.2) :=
  F.isPPTOn_cramerShoupMsgToCollisionFinder false
    (ComputableInPolyTime.snd F.encDesc encBits) (.const [])
    hH hisElem hA.toADUnit bit

/-- `encodeCramerShoupPublicKey` depends on `sk` only through its residues modulo `F.order d`. -/
theorem encodeCramerShoupPublicKey_eq_skNatOfZMod (d : F.Desc)
    (α : ZMod (F.order d)) (sk : CramerShoupSK ℕ) :
    F.encodeCramerShoupPublicKey d (F.encode d (α • F.generator d)) sk =
      F.encodeCramerShoupPublicKey d (F.encode d (α • F.generator d))
        (F.skNatOfZMod d (sk.s : ZMod (F.order d)) (sk.t : ZMod (F.order d))
          (sk.s₁ : ZMod (F.order d)) (sk.t₁ : ZMod (F.order d))
          (sk.s₂ : ZMod (F.order d)) (sk.t₂ : ZMod (F.order d))) := by
  simp only [encodeCramerShoupPublicKey_encode, skNatOfZMod, ZMod.natCast_zmod_val]

/-- `encodeCramerShoupChallenge` depends on `sk` only through its residues modulo `F.order d`. -/
theorem encodeCramerShoupChallenge_eq_skNatOfZMod
    (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (sk : CramerShoupSK ℕ) (v w : F.Carrier d) (m ad : List Bool) :
    F.encodeCramerShoupChallenge H d sk (F.encode d v) (F.encode d w) m ad =
      F.encodeCramerShoupChallenge H d
        (F.skNatOfZMod d (sk.s : ZMod (F.order d)) (sk.t : ZMod (F.order d))
          (sk.s₁ : ZMod (F.order d)) (sk.t₁ : ZMod (F.order d))
          (sk.s₂ : ZMod (F.order d)) (sk.t₂ : ZMod (F.order d)))
        (F.encode d v) (F.encode d w) m ad := by
  simp only [encodeCramerShoupChallenge, skNatOfZMod, encodeProjHash_encode,
    encodeProjHash2_encode, ZMod.natCast_zmod_val]

/-- `decodeCramerShoup` depends on `sk` only through its residues modulo `F.order d`. -/
theorem decodeCramerShoup_eq_skNatOfZMod
    (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (sk : CramerShoupSK ℕ) (ct ad : List Bool) :
    F.decodeCramerShoup H isElem d sk ct ad =
      F.decodeCramerShoup H isElem d
        (F.skNatOfZMod d (sk.s : ZMod (F.order d)) (sk.t : ZMod (F.order d))
          (sk.s₁ : ZMod (F.order d)) (sk.t₁ : ZMod (F.order d))
          (sk.s₂ : ZMod (F.order d)) (sk.t₂ : ZMod (F.order d))) ct ad := by
  unfold decodeCramerShoup
  let parts := decodeCramerShoupCiphertextWords ct
  by_cases hvw : isElem (d, parts.v) = true ∧ isElem (d, parts.w) = true
  · obtain ⟨v, hv⟩ := (hmem d _).mp hvw.1
    obtain ⟨w, hw⟩ := (hmem d _).mp hvw.2
    simp only [parts, ← hv, ← hw, skNatOfZMod, encodeProjHash2_encode, encodeProjHash_encode,
      ZMod.natCast_zmod_val]
  · cases hv : isElem (d, parts.v) <;> cases hw : isElem (d, parts.w) <;> simp_all [parts]

/-- `cramerShoupPhase1Oracle` depends on `sk` only through its residues modulo `F.order d`. -/
theorem cramerShoupPhase1Oracle_eq_skNatOfZMod
    (hasAD : Bool) (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (sk : CramerShoupSK ℕ) :
    F.cramerShoupPhase1Oracle hasAD H isElem d sk =
      F.cramerShoupPhase1Oracle hasAD H isElem d
        (F.skNatOfZMod d (sk.s : ZMod (F.order d)) (sk.t : ZMod (F.order d))
          (sk.s₁ : ZMod (F.order d)) (sk.t₁ : ZMod (F.order d))
          (sk.s₂ : ZMod (F.order d)) (sk.t₂ : ZMod (F.order d))) := by
  funext req s
  simp only [cramerShoupPhase1Oracle, cramerShoupPhase1Reply,
    F.decodeCramerShoup_eq_skNatOfZMod H isElem hmem d sk]

/-- `cramerShoupPhase2Oracle` depends on `sk` only through its residues modulo `F.order d`. -/
theorem cramerShoupPhase2Oracle_eq_skNatOfZMod
    (hasAD : Bool) (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (sk : CramerShoupSK ℕ) (ct ad : List Bool) :
    F.cramerShoupPhase2Oracle hasAD H isElem d sk ct ad =
      F.cramerShoupPhase2Oracle hasAD H isElem d
        (F.skNatOfZMod d (sk.s : ZMod (F.order d)) (sk.t : ZMod (F.order d))
          (sk.s₁ : ZMod (F.order d)) (sk.t₁ : ZMod (F.order d))
          (sk.s₂ : ZMod (F.order d)) (sk.t₂ : ZMod (F.order d))) ct ad := by
  funext req s
  simp only [cramerShoupPhase2Oracle, cramerShoupPhase2Reply,
    F.decodeCramerShoup_eq_skNatOfZMod H isElem hmem d sk]

/-- `cramerShoupCollisionPhase2Oracle` depends on `sk` only through its residues modulo
`F.order d`. -/
theorem cramerShoupCollisionPhase2Oracle_eq_skNatOfZMod
    (hasAD : Bool) (H : F.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (sk : CramerShoupSK ℕ) (ct ad : List Bool) :
    F.cramerShoupCollisionPhase2Oracle hasAD H isElem d sk ct ad =
      F.cramerShoupCollisionPhase2Oracle hasAD H isElem d
        (F.skNatOfZMod d (sk.s : ZMod (F.order d)) (sk.t : ZMod (F.order d))
          (sk.s₁ : ZMod (F.order d)) (sk.t₁ : ZMod (F.order d))
          (sk.s₂ : ZMod (F.order d)) (sk.t₂ : ZMod (F.order d))) ct ad := by
  funext req s
  simp only [cramerShoupCollisionPhase2Oracle, finderPhase2Oracle, cramerShoupCollisionPhase2Reply,
    F.decodeCramerShoup_eq_skNatOfZMod H isElem hmem d sk]

/-- Word-level public-key encryption under `cramerShoupPublicKey d α σ τ σ₁ τ₁ σ₂ τ₂` coincides with
`encodeCramerShoupChallenge` on `(v, w) = (β • g, (α * β) • g)` ([BonehShoup2023], Section 12.5.3,
Game 0 $\to$ Game 1, equation (12.21), printed p. 490). -/
@[simp]
theorem encodeCramerShoupEncrypt_publicKey_eq_challenge
    (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (α β σ τ σ₁ τ₁ σ₂ τ₂ : ZMod (F.order d)) (m ad : List Bool) :
    let pkVal := F.cramerShoupPublicKey d α σ τ σ₁ τ₁ σ₂ τ₂
    F.encodeCramerShoupEncrypt H d (pkVal.map (F.encode d)) m ad β.val =
      F.encodeCramerShoupChallenge H d (F.skNatOfZMod d σ τ σ₁ τ₁ σ₂ τ₂)
        (F.encode d (β • F.generator d)) (F.encode d ((α * β) • F.generator d)) m ad := by
  dsimp only
  have hαβ : (α * β) • F.generator d = β • (α • F.generator d) := by rw [smul_smul, mul_comm]
  rw [hαβ]
  simp only [encodeCramerShoupEncrypt, encodeCramerShoupChallenge, cramerShoupPublicKey,
    CramerShoupPublicKey.map, projHash2Aux, skNatOfZMod, F.smul_encode, F.add_encode,
    ZMod.natCast_zmod_val, encodeProjHash_encode, encodeProjHash2_encode, projHash_smul_generator,
    projHash2_smul_generator]

/-! ### `Encryption.cca2ADGameOn` and `Encryption.cca2GameOn` instantiation -/

/-- Unpack a canonically framed 6-exponent secret key `CramerShoupSK ℕ`. -/
def decodeCramerShoupSK (w : List Bool) : CramerShoupSK ℕ :=
  let p1 := undelimit w
  let p2 := dropDelimited w
  let p21 := undelimit p2
  let p22 := dropDelimited p2
  ⟨ofBits (undelimit p1), ofBits (dropDelimited p1),
    ofBits (undelimit p21), ofBits (dropDelimited p21),
    ofBits (undelimit p22), ofBits (dropDelimited p22)⟩

/-- `decodeCramerShoupSK` left-inverts `encCramerShoupSK`. -/
theorem decodeCramerShoupSK_encCramerShoupSK (sk : CramerShoupSK ℕ) :
    decodeCramerShoupSK (encCramerShoupSK sk) = sk := by
  rcases sk with ⟨s, t, s₁, t₁, s₂, t₂⟩
  simp [encCramerShoupSK_apply, decodeCramerShoupSK, encProd_apply, encNat_apply,
    undelimit_delimit_append, dropDelimited_delimit_append]

/-! #### Native keyed scheme

[CramerShoup2003] (Section 6.1, Figure 1) draws the key `hk` of the hash function at key
generation and puts it in the public key; [CramerShoup1998] (Section 3) likewise chooses the hash
function from a family when it generates keys. The native scheme below does the same over the
group family `F.withKey`, whose parameters `(d, hk)` attach a key to the group `d`. The group at
parameter `n` is the fixed description `d n`, the key `hk` is a uniform `keyLen n`-bit word, the
public key word starts with the encoded parameters `(d n, hk)`, and the secret key word starts
with `hk`. The hash `H` reads both. -/

/-- Group membership for the parameters `(d, hk)` of `F.withKey`: membership in the group of `d`,
ignoring the key. -/
def isElemWithKey (isElem : F.Desc × List Bool → Bool) : F.withKey.Desc × List Bool → Bool :=
  fun ((d, _), x) => isElem (d, x)

/-- `isElemWithKey isElem` recognizes the group words of `F.withKey` whenever `isElem` recognizes
those of `F`. -/
theorem isElemWithKey_iff {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (p : F.withKey.Desc) (x : List Bool) :
    F.isElemWithKey isElem (p, x) = true ↔ x ∈ Set.range (F.withKey.encode p) :=
  hmem p.1 x

/-- `isElemWithKey isElem` is computable in polynomial time whenever `isElem` is. -/
theorem computableInPolyTime_isElemWithKey {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool) :
    ComputableInPolyTime (F.isElemWithKey isElem) (encProd F.withKey.encDesc encBits) encBool := by
  realize_ppt [isElemWithKey]

/-- The hash key in a public key word of `cramerShoupKeyGenProb`: the key attached to the group
parameters at the front of the word. -/
def cramerShoupPkHashKey (pk : List Bool) : List Bool :=
  dropDelimited (undelimit pk)

@[simp]
theorem cramerShoupPkHashKey_encodeCramerShoupPublicKey (d : F.Desc) (hk u : List Bool)
    (sk : CramerShoupSK ℕ) :
    cramerShoupPkHashKey (F.withKey.encodeCramerShoupPublicKey (d, hk) u sk) = hk := by
  simp [cramerShoupPkHashKey, encodeCramerShoupPublicKey, encProd_apply, undelimit_delimit_append,
    dropDelimited_delimit_append]

/-- Challenge-pair group-membership admissibility predicate for `Encryption.cca2ADGameOn` and
`Encryption.cca2GameOn` ([BonehShoup2023], Section 12.5.3 & Exercise 12.27): both challenge words
`m₀` and `m₁` must belong to the group `F.Carrier (d n)`. -/
def cramerShoupValid (isElem : F.Desc × List Bool → Bool) (d : ℕ → F.Desc)
    (n : ℕ) (_pk m₀ m₁ : List Bool) : Bool :=
  isElem (d n, m₀) && isElem (d n, m₁)

/-- Probabilistic polynomial-time Cramer–Shoup key generation with a hash key, for a group family
`d : ℕ → F.Desc` and key length `keyLen` ([CramerShoup2003], Section 6.1, Figure 1): draw a
uniform `keyLen n`-bit hash key `hk`, then generate a key pair over the parameters `(d n, hk)` of
`F.withKey`, sampling approximate uniform exponents via `sampleModNat`. The public key word
encodes `(d n, hk)` and the four group elements; the secret key word is `hk` framed, followed by
the six secret exponents. -/
noncomputable def cramerShoupKeyGenProb (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let hk ← BitString.sampleList (keyLen n)
  let a ← F.withKey.sampleExp n (d n, hk)
  let sk ← F.withKey.sampleCramerShoupSK n (d n, hk)
  let u := F.withKey.smul ((d n, hk), a, F.withKey.encode (d n, hk) (F.withKey.generator (d n, hk)))
  return (F.withKey.encodeCramerShoupPublicKey (d n, hk) u sk,
    encProd encBits encCramerShoupSK (hk, sk))

/-- Probabilistic polynomial-time Cramer–Shoup encryption with associated data, for a group family
`d : ℕ → F.Desc` and a keyed hash `H` ([CramerShoup2003], Section 6.1, Figure 1): read the hash
key from the public key and encrypt over the parameters `(d n, hk)`, sampling the encryption
exponent via `sampleModNat`. -/
noncomputable def cramerShoupADEncryptProb
    {AD : Type} (encAD : AD ↪ List Bool)
    (H : F.withKey.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (n : ℕ) (pk m : List Bool) (ad : AD) : ProbComp (List Bool) := do
  let b ← F.withKey.sampleExp n (d n, cramerShoupPkHashKey pk)
  return F.withKey.encodeCramerShoupEncrypt H (d n, cramerShoupPkHashKey pk)
    (decodeCramerShoupPublicKeyWords (dropDelimited pk)) m (encAD ad) b

/-- Probabilistic polynomial-time Cramer–Shoup encryption with a keyed hash (associated-data-free
specialization `ad = []`). -/
noncomputable def cramerShoupEncryptProb
    (H : F.withKey.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (n : ℕ) (pk m : List Bool) : ProbComp (List Bool) := do
  let b ← F.withKey.sampleExp n (d n, cramerShoupPkHashKey pk)
  return F.withKey.encodeCramerShoupEncrypt H (d n, cramerShoupPkHashKey pk)
    (decodeCramerShoupPublicKeyWords (dropDelimited pk)) m [] b

/-- Deterministic polynomial-time Cramer–Shoup decryption with associated data and a keyed hash,
for `Encryption.cca2ADGameOn`: read the hash key from the secret key and decrypt over the
parameters `(d n, hk)`. -/
def cramerShoupADDecryptOpt
    (H : F.withKey.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (d : ℕ → F.Desc) (n : ℕ) (skBits ct ad : List Bool) : Option (List Bool) :=
  F.withKey.decodeCramerShoup H (F.isElemWithKey isElem) (d n, undelimit skBits)
    (decodeCramerShoupSK (dropDelimited skBits)) ct ad

/-- Deterministic polynomial-time Cramer–Shoup decryption with a keyed hash, for
`Encryption.cca2GameOn` (associated-data-free specialization `ad = []`). -/
def cramerShoupDecryptOpt
    (H : F.withKey.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (d : ℕ → F.Desc) (n : ℕ) (skBits ct : List Bool) : Option (List Bool) :=
  F.cramerShoupADDecryptOpt H isElem d n skBits ct []

/-- `cramerShoupValid` is computable in polynomial time whenever `isElem` and `d` are. -/
theorem computableInPolyTime_cramerShoupValid
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => F.cramerShoupValid isElem d n pk m₀ m₁)
      (encProd encUnary (encProd encBits (encProd encBits encBits))) encBool := by
  realize_ppt [cramerShoupValid]

/-- `cramerShoupKeyGenProb` is uniformly strict PPT whenever `d` and `keyLen` are computable in
polynomial time. -/
theorem isPPTOn_cramerShoupKeyGenProb {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsPPTOn encUnary (encProd encBits encBits) (F.cramerShoupKeyGenProb d keyLen) := by
  realize_ppt [cramerShoupKeyGenProb, sampleCramerShoupSK, sampleCramerShoupPair]

/-- `cramerShoupADEncryptProb` is uniformly strict PPT whenever `H` and `d` are computable in
polynomial time. -/
theorem isPPTOn_cramerShoupADEncryptProb
    {AD : Type} (encAD : AD ↪ List Bool)
    {H : F.withKey.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encAD))) encBits
      (fun ⟨n, pk, m, ad⟩ => F.cramerShoupADEncryptProb encAD H d n pk m ad) := by
  have := F.withKey.computableInPolyTime_encodeCramerShoupEncrypt hH
  realize_ppt [cramerShoupADEncryptProb, cramerShoupPkHashKey]

/-- `cramerShoupEncryptProb` is uniformly strict PPT whenever `H` and `d` are computable in
polynomial time. -/
theorem isPPTOn_cramerShoupEncryptProb
    {H : F.withKey.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ⟨n, pk, m⟩ => F.cramerShoupEncryptProb H d n pk m) := by
  have := F.withKey.computableInPolyTime_encodeCramerShoupEncrypt hH
  realize_ppt [cramerShoupEncryptProb, cramerShoupPkHashKey]

/-- `cramerShoupADDecryptOpt` is computable in polynomial time whenever `H`, `isElem`, and `d`
are. -/
theorem computableInPolyTime_cramerShoupADDecryptOpt
    {H : F.withKey.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    {d : ℕ → F.Desc}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun ⟨n, skBits, ct, ad⟩ => F.cramerShoupADDecryptOpt H isElem d n skBits ct ad)
      (encProd encUnary (encProd encBits (encProd encBits encBits))) (encSilentOption encBits) := by
  have := F.computableInPolyTime_isElemWithKey hisElem
  realize_ppt [cramerShoupADDecryptOpt, decodeCramerShoupSK]

/-- `cramerShoupDecryptOpt` is computable in polynomial time whenever `H`, `isElem`, and `d`
are. -/
theorem computableInPolyTime_cramerShoupDecryptOpt
    {H : F.withKey.Desc × List Bool → List Bool} {isElem : F.Desc × List Bool → Bool}
    {d : ℕ → F.Desc}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun ⟨n, skBits, ct⟩ => F.cramerShoupDecryptOpt H isElem d n skBits ct)
      (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits) := by
  have := F.computableInPolyTime_cramerShoupADDecryptOpt hH hisElem hd
  realize_ppt [cramerShoupDecryptOpt]

/-- The secret key word of `cramerShoupKeyGenProb`: the framed hash key, then the exponents. -/
private theorem encProd_encCramerShoupSK (hk : List Bool) (sk : CramerShoupSK ℕ) :
    encProd encBits encCramerShoupSK (hk, sk) = delimit hk ++ encCramerShoupSK sk :=
  rfl

/-- `cca2ADPhase1Oracle` for `cramerShoupADDecryptOpt` on a generated secret key word agrees with
`cramerShoupPhase1Oracle true` over the parameters `(d n, hk)`. -/
theorem cca2ADPhase1Oracle_cramerShoupADDecryptOpt
    (H : F.withKey.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (d : ℕ → F.Desc) (n : ℕ) (hk : List Bool) (sk : CramerShoupSK ℕ) :
    cca2ADPhase1Oracle encBits (F.cramerShoupADDecryptOpt H isElem d) n
        (encProd encBits encCramerShoupSK (hk, sk)) =
      F.withKey.cramerShoupPhase1Oracle true H (F.isElemWithKey isElem) (d n, hk) sk := by
  rw [encProd_encCramerShoupSK]
  funext req s
  simp only [cca2ADPhase1Oracle, cramerShoupADDecryptOpt, undelimit_delimit_append,
    dropDelimited_delimit_append, decodeCramerShoupSK_encCramerShoupSK, cramerShoupPhase1Oracle,
    cramerShoupPhase1Reply, splitCramerShoupQuery, ↓reduceIte]

/-- `cca2ADPhase2Oracle` for `cramerShoupADDecryptOpt` on a generated secret key word agrees with
`cramerShoupPhase2Oracle true` over the parameters `(d n, hk)`. -/
theorem cca2ADPhase2Oracle_cramerShoupADDecryptOpt
    (H : F.withKey.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (d : ℕ → F.Desc) (n : ℕ) (hk : List Bool) (sk : CramerShoupSK ℕ)
    (ct ad : List Bool) :
    cca2ADPhase2Oracle encBits (F.cramerShoupADDecryptOpt H isElem d) n
        (encProd encBits encCramerShoupSK (hk, sk)) ct ad =
      F.withKey.cramerShoupPhase2Oracle true H (F.isElemWithKey isElem) (d n, hk) sk ct ad := by
  rw [encProd_encCramerShoupSK]
  funext req s
  simp only [cca2ADPhase2Oracle, cramerShoupADDecryptOpt, undelimit_delimit_append,
    dropDelimited_delimit_append, decodeCramerShoupSK_encCramerShoupSK, cramerShoupPhase2Oracle,
    cramerShoupPhase2Reply, splitCramerShoupQuery, ↓reduceIte]
  split_ifs <;> rfl

/-- `cca2Phase1Oracle` for `cramerShoupDecryptOpt` on a generated secret key word agrees with
`cramerShoupPhase1Oracle false` over the parameters `(d n, hk)`. -/
theorem cca2Phase1Oracle_cramerShoupDecryptOpt
    (H : F.withKey.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (d : ℕ → F.Desc) (n : ℕ) (hk : List Bool) (sk : CramerShoupSK ℕ) :
    cca2Phase1Oracle encBits (F.cramerShoupDecryptOpt H isElem d) n
        (encProd encBits encCramerShoupSK (hk, sk)) =
      F.withKey.cramerShoupPhase1Oracle false H (F.isElemWithKey isElem) (d n, hk) sk := by
  rw [encProd_encCramerShoupSK]
  funext req s
  simp only [cca2Phase1Oracle, cramerShoupDecryptOpt, cramerShoupADDecryptOpt,
    undelimit_delimit_append, dropDelimited_delimit_append,
    decodeCramerShoupSK_encCramerShoupSK, cramerShoupPhase1Oracle, cramerShoupPhase1Reply,
    splitCramerShoupQuery, Bool.false_eq_true, ↓reduceIte]

/-- `cca2Phase2Oracle` for `cramerShoupDecryptOpt` on a generated secret key word agrees with
`cramerShoupPhase2Oracle false` over the parameters `(d n, hk)`. -/
theorem cca2Phase2Oracle_cramerShoupDecryptOpt
    (H : F.withKey.Desc × List Bool → List Bool) (isElem : F.Desc × List Bool → Bool)
    (d : ℕ → F.Desc) (n : ℕ) (hk : List Bool) (sk : CramerShoupSK ℕ)
    (ct : List Bool) :
    cca2Phase2Oracle encBits (F.cramerShoupDecryptOpt H isElem d) n
        (encProd encBits encCramerShoupSK (hk, sk)) ct =
      F.withKey.cramerShoupPhase2Oracle false H (F.isElemWithKey isElem) (d n, hk) sk ct [] := by
  rw [encProd_encCramerShoupSK]
  funext req s
  simp only [cca2Phase2Oracle, cramerShoupDecryptOpt, cramerShoupADDecryptOpt,
    undelimit_delimit_append, dropDelimited_delimit_append,
    decodeCramerShoupSK_encCramerShoupSK, cramerShoupPhase2Oracle, cramerShoupPhase2Reply,
    splitCramerShoupQuery, Bool.false_eq_true, ↓reduceIte, BEq.rfl, Bool.and_true]
  split_ifs <;> rfl

/-- Extracting the 4-component public-key word record from `encodeCramerShoupPublicKey`. -/
@[simp]
theorem decodeCramerShoupPublicKeyWords_dropDelimited_encodeCramerShoupPublicKey
    (d : F.Desc) (u : List Bool) (sk : CramerShoupSK ℕ) :
    decodeCramerShoupPublicKeyWords (dropDelimited (F.encodeCramerShoupPublicKey d u sk)) =
      ⟨u, F.encodeProjHashAux d sk.s sk.t u,
        F.encodeProjHashAux d sk.s₁ sk.t₁ u,
        F.encodeProjHashAux d sk.s₂ sk.t₂ u⟩ := by
  simp only [encodeCramerShoupPublicKey, encProd_apply, dropDelimited_delimit_append,
    decodeCramerShoupPublicKeyWords_encCramerShoupPublicKeyWords]

/-- `encodeCramerShoupEncrypt` on the public-key words generated by `skNatOfZMod` agrees with
`cramerShoupPublicKey`. -/
theorem encodeCramerShoupEncrypt_skNatOfZMod
    (H : F.Desc × List Bool → List Bool) (d : F.Desc)
    (α σ τ σ₁ τ₁ σ₂ τ₂ : ZMod (F.order d)) (m ad : List Bool) (b : ℕ) :
    let u := F.encode d (α • F.generator d)
    let sk := F.skNatOfZMod d σ τ σ₁ τ₁ σ₂ τ₂
    let pkVal := F.cramerShoupPublicKey d α σ τ σ₁ τ₁ σ₂ τ₂
    F.encodeCramerShoupEncrypt H d
      ⟨u, F.encodeProjHashAux d sk.s sk.t u,
        F.encodeProjHashAux d sk.s₁ sk.t₁ u,
        F.encodeProjHashAux d sk.s₂ sk.t₂ u⟩ m ad b =
      F.encodeCramerShoupEncrypt H d (pkVal.map (F.encode d)) m ad (b : ZMod (F.order d)).val := by
  simp only [skNatOfZMod, encodeProjHashAux_encode, ZMod.natCast_zmod_val, CramerShoupPublicKey.map,
    cramerShoupPublicKey, projHash2Aux, encodeCramerShoupEncrypt, F.smul_encode, F.add_encode]


end Cslib.Crypto.PrimeOrderGroupFamily
