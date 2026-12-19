/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Init
public import CslibFrontier.Crypto.Protocols.UC.Functionality.DuplexChannel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchange

/-!
# Sampled-setup UC Diffie–Hellman key exchange: definitions

This module defines the ideal functionality, hybrid protocol, composed real-world protocol, and
dummy-adversary simulator for two-party Diffie–Hellman key exchange over a two-direction
authenticated channel (`fauthDuplex`) with a **sampled group setup** `gen : ℕ → ProbComp F.Desc`
over a `DecodablePrimeOrderGroupFamily` `F`.

Sampling `d ← gen κ` at initialization (rather than fixing a deterministic sequence `desc : ℕ →
F.Desc`) matches `PrimeOrderGroupFamily.DDH (fun n => (gen n).eval)` and avoids the fixed-parameter
DDH vacuity where constant setups fail DDH. The parameter-free duplex channel
`fauthDuplex (fun _ _ => true)` carries arbitrary bit-strings; each honest party validates the
received peer share against `F.isElem (d, w)` (equivalently `F.decode d w`) before computing the
shared Diffie–Hellman key.

This is an original construction of this library adapted from Canetti and Krawczyk (*Universally
Composable Notions of Key Exchange and Secure Channels*, 2002) and [KatzLindell2020],
Construction 11.2, for the static-corruption pull-based execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`. It is not a literal transcription of either
source. Key conventions:

* *Sampled setup.* Both `fkeGroup F gen` and `dhProtocol F gen` draw `d ← gen κ` at `init` and
  expose `d` on the party port (`KeGroupInput.params`) and network/backdoor port (`some d` on
  `dhProtocol`'s own network port, and `KeGroupStatus.desc` on `fkeGroup`'s backdoor).
* *Fair-coin exponent sampling.* Honest parties and the simulator draw exponents via
  `PrimeOrderGroupFamily.sampleExp` (stored reduced modulo `F.order d`), while `fkeGroup` draws an
  exact uniform group key `uniformKey F d` when `C = ∅`.
* *Lazy simulator exponent draw.* Because `dhSim F` receives `d` only when querying `fkeGroup`'s
  backdoor, it draws its pair of exponents on its first duplex-channel activation after observing
  `d`, keeping `dhSim F` independent of `gen`.
* *Scope.* Exact corrupted-case simulation (`Corrupted.lean`), the concrete all-honest DDH
  reduction (`Reduction.lean`), strict-PPT certificates (`Certificates.lean`), and the
  `Computational.EmulatesOn` realization theorem (`Realize.lean`) are proved in sibling modules
  under `DHKeyExchange/` (#8377 / #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.uniformKey`, `Cslib.Crypto.Protocols.UC.shareWord`,
  `Cslib.Crypto.Protocols.UC.deriveKey`: group-element key sampling, public-share encoding, and
  validated Diffie–Hellman key derivation.
* `Cslib.Crypto.Protocols.UC.KeGroupInput`, `Cslib.Crypto.Protocols.UC.KeGroupStatus`,
  `Cslib.Crypto.Protocols.UC.KeGroupState`, `Cslib.Crypto.Protocols.UC.fkeGroup`: sampled-setup
  ideal key exchange functionality.
* `Cslib.Crypto.Protocols.UC.DhState`, `Cslib.Crypto.Protocols.UC.dhProtocol`,
  `Cslib.Crypto.Protocols.UC.dhReal`: the Diffie–Hellman hybrid protocol and its composition with
  `fauthDuplex (fun _ _ => true)` via `UC.compose`.
* `Cslib.Crypto.Protocols.UC.DhExps`, `Cslib.Crypto.Protocols.UC.DhSimState`,
  `Cslib.Crypto.Protocols.UC.dhSim`: the dummy-adversary simulator.

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002: two-party UC key exchange over authenticated channels.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: the UC framework.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 11.2: Diffie–Hellman key exchange with sampled group parameters.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

attribute [dhke_simps]
  DuplexState.get_zero DuplexState.get_one DuplexState.set_zero DuplexState.set_one
  DuplexState.get_set_self DuplexState.get_set_of_ne DuplexState.secParam_set
  DuplexState.set_get_self AuthSlot.release_msg

/-! ### Group-word helpers -/

/-- Sample an exact uniform element of `F.Carrier d` encoded as a bit-string via `F.encode d`. -/
noncomputable def uniformKey (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    ProbComp (List Bool) := do
  let c ← ProbComp.uniform (ZMod (F.order d))
  return F.encode d (c • F.generator d)

/-- Encoded Diffie–Hellman public share corresponding to exponent `x` in group `d`. -/
def shareWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (x : ℕ) : List Bool :=
  F.smul (d, x, F.encode d (F.generator d))

/-- Validated Diffie–Hellman key derivation on word `w`: returns `some (F.smul (d, e, w))` when
`w` is a canonical encoding of an element of `F.Carrier d`, and `none` otherwise. -/
def deriveKey (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : ℕ) (w : List Bool) :
    Option (List Bool) :=
  if F.isElem (d, w) then some (F.smul (d, e, w)) else none

/-- `shareWord` encodes `(x : ZMod (F.order d)) • F.generator d`. -/
theorem shareWord_eq_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (x : ℕ) :
    shareWord F d x = F.encode d ((x : ZMod (F.order d)) • F.generator d) :=
  F.smul_encode d x (F.generator d)

/-- Reducing an exponent modulo `F.order d` does not change `shareWord`. -/
@[simp, dhke_simps]
theorem shareWord_mod (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (x : ℕ) :
    shareWord F d (x % F.order d) = shareWord F d x := by
  simp only [shareWord_eq_encode, ZMod.natCast_mod]

/-- `deriveKey` agrees with decoding `w` via `F.decode d`, scaling by `e`, and re-encoding. -/
theorem deriveKey_eq_decode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : ℕ)
    (w : List Bool) :
    deriveKey F d e w =
      (F.decode d w).map fun peer => F.encode d ((e : ZMod (F.order d)) • peer) := by
  cases hdec : F.decode d w with
  | none =>
    simp only [deriveKey, DecodablePrimeOrderGroupFamily.isElem, hdec]
    rfl
  | some peer =>
    have hw : w = F.encode d peer := F.encode_eq_of_decode_eq_some hdec
    subst hw
    simp only [deriveKey, F.isElem_encode, ↓reduceIte, F.smul_encode, Option.map_some]

/-- Reducing an exponent modulo `F.order d` does not change `deriveKey`. -/
@[simp, dhke_simps]
theorem deriveKey_mod (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : ℕ)
    (w : List Bool) : deriveKey F d (e % F.order d) w = deriveKey F d e w := by
  simp only [deriveKey_eq_decode, ZMod.natCast_mod]

/-- Every key returned by `deriveKey` is a valid encoded element of `F.Carrier d`. -/
theorem isElem_of_deriveKey_eq_some (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : ℕ)
    {w k : List Bool} (hk : deriveKey F d e w = some k) : F.isElem (d, k) = true := by
  rw [deriveKey_eq_decode] at hk
  rcases Option.map_eq_some_iff.mp hk with ⟨peer, -, rfl⟩
  exact F.isElem_encode d _

/-- Deriving a key with exponent `e₁` from the peer's public share for `e₂` encodes
`((e₁ : ZMod q) * e₂) • g`. -/
@[dhke_simps]
theorem deriveKey_shareWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e₁ e₂ : ℕ) :
    deriveKey F d e₁ (shareWord F d e₂) =
      some (F.encode d (((e₁ : ZMod (F.order d)) * (e₂ : ZMod (F.order d))) • F.generator d)) := by
  rw [deriveKey_eq_decode, shareWord_eq_encode, F.decode_encode, Option.map_some, smul_smul]

/-! ### Sampled-setup ideal key exchange `fkeGroup` -/

/-- Party inputs to `fkeGroup` and `dhProtocol`: observe the sampled group description (`params`),
or initiate/poll the key exchange (`key`). -/
inductive KeGroupInput : Type
  /-- Read the sampled public group description `d` without recording a key request. -/
  | params
  /-- Record a key request (sending the party's share on first call) and poll for the key. -/
  | key
  deriving DecidableEq, Repr

/-- Backdoor reply of `fkeGroup`: the sampled group description together with both parties' key
request flags. -/
structure KeGroupStatus (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- The group description sampled at initialization. -/
  desc : F.Desc
  /-- Whether party `0` has issued `KeGroupInput.key`. -/
  req0 : Bool
  /-- Whether party `1` has issued `KeGroupInput.key`. -/
  req1 : Bool

/-- Whether party `i` has requested a key according to status `st`. -/
def KeGroupStatus.req {F : DecodablePrimeOrderGroupFamily} (st : KeGroupStatus F) (i : Fin 2) :
    Bool :=
  if i = 0 then st.req0 else st.req1

/-- Party `0` request flag projection on `KeGroupStatus`. -/
@[simp, dhke_simps]
theorem KeGroupStatus.req_zero {F : DecodablePrimeOrderGroupFamily} (st : KeGroupStatus F) :
    st.req 0 = st.req0 := rfl

/-- Party `1` request flag projection on `KeGroupStatus`. -/
@[simp, dhke_simps]
theorem KeGroupStatus.req_one {F : DecodablePrimeOrderGroupFamily} (st : KeGroupStatus F) :
    st.req 1 = st.req1 := rfl

/-- State of the sampled-setup ideal key exchange `fkeGroup`: the sampled group description `desc`
paired with the reusable session state `ke : KeState` from
`CslibFrontier/Crypto/Protocols/UC/Functionality/KeyExchange.lean`. -/
structure KeGroupState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- The group description sampled at initialization. -/
  desc : F.Desc
  /-- Underlying key-exchange flags, key, and delivery state. -/
  ke : KeState

/-- Whether party `i` has requested a key in `KeGroupState`. -/
def KeGroupState.req {F : DecodablePrimeOrderGroupFamily} (s : KeGroupState F) (i : Fin 2) :
    Bool :=
  if i = 0 then s.ke.req0 else s.ke.req1

/-- Party `0` request flag projection on `KeGroupState`. -/
@[simp, dhke_simps]
theorem KeGroupState.req_zero {F : DecodablePrimeOrderGroupFamily} (s : KeGroupState F) :
    s.req 0 = s.ke.req0 := rfl

/-- Party `1` request flag projection on `KeGroupState`. -/
@[simp, dhke_simps]
theorem KeGroupState.req_one {F : DecodablePrimeOrderGroupFamily} (s : KeGroupState F) :
    s.req 1 = s.ke.req1 := rfl

/-- The status summary returned on every backdoor query of `fkeGroup`. -/
def KeGroupState.toStatus {F : DecodablePrimeOrderGroupFamily} (s : KeGroupState F) :
    KeGroupStatus F :=
  { desc := s.desc, req0 := s.ke.req0, req1 := s.ke.req1 }

/-- `toStatus` preserves `desc`. -/
@[simp, dhke_simps]
theorem KeGroupState.toStatus_desc {F : DecodablePrimeOrderGroupFamily} (s : KeGroupState F) :
    s.toStatus.desc = s.desc := rfl

/-- `toStatus.req` agrees with `KeGroupState.req`. -/
@[simp, dhke_simps]
theorem KeGroupState.toStatus_req {F : DecodablePrimeOrderGroupFamily} (s : KeGroupState F)
    (i : Fin 2) : s.toStatus.req i = s.req i := by
  fin_cases i <;> rfl

/-- Pure step of `fkeGroup` on input `x` of party `i`, delegating `KeGroupInput.key` to
`KeState.input`. -/
def KeGroupState.input {F : DecodablePrimeOrderGroupFamily} (i : Fin 2) (x : KeGroupInput)
    (s : KeGroupState F) : Option (F.Desc ⊕ List Bool) × KeGroupState F :=
  match x with
  | .params => (some (.inl s.desc), s)
  | .key =>
    let (out, ke₁) := KeState.input i s.ke
    (Sum.inr <$> out, { s with ke := ke₁ })

/-- `KeGroupState.input` on `.key` preserves `desc`. -/
@[simp, dhke_simps]
theorem KeGroupState.input_key_desc {F : DecodablePrimeOrderGroupFamily} (i : Fin 2)
    (s : KeGroupState F) : (KeGroupState.input i .key s).2.desc = s.desc := rfl

/-- Any already-set key-request flag remains set after a `KeGroupInput.key` step by either
party. -/
theorem KeGroupState.req_input_key_of_req {F : DecodablePrimeOrderGroupFamily}
    (s : KeGroupState F) (i k : Fin 2) (h : s.req k = true) :
    (KeGroupState.input i .key s).2.req k = true := by
  fin_cases i <;> fin_cases k <;>
    simp_all [KeGroupState.input, KeState.input, KeState.setReq, KeGroupState.req]

/-- Pure step of `fkeGroup` on backdoor query `q : KeBackdoor`, delegating flag and write-once
delivery/key rules to `KeState.backdoor` with domain `fun _ k => F.isElem (s.desc, k)`. -/
def KeGroupState.backdoor (F : DecodablePrimeOrderGroupFamily) (q : KeBackdoor)
    (s : KeGroupState F) : KeGroupStatus F × KeGroupState F :=
  let ((req0, req1), ke₁) := KeState.backdoor (fun _ k => F.isElem (s.desc, k)) q s.ke
  ({ desc := s.desc, req0, req1 }, { s with ke := ke₁ })

private theorem KeGroupState.backdoor_preserves (F : DecodablePrimeOrderGroupFamily)
    (q : KeBackdoor) (s : KeGroupState F) :
    let ke' := (KeGroupState.backdoor F q s).2.ke
    ke'.external = s.ke.external ∧ ke'.req0 = s.ke.req0 ∧ ke'.req1 = s.ke.req1 := by
  cases q with
  | status => exact ⟨rfl, rfl, rfl⟩
  | deliver i =>
    dsimp only [KeGroupState.backdoor, KeState.backdoor]
    split_ifs <;> fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  | setKey _ =>
    dsimp only [KeGroupState.backdoor, KeState.backdoor]
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- `KeGroupState.backdoor` preserves `desc`. -/
@[simp, dhke_simps]
theorem KeGroupState.backdoor_desc (F : DecodablePrimeOrderGroupFamily) (q : KeBackdoor)
    (s : KeGroupState F) : (KeGroupState.backdoor F q s).2.desc = s.desc := rfl

/-- `KeGroupState.backdoor` preserves `ke.external`. -/
@[simp, dhke_simps]
theorem KeGroupState.backdoor_external (F : DecodablePrimeOrderGroupFamily) (q : KeBackdoor)
    (s : KeGroupState F) : (KeGroupState.backdoor F q s).2.ke.external = s.ke.external :=
  (KeGroupState.backdoor_preserves F q s).1

/-- `KeGroupState.backdoor` preserves `ke.req0`. -/
@[simp, dhke_simps]
theorem KeGroupState.backdoor_req0 (F : DecodablePrimeOrderGroupFamily) (q : KeBackdoor)
    (s : KeGroupState F) : (KeGroupState.backdoor F q s).2.ke.req0 = s.ke.req0 :=
  (KeGroupState.backdoor_preserves F q s).2.1

/-- `KeGroupState.backdoor` preserves `ke.req1`. -/
@[simp, dhke_simps]
theorem KeGroupState.backdoor_req1 (F : DecodablePrimeOrderGroupFamily) (q : KeBackdoor)
    (s : KeGroupState F) : (KeGroupState.backdoor F q s).2.ke.req1 = s.ke.req1 :=
  (KeGroupState.backdoor_preserves F q s).2.2

/-- Two-party ideal key exchange with sampled group parameters `gen : ℕ → ProbComp F.Desc`. At
initialization it draws `d ← gen κ`; if `C = ∅` it also draws an exact uniform group element via
`uniformKey F d`, otherwise the adversary may set a valid encoded element (`F.isElem (d, k)`) once
via `KeBackdoor.setKey`. Both parties (`KeGroupInput.params`) and the adversary/simulator (via
`KeGroupStatus.desc` on every backdoor reply) can observe `d`.

This is an original construction of this library adapted from Canetti and Krawczyk (2002) and
`Cslib.Crypto.Protocols.UC.fke`, not a transcription of a published definition. -/
noncomputable def fkeGroup (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) :
    IdealFunctionality 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F) where
  State := KeGroupState F
  init κ C := do
    let d ← gen κ
    if C = ∅ then
      let k ← uniformKey F d
      return { desc := d, ke := { secParam := κ, external := false, key := some k } }
    else
      return { desc := d, ke := { secParam := κ, external := true, key := none } }
  onInput i x s := pure (KeGroupState.input i x s)
  onBackdoor q s := pure (KeGroupState.backdoor F q s)

/-! ### Diffie–Hellman protocol over `fauthDuplex` -/

/-- Network query type of `dhReal`: read the sampled group parameters (`Sum.inl ()`), or send a
corruption-routed query to the `fauthDuplex` subroutine (`Sum.inr q`). -/
abbrev DhNetQ : Type := Unit ⊕ RoutedNetQ 2 AuthInput DuplexBackdoor

/-- Network reply type of `dhReal`. Wrapping `F.Desc` in `Option` keeps the simulator total
without assuming `Inhabited F.Desc`. -/
abbrev DhNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  Option F.Desc ⊕ RoutedNetR (List Bool) (Option (List Bool))

/-- Corruption-routed network queries exposed by `dhReal`. -/
abbrev DhRealQ : Type := RoutedNetQ 2 KeGroupInput DhNetQ

/-- Corruption-routed network replies exposed by `dhReal`. -/
abbrev DhRealR (F : DecodablePrimeOrderGroupFamily) : Type :=
  RoutedNetR (F.Desc ⊕ List Bool) (DhNetR F)

/-- Corruption-routed network queries of `fkeGroup`. -/
abbrev KeGroupNetQ : Type := RoutedNetQ 2 KeGroupInput KeBackdoor

/-- Corruption-routed network replies of `fkeGroup`. -/
abbrev KeGroupNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  RoutedNetR (F.Desc ⊕ List Bool) (KeGroupStatus F)

/-- A pair of private Diffie–Hellman exponents, one per party. -/
structure DhExps : Type where
  /-- Party `0`'s exponent. -/
  exp0 : ℕ
  /-- Party `1`'s exponent. -/
  exp1 : ℕ
  deriving DecidableEq, Repr

/-- Select party `i`'s exponent from `DhExps`. -/
def DhExps.get (e : DhExps) (i : Fin 2) : ℕ :=
  if i = 0 then e.exp0 else e.exp1

/-- Party `0` exponent projection on `DhExps`. -/
@[simp, dhke_simps]
theorem DhExps.get_zero (e : DhExps) : e.get 0 = e.exp0 := rfl

/-- Party `1` exponent projection on `DhExps`. -/
@[simp, dhke_simps]
theorem DhExps.get_one (e : DhExps) : e.get 1 = e.exp1 := rfl

/-- State of the Diffie–Hellman hybrid protocol `dhProtocol`. -/
structure DhState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- The group description sampled at session initialization. -/
  desc : F.Desc
  /-- Both parties' private exponents (reduced modulo `F.order desc` at initialization). -/
  exps : DhExps
  /-- Whether party `0` has already submitted its public share to `fauthDuplex`. -/
  started0 : Bool := false
  /-- Whether party `1` has already submitted its public share to `fauthDuplex`. -/
  started1 : Bool := false

/-- Whether party `i` has already submitted its public share. -/
def DhState.started {F : DecodablePrimeOrderGroupFamily} (s : DhState F) (i : Fin 2) : Bool :=
  if i = 0 then s.started0 else s.started1

/-- Party `0` started flag projection on `DhState`. -/
@[simp, dhke_simps]
theorem DhState.started_zero {F : DecodablePrimeOrderGroupFamily} (s : DhState F) :
    s.started 0 = s.started0 := rfl

/-- Party `1` started flag projection on `DhState`. -/
@[simp, dhke_simps]
theorem DhState.started_one {F : DecodablePrimeOrderGroupFamily} (s : DhState F) :
    s.started 1 = s.started1 := rfl

/-- Mark party `i` as having submitted its public share. -/
def DhState.setStarted {F : DecodablePrimeOrderGroupFamily} (s : DhState F) (i : Fin 2) :
    DhState F :=
  if i = 0 then { s with started0 := true } else { s with started1 := true }

/-- Two-party Diffie–Hellman hybrid protocol over an authenticated duplex channel
(`fauthDuplex (fun _ _ => true)`), using sampled group parameters `d ← gen κ` and fair-coin
exponents from `PrimeOrderGroupFamily.sampleExp`.

Corrupted parties run no protocol code (`none`). Honest party `i` returns `some (.inl d)` on
`KeGroupInput.params`; on `KeGroupInput.key`, it submits `shareWord F d (s.exps.get i)` on its
first activation, polls its peer's slot, validates the received word via `deriveKey` (i.e.,
`F.isElem (d, w)` / `F.decode d w`), and returns `Sum.inr k` once a valid peer share has been
released. The protocol's own network port returns `some d`. -/
noncomputable def dhProtocol (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) :
    HybridProtocol 2 KeGroupInput (F.Desc ⊕ List Bool) Unit (Option F.Desc) AuthInput (List Bool) :=
  fun κ C =>
    { State := DhState F
      init := do
        let d ← gen κ
        let x0 ← F.sampleExp κ d
        let x1 ← F.sampleExp κ d
        return {
          desc := d
          exps := { exp0 := x0 % F.order d, exp1 := x1 % F.order d } }
      handle
        | .inl (i, x) => fun s =>
            if i ∈ C then pure ((none : Option (F.Desc ⊕ List Bool)), s)
            else match x with
              | .params => pure (some (.inl s.desc), s)
              | .key =>
                let e := s.exps.get i
                if !s.started i then do
                  let _ ← ProbOracleComp.query (spec := partySpec 2 AuthInput (List Bool))
                    (i, .send (shareWord F s.desc e))
                  let r ← ProbOracleComp.query (spec := partySpec 2 AuthInput (List Bool))
                    (i, .recv)
                  pure (Sum.inr <$> r.bind (deriveKey F s.desc e), s.setStarted i)
                else do
                  let r ← ProbOracleComp.query (spec := partySpec 2 AuthInput (List Bool))
                    (i, .recv)
                  pure (Sum.inr <$> r.bind (deriveKey F s.desc e), s)
        | .inr () => fun s => pure (some s.desc, s) }

/-- The real-world Diffie–Hellman protocol obtained by composing `dhProtocol F gen` with the
parameter-free two-direction authenticated channel `fauthDuplex (fun _ _ => true)`. -/
noncomputable abbrev dhReal (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) :
    Protocol 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) :=
  compose (dhProtocol F gen) (fauthDuplex fun _ _ => true).toProtocol

/-! ### Dummy-adversary simulator `dhSim` -/

/-- State of `dhSim`: lazily sampled exponents (drawn once upon the first duplex-channel query
after learning `d` from `fkeGroup`) and a local copy of `fauthDuplex (fun _ _ => true)`. -/
structure DhSimState : Type where
  /-- The sampled private exponents, once drawn after observing `d`. -/
  exps : Option DhExps := none
  /-- Local copy of the two-direction authenticated channel. -/
  auth : DuplexState
  deriving DecidableEq, Repr

/-- Obtain reduced exponents modulo `F.order d`: reuse stored exponents if already sampled, else
draw both via `PrimeOrderGroupFamily.sampleExp`. -/
noncomputable def dhResolveExps (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc) :
    Option DhExps → ProbComp DhExps
  | some e => pure { exp0 := e.exp0 % F.order d, exp1 := e.exp1 % F.order d }
  | none => do
    let x0 ← F.sampleExp κ d
    let x1 ← F.sampleExp κ d
    return { exp0 := x0 % F.order d, exp1 := x1 % F.order d }

/-- Populate any empty honest slot in `auth` whose party has requested a key in `st`. -/
def dhSyncAuth (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (st : KeGroupStatus F)
    (e : DhExps) (auth : DuplexState) : DuplexState :=
  let syncOne (i : Fin 2) (a : DuplexState) : DuplexState :=
    if i ∉ C ∧ st.req i then
      a.set i ((a.get i).submit (fun _ => true) (shareWord F st.desc (e.get i)))
    else a
  syncOne 1 (syncOne 0 auth)

/-- `dhSyncAuth` preserves the security parameter `secParam`. -/
@[simp, dhke_simps]
theorem dhSyncAuth_secParam (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (st : KeGroupStatus F) (e : DhExps) (auth : DuplexState) :
    (dhSyncAuth F C st e auth).secParam = auth.secParam := by
  dsimp only [dhSyncAuth]
  split_ifs <;> simp

/-- Reading slot `i` after `dhSyncAuth`: corrupted slots are unchanged, while honest slots with
`st.req i = true` submit `shareWord F st.desc (e.get i)`. -/
theorem dhSyncAuth_get (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (st : KeGroupStatus F) (e : DhExps) (auth : DuplexState) (i : Fin 2) :
    (dhSyncAuth F C st e auth).get i =
      if i ∉ C ∧ st.req i then
        (auth.get i).submit (fun _ => true) (shareWord F st.desc (e.get i))
      else auth.get i := by
  dsimp only [dhSyncAuth]
  fin_cases i <;> split_ifs <;> simp_all

/-- Backdoor calls that synchronize `fkeGroup` with `auth`: for each honest party `j` whose peer's
slot `1 - j` is released, either set the derived key (when `1 - j ∈ C` submitted a valid group
element) and deliver to `j`, or deliver the ideal key to `j` (when both parties are honest). Every
call is idempotent, and at most two calls are emitted in total. -/
def dhFlushBackdoor (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (e : DhExps) (auth : DuplexState) : List KeBackdoor :=
  let forParty (j : Fin 2) : List KeBackdoor :=
    let i : Fin 2 := 1 - j
    let slot := auth.get i
    if j ∉ C ∧ slot.released then
      if i ∈ C then
        match slot.msg.bind (deriveKey F d (e.get j)) with
        | some k => [.setKey k, .deliver j]
        | none => []
      else [.deliver j]
    else []
  forParty 0 ++ forParty 1

/-- Issue a list of `KeBackdoor` queries on the routed network port of `fkeGroup`, discarding
replies. -/
def dhCallBackdoors (F : DecodablePrimeOrderGroupFamily) (qs : List KeBackdoor) :
    ProbOracleComp (netSpec KeGroupNetQ (KeGroupNetR F)) Unit :=
  queryNetAll (qs.map Sum.inr)

/-- Ideal-world dummy-adversary simulator for `dhReal` against `fkeGroup`: independent of the
parameter sampler `gen`. It reads the sampled description `d` and request flags from `fkeGroup`'s
backdoor, lazily draws exponents via `PrimeOrderGroupFamily.sampleExp` on its first duplex-channel
query, runs a local copy of `fauthDuplex (fun _ _ => true)`, and flushes valid corrupted shares to
`fkeGroup` via `KeBackdoor.setKey` and `KeBackdoor.deliver`. -/
noncomputable def dhSim (F : DecodablePrimeOrderGroupFamily) :
    Adversary 2 DhRealQ (DhRealR F) KeGroupNetQ (KeGroupNetR F) :=
  fun κ C =>
    { State := DhSimState
      init := pure { auth := { secParam := κ } }
      handle
        | .inl _ => fun s => pure (.inl none, s)
        | .inr (.inl ()) => fun s => do
            match ← queryNet (.inr .status) with
            | .inl _ => pure (.inr (.inl none), s)
            | .inr st => pure (.inr (.inl (some st.desc)), s)
        | .inr (.inr a) => fun s => do
            match ← queryNet (.inr .status) with
            | .inl _ => pure (.inr (.inr (.inl none)), s)
            | .inr st =>
              let e ← ProbOracleComp.sample (dhResolveExps F κ st.desc s.exps)
              let auth₁ := dhSyncAuth F C st e { s.auth with secParam := κ }
              let step := DuplexState.routed (fun _ _ => true) C a auth₁
              dhCallBackdoors F (dhFlushBackdoor F C st.desc e step.2)
              pure (.inr (.inr step.1), { exps := some e, auth := step.2 }) }

end Cslib.Crypto.Protocols.UC
