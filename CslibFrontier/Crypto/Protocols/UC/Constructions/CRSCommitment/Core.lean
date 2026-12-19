/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CRS
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Foundations.Data.ZMod.Basic

/-!
# Dual-Mode DDH UC Bit Commitment Core in the `F_crs`-Hybrid Model

This module defines the standard-model Dual-Mode DDH bit-commitment protocol (taking design
inspiration from dual-mode encryption in Peikert–Vaikuntanathan–Waters (2008, §5.2) and
Damgård–Nielsen (2002)) in the single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid model
against `Cslib.Crypto.Protocols.UC.fcom` (`fcomVal 0 Bool`), together with its unified
dummy-adversary simulator `crsCommitSim`, algebraic correctness/extraction/equivocation lemmas,
and the fixed-CRS execution machine `fixedCRSMachine` (#8377).

Honest completeness, exact both-corrupt simulation (`0 ∈ C ∧ 1 ∈ C`), and unconditional
corrupt-committer statistical binding (`0 ∈ C ∧ 1 ∉ C`, advantage at most
`(F.order (d κ))⁻¹ + 1 / 2 ^ κ`) are proved in
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Binding`. The concrete
honest-committer DDH advantage bound (`0 ∉ C`) and its DDH distinguisher kernel `fixedCRSRun` are
proved in `CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security`. The strict-PPT
word-model certificates of `crsCommitSim` are in
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Certificates`; the certificate of
`fixedCRSRun` and the emulation theorem for `Computational.EmulatesOn` are in
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize` (#5293, #8377).

## Modelling notes

* **Authenticated `0 → 1` channel (`(F_crs, F_auth)`-hybrid semantics)**: When committer `0` is
  honest (`0 ∉ C`), `crsCommitHybrid` accepts `deliverCommit c` only for the commit message `c`
  posted by party `0` and accepts `deliverOpen o` only for the opening `o` posted by party `0`.
  This models an authenticated `0 → 1` channel without altering `corruptRouter`.
* **Single-session local `F_crs` and static corruptions**: The protocol is
  `compose (crsCommitHybrid F d) (fcrs 2 (crsSample F d)).toProtocol` in the static-corruption
  single-session UC framework of `CslibFrontier.Crypto.Protocols.UC.Execution`. Unlike
  Canetti–Fischlin ([CanettiFischlin2001], CRS model and Section 2.2, Figure 2), `fcrs` initializes
  eagerly in one implicit session with a pullable backdoor, and `fcom` uses simulator-driven
  `deliverCommit` / `deliverOpen` delivery (with premature `deliverOpen` leaving the state
  unchanged). Global or reusable CRS setup and adaptive corruptions are out of scope.
* **Approximate exponent sampling**: Both `crsSample` and the protocol/simulator draw exponents via
  `PrimeOrderGroupFamily.sampleExp` (using `ProbComp.sampleModNat` over fair coins), accounting
  explicitly for the `1 / 2 ^ κ` statistical distance per draw.
* **Receipt irreversibility**: `CRSReceiverState` keeps `.committed c` on an invalid
  `deliverOpen` so `some .receipt` is never retracted (matching `fcom`).
* **Length clamping**: `crsCommitSim` applies `sanitizeSimState` on every `handle` entry and exit,
  and `fixedCRSMachineWith` clamps CRS and commitment/opening replies on all states. The
  word-model strict-PPT, reply-bound and state-bound certificates rest on this (#8377).

## Main definitions

* `Cslib.Crypto.Protocols.UC.CRSTriple`, `Cslib.Crypto.Protocols.UC.clampCRS`,
  `Cslib.Crypto.Protocols.UC.crsOfExponents`: shared dual-mode CRS primitives re-exported from
  `CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS` (with
  `Cslib.Crypto.Protocols.UC.clampCRS_crsOfExponents`).
* `Cslib.Crypto.Protocols.UC.CRSCommitMsg`, `Cslib.Crypto.Protocols.UC.CRSOpenMsg`,
  `Cslib.Crypto.Protocols.UC.CRSReceiverState`,
  `Cslib.Crypto.Protocols.UC.crsSample`, `Cslib.Crypto.Protocols.UC.dualModeCommit`,
  `Cslib.Crypto.Protocols.UC.dualModeVerify`, `Cslib.Crypto.Protocols.UC.dualModeExtract`:
  Dual-Mode DDH commitment records and primitives.
* `Cslib.Crypto.Protocols.UC.crsCommitHybridAt`, `Cslib.Crypto.Protocols.UC.crsCommitHybrid`,
  `Cslib.Crypto.Protocols.UC.crsCommitProtocol`: the `F_crs`-hybrid UC bit-commitment protocol.
* `Cslib.Crypto.Protocols.UC.CRSSimCommit`, `Cslib.Crypto.Protocols.UC.CRSSimRec`,
  `Cslib.Crypto.Protocols.UC.CRSSimState`, `Cslib.Crypto.Protocols.UC.sanitizeSimState`,
  `Cslib.Crypto.Protocols.UC.crsCommitSim`: the unified dummy-adversary simulator for all static
  corruption sets `C ⊆ Fin 2`.
* `Cslib.Crypto.Protocols.UC.fixedCRSMachineWith`, `Cslib.Crypto.Protocols.UC.fixedCRSMachine`:
  fixed-CRS execution machines.

## Main results

* `Cslib.Crypto.Protocols.UC.dualModeVerify_dualModeCommit`,
  `Cslib.Crypto.Protocols.UC.dualModeExtract_eq_some_of_verify`,
  `Cslib.Crypto.Protocols.UC.dualModeVerify_bit_eq_of_nonDDH`,
  `Cslib.Crypto.Protocols.UC.dualModeCommit_equivocate`: algebraic completeness, verified-opening
  extraction and unconditional bit binding on non-DDH CRSs (`verified opening → matching
  extraction`, not the converse), and algebraic equivocation equality on DDH CRSs (not
  computational hiding).
* `Cslib.Crypto.Protocols.UC.sanitizeSimState_idem`,
  `Cslib.Crypto.Protocols.UC.sanitizeSimState_eq_self`: sanitization idempotence and
  fixed-point lemmas.

## Registered attributes

* `crs_commit_simps`: domain `simp` set for `CRSCommitment` evaluation, clamping, and
  ideal-oracle stepping equations.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: CRS model
  ($\mathcal{F}_{\mathrm{crs}}$) and Section 2.2, Figure 2 ($\mathcal{F}_{\mathrm{com}}$, p. 10 in
  Cryptology ePrint Archive, Report 2001/055).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH context for the dual-mode design).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto

/-! ### Types, length bounds, CRS sampler, and Dual-Mode DDH primitives -/

/-- Word encoding of a Dual-Mode DDH commitment `(c₁, c₂)`. -/
structure CRSCommitMsg : Type where
  /-- First commitment component `c₁ = r • g + b • u`. -/
  c₁ : List Bool
  /-- Second commitment component `c₂ = r • h + b • v`. -/
  c₂ : List Bool
  deriving DecidableEq, Repr

/-- Opening message `(bit, rand)` for a Dual-Mode DDH bit commitment. -/
structure CRSOpenMsg : Type where
  /-- Committed bit. -/
  bit : Bool
  /-- Commitment randomness exponent (canonical openings satisfy `rand < F.order desc`). -/
  rand : ℕ
  deriving DecidableEq, Repr

/-- Local state of honest receiver `1`. Unlike `PlainCommitmentScheme`'s `ReceiverState.finished
none`, an invalid `deliverOpen` keeps `.committed c` so `some .receipt` is never retracted. -/
inductive CRSReceiverState : Type
  /-- Waiting for the commitment message. -/
  | waiting
  /-- Received commitment `c`; outputs `some .receipt` until a valid opening arrives. -/
  | committed (c : CRSCommitMsg)
  /-- Accepted a valid opening for bit `b`. -/
  | opened (b : Bool)
  deriving DecidableEq, Repr

/-- Direct network queries of `crsCommitHybrid`. -/
abbrev CRSCommitNetQ : Type := PlainNetQ CRSCommitMsg CRSOpenMsg

/-- Direct network replies of `crsCommitHybrid`. -/
abbrev CRSCommitNetR : Type := PlainNetR CRSCommitMsg CRSOpenMsg

/-- Full network queries of `crsCommitProtocol` (commitment channel plus routed `fcrs` port). -/
abbrev CRSCommitFullNetQ : Type := CRSCommitNetQ ⊕ RoutedNetQ 2 Unit Unit

/-- Full network replies of `crsCommitProtocol` (commitment channel plus routed `fcrs` port). -/
abbrev CRSCommitFullNetR : Type := CRSCommitNetR ⊕ RoutedNetR CRSTriple CRSTriple

/-- Real-mode CRS sampler: draws `x, s, t ← F.sampleExp κ (d κ)` and publishes
`{ h := encode (x • g), u := encode (s • g), v := encode (t • g) }`. -/
noncomputable def crsSample (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    ProbComp CRSTriple := do
  let x ← F.sampleExp κ (d κ)
  let s ← F.sampleExp κ (d κ)
  let t ← F.sampleExp κ (d κ)
  let wg := F.encode (d κ) (F.generator (d κ))
  return { h := F.smul (d κ, x, wg), u := F.smul (d κ, s, wg), v := F.smul (d κ, t, wg) }

/-- Dual-Mode DDH commit: `{ c₁ := r • g + b • u, c₂ := r • h + b • v }` in encoded word form. -/
def dualModeCommit (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (b : Bool) (r : ℕ) : CRSCommitMsg :=
  let wg := F.encode desc (F.generator desc)
  let rG := F.smul (desc, r, wg)
  let rH := F.smul (desc, r, crs.h)
  if b then { c₁ := F.add (desc, rG, crs.u), c₂ := F.add (desc, rH, crs.v) }
  else { c₁ := rG, c₂ := rH }

/-- Verify canonical opening `o` (`o.rand < F.order desc`) against `c` under `crs`. -/
def dualModeVerify (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (c : CRSCommitMsg) (o : CRSOpenMsg) : Bool :=
  decide (o.rand < F.order desc) && (c == dualModeCommit F desc crs o.bit o.rand)

/-- Straight-line extraction knowing `x` (`h = x • g`) and `wDelta = encode ((t - x * s) • g)`.
Works over any `PrimeOrderGroupFamily` without `Decodable`. -/
def dualModeExtract (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x : ℕ) (wDelta : List Bool) (c : CRSCommitMsg) : Option Bool :=
  let xC1 := F.smul (desc, x, c.c₁)
  if c.c₂ == xC1 then some false
  else if c.c₂ == F.add (desc, xC1, wDelta) then some true
  else none

/-- Explicit group-element form of `dualModeCommit` on a canonical CRS triple. -/
theorem dualModeCommit_crsOfExponents (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (b : Bool) (r : ℕ) :
    dualModeCommit F desc (crsOfExponents F desc x s t) b r =
      let g := F.generator desc
      let ρ : ZMod (F.order desc) := (r : ZMod (F.order desc))
      if b then { c₁ := F.encode desc ((ρ + s) • g), c₂ := F.encode desc ((ρ * x + t) • g) }
      else { c₁ := F.encode desc (ρ • g), c₂ := F.encode desc ((ρ * x) • g) } := by
  cases b <;> simp only [dualModeCommit, crsOfExponents, Bool.false_eq_true, ↓reduceIte,
    F.smul_encode, F.add_encode, smul_smul, add_smul]

/-- Both components of a commitment under a canonical CRS triple fit within `elemLenBound`. -/
theorem length_dualModeCommit_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (b : Bool) (r : ℕ) :
    (dualModeCommit F desc (crsOfExponents F desc x s t) b r).c₁.length ≤ F.elemLenBound desc ∧
      (dualModeCommit F desc (crsOfExponents F desc x s t) b r).c₂.length ≤
        F.elemLenBound desc := by
  rw [dualModeCommit_crsOfExponents]
  cases b <;> exact ⟨F.length_encode_le_elemLenBound desc _, F.length_encode_le_elemLenBound desc _⟩

/-- Clamping the first component of a canonical `dualModeCommit` to `elemLenBound` is a no-op. -/
theorem clampWord_dualModeCommit_c₁ (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (x s t : ZMod (F.order desc)) (b : Bool) (r : ℕ) :
    clampWord (F.elemLenBound desc)
      (dualModeCommit F desc (crsOfExponents F desc x s t) b r).c₁ =
      (dualModeCommit F desc (crsOfExponents F desc x s t) b r).c₁ :=
  clampWord_of_le (length_dualModeCommit_le F desc x s t b r).1

/-- Clamping the second component of a canonical `dualModeCommit` to `elemLenBound` is a no-op. -/
theorem clampWord_dualModeCommit_c₂ (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (x s t : ZMod (F.order desc)) (b : Bool) (r : ℕ) :
    clampWord (F.elemLenBound desc)
      (dualModeCommit F desc (crsOfExponents F desc x s t) b r).c₂ =
      (dualModeCommit F desc (crsOfExponents F desc x s t) b r).c₂ :=
  clampWord_of_le (length_dualModeCommit_le F desc x s t b r).2

/-- Algebraic completeness: every canonical commitment with `r < F.order desc` verifies. -/
theorem dualModeVerify_dualModeCommit (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (b : Bool) {r : ℕ} (hr : r < F.order desc) :
    dualModeVerify F desc crs (dualModeCommit F desc crs b r) { bit := b, rand := r } = true := by
  simp only [dualModeVerify, hr, decide_true, beq_self_eq_true, Bool.and_self]

/-- Straight-line extraction soundness: on any non-DDH CRS (`t ≠ x * s`), any message `c` that
accepts opening `o` extracts `some o.bit`, including when `x = 0`, `s = 0`, or `t = 0`. (This
proves verified opening implies matching extraction, not that extraction implies a valid
opening.) -/
theorem dualModeExtract_eq_some_of_verify (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (ht : t ≠ x * s) (c : CRSCommitMsg) (o : CRSOpenMsg)
    (hver : dualModeVerify F desc (crsOfExponents F desc x s t) c o = true) :
    dualModeExtract F desc x.val (F.encode desc ((t - x * s) • F.generator desc)) c =
      some o.bit := by
  rcases o with ⟨b, r⟩
  simp only [dualModeVerify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hver
  obtain ⟨_, rfl⟩ := hver
  rw [dualModeCommit_crsOfExponents]
  cases b
  · simp only [dualModeExtract, Bool.false_eq_true, ↓reduceIte, F.smul_encode,
      ZMod.natCast_zmod_val, smul_smul, mul_comm x, beq_self_eq_true]
  · simp only [dualModeExtract, ↓reduceIte, F.smul_encode, ZMod.natCast_zmod_val, smul_smul,
      F.add_encode]
    have hne : F.encode desc (((r : ZMod (F.order desc)) * x + t) • F.generator desc) ≠
        F.encode desc ((x * ((r : ZMod (F.order desc)) + s)) • F.generator desc) := by
      intro heq
      have hscal := F.smul_generator_injective desc (F.encode_injective desc heq)
      apply ht
      linear_combination hscal
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
    have hadd' : F.encode desc (((r : ZMod (F.order desc)) * x + t) • F.generator desc) =
        F.encode desc ((x * ((r : ZMod (F.order desc)) + s)) • F.generator desc +
          (t - x * s) • F.generator desc) := by
      rw [← add_smul]
      congr 2
      ring
    simp only [hadd', beq_self_eq_true, ↓reduceIte]

/-- Unconditional bit binding on any non-DDH CRS (`t ≠ x * s`): no commitment `c` can verify
openings to two distinct bits. -/
theorem dualModeVerify_bit_eq_of_nonDDH (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (ht : t ≠ x * s) (c : CRSCommitMsg) (o₁ o₂ : CRSOpenMsg)
    (h₁ : dualModeVerify F desc (crsOfExponents F desc x s t) c o₁ = true)
    (h₂ : dualModeVerify F desc (crsOfExponents F desc x s t) c o₂ = true) :
    o₁.bit = o₂.bit :=
  Option.some.inj
    ((dualModeExtract_eq_some_of_verify F desc x s t ht c o₁ h₁).symm.trans
      (dualModeExtract_eq_some_of_verify F desc x s t ht c o₂ h₂))

/-- Straight-line equivocation (algebraic equality, not computational hiding): on a DDH CRS
`(x • g, s • g, (x * s) • g)`, committing to `b` with `r := if b then r₀ - s else r₀` produces the
exact same commitment as committing to `false` with `r₀`, and its canonical representative is
`(r₀.val + q - s.val) % q` when `b = true`. -/
theorem dualModeCommit_equivocate (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s r₀ : ZMod (F.order desc)) (b : Bool) :
    let r : ZMod (F.order desc) := if b then r₀ - s else r₀
    dualModeCommit F desc (crsOfExponents F desc x s (x * s)) b r.val =
        dualModeCommit F desc (crsOfExponents F desc x s (x * s)) false r₀.val ∧
      r.val = if b then (r₀.val + F.order desc - s.val) % F.order desc else r₀.val := by
  cases b
  · exact ⟨rfl, rfl⟩
  · refine ⟨?_, ZMod.val_sub_eq_mod r₀ s⟩
    simp only [dualModeCommit_crsOfExponents, ↓reduceIte, Bool.false_eq_true,
      ZMod.natCast_zmod_val]
    congr 1 <;> congr 1 <;> congr 1 <;> ring

/-! ### Hybrid protocol `crsCommitHybrid` and composed protocol `crsCommitProtocol` -/

/-- Dual-Mode DDH commitment hybrid protocol at a fixed group description `desc`. -/
noncomputable def crsCommitHybridAt (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    Machine (partySpec 2 Unit CRSTriple)
      (protocolSpec 2 CommitmentInput CommitmentOutput CRSCommitNetQ CRSCommitNetR) where
  State := CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState
  init := pure (.idle, .waiting)
  handle
    | .inl (i, x) => fun st =>
      if i ∈ C then pure (none, st)
      else if i = 0 then
        match x, st.1 with
        | .commit b, .idle => do
          let crs? ← ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (0, ())
          match crs? with
          | some crs =>
            let r ← ProbOracleComp.sample (F.sampleExp κ desc)
            let r' := r % F.order desc
            let c := dualModeCommit F desc (clampCRS (F.elemLenBound desc) crs) b r'
            return (none, (.committed c { bit := b, rand := r' }, st.2))
          | none => return (none, st)
        | .openCom, .committed c o => pure (none, (.opened c o, st.2))
        | _, _ => pure (none, st)
      else
        match x, st.2 with
        | .query, .waiting => pure (none, st)
        | .query, .committed _ => pure (some .receipt, st)
        | .query, .opened b => pure (some (.opened b), st)
        | _, _ => pure (none, st)
    | .inr .readCommit => fun st =>
      match st.1 with
      | .idle => pure (.commitMsg none, st)
      | .committed c _ => pure (.commitMsg (some c), st)
      | .opened c _ => pure (.commitMsg (some c), st)
    | .inr .readOpen => fun st =>
      match st.1 with
      | .opened _ o => pure (.openMsg (some o), st)
      | _ => pure (.openMsg none, st)
    | .inr (.deliverCommit c) => fun st =>
      if (1 : Fin 2) ∈ C then pure (.ack, st)
      else match st.2 with
      | .waiting =>
        if (0 : Fin 2) ∈ C then pure (.ack, (st.1, .committed c))
        else match st.1 with
        | .committed c' _ | .opened c' _ =>
          if c = c' then pure (.ack, (st.1, .committed c)) else pure (.ack, st)
        | .idle => pure (.ack, st)
      | _ => pure (.ack, st)
    | .inr (.deliverOpen o) => fun st =>
      if (1 : Fin 2) ∈ C then pure (.ack, st)
      else match st.2 with
      | .committed c =>
        let allow : Bool :=
          decide ((0 : Fin 2) ∈ C) ||
            match st.1 with
            | .opened _ o' => decide (o = o')
            | _ => false
        if allow then do
          let crs? ← ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (1, ())
          match crs? with
          | some crs =>
            if dualModeVerify F desc (clampCRS (F.elemLenBound desc) crs) c o then
              pure (.ack, (st.1, .opened o.bit))
            else pure (.ack, st)
          | none => pure (.ack, st)
        else pure (.ack, st)
      | _ => pure (.ack, st)

/-- The Dual-Mode DDH commitment hybrid protocol over parameter family `d : ℕ → F.Desc`. -/
noncomputable def crsCommitHybrid (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    HybridProtocol 2 CommitmentInput CommitmentOutput CRSCommitNetQ CRSCommitNetR
      Unit CRSTriple :=
  fun κ C => crsCommitHybridAt F (d κ) κ C

/-- The full `F_crs`-hybrid Dual-Mode DDH UC bit-commitment protocol:
`compose (crsCommitHybrid F d) (fcrs 2 (crsSample F d)).toProtocol`. -/
noncomputable def crsCommitProtocol (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    Protocol 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR :=
  compose (crsCommitHybrid F d) (fcrs 2 (crsSample F d)).toProtocol

/-! ### Unified dummy-adversary simulator `crsCommitSim` -/

/-- Lazily sampled equivocable commitment and randomness stored by `crsCommitSim` when `0 ∉ C`. -/
structure CRSSimCommit : Type where
  /-- Equivocable commitment message `(r₀ • g, (r₀ * x) • g)`. -/
  msg : CRSCommitMsg
  /-- Canonical randomness exponent `r₀` (`r₀ < F.order desc` on reachable states). -/
  rand : ℕ
  deriving DecidableEq, Repr

/-- Simulator's tracking of honest receiver `1`'s phase. -/
inductive CRSSimRec : Type
  /-- Receiver `1` has not yet accepted a commitment. -/
  | waiting
  /-- Receiver `1` has accepted a commitment (stored iff within `elemLenBound` for `C = {0}`). -/
  | committed (c? : Option CRSCommitMsg)
  /-- Receiver `1` has accepted a valid opening. -/
  | opened
  deriving DecidableEq, Repr

/-- Internal state of `crsCommitSim`. -/
structure CRSSimState : Type where
  /-- First CRS exponent `x` (`h = x • g`). -/
  x : ℕ := 0
  /-- Second CRS exponent `s` (`u = s • g`). -/
  s : ℕ := 0
  /-- Encoded CRS element `h = x • g`. -/
  wh : List Bool := []
  /-- Encoded CRS element `u = s • g`. -/
  wu : List Bool := []
  /-- Encoded CRS element `v = t • g`. -/
  wv : List Bool := []
  /-- Encoded extraction delta `(t - x * s) • g` (empty when `0 ∉ C`). -/
  wDelta : List Bool := []
  /-- Lazily sampled equivocable commitment when `0 ∉ C`. -/
  simCommit : Option CRSSimCommit := none
  /-- Receiver `1`'s phase as tracked by the simulator. -/
  recState : CRSSimRec := .waiting
  /-- Straight-line extracted bit for `C = {0}`, if extraction succeeded. -/
  extracted : Option Bool := none
  deriving DecidableEq, Repr

/-- Sanitize `CRSSimState` by clamping all stored words to length at most `B` and reducing all
stored exponents modulo `q`. Whenever `0 < q`, every reduced exponent satisfies `< q` (for `q = 0`,
`n % 0 = n`; every protocol call supplies a prime group order `F.order desc ≥ 2`). This is the
identity on reachable states of `crsCommitSim`; the word-model state and reply size certificates
of `crsCommitSim` rest on it (#8377). -/
def sanitizeSimState (B q : ℕ) (st : CRSSimState) : CRSSimState :=
  { x := st.x % q
    s := st.s % q
    wh := clampWord B st.wh
    wu := clampWord B st.wu
    wv := clampWord B st.wv
    wDelta := clampWord B st.wDelta
    simCommit := st.simCommit.map fun sc =>
      { msg := { c₁ := clampWord B sc.msg.c₁, c₂ := clampWord B sc.msg.c₂ }, rand := sc.rand % q }
    recState := match st.recState with
      | .committed (some c) =>
        if c.c₁.length ≤ B ∧ c.c₂.length ≤ B then .committed (some c) else .committed none
      | other => other
    extracted := st.extracted }

/-- `sanitizeSimState` is idempotent on all states, word bounds, and moduli. -/
theorem sanitizeSimState_idem (B q : ℕ) (st : CRSSimState) :
    sanitizeSimState B q (sanitizeSimState B q st) = sanitizeSimState B q st := by
  rcases st with ⟨x, s, wh, wu, wv, wDelta, _ | sc, _ | (_ | c) | _, ext⟩ <;>
    simp only [sanitizeSimState, Nat.mod_mod, clampWord_clampWord, Option.map_none,
      Option.map_some]
  all_goals split_ifs with h <;> simp only [h, and_self, ↓reduceIte]

/-- `sanitizeSimState B q` is the identity on any `CRSSimState` whose exponents are `< q` and
whose stored words fit within `B` bits. -/
theorem sanitizeSimState_eq_self {B q : ℕ} {st : CRSSimState}
    (hx : st.x < q) (hs : st.s < q) (hwh : st.wh.length ≤ B) (hwu : st.wu.length ≤ B)
    (hwv : st.wv.length ≤ B) (hwD : st.wDelta.length ≤ B)
    (hsc : ∀ sc, st.simCommit = some sc →
      sc.msg.c₁.length ≤ B ∧ sc.msg.c₂.length ≤ B ∧ sc.rand < q)
    (hrec : ∀ c, st.recState = .committed (some c) → c.c₁.length ≤ B ∧ c.c₂.length ≤ B) :
    sanitizeSimState B q st = st := by
  rcases st with ⟨x, s, wh, wu, wv, wDelta, sc?, rec, ext⟩
  have hsc' : (sc?.map fun sc =>
      { msg := { c₁ := clampWord B sc.msg.c₁, c₂ := clampWord B sc.msg.c₂ },
        rand := sc.rand % q }) = sc? := by
    cases sc? with
    | none => rfl
    | some sc =>
      obtain ⟨h1, h2, hr⟩ := hsc sc rfl
      simp only [Option.map_some, clampWord_of_le h1, clampWord_of_le h2, Nat.mod_eq_of_lt hr]
  rcases rec with _ | (_ | c) | _ <;>
    simp only [sanitizeSimState, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hs,
      clampWord_of_le hwh, clampWord_of_le hwu, clampWord_of_le hwv, clampWord_of_le hwD, hsc']
  simp only [hrec c rfl, and_self, ↓reduceIte]

/-- Parameterized unified dummy-adversary simulator using `sampleInit` for initial CRS exponents
and `sampleR` for the lazy equivocable commitment exponent `r₀`. -/
noncomputable def crsCommitSimWith (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (sampleInit sampleR : ProbComp ℕ) :
    Machine (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput)))
      (netSpec (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) where
  State := CRSSimState
  init :=
    let q := F.order desc
    let wg := F.encode desc (F.generator desc)
    if (0 : Fin 2) ∈ C then do
      let x ← sampleInit
      let s ← sampleInit
      let t ← sampleInit
      let delta := (t + q - (x * s) % q) % q
      return { x := x % q, s := s % q
               wh := F.smul (desc, x, wg)
               wu := F.smul (desc, s, wg)
               wv := F.smul (desc, t, wg)
               wDelta := F.smul (desc, delta, wg) }
    else do
      let x ← sampleInit
      let s ← sampleInit
      let t := (x * s) % q
      return { x := x % q, s := s % q
               wh := F.smul (desc, x, wg)
               wu := F.smul (desc, s, wg)
               wv := F.smul (desc, t, wg)
               wDelta := [] }
  handle qIn stRaw :=
    let q := F.order desc
    let B := F.elemLenBound desc
    let wg := F.encode desc (F.generator desc)
    let st := sanitizeSimState B q stRaw
    let crs : CRSTriple := { h := st.wh, u := st.wu, v := st.wv }
    let ret (r : RoutedNetR CommitmentOutput CRSCommitFullNetR) (st' : CRSSimState) :=
      pure (r, sanitizeSimState B q st')
    match qIn with
    | .inl _ => ret (.inl none) st
    | .inr (.inr (.inl (i, ()))) =>
      if i ∈ C then ret (.inr (.inr (.inl (some crs)))) st
      else ret (.inr (.inr (.inl none))) st
    | .inr (.inr (.inr ())) => ret (.inr (.inr (.inr crs))) st
    | .inr (.inl .readCommit) =>
      if (0 : Fin 2) ∈ C then ret (.inr (.inl (.commitMsg none))) st
      else match st.simCommit with
      | some sc => ret (.inr (.inl (.commitMsg (some sc.msg)))) st
      | none => do
        let res ← queryNet (.inr .query)
        match res with
        | .inr (some _) =>
          let r₀ ← ProbOracleComp.sample sampleR
          let msg : CRSCommitMsg :=
            { c₁ := F.smul (desc, r₀, wg), c₂ := F.smul (desc, (r₀ * st.x) % q, wg) }
          ret (.inr (.inl (.commitMsg (some msg))))
            { st with simCommit := some { msg := msg, rand := r₀ % q } }
        | _ => ret (.inr (.inl (.commitMsg none))) st
    | .inr (.inl .readOpen) =>
      if (0 : Fin 2) ∈ C then ret (.inr (.inl (.openMsg none))) st
      else do
        let res ← queryNet (.inr .query)
        match res with
        | .inr (some (.opened b)) =>
          match st.simCommit with
          | some sc =>
            let rOpen := if b then (sc.rand + q - st.s) % q else sc.rand
            ret (.inr (.inl (.openMsg (some { bit := b, rand := rOpen })))) st
          | none =>
            let r₀ ← ProbOracleComp.sample sampleR
            let r₀' := r₀ % q
            let msg : CRSCommitMsg :=
              { c₁ := F.smul (desc, r₀', wg), c₂ := F.smul (desc, (r₀' * st.x) % q, wg) }
            let rOpen := if b then (r₀' + q - st.s) % q else r₀'
            ret (.inr (.inl (.openMsg (some { bit := b, rand := rOpen }))))
              { st with simCommit := some { msg := msg, rand := r₀' } }
        | _ => ret (.inr (.inl (.openMsg none))) st
    | .inr (.inl (.deliverCommit c)) =>
      if (1 : Fin 2) ∈ C then ret (.inr (.inl .ack)) st
      else match st.recState with
      | .waiting =>
        if (0 : Fin 2) ∈ C then do
          let validLen := decide (c.c₁.length ≤ B ∧ c.c₂.length ≤ B)
          let ext := if validLen then dualModeExtract F desc st.x st.wDelta c else none
          let _ ← queryNet (.inl (0, .commit (ext.getD false)))
          let _ ← queryNet (.inr .deliverCommit)
          ret (.inr (.inl .ack))
            { st with recState := .committed (if validLen then some c else none), extracted := ext }
        else match st.simCommit with
        | some sc =>
          if c = sc.msg then do
            let _ ← queryNet (.inr .deliverCommit)
            ret (.inr (.inl .ack)) { st with recState := .committed none }
          else ret (.inr (.inl .ack)) st
        | none => do
          let res ← queryNet (.inr .query)
          match res with
          | .inr (some _) =>
            let r₀ ← ProbOracleComp.sample sampleR
            let r₀' := r₀ % q
            let msg : CRSCommitMsg :=
              { c₁ := F.smul (desc, r₀', wg), c₂ := F.smul (desc, (r₀' * st.x) % q, wg) }
            let st1 := { st with simCommit := some { msg := msg, rand := r₀' } }
            if c = msg then do
              let _ ← queryNet (.inr .deliverCommit)
              ret (.inr (.inl .ack)) { st1 with recState := .committed none }
            else ret (.inr (.inl .ack)) st1
          | _ => ret (.inr (.inl .ack)) st
      | _ => ret (.inr (.inl .ack)) st
    | .inr (.inl (.deliverOpen o)) =>
      if (1 : Fin 2) ∈ C then ret (.inr (.inl .ack)) st
      else match st.recState with
      | .committed c? =>
        if (0 : Fin 2) ∈ C then
          match c? with
          | some c =>
            if dualModeVerify F desc crs c o && (st.extracted == some o.bit) then do
              let _ ← queryNet (.inl (0, .openCom))
              let _ ← queryNet (.inr .deliverOpen)
              ret (.inr (.inl .ack)) { st with recState := .opened }
            else ret (.inr (.inl .ack)) st
          | none => ret (.inr (.inl .ack)) st
        else match st.simCommit with
        | some sc => do
          let res ← queryNet (.inr .query)
          match res with
          | .inr (some (.opened b')) =>
            let rOpen := if b' then (sc.rand + q - st.s) % q else sc.rand
            if o = { bit := b', rand := rOpen } then do
              let _ ← queryNet (.inr .deliverOpen)
              ret (.inr (.inl .ack)) { st with recState := .opened }
            else ret (.inr (.inl .ack)) st
          | _ => ret (.inr (.inl .ack)) st
        | none => ret (.inr (.inl .ack)) st
      | _ => ret (.inr (.inl .ack)) st

/-- Unified dummy-adversary simulator for `crsCommitProtocol F d` against `fcom`. -/
noncomputable def crsCommitSim (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    FcomAdversary (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR) :=
  fun κ C => crsCommitSimWith F (d κ) C (F.sampleExp κ (d κ)) (F.sampleExp κ (d κ))

/-! ### Fixed-CRS execution machine -/

/-- Parameterized fixed-CRS execution machine with fixed word triple `crs : CRSTriple` and
arbitrary exponent sampler `sampleR`.

Every activation clamps `crs` with `clampCRS (F.elemLenBound desc)` and clamps commitment/opening
replies. The word-model certificate of `fixedCRSRun` rests on these length guards (#8377); the
clamping is not a certificate itself. Consequently, on a `crs` with an overlength component, the
CRS backdoor and corrupted-party CRS routes return the *clamped* triple rather than the stored
triple unchanged, and arbitrary short words need not encode group elements. Exact equivalence with
`corruptRouter C (crsCommitProtocol F d κ C)` is proved in `eval_exec_crsCommitProtocol_eq_fixedCRS`
for the matching sampler `sampleR := F.sampleExp κ (d κ)` (`fixedCRSMachine`), starting from the
designated initial states and averaged over `crs ← crsSample F d κ` (on whose support clamping is
the identity). -/
noncomputable def fixedCRSMachineWith (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (sampleR : ProbComp ℕ) :
    Machine OracleSpec.empty
      (execSpec 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) where
  State := CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState
  init := pure (.idle, .waiting)
  handle q st :=
    let B := F.elemLenBound desc
    let qOrd := F.order desc
    let crs' := clampCRS B crs
    match q with
    | .inl (i, x) =>
      if i ∈ C then pure (none, st)
      else if i = 0 then
        match x, st.1 with
        | .commit b, .idle => do
          let r ← ProbOracleComp.sample sampleR
          let r' := r % qOrd
          let c := dualModeCommit F desc crs' b r'
          return (none, (.committed c { bit := b, rand := r' }, st.2))
        | .openCom, .committed c o => pure (none, (.opened c o, st.2))
        | _, _ => pure (none, st)
      else
        match x, st.2 with
        | .query, .waiting => pure (none, st)
        | .query, .committed _ => pure (some .receipt, st)
        | .query, .opened b => pure (some (.opened b), st)
        | _, _ => pure (none, st)
    | .inr (.inl _) => pure (.inl none, st)
    | .inr (.inr (.inl .readCommit)) =>
      match st.1 with
      | .idle => pure (.inr (.inl (.commitMsg none)), st)
      | .committed c _ | .opened c _ =>
        pure (.inr (.inl (.commitMsg
          (some { c₁ := clampWord B c.c₁, c₂ := clampWord B c.c₂ }))), st)
    | .inr (.inr (.inl .readOpen)) =>
      match st.1 with
      | .opened _ o =>
        pure (.inr (.inl (.openMsg (some { bit := o.bit, rand := o.rand % qOrd }))), st)
      | _ => pure (.inr (.inl (.openMsg none)), st)
    | .inr (.inr (.inl (.deliverCommit c))) =>
      if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), st)
      else match st.2 with
      | .waiting =>
        if (0 : Fin 2) ∈ C then pure (.inr (.inl .ack), (st.1, .committed c))
        else match st.1 with
        | .committed c' _ | .opened c' _ =>
          if c = c' then pure (.inr (.inl .ack), (st.1, .committed c))
          else pure (.inr (.inl .ack), st)
        | .idle => pure (.inr (.inl .ack), st)
      | _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl (.deliverOpen o))) =>
      if (1 : Fin 2) ∈ C then pure (.inr (.inl .ack), st)
      else match st.2 with
      | .committed c =>
        let allow : Bool :=
          decide ((0 : Fin 2) ∈ C) ||
            match st.1 with
            | .opened _ o' => decide (o = o')
            | _ => false
        if allow && dualModeVerify F desc crs' c o then
          pure (.inr (.inl .ack), (st.1, .opened o.bit))
        else pure (.inr (.inl .ack), st)
      | _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl (i, ())))) =>
      if i ∈ C then pure (.inr (.inr (.inl (some crs'))), st)
      else pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inr ()))) => pure (.inr (.inr (.inr crs')), st)

/-- Fixed-CRS execution machine at security parameter `κ` with the matching exponent sampler
`F.sampleExp κ desc`. Averaged over `crs ← crsSample F d κ` from the designated initial states, its
run distribution matches `corruptRouter C (crsCommitProtocol F d κ C)`
(`eval_exec_crsCommitProtocol_eq_fixedCRS`). -/
noncomputable def fixedCRSMachine (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty
      (execSpec 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) :=
  fixedCRSMachineWith F desc crs C (F.sampleExp κ desc)

end Cslib.Crypto.Protocols.UC

end

public meta section

/-- Domain `simp` set for `CRSCommitment` evaluation, clamping, and ideal-oracle stepping
equations, for use with `simp only [crs_commit_simps]`. -/
register_simp_attr crs_commit_simps

end
