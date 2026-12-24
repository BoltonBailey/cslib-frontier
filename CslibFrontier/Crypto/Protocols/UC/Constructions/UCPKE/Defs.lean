/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.PKE
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators

/-!
# UC Public-Key Encryption: Scheme Interface, Protocol, and Simulator

This module defines the asymptotic word-level public-key encryption interface `WordPKEScheme`, the
two-party protocol `pkeProtocol` and black-box simulator `pkeSim` for `fpke` (the `cslib-frontier`
single-session, pull-port variant of plain $\mathcal{F}_{\mathrm{pke}}$), query-budget bounds for
`pkeSim`, and exact real/ideal execution equality when the decryptor `0 : Fin 2` is statically
corrupted (`eval_exec_pkeProtocol_of_mem`).

## Scope and design notes

* **Variant fidelity vs. Canetti-Herzog (Appendix B.2, Figure 14)**: `fpke` follows the UC
  framework and delayed-output conventions of [Canetti2020] (Section 7.2, p. 28:74), while
  differing observably from Canetti-Herzog Figure 14 in four respects (detailed in
  `CslibFrontier.Crypto.Protocols.UC.Functionality.PKE`): (1) first-write-wins ciphertext
  collisions retain the first plaintext instead of returning an ambiguity error; (2) `(c, m)` is
  recorded only for honest-owner (`0 ∉ C`) encryptions matching the *current* registered key
  (`pk = some pk'` at read/delivery time), while pre-registration, wrong-key, and corrupt-owner
  requests reveal `(pk', m)` on `readPending1` without recording; (3) the backdoor answers pending
  requests individually rather than fixing formal algorithms once (arbitrary answers on unrecorded
  decryption misses, whereas `pkeSim` decrypts misses with its saved secret key); and (4) when the
  encryptor alone is corrupted (`C = {1}`, `0 ∉ C`), `fpke` still masks party `1`'s encryptions
  under the registered key via `dummy` and records `(c, m)` in `table` (matching `pkeProtocol`'s
  sealed-coin black-box port corruption for party `1`).
* `WordPKEScheme` is an asymptotic (`ℕ`-indexed) bit-word interface carrying `validMsg` and `dummy`
  (matching `fpke` and `Encryption.INDCCA2On`), unlike single-parameter `Cslib.Crypto.PKE`.
* Pull-based delayed delivery (`PKENetQ` / `PKEInput.poll`) fits
  `Cslib.Crypto.Protocols.UC.Execution`. Party `0` runs `E.keyGen`, stores the marker
  `RealReady0.keyReady` (so `.deliver0` moves `keys` without copying `pk`, and `.poll` reads `pk`
  from `keys`), and defers `E.decrypt` to `.poll`; party `1` runs `E.encrypt`.
* **Sealed-coin black-box port corruption model (`0 ∈ C` and `C = {1}`)**: `pkeProtocol E` ignores
  the static corruption set `C` (`fun κ _ => ...`), seals `(pk, sk)` inside `RealPKEState`
  (`pending0` before `.deliver0`, `keys` thereafter), and discards both key-generation coins (party
  `0`) and encryption coins (party `1`) without exposing them on any port. Under `corruptRouter C`,
  static corruption of decryptor `0 ∈ C` (`C = {0}` or `C = {0, 1}`) only redirects party `0`'s
  typed input/output port (`PKEInput`/`PKEOutput`) to the adversary: the corrupted decryptor neither
  learns `sk` or key-generation coins nor chooses `pk` (honest `E.keyGen κ` still runs), and can
  only invoke `E.decrypt κ sk c` black-box through `.decrypt`/`.deliver0`/`.poll` (strictly weaker
  than Canetti-Herzog Byzantine decryptor corruption with key exposure). Likewise, when `C = {1}`
  (`0 ∉ C`, `1 ∈ C`), the corrupted encryptor only invokes honest `E.encrypt κ pk' m` black-box
  through party `1`'s typed port without observing encryption coins (strictly weaker than
  coin-exposing static encryptor corruption), while `fpke` masks and records party `1`'s
  encryptions under `s.pk = some pk'`. Under this sealed-key model, `eval_exec_pkeProtocol_of_mem`
  holds for `C = {0}` and `C = {0, 1}` for arbitrary `E`, needing neither IND-CCA nor correctness.
  Simulator-independent admissible-tester emulation and `Computational.BoundedEmulation` live in
  `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize`. Strict-PPT certificates for
  `pkeProtocol`, `fpke`, `pkeSim`, and `compSim (pkeSim E) A` (plus a global reply bound for
  `pkeSim`) live in
  `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Certificates`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordPKEScheme`, `Cslib.Crypto.Protocols.UC.WordPKEScheme.IsPPT`:
  word-level PKE family and uniform strict polynomial time of its three algorithms.
* `Cslib.Crypto.Protocols.UC.RealPending0`, `Cslib.Crypto.Protocols.UC.RealReady0`,
  `Cslib.Crypto.Protocols.UC.RealPKEState`, `Cslib.Crypto.Protocols.UC.pkeProtocol`: two-party UC
  public-key encryption protocol for the pull-port variant.
* `Cslib.Crypto.Protocols.UC.pkeSim`: canonical black-box ideal-world simulator for `fpke`.

## Main results

* `Cslib.Crypto.Protocols.UC.pkeSim_isBounded`, `Cslib.Crypto.Protocols.UC.pkeSim_polyBounded`:
  total call budgets for `pkeSim E`.
* `Cslib.Crypto.Protocols.UC.eval_exec_pkeProtocol_of_mem`: exact distribution equality between
  `exec (pkeProtocol E) A C Z` and
  `exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z` whenever `(0 : Fin 2) ∈ C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*,
  J. Cryptol. 24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Word-level public-key encryption scheme interface -/

/-- An asymptotic public-key encryption scheme operating on binary words (`List Bool`), bundled
with message validity `validMsg` and leakage representative `dummy` matching `fpke`. -/
structure WordPKEScheme : Type where
  /-- Probabilistic key generation `(pk, sk) ← keyGen κ`. -/
  keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Probabilistic encryption `c ← encrypt κ pk m`. -/
  encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministic decryption `decrypt κ sk c : Option (List Bool)`. -/
  decrypt : ℕ → List Bool → List Bool → Option (List Bool)
  /-- Predicate selecting valid messages accepted by `pkeProtocol` and `fpke`. -/
  validMsg : ℕ → List Bool → Bool := fun _ _ => true
  /-- Leakage representative exposed by `fpke` for honest-key encryptions when `0 ∉ C`. -/
  dummy : ℕ → List Bool → List Bool := fun _ m => List.replicate m.length false

/-- Uniform strict polynomial time for the three algorithms of a `WordPKEScheme`: key generation
and encryption are strict PPT, and decryption is computable in polynomial time. The predicate
`E.validMsg` and the leakage representative `E.dummy` are not constrained. -/
structure WordPKEScheme.IsPPT (E : WordPKEScheme) : Prop where
  /-- `E.keyGen` is uniform strict PPT on unary `κ`. -/
  keyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen
  /-- `E.encrypt` is uniform strict PPT on `(κ, pk, m)`. -/
  encrypt : IsPPTOn (encKeyedInput encBits) encBits (fun p => E.encrypt p.1 p.2.1 p.2.2)
  /-- `E.decrypt` is computable in polynomial time on `(κ, sk, c)`. -/
  decrypt : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => E.decrypt p.1 p.2.1 p.2.2)
    (encKeyedInput encBits) (encSilentOption encBits)

/-! ### Canonical UC public-key encryption protocol -/

/-- Pending activation buffered at the decryptor (party `0`) in `pkeProtocol`. -/
inductive RealPending0 : Type
  /-- Key generation has run `(pk, sk) ← E.keyGen κ` and awaits `.deliver0`. -/
  | keyGen (keys : List Bool × List Bool)
  /-- A decryption request for ciphertext `c` awaits `.deliver0`. -/
  | decrypt (c : List Bool)
  deriving DecidableEq, Repr

/-- Delivered result stored at the decryptor (party `0`) in `pkeProtocol`. Storing the marker
`keyReady` instead of copying `pk` lets `.deliver0` move `keys` without duplicating `pk`. -/
inductive RealReady0 : Type
  /-- Key generation has been delivered; `.poll` reads `pk` from `RealPKEState.keys`. -/
  | keyReady
  /-- A decryption request for `c` has been delivered; `.poll` computes `E.decrypt κ sk c`. -/
  | decrypt (c : List Bool)
  deriving DecidableEq, Repr

/-- Private state of `pkeProtocol E`. -/
structure RealPKEState : Type where
  /-- Installed key pair `(pk, sk)` once key generation has been delivered. -/
  keys : Option (List Bool × List Bool)
  /-- Pending decryptor request awaiting `.deliver0`. -/
  pending0 : Option RealPending0
  /-- Delivered decryptor result readable via `.poll`. -/
  ready0 : Option RealReady0
  /-- Pending ciphertext produced by party `1` awaiting `.deliver1`. -/
  pending1 : Option (List Bool)
  /-- Delivered encryptor output readable via `.poll`. -/
  ready1 : Option PKEOutput
  deriving DecidableEq, Repr

/-- Two-party pull-port UC public-key encryption protocol built from `E`, targeting the
`cslib-frontier` variant `fpke` ([Canetti2020], Section 7.2, p. 28:74). Party `0` runs `E.keyGen`
and `E.decrypt`; party `1` runs `E.encrypt`. Results wait until delivery via `PKENetQ`.

**Sealed-coin black-box port corruption model (`0 ∈ C` and `C = {1}`):** `pkeProtocol E` ignores
the static corruption set `C` (`fun κ _ => ...`), seals the sampled key pair `(pk, sk)` inside
`RealPKEState` (`pending0` before `.deliver0`, `keys` thereafter), and discards both key-generation
coins (party `0`) and encryption coins (party `1`) without exposing them on any port. When the
decryptor is statically corrupted (`(0 : Fin 2) ∈ C`, i.e., `C = {0}` or `C = {0, 1}`),
`corruptRouter C` only redirects party `0`'s typed input/output port (`PKEInput`/`PKEOutput`) to the
adversary: the corrupted decryptor neither learns `sk` or key-generation coins nor chooses `pk`
(honest `E.keyGen κ` still runs), and can only invoke `E.decrypt κ sk c` black-box through
`.decrypt`, `.deliver0`, and `.poll`. Likewise, when `C = {1}` (`0 ∉ C`, `1 ∈ C`), `corruptRouter`
routes party `1`'s typed port to the adversary while honest `E.encrypt κ pk' m` still runs
internally with sealed coins (and `fpke` masks and records those encryptions under the registered
key). Both cases are strictly weaker than Canetti-Herzog Byzantine corruption with key and coin
exposure. -/
@[expose] def pkeProtocol (E : WordPKEScheme) : Protocol 2 PKEInput PKEOutput PKENetQ Unit :=
  fun κ _ =>
  { State := RealPKEState
    init := pure ⟨none, none, none, none, none⟩
    handle := fun q s =>
      match q with
      | .inl (i, x) =>
        if i = 0 then
          match x with
          | .keyGen =>
            if s.keys.isNone && s.pending0.isNone then do
              let keys ← ProbOracleComp.sample (E.keyGen κ)
              pure (none, { s with pending0 := some (.keyGen keys) })
            else pure (none, s)
          | .decrypt c =>
            if s.keys.isSome && s.pending0.isNone then
              pure (none, { s with pending0 := some (.decrypt c) })
            else pure (none, s)
          | .poll =>
            match s.ready0 with
            | none => pure (none, s)
            | some .keyReady => pure ((s.keys.map Prod.fst).map .publicKey, s)
            | some (.decrypt c) =>
              match s.keys with
              | some (_, sk) => pure (some (.plaintext (E.decrypt κ sk c)), s)
              | none => pure (none, s)
          | .encrypt _ _ => pure (none, s)
        else
          match x with
          | .encrypt pk' m =>
            if s.pending1.isNone && E.validMsg κ m then do
              let c ← ProbOracleComp.sample (E.encrypt κ pk' m)
              pure (none, { s with pending1 := some c })
            else pure (none, s)
          | .poll => pure (s.ready1, s)
          | _ => pure (none, s)
      | .inr .deliver0 =>
        match s.pending0 with
        | some (.keyGen keys) =>
          pure ((), { s with keys := some keys, pending0 := none, ready0 := some .keyReady })
        | some (.decrypt c) =>
          pure ((), { s with pending0 := none, ready0 := some (.decrypt c) })
        | none => pure ((), s)
      | .inr .deliver1 =>
        match s.pending1 with
        | some c =>
          pure ((), { s with pending1 := none, ready1 := some (.ciphertext c) })
        | none => pure ((), s) }

/-! ### Canonical ideal-world simulator and call budgets -/

/-- Canonical black-box ideal-world simulator for the `cslib-frontier` pull-port functionality
`fpke` ([Canetti2020], Section 7.2, p. 28:74). Holds at most one sampled key pair
`Option (List Bool × List Bool)` and answers unrecorded decryption misses using its saved secret
key. -/
@[expose] def pkeSim (E : WordPKEScheme) :
    ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) := fun κ _ =>
  { State := Option (List Bool × List Bool)
    init := pure none
    handle := fun q s =>
      match q with
      | .inl (i, x) => do
        let r ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
          (NetR := RoutedNetR PKEOutput PKEBackR) (.inl (i, x))
        match r with
        | .inl o? => pure (.inl o?, s)
        | .inr _ => pure (.inl none, s)
      | .inr .deliver0 => do
        let r ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
          (NetR := RoutedNetR PKEOutput PKEBackR) (.inr .readPending0)
        match r with
        | .inr (.pending0 (some .keyGen)) => do
          let keys ← ProbOracleComp.sample (E.keyGen κ)
          let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
            (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverKeyGen keys.1))
          pure (.inr (), some keys)
        | .inr (.pending0 (some .decryptRecorded)) => do
          let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
            (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverDecrypt none))
          pure (.inr (), s)
        | .inr (.pending0 (some (.decrypt c))) =>
          let m? := match s with | some (_, sk) => E.decrypt κ sk c | none => none
          do
            let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
              (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverDecrypt m?))
            pure (.inr (), s)
        | _ => pure (.inr (), s)
      | .inr .deliver1 => do
        let r ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
          (NetR := RoutedNetR PKEOutput PKEBackR) (.inr .readPending1)
        match r with
        | .inr (.pending1 (some (pk', m'))) => do
          let c ← ProbOracleComp.sample (E.encrypt κ pk' m')
          let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
            (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverEncrypt c))
          pure (.inr (), s)
        | _ => pure (.inr (), s) }

/-- Total call budget (private coins plus external queries) of `pkeSim E` given coin-draw budgets
for `E.keyGen κ` and `E.encrypt κ`. -/
theorem pkeSim_isBounded {E : WordPKEScheme} {κ tK tE : ℕ}
    (hK : (E.keyGen κ).IsQueryBounded tK)
    (hEnc : ∀ pk m, (E.encrypt κ pk m).IsQueryBounded tE) (C : Finset (Fin 2)) :
    (pkeSim E κ C).IsBounded (max tK tE + 2) := by
  have hq (x : RoutedNetQ 2 PKEInput PKEBackQ) :
      OracleComp.IsQueryBounded (queryNet (NetR := RoutedNetR PKEOutput PKEBackR) x) 1 :=
    OracleComp.IsCostBounded.query (Sum.inr x)
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | (_ | _) <;> dsimp only [pkeSim, StateT.run]
  · exact ((hq _).bind_zero_right fun r => by
      rcases r with o? | _ <;> exact .pure _ 0).mono (by omega)
  · refine ((hq _).bind (m := max tK tE + 1) fun r => ?_).mono (by omega)
    rcases r with _ | ((_ | (_ | _ | _)) | _ | _) <;> try exact .pure _ _
    · exact ((Machine.isQueryBounded_sample hK).bind fun _ => (hq _).bind_pure).mono (by omega)
    · exact (hq _).bind_pure.mono (by omega)
    · exact (hq _).bind_pure.mono (by omega)
  · refine ((hq _).bind (m := max tK tE + 1) fun r => ?_).mono (by omega)
    rcases r with _ | (_ | (_ | ⟨pk', m'⟩) | _) <;> try exact .pure _ _
    exact ((Machine.isQueryBounded_sample (hEnc pk' m')).bind fun _ => (hq _).bind_pure).mono
      (by omega)

/-- Polynomial total call budget for `pkeSim E` given polynomial coin-draw budgets for `E.keyGen`
and `E.encrypt`. -/
theorem pkeSim_polyBounded {E : WordPKEScheme} {pK pE : Polynomial ℕ}
    (hK : ∀ κ, (E.keyGen κ).IsQueryBounded (pK.eval κ))
    (hEnc : ∀ κ pk m, (E.encrypt κ pk m).IsQueryBounded (pE.eval κ)) :
    Adversary.PolyBounded (pkeSim E) (pK + pE + Polynomial.C 2) := fun κ C => by
  refine (pkeSim_isBounded (hK κ) (hEnc κ) C).mono ?_
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  omega

/-! ### Corrupted-decryptor exact execution equality (`0 ∈ C`) -/

/-- Intermediate state deferring `E.keyGen` and `E.encrypt` coin draws to delivery time. -/
private structure DeferredPKEState : Type where
  keys : Option (List Bool × List Bool)
  pending0 : Option PKEPending0
  ready0 : Option RealReady0
  pending1 : Option (List Bool × List Bool)
  ready1 : Option PKEOutput

/-- Intermediate protocol machine deferring sampling to `deliver0` and `deliver1`. -/
private abbrev deferredPkeMachine (E : WordPKEScheme) (κ : ℕ) :
    Machine OracleSpec.empty (protocolSpec 2 PKEInput PKEOutput PKENetQ Unit) where
  State := DeferredPKEState
  init := pure ⟨none, none, none, none, none⟩
  handle q s :=
    match q with
    | .inl (i, x) =>
      if i = 0 then
        match x with
        | .keyGen =>
          if s.keys.isNone && s.pending0.isNone then
            pure (none, { s with pending0 := some .keyGen })
          else pure (none, s)
        | .decrypt c =>
          if s.keys.isSome && s.pending0.isNone then
            pure (none, { s with pending0 := some (.decrypt c) })
          else pure (none, s)
        | .poll =>
          match s.ready0 with
          | none => pure (none, s)
          | some .keyReady => pure ((s.keys.map Prod.fst).map .publicKey, s)
          | some (.decrypt c) =>
            match s.keys with
            | some (_, sk) => pure (some (.plaintext (E.decrypt κ sk c)), s)
            | none => pure (none, s)
        | .encrypt _ _ => pure (none, s)
      else
        match x with
        | .encrypt pk' m =>
          if s.pending1.isNone && E.validMsg κ m then
            pure (none, { s with pending1 := some (pk', m) })
          else pure (none, s)
        | .poll => pure (s.ready1, s)
        | _ => pure (none, s)
    | .inr .deliver0 =>
      match s.pending0 with
      | some .keyGen => do
        let keys ← ProbOracleComp.sample (E.keyGen κ)
        pure ((), { s with keys := some keys, pending0 := none, ready0 := some .keyReady })
      | some (.decrypt c) =>
        pure ((), { s with pending0 := none, ready0 := some (.decrypt c) })
      | none => pure ((), s)
    | .inr .deliver1 =>
      match s.pending1 with
      | some (pk', m) => do
        let c ← ProbOracleComp.sample (E.encrypt κ pk' m)
        pure ((), { s with pending1 := none, ready1 := some (.ciphertext c) })
      | none => pure ((), s)

private noncomputable def pending0Dist (E : WordPKEScheme) (κ : ℕ) :
    Option PKEPending0 → PMF (Option RealPending0)
  | none => PMF.pure none
  | some .keyGen => (E.keyGen κ).eval.map (fun keys => some (.keyGen keys))
  | some (.decrypt c) => PMF.pure (some (.decrypt c))

private noncomputable def pending1Dist (E : WordPKEScheme) (κ : ℕ) :
    Option (List Bool × List Bool) → PMF (Option (List Bool))
  | none => PMF.pure none
  | some (pk', m) => (E.encrypt κ pk' m).eval.map some

private noncomputable def relateDeferred (E : WordPKEScheme) (κ : ℕ) (d : DeferredPKEState) :
    PMF RealPKEState :=
  (pending0Dist E κ d.pending0).bind fun p0 =>
    (pending1Dist E κ d.pending1).map fun p1 => ⟨d.keys, p0, d.ready0, p1, d.ready1⟩

private theorem deferred_to_real_protocol_step (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ PKENetQ) (d : DeferredPKEState) :
    (Machine.closeEval (((deferredPkeMachine E κ).handle q).run d)).bind
      (fun p => (relateDeferred E κ p.2).map (p.1, ·)) =
      (relateDeferred E κ d).bind
        (fun r => Machine.closeEval (((pkeProtocol E κ C).handle q).run r)) := by
  rcases d with ⟨keys, p0, r0, p1, r1⟩
  rcases q with ⟨i, x⟩ | (_ | _)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x with
      | keyGen =>
        cases keys <;> rcases p0 with _ | (_ | c) <;>
          uc_norm [deferredPkeMachine, pkeProtocol, relateDeferred, pending0Dist, StateT.run,
            Option.isNone_none, Option.isNone_some, Bool.and_true, Bool.false_and, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, PMF.map]
        exact PMF.bind_comm _ _ _
      | decrypt c =>
        cases keys <;> rcases p0 with _ | (_ | _) <;> simp [deferredPkeMachine, pkeProtocol,
          relateDeferred, pending0Dist, StateT.run, PMF.map]
      | poll =>
        rcases r0 with _ | (_ | _) <;> cases keys <;> simp [deferredPkeMachine, pkeProtocol,
          relateDeferred, StateT.run, PMF.map]
      | encrypt _ _ =>
        simp [deferredPkeMachine, pkeProtocol, relateDeferred, StateT.run, PMF.map]
    · cases x with
      | encrypt pk' m =>
        cases p1 <;> cases hv : E.validMsg κ m <;> simp [deferredPkeMachine, pkeProtocol,
          relateDeferred, pending1Dist, StateT.run, hv, PMF.map, Function.comp_def]
      | poll | keyGen | decrypt _ =>
        simp [deferredPkeMachine, pkeProtocol, relateDeferred, StateT.run, PMF.map]
  · rcases p0 with _ | (_ | _) <;> simp [deferredPkeMachine, pkeProtocol, relateDeferred,
      pending0Dist, StateT.run, PMF.map]
  · rcases p1 with _ | ⟨pk', m⟩ <;> uc_norm [deferredPkeMachine, pkeProtocol, relateDeferred,
      pending1Dist, StateT.run, PMF.map]
    exact PMF.bind_comm _ _ _

private theorem deferred_to_real_step (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (d : DeferredPKEState) :
    (Machine.closeEval (((corruptRouter C (deferredPkeMachine E κ)).handle q).run d)).bind
      (fun p => (relateDeferred E κ p.2).map (p.1, ·)) =
      (relateDeferred E κ d).bind
        (fun r => Machine.closeEval (((corruptRouter C (pkeProtocol E κ C)).handle q).run r)) := by
  have hstep (pq : (Fin 2 × PKEInput) ⊕ PKENetQ) (rq : RoutedNetQ 2 PKEInput PKENetQ)
      (f : protocolSpec 2 PKEInput PKEOutput PKENetQ Unit pq → RoutedNetR PKEOutput Unit)
      (h₁ : Machine.closeEval
          (((corruptRouter C (deferredPkeMachine E κ)).handle (.inr rq)).run d) =
        (Machine.closeEval (((deferredPkeMachine E κ).handle pq).run d)).map fun p => (f p.1, p.2))
      (h₂ : ∀ r, Machine.closeEval
          (((corruptRouter C (pkeProtocol E κ C)).handle (.inr rq)).run r) =
        (Machine.closeEval (((pkeProtocol E κ C).handle pq).run r)).map fun p => (f p.1, p.2)) :
      (Machine.closeEval
          (((corruptRouter C (deferredPkeMachine E κ)).handle (.inr rq)).run d)).bind
        (fun p => (relateDeferred E κ p.2).map (p.1, ·)) =
        (relateDeferred E κ d).bind fun r =>
          Machine.closeEval (((corruptRouter C (pkeProtocol E κ C)).handle (.inr rq)).run r) := by
    have hmid :
        ((Machine.closeEval (((deferredPkeMachine E κ).handle pq).run d)).map
            fun p => (f p.1, p.2)).bind (fun p => (relateDeferred E κ p.2).map (p.1, ·)) =
          (relateDeferred E κ d).bind fun r =>
            (Machine.closeEval (((pkeProtocol E κ C).handle pq).run r)).map
              fun p => (f p.1, p.2) := by
      rw [PMF.bind_map, ← PMF.map_bind, ← deferred_to_real_protocol_step E κ C pq d]
      refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
      exact congrArg (PMF.bind _) (funext fun p =>
        (PMF.map_comp (fun x => (p.1, x)) (relateDeferred E κ p.2) (fun q => (f q.1, q.2))).symm)
    exact (congrArg (PMF.bind · _) h₁).trans
      (hmid.trans (congrArg (PMF.bind _) (funext fun r => (h₂ r).symm)))
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inl_of_mem C _ hi, PMF.map]
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi]
      exact deferred_to_real_protocol_step E κ C (.inl (i, x)) d
  · by_cases hi : i ∈ C
    · exact hstep (.inl (i, x)) (.inl (i, x)) Sum.inl
        (closeEval_corruptRouter_inr_inl_mem C (deferredPkeMachine E κ) hi x d)
        (closeEval_corruptRouter_inr_inl_mem C (pkeProtocol E κ C) hi x)
    · uc_norm! [closeEval_corruptRouter_inr_inl_notMem C _ hi, PMF.map]
  · exact hstep (.inr nq) (.inr nq) Sum.inr
      (closeEval_corruptRouter_inr_inr C (deferredPkeMachine E κ) nq d)
      (closeEval_corruptRouter_inr_inr C (pkeProtocol E κ C) nq)

private def deferredInv (d : DeferredPKEState) : Prop :=
  (d.pending0 = some .keyGen → d.keys = none) ∧
    (∀ c, d.pending0 = some (.decrypt c) → d.keys.isSome = true)

private def deferredReady0ToIdeal (E : WordPKEScheme) (κ : ℕ)
    (keys : Option (List Bool × List Bool)) : Option RealReady0 → Option PKEReady0
  | none => none
  | some .keyReady => (keys.map Prod.fst).map .publicKey
  | some (.decrypt c) =>
    match keys with
    | some (_, sk) => some (.plaintext (E.decrypt κ sk c))
    | none => none

private def deferredToIdeal (E : WordPKEScheme) (κ : ℕ) (d : DeferredPKEState) :
    Option (List Bool × List Bool) × PKEState :=
  (d.keys,
    { secParam := κ
      decryptorCorrupt := true
      pk := d.keys.map Prod.fst
      pending0 := d.pending0
      ready0 := deferredReady0ToIdeal E κ d.keys d.ready0
      pending1 := d.pending1
      ready1 := d.ready1
      table := [] })

private theorem deferredInv_preserve (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (d : DeferredPKEState)
    (hd : deferredInv d) (a : execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ)
      (RoutedNetR PKEOutput Unit) q)
    (d' : DeferredPKEState)
    (hmem : (a, d') ∈ (Machine.closeEval
      (((corruptRouter C (deferredPkeMachine E κ)).handle q).run d)).support) :
    deferredInv d' := by
  rcases d with ⟨keys, p0, r0, p1, r1⟩
  have hprot : ∀ (pq : (Fin 2 × PKEInput) ⊕ PKENetQ) (r : protocolSpec 2 PKEInput PKEOutput
      PKENetQ Unit pq) (t : DeferredPKEState),
      (r, t) ∈ (Machine.closeEval (((deferredPkeMachine E κ).handle pq).run
        ⟨keys, p0, r0, p1, r1⟩)).support →
      deferredInv t := by
    intro pq r t ht
    rcases pq with ⟨i, x⟩ | (_ | _)
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        cases x <;>
        simp only [deferredPkeMachine, StateT.run, ↓reduceIte, one_ne_zero] at ht
      all_goals try split_ifs at ht with hcond
      all_goals try exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
        exact ⟨fun _ => Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hcond).1,
          fun _ h => nomatch h⟩
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
        exact ⟨fun h => (nomatch h), fun _ _ => (Bool.and_eq_true_iff.mp hcond).1⟩
      · rcases r0 with _ | (_ | c) <;> cases keys <;>
          exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
    · dsimp only [deferredPkeMachine, StateT.run] at ht
      rcases p0 with _ | (_ | c)
      · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
      · obtain ⟨_, _, hEq⟩ := Machine.mem_support_closeEval_bind.mp ht
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
        exact ⟨fun h => (nomatch h), fun _ h => (nomatch h)⟩
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
        exact ⟨fun h => (nomatch h), fun _ h => (nomatch h)⟩
    · dsimp only [deferredPkeMachine, StateT.run] at ht
      rcases p1 with _ | ⟨pk', m⟩
      · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hd
      · obtain ⟨_, _, hEq⟩ := Machine.mem_support_closeEval_bind.mp ht
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
        exact hd
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hi] at hmem
      exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)).2 ▸ hd
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi] at hmem
      exact hprot (.inl (i, x)) a d' hmem
  · by_cases hi : i ∈ C
    · uc_norm! [closeEval_corruptRouter_inr_inl_mem C _ hi] at hmem
      obtain ⟨⟨r, t⟩, ht, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      exact (Prod.mk.inj hEq).2 ▸ hprot (.inl (i, x)) r t ht
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hi] at hmem
      exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)).2 ▸ hd
  · uc_norm! [closeEval_corruptRouter_inr_inr C _ nq] at hmem
    obtain ⟨⟨r, t⟩, ht, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    exact (Prod.mk.inj hEq).2 ▸ hprot (.inr nq) r t ht

private theorem deferred_to_ideal_party_step (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : PKEInput) (d : DeferredPKEState) :
    (Machine.closeEval (((deferredPkeMachine E κ).handle (.inl (i, x))).run d)).map
      (fun p : Option PKEOutput × DeferredPKEState => (p.1, deferredToIdeal E κ p.2)) =
      (Machine.closeEval ((((fpke E.validMsg E.dummy).toProtocol κ C).handle (.inl (i, x))).run
        (deferredToIdeal E κ d).2)).map
        (fun p : Option PKEOutput × PKEState => (p.1, (deferredToIdeal E κ d).1, p.2)) := by
  rcases d with ⟨keys, p0, r0, p1, r1⟩
  fin_cases i
  · cases x with
    | keyGen | decrypt _ =>
      cases keys <;> cases p0 <;> simp [deferredPkeMachine, IdealFunctionality.toProtocol, fpke,
        PKEState.input, deferredToIdeal, StateT.run]
    | poll =>
      rcases r0 with _ | (_ | c) <;> cases keys <;> simp [deferredPkeMachine,
        IdealFunctionality.toProtocol, fpke, PKEState.input, deferredToIdeal, deferredReady0ToIdeal,
        StateT.run]
    | encrypt _ _ =>
      simp [deferredPkeMachine, IdealFunctionality.toProtocol, fpke, PKEState.input,
        deferredToIdeal, StateT.run]
  · cases x with
    | encrypt _ m =>
      cases p1 <;> cases hv : E.validMsg κ m <;> simp [deferredPkeMachine,
        IdealFunctionality.toProtocol, fpke, PKEState.input, deferredToIdeal, StateT.run, hv]
    | poll | keyGen | decrypt _ =>
      simp [deferredPkeMachine, IdealFunctionality.toProtocol, fpke, PKEState.input,
        deferredToIdeal, StateT.run]

private theorem deferred_to_ideal_step (E : WordPKEScheme) (κ : ℕ) {C : Finset (Fin 2)}
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (d : DeferredPKEState)
    (hd : deferredInv d) :
    (Machine.closeEval (((corruptRouter C (deferredPkeMachine E κ)).handle q).run d)).map
      (fun p => (p.1, deferredToIdeal E κ p.2)) =
      Machine.closeEval (((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).handle
        q).run (deferredToIdeal E κ d)) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inl_of_mem C _ hi, execMachine_handle_inl_of_mem _ _ _ _ hi]
    · uc_norm! [corruptRouter_handle_inl_of_notMem C (deferredPkeMachine E κ) hi,
        execMachine_handle_inl_of_notMem _ _ _ _ hi]
      exact deferred_to_ideal_party_step E κ C i x d
  let f : RoutedNetR PKEOutput Unit × DeferredPKEState →
      RoutedNetR PKEOutput Unit × (Option (List Bool × List Bool) × PKEState) :=
    fun p => (p.1, deferredToIdeal E κ p.2)
  refine Eq.trans ?_ (closeEval_execMachine_ideal_inr (fpke E.validMsg E.dummy) (pkeSim E) κ C q
    (deferredToIdeal E κ d).1 (deferredToIdeal E κ d).2).symm
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · refine (congrArg (PMF.map f)
        (closeEval_corruptRouter_inr_inl_mem C (deferredPkeMachine E κ) hi x d)).trans ?_
      have hStep := (PMF.map_comp _ _ _).symm.trans <|
        (congrArg (PMF.map fun p => (Sum.inl (β := Unit) p.1, p.2))
          ((deferred_to_ideal_party_step E κ C i x d).trans
            (congrArg (PMF.map _) (closeEval_toProtocol_inl _ _ _ _ _ _)))).trans
        (PMF.map_comp _ _ _)
      simp only [f, pkeSim, queryNet, StateT.run, fpke, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, idealNetOracle_inl, hi, ↓reduceIte,
        ProbOracleComp.runWith_pure, pmf_norm]
      simpa only [fpke, StateT.run, PMF.map, Function.comp_def, ProbComp.eval_pure,
        PMF.pure_bind] using hStep
    · refine (congrArg (PMF.map f)
        (closeEval_corruptRouter_inr_inl_notMem C (deferredPkeMachine E κ) hi x d)).trans ?_
      simp only [f, pkeSim, queryNet, StateT.run, fpke, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, idealNetOracle_inl, hi, ↓reduceIte, PMF.pure_bind,
        ProbOracleComp.runWith_pure, PMF.pure_map]
  · refine (congrArg (PMF.map f)
      (closeEval_corruptRouter_inr_inr C (deferredPkeMachine E κ) q d)).trans ?_
    rcases d with ⟨keys, p0, r0, p1, r1⟩
    cases q
    on_goal 1 => rcases p0 with _ | (_ | c)
    on_goal 2 => obtain rfl : keys = none := hd.1 rfl
    on_goal 3 => obtain ⟨⟨pk, sk⟩, rfl⟩ := Option.isSome_iff_exists.mp (hd.2 c rfl)
    on_goal 4 => cases p1
    all_goals
      dsimp only [f, deferredPkeMachine, deferredToIdeal, deferredReady0ToIdeal, StateT.run]
      simp only [pkeSim, queryNet, idealNetOracle_inr, fpke, PKEState.backdoor, StateT.run,
        Option.isNone_none, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.map_some,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, uc_norm, pmf_norm]

/-- Exact real/ideal execution equality when decryptor `0 : Fin 2` is statically corrupted:
`pkeProtocol E` with any adversary `A` induces the exact same output distribution as `fpke` with
`compSim (pkeSim E) A` for every environment `Z`, security parameter `κ`, and auxiliary input.

This holds under `pkeProtocol`'s sealed-key corruption model: `pkeProtocol E` ignores `C`, seals
`(pk, sk)` inside `RealPKEState` (`pending0` before `.deliver0`, `keys` thereafter), and discards
key-generation coins without exposing them on any port, so a statically corrupted decryptor
(`(0 : Fin 2) ∈ C`) only drives party `0`'s port interface via `corruptRouter C` and neither
learns `sk`/coins nor chooses `pk` (strictly weaker than Canetti–Herzog Byzantine decryptor
corruption with key exposure). -/
theorem eval_exec_pkeProtocol_of_mem {Q R : Type} (E : WordPKEScheme)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 PKEInput PKEOutput Q R) (κ : ℕ) (aux : List Bool) :
    (exec (pkeProtocol E) A C Z κ aux).eval =
      (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z κ aux).eval := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_compSim]
  set Z' := absorbAdversary C A Z κ aux
  change ((corruptRouter C (pkeProtocol E κ C)).run Z').eval =
    ((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).run Z').eval
  let oReal : (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) →
      StateT RealPKEState PMF _ := fun q s =>
    Machine.closeEval (((corruptRouter C (pkeProtocol E κ C)).handle q).run s)
  let oDef : (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) →
      StateT DeferredPKEState PMF _ := fun q s =>
    Machine.closeEval (((corruptRouter C (deferredPkeMachine E κ)).handle q).run s)
  let oIdeal : (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) →
      StateT (Option (List Bool × List Bool) × PKEState) PMF _ := fun q s =>
    Machine.closeEval
      (((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).handle q).run s)
  have hreal : ((corruptRouter C (pkeProtocol E κ C)).run Z').eval =
      (ProbOracleComp.runWith oReal Z' ⟨none, none, none, none, none⟩).map Prod.fst := by
    rw [SSP.eval_run_eq_runWith,
      show (corruptRouter C (pkeProtocol E κ C)).init.eval =
          PMF.pure ⟨none, none, none, none, none⟩ from by simp [corruptRouter, pkeProtocol]]
    exact PMF.pure_bind _ _
  have hideal : ((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).run Z').eval =
      (ProbOracleComp.runWith oIdeal Z'
        (deferredToIdeal E κ ⟨none, none, none, none, none⟩)).map Prod.fst := by
    rw [SSP.eval_run_eq_runWith,
      show (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).init.eval =
          PMF.pure (deferredToIdeal E κ ⟨none, none, none, none, none⟩) from by
        simp [execMachine, Machine.comp, Machine.liftRight, corruptRouter,
          IdealFunctionality.toProtocol, fpke, liftAdversary, pkeSim, h0,
          deferredToIdeal, deferredReady0ToIdeal]]
    exact PMF.pure_bind _ _
  rw [hreal, hideal]
  have hhop1 : (ProbOracleComp.runWith oDef Z' ⟨none, none, none, none, none⟩).map Prod.fst =
      (ProbOracleComp.runWith oReal Z' ⟨none, none, none, none, none⟩).map Prod.fst := by
    simpa [relateDeferred, pending0Dist, pending1Dist] using
      ProbOracleComp.runWith_map_fst_simulation oDef oReal (relateDeferred E κ)
        (deferred_to_real_step E κ C) Z' ⟨none, none, none, none, none⟩
  have hhop2 : (ProbOracleComp.runWith oDef Z' ⟨none, none, none, none, none⟩).map Prod.fst =
      (ProbOracleComp.runWith oIdeal Z'
        (deferredToIdeal E κ ⟨none, none, none, none, none⟩)).map Prod.fst :=
    ProbOracleComp.runWith_map_fst_of_invariant oDef oIdeal (deferredToIdeal E κ) deferredInv
      (deferredInv_preserve E κ C) (fun q s hs => deferred_to_ideal_step E κ q s hs) Z'
      ⟨none, none, none, none, none⟩ ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
  exact hhop1.symm.trans hhop2

end Cslib.Crypto.Protocols.UC
