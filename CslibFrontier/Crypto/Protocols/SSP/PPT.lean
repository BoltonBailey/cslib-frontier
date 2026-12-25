/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.SSP.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT certificates and computational hybrid theorems for state-separating proofs

This module equips the fixed-arity multi-session hybrid reductions of
`CslibFrontier.Crypto.Protocols.SSP.Hybrid` with strict polynomial-time certificates in this
library's word model (`UC.WordInterface`, `UC.PPTCertificate`, `UC.Machine.IsPPTFamily`,
`UC.Machine.IsReplyBounded`, `UC.EnvParam`), and derives asymptotic computational multi-session
hybrid theorems for heterogeneous sessions (`parFinDep`), uniform sessions (`parFin`), and sessions
sharing a global package (`globalWorld`).

## Modelling notes

* **Fixed session arity `m : ℕ`.** Each multi-session interface (`depSessionInterface`,
  `sessionInterface`) indexes a fixed finite number `m` of sessions by `Fin m` in the finite
  channel tag, so session routing adds zero payload-length overhead and works uniformly for all
  `m : ℕ` (including `m = 0`).
* **Uniform strict-PPT word model.** A security-parameter-indexed `Package` (`ℕ → Machine I E`) is
  certified via `UC.Machine.IsPPTFamily` at party rank `0` (`Finset (Fin 0)` is a subsingleton),
  and a `Distinguisher` (`ℕ → List Bool → ProbOracleComp E Bool`) is uniform strict oracle PPT in
  `encEnvParam` (unary `secParam`, unary `replyBound`, and `aux`), so its clock is
  `poly(κ + replyBound + |aux|)`.
* **Per-activation reply bounds (`Package.IsReplyBounded`) and reachable reply caps
  (`UC.Computational.ReplyCapOn`).** As in `UC.PPT.Link`, linking a strict-PPT distinguisher
  against a reduction package uses `Machine.IsReplyBounded` so an efficiently computable cap
  prevents internal reply truncation. In `isPPT_hybridDistinguisherDep`,
  `isPPT_hybridDistinguisher`, and `isPPT_globalDistinguisher`, only the sessions actually
  simulated inside hop `j₀` (`ideal j` for `j < j₀` and `real j` for `j₀ < j`) need strict-PPT and
  reply-bounded certificates. Because `Distinguisher.IsPPT` permits a `poly(κ + replyBound + |aux|)`
  clock while `SSP.advantage` evaluates untruncated runs (and leaves `|z κ|` unconstrained), pairing
  `Distinguisher.IsPPT` with untruncated `SSP.advantage` expresses `poly(κ + |z κ|)`-time
  indistinguishability only when all evaluated packages (including any global setup `G`) are
  reply-bounded or guarded by `UC.Computational.ReplyCapOn`. In
  `negligible_advantage_globalWorld_of_isPPT`, `G` is arbitrary because `globalReduction` forwards
  global queries without simulating `G`; without a reply bound or `UC.Computational.ReplyCapOn` on
  `G`, both `hsingle` and the conclusion quantify over superpolynomial/self-echo distinguishers.
  `negligible_advantage_globalWorld_of_isPPT_of_reachable` and
  `negligible_advantage_globalWorld_of_isPPT_of_isReplyBounded` provide the `ReplyCapOn`-guarded
  and `G.IsReplyBounded` variants (mirroring `UC.isPPT_globalExec_of_reachable`).
* **No implication to call budgets.** No implication is claimed between `Package.IsPPT` /
  `Distinguisher.IsPPT` and `Machine.IsBounded` / `OracleComp.IsQueryBounded`.

## Main definitions

* `Cslib.Crypto.Protocols.SSP.Package`, `Cslib.Crypto.Protocols.SSP.Distinguisher`:
  security-parameter-indexed package families and auxiliary-input distinguishers.
* `Cslib.Crypto.Protocols.SSP.depSessionInterface`,
  `Cslib.Crypto.Protocols.SSP.sessionInterface`: finite-channel `WordInterface` presentations for
  `depSessionSpec` and `sessionSpec`.
* `Cslib.Crypto.Protocols.SSP.Package.IsPPT`, `Cslib.Crypto.Protocols.SSP.Package.IsReplyBounded`,
  `Cslib.Crypto.Protocols.SSP.Distinguisher.IsPPT`: strict-PPT and reply-bounded predicates in this
  word model.

## Main results

* `Cslib.Crypto.Protocols.UC.finPiCodec`,
  `Cslib.Crypto.Protocols.UC.length_finPiCodec_update_le`: shared canonical-order `Fin m`
  dependent table `WordCodec` and single-entry update growth bound.
* `Cslib.Crypto.Protocols.SSP.isPPT_hybridReductionDep`,
  `Cslib.Crypto.Protocols.SSP.isReplyBounded_hybridReductionDep`,
  `Cslib.Crypto.Protocols.SSP.isPPT_hybridDistinguisherDep`,
  `Cslib.Crypto.Protocols.SSP.negligible_advantage_parFinDep_of_isPPT`: strict-PPT and
  reply-bounded certificates for `hybridReductionDep`, direct strict-PPT witness for
  `hybridDistinguisherDep`, and asymptotic computational heterogeneous multi-session hybrid
  theorem.
* `Cslib.Crypto.Protocols.SSP.isPPT_hybridReduction`,
  `Cslib.Crypto.Protocols.SSP.isReplyBounded_hybridReduction`,
  `Cslib.Crypto.Protocols.SSP.isPPT_hybridDistinguisher`,
  `Cslib.Crypto.Protocols.SSP.negligible_advantage_parFin_of_isPPT`: uniform-interface
  certificates for `hybridReduction` and `hybridDistinguisher`, and asymptotic computational
  multi-session hybrid theorem.
* `Cslib.Crypto.Protocols.SSP.isPPT_globalReduction`,
  `Cslib.Crypto.Protocols.SSP.isReplyBounded_globalReduction`,
  `Cslib.Crypto.Protocols.SSP.isPPT_globalDistinguisher`,
  `Cslib.Crypto.Protocols.SSP.replyCapOn_globalReduction_link`,
  `Cslib.Crypto.Protocols.SSP.negligible_advantage_globalWorld_of_isPPT`,
  `Cslib.Crypto.Protocols.SSP.negligible_advantage_globalWorld_of_isPPT_of_reachable`,
  `Cslib.Crypto.Protocols.SSP.negligible_advantage_globalWorld_of_isPPT_of_isReplyBounded`:
  global-setup certificates for `globalReduction` and `globalDistinguisher`, reachable reply-cap
  transport across `globalReduction`, and asymptotic computational global-setup multi-session
  hybrid theorems (for arbitrary `G`, under `UC.Computational.ReplyCapOn`, and for reply-bounded
  `G`).

## References

* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: context for package-based multi-session hybrid
  reductions. All strict-PPT word-model certificates here are library constructions for this word
  model.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: context for multi-session hybrid reductions sharing a global setup.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

section FinPiCodec

/-- Word codec for a dependent `Fin m`-indexed state family, storing each entry's bitstring in
canonical index order via `encFinFn m encBits` and decoding via `Decoder.finFn m Decoder.bits`. -/
@[expose] def finPiCodec {m : ℕ} {S : Fin m → Type} (c : (j : Fin m) → WordCodec (S j)) :
    WordCodec ((j : Fin m) → S j) where
  enc := ⟨fun s => encFinFn m encBits (fun j => (c j).enc (s j)), fun s₁ s₂ h => by
    have hw := (encFinFn m encBits).injective h
    funext j
    exact (c j).enc.injective (congrFun hw j)⟩
  decode w j := (c j).decode ((Decoder.finFn m Decoder.bits).decode w j)
  decode_enc s := by
    funext j
    change (c j).decode ((Decoder.finFn m Decoder.bits).decode
      (encFinFn m encBits fun i => (c i).enc (s i)) j) = s j
    rw [(Decoder.finFn m Decoder.bits).decode_enc]
    exact (c j).decode_enc (s j)

private theorem finPiCodec_enc_update {m : ℕ} {S : Fin m → Type} (c : (j : Fin m) → WordCodec (S j))
    (s : (j : Fin m) → S j) (j : Fin m) (v : S j) :
    (finPiCodec c).enc (Function.update s j v) =
      encFinFn m encBits (Function.update (fun i => (c i).enc (s i)) j ((c j).enc v)) := by
  refine congrArg (encFinFn m encBits) (funext fun i => ?_)
  by_cases h : i = j
  · subst h; simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

/-- Updating entry `j` of a `finPiCodec` table grows the encoded state by at most twice that
entry's growth. -/
theorem length_finPiCodec_update_le {m : ℕ} {S : Fin m → Type} (c : (j : Fin m) → WordCodec (S j))
    (s : (j : Fin m) → S j) (j : Fin m) (v : S j) {k : ℕ}
    (hk : ((c j).enc v).length ≤ ((c j).enc (s j)).length + k) :
    ((finPiCodec c).enc (Function.update s j v)).length ≤
      ((finPiCodec c).enc s).length + 2 * k := by
  rw [finPiCodec_enc_update]
  exact length_encFinFn_update_le encBits (fun i => (c i).enc (s i)) j ((c j).enc v) hk

/-- Normalizing a `finPiCodec` state word (`enc ∘ decode`) is polynomial-time whenever each
coordinate's normalization map is polynomial-time. -/
theorem computable_finPiCodec_normalize {m : ℕ} {P : Type} {encP : P ↪ List Bool}
    {S : Fin m → P → Type} (c : (j : Fin m) → (p : P) → WordCodec (S j p))
    (hc : ∀ j, ComputableInPolyTime
      (fun x : P × List Bool => (c j x.1).enc ((c j x.1).decode x.2))
      (encProd encP encBits) encBits) :
    ComputableInPolyTime
      (fun x : P × List Bool =>
        (finPiCodec fun j => c j x.1).enc ((finPiCodec fun j => c j x.1).decode x.2))
      (encProd encP encBits) encBits := by
  have _ := (Decoder.finFn m Decoder.bits).computableInPolyTime
  refine (ComputableInPolyTime.finFn fun j => ?_).of_enc_eq fun _ => rfl
  have hget : ComputableInPolyTime
      (fun x : P × List Bool => (x.1, (Decoder.finFn m Decoder.bits).decode x.2 j))
      (encProd encP encBits) (encProd encP encBits) := by
    realize_ppt
  exact (hc j).comp hget

/-- Replace entry `j` of a `finPiCodec`-encoded state word `w` with `newW`, normalizing every
other entry `k ≠ j` via `c k`. -/
@[expose] def finPiUpdateWord {m : ℕ} {S : Fin m → Type} (c : (k : Fin m) → WordCodec (S k))
    (j : Fin m) (w newW : List Bool) : List Bool :=
  let ws := (Decoder.finFn m Decoder.bits).decode w
  encFinFn m encBits (Function.update (fun k => (c k).enc ((c k).decode (ws k))) j newW)

/-- Updating entry `j` via `finPiUpdateWord` equals encoding the updated decoded `finPiCodec`
state table. -/
theorem finPiUpdateWord_eq {m : ℕ} {S : Fin m → Type} (c : (k : Fin m) → WordCodec (S k))
    (j : Fin m) (w : List Bool) (v : S j) :
    finPiUpdateWord c j w ((c j).enc v) =
      (finPiCodec c).enc (Function.update ((finPiCodec c).decode w) j v) :=
  (finPiCodec_enc_update c ((finPiCodec c).decode w) j v).symm

/-- Updating one entry of a `finPiCodec` state word via `finPiUpdateWord` is polynomial-time
whenever each entry codec normalizes in polynomial time. -/
theorem computable_finPiUpdateWord {m : ℕ} {P : Type} {encP : P ↪ List Bool}
    {S : Fin m → P → Type} (c : (k : Fin m) → (p : P) → WordCodec (S k p))
    (hc : ∀ k, ComputableInPolyTime
      (fun x : P × List Bool => (c k x.1).enc ((c k x.1).decode x.2))
      (encProd encP encBits) encBits) (j : Fin m) :
    ComputableInPolyTime
      (fun x : (P × List Bool) × List Bool => finPiUpdateWord (fun k => c k x.1.1) j x.1.2 x.2)
      (encProd (encProd encP encBits) encBits) encBits := by
  have _ := (Decoder.finFn m Decoder.bits).computableInPolyTime
  refine (ComputableInPolyTime.finFn fun k => ?_).of_enc_eq fun _ => rfl
  by_cases hk : k = j
  · subst hk
    simp only [Function.update_self]
    realize_ppt
  · simp only [Function.update_of_ne hk]
    have hget : ComputableInPolyTime
        (fun x : (P × List Bool) × List Bool =>
          (x.1.1, (Decoder.finFn m Decoder.bits).decode x.1.2 k))
        (encProd (encProd encP encBits) encBits) (encProd encP encBits) := by
      realize_ppt
    exact (hc k).comp hget

/-- Sampling a `Fin m` product of independent initial states encoded via `finPiCodec` is uniform
strict PPT whenever each coordinate's encoded initialization is uniform strict PPT. -/
theorem isPPTOn_finPiCodec_init {m : ℕ} {P : Type} {encP : P ↪ List Bool}
    {S : Fin m → P → Type} (initF : (j : Fin m) → (p : P) → ProbComp (S j p))
    (c : (j : Fin m) → (p : P) → WordCodec (S j p))
    (hinit : ∀ j, IsPPTOn encP encBits fun p => (c j p).enc <$> initF j p) :
    IsPPTOn encP encBits fun p =>
      (finPiCodec fun j => c j p).enc <$> OracleComp.pi fun j => initF j p := by
  have hpi := IsPPTOn.pi (input := encP) (output := encBits)
    (f := fun j p => (c j p).enc <$> initF j p) hinit
  refine (isPPTOn_iff_encoded.mp hpi).congr fun p => ?_
  rw [ProbComp.eval_map, ProbComp.eval_map]
  change PMF.map (encFinFn m encBits) _ =
    PMF.map (encFinFn m encBits ∘ fun (s : ∀ j, S j p) j => (c j p).enc (s j)) _
  rw [← PMF.map_comp]
  refine congrArg (PMF.map (encFinFn m encBits)) ?_
  rw [← ProbComp.eval_pi_map (β := fun _ => List Bool) _ (fun j s => (c j p).enc s)]

end FinPiCodec

end Cslib.Crypto.Protocols.UC

namespace Cslib.Crypto.Protocols.SSP

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Game Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Security-parameter-indexed packages, distinguishers, and session interfaces -/

/-- A security-parameter-indexed family of interactive packages importing `I` and exporting `E`. -/
abbrev Package {ιI ιE : Type} (I : ιI → Type) (E : ιE → Type) : Type 1 :=
  ℕ → Machine I E

/-- A security-parameter- and auxiliary-input-indexed distinguisher querying interface `E`. -/
abbrev Distinguisher {ιE : Type} (E : ιE → Type) : Type :=
  ℕ → List Bool → ProbOracleComp E Bool

private theorem computable_sigma_channel_word
    {m : ℕ} {C : Fin m → Type} [∀ j, Finite (C j)]
    {f : (j : Fin m) → C j → List Bool → List Bool}
    (hf : ∀ j, ComputableInPolyTime (fun p : C j × List Bool => f j p.1 p.2)
      (encProd (encFinite (C j)) encBits) encBits) :
    ComputableInPolyTime
      (fun p : ((j : Fin m) × C j) × List Bool => f p.1.1 p.1.2 p.2)
      (encProd (encFinite ((j : Fin m) × C j)) encBits) encBits := by
  refine ComputableInPolyTime.finite_cases
    (tagEncoding := encFinite ((j : Fin m) × C j))
    (tag := Prod.fst) (branch := fun choice p => f choice.1 choice.2 p.2) (by polytime) ?_
  rintro ⟨j, c⟩
  exact (hf j).comp (ComputableInPolyTime.pair
    (ComputableInPolyTime.const (encIn := encProd (encFinite ((j : Fin m) × C j)) encBits)
      (encOut := encFinite (C j)) c)
    (ComputableInPolyTime.snd _ _))

/-- Library construction (no cited definition): finite-channel word presentation of the
heterogeneous `m`-session interface `depSessionSpec E`, storing the session index `j : Fin m` in
the finite channel tag. -/
@[expose] def depSessionInterface {m : ℕ} {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    (iE : (j : Fin m) → WordInterface (E j)) : WordInterface (depSessionSpec E) where
  Channel := (j : Fin m) × (iE j).Channel
  channel q := ⟨q.1, (iE q.1).channel q.2⟩
  request q := (iE q.1).request q.2
  decodeQuery c w := ⟨c.1, (iE c.1).decodeQuery c.2 w⟩
  decodeQuery_request q := Sigma.ext rfl (heq_of_eq ((iE q.1).decodeQuery_request q.2))
  reply q := (iE q.1).reply q.2
  decodeReply q := (iE q.1).decodeReply q.2
  decodeReply_reply q r := (iE q.1).decodeReply_reply q.2 r
  replyNormalize c w := (iE c.1).replyNormalize c.2 w
  reply_decodeReply q w := (iE q.1).reply_decodeReply q.2 w
  computable_replyNormalize := by
    exact computable_sigma_channel_word fun j => (iE j).computable_replyNormalize
  requestNormalize c w := (iE c.1).requestNormalize c.2 w
  request_decodeQuery c w := by
    have ⟨hch, hreq⟩ := (iE c.1).request_decodeQuery c.2 w
    exact ⟨Sigma.ext rfl (heq_of_eq hch), hreq⟩
  computable_requestNormalize := by
    exact computable_sigma_channel_word fun j => (iE j).computable_requestNormalize

private theorem computable_prod_channel_word
    {m : ℕ} {C : Type} [Finite C] {f : C → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : C × List Bool => f p.1 p.2)
      (encProd (encFinite C) encBits) encBits) :
    ComputableInPolyTime
      (fun p : (Fin m × C) × List Bool => f p.1.2 p.2)
      (encProd (encFinite (Fin m × C)) encBits) encBits := by
  have _ : ComputableInPolyTime (Prod.snd : Fin m × C → C)
      (encFinite (Fin m × C)) (encFinite C) := ComputableInPolyTime.of_finite _
  realize_ppt

/-- Library construction (no cited definition): finite-channel word presentation of the uniform
`m`-session interface `sessionSpec m E`, storing the session index `j : Fin m` in the finite
channel tag. -/
@[expose] def sessionInterface (m : ℕ) {ι : Type} {E : ι → Type}
    (iE : WordInterface E) : WordInterface (sessionSpec m E) where
  Channel := Fin m × iE.Channel
  channel q := (q.1, iE.channel q.2)
  request q := iE.request q.2
  decodeQuery c w := (c.1, iE.decodeQuery c.2 w)
  decodeQuery_request q := Prod.ext rfl (iE.decodeQuery_request q.2)
  reply q := iE.reply q.2
  decodeReply q := iE.decodeReply q.2
  decodeReply_reply q r := iE.decodeReply_reply q.2 r
  replyNormalize c w := iE.replyNormalize c.2 w
  reply_decodeReply q w := iE.reply_decodeReply q.2 w
  computable_replyNormalize := by exact computable_prod_channel_word iE.computable_replyNormalize
  requestNormalize c w := iE.requestNormalize c.2 w
  request_decodeQuery c w := by
    have ⟨hch, hreq⟩ := iE.request_decodeQuery c.2 w
    exact ⟨Prod.ext rfl hch, hreq⟩
  computable_requestNormalize := by
    exact computable_prod_channel_word iE.computable_requestNormalize

/-- Library construction (no cited definition): a package family is strict PPT in this word model
when it admits a `UC.PPTCertificate` (at party rank `0`). -/
@[expose] def Package.IsPPT {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Package I E) (iI : WordInterface I) (iE : WordInterface E) : Prop :=
  Machine.IsPPTFamily (n := 0) (fun κ _ => M κ) iI iE

/-- Library construction (no cited definition): a package family is reply-bounded in this word model
when every supported exported reply fits within a polynomial in `encPPTParam 0`. -/
@[expose] def Package.IsReplyBounded {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Package I E) (iI : WordInterface I) (iE : WordInterface E) : Prop :=
  Machine.IsReplyBounded (n := 0) (fun κ _ => M κ) iI iE

/-- Library construction (no cited definition): a distinguisher is uniform strict oracle PPT for
`iE` when one uniform strict oracle-PPT machine simulates `ProbOracleComp.lowerWith iE e.replyBound
(A e.secParam e.aux)` on `encEnvParam`. Because `encEnvParam` encodes both `secParam` and
`replyBound` in unary alongside `aux`, the machine's clock is `poly(κ + replyBound + |aux|)`.
Pairing `Distinguisher.IsPPT` with untruncated `SSP.advantage` therefore expresses
`poly(κ + |z κ|)`-time indistinguishability only when the evaluated packages (including any global
setup `G`) are reply-bounded (`Package.IsReplyBounded`) or guarded by `UC.Computational.ReplyCapOn`
(and `|z κ|` is unconstrained by this predicate). -/
@[expose] def Distinguisher.IsPPT {ιE : Type} {E : ιE → Type}
    (A : Distinguisher E) (iE : WordInterface E) : Prop :=
  IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool fun e =>
    ProbOracleComp.lowerWith iE e.replyBound (A e.secParam e.aux)

/-! ### Shared finite-table state codec for multi-session reductions -/

section ExceptState

private def exceptEntryCodec {m : ℕ} {j₀ : Fin m} {S : {j : Fin m // j ≠ j₀} → Type}
    (codecs : (i : {j : Fin m // j ≠ j₀}) → WordCodec (S i)) (j : Fin m) :
    WordCodec ((h : j ≠ j₀) → S ⟨j, h⟩) where
  enc := ⟨fun s => if h : j = j₀ then [] else (codecs ⟨j, h⟩).enc (s h), fun a b hab => by
    funext h
    simp only [dite_eq_right h] at hab
    exact (codecs ⟨j, h⟩).enc.injective hab⟩
  decode w h := (codecs ⟨j, h⟩).decode w
  decode_enc s := by
    funext h
    simp only [Function.Embedding.coeFn_mk, dite_eq_right h, (codecs ⟨j, h⟩).decode_enc]

private abbrev exceptStateCodec {m : ℕ} {j₀ : Fin m} {S : {j : Fin m // j ≠ j₀} → Type}
    (codecs : (i : {j : Fin m // j ≠ j₀}) → WordCodec (S i)) :
    WordCodec ((j : Fin m) → (h : j ≠ j₀) → S ⟨j, h⟩) :=
  finPiCodec (exceptEntryCodec codecs)

private theorem computable_exceptEntryNormalize {m : ℕ} {j₀ : Fin m}
    {S : {j : Fin m // j ≠ j₀} → ℕ → Type}
    (codecs : (i : {j : Fin m // j ≠ j₀}) → (κ : ℕ) → Finset (Fin 0) → WordCodec (S i κ))
    (hnorm : ∀ i, ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool =>
        (codecs i x.1.secParam x.1.corrupted).enc
          ((codecs i x.1.secParam x.1.corrupted).decode x.2))
      (encProd (encPPTParam 0) encBits) encBits)
    (j : Fin m) :
    ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool =>
        (exceptEntryCodec (fun i => codecs i x.1.secParam x.1.corrupted) j).enc
          ((exceptEntryCodec (fun i => codecs i x.1.secParam x.1.corrupted) j).decode x.2))
      (encProd (encPPTParam 0) encBits) encBits := by
  by_cases h : j = j₀
  · subst h
    exact (ComputableInPolyTime.const (encIn := encProd (encPPTParam 0) encBits)
      (encOut := encBits) []).of_enc_eq fun _ => by simp [exceptEntryCodec]
  · exact (hnorm ⟨j, h⟩).of_enc_eq fun _ => by simp [exceptEntryCodec, dite_eq_right h]

private theorem computable_exceptNormalize {m : ℕ} {j₀ : Fin m}
    {S : {j : Fin m // j ≠ j₀} → ℕ → Type}
    (codecs : (i : {j : Fin m // j ≠ j₀}) → (κ : ℕ) → Finset (Fin 0) → WordCodec (S i κ))
    (hnorm : ∀ i, ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool =>
        (codecs i x.1.secParam x.1.corrupted).enc
          ((codecs i x.1.secParam x.1.corrupted).decode x.2))
      (encProd (encPPTParam 0) encBits) encBits) :
    ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool =>
        (exceptStateCodec fun i => codecs i x.1.secParam x.1.corrupted).enc
          ((exceptStateCodec fun i => codecs i x.1.secParam x.1.corrupted).decode x.2))
      (encProd (encPPTParam 0) encBits) encBits :=
  computable_finPiCodec_normalize
    (fun j (p : PPTParam 0) => exceptEntryCodec (fun i => codecs i p.secParam p.corrupted) j)
    (computable_exceptEntryNormalize codecs hnorm)

private theorem finPiUpdateWord_except_eq {m : ℕ} {j₀ : Fin m} {S : {j : Fin m // j ≠ j₀} → Type}
    (codecs : (i : {j : Fin m // j ≠ j₀}) → WordCodec (S i))
    {j : Fin m} (hj : j ≠ j₀) (w : List Bool) (s' : S ⟨j, hj⟩) :
    finPiUpdateWord (exceptEntryCodec codecs) j w ((codecs ⟨j, hj⟩).enc s') =
      (exceptStateCodec codecs).enc
        (Function.update ((exceptStateCodec codecs).decode w) j fun _ => s') := by
  simpa only [exceptEntryCodec, Function.Embedding.coeFn_mk, dite_eq_right hj] using
    finPiUpdateWord_eq (exceptEntryCodec codecs) j w (fun _ => s')

private theorem isPPTOn_exceptInit {m : ℕ} {j₀ : Fin m}
    {S : {j : Fin m // j ≠ j₀} → ℕ → Type}
    (initF : (i : {j : Fin m // j ≠ j₀}) → (κ : ℕ) → ProbComp (S i κ))
    (codecs : (i : {j : Fin m // j ≠ j₀}) → (κ : ℕ) → Finset (Fin 0) → WordCodec (S i κ))
    (hinit : ∀ i, IsPPTOn (encPPTParam 0) encBits fun p =>
      (codecs i p.secParam p.corrupted).enc <$> initF i p.secParam) :
    IsPPTOn (encPPTParam 0) encBits fun p =>
      (exceptStateCodec fun i => codecs i p.secParam p.corrupted).enc <$>
        OracleComp.pi fun j : Fin m =>
          if h : j = j₀ then pure fun h' => absurd h h'
          else (fun s (_ : j ≠ j₀) => s) <$> initF ⟨j, h⟩ p.secParam :=
  isPPTOn_finPiCodec_init (P := PPTParam 0)
    (S := fun j p => (h : j ≠ j₀) → S ⟨j, h⟩ p.secParam)
    (fun j (p : PPTParam 0) =>
      if h : j = j₀ then pure fun h' => absurd h h'
      else (fun s (_ : j ≠ j₀) => s) <$> initF ⟨j, h⟩ p.secParam)
    (fun j (p : PPTParam 0) => exceptEntryCodec (fun i => codecs i p.secParam p.corrupted) j)
    fun j => by
      by_cases h : j = j₀
      · refine (ComputableInPolyTime.const (encIn := encPPTParam 0) (encOut := encBits)
            []).isPPTOn.congr fun p => ?_
        simp only [dite_eq_left h, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
          exceptEntryCodec, Function.Embedding.coeFn_mk]
      · refine (hinit ⟨j, h⟩).congr fun p => ?_
        simp only [dite_eq_right h, Functor.map_map, ProbComp.eval_map, exceptEntryCodec,
          Function.Embedding.coeFn_mk]

private def sumExceptGrowth {m : ℕ} {j₀ : Fin m}
    (g : {j : Fin m // j ≠ j₀} → PPTParam 0 → List Bool → ℕ)
    (p : PPTParam 0) (w : List Bool) : ℕ :=
  2 * ∑ i : {j : Fin m // j ≠ j₀}, g i p w

private theorem run_lowerWith_empty_eq_closeProgram {α : Type} (rb : ℕ)
    (p : ProbOracleComp OracleSpec.empty α) :
    (ProbOracleComp.lowerWith WordInterface.empty rb p).run (fun _ => pure []) =
      Machine.closeProgram p := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.run_simulate]
  exact congrArg (fun O => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin O) p)
    (funext fun q => q.elim)

/-- Library infrastructure (no cited result): any outcome in the closed-program evaluation support
of an empty-oracle computation lies in the lowered oracle support. -/
theorem mem_support_lowerWith_empty_of_mem_closeProgram {α : Type} (rb : ℕ)
    (p : ProbOracleComp OracleSpec.empty α) {x : α}
    (hx : x ∈ (Machine.closeProgram p).eval.support) :
    x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty rb p) := by
  have hmem : (x, ()) ∈ (ProbOracleComp.runWith (State := Unit) (fun q => q.1.elim)
      (ProbOracleComp.lowerWith WordInterface.empty rb p) ()).support := by
    rw [runWith_lowerWith_empty, PMF.mem_support_map_iff]
    exact ⟨x, hx, rfl⟩
  exact ProbOracleComp.mem_support_of_mem _ hmem

private theorem liftInr_eq_adapt_inr {ιE ιI α : Type} {E : ιE → Type} {I : ιI → Type}
    (iE : WordInterface E) (iI : WordInterface I) (p : ProbOracleComp I α) :
    liftInr (E := E) p = (WordInterface.PortMap.inr iE iI).adapt p := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · p)
    (funext fun | .inl _ => rfl | .inr _ => (id_map _).symm)

private theorem hybridFamily_except_prop {m : ℕ} {ιI : Type} {I : ιI → Type}
    {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    (P : (j : Fin m) → Package I (E j) → Prop)
    {real ideal : (j : Fin m) → Package I (E j)} {j₀ : Fin m}
    (hreal : ∀ j, j₀ < j → P j (real j)) (hideal : ∀ j, j < j₀ → P j (ideal j))
    (i : {j : Fin m // j ≠ j₀}) :
    P i.val (fun κ => hybridFamily (fun j => real j κ) (fun j => ideal j κ) j₀.val i.val) := by
  by_cases hlt : i.val.val < j₀.val
  · simpa only [hybridFamily, ite_eq_left hlt] using hideal i.val hlt
  · have hgt : j₀ < i.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm i.property)
    simpa only [hybridFamily, ite_eq_right hlt] using hreal i.val hgt

private theorem single_le_exceptSum {m : ℕ} {j₀ : Fin m}
    (f : {j : Fin m // j ≠ j₀} → ℕ) (i : {j : Fin m // j ≠ j₀}) :
    f i ≤ ∑ k : {j : Fin m // j ≠ j₀}, f k :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem mem_support_lowerWith_forward {ιJ β : Type} {J : ιJ → Type}
    (iJ : WordInterface J) (rb : ℕ) (q : ιJ) (r : β) {x : J q × β}
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iJ rb
      ((fun a => (a, r)) <$> ProbOracleComp.query (spec := J) q))) :
    (∃ w : List Bool, x.1 = iJ.decodeReply q (w.take rb)) ∧ x.2 = r := by
  supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery] with
    ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl⟩
  exact ⟨⟨w, rfl⟩, rfl⟩

private theorem preserve_forward_step {ιJ β : Type} {J : ιJ → Type}
    (iJ : WordInterface J) (rb : ℕ) (q : ιJ) (r : β) (f : J q → List Bool)
    (enc : β → List Bool) {res : List Bool × List Bool} {g : ℕ}
    (hres : res ∈ OracleComp.support ((fun result : J q × β => (f result.1, enc result.2)) <$>
      ProbOracleComp.lowerWith iJ rb
        ((fun a => (a, r)) <$> ProbOracleComp.query (spec := J) q))) :
    res.2.length ≤ (enc r).length + g := by
  rcases OracleComp.mem_supportWith_map_iff.mp hres with ⟨x, hx, rfl⟩
  rw [(mem_support_lowerWith_forward iJ rb q r hx).2]
  exact Nat.le_add_right _ _

private theorem negligible_of_le_fin_sum {m : ℕ} {f : ℕ → ℝ≥0} {g : Fin m → ℕ → ℝ≥0}
    (hsum : ∀ j, Negligible (g j)) (hle : ∀ κ, f κ ≤ ∑ j : Fin m, g j κ) : Negligible f := by
  refine negligible_of_le ?_ hle
  rw [← Finset.sum_fn]
  exact Negligible.sum Finset.univ fun j _ => hsum j

private theorem isPPT_forward_branch {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    (cI : iI.Channel)
    (norm : PPTParam 0 → List Bool → List Bool)
    (hnorm : ComputableInPolyTime (fun x : PPTParam 0 × List Bool => norm x.1 x.2)
      (encProd (encPPTParam 0) encBits) encBits) :
    IsOraclePPTOn (Operation := iI.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x =>
        (fun r => (r, norm x.1 x.2.2)) <$>
          (iI.reply (iI.decodeQuery cI x.2.1.2) <$>
            ProbOracleComp.lowerWith iI x.1.replyBound
              (ProbOracleComp.query (spec := I) (iI.decodeQuery cI x.2.1.2)))) :=
  (iI.isOraclePPTOn_lowerWith_decodeQuery
    (ch := fun _ : PPTParam 0 × (iE.Channel × List Bool) × List Bool => cI)
    (word := fun x => x.2.1.2) (limit := fun x => x.1.replyBound)
    (by unfold encHandlerCall; realize_ppt)
    (by unfold encHandlerCall; realize_ppt)
    (by unfold encHandlerCall; realize_ppt)).map_with
    (f := fun x r => (r, norm x.1 x.2.2))
    (by unfold encHandlerCall; realize_ppt)

private theorem computable_exceptCallPrep {ChOut ChIn : Type} [Finite ChOut] [Finite ChIn]
    {m : ℕ} (cIn : ChIn) (j : Fin m) :
    ComputableInPolyTime
      (fun x : PPTParam 0 × (ChOut × List Bool) × List Bool =>
        (x.1, (cIn, x.2.1.2), (Decoder.finFn m Decoder.bits).decode x.2.2 j))
      (encHandlerCall (encPPTParam 0) (encFinite ChOut) encBits)
      (encHandlerCall (encPPTParam 0) (encFinite ChIn) encBits) := by
  have _ := (Decoder.finFn m Decoder.bits).computableInPolyTime
  unfold encHandlerCall
  realize_ppt

private theorem preserve_except_step {m : ℕ} {j₀ : Fin m}
    {ιI : {j : Fin m // j ≠ j₀} → Type} {I : (i : {j : Fin m // j ≠ j₀}) → ιI i → Type}
    {ιE : {j : Fin m // j ≠ j₀} → Type} {E : (i : {j : Fin m // j ≠ j₀}) → ιE i → Type}
    {iI : (i : {j : Fin m // j ≠ j₀}) → WordInterface (I i)}
    {iE : (i : {j : Fin m // j ≠ j₀}) → WordInterface (E i)}
    {F : (i : {j : Fin m // j ≠ j₀}) → Package (I i) (E i)}
    (certs : (i : {j : Fin m // j ≠ j₀}) →
      PPTCertificate (n := 0) (fun κ _ => F i κ) (iI i) (iE i))
    (p : PPTParam 0) {j : Fin m} (hj : j ≠ j₀) (cE : (iE ⟨j, hj⟩).Channel) (req : List Bool)
    (r : (k : Fin m) → (h : k ≠ j₀) → (F ⟨k, h⟩ p.secParam).State)
    (x : E ⟨j, hj⟩ ((iE ⟨j, hj⟩).decodeQuery cE req) × (F ⟨j, hj⟩ p.secParam).State)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith (iI ⟨j, hj⟩) p.replyBound
      (((F ⟨j, hj⟩ p.secParam).handle ((iE ⟨j, hj⟩).decodeQuery cE req)).run (r j hj)))) :
    ((exceptStateCodec fun i => (certs i).codec p.secParam p.corrupted).enc
      (Function.update r j fun _ => x.2)).length ≤
      ((exceptStateCodec fun i => (certs i).codec p.secParam p.corrupted).enc r).length +
        sumExceptGrowth (fun i => (certs i).growth) p req := by
  have hmem : ((iE ⟨j, hj⟩).reply ((iE ⟨j, hj⟩).decodeQuery cE req) x.1,
      ((certs ⟨j, hj⟩).codec p.secParam p.corrupted).enc x.2) ∈
      OracleComp.support (wordHandle (fun κ _ => F ⟨j, hj⟩ κ) (iI ⟨j, hj⟩) (iE ⟨j, hj⟩)
        (certs ⟨j, hj⟩).codec p (cE, req)
        (((certs ⟨j, hj⟩).codec p.secParam p.corrupted).enc (r j hj))) := by
    rw [wordHandle, ((certs ⟨j, hj⟩).codec p.secParam p.corrupted).decode_enc,
      OracleComp.mem_supportWith_map_iff]
    exact ⟨x, hx, rfl⟩
  have hstep := (certs ⟨j, hj⟩).preserve p (cE, req) (r j hj) _ hmem
  dsimp only at hstep
  exact (length_finPiCodec_update_le
    (exceptEntryCodec fun i => (certs i).codec p.secParam p.corrupted) r j (fun _ => x.2)
    (by simpa only [exceptEntryCodec, Function.Embedding.coeFn_mk, dite_eq_right hj] using
      hstep)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (single_le_exceptSum (fun i => (certs i).growth p req) ⟨j, hj⟩)) _)

private theorem isPPT_except_update_step {m : ℕ} {j₀ : Fin m} {ChOut Op : Type}
    [Finite ChOut] [DecidableEq Op]
    {S : {j : Fin m // j ≠ j₀} → ℕ → Type}
    (codecs : (i : {j : Fin m // j ≠ j₀}) → (κ : ℕ) → Finset (Fin 0) → WordCodec (S i κ))
    (hnorm : ∀ i, ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool =>
        (codecs i x.1.secParam x.1.corrupted).enc
          ((codecs i x.1.secParam x.1.corrupted).decode x.2))
      (encProd (encPPTParam 0) encBits) encBits)
    (j : Fin m)
    {step : PPTParam 0 × (ChOut × List Bool) × List Bool →
      FunctionOracleComp Op (List Bool × List Bool)}
    (hstep : IsOraclePPTOn (Operation := Op)
      (encHandlerCall (encPPTParam 0) (encFinite ChOut) encBits) (encProd encBits encBits) step) :
    IsOraclePPTOn (Operation := Op)
      (encHandlerCall (encPPTParam 0) (encFinite ChOut) encBits) (encProd encBits encBits)
      (fun x => (fun res => (res.1,
        finPiUpdateWord (exceptEntryCodec fun i => codecs i x.1.secParam x.1.corrupted)
          j x.2.2 res.2)) <$> step x) :=
  hstep.map_with (f := fun x res => (res.1,
      finPiUpdateWord (exceptEntryCodec fun i => codecs i x.1.secParam x.1.corrupted)
        j x.2.2 res.2)) (by
    have _ := computable_finPiUpdateWord
      (fun k (p : PPTParam 0) => exceptEntryCodec (fun i => codecs i p.secParam p.corrupted) k)
      (computable_exceptEntryNormalize codecs hnorm) j
    unfold encHandlerCall
    realize_ppt)

private abbrev exceptMachine {m : ℕ} {j₀ : Fin m}
    {ιI : {j : Fin m // j ≠ j₀} → Type} {I : (i : {j : Fin m // j ≠ j₀}) → ιI i → Type}
    {ιE : {j : Fin m // j ≠ j₀} → Type} {E : (i : {j : Fin m // j ≠ j₀}) → ιE i → Type}
    {F : (i : {j : Fin m // j ≠ j₀}) → Package (I i) (E i)}
    {ιJ ιK : Type} {J : ιJ → Type} {K : ιK → Type}
    (handleFn : (κ : ℕ) → (q : ιK) →
      StateT ((j : Fin m) → (h : j ≠ j₀) → (F ⟨j, h⟩ κ).State) (ProbOracleComp J) (K q))
    (κ : ℕ) : Machine J K where
  State := (j : Fin m) → (h : j ≠ j₀) → (F ⟨j, h⟩ κ).State
  init := OracleComp.pi fun j =>
    if h : j = j₀ then pure fun h' => absurd h h'
    else (fun s (_ : j ≠ j₀) => s) <$> (F ⟨j, h⟩ κ).init
  handle := handleFn κ

private theorem mkExceptPPTFamily {m : ℕ} {j₀ : Fin m}
    {ιI : {j : Fin m // j ≠ j₀} → Type} {I : (i : {j : Fin m // j ≠ j₀}) → ιI i → Type}
    {ιE : {j : Fin m // j ≠ j₀} → Type} {E : (i : {j : Fin m // j ≠ j₀}) → ιE i → Type}
    {iI : (i : {j : Fin m // j ≠ j₀}) → WordInterface (I i)}
    {iE : (i : {j : Fin m // j ≠ j₀}) → WordInterface (E i)}
    {F : (i : {j : Fin m // j ≠ j₀}) → Package (I i) (E i)}
    {ιJ ιK : Type} {J : ιJ → Type} {K : ιK → Type}
    {iJ : WordInterface J} {iK : WordInterface K}
    (handleFn : (κ : ℕ) → (q : ιK) →
      StateT ((j : Fin m) → (h : j ≠ j₀) → (F ⟨j, h⟩ κ).State) (ProbOracleComp J) (K q))
    (certs : (i : {j : Fin m // j ≠ j₀}) →
      PPTCertificate (n := 0) (fun κ _ => F i κ) (iI i) (iE i))
    (hhandle : ∀ ch : iK.Channel, IsOraclePPTOn (Operation := iJ.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iK.Channel) encBits) (encProd encBits encBits)
      (fun x => wordHandle (fun κ _ => exceptMachine (F := F) handleFn κ)
        iJ iK (fun κ C => exceptStateCodec fun i => (certs i).codec κ C)
        x.1 (ch, x.2.1.2) x.2.2))
    (hpreserve : ∀ (p : PPTParam 0) (req : iK.Channel × List Bool)
      (r : (j : Fin m) → (h : j ≠ j₀) → (F ⟨j, h⟩ p.secParam).State) (res : List Bool × List Bool),
      let q := iK.decodeQuery req.1 req.2
      res ∈ OracleComp.support
        ((fun result => (iK.reply q result.1,
            (exceptStateCodec fun i => (certs i).codec p.secParam p.corrupted).enc result.2)) <$>
          ProbOracleComp.lowerWith iJ p.replyBound ((handleFn p.secParam q).run r)) →
      res.2.length ≤
        ((exceptStateCodec fun i => (certs i).codec p.secParam p.corrupted).enc r).length +
          sumExceptGrowth (fun i => (certs i).growth) p req.2) :
    Package.IsPPT (exceptMachine (F := F) handleFn) iJ iK :=
  ⟨{
    codec := fun κ C => exceptStateCodec fun i => (certs i).codec κ C
    init := isPPTOn_exceptInit (fun i κ => (F i κ).init) (fun i => (certs i).codec)
      fun i => (certs i).init
    normalize := computable_exceptNormalize (fun i => (certs i).codec)
      fun i => (certs i).normalize
    growth := sumExceptGrowth fun i => (certs i).growth
    growth_poly := (PolyBounded.const 2).mul (PolyBounded.sum Finset.univ fun i _ =>
      (certs i).growth_poly)
    handle := IsOraclePPTOn.finite_cases (Operation := iJ.Channel)
      (tagEncoding := encFinite iK.Channel)
      (tag := fun x : PPTParam 0 × (iK.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch (x : PPTParam 0 × (iK.Channel × List Bool) × List Bool) =>
        wordHandle (fun κ _ => exceptMachine (F := F) handleFn κ)
          iJ iK (fun κ C => exceptStateCodec fun i => (certs i).codec κ C)
          x.1 (ch, x.2.1.2) x.2.2)
      (by
        unfold encHandlerCall
        realize_ppt)
      hhandle
    preserve := fun p req r res hres => by
      dsimp only [wordHandle] at hres
      rw [(exceptStateCodec fun i => (certs i).codec p.secParam p.corrupted).decode_enc r] at hres
      exact hpreserve p req r res hres }⟩

end ExceptState

/-! ### Heterogeneous hybrid reduction (`hybridReductionDep`, `hybridDistinguisherDep`) -/

section DepHybrid

private theorem handle_hybridReductionDep_branch {m : ℕ}
    {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {iE : (j : Fin m) → WordInterface (E j)} {j₀ : Fin m}
    {F : (i : {j : Fin m // j ≠ j₀}) → Package OracleSpec.empty (E i.val)}
    (certs : (i : {j : Fin m // j ≠ j₀}) →
      PPTCertificate (n := 0) (fun κ _ => F i κ) WordInterface.empty (iE i.val))
    (ch : (depSessionInterface iE).Channel) :
    let codec : StateCodec (n := 0) (fun κ _ => hybridReductionDep j₀ fun i => F i κ) :=
      fun κ C => exceptStateCodec fun i => (certs i).codec κ C
    IsOraclePPTOn (Operation := (iE j₀).Channel)
      (encHandlerCall (encPPTParam 0) (encFinite (depSessionInterface iE).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fun κ _ => hybridReductionDep j₀ fun i => F i κ)
        (iE j₀) (depSessionInterface iE) codec x.1 (ch, x.2.1.2) x.2.2) := by
  intro codec
  have hnorm := computable_exceptNormalize (fun i => (certs i).codec) fun i => (certs i).normalize
  rcases ch with ⟨j, cE⟩
  by_cases hj : j = j₀
  · subst hj
    refine (isPPT_forward_branch (iE := depSessionInterface iE) cE
      (fun p w => (codec p.secParam p.corrupted).enc ((codec p.secParam p.corrupted).decode w))
      hnorm).congr fun x _ _ _ => ?_
    simp only [wordHandle, depSessionInterface, hybridReductionDep, codec, StateT.run,
      ProbOracleComp.lowerWith, Functor.map_map]
    rfl
  · let i : {j : Fin m // j ≠ j₀} := ⟨j, hj⟩
    have hstep := ((certs i).handle.isPPTOn_runEmptyOracle.preprocess
      (computable_exceptCallPrep (ChOut := (depSessionInterface iE).Channel)
        cE j)).isOraclePPTOn (Operation := (iE j₀).Channel)
    refine (isPPT_except_update_step (ChOut := (depSessionInterface iE).Channel)
      (fun k => (certs k).codec) (fun k => (certs k).normalize) j hstep).congr
      fun x _ _ _ => ?_
    refine congrArg (fun prog => ProbOracleComp.runWith _ prog _) ?_
    dsimp only [wordHandle]
    rw [ProbOracleComp.run_map, run_lowerWith_empty_eq_closeProgram, ProbOracleComp.sample_map,
      Functor.map_map]
    conv_rhs =>
      dsimp only [depSessionInterface, hybridReductionDep, StateT.run]
      rw [dite_eq_right hj, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_sample, Functor.map_map]
    exact congrArg (· <$> ProbOracleComp.sample _) (funext fun res => Prod.ext rfl
      (finPiUpdateWord_except_eq (fun k => (certs k).codec x.1.secParam x.1.corrupted) hj x.2.2
        res.2))

/-- Library infrastructure (no cited result): `hybridReductionDep` is strict PPT whenever every
simulated session `F i` (`i ≠ j₀`) is strict PPT. -/
theorem isPPT_hybridReductionDep {m : ℕ}
    {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {iE : (j : Fin m) → WordInterface (E j)} (j₀ : Fin m)
    {F : (i : {j : Fin m // j ≠ j₀}) → Package OracleSpec.empty (E i.val)}
    (hF : ∀ i, (F i).IsPPT WordInterface.empty (iE i.val)) :
    Package.IsPPT (fun κ => hybridReductionDep j₀ fun i => F i κ)
      (iE j₀) (depSessionInterface iE) := by
  have certs : (i : {j : Fin m // j ≠ j₀}) →
      PPTCertificate (n := 0) (fun κ _ => F i κ) WordInterface.empty (iE i.val) :=
    fun i => Classical.choice (hF i)
  refine mkExceptPPTFamily (fun κ => (hybridReductionDep j₀ fun i => F i κ).handle)
    certs (handle_hybridReductionDep_branch certs) fun p req r res hres => ?_
  rcases req with ⟨⟨j, cE⟩, req⟩
  dsimp only [depSessionInterface, hybridReductionDep, StateT.run] at hres
  by_cases hj : j = j₀
  · subst hj
    rw [dite_eq_left rfl] at hres
    exact preserve_forward_step (iE j) p.replyBound _ r _ _ hres
  · supp_cases hres [dite_eq_right hj, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_sample, ProbOracleComp.support_sample] with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact preserve_except_step certs p hj cE req r x
      (mem_support_lowerWith_empty_of_mem_closeProgram p.replyBound _ hx)

/-- Library infrastructure (no cited result): `hybridReductionDep` is reply-bounded whenever every
simulated session `F i` (`i ≠ j₀`) is reply-bounded. -/
theorem isReplyBounded_hybridReductionDep {m : ℕ}
    {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {iE : (j : Fin m) → WordInterface (E j)} (j₀ : Fin m)
    {F : (i : {j : Fin m // j ≠ j₀}) → Package OracleSpec.empty (E i.val)}
    (hF : ∀ i, (F i).IsReplyBounded WordInterface.empty (iE i.val)) :
    Package.IsReplyBounded (fun κ => hybridReductionDep j₀ fun i => F i κ)
      (iE j₀) (depSessionInterface iE) := by
  choose bound hpoly hle using hF
  obtain ⟨bound0, hpoly0, hle0⟩ := (iE j₀).exists_polyBounded_reply_take (n := 0)
  refine ⟨fun p => bound0 p + ∑ i : {j : Fin m // j ≠ j₀}, bound i p,
    hpoly0.add (PolyBounded.sum Finset.univ fun i _ => hpoly i),
    fun p ⟨j, e⟩ r x hx => ?_⟩
  dsimp only [hybridReductionDep, depSessionInterface, StateT.run] at hx ⊢
  by_cases hj : j = j₀
  · subst hj
    rw [dite_eq_left rfl] at hx
    obtain ⟨⟨w, hw⟩, _⟩ := mem_support_lowerWith_forward (iE j) p.replyBound e r hx
    exact hw ▸ (hle0 p e w).trans (Nat.le_add_right _ _)
  · supp_cases hx [dite_eq_right hj, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_sample, ProbOracleComp.support_sample] with ⟨y, hy, rfl⟩
    exact (hle ⟨j, hj⟩ p e (r j hj) y
      (mem_support_lowerWith_empty_of_mem_closeProgram p.replyBound _ hy)).trans
      ((single_le_exceptSum (fun i => bound i p) ⟨j, hj⟩).trans (Nat.le_add_left _ _))

/-- Direct strict-PPT efficiency witness for `hybridDistinguisherDep`: linking a strict-PPT
multi-session distinguisher `A` with hop `j₀` of the heterogeneous hybrid reduction yields a
strict-PPT single-session distinguisher over `iE j₀`, requiring strict-PPT and reply-bounded
certificates only for the simulated sessions (`ideal j` for `j < j₀` and `real j` for `j₀ < j`). -/
theorem isPPT_hybridDistinguisherDep {m : ℕ}
    {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {iE : (j : Fin m) → WordInterface (E j)}
    {real ideal : (j : Fin m) → Package OracleSpec.empty (E j)}
    {A : Distinguisher (depSessionSpec E)} (j₀ : Fin m)
    (hreal : ∀ j, j₀ < j → (real j).IsPPT WordInterface.empty (iE j))
    (hrealR : ∀ j, j₀ < j → (real j).IsReplyBounded WordInterface.empty (iE j))
    (hideal : ∀ j, j < j₀ → (ideal j).IsPPT WordInterface.empty (iE j))
    (hidealR : ∀ j, j < j₀ → (ideal j).IsReplyBounded WordInterface.empty (iE j))
    (hA : A.IsPPT (depSessionInterface iE)) :
    Distinguisher.IsPPT
      (fun κ z => hybridDistinguisherDep (fun j => real j κ) (fun j => ideal j κ) (A κ z) j₀)
      (iE j₀) :=
  Machine.isOraclePPTOn_lowerWith_link hA
    (isPPT_hybridReductionDep j₀
      (hybridFamily_except_prop (fun j M => M.IsPPT WordInterface.empty (iE j)) hreal hideal))
    (isReplyBounded_hybridReductionDep j₀
      (hybridFamily_except_prop (fun j M => M.IsReplyBounded WordInterface.empty (iE j))
        hrealR hidealR))
    (∅ : Finset (Fin 0))

/-- **Computational heterogeneous multi-session hybrid theorem.** If `real j` and `ideal j` are
strict PPT and reply-bounded and are computationally indistinguishable to every strict-PPT
single-session distinguisher over `iE j`, then `parFinDep real` and `parFinDep ideal` are
computationally indistinguishable to every strict-PPT multi-session distinguisher over
`depSessionInterface iE`. -/
theorem negligible_advantage_parFinDep_of_isPPT {m : ℕ}
    {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {iE : (j : Fin m) → WordInterface (E j)}
    {real ideal : (j : Fin m) → Package OracleSpec.empty (E j)}
    {A : Distinguisher (depSessionSpec E)} {z : ℕ → List Bool}
    (hreal : ∀ j, (real j).IsPPT WordInterface.empty (iE j))
    (hrealR : ∀ j, (real j).IsReplyBounded WordInterface.empty (iE j))
    (hideal : ∀ j, (ideal j).IsPPT WordInterface.empty (iE j))
    (hidealR : ∀ j, (ideal j).IsReplyBounded WordInterface.empty (iE j))
    (hA : A.IsPPT (depSessionInterface iE))
    (hsingle : ∀ (j : Fin m) (D : Distinguisher (E j)), D.IsPPT (iE j) →
      Negligible (fun κ => advantage (D κ (z κ)) (real j κ) (ideal j κ))) :
    Negligible (fun κ =>
      advantage (A κ (z κ)) (parFinDep fun j => real j κ) (parFinDep fun j => ideal j κ)) :=
  negligible_of_le_fin_sum
    (fun j => hsingle j (fun κ w =>
      hybridDistinguisherDep (fun k => real k κ) (fun k => ideal k κ) (A κ w) j)
      (isPPT_hybridDistinguisherDep j (fun k _ => hreal k) (fun k _ => hrealR k)
        (fun k _ => hideal k) (fun k _ => hidealR k) hA))
    (fun κ => advantage_parFinDep_le_sum (fun j => real j κ) (fun j => ideal j κ) (A κ (z κ)))

end DepHybrid

/-! ### Uniform multi-session hybrid reduction (`hybridReduction`, `hybridDistinguisher`) -/

section UniformHybrid

private theorem isPPT_prodOfDep {m : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {M : Package I (depSessionSpec fun _ : Fin m => E)}
    (hM : M.IsPPT iI (depSessionInterface fun _ => iE)) :
    Package.IsPPT (fun κ => prodOfDep (M κ)) iI (sessionInterface m iE) := by
  rcases hM with ⟨cert⟩
  have hch : ComputableInPolyTime
      (fun c : (sessionInterface m iE).Channel =>
        (⟨c.1, c.2⟩ : (depSessionInterface fun _ => iE).Channel))
      (encFinite (sessionInterface m iE).Channel)
      (encFinite (depSessionInterface fun _ => iE).Channel) := ComputableInPolyTime.of_finite _
  refine ⟨{
    codec := cert.codec
    init := cert.init
    normalize := cert.normalize
    growth := cert.growth
    growth_poly := cert.growth_poly
    handle := (cert.handle.preprocess
      (prepare := fun x : PPTParam 0 × ((sessionInterface m iE).Channel × List Bool) × List Bool =>
        (x.1, (⟨x.2.1.1.1, x.2.1.1.2⟩, x.2.1.2), x.2.2))
      (by
        unfold encHandlerCall
        realize_ppt)).congr fun _ _ _ _ => rfl
    preserve := fun p ⟨⟨j, c⟩, req⟩ s res hres => cert.preserve p (⟨j, c⟩, req) s res hres }⟩

/-- Library infrastructure (no cited result): `hybridReduction` is strict PPT whenever every
simulated session `F i` (`i ≠ j₀`) is strict PPT. -/
theorem isPPT_hybridReduction {m : ℕ} {ιE : Type} {E : ιE → Type}
    {iE : WordInterface E} (j₀ : Fin m)
    {F : {j : Fin m // j ≠ j₀} → Package OracleSpec.empty E}
    (hF : ∀ i, (F i).IsPPT WordInterface.empty iE) :
    Package.IsPPT (fun κ => hybridReduction j₀ fun i => F i κ) iE (sessionInterface m iE) :=
  isPPT_prodOfDep (isPPT_hybridReductionDep (E := fun _ => E) (iE := fun _ => iE) j₀ hF)

/-- Library infrastructure (no cited result): `hybridReduction` is reply-bounded whenever every
simulated session `F i` (`i ≠ j₀`) is reply-bounded. -/
theorem isReplyBounded_hybridReduction {m : ℕ} {ιE : Type} {E : ιE → Type}
    {iE : WordInterface E} (j₀ : Fin m)
    {F : {j : Fin m // j ≠ j₀} → Package OracleSpec.empty E}
    (hF : ∀ i, (F i).IsReplyBounded WordInterface.empty iE) :
    Package.IsReplyBounded (fun κ => hybridReduction j₀ fun i => F i κ) iE
      (sessionInterface m iE) := by
  obtain ⟨bound, hpoly, hle⟩ :=
    isReplyBounded_hybridReductionDep (E := fun _ => E) (iE := fun _ => iE) j₀ hF
  exact ⟨bound, hpoly, fun p ⟨j, e⟩ s x hx => hle p ⟨j, e⟩ s x hx⟩

/-- Direct strict-PPT efficiency witness for `hybridDistinguisher`: linking a strict-PPT uniform
multi-session distinguisher `A` with hop `j₀` of `hybridReduction` yields a strict-PPT
single-session distinguisher over `iE`, requiring strict-PPT and reply-bounded certificates only
for the simulated sessions (`ideal j` for `j < j₀` and `real j` for `j₀ < j`). -/
theorem isPPT_hybridDistinguisher {m : ℕ} {ιE : Type} {E : ιE → Type}
    {iE : WordInterface E}
    {real ideal : Fin m → Package OracleSpec.empty E}
    {A : Distinguisher (sessionSpec m E)} (j₀ : Fin m)
    (hreal : ∀ j, j₀ < j → (real j).IsPPT WordInterface.empty iE)
    (hrealR : ∀ j, j₀ < j → (real j).IsReplyBounded WordInterface.empty iE)
    (hideal : ∀ j, j < j₀ → (ideal j).IsPPT WordInterface.empty iE)
    (hidealR : ∀ j, j < j₀ → (ideal j).IsReplyBounded WordInterface.empty iE)
    (hA : A.IsPPT (sessionInterface m iE)) :
    Distinguisher.IsPPT
      (fun κ z => hybridDistinguisher (fun j => real j κ) (fun j => ideal j κ) (A κ z) j₀) iE :=
  Machine.isOraclePPTOn_lowerWith_link hA
    (isPPT_hybridReduction j₀
      (hybridFamily_except_prop (E := fun _ => E) (fun _ M => M.IsPPT WordInterface.empty iE)
        hreal hideal))
    (isReplyBounded_hybridReduction j₀
      (hybridFamily_except_prop (E := fun _ => E)
        (fun _ M => M.IsReplyBounded WordInterface.empty iE) hrealR hidealR))
    (∅ : Finset (Fin 0))

/-- **Computational multi-session hybrid theorem.** If `real j` and `ideal j` are strict PPT and
reply-bounded and are computationally indistinguishable to every strict-PPT single-session
distinguisher over `iE`, then `parFin real` and `parFin ideal` are computationally
indistinguishable to every strict-PPT multi-session distinguisher over `sessionInterface m iE`. -/
theorem negligible_advantage_parFin_of_isPPT {m : ℕ} {ιE : Type} {E : ιE → Type}
    {iE : WordInterface E}
    {real ideal : Fin m → Package OracleSpec.empty E}
    {A : Distinguisher (sessionSpec m E)} {z : ℕ → List Bool}
    (hreal : ∀ j, (real j).IsPPT WordInterface.empty iE)
    (hrealR : ∀ j, (real j).IsReplyBounded WordInterface.empty iE)
    (hideal : ∀ j, (ideal j).IsPPT WordInterface.empty iE)
    (hidealR : ∀ j, (ideal j).IsReplyBounded WordInterface.empty iE)
    (hA : A.IsPPT (sessionInterface m iE))
    (hsingle : ∀ (j : Fin m) (D : Distinguisher E), D.IsPPT iE →
      Negligible (fun κ => advantage (D κ (z κ)) (real j κ) (ideal j κ))) :
    Negligible (fun κ =>
      advantage (A κ (z κ)) (parFin fun j => real j κ) (parFin fun j => ideal j κ)) :=
  negligible_of_le_fin_sum
    (fun j => hsingle j (fun κ w =>
      hybridDistinguisher (fun k => real k κ) (fun k => ideal k κ) (A κ w) j)
      (isPPT_hybridDistinguisher j (fun k _ => hreal k) (fun k _ => hrealR k)
        (fun k _ => hideal k) (fun k _ => hidealR k) hA))
    (fun κ => advantage_parFin_le_sum (fun j => real j κ) (fun j => ideal j κ) (A κ (z κ)))

end UniformHybrid

/-! ### Global-setup multi-session hybrid reduction (`globalReduction`, `globalDistinguisher`) -/

section GlobalHybrid

private theorem handle_globalReduction_branch {m : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} {j₀ : Fin m}
    {F : {j : Fin m // j ≠ j₀} → Package I E}
    (certs : (i : {j : Fin m // j ≠ j₀}) →
      PPTCertificate (n := 0) (fun κ _ => F i κ) iI iE)
    (ch : ((sessionInterface m iE).sum iI).Channel) :
    let codec : StateCodec (n := 0) (fun κ _ => globalReduction j₀ fun i => F i κ) :=
      fun κ C => exceptStateCodec fun i => (certs i).codec κ C
    IsOraclePPTOn (Operation := (iE.sum iI).Channel)
      (encHandlerCall (encPPTParam 0) (encFinite ((sessionInterface m iE).sum iI).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fun κ _ => globalReduction j₀ fun i => F i κ)
        (iE.sum iI) ((sessionInterface m iE).sum iI) codec x.1 (ch, x.2.1.2) x.2.2) := by
  intro codec
  have hnorm := computable_exceptNormalize (fun i => (certs i).codec) fun i => (certs i).normalize
  rcases ch with ⟨j, cE⟩ | cI
  · by_cases hj : j = j₀
    · subst hj
      refine (isPPT_forward_branch (iI := iE.sum iI) (iE := (sessionInterface m iE).sum iI)
        (.inl cE)
        (fun p w => (codec p.secParam p.corrupted).enc ((codec p.secParam p.corrupted).decode w))
        hnorm).congr fun x _ _ _ => ?_
      simp only [wordHandle, WordInterface.sum, sessionInterface, globalReduction, codec,
        StateT.run, ProbOracleComp.lowerWith]
      rfl
    · let i : {j : Fin m // j ≠ j₀} := ⟨j, hj⟩
      have hadapt := WordInterface.isOraclePPTOn_lowerWith_adapt
        (WordInterface.PortMap.inr iE iI)
        (program := fun (x : PPTParam 0 × (((sessionInterface m iE).sum iI).Channel × List Bool) ×
            List Bool) =>
          let q := iE.decodeQuery cE x.2.1.2
          let cd := (certs i).codec x.1.secParam x.1.corrupted
          (fun res => (iE.reply q res.1, cd.enc res.2)) <$>
            (((F i x.1.secParam).handle q).run
              (cd.decode ((Decoder.finFn m Decoder.bits).decode x.2.2 j))))
        (((certs i).handle.preprocess
          (computable_exceptCallPrep (ChOut := ((sessionInterface m iE).sum iI).Channel)
            cE j)).congr fun x _ _ _ => by
          simp only [wordHandle, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map])
        (by
          unfold encHandlerCall
          realize_ppt)
        (fun x _ w => List.length_take_le x.1.replyBound w)
      refine (isPPT_except_update_step (ChOut := ((sessionInterface m iE).sum iI).Channel)
        (fun k => (certs k).codec) (fun k => (certs k).normalize) j hadapt).congr
        fun x _ _ _ => ?_
      refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
      dsimp only [wordHandle, globalReduction, StateT.run]
      rw [show ((sessionInterface m iE).sum iI).decodeQuery (.inl (j, cE)) x.2.1.2 =
          .inl (j, iE.decodeQuery cE x.2.1.2) from rfl]
      dsimp only
      rw [dite_eq_right hj, liftInr_eq_adapt_inr iE iI]
      simp only [WordInterface.PortMap.adapt, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        Functor.map_map]
      exact congrArg (· <$> ProbOracleComp.simulate _ _) (funext fun res => Prod.ext rfl
        (finPiUpdateWord_except_eq (fun k => (certs k).codec x.1.secParam x.1.corrupted) hj x.2.2
          res.2))
  · refine (isPPT_forward_branch (iI := iE.sum iI) (iE := (sessionInterface m iE).sum iI)
      (.inr cI)
      (fun p w => (codec p.secParam p.corrupted).enc ((codec p.secParam p.corrupted).decode w))
      hnorm).congr fun x _ _ _ => ?_
    simp only [wordHandle, WordInterface.sum, sessionInterface, globalReduction, codec,
      StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]
    rfl

/-- Library infrastructure (no cited result): `globalReduction` is strict PPT whenever every
simulated session `F i` (`i ≠ j₀`) is strict PPT. -/
theorem isPPT_globalReduction {m : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} (j₀ : Fin m)
    {F : {j : Fin m // j ≠ j₀} → Package I E}
    (hF : ∀ i, (F i).IsPPT iI iE) :
    Package.IsPPT (fun κ => globalReduction j₀ fun i => F i κ)
      (iE.sum iI) ((sessionInterface m iE).sum iI) := by
  have certs : (i : {j : Fin m // j ≠ j₀}) →
      PPTCertificate (n := 0) (fun κ _ => F i κ) iI iE :=
    fun i => Classical.choice (hF i)
  refine mkExceptPPTFamily (I := fun _ => I) (E := fun _ => E) (iI := fun _ => iI)
    (iE := fun _ => iE) (fun κ => (globalReduction j₀ fun i => F i κ).handle)
    certs (handle_globalReduction_branch certs) fun p req r res hres => ?_
  rcases req with ⟨⟨j, cE⟩ | cI, req⟩
  · rw [show ((sessionInterface m iE).sum iI).decodeQuery (.inl (j, cE)) req =
        .inl (j, iE.decodeQuery cE req) from rfl] at hres
    dsimp only [globalReduction, StateT.run] at hres
    by_cases hj : j = j₀
    · subst hj
      rw [dite_eq_left rfl] at hres
      exact preserve_forward_step (iE.sum iI) p.replyBound (.inl _) r _ _ hres
    · supp_cases hres [dite_eq_right hj, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] with
        ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith (iE.sum iI) p.replyBound
        (Machine.liftRightProgram E (((F ⟨j, hj⟩ p.secParam).handle (iE.decodeQuery cE req)).run
          (r j hj)))) at hx
      rw [support_lowerWith_liftRightProgram iE iI p.replyBound] at hx
      exact preserve_except_step (I := fun _ => I) (E := fun _ => E) (iI := fun _ => iI)
        (iE := fun _ => iE) certs p hj cE req r x hx
  · rw [show ((sessionInterface m iE).sum iI).decodeQuery (.inr cI) req =
        .inr (iI.decodeQuery cI req) from rfl] at hres
    exact preserve_forward_step (iE.sum iI) p.replyBound (.inr _) r _ _ hres

/-- Library infrastructure (no cited result): `globalReduction` is reply-bounded whenever every
simulated session `F i` (`i ≠ j₀`) is reply-bounded. -/
theorem isReplyBounded_globalReduction {m : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} (j₀ : Fin m)
    {F : {j : Fin m // j ≠ j₀} → Package I E}
    (hF : ∀ i, (F i).IsReplyBounded iI iE) :
    Package.IsReplyBounded (fun κ => globalReduction j₀ fun i => F i κ)
      (iE.sum iI) ((sessionInterface m iE).sum iI) := by
  choose bound hpoly hle using hF
  obtain ⟨boundE, hpolyE, hleE⟩ := iE.exists_polyBounded_reply_take (n := 0)
  obtain ⟨boundI, hpolyI, hleI⟩ := iI.exists_polyBounded_reply_take (n := 0)
  refine ⟨fun p => boundE p + boundI p + ∑ i : {j : Fin m // j ≠ j₀}, bound i p,
    (hpolyE.add hpolyI).add (PolyBounded.sum Finset.univ fun i _ => hpoly i),
    fun p q r x hx => ?_⟩
  rcases q with ⟨j, e⟩ | qI
  · dsimp only [globalReduction, sessionInterface, StateT.run] at hx ⊢
    by_cases hj : j = j₀
    · subst hj
      rw [dite_eq_left rfl] at hx
      obtain ⟨⟨w, hw⟩, _⟩ := mem_support_lowerWith_forward (iE.sum iI) p.replyBound (.inl e) r hx
      exact hw ▸ (hleE p e w).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · supp_cases hx [dite_eq_right hj, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] with
        ⟨y, hy, rfl⟩
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith (iE.sum iI) p.replyBound
        (Machine.liftRightProgram E (((F ⟨j, hj⟩ p.secParam).handle e).run (r j hj)))) at hy
      rw [support_lowerWith_liftRightProgram iE iI p.replyBound] at hy
      exact (hle ⟨j, hj⟩ p e (r j hj) y hy).trans
        ((single_le_exceptSum (fun i => bound i p) ⟨j, hj⟩).trans (Nat.le_add_left _ _))
  · dsimp only [globalReduction, WordInterface.sum, sessionInterface, StateT.run] at hx ⊢
    obtain ⟨⟨w, hw⟩, _⟩ := mem_support_lowerWith_forward (iE.sum iI) p.replyBound (.inr qI) r hx
    exact hw ▸ (hleI p qI w).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

/-- Direct strict-PPT efficiency witness for `globalDistinguisher`: linking a strict-PPT
global-setup multi-session distinguisher `A` with hop `j₀` of `globalReduction` yields a
strict-PPT single-session distinguisher over `iE.sum iI`, requiring strict-PPT and reply-bounded
certificates only for the simulated sessions (`ideal j` for `j < j₀` and `real j` for `j₀ < j`). -/
theorem isPPT_globalDistinguisher {m : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {real ideal : Fin m → Package I E}
    {A : Distinguisher (sessionSpec m E ⊕ₒ I)} (j₀ : Fin m)
    (hreal : ∀ j, j₀ < j → (real j).IsPPT iI iE)
    (hrealR : ∀ j, j₀ < j → (real j).IsReplyBounded iI iE)
    (hideal : ∀ j, j < j₀ → (ideal j).IsPPT iI iE)
    (hidealR : ∀ j, j < j₀ → (ideal j).IsReplyBounded iI iE)
    (hA : A.IsPPT ((sessionInterface m iE).sum iI)) :
    Distinguisher.IsPPT
      (fun κ z => globalDistinguisher (fun j => real j κ) (fun j => ideal j κ) (A κ z) j₀)
      (iE.sum iI) :=
  Machine.isOraclePPTOn_lowerWith_link hA
    (isPPT_globalReduction j₀
      (hybridFamily_except_prop (E := fun _ => E) (fun _ M => M.IsPPT iI iE) hreal hideal))
    (isReplyBounded_globalReduction j₀
      (hybridFamily_except_prop (E := fun _ => E) (fun _ M => M.IsReplyBounded iI iE)
        hrealR hidealR))
    (∅ : Finset (Fin 0))

/-- **Computational global-setup multi-session hybrid theorem (arbitrary `G`).** If `real j` and
`ideal j` are strict PPT and reply-bounded and each single-session world `eucWorld (real j) G` is
indistinguishable from `eucWorld (ideal j) G` to every `Distinguisher.IsPPT` distinguisher over
`iE.sum iI`, then `globalWorld real G` and `globalWorld ideal G` are indistinguishable to every
`Distinguisher.IsPPT` multi-session distinguisher over `(sessionInterface m iE).sum iI`.

No efficiency or reply-bound hypothesis on `G` is required for the hybrid reduction itself because
`globalReduction` forwards global queries without simulating `G`. However, since
`Distinguisher.IsPPT` has clock `poly(κ + replyBound + |aux|)` while `SSP.advantage` evaluates
untruncated runs (with unconstrained `|z κ|`), this statement expresses `poly(κ + |z κ|)`-time
indistinguishability only when `G` is reply-bounded or guarded by `UC.Computational.ReplyCapOn`;
otherwise both `hsingle` and the conclusion quantify over superpolynomial/self-echo distinguishers.
See `negligible_advantage_globalWorld_of_isPPT_of_reachable` and
`negligible_advantage_globalWorld_of_isPPT_of_isReplyBounded` for the `ReplyCapOn`-guarded and
`G.IsReplyBounded` formulations. -/
theorem negligible_advantage_globalWorld_of_isPPT {m : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {real ideal : Fin m → Package I E}
    (G : Package OracleSpec.empty I)
    {A : Distinguisher (sessionSpec m E ⊕ₒ I)} {z : ℕ → List Bool}
    (hreal : ∀ j, (real j).IsPPT iI iE)
    (hrealR : ∀ j, (real j).IsReplyBounded iI iE)
    (hideal : ∀ j, (ideal j).IsPPT iI iE)
    (hidealR : ∀ j, (ideal j).IsReplyBounded iI iE)
    (hA : A.IsPPT ((sessionInterface m iE).sum iI))
    (hsingle : ∀ (j : Fin m) (D : Distinguisher (E ⊕ₒ I)), D.IsPPT (iE.sum iI) →
      Negligible (fun κ =>
        advantage (D κ (z κ)) (eucWorld (real j κ) (G κ)) (eucWorld (ideal j κ) (G κ)))) :
    Negligible (fun κ =>
      advantage (A κ (z κ))
        (globalWorld (fun j => real j κ) (G κ)) (globalWorld (fun j => ideal j κ) (G κ))) :=
  negligible_of_le_fin_sum
    (fun j => hsingle j (fun κ w =>
      globalDistinguisher (fun k => real k κ) (fun k => ideal k κ) (A κ w) j)
      (isPPT_globalDistinguisher j (fun k _ => hreal k) (fun k _ => hrealR k)
        (fun k _ => hideal k) (fun k _ => hidealR k) hA))
    (fun κ =>
      advantage_globalWorld_le_sum (fun j => real j κ) (fun j => ideal j κ) (G κ) (A κ (z κ)))

private theorem repliesFitOn_sample_bind_iff
    {ιI ιE α β State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    (p : ProbComp α) (k : α → ProbOracleComp E β) (s0 : m.State) (sO : State) :
    RepliesFitOn m iI iE b L oracle (ProbOracleComp.sample p >>= k) s0 sO ↔
      ∀ a ∈ p.eval.support, RepliesFitOn m iI iE b L oracle (k a) s0 sO := by
  induction p with
  | pure a => simp [ProbOracleComp.sample_pure, ProbComp.eval_pure]
  | liftBind n cont ih =>
    have heval := ProbComp.eval_bind (ProbComp.unifFin n) cont
    refine ⟨fun | .coin next => fun a ha => ?_,
      fun h => .coin fun x => (ih x).mpr fun a hxa => h a ?_⟩
    · rcases (PMF.mem_support_bind_iff _ _ _).mp (heval ▸ ha) with ⟨x, _, hxa⟩
      exact (ih x).mp (next x) a hxa
    · exact heval.symm ▸
        (PMF.mem_support_bind_iff _ _ _).mpr ⟨x, by simp [ProbComp.eval_unifFin], hxa⟩

private def globalCompRep {m : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (P : Fin m → Machine I E) (j₀ : Fin m) :
    ((globalReduction j₀ fun i => P i.val).comp (par (P j₀) (Machine.id I))).State →
      (par (parFin P) (Machine.id I)).State :=
  fun s => (fun j => if h : j = j₀ then h ▸ s.2.1 else s.1 j h, s.2.2)

private theorem globalReduction_comp_handle_map_state
    {m : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (P : Fin m → Machine I E) (j₀ : Fin m) :
    ∀ q s,
      ((par (parFin P) (Machine.id I)).handle q).run (globalCompRep P j₀ s) =
        Prod.map _root_.id (globalCompRep P j₀) <$>
          (((globalReduction j₀ fun i => P i.val).comp (par (P j₀) (Machine.id I))).handle q).run
            s := by
  intro q s
  refine Eq.trans ?_
    (Functor.map_map (Equiv.prodAssoc _ _ _) (Prod.map _root_.id (globalCompRep P j₀)) _).symm
  rcases q with ⟨j, e⟩ | i
  · rw [par_handle_inl, parFin_handle, Functor.map_map]
    by_cases hj : j = j₀
    · subst hj
      have hred : ((globalReduction j fun i => P i.val).handle (.inl (j, e))).run s.1 =
          (fun a => (a, s.1)) <$> ProbOracleComp.query (spec := E ⊕ₒ I) (.inl e) := dite_eq_left rfl
      rw [show (globalCompRep P j s).1 j = s.2.1 from dite_eq_left rfl, hred,
        Machine.runFrom_map, Machine.runFrom_query, par_handle_inl,
        Functor.map_map, Functor.map_map]
      refine congrArg (· <$> ((P j).handle e).run s.2.1)
        (funext fun x => Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl))
      dsimp only [globalCompRep, Prod.map, Equiv.prodAssoc, Equiv.coe_fn_mk, id_eq]
      by_cases hk : k = j
      · subst hk
        simp only [Function.update, dite_true, id]
      · simp only [Function.update, dite_eq_right hk]
    · have hred : ((globalReduction j₀ fun i => P i.val).handle (.inl (j, e))).run s.1 =
          (fun x => (x.1, Function.update s.1 j fun _ => x.2)) <$>
            liftInr (E := E) (((P j).handle e).run (s.1 j hj)) := dite_eq_right hj
      have hrun := (congrArg (fun p => (par (P j₀) (Machine.id I)).runFrom p s.2) hred).trans
        ((Machine.runFrom_map _ _ _ _).trans
          ((congrArg _ (runFrom_par_id_liftInr _ _ _)).trans (Functor.map_map _ _ _)))
      rw [show (globalCompRep P j₀ s).1 j = s.1 j hj from dite_eq_right hj, hrun]
      refine Eq.trans ?_ (Functor.map_map _ _ _).symm
      refine congrArg (· <$> ((P j).handle e).run (s.1 j hj))
        (funext fun x => Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl))
      dsimp only [globalCompRep, Prod.map, Equiv.prodAssoc, Equiv.coe_fn_mk, id_eq]
      by_cases hk : k = j₀
      · subst hk
        simp only [Function.update, dite_eq_right (Ne.symm hj), dite_true]
      · by_cases hkj : k = j
        · subst hkj
          simp only [Function.update, dite_true, dite_eq_right hk]
        · simp only [Function.update, dite_eq_right hkj, dite_eq_right hk]
  · rw [par_handle_inr,
      show ((globalReduction j₀ fun i => P i.val).handle (.inr i)).run s.1 =
        (fun a => (a, s.1)) <$> ProbOracleComp.query (spec := E ⊕ₒ I) (.inr i) from rfl,
      Machine.runFrom_map, Machine.runFrom_query, par_handle_inr, Functor.map_map, Functor.map_map]
    rfl

private theorem globalReduction_comp_init_mem_support
    {m : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (P : Fin m → Machine I E) (j₀ : Fin m)
    {s₂ : ((globalReduction j₀ fun i => P i.val).comp (par (P j₀) (Machine.id I))).State}
    (hs₂ : s₂ ∈
      ((globalReduction j₀ fun i => P i.val).comp (par (P j₀) (Machine.id I))).init.eval.support) :
    globalCompRep P j₀ s₂ ∈ (par (parFin P) (Machine.id I)).init.eval.support := by
  rw [ProbComp.support_eval] at hs₂ ⊢
  rcases s₂ with ⟨r, t, u⟩
  supp_cases hs₂ [Machine.comp_init, par, Machine.id, globalReduction] with
    ⟨_, ⟨t', ht', _, _, rfl⟩, r', hr', heq⟩
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
  have hr'' := (OracleComp.mem_supportWith_pi_iff (fun _ => Set.univ) _ _).mp hr'
  refine OracleComp.mem_supportWith_bind_iff.mpr
    ⟨_, (OracleComp.mem_supportWith_pi_iff (fun _ => Set.univ) _ _).mpr fun j => ?_,
      OracleComp.mem_supportWith_bind_iff.mpr
        ⟨u, by cases u; exact Set.mem_singleton _, Set.mem_singleton _⟩⟩
  by_cases hj : j = j₀
  · subst hj; simpa using ht'
  · rcases OracleComp.mem_supportWith_map_iff.mp (by simpa [hj] using hr'' j) with ⟨s, hs, hseq⟩
    simpa [hj, ← congrFun hseq hj] using hs

/-- Library infrastructure (no cited result): a reachable `UC.Computational.ReplyCapOn` on the
global setup `G` against the multi-session world
`par (parFin (Function.update P j₀ Q)) (Machine.id I)` transports directly to the single-session
world `par Q (Machine.id I)` linked with `globalReduction j₀`. -/
theorem replyCapOn_globalReduction_link {m : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type} {iI : WordInterface I}
    (G : Package OracleSpec.empty I) (P : Fin m → Package I E) (Q : Package I E) (j₀ : Fin m)
    {A : Distinguisher (sessionSpec m E ⊕ₒ I)}
    (hcap : Computational.ReplyCapOn (n := 0) (fun κ _ => G κ) WordInterface.empty iI ∅
      (fun κ w =>
        (par (parFin (Function.update (fun j => P j κ) j₀ (Q κ))) (Machine.id I)).link
          (A κ w))) :
    Computational.ReplyCapOn (n := 0) (fun κ _ => G κ) WordInterface.empty iI ∅
      (fun κ w =>
        (par (Q κ) (Machine.id I)).link
          ((globalReduction j₀ fun i => P i.val κ).link (A κ w))) := by
  obtain ⟨cap, hcapPoly, hreach⟩ := hcap
  refine ⟨cap, hcapPoly, fun e State oracle sO sG hsG => ?_⟩
  let P' : Fin m → Machine I E := Function.update (fun j => P j e.secParam) j₀ (Q e.secParam)
  have hF : (fun i : {j : Fin m // j ≠ j₀} => P i.val e.secParam) = fun i => P' i.val :=
    funext fun i => (Function.update_of_ne i.property (Q e.secParam) (fun j => P j e.secParam)).symm
  have hQ : Q e.secParam = P' j₀ :=
    (Function.update_self j₀ (Q e.secParam) (fun j => P j e.secParam)).symm
  have hfit := hreach e State oracle sO sG hsG
  dsimp only at hfit ⊢
  rw [hF, hQ, ← Machine.link_comp]
  unfold Machine.link at hfit ⊢
  rw [repliesFitOn_sample_bind_iff] at hfit ⊢
  intro s₂ hs₂
  exact ((congrArg (Prod.fst <$> ·)
    (Machine.runFrom_map_state _ _ (globalCompRep P' j₀)
      (globalReduction_comp_handle_map_state P' j₀) (A e.secParam e.aux) s₂)).trans
    (Functor.map_map _ _ _)) ▸
    hfit (globalCompRep P' j₀ s₂) (globalReduction_comp_init_mem_support P' j₀ hs₂)

/-- **Computational global-setup multi-session hybrid theorem (`ReplyCapOn`-guarded).** Mirroring
`UC.isPPT_globalExec_of_reachable`, this variant guards `D` in `hsingle` and `A` across the `m + 1`
hybrid worlds by reachable `UC.Computational.ReplyCapOn` caps on the global package `G`, ensuring
every evaluated run against `G` stays within an efficiently computable reply bound (note `|z κ|`
remains an unconstrained caller parameter). -/
theorem negligible_advantage_globalWorld_of_isPPT_of_reachable {m : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {real ideal : Fin m → Package I E}
    (G : Package OracleSpec.empty I)
    {A : Distinguisher (sessionSpec m E ⊕ₒ I)} {z : ℕ → List Bool}
    (hreal : ∀ j, (real j).IsPPT iI iE)
    (hrealR : ∀ j, (real j).IsReplyBounded iI iE)
    (hideal : ∀ j, (ideal j).IsPPT iI iE)
    (hidealR : ∀ j, (ideal j).IsReplyBounded iI iE)
    (hA : A.IsPPT ((sessionInterface m iE).sum iI))
    (hcap : ∀ k : Fin (m + 1),
      Computational.ReplyCapOn (n := 0) (fun κ _ => G κ) WordInterface.empty iI ∅
        (fun κ w =>
          (par (parFin (hybridFamily (fun i => real i κ) (fun i => ideal i κ) k.val))
            (Machine.id I)).link (A κ w)))
    (hsingle : ∀ (j : Fin m) (D : Distinguisher (E ⊕ₒ I)),
      D.IsPPT (iE.sum iI) →
      Computational.ReplyCapOn (n := 0) (fun κ _ => G κ) WordInterface.empty iI ∅
        (fun κ w => (par (real j κ) (Machine.id I)).link (D κ w)) →
      Computational.ReplyCapOn (n := 0) (fun κ _ => G κ) WordInterface.empty iI ∅
        (fun κ w => (par (ideal j κ) (Machine.id I)).link (D κ w)) →
      Negligible (fun κ =>
        advantage (D κ (z κ)) (eucWorld (real j κ) (G κ)) (eucWorld (ideal j κ) (G κ)))) :
    Negligible (fun κ =>
      advantage (A κ (z κ))
        (globalWorld (fun j => real j κ) (G κ)) (globalWorld (fun j => ideal j κ) (G κ))) := by
  refine negligible_of_le_fin_sum (fun j => hsingle j
    (fun κ w => globalDistinguisher (fun k => real k κ) (fun k => ideal k κ) (A κ w) j)
    (isPPT_globalDistinguisher j (fun k _ => hreal k) (fun k _ => hrealR k)
      (fun k _ => hideal k) (fun k _ => hidealR k) hA)
    ?_ ?_)
    (fun κ =>
      advantage_globalWorld_le_sum (fun j => real j κ) (fun j => ideal j κ) (G κ) (A κ (z κ)))
  · exact replyCapOn_globalReduction_link G
      (fun i κ => hybridFamily (fun k => real k κ) (fun k => ideal k κ) j.val i) (real j) j
      (by simpa only [update_hybridFamily_real] using hcap ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
  · exact replyCapOn_globalReduction_link G
      (fun i κ => hybridFamily (fun k => real k κ) (fun k => ideal k κ) j.val i) (ideal j) j
      (by simpa only [update_hybridFamily_ideal] using hcap ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- **Computational global-setup multi-session hybrid theorem (reply-bounded `G`).** Specialization
of `negligible_advantage_globalWorld_of_isPPT_of_reachable` discharging all hybrid `ReplyCapOn`
guards automatically from a global `G.IsReplyBounded` certificate. -/
theorem negligible_advantage_globalWorld_of_isPPT_of_isReplyBounded {m : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {real ideal : Fin m → Package I E}
    (G : Package OracleSpec.empty I)
    {A : Distinguisher (sessionSpec m E ⊕ₒ I)} {z : ℕ → List Bool}
    (hGR : G.IsReplyBounded WordInterface.empty iI)
    (hreal : ∀ j, (real j).IsPPT iI iE)
    (hrealR : ∀ j, (real j).IsReplyBounded iI iE)
    (hideal : ∀ j, (ideal j).IsPPT iI iE)
    (hidealR : ∀ j, (ideal j).IsReplyBounded iI iE)
    (hA : A.IsPPT ((sessionInterface m iE).sum iI))
    (hsingle : ∀ (j : Fin m) (D : Distinguisher (E ⊕ₒ I)),
      D.IsPPT (iE.sum iI) →
      Computational.ReplyCapOn (n := 0) (fun κ _ => G κ) WordInterface.empty iI ∅
        (fun κ w => (par (real j κ) (Machine.id I)).link (D κ w)) →
      Computational.ReplyCapOn (n := 0) (fun κ _ => G κ) WordInterface.empty iI ∅
        (fun κ w => (par (ideal j κ) (Machine.id I)).link (D κ w)) →
      Negligible (fun κ =>
        advantage (D κ (z κ)) (eucWorld (real j κ) (G κ)) (eucWorld (ideal j κ) (G κ)))) :
    Negligible (fun κ =>
      advantage (A κ (z κ))
        (globalWorld (fun j => real j κ) (G κ)) (globalWorld (fun j => ideal j κ) (G κ))) :=
  negligible_advantage_globalWorld_of_isPPT_of_reachable G hreal hrealR hideal hidealR hA
    (fun _ => Computational.ReplyCapOn.of_global _ ∅ hGR) hsingle

end GlobalHybrid

end Cslib.Crypto.Protocols.SSP

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

private theorem computable_fixPPTParam {n : ℕ} (C : Finset (Fin n)) :
    ComputableInPolyTime (fun p : PPTParam 0 => (⟨p.secParam, p.replyBound, C⟩ : PPTParam n))
      (encPPTParam 0) (encPPTParam n) := by
  realize_ppt

/-- Library infrastructure (no cited result): fixing the static corruption set `C : Finset (Fin n)`
transports an `n`-party `Machine.IsPPTFamily` to an `SSP.Package.IsPPT` certificate. -/
theorem Machine.IsPPTFamily.toPackage {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {M : ℕ → Finset (Fin n) → Machine I E}
    (hM : Machine.IsPPTFamily M iI iE) (C : Finset (Fin n)) :
    SSP.Package.IsPPT (fun κ => M κ C) iI iE := by
  obtain ⟨cert⟩ := hM
  have hnormPrep : ComputableInPolyTime
      (fun pair : PPTParam 0 × List Bool =>
        ((⟨pair.1.secParam, pair.1.replyBound, C⟩ : PPTParam n), pair.2))
      (encProd (encPPTParam 0) encBits) (encProd (encPPTParam n) encBits) := by realize_ppt
  refine ⟨{
    codec := fun κ _ => cert.codec κ C
    init := cert.init.preprocess (computable_fixPPTParam C)
    normalize := (cert.normalize.comp hnormPrep).of_enc_eq fun _ => rfl
    handle := cert.handle.preprocess
      (prepare := fun x : PPTParam 0 × (iE.Channel × List Bool) × List Bool =>
        (⟨x.1.secParam, x.1.replyBound, C⟩, x.2.1, x.2.2))
      (by
        unfold encHandlerCall
        realize_ppt)
    growth := fun p w => cert.growth ⟨p.secParam, p.replyBound, C⟩ w
    growth_poly := cert.growth_poly.comp hnormPrep.polyBounded_length
    preserve := fun p req s res hres =>
      cert.preserve ⟨p.secParam, p.replyBound, C⟩ req s res hres }⟩

/-- Library infrastructure (no cited result): fixing the static corruption set `C : Finset (Fin n)`
transports an `n`-party `Machine.IsReplyBounded` witness to `SSP.Package.IsReplyBounded`. -/
theorem Machine.IsReplyBounded.toPackage {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {M : ℕ → Finset (Fin n) → Machine I E}
    (hM : Machine.IsReplyBounded M iI iE) (C : Finset (Fin n)) :
    SSP.Package.IsReplyBounded (fun κ => M κ C) iI iE := by
  obtain ⟨bound, hpoly, hle⟩ := hM
  exact ⟨fun p => bound ⟨p.secParam, p.replyBound, C⟩,
    hpoly.comp (computable_fixPPTParam C).polyBounded_length,
    fun p q s x hx => hle ⟨p.secParam, p.replyBound, C⟩ q s x hx⟩

end Cslib.Crypto.Protocols.UC
