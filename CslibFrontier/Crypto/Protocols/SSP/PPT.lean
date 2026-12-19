/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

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
  `encEnvParam` (unary `secParam`, unary `replyBound`, and `aux`).
* **Per-activation reply bounds (`Package.IsReplyBounded`).** As in `UC.PPT.Link`, linking a
  strict-PPT distinguisher against a reduction package uses `Machine.IsReplyBounded` so an
  efficiently computable cap prevents internal reply truncation. In `isPPT_hybridDistinguisherDep`,
  `isPPT_hybridDistinguisher`, and `isPPT_globalDistinguisher`, only the sessions actually
  simulated inside hop `j₀` (`ideal j` for `j < j₀` and `real j` for `j₀ < j`) need strict-PPT and
  reply-bounded certificates; the global package `G` in `negligible_advantage_globalWorld_of_isPPT`
  needs neither, since `globalReduction` forwards global queries without simulating `G`.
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
  `Cslib.Crypto.Protocols.SSP.negligible_advantage_globalWorld_of_isPPT`: global-setup
  certificates for `globalReduction` and `globalDistinguisher`, and asymptotic computational
  global-setup multi-session hybrid theorem.

## References

* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: context for package-based multi-session hybrid
  reductions. All strict-PPT word-model certificates here are library constructions for this word
  model.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: context for multi-session hybrid reductions sharing a global setup.
-/

public section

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
(A e.secParam e.aux)` on `encEnvParam`. -/
@[expose] def Distinguisher.IsPPT {ιE : Type} {E : ιE → Type}
    (A : Distinguisher E) (iE : WordInterface E) : Prop :=
  IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool fun e =>
    ProbOracleComp.lowerWith iE e.replyBound (A e.secParam e.aux)

/-! ### Shared finite-table state codec for multi-session reductions -/

section ExceptState

private def exceptStateWords {m : ℕ} {j₀ : Fin m} {S : {j : Fin m // j ≠ j₀} → Type}
    (codecs : (i : {j : Fin m // j ≠ j₀}) → WordCodec (S i))
    (r : (j : Fin m) → (h : j ≠ j₀) → S ⟨j, h⟩) : Fin m → List Bool :=
  fun j => if h : j = j₀ then [] else (codecs ⟨j, h⟩).enc (r j h)

private def exceptStateCodec {m : ℕ} {j₀ : Fin m} {S : {j : Fin m // j ≠ j₀} → Type}
    (codecs : (i : {j : Fin m // j ≠ j₀}) → WordCodec (S i)) :
    WordCodec ((j : Fin m) → (h : j ≠ j₀) → S ⟨j, h⟩) where
  enc := ⟨fun r => encFinFn m encBits (exceptStateWords codecs r), by
    intro r₁ r₂ h
    have hwords := (encFinFn m encBits).injective h
    funext j hj
    have hjw := congrFun hwords j
    simp only [exceptStateWords, dite_eq_right hj] at hjw
    exact (codecs ⟨j, hj⟩).enc.injective hjw⟩
  decode w j hj := (codecs ⟨j, hj⟩).decode (((Decoder.list Decoder.bits).decode w).getD j.val [])
  decode_enc r := by
    funext j hj
    have hget : (List.ofFn (exceptStateWords codecs r)).getD j.val [] =
        exceptStateWords codecs r j := by
      simp [List.getD_eq_getElem?_getD]
    change (codecs ⟨j, hj⟩).decode
      (((Decoder.list Decoder.bits).decode
        (encList encBits (List.ofFn (exceptStateWords codecs r)))).getD j.val []) = r j hj
    rw [(Decoder.list Decoder.bits).decode_enc, hget]
    simp only [exceptStateWords, dite_eq_right hj, (codecs ⟨j, hj⟩).decode_enc]

private def exceptNorm {m : ℕ} {j₀ : Fin m}
    (norm : (i : {j : Fin m // j ≠ j₀}) → PPTParam 0 → List Bool → List Bool)
    (p : PPTParam 0) (w : List Bool) : List Bool :=
  let ws := (Decoder.list Decoder.bits).decode w
  encFinFn m encBits fun j =>
    if h : j = j₀ then [] else norm ⟨j, h⟩ p (ws.getD j.val [])

private theorem computable_exceptNorm {m : ℕ} {j₀ : Fin m}
    (norm : (i : {j : Fin m // j ≠ j₀}) → PPTParam 0 → List Bool → List Bool)
    (hnorm : ∀ i, ComputableInPolyTime (fun x : PPTParam 0 × List Bool => norm i x.1 x.2)
      (encProd (encPPTParam 0) encBits) encBits) :
    ComputableInPolyTime (fun x : PPTParam 0 × List Bool => exceptNorm norm x.1 x.2)
      (encProd (encPPTParam 0) encBits) encBits := by
  have _ := (Decoder.list Decoder.bits).computableInPolyTime
  have hfin : ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool => fun j : Fin m =>
        if h : j = j₀ then []
        else norm ⟨j, h⟩ x.1 (((Decoder.list Decoder.bits).decode x.2).getD j.val []))
      (encProd (encPPTParam 0) encBits) (encFinFn m encBits) := by
    refine ComputableInPolyTime.finFn fun j => ?_
    by_cases h : j = j₀
    · simp only [dite_eq_left h]
      realize_ppt
    · simp only [dite_eq_right h]
      have := hnorm ⟨j, h⟩
      realize_ppt
  exact hfin.of_enc_eq fun _ => rfl

private def updateExceptWord {m : ℕ} {j₀ : Fin m}
    (norm : (i : {j : Fin m // j ≠ j₀}) → PPTParam 0 → List Bool → List Bool)
    (j : Fin m) (p : PPTParam 0) (w newW : List Bool) : List Bool :=
  let ws := (Decoder.list Decoder.bits).decode w
  encFinFn m encBits fun j' =>
    if j' = j then newW
    else if h' : j' = j₀ then []
    else norm ⟨j', h'⟩ p (ws.getD j'.val [])

private theorem computable_updateExceptWord {m : ℕ} {j₀ : Fin m}
    (norm : (i : {j : Fin m // j ≠ j₀}) → PPTParam 0 → List Bool → List Bool)
    (hnorm : ∀ i, ComputableInPolyTime (fun x : PPTParam 0 × List Bool => norm i x.1 x.2)
      (encProd (encPPTParam 0) encBits) encBits) (j : Fin m) :
    ComputableInPolyTime
      (fun x : (PPTParam 0 × List Bool) × List Bool => updateExceptWord norm j x.1.1 x.1.2 x.2)
      (encProd (encProd (encPPTParam 0) encBits) encBits) encBits := by
  have _ := (Decoder.list Decoder.bits).computableInPolyTime
  have hfin : ComputableInPolyTime
      (fun x : (PPTParam 0 × List Bool) × List Bool => fun j' : Fin m =>
        if j' = j then x.2
        else if h' : j' = j₀ then []
        else norm ⟨j', h'⟩ x.1.1 (((Decoder.list Decoder.bits).decode x.1.2).getD j'.val []))
      (encProd (encProd (encPPTParam 0) encBits) encBits) (encFinFn m encBits) := by
    refine ComputableInPolyTime.finFn fun j' => ?_
    by_cases hj' : j' = j
    · simp only [ite_eq_left hj']
      realize_ppt
    · by_cases h' : j' = j₀
      · simp only [ite_eq_right hj', dite_eq_left h']
        realize_ppt
      · simp only [ite_eq_right hj', dite_eq_right h']
        have := hnorm ⟨j', h'⟩
        realize_ppt
  exact hfin.of_enc_eq fun _ => rfl

private theorem updateExceptWord_eq {m : ℕ} {j₀ : Fin m} {S : {j : Fin m // j ≠ j₀} → Type}
    (codecs : (i : {j : Fin m // j ≠ j₀}) → WordCodec (S i))
    {j : Fin m} (hj : j ≠ j₀) (p : PPTParam 0) (w : List Bool) (s' : S ⟨j, hj⟩) :
    updateExceptWord (fun i _ u => (codecs i).enc ((codecs i).decode u)) j p w
        ((codecs ⟨j, hj⟩).enc s') =
      (exceptStateCodec codecs).enc
        (Function.update ((exceptStateCodec codecs).decode w) j fun _ => s') := by
  dsimp only [updateExceptWord, exceptStateCodec, exceptStateWords, Function.Embedding.coeFn_mk]
  refine congrArg (encFinFn m encBits) (funext fun j' => ?_)
  by_cases hj' : j' = j
  · subst hj'
    simp only [exceptStateWords, ite_true, dite_eq_right hj, Function.update_self]
  · by_cases h0 : j' = j₀
    · simp only [exceptStateWords, ite_eq_right hj', dite_eq_left h0]
    · simp only [exceptStateWords, ite_eq_right hj', dite_eq_right h0, Function.update_of_ne hj']

private theorem length_exceptStateCodec_update_le {m : ℕ} {j₀ : Fin m}
    {S : {j : Fin m // j ≠ j₀} → Type}
    (codecs : (i : {j : Fin m // j ≠ j₀}) → WordCodec (S i))
    (r : (j : Fin m) → (h : j ≠ j₀) → S ⟨j, h⟩) {j : Fin m} (hj : j ≠ j₀)
    (s' : S ⟨j, hj⟩) {g : ℕ}
    (hg : ((codecs ⟨j, hj⟩).enc s').length ≤ ((codecs ⟨j, hj⟩).enc (r j hj)).length + g) :
    ((exceptStateCodec codecs).enc (Function.update r j fun _ => s')).length ≤
      ((exceptStateCodec codecs).enc r).length + 2 * g := by
  change (encFinFn m encBits _).length ≤ (encFinFn m encBits _).length + 2 * g
  rw [length_encFinFn, length_encFinFn]
  calc
    _ ≤ ∑ j' : Fin m, ((2 * (exceptStateWords codecs r j').length + 1) +
        if j' = j then 2 * g else 0) := by
      refine Finset.sum_le_sum fun j' _ => ?_
      by_cases hj' : j' = j
      · subst hj'
        simp only [exceptStateWords, dite_eq_right hj, Function.update_self, encBits_apply,
          ite_true]
        omega
      · simp only [exceptStateWords, Function.update_of_ne hj', encBits_apply, ite_eq_right hj',
          Nat.add_zero]
        exact le_rfl
    _ = _ := by simp [Finset.sum_add_distrib]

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
          else (fun s (_ : j ≠ j₀) => s) <$> initF ⟨j, h⟩ p.secParam := by
  let wordInit (j : Fin m) (p : PPTParam 0) : ProbComp (List Bool) :=
    if h : j = j₀ then pure []
    else (codecs ⟨j, h⟩ p.secParam p.corrupted).enc <$> initF ⟨j, h⟩ p.secParam
  have hpi : IsPPTOn (encPPTParam 0) (encFinFn m encBits)
      (fun p => OracleComp.pi fun j => wordInit j p) :=
    IsPPTOn.pi fun j => by
      by_cases h : j = j₀
      · simp only [wordInit, dite_eq_left h]
        exact (ComputableInPolyTime.const (encIn := encPPTParam 0) (encOut := encBits) []).isPPTOn
      · simp only [wordInit, dite_eq_right h]
        exact hinit ⟨j, h⟩
  rw [isPPTOn_iff_encoded] at hpi
  refine hpi.congr fun p => ?_
  rw [ProbComp.eval_map, ProbComp.eval_map]
  change PMF.map (encFinFn m encBits) _ =
    PMF.map (encFinFn m encBits ∘ exceptStateWords fun i => codecs i p.secParam p.corrupted) _
  rw [← PMF.map_comp]
  refine congrArg (PMF.map (encFinFn m encBits)) ?_
  change _ = PMF.map (fun (r : (j : Fin m) → (h : j ≠ j₀) → S ⟨j, h⟩ p.secParam) j =>
    if h : j = j₀ then [] else (codecs ⟨j, h⟩ p.secParam p.corrupted).enc (r j h)) _
  rw [← ProbComp.eval_pi_map (β := fun _ => List Bool) _
    (fun (j : Fin m) (v : (h : j ≠ j₀) → S ⟨j, h⟩ p.secParam) =>
      if h : j = j₀ then [] else (codecs ⟨j, h⟩ p.secParam p.corrupted).enc (v h))]
  refine ProbComp.eval_pi_congr fun j => ?_
  by_cases h : j = j₀
  · simp only [wordInit, dite_eq_left h, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  · simp only [wordInit, dite_eq_right h, ProbComp.eval_map, PMF.map_comp, Function.comp_def]

private def sumExceptGrowth {m : ℕ} {j₀ : Fin m}
    (g : {j : Fin m // j ≠ j₀} → PPTParam 0 → List Bool → ℕ)
    (p : PPTParam 0) (w : List Bool) : ℕ :=
  2 * ∑ i : {j : Fin m // j ≠ j₀}, g i p w

private theorem polyBounded_sumExceptGrowth {m : ℕ} {j₀ : Fin m}
    (g : {j : Fin m // j ≠ j₀} → PPTParam 0 → List Bool → ℕ)
    (hg : ∀ i, PolyBounded (fun pair : PPTParam 0 × List Bool =>
        (encProd (encPPTParam 0) encBits pair).length) (fun pair => g i pair.1 pair.2)) :
    PolyBounded (fun pair : PPTParam 0 × List Bool =>
        (encProd (encPPTParam 0) encBits pair).length)
      (fun pair => sumExceptGrowth g pair.1 pair.2) :=
  (PolyBounded.const 2).mul (PolyBounded.sum Finset.univ fun i _ => hg i)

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

private theorem isPPT_hybridFamily_except {m : ℕ} {ιI : Type} {I : ιI → Type}
    {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {iI : WordInterface I} {iE : (j : Fin m) → WordInterface (E j)}
    {real ideal : (j : Fin m) → Package I (E j)} {j₀ : Fin m}
    (hreal : ∀ j, j₀ < j → (real j).IsPPT iI (iE j))
    (hideal : ∀ j, j < j₀ → (ideal j).IsPPT iI (iE j))
    (i : {j : Fin m // j ≠ j₀}) :
    Package.IsPPT (fun κ => hybridFamily (fun j => real j κ) (fun j => ideal j κ) j₀.val i.val)
      iI (iE i.val) := by
  by_cases hlt : i.val.val < j₀.val
  · simpa only [hybridFamily, ite_eq_left hlt] using hideal i.val hlt
  · have hgt : j₀ < i.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm i.property)
    simpa only [hybridFamily, ite_eq_right hlt] using hreal i.val hgt

private theorem isReplyBounded_hybridFamily_except {m : ℕ} {ιI : Type} {I : ιI → Type}
    {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {iI : WordInterface I} {iE : (j : Fin m) → WordInterface (E j)}
    {real ideal : (j : Fin m) → Package I (E j)} {j₀ : Fin m}
    (hreal : ∀ j, j₀ < j → (real j).IsReplyBounded iI (iE j))
    (hideal : ∀ j, j < j₀ → (ideal j).IsReplyBounded iI (iE j))
    (i : {j : Fin m // j ≠ j₀}) :
    Package.IsReplyBounded
      (fun κ => hybridFamily (fun j => real j κ) (fun j => ideal j κ) j₀.val i.val)
      iI (iE i.val) := by
  by_cases hlt : i.val.val < j₀.val
  · simpa only [hybridFamily, ite_eq_left hlt] using hideal i.val hlt
  · have hgt : j₀ < i.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm i.property)
    simpa only [hybridFamily, ite_eq_right hlt] using hreal i.val hgt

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
    (cIn : ChIn) (idx : ℕ) :
    ComputableInPolyTime
      (fun x : PPTParam 0 × (ChOut × List Bool) × List Bool =>
        (x.1, (cIn, x.2.1.2), ((Decoder.list Decoder.bits).decode x.2.2).getD idx []))
      (encHandlerCall (encPPTParam 0) (encFinite ChOut) encBits)
      (encHandlerCall (encPPTParam 0) (encFinite ChIn) encBits) := by
  have _ := (Decoder.list Decoder.bits).computableInPolyTime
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
  have hupd := length_exceptStateCodec_update_le
    (fun i => (certs i).codec p.secParam p.corrupted) r hj x.2 hstep
  have hsum : 2 * (certs ⟨j, hj⟩).growth p req ≤
      sumExceptGrowth (fun i => (certs i).growth) p req :=
    Nat.mul_le_mul_left 2
      (Finset.single_le_sum (f := fun i : {j : Fin m // j ≠ j₀} => (certs i).growth p req)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨j, hj⟩ : {j : Fin m // j ≠ j₀})))
  exact hupd.trans (Nat.add_le_add_left hsum _)

private theorem isPPT_except_update_step {m : ℕ} {j₀ : Fin m} {ChOut Op : Type}
    [Finite ChOut] [DecidableEq Op]
    {norm : (i : {j : Fin m // j ≠ j₀}) → PPTParam 0 → List Bool → List Bool}
    (hnorm : ∀ i, ComputableInPolyTime (fun x : PPTParam 0 × List Bool => norm i x.1 x.2)
      (encProd (encPPTParam 0) encBits) encBits)
    (j : Fin m)
    {step : PPTParam 0 × (ChOut × List Bool) × List Bool →
      FunctionOracleComp Op (List Bool × List Bool)}
    (hstep : IsOraclePPTOn (Operation := Op)
      (encHandlerCall (encPPTParam 0) (encFinite ChOut) encBits) (encProd encBits encBits) step) :
    IsOraclePPTOn (Operation := Op)
      (encHandlerCall (encPPTParam 0) (encFinite ChOut) encBits) (encProd encBits encBits)
      (fun x => (fun res => (res.1, updateExceptWord norm j x.1 x.2.2 res.2)) <$> step x) :=
  hstep.map_with (f := fun x res => (res.1, updateExceptWord norm j x.1 x.2.2 res.2)) (by
    have _ := computable_updateExceptWord norm hnorm j
    unfold encHandlerCall
    realize_ppt)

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
      (fun x => wordHandle
        (fun κ _ => ({
          State := (j : Fin m) → (h : j ≠ j₀) → (F ⟨j, h⟩ κ).State
          init := OracleComp.pi fun j =>
            if h : j = j₀ then pure fun h' => absurd h h'
            else (fun s (_ : j ≠ j₀) => s) <$> (F ⟨j, h⟩ κ).init
          handle := handleFn κ } : Machine J K))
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
    Package.IsPPT
      (fun κ => ({
        State := (j : Fin m) → (h : j ≠ j₀) → (F ⟨j, h⟩ κ).State
        init := OracleComp.pi fun j =>
          if h : j = j₀ then pure fun h' => absurd h h'
          else (fun s (_ : j ≠ j₀) => s) <$> (F ⟨j, h⟩ κ).init
        handle := handleFn κ } : Machine J K))
      iJ iK :=
  ⟨{
    codec := fun κ C => exceptStateCodec fun i => (certs i).codec κ C
    init := isPPTOn_exceptInit (fun i κ => (F i κ).init) (fun i => (certs i).codec)
      fun i => (certs i).init
    normalize := computable_exceptNorm
      (fun i p u => ((certs i).codec p.secParam p.corrupted).enc
        (((certs i).codec p.secParam p.corrupted).decode u))
      fun i => (certs i).normalize
    growth := sumExceptGrowth fun i => (certs i).growth
    growth_poly := polyBounded_sumExceptGrowth _ fun i => (certs i).growth_poly
    handle := IsOraclePPTOn.finite_cases (Operation := iJ.Channel)
      (tagEncoding := encFinite iK.Channel)
      (tag := fun x : PPTParam 0 × (iK.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch (x : PPTParam 0 × (iK.Channel × List Bool) × List Bool) =>
        wordHandle
          (fun κ _ => ({
            State := (j : Fin m) → (h : j ≠ j₀) → (F ⟨j, h⟩ κ).State
            init := OracleComp.pi fun j =>
              if h : j = j₀ then pure fun h' => absurd h h'
              else (fun s (_ : j ≠ j₀) => s) <$> (F ⟨j, h⟩ κ).init
            handle := handleFn κ } : Machine J K))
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

private theorem support_lowerWith_liftInr {ιE ιI α : Type} {E : ιE → Type} {I : ιI → Type}
    (iE : WordInterface E) (iI : WordInterface I) (limit : ℕ) (p : ProbOracleComp I α) :
    OracleComp.support (ProbOracleComp.lowerWith (iE.sum iI) limit (liftInr (E := E) p)) =
      OracleComp.support (ProbOracleComp.lowerWith iI limit p) :=
  support_lowerWith_liftRightProgram iE iI limit p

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
  let norm (i : {j : Fin m // j ≠ j₀}) (p : PPTParam 0) (u : List Bool) : List Bool :=
    ((certs i).codec p.secParam p.corrupted).enc (((certs i).codec p.secParam p.corrupted).decode u)
  have hnorm : ∀ i, ComputableInPolyTime (fun x : PPTParam 0 × List Bool => norm i x.1 x.2)
      (encProd (encPPTParam 0) encBits) encBits := fun i => (certs i).normalize
  rcases ch with ⟨j, cE⟩
  by_cases hj : j = j₀
  · subst hj
    refine (isPPT_forward_branch (iE := depSessionInterface iE) cE (exceptNorm norm)
      (computable_exceptNorm norm hnorm)).congr fun x _ _ _ => ?_
    simp only [wordHandle, depSessionInterface, hybridReductionDep, codec, exceptNorm, norm,
      StateT.run, ProbOracleComp.lowerWith, Functor.map_map]
    rfl
  · let i : {j : Fin m // j ≠ j₀} := ⟨j, hj⟩
    have hstep := ((certs i).handle.isPPTOn_runEmptyOracle.preprocess
      (computable_exceptCallPrep (ChOut := (depSessionInterface iE).Channel)
        cE j.val)).isOraclePPTOn (Operation := (iE j₀).Channel)
    refine (isPPT_except_update_step (ChOut := (depSessionInterface iE).Channel)
      hnorm j hstep).congr fun x _ _ _ => ?_
    refine congrArg (fun prog => ProbOracleComp.runWith _ prog _) ?_
    have hword : wordHandle (fun κ _ => hybridReductionDep j₀ fun i => F i κ)
        (iE j₀) (depSessionInterface iE) codec x.1 (⟨j, cE⟩, x.2.1.2) x.2.2 =
        (fun res => ((iE j).reply ((iE j).decodeQuery cE x.2.1.2) res.1,
          (codec x.1.secParam x.1.corrupted).enc
            (Function.update ((codec x.1.secParam x.1.corrupted).decode x.2.2) j
              fun _ => res.2))) <$>
          ProbOracleComp.sample (Machine.closeProgram
            (((F i x.1.secParam).handle ((iE j).decodeQuery cE x.2.1.2)).run
              ((codec x.1.secParam x.1.corrupted).decode x.2.2 j hj))) := by
      dsimp only [wordHandle, depSessionInterface, hybridReductionDep, StateT.run]
      rw [dite_eq_right hj, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_sample, Functor.map_map]
      rfl
    rw [hword]
    dsimp only [wordHandle]
    rw [ProbOracleComp.run_map, run_lowerWith_empty_eq_closeProgram,
      ProbOracleComp.sample_map, Functor.map_map]
    refine congrArg (· <$> ProbOracleComp.sample _) (funext fun res => ?_)
    exact Prod.ext rfl
      (updateExceptWord_eq (fun k => (certs k).codec x.1.secParam x.1.corrupted) hj x.1 x.2.2 res.2)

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
    supp_cases hres [dite_eq_left rfl, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery] with
      ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, rfl⟩
    exact Nat.le_add_right _ _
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
    supp_cases hx [dite_eq_left rfl, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery] with
      ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl⟩
    exact (hle0 p e w).trans (Nat.le_add_right _ _)
  · supp_cases hx [dite_eq_right hj, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_sample, ProbOracleComp.support_sample] with ⟨y, hy, rfl⟩
    have hmem := mem_support_lowerWith_empty_of_mem_closeProgram p.replyBound _ hy
    have h1 := hle ⟨j, hj⟩ p e (r j hj) y hmem
    have h2 : bound ⟨j, hj⟩ p ≤ ∑ i : {j : Fin m // j ≠ j₀}, bound i p :=
      Finset.single_le_sum (f := fun i : {j : Fin m // j ≠ j₀} => bound i p)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨j, hj⟩ : {j : Fin m // j ≠ j₀}))
    exact h1.trans (h2.trans (Nat.le_add_left _ _))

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
    (isPPT_hybridReductionDep j₀ (isPPT_hybridFamily_except hreal hideal))
    (isReplyBounded_hybridReductionDep j₀ (isReplyBounded_hybridFamily_except hrealR hidealR))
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
      advantage (A κ (z κ)) (parFinDep fun j => real j κ) (parFinDep fun j => ideal j κ)) := by
  have hsum : Negligible (fun κ => ∑ j : Fin m,
      advantage (hybridDistinguisherDep (fun k => real k κ) (fun k => ideal k κ) (A κ (z κ)) j)
        (real j κ) (ideal j κ)) := by
    rw [← Finset.sum_fn]
    exact Negligible.sum Finset.univ fun j _ =>
      hsingle j (fun κ w => hybridDistinguisherDep (fun k => real k κ) (fun k => ideal k κ)
        (A κ w) j)
        (isPPT_hybridDistinguisherDep j (fun k _ => hreal k) (fun k _ => hrealR k)
          (fun k _ => hideal k) (fun k _ => hidealR k) hA)
  exact negligible_of_le hsum fun κ =>
    advantage_parFinDep_le_sum (fun j => real j κ) (fun j => ideal j κ) (A κ (z κ))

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

private theorem isReplyBounded_prodOfDep {m : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {M : Package I (depSessionSpec fun _ : Fin m => E)}
    (hM : M.IsReplyBounded iI (depSessionInterface fun _ => iE)) :
    Package.IsReplyBounded (fun κ => prodOfDep (M κ)) iI (sessionInterface m iE) := by
  obtain ⟨bound, hpoly, hle⟩ := hM
  exact ⟨bound, hpoly, fun p ⟨j, e⟩ s x hx => hle p ⟨j, e⟩ s x hx⟩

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
      (sessionInterface m iE) :=
  isReplyBounded_prodOfDep
    (isReplyBounded_hybridReductionDep (E := fun _ => E) (iE := fun _ => iE) j₀ hF)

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
      (isPPT_hybridFamily_except (E := fun _ => E) (iE := fun _ => iE) hreal hideal))
    (isReplyBounded_hybridReduction j₀
      (isReplyBounded_hybridFamily_except (E := fun _ => E) (iE := fun _ => iE) hrealR hidealR))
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
      advantage (A κ (z κ)) (parFin fun j => real j κ) (parFin fun j => ideal j κ)) := by
  have hsum : Negligible (fun κ => ∑ j : Fin m,
      advantage (hybridDistinguisher (fun k => real k κ) (fun k => ideal k κ) (A κ (z κ)) j)
        (real j κ) (ideal j κ)) := by
    rw [← Finset.sum_fn]
    exact Negligible.sum Finset.univ fun j _ =>
      hsingle j (fun κ w => hybridDistinguisher (fun k => real k κ) (fun k => ideal k κ) (A κ w) j)
        (isPPT_hybridDistinguisher j (fun k _ => hreal k) (fun k _ => hrealR k)
          (fun k _ => hideal k) (fun k _ => hidealR k) hA)
  exact negligible_of_le hsum fun κ =>
    advantage_parFin_le_sum (fun j => real j κ) (fun j => ideal j κ) (A κ (z κ))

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
  let norm (i : {j : Fin m // j ≠ j₀}) (p : PPTParam 0) (u : List Bool) : List Bool :=
    ((certs i).codec p.secParam p.corrupted).enc (((certs i).codec p.secParam p.corrupted).decode u)
  have hnorm : ∀ i, ComputableInPolyTime (fun x : PPTParam 0 × List Bool => norm i x.1 x.2)
      (encProd (encPPTParam 0) encBits) encBits := fun i => (certs i).normalize
  rcases ch with ⟨j, cE⟩ | cI
  · by_cases hj : j = j₀
    · subst hj
      refine (isPPT_forward_branch (iI := iE.sum iI) (iE := (sessionInterface m iE).sum iI)
        (.inl cE) (exceptNorm norm) (computable_exceptNorm norm hnorm)).congr fun x _ _ _ => ?_
      simp only [wordHandle, WordInterface.sum, sessionInterface, globalReduction, codec,
        exceptNorm, norm, StateT.run, ProbOracleComp.lowerWith]
      rfl
    · let i : {j : Fin m // j ≠ j₀} := ⟨j, hj⟩
      let prog
          (x : PPTParam 0 × (((sessionInterface m iE).sum iI).Channel × List Bool) × List Bool) :
          ProbOracleComp I (List Bool × List Bool) :=
        let q := iE.decodeQuery cE x.2.1.2
        (fun res => (iE.reply q res.1, ((certs i).codec x.1.secParam x.1.corrupted).enc res.2)) <$>
          (((F i x.1.secParam).handle q).run
            (((certs i).codec x.1.secParam x.1.corrupted).decode
              (((Decoder.list Decoder.bits).decode x.2.2).getD j.val [])))
      have hadapt := WordInterface.isOraclePPTOn_lowerWith_adapt
        (WordInterface.PortMap.inr iE iI) (program := prog)
        (((certs i).handle.preprocess
          (computable_exceptCallPrep (ChOut := ((sessionInterface m iE).sum iI).Channel)
            cE j.val)).congr fun x _ _ _ => by
          simp only [prog, wordHandle, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map])
        (by
          unfold encHandlerCall
          realize_ppt)
        (fun x _ w => List.length_take_le x.1.replyBound w)
      refine (isPPT_except_update_step (ChOut := ((sessionInterface m iE).sum iI).Channel)
        hnorm j hadapt).congr fun x _ _ _ => ?_
      refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
      dsimp only [wordHandle, globalReduction, prog, StateT.run]
      rw [show ((sessionInterface m iE).sum iI).decodeQuery (.inl (j, cE)) x.2.1.2 =
          .inl (j, iE.decodeQuery cE x.2.1.2) from rfl]
      dsimp only
      rw [dite_eq_right hj, liftInr_eq_adapt_inr iE iI]
      simp only [WordInterface.PortMap.adapt, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_map, Functor.map_map]
      refine congrArg (· <$> ProbOracleComp.simulate _ _) (funext fun res => ?_)
      exact Prod.ext rfl
        (updateExceptWord_eq (fun k => (certs k).codec x.1.secParam x.1.corrupted) hj x.1 x.2.2
          res.2)
  · refine (isPPT_forward_branch (iI := iE.sum iI) (iE := (sessionInterface m iE).sum iI)
      (.inr cI) (exceptNorm norm) (computable_exceptNorm norm hnorm)).congr fun x _ _ _ => ?_
    simp only [wordHandle, WordInterface.sum, sessionInterface, globalReduction, codec,
      exceptNorm, norm, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]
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
  rcases req with ⟨ch, req⟩
  rcases ch with ⟨j, cE⟩ | cI
  · rw [show ((sessionInterface m iE).sum iI).decodeQuery (.inl (j, cE)) req =
        .inl (j, iE.decodeQuery cE req) from rfl] at hres
    dsimp only [globalReduction, StateT.run] at hres
    by_cases hj : j = j₀
    · subst hj
      supp_cases hres [dite_eq_left rfl, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery] with
        ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, rfl⟩
      exact Nat.le_add_right _ _
    · supp_cases hres [dite_eq_right hj, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] with
        ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith (iE.sum iI) p.replyBound
        (liftInr (E := E) (((F ⟨j, hj⟩ p.secParam).handle (iE.decodeQuery cE req)).run
          (r j hj)))) at hx
      rw [support_lowerWith_liftInr iE iI p.replyBound] at hx
      exact preserve_except_step (I := fun _ => I) (E := fun _ => E) (iI := fun _ => iI)
        (iE := fun _ => iE) certs p hj cE req r x hx
  · rw [show ((sessionInterface m iE).sum iI).decodeQuery (.inr cI) req =
        .inr (iI.decodeQuery cI req) from rfl] at hres
    dsimp only [globalReduction, StateT.run] at hres
    supp_cases hres [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery] with
      ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, rfl⟩
    exact Nat.le_add_right _ _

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
      supp_cases hx [dite_eq_left rfl, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery] with
        ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl⟩
      exact (hleE p e w).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · supp_cases hx [dite_eq_right hj, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] with
        ⟨y, hy, rfl⟩
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith (iE.sum iI) p.replyBound
        (liftInr (E := E) (((F ⟨j, hj⟩ p.secParam).handle e).run (r j hj)))) at hy
      rw [support_lowerWith_liftInr iE iI p.replyBound] at hy
      have h1 := hle ⟨j, hj⟩ p e (r j hj) y hy
      have h2 : bound ⟨j, hj⟩ p ≤ ∑ i : {j : Fin m // j ≠ j₀}, bound i p :=
        Finset.single_le_sum (f := fun i : {j : Fin m // j ≠ j₀} => bound i p)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨j, hj⟩ : {j : Fin m // j ≠ j₀}))
      exact h1.trans (h2.trans (Nat.le_add_left _ _))
  · dsimp only [globalReduction, WordInterface.sum, sessionInterface, StateT.run] at hx ⊢
    supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.sum] with
      ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl⟩
    exact (hleI p qI w).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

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
      (iE.sum iI) := by
  let F : {j : Fin m // j ≠ j₀} → Package I E :=
    fun i κ => hybridFamily (fun j => real j κ) (fun j => ideal j κ) j₀.val i.val
  have hF : ∀ i, (F i).IsPPT iI iE := fun i =>
    isPPT_hybridFamily_except (E := fun _ => E) (iE := fun _ => iE) hreal hideal i
  have hFR : ∀ i, (F i).IsReplyBounded iI iE := fun i =>
    isReplyBounded_hybridFamily_except (E := fun _ => E) (iE := fun _ => iE) hrealR hidealR i
  exact Machine.isOraclePPTOn_lowerWith_link (M := fun κ _ => globalReduction j₀ fun i => F i κ)
    hA (isPPT_globalReduction j₀ hF) (isReplyBounded_globalReduction j₀ hFR) (∅ : Finset (Fin 0))

/-- **Computational global-setup multi-session hybrid theorem.** If `real j` and `ideal j` are
strict PPT and reply-bounded and each single-session world `eucWorld (real j) G` is
computationally indistinguishable from `eucWorld (ideal j) G` to every strict-PPT distinguisher
over `iE.sum iI`, then `globalWorld real G` and `globalWorld ideal G` are computationally
indistinguishable to every strict-PPT multi-session distinguisher over
`(sessionInterface m iE).sum iI`. No efficiency or reply-bound hypothesis on `G` is required. -/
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
        (globalWorld (fun j => real j κ) (G κ)) (globalWorld (fun j => ideal j κ) (G κ))) := by
  have hsum : Negligible (fun κ => ∑ j : Fin m,
      advantage (globalDistinguisher (fun k => real k κ) (fun k => ideal k κ) (A κ (z κ)) j)
        (eucWorld (real j κ) (G κ)) (eucWorld (ideal j κ) (G κ))) := by
    rw [← Finset.sum_fn]
    exact Negligible.sum Finset.univ fun j _ =>
      hsingle j (fun κ w => globalDistinguisher (fun k => real k κ) (fun k => ideal k κ) (A κ w) j)
        (isPPT_globalDistinguisher j (fun k _ => hreal k) (fun k _ => hrealR k)
          (fun k _ => hideal k) (fun k _ => hidealR k) hA)
  exact negligible_of_le hsum fun κ =>
    advantage_globalWorld_le_sum (fun j => real j κ) (fun j => ideal j κ) (G κ) (A κ (z κ))

end GlobalHybrid

end Cslib.Crypto.Protocols.SSP

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Library infrastructure (no cited result): fixing the static corruption set `C : Finset (Fin n)`
transports an `n`-party `Machine.IsPPTFamily` to an `SSP.Package.IsPPT` certificate. -/
theorem Machine.IsPPTFamily.toPackage {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {M : ℕ → Finset (Fin n) → Machine I E}
    (hM : Machine.IsPPTFamily M iI iE) (C : Finset (Fin n)) :
    SSP.Package.IsPPT (fun κ => M κ C) iI iE := by
  obtain ⟨cert⟩ := hM
  have hfix : ComputableInPolyTime
      (fun p : PPTParam 0 => (⟨p.secParam, p.replyBound, C⟩ : PPTParam n))
      (encPPTParam 0) (encPPTParam n) := by realize_ppt
  have hnormPrep : ComputableInPolyTime
      (fun pair : PPTParam 0 × List Bool =>
        ((⟨pair.1.secParam, pair.1.replyBound, C⟩ : PPTParam n), pair.2))
      (encProd (encPPTParam 0) encBits) (encProd (encPPTParam n) encBits) := by realize_ppt
  have hgp : Turing.MultiTapeTM.PolyBounded
      (fun pair : PPTParam 0 × List Bool => (encProd (encPPTParam 0) encBits pair).length)
      (fun pair => cert.growth ⟨pair.1.secParam, pair.1.replyBound, C⟩ pair.2) :=
    cert.growth_poly.comp hnormPrep.polyBounded_length
  refine ⟨{
    codec := fun κ _ => cert.codec κ C
    init := cert.init.preprocess hfix
    normalize := (cert.normalize.comp hnormPrep).of_enc_eq fun _ => rfl
    handle := cert.handle.preprocess
      (prepare := fun x : PPTParam 0 × (iE.Channel × List Bool) × List Bool =>
        (⟨x.1.secParam, x.1.replyBound, C⟩, x.2.1, x.2.2))
      (by unfold encHandlerCall; realize_ppt)
    growth := fun p w => cert.growth ⟨p.secParam, p.replyBound, C⟩ w
    growth_poly := hgp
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
  have hfix : ComputableInPolyTime
      (fun p : PPTParam 0 => (⟨p.secParam, p.replyBound, C⟩ : PPTParam n))
      (encPPTParam 0) (encPPTParam n) := by realize_ppt
  exact ⟨fun p => bound ⟨p.secParam, p.replyBound, C⟩, hpoly.comp hfix.polyBounded_length,
    fun p q s x hx => hle ⟨p.secParam, p.replyBound, C⟩ q s x hx⟩

end Cslib.Crypto.Protocols.UC
