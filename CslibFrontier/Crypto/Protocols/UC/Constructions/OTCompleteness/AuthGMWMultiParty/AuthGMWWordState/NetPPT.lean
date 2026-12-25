/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.StateCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict Oracle-PPT Certificate for `authGMWHybridWord`'s Network Handler

Proves `oppt_netHandleWord`: for every fixed `n ≥ 1` and every `cap : ℕ → ℕ` computable in
polynomial time from unary `κ` to binary `encNat`, the lowered outer-network transition
`AuthGMWWordState.netHandleWord` is uniform strict oracle PPT (`IsOraclePPTOn`) over `subIface n`
(#1212).

This module provides the network-handler step certificate consumed by follow-up work under #1212
(`AuthGMWMultiParty.AuthGMWWordState`). It lives in this library's fixed-`n`, static-corruption,
pull-based word-port UC model; no equivalence with interactive Turing machine UC [Canetti2020] is
claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.oppt_netHandleWord`: uniform strict oracle-PPT
  certificate for `netHandleWord` over `subIface n`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWWordState

open Turing.MultiTapeTM Cslib.Probability

/-! ### Finite `Option Bool` accumulator helpers -/

private def crossAccStep {n : ℕ} (j : Fin n) (acc : Bool × (Fin n → Bool))
    (o1 o2 : Option Bool) : Bool × (Fin n → Bool) :=
  match o1, o2 with
  | some u1, some u2 => (acc.1, Function.update acc.2 j (u1 ^^ u2))
  | _, _ => (false, acc.2)

@[local fun_prop] private theorem computable_crossAccStep {n : ℕ} {γ : Type} {ea : γ ↪ List Bool}
    (j : Fin n) {acc : γ → Bool × (Fin n → Bool)} {o1 o2 : γ → Option Bool}
    (hacc : ComputableInPolyTime acc ea (encProd encBool (encFinFn n encBool)))
    (h1 : ComputableInPolyTime o1 ea (encSilentOption encBool))
    (h2 : ComputableInPolyTime o2 ea (encSilentOption encBool)) :
    ComputableInPolyTime (fun a => crossAccStep j (acc a) (o1 a) (o2 a))
      ea (encProd encBool (encFinFn n encBool)) := by
  have hArgs : ComputableInPolyTime (fun a => (acc a, o1 a, o2 a)) ea
      (encProd (encProd encBool (encFinFn n encBool))
        (encProd (encSilentOption encBool) (encSilentOption encBool))) := by
    realize_ppt
  exact (ComputableInPolyTime.of_finite
    (fun p : (Bool × (Fin n → Bool)) × Option Bool × Option Bool =>
      crossAccStep j p.1 p.2.1 p.2.2)).comp hArgs

/-! ### Subroutine-query oracle-PPT helpers over `subIface n` -/

private theorem oppt_qSub {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    (j : Fin (pairCount n + 1)) {eb : Option (AuthGMWSubOut n j) ↪ List Bool}
    (hreply : (authGMWSubPartyPort n j).reply = eb)
    {qi : α → Fin n} {qx : α → AuthGMWSubIn n j}
    {k : α → Option (AuthGMWSubOut n j) → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hreq : ComputableInPolyTime (fun a => (subIface n).request ⟨j, qi a, qx a⟩) ea encBits)
    (hk : IsOraclePPTOn (encProd ea eb) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (ProbOracleComp.query (spec := AuthGMWSubSpec n) ⟨j, qi a, qx a⟩ >>= k a) := by
  subst hreply
  let dec := (authGMWSubPartyPort n j).replyDecoder
  have _ := dec.computableInPolyTime
  have hprep : ComputableInPolyTime (fun p : α × List Bool => (p.1, dec.decode p.2))
      (encProd ea encBits) (encProd ea (authGMWSubPartyPort n j).reply) := by realize_ppt
  refine ((subIface n).isOraclePPTOn_lowerWith_queryBind
    (q := fun a => ⟨j, qi a, qx a⟩) (k := fun a w => k a (dec.decode w))
    (.const j) hreq hlim (hk.preprocess hprep)).congr fun a _ h s => ?_
  refine congrArg
    (fun p => ProbOracleComp.runWith h (ProbOracleComp.lowerWith (subIface n) (lim a) p) s) ?_
  exact congrArg (ProbOracleComp.query _ >>= ·)
    (funext fun r => congrArg (k a) (dec.decode_enc r))

private theorem oppt_qMH {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {qi : α → Fin n} {qx : α → MultiHComInput n}
    {k : α → Option (MultiHComOutput n) → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqx : ComputableInPolyTime qx ea (encMultiHComInput n))
    (hk : IsOraclePPTOn (encProd ea (encSilentOption (encMultiHComOutput n))) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (authGMWQueryMH (qi a) (qx a) >>= k a) :=
  oppt_qSub 0 rfl hlim (hqi.prod hqx).encoding_comp hk

private theorem oppt_qMH_drop {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {qi : α → Fin n} {qx : α → MultiHComInput n}
    {k : α → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqx : ComputableInPolyTime qx ea (encMultiHComInput n))
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (authGMWQueryMH (qi a) (qx a) >>= fun _ => k a) :=
  oppt_qMH hlim hqi hqx (hk.preprocess (.fst ea (encSilentOption (encMultiHComOutput n))))

private theorem oppt_qMH_pure {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {qi : α → Fin n} {qx : α → MultiHComInput n} {f : α → γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqx : ComputableInPolyTime qx ea (encMultiHComInput n))
    (hf : ComputableInPolyTime f ea ec) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (authGMWQueryMH (qi a) (qx a) >>= fun _ => pure (f a)) :=
  oppt_qMH_drop hlim hqi hqx ((subIface n).isOraclePPTOn_lowerWith_pure hf)

private theorem oppt_qPair_fixed {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {i j : Fin n} (hne : i ≠ j) {lim : α → ℕ} {qx : α → HComMulInput}
    {k : α → Option HComMulOutput → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqx : ComputableInPolyTime qx ea encHComMulInput)
    (hk : IsOraclePPTOn (encProd ea (encSilentOption encHComMulOutput)) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (authGMWQueryPair i j hne (qx a) >>= k a) :=
  oppt_qSub (findPair i j hne).succ rfl hlim
    ((ComputableInPolyTime.const i).prod hqx).encoding_comp hk

private def qPairOr {n : ℕ} (i j : Fin n) (x : HComMulInput) :
    ProbOracleComp (AuthGMWSubSpec n) (Option HComMulOutput) :=
  if hne : i ≠ j then authGMWQueryPair i j hne x else pure none

private theorem qPair_eq_or {n : ℕ} {i j : Fin n} (hne : i ≠ j) (x : HComMulInput) :
    authGMWQueryPair i j hne x = qPairOr i j x := by
  simp only [qPairOr, dite_eq_left hne]

private theorem oppt_qPairOr {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {qi qj : α → Fin n} {qx : α → HComMulInput}
    {k : α → Option HComMulOutput → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqj : ComputableInPolyTime qj ea (encFinEnum (Fin n)))
    (hqx : ComputableInPolyTime qx ea encHComMulInput)
    (hk : IsOraclePPTOn (encProd ea (encSilentOption encHComMulOutput)) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (qPairOr (qi a) (qj a) (qx a) >>= k a) := by
  refine IsOraclePPTOn.finite_cases (hqi.prod hqj)
    (branch := fun ij a => ProbOracleComp.lowerWith (subIface n) (lim a)
      (qPairOr ij.1 ij.2 (qx a) >>= k a)) ?_
  rintro ⟨i, j⟩
  by_cases hne : i ≠ j
  · simpa only [qPairOr, dite_eq_left hne] using oppt_qPair_fixed hne hlim hqx hk
  · refine (hk.preprocess (ComputableInPolyTime.id'.prod (.const none))).congr fun _ _ _ _ => ?_
    simp only [qPairOr, dite_eq_right hne, pure_bind]

private theorem oppt_qPairOr_drop {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {qi qj : α → Fin n} {qx : α → HComMulInput}
    {k : α → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqj : ComputableInPolyTime qj ea (encFinEnum (Fin n)))
    (hqx : ComputableInPolyTime qx ea encHComMulInput)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (qPairOr (qi a) (qj a) (qx a) >>= fun _ => k a) :=
  oppt_qPairOr hlim hqi hqj hqx (hk.preprocess (.fst ea (encSilentOption encHComMulOutput)))

private theorem oppt_qPairOr2 {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {qi qj : α → Fin n} {qx₁ qx₂ : α → HComMulInput}
    {k : α → Option HComMulOutput → Option HComMulOutput → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqj : ComputableInPolyTime qj ea (encFinEnum (Fin n)))
    (hqx₁ : ComputableInPolyTime qx₁ ea encHComMulInput)
    (hqx₂ : ComputableInPolyTime qx₂ ea encHComMulInput)
    (hk : IsOraclePPTOn
        (encProd (encProd ea (encSilentOption encHComMulOutput))
          (encSilentOption encHComMulOutput)) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1.1) (k p.1.1 p.1.2 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (qPairOr (qi a) (qj a) (qx₁ a) >>= fun r₁ =>
          qPairOr (qi a) (qj a) (qx₂ a) >>= fun r₂ => k a r₁ r₂) :=
  oppt_qPairOr hlim hqi hqj hqx₁
    (oppt_qPairOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hk)

private theorem oppt_qPairOr_drop2 {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {qi qj : α → Fin n} {qx₁ qx₂ : α → HComMulInput}
    {k : α → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqj : ComputableInPolyTime qj ea (encFinEnum (Fin n)))
    (hqx₁ : ComputableInPolyTime qx₁ ea encHComMulInput)
    (hqx₂ : ComputableInPolyTime qx₂ ea encHComMulInput)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (qPairOr (qi a) (qj a) (qx₁ a) >>= fun _ =>
          qPairOr (qi a) (qj a) (qx₂ a) >>= fun _ => k a) :=
  oppt_qPairOr_drop hlim hqi hqj hqx₁ (oppt_qPairOr_drop hlim hqi hqj hqx₂ hk)

private theorem oppt_foldPeers {n : ℕ} [NeZero n] {α β γ : Type}
    {ea : α ↪ List Bool} (eb : β ↪ List Bool) {ec : γ ↪ List Bool} {lim : α → ℕ}
    {pi : α → Fin n} {init : α → β}
    {step : (j : Fin n) → α → β → ProbOracleComp (AuthGMWSubSpec n) β}
    {k : α → β → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hpi : ComputableInPolyTime pi ea (encFinEnum (Fin n)))
    (hinit : ComputableInPolyTime init ea eb)
    (hstep : ∀ j : Fin n, IsOraclePPTOn (encProd ea eb) eb fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (step j p.1 p.2))
    (hk : IsOraclePPTOn (encProd ea eb) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        ((List.finRange n).foldlM
          (fun acc j => if pi a ≠ j then step j a acc else pure acc) (init a) >>= k a) := by
  refine (subIface n).isOraclePPTOn_lowerWith_bind
    ((subIface n).isOraclePPTOn_lowerWith_foldlM_const (List.finRange n) hinit fun j _ => ?_) hk
  have hj : ComputableInPolyTime (fun _ : α × β => j) (encProd ea eb) (encFinEnum (Fin n)) :=
    .const j
  exact (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt) (hstep j)
    ((subIface n).isOraclePPTOn_lowerWith_pure (.snd ea eb))

private theorem oppt_forPeers_then {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {qi : α → Fin n} {body : α → Fin n → ProbOracleComp (AuthGMWSubSpec n) Unit}
    {k : α → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hbody : ∀ j : Fin n, IsOraclePPTOn ea encUnit fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (body a j))
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        ((List.finRange n).foldlM
          (fun _ j => if qi a ≠ j then body a j else pure ()) () >>= fun _ => k a) :=
  oppt_foldPeers encUnit hqi (.const ()) (fun j => (hbody j).preprocess (.fst ea encUnit))
    (hk.preprocess (.fst ea encUnit))

private theorem oppt_qPairAllPeers_then {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {qi : α → Fin n} {qx : α → HComMulInput}
    {k : α → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqx : ComputableInPolyTime qx ea encHComMulInput)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (authGMWQueryPairAllPeers (qi a) (qx a) >>= fun _ => k a) := by
  simp only [authGMWQueryPairAllPeers, authGMWForPeers, qPair_eq_or, dite_eq_ite]
  exact oppt_forPeers_then hqi
    (fun j => oppt_qPairOr_drop hlim hqi (.const j) hqx
      ((subIface n).isOraclePPTOn_lowerWith_pure (.const ()))) hk

private theorem oppt_commitShareBoth {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {qi : α → Fin n} {ms ps : α → ℕ} {b : α → Bool}
    {k : α → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hms : ComputableInPolyTime ms ea encNat)
    (hps : ComputableInPolyTime ps ea encNat)
    (hb : ComputableInPolyTime b ea encBool)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (do let _ ← authGMWQueryMH (qi a) (.commit (ms a) (b a))
            authGMWQueryPairAllPeers (qi a) (.commit (ps a) (b a))
            k a) :=
  oppt_qMH_drop hlim hqi (by realize_ppt)
    (oppt_qPairAllPeers_then hlim hqi (by realize_ppt) hk)

private theorem oppt_collectPeerMultiOpen {n : ℕ} [NeZero n] {α : Type}
    {ea : α ↪ List Bool} {lim : α → ℕ} {qi : α → Fin n} {qids : α → List ℕ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqids : ComputableInPolyTime qids ea (encList encNat)) :
    IsOraclePPTOn ea (encSilentOption encBool) fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (authGMWCollectPeerMultiOpen (qi a) (qids a)) := by
  simp only [authGMWCollectPeerMultiOpen]
  refine (subIface n).isOraclePPTOn_lowerWith_foldlM_const (List.finRange n) (.const (some false))
    fun j _ => ?_
  have hj : ComputableInPolyTime (fun _ : α × Option Bool => j)
      (encProd ea (encSilentOption encBool)) (encFinEnum (Fin n)) := .const j
  exact (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    (oppt_qMH (by realize_ppt) (by realize_ppt) (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
    ((subIface n).isOraclePPTOn_lowerWith_pure (.snd ea (encSilentOption encBool)))

/-! ### Structured network-call context and per-branch oracle-PPT proofs -/

private structure NetQArgs (n : ℕ) : Type where
  p1 : Fin n
  p2 : Fin n
  w : ℕ
  t : ℕ
  op : AuthGMWWireOp n
  sk : AuthGMWSyncKey n
  bit : Bool

private enc_structure encNetQArgs (n : ℕ) : NetQArgs n where
  p1 : (encFinEnum (Fin n)),
  p2 : (encFinEnum (Fin n)),
  w : encNat,
  t : encNat,
  op : (encAuthGMWWireOp n),
  sk : (encAuthGMWSyncKey n),
  bit : encBool

private structure NetCtx (n : ℕ) : Type where
  param : PPTParam n
  capVal : ℕ
  state : HybridState n
  args : NetQArgs n

noncomputable section

private enc_structure encNetCtx (n : ℕ) : NetCtx n where
  param : (encPPTParam n),
  capVal : encNat,
  state : (encHybridState n),
  args : (encNetQArgs n)

private abbrev encNetOut (n : ℕ) : (AuthGMWNetR × HybridState n) ↪ List Bool :=
  encProd encAuthGMWNetR (encHybridState n)

private theorem oppt_ack {n : ℕ} [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (pure (AuthGMWNetR.ack, x.state)) :=
  (subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)

private theorem oppt_guardedNet {n : ℕ} [NeZero n]
    {P : NetCtx n → Prop} [∀ x, Decidable (P x)] {g : NetCtx n → Bool}
    {body : NetCtx n → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (hp : ComputableInPolyTime (fun x => decide (P x)) (encNetCtx n) encBool)
    (hg : ComputableInPolyTime g (encNetCtx n) encBool)
    (hbody : IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound (body x)) :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (if P x then pure (AuthGMWNetR.ack, x.state)
         else if g x then body x else pure (AuthGMWNetR.ack, x.state)) :=
  (subIface n).isOraclePPTOn_lowerWith_ite hp oppt_ack
    ((subIface n).isOraclePPTOn_lowerWith_cond hg hbody oppt_ack)

private theorem computable_ctx_and (n : ℕ) :
    ComputableInPolyTime
      (fun x : NetCtx n => wireOpAsAnd ((x.state.party x.args.p1).wireCmdAt x.capVal x.args.w))
      (encNetCtx n) (encSilentOption (encProd encNat encNat)) := by realize_ppt

private theorem computable_ctx_in (n : ℕ) :
    ComputableInPolyTime
      (fun x : NetCtx n => wireOpAsInput ((x.state.party x.args.p1).wireCmdAt x.capVal x.args.w))
      (encNetCtx n) (encSilentOption (encFinEnum (Fin n))) := by realize_ppt

private theorem computable_ctx_opIn (n : ℕ) :
    ComputableInPolyTime (fun x : NetCtx n => wireOpAsInput (some x.args.op))
      (encNetCtx n) (encSilentOption (encFinEnum (Fin n))) := by realize_ppt

private theorem computable_ctx_opAnd (n : ℕ) :
    ComputableInPolyTime (fun x : NetCtx n => wireOpAsAnd (some x.args.op))
      (encNetCtx n) (encSilentOption (encProd encNat encNat)) := by realize_ppt

private theorem computable_ctx_gateOpen (n : ℕ) {i : NetCtx n → Fin n}
    (hi : ComputableInPolyTime i (encNetCtx n) (encFinEnum (Fin n))) :
    ComputableInPolyTime
      (fun x : NetCtx n => mpGMWGateOpen x.param.secParam (i x) x.args.w x.args.op)
      (encNetCtx n) (encSilentOption (encProd (encList encNat) encBool)) := by realize_ppt

private theorem oppt_guardedAnd {n : ℕ} [NeZero n]
    {P : NetCtx n → Prop} [∀ x, Decidable (P x)] {g : NetCtx n → Bool}
    {body : NetCtx n → ℕ → ℕ → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (hp : ComputableInPolyTime (fun x => decide (P x)) (encNetCtx n) encBool)
    (hg : ComputableInPolyTime g (encNetCtx n) encBool)
    (hbody : IsOraclePPTOn (encProd (encNetCtx n) (encProd encNat encNat)) (encNetOut n) fun z =>
      ProbOracleComp.lowerWith (subIface n) z.1.param.replyBound (body z.1 z.2.1 z.2.2)) :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (if P x then pure (AuthGMWNetR.ack, x.state)
         else if g x then
           match wireOpAsAnd ((x.state.party x.args.p1).wireCmdAt x.capVal x.args.w) with
           | some (w₁, w₂) => body x w₁ w₂
           | none => pure (AuthGMWNetR.ack, x.state)
         else pure (AuthGMWNetR.ack, x.state)) := by
  refine oppt_guardedNet hp hg ?_
  option_match_to_elim
  exact (subIface n).isOraclePPTOn_lowerWith_optionCases (encProd encNat encNat)
    (hs := fun x q => body x q.1 q.2) (computable_ctx_and n) hbody oppt_ack

private theorem oppt_guardedInput {n : ℕ} [NeZero n]
    {P : NetCtx n → Prop} [∀ x, Decidable (P x)] {g : NetCtx n → Bool}
    {body : NetCtx n → Fin n → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (hp : ComputableInPolyTime (fun x => decide (P x)) (encNetCtx n) encBool)
    (hg : ComputableInPolyTime g (encNetCtx n) encBool)
    (hbody : IsOraclePPTOn (encProd (encNetCtx n) (encFinEnum (Fin n))) (encNetOut n) fun z =>
      ProbOracleComp.lowerWith (subIface n) z.1.param.replyBound (body z.1 z.2)) :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (if P x then pure (AuthGMWNetR.ack, x.state)
         else if g x then
           match wireOpAsInput ((x.state.party x.args.p1).wireCmdAt x.capVal x.args.w) with
           | some owner => body x owner
           | none => pure (AuthGMWNetR.ack, x.state)
         else pure (AuthGMWNetR.ack, x.state)) := by
  refine oppt_guardedNet hp hg ?_
  option_match_to_elim
  exact (subIface n).isOraclePPTOn_lowerWith_optionCases (encFinEnum (Fin n))
    (computable_ctx_in n) hbody oppt_ack

private theorem oppt_guardedAndUnit {n : ℕ} [NeZero n]
    {P : NetCtx n → Prop} [∀ x, Decidable (P x)] {g : NetCtx n → Bool}
    {body : NetCtx n → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (hp : ComputableInPolyTime (fun x => decide (P x)) (encNetCtx n) encBool)
    (hg : ComputableInPolyTime g (encNetCtx n) encBool)
    (hbody : IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound (body x)) :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (if P x then pure (AuthGMWNetR.ack, x.state)
         else if g x then
           match wireOpAsAnd ((x.state.party x.args.p1).wireCmdAt x.capVal x.args.w) with
           | some _ => body x
           | none => pure (AuthGMWNetR.ack, x.state)
         else pure (AuthGMWNetR.ack, x.state)) := by
  refine (oppt_guardedAnd hp hg (body := fun x _ _ => body x)
    (hbody.preprocess (.fst (encNetCtx n) (encProd encNat encNat)))).congr fun x _ _ _ => ?_
  cases wireOpAsAnd ((x.state.party x.args.p1).wireCmdAt x.capVal x.args.w) <;> rfl

private theorem oppt_optAck {n : ℕ} [NeZero n] {α β : Type}
    {ea : α ↪ List Bool} (eb : β ↪ List Bool) {lim : α → ℕ} {st : α → HybridState n}
    {f : β → Option Bool}
    {onSome : α → Bool → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (hst : ComputableInPolyTime st ea (encHybridState n))
    (hf : ComputableInPolyTime f eb (encSilentOption encBool))
    (hsome : IsOraclePPTOn (encProd ea encBool) (encNetOut n) fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (onSome p.1 p.2)) :
    IsOraclePPTOn (encProd ea eb) (encNetOut n) fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1)
        (match f p.2 with | some v => onSome p.1 v | none => pure (AuthGMWNetR.ack, st p.1)) := by
  have hPre : ComputableInPolyTime (fun z : (α × β) × Bool => (z.1.1, z.2))
      (encProd (encProd ea eb) encBool) (encProd ea encBool) := by realize_ppt
  have hNone : ComputableInPolyTime (fun p : α × β => (AuthGMWNetR.ack, st p.1))
      (encProd ea eb) (encNetOut n) := by realize_ppt
  option_match_to_elim
  exact (subIface n).isOraclePPTOn_lowerWith_optionCases encBool
    (o := fun p : α × β => f p.2) (by realize_ppt) (hsome.preprocess hPre)
    ((subIface n).isOraclePPTOn_lowerWith_pure (lim := fun p => lim p.1) hNone)

private theorem oppt_guardedAndCollect {n : ℕ} [NeZero n]
    {P : NetCtx n → Prop} [∀ x, Decidable (P x)] {g : NetCtx n → Bool}
    {qids : NetCtx n → ℕ → ℕ → List ℕ}
    {onOpen :
      NetCtx n → ℕ → ℕ → Bool → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (hp : ComputableInPolyTime (fun x => decide (P x)) (encNetCtx n) encBool)
    (hg : ComputableInPolyTime g (encNetCtx n) encBool)
    (hqids : ComputableInPolyTime (fun z : NetCtx n × ℕ × ℕ => qids z.1 z.2.1 z.2.2)
      (encProd (encNetCtx n) (encProd encNat encNat)) (encList encNat))
    (hon : IsOraclePPTOn (encProd (encProd (encNetCtx n) (encProd encNat encNat)) encBool)
      (encNetOut n) fun z =>
      ProbOracleComp.lowerWith (subIface n) z.1.1.param.replyBound
        (onOpen z.1.1 z.1.2.1 z.1.2.2 z.2)) :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (if P x then pure (AuthGMWNetR.ack, x.state)
         else if g x then
           match wireOpAsAnd ((x.state.party x.args.p1).wireCmdAt x.capVal x.args.w) with
           | some (w₁, w₂) => do
             match ← authGMWCollectPeerMultiOpen x.args.p1 (qids x w₁ w₂) with
             | some v => onOpen x w₁ w₂ v
             | none => pure (AuthGMWNetR.ack, x.state)
           | none => pure (AuthGMWNetR.ack, x.state)
         else pure (AuthGMWNetR.ack, x.state)) := by
  refine oppt_guardedAnd hp hg ?_
  refine (subIface n).isOraclePPTOn_lowerWith_bind (eb := encSilentOption encBool)
    (oppt_collectPeerMultiOpen (by realize_ppt) (by realize_ppt) hqids) ?_
  exact oppt_optAck (n := n) (ea := encProd (encNetCtx n) (encProd encNat encNat))
    (lim := fun z => z.1.param.replyBound) (st := fun z => z.1.state)
    (onSome := fun z v => onOpen z.1 z.2.1 z.2.2 v) (encSilentOption encBool) (by realize_ppt)
    .id' hon

private theorem oppt_foldPeersOptBool {n : ℕ} [NeZero n] {α : Type}
    {ea : α ↪ List Bool} {lim : α → ℕ} {st : α → HybridState n} {pi : α → Fin n}
    {step : (j : Fin n) → α → Option Bool → ProbOracleComp (AuthGMWSubSpec n) (Option Bool)}
    {onSome : α → Bool → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (hst : ComputableInPolyTime st ea (encHybridState n))
    (hpi : ComputableInPolyTime pi ea (encFinEnum (Fin n)))
    (hstep : ∀ j : Fin n, IsOraclePPTOn (encProd ea (encSilentOption encBool))
        (encSilentOption encBool) fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (step j p.1 p.2))
    (hsome : IsOraclePPTOn (encProd ea encBool) (encNetOut n) fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (onSome p.1 p.2)) :
    IsOraclePPTOn ea (encNetOut n) fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        ((List.finRange n).foldlM
          (fun acc j => if pi a ≠ j then step j a acc else pure acc) (some false) >>=
          fun acc => match acc with | some v => onSome a v | none => pure (.ack, st a)) := by
  exact oppt_foldPeers (encSilentOption encBool) hpi (.const (some false)) hstep
    (oppt_optAck (encSilentOption encBool) hst .id' hsome)

private theorem oppt_qPairMulShare {n : ℕ} [NeZero n] {α : Type}
    {ea : α ↪ List Bool} {lim : α → ℕ} {st : α → HybridState n}
    {qi qj : α → Fin n} {qx : α → HComMulInput}
    {onSome : α → Bool → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hst : ComputableInPolyTime st ea (encHybridState n))
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqj : ComputableInPolyTime qj ea (encFinEnum (Fin n)))
    (hqx : ComputableInPolyTime qx ea encHComMulInput)
    (hsome : IsOraclePPTOn (encProd ea encBool) (encNetOut n) fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (onSome p.1 p.2)) :
    IsOraclePPTOn ea (encNetOut n) fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (qPairOr (qi a) (qj a) (qx a) >>= fun rm =>
          match authGMWExtractMulShare rm with
          | some v => onSome a v
          | none => pure (AuthGMWNetR.ack, st a)) := by
  exact oppt_qPairOr hlim hqi hqj hqx
    (oppt_optAck (encSilentOption encHComMulOutput) hst (by realize_ppt) hsome)

private theorem oppt_gateOpen {n : ℕ} [NeZero n] {γ : Type} {ec : γ ↪ List Bool}
    (gp : NetCtx n → Fin n) (hgp : ComputableInPolyTime gp (encNetCtx n) (encFinEnum (Fin n)))
    {hs : NetCtx n → List ℕ → Bool → ProbOracleComp (AuthGMWSubSpec n) γ}
    {hn : NetCtx n → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hys : IsOraclePPTOn (encProd (encNetCtx n) (encProd (encList encNat) encBool)) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) p.1.param.replyBound (hs p.1 p.2.1 p.2.2))
    (hyn : IsOraclePPTOn (encNetCtx n) ec fun x =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound (hn x)) :
    IsOraclePPTOn (encNetCtx n) ec fun x =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (match mpGMWGateOpen x.param.secParam (gp x) x.args.w x.args.op with
          | some (ids, exp) => hs x ids exp
          | none => hn x) := by
  option_match_to_elim
  exact (subIface n).isOraclePPTOn_lowerWith_optionCases (encProd (encList encNat) encBool)
    (hs := fun x q => hs x q.1 q.2) (computable_ctx_gateOpen n hgp) hys hyn

private theorem oppt_wireOpCases {n : ℕ} [NeZero n] {γ : Type} {ec : γ ↪ List Bool}
    {fIn : NetCtx n → Fin n → ProbOracleComp (AuthGMWSubSpec n) γ}
    {fAnd : NetCtx n → ℕ → ℕ → ProbOracleComp (AuthGMWSubSpec n) γ}
    {fOther : NetCtx n → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hIn : IsOraclePPTOn (encProd (encNetCtx n) (encFinEnum (Fin n))) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) p.1.param.replyBound (fIn p.1 p.2))
    (hAnd : IsOraclePPTOn (encProd (encNetCtx n) (encProd encNat encNat)) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) p.1.param.replyBound (fAnd p.1 p.2.1 p.2.2))
    (hOther : IsOraclePPTOn (encNetCtx n) ec fun x =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound (fOther x)) :
    IsOraclePPTOn (encNetCtx n) ec fun x =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (match wireOpAsInput (some x.args.op) with
          | some owner => fIn x owner
          | none => match wireOpAsAnd (some x.args.op) with
            | some (w₁, w₂) => fAnd x w₁ w₂
            | none => fOther x) := by
  option_match_to_elim
  refine (subIface n).isOraclePPTOn_lowerWith_optionCases (encFinEnum (Fin n))
    (computable_ctx_opIn n) hIn ?_
  exact (subIface n).isOraclePPTOn_lowerWith_optionCases (encProd encNat encNat)
    (hs := fun x q => fAnd x q.1 q.2) (computable_ctx_opAnd n) hAnd hOther

private theorem oppt_netInitZero (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netInitZero x.param.corrupted x.args.p1 x.state) := by
  dsimp only [netInitZero, mpGMWPairZero]
  exact oppt_guardedNet (by realize_ppt) (by realize_ppt)
    (oppt_qPairAllPeers_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))

private theorem oppt_netStartWire (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netStartWire x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.args.op x.state) := by
  simp only [netStartWire, authGMWForPeers, qPair_eq_or, dite_eq_ite]
  refine oppt_guardedNet (P := fun x => x.args.p1 ∈ x.param.corrupted)
    (by realize_ppt) (by realize_ppt) (oppt_wireOpCases ?_ ?_ ?_)
  · exact (subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
        (oppt_qPairAllPeers_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
          ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
        (oppt_qPairOr_drop (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
          ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
  · exact oppt_qMH_drop (by realize_ppt) (by realize_ppt) (by realize_ppt) (oppt_forPeers_then
      (by realize_ppt) (fun j => oppt_qPairOr_drop2 (by realize_ppt) (by realize_ppt) (.const j)
        (by realize_ppt) (by realize_ppt) (oppt_qPairOr_drop2 (by realize_ppt) (by realize_ppt)
          (.const j) (by realize_ppt) (by realize_ppt)
          ((subIface n).isOraclePPTOn_lowerWith_pure (.const ()))))
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
  · exact oppt_commitShareBoth (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (oppt_gateOpen (fun x => x.args.p1) (by realize_ppt)
        (oppt_qMH_pure (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))

private theorem oppt_netFinishInput (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netFinishInput x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.state) := by
  simp only [netFinishInput, qPair_eq_or, dite_eq_ite]
  refine oppt_guardedInput (P := fun x => x.args.p1 ∈ x.param.corrupted) (by realize_ppt)
    (by realize_ppt) ((subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
      (oppt_foldPeersOptBool (by realize_ppt) (by realize_ppt)
        (fun j => oppt_qPairOr (by realize_ppt) (by realize_ppt) (.const j) (by realize_ppt)
          ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
        (oppt_commitShareBoth (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
          (by realize_ppt) ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))
      (oppt_qPairMulShare (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (oppt_commitShareBoth (by realize_ppt) (by realize_ppt) (by realize_ppt)
          (by realize_ppt) (by realize_ppt) (oppt_qPairOr_drop (by realize_ppt) (by realize_ppt)
            (by realize_ppt) (by realize_ppt)
            ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))))

private theorem oppt_netFinishAnd (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netFinishAnd x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.state) := by
  simp only [netFinishAnd, authGMWForPeers, qPair_eq_or, dite_eq_ite]
  refine oppt_guardedAndUnit (P := fun x => x.args.p1 ∈ x.param.corrupted)
    (by realize_ppt) (by realize_ppt) (oppt_foldPeers (encProd encBool (encFinFn n encBool))
      (by realize_ppt) (.const (true, fun _ => false))
      (fun j => oppt_qPairOr2 (by realize_ppt) (by realize_ppt) (.const j) (by realize_ppt)
        (by realize_ppt) ((subIface n).isOraclePPTOn_lowerWith_pure
          (computable_crossAccStep j (by realize_ppt) (by realize_ppt) (by realize_ppt))))
      ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
        (oppt_forPeers_then (by realize_ppt) (fun j =>
          oppt_qMH_drop (by realize_ppt) (by realize_ppt) (by realize_ppt) (oppt_qPairOr_drop2
            (by realize_ppt) (by realize_ppt) (.const j) (by realize_ppt) (by realize_ppt)
            ((subIface n).isOraclePPTOn_lowerWith_pure (.const ()))))
          (oppt_commitShareBoth (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
            (by realize_ppt) (oppt_qMH_pure (by realize_ppt) (by realize_ppt) (by realize_ppt)
              (by realize_ppt))))
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))

private theorem oppt_netSacStart (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSacStart x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.args.t x.state) := by
  simp only [netSacStart, authGMWForPeers, qPair_eq_or, dite_eq_ite]
  refine oppt_guardedAnd (by realize_ppt) (by realize_ppt) ?_
  refine (subIface n).isOraclePPTOn_lowerWith_sampleBool eval_unifBool
    (oppt_qMH_drop (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (oppt_forPeers_then (by realize_ppt) (fun j => ?_)
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))
  exact oppt_qPairOr_drop (by realize_ppt) (by realize_ppt) (.const j) (by realize_ppt)
    (oppt_qPairOr_drop2 (by realize_ppt) (by realize_ppt) (.const j) (by realize_ppt)
      (by realize_ppt) ((subIface n).isOraclePPTOn_lowerWith_pure (.const ())))

private theorem oppt_netSacFinishProd (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSacFinishProd x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.args.t x.state) := by
  simp only [netSacFinishProd, qPair_eq_or, dite_eq_ite]
  refine oppt_guardedAnd (by realize_ppt) (by realize_ppt) ?_
  exact oppt_foldPeersOptBool (by realize_ppt) (by realize_ppt)
    (fun j => oppt_qPairOr2 (by realize_ppt) (by realize_ppt) (.const j) (by realize_ppt)
      (by realize_ppt) ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
    (oppt_qMH_pure (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))

private theorem oppt_netSacCommitCoin (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSacCommitCoin x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.args.t x.state) := by
  dsimp only [netSacCommitCoin]
  refine oppt_guardedAndUnit (P := fun x => x.args.p1 ∈ x.param.corrupted)
    (by realize_ppt) (by realize_ppt) ?_
  refine oppt_foldPeers encBool (by realize_ppt) (.const true) (fun j => ?_) ?_
  · exact oppt_qMH (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (oppt_qMH (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (oppt_qMH (by realize_ppt) (by realize_ppt) (by realize_ppt)
          ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))
  · exact (subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_sampleBool eval_unifBool
        (oppt_qMH_pure (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)))
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_netSacOpenCoin (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSacOpenCoin x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.args.t x.state) := by
  dsimp only [netSacOpenCoin]
  refine oppt_guardedNet (by realize_ppt) (by realize_ppt) ?_
  refine oppt_foldPeers encBool (by realize_ppt) (.const true) (fun j => ?_) ?_
  swap
  · exact (subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      (oppt_qMH_pure (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
  exact oppt_qMH (by realize_ppt) (by realize_ppt) (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_netSacOpenD (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSacOpenD x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.args.t x.state) :=
  oppt_guardedAndCollect (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (oppt_qMH_pure (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))

private theorem oppt_netSacOpenV (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSacOpenV x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.args.t x.state) :=
  oppt_guardedAndCollect (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (oppt_qMH_pure (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))

private theorem oppt_netSacVerify (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSacVerify x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.args.t x.state) :=
  oppt_guardedAndCollect (by realize_ppt) (by realize_ppt) (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))

private theorem oppt_netSyncCommitMask (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSyncCommitMask x.param.secParam x.capVal x.param.corrupted x.args.sk x.state) := by
  simp only [netSyncCommitMask, qPair_eq_or, dite_eq_ite]
  exact (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_sampleBool eval_unifBool
        (oppt_qMH_drop (by realize_ppt) (by realize_ppt) (by realize_ppt)
          (oppt_qPairOr_drop (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
            ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))))
      oppt_ack)
    oppt_ack

private theorem oppt_netSyncChallenge (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSyncChallenge x.param.secParam x.capVal x.param.corrupted
          x.args.sk x.args.bit x.state) := by
  simp only [netSyncChallenge, qPair_eq_or, dite_eq_ite]
  exact (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
        (oppt_qMH (by realize_ppt) (by realize_ppt) (by realize_ppt)
          (oppt_qMH (by realize_ppt) (by realize_ppt) (by realize_ppt)
            (oppt_qPairOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
              (oppt_qPairOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
                ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
                  ((subIface n).isOraclePPTOn_lowerWith_sampleBool eval_unifBool
                    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
                  ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))))))
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_netSyncRespond (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSyncRespond x.param.secParam x.capVal x.param.corrupted
          x.args.sk x.args.bit x.state) := by
  simp only [netSyncRespond, qPair_eq_or, dite_eq_ite]
  option_match_to_elim
  refine (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine (subIface n).isOraclePPTOn_lowerWith_optionCases encBool (by realize_ppt) ?_
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
  exact (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      (oppt_qMH_drop (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (oppt_qPairOr_drop (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
          ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))

private theorem oppt_netSyncVerify (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSyncVerify x.param.secParam x.capVal x.param.corrupted x.args.sk x.state) := by
  simp only [netSyncVerify, qPair_eq_or, dite_eq_ite]
  option_match_to_elim
  refine (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ oppt_ack)
    oppt_ack
  refine (subIface n).isOraclePPTOn_lowerWith_optionCases2 encBool encBool
    (by realize_ppt) (by realize_ppt) ?_ oppt_ack
  exact oppt_qMH (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (oppt_qPairOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))

private theorem oppt_checkPeerWire (n : ℕ) [NeZero n] (i j : Fin n) (hne : i ≠ j) :
    IsOraclePPTOn (encNetCtx n) encBool fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (checkPeerWire x.param.secParam i j hne (x.state.party i) x.args.w x.args.op) := by
  have hi : ComputableInPolyTime (fun _ : NetCtx n => i) (encNetCtx n) (encFinEnum (Fin n)) :=
    .const i
  have hj : ComputableInPolyTime (fun _ : NetCtx n => j) (encNetCtx n) (encFinEnum (Fin n)) :=
    .const j
  dsimp only [checkPeerWire]
  exact (subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_pure (.const false)) <| oppt_wireOpCases
    (oppt_qMH (by realize_ppt) (.const i) (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
        (oppt_qPair_fixed hne (by realize_ppt) (by realize_ppt)
          ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      (oppt_qPair_fixed hne (by realize_ppt) (by realize_ppt)
        (oppt_qPair_fixed hne (by realize_ppt) (by realize_ppt)
          (oppt_qMH (by realize_ppt) (.const i) (by realize_ppt)
            ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))))
      ((subIface n).isOraclePPTOn_lowerWith_pure (.const false)))
    (oppt_gateOpen (fun _ => j) hj
      (oppt_qMH (by realize_ppt) (.const i) (by realize_ppt)
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
      ((subIface n).isOraclePPTOn_lowerWith_pure (.const false)))

private theorem oppt_partyCanFinalize (n : ℕ) [NeZero n] (i : Fin n) :
    IsOraclePPTOn (encNetCtx n) encBool fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (partyCanFinalize x.param.secParam x.capVal x.param.corrupted i
          (x.state.party i) x.args.w x.args.op) := by
  have hi : ComputableInPolyTime (fun _ : NetCtx n => i) (encNetCtx n) (encFinEnum (Fin n)) :=
    .const i
  dsimp only [partyCanFinalize]
  refine (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_pure (.const true))
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_foldlM_const (List.finRange n) (.const true)
        fun j _ => ?_)
      ((subIface n).isOraclePPTOn_lowerWith_pure (.const false)))
  by_cases h : i ≠ j
  · simp only [dite_eq_left h]
    exact (subIface n).isOraclePPTOn_lowerWith_bind
      ((oppt_checkPeerWire n i j h).preprocess (.fst _ _))
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
  · simp only [dite_eq_right h]
    exact (subIface n).isOraclePPTOn_lowerWith_pure (.snd _ _)

private theorem oppt_netFinalizeWire (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netFinalizeWire x.param.secParam x.capVal x.param.corrupted
          x.args.w x.args.op x.state) := by
  dsimp only [netFinalizeWire]
  exact (subIface n).isOraclePPTOn_lowerWith_bind (eb := encBool)
    ((subIface n).isOraclePPTOn_lowerWith_foldlM_const (List.finRange n) (.const true) fun i _ =>
      (subIface n).isOraclePPTOn_lowerWith_bind ((oppt_partyCanFinalize n i).preprocess (.fst _ _))
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_netStartOpen (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netStartOpen x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.args.p2 x.state) := by
  simp only [netStartOpen, authGMWForPeers, qPair_eq_or, dite_eq_ite]
  refine (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)) oppt_ack)
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_ ?_) oppt_ack)
  · refine oppt_forPeers_then (by realize_ppt) (fun j => ?_)
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
    have hj : ComputableInPolyTime (fun _ : NetCtx n => j) (encNetCtx n) (encFinEnum (Fin n)) :=
      .const j
    exact oppt_qPairOr_drop (by realize_ppt) (by realize_ppt) (.const j) (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_pure (.const ()))
  · exact oppt_qPairOr_drop (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_netSendOpen (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSendOpen x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.w x.args.p2 x.state) := by
  simp only [netSendOpen, qPair_eq_or, dite_eq_ite]
  refine (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_ oppt_ack
  refine oppt_guardedNet (by realize_ppt) (by realize_ppt) ?_
  refine oppt_qPairMulShare (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) ?_
  exact oppt_qPairOr_drop (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_netFinalizeOpen (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netFinalizeOpen x.param.secParam x.capVal x.param.corrupted
          x.args.w x.args.p2 x.state) := by
  simp only [netFinalizeOpen, qPair_eq_or, dite_eq_ite]
  refine oppt_guardedNet (by realize_ppt) (by realize_ppt) ?_
  exact oppt_foldPeersOptBool (by realize_ppt) (by realize_ppt)
    (fun j => oppt_qPairOr2 (by realize_ppt) (by realize_ppt) (.const j) (by realize_ppt)
      (by realize_ppt) ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))

/-! ### Tag/argument unpacking and `oppt_netHandleWord` -/

private def defaultOp (n : ℕ) [NeZero n] : AuthGMWWireOp n := .input 0
private def defaultSK (n : ℕ) [NeZero n] : AuthGMWSyncKey n := ⟨0, 0, .share, 0, 0⟩
private def sacTag (t : Fin 7) : Fin 20 := ⟨4 + t.val, by omega⟩

private def unpackWire (n : ℕ) [NeZero n] : AuthGMWNetQWirePayload n → Fin 20 × NetQArgs n :=
  let op0 := defaultOp n; let sk0 := defaultSK n
  Sum.elim (fun i => (0, ⟨i, 0, 0, 0, op0, sk0, false⟩)) <|
  Sum.elim (fun p => (1, ⟨p.1, 0, p.2.1, 0, p.2.2, sk0, false⟩)) <|
  Sum.elim (fun p => (2, ⟨p.1, 0, p.2, 0, op0, sk0, false⟩))
    (fun p => (3, ⟨p.1, 0, p.2, 0, op0, sk0, false⟩))

private def unpackSac (n : ℕ) [NeZero n] : AuthGMWNetQSacPayload n → Fin 20 × NetQArgs n :=
  fun p => (sacTag p.1, ⟨p.2.1, 0, p.2.2.1, p.2.2.2, defaultOp n, defaultSK n, false⟩)

private def unpackSync (n : ℕ) [NeZero n] : AuthGMWNetQSyncPayload n → Fin 20 × NetQArgs n :=
  let op0 := defaultOp n
  Sum.elim (fun sk => (11, ⟨0, 0, 0, 0, op0, sk, false⟩)) <|
  Sum.elim (fun p => (12, ⟨0, 0, 0, 0, op0, p.1, p.2⟩)) <|
  Sum.elim (fun p => (13, ⟨0, 0, 0, 0, op0, p.1, p.2⟩))
    (fun sk => (14, ⟨0, 0, 0, 0, op0, sk, false⟩))

private def unpackTail (n : ℕ) [NeZero n] : AuthGMWNetQTailPayload n → Fin 20 × NetQArgs n :=
  let op0 := defaultOp n; let sk0 := defaultSK n
  Sum.elim (fun p => (15, ⟨0, 0, p.1, 0, p.2, sk0, false⟩)) <|
  Sum.elim (fun p => (16, ⟨p.1, p.2.2, p.2.1, 0, op0, sk0, false⟩)) <|
  Sum.elim (fun p => (17, ⟨p.1, p.2.2, p.2.1, 0, op0, sk0, false⟩)) <|
  Sum.elim (fun p => (18, ⟨0, p.2, p.1, 0, op0, sk0, false⟩))
    (fun _ => (19, ⟨0, 0, 0, 0, op0, sk0, false⟩))

private def netQUnpackPayload (n : ℕ) [NeZero n] :
    AuthGMWNetQPayload n → Fin 20 × NetQArgs n :=
  Sum.elim (unpackWire n)
    (Sum.elim (unpackSac n) (Sum.elim (unpackSync n) (unpackTail n)))

private def netQUnpack (n : ℕ) [NeZero n] (q : AuthGMWNetQ n) : Fin 20 × NetQArgs n :=
  netQUnpackPayload n (authGMWNetQEquiv n q)

private theorem computable_netQUnpack (n : ℕ) [NeZero n] :
    ComputableInPolyTime (netQUnpack n) (encAuthGMWNetQ n)
      (encProd (encFinEnum (Fin 20)) (encNetQArgs n)) := by
  have hTag : ComputableInPolyTime sacTag (encFinEnum (Fin 7)) (encFinEnum (Fin 20)) :=
    .of_finite _
  have hPay : ComputableInPolyTime (netQUnpackPayload n) (encAuthGMWNetQPayload n)
      (encProd (encFinEnum (Fin 20)) (encNetQArgs n)) := by
    unfold netQUnpackPayload unpackWire unpackSac unpackSync unpackTail defaultOp defaultSK
    repeat' (first | refine ComputableInPolyTime.sumElim ?_ ?_ | realize_ppt)
  have hTo : ComputableInPolyTime (authGMWNetQEquiv n) (encAuthGMWNetQ n)
      (encAuthGMWNetQPayload n) := ComputableInPolyTime.of_eq fun _ => rfl
  exact (hPay.comp hTo).of_enc_eq fun q => by cases q <;> rfl

private def netBranch (n : ℕ) (tag : Fin 20) (x : NetCtx n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n) :=
  let κ := x.param.secParam; let c := x.capVal; let C := x.param.corrupted; let a := x.args
  match tag.val with
  | 0 => netInitZero C a.p1 x.state
  | 1 => netStartWire κ c C a.p1 a.w a.op x.state
  | 2 => netFinishInput κ c C a.p1 a.w x.state
  | 3 => netFinishAnd κ c C a.p1 a.w x.state
  | 4 => netSacStart κ c C a.p1 a.w a.t x.state
  | 5 => netSacFinishProd κ c C a.p1 a.w a.t x.state
  | 6 => netSacCommitCoin κ c C a.p1 a.w a.t x.state
  | 7 => netSacOpenCoin κ c C a.p1 a.w a.t x.state
  | 8 => netSacOpenD κ c C a.p1 a.w a.t x.state
  | 9 => netSacOpenV κ c C a.p1 a.w a.t x.state
  | 10 => netSacVerify κ c C a.p1 a.w a.t x.state
  | 11 => netSyncCommitMask κ c C a.sk x.state
  | 12 => netSyncChallenge κ c C a.sk a.bit x.state
  | 13 => netSyncRespond κ c C a.sk a.bit x.state
  | 14 => netSyncVerify κ c C a.sk x.state
  | 15 => netFinalizeWire κ c C a.w a.op x.state
  | 16 => netStartOpen κ c C a.p1 a.w a.p2 x.state
  | 17 => netSendOpen κ c C a.p1 a.w a.p2 x.state
  | 18 => netFinalizeOpen κ c C a.w a.p2 x.state
  | _ => pure (.ack, x.state.setAbortAll C)

/-- `netHandleWord` is uniform strict oracle PPT over `subIface n` for every fixed `n ≥ 1` whenever
`cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem oppt_netHandleWord (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam n) (encHybridState n)) (authGMWNetPort n).query)
      (encProd (authGMWNetPort n).reply (encHybridState n))
      fun x : (PPTParam n × HybridState n) × AuthGMWNetQ n =>
        let (p, st) := x.1
        ProbOracleComp.lowerWith (subIface n) p.replyBound
          (netHandleWord p.secParam (cap p.secParam) p.corrupted x.2 st) := by
  have hdisp : IsOraclePPTOn (encProd (encFinEnum (Fin 20)) (encNetCtx n)) (encNetOut n)
      fun z : Fin 20 × NetCtx n =>
        ProbOracleComp.lowerWith (subIface n) z.2.param.replyBound (netBranch n z.1 z.2) := by
    have htag (tag : Fin 20) : IsOraclePPTOn (encNetCtx n) (encNetOut n) fun z : NetCtx n =>
        ProbOracleComp.lowerWith (subIface n) z.param.replyBound (netBranch n tag z) := by
      fin_cases tag
      · exact oppt_netInitZero n
      · exact oppt_netStartWire n
      · exact oppt_netFinishInput n
      · exact oppt_netFinishAnd n
      · exact oppt_netSacStart n
      · exact oppt_netSacFinishProd n
      · exact oppt_netSacCommitCoin n
      · exact oppt_netSacOpenCoin n
      · exact oppt_netSacOpenD n
      · exact oppt_netSacOpenV n
      · exact oppt_netSacVerify n
      · exact oppt_netSyncCommitMask n
      · exact oppt_netSyncChallenge n
      · exact oppt_netSyncRespond n
      · exact oppt_netSyncVerify n
      · exact oppt_netFinalizeWire n
      · exact oppt_netStartOpen n
      · exact oppt_netSendOpen n
      · exact oppt_netFinalizeOpen n
      · exact (subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)
    exact IsOraclePPTOn.finite_cases (.fst _ _)
      (branch := fun tag z =>
        ProbOracleComp.lowerWith (subIface n) z.2.param.replyBound (netBranch n tag z.2))
      fun tag => (htag tag).preprocess (.snd _ _)
  have hunp := computable_netQUnpack n
  have hprep : ComputableInPolyTime
      (fun x : (PPTParam n × HybridState n) × AuthGMWNetQ n =>
        ((netQUnpack n x.2).1, ⟨x.1.1, cap x.1.1.secParam, x.1.2, (netQUnpack n x.2).2⟩))
      (encProd (encProd (encPPTParam n) (encHybridState n)) (encAuthGMWNetQ n))
      (encProd (encFinEnum (Fin 20)) (encNetCtx n)) := by realize_ppt
  refine (hdisp.preprocess hprep).congr fun ⟨⟨p, st⟩, q⟩ _ _ _ => ?_
  cases q <;> rfl

/-! ### Checked boundary and parameter-closure witnesses -/

/- `oppt_netHandleWord` boundary witnesses for `n = 1` (`cap = 0`, `pairCount 1 = 0`),
`n = 2` (`cap = 4`), and `n = 3` (`cap = id`). -/
private example :
    (IsOraclePPTOn
      (encProd (encProd (encPPTParam 1) (encHybridState 1)) (authGMWNetPort 1).query)
      (encProd (authGMWNetPort 1).reply (encHybridState 1))
      fun x : (PPTParam 1 × HybridState 1) × AuthGMWNetQ 1 =>
        let (p, st) := x.1
        ProbOracleComp.lowerWith (subIface 1) p.replyBound
          (netHandleWord p.secParam 0 p.corrupted x.2 st)) ∧
    (IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) (encHybridState 2)) (authGMWNetPort 2).query)
      (encProd (authGMWNetPort 2).reply (encHybridState 2))
      fun x : (PPTParam 2 × HybridState 2) × AuthGMWNetQ 2 =>
        let (p, st) := x.1
        ProbOracleComp.lowerWith (subIface 2) p.replyBound
          (netHandleWord p.secParam 4 p.corrupted x.2 st)) ∧
    (IsOraclePPTOn
      (encProd (encProd (encPPTParam 3) (encHybridState 3)) (authGMWNetPort 3).query)
      (encProd (authGMWNetPort 3).reply (encHybridState 3))
      fun x : (PPTParam 3 × HybridState 3) × AuthGMWNetQ 3 =>
        let (p, st) := x.1
        ProbOracleComp.lowerWith (subIface 3) p.replyBound
          (netHandleWord p.secParam p.secParam p.corrupted x.2 st)) :=
  ⟨oppt_netHandleWord 1 (.const 0),
    oppt_netHandleWord 2 (.const 4),
    oppt_netHandleWord 3 ComputableInPolyTime.unary_to_binary⟩

end

end Cslib.Crypto.Protocols.UC.AuthGMWWordState

end
