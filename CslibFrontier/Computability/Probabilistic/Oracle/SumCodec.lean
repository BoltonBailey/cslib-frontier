/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Two-Channel `Sum.elim` Oracle Codecs and Bounded-Growth Stateful Simulation

This module extends `CslibFrontier.Computability.Probabilistic.Oracle.Codec` with disjoint-sum
two-channel oracle codecs (`sumElimCodec`, `sumElimDecodeReply`, `sumElimStateHandler`) and
bounded-growth `IsOraclePPTOn` / `IsPPTOn` stateful simulation theorems for `Unit ⊕ Unit`
two-channel word interfaces.

## Main definitions

* `Cslib.Probability.sumElimCodec`: combine two single-channel codecs over a `Sum.elim` oracle
  specification.
* `Cslib.Probability.sumElimDecodeReply`: combine two reply decoders over `Sum.elim`.
* `Cslib.Probability.sumElimStateHandler`: combine two stateful handlers over `Sum.elim`.
* `Cslib.Probability.encStatefulQuery`: framed tuple encoding of a stateful oracle call
  `(caller, query, state)`.

## Main results

* `Cslib.Probability.polyBounded_wordGrowth_of_decode`: transfers a decoded-query polynomial
  state-growth bound to word-level queries.
* `Cslib.Probability.isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth`,
  `Cslib.Probability.isPPTOn_run_sumElimCodec_of_bounded_growth`: bounded-growth stateful
  simulation certificates for two-channel `sumElimCodec` programs.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Two-channel `OracleCodec` combining two single-channel codecs over a `Sum.elim` oracle
specification. -/
@[expose] def sumElimCodec {Op₁ Op₂ Q₁ R₁ Q₂ R₂ : Type}
    (c₁ : OracleCodec Op₁ Q₁ fun _ => R₁) (c₂ : OracleCodec Op₂ Q₂ fun _ => R₂) :
    OracleCodec (Op₁ ⊕ Op₂) (Q₁ ⊕ Q₂) (Sum.elim (fun _ => R₁) (fun _ => R₂)) where
  encodeQuery
    | Sum.inl q => (Sum.inl (c₁.encodeQuery q).1, (c₁.encodeQuery q).2)
    | Sum.inr q => (Sum.inr (c₂.encodeQuery q).1, (c₂.encodeQuery q).2)
  decodeQuery
    | (Sum.inl op, bits) => (c₁.decodeQuery (op, bits)).map Sum.inl
    | (Sum.inr op, bits) => (c₂.decodeQuery (op, bits)).map Sum.inr
  decodeQuery_eq_some_iff := by
    rintro ⟨op, bits⟩ q
    cases op <;> cases q <;>
      simp [Option.map_eq_some_iff, c₁.decodeQuery_eq_some_iff, c₂.decodeQuery_eq_some_iff,
        Prod.ext_iff]
  encodeReply
    | Sum.inl q => c₁.encodeReply q
    | Sum.inr q => c₂.encodeReply q

/-- Combine two reply decoders along a disjoint sum of query types (`Sum.elim` reply family). -/
@[expose] def sumElimDecodeReply {Q₁ Q₂ R₁ R₂ : Type}
    (dec₁ : Q₁ → List Bool → R₁) (dec₂ : Q₂ → List Bool → R₂) :
    (q : Q₁ ⊕ Q₂) → List Bool → Sum.elim (fun _ : Q₁ => R₁) (fun _ : Q₂ => R₂) q
  | Sum.inl q, bits => dec₁ q bits
  | Sum.inr q, bits => dec₂ q bits

/-- Combine two stateful oracle handlers along a disjoint sum of query types. -/
@[expose] def sumElimStateHandler {Q₁ R₁ Q₂ R₂ State : Type} {m : Type → Type}
    (h₁ : Q₁ → StateT State m R₁) (h₂ : Q₂ → StateT State m R₂) :
    (q : Q₁ ⊕ Q₂) → StateT State m (Sum.elim (fun _ : Q₁ => R₁) (fun _ : Q₂ => R₂) q)
  | Sum.inl q => h₁ q
  | Sum.inr q => h₂ q

/-- Framed tuple encoding of a stateful oracle call `(caller, query, state)`. -/
abbrev encStatefulQuery {Caller Q State : Type} (encCaller : Caller ↪ List Bool)
    (encQ : Q ↪ List Bool) (encState : State ↪ List Bool) :
    Caller × Q × State ↪ List Bool :=
  encProd encCaller (encProd encQ encState)

/-- Transfers a decoded-query polynomial state-growth bound to word-level oracle queries. -/
theorem polyBounded_wordGrowth_of_decode {Caller Op Q : Type}
    {encCaller : Caller ↪ List Bool} {encOp : Op ↪ List Bool} {encQ : Q ↪ List Bool}
    {decodeQuery : Op × List Bool → Option Q}
    (hDec : ComputableInPolyTime decodeQuery (encProd encOp encBits) (encSilentOption encQ))
    {growth : Caller → Q → ℕ}
    (hGrowth : PolyBounded (fun p : Caller × Q => (encProd encCaller encQ p).length)
      fun p => growth p.1 p.2)
    (op : Op) :
    PolyBounded (fun p : Caller × List Bool => (encProd encCaller encBits p).length)
      (fun p => match decodeQuery (op, p.2) with | some q => growth p.1 q | none => 0) := by
  obtain ⟨c₁, d₁, h₁⟩ := hGrowth.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hDec.polyBounded_length.exists_le
  let opLen := (encOp op).length
  let upper (p : Caller × List Bool) : ℕ :=
    c₁ * (2 * (encCaller p.1).length + 1 +
      c₂ * (2 * opLen + 1 + p.2.length + 1) ^ d₂ + 1) ^ d₁
  have hUpper : PolyBounded (fun p : Caller × List Bool => (encProd encCaller encBits p).length)
      upper := by
    dsimp only [upper]
    growth_poly
  obtain ⟨bound, hb, hle⟩ := hUpper
  refine ⟨bound, hb, fun ⟨a, w⟩ => le_trans ?_ (hle (a, w))⟩
  dsimp only
  cases hd : decodeQuery (op, w) with
  | none => exact Nat.zero_le _
  | some q =>
    have hqLen : (encQ q).length ≤ c₂ * (2 * opLen + 1 + w.length + 1) ^ d₂ := by
      have hraw := h₂ (op, w)
      rw [hd] at hraw
      refine le_trans ?_ (hraw.trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left ?_ d₂)))
      · enc_len
      · dsimp only [opLen]
        enc_len
    refine (h₁ (a, q)).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left ?_ d₁))
    have hpair : (encProd encCaller encQ (a, q)).length =
        2 * (encCaller a).length + 1 + (encQ q).length := by
      enc_len
    dsimp only
    omega

private theorem isOraclePPTOn_sumElimCodec_state
    {External Q₁ R₁ Q₂ R₂ Caller State : Type} [DecidableEq External]
    {encCaller : Caller ↪ List Bool}
    {encQ₁ : Q₁ ↪ List Bool} {encR₁ : R₁ ↪ List Bool}
    {encQ₂ : Q₂ ↪ List Bool} {encR₂ : R₂ ↪ List Bool}
    {encState : State ↪ List Bool}
    (c₁ : OracleCodec Unit Q₁ fun _ => R₁) (defaultQ₁ : Q₁)
    (c₂ : OracleCodec Unit Q₂ fun _ => R₂) (defaultQ₂ : Q₂)
    (hDec₁ : ComputableInPolyTime c₁.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₁))
    (hEncR₁ : ComputableInPolyTime (fun p : Q₁ × R₁ => c₁.encodeReply p.1 p.2)
      (encProd encQ₁ encR₁) encBits)
    (hDec₂ : ComputableInPolyTime c₂.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₂))
    (hEncR₂ : ComputableInPolyTime (fun p : Q₂ × R₂ => c₂.encodeReply p.1 p.2)
      (encProd encQ₂ encR₂) encBits)
    {typed₁ : Caller → Q₁ → StateT State (FunctionOracleComp External) R₁}
    {typed₂ : Caller → Q₂ → StateT State (FunctionOracleComp External) R₂}
    (htyped₁ : IsOraclePPTOn (encStatefulQuery encCaller encQ₁ encState) (encProd encR₁ encState)
      fun ((caller, q, st) : Caller × Q₁ × State) => typed₁ caller q st)
    (htyped₂ : IsOraclePPTOn (encStatefulQuery encCaller encQ₂ encState) (encProd encR₂ encState)
      fun ((caller, q, st) : Caller × Q₂ × State) => typed₂ caller q st) :
    IsOraclePPTOn (encHandlerCall encCaller (encFinEnum (Unit ⊕ Unit)) encState)
      (encProd encBits encState)
      (fun ⟨caller, req, st⟩ =>
        (sumElimCodec c₁ c₂).functionOracle
          (sumElimStateHandler (typed₁ caller) (typed₂ caller)) req st) := by
  have : Finite External := htyped₁.finite_operations
  let encH := encHandlerCall encCaller (encFinEnum (Unit ⊕ Unit)) encState
  have h1 := IsOraclePPTOn.functionOracle_state c₁ defaultQ₁ hDec₁ hEncR₁ htyped₁
  have h2 := IsOraclePPTOn.functionOracle_state c₂ defaultQ₂ hDec₂ hEncR₂ htyped₂
  have hTest : ComputableInPolyTime
      (fun x : Caller × ((Unit ⊕ Unit) × List Bool) × State => x.2.1.1.isLeft) encH encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Unit ⊕ Unit)) (encOut := encBool)
      Sum.isLeft).comp (by realize_ppt [encH, encHandlerCall])
  have hPrep : ComputableInPolyTime
      (fun x : Caller × ((Unit ⊕ Unit) × List Bool) × State => (x.1, ((), x.2.1.2), x.2.2))
      encH (encHandlerCall encCaller (encFinEnum Unit) encState) := by
    realize_ppt [encH, encHandlerCall]
  refine (IsOraclePPTOn.cond hTest (h1.preprocess hPrep) (h2.preprocess hPrep)).of_eq
    fun ⟨caller, ⟨op, w⟩, st⟩ => ?_
  cases op with
  | inl u =>
    cases u
    simp only [Sum.isLeft_inl, ↓reduceIte, OracleCodec.functionOracle, sumElimCodec]
    cases c₁.decodeQuery ((), w) <;> rfl
  | inr u =>
    cases u
    simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, OracleCodec.functionOracle,
      sumElimCodec]
    cases c₂.decodeQuery ((), w) <;> rfl

private theorem sumElimCodec_functionOracle_inl {Op₁ Op₂ Q₁ R₁ Q₂ R₂ State : Type}
    {m : Type → Type} [Monad m]
    (c₁ : OracleCodec Op₁ Q₁ fun _ => R₁) (c₂ : OracleCodec Op₂ Q₂ fun _ => R₂)
    (h₁ : Q₁ → StateT State m R₁) (h₂ : Q₂ → StateT State m R₂) (op : Op₁) (w : List Bool) :
    (sumElimCodec c₁ c₂).functionOracle (sumElimStateHandler h₁ h₂) (Sum.inl op, w) =
      c₁.functionOracle h₁ (op, w) := by
  simp only [OracleCodec.functionOracle, sumElimCodec]
  cases c₁.decodeQuery (op, w) <;> rfl

private theorem sumElimCodec_functionOracle_inr {Op₁ Op₂ Q₁ R₁ Q₂ R₂ State : Type}
    {m : Type → Type} [Monad m]
    (c₁ : OracleCodec Op₁ Q₁ fun _ => R₁) (c₂ : OracleCodec Op₂ Q₂ fun _ => R₂)
    (h₁ : Q₁ → StateT State m R₁) (h₂ : Q₂ → StateT State m R₂) (op : Op₂) (w : List Bool) :
    (sumElimCodec c₁ c₂).functionOracle (sumElimStateHandler h₁ h₂) (Sum.inr op, w) =
      c₂.functionOracle h₂ (op, w) := by
  simp only [OracleCodec.functionOracle, sumElimCodec]
  cases c₂.decodeQuery (op, w) <;> rfl

private theorem state_length_le_of_functionOracle_support
    {External Q R State : Type} {encState : State ↪ List Bool}
    (c : OracleCodec Unit Q fun _ => R)
    (typed : Q → StateT State (FunctionOracleComp External) R)
    (growth : Q → ℕ)
    (hpreserve : ∀ q state, ∀ result ∈ OracleComp.support (typed q state),
      (encState result.2).length ≤ (encState state).length + growth q)
    (w : List Bool) (state : State) (result : List Bool × State)
    (hresult : result ∈ OracleComp.support (c.functionOracle typed ((), w) state)) :
    (encState result.2).length ≤ (encState state).length +
      match c.decodeQuery ((), w) with | some q => growth q | none => 0 := by
  simp only [OracleCodec.functionOracle] at hresult
  cases hd : c.decodeQuery ((), w) with
  | none =>
    simp only [hd] at hresult
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
    exact Nat.le_add_right _ _
  | some q =>
    simp only [hd] at hresult
    change result ∈ OracleComp.support ((c.encodeReply q <$> typed q).run state) at hresult
    rw [StateT.run_map] at hresult
    obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact hpreserve q state raw hraw

/-- Running a two-channel `sumElimCodec`-encoded oracle program against bounded-growth stateful
`IsOraclePPTOn` handlers preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth
    {External Q₁ R₁ Q₂ R₂ α β Caller State : Type} [DecidableEq External]
    {source : α ↪ List Bool} {encCaller : Caller ↪ List Bool} {output : β ↪ List Bool}
    {encQ₁ : Q₁ ↪ List Bool} {encR₁ : R₁ ↪ List Bool}
    {encQ₂ : Q₂ ↪ List Bool} {encR₂ : R₂ ↪ List Bool}
    {encState : State ↪ List Bool}
    (c₁ : OracleCodec Unit Q₁ fun _ => R₁) (defaultQ₁ : Q₁)
    (c₂ : OracleCodec Unit Q₂ fun _ => R₂) (defaultQ₂ : Q₂)
    (hDec₁ : ComputableInPolyTime c₁.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₁))
    (hEncR₁ : ComputableInPolyTime (fun p : Q₁ × R₁ => c₁.encodeReply p.1 p.2)
      (encProd encQ₁ encR₁) encBits)
    (hDec₂ : ComputableInPolyTime c₂.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₂))
    (hEncR₂ : ComputableInPolyTime (fun p : Q₂ × R₂ => c₂.encodeReply p.1 p.2)
      (encProd encQ₂ encR₂) encBits)
    {program : α → FunctionOracleComp (Unit ⊕ Unit) β}
    {typed₁ : Caller → Q₁ → StateT State (FunctionOracleComp External) R₁}
    {typed₂ : Caller → Q₂ → StateT State (FunctionOracleComp External) R₂}
    {prepare : Caller → α} {initial : Caller → State}
    {growth₁ : Caller → Q₁ → ℕ} {growth₂ : Caller → Q₂ → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare encCaller source)
    (htyped₁ : IsOraclePPTOn (encStatefulQuery encCaller encQ₁ encState) (encProd encR₁ encState)
      fun ((caller, q, st) : Caller × Q₁ × State) => typed₁ caller q st)
    (htyped₂ : IsOraclePPTOn (encStatefulQuery encCaller encQ₂ encState) (encProd encR₂ encState)
      fun ((caller, q, st) : Caller × Q₂ × State) => typed₂ caller q st)
    (hinitial : ComputableInPolyTime initial encCaller encState)
    (hgrowth₁ : PolyBounded (fun p : Caller × Q₁ => (encProd encCaller encQ₁ p).length)
      fun p => growth₁ p.1 p.2)
    (hgrowth₂ : PolyBounded (fun p : Caller × Q₂ => (encProd encCaller encQ₂ p).length)
      fun p => growth₂ p.1 p.2)
    (hpreserve₁ : ∀ a q state, ∀ result ∈ OracleComp.support (typed₁ a q state),
      (encState result.2).length ≤ (encState state).length + growth₁ a q)
    (hpreserve₂ : ∀ a q state, ∀ result ∈ OracleComp.support (typed₂ a q state),
      (encState result.2).length ≤ (encState state).length + growth₂ a q) :
    IsOraclePPTOn encCaller (encProd output encState) (fun a =>
      (ProbOracleComp.simulateState
        ((sumElimCodec c₁ c₂).functionOracle
          (sumElimStateHandler (typed₁ a) (typed₂ a)))
        (program (prepare a))).run (initial a)) := by
  have hHandler := isOraclePPTOn_sumElimCodec_state c₁ defaultQ₁ c₂ defaultQ₂
    hDec₁ hEncR₁ hDec₂ hEncR₂ htyped₁ htyped₂
  have hWG₁ := polyBounded_wordGrowth_of_decode (encCaller := encCaller) hDec₁ hgrowth₁ ()
  have hWG₂ := polyBounded_wordGrowth_of_decode (encCaller := encCaller) hDec₂ hgrowth₂ ()
  obtain ⟨b, hb, hble⟩ := hWG₁.add hWG₂
  refine hprogram.run_interpret_preprocess_open_of_bounded_growth
    (operationEncoding := encFinEnum (Unit ⊕ Unit))
    (growth := fun a w =>
      (match c₁.decodeQuery ((), w) with | some q => growth₁ a q | none => 0) +
      (match c₂.decodeQuery ((), w) with | some q => growth₂ a q | none => 0))
    hprepare hHandler hinitial (fun _ _ => True) (fun _ => trivial)
    ⟨b, hb, fun ⟨a, w⟩ => hble (a, w)⟩
    fun a ⟨op, w⟩ state _ result hresult => ?_
  cases op with
  | inl u =>
    cases u
    rw [sumElimCodec_functionOracle_inl] at hresult
    have hle := state_length_le_of_functionOracle_support (encState := encState) c₁ (typed₁ a)
      (growth₁ a) (hpreserve₁ a) w state result hresult
    dsimp only
    exact ⟨trivial, by omega⟩
  | inr u =>
    cases u
    rw [sumElimCodec_functionOracle_inr] at hresult
    have hle := state_length_le_of_functionOracle_support (encState := encState) c₂ (typed₂ a)
      (growth₂ a) (hpreserve₂ a) w state result hresult
    dsimp only
    exact ⟨trivial, by omega⟩

private theorem functionOracle_sample_eq {Q R State : Type}
    (c : OracleCodec Unit Q fun _ => R) (typed : Q → StateT State ProbComp R)
    (w : List Bool) (st : State) :
    let lifted : Q → StateT State (FunctionOracleComp Empty) R :=
      fun q s => ProbOracleComp.sample (typed q s)
    (c.functionOracle lifted ((), w)).run st =
      ProbOracleComp.sample ((c.functionOracle typed ((), w)).run st) := by
  intro lifted
  simp only [OracleCodec.functionOracle]
  cases c.decodeQuery ((), w) with
  | none => rfl
  | some q =>
    simp only [StateT.run_map, ProbOracleComp.sample_map, lifted]
    rfl

/-- Running a two-channel `sumElimCodec`-encoded oracle program against bounded-growth stateful
`IsPPTOn` handlers yields an `IsPPTOn` closed sampler. -/
theorem isPPTOn_run_sumElimCodec_of_bounded_growth
    {Q₁ R₁ Q₂ R₂ α β Caller State : Type}
    {source : α ↪ List Bool} {encCaller : Caller ↪ List Bool} {output : β ↪ List Bool}
    {encQ₁ : Q₁ ↪ List Bool} {encR₁ : R₁ ↪ List Bool}
    {encQ₂ : Q₂ ↪ List Bool} {encR₂ : R₂ ↪ List Bool}
    {encState : State ↪ List Bool}
    (c₁ : OracleCodec Unit Q₁ fun _ => R₁) (defaultQ₁ : Q₁)
    (c₂ : OracleCodec Unit Q₂ fun _ => R₂) (defaultQ₂ : Q₂)
    (hDec₁ : ComputableInPolyTime c₁.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₁))
    (hEncR₁ : ComputableInPolyTime (fun p : Q₁ × R₁ => c₁.encodeReply p.1 p.2)
      (encProd encQ₁ encR₁) encBits)
    (hDec₂ : ComputableInPolyTime c₂.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₂))
    (hEncR₂ : ComputableInPolyTime (fun p : Q₂ × R₂ => c₂.encodeReply p.1 p.2)
      (encProd encQ₂ encR₂) encBits)
    {program : α → FunctionOracleComp (Unit ⊕ Unit) β}
    {typed₁ : Caller → Q₁ → StateT State ProbComp R₁}
    {typed₂ : Caller → Q₂ → StateT State ProbComp R₂}
    {prepare : Caller → α} {initial : Caller → State}
    {growth₁ : Caller → Q₁ → ℕ} {growth₂ : Caller → Q₂ → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare encCaller source)
    (htyped₁ : IsPPTOn (encStatefulQuery encCaller encQ₁ encState) (encProd encR₁ encState)
      fun ((caller, q, st) : Caller × Q₁ × State) => typed₁ caller q st)
    (htyped₂ : IsPPTOn (encStatefulQuery encCaller encQ₂ encState) (encProd encR₂ encState)
      fun ((caller, q, st) : Caller × Q₂ × State) => typed₂ caller q st)
    (hinitial : ComputableInPolyTime initial encCaller encState)
    (hgrowth₁ : PolyBounded (fun p : Caller × Q₁ => (encProd encCaller encQ₁ p).length)
      fun p => growth₁ p.1 p.2)
    (hgrowth₂ : PolyBounded (fun p : Caller × Q₂ => (encProd encCaller encQ₂ p).length)
      fun p => growth₂ p.1 p.2)
    (hpreserve₁ : ∀ a q state, ∀ result ∈ (ProbComp.eval (typed₁ a q state)).support,
      (encState result.2).length ≤ (encState state).length + growth₁ a q)
    (hpreserve₂ : ∀ a q state, ∀ result ∈ (ProbComp.eval (typed₂ a q state)).support,
      (encState result.2).length ≤ (encState state).length + growth₂ a q) :
    IsPPTOn encCaller (encProd output encState) (fun a =>
      ((program (prepare a)).runState
        ((sumElimCodec c₁ c₂).functionOracle
          (sumElimStateHandler (typed₁ a) (typed₂ a)))).run (initial a)) := by
  let lifted₁ (a : Caller) (q : Q₁) : StateT State (FunctionOracleComp Empty) R₁ :=
    fun st => ProbOracleComp.sample (typed₁ a q st)
  let lifted₂ (a : Caller) (q : Q₂) : StateT State (FunctionOracleComp Empty) R₂ :=
    fun st => ProbOracleComp.sample (typed₂ a q st)
  have hOpen := isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth (External := Empty)
    c₁ defaultQ₁ c₂ defaultQ₂ hDec₁ hEncR₁ hDec₂ hEncR₂ hprogram hprepare
    (typed₁ := lifted₁) (typed₂ := lifted₂)
    htyped₁.isOraclePPTOn htyped₂.isOraclePPTOn hinitial hgrowth₁ hgrowth₂
    (fun a q state result hresult =>
      hpreserve₁ a q state result ((ProbOracleComp.support_sample _).subset hresult))
    (fun a q state result hresult =>
      hpreserve₂ a q state result ((ProbOracleComp.support_sample _).subset hresult))
  refine (hOpen.congr fun a _ _ _ => ?_).isPPTOn
  dsimp only [ProbOracleComp.simulateState, ProbOracleComp.runState]
  rw [ProbOracleComp.sample_run_interpret]
  congr 4
  funext ⟨op, w⟩ st
  cases op with
  | inl u =>
    cases u
    rw [sumElimCodec_functionOracle_inl, sumElimCodec_functionOracle_inl]
    exact functionOracle_sample_eq c₁ (typed₁ a) w st
  | inr u =>
    cases u
    rw [sumElimCodec_functionOracle_inr, sumElimCodec_functionOracle_inr]
    exact functionOracle_sample_eq c₂ (typed₂ a) w st

end Cslib.Probability
