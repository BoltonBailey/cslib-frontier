/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Mathlib.Data.List.Fold

/-!
# Functional programs with polynomial-time certificates

Adapted from `CslibTests/ComputationalCryptoPrograms.lean` on the cslib `crypto` branch.
Programs use ordinary functional code; loop contracts mention values and encoded sizes.
-/

namespace CslibFrontierTests.PolyTimeTactic

open Turing.MultiTapeTM

-- Finite-domain lookup works with arbitrary fixed encodings and an infinite output type.
example {X Y : Type} [Finite X] (f : X → Y)
    (input : X ↪ List Bool) (output : Y ↪ List Bool) :
    ComputableInPolyTime f input output := by
  polytime

example (f : Bool → ℕ) : ComputableInPolyTime f encBool encUnary := by
  polytime

-- Fixed finite products also support lookup without a specialized callback certificate.
example (f : Fin 7 × Bool → ℕ) :
    ComputableInPolyTime f (encProd (encFinEnum (Fin 7)) encBool) encUnary := by
  polytime

-- A finite output alone does not certify an arbitrary function on an infinite input type.
example (_f : ℕ → Bool) : True := by
  fail_if_success
    have : ComputableInPolyTime _f encUnary encBool := by polytime
  trivial

example : ComputableInPolyTime
    (fun p : ℕ × List ℕ => (List.range p.1).flatMap fun i => p.2.map fun j => i + j)
    (encProd encUnary (encList encUnary)) (encList encUnary) := by
  polytime

example (f g : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits)
    (hg : ComputableInPolyTime g encBits encBits) :
    ComputableInPolyTime (fun word => g (f word) ++ word) encBits encBits := by
  fail_if_success (clear hg; polytime)
  polytime

-- Projecting from an arbitrary representation still requires its conversion certificate.
example (encode : List Bool ↪ List Bool)
    (h : ComputableInPolyTime (fun word => word) encode encBits) :
    ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
      (encProd encode encUnary) encBits := by
  fail_if_success (clear h; fun_prop)
  fail_if_success (clear h; polytime)
  polytime

example (encode : List Bool ↪ List Bool)
    (h : ComputableInPolyTime (fun word => word) encode encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
      (encProd encUnary encode) encBits := by
  fail_if_success (clear h; fun_prop)
  fail_if_success (clear h; polytime)
  polytime

example : ComputableInPolyTime
    (fun word : List Bool => word.foldl (fun reversed bit => bit :: reversed) [])
    encBits encBits := by
  polytime

example : ComputableInPolyTime (fun word : List Bool => word.tail.headD false)
    encBits encBool := by
  polytime

example (step : List Bool → Bool → List Bool) (growth : ℕ)
    (hstep : ComputableInPolyTime (fun pair : List Bool × Bool => step pair.1 pair.2)
      (encProd encBits encBool) encBits)
    (hgrowth : ∀ word bit, (step word bit).length ≤ word.length + growth) :
    ComputableInPolyTime (fun word : List Bool => word.foldl step word)
      encBits encBits := by
  fail_if_success (clear hstep; polytime)
  fail_if_success (clear hgrowth; polytime)
  polytime

-- No rule can replace a missing certificate or a missing state-growth argument.
example (_f : List Bool → List Bool) : True := by
  fail_if_success
    have : ComputableInPolyTime _f encBits encBits := by polytime
  fail_if_success
    have : ComputableInPolyTime
        (fun word : List Bool => word.foldl (fun current _ => current ++ current) [true])
        encBits encBits := by polytime
  fail_if_success
    have : ComputableInPolyTime (fun n : ℕ => 2 ^ n) encUnary encUnary := by polytime
  trivial

-- A supplied algorithm may take nested tuples assembled from captured data.
example (algorithm : (List Bool × ℕ) × List Bool → List Bool)
    (halgorithm : ComputableInPolyTime algorithm
      (encProd (encProd encBits encUnary) encBits) encBits) :
    ComputableInPolyTime
      (fun word : List Bool => algorithm ((word.reverse, word.length), word ++ word))
      encBits encBits := by
  polytime

-- A curried routine's sole remaining composition premise keeps its preparation name.
example (algorithm : ℕ → ℕ → List Bool → Bool)
    (h : ComputableInPolyTime
      (fun input : (ℕ × ℕ) × List Bool => algorithm input.1.1 input.1.2 input.2)
      (encProd (encProd encUnary encUnary) encBits) encBool) :
    ComputableInPolyTime (fun input : ℕ × List Bool =>
      algorithm input.1 input.2.length (input.2 ++ input.2))
      (encProd encUnary encBits) encBool := by
  fail_if_success (clear h; polytime)
  polytime

-- A locally supplied routine may have several certificates with different encodings.
example (f : ℕ → Bool)
    (_hfUnary : ComputableInPolyTime f encUnary encBool)
    (hfBinary : ComputableInPolyTime f encNat encBool) :
    ComputableInPolyTime (fun p : ℕ × Bool => f p.1)
      (encProd encNat encBool) encBool := by
  polytime

-- A complete expression's certificate need not supply certificates for its individual parts.
example (f g : List Bool → List Bool)
    (h : ComputableInPolyTime (fun word => f word ++ g word) encBits encBits) :
    ComputableInPolyTime (fun word => f word.reverse ++ g word.reverse)
      encBits encBits := by
  fail_if_success (clear h; polytime)
  polytime

example (f g : List Bool → List Bool)
    (h : ComputableInPolyTime (fun word => (f word, g word))
      encBits (encProd encBits encBits)) :
    ComputableInPolyTime (fun p : Bool × List Bool => let word := p.2; (f word, g word))
      (encProd encBool encBits) (encProd encBits encBits) := by polytime

example (f : List Bool → Bool) (g : List Bool → List Bool)
    (h : ComputableInPolyTime (fun word => f word :: g word) encBits encBits) :
    ComputableInPolyTime (fun word => f word.reverse :: g word.reverse)
      encBits encBits := by polytime

-- The same reuse works for whole loops without deriving a second step-growth contract.
example (step : List Bool → Bool → List Bool)
    (h : ComputableInPolyTime (fun word => word.foldl step []) encBits encBits) :
    ComputableInPolyTime (fun p : Bool × List Bool => p.2.foldl step [])
      (encProd encBool encBits) encBits := by polytime

example (step : List Bool → List Bool)
    (h : ComputableInPolyTime (fun word => step^[word.length] word) encBits encBits) :
    ComputableInPolyTime (fun p : Bool × List Bool => step^[p.2.length] p.2)
      (encProd encBool encBits) encBits := by polytime

-- Decomposition remains available when a whole certificate needs unavailable preprocessing.
example (f g : List Bool → List Bool) (other : List Bool ↪ List Bool)
    (_hwhole : ComputableInPolyTime (fun word => f word ++ g word) other encBits)
    (hf : ComputableInPolyTime f encBits encBits)
    (hg : ComputableInPolyTime g encBits encBits) :
    ComputableInPolyTime (fun word => f word.reverse ++ g word.reverse)
      encBits encBits := by polytime

-- The step's fixed additive growth is inferred from the constructor.
example : ComputableInPolyTime
    (fun n : ℕ => (fun word : List Bool => false :: word)^[n] []) encUnary encBits := by
  polytime

private def reverseCopy (word : List Bool) : List Bool := word.reverse ++ word

@[fun_prop, program_certificate]
private theorem reverseCopy_polytime : ComputableInPolyTime reverseCopy encBits encBits := by
  unfold reverseCopy
  polytime

open Lean Mathlib.Meta.FunProp in
private meta def checkFunctionRule (name : Name) (priority : Nat := eval_prio default) :
    MetaM Unit := do
  let .function thm ← getTheoremFromConst name
    | throwError "expected a function certificate"
  let entries ← getTheoremsForFunction thm.funOrigin.name thm.funPropName
  let entries := entries.filter (·.thmOrigin.name == name)
  unless entries.size == 1 && entries[0]!.priority == priority do
    throwError "expected one registration of {name} with priority {priority}"

-- The annotation reuses imported and same-file fun_prop entries without duplicating them.
run_meta
  checkFunctionRule ``reverseCopy_polytime
  checkFunctionRule ``ComputableInPolyTime.mapToBitsWithInput
  checkFunctionRule ``ComputableInPolyTime.bitsFoldlWithInput
  checkFunctionRule ``ComputableInPolyTime.bitsStrictMajorityWithInput

-- A different certificate for the same function keeps its own registration and priority.
private theorem reverseCopy_prioritized : ComputableInPolyTime reverseCopy encBits encBits :=
  reverseCopy_polytime

run_meta Mathlib.Meta.FunProp.addTheorem ``reverseCopy_prioritized .global 1234
attribute [program_certificate] reverseCopy_prioritized
run_meta
  checkFunctionRule ``reverseCopy_polytime
  checkFunctionRule ``reverseCopy_prioritized 1234

-- Local evidence cannot suppress a registration that must survive the section.
private theorem reverseCopy_local : ComputableInPolyTime reverseCopy encBits encBits :=
  reverseCopy_polytime

section
attribute [local fun_prop] reverseCopy_local
attribute [program_certificate] reverseCopy_local
end

run_meta checkFunctionRule ``reverseCopy_local

-- The same applies to an active scoped attribute after leaving that scope.
private theorem reverseCopy_scoped : ComputableInPolyTime reverseCopy encBits encBits :=
  reverseCopy_polytime

namespace Scoped
attribute [scoped fun_prop] reverseCopy_scoped
end Scoped

section
open scoped Scoped
attribute [program_certificate] reverseCopy_scoped
end

run_meta checkFunctionRule ``reverseCopy_scoped

-- Constant functions use fun_prop's separate lambda-theorem index.
@[fun_prop, program_certificate]
private theorem constantFalse_polytime :
    ComputableInPolyTime (fun _ : List Bool => false) encBits encBool := .const false

run_meta
  let .lam thm ← Mathlib.Meta.FunProp.getTheoremFromConst ``constantFalse_polytime
    | throwError "expected a constant-function certificate"
  let entries ← Mathlib.Meta.FunProp.getLambdaTheorems thm.funPropName thm.thmArgs.type
  unless (entries.filter (·.thmName == ``constantFalse_polytime)).size == 1 do
    throwError "expected one constant-function registration"

attribute [irreducible] reverseCopy

-- Registered routine certificates remain usable when the implementation is not unfolded.
example : ComputableInPolyTime reverseCopy encBits encBits := by polytime

example : ComputableInPolyTime (fun p : Bool × List Bool => reverseCopy p.2)
    (encProd encBool encBits) encBits := by polytime

example : ComputableInPolyTime (fun word => reverseCopy (reverseCopy word))
    encBits encBits := by polytime

private def appendFixed (n : ℕ) (word : List Bool) : List Bool :=
  List.replicate n false ++ word

@[program_certificate]
private theorem appendFixed_zero (n : ℕ) (h : n = 0) :
    ComputableInPolyTime (appendFixed n) encBits encBits := by
  subst n
  fun_prop [appendFixed]

@[program_certificate]
private theorem appendFixed_polytime (n : ℕ) :
    ComputableInPolyTime (appendFixed n) encBits encBits := by
  fun_prop [appendFixed]

attribute [irreducible] appendFixed

-- An inapplicable side condition must not hide a later, unconditional certificate.
example : ComputableInPolyTime (appendFixed 1) encBits encBits := by polytime

-- A captured parameter and a value invariant prove efficiency and the computed result together.
example : ComputableInPolyTime
      (fun n : ℕ => (fun total => total + n)^[n] 0) encUnary encUnary ∧
    ∀ n : ℕ, (fun total => total + n)^[n] 0 = n * n := by
  apply ComputableInPolyTime.iterateWith_spec (par := id)
    (count := id) (init := fun _ => 0) (step := fun n total => total + n)
    (invariant := fun n i total => total = i * n) (size := fun n => n * n)
  · polytime
  · polytime
  · polytime
  · polytime
  · simp
  · intro n i total _ htotal
    simp [htotal, Nat.add_mul]
  · exact ComputableInPolyTime.polyBounded (by polytime)
  · intro n i total hi htotal
    simpa [htotal] using Nat.mul_le_mul_right n hi

-- Prefix invariants certify both a fold's size and its postcondition.
example : ComputableInPolyTime
      (fun word : List Bool => word.foldl (fun reversed bit => bit :: reversed) [])
      encBits encBits ∧
    ∀ word : List Bool, word.foldl (fun reversed bit => bit :: reversed) [] = word.reverse := by
  apply ComputableInPolyTime.foldl_spec (encA := encBool) (encL := encBits)
    (invariant := fun _ consumed state => state = consumed.reverse) (size := List.length)
  · polytime
  · polytime
  · polytime
  · simp
  · intro word consumed state bit _ hstate
    simp [hstate]
  · exact ComputableInPolyTime.polyBounded (by polytime)
  · intro word consumed state hprefix hstate
    simpa [hstate] using hprefix.length_le

-- Optional lookup works at computed unary indices with both raw and framed bit encodings.
example : ComputableInPolyTime (fun p : List Bool × ℕ => p.1[p.2]?)
    (encProd encBits encUnary) (encSilentOption encBool) := by fun_prop

example : ComputableInPolyTime (fun p : List Bool × ℕ => p.1[p.2]?)
    (encProd (encList encBool) encUnary) (encSilentOption encBool) := by fun_prop

-- The same functional operation applies to non-bit element encodings.
example : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1[p.2]?)
    (encProd (encList encUnary) encUnary) (encSilentOption encUnary) := by fun_prop

-- Equivalent lookup spellings compose with a default without exposing the option encoding.
example : ComputableInPolyTime (fun p : List Bool × ℕ => (p.1[p.2]?).getD false)
    (encProd encBits encUnary) encBool := by fun_prop

example : ComputableInPolyTime (fun p : List Bool × ℕ => (p.1[p.2]?).getD false)
    (encProd encBits encUnary) encBool := by polytime

example : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false)
    (encProd encBits encUnary) encBool := by polytime

-- Abstract list encodings retain the same default-lookup interface after tactic normalization.
example {α : Type} (encA : α ↪ List Bool) (encL : List α ↪ List Bool)
    [ListEncoding encA encL] [SizedListEncoding encA encL] (fallback : α) :
    ComputableInPolyTime (fun p : List α × ℕ => p.1.getD p.2 fallback)
      (encProd encL encUnary) encA := by polytime

-- Optional operations require no inhabitant of the element type, even with a custom encoding.
example {α : Type} (encA : α ↪ List Bool) (encL : List α ↪ List Bool)
    [ListEncoding encA encL] [SizedListEncoding encA encL] :
    ComputableInPolyTime (fun p : List α × ℕ => p.1[p.2]?)
      (encProd encL encUnary) (encSilentOption encA) := by fun_prop

example {α : Type} (encA : α ↪ List Bool) (encL : List α ↪ List Bool)
    [ListEncoding encA encL] :
    ComputableInPolyTime (List.head? (α := α)) encL (encSilentOption encA) := by fun_prop

-- Empty element types still have the empty list as a computational input.
example : ComputableInPolyTime (List.head? (α := Fin 0))
    (encList (encFinEnum (Fin 0))) (encSilentOption (encFinEnum (Fin 0))) := by fun_prop

-- Nested range/map, Boolean folds and majority share the computation calculus.
example (call : List Bool → ℕ → ℕ → Bool)
    (hcall : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ => call p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ =>
      Cslib.BitString.listStrictMajority ((List.range p.1.2).map fun i =>
        ((List.range p.2).map (call p.1.1 i)).foldl Bool.xor false))
      (encProd (encProd encBits encUnary) encUnary) encBool := by
  polytime

-- The input representation and the runtime dimensions are arbitrary certified data.
example {α : Type} (input : α ↪ List Bool) (N C : α → ℕ)
    (call : α → ℕ → ℕ → Bool)
    (hN : ComputableInPolyTime N input encUnary)
    (hC : ComputableInPolyTime C input encUnary)
    (hcall : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => call p.1.1 p.1.2 p.2)
      (encProd (encProd input encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun a =>
      Cslib.BitString.listStrictMajority ((List.range (N a)).map fun i =>
        ((List.range (C a)).map (call a i)).foldl Bool.xor false)) input encBool := by
  polytime

-- Uncurried List.map spelling supplies the same computation without definition unfolding.
example {α : Type} (input : α ↪ List Bool) (N C : α → ℕ)
    (call : α → ℕ → ℕ → Bool)
    (hN : ComputableInPolyTime N input encUnary)
    (hC : ComputableInPolyTime C input encUnary)
    (hcall : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => call p.1.1 p.1.2 p.2)
      (encProd (encProd input encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun a => Cslib.BitString.listStrictMajority
      (List.map (fun i => List.foldl Bool.xor false
        (List.map (fun j => call a i j) (List.range (C a)))) (List.range (N a))))
      input encBool := by
  polytime

-- Infinite runtime inputs still require the joint callback certificate.
example (_call : List Bool → ℕ → ℕ → Bool) : True := by
  fail_if_success
    have : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ =>
      Cslib.BitString.listStrictMajority ((List.range p.1.2).map fun i =>
        ((List.range p.2).map (_call p.1.1 i)).foldl Bool.xor false))
      (encProd (encProd encBits encUnary) encUnary) encBool := by polytime
  trivial

-- A callback certificate does not make an arbitrary runtime loop count computable.
example (_C : List Bool → ℕ) (call : List Bool → ℕ → ℕ → Bool)
    (_hcall : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ => call p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encUnary) encUnary) encBool) : True := by
  fail_if_success
    have : ComputableInPolyTime (fun p : List Bool × ℕ =>
      Cslib.BitString.listStrictMajority ((List.range p.2).map fun i =>
        ((List.range (_C p.1)).map (call p.1 i)).foldl Bool.xor false))
      (encProd encBits encUnary) encBool := by polytime
  trivial

-- The legacy right-fold spelling uses the existing exact fold/reverse identity.
example {α : Type} (input : α ↪ List Bool) (N C : α → ℕ)
    (call : α → ℕ → ℕ → Bool)
    (hN : ComputableInPolyTime N input encUnary)
    (hC : ComputableInPolyTime C input encUnary)
    (hcall : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => call p.1.1 p.1.2 p.2)
      (encProd (encProd input encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun a =>
      Cslib.BitString.listStrictMajority ((List.range (N a)).map fun i =>
        ((List.range (C a)).map (call a i)).foldr Bool.xor false)) input encBool := by
  let : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
  let : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
  simp only [← List.foldl_eq_foldr (f := Bool.xor)]
  polytime

-- Every parameter below is runtime data, including L, C and the source word.
example {α : Type} (input : α ↪ List Bool) (L N C : α → ℕ)
    (source : α → List Bool) (call : ℕ → ℕ → List Bool → ℕ → ℕ → Bool)
    (hL : ComputableInPolyTime L input encUnary)
    (hN : ComputableInPolyTime N input encUnary)
    (hC : ComputableInPolyTime C input encUnary)
    (hsource : ComputableInPolyTime source input encBits)
    (hcall : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ =>
        call p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd encUnary encUnary) encBits) encUnary) encUnary)
      encBool) :
    ComputableInPolyTime (fun a =>
      Cslib.BitString.listStrictMajority ((List.range (N a)).map fun i =>
        ((List.range (C a)).map (call (L a) (C a) (source a) i)).foldl Bool.xor false))
      input encBool := by
  have prepared : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => call (L p.1.1) (C p.1.1) (source p.1.1) p.1.2 p.2)
      (encProd (encProd input encUnary) encUnary) encBool := by
    exact hcall.comp (g := fun p : (α × ℕ) × ℕ =>
      ((((L p.1.1, C p.1.1), source p.1.1), p.1.2), p.2)) (by fun_prop)
  polytime

-- Membership and its negation, written as on paper, need no rewriting into Boolean operations.
example : ComputableInPolyTime (fun l : List ℕ => decide (3 ∈ l)) (encList encNat) encBool := by
  polytime

example : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.filter fun x => x ∉ p.2)
    (encProd (encList encNat) (encList encNat)) (encList encNat) := by
  polytime

-- The complement of an edge list on its vertices, as a reduction map writes it.
example : ComputableInPolyTime
    (fun G : List ℕ × List (ℕ × ℕ) => G.1.flatMap fun u =>
      (G.1.filter fun v => decide (u ≠ v ∧ (u, v) ∉ G.2 ∧ (v, u) ∉ G.2)).map fun v => (u, v))
    (encProd (encList encNat) (encList (encProd encNat encNat)))
    (encList (encProd encNat encNat)) := by
  polytime

-- Binary list length is reached from `CslibFrontier.Tactic.PolyTime`.
example : ComputableInPolyTime (fun l : List ℕ => l.length)
    (encList encNat) encNat := by
  polytime

example : ComputableInPolyTime (fun l : List ℕ => l.length)
    (encList encNat) encNat := by
  fun_prop

example : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.length)
    (encProd (encList encNat) encNat) encNat := by
  fun_prop

private structure AbbrevWrapper (tag : Bool) where
  op : ℕ → ℕ

private abbrev abbrevWrapper (tag : Bool) : AbbrevWrapper tag := ⟨fun n => n⟩

private def abbrevWrapperEnc (_tag : Bool) : ℕ ↪ List Bool := encNat

private abbrev abbrevEnc (tag : Bool) : ℕ ↪ List Bool := abbrevWrapperEnc tag

@[fun_prop, program_certificate]
private theorem abbrevWrapper_polytime (tag : Bool) :
    ComputableInPolyTime (abbrevWrapper tag).op (abbrevWrapperEnc tag) encNat := by
  dsimp [abbrevWrapper, abbrevWrapperEnc]
  polytime

-- Efficiency goals keep reducible `abbrev` and projection wrappers intact until certificates and
-- `fun_prop` try, while fallback `simp_all` still handles efficiency goals needing simplification.
example (tag : Bool) :
    ComputableInPolyTime (fun n : ℕ => (abbrevWrapper tag).op n)
      (abbrevWrapperEnc tag) encNat ∧
    ComputableInPolyTime (fun n : ℕ => (abbrevWrapper tag).op n)
      (abbrevEnc tag) encNat ∧
    ComputableInPolyTime (fun n : ℕ => if True then n else 0) encNat encNat := by
  exact ⟨by polytime, by polytime, by polytime⟩

set_option maxHeartbeats 20000 in
-- Tight heartbeat bound: mismatched primitive encodings (`encProd` vs `encFinEnum`) and
-- uncertified `decide` conditions fail quickly without unfolding `encFinEnum`.
example (f : ℕ → Fin 16 × Fin 16)
    (_hf : ComputableInPolyTime f encUnary (encProd (encFinEnum (Fin 16)) (encFinEnum (Fin 16))))
    (p : ℕ → Prop) [DecidablePred p] : True := by
  fail_if_success
    have : ComputableInPolyTime f encUnary (encFinEnum (Fin 16 × Fin 16)) := by polytime
  fail_if_success
    have : ComputableInPolyTime (fun n => decide (p n)) encUnary encBool := by polytime
  trivial

private def encFin16PairDirect : (Fin 16 × Fin 16) ↪ List Bool :=
  ⟨fun p => List.replicate (FinEnum.equiv p).val true, fun _ _ h =>
    FinEnum.equiv.injective (Fin.ext (by simpa using congrArg List.length h))⟩

set_option maxHeartbeats 20000 in
-- `collectGoalEncodings` also walks local `let` values, so a custom primitive encoding
-- referenced only inside a local `let` body (`Unit → _`) stays irreducible under `withEncodingGuard`.
example (f : ℕ → Fin 16 × Fin 16)
    (_hf : ComputableInPolyTime f encUnary (encProd (encFinEnum (Fin 16)) (encFinEnum (Fin 16)))) :
    True := by
  let encWrap : Unit → (Fin 16 × Fin 16) ↪ List Bool := fun _ => encFin16PairDirect
  fail_if_success
    have : ComputableInPolyTime f encUnary (encWrap ()) := by polytime
  trivial

-- Keeping `Decidable.decide` unfoldable lets `instBEqProd` unify with `instBEqOfDecidableEq`
-- when applying `[DecidableEq α]` certificates such as `ComputableInPolyTime.idxOfWithInput`.
example :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × (ℕ × Bool) => p.1.idxOf p.2)
      (encProd (encList (encProd encUnary encBool)) (encProd encUnary encBool)) encUnary := by
  polytime

-- The pre-Aesop fast path still prefers an applicable local implication over global rules,
-- keeping the local hypothesis referenced.
example (P : Prop) (hp : P)
    (h : P → ComputableInPolyTime (fun x : List Bool => x) encBits encBits) :
    ComputableInPolyTime (fun x : List Bool => x) encBits encBits := by
  polytime

-- `polytime` focuses strictly on the main goal and leaves sibling goals untouched.
set_option linter.style.multiGoal false in
example : ComputableInPolyTime (fun x : List Bool => x) encBits encBits ∧ True := by
  constructor
  polytime
  trivial

set_option linter.style.multiGoal false in
example :
    ComputableInPolyTime (fun x : List Bool => x) encBits encBits ∧
    ComputableInPolyTime (fun x : List Bool => x) encBits encBits := by
  constructor
  polytime
  polytime

section

private def uncompAppL (_ : List Bool) : List Bool := []
private def uncompAppR (_ : List Bool) : List Bool := []

@[local fun_prop]
private theorem uncompApp_polytime :
    ComputableInPolyTime (fun x => uncompAppL x ++ uncompAppR x) encBits encBits := by
  change ComputableInPolyTime (fun _ => [] ++ []) encBits encBits
  polytime

attribute [irreducible] uncompAppL uncompAppR

-- Constructor peeling in the pre-Aesop fast path must not suppress Aesop's un-peeled root
-- `fun_prop` alternative when a competing local certificate defers `polytimeConstructFast`.
example (_hcomp : ComputableInPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2)
    (encProd encBits (encList encBool)) encBits) :
    ComputableInPolyTime (fun x => uncompAppL x ++ uncompAppR x) encBits encBits := by
  polytime

end

section

private def dualEncStep (_n : ℕ) : ℕ := 0

@[local fun_prop]
private theorem dualEncStep_binary :
    ComputableInPolyTime dualEncStep encNat encNat := ComputableInPolyTime.const 0

private theorem dualEncStep_unary :
    ComputableInPolyTime dualEncStep encNat encUnary := ComputableInPolyTime.const 0

attribute [irreducible] dualEncStep

private theorem consumeUnaryPair {encV : ℕ ↪ List Bool} {f : ℕ × List Bool → ℕ}
    (_hf : ComputableInPolyTime f (encProd encNat encBits) encV)
    (_huse : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.1.2.getD p.2 false)
      (encProd (encProd encNat encBits) encV) encBool) (_henc : encV = encUnary) : True := trivial

-- Goals with an unassigned encoding metavariable fall back to Aesop so a local routine certificate
-- still takes priority over global `fun_prop` rules.
example : True := by
  have hlocal := dualEncStep_unary
  exact consumeUnaryPair (f := fun p => dualEncStep p.1) (by polytime) (by polytime) (by
    guard_target =ₛ encUnary = encUnary
    rfl)

private def consumeFinIndex {m : ℕ}
    (_h : ∀ _ : Fin m, ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary) :
    Fin m → Unit := fun _ => ()

-- Goals whose local context contains an unassigned metavariable (`Fin ?m`) fall back to Aesop so
-- Aesop's dropped-metavariable handling resolves `?m` from the enclosing context.
example (m : ℕ) : Fin m → Unit := by
  have h := consumeFinIndex (fun _ => by polytime)
  exact h

-- Option eliminators, maps, defaults, `List.find?`, `List.isEmpty` guards, and unary `getElem?` on
-- both framed lists (`encList`) and raw bit strings (`encBits`) compose with local certificates,
-- `Option.isSome`, and conditional branches directly inside `polytime`.
example (p : List Bool × ℕ → Bool)
    (hp : ComputableInPolyTime p (encProd encBits encUnary) encBool)
    (f : ℕ → ℕ) (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime
      (fun x : (List Bool × List ℕ) × ℕ =>
        if x.1.2.isEmpty then 0
        else
          ((x.1.2.find? fun n => p (x.1.1, n)).map fun n => f n).elim
            (if (x.1.1[x.2]?).getD false then (x.1.2[x.2]?).getD 0 else 1)
            (fun n => if (x.1.2[n]?).isSome then f n else n))
      (encProd (encProd encBits (encList encUnary)) encUnary) encUnary := by
  polytime

-- Wave 2: `List.headD` and `List.all` guards survive `polytimeNormSimp`, guarded `unary_to_binary`
-- coerces unary subterms into `encNat`, and `map`/`flatMap`/`countP`/`&&`/`*`/`=` compose inside
-- Aesop goals without manual wrapper plumbing.
example (f : ℕ → ℕ) (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime
      (fun l : List ℕ =>
        if l.all (fun n => decide (f n = l.headD 0)) then
          l.flatMap fun n => (List.range n).map fun k => 2 * (f k)
        else
          [l.countP fun n => decide (f n = l.headD 0) && decide (n = 0)])
      (encList encUnary) (encList encNat) := by
  polytime

-- Regression: unary `*` dispatch stays unambiguous in `fun_prop` and `polytime` (the
-- `PCP/Encoded/Iteration` pattern), `decide (g a = f a)` with a unary subterm closes via
-- `polytimeCombinator` (`decide_eq'`) + `polytimeUnaryToBinary`, and non-equality `decide`
-- predicates (such as list membership) remain untouched.
example (n m : ℕ → ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (fun x => 2 * (n x * m x) + 1) encUnary encUnary := by
  fun_prop

example (n m : ℕ → ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (fun x => 2 * (n x * m x) + 1) encUnary encUnary := by
  polytime

example (f g : ℕ → ℕ)
    (hf : ComputableInPolyTime f encUnary encUnary)
    (hg : ComputableInPolyTime g encUnary encNat) :
    ComputableInPolyTime (fun a => decide (g a = f a) && decide (a = 0)) encUnary encBool := by
  fail_if_success fun_prop (config := { maxTransitionDepth := 0 })
  polytime

example :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × List ℕ => decide (p.1.2 ∈ p.2))
      (encProd (encProd (encList (encList encUnary)) encUnary) (encList encUnary)) encBool := by
  polytime

-- Regression: erasing `List.headD_eq_head?_getD` keeps `(List.filter ...).headD 0` on
-- `List.filter`, so when the callback requires Aesop (failing `fun_prop`), `listHeadDWithInput`
-- delegates to `filterWithInput` in `program_certificate hlist`.
example (pred : ℕ × ℕ → Bool)
    (hpred : ComputableInPolyTime pred (encProd encNat encUnary) encBool)
    (f g : ℕ → ℕ)
    (hf : ComputableInPolyTime f encUnary encUnary)
    (hg : ComputableInPolyTime g encUnary encNat)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encNat encUnary) :
    ComputableInPolyTime
      (fun B => ((List.range (bound B)).filter
        (fun m => pred (B, m) && decide (g m = f m))).headD 0)
      encNat encUnary := by
  fail_if_success fun_prop (config := { maxTransitionDepth := 0 })
  polytime

-- Regression: upstream constants such as `BEq.beq`, `Decidable.decide`, and `List.idxOf` stay
-- unfoldable inside `certifiedProgramConstants`, so `List.idxOf` on a product type still unifies
-- `instBEqProd` with `instBEqOfDecidableEq` alongside `==` and `decide (...)`.
example :
    ComputableInPolyTime
      (fun p : List (ℕ × Bool) × (ℕ × Bool) =>
        if p.2 == (0, false) || decide (p.2.1 = 0) then p.1.idxOf p.2 else p.1.length)
      (encProd (encList (encProd encUnary encBool)) (encProd encUnary encBool)) encUnary := by
  polytime

example {α : Type} (enc : α ↪ List Bool) (e : ℕ) :
    ComputableInPolyTime (fun a => 2 * (2 * ((enc a).length + 1)) ^ e) enc encUnary := by
  polytime

private structure Cfg where
  val : ℕ

-- Regression: constant functions projecting from a conditional stay eligible for
-- `ComputableInPolyTime.const` directly without being rejected by `isUncertifiedProjOfCondOrCtor`.
example (b : Bool) (c₁ c₂ : Cfg) :
    ComputableInPolyTime (fun _ : ℕ => (if b then c₁ else c₂).val) encUnary encUnary := by
  polytime

-- Regression: local hypotheses using `Function.comp` or a non-reducible encoding alias unfolded
-- only in the goal still match under `polytime`.
private def encNatListAlias : List ℕ ↪ List Bool := encList encUnary

example (f : ℕ → ℕ) (g : ℕ → ℕ)
    (hcomp : ComputableInPolyTime (f ∘ g) encUnary encUnary) :
    ComputableInPolyTime (fun a => f (g a) :: [a]) encUnary (encList encUnary) := by
  polytime

example (f : ℕ → List ℕ) (hf : ComputableInPolyTime f encUnary encNatListAlias) :
    ComputableInPolyTime (fun a => 0 :: f a) encUnary encNatListAlias := by
  polytime [encNatListAlias]

-- Regression: a parametric definition whose `@[fun_prop]` certificate only matches one
-- specialization still closes on another definitionally equal specialization via retry without
-- program folding.
private def paramShift (_flag : Bool) (n : ℕ) : ℕ := n + 1

section

@[local fun_prop]
private theorem paramShift_true : ComputableInPolyTime (paramShift true) encUnary encUnary := by
  unfold paramShift; fun_prop

example : ComputableInPolyTime (paramShift false) encUnary encUnary := by
  polytime

end

-- Negative tests: `polytimeUnaryToBinary` terminates cleanly on uncertified binary functions and
-- does not speculatively bind an unassigned output encoding metavariable to `encNat`.
example (_opaqueFn : ℕ → ℕ) : True := by
  fail_if_success
    have : ComputableInPolyTime _opaqueFn encNat encNat := by polytime
  trivial

example : True := by
  fail_if_success
    have : ∃ encOut : ℕ ↪ List Bool,
        ComputableInPolyTime (fun n : ℕ => n) encUnary encOut := by
      refine ⟨?encOut, ?hcomp⟩
      case hcomp => polytime
  trivial

end

end CslibFrontierTests.PolyTimeTactic
