/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Crypto.Protocols.UC.PortCodec

/-!
# Tests for `CslibFrontier.Tactic.RealizePPT`

Exercises syntax-directed `realize_ppt` certificate lowering: product-match flattening, `Option`
match elimination, `bitsToList` zip, bottom-up finite-domain subterm factoring, `encoding_comp`,
`Decoder.decode`, unary and binary arithmetic (`+`, `-`, `*`, `/`, `%`), `decide` comparisons,
bitstring vs framed-list lowering (`++`, `::`, `replicate`, `tail`, `getD`, `drop`, `flatMap`,
`any`, `count`, `filter`, `find?`, `reverse`, `range`), `IsPPTOn` with `BitString.sampleList` and
`cond`/`ite`, `IsOraclePPT` with capped `List.take` queries and `cond`/`ite` branches, `let`
sharing, and `[hints]` unfolding with unused-hint rejection.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Tactic.RealizePPT

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM

/-- Product match flattening, `Option` match elimination, `bitsToList` zip, and bottom-up finite
subterm factoring in one `realize_ppt` call. -/
example :
    ComputableInPolyTime
      (fun x : List Bool × Option (Bool × List Bool) =>
        match x.2 with
        | none => none
        | some (b, ws) =>
          if (x.1.zip ws).all (fun (c, d) => (c ^^ d) == b) then some b else none)
      (encProd encBits (encSilentOption (encProd encBool encBits))) (encSilentOption encBool) := by
  realize_ppt

/-- `encoding_comp` coercion into `encBits`, `Decoder.decode`, binary `<`, and
`ComputableInPolyTime.decide_and`. -/
example (D : Decoder (encProd encNat encBits)) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool =>
        let (k, w) := D.decode x.2
        if decide (k < x.1 ∧ 0 < x.1) then encProd encNat encBits (k + x.1, w) else [])
      (encProd encNat encBits) encBits := by
  realize_ppt

/-- Closed `IsPPTOn` with `BitString.sampleList`, product destructuring, and pure return. -/
example {α : Type} (encA : α ↪ List Bool) (f : ℕ → α → ProbComp (Bool × α))
    (hf : IsPPTOn (encProd encUnary encA) (encProd encBool encA) (fun p => f p.1 p.2)) :
    IsPPTOn (encProd encUnary encA) (encProd encBool (encProd encBits encA))
      (fun p => do
        let (b, a') ← f p.1 p.2
        let r ← BitString.sampleList p.1
        return (!b, r, a')) := by
  realize_ppt

/-- Strict `IsOraclePPT` with `List.take` capped query, `Decoder`, and conditional pure branch. -/
example (lim : ℕ → ℕ → ℕ)
    (hlim : ComputableInPolyTime (fun p : ℕ × ℕ => lim p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPT encBits (fun n w =>
      let (u, v) := (Decoder.pair Decoder.bits Decoder.bits).decode w
      if u.length == v.length then
        do
          let r ← List.take (lim n u.length) <$>
            ProbOracleComp.query ((), encProd encBits encBits (u, v))
          return encProd encBits encBits (u, r)
      else
        pure []) := by
  realize_ppt

/-- Helper definition for checking `[hints]` unfolding and unused-hint rejection. -/
private def pairLengthSum (p : List Bool × List Bool) : ℕ :=
  p.1.length + p.2.length

/-- Unfolding `[hints]` works and a hint absent from the goal fails loudly. -/
example : ComputableInPolyTime pairLengthSum (encProd encBits encBits) encUnary := by
  realize_ppt [pairLengthSum]

example : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary := by
  fail_if_success realize_ppt [pairLengthSum]
  realize_ppt

/-- `Sum.inl`/`Sum.inr` (`Internal.sumInlComp`/`Internal.sumInrComp`), `ite`, and `unary_to_binary`
on a pair projection inside `realize_ppt`. -/
example :
    ComputableInPolyTime
      (fun x : (List Bool × ℕ) × Bool =>
        if x.2 then Sum.inl (x.1.2, x.1.1) else Sum.inr ())
      (encProd (encProd encBits encUnary) encBool)
      (encSum (encProd encNat encBits) encUnit) := by
  realize_ppt

/-- Sample structure with `enc_structure` for testing `@[fun_prop]` record construction inside
`realize_ppt`. -/
private structure MiniState where
  flag : Bool
  buf : List Bool

private enc_structure encMiniState : MiniState where
  flag : encBool,
  buf : encBits

example :
    IsPPTOn (encProd encUnary (encProd encMiniState (encSum (encSilentOption encBits) encBits)))
      encMiniState
      (fun x =>
        match x.2.2 with
        | .inl opt =>
          match opt with
          | none => pure { x.2.1 with flag := !x.2.1.flag }
          | some w => do
              let r ← BitString.sampleList x.1
              pure { flag := true, buf := r ++ w }
        | .inr w => do
            let r ← BitString.sampleList x.1
            pure { x.2.1 with buf := r ++ w }) := by
  realize_ppt

/-- `ComputableInPolyTime` over `Sum` match (`sumElimWithInput`), `Option.isNone`, and
`Option.filter`. -/
example :
    ComputableInPolyTime
      (fun x : (List Bool ⊕ Unit) × Option (List Bool) =>
        match x.1 with
        | .inl w => x.2.isNone && !w.isEmpty
        | .inr () => (x.2.filter (fun ys => !ys.isEmpty)).isNone)
      (encProd (encSum encBits encUnit) (encSilentOption encBits)) encBool := by
  realize_ppt

/-- Reducible alias for `IsOraclePPTOn`, `ProbOracleComp.sample`, and lowered `queryNet` calls
via `WordPort.isOraclePPTOn_netCall`. -/
private abbrev OracleAlias {α β : Type} (eIn : α ↪ List Bool) (eOut : β ↪ List Bool)
    (f : α → FunctionOracleComp Unit β) : Prop :=
  IsOraclePPTOn eIn eOut f

example :
    OracleAlias (encProd encUnary encBool) encBits
      (fun x =>
        if x.2 then ProbOracleComp.sample (BitString.sampleList x.1)
        else
          ProbOracleComp.lowerWith
            (Cslib.Crypto.Protocols.UC.WordInterface.net
              (Cslib.Crypto.Protocols.UC.WordPort.ofDecoder Decoder.bits Decoder.bits))
            x.1 (Cslib.Crypto.Protocols.UC.queryNet [])) := by
  realize_ppt

/-- Nested `Sum` and `Option` oracle branching inside `realize_ppt`. -/
example :
    IsOraclePPTOn (encProd encUnary (encSum (encSilentOption encBits) encBool)) encBits
      (fun x =>
        match x.2 with
        | .inl opt =>
          match opt with
          | none => ProbOracleComp.sample (BitString.sampleList x.1)
          | some q =>
            ProbOracleComp.lowerWith
              (Cslib.Crypto.Protocols.UC.WordInterface.net
                (Cslib.Crypto.Protocols.UC.WordPort.ofDecoder Decoder.bits Decoder.bits))
              x.1 (Cslib.Crypto.Protocols.UC.queryNet q)
        | .inr b =>
          if b then ProbOracleComp.sample (BitString.sampleList x.1) else pure []) := by
  realize_ppt

/-- Reused nontrivial computed `let` binding for verifying proof-term sharing. -/
private theorem sharedLetCert :
    ComputableInPolyTime
      (fun x : Option Bool × List Bool =>
        let tag := x.1.isNone && x.2.contains true
        (tag, !tag, x.2.contains tag))
      (encProd (encSilentOption encBool) encBits)
      (encProd encBool (encProd encBool encBool)) := by
  realize_ppt

/-- Recursively count raw AST occurrences of constant `target` without DAG deduplication. -/
private meta def countConstOccurrences (target : Lean.Name) : Lean.Expr → Nat
  | .const n _ => if n == target then 1 else 0
  | .app f a => countConstOccurrences target f + countConstOccurrences target a
  | .lam _ d b _ | .forallE _ d b _ =>
    countConstOccurrences target d + countConstOccurrences target b
  | .letE _ t v b _ =>
    countConstOccurrences target t + countConstOccurrences target v +
      countConstOccurrences target b
  | .mdata _ b | .proj _ _ b => countConstOccurrences target b
  | _ => 0

-- Verify `sharedLetCert` certifies the reused `tag` binding once via `ComputableInPolyTime.comp'`
-- rather than expanding `tag` into all three uses and certifying `optionElimWithInput` three times.
run_meta do
  let info ← Lean.getConstInfo ``sharedLetCert
  let some val := info.value? (allowOpaque := true)
    | throwError "missing sharedLetCert proof term"
  let compCount := countConstOccurrences ``ComputableInPolyTime.comp' val
  let elimCount := countConstOccurrences ``ComputableInPolyTime.optionElimWithInput val
  if compCount == 0 then
    throwError "expected sharedLetCert to share the bound expression via ComputableInPolyTime.comp'"
  if elimCount != 1 then
    throwError
      "expected exactly 1 ComputableInPolyTime.optionElimWithInput occurrence, found {elimCount}"

/-- Nested function binding substituted by `peelOrShareLet` and head-beta-reduced exposes the
inner reused `let` binding for sharing via `ComputableInPolyTime.comp'`. -/
private theorem nestedFunSharedLetCert :
    ComputableInPolyTime
      (fun x : Bool × (Option Bool × List Bool) =>
        let f := fun a : Option Bool × List Bool =>
          let tag := a.1.isNone && a.2.contains true
          (tag, !tag, a.2.contains tag)
        f x.2)
      (encProd encBool (encProd (encSilentOption encBool) encBits))
      (encProd encBool (encProd encBool encBool)) := by
  realize_ppt

run_meta do
  let info ← Lean.getConstInfo ``nestedFunSharedLetCert
  let some val := info.value? (allowOpaque := true)
    | throwError "missing nestedFunSharedLetCert proof term"
  let compCount := countConstOccurrences ``ComputableInPolyTime.comp' val
  let elimCount := countConstOccurrences ``ComputableInPolyTime.optionElimWithInput val
  if compCount == 0 then
    throwError "expected nestedFunSharedLetCert to share via ComputableInPolyTime.comp'"
  if elimCount != 1 then
    throwError
      "expected 1 ComputableInPolyTime.optionElimWithInput occurrence, found {elimCount}"

/-- Single-use nontrivial `let` binding should zeta-substitute without creating an extra
`peelOrShareLet` sharing wrapper (`comp'`/`prod` counts match the un-bound expression). -/
private theorem singleUseLetCert :
    ComputableInPolyTime
      (fun x : Option Bool × List Bool =>
        let tag := x.1.isNone && x.2.contains true
        !tag)
      (encProd (encSilentOption encBool) encBits) encBool := by
  realize_ppt

private theorem singleUseDirectCert :
    ComputableInPolyTime
      (fun x : Option Bool × List Bool => !(x.1.isNone && x.2.contains true))
      (encProd (encSilentOption encBool) encBits) encBool := by
  realize_ppt

run_meta do
  let some letVal := (← Lean.getConstInfo ``singleUseLetCert).value? (allowOpaque := true)
    | throwError "missing singleUseLetCert proof term"
  let some dirVal := (← Lean.getConstInfo ``singleUseDirectCert).value? (allowOpaque := true)
    | throwError "missing singleUseDirectCert proof term"
  let compLet := countConstOccurrences ``ComputableInPolyTime.comp' letVal
  let compDir := countConstOccurrences ``ComputableInPolyTime.comp' dirVal
  let prodLet := countConstOccurrences ``ComputableInPolyTime.prod letVal
  let prodDir := countConstOccurrences ``ComputableInPolyTime.prod dirVal
  if compLet != compDir || prodLet != prodDir then
    throwError "singleUseLetCert mismatch: comp'=({compLet},{compDir}), prod=({prodLet},{prodDir})"

/-- Constructor-applied inductive matcher exposed by unfolding a `[hint]` reduces before solving
while preserving `let` sharing (regression test for `ACTMQPolyTime.lean:1129`). -/
private inductive ReqTag : Type
  | issue (b : Bool)
  | spend (w : List Bool)

private def acceptReqTag (S : Bool) (r : ReqTag) : Bool :=
  match r with
  | .issue b => S && b
  | .spend w =>
    let nonEmpty := !w.isEmpty
    nonEmpty && (S && nonEmpty)

example :
    ComputableInPolyTime (fun p : Bool × List Bool => acceptReqTag p.1 (.spend p.2))
      (encProd encBool encBits) encBool := by
  realize_ppt [acceptReqTag]

/-- More than `64` consecutive single-use/alias `let` bindings peel without exhausting `proveGoal`
depth (`64`). -/
example :
    ComputableInPolyTime
      (fun x : Bool × Bool =>
        let y01 := x.1; let y02 := y01; let y03 := y02; let y04 := y03; let y05 := y04
        let y06 := y05; let y07 := y06; let y08 := y07; let y09 := y08; let y10 := y09
        let y11 := y10; let y12 := y11; let y13 := y12; let y14 := y13; let y15 := y14
        let y16 := y15; let y17 := y16; let y18 := y17; let y19 := y18; let y20 := y19
        let y21 := y20; let y22 := y21; let y23 := y22; let y24 := y23; let y25 := y24
        let y26 := y25; let y27 := y26; let y28 := y27; let y29 := y28; let y30 := y29
        let y31 := y30; let y32 := y31; let y33 := y32; let y34 := y33; let y35 := y34
        let y36 := y35; let y37 := y36; let y38 := y37; let y39 := y38; let y40 := y39
        let y41 := y40; let y42 := y41; let y43 := y42; let y44 := y43; let y45 := y44
        let y46 := y45; let y47 := y46; let y48 := y47; let y49 := y48; let y50 := y49
        let y51 := y50; let y52 := y51; let y53 := y52; let y54 := y53; let y55 := y54
        let y56 := y55; let y57 := y56; let y58 := y57; let y59 := y58; let y60 := y59
        let y61 := y60; let y62 := y61; let y63 := y62; let y64 := y63; let y65 := y64
        let y66 := y65; let y67 := y66; let y68 := y67; let y69 := y68; let y70 := !y69
        y70 && x.2)
      (encProd encBool encBool) encBool := by
  realize_ppt

/-- Bitstring vs framed-list lowering (`bitsAppend`, `bitsCons`, `bitsReplicate`, `bitsTail`,
`bitsReverseWithInput`, `bitsGetDWithInput`, `bitsCountWithInput`, `flatMapToBitsWithInput`,
`bitsAnyWithInput`, `unary_sub'`, `unary_div'`, `unary_mod'`, `bool_or'`, `bool_xor`). -/
example :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List Bool × List (List Bool)) =>
        let b := (x.2.1.getD (x.1.1 / 2) false || x.2.1.any (fun c => c ^^ true))
        let w := (b :: x.2.1.tail) ++ List.replicate (x.1.1 - x.1.2) false ++
          x.2.2.flatMap (fun u => u.tail)
        (w.reverse, w.count b + x.1.1 % x.1.2))
      (encProd (encProd encUnary encUnary) (encProd encBits (encList encBits)))
      (encProd encBits encUnary) := by
  realize_ppt

/-- Framed-list lowering (`listAppend'`, `cons'`, `listDropWithInput`, `listTail`,
`listGetDWithInput`, `flatMapWithInput`, `anyWithInput`, `filterWithInput`, `findWithInput`,
`listReverseWithInput`, `unary_range'`). -/
example :
    ComputableInPolyTime
      (fun x : ℕ × List (List Bool) =>
        let xs := ((List.range x.1).filter (fun i => decide (i ≠ 0))).flatMap
          (fun i => [x.2.getD i []])
        let ys := ([] :: x.2.tail.drop 1) ++ xs.reverse
        (ys, ys.any (fun w => w.isEmpty), (ys.find? (fun w => !w.isEmpty)).getD []))
      (encProd encUnary (encList encBits))
      (encProd (encList encBits) (encProd encBool encBits)) := by
  realize_ppt

/-- Binary arithmetic (`binary_mul'`, `binary_sub'`, `binary_div'`, `binary_mod'`) and `decide`
comparisons (`unary_lt'`, `unary_le'`, `binary_lt'`, `binary_le'`, `decide_or`, `decide_not`,
`decide_ne`, `decide_mem`) with local hypotheses on `encBits`/`encNat`/`encUnary`. -/
example (dhatNat : List Bool → ℕ) (dhatUnary : List Bool → ℕ)
    (hNat : ComputableInPolyTime dhatNat encBits encNat)
    (hUnary : ComputableInPolyTime dhatUnary encBits encUnary) :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List Bool × List (List Bool)) =>
        if decide (dhatNat x.2.1 < x.1.1 ∨ dhatUnary x.2.1 ≤ x.2.1.length) ||
            (decide (dhatUnary x.2.1 < x.2.1.length) && decide (x.1.1 ≤ x.1.2) &&
              decide (x.1.1 ≠ x.1.2) && decide (x.2.1 ∉ x.2.2)) then
          ((x.1.1 * x.1.2 - x.1.1) / (x.1.2 + 1)) % (x.1.2 + 1)
        else 0)
      (encProd (encProd encNat encNat) (encProd encBits (encList encBits))) encNat := by
  realize_ppt

/-- Closed `IsPPTOn` conditionals (`IsPPTOn.ite` and `IsPPTOn.cond`) and proposition-guarded
`IsOraclePPTOn` conditional (`IsOraclePPTOn.ite`). -/
example :
    IsPPTOn (encProd encUnary encUnary) encBits
      (fun p =>
        if p.1 < p.2 then
          if p.1 == 0 then BitString.sampleList p.2 else pure []
        else pure []) := by
  realize_ppt

example :
    IsOraclePPT encBits (fun n w =>
      if w.length ≤ n then
        List.take n <$> ProbOracleComp.query ((), w)
      else pure []) := by
  realize_ppt

/-- Reused unary division `let` binding shares its `encUnary` certificate via `comp'` rather than
selecting `binary_div'` and failing to share. -/
private theorem sharedUnaryDivLetCert :
    ComputableInPolyTime
      (fun w : List Bool =>
        let split := w.length / 3
        w.take split ++ w.drop split)
      encBits encBits := by
  realize_ppt

run_meta do
  let some val := (← Lean.getConstInfo ``sharedUnaryDivLetCert).value? (allowOpaque := true)
    | throwError "missing sharedUnaryDivLetCert proof term"
  let divCount := countConstOccurrences ``ComputableInPolyTime.unary_div' val
  if divCount != 1 then
    throwError "expected 1 ComputableInPolyTime.unary_div' occurrence, found {divCount}"

/-- `OracleComp.replicate` lowers via `IsPPTOn.replicate`, including nested and inside `bind`. -/
example (step : ℕ → ProbComp (List Bool)) (hstep : IsPPTOn encUnary encBits step) :
    IsPPTOn (encProd encUnary encUnary) (encList encBits) (fun p => do
      let xs ← OracleComp.replicate p.1 (step p.2)
      return xs.reverse) := by
  realize_ppt

example :
    IsPPTOn (encProd encUnary encUnary) (encList (encList encBool))
      (fun p => OracleComp.replicate p.1 (OracleComp.replicate p.2 (ProbComp.uniform Bool))) := by
  realize_ppt

/-- `Unit`-domain and `Prod _ Unit`-domain local certificates auto-lift via `fun _ => ()`. -/
example (sample : ProbComp Bool) (hs : IsPPTOn encUnit encBool (fun _ => sample))
    (choose : ℕ → Unit → ProbComp (List Bool))
    (hchoose : IsPPTOn (encProd encUnary encUnit) encBits (fun p => choose p.1 p.2)) :
    IsPPTOn (encProd encUnary encBits) (encProd encBool encBits) (fun p => do
      let b ← sample
      let w ← choose p.1 ()
      return (b, w)) := by
  realize_ppt

/-- Structure with `enc_structure` for testing unfolded encoding hints over binary arithmetic. -/
private structure MiniWordSig where
  tag : List Bool
  residue : ℕ

private enc_structure encMiniWordSig : MiniWordSig where
  tag : encBits,
  residue : encNat

private def callOrd (ord : List Bool → ℕ) (w : List Bool) : ℕ :=
  ord w

private def buildMiniWordSig (ord : List Bool → ℕ) (p : List Bool × ℕ) : List Bool :=
  let q := callOrd ord p.1
  encMiniWordSig ⟨p.1, (q + 1 - p.2 % q) % q⟩

/-- Unfolding an `enc_structure` encoding in `[hints]` preserves `@[fun_prop]` constructor lowering
alongside shared binary `let` bindings and binary modular arithmetic. -/
example (ord : List Bool → ℕ) (hord : ComputableInPolyTime (callOrd ord) encBits encNat) :
    ComputableInPolyTime (buildMiniWordSig ord) (encProd encBits encNat) encBits := by
  realize_ppt [buildMiniWordSig, encMiniWordSig]

-- Speculative `encUnary` probes on a shared binary `let` binding must not pollute `first failing
-- subgoal` when a later subgoal genuinely fails.
/--
error: realize_ppt: cannot certify
  ComputableInPolyTime (fun w => (callOrd ord w + bad w) % callOrd ord w) encBits encNat
first failing subgoal:
ComputableInPolyTime bad encBits encNat
-/
#guard_msgs in
example (ord : List Bool → ℕ) (hord : ComputableInPolyTime (callOrd ord) encBits encNat)
    (bad : List Bool → ℕ) :
    ComputableInPolyTime
      (fun w : List Bool =>
        let q := callOrd ord w
        (q + bad w) % q)
      encBits encNat := by
  realize_ppt

/-- Semireducible width alias for testing parameterized core, `enc_structure`, and `encSigma`
encoding unification. -/
private def keyLen : ℕ := 128

private def zeroKey128 (_ : List Bool) : BitString 128 :=
  fun _ => false

-- (i) Parameterized core encoding `encBitString` unifies across a semireducible width alias in
-- both local certificates and `@[fun_prop]` theorems without unfolding `encBitString`.
section EncBitStringAlias

@[local fun_prop]
private theorem computableInPolyTime_zeroKey128 {α : Type} {encIn : α ↪ List Bool}
    {f : α → List Bool} (_hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun x => zeroKey128 (f x)) encIn (encBitString 128) :=
  ComputableInPolyTime.const _

example :
    ComputableInPolyTime (fun p : List Bool × Bool => zeroKey128 p.1)
      (encProd encBits encBool) (encBitString 128) := by
  fun_prop

example (deriveKey : List Bool → BitString 128)
    (hderive : ComputableInPolyTime deriveKey encBits (encBitString 128)) :
    ComputableInPolyTime
      (fun p : List Bool × Bool => if p.2 then deriveKey p.1 else zeroKey128 p.1)
      (encProd encBits encBool) (encBitString keyLen) := by
  realize_ppt

example (deriveKey : List Bool → BitString keyLen)
    (hderive : ComputableInPolyTime deriveKey encBits (encBitString keyLen)) :
    ComputableInPolyTime (fun p : List Bool × Bool => deriveKey p.1)
      (encProd encBits encBool) (encBitString 128) := by
  realize_ppt

end EncBitStringAlias

/-- (ii) Parameterized `enc_structure` definitions unify across semireducible value and encoding
argument aliases while keeping the `enc_structure` definitions folded. -/
private structure FixedSlot (n : ℕ) where
  bits : BitString n
  tag : Bool

private enc_structure encFixedSlot (n : ℕ) : FixedSlot n where
  bits : (encBitString n),
  tag : encBool

example (mkSlot : List Bool → FixedSlot 128)
    (hmk : ComputableInPolyTime mkSlot encBits (encFixedSlot 128)) :
    ComputableInPolyTime
      (fun p : List Bool × Bool =>
        let s := mkSlot p.1
        FixedSlot.mk (n := keyLen) s.bits (s.tag && p.2))
      (encProd encBits encBool) (encFixedSlot keyLen) := by
  realize_ppt

private structure ParametricBox (α : Type) where
  val : α
  ok : Bool

private enc_structure encParametricBox (α : Type) (eVal : α ↪ List Bool) : ParametricBox α where
  val : eVal,
  ok : encBool

private def slotEncAlias : FixedSlot 128 ↪ List Bool := encFixedSlot 128

example (mkBox : List Bool → ParametricBox (FixedSlot 128))
    (hmk : ComputableInPolyTime mkBox encBits (encParametricBox (FixedSlot 128) slotEncAlias)) :
    ComputableInPolyTime
      (fun p : List Bool × Bool =>
        let b := mkBox p.1
        ⟨b.val, b.ok && p.2⟩)
      (encProd encBits encBool) (encParametricBox (FixedSlot 128) (encFixedSlot 128)) := by
  realize_ppt

/-- (iii) `encSigma` unifies across a semireducible alias inside its dependent fiber-encoding
lambda without exposing loose bound variables to `whnfR`. -/
private def fiberKeyLen (b : Bool) : ℕ :=
  if b then keyLen else 128

example (packSigma : List Bool → Σ b : Bool, BitString (if b then 128 else 128))
    (hpack : ComputableInPolyTime packSigma encBits
      (encSigma encBool (fun b => encBitString (if b then 128 else 128)))) :
    ComputableInPolyTime (fun p : List Bool × Bool => packSigma p.1)
      (encProd encBits encBool)
      (encSigma encBool (fun b => encBitString (fiberKeyLen b))) := by
  realize_ppt

end CslibFrontierTests.Tactic.RealizePPT
