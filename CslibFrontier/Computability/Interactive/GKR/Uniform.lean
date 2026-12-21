/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.Layered
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.Space
import CslibFrontier.Foundations.Data.ZMod.NatCast
import Mathlib.Data.List.GetD

/-!
# Log-space uniform layered arithmetic circuits and modular wiring queries

Uniformity interfaces and modular indicator helpers for the GKR protocol
([Goldwasser, Kalai, Rothblum][GoldwasserKalaiRothblum2015] §3; [Thaler, §4.6][Thaler2022]):

1. **Log-space uniformity** (`LayeredCircuit.IsLogSpaceUniform`) for indexed families
   `C : I → LayeredCircuit` under an index encoding `encI : I ↪ List Bool`: the depth, layer
   widths (in unary) and Boolean wiring predicates `isWiring` are computable in deterministic
   logarithmic space (`ComputableInLogSpace`), with a direct constructor
   `IsLogSpaceUniform.of_neighbours` from log-space gate-kind and in-neighbour transducers.
   Interactive delegation of wiring multilinear extensions for arbitrary `IsLogSpaceUniform`
   families (without a caller-supplied MLE oracle) is built on top of this interface in
   `WiringEvaluation.lean`, `WiringDelegation.lean`, `DelegatedLine.lean`, and `Verifier.lean`.
2. **Modular wiring-MLE query records and indicators** (`WiringMLEQuery`, `encWiringMLEQuery`,
   `evalIndicatorMod`) over modular rings `ZMod p` with `p` and field coordinates encoded in
   **binary** (`encNat`), so exponentially large moduli cost `O(log p)` bits.
3. **Subcube- and coordinate-literal-wired layered circuits** (`WireLit`, `WiringClause`,
   `LayeredCircuit.ofClauses`), covering data-parallel routing, fan-out, repeated squaring, binary
   reduction trees and mixed addition/multiplication layers.
4. **Concrete exponential-width uniform circuit family** (`powerSumCircuit`): a parameterized
   family with `2 ^ inWidth` inputs, an internal fan-out and `sqDepth` repeated-squaring layers of
   width `midWidth` (`2 ^ midWidth` gates per layer, exponentially larger than the unary parameter
   length `inWidth + midWidth + sqDepth`), and `midWidth` binary-tree addition layers reducing to
   one output gate, proved `IsLogSpaceUniform` (`isLogSpaceUniform_powerSumCircuit`).

Note: primary-source page/theorem locators in `[GoldwasserKalaiRothblum2015]` (§3 / Theorem 1.1) and
`[Thaler2022]` (§4.6) are from recorded repository documentation (locator not re-verified against
primary PDF).

## Main definitions

* `Cslib.Interactive.GKR.encGate`: bit-word encoding of `Gate`.
* `Cslib.Interactive.GKR.WiringQuery`, `Cslib.Interactive.GKR.GateQuery`,
  `Cslib.Interactive.GKR.LayeredCircuit.IsLogSpaceUniform`: log-space uniformity of a layered
  circuit family.
* `Cslib.Interactive.GKR.WiringMLEQuery`, `Cslib.Interactive.GKR.encWiringMLEQuery`: binary-modulus
  wiring-extension query record and encoding.
* `Cslib.Interactive.GKR.evalIndicatorMod`: polynomial-time modular evaluation of Boolean-cube
  multilinear indicators.
* `Cslib.Interactive.GKR.WireLit`, `Cslib.Interactive.GKR.WiringClause`,
  `Cslib.Interactive.GKR.LayeredCircuit.ofClauses`: subcube- and literal-wired layered circuits.
* `Cslib.Interactive.GKR.PowerSumParams`, `Cslib.Interactive.GKR.powerSumCircuit`: concrete
  exponential-width uniform circuit family.

## Main results

* `Cslib.Interactive.GKR.LayeredCircuit.IsLogSpaceUniform.of_neighbours`: log-space gate and
  in-neighbour maps imply log-space uniformity of the wiring predicates.
* `Cslib.Interactive.GKR.natCast_evalIndicatorMod`,
  `Cslib.Interactive.GKR.computableInPolyTime_evalIndicatorMod`: correctness and polynomial-time
  computability of modular multilinear indicator evaluation.
* `Cslib.Interactive.GKR.isLogSpaceUniform_powerSumCircuit`: log-space uniformity of the
  exponential-width `powerSumCircuit` family.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015], Theorem 1.1 and Section 3 (locator not re-verified
  against primary PDF)
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022], Section 4.6 (locator not
  re-verified against primary PDF)
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Turing.MultiTapeTM

/-! ### Gate encoding and Boolean wiring predicate -/

instance : Fintype Gate :=
  ⟨{.add, .mul}, fun g => by cases g <;> simp⟩

/-- Encoding of `Gate`: `[false]` for `.add` and `[true]` for `.mul`. -/
enc_inductive encGate : Gate where
  | add
  | mul

attribute [nolint defsWithUnderscore] encGate_toSum encGate_elim

/-- Framed list of binary naturals, used for field-element vectors over `ZMod p`. -/
abbrev encNatList : List ℕ ↪ List Bool := encList encNat

/-- Read a list of natural numbers as a `Fin k`-indexed vector in `ZMod p`, padding missing entries
with `0`. -/
@[expose]
def vecOfList (p k : ℕ) (xs : List ℕ) : Fin k → ZMod p :=
  fun j => ((xs.getD j.val 0 : ℕ) : ZMod p)

@[simp]
theorem vecOfList_ofFn {p k : ℕ} [NeZero p] (v : Fin k → ZMod p) :
    vecOfList p k (List.ofFn fun j => (v j).val) = v := by
  funext j
  simp [vecOfList, List.getD_eq_getElem?_getD]

/-- Modular subtraction `(a - b) mod p` on natural representatives, returning `0` when `p = 0`. -/
@[expose]
def subModNat (p a b : ℕ) : ℕ :=
  if p = 0 then 0 else (a % p + (p - b % p)) % p

theorem subModNat_lt {p : ℕ} (hp : 0 < p) (a b : ℕ) : subModNat p a b < p := by
  simpa only [subModNat, hp.ne', ↓reduceIte] using Nat.mod_lt _ hp

theorem natCast_subModNat {p : ℕ} [NeZero p] (a b : ℕ) :
    ((subModNat p a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  simp only [subModNat, NeZero.ne p, ↓reduceIte]
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_mod]
  ring

namespace LayeredCircuit

/-- Boolean wiring relation of layer `i + 1`: `true` iff gate `a` has kind `g` and in-neighbours
`b` and `c` in layer `i`. -/
@[expose]
def isWiring (C : LayeredCircuit) (g : Gate) (i : ℕ)
    (a : Fin (C.width (i + 1)) → Bool) (b c : Fin (C.width i) → Bool) : Bool :=
  decide (C.gate i a = g ∧ C.left i a = b ∧ C.right i a = c)

@[simp]
theorem wiringPred_sumElim {R : Type*} [CommRing R] (C : LayeredCircuit) (g : Gate) (i : ℕ)
    (a : Fin (C.width (i + 1)) → Bool) (b c : Fin (C.width i) → Bool) :
    C.wiringPred (R := R) g i (Sum.elim a (Sum.elim b c)) =
      if C.isWiring g i a b c then 1 else 0 := by
  simp only [wiringPred, isWiring, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr,
    decide_eq_true_eq]
  by_cases h : C.gate i a = g ∧ C.left i a = b ∧ C.right i a = c <;> simp [h]

end LayeredCircuit

/-! ### Log-space uniformity and wiring-MLE query interface -/

/-- Input to a direct gate/in-neighbour lookup: circuit family index, unary layer index `i`, and
raw bit label `outGate` of a gate in layer `i + 1`. -/
structure GateQuery (I : Type) where
  /-- Circuit family index. -/
  index : I
  /-- Layer index `i < depth`, encoded in unary. -/
  layer : ℕ
  /-- Bit label `a` of a gate in layer `i + 1`. -/
  outGate : List Bool

/-- Tuple encoding of `GateQuery I`: framed `index`, framed unary `layer`, and raw `outGate`. -/
enc_structure encGateQuery (I : Type) (encI : I ↪ List Bool) : GateQuery I where
  index : encI,
  layer : encUnary,
  outGate : encBits

/-- Input to a Boolean wiring-predicate query `(ι, g, i, a, b, c)`. -/
structure WiringQuery (I : Type) where
  /-- Circuit family index. -/
  index : I
  /-- Gate kind (`Gate.add` or `Gate.mul`). -/
  gate : Gate
  /-- Layer index `i < depth`. -/
  layer : ℕ
  /-- Bit label `a` of a gate in layer `i + 1`. -/
  outGate : List Bool
  /-- Bit label `b` of the left candidate in-neighbour in layer `i`. -/
  leftGate : List Bool
  /-- Bit label `c` of the right candidate in-neighbour in layer `i`. -/
  rightGate : List Bool

/-- Tuple encoding with the given index and layer encodings and raw gate labels. -/
enc_structure encWiringQuery (I : Type) (encI : I ↪ List Bool) (encLayer : ℕ ↪ List Bool) :
    WiringQuery I logspace where
  index : encI,
  gate : encGate,
  layer : encLayer,
  outGate : encBits,
  leftGate : encBits,
  rightGate : encBits

/-- **Log-space uniformity** of an indexed family of layered arithmetic circuits
([Goldwasser, Kalai, Rothblum][GoldwasserKalaiRothblum2015], [Thaler, §4.6][Thaler2022]):
`depth`, `width` (in unary) and the Boolean wiring predicates `add_i`, `mult_i` are computable in
deterministic logarithmic space on `encI`. -/
structure LayeredCircuit.IsLogSpaceUniform {I : Type} (encI : I ↪ List Bool)
    (C : I → LayeredCircuit) : Prop where
  /-- Circuit depth is computable in logarithmic space in unary. -/
  depth : ComputableInLogSpace (fun ι => (C ι).depth) encI encUnary
  /-- Layer bit-widths `width i` are computable in logarithmic space in unary. -/
  width : ComputableInLogSpace (fun p : I × ℕ => (C p.1).width p.2) (encProd encI encUnary) encUnary
  /-- One log-space decider computes `isWiring` on valid gate labels of every layer `i < depth`. -/
  wiring : ∃ decideWiring : WiringQuery I → Bool,
    ComputableInLogSpace decideWiring (encWiringQuery I encI encUnary) encBool ∧
    ∀ (ι : I) (g : Gate) (i : ℕ), i < (C ι).depth →
      ∀ (a : Fin ((C ι).width (i + 1)) → Bool) (b c : Fin ((C ι).width i) → Bool),
        decideWiring ⟨ι, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C ι).isWiring g i a b c

namespace LayeredCircuit.IsLogSpaceUniform

variable {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}

theorem depth_polyTime (h : IsLogSpaceUniform encI C) :
    ComputableInPolyTime (fun ι => (C ι).depth) encI encUnary :=
  h.depth.computableInPolyTime

theorem width_polyTime (h : IsLogSpaceUniform encI C) :
    ComputableInPolyTime (fun p : I × ℕ => (C p.1).width p.2) (encProd encI encUnary) encUnary :=
  h.width.computableInPolyTime

/-- Construct `IsLogSpaceUniform` from log-space transducers computing the gate kind and the left
and right in-neighbour labels of any gate `a` in layer `i + 1`. -/
theorem of_neighbours
    (hdepth : ComputableInLogSpace (fun ι => (C ι).depth) encI encUnary)
    (hwidth : ComputableInLogSpace (fun p : I × ℕ => (C p.1).width p.2)
      (encProd encI encUnary) encUnary)
    {gateAt : GateQuery I → Gate} {leftAt rightAt : GateQuery I → List Bool}
    (hgate : ComputableInLogSpace gateAt (encGateQuery I encI) encGate)
    (hleft : ComputableInLogSpace leftAt (encGateQuery I encI) encBits)
    (hright : ComputableInLogSpace rightAt (encGateQuery I encI) encBits)
    (hgate_eq : ∀ (ι : I) (i : ℕ), i < (C ι).depth →
      ∀ a : Fin ((C ι).width (i + 1)) → Bool, gateAt ⟨ι, i, List.ofFn a⟩ = (C ι).gate i a)
    (hleft_eq : ∀ (ι : I) (i : ℕ), i < (C ι).depth →
      ∀ a : Fin ((C ι).width (i + 1)) → Bool,
        leftAt ⟨ι, i, List.ofFn a⟩ = List.ofFn ((C ι).left i a))
    (hright_eq : ∀ (ι : I) (i : ℕ), i < (C ι).depth →
      ∀ a : Fin ((C ι).width (i + 1)) → Bool,
        rightAt ⟨ι, i, List.ofFn a⟩ = List.ofFn ((C ι).right i a)) :
    IsLogSpaceUniform encI C := by
  refine ⟨hdepth, hwidth, ?_⟩
  have hToGq : ComputableInLogSpace
      (fun q : WiringQuery I => (⟨q.index, q.layer, q.outGate⟩ : GateQuery I))
      (encWiringQuery I encI encUnary) (encGateQuery I encI) :=
    (show ComputableInLogSpace (fun q : WiringQuery I => (q.index, q.layer, q.outGate))
      (encWiringQuery I encI encUnary) (encGateQueryFields I encI) by logspace).congr
      fun q => (encGateQuery_apply I encI ⟨q.index, q.layer, q.outGate⟩).symm
  have _ := hgate.comp' hToGq
  have _ := hleft.comp' hToGq
  have _ := hright.comp' hToGq
  refine ⟨fun q => decide (gateAt ⟨q.index, q.layer, q.outGate⟩ = q.gate) &&
      (decide (leftAt ⟨q.index, q.layer, q.outGate⟩ = q.leftGate) &&
        decide (rightAt ⟨q.index, q.layer, q.outGate⟩ = q.rightGate)),
    by logspace, fun ι g i hi a b c => ?_⟩
  simp [LayeredCircuit.isWiring, hgate_eq ι i hi a, hleft_eq ι i hi a, hright_eq ι i hi a,
    ← Bool.decide_and]

end LayeredCircuit.IsLogSpaceUniform

/-- Evaluation query for the multilinear extension of `add_i` or `mult_i` over `ZMod modulus`,
with `modulus` and coordinate lists encoded in binary. -/
structure WiringMLEQuery (I : Type) where
  /-- Circuit family index. -/
  index : I
  /-- Gate kind (`Gate.add` for `ãdd_i`, `Gate.mul` for `m̃ult_i`). -/
  gate : Gate
  /-- Layer index `i < depth`. -/
  layer : ℕ
  /-- Ring modulus `p`, encoded in binary (`encNat`). -/
  modulus : ℕ
  /-- Point `z` in layer `i + 1`, as binary natural representatives. -/
  z : List ℕ
  /-- Left point `y` in layer `i`, as binary natural representatives. -/
  y : List ℕ
  /-- Right point `w` in layer `i`, as binary natural representatives. -/
  w : List ℕ

/-- Tuple encoding with the given index and layer encodings and binary modulus and coordinates. -/
enc_structure encWiringMLEQuery (I : Type) (encI : I ↪ List Bool) (encLayer : ℕ ↪ List Bool) :
    WiringMLEQuery I logspace where
  index : encI,
  gate : encGate,
  layer : encLayer,
  modulus : encNat,
  z : encNatList,
  y : encNatList,
  w : encNatList

/-! ### Coordinate-literal and subcube-wired layered circuits -/

/-- A coordinate literal reading at most one bit of a gate label `a` in the layer above:
either a constant Boolean or `a[idx] ^^ neg`. -/
inductive WireLit where
  /-- Constant bit `val`. -/
  | const (val : Bool)
  /-- Bit `idx` of the gate label, optionally negated when `neg = true`. -/
  | var (idx : ℕ) (neg : Bool)
  deriving DecidableEq

namespace WireLit

/-- Evaluate a coordinate literal on a `Fin kOut`-indexed gate label `a`. Out-of-range variable
indices read `false`, so `.var idx neg` evaluates to `neg`. -/
@[expose]
def eval {kOut : ℕ} (lit : WireLit) (a : Fin kOut → Bool) : Bool :=
  match lit with
  | .const b => b
  | .var idx neg => if h : idx < kOut then xor (a ⟨idx, h⟩) neg else neg

/-- Multilinear indicator factor `b ? r : 1 - r` in a commutative ring `R`. -/
@[expose]
def litFactor {R : Type*} [CommRing R] (b : Bool) (r : R) : R :=
  if b then r else 1 - r

end WireLit

/-- A subcube wiring clause: gates `a` matching `mask` have gate kind `gate` and in-neighbours
determined coordinatewise by `leftLits` and `rightLits`. -/
structure WiringClause where
  /-- Gate kind assigned to gates matching `mask`. -/
  gate : Gate
  /-- Optional bit constraints on the output gate label `a`. -/
  mask : List (Option Bool)
  /-- Coordinate literals for the left in-neighbour in layer `i`. -/
  leftLits : List WireLit
  /-- Coordinate literals for the right in-neighbour in layer `i`. -/
  rightLits : List WireLit

namespace WiringClause

/-- Whether bit `b` satisfies optional bit constraint `m`. -/
@[expose]
def matchOpt : Option Bool → Bool → Bool
  | none, _ => true
  | some b₀, b => b == b₀

/-- Whether gate label `a : Fin kOut → Bool` lies in the subcube specified by `cl.mask`. -/
@[expose]
def matchesVec {kOut : ℕ} (cl : WiringClause) (a : Fin kOut → Bool) : Bool :=
  (List.finRange kOut).all fun j => matchOpt (cl.mask.getD j.val none) (a j)

/-- Left in-neighbour assigned by `cl` to `a`. -/
@[expose]
def evalLeft {kOut : ℕ} (kIn : ℕ) (cl : WiringClause) (a : Fin kOut → Bool) : Fin kIn → Bool :=
  fun ℓ => (cl.leftLits.getD ℓ.val (.const false)).eval a

/-- Right in-neighbour assigned by `cl` to `a`. -/
@[expose]
def evalRight {kOut : ℕ} (kIn : ℕ) (cl : WiringClause) (a : Fin kOut → Bool) : Fin kIn → Bool :=
  fun ℓ => (cl.rightLits.getD ℓ.val (.const false)).eval a

end WiringClause

/-- Build a `LayeredCircuit` whose layer-`i` gate kinds and in-neighbours are given by the first
matching clause in `clauses i` (defaulting to an addition of gate `0` if none matches). -/
@[expose]
def LayeredCircuit.ofClauses (depth : ℕ) (width : ℕ → ℕ) (clauses : ℕ → List WiringClause) :
    LayeredCircuit where
  depth := depth
  width := width
  gate i a := ((clauses i).find? (fun cl => cl.matchesVec a)).elim .add WiringClause.gate
  left i a := ((clauses i).find? (fun cl => cl.matchesVec a)).elim (fun _ => false)
    (fun cl => cl.evalLeft (width i) a)
  right i a := ((clauses i).find? (fun cl => cl.matchesVec a)).elim (fun _ => false)
    (fun cl => cl.evalRight (width i) a)

/-! ### Executable modular indicator evaluator and polynomial-time certificates -/

/-- Natural representative of `WireLit.litFactor b r` modulo `p` (unreduced when `b = true`). -/
@[expose]
def litFactorNat (p : ℕ) (b : Bool) (r : ℕ) : ℕ :=
  if b then r % p else subModNat p 1 r

theorem litFactorNat_mod (p : ℕ) (b : Bool) (r : ℕ) :
    litFactorNat p b (r % p) = litFactorNat p b r := by
  cases b <;> simp [litFactorNat, subModNat]

theorem natCast_litFactorNat {p : ℕ} [NeZero p] (b : Bool) (r : ℕ) :
    ((litFactorNat p b r : ℕ) : ZMod p) = WireLit.litFactor b (r : ZMod p) := by
  cases b <;> simp [litFactorNat, WireLit.litFactor, natCast_subModNat, ZMod.natCast_mod]

/-- Evaluate the multilinear indicator of a Boolean label at zero-padded modular coordinates. -/
def evalIndicatorMod (p : ℕ) (a : List Bool) (z : List ℕ) : ℕ :=
  ((List.range a.length).map fun j => litFactorNat p (a.getD j false) (z.getD j 0)).prod % p

theorem evalIndicatorMod_lt {p : ℕ} (hp : 0 < p) (a : List Bool) (z : List ℕ) :
    evalIndicatorMod p a z < p := Nat.mod_lt _ hp

/-- Only coordinates within the label width, reduced modulo the modulus, affect its indicator. -/
theorem evalIndicatorMod_take_map_mod (p : ℕ) (a : List Bool) (z : List ℕ) :
    evalIndicatorMod p a ((z.take a.length).map (· % p)) = evalIndicatorMod p a z := by
  unfold evalIndicatorMod
  congr 2
  refine List.map_congr_left fun j hj => ?_
  rw [show (0 : ℕ) = 0 % p by simp, List.getD_map]
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (List.mem_range.mp hj), litFactorNat,
    subModNat]

theorem natCast_evalIndicatorMod {p k : ℕ} [NeZero p] (a : Fin k → Bool) (z : List ℕ) :
    ((evalIndicatorMod p (List.ofFn a) z : ℕ) : ZMod p) =
      eval (vecOfList p k z) (indicatorPoly a) := by
  rw [evalIndicatorMod, ZMod.natCast_mod, ← List.prod_toFinset _ List.nodup_range,
    List.toFinset_range, Nat.cast_prod, List.length_ofFn, Finset.prod_range,
    eval_indicatorPoly_apply]
  simp [natCast_litFactorNat, WireLit.litFactor, vecOfList, List.getD_eq_getElem?_getD]

section PolyTime

open ComputableInPolyTime

@[fun_prop]
theorem computableInPolyTime_subModNat {γ : Type} {encIn : γ ↪ List Bool} {p a b : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => subModNat (p x) (a x) (b x)) encIn encNat := by
  realize_ppt [subModNat]

@[fun_prop]
theorem computableInPolyTime_litFactorNat {γ : Type} {encIn : γ ↪ List Bool}
    {p r : γ → ℕ} {b : γ → Bool}
    (hp : ComputableInPolyTime p encIn encNat)
    (hb : ComputableInPolyTime b encIn encBool)
    (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun x => litFactorNat (p x) (b x) (r x)) encIn encNat := by
  realize_ppt [litFactorNat]

@[fun_prop]
theorem computableInPolyTime_evalIndicatorMod {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ} {a : α → List Bool} {z : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (ha : ComputableInPolyTime a enc encBits)
    (hz : ComputableInPolyTime z enc encNatList) :
    ComputableInPolyTime (fun x => evalIndicatorMod (p x) (a x) (z x)) enc encNat := by
  realize_ppt [evalIndicatorMod]

end PolyTime

section Space

@[fun_prop]
theorem computableInSpace_subModNat {γ : Type} {encIn : γ ↪ List Bool} {S p a b : γ → ℕ}
    (hp : ComputableInSpaceWithOutput p encIn encNat S)
    (ha : ComputableInSpaceWithOutput a encIn encNat S)
    (hb : ComputableInSpaceWithOutput b encIn encNat S) :
    ComputableInSpaceWithOutput (fun x => subModNat (p x) (a x) (b x)) encIn encNat S := by
  space [subModNat]

@[fun_prop]
theorem computableInSpace_litFactorNat {γ : Type} {encIn : γ ↪ List Bool} {S p r : γ → ℕ}
    {b : γ → Bool} (hp : ComputableInSpaceWithOutput p encIn encNat S)
    (hb : ComputableInSpaceWithOutput b encIn encBool S)
    (hr : ComputableInSpaceWithOutput r encIn encNat S) :
    ComputableInSpaceWithOutput (fun x => litFactorNat (p x) (b x) (r x)) encIn encNat S := by
  space [litFactorNat]

end Space

/-! ### Concrete exponential-width uniform GKR family: fan-out + squaring + tree sum -/

/-- Parameters of `powerSumCircuit`: `2 ^ inWidth` inputs, `2 ^ midWidth` internal gates per layer
across one fan-out layer and `sqDepth` repeated-squaring layers, followed by `midWidth` binary-tree
addition layers reducing to `2 ^ 0 = 1` output gate. -/
structure PowerSumParams where
  /-- Input layer bit-width (`n = 2 ^ inWidth` inputs). -/
  inWidth : ℕ
  /-- Internal layer bit-width (`2 ^ midWidth` gates per internal layer). -/
  midWidth : ℕ
  /-- Number of repeated-squaring layers at width `midWidth`. -/
  sqDepth : ℕ

/-- Unary parameter encoding of `PowerSumParams`, of total length `O(inWidth + midWidth + sqDepth)
= O(log n + log S + d)`. -/
enc_structure encPowerSumParams : PowerSumParams where
  inWidth : encUnary,
  midWidth : encUnary,
  sqDepth : encUnary

namespace PowerSumParams

/-- Total depth of `powerSumCircuit P`: 1 fan-out addition layer (`x[prefix] + x[prefix]`),
`sqDepth` squaring layers, and `midWidth` binary-tree addition layers. -/
@[expose]
def depth (P : PowerSumParams) : ℕ :=
  1 + P.sqDepth + P.midWidth

/-- Bit-width of layer `i` in `powerSumCircuit P`. -/
@[expose]
def width (P : PowerSumParams) (i : ℕ) : ℕ :=
  if i = 0 then P.inWidth
  else if i ≤ 1 + P.sqDepth then P.midWidth
  else P.midWidth - (i - (1 + P.sqDepth))

/-- Single-clause specification of layer `i` in `powerSumCircuit P`:
* layer `0`: fan-out addition (`left a j = a[j]`, `right a j = a[j]` on the first `inWidth` bits,
  padded with `false` when `inWidth > midWidth`);
* layers `1 .. sqDepth`: elementwise squaring (`mul`, `left a = a`, `right a = a`);
* layers `1 + sqDepth .. depth - 1`: binary-tree sum (`add`, `left a = snoc a false`,
  `right a = snoc a true`). -/
@[expose]
def layerClauses (P : PowerSumParams) (i : ℕ) : List WiringClause :=
  if i = 0 then
    let lits := (List.range P.inWidth).map fun j =>
      if j < P.midWidth then WireLit.var j false else WireLit.const false
    [⟨.add, [], lits, lits⟩]
  else if i ≤ P.sqDepth then
    let lits := (List.range P.midWidth).map fun j => WireLit.var j false
    [⟨.mul, [], lits, lits⟩]
  else
    let kOut := P.width (i + 1)
    let base := (List.range kOut).map fun j => WireLit.var j false
    [⟨.add, [], base ++ [.const false], base ++ [.const true]⟩]

end PowerSumParams

/-- Concrete layered circuit for `P : PowerSumParams`, with `2 ^ P.midWidth` gates per internal
layer. -/
@[expose]
def powerSumCircuit (P : PowerSumParams) : LayeredCircuit :=
  LayeredCircuit.ofClauses P.depth P.width P.layerClauses

/-- Prefix/padding operation computing the fan-out projection on raw bit lists:
take the first `inWidth` bits of `a` (when `a.length = midWidth`), padding with `false` if
`inWidth > a.length`. -/
private def padOrTakeBits (inWidth : ℕ) (a : List Bool) : List Bool :=
  (a ++ List.replicate inWidth false).take inWidth

/-- **`powerSumCircuit` is log-space uniform.** -/
theorem isLogSpaceUniform_powerSumCircuit :
    LayeredCircuit.IsLogSpaceUniform encPowerSumParams powerSumCircuit := by
  have hP := ComputableInLogSpace.of_eq
    (f := fun P : PowerSumParams => (P.inWidth, P.midWidth, P.sqDepth))
    fun a => (encPowerSumParams_apply a).symm
  have _ := hP.fst'
  have _ := hP.snd'.fst'
  have _ := hP.snd'.snd'
  have hGq := ComputableInLogSpace.of_eq
    (f := fun q : GateQuery PowerSumParams => (q.index, q.layer, q.outGate))
    fun q => (encGateQuery_apply PowerSumParams encPowerSumParams q).symm
  have _ := hGq.fst'
  have _ := hGq.snd'.fst'
  have _ := hGq.snd'.snd'
  let gateAt (q : GateQuery PowerSumParams) : Gate :=
    if q.layer = 0 then .add else if q.layer ≤ q.index.sqDepth then .mul else .add
  let sideAt (b : Bool) (q : GateQuery PowerSumParams) : List Bool :=
    if q.layer = 0 then padOrTakeBits q.index.inWidth q.outGate
    else if q.layer ≤ q.index.sqDepth then q.outGate
    else q.outGate ++ [b]
  have hClause {kOut kIn : ℕ} (b : Bool) (g : Gate) (l1 l2 : List WireLit) (a : Fin kOut → Bool) :
      (if b then ([(⟨g, [], l1, l2⟩ : WiringClause)].find? (·.matchesVec a)).elim (fun _ => false)
          (·.evalRight kIn a)
        else ([(⟨g, [], l1, l2⟩ : WiringClause)].find? (·.matchesVec a)).elim (fun _ => false)
          (·.evalLeft kIn a)) =
      fun ℓ : Fin kIn => ((if b then l2 else l1).getD ℓ.val (.const false)).eval a := by
    funext ℓ
    cases b with
    | false => simp [WiringClause.matchesVec, WiringClause.matchOpt, WiringClause.evalLeft]
    | true => simp [WiringClause.matchesVec, WiringClause.matchOpt, WiringClause.evalRight]
  have hSideEq (b : Bool) (P : PowerSumParams) (i : ℕ) (hi : i < P.depth)
      (a : Fin (P.width (i + 1)) → Bool) :
      sideAt b ⟨P, i, List.ofFn a⟩ =
        List.ofFn (if b then (powerSumCircuit P).right i a else (powerSumCircuit P).left i a) := by
    dsimp only [powerSumCircuit, LayeredCircuit.ofClauses, sideAt, PowerSumParams.layerClauses]
    by_cases h0 : i = 0
    · subst h0
      have hwi1 : P.width (0 + 1) = P.midWidth := by
        simp [PowerSumParams.width]
      have hwi0 : P.width 0 = P.inWidth := rfl
      simp only [↓reduceIte, hClause, ite_self]
      refine List.ext_getElem (by simp [padOrTakeBits, hwi0]) fun ℓ _ _ => ?_
      by_cases hm : ℓ < P.midWidth <;>
        simp [padOrTakeBits, List.getElem_append, List.getD_eq_getElem?_getD, WireLit.eval,
          hm, hwi1, hwi0]
    · by_cases hsq : i ≤ P.sqDepth
      · have hwi : P.width i = P.midWidth := by
          simp [PowerSumParams.width, h0, show i ≤ 1 + P.sqDepth by omega]
        have hwi1 : P.width (i + 1) = P.midWidth := by
          simp [PowerSumParams.width, show i + 1 ≤ 1 + P.sqDepth by omega]
        simp only [h0, hsq, ↓reduceIte, hClause, ite_self]
        refine List.ext_getElem (by simp [hwi, hwi1]) fun ℓ h1 _ => ?_
        simp only [List.length_ofFn, hwi1] at h1
        simp [List.getD_eq_getElem?_getD, WireLit.eval, hwi1, h1]
      · have hrel : P.width i = P.width (i + 1) + 1 := by
          simp only [PowerSumParams.width, PowerSumParams.depth, Nat.succ_ne_zero, ↓reduceIte]
            at hi ⊢
          split_ifs <;> omega
        simp only [h0, hsq, ↓reduceIte, hClause, show ∀ base : List WireLit,
          (if b then base ++ [.const true] else base ++ [.const false]) = base ++ [.const b] from
          fun base => by cases b <;> rfl]
        refine List.ext_getElem (by simp [hrel]) fun ℓ _ h2 => ?_
        by_cases hlt : ℓ < P.width (i + 1)
        · simp [List.getElem?_append_left, List.getD_eq_getElem?_getD, hlt, WireLit.eval]
        · obtain rfl : ℓ = P.width (i + 1) := by
            simp only [List.length_ofFn] at h2
            omega
          simp [List.getD_eq_getElem?_getD, WireLit.eval]
  exact LayeredCircuit.IsLogSpaceUniform.of_neighbours
    (gateAt := gateAt) (leftAt := sideAt false) (rightAt := sideAt true)
    (by logspace [powerSumCircuit, LayeredCircuit.ofClauses, PowerSumParams.depth])
    (by logspace [powerSumCircuit, LayeredCircuit.ofClauses, PowerSumParams.width])
    (by logspace [gateAt]) (by logspace [sideAt, padOrTakeBits])
    (by logspace [sideAt, padOrTakeBits])
    (fun P i _ a => by
      dsimp only [powerSumCircuit, LayeredCircuit.ofClauses] at a ⊢
      by_cases h0 : i = 0 <;> by_cases hsq : i ≤ P.sqDepth <;>
        simp [gateAt, PowerSumParams.layerClauses, h0, hsq, WiringClause.matchesVec,
          WiringClause.matchOpt])
    (hSideEq false) (hSideEq true)

/-- Split a sum over `Finset.range (a * b)` into a double sum via quotient and remainder by `b`. -/
theorem sum_range_mul_div_mod {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → ℕ → M) :
    (∑ t ∈ Finset.range (a * b), f (t / b) (t % b)) =
      ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, f x y := by
  simp_rw [← Fin.sum_univ_eq_sum_range]
  exact (finProdFinEquiv.symm.sum_comp fun t : Fin a × Fin b => f t.1.val t.2.val).trans
    (Fintype.sum_prod_type _)

end Cslib.Interactive.GKR
