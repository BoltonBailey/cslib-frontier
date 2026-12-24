/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Mayank Rathee, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Garbling.Privacy
import Cslib.Computability.Circuit.Boolean.Basic
import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR
import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Privacy
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Privacy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.PrvSim
import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Scheme
import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.PrvSim
import CslibFrontier.Crypto.Primitives.Garbling.Adaptive
import CslibFrontier.Crypto.Primitives.Garbling.CircuitInverters
import CslibFrontier.Crypto.Primitives.Garbling.CircuitInvertersPPT
import CslibFrontier.Crypto.Primitives.Garbling.SizeLowerBound
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.Entropy.Guessing
import CslibFrontier.Crypto.Protocols.MPC.BMR90
import Mathlib.Algebra.Ring.BooleanRing

/-!
# Garbled Circuit Constructions, Inverters, and Size Lower Bound Tests

Consolidated ordinary-import concrete, encoding-preservation (`Scheme.encGarbled`),
restricted-axiom (`phiTopo_isInverter`, `phiCirc_isInverter`), and size-lower-bound regression
tests for Boolean garbled circuits, Free-XOR, half-gates, point-and-permute, BMR '90 multiparty
garbled tables, and conventional-circuit inverters. Private `enc_structure` layout checks for
`HalfGates.Simulator` and `FreeXOR.Simulator` live in
`CslibFrontierTests.Crypto.DHKeyExchangeSimStepEnc`.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Garbling

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Garbling

/-- `x₀ ∧ x₁`. -/
def andC : Circuit Boolean.signature 2 1 :=
  ⟨Program.empty.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 1]⟩, fun _ => Wire.gate 0⟩

/-- A toy keyed function on one-bit keys: the mask is the key, with the tweak ignored. It is not
pseudorandom; it only makes the correctness and privacy statements concrete. -/
def toyF (k : Bool) (_ : Slot andC.topology) : Bool × Bool := (k, k)

/-- Fixed wire keys. -/
def toyKey : Wire 2 andC.size × Bool → Bool := fun p => p.2 || decide (p.1 = Wire.input 1)

/-- Fixed permutation bits. -/
def toyPerm : Wire 2 andC.size → Bool := fun w => decide (w = Wire.input 0)

-- One gate of arity two: four rows of two argument slots each.
example : Fintype.card (Row andC.topology) = 4 ∧ Fintype.card (Slot andC.topology) = 8 := by
  decide

-- The garbled circuit evaluates to `x₀ ∧ x₁` on every input, by computation.
example : ∀ x : Fin 2 → Bool,
    (garbleWith andC Boolean.interpretation toyF id toyKey toyPerm).run toyF id x =
      ![x 0 && x 1] := by
  decide

/-- A topology whose only gate reads itself. -/
def loopTopology : Circuit.Topology 0 1 1 where
  arity _ := 1
  wires _ _ := Wire.gate 0
  outputs _ := Wire.gate 0

example : ¬ loopTopology.IsOrdered := fun h => (Nat.lt_irrefl _) (h 0 (0 : Fin 1))

-- Each reduction for the AND circuit makes at most one query per argument slot.
example (D : View andC.topology Bool → ProbComp Bool) (j : ℕ) :
    (reduction andC Boolean.interpretation toyF id 0 D j).IsQueryBounded 8 := by
  have h := isQueryBounded_reduction andC Boolean.interpretation toyF id 0 D j
  rwa [show Fintype.card (Slot andC.topology) = 8 by decide] at h

end CslibFrontierTests.Garbling

end

section


namespace CslibFrontierTests.FreeXOR

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Garbling.FreeXOR

/-- Binary XOR and AND. -/
inductive Op | xor | and

/-- Both operations are binary. -/
abbrev signature : Signature := ⟨Op, fun _ => 2⟩

/-- XOR is addition in `Bool`. -/
def interpretation : Interpretation signature Bool
  | .xor, v => v 0 + v 1
  | .and, v => v 0 && v 1

/-- Outputs `(x₀ + x₁) ∧ x₀` and `x₀ + x₁`. -/
def xorAndC : Circuit signature 2 2 :=
  ⟨(Program.empty.gate ⟨Op.xor, ![Wire.input 0, Wire.input 1]⟩).gate
    ⟨Op.and, ![Wire.gate 0, Wire.input 0]⟩, ![Wire.gate 1, Wire.gate 0]⟩

/-- Only the XOR gate is free. -/
def free : Fin xorAndC.size → Bool := ![true, false]

/-- A toy hash on one-bit keys, not correlation robust: it makes the statements concrete. -/
def toyH (k : Bool) (_ : GarbledSlot xorAndC.topology free) : Bool × Bool := (k, k)

theorem hfree : ∀ g, free g = true →
    ∀ v, interpretation (xorAndC.program.lines g).op v = ∑ k, v k := by
  intro g hg v
  fin_cases g
  exacts [(Fin.sum_univ_two v).symm, absurd hg (by decide)]

-- Garbling is correct on every input, by computation.
example : ∀ x, (garbleWith xorAndC interpretation toyH id true
    fun w => (decide (w = .input 1), decide (w = .gate (1 : Fin 2)))).run toyH id x =
      ![x 0 + x 1 && x 0, x 0 + x 1] := by
  decide

variable (D : View xorAndC.topology free Bool → ProbComp Bool) (x : Fin 2 → Bool)

-- Eight slots (four AND rows of two; the XOR gate has none): at most eight queries, and at most
-- one query per tweak when the tweak map is injective.
example : (reduction xorAndC interpretation toyH id x D).IsQueryBounded 8 := by
  have h := isQueryBounded_reduction xorAndC interpretation toyH id x D
  rwa [show Fintype.card (GarbledSlot xorAndC.topology free) = 8 by decide] at h

end CslibFrontierTests.FreeXOR

end

section


namespace CslibFrontierTests.HalfGates

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Garbling.HalfGates

/-- `(x₀ ∧ x₁) ⊕ x₀`, that is `x₀ ∧ ¬x₁`. -/
def andXor : Circuit signature 2 1 :=
  ⟨(Program.empty.gate ⟨Op.and, ![Wire.input 0, Wire.input 1]⟩).gate
    ⟨Op.xor, ![Wire.gate 0, Wire.input 0]⟩, fun _ => Wire.gate 1⟩

/-- `x₀ ⊕ x₁`. -/
def xorC : Circuit signature 2 1 :=
  ⟨Program.empty.gate ⟨Op.xor, ![Wire.input 0, Wire.input 1]⟩, fun _ => Wire.gate 0⟩

/-- A toy tweakable hash on `ZMod 2 × Bool`. It is not correlation robust; it only makes the
correctness and per-instance reduction statements concrete. -/
def toyH (a : ZMod 2 × Bool) (t : Slot andXor) : ZMod 2 × Bool := (a.1 + 1, a.2 && t.2)

/-- Fixed input zero labels. -/
def toyZ : Fin 2 → ZMod 2 × Bool := fun i => (0, decide (i = 0))

theorem add_self_zmod2 : ∀ k : ZMod 2, k + k = 0 := by decide

-- The circuit computes `x₀ ∧ ¬x₁`.
example : ∀ x : Fin 2 → Bool, andXor.eval interpretation x = ![x 0 && !x 1] := by
  decide

-- One AND gate and one XOR gate: two ciphertexts.
example : Fintype.card (Slot andXor) = 2 := by
  decide

-- XOR gates are free: an XOR-only circuit has an empty garbled table.
example : Fintype.card (Slot xorC) = 0 := by
  decide

-- The garbled circuit evaluates to `x₀ ∧ ¬x₁` on every input, by computation.
example : ∀ x : Fin 2 → Bool,
    (garbleWith andXor toyH id 1 toyZ).run toyH id x = ![x 0 && !x 1] := by
  decide

/-- Program of a linear chain of `g` AND gates: gate `0` computes `x₀ ∧ x₁`, and gate `k + 1`
computes `gate k ∧ x₁`. -/
private def andChainProg : (g : ℕ) → Program signature 2 g
  | 0 => Program.empty
  | 1 => Program.empty.gate ⟨Op.and, ![Wire.input 0, Wire.input 1]⟩
  | k + 2 => (andChainProg (k + 1)).gate ⟨Op.and, ![Wire.gate (Fin.last k), Wire.input 1]⟩

/-- Linear chain of `g + 1` AND gates computing `x₀ ∧ x₁`. -/
private def andChain (g : ℕ) : Circuit signature 2 1 :=
  ⟨andChainProg (g + 1), fun _ => Wire.gate (Fin.last g)⟩

/-- Program of a fanout-2 chain of `g` AND gates: gate `0` computes `x₀ ∧ x₁`, and gate `k + 1`
feeds `gate k` into both inputs (`gate k ∧ gate k`). -/
private def fanoutAndChainProg : (g : ℕ) → Program signature 2 g
  | 0 => Program.empty
  | 1 => Program.empty.gate ⟨Op.and, ![Wire.input 0, Wire.input 1]⟩
  | k + 2 => (fanoutAndChainProg (k + 1)).gate
    ⟨Op.and, ![Wire.gate (Fin.last k), Wire.gate (Fin.last k)]⟩

/-- Fanout-2 chain of `g + 1` AND gates computing `x₀ ∧ x₁`. -/
private def fanoutAndChain (g : ℕ) : Circuit signature 2 1 :=
  ⟨fanoutAndChainProg (g + 1), fun _ => Wire.gate (Fin.last g)⟩

/-- Linear chain of `g + 1` AND gates exposing every gate wire as an output (`m = g + 1`). -/
private def multiOutAndChain (g : ℕ) : Circuit signature 2 (g + 1) :=
  ⟨andChainProg (g + 1), fun o => Wire.gate o⟩

-- A 9-AND-gate linear chain, a 9-AND-gate fanout-2 chain, and a 9-output 9-AND-gate chain garble
-- and evaluate directly by computation (formerly exponential in gate count).
example : ∀ x : Fin 2 → Bool,
    (garbleWith (andChain 8) (fun (a : Bool × Bool) (t : Slot (andChain 8)) => (a.1 != t.2, a.2))
      id true (fun i => (decide (i = 0), false))).run
      (fun a t => (a.1 != t.2, a.2)) id x = ![x 0 && x 1] := by
  decide

example : ∀ x : Fin 2 → Bool,
    (garbleWith (fanoutAndChain 8)
      (fun (a : Bool × Bool) (t : Slot (fanoutAndChain 8)) => (a.1 != t.2, a.2))
      id true (fun i => (decide (i = 0), false))).run
      (fun a t => (a.1 != t.2, a.2)) id x = ![x 0 && x 1] := by
  decide

example : ∀ x : Fin 2 → Bool,
    (garbleWith (multiOutAndChain 8)
      (fun (a : Bool × Bool) (t : Slot (multiOutAndChain 8)) => (a.1 != t.2, a.2))
      id true (fun i => (decide (i = 0), false))).run
      (fun a t => (a.1 != t.2, a.2)) id x = fun _ => x 0 && x 1 := by
  decide

end CslibFrontierTests.HalfGates

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GarblingPointPermute

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Garbling

/- ### A run on one AND gate -/

/-- One AND gate on two inputs: `n = 2`, `m = 1`, `q = 1`, reading wires `1` and `2`. -/
def andGate : ConventionalCircuit := ⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ => (· && ·)⟩

/-- The AND gate is a valid conventional circuit. -/
def validAndGate : ValidCircuit := ⟨andGate, by decide⟩

/-- A keyed family on words: the tweak XORed with copies of the key. -/
def xorFamily (key t : List Bool) : List Bool := List.zipWith xor (key ++ key) (t ++ t ++ t)

/-- Fixed coins for `k = 2`: three permutation bits, then six 3-bit keys. -/
def coins : List Bool := List.ofFn fun i : Fin 21 => decide (i.val % 3 = 1)

/-- The AND gate garbled at `k = 2` on these coins. -/
def garbled : Scheme.Garbled := (PointPermute.scheme xorFamily).gb 2 validAndGate coins

/-- The coins have the length that `Gb` samples, so `garbled` is an outcome of `garble`. -/
example :
    garbled ∈ (ProbComp.eval ((PointPermute.scheme xorFamily).garble 2 validAndGate)).support :=
  (PointPermute.scheme xorFamily).mem_support_eval_garble_iff.mpr ⟨coins, by decide, rfl⟩

/-- The garbled function has 49 bits: the header `(2, 2, 1, 1)` and one gate's two 2-bit wire
numbers and four 4-bit rows. -/
example : garbled.fn.length = 49 := by decide

/-- Garbling, encoding, evaluating and decoding computes AND on every input. `Ev` reads the header
through `PointPermute.fnDecoder`, whose body is not exposed; its inverse law `decode_enc` is. -/
example : ∀ x₀ x₁ : Bool,
    (PointPermute.scheme xorFamily).decode garbled.decInfo
      ((PointPermute.scheme xorFamily).evalGarbled garbled.fn
        ((PointPermute.scheme xorFamily).encode garbled.encInfo [x₀, x₁])) =
      some [x₀ && x₁] := by
  simp only [garbled, PointPermute.scheme, PointPermute.fnWord, PointPermute.evalWord,
    PointPermute.fnDecoder.decode_enc]
  decide

/-- Empty garbled output `Y = []` is rejected for every nonempty decoding table `d`, while
`decodeWord [] [] = some []`, `decodeWord [] [false] = none`, width-1 decoding succeeds, and
misaligned lengths fail. -/
example :
    PointPermute.decodeWord [true] [] = none ∧
    PointPermute.decodeWord [true, false] [] = none ∧
    PointPermute.decodeWord [false, true, true, false] [] = none ∧
    PointPermute.decodeWord [] [] = some [] ∧
    PointPermute.decodeWord [] [false] = none ∧
    PointPermute.decodeWord [true, false] [false, true] = some [true, true] ∧
    PointPermute.decodeWord [true, false] [true, false, true] = none := by
  decide

/-- Every nonempty decoding table rejects an empty garbled output. -/
example (d : List Bool) (hd : d ≠ []) : PointPermute.decodeWord d [] = none := by
  have hpos : d.length ≠ 0 := fun h => hd (List.eq_nil_of_length_eq_zero h)
  simp [PointPermute.decodeWord, hpos]

/- ### Correctness from `scheme_isValid` -/

/-- Every outcome of the randomized garbler, at every `k > 0`, decodes the AND of the inputs. -/
example (k : ℕ) (hk : 0 < k) (x₀ x₁ : Bool) (g : Scheme.Garbled)
    (hg : g ∈ (ProbComp.eval ((PointPermute.scheme xorFamily).garble k validAndGate)).support) :
    (PointPermute.scheme xorFamily).decode g.decInfo
      ((PointPermute.scheme xorFamily).evalGarbled g.fn
        ((PointPermute.scheme xorFamily).encode g.encInfo [x₀, x₁])) =
      some [x₀ && x₁] := by
  rw [(PointPermute.scheme_isValid xorFamily).correct k hk validAndGate [x₀, x₁] rfl g hg]
  cases x₀ <;> cases x₁ <;> rfl

/-- The AND gate as a circuit over the full binary basis computes AND. -/
example (x : Fin 2 → Bool) :
    List.ofFn ((ConventionalCircuit.toCircuit validAndGate).eval fullInterpretation x) =
      [x 0 && x 1] := by
  refine (ConventionalCircuit.eval_toCircuit validAndGate x).trans ?_
  revert x
  decide

/- ### Efficiency -/

section Efficiency

open Turing.MultiTapeTM Polynomial

/-- The encoded words of a garbled triple are unchanged by the `enc_structure` declaration. -/
example (g : Scheme.Garbled) :
    Scheme.encGarbled g = encProd encBits (encProd encBits encBits) (g.fn, g.encInfo, g.decInfo) :=
  rfl

/-- The family `xorFamily` is computed in polynomial time. -/
theorem xorFamily_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorFamily p.1 p.2)
      (encProd encBits encBits) encBits := by
  have hp := ComputableInPolyTime.id' (encIn := encProd encBits encBits)
  exact ComputableInPolyTime.bitsZipWithInput xor
    (hp.fst'.bitsAppend hp.fst')
    ((hp.snd'.bitsAppend hp.snd').bitsAppend hp.snd')

/-- **The efficiency certificate bounds the garbled AND gate.** The certificate for `Gb` in
`scheme_isEfficient` bounds the word of `Gb(1^k, f, r)` by a polynomial of the word of
`(1^k, f, r)`. For the AND gate the coins that `Gb` samples have `3 (2 k + 3)` bits, so the garbled
function of every outcome of the garbler is polynomially long in `k`; at `k = 2` the bound covers
the 49 bits of `garbled`. -/
example : ∃ P : Polynomial ℕ,
    (∀ k, ∀ g ∈ (ProbComp.eval ((PointPermute.scheme xorFamily).garble k validAndGate)).support,
      g.fn.length ≤ P.eval k) ∧ 49 ≤ P.eval 2 := by
  obtain ⟨P, hP⟩ := (PointPermute.scheme_isEfficient xorFamily_polyTime).gb
    |>.exists_polynomial_eval_length_le X
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℕ, ∀ k r,
      r.length = (PointPermute.scheme xorFamily).coins k validAndGate →
      ((PointPermute.scheme xorFamily).gb k validAndGate r).fn.length ≤ Q.eval k := by
    refine ⟨P.comp (C 8 * X + C (2 * (encValidCircuit validAndGate).length + 11)),
      fun k r hr => ?_⟩
    have h := hP (k, validAndGate, r)
    have hr' : r.length = 3 * (2 * k + 3) := by
      rw [hr]
      simp only [Scheme.coins, PointPermute.scheme, validAndGate, andGate]
      ring
    simp only [eval_X, Scheme.encGarbled_apply, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate, hr'] at h
    have hlen : 8 * k + (2 * (encValidCircuit validAndGate).length + 11) =
        2 * k + 1 + (2 * (encValidCircuit validAndGate).length + 1 + 3 * (2 * k + 3)) := by
      ring
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, hlen]
    omega
  refine ⟨Q, fun k g hg => ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := (PointPermute.scheme xorFamily).mem_support_eval_garble_iff.mp hg
    exact hQ k r hr
  · exact (show 49 = garbled.fn.length by decide).trans_le (hQ 2 coins (by decide))

/-- The simulator of point-and-permute garbling keyed by `xorFamily` is PPT. -/
example : Cslib.Probability.IsPPTOn (encProd encUnary (encProd encBits encValidTopo)) encPrvView
    (fun (k, y, t) => PointPermute.simWord xorFamily k y t) :=
  PointPermute.isPPTOn_simWord xorFamily_polyTime

end Efficiency

/- ### A run of the simulator on the AND gate's topology -/

/-- Coins for the simulator on the AND gate's topology at `k = 2`: seven 4-bit labels, one for each
of the three wires and four filler rows. -/
def simCoins : List Bool := List.ofFn fun i : Fin 28 => decide (i.val % 3 = 1)

/-- The simulated view at `k = 2` for the output `[y]` and the AND gate's topology on the coins
`r`. -/
def simView (r : List Bool) (y : Bool) : PrvView :=
  PointPermute.simViewWord xorFamily 2 [y] (phiTopo.phi validAndGate).val r

/-- The coins have the length that the simulator samples. -/
example : simCoins.length = PointPermute.simCoinLen 2 validAndGate.val.n validAndGate.val.q := by
  decide

/-- A simulated view has the lengths of the real view: a garbled function as long as the 49 bits of
`garbled`, two 4-bit input labels and one decoding bit. Only the decoding bit depends on the
output. -/
example : (simView simCoins false).fn.length = garbled.fn.length ∧
    (simView simCoins false).input.length = 8 ∧ (simView simCoins false).decInfo.length = 1 ∧
    (simView simCoins true).fn = (simView simCoins false).fn ∧
    (simView simCoins true).input = (simView simCoins false).input ∧
    (simView simCoins true).decInfo ≠ (simView simCoins false).decInfo := by
  decide

/-- Evaluating a simulated view with `Ev` and decoding it with `De` gives the output it was
simulated for. -/
example : ∀ y : Bool,
    (PointPermute.scheme xorFamily).decode (simView simCoins y).decInfo
      ((PointPermute.scheme xorFamily).evalGarbled (simView simCoins y).fn
        (simView simCoins y).input) =
      some [y] := by
  simp only [simView, PointPermute.simViewWord, PointPermute.scheme, PointPermute.evalWord,
    PointPermute.fnDecoder.decode_enc]
  decide

/- ### Privacy -/

/-- The guess of `andAdversary`: on a view, the conjunction of the saved bit and the view's first
decoding bit; on `⊥`, `false`. -/
def andGuess (state : Bool) (view : Option PrvView) : Bool :=
  view.elim false fun v => state && v.decInfo.headD false

/-- A concrete `prv.sim` adversary with a saved state: it chooses the AND gate on the input
`(true, false)`, saves the bit `true`, and guesses `andGuess` from the saved bit and the view. -/
def andAdversary : ℕ → PrvSimAdversary ValidCircuit Bool :=
  fun _ => ⟨fun _ => pure (⟨validAndGate, [true, false]⟩, true),
    fun state view => pure (andGuess state view)⟩

open Turing.MultiTapeTM in
/-- The adversary is uniform strict PPT, with its saved bit encoded by `encBool`; its guess reads
the decoding information of the encoded view. -/
theorem isPPT_andAdversary : TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit)
    (encSilentOption encPrvView) encBool encBool andAdversary where
  choose := ComputableInPolyTime.isPPTOn (ComputableInPolyTime.const _)
  guess := ComputableInPolyTime.isPPTOn
    (f := fun ((_, state, view) : ℕ × Bool × Option PrvView) => andGuess state view)
    (by polytime [andGuess])

/-- The real view of the adversary's query `(AND, (true, false))` at `k = 2` on the coins `r`. -/
def realView (r : List Bool) : PrvView :=
  let g := (PointPermute.scheme xorFamily).gb 2 validAndGate r
  ⟨g.fn, (PointPermute.scheme xorFamily).encode g.encInfo [true, false], g.decInfo⟩

/-- The real view on the garbler's coins `r` is an outcome of the real game's view. -/
example {r : List Bool} (hr : r.length = 21) :
    realView r ∈ (ProbComp.eval ((PointPermute.scheme xorFamily).prvView 2
      ⟨validAndGate, [true, false]⟩)).support := by
  simp only [Scheme.prvView, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff]
  exact ⟨_, (PointPermute.scheme xorFamily).mem_support_eval_garble_iff.mpr ⟨r, hr, rfl⟩, rfl⟩

/-- **The guess depends on the view and on the saved bit.** With the saved bit `true`, it guesses
`false` on the real view of its query from `coins` and `true` on the real view from the all-ones
coins, and likewise `false` and `true` on the simulated views of the query's output `[false]` from
`simCoins` and from the all-ones coins: neither world fixes its guess. With the saved bit `false`
it guesses `false`, and on `⊥` it guesses `false`. -/
example : andGuess true (some (realView coins)) = false ∧
    andGuess true (some (realView (List.replicate 21 true))) = true ∧
    andGuess true (some (simView simCoins false)) = false ∧
    andGuess true (some (simView (List.replicate 28 true) false)) = true ∧
    andGuess false (some (realView (List.replicate 21 true))) = false ∧
    andGuess true none = false := by
  decide

open Turing.MultiTapeTM in
/-- For a pseudorandom family, `prv.sim` security gives this adversary a PPT simulator whose
advantage is negligible. -/
example {family : List Bool → List Bool → List Bool}
    (h : Cslib.Crypto.PseudorandomFunction family) :
    ∃ S : ℕ → PrvSimulator ValidTopo,
      Cslib.Probability.IsPPTOn (encProd encUnary (encProd encBits encValidTopo)) encPrvView
        (fun (k, y, t) => S k y t) ∧
      Negligible fun k =>
        Experiment.advantage
          (prvSimExperiment (PointPermute.scheme family) phiTopo k (S k) (andAdversary k) false)
          (prvSimExperiment (PointPermute.scheme family) phiTopo k (S k) (andAdversary k) true) :=
  h.prvSim_pointPermute Bool encBool andAdversary isPPT_andAdversary

end CslibFrontierTests.Crypto.GarblingPointPermute

end

section

namespace CslibFrontierTests.Crypto.GarblingFreeXORFamily

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability

/-- Four-gate circuit over 3 inputs: gate 0 is `x₀ ∧ x₁` (wire 4), gate 1 is `x₁ ∨ x₂` (wire 5),
gate 2 is `x₀ ⊕ (x₀ ∧ x₁)` (output 0), and gate 3 is `(x₀ ∧ x₁) ⊕ (x₁ ∨ x₂)` (output 1). -/
def circuit₁ : ConventionalCircuit :=
  ⟨3, 2, 4, ![1, 2, 1, 4], ![2, 3, 4, 5], ![(· && ·), (· || ·), xor, xor]⟩

/-- A second circuit with the same topology and XOR positions, swapping AND and OR at gates 0 and
1. -/
def circuit₂ : ConventionalCircuit :=
  ⟨3, 2, 4, ![1, 2, 1, 4], ![2, 3, 4, 5], ![(· || ·), (· && ·), xor, xor]⟩

/-- Both circuits are valid. -/
def validCircuit₁ : ValidCircuit := ⟨circuit₁, by decide⟩

/-- The second circuit is valid too. -/
def validCircuit₂ : ValidCircuit := ⟨circuit₂, by decide⟩

/-- `phiXor` hides non-XOR gate truth tables while preserving topology and XOR flags. -/
example : FreeXOR.phiXor.phi validCircuit₁ = FreeXOR.phiXor.phi validCircuit₂ := by
  simp only [FreeXOR.phiXor, FreeXOR.XorTopology.mk.injEq, phiTopo, validCircuit₁, validCircuit₂,
    circuit₁, circuit₂, ConventionalCircuit.topo, true_and, FreeXOR.isXorGate,
    ← FreeXOR.isXorTable_eq]
  decide

/-- The two circuits themselves are distinct. -/
example : validCircuit₁ ≠ validCircuit₂ := by decide

/-- A polynomial-time toy hash on words: the label XORed with copies of the tweak. -/
def toyHash (x t : List Bool) : List Bool := List.zipWith xor x (t ++ t ++ t)

/-- Fixed coins for `k = 2`: `3` bits for the offset key, then `7 * 4 = 28` bits for the `3 + 4`
wire labels. -/
def coins : List Bool := List.ofFn fun i : Fin 31 => decide (i.val % 3 = 1)

/-- The first circuit garbled at `k = 2` on `coins`. -/
def garbled₁ : Scheme.Garbled := (FreeXOR.scheme toyHash).gb 2 validCircuit₁ coins

/-- The second circuit garbled at `k = 2` on `coins`. -/
def garbled₂ : Scheme.Garbled := (FreeXOR.scheme toyHash).gb 2 validCircuit₂ coins

/-- `garbled₁` is in the support of `garble 2 validCircuit₁`. -/
example :
    garbled₁ ∈ (ProbComp.eval ((FreeXOR.scheme toyHash).garble 2 validCircuit₁)).support :=
  (FreeXOR.scheme toyHash).mem_support_eval_garble_iff.mpr ⟨coins, by decide, rfl⟩

/-- Changing non-XOR truth tables does not change the garbled function bit length. -/
example : garbled₁.fn.length = garbled₂.fn.length := by
  simp only [garbled₁, garbled₂, FreeXOR.scheme, GateGadget.WordGadget.scheme,
    GateGadget.WordGadget.fnWord]
  decide

/-- Encoding, evaluating and decoding `garbled₁` computes the mixed AND/OR/XOR outputs on all
eight 3-bit inputs. -/
example : ∀ x₀ x₁ x₂ : Bool,
    (FreeXOR.scheme toyHash).decode garbled₁.decInfo
      ((FreeXOR.scheme toyHash).evalGarbled garbled₁.fn
        ((FreeXOR.scheme toyHash).encode garbled₁.encInfo [x₀, x₁, x₂])) =
      some [xor x₀ (x₀ && x₁), xor (x₀ && x₁) (x₁ || x₂)] := by
  simp only [garbled₁, FreeXOR.scheme, GateGadget.WordGadget.scheme,
    GateGadget.WordGadget.fnWord, GateGadget.WordGadget.evalWord,
    PointPermute.fnDecoder.decode_enc]
  decide

/-- Every outcome of the randomized garbler at every `k > 0` computes the circuit semantics. -/
example (k : ℕ) (hk : 0 < k) (x₀ x₁ x₂ : Bool) (g : Scheme.Garbled)
    (hg : g ∈ (ProbComp.eval ((FreeXOR.scheme toyHash).garble k validCircuit₁)).support) :
    (FreeXOR.scheme toyHash).decode g.decInfo
      ((FreeXOR.scheme toyHash).evalGarbled g.fn
        ((FreeXOR.scheme toyHash).encode g.encInfo [x₀, x₁, x₂])) =
      some [xor x₀ (x₀ && x₁), xor (x₀ && x₁) (x₁ || x₂)] := by
  rw [FreeXOR.scheme_correct toyHash k hk validCircuit₁ [x₀, x₁, x₂] rfl g hg]
  cases x₀ <;> cases x₁ <;> cases x₂ <;> rfl

/-- The toy hash is computed in polynomial time. -/
theorem toyHash_polyTime : Turing.MultiTapeTM.ComputableInPolyTime
    (fun p : List Bool × List Bool => toyHash p.1 p.2)
    (Cslib.Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBits := by
  polytime [toyHash]

/-- At `k = 2`, the simulator samples `(3 + 4 + 4 · 2) · 4 = 60` coin bits for `validCircuit₁`. -/
example : FreeXOR.simCoinLen 2 (FreeXOR.phiXor.phi validCircuit₁) = 60 := by decide

/-- Fixed simulator coins for `k = 2`. -/
def simCoins : List Bool := List.ofFn fun i : Fin 60 => decide (i.val % 5 = 2)

/-- The simulated view on `simCoins` for output `[true, false]`. -/
def simView : PrvView :=
  FreeXOR.simViewWord toyHash 2 [true, false] (FreeXOR.phiXor.phi validCircuit₁) simCoins

/-- The simulated garbled function matches the real garbled function bit length. -/
example : simView.fn.length = garbled₁.fn.length := by
  simp only [simView, FreeXOR.simViewWord, garbled₁, FreeXOR.scheme,
    GateGadget.WordGadget.scheme, GateGadget.WordGadget.fnWord]
  decide

/-- The simulated view decodes to the output `[true, false]`. -/
example : PointPermute.decodeWord simView.decInfo
    (FreeXOR.evalWord toyHash simView.fn simView.input) = some [true, false] := by
  simp only [simView, FreeXOR.simViewWord, FreeXOR.evalWord, GateGadget.WordGadget.evalWord,
    PointPermute.fnDecoder.decode_enc]
  decide

/-- The query of the stateful `prv.sim` adversary: `validCircuit₁` on `[true, false, true]`. -/
private def query : Query ValidCircuit := ⟨validCircuit₁, [true, false, true]⟩

/-- Stateful guess function: reads the saved bit and the first decoding bit, or `false` on `⊥`. -/
private def advGuess (state : Bool) (view : Option PrvView) : Bool :=
  view.elim false fun v => state && v.decInfo.getD 0 false

/-- A stateful uniform strict PPT `prv.sim` adversary against Free-XOR garbling. -/
private def adversary : ℕ → PrvSimAdversary ValidCircuit Bool := fun _ =>
  ⟨fun () => pure (query, true), fun state view => pure (advGuess state view)⟩

open Turing.MultiTapeTM in
/-- The adversary is uniform strict PPT. -/
private theorem adversary_isPPT : TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit)
    (encSilentOption encPrvView) encBool encBool adversary where
  choose := ComputableInPolyTime.isPPTOn (ComputableInPolyTime.const _)
  guess := ComputableInPolyTime.isPPTOn
    (f := fun ((_, state, view) : ℕ × Bool × Option PrvView) => advGuess state view)
    (by polytime [advGuess])

/-- `validCircuit₁` has 4 gates, so `8 * q = 32 ≤ 2 ^ 5` at parameter `k = 5`. -/
private theorem capacity_adversary {q : Query ValidCircuit} {state : Bool}
    (h : (q, state) ∈ (ProbComp.eval ((adversary 5).choose ())).support) :
    8 * q.fn.val.q ≤ 2 ^ 5 := by
  simp only [adversary, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  decide

/-- At `k = 5`, `prvSimReduction` enters the guarded branch and issues `16` oracle requests (`8` for
each of `validCircuit₁`'s two non-XOR gates). -/
example {State : Type} (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    ∃ result s' transcript,
      (result, s', transcript) ∈
        (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
          (FreeXOR.prvSimReduction toyHash adversary 5 []) (s, [])).support ∧
      transcript.length = 16 := by
  obtain ⟨⟨result, s', transcript⟩, hmem⟩ := PMF.support_nonempty
    (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
      (FreeXOR.prvSimReduction toyHash adversary 5 []) (s, []))
  obtain ⟨q, st, hq, hlen⟩ :=
    FreeXOR.exists_of_mem_support_runWith_prvSimReduction toyHash adversary 5 oracle hmem
  simp only [adversary, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hq
  obtain ⟨rfl, -⟩ := hq
  refine ⟨result, s', transcript, hmem, ?_⟩
  rw [hlen]
  decide

/-- At `k = 5`, the `prv.sim` advantage of `adversary` equals the CCR advantage of
`prvSimReduction`. -/
example :
    Experiment.advantage
        (prvSimExperiment (FreeXOR.scheme toyHash) FreeXOR.phiXor 5 (FreeXOR.simWord toyHash 5)
          (adversary 5) false)
        (prvSimExperiment (FreeXOR.scheme toyHash) FreeXOR.phiXor 5 (FreeXOR.simWord toyHash 5)
          (adversary 5) true) =
    CCR.advantage (CCR.atLevel toyHash 5) CCR.offset CCR.offset
      ((CCR.codec 5).adapt (FreeXOR.prvSimReduction toyHash adversary 5 [])) :=
  FreeXOR.prvSimAdvantage_simWord_eq toyHash adversary 5 fun _ _ h _ => capacity_adversary h

/-- Under circular correlation robustness, `CircularCorrelationRobust.prvSim_freeXOR` gives a PPT
simulator for `adversary` with negligible `prv.sim` advantage over `phiXor`. -/
example {hash : List Bool → List Bool → List Bool} (h : CircularCorrelationRobust hash) :
    ∃ S : ℕ → PrvSimulator FreeXOR.XorTopology,
      IsPPTOn (Cslib.Encoding.encProd Turing.MultiTapeTM.encUnary
        (Cslib.Encoding.encProd Turing.MultiTapeTM.encBits FreeXOR.encXorTopology))
        encPrvView (fun (k, y, φ) => S k y φ) ∧
      Negligible fun k =>
        Experiment.advantage
          (prvSimExperiment (FreeXOR.scheme hash) FreeXOR.phiXor k (S k) (adversary k) false)
          (prvSimExperiment (FreeXOR.scheme hash) FreeXOR.phiXor k (S k) (adversary k) true) :=
  h.prvSim_freeXOR Bool Turing.MultiTapeTM.encBool adversary adversary_isPPT
end CslibFrontierTests.Crypto.GarblingFreeXORFamily

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GarblingHalfGates

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability

/-- `x₀ ⊕ (x₀ ∧ x₁)`: wire `3` is the AND of wires `1` and `2`, and wire `4`, the output, is the
XOR of wires `1` and `3`. -/
def circuit : ConventionalCircuit :=
  ⟨2, 1, 2, ![1, 1], ![2, 3], ![(· && ·), xor]⟩

/-- The circuit is a valid XOR–AND circuit. -/
def xorAndCircuit : XorAndCircuit := ⟨⟨circuit, by decide⟩, by decide⟩

/-- A hash on words: the label XORed with copies of the tweak. -/
def toyHash (x t : List Bool) : List Bool := List.zipWith xor x (t ++ t ++ t)

/-- Fixed coins for `k = 2`: a 3-bit offset key, then two 4-bit input zero labels. -/
def coins : List Bool := List.ofFn fun i : Fin 11 => decide (i.val % 3 = 1)

/-- The circuit garbled at `k = 2` on these coins. -/
def garbled : Scheme.Garbled := (HalfGates.scheme toyHash).gb 2 xorAndCircuit coins

/-- The coins have the length that `Gb` samples, so `garbled` is an outcome of `garble`. -/
example :
    garbled ∈ (ProbComp.eval ((HalfGates.scheme toyHash).garble 2 xorAndCircuit)).support :=
  (HalfGates.scheme toyHash).mem_support_eval_garble_iff.mpr ⟨coins, by decide, rfl⟩

/-- The garbled function has 53 bits: 31 for the framed header `(2, 2, 1, 2)`, then the AND gate's
two 3-bit wire numbers, its AND bit and two 4-bit ciphertexts, and the XOR gate's two wire numbers
and its AND bit, with no ciphertext. -/
example : garbled.fn.length = 31 + (3 + 3 + 1 + 4 + 4) + (3 + 3 + 1) := by
  simp only [garbled, HalfGates.scheme, GateGadget.WordGadget.scheme,
    GateGadget.WordGadget.fnWord]
  decide

/-- Garbling, encoding, evaluating and decoding computes `x₀ ⊕ (x₀ ∧ x₁)` on every input. `Ev`
reads the header through `PointPermute.fnDecoder`, whose body is not exposed; its inverse law
`decode_enc` is. -/
example : ∀ x₀ x₁ : Bool,
    (HalfGates.scheme toyHash).decode garbled.decInfo
      ((HalfGates.scheme toyHash).evalGarbled garbled.fn
        ((HalfGates.scheme toyHash).encode garbled.encInfo [x₀, x₁])) =
      some [xor x₀ (x₀ && x₁)] := by
  simp only [garbled, HalfGates.scheme, GateGadget.WordGadget.scheme,
    GateGadget.WordGadget.fnWord, GateGadget.WordGadget.evalWord,
    PointPermute.fnDecoder.decode_enc]
  decide

/-- `HalfGates.scheme` rejects empty garbled outputs on nonempty decoding tables. -/
example :
    (HalfGates.scheme toyHash).decode [true] [] = none ∧
    (HalfGates.scheme toyHash).decode [true, false] [] = none ∧
    (HalfGates.scheme toyHash).decode [false, true, true, false] [] = none := by
  decide

/-- Every outcome of the randomized garbler, at every `k > 0`, decodes `x₀ ⊕ (x₀ ∧ x₁)`. -/
example (k : ℕ) (hk : 0 < k) (x₀ x₁ : Bool) (g : Scheme.Garbled)
    (hg : g ∈ (ProbComp.eval ((HalfGates.scheme toyHash).garble k xorAndCircuit)).support) :
    (HalfGates.scheme toyHash).decode g.decInfo
      ((HalfGates.scheme toyHash).evalGarbled g.fn
        ((HalfGates.scheme toyHash).encode g.encInfo [x₀, x₁])) =
      some [xor x₀ (x₀ && x₁)] := by
  rw [HalfGates.scheme_correct toyHash k hk xorAndCircuit [x₀, x₁] rfl g hg]
  cases x₀ <;> cases x₁ <;> rfl

/-- The toy hash is computed in polynomial time. -/
theorem toyHash_polyTime : Turing.MultiTapeTM.ComputableInPolyTime
    (fun p : List Bool × List Bool => toyHash p.1 p.2)
    (Cslib.Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBits := by
  have hp := Turing.MultiTapeTM.ComputableInPolyTime.id'
    (encIn := Cslib.Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  exact Turing.MultiTapeTM.ComputableInPolyTime.bitsZipWithInput xor hp.fst'
    ((hp.snd'.bitsAppend hp.snd').bitsAppend hp.snd')

/-- The simulator samples two input labels and two labels for the AND gate, at `k = 2`. -/
example : HalfGates.simCoinLen 2 circuit = 16 := by decide

/-- Fixed coins for the simulator at `k = 2`. -/
def simCoins : List Bool := List.ofFn fun i : Fin 16 => decide (i.val % 3 = 2)

/-- The simulated view of the output `[true]` on these coins. -/
def simView : PrvView := HalfGates.simViewWord toyHash 2 [true] circuit simCoins

/-- The simulated garbled function has the layout of the real one: 53 bits. -/
example : simView.fn.length = garbled.fn.length := by
  simp only [simView, HalfGates.simViewWord, garbled, HalfGates.scheme,
    GateGadget.WordGadget.scheme, GateGadget.WordGadget.fnWord]
  decide

/-- The simulated view decodes to the output it was given, by computation. -/
example : PointPermute.decodeWord simView.decInfo
    (HalfGates.evalWord toyHash simView.fn simView.input) = some [true] := by
  simp only [simView, HalfGates.simViewWord, HalfGates.evalWord, GateGadget.WordGadget.evalWord,
    PointPermute.fnDecoder.decode_enc]
  decide

/- ### The privacy reduction -/

/-- The query of the adversary below: the circuit `x₀ ⊕ (x₀ ∧ x₁)` on the input `(1, 1)`. -/
def query : Query XorAndCircuit := ⟨xorAndCircuit, [true, true]⟩

/-- A `prv.sim` adversary at every parameter: it chooses `query`, keeps no state, and guesses the
first decoding bit of the view it receives, or `false` on `⊥`. -/
def adversary : ℕ → PrvSimAdversary XorAndCircuit Unit := fun _ =>
  ⟨fun () => pure (query, ()), fun () view =>
    pure ((view.getD ⟨[], [], []⟩).decInfo.getD 0 false)⟩

open Turing.MultiTapeTM in
/-- The adversary is uniform strict PPT: its choice is a constant, and its guess reads one bit of
the encoded view. -/
theorem adversary_isPPT : TwoStage.IsPPT encUnit (encQuery XorAndCircuit encXorAndCircuit)
    (encSilentOption encPrvView) encBool encUnit adversary where
  choose := (ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
    (encOut := encProd (encQuery XorAndCircuit encXorAndCircuit) encUnit) (query, ())).isPPTOn
  guess := by
    have hview := (ComputableInPolyTime.optionGetD encPrvView).comp
      ((ComputableInPolyTime.snd encUnary (encProd encUnit (encSilentOption encPrvView))).snd'.prod
        (ComputableInPolyTime.const (encIn := encProd encUnary (encProd encUnit
          (encSilentOption encPrvView))) (encOut := encPrvView) ⟨[], [], []⟩))
    exact (ComputableInPolyTime.bitsGetDWithInput (encPrvView_decInfo_polyTime hview)
      (ComputableInPolyTime.const 0) false).isPPTOn

/-- The adversary's circuit has two gates, so at `k = 2` its four slots fit the `2 ^ 2` tweaks. -/
theorem capacity_adversary {q : Query XorAndCircuit} {state : Unit}
    (h : (q, state) ∈ (ProbComp.eval ((adversary 2).choose ())).support) :
    2 * q.fn.circuit.q ≤ 2 ^ 2 := by
  simp only [adversary, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  decide

/-- **The exact identity at `k = 2`.** The `prv.sim` advantage of the adversary against the
simulator, with the toy hash, equals the CCR advantage of the reduction at level `2`. -/
example :
    Experiment.advantage
        (prvSimExperiment (HalfGates.scheme toyHash) (SideInfo.circ (HalfGates.scheme toyHash)) 2
          (HalfGates.simWord toyHash 2) (adversary 2) false)
        (prvSimExperiment (HalfGates.scheme toyHash) (SideInfo.circ (HalfGates.scheme toyHash)) 2
          (HalfGates.simWord toyHash 2) (adversary 2) true) =
    CCR.advantage (CCR.atLevel toyHash 2) CCR.offset CCR.offset
      ((CCR.codec 2).adapt (HalfGates.prvSimReduction toyHash adversary 2 [])) :=
  HalfGates.prvSimAdvantage_simWord_eq toyHash adversary 2 fun _ _ h _ => capacity_adversary h

/-- Under circular correlation robustness of a hash family, the adversary's advantage against the
simulator is negligible. -/
example {hash : List Bool → List Bool → List Bool} (h : CircularCorrelationRobust hash) :
    Negligible fun k =>
      Experiment.advantage
        (prvSimExperiment (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash)) k
          (HalfGates.simWord hash k) (adversary k) false)
        (prvSimExperiment (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash)) k
          (HalfGates.simWord hash k) (adversary k) true) :=
  h.negligible_prvSimAdvantage_simWord adversary_isPPT

end CslibFrontierTests.Crypto.GarblingHalfGates

end

section

namespace CslibFrontierTests.Crypto.GarblingInverters

open Cslib Cslib.Crypto Cslib.Crypto.Garbling

/-- A 3-input, 1-output, 2-gate circuit: gate 0 (`wire 4`) computes `x₁ ∧ x₂`, and gate 1
(`wire 5`, the output wire) computes `x₂ ⊕ wire 4`. -/
def sampleCircuit : ConventionalCircuit where
  n := 3
  m := 1
  q := 2
  A := ![1, 2]
  B := ![2, 4]
  G i := if i.val = 0 then (· && ·) else xor

/-- A second 3-input, 1-output, 2-gate circuit with the same shape `(3, 1, 2)` as `sampleCircuit`
but different wiring: gate 0 reads wires `(1, 3)` instead of `(1, 2)`. -/
def sampleCircuit' : ConventionalCircuit where
  n := 3
  m := 1
  q := 2
  A := ![1, 2]
  B := ![3, 4]
  G i := if i.val = 0 then (· && ·) else xor

/-- A third circuit sharing the topology of `sampleCircuit` but replacing gate 0 with `||`. -/
def sampleCircuitSameTopo : ConventionalCircuit where
  n := 3
  m := 1
  q := 2
  A := ![1, 2]
  B := ![2, 4]
  G i := if i.val = 0 then (· || ·) else xor

theorem sampleCircuit_isValid : sampleCircuit.IsValid := by decide
theorem sampleCircuit'_isValid : sampleCircuit'.IsValid := by decide
theorem sampleCircuitSameTopo_isValid : sampleCircuitSameTopo.IsValid := by decide

/-- Bundled valid circuits for side-information and inverter checks. -/
def sampleValidCircuit : ValidCircuit := ⟨sampleCircuit, sampleCircuit_isValid⟩

/-- Second bundled valid circuit with the same shape `(3, 1, 2)` but different wiring. -/
def sampleValidCircuit' : ValidCircuit := ⟨sampleCircuit', sampleCircuit'_isValid⟩

/-- Third bundled valid circuit with the same topology as `sampleValidCircuit`. -/
def sampleValidCircuitSameTopo : ValidCircuit :=
  ⟨sampleCircuitSameTopo, sampleCircuitSameTopo_isValid⟩

example : sampleCircuit.evalCirc [true, true, false] = [false] := by decide
example : sampleCircuit.evalCirc [false, true, false] = [true] := by decide

example : phiSize.phi sampleValidCircuit = phiSize.phi sampleValidCircuit' ∧
    phiTopo.phi sampleValidCircuit ≠ phiTopo.phi sampleValidCircuit' := by
  decide

example : phiTopo.phi sampleValidCircuit = phiTopo.phi sampleValidCircuitSameTopo ∧
    phiCirc.phi sampleValidCircuit ≠ phiCirc.phi sampleValidCircuitSameTopo := by
  decide

example :
    let t := phiTopo.phi sampleValidCircuit
    let q := mTopo t [true]
    phiTopo.phi q.fn = t ∧ q.input = [false, false, false] ∧
      q.fn.val.evalCirc q.input = [true] := by
  decide

example :
    let s := phiSize.phi sampleValidCircuit
    let q := mSize s [true]
    phiSize.phi q.fn = s ∧ q.input = [false, false, false] ∧
      q.fn.val.evalCirc q.input = [true] := by
  decide

/-- A concrete circuit scheme over `ValidCircuit` with semantics `evalCirc`. -/
def plainCircuitScheme : Scheme ValidCircuit where
  inLen f := f.val.n
  outLen f := f.val.m
  size f := f.val.q
  ev f x := f.val.evalCirc x
  coinLen _ _ _ _ := 0
  gb _ f _ := ⟨[], [], List.replicate f.val.m false⟩
  encode _ x := x
  evalGarbled _ x := x
  decode d y := if y.length = d.length then some y else none

theorem plainCircuitScheme_isCircuitScheme : plainCircuitScheme.IsCircuitScheme :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩

example :
    prvIndValid plainCircuitScheme phiSize
      ⟨⟨sampleValidCircuit, [false, true, false]⟩,
        ⟨sampleValidCircuit', [false, true, false]⟩⟩ := by
  decide

example :
    ¬ prvIndValid plainCircuitScheme phiTopo
      ⟨⟨sampleValidCircuit, [false, true, false]⟩,
        ⟨sampleValidCircuit', [false, true, false]⟩⟩ := by
  decide

/-- A stateful `Prv1Simulator` for `plainCircuitScheme` under `phiTopo`. -/
def samplePrv1Simulator : Prv1Simulator ValidTopo ValidTopo where
  garble t := pure (⟨[], List.replicate t.val.m false⟩, t)
  input _ y := pure y

section
set_option linter.hashCommand false

/--
info: 'Cslib.Crypto.Garbling.phiTopo_isInverter' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms phiTopo_isInverter

/-- info: 'Cslib.Crypto.Garbling.phiCirc_isInverter' does not depend on any axioms -/
#guard_msgs in
#print axioms phiCirc_isInverter

end

end CslibFrontierTests.Crypto.GarblingInverters

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GarblingCircuitInvertersPPT

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability Turing.MultiTapeTM

/- ## Concrete circuits, shapes, and encodings -/

private def sampleCircuitA : ConventionalCircuit where
  n := 3
  m := 1
  q := 2
  A := ![1, 2]
  B := ![2, 4]
  G i := if i.val = 0 then (· && ·) else xor

private def sampleCircuitB : ConventionalCircuit where
  n := 3
  m := 1
  q := 2
  A := ![1, 2]
  B := ![3, 4]
  G i := if i.val = 0 then (· && ·) else xor

private def smallCircuit : ConventionalCircuit where
  n := 2
  m := 1
  q := 1
  A := ![1]
  B := ![2]
  G _ := (· && ·)

private theorem sampleCircuitA_isValid : sampleCircuitA.IsValid := by decide
private theorem sampleCircuitB_isValid : sampleCircuitB.IsValid := by decide
private theorem smallCircuit_isValid : smallCircuit.IsValid := by decide

def validA : ValidCircuit := ⟨sampleCircuitA, sampleCircuitA_isValid⟩
def validB : ValidCircuit := ⟨sampleCircuitB, sampleCircuitB_isValid⟩
def validSmall : ValidCircuit := ⟨smallCircuit, smallCircuit_isValid⟩

/-- Two circuits with identical shape `(3, 1, 2)` share `encValidShape` after `phiSize.phi`
even though their topologies and encodings differ, while a `(2, 1, 1)` circuit has a distinct
encoded shape. -/
theorem phiSize_same_and_distinct :
    encValidShape (phiSize.phi validA) = encValidShape (phiSize.phi validB) ∧
      encValidTopo (phiTopo.phi validA) ≠ encValidTopo (phiTopo.phi validB) ∧
      encValidShape (phiSize.phi validA) ≠ encValidShape (phiSize.phi validSmall) := by
  refine ⟨by rw [encValidShape_apply, encValidShape_apply]; rfl, ?_, ?_⟩
  · intro h
    have h' : phiTopo.phi validA = phiTopo.phi validB := encValidTopo.injective h
    have heq : (phiTopo.phi validA).val.gateList = (phiTopo.phi validB).val.gateList :=
      congrArg (fun t : ValidTopo => t.val.gateList) h'
    exact absurd heq (by decide)
  · intro h
    have h' : phiSize.phi validA = phiSize.phi validSmall := encValidShape.injective h
    have heq : (phiSize.phi validA).n = (phiSize.phi validSmall).n :=
      congrArg ValidShape.n h'
    exact absurd heq (by decide)

/- ## Strict polynomial-time & PPT certificates instantiated -/

/-- A concrete circuit garbling scheme over `ValidCircuit`. -/
def plainCircuitScheme : Scheme ValidCircuit where
  inLen f := f.val.n
  outLen f := f.val.m
  size f := f.val.q
  ev f x := f.val.evalCirc x
  coinLen _ _ _ _ := 0
  gb _ f _ := ⟨[], [], List.replicate f.val.m false⟩
  encode _ x := x
  evalGarbled _ x := x
  decode d y := if y.length = d.length then some y else none

theorem plainCircuitScheme_isCircuitScheme : plainCircuitScheme.IsCircuitScheme :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩

theorem mTopo_mSize_concrete_roundtrip :
    let t := phiTopo.phi validA
    let s := phiSize.phi validA
    (mTopo t [true]).fn.val.evalCirc (mTopo t [true]).input = [true] ∧
      (mSize s [true]).fn.val.evalCirc (mSize s [true]).input = [true] ∧
      phiTopo.phi (mTopoInv t) = t ∧
      phiSize.phi (mSizeInv s) = s := by
  decide

/- ## Negative validity and boundary checks -/

/-- A topology with `n = 1 < 2` fails `Topo.IsValid`: the canonical `sizeTopo` wiring `A = 1,
B = 2` would read an output/gate wire as an input wire. -/
private def oneInputTopo : Topo where
  n := 1
  m := 1
  q := 1
  A := ![1]
  B := ![2]

theorem oneInputTopo_not_valid : ¬ oneInputTopo.IsValid := by decide

/-- A topology with `q < m` fails `Topo.IsValid`, and `mTopoGates` cannot produce a `2`-bit
output `y = [true, false]` from a `1`-gate circuit (`evalCirc` returns only `1` bit). -/
private def tooFewGatesTopo : Topo where
  n := 2
  m := 2
  q := 1
  A := ![1]
  B := ![2]

theorem tooFewGates_not_valid_and_inversion_fails :
    ¬ tooFewGatesTopo.IsValid ∧
      (ofTopo tooFewGatesTopo (mTopoGates tooFewGatesTopo [true, false])).evalCirc [false, false] ≠
        [true, false] := by
  decide

/-- When the target string `y` does not have length `t.m`, `mTopo` does not invert to `y`. -/
theorem mTopo_wrong_output_length_fails :
    (mTopo (phiTopo.phi validA) [true, false]).fn.val.evalCirc
      (mTopo (phiTopo.phi validA) [true, false]).input ≠ [true, false] := by
  decide

/-- A topology feeding an output wire into a subsequent gate fails `Topo.IsValid`
(`B_le_n_add_q_sub_m` violated). -/
private def outputFedIntoGateTopo : Topo where
  n := 2
  m := 2
  q := 2
  A := ![1, 2]
  B := ![2, 3]

theorem outputFedIntoGateTopo_not_valid : ¬ outputFedIntoGateTopo.IsValid := by decide

end CslibFrontierTests.Crypto.GarblingCircuitInvertersPPT

end

section

namespace CslibFrontierTests.GarblingSizeLowerBound

open Cslib Cslib.Probability.PMF Cslib.Crypto.Garbling

/-- The law of a key `K` and a hidden value `X`, uniform and independent. It is both the real
probability space, on which the observation is `K`, the hidden value is `X` and the garbled
material is the pad `G = X + K`, and the simulated law of `(K, X)`. -/
noncomputable def padIdeal (m : ℕ) : PMF (BitString m × BitString m) :=
  (uniformOfFintype (BitString m)).bind fun k => (uniformOfFintype (BitString m)).map (k, ·)

theorem conditionalEntropy_padIdeal (m : ℕ) : conditionalEntropy (padIdeal m) = m := by
  rw [padIdeal, conditionalEntropy_bind_pair, entropy_uniform, ← Finset.sum_mul, sum_toReal,
    one_mul, BitString.logb_card]

/-- The pad `G = X + K` of a key `K` and a hidden value `X`. -/
def pad {m : ℕ} (kx : BitString m × BitString m) : BitString m := kx.2 + kx.1

/-- Removing the key recovers the hidden value. -/
def unpad {m : ℕ} (kg : BitString m × BitString m) : BitString m := kg.2 + kg.1

theorem unpad_pad {m : ℕ} (kx : BitString m × BitString m) : unpad (kx.1, pad kx) = kx.2 := by
  funext i
  simp only [unpad, pad, Pi.add_apply]
  cases kx.1 i <;> cases kx.2 i <;> decide

theorem decodingError_pad (m : ℕ) :
    (padIdeal m).toOuterMeasure {kx | unpad (kx.1, pad kx) ≠ kx.2} = 0 := by
  simp [unpad_pad]

-- The size bound for the one-time pad, on the space of key and hidden value: every slack term
-- vanishes and the bound is `m ≤ m`.
example (m : ℕ) : (m : ℝ) - 0 * Real.logb 2 (Fintype.card (BitString m)) -
    condEntropyModulus 0 -
      (Real.binEntropy ((padIdeal m).toOuterMeasure {kx | unpad (kx.1, pad kx) ≠ kx.2}).toReal /
          Real.log 2 +
        ((padIdeal m).toOuterMeasure {kx | unpad (kx.1, pad kx) ≠ kx.2}).toReal *
          Real.logb 2 (Fintype.card (BitString m) - 1)) ≤ m :=
  sub_le_bitLength_of_recover (padIdeal m) Prod.fst Prod.snd pad (padIdeal m) unpad
    (by rw [show (fun kx : BitString m × BitString m => (kx.1, kx.2)) = id from rfl, PMF.map_id,
      dist_self]) (conditionalEntropy_padIdeal m).symm.le

-- With no decoding error and no distance, the slack is zero.
example (m : ℕ) : (m : ℝ) - 0 * Real.logb 2 (Fintype.card (BitString m)) -
    condEntropyModulus 0 -
      (Real.binEntropy ((padIdeal m).toOuterMeasure {kx | unpad (kx.1, pad kx) ≠ kx.2}).toReal /
          Real.log 2 +
        ((padIdeal m).toOuterMeasure {kx | unpad (kx.1, pad kx) ≠ kx.2}).toReal *
          Real.logb 2 (Fintype.card (BitString m) - 1)) = m := by
  rw [decodingError_pad]
  simp

-- A deterministic joint law has zero conditional entropy, so the MAP guess never errs.
example (y x : Bool) :
    ((PMF.pure (y, x)).toOuterMeasure
      {z | maxPosteriorGuess (PMF.pure (y, x)) z.1 ≠ z.2}).toReal ≤ 0 := by
  have h := errorProb_maxPosteriorGuess_le_log_two_mul (PMF.pure (y, x))
  have h0 : conditionalEntropy (PMF.pure (y, x)) = 0 := by
    simp [conditionalEntropy]
  rwa [h0, mul_zero] at h

-- Continuity for a point mass against the uniform bit, whose conditional entropies are `0` and `1`.
example :
    |conditionalEntropy (PMF.pure ((), false)) -
        conditionalEntropy ((uniformOfFintype Bool).map ((), ·))| ≤
      1 * Real.logb 2 (Fintype.card Bool) + condEntropyModulus 1 :=
  abs_conditionalEntropy_sub_le (dist_le_one _ _)

-- The same pair of laws, extended by a constant third component, for mutual information.
example :
    |condMutualInfo (PMF.pure ((), false, ())) -
        condMutualInfo ((uniformOfFintype Bool).map ((), ·, ()))| ≤
      1 * Real.logb 2 (Fintype.card Bool) + 2 * condEntropyModulus 1 :=
  abs_condMutualInfo_sub_le (dist_le_one _ _)

end CslibFrontierTests.GarblingSizeLowerBound

end

section

namespace CslibFrontierTests.MPCBMR90

open Cslib.Circuits
open Cslib.Crypto.Protocols.MPC

/-- Non-constant toy keyed function over `Fin 2 → ZMod 2` for executable `decide` checks. -/
private def toyPRF {nIn nOut s : ℕ} {τ : Circuit.Topology nIn nOut s} (n : ℕ) :
    BMR90PRF n 2 τ :=
  fun key inp idx =>
    let ⟨⟨g, colour⟩, arg⟩ := inp.slot
    let gBit : ZMod 2 := if g.val % 2 = 0 then 1 else 0
    let cBit : ZMod 2 := if colour arg then 1 else 0
    let aBit : ZMod 2 := if arg.val = 0 then 0 else 1
    let tBit : ZMod 2 := match inp.target with
      | none => 1
      | some j => if j.val = idx.val then 0 else 1
    let kIdx : Fin 2 := ⟨(idx.val + arg.val) % 2, Nat.mod_lt _ (by decide)⟩
    key kIdx + gBit + cBit + aBit + tBit

/-- Toy wire seeds varying across parties, wires, and colours. -/
private def toySeeds (n nIn s : ℕ) : BMR90WireSeeds n 2 nIn s :=
  fun p idx =>
    let (i, w, c) := p
    let wBit : ZMod 2 := if w.toNat % 2 = idx.val then 1 else 0
    let iBit : ZMod 2 := if i.val = idx.val then 1 else 0
    let cBit : ZMod 2 := if c then 1 else 0
    wBit + iBit + cBit + 1

/-- Non-trivial wire mask shares varying across parties and wires. -/
private def toyMasks (n nIn s : ℕ) : BMR90MaskShares n nIn s :=
  fun i w => xor (decide (i.val = 0)) (decide (w.toNat % 2 = 1))

/-- Witness circuit computing `(x 0 && x 1) || !(x 2)` over `Boolean.signature`. -/
private def bmr90WitnessCircuit : Circuit Boolean.signature 3 1 :=
  ⟨((Program.empty.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 1]⟩).gate
      ⟨Boolean.Op.not, ![Wire.input 2]⟩).gate
      ⟨Boolean.Op.or, ![Wire.gate 0, Wire.gate 1]⟩,
    ![Wire.gate 2]⟩

/-- Same-wire fan-out boundary circuit: binary `.and` gate with `left = right = .input 0`. -/
private def bmr90SameWireCircuit : Circuit Boolean.signature 1 1 :=
  ⟨Program.empty.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 0]⟩, ![Wire.gate 0]⟩

-- Exhaustive executable `decide` check for `bmr90GarbleWith` and `bmr90SlotPRF` over all inputs.
example : ∀ b0 b1 b2 : Bool,
    (bmr90GarbleWith bmr90WitnessCircuit Boolean.interpretation (toyPRF 3)
      (toySeeds 3 3 3) (toyMasks 3 3 3)).run (bmr90SlotPRF (toyPRF 3)) id ![b0, b1, b2] =
      ![(b0 && b1) || !b2] := by
  decide

-- Concrete `BMR90PRFInput` cardinality on `bmr90WitnessCircuit`:
-- `(4 * 2 + 2 * 1 + 4 * 2) * 4 = 72`.
example : Fintype.card (BMR90PRFInput bmr90WitnessCircuit.topology 3) = 72 := by
  decide

-- Same-wire fan-out assigns distinct `BMR90PRFInput` slots and distinct `toyPRF` outputs.
example :
    ({ slot := ⟨⟨(0 : Fin 1), fun _ => false⟩, (0 : Fin 2)⟩, target := some 0 } :
      BMR90PRFInput bmr90SameWireCircuit.topology 3) ≠
    { slot := ⟨⟨(0 : Fin 1), fun _ => false⟩, (1 : Fin 2)⟩, target := some 0 } ∧
    toyPRF (τ := bmr90SameWireCircuit.topology) 3 (fun _ => 1)
      { slot := ⟨⟨(0 : Fin 1), fun _ => false⟩, (0 : Fin 2)⟩, target := some 0 } ≠
    toyPRF (τ := bmr90SameWireCircuit.topology) 3 (fun _ => 1)
      { slot := ⟨⟨(0 : Fin 1), fun _ => false⟩, (1 : Fin 2)⟩, target := some 0 } :=
  ⟨fun h => absurd (congrArg (fun p => p.slot.snd.val) h) (by decide), by decide⟩

end CslibFrontierTests.MPCBMR90

end
