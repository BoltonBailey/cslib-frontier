/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Privacy
public import CslibFrontier.Crypto.Primitives.Garbling.Games
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Efficient
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# The simulator of half-gates garbling

The privacy simulator `HalfGates.simulate` of
`CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Privacy`, written on words, for the scheme
`HalfGates.scheme hash` with the side information `Φ_circ`, which reveals the circuit itself
(`SideInfo.circ`). The simulator `simWord hash k y f` sees the parameter `k`, the output `y` and
the XOR–AND circuit `f`. It samples a uniform `(k + 2)`-bit label for each of the `n` input wires
and two for each AND gate, and writes the view `(F, X, d)` (`simViewWord`): `F` has the layout of
the real garbled function, with the two labels of each AND gate as its ciphertexts; `X` lists the
input labels; and `d` makes the evaluated output labels decode to `y`, by running `Ev` on `(F, X)`.
The labels of AND gate `g` are those numbered `n + 2 a` and `n + 2 a + 1`, where `a` is the number
of AND gates before `g` (`andRank`), so the coins are used without gaps.

The words written are those of the typed simulated view `simulateWith` of `toCircuit f`, with the
input labels and the table read from the coins, and the coins give uniform input labels and a
uniform table. So the simulator's output law is the typed simulator's (`eval_simWord`). Every view
it writes for an output of `m` bits decodes to that output
(`decodeWord_evalWord_simViewWord`), and the simulator is PPT whenever the hash is computed in
polynomial time (`isPPTOn_simWord`).

## Main definitions

* `Cslib.Crypto.Garbling.HalfGates.viewWord`: the words `(F, X, d)` of a typed view.
* `Cslib.Crypto.Garbling.HalfGates.simViewWord`, `Cslib.Crypto.Garbling.HalfGates.simWord`: the
  simulated view on given coins, and the simulator.

## Main results

* `Cslib.Crypto.Garbling.HalfGates.eval_simWord`: the simulator samples the words of the typed
  simulator's view.
* `Cslib.Crypto.Garbling.HalfGates.decodeWord_evalWord_simViewWord`: simulated views decode to the
  output.
* `Cslib.Crypto.Garbling.HalfGates.isPPTOn_simWord`: the simulator is PPT.

## References

* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling.HalfGates

open Cslib.Circuits Probability GateGadget

/-! ### The simulated view -/

/-- The number of AND gates among the first `g` gates of `f`. -/
@[expose] def andRank (f : ConventionalCircuit) (g : ℕ) : ℕ :=
  ((List.ofFn fun g' : Fin f.q => f.G g' true true).take g).count true

/-- The number of coins of the simulator at parameter `k` for `f`: one label for each input, then
two for each AND gate. -/
@[expose] def simCoinLen (k : ℕ) (f : ConventionalCircuit) : ℕ :=
  (f.n + 2 * andRank f f.q) * (k + 2)

/-- The block of gate `g` of the simulated garbled function: the numbers of its argument wires as
`w`-bit numbers, its AND bit, and for an AND gate the labels `n + 2 a` and `n + 2 a + 1` of the
coins, `a` the number of AND gates before it. -/
@[expose] def simGateWord (k w : ℕ) (f : ConventionalCircuit) (coins : List Bool) (g : Fin f.q) :
    List Bool :=
  BitString.lowBits w (f.A g) ++ BitString.lowBits w (f.B g) ++ [f.G g true true] ++
    if f.G g true true then
      BitString.listRow (k + 2) (f.n + 2 * andRank f g) coins ++
        BitString.listRow (k + 2) (f.n + 2 * andRank f g + 1) coins
    else []

variable (hash : List Bool → List Bool → List Bool)

/-- The simulated view `(F, X, d)` at parameter `k` for the output `y` and the circuit `f`, on the
simulator's coins: the garbled function with the header and gates of `f` and the ciphertexts read
from the coins, the input labels read from the coins, and the decoding bits that make the colours
of the output labels that `Ev` computes from `F` and `X` decode to `y` when `y` has `m` bits. -/
@[expose] def simViewWord (k : ℕ) (y : List Bool) (f : ConventionalCircuit) (coins : List Bool) :
    PrvView :=
  let F := PointPermute.encFn ((k, f.n, f.m, f.q), (List.ofFn fun g =>
    simGateWord k (PointPermute.wireWidth f.n f.q) f coins g).flatten)
  let X := (List.ofFn fun i : Fin f.n => BitString.listRow (k + 2) i coins).flatten
  ⟨F, X, List.ofFn fun o : Fin f.m =>
    colourWord k (BitString.listRow (k + 2) o (evalWord hash F X)) ^^ y.getD o false⟩

/-- **The simulator** `S(1^k, y, f)` of half-gates garbling with the side information `Φ_circ`:
sample the coins and write the simulated view. -/
noncomputable def simWord (k : ℕ) (y : List Bool) (f : XorAndCircuit) : ProbComp PrvView := do
  let coins ← BitString.sampleList (simCoinLen k f.circuit)
  return simViewWord hash k y f.circuit coins

/-- The words `(F, X, d)` of a typed view at parameter `k`: the garbled function of its table, the
words of its input labels in order, and its decoding bits. -/
@[expose] def viewWord {n m : ℕ} (k : ℕ) (C : Circuit signature n m)
    (V : View C (BitString (k + 1))) : PrvView where
  fn := encodeFn k C V.table
  input := (List.ofFn fun i => labelBits (V.input i)).flatten
  decInfo := List.ofFn V.decoding

/-! ### The simulator's coins -/

/-- A slot of `toCircuit f` is an AND gate of `f`. -/
private theorem op_toCircuit_eq_and_iff (f : XorAndCircuit) (g : Fin (toCircuit f).size) :
    op (toCircuit f) g = .and ↔ f.circuit.G (g.cast (size_toCircuit f)) true true = true := by
  rw [op_toCircuit, opOf]
  cases f.circuit.G (g.cast (size_toCircuit f)) true true <;> simp

/-- The position of the label of a slot among the simulator's coins. -/
private noncomputable def slotIndex (f : XorAndCircuit) (p : Slot (toCircuit f)) : ℕ :=
  f.circuit.n + 2 * andRank f.circuit p.gate + p.2.toNat

/-- The input labels read from the simulator's coins. -/
private def simInputLabels {n : ℕ} (k : ℕ) (coins : List Bool) (i : Fin n) :
    BitString (k + 1) × Bool :=
  labelOfWord k (BitString.listRow (k + 2) i coins)

/-- The table read from the simulator's coins. -/
private noncomputable def simTable (k : ℕ) (f : XorAndCircuit) (coins : List Bool)
    (p : Slot (toCircuit f)) :
    BitString (k + 1) × Bool :=
  labelOfWord k (BitString.listRow (k + 2) (slotIndex f p) coins)

/-- **The simulator's coins are uniform labels.** The input labels and the table read from
uniform coins are uniform and independent. -/
private theorem uniformList_map_simCoins (k : ℕ) (f : XorAndCircuit) :
    (BitString.uniformList (simCoinLen k f.circuit)).map
        (fun coins => ((simInputLabels k coins : Fin f.circuit.n → _), simTable k f coins)) =
      PMF.uniformOfFintype ((Fin f.circuit.n → BitString (k + 1) × Bool) ×
        (Slot (toCircuit f) → BitString (k + 1) × Bool)) := by
  let eB : Bool ≃ Fin 2 :=
    ⟨fun s => ⟨s.toNat, Bool.toNat_lt s⟩, fun i => decide (i.val = 1),
      fun s => by cases s <;> rfl, fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl⟩
  have h := PointPermute.uniformList_map_ofFn_rankedCoins (fun g => f.circuit.G g true true) true
    (size_toCircuit f) (op_toCircuit_eq_and_iff f) f.circuit.n 2 k (Equiv.refl _)
    ((Equiv.refl _).prodCongr eB)
  simp only [Equiv.refl_apply, Equiv.prodCongr_apply] at h
  exact h

/-! ### The simulated view is the typed simulator's -/

/-- Gate `g` of the typed simulated table, as a word, is `simGateWord`. -/
private theorem encodeGate_simTable (k : ℕ) (f : XorAndCircuit) (coins : List Bool)
    (g : Fin (toCircuit f).size) :
    encodeGate k (PointPermute.wireWidth f.circuit.n (toCircuit f).size) (toCircuit f)
        (simTable k f coins) g =
      simGateWord k (PointPermute.wireWidth f.circuit.n f.circuit.q) f.circuit coins
        (g.cast (size_toCircuit f)) := by
  rw [encodeGate_toCircuit]
  simp only [simGateWord]
  cases hG : f.circuit.G (g.cast (size_toCircuit f)) true true
  · have hop : ¬ op (toCircuit f) g = .and := by
      rw [op_toCircuit_eq_and_iff, hG]
      simp
    rw [dite_eq_right hop]
    rfl
  · have hop : op (toCircuit f) g = .and := (op_toCircuit_eq_and_iff f g).mpr hG
    rw [dite_eq_left hop]
    simp only [simTable, slotIndex, Slot.gate, Bool.toNat_false, Bool.toNat_true, Nat.add_zero,
      labelBits_labelOfWord (BitString.length_listRow _ _ _), Fin.val_cast,
      ↓reduceIte]

/-- On the simulator's coins, the evaluated labels are a fixed point of an evaluation round. -/
private theorem evalStep_evalLabels {n m : ℕ} {K T : Type} [AddCommGroup K]
    (C : Circuit signature n m) (H : K × Bool → T → K × Bool) (tw : Slot C → T)
    (ct : Slot C → K × Bool) (X : Fin n → K × Bool) (w : Wire n C.size) :
    evalStep C H tw ct X (evalLabels C H tw ct X) w = evalLabels C H tw ct X w :=
  congrFun ((isLocal_evalStep_const C H tw ct X).isFixed_iterate 0) w

/-- **The simulated view is the typed simulator's.** For every XOR–AND circuit `f`, the simulated
view for `f` and the output `y` is the words of the typed simulated view of `toCircuit f`, with the
input labels and the table read from the coins. -/
private theorem simViewWord_eq (k : ℕ) (f : XorAndCircuit) (y coins : List Bool) :
    simViewWord hash k y f.circuit coins = viewWord k (toCircuit f)
      (simulateWith (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k)
        (BitString.ofList f.circuit.m y) (simInputLabels k coins) (simTable k f coins)) := by
  have hF : PointPermute.encFn ((k, f.circuit.n, f.circuit.m, f.circuit.q), (List.ofFn fun g =>
      simGateWord k (PointPermute.wireWidth f.circuit.n f.circuit.q) f.circuit coins g).flatten) =
      encodeFn k (toCircuit f) (simTable k f coins) :=
    PointPermute.encFn_ofFn_eq_of_gate_eq (size_toCircuit f) _ _ (encodeGate_simTable k f coins)
  have hX : (List.ofFn fun i : Fin f.circuit.n => BitString.listRow (k + 2) i coins).flatten =
      (List.ofFn fun i : Fin f.circuit.n =>
        labelBits (simInputLabels k coins i)).flatten := by
    simp only [simInputLabels, labelBits_labelOfWord (BitString.length_listRow _ _ _)]
  simp only [simViewWord, viewWord, simulateWith, PrvView.mk.injEq]
  refine ⟨hF, hX, ?_⟩
  rw [hF, hX, evalWord_encodeFn hash k f _ _ _
    (evalStep_evalLabels _ (CCR.atLevel hash k) (slotTweak _ k) _ _)]
  congr 1
  funext o
  rw [BitString.listRow_flatten_ofFn _ (fun _ => length_labelBits _),
    colourWord_labelBits]
  rfl

/-- **The simulator samples the typed simulator's view.** For every XOR–AND circuit `f` and output
`y`, the simulator on `f` samples the words of the typed simulator's view of `toCircuit f`. -/
theorem eval_simWord (k : ℕ) (f : XorAndCircuit) (y : List Bool) :
    ProbComp.eval (simWord hash k y f) =
      (ProbComp.eval (simulate (toCircuit f) (CCR.atLevel hash k) (slotTweak _ k)
        (BitString.ofList f.circuit.m y))).map (viewWord k _) :=
  PointPermute.eval_sampleList_map_eq_map_uniform
    (fun coins => (simInputLabels k coins, simTable k f coins))
    (uniformList_map_simCoins k f) (simViewWord_eq hash k f y)

/-- **Simulated views decode to the output.** For every XOR–AND circuit `f`, every output `y` of
`m` bits and all coins, decoding the evaluation of the simulated garbled input gives `y`. -/
theorem decodeWord_evalWord_simViewWord (k : ℕ) (f : XorAndCircuit) {y : List Bool}
    (hy : y.length = f.circuit.m) (coins : List Bool) :
    PointPermute.decodeWord (simViewWord hash k y f.circuit coins).decInfo
      (evalWord hash (simViewWord hash k y f.circuit coins).fn
        (simViewWord hash k y f.circuit coins).input) = some y := by
  rw [simViewWord_eq]
  exact PointPermute.decodeWord_evalWord_of_simViewWord_eq hy _ rfl
    (evalWord_encodeFn hash k f _ _ _
      (evalStep_evalLabels _ (CCR.atLevel hash k) (slotTweak _ k) _ _))

/-! ### Efficiency -/

section Efficiency

open Turing.MultiTapeTM

/-- `andRank` read from the gate data: the number of gates among the first `g` whose truth table
has `G 1 1` set. -/
private theorem andRank_eq_gateList (f : ConventionalCircuit) (g : ℕ) :
    andRank f g = (f.gateList.take g).countP fun gate => gate.2.2.getD 3 false := by
  have hmap : (List.ofFn fun g' : Fin f.q => f.G g' true true) =
      f.gateList.map fun gate => gate.2.2.getD 3 false := by
    simp [ConventionalCircuit.gateList, List.map_ofFn, Function.comp_def]
  rw [andRank, hmap, ← List.map_take, List.count_eq_countP, List.countP_map]
  rfl

/-- Row `i` of a gate of the simulated garbled function in the layout of `PointPermute.bodyWith`,
from its AND bit and the number `rank` of AND gates before it: row `0` is the AND bit, rows `1` and
`2` are the labels `n + 2 rank` and `n + 2 rank + 1` of the coins when it is an AND gate, and every
other row is empty. -/
private def simRow (k n : ℕ) (coins : List Bool) (isAnd : Bool) (rank i : ℕ) : List Bool :=
  if i = 0 then [isAnd]
  else if isAnd then
    if i = 1 then BitString.listRow (k + 2) (n + 2 * rank) coins
    else if i = 2 then BitString.listRow (k + 2) (n + 2 * rank + 1) coins
    else []
  else []

/-- The simulated garbled function from the gate data: its body is `bodyWith` of the gate list with
the rows `simRow`, which read no argument wires. -/
private theorem simFn_eq (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) :
    PointPermute.encFn ((k, f.n, f.m, f.q), (List.ofFn fun g =>
      simGateWord k (PointPermute.wireWidth f.n f.q) f coins g).flatten) =
      PointPermute.encFn ((k, f.n, f.m, f.gateList.length),
        PointPermute.bodyWith f.n f.gateList.length 0 (fun g => (f.gateList.getD g (0, 0, [])).1)
          (fun g => (f.gateList.getD g (0, 0, [])).2.1)
          (fun g _ _ i => simRow k f.n coins ((f.gateList.getD g (0, 0, [])).2.2.getD 3 false)
            ((f.gateList.take g).countP fun gate => gate.2.2.getD 3 false) i)) := by
  rw [ConventionalCircuit.length_gateList, PointPermute.bodyWith_eq_ofFn f.A f.B
    (fun g i => simRow k f.n coins (f.G g true true) (andRank f g) i)
    (fun g => by rw [gateList_getD]) (fun g => by rw [gateList_getD])
    (fun g i => by
      rw [gateList_getD, ← andRank_eq_gateList]
      rfl)]
  congr 2
  refine congrArg List.flatten (congrArg List.ofFn (funext fun g => ?_))
  simp only [simGateWord, simRow, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
    List.flatten_nil, List.append_assoc]
  cases f.G g true true <;> simp

/-- The simulated view from the gate data. -/
private theorem simViewWord_eq_data (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (y : List Bool) (f : ConventionalCircuit) (coins : List Bool) :
    simViewWord hash k y f coins =
      let F := PointPermute.encFn ((k, f.n, f.m, f.gateList.length),
        PointPermute.bodyWith f.n f.gateList.length 0
          (fun g => (f.gateList.getD g (0, 0, [])).1)
          (fun g => (f.gateList.getD g (0, 0, [])).2.1)
          (fun g _ _ i => simRow k f.n coins ((f.gateList.getD g (0, 0, [])).2.2.getD 3 false)
            ((f.gateList.take g).countP fun gate => gate.2.2.getD 3 false) i))
      let X := ((List.range f.n).map fun i => BitString.listRow (k + 2) i coins).flatten
      ⟨F, X, (List.range f.m).map fun o =>
        (evalWord hash F X).getD (o * (k + 2) + (k + 1)) false ^^ y.getD o false⟩ := by
  simp only [simViewWord, simFn_eq, List.map_range_eq_ofFn, colourWord,
    BitString.getD_listRow (show k + 1 < k + 2 by omega)]

/-- Simulator input: unary security parameter, target output, and XOR–AND circuit. -/
private structure SimInput where
  /-- Security parameter `k` (encoded in unary). -/
  k : ℕ
  /-- Target output bitstring `y`. -/
  output : List Bool
  /-- XOR–AND circuit `f`. -/
  circuit : XorAndCircuit

/-- Framing encoding of `SimInput`: unary `k`, `output`, and `encXorAndCircuit circuit` in field
order, matching `encProd encUnary (encProd encBits encXorAndCircuit)`. -/
private enc_structure encSimInput : SimInput where
  k : encUnary, output : encBits, circuit : encXorAndCircuit

/-- The number of AND gates in a list of gate data is computed in polynomial time. -/
@[local fun_prop]
private theorem andCount_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {gates : γ → List (ℕ × ℕ × List Bool)}
    (hgates : ComputableInPolyTime gates encIn
      (encList (encProd encNat (encProd encNat encBits)))) :
    ComputableInPolyTime (fun x => (gates x).countP fun gate => gate.2.2.getD 3 false)
      encIn encUnary := by
  realize_ppt

/-- A row of the simulated garbled function is computed in polynomial time. -/
@[local fun_prop]
private theorem simRow_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k n rank i : γ → ℕ}
    {coins : γ → List Bool} {isAnd : γ → Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) (hcoins : ComputableInPolyTime coins encIn encBits)
    (hisAnd : ComputableInPolyTime isAnd encIn encBool)
    (hrank : ComputableInPolyTime rank encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => simRow (k x) (n x) (coins x) (isAnd x) (rank x) (i x)) encIn
      encBits := by
  realize_ppt [simRow, BitString.listRow]

private theorem simCoinLen_polyTime :
    ComputableInPolyTime (fun x : SimInput => simCoinLen x.k x.circuit.circuit)
      encSimInput encUnary := by
  have hd := (circuitData_polyTime.comp XorAndCircuit.val_polyTime).comp
    (by realize_ppt : ComputableInPolyTime SimInput.circuit encSimInput encXorAndCircuit)
  have _ := hd.fst'
  have _ := hd.snd'.snd'
  have heq : (fun x : SimInput => simCoinLen x.k x.circuit.circuit) = fun x =>
      (x.circuit.circuit.n + 2 * x.circuit.circuit.gateList.countP
        fun gate => gate.2.2.getD 3 false) * (x.k + 2) :=
    funext fun x => by
      rw [simCoinLen, andRank_eq_gateList, ← ConventionalCircuit.length_gateList, List.take_length]
  rw [heq]
  realize_ppt

variable {hash : List Bool → List Bool → List Bool}
  (hf : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits)

include hf in
private theorem simViewWord_polyTime :
    ComputableInPolyTime (fun p : SimInput × List Bool =>
      simViewWord hash p.1.k p.1.output p.1.circuit.circuit p.2) (encProd encSimInput encBits)
      encPrvView := by
  have hd := (circuitData_polyTime.comp XorAndCircuit.val_polyTime).comp
    (by realize_ppt : ComputableInPolyTime (fun p : SimInput × List Bool => p.1.circuit)
      (encProd encSimInput encBits) encXorAndCircuit)
  have hn := hd.fst'
  have hm := hd.snd'.fst'
  have hgates := hd.snd'.snd'
  have hbody := bodyWith_gateData_polyTime
    (n := fun p : SimInput × List Bool => p.1.circuit.circuit.n)
    (gates := fun p => p.1.circuit.circuit.gateList)
    (row := fun q => simRow q.1.1.k q.1.1.circuit.circuit.n q.1.2 q.2.2.1
      ((q.1.1.circuit.circuit.gateList.take q.2.1).countP fun gate => gate.2.2.getD 3 false)
      q.2.2.2)
    (encIn := encProd encSimInput encBits) hn hgates (by
      have hfst := ComputableInPolyTime.fst (encProd encSimInput encBits)
        (encProd encUnary (encProd encBool encUnary))
      have _ := hn.comp hfst
      have _ := hgates.comp hfst
      realize_ppt)
  have hF := PointPermute.encFn_polyTime (k := fun p => p.1.k)
    (q := fun p => p.1.circuit.circuit.gateList.length)
    (by realize_ppt) hn hm ((ComputableInPolyTime.length_list _).comp hgates) hbody
  have hX : ComputableInPolyTime (fun p : SimInput × List Bool =>
      ((List.range p.1.circuit.circuit.n).map fun i => BitString.listRow (p.1.k + 2) i p.2).flatten)
      (encProd encSimInput encBits) encBits := by
    realize_ppt [BitString.listRow]
  have hev := ((scheme_isEfficient hf).evalGarbled.comp (hF.prod hX)).comp
    (ComputableInPolyTime.fst (encProd encSimInput encBits) encUnary)
  dsimp only [Function.comp_def, scheme, WordGadget.scheme] at hev
  simp only [simViewWord_eq_data, evalWord]
  exact encPrvView_mk_polyTime hF hX (by realize_ppt)

include hf in
/-- **The simulator is PPT.** For every hash family computed in polynomial time
(`CircularCorrelationRobust.polyTime` supplies `hf`), the simulator runs in uniform strict
probabilistic polynomial time on the parameter in unary, the output and the encoded circuit. -/
theorem isPPTOn_simWord :
    IsPPTOn (encProd encUnary (encProd encBits encXorAndCircuit)) encPrvView
      (fun (k, y, f) => simWord hash k y f) :=
  PointPermute.isPPTOn_sampleList_simWord (fun (k, y, f) => (⟨k, y, f⟩ : SimInput)) (fun _ => rfl)
    simCoinLen_polyTime (simViewWord_polyTime hf) fun (_, _, _) => rfl

end Efficiency

end Cslib.Crypto.Garbling.HalfGates
