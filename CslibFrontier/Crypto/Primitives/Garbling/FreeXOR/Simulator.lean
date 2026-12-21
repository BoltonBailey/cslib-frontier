/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator
public import CslibFrontier.Crypto.Primitives.Garbling.Games
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Efficient
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# The simulator of Free-XOR garbling

The privacy simulator `FreeXOR.simulate` of `CslibFrontier.Crypto.Primitives.Garbling.FreeXOR`,
written on words, for `FreeXOR.scheme hash` with the side information `phiXor`, which reveals the
circuit topology and which gates compute XOR while hiding the truth tables of all non-XOR gates.

The simulator `simWord hash k y t` sees the parameter `k`, the output `y` and `t : XorTopology`
(`(topo, free)`). It samples one `(k + 2)`-bit label for each of the `n + q` wires and four filler
labels for each non-XOR gate (`nonXorRank`), propagates active labels through the XOR gates, writes
the garbled function with the active row of each non-XOR gate holding the gate's label masked under
the hash of its arguments' active labels and the remaining three rows filled from the coins, lists
the input labels in `X`, and sets `d` so that the output active labels decode to `y`.

The simulator's output law is the typed simulator's (`eval_simWord`), every view it writes for a
valid circuit and an `m`-bit output decodes to that output (`decodeWord_evalWord_simViewWord`),
and it is PPT whenever `hash` is computed in polynomial time (`isPPTOn_simWord`).

## Main definitions

* `Cslib.Crypto.Garbling.FreeXOR.viewWord`: the words `(F, X, d)` of a typed Free-XOR view.
* `Cslib.Crypto.Garbling.FreeXOR.simViewWord`, `Cslib.Crypto.Garbling.FreeXOR.simWord`: the
  simulated view on given coins, and the simulator.

## Main results

* `Cslib.Crypto.Garbling.FreeXOR.eval_simWord`: the simulator samples the words of the typed
  simulator's view.
* `Cslib.Crypto.Garbling.FreeXOR.decodeWord_evalWord_simViewWord`: simulated views decode to the
  output.
* `Cslib.Crypto.Garbling.FreeXOR.isPPTOn_simWord`: the simulator is PPT.
-/

public section

namespace Cslib.Crypto.Garbling.FreeXOR

open Cslib.Circuits Probability ConventionalCircuit

/-! ### The simulated view -/

/-- The number of non-XOR gates among the first `g` gates recorded in `free`. -/
@[expose] def nonXorRank (free : List Bool) (g : ℕ) : ℕ :=
  (free.take g).count false

/-- The number of coins of the simulator at parameter `k` for `t`: one label for each of the
`n + q` wires, then four filler labels for each non-XOR gate. -/
@[expose] def simCoinLen (k : ℕ) (t : XorTopology) : ℕ :=
  (t.topo.val.n + t.topo.val.q + 4 * nonXorRank t.free t.topo.val.q) * (k + 2)

variable (hash : List Bool → List Bool → List Bool)

/-- Row `i` of non-XOR gate `g` in the simulated table, from the active wire labels `labels` and
the coins. -/
@[expose] def simRow (k : ℕ) (t : Topo) (free : List Bool) (labels : List (List Bool))
    (coins : List Bool) (g : Fin t.q) (i : ℕ) : List Bool :=
  let a := labels.getD (t.A g - 1) []
  let b := labels.getD (t.B g - 1) []
  let idx := (if GateGadget.colourWord k a then 2 else 0) +
    (if GateGadget.colourWord k b then 1 else 0)
  if i = idx then
    List.zipWith xor (labels.getD (t.n + g) [])
      (List.zipWith xor (keyHashWord hash k a (PointPermute.tweak k g i 0))
        (keyHashWord hash k b (PointPermute.tweak k g i 1)))
  else PointPermute.simLabel k coins (t.n + t.q + 4 * nonXorRank free g + i)

/-- The block of gate `g` in the simulated garbled function. -/
@[expose] def simGateWord (k w : ℕ) (t : XorTopology) (labels : List (List Bool))
    (coins : List Bool) (g : Fin t.topo.val.q) : List Bool :=
  BitString.lowBits w (t.topo.val.A g) ++ BitString.lowBits w (t.topo.val.B g) ++
    [t.free.getD g false] ++
    if t.free.getD g false then [] else
      (List.ofFn fun i : Fin 4 => simRow hash k t.topo.val t.free labels coins g i).flatten

/-- The simulated view `(F, X, d)` at parameter `k` for output `y` and `t : XorTopology`, on the
simulator's coins. -/
@[expose] def simViewWord (k : ℕ) (y : List Bool) (t : XorTopology) (coins : List Bool) :
    PrvView :=
  let labels := simPropWords k t.topo.val t.free coins t.topo.val.q
  let F := PointPermute.encFn ((k, t.topo.val.n, t.topo.val.m, t.topo.val.q), (List.ofFn fun g =>
    simGateWord hash k (PointPermute.wireWidth t.topo.val.n t.topo.val.q) t labels coins g).flatten)
  let X := (List.ofFn fun i : Fin t.topo.val.n => PointPermute.simLabel k coins i).flatten
  let d := List.ofFn fun o : Fin t.topo.val.m =>
    GateGadget.colourWord k (labels.getD (t.topo.val.n + t.topo.val.q - t.topo.val.m + o) []) ^^
      y.getD o false
  ⟨F, X, d⟩

/-- **The simulator** `S(1^k, y, Φ_xor(f))` of Free-XOR garbling: sample the coins and write the
simulated view. -/
noncomputable def simWord (k : ℕ) (y : List Bool) (t : XorTopology) : ProbComp PrvView := do
  let coins ← BitString.sampleList (simCoinLen k t)
  return simViewWord hash k y t coins

/-- The words `(F, X, d)` of a typed Free-XOR view at parameter `k`. -/
@[expose] def viewWord {n m s : ℕ} (k : ℕ) (τ : Circuit.Topology n m s) (free : Fin s → Bool)
    (V : View τ free (BitString (k + 1))) : PrvView where
  fn := encodeFn k τ free V.table
  input := (List.ofFn fun i => labelBits (V.input i)).flatten
  decInfo := List.ofFn V.decoding

/-! ### The simulator's coins -/

private noncomputable def rowCoinIndex (f : ValidCircuit)
    (r : GarbledRow (toCircuit f).topology (freeCircuit f)) : ℕ :=
  f.val.n + f.val.q + 4 * nonXorRank (phiXor.phi f).free r.gate + PointPermute.rowIndex r.2

private noncomputable def simFillerRows (k : ℕ) (f : ValidCircuit) (coins : List Bool)
    (r : GarbledRow (toCircuit f).topology (freeCircuit f)) : BitString (k + 1) × Bool :=
  labelOfWord k (PointPermute.simLabel k coins (rowCoinIndex f r))

private theorem uniformList_map_simCoins (k : ℕ) (f : ValidCircuit) :
    (BitString.uniformList (simCoinLen k (phiXor.phi f))).map
        (fun coins => ((simBaseLabels k coins : Wire f.val.n (toCircuit f).size → _),
          simFillerRows k f coins)) =
      PMF.uniformOfFintype ((Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool) ×
        (GarbledRow (toCircuit f).topology (freeCircuit f) → BitString (k + 1) × Bool)) := by
  let eW := (Wire.equivFin f.val.n (toCircuit f).size).trans
    (finCongr (congrArg (f.val.n + ·) (size_toCircuit f)))
  let eR : GarbledRow (toCircuit f).topology (freeCircuit f) ≃
      {g : Fin (toCircuit f).size // freeCircuit f g = false} × Fin 4 :=
    (Equiv.sigmaCongrRight fun g : {g : Fin (toCircuit f).size // freeCircuit f g = false} =>
        PointPermute.rowIndexEquiv (arity_topology_toCircuit f g.val)).trans
      (Equiv.sigmaEquivProd _ _)
  have hw (w : Wire f.val.n (toCircuit f).size) : (eW w : ℕ) = w.toNat := by cases w <;> rfl
  have h := PointPermute.uniformList_map_ofFn_rankedCoins (fun g => isXorGate f.val g) false
    (size_toCircuit f) (fun _ => Iff.rfl) (f.val.n + f.val.q) 4 k eW eR
  simp only [hw] at h
  exact h

/-! ### The simulated view is the typed simulator's -/

/-- The simulated propagated words after all `q` gates match the typed propagated base labels. -/
private theorem simPropWords_q (k : ℕ) (f : ValidCircuit) (coins : List Bool) :
    simPropWords k (phiXor.phi f).topo.val (phiXor.phi f).free coins f.val.q =
      List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
        labelBits (propagate (toCircuit f).topology (freeCircuit f)
          (simBaseLabels k coins) (Wire.ofNat v v.isLt)) := by
  rw [show (phiXor.phi f).topo.val = f.val.topo from rfl,
    simPropWords_eq_propagate k f (phiXor.phi f).free coins
      (fun g => by simp [phiXor, List.getD_eq_getElem?_getD]) f.val.q,
    List.take_of_length_le (by simp [size_toCircuit])]

private theorem simRow_eq_simulateWith (k : ℕ) (f : ValidCircuit) (y : Fin f.val.m → Bool)
    (coins : List Bool) (g : Fin (toCircuit f).size) (hg : freeCircuit f g = false)
    {i : ℕ} (hi : i < 4) :
    simRow hash k (phiXor.phi f).topo.val (phiXor.phi f).free
        (simPropWords k (phiXor.phi f).topo.val (phiXor.phi f).free coins f.val.q) coins
        (g.cast (size_toCircuit f)) i =
      labelBits ((simulateWith (toCircuit f).topology (freeCircuit f)
        (fun key t => CCR.atLevel hash k (key, false) t)
        (slotTweak (toCircuit f).topology (freeCircuit f) k) y
        (propagate (toCircuit f).topology (freeCircuit f) (simBaseLabels k coins))
        (simFillerRows k f coins)).table (garbledRowOf _ g hg i)) := by
  have harity := arity_topology_toCircuit f g
  have hc₀ : (Fin.cast harity.symm 0 : Fin ((toCircuit f).topology.arity g)) = ⟨0, by omega⟩ :=
    Fin.ext rfl
  have hc₁ : (Fin.cast harity.symm 1 : Fin ((toCircuit f).topology.arity g)) = ⟨1, by omega⟩ :=
    Fin.ext rfl
  set A := propagate (toCircuit f).topology (freeCircuit f) (simBaseLabels k coins)
  rw [simPropWords_q]
  dsimp only [simRow, simulateWith, garbledRowOf, GarbledRow.gate, phiXor, phiTopo,
    ConventionalCircuit.topo, Fin.val_cast]
  simp only [getD_ofFn_wire_gate, getD_ofFn_wire_A, getD_ofFn_wire_B,
    GateGadget.colourWord_labelBits, PointPermute.testBit_eq_iff_of_eq_two harity hi,
    PointPermute.rowIndex_of_eq_two harity, hc₀, hc₁, apply_ite labelBits]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · conv_rhs =>
      change labelBits (A (.gate g) + ∑ k_1 : Fin ((toCircuit f).topology.arity g),
        CCR.atLevel hash k ((A ((toCircuit f).topology.wires g k_1)).1, false)
          (slotTweak (toCircuit f).topology (freeCircuit f) k
            ⟨garbledRowOf (toCircuit f).topology g hg i, k_1⟩))
    rw [labelBits_add, ← Fin.sum_congr' _ harity.symm, Fin.sum_univ_two, labelBits_add,
      labelBits_atLevel_key, labelBits_atLevel_key, ofFn_slotTweak_garbledRowOf _ _ _ _ hi,
      ofFn_slotTweak_garbledRowOf _ _ _ _ hi]
    rfl
  · rw [simFillerRows, labelBits_labelOfWord (PointPermute.length_simLabel k coins _),
      rowCoinIndex, GarbledRow.gate, PointPermute.rowIndex_testBit_of_eq_two harity hi]
    rfl

private theorem encodeGate_simulateWith (k : ℕ) (f : ValidCircuit) (y : Fin f.val.m → Bool)
    (coins : List Bool) (g : Fin (toCircuit f).size) :
    encodeGate k (PointPermute.wireWidth f.val.n (toCircuit f).size) (toCircuit f).topology
        (freeCircuit f)
        (simulateWith (toCircuit f).topology (freeCircuit f)
          (fun key t => CCR.atLevel hash k (key, false) t)
          (slotTweak (toCircuit f).topology (freeCircuit f) k) y
          (propagate (toCircuit f).topology (freeCircuit f) (simBaseLabels k coins))
          (simFillerRows k f coins)).table g =
      simGateWord hash k (PointPermute.wireWidth f.val.n f.val.q) (phiXor.phi f)
        (simPropWords k (phiXor.phi f).topo.val (phiXor.phi f).free coins f.val.q) coins
        (g.cast (size_toCircuit f)) := by
  rw [encodeGate_toCircuit]
  simp only [simGateWord, phiXor, phiTopo, ConventionalCircuit.topo]
  have hfree_eq : (List.ofFn fun g' => isXorGate f.val g').getD
      (g.cast (size_toCircuit f) : Fin f.val.q).val false = freeCircuit f g := by
    simp only [freeCircuit, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      (g.cast (size_toCircuit f)).isLt, dite_true, Option.getD_some]
  simp only [hfree_eq]
  by_cases hg : freeCircuit f g = true
  · have hg' : ¬ freeCircuit f g = false := by simp [hg]
    rw [dite_eq_right hg', ite_eq_left hg]
    rfl
  · have hg' : freeCircuit f g = false := Bool.eq_false_iff.mpr hg
    rw [dite_eq_left hg', ite_eq_right hg]
    refine congrArg (_ ++ ·) (congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_)))
    exact (simRow_eq_simulateWith hash k f y coins g hg' i.isLt).symm

/-- **The simulated view is the typed simulator's.** -/
private theorem simViewWord_eq (k : ℕ) (f : ValidCircuit) (y coins : List Bool) :
    simViewWord hash k y (phiXor.phi f) coins = viewWord k (toCircuit f).topology (freeCircuit f)
      (simulateWith (toCircuit f).topology (freeCircuit f)
        (fun key t => CCR.atLevel hash k (key, false) t)
        (slotTweak (toCircuit f).topology (freeCircuit f) k) (BitString.ofList f.val.m y)
        (propagate (toCircuit f).topology (freeCircuit f) (simBaseLabels k coins))
        (simFillerRows k f coins)) := by
  simp only [simViewWord, viewWord, encodeFn, PrvView.mk.injEq]
  refine ⟨PointPermute.encFn_ofFn_eq_of_gate_eq (size_toCircuit f) _ _
      (encodeGate_simulateWith hash k f _ coins), ?_, ?_⟩
  · simp only [simulateWith, propagate_input (toCircuit f).isOrdered_topology, simBaseLabels,
      labelBits_labelOfWord (BitString.length_listRow _ _ _)]
    rfl
  · rw [show (phiXor.phi f).topo.val.q = f.val.q from rfl, simPropWords_q]
    simp only [phiXor, phiTopo, ConventionalCircuit.topo]
    refine congrArg List.ofFn (funext fun o => ?_)
    rw [getD_ofFn_wire_output, GateGadget.colourWord_labelBits]
    rfl

/-- **The simulator samples the typed simulator's view.** -/
theorem eval_simWord (k : ℕ) (f : ValidCircuit) (y : List Bool) :
    ProbComp.eval (simWord hash k y (phiXor.phi f)) =
      (ProbComp.eval (simulate (toCircuit f).topology (freeCircuit f)
        (fun key t => CCR.atLevel hash k (key, false) t)
        (slotTweak (toCircuit f).topology (freeCircuit f) k)
        (BitString.ofList f.val.m y))).map (viewWord k _ _) :=
  PointPermute.eval_sampleList_map_eq_map_uniform
    (fun coins => (simBaseLabels k coins, simFillerRows k f coins))
    (uniformList_map_simCoins k f) (simViewWord_eq hash k f y)

/-- **Simulated views decode to the output.** -/
theorem decodeWord_evalWord_simViewWord (k : ℕ) (f : ValidCircuit) {y : List Bool}
    (hy : y.length = f.val.m) (coins : List Bool) :
    PointPermute.decodeWord (simViewWord hash k y (phiXor.phi f) coins).decInfo
      (evalWord hash (simViewWord hash k y (phiXor.phi f) coins).fn
        (simViewWord hash k y (phiXor.phi f) coins).input) = some y := by
  rw [simViewWord_eq]
  exact PointPermute.decodeWord_evalWord_of_simViewWord_eq hy _ rfl
    (evalWord_encodeFn hash k f _ _ _
      (evalStep_simulateWith (toCircuit f).isOrdered_topology (freeCircuit f) _ _ _ _ _))

/-! ### Efficiency -/

section Efficiency

open Turing.MultiTapeTM

private theorem nonXorRank_eq_countP (free : List Bool) (g : ℕ) :
    nonXorRank free g = (free.take g).countP fun b => !b := by
  rw [nonXorRank, List.count_eq_countP]
  rfl

private def simRowData (k n q : ℕ) (free : List Bool) (labels : List (List Bool))
    (coins : List Bool) (g a b i : ℕ) : List Bool :=
  let isXor := free.getD g false
  (if i = 0 then [isXor] else []) ++
    if isXor then [] else
      let la := labels.getD a []
      let lb := labels.getD b []
      let idx := (if GateGadget.colourWord k la then 2 else 0) +
        (if GateGadget.colourWord k lb then 1 else 0)
      if i = idx then
        List.zipWith xor (labels.getD (n + g) [])
          (List.zipWith xor (keyHashWord hash k la (PointPermute.tweak k g i 0))
            (keyHashWord hash k lb (PointPermute.tweak k g i 1)))
      else PointPermute.simLabel k coins (n + q + 4 * nonXorRank free g + i)

private theorem simFn_eq (k : ℕ) (t : XorTopology) (coins : List Bool) :
    PointPermute.encFn ((k, t.topo.val.n, t.topo.val.m, t.topo.val.q), (List.ofFn fun g =>
      simGateWord hash k (PointPermute.wireWidth t.topo.val.n t.topo.val.q) t
        (simPropWords k t.topo.val t.free coins t.topo.val.q) coins g).flatten) =
      PointPermute.encFn ((k, t.topo.val.n, t.topo.val.m, t.topo.val.gateList.length),
        PointPermute.bodyWith t.topo.val.n t.topo.val.gateList.length
          ((simPropWords k t.topo.val t.free coins t.topo.val.q).length + 1)
          (fun g => (t.topo.val.gateList.getD g (0, 0)).1)
          (fun g => (t.topo.val.gateList.getD g (0, 0)).2)
          (fun g a b i => simRowData hash k t.topo.val.n t.topo.val.q t.free
            (simPropWords k t.topo.val t.free coins t.topo.val.q) coins g a b i)) := by
  have hgate (g : Fin t.topo.val.q) :
      t.topo.val.gateList.getD g (0, 0) = (t.topo.val.A g, t.topo.val.B g) := by
    simp [Topo.gateList, List.getD_eq_getElem?_getD]
  rw [Topo.length_gateList, PointPermute.bodyWith_eq_ofFn t.topo.val.A t.topo.val.B
    (fun g i => simRowData hash k t.topo.val.n t.topo.val.q t.free
      (simPropWords k t.topo.val t.free coins t.topo.val.q) coins g (t.topo.val.A g - 1)
      (t.topo.val.B g - 1) i)
    (fun g => by rw [hgate]) (fun g => by rw [hgate])
    (fun g i => by simp only [simRowData, List.getD_min_length_succ_sub_one])]
  congr 2
  refine congrArg List.flatten (congrArg List.ofFn (funext fun g => ?_))
  simp only [simGateWord, simRowData, simRow, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
    List.flatten_nil, List.append_assoc]
  cases t.free.getD g false <;> simp

private theorem simViewWord_eq_data (k : ℕ) (y : List Bool) (t : XorTopology)
    (coins : List Bool) :
    simViewWord hash k y t coins =
      ⟨PointPermute.encFn ((k, t.topo.val.n, t.topo.val.m, t.topo.val.gateList.length),
          PointPermute.bodyWith t.topo.val.n t.topo.val.gateList.length
            ((simPropWords k t.topo.val t.free coins t.topo.val.q).length + 1)
            (fun g => (t.topo.val.gateList.getD g (0, 0)).1)
            (fun g => (t.topo.val.gateList.getD g (0, 0)).2)
            (fun g a b i => simRowData hash k t.topo.val.n t.topo.val.q t.free
              (simPropWords k t.topo.val t.free coins t.topo.val.q) coins g a b i)),
        ((List.range t.topo.val.n).map (PointPermute.simLabel k coins)).flatten,
        (List.range t.topo.val.m).map fun o =>
          GateGadget.colourWord k ((simPropWords k t.topo.val t.free coins t.topo.val.q).getD
            (t.topo.val.n + t.topo.val.gateList.length - t.topo.val.m + o) []) ^^
            y.getD o false⟩ := by
  simp only [simViewWord, simFn_eq, Topo.length_gateList, List.map_range_eq_ofFn]

/-- Simulator input: unary security parameter, target output, and XOR topology. -/
private structure SimInput where
  /-- Security parameter `k` (encoded in unary). -/
  k : ℕ
  /-- Target output bitstring `y`. -/
  output : List Bool
  /-- Circuit topology and XOR-gate flags `t`. -/
  topology : XorTopology

/-- Framing encoding of `SimInput`: unary `k`, `output`, and `encXorTopology topology` in field
order, matching `encProd encUnary (encProd encBits encXorTopology)`. -/
private enc_structure encSimInput : SimInput where
  k : encUnary, output : encBits, topology : encXorTopology

attribute [local fun_prop] PointPermute.simLabel_polyTime keyHashWord_polyTime
  PointPermute.tweak_polyTime

/-- `simPropWords` is computed in polynomial time from polynomial-time topology data, XOR flags
and coins. -/
private theorem simPropWords_polyTime_of {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {t : γ → Topo} {free coins : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime (fun x => ((t x).n, (t x).m, (t x).gateList)) encIn encTopoData)
    (hfree : ComputableInPolyTime free encIn encBits)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => simPropWords (k x) (t x) (free x) (coins x) (t x).q)
      encIn (encList encBits) := by
  have hn := hd.fst'
  exact GateGadget.topoFold_polyTime (encG := encProd encNat encNat)
    (bound := fun x => k x + 2) (t := t) (gates := fun x => (t x).gateList)
    (wireA := Prod.fst) (wireB := Prod.snd)
    (init := fun x i => BitString.listRow (k x + 2) i (coins x))
    (stepData := fun x g _ a b =>
      if (free x).getD g false then List.zipWith xor a b
      else BitString.listRow (k x + 2) ((t x).n + g) (coins x))
    (by realize_ppt) hn hd.snd'.snd' (.fst _ _) (.snd _ _)
    (by realize_ppt [BitString.listRow]) (by realize_ppt [BitString.listRow])
    (fun x => Topo.length_gateList (t x))
    (fun _ _ _ => by simp)
    (fun _ _ _ _ ha _ => by
      split
      · rw [List.length_zipWith]
        omega
      · simp)
    (fun x g => ⟨((t x).A g, (t x).B g), by simp [Topo.gateList], rfl, rfl, fun _ _ => rfl⟩)

@[local fun_prop] private theorem simPropWords_valid_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {t : γ → ValidTopo} {free coins : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (ht : ComputableInPolyTime t encIn encValidTopo)
    (hfree : ComputableInPolyTime free encIn encBits)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => simPropWords (k x) (t x).val (free x) (coins x) (t x).val.q)
      encIn (encList encBits) :=
  simPropWords_polyTime_of hk (topoData_polyTime.comp ht) hfree hcoins

/-- The number of non-XOR gates in the first `g` gates is computed in polynomial time. -/
@[local fun_prop] private theorem nonXorCount_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {free : γ → List Bool} {g : γ → ℕ}
    (hfree : ComputableInPolyTime free encIn encBits)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => nonXorRank (free x) (g x)) encIn encUnary := by
  simp only [nonXorRank_eq_countP]
  realize_ppt

variable {hash : List Bool → List Bool → List Bool}
  (hf : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits)

include hf in
@[local fun_prop] private theorem simRowData_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k n q g a b i : γ → ℕ} {free coins : γ → List Bool} {labels : γ → List (List Bool)}
    (hk : ComputableInPolyTime k encIn encUnary) (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encUnary) (hfree : ComputableInPolyTime free encIn encBits)
    (hlabels : ComputableInPolyTime labels encIn (encList encBits))
    (hcoins : ComputableInPolyTime coins encIn encBits)
    (hg : ComputableInPolyTime g encIn encUnary) (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => simRowData hash (k x) (n x) (q x) (free x) (labels x)
      (coins x) (g x) (a x) (b x) (i x)) encIn encBits := by
  realize_ppt [simRowData, GateGadget.colourWord]

include hf in
private theorem simViewWord_polyTime :
    ComputableInPolyTime (fun p : SimInput × List Bool =>
      simViewWord hash p.1.k p.1.output p.1.topology p.2) (encProd encSimInput encBits)
      encPrvView := by
  simp only [simViewWord_eq_data]
  have hgate : ComputableInPolyTime (fun p : (SimInput × List Bool) × ℕ =>
      p.1.1.topology.topo.val.gateList.getD p.2 (0, 0))
      (encProd (encProd encSimInput encBits) encUnary) (encProd encNat encNat) := by
    realize_ppt
  exact encPrvView_mk_polyTime
    (PointPermute.encFn_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (PointPermute.bodyWith_polyTime
        (by realize_ppt) (by realize_ppt) (by realize_ppt) hgate.fst' hgate.snd'
        (by realize_ppt)))
    (by realize_ppt) (by realize_ppt [GateGadget.colourWord])

include hf in
/-- **The simulator is PPT** whenever the hash family is computed in polynomial time. -/
theorem isPPTOn_simWord :
    IsPPTOn (encProd encUnary (encProd encBits encXorTopology)) encPrvView
      (fun (k, y, t) => simWord hash k y t) :=
  PointPermute.isPPTOn_sampleList_simWord (fun (k, y, t) => (⟨k, y, t⟩ : SimInput)) (fun _ => rfl)
    (coinLen := fun x => simCoinLen x.k x.topology) (by realize_ppt [simCoinLen])
    (simViewWord_polyTime hf) fun (_, _, _) => rfl

end Efficiency

end Cslib.Crypto.Garbling.FreeXOR
