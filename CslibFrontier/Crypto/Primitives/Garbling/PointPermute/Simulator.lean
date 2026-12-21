/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
public import CslibFrontier.Crypto.Primitives.Garbling.Privacy
public import CslibFrontier.Crypto.Primitives.Garbling.Games
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.LabelWord
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# The simulator of point-and-permute garbling

The privacy simulator of `CslibFrontier.Crypto.Primitives.Garbling.Privacy` written on words, for
the point-and-permute scheme `PointPermute.scheme family` with topology side information
(`phiTopo`). The simulator `simWord family k y t` sees the parameter `k`, the output `y` and the
topology `t = (n, m, q, A, B)`. It samples one `(k + 2)`-bit label for each of the `n + q` wires
and four filler labels for each gate, and writes the view `(F, X, d)` (`simViewWord`): in each
gate's table, the row named by the colours of its argument wires' labels holds the gate's label
masked under their keys, and every other row holds a filler label; `X` lists the input wires'
labels, and `d` makes the output wires' colours decode to `y` when `y` has `m` bits.

The words written are those of the typed simulator `simulateWith` on `toCircuit f`, for every
valid circuit `f` of topology `t`, with the labels read from the coins (`simViewWord_eq`), and the
coins give uniform wire labels and filler rows (`uniformList_map_simCoins`). So the simulator's
output law is the typed simulator's (`eval_simWord`). Every view it writes for an output of `m`
bits, `m` the topology's output count, decodes to that output (`decodeWord_evalWord_simViewWord`).

## Main definitions

* `Cslib.Crypto.Garbling.PointPermute.viewWord`: the words `(F, X, d)` of a typed view.
* `Cslib.Crypto.Garbling.PointPermute.simViewWord`, `Cslib.Crypto.Garbling.PointPermute.simWord`:
  the simulated view on given coins, and the simulator.

## Main results

* `Cslib.Crypto.Garbling.PointPermute.uniformList_map_ofFn_rankedCoins`: uniformity of ranked
  gate-block coins indexed by `List.ofFn`.
* `Cslib.Crypto.Garbling.PointPermute.encFn_ofFn_eq_of_gate_eq`: garbled-function agreement from
  per-gate block agreement.
* `Cslib.Crypto.Garbling.PointPermute.eval_sampleList_map_eq_map_uniform`: word-to-typed simulator
  distribution bridge from uniform coin extraction and coin-wise view agreement.
* `Cslib.Crypto.Garbling.PointPermute.decodeWord_evalWord_of_simViewWord_eq`: simulated-view
  decoding correctness bridge.
* `Cslib.Crypto.Garbling.PointPermute.encFn_polyTime`,
  `Cslib.Crypto.Garbling.PointPermute.isPPTOn_sampleList_simWord`: generic polynomial-time header
  encoding and coin-seeded simulator PPT compiler.
* `Cslib.Crypto.Garbling.PointPermute.eval_simWord`: the simulator samples the words of the
  typed simulator's view.
* `Cslib.Crypto.Garbling.PointPermute.decodeWord_evalWord_simViewWord`: every view the simulator
  writes for an output of `m` bits, `m` the topology's output count, decodes to that output.
* `Cslib.Crypto.Garbling.PointPermute.isPPTOn_simWord`: the simulator is PPT.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling.PointPermute

open Cslib.Circuits Probability ConventionalCircuit

/-! ### The simulator's coins -/

/-- The number of coins of the simulator at parameter `k` for `n` inputs and `q` gates: one label
for each of the `n + q` wires, then four filler labels for each gate. -/
@[expose] def simCoinLen (k n q : ℕ) : ℕ := (n + q + q * 4) * (k + 2)

/-- Label `v` of the simulator's coins, their `(k + 2)`-bit block `v`. Wire `v` has label `v`;
row `i` of gate `g` has filler label `n + q + 4 g + i`. -/
@[expose] def simLabel (k : ℕ) (coins : List Bool) (v : ℕ) : List Bool :=
  BitString.listRow (k + 2) v coins

theorem length_simLabel (k : ℕ) (coins : List Bool) (v : ℕ) :
    (simLabel k coins v).length = k + 2 :=
  BitString.length_listRow _ _ _

variable {n m s : ℕ}

/-- The wire labels read from the simulator's coins: wire `w` has label number `w`. -/
@[expose] def simWireLabels (k : ℕ) (coins : List Bool) (w : Wire n s) :
    BitString (k + 1) × Bool :=
  labelOfWord k (simLabel k coins w.toNat)

/-- The filler rows read from the simulator's coins: row `ρ` of gate `g` has label number
`n + s + 4 g + rowIndex ρ`. -/
@[expose] def simFillerRows (k : ℕ) (τ : Circuit.Topology n m s) (coins : List Bool)
    (r : Row τ) : BitString (k + 1) × Bool :=
  labelOfWord k (simLabel k coins (n + s + 4 * r.1 + rowIndex r.2))

/-- A row of a binary gate has number below `4`. -/
theorem rowIndex_lt_four {r : ℕ} (hr : r = 2) (colours : Fin r → Bool) : rowIndex colours < 4 := by
  rw [rowIndex_of_eq_two hr]
  split_ifs <;> omega

/-- Row numbers determine the colours of a binary gate. -/
theorem rowIndex_injective_of_eq_two {r : ℕ} (hr : r = 2) :
    Function.Injective (rowIndex (r := r)) := fun ρ ρ' h => by
  rw [← testBit_rowIndex_of_eq_two hr ρ, ← testBit_rowIndex_of_eq_two hr ρ', h]

/-- **Distinct slots have distinct tweaks** while `8 q ≤ 2 ^ k`: slot `a` of row `ρ` of gate `g`
has the tweak `8 g + 2 rowIndex ρ + a`, which is below `2 ^ k`. -/
theorem slotTweak_injective (k : ℕ) (f : ValidCircuit) (hk : 8 * f.val.q ≤ 2 ^ k) :
    Function.Injective (slotTweak (toCircuit f).topology k) := by
  have hbound : ∀ p : Slot (toCircuit f).topology,
      8 * p.1.1 + 2 * rowIndex p.1.2 + p.2 < 2 ^ k := fun ⟨⟨g, ρ⟩, a⟩ => by
    have : g.val < f.val.q := size_toCircuit f ▸ g.isLt
    have := rowIndex_lt_four (arity_topology_toCircuit f g) ρ
    have : a.val < 2 := a.isLt.trans_eq (arity_topology_toCircuit f g)
    dsimp only
    omega
  rintro ⟨⟨g, ρ⟩, a⟩ ⟨⟨g', ρ'⟩, a'⟩ h
  have h' := congrArg List.ofFn h
  simp only [slotTweak, ofFn_ofList_tweak] at h'
  dsimp only [tweak] at h'
  have heq := BitString.lowBits_injective_of_lt (hbound ⟨⟨g, ρ⟩, a⟩) (hbound ⟨⟨g', ρ'⟩, a'⟩) h'
  dsimp only at heq
  have := rowIndex_lt_four (arity_topology_toCircuit f g) ρ
  have := rowIndex_lt_four (arity_topology_toCircuit f g') ρ'
  have : a.val < 2 := a.isLt.trans_eq (arity_topology_toCircuit f g)
  have : a'.val < 2 := a'.isLt.trans_eq (arity_topology_toCircuit f g')
  obtain rfl : g = g' := Fin.ext (by omega)
  obtain rfl := rowIndex_injective_of_eq_two (arity_topology_toCircuit f g)
    (show rowIndex ρ = rowIndex ρ' by omega)
  obtain rfl : a = a' := Fin.ext (by omega)
  rfl

/-- Row `i < 4` of a binary gate has number `i`. -/
theorem rowIndex_testBit_of_eq_two {r i : ℕ} (hr : r = 2) (hi : i < 4) :
    rowIndex (fun a : Fin r => i.testBit (r - 1 - a)) = i :=
  hr ▸ rowIndex_testBit hi

/-- Colour tuples of an arity-`2` gate are equivalent to `Fin 4` via `rowIndex`. -/
@[expose] def rowIndexEquiv {r : ℕ} (hr : r = 2) : (Fin r → Bool) ≃ Fin 4 where
  toFun c := ⟨rowIndex c, rowIndex_lt_four hr c⟩
  invFun i a := i.val.testBit (r - 1 - a)
  left_inv c := testBit_rowIndex_of_eq_two hr c
  right_inv i := Fin.ext (rowIndex_testBit_of_eq_two hr i.isLt)

/-- Row `i < 4` of a binary gate has the colours `colours` exactly when `i` is their number. -/
theorem testBit_eq_iff_of_eq_two {r i : ℕ} (hr : r = 2) (hi : i < 4)
    (colours : Fin r → Bool) :
    (fun a : Fin r => i.testBit (r - 1 - a)) = colours ↔ i = rowIndex colours :=
  ⟨fun h => h ▸ (rowIndex_testBit_of_eq_two hr hi).symm,
    fun h => h ▸ testBit_rowIndex_of_eq_two hr colours⟩

/-- **Uniformity of ranked gate-block coins indexed by `List.ofFn flagFn`.**
For wire indices `eW : W ≃ Fin off` and gate-block indices
`eR : R ≃ {g : Fin s // P g} × Fin width` whose selected gates match `flagFn` along `hs : s = q`
(`P g ↔ flagFn (g.cast hs) = b`), uniform
`((off + width * ((List.ofFn flagFn).take q).count b) * (k + 2))`-bit coins map to independent
uniform `(k + 2)`-bit label families on `W` and `R`. -/
theorem uniformList_map_ofFn_rankedCoins {W R : Type*} [Fintype W] [Fintype R]
    [DecidableEq W] [DecidableEq R] {s q : ℕ}
    (flagFn : Fin q → Bool) (b : Bool) (hs : s = q) {P : Fin s → Prop}
    (hp : ∀ g : Fin s, P g ↔ flagFn (g.cast hs) = b)
    (off width k : ℕ) (eW : W ≃ Fin off) (eR : R ≃ {g : Fin s // P g} × Fin width) :
    (BitString.uniformList ((off + width * ((List.ofFn flagFn).take q).count b) * (k + 2))).map
        (fun coins =>
          ((fun w => labelOfWord k (BitString.listRow (k + 2) (eW w) coins)),
           (fun r => labelOfWord k (BitString.listRow (k + 2)
             (off + width * ((List.ofFn flagFn).take (eR r).1.val.val).count b +
               (eR r).2.val) coins)))) =
      PMF.uniformOfFintype
        ((W → BitString (k + 1) × Bool) × (R → BitString (k + 1) × Bool)) := by
  let flags := List.ofFn flagFn
  have hlen : flags.length = q := List.length_ofFn
  let eG := subtypeFinFlagsEquiv flags P b (hs.trans hlen.symm) fun g =>
    (hp g).trans (by
      simp only [flags, List.getElem_ofFn]
      exact Iff.rfl)
  rw [show (flags.take q).count b = flags.count b from
    congrArg (List.count b) (List.take_of_length_le (Nat.le_of_eq hlen))]
  exact uniformList_map_rankedCoins flags b off width k eW (eR.trans (eG.prodCongr (Equiv.refl _)))

/-- **The simulator's coins are uniform labels.** For a topology of binary gates, the wire labels
and filler rows read from uniform coins are uniform and independent. -/
theorem uniformList_map_simCoins (k : ℕ) (τ : Circuit.Topology n m s)
    (hτ : ∀ g, τ.arity g = 2) :
    (BitString.uniformList (simCoinLen k n s)).map
        (fun coins => ((simWireLabels k coins : Wire n s → _), simFillerRows k τ coins)) =
      PMF.uniformOfFintype
        ((Wire n s → BitString (k + 1) × Bool) × (Row τ → BitString (k + 1) × Bool)) := by
  have hcount (j : ℕ) (hj : j ≤ s) :
      ((List.ofFn fun _ : Fin s => false).take j).count false = j := by
    rw [List.ofFn_const, List.take_replicate, min_eq_left hj, List.count_replicate_self]
  let eR : Row τ ≃ {g : Fin s // True} × Fin 4 :=
    (Equiv.sigmaCongrRight fun g => rowIndexEquiv (hτ g)).trans
      ((Equiv.sigmaEquivProd (Fin s) (Fin 4)).trans
        ((Equiv.subtypeUnivEquiv fun _ => trivial).symm.prodCongr (Equiv.refl _)))
  have h := uniformList_map_ofFn_rankedCoins (fun _ : Fin s => false) false rfl
    (P := fun _ => True) (fun _ => ⟨fun _ => rfl, fun _ => trivial⟩) (n + s) 4 k
    (Wire.equivFin n s) eR
  have hw (w : Wire n s) : ((Wire.equivFin n s) w : ℕ) = w.toNat := by cases w <;> rfl
  have heR (r : Row τ) : (eR r).1.val = r.1 ∧ ((eR r).2 : ℕ) = rowIndex r.2 := ⟨rfl, rfl⟩
  simp only [hcount s le_rfl, mul_comm 4 s, hw, fun r : Row τ => (heR r).1,
    fun r : Row τ => (heR r).2, fun r : Row τ => hcount r.1.val r.1.isLt.le] at h
  exact h

/-! ### The simulated view -/

variable (family : List Bool → List Bool → List Bool)

/-- Row `i` of gate `g` of the simulated garbled function at parameter `k` for the topology `t`:
the row named by the colours of the labels of the gate's argument wires holds the gate's label
masked by the keyed function at their keys; every other row holds its filler label. -/
@[expose] def simRow (k : ℕ) (t : Topo) (coins : List Bool) (g : Fin t.q) (i : ℕ) : List Bool :=
  let la := simLabel k coins (t.A g - 1)
  let lb := simLabel k coins (t.B g - 1)
  if i = (if la.getD (k + 1) false then 2 else 0) + (if lb.getD (k + 1) false then 1 else 0) then
    List.zipWith xor (simLabel k coins (t.n + g))
      (List.zipWith xor (labelWord family k (la.take (k + 1)) (tweak k g i 0))
        (labelWord family k (lb.take (k + 1)) (tweak k g i 1)))
  else simLabel k coins (t.n + t.q + 4 * g + i)

/-- The simulated view `(F, X, d)` at parameter `k` for the output `y` and the topology `t`, on the
simulator's coins: the garbled function with the header and wire numbers of `t` and the rows
`simRow`, the labels of the input wires, and the decoding bits that make the colours of the output
wires' labels decode to `y` when `y` has `t.m` bits. -/
@[expose] def simViewWord (k : ℕ) (y : List Bool) (t : Topo) (coins : List Bool) : PrvView where
  fn := encFn ((k, t.n, t.m, t.q), (List.ofFn fun g : Fin t.q =>
    BitString.lowBits (wireWidth t.n t.q) (t.A g) ++
      BitString.lowBits (wireWidth t.n t.q) (t.B g) ++
      (List.ofFn fun i : Fin 4 => simRow family k t coins g i).flatten).flatten)
  input := (List.ofFn fun i : Fin t.n => simLabel k coins i).flatten
  decInfo := List.ofFn fun o : Fin t.m =>
    (simLabel k coins (t.n + t.q - t.m + o)).getD (k + 1) false ^^ y.getD o false

/-- **The simulator** `S(1^k, y, φ)` of point-and-permute garbling with topology side information:
sample the coins and write the simulated view. -/
noncomputable def simWord (k : ℕ) (y : List Bool) (t : ValidTopo) : ProbComp PrvView := do
  let coins ← BitString.sampleList (simCoinLen k t.val.n t.val.q)
  return simViewWord family k y t.val coins

/-- The words `(F, X, d)` of a typed view at parameter `k`: the garbled function of its table, the
words of its input labels in order, and its decoding bits. -/
@[expose] def viewWord (k : ℕ) (τ : Circuit.Topology n m s) (V : View τ (BitString (k + 1))) :
    PrvView where
  fn := encodeFn k τ V.table
  input := (List.ofFn fun i => labelBits (V.input i)).flatten
  decInfo := List.ofFn V.decoding

/-! ### Generic garbling simulator compiler -/

/-- Two encoded garbled functions with matching header `(k, n, m)` and gate counts `hs : s = q`
agree whenever their gate blocks agree under `Fin.cast hs`. -/
theorem encFn_ofFn_eq_of_gate_eq {k n m s q : ℕ} (hs : s = q)
    (gateSim : Fin q → List Bool) (gateTyped : Fin s → List Bool)
    (hgate : ∀ g : Fin s, gateTyped g = gateSim (g.cast hs)) :
    encFn ((k, n, m, q), (List.ofFn gateSim).flatten) =
      encFn ((k, n, m, s), (List.ofFn gateTyped).flatten) := by
  subst hs
  exact congrArg (fun l => encFn ((k, n, m, s), l.flatten))
    (congrArg List.ofFn (funext fun g => (hgate g).symm))

/-- **Word-to-typed simulator distribution bridge.** Sampling `coinLen` uniform coins and applying
`simView` produces the same distribution as sampling independent uniform `(a, b) : A × B`,
building `typedSim a b`, and mapping through `view`, whenever `extract` maps uniform coins to
`A × B` uniformly and `simView` agrees with `view ∘ typedSim` through `extract`. -/
theorem eval_sampleList_map_eq_map_uniform {A B V : Type _} {W : Type}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {coinLen : ℕ} {simView : List Bool → W} {typedSim : A → B → V} {view : V → W}
    (extract : List Bool → A × B)
    (hunif : (BitString.uniformList coinLen).map extract = PMF.uniformOfFintype (A × B))
    (hview : ∀ coins, simView coins = view (typedSim (extract coins).1 (extract coins).2)) :
    ProbComp.eval (do
        let coins ← BitString.sampleList coinLen
        return simView coins) =
      (ProbComp.eval (do
        let a ← ProbComp.uniform A
        let b ← ProbComp.uniform B
        return typedSim a b)).map view := by
  simp only [bind_pure_comp, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_uniform,
    BitString.eval_sampleList]
  rw [show simView = (fun p : A × B => view (typedSim p.1 p.2)) ∘ extract from funext hview,
    ← PMF.map_comp, hunif, ← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- **Simulated view decoding correctness bridge.** Whenever `decInfo` masks the output label
colours `Y` by `BitString.ofList m y` and `evalOut` is the flattened label words of `Y`,
`decodeWord decInfo evalOut` recovers `some y` for every `m`-bit output `y`. -/
theorem decodeWord_evalWord_of_simViewWord_eq {k m : ℕ}
    {decInfo evalOut y : List Bool} (hy : y.length = m)
    (Y : Fin m → BitString (k + 1) × Bool)
    (hdec : decInfo = List.ofFn fun o : Fin m => (Y o).2 + BitString.ofList m y o)
    (heval : evalOut = (List.ofFn fun o : Fin m => labelBits (Y o)).flatten) :
    decodeWord decInfo evalOut = some y := by
  rw [hdec, heval, decodeWord_ofFn]
  congr 1
  refine Eq.trans (congrArg List.ofFn (funext fun o => ?_)) (BitString.ofFn_ofList hy)
  simp only [decode, ← add_assoc, BooleanRing.add_self, zero_add]

/-! ### The simulated view is the typed simulator's -/

/-- Row `i` of gate `g` of the typed simulated table, as a word, is `simRow`. -/
private theorem labelBits_simulateWith (k : ℕ) (f : ValidCircuit) (y : Fin f.val.m → Bool)
    (coins : List Bool) (g : Fin (toCircuit f).size) {i : ℕ} (hi : i < 4) :
    labelBits ((simulateWith (toCircuit f).topology (PRF.label (PRF.atLevel family (k + 1)))
        (slotTweak _ k) y (simWireLabels k coins) (simFillerRows k _ coins)).table
          (rowOf _ g i)) =
      simRow family k f.val.topo coins (g.cast (size_toCircuit f)) i := by
  have harity := arity_topology_toCircuit f g
  have hw₀ := toNat_wires_toCircuit_zero f g (by omega)
  have hw₁ := toNat_wires_toCircuit_one f g (by omega)
  simp only [simulateWith, rowOf, simFillerRows, slotTweak, rowIndex_testBit_of_eq_two harity hi,
    testBit_eq_iff_of_eq_two harity hi, rowIndex_of_eq_two harity]
  rw [← Fin.sum_congr' _ harity.symm, Fin.sum_univ_two]
  have hc₀ : (Fin.cast harity.symm 0 : Fin ((toCircuit f).topology.arity g)) = ⟨0, by omega⟩ :=
    Fin.ext rfl
  have hc₁ : (Fin.cast harity.symm 1 : Fin ((toCircuit f).topology.arity g)) = ⟨1, by omega⟩ :=
    Fin.ext rfl
  simp only [hc₀, hc₁, simRow, topo, simWireLabels, labelOfWord_snd, hw₀, hw₁, Wire.toNat_gate,
    Fin.val_cast, apply_ite labelBits]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · rw [labelBits_add, labelBits_add, ← labelWord_ofFn, ← labelWord_ofFn, ofFn_ofList_tweak,
      ofFn_ofList_tweak, labelBits_labelOfWord (length_simLabel _ _ _),
      ofFn_labelOfWord_fst (length_simLabel _ _ _), ofFn_labelOfWord_fst (length_simLabel _ _ _)]
  · have hq : f.val.n + (toCircuit f).size = f.val.n + f.val.q := by rw [size_toCircuit]
    rw [labelBits_labelOfWord (length_simLabel _ _ _), hq]

/-- **The simulated view is the typed simulator's.** For every valid circuit `f`, the simulated
view for the topology of `f` and the output `y` is the words of the typed simulated view of
`toCircuit f`, with the wire labels and filler rows read from the coins. -/
theorem simViewWord_eq (k : ℕ) (f : ValidCircuit) (y coins : List Bool) :
    simViewWord family k y f.val.topo coins = viewWord k (toCircuit f).topology
      (simulateWith (toCircuit f).topology (PRF.label (PRF.atLevel family (k + 1)))
        (slotTweak _ k) (BitString.ofList f.val.m y) (simWireLabels k coins)
        (simFillerRows k _ coins)) := by
  have hrow (g : Fin (toCircuit f).size) (i : Fin 4) :=
    labelBits_simulateWith family k f (BitString.ofList f.val.m y) coins g i.isLt
  simp only [simViewWord, viewWord, encodeFn, encodeBody, PrvView.mk.injEq]
  refine ⟨encFn_ofFn_eq_of_gate_eq (size_toCircuit f) _ _ fun g => by
      simp only [gateWord_toCircuit, hrow]; rfl, ?_, ?_⟩
  · simp only [simulateWith, simWireLabels, labelBits_labelOfWord (length_simLabel _ _ _),
      Wire.toNat_input, topo]
  · apply List.ext_getElem (by simp [topo])
    intro o _ h₂
    have ho := toNat_outputs_toCircuit f ⟨o, by simpa using h₂⟩
    simp only [List.getElem_ofFn, simulateWith, simWireLabels, labelOfWord_snd, Circuit.topology,
      ho, BitString.ofList, Bool.add_eq_xor, topo]

/-- **The simulator samples the typed simulator's view.** For every valid circuit `f` and output
`y`, the simulator on the topology of `f` samples the words of the typed simulator's view of
`toCircuit f`. -/
theorem eval_simWord (k : ℕ) (f : ValidCircuit) (y : List Bool) :
    ProbComp.eval (simWord family k y (phiTopo.phi f)) =
      (ProbComp.eval (simulate (toCircuit f).topology (PRF.label (PRF.atLevel family (k + 1)))
        (slotTweak _ k) (BitString.ofList f.val.m y))).map (viewWord k _) :=
  eval_sampleList_map_eq_map_uniform
    (fun coins => (simWireLabels k coins, simFillerRows k (toCircuit f).topology coins))
    (by
      simpa only [phiTopo, topo, size_toCircuit] using
        uniformList_map_simCoins k _ (arity_topology_toCircuit f))
    (simViewWord_eq family k f y)

/-- **Simulated views decode to the output.** For every valid topology `t`, every output `y` of
`t.m` bits and all coins, decoding the evaluation of the simulated garbled input gives `y`. -/
theorem decodeWord_evalWord_simViewWord (k : ℕ) (t : ValidTopo) {y : List Bool}
    (hy : y.length = t.val.m) (coins : List Bool) :
    decodeWord (simViewWord family k y t.val coins).decInfo
      (evalWord family (simViewWord family k y t.val coins).fn
        (simViewWord family k y t.val coins).input) = some y := by
  rw [show t.val = (mTopoInv t).val.topo from rfl, simViewWord_eq]
  exact decodeWord_evalWord_of_simViewWord_eq hy _ rfl
    (evalWord_encodeFn family k (mTopoInv t) _ _ _ (evalStep_simulateWith _ _ _ _ _ _))

/-! ### Efficiency -/

section Efficiency

open Turing.MultiTapeTM

variable {family}

/-- A label read at or beyond the end of the coins is the all-`false` word, wherever it is read. -/
private theorem simLabel_min (k : ℕ) (coins : List Bool) (v : ℕ) :
    simLabel k coins (min coins.length v) = simLabel k coins v := by
  rcases le_total coins.length v with h | h
  · have hbeyond {u : ℕ} (hu : coins.length ≤ u) :
        simLabel k coins u = List.replicate (k + 2) false := by
      simp only [simLabel, BitString.listRow]
      rw [List.drop_eq_nil_of_le (by nlinarith), List.nil_append, List.take_of_length_le (by simp)]
    rw [min_eq_left h, hbeyond le_rfl, hbeyond h]
  · exact congrArg (simLabel k coins) (min_eq_right h)

/-- Row `i` of gate `g` of the simulated table, from the 0-indexed argument wires `a` and `b`. -/
private def simRowData (k n q : ℕ) (coins : List Bool) (a b g i : ℕ) : List Bool :=
  let la := simLabel k coins a
  let lb := simLabel k coins b
  if i = (if la.getD (k + 1) false then 2 else 0) + (if lb.getD (k + 1) false then 1 else 0) then
    List.zipWith xor (simLabel k coins (n + g))
      (List.zipWith xor (labelWord family k (la.take (k + 1)) (tweak k g i 0))
        (labelWord family k (lb.take (k + 1)) (tweak k g i 1)))
  else simLabel k coins (n + q + 4 * g + i)

/-- The simulated view from the data of the topology: the body is `bodyWith` of the gate list,
with the rows `simRowData` on argument wires capped at the length of the coins. -/
private theorem simViewWord_eq_data (k : ℕ) (y : List Bool) (t : Topo) (coins : List Bool) :
    simViewWord family k y t coins =
      ⟨encFn ((k, t.n, t.m, t.gateList.length), bodyWith t.n t.gateList.length (coins.length + 1)
          (fun g => (t.gateList.getD g (0, 0)).1) (fun g => (t.gateList.getD g (0, 0)).2)
          (fun g a b i => simRowData (family := family) k t.n t.gateList.length coins a b g i)),
        ((List.range t.n).map (simLabel k coins)).flatten,
        (List.range t.m).map fun o =>
          permOf (simLabel k coins (t.n + t.gateList.length - t.m + o)) (k + 1) ^^ permOf y o⟩ := by
  have hgate (g : Fin t.q) : t.gateList.getD g (0, 0) = (t.A g, t.B g) := by
    simp [Topo.gateList, List.getD_eq_getElem?_getD]
  have hcap (V : ℕ) : min (coins.length + 1) V - 1 = min coins.length (V - 1) := by omega
  simp only [simViewWord, Topo.length_gateList, List.map_range_eq_ofFn]
  rw [bodyWith_eq_ofFn t.A t.B (simRow family k t coins) (fun g => by rw [hgate])
    (fun g => by rw [hgate]) (fun g i => by simp only [simRow, simRowData, hcap, simLabel_min])]
  rfl

variable (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
  (encProd encBits encBits) encBits)

attribute [local fun_prop] labelWord_polyTime tweak_polyTime wireWidth_polyTime permOf_polyTime

/-- Labels of the simulator's coins are read in polynomial time. -/
theorem simLabel_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k v : γ → ℕ}
    {coins : γ → List Bool} (hk : ComputableInPolyTime k encIn encUnary)
    (hcoins : ComputableInPolyTime coins encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => simLabel (k x) (coins x) (v x)) encIn encBits := by
  fun_prop [simLabel]

attribute [local fun_prop] simLabel_polyTime

/-- Input query to the point-and-permute simulator: security parameter, output, and topology. -/
private structure SimQuery where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Target output bits. -/
  output : List Bool
  /-- Validated circuit topology. -/
  topo : ValidTopo

private enc_structure encSimQuery : SimQuery where
  secParam : encUnary,
  output : encBits,
  topo : encValidTopo

/-- Simulator query paired with sampled coin bits for `simViewWord`. -/
private structure SimViewInput where
  /-- Security parameter, output word, and valid topology. -/
  query : SimQuery
  /-- Simulator random coins. -/
  coins : List Bool

private enc_structure encSimViewInput : SimViewInput where
  query : encSimQuery,
  coins : encBits

/-- Full input to `simRowData`: view input paired with gate and row coordinates. -/
private structure SimRowInput where
  /-- Simulator query and coins. -/
  view : SimViewInput
  /-- Gate index in the circuit topology. -/
  gateIdx : ℕ
  /-- Zero-indexed first input wire. -/
  wireA : ℕ
  /-- Zero-indexed second input wire. -/
  wireB : ℕ
  /-- Row index in `{0, 1, 2, 3}`. -/
  rowIdx : ℕ

private enc_structure encSimRowInput : SimRowInput where
  view : encSimViewInput,
  gateIdx : encUnary,
  wireA : encUnary,
  wireB : encUnary,
  rowIdx : encUnary

/-- Encoding a garbled function header and body with `encFn` runs in polynomial time. -/
theorem encFn_polyTime {γ : Type} {encIn : γ ↪ List Bool} {k n m q : γ → ℕ}
    {body : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary) (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) (hq : ComputableInPolyTime q encIn encUnary)
    (hbody : ComputableInPolyTime body encIn encBits) :
    ComputableInPolyTime (fun x => encFn ((k x, n x, m x, q x), body x)) encIn encBits :=
  ((hk.prod (hn.prod (hm.prod hq))).prod hbody).encoding_comp

/-- **Generic PPT compiler for coin-seeded simulators.** Any simulator that draws
`coinLen (toIn a)` fair coins and returns `simView (toIn a, coins)` is uniform strict PPT
on `encA` whenever `toIn` preserves encoded words (`∀ a, encA a = encIn (toIn a)`) and
`coinLen` (in unary) and `simView` are computable in polynomial time. -/
theorem isPPTOn_sampleList_simWord {α In β : Type}
    {encA : α ↪ List Bool} {encIn : In ↪ List Bool} {encOut : β ↪ List Bool}
    {prog : α → ProbComp β} {coinLen : In → ℕ} {simView : In × List Bool → β} (toIn : α → In)
    (henc : ∀ a, encA a = encIn (toIn a))
    (hcoin : ComputableInPolyTime coinLen encIn encUnary)
    (hview : ComputableInPolyTime simView (encProd encIn encBits) encOut)
    (hprog : ∀ a, prog a = do
      let coins ← BitString.sampleList (coinLen (toIn a))
      return simView (toIn a, coins)) :
    IsPPTOn encA encOut prog :=
  (IsPPTOn.of_seeded hcoin hview).congr_enc toIn henc fun a => by
    simp only [hprog, bind_pure_comp]

include hf in
private theorem simViewWord_polyTime :
    ComputableInPolyTime (fun p : SimViewInput =>
      simViewWord family p.query.secParam p.query.output p.query.topo.val p.coins)
      encSimViewInput encPrvView := by
  simp only [simViewWord_eq_data]
  have hrowStruct : ComputableInPolyTime
      (fun p : SimRowInput =>
        simRowData (family := family) p.view.query.secParam p.view.query.topo.val.n
          p.view.query.topo.val.gateList.length p.view.coins p.wireA p.wireB p.gateIdx p.rowIdx)
      encSimRowInput encBits := by
    realize_ppt [simRowData]
  have hrow : ComputableInPolyTime
      (fun (v, (g, (a, (b, i)))) =>
        simRowData (family := family) v.query.secParam v.query.topo.val.n
          v.query.topo.val.gateList.length v.coins a b g i)
      (encProd encSimViewInput
        (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) encBits :=
    hrowStruct.comp (.of_eq (f := fun (v, (g, (a, (b, i)))) => SimRowInput.mk v g a b i)
      fun _ => rfl)
  exact encPrvView_mk_polyTime
    (encFn_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (bodyWith_polyTime (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) hrow))
    (by realize_ppt) (by realize_ppt)

include hf in
/-- **The simulator is PPT.** For every family computed in polynomial time, the simulator runs in
uniform strict probabilistic polynomial time on the parameter in unary, the output and the encoded
topology. -/
theorem isPPTOn_simWord :
    IsPPTOn (encProd encUnary (encProd encBits encValidTopo)) encPrvView
      (fun (k, y, t) => simWord family k y t) :=
  isPPTOn_sampleList_simWord (fun (k, y, t) => (⟨k, y, t⟩ : SimQuery)) (fun _ => rfl)
    (coinLen := fun q => simCoinLen q.secParam q.topo.val.n q.topo.val.q)
    (by realize_ppt [simCoinLen])
    ((simViewWord_polyTime hf).comp (.of_eq (f := fun p : SimQuery × List Bool => ⟨p.1, p.2⟩)
      fun _ => rfl))
    fun (_, _, _) => rfl

end Efficiency

end Cslib.Crypto.Garbling.PointPermute
