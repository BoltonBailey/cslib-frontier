/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.Garbling.Basic
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Languages.Probabilistic.Oracle.Tabulate
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Simulation-based privacy of garbled circuits

The evaluator of a garbled circuit sees a `View`: the garbled table, one label per input wire and
the output decoding information. Privacy in the simulation sense of Bellare, Hoang and Rogaway
[BellareHoangRogaway2012] with topology side information asks for a simulator that produces an
indistinguishable view from the circuit's topology and its output alone. The simulator `simulate`
samples one uniform label per wire, writes in each gate's row named by its arguments' labels the
gate's label masked under their keys, fills every other row uniformly, and sets the decoding bits
so that the output labels decode to the output. It never sees the gate operations or the input.

The concrete per-instance step `advantage_realGame_simGame_le` bounds the advantage of every
distinguisher `D` between the real view and the simulated view, for a circuit `C` and an input `x`,
by the sum over the `n + C.size` wires of the PRF advantage of an explicit reduction
`reduction C I F tw x D j` against `F`, provided the tweaks of distinct argument slots are
distinct. The proof is a hybrid argument over the wires in wire-number order: hybrid `j` replaces
by uniform values the rows that read an inactive label on a wire numbered below `j`. The reduction
for wire `j` embeds the PRF key as the inactive key of wire `j`: with the keyed oracle it produces
hybrid `j` exactly (`PRF.realExperiment` side), and with a random function hybrid `j + 1` exactly
(`PRF.idealExperiment` side).
Each reduction reads the oracle up front at the tweaks of all argument slots, with at most one
query per slot (`isQueryBounded_reduction`), and runs `D` once. Both laws hold for every `j`
(`eval_realExperiment_reduction`, `eval_idealExperiment_reduction`): from wire `n + C.size` on no
slot is a target and every hybrid is the simulated experiment (`hybridGame_of_le`), so a reduction
may draw its step from a range larger than the number of wires.

Tweak injectivity is needed. Take a row that reads one wire twice with the same colour. If its
two argument slots had equal tweaks, their mask terms would be equal and cancel in the `Bool`
component, so for a binary gate that row's colour bit would be sent in the clear. The identity on
`Slot C.topology` is an injective tweak map.

The simulator is correct: on an ordered topology every simulated view decodes to the output
(`View.run_simulateWith`).

This is the single-instance form of simulation privacy: the circuit, input and distinguisher are
fixed, so a bound uniform over a class of distinguishers follows by bounding the PRF advantage of
the corresponding reductions. No bound holds for arbitrary distinguishers, since an exhaustive
key search distinguishes once `K` is fixed. In the prv.sim game of [BellareHoangRogaway2012] the
adversary itself chooses the circuit and the input, possibly at random and keeping state for its
guess. For point-and-permute garbling that game is treated in
`CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Reduction`, which runs the hybrids and
reductions of this file on the adversary's choice (`PointPermute.prvSimAdvantage_simWord_eq`), and
`PseudorandomFunction.prvSim_pointPermute` in
`CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Privacy` is the asymptotic `prv.sim` theorem
for that scheme over valid conventional circuits. Running time is not tracked here: there are no
cost bounds for garbling, evaluation, the simulator or the reductions.

## Main definitions

* `Cslib.Crypto.Garbling.View`: what the evaluator sees.
* `Cslib.Crypto.Garbling.simulateWith`, `Cslib.Crypto.Garbling.simulate`: the simulator.
* `Cslib.Crypto.Garbling.realGame`, `Cslib.Crypto.Garbling.simGame`: the privacy experiments.
* `Cslib.Crypto.Garbling.hybridView`, `Cslib.Crypto.Garbling.hybridGame`: the hybrid views and
  experiments.
* `Cslib.Crypto.Garbling.slotEnum`: canonical computable enumeration of argument slots.
* `Cslib.Crypto.Garbling.reduction`: the PRF adversary for one hybrid step.

## Main results

* `Cslib.Crypto.Garbling.mem_slotEnum`: every argument slot appears in `slotEnum`.
* `Cslib.Crypto.Garbling.flatMap_range_two_pow_finRange_eq_ofFn`: binary-gate row/slot
  flattening as an 8-element `List.ofFn`.

* `Cslib.Crypto.Garbling.View.run_simulateWith`: simulated views decode to the output.
* `Cslib.Crypto.Garbling.isQueryBounded_reduction`: at most one query per slot.
* `Cslib.Crypto.Garbling.eval_realExperiment_reduction`,
  `Cslib.Crypto.Garbling.eval_idealExperiment_reduction`: reduction `j` plays hybrid `j` against
  the keyed function and hybrid `j + 1` against a random function.
* `Cslib.Crypto.Garbling.advantage_realGame_simGame_le`: the concrete per-instance hybrid bound, a
  sum of PRF advantages.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [Y. Lindell, B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
-/

public section

namespace Cslib.Crypto.Garbling

open Cslib.Circuits Probability

universe v

variable {σ : Signature.{v}} {n m s : ℕ} {K T : Type}

/-- What the evaluator of a garbled circuit sees: the garbled table, one label per input wire and
the output decoding information. The topology is public, as an index of the type. -/
@[ext] structure View (τ : Circuit.Topology n m s) (K : Type) where
  /-- The garbled table. -/
  table : Row τ → K × Bool
  /-- The label of each input wire. -/
  input : Fin n → K × Bool
  /-- The decoding bit of each output wire. -/
  decoding : Fin m → Bool

/-- The view of a garbled circuit on an input. -/
@[expose] def Garbled.view {τ : Circuit.Topology n m s} (G : Garbled τ K) (x : Fin n → Bool) :
    View τ K where
  table := G.table
  input := encode G.encoding x
  decoding := G.decoding

variable [AddCommGroup K]

/-- Evaluate a view and decode the result. -/
@[expose] def View.run {τ : Circuit.Topology n m s} (V : View τ K) (F : K → T → K × Bool)
    (tw : Slot τ → T) : Fin m → Bool :=
  decode V.decoding (evaluate τ F tw V.table V.input)

/-- Running the view of a garbled circuit on `x` is running the garbled circuit on `x`. -/
theorem Garbled.run_view {τ : Circuit.Topology n m s} (G : Garbled τ K) (F : K → T → K × Bool)
    (tw : Slot τ → T) (x : Fin n → Bool) : (G.view x).run F tw = G.run F tw x := rfl

/-- The simulated view for wire labels `A` and filler rows `R`: input wires carry their labels;
the row of each gate named by its arguments' colours holds the gate's label masked under their
keys; every other row is filler; the decoding bits make the output labels decode to `y`. -/
@[expose] def simulateWith (τ : Circuit.Topology n m s) (F : K → T → K × Bool) (tw : Slot τ → T)
    (y : Fin m → Bool) (A : Wire n s → K × Bool) (R : Row τ → K × Bool) : View τ K where
  table r := if r.2 = fun k => (A (τ.wires r.1 k)).2 then
      A (.gate r.1) + ∑ k, F (A (τ.wires r.1 k)).1 (tw ⟨r, k⟩)
    else R r
  input i := A (.input i)
  decoding o := (A (τ.outputs o)).2 + y o

/-- The simulated labels are a fixed point of one evaluation round of the simulated view: the row
of a gate named by its arguments' colours unmasks to the gate's label. -/
theorem evalStep_simulateWith (τ : Circuit.Topology n m s) (F : K → T → K × Bool)
    (tw : Slot τ → T) (y : Fin m → Bool) (A : Wire n s → K × Bool) (R : Row τ → K × Bool)
    (w : Wire n s) :
    evalStep τ F tw (simulateWith τ F tw y A R).table (simulateWith τ F tw y A R).input A w =
      A w := by
  cases w with
  | input i => rfl
  | gate g =>
    simp only [evalStep, simulateWith, ite_true]
    exact add_sub_cancel_right _ _

/-- **Simulator correctness**: on an ordered topology every simulated view decodes to `y`. -/
theorem View.run_simulateWith {τ : Circuit.Topology n m s} (hτ : τ.IsOrdered)
    (F : K → T → K × Bool) (tw : Slot τ → T) (y : Fin m → Bool) (A : Wire n s → K × Bool)
    (R : Row τ → K × Bool) : (simulateWith τ F tw y A R).run F tw = y := by
  funext o
  rw [View.run, evaluate_eq_of_evalStep hτ F tw _ _ A (evalStep_simulateWith τ F tw y A R)]
  simp only [decode, Function.comp_apply, simulateWith]
  rw [← add_assoc, BooleanRing.add_self, zero_add]

/-! ### Hybrid views -/

/-- The active colour of each wire on input `x`: its plaintext value plus its permutation bit. -/
@[expose] def activeColour (C : Circuit σ n m) (I : Interpretation σ Bool) (x : Fin n → Bool)
    (perm : Wire n C.size → Bool) (w : Wire n C.size) : Bool :=
  C.program.trace I x w + perm w

/-- A row is hidden below `j` when it reads an inactive colour, for the active colours `a`, on
some wire numbered below `j`. -/
@[expose] def IsHidden {τ : Circuit.Topology n m s} (a : Wire n s → Bool) (j : ℕ) (r : Row τ) :
    Prop :=
  ∃ k, r.2 k ≠ a (τ.wires r.1 k) ∧ (τ.wires r.1 k).toNat < j

instance {τ : Circuit.Topology n m s} (a : Wire n s → Bool) (j : ℕ) (r : Row τ) :
    Decidable (IsHidden a j r) :=
  inferInstanceAs (Decidable (∃ k, r.2 k ≠ a (τ.wires r.1 k) ∧ (τ.wires r.1 k).toNat < j))

/-- Argument slot `k` of row `r` is a target of step `j` when it reads the inactive colour, for
the active colours `a`, of wire `j`. -/
@[expose] def IsTarget {τ : Circuit.Topology n m s} (a : Wire n s → Bool) (j : ℕ) (r : Row τ)
    (k : Fin (τ.arity r.1)) : Prop :=
  r.2 k ≠ a (τ.wires r.1 k) ∧ (τ.wires r.1 k).toNat = j

instance {τ : Circuit.Topology n m s} (a : Wire n s → Bool) (j : ℕ) (r : Row τ)
    (k : Fin (τ.arity r.1)) : Decidable (IsTarget a j r k) :=
  inferInstanceAs (Decidable (r.2 k ≠ a (τ.wires r.1 k) ∧ (τ.wires r.1 k).toNat = j))

/-- Hybrid view `j` with oracle `O`: rows hidden below wire `j` are taken from `R`; in the other
rows, the mask term of each target slot of step `j` is the oracle's answer. -/
@[expose] def hybridView (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : Fin n → Bool) (j : ℕ) (key : Wire n C.size × Bool → K)
    (perm : Wire n C.size → Bool) (R : Row C.topology → K × Bool)
    (O : Slot C.topology → K × Bool) : View C.topology K where
  table r := if IsHidden (activeColour C I x perm) j r then R r else
    plainRow C I key perm r + ∑ k, if IsTarget (activeColour C I x perm) j r k then O ⟨r, k⟩
      else F (key (C.topology.wires r.1 k, r.2 k)) (tw ⟨r, k⟩)
  input := encode (inputEncoding key perm) x
  decoding := outputDecoding C perm

/-- From wire `n + C.size` on, no slot is a target, so the oracle is not read. -/
private theorem hybridView_eq_of_le (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool) {j : ℕ}
    (hj : n + C.size ≤ j) (key : Wire n C.size × Bool → K) (perm : Wire n C.size → Bool)
    (R : Row C.topology → K × Bool) (O O' : Slot C.topology → K × Bool) :
    hybridView C I F tw x j key perm R O = hybridView C I F tw x j key perm R O' := by
  have hno : ∀ r k, ¬ IsTarget (activeColour C I x perm) j r k := fun r k h => by
    have := Wire.toNat_lt (C.topology.wires r.1 k)
    have := h.2
    omega
  ext1
  · funext r
    simp only [hybridView, hno, ite_false]
  · rfl
  · rfl

/-- The keyed function at the slot's own key and tweak. -/
private def realOracle (C : Circuit σ n m) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (key : Wire n C.size × Bool → K) (p : Slot C.topology) : K × Bool :=
  F (key (C.topology.wires p.1.1 p.2, p.1.2 p.2)) (tw p)

private theorem hybridView_realOracle_table (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool) (j : ℕ)
    (key : Wire n C.size × Bool → K) (perm : Wire n C.size → Bool)
    (R : Row C.topology → K × Bool) (r : Row C.topology) :
    (hybridView C I F tw x j key perm R (realOracle C F tw key)).table r =
      if IsHidden (activeColour C I x perm) j r then R r else garbleTable C I F tw key perm r := by
  simp only [hybridView, realOracle, ite_self, garbleTable, rowMask]

/-- With the keyed oracle at key `k`, the reduction's view is hybrid view `j` with `k` as the
inactive key of wire `j`. -/
private theorem hybridView_update (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool) (j : ℕ)
    (w : Wire n C.size) (hw : w.toNat = j) (k : K) (key : Wire n C.size × Bool → K)
    (perm : Wire n C.size → Bool) (R : Row C.topology → K × Bool) :
    hybridView C I F tw x j key perm R (fun p => F k (tw p)) =
      hybridView C I F tw x j (Function.update key (w, !activeColour C I x perm w) k) perm R
        (realOracle C F tw (Function.update key (w, !activeColour C I x perm w) k)) := by
  ext1
  · funext r
    simp only [hybridView]
    split_ifs with h
    · rfl
    · congr 1
      · simp only [plainRow]
        rw [Function.update_of_ne]
        intro heq
        obtain ⟨rfl, hc⟩ := Prod.mk.inj heq
        have hρ : ∀ k, r.2 k = activeColour C I x perm ((C.program.lines r.1).wires k) := fun k =>
          Classical.byContradiction fun hk => h ⟨k, hk, hw ▸ C.isOrdered_topology r.1 k⟩
        have htrace : C.program.trace I x (.gate r.1) =
            I (C.program.lines r.1).op fun k => r.2 k + perm ((C.program.lines r.1).wires k) := by
          rw [C.program.trace_gate]
          congr 1 with k : 1
          simp [hρ k, activeColour, add_assoc, BooleanRing.add_self]
        simp [activeColour, htrace] at hc
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [realOracle]
        split_ifs with ht
        · obtain ⟨hne, hidx⟩ := ht
          have hwi : C.topology.wires r.1 i = w := Wire.toNat_injective (hidx.trans hw.symm)
          rw [hwi] at hne
          rw [hwi, Bool.eq_not_of_ne hne, Function.update_self]
        · rw [Function.update_of_ne]
          intro heq
          obtain ⟨hwi, hc⟩ := Prod.mk.inj heq
          exact ht ⟨by simp [hwi, hc], hwi ▸ hw⟩
  · funext i
    simp only [hybridView, encode, inputEncoding]
    rw [Function.update_of_ne]
    intro heq
    obtain ⟨rfl, hc⟩ := Prod.mk.inj heq
    simp [activeColour] at hc
  · rfl

/-- A map from a uniform input whose values are fixed off a set `U` of coordinates, and whose
translations on `U` are realized by permutations of the input, is uniform on `U`. -/
private theorem uniformOfFintype_map_eq_of_shift {Ω ι L : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype ι] [DecidableEq ι] [AddCommGroup L] [Fintype L]
    (U : ι → Prop) [DecidablePred U] (z : ι → L) (f : Ω → ι → L)
    (hout : ∀ ω i, ¬ U i → f ω i = z i)
    (hshift : ∀ c : ι → L, ∃ e : Equiv.Perm Ω, ∀ ω i, U i → f (e ω) i = f ω i + c i) :
    (PMF.uniformOfFintype Ω).map f =
      (PMF.uniformOfFintype ({i // U i} → L)).map fun u i => if h : U i then u ⟨i, h⟩ else z i := by
  let extend : ({i // U i} → L) → ι → L := fun u i => if h : U i then u ⟨i, h⟩ else z i
  have hf : f = extend ∘ fun ω (i : {i // U i}) => f ω i := by
    funext ω i
    by_cases h : U i
    · simp [extend, h]
    · simp [extend, h, hout ω i h]
  rw [hf, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_of_shift]
  intro c
  obtain ⟨e, he⟩ := hshift (fun i => if h : U i then c ⟨i, h⟩ else 0)
  exact ⟨e, fun ω => funext fun i => by simp [he _ _ i.property, i.property]⟩

variable [Fintype K] [Nonempty K]

/-! ### Experiments -/

/-- The simulator: uniform wire labels and uniform filler rows. It sees only the topology, the
public keyed function and tweaks, and the output. -/
@[expose] noncomputable def simulate (τ : Circuit.Topology n m s) (F : K → T → K × Bool)
    (tw : Slot τ → T) (y : Fin m → Bool) : ProbComp (View τ K) := do
  let A ← ProbComp.uniform (Wire n s → K × Bool)
  let R ← ProbComp.uniform (Row τ → K × Bool)
  return simulateWith τ F tw y A R

/-- The real privacy experiment: garble `C`, and run `D` on the view of the garbled circuit on
`x`. -/
@[expose] noncomputable def realGame (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (D : View C.topology K → ProbComp Bool) : Game :=
  ProbComp.eval do
    let G ← garble C I F tw
    D (G.view x)

/-- The simulated privacy experiment: run `D` on a view simulated from the topology of `C` and
its output on `x`. -/
@[expose] noncomputable def simGame (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (D : View C.topology K → ProbComp Bool) : Game :=
  ProbComp.eval do
    let V ← simulate C.topology F tw (C.eval I x)
    D V

/-! ### The hybrid argument -/

/-- Hybrid experiment `j`: uniform keys, permutation bits and filler rows, and `D` run on hybrid
view `j` with the keyed function in every slot. Hybrid `0` is the real experiment
(`hybridGame_zero`) and every hybrid from `n + C.size` on is the simulated one
(`hybridGame_of_le`). -/
noncomputable def hybridGame (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (D : View C.topology K → ProbComp Bool) (j : ℕ) : Game :=
  ProbComp.eval do
    let key ← ProbComp.uniform (Wire n C.size × Bool → K)
    let perm ← ProbComp.uniform (Wire n C.size → Bool)
    let R ← ProbComp.uniform (Row C.topology → K × Bool)
    D (hybridView C I F tw x j key perm R (realOracle C F tw key))

/-- Canonical computable enumeration of `Slot τ`: gates `0, ..., s - 1`, then for each gate the
`2 ^ (τ.arity g)` rows in big-endian row-index order, then argument slots `0, ..., τ.arity g - 1`.
-/
@[expose] def slotEnum (τ : Circuit.Topology n m s) : List (Slot τ) :=
  (List.finRange s).flatMap fun g =>
    (List.range (2 ^ τ.arity g)).flatMap fun i =>
      (List.finRange (τ.arity g)).map fun a =>
        ⟨⟨g, fun b => i.testBit (τ.arity g - 1 - b.val)⟩, a⟩

/-- For a binary gate (`a = 2`), flattening its `2 ^ a` rows and `a` argument slots yields the
8-element `List.ofFn` indexed by `(j / 2, j % 2)`. -/
theorem flatMap_range_two_pow_finRange_eq_ofFn {α : Type} {a : ℕ} (ha : a = 2)
    (F : ℕ → Fin a → α) :
    ((List.range (2 ^ a)).flatMap fun i => (List.finRange a).map (F i)) =
      List.ofFn fun j : Fin 8 =>
        F (j.val / 2) (Fin.cast ha.symm ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩) := by
  subst ha
  simp [List.range_succ, List.finRange_succ, List.ofFn_succ]

/-- Every argument slot of `τ` appears in the canonical enumeration `slotEnum τ`. -/
theorem mem_slotEnum (τ : Circuit.Topology n m s) (p : Slot τ) : p ∈ slotEnum τ := by
  rcases p with ⟨⟨g, ρ⟩, a⟩
  let i := BitString.equivFin (τ.arity g) (ρ ∘ Fin.rev)
  simp only [slotEnum, List.mem_flatMap, List.mem_finRange, List.mem_range, List.mem_map, true_and]
  refine ⟨g, i.val, i.isLt, a, ?_⟩
  congr 2
  funext b
  simpa only [Fin.val_rev, Nat.sub_sub, Nat.add_comm 1, Function.comp_apply, Fin.rev_rev] using
    BitString.testBit_equivFin (ρ ∘ Fin.rev) b.rev

private theorem nodup_slotEnum (τ : Circuit.Topology n m s) : (slotEnum τ).Nodup := by
  rw [slotEnum, List.nodup_flatMap]
  refine ⟨fun g _ => List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_finRange (τ.arity g)).map
      fun a a' h => by cases h; rfl,
    (List.nodup_range (n := 2 ^ τ.arity g)).pairwise_of_forall_ne fun i hi i' hi' hne p hp hp' => by
      simp only [List.mem_map, List.mem_finRange, true_and] at hp hp'
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨a', ha'⟩ := hp'
      have hρ := eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst ha')).2
      exact hne (congrArg Fin.val ((BitString.equivFin (τ.arity g)).symm.injective
        (funext fun b => by
          have hb := b.isLt
          have hsub : τ.arity g - 1 - (τ.arity g - (b.val + 1)) = b.val := by omega
          simpa only [BitString.equivFin_symm_apply, Fin.val_rev, hsub] using
            (congrFun hρ b.rev).symm) :
        (⟨i, List.mem_range.mp hi⟩ : Fin (2 ^ τ.arity g)) = ⟨i', List.mem_range.mp hi'⟩))⟩,
    (List.nodup_finRange s).pairwise_of_forall_ne fun g _ g' _ hne p hp hp' => by
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_finRange, true_and]
        at hp hp'
      obtain ⟨_, _, _, rfl⟩ := hp
      obtain ⟨_, _, _, h⟩ := hp'
      exact hne (Sigma.mk.inj (congrArg Sigma.fst h)).1.symm⟩

private theorem length_slotEnum (τ : Circuit.Topology n m s) :
    (slotEnum τ).length = Fintype.card (Slot τ) := by
  classical
  have huniv : (slotEnum τ).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun p => List.mem_toFinset.mpr (mem_slotEnum τ p)
  rw [← List.toFinset_card_of_nodup (nodup_slotEnum τ), huniv, Finset.card_univ]

/-- The PRF adversary for hybrid step `j`: sample keys, permutation bits and filler rows, query
the oracle at the tweak of every argument slot in canonical `slotEnum` order, build hybrid view `j`
with the answers in place of the mask terms on the inactive colour of wire `j`, and run `D` on
it. -/
@[expose] noncomputable def reduction (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (D : View C.topology K → ProbComp Bool) (j : ℕ) :
    ProbOracleComp (fun _ : T => K × Bool) Bool := do
  let key ← ProbOracleComp.sample (ProbComp.uniform (Wire n C.size × Bool → K))
  let perm ← ProbOracleComp.sample (ProbComp.uniform (Wire n C.size → Bool))
  let R ← ProbOracleComp.sample (ProbComp.uniform (Row C.topology → K × Bool))
  let O ← ProbOracleComp.tabulate tw (slotEnum C.topology)
  ProbOracleComp.sample (D (hybridView C I F tw x j key perm R O))

/-- Each reduction makes at most one oracle query per argument slot of the garbled table. -/
theorem isQueryBounded_reduction (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (D : View C.topology K → ProbComp Bool) (j : ℕ) :
    (reduction C I F tw x D j).IsQueryBounded (Fintype.card (Slot C.topology)) := by
  refine ProbOracleComp.isCostBounded_sample_bind fun key =>
    ProbOracleComp.isCostBounded_sample_bind fun perm =>
      ProbOracleComp.isCostBounded_sample_bind fun R => ?_
  simpa only [length_slotEnum] using
    (ProbOracleComp.isQueryBounded_tabulate (R := K × Bool) tw
      (slotEnum C.topology)).bind_zero_right fun O =>
      ProbOracleComp.IsQueryBounded.sample (D (hybridView C I F tw x j key perm R O))

/-- Against a table `f`, the reduction samples hybrid view `j` with the table at the slots' tweaks
in place of the target mask terms. -/
theorem eval_run_reduction (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (D : View C.topology K → ProbComp Bool) (j : ℕ) (f : T → K × Bool) :
    ProbComp.eval ((reduction C I F tw x D j).run fun t => pure (f t)) =
      (PMF.uniformOfFintype (Wire n C.size × Bool → K)).bind fun key =>
        (PMF.uniformOfFintype (Wire n C.size → Bool)).bind fun perm =>
          (PMF.uniformOfFintype (Row C.topology → K × Bool)).bind fun R =>
            ProbComp.eval (D (hybridView C I F tw x j key perm R fun p => f (tw p))) := by
  simp only [ProbOracleComp.run, reduction, interp_norm, ProbOracleComp.interpret_tabulate,
    pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, mem_slotEnum, ite_true]

/-- Hybrid `0` is the real experiment. -/
theorem hybridGame_zero (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (D : View C.topology K → ProbComp Bool) :
    hybridGame C I F tw x D 0 = realGame C I F tw x D := by
  have hv : ∀ key perm R, hybridView C I F tw x 0 key perm R (realOracle C F tw key) =
      (garbleWith C I F tw key perm).view x := by
    intro key perm R
    ext1
    · funext r
      rw [hybridView_realOracle_table, ite_eq_right]
      · rfl
      · exact fun ⟨_, _, hk⟩ => Nat.not_lt_zero _ hk
    · rfl
    · rfl
  simp only [hybridGame, realGame, garble, hv, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.bind_const]

/-- Every hybrid from `n + C.size` on is the simulated experiment. -/
theorem hybridGame_of_le (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (D : View C.topology K → ProbComp Bool) {j : ℕ} (hj : n + C.size ≤ j) :
    hybridGame C I F tw x D j = simGame C I F tw x D := by
  have hv : ∀ key perm R, hybridView C I F tw x j key perm R (realOracle C F tw key) =
      simulateWith C.topology F tw (C.eval I x)
        (fun w => (key (w, activeColour C I x perm w), activeColour C I x perm w)) R := by
    intro key perm R
    ext1
    · funext r
      rw [hybridView_realOracle_table]
      obtain ⟨g, ρ⟩ := r
      simp only [simulateWith]
      by_cases h : ρ = fun k => activeColour C I x perm (C.topology.wires g k)
      · subst h
        rw [ite_eq_right, ite_eq_left rfl]
        · simp only [garbleTable, rowMask]
          exact congrArg (· + _) (plainRow_trace C I key perm x g)
        · rintro ⟨k, hk, -⟩
          exact hk rfl
      · rw [ite_eq_right h, ite_eq_left]
        obtain ⟨k, hk⟩ := Function.ne_iff.mp h
        exact ⟨k, hk, (Wire.toNat_lt _).trans_le hj⟩
    · rfl
    · funext o
      change perm (C.outputs o) = C.program.trace I x (C.outputs o) + perm (C.outputs o) +
        C.program.trace I x (C.outputs o)
      rw [add_comm, ← add_assoc, BooleanRing.add_self, zero_add]
  simp only [hybridGame, simGame, simulate, hv, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  conv_rhs =>
    enter [2, A]
    rw [← PMF.bind_const (PMF.uniformOfFintype (Wire n C.size → K))
      ((PMF.uniformOfFintype (Row C.topology → K × Bool)).bind fun R =>
        ProbComp.eval (D (simulateWith C.topology F tw (C.eval I x) A R)))]
  relabel_uniform (fun p : (Wire n C.size × Bool → K) × (Wire n C.size → Bool) =>
    (fun w => (p.1 (w, C.program.trace I x w + p.2 w), C.program.trace I x w + p.2 w),
     fun w => p.1 (w, !(C.program.trace I x w + p.2 w)))) with p
  · rintro ⟨key₁, perm₁⟩ ⟨key₂, perm₂⟩ h
    obtain ⟨hA, hB⟩ := Prod.mk.inj h
    have hperm : perm₁ = perm₂ := funext fun w => by
      have hc := congrArg Prod.snd (congr_fun hA w)
      simpa [add_assoc, BooleanRing.add_self] using congrArg (C.program.trace I x w + ·) hc
    refine Prod.ext (funext fun ⟨w, c⟩ => ?_) hperm
    subst hperm
    by_cases hc : c = C.program.trace I x w + perm₁ w
    · subst hc
      exact congrArg Prod.fst (congr_fun hA w)
    · rw [Bool.eq_not_of_ne hc]
      exact congr_fun hB w
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, mul_pow]
    rw [show Fintype.card (Wire n C.size) * 2 =
      Fintype.card (Wire n C.size) + Fintype.card (Wire n C.size) by omega, pow_add]
    ring

/-- Against the keyed oracle, reduction `j` plays hybrid `j`. -/
theorem eval_realExperiment_reduction (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (D : View C.topology K → ProbComp Bool) (j : ℕ) :
    ProbComp.eval (PRF.realExperiment F (reduction C I F tw x D j)) =
      hybridGame C I F tw x D j := by
  by_cases hj : j < n + C.size
  swap
  · simp only [PRF.realExperiment, hybridGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      eval_run_reduction,
      fun a key perm R => hybridView_eq_of_le C I F tw x (Nat.le_of_not_lt hj) key perm R
        (fun p => F a (tw p)) (realOracle C F tw key),
      PMF.bind_const]
  let w : Wire n C.size := Wire.ofNat j hj
  have hw : w.toNat = j := Wire.toNat_ofNat j hj
  simp only [PRF.realExperiment, hybridGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    eval_run_reduction, hybridView_update C I F tw x j w hw]
  pmf_hoist (PMF.uniformOfFintype (Wire n C.size → Bool))
  congr 1 with perm : 1
  conv_rhs =>
    rw [← Cslib.Probability.PMF.uniformOfFintype_update (w, !activeColour C I x perm w) (γ := K)]
  simp only [pmf_norm]

variable [Fintype T] [DecidableEq T]

/-- Against a random function, reduction `j` plays hybrid `j + 1`, when distinct slots have
distinct tweaks. -/
theorem eval_idealExperiment_reduction (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (htw : Function.Injective tw)
    (x : Fin n → Bool) (D : View C.topology K → ProbComp Bool) (j : ℕ) :
    ProbComp.eval (PRF.idealExperiment (reduction C I F tw x D j)) =
      hybridGame C I F tw x D (j + 1) := by
  classical
  simp only [PRF.idealExperiment, hybridGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    eval_run_reduction]
  pmf_swap with key perm
  let Ω := (T → K × Bool) × (Row C.topology → K × Bool)
  let G : (Row C.topology → K × Bool) → PMF Bool := fun tab =>
    ProbComp.eval (D ⟨tab, encode (inputEncoding key perm) x, outputDecoding C perm⟩)
  let Tl : Ω → Row C.topology → K × Bool := fun ω =>
    (hybridView C I F tw x j key perm ω.2 fun p => ω.1 (tw p)).table
  let Tr : Ω → Row C.topology → K × Bool := fun ω =>
    (hybridView C I F tw x (j + 1) key perm ω.2 (realOracle C F tw key)).table
  let a := activeColour C I x perm
  have hmap (Tfn : Ω → Row C.topology → K × Bool) :
      ((PMF.uniformOfFintype (T → K × Bool)).bind fun f =>
        (PMF.uniformOfFintype (Row C.topology → K × Bool)).bind fun R => G (Tfn (f, R))) =
      ((PMF.uniformOfFintype Ω).map Tfn).bind G := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
    simp only [pmf_norm]
  refine (hmap Tl).trans ((congrArg (fun μ => PMF.bind μ G) ?_).trans
    ((PMF.bind_const (PMF.uniformOfFintype (T → K × Bool)) _).symm.trans (hmap Tr)).symm)
  let z : Row C.topology → K × Bool := garbleTable C I F tw key perm
  have houtL : ∀ ω r, ¬ IsHidden a (j + 1) r → Tl ω r = z r := by
    intro ω r hr
    simp only [Tl, hybridView, z, garbleTable, rowMask]
    rw [ite_eq_right fun ⟨k, hk, hlt⟩ => hr ⟨k, hk, Nat.lt_succ_of_lt hlt⟩]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_right fun ⟨hk, heq⟩ => hr ⟨k, hk, heq ▸ Nat.lt_succ_self _⟩]
  have houtR : ∀ ω r, ¬ IsHidden a (j + 1) r → Tr ω r = z r := by
    intro ω r hr
    simp only [Tr, hybridView, z, garbleTable, rowMask, realOracle, ite_self]
    rw [ite_eq_right hr]
  have hshiftR : ∀ c : Row C.topology → K × Bool, ∃ e : Equiv.Perm Ω,
      ∀ ω r, IsHidden a (j + 1) r → Tr (e ω) r = Tr ω r + c r := by
    intro c
    refine ⟨Equiv.addRight (0, c), fun ω r hr => ?_⟩
    simp only [Tr, hybridView, Equiv.coe_addRight]
    rw [ite_eq_left hr, ite_eq_left hr]
    rfl
  have hshiftL : ∀ c : Row C.topology → K × Bool, ∃ e : Equiv.Perm Ω,
      ∀ ω r, IsHidden a (j + 1) r → Tl (e ω) r = Tl ω r + c r := by
    intro c
    -- Shift the oracle at the tweak of the first target slot of each row by that row's shift.
    let First : Slot C.topology → Prop := fun p =>
      IsTarget a j p.1 p.2 ∧ ∀ k, IsTarget a j p.1 k → p.2 ≤ k
    let δ : T → K × Bool := fun t =>
      ∑ p : Slot C.topology, if tw p = t ∧ First p then c p.1 else 0
    refine ⟨Equiv.addRight (δ, c), fun ω r hr => ?_⟩
    by_cases h : IsHidden a j r
    · simp only [Tl, hybridView, Equiv.coe_addRight]
      rw [ite_eq_left h, ite_eq_left h]
      rfl
    · simp only [Tl, hybridView, Equiv.coe_addRight]
      rw [ite_eq_right h, ite_eq_right h]
      have hfst : (ω + (δ, c)).1 = ω.1 + δ := rfl
      rw [hfst]
      simp only [Pi.add_apply]
      have hδ : ∀ k, δ (tw ⟨r, k⟩) = if First ⟨r, k⟩ then c r else 0 := by
        intro k
        simp only [δ]
        rw [Fintype.sum_eq_single ⟨r, k⟩ fun p hp => ite_eq_right fun h => hp (htw h.1)]
        simp only [true_and]
      obtain ⟨k₁, hk₁, hlt₁⟩ := hr
      have htk₁ : IsTarget a j r k₁ :=
        ⟨hk₁, Classical.byContradiction fun _ => h ⟨k₁, hk₁, by omega⟩⟩
      let S := Finset.univ.filter fun k => IsTarget a j r k
      have hS : S.Nonempty := ⟨k₁, by simp [S, htk₁]⟩
      let k₀ := S.min' hS
      have hk₀ : First ⟨r, k₀⟩ :=
        ⟨(Finset.mem_filter.mp (S.min'_mem hS)).2, fun k hk => S.min'_le k (by simp [S, hk])⟩
      have hk₀u : ∀ k, First ⟨r, k⟩ → k = k₀ :=
        fun k hk => le_antisymm (hk.2 k₀ hk₀.1) (hk₀.2 k hk.1)
      have hsplit : (∑ k, if IsTarget a j r k then ω.1 (tw ⟨r, k⟩) + δ (tw ⟨r, k⟩) else
            F (key (C.topology.wires r.1 k, r.2 k)) (tw ⟨r, k⟩)) =
          (∑ k, if IsTarget a j r k then ω.1 (tw ⟨r, k⟩) else
            F (key (C.topology.wires r.1 k, r.2 k)) (tw ⟨r, k⟩)) +
          ∑ k, if IsTarget a j r k then δ (tw ⟨r, k⟩) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      have hδsum : (∑ k, if IsTarget a j r k then δ (tw ⟨r, k⟩) else 0) = c r := by
        rw [Fintype.sum_eq_single k₀]
        · rw [ite_eq_left hk₀.1, hδ, ite_eq_left hk₀]
        · intro k hk
          split_ifs
          · rw [hδ, ite_eq_right fun h2 => hk (hk₀u k h2)]
          · rfl
      rw [hsplit, hδsum, add_assoc]
  rw [uniformOfFintype_map_eq_of_shift (IsHidden a (j + 1)) z Tl houtL hshiftL,
    uniformOfFintype_map_eq_of_shift (IsHidden a (j + 1)) z Tr houtR hshiftR]

/-- **The per-instance hybrid bound**: a step, not the `prv.sim` theorem of
[BellareHoangRogaway2012], since the circuit, input and distinguisher are fixed and nothing is
asymptotic; for point-and-permute garbling that theorem is
`PseudorandomFunction.prvSim_pointPermute`. For every circuit `C`, input `x` and distinguisher
`D`, if distinct argument slots have distinct tweaks, the advantage of `D` between the real and the
simulated view is at most the sum, over the `n + C.size` wires, of the PRF advantage of the
reduction for that wire against `F`. The hypothesis `htw` cannot be dropped:
in a row reading one wire twice with the same colour, equal tweaks on the two slots make their
mask terms cancel in the `Bool` component. The identity tweak map, with `T = Slot C.topology`,
satisfies it. -/
theorem advantage_realGame_simGame_le (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (htw : Function.Injective tw)
    (x : Fin n → Bool) (D : View C.topology K → ProbComp Bool) :
    Game.advantage (realGame C I F tw x D) (simGame C I F tw x D) ≤
      ∑ j ∈ Finset.range (n + C.size), PRF.advantage F (reduction C I F tw x D j) := by
  rw [← hybridGame_zero, ← hybridGame_of_le C I F tw x D le_rfl]
  refine (Game.advantage_hybrid_le_sum _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [PRF.advantage, eval_realExperiment_reduction, eval_idealExperiment_reduction C I F tw htw]

end Cslib.Crypto.Garbling
