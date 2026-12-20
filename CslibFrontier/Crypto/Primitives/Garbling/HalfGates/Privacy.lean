/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.Garbling.CircularCorrelationRobust
public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Languages.Probabilistic.Oracle.Tabulate
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Per-instance reduction step for half-gates garbling

The evaluator of a half-gates garbled circuit sees a `View`: the two ciphertexts of each AND gate,
one label per input wire and the output decoding bits. Privacy in the simulation sense of
[ZahurRosulekEvans2015] asks for a simulator that produces an indistinguishable view from the
circuit and its output alone. The simulator `simulate` samples uniform input labels and a uniform
table, and sets the decoding bits so that the evaluated output labels decode to the output.

The reduction targets *circular correlation robustness* of the hash `H` [ZahurRosulekEvans2015]:
for a uniform offset `Δ = (R, true)`, the oracle `(a, t, b) ↦ H(a + Δ, t) + bΔ` is compared
against a random function for adversaries that never query both `(a, t, 0)` and `(a, t, 1)`. This
is `Cslib.Crypto.Garbling.CCR` with a hash that reads the whole label and both offsets
`CCR.offset R`: the oracle is `CCR.keyed H CCR.offset CCR.offset R` and the advantage is
`CCR.advantage H CCR.offset CCR.offset`.

The per-instance concrete reduction identity `advantage_realGame_simGame` (a step, not an
asymptotic privacy theorem) states that the advantage of every distinguisher `D` between the real
and the simulated view, for a fixed circuit `C` and input `x`, *equals* the advantage
`CCR.advantage H CCR.offset CCR.offset` of an explicit reduction `reduction C H tw x D`, provided
the tweaks of distinct slots are distinct. The reduction knows `x`, so it knows the bit `v_w` every
wire carries; it samples the input labels the evaluator holds and builds the table gate by gate in
wire order. For an AND gate whose arguments carry labels `A_a`, `A_b` it queries `(A_a, t, p_b)` for
the generator half, where `p_b = col(A_b) + v_b` is the colour of the zero label of `b`, and
`(A_b, t', v_a)` for the evaluator half, and adds the parts of the two ciphertexts the evaluator
can compute itself (`slotKnown`). With the CCR oracle this is the real table, by the half-gates
identity; with a random function every query has a distinct tweak, so the table is uniform. Each
slot is queried once (`isQueryBounded_reduction`), at its own tweak, so when distinct slots have
distinct tweaks the reduction never queries both `(a, t, 0)` and `(a, t, 1)`
(`isTweakUnique_reduction`).

This is a fixed-instance concrete reduction step, not the `prv.sim` theorem of
[ZahurRosulekEvans2015]: the circuit, the input, the hash and the distinguisher are fixed, the
simulator receives the whole circuit `C` (the side information `Φ(C)` of [ZahurRosulekEvans2015]),
no hardness assumption is applied, and running time is not tracked. For the word-level reduction
(which reuses `realGame_reduction` and `simGame_reduction`) and the asymptotic `prv.sim` theorem
under `CircularCorrelationRobust`, see
`CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Reduction` and
`Cslib.Crypto.CircularCorrelationRobust.prvSim_halfGates` in
`CslibFrontier.Crypto.Primitives.Garbling.HalfGates.PrvSim`.

## Main definitions

* `Cslib.Crypto.Garbling.HalfGates.View`: what the evaluator sees.
* `Cslib.Crypto.Garbling.HalfGates.simulateWith`, `Cslib.Crypto.Garbling.HalfGates.simulate`: the
  simulator.
* `Cslib.Crypto.Garbling.HalfGates.realGame`, `Cslib.Crypto.Garbling.HalfGates.simGame`: the
  privacy experiments.
* `Cslib.Crypto.Garbling.HalfGates.reduction`: the CCR adversary.

## Main results

* `Cslib.Crypto.Garbling.HalfGates.View.run_simulateWith`: simulated views decode to the output.
* `Cslib.Crypto.Garbling.HalfGates.isQueryBounded_reduction`,
  `Cslib.Crypto.Garbling.HalfGates.isTweakUnique_reduction`: query budget and tweak uniqueness of
  the reduction.
* `Cslib.Crypto.Garbling.HalfGates.map_oracleTable`: against a random function the reduction's
  table is uniform.
* `Cslib.Crypto.Garbling.HalfGates.advantage_realGame_simGame`: the per-instance concrete reduction
  identity (a step, not an asymptotic privacy theorem; see
  `Cslib.Crypto.CircularCorrelationRobust.prvSim_halfGates` in
  `CslibFrontier.Crypto.Primitives.Garbling.HalfGates.PrvSim`), equating distinguishing advantage
  with the CCR advantage of the reduction.

## References

* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
-/

public section

namespace Cslib.Crypto.Garbling.HalfGates

open Cslib.Circuits Probability

variable {n m : ℕ} (C : Circuit signature n m) {K T : Type}

/-- What the evaluator of a half-gates garbled circuit sees: the garbled table, one label per
input wire and the output decoding bits. The circuit is public, as an index of the type. -/
@[ext] structure View (K : Type) where
  /-- The garbled table. -/
  table : Slot C → K × Bool
  /-- The label of each input wire. -/
  input : Fin n → K × Bool
  /-- The decoding bit of each output wire. -/
  decoding : Fin m → Bool

/-- The view of a garbled circuit on an input. -/
@[expose] def Garbled.view {C : Circuit signature n m} (G : Garbled C K) (x : Fin n → Bool) :
    View C K where
  table := G.table
  input i := G.encoding i (x i)
  decoding := G.decoding

variable [AddCommGroup K]

/-- Evaluate a view and decode the result. -/
@[expose] def View.run {C : Circuit signature n m} (V : View C K) (H : K × Bool → T → K × Bool)
    (tw : Slot C → T) : Fin m → Bool :=
  fun o => (evaluate C H tw V.table V.input o).2 + V.decoding o

/-- Running the view of a garbled circuit on `x` is running the garbled circuit on `x`. -/
theorem Garbled.run_view {C : Circuit signature n m} (G : Garbled C K)
    (H : K × Bool → T → K × Bool) (tw : Slot C → T) (x : Fin n → Bool) :
    (G.view x).run H tw = G.run H tw x := rfl

/-- The simulated view for input labels `X` and table `ct`: the decoding bits make the evaluated
output labels decode to `y`. -/
@[expose] def simulateWith (H : K × Bool → T → K × Bool) (tw : Slot C → T) (y : Fin m → Bool)
    (X : Fin n → K × Bool) (ct : Slot C → K × Bool) : View C K where
  table := ct
  input := X
  decoding o := (evaluate C H tw ct X o).2 + y o

/-- **Simulator correctness**: every simulated view decodes to `y`. -/
theorem View.run_simulateWith (H : K × Bool → T → K × Bool) (tw : Slot C → T) (y : Fin m → Bool)
    (X : Fin n → K × Bool) (ct : Slot C → K × Bool) :
    (simulateWith C H tw y X ct).run H tw = y := by
  funext o
  simp only [View.run, simulateWith]
  rw [← add_assoc, BooleanRing.add_self, zero_add]

/-! ### The reduction's table -/

section Oracle

variable (H : K × Bool → T → K × Bool) (tw : Slot C → T) (x : Fin n → Bool)

/-- The CCR query for a slot, from the labels `E` the evaluator holds on input `x`: `(A_a, t, p_b)`
for the generator half and `(A_b, t', v_a)` for the evaluator half. -/
@[expose] def slotQuery (E : Wire n C.size → K × Bool) (s : Slot C) : CCR.Query (K × Bool) T :=
  if s.2 then ⟨E (right C s.gate), tw s, C.program.trace interpretation x (left C s.gate)⟩
  else ⟨E (left C s.gate), tw s,
    (E (right C s.gate)).2 + C.program.trace interpretation x (right C s.gate)⟩

/-- The part of a slot's ciphertext the evaluator computes from its own labels: `H(A_a, t)` for
the generator half and `H(A_b, t') + A_a` for the evaluator half. -/
@[expose] def slotKnown (E : Wire n C.size → K × Bool) (s : Slot C) : K × Bool :=
  if s.2 then H (E (right C s.gate)) (tw s) + E (left C s.gate) else H (E (left C s.gate)) (tw s)

/-- The reduction's ciphertext for a slot, with oracle `f`, from the labels `E`. -/
@[expose] def entry (f : CCR.Query (K × Bool) T → K × Bool) (E : Wire n C.size → K × Bool)
    (s : Slot C) : K × Bool :=
  slotKnown C H tw E s + f (slotQuery C tw x E s)

omit [AddCommGroup K] in
private theorem slotQuery_tweak (E : Wire n C.size → K × Bool) (s : Slot C) :
    (slotQuery C tw x E s).tweak = tw s := by
  unfold slotQuery
  split <;> rfl

omit [AddCommGroup K] in
private theorem slotQuery_injective (htw : Function.Injective tw) (E : Wire n C.size → K × Bool) :
    Function.Injective (slotQuery C tw x E) := fun s s' h =>
  htw (by rw [← slotQuery_tweak C tw x E s, h, slotQuery_tweak])

private theorem entry_congr (f : CCR.Query (K × Bool) T → K × Bool)
    {E E' : Wire n C.size → K × Bool}
    (s : Slot C) (hl : E (left C s.gate) = E' (left C s.gate))
    (hr : E (right C s.gate) = E' (right C s.gate)) :
    entry C H tw x f E s = entry C H tw x f E' s := by
  simp only [entry, slotKnown, slotQuery, hl, hr]

theorem isLocal_entry (f : CCR.Query (K × Bool) T → K × Bool) (X : Fin n → K × Bool) :
    IsLocal fun E => evalStep C H tw (entry C H tw x f E) X E :=
  isLocal_evalStep C H tw _ X fun _ _ p hl hr => entry_congr C H tw x f p hl hr

/-- The labels the evaluator holds when every ciphertext is the reduction's entry. -/
@[expose] def oracleLabels (f : CCR.Query (K × Bool) T → K × Bool) (X : Fin n → K × Bool) :
    Wire n C.size → K × Bool :=
  (fun E => evalStep C H tw (entry C H tw x f E) X E)^[n + C.size] 0

/-- The reduction's table with oracle `f` and input labels `X`. -/
@[expose] def oracleTable (f : CCR.Query (K × Bool) T → K × Bool) (X : Fin n → K × Bool) :
    Slot C → K × Bool :=
  entry C H tw x f (oracleLabels C H tw x f X)

theorem evalLabels_oracleTable (f : CCR.Query (K × Bool) T → K × Bool) (X : Fin n → K × Bool) :
    evalLabels C H tw (oracleTable C H tw x f X) X = oracleLabels C H tw x f X :=
  (isLocal_evalStep_const C H tw _ X).iterate_eq_of_isFixed 0
    ((isLocal_entry C H tw x f X).isFixed_iterate 0)

/-- Tables agreeing on the gates below `k` give the same labels on the wires below `n + k`. -/
theorem evalLabels_congr (X : Fin n → K × Bool) {ct ct' : Slot C → K × Bool} (k : ℕ)
    (hct : ∀ s : Slot C, (s.gate : ℕ) < k → ct s = ct' s) (w : Wire n C.size)
    (hw : w.toNat < n + k) : evalLabels C H tw ct X w = evalLabels C H tw ct' X w := by
  have hE : evalStep C H tw ct X (evalLabels C H tw ct X) = evalLabels C H tw ct X :=
    (isLocal_evalStep_const C H tw ct X).isFixed_iterate 0
  have hE' : evalStep C H tw ct' X (evalLabels C H tw ct' X) = evalLabels C H tw ct' X :=
    (isLocal_evalStep_const C H tw ct' X).isFixed_iterate 0
  induction w using (measure Wire.toNat).wf.induction with
  | h w ih =>
    rw [← hE, ← hE']
    cases w with
    | input _ => rfl
    | gate g =>
      change ∀ y : Wire n C.size, y.toNat < (Wire.gate g).toNat → _ at ih
      rw [Wire.toNat_gate] at hw ih
      exact evalStep_gate_congr C H tw X g (fun _ _ => hct _ (by
          dsimp only [Slot.gate]
          omega))
        (ih _ (toNat_left_lt C g) ((toNat_left_lt C g).trans hw))
        (ih _ (toNat_right_lt C g) ((toNat_right_lt C g).trans hw))

/-- **Against a fixed function** the reduction's table is `oracleTable`: the fibre of a table
`ct` is the set of functions taking the prescribed values at the queries made from the labels
`ct` itself gives the evaluator. -/
private theorem oracleTable_eq_iff (f : CCR.Query (K × Bool) T → K × Bool) (X : Fin n → K × Bool)
    (ct : Slot C → K × Bool) :
    oracleTable C H tw x f X = ct ↔ (fun s => f (slotQuery C tw x (evalLabels C H tw ct X) s)) =
      fun s => ct s - slotKnown C H tw (evalLabels C H tw ct X) s := by
  refine ⟨fun h => funext fun s => by
    rw [← h, evalLabels_oracleTable, oracleTable, entry, add_sub_cancel_left], fun hf => ?_⟩
  have hent : entry C H tw x f (evalLabels C H tw ct X) = ct :=
    funext fun s => by rw [entry, congrFun hf s, add_sub_cancel]
  have hL : oracleLabels C H tw x f X = evalLabels C H tw ct X :=
    (isLocal_entry C H tw x f X).iterate_eq_of_isFixed 0 (by
      rw [hent]
      exact (isLocal_evalStep_const C H tw ct X).isFixed_iterate 0)
  rw [oracleTable, hL, hent]

end Oracle

/-! ### The real table -/

section Real

variable (hK : ∀ k : K, k + k = 0)
include hK

/-- With the CCR oracle and the labels of the bits every wire carries, the reduction's entry is
the real half-gates ciphertext. -/
private theorem entry_keyed_activeLabel (H : K × Bool → T → K × Bool) (tw : Slot C → T)
    (x : Fin n → Bool) (R : K) (W : Wire n C.size → K × Bool) (s : Slot C) :
    entry C H tw x (CCR.keyed H CCR.offset CCR.offset R) (activeLabel C W (CCR.offset R) x) s =
      garbleTable C H tw (CCR.offset R) W s := by
  have hc := add_add_cancel_label hK
  have hb : ∀ c d : Bool, c + d + d = c := by decide
  obtain ⟨⟨g, h⟩, b⟩ := s
  simp only [entry, slotKnown, slotQuery, garbleTable, activeLabel, Slot.gate]
  generalize C.program.trace interpretation x (left C g) = vl
  generalize C.program.trace interpretation x (right C g) = vr
  cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, CCR.keyed, CCR.oracle_apply, genCt, evCt,
      snd_add_bitOffset_offset, hb] <;>
    cases vl <;> cases vr <;> simp only [bitOffset_false, bitOffset_true, add_zero] <;>
    simp only [add_assoc, add_comm, add_left_comm, hc]

/-- With the CCR oracle for offset key `R`, the reduction's table on the labels `Z + x Δ` the
evaluator holds is the real garbled table for input zero labels `Z`. -/
private theorem oracleTable_keyed (H : K × Bool → T → K × Bool) (tw : Slot C → T) (x : Fin n → Bool)
    (R : K) (Z : Fin n → K × Bool) :
    oracleTable C H tw x (CCR.keyed H CCR.offset CCR.offset R)
        (fun i => Z i + bitOffset (CCR.offset R) (x i)) =
      garbleTable C H tw (CCR.offset R) (zeroLabels C H tw (CCR.offset R) Z) := by
  have hent : entry C H tw x (CCR.keyed H CCR.offset CCR.offset R)
      (activeLabel C (zeroLabels C H tw (CCR.offset R) Z) (CCR.offset R) x) =
      garbleTable C H tw (CCR.offset R) (zeroLabels C H tw (CCR.offset R) Z) :=
    funext (entry_keyed_activeLabel C hK H tw x R _)
  have hL : oracleLabels C H tw x (CCR.keyed H CCR.offset CCR.offset R)
      (fun i => Z i + bitOffset (CCR.offset R) (x i)) =
      activeLabel C (zeroLabels C H tw (CCR.offset R) Z) (CCR.offset R) x :=
    (isLocal_entry C H tw x _ _).iterate_eq_of_isFixed 0
      (hent ▸ evalStep_activeLabel C hK H tw R Z x _ (zeroLabels_isFixed C H tw (CCR.offset R) Z))
  rw [oracleTable, hL, hent]

/-- The real view is the simulated view built from the evaluator's input labels and the
reduction's table with the CCR oracle. -/
private theorem view_garbleWith (H : K × Bool → T → K × Bool) (tw : Slot C → T) (x : Fin n → Bool)
    (R : K) (Z : Fin n → K × Bool) :
    (garbleWith C H tw R Z).view x = simulateWith C H tw (C.eval interpretation x)
      (fun i => Z i + bitOffset (CCR.offset R) (x i))
      (oracleTable C H tw x (CCR.keyed H CCR.offset CCR.offset R)
        (fun i => Z i + bitOffset (CCR.offset R) (x i))) := by
  have hA := (isLocal_evalStep_const C H tw _ _).iterate_eq_of_isFixed 0
    (evalStep_activeLabel C hK H tw R Z x _ (zeroLabels_isFixed C H tw (CCR.offset R) Z))
  rw [oracleTable_keyed C hK]
  refine View.ext rfl rfl (funext fun o => ?_)
  simp only [Garbled.view, garbleWith, simulateWith, evaluate, evalLabels, hA, activeLabel,
    snd_add_bitOffset_offset, Circuit.eval, Function.comp_apply]
  rw [add_assoc, BooleanRing.add_self, add_zero]

end Real

/-! ### Building the table with the oracle -/

section Table

variable (H : K × Bool → T → K × Bool) (tw : Slot C → T) (x : Fin n → Bool)

/-- The canonical slot list of gate `k` in `C`: `[false, true]` (generator half then evaluator
half) when `k` is an AND gate, and `[]` otherwise. -/
@[expose] def gateSlots (k : ℕ) : List (Slot C) :=
  if hk : k < C.size then
    if hop : op C ⟨k, hk⟩ = .and then [(⟨⟨k, hk⟩, hop⟩, false), (⟨⟨k, hk⟩, hop⟩, true)] else []
  else []

private theorem mem_gateSlots (k : ℕ) (s : Slot C) :
    s ∈ gateSlots C k ↔ (s.gate : ℕ) = k := by
  rcases s with ⟨⟨g, hg⟩, b⟩
  simp only [gateSlots, Slot.gate]
  constructor
  · intro hs
    split_ifs at hs with hk hop
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Subtype.mk.injEq] at hs
      rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> exact congrArg Fin.val h
    · simp at hs
    · simp at hs
  · rintro rfl
    simp only [g.isLt, ↓reduceDIte, hg, List.mem_cons, List.not_mem_nil, or_false]
    cases b <;> simp

private theorem nodup_gateSlots (k : ℕ) : (gateSlots C k).Nodup := by
  unfold gateSlots
  split_ifs <;> simp

private theorem length_gateSlots (k : ℕ) :
    (gateSlots C k).length = (Finset.univ.filter fun s : Slot C => (s.gate : ℕ) = k).card := by
  have heq : (gateSlots C k).toFinset = Finset.univ.filter fun s : Slot C => (s.gate : ℕ) = k :=
    Finset.ext fun s => by simp [mem_gateSlots]
  rw [← List.toFinset_card_of_nodup (nodup_gateSlots C k), heq]

/-- The ciphertexts of gate `k`: query the oracle at the two slots of gate `k` in canonical
`gateSlots` order, from the labels the evaluator holds with the table `ct` built so far, and keep
`ct` elsewhere. -/
@[expose] noncomputable def gateStep (X : Fin n → K × Bool) (k : ℕ) (ct : Slot C → K × Bool) :
    ProbOracleComp (fun _ : CCR.Query (K × Bool) T => K × Bool) (Slot C → K × Bool) := do
  let O ← ProbOracleComp.tabulate (slotQuery C tw x (evalLabels C H tw ct X)) (gateSlots C k)
  return fun s => if (s.gate : ℕ) = k then slotKnown C H tw (evalLabels C H tw ct X) s + O s
    else ct s

/-- The table built from the gates below `k`. -/
@[expose] noncomputable def tableRun (X : Fin n → K × Bool) :
    ℕ → ProbOracleComp (fun _ : CCR.Query (K × Bool) T => K × Bool) (Slot C → K × Bool)
  | 0 => pure 0
  | k + 1 => do
    let ct ← tableRun X k
    gateStep C H tw x X k ct

/-- The table built from the gates below `k` against a fixed function. -/
private def detRun (f : CCR.Query (K × Bool) T → K × Bool) (X : Fin n → K × Bool) :
    ℕ → Slot C → K × Bool
  | 0 => 0
  | k + 1 => fun s => if (s.gate : ℕ) = k then entry C H tw x f (evalLabels C H tw
      (detRun f X k) X) s else detRun f X k s

/-- Against a fixed function, building the table computes `detRun`. -/
private theorem run_tableRun (f : CCR.Query (K × Bool) T → K × Bool) (X : Fin n → K × Bool)
    (k : ℕ) :
    (tableRun C H tw x X k).run (fun q => pure (f q)) = pure (detRun C H tw x f X k) := by
  rw [ProbOracleComp.run]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tableRun, gateStep, OracleComp.interpret_bind, ih, pure_bind,
      ProbOracleComp.interpret_tabulate, OracleComp.interpret_pure, mem_gateSlots]
    exact congrArg _ (funext fun s => by by_cases h : (s.gate : ℕ) = k <;> simp [detRun, entry, h])

private theorem detRun_eq (f : CCR.Query (K × Bool) T → K × Bool) (X : Fin n → K × Bool) :
    detRun C H tw x f X C.size = oracleTable C H tw x f X := by
  have key (k : ℕ) : ∀ (s : Slot C), (s.gate : ℕ) < k →
      detRun C H tw x f X k s = oracleTable C H tw x f X s := by
    induction k with
    | zero => exact fun _ hs => absurd hs (Nat.not_lt_zero _)
    | succ k ih =>
      intro s hs
      simp only [detRun]
      split_ifs with hk
      · rw [oracleTable, ← evalLabels_oracleTable]
        exact entry_congr C H tw x f s
          (evalLabels_congr C H tw X k ih _ ((toNat_left_lt C s.gate).trans_le (by omega)))
          (evalLabels_congr C H tw X k ih _ ((toNat_right_lt C s.gate).trans_le (by omega)))
      · exact ih s (by omega)
  exact funext fun s => key _ s s.gate.isLt

private theorem card_filter_gate_lt_succ (k : ℕ) :
    (Finset.univ.filter fun s : Slot C => (s.gate : ℕ) < k + 1).card =
      (Finset.univ.filter fun s : Slot C => (s.gate : ℕ) < k).card +
        (Finset.univ.filter fun s : Slot C => (s.gate : ℕ) = k).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hlt heq => by omega)]
  refine congrArg Finset.card (Finset.ext fun s => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  omega

/-- Building the ciphertexts of gate `k` makes at most one query per slot of gate `k`. -/
private theorem isQueryBounded_gateStep (X : Fin n → K × Bool) (k : ℕ) (ct : Slot C → K × Bool) :
    (gateStep C H tw x X k ct).IsQueryBounded
      (Finset.univ.filter fun s : Slot C => (s.gate : ℕ) = k).card := by
  simpa only [gateStep, length_gateSlots] using
    (ProbOracleComp.isQueryBounded_tabulate (R := K × Bool)
      (slotQuery C tw x (evalLabels C H tw ct X))
      (gateSlots C k)).bind_pure

/-- Building the table up to gate `k` makes at most one query per slot below `k`. -/
private theorem isQueryBounded_tableRun (X : Fin n → K × Bool) (k : ℕ) :
    (tableRun C H tw x X k).IsQueryBounded
      (Finset.univ.filter fun s : Slot C => (s.gate : ℕ) < k).card := by
  induction k with
  | zero => exact OracleComp.IsCostBounded.pure _ _
  | succ k ih =>
    rw [card_filter_gate_lt_succ]
    exact ih.bind fun ct => isQueryBounded_gateStep C H tw x X k ct

private theorem isCostBounded_gateStep_tweak [DecidableEq T] (htw : Function.Injective tw)
    (X : Fin n → K × Bool) (k : ℕ) (ct : Slot C → K × Bool) (t : T) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun q : CCR.Query (K × Bool) T => if q.tweak = t then 1 else 0)
      (gateStep C H tw x X k ct)
      (if ∃ s : Slot C, (s.gate : ℕ) = k ∧ tw s = t then 1 else 0) := by
  classical
  refine (ProbOracleComp.isCostBounded_tabulate_eq (R := K × Bool) CCR.Query.tweak
    (slotQuery C tw x (evalLabels C H tw ct X))
    (nodup_gateSlots C k)
    (by simpa [Function.comp_def, slotQuery_tweak] using htw) t).bind_pure.mono ?_
  simp only [mem_gateSlots, slotQuery_tweak, le_refl]

private theorem isCostBounded_tableRun_tweak [DecidableEq T] (htw : Function.Injective tw)
    (X : Fin n → K × Bool) (k : ℕ) (t : T) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun q : CCR.Query (K × Bool) T => if q.tweak = t then 1 else 0)
      (tableRun C H tw x X k)
      (if ∃ s : Slot C, (s.gate : ℕ) < k ∧ tw s = t then 1 else 0) := by
  classical
  induction k with
  | zero => exact OracleComp.IsCostBounded.pure _ _
  | succ k ih =>
    refine (ih.bind fun ct => isCostBounded_gateStep_tweak C H tw x htw X k ct t).mono ?_
    by_cases hs : ∃ s : Slot C, tw s = t
    · rcases hs with ⟨s, rfl⟩
      simp only [htw.eq_iff, exists_eq_right]
      generalize (s.gate : ℕ) = g
      split_ifs <;> omega
    · have hnone (P : Slot C → Prop) : ¬ ∃ s, P s ∧ tw s = t := fun ⟨s, _, ht⟩ => hs ⟨s, ht⟩
      simp only [hnone, ↓reduceIte, Nat.add_zero, le_rfl]

end Table

/-! ### Experiments -/

variable [Fintype K] [Nonempty K]

/-- The simulator: uniform input labels and a uniform table. It sees the circuit and the output
`y`, but not the input. -/
@[expose] noncomputable def simulate (H : K × Bool → T → K × Bool) (tw : Slot C → T)
    (y : Fin m → Bool) :
    ProbComp (View C K) := do
  let X ← ProbComp.uniform (Fin n → K × Bool)
  let ct ← ProbComp.uniform (Slot C → K × Bool)
  return simulateWith C H tw y X ct

/-- The real privacy experiment: garble `C`, and run `D` on the view of the garbled circuit on
`x`. -/
@[expose] noncomputable def realGame (H : K × Bool → T → K × Bool) (tw : Slot C → T)
    (x : Fin n → Bool) (D : View C K → ProbComp Bool) : Game :=
  ProbComp.eval do
    let G ← garble C H tw
    D (G.view x)

/-- The simulated privacy experiment: run `D` on a view simulated from `C` and its output on
`x`. -/
@[expose] noncomputable def simGame (H : K × Bool → T → K × Bool) (tw : Slot C → T)
    (x : Fin n → Bool) (D : View C K → ProbComp Bool) : Game :=
  ProbComp.eval do
    let V ← simulate C H tw (C.eval interpretation x)
    D V

/-! ### The reduction -/

section Reduction

variable (H : K × Bool → T → K × Bool) (tw : Slot C → T) (x : Fin n → Bool)

/-- The CCR adversary: sample the input labels the evaluator holds, build the table gate by gate
with the oracle, and run `D` on the resulting simulated view. -/
@[expose] noncomputable def reduction (D : View C K → ProbComp Bool) :
    ProbOracleComp (fun _ : CCR.Query (K × Bool) T => K × Bool) Bool := do
  let X ← ProbOracleComp.sample (ProbComp.uniform (Fin n → K × Bool))
  let ct ← tableRun C H tw x X C.size
  ProbOracleComp.sample (D (simulateWith C H tw (C.eval interpretation x) X ct))

/-- The reduction asks at most one query per slot of the garbled table. -/
theorem isQueryBounded_reduction (D : View C K → ProbComp Bool) :
    (reduction C H tw x D).IsQueryBounded (Fintype.card (Slot C)) := by
  have hcard : (Finset.univ.filter fun s : Slot C => (s.gate : ℕ) < C.size).card =
      Fintype.card (Slot C) := by
    rw [Finset.filter_true_of_mem fun s _ => s.gate.isLt, Finset.card_univ]
  simpa only [reduction, hcard] using
    ProbOracleComp.isCostBounded_sample_bind fun X =>
      (isQueryBounded_tableRun C H tw x X C.size).bind_zero_right fun ct =>
        ProbOracleComp.IsQueryBounded.sample
          (D (simulateWith C H tw (C.eval interpretation x) X ct))

/-- When distinct slots have distinct tweaks, the reduction makes at most one query with each
tweak. -/
theorem isTweakUnique_reduction [DecidableEq T] (htw : Function.Injective tw)
    (D : View C K → ProbComp Bool) :
    CCR.IsTweakUnique (reduction C H tw x D) := by
  classical
  intro t
  exact ProbOracleComp.isCostBounded_sample_bind fun X =>
    ((isCostBounded_tableRun_tweak C H tw x htw X C.size t).bind_zero_right fun ct =>
      ProbOracleComp.isCostBounded_sample _
        (D (simulateWith C H tw (C.eval interpretation x) X ct))).mono (by split_ifs <;> omega)

theorem eval_run_reduction (D : View C K → ProbComp Bool)
    (f : CCR.Query (K × Bool) T → K × Bool) :
    ProbComp.eval ((reduction C H tw x D).run fun q => pure (f q)) =
      (PMF.uniformOfFintype (Fin n → K × Bool)).bind fun X =>
        ProbComp.eval (D (simulateWith C H tw (C.eval interpretation x) X
          (oracleTable C H tw x f X))) := by
  simp only [reduction, ProbOracleComp.run_bind, ProbOracleComp.run_sample, run_tableRun,
    detRun_eq, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- The real experiment is the CCR game with the reduction and the keyed oracle. -/
theorem realGame_reduction (hK : ∀ k : K, k + k = 0) (D : View C K → ProbComp Bool) :
    ProbComp.eval (PRF.realExperiment (CCR.keyed H CCR.offset CCR.offset) (reduction C H tw x D)) =
      realGame C H tw x D := by
  simp only [PRF.realExperiment, realGame, garble, ProbComp.eval_uniform,
    eval_run_reduction, pmf_norm]
  congr 1 with R : 1
  relabel_uniform ← (fun Z => Z + fun i => bitOffset (CCR.offset R) (x i)) with Z
  exact congrArg (fun V => ProbComp.eval (D V)) (view_garbleWith C hK H tw x R Z).symm

variable [Fintype T] [DecidableEq T] [DecidableEq K]

/-- **Against a random function the reduction's table is uniform**, for each choice of input
labels, when distinct slots have distinct tweaks. -/
theorem map_oracleTable (htw : Function.Injective tw) (X : Fin n → K × Bool) :
    (PMF.uniformOfFintype (CCR.Query (K × Bool) T → K × Bool)).map
      (fun f => oracleTable C H tw x f X) = PMF.uniformOfFintype (Slot C → K × Bool) := by
  ext ct
  have hu := congrArg (fun p => p fun s => ct s - slotKnown C H tw (evalLabels C H tw ct X) s)
    (Probability.PMF.uniformOfFintype_map_comp (R := K × Bool)
      (slotQuery_injective C tw x htw (evalLabels C H tw ct X)))
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply] at hu ⊢
  rw [← hu]
  exact tsum_congr fun f =>
    if_congr (eq_comm.trans ((oracleTable_eq_iff C H tw x f X ct).trans eq_comm)) rfl rfl

/-- The simulated experiment is the CCR game with the reduction and a random function. -/
theorem simGame_reduction (htw : Function.Injective tw) (D : View C K → ProbComp Bool) :
    ProbComp.eval (PRF.idealExperiment (reduction C H tw x D)) = simGame C H tw x D := by
  simp only [PRF.idealExperiment, simGame, simulate, ProbComp.eval_uniform,
    eval_run_reduction, pmf_norm]
  pmf_swap with X
  simp only [← map_oracleTable C H tw x htw X, pmf_norm]

/-- **Per-instance concrete reduction identity for half-gates garbling**: a step, not the
`prv.sim` theorem of [ZahurRosulekEvans2015], since the circuit `C`, input `x`, hash `H` and
distinguisher `D` are fixed, no hardness assumption is applied, and running time is not tracked;
for the asymptotic `prv.sim` security of half-gates garbling under `CircularCorrelationRobust`,
see `Cslib.Crypto.CircularCorrelationRobust.prvSim_halfGates` in
`CslibFrontier.Crypto.Primitives.Garbling.HalfGates.PrvSim`. For every circuit `C`, input `x` and
distinguisher `D`, if distinct slots have distinct tweaks and every element of `K` is its own
negative, the advantage of `D` between the real and the simulated view equals the circular
correlation robustness advantage `CCR.advantage H CCR.offset CCR.offset` of the reduction. The
identity tweak map, with `T = Slot C`, has distinct tweaks. -/
theorem advantage_realGame_simGame (hK : ∀ k : K, k + k = 0) (htw : Function.Injective tw)
    (D : View C K → ProbComp Bool) :
    Game.advantage (realGame C H tw x D) (simGame C H tw x D) =
      CCR.advantage H CCR.offset CCR.offset (reduction C H tw x D) := by
  rw [CCR.advantage, PRF.advantage, realGame_reduction C H tw x hK,
    simGame_reduction C H tw x htw]

end Reduction

end Cslib.Crypto.Garbling.HalfGates
