/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.MapOp
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Support
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Depth
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Size lower bounds from bounded fan-in

Unfolding a frontier through a bounded-fan-in program controls how many
original inputs can reach the outputs. Essential inputs therefore give a
lower bound on circuit size.

## Main results

* `Cslib.Circuits.Program.card_biUnion_wireSupport_le_cost`: supporting inputs are bounded by the
  frontier size plus the program cost under any weight bounding arities by `1 + w op`.
* `Cslib.Circuits.Circuit.card_inputSupport_le_cost`: the same bound for the inputs supporting a
  circuit with `m` outputs, with `m` in place of the frontier size.
* `Cslib.Circuits.Program.cost_le_mul_of_fanInAtMost`: if every operation of arity at most `r`
  costs at most `b`, a program of fan-in at most `r` costs at most `g * b`.
* `Cslib.Circuits.Circuit.card_inputSupport_le_size`: a circuit of fan-in `r` with `m` outputs has
  at most `m + (r - 1) size` supporting inputs.
* `Cslib.Circuits.Circuit.essential_le_size`: the same bound for essential inputs of the computed
  function.
* `Cslib.Circuits.Circuit.card_inputSupport_le_depth`, `Cslib.Circuits.Circuit.essential_le_depth`:
  at depth `d`, an output of a circuit of fan-in `r` depends on at most `r ^ d` inputs.
* `Cslib.Circuits.Program.FanInAtMost.mono`, `Cslib.Circuits.Circuit.FanInAtMost.mono`: fan-in
  bounds are monotone in the bound.
* `Cslib.Circuits.Program.FanInAtMost.append`, `Cslib.Circuits.Circuit.FanInAtMost.comp`,
  `Cslib.Circuits.Circuit.FanInAtMost.append`: fan-in bounds of composed programs and circuits.
* `Cslib.Circuits.Circuit.fanInAtMost_pi`: single-output circuits side by side keep a common
  fan-in bound.
* `Cslib.Circuits.Program.fanInAtMost_of_arity_le`,
  `Cslib.Circuits.Circuit.fanInAtMost_of_arity_le`: a bound on the arities is a fan-in bound.
* `Cslib.Circuits.Circuit.exists_fanInAtMost`: over a signature with finitely many operations,
  every circuit has fan-in at most a constant.
* `Cslib.Circuits.Circuit.totalFanIn`, `Cslib.Circuits.Circuit.totalFanIn_wiring`,
  `Cslib.Circuits.Circuit.totalFanIn_oneGate`, `Cslib.Circuits.Circuit.totalFanIn_comp`,
  `Cslib.Circuits.Circuit.totalFanIn_append`, `Cslib.Circuits.Circuit.totalFanIn_pi`,
  `Cslib.Circuits.Circuit.totalFanIn_simulate`, `Cslib.Circuits.Circuit.totalFanIn_mapOp`,
  `Cslib.Circuits.Circuit.fanInAtMost_totalFanIn`:
  total incoming wire count (sum of gate arities) across all gates.
-/

@[expose] public section

namespace Cslib.Circuits

variable {σ : Signature} {U V : Type*} {n m g : ℕ}

/-- The original circuit inputs reachable backwards from a frontier of wires in a program. -/
private def Program.reachableInputs :
    ∀ {g : ℕ}, Program σ n g → Finset (Wire n g) → Finset (Fin n)
  | _, .empty, frontier => Finset.univ.filter fun input => Wire.input input ∈ frontier
  | _, @Program.gate _ _ g program line, frontier =>
      let prior := Finset.univ.filter fun wire : Wire n g => wire.castSucc ∈ frontier
      let opened :=
        if Wire.gate (Fin.last g) ∈ frontier then
          prior ∪ Finset.univ.image line.wires
        else
          prior
      program.reachableInputs opened

/-- Embedding a wire into a widened program by `Wire.castSucc` is injective. -/
theorem Wire.castSucc_injective :
    Function.Injective (Wire.castSucc : Wire n g → Wire n (g + 1)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Wire.castSucc]

/-- Every input supporting a wire in the frontier is reachable from the frontier. -/
private theorem Program.support_subset_reachableInputs
    (program : Program σ n g) :
    ∀ frontier : Finset (Wire n g),
      frontier.biUnion program.wireSupport ⊆
        program.reachableInputs frontier := by
  induction program with
  | empty =>
    intro frontier i hi
    rcases Finset.mem_biUnion.mp hi with ⟨input | impossible, wireSelected, hi⟩
    · simpa [Cslib.Circuits.Program.reachableInputs, Finset.mem_singleton.mp hi] using wireSelected
    · exact impossible.elim0
  | @gate g program line ih =>
    intro frontier i hi
    refine ih _ (Finset.mem_biUnion.mpr ?_)
    obtain ⟨wire, wireSelected, hi⟩ := Finset.mem_biUnion.mp hi
    cases wire using Wire.lastCases with
    | last =>
      rw [Program.wireSupport_gate_last] at hi
      obtain ⟨argument, hi⟩ := Line.mem_inputSupport.mp hi
      exact ⟨line.wires argument, by simp [wireSelected], hi⟩
    | castSucc wire =>
      rw [Program.wireSupport_gate_castSucc] at hi
      refine ⟨wire, ?_, hi⟩
      by_cases lastSelected : Wire.gate (Fin.last g) ∈ frontier <;>
        simp [lastSelected, wireSelected]

/-- Opening the last gate `g` along `line` increases the frontier size by at most `w line.op`
whenever `σ.Arity line.op ≤ 1 + w line.op`. -/
private theorem Line.card_opened_le (line : Line σ n g) (w : σ.Op → ℕ)
    (hw : σ.Arity line.op ≤ 1 + w line.op) (frontier : Finset (Wire n (g + 1))) :
    (let prior := Finset.univ.filter fun wire : Wire n g => wire.castSucc ∈ frontier
     if Wire.gate (Fin.last g) ∈ frontier then
       prior ∪ Finset.univ.image line.wires
     else prior).card ≤ frontier.card + w line.op := by
  dsimp only
  let prior := Finset.univ.filter fun wire : Wire n g => wire.castSucc ∈ frontier
  let lineInputs := Finset.univ.image line.wires
  split_ifs with lastSelected
  · have priorEraseBound : prior.card ≤ (frontier.erase (Wire.gate (Fin.last g))).card := by
      refine Finset.card_le_card_of_injOn Wire.castSucc (fun wire present => ?_)
        Wire.castSucc_injective.injOn
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨?_, by simpa [prior] using present⟩
      cases wire <;> simp [Fin.castSucc_ne_last]
    have lineBound : lineInputs.card ≤ 1 + w line.op :=
      (Finset.card_image_le.trans_eq (by simp)).trans hw
    calc (prior ∪ lineInputs).card
        ≤ prior.card + lineInputs.card := Finset.card_union_le _ _
      _ ≤ (frontier.erase (Wire.gate (Fin.last g))).card + (1 + w line.op) := by gcongr
      _ = frontier.card + w line.op := by
          rw [← add_assoc, Finset.card_erase_add_one lastSelected]
  · exact (Finset.card_le_card_of_injOn Wire.castSucc
      (fun wire present => by simpa [prior] using present)
      Wire.castSucc_injective.injOn).trans (Nat.le_add_right _ _)

/-- In any circuit program, the number of reachable inputs from a frontier of wires is bounded
by the size of the frontier plus the cost of the program, for any weight function that bounds gate
arities by `1 + w op`. -/
private theorem Program.card_reachableInputs_le_cost
    (program : Program σ n g)
    (w : σ.Op → ℕ)
    (hw : ∀ op, σ.Arity op ≤ 1 + w op)
    (frontier : Finset (Wire n g)) :
    (program.reachableInputs frontier).card ≤
      frontier.card + program.cost w := by
  induction program with
  | empty =>
    simp only [Program.reachableInputs, Program.cost_empty, Nat.add_zero]
    exact Finset.card_le_card_of_injOn Wire.input (fun _ h => by simpa using h)
      fun _ _ _ _ => Wire.input.inj
  | @gate g program line ih =>
    let prior := Finset.univ.filter fun wire : Wire n g => wire.castSucc ∈ frontier
    let opened :=
      if Wire.gate (Fin.last g) ∈ frontier then prior ∪ Finset.univ.image line.wires else prior
    calc (program.reachableInputs opened).card
        ≤ opened.card + program.cost w := ih opened
      _ ≤ frontier.card + w line.op + program.cost w :=
          Nat.add_le_add_right (line.card_opened_le w (hw line.op) frontier) _
      _ = frontier.card + (program.gate line).cost w := by rw [Program.cost_gate]; omega

/-- The inputs supporting a frontier of wires in a program are bounded by the size of the frontier
plus the cost of the program, for any weight function that bounds gate arities by `1 + w op`. -/
theorem Program.card_biUnion_wireSupport_le_cost
    (program : Program σ n g)
    (w : σ.Op → ℕ)
    (hw : ∀ op, σ.Arity op ≤ 1 + w op)
    (frontier : Finset (Wire n g)) :
    (frontier.biUnion program.wireSupport).card ≤
      frontier.card + program.cost w :=
  (Finset.card_le_card (program.support_subset_reachableInputs frontier)).trans
    (program.card_reachableInputs_le_cost w hw frontier)

/-- The inputs supporting a circuit with `m` outputs are bounded by `m` plus the program cost, for
any weight function that bounds gate arities by `1 + w op`. -/
theorem Circuit.card_inputSupport_le_cost (c : Circuit σ n m) (w : σ.Op → ℕ)
    (hw : ∀ op, σ.Arity op ≤ 1 + w op) : c.inputSupport.card ≤ m + c.program.cost w := by
  have hsub : c.inputSupport ⊆ (Finset.univ.image c.outputs).biUnion c.program.wireSupport := by
    intro i hi
    obtain ⟨o, ho⟩ := Circuit.mem_inputSupport.mp hi
    exact Finset.mem_biUnion.mpr ⟨c.outputs o, Finset.mem_image_of_mem _ (Finset.mem_univ o), ho⟩
  calc c.inputSupport.card
      ≤ ((Finset.univ.image c.outputs).biUnion c.program.wireSupport).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.image c.outputs).card + c.program.cost w :=
        c.program.card_biUnion_wireSupport_le_cost w hw _
    _ ≤ m + c.program.cost w :=
        Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_fin m)) _

/-- If every operation of arity at most `r` costs at most `b`, a program with fan-in at most `r`
costs at most `g * b`. -/
theorem Program.cost_le_mul_of_fanInAtMost {p : Program σ n g} {r b : ℕ} {cost : σ.Op → ℕ}
    (hp : p.FanInAtMost r) (h : ∀ op, σ.Arity op ≤ r → cost op ≤ b) :
    p.cost cost ≤ g * b := by
  induction p with
  | empty => exact Nat.zero_le _
  | gate p line ih => exact (Nat.add_le_add (ih hp.1) (h _ hp.2)).trans_eq (Nat.succ_mul _ _).symm

/-- A fan-in-`r` circuit has at most `m + (r - 1) * c.size`
supporting inputs. -/
theorem Circuit.card_inputSupport_le_size
    (c : Circuit σ n m)
    {r : Nat}
    (bounded : c.FanInAtMost r) :
    c.inputSupport.card ≤ m + (r - 1) * c.size :=
  (c.card_inputSupport_le_cost _ fun _ => by omega).trans
    (Nat.add_le_add_left ((Program.cost_le_mul_of_fanInAtMost bounded fun _ h =>
      max_le le_rfl (Nat.sub_le_sub_right h 1)).trans_eq (Nat.mul_comm _ _)) _)


/-- If a circuit has fan-in at most `r`, computes `target`, and every input in
`selected` is essential to `target`, then `selected` has at most
`m + (r - 1) * c.size` elements. -/
theorem Circuit.essential_le_size
    (c : Circuit σ n m)
    {interpretation : Interpretation σ U}
    {target : (Fin n → U) → Fin m → U}
    {selected : Finset (Fin n)}
    {r : Nat}
    (computes : c.Computes interpretation target)
    (essential : ∀ k ∈ selected, EssentialAt target k)
    (bounded : c.FanInAtMost r) :
    selected.card ≤ m + (r - 1) * c.size :=
  (Finset.card_le_card fun k hk => (essential k hk).mem_support computes.dependsOn).trans
    (c.card_inputSupport_le_size bounded)


/-! ### Depth -/

/-- In a program of fan-in `r`, a wire of depth `d` is supported by at most `max 1 r ^ d`
inputs. -/
theorem Program.card_wireSupport_le_pow {r : ℕ} :
    ∀ {g : ℕ} {p : Program σ n g}, p.FanInAtMost r →
      ∀ w : Wire n g, (p.wireSupport w).card ≤ max 1 r ^ p.wireDepths w
  | _, .empty, _, .input i => by simp
  | _, .empty, _, .gate j => j.elim0
  | _, @Program.gate _ _ g p line, ⟨hp, hline⟩, w => by
    induction w using Wire.lastCases with
    | last =>
      rw [Program.wireSupport_gate_last]
      change _ ≤ max 1 r ^ (p.gate line).depths (Fin.last g)
      rw [Program.depths_gate_last]
      obtain ⟨d, hd⟩ : ∃ d, line.depth p.wireDepths = d + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (line.depth_pos _)).symm⟩
      have hargs := (line.depth_le_add_one_iff p.wireDepths).1 hd.le
      calc (line.inputSupport p.wireSupport).card
          ≤ (Finset.univ : Finset (Fin (σ.Arity line.op))).card * max 1 r ^ d :=
            Finset.card_biUnion_le_card_mul _ _ _ fun i _ =>
              (card_wireSupport_le_pow hp _).trans
                (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 r)) (hargs i))
        _ ≤ max 1 r * max 1 r ^ d := by
            rw [Finset.card_univ, Fintype.card_fin]
            exact Nat.mul_le_mul_right _ (hline.trans (le_max_right _ _))
        _ = max 1 r ^ line.depth p.wireDepths := by rw [hd, pow_succ, Nat.mul_comm]
    | castSucc w =>
      rw [Program.wireSupport_gate_castSucc, Program.wireDepths_gate_castSucc]
      exact card_wireSupport_le_pow hp w

/-- A circuit of fan-in `r` with `m` outputs and depth `d` has at most `m (max 1 r) ^ d`
supporting inputs. -/
theorem Circuit.card_inputSupport_le_depth (c : Circuit σ n m) {r : ℕ} (hc : c.FanInAtMost r) :
    c.inputSupport.card ≤ m * max 1 r ^ c.depth := by
  simpa [Circuit.inputSupport] using Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin m))
    (fun o => c.program.wireSupport (c.outputs o)) (max 1 r ^ c.depth) fun o _ =>
      (c.program.card_wireSupport_le_pow hc (c.outputs o)).trans
        (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 r))
          (c.outputDepths_le_depth o))

/-- If a circuit of fan-in `r` and depth `d` computes `target`, and every input in `selected` is
essential to `target`, then `selected` has at most `m (max 1 r) ^ d` elements. -/
theorem Circuit.essential_le_depth (c : Circuit σ n m) {I : Interpretation σ U}
    {target : (Fin n → U) → Fin m → U} {selected : Finset (Fin n)} {r : ℕ}
    (hc : c.Computes I target) (h : ∀ k ∈ selected, EssentialAt target k)
    (hr : c.FanInAtMost r) : selected.card ≤ m * max 1 r ^ c.depth :=
  (Finset.card_le_card fun k hk => (h k hk).mem_support hc.dependsOn).trans
    (c.card_inputSupport_le_depth hr)

/-! ### Composition -/

/-- A fan-in bound holds for every larger bound. -/
theorem Program.FanInAtMost.mono {p : Program σ n g} {r s : ℕ} (h : p.FanInAtMost r)
    (hrs : r ≤ s) : p.FanInAtMost s :=
  Program.fanInAtMost_iff.2 fun k => (Program.fanInAtMost_iff.1 h k).trans hrs

/-- Continuing a program by another keeps a common fan-in bound. -/
theorem Program.FanInAtMost.append {k g₁ g₂ r : ℕ} {p : Program σ n g₁}
    {feed : Fin k → Wire n g₁} {q : Program σ k g₂} (hp : p.FanInAtMost r)
    (hq : q.FanInAtMost r) : (p.append feed q).FanInAtMost r := by
  induction q with
  | empty => exact hp
  | gate q line ih => exact ⟨ih hq.1, hq.2⟩

/-- A fan-in bound of a circuit holds for every larger bound. -/
theorem Circuit.FanInAtMost.mono {c : Circuit σ n m} {r s : ℕ} (h : c.FanInAtMost r)
    (hrs : r ≤ s) : c.FanInAtMost s :=
  Program.FanInAtMost.mono h hrs

/-- Sequential composition keeps a common fan-in bound. -/
theorem Circuit.FanInAtMost.comp {p : ℕ} {d : Circuit σ m p} {c : Circuit σ n m} {r : ℕ}
    (hd : d.FanInAtMost r) (hc : c.FanInAtMost r) : (d.comp c).FanInAtMost r :=
  Program.FanInAtMost.append hc hd

/-- Parallel composition keeps a common fan-in bound. -/
theorem Circuit.FanInAtMost.append {p : ℕ} {c : Circuit σ n m} {d : Circuit σ n p} {r : ℕ}
    (hc : c.FanInAtMost r) (hd : d.FanInAtMost r) : (c.append d).FanInAtMost r :=
  Program.FanInAtMost.append hc hd

/-- Single-output circuits side by side keep a common fan-in bound. -/
theorem Circuit.fanInAtMost_pi {m r : ℕ} {cs : Fin m → Circuit σ n 1}
    (h : ∀ j, (cs j).FanInAtMost r) : (Circuit.pi cs).FanInAtMost r := by
  induction m with
  | zero => exact Circuit.fanInAtMost_wiring _ _
  | succ m ih => exact (ih fun j => h _).append (h _)

/-! ### Bounded arity -/

/-- If every operation has arity at most `r`, every program has fan-in at most `r`. -/
theorem Program.fanInAtMost_of_arity_le {r : ℕ} (h : ∀ op, σ.Arity op ≤ r)
    (p : Program σ n g) : p.FanInAtMost r :=
  Program.fanInAtMost_iff.2 fun _ => h _

/-- If every operation has arity at most `r`, every circuit has fan-in at most `r`. -/
theorem Circuit.fanInAtMost_of_arity_le {r : ℕ} (h : ∀ op, σ.Arity op ≤ r)
    (c : Circuit σ n m) : c.FanInAtMost r :=
  Program.fanInAtMost_of_arity_le h c.program

/-- Over a signature with finitely many operations, every circuit has fan-in at most the largest
arity. -/
theorem Circuit.exists_fanInAtMost (σ : Signature) [Finite σ.Op] :
    ∃ r, ∀ {n m : ℕ} (c : Circuit σ n m), c.FanInAtMost r := by
  obtain ⟨r, hr⟩ := (Set.finite_range σ.Arity).bddAbove
  exact ⟨r, fun c => Circuit.fanInAtMost_of_arity_le (fun op => hr ⟨op, rfl⟩) c⟩

/-! ### Total wire count -/

/-- **Wire count** of a circuit: the total number of incoming wire occurrences across all gates,
equal to the sum of gate arities. -/
def Circuit.totalFanIn {σ : Signature} {n m : ℕ} (c : Circuit σ n m) : ℕ :=
  c.program.cost σ.Arity

/-- A pure wiring circuit has zero wire count. -/
@[simp] theorem Circuit.totalFanIn_wiring {σ : Signature} {n m : ℕ} (f : Fin m → Fin n) :
    (Circuit.wiring σ f).totalFanIn = 0 :=
  Circuit.cost_program_wiring f σ.Arity

/-- A single-gate circuit has wire count equal to the gate's arity. -/
@[simp] theorem Circuit.totalFanIn_oneGate {σ : Signature} {n : ℕ} (op : σ.Op)
    (args : Fin (σ.Arity op) → Fin n) :
    (Circuit.oneGate op args).totalFanIn = σ.Arity op :=
  Circuit.cost_program_oneGate op args σ.Arity

/-- Wire count of sequential composition is the sum of the wire counts. -/
@[simp] theorem Circuit.totalFanIn_comp {σ : Signature} {n m p : ℕ}
    (d : Circuit σ m p) (c : Circuit σ n m) :
    (d.comp c).totalFanIn = c.totalFanIn + d.totalFanIn :=
  Circuit.cost_program_comp d c σ.Arity

/-- Wire count of parallel composition is the sum of the wire counts. -/
@[simp] theorem Circuit.totalFanIn_append {σ : Signature} {n m p : ℕ}
    (c : Circuit σ n m) (d : Circuit σ n p) :
    (c.append d).totalFanIn = c.totalFanIn + d.totalFanIn :=
  Circuit.cost_program_append c d σ.Arity

/-- Wire count of a tuple of single-output circuits is the sum of their wire counts. -/
@[simp] theorem Circuit.totalFanIn_pi {σ : Signature} {n m : ℕ} (cs : Fin m → Circuit σ n 1) :
    (Circuit.pi cs).totalFanIn = ∑ j, (cs j).totalFanIn :=
  Circuit.cost_program_pi cs σ.Arity

/-- Wire count under gate simulation sums the wire counts of the replacement circuits. -/
theorem Circuit.totalFanIn_simulate {σ τ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) :
    (c.simulate impl).totalFanIn = c.program.cost fun op => (impl op).totalFanIn :=
  c.cost_program_simulate impl τ.Arity

/-- An arity-preserving map of signatures leaves wire count unchanged. -/
@[simp] theorem Circuit.totalFanIn_mapOp {σ τ : Signature} {n m : ℕ} (φ : σ.Hom τ)
    (c : Circuit σ n m) : (c.mapOp φ).totalFanIn = c.totalFanIn := by
  change (c.program.mapOp φ).cost τ.Arity = c.program.cost σ.Arity
  rw [Program.cost_mapOp]
  congr 1 with op : 1
  exact φ.arity_eq op

/-- Every gate's fan-in is bounded by the total wire count of the circuit. -/
theorem Circuit.fanInAtMost_totalFanIn {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.FanInAtMost c.totalFanIn := by
  rw [Circuit.FanInAtMost, Program.fanInAtMost_iff, totalFanIn, Program.cost_eq_sum]
  exact fun k => Finset.single_le_sum (f := fun j => σ.Arity (c.program.lines j).op)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

end Cslib.Circuits
