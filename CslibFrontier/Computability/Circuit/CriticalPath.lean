/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.FanIn
public import Mathlib.Data.Fintype.Sigma

/-!
# Critical paths, dead-gate elimination, and the `2n - 2m` structure theorem

Signature-generic wire out-degrees, syntactic dead-gate elimination, isolated variables, critical
paths, and two-variable intersection bottlenecks for bounded-fan-in circuits, following Section 7.1
of Fan, Li, and Yang [FanLiYang2022].

For each input wire `x` of a circuit `C`, the *critical path* `C.criticalPath x` walks forward
along unique outgoing gate slots until reaching a wire `C.criticalEndpoint x` whose out-degree in
`C` is not `1` (Definition 7.1). A circuit has *no dead gates* (`C.NoDeadGates`, called
*normalized* in [FanLiYang2022]) when every internal gate of out-degree `0` is a designated output
wire; syntactic dead-gate elimination (`C.exists_noDeadGates`) removes unused internal gates without
increasing gate count or fan-in. An *isolated variable* (`C.HasIsolatedVar`) is an input wire of
out-degree `0` that is not a designated output wire.

When a fan-in-`2` circuit has no dead gates, no isolated variables, and pairwise disjoint critical
paths, counting outgoing gate slots against critical endpoints gives `2 * n - 2 * m ≤ C.size`
(Lemma 7.4). Conversely, if two distinct inputs `x ≠ y` of a single-output fan-in-`2` circuit with
no dead gates have intersecting critical paths, there exist a shared internal gate `G` on both
critical paths and distinct input slots `tx ≠ ty` of `G` fed by the two paths (independent of
interpretation and base assignment) through whose gate operation `I (C.program.lines G).op` every
`2`-variable restriction to `(x, y)` factors via unary pre- and post-processing
(`C.exists_bottleneck_of_not_disjoint_criticalPath`).

## Main definitions

* `Cslib.Circuits.Circuit.outDeg`: out-degree of a wire in a circuit.
* `Cslib.Circuits.Circuit.NoDeadGates`: circuits with no unused non-output internal gates
  (*normalized* in [FanLiYang2022], Definition 7.1).
* `Cslib.Circuits.Circuit.HasIsolatedVar`: circuits with an unused non-output input wire.
* `Cslib.Circuits.Circuit.criticalPath`, `Cslib.Circuits.Circuit.criticalEndpoint`: the critical
  path and its terminal wire starting from each input coordinate.

## Main results

* `Cslib.Circuits.Circuit.exists_noDeadGates`: syntactic dead-gate elimination preserving
  evaluation, size upper bounds, and fan-in bounds.
* `Cslib.Circuits.Circuit.eval_update_of_outDeg_input_eq_zero`: updating an isolated input wire does
  not change circuit evaluation.
* `Cslib.Circuits.Circuit.two_mul_sub_two_mul_le_size`: Lemma 7.4 of [FanLiYang2022].
* `Cslib.Circuits.Circuit.exists_bottleneck_of_not_disjoint_criticalPath`: two-variable restriction
  bottleneck at the first intersection of two critical paths.

## References

* [Z. Fan, J. Li, and T. Yang, *The Exact Complexity of Pseudorandom Functions and the Black-Box
  Natural Proof Barrier for Bootstrapping Results in Computational Complexity*][FanLiYang2022],
  Section 7.1.
-/

public section

namespace Cslib.Circuits

universe v u

variable {σ : Signature.{v}} {n m g : ℕ}

/-! ### Wire ranks and gate input slots -/

/-- Topological rank of a wire: `0` for original inputs and `k + 1` for internal gate `k`. -/
@[expose] def Wire.rank : Wire n g → ℕ
  | .input _ => 0
  | .gate k => k.val + 1

@[simp] theorem Wire.rank_input (i : Fin n) : (Wire.input i : Wire n g).rank = 0 := rfl

@[simp] theorem Wire.rank_gate (k : Fin g) : (Wire.gate k : Wire n g).rank = k.val + 1 := rfl

/-- Every wire in a `g`-gate namespace has topological rank at most `g`. -/
theorem Wire.rank_le (w : Wire n g) : w.rank ≤ g :=
  match w with | .input _ => Nat.zero_le g | .gate k => k.isLt

/-- An input slot `(k, a)` of gate `k` in a circuit `C`. -/
abbrev Circuit.Slot (C : Circuit σ n m) : Type :=
  Σ k : Fin C.size, Fin (σ.Arity (C.program.lines k).op)

/-- The wire read by gate input slot `s` of `C`. -/
@[expose] def Circuit.slotWire (C : Circuit σ n m) (s : C.Slot) : Wire n C.size :=
  (C.program.lines s.1).wires s.2

/-- All gate input slots of `C`, listed in gate and argument order. -/
@[expose] def Circuit.allSlots (C : Circuit σ n m) : List C.Slot :=
  (List.finRange C.size).flatMap fun k =>
    (List.finRange (σ.Arity (C.program.lines k).op)).map fun a => ⟨k, a⟩

/-- Every gate input slot occurs in `C.allSlots`. -/
@[simp] theorem Circuit.mem_allSlots (C : Circuit σ n m) (s : C.Slot) : s ∈ C.allSlots := by
  rcases s with ⟨k, a⟩
  simp [Circuit.allSlots, List.mem_finRange]

/-- Each gate input slot occurs at most once in `C.allSlots`. -/
theorem Circuit.nodup_allSlots (C : Circuit σ n m) : C.allSlots.Nodup :=
  List.nodup_flatMap.mpr ⟨fun _ _ => (List.nodup_finRange _).map fun _ _ h =>
      eq_of_heq (Sigma.mk.inj_iff.mp h).2,
    (List.nodup_finRange C.size).pairwise_of_forall_ne fun _ _ _ _ hne =>
      List.disjoint_left.mpr fun _ h₁ h₂ => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
        exact hne (congrArg Sigma.fst (List.mem_map.mp h₂).choose_spec.2).symm⟩

/-- The gate input slots of `C` that read wire `v`. -/
@[expose] def Circuit.slotReaders (C : Circuit σ n m) (v : Wire n C.size) : List C.Slot :=
  C.allSlots.filter fun s => C.slotWire s == v

/-- Membership in `C.slotReaders v` characterizes slots reading `v`. -/
@[simp] theorem Circuit.mem_slotReaders (C : Circuit σ n m) {s : C.Slot} {v : Wire n C.size} :
    s ∈ C.slotReaders v ↔ C.slotWire s = v := by
  simp [Circuit.slotReaders]

/-- `C.slotReaders v` contains no duplicate slots. -/
theorem Circuit.nodup_slotReaders (C : Circuit σ n m) (v : Wire n C.size) :
    (C.slotReaders v).Nodup :=
  C.nodup_allSlots.filter _

/-- Every argument wire read by gate `k` has topological rank strictly smaller than gate `k`. -/
theorem Program.rank_lt_of_lines_eq (p : Program σ n g) (k : Fin g)
    {op : σ.Op} {wires : Fin (σ.Arity op) → Wire n g} (h : p.lines k = ⟨op, wires⟩)
    (a : Fin (σ.Arity op)) : (wires a).rank < (Wire.gate k : Wire n g).rank := by
  cases hw : wires a with
  | input _ => exact Nat.zero_lt_succ _
  | gate j =>
    obtain ⟨s, hs⟩ : ∃ s, (p.lines k).wires s = .gate j := h ▸ ⟨a, hw⟩
    exact Nat.succ_lt_succ (p.lt_of_lines_wires_eq_gate k s j hs)

/-- Every slot reading `v` belongs to a gate of strictly larger topological rank than `v`. -/
theorem Circuit.rank_lt_of_slotWire_eq (C : Circuit σ n m) {s : C.Slot} {v : Wire n C.size}
    (hs : C.slotWire s = v) : v.rank < (Wire.gate s.1 : Wire n C.size).rank :=
  match v with
  | .input _ => Nat.zero_lt_succ _
  | .gate j => Nat.succ_lt_succ (C.program.lt_of_lines_wires_eq_gate s.1 s.2 j hs)

/-- The out-degree of wire `v` in `C`: the number of gate input slots that read `v`. -/
@[expose] def Circuit.outDeg (C : Circuit σ n m) (v : Wire n C.size) : ℕ :=
  (C.slotReaders v).length

/-- Out-degree equals the cardinality of the fiber of `C.slotWire` over `v`. -/
theorem Circuit.outDeg_eq_card_filter (C : Circuit σ n m) (v : Wire n C.size) :
    C.outDeg v = (Finset.univ.filter fun s : C.Slot => C.slotWire s = v).card := by
  rw [Circuit.outDeg, ← List.toFinset_card_of_nodup (C.nodup_slotReaders v)]
  exact congrArg Finset.card (Finset.ext fun s => by simp)

/-- Wire `v` has out-degree `0` precisely when no gate slot reads `v`. -/
theorem Circuit.outDeg_eq_zero_iff (C : Circuit σ n m) {v : Wire n C.size} :
    C.outDeg v = 0 ↔ ∀ s : C.Slot, C.slotWire s ≠ v := by
  simp [Circuit.outDeg, List.eq_nil_iff_forall_not_mem]

/-- Wire `v` has out-degree `1` precisely when `C.slotReaders v` is a singleton list. -/
theorem Circuit.outDeg_eq_one_iff (C : Circuit σ n m) {v : Wire n C.size} :
    C.outDeg v = 1 ↔ ∃ s : C.Slot, C.slotReaders v = [s] :=
  List.length_eq_one_iff

/-- Summing `C.outDeg` over all wires counts every gate input slot of `C`. -/
theorem Circuit.sum_outDeg (C : Circuit σ n m) :
    (∑ v : Wire n C.size, C.outDeg v) = ∑ k : Fin C.size, σ.Arity (C.program.lines k).op := by
  simp [C.outDeg_eq_card_filter,
    ← Finset.card_eq_sum_card_fiberwise (fun s _ => Finset.mem_univ (C.slotWire s)),
    Fintype.card_sigma]

/-- Under fan-in bound `r`, the sum of wire out-degrees is at most `r * C.size`. -/
theorem Circuit.sum_outDeg_le_of_fanInAtMost (C : Circuit σ n m) {r : ℕ} (h : C.FanInAtMost r) :
    (∑ v : Wire n C.size, C.outDeg v) ≤ r * C.size := by
  rw [C.sum_outDeg]
  simpa [Nat.mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ r fun k _ =>
    Program.fanInAtMost_iff.mp h k

/-! ### Output wires, dead-gate freedom, and isolated variables -/

/-- The finite set of designated output wires of `C`. -/
@[expose] def Circuit.outputsFinset (C : Circuit σ n m) : Finset (Wire n C.size) :=
  Finset.univ.image C.outputs

theorem Circuit.mem_outputsFinset (C : Circuit σ n m) {v : Wire n C.size} :
    v ∈ C.outputsFinset ↔ ∃ j : Fin m, C.outputs j = v := by
  simp [Circuit.outputsFinset]

theorem Circuit.card_outputsFinset_le (C : Circuit σ n m) : C.outputsFinset.card ≤ m := by
  simpa [Circuit.outputsFinset] using Finset.card_image_le (f := C.outputs) (s := Finset.univ)

/-- A circuit has *no dead gates* if every internal gate of out-degree `0` is a designated output
wire (called *normalized* in Fan–Li–Yang [FanLiYang2022], Definition 7.1; named `NoDeadGates` here
to distinguish syntactic dead-gate freedom from semantic duplicate-gate merging in
`Cslib.Circuits.Circuit.Irredundant`). -/
@[expose] def Circuit.NoDeadGates (C : Circuit σ n m) : Prop :=
  ∀ k : Fin C.size, C.outDeg (.gate k) = 0 → .gate k ∈ C.outputsFinset

instance Circuit.instDecidableNoDeadGates (C : Circuit σ n m) : Decidable C.NoDeadGates :=
  inferInstanceAs (Decidable (∀ _ : Fin C.size, _ → _))

/-- A circuit *has an isolated variable* if some input wire has out-degree `0` and is not a
designated output wire (Fan–Li–Yang [FanLiYang2022], Definition 7.1). -/
@[expose] def Circuit.HasIsolatedVar (C : Circuit σ n m) : Prop :=
  ∃ i : Fin n, C.outDeg (.input i) = 0 ∧ .input i ∉ C.outputsFinset

instance Circuit.instDecidableHasIsolatedVar (C : Circuit σ n m) :
    Decidable C.HasIsolatedVar :=
  inferInstanceAs (Decidable (∃ _ : Fin n, _ ∧ _))

/-- Deleting an internal gate `k₀` that is read by no gate of `p` yields a `g`-gate program and a
partial wire map preserving traces and fan-in bounds. -/
private theorem Program.exists_deleteUnusedGate :
    ∀ {g : ℕ} (p : Program σ n (g + 1)) (k₀ : Fin (g + 1)),
      (∀ (k : Fin (g + 1)) (a : Fin (σ.Arity (p.lines k).op)),
        (p.lines k).wires a ≠ .gate k₀) →
      ∃ (q : Program σ n g) (ρ : ∀ w : Wire n (g + 1), w ≠ .gate k₀ → Wire n g),
        (∀ {U : Type u} (I : Interpretation σ U) (x : Fin n → U) (w : Wire n (g + 1))
          (hw : w ≠ .gate k₀), q.trace I x (ρ w hw) = p.trace I x w) ∧
        (∀ r, p.FanInAtMost r → q.FanInAtMost r)
  | g, .gate q line, k₀ => by
    refine Fin.lastCases (fun _ => ?_) (fun k' hunused => ?_) k₀
    · refine ⟨q, fun w => w.lastCases (fun h => absurd rfl h) (fun w _ => w), fun I x w =>
        w.lastCases (fun h => absurd rfl h) fun w _ => by cases w <;> simp [Wire.lastCases],
        fun _ hp => hp.1⟩
    · cases g with
      | zero => exact k'.elim0
      | succ g' =>
        have hlineUnused (a : Fin (σ.Arity line.op)) : line.wires a ≠ .gate k' := fun heq => by
          have := hunused (Fin.last _)
          rw [Program.lines_gate_last] at this
          exact this a (by simp [heq, Wire.Renaming.castSucc])
        have hqUnused (k : Fin (g' + 1)) (a : Fin (σ.Arity (q.lines k).op)) :
            (q.lines k).wires a ≠ .gate k' := fun heq => by
          have := hunused k.castSucc
          rw [Program.lines_gate_castSucc] at this
          exact this a (by simp [heq, Wire.Renaming.castSucc])
        obtain ⟨q', ρ', htrace', hfan'⟩ := Program.exists_deleteUnusedGate q k' hqUnused
        refine ⟨q'.gate ⟨line.op, fun a => ρ' (line.wires a) (hlineUnused a)⟩,
          fun w => w.lastCases (fun _ => .gate (Fin.last g'))
            (fun w hw => (ρ' w fun h => hw (congrArg Wire.castSucc h)).castSucc),
          fun I x w => w.lastCases
            (fun _ => by
              simpa [Wire.lastCases, Line.eval, Function.comp_def, Program.trace] using
                congrArg (I line.op) (funext fun a => htrace' I x (line.wires a) (hlineUnused a)))
            (fun w _ => by cases w <;> simp [Wire.lastCases, Program.trace_gate_castSucc, htrace']),
          fun r hp => ⟨hfan' r hp.1, hp.2⟩⟩

/-- **Dead-gate elimination**: every circuit has an equivalent circuit with `NoDeadGates`
(*normalized* in [FanLiYang2022], Definition 7.1), no more gates, and the same fan-in bounds. -/
theorem Circuit.exists_noDeadGates (C : Circuit σ n m) :
    ∃ C' : Circuit σ n m, C'.NoDeadGates ∧ C'.size ≤ C.size ∧
      (∀ {U : Type u} (I : Interpretation σ U) (x : Fin n → U), C'.eval I x = C.eval I x) ∧
      (∀ r, C.FanInAtMost r → C'.FanInAtMost r) := by
  by_cases hnoDead : C.NoDeadGates
  · exact ⟨C, hnoDead, le_rfl, fun _ _ => rfl, fun _ h => h⟩
  · simp only [Circuit.NoDeadGates, not_forall] at hnoDead
    obtain ⟨k₀, hout0, hnotOut⟩ := hnoDead
    rcases C with ⟨_ | @⟨g, q, line⟩, outputs⟩
    · exact k₀.elim0
    · have houtNe j : outputs j ≠ .gate k₀ := fun hj =>
        hnotOut ((Circuit.mem_outputsFinset ⟨_, outputs⟩).mpr ⟨j, hj⟩)
      obtain ⟨q', ρ, htrace, hfan⟩ := Program.exists_deleteUnusedGate.{v, u} (q.gate line) k₀
        fun k a => (Circuit.outDeg_eq_zero_iff ⟨_, outputs⟩).mp hout0 ⟨k, a⟩
      obtain ⟨C', h1, h2, h3, h4⟩ :=
        Circuit.exists_noDeadGates ⟨q', fun j => ρ (outputs j) (houtNe j)⟩
      exact ⟨C', h1, h2.trans (Nat.le_succ g),
        fun I x => (h3 I x).trans (funext fun j => htrace I x (outputs j) (houtNe j)),
        fun r hr => h4 r (hfan r hr)⟩
termination_by C.size

/-- An input wire of out-degree `0` that is not a designated output wire has no effect on circuit
evaluation under any interpretation. -/
theorem Circuit.eval_update_of_outDeg_input_eq_zero {U : Type u} [DecidableEq (Fin n)]
    (C : Circuit σ n m) (I : Interpretation σ U) {i : Fin n}
    (hout : C.outDeg (.input i) = 0) (hnotOut : .input i ∉ C.outputsFinset)
    (ρ : Fin n → U) (b : U) :
    C.eval I (Function.update ρ i b) = C.eval I ρ := by
  refine funext fun j => C.program.wire_induction
    (P := fun w => w ≠ .input i →
      C.program.trace I (Function.update ρ i b) w = C.program.trace I ρ w)
    (fun z hz => by simp [Function.update_of_ne (mt (congrArg Wire.input) hz)])
    (fun k ih _ => by
      rw [C.program.trace_gate, C.program.trace_gate]
      exact congrArg _ (funext fun a => ih a (C.outDeg_eq_zero_iff.mp hout ⟨k, a⟩)))
    (C.outputs j) fun h => hnotOut (C.mem_outputsFinset.mpr ⟨j, h⟩)

/-! ### Critical paths and Lemma 7.4 -/

/-- If `v` has a unique outgoing slot `s`, return `some s`; otherwise `none`. -/
@[expose] def Circuit.uniqueReaderSlot (C : Circuit σ n m) (v : Wire n C.size) : Option C.Slot :=
  match C.slotReaders v with
  | [s] => some s
  | _ => none

theorem Circuit.uniqueReaderSlot_eq_some_iff (C : Circuit σ n m) {v : Wire n C.size} {s : C.Slot} :
    C.uniqueReaderSlot v = some s ↔ C.slotReaders v = [s] := by
  unfold Circuit.uniqueReaderSlot
  split <;> simp_all

theorem Circuit.uniqueReaderSlot_eq_none_iff (C : Circuit σ n m) {v : Wire n C.size} :
    C.uniqueReaderSlot v = none ↔ C.outDeg v ≠ 1 := by
  unfold Circuit.uniqueReaderSlot
  split <;> simp_all [C.outDeg_eq_one_iff]

/-- Follow unique outgoing gate slots starting from `v` for at most `fuel` steps. -/
@[expose] def Circuit.criticalPathAux (C : Circuit σ n m) :
    ℕ → Wire n C.size → List (Wire n C.size)
  | 0, v => [v]
  | fuel + 1, v =>
      match C.uniqueReaderSlot v with
      | some s => v :: C.criticalPathAux fuel (.gate s.1)
      | none => [v]

/-- `C.criticalPathAux` is never empty. -/
theorem Circuit.criticalPathAux_ne_nil (C : Circuit σ n m) (fuel : ℕ) (v : Wire n C.size) :
    C.criticalPathAux fuel v ≠ [] := by
  cases fuel <;> cases h : C.uniqueReaderSlot v <;> simp [Circuit.criticalPathAux, h]

/-- The first wire of `C.criticalPathAux fuel v` is `v`. -/
@[simp] theorem Circuit.head_criticalPathAux (C : Circuit σ n m) (fuel : ℕ) (v : Wire n C.size) :
    (C.criticalPathAux fuel v).head (C.criticalPathAux_ne_nil fuel v) = v := by
  cases fuel <;> cases h : C.uniqueReaderSlot v <;> simp [Circuit.criticalPathAux, h]

/-- Every wire in the tail of `C.criticalPathAux fuel v` has strictly larger rank than `v`. -/
theorem Circuit.rank_lt_of_mem_tail_criticalPathAux (C : Circuit σ n m) :
    ∀ (fuel : ℕ) (v w : Wire n C.size), w ∈ (C.criticalPathAux fuel v).tail → v.rank < w.rank
  | 0, _, _, hw => by simp [Circuit.criticalPathAux] at hw
  | fuel + 1, v, w, hw => by
    cases h : C.uniqueReaderSlot v with
    | none => simp [Circuit.criticalPathAux, h] at hw
    | some s =>
      have hstep := C.rank_lt_of_slotWire_eq (C.mem_slotReaders.mp
        ((C.uniqueReaderSlot_eq_some_iff.mp h).symm ▸ List.mem_singleton_self s))
      rw [Circuit.criticalPathAux, h, List.tail_cons,
        ← List.cons_head_tail (C.criticalPathAux_ne_nil fuel _), head_criticalPathAux] at hw
      rcases List.mem_cons.mp hw with rfl | htail
      exacts [hstep, hstep.trans (C.rank_lt_of_mem_tail_criticalPathAux fuel _ w htail)]

/-- Every wire in the tail of `C.criticalPathAux fuel v` is an internal gate wire. -/
theorem Circuit.gate_of_mem_tail_criticalPathAux (C : Circuit σ n m) (fuel : ℕ)
    (v w : Wire n C.size) (hw : w ∈ (C.criticalPathAux fuel v).tail) :
    ∃ k : Fin C.size, w = .gate k :=
  match w, C.rank_lt_of_mem_tail_criticalPathAux fuel v w hw with
  | .input _, h => absurd h (Nat.not_lt_zero _)
  | .gate k, _ => ⟨k, rfl⟩

/-- Along `C.criticalPathAux fuel v`, topological ranks strictly increase with list index. -/
theorem Circuit.rank_lt_criticalPathAux_getElem (C : Circuit σ n m) :
    ∀ (fuel : ℕ) (v : Wire n C.size) {i j : ℕ}
      (hi : i < (C.criticalPathAux fuel v).length)
      (hj : j < (C.criticalPathAux fuel v).length),
      i < j → (C.criticalPathAux fuel v)[i].rank < (C.criticalPathAux fuel v)[j].rank := by
  suffices ∀ fuel v, (C.criticalPathAux fuel v).Pairwise (fun a b => a.rank < b.rank) from
    fun fuel v {_ _} hi hj hij => List.pairwise_iff_getElem.mp (this fuel v) _ _ hi hj hij
  intro fuel
  induction fuel with
  | zero => exact fun _ => List.pairwise_singleton _ _
  | succ f ih =>
    intro w
    cases h : C.uniqueReaderSlot w with
    | none => simp [Circuit.criticalPathAux, h]
    | some s =>
      rw [Circuit.criticalPathAux, h, List.pairwise_cons]
      exact ⟨fun u hu => C.rank_lt_of_mem_tail_criticalPathAux (f + 1) w u
        (by simpa [Circuit.criticalPathAux, h] using hu), ih (.gate s.1)⟩

/-- `C.criticalPathAux fuel v` contains no duplicate wires. -/
theorem Circuit.nodup_criticalPathAux (C : Circuit σ n m) (fuel : ℕ) (v : Wire n C.size) :
    (C.criticalPathAux fuel v).Nodup :=
  List.pairwise_iff_getElem.mpr fun _ _ hi hj hij he =>
    (Nat.ne_of_lt (C.rank_lt_criticalPathAux_getElem fuel v hi hj hij)) (congrArg Wire.rank he)

/-- Every consecutive pair `(p[i], p[i + 1])` in `C.criticalPathAux fuel v` witnesses a unique
outgoing slot reading `p[i]` at gate `p[i + 1]`. -/
theorem Circuit.criticalPathAux_step (C : Circuit σ n m) :
    ∀ (fuel : ℕ) (v : Wire n C.size) {i : ℕ}
      (hi : i + 1 < (C.criticalPathAux fuel v).length),
      ∃ s : C.Slot,
        C.slotReaders ((C.criticalPathAux fuel v)[i]'(Nat.lt_of_succ_lt hi)) = [s] ∧
        (C.criticalPathAux fuel v)[i + 1] = .gate s.1
  | 0, _, _, hi => by simp [Circuit.criticalPathAux] at hi
  | fuel + 1, v, i, hi => by
    cases h : C.uniqueReaderSlot v with
    | none => simp [Circuit.criticalPathAux, h] at hi
    | some s =>
      cases i with
      | zero =>
        exact ⟨s, by simpa [Circuit.criticalPathAux, h] using C.uniqueReaderSlot_eq_some_iff.mp h,
          by simp [Circuit.criticalPathAux, h, List.getElem_zero
            (List.length_pos_iff.mpr (C.criticalPathAux_ne_nil fuel _))]⟩
      | succ i' =>
        simpa only [Circuit.criticalPathAux, h, List.getElem_cons_succ] using
          C.criticalPathAux_step fuel (.gate s.1) (by simpa [Circuit.criticalPathAux, h] using hi)

/-- When `C.size ≤ fuel + v.rank`, the last wire of `C.criticalPathAux fuel v` does not have
out-degree `1`. -/
theorem Circuit.outDeg_getLast_criticalPathAux_ne_one (C : Circuit σ n m) :
    ∀ (fuel : ℕ) (v : Wire n C.size), C.size ≤ fuel + v.rank →
      C.outDeg ((C.criticalPathAux fuel v).getLast (C.criticalPathAux_ne_nil fuel v)) ≠ 1
  | 0, v, h => by
    have h0 : C.outDeg v = 0 := C.outDeg_eq_zero_iff.2 fun s hs =>
      Nat.not_lt.mpr ((Wire.rank_le _).trans (Nat.zero_add v.rank ▸ h))
        (C.rank_lt_of_slotWire_eq hs)
    simp [Circuit.criticalPathAux, h0]
  | fuel + 1, v, h => by
    cases hu : C.uniqueReaderSlot v with
    | none => simpa [Circuit.criticalPathAux, hu] using C.uniqueReaderSlot_eq_none_iff.mp hu
    | some s =>
      have hstep := C.rank_lt_of_slotWire_eq (C.mem_slotReaders.mp
        ((C.uniqueReaderSlot_eq_some_iff.mp hu).symm ▸ List.mem_singleton_self s))
      simpa only [Circuit.criticalPathAux, hu,
        List.getLast_cons (C.criticalPathAux_ne_nil fuel (.gate s.1))] using
        C.outDeg_getLast_criticalPathAux_ne_one fuel (.gate s.1) (by omega)

/-- The *critical path* starting at input `x` in `C` (Fan–Li–Yang [FanLiYang2022],
Definition 7.1). -/
@[expose] def Circuit.criticalPath (C : Circuit σ n m) (x : Fin n) : List (Wire n C.size) :=
  C.criticalPathAux C.size (.input x)

/-- Every critical path is nonempty. -/
theorem Circuit.criticalPath_ne_nil (C : Circuit σ n m) (x : Fin n) :
    C.criticalPath x ≠ [] :=
  C.criticalPathAux_ne_nil C.size (.input x)

/-- The terminal wire of the critical path starting at input `x`. -/
@[expose] def Circuit.criticalEndpoint (C : Circuit σ n m) (x : Fin n) : Wire n C.size :=
  (C.criticalPath x).getLast (C.criticalPath_ne_nil x)

@[simp] theorem Circuit.head_criticalPath (C : Circuit σ n m) (x : Fin n) :
    (C.criticalPath x).head (C.criticalPath_ne_nil x) = .input x :=
  C.head_criticalPathAux C.size (.input x)

@[simp] theorem Circuit.criticalPath_zero_getElem (C : Circuit σ n m) (x : Fin n) :
    (C.criticalPath x)[0]'(List.length_pos_iff.mpr (C.criticalPath_ne_nil x)) = .input x := by
  simp [List.getElem_zero]

theorem Circuit.nodup_criticalPath (C : Circuit σ n m) (x : Fin n) :
    (C.criticalPath x).Nodup :=
  C.nodup_criticalPathAux C.size (.input x)

theorem Circuit.gate_of_mem_tail_criticalPath (C : Circuit σ n m) (x : Fin n)
    {w : Wire n C.size} (hw : w ∈ (C.criticalPath x).tail) :
    ∃ k : Fin C.size, w = .gate k :=
  C.gate_of_mem_tail_criticalPathAux C.size (.input x) w hw

theorem Circuit.criticalEndpoint_mem (C : Circuit σ n m) (x : Fin n) :
    C.criticalEndpoint x ∈ (C.criticalPath x).toFinset :=
  List.mem_toFinset.mpr (List.getLast_mem (C.criticalPath_ne_nil x))

/-- The terminal wire of every critical path has out-degree different from `1`. -/
theorem Circuit.outDeg_criticalEndpoint_ne_one (C : Circuit σ n m) (x : Fin n) :
    C.outDeg (C.criticalEndpoint x) ≠ 1 :=
  C.outDeg_getLast_criticalPathAux_ne_one C.size (.input x) (by simp)

/-- **Fan–Li–Yang Lemma 7.4**: every circuit of fan-in at most `2` with `n` inputs, `m` outputs,
no dead gates (*normalized* in [FanLiYang2022]), no isolated variable, and pairwise disjoint
critical paths has at least `2 * n - 2 * m` gates. -/
theorem Circuit.two_mul_sub_two_mul_le_size (C : Circuit σ n m)
    (hfan : C.FanInAtMost 2) (hnoDead : C.NoDeadGates) (hiso : ¬ C.HasIsolatedVar)
    (hdisj : Pairwise fun x y => Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset) :
    2 * n - 2 * m ≤ C.size := by
  let bonus (v : Wire n C.size) : ℕ := if v ∈ C.outputsFinset then 2 else 0
  have hzero_out : ∀ v : Wire n C.size, C.outDeg v = 0 → v ∈ C.outputsFinset
    | .input i, hv => Classical.byContradiction fun hnot => hiso ⟨i, hv, hnot⟩
    | .gate k, hv => hnoDead k hv
  let E : Finset (Wire n C.size) := Finset.univ.image C.criticalEndpoint
  have hcardE : E.card = n :=
    (Finset.card_image_of_injective (f := C.criticalEndpoint) _ fun x y hxy =>
      Classical.byContradiction fun hne =>
      Finset.disjoint_left.mp (hdisj hne) (C.criticalEndpoint_mem x)
        (hxy ▸ C.criticalEndpoint_mem y)).trans (Finset.card_fin n)
  have hlowE : 2 * n ≤ ∑ v ∈ E, (C.outDeg v + bonus v) := by
    simpa [hcardE, Nat.mul_comm] using
      Finset.card_nsmul_le_sum E (fun v => C.outDeg v + bonus v) 2 fun v hv => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
        have := C.outDeg_criticalEndpoint_ne_one x
        grind
  have hlowCompl : C.size ≤ ∑ v ∈ Eᶜ, (C.outDeg v + bonus v) := by
    simpa [show Eᶜ.card = C.size by grind [Finset.card_compl, Wire.card]] using
      Finset.card_nsmul_le_sum Eᶜ (fun v => C.outDeg v + bonus v) 1 fun v _ => by grind
  have := (Nat.add_le_add hlowE hlowCompl).trans_eq (Finset.sum_add_sum_compl E _) |>.trans <|
    (Finset.sum_add_distrib (s := Finset.univ) (f := C.outDeg) (g := bonus)).trans_le
      (Nat.add_le_add (C.sum_outDeg_le_of_fanInAtMost hfan)
        (by simpa [bonus, Nat.mul_comm] using Nat.mul_le_mul_left 2 C.card_outputsFinset_le))
  omega

/-! ### Two-variable bottleneck at intersecting critical paths -/

/-- In a single-output circuit with `NoDeadGates`, the designated output wire has out-degree `0`. -/
theorem Circuit.outDeg_output_eq_zero_of_noDeadGates (C : Circuit σ n 1) (hnoDead : C.NoDeadGates) :
    C.outDeg (C.outputs 0) = 0 := by
  rcases Nat.eq_zero_or_pos C.size with h0 | hpos
  · exact C.outDeg_eq_zero_iff.2 fun s => (h0 ▸ s.1).elim0
  · let kMax : Fin C.size := ⟨C.size - 1, Nat.sub_lt hpos zero_lt_one⟩
    have hkMax : C.outDeg (.gate kMax) = 0 := C.outDeg_eq_zero_iff.2 fun s hs =>
      Nat.not_lt.mpr (Nat.le_sub_one_of_lt s.1.isLt)
        (C.program.lt_of_lines_wires_eq_gate s.1 s.2 kMax hs)
    obtain ⟨j, hj⟩ := C.mem_outputsFinset.mp (hnoDead kMax hkMax)
    rw [Subsingleton.elim j 0] at hj
    rwa [hj]

/-- An input wire lies on the critical path from input `y` only if it is `y` itself: every later
wire of the path is a gate. -/
theorem Circuit.input_mem_criticalPath_iff (C : Circuit σ n m) {x y : Fin n} :
    Wire.input x ∈ C.criticalPath y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ List.mem_of_getElem (C.criticalPath_zero_getElem x)⟩
  rw [← List.cons_head_tail (C.criticalPath_ne_nil y), C.head_criticalPath, List.mem_cons] at h
  rcases h with h | h
  · exact Wire.input.inj h
  · obtain ⟨_, ⟨⟩⟩ := C.gate_of_mem_tail_criticalPath y h

/-- Every wire strictly before position `i` of a critical path has smaller rank than the wire at
position `i`. -/
private theorem Circuit.rank_lt_of_mem_take_criticalPath (C : Circuit σ n m) (x : Fin n) {i : ℕ}
    (hi : i < (C.criticalPath x).length) {w : Wire n C.size}
    (hw : w ∈ (C.criticalPath x).take i) : w.rank < (C.criticalPath x)[i].rank := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hw
  exact C.rank_lt_criticalPathAux_getElem C.size (.input x) _ hi (by omega)

/-- The prefix of a critical path before position `i` is closed under reading: a slot reading one
of its wires belongs to the gate at position `i` or to a gate of the prefix. -/
private theorem Circuit.gate_mem_take_criticalPath (C : Circuit σ n m) (x : Fin n) {i : ℕ}
    (hi : i < (C.criticalPath x).length) {s : C.Slot}
    (hs : C.slotWire s ∈ (C.criticalPath x).take i) :
    Wire.gate s.1 = (C.criticalPath x)[i] ∨ Wire.gate s.1 ∈ (C.criticalPath x).take i := by
  obtain ⟨j, hj, hjs⟩ := List.mem_take_iff_getElem.mp hs
  obtain ⟨r, hr, hrGate⟩ := C.criticalPathAux_step C.size (.input x) (i := j)
    (show j + 1 < (C.criticalPath x).length by omega)
  obtain rfl : s = r := List.mem_singleton.mp (hr ▸ C.mem_slotReaders.mpr hjs.symm)
  rw [← hrGate]
  rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with rfl | hlt
  exacts [.inl rfl, .inr (List.mem_take_iff_getElem.mpr ⟨j + 1, by omega, rfl⟩)]

/-- Every wire strictly before position `i` of a critical path has out-degree `1`. -/
private theorem Circuit.outDeg_eq_one_of_mem_take_criticalPath (C : Circuit σ n m) (x : Fin n)
    {i : ℕ} (hi : i < (C.criticalPath x).length) {w : Wire n C.size}
    (hw : w ∈ (C.criticalPath x).take i) : C.outDeg w = 1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hw
  obtain ⟨r, hr, -⟩ := C.criticalPathAux_step C.size (.input x) (i := j)
    (show j + 1 < (C.criticalPath x).length by omega)
  simp [Circuit.outDeg, Circuit.criticalPath, hr]

/-- If the critical paths of two distinct inputs `x` and `y` intersect, they first meet at a gate
`G`: the paths reach `G` from positions `a` and `b`, whose wires read `G` through its slots `tx` and
`ty`, and the prefixes of the two paths up to these positions are disjoint. -/
private theorem Circuit.exists_first_meet_criticalPath (C : Circuit σ n m) {x y : Fin n}
    (hxy : x ≠ y)
    (hinter : ¬ Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset) :
    ∃ (a b : ℕ) (ha : a + 1 < (C.criticalPath x).length) (hb : b + 1 < (C.criticalPath y).length)
      (G : Fin C.size) (tx ty : Fin (σ.Arity (C.program.lines G).op)),
      C.slotWire ⟨G, tx⟩ = (C.criticalPath x)[a] ∧
      C.slotWire ⟨G, ty⟩ = (C.criticalPath y)[b] ∧
      (C.criticalPath x)[a + 1] = .gate G ∧ (C.criticalPath y)[b + 1] = .gate G ∧
      ((C.criticalPath x).take (a + 1)).Disjoint ((C.criticalPath y).take (b + 1)) := by
  classical
  obtain ⟨w, hwx, hwy⟩ := Finset.not_disjoint_iff.mp hinter
  have hlt : (C.criticalPath x).findIdx (· ∈ C.criticalPath y) < (C.criticalPath x).length :=
    List.findIdx_lt_length.mpr
      ⟨w, List.mem_toFinset.mp hwx, by simpa using List.mem_toFinset.mp hwy⟩
  have hmem : (C.criticalPath x)[(C.criticalPath x).findIdx (· ∈ C.criticalPath y)] ∈
      C.criticalPath y := by simpa using List.findIdx_getElem (w := hlt)
  have hfirst (k : ℕ) (hk : k < (C.criticalPath x).findIdx (· ∈ C.criticalPath y)) :
      (C.criticalPath x)[k]'(hk.trans hlt) ∉ C.criticalPath y := by
    simpa using List.not_of_lt_findIdx hk
  generalize (C.criticalPath x).findIdx (· ∈ C.criticalPath y) = i at hlt hmem hfirst
  obtain ⟨j, hj, hji⟩ := List.getElem_of_mem hmem
  rcases i with _ | a
  · exact absurd (C.input_mem_criticalPath_iff.mp (by simpa using hmem)) hxy
  rcases j with _ | b
  · exact absurd (C.input_mem_criticalPath_iff.mp (by simpa [← hji] using List.getElem_mem hlt))
      hxy.symm
  obtain ⟨⟨G, tx⟩, hxRead, hxGate⟩ := C.criticalPathAux_step C.size (.input x) hlt
  obtain ⟨⟨G', ty⟩, hyRead, hyGate⟩ := C.criticalPathAux_step C.size (.input y) hj
  obtain rfl : G = G' := Wire.gate.inj (hxGate.symm.trans (hji.symm.trans hyGate))
  refine ⟨a, b, hlt, hj, G, tx, ty, C.mem_slotReaders.mp (by simp [Circuit.criticalPath, hxRead]),
    C.mem_slotReaders.mp (by simp [Circuit.criticalPath, hyRead]), hxGate, hyGate,
    List.disjoint_left.mpr fun v hvx hvy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hvx
  exact hfirst k (by omega) (List.mem_of_mem_take hvy)

/-- **Critical-path bottleneck lemma**: if two distinct input variables `x ≠ y` of a single-output
fan-in-`2` circuit `C` with `NoDeadGates` have intersecting critical paths, then there exist a
shared internal gate `G` on both critical paths and two distinct input slots `tx ≠ ty` of `G`
reading wires of `C.criticalPath x` and `C.criticalPath y` respectively (independent of the
carrier, interpretation, and base assignment) such that for every carrier `U`, interpretation
`I : Interpretation σ U`, and assignment `ρ : Fin n → U`, there exist unary functions
`f₁, f₂, f₃ : U → U` such that for all `bx, by_ : U`, gate `G` evaluates to
`I (C.program.lines G).op (fun t => if t = tx then f₂ bx else f₃ by_)` and the circuit output
evaluates to `f₁ (I (C.program.lines G).op fun t => if t = tx then f₂ bx else f₃ by_)`. -/
theorem Circuit.exists_bottleneck_of_not_disjoint_criticalPath
    (C : Circuit σ n 1)
    (hfan : C.FanInAtMost 2) (hnoDead : C.NoDeadGates) {x y : Fin n} (hxy : x ≠ y)
    (hinter : ¬ Disjoint (C.criticalPath x).toFinset (C.criticalPath y).toFinset) :
    ∃ (G : Fin C.size) (tx ty : Fin (σ.Arity (C.program.lines G).op)),
      Wire.gate G ∈ C.criticalPath x ∧ Wire.gate G ∈ C.criticalPath y ∧
      C.slotWire ⟨G, tx⟩ ∈ C.criticalPath x ∧ C.slotWire ⟨G, ty⟩ ∈ C.criticalPath y ∧
      tx ≠ ty ∧
      ∀ {U : Type u} (I : Interpretation σ U) (ρ : Fin n → U), ∃ f₁ f₂ f₃ : U → U,
        ∀ bx by_ : U,
          C.program.trace I (Function.update (Function.update ρ x bx) y by_) (.gate G) =
            I (C.program.lines G).op (fun t => if t = tx then f₂ bx else f₃ by_) ∧
          C.eval I (Function.update (Function.update ρ x bx) y by_) 0 =
            f₁ (I (C.program.lines G).op fun t => if t = tx then f₂ bx else f₃ by_) := by
  obtain ⟨a, b, ha, hb, G, tx, ty, hxWire, hyWire, hxGate, hyGate, hdisj⟩ :=
    C.exists_first_meet_criticalPath hxy hinter
  set Px := (C.criticalPath x).take (a + 1)
  set Py := (C.criticalPath y).take (b + 1)
  have hxMem : (C.criticalPath x)[a] ∈ Px := List.mem_take_iff_getElem.mpr ⟨a, by omega, rfl⟩
  have hyMem : (C.criticalPath y)[b] ∈ Py := List.mem_take_iff_getElem.mpr ⟨b, by omega, rfl⟩
  have htxy : tx ≠ ty := fun h =>
    List.disjoint_left.mp hdisj hxMem ((h ▸ hxWire).symm.trans hyWire ▸ hyMem)
  refine ⟨G, tx, ty, hxGate ▸ List.getElem_mem ha, hyGate ▸ List.getElem_mem hb,
    hxWire ▸ List.getElem_mem (Nat.lt_of_succ_lt ha),
    hyWire ▸ List.getElem_mem (Nat.lt_of_succ_lt hb), htxy, fun {U} I ρ => ?_⟩
  let T (w : Wire n C.size) (p : U × U) : U :=
    C.program.trace I (Function.update (Function.update ρ x p.1) y p.2) w
  let Compat (p q : U × U) (w : Wire n C.size) : Prop :=
    if w ∈ Px then p.1 = q.1
    else if w ∈ Py then p.2 = q.2
    else w.rank < (Wire.gate G : Wire n C.size).rank ∨ T (.gate G) p = T (.gate G) q
  have htrace (p q : U × U) (w : Wire n C.size) : Compat p q w → T w p = T w q := by
    induction w using C.program.wire_induction with
    | input z =>
      have : Wire.input z ∈ Px → z = x :=
        fun h => C.input_mem_criticalPath_iff.mp (List.mem_of_mem_take h)
      have : Wire.input z ∈ Py → z = y :=
        fun h => C.input_mem_criticalPath_iff.mp (List.mem_of_mem_take h)
      have : Wire.input x ∈ Px :=
        List.mem_take_iff_getElem.mpr ⟨0, by omega, C.criticalPath_zero_getElem x⟩
      have : Wire.input y ∈ Py :=
        List.mem_take_iff_getElem.mpr ⟨0, by omega, C.criticalPath_zero_getElem y⟩
      grind [Program.trace_input, Function.update_apply]
    | gate k ih =>
      intro hC
      have := C.rank_lt_of_mem_take_criticalPath x ha (w := .gate k)
      have := C.rank_lt_of_mem_take_criticalPath y hb (w := .gate k)
      by_cases hkG : k = G
      · grind
      · refine (C.program.trace_gate I _ k).trans
          ((congrArg _ (funext fun t => ih t ?_)).trans (C.program.trace_gate I _ k).symm)
        have := C.rank_lt_of_slotWire_eq (s := ⟨k, t⟩) rfl
        have := C.gate_mem_take_criticalPath x ha (s := ⟨k, t⟩)
        have := C.gate_mem_take_criticalPath y hb (s := ⟨k, t⟩)
        have : Wire.gate k ∈ Px → Wire.gate k ∉ Py := fun h => List.disjoint_left.mp hdisj h
        grind [Circuit.slotWire]
  have hfanG := Program.fanInAtMost_iff.mp hfan G
  have hG (p) : T (.gate G) p = I (C.program.lines G).op
      (fun t => if t = tx then T (C.criticalPath x)[a] (p.1, p.1)
        else T (C.criticalPath y)[b] (p.2, p.2)) :=
    (C.program.trace_gate I _ G).trans <| congrArg _ <| funext fun t => by
      split_ifs with ht
      · exact ht ▸ (congrArg (T · p) hxWire).trans (htrace p (p.1, p.1) _ (by simp [Compat, hxMem]))
      · exact (show t = ty by omega) ▸ (congrArg (T · p) hyWire).trans
          (htrace p (p.2, p.2) _ (by simp [Compat, hyMem, List.disjoint_right.mp hdisj hyMem]))
  have hfactor : (T (C.outputs 0)).FactorsThrough (T (.gate G)) := fun p q hpq => htrace p q _ <| by
    have := C.outDeg_output_eq_zero_of_noDeadGates hnoDead
    have := C.outDeg_eq_one_of_mem_take_criticalPath x ha (w := C.outputs 0)
    have := C.outDeg_eq_one_of_mem_take_criticalPath y hb (w := C.outputs 0)
    grind
  exact ⟨Function.extend (T (.gate G)) (T (C.outputs 0)) _root_.id,
    fun bx => T (C.criticalPath x)[a] (bx, bx), fun by_ => T (C.criticalPath y)[b] (by_, by_),
    fun bx by_ => ⟨hG (bx, by_),
      (hfactor.extend_apply _ (bx, by_)).symm.trans (congrArg _ (hG (bx, by_)))⟩⟩

end Cslib.Circuits
