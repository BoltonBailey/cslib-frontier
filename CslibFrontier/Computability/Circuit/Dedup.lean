/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Circuit/MapLines.lean`)

public import CslibFrontier.Computability.Circuit.MapLines
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Wire-subset depth bounds and generic wire deduplication

A circuit gate reading a wire multiple times can often be replaced by a gate over its distinct
wires `(List.ofFn line.wires).dedup` (for idempotent gates such as unbounded-fan-in `AND`/`OR`,
or by aggregating coefficients of weighted linear threshold gates). Because every wire read by
the deduplicated line was already read by the original line, wire-subset depth monotonicity
(`Line.depth_le_of_wires_subset`) keeps circuit depth bounded while
`Line.length_dedup_ofFn_wires_le` bounds every gate's fan-in by `n + c.size`.

## Main definitions

* `Cslib.Circuits.Line.dedupWith`, `Cslib.Circuits.Circuit.dedupWith`: deduplicating the wires of a
  line or circuit while rebuilding each operation on its distinct wires.

## Main results

* `Cslib.Circuits.Line.depth_le_of_wires_subset`, `Cslib.Circuits.Line.length_dedup_ofFn_wires_le`:
  wire-subset depth monotonicity and the `n + g` distinct-wire bound.
* `Cslib.Circuits.Line.injective_wires_dedupWith`, `Cslib.Circuits.Line.forall_wires_dedupWith_iff`,
  `Cslib.Circuits.Line.exists_wires_dedupWith_iff`: injectivity and universal/existential wire
  quantification over deduplicated wires.
* `Cslib.Circuits.Line.sum_mul_dedupWith`: weighted linear combinations over any semiring aggregate
  cleanly over deduplicated wires.
* `Cslib.Circuits.Line.depth_dedupWith_le`, `Cslib.Circuits.Line.arity_dedupWith_le`,
  `Cslib.Circuits.Circuit.size_dedupWith`, `Cslib.Circuits.Circuit.eval_dedupWith`,
  `Cslib.Circuits.Circuit.depth_dedupWith_le`, `Cslib.Circuits.Circuit.arity_lines_dedupWith_le`,
  `Cslib.Circuits.Circuit.fanInAtMost_dedupWith`: generic size-preserving, depth-preserving fan-in
  reduction via wire deduplication.
-/

@[expose] public section

namespace Cslib.Circuits

universe v w u

variable {σ : Signature.{v}} {τ : Signature.{w}} {n g m : ℕ} {U : Type u}

/-- If every wire read by `line'` is also read by `line`, then `line'` is no deeper than `line`
under any wire-depth assignment. -/
theorem Line.depth_le_of_wires_subset {line : Line σ n g} {line' : Line τ n g}
    (depths : Wire n g → ℕ) (hw : ∀ a, ∃ b, line'.wires a = line.wires b) :
    line'.depth depths ≤ line.depth depths := by
  rw [← Line.depthWith_one, ← Line.depthWith_one, Line.depthWith_eq_sup, Line.depthWith_eq_sup]
  exact Nat.add_le_add_right (Finset.sup_le fun a _ =>
    let ⟨b, hb⟩ := hw a
    hb ▸ Finset.le_sup (f := fun b => depths (line.wires b)) (Finset.mem_univ b)) _

/-- A line reads at most `n + g` distinct wires. -/
theorem Line.length_dedup_ofFn_wires_le (line : Line σ n g) :
    (List.ofFn line.wires).dedup.length ≤ n + g :=
  (List.nodup_dedup _).length_le_card.trans_eq Wire.card

/-- The line over `τ` applying `op` to the deduplicated wire list `(List.ofFn line.wires).dedup`. -/
def Line.dedupWith (line : Line σ n g) (op : τ.Op)
    (hop : τ.Arity op = (List.ofFn line.wires).dedup.length) : Line τ n g :=
  ⟨op, fun i => (List.ofFn line.wires).dedup[i.val]'(hop ▸ i.isLt)⟩

/-- The operation of `line.dedupWith op hop` is `op`. -/
@[simp] theorem Line.dedupWith_op (line : Line σ n g) (op : τ.Op)
    (hop : τ.Arity op = (List.ofFn line.wires).dedup.length) :
    (line.dedupWith op hop).op = op :=
  rfl

/-- The `i`-th wire of `line.dedupWith op hop` is the `i`-th distinct wire of `line`. -/
@[simp] theorem Line.dedupWith_wires (line : Line σ n g) (op : τ.Op)
    (hop : τ.Arity op = (List.ofFn line.wires).dedup.length) (i : Fin (τ.Arity op)) :
    (line.dedupWith op hop).wires i = (List.ofFn line.wires).dedup[i.val]'(hop ▸ i.isLt) :=
  rfl

/-- A deduplicated line reads every wire at most once. -/
theorem Line.injective_wires_dedupWith (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length} :
    Function.Injective (line.dedupWith op hop).wires := fun i j h =>
  Fin.ext <| Fin.mk.inj <| (List.nodup_iff_injective_getElem.1 (List.nodup_dedup _))
    (a₁ := ⟨i.val, hop ▸ i.isLt⟩) (a₂ := ⟨j.val, hop ▸ j.isLt⟩) h

/-- A predicate holds on every wire of `line.dedupWith op hop` iff it holds on every wire of
`line`. -/
theorem Line.forall_wires_dedupWith_iff (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length} (P : Wire n g → Prop) :
    (∀ i, P ((line.dedupWith op hop).wires i)) ↔ ∀ a, P (line.wires a) := by
  change (∀ i : Fin (τ.Arity op), P ((List.ofFn line.wires).dedup[i.val]'(hop ▸ i.isLt))) ↔ _
  simp only [Fin.forall_iff, hop, ← List.forall_mem_iff_getElem, List.mem_dedup,
    List.forall_mem_ofFn_iff]

/-- A predicate holds on some wire of `line.dedupWith op hop` iff it holds on some wire of
`line`. -/
theorem Line.exists_wires_dedupWith_iff (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length} (P : Wire n g → Prop) :
    (∃ i, P ((line.dedupWith op hop).wires i)) ↔ ∃ a, P (line.wires a) := by
  rw [← not_forall_not, ← not_forall_not, line.forall_wires_dedupWith_iff (fun w => ¬P w)]

/-- Aggregating weights over repeated wires preserves any `R`-weighted linear combination of wire
values. -/
theorem Line.sum_mul_dedupWith {R : Type*} [Semiring R] (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length}
    (w : Fin (σ.Arity line.op) → R) (v : Wire n g → R) :
    ∑ i, (∑ a with line.wires a = (line.dedupWith op hop).wires i, w a) *
        v ((line.dedupWith op hop).wires i) =
      ∑ a, w a * v (line.wires a) := by
  rw [← Finset.sum_image (f := fun wire => (∑ a with line.wires a = wire, w a) * v wire)
    fun _ _ _ _ h => line.injective_wires_dedupWith h,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image (line.dedupWith op hop).wires)
      (g := line.wires) (fun a _ =>
        let ⟨i, hi⟩ := (line.exists_wires_dedupWith_iff (op := op) (hop := hop)
          (· = line.wires a)).2 ⟨a, rfl⟩
        Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)]
  exact Finset.sum_congr rfl fun wire _ => (Finset.sum_mul ..).trans <|
    Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

/-- Deduplicating a line's wires never increases its depth. -/
theorem Line.depth_dedupWith_le (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length} (depths : Wire n g → ℕ) :
    (line.dedupWith op hop).depth depths ≤ line.depth depths :=
  Line.depth_le_of_wires_subset depths fun i =>
    (line.exists_wires_dedupWith_iff (op := op) (hop := hop) (_ = ·)).1 ⟨i, rfl⟩

/-- A deduplicated line reads at most all `n + g` wires. -/
theorem Line.arity_dedupWith_le (line : Line σ n g) {op : τ.Op}
    {hop : τ.Arity op = (List.ofFn line.wires).dedup.length} :
    τ.Arity (line.dedupWith op hop).op ≤ n + g :=
  hop.trans_le line.length_dedup_ofFn_wires_le

/-- The circuit obtained by deduplicating every line's wires via `Line.dedupWith`. -/
def Circuit.dedupWith (op : ∀ {g : ℕ}, Line σ n g → τ.Op)
    (hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length)
    (c : Circuit σ n m) : Circuit τ n m :=
  c.mapLines fun line => line.dedupWith (op line) (hop line)

/-- Deduplicating every line keeps the size of a circuit. -/
@[simp] theorem Circuit.size_dedupWith {op : ∀ {g : ℕ}, Line σ n g → τ.Op}
    {hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length}
    (c : Circuit σ n m) : (c.dedupWith op hop).size = c.size :=
  rfl

/-- Deduplicating every line with meaning-preserving operations keeps the function computed. -/
theorem Circuit.eval_dedupWith {I : Interpretation σ U} {J : Interpretation τ U}
    {op : ∀ {g : ℕ}, Line σ n g → τ.Op}
    {hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length}
    (heval : ∀ {g : ℕ} (line : Line σ n g) (x : Fin n → U) (gates : Fin g → U),
      (line.dedupWith (op line) (hop line)).eval J x gates = line.eval I x gates)
    (c : Circuit σ n m) : (c.dedupWith op hop).eval J = c.eval I :=
  c.eval_mapLines heval

/-- Deduplicating every line never increases circuit depth. -/
theorem Circuit.depth_dedupWith_le {op : ∀ {g : ℕ}, Line σ n g → τ.Op}
    {hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length}
    (c : Circuit σ n m) : (c.dedupWith op hop).depth ≤ c.depth :=
  c.depth_mapLines_le fun line => line.depth_dedupWith_le

/-- Every gate of `c.dedupWith op hop` reads at most all `n + c.size` wires. -/
theorem Circuit.arity_lines_dedupWith_le {op : ∀ {g : ℕ}, Line σ n g → τ.Op}
    {hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length}
    (c : Circuit σ n m) (k : Fin c.size) :
    τ.Arity ((c.dedupWith op hop).program.lines k).op ≤ n + c.size :=
  Program.arity_lines_mapLines_le (B := id) monotone_id
    (fun line => line.arity_dedupWith_le) c.program k

/-- **Generic fan-in reduction**: every gate of `c.dedupWith op hop` has fan-in at most
`n + c.size`. -/
theorem Circuit.fanInAtMost_dedupWith {op : ∀ {g : ℕ}, Line σ n g → τ.Op}
    {hop : ∀ {g : ℕ} (line : Line σ n g),
      τ.Arity (op line) = (List.ofFn line.wires).dedup.length}
    (c : Circuit σ n m) : (c.dedupWith op hop).FanInAtMost (n + c.size) :=
  Program.fanInAtMost_iff.2 c.arity_lines_dedupWith_le

end Cslib.Circuits
