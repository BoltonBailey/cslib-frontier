/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Compiler

/-!
# Compiled-forest footprints and ancestor-closure span bounds

Defines the port-support `Cslib.Polyhedra.Hirsch.Forest.Footprint` predicate relative to a physical
forest in [OpenAI2026Hirsch] and bounds the ancestor-closure size of port sets inside
`tree.compiled B`. Each ancestor step in `tree` incurs at most `2` toll ports, yielding both the
per-row compiled span bound `Forest.compile_span` (`≤ k + 2 * (h + 2 * H + 1)`) and the union span
bound `Forest.compile_union` (`≤ 5 * (tree.program.closure s).ncard` for `3`-footprint families).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Forest.keys`, `Cslib.Polyhedra.Hirsch.Forest.prices`: the two common
  signed ports associated with a physical path step and their union along `phys.path i`.
* `Cslib.Polyhedra.Hirsch.Forest.roles`, `Cslib.Polyhedra.Hirsch.Forest.Footprint`: the allowed
  role triple `{none, some b, some d}` and the footprint bound decomposing a port set `s` into at
  most `k` direct ports at node `i` plus `phys.prices B i`.

## Main results

* `Cslib.Polyhedra.Hirsch.Forest.union_bound`: finite indexed union bound
  `(⋃ i ∈ s, f i).ncard ≤ k * s.ncard`.
* `Cslib.Polyhedra.Hirsch.Forest.compile_span`: a `k`-footprint set has compiled ancestor closure
  of cardinality at most `k + 2 * (h + 2 * H + 1)`.
* `Cslib.Polyhedra.Hirsch.Forest.compile_union`: for a family of `3`-footprint sets indexed by `s`,
  the compiled closure of `⋃ i ∈ s, f i` has cardinality at most
  `5 * (tree.program.closure s).ncard`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Footprint` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Forest

variable {I A J : Type*} {B V h H : ℕ}

/-- Finite union cardinality bound: if `(f i).ncard ≤ k` for every `i ∈ s`, then
`(⋃ i ∈ s, f i).ncard ≤ k * s.ncard`. -/
theorem union_bound [Finite I] (s : Set I) (f : I → Set J) (k : ℕ)
    (hh : ∀ i ∈ s, (f i).ncard ≤ k) : (⋃ i ∈ s, f i).ncard ≤ k * s.ncard := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert i s hi _ ih =>
    rw [biUnion_insert, ncard_insert_of_notMem hi, mul_add_one, add_comm]
    exact (ncard_union_le ..).trans (Nat.add_le_add (hh i (mem_insert ..))
      (ih fun _ hj => hh _ (mem_insert_of_mem _ hj)))

/-- The two common-role ports (`false` and `true` signs) at `(entry.1, entry.2)`. -/
def keys (B : ℕ) (entry : I × Fin V) : Set (Port I B V) :=
  {(entry.1, none, false, entry.2), (entry.1, none, true, entry.2)}

/-- Union of `keys B e` over all physical steps `e` appearing on `phys.path i`. -/
def prices (phys : Forest I (Fin V) h) (B : ℕ) (i : I) : Set (Port I B V) :=
  ⋃ e ∈ {e | e ∈ phys.path i}, keys B e

/-- The three port roles `{none, some b, some d}` permitted for direct ports in a footprint. -/
def roles (b d : Fin B) : Set (Option (Fin B)) := {none, some b, some d}

/-- Port set `s` has `(b, d, i, k)`-footprint in `phys` if it is contained in `direct ∪ prices B i`
for some set `direct` of at most `k` ports at node `i` with roles in `roles b d`. -/
def Footprint (phys : Forest I (Fin V) h) (b d : Fin B) (i : I) (k : ℕ)
    (s : Set (Port I B V)) : Prop :=
  ∃ direct : Set (Port I B V), direct.ncard ≤ k ∧
    (∀ x ∈ direct, x.1 = i ∧ Port.role x ∈ roles b d) ∧ s ⊆ direct ∪ phys.prices B i

/-- Toll ports charged to a single upgraded forest edge for role pair `(b, d)`. -/
private def fee (b d : Fin B) : I × Upgrade V A → Set (Port I B V)
  | (i,.inl label) => keys B (i, label)
  | (i,.inr (false, pos, _)) => {(i, none, pos)}
  | (i,.inr (true, pos, _)) => {(i, some b, pos), (i, some d, pos)}

variable (tree : Forest I (Upgrade V A) (h + 2 * H))

/-- Toll ports attributed to node `i`, given by `fee b d` on the head edge of `tree.path i` (or `∅`
at a root). -/
private def charge (b d : Fin B) (i : I) := (tree.path i).head?.elim ∅ (fee b d)

/-- Each node `i` is charged at most `2` toll ports. -/
private theorem charge_bound (b d : Fin B) (i : I) : (tree.charge b d i).ncard ≤ 2 := by
  unfold charge
  rcases (tree.path i).head? with _ | ⟨_, _ | ⟨_ | _, _, _⟩⟩ <;>
    simp only [Option.elim_none, Option.elim_some, fee, keys] <;>
    first | simp | exact (ncard_insert_le ..).trans (by simp)

/-- Total toll ports accumulated across all ancestors of `i` in `tree`. -/
private def tolls (b d : Fin B) (i : I) := ⋃ j ∈ tree.ancestors i, tree.charge b d j

/-- The fee of any edge along `tree.path i` is contained in `tree.tolls b d i`. -/
private theorem fee_subset (b d : Fin B) : ∀ i e, e ∈ tree.path i → fee b d e ⊆ tree.tolls b d i :=
  tree.induction_path _ (fun _ he _ hm => by simp [he] at hm) fun i _ _ he ih _ hm => by
    rcases List.mem_cons.mp (he ▸ hm) with rfl | hm
    · simpa [charge, he, tolls] using
        subset_biUnion_of_mem (u := tree.charge b d) (show i ∈ tree.ancestors i from mem_insert ..)
    · exact (ih _ hm).trans
        (biUnion_subset_biUnion_left (by simp [ancestors, he, past_cons, subset_insert]))

section

variable {I A : Type} [Fintype I] [Nonempty A] (tree : Forest I (Upgrade V A) (h + 2 * H))

/-- The compiled closure of any `(b, d, i, k)`-footprint set `s` is covered by at most `k` direct
ports together with `tree.tolls b d i`. -/
-- mono-type: Program bundles Coord in Type
private theorem compile_support (b d : Fin B) (i : I) {s : Set (Port I B V)} {k : ℕ}
    (hf : tree.physical.Footprint b d i k s) :
    ∃ direct : Set (Port I B V), direct.ncard ≤ k ∧
      (tree.compiled B).program.closure s ⊆ direct ∪ tree.tolls b d i :=
  hf.imp fun direct ⟨hk, hr, hs⟩ => ⟨hk, fun ⟨p, role, pos⟩ hy => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp hy
    have he : x ∈ direct ∪ tree.tolls b d i ∧ x.1 ∈ tree.ancestors i ∧ x.2.1 ∈ roles b d :=
      (hs hx).elim (fun hm => ⟨.inl hm, (hr x hm).1.symm ▸ mem_insert i _, (hr x hm).2⟩)
        fun hm => by
          obtain ⟨_, he, hx⟩ := mem_iUnion₂.mp hm
          obtain ⟨⟨j, label | _⟩, hm', hh⟩ := trace_mem he
          · obtain rfl := Option.some.inj hh
            exact ⟨.inr (tree.fee_subset b d i _ hm' hx),
              by rcases hx with rfl | rfl <;> exact ⟨.inr ⟨.inl label, hm'⟩, mem_insert ..⟩⟩
          · cases hh
    rcases hy with rfl | ⟨a, ha⟩
    · exact he.1
    · obtain ⟨⟨j, opt⟩, hm, hh⟩ := trace_mem (tree.trace_past H (changeBank x.2.1) i x.1 he.2.1 ha)
      obtain ⟨rfl, rfl, rfl⟩ := changeBank_parent hh
      rcases (by simpa [roles] using he.2.2 : x.2.1 = none ∨ x.2.1 = some b ∨ x.2.1 = some d) with
        h | h | h <;> exact .inr (tree.fee_subset b d i _ hm (by simp [h, fee, Port.pos]))⟩

/-- The compiled ancestor closure of a `k`-footprint port set has cardinality at most
`k + 2 * (h + 2 * H + 1)`. -/
-- mono-type: Program bundles Coord in Type
theorem compile_span (b d : Fin B) (i : I) {s : Set (Port I B V)} {k : ℕ}
    (hf : tree.physical.Footprint b d i k s) :
    ((tree.compiled B).program.closure s).ncard ≤ k + 2 * (h + 2 * H + 1) :=
  (tree.compile_support b d i hf).elim fun _ ⟨hk, hs⟩ =>
    (ncard_le_ncard hs).trans ((ncard_union_le ..).trans (Nat.add_le_add hk
      ((union_bound _ _ 2 fun j _ => tree.charge_bound b d j).trans
        (Nat.mul_le_mul_left _ (tree.ancestors_bound i)))))

/-- For a family of `3`-footprint port sets `f i` indexed by `i ∈ s`, the compiled closure of their
union has cardinality at most `5 * (tree.program.closure s).ncard`. -/
-- mono-type: Program bundles Coord in Type
theorem compile_union [Nonempty (Upgrade V A)] (b : Fin B) (s : Set I)
    (f : I → Set (Port I B V)) (hf : ∀ i ∈ s, tree.physical.Footprint b b i 3 (f i)) :
    ((tree.compiled B).program.closure (⋃ i ∈ s, f i)).ncard ≤ 5 *
      (tree.program.closure s).ncard := by
  classical
  choose direct hk hsub using (fun i =>
    if hi : i ∈ s then (tree.compile_support b b i (hf i hi)).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    else ⟨∅, by simp, fun h => (hi h).elim⟩ :
      ∀ i, ∃ direct : Set (Port I B V), direct.ncard ≤ 3 ∧
        (i ∈ s → (tree.compiled B).program.closure (f i) ⊆ direct ∪ tree.tolls b b i))
  exact (ncard_le_ncard fun y hy => (mem_iUnion₂.mp hy).elim fun x ⟨hx, ha⟩ =>
    (mem_iUnion₂.mp hx).elim fun i ⟨hi, hx⟩ => (hsub i hi (mem_iUnion₂.mpr ⟨x, hx, ha⟩)).elim
      (fun hd => mem_iUnion₂.mpr ⟨i, tree.program.subset_closure s hi, Or.inl hd⟩)
      fun hc => (mem_iUnion₂.mp hc).elim fun j ⟨hj, hc⟩ =>
        mem_iUnion₂.mpr ⟨j, mem_iUnion₂.mpr ⟨i, hi, hj⟩, Or.inr hc⟩).trans
    (union_bound _ _ 5 fun i _ =>
      (ncard_union_le ..).trans (Nat.add_le_add (hk i) (tree.charge_bound b b i)))

end

end Cslib.Polyhedra.Hirsch.Forest
