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
  | @insert i s hi hs ih =>
    rw [biUnion_insert, ncard_insert_of_notMem hi, mul_add, mul_one, add_comm]
    exact (ncard_union_le ..).trans (Nat.add_le_add (hh i (mem_insert ..))
      (ih (fun j hj => hh j (mem_insert_of_mem _ hj))))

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

/-- Every upgraded edge incurs at most `2` toll ports under `fee b d`. -/
private theorem fee_bound (b d : Fin B) (e : I × Upgrade V A) : (fee b d e).ncard ≤ 2 := by
  rcases e with ⟨i, label | ⟨_ | _, pos, a⟩⟩
  · exact (ncard_insert_le ..).trans (by simp)
  · simp [fee]
  · exact (ncard_insert_le ..).trans (by simp)

variable (tree : Forest I (Upgrade V A) (h + 2 * H))

/-- Toll ports attributed to node `i`, given by `fee b d` on the head edge of `tree.path i` (or `∅`
at a root). -/
private def charge (b d : Fin B) (i : I) := (tree.path i).head?.elim ∅ (fee b d)

/-- Each node `i` is charged at most `2` toll ports. -/
private theorem charge_bound (b d : Fin B) (i : I) : (tree.charge b d i).ncard ≤ 2 := by
  unfold charge
  cases (tree.path i).head? with
  | none => simp
  | some e => exact fee_bound b d e

/-- Total toll ports accumulated across all ancestors of `i` in `tree`. -/
private def tolls (b d : Fin B) (i : I) := ⋃ j ∈ tree.ancestors i, tree.charge b d j

/-- The fee of any edge along `tree.path i` is contained in `tree.tolls b d i`. -/
private theorem fee_subset (b d : Fin B) : ∀ i e, e ∈ tree.path i → fee b d e ⊆ tree.tolls b d i
    := by
  apply tree.induction_path
  · intro i he
    simp [he]
  · intro i j opt he ih e hm
    rw [he, List.mem_cons] at hm
    rcases hm with rfl | hm
    · intro x hx
      exact mem_iUnion₂.mpr ⟨i, mem_insert .., by simpa [charge, he] using hx⟩
    · intro x hx
      obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp (ih _ hm hx)
      refine mem_iUnion₂.mpr ⟨p, ?_, hx⟩
      rw [ancestors, he, past_cons]
      exact mem_insert_of_mem _ hp

/-- Every port in `tree.physical.prices B i` belongs to `tree.tolls b d i`, sits at an ancestor of
`i`, and has role in `roles b d`. -/
private theorem price_tolls (b d : Fin B) (i : I) {x : Port I B V}
    (hx : x ∈ tree.physical.prices B i) :
    x ∈ tree.tolls b d i ∧ x.1 ∈ tree.ancestors i ∧ Port.role x ∈ roles b d := by
  obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨⟨j, opt⟩, hm, hh⟩ := trace_mem he
  cases opt with
  | inr _ => cases hh
  | inl label =>
    have heq : (j, label) = e := Option.some.inj hh
    subst e
    refine ⟨tree.fee_subset b d i _ hm hx, ?_⟩
    have hj : j ∈ tree.ancestors i := Or.inr ⟨.inl label, hm⟩
    rcases hx with rfl | rfl <;> exact ⟨hj, mem_insert ..⟩

/-- Every strict compiled ancestor of a port `x` located at an ancestor of `i` with role in
`roles b d` lies in `tree.tolls b d i`. -/
private theorem bank_tolls (b d : Fin B) (i : I) {x : Port I B V}
    (hi : x.1 ∈ tree.ancestors i) (hr : Port.role x ∈ roles b d) :
    past ((tree.compiled B).path x) ⊆ tree.tolls b d i := by
  rintro y ⟨a, ha⟩
  rcases x with ⟨xi, xr, xp⟩
  obtain ⟨⟨j, opt⟩, hm, hh⟩ :=
    trace_mem (tree.trace_past H (changeBank xr) i xi hi ha)
  obtain ⟨hj, hr', rfl⟩ := changeBank_parent hh
  apply tree.fee_subset b d i _ hm
  obtain ⟨p, role, pos⟩ := y
  dsimp [Port.role, Port.pos] at hj hr'
  subst p
  subst role
  simp only [Port.role, roles, mem_insert_iff, mem_singleton_iff] at hr
  rcases hr with he | he | he <;> simp [he, fee, Port.pos]

section

variable {I A : Type} [Fintype I] [Nonempty A] (tree : Forest I (Upgrade V A) (h + 2 * H))

/-- The compiled closure of any `(b, d, i, k)`-footprint set `s` is covered by at most `k` direct
ports together with `tree.tolls b d i`. -/
-- mono-type: Program bundles Coord in Type
private theorem compile_support (b d : Fin B) (i : I) {s : Set (Port I B V)} {k : ℕ}
    (hf : tree.physical.Footprint b d i k s) :
    ∃ direct : Set (Port I B V), direct.ncard ≤ k ∧
      (tree.compiled B).program.closure s ⊆ direct ∪ tree.tolls b d i := by
  obtain ⟨direct, hk, hr, hs⟩ := hf
  refine ⟨direct, hk, fun y hy => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp hy
  have he : x ∈ direct ∪ tree.tolls b d i ∧ x.1 ∈ tree.ancestors i ∧ x.2.1 ∈ roles b d := by
    rcases hs hx with hm | hm
    · obtain ⟨hi, hb⟩ := hr x hm
      exact ⟨Or.inl hm, hi.symm ▸ mem_insert i _, hb⟩
    · obtain ⟨ht, hi, hb⟩ := tree.price_tolls b d i hm
      exact ⟨Or.inr ht, hi, hb⟩
  rcases hy with rfl | hy
  · exact he.1
  · exact Or.inr (tree.bank_tolls b d i he.2.1 he.2.2 hy)

/-- The compiled ancestor closure of a `k`-footprint port set has cardinality at most
`k + 2 * (h + 2 * H + 1)`. -/
-- mono-type: Program bundles Coord in Type
theorem compile_span (b d : Fin B) (i : I) {s : Set (Port I B V)} {k : ℕ}
    (hf : tree.physical.Footprint b d i k s) :
    ((tree.compiled B).program.closure s).ncard ≤ k + 2 * (h + 2 * H + 1) := by
  obtain ⟨direct, hk, hs⟩ := tree.compile_support b d i hf
  exact (ncard_le_ncard hs).trans ((ncard_union_le ..).trans (Nat.add_le_add hk
    ((union_bound _ _ 2 (fun j _ => tree.charge_bound b d j)).trans
      (Nat.mul_le_mul_left _ (tree.ancestors_bound i)))))

/-- For a family of `3`-footprint port sets `f i` indexed by `i ∈ s`, the compiled closure of their
union has cardinality at most `5 * (tree.program.closure s).ncard`. -/
-- mono-type: Program bundles Coord in Type
theorem compile_union [Nonempty (Upgrade V A)] (b : Fin B) (s : Set I)
    (f : I → Set (Port I B V)) (hf : ∀ i ∈ s, tree.physical.Footprint b b i 3 (f i)) :
    ((tree.compiled B).program.closure (⋃ i ∈ s, f i)).ncard ≤ 5 *
      (tree.program.closure s).ncard := by
  classical
  have hh : ∀ i, ∃ direct : Set (Port I B V), direct.ncard ≤ 3 ∧
      (i ∈ s → (tree.compiled B).program.closure (f i) ⊆ direct ∪ tree.tolls b b i) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨d, hk, hsub⟩ := tree.compile_support b b i (hf i hi)
      exact ⟨d, hk, fun _ => hsub⟩
    · exact ⟨∅, by simp, fun h => (hi h).elim⟩
  choose direct hk hsub using hh
  let covered := tree.program.closure s
  have ht : (tree.compiled B).program.closure (⋃ i ∈ s, f i) ⊆
      ⋃ i ∈ covered, direct i ∪ tree.charge b b i := by
    intro y hy
    obtain ⟨x, hx, ha⟩ := mem_iUnion₂.mp hy
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    rcases hsub i hi (mem_iUnion₂.mpr ⟨x, hx, ha⟩) with hd | hc
    · exact mem_iUnion₂.mpr ⟨i, tree.program.subset_closure s hi, Or.inl hd⟩
    · obtain ⟨j, hj, hc⟩ := mem_iUnion₂.mp hc
      exact mem_iUnion₂.mpr ⟨j, mem_iUnion₂.mpr ⟨i, hi, hj⟩, Or.inr hc⟩
  exact (ncard_le_ncard ht).trans (union_bound _ _ 5 (fun i _ =>
    (ncard_union_le ..).trans (Nat.add_le_add (hk i) (tree.charge_bound b b i))))

end

end Cslib.Polyhedra.Hirsch.Forest
