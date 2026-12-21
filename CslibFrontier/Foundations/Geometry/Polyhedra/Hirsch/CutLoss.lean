/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.CutLinks

/-!
# Cut-family mass bounds, plateau minimalization, and non-minimality loss

Proves subadditivity of pin mass over covers and unions (`Pins.mass_cover`, `Pins.mass_union`) and
the plateau lemma (`Trial.plateau`) extracting a minimal cover at an earlier stage of a tower of
trials. Defines the family of passing cuts `Gates.cuts` and the summary bound predicate
`Gates.Bounds`, establishes `Gates.bounds` from `CutMass` and `CutLinks`, and derives single-key
mass bounds (`Bounds.key`) and the loss bound on cuts that fail to remain minimal at stage `K + 1`
(`Bounds.loss`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Possible`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.cuts`: realizability of a pin set inside `gate.pass x`
  and the finset of realizable `short`-minimal `long`-covers of size `≤ K`.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Bounds`: total-mass (`≤ M`), realizability, and
  strict-superset link-mass (`≤ A * pins.weight s`) summary bounds for a cut family.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Pins.mass_cover`,
  `Cslib.Polyhedra.Hirsch.Layer.Pins.mass_union`: covering and binary-union subadditivity for
  `Pins.mass`.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.plateau`: any cover `s` of `paths (k + 1)` of size `≤ k`
  contains a subset `t ⊆ s` covering `paths (j + 1)` that is `paths j`-minimal for some `j ≤ k`.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.mem_cuts`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.bounds`: membership characterization of `gate.cuts` and
  derivation of `Gates.Bounds` from probability cap `U` and site-local resampling.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Bounds.key`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Bounds.loss`: single-key pin-mass bound
  `(1 + A) * pins.rate` and non-minimality loss bound `(K + 1) * A * M`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.CutLoss` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

variable {Ω I J : Type*} [Fintype Ω] {p : Law Ω} (pins : Pins p I)

namespace Pins

open Classical in
/-- Covering subadditivity: if every set in `src` belongs to `sets j` for some `j ∈ indices`, then
`pins.mass src ≤ ∑ j ∈ indices, pins.mass (sets j)`. -/
theorem mass_cover (src : Finset (Finset I)) (indices : Finset J) (sets : J → Finset (Finset I))
    (covered : ∀ s ∈ src, ∃ j ∈ indices, s ∈ sets j) :
    pins.mass src ≤ ∑ j ∈ indices, pins.mass (sets j) :=
  (pins.mass_mono fun s hs => Finset.mem_biUnion.mpr (covered s hs)).trans <|
    indices.induction_on (by simp [Pins.mass]) fun j s hj ih => by
      rw [Finset.biUnion_insert, Finset.sum_insert hj]
      exact ((le_add_of_nonneg_right (pins.mass_nonneg _)).trans_eq
        (Finset.sum_union_inter (f := pins.weight))).trans (add_le_add le_rfl ih)

open Classical in
/-- Binary union subadditivity for `Pins.mass`. -/
theorem mass_union (a b : Finset (Finset I)) : pins.mass (a ∪ b) ≤ pins.mass a + pins.mass b :=
  (le_add_of_nonneg_right (pins.mass_nonneg _)).trans_eq (Finset.sum_union_inter (f := pins.weight))

end Pins

namespace Trial

open Classical in
/-- Plateau lemma: any cover `s` of `paths (k + 1)` with `s.card ≤ k` contains a subset `t ⊆ s`
and index `j ≤ k` such that `t` covers `paths (j + 1)` and is minimal for `paths j`. -/
theorem plateau (paths : ℕ → Trial I) {s : Finset I} {k : ℕ} (hk : s.card ≤ k)
    (hc : (paths (k + 1)).Covers s) :
    ∃ j ≤ k, ∃ t ⊆ s, (paths (j + 1)).Covers t ∧ (paths j).Minimal t := by
  induction k generalizing s with
  | zero => exact ⟨0, le_rfl, s, Finset.Subset.rfl, hc,
      fun _ hu => absurd (Finset.card_lt_card hu) (by omega)⟩
  | succ k ih =>
    if hm : (paths (k + 1)).Minimal s then exact ⟨k + 1, le_rfl, s, Finset.Subset.rfl, hc, hm⟩
    else
      obtain ⟨u, hu, huc⟩ : ∃ u ⊂ s, (paths (k + 1)).Covers u := by simpa [Minimal] using hm
      exact (ih (Nat.lt_succ_iff.mp ((Finset.card_lt_card hu).trans_le hk)) huc).imp fun _
        ⟨hj, t, ht, hc, hm⟩ => ⟨hj.trans (Nat.le_succ k), t, ht.trans hu.subset, hc, hm⟩

variable {pins} {Z : Type*} {place : I → Z} {K e d : ℕ} {gamma alpha : ℝ}

namespace Gates

variable (gate : Gates pins place K gamma alpha)

open Classical in
/-- Pin set `s` is realizable under `gate` if `s ⊆ gate.pass x` for some outcome `x`. -/
def Possible (s : Finset I) := ∃ x, s ⊆ gate.pass x

open Classical in
/-- Finset of all realizable pin sets of size `≤ K` that cover `long` and are minimal for
`short`. -/
def cuts [Fintype I] (short long : Trial I) :=
  Finset.univ.filter fun s : Finset I => s.card ≤ K ∧ long.Covers s ∧ short.Minimal s ∧
    gate.Possible s

open Classical in
/-- Membership characterization for `gate.cuts short long`. -/
@[simp] theorem mem_cuts [Fintype I] {short long : Trial I} {s : Finset I} :
    s ∈ gate.cuts short long ↔ s.card ≤ K ∧ long.Covers s ∧ short.Minimal s ∧ gate.Possible s := by
  simp [cuts]

open Classical in
/-- Summary bounds for a cut family `family`: total pin mass at most `M`, all members realizable of
size `≤ K`, and strict-superset link mass above any `s` at most `A * pins.weight s`. -/
structure Bounds (family : Finset (Finset I)) (M A : ℝ) : Prop where
  /-- Total pin mass of `family` is at most `M`. -/
  mass : pins.mass family ≤ M
  /-- Every member of `family` has size `≤ K` and is realizable under `gate`. -/
  possible : ∀ s ∈ family, s.card ≤ K ∧ gate.Possible s
  /-- For every pin set `s`, the strict supersets of `s` in `family` have pin mass at most
  `A * pins.weight s`. -/
  link : ∀ s, pins.mass (family.filter (s ⊂ ·)) ≤ A * pins.weight s

variable {gate} {M A : ℝ} {family : Finset (Finset I)}

open Classical in
/-- Derives `gate.Bounds (gate.cuts tests.short tests.long) M A` from a cover probability cap `U`
and site-local resampling couplings. -/
theorem bounds [Fintype I] {tests : Tests place e d} (hs : gate.Serves tests)
    (hg : 0 < gamma) (ha : 0 ≤ alpha) (change : ∀ z, Nonempty (gate.Resample z))
    {U : ℝ} (cap : p.prob (fun x => tests.long.Covers (gate.pass x)) ≤ U)
    (hM : (Tests.capacity K e d : ℝ) * U ≤ gamma * M)
    (hA : (Tests.capacity K e d : ℝ) * (alpha + (K * e + d + 1) * pins.rate) ≤ gamma * A) :
    gate.Bounds (gate.cuts tests.short tests.long) M A := by
  have hl : gate.ListAt tests (gate.cuts tests.short tests.long) := fun _ hs =>
    have ⟨h1, h2, h3, h4⟩ := gate.mem_cuts.mp hs
    ⟨⟨h1, h2, h3⟩, h4⟩
  exact ⟨le_of_mul_le_mul_left ((hl.bound hs _ fun t ht _ hx => (hl t ht).1.2.1.mono hx).trans
      ((mul_le_mul_of_nonneg_left cap (by positivity)).trans hM)) hg,
    fun s hh => ⟨(hl s hh).1.1, (hl s hh).2⟩,
    fun s => le_of_mul_le_mul_left (((hl.sub (Finset.filter_subset ..)).link hs s change ha
      fun _ hh => (Finset.mem_filter.mp hh).2).trans
      ((mul_le_mul_of_nonneg_right hA (pins.positive s).le).trans_eq (mul_assoc ..))) hg⟩

open Classical in
/-- Under `gate.Bounds family M A`, the subfamily of cuts containing a single key `g` has pin mass
at most `(1 + A) * pins.rate`. -/
theorem Bounds.key (hb : gate.Bounds family M A) (g : I) :
    pins.mass (family.filter (g ∈ ·)) ≤ (1 + A) * pins.rate := by
  have hsub : family.filter (g ∈ ·) ⊆ {{g}} ∪ family.filter ({g} ⊂ ·) := fun t ht => by
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton,
      Finset.ssubset_iff_subset_ne, Finset.singleton_subset_iff] at ht ⊢
    exact (Classical.em (t = {g})).imp_right fun hne => ⟨ht.1, ht.2, Ne.symm hne⟩
  have hle := (pins.mass_mono hsub).trans
    ((pins.mass_union ..).trans (add_le_add le_rfl (hb.link {g})))
  simp only [Pins.mass, Finset.sum_singleton, Pins.weight, Finset.card_singleton, pow_one] at hle ⊢
  linarith

open Classical in
/-- Non-minimality loss bound: if each stage `j ≤ K` of `paths` has cut mass at most `M`, then the
subfamily of `family` failing minimality for `paths (K + 1)` has pin mass at most
`(K + 1) * A * M`. -/
theorem Bounds.loss [Fintype I] (hb : gate.Bounds family M A) (ha : 0 ≤ A) (paths : ℕ → Trial I)
    (bound : ∀ j ≤ K, pins.mass (gate.cuts (paths j) (paths (j + 1))) ≤ M) :
    pins.mass (family.filter fun s => ¬(paths (K + 1)).Minimal s) ≤ (K + 1) * A * M := by
  let cuts j := gate.cuts (paths j) (paths (j + 1))
  refine (pins.mass_cover _ ((Finset.range (K + 1)).sigma cuts) (fun p => family.filter (p.2 ⊂ ·))
    fun s hs => ?_).trans ((Finset.sum_sigma ..).trans_le ((Finset.sum_le_sum fun j hj =>
      ((Finset.sum_le_sum fun t _ => hb.link t).trans_eq (Finset.mul_sum ..).symm).trans
        (mul_le_mul_of_nonneg_left (bound j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) ha)
      ).trans_eq (by simp [mul_assoc])))
  obtain ⟨hs, hm⟩ := Finset.mem_filter.mp hs
  obtain ⟨hk, x, hx⟩ := hb.possible _ hs
  obtain ⟨u, hu, hc⟩ : ∃ u ⊂ s, (paths (K + 1)).Covers u := by simpa [Minimal] using hm
  obtain ⟨j, hj, t, ht, hc, hm⟩ := plateau paths ((Finset.card_le_card hu.subset).trans hk) hc
  have hts : t ⊂ s := lt_of_le_of_lt ht hu
  exact ⟨⟨j, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
    gate.mem_cuts.mpr ⟨(Finset.card_le_card hts.subset).trans hk, hc, hm, x, hts.subset.trans hx⟩⟩,
    Finset.mem_filter.mpr ⟨hs, hts⟩⟩

end Gates
end Trial
end Cslib.Polyhedra.Hirsch.Layer
