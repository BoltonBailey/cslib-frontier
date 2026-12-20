/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntersectionParity
public import Mathlib.GroupTheory.Perm.List

/-!
# Linear ranks and literal directed rotation intervals

Cutting a finite vertex cycle at any one of its darts gives first-hit ranks. These ranks
retain the direction of the supplied rotation, without a geometric realization or any
restriction on the graph's loops or components.

* `Cslib.Complexity.Graph.RotationSystem.exists_consecutive_class_of_no_alternates` finds a
  class that forms a consecutive interval when distinct classes do not alternate.
* `Cslib.Complexity.Graph.RotationSystem.rotationDistance_le_iff_portRank_between` turns an
  inclusive interval of linear ranks into an interval of first-hit distances.

These support the cut-vertex argument in Claim A of [FulekKynclPalvolgyi2017], §3,
tracked in [issue #3091](https://github.com/cslib-community/cslib-frontier/issues/3091).
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

variable {G : Graph} (r : RotationSystem G)

private theorem pow_apply_eq_of_semiconj {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (h : Function.Semiconj e r.rotate s.rotate) (a : Dart G) (n : ℕ) :
    (s.rotate ^ n) (e a) = e ((r.rotate ^ n) a) := by
  simpa only [Equiv.Perm.iterate_eq_pow] using (h.iterate_right n a).symm

/-- An injective map that commutes with the successors preserves first-hit distance. -/
private theorem rotationDistance_eq_of_semiconj {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (h : Function.Semiconj e r.rotate s.rotate) (a b : Dart G) :
    s.rotationDistance (e a) (e b) = r.rotationDistance a b := by
  classical
  have hpow := r.pow_apply_eq_of_semiconj s e h a
  have hcycle : s.rotate.SameCycle (e a) (e b) ↔ r.rotate.SameCycle a b :=
    ⟨fun hs => by
      obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
      exact ⟨(n : ℤ), by simpa only [zpow_natCast] using e.injective (hpow n ▸ hn)⟩,
      fun hr => hr.map_of_semiconj h⟩
  by_cases hab : r.rotate.SameCycle a b
  · have hv := (r.sameCycle_iff a b).mp hab
    exact s.rotationDistance_eq _ _ ((s.sameCycle_iff _ _).mp (hcycle.mpr hab)) _
      (by rw [hpow, r.pow_rotationDistance a b hv])
      fun n hn heq => r.pow_ne_of_lt_rotationDistance a b hv hn (e.injective (hpow n ▸ heq))
  · simp only [rotationDistance, hab, hcycle, ↓reduceDIte]

/-- An injective map that commutes with the successors preserves membership in each
literal directed rotation interval. -/
theorem mem_rotationInterval_iff_of_semiconj {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (h : Function.Semiconj e r.rotate s.rotate) (a b c : Dart G) :
    e b ∈ s.rotationInterval (e a) (e c) ↔ b ∈ r.rotationInterval a c := by
  classical
  simp only [rotationInterval, r.rotationDistance_eq_of_semiconj s e h, Finset.mem_image,
    r.pow_apply_eq_of_semiconj s e h, e.injective.eq_iff]

/-- First-hit distance is bounded by any successful forward iterate. -/
theorem rotationDistance_le {a b : Dart G} (hab : a.vertex = b.vertex) {n : ℕ}
    (hn : (r.rotate ^ n) a = b) : r.rotationDistance a b ≤ n := by
  classical
  rw [rotationDistance, dite_eq_left ((r.sameCycle_iff a b).mpr hab)]
  exact Nat.find_min' _ hn

private theorem period_pos (a : Dart G) : 0 < Function.minimalPeriod r.rotate a :=
  Function.minimalPeriod_pos_of_mem_periodicPts (r.rotate.injective.mem_periodicPts a)

/-- First-hit ranks fit in one complete vertex cycle, including singleton cycles. -/
theorem rotationDistance_lt_period {a b : Dart G} (hab : a.vertex = b.vertex) :
    r.rotationDistance a b < Function.minimalPeriod r.rotate a := by
  refine (r.rotationDistance_le hab ?_).trans_lt
    (Nat.mod_lt (r.rotationDistance a b) (r.period_pos a))
  simpa only [← r.rotate.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq] using
    r.pow_rotationDistance a b hab

/-- First-hit ranks from a common origin distinguish darts on that vertex cycle. -/
theorem rotationDistance_eq_iff_eq (o a b : Dart G) (hoa : o.vertex = a.vertex)
    (hob : o.vertex = b.vertex) :
    r.rotationDistance o a = r.rotationDistance o b ↔ a = b :=
  ⟨fun h => (r.pow_rotationDistance o a hoa).symm.trans (h ▸ r.pow_rotationDistance o b hob),
    congrArg _⟩

/-- The rank of a forward iterate is its exponent reduced modulo the vertex period. -/
theorem rotationDistance_pow (o : Dart G) (k : ℕ) :
    r.rotationDistance o ((r.rotate ^ k) o) = k % Function.minimalPeriod r.rotate o := by
  refine r.rotationDistance_eq _ _
    ((r.sameCycle_iff _ _).mp (Equiv.Perm.sameCycle_pow_right.mpr .rfl)) _
    (by simp only [← r.rotate.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq])
    fun j hj heq => ?_
  have hlt := Nat.mod_lt k (r.period_pos o)
  rw [← r.rotate.iterate_eq_pow, ← r.rotate.iterate_eq_pow,
    ← Function.iterate_mod_minimalPeriod_eq (f := r.rotate) (x := o) (n := k)] at heq
  exact hj.ne ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (hj.trans hlt) hlt).mp heq)

/-- Forward rotation adds to a rank modulo the same vertex period. -/
theorem rotationDistance_pow_from (o a : Dart G) (hoa : o.vertex = a.vertex) (k : ℕ) :
    r.rotationDistance o ((r.rotate ^ k) a) =
      (r.rotationDistance o a + k) % Function.minimalPeriod r.rotate o := by
  rw [← r.rotationDistance_pow o (r.rotationDistance o a + k), Nat.add_comm _ k, pow_add,
    Equiv.Perm.mul_apply, r.pow_rotationDistance o a hoa]

private theorem period_eq (o a : Dart G) (hoa : o.vertex = a.vertex) :
    Function.minimalPeriod r.rotate a = Function.minimalPeriod r.rotate o := by
  simpa only [r.rotate.iterate_eq_pow, r.pow_rotationDistance o a hoa] using
    Function.minimalPeriod_apply_iterate (r.rotate.injective.mem_periodicPts o)
      (r.rotationDistance o a)

/-- The directed distance is the difference of the two ranks, with one period
added when the walk passes through the origin. -/
theorem rotationDistance_eq_rank_diff {o a b : Dart G}
    (hoa : o.vertex = a.vertex) (hob : o.vertex = b.vertex) :
    r.rotationDistance a b = if r.rotationDistance o a ≤ r.rotationDistance o b then
      r.rotationDistance o b - r.rotationDistance o a
    else r.rotationDistance o b + Function.minimalPeriod r.rotate o - r.rotationDistance o a := by
  have hab := hoa.symm.trans hob
  have ha := r.rotationDistance_lt_period hoa
  have hb := r.rotationDistance_lt_period hob
  have hp : r.rotationDistance a b < Function.minimalPeriod r.rotate o :=
    r.period_eq o a hoa ▸ r.rotationDistance_lt_period hab
  have h := r.rotationDistance_pow_from o a hoa (r.rotationDistance a b)
  rw [r.pow_rotationDistance a b hab] at h
  by_cases hlt : r.rotationDistance o a + r.rotationDistance a b < Function.minimalPeriod r.rotate o
  · rw [Nat.mod_eq_of_lt hlt] at h
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    split_ifs <;> omega

/-- If two darts occur in order from a common origin, the distance between
them is the difference of their first-hit ranks. -/
theorem rotationDistance_eq_sub_of_le {o a b : Dart G}
    (hoa : o.vertex = a.vertex) (hob : o.vertex = b.vertex)
    (hle : r.rotationDistance o a ≤ r.rotationDistance o b) :
    r.rotationDistance a b = r.rotationDistance o b - r.rotationDistance o a := by
  rw [r.rotationDistance_eq_rank_diff hoa hob, ite_eq_left hle]

/-- A strict interval based at its rank origin compares the two terminal ranks. -/
theorem mem_rotationInterval_iff_lt_distance (a b c : Dart G)
    (hab : a.vertex = b.vertex) (hac : a.vertex = c.vertex)
    (hneab : a ≠ b) (hnebc : b ≠ c) (hneac : a ≠ c) :
    b ∈ r.rotationInterval a c ↔ r.rotationDistance a b < r.rotationDistance a c := by
  classical
  simp only [rotationInterval, Finset.mem_image, Finset.mem_range]
  have hpos {d : Dart G} (had : a.vertex = d.vertex) (hne : a ≠ d) :
      0 < r.rotationDistance a d :=
    Nat.pos_of_ne_zero fun hzero =>
      hne.symm (by simpa [hzero] using (r.pow_rotationDistance a d had).symm)
  constructor
  · rintro ⟨k, hk, heq⟩
    have := r.rotationDistance_le hab heq
    have := hpos hac hneac
    have : k + 1 ≠ r.rotationDistance a c := fun h =>
      hnebc (heq.symm.trans (h ▸ r.pow_rotationDistance a c hac))
    omega
  · intro hlt
    have := hpos hab hneab
    exact ⟨r.rotationDistance a b - 1, by omega, by
      rw [Nat.sub_add_cancel this, r.pow_rotationDistance a b hab]⟩

/-- The actual directed rotation interval is the cyclic order of first-hit ranks at
any chosen cut. All three darts must be distinct and belong to that vertex cycle. -/
theorem mem_rotationInterval_iff_ranks (o a b c : Dart G)
    (hoa : o.vertex = a.vertex) (hob : o.vertex = b.vertex) (hoc : o.vertex = c.vertex)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    b ∈ r.rotationInterval a c ↔
      (r.rotationDistance o a < r.rotationDistance o b ∧
        r.rotationDistance o b < r.rotationDistance o c) ∨
      (r.rotationDistance o b < r.rotationDistance o c ∧
        r.rotationDistance o c < r.rotationDistance o a) ∨
      (r.rotationDistance o c < r.rotationDistance o a ∧
        r.rotationDistance o a < r.rotationDistance o b) := by
  rw [r.mem_rotationInterval_iff_lt_distance a b c (hoa.symm.trans hob) (hoa.symm.trans hoc)
      hab hbc hac,
    r.rotationDistance_eq_rank_diff hoa hob, r.rotationDistance_eq_rank_diff hoa hoc]
  have := r.rotationDistance_lt_period hoa
  have := r.rotationDistance_lt_period hob
  have := r.rotationDistance_lt_period hoc
  have := mt (r.rotationDistance_eq_iff_eq o a b hoa hob).mp hab
  have := mt (r.rotationDistance_eq_iff_eq o b c hob hoc).mp hbc
  have := mt (r.rotationDistance_eq_iff_eq o a c hoa hoc).mp hac
  split_ifs <;> omega

private noncomputable def vertexDart (v : ℕ) (h : ∃ d : Dart G, d.vertex = v) : Dart G :=
  Classical.choose h

/-- A zero-based linear rank of an incident dart, cutting each literal vertex cycle at
one classically chosen dart. Different indexed ends, including loop ends, remain distinct. -/
noncomputable def portRank (d : Dart G) : ℕ :=
  r.rotationDistance (vertexDart d.vertex ⟨d, rfl⟩) d

private theorem portRank_at (a d : Dart G) (had : a.vertex = d.vertex) :
    r.portRank d = r.rotationDistance (vertexDart a.vertex ⟨a, rfl⟩) d := by
  simp only [portRank, ← had]

/-- Ranks distinguish every actual dart at a vertex. -/
theorem portRank_injective (a b : Dart G) (hab : a.vertex = b.vertex)
    (heq : r.portRank a = r.portRank b) : a = b := by
  have hoa := Classical.choose_spec (p := fun d : Dart G => d.vertex = a.vertex) ⟨a, rfl⟩
  rw [r.portRank_at a a rfl, r.portRank_at a b hab] at heq
  exact (r.rotationDistance_eq_iff_eq _ a b hoa (hoa.trans hab)).mp heq

/-- The chosen linear ranks retain the supplied clockwise cyclic interval. -/
theorem mem_rotationInterval_iff_portRank (a b c : Dart G)
    (hab : a.vertex = b.vertex) (hbc : b.vertex = c.vertex)
    (hneab : a ≠ b) (hnebc : b ≠ c) (hneac : a ≠ c) :
    b ∈ r.rotationInterval a c ↔
      (r.portRank a < r.portRank b ∧ r.portRank b < r.portRank c) ∨
      (r.portRank b < r.portRank c ∧ r.portRank c < r.portRank a) ∨
      (r.portRank c < r.portRank a ∧ r.portRank a < r.portRank b) := by
  have hoa := Classical.choose_spec (p := fun d : Dart G => d.vertex = a.vertex) ⟨a, rfl⟩
  rw [r.portRank_at a a rfl, r.portRank_at a b hab, r.portRank_at a c (hab.trans hbc)]
  exact r.mem_rotationInterval_iff_ranks _ a b c hoa (hoa.trans hab)
    (hoa.trans (hab.trans hbc)) hneab hnebc hneac

/-- If no two distinct color classes alternate at a vertex, some nonempty class forms
a consecutive interval in the linear ranks cut from its clockwise rotation.
This is the order-theoretic step in Claim A of [FulekKynclPalvolgyi2017], §3. -/
theorem exists_consecutive_class_of_no_alternates {ι : Type*} (color : Dart G → ι) {v : ℕ}
    (hv : ∃ a : Dart G, a.vertex = v)
    (hnonalt : ∀ a b c d : Dart G, a.vertex = v → color a = color b → color c = color d →
      color a ≠ color c → ¬r.Alternates a b c d) :
    ∃ a b : Dart G, a.vertex = v ∧ b.vertex = v ∧ color a = color b ∧
      ∀ d : Dart G, d.vertex = v →
        (color d = color a ↔ r.portRank a ≤ r.portRank d ∧ r.portRank d ≤ r.portRank b) := by
  classical
  let covers (a b : Dart G) : Prop :=
    a.vertex = v ∧ b.vertex = v ∧ color a = color b ∧
      ∀ d : Dart G, d.vertex = v → color d = color a →
        r.portRank a ≤ r.portRank d ∧ r.portRank d ≤ r.portRank b
  have classBounds (w : Dart G) (hw : w.vertex = v) : ∃ a b, covers a b ∧ color a = color w := by
    let S := Finset.univ.filter fun d : Dart G => d.vertex = v ∧ color d = color w
    obtain ⟨a, has, hmin⟩ := S.exists_min_image r.portRank ⟨w, by simp [S, hw]⟩
    obtain ⟨b, hbs, hmax⟩ := S.exists_max_image r.portRank ⟨w, by simp [S, hw]⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at has hbs hmin hmax
    exact ⟨a, b, ⟨has.1, hbs.1, has.2.trans hbs.2.symm, fun d hd hc =>
      ⟨hmin d ⟨hd, hc.trans has.2⟩, hmax d ⟨hd, hc.trans has.2⟩⟩⟩, has.2⟩
  have hex : ∃ n : ℕ, ∃ a b, covers a b ∧ r.portRank b - r.portRank a = n :=
    let ⟨w, hw⟩ := hv
    let ⟨a, b, hab, _⟩ := classBounds w hw
    ⟨_, a, b, hab, rfl⟩
  obtain ⟨a, b, ⟨ha, hb, hab, hcover⟩, hwidth⟩ := Nat.find_spec hex
  refine ⟨a, b, ha, hb, hab, fun z hz => ⟨hcover z hz, fun hzspan => ?_⟩⟩
  by_contra hza
  have hne_rank {d : Dart G} (hd : d.vertex = v) (hc : color d ≠ color a) :
      r.portRank d ≠ r.portRank a ∧ r.portRank d ≠ r.portRank b :=
    ⟨fun h => hc (congrArg color (r.portRank_injective d a (hd.trans ha.symm) h)),
      fun h => hc ((congrArg color (r.portRank_injective d b (hd.trans hb.symm) h)).trans hab.symm)⟩
  have := hne_rank hz hza
  have hzi : r.portRank a < r.portRank z ∧ r.portRank z < r.portRank b := by omega
  have inside (d : Dart G) (hd : d.vertex = v) (hc : color d = color z) :
      r.portRank a < r.portRank d ∧ r.portRank d < r.portRank b := by
    by_contra hn
    have := hne_rank hd (hc.symm ▸ hza)
    have hdm : d ∉ r.rotationInterval a b := by
      rw [r.mem_rotationInterval_iff_portRank a d b (ha.trans hd.symm)
        (hd.trans hb.symm) (by grind) (by grind) (by grind)]
      omega
    exact hnonalt z d a b hz hc.symm hab hza
      ⟨by grind, by grind, by grind, by grind, by grind, by grind,
        hz.trans hd.symm, ha.trans hb.symm, hz.trans ha.symm,
        iff_of_true ((r.mem_rotationInterval_iff_portRank a z b (ha.trans hz.symm)
          (hz.trans hb.symm) (by grind) (by grind) (by grind)).mpr (Or.inl hzi)) hdm⟩
  obtain ⟨c, d, hcd, hcz⟩ := classBounds z hz
  have := inside c hcd.1 hcz
  have := inside d hcd.2.1 (hcd.2.2.1.symm.trans hcz)
  have := Nat.find_min' hex ⟨c, d, hcd, rfl⟩
  omega

/-- A vertex cycle first reaches its starting dart at exponent zero. -/
@[simp] theorem rotationDistance_self (a : Dart G) : r.rotationDistance a a = 0 :=
  r.rotationDistance_eq a a rfl 0 rfl fun _ hk => (Nat.not_lt_zero _ hk).elim

/-- A different dart in the same source cycle has positive first-hit rank. -/
theorem rotationDistance_pos_of_ne {G : Graph} (r : RotationSystem G)
    (o a : Dart G) (hoa : o.vertex = a.vertex) (hne : a ≠ o) :
    0 < r.rotationDistance o a :=
  Nat.pos_of_ne_zero fun hzero => hne <| by
    simpa [hzero] using (r.pow_rotationDistance o a hoa).symm

/-- A forward source step adds one to the first-hit rank until it returns to the
specified cycle cut. -/
theorem rotationDistance_rotate_of_ne {G : Graph} (r : RotationSystem G)
    (o a : Dart G) (hoa : o.vertex = a.vertex) (hne : r.rotate a ≠ o) :
    r.rotationDistance o (r.rotate a) = r.rotationDistance o a + 1 := by
  have hkn : r.rotationDistance o a + 1 < Function.minimalPeriod r.rotate o := by
    refine lt_of_le_of_ne (r.rotationDistance_lt_period hoa) fun heq => hne ?_
    simpa only [heq, ← r.rotate.iterate_eq_pow, Function.iterate_minimalPeriod] using
      (by rw [pow_succ', Equiv.Perm.mul_apply, r.pow_rotationDistance o a hoa] :
        (r.rotate ^ (r.rotationDistance o a + 1)) o = r.rotate a).symm
  simpa only [pow_one, Nat.mod_eq_of_lt hkn] using r.rotationDistance_pow_from o a hoa 1

/-- The predecessor of a source cycle cut has its last rank, including unary cycles. -/
theorem rotationDistance_of_rotate_eq {G : Graph} (r : RotationSystem G)
    (o a : Dart G) (hoa : o.vertex = a.vertex) (heq : r.rotate a = o) :
    r.rotationDistance o a = Function.minimalPeriod r.rotate o - 1 := by
  have hperiod : Function.IsPeriodicPt r.rotate (r.rotationDistance o a + 1) o := by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, r.rotate.iterate_eq_pow, pow_succ',
      Equiv.Perm.mul_apply, r.pow_rotationDistance o a hoa, heq]
  have := hperiod.minimalPeriod_le (Nat.succ_pos _)
  have := r.rotationDistance_lt_period hoa
  omega

/-- The source vertex cycle after omitting its specified dart, in the original forward
order. A unary vertex cycle gives `Fin 0`, without inventing a corner dart. -/
@[expose] noncomputable def sourceTailEquiv {G : Graph} (r : RotationSystem G) (o : Dart G) :
    {d : Dart G // d.vertex = o.vertex ∧ d ≠ o} ≃
      Fin (Function.minimalPeriod r.rotate o - 1) where
  toFun d := ⟨r.rotationDistance o d.val - 1, by
    have hlt := r.rotationDistance_lt_period d.property.1.symm
    have hpos := r.rotationDistance_pos_of_ne o d.val d.property.1.symm d.property.2
    omega⟩
  invFun i := ⟨(r.rotate ^ (i.val + 1)) o, by
    have hv : ((r.rotate ^ (i.val + 1)) o).vertex = o.vertex :=
      (r.sameCycle_iff _ _).mp (Equiv.Perm.sameCycle_pow_left.mpr .rfl)
    refine ⟨hv, ?_⟩
    intro heq
    have hi : i.val + 1 < Function.minimalPeriod r.rotate o := by omega
    have hzero := r.rotationDistance_self o
    have hrank := r.rotationDistance_pow o (i.val + 1)
    rw [heq, Nat.mod_eq_of_lt hi] at hrank
    omega⟩
  left_inv d := by
    apply Subtype.ext
    have hpos := r.rotationDistance_pos_of_ne o d.val d.property.1.symm d.property.2
    change (r.rotate ^ (r.rotationDistance o d.val - 1 + 1)) o = d.val
    rw [Nat.sub_add_cancel hpos, r.pow_rotationDistance o d.val d.property.1.symm]
  right_inv i := by
    apply Fin.ext
    change r.rotationDistance o ((r.rotate ^ (i.val + 1)) o) - 1 = i.val
    rw [r.rotationDistance_pow, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The actual tail enumeration follows the original successor powers, rather than
reusing contracted distances that have changed when the selected darts were removed. -/
theorem sourceTailEquiv_symm_val {G : Graph} (r : RotationSystem G) (o : Dart G)
    (i : Fin (Function.minimalPeriod r.rotate o - 1)) :
    ((r.sourceTailEquiv o).symm i).val = (r.rotate ^ (i.val + 1)) o := rfl

/-- The clockwise dart list of the source cycle, starting just after the cut dart. -/
@[expose] noncomputable def sourceTail {G : Graph} (r : RotationSystem G) (o : Dart G) :
    List (Dart G) :=
  List.ofFn fun i => ((r.sourceTailEquiv o).symm i).val

/-- The source tail lists each remaining dart once. -/
theorem nodup_sourceTail {G : Graph} (r : RotationSystem G) (o : Dart G) :
    (r.sourceTail o).Nodup :=
  List.nodup_ofFn.mpr (fun _ _ h => (r.sourceTailEquiv o).symm.injective (Subtype.ext h))

/-- The source tail contains all other darts of the cut dart's vertex. -/
theorem mem_sourceTail_iff {G : Graph} (r : RotationSystem G) (o d : Dart G) :
    d ∈ r.sourceTail o ↔ d.vertex = o.vertex ∧ d ≠ o := by
  rw [sourceTail, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ ((r.sourceTailEquiv o).symm i).property, fun h =>
    ⟨r.sourceTailEquiv o ⟨d, h⟩, congrArg Subtype.val ((r.sourceTailEquiv o).symm_apply_apply _)⟩⟩

/-- Reading one rooted cycle by successor iteration gives the cut dart followed by the
source tail. The readout can map into another graph's dart coordinates. -/
theorem map_range_eq_cons_sourceTail {G : Graph} (r : RotationSystem G) (o : Dart G) {α : Type*}
    (read : Dart G → α) :
    ((List.range (Function.minimalPeriod r.rotate o)).map fun i => read (r.rotate^[i] o)) =
      read o :: (r.sourceTail o).map read := by
  have hn : Function.minimalPeriod r.rotate o = (Function.minimalPeriod r.rotate o - 1) + 1 :=
    (Nat.sub_add_cancel (r.period_pos o)).symm
  conv_lhs => rw [hn, List.range_succ_eq_map]
  simp [sourceTail, List.ofFn_eq_map, sourceTailEquiv_symm_val, ← r.rotate.iterate_eq_pow,
    ← List.map_coe_finRange_eq_range, Function.comp_def]

/-- A dart embedding that commutes with the clockwise successors on the chosen
vertex fiber carries its full ordered tail. -/
theorem sourceTail_eq_map_of_semiconj {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (o : Dart G)
    (h : ∀ d, d.vertex = o.vertex → e (r.rotate d) = s.rotate (e d)) :
    s.sourceTail (e o) = (r.sourceTail o).map e := by
  have iterates (n : ℕ) : e (r.rotate^[n] o) = s.rotate^[n] (e o) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact h _ ((r.sameCycle_iff _ _).mp (r.rotate.iterate_eq_pow n ▸
        Equiv.Perm.sameCycle_pow_left.mpr .rfl))
  have hperiod : Function.minimalPeriod s.rotate (e o) = Function.minimalPeriod r.rotate o :=
    Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun k => by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← iterates k, e.injective.eq_iff]
  have hword := congrArg (List.map fun k => id (s.rotate^[k] (e o))) (congrArg List.range hperiod)
  rw [s.map_range_eq_cons_sourceTail (e o) id, List.map_id] at hword
  simp only [id_eq, ← iterates, r.map_range_eq_cons_sourceTail o e, List.cons.injEq] at hword
  exact hword.2

/-- Reading a vertex cycle through an injective map gives a repetition-free word
with the same clockwise successor at each dart. -/
theorem formPerm_map_sourceTail {G : Graph} (r : RotationSystem G) (o : Dart G)
    {α : Type*} [DecidableEq α] (read : Dart G → α)
    (hinj : Set.InjOn read {d | d.vertex = o.vertex}) :
    (read o :: (r.sourceTail o).map read).Nodup ∧
      ∀ d : Dart G, d.vertex = o.vertex →
        (read o :: (r.sourceTail o).map read).formPerm (read d) = read (r.rotate d) := by
  have horbit : (List.range (Function.minimalPeriod r.rotate o)).map (fun k => r.rotate^[k] o) =
      o :: r.sourceTail o := by
    simpa only [id_eq, List.map_id] using r.map_range_eq_cons_sourceTail o id
  have hmem (d : Dart G) : d ∈ o :: r.sourceTail o ↔ d.vertex = o.vertex := by
    simp only [List.mem_cons, r.mem_sourceTail_iff]
    grind
  have hn : (read o :: (r.sourceTail o).map read).Nodup := List.map_cons (f := read) ▸
    (List.nodup_cons.mpr ⟨by simp [r.mem_sourceTail_iff],
      r.nodup_sourceTail o⟩).map_on fun d hd e he => hinj ((hmem d).mp hd) ((hmem e).mp he)
  refine ⟨hn, fun d hd => ?_⟩
  rw [← r.map_range_eq_cons_sourceTail o read] at hn ⊢
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (horbit.symm ▸ (hmem d).mpr hd)
  have hi' : i < ((List.range (Function.minimalPeriod r.rotate o)).map
      fun k => read (r.rotate^[k] o)).length := by simpa using hi
  simpa [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply'] using
    List.formPerm_apply_getElem _ hn i hi'

/-- Strict literal rotation intervals are cyclic in three distinct incident darts. -/
theorem mem_rotationInterval_cyclic (a b c : Dart G)
    (hab : a.vertex = b.vertex) (hbc : b.vertex = c.vertex)
    (hneab : a ≠ b) (hnebc : b ≠ c) (hneac : a ≠ c) :
    b ∈ r.rotationInterval a c ↔ c ∈ r.rotationInterval b a := by
  rw [r.mem_rotationInterval_iff_portRank a b c hab hbc hneab hnebc hneac,
    r.mem_rotationInterval_iff_portRank b c a hbc (hab.trans hbc).symm
      hnebc hneac.symm hneab.symm]
  tauto

/-- Between ordered endpoints in the chosen linear ranks, the inclusive interval starts at
the first endpoint and ends at its first forward visit to the last endpoint. -/
theorem rotationDistance_le_iff_portRank_between (a b d : Dart G)
    (hab : a.vertex = b.vertex) (had : a.vertex = d.vertex)
    (hrank : r.portRank a ≤ r.portRank b) :
    r.rotationDistance a d ≤ r.rotationDistance a b ↔
      r.portRank a ≤ r.portRank d ∧ r.portRank d ≤ r.portRank b := by
  by_cases hda : d = a
  · simp [hda, hrank]
  by_cases hdb : d = b
  · simp [hdb, hrank]
  have := mt (r.portRank_injective d a had.symm) hda
  have := mt (r.portRank_injective d b (had.symm.trans hab)) hdb
  have := mt (r.rotationDistance_eq_iff_eq a d b had hab).mp hdb
  rcases eq_or_ne a b with rfl | he
  · have := r.rotationDistance_pos_of_ne a d had hda
    rw [r.rotationDistance_self]
    omega
  have := (r.mem_rotationInterval_iff_lt_distance a d b had hab
    (Ne.symm hda) hdb he).symm.trans
      (r.mem_rotationInterval_iff_portRank a d b had (had.symm.trans hab) (Ne.symm hda) hdb he)
  omega

/-- A different dart at the same vertex is the successor exactly when its forward interval
contains no third dart. -/
theorem rotate_eq_iff_no_intermediate (a c : Dart G) (hac : a.vertex = c.vertex) (hne : a ≠ c) :
    r.rotate a = c ↔
      ∀ b, b.vertex = a.vertex → b ≠ a → b ≠ c → b ∉ r.rotationInterval a c := by
  have hmove : r.rotate a ≠ a := fun h => hne (((r.sameCycle_iff a c).mpr hac).eq_of_left h)
  have hone : r.rotationDistance a (r.rotate a) = 1 := by
    rw [r.rotationDistance_rotate_of_ne a a rfl hmove, r.rotationDistance_self]
  refine ⟨fun he b hb hba hbc hm => ?_, fun hempty => by_contra fun hnc => ?_⟩
  · have := (r.mem_rotationInterval_iff_lt_distance a b c hb.symm hac hba.symm hbc hne).mp hm
    have := r.rotationDistance_pos_of_ne a b hb.symm hba
    rw [he] at hone
    omega
  · have := r.rotationDistance_pos_of_ne a c hac hne.symm
    have : r.rotationDistance a c ≠ 1 := fun he =>
      hnc (by simpa [he] using r.pow_rotationDistance a c hac)
    exact hempty _ (r.vertex_rotate a) hmove hnc
      ((r.mem_rotationInterval_iff_lt_distance a _ c (r.vertex_rotate a).symm hac
        hmove.symm hnc hne).mpr (by omega))

/-- A dart embedding that covers one target vertex fiber and matches its directed
intervals carries the successor there. -/
theorem rotate_eq_of_embedding_incident_intervals {H : Graph} (s : RotationSystem H)
    (e : Dart G ↪ Dart H) (a : Dart G)
    (hfiber : ∀ d, d.vertex = a.vertex ↔ (e d).vertex = (e a).vertex)
    (hcover : ∀ d, d.vertex = (e a).vertex → d ∈ Set.range e)
    (horder : ∀ b c : Dart G, a.vertex = b.vertex → b.vertex = c.vertex →
      a ≠ b → b ≠ c → a ≠ c →
      (b ∈ r.rotationInterval a c ↔ e b ∈ s.rotationInterval (e a) (e c))) :
    e (r.rotate a) = s.rotate (e a) := by
  obtain ⟨b, hb⟩ := hcover (s.rotate (e a)) (s.vertex_rotate (e a))
  have hab : a.vertex = b.vertex :=
    ((hfiber b).mpr ((congrArg Dart.vertex hb).trans (s.vertex_rotate (e a)))).symm
  by_cases hr : r.rotate a = a
  · rw [hr, ← hb, ((r.sameCycle_iff a b).mpr hab).eq_of_left hr]
  by_cases hs : s.rotate (e a) = e a
  · rw [hs, ((s.sameCycle_iff (e a) (e (r.rotate a))).mpr
      ((hfiber _).mp (r.vertex_rotate a)).symm).eq_of_left hs]
  have hab' : a ≠ b := fun he => hs (hb.symm.trans (congrArg e he.symm))
  exact (congrArg e <| (r.rotate_eq_iff_no_intermediate a b hab hab').mpr
    fun d hd hda hdb hm =>
      (s.rotate_eq_iff_no_intermediate (e a) (s.rotate (e a)) (s.vertex_rotate (e a)).symm
        (Ne.symm hs)).mp rfl (e d) ((hfiber d).mp hd) (e.injective.ne hda)
        (fun he => hdb (e.injective (he.trans hb.symm)))
        (hb ▸ (horder d b hd.symm (hd.trans hab) hda.symm hdb hab').mp hm)).trans hb

/-- A dart equivalence matching one vertex fiber and its directed intervals
carries the successor on that fiber. -/
theorem rotate_eq_of_equiv_incident_intervals {H : Graph} (s : RotationSystem H)
    (e : Dart G ≃ Dart H) (a : Dart G)
    (hfiber : ∀ d, d.vertex = a.vertex ↔ (e d).vertex = (e a).vertex)
    (horder : ∀ b c : Dart G, a.vertex = b.vertex → b.vertex = c.vertex →
      a ≠ b → b ≠ c → a ≠ c →
        (b ∈ r.rotationInterval a c ↔ e b ∈ s.rotationInterval (e a) (e c))) :
    e (r.rotate a) = s.rotate (e a) :=
  r.rotate_eq_of_embedding_incident_intervals s e.toEmbedding a hfiber
    (fun d _ => e.surjective d) horder

end Cslib.Complexity.Graph.RotationSystem
