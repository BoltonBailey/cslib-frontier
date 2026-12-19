/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Frequency

/-!
# Sample space, occurrence events, and lower-bound density

Defines the uniform probability law `Law.uniform` and the product law `Naming.law u v` on
`Naming.Sample u := Radii u × u.History u.h × Table (u.Cell (NodeName u))`. Introduces the
model-passing predicate `Decoration.Pass` and occurrence event `Decoration.Occurs` at live middle
vertices, proves local propagation of passes (`Pass.propagate`), and combines `Decoration.frequent`,
`Network.color`, and `Network.pair` to lower-bound the occurrence probability by `chance⁻¹`
(`Decoration.dense`).

## Main definitions

* `Law.uniform`: uniform probability law on a nonempty finite type.
* `Naming.Sample`, `Naming.Sample.history`, `Naming.Sample.table`, `Naming.law`: triple of a
  naming radius, full history, and coin table on `NodeName u`, with its product probability law.
* `Decoration.Pass`, `Decoration.Occurs`: passing of a vertex in a radius-`R u` finite model and
  simultaneous earning of enrolled tickets plus passing of both steps from a live middle vertex.

## Main results

* `Naming.radii_pos`, `Naming.colors_pos`: strict positivity of the cardinalities of `Radii u`
  and `u.History u.h`.
* `Pass.propagate`: any finite model agreeing with `A.active z.1` to radius `window u` inherits
  `Decoration.Pass`.
* `Decoration.dense`: for a safe, fixed decoration, `A.Occurs v z i` holds with probability at
  least `chance⁻¹` under `Naming.law u v` at every live middle vertex `i`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Occurrences` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

namespace Law

variable {X Y : Type*} [Fintype X] [Fintype Y]

open Classical in
/-- Uniform probability law on a finite type `X` of positive cardinality. -/
def uniform (hx : 0 < Fintype.card X) : Law X where
  mass _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [hx.ne']

open Classical in
/-- Product-law lower bound: if `q.prob (E (x, ·)) ≥ b` for every `x ∈ s`, then
`((uniform hx).tensor q).prob E ≥ s.card * b / Fintype.card X`. -/
private theorem sample (hx : 0 < Fintype.card X) (q : Law Y) (s : Finset X) {E : X × Y → Prop}
    {b : ℝ}
    (h : ∀ x ∈ s, b ≤ q.prob (fun y => E (x, y))) :
    s.card * b / Fintype.card X ≤ ((uniform hx).tensor q).prob E := by
  rw [tensor_prob]
  unfold mean
  calc
    _ = ∑ _ ∈ s, (Fintype.card X : ℝ)⁻¹*b := by simp; ring
    _ ≤ ∑ x ∈ s, (uniform hx).mass x * q.prob (fun y => E (x, y)) :=
      Finset.sum_le_sum fun x hx' => mul_le_mul_of_nonneg_left (h x hx') (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg ((uniform hx).nonneg _) (q.positive _))

end Law

namespace Board.Naming

variable (u : Dials)



open Classical in
/-- Random sample combining a naming radius, a length-`u.h` history, and a coin table indexed
by `u.Cell (NodeName u)`. -/
abbrev Sample := Radii u × u.History u.h × Table (u.Cell (NodeName u))

open Classical in
/-- History component of a `Naming.Sample`. -/
def Sample.history {u : Dials} : Sample u → u.History u.h
  | (_, hist, _) => hist

open Classical in
/-- Table component of a `Naming.Sample`. -/
def Sample.table {u : Dials} : Sample u → Table (u.Cell (NodeName u))
  | (_, _, tab) => tab

open Classical in
/-- The type `Radii u` has strictly positive cardinality. -/
theorem radii_pos : 0 < Fintype.card (Radii u) := by rw [Fintype.card_fin]; exact Npos u

open Classical in
/-- The history type `u.History u.h` has strictly positive cardinality. -/
theorem colors_pos : 0 < Fintype.card (u.History u.h) := by rw [u.card_history]; positivity

open Classical in
/-- Product probability law on `Sample u` drawing a uniform radius, a uniform length-`u.h`
history, and an independent coin table from `v.coin.law`. -/
def law (v : u.Valid) : Law (Sample u) :=
  (Law.uniform (radii_pos u)).tensor ((Law.uniform (colors_pos u)).tensor v.coin.law)

end Board.Naming

namespace Board.Legs.Decoration

open Naming

variable {u : Dials} {X : Type*} {L : Legs u X} (A : L.Decoration) (v : u.Valid) (z : Sample u)

open Classical in
/-- Vertex `i` passes at sample `z` if some finite network `Q` on `NodeName u` agrees with
`A.active z.1` up to phase `P u` and radius `R u` at `i` and passes `A.name z.1 i` under `z`. -/
def Pass (i : X) := ∃ Q : Network u (NodeName u),
  (A.active z.1).Agree Q (A.name z.1) (Naming.P u) (R u) i ∧
    Q.passes v (Sample.history z) (Sample.table z) (A.name z.1 i)

open Classical in
/-- Sample `z` occurs at `i` if `i` is a live middle vertex whose `u.side a`-step earns every
ticket `a` enrolled in `z`'s history and whose steps in both directions satisfy `A.Pass v z`. -/
def Occurs (i : X) := L.w.Middle i ∧ L.w.live i ∧
  (∀ a, Network.Enrolled u u.h (Sample.history z) a →
    A.Earn v a (block u (u.phase a) z.1) (L.w.step i (u.side a))) ∧
  ∀ d, A.Pass v z (L.w.step i d)

variable {A v z}

open Classical in
/-- If `A.Pass v z i` holds, then every finite model `Q` agreeing with `A.active z.1` to
radius `Network.window u` at `i` also passes `A.name z.1 i`. -/
theorem Pass.propagate {i : X} (h : A.Pass v z i) {Q : Network u (NodeName u)}
    (hq : (A.active z.1).Agree Q (A.name z.1) (Naming.P u) (Network.window u) i) :
    Q.passes v (Sample.history z) (Sample.table z) (A.name z.1 i) := by
  obtain ⟨Q', hh, hp⟩ := h
  have hr : Network.window u ≤ R u := by unfold R; omega
  have agree := (hh.cut hr).compare (e := Equiv.refl _) hq (fun _ _ => rfl)
  have hs := (Network.local_pass v (Sample.history z) agree (Sample.table z)).mp hp
  simpa only [Dials.tables_id, Equiv.refl_apply] using hs

open Classical in
/-- At any good radius `r` for `L.w.step i`, there exists a history `c` whose coin-table
probability of `A.Occurs v (r, c, x) i` is at least `u.gamma * (u.rate u.h) ^ 2`. -/
private theorem dense_bin (safe : A.Safe) (fixed : A.Fixed) (v : u.Valid) {i : X} (hm
    : L.w.Middle i)
    (hl : L.w.live i) {r : Radii u} (hr : A.Good (L.w.step i) r) :
    ∃ c : u.History u.h,
      u.gamma * (u.rate u.h) ^ 2 ≤ v.coin.law.prob (fun x => A.Occurs v (r, c, x) i) := by
  obtain ⟨Q, hQ⟩ := hr.model safe
  let key := fun d => A.name r (L.w.step i d)
  obtain ⟨c, hc⟩ := Q.color v key _ le_rfl
  have hh : ∀ d, L.w.layer (L.w.step i d) = Q.w.layer (key d) :=
    fun d => ((hQ d).cut (show 1 ≤ R u by unfold R; omega)).1
  have place : Q.w.place (key false) = Q.w.place (key true) := by
    unfold Board.place
    rw [← hh, ← hh]
    exact (L.w.middle_step hm hl false).2.trans (L.w.middle_step hm hl true).2.symm
  have ne : key false ≠ key true := by
    intro he
    have := (hh false).trans ((congrArg Q.w.layer he).trans (hh true).symm)
    have := L.w.east _ hl
    have := L.w.west _ hl
    omega
  refine ⟨c, (Q.pair v c place ne).trans (v.coin.law.mono ?_)⟩
  intro x hx
  refine ⟨hm, hl, fun a ha => hr.earn fixed v a _ (hQ _) (hc a ha), fun d => ⟨Q, hQ d, ?_⟩⟩
  cases d
  · exact hx.1
  · exact hx.2

open Classical in
/-- For a safe, fixed decoration `A`, the event `A.Occurs v z i` has probability at least
`chance⁻¹` under `Naming.law u v` at every live middle vertex `i`. -/
theorem dense (safe : A.Safe) (fixed : A.Fixed) (v : u.Valid) {i : X} (hm : L.w.Middle i)
    (hl : L.w.live i) {chance : ℕ} (hch : 0 < chance)
    (hsize : 2 * (u.count : ℝ) ≤ chance * u.gamma * (u.rate u.h) ^ 2) :
    (chance : ℝ)⁻¹ ≤ (law u v).prob (fun z => A.Occurs v z i) := by
  let s := Finset.univ.filter (A.Good (L.w.step i))
  let q := (Law.uniform (colors_pos u)).tensor (v.coin (I := NodeName u)).law
  have hc : 0 < (chance : ℝ) := Nat.cast_pos.mpr hch
  have each : ∀ r ∈ s, 2 / (chance : ℝ) ≤ q.prob (fun y => A.Occurs v (r, y) i) := by
    intro r hr
    obtain ⟨c, hh⟩ := dense_bin safe fixed v hm hl (Finset.mem_filter.mp hr).2
    have hb := Law.sample (colors_pos u) v.coin.law {c} (E := fun y => A.Occurs v (r, y) i)
      (b := u.gamma * (u.rate u.h) ^ 2) (by simpa using hh)
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at hb
    apply le_trans _ hb
    rw [div_le_div_iff₀ hc (Nat.cast_pos.mpr (colors_pos u)), u.card_history]
    unfold Dials.count at hsize
    linarith
  apply le_trans _ (Law.sample (radii_pos u) q s each)
  have large : (N u : ℝ) ≤ 2 * s.card := by exact_mod_cast A.frequent (L.w.step i) fixed
  rw [le_div_iff₀ (Nat.cast_pos.mpr (radii_pos u)), Fintype.card_fin]
  rw [div_eq_mul_inv]
  nlinarith only [mul_le_mul_of_nonneg_left large (inv_nonneg.mpr hc.le)]

end Board.Legs.Decoration
end Cslib.Polyhedra.Hirsch.Layer
