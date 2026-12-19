/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Relabel

/-!
# Locality of cut families, ledger bands, and close books

Relates sample-indexed vertex sets across locally agreeing networks via `Network.Related`, and
proves that matching rounds with related gate-passing sets preserve minimal cut families, ledger
bands (`Ledger.band`), and close cut books (`Ledger.close`) under `e` within radius
`R + Matches.span u D`.

## Main definitions

* `Network.Related`: correspondence of sample-indexed vertex sets across two networks on
  radius-`R` agreeing vertices.
* `Matches.span`: radius margin `1 + size u * D.max` needed to localize ledger books at depths `D`.

## Main results

* `Related.up`, `Network.left_eq`: radius weakening for `Related` and invariance of the directional
  leftmost shore coordinate `Board.left`.
* `Matches.cut_map`, `Matches.bound`: transport of gate cuts along `e` and total-budget bound
  against `Matches.span`.
* `Matches.band`, `Matches.close`: equivariance of `Ledger.band` and `Ledger.close` under matching
  rounds and related gates.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.LocalBooks` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board.Network

variable {u : Dials} {I Ω : Type*} [Fintype I] [Fintype Ω] {Q Q' : Network u I} {e : Equiv.Perm I}
  {p R S : ℕ} {r : Q.w.Round} {r' : Q'.w.Round} {i : I} {area : Set ℕ} {d : Bool}
  {law : Law Ω} {pins pins' : Pins law I} {K : ℕ} {gamma alpha : ℝ}
  {g : Trial.Gates pins Q.w.place K gamma alpha} {g' : Trial.Gates pins' Q'.w.place K gamma alpha}
  {f : Equiv.Perm Ω}

open Classical in
/-- Sample-indexed vertex families `a` and `a'` correspond via `(e, f)` at every vertex where
`Q` and `Q'` agree up to phase `p` and radius `R`. -/
def Related (Q Q' : Network u I) (e : Equiv.Perm I) (p R : ℕ) (f : Equiv.Perm Ω)
    (a a' : Ω → Finset I) := ∀ i, Q.Agree Q' e p R i → ∀ x, i ∈ a x ↔ e i ∈ a' (f x)

open Classical in
omit [Fintype I] [Fintype Ω] in
/-- `Related` is symmetric with respect to inverting both permutations `e` and `f`. -/
private theorem Related.symm {a a' : Ω → Finset I} (h : Q.Related Q' e p R f a a') :
    Q'.Related Q e.symm p R f.symm a' a := fun i hi x => by
      simpa using (h _ hi.symm (f.symm x)).symm

open Classical in
omit [Fintype I] [Fintype Ω] in
/-- A `Related` correspondence at radius `R` remains valid at any larger radius `S ≥ R`. -/
theorem Related.up {a a' : Ω → Finset I} (h : Q.Related Q' e p R f a a') (hle : R ≤ S) :
    Q.Related Q' e p S f a a' := fun i hi => h i (hi.cut hle)

open Classical in
omit [Fintype I] in
/-- If `Q` and `Q'` agree to radius `R + 1` on every vertex of `s`, then `s` and its image under
`e` have the same leftmost shore index `left d`. -/
theorem left_eq {s : Finset I} (h : ∀ g ∈ s, Q.Agree Q' e p (R + 1) g) :
    Q.w.left d s = Q'.w.left d (e.finsetCongr s) := by
  unfold left
  congr 1
  ext z
  constructor
  · rintro ⟨i, hi, hs, he⟩
    exact ⟨e i, by simpa using hi, ((h _ hi).shore _).mp hs, ((h _ hi).num _).symm.trans he⟩
  · rintro ⟨j, hj, hs, he⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i, hi, ((h _ hi).shore _).mpr hs, ((h _ hi).num _).trans he⟩

namespace Matches

variable (m : Q.Matches Q' e p R r r') (hp : Q.Related Q' e p R f g.pass g'.pass)
  {a b : Budget} {s : Finset I}

open Classical in
include m hp in
/-- Under matching rounds and related gate-passing sets, every gate cut `s` between budgets
`a ≤ b` maps via `e` to a gate cut in `Q'`, and all vertices of `s` retain radius-`(R + 1)`
agreement. -/
theorem cut_map (hab : a ≤ b) (h : Q.Agree Q' e p (R + 1 + total u b) i)
    (hs : s ∈ g.cuts (r.test area d a i) (r.test area d b i)) :
    e.finsetCongr s ∈ g'.cuts (r'.test area d a (e i)) (r'.test area d b (e i)) ∧
      ∀ j ∈ s, Q.Agree Q' e p (R + 1) j := by
  obtain ⟨hk, hc, hm, x, hx⟩ := g.mem_cuts.mp hs
  have cost : total u a ≤ total u b := Finset.sum_le_sum fun x _ => hab x
  have h' := h.cut (show R + 1 + total u a ≤ _ by omega)
  have hs := m.support (Nat.le_succ _) h' (Round.test_mono _ _ _ _ hab _ hc) hm
  refine ⟨g'.mem_cuts.mpr ⟨by simpa using hk, ?_, m.minimal (Nat.le_succ _) h' hm, f x, ?_⟩, hs⟩
  · exact (m.covers (Nat.le_succ _) h (fun _ _ => by simp)).mp hc
  intro j hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
  exact (hp _ ((hs _ hk).cut (Nat.le_succ _)) x).mp (hx hk)

open Classical in
include m hp in
/-- Under matching rounds and related gate-passing sets, the entire gate-cut family between
budgets `a ≤ b` is mapped bijectively onto the corresponding family in `Q'`. -/
private theorem cuts (hab : a ≤ b) (h : Q.Agree Q' e p (R + 1 + total u b) i) :
    e.finsetCongr.finsetCongr (g.cuts (r.test area d a i) (r.test area d b i)) =
      g'.cuts (r'.test area d a (e i)) (r'.test area d b (e i)) := by
  ext t
  constructor
  · intro hh
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hh
    exact (m.cut_map hp hab h hs).1
  · intro ht
    have hs := (m.symm.cut_map hp.symm hab h.symm ht).1
    rw [e.symm_apply_apply, ← Equiv.finsetCongr_symm] at hs
    exact Finset.mem_map.mpr ⟨_, hs, e.finsetCongr.apply_symm_apply t⟩

variable {D : Depths K} {old : Q.w.Round} {old' : Q'.w.Round}

open Classical in
/-- Agreement-radius margin `1 + size u * D.max` required to localize ledger books at depth
schedule `D`. -/
def span (u : Dials) (D : Depths K) := 1 + size u * D.max

open Classical in
/-- Any budget bounded by `flat D.max` satisfies `1 + total u b ≤ span u D`. -/
theorem bound (u : Dials) {b : Budget} (hb : b ≤ flat D.max) : 1 + total u b ≤ span u D :=
  Nat.add_le_add_left (total_le _ hb) 1

open Classical in
include m hp in
/-- Under matching rounds and related gates, `Ledger.band` is equivariant under `e` at any vertex
with radius-`(R + span u D)` agreement. -/
theorem band (D : Depths K) (h : Q.Agree Q' e p (R + span u D) i) :
    e.finsetCongr.finsetCongr (Ledger.band g area d D r i) =
      Ledger.band g' area d D r' (e i) := by
  have hD := D.order
  have hi := h.cut (show R + 1 ≤ R + span u D by unfold span; omega)
  have he : Ledger.depth Q.w d D i = Ledger.depth Q'.w d D (e i) := by
    unfold Ledger.depth ahead
    rw [hi.1]
  have hl : flat D.near ≤ Ledger.depth Q.w d D i :=
    (show flat D.near ≤ flat D.band from fun _ => show D.near ≤ D.band by
      omega).trans (Ledger.range_depth Q.w d D i).1
  have hh :=
    bound u ((Ledger.range_depth Q.w d D i).2.trans
      (show flat (D.band + 1) ≤ flat D.max from fun _ => hD.2.2.2.2))
  unfold Ledger.band Ledger.book
  rw [← he]
  exact m.cuts hp hl (h.cut (by omega))

open Classical in
include hp in
/-- Each cut in `Ledger.close` at `i` maps via `e` into `Ledger.close` at `e i` under matching
rounds, related gates, and radius-`(R + span u D)` agreement. -/
private theorem close_map (D : Depths K) (m : Q.Matches Q' e p R old old')
    (h : Q.Agree Q' e p (R + span u D) i) {z : ℕ}
    (hs : s ∈ Ledger.close g old area d D i z) :
    e.finsetCongr s ∈ Ledger.close g' old' area d D (e i) z := by
  obtain ⟨hs, j, hj, ho, hl, hh⟩ := Finset.mem_filter.mp hs
  have hD := D.order
  have hb : flat (4 * D.near) ≤ flat D.max := fun _ => show 4 * D.near ≤ D.max by omega
  have h₁ := bound u hb
  have h₂ := Nat.le_mul_of_pos_right (size u) (by omega : 0 < D.max)
  have h' := h.cut (show R + 1 + size u ≤ R + span u D by unfold span; omega)
  have le : flat D.near ≤ flat (4 * D.near) := fun _ => show D.near ≤ 4 * D.near by omega
  obtain ⟨hs, hs'⟩ := m.cut_map hp le (h.cut (by omega)) hs
  have eq := (hs' _ hj).num d
  have eq' := (h'.cut (show R + 1 ≤ _ by omega)).num d
  have he := left_eq (d := d) hs'
  exact Finset.mem_filter.mpr ⟨hs, e j, by simpa using hj, m.on ho h', by omega, by omega⟩

open Classical in
include hp in
/-- Under matching rounds and related gates, `Ledger.close` at threshold `z` is equivariant under
`e` at any vertex with radius-`(R + span u D)` agreement. -/
theorem close (D : Depths K) (m : Q.Matches Q' e p R old old')
    (h : Q.Agree Q' e p (R + span u D) i) (z : ℕ) :
    e.finsetCongr.finsetCongr (Ledger.close g old area d D i z) =
      Ledger.close g' old' area d D (e i) z := by
  ext t
  constructor
  · intro hh
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hh
    exact close_map hp D m h hs
  · intro ht
    have hs := close_map hp.symm D m.symm h.symm ht
    rw [e.symm_apply_apply, ← Equiv.finsetCongr_symm] at hs
    exact Finset.mem_map.mpr ⟨_, hs, e.finsetCongr.apply_symm_apply t⟩

end Matches
end Cslib.Polyhedra.Hirsch.Layer.Board.Network
