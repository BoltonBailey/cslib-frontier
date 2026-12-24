/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.EdgeGeneration
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.SearchCertificate

/-!
# A resumable form of Morris's search

Morris's algorithm searches backwards from each time-point with a negative edge into it. When a
search reaches another such time-point at a negative distance, it first calls itself there. Here the
search stops instead. It is dropped, and it starts again once the other time-point is finished. So
no recursion is needed, and few searches are dropped, since a time-point is waited for only once.

This file states what holds between and during the searches, for any order of the searches, and
proves that no semi-reducible negative loop exists once every time-point is finished. It does not
fix a program. `CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Checker` has one.

## Main definitions

* `STNU.SearchProgress`: what holds between two searches.
* `STNU.SearchScan`: what holds during a search.
* `STNU.SearchExtend`: one step of a search, backwards from a time-point.

## Main results

* `STNU.SearchScan.step`: a search may go on through its nearest time-point, if that is finished.
* `STNU.SearchProgress.finish_search`: the distances of a complete search can be saved as edges.
* `STNU.SearchProgress.finish`: a time-point is finished when all its searches are.
* `STNU.SearchProgress.not_hasSRNLoop`: if all time-points are finished, there is no
  semi-reducible negative loop.

## References

* [P. H. Morris, *Dynamic Controllability and Dispatchability Relationships*][Morris2014], Section 4
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G]

/-- What holds between two searches: the ordinary edges `O`, the finished time-points `done`, the
finished searches `fin` and their distances `D`, and the order `rank` of the finished
time-points. -/
structure SearchProgress (N : STNU V K G) (O : V → V → WithTop G) (done : V → Prop)
    (fin : V → Option K → Prop) (D : V → Option K → V → WithTop G) (rank : V → ℕ) : Prop where
  req_le (u v) : O u v ≤ N.req u v
  sound {u x} {w : G} : O u x = w → N.Generates .instantaneous none u x w
  act_eq {x k} : fin x (some k) → N.act k = x
  ordinary {u x} : fin x none → O u x < 0 → D x none u ≤ O u x
  upper {x k} : fin x (some k) → D x (some k) (N.tgt k) ≤ ((-N.upper k : G) : WithTop G)
  done_of_neg {x s u} : fin x s → D x s u < 0 → done u
  extend {x s u v} : fin x s → D x s u < 0 → 0 ≤ O v u → D x s v ≤ D x s u + O v u
  lower {x s j} : fin x s → D x s (N.tgt j) < 0 → s ≠ some j →
    D x s (N.act j) ≤ D x s (N.tgt j) + N.lower j
  save {x s u} : fin x s → 0 ≤ D x s u → O u x ≤ D x s u
  fin_of_done {x s} : done x → (∀ k, s = some k → N.act k = x) → fin x s
  rank_lt {x s u} : done x → fin x s → D x s u < 0 → rank u < rank x

/-- What holds during the search to `x` from the start `s`: the distances `D` found so far, and the
time-points `seen` that the search has gone on through. -/
structure SearchScan (N : STNU V K G) (O : V → V → WithTop G) (done : V → Prop) (x : V)
    (s : Option K) (D : V → WithTop G) (seen : V → Prop) : Prop where
  sound {u} {w : G} : D u = w → N.Generates .instantaneous s u x w
  ordinary {u} : s = none → O u x < 0 → D u ≤ O u x
  upper {k} : s = some k → D (N.tgt k) ≤ ((-N.upper k : G) : WithTop G)
  neg {u} : seen u → D u < 0
  done {u} : seen u → done u
  extend {u v} : seen u → 0 ≤ O v u → D v ≤ D u + O v u
  lower {j} : seen (N.tgt j) → s ≠ some j → D (N.act j) ≤ D (N.tgt j) + N.lower j
  le {u v} : seen u → ¬ seen v → D u ≤ D v

/-- `D'` is `D` after going backwards from `u`: over the ordinary edges into `u` that are not
negative and over the lower-case edges into `u`, except that of the start `s`. -/
structure SearchExtend (N : STNU V K G) (O : V → V → WithTop G) (s : Option K) (u : V)
    (D D' : V → WithTop G) : Prop where
  le (v) : D' v ≤ D v
  eq (v) : D' v = D v ∨ (0 ≤ O v u ∧ D' v = D u + O v u) ∨
    ∃ j, N.act j = v ∧ N.tgt j = u ∧ s ≠ some j ∧ D' v = D u + N.lower j
  extend {v} : 0 ≤ O v u → D' v ≤ D u + O v u
  lower {j} : N.tgt j = u → s ≠ some j → D' (N.act j) ≤ D u + N.lower j

variable {N : STNU V K G} {O O' : V → V → WithTop G} {done : V → Prop}
  {fin : V → Option K → Prop} {D : V → Option K → V → WithTop G} {rank : V → ℕ}
  {x u : V} {s : Option K} {E E' : V → WithTop G} {seen : V → Prop}

/-! ### One search -/

/-- Before the first search nothing is finished. -/
theorem SearchProgress.init (N : STNU V K G) :
    N.SearchProgress N.req (fun _ => False) (fun _ _ => False) (fun _ _ _ => ⊤) 0 where
  req_le _ _ := le_rfl
  sound h := .requirement h
  act_eq h := h.elim
  ordinary h := h.elim
  upper h := h.elim
  done_of_neg h := h.elim
  extend h := h.elim
  lower h := h.elim
  save h := h.elim
  fin_of_done h := h.elim
  rank_lt h := h.elim

/-- A search without a link starts from the negative ordinary edges into `x`. -/
theorem SearchProgress.scan_none (h : N.SearchProgress O done fin D rank)
    (hE : ∀ u, E u = if O u x < 0 then O u x else ⊤) :
    N.SearchScan O done x none E fun _ => False where
  sound {u w} hw := by
    rw [hE] at hw
    split_ifs at hw
    · exact h.sound hw
    · exact absurd hw WithTop.top_ne_coe
  ordinary {u} _ hu := by rw [hE, ite_eq_left hu]
  upper h := nomatch h
  neg h := h.elim
  done h := h.elim
  extend h := h.elim
  lower h := h.elim
  le h := h.elim

/-- The search of a link starts from its upper-case edge. -/
theorem SearchScan.some [DecidableEq V] {k : K} (hx : N.act k = x)
    (hE : ∀ u, E u = if u = N.tgt k then ((-N.upper k : G) : WithTop G) else ⊤) :
    N.SearchScan O done x (some k) E fun _ => False where
  sound {u w} hw := by
    rw [hE] at hw
    split_ifs at hw with hu
    · obtain rfl := WithTop.coe_injective hw
      subst hu hx
      exact .upper k
    · exact absurd hw WithTop.top_ne_coe
  ordinary h := nomatch h
  upper {j} hj := by
    obtain rfl := Option.some.inj hj
    rw [hE, ite_eq_left rfl]
  neg h := h.elim
  done h := h.elim
  extend h := h.elim
  lower h := h.elim
  le h := h.elim

/-- A time-point at a negative distance is joined to `x` by a generated edge of negative length. -/
theorem SearchScan.negEdge (h : N.SearchScan O done x s E seen) (hu : E u < 0) :
    N.NegEdge .instantaneous u x := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (hu.trans_le le_top).ne
  exact ⟨s, d, by rw [← hd] at hu; exact_mod_cast hu, h.sound hd.symm⟩

variable [IsOrderedAddMonoid G]

/-- The search goes on through the nearest time-point `u` that it has not gone through, if `u` is
finished and its distance is negative. -/
theorem SearchScan.step (h : N.SearchScan O done x s E seen) (hl : ∀ k, 0 ≤ N.lower k)
    (hN : Function.Injective N.tgt) (hO : N.SearchProgress O done fin D rank) (hu : ¬ seen u)
    (hneg : E u < 0) (hmin : ∀ v, ¬ seen v → E u ≤ E v) (hdone : done u)
    (hE : N.SearchExtend O s u E E') :
    N.SearchScan O done x s E' fun v => seen v ∨ v = u := by
  have ge : ∀ {v} {t : WithTop G}, t ≤ E v → t ≤ E u → t ≤ E' v := by
    intro v t h₁ h₂
    rcases hE.eq v with h' | ⟨h₀, h'⟩ | ⟨j, -, -, -, h'⟩ <;> rw [h']
    · exact h₁
    · exact h₂.trans (le_add_of_nonneg_right h₀)
    · exact h₂.trans (le_add_of_nonneg_right (by exact_mod_cast hl j))
  have le : ∀ {v}, seen v ∨ v = u → E v ≤ E u := by
    rintro v (hv | rfl)
    exacts [h.le hv hu, le_rfl]
  have same : ∀ {v}, seen v ∨ v = u → E' v = E v := fun {v} hv =>
    le_antisymm (hE.le v) (ge le_rfl (le hv))
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (hneg.trans_le le_top).ne
  have hd0 : d < 0 := by rw [← hd] at hneg; exact_mod_cast hneg
  refine ⟨fun {v w} hw => ?_, fun hs hv => (hE.le _).trans (h.ordinary hs hv),
    fun hs => (hE.le _).trans (h.upper hs), fun hv => ?_, ?_, fun {v y} hv hy => ?_,
    fun {j} hv hj => ?_, fun {v y} hv hy => ?_⟩
  · rcases hE.eq v with h' | ⟨h₀, h'⟩ | ⟨j, rfl, rfl, hj, h'⟩ <;> rw [h'] at hw
    · exact h.sound hw
    · rw [← hd] at hw
      obtain ⟨a, b, ha, hb, rfl⟩ := WithTop.add_eq_coe.mp hw
      obtain rfl := WithTop.coe_injective ha
      rw [add_comm]
      exact (hO.sound hb.symm).comp (h.sound hd.symm) (by simp)
    · rw [← hd] at hw
      obtain rfl : d + N.lower j = w := by exact_mod_cast hw
      rw [add_comm]
      exact (h.sound hd.symm).lower hd0 (fun k hk h => hj (by rw [hk, hN h])) (by simp)
  · rw [same hv]
    rcases hv with hv | rfl
    exacts [h.neg hv, hneg]
  · rintro v (hv | rfl)
    exacts [h.done hv, hdone]
  · rw [same hv]
    rcases hv with hv | rfl
    exacts [(hE.le _).trans (h.extend hv hy), hE.extend hy]
  · rw [same hv]
    rcases hv with hv | hv
    · exact (hE.le _).trans (h.lower hv hj)
    · rw [hv]; exact hE.lower hv hj
  · rw [same hv]
    obtain ⟨hy, -⟩ := not_or.mp hy
    exact ge ((le hv).trans (hmin y hy)) (le hv)

/-! ### Between searches -/

/-- A search is over when the time-points that it has not gone through are at nonnegative distances.
These are saved as ordinary edges into `x`. -/
theorem SearchProgress.finish_search [DecidableEq V] [DecidableEq K]
    (h : N.SearchProgress O done fin D rank)
    (hl : ∀ k, 0 ≤ N.lower k) (hx : ¬ done x) (hs : ∀ k, s = some k → N.act k = x)
    (hE : N.SearchScan O done x s E seen) (hover : ∀ u, ¬ seen u → 0 ≤ E u)
    (hO : ∀ u y, O' u y = if y = x ∧ 0 ≤ E u then min (O u y) (E u) else O u y) :
    N.SearchProgress O' done (fun y t => fin y t ∨ y = x ∧ t = s)
      (fun y t => if y = x ∧ t = s then E else D y t) rank := by
  have hle : ∀ u y, O' u y ≤ O u y := fun u y => by
    rw [hO]; split_ifs; exacts [min_le_left _ _, le_rfl]
  have hneg : ∀ {u y}, O' u y < 0 → O' u y = O u y := by
    intro u y hu
    rw [hO] at hu ⊢
    split_ifs at hu ⊢ with h'
    · rcases min_choice (O u y) (E u) with h'' | h'' <;> rw [h''] at hu ⊢
      exact absurd hu (not_lt.mpr h'.2)
    · rfl
  have hsame : ∀ {u y}, done y → O' u y = O u y := by
    intro u y hy
    rw [hO, ite_eq_right]
    rintro ⟨rfl, -⟩
    exact hx hy
  have hseen : ∀ {u}, E u < 0 → seen u := fun {u} hu => by
    by_contra h'
    exact absurd hu (not_lt.mpr (hover u h'))
  constructor
  · exact fun u v => (hle u v).trans (h.req_le u v)
  · intro u y w hw
    rw [hO] at hw
    split_ifs at hw with h'
    · obtain ⟨rfl, h0⟩ := h'
      rcases min_choice (O u y) (E u) with h' | h' <;> rw [h'] at hw
      · exact h.sound hw
      · have hg := hE.sound hw
        cases s with
        | none => exact hg
        | some k =>
          exact hg.unlabel ((neg_nonpos.mpr (hl k)).trans (by rw [hw] at h0; exact_mod_cast h0))
    · exact h.sound hw
  · rintro y k (hy | ⟨rfl, hy⟩)
    exacts [h.act_eq hy, hs k hy.symm]
  · intro u y hy hu
    have hu' := hneg hu
    rw [hu'] at hu ⊢
    split_ifs with h'
    · obtain ⟨rfl, h'⟩ := h'
      exact hE.ordinary h'.symm hu
    · exact h.ordinary (hy.resolve_right h') hu
  · intro y k hy
    split_ifs with h'
    exacts [hE.upper h'.2.symm, h.upper (hy.resolve_right h')]
  · intro y t u hy hu
    split_ifs at hu with h'
    exacts [hE.done (hseen hu), h.done_of_neg (hy.resolve_right h') hu]
  · intro y t u v hy hu hv
    split_ifs at hu ⊢ with h'
    · have hu := hseen hu
      rw [hsame (hE.done hu)] at hv ⊢
      exact hE.extend hu hv
    · replace hy := hy.resolve_right h'
      rw [hsame (h.done_of_neg hy hu)] at hv ⊢
      exact h.extend hy hu hv
  · intro y t j hy hu hj
    split_ifs at hu ⊢ with h'
    · exact hE.lower (hseen hu) (h'.2 ▸ hj)
    · exact h.lower (hy.resolve_right h') hu hj
  · intro y t u hy hu
    split_ifs at hu ⊢ with h'
    · rw [hO, ite_eq_left ⟨h'.1, hu⟩]
      exact min_le_right _ _
    · exact (hle u y).trans (h.save (hy.resolve_right h') hu)
  · exact fun hy ht => .inl (h.fin_of_done hy ht)
  · intro y t u hy ht hu
    have h' : ¬ (y = x ∧ t = s) := by
      rintro ⟨rfl, -⟩
      exact hx hy
    rw [ite_eq_right h'] at hu
    exact h.rank_lt hy (ht.resolve_right h') hu

omit [IsOrderedAddMonoid G] in
/-- A time-point is finished when all its searches are. -/
theorem SearchProgress.finish [Fintype V] [DecidableEq V] (h : N.SearchProgress O done fin D rank)
    (hx : ¬ done x) (hf : ∀ s, (∀ k, s = some k → N.act k = x) → fin x s) :
    N.SearchProgress O (fun y => done y ∨ y = x) fin D
      (Function.update rank x (Finset.univ.sup rank + 1)) where
  req_le := h.req_le
  sound := h.sound
  act_eq := h.act_eq
  ordinary := h.ordinary
  upper := h.upper
  done_of_neg ht hu := .inl (h.done_of_neg ht hu)
  extend := h.extend
  lower := h.lower
  save := h.save
  fin_of_done {y s} hy hs := by
    rcases hy with hy | rfl
    exacts [h.fin_of_done hy hs, hf s hs]
  rank_lt {y s u} hy hs hu := by
    have hux : u ≠ x := fun h' => hx (h' ▸ h.done_of_neg hs hu)
    rw [Function.update_of_ne hux]
    by_cases hyx : y = x
    · rw [hyx, Function.update_self]
      exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u))
    · rw [Function.update_of_ne hyx]
      exact h.rank_lt (hy.resolve_right hyx) hs hu

/-- When every time-point is finished, there is no semi-reducible negative loop. -/
theorem SearchProgress.not_hasSRNLoop (h : N.SearchProgress O done fin D rank)
    (hl : ∀ k, 0 ≤ N.lower k) (hd : ∀ x, done x) : ¬ N.HasSRNLoop .instantaneous := by
  classical
  have hf {x s} : (∀ k, s = some k → N.act k = x) → fin x s := h.fin_of_done (hd x)
  have key : ∀ {x s u}, (if fin x s then D x s else fun _ => ⊤) u < 0 → fin x s := by
    intro x s u hu
    by_contra h'
    simp [h'] at hu
  refine SearchCertificate.not_hasSRNLoop (O := O) (rank := rank)
    (D := fun x s => if fin x s then D x s else fun _ => ⊤) ?_ hl
  constructor
  · exact h.req_le
  · intro u x hu
    have := hf (x := x) (s := none) (by simp)
    simpa [this] using h.ordinary this hu
  · intro k
    have := hf (x := N.act k) (s := some k) (by simp)
    simpa [this] using h.upper this
  · exact fun hu => h.act_eq (key hu)
  · intro x s u v hu hv
    have := key hu
    simp only [this, ite_true] at hu ⊢
    exact h.extend this hu hv
  · intro x s j hu hj
    have := key hu
    simp only [this, ite_true] at hu ⊢
    exact h.lower this hu hj
  · intro x s u hu
    by_cases h' : fin x s
    · simp only [h', ite_true] at hu ⊢
      exact h.save h' hu
    · simp [h']
  · intro x s u hu
    have := key hu
    simp only [this, ite_true] at hu
    exact h.rank_lt (hd x) this hu

end Cslib.Algorithms.TemporalNetworks.STNU
