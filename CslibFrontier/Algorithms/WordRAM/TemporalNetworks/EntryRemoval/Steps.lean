/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Rows
import Mathlib.Tactic.Set

/-!
# One entry of the tables of the entry-removal program

The loops that compute one distance (`stepT_loop`, `stepW_loop`) and one wait (`stepQ_loop`) from
the rows of the finished time-points. The loops for negative entries are the same for both tables
(`stepNeg_loop`).
-/

public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}

/-- The value read for `z` while the entry for `x` and `y` is `R`. For `z = x` it may be wrong, but
then the number `c` that is added to it is `⊤`. -/
private theorem lookup {p : ℕ} {A : Fin n → Fin p → WithTop ℤ} {x z : Fin n} {y : Fin p}
    {R c : WithTop ℤ} {f : Fin n → WithTop ℤ} (hf : ∀ z, z ≠ x → A z y = f z)
    (hR : Bd (M + b) R) (hb : ∀ z, Bd b (f z)) (hc : z = x → c = ⊤) :
    Bd (M + b) (set2 A x y R z y) ∧ c + set2 A x y R z y = c + f z := by
  by_cases hz : z = x
  · rw [hc hz, top_add, top_add, hz, set2_self]; exact ⟨hR, rfl⟩
  · rw [set2_ne _ _ _ _ hz, hf z hz]; exact ⟨(hb z).mono (by omega), rfl⟩

/-! ### Negative entries -/

/-- The loop of `stepNeg` for a table at `base` with rows of `p` cells. `τ A` is the state in which
the table is `A`. -/
private theorem stepNeg_loop {p base : ℕ} {τ : (Fin n → Fin p → WithTop ℤ) → St n m}
    {r : Fin n → WithTop ℤ} (hτ : ∀ A, (τ A).rN = r)
    (hrd : ∀ {A s}, Holds w ws (τ A) s → ∀ (z : Fin n) (y : Fin p),
      base + z * p + y < s.frontier ∧ s.mem (base + z * p + y) = encodeDist (A z y))
    (hmin : ∀ {A s}, Holds w ws (τ A) s → ∀ (x : Fin n) (y : Fin p) {v},
      Fits w (encodeDist v) →
      HT w s (minAt (base + x * p + y) (encodeDist v)) 2 fun _ t =>
        Holds w ws (τ (set2 A x y (A x y ⊓ v))) t)
    {A : Fin n → Fin p → WithTop ℤ} (h : Holds w ws (τ A) s) (hw : Room w (M + b)) (x : Fin n)
    (y : Fin p) {f : Fin n → WithTop ℤ} (hf : ∀ z, z ≠ x → A z y = f z) (hx : r x = ⊤)
    (hr : ∀ z, Bd M (r z)) (hb : ∀ z, Bd b (f z)) (hc : Bd (M + b) (A x y)) :
    HT w s (forRangeProg stepNeg (⟨n, m, ws⟩, base, p, x, y) n) (5 * n) fun _ t =>
      Holds w ws (τ (set2 A x y (A x y ⊓ Finset.univ.inf fun z => r z + f z))) t := by
  rw [← pre_all]
  refine loop (fun k t => Holds w ws (τ (set2 A x y (A x y ⊓ pre (fun z => r z + f z) k))) t)
    (h.cast (by simp [set2_eq_self])) (fun z t ht => ?_) fun _ ht => ht
  obtain ⟨hvb, hvs⟩ := lookup hf (hc.inf (Bd.pre (fun z => (hr z).add (hb z)) z)) hb
    (z := z) (c := r z) fun hz => hz ▸ hx
  have hadd := hw.add ((hr z).mono (by omega : M ≤ M + b)) hvb
  unfold stepNeg
  refine rd (ht.lt_rN z) ((ht.rN z).trans (by rw [hτ])) <| rd (hrd ht z y).1 (hrd ht z y).2 ?_
  refine cl (ht.addT hadd) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine (hmin h₁ x y (fit_add hadd)).mono (by omega) fun _ _ h₂ => h₂.cast ?_
  simp only [set2_self, set2_set2, hvs, pre_succ _ z.isLt, inf_assoc]

theorem stepT_loop (h : Holds w ws σ s) (hw : Room w (M + b)) (x y : Fin n)
    {f : Fin n → WithTop ℤ} (hf : ∀ z, z ≠ x → σ.T z y = f z) (hx : σ.rN x = ⊤)
    (hr : ∀ z, Bd M (σ.rN z)) (hb : ∀ z, Bd b (f z)) (hc : Bd (M + b) (σ.T x y)) :
    HT w s (forRangeProg stepNeg (⟨n, m, ws⟩, Lay.T ⟨n, m, ws⟩, n, x, y) n) (5 * n) fun _ t =>
      Holds w ws { σ with
        T := set2 σ.T x y (σ.T x y ⊓ Finset.univ.inf fun z => σ.rN z + f z) } t :=
  stepNeg_loop (τ := fun A => { σ with T := A }) (fun _ => rfl)
    (fun h z y => ⟨h.lt_T z y, h.T z y⟩) (fun h x y _ hv => h.min_T x y hv) h hw x y hf hx hr hb hc

theorem stepQ_loop (h : Holds w ws σ s) (hw : Room w (M + b)) (x : Fin n) (k : Fin m)
    {f : Fin n → WithTop ℤ} (hf : ∀ z, z ≠ x → σ.Q z k = f z) (hx : σ.rN x = ⊤)
    (hr : ∀ z, Bd M (σ.rN z)) (hb : ∀ z, Bd b (f z)) (hc : Bd (M + b) (σ.Q x k)) :
    HT w s (forRangeProg stepNeg (⟨n, m, ws⟩, Lay.Q ⟨n, m, ws⟩, m, x, k) n) (5 * n) fun _ t =>
      Holds w ws { σ with
        Q := set2 σ.Q x k (σ.Q x k ⊓ Finset.univ.inf fun z => σ.rN z + f z) } t :=
  stepNeg_loop (τ := fun A => { σ with Q := A }) (fun _ => rfl)
    (fun h z k => ⟨h.lt_Q z k, h.Q z k⟩) (fun h x k _ hv => h.min_Q x k hv) h hw x k hf hx hr hb hc

/-! ### Waits -/

theorem stepW_loop (h : Holds w ws σ s) (hw : Room w (M + b)) (x y : Fin n)
    {f : Fin n → WithTop ℤ} (hf : ∀ z, z ≠ x → σ.T z y = f z)
    (hx : ∀ k, σ.net.wait x k ≠ ⊤ → σ.net.act k ≠ x)
    (hr : ∀ k, Bd M (σ.net.wait x k)) (hb : ∀ z, Bd b (f z)) (hP : ∀ z, Bd (M + b) (σ.P z y))
    (hc : Bd (M + b) (σ.T x y)) :
    HT w s (forRangeProg stepW (⟨n, m, ws⟩, x, y) m) (8 * m) fun _ t =>
      Holds w ws { σ with T := set2 σ.T x y (σ.T x y ⊓ Finset.univ.inf fun k =>
        σ.P (σ.net.tgt k) y ⊔ (σ.net.wait x k + f (σ.net.act k))) } t := by
  rw [← pre_all]
  set g : Fin m → WithTop ℤ := fun k =>
    σ.P (σ.net.tgt k) y ⊔ (σ.net.wait x k + f (σ.net.act k)) with hg
  have hs : ∀ k, Bd (M + b) (g k) := fun k => (hP _).sup ((hr k).add (hb _))
  refine loop (fun k t => Holds w ws { σ with T := set2 σ.T x y (σ.T x y ⊓ pre g k) } t)
    (h.cast (by simp [set2_eq_self])) (fun k t ht => ?_) fun _ ht => ht
  obtain ⟨hvb, hvs⟩ := lookup hf (hc.inf (Bd.pre hs k)) hb (z := σ.net.act k)
    (c := σ.net.wait x k) fun hz => not_not.mp fun h => hx k h hz
  have hadd := hw.add ((hr k).mono (by omega : M ≤ M + b)) hvb
  unfold stepW
  refine rd (ht.lt_act k) (ht.act k) <| rd (ht.lt_tgt k) (ht.tgt k) <|
    rd (ht.lt_wait x k) (ht.wait x k) <| rd (ht.lt_P _ y) (ht.P _ y) <|
    rd (ht.lt_T _ y) (ht.T _ y) ?_
  refine cl (ht.addT hadd) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (maxT h₁) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine (h₁.min_T x y (fit_sup (hw.code (hP _)) (fit_add hadd))).mono (by omega)
    fun _ _ h₂ => h₂.cast ?_
  dsimp only
  rw [hvs]
  simp only [set2_self, set2_set2, pre_succ _ k.isLt, inf_assoc, hg]
end Cslib.Algorithms.WordRAM.EntryRemoval
