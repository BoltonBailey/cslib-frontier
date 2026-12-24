/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Layout
import Mathlib.Tactic.SplitIfs

/-!
# The rows of a time-point in the entry-removal program

`rowProg` computes the negative entries for the least durations and the nonnegative entries for the
greatest durations that start at one time-point of the current network (`rowProg_triple`).
-/

public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)
variable {n m w ws M : ℕ} {σ : St n m} {s : Memory.State}

private theorem rowReq_loop (h : Holds w ws σ s) (x : Fin n) :
    HT w s (forRangeProg rowReq (⟨n, m, ws⟩, x) n) (3 * n) fun _ t =>
      Holds w ws { σ with rN := σ.net.req x, rP := σ.net.req x } t := by
  refine loop (fun k t => Holds w ws { σ with
    rN := fun z => if z.val < k then σ.net.req x z else σ.rN z
    rP := fun z => if z.val < k then σ.net.req x z else σ.rP z } t) (by simpa using h)
    (fun z t ht => ?_) fun t ht => by simpa using ht
  have hf : Fits w (encodeDist (σ.net.req x z)) := ht.req x z ▸ ht.fit _
  unfold rowReq
  refine rd (ht.lt_req x z) (ht.req x z) ?_
  refine cl (ht.wr_rN z hf) fun _ t₁ h₁ => ?_
  refine (h₁.wr_rP z hf).mono (by omega) fun _ t₂ h₂ => ?_
  simpa only [update_lt] using h₂

private theorem linkStart_triple (h : Holds w ws σ s) (t : Fin n) {lo up : WithTop ℤ}
    (hl : Fits w (encodeDist lo)) (hu : Fits w (encodeDist up)) :
    HT w s (linkStart (⟨n, m, ws⟩, t, encodeDist lo, encodeDist up)) 4 fun _ t' =>
      Holds w ws { σ with rN := cap σ.rN t lo, rP := cap σ.rP t up } t' := by
  unfold linkStart
  exact cl (h.min_rN t hl) fun _ _ h₁ => h₁.min_rP t hu

private theorem linkEnd_triple (h : Holds w ws σ s) (a : Fin n) {lo up : ℤ}
    (hl : Fits w (encodeDist lo + 1)) (hu : Fits w (encodeDist up + 1))
    (hl' : Fits w (encodeDist ((-lo : ℤ) : WithTop ℤ)))
    (hu' : Fits w (encodeDist ((-up : ℤ) : WithTop ℤ))) :
    HT w s (linkEnd (⟨n, m, ws⟩, a, encodeDist lo, encodeDist up)) 6 fun _ t' =>
      Holds w ws { σ with
        rN := cap σ.rN a ((-lo : ℤ) : WithTop ℤ), rP := cap σ.rP a ((-up : ℤ) : WithTop ℤ) } t' :=
          by
  unfold linkEnd
  dsimp only
  refine cl (h.negT hl) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (h₁.min_rN a hl') fun _ _ h₂ => ?_
  refine cl (h₂.negT hu) fun _ _ h₃ => ?_
  obtain ⟨rfl, h₃⟩ := h₃
  exact h₃.min_rP a hu'

private theorem linkWait_triple (h : Holds w ws σ s) (a : Fin n) {q : WithTop ℤ} {lo up : ℤ}
    (hq : Fits w (encodeDist q))
    (hl : Fits w (encodeDist lo + 1)) (hu : Fits w (encodeDist up + 1))
    (hl' : Fits w (encodeDist ((-lo : ℤ) : WithTop ℤ)))
    (hu' : Fits w (encodeDist ((-up : ℤ) : WithTop ℤ))) :
    HT w s (linkWait (⟨n, m, ws⟩, a, encodeDist q, encodeDist lo, encodeDist up)) 6 fun _ t' =>
      Holds w ws { σ with
        rN := cap σ.rN a (q ⊔ ((-lo : ℤ) : WithTop ℤ))
        rP := cap σ.rP a (q ⊔ ((-up : ℤ) : WithTop ℤ)) } t' := by
  unfold linkWait
  dsimp only
  refine cl (h.negT hl) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (maxT h₁) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (h₁.min_rN a (fit_sup hq hl')) fun _ _ h₂ => ?_
  refine cl (h₂.negT hu) fun _ _ h₃ => ?_
  obtain ⟨rfl, h₃⟩ := h₃
  refine cl (maxT h₃) fun _ _ h₃ => ?_
  obtain ⟨rfl, h₃⟩ := h₃
  exact h₃.min_rP a (fit_sup hq hu')

private theorem cap_link (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (ω : Fin m → ℤ) (x : Fin n)
    (k : Fin m)
    (f : Fin n → WithTop ℤ) :
    cap (fun z => (f z ⊓ if N.act k = x ∧ N.tgt k = z then (ω k : WithTop ℤ) else ⊤) ⊓
      if N.tgt k = x ∧ N.act k = z then ((-ω k : ℤ) : WithTop ℤ) else ⊤) (N.act k)
        (N.wait x k ⊔ ((-ω k : ℤ) : WithTop ℤ)) = fun z => f z ⊓ linkEntry N ω x z k := by
  funext z
  unfold cap linkEntry
  by_cases h₁ : N.act k = z <;> by_cases h₂ : N.tgt k = x <;> simp [h₁, h₂, inf_assoc]

/-- The word size is enough for all numbers of the network, and twice as much. -/
structure Room (w M : ℕ) : Prop where
  fits : Fits w (8 * M + 8)

theorem Room.code (h : Room w M) {v : WithTop ℤ} (hv : Bd M v) : Fits w (encodeDist v) :=
  h.fits.of_le (by have := hv.encode_le; omega)

theorem Room.succ (h : Room w M) {v : WithTop ℤ} (hv : Bd M v) : Fits w (encodeDist v + 1) :=
  h.fits.of_le (by have := hv.encode_le; omega)

theorem Room.add (h : Room w M) {u v : WithTop ℤ} (hu : Bd M u) (hv : Bd M v) :
    Fits w (encodeDist u + encodeDist v + 1) :=
  h.fits.of_le (by have := hu.encode_le; have := hv.encode_le; omega)

theorem Room.mono {b : ℕ} (h : Room w M) (hb : b ≤ M) : Room w b := ⟨h.fits.of_le (by omega)⟩

private theorem rowLink_step (h : Holds w ws σ s) (hw : Room w M) (hN : NetBd σ.net M)
    (x : Fin n) (k : Fin m) :
    HT w s (rowLink ((⟨n, m, ws⟩, x), k)) 21 fun _ t => Holds w ws { σ with
      rN := fun z => σ.rN z ⊓ linkEntry σ.net σ.net.lower x z k
      rP := fun z => σ.rP z ⊓ linkEntry σ.net σ.net.upper x z k } t := by
  have hl := hw.succ (hN.lower k); have hu := hw.succ (hN.upper k)
  have hl' := hw.code (bd_neg (hN.lower k)); have hu' := hw.code (bd_neg (hN.upper k))
  unfold rowLink
  refine rd (h.lt_act k) (h.act k) <| rd (h.lt_tgt k) (h.tgt k) <| rd (h.lt_low k) (h.low k) <|
    rd (h.lt_upp k) (h.upp k) <| rd (h.lt_wait x k) (h.wait x k) ?_
  simp only [Fin.val_inj]
  simp only [← cap_link]
  have W := fun {σ' : St n m} {s'} (h' : Holds w ws σ' s') =>
    linkWait_triple h' (σ.net.act k) (hw.code (hN.wait x k)) hl hu hl' hu'
  have E := fun {σ' : St n m} {s'} (h' : Holds w ws σ' s') =>
    linkEnd_triple h' (σ.net.act k) hl hu hl' hu'
  have S := linkStart_triple h (σ.net.tgt k) (hw.code (hN.lower k)) (hw.code (hN.upper k))
  split_ifs with h₁ h₂ h₂
  · refine (cl S fun _ _ h₃ => cl (E h₃) fun _ _ h₄ => (W h₄).mono (by omega) fun _ _ h₅ =>
      h₅.cast ?_)
    congr 1 <;> funext z <;> simp only [cap, h₁, h₂, true_and]
  · refine (cl S fun _ _ h₃ => (W h₃).mono (by omega) fun _ _ h₅ => h₅.cast ?_)
    congr 1 <;> funext z <;> simp only [cap, h₁, h₂, true_and, false_and, ite_false, inf_top_eq]
  · refine (cl (E h) fun _ _ h₄ => (W h₄).mono (by omega) fun _ _ h₅ => h₅.cast ?_)
    congr 1 <;> funext z <;> simp only [cap, h₁, h₂, true_and, false_and, ite_false, inf_top_eq]
  · refine ((W h).mono (by omega) fun _ _ h₅ => h₅.cast ?_)
    congr 1 <;> funext z <;> simp only [cap, h₁, h₂, false_and, ite_false, inf_top_eq]

private theorem rowLink_loop (h : Holds w ws σ s) (hw : Room w M) (hN : NetBd σ.net M)
    (x : Fin n)
    (hr : σ.rN = σ.net.req x) (hr' : σ.rP = σ.net.req x) :
    HT w s (forRangeProg rowLink (⟨n, m, ws⟩, x) m) (21 * m) fun _ t => Holds w ws { σ with
      rN := σ.net.projection σ.net.lower x, rP := σ.net.projection σ.net.upper x } t := by
  refine loop (fun k t => Holds w ws { σ with
    rN := fun z => σ.net.req x z ⊓ pre (linkEntry σ.net σ.net.lower x z) k
    rP := fun z => σ.net.req x z ⊓ pre (linkEntry σ.net σ.net.upper x z) k } t)
    (h.cast (by cases σ; simp_all)) (fun k t ht => ?_) fun t ht => ht.cast ?_
  · refine (rowLink_step ht hw hN x k).mono (by omega) fun _ _ h₁ => h₁.cast ?_
    simp only [pre_succ _ k.isLt, inf_assoc]
  · congr 1 <;> funext z <;> rw [projection_eq]

private theorem rowSign_loop (h : Holds w ws σ s) (h1 : Fits w 1) (x : Fin n) :
    HT w s (forRangeProg rowSign (⟨n, m, ws⟩, x) n) (4 * n) fun _ t => Holds w ws { σ with
      rN := fun z => if σ.rN z < 0 then σ.rN z else ⊤
      rP := fun z => if 0 ≤ σ.rP z then σ.rP z else ⊤ } t := by
  refine loop (fun k t => Holds w ws { σ with
    rN := fun z => if z.val < k then (if σ.rN z < 0 then σ.rN z else ⊤) else σ.rN z
    rP := fun z => if z.val < k then (if 0 ≤ σ.rP z then σ.rP z else ⊤) else σ.rP z } t)
    (by simpa using h) (fun z t ht => ?_) fun t ht => by simpa using ht
  have e₁ := ht.rN z; have e₂ := ht.rP z
  simp only [lt_irrefl, ite_false] at e₁ e₂
  have hf₁ : Fits w (encodeDist (if σ.rN z < 0 then σ.rN z else ⊤)) := by
    split_ifs; exacts [e₁ ▸ ht.fit _, fit_top h1]
  have hf₂ : Fits w (encodeDist (if 0 ≤ σ.rP z then σ.rP z else ⊤)) := by
    split_ifs; exacts [e₂ ▸ ht.fit _, fit_top h1]
  unfold rowSign
  refine rd (ht.lt_rN z) e₁ ?_
  rw [codd_eq]
  refine cl (ht.wr_rN z hf₁) fun _ t₁ h₁ => ?_
  refine rd (v := encodeDist (σ.rP z)) (h₁.lt_rP z) ((h₁.rP z).trans (by simp)) ?_
  rw [ceven_eq]
  refine (h₁.wr_rP z hf₂).mono (by omega) fun _ t₂ h₂ => h₂.cast ?_
  simp only [update_lt (fun z => if σ.rN z < 0 then σ.rN z else ⊤),
    update_lt (fun z => if 0 ≤ σ.rP z then σ.rP z else ⊤)]

/-- The rows of `x` are the negative and the nonnegative entries of the current network. -/
theorem rowProg_triple (h : Holds w ws σ s) (hw : Room w M) (hN : NetBd σ.net M)
    (x : Fin n) :
    HT w s (rowProg ⟨n, m, ws⟩ x) (7 * n + 21 * m + 1) fun _ t => Holds w ws { σ with
      rN := σ.net.negPart x, rP := σ.net.nonnegPart x } t := by
  have h1 : Fits w 1 := hw.fits.of_le (by omega)
  unfold rowProg
  refine rd h.pos rfl ?_
  refine cl (rowReq_loop h x) fun _ _ h₁ => ?_
  refine cl (rowLink_loop h₁ hw hN x rfl rfl) fun _ _ h₂ => ?_
  exact (rowSign_loop h₂ h1 x).mono (by omega) fun _ _ h₃ => h₃
end Cslib.Algorithms.WordRAM.EntryRemoval
