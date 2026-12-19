/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Equiv.Basic
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Elementary Physical Slot Swaps and Swap-Accumulating Iteration

Elementary physical slot transpositions (`PhysSwap`), sequential swap application (`applySwaps`),
`k`-step swap-accumulating iteration (`iterSwaps`), and 2D point-update transposition
(`swap_apply_2d`).
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable

/-- Elementary physical swap between slots `p₁` and `p₂` in the shared `[0, totalItems)` arena. -/
structure PhysSwap where
  /-- First physical slot index in `[0, totalItems)`. -/
  p₁ : ℕ
  /-- Second physical slot index in `[0, totalItems)`. -/
  p₂ : ℕ
  deriving DecidableEq, Repr

namespace PhysSwap

/-- Apply a single physical swap `(p₁ ↔ p₂)` to an arbitrary slot array `arr : ℕ → α`. -/
@[expose] def apply {α : Type*} (sw : PhysSwap) (arr : ℕ → α) : ℕ → α :=
  if sw.p₁ = sw.p₂ then arr
  else Function.update (Function.update arr sw.p₁ (arr sw.p₂)) sw.p₂ (arr sw.p₁)

/-- Reading `sw.p₁` after `sw.apply arr` returns `arr sw.p₂`. -/
@[simp] theorem apply_p₁ {α : Type*} (sw : PhysSwap) (arr : ℕ → α) :
    sw.apply arr sw.p₁ = arr sw.p₂ := by
  simp only [apply]
  grind

/-- Reading `sw.p₂` after `sw.apply arr` returns `arr sw.p₁`. -/
@[simp] theorem apply_p₂ {α : Type*} (sw : PhysSwap) (arr : ℕ → α) :
    sw.apply arr sw.p₂ = arr sw.p₁ := by
  simp only [apply]
  grind

/-- Reading any slot distinct from both `sw.p₁` and `sw.p₂` is unchanged by `sw.apply`. -/
theorem apply_of_ne {α : Type*} (sw : PhysSwap) (arr : ℕ → α) {p : ℕ}
    (h₁ : p ≠ sw.p₁) (h₂ : p ≠ sw.p₂) :
    sw.apply arr p = arr p := by
  simp only [apply]
  grind

/-- Pointwise evaluation of `sw.apply arr` via Mathlib's `Equiv.swap sw.p₁ sw.p₂`. -/
theorem apply_eq_swap {α : Type*} (sw : PhysSwap) (arr : ℕ → α) (p : ℕ) :
    sw.apply arr p = arr (Equiv.swap sw.p₁ sw.p₂ p) := by
  simp only [apply, Equiv.swap_apply_def]
  grind

/-- Swapping `P₁ * K + cur` and `P₂ * K + cur` (`cur < K`) preserves reading
`eff P off * K + off` when `eff₀` is the identity at `cur`, `eff₁` swaps `P₁ ↔ P₂` at `cur`, and
`eff₁ = eff₀` elsewhere. -/
theorem apply_effBlock_slot {α : Type*} {K P₁ P₂ cur P off : ℕ}
    (eff₀ eff₁ : ℕ → ℕ → ℕ) (arr : ℕ → α)
    (hoff : off < K) (hcur : cur < K)
    (heff₀_cur : eff₀ P cur = P)
    (heff₁_cur : eff₁ P cur = if P = P₁ then P₂ else if P = P₂ then P₁ else P)
    (heff_ne : off ≠ cur → eff₁ P off = eff₀ P off) :
    let sw : PhysSwap := ⟨P₁ * K + cur, P₂ * K + cur⟩
    sw.apply arr (eff₁ P off * K + off) = arr (eff₀ P off * K + off) := by
  intro sw
  have hK : 0 < K := Nat.zero_lt_of_lt hcur
  by_cases ho_eq : off = cur
  · rw [ho_eq, heff₁_cur, heff₀_cur]
    split_ifs with h1 h2
    · exact h1 ▸ apply_p₂ sw arr
    · exact h2 ▸ apply_p₁ sw arr
    · exact apply_of_ne sw arr
        (fun h => h1 (Nat.eq_of_mul_eq_mul_right hK (Nat.add_right_cancel h)))
        (fun h => h2 (Nat.eq_of_mul_eq_mul_right hK (Nat.add_right_cancel h)))
  · rw [heff_ne ho_eq]
    have hne (Q : ℕ) (h : eff₀ P off * K + off = Q * K + cur) : False :=
      ho_eq (Nat.eq_of_add_mul_eq hoff hcur (by simpa only [Nat.add_comm] using h)).1
    exact apply_of_ne sw arr (hne P₁) (hne P₂)

end PhysSwap

/-- Apply a list of physical swaps left-to-right to `arr : ℕ → α`. -/
@[expose] def applySwaps {α : Type*} (sws : List PhysSwap) (arr : ℕ → α) : ℕ → α :=
  sws.foldl (fun a sw => sw.apply a) arr

/-- Applying the empty swap list leaves `arr` unchanged. -/
@[simp] theorem applySwaps_nil {α : Type*} (arr : ℕ → α) : applySwaps [] arr = arr := rfl

/-- Applying `sw :: sws` applies `sw` first and then `sws`. -/
@[simp] theorem applySwaps_cons {α : Type*} (sw : PhysSwap) (sws : List PhysSwap) (arr : ℕ → α) :
    applySwaps (sw :: sws) arr = applySwaps sws (sw.apply arr) := rfl

/-- Applying concatenated swap lists composes left-to-right. -/
theorem applySwaps_append {α : Type*} (sws₁ sws₂ : List PhysSwap) (arr : ℕ → α) :
    applySwaps (sws₁ ++ sws₂) arr = applySwaps sws₂ (applySwaps sws₁ arr) :=
  List.foldl_append

/-- Reading a slot disjoint from every swap in `sws` is unchanged by `applySwaps sws`. -/
theorem applySwaps_of_ne {α : Type*} :
    ∀ (sws : List PhysSwap) (arr : ℕ → α) {p : ℕ},
      (∀ sw ∈ sws, p ≠ sw.p₁ ∧ p ≠ sw.p₂) → applySwaps sws arr p = arr p
  | [], _, _, _ => rfl
  | sw :: rest, arr, _, hne =>
    (applySwaps_of_ne rest _ (fun s hs => hne s (List.mem_cons_of_mem _ hs))).trans
      (PhysSwap.apply_of_ne sw arr (hne sw List.mem_cons_self).1 (hne sw List.mem_cons_self).2)

/-- Pointwise agreement on `[0, n)` is preserved by `applySwaps` when swaps lie below `n`. -/
theorem applySwaps_eqOn {α : Type*} {n : ℕ} {f g : ℕ → α} (hfg : ∀ d < n, f d = g d)
    {sws : List PhysSwap} (hsw : ∀ sw ∈ sws, sw.p₁ < n ∧ sw.p₂ < n) {d : ℕ} (hd : d < n) :
    applySwaps sws f d = applySwaps sws g d := by
  induction sws generalizing f g d with
  | nil => exact hfg d hd
  | cons sw rest ih =>
    obtain ⟨h1, h2⟩ := hsw sw List.mem_cons_self
    refine ih (fun j hj => ?_) (fun s hs => hsw s (List.mem_cons_of_mem _ hs)) hd
    simp only [PhysSwap.apply_eq_swap, Equiv.swap_apply_def]
    split_ifs <;> exact hfg _ (by assumption)

/-- Iterate a swap-emitting transition `step` left-to-right `k` times. -/
@[expose] def iterSwaps {σ : Type*} (step : σ → σ × List PhysSwap) : ℕ → σ → σ × List PhysSwap
  | 0, s => (s, [])
  | k + 1, s =>
    let (s₁, sws₁) := step s
    let (s₂, sws₂) := iterSwaps step k s₁
    (s₂, sws₁ ++ sws₂)

/-- Additive loop-composition law for `iterSwaps`. -/
theorem iterSwaps_add {σ : Type*} (step : σ → σ × List PhysSwap) :
    ∀ (k₁ k₂ : ℕ) (s : σ),
      iterSwaps step (k₁ + k₂) s =
        let (s₁, sws₁) := iterSwaps step k₁ s
        let (s₂, sws₂) := iterSwaps step k₂ s₁
        (s₂, sws₁ ++ sws₂)
  | 0, _, _ => by simp only [Nat.zero_add, iterSwaps, List.nil_append]
  | k₁ + 1, k₂, s => by
    rw [Nat.add_right_comm]
    dsimp only [iterSwaps]
    rw [iterSwaps_add step k₁ k₂ (step s).1, List.append_assoc]

/-- Splitting `a + b` iterations of `iterSwaps` composes the resulting states sequentially. -/
theorem iterSwaps_add_fst {σ : Type*} (step : σ → σ × List PhysSwap) :
    ∀ (a b : ℕ) (s : σ),
      (iterSwaps step (a + b) s).1 = (iterSwaps step b (iterSwaps step a s).1).1 :=
  fun a b s => by rw [iterSwaps_add]

/-- Generic `k`-step invariant, metadata, swap-bound, and lookup preservation for `iterSwaps`. -/
theorem iterSwaps_spec.{u, v, w, z, m} {σ : Type v} {ι : Type w} {β : Type z} {μ : Type m}
    (step : σ → σ × List PhysSwap)
    (Inv : σ → ι → Prop) (nextIdx : ι → ι)
    (info : σ → μ) (vl : σ → β → ℕ) (ti : σ → ℕ)
    (vAt : ∀ {α : Type u}, σ → (ℕ → α) → β → ℕ → α)
    (hstep : ∀ {s : σ} {i : ι}, Inv s i →
      let res := step s
      Inv res.1 (nextIdx i) ∧ info res.1 = info s ∧ vl res.1 = vl s ∧ ti res.1 = ti s ∧
      res.2.length ≤ 1 ∧ (∀ sw ∈ res.2, sw.p₁ < ti s ∧ sw.p₂ < ti s) ∧
      (∀ {α : Type u} (arr : ℕ → α) (side : β) (idx : ℕ), idx < vl s side →
        vAt res.1 (applySwaps res.2 arr) side idx = vAt s arr side idx)) :
    ∀ (k : ℕ) {s : σ} {i : ι}, Inv s i →
      let res := iterSwaps step k s
      Inv res.1 (nextIdx^[k] i) ∧ info res.1 = info s ∧ vl res.1 = vl s ∧ ti res.1 = ti s ∧
      res.2.length ≤ k ∧ (∀ sw ∈ res.2, sw.p₁ < ti s ∧ sw.p₂ < ti s) ∧
      (∀ {α : Type u} (arr : ℕ → α) (side : β) (idx : ℕ), idx < vl s side →
        vAt res.1 (applySwaps res.2 arr) side idx = vAt s arr side idx)
  | 0, _, _, hi => ⟨hi, rfl, rfl, rfl, le_rfl, by simp [iterSwaps], fun _ _ _ _ => rfl⟩
  | k + 1, s, i, hi => by
    dsimp only [iterSwaps]
    obtain ⟨hi₁, hps₁, hvl₁, hti₁, hlen₁, hsw₁, hvirt₁⟩ := hstep hi
    obtain ⟨hi₂, hps₂, hvl₂, hti₂, hlen₂, hsw₂, hvirt₂⟩ :=
      iterSwaps_spec step Inv nextIdx info vl ti vAt hstep k hi₁
    refine ⟨by rwa [Function.iterate_succ_apply], hps₂.trans hps₁, hvl₂.trans hvl₁, hti₂.trans hti₁,
      by grind, fun sw hsw => (List.mem_append.mp hsw).elim (hsw₁ sw) (hti₁ ▸ hsw₂ sw),
      fun arr side idx hidx => by
        rw [applySwaps_append, hvirt₂ _ side idx (hvl₁ ▸ hidx), hvirt₁ arr side idx hidx]⟩

/-- Swapping `v₁` and `v₂` at 2D keys `(a₁, b₁)` and `(a₂, b₂)` transposes `v₁ ↔ v₂` at `(i, j)`. -/
theorem swap_apply_2d {ι₁ ι₂ α : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq α]
    {f : ι₁ → ι₂ → α} {a₁ a₂ : ι₁} {b₁ b₂ : ι₂} {v₁ v₂ : α} {i : ι₁} {j : ι₂}
    (hf₁ : f i j = v₁ ↔ i = a₁ ∧ j = b₁) (hf₂ : f i j = v₂ ↔ i = a₂ ∧ j = b₂) :
    let f₁ := Function.update f a₁ (Function.update (f a₁) b₁ v₂)
    Function.update f₁ a₂ (Function.update (f₁ a₂) b₂ v₁) i j =
      if f i j = v₁ then v₂ else if f i j = v₂ then v₁ else f i j := by
  dsimp only
  simp only [Function.update_apply]
  split_ifs <;> grind

end Cslib.DataStructure.WordRAM.Resizable
