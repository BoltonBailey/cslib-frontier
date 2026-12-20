/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.NetworkProg
import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.Cost
import CslibFrontier.Algorithms.WordRAM.ResidualBfs.Semantics
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.ValidProg

/-!
# Split-network semantics, BFS, and minimum-separator correctness

This module proves that `minSepProg` computes a minimum vertex cut in `splitNet` via layered BFS
and unit-capacity flow augmentation on the `(2n + 2)`-vertex split network, and packages
admissibility, memory cost, frame confinement, and correctness into the single framed triple
`minSepProg_spec`.

## Main definitions

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.splitNet`: exact `FlowNetwork` modeled in memory.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.minSepProg_spec`: framed specification
  bundling admissibility, `180 * (n + 1) ^ 4` memory cost, `Set.Ici (flowBase n)` frame, and
  minimum-cut correctness of `minSepProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open SimpleGraph Cslib.Algorithms.WordRAM.ResidualBfs
open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.Lean.IterativeCompression
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

attribute [local wram_arith] octWorkspace splitCount sepBase colBase wBase wListBase digitBase
  guessBase keepBase flipBase flowBase distBase parBase sepOutBase

/-- Vertex-split `FlowNetwork` matching the in-memory `keepBase`/`flipBase`/`wBase` arrays. -/
@[expose] noncomputable def splitNet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) : Network (Fin (splitCount n)) where
  s := ⟨0, by dsimp only [splitCount]; omega⟩
  t := ⟨1, by dsimp only [splitCount]; omega⟩
  cap x y :=
    if x.val = 0 then
      if 2 ≤ y.val ∧ y.val < n + 2 then
        if s.mem (keepBase n + (y.val - 2)) = 1 then n + 1 else 0
      else 0
    else if y.val = 1 then
      if n + 2 ≤ x.val ∧ x.val < splitCount n then
        if s.mem (flipBase n + (x.val - (n + 2))) = 1 then n + 1 else 0
      else 0
    else if 2 ≤ x.val ∧ x.val < n + 2 then
      if y.val = x.val + n then
        if s.mem (wBase n + (x.val - 2)) = 0 then 1 else 0
      else 0
    else if h : n + 2 ≤ x.val ∧ x.val < splitCount n ∧ 2 ≤ y.val ∧ y.val < n + 2 then
      let u : Fin n := ⟨x.val - (n + 2), by dsimp only [splitCount] at h; omega⟩
      let v : Fin n := ⟨y.val - 2, by omega⟩
      if (prefixGraph G m).Adj u v then n + 1 else 0
    else 0

/-- Capacity from the source to `inIdx v` in `splitNet`. -/
theorem splitNet_cap_s_inIdx {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) (v : Fin n) :
    (splitNet G m s).cap (splitNet G m s).s (inIdx v) =
      if s.mem (keepBase n + v.val) = 1 then n + 1 else 0 := by
  unfold splitNet; dsimp only [inIdx]
  rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel]

/-- Capacity from `outIdx v` to the sink in `splitNet`. -/
theorem splitNet_cap_outIdx_t {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) (v : Fin n) :
    (splitNet G m s).cap (outIdx v) (splitNet G m s).t =
      if s.mem (flipBase n + v.val) = 1 then n + 1 else 0 := by
  unfold splitNet; dsimp only [outIdx]
  rw [ite_eq_right (by omega), ite_eq_left rfl,
    ite_eq_left ⟨by omega, by wram_omega⟩,
    show v.val + n + 2 - (n + 2) = v.val by omega]

private theorem splitNet_cap_inIdx_outIdx {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) (v : Fin n) :
    (splitNet G m s).cap (inIdx v) (outIdx v) =
      if s.mem (wBase n + v.val) = 0 then 1 else 0 := by
  unfold splitNet; dsimp only [inIdx, outIdx]
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega), Nat.add_sub_cancel]

/-- Capacity from `outIdx u` to `inIdx v` in `splitNet`. -/
theorem splitNet_cap_outIdx_inIdx {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) (u v : Fin n) :
    (splitNet G m s).cap (outIdx u) (inIdx v) =
      if (prefixGraph G m).Adj u v then n + 1 else 0 := by
  unfold splitNet; dsimp only [outIdx, inIdx]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left (by wram_omega)]
  exact ite_congr
    (congrArg₂ (prefixGraph G m).Adj (Fin.ext (by dsimp only; omega))
      (Fin.ext (by dsimp only; omega)))
    (fun _ => rfl) (fun _ => rfl)

/-- Every positive-capacity arc of `splitNet G m s` is one of the four split-network edge
families: source-to-keep-in, flip-out-to-sink, non-`W` in-to-out (capacity `1`), or
`prefixGraph G m` out-to-in. -/
theorem splitNet_cap_ne_zero {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s : Memory.State} {x y : Fin (splitCount n)}
    (h : (splitNet G m s).cap x y ≠ 0) :
    (x = (splitNet G m s).s ∧ ∃ v : Fin n, y = inIdx v ∧ s.mem (keepBase n + v.val) = 1) ∨
    (∃ v : Fin n, x = outIdx v ∧ y = (splitNet G m s).t ∧ s.mem (flipBase n + v.val) = 1) ∨
    (∃ v : Fin n, x = inIdx v ∧ y = outIdx v ∧ s.mem (wBase n + v.val) = 0 ∧
      (splitNet G m s).cap x y = 1) ∨
    (∃ u v : Fin n, x = outIdx u ∧ y = inIdx v ∧ (prefixGraph G m).Adj u v) := by
  unfold splitNet at h
  dsimp only at h
  by_cases h1 : x.val = 0
  · simp only [h1, ↓reduceIte, ite_ne_right_iff] at h
    exact Or.inl ⟨Fin.ext h1, ⟨y.val - 2, by omega⟩, Fin.ext (by dsimp only [inIdx]; omega), h.2.1⟩
  rw [ite_eq_right h1] at h
  by_cases h2 : y.val = 1
  · simp only [h2, ↓reduceIte, ite_ne_right_iff] at h
    exact Or.inr (Or.inl ⟨⟨x.val - (n + 2), by wram_omega⟩,
      Fin.ext (by dsimp only [outIdx]; omega), Fin.ext h2, h.2.1⟩)
  rw [ite_eq_right h2] at h
  by_cases h3 : 2 ≤ x.val ∧ x.val < n + 2
  · rw [ite_eq_left h3] at h
    simp only [ite_ne_right_iff] at h
    let v : Fin n := ⟨x.val - 2, by omega⟩
    have hx : x = inIdx v := Fin.ext (by dsimp only [inIdx, v]; omega)
    have hy : y = outIdx v := Fin.ext (by dsimp only [outIdx, v]; omega)
    exact Or.inr (Or.inr (Or.inl ⟨v, hx, hy, h.2.1,
      by rw [hx, hy, splitNet_cap_inIdx_outIdx, ite_eq_left h.2.1]⟩))
  rw [ite_eq_right h3] at h
  simp only [dite_ne_right_iff, ite_ne_right_iff] at h
  obtain ⟨h4, h5, _⟩ := h
  exact Or.inr (Or.inr (Or.inr ⟨⟨x.val - (n + 2), by wram_omega⟩, ⟨y.val - 2, by omega⟩,
    Fin.ext (by dsimp only [outIdx]; omega), Fin.ext (by dsimp only [inIdx]; omega), h5⟩))

/-- Any cut whose positive-capacity crossing arcs are unit in-to-out vertex-split edges of
vertices in `A` has capacity at most `A.card`. -/
theorem cutCapacity_le_card_of_inOut {n : ℕ} {N : Network (Fin (splitCount n))}
    {K : Finset (Fin (splitCount n))} {A : Finset (Fin n)}
    (harcs : ∀ x ∈ K, ∀ y ∈ Finset.univ \ K, N.cap x y ≠ 0 →
      ∃ v ∈ A, x = inIdx v ∧ y = outIdx v ∧ N.cap x y ≤ 1) :
    N.cutCapacity K ≤ A.card := by
  have hrow : ∀ x ∈ K,
      (∑ y ∈ Finset.univ \ K, N.cap x y) ≤ if ∃ v ∈ A, x = inIdx v then 1 else 0 := by
    intro x hx
    split_ifs with hex
    · obtain ⟨v, _, rfl⟩ := hex
      calc ∑ y ∈ Finset.univ \ K, N.cap (inIdx v) y
          ≤ ∑ y ∈ Finset.univ \ K, if y = outIdx v then 1 else 0 :=
            Finset.sum_le_sum fun y hy => by
              by_cases h0 : N.cap (inIdx v) y = 0
              · rw [h0]; exact Nat.zero_le _
              · obtain ⟨u, _, hu, rfl, hle⟩ := harcs _ hx y hy h0
                rw [ite_eq_left (congrArg outIdx (inIdx_injective n hu.symm))]
                exact hle
        _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> omega
    · refine le_of_eq (Finset.sum_eq_zero fun y hy => by_contra fun h0 => ?_)
      obtain ⟨v, hv, hx', _⟩ := harcs x hx y hy h0
      exact hex ⟨v, hv, hx'⟩
  calc N.cutCapacity K
      ≤ ∑ x ∈ K, if ∃ v ∈ A, x = inIdx v then 1 else 0 := Finset.sum_le_sum hrow
    _ = (K.filter fun x => ∃ v ∈ A, x = inIdx v).card := by simp
    _ ≤ (A.image (inIdx (n := n))).card :=
        Finset.card_le_card fun x hx => by
          obtain ⟨_, v, hv, rfl⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    _ = A.card := Finset.card_image_of_injective _ (inIdx_injective n)

private theorem splitNet_congr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ)
    {s₁ s₂ : Memory.State} (h : ∀ a < flowBase n, s₁.mem a = s₂.mem a) :
    splitNet G m s₁ = splitNet G m s₂ := by
  unfold splitNet
  congr 1
  funext x y
  dsimp only
  refine ite_congr rfl (fun _ => ite_congr rfl (fun _ => ?_) fun _ => rfl) fun _ =>
    ite_congr rfl (fun _ => ite_congr rfl (fun _ => ?_) fun _ => rfl) fun _ =>
      ite_congr rfl (fun _ => ite_congr rfl (fun _ => ?_) fun _ => rfl) fun _ => rfl
  all_goals rw [h _ (by wram_omega)]

private theorem cap_splitNet_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) (x y : Fin (splitCount n)) :
    (splitNet G m s).cap x y ≤ n + 1 := by
  by_cases h0 : (splitNet G m s).cap x y = 0
  · exact h0 ▸ Nat.zero_le _
  · rcases splitNet_cap_ne_zero h0 with
      ⟨rfl, v, rfl, h1⟩ | ⟨v, rfl, rfl, h1⟩ | ⟨_, _, _, _, h1⟩ | ⟨u, v, rfl, rfl, h1⟩
    · rw [splitNet_cap_s_inIdx, ite_eq_left h1]
    · rw [splitNet_cap_outIdx_t, ite_eq_left h1]
    · rw [h1]; exact Nat.le_add_left 1 n
    · rw [splitNet_cap_outIdx_inIdx, ite_eq_left h1]

private theorem clientResult_readSplitCap {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s : Memory.State} (hG : MatrixLoaded G s) (x y : Fin (splitCount n)) :
    (Memory.spec 0).clientResult s (readSplitCap (((n, m), x.val), y.val)) =
      (splitNet G m s).cap x y ∧
    (Memory.spec 0).clientState s (readSplitCap (((n, m), x.val), y.val)) = s := by
  refine ⟨?_, clientState_readSplitCap _ s⟩
  unfold readSplitCap splitNet
  dsimp only [SplitNetArgs.n, SplitNetArgs.m, SplitNetArgs.arg1]
  simp only [prog_clientResult_ite, clientResult_bind_read, clientResult_pure]
  refine ite_congr rfl (fun _ => rfl) fun _ =>
    ite_congr rfl (fun _ => rfl) fun _ =>
      ite_congr rfl (fun _ => rfl) fun _ => ?_
  by_cases h4 : n + 2 ≤ x.val ∧ x.val < splitCount n ∧ 2 ≤ y.val ∧ y.val < n + 2
  · rw [ite_eq_left h4, dite_eq_left h4]
    let u : Fin n := ⟨x.val - (n + 2), by wram_omega⟩
    let v : Fin n := ⟨y.val - 2, by omega⟩
    have hmem : s.mem (3 + (x.val - (n + 2)) * n + (y.val - 2)) =
        if G.Adj u v then 1 else 0 := hG u v
    rw [hmem]
    by_cases hadj : G.Adj u v <;> by_cases hm : x.val - (n + 2) < m ∧ y.val - 2 < m <;>
      simp only [prefixGraph_adj, u, v, hadj, hm, and_self, and_true, and_false,
        ↓reduceIte, Nat.zero_ne_one]
  · rw [ite_eq_right h4, dite_eq_right h4]

private def FlowStored {n : ℕ} {N : Network (Fin (splitCount n))}
    (f : N.Flow) (s : Memory.State) : Prop :=
  ∀ x y : Fin (splitCount n), s.mem (flowBase n + x.val * splitCount n + y.val) = f x y

private theorem clientResult_readResCap {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s₀ s : Memory.State} (hG : MatrixLoaded G s₀)
    (hlow : ∀ a < flowBase n, s.mem a = s₀.mem a)
    {f : (splitNet G m s₀).Flow} (hf : FlowStored f s) (x y : Fin (splitCount n)) :
    (Memory.spec 0).clientResult s (readResCap (((n, m), x.val), y.val)) = f.resCap x y ∧
      (Memory.spec 0).clientState s (readResCap (((n, m), x.val), y.val)) = s := by
  have hG' : MatrixLoaded G s := hG.congr fun a ha => hlow a (by wram_omega)
  obtain ⟨hcap_r, hcap_s⟩ := clientResult_readSplitCap (m := m) hG' x y
  rw [splitNet_congr G m hlow] at hcap_r
  unfold readResCap
  rw [clientResult_bind, clientState_bind, hcap_r, hcap_s]
  dsimp only [SplitNetArgs.n, SplitNetArgs.arg1]
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
    clientState_bind_read, hf x y, hf y x,
    ite_eq_left ⟨cap_splitNet_le G m s₀ x y, f.le_cap x y,
      (f.le_cap y x).trans (cap_splitNet_le G m s₀ y x)⟩]
  exact ⟨rfl, rfl⟩

private theorem flowAddr_lt_distBase {n a b : ℕ} (ha : a < splitCount n) (hb : b < splitCount n) :
    flowBase n + a * splitCount n + b < distBase n :=
  (Nat.add_assoc (flowBase n) _ _).symm ▸
    Nat.add_lt_add_left (List.mul_add_lt_sq ha hb) (flowBase n)

private theorem bfsProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s₀ s : Memory.State} (hG : MatrixLoaded G s₀)
    (hlow : ∀ a < flowBase n, s.mem a = s₀.mem a)
    (f : (splitNet G m s₀).Flow) (hf : FlowStored f s) :
    let t := (Memory.spec 0).clientState s (bfsProg (n, m))
    (∀ a < distBase n, t.mem a = s.mem a) ∧
      (∀ x : Fin (splitCount n), t.mem (distBase n + x.val) = f.resDist x) ∧
      (∀ x : Fin (splitCount n), 0 < f.resDist x → f.resDist x < splitCount n →
        ∃ u : Fin (splitCount n),
          t.mem (parBase n + x.val) = u.val ∧
          f.resDist u + 1 = f.resDist x ∧
          0 < f.resCap u x) := by
  apply ResidualBfs.search_spec (fun c : ℕ × ℕ => splitCount c.1)
    (fun c => distBase c.1) (fun c => parBase c.1) readResCap
    (c := (n, m)) (N := splitNet G m s₀) f le_rfl
  intro t ht u v
  refine clientResult_readResCap hG (fun a ha => (ht a (by wram_omega)).trans (hlow a ha))
    (fun x y => (ht _ (flowAddr_lt_distBase x.isLt y.isLt)).trans (hf x y)) u v

private theorem pushUnitStep_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s₀ t : Memory.State} (f : (splitNet G m s₀).Flow)
    (parOf : Fin (splitCount n) → Fin (splitCount n))
    (hpar : ∀ x : Fin (splitCount n), 0 < f.resDist x → f.resDist x < splitCount n →
      f.resDist (parOf x) + 1 = f.resDist x ∧ 0 < f.resCap (parOf x) x)
    (cur : Fin (splitCount n)) (hpos : 0 < f.resDist cur) (hlt : f.resDist cur < splitCount n)
    (hpar_val : t.mem (parBase n + cur.val) = (parOf cur).val)
    (hf_fwd : t.mem (flowBase n + (parOf cur).val * splitCount n + cur.val) = f (parOf cur) cur)
    (hf_rev : t.mem (flowBase n + cur.val * splitCount n + (parOf cur).val) = f cur (parOf cur)) :
    (Memory.spec 0).clientResult t (pushUnitStep (n, cur.val)) = (parOf cur).val ∧
      ∀ x y : Fin (splitCount n),
        ((Memory.spec 0).clientState t (pushUnitStep (n, cur.val))).mem
          (flowBase n + x.val * splitCount n + y.val) =
          if (x, y) = (parOf cur, cur) then f x y + (1 - min 1 (f y x))
          else if (y, x) = (parOf cur, cur) then f x y - min 1 (f x y)
          else t.mem (flowBase n + x.val * splitCount n + y.val) := by
  have haddr {a b u v : Fin (splitCount n)} :
      flowBase n + a.val * splitCount n + b.val =
        flowBase n + u.val * splitCount n + v.val ↔ a = u ∧ b = v := by
    simpa only [Nat.add_assoc, Nat.add_right_inj] using
      (List.fin_mul_add_inj (x₁ := a) (y₁ := b) (x₂ := u) (y₂ := v))
  have hne_pc : parOf cur ≠ cur := fun h => by
    have := (hpar cur hpos hlt).1; rw [h] at this; omega
  unfold pushUnitStep
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left cur.isLt,
    clientResult_bind_read, clientState_bind_read, hpar_val, ite_eq_left (parOf cur).isLt,
    clientResult_bind_read, clientState_bind_read, hf_rev]
  by_cases hrev0 : 0 < f cur (parOf cur)
  · rw [ite_eq_left hrev0, clientResult_bind_write, clientState_bind_write, clientState_pure]
    refine ⟨rfl, fun x y => ?_⟩
    dsimp only
    simp only [Function.update_apply, haddr]
    have hmin1 : min 1 (f cur (parOf cur)) = 1 := min_eq_left hrev0
    by_cases h1 : (x, y) = (parOf cur, cur)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rw [ite_eq_right fun h => hne_pc h.1, ite_eq_left rfl, hmin1, Nat.sub_self, add_zero,
        hf_fwd]
    · by_cases h2 : (y, x) = (parOf cur, cur)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right h1, ite_eq_left rfl, hmin1]
      · rw [ite_eq_right fun ⟨hx, hy⟩ => h2 (Prod.ext hy hx), ite_eq_right h1, ite_eq_right h2]
  · have hrev_eq : f cur (parOf cur) = 0 := by omega
    have hf_lt_cap : f (parOf cur) cur ≤ n := by
      have hrc := (hpar cur hpos hlt).2
      have hcap := cap_splitNet_le G m s₀ (parOf cur) cur
      have hf := f.le_cap (parOf cur) cur
      unfold Network.Flow.resCap at hrc; omega
    rw [ite_eq_right hrev0, clientResult_bind_read, clientState_bind_read, hf_fwd,
      ite_eq_left hf_lt_cap, clientResult_bind_write, clientState_bind_write, clientState_pure]
    refine ⟨rfl, fun x y => ?_⟩
    dsimp only
    simp only [Function.update_apply, haddr]
    by_cases h1 : (x, y) = (parOf cur, cur)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, hrev_eq, Nat.min_zero, Nat.sub_zero]
    · by_cases h2 : (y, x) = (parOf cur, cur)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        rw [ite_eq_right fun h => hne_pc h.1.symm, ite_eq_right h1, ite_eq_left rfl, hrev_eq,
          Nat.min_zero, Nat.sub_zero, hf_rev, hrev_eq]
      · rw [ite_eq_right fun ⟨hx, hy⟩ => h1 (Prod.ext hx hy), ite_eq_right h1, ite_eq_right h2]

private theorem splitNet_s_ne_t {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) : (splitNet G m s).s ≠ (splitNet G m s).t := fun h => by
  have := congrArg Fin.val h
  dsimp only [splitNet] at this
  omega

private def midCut (n : ℕ) : Finset (Fin (splitCount n)) :=
  Finset.univ.filter fun x => x.val = 0 ∨ (2 ≤ x.val ∧ x.val < n + 2)

private theorem isCut_midCut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) :
    (splitNet G m s).IsCut (midCut n) := by
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, fun h => ?_⟩
  have h1 := (Finset.mem_filter.mp h).2
  dsimp only [splitNet] at h1
  omega

private theorem cutCapacity_midCut_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (s : Memory.State) :
    (splitNet G m s).cutCapacity (midCut n) ≤ n := by
  refine (cutCapacity_le_card_of_inOut (A := Finset.univ) fun x hx y hy hne => ?_).trans_eq
    (Fintype.card_fin n)
  simp only [midCut, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx hy
  rcases splitNet_cap_ne_zero hne with
    ⟨_, v, rfl, _⟩ | ⟨v, rfl, _, _⟩ | ⟨v, rfl, rfl, _, hcap1⟩ | ⟨u, _, rfl, _, _⟩
  · exact absurd (Or.inr ⟨by dsimp only [inIdx]; omega, by dsimp only [inIdx]; omega⟩) hy
  · dsimp only [outIdx] at hx; omega
  · exact ⟨v, Finset.mem_univ _, rfl, rfl, hcap1.le⟩
  · dsimp only [outIdx] at hx; omega

private theorem augRoundStep_spec {n m r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s st : Memory.State} (hG : MatrixLoaded G s)
    (hst_low : ∀ a < flowBase n, st.mem a = s.mem a)
    {f : (splitNet G m s).Flow} (hf_st : FlowStored f st)
    (hval_or : ¬ f.ResReachable (splitNet G m s).s (splitNet G m s).t ∨ (r : ℤ) ≤ f.value) :
    let N := splitNet G m s
    let t := (Memory.spec 0).clientState st (augRoundStep ((n, m), r))
    (Memory.spec 0).clientResult st (augRoundStep ((n, m), r)) = r + 1 ∧
      (∀ a < flowBase n, t.mem a = s.mem a) ∧
      ∃ f' : N.Flow,
        FlowStored f' t ∧ (¬ f'.ResReachable N.s N.t ∨ ((r + 1 : ℕ) : ℤ) ≤ f'.value) := by
  intro N t
  have hst_ne : N.s ≠ N.t := splitNet_s_ne_t G m s
  set tb := (Memory.spec 0).clientState st (bfsProg (n, m))
  obtain ⟨htb_low, htb_dist, htb_par⟩ := bfsProg_spec hG hst_low f hf_st
  have htb_flow : ∀ a < flowBase n, tb.mem a = s.mem a :=
    fun a ha => (htb_low a (by wram_omega)).trans (hst_low a ha)
  have hf_tb : FlowStored f tb := fun x y =>
    (htb_low _ (flowAddr_lt_distBase x.isLt y.isLt)).trans (hf_st x y)
  have hd1_eq : tb.mem (distBase n + 1) = f.resDist N.t := htb_dist N.t
  dsimp only [t]
  unfold augRoundStep
  dsimp only [GraphStepArgs.n, GraphStepArgs.m]
  rw [clientResult_bind, clientState_bind, clientResult_bind_read, clientState_bind_read]
  by_cases hd1 : tb.mem (distBase n + 1) < splitCount n
  · rw [ite_eq_left hd1, clientResult_bind, clientResult_pure, clientState_bind,
      clientState_pure, hd1_eq]
    have ht_reach : f.ResReachable N.s N.t := by
      rw [← f.resDist_lt_card_iff_resReachable, Fintype.card_fin]
      rwa [← hd1_eq]
    have hr_le : (r : ℤ) ≤ f.value := hval_or.resolve_left (not_not.mpr ht_reach)
    choose! parOf hp_mem hpar using htb_par
    have hd1_lt : f.resDist N.t < splitCount n := by omega
    obtain ⟨hp_head, _, hp_nd, hp_arcs⟩ := buildPath_props f parOf hpar (f.resDist N.t) N.t
      hd1_lt rfl
    have hp_last := buildPath_getLast? parOf (f.resDist N.t) N.t
    let f' := f.augment (buildPath parOf (f.resDist N.t) N.t) hp_nd hp_head hp_last 1 hp_arcs
    obtain ⟨hkeep, hflow⟩ := iterate_augment_spec pushUnitStep n f 1 parOf
      (fun x => parBase n + x.val) (fun x y => flowBase n + x.val * splitCount n + y.val)
      {a | a < flowBase n ∨ distBase n ≤ a} (fun _ => Or.inr (by wram_omega))
      (fun _ _ ha => preservesAt_pushUnitStep ha) hpar
      (fun t' cur hpos hlt hpm hff hfr => pushUnitStep_spec f parOf hpar cur hpos hlt hpm hff hfr)
      (f.resDist N.t) N.t tb hd1_lt rfl hp_mem (fun x y _ => hf_tb x y)
    refine ⟨rfl, fun a ha => (hkeep a (Or.inl ha)).trans (htb_flow a ha), f', fun x y => ?_,
      Or.inr ?_⟩
    · change ((Memory.spec 0).clientState tb
        (iterate pushUnitStep n (f.resDist N.t) N.t.val)).mem _ = f' x y
      rw [hflow x y, hf_tb x y]
      rfl
    · have hval' := f.value_augment hst_ne hp_nd hp_head hp_last 1 hp_arcs
      rw [hval']
      omega
  · rw [ite_eq_right hd1]
    simp only [client_simps]
    refine ⟨trivial, htb_flow, f, hf_tb, Or.inl ?_⟩
    rw [← f.resDist_lt_card_iff_resReachable, Fintype.card_fin, ← hd1_eq]
    exact hd1

private theorem extractSep_spec {n : ℕ} {s s3 : Memory.State}
    {C : Finset (Fin (splitCount n))}
    (hs3_w : ∀ v : Fin n, s3.mem (wBase n + v.val) = s.mem (wBase n + v.val))
    (hdist_le : ∀ x : Fin (splitCount n), s3.mem (distBase n + x.val) ≤ splitCount n)
    (hdist_iff : ∀ x : Fin (splitCount n), s3.mem (distBase n + x.val) < splitCount n ↔ x ∈ C) :
    let X₀ : Finset (Fin n) := Finset.univ.filter fun v =>
      s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C
    let res := (Memory.spec 0).clientResult s3 (iterate extractSepStep n n (0, 0))
    let s4 := (Memory.spec 0).clientState s3 (iterate extractSepStep n n (0, 0))
    (∀ a < sepOutBase n, s4.mem a = s3.mem a) ∧
      (∀ v : Fin n, s4.mem (sepOutBase n + v.val) = if v ∈ X₀ then 1 else 0) ∧
      res.2 = X₀.card := by
  intro X₀ res s4
  obtain ⟨_, hpre_end, hsep_end, hcnt_end⟩ := iterate_fst_inv extractSepStep n n
    (fun k cnt st =>
      (∀ a < sepOutBase n, st.mem a = s3.mem a) ∧
      (∀ v : Fin n, v.val < k → st.mem (sepOutBase n + v.val) = if v ∈ X₀ then 1 else 0) ∧
      cnt = (X₀.filter fun v => v.val < k).card)
    (fun k hk cnt st ⟨hst_pre, hprev, hcnt⟩ => by
      let vFin : Fin n := ⟨k, hk⟩
      have hw_eq : st.mem (wBase n + k) = s.mem (wBase n + k) :=
        (hst_pre _ (by wram_omega)).trans (hs3_w vFin)
      have hdin_eq : st.mem (distBase n + (k + 2)) = s3.mem (distBase n + (inIdx vFin).val) :=
        hst_pre _ (by wram_omega)
      have hdout_eq : st.mem (distBase n + (k + n + 2)) = s3.mem (distBase n + (outIdx vFin).val) :=
        hst_pre _ (by wram_omega)
      have hout_le := hdist_le (outIdx vFin)
      have hpred : (s.mem (wBase n + k) = 0 ∧
          s3.mem (distBase n + (inIdx vFin).val) < splitCount n ∧
          s3.mem (distBase n + (outIdx vFin).val) = splitCount n) ↔ vFin ∈ X₀ := by
        simp only [X₀, Finset.mem_filter, Finset.mem_univ, true_and,
          ← hdist_iff (inIdx vFin), ← hdist_iff (outIdx vFin)]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩⟩
      unfold extractSepStep
      dsimp only [LoopAccArgs.idx, LoopAccArgs.acc]
      simp only [clientResult_bind_read, clientState_bind_read, hw_eq, hdin_eq, hdout_eq, hpred,
        prog_clientResult_ite, prog_clientState_ite, clientResult_bind_write,
        clientState_bind_write, clientResult_pure, clientState_pure]
      by_cases hp : vFin ∈ X₀ <;> simp only [hp, ↓reduceIte]
      all_goals
        refine ⟨trivial,
          fun a ha => (Function.update_of_ne
            (Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right _ _))) _ _).trans (hst_pre a ha),
          (Fin.forall_val_lt_succ hk).mpr ⟨fun u hu =>
            (Function.update_of_ne (Nat.ne_of_lt (Nat.add_lt_add_left hu _)) _ _).trans
              (hprev u hu),
            by simp only [Function.update_self, vFin, hp, ↓reduceIte]⟩,
          by rw [Fin.card_filter_val_lt_succ hk, hcnt]; simp only [vFin, hp, ↓reduceIte, add_zero]⟩)
    0 s3 ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩
  exact ⟨hpre_end, fun v => hsep_end v v.isLt, by
    rwa [Finset.filter_eq_self.mpr fun v _ => v.isLt] at hcnt_end⟩

private theorem minSepProg_functional {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {m : ℕ} {s : Memory.State} (hG : MatrixLoaded G s) :
    let res := (Memory.spec 0).clientResult s (minSepProg (n, m))
    let t := (Memory.spec 0).clientState s (minSepProg (n, m))
    let N := splitNet G m s
    ∃ C : Finset (Fin (splitCount n)),
      N.IsMinCut C ∧
      N.cutCapacity C ≤ n ∧
      (∀ x : Fin (splitCount n), t.mem (distBase n + x.val) < splitCount n ↔ x ∈ C) ∧
      (∀ v : Fin n, t.mem (sepOutBase n + v.val) =
        if s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C then 1 else 0) ∧
      res = (Finset.univ.filter fun v : Fin n => t.mem (sepOutBase n + v.val) = 1).card ∧
      res ≤ N.cutCapacity C := by
  intro res t N
  let M := splitCount n
  have hst_ne : N.s ≠ N.t := splitNet_s_ne_t G m s
  set s1 := (Memory.spec 0).clientState s (fillConstProg (flowBase n) 0 (M * M))
  have hs1 := fillConstProg_state (flowBase n) 0 (M * M) s
  have hf0 : FlowStored (Network.Flow.zero N) s1 := fun x y => by
    have hxy := hs1.1 (x.val * M + y.val) (List.mul_add_lt_sq x.isLt y.isLt)
    rwa [← Nat.add_assoc] at hxy
  obtain ⟨_, hs2_low, f_end, hf_end, hdone_or⟩ := iterate_nat_inv augRoundStep (n, m) n
    (fun r st => (∀ a < flowBase n, st.mem a = s.mem a) ∧
      ∃ f : N.Flow, FlowStored f st ∧ (¬ f.ResReachable N.s N.t ∨ (r : ℤ) ≤ f.value))
    (fun r _ st ⟨hst_low, _, hf_st, hval_or⟩ => augRoundStep_spec hG hst_low hf_st hval_or)
    s1 ⟨fun a ha => hs1.2 a (Or.inl ha), Network.Flow.zero N, hf0, Or.inr (by simp)⟩
  set s2 := (Memory.spec 0).clientState s1 (iterate augRoundStep (n, m) n 0)
  have hno_aug : ¬ ∃ p, f_end.IsAugmentingPath p := by
    rw [f_end.exists_augmentingPath_iff_resReachable]
    refine hdone_or.elim id fun hval_ge hreach => ?_
    obtain ⟨p, hp⟩ := f_end.exists_augmentingPath_iff_resReachable.mpr hreach
    have hlt := f_end.lt_value_augmentByBottleneck hst_ne hp
    have hle_cut := (f_end.augmentByBottleneck p hp).value_le_cutCapacity (isCut_midCut G m s)
    have hcap_mid : N.cutCapacity (midCut n) ≤ n := cutCapacity_midCut_le G m s
    omega
  set s3 := (Memory.spec 0).clientState s2 (bfsProg (n, m))
  obtain ⟨hs3_low, hs3_dist, _⟩ := bfsProg_spec hG hs2_low f_end hf_end
  let C := f_end.reachableCut
  have hmin : N.IsMinCut C :=
    f_end.isMinCut_of_value_eq_cutCapacity (f_end.reachableCut_isCut hno_aug)
      (f_end.value_eq_cutCapacity_reachableCut hno_aug)
  have hdist_iff : ∀ x : Fin M, s3.mem (distBase n + x.val) < M ↔ x ∈ C := fun x => by
    rw [hs3_dist x, f_end.mem_reachableCut_iff, ← f_end.resDist_lt_card_iff_resReachable,
      Fintype.card_fin]
  obtain ⟨hpre_end, hsep_end, hcnt_end⟩ := extractSep_spec
    (fun v => (hs3_low _ (by wram_omega)).trans (hs2_low _ (by wram_omega)))
    (fun x => by rw [hs3_dist]; simpa [Fintype.card_fin] using f_end.resDist_le_card x) hdist_iff
  set s4 := (Memory.spec 0).clientState s3 (iterate extractSepStep n n (0, 0))
  set vc_end := (Memory.spec 0).clientResult s3 (iterate extractSepStep n n (0, 0))
  have hprog : res = vc_end.2 ∧ t = s4 := by
    dsimp only [res, t, minSepProg]
    rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_pure, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_pure]
    exact ⟨rfl, rfl⟩
  let X₀ : Finset (Fin n) := Finset.univ.filter fun v =>
    s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C
  have hX_eq : (Finset.univ.filter fun v : Fin n => s4.mem (sepOutBase n + v.val) = 1) = X₀ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsep_end v]
    by_cases h : s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C <;> simp [X₀, h]
  rw [hprog.1, hprog.2, hX_eq]
  refine ⟨C, hmin, (hmin.2 (midCut n) (isCut_midCut G m s)).trans (cutCapacity_midCut_le G m s),
    fun x => (hpre_end (distBase n + x.val) (by have := x.isLt; wram_omega)).symm ▸ hdist_iff x,
    fun v => by simpa [X₀] using hsep_end v, hcnt_end, ?_⟩
  rw [hcnt_end]
  have hX_sub : X₀.image (inIdx (n := n)) ⊆ C := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hv).2.2.1
  calc X₀.card
      = (X₀.image (inIdx (n := n))).card :=
        (Finset.card_image_of_injective X₀ (inIdx_injective n)).symm
    _ = ∑ _x ∈ X₀.image (inIdx (n := n)), 1 := by simp
    _ ≤ ∑ x ∈ X₀.image (inIdx (n := n)), ∑ y ∈ Finset.univ \ C, N.cap x y := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hw0, _, hout⟩ := (Finset.mem_filter.mp hv).2
        have hcap1 : N.cap (inIdx v) (outIdx v) = 1 := by
          rw [splitNet_cap_inIdx_outIdx, ite_eq_left hw0]
        exact hcap1 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hout⟩)
    _ ≤ N.cutCapacity C := Finset.sum_le_sum_of_subset hX_sub

/-! ### History admissibility and framed specification for `minSepProg` -/

private theorem adjAddr_lt_frontier {n u v F : ℕ} (hu : u < n) (hv : v < n)
    (hF : octWorkspace n ≤ F) : 3 + u * n + v < F := by
  have := List.mul_add_lt_sq hu hv
  wram_omega

private theorem flowAddr_lt_frontier {n a b F : ℕ} (ha : a < splitCount n) (hb : b < splitCount n)
    (hF : octWorkspace n ≤ F) : flowBase n + a * splitCount n + b < F :=
  (flowAddr_lt_distBase ha hb).trans_le (by wram_omega [hF, splitCount_sq n])

private theorem distAddr_lt_frontier {n a F : ℕ} (ha : a < splitCount n)
    (hF : octWorkspace n ≤ F) : distBase n + a < F := by
  wram_omega [hF, splitCount_sq n]

private theorem parAddr_lt_frontier {n a F : ℕ} (ha : a < splitCount n)
    (hF : octWorkspace n ≤ F) : parBase n + a < F := by
  wram_omega [hF, splitCount_sq n]

private theorem fits_of_le_splitCount {w n a : ℕ} (hw : Fits w (octWorkspace n))
    (ha : a ≤ splitCount n) : Fits w a :=
  hw.of_le (by wram_omega)

private theorem validHistory_readSplitCap {w n m x y : ℕ} {s : Memory.State}
    (hfr : octWorkspace n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readSplitCap (((n, m), x), y))) := by
  unfold readSplitCap
  dsimp only [SplitNetArgs.n, SplitNetArgs.m, SplitNetArgs.arg1]
  valid_prog
  all_goals first | wram_omega | exact adjAddr_lt_frontier (by wram_omega) (by omega) hfr

private theorem validHistory_bfsProg {w n m : ℕ} {s : Memory.State}
    (hs : MemReady w n s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (bfsProg (n, m))) := by
  have hw := hs.1.frontier_fits.of_le hs.2
  have hinner {l u v : ℕ} (hl : l < splitCount n) (hu : u < splitCount n) (hv : v < splitCount n)
      {t : Memory.State} (ht : MemReady w n t) :
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (bfsInnerStep ((((n, m), l), u), v))) := by
    unfold bfsInnerStep ResidualBfs.visitNeighbor
    dsimp only [BfsInnerArgs.n, BfsInnerArgs.m, BfsInnerArgs.layer, BfsInnerArgs.u]
    refine validHistory_read_bind (distAddr_lt_frontier hv ht.2) (validHistory_bind_inv ht ?_
      fun _ t3 ht3 => validHistory_ite (fun _ =>
        validHistory_write_bind (distAddr_lt_frontier hv ht3.2)
          (fits_of_le_splitCount hw (by omega))
          (validHistory_write_bind (parAddr_lt_frontier hv ht3.2)
            (fits_of_le_splitCount hw hu.le) (validHistory_pure _ _ _)))
        fun _ => validHistory_pure _ _ _)
    unfold readResCap
    dsimp only [SplitNetArgs.n, SplitNetArgs.arg1]
    exact validHistory_bind_inv ht (validHistory_readSplitCap ht.2) fun _ t3 ht3 =>
      validHistory_read_bind (flowAddr_lt_frontier hu hv ht3.2)
        (validHistory_read_bind (flowAddr_lt_frontier hv hu ht3.2)
          (validHistory_ite (fun _ => validHistory_pure _ _ _) fun _ => validHistory_pure _ _ _))
  have hmid {l u : ℕ} (hl : l < splitCount n) (hu : u < splitCount n) {t : Memory.State}
      (ht : MemReady w n t) :
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (bfsMidStep (((n, m), l), u))) := by
    unfold bfsMidStep ResidualBfs.visitVertex
    dsimp only [SplitNetArgs.n, SplitNetArgs.m, SplitNetArgs.arg1]
    exact validHistory_read_bind (distAddr_lt_frontier hu ht.2)
      (validHistory_ite (fun _ =>
        validHistory_iterate_nat_bind ht (fun v hv t' ht' =>
          ⟨hinner hl hu hv ht', clientResult_bfsInnerStep _ t'⟩)
          fun _ _ _ => validHistory_pure _ _ _) fun _ => validHistory_pure _ _ _)
  unfold bfsProg ResidualBfs.search
  dsimp only
  generalize hL : splitCount n - 1 = L
  refine validHistory_bind_inv hs
    (validHistory_fillConstProg hs.1 (by wram_omega [hs.2, splitCount_sq n])
      (fits_of_le_splitCount hw le_rfl))
    fun _ s1 hs1 => validHistory_write_bind (distAddr_lt_frontier (by wram_omega) hs1.2)
      (fits_zero w) (validHistory_write_bind (parAddr_lt_frontier (by wram_omega) hs1.2)
        (fits_zero w) (validHistory_iterate_nat_bind
          (memReady_write (memReady_write hs1 _ 0 (fits_zero w)) _ 0 (fits_zero w))
          (fun l hl t ht => ⟨by
            unfold bfsLayerStep ResidualBfs.visitLayer
            dsimp only [GraphStepArgs.n, GraphStepArgs.m]
            exact validHistory_read_bind (by wram_omega [ht.2])
              (validHistory_iterate_nat_bind ht (fun u hu t' ht' =>
                ⟨hmid (by omega) hu ht', clientResult_bfsMidStep _ t'⟩)
                fun _ _ _ => validHistory_pure _ _ _), by
            unfold bfsLayerStep ResidualBfs.visitLayer
            simp only [client_simps]⟩)
          fun _ _ _ => validHistory_pure _ _ _))

private theorem validHistory_minSepProg {w n m : ℕ} {s : Memory.State}
    (hs : MemReady w n s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (minSepProg (n, m))) := by
  have hw := hs.1.frontier_fits.of_le hs.2
  have hpush (cur : ℕ) (t : Memory.State) (ht : MemReady w n t) :
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (pushUnitStep (n, cur))) := by
    unfold pushUnitStep
    dsimp only
    exact validHistory_read_bind (by wram_omega [ht.2])
      (validHistory_ite (fun hcur =>
        validHistory_read_bind (parAddr_lt_frontier hcur ht.2)
          (validHistory_ite (fun hu =>
            validHistory_read_bind (flowAddr_lt_frontier hcur hu ht.2)
              (validHistory_ite
                (fun _ => validHistory_write_bind (flowAddr_lt_frontier hcur hu ht.2)
                  ((ht.1.mem_fits _).of_le (Nat.sub_le _ _)) (validHistory_pure _ _ _))
                (fun _ => validHistory_read_bind (flowAddr_lt_frontier hu hcur ht.2)
                  (validHistory_ite
                    (fun _ => validHistory_write_bind (flowAddr_lt_frontier hu hcur ht.2)
                      (fits_of_le_splitCount hw (by wram_omega)) (validHistory_pure _ _ _))
                    fun _ => validHistory_pure _ _ _))))
            fun _ => validHistory_pure _ _ _))
        fun _ => validHistory_pure _ _ _)
  unfold minSepProg
  dsimp only
  refine validHistory_bind_inv hs
    (validHistory_fillConstProg hs.1 (by wram_omega [hs.2, splitCount_sq n]) (fits_zero w))
    fun _ s1 hs1 => validHistory_bind_inv hs1
      (validHistory_iterate_inv (MemReady w n) augRoundStep (n, m) (fun r t ht => ?_) n 0 hs1)
      fun _ s2 hs2 => validHistory_bind_inv hs2 (validHistory_bfsProg hs2) fun _ s3 hs3 =>
        validHistory_bind_inv hs3 (validHistory_iterate_fst (Inv := MemReady w n) n 0 0
          (fun k hk vc t ht => ⟨?_, (clientResult_extractSepStep (n, (k, vc)) t).1⟩) hs3)
          fun _ _ _ => validHistory_pure _ _ _
  · unfold augRoundStep
    dsimp only [GraphStepArgs.n, GraphStepArgs.m]
    exact validHistory_bind_inv ht (validHistory_bfsProg ht) fun _ t1 ht1 =>
      validHistory_read_bind (distAddr_lt_frontier (by wram_omega) ht1.2)
        (validHistory_ite
          (fun _ => validHistory_bind_inv ht1
            (validHistory_iterate_inv (MemReady w n) pushUnitStep n hpush _ 1 ht1)
            fun _ _ _ => validHistory_pure _ _ _)
          fun _ => validHistory_pure _ _ _)
  · unfold extractSepStep
    dsimp only [LoopAccArgs.idx, LoopAccArgs.acc]
    have hsep_lt : sepOutBase n + k < t.frontier := by wram_omega [ht.2, splitCount_sq n]
    exact validHistory_read_bind (by wram_omega [ht.2])
      (validHistory_read_bind (distAddr_lt_frontier (by wram_omega) ht.2)
        (validHistory_read_bind (distAddr_lt_frontier (by wram_omega) ht.2)
          (validHistory_ite
            (fun _ => validHistory_write_bind hsep_lt (hw.of_le (by wram_omega))
              (validHistory_pure _ _ _))
            (fun _ => validHistory_write_bind hsep_lt (fits_zero w) (validHistory_pure _ _ _)))))

/-- Framed specification for `minSepProg`: bundles admissibility, `180 * (n + 1) ^ 4` memory
cost, modification confined to `Set.Ici (flowBase n)`, and minimum-cut correctness. -/
theorem minSepProg_spec {w n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Memory.State} (hs : MemReady w n s)
    (hG : MatrixLoaded G s) :
    let N := splitNet G m s
    Memory.FramedTriple w s (minSepProg (n, m)) (180 * (n + 1) ^ 4)
      (Set.Ici (flowBase n)) fun res t =>
      ∃ C : Finset (Fin (splitCount n)),
        N.IsMinCut C ∧
        N.cutCapacity C ≤ n ∧
        (∀ x : Fin (splitCount n), t.mem (distBase n + x.val) < splitCount n ↔ x ∈ C) ∧
        (∀ v : Fin n, t.mem (sepOutBase n + v.val) =
          if s.mem (wBase n + v.val) = 0 ∧ inIdx v ∈ C ∧ outIdx v ∉ C then 1 else 0) ∧
        res = (Finset.univ.filter fun v : Fin n => t.mem (sepOutBase n + v.val) = 1).card ∧
        res ≤ N.cutCapacity C :=
  framedTriple_iff_realization.mpr
    ⟨validHistory_minSepProg hs, memoryCost_minSepProg_le (n, m) s,
      ⟨Memory.frontier_le_clientState (w := 0) s _,
        fun a _ haS => preservesAt_minSepProg (by region_omega) s⟩,
      minSepProg_functional (m := m) hG⟩

end Cslib.Algorithms.WordRAM.OddCycleTransversal
