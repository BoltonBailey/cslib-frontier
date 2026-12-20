/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.LeafSubroutines
import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.MinSep
import CslibFrontier.Computability.WordRAM.Realization.Backend
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith

/-!
# Soundness, completeness, and framed specification of `leafProg` and `compressProg`

This module combines `MinSep` and `LeafSubroutines` into single-pass `Memory.FramedTriple`
specifications for `leafProg`, `incOdomProg`, `guessStep`, and `compressProg`.

## Main definitions

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.OctStateAt`: inductive invariant on `sepBase` and
  `colBase` for `prefixGraph G m`.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.compressProg_spec`: single-pass framed
  specification bundling admissibility, `215 * 3 ^ L * (n + 1) ^ 4` memory cost, region framing,
  soundness, and completeness for `compressProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open SimpleGraph Cslib.ForMathlib.SimpleGraph Cslib.ForMathlib.SimpleGraph.OddCycleTransversal
open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.Lean.IterativeCompression
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local wram_arith] octWorkspace splitCount sepBase colBase wBase wListBase digitBase
  guessBase keepBase flipBase flowBase distBase parBase sepOutBase

/-- Invariant asserting a valid transversal of `prefixGraph G m` of size `≤ k` at `sepBase` and
proper `2`-colouring off it at `colBase`. -/
@[expose] def OctStateAt {n : ℕ} (G : SimpleGraph (Fin n)) (m k : ℕ) (t : Memory.State) : Prop :=
  (∀ v : Fin n, t.mem (sepBase n + v.val) ≤ 1 ∧ t.mem (colBase n + v.val) ≤ 1) ∧
    let S := Finset.univ.filter fun v : Fin n => t.mem (sepBase n + v.val) = 1
    S.card ≤ k ∧
      ∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ S → v ∉ S →
        (t.mem (colBase n + u.val) == 1) ≠ (t.mem (colBase n + v.val) == 1)

theorem OctStateAt.congr {n : ℕ} {G : SimpleGraph (Fin n)} {m k : ℕ}
    {s₁ s₂ : Memory.State} (h : OctStateAt G m k s₁)
    (heq : ∀ a, sepBase n ≤ a → a < wBase n → s₂.mem a = s₁.mem a) :
    OctStateAt G m k s₂ := by
  have hsep : ∀ v : Fin n, s₂.mem (sepBase n + v.val) = s₁.mem (sepBase n + v.val) :=
    fun v => heq _ (by omega) (by wram_omega)
  have hcol : ∀ v : Fin n, s₂.mem (colBase n + v.val) = s₁.mem (colBase n + v.val) :=
    fun v => heq _ (by wram_omega) (by wram_omega)
  have hS : (Finset.univ.filter fun v : Fin n => s₂.mem (sepBase n + v.val) = 1) =
      (Finset.univ.filter fun v : Fin n => s₁.mem (sepBase n + v.val) = 1) := by
    ext v
    simp [hsep v]
  refine ⟨fun v => ⟨(hsep v).trans_le (h.1 v).1, (hcol v).trans_le (h.1 v).2⟩, ?_⟩
  dsimp only
  rw [hS]
  exact ⟨h.2.1, fun u v hadj hu hv => by rw [hcol u, hcol v]; exact h.2.2 u v hadj hu hv⟩

/-! ### Graph-cut soundness and completeness bridges -/

private theorem cap_lt_succ_of_cutCapacity_le {n : ℕ} {N : Network (Fin (splitCount n))}
    {C : Finset (Fin (splitCount n))} (hcap : N.cutCapacity C ≤ n)
    {x y : Fin (splitCount n)} (hx : x ∈ C) (hy : y ∉ C) :
    N.cap x y < n + 1 := by
  have h1 : N.cap x y ≤ ∑ z ∈ Finset.univ \ C, N.cap x z :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩)
  have h2 : ∑ z ∈ Finset.univ \ C, N.cap x z ≤ N.cutCapacity C :=
    Finset.single_le_sum (f := fun u => ∑ z ∈ Finset.univ \ C, N.cap u z)
      (fun _ _ => Nat.zero_le _) hx
  omega

/-- Soundness of committing a minimum cut `C` of `splitNet G m s3`: when `|D| + |X| ≤ k` and the
guessed colouring `σ` is proper on `W \ D`, the committed `sepBase`/`colBase` satisfy
`OctStateAt G m k`. -/
private theorem octStateAt_of_minCut {n k m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset D X : Finset (Fin n)} {c₀ σ : Fin n → Bool} {s3 t : Memory.State}
    {C : Finset (Fin (splitCount n))}
    (hmin : (splitNet G m s3).IsMinCut C) (hcapC : (splitNet G m s3).cutCapacity C ≤ n)
    (hkeep : ∀ v : Fin n, s3.mem (keepBase n + v.val) = 1 ↔
      v ∈ keepTerminals (prefixGraph G m) (Wset : Set (Fin n)) (D : Set (Fin n)) σ c₀)
    (hflip : ∀ v : Fin n, s3.mem (flipBase n + v.val) = 1 ↔
      v ∈ flipTerminals (prefixGraph G m) (Wset : Set (Fin n)) (D : Set (Fin n)) σ c₀)
    (hX_iff : ∀ v : Fin n, v ∈ X ↔ v ∉ Wset ∧ inIdx v ∈ C ∧ outIdx v ∉ C)
    (hsum : D.card + X.card ≤ k)
    (hc₀_prop : ∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ Wset → v ∉ Wset → c₀ u ≠ c₀ v)
    (hprop : ∀ u ∈ Wset, ∀ v ∈ Wset, (prefixGraph G m).Adj u v → u ∉ D → v ∉ D → σ u ≠ σ v)
    (hsep : ∀ v : Fin n, t.mem (sepBase n + v.val) = if v ∈ D ∪ X then 1 else 0)
    (hcol01 : ∀ v : Fin n, t.mem (colBase n + v.val) ≤ 1)
    (hcW : ∀ v ∈ Wset, (t.mem (colBase n + v.val) == 1) = σ v)
    (hcW' : ∀ v : Fin n, v ∉ Wset →
      (t.mem (colBase n + v.val) == 1) = (c₀ v == decide (outIdx v ∈ C))) :
    OctStateAt G m k t := by
  have hS : (Finset.univ.filter fun v : Fin n => t.mem (sepBase n + v.val) = 1) = D ∪ X := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsep v]
    by_cases h : v ∈ D ∪ X <;> simp [h]
  refine ⟨fun v => ⟨by rw [hsep v]; split_ifs <;> decide, hcol01 v⟩, ?_⟩
  dsimp only
  rw [hS]
  refine ⟨(Finset.card_union_le D X).trans hsum, ?_⟩
  let side : Fin n → Bool := fun v => decide (outIdx v ∈ C)
  have hside_edges : ∀ ⦃u v : Fin n⦄, (prefixGraph G m).Adj u v →
      u ∉ (Wset : Set (Fin n)) → v ∉ (Wset : Set (Fin n)) →
      u ∉ (X : Set (Fin n)) → v ∉ (X : Set (Fin n)) → side u = side v := by
    have hdir : ∀ ⦃u v : Fin n⦄, (prefixGraph G m).Adj u v →
        u ∉ Wset → v ∉ Wset → v ∉ X → outIdx u ∈ C → outIdx v ∈ C := by
      intro u v hadj _ hvW hvX hout_u
      have hcap_uv : (splitNet G m s3).cap (outIdx u) (inIdx v) = n + 1 := by
        rw [splitNet_cap_outIdx_inIdx, ite_eq_left hadj]
      have hin_v : inIdx v ∈ C := by_contra fun hnin =>
        (cap_lt_succ_of_cutCapacity_le hcapC hout_u hnin).ne hcap_uv
      exact by_contra fun hnout => hvX ((hX_iff v).mpr ⟨hvW, hin_v, hnout⟩)
    intro u v hadj huW hvW huX hvX
    exact decide_eq_decide.mpr ⟨hdir hadj huW hvW hvX, hdir hadj.symm hvW huW huX⟩
  have hkeep_side : ∀ v ∈ keepTerminals (prefixGraph G m) (Wset : Set (Fin n))
      (D : Set (Fin n)) σ c₀, v ∉ (X : Set (Fin n)) → side v = true := by
    intro v hv hvX
    have hcap_0v : (splitNet G m s3).cap (splitNet G m s3).s (inIdx v) = n + 1 := by
      rw [splitNet_cap_s_inIdx, ite_eq_left ((hkeep v).mpr hv)]
    have hin_v : inIdx v ∈ C := by_contra fun hnin =>
      (cap_lt_succ_of_cutCapacity_le hcapC hmin.1.1 hnin).ne hcap_0v
    exact decide_eq_true (by_contra fun hnout =>
      hvX ((hX_iff v).mpr ⟨(mem_keepTerminals.mp hv).1, hin_v, hnout⟩))
  have hflip_side : ∀ v ∈ flipTerminals (prefixGraph G m) (Wset : Set (Fin n))
      (D : Set (Fin n)) σ c₀, v ∉ (X : Set (Fin n)) → side v = false := by
    intro v hv _
    have hcap_v1 : (splitNet G m s3).cap (outIdx v) (splitNet G m s3).t = n + 1 := by
      rw [splitNet_cap_outIdx_t, ite_eq_left ((hflip v).mpr hv)]
    exact decide_eq_false fun hout =>
      (cap_lt_succ_of_cutCapacity_le hcapC hout hmin.1.2).ne hcap_v1
  have hproper := proper_of_side (G := prefixGraph G m)
    (W := (Wset : Set (Fin n))) (D := (D : Set (Fin n))) (X := (X : Set (Fin n)))
    (c₀ := c₀) (σ := σ) (side := side) (c := fun v => t.mem (colBase n + v.val) == 1)
    (fun u v hadj hu hv => hc₀_prop u v hadj hu hv)
    (fun u v hadj hu hv huD hvD => hprop u hu v hv hadj huD hvD)
    hside_edges hkeep_side hflip_side hcW hcW'
  intro u v hadj hu hv
  exact hproper hadj (by simpa [Finset.coe_union] using hu) (by simpa [Finset.coe_union] using hv)

/-- Completeness bridge: any valid OCT `(T, cT)` of `prefixGraph G m` whose restriction to `Wset`
matches `(D, σ)` induces a split-network cut of capacity at most `|T \ Wset|`. -/
private theorem cutCapacity_le_sdiff_of_sol {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset T : Finset (Fin n)} {c₀ σ cT : Fin n → Bool} {s3 : Memory.State}
    {C : Finset (Fin (splitCount n))}
    (hmin : (splitNet G m s3).IsMinCut C)
    (hw_mem : ∀ v : Fin n, s3.mem (wBase n + v.val) = if v ∈ Wset then 1 else 0)
    (hkeep : ∀ v : Fin n, s3.mem (keepBase n + v.val) = 1 ↔
      v ∈ keepTerminals (prefixGraph G m) (Wset : Set (Fin n))
        ((T ∩ Wset : Finset (Fin n)) : Set (Fin n)) σ c₀)
    (hflip : ∀ v : Fin n, s3.mem (flipBase n + v.val) = 1 ↔
      v ∈ flipTerminals (prefixGraph G m) (Wset : Set (Fin n))
        ((T ∩ Wset : Finset (Fin n)) : Set (Fin n)) σ c₀)
    (hσ_T : ∀ w ∈ Wset, w ∉ T → σ w = cT w)
    (hc₀_prop : ∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ Wset → v ∉ Wset → c₀ u ≠ c₀ v)
    (hcT : ∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ T → v ∉ T → cT u ≠ cT v) :
    (splitNet G m s3).cutCapacity C ≤ (T \ Wset).card := by
  let N := splitNet G m s3
  let K : Finset (Fin (splitCount n)) := Finset.univ.filter fun x =>
    x.val = 0 ∨
      (∃ v : Fin n, x = inIdx v ∧ (v ∈ Wset ∨ v ∈ T ∨ cT v = c₀ v)) ∨
      (∃ v : Fin n, x = outIdx v ∧ v ∉ Wset ∧ v ∉ T ∧ cT v = c₀ v)
  have hval_in (v : Fin n) : (inIdx v).val = v.val + 2 := rfl
  have hval_out (v : Fin n) : (outIdx v).val = v.val + n + 2 := rfl
  have hK_in (v : Fin n) : inIdx v ∈ K ↔ v ∈ Wset ∨ v ∈ T ∨ cT v = c₀ v := by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inl ⟨v, rfl, h⟩)⟩
    rcases h with h0 | ⟨u, hu, hup⟩ | ⟨u, hu, _⟩
    · wram_omega [hval_in v]
    · exact inIdx_injective n hu ▸ hup
    · wram_omega [congrArg Fin.val hu, hval_in v, hval_out u]
  have hK_out (v : Fin n) : outIdx v ∈ K ↔ v ∉ Wset ∧ v ∉ T ∧ cT v = c₀ v := by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inr ⟨v, rfl, h⟩)⟩
    rcases h with h0 | ⟨u, hu, _⟩ | ⟨u, hu, hup⟩
    · wram_omega [hval_out v]
    · wram_omega [congrArg Fin.val hu, hval_out v, hval_in u]
    · exact (Fin.ext (by wram_omega [congrArg Fin.val hu, hval_out v, hval_out u]) : v = u) ▸ hup
  have hK_cut : N.IsCut K := by
    refine ⟨by simp [K, N, splitNet], fun h1K => ?_⟩
    obtain ⟨_, h1_or⟩ := Finset.mem_filter.mp h1K
    have ht : N.t.val = 1 := rfl
    rcases h1_or with h | ⟨v, hv, _⟩ | ⟨v, hv, _⟩
    · omega
    · wram_omega [congrArg Fin.val hv, hval_in v]
    · wram_omega [congrArg Fin.val hv, hval_out v]
  refine (hmin.2 K hK_cut).trans (cutCapacity_le_card_of_inOut fun x hx y hy hne => ?_)
  have hyK : y ∉ K := (Finset.mem_sdiff.mp hy).2
  rcases splitNet_cap_ne_zero hne with
    ⟨_, v, rfl, hk1⟩ | ⟨v, rfl, _, hf1⟩ | ⟨v, rfl, rfl, hw0, hcap1⟩ | ⟨u, v, rfl, rfl, hadj⟩
  · exfalso
    obtain ⟨_, w, hwW, hwD, hadj, hne'⟩ := mem_keepTerminals.mp ((hkeep v).mp hk1)
    have hwT : w ∉ T := fun h => hwD (Finset.mem_inter.mpr ⟨h, hwW⟩)
    rw [hσ_T w hwW hwT] at hne'
    by_cases hvT : v ∈ T
    · exact hyK ((hK_in v).mpr (Or.inr (Or.inl hvT)))
    · have hc_ne := hcT w v hadj hwT hvT
      change cT w ≠ c₀ v at hne'
      exact hyK ((hK_in v).mpr (Or.inr (Or.inr (by
        revert hne' hc_ne
        cases cT w <;> cases cT v <;> cases c₀ v <;> decide))))
  · exfalso
    obtain ⟨_, w, hwW, hwD, hadj, heq⟩ := mem_flipTerminals.mp ((hflip v).mp hf1)
    have hwT : w ∉ T := fun h => hwD (Finset.mem_inter.mpr ⟨h, hwW⟩)
    obtain ⟨_, hvT, hcv⟩ := (hK_out v).mp hx
    rw [hσ_T w hwW hwT] at heq
    exact hcT w v hadj hwT hvT (heq.trans hcv.symm)
  · have hvW : v ∉ Wset := by
      rw [hw_mem v] at hw0
      by_cases h : v ∈ Wset <;> simp [h] at hw0 ⊢
    have hvT : v ∈ T := by
      rcases (hK_in v).mp hx with hW' | hT' | hc_eq
      · exact absurd hW' hvW
      · exact hT'
      · exact by_contra fun hvT' => hyK ((hK_out v).mpr ⟨hvW, hvT', hc_eq⟩)
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hvT, hvW⟩, rfl, rfl, hcap1.le⟩
  · exfalso
    obtain ⟨huW, huT, hcu⟩ := (hK_out u).mp hx
    have hvW : v ∉ Wset := fun h => hyK ((hK_in v).mpr (Or.inl h))
    have hvT : v ∉ T := fun h => hyK ((hK_in v).mpr (Or.inr (Or.inl h)))
    have hc0_ne := hc₀_prop u v hadj huW hvW
    have hcT_ne := hcT u v hadj huT hvT
    exact hyK ((hK_in v).mpr (Or.inr (Or.inr (by
      revert hcu hc0_ne hcT_ne
      cases cT u <;> cases c₀ u <;> cases cT v <;> cases c₀ v <;> decide))))

/-! ### Single-pass framed specification for `leafProg` and `incOdomProg` -/

private theorem unpack_matches_sol {n L : ℕ} {Wset T : Finset (Fin n)} {cT : Fin n → Bool}
    {s s1 : Memory.State} (hW : WListSpec Wset L s)
    (hg_eq : ∀ j : Fin L,
      s1.mem (guessBase n + s.mem (wListBase n + j.val)) = s.mem (digitBase n + j.val))
    (hdig_T : ∀ j : Fin L, s.mem (digitBase n + j.val) =
      if (⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ : Fin n) ∈ T then 0
      else if cT ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ then 2 else 1) :
    delSet Wset s1 = T ∩ Wset ∧ ∀ w ∈ Wset, w ∉ T → guessCol n s1 w = cT w := by
  have hgw (w : Fin n) (hwW : w ∈ Wset) :
      s1.mem (guessBase n + w.val) = if w ∈ T then 0 else if cT w then 2 else 1 := by
    obtain ⟨j, hj⟩ := (hW.mem_iff_exists w).mp hwW
    rw [← hj, hg_eq j, hdig_T j, (Fin.ext hj : (⟨s.mem (wListBase n + j.val), _⟩ : Fin n) = w)]
  refine ⟨?_, fun w hwW hwT => by
    unfold guessCol
    rw [hgw w hwW, ite_eq_right hwT]
    cases cT w <;> rfl⟩
  ext w
  simp only [delSet, Finset.mem_filter, Finset.mem_inter]
  refine ⟨fun ⟨hwW, hg0⟩ => ⟨by_contra fun hwT => ?_, hwW⟩,
    fun ⟨hwT, hwW⟩ => ⟨hwW, by rw [hgw w hwW, ite_eq_left hwT]⟩⟩
  rw [hgw w hwW, ite_eq_right hwT] at hg0
  split_ifs at hg0

private theorem leafProg_spec {w n k m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s : Memory.State} (hs : MemReady w n s)
    (hG : MatrixLoaded G s) (hW : WListSpec Wset L s)
    (hdig : ∀ j < L, s.mem (digitBase n + j) ≤ 2)
    (hcol01 : ∀ v : Fin n, s.mem (colBase n + v.val) ≤ 1)
    (hc₀_prop : ∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ Wset → v ∉ Wset →
      (s.mem (colBase n + u.val) == 1) ≠ (s.mem (colBase n + v.val) == 1)) :
    Memory.FramedTriple w s (leafProg (((n, k), m), L)) (210 * (n + 1) ^ 4)
      (Set.Ico (sepBase n) (wBase n) ∪ Set.Ici (guessBase n))
      fun res t =>
        res ≤ 1 ∧
        (res = 0 → ∀ a < guessBase n, t.mem a = s.mem a) ∧
        (res = 1 → OctStateAt G m k t) ∧
        (∀ (T : Finset (Fin n)) (cT : Fin n → Bool),
          T.card ≤ k →
          (∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ T → v ∉ T → cT u ≠ cT v) →
          (∀ j : Fin L, s.mem (digitBase n + j.val) =
            if (⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ : Fin n) ∈ T then 0
            else if cT ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ then 2 else 1) →
          res = 1) := by
  have hL_le := hW.card_le_n
  have hp1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  let c₀ : Fin n → Bool := fun v => s.mem (colBase n + v.val) == 1
  unfold leafProg
  dsimp only [CompressCfg.n, CompressCfg.k, CompressCfg.m]
  refine (oct_call hs
    (c₂ := 6 * (n + 1) ^ 2 + (8 * (n + 1) ^ 2 + (180 * (n + 1) ^ 4 + (2 * (n + 1) + 8 * (n + 1)))))
    (unpackGuessProg_spec hs hW hdig) (by region_omega)
    fun _ s1 hs1 ⟨hg_eq, _, hg_le⟩ hm1 => ?_).mono (by omega) fun _ _ => id
  have hs1_low : ∀ a < guessBase n, s1.mem a = s.mem a :=
    fun a ha => hm1.2 a (by have := hs.2; wram_omega) (by region_omega)
  have hG1 : MatrixLoaded G s1 := hG.of_modifies hs.2 hm1 fun a ha => by region_omega
  have hW1 : WListSpec Wset L s1 := hW.of_modifies hs.2 hm1 fun a ha1 ha2 => by region_omega
  have hg_eq1 : ∀ j : Fin L,
      s1.mem (guessBase n + s1.mem (wListBase n + j.val)) = s1.mem (digitBase n + j.val) :=
    fun j => by
      rw [hs1_low (wListBase n + j.val) (by wram_omega),
        hs1_low (digitBase n + j.val) (by wram_omega)]
      exact hg_eq j
  refine Memory.FramedTriple.call (checkProperProg_spec (m := m) hs1.2 hG1 hW1 hg_eq1 hg_le)
    (Set.empty_subset _) fun ok s2 ⟨hs2, hok⟩ _ => ?_
  subst s2
  by_cases hprop : ∀ u ∈ Wset, ∀ v ∈ Wset, (prefixGraph G m).Adj u v →
      u ∉ delSet Wset s1 → v ∉ delSet Wset s1 → guessCol n s1 u ≠ guessCol n s1 v
  · rw [hok, ite_eq_left hprop, ite_eq_left rfl]
    have hc₀_s1 : (fun v : Fin n => s1.mem (colBase n + v.val) == 1) = c₀ :=
      funext fun v => by simp only [c₀, hs1_low (colBase n + v.val) (by wram_omega)]
    refine oct_call hs1 (buildTerminalsProg_spec (m := m) hs1 hG1 hW1
        (fun v => (hs1_low _ (by wram_omega)).trans_le (hcol01 v)) hg_eq1 hg_le)
      (by region_omega) fun _ s3 hs3 ⟨hk3, hf3⟩ hm3 => ?_
    have hs3_low : ∀ a < keepBase n, s3.mem a = s1.mem a :=
      fun a ha => hm3.2 a (by have := hs1.2; wram_omega) (by region_omega)
    refine oct_call hs3 (minSepProg_spec (m := m) hs3
        (hG1.of_modifies hs1.2 hm3 fun a ha => by region_omega)) (by region_omega)
      fun sepCnt s4 hs4 ⟨C, hmin, hcapC, hdist_iff, hsepOut, hsepCnt_eq, hsepCnt_cap⟩ hm4 => ?_
    have hs4_s1 : ∀ a < keepBase n, s4.mem a = s1.mem a := fun a ha =>
      (hm4.2 a (by have := hs3.2; wram_omega) (by region_omega)).trans (hs3_low a ha)
    have hW4 : WListSpec Wset L s4 := hW1.congr fun a _ ha => hs4_s1 a (by wram_omega)
    have hg_eq4 : ∀ j : Fin L,
        s4.mem (guessBase n + s4.mem (wListBase n + j.val)) = s4.mem (digitBase n + j.val) :=
      fun j => by
        have := hW1.entry_lt j.val j.isLt
        rw [hs4_s1 (wListBase n + j.val) (by wram_omega),
          hs4_s1 (guessBase n + s1.mem (wListBase n + j.val)) (by wram_omega),
          hs4_s1 (digitBase n + j.val) (by wram_omega)]
        exact hg_eq1 j
    refine Memory.FramedTriple.call (countDelProg_spec hs4.2 hW4 hg_eq4)
      (Set.empty_subset _) fun delCnt s5 ⟨hs5, hdelCnt⟩ _ => ?_
    subst s5
    have hdel4_eq : delSet Wset s4 = delSet Wset s1 :=
      delSet_congr fun w _ => hs4_s1 _ (by wram_omega)
    by_cases hsum_le : delCnt + sepCnt ≤ k
    · rw [ite_eq_left ⟨hsepCnt_eq ▸ (Finset.card_le_univ _).trans (by simp),
        hdelCnt ▸ (Finset.card_le_univ _).trans (by simp), hsum_le⟩]
      refine Memory.FramedTriple.call (c₂ := 0) (commitLeafProg_spec hs4 hW4.w_mem)
        (by region_omega) fun _ s6 ⟨hsep6, hcol01_6, hcW6, hcW'6⟩ _ =>
        .pure ⟨le_rfl, fun h => absurd h Nat.one_ne_zero, fun _ => ?_, fun _ _ _ _ _ => rfl⟩
      exact octStateAt_of_minCut
        (X := Finset.univ.filter fun v => s4.mem (sepOutBase n + v.val) = 1) hmin hcapC
        (fun v => by simpa only [hc₀_s1] using (hk3 v).2)
        (fun v => by simpa only [hc₀_s1] using (hf3 v).2)
        (fun v => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsepOut v,
            hs3_low (wBase n + v.val) (by wram_omega), hs1_low (wBase n + v.val) (by wram_omega),
            hW.w_mem v]
          by_cases hvW : v ∈ Wset <;> by_cases hC : inIdx v ∈ C ∧ outIdx v ∉ C <;> simp [hvW, hC])
        (by rw [← hdel4_eq, ← hdelCnt, ← hsepCnt_eq]; exact hsum_le)
        hc₀_prop hprop (by simpa only [hdel4_eq] using hsep6) hcol01_6
        (fun v hv => guessCol_congr (fun w : Fin n => hs4_s1 _ (by wram_omega)) ▸ hcW6 v hv)
        (fun v hv => by
          rw [hcW'6 v hv, hs4_s1 (colBase n + v.val) (by wram_omega),
            hs1_low (colBase n + v.val) (by wram_omega)]
          exact congrArg (c₀ v == ·) (decide_eq_decide.mpr (hdist_iff (outIdx v))))
    · rw [ite_eq_right fun h => hsum_le h.2.2]
      framed_triple
      refine ⟨Nat.zero_le 1, fun _ a ha => (hs4_s1 a (by wram_omega)).trans (hs1_low a ha),
        fun h => absurd h Nat.zero_ne_one, fun T cT hTk hcT hdig_T => ?_⟩
      obtain ⟨hdel_T, hσ_T⟩ := unpack_matches_sol hW hg_eq hdig_T
      have hcap_le := cutCapacity_le_sdiff_of_sol hmin
        (fun v =>
          (hs3_low _ (by wram_omega)).trans ((hs1_low _ (by wram_omega)).trans (hW.w_mem v)))
        (fun v => by simpa only [hc₀_s1, hdel_T] using (hk3 v).2)
        (fun v => by simpa only [hc₀_s1, hdel_T] using (hf3 v).2) hσ_T hc₀_prop hcT
      have hpart := Finset.card_inter_add_card_sdiff T Wset
      have hdel_card : delCnt = (T ∩ Wset).card := by rw [hdelCnt, hdel4_eq, hdel_T]
      have hsep_le' : sepCnt ≤ (T \ Wset).card := hsepCnt_cap.trans hcap_le
      omega
  · rw [hok, ite_eq_right hprop, ite_eq_right Nat.zero_ne_one]
    framed_triple
    refine ⟨Nat.zero_le 1, fun _ => hs1_low, fun h => absurd h Nat.zero_ne_one,
      fun T cT _ hcT hdig_T => absurd ?_ hprop⟩
    obtain ⟨hdel_T, hσ_T⟩ := unpack_matches_sol hW hg_eq hdig_T
    intro u huW v hvW hadj huD hvD
    have huT : u ∉ T := fun h => huD (hdel_T ▸ Finset.mem_inter.mpr ⟨h, huW⟩)
    have hvT : v ∉ T := fun h => hvD (hdel_T ▸ Finset.mem_inter.mpr ⟨h, hvW⟩)
    rw [hσ_T u huW huT, hσ_T v hvW hvT]
    exact hcT u v hadj huT hvT

private theorem incOdomProg_spec {w n L : ℕ} {s : Memory.State} (hL : L ≤ n)
    (hs : MemReady w n s)
    (hdig : ∀ j < L, s.mem (digitBase n + j) ≤ 2) :
    Memory.FramedTriple w s (incOdomProg (n, L)) (3 * (n + 1))
      (Set.Ico (digitBase n) (guessBase n)) fun done' t =>
      (∀ j < L, t.mem (digitBase n + j) ≤ 2) ∧ done' ≤ 1 ∧
        base3At t.mem (digitBase n) L + done' * 3 ^ L = base3At s.mem (digitBase n) L + 1 := by
  have hw : Fits w (octWorkspace n) := by fits [hs.1.frontier_fits, hs.2]
  have hbase : Memory.FramedTriple w s (incOdomProg (n, L)) (3 * (n + 1))
      (Set.Ico (digitBase n) (guessBase n)) fun _ t => ∀ j < L, t.mem (digitBase n + j) ≤ 2 := by
    unfold incOdomProg
    have hloop := oct_iterate_framed (body := incOdomStep) (d := n) (count := L)
      (a₀ := (0, 1)) (c := 2) (S := Set.Ico (digitBase n) (guessBase n))
      (fun j jc st => jc.1 = j ∧ ∀ i < L, st.mem (digitBase n + i) ≤ 2) hs ⟨rfl, hdig⟩
      (fun j hj jc st hrt ⟨hj', hle⟩ _ => by
        have hfrt := hrt.2
        unfold incOdomStep
        dsimp only [LoopAccArgs.idx, LoopAccArgs.acc]
        rw [hj']
        framed_triple
        · refine ⟨rfl, fun i hi => ?_⟩
          rcases eq_or_ne i j with rfl | hne <;> update_simp
          exacts [by omega, hle i hi]
        · refine ⟨rfl, fun i hi => ?_⟩
          rcases eq_or_ne i j with rfl | hne <;> update_simp
          exacts [Nat.zero_le 2, hle i hi])
      fun _ _ _ h _ => h.2
    obtain ⟨_, _, -, -, hloop_eq, -, hdig'⟩ := hloop.exists_eq
    framed_triple
    wram_omega [hs.2]
  refine (framedTriple_with_realization hbase).mono le_rfl fun r t ⟨hr, ht, hdig'⟩ => ?_
  obtain ⟨hdone_le, heq⟩ := incOdomProg_base3At n L s
  exact ⟨hdig', hr ▸ hdone_le, by rw [ht, hr]; exact heq⟩

/-! ### Base-3 odometer invariant and `compressProg` -/

private theorem eq_of_base3At_eq {m₁ m₂ : ℕ → ℕ} {base : ℕ} :
    ∀ {L : ℕ}, (∀ j < L, m₁ (base + j) ≤ 2) → (∀ j < L, m₂ (base + j) ≤ 2) →
      base3At m₁ base L = base3At m₂ base L →
      ∀ j < L, m₁ (base + j) = m₂ (base + j)
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | L + 1, h1, h2, heq, j, hj => by
    rw [base3At, base3At, Nat.min_eq_left (h1 L (by omega)),
      Nat.min_eq_left (h2 L (by omega))] at heq
    have hlt1 := base3At_lt m₁ base L
    have hlt2 := base3At_lt m₂ base L
    have hd_eq : m₁ (base + L) = m₂ (base + L) := by stride_omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
    · exact eq_of_base3At_eq (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega))
        (Nat.add_right_cancel (hd_eq ▸ heq)) j hj'
    · exact hd_eq

/-- Target odometer digit encoding for a solution `(T, cT)` relative to `WListSpec Wset L s`. -/
private def targetDigit {n L : ℕ} {Wset : Finset (Fin n)} {s : Memory.State}
    (hW : WListSpec Wset L s) (T : Finset (Fin n)) (cT : Fin n → Bool) (a : ℕ) : ℕ :=
  if h : digitBase n ≤ a ∧ a - digitBase n < L then
    let w : Fin n := ⟨s.mem (wListBase n + (a - digitBase n)), hW.entry_lt _ h.2⟩
    if w ∈ T then 0 else if cT w then 2 else 1
  else 0

private theorem targetDigit_at {n L : ℕ} {Wset : Finset (Fin n)} {s : Memory.State}
    (hW : WListSpec Wset L s) (T : Finset (Fin n)) (cT : Fin n → Bool) (j : Fin L) :
    targetDigit hW T cT (digitBase n + j.val) =
      if (⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ : Fin n) ∈ T then 0
      else if cT ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ then 2 else 1 := by
  simp only [targetDigit, Nat.le_add_right, Nat.add_sub_cancel_left, j.isLt, and_self, ↓reduceDIte]

/-- Loop invariant for the base-3 odometer search in `compressProg`. -/
private structure OdomInv {w n k m L : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s : Memory.State} (hW : WListSpec Wset L s)
    (st : ℕ × ℕ) (u : Memory.State) : Prop where
  ready : MemReady w n u
  low : ∀ a < sepBase n, u.mem a = s.mem a
  wSpec : WListSpec Wset L u
  dig_le : ∀ j < L, u.mem (digitBase n + j) ≤ 2
  found_le : st.2 ≤ 1
  zero_mem : st.2 = 0 → ∀ a < digitBase n, u.mem a = s.mem a
  oct_of_found : st.2 = 1 → OctStateAt G m k u
  complete : ∀ (T : Finset (Fin n)) (cT : Fin n → Bool),
    T.card ≤ k →
    (∀ x y : Fin n, (prefixGraph G m).Adj x y → x ∉ T → y ∉ T → cT x ≠ cT y) →
    st.2 = 1 ∨ (st.1 = 0 ∧
      base3At u.mem (digitBase n) L ≤ base3At (targetDigit hW T cT) (digitBase n) L)

private def odomRank (n L : ℕ) (st : ℕ × ℕ) (u : Memory.State) : ℕ :=
  if st.1 = 0 then 3 ^ L - base3At u.mem (digitBase n) L else 0

private theorem guessStep_spec {w n k m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s u : Memory.State} {st : ℕ × ℕ}
    (hG : MatrixLoaded G s) (hW : WListSpec Wset L s)
    (hcol01 : ∀ v : Fin n, s.mem (colBase n + v.val) ≤ 1)
    (hc₀_prop : ∀ x y : Fin n, (prefixGraph G m).Adj x y → x ∉ Wset → y ∉ Wset →
      (s.mem (colBase n + x.val) == 1) ≠ (s.mem (colBase n + y.val) == 1))
    (hinv : OdomInv (w := w) (k := k) (m := m) G hW st u) (hg : st.1 = 0) :
    Memory.FramedTriple w u (guessStep ((((n, k), m), L), st)) (214 * (n + 1) ^ 4)
      (Set.Ici (sepBase n)) fun st' u' =>
      OdomInv (w := w) (k := k) (m := m) G hW st' u' ∧
        odomRank n L st' u' < odomRank n L st u := by
  have hL_le := hW.card_le_n
  have hfr := hinv.ready.2
  have hp1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have hmid : Memory.FramedTriple w u
      (if st.2 = 0 then leafProg (((n, k), m), L) else pure st.2) (210 * (n + 1) ^ 4)
      (Set.Ico (sepBase n) (wBase n) ∪ Set.Ici (guessBase n)) fun f' u_mid =>
      f' ≤ 1 ∧ (f' = 0 → ∀ a < digitBase n, u_mid.mem a = s.mem a) ∧
        (f' = 1 → OctStateAt G m k u_mid) ∧
        ∀ (T : Finset (Fin n)) (cT : Fin n → Bool), T.card ≤ k →
          (∀ x y : Fin n, (prefixGraph G m).Adj x y → x ∉ T → y ∉ T → cT x ≠ cT y) →
          f' = 1 ∨ base3At u.mem (digitBase n) L <
            base3At (targetDigit hW T cT) (digitBase n) L := by
    by_cases hst2_0 : st.2 = 0
    · rw [ite_eq_left hst2_0]
      have hzero := hinv.zero_mem hst2_0
      refine (leafProg_spec (k := k) hinv.ready (hG.congr hinv.low) hinv.wSpec hinv.dig_le
          (fun v => (hzero _ (by wram_omega)).trans_le (hcol01 v)) (fun x y hadj hx hy => by
            rw [hzero _ (by wram_omega), hzero _ (by wram_omega)]
            exact hc₀_prop x y hadj hx hy)).mono
        le_rfl fun f' u_mid ⟨hf_le, hf0, hf1, hcomp⟩ =>
        ⟨hf_le, fun h0 a ha => (hf0 h0 a (by wram_omega)).trans (hzero a ha), hf1,
          fun T cT hTk hcT => by
            by_cases hf_eq1 : f' = 1
            · exact Or.inl hf_eq1
            · have hle_tar := ((hinv.complete T cT hTk hcT).resolve_left (by omega)).2
              have hne_tar : base3At u.mem (digitBase n) L ≠
                  base3At (targetDigit hW T cT) (digitBase n) L := fun heq => by
                have hdig_eq' := eq_of_base3At_eq hinv.dig_le (fun j hj => by
                  rw [targetDigit_at hW T cT ⟨j, hj⟩]
                  split_ifs <;> decide) heq
                refine hf_eq1 (hcomp T cT hTk hcT fun j => ?_)
                rw [hdig_eq' j.val j.isLt, targetDigit_at hW T cT j,
                  (Fin.ext (hzero _ (by wram_omega)) :
                    (⟨u.mem (wListBase n + j.val), hinv.wSpec.entry_lt j.val j.isLt⟩ : Fin n) =
                      ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩)]
              exact Or.inr (by omega)⟩
    · have hst2_1 : st.2 = 1 := by wram_omega [hinv.found_le]
      rw [ite_eq_right hst2_0, hst2_1]
      framed_triple
      exact ⟨le_rfl, fun h => absurd h Nat.one_ne_zero,
        fun _ => hinv.oct_of_found hst2_1, fun _ _ _ _ => Or.inl rfl⟩
  unfold guessStep
  dsimp only [GuessStepArgs.n, GuessStepArgs.L, GuessStepArgs.found]
  refine (Memory.FramedTriple.read_bind (c := 210 * (n + 1) ^ 4 + 3 * (n + 1)) (by wram_omega)
    ?_).mono (by omega) fun _ _ => id
  rw [← apply_ite (fun p => p >>= fun found' =>
    incOdomProg (n, L) >>= fun done' => pure (done', found'))]
  refine oct_call hinv.ready hmid (fun a ha => by region_omega)
    fun f' u_mid hrt_m ⟨hm_le, hm_zero, hm_oct, hm_comp⟩ hm_m => ?_
  have hfr_m := hrt_m.2
  have hm_dig : ∀ j < L, u_mid.mem (digitBase n + j) = u.mem (digitBase n + j) :=
    fun j hj => hm_m.2 _ (by wram_omega) (by region_omega)
  refine oct_call hrt_m (c₂ := 0)
    (incOdomProg_spec hL_le hrt_m fun j hj => (hm_dig j hj).trans_le (hinv.dig_le j hj))
    (by region_omega) fun done' u' hrt' ⟨hdig', hdone_le, hodom⟩ hm_od => .pure ?_
  rw [base3At_congr hm_dig] at hodom
  have hodom_pre : ∀ a < digitBase n, u'.mem a = u_mid.mem a :=
    fun a ha => hm_od.2 a (by wram_omega) (by region_omega)
  refine ⟨⟨hrt',
      fun a ha => (hodom_pre a (by wram_omega)).trans
        ((hm_m.2 a (by wram_omega) (by region_omega)).trans (hinv.low a ha)),
      (hinv.wSpec.of_modifies hfr hm_m fun a ha1 ha2 => by region_omega).congr
        fun a _ ha2 => hodom_pre a ha2,
      hdig', hm_le, fun hf0 a ha => (hodom_pre a ha).trans (hm_zero hf0 a ha),
      fun hf1 => (hm_oct hf1).congr fun a _ ha2 => hodom_pre a (by wram_omega),
      fun T cT hTk hcT => (hm_comp T cT hTk hcT).imp_right fun hlt_tar => ?_⟩, ?_⟩
  · have htar_lt := base3At_lt (targetDigit hW T cT) (digitBase n) L
    rcases (by omega : done' = 0 ∨ done' = 1) with rfl | rfl <;>
      simp only [zero_mul, one_mul, add_zero] at hodom
    · exact ⟨rfl, by omega⟩
    · omega
  · have hlt := base3At_lt u.mem (digitBase n) L
    rcases (by omega : done' = 0 ∨ done' = 1) with rfl | rfl <;>
      simp [odomRank, hg] at hodom ⊢ <;> omega

/-- Single-pass framed specification for `compressProg`: history admissibility,
`215 * 3 ^ L * (n + 1) ^ 4` memory cost, region framing within `Set.Ici (sepBase n)`,
soundness, and completeness. -/
theorem compressProg_spec {w n k m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s : Memory.State} (hs : MemReady w n s)
    (hG : MatrixLoaded G s) (hW : WListSpec Wset L s)
    (hcol01 : ∀ v : Fin n, s.mem (colBase n + v.val) ≤ 1)
    (hc₀_prop : ∀ u v : Fin n, (prefixGraph G m).Adj u v → u ∉ Wset → v ∉ Wset →
      (s.mem (colBase n + u.val) == 1) ≠ (s.mem (colBase n + v.val) == 1)) :
    Memory.FramedTriple w s (compressProg (((n, k), m), L)) (215 * 3 ^ L * (n + 1) ^ 4)
      (Set.Ici (sepBase n)) fun res t =>
      res ≤ 1 ∧
        (res = 1 → OctStateAt G m k t) ∧
        ((∃ T : Finset (Fin n), IsOddCycleTransversal (prefixGraph G m) (T : Set (Fin n)) ∧
          T.card ≤ k) → res = 1) := by
  have hL_le := hW.card_le_n
  have hp1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have hpow : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by decide)
  unfold compressProg
  dsimp only [CompressCfg.n]
  refine (oct_call hs (c₂ := 214 * (n + 1) ^ 4 * 3 ^ L) (oct_fillZero hs (by wram_omega))
    (by region_omega) fun _ s1 hs1 hdig0 hm1 => ?_).mono (by nlinarith) fun _ _ => id
  have hs1_pre : ∀ a < digitBase n, s1.mem a = s.mem a :=
    fun a ha => hm1.2 a (by have := hs.2; wram_omega) (by region_omega)
  have hbase3_s1 : base3At s1.mem (digitBase n) L = 0 := by
    suffices ∀ j ≤ L, base3At s1.mem (digitBase n) j = 0 from this L le_rfl
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => simp [base3At, hdig0 j hj, ih (Nat.le_of_succ_le hj)]
  have hinv0 : OdomInv (w := w) (k := k) (m := m) G hW (0, 0) s1 :=
    ⟨hs1, fun a ha => hs1_pre a (by wram_omega),
      hW.congr fun a _ ha => hs1_pre a ha, fun j hj => by rw [hdig0 j hj]; decide,
      Nat.zero_le 1, fun _ => hs1_pre, fun h => absurd h Nat.zero_ne_one,
      fun _ _ _ _ => Or.inr ⟨rfl, hbase3_s1.symm ▸ Nat.zero_le _⟩⟩
  obtain ⟨_, hv, hstop, hinv_end, hmod, hcost⟩ := boundedWhile_spec
    (fun _ (st : ℕ × ℕ) => st.1 = 0) guessStep (fun _ _ _ => True)
    w (((n, k), m), L) (214 * (n + 1) ^ 4)
    (OdomInv (w := w) (k := k) (m := m) G hW) (odomRank n L) (Set.Ici (sepBase n))
    (fun st u _ hzero hg => by
      have := base3At_lt u.mem (digitBase n) L
      dsimp only [odomRank] at hzero
      rw [ite_eq_left hg] at hzero
      omega)
    (fun st u hinv hg =>
      let hgs := guessStep_spec hG hW hcol01 hc₀_prop hinv hg
      ⟨trivial, hgs.validHistory, (memoryCost_eq_totalCost w _ u).symm ▸ hgs.cost_le,
        clientState_width w _ u ▸ hgs.modifies,
        clientResult_width w _ u ▸ clientState_width w _ u ▸ hgs.post⟩)
    (3 ^ L) (0, 0) s1 hinv0 (by simp [odomRank, hbase3_s1])
  have hbw : Memory.FramedTriple w s1 _ (214 * (n + 1) ^ 4 * 3 ^ L) (Set.Ici (sepBase n))
      fun st' t => st' = _ ∧ t = _ :=
    framedTriple_iff_realization.mpr
      ⟨hv, hcost.trans (by simp [odomRank, hbase3_s1]), hmod, rfl, rfl⟩
  framed_triple
  exact ⟨hinv_end.found_le, hinv_end.oct_of_found, fun ⟨T, hToct, hTk⟩ => by
    obtain ⟨cT, hcT⟩ := isOddCycleTransversal_iff_exists_bool.mp hToct
    exact (hinv_end.complete T cT hTk fun _ _ hadj hx hy => hcT hadj hx hy).resolve_right
      fun ⟨hg0, _⟩ => hstop hg0⟩

end Cslib.Algorithms.WordRAM.OddCycleTransversal
