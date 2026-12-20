/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.NeimanSolomon.InitAndQueries
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.WramOmega

/-!
# Neiman–Solomon Dynamic Matching: Free-List Toggling, Epoch Growth, and Active Invariant

This module establishes Word-RAM execution specs for free-list membership toggling
(`nsMarkFreeCode`, `nsMarkNotFreeCode`), integer square-root threshold recomputation
(`nsRecomputeDeltaCode`, `nsUpdateEpochGrowCode`), free-head characterization
(`nsFreeHead_zero_iff`, `nsFreeHead_pos_spec`), the active-operation invariant `NSActiveInv` and
framing record `NSFrame`, and pairwise matching updates (`nsMatchPairCode_exec`).

## Main definitions

* `Cslib.DataStructure.DynamicGraph.NSActiveInv`: `Prop`-valued structure tracking the active
  matching invariant with a pending-vertex set `pend` excluded from neighbors' free lists.
* `Cslib.DataStructure.DynamicGraph.NSFrame`: framing record preserving edge counts, epoch
  parameters, operand registers, vertex degrees, and active-edge arrays across matching repair.

## Main results

* `Cslib.DataStructure.DynamicGraph.nsFreeToggle_exec`, `nsFreeToggle_of_eq`: toggling a vertex's
  free-list status across all neighbors in `O(deg(u))` instructions.
* `Cslib.DataStructure.DynamicGraph.nsRecomputeDeltaCode_exec`, `nsUpdateEpochGrowCode_exec`:
  computing `delta = Nat.sqrt (2 * mCur) + 1` in `O(√mCur)` instructions.
* `Cslib.DataStructure.DynamicGraph.nsMatchPairCode_exec`: `O(1)` pairwise matching update.

## Implementation notes

* `NSActiveInv` is modeled as a `Prop`-valued structure with named fields rather than a nested
  conjunction so active-repair lemmas access `hA.baseRegs`, `hA.graphInv`, `hA.mateInv`,
  `hA.vfree_iff`, and `hA.pend_unmatched` directly.
* `nsFreeToggle_exec` unifies `nsMarkFreeCode` (`addFree = true`) and `nsMarkNotFreeCode`
  (`addFree = false`) via a single loop invariant `NSFreeToggleInv` over the remaining suffix of
  `adjLists u`.
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM
open scoped Cslib.WordRAM

/-! ### Half-Edge Ownership and Free-List Toggling -/

private theorem nsFreeOwner_adj_twin {n mCap : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u : Fin n} {h : Fin (2 * mCap)} (hown : nsAdjOwner handles h = some u) :
    ∃ (e : UndirectedEdge n), handles ⟨h.val / 2, by omega⟩ = some e ∧
    nsAdjOwner handles (nsTwinFin h) = some (if h.val % 2 = 0 then e.hi else e.lo) ∧
    nsFreeOwner handles vfree (nsTwinFin h) =
    (if vfree u then some (if h.val % 2 = 0 then e.hi else e.lo) else none) := by
  simp only [nsAdjOwner] at hown
  cases hopt : handles ⟨h.val / 2, by omega⟩ with
  | none => simp [hopt] at hown
  | some e =>
    rw [hopt] at hown
    have hdiv : (⟨(nsTwinFin h).val / 2, by omega⟩ : Fin mCap) = ⟨h.val / 2, by omega⟩ :=
      Fin.ext (nsAdjOwner_twin_div h)
    have hpar : (nsTwinFin h).val % 2 = 0 ↔ h.val % 2 ≠ 0 := by
      rw [nsTwinFin_val]
      split_ifs <;> omega
    by_cases hp : h.val % 2 = 0 <;>
    · simp only [hp, ↓reduceIte, Option.some.injEq] at hown
      exact ⟨e, rfl, by simp [nsAdjOwner, hdiv, hopt, hp, hpar],
        by simp [nsFreeOwner, hdiv, hopt, hp, hpar, hown]⟩

theorem nsHeTo_of_adjOwner {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) {u : Fin n} {h : Fin (2 * mCap)}
    (hown : nsAdjOwner handles h = some u) :
    ∃ (e : UndirectedEdge n) (w : Fin n), handles ⟨h.val / 2, by omega⟩ = some e ∧
    w = (if h.val % 2 = 0 then e.hi else e.lo) ∧ w ≠ u ∧ nsHeToOf n mCap base x h = w.val ∧
    nsAdjOwner handles (nsTwinFin h) = some w ∧
    nsFreeOwner handles vfree (nsTwinFin h) = (if vfree u then some w else none) := by
  obtain ⟨e, hopt, htw, hfr⟩ := nsFreeOwner_adj_twin (vfree := vfree) hown
  obtain ⟨h0, h1⟩ := hG.heTo_eq ⟨h.val / 2, by omega⟩ e hopt
  simp only [nsAdjOwner, hopt] at hown
  refine ⟨e, if h.val % 2 = 0 then e.hi else e.lo, hopt, rfl, ?_, ?_, htw, hfr⟩
  · by_cases hp : h.val % 2 = 0 <;> simp only [hp, ↓reduceIte, Option.some.injEq] at hown ⊢
    · exact hown ▸ ne_of_gt e.lt
    · exact hown ▸ ne_of_lt e.lt
  · by_cases hp : h.val % 2 = 0 <;> simp only [hp, ↓reduceIte]
    · exact (show h = ⟨2 * (h.val / 2), by omega⟩ from Fin.ext (by dsimp; omega)) ▸ h0
    · exact (show h = ⟨2 * (h.val / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega)) ▸ h1

theorem nsDllInv_if {n mCap base : ℕ} (isFree : Bool) {x : Data rNS}
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    (h : if isFree then
        DLLInv n (2 * mCap) (nsFreeHeadOf n base x) (nsFreePrevOf n mCap base x)
          (nsFreeNextOf n mCap base x) owner lists
      else
        DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
          (nsAdjNextOf n mCap base x) owner lists) :
    DLLInv n (2 * mCap)
      (fun v => x.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
      (fun h => x.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
        h.val))
      (fun h => x.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
        h.val))
      owner lists := by
  unfold nsFreeHeadOf nsFreePrevOf nsFreeNextOf nsAdjHeadOf nsAdjPrevOf nsAdjNextOf at h
  cases isFree <;> simpa only [Bool.false_eq_true, ↓reduceIte] using h

private theorem nsGraphInv_of_free_update {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree vf' : Fin n → Bool} {x z : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) (hmc : z.regs nsMCur = x.regs nsMCur)
    (hzm : ∀ a, a < base + 3 * n ∨ (base + 5 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z.mem a = x.mem a)
    (hvf : ∀ v : Fin n, nsVFreeOf n base z v = if vf' v then 0 else 1)
    (hfl : ∃ fl, DLLInv n (2 * mCap) (nsFreeHeadOf n base z) (nsFreePrevOf n mCap base z)
      (nsFreeNextOf n mCap base z) (nsFreeOwner handles vf') fl) :
    NSGraphInv n mCap base handles vf' z := by
  obtain ⟨adjLists, hAdjDll, hDeg⟩ := hG.adj_dll
  have hmc_le := nsGraphInv_mCur_le hG
  have hact : ∀ i < x.regs nsMCur, nsActOf n base z i = nsActOf n base x i := fun i hi =>
    hzm _ (Or.inr (Or.inl (by omega)))
  have hpos : nsPosOf n mCap base z = nsPosOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hzm a (Or.inr (Or.inl (by omega)))
  have hto : nsHeToOf n mCap base z = nsHeToOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hzm a (Or.inr (Or.inl (by omega)))
  have hdeg' : nsDegOf n base z = nsDegOf n base x :=
    memSlice_eq fun a h1 h2 => hzm a (Or.inl (by omega))
  exact ⟨hG.handles_inj, hmc.trans hG.mCur_eq,
    fun i hi => hact i (hmc ▸ hi) ▸ hG.act_lt i (hmc ▸ hi),
    fun i hi => by simpa only [hact i (hmc ▸ hi), hpos] using hG.act_mem i (hmc ▸ hi),
    fun eid he => let ⟨hl, hr⟩ := hG.pos_mem eid he
      ⟨hmc.symm ▸ hpos.symm ▸ hl, by rw [hpos, hact _ hl, hr]⟩,
    fun eid e he => hto.symm ▸ hG.heTo_eq eid e he,
    hvf, ⟨adjLists, DLLInv.of_mem_eq (fun a h1 h2 => hzm a (Or.inl (by omega)))
        (fun a h1 h2 => hzm a (Or.inr (Or.inl (by omega))))
        (fun a h1 h2 => hzm a (Or.inr (Or.inl (by omega)))) hAdjDll,
      fun v => hdeg'.symm ▸ hDeg v⟩, hfl⟩

private def nsFreeToggleOwnStep {n mCap : ℕ} (handles : Fin mCap → Option (UndirectedEdge n))
    (vfree : Fin n → Bool) (u : Fin n) (addFree : Bool) (rem : List (Fin (2 * mCap)))
    (h : Fin (2 * mCap)) : Option (Fin n) :=
  if nsTwinFin h ∈ rem then nsFreeOwner handles vfree h
  else nsFreeOwner handles (Function.update vfree u addFree) h

private theorem nsFreeToggleOwnStep_init {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {adjLists : Fin n → List (Fin (2 * mCap))} {x : Data rNS} {u : Fin n} (addFree : Bool)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists) :
    nsFreeToggleOwnStep handles vfree u addFree (adjLists u) = nsFreeOwner handles vfree := by
  funext h
  by_cases hm : nsTwinFin h ∈ adjLists u
  · simp only [nsFreeToggleOwnStep, hm, ↓reduceIte]
  · simp only [nsFreeToggleOwnStep, hm, ↓reduceIte, nsFreeOwner]
    cases ho : handles ⟨h.val / 2, by omega⟩ with
    | none => rfl
    | some e =>
      have hdiv : (⟨(nsTwinFin h).val / 2, by omega⟩ : Fin mCap) = ⟨h.val / 2, by omega⟩ :=
        Fin.ext (nsAdjOwner_twin_div h)
      have hpar : (nsTwinFin h).val % 2 = 0 ↔ h.val % 2 ≠ 0 := by
        rw [nsTwinFin_val]
        split_ifs <;> omega
      have hne : (if h.val % 2 = 0 then e.hi else e.lo) ≠ u := fun heq => hm <|
        (hAdjDll.mem_iff u _).mpr (by
          simp only [nsAdjOwner, hdiv, ho, hpar]
          split_ifs at heq ⊢ <;> first | exact congrArg some heq | omega)
      split_ifs at hne ⊢ <;> simp only [Function.update_of_ne hne]

private theorem nsFreeToggleOwnStep_cons {n mCap : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u w₀ : Fin n} (addFree : Bool) {h₀ : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    {e₀ : UndirectedEdge n} (hne_r : h₀ ∉ rest) (hown0 : nsAdjOwner handles h₀ = some u)
    (hopt0 : handles ⟨h₀.val / 2, by omega⟩ = some e₀)
    (hw0_def : w₀ = if h₀.val % 2 = 0 then e₀.hi else e₀.lo) :
    Function.update (nsFreeToggleOwnStep handles vfree u addFree (h₀ :: rest)) (nsTwinFin h₀)
      (if addFree then some w₀ else none) =
      nsFreeToggleOwnStep handles vfree u addFree rest := by
  funext h
  by_cases hh : h = nsTwinFin h₀
  · subst hh
    simp only [Function.update_self, nsFreeToggleOwnStep, nsTwinFin_invol, hne_r, ↓reduceIte]
    obtain ⟨e', ho', _, hfe'⟩ :=
      nsFreeOwner_adj_twin (vfree := Function.update vfree u addFree) hown0
    rw [hopt0, Option.some.injEq] at ho'
    subst ho'
    simpa [hw0_def] using hfe'.symm
  · have hne' : nsTwinFin h ≠ h₀ := fun e => hh (by rw [← e, nsTwinFin_invol])
    simp only [Function.update_of_ne hh, nsFreeToggleOwnStep, List.mem_cons, hne', false_or]

private structure NSFreeToggleInv (n mCap w base : ℕ) (addFree : Bool)
    (handles : Fin mCap → Option (UndirectedEdge n)) (vfree : Fin n → Bool) (u : Fin n)
    (x : Data rNS) (rem : List (Fin (2 * mCap))) (z : Data rNS) : Prop where
  bnd : z.Bounded w
  regs : ∀ i : Fin rNS, i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1 → z.regs i = x.regs i
  mem : ∀ a, a < base + 3 * n ∨ (base + 5 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
    base + 5 * n + 12 * mCap ≤ a → z.mem a = x.mem a
  vfree_eq : ∀ v : Fin n, nsVFreeOf n base z v = if Function.update vfree u addFree v then 0 else 1
  ind : IndList (nsAdjNextOf n mCap base x) (z.regs nsT2) rem
  own : ∀ h ∈ rem, nsAdjOwner handles h = some u
  dll : ∃ fl, DLLInv n (2 * mCap) (nsFreeHeadOf n base z) (nsFreePrevOf n mCap base z)
    (nsFreeNextOf n mCap base z) (nsFreeToggleOwnStep handles vfree u addFree rem) fl

private theorem nsFreeToggle_keep_ne (i r : Fin rNS)
    (hi : i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1) (hr : 34 ≤ r.val) : i ≠ r := fun heq => by
  subst heq
  rcases hi with hi | rfl | rfl
  · omega
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)

private theorem nsFreeToggle_keep2_ne (i r : Fin rNS)
    (hi : i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1 ∨ i = nsT2) (hr : 37 ≤ r.val) : i ≠ r := fun heq => by
  subst heq
  rcases hi with hi | rfl | rfl | rfl
  · omega
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)

private theorem nsFreeToggle_mid_step {n mCap w base : ℕ} (addFree : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u w₀ : Fin n} {h₀ : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    {fl : Fin n → List (Fin (2 * mCap))} {z₁ : Data rNS}
    (hvu : vfree u = !addFree) (hfr0 : nsFreeOwner handles vfree (nsTwinFin h₀) =
      if vfree u then some w₀ else none)
    (hstep_own : Function.update (nsFreeToggleOwnStep handles vfree u addFree (h₀ :: rest))
      (nsTwinFin h₀) (if addFree then some w₀ else none) =
      nsFreeToggleOwnStep handles vfree u addFree rest)
    (hz₁_b : z₁.Bounded w) (hbr1 : NSBaseRegs n mCap base z₁)
    (hz₁_t3 : z₁.regs nsT3 = w₀.val) (hz₁_t4 : z₁.regs nsT4 = (nsTwinFin h₀).val)
    (hdll1 : DLLInv n (2 * mCap) (nsFreeHeadOf n base z₁) (nsFreePrevOf n mCap base z₁)
      (nsFreeNextOf n mCap base z₁)
      (nsFreeToggleOwnStep handles vfree u addFree (h₀ :: rest)) fl) :
    ∃ z₂ fl₂,
      ExecWithin w (if addFree then nsDllPushCode true else nsDllPopCode true) z₁ z₂ 15 ∧
      z₂.Bounded w ∧
      (∀ i : Fin rNS, i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1 ∨ i = nsT2 → z₂.regs i = z₁.regs i) ∧
      (∀ a, a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
        base + 5 * n + 12 * mCap ≤ a → z₂.mem a = z₁.mem a) ∧
      DLLInv n (2 * mCap) (nsFreeHeadOf n base z₂) (nsFreePrevOf n mCap base z₂)
        (nsFreeNextOf n mCap base z₂) (nsFreeToggleOwnStep handles vfree u addFree rest) fl₂ := by
  have hdll1' := nsDllInv_if true (x := z₁) (by simpa only [↓reduceIte] using hdll1)
  cases addFree with
  | true =>
    obtain ⟨z₂, h2_ex, h2_b, h2_r, h2_m, h2_dll⟩ :=
      nsDllPushCode_exec true hSpace hVal (v₀ := w₀) (h₀ := nsTwinFin h₀) hz₁_b hbr1 hz₁_t3 hz₁_t4
        hdll1' (by simp [nsFreeToggleOwnStep, nsTwinFin_invol, hfr0, hvu])
    simp only [↓reduceIte] at h2_m hstep_own
    exact ⟨z₂, _, h2_ex.mono (by omega), h2_b,
      fun i hi => h2_r i (nsFreeToggle_keep2_ne i nsT6 hi (by decide))
        (nsFreeToggle_keep2_ne i nsT7 hi (by decide)),
      h2_m, hstep_own ▸ h2_dll⟩
  | false =>
    obtain ⟨z₂, h2_ex, h2_b, h2_r, h2_m, h2_dll⟩ :=
      nsDllPopCode_exec true hSpace (v₀ := w₀) (h₀ := nsTwinFin h₀) hz₁_b hbr1 hz₁_t3 hz₁_t4
        hdll1' (by simp [nsFreeToggleOwnStep, nsTwinFin_invol, hfr0, hvu])
    simp only [↓reduceIte] at h2_m
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep_own
    exact ⟨z₂, _, h2_ex, h2_b,
      fun i hi => h2_r i (nsFreeToggle_keep2_ne i nsT5 hi (by decide))
        (nsFreeToggle_keep2_ne i nsT6 hi (by decide))
        (nsFreeToggle_keep2_ne i nsT7 hi (by decide)),
      h2_m, hstep_own ▸ h2_dll⟩

private theorem nsFreeToggleBody_step {n mCap w base : ℕ} (addFree : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u : Fin n} {x z : Data rNS} {h₀ : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    (hbr : NSBaseRegs n mCap base x) (hG : NSGraphInv n mCap base handles vfree x)
    (hvu : vfree u = !addFree)
    (hI : NSFreeToggleInv n mCap w base addFree handles vfree u x (h₀ :: rest) z) :
    ∃ z₃, ExecWithin w (if addFree then nsMarkFreeBody else nsMarkNotFreeBody) z z₃ 24 ∧
      NSFreeToggleInv n mCap w base addFree handles vfree u x rest z₃ := by
  obtain ⟨fl, hDll_z⟩ := hI.dll
  have hbrz : NSBaseRegs n mCap base z :=
    nsBaseRegs_of_eq hbr (fun i hi => hI.regs i (Or.inl (by omega)))
  obtain ⟨ht2_eq, hne_r, hind_r⟩ := hI.ind.cons_inv
  have hh0_lt := h₀.isLt
  have hown0 : nsAdjOwner handles h₀ = some u := hI.own h₀ (List.mem_cons_self ..)
  obtain ⟨e₀, w₀, hopt0, hw0_def, _, hto0, _, hfr0⟩ := nsHeTo_of_adjOwner hG hown0
  have hw0_lt := w₀.isLt
  have hto_z : z.mem (base + 5 * n + 2 * mCap + h₀.val) = w₀.val :=
    (hI.mem _ (Or.inr (Or.inl (by omega)))).trans hto0
  have hstep_own := nsFreeToggleOwnStep_cons (vfree := vfree) addFree hne_r hown0 hopt0 hw0_def
  suffices hwp : WP w (if addFree then nsMarkFreeBody else nsMarkNotFreeBody) z fun z₃ t =>
      t ≤ 24 ∧ NSFreeToggleInv n mCap w base addFree handles vfree u x rest z₃ by
    obtain ⟨z₃, t, he, ht, hI₃⟩ := hwp
    exact ⟨z₃, he.mono ht, hI₃⟩
  refine WP.bounded hI.bnd ?_
  have hbody_eq : (if addFree then nsMarkFreeBody else nsMarkNotFreeBody) =
      ram_exact[ nsT2 ← nsT2 - nsOneP; nsT6 ← nsHeToBase + nsT2; nsT3 ← *nsT6;
        ⟪nsTwinCode nsT2 nsT4⟫;
        ⟪if addFree then nsDllPushCode true else nsDllPopCode true⟫;
        nsT6 ← nsAdjNextBase + nsT2; nsT2 ← *nsT6 ] := by
    cases addFree <;> rfl
  rw [hbody_eq]
  -- Split on parity of `h₀` to resolve `nsTwinCode`, then delegate the DLL update.
  by_cases hp : h₀.val % 2 = 0 <;>
  · wram_exec * [nsTwinCode, ht2_eq, hto_z, hp]
    · refine WP.name fun z₁ hz₁ => ?_
      have hbz₁ : z₁.Bounded w := by
        subst hz₁
        have := hI.bnd
        wram_bounded <;> wram_omega
      have hz₁_r (i : Fin rNS) (hi : i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1) :
          z₁.regs i = z.regs i := by
        subst hz₁
        rw [Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT4 hi (by decide)),
          Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT7 hi (by decide)),
          Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT3 hi (by decide)),
          Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT6 hi (by decide)),
          Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT2 hi (by decide))]
      subst hz₁
      have hbr1 : NSBaseRegs n mCap base _ :=
        nsBaseRegs_of_eq hbrz (fun i hi => hz₁_r i (Or.inl (by omega)))
      obtain ⟨z₂, fl₂, hz₂_ex, hz₂_b, hz₂_r, hz₂_m, hz₂_dll⟩ :=
        nsFreeToggle_mid_step addFree hSpace hVal hvu hfr0 hstep_own hbz₁ hbr1
          (by wram_simp) (by wram_simp [nsTwinFin_val, hp]) hDll_z
      have hbr2 : NSBaseRegs n mCap base z₂ :=
        nsBaseRegs_of_eq hbr1 (fun i hi => hz₂_r i (Or.inl (by omega)))
      have hnxt_z2 : z₂.mem (base + 5 * n + 6 * mCap + h₀.val) = nsAdjNextOf n mCap base x h₀ :=
        (hz₂_m _ (Or.inr (Or.inl (by omega)))).trans (hI.mem _ (Or.inr (Or.inl (by omega))))
      have ht2_z2 : z₂.regs nsT2 = h₀.val :=
        (hz₂_r nsT2 (Or.inr (Or.inr (Or.inr rfl)))).trans (by wram_simp)
      refine WP.of_execWithin hz₂_ex ?_
      wram_exec * [ht2_z2, hnxt_z2]
      · intro hby
        refine ⟨by omega, hby, fun i hi => by
            have hi2 : i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1 ∨ i = nsT2 := by tauto
            rw [Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT2 hi (by decide)),
              Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT6 hi (by decide)),
              hz₂_r i hi2, hz₁_r i hi, hI.regs i hi],
          fun a ha =>
            (hz₂_m a (by rcases ha with ha | ⟨h1, h2⟩ | ha <;> omega)).trans (hI.mem a ha),
          fun v => (hz₂_m _ (Or.inr (Or.inl (by
            have := v.isLt
            omega)))).trans (hI.vfree_eq v),
          by
            wram_simp
            exact hind_r,
          fun h hh => hI.own h (List.mem_cons_of_mem h₀ hh), ⟨fl₂, hz₂_dll⟩⟩

private theorem nsFreeToggle_loop_exec {n mCap w base : ℕ} (addFree : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u : Fin n} {x : Data rNS}
    (hbr : NSBaseRegs n mCap base x) (hG : NSGraphInv n mCap base handles vfree x)
    (hvu : vfree u = !addFree) (rem : List (Fin (2 * mCap))) (z : Data rNS)
    (hI : NSFreeToggleInv n mCap w base addFree handles vfree u x rem z) :
    ∃ y, ExecWithin w (.loop (.lt nsZeroP nsT2)
        (if addFree then nsMarkFreeBody else nsMarkNotFreeBody)) z y (27 * rem.length + 2) ∧
      NSFreeToggleInv n mCap w base addFree handles vfree u x [] y := by
  induction rem generalizing z with
  | nil =>
    have ht20 : z.regs nsT2 = 0 := by
      have hind := hI.ind
      generalize z.regs nsT2 = t at hind
      cases hind
      rfl
    have hbrz := nsBaseRegs_of_eq hbr (fun i hi => hI.regs i (Or.inl (by omega)))
    exact ⟨z, .loop_exit (by simp [Cond.holds_lt, hbrz.regs_zeroP, ht20]), hI⟩
  | cons h₀ rest ih =>
    have hbrz := nsBaseRegs_of_eq hbr (fun i hi => hI.regs i (Or.inl (by omega)))
    obtain ⟨ht2_eq, _, _⟩ := hI.ind.cons_inv
    obtain ⟨z₃, hbody_ex, hI₃⟩ := nsFreeToggleBody_step addFree hSpace hVal hbr hG hvu hI
    obtain ⟨y, hy_ex, hIy⟩ := ih z₃ hI₃
    exact ⟨y, (ExecWithin.loop_iter (by simp [Cond.holds_lt, hbrz.regs_zeroP, ht2_eq])
      hbody_ex hy_ex).mono (by
        simp only [List.length_cons]
        omega), hIy⟩

theorem nsFreeToggle_exec {n mCap w base : ℕ} (addFree : Bool) (rU : Fin rNS)
    (hrU : rU = nsT0 ∨ rU = nsT1)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u : Fin n} {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x) (hru : x.regs rU = u.val)
    (hG : NSGraphInv n mCap base handles vfree x) (hvu : vfree u = !addFree) :
    ∃ y, ExecWithin w (if addFree then nsMarkFreeCode rU else nsMarkNotFreeCode rU) x y
    (27 * nsDegOf n base x u + 7) ∧ y.Bounded w ∧
    (∀ i : Fin rNS, i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1 → y.regs i = x.regs i) ∧
    (∀ a, a < base + 3 * n ∨ (base + 5 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
    base + 5 * n + 12 * mCap ≤ a → y.mem a = x.mem a) ∧
    NSGraphInv n mCap base handles (Function.update vfree u addFree) y := by
  obtain ⟨adjLists, hAdjDll, hDeg⟩ := hG.adj_dll
  obtain ⟨freeLists, hFreeDll⟩ := hG.free_dll
  have hu_lt := u.isLt
  have hown_init := nsFreeToggleOwnStep_init (vfree := vfree) (u := u) addFree hAdjDll
  have hwp_all : WP w (if addFree then nsMarkFreeCode rU else nsMarkNotFreeCode rU) x fun y t =>
      t ≤ 27 * nsDegOf n base x u + 7 ∧
        NSFreeToggleInv n mCap w base addFree handles vfree u x [] y := by
    refine WP.bounded hb ?_
    rcases hrU with rfl | rfl <;> cases addFree <;>
    · simp only [Bool.false_eq_true, ↓reduceIte]
      wram_exec * [nsMarkFreeCode, nsMarkNotFreeCode]
      · refine WP.name fun z₀ hz₀ => ?_
        have hbz0 : z₀.Bounded w := by
          subst hz₀
          wram_bounded <;> wram_omega
        obtain ⟨y, hy_ex, hIy⟩ :=
          nsFreeToggle_loop_exec _ hSpace hVal hbr hG hvu (adjLists u) z₀ (by
            subst hz₀
            exact ⟨hbz0, fun i hi => by
                rw [Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT2 hi (by decide)),
                  Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT6 hi (by decide)),
                  Data.write_regs,
                  Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT6 hi (by decide))],
              fun a ha => by rcases ha with ha | ⟨h1, h2⟩ | ha <;> wram_simp,
              fun v => by
                by_cases hv : v = u
                · subst hv
                  simp [nsVFreeOf, Data.set_mem, Data.write_mem]
                · simp only [nsVFreeOf, Function.update_of_ne hv]
                  exact (by wram_simp [Fin.val_ne_of_ne hv] :
                    _ = x.mem (base + 4 * n + v.val)).trans (hG.vfree_eq v),
              by simpa [nsAdjHeadOf] using hAdjDll.ind u,
              fun h hh => (hAdjDll.mem_iff u h).mp hh,
              ⟨freeLists, hown_init.symm ▸ DLLInv.of_mem_eq (fun a h1 h2 => by wram_simp)
                (fun a h1 h2 => by wram_simp) (fun a h1 h2 => by wram_simp) hFreeDll⟩⟩)
        have hdu := hDeg u
        exact WP.of_execWithin hy_ex (fun _ => ⟨by omega, hIy⟩)
  obtain ⟨y, t, hy_ex, ht, hIy⟩ := hwp_all
  obtain ⟨fl, hyDll⟩ := hIy.dll
  have hown_end : nsFreeToggleOwnStep handles vfree u addFree [] =
      nsFreeOwner handles (Function.update vfree u addFree) := funext fun h => by
    simp [nsFreeToggleOwnStep]
  exact ⟨y, hy_ex.mono ht, hIy.bnd, hIy.regs, hIy.mem,
    nsGraphInv_of_free_update hG (hIy.regs nsMCur (Or.inl (by decide))) hIy.mem hIy.vfree_eq
      ⟨fl, hown_end ▸ hyDll⟩⟩

theorem nsReg_ne {i r : Fin rNS} {k : ℕ} (hi : i.val ≤ k) (hr : k < r.val) : i ≠ r :=
  fun h => absurd (h ▸ hi) (Nat.not_le.mpr hr)

theorem nsUpdate_false_true {n : ℕ} {vfree : Fin n → Bool} {u f : Fin n}
    (hf : Function.update vfree u false f = true) : vfree f = true ∧ f ≠ u := by
  by_cases h : f = u
  · subst h
    simp at hf
  · simp only [Function.update_of_ne h] at hf
    exact ⟨hf, h⟩

/-! ### Epoch Threshold Recomputation and Growth -/

private theorem nsSqrtKeep_ne (i r : Fin rNS)
    (hi : i.val ≤ 19 ∨ i = nsMatchCnt ∨ i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2)
    (hr : r = nsMEpoch ∨ r = nsDelta ∨ r = nsT0 ∨ r = nsT1 ∨ r = nsT2) : i ≠ r := by
  intro heq
  subst heq
  rcases hi with h | rfl | rfl | rfl | rfl <;>
    rcases hr with hr | hr | hr | hr | hr <;>
    first
      | rw [hr] at h
        exact absurd h (by decide)
      | exact absurd hr (by decide)

theorem nsSqrt_two_le_succ (m : ℕ) : Nat.sqrt (2 * m) ≤ m + 1 := by
  by_contra h
  have h1 : m + 2 ≤ Nat.sqrt (2 * m) := by omega
  have h2 := (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le (2 * m))
  nlinarith only [h2]

private theorem nsSqrtLoop_exec {n mCap w base : ℕ} (hVal : Fits w (4 * n + 4 * mCap + 32))
    {x : Data rNS} (hbr : NSBaseRegs n mCap base x) (hmc_le : x.regs nsMCur ≤ mCap)
    (d : ℕ) (z : Data rNS) (hdS : d ≤ Nat.sqrt (2 * x.regs nsMCur)) (hzb : z.Bounded w)
    (hzm : z.mem = x.mem)
    (hzreg : ∀ i : Fin rNS,
      i.val ≤ 19 ∨ i = nsMatchCnt ∨ i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → z.regs i = x.regs i)
    (hme : z.regs nsMEpoch = x.regs nsMCur) (ht0 : z.regs nsT0 = 2 * x.regs nsMCur + 1)
    (ht1 : z.regs nsT1 = d) (ht2 : z.regs nsT2 = (d + 1) * (d + 1)) :
    ∃ y, ExecWithin w (.loop (.lt nsT2 nsT0) (ram_exact[
      nsT1 ← nsT1 + nsOneP; nsT2 ← nsT2 + nsT1; nsT2 ← nsT2 + nsT1; nsT2 ← nsT2 + nsOneP]))
      z y (6 * (Nat.sqrt (2 * x.regs nsMCur) - d) + 2) ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      (∀ i : Fin rNS,
        i.val ≤ 19 ∨ i = nsMatchCnt ∨ i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i) ∧
      y.regs nsMEpoch = x.regs nsMCur ∧ y.regs nsT1 = Nat.sqrt (2 * x.regs nsMCur) := by
  let S := Nat.sqrt (2 * x.regs nsMCur)
  have hS_sq : S * S ≤ 2 * x.regs nsMCur := Nat.sqrt_le (2 * x.regs nsMCur)
  have hS_lt : 2 * x.regs nsMCur < (S + 1) * (S + 1) := Nat.lt_succ_sqrt (2 * x.regs nsMCur)
  induction hr : S - d generalizing d z with
  | zero =>
    obtain rfl : d = S := by omega
    exact ⟨z, .loop_exit (by
      simp only [Cond.holds_lt, ht0, ht2]
      omega), hzb, hzm, hzreg, hme, ht1⟩
  | succ k ih =>
    have hlt : d < S := by omega
    have hsq_le : (d + 1) * (d + 1) ≤ 2 * x.regs nsMCur :=
      (Nat.mul_le_mul (by omega : d + 1 ≤ S) (by omega : d + 1 ≤ S)).trans hS_sq
    have hS_le : S ≤ x.regs nsMCur + 1 := nsSqrt_two_le_succ _
    have hbrz := nsBaseRegs_of_eq hbr (fun i hi => hzreg i (Or.inl (by omega)))
    obtain ⟨z₁, hs_ex, hzb1, hzm1, hzreg1, hme1, ht01, ht11, ht21⟩ :
        ∃ z₁, ExecWithin w (ram_exact[
          nsT1 ← nsT1 + nsOneP; nsT2 ← nsT2 + nsT1; nsT2 ← nsT2 + nsT1; nsT2 ← nsT2 + nsOneP])
          z z₁ 4 ∧ z₁.Bounded w ∧ z₁.mem = x.mem ∧
          (∀ i : Fin rNS,
            i.val ≤ 19 ∨ i = nsMatchCnt ∨ i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 →
              z₁.regs i = x.regs i) ∧
          z₁.regs nsMEpoch = x.regs nsMCur ∧ z₁.regs nsT0 = 2 * x.regs nsMCur + 1 ∧
          z₁.regs nsT1 = d + 1 ∧ z₁.regs nsT2 = (d + 2) * (d + 2) := by
      refine WP.exists_execWithin (WP.bounded hzb ?_)
      wram_exec [hbrz.regs_oneP, ht1, ht2]
      · intro hby
        exact ⟨le_rfl, hby, hzm, fun i hi => by
            rw [Data.set_regs_of_ne (nsSqrtKeep_ne i nsT2 hi (by simp)),
              Data.set_regs_of_ne (nsSqrtKeep_ne i nsT2 hi (by simp)),
              Data.set_regs_of_ne (nsSqrtKeep_ne i nsT2 hi (by simp)),
              Data.set_regs_of_ne (nsSqrtKeep_ne i nsT1 hi (by simp)), hzreg i hi],
          by wram_simp [hme], by wram_simp [ht0], by wram_simp, by
            wram_simp
            ring⟩
    obtain ⟨y, hy_ex, rest⟩ :=
      ih (d + 1) z₁ (by omega) hzb1 hzm1 hzreg1 hme1 ht01 ht11 ht21 (by omega)
    exact ⟨y, (ExecWithin.loop_iter (by
        simp only [Cond.holds_lt, ht0, ht2]
        omega) hs_ex hy_ex).mono
      (by omega), rest⟩

theorem nsRecomputeDeltaCode_exec {n mCap w base : ℕ}
    (hVal : Fits w (4 * n + 4 * mCap + 32)) {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x) (hmc_le : x.regs nsMCur ≤ mCap) :
    ∃ y, ExecWithin w nsRecomputeDeltaCode x y (7 * Nat.sqrt (2 * x.regs nsMCur) + 10) ∧
    y.Bounded w ∧ y.mem = x.mem ∧ NSBaseRegs n mCap base y ∧
    y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMatchCnt = x.regs nsMatchCnt ∧
    y.regs nsMEpoch = x.regs nsMCur ∧ y.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1 ∧
    (∀ i : Fin rNS, i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i) := by
  let S := Nat.sqrt (2 * x.regs nsMCur)
  have hS_le : S ≤ x.regs nsMCur + 1 := nsSqrt_two_le_succ _
  suffices hwp : WP w nsRecomputeDeltaCode x fun y t =>
      t ≤ 7 * S + 10 ∧ y.Bounded w ∧ y.mem = x.mem ∧ NSBaseRegs n mCap base y ∧
      y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMatchCnt = x.regs nsMatchCnt ∧
      y.regs nsMEpoch = x.regs nsMCur ∧ y.regs nsDelta = S + 1 ∧
      (∀ i : Fin rNS, i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i) by
    obtain ⟨y, t, he, ht, rest⟩ := hwp
    exact ⟨y, he.mono ht, rest⟩
  refine WP.bounded hb ?_
  wram_exec * [nsRecomputeDeltaCode]
  · refine WP.name fun z₀ hz₀ => ?_
    have hbz0 : z₀.Bounded w := by
      subst hz₀
      wram_bounded <;> exact hVal.of_le (by omega)
    subst hz₀
    obtain ⟨z₁, hl_ex, hbz1, hzm1, hzr1, hme1, ht11⟩ :=
      nsSqrtLoop_exec hVal hbr hmc_le 0 _ (Nat.zero_le S) hbz0 rfl
        (fun i hi => by
          rw [Data.set_regs_of_ne (nsSqrtKeep_ne i nsT2 hi (by simp)),
            Data.set_regs_of_ne (nsSqrtKeep_ne i nsT1 hi (by simp)),
            Data.set_regs_of_ne (nsSqrtKeep_ne i nsT0 hi (by simp)),
            Data.set_regs_of_ne (nsSqrtKeep_ne i nsT0 hi (by simp)),
            Data.set_regs_of_ne (nsSqrtKeep_ne i nsMEpoch hi (by simp))])
        (by wram_simp)
        (by
          wram_simp
          omega)
        (by wram_simp) (by wram_simp)
    refine WP.of_execWithin hl_ex ?_
    have hbr1 : NSBaseRegs n mCap base z₁ :=
      nsBaseRegs_of_eq hbr (fun i hi => hzr1 i (Or.inl (by omega)))
    wram_exec *
    · intro hby
      refine ⟨by omega, hby, hzm1,
        nsBaseRegs_of_eq hbr1 (fun i hi =>
          Data.set_regs_of_ne (nsSqrtKeep_ne i nsDelta (Or.inl (by omega)) (by simp)) _),
        by wram_simp [hzr1 nsMCur (Or.inl (by decide))],
        (Data.set_regs_of_ne (by decide : nsMatchCnt ≠ nsDelta) _).trans
          (hzr1 nsMatchCnt (Or.inr (Or.inl rfl))),
        by wram_simp [hme1], Data.set_regs_self _ _ _,
        fun i hi => by
          rw [Data.set_regs_of_ne
            (nsSqrtKeep_ne i nsDelta (by rcases hi with h | h | h <;> simp [h]) (by simp)),
            hzr1 i (by rcases hi with h | h | h <;> simp [h])]⟩

theorem nsUpdateEpochGrowCode_exec {n mCap w base : ℕ}
    (hVal : Fits w (4 * n + 4 * mCap + 32)) {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (hmc_le : x.regs nsMCur ≤ mCap) (hdelta : x.regs nsDelta = Nat.sqrt (2 * x.regs nsMEpoch) + 1)
    (hle2 : x.regs nsMEpoch ≤ 2 * x.regs nsMCur) (hinc : x.regs nsMCur ≤ 2 * x.regs nsMEpoch + 1) :
    ∃ y, ExecWithin w nsUpdateEpochGrowCode x y (7 * Nat.sqrt (2 * x.regs nsMCur) + 14) ∧
    y.Bounded w ∧ y.mem = x.mem ∧ NSBaseRegs n mCap base y ∧
    y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMatchCnt = x.regs nsMatchCnt ∧
    y.regs nsDelta = Nat.sqrt (2 * y.regs nsMEpoch) + 1 ∧ x.regs nsDelta ≤ y.regs nsDelta ∧
    y.regs nsMCur ≤ 2 * y.regs nsMEpoch ∧ y.regs nsMEpoch ≤ 2 * y.regs nsMCur ∧
    neimanSolomonPotential y ≤ neimanSolomonPotential x ∧
    (∀ i : Fin rNS, i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i) := by
  have hme_le : x.regs nsMEpoch ≤ 2 * mCap := by omega
  suffices hwp : WP w nsUpdateEpochGrowCode x fun y t =>
      t ≤ 7 * Nat.sqrt (2 * x.regs nsMCur) + 14 ∧ y.Bounded w ∧ y.mem = x.mem ∧
      NSBaseRegs n mCap base y ∧
      y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMatchCnt = x.regs nsMatchCnt ∧
      y.regs nsDelta = Nat.sqrt (2 * y.regs nsMEpoch) + 1 ∧ x.regs nsDelta ≤ y.regs nsDelta ∧
      y.regs nsMCur ≤ 2 * y.regs nsMEpoch ∧ y.regs nsMEpoch ≤ 2 * y.regs nsMCur ∧
      neimanSolomonPotential y ≤ neimanSolomonPotential x ∧
      (∀ i : Fin rNS, i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i) by
    obtain ⟨y, t, he, ht, rest⟩ := hwp
    exact ⟨y, he.mono ht, rest⟩
  refine WP.bounded hb ?_
  by_cases hgt : x.regs nsMEpoch + x.regs nsMEpoch < x.regs nsMCur
  · wram_exec * [nsUpdateEpochGrowCode, hgt]
    · refine WP.name fun z₀ hz₀ => ?_
      have hbz0 : z₀.Bounded w := by
        subst hz₀
        wram_bounded
        exact hVal.of_le (by omega)
      have hbr0 : NSBaseRegs n mCap base z₀ := by
        subst hz₀
        exact nsBaseRegs_of_eq hbr fun i hi =>
          Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsT0) _
      subst hz₀
      obtain ⟨y, hy_ex, hyb, hym, hbry, hmc, hmt, hme, hdl, harg⟩ :=
        nsRecomputeDeltaCode_exec hVal hbz0 hbr0 (by
          wram_simp
          exact hmc_le)
      wram_simp at hmc hmt hme hdl
      refine WP.of_execWithin hy_ex fun _ => ⟨by
          wram_simp
          omega, hyb, hym, hbry, hmc, hmt,
        by rw [hdl, hme],
        by
          rw [hdl, hdelta]
          wram_simp
          exact Nat.sqrt_le_sqrt (by omega),
        by omega, by omega, by simp [neimanSolomonPotential, hmc, hme],
        fun i hi => (harg i hi).trans (by rcases hi with rfl | rfl | rfl <;> wram_simp)⟩
  · wram_exec * [nsUpdateEpochGrowCode, hgt]
    · intro hby
      have hreg (i : Fin rNS) (hi : i.val ≤ 27) :
          ((x.set nsT0 (x.regs nsMEpoch + x.regs nsMEpoch)).set nsT6 0).regs i = x.regs i := by
        simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
      exact ⟨by omega, hby, rfl, nsBaseRegs_of_eq hbr fun i hi => hreg i (by omega),
        hreg nsMCur (by decide), hreg nsMatchCnt (by decide),
        (hreg nsDelta (by decide)).trans (hreg nsMEpoch (by decide) ▸ hdelta),
        (hreg nsDelta (by decide)).symm.le,
        (hreg nsMCur (by decide)).symm ▸ (hreg nsMEpoch (by decide)).symm ▸ by omega,
        (hreg nsMCur (by decide)).symm ▸ (hreg nsMEpoch (by decide)).symm ▸ hle2,
        (neimanSolomonPotential_supported fun i hi => hreg i (by
          simp [nsInputReg] at hi
          omega)).le,
        fun i hi => by rcases hi with rfl | rfl | rfl <;> exact hreg _ (by decide)⟩

/-! ### Free-Neighbor Head Characterization, Active Invariant, and Pairwise Matching -/

theorem nsAdjOwner_mkUnordered {n mCap : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {h : Fin (2 * mCap)} {u w : Fin n}
    {e : UndirectedEdge n} (hopt : handles ⟨h.val / 2, by omega⟩ = some e)
    (hown : nsAdjOwner handles h = some u)
    (hw : w = if h.val % 2 = 0 then e.hi else e.lo) (hne : w ≠ u) :
    e = UndirectedEdge.mkUnordered w u hne := by
  rcases e with ⟨lo, hi, hlt⟩
  simp only [nsAdjOwner, hopt] at hown
  by_cases hp : h.val % 2 = 0 <;> simp only [hp, ↓reduceIte, Option.some.injEq] at hown hw
  · subst hown hw
    simp [UndirectedEdge.mkUnordered, not_lt.mpr hlt.le]
  · subst hown hw
    simp [UndirectedEdge.mkUnordered, hlt]

theorem nsFreeHead_pos_spec {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) {v : Fin n} (hpos : 0 < nsFreeHeadOf n base x v) :
    ∃ (h : Fin (2 * mCap)) (w : Fin n) (hne : w ≠ v), nsFreeHeadOf n base x v = h.val + 1 ∧
    nsHeToOf n mCap base x h = w.val ∧ vfree w = true ∧
    ∃ eid, handles eid = some (UndirectedEdge.mkUnordered w v hne) := by
  obtain ⟨fl, hDll⟩ := hG.free_dll
  have hind := hDll.ind v
  generalize hhv : nsFreeHeadOf n base x v = hv at hind
  generalize hfl : fl v = L at hind
  cases hind with
  | nil => omega
  | @cons h _ _ _ =>
    have hown : nsFreeOwner handles vfree h = some v := (hDll.mem_iff v h).mp (by simp [hfl])
    have hadj : nsAdjOwner handles h = some v := by
      simp only [nsFreeOwner, nsAdjOwner] at hown ⊢
      cases ho : handles ⟨h.val / 2, by omega⟩ with
      | none => simp [ho] at hown
      | some e =>
        simp only [ho] at hown ⊢
        by_cases hp : h.val % 2 = 0 <;> simp only [hp, ↓reduceIte] at hown ⊢ <;>
          split_ifs at hown <;> exact hown
    obtain ⟨e, w, hopt, hw_def, hw_ne, hto, _, _⟩ := nsHeTo_of_adjOwner hG hadj
    have hvf : vfree w = true := by
      simp only [nsFreeOwner, hopt] at hown
      by_cases hp : h.val % 2 = 0 <;> simp only [hp, ↓reduceIte] at hown hw_def <;> subst hw_def <;>
        cases h1 : vfree _ <;> simp [h1] at hown ⊢
    exact ⟨h, w, hw_ne, rfl, hto, hvf, ⟨h.val / 2, by omega⟩,
      hopt.trans (congrArg some (nsAdjOwner_mkUnordered hopt hadj hw_def hw_ne))⟩

theorem nsFreeHead_zero_iff {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) (v : Fin n) : nsFreeHeadOf n base x v = 0 ↔
    ∀ (u : Fin n) (hne : u ≠ v), vfree u = true →
    ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered u v hne) := by
  obtain ⟨fl, hDll⟩ := hG.free_dll
  constructor
  · intro h0 u hne hvf ⟨eid, heid⟩
    have hmem : ∃ h : Fin (2 * mCap), nsFreeOwner handles vfree h = some v := by
      simp only [UndirectedEdge.mkUnordered] at heid
      split_ifs at heid with hlt
      · exact ⟨⟨2 * eid.val + 1, by omega⟩, by
          have hdiv : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by
            dsimp
            omega)
          simp [nsFreeOwner, hdiv, heid, hvf]⟩
      · exact ⟨⟨2 * eid.val, by omega⟩, by
          simp [nsFreeOwner, heid, show (2 * eid.val) % 2 = 0 by omega, hvf]⟩
    obtain ⟨h, hh⟩ := hmem
    have hin : h ∈ fl v := (hDll.mem_iff v h).mpr hh
    have hind := h0 ▸ hDll.ind v
    generalize hfl : fl v = L at hind hin
    cases hind
    cases hin
  · intro hno
    by_contra hne0
    obtain ⟨_, w, hne, _, _, hvf, hex⟩ := nsFreeHead_pos_spec hG (Nat.pos_of_ne_zero hne0)
    exact hno w hne hvf hex

/-- Active-operation representation invariant for `NeimanSolomon`, allowing a set `pend` of
temporarily unsettled unmatched vertices omitted from neighbors' free lists. -/
structure NSActiveInv (n mCap w base : ℕ) (handles : Fin mCap → Option (UndirectedEdge n))
    (mate : Fin n → Option (Fin n)) (vfree : Fin n → Bool) (pend : Finset (Fin n))
    (x : Data rNS) : Prop where
  /-- All machine registers and memory words fit in `w` bits. -/
  bounded : x.Bounded w
  /-- Persistent base-address and constant registers `0..18` match the arena layout. -/
  baseRegs : NSBaseRegs n mCap base x
  /-- Epoch degree threshold `delta = Nat.sqrt (2 * mEpoch) + 1`. -/
  delta_eq : x.regs nsDelta = Nat.sqrt (2 * x.regs nsMEpoch) + 1
  /-- Current active edge count does not exceed `2 * mEpoch`. -/
  mCur_le_two_mEpoch : x.regs nsMCur ≤ 2 * x.regs nsMEpoch
  /-- Graph-structure invariant with free-list bitset `vfree`. -/
  graphInv : NSGraphInv n mCap base handles vfree x
  /-- Matching-array invariant synchronized with `mate`. -/
  mateInv : NSMateInv n mCap base handles mate x
  /-- `vfree v` holds iff `v` is unmatched and not in `pend`. -/
  vfree_iff : ∀ v : Fin n, vfree v = true ↔ mate v = none ∧ v ∉ pend
  /-- Every pending vertex is unmatched. -/
  pend_unmatched : ∀ v ∈ pend, mate v = none
  /-- No edge joins two `vfree` vertices (no length-1 augmenting path among settled free
  vertices). -/
  no_len1_aug : ∀ u v (hne : u ≠ v), vfree u = true → vfree v = true →
    ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered u v hne)
  /-- No matched edge joins distinct `vfree` vertices (no length-3 augmenting path among settled
  free vertices). -/
  no_len3_aug : ∀ u v, mate u = some v → ∀ fu fv, fu ≠ fv → vfree fu = true → vfree fv = true →
    ∀ h1 : min fu u < max fu u, (∃ eid, handles eid = some ⟨min fu u, max fu u, h1⟩) →
    ∀ h2 : min fv v < max fv v, ¬∃ eid, handles eid = some ⟨min fv v, max fv v, h2⟩

theorem nsActiveInv_to_state {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {x : Data rNS} (hA : NSActiveInv n mCap w base handles mate vfree ∅ x)
    (hle2 : x.regs nsMEpoch ≤ 2 * x.regs nsMCur)
    (hdeg : ∀ u, mate u = none → nsDegOf n base x u ≤ 2 * x.regs nsDelta) :
    ∃ s : DynamicMatchingHandleState n mCap, s.handles = handles ∧ s.mate = mate ∧
    NSInv n mCap w base s x := by
  obtain ⟨hb, hbr, hdel, hle1, hG, hM, hvf, _, hlen1, hlen3⟩ := hA
  have hvfeq : vfree = fun u => (mate u).isNone := by
    funext u
    cases hm : mate u with
    | none => simp [Option.isNone, (hvf u).mpr ⟨hm, by simp⟩]
    | some _ =>
      cases hv : vfree u with
      | false => rfl
      | true =>
        have := ((hvf u).mp hv).left
        rw [hm] at this
        cases this
  let es : Finset (UndirectedEdge n) :=
    Finset.univ.biUnion fun eid : Fin mCap => (handles eid).toFinset
  have hmem_es : ∀ e, e ∈ es ↔ ∃ eid, handles eid = some e := fun e => by
    simp only [es, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
      Option.mem_def]
  let s : DynamicMatchingHandleState n mCap :=
    { edgeSet := es, mate := mate, mate_symm := hM.mate_symm, mate_irrefl := hM.mate_irrefl
      mate_mem_edges := fun u v h huv => (hmem_es _).mpr (hM.mate_mem u v h huv)
      no_len1_aug := fun e he => by
        obtain ⟨eid, heid⟩ := (hmem_es e).mp he
        by_contra hnot
        simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hnot
        have h1 : vfree e.lo = true := (hvf e.lo).mpr ⟨hnot.left, by simp⟩
        have h2 : vfree e.hi = true := (hvf e.hi).mpr ⟨hnot.right, by simp⟩
        rcases e with ⟨lo, hi, hlt⟩
        refine hlen1 lo hi (ne_of_lt hlt) h1 h2 ⟨eid, ?_⟩
        simp only [UndirectedEdge.mkUnordered, hlt, ↓reduceDIte]
        exact heid
      no_len3_aug := fun u v huv fu fv hne hfu hfv h1 hm1 h2 hm2 => by
        rw [Option.isNone_iff_eq_none] at hfu hfv
        exact hlen3 u v huv fu fv hne ((hvf fu).mpr ⟨hfu, by simp⟩) ((hvf fv).mpr ⟨hfv, by simp⟩)
          h1 ((hmem_es _).mp hm1) h2 ((hmem_es _).mp hm2)
      handles := handles
      handles_inj := hG.handles_inj
      mem_edgeSet_iff := hmem_es }
  exact ⟨s, rfl, rfl, hb, hbr, hdel, hle1, hle2, hvfeq ▸ hG, hM, hdeg⟩

/-- Framing record preserved across matching repair routines. -/
structure NSFrame (n mCap base : ℕ) (x y : Data rNS) : Prop where
  mCur_eq : y.regs nsMCur = x.regs nsMCur
  mEpoch_eq : y.regs nsMEpoch = x.regs nsMEpoch
  delta_eq : y.regs nsDelta = x.regs nsDelta
  args_eq : ∀ i : Fin rNS, i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i
  deg_eq : ∀ v : Fin n, nsDegOf n base y v = nsDegOf n base x v
  act_eq : ∀ a, base + 5 * n ≤ a → a < base + 5 * n + 4 * mCap → y.mem a = x.mem a
  mod : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem

theorem NSFrame.trans {n mCap base : ℕ} {x y z : Data rNS}
    (h1 : NSFrame n mCap base x y) (h2 : NSFrame n mCap base y z) : NSFrame n mCap base x z :=
  ⟨h2.mCur_eq.trans h1.mCur_eq, h2.mEpoch_eq.trans h1.mEpoch_eq, h2.delta_eq.trans h1.delta_eq,
   fun i hi => (h2.args_eq i hi).trans (h1.args_eq i hi),
   fun v => (h2.deg_eq v).trans (h1.deg_eq v),
   fun a ha1 ha2 => (h2.act_eq a ha1 ha2).trans (h1.act_eq a ha1 ha2),
   esModifies_trans h1.mod h2.mod⟩

theorem NSFrame.of_reg_mem {n mCap base : ℕ} {x y : Data rNS}
    (hreg : ∀ i : Fin rNS, i.val ≤ 27 → i ≠ nsMatchCnt → y.regs i = x.regs i)
    (hdeg : ∀ v : Fin n, nsDegOf n base y v = nsDegOf n base x v)
    (hact : ∀ a, base + 5 * n ≤ a → a < base + 5 * n + 4 * mCap → y.mem a = x.mem a)
    (hmod : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem) :
    NSFrame n mCap base x y :=
  ⟨hreg nsMCur (by decide) (by decide), hreg nsMEpoch (by decide) (by decide),
   hreg nsDelta (by decide) (by decide),
   fun i hi => by rcases hi with rfl | rfl | rfl <;> exact hreg _ (by decide) (by decide),
   hdeg, hact, hmod⟩

theorem NSFrame.of_mem_eq {n mCap base : ℕ} {x y : Data rNS}
    (hreg : ∀ i : Fin rNS, i.val ≤ 27 → y.regs i = x.regs i) (hmem : y.mem = x.mem) :
    NSFrame n mCap base x y :=
  NSFrame.of_reg_mem (fun i hi _ => hreg i hi) (fun _ => congrFun hmem _)
    (fun a _ _ => congrFun hmem a) (hmem.symm ▸ Modifies.refl _ _)

theorem nsActiveInv_mk {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {pend : Finset (Fin n)} {x y : Data rNS}
    (hby : y.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (hdel : x.regs nsDelta = Nat.sqrt (2 * x.regs nsMEpoch) + 1)
    (hle1 : x.regs nsMCur ≤ 2 * x.regs nsMEpoch)
    (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hGy : NSGraphInv n mCap base handles vfree y) (hMy : NSMateInv n mCap base handles mate y)
    (hvf : ∀ u : Fin n, vfree u = true ↔ mate u = none ∧ u ∉ pend)
    (hpm : ∀ u ∈ pend, mate u = none)
    (hlen1 : ∀ (a b : Fin n) (hab : a ≠ b), vfree a = true → vfree b = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered a b hab))
    (hlen3 : ∀ (a b : Fin n), mate a = some b → ∀ (fu fv : Fin n), fu ≠ fv →
      vfree fu = true → vfree fv = true →
      ∀ h1 : min fu a < max fu a, (∃ eid, handles eid = some ⟨min fu a, max fu a, h1⟩) →
      ∀ h2 : min fv b < max fv b, ¬∃ eid, handles eid = some ⟨min fv b, max fv b, h2⟩) :
    NSActiveInv n mCap w base handles mate vfree pend y where
  bounded := hby
  baseRegs := nsBaseRegs_of_eq hbr (fun i hi => hreg i (by omega))
  delta_eq := by
    rw [hreg nsDelta (by decide), hreg nsMEpoch (by decide)]
    exact hdel
  mCur_le_two_mEpoch := by
    rw [hreg nsMCur (by decide), hreg nsMEpoch (by decide)]
    exact hle1
  graphInv := hGy
  mateInv := hMy
  vfree_iff := hvf
  pend_unmatched := hpm
  no_len1_aug := hlen1
  no_len3_aug := hlen3

theorem nsFreeToggle_of_eq {n mCap w base : ℕ} (addFree : Bool) (rU : Fin rNS)
    (hrU : rU = nsT0 ∨ rU = nsT1)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {u : Fin n}
    {x z : Data rNS} (hbr : NSBaseRegs n mCap base x)
    (hG : NSGraphInv n mCap base handles vfree x) (hvu : vfree u = !addFree)
    (hbz : z.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 27 → z.regs i = x.regs i)
    (hmem : z.mem = x.mem) (hru : z.regs rU = u.val) :
    ∃ y, ExecWithin w (if addFree then nsMarkFreeCode rU else nsMarkNotFreeCode rU) z y
        (27 * nsDegOf n base x u + 7) ∧
      y.Bounded w ∧ (∀ i : Fin rNS, i.val ≤ 27 → y.regs i = x.regs i) ∧
      (∀ i : Fin rNS, i = nsT0 ∨ i = nsT1 → y.regs i = z.regs i) ∧
      (∀ a, a < base + 3 * n ∨ (base + 5 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
        base + 5 * n + 12 * mCap ≤ a → y.mem a = x.mem a) ∧
      NSGraphInv n mCap base handles (Function.update vfree u addFree) y := by
  have hbrz := nsBaseRegs_of_eq hbr (fun i hi => hreg i (by omega))
  have hGz := nsGraphInv_of_mem (hreg nsMCur (by decide)) (fun _ _ _ => congrFun hmem _) hG
  obtain ⟨y, hy_ex, hyb, hyr, hym, hyG⟩ :=
    nsFreeToggle_exec addFree rU hrU hSpace hVal hbz hbrz hru hGz hvu
  have hdeg : nsDegOf n base z u = nsDegOf n base x u := congrFun hmem _
  exact ⟨y, hdeg ▸ hy_ex, hyb, fun i hi => (hyr i (Or.inl (by omega))).trans (hreg i hi),
    fun i hi => hyr i (Or.inr hi), fun a ha => (hym a ha).trans (congrFun hmem a), hyG⟩

theorem nsActiveInv_of_mem_eq {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {pend : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree pend x)
    (hby : y.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 22 → y.regs i = x.regs i)
    (hmem : y.mem = x.mem) : NSActiveInv n mCap w base handles mate vfree pend y where
  bounded := hby
  baseRegs := nsBaseRegs_of_eq hA.baseRegs (fun i hi => hreg i (by omega))
  delta_eq := by
    rw [hreg nsDelta (by decide), hreg nsMEpoch (by decide)]
    exact hA.delta_eq
  mCur_le_two_mEpoch := by
    rw [hreg nsMCur (by decide), hreg nsMEpoch (by decide)]
    exact hA.mCur_le_two_mEpoch
  graphInv := nsGraphInv_of_mem (hreg nsMCur (by decide))
    (fun _ _ _ => congrFun hmem _) hA.graphInv
  mateInv := nsMateInv_of_mem (hreg nsMatchCnt (by decide))
    (fun _ _ _ => congrFun hmem _) hA.mateInv
  vfree_iff := hA.vfree_iff
  pend_unmatched := hA.pend_unmatched
  no_len1_aug := hA.no_len1_aug
  no_len3_aug := hA.no_len3_aug

theorem nsActiveInv_insert_head {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x) :
    mate u = none ∧ vfree u = false := by
  refine ⟨hA.pend_unmatched u (Finset.mem_insert_self u restP), ?_⟩
  cases hv : vfree u with
  | false => rfl
  | true => exact absurd (Finset.mem_insert_self u restP) ((hA.vfree_iff u).mp hv).right

theorem nsMateOf_update_pair {n base : ℕ} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} {a b : Fin n} {va vb : Option (Fin n)}
    (hM : ∀ u, nsMateOf base x u = match mate u with | none => 0 | some v => v.val + 1)
    (hma : y.mem (base + a.val) = match va with | none => 0 | some v => v.val + 1)
    (hmb : y.mem (base + b.val) = match vb with | none => 0 | some v => v.val + 1)
    (hmo : ∀ v : Fin n, v ≠ a → v ≠ b → y.mem (base + v.val) = x.mem (base + v.val)) :
    ∀ u, nsMateOf base y u = match Function.update (Function.update mate a va) b vb u with
      | none => 0 | some v => v.val + 1 := fun u => by
  by_cases hu1 : u = b
  · subst hu1
    simp [nsMateOf, hmb]
  · by_cases hu2 : u = a
    · subst hu2
      simp [hu1, nsMateOf, hma]
    · simp only [Function.update_of_ne hu1, Function.update_of_ne hu2, nsMateOf]
      exact (hmo u hu2 hu1).trans (hM u)

theorem filter_isSome_update_pair {n : ℕ} (mate : Fin n → Option (Fin n))
    {a b : Fin n} (va vb : Option (Fin n)) (hva : va.isSome = true) (hvb : vb.isSome = true) :
    (Finset.univ.filter fun u : Fin n =>
        (Function.update (Function.update mate a va) b vb u).isSome) =
      insert b (insert a (Finset.univ.filter fun u : Fin n => (mate u).isSome)) := by
  rw [Finset.filter_apply_update_of_pos (Finset.mem_univ b)
      (fun _ (o : Option (Fin n)) => o.isSome = true) (Function.update mate a va) vb hvb,
    Finset.filter_apply_update_of_pos (Finset.mem_univ a)
      (fun _ (o : Option (Fin n)) => o.isSome = true) mate va hva]

theorem nsMod_free {n mCap base : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hm : ∀ a, a < base + 3 * n ∨ (base + 5 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
    base + 5 * n + 12 * mCap ≤ a → m₂ a = m₁ a) :
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint m₁ m₂ := fun a ha => by
  simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
  exact hm a (by omega)

theorem nsMod_dll {n mCap base : ℕ} {m₁ m₂ : ℕ → ℕ} (isF : Bool)
    (hm : ∀ a, (if isF then a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
    base + 5 * n + 12 * mCap ≤ a
    else a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
    base + 5 * n + 8 * mCap ≤ a) → m₂ a = m₁ a) :
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint m₁ m₂ := fun a ha => by
  simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
  cases isF <;> exact hm a (by
    simp
    omega)

theorem nsMatchPair_mateInv {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} {a b : Fin n} (hab : a ≠ b) (ha : mate a = none) (hb_m : mate b = none)
    (hedge : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered a b hab))
    (hM : NSMateInv n mCap base handles mate x) (hmc : y.regs nsMatchCnt = x.regs nsMatchCnt + 1)
    (hma : y.mem (base + a.val) = b.val + 1) (hmb : y.mem (base + b.val) = a.val + 1)
    (hmo : ∀ v : Fin n, v ≠ a → v ≠ b → y.mem (base + v.val) = x.mem (base + v.val)) :
    NSMateInv n mCap base handles
    (Function.update (Function.update mate a (some b)) b (some a)) y := by
  refine ⟨nsMateOf_update_pair hM.mate_eq hma hmb hmo, ?_, ?_, ?_, ?_⟩
  · have hfilt := filter_isSome_update_pair mate (a := a) (b := b) (some b) (some a) rfl rfl
    have hna : a ∉ Finset.univ.filter fun u : Fin n => (mate u).isSome := by simp [ha]
    have hnb : b ∉ Finset.univ.filter fun u : Fin n => (mate u).isSome := by simp [hb_m]
    have hmc0 := hM.matchCnt_eq
    rw [hfilt]
    finset_card
  · intro u v huv
    by_cases hu1 : u = b <;> by_cases hu2 : u = a <;> subst_vars
    · exact absurd rfl hab
    · simp only [Function.update_self, Option.some.injEq] at huv
      subst huv
      simp [hab]
    · simp only [Function.update_of_ne hu1, Function.update_self, Option.some.injEq] at huv
      subst huv
      simp
    · simp only [Function.update_of_ne hu1, Function.update_of_ne hu2] at huv
      have hsym := hM.mate_symm u v huv
      have hv1 : v ≠ b := fun e => by simp [e, hb_m] at hsym
      have hv2 : v ≠ a := fun e => by simp [e, ha] at hsym
      simp [hv1, hv2, hsym]
  · intro u hu
    by_cases hu1 : u = b <;> by_cases hu2 : u = a <;> subst_vars
    · exact hab rfl
    · exact hab (by simpa using hu)
    · exact hab.symm (by simpa [hu1] using hu)
    · exact hM.mate_irrefl u (by simpa [hu1, hu2] using hu)
  · intro u v hlt huv
    obtain ⟨eid, heid⟩ := hedge
    by_cases hu1 : u = b <;> by_cases hu2 : u = a <;> subst_vars
    · exact absurd rfl hab
    · obtain rfl : a = v := Option.some.inj (by simpa using huv)
      exact ⟨eid, heid.trans (congrArg some
        (by simp [UndirectedEdge.mkUnordered, not_lt.mpr hlt.le]))⟩
    · obtain rfl : b = v := Option.some.inj (by simpa [hu1] using huv)
      exact ⟨eid, heid.trans (congrArg some (by simp [UndirectedEdge.mkUnordered, hlt]))⟩
    · exact hM.mate_mem u v hlt (by simpa [hu1, hu2] using huv)

theorem nsMatchPairCode_exec {n mCap w base : ℕ} (rA rB : Fin rNS)
    (hr : (rA = nsT0 ∧ rB = nsT1) ∨ (rA = nsT0 ∧ rB = nsT2) ∨ (rA = nsArg1 ∧ rB = nsArg2))
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {a b : Fin n} {x : Data rNS} (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (hra : x.regs rA = a.val) (hrb : x.regs rB = b.val)
    (hab : a ≠ b) (ha : mate a = none) (hb_m : mate b = none)
    (hedge : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered a b hab))
    (hM : NSMateInv n mCap base handles mate x) :
    ∃ y, ExecWithin w (nsMatchPairCode rA rB) x y 7 ∧ y.Bounded w ∧
    (∀ i : Fin rNS, i ≠ nsMatchCnt → i ≠ nsT6 → i ≠ nsT7 → y.regs i = x.regs i) ∧
    y.regs nsMatchCnt = x.regs nsMatchCnt + 1 ∧
    (∀ addr, addr < base ∨ base + n ≤ addr → y.mem addr = x.mem addr) ∧
    NSMateInv n mCap base handles
    (Function.update (Function.update mate a (some b)) b (some a)) y := by
  have ⟨ha_lt, hb_lt⟩ : _ ∧ _ := ⟨a.isLt, b.isLt⟩
  have hmc_le : x.regs nsMatchCnt ≤ n := by
    have := hM.matchCnt_eq
    have : (Finset.univ.filter fun u : Fin n => (mate u).isSome).card ≤ n :=
      (Finset.card_le_univ _).trans (by simp)
    omega
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · refine WP.exists_execWithin (WP.bounded hb ?_)
    wram_exec * [nsMatchPairCode, hra, hrb]
    · intro hby
      exact ⟨le_rfl, hby, fun i h1 h2 h3 => by
          simp only [Data.write_regs, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2,
            Data.set_regs_of_ne h3],
        by wram_simp, fun addr haddr => by rcases haddr with h1 | h2 <;> wram_simp,
        nsMatchPair_mateInv hab ha hb_m hedge hM (by wram_simp)
          (by wram_simp [Fin.val_ne_of_ne hab]) (by wram_simp)
          (fun v hv1 hv2 => by wram_simp [Fin.val_ne_of_ne hv1, Fin.val_ne_of_ne hv2])⟩

theorem nsAdjHalfEdge_tgt_inj {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {adjLists : Fin n → List (Fin (2 * mCap))} {x : Data rNS} {u : Fin n}
    (hG : NSGraphInv n mCap base handles vfree x)
    (hDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    {h₁ h₂ : Fin (2 * mCap)} (hm₁ : h₁ ∈ adjLists u) (hm₂ : h₂ ∈ adjLists u)
    (heq : (match handles ⟨h₁.val / 2, by omega⟩ with
        | none => u | some e => if h₁.val % 2 = 0 then e.hi else e.lo) =
      (match handles ⟨h₂.val / 2, by omega⟩ with
        | none => u | some e => if h₂.val % 2 = 0 then e.hi else e.lo)) :
    h₁ = h₂ := by
  have ho1 : nsAdjOwner handles h₁ = some u := (hDll.mem_iff u h₁).mp hm₁
  have ho2 : nsAdjOwner handles h₂ = some u := (hDll.mem_iff u h₂).mp hm₂
  obtain ⟨e₁, w₁, hopt1, hw1, hne1, _, _, _⟩ := nsHeTo_of_adjOwner hG ho1
  obtain ⟨e₂, w₂, hopt2, hw2, _, _, _, _⟩ := nsHeTo_of_adjOwner hG ho2
  simp only [hopt1, hopt2] at heq
  rw [← hw1, ← hw2] at heq
  subst heq
  have he_eq : e₁ = e₂ := (nsAdjOwner_mkUnordered hopt1 ho1 hw1 hne1).trans
    (nsAdjOwner_mkUnordered hopt2 ho2 hw2 hne1).symm
  have heid_eq : (⟨h₁.val / 2, by omega⟩ : Fin mCap) = ⟨h₂.val / 2, by omega⟩ :=
    hG.handles_inj _ _ e₁ hopt1 (he_eq ▸ hopt2)
  have hdiv_eq : h₁.val / 2 = h₂.val / 2 := congrArg Fin.val heid_eq
  have hmod_eq : h₁.val % 2 = h₂.val % 2 := by
    subst he_eq
    simp only [nsAdjOwner, hopt1] at ho1
    simp only [nsAdjOwner, hopt2] at ho2
    by_cases p1 : h₁.val % 2 = 0 <;> by_cases p2 : h₂.val % 2 = 0 <;>
      simp only [p1, p2, ↓reduceIte, Option.some.injEq] at ho1 ho2
    · omega
    · exact absurd (ho1.trans ho2.symm) (ne_of_lt e₁.lt)
    · exact absurd (ho2.trans ho1.symm) (ne_of_lt e₁.lt)
    · omega
  exact Fin.ext (by omega)

end Cslib.DataStructure.DynamicGraph
