/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.NeimanSolomon.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.FinCases

/-!
# Neiman–Solomon Dynamic Matching: DLL Operations, Framing, Initialization, and Queries

This module proves execution correctness for the Word-RAM doubly-linked list primitives
(`nsDllPushCode`, `nsDllPopCode`), memory-framing and degree-sum lemmas for `NSGraphInv`,
`NSMateInv`, and `NSInv`, span allocation (`nsAllocSpan`), initialization (`nsInitSetup`), and
the `O(1)` worst-case queries (`nsMatchedMateCode`, `nsMatchingSizeCode`).

## Main results

* `Cslib.DataStructure.DynamicGraph.nsDllPushCode_exec`, `nsDllPopCode_exec`: Word-RAM execution
  specs for head insertion and node removal on both adjacency and free-neighbor DLLs.
* `Cslib.DataStructure.DynamicGraph.nsInv_supported`, `nsGraphInv_sum_deg`, `nsGraphInv_deg_le`:
  framing and degree-sum bounds for the quiescent invariant.
* `Cslib.DataStructure.DynamicGraph.nsAllocSpan_exec`, `nsInitSetup_exec`: arena allocation and
  initialization into the empty matching state.
* `Cslib.DataStructure.DynamicGraph.nsMatchedMateCode_exec`, `nsMatchingSizeCode_exec`: `O(1)`
  worst-case query correctness preserving `NSInv` and potential.

## Implementation notes

* `nsDllPushCode_exec` and `nsDllPopCode_exec` parameterize over `isFree : Bool` so both the
  incident adjacency lists (`false`) and the free-neighbor lists (`true`) share a single proof.
* Query proofs project named fields directly from `structure NSInv` (`hinv.bounded`,
  `hinv.baseRegs`, `hinv.mateInv`) instead of nested conjunction projections.
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM
open scoped Cslib.WordRAM

/-! ### Doubly-Linked List Push and Pop on WordRAM -/

theorem nsDllPushCode_exec {n mCap w base : ℕ} (isFree : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    {v₀ : Fin n} {h₀ : Fin (2 * mCap)} {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (hOwn : x.regs nsT3 = v₀.val) (hNod : x.regs nsT4 = h₀.val) (hDll : DLLInv n (2 * mCap)
    (fun v => x.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
    (fun h => x.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
      h.val))
    (fun h => x.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
      h.val)) owner lists) (hFresh : owner h₀ = none) :
    ∃ y, ExecWithin w (nsDllPushCode isFree) x y 14 ∧ y.Bounded w ∧
    (∀ i : Fin rNS, i ≠ nsT6 → i ≠ nsT7 → y.regs i = x.regs i) ∧ (∀ a,
    (if isFree then a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a
    else a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 8 * mCap ≤ a) → y.mem a = x.mem a) ∧ DLLInv n (2 * mCap)
    (fun v => y.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
    (fun h => y.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
      h.val))
    (fun h => y.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
      h.val)) (Function.update owner h₀ (some v₀)) (Function.update lists v₀ (h₀ :: lists v₀)) := by
  have hv₀ := v₀.isLt
  have hh₀ := h₀.isLt
  have hhd_le := hDll.head_bounds v₀
  have hne_oh : x.mem ((if isFree then base + 3 * n else base + 2 * n) + v₀.val) ≠ h₀.val + 1 := by
    intro h1
    obtain ⟨_, ho⟩ := hDll.head_mem h1
    simp [hFresh] at ho
  cases isFree <;>
  · simp only [nsDllPushCode, Bool.false_eq_true, ↓reduceIte] at hDll hhd_le hne_oh ⊢
    refine WP.exists_execWithin (WP.bounded hb ?_)
    wram_exec *
    all_goals
      intro hby
      refine ⟨by omega, hby, fun i h1 h2 => by
          simp only [Data.write_regs, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2],
        fun a ha => by rcases ha with ha | ⟨ha1, ha2⟩ | ha <;> wram_simp,
        hDll.push hFresh (fun v => ?_) (fun z => ?_) (fun z => ?_)⟩
      · by_cases hv : v = v₀
        · subst hv
          wram_simp
        · have := Fin.val_ne_of_ne hv
          simp only [hv, ↓reduceIte]
          wram_simp
      · by_cases hz : z = h₀
        · subst hz
          wram_simp
        · have := Fin.val_ne_of_ne hz
          simp only [hz, ↓reduceIte]
          wram_simp
      · by_cases hz : z = h₀
        · subst hz
          wram_simp
        · have := Fin.val_ne_of_ne hz
          simp only [hz, ↓reduceIte]
          split_ifs with hoh
          · first
              | omega
              | rw [hoh]
                wram_simp
          · wram_simp

theorem nsDllPopCode_exec {n mCap w base : ℕ} (isFree : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    {v₀ : Fin n} {h₀ : Fin (2 * mCap)} {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (hOwn : x.regs nsT3 = v₀.val) (hNod : x.regs nsT4 = h₀.val) (hDll : DLLInv n (2 * mCap)
    (fun v => x.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
    (fun h => x.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
      h.val))
    (fun h => x.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
      h.val)) owner lists) (hMem : owner h₀ = some v₀) :
    ∃ y, ExecWithin w (nsDllPopCode isFree) x y 15 ∧ y.Bounded w ∧
    (∀ i : Fin rNS, i ≠ nsT5 → i ≠ nsT6 → i ≠ nsT7 → y.regs i = x.regs i) ∧ (∀ a,
    (if isFree then a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a
    else a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 8 * mCap ≤ a) → y.mem a = x.mem a) ∧ DLLInv n (2 * mCap)
    (fun v => y.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
    (fun h => y.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
      h.val))
    (fun h => y.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
      h.val)) (Function.update owner h₀ none) (Function.update lists v₀ ((lists v₀).erase h₀)) := by
  have hv₀ := v₀.isLt
  have hh₀ := h₀.isLt
  obtain ⟨hp_le, hq_le⟩ := hDll.prev_next_bounds hMem
  cases isFree <;>
  · simp only [nsDllPopCode, Bool.false_eq_true, ↓reduceIte] at hDll hp_le hq_le ⊢
    refine WP.exists_execWithin (WP.bounded hb ?_)
    wram_exec *
    all_goals
      intro hby
      refine ⟨by omega, hby, fun i h1 h2 h3 => by
          simp only [Data.write_regs, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2,
            Data.set_regs_of_ne h3],
        fun a ha => by rcases ha with ha | ⟨ha1, ha2⟩ | ha <;> wram_simp,
        hDll.pop hMem (fun v => ?_) (fun z => ?_) (fun z => ?_)⟩
      · by_cases hv : v = v₀
        · subst hv
          split_ifs with h1 <;> first | omega | wram_simp
        · have := Fin.val_ne_of_ne hv
          simp only [hv, false_and, ↓reduceIte]
          wram_simp
      · split_ifs with h1
        · first
            | omega
            | rw [h1]
              wram_simp
        · wram_simp
      · split_ifs with h1
        · first
            | omega
            | rw [h1]
              wram_simp
        · wram_simp

/-! ### Framing and Degree-Sum Bounds -/

theorem nsGraphInv_of_mem {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x y : Data rNS}
    (hmc : y.regs nsMCur = x.regs nsMCur)
    (hmem : ∀ a, base + n ≤ a → a < base + neimanSolomonSpace n mCap → y.mem a = x.mem a)
    (hG : NSGraphInv n mCap base handles vfree x) : NSGraphInv n mCap base handles vfree y := by
  have hm (a : ℕ) (h1 : base + n ≤ a) (h2 : a < base + 5 * n + 12 * mCap) : y.mem a = x.mem a :=
    hmem a h1 (by wram_omega)
  have hact : ∀ i < x.regs nsMCur, nsActOf n base y i = nsActOf n base x i := fun i hi => by
    have hmle : x.regs nsMCur ≤ mCap := by
      rw [hG.mCur_eq]
      exact (Finset.card_le_univ _).trans (by simp)
    exact hm _ (by omega) (by omega)
  have hpos : nsPosOf n mCap base y = nsPosOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hm a (by omega) (by omega)
  have hto : nsHeToOf n mCap base y = nsHeToOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hm a (by omega) (by omega)
  have hvf : nsVFreeOf n base y = nsVFreeOf n base x :=
    memSlice_eq fun a h1 h2 => hm a (by omega) (by omega)
  have hdeg : nsDegOf n base y = nsDegOf n base x :=
    memSlice_eq fun a h1 h2 => hm a (by omega) (by omega)
  obtain ⟨adjL, hAdjD, hAdjLen⟩ := hG.adj_dll
  obtain ⟨freeL, hFreeD⟩ := hG.free_dll
  refine ⟨hG.handles_inj, hmc.trans hG.mCur_eq,
    fun i hi => by
      rw [hmc] at hi
      rw [hact i hi]
      exact hG.act_lt i hi,
    fun i hi => by
      have hi' : i < x.regs nsMCur := hmc ▸ hi
      simpa only [hact i hi', hpos] using hG.act_mem i hi',
    fun eid he => by
      have hpm := hG.pos_mem eid he
      refine ⟨?_, ?_⟩
      · rw [hmc, hpos]
        exact hpm.left
      · rw [hpos, hact _ hpm.left]
        exact hpm.right,
    fun eid e he => by
      rw [hto]
      exact hG.heTo_eq eid e he,
    fun u => by
      rw [hvf]
      exact hG.vfree_eq u,
    ⟨adjL, DLLInv.of_mem_eq (fun a h1 h2 => hm a (by omega) (by omega))
        (fun a h1 h2 => hm a (by omega) (by omega))
        (fun a h1 h2 => hm a (by omega) (by omega)) hAdjD,
      fun v => by
        rw [hdeg]
        exact hAdjLen v⟩,
    ⟨freeL, DLLInv.of_mem_eq (fun a h1 h2 => hm a (by omega) (by omega))
        (fun a h1 h2 => hm a (by omega) (by omega))
        (fun a h1 h2 => hm a (by omega) (by omega)) hFreeD⟩⟩

theorem nsMateInv_of_mem {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} (hmc : y.regs nsMatchCnt = x.regs nsMatchCnt)
    (hmem : ∀ a, base ≤ a → a < base + n → y.mem a = x.mem a)
    (hM : NSMateInv n mCap base handles mate x) : NSMateInv n mCap base handles mate y :=
  ⟨fun u => (hmem _ (by omega) (by
      have := u.isLt
      omega)).trans (hM.mate_eq u),
   hmc.symm ▸ hM.matchCnt_eq, hM.mate_symm, hM.mate_irrefl, hM.mate_mem⟩

theorem nsInv_supported {n mCap w base : ℕ} {s : DynamicMatchingHandleState n mCap}
    {x x' : Data rNS} (hreg : ∀ i : Fin rNS, nsInputReg i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (neimanSolomonSpace n mCap)).footprint, x'.mem a = x.mem a)
    (hb' : x'.Bounded w) (h : NSInv n mCap w base s x) : NSInv n mCap w base s x' := by
  obtain ⟨_, hbr, hdel, hle1, hle2, hG, hM, hdeg⟩ := h
  have hm (a : ℕ) (h1 : base ≤ a) (h2 : a < base + neimanSolomonSpace n mCap) :
      x'.mem a = x.mem a :=
    hmem a (by
      simp only [Block.mem_footprint, Block.Owns]
      omega)
  have hr_mc : x'.regs nsMCur = x.regs nsMCur := hreg nsMCur (by decide)
  have hr_me : x'.regs nsMEpoch = x.regs nsMEpoch := hreg nsMEpoch (by decide)
  have hr_dl : x'.regs nsDelta = x.regs nsDelta := hreg nsDelta (by decide)
  have hr_mt : x'.regs nsMatchCnt = x.regs nsMatchCnt := hreg nsMatchCnt (by decide)
  refine ⟨hb', nsBaseRegs_of_eq hbr (fun i hi => hreg i (by
      simp [nsInputReg]
      omega)),
    ?_, ?_, ?_,
    nsGraphInv_of_mem hr_mc (fun a h1 h2 => hm a (by omega) h2) hG,
    nsMateInv_of_mem hr_mt (fun a h1 h2 => hm a h1 (by wram_omega)) hM, ?_⟩
  · rw [hr_dl, hr_me]
    exact hdel
  · rw [hr_mc, hr_me]
    exact hle1
  · rw [hr_mc, hr_me]
    exact hle2
  · intro u hu
    rw [hr_dl]
    change x'.mem (base + n + u.val) ≤ _
    rw [hm _ (by omega) (by
      have := u.isLt
      wram_omega)]
    exact hdeg u hu

theorem neimanSolomonPotential_supported {x x' : Data rNS}
    (hreg : ∀ i : Fin rNS, nsInputReg i = false → x'.regs i = x.regs i) :
    neimanSolomonPotential x' = neimanSolomonPotential x := by
  simp only [neimanSolomonPotential, hreg nsMCur (by decide), hreg nsMEpoch (by decide)]

theorem nsGraphInv_mCur_le {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) : x.regs nsMCur ≤ mCap := by
  rw [hG.mCur_eq]
  exact (Finset.card_le_univ _).trans (by simp)

theorem nsGraphInv_sum_deg {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) :
    ∑ v : Fin n, nsDegOf n base x v = 2 * x.regs nsMCur := by
  obtain ⟨adjLists, hDll, hdeg⟩ := hG.adj_dll
  have hcard : ∀ v : Fin n, nsDegOf n base x v =
      (Finset.univ.filter fun h : Fin (2 * mCap) => nsAdjOwner handles h = some v).card := by
    intro v
    rw [hdeg v, ← List.toFinset_card_of_nodup (hDll.ind v).nodup]
    congr 1
    ext h
    simp [hDll.mem_iff]
  simp_rw [hcard]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun v : Fin n =>
        Finset.univ.filter fun h : Fin (2 * mCap) => nsAdjOwner handles h = some v) :=
    fun u _ v _ huv => by
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h hu hv
      rw [hu, Option.some.injEq] at hv
      exact huv hv
  rw [← Finset.card_biUnion hdisj]
  have hbi : (Finset.univ.biUnion fun v : Fin n =>
      Finset.univ.filter fun h : Fin (2 * mCap) => nsAdjOwner handles h = some v) =
      Finset.univ.filter fun h : Fin (2 * mCap) => (handles ⟨h.val / 2, by omega⟩).isSome := by
    ext h
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    cases hopt : handles ⟨h.val / 2, by omega⟩ with
    | none => simp [nsAdjOwner, hopt]
    | some e => by_cases hp : h.val % 2 = 0 <;> simp [nsAdjOwner, hopt, hp]
  rw [hbi, hG.mCur_eq]
  -- Pair active handles `eid` with half-edge parity bit `b : Fin 2` via `(eid, b) ↦ 2 * eid + b`.
  let S := Finset.univ.filter fun eid : Fin mCap => (handles eid).isSome
  have hbij : (Finset.univ.filter fun h : Fin (2 * mCap) =>
      (handles ⟨h.val / 2, by omega⟩).isSome).card = (S ×ˢ (Finset.univ : Finset (Fin 2))).card :=
    Finset.card_bij (fun h _ => (⟨h.val / 2, by omega⟩, ⟨h.val % 2, by omega⟩))
      (fun h hh => by simpa [S] using hh)
      (fun a _ b _ h => Fin.ext (by
        have h1 := congrArg (fun p : Fin mCap × Fin 2 => p.1.val) h
        have h2 := congrArg (fun p : Fin mCap × Fin 2 => p.2.val) h
        dsimp at h1 h2
        omega))
      (fun p hp => by
        simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨⟨2 * p.1.val + p.2.val, by omega⟩, ?_, ?_⟩
        · have hd : (⟨(2 * p.1.val + p.2.val) / 2, by omega⟩ : Fin mCap) = p.1 :=
            Fin.ext (by
              dsimp
              omega)
          simpa [hd] using hp
        · exact Prod.ext (Fin.ext (by
              dsimp
              omega))
            (Fin.ext (by
              dsimp
              omega)))
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  change S.card * 2 = 2 * S.card
  omega

theorem nsGraphInv_deg_le {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) (v : Fin n) :
    nsDegOf n base x v ≤ 2 * x.regs nsMCur :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
    (nsGraphInv_sum_deg hG).le

/-! ### Calling Convention, Arena Allocation, Initialization, and Queries -/

theorem nsArguments_fit {n mCap w : ℕ} (hVal : Fits w (4 * n + 4 * mCap + 32))
    (o : DynamicMatchingOp n mCap) (i : Fin rNS) : Fits w (neimanSolomonEncode o i) := by
  cases o with
  | matchingSize => exact hVal.of_le (by simp [neimanSolomonEncode])
  | matchedMate u =>
    simp only [neimanSolomonEncode]
    split_ifs <;> exact hVal.of_le (by
      have := u.isLt
      omega)
  | insertEdge eid e =>
    simp only [neimanSolomonEncode]
    have := eid.isLt
    have := e.lo.isLt
    have := e.hi.isLt
    split_ifs <;> exact hVal.of_le (by omega)
  | deleteEdge eid =>
    simp only [neimanSolomonEncode]
    split_ifs <;> exact hVal.of_le (by
      have := eid.isLt
      omega)

theorem nsEncode_matches {n mCap : ℕ} (o : DynamicMatchingOp n mCap) (regs : Fin rNS → ℕ) :
    neimanSolomonArgMatch o
      (fun i => if nsInputReg i then neimanSolomonEncode o i else regs i) := by
  cases o <;> simp [neimanSolomonArgMatch, neimanSolomonEncode, nsInputReg]

theorem nsIncCur_eval {w : ℕ} {x : Data rNS} (h1 : x.regs nsO = 1)
    (hfit : Fits w (x.regs nsCur + 1)) :
    (Op.exactBin .add nsCur nsCur nsO).eval w x = some (x.set nsCur (x.regs nsCur + 1)) := by
  simp [Op.eval_exactBin, BinOp.evalExact, Data.put, h1, hfit]

theorem nsAllocSpan_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) {x : Data rNS}
    (hfr : x.regs nsFrontier = base)
    (hpar : ∀ j : Fin 2, x.regs ((![nsN, nsMCap] : Fin 2 → Fin rNS) j) = ![n, mCap] j) :
    ∃ x₁, ExecWithin w nsAllocSpan x x₁ 18 ∧ x₁.mem = x.mem ∧
    x₁.regs nsBase = base ∧ x₁.regs nsFrontier = base + neimanSolomonSpace n mCap ∧
    (∀ j : Fin 2, x₁.regs ((![nsN, nsMCap] : Fin 2 → Fin rNS) j) = ![n, mCap] j) := by
  have hn : x.regs nsN = n := by simpa using hpar 0
  have hm : x.regs nsMCap = mCap := by simpa using hpar 1
  wram_exec [nsAllocSpan, hfr, hn, hm]
  · refine ⟨rfl, by wram_simp, by
        wram_simp [neimanSolomonSpace]
        omega,
      fun j => ?_⟩
    fin_cases j <;> first | exact hn | exact hm

private theorem dllInv_empty_zero {n cap : ℕ} {head : Fin n → ℕ} {prev next : Fin cap → ℕ}
    {owner : Fin cap → Option (Fin n)} (h0 : ∀ v, head v = 0) (ho : ∀ h, owner h = none) :
    DLLInv n cap head prev next owner (fun _ => []) :=
  ⟨fun v => h0 v ▸ .nil, fun _ h => by simp [ho h], fun _ h hh => by simp [ho h] at hh,
   fun _ h _ hh => by simp [ho h] at hh, fun _ h _ hh => by simp [ho h] at hh⟩

theorem nsInitSetup_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    (hVal : Fits w (4 * n + 4 * mCap + 32)) {x₁ : Data rNS}
    (hb : x₁.Bounded w) (hba : x₁.regs nsBase = base)
    (hfr : x₁.regs nsFrontier = base + neimanSolomonSpace n mCap)
    (hpar : ∀ j : Fin 2, x₁.regs ((![nsN, nsMCap] : Fin 2 → Fin rNS) j) = ![n, mCap] j)
    (hz : ∀ a ∈ (Block.mk base (neimanSolomonSpace n mCap)).footprint, x₁.mem a = 0) :
    ∃ y, ExecWithin w nsInitSetup x₁ y 20 ∧ y.regs nsFrontier = base + neimanSolomonSpace n mCap ∧
    NSInv n mCap w base (DynamicMatchingHandleState.empty n mCap) y ∧
    neimanSolomonPotential y ≤ 0 ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x₁.mem y.mem := by
  have hn : x₁.regs nsN = n := by simpa using hpar 0
  have hm : x₁.regs nsMCap = mCap := by simpa using hpar 1
  have hz0 (a : ℕ) (h1 : base ≤ a) (h2 : a < base + neimanSolomonSpace n mCap) : x₁.mem a = 0 :=
    hz a (by
      simp only [Block.mem_footprint, Block.Owns]
      omega)
  refine WP.exists_execWithin (WP.bounded hb ?_)
  wram_exec * [nsInitSetup]
  · intro hby
    refine ⟨le_rfl, by regs_frame, ?_,
      by
        simp only [neimanSolomonPotential]
        wram_simp
        omega,
      Modifies.refl _ _⟩
    refine ⟨hby, ?_, by
        wram_simp
        simp,
      by wram_simp, by wram_simp, ?_, ?_, fun u _ => by
      change x₁.mem (base + n + u.val) ≤ _
      have := u.isLt
      rw [hz0 _ (by omega) (by wram_omega)]
      omega⟩
    · constructor
      all_goals wram_simp *
      all_goals omega
    · refine ⟨fun _ _ _ h => (nomatch h),
        by
          wram_simp
          simp [DynamicMatchingHandleState.empty],
        fun i hi => by wram_simp at hi, fun i hi => by wram_simp at hi,
        fun _ h => by simp [DynamicMatchingHandleState.empty] at h, fun _ _ h => (nomatch h),
        fun u => by
          change x₁.mem (base + 4 * n + u.val) = _
          have := u.isLt
          rw [hz0 _ (by omega) (by wram_omega)]
          simp [DynamicMatchingHandleState.empty, DynamicMatchingState.empty],
        ⟨fun _ => [], dllInv_empty_zero (fun v => hz0 _ (by omega) (by
              have := v.isLt
              wram_omega))
            (fun _ => by simp [nsAdjOwner, DynamicMatchingHandleState.empty]),
          fun v => hz0 _ (by omega) (by
            have := v.isLt
            wram_omega)⟩,
        ⟨fun _ => [], dllInv_empty_zero (fun v => hz0 _ (by omega) (by
              have := v.isLt
              wram_omega))
            (fun _ => by simp [nsFreeOwner, DynamicMatchingHandleState.empty])⟩⟩
    · refine ⟨fun u => by
          change x₁.mem (base + u.val) = _
          have := u.isLt
          rw [hz0 _ (by omega) (by wram_omega)]
          simp [DynamicMatchingHandleState.empty, DynamicMatchingState.empty],
        by
          wram_simp
          simp [DynamicMatchingHandleState.empty, DynamicMatchingState.empty],
        fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩

theorem nsMatchedMateCode_exec {n mCap w base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (u : Fin n)
    (hinv : NSInv n mCap w base s x) (harg : x.regs nsArg0 = u.val) :
    ∃ y, Exec w nsMatchedMateCode x y 2 ∧ y.mem = x.mem ∧
    neimanSolomonDecode (mCap := mCap) (.matchedMate u) y.regs = some (s.mate u) ∧
    NSInv n mCap w base s y ∧ neimanSolomonPotential y = neimanSolomonPotential x := by
  have hb := hinv.bounded
  have hbr := hinv.baseRegs
  have hM := hinv.mateInv
  have hu := u.isLt
  have hfit : Fits w (base + u.val) := by
    have := hbr.regs_frontier ▸ hb.left nsFrontier
    wram_omega
  let x₂ := (x.set nsT0 (base + u.val)).set nsOut (x.mem (base + u.val))
  have he : Exec w nsMatchedMateCode x x₂ 2 := by
    apply WP.Exact.exec
    wram_exec * [nsMatchedMateCode, x₂]
    rfl
  have hreg : ∀ i : Fin rNS, nsInputReg i = false → x₂.regs i = x.regs i := fun i hi => by
    have h1 : i ≠ nsOut := fun h => by
      subst h
      simp [nsInputReg] at hi
    have h2 : i ≠ nsT0 := fun h => by
      subst h
      simp [nsInputReg] at hi
    simp only [x₂, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2]
  have hbx₂ : x₂.Bounded w := by
    dsimp only [x₂]
    wram_bounded
  refine ⟨x₂, he, rfl, ?_, nsInv_supported hreg (fun _ _ => rfl) hbx₂ hinv,
    neimanSolomonPotential_supported hreg⟩
  have hmu : x.mem (base + u.val) = match s.mate u with | none => 0 | some v => v.val + 1 :=
    hM.mate_eq u
  simp only [neimanSolomonDecode, x₂, Data.set_regs_self]
  cases hm : s.mate u with
  | none =>
    rw [hm] at hmu
    simp [hmu]
  | some v =>
    rw [hm] at hmu
    simp [hmu, v.isLt]

theorem nsMatchingSizeCode_exec {n mCap w base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (hinv : NSInv n mCap w base s x) :
    ∃ y, Exec w nsMatchingSizeCode x y 1 ∧ y.mem = x.mem ∧
    y.regs nsOut = (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2 ∧
    NSInv n mCap w base s y ∧ neimanSolomonPotential y = neimanSolomonPotential x := by
  have hb := hinv.bounded
  have hM := hinv.mateInv
  let y := x.set nsOut (x.regs nsMatchCnt)
  have he : Exec w nsMatchingSizeCode x y 1 := Exec.op (by simp [Op.eval_copy, y])
  have hreg : ∀ i : Fin rNS, nsInputReg i = false → y.regs i = x.regs i := fun i hi =>
    Data.set_regs_of_ne (fun h => by
      subst h
      simp [nsInputReg] at hi) _
  have hby : y.Bounded w := by
    dsimp only [y]
    wram_bounded
  refine ⟨y, he, rfl, ?_, nsInv_supported hreg (fun _ _ => rfl) hby hinv,
    neimanSolomonPotential_supported hreg⟩
  simp only [y, Data.set_regs_self]
  have := hM.matchCnt_eq
  omega

end Cslib.DataStructure.DynamicGraph
