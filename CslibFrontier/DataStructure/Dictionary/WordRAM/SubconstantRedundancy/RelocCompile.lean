/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Generic Two-Phase Relocation Bytecode Compiler

This module compiles arbitrary partial functions `target : ℕ → ℕ` on `[0, n')` (encoding
`none ↦ 0`, `some src ↦ src + 1` with `target dst ≤ n'`) into at most `2 * n'` micro-instructions
decoded by `LeafMinimapReplace.evalRelocOps` (`op = 0`: copy `src → dst`; `op = 1`: load
`reg := slots[src]`; `op = 2`: store `slots[dst] := reg`), with zero dependencies on
`DynamicMatching` or leaf minimap structures beyond `Bitstream` (packed bitfield access) and
`LeafMinimapReplace.evalRelocOps`. It is original formalization infrastructure toward `#5349`
([LiLiangYuZhou2024]).

Both a pure specification (`emitRelocPure`) and a bitstream-backed parameter-free (`¬ReadsWidth`)
Word-RAM program (`emitRelocGenProg`) are provided:

1. **Phase 1 (DAG path peeling):** Repeatedly locates an active `dst < n'` with in-degree `0` in
   `target`, emits `op = 0` (`src → dst`), and clears `target[dst] := 0`.
2. **Phase 2 (Cycle decomposition via temporary register):** Traces each remaining active cycle
   starting at `start`, emitting `op = 1` (`load start`), `op = 0` along the cycle, and `op = 2`
   (`store cur`) upon returning to `start`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocPure`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RelocEmitEnv`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocPure_len_le`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocPure_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocPure_spec_zero`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocPure_frame`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocPure_code_lt`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RelocEmitEnv.Valid.w_pos`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_emitRelocGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.emitRelocGenProg_framedTriple`

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Finset

/-! ### 1. Pure 2-phase relocation compiler -/

/-- Pure single-step scan testing whether `arr st.1 = 1 + dst` while preserving `st.2`. -/
@[expose] def hasRefStepPure (arr : ℕ → ℕ) (dst : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  (st.1 + 1, if arr st.1 = 1 + dst then 1 else st.2)

private theorem hasRefStepPure_inv (arr : ℕ → ℕ) (dst : ℕ) :
    ∀ k : ℕ,
      let out := (hasRefStepPure arr dst)^[k] (0, 0)
      out.1 = k ∧ (out.2 = 0 ∨ out.2 = 1) ∧ (out.2 = 0 ↔ ∀ j < k, arr j ≠ 1 + dst)
  | 0 => ⟨rfl, Or.inl rfl, by simp⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hk1, hk01, hkiff⟩ := hasRefStepPure_inv arr dst k
    dsimp only [hasRefStepPure]
    rw [hk1, Nat.forall_lt_succ_right]
    by_cases hk : arr k = 1 + dst
    · simp [hk]
    · exact ⟨rfl, by simp [hk, hk01], by simp [hk, hkiff]⟩

/-- Pure bounded scan returning `0` iff no `j < n'` satisfies `arr j = 1 + dst`. -/
@[expose] def hasRefPure (n' : ℕ) (arr : ℕ → ℕ) (dst : ℕ) : ℕ :=
  ((hasRefStepPure arr dst)^[n'] (0, 0)).2

private theorem hasRefPure_spec (n' : ℕ) (arr : ℕ → ℕ) (dst : ℕ) :
    hasRefPure n' arr dst = 0 ↔ ∀ j < n', arr j ≠ 1 + dst :=
  (hasRefStepPure_inv arr dst n').2.2

/-- Pure scan step locating an active coordinate `dst` with no incoming edge `1 + dst`. -/
@[expose] def findLeafDstStepPure (n' : ℕ) (arr : ℕ → ℕ)
    (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (dst, found, bestDst, bestSrc) := st
  if found = 1 then (dst + 1, 1, bestDst, bestSrc)
  else if arr dst = 0 then (dst + 1, 0, bestDst, bestSrc)
  else if hasRefPure n' arr dst = 0 then (dst + 1, 1, dst, arr dst - 1)
  else (dst + 1, 0, bestDst, bestSrc)

private theorem findLeafDstStepPure_inv (n' : ℕ) (arr : ℕ → ℕ) :
    ∀ k : ℕ,
      let out := (findLeafDstStepPure n' arr)^[k] (0, 0, 0, 0)
      out.1 = k ∧
      ((out.2.1 = 0 ∧ ∀ j < k, arr j ≠ 0 → ∃ d < n', arr d = 1 + j) ∨
       (out.2.1 = 1 ∧ out.2.2.1 < k ∧ arr out.2.2.1 = 1 + out.2.2.2 ∧
         ∀ d < n', arr d ≠ 1 + out.2.2.1))
  | 0 => ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hk1, hinv⟩ := findLeafDstStepPure_inv n' arr k
    dsimp only [findLeafDstStepPure]
    rw [hk1]
    rcases hinv with ⟨hf0, hprev⟩ | ⟨hf1, hbd, harr_bd, hno_bd⟩
    · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
      by_cases hz : arr k = 0
      · rw [ite_eq_left hz]
        exact ⟨rfl, Or.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨hprev, fun hnz => absurd hz hnz⟩⟩⟩
      · rw [ite_eq_right hz]
        by_cases href : hasRefPure n' arr k = 0
        · rw [ite_eq_left href]
          dsimp only
          exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_self k, by omega,
            (hasRefPure_spec n' arr k).mp href⟩⟩
        · rw [ite_eq_right href]
          have hex : ∃ d < n', arr d = 1 + k := by_contra fun hall =>
            href ((hasRefPure_spec n' arr k).mpr fun d hd h => hall ⟨d, hd, h⟩)
          exact ⟨rfl, Or.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨hprev, fun _ => hex⟩⟩⟩
    · rw [hf1, ite_eq_left rfl]
      exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_of_lt hbd, harr_bd, hno_bd⟩⟩

private theorem findLeafDstPure_spec (n' : ℕ) (arr : ℕ → ℕ) :
    let out := ((findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)).2
    (out.1 = 0 ∧ ∀ dst < n', arr dst ≠ 0 → ∃ d < n', arr d = 1 + dst) ∨
    (out.1 = 1 ∧ out.2.1 < n' ∧ arr out.2.1 = 1 + out.2.2 ∧ ∀ d < n', arr d ≠ 1 + out.2.1) :=
  (findLeafDstStepPure_inv n' arr n').2

/-- One Phase 1 leaf-peeling step emitting a direct move `encodeRelocOp n' 0 src dst`. -/
@[expose] def relocPhase1StepPure (n' : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) :
    (ℕ → ℕ) × ℕ × (ℕ → ℕ) :=
  let (arr, numOps, code) := st
  let (_, found, dst, src) := (findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)
  if found = 1 then
    (Function.update arr dst 0, numOps + 1,
      Function.update code numOps (encodeRelocOp n' 0 src dst))
  else
    st

/-- Pure scan step locating the first active slot `b` with `arr b ≠ 0`. -/
@[expose] def findFirstNzStepPure (arr : ℕ → ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (b, found, bestB) := st
  if found = 1 then (b + 1, 1, bestB)
  else if arr b = 0 then (b + 1, 0, bestB)
  else (b + 1, 1, b)

private theorem findFirstNzStepPure_inv (arr : ℕ → ℕ) :
    ∀ k : ℕ,
      let out := (findFirstNzStepPure arr)^[k] (0, 0, 0)
      out.1 = k ∧
      ((out.2.1 = 0 ∧ ∀ j < k, arr j = 0) ∨ (out.2.1 = 1 ∧ out.2.2 < k ∧ arr out.2.2 ≠ 0))
  | 0 => ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hk1, hinv⟩ := findFirstNzStepPure_inv arr k
    dsimp only [findFirstNzStepPure]
    rw [hk1]
    rcases hinv with ⟨hf0, h0⟩ | ⟨hf1, hb_lt, hnz⟩
    · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
      by_cases hzb : arr k = 0
      · rw [ite_eq_left hzb]
        exact ⟨rfl, Or.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨h0, hzb⟩⟩⟩
      · rw [ite_eq_right hzb]
        exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_self k, hzb⟩⟩
    · rw [hf1, ite_eq_left rfl]
      exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_of_lt hb_lt, hnz⟩⟩

private theorem findFirstNzPure_spec (n' : ℕ) (arr : ℕ → ℕ) :
    let out := ((findFirstNzStepPure arr)^[n'] (0, 0, 0)).2
    (out.1 = 0 ∧ ∀ b < n', arr b = 0) ∨ (out.1 = 1 ∧ out.2 < n' ∧ arr out.2 ≠ 0) :=
  (findFirstNzStepPure_inv arr n').2

/-- One cycle-tracing step emitting moves along the cycle starting at `start`. -/
@[expose] def traceCycleStepPure (n' start : ℕ)
    (st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ)) : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ) :=
  let (((done, cur), arr), curOps, code) := st
  if done = 1 then
    st
  else
    let sv := arr cur
    let arr' := Function.update arr cur 0
    let s := sv - 1
    if s = start then
      (((1, cur), arr'), curOps + 1, Function.update code curOps (encodeRelocOp n' 2 0 cur))
    else
      (((0, s), arr'), curOps + 1, Function.update code curOps (encodeRelocOp n' 0 s cur))

/-- One Phase 2 cycle-decomposition step emitting save-to-register and cycle moves. -/
@[expose] def relocPhase2StepPure (n' : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) :
    (ℕ → ℕ) × ℕ × (ℕ → ℕ) :=
  let (arr, numOps, code) := st
  let (_, found, start) := (findFirstNzStepPure arr)^[n'] (0, 0, 0)
  if found = 1 then
    let code₁ := Function.update code numOps (encodeRelocOp n' 1 start 0)
    let ((_, arrOut), opsCodeOut) :=
      (traceCycleStepPure n' start)^[n'] (((0, start), arr), numOps + 1, code₁)
    (arrOut, opsCodeOut)
  else
    st

/-- Pure 2-phase compiler mapping a partial function `target : ℕ → ℕ` (encoding `none ↦ 0`,
`some src ↦ src + 1` on `dst < n'`) into `(numOps, code)` with `numOps ≤ 2 * n'` such that whenever
`∀ dst < n', target dst ≤ n'`, `evalRelocOps n' code numOps 0 (slots, initReg)` writes
`slots src` to every `dst` with `target dst = src + 1`. -/
@[expose] def emitRelocPure (n' : ℕ) (target : ℕ → ℕ) : ℕ × (ℕ → ℕ) :=
  let res := (relocPhase2StepPure n')^[n'] ((relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0))
  res.2

private def activeRelocSet (n' : ℕ) (arr : ℕ → ℕ) : Finset ℕ :=
  (Finset.range n').filter fun b => arr b ≠ 0

private theorem activeRelocSet_card_le (n' : ℕ) (arr : ℕ → ℕ) :
    (activeRelocSet n' arr).card ≤ n' :=
  (card_filter_le _ _).trans (by rw [card_range])

private theorem activeRelocSet_card_pos {n' dst : ℕ} {arr : ℕ → ℕ}
    (hdst : dst < n') (hnz : arr dst ≠ 0) :
    1 ≤ (activeRelocSet n' arr).card :=
  card_pos.mpr ⟨dst, mem_filter.mpr ⟨mem_range.mpr hdst, hnz⟩⟩

private theorem activeRelocSet_erase {n' dst : ℕ} {arr : ℕ → ℕ}
    (hdst : dst < n') (hnz : arr dst ≠ 0) :
    (activeRelocSet n' (Function.update arr dst 0)).card + 1 = (activeRelocSet n' arr).card := by
  have hmem : dst ∈ activeRelocSet n' arr := mem_filter.mpr ⟨mem_range.mpr hdst, hnz⟩
  have hset : activeRelocSet n' (Function.update arr dst 0) =
      (activeRelocSet n' arr).erase dst := by
    ext x
    by_cases hx : x = dst <;> simp [activeRelocSet, hx]
  have hpos := activeRelocSet_card_pos hdst hnz
  rw [hset, card_erase_of_mem hmem]
  omega

private theorem iterate_inv_or_fixed {σ : Type*} {f : σ → σ} {I Q : σ → Prop} {μ : σ → ℕ}
    (hstep : ∀ s, I s → I (f s) ∧ (μ (f s) + 1 ≤ μ s ∨ (f s = s ∧ Q s))) :
    ∀ k s, I s → I (f^[k] s) ∧ (μ (f^[k] s) + k ≤ μ s ∨ Q (f^[k] s))
  | 0, s, hs => ⟨hs, Or.inl (Nat.le_refl _)⟩
  | k + 1, s, hs => by
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, hprog⟩ := hstep s hs
    rcases hprog with hdec | ⟨hfix, hq⟩
    · obtain ⟨h2, hprog2⟩ := iterate_inv_or_fixed hstep k (f s) h1
      exact ⟨h2, hprog2.imp (fun h => by omega) id⟩
    · rw [hfix, Function.iterate_fixed hfix k]
      exact ⟨hs, Or.inr hq⟩

private structure RelocInv (α : Type*) (n' : ℕ) (B : ℕ → Prop) (target : ℕ → ℕ)
    (arr : ℕ → ℕ) (numOps : ℕ) (code : ℕ → ℕ) : Prop where
  sub : ∀ b < n', arr b ≠ 0 → arr b = target b
  zero : ∀ b < n', target b = 0 → arr b = 0
  code_ok : ∀ t < numOps, B (code t)
  eval : ∀ (slots₀ : ℕ → α) (reg₀ : α),
    let slots := (evalRelocOps n' code numOps 0 (slots₀, reg₀)).1
    (∀ b < n', target b ≠ 0 → arr b = 0 → slots b = slots₀ (target b - 1)) ∧
    (∀ b < n', (∃ d < n', arr d = 1 + b) → slots b = slots₀ b) ∧
    (∀ b < n', target b = 0 → slots b = slots₀ b)

private theorem relocInv_init (α : Type*) (n' : ℕ) (B : ℕ → Prop) (target : ℕ → ℕ) :
    RelocInv α n' B target target 0 (fun _ => 0) :=
  ⟨fun _ _ _ => rfl, fun _ _ h => h, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ => ⟨fun _ _ hnz h0 => absurd h0 hnz, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

private theorem update_sub {n' dst : ℕ} {target arr : ℕ → ℕ}
    (hsub : ∀ b < n', arr b ≠ 0 → arr b = target b) {b : ℕ} (hb : b < n')
    (hnz : Function.update arr dst 0 b ≠ 0) : Function.update arr dst 0 b = target b := by
  have hbc : b ≠ dst := fun h => by simp [h] at hnz
  rw [Function.update_of_ne hbc] at hnz ⊢
  exact hsub b hb hnz

private theorem update_zero {n' dst : ℕ} {target arr : ℕ → ℕ}
    (hzero : ∀ b < n', target b = 0 → arr b = 0) {b : ℕ} (hb : b < n')
    (ht0 : target b = 0) : Function.update arr dst 0 b = 0 := by
  by_cases hbc : b = dst
  · exact hbc ▸ Function.update_self ..
  · rw [Function.update_of_ne hbc]
    exact hzero b hb ht0

private theorem update_code_ok {B : ℕ → Prop} {cap v : ℕ} {code : ℕ → ℕ}
    (hbds : ∀ t < cap, B (code t)) (hv : B v) {t : ℕ} (ht : t < cap + 1) :
    B (Function.update code cap v t) := by
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | ht_lt
  · simpa using hv
  · simpa [ne_of_lt ht_lt] using hbds t ht_lt

private theorem eval_update_slots {α : Type*} {n' cur : ℕ} {target arr : ℕ → ℕ}
    {slots slots₀ : ℕ → α} {val : α}
    (hzero : ∀ b < n', target b = 0 → arr b = 0) (hcur : cur < n') (hcur_nz : arr cur ≠ 0)
    (hval : val = slots₀ (target cur - 1))
    (he1 : ∀ b < n', target b ≠ 0 → arr b = 0 → slots b = slots₀ (target b - 1))
    (he3 : ∀ b < n', target b = 0 → slots b = slots₀ b) :
    let arr' := Function.update arr cur 0
    let slots' := Function.update slots cur val
    (∀ b < n', target b ≠ 0 → arr' b = 0 → slots' b = slots₀ (target b - 1)) ∧
    (∀ b < n', target b = 0 → slots' b = slots₀ b) := by
  refine ⟨fun b hb htnz ha0 => ?_, fun b hb ht0 => ?_⟩
  · by_cases hbc : b = cur
    · subst hbc
      simpa using hval
    · rw [Function.update_of_ne hbc]
      exact he1 b hb htnz (by simpa [hbc] using ha0)
  · have hbc : b ≠ cur := fun h => hcur_nz (hzero cur hcur (h ▸ ht0))
    rw [Function.update_of_ne hbc]
    exact he3 b hb ht0

private theorem relocPhase1StepPure_card (n' cap : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ))
    (hpot : st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap) :
    let st' := relocPhase1StepPure n' st
    st'.2.1 + 2 * (activeRelocSet n' st'.1).card ≤ cap ∧
    ((activeRelocSet n' st'.1).card + 1 ≤ (activeRelocSet n' st.1).card ∨
     (st' = st ∧ ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)) := by
  rcases st with ⟨arr, numOps, code⟩
  unfold relocPhase1StepPure
  dsimp only at hpot ⊢
  rcases findLeafDstPure_spec n' arr with ⟨hf0, hall_ref⟩ | ⟨hf1, hdst_lt, harr_dst, _⟩
  · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
    exact ⟨hpot, Or.inr ⟨rfl, hall_ref⟩⟩
  · rw [hf1, ite_eq_left rfl]
    set dst := ((findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)).2.2.1
    dsimp only at hdst_lt harr_dst ⊢
    have hcard := activeRelocSet_erase (arr := arr) hdst_lt (by omega)
    exact ⟨by omega, Or.inl (by omega)⟩

private theorem relocPhase1_card_all_ref {n' : ℕ} {target : ℕ → ℕ} :
    let st₁ := (relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0)
    st₁.2.1 + 2 * (activeRelocSet n' st₁.1).card ≤ 2 * (activeRelocSet n' target).card ∧
    ∀ dst < n', st₁.1 dst ≠ 0 → ∃ d < n', st₁.1 d = 1 + dst := by
  obtain ⟨hpot1, hprog1⟩ := iterate_inv_or_fixed (f := relocPhase1StepPure n')
    (I := fun st =>
      st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ 2 * (activeRelocSet n' target).card)
    (Q := fun st => ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)
    (μ := fun st => (activeRelocSet n' st.1).card)
    (fun st hpot => relocPhase1StepPure_card n' _ st hpot)
    n' (target, 0, fun _ => 0) (Nat.zero_add _ ▸ le_rfl)
  refine ⟨hpot1, hprog1.elim (fun hle dst hdst hnz => ?_) id⟩
  have hcard₀ := activeRelocSet_card_le n' target
  have hpos := activeRelocSet_card_pos hdst hnz
  dsimp only at hle
  omega

private theorem relocPhase1StepPure_inv {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n') (cap : ℕ)
    (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) (hinv : RelocInv α n' (· < 4 * n' * n') target st.1 st.2.1 st.2.2)
    (hpot : st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap) :
    let st' := relocPhase1StepPure n' st
    RelocInv α n' (· < 4 * n' * n') target st'.1 st'.2.1 st'.2.2 ∧
    st'.2.1 + 2 * (activeRelocSet n' st'.1).card ≤ cap ∧
    ((activeRelocSet n' st'.1).card + 1 ≤ (activeRelocSet n' st.1).card ∨
     (st' = st ∧ ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)) := by
  rcases st with ⟨arr, numOps, code⟩
  unfold relocPhase1StepPure
  dsimp only at hinv hpot ⊢
  rcases findLeafDstPure_spec n' arr with ⟨hf0, hall_ref⟩ | ⟨hf1, hdst_lt, harr_dst, hno_dst⟩
  · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
    exact ⟨hinv, hpot, Or.inr ⟨rfl, hall_ref⟩⟩
  · rw [hf1, ite_eq_left rfl]
    set dst := ((findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)).2.2.1
    set src := ((findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)).2.2.2
    have hnz_dst : arr dst ≠ 0 := by omega
    have hsub_dst := hinv.sub dst hdst_lt hnz_dst
    have hdom_dst := hdom dst hdst_lt
    have hsrc_lt : src < n' := by omega
    have hcard := activeRelocSet_erase hdst_lt hnz_dst
    dsimp only
    refine ⟨⟨fun _ hb => update_sub hinv.sub hb, fun _ hb => update_zero hinv.zero hb,
      fun _ ht => update_code_ok (B := (· < 4 * n' * n')) hinv.code_ok
        (encodeRelocOp_lt (op := 0) (by omega) hsrc_lt hdst_lt) ht,
      fun s₀ r₀ => ?_⟩, by omega, Or.inl (by omega)⟩
    dsimp only
    rw [evalRelocOps_snoc (by omega : 0 < 4) hsrc_lt code (s₀, r₀)]
    simp only [evalRelocStep, ↓reduceIte]
    obtain ⟨he1, he2, he3⟩ := hinv.eval s₀ r₀
    have hval : (evalRelocOps n' code numOps 0 (s₀, r₀)).1 src = s₀ (target dst - 1) := by
      rw [he2 src hsrc_lt ⟨dst, hdst_lt, harr_dst⟩, show target dst - 1 = src by omega]
    obtain ⟨he1', he3'⟩ := eval_update_slots hinv.zero hdst_lt hnz_dst hval he1 he3
    refine ⟨he1', fun b hb ⟨d, hd_lt, hd_eq⟩ => ?_, he3'⟩
    have hdd : d ≠ dst := fun h => by
      rw [h, Function.update_self] at hd_eq
      omega
    rw [Function.update_of_ne hdd] at hd_eq
    rw [Function.update_of_ne (show b ≠ dst from fun h => hno_dst d hd_lt (h ▸ hd_eq))]
    exact he2 b hb ⟨d, hd_lt, hd_eq⟩

private theorem relocPhase1_all_ref (α : Type*) {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n') (cap : ℕ)
    (hpot₀ : 0 + 2 * (activeRelocSet n' target).card ≤ cap) :
    let st₁ := (relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0)
    RelocInv α n' (· < 4 * n' * n') target st₁.1 st₁.2.1 st₁.2.2 ∧
    st₁.2.1 + 2 * (activeRelocSet n' st₁.1).card ≤ cap ∧
    ∀ dst < n', st₁.1 dst ≠ 0 → ∃ d < n', st₁.1 d = 1 + dst := by
  obtain ⟨⟨hinv1, hpot1⟩, hprog1⟩ := iterate_inv_or_fixed (f := relocPhase1StepPure n')
    (I := fun st => RelocInv α n' (· < 4 * n' * n') target st.1 st.2.1 st.2.2 ∧
      st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap)
    (Q := fun st => ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)
    (μ := fun st => (activeRelocSet n' st.1).card)
    (fun st ⟨hi, hp⟩ => let ⟨hi', hp', hpr⟩ := relocPhase1StepPure_inv hdom cap st hi hp
      ⟨⟨hi', hp'⟩, hpr⟩)
    n' (target, 0, fun _ => 0) ⟨relocInv_init α n' _ target, hpot₀⟩
  refine ⟨hinv1, hpot1, hprog1.elim (fun hle dst hdst hnz => ?_) id⟩
  have hcard₀ := activeRelocSet_card_le n' target
  have hpos := activeRelocSet_card_pos hdst hnz
  dsimp only at hle
  omega

private theorem active_closed_of_all_ref {n' : ℕ} {arr : ℕ → ℕ}
    (hall_ref : ∀ dst < n', arr dst ≠ 0 → ∃ d < n', arr d = 1 + dst) :
    (∀ d < n', arr d ≠ 0 → arr (arr d - 1) ≠ 0 ∧ arr d ≤ n') ∧
    (∀ d₁ < n', ∀ d₂ < n', arr d₁ ≠ 0 → arr d₁ = arr d₂ → d₁ = d₂) := by
  let A := activeRelocSet n' arr
  have hmemA (x : ℕ) : x ∈ A ↔ x < n' ∧ arr x ≠ 0 := by simp [A, activeRelocSet]
  let f : ℕ → ℕ := fun d => arr d - 1
  have hA_sub : A ⊆ A.image f := fun b hb => by
    obtain ⟨hb_lt, hb_nz⟩ := (hmemA b).mp hb
    obtain ⟨d, hd_lt, hd_eq⟩ := hall_ref b hb_lt hb_nz
    exact mem_image.mpr ⟨d, (hmemA d).mpr ⟨hd_lt, by omega⟩, by
      dsimp only [f]
      omega⟩
  have himg_eq : A.image f = A := (eq_of_subset_of_card_le hA_sub card_image_le).symm
  have hinj_on : Set.InjOn f A := card_image_iff.mp (congrArg Finset.card himg_eq)
  refine ⟨fun d hd_lt hnz_d => ?_, fun d₁ hd1 d₂ hd2 hnz1 heq =>
    hinj_on ((hmemA d₁).mpr ⟨hd1, hnz1⟩) ((hmemA d₂).mpr ⟨hd2, heq ▸ hnz1⟩) (by
      dsimp only [f]
      rw [heq])⟩
  have hmem := himg_eq ▸ mem_image_of_mem f ((hmemA d).mpr ⟨hd_lt, hnz_d⟩)
  obtain ⟨hf_lt, hf_nz⟩ := (hmemA (f d)).mp hmem
  exact ⟨hf_nz, by
    dsimp only [f] at hf_lt
    omega⟩

private structure CycleInv (α : Type*) (n' start cap : ℕ) (B : ℕ → Prop)
    (arr₀ target : ℕ → ℕ) (done cur : ℕ) (arr : ℕ → ℕ) (curOps : ℕ) (code : ℕ → ℕ) : Prop where
  done_cases : done = 0 ∨ done = 1
  cur_lt : cur < n'
  ops_le : curOps ≤ cap
  card_le : (activeRelocSet n' arr).card ≤ (activeRelocSet n' arr₀).card
  sub₀ : ∀ b < n', arr₀ b ≠ 0 → arr₀ b = target b
  zero₀ : ∀ b < n', target b = 0 → arr₀ b = 0
  dom₀ : ∀ d < n', arr₀ d ≠ 0 → arr₀ d ≤ n'
  inj₀ : ∀ d₁ < n', ∀ d₂ < n', arr₀ d₁ ≠ 0 → arr₀ d₁ = arr₀ d₂ → d₁ = d₂
  sub : ∀ b < n', arr b ≠ 0 → arr b = arr₀ b
  zero : ∀ b < n', arr₀ b = 0 → arr b = 0
  code_ok : ∀ t < curOps, B (code t)
  when_active : done = 0 →
    arr cur ≠ 0 ∧ (cur ≠ start → arr start = 0) ∧
    (cur ≠ start → ∃ p < n', arr₀ p = 1 + cur ∧ arr p = 0) ∧
    (∀ b < n', arr b ≠ 0 → b ≠ cur → ∃ d < n', arr d = 1 + b) ∧
    (∀ d < n', arr d ≠ 0 → arr (arr d - 1) ≠ 0 ∨ arr d - 1 = start) ∧
    curOps + 2 * (activeRelocSet n' arr).card ≤ cap + 1
  when_done : done = 1 →
    (∀ b < n', arr b ≠ 0 → ∃ d < n', arr d = 1 + b) ∧
    curOps + 2 * (activeRelocSet n' arr).card ≤ cap ∧
    (activeRelocSet n' arr).card + 1 ≤ (activeRelocSet n' arr₀).card
  eval : ∀ (slots₀ : ℕ → α) (reg₀ : α),
    let res := evalRelocOps n' code curOps 0 (slots₀, reg₀)
    (done = 0 → res.2 = slots₀ start) ∧
    (∀ b < n', target b ≠ 0 → arr b = 0 → res.1 b = slots₀ (target b - 1)) ∧
    (∀ b < n', arr b ≠ 0 → res.1 b = slots₀ b) ∧
    (∀ b < n', target b = 0 → res.1 b = slots₀ b)

private theorem CycleInv.sub_target {α : Type*} {n' start cap done cur curOps : ℕ} {B : ℕ → Prop}
    {arr₀ target arr code : ℕ → ℕ}
    (hc : CycleInv α n' start cap B arr₀ target done cur arr curOps code) :
    ∀ b < n', arr b ≠ 0 → arr b = target b := fun b hb hnz =>
  (hc.sub b hb hnz).trans (hc.sub₀ b hb (hc.sub b hb hnz ▸ hnz))

private theorem CycleInv.zero_target {α : Type*} {n' start cap done cur curOps : ℕ} {B : ℕ → Prop}
    {arr₀ target arr code : ℕ → ℕ}
    (hc : CycleInv α n' start cap B arr₀ target done cur arr curOps code) :
    ∀ b < n', target b = 0 → arr b = 0 := fun b hb ht0 =>
  hc.zero b hb (hc.zero₀ b hb ht0)

private theorem cycleInv_init {α : Type*} {n' start numOps cap : ℕ} {B : ℕ → Prop}
    {target arr₀ code : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (hinv : RelocInv α n' B target arr₀ numOps code)
    (hall_ref : ∀ dst < n', arr₀ dst ≠ 0 → ∃ d < n', arr₀ d = 1 + dst)
    (hpot : numOps + 2 * (activeRelocSet n' arr₀).card ≤ cap)
    (hstart_lt : start < n') (hstart_nz : arr₀ start ≠ 0) :
    let code₁ := Function.update code numOps (encodeRelocOp n' 1 start 0)
    CycleInv α n' start cap B arr₀ target 0 start arr₀ (numOps + 1) code₁ := by
  obtain ⟨hclosed, hinj₀⟩ := active_closed_of_all_ref hall_ref
  have hcard_pos := activeRelocSet_card_pos hstart_lt hstart_nz
  refine ⟨Or.inl rfl, hstart_lt, by omega, le_rfl, hinv.sub, hinv.zero,
    fun d hd hnz => (hclosed d hd hnz).2, hinj₀, fun _ _ _ => rfl, fun _ _ h => h,
    fun _ ht => update_code_ok hinv.code_ok (hB 1 start 0 (by omega) hstart_lt (by omega)) ht,
    fun _ => ⟨hstart_nz, fun h => absurd rfl h, fun h => absurd rfl h,
      fun b hb hnz _ => hall_ref b hb hnz, fun d hd hnz => Or.inl (hclosed d hd hnz).1, by omega⟩,
    fun h => absurd h (by omega), fun s₀ r₀ => ?_⟩
  dsimp only
  rw [evalRelocOps_snoc (dst := 0) (by omega : 1 < 4) hstart_lt code (s₀, r₀)]
  simp only [evalRelocStep, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  obtain ⟨he1, he2, he3⟩ := hinv.eval s₀ r₀
  exact ⟨fun _ => he2 start hstart_lt (hall_ref start hstart_lt hstart_nz),
    he1, fun b hb hnz => he2 b hb (hall_ref b hb hnz), he3⟩

private theorem cycleInv_href_step {n' cur target_s : ℕ} {arr : ℕ → ℕ}
    (href_ex : ∀ b < n', arr b ≠ 0 → b ≠ cur → ∃ d < n', arr d = 1 + b)
    {b : ℕ} (hb : b < n') (hnz : Function.update arr cur 0 b ≠ 0)
    (hne_s : b ≠ target_s) (hcur_eq : arr cur - 1 = target_s) :
    ∃ d < n', Function.update arr cur 0 d = 1 + b := by
  have hbc : b ≠ cur := fun h => by simp [h] at hnz
  rw [Function.update_of_ne hbc] at hnz
  obtain ⟨d, hd_lt, hd_eq⟩ := href_ex b hb hnz hbc
  have hdc : d ≠ cur := fun h => hne_s (by rw [← hcur_eq, ← h, hd_eq, Nat.add_sub_cancel_left])
  exact ⟨d, hd_lt, by rwa [Function.update_of_ne hdc]⟩

private theorem cycleInv_eval_step {α : Type*} {n' cur curOps op src : ℕ}
    {target arr code : ℕ → ℕ} {s₀ : ℕ → α} {r₀ : α}
    (hzero : ∀ b < n', target b = 0 → arr b = 0)
    (hcur_lt : cur < n') (hcur_nz : arr cur ≠ 0) (hop : op < 4) (hsrc : src < n')
    (he1 : ∀ b < n', target b ≠ 0 → arr b = 0 →
      (evalRelocOps n' code curOps 0 (s₀, r₀)).1 b = s₀ (target b - 1))
    (he2 : ∀ b < n', arr b ≠ 0 → (evalRelocOps n' code curOps 0 (s₀, r₀)).1 b = s₀ b)
    (he3 : ∀ b < n', target b = 0 → (evalRelocOps n' code curOps 0 (s₀, r₀)).1 b = s₀ b)
    (hval : (evalRelocStep op src cur (evalRelocOps n' code curOps 0 (s₀, r₀))).1 =
      Function.update (evalRelocOps n' code curOps 0 (s₀, r₀)).1 cur (s₀ (target cur - 1))) :
    let res := evalRelocOps n' (Function.update code curOps (encodeRelocOp n' op src cur))
      (curOps + 1) 0 (s₀, r₀)
    (∀ b < n', target b ≠ 0 → Function.update arr cur 0 b = 0 → res.1 b = s₀ (target b - 1)) ∧
    (∀ b < n', Function.update arr cur 0 b ≠ 0 → res.1 b = s₀ b) ∧
    (∀ b < n', target b = 0 → res.1 b = s₀ b) := by
  dsimp only
  rw [evalRelocOps_snoc hop hsrc code (s₀, r₀), hval]
  obtain ⟨he1', he3'⟩ := eval_update_slots hzero hcur_lt hcur_nz rfl he1 he3
  exact ⟨he1', fun b hb hnz => by
    have hbc : b ≠ cur := fun h => by simp [h] at hnz
    rw [Function.update_of_ne hbc] at hnz ⊢
    exact he2 b hb hnz, he3'⟩

private theorem cycleInv_step_done1 {α : Type*} {n' start cap cur curOps : ℕ} {B : ℕ → Prop}
    {arr₀ target arr code : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (hc : CycleInv α n' start cap B arr₀ target 0 cur arr curOps code)
    (hs_eq : arr cur - 1 = start) :
    let arr' := Function.update arr cur 0
    let code' := Function.update code curOps (encodeRelocOp n' 2 0 cur)
    CycleInv α n' start cap B arr₀ target 1 cur arr' (curOps + 1) code' := by
  obtain ⟨hcur_nz, hstart0, _, href_ex, _, hpot⟩ := hc.when_active rfl
  have hcard := activeRelocSet_erase hc.cur_lt hcur_nz
  have h0_lt : 0 < n' := Nat.zero_lt_of_lt hc.cur_lt
  have hcard_le := hc.card_le
  refine ⟨Or.inr rfl, hc.cur_lt, by omega, by omega, hc.sub₀, hc.zero₀, hc.dom₀, hc.inj₀,
    fun _ hb => update_sub hc.sub hb, fun _ hb => update_zero hc.zero hb,
    fun _ ht => update_code_ok hc.code_ok (hB 2 0 cur (by omega) h0_lt hc.cur_lt) ht,
    fun h => absurd h (by omega), fun _ => ⟨fun b hb hnz =>
      cycleInv_href_step href_ex hb hnz (fun hbs => by
        have hbc : b ≠ cur := fun h => by simp [h] at hnz
        rw [Function.update_of_ne hbc, hbs] at hnz
        exact hnz (hstart0 (hbs ▸ hbc).symm)) hs_eq,
      by omega, by omega⟩,
    fun s₀ r₀ => ?_⟩
  obtain ⟨hreg, he1, he2, he3⟩ := hc.eval s₀ r₀
  refine ⟨fun h => absurd h (by omega), cycleInv_eval_step hc.zero_target hc.cur_lt hcur_nz
    (by omega) h0_lt he1 he2 he3 (by
      simp only [evalRelocStep, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      rw [hreg rfl, ← hc.sub_target cur hc.cur_lt hcur_nz, hs_eq])⟩

private theorem cycleInv_step_done0 {α : Type*} {n' start cap cur curOps : ℕ} {B : ℕ → Prop}
    {arr₀ target arr code : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (hc : CycleInv α n' start cap B arr₀ target 0 cur arr curOps code)
    (hs_ne : arr cur - 1 ≠ start) :
    let s := arr cur - 1
    let arr' := Function.update arr cur 0
    let code' := Function.update code curOps (encodeRelocOp n' 0 s cur)
    CycleInv α n' start cap B arr₀ target 0 s arr' (curOps + 1) code' := by
  obtain ⟨hcur_nz, hstart0, hprev_cur, href_ex, hclosed, hpot⟩ := hc.when_active rfl
  set s := arr cur - 1
  have hcur_eq := hc.sub cur hc.cur_lt hcur_nz
  have hs_lt : s < n' := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hcur_nz) Nat.one_pos)
    (hcur_eq.symm ▸ hc.dom₀ cur hc.cur_lt (hcur_eq ▸ hcur_nz))
  have hno_to_cur (d : ℕ) (hd : d < n') (hnz : arr d ≠ 0) (hcs : cur ≠ start)
      (harr : arr d - 1 = cur) : False := by
    obtain ⟨p, hp_lt, htp, hap⟩ := hprev_cur hcs
    exact absurd (hc.inj₀ d hd p hp_lt (hc.sub d hd hnz ▸ hnz) (by
      rw [← hc.sub d hd hnz, htp]
      omega) ▸ hap) hnz
  have hs_ne_cur : s ≠ cur := fun h =>
    hno_to_cur cur hc.cur_lt hcur_nz (fun hcs => hs_ne (hcs ▸ h)) h
  have hs_nz_arr : arr s ≠ 0 := (hclosed cur hc.cur_lt hcur_nz).resolve_right hs_ne
  have hcard := activeRelocSet_erase hc.cur_lt hcur_nz
  have hcard_le := hc.card_le
  refine ⟨Or.inl rfl, hs_lt, by omega, by omega, hc.sub₀, hc.zero₀, hc.dom₀, hc.inj₀,
    fun _ hb => update_sub hc.sub hb, fun _ hb => update_zero hc.zero hb,
    fun _ ht => update_code_ok hc.code_ok (hB 0 s cur (by omega) hs_lt hc.cur_lt) ht,
    fun _ => ⟨by rwa [Function.update_of_ne hs_ne_cur],
      fun _ => by
        by_cases hcs : cur = start
        · exact hcs ▸ Function.update_self ..
        · exact (Function.update_of_ne (Ne.symm hcs) ..).trans (hstart0 hcs),
      fun _ => ⟨cur, hc.cur_lt, by omega, Function.update_self ..⟩,
      fun b hb hnz hne_s => cycleInv_href_step href_ex hb hnz hne_s rfl,
      fun d hd_lt hnz => ?_, by omega⟩,
    fun h => absurd h (by omega), fun s₀ r₀ => ?_⟩
  · have hdc : d ≠ cur := fun h => by simp [h] at hnz
    rw [Function.update_of_ne hdc] at hnz ⊢
    rcases hclosed d hd_lt hnz with hnz_t | hst_t
    · by_cases heq_cur : arr d - 1 = cur
      · by_cases hcs : cur = start
        · exact Or.inr (heq_cur.trans hcs)
        · exact absurd (hno_to_cur d hd_lt hnz hcs heq_cur) False.elim
      · rw [Function.update_of_ne heq_cur]
        exact Or.inl hnz_t
    · exact Or.inr hst_t
  · obtain ⟨hreg, he1, he2, he3⟩ := hc.eval s₀ r₀
    refine ⟨fun _ => by
        rw [evalRelocOps_snoc (by omega : 0 < 4) hs_lt code (s₀, r₀)]
        exact hreg rfl,
      cycleInv_eval_step hc.zero_target hc.cur_lt hcur_nz (by omega) hs_lt he1 he2 he3 (by
        simp only [evalRelocStep, ↓reduceIte]
        rw [he2 s hs_lt hs_nz_arr, ← hc.sub_target cur hc.cur_lt hcur_nz])⟩

private theorem traceCycleStepPure_inv {α : Type*} {n' start cap : ℕ} {B : ℕ → Prop}
    {arr₀ target : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ))
    (hinv : CycleInv α n' start cap B arr₀ target st.1.1.1 st.1.1.2 st.1.2 st.2.1 st.2.2) :
    let st' := traceCycleStepPure n' start st
    CycleInv α n' start cap B arr₀ target st'.1.1.1 st'.1.1.2 st'.1.2 st'.2.1 st'.2.2 ∧
    ((activeRelocSet n' st'.1.2).card + 1 ≤ (activeRelocSet n' st.1.2).card ∨
     (st' = st ∧ st.1.1.1 = 1)) := by
  rcases st with ⟨⟨⟨done, cur⟩, arr⟩, curOps, code⟩
  unfold traceCycleStepPure
  dsimp only at hinv ⊢
  rcases hinv.done_cases with rfl | rfl
  · rw [ite_eq_right (by omega : ¬(0 = 1))]
    have hcard := activeRelocSet_erase hinv.cur_lt (hinv.when_active rfl).1
    by_cases hs : arr cur - 1 = start
    · rw [ite_eq_left hs]
      exact ⟨cycleInv_step_done1 hB hinv hs, Or.inl hcard.le⟩
    · rw [ite_eq_right hs]
      exact ⟨cycleInv_step_done0 hB hinv hs, Or.inl hcard.le⟩
  · rw [ite_eq_left rfl]
    exact ⟨hinv, Or.inr ⟨rfl, rfl⟩⟩

private theorem relocPhase2StepPure_inv {α : Type*} {n' cap : ℕ} {B : ℕ → Prop} {target : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) (hinv : RelocInv α n' B target st.1 st.2.1 st.2.2)
    (hall_ref : ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)
    (hpot : st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap) :
    let st' := relocPhase2StepPure n' st
    RelocInv α n' B target st'.1 st'.2.1 st'.2.2 ∧
    (∀ dst < n', st'.1 dst ≠ 0 → ∃ d < n', st'.1 d = 1 + dst) ∧
    st'.2.1 + 2 * (activeRelocSet n' st'.1).card ≤ cap ∧
    ((activeRelocSet n' st'.1).card + 1 ≤ (activeRelocSet n' st.1).card ∨
     (st' = st ∧ ∀ b < n', st.1 b = 0)) := by
  rcases st with ⟨arr, numOps, code⟩
  unfold relocPhase2StepPure
  dsimp only at hinv hall_ref hpot ⊢
  rcases findFirstNzPure_spec n' arr with ⟨hf0, hall0⟩ | ⟨hf1, hst_lt, hst_nz⟩
  · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
    exact ⟨hinv, hall_ref, hpot, Or.inr ⟨rfl, hall0⟩⟩
  · rw [hf1, ite_eq_left rfl]
    set start := ((findFirstNzStepPure arr)^[n'] (0, 0, 0)).2.2
    obtain ⟨hcf, hprog⟩ := iterate_inv_or_fixed (f := traceCycleStepPure n' start)
      (I := fun s : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ) =>
        CycleInv α n' start cap B arr target s.1.1.1 s.1.1.2 s.1.2 s.2.1 s.2.2)
      (Q := fun s => s.1.1.1 = 1) (μ := fun s => (activeRelocSet n' s.1.2).card)
      (traceCycleStepPure_inv hB) n'
      (((0, start), arr), numOps + 1, Function.update code numOps (encodeRelocOp n' 1 start 0))
      (cycleInv_init hB hinv hall_ref hpot hst_lt hst_nz)
    have hd1 : ((traceCycleStepPure n' start)^[n']
        (((0, start), arr), numOps + 1,
          Function.update code numOps (encodeRelocOp n' 1 start 0))).1.1.1 = 1 :=
      hprog.elim (fun hle => hcf.done_cases.resolve_left fun hd0 => by
        have hcard₀ := activeRelocSet_card_le n' arr
        have hpos := activeRelocSet_card_pos hcf.cur_lt (hcf.when_active hd0).1
        dsimp only at hle
        omega) id
    obtain ⟨hall_ref', hpot', hshrink⟩ := hcf.when_done hd1
    refine ⟨⟨hcf.sub_target, hcf.zero_target, hcf.code_ok, fun s₀ r₀ => ?_⟩,
      hall_ref', hpot', Or.inl hshrink⟩
    obtain ⟨_, he1, he2, he3⟩ := hcf.eval s₀ r₀
    obtain ⟨hcl, _⟩ := active_closed_of_all_ref hall_ref'
    refine ⟨he1, fun b hb ⟨d, hd_lt, hd_eq⟩ => ?_, he3⟩
    dsimp only at hd_eq
    have hne := (hcl d hd_lt (hd_eq ▸ (by omega : 1 + b ≠ 0))).1
    rw [hd_eq, Nat.add_sub_cancel_left] at hne
    exact he2 b hb hne

private theorem relocPhase2Loop_inv {α : Type*} (n' cap : ℕ) {B : ℕ → Prop} {target : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) (hinv : RelocInv α n' B target st.1 st.2.1 st.2.2)
    (hall_ref : ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)
    (hpot : st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap) :
    let stf := (relocPhase2StepPure n')^[n'] st
    RelocInv α n' B target stf.1 stf.2.1 stf.2.2 ∧ stf.2.1 ≤ cap ∧ ∀ dst < n', stf.1 dst = 0 := by
  obtain ⟨⟨hinvf, _, hpotf⟩, hprog⟩ := iterate_inv_or_fixed (f := relocPhase2StepPure n')
    (I := fun s => RelocInv α n' B target s.1 s.2.1 s.2.2 ∧
      (∀ dst < n', s.1 dst ≠ 0 → ∃ d < n', s.1 d = 1 + dst) ∧
      s.2.1 + 2 * (activeRelocSet n' s.1).card ≤ cap)
    (Q := fun s => ∀ b < n', s.1 b = 0) (μ := fun s => (activeRelocSet n' s.1).card)
    (fun s ⟨hi, ha, hp⟩ => let ⟨hi', ha', hp', hpr⟩ := relocPhase2StepPure_inv hB s hi ha hp
      ⟨⟨hi', ha', hp'⟩, hpr⟩)
    n' st ⟨hinv, hall_ref, hpot⟩
  refine ⟨hinvf, by omega, hprog.elim (fun hle dst hdst => by_contra fun hnz => ?_) id⟩
  have hcard := activeRelocSet_card_le n' st.1
  have hpos := activeRelocSet_card_pos hdst hnz
  omega

private theorem emitRelocPure_inv {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n') :
    let stf := (relocPhase2StepPure n')^[n'] ((relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0))
    RelocInv α n' (· < 4 * n' * n') target stf.1 stf.2.1 stf.2.2 ∧
    stf.2.1 ≤ 2 * (activeRelocSet n' target).card ∧ ∀ dst < n', stf.1 dst = 0 := by
  obtain ⟨hinv1, hpot1, hall_ref⟩ :=
    relocPhase1_all_ref α hdom (2 * (activeRelocSet n' target).card) (by omega)
  exact relocPhase2Loop_inv n' _ (fun _ _ _ => encodeRelocOp_lt) _ hinv1 hall_ref hpot1

/-- `emitRelocPure` emits at most `2 * #{dst < n' | target dst ≠ 0}` instructions for any
function `target : ℕ → ℕ`. -/
theorem emitRelocPure_len_le_card {n' : ℕ} {target : ℕ → ℕ} :
    (emitRelocPure n' target).1 ≤ 2 * ((Finset.range n').filter fun b => target b ≠ 0).card := by
  obtain ⟨hpot1, hall_ref⟩ := relocPhase1_card_all_ref (n' := n') (target := target)
  set st₁ := (relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0)
  have hinv₁ : RelocInv Unit n' (fun _ => True) st₁.1 st₁.1 st₁.2.1 st₁.2.2 :=
    ⟨fun _ _ _ => rfl, fun _ _ h => h, fun _ _ => trivial,
      fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  exact (relocPhase2Loop_inv n' _ (fun _ _ _ _ _ _ => trivial) st₁ hinv₁ hall_ref hpot1).2.1

/-- `emitRelocPure` emits at most `2 * n'` instructions for any function `target : ℕ → ℕ`. -/
theorem emitRelocPure_len_le {n' : ℕ} {target : ℕ → ℕ} :
    (emitRelocPure n' target).1 ≤ 2 * n' :=
  emitRelocPure_len_le_card.trans (Nat.mul_le_mul_left 2 (activeRelocSet_card_le n' target))

/-- Every active coordinate `dst < n'` with `0 < target dst` receives `slots (target dst - 1)`
after executing `emitRelocPure n' target`. -/
theorem emitRelocPure_spec {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    (slots : ℕ → α) (initReg : α) (dst : ℕ) (hdst : dst < n') (hpos : 0 < target dst) :
    (evalRelocOps n' (emitRelocPure n' target).2 (emitRelocPure n' target).1 0
      (slots, initReg)).1 dst = slots (target dst - 1) := by
  obtain ⟨hinv, _, hz⟩ := emitRelocPure_inv (α := α) hdom
  exact (hinv.eval slots initReg).1 dst hdst (Nat.ne_of_gt hpos) (hz dst hdst)

/-- Every instruction emitted by `emitRelocPure` lies strictly below `4 * n' * n'`. -/
theorem emitRelocPure_code_lt {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    {t : ℕ} (ht : t < (emitRelocPure n' target).1) :
    (emitRelocPure n' target).2 t < 4 * n' * n' :=
  (emitRelocPure_inv (α := ℕ) hdom).1.code_ok t ht

private theorem evalRelocOps_frame {α : Type*} (n' : ℕ) (code : ℕ → ℕ) {dst : ℕ}
    (hdst : n' ≤ dst) :
    ∀ (fuel idx : ℕ) (st : (ℕ → α) × α),
      (∀ t, idx ≤ t → t < idx + fuel → code t < 4 * n' * n') →
      (evalRelocOps n' code fuel idx st).1 dst = st.1 dst
  | 0, _, _, _ => rfl
  | fuel + 1, idx, st, hcode => by
    have hlt : code idx < 4 * n' * n' := hcode idx le_rfl (by omega)
    have hn_pos : 0 < n' := Nat.pos_of_ne_zero fun h => by simp [h] at hlt
    have hd_lt : (code idx / 4) / n' < n' := by
      rw [Nat.div_lt_iff_lt_mul hn_pos, Nat.div_lt_iff_lt_mul (by decide : 0 < 4),
        Nat.mul_comm (n' * n') 4, ← Nat.mul_assoc]
      exact hlt
    have hstep : (evalRelocStep (code idx % 4) ((code idx / 4) % n')
        ((code idx / 4) / n') st).1 dst = st.1 dst := by
      dsimp only [evalRelocStep]
      split_ifs <;> simp [Function.update_of_ne (by omega : dst ≠ (code idx / 4) / n')]
    simpa only [evalRelocOps, decodeRelocOp] using
      (evalRelocOps_frame n' code hdst fuel (idx + 1) _ fun t ht₁ ht₂ =>
        hcode t (by omega) (by omega)).trans hstep

/-- Every coordinate `dst ≥ n'` is left untouched by `emitRelocPure`, unconditionally on
`target dst`. -/
theorem emitRelocPure_frame {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    (slots : ℕ → α) (initReg : α) {dst : ℕ} (hdst : n' ≤ dst) :
    (evalRelocOps n' (emitRelocPure n' target).2 (emitRelocPure n' target).1 0
      (slots, initReg)).1 dst = slots dst :=
  evalRelocOps_frame n' (emitRelocPure n' target).2 hdst (emitRelocPure n' target).1 0
    (slots, initReg) fun _ _ ht =>
      emitRelocPure_code_lt hdom (by simpa only [Nat.zero_add] using ht)

/-- Inactive coordinates with `target dst = 0` (including `dst ≥ n'`) are left untouched by
`emitRelocPure`. See `emitRelocPure_frame` for `dst ≥ n'` without assuming `target dst = 0`. -/
theorem emitRelocPure_spec_zero {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    (slots : ℕ → α) (initReg : α) (dst : ℕ) (hz0 : target dst = 0) :
    (evalRelocOps n' (emitRelocPure n' target).2 (emitRelocPure n' target).1 0
      (slots, initReg)).1 dst = slots dst := by
  by_cases hdst : dst < n'
  · exact ((emitRelocPure_inv (α := α) hdom).1.eval slots initReg).2.2 dst hdst hz0
  · exact emitRelocPure_frame hdom slots initReg (Nat.le_of_not_lt hdst)

/-! ### 2. Bitstream-backed Word-RAM `emitRelocGenProg` -/

/-- Descriptor for bitstream-backed Word-RAM execution of `emitRelocPure`. -/
structure RelocEmitEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Number of logical slots `n'`. -/
  nLeaf : ℕ
  /-- Bit width per slot/target entry (`nLeaf < 2 ^ slotBits`, `2 + 2 * slotBits ≤ w`). -/
  slotBits : ℕ
  /-- Scratch bit offset of `nLeaf` entries of width `slotBits` holding `target`. -/
  bufOff : ℕ
  /-- Output bit offset of `2 * nLeaf` entries of width `2 + 2 * slotBits`. -/
  outOff : ℕ
  deriving DecidableEq

/-- Faithful 6-word encoding of `RelocEmitEnv`. -/
word_enc_structure encRelocEmitEnv : RelocEmitEnv where
  w : wordWords, streamBase : wordWords, nLeaf : wordWords, slotBits : wordWords,
  bufOff : wordWords, outOff : wordWords

instance : WordEncoding RelocEmitEnv := ⟨6, encRelocEmitEnv⟩

/-- Layout, bit-width, and frontier validity predicate for `emitRelocGenProg`. -/
structure RelocEmitEnv.Valid (totalBits : ℕ) (e : RelocEmitEnv) (frontier : ℕ) : Prop where
  /-- Slot count `nLeaf` is positive. -/
  nLeaf_pos : 1 ≤ e.nLeaf
  /-- Both `nLeaf` and encoded targets `≤ nLeaf` fit strictly inside `slotBits` bits. -/
  nLeaf_lt_slotBits : e.nLeaf < 2 ^ e.slotBits
  /-- Micro-instruction width `2 + 2 * slotBits` fits in a machine word. -/
  codeBits_le_w : 2 + 2 * e.slotBits ≤ e.w
  /-- Input/scratch target buffer fits in `[0, totalBits]`. -/
  buf_bd : e.bufOff + e.nLeaf * e.slotBits ≤ totalBits
  /-- Output instruction array fits in `[0, totalBits]`. -/
  out_bd : e.outOff + 2 * e.nLeaf * (2 + 2 * e.slotBits) ≤ totalBits
  /-- Target buffer and output instruction array are disjoint. -/
  buf_disj_out :
    e.bufOff + e.nLeaf * e.slotBits ≤ e.outOff ∨
    e.outOff + 2 * e.nLeaf * (2 + 2 * e.slotBits) ≤ e.bufOff
  /-- Total stream bit length fits in a machine word. -/
  totalBits_fits : Fits e.w totalBits
  /-- Stream words lie below `frontier`. -/
  frontier_le : e.streamBase + packedWords totalBits 1 e.w ≤ frontier

/-- Machine word width is positive for any valid `RelocEmitEnv`. -/
theorem RelocEmitEnv.Valid.w_pos {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : 0 < e.w :=
  Nat.lt_of_lt_of_le (by omega : 0 < 2 + 2 * e.slotBits) hv.codeBits_le_w

private theorem RelocEmitEnv.Valid.slotBits_pos {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : 1 ≤ e.slotBits :=
  Nat.pos_of_ne_zero fun h0 => by
    have := hv.nLeaf_lt_slotBits
    rw [h0, pow_zero] at this
    exact Nat.not_lt_of_ge hv.nLeaf_pos this

private theorem RelocEmitEnv.Valid.slotBits_le_w {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : e.slotBits ≤ e.w :=
  Nat.le_trans (by omega : e.slotBits ≤ 2 + 2 * e.slotBits) hv.codeBits_le_w

private theorem RelocEmitEnv.Valid.nLeaf_lt_w {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : e.nLeaf < 2 ^ e.w :=
  hv.nLeaf_lt_slotBits.trans_le (Nat.pow_le_pow_right two_pos hv.slotBits_le_w)

private theorem RelocEmitEnv.Valid.two_nLeaf_lt_w {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : 2 * e.nLeaf < 2 ^ e.w := by
  have h1 := hv.nLeaf_lt_slotBits
  have h2 : 2 * 2 ^ e.slotBits ≤ 2 ^ e.w := by
    rw [← pow_succ']
    have := hv.codeBits_le_w
    exact Nat.pow_le_pow_right two_pos (by omega)
  omega

private theorem RelocEmitEnv.Valid.buf_bit_lt {tb i : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) (hi : i < e.nLeaf) : e.bufOff + i * e.slotBits < tb := by
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := e.slotBits) hi
  have := hv.buf_bd
  have := hv.slotBits_pos
  omega

private theorem RelocEmitEnv.Valid.out_bit_lt {tb t : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) (ht : t < 2 * e.nLeaf) :
    e.outOff + t * (2 + 2 * e.slotBits) < tb := by
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := 2 + 2 * e.slotBits) ht
  have := hv.out_bd
  omega

private theorem RelocEmitEnv.Valid.buf_pos_lt_tb {tb : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) : e.bufOff < tb :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos hv.nLeaf_pos hv.slotBits_pos)) hv.buf_bd

private theorem RelocEmitEnv.Valid.buf_disj_out_entry {tb i t : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) (hi : i < e.nLeaf) (ht : t < 2 * e.nLeaf) :
    e.bufOff + i * e.slotBits + e.slotBits ≤ e.outOff + t * (2 + 2 * e.slotBits) ∨
    e.outOff + t * (2 + 2 * e.slotBits) + (2 + 2 * e.slotBits) ≤
      e.bufOff + i * e.slotBits := by
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := e.slotBits) hi
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := 2 + 2 * e.slotBits) ht
  exact Or.imp (fun _ => by omega) (fun _ => by omega) hv.buf_disj_out

private theorem RelocEmitEnv.Valid.op_lt {tb op src dst : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) (hop : op < 4) (hs : src < e.nLeaf) (hd : dst < e.nLeaf) :
    encodeRelocOp e.nLeaf op src dst < 2 ^ (2 + 2 * e.slotBits) := by
  refine (encodeRelocOp_lt hop hs hd).trans_le ?_
  rw [Nat.pow_add, two_mul, Nat.pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hv.nLeaf_lt_slotBits.le hv.nLeaf_lt_slotBits.le)

private theorem RelocEmitEnv.Valid.op_fits {tb op src dst : ℕ} {e : RelocEmitEnv} {fr : ℕ}
    (hv : e.Valid tb fr) (hop : op < 4) (hs : src < e.nLeaf) (hd : dst < e.nLeaf) :
    Fits e.w (encodeRelocOp e.nLeaf op src dst) :=
  (hv.op_lt hop hs hd).trans_le (Nat.pow_le_pow_right two_pos hv.codeBits_le_w)

private theorem RelocEmitEnv.Valid.ba0 {tb : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) : BitAccessPre e.w ⟨e.streamBase, e.bufOff, 1, e.w⟩ s :=
  ⟨tb, rfl, hv.w_pos, hv.w_pos, hv.buf_pos_lt_tb, hv.frontier_le⟩

private theorem RelocEmitEnv.Valid.buf_ba {tb i : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) (hi : i < e.nLeaf) :
    BitAccessPre e.w ⟨e.streamBase, e.bufOff + i * e.slotBits, e.slotBits, e.w⟩ s :=
  ⟨tb, rfl, hv.w_pos, hv.slotBits_le_w, hv.buf_bit_lt hi, hv.frontier_le⟩

private theorem RelocEmitEnv.Valid.out_ba {tb t : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) (ht : t < 2 * e.nLeaf) :
    BitAccessPre e.w ⟨e.streamBase, e.outOff + t * (2 + 2 * e.slotBits),
      2 + 2 * e.slotBits, e.w⟩ s :=
  ⟨tb, rfl, hv.w_pos, hv.codeBits_le_w, hv.out_bit_lt ht, hv.frontier_le⟩

private theorem RelocEmitEnv.Valid.read0_ft {tb : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) :
    Memory.FramedTriple e.w s (readBitsAtGenProg ⟨e.streamBase, e.bufOff, 1, e.w⟩) 2 ∅ fun r t =>
      r = readBitsAt e.streamBase e.bufOff 1 e.w s.mem ∧ t = s :=
  readBitsAtGenProg_framedTriple rfl hv.w_pos hv.buf_pos_lt_tb hv.frontier_le

private theorem RelocEmitEnv.Valid.readBuf_ft {tb i : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) (hi : i < e.nLeaf) :
    Memory.FramedTriple e.w s
      (readBitsAtGenProg ⟨e.streamBase, e.bufOff + i * e.slotBits, e.slotBits, e.w⟩) 2 ∅
      fun r t => r = readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem ∧
        t = s :=
  readBitsAtGenProg_framedTriple rfl hv.w_pos (hv.buf_bit_lt hi) hv.frontier_le

private theorem RelocEmitEnv.Valid.writeBuf_ft {tb i : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) (hi : i < e.nLeaf) (hwf : Memory.WellFormed e.w s) :
    Memory.FramedTriple e.w s
      (writeBitsAtGenProg (⟨e.streamBase, e.bufOff + i * e.slotBits, e.slotBits, e.w⟩, 0)) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun _ t =>
      t = { mem := writeBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem 0,
            frontier := s.frontier } :=
  writeBitsAtGenProg_framedTriple rfl hv.slotBits_le_w (hv.buf_bit_lt hi) hwf hv.frontier_le

private theorem RelocEmitEnv.Valid.writeOut_ft {tb t v : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) (ht : t < 2 * e.nLeaf) (hwf : Memory.WellFormed e.w s) :
    Memory.FramedTriple e.w s
      (writeBitsAtGenProg
        (⟨e.streamBase, e.outOff + t * (2 + 2 * e.slotBits), 2 + 2 * e.slotBits, e.w⟩, v)) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun _ t' =>
      t' = { mem := writeBitsAt e.streamBase (e.outOff + t * (2 + 2 * e.slotBits))
               (2 + 2 * e.slotBits) e.w s.mem v,
             frontier := s.frontier } :=
  writeBitsAtGenProg_framedTriple rfl hv.codeBits_le_w (hv.out_bit_lt ht) hwf hv.frontier_le

/-- Worst-case deterministic memory cost upper bound for `emitRelocGenProg`. -/
@[expose] def emitRelocCost (nLeaf : ℕ) : ℕ :=
  ((2 + 2 * nLeaf) * nLeaf + 10) * nLeaf + (14 * nLeaf + 6) * nLeaf

private def hasRefBodyProg : ((RelocEmitEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((e, dst), j), found) => do
    let val ← readBitsAtGenProg ⟨e.streamBase, e.bufOff + j * e.slotBits, e.slotBits, e.w⟩
    if val = 1 + dst then pure 1 else pure found

private def HasRefBodyPre (w : ℕ) : ((RelocEmitEnv × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((e, dst), j), found), s =>
    ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ dst < e.nLeaf ∧ j < e.nLeaf ∧ found ≤ 1

private theorem realizes_hasRefBody :
    Realizes .exact hasRefBodyProg WordEncoding.encode WordEncoding.encode
      HasRefBodyPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨⟨⟨e, dst⟩, j⟩, found⟩
    obtain ⟨tb, rfl, hv, hdst, hj, hf⟩ := h
    have := hv.buf_bit_lt hj
    have := hv.totalBits_fits
    have := hv.nLeaf_lt_w
    have := hv.codeBits_le_w
    have := Nat.lt_two_pow_self (n := e.w)
    dsimp only [Fits] at *
    first | exact hv.buf_ba hj | omega

private def hasRefProg : RelocEmitEnv × ℕ → Memory.Prog ℕ
  | (e, dst) => forRangeFoldProg hasRefBodyProg (e, dst) e.nLeaf 0

private theorem hasRefProg_framedTriple {tb dst : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) (hdst : dst < e.nLeaf) :
    let arr := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem
    forRangeFoldSafe hasRefBodyProg HasRefBodyPre e.w (e, dst) e.nLeaf 0 s ∧
    Memory.FramedTriple e.w s (hasRefProg (e, dst)) (2 * e.nLeaf) ∅ fun r t =>
      r = hasRefPure e.nLeaf arr dst ∧ t = s := by
  intro arr
  refine forRangeFoldProg_framed (fun k f t => f = ((hasRefStepPure arr dst)^[k] (0, 0)).2 ∧ t = s)
    ⟨rfl, rfl⟩ (fun k hk f t ⟨hf_eq, hte⟩ _ => ?_) fun _ _ h _ => h
  subst hte hf_eq
  obtain ⟨hk1, hk01, _⟩ := hasRefStepPure_inv arr dst k
  refine ⟨⟨tb, rfl, hv, hdst, hk, by rcases hk01 with h0 | h1 <;> omega⟩, ?_⟩
  rw [Function.iterate_succ_apply']
  have hrd := hv.readBuf_ft hk
  dsimp only [hasRefBodyProg]
  framed_triple
  all_goals exact ⟨by simp [hasRefStepPure, arr, *], rfl⟩

private theorem realizes_hasRefProg :
    Realizes .exact hasRefProg WordEncoding.encode WordEncoding.encode
      (fun w (e, dst) s => ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ dst < e.nLeaf)
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_hasRefBody fun _ _ => by
    dsimp only [hasRefBodyProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    split_ifs <;> simp [memoryCost_pure]
  unfold hasRefProg
  realize [hloop]
  rcases d with ⟨e, dst⟩
  obtain ⟨tb, rfl, hv, hdst⟩ := h
  exact (hasRefProg_framedTriple hv hdst).1

private def findLeafDstBodyProg :
    (RelocEmitEnv × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((e, dst), found, bestDst, bestSrc) => do
    let val ← readBitsAtGenProg ⟨e.streamBase, e.bufOff + dst * e.slotBits, e.slotBits, e.w⟩
    if found = 1 then pure (1, bestDst, bestSrc)
    else if val = 0 then pure (0, bestDst, bestSrc)
    else do
      let hr ← hasRefProg (e, dst)
      if hr = 0 then pure (1, dst, val - 1)
      else pure (0, bestDst, bestSrc)

private def FindLeafDstBodyPre (w : ℕ) :
    (RelocEmitEnv × ℕ) × (ℕ × ℕ × ℕ) → Memory.State → Prop
  | ((e, dst), found, bd, bs), s =>
    ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ dst < e.nLeaf ∧ found ≤ 1 ∧ Fits w bd ∧ Fits w bs

private theorem realizes_findLeafDstBody :
    Realizes .exact findLeafDstBodyProg WordEncoding.encode WordEncoding.encode
      FindLeafDstBodyPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_hasRefProg]
  all_goals
    rcases d with ⟨⟨e, dst⟩, found, bd, bs⟩
    obtain ⟨tb, rfl, hv, hdst, hf, hbd, hbs⟩ := h
    try rw [clientState_readBitsAtGenProg] at *
    try rw [clientResult_readBitsAtGenProg] at *
    have := hv.buf_bit_lt hdst
    have := hv.totalBits_fits
    have := hv.nLeaf_lt_w
    have := hv.codeBits_le_w
    have := Nat.lt_two_pow_self (n := e.w)
    have hval : readBitsAt e.streamBase (e.bufOff + dst * e.slotBits) e.slotBits e.w s.mem <
        2 ^ e.w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hv.slotBits_le_w)
    dsimp only [Fits] at *
    first | exact hv.buf_ba hdst | exact ⟨tb, rfl, hv, hdst⟩ | omega

private def findLeafDstProg (e : RelocEmitEnv) : Memory.Prog (ℕ × ℕ × ℕ) :=
  forRangeFoldProg findLeafDstBodyProg e e.nLeaf (0, 0, 0)

private theorem findLeafDstProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) :
    let arr := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem
    forRangeFoldSafe findLeafDstBodyProg FindLeafDstBodyPre e.w e e.nLeaf (0, 0, 0) s ∧
    Memory.FramedTriple e.w s (findLeafDstProg e) ((2 + 2 * e.nLeaf) * e.nLeaf) ∅ fun r t =>
      r = ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2 ∧ t = s := by
  intro arr
  refine forRangeFoldProg_framed
    (fun k st t => st = ((findLeafDstStepPure e.nLeaf arr)^[k] (0, 0, 0, 0)).2 ∧ t = s ∧
      st.1 ≤ 1 ∧ Fits e.w st.2.1 ∧ Fits e.w st.2.2)
    ⟨rfl, rfl, by decide, Nat.two_pow_pos _, Nat.two_pow_pos _⟩
    (fun k hk st t ⟨hst, hte, hf, hbd, hbs⟩ _ => ?_) fun _ _ ⟨hst, hte, _⟩ _ => ⟨hst, hte⟩
  subst hte hst
  have hk_eq : ((findLeafDstStepPure e.nLeaf arr)^[k] (0, 0, 0, 0)).1 = k :=
    (findLeafDstStepPure_inv e.nLeaf arr k).1
  rw [Function.iterate_succ_apply']
  rcases hcur : (findLeafDstStepPure e.nLeaf arr)^[k] (0, 0, 0, 0) with ⟨dst, found, bd, bs⟩
  rw [hcur] at hk_eq hf hbd hbs
  dsimp only at hk_eq hf hbd hbs ⊢
  subst hk_eq
  have hrd := hv.readBuf_ft hk
  have hhr := (hasRefProg_framedTriple hv hk).2
  have hval_lt : arr dst < 2 ^ e.w :=
    (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hv.slotBits_le_w)
  have hdst_w : Fits e.w dst := hk.trans hv.nLeaf_lt_w
  refine ⟨⟨tb, rfl, hv, hk, hf, hbd, hbs⟩, ?_⟩
  unfold findLeafDstBodyProg findLeafDstStepPure
  dsimp only
  framed_triple
  all_goals simp [arr, *, show Fits e.w (arr dst - 1) by fits]

private theorem realizes_findLeafDstProg :
    Realizes .exact findLeafDstProg WordEncoding.encode WordEncoding.encode
      (fun w e s => ∃ tb, e.w = w ∧ e.Valid tb s.frontier) (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_findLeafDstBody fun _ _ => by
    dsimp only [findLeafDstBodyProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega
  unfold findLeafDstProg
  realize [hloop]
  clear hwords
  obtain ⟨tb, rfl, hv⟩ := h
  exact (findLeafDstProg_framedTriple hv).1

private def relocPhase1StepProg : RelocEmitEnv × ℕ → Memory.Prog ℕ
  | (e, numOps) => do
    let _ ← readBitsAtGenProg ⟨e.streamBase, e.bufOff, 1, e.w⟩
    let res ← findLeafDstProg e
    if res.1 = 1 then do
      let dst ← pure res.2.1
      let src ← pure res.2.2
      writeBitsAtGenProg (⟨e.streamBase, e.bufOff + dst * e.slotBits, e.slotBits, e.w⟩, 0)
      writeBitsAtGenProg
        (⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits),
          2 + 2 * e.slotBits, e.w⟩, 0 + 4 * (src + e.nLeaf * dst))
      pure (numOps + 1)
    else pure numOps

private def RelocPhase1StepPre (w : ℕ) : RelocEmitEnv × ℕ → Memory.State → Prop
  | (e, numOps), s =>
    ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ Memory.WellFormed w s ∧ numOps ≤ 2 * e.nLeaf ∧
      let arr := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits w s.mem
      let res := ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2
      res.1 = 1 → numOps < 2 * e.nLeaf ∧ arr res.2.1 - 1 < e.nLeaf

private theorem relocPhase1Step_goals {w numOps : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (h : RelocPhase1StepPre w (e, numOps) s) :
    let res := (Memory.spec 0).clientResult s (findLeafDstProg e)
    e.w = w ∧ BitAccessPre w ⟨e.streamBase, e.bufOff, 1, e.w⟩ s ∧
    (∃ tb, e.w = w ∧ e.Valid tb s.frontier) ∧
    (Memory.spec 0).clientState s (findLeafDstProg e) = s ∧
    Fits w 1 ∧ (res.1 = 1 →
      BitAccessPre w ⟨e.streamBase, e.bufOff + res.2.1 * e.slotBits, e.slotBits, e.w⟩ s ∧
      BitAccessPre w ⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits),
        2 + 2 * e.slotBits, e.w⟩ s ∧
      Fits w (e.bufOff + res.2.1 * e.slotBits) ∧ Fits w (e.outOff + numOps * (2 + 2 * e.slotBits)) ∧
      Fits w (0 + 4 * (res.2.2 + e.nLeaf * res.2.1)) ∧ Fits w (2 + 2 * e.slotBits) ∧
      Fits w (numOps + 1) ∧ Fits w 4) := by
  obtain ⟨tb, rfl, hv, hwf, hno_le, hact⟩ := h
  obtain ⟨hres_fl, hst_fl⟩ :=
    (framedTriple_iff_realization.mp (findLeafDstProg_framedTriple hv).2).2.2.2
  have := hv.two_nLeaf_lt_w
  have := hv.codeBits_le_w
  have := hv.slotBits_pos
  have := hv.totalBits_fits
  have := Nat.lt_two_pow_self (n := e.w)
  refine ⟨rfl, hv.ba0, ⟨tb, rfl, hv⟩, hst_fl, by unfold Fits; omega, fun hf => ?_⟩
  rw [hres_fl] at hf ⊢
  set arr := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem
  rcases findLeafDstPure_spec e.nLeaf arr with ⟨hf0, _⟩ | ⟨hf1, hdst_lt, harr_dst, _⟩
  · exact absurd (hf0.symm.trans hf) (by decide)
  · obtain ⟨hno_lt, hsrc_lt⟩ := hact hf1
    have hsrc' : ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2.2.2 < e.nLeaf := by
      dsimp only [arr] at harr_dst hsrc_lt ⊢
      omega
    have hhop := hv.op_fits (op := 0) (by omega) hsrc' hdst_lt
    have := hv.buf_bit_lt hdst_lt
    have := hv.out_bit_lt hno_lt
    dsimp only [Fits, encodeRelocOp] at *
    exact ⟨hv.buf_ba hdst_lt, hv.out_ba hno_lt, by omega, by omega, hhop, by omega, by omega,
      by omega⟩

private theorem realizes_relocPhase1Step :
    Realizes .exact relocPhase1StepProg WordEncoding.encode WordEncoding.encode
      RelocPhase1StepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_findLeafDstProg, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, numOps⟩
    obtain ⟨rfl, hba0, hfl, hst, h1, hact⟩ := relocPhase1Step_goals h
    repeat rw [clientState_readBitsAtGenProg] at *
    rw [hst] at *
    try rw [clientState_writeBitsAtGenProg] at *
    first
    | exact hba0
    | exact hfl
    | exact h1
    | (obtain ⟨hbab, hbao, hfb, hfo, hfv, hf2, hfn, hf4⟩ := hact hc
       dsimp only [Fits] at hfb hfo hfv hf2 hfn hf4 ⊢
       first | exact hbab | exact hbao | omega)

private def relocPhase1LoopProg : (RelocEmitEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, numOps), fuel) => iterate relocPhase1StepProg e fuel numOps

private theorem realizes_relocPhase1Loop :
    Realizes .exact relocPhase1LoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, n0), fuel) s =>
        iterationSafe relocPhase1StepProg RelocPhase1StepPre w e fuel n0 s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_relocPhase1Step
    fun ⟨e, _⟩ s => by
    dsimp only [relocPhase1StepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    simp only [memoryCost_bind']
    omega

private theorem findLeafDstPure_congr {n' : ℕ} {a₁ a₂ : ℕ → ℕ}
    (heq : ∀ i < n', a₁ i = a₂ i) :
    ∀ k ≤ n', (findLeafDstStepPure n' a₁)^[k] (0, 0, 0, 0) =
      (findLeafDstStepPure n' a₂)^[k] (0, 0, 0, 0)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      findLeafDstPure_congr heq k (by omega)]
    have hk1 := (findLeafDstStepPure_inv n' a₂ k).1
    have hhr : hasRefPure n' a₁ k = hasRefPure n' a₂ k := by
      suffices ∀ m ≤ n', (hasRefStepPure a₁ k)^[m] (0, 0) = (hasRefStepPure a₂ k)^[m] (0, 0) from
        congrArg Prod.snd (this n' le_rfl)
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm (by omega)]
        simp only [hasRefStepPure, (hasRefStepPure_inv a₂ k m).1, heq m (by omega)]
    simp only [findLeafDstStepPure, hk1, heq k (by omega), hhr]

private structure RelocMemInv (e : RelocEmitEnv) (s₀ : Memory.State)
    (arr : ℕ → ℕ) (numOps : ℕ) (code : ℕ → ℕ) (t : Memory.State) : Prop where
  wf : Memory.WellFormed e.w t
  fr : t.frontier = s₀.frontier
  buf : ∀ i < e.nLeaf,
    readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w t.mem = arr i
  out : ∀ j < numOps,
    readBitsAt e.streamBase (e.outOff + j * (2 + 2 * e.slotBits)) (2 + 2 * e.slotBits) e.w t.mem =
      code j
  disj : ∀ bitPos len, (bitPos + len ≤ e.bufOff ∨ e.bufOff + e.nLeaf * e.slotBits ≤ bitPos) →
    (bitPos + len ≤ e.outOff ∨ e.outOff + 2 * e.nLeaf * (2 + 2 * e.slotBits) ≤ bitPos) →
    readBitsAt e.streamBase bitPos len e.w t.mem = readBitsAt e.streamBase bitPos len e.w s₀.mem

private theorem bitSlot_outside_disjoint {off width n idx bp len : ℕ} (hi : idx < n)
    (h : bp + len ≤ off ∨ off + n * width ≤ bp) :
    off + idx * width + width ≤ bp ∨ bp + len ≤ off + idx * width := by
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := width) hi
  exact h.symm.imp (fun _ => by omega) (fun _ => by omega)

private theorem relocMemInv_update_buf {tb dst numOps : ℕ} {e : RelocEmitEnv}
    {s₀ t : Memory.State} {arr code : ℕ → ℕ}
    (hv : e.Valid tb s₀.frontier) (hdst : dst < e.nLeaf) (hno : numOps ≤ 2 * e.nLeaf)
    (hm : RelocMemInv e s₀ arr numOps code t) :
    RelocMemInv e s₀ (Function.update arr dst 0) numOps code
      { mem := writeBitsAt e.streamBase (e.bufOff + dst * e.slotBits) e.slotBits e.w t.mem 0
        frontier := t.frontier } := by
  refine ⟨hm.wf.writeBitsAt hv.slotBits_le_w 0, hm.fr, fun i hi => ?_, fun j hj => ?_,
    fun bp len hdb hdo => ?_⟩
  · by_cases hid : i = dst
    · subst hid
      simpa using readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)
    · rw [Function.update_of_ne hid, ← hm.buf i hi]
      exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos
        ((Nat.lt_or_gt_of_ne (Ne.symm hid)).imp
          (fun h => Nat.add_assoc _ _ _ ▸
            Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) _)
          (fun h => Nat.add_assoc _ _ _ ▸
            Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) _)) t.mem 0
  · rw [← hm.out j hj]
    exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos
      (hv.buf_disj_out_entry hdst (by omega)) t.mem 0
  · rw [← hm.disj bp len hdb hdo]
    exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos (bitSlot_outside_disjoint hdst hdb) t.mem 0

private theorem relocMemInv_update_out {tb numOps op : ℕ} {e : RelocEmitEnv}
    {s₀ t : Memory.State} {arr code : ℕ → ℕ}
    (hv : e.Valid tb s₀.frontier) (hno : numOps < 2 * e.nLeaf) (hop : op < 2 ^ (2 + 2 * e.slotBits))
    (hm : RelocMemInv e s₀ arr numOps code t) :
    RelocMemInv e s₀ arr (numOps + 1) (Function.update code numOps op)
      { mem := writeBitsAt e.streamBase (e.outOff + numOps * (2 + 2 * e.slotBits))
          (2 + 2 * e.slotBits) e.w t.mem op
        frontier := t.frontier } := by
  refine ⟨hm.wf.writeBitsAt hv.codeBits_le_w op, hm.fr, fun i hi => ?_, fun j hj => ?_,
    fun bp len hdb hdo => ?_⟩
  · rw [← hm.buf i hi]
    exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos (hv.buf_disj_out_entry hi hno).symm t.mem op
  · by_cases hjn : j = numOps
    · subst hjn
      simpa using readBitsAt_writeBitsAt_self _ _ _ _ _ hop
    · rw [Function.update_of_ne hjn, ← hm.out j (by omega)]
      exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos
        ((Nat.lt_or_gt_of_ne (Ne.symm hjn)).imp
          (fun h => Nat.add_assoc e.outOff _ _ ▸
            Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) e.outOff)
          (fun h => Nat.add_assoc e.outOff _ _ ▸
            Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) e.outOff)) t.mem op
  · rw [← hm.disj bp len hdb hdo]
    exact readBitsAt_writeBitsAt_of_disjoint hv.w_pos (bitSlot_outside_disjoint hno hdo) t.mem op

private structure RelocStateInv (e : RelocEmitEnv) (target : ℕ → ℕ) (s₀ : Memory.State)
    (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) (t : Memory.State) : Prop where
  mem : RelocMemInv e s₀ st.1 st.2.1 st.2.2 t
  inv : RelocInv ℕ e.nLeaf (· < 4 * e.nLeaf * e.nLeaf) target st.1 st.2.1 st.2.2
  pot : st.2.1 + 2 * (activeRelocSet e.nLeaf st.1).card ≤ 2 * e.nLeaf

private theorem relocPhase1StepProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {target : ℕ → ℕ}
    {s₀ t : Memory.State} {st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)}
    (hv : e.Valid tb s₀.frontier) (hdom : ∀ dst < e.nLeaf, target dst ≤ e.nLeaf)
    (hinv : RelocStateInv e target s₀ st t) :
    let st' := relocPhase1StepPure e.nLeaf st
    RelocPhase1StepPre e.w (e, st.2.1) t ∧
    Memory.FramedTriple e.w t (relocPhase1StepProg (e, st.2.1)) ((2 + 2 * e.nLeaf) * e.nLeaf + 10)
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun r t' =>
      r = st'.2.1 ∧ RelocStateInv e target s₀ st' t' := by
  intro st'
  rcases st with ⟨arr, numOps, code⟩
  obtain ⟨hm, hrinv, hpot⟩ := hinv
  dsimp only at hm hrinv hpot ⊢
  have hv_t : e.Valid tb t.frontier := hm.fr.symm ▸ hv
  set arr_t := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w t.mem
  have hcongr : ((findLeafDstStepPure e.nLeaf arr_t)^[e.nLeaf] (0, 0, 0, 0)).2 =
      ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2 :=
    congrArg Prod.snd (findLeafDstPure_congr hm.buf e.nLeaf le_rfl)
  set res := ((findLeafDstStepPure e.nLeaf arr)^[e.nLeaf] (0, 0, 0, 0)).2
  have hspec := findLeafDstPure_spec e.nLeaf arr
  change (res.1 = 0 ∧ _) ∨ (res.1 = 1 ∧ res.2.1 < e.nLeaf ∧ arr res.2.1 = 1 + res.2.2 ∧ _) at hspec
  have hact : res.1 = 1 → numOps < 2 * e.nLeaf ∧ arr_t res.2.1 - 1 < e.nLeaf := fun hr1 => by
    rcases hspec with ⟨hf0, _⟩ | ⟨_, hdst_lt, harr_dst, _⟩
    · exact absurd (hf0.symm.trans hr1) (by omega)
    · have := activeRelocSet_card_pos (arr := arr) hdst_lt (by omega)
      have := hrinv.sub res.2.1 hdst_lt (by omega)
      have := hdom res.2.1 hdst_lt
      rw [show arr_t res.2.1 = arr res.2.1 from hm.buf res.2.1 hdst_lt]
      exact ⟨by omega, by omega⟩
  refine ⟨⟨tb, rfl, hv_t, hm.wf, by omega, fun hr1 => by
    have hp := hact (hcongr.symm ▸ hr1)
    dsimp only [arr_t, res] at hp
    rwa [hcongr]⟩, ?_⟩
  have hrd0 := hv_t.read0_ft
  have hfl := (findLeafDstProg_framedTriple hv_t).2
  unfold relocPhase1StepProg st' relocPhase1StepPure
  simp only [pure_bind]
  refine (hrd0.call_eq (c₂ := (2 + 2 * e.nLeaf) * e.nLeaf + max 8 0) (Set.empty_subset _)
    (hfl.call_eq (c₂ := max 8 0) (Set.empty_subset _) ?_)).mono (by omega) fun _ _ => id
  rw [hcongr]
  refine Memory.FramedTriple.ite_max (c₁ := 8) (c₂ := 0) (fun h1 => ?_) fun hne => ?_
  · rcases hspec with ⟨hf0, _⟩ | ⟨_, hdst_lt, harr_dst, _⟩
    · exact absurd (hf0.symm.trans h1) (by omega)
    · have hno_lt := (hact h1).1
      have hsrc_lt : res.2.2 < e.nLeaf := by
        have := hrinv.sub res.2.1 hdst_lt (by omega)
        have := hdom res.2.1 hdst_lt
        omega
      have hu1 := relocMemInv_update_buf hv hdst_lt hno_lt.le hm
      have hu2 := relocMemInv_update_out hv hno_lt
        (hv.op_lt (op := 0) (by omega) hsrc_lt hdst_lt) hu1
      have hstep := relocPhase1StepPure_inv hdom (2 * e.nLeaf) (arr, numOps, code) hrinv hpot
      unfold relocPhase1StepPure at hstep
      dsimp only [encodeRelocOp] at hu2 hstep ⊢
      rw [ite_eq_left h1] at hstep ⊢
      refine (hv_t.writeBuf_ft hdst_lt hm.wf).call (c₂ := 4) subset_rfl fun _ _ ht2 _ => ?_
      subst ht2
      refine (RelocEmitEnv.Valid.writeOut_ft (hu1.fr.symm ▸ hv) hno_lt hu1.wf).call (c₂ := 0)
        subset_rfl fun _ _ ht3 _ => ?_
      subst ht3
      exact Memory.FramedTriple.pure ⟨rfl, hu2, hstep.1, hstep.2.1⟩
  · rw [ite_eq_right hne]
    exact Memory.FramedTriple.pure ⟨rfl, hm, hrinv, hpot⟩

private def findFirstNzBodyProg : (RelocEmitEnv × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((e, b), found, bestB) => do
    let val ← readBitsAtGenProg ⟨e.streamBase, e.bufOff + b * e.slotBits, e.slotBits, e.w⟩
    if found = 1 then pure (1, bestB)
    else if val = 0 then pure (0, bestB) else pure (1, b)

private def FindFirstNzBodyPre (w : ℕ) : (RelocEmitEnv × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((e, b), found, bb), s =>
    ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ b < e.nLeaf ∧ found ≤ 1 ∧ Fits w bb

private theorem realizes_findFirstNzBody :
    Realizes .exact findFirstNzBodyProg WordEncoding.encode WordEncoding.encode
      FindFirstNzBodyPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨⟨e, b⟩, found, bb⟩
    obtain ⟨tb, rfl, hv, hb, hf, hbb⟩ := h
    have := hv.buf_bit_lt hb
    have := hv.totalBits_fits
    have := hv.nLeaf_lt_w
    have := hv.codeBits_le_w
    have := Nat.lt_two_pow_self (n := e.w)
    dsimp only [Fits] at *
    first | exact hv.buf_ba hb | omega

private def findFirstNzProg (e : RelocEmitEnv) : Memory.Prog (ℕ × ℕ) :=
  forRangeFoldProg findFirstNzBodyProg e e.nLeaf (0, 0)

private theorem findFirstNzProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (hv : e.Valid tb s.frontier) :
    let arr := fun i => readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem
    forRangeFoldSafe findFirstNzBodyProg FindFirstNzBodyPre e.w e e.nLeaf (0, 0) s ∧
    Memory.FramedTriple e.w s (findFirstNzProg e) (2 * e.nLeaf) ∅ fun r t =>
      r = ((findFirstNzStepPure arr)^[e.nLeaf] (0, 0, 0)).2 ∧ t = s := by
  intro arr
  refine forRangeFoldProg_framed
    (fun k st t => st = ((findFirstNzStepPure arr)^[k] (0, 0, 0)).2 ∧ t = s ∧
      st.1 ≤ 1 ∧ Fits e.w st.2)
    ⟨rfl, rfl, by decide, Nat.two_pow_pos _⟩
    (fun k hk st t ⟨hst, hte, hf, hbb⟩ _ => ?_) fun _ _ ⟨hst, hte, _⟩ _ => ⟨hst, hte⟩
  subst hte hst
  have hk_eq := (findFirstNzStepPure_inv arr k).1
  rw [Function.iterate_succ_apply']
  rcases hcur : (findFirstNzStepPure arr)^[k] (0, 0, 0) with ⟨b, found, bb⟩
  rw [hcur] at hk_eq hf hbb
  dsimp only at hk_eq hf hbb ⊢
  subst hk_eq
  have hrd := hv.readBuf_ft hk
  have hb_fits : Fits e.w b := hk.trans hv.nLeaf_lt_w
  refine ⟨⟨tb, rfl, hv, hk, hf, hbb⟩, ?_⟩
  unfold findFirstNzBodyProg findFirstNzStepPure
  dsimp only
  framed_triple
  all_goals simp [arr, *]

private theorem realizes_findFirstNzProg :
    Realizes .exact findFirstNzProg WordEncoding.encode WordEncoding.encode
      (fun w e s => ∃ tb, e.w = w ∧ e.Valid tb s.frontier) (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_findFirstNzBody fun _ _ => by
    dsimp only [findFirstNzBodyProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega
  unfold findFirstNzProg
  realize [hloop]
  clear hwords
  obtain ⟨tb, rfl, hv⟩ := h
  exact (findFirstNzProg_framedTriple hv).1

private def traceCycleStepProg :
    (RelocEmitEnv × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | ((e, start), (done, cur), curOps) => do
    let _ ← readBitsAtGenProg ⟨e.streamBase, e.bufOff, 1, e.w⟩
    if done = 1 then pure ((1, cur), curOps)
    else do
      let sv ← readBitsAtGenProg ⟨e.streamBase, e.bufOff + cur * e.slotBits, e.slotBits, e.w⟩
      writeBitsAtGenProg (⟨e.streamBase, e.bufOff + cur * e.slotBits, e.slotBits, e.w⟩, 0)
      let s ← pure (sv - 1)
      if s = start then do
        writeBitsAtGenProg
          (⟨e.streamBase, e.outOff + curOps * (2 + 2 * e.slotBits),
            2 + 2 * e.slotBits, e.w⟩, 2 + 4 * (0 + e.nLeaf * cur))
        pure ((1, cur), curOps + 1)
      else do
        writeBitsAtGenProg
          (⟨e.streamBase, e.outOff + curOps * (2 + 2 * e.slotBits),
            2 + 2 * e.slotBits, e.w⟩, 0 + 4 * (s + e.nLeaf * cur))
        pure ((0, s), curOps + 1)

private def TraceCycleStepPre (w : ℕ) :
    (RelocEmitEnv × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | ((e, start), (done, cur), curOps), s =>
    ∃ tb, e.w = w ∧ e.Valid tb s.frontier ∧ cur < e.nLeaf ∧ curOps ≤ 2 * e.nLeaf ∧
      (done = 1 ∨ Memory.WellFormed w s ∧ start < e.nLeaf ∧ curOps < 2 * e.nLeaf ∧
        0 < readBitsAt e.streamBase (e.bufOff + cur * e.slotBits) e.slotBits w s.mem ∧
        readBitsAt e.streamBase (e.bufOff + cur * e.slotBits) e.slotBits w s.mem ≤ e.nLeaf)

private theorem traceCycleStep_goals {w start done cur curOps : ℕ} {e : RelocEmitEnv}
    {s : Memory.State}
    (h : TraceCycleStepPre w ((e, start), (done, cur), curOps) s) :
    let sv := readBitsAt e.streamBase (e.bufOff + cur * e.slotBits) e.slotBits e.w s.mem
    e.w = w ∧ BitAccessPre w ⟨e.streamBase, e.bufOff, 1, e.w⟩ s ∧ Fits w 1 ∧
    (done ≠ 1 →
      BitAccessPre w ⟨e.streamBase, e.bufOff + cur * e.slotBits, e.slotBits, e.w⟩ s ∧
      BitAccessPre w ⟨e.streamBase, e.outOff + curOps * (2 + 2 * e.slotBits),
        2 + 2 * e.slotBits, e.w⟩ s ∧
      1 ≤ sv ∧ Fits w (e.bufOff + cur * e.slotBits) ∧
      Fits w (e.outOff + curOps * (2 + 2 * e.slotBits)) ∧
      Fits w (2 + 4 * (0 + e.nLeaf * cur)) ∧ Fits w (0 + 4 * (sv - 1 + e.nLeaf * cur)) ∧
      Fits w (2 + 2 * e.slotBits) ∧ Fits w (curOps + 1) ∧ Fits w 4) := by
  obtain ⟨tb, rfl, hv, hcur, hops_le, hd⟩ := h
  have := hv.two_nLeaf_lt_w
  have := hv.codeBits_le_w
  have := hv.slotBits_pos
  have := hv.totalBits_fits
  have := Nat.lt_two_pow_self (n := e.w)
  refine ⟨rfl, hv.ba0, by unfold Fits; omega, fun hne => ?_⟩
  rcases hd with rfl | ⟨_, _, hops, hpos, hle⟩
  · exact absurd rfl hne
  · set sv := readBitsAt e.streamBase (e.bufOff + cur * e.slotBits) e.slotBits e.w s.mem
    have hlt2 := hv.op_fits (op := 2) (src := 0) (dst := cur) (by omega) hv.nLeaf_pos hcur
    have hlt0 := hv.op_fits (op := 0) (src := sv - 1) (dst := cur) (by omega) (by omega) hcur
    have := hv.buf_bit_lt hcur
    have := hv.out_bit_lt hops
    dsimp only [Fits, encodeRelocOp] at *
    exact ⟨hv.buf_ba hcur, hv.out_ba hops, by omega, by omega, by omega, hlt2, hlt0, by omega,
      by omega, by omega⟩

private theorem realizes_traceCycleStep :
    Realizes .exact traceCycleStepProg WordEncoding.encode WordEncoding.encode
      TraceCycleStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨e, start⟩, ⟨done, cur⟩, curOps⟩
    obtain ⟨rfl, hba0, h1, hact⟩ := traceCycleStep_goals h
    clear h
    try repeat rw [clientState_readBitsAtGenProg]
    try repeat rw [clientResult_readBitsAtGenProg]
    try repeat rw [clientState_writeBitsAtGenProg]
    first
    | exact hba0
    | exact h1
    | (obtain ⟨hbab, hbao, hpos, hfb, hfo, hfv2, hfv0, hf2, hfn, hf4⟩ := hact ‹done ≠ 1›
       dsimp only [Fits] at hfb hfo hfv2 hfv0 hf2 hfn hf4 ⊢
       first | exact hbab | exact hbao | omega)

private def traceCycleLoopProg :
    ((RelocEmitEnv × ℕ) × ((ℕ × ℕ) × ℕ)) × ℕ → Memory.Prog ((ℕ × ℕ) × ℕ)
  | ((ed, st), fuel) => iterate traceCycleStepProg ed fuel st

private theorem realizes_traceCycleLoop :
    Realizes .exact traceCycleLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((ed, st), fuel) s =>
        iterationSafe traceCycleStepProg TraceCycleStepPre w ed fuel st s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_traceCycleStep fun _ _ => by
    dsimp only [traceCycleStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

private def relocPhase2StepProg : RelocEmitEnv × ℕ → Memory.Prog ℕ
  | (e, numOps) => do
    let _ ← readBitsAtGenProg ⟨e.streamBase, e.bufOff, 1, e.w⟩
    let res ← findFirstNzProg e
    if res.1 = 1 then do
      let start ← pure res.2
      writeBitsAtGenProg
        (⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits),
          2 + 2 * e.slotBits, e.w⟩, 1 + 4 * (start + e.nLeaf * 0))
      let out ← traceCycleLoopProg (((e, start), (0, start), numOps + 1), e.nLeaf)
      pure out.2
    else pure numOps

private def relocPhase2LoopProg : (RelocEmitEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, n0), fuel) => iterate relocPhase2StepProg e fuel n0

/-- Width-free Word-RAM program compiling `target` stored at `e.bufOff` into relocation
micro-instructions at `e.outOff`, returning `numOps ≤ 2 * e.nLeaf`. -/
def emitRelocGenProg (e : RelocEmitEnv) : Memory.Prog ℕ := do
  let n1 ← relocPhase1LoopProg ((e, 0), e.nLeaf)
  relocPhase2LoopProg ((e, n1), e.nLeaf)

/-- Precondition for `emitRelocGenProg` at word width `w`. -/
@[expose] def RelocEmitPre (w : ℕ) (e : RelocEmitEnv) (s : Memory.State) : Prop :=
  ∃ (totalBits : ℕ) (target : ℕ → ℕ),
    e.w = w ∧ e.Valid totalBits s.frontier ∧ Memory.WellFormed w s ∧
    (∀ dst < e.nLeaf, readBitsAt e.streamBase (e.bufOff + dst * e.slotBits) e.slotBits w s.mem =
      target dst) ∧ (∀ dst < e.nLeaf, target dst ≤ e.nLeaf)

private theorem relocPhase1LoopProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {target : ℕ → ℕ}
    {s₀ : Memory.State} (hv : e.Valid tb s₀.frontier)
    (hwf : Memory.WellFormed e.w s₀) (hbuf : ∀ dst < e.nLeaf,
      readBitsAt e.streamBase (e.bufOff + dst * e.slotBits) e.slotBits e.w s₀.mem = target dst)
    (hdom : ∀ dst < e.nLeaf, target dst ≤ e.nLeaf) :
    let st₁ := (relocPhase1StepPure e.nLeaf)^[e.nLeaf] (target, 0, fun _ => 0)
    iterationSafe relocPhase1StepProg RelocPhase1StepPre e.w e e.nLeaf 0 s₀ ∧
    Memory.FramedTriple e.w s₀ (relocPhase1LoopProg ((e, 0), e.nLeaf))
      (((2 + 2 * e.nLeaf) * e.nLeaf + 10) * e.nLeaf)
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun n1 t₁ =>
      n1 = st₁.2.1 ∧ RelocStateInv e target s₀ st₁ t₁ :=
  Memory.FramedTriple.iterate
    (fun k r t => r = ((relocPhase1StepPure e.nLeaf)^[k] (target, 0, fun _ => 0)).2.1 ∧
      RelocStateInv e target s₀ ((relocPhase1StepPure e.nLeaf)^[k] (target, 0, fun _ => 0)) t)
    ⟨rfl, ⟨hwf, rfl, hbuf, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩,
      relocInv_init ℕ e.nLeaf _ target, by
        simpa [Nat.zero_add] using Nat.mul_le_mul_left 2 (activeRelocSet_card_le e.nLeaf target)⟩
    (fun k _ r t ⟨hr, hinv⟩ _ => by
      subst hr
      rw [Function.iterate_succ_apply']
      exact relocPhase1StepProg_framedTriple hv hdom hinv)
    fun _ _ h _ => h

private theorem findFirstNzPure_congr {n' : ℕ} {a₁ a₂ : ℕ → ℕ}
    (heq : ∀ i < n', a₁ i = a₂ i) :
    ∀ k ≤ n', (findFirstNzStepPure a₁)^[k] (0, 0, 0) = (findFirstNzStepPure a₂)^[k] (0, 0, 0)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      findFirstNzPure_congr heq k (by omega)]
    simp only [findFirstNzStepPure, (findFirstNzStepPure_inv a₂ k).1, heq k (by omega)]

private theorem traceCycleStepProg_framedTriple {tb start : ℕ} {e : RelocEmitEnv}
    {arr₀ target : ℕ → ℕ} {s₀ t : Memory.State} {st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ)}
    (hv : e.Valid tb s₀.frontier)
    (hstart : start < e.nLeaf) (hm : RelocMemInv e s₀ st.1.2 st.2.1 st.2.2 t)
    (hc : CycleInv ℕ e.nLeaf start (2 * e.nLeaf) (· < 4 * e.nLeaf * e.nLeaf) arr₀ target
      st.1.1.1 st.1.1.2 st.1.2 st.2.1 st.2.2) :
    let st' := traceCycleStepPure e.nLeaf start st
    TraceCycleStepPre e.w ((e, start), st.1.1, st.2.1) t ∧
    Memory.FramedTriple e.w t (traceCycleStepProg ((e, start), st.1.1, st.2.1)) 12
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun r t' =>
      r = (st'.1.1, st'.2.1) ∧ RelocMemInv e s₀ st'.1.2 st'.2.1 st'.2.2 t' ∧
      CycleInv ℕ e.nLeaf start (2 * e.nLeaf) (· < 4 * e.nLeaf * e.nLeaf) arr₀ target
        st'.1.1.1 st'.1.1.2 st'.1.2 st'.2.1 st'.2.2 := by
  rcases st with ⟨⟨⟨done, cur⟩, arr⟩, curOps, code⟩
  dsimp only at hm hc ⊢
  have hv_t : e.Valid tb t.frontier := hm.fr.symm ▸ hv
  by_cases hd1 : done = 1
  · subst hd1
    refine ⟨⟨tb, rfl, hv_t, hc.cur_lt, hc.ops_le, Or.inl rfl⟩, ?_⟩
    unfold traceCycleStepProg traceCycleStepPure
    dsimp only
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact hv_t.read0_ft.call_eq (c₂ := 10) (Set.empty_subset _)
      (Memory.FramedTriple.pure ⟨rfl, hm, hc⟩)
  · have hd0' : done = 0 := hc.done_cases.resolve_right hd1
    obtain ⟨harr_nz, _, _, _, _, hpot_c⟩ := hc.when_active hd0'
    have harr_le : arr cur ≤ e.nLeaf :=
      (hc.sub cur hc.cur_lt harr_nz).symm ▸
        hc.dom₀ cur hc.cur_lt (hc.sub cur hc.cur_lt harr_nz ▸ harr_nz)
    have hcard_pos := activeRelocSet_card_pos hc.cur_lt harr_nz
    have hops : curOps < 2 * e.nLeaf := by omega
    refine ⟨⟨tb, rfl, hv_t, hc.cur_lt, hops.le, Or.inr ⟨hm.wf, hstart, hops,
      hm.buf cur hc.cur_lt ▸ Nat.pos_of_ne_zero harr_nz, hm.buf cur hc.cur_lt ▸ harr_le⟩⟩, ?_⟩
    have hu1 := relocMemInv_update_buf hv hc.cur_lt hops.le hm
    have hc_next := (traceCycleStepPure_inv (fun _ _ _ => encodeRelocOp_lt)
      (((done, cur), arr), curOps, code) hc).1
    unfold traceCycleStepProg traceCycleStepPure at hc_next ⊢
    dsimp only [encodeRelocOp] at hc_next ⊢
    simp only [ite_eq_right hd1, pure_bind] at hc_next ⊢
    refine (hv_t.read0_ft.call_eq (c₂ := 2 + (4 + max 4 4)) (Set.empty_subset _)
      ((hv_t.readBuf_ft hc.cur_lt).call_eq (c₂ := 4 + max 4 4) (Set.empty_subset _)
        ((hv_t.writeBuf_ft hc.cur_lt hm.wf).call (c₂ := max 4 4) subset_rfl
          fun _ _ ht2 _ => ?_))).mono (by omega) fun _ _ => id
    subst ht2
    rw [hm.buf cur hc.cur_lt]
    refine Memory.FramedTriple.ite_max (c₁ := 4) (c₂ := 4) (fun h2 => ?_) fun h2 => ?_
    · simp only [ite_eq_left h2] at hc_next ⊢
      refine (RelocEmitEnv.Valid.writeOut_ft (hu1.fr.symm ▸ hv) hops hu1.wf).call (c₂ := 0)
        subset_rfl fun _ _ ht3 _ => ?_
      subst ht3
      exact Memory.FramedTriple.pure ⟨rfl,
        relocMemInv_update_out hv hops (hv.op_lt (op := 2) (src := 0) (by omega) hv.nLeaf_pos
          hc.cur_lt) hu1, hc_next⟩
    · simp only [ite_eq_right h2] at hc_next ⊢
      refine (RelocEmitEnv.Valid.writeOut_ft (hu1.fr.symm ▸ hv) hops hu1.wf).call (c₂ := 0)
        subset_rfl fun _ _ ht3 _ => ?_
      subst ht3
      exact Memory.FramedTriple.pure ⟨rfl,
        relocMemInv_update_out hv hops (hv.op_lt (op := 0) (src := arr cur - 1) (by omega)
          (by omega) hc.cur_lt) hu1, hc_next⟩

private theorem traceCycleLoopProg_framedTriple {tb start numOps : ℕ} {e : RelocEmitEnv}
    {arr₀ target arr code : ℕ → ℕ} {s₀ t : Memory.State}
    (hv : e.Valid tb s₀.frontier)
    (hstart : start < e.nLeaf) (hm : RelocMemInv e s₀ arr (numOps + 1) code t)
    (hc₀ : CycleInv ℕ e.nLeaf start (2 * e.nLeaf) (· < 4 * e.nLeaf * e.nLeaf) arr₀ target
      0 start arr (numOps + 1) code) :
    let stf := (traceCycleStepPure e.nLeaf start)^[e.nLeaf] (((0, start), arr), numOps + 1, code)
    iterationSafe traceCycleStepProg TraceCycleStepPre e.w
      (e, start) e.nLeaf ((0, start), numOps + 1) t ∧
    Memory.FramedTriple e.w t (traceCycleLoopProg (((e, start), (0, start), numOps + 1), e.nLeaf))
      (12 * e.nLeaf) (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun r t' =>
      r = (stf.1.1, stf.2.1) ∧ RelocMemInv e s₀ stf.1.2 stf.2.1 stf.2.2 t' ∧
      CycleInv ℕ e.nLeaf start (2 * e.nLeaf) (· < 4 * e.nLeaf * e.nLeaf) arr₀ target
        stf.1.1.1 stf.1.1.2 stf.1.2 stf.2.1 stf.2.2 :=
  Memory.FramedTriple.iterate
    (fun k r u =>
      let stk := (traceCycleStepPure e.nLeaf start)^[k] (((0, start), arr), numOps + 1, code)
      r = (stk.1.1, stk.2.1) ∧ RelocMemInv e s₀ stk.1.2 stk.2.1 stk.2.2 u ∧
      CycleInv ℕ e.nLeaf start (2 * e.nLeaf) (· < 4 * e.nLeaf * e.nLeaf) arr₀ target
        stk.1.1.1 stk.1.1.2 stk.1.2 stk.2.1 stk.2.2)
    ⟨rfl, hm, hc₀⟩
    (fun k _ r u ⟨hr, hmu, hcu⟩ _ => by
      subst hr
      rw [Function.iterate_succ_apply']
      exact traceCycleStepProg_framedTriple hv hstart hmu hcu)
    fun _ _ h _ => h

private def RelocPhase2StepPre (w : ℕ) : RelocEmitEnv × ℕ → Memory.State → Prop
  | (e, numOps), s =>
    ∃ tb target s₀ arr code,
      e.w = w ∧ e.Valid tb s₀.frontier ∧
      RelocStateInv e target s₀ (arr, numOps, code) s ∧
      (∀ dst < e.nLeaf, arr dst ≠ 0 → ∃ d < e.nLeaf, arr d = 1 + dst)

private theorem relocPhase2StepProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {target : ℕ → ℕ}
    {s₀ t : Memory.State} {st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)}
    (hv : e.Valid tb s₀.frontier) (hinv : RelocStateInv e target s₀ st t)
    (hall : ∀ dst < e.nLeaf, st.1 dst ≠ 0 → ∃ d < e.nLeaf, st.1 d = 1 + dst) :
    let st' := relocPhase2StepPure e.nLeaf st
    RelocPhase2StepPre e.w (e, st.2.1) t ∧
    Memory.FramedTriple e.w t (relocPhase2StepProg (e, st.2.1)) (14 * e.nLeaf + 6)
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun r t' =>
      r = st'.2.1 ∧ RelocStateInv e target s₀ st' t' ∧
      (∀ dst < e.nLeaf, st'.1 dst ≠ 0 → ∃ d < e.nLeaf, st'.1 d = 1 + dst) := by
  intro st'
  rcases st with ⟨arr, numOps, code⟩
  obtain ⟨hm, hrinv, hpot⟩ := hinv
  dsimp only at hm hrinv hpot hall ⊢
  have hv_t : e.Valid tb t.frontier := hm.fr.symm ▸ hv
  refine ⟨⟨tb, target, s₀, arr, code, rfl, hv, ⟨hm, hrinv, hpot⟩, hall⟩, ?_⟩
  have hcongr : ((findFirstNzStepPure fun i =>
      readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w t.mem)^[e.nLeaf]
      (0, 0, 0)).2 = ((findFirstNzStepPure arr)^[e.nLeaf] (0, 0, 0)).2 :=
    congrArg Prod.snd (findFirstNzPure_congr hm.buf e.nLeaf le_rfl)
  unfold relocPhase2StepProg st' relocPhase2StepPure
  simp only [pure_bind]
  refine (hv_t.read0_ft.call_eq (c₂ := 2 * e.nLeaf + max (4 + 12 * e.nLeaf) 0)
    (Set.empty_subset _) ((findFirstNzProg_framedTriple hv_t).2.call_eq
      (c₂ := max (4 + 12 * e.nLeaf) 0) (Set.empty_subset _) ?_)).mono (by omega) fun _ _ => id
  rw [hcongr]
  refine Memory.FramedTriple.ite_max (c₁ := 4 + 12 * e.nLeaf) (c₂ := 0) (fun h1 => ?_) fun hne => ?_
  · rcases findFirstNzPure_spec e.nLeaf arr with ⟨hf0, _⟩ | ⟨_, hst_lt, hst_nz⟩
    · exact absurd (hf0.symm.trans h1) (by omega)
    · have hcard_pos := activeRelocSet_card_pos hst_lt hst_nz
      have hno : numOps < 2 * e.nLeaf := by omega
      have hu1 :=
        relocMemInv_update_out hv hno (hv.op_lt (op := 1) (by omega) hst_lt hv.nLeaf_pos) hm
      have hc0 := cycleInv_init (fun _ _ _ => encodeRelocOp_lt) hrinv hall hpot hst_lt hst_nz
      have hstep := relocPhase2StepPure_inv (fun _ _ _ => encodeRelocOp_lt)
        (arr, numOps, code) hrinv hall hpot
      unfold relocPhase2StepPure at hstep
      dsimp only [encodeRelocOp] at hu1 hstep ⊢
      rw [ite_eq_left h1] at hstep ⊢
      refine (hv_t.writeOut_ft hno hm.wf).call (c₂ := 12 * e.nLeaf) subset_rfl fun _ _ ht2 _ => ?_
      subst ht2
      refine (traceCycleLoopProg_framedTriple hv hst_lt hu1 hc0).2.call (c₂ := 0) subset_rfl
        fun _ _ ⟨hr_tc, hm_tc, _⟩ _ => ?_
      subst hr_tc
      exact Memory.FramedTriple.pure ⟨rfl, ⟨hm_tc, hstep.1, hstep.2.2.1⟩, hstep.2.1⟩
  · rw [ite_eq_right hne]
    exact Memory.FramedTriple.pure ⟨rfl, ⟨hm, hrinv, hpot⟩, hall⟩

private theorem relocPhase2Step_goals {w numOps : ℕ} {e : RelocEmitEnv} {s : Memory.State}
    (h : RelocPhase2StepPre w (e, numOps) s) :
    let res := (Memory.spec 0).clientResult s (findFirstNzProg e)
    let w1Prog := writeBitsAtGenProg
      (⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits), 2 + 2 * e.slotBits, e.w⟩,
        1 + 4 * (res.2 + e.nLeaf * 0))
    e.w = w ∧ BitAccessPre w ⟨e.streamBase, e.bufOff, 1, e.w⟩ s ∧
    (∃ tb, e.w = w ∧ e.Valid tb s.frontier) ∧
    (Memory.spec 0).clientState s (findFirstNzProg e) = s ∧ Fits w 1 ∧
    (res.1 = 1 →
      BitAccessPre w ⟨e.streamBase, e.outOff + numOps * (2 + 2 * e.slotBits),
        2 + 2 * e.slotBits, e.w⟩ s ∧
      iterationSafe traceCycleStepProg TraceCycleStepPre w (e, res.2) e.nLeaf
        ((0, res.2), numOps + 1) ((Memory.spec 0).clientState s w1Prog) ∧
      Fits w (e.outOff + numOps * (2 + 2 * e.slotBits)) ∧
      Fits w (1 + 4 * (res.2 + e.nLeaf * 0)) ∧ Fits w (2 + 2 * e.slotBits) ∧
      Fits w (numOps + 1) ∧ Fits w 4) := by
  obtain ⟨tb, target, s₀, arr, code, rfl, hv, ⟨hm, hrinv, hpot⟩, hall⟩ := h
  dsimp only at hm hrinv hpot
  have hv_t : e.Valid tb s.frontier := hm.fr.symm ▸ hv
  obtain ⟨hres_fn, hst_fn⟩ :=
    (framedTriple_iff_realization.mp (findFirstNzProg_framedTriple hv_t).2).2.2.2
  have := hv_t.two_nLeaf_lt_w
  have := hv_t.codeBits_le_w
  have := hv_t.slotBits_pos
  have := hv_t.totalBits_fits
  have := Nat.lt_two_pow_self (n := e.w)
  refine ⟨rfl, hv_t.ba0, ⟨tb, rfl, hv_t⟩, hst_fn, by unfold Fits; omega, fun hf => ?_⟩
  rw [hres_fn] at hf ⊢
  set res := ((findFirstNzStepPure fun i =>
    readBitsAt e.streamBase (e.bufOff + i * e.slotBits) e.slotBits e.w s.mem)^[e.nLeaf]
      (0, 0, 0)).2
  have hcongr := congrArg Prod.snd (findFirstNzPure_congr hm.buf e.nLeaf le_rfl)
  have hfn_spec := findFirstNzPure_spec e.nLeaf arr
  rw [← hcongr] at hfn_spec
  rcases hfn_spec with ⟨hf0, _⟩ | ⟨_, hst_lt, hst_nz⟩
  · exact absurd (hf0.symm.trans hf) (by decide)
  · have hcard_pos := activeRelocSet_card_pos hst_lt hst_nz
    have hno : numOps < 2 * e.nLeaf := by omega
    have hop_lt := hv.op_lt (op := 1) (by omega) hst_lt hv.nLeaf_pos
    have hhop := hv.op_fits (op := 1) (by omega) hst_lt hv.nLeaf_pos
    have hst_w1 := (framedTriple_iff_realization.mp (hv_t.writeOut_ft hno hm.wf
      (v := encodeRelocOp e.nLeaf 1 res.2 0))).2.2.2
    have := hv.out_bit_lt hno
    refine ⟨hv_t.out_ba hno, ?_, by dsimp only [Fits] at *; omega, hhop,
      by dsimp only [Fits] at *; omega, by dsimp only [Fits] at *; omega,
      by dsimp only [Fits] at *; omega⟩
    rw [show 1 + 4 * (res.2 + e.nLeaf * 0) = encodeRelocOp e.nLeaf 1 res.2 0 from rfl, hst_w1]
    exact (traceCycleLoopProg_framedTriple hv hst_lt (relocMemInv_update_out hv hno hop_lt hm)
      (cycleInv_init (fun _ _ _ => encodeRelocOp_lt) hrinv hall hpot hst_lt hst_nz)).1

private theorem realizes_relocPhase2Step :
    Realizes .exact relocPhase2StepProg WordEncoding.encode WordEncoding.encode
      RelocPhase2StepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_findFirstNzProg, realizes_writeBitsAtGen,
    realizes_traceCycleLoop]
  all_goals
    rcases d with ⟨e, numOps⟩
    obtain ⟨rfl, hba0, hfn, hst, h1, hact⟩ := relocPhase2Step_goals h
    repeat rw [clientState_readBitsAtGenProg] at *
    rw [hst] at *
    first
    | exact hba0
    | exact hfn
    | exact h1
    | (obtain ⟨hbao, hloop, hfo, hfv, hf2, hfn, hf4⟩ := hact hc
       dsimp only [Fits] at hfo hfv hf2 hfn hf4 ⊢
       first | exact hbao | exact hloop | omega)

private theorem relocPhase2LoopProg_framedTriple {tb : ℕ} {e : RelocEmitEnv} {target : ℕ → ℕ}
    {s₀ t : Memory.State} {st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)}
    (hv : e.Valid tb s₀.frontier) (hinv : RelocStateInv e target s₀ st t)
    (hall : ∀ dst < e.nLeaf, st.1 dst ≠ 0 → ∃ d < e.nLeaf, st.1 d = 1 + dst) :
    let stf := (relocPhase2StepPure e.nLeaf)^[e.nLeaf] st
    iterationSafe relocPhase2StepProg RelocPhase2StepPre e.w e e.nLeaf st.2.1 t ∧
    Memory.FramedTriple e.w t (relocPhase2LoopProg ((e, st.2.1), e.nLeaf))
      ((14 * e.nLeaf + 6) * e.nLeaf)
      (Set.Ico e.streamBase (e.streamBase + packedWords tb 1 e.w)) fun n2 t' =>
      n2 = stf.2.1 ∧ RelocStateInv e target s₀ stf t' :=
  Memory.FramedTriple.iterate
    (fun k r u =>
      let stk := (relocPhase2StepPure e.nLeaf)^[k] st
      r = stk.2.1 ∧ RelocStateInv e target s₀ stk u ∧
      (∀ dst < e.nLeaf, stk.1 dst ≠ 0 → ∃ d < e.nLeaf, stk.1 d = 1 + dst))
    ⟨rfl, hinv, hall⟩
    (fun k _ r u ⟨hr, hiu, hau⟩ _ => by
      subst hr
      rw [Function.iterate_succ_apply']
      exact relocPhase2StepProg_framedTriple hv hiu hau)
    fun _ _ ⟨hr, hiu, _⟩ _ => ⟨hr, hiu⟩

private theorem realizes_relocPhase2Loop :
    Realizes .exact relocPhase2LoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, n0), fuel) s =>
        iterationSafe relocPhase2StepProg RelocPhase2StepPre w e fuel n0 s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_relocPhase2Step
    fun ⟨e, _⟩ s => by
    dsimp only [relocPhase2StepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

/-- Uniform parameter-free `Realizes .exact` certificate for `emitRelocGenProg`. -/
theorem realizes_emitRelocGen :
    Realizes .exact emitRelocGenProg WordEncoding.encode WordEncoding.encode
      RelocEmitPre (fun _ _ => 0) := by
  realize [realizes_relocPhase1Loop, realizes_relocPhase2Loop]
  · clear hwords
    obtain ⟨tb, target, rfl, hv, hwf, hbuf, hdom⟩ := h
    exact (relocPhase1LoopProg_framedTriple hv hwf hbuf hdom).1
  · clear hwords
    obtain ⟨tb, target, rfl, hv, hwf, hbuf, hdom⟩ := h
    have hp1 := relocPhase1LoopProg_framedTriple hv hwf hbuf hdom
    have hall1 := (relocPhase1_all_ref ℕ hdom (2 * d.nLeaf)
      (Nat.zero_add _ ▸ Nat.mul_le_mul_left 2 (activeRelocSet_card_le d.nLeaf target))).2.2
    obtain ⟨hn1, hst1⟩ := (framedTriple_iff_realization.mp hp1.2).2.2.2
    rw [hn1]
    exact (relocPhase2LoopProg_framedTriple hv hst1 hall1).1

/-- `Memory.FramedTriple` specification of `emitRelocGenProg` confined to
`[e.streamBase, e.streamBase + packedWords totalBits 1 e.w)`, writing
`(emitRelocPure e.nLeaf target).2` to `e.outOff`, leaving disjoint bitstream intervals outside
`bufOff` and `outOff` unchanged. -/
theorem emitRelocGenProg_framedTriple {totalBits : ℕ} {e : RelocEmitEnv} {target : ℕ → ℕ}
    {s : Memory.State} (hv : e.Valid totalBits s.frontier) (hwf : Memory.WellFormed e.w s)
    (hbuf : ∀ dst < e.nLeaf,
      readBitsAt e.streamBase (e.bufOff + dst * e.slotBits) e.slotBits e.w s.mem = target dst)
    (hdom : ∀ dst < e.nLeaf, target dst ≤ e.nLeaf) :
    let out := emitRelocPure e.nLeaf target
    Memory.FramedTriple e.w s (emitRelocGenProg e) (emitRelocCost e.nLeaf)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 e.w)) fun numOps s' =>
      numOps = out.1 ∧ numOps ≤ 2 * ((Finset.range e.nLeaf).filter fun b => target b ≠ 0).card ∧
      numOps ≤ 2 * e.nLeaf ∧ Memory.WellFormed e.w s' ∧ s'.frontier = s.frontier ∧
      (∀ t < numOps,
        readBitsAt e.streamBase (e.outOff + t * (2 + 2 * e.slotBits)) (2 + 2 * e.slotBits) e.w
          s'.mem = out.2 t) ∧
      (∀ bitPos len, (bitPos + len ≤ e.bufOff ∨ e.bufOff + e.nLeaf * e.slotBits ≤ bitPos) →
        (bitPos + len ≤ e.outOff ∨ e.outOff + 2 * e.nLeaf * (2 + 2 * e.slotBits) ≤ bitPos) →
        readBitsAt e.streamBase bitPos len e.w s'.mem =
          readBitsAt e.streamBase bitPos len e.w s.mem) := by
  intro out
  have hp1 := relocPhase1LoopProg_framedTriple hv hwf hbuf hdom
  have hall1 := (relocPhase1_all_ref ℕ hdom (2 * e.nLeaf)
    (Nat.zero_add _ ▸ Nat.mul_le_mul_left 2 (activeRelocSet_card_le e.nLeaf target))).2.2
  unfold emitRelocGenProg emitRelocCost
  refine hp1.2.call subset_rfl fun n1 t1 ⟨hn1, hst1⟩ _ => ?_
  subst hn1
  refine (relocPhase2LoopProg_framedTriple hv hst1 hall1).2.mono le_rfl
    fun r t ⟨hr, ⟨hm, _, hpot2⟩⟩ => ?_
  subst hr
  exact ⟨rfl, emitRelocPure_len_le_card, by omega, hm.wf, hm.fr, hm.out, hm.disj⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
