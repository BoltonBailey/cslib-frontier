/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.ParamsCompute
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.BucketOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Single-Tape Block Copy, New-Epoch Metadata Initialization, and Streaming Rebuild (`Memory.Prog`)

This module implements the deterministic `Memory.Prog` subroutines (`¬ReadsWidth`, certified via
`RealizesBounded .exact`) for single-tape `1 · OPT` epoch capacity migration:
1. **Overlapping-Safe Block Copy (`copyRightwardProg`, `copyLeftwardProg`)**:
   * `copyRightwardProg` copies `[srcBase, +len)` rightward to `[dstBase, +len)`
     (`srcBase ≤ dstBase`) in reverse index order `len - 1 .. 0` so overlapping ranges never
     clobber unread words;
   * `copyLeftwardProg` copies `[srcBase, +len)` leftward to `[dstBase, +len)` (`dstBase ≤ srcBase`)
     in forward index order `0 .. len - 1`.
2. **New-Epoch Table & Zeroed Metadata Initialization (`initNewEpochMetaProg`)**:
   * builds the Four-Russians carryless multiplication table via `initTableGenProg` and zeros
     `[newMetaBase + offCompLM, newMetaBase + offCompItems)`, establishing `ReducedKWise.Rep`,
     `DictStateInv ... (Dictionary.empty U)`, `FixedCoupled`, and `slotPotential = 0`.
3. **Old-Item Key/Value Reconstruction & Fresh-Key Streaming Append (`readOldItemKeyValGenProg`,
   `streamInsertFreshGenProg`, `streamAllItemsProg`)**:
   * reconstructs `(u_i, v_i)` from dense slot `i < n` of the right-aligned old item suffix via
     `recoverOwnerBucketGenProg`, `evalHashGenProg`, and Feistel inversion;
   * appends `(u_i, v_i)` into `[0, i + 1)` at `(newMetaBase, arenaBase)` without duplicate search
     (valid by injectivity of `reconstructKeyAt_spec`), preserving all unread old items `d > i` by
     `newItemEnd_le_oldItemNextWord`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.copyRightwardProg`,
  `copyLeftwardProg`: overlapping-safe rightward and leftward word-block copy programs.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.initNewEpochMetaProg`:
  Four-Russians table and zeroed compacted metadata initializer.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.readOldItemKeyValGenProg`,
  `streamInsertFreshGenProg`, `streamAllItemsProg`: single-tape streaming rebuild programs.

## Main results

* `copyRightwardProg_spec`, `realizesBounded_copyRightward`,
  `copyLeftwardProg_spec`, `realizesBounded_copyLeftward`: correctness and `RealizesBounded`
  certificates for overlapping-safe word-block shifts.
* `initNewEpochMetaProg_spec`, `realizesBounded_initNewEpochMeta`: empty new-epoch invariant and
  `RealizesBounded` certificate.
* `streamInsertFreshGenProg_spec`, `realizesBounded_streamInsertFreshGen`: fresh-key append
  correctness (`≤ 45360` amortized memory operations) and `RealizesBounded` certificate.
* `streamAllItemsProg_spec`, `realizesBounded_streamAllItems`: full `n`-item single-tape streaming
  rebuild establishing `DictStateInv` and `FixedCoupled` for `s_abs` in `O(n)` deterministic steps.
* `compactedSplitRep_of_reloc`: transports `CompactedSplitRep` after leftward relocation to `base`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–4 and 6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.ReducedKWise
open Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
open Cslib.Probability

attribute [local wram_arith] epochHashSpace epochQBits epochHashB qBits ReducedKWise.tabBase
  ReducedKWise.seedWords mOfSeed offHashParams offCompParams

/-! ## Section 1: Overlapping-Safe Rightward and Leftward Block Copy (`Memory.Prog`) -/

private def copyRightStepProg : (ℕ × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | ((srcBase, (dstBase, len)), k) => do
    let idx ← pure (len - 1 - k)
    let val ← Memory.read (srcBase + idx)
    Memory.write (dstBase + idx) val
    pure (k + 1)

private def CopyRightStepPre (w : ℕ) : (ℕ × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((srcBase, (dstBase, len)), k), s =>
    srcBase ≤ dstBase ∧ k < len ∧ dstBase + len ≤ s.frontier ∧ Fits w 1

private theorem realizesBounded_copyRightStep :
    RealizesBounded .exact copyRightStepProg
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := ℕ))
      CopyRightStepPre (fun _ _ => 0) := by
  realize cases ⟨⟨srcBase, ⟨dstBase, len⟩⟩, k⟩
  all_goals (
    obtain ⟨hle, hk, hfr, hfit1⟩ := h
    first | omega | exact hmem.frontier_fits.of_le (by omega))

private theorem copyRightLoop_spec {w srcBase dstBase len : ℕ} {s₀ : Memory.State}
    (hwf : ∀ a < s₀.frontier, Fits w (s₀.mem a))
    (hle : srcBase ≤ dstBase) (hfr : dstBase + len ≤ s₀.frontier) (hfit1 : Fits w 1) :
    iterationSafe copyRightStepProg CopyRightStepPre w (srcBase, (dstBase, len)) len 0 s₀ ∧
    FramedTriple w s₀ (iterate copyRightStepProg (srcBase, (dstBase, len)) len 0)
      (2 * len) (Set.Ico dstBase (dstBase + len))
      fun _ s' => s'.frontier = s₀.frontier ∧
        ∀ j < len, s'.mem (dstBase + j) = s₀.mem (srcBase + j) := by
  refine FramedTriple.iterate
    (fun k acc s => acc = k ∧ s.frontier = s₀.frontier ∧
      (∀ j, len - k ≤ j → j < len → s.mem (dstBase + j) = s₀.mem (srcBase + j)) ∧
      (∀ a < dstBase + (len - k), s.mem a = s₀.mem a))
    ⟨rfl, rfl, fun _ h1 h2 => absurd h2 (by omega), fun _ _ => rfl⟩
    (fun k hk acc s ⟨hacc, hfr_s, hhi, hlo⟩ _ => by
      subst acc
      have hsrc_eq : s.mem (srcBase + (len - 1 - k)) = s₀.mem (srcBase + (len - 1 - k)) :=
        hlo _ (by omega)
      have hval_fit : Fits w (s.mem (srcBase + (len - 1 - k))) :=
        hsrc_eq ▸ hwf (srcBase + (len - 1 - k)) (by omega)
      refine ⟨⟨hle, hk, by omega, hfit1⟩, ?_⟩
      dsimp only [copyRightStepProg]
      framed_triple
      refine ⟨rfl, hfr_s, fun j h1 h2 => ?_, fun a ha => ?_⟩
      · rcases eq_or_ne j (len - 1 - k) with rfl | hne
        · simpa using hsrc_eq
        · exact (Function.update_of_ne (by omega) _ _).trans (hhi j (by omega) h2)
      · exact (Function.update_of_ne (by omega) _ _).trans (hlo a (by omega)))
    (fun _ _ ⟨_, hfr', hcopied, _⟩ _ => ⟨hfr', fun j hj => hcopied j (by omega) hj⟩)

/-- Copy `len` words rightward from `[srcBase, +len)` to `[dstBase, +len)` (`srcBase ≤ dstBase`)
in reverse order (`¬ReadsWidth`). -/
def copyRightwardProg : (ℕ × ℕ) × ℕ → Memory.Prog Unit
  | ((srcBase, dstBase), len) => do
    let _ ← iterate copyRightStepProg (srcBase, (dstBase, len)) len 0
    pure ()

/-- Entry precondition for `copyRightwardProg`. -/
@[expose] def CopyRightwardPre (w : ℕ) : (ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((srcBase, dstBase), len), s =>
    srcBase ≤ dstBase ∧ dstBase + len ≤ s.frontier ∧ Fits w 1

theorem realizesBounded_copyRightward :
    RealizesBounded .exact copyRightwardProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      CopyRightwardPre (fun _ _ => 0) := by
  realize [realizesBounded_copyRightStep] cases ⟨⟨srcBase, dstBase⟩, len⟩
  exact iterationSafe_imp (copyRightLoop_spec (fun a _ => hmem.mem_fits a) h.1 h.2.1 h.2.2).1
    (fun _ => rfl) (fun _ _ hs => hs)

theorem copyRightwardProg_spec {w srcBase dstBase len : ℕ} {s₀ : Memory.State}
    (hwf : ∀ a < s₀.frontier, Fits w (s₀.mem a))
    (hle : srcBase ≤ dstBase) (hfr : dstBase + len ≤ s₀.frontier) (hfit1 : Fits w 1) :
    let d := ((srcBase, dstBase), len)
    let prog := copyRightwardProg d
    let s' := (Memory.spec 0).clientState s₀ prog
    CopyRightwardPre w d s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    memoryCost prog s₀ ≤ 2 * len ∧
    s'.frontier = s₀.frontier ∧
    (∀ j < len, s'.mem (dstBase + j) = s₀.mem (srcBase + j)) ∧
    (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + len) → s'.mem a = s₀.mem a) := by
  have hft : FramedTriple w s₀ (copyRightwardProg ((srcBase, dstBase), len)) (2 * len)
      (Set.Ico dstBase (dstBase + len))
      fun _ s' => s'.frontier = s₀.frontier ∧
        ∀ j < len, s'.mem (dstBase + j) = s₀.mem (srcBase + j) := by
    simpa only [copyRightwardProg, add_zero] using
      (copyRightLoop_spec hwf hle hfr hfit1).2.call Set.Subset.rfl fun _ _ h _ =>
        FramedTriple.pure (a := ()) (c := 0) h
  obtain ⟨hv, hc, hfr', hmod, hcp⟩ := hft.realization_of_frontier_eq
  exact ⟨⟨hle, hfr, hfit1⟩, hv, hc, hfr', hcp, fun a ha => by_contra fun hne => ha (hmod a hne)⟩

private def copyLeftStepProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((srcBase, dstBase), k) => do
    let val ← Memory.read (srcBase + k)
    Memory.write (dstBase + k) val
    pure (k + 1)

private def CopyLeftStepPre (w : ℕ) : (ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((srcBase, dstBase), k), s =>
    dstBase ≤ srcBase ∧ srcBase + k < s.frontier ∧ Fits w 1

private theorem realizesBounded_copyLeftStep :
    RealizesBounded .exact copyLeftStepProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      CopyLeftStepPre (fun _ _ => 0) := by
  realize cases ⟨⟨srcBase, dstBase⟩, k⟩
  all_goals (
    obtain ⟨hle, hlt, hfit1⟩ := h
    exact hmem.frontier_fits.of_le (by omega))

private theorem copyLeftLoop_spec {w srcBase dstBase len : ℕ} {s₀ : Memory.State}
    (hwf : ∀ a < s₀.frontier, Fits w (s₀.mem a))
    (hle : dstBase ≤ srcBase) (hfr : srcBase + len ≤ s₀.frontier) (hfit1 : Fits w 1) :
    iterationSafe copyLeftStepProg CopyLeftStepPre w (srcBase, dstBase) len 0 s₀ ∧
    FramedTriple w s₀ (iterate copyLeftStepProg (srcBase, dstBase) len 0)
      (2 * len) (Set.Ico dstBase (dstBase + len))
      fun _ s' => s'.frontier = s₀.frontier ∧
        ∀ j < len, s'.mem (dstBase + j) = s₀.mem (srcBase + j) := by
  refine FramedTriple.iterate
    (fun k acc s => acc = k ∧ s.frontier = s₀.frontier ∧
      (∀ j < k, s.mem (dstBase + j) = s₀.mem (srcBase + j)) ∧
      (∀ a, dstBase + k ≤ a → s.mem a = s₀.mem a))
    ⟨rfl, rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim, fun _ _ => rfl⟩
    (fun k hk acc s ⟨hacc, hfr_s, hlo, hhi⟩ _ => by
      subst acc
      have hsrc_eq : s.mem (srcBase + k) = s₀.mem (srcBase + k) := hhi _ (by omega)
      have hval_fit : Fits w (s.mem (srcBase + k)) := hsrc_eq ▸ hwf (srcBase + k) (by omega)
      refine ⟨⟨hle, by omega, hfit1⟩, ?_⟩
      dsimp only [copyLeftStepProg]
      framed_triple
      refine ⟨rfl, hfr_s, fun j hj => ?_, fun a ha => ?_⟩
      · rcases eq_or_ne j k with rfl | hne
        · simpa using hsrc_eq
        · exact (Function.update_of_ne (by omega) _ _).trans (hlo j (by omega))
      · exact (Function.update_of_ne (by omega) _ _).trans (hhi a (by omega)))
    (fun _ _ ⟨_, hfr', hcopied, _⟩ _ => ⟨hfr', hcopied⟩)

/-- Copy `len` words leftward from `[srcBase, +len)` to `[dstBase, +len)` (`dstBase ≤ srcBase`)
in forward order (`¬ReadsWidth`). -/
def copyLeftwardProg : (ℕ × ℕ) × ℕ → Memory.Prog Unit
  | ((srcBase, dstBase), len) => do
    let _ ← iterate copyLeftStepProg (srcBase, dstBase) len 0
    pure ()

/-- Entry precondition for `copyLeftwardProg`. -/
@[expose] def CopyLeftwardPre (w : ℕ) : (ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((srcBase, dstBase), len), s =>
    dstBase ≤ srcBase ∧ srcBase + len ≤ s.frontier ∧ Fits w 1

theorem realizesBounded_copyLeftward :
    RealizesBounded .exact copyLeftwardProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      CopyLeftwardPre (fun _ _ => 0) := by
  realize [realizesBounded_copyLeftStep] cases ⟨⟨srcBase, dstBase⟩, len⟩
  exact iterationSafe_imp (copyLeftLoop_spec (fun a _ => hmem.mem_fits a) h.1 h.2.1 h.2.2).1
    (fun _ => rfl) (fun _ _ hs => hs)

theorem copyLeftwardProg_spec {w srcBase dstBase len : ℕ} {s₀ : Memory.State}
    (hwf : ∀ a < s₀.frontier, Fits w (s₀.mem a))
    (hle : dstBase ≤ srcBase) (hfr : srcBase + len ≤ s₀.frontier) (hfit1 : Fits w 1) :
    let d := ((srcBase, dstBase), len)
    let prog := copyLeftwardProg d
    let s' := (Memory.spec 0).clientState s₀ prog
    CopyLeftwardPre w d s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    memoryCost prog s₀ ≤ 2 * len ∧
    s'.frontier = s₀.frontier ∧
    (∀ j < len, s'.mem (dstBase + j) = s₀.mem (srcBase + j)) ∧
    (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + len) → s'.mem a = s₀.mem a) := by
  have hft : FramedTriple w s₀ (copyLeftwardProg ((srcBase, dstBase), len)) (2 * len)
      (Set.Ico dstBase (dstBase + len))
      fun _ s' => s'.frontier = s₀.frontier ∧
        ∀ j < len, s'.mem (dstBase + j) = s₀.mem (srcBase + j) := by
    simpa only [copyLeftwardProg, add_zero] using
      (copyLeftLoop_spec hwf hle hfr hfit1).2.call Set.Subset.rfl fun _ _ h _ =>
        FramedTriple.pure (a := ()) (c := 0) h
  obtain ⟨hv, hc, hfr', hmod, hcp⟩ := hft.realization_of_frontier_eq
  exact ⟨⟨hle, hfr, hfit1⟩, hv, hc, hfr', hcp, fun a ha => by_contra fun hne => ha (hmod a hne)⟩

/-! ## Section 2: New-Epoch Four-Russians Table and Zeroed Metadata Initializer -/

/-- Build the Four-Russians table at `newMetaBase + 225` and zero compacted metadata
`[newMetaBase + offCompLM, newMetaBase + offCompItems)` (`¬ReadsWidth`). -/
def initNewEpochMetaProg : (HashParams × CompParams) × ℕ → Memory.Prog Unit
  | ((newHp, newCp), newMetaBase) => do
    let _ ← initTableGenProg (newHp, newMetaBase + 225)
    let offLM ← pure (225 + cpHashSpace newCp)
    let metaWords ← pure (cpOffItems newCp - offLM)
    let _ ← iterate zeroWordsStepProg (newMetaBase + offLM) metaWords 0
    pure ()

/-- Entry precondition for `initNewEpochMetaProg`. -/
@[expose] def InitNewEpochMetaPre (w : ℕ) :
    (HashParams × CompParams) × ℕ → Memory.State → Prop
  | ((newHp, newCp), newMetaBase), s =>
    ∃ U V N,
      0 < w ∧ 1 ≤ N ∧ N ≤ U ∧ Fits w U ∧ V ≤ 2 ^ w ∧
      newHp = mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3 ∧
      newCp = mkCompParams U V w N ∧
      newMetaBase + offCompItems U w N ≤ s.frontier ∧
      Fits w (newMetaBase + offCompItems U w N)

private theorem hashTable_fits {w U N metaBase : ℕ} {s₀ : Memory.State}
    (hNU : N ≤ U) (hU : Fits w U)
    (hfr : metaBase + offCompItems U w N ≤ s₀.frontier)
    (hfit : Fits w (metaBase + offCompItems U w N)) :
    (metaBase + 225) +
        ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3 ≤ s₀.frontier ∧
      Fits w ((metaBase + 225) +
        ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3) ∧
      2 * reducedChunkBits
        (reducedTrinomialStep (qBits U N) (hashB N) (totalMicroBits N)) < w := by
  have hw2 : 2 ≤ w := by
    by_contra hlt2
    have := Nat.pow_le_pow_right two_pos (show w ≤ 1 by omega)
    have : 225 < 2 ^ w := fits_const_of_offCompItems hfit le_rfl
    omega
  have hlm_le := offCompLM_le_offCompItems U w N
  have hfit_h : Fits w ((metaBase + 225) +
      ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3) :=
    hfit.of_le (by wram_omega)
  exact ⟨by wram_omega, hfit_h,
    ReducedKWise.two_mul_reducedChunkBits_lt_of_fits_space
      (two_mul_reducedChunkBits_hash_le hw2 hNU hU.le) hfit_h⟩

theorem realizesBounded_initNewEpochMeta :
    RealizesBounded .exact initNewEpochMetaProg
      (WordEncoding.encode (α := (HashParams × CompParams) × ℕ))
      (WordEncoding.encode (α := Unit))
      InitNewEpochMetaPre (fun _ _ => 0) := by
  set_option realize.stageLoopEnv true in
  realize [realizesBounded_initTableGen, realizesBounded_zeroWordsStep]
    cases ⟨⟨newHp, newCp⟩, newMetaBase⟩
  all_goals (
    obtain ⟨U, V, N, hw, hN, hNU, hU, _hV, rfl, rfl, hfr, hfit⟩ := h
    try simp only [cpHashSpace_mk, cpOffItems_mk] at *
    have hlm_le := offCompLM_le_offCompItems U w N
    obtain ⟨hfr_h, hfit_h, hc_lt⟩ := hashTable_fits hNU hU hfr hfit
    obtain ⟨hpre_tab, _, _, hfr_tab, _, _⟩ := initTableGenProg_spec (k := 3) hc_lt hfr_h hfit_h
    first
    | wram_omega
    | exact hpre_tab
    | exact (zeroWordsLoop_spec (w := w) (by wram_omega [hfr_tab])).1)

theorem initNewEpochMetaProg_spec {w U V N newMetaBase arenaBase : ℕ}
    {θ_new : QuotHashSeed U N} {s₀ : Memory.State}
    (hw : 0 < w) (hN : 1 ≤ N) (hNU : N ≤ U) (hU : Fits w U) (hV : V ≤ 2 ^ w)
    (hfr : newMetaBase + offCompItems U w N ≤ s₀.frontier)
    (hfit : Fits w (newMetaBase + offCompItems U w N))
    (hseed : ReducedKWise.SeedRep (newMetaBase + epochHdrWords)
      (qBits U N) (hashB N) (totalMicroBits N) 3 θ_new s₀.mem) :
    let d := ((mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3,
      mkCompParams U V w N), newMetaBase)
    let prog := initNewEpochMetaProg d
    let s' := (Memory.spec 0).clientState s₀ prog
    InitNewEpochMetaPre w d s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    memoryCost prog s₀ ≤ 256 * N + 475 ∧
    s'.frontier = s₀.frontier ∧
    ReducedKWise.Rep (newMetaBase + epochHdrWords) w
      (qBits U N) (hashB N) (totalMicroBits N) 3 θ_new s'.mem ∧
    totalSlots N (compGmAt newMetaBase U w N s'.mem) = 0 ∧
    slotPotential N (compGmAt newMetaBase U w N s'.mem) = 0 ∧
    (∃ s_fix₀ : Memory.State,
      DictStateInv U V (ghostW w) N 0 θ_new (Dictionary.empty U) s_fix₀ ∧
      FixedCoupled newMetaBase arenaBase U V w N s_fix₀ s') ∧
    (∀ a, ¬(newMetaBase + epochHdrWords ≤ a ∧ a < newMetaBase + offCompItems U w N) →
      s'.mem a = s₀.mem a) := by
  intro d prog s'
  obtain ⟨hfr_h, hfit_h, hc_lt⟩ := hashTable_fits hNU hU hfr hfit
  have hlm_le := offCompLM_le_offCompItems U w N
  have hoff_lm : offCompLM U w N =
      225 + ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3 := rfl
  obtain ⟨_, hv_tab, hc_tab, hfr_tab, htab_rep, hframe_tab⟩ :=
    initTableGenProg_spec (k := 3) (s₀ := s₀) hc_lt hfr_h hfit_h
  set s₁ := (Memory.spec 0).clientState s₀
    (initTableGenProg
      (mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3, newMetaBase + 225))
  obtain ⟨_, hv_zw, hc_zw, hfr_zw', hz_mem, hframe_zw⟩ := zeroWordsLoop_spec (w := w)
    (baseAddr := newMetaBase + offCompLM U w N) (n := offCompItems U w N - offCompLM U w N)
    (s₀ := s₁) (by omega)
  have hs'_eq : s' = (Memory.spec 0).clientState s₁ (iterate zeroWordsStepProg
      (newMetaBase + offCompLM U w N) (offCompItems U w N - offCompLM U w N) 0) := by
    dsimp only [s', prog, d, initNewEpochMetaProg, s₁, offCompLM, epochHdrWords]
    simp only [pure_bind, cpHashSpace_mk, cpOffItems_mk]
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
  obtain ⟨hlm_zero, hgm_zero, htd_zero, hdt_zero⟩ := compMeta_congr (metaBase := newMetaBase)
    (U := U) (N := N) (mem := fun _ => 0) (mem' := s'.mem) hw fun a hlo hhi => by
      rw [hs'_eq, ← Nat.add_sub_of_le hlo]
      exact hz_mem (a - (newMetaBase + offCompLM U w N)) (by omega)
  let s_fix₀ : Memory.State := ⟨fun _ => 0, 0⟩
  have hgm_z : compGmAt newMetaBase U w N s'.mem = fun _ => 0 :=
    hgm_zero.trans <| funext fun _ => by
      simp only [compGmAt, BitPackedArray.readPacked_zero, ite_self]
  have hgm_fix₀ : gmAt 0 U V (ghostW w) N (hashSpace U (ghostW w) N) s_fix₀.mem = fun _ => 0 :=
    funext fun _ => by simp only [gmAt, s_fix₀, BitPackedArray.readPacked_zero, ite_self]
  obtain ⟨hinv₀, hpot₀⟩ := dictStateInv_of_zero (U := U) (V := V) (w₀ := ghostW w)
    (n_max := N) (base := 0) θ_new (s := s_fix₀) (congrFun hgm_fix₀)
    (fun _ => by simp only [lmAt, s_fix₀, BitPackedArray.readPacked_zero, ite_self])
  have htot₀ : totalSlots N (compGmAt newMetaBase U w N s'.mem) = 0 := by
    rw [hgm_z, ← hgm_fix₀, hinv₀.htot, Dictionary.dom_empty, Finset.card_empty]
  have hpos_cap : 0 < max (maxTailItems N) 1 :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  refine ⟨⟨U, V, N, hw, hN, hNU, hU, hV, rfl, rfl, hfr, hfit⟩, ?_, ?_,
    by rw [hs'_eq, hfr_zw', hfr_tab], epochHashRep_congr ⟨htab_rep,
      (hframe_tab _ (Or.inl (by
        dsimp only [ReducedKWise.tabBase, ReducedKWise.seedWords, epochHdrWords]
        omega))).trans hseed.1,
      fun j m => (hframe_tab _ (Or.inl (by
        dsimp only [ReducedKWise.tabBase, ReducedKWise.seedWords, epochHdrWords]
        have := m.isLt
        fin_cases j <;> dsimp only <;> omega))).trans (hseed.2 j m)⟩
      (fun a _ hhi => hs'_eq.symm ▸ hframe_zw a (Or.inl hhi)),
    htot₀, by rwa [hgm_z, ← hgm_fix₀],
    ⟨s_fix₀, hinv₀, hgm_z.trans hgm_fix₀.symm, hlm_zero.trans <| funext fun _ => by
        simp only [compLmAt, lmAt, s_fix₀, BitPackedArray.readPacked_zero, ite_self],
      by rw [hgm_z, ite_self]; exact windowInv_zero _ _ _ _,
      fun x => (congrFun htd_zero x).symm ▸ by
        simpa only [compTDAt, BitPackedArray.readPacked_zero, ite_self] using hpos_cap,
      fun x => (congrFun hdt_zero x).symm ▸ by
        simpa only [compDTAt, BitPackedArray.readPacked_zero, ite_self] using hpos_cap,
      fun _ hi => absurd (htot₀ ▸ show _ < totalSlots N _ from hi) (Nat.not_lt_zero _),
      fun _ hi => absurd (htot₀ ▸ show _ < totalSlots N _ from hi) (Nat.not_lt_zero _)⟩,
    fun a ha => ?_⟩
  · simp only [prog, d, initNewEpochMetaProg, cpHashSpace_mk, cpOffItems_mk, pure_bind,
      validHistory_bind', StateTransitionSpec.clientHistory_pure]
    exact ⟨hv_tab, hv_zw, trivial⟩
  · have := two_pow_two_mul_reducedChunkBits_hash_le U N
    have := offCompItems_le_linear hw hNU hU
    simp only [prog, d, initNewEpochMetaProg, cpHashSpace_mk, cpOffItems_mk, pure_bind,
      memoryCost_bind', memoryCost_pure]
    dsimp only [s₁, offCompLM, epochHdrWords] at hc_zw ⊢
    omega
  · dsimp only [epochHdrWords] at ha
    rw [hs'_eq, hframe_zw a (by omega)]
    exact hframe_tab a ((lt_or_ge a (newMetaBase + 225)).elim
      (fun _ => Or.inl (by dsimp only [ReducedKWise.tabBase]; omega)) (fun _ => Or.inr (by omega)))

/-! ## Section 3: Old-Item `(u_i, v_i)` Reconstruction (`readOldItemKeyValGenProg`) -/

private def feistelReconstructProg : CompParams × ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | (cp, ((b, q), hq)) => do
    let b_bits ← pure (cpBucketBits cp)
    let b_mask ← pure (cpBucketMask cp)
    let low ← pure ((hq &&& b_mask) ^^^ (b &&& b_mask))
    pure ((q <<< b_bits) + low)

private def FeistelReconstructPre (w : ℕ) : CompParams × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | (cp, ((b, q), hq)), _s =>
    Fits w b ∧ Fits w q ∧ Fits w hq ∧ Fits w (cpBucketBits cp) ∧ Fits w (cpBucketMask cp) ∧
    cpBucketMask cp = 2 ^ cpBucketBits cp - 1 ∧
    Fits w (feistelReconstruct (cpBucketBits cp) (fun _ => hq) b q)

private theorem clientResult_feistelReconstructProg (cp : CompParams) (b q hq : ℕ)
    (hmask : cpBucketMask cp = 2 ^ cpBucketBits cp - 1) (s : Memory.State) :
    (Memory.spec 0).clientResult s (feistelReconstructProg (cp, ((b, q), hq))) =
      feistelReconstruct (cpBucketBits cp) (fun _ => hq) b q := by
  dsimp only [feistelReconstructProg, feistelReconstruct]
  simp only [pure_bind, prog_clientResult_pure, hmask, Nat.shiftLeft_eq,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem clientState_feistelReconstructProg (d : CompParams × ((ℕ × ℕ) × ℕ))
    (s : Memory.State) :
    (Memory.spec 0).clientState s (feistelReconstructProg d) = s := by
  rcases d with ⟨cp, ⟨⟨b, q⟩, hq⟩⟩; rfl

private theorem memoryCost_feistelReconstructProg (d : CompParams × ((ℕ × ℕ) × ℕ))
    (s : Memory.State) :
    memoryCost (feistelReconstructProg d) s = 0 := by
  rcases d with ⟨cp, ⟨⟨b, q⟩, hq⟩⟩; rfl

private theorem realizesBounded_feistelReconstruct :
    RealizesBounded .exact feistelReconstructProg
      (WordEncoding.encode (α := CompParams × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ))
      FeistelReconstructPre (fun _ _ => 0) := by
  realize cases ⟨cp, ⟨⟨b, q⟩, hq⟩⟩
  all_goals (
    obtain ⟨hb, hq_fit, hhq, hbb, hbm, hmask, hrec⟩ := h
    first
    | exact Nat.xor_lt_two_pow (Nat.and_le_right.trans_lt hbm) (Nat.and_le_right.trans_lt hbm)
    | simpa only [feistelReconstruct, Nat.shiftLeft_eq, hmask,
        Nat.and_two_pow_sub_one_eq_mod] using hrec)

/-- Shared quotient-hash evaluation certificate at `(metaBase + 225, metaBase + 63)`. -/
private theorem evalHashAtQuot_spec {w U N metaBase q : ℕ} {θ : QuotHashSeed U N}
    {s₀ : Memory.State}
    (hw : 0 < w) (hNU : N ≤ U) (hU : Fits w U)
    (hfr : metaBase + offCompItems U w N ≤ s₀.frontier)
    (hfit : Fits w (metaBase + offCompItems U w N))
    (hrep : ReducedKWise.Rep (metaBase + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ s₀.mem)
    (hq_lt : q < 2 ^ quotientBits U N) :
    let hp := mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3
    let d := (hp, metaBase + 225, metaBase + 63, q)
    let prog := evalHashGenProg d
    let s' := (Memory.spec 0).clientState s₀ prog
    EvalHashGenPre w d s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    memoryCost prog s₀ ≤ 45151 ∧
    (Memory.spec 0).clientResult s₀ prog = hValOfSeed U N θ q ∧
    s'.frontier = s₀.frontier ∧
    (∀ a, ¬(metaBase + 63 ≤ a ∧ a < metaBase + 225) → s'.mem a = s₀.mem a) := by
  obtain ⟨hfr_h, hfit_h, hc_lt⟩ := hashTable_fits hNU hU hfr hfit
  have hlm_le := offCompLM_le_offCompItems U w N
  obtain ⟨hpre, hv, hcost, hres, hfr', hout⟩ :=
    evalHashGenProg_spec (w := w) (U := 2 ^ quotientBits U N)
      (w₀ := qBits U N) (b := hashB N) (b' := totalMicroBits N) (k := 3)
      (hashBase := metaBase + 225) (scratchBase := metaBase + 63)
      (θ := θ) (u := ⟨q, hq_lt⟩) (s₀ := s₀)
      (qBits_pos U N) (qBits_le_of_le_pow hw hU.le)
      (two_pow_quotientBits_le_two_pow_qBits U N)
      (totalMicroBits_le_of_le_pow hNU hU.le) (by decide) hc_lt
      hfr_h hfit_h (by wram_omega) (hfit.of_le (by wram_omega)) (Or.inr (by wram_omega)) hrep
  exact ⟨hpre, hv, hcost.trans_eq (by decide),
    hres.trans (by simp only [hValOfSeed, evalQuotHash, Nat.mod_eq_of_lt hq_lt]),
    hfr', fun a ha => hout a (by wram_omega)⟩

/-- Reconstruct `(u_d, v_d)` at dense slot `idx_d` of the old epoch (`¬ReadsWidth`). -/
def readOldItemKeyValGenProg :
    ((HashParams × CompParams) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | (((oldHp, oldCp), (oldMetaBase, oldItemBase)), idx_d) => do
    let q ← readCompQuotGenProg ((oldCp, oldItemBase), idx_d)
    let v ← readCompValGenProg ((oldCp, oldItemBase), idx_d)
    let b ← recoverOwnerBucketGenProg ((oldCp, oldMetaBase), idx_d)
    let hq ← evalHashGenProg (oldHp, oldMetaBase + 225, oldMetaBase + 63, q)
    let u ← feistelReconstructProg (oldCp, ((b, q), hq))
    pure (u, v)

/-- Entry precondition for `readOldItemKeyValGenProg`. -/
@[expose] def ReadOldItemKeyValPre (w : ℕ) :
    ((HashParams × CompParams) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((oldHp, oldCp), (oldMetaBase, oldItemBase)), idx_d), s =>
    ∃ U V N n, ∃ θ : QuotHashSeed U N,
      0 < w ∧ 1 ≤ N ∧ N ≤ U ∧ Fits w U ∧ V ≤ 2 ^ w ∧
      oldHp = mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3 ∧
      oldCp = mkCompParams U V w N ∧
      oldMetaBase + offCompItems U w N ≤ oldItemBase ∧
      oldItemBase + compactedItemWords U V w N n ≤ s.frontier ∧
      Fits w (oldMetaBase + offCompItems U w N) ∧
      ReducedKWise.Rep (oldMetaBase + epochHdrWords) w (qBits U N) (hashB N)
        (totalMicroBits N) 3 θ s.mem ∧
      SlotStoreInv N (compGmAt oldMetaBase U w N s.mem) ∧
      (0 < bucketBits N →
        TailDenseInv N (compGmAt oldMetaBase U w N s.mem 0) (compGmAt oldMetaBase U w N s.mem 1)
          (compTDAt oldMetaBase U w N s.mem) (compDTAt oldMetaBase U w N s.mem)) ∧
      epochTotalSlots N (compGmAt oldMetaBase U w N s.mem) = n ∧
      idx_d < n ∧
      reconstructKeyAt oldMetaBase oldItemBase U V w N n θ s.mem idx_d < U

theorem readOldItemKeyValGenProg_spec {w U V N n oldMetaBase oldItemBase idx_d : ℕ}
    {θ : QuotHashSeed U N} {s₀ : Memory.State}
    (hw : 0 < w) (hN : 1 ≤ N) (hNU : N ≤ U) (hU : Fits w U) (hV : V ≤ 2 ^ w)
    (hitem : oldMetaBase + offCompItems U w N ≤ oldItemBase)
    (hfr : oldItemBase + compactedItemWords U V w N n ≤ s₀.frontier)
    (hfit : Fits w (oldMetaBase + offCompItems U w N))
    (hrep : ReducedKWise.Rep (oldMetaBase + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ s₀.mem)
    (hslot : SlotStoreInv N (compGmAt oldMetaBase U w N s₀.mem))
    (htd : 0 < bucketBits N →
      TailDenseInv N (compGmAt oldMetaBase U w N s₀.mem 0) (compGmAt oldMetaBase U w N s₀.mem 1)
        (compTDAt oldMetaBase U w N s₀.mem) (compDTAt oldMetaBase U w N s₀.mem))
    (htot : epochTotalSlots N (compGmAt oldMetaBase U w N s₀.mem) = n)
    (hd : idx_d < n)
    (hrec_lt : reconstructKeyAt oldMetaBase oldItemBase U V w N n θ s₀.mem idx_d < U) :
    let oldHp := mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3
    let oldCp := mkCompParams U V w N
    let d := (((oldHp, oldCp), (oldMetaBase, oldItemBase)), idx_d)
    let prog := readOldItemKeyValGenProg d
    let s' := (Memory.spec 0).clientState s₀ prog
    ReadOldItemKeyValPre w d s₀ ∧
    ValidProg w 0 s₀ prog ∧
    memoryCost prog s₀ ≤ 45180 ∧
    (Memory.spec 0).clientResult s₀ prog =
      (reconstructKeyAt oldMetaBase oldItemBase U V w N n θ s₀.mem idx_d,
        compValAt oldItemBase U V w N n s₀.mem idx_d) ∧
    s'.frontier = s₀.frontier ∧
    (∀ a, ¬(oldMetaBase + 63 ≤ a ∧ a < oldMetaBase + 225) → s'.mem a = s₀.mem a) := by
  intro oldHp oldCp d prog s'
  have hmeta_fr := hitem.trans (le_trans (Nat.le_add_right _ _) hfr)
  have hitem_env : CompItemEnv w oldCp oldItemBase n s₀ := ⟨U, V, N, hw, hN, hNU, hU, hV, rfl, hfr⟩
  obtain ⟨_, hv_eh, hcost_eh, hres_eh, hfr_eh, hout_eh⟩ := evalHashAtQuot_spec hw hNU hU hmeta_fr
    hfit hrep (compQuotAt_lt oldItemBase U V w N n s₀.mem idx_d)
  have hq_ro := bind_of_readOnly (F := 0) (clientState_readCompQuotGenProg _ s₀)
    (clientResult_readCompQuotGenProg (U := U) (V := V) (w := w) (N := N)
      (itemBase := oldItemBase) hd s₀)
    (validProg_readCompQuotGen ⟨n, hitem_env, hd⟩)
  have hv_ro := bind_of_readOnly (F := 0) (clientState_readCompValGenProg _ s₀)
    (clientResult_readCompValGenProg (U := U) (V := V) (w := w) (N := N)
      (itemBase := oldItemBase) hd s₀)
    (validProg_readCompValGen ⟨n, hitem_env, hd⟩)
  have hb_ro := bind_of_readOnly (F := 0) (clientState_recoverOwnerBucketGenProg _ s₀)
    (clientResult_recoverOwnerBucketGenProg (V := V) hslot htd (htot.symm ▸ hd))
    (validProg_recoverOwnerBucketGen
      ⟨U, V, N, hw, hN, hNU, hU, hV, rfl, hmeta_fr, hslot, htd, htot.symm ▸ hd⟩)
  have hs'_eq : s' = (Memory.spec 0).clientState s₀ (evalHashGenProg
      (oldHp, oldMetaBase + 225, oldMetaBase + 63,
        compQuotAt oldItemBase U V w N n s₀.mem idx_d)) := by
    dsimp only [s', prog, d, readOldItemKeyValGenProg]
    rw [(hq_ro _ _).1, (hv_ro _ _).1, (hb_ro _ _).1, StateTransitionSpec.clientState_bind, hres_eh,
      StateTransitionSpec.clientState_bind, clientState_feistelReconstructProg,
      StateTransitionSpec.clientState_pure]
  refine ⟨⟨U, V, N, n, θ, hw, hN, hNU, hU, hV, rfl, rfl, hitem, hfr, hfit, hrep,
      hslot, htd, htot, hd, hrec_lt⟩,
    ?_, ?_, ?_, hs'_eq ▸ hfr_eh, fun a ha => hs'_eq ▸ hout_eh a ha⟩
  · dsimp only [prog, d, readOldItemKeyValGenProg]
    rw [(hq_ro _ _).2.2.2, (hv_ro _ _).2.2.2, (hb_ro _ _).2.2.2]
    exact validProg_bind (fun _ => hv_eh) fun _ => trivial
  · have hcb := memoryCost_recoverOwnerBucketGenProg_le ((oldCp, oldMetaBase), idx_d) s₀
    dsimp only [prog, d, readOldItemKeyValGenProg]
    rw [(hq_ro _ _).2.2.1, (hv_ro _ _).2.2.1, (hb_ro _ _).2.2.1, memoryCost_readCompQuotGenProg,
      memoryCost_readCompValGenProg, memoryCost_bind', hres_eh, memoryCost_bind',
      memoryCost_feistelReconstructProg, memoryCost_pure]
    dsimp only [oldHp, oldCp] at hcb ⊢
    omega
  · dsimp only [prog, d, readOldItemKeyValGenProg]
    rw [(hq_ro _ _).2.1, (hv_ro _ _).2.1, (hb_ro _ _).2.1, prog_clientResult_bind, hres_eh,
      prog_clientResult_bind,
      clientResult_feistelReconstructProg oldCp _ _ _ (cpBucketMask_mk U V w N),
      cpBucketBits_mk, prog_clientResult_pure, reconstructKeyAt, feistelReconstruct,
      feistelReconstruct]

theorem realizesBounded_readOldItemKeyValGen :
    RealizesBounded .exact readOldItemKeyValGenProg
      (WordEncoding.encode (α := ((HashParams × CompParams) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      ReadOldItemKeyValPre (fun _ _ => 0) := by
  realize [realizesBounded_readCompQuotGen, realizesBounded_readCompValGen,
    realizesBounded_recoverOwnerBucketGen, realizesBounded_evalHashGen,
    realizesBounded_feistelReconstruct]
    cases ⟨⟨⟨oldHp, oldCp⟩, ⟨oldMetaBase, oldItemBase⟩⟩, idx_d⟩
  all_goals (
    obtain ⟨U, V, N, n, θ, hw, hN, hNU, hU, hV, rfl, rfl, hitem, hfr, hfit, hrep,
      hslot, htd, htot, hd, hrec_lt⟩ := h
    have hmeta_fr := hitem.trans (le_trans (Nat.le_add_right _ _) hfr)
    have hcp_fit := fits_mkCompParams (U := U) (V := V) (w := w) (N := N) hw hNU hU hV hfit
    have hq_lt := compQuotAt_lt oldItemBase U V w N n s.mem idx_d
    obtain ⟨heh_pre, _, _, hres_eh, _, _⟩ := evalHashAtQuot_spec hw hNU hU hmeta_fr hfit hrep hq_lt
    simp only [clientState_readCompQuotGenProg, clientState_readCompValGenProg,
      clientState_recoverOwnerBucketGenProg,
      clientResult_readCompQuotGenProg (U := U) (V := V) (w := w) (N := N) hd,
      clientResult_recoverOwnerBucketGenProg (V := V) hslot htd (htot.symm ▸ hd), hres_eh] at *
    first
    | exact hfit.of_le (by wram_omega)
    | exact ⟨n, ⟨U, V, N, hw, hN, hNU, hU, hV, rfl, hfr⟩, hd⟩
    | exact ⟨U, V, N, hw, hN, hNU, hU, hV, rfl, hmeta_fr, hslot, htd, htot.symm ▸ hd⟩
    | exact heh_pre
    | refine ⟨lt_of_lt_of_le (ownerBucketOfDense_lt_and_slotOf hslot htd (htot.symm ▸ hd)).1
          (((Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)).trans
            (Nat.pow_log_le_self 2 (by omega))).trans (hNU.trans_lt hU).le),
        hq_lt.trans_le (Nat.pow_le_pow_right two_pos (quotientBits_le_of_le_pow hU.le)),
        (fits_compFeistelCoords (V := V) (s := s) hw hNU hU hV hfit (Nat.two_pow_pos w)
          (hValOfSeed_lt U N θ _)).2.1,
        hcp_fit ⟨20, by decide⟩, hcp_fit ⟨21, by decide⟩, cpBucketMask_mk U V w N,
        by
          rw [cpBucketBits_mk, feistelReconstruct]
          rw [reconstructKeyAt, feistelReconstruct] at hrec_lt
          exact hrec_lt.trans hU⟩)

/-! ## Section 4: Fresh-Key Streaming Insertion (`streamInsertFreshGenProg`) -/

/-- Insert a fresh `(u, v)` pair (`¬(s_abs ⟨u, hu⟩).isSome`) into `(newMetaBase, arenaBase)`
without duplicate bucket search (`¬ReadsWidth`). -/
def streamInsertFreshGenProg :
    ((HashParams × CompParams) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog Unit
  | (((newHp, newCp), (newMetaBase, arenaBase)), (u, v)) => do
    let q ← compExtractQuotGenProg (newCp, u)
    let h_q ← evalHashGenProg (newHp, newMetaBase + 225, newMetaBase + 63, q)
    let c ← compFeistelCoordsProg (newCp, (u, h_q))
    let bq ← pure c.1
    compInsertAppendNewGenProg (((newCp, (newMetaBase, arenaBase)), (bq.1, c.2)), (u, v))

/-- Entry precondition for `streamInsertFreshGenProg`. -/
@[expose] def StreamInsertFreshPre (w : ℕ) :
    ((HashParams × CompParams) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | (((newHp, newCp), (newMetaBase, arenaBase)), (u, v)), s =>
    ∃ U V N m_cap, ∃ θ : QuotHashSeed U N, ∃ s_abs : Dictionary.State U, ∃ s_fix : Memory.State,
      ∃ hu : u < U,
        CompEpochEnv U V w N newMetaBase arenaBase m_cap s ∧
        Fits w (newMetaBase + offCompItems U w N) ∧
        newHp = mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3 ∧
        newCp = mkCompParams U V w N ∧
        ReducedKWise.Rep (newMetaBase + epochHdrWords) w (qBits U N) (hashB N)
          (totalMicroBits N) 3 θ s.mem ∧
        DictStateInv U V (ghostW w) N 0 θ s_abs s_fix ∧
        FixedCoupled newMetaBase arenaBase U V w N s_fix s ∧
        totalSlots N (compGmAt newMetaBase U w N s.mem) < N ∧
        totalSlots N (compGmAt newMetaBase U w N s.mem) + 1 ≤ m_cap ∧
        v < V ∧
        ¬(s_abs ⟨u, hu⟩).isSome

/-- Shared post-`evalHashGenProg` state invariants and append-new specification for
`streamInsertFreshGenProg_spec` and `realizesBounded_streamInsertFreshGen`. -/
private theorem streamInsertFresh_afterHash {w U V N m_cap newMetaBase arenaBase u v : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} {s_fix s₀ : Memory.State}
    (hu : u < U)
    (henv : CompEpochEnv U V w N newMetaBase arenaBase m_cap s₀)
    (hfit : Fits w (newMetaBase + offCompItems U w N))
    (hrep : ReducedKWise.Rep (newMetaBase + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ s₀.mem)
    (hinv : DictStateInv U V (ghostW w) N 0 θ s_abs s_fix)
    (hcpl : FixedCoupled newMetaBase arenaBase U V w N s_fix s₀)
    (htot_lt : totalSlots N (compGmAt newMetaBase U w N s₀.mem) < N)
    (hm_cap : totalSlots N (compGmAt newMetaBase U w N s₀.mem) + 1 ≤ m_cap)
    (hv : v < V)
    (hfresh : ¬(s_abs ⟨u, hu⟩).isSome) :
    let newHp := mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3
    let newCp := mkCompParams U V w N
    let q := keyQuotient (bucketBits N) u
    let s₁ := (Memory.spec 0).clientState s₀
      (evalHashGenProg (newHp, newMetaBase + 225, newMetaBase + 63, q))
    let d_app := (((newCp, (newMetaBase, arenaBase)),
      (feistelBucket (bucketBits N) (hValOfSeed U N θ) u, mOfSeed U N θ q)), (u, v))
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀
        (evalHashGenProg (newHp, newMetaBase + 225, newMetaBase + 63, q))) ∧
    memoryCost (evalHashGenProg (newHp, newMetaBase + 225, newMetaBase + 63, q)) s₀ ≤ 45151 ∧
    (Memory.spec 0).clientResult s₀
      (evalHashGenProg (newHp, newMetaBase + 225, newMetaBase + 63, q)) = hValOfSeed U N θ q ∧
    s₁.frontier = s₀.frontier ∧
    (∀ a, ¬(newMetaBase + 63 ≤ a ∧ a < newMetaBase + 225) → s₁.mem a = s₀.mem a) ∧
    compGmAt newMetaBase U w N s₁.mem = compGmAt newMetaBase U w N s₀.mem ∧
    ReducedKWise.Rep (newMetaBase + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ s₁.mem ∧
    CompInsertAppendNewPre w d_app s₁ ∧
    CompOpFrame newMetaBase arenaBase U V w N m_cap s₁
      ((Memory.spec 0).clientState s₁ (compInsertAppendNewGenProg d_app)) ∧
    memoryCost (compInsertAppendNewGenProg d_app) s₁ +
      98 * slotPotential N (compGmAt newMetaBase U w N
        ((Memory.spec 0).clientState s₁ (compInsertAppendNewGenProg d_app)).mem) ≤
      98 * slotPotential N (compGmAt newMetaBase U w N s₁.mem) + 200 ∧
    ∃ s_fix' : Memory.State,
      DictStateInv U V (ghostW w) N 0 θ (Function.update s_abs ⟨u, hu⟩ (some v)) s_fix' ∧
      FixedCoupled newMetaBase arenaBase U V w N s_fix'
        ((Memory.spec 0).clientState s₁ (compInsertAppendNewGenProg d_app)) := by
  intro newHp newCp q s₁ d_app
  have hmeta_fr : newMetaBase + offCompItems U w N ≤ s₀.frontier :=
    henv.meta_le_item.trans (le_trans (Nat.le_add_right _ _) henv.item_le_frontier)
  obtain ⟨_, hv_eh, hcost_eh, hres_eh, hfr_eh, hout_eh⟩ :=
    evalHashAtQuot_spec henv.pos_w henv.le_U henv.lt_pow_U hmeta_fr hfit hrep
      (keyQuotient_lt_two_pow_quotientBits henv.le_U hu)
  have henv₁ := henv.of_mem_eq hfr_eh.symm.le
  obtain ⟨hgm₁, hcpl₁⟩ := fixedCoupled_of_above_lm henv.pos_w henv.meta_le_item hcpl
    (fun a ha => hout_eh a (by wram_omega))
  have hrep₁ := epochHashRep_congr hrep (mem' := s₁.mem) fun a hlo _ => hout_eh a (by wram_omega)
  obtain ⟨_, _, _, hfound_iff, _, _⟩ :=
    compInsertSearchWithHashGenProg_dict_spec henv₁ hfit hinv hcpl₁ (by rw [hgm₁]; omega) ⟨u, hu⟩
  obtain ⟨hpre_app, hfr_app, hcost_app, s_fix', hinv', hcpl'⟩ :=
    compInsertMiss_dict_spec henv₁ rfl hinv hcpl₁ (hgm₁.symm ▸ htot_lt) (hgm₁.symm ▸ hm_cap)
      ⟨u, hu⟩ v hv (mt hfound_iff.mp hfresh)
  exact ⟨hv_eh, hcost_eh, hres_eh, hfr_eh, hout_eh, hgm₁, hrep₁, hpre_app, hfr_app, hcost_app,
    s_fix', hinv', hcpl'⟩

theorem streamInsertFreshGenProg_spec {w U V N m_cap newMetaBase arenaBase u v : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} {s_fix s₀ : Memory.State}
    (hu : u < U)
    (henv : CompEpochEnv U V w N newMetaBase arenaBase m_cap s₀)
    (hfit : Fits w (newMetaBase + offCompItems U w N))
    (hrep : ReducedKWise.Rep (newMetaBase + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ s₀.mem)
    (hinv : DictStateInv U V (ghostW w) N 0 θ s_abs s_fix)
    (hcpl : FixedCoupled newMetaBase arenaBase U V w N s_fix s₀)
    (htot_lt : totalSlots N (compGmAt newMetaBase U w N s₀.mem) < N)
    (hm_cap : totalSlots N (compGmAt newMetaBase U w N s₀.mem) + 1 ≤ m_cap)
    (hv : v < V)
    (hfresh : ¬(s_abs ⟨u, hu⟩).isSome) :
    let newHp := mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3
    let newCp := mkCompParams U V w N
    let d := (((newHp, newCp), (newMetaBase, arenaBase)), (u, v))
    let prog := streamInsertFreshGenProg d
    let s' := (Memory.spec 0).clientState s₀ prog
    StreamInsertFreshPre w d s₀ ∧
    ValidProg w 0 s₀ prog ∧
    memoryCost prog s₀ + 98 * slotPotential N (compGmAt newMetaBase U w N s'.mem) ≤
      98 * slotPotential N (compGmAt newMetaBase U w N s₀.mem) + 45360 ∧
    s'.frontier = s₀.frontier ∧
    ReducedKWise.Rep (newMetaBase + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ s'.mem ∧
    (∃ s_fix' : Memory.State,
      DictStateInv U V (ghostW w) N 0 θ (Function.update s_abs ⟨u, hu⟩ (some v)) s_fix' ∧
      FixedCoupled newMetaBase arenaBase U V w N s_fix' s') ∧
    (∀ a,
      ¬(newMetaBase + 63 ≤ a ∧ a < newMetaBase + 225) →
      ¬(newMetaBase + offCompLM U w N ≤ a ∧ a < newMetaBase + offCompItems U w N) →
      ¬(arenaBase ≤ a ∧ a < arenaBase + compactedItemWords U V w N m_cap) →
      s'.mem a = s₀.mem a) := by
  intro newHp newCp d prog s'
  obtain ⟨hv_eh, hcost_eh, hres_eh, hfr_eh, hout_eh, hgm₁, hrep₁, hpre_app, hfr_app, hcost_app,
      s_fix', hinv', hcpl'⟩ :=
    streamInsertFresh_afterHash hu henv hfit hrep hinv hcpl htot_lt hm_cap hv hfresh
  set s₁ := (Memory.spec 0).clientState s₀ (evalHashGenProg
    (newHp, newMetaBase + 225, newMetaBase + 63, keyQuotient (bucketBits N) u))
  have hq_ro := bind_of_readOnly (w := w) (F := 0) (clientState_compExtractQuotGenProg _ s₀)
    (clientResult_compExtractQuotGenProg U V w N u s₀) (validProg_compExtractQuotGen _ _)
  have hc_ro := bind_of_readOnly (w := w) (F := 0) (clientState_compFeistelCoordsProg _ s₁)
    (clientResult_compFeistelCoordsProg U V w N u (hValOfSeed U N θ (keyQuotient (bucketBits N) u))
      s₁) (validProg_compFeistelCoords _ _)
  have hs'_eq : s' = (Memory.spec 0).clientState s₁
      (compInsertAppendNewGenProg (((newCp, (newMetaBase, arenaBase)),
        (feistelBucket (bucketBits N) (hValOfSeed U N θ) u,
          mOfSeed U N θ (keyQuotient (bucketBits N) u))), (u, v))) := by
    dsimp only [s', prog, d, streamInsertFreshGenProg]
    rw [(hq_ro _ _).1, StateTransitionSpec.clientState_bind, hres_eh, (hc_ro _ _).1,
      pure_bind, feistelBucket, feistelBucket, mOfSeed]
  have hlm_le := offCompLM_le_offCompItems U w N
  refine ⟨⟨U, V, N, m_cap, θ, s_abs, s_fix, hu, henv, hfit, rfl, rfl, hrep, hinv, hcpl,
      htot_lt, hm_cap, hv, hfresh⟩,
    ?_, ?_, by rw [hs'_eq, hfr_app.frontier_eq, hfr_eh],
    epochHashRep_congr hrep₁ (fun a _ hhi =>
      hs'_eq.symm ▸ hfr_app.outside_eq a (by omega) (by have := henv.meta_le_item; omega)),
    ⟨s_fix', hinv', hs'_eq ▸ hcpl'⟩,
    fun a hscr hlm hit => by rw [hs'_eq, hfr_app.outside_eq a hlm hit, hout_eh a hscr]⟩
  · dsimp only [prog, d, streamInsertFreshGenProg]
    rw [(hq_ro _ _).2.2.2]
    exact validProg_bind (fun _ => hv_eh) (by
      rw [hres_eh, (hc_ro _ _).2.2.2, pure_bind, feistelBucket]
      rw [feistelBucket, mOfSeed] at hpre_app
      exact validProg_compInsertAppendNewGen hpre_app)
  · rw [hs'_eq]
    dsimp only [prog, d, streamInsertFreshGenProg]
    rw [(hq_ro _ _).2.2.1, memoryCost_compExtractQuotGenProg, memoryCost_bind', hres_eh,
      (hc_ro _ _).2.2.1, memoryCost_compFeistelCoordsProg, pure_bind]
    rw [hgm₁] at hcost_app
    dsimp only [s₁, newHp, newCp, mOfSeed, feistelBucket] at hcost_app ⊢
    omega

theorem realizesBounded_streamInsertFreshGen :
    RealizesBounded .exact streamInsertFreshGenProg
      (WordEncoding.encode (α := ((HashParams × CompParams) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      StreamInsertFreshPre (fun _ _ => 0) := by
  realize [realizesBounded_compExtractQuotGen, realizesBounded_evalHashGen,
    realizesBounded_compFeistelCoords, realizesBounded_compInsertAppendNewGen]
    cases ⟨⟨⟨newHp, newCp⟩, ⟨newMetaBase, arenaBase⟩⟩, ⟨u, v⟩⟩
  all_goals (
    obtain ⟨U, V, N, m_cap, θ, s_abs, s_fix, hu, henv, hfit, rfl, rfl, hrep, hinv, hcpl,
      htot_lt, hm_cap, hv, hfresh⟩ := h
    have hcp_fit := fits_mkCompParams (U := U) (V := V) (w := w) (N := N)
      henv.pos_w henv.le_U henv.lt_pow_U henv.le_pow_V hfit
    obtain ⟨heh_pre, _, _, hres_eh, _, _⟩ := evalHashAtQuot_spec henv.pos_w henv.le_U henv.lt_pow_U
      (henv.meta_le_item.trans (le_trans (Nat.le_add_right _ _) henv.item_le_frontier)) hfit hrep
      (keyQuotient_lt_two_pow_quotientBits henv.le_U hu)
    simp only [clientState_compExtractQuotGenProg,
      clientResult_compExtractQuotGenProg U V w N u s, hres_eh,
      clientState_compFeistelCoordsProg, clientResult_compFeistelCoordsProg U V w N u] at *
    first
    | exact hfit.of_le (by wram_omega)
    | exact ⟨hu.trans henv.lt_pow_U, hcp_fit ⟨20, by decide⟩⟩
    | exact heh_pre
    | exact fits_compFeistelCoords henv.pos_w henv.le_U henv.lt_pow_U henv.le_pow_V hfit
        (hu.trans henv.lt_pow_U) (hValOfSeed_lt U N θ _)
    | have hpre := (streamInsertFresh_afterHash hu henv hfit hrep hinv hcpl htot_lt hm_cap hv
          hfresh).2.2.2.2.2.2.2.1
      rw [feistelBucket, mOfSeed] at hpre
      rw [feistelBucket]
      exact hpre)

/-! ## Section 5: Full `n`-Item Single-Tape Streaming Loop and Relocation -/

/-- Partial dictionary formed by inserting the first `k` reconstructed items of `(s_abs, keyAt)`
into `Dictionary.empty U`. -/
private def streamPartialDict {U : ℕ} (s_abs : Dictionary.State U) (keyAt : ℕ → ℕ) :
    ℕ → Dictionary.State U
  | 0 => Dictionary.empty U
  | k + 1 =>
    let s_prev := streamPartialDict s_abs keyAt k
    if h : keyAt k < U then
      Function.update s_prev ⟨keyAt k, h⟩ (s_abs ⟨keyAt k, h⟩)
    else s_prev

private theorem streamPartialDict_apply {U n k : ℕ} {s_abs : Dictionary.State U} {keyAt : ℕ → ℕ}
    (hkey_lt : ∀ d < n, keyAt d < U) (hk : k ≤ n) (u : Fin U) :
    streamPartialDict s_abs keyAt k u =
      if ∃ d < k, keyAt d = u.val then s_abs u else none := by
  induction k with
  | zero => simp [streamPartialDict, Dictionary.empty]
  | succ k ih =>
    have hku : keyAt k < U := hkey_lt k (by omega)
    simp only [streamPartialDict, hku, ↓reduceDIte]
    by_cases heq : u = ⟨keyAt k, hku⟩
    · subst heq
      rw [Function.update_self, ite_eq_left ⟨k, Nat.lt_succ_self k, rfl⟩]
    · rw [Function.update_of_ne heq, ih (by omega)]
      have hne : keyAt k ≠ u.val := fun hv => heq (Fin.ext hv.symm)
      simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left, hne, or_false]

private theorem streamPartialDict_not_isSome {U n k : ℕ} {s_abs : Dictionary.State U}
    {keyAt : ℕ → ℕ} (hkey_lt : ∀ d < n, keyAt d < U)
    (hinj : ∀ d₁ < n, ∀ d₂ < n, keyAt d₁ = keyAt d₂ → d₁ = d₂)
    (hk : k < n) (hku : keyAt k < U) :
    ¬(streamPartialDict s_abs keyAt k ⟨keyAt k, hku⟩).isSome := by
  rw [streamPartialDict_apply hkey_lt hk.le,
    ite_eq_right fun ⟨d, hd, heq⟩ => by have := hinj d (hd.trans hk) k hk heq; omega]
  simp

private theorem streamPartialDict_succ {U k v : ℕ} {s_abs : Dictionary.State U} {keyAt : ℕ → ℕ}
    (hku : keyAt k < U) (hv_eq : s_abs ⟨keyAt k, hku⟩ = some v) :
    Function.update (streamPartialDict s_abs keyAt k) ⟨keyAt k, hku⟩ (some v) =
      streamPartialDict s_abs keyAt (k + 1) := by
  simp only [streamPartialDict, hku, ↓reduceDIte, hv_eq]

private theorem card_dom_streamPartialDict {U n k : ℕ} {s_abs : Dictionary.State U}
    {keyAt : ℕ → ℕ} (hkey_some : ∀ d < n, ∃ hu : keyAt d < U, (s_abs ⟨keyAt d, hu⟩).isSome)
    (hinj : ∀ d₁ < n, ∀ d₂ < n, keyAt d₁ = keyAt d₂ → d₁ = d₂)
    (hk : k ≤ n) :
    (Dictionary.dom (streamPartialDict s_abs keyAt k)).card = k := by
  induction k with
  | zero => exact Dictionary.card_dom_empty U
  | succ k ih =>
    obtain ⟨hku, hsome⟩ := hkey_some k (by omega)
    obtain ⟨v, hv_eq⟩ := Option.isSome_iff_exists.mp hsome
    rw [← streamPartialDict_succ hku hv_eq, Dictionary.dom_insert, Finset.card_insert_of_notMem
      (by rw [Dictionary.mem_dom_iff_isSome]
          exact streamPartialDict_not_isSome (fun d hd => (hkey_some d hd).1) hinj (by omega) hku),
      ih (by omega)]

private theorem streamPartialDict_full {U n : ℕ} {s_abs : Dictionary.State U} {keyAt : ℕ → ℕ}
    (hkey_lt : ∀ d < n, keyAt d < U)
    (hsurj : ∀ u : Fin U, (s_abs u).isSome → ∃ d < n, keyAt d = u.val) :
    streamPartialDict s_abs keyAt n = s_abs := by
  funext u
  rw [streamPartialDict_apply hkey_lt le_rfl]
  split_ifs with hex
  · rfl
  · cases hs : s_abs u <;> [rfl; exact absurd (hsurj u (by simp [hs])) hex]

/-- Single step of `streamAllItemsProg` at dense slot `k`. -/
private def streamStepProg :
    (((HashParams × CompParams) × (ℕ × ℕ)) × ((HashParams × CompParams) × (ℕ × ℕ))) × ℕ →
      Memory.Prog ℕ
  | ((oldCtx, newCtx), k) => do
    let uv ← readOldItemKeyValGenProg (oldCtx, k)
    streamInsertFreshGenProg (newCtx, uv)
    pure (k + 1)

/-- Entry precondition for `streamStepProg`. -/
private def StreamStepPre (w : ℕ) :
    (((HashParams × CompParams) × (ℕ × ℕ)) × ((HashParams × CompParams) × (ℕ × ℕ))) × ℕ →
      Memory.State → Prop
  | ((oldCtx, newCtx), k), s =>
    Fits w 1 ∧ Fits w (k + 1) ∧
    ReadOldItemKeyValPre w (oldCtx, k) s ∧
    StreamInsertFreshPre w
      (newCtx, (Memory.spec 0).clientResult s (readOldItemKeyValGenProg (oldCtx, k)))
      ((Memory.spec 0).clientState s (readOldItemKeyValGenProg (oldCtx, k)))

private theorem realizesBounded_streamStep :
    RealizesBounded .exact streamStepProg
      (WordEncoding.encode
        (α := (((HashParams × CompParams) × (ℕ × ℕ)) × ((HashParams × CompParams) × (ℕ × ℕ))) × ℕ))
      (WordEncoding.encode (α := ℕ))
      StreamStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readOldItemKeyValGen, realizesBounded_streamInsertFreshGen]
    cases ⟨⟨oldCtx, newCtx⟩, k⟩

private theorem memoryCost_streamStep_ge_one
    (x : (((HashParams × CompParams) × (ℕ × ℕ)) × ((HashParams × CompParams) × (ℕ × ℕ))) × ℕ)
    (s : Memory.State) :
    1 ≤ memoryCost (streamStepProg x) s := by
  rcases x with ⟨⟨⟨⟨oldHp, oldCp⟩, ⟨oldMetaBase, oldItemBase⟩⟩, newCtx⟩, k⟩
  dsimp only [streamStepProg, readOldItemKeyValGenProg]
  rw [memoryCost_bind', memoryCost_bind', memoryCost_readCompQuotGenProg]
  omega

/-- Stream `n` items starting from index `a` (`0` for a full epoch migration) from
`(oldMetaBase, oldItemBase)` into `(newMetaBase, arenaBase)` (`¬ReadsWidth`). -/
def streamAllItemsProg :
    ((((HashParams × CompParams) × (ℕ × ℕ)) × ((HashParams × CompParams) × (ℕ × ℕ))) × ℕ) × ℕ →
      Memory.Prog ℕ
  | ((env, a), n) => iterate streamStepProg env n a

/-- Entry precondition for `streamAllItemsProg`. -/
def StreamAllItemsPre (w : ℕ) :
    ((((HashParams × CompParams) × (ℕ × ℕ)) × ((HashParams × CompParams) × (ℕ × ℕ))) × ℕ) × ℕ →
      Memory.State → Prop
  | ((env, a), n), s =>
    iterationSafe streamStepProg StreamStepPre w env n a s

theorem realizesBounded_streamAllItems :
    RealizesBounded .exact streamAllItemsProg
      (WordEncoding.encode
        (α := ((((HashParams × CompParams) × (ℕ × ℕ)) ×
          ((HashParams × CompParams) × (ℕ × ℕ))) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      StreamAllItemsPre (fun _ _ => 0) :=
  RealizesBounded.iterate₀
    (WordEncoding.encode
      (α := ((HashParams × CompParams) × (ℕ × ℕ)) × ((HashParams × CompParams) × (ℕ × ℕ))))
    (WordEncoding.encode (α := ℕ))
    realizesBounded_streamStep memoryCost_streamStep_ge_one

/-- Single-tape zone and epoch-invariant bundle for `streamAllItemsProg_spec`. -/
structure StreamRebuildEnv (U V w N_old N_new n oldMetaBase newMetaBase arenaBase : ℕ)
    (θ_old : QuotHashSeed U N_old) (θ_new : QuotHashSeed U N_new)
    (s_abs : Dictionary.State U) (s₀ : Memory.State) : Prop where
  pos_w : 0 < w
  pos_n : 1 ≤ n
  le_old : n ≤ N_old
  old_le_U : N_old ≤ U
  le_new : n ≤ N_new
  new_le_U : N_new ≤ U
  fits_U : Fits w U
  le_pow_V : V ≤ 2 ^ w
  vals_lt : Dictionary.ValuesBounded V s_abs
  old_le_newMeta : oldMetaBase + offCompItems U w N_old ≤ newMetaBase
  new_le_arena : newMetaBase + offCompItems U w N_new ≤ arenaBase
  arena_le_fr : arenaBase + migrateArenaWords U V w N_old N_new n ≤ s₀.frontier
  fits_new_meta : Fits w (newMetaBase + offCompItems U w N_new)
  old_hash_rep : ReducedKWise.Rep (oldMetaBase + epochHdrWords) w (qBits U N_old) (hashB N_old)
    (totalMicroBits N_old) 3 θ_old s₀.mem
  old_coupled : ∃ s_fix_old : Memory.State,
    DictStateInv U V (ghostW w) N_old 0 θ_old s_abs s_fix_old ∧
    totalSlots N_old (compGmAt oldMetaBase U w N_old s₀.mem) = n ∧
    FixedCoupled oldMetaBase
      (arenaBase + (migrateArenaWords U V w N_old N_new n - compactedItemWords U V w N_old n))
      U V w N_old s_fix_old s₀
  new_hash_rep : ReducedKWise.Rep (newMetaBase + epochHdrWords) w (qBits U N_new) (hashB N_new)
    (totalMicroBits N_new) 3 θ_new s₀.mem
  new_pot_zero : slotPotential N_new (compGmAt newMetaBase U w N_new s₀.mem) = 0
  new_empty_coupled : ∃ s_fix₀ : Memory.State,
    DictStateInv U V (ghostW w) N_new 0 θ_new (Dictionary.empty U) s_fix₀ ∧
    FixedCoupled newMetaBase arenaBase U V w N_new s_fix₀ s₀

private theorem unread_old_quot_val_eq {U V w N_old n oldItemBase d : ℕ}
    {mem₀ mem : ℕ → ℕ} (hw : 0 < w) (hd : d < n)
    (habove : ∀ a, oldItemBase + wOffQ (quotientBits U N_old) (valBits V) w d ≤ a →
      a < oldItemBase + compactedItemWords U V w N_old n → mem a = mem₀ a) :
    compQuotAt oldItemBase U V w N_old n mem d = compQuotAt oldItemBase U V w N_old n mem₀ d ∧
    compValAt oldItemBase U V w N_old n mem d = compValAt oldItemBase U V w N_old n mem₀ d := by
  have hq_lt : wOffQ (quotientBits U N_old) (valBits V) w d + 1 <
      compactedItemWords U V w N_old n := wOffQ_add_one_lt_packedWords hw hd
  have hv_lt : wOffV (quotientBits U N_old) (valBits V) w d + 1 <
      compactedItemWords U V w N_old n := wOffV_add_one_lt_packedWords hw hd
  have : wOffQ (quotientBits U N_old) (valBits V) w d ≤
      wOffV (quotientBits U N_old) (valBits V) w d := Nat.le_add_right _ _
  simp only [compQuotAt, compValAt, hd, ↓reduceIte]
  exact ⟨readBitSlice_congr (habove _ (by omega) (by omega)) (habove _ (by omega) (by omega)),
    readBitSlice_congr (habove _ (by omega) (by omega)) (habove _ (by omega) (by omega))⟩

theorem streamAllItemsProg_spec {U V w N_old N_new n oldMetaBase newMetaBase arenaBase : ℕ}
    {θ_old : QuotHashSeed U N_old} {θ_new : QuotHashSeed U N_new}
    {s_abs : Dictionary.State U} {s₀ : Memory.State}
    (henv : StreamRebuildEnv U V w N_old N_new n oldMetaBase newMetaBase arenaBase
      θ_old θ_new s_abs s₀) :
    let oldItemBase :=
      arenaBase + (migrateArenaWords U V w N_old N_new n - compactedItemWords U V w N_old n)
    let oldHp := mkHashParams w (qBits U N_old) (hashB N_old) (totalMicroBits N_old) 3
    let oldCp := mkCompParams U V w N_old
    let newHp := mkHashParams w (qBits U N_new) (hashB N_new) (totalMicroBits N_new) 3
    let newCp := mkCompParams U V w N_new
    let d := (((((oldHp, oldCp), (oldMetaBase, oldItemBase)),
      ((newHp, newCp), (newMetaBase, arenaBase))), 0), n)
    let prog := streamAllItemsProg d
    let s' := (Memory.spec 0).clientState s₀ prog
    StreamAllItemsPre w d s₀ ∧
    ValidProg w 0 s₀ prog ∧
    memoryCost prog s₀ + 98 * slotPotential N_new (compGmAt newMetaBase U w N_new s'.mem) ≤
      90540 * n ∧
    s'.frontier = s₀.frontier ∧
    ReducedKWise.Rep (newMetaBase + epochHdrWords) w (qBits U N_new) (hashB N_new)
      (totalMicroBits N_new) 3 θ_new s'.mem ∧
    totalSlots N_new (compGmAt newMetaBase U w N_new s'.mem) = n ∧
    (∃ s_fix' : Memory.State,
      DictStateInv U V (ghostW w) N_new 0 θ_new s_abs s_fix' ∧
      FixedCoupled newMetaBase arenaBase U V w N_new s_fix' s') ∧
    (∀ a, a < oldMetaBase + 63 → s'.mem a = s₀.mem a) ∧
    (∀ a, newMetaBase ≤ a ∧ a < newMetaBase + 63 → s'.mem a = s₀.mem a) := by
  intro oldItemBase oldHp oldCp newHp newCp d prog s'
  have hnew_ge_old225 : oldMetaBase + 225 ≤ newMetaBase :=
    (Nat.add_le_add_left (le_offCompItems_225 U w N_old) oldMetaBase).trans henv.old_le_newMeta
  obtain ⟨s_fix_old, hinv_old, htot_old, hcpl_old⟩ := henv.old_coupled
  obtain ⟨_, hb_old⟩ := hinv_old.hbucket
  obtain ⟨hrec_val, hrec_inj, hrec_surj⟩ :=
    reconstructKeyAt_spec henv.vals_lt henv.old_le_U hinv_old hcpl_old htot_old
  set keyAt := reconstructKeyAt oldMetaBase oldItemBase U V w N_old n θ_old s₀.mem
  have hkey_some : ∀ idx < n, ∃ hu : keyAt idx < U, (s_abs ⟨keyAt idx, hu⟩).isSome :=
    fun idx hidx => let ⟨hu, hs, _⟩ := hrec_val idx hidx; ⟨hu, by rw [hs]; simp⟩
  set env := (((oldHp, oldCp), (oldMetaBase, oldItemBase)),
    ((newHp, newCp), (newMetaBase, arenaBase)))
  have hold_iw_le : compactedItemWords U V w N_old n ≤ migrateArenaWords U V w N_old N_new n :=
    (le_max_left _ _).trans (Nat.le_add_right _ 6)
  let stepPres (k a : ℕ) := a < oldMetaBase + 63 ∨
    (oldMetaBase + 225 ≤ a ∧ a < newMetaBase + 63) ∨
      arenaBase + compactedItemWords U V w N_new k ≤ a
  obtain ⟨hsafe_all, hvp_all, hc_all, hend, hfr_end, hrep_end, ⟨s_fix_end, hinv_end, hcpl_end⟩,
      hpres_end⟩ := validProg_iterate_potential (body := streamStepProg) (safe := StreamStepPre)
    (w := w) (F := 0) (d := env) (B := 90540) (fun rem k s_k => k + rem = n ∧
      s_k.frontier = s₀.frontier ∧ ReducedKWise.Rep (newMetaBase + epochHdrWords) w (qBits U N_new)
        (hashB N_new) (totalMicroBits N_new) 3 θ_new s_k.mem ∧ (∃ s_fix_k : Memory.State,
        DictStateInv U V (ghostW w) N_new 0 θ_new (streamPartialDict s_abs keyAt k) s_fix_k ∧
        FixedCoupled newMetaBase arenaBase U V w N_new s_fix_k s_k) ∧
      ∀ a, stepPres k a → s_k.mem a = s₀.mem a)
    (fun _ s => 98 * slotPotential N_new (compGmAt newMetaBase U w N_new s.mem))
    (fun rem k s_k ⟨hsum, hfr_k, hrep_new_k, ⟨s_fix_k, hinv_k, hcpl_k⟩, hpres_k⟩ => by
      have hk_lt : k < n := by omega
      have hlm_old := offCompLM_le_offCompItems U w N_old
      have hold_pres (a : ℕ) (h1 : oldMetaBase + 225 ≤ a)
          (h2 : a < oldMetaBase + offCompItems U w N_old) :=
        hpres_k a (Or.inr <| Or.inl
          ⟨h1, h2.trans_le (henv.old_le_newMeta.trans (Nat.le_add_right _ _))⟩)
      obtain ⟨_, hgm_old_k, htd_old_k, hdt_old_k⟩ := compMeta_congr (metaBase := oldMetaBase)
        (U := U) (N := N_old) henv.pos_w fun a hlo hhi => hold_pres a (by wram_omega) hhi
      obtain ⟨hq_old_k, hv_old_k⟩ := unread_old_quot_val_eq (U := U) (V := V) (N_old := N_old)
        (n := n) (oldItemBase := oldItemBase) henv.pos_w hk_lt fun a ha _ =>
          hpres_k a (Or.inr <| Or.inr
            ((Nat.add_le_add_left (newItemEnd_le_oldItemNextWord henv.pos_w hk_lt.le) _).trans
              (Nat.add_assoc _ _ _ ▸ ha)))
      have hrec_eq_k : reconstructKeyAt oldMetaBase oldItemBase U V w N_old n θ_old s_k.mem k =
          keyAt k := by simp only [keyAt, reconstructKeyAt, hgm_old_k, hdt_old_k, hq_old_k]
      obtain ⟨hku, hs_val, hv_lt_V⟩ := hrec_val k hk_lt
      obtain ⟨hro_pre, hvp_ro, hc_ro, hres_ro, hfr_ro, hout_ro⟩ := readOldItemKeyValGenProg_spec
        henv.pos_w (henv.pos_n.trans henv.le_old) henv.old_le_U henv.fits_U henv.le_pow_V
        (by wram_omega [henv.old_le_newMeta, henv.new_le_arena])
        (hfr_k.symm ▸ by wram_omega [henv.arena_le_fr]) (henv.fits_new_meta.of_le
          (henv.old_le_newMeta.trans (Nat.le_add_right _ _))) (epochHashRep_congr henv.old_hash_rep
          fun a hlo hhi => hold_pres a (by wram_omega) (by wram_omega))
        (hgm_old_k.symm ▸ hcpl_old.gm_eq ▸ hb_old.hslot)
        (hgm_old_k.symm ▸ htd_old_k.symm ▸ hdt_old_k.symm ▸ hcpl_old.tailDenseInv)
        (hgm_old_k.symm ▸ htot_old) hk_lt (hrec_eq_k.symm ▸ hku)
      rw [hrec_eq_k, hv_old_k] at hres_ro
      set s_mid := (Memory.spec 0).clientState s_k
        (readOldItemKeyValGenProg (((oldHp, oldCp), (oldMetaBase, oldItemBase)), k))
      obtain ⟨hgm_new_mid, hcpl_mid⟩ := fixedCoupled_of_above_lm henv.pos_w henv.new_le_arena hcpl_k
        fun a ha => hout_ro a (by omega)
      have htot_new_mid : totalSlots N_new (compGmAt newMetaBase U w N_new s_mid.mem) = k :=
        (congrArg (totalSlots N_new) hgm_new_mid).trans <| (congrArg (totalSlots N_new)
          hcpl_k.gm_eq).trans <| hinv_k.htot.trans
            (card_dom_streamPartialDict hkey_some hrec_inj hk_lt.le)
      obtain ⟨hsi_pre, hvp_si, hc_si, hfr_si, hrep_new_next, ⟨s_fix_next, hinv_next, hcpl_next⟩,
          hout_si⟩ := streamInsertFreshGenProg_spec (m_cap := k + 1) hku ⟨henv.pos_w,
        henv.pos_n.trans henv.le_new, henv.new_le_U, henv.fits_U, henv.le_pow_V, henv.new_le_arena,
        (hfr_ro.trans hfr_k).symm ▸ (Nat.add_le_add_left ((compactedItemWords_mono
          (Nat.succ_le_of_lt hk_lt)).trans
            ((le_max_right _ _).trans (Nat.le_add_right _ 6))) _).trans
          henv.arena_le_fr⟩ henv.fits_new_meta
        (epochHashRep_congr hrep_new_k fun a hlo _ => hout_ro a
          (not_and_of_not_right _
            (not_lt.mpr (hnew_ge_old225.trans ((Nat.le_add_right _ _).trans hlo)))))
        hinv_k hcpl_mid (htot_new_mid.symm ▸ hk_lt.trans_le henv.le_new) (by rw [htot_new_mid])
        hv_lt_V (streamPartialDict_not_isSome (fun i hi => (hkey_some i hi).1) hrec_inj hk_lt hku)
      rw [streamPartialDict_succ hku hs_val] at hinv_next
      have hs_next_eq : (Memory.spec 0).clientState s_k (streamStepProg (env, k)) =
          (Memory.spec 0).clientState s_mid (streamInsertFreshGenProg (((newHp, newCp),
            (newMetaBase, arenaBase)),
            (keyAt k, compValAt oldItemBase U V w N_old n s₀.mem k))) := by
        dsimp only [streamStepProg, env, s_mid]
        rw [StateTransitionSpec.clientState_bind, hres_ro, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientState_pure]
      have hres_step : (Memory.spec 0).clientResult s_k (streamStepProg (env, k)) = k + 1 := by
        simp only [streamStepProg, env, prog_clientResult_bind, prog_clientResult_pure]
      refine ⟨⟨fits_const_of_offCompItems henv.fits_new_meta (by decide),
          henv.fits_U.of_le (hk_lt.trans_le (henv.le_old.trans henv.old_le_U)), hro_pre,
          hres_ro.symm ▸ hsi_pre⟩,
        validProg_bind hvp_ro (hres_ro.symm ▸ validProg_bind hvp_si (validProg_pure _)),
        by
          rw [hs_next_eq]
          dsimp only [streamStepProg, env]
          rw [memoryCost_bind', hres_ro, memoryCost_bind', memoryCost_pure]
          simp only [hgm_new_mid, oldHp, oldCp, newHp, newCp, oldItemBase, s_mid] at hc_ro hc_si ⊢
          omega,
        by
          rw [hres_step]
          omega,
        hres_step.symm ▸ ⟨hs_next_eq.symm ▸ hfr_si.trans (hfr_ro.trans hfr_k),
          hs_next_eq.symm ▸ hrep_new_next, ⟨s_fix_next, hinv_next, hs_next_eq.symm ▸ hcpl_next⟩,
          fun a ha => by
            have : 225 ≤ offCompLM U w N_new ∧ offCompLM U w N_new ≤ offCompItems U w N_new ∧
                newMetaBase + offCompItems U w N_new ≤ arenaBase ∧
                compactedItemWords U V w N_new k ≤ compactedItemWords U V w N_new (k + 1) :=
              ⟨Nat.le_add_right 225 _, offCompLM_le_offCompItems U w N_new, henv.new_le_arena,
                compactedItemWords_mono (Nat.le_succ k)⟩
            rw [hs_next_eq]
            rcases ha with ha | ha | ha <;>
              rw [hout_si a (by omega) (by omega) (by omega), hout_ro a (by omega)]
            exacts [hpres_k a (Or.inl ha), hpres_k a (Or.inr <| Or.inl ha),
              hpres_k a (Or.inr <| Or.inr (by omega))]⟩⟩)
    (n := n) (a := 0) (s := s₀)
    ⟨Nat.zero_add n, rfl, henv.new_hash_rep, henv.new_empty_coupled, fun _ _ => rfl⟩
  simp only [henv.new_pot_zero, Nat.mul_zero, Nat.add_zero] at hc_all hend
  have hfull := streamPartialDict_full (fun i hi => (hkey_some i hi).1) hrec_surj
  rw [hend, hfull] at hinv_end
  exact ⟨hsafe_all, hvp_all, hc_all, hfr_end, hrep_end,
      (congrArg (totalSlots N_new) hcpl_end.gm_eq).trans
      (hinv_end.htot.trans (hfull ▸ card_dom_streamPartialDict hkey_some hrec_inj le_rfl)),
    ⟨s_fix_end, hinv_end, hcpl_end⟩, fun a ha => hpres_end a (Or.inl ha),
    fun a ha => hpres_end a (Or.inr <| Or.inl ⟨hnew_ge_old225.trans ha.1, ha.2⟩)⟩

/-- Relocate an active compacted epoch representation from `(srcMetaBase, srcItemBase)` to
`(base, base + offCompItems U w N)` after leftward block copy. -/
theorem compactedSplitRep_of_reloc {U V w N n n_init srcMetaBase srcItemBase base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} {s_src s_dst : Memory.State}
    (hw : 0 < w)
    (hhdr : RootHeaderValid U V w N n n_init srcMetaBase s_src.mem)
    (hpar : EpochParamsStored U V w N srcMetaBase s_src.mem)
    (hhash : ReducedKWise.Rep (srcMetaBase + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ s_src.mem)
    (hcard : (Dictionary.dom s_abs).card = n)
    (hvals : Dictionary.ValuesBounded V s_abs)
    (hinv_cpl : ∃ s_fix : Memory.State,
      DictStateInv U V (ghostW w) N 0 θ s_abs s_fix ∧
      FixedCoupled srcMetaBase srcItemBase U V w N s_fix s_src)
    (hmeta_eq : ∀ j < offCompItems U w N, s_dst.mem (base + j) = s_src.mem (srcMetaBase + j))
    (hitem_eq : ∀ j < compactedItemWords U V w N n,
      s_dst.mem (base + offCompItems U w N + j) = s_src.mem (srcItemBase + j)) :
    CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs s_dst ∧
    compGmAt base U w N s_dst.mem = compGmAt srcMetaBase U w N s_src.mem := by
  have hlm := offCompLM_le_offCompItems U w N
  have h225_le := le_offCompItems_225 U w N
  let mem_meta (a : ℕ) := s_dst.mem (base + (a - srcMetaBase))
  have hmeta_congr (a : ℕ) (ha : srcMetaBase ≤ a ∧ a < srcMetaBase + offCompItems U w N) :
      mem_meta a = s_src.mem a := by
    dsimp only [mem_meta]
    rw [hmeta_eq _ (by omega), Nat.add_sub_of_le ha.1]
  have hmem_add (off : ℕ) : mem_meta (srcMetaBase + off) = s_dst.mem (base + off) := by
    simp only [mem_meta, Nat.add_sub_cancel_left]
  obtain ⟨htab_mid, hseed_mid⟩ := epochHashRep_congr hhash (mem' := mem_meta)
    fun a hlo hhi => hmeta_congr a ⟨(Nat.le_add_right _ _).trans hlo, by omega⟩
  obtain ⟨hlm_mid, hgm_mid, htd_mid, hdt_mid⟩ := compMeta_congr (metaBase := srcMetaBase)
    (U := U) (N := N) hw fun a hlo hhi => hmeta_congr a ⟨(Nat.le_add_right _ _).trans hlo, hhi⟩
  have hread_shift (off bw idx : ℕ) :
      readPacked (base + off) bw w s_dst.mem idx =
        readPacked (srcMetaBase + off) bw w mem_meta idx := by
    simp only [readPacked, readBitSlice, Nat.add_assoc, hmem_add]
  have hgm_eq : compGmAt base U w N s_dst.mem = compGmAt srcMetaBase U w N s_src.mem :=
    (funext fun _ => by simp only [compGmAt, hread_shift]).trans hgm_mid
  obtain ⟨hq_eq, hv_eq⟩ := compItemViews_eq_of_copy hw hitem_eq
  obtain ⟨s_fix, hinv, hcpl⟩ := hinv_cpl
  have htot_src : totalSlots N (compGmAt srcMetaBase U w N s_src.mem) = n :=
    (congrArg (totalSlots N) hcpl.gm_eq).trans (hinv.htot.trans hcard)
  exact ⟨⟨⟨hhdr.fits_U, hhdr.pos_U, hhdr.pos_V,
      by simpa using (hmeta_eq 0 (by omega)).trans (by simpa using hhdr.hdr_U),
      (hmeta_eq 1 (by omega)).trans hhdr.hdr_V, (hmeta_eq 2 (by omega)).trans hhdr.hdr_w,
      (hmeta_eq 3 (by omega)).trans hhdr.hdr_keyBits,
      (hmeta_eq 4 (by omega)).trans hhdr.hdr_valBits,
      (hmeta_eq 5 (by omega)).trans hhdr.hdr_N, (hmeta_eq 6 (by omega)).trans hhdr.hdr_n,
      (hmeta_eq 7 (by omega)).trans hhdr.hdr_n_init⟩,
    ⟨fun i => by simpa only [← Nat.add_assoc] using (hmeta_eq (offHashParams + i.val)
        (by have := i.isLt; wram_omega)).trans (by simpa only [Nat.add_assoc] using hpar.hp_eq i),
     fun i => by simpa only [← Nat.add_assoc] using (hmeta_eq (offCompParams + i.val)
        (by have := i.isLt; wram_omega)).trans (by simpa only [Nat.add_assoc] using hpar.cp_eq i)⟩,
    ⟨⟨fun wIdx h => by
        simpa only [ReducedKWise.tabBase, Nat.add_assoc, hmem_add] using htab_mid.1 wIdx h,
      fun idx h => by
        simpa only [ReducedKWise.tabBase, Nat.add_assoc, hmem_add] using htab_mid.2 idx h⟩,
     ⟨by simpa only [Nat.add_assoc, hmem_add] using hseed_mid.1,
      fun j m => by simpa only [Nat.add_assoc, hmem_add] using hseed_mid.2 j m⟩⟩,
    hcard, hvals, s_fix, hinv, (congrArg (totalSlots N) hgm_eq).trans htot_src,
    hcpl.of_views_eq htot_src ((funext fun _ => by simp only [compLmAt, hread_shift]).trans hlm_mid)
      hgm_eq ((funext fun _ => by simp only [compTDAt, hread_shift]).trans htd_mid)
      ((funext fun _ => by simp only [compDTAt, hread_shift]).trans hdt_mid) hq_eq hv_eq⟩, hgm_eq⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
