/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.CircularWindow
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Params
import CslibFrontier.Tactic.StrideOmega

/-!
# Circular Tail-to-Dense Compaction Bijection, Key Reconstruction, and `CompactedRep`

This module builds the circular tail-to-dense bijection (`WindowInv`, `TailDenseInv`) over
`Cslib.DataStructure.denseOfCirc`, direct $O(1)$ owner-bucket and logical-slot recovery on dense
slots `d ∈ [0, n)` (`ownerBucketOfDense`, `logicalIdxOfDense`), and the array-coupling invariants
(`WindowCoupled`, `FixedCoupled`) for the resizable succinct dynamic dictionary of [Bender,
Farach-Colton, J. Kuszmaul and W. Kuszmaul, SOSA 2024][BenderFarachColtonKuszmaulKuszmaul2024].

## Design

1. **Circular `[b_win, b_win + n_win)` tail window (`denseOfCirc`, `WindowInv`):**
   Active full-slab slots `phys < gm 0 * slabSize N` map directly to dense index `d = phys`.
   Active tail slots `phys = N - 1 - t` (`t < gm 1`) store a circular residue `c = td t < M`
   (`M = maxTailItems N`) and resolve to `d = denseOfCirc M b_win c ∈ [b_win, b_win + n_win)`,
   with inverse `dt (d % M) = t`. Shifting `b_win` by `± 1` (`winGrowLeft`, `winShrinkLeft`) or
   resizing `n_win` by `± 1` (`winGrowRight`, `winShrinkRight`) updates only $O(1)$ entries of
   `(td, dt)` without reindexing untouched tail items.
2. **Array-level coupling (`WindowCoupled`, `FixedCoupled`):**
   `WindowCoupled` separates `metaBase` from `itemBase` so both resting in-epoch states and
   single-tape epoch migration (Zone 1 metadata + Zone 3 shared item arena) couple directly to the
   fixed-capacity `Succinct` array extractors (`gmAt`, `lmAt`, `quotAt`, `valAt`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.WindowInv`,
  `TailDenseInv`, `canonTD`, `denseOfPhys`, `physByBase`, `winGrowRight`, `winGrowLeft`,
  `winShrinkRight`, `winShrinkLeft`: circular tail-to-dense bijection and $O(1)$ window updates
  built over `Cslib.DataStructure.denseOfCirc` and `Cslib.DataStructure.circOffset`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.ownerBucketOfDense`,
  `logicalIdxOfDense`: $O(1)$ owner-bucket and logical-slot recovery on dense slots `d ∈ [0, n)`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.ghostW`, `WindowCoupled`,
  `FixedCoupled`: fixed-capacity array coupling invariants.

## Main results

* `winGrowRight_spec`, `winGrowLeft_spec`, `winShrinkRight_spec`, `winShrinkLeft_spec`,
  `physByBase_winGrowRight`, `physByBase_winGrowLeft`, `physByBase_winShrinkRight`,
  `physByBase_winShrinkLeft`: invariant preservation and slot-mapping laws for window transitions.
* `ownerBucketOfDense_lt_and_slotOf`, `denseOfPhys_slotOf_lt_and_inv`,
  `physOfDense_eq_slotOf_owner`: exact bijection between dense slots and active bucket slots.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–4][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Circular Tail-to-Dense Window Bijection (`WindowInv`) -/

/-- Circular tail-to-dense bijection invariant on `[b, b + n)` modulo `M`. -/
structure WindowInv (M b n : ℕ) (td dt : ℕ → ℕ) : Prop where
  td_lt : ∀ t < n, td t < M
  dense_lt : ∀ t < n, denseOfCirc M b (td t) < b + n
  dt_td : ∀ t < n, dt (td t) = t
  owner_valid : ∀ d, b ≤ d → d < b + n → dt (d % M) < n ∧ td (dt (d % M)) = d % M

/-- Specialization of `WindowInv` to the resting tail window `[n_slabs * slabSize N, +n_tails)`. -/
@[expose] def TailDenseInv (N n_slabs n_tails : ℕ) (td dt : ℕ → ℕ) : Prop :=
  WindowInv (maxTailItems N) (n_slabs * slabSize N) n_tails td dt

theorem windowInv_zero (M b : ℕ) (td dt : ℕ → ℕ) : WindowInv M b 0 td dt :=
  ⟨by omega, by omega, by omega, by omega⟩

/-- Canonical `td` mapping `(b + t) % M` for initial / rebuilt epochs. -/
@[expose] def canonTD (M b t : ℕ) : ℕ := if M = 0 then 0 else (b + t) % M

theorem windowInv_canon {M b n : ℕ} (hn : n ≤ M) :
    WindowInv M b n (canonTD M b) (circOffset M b) ∧
    (∀ i, canonTD M b i < max M 1) ∧ (∀ i, circOffset M b i < max M 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨by simpa [show n = 0 by omega] using windowInv_zero 0 b _ _,
      by simp [canonTD], by simp [circOffset]⟩
  · have htd (t) : canonTD M b t = (b + t) % M := ite_eq_right hM.ne'
    exact ⟨⟨fun t _ => htd t ▸ Nat.mod_lt _ hM,
      fun t ht => by grind [denseOfCirc_mod_self (M := M) (base := b) (d := b + t)],
      fun t ht => htd t ▸ circOffset_add_mod (by omega), fun d hlo hhi =>
        ⟨by grind [circOffset_mod_self hlo (show d < b + M by omega)],
          by simp [circOffset_mod_self hlo (show d < b + M by omega), htd,
            Nat.add_sub_of_le hlo]⟩⟩,
      fun i => (htd i ▸ Nat.mod_lt _ hM).trans_le (le_max_left M 1),
      fun i => (circOffset_lt hM).trans_le (le_max_left M 1)⟩

/-- Map a physical slot `phys < N` to its dense index `d < n`:
when `bucketBits N = 0`, `phys`; else `phys` on full slabs `< gm 0 * slabSize N` and
`denseOfCirc (maxTailItems N) (gm 0 * slabSize N) (td (N - 1 - phys))` on tail slots. -/
@[expose] def denseOfPhys (N : ℕ) (gm td : ℕ → ℕ) (phys : ℕ) : ℕ :=
  if bucketBits N = 0 then phys
  else if phys < gm 0 * slabSize N then phys
  else denseOfCirc (maxTailItems N) (gm 0 * slabSize N) (td (N - 1 - phys))

/-- Physical slot of dense item `d` parameterized by tail window base `b_tail`. -/
@[expose] def physByBase (N b_tail : ℕ) (dt : ℕ → ℕ) (d : ℕ) : ℕ :=
  if bucketBits N = 0 then d
  else if d < b_tail then d
  else N - 1 - dt (d % maxTailItems N)

/-- Resting specialization `physByBase N (gm 0 * slabSize N) dt`. -/
@[expose] def physOfDense (N : ℕ) (gm dt : ℕ → ℕ) (d : ℕ) : ℕ :=
  physByBase N (gm 0 * slabSize N) dt d

private theorem winGrow_core_spec {M b₀ b n d_new : ℕ} {td dt : ℕ → ℕ}
    (hw : WindowInv M b₀ n td dt) (hM : n + 1 ≤ M)
    (htd_b : ∀ i, td i < M) (hdt_b : ∀ i, dt i < M)
    (hd_new_lo : b ≤ d_new) (hd_new_hi : d_new < b + (n + 1))
    (hdense : ∀ t < n, denseOfCirc M b (td t) < b + (n + 1) ∧ td t ≠ d_new % M)
    (howner : ∀ d, b ≤ d → d < b + (n + 1) → d ≠ d_new → b₀ ≤ d ∧ d < b₀ + n) :
    let c_new := d_new % M
    let td' := Function.update td n c_new
    let dt' := Function.update dt c_new n
    WindowInv M b (n + 1) td' dt' ∧ (∀ i, td' i < M) ∧ (∀ i, dt' i < M) := by
  have := Nat.mod_lt d_new (by omega : 0 < M)
  have := denseOfCirc_mod_self hd_new_lo (by omega : d_new < b + M)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    grind [Function.update_apply, hw.td_lt, hw.dt_td, hw.owner_valid]

/-- Grow the circular window `[b, b + n)` on the right by 1 to `[b, b + (n + 1))`. -/
@[expose] def winGrowRight (M b n : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) → (ℕ → ℕ) × (ℕ → ℕ)
  | (td, dt) =>
    let c := (b + n) % M
    (Function.update td n c, Function.update dt c n)

theorem winGrowRight_spec {M b n : ℕ} {td dt : ℕ → ℕ}
    (hw : WindowInv M b n td dt) (hM : n + 1 ≤ M)
    (htd_b : ∀ i, td i < M) (hdt_b : ∀ i, dt i < M) :
    match winGrowRight M b n (td, dt) with
    | (td', dt') => WindowInv M b (n + 1) td' dt' ∧ (∀ i, td' i < M) ∧ (∀ i, dt' i < M) :=
  winGrow_core_spec hw hM htd_b hdt_b (d_new := b + n) (by omega) (by omega)
    (fun t ht => ⟨Nat.lt_succ_of_lt (hw.dense_lt t ht), fun heq => by
      grind [hw.dense_lt t ht, denseOfCirc_mod_self (M := M) (base := b) (d := b + n)]⟩)
    (fun _ _ _ _ => ⟨by omega, by omega⟩)

/-- Grow the circular window `[b + 1, b + 1 + n)` on the left by 1 to `[b, b + (n + 1))`. -/
@[expose] def winGrowLeft (M b n : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) → (ℕ → ℕ) × (ℕ → ℕ)
  | (td, dt) =>
    let c := b % M
    (Function.update td n c, Function.update dt c n)

theorem winGrowLeft_spec {M b n : ℕ} {td dt : ℕ → ℕ}
    (hw : WindowInv M (b + 1) n td dt) (hM : n + 1 ≤ M)
    (htd_b : ∀ i, td i < M) (hdt_b : ∀ i, dt i < M) :
    match winGrowLeft M b n (td, dt) with
    | (td', dt') => WindowInv M b (n + 1) td' dt' ∧ (∀ i, td' i < M) ∧ (∀ i, dt' i < M) :=
  winGrow_core_spec hw hM htd_b hdt_b (d_new := b) le_rfl (by omega)
    (fun t ht => by
      have := hw.dense_lt t ht
      grind [denseOfCirc_pred_of_lt (b := b) (hw.td_lt t ht) (by omega)])
    (fun _ _ _ _ => ⟨by omega, by omega⟩)

/-- Shrink the circular window `[b, b + (n + 1))` on the right by 1 to `[b, b + n)`. -/
@[expose] def winShrinkRight (M b n : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) → (ℕ → ℕ) × (ℕ → ℕ)
  | (td, dt) =>
    let c_rem := (b + n) % M
    let t_rem := dt c_rem
    let c_last := td n
    (Function.update td t_rem c_last, Function.update dt c_last t_rem)

private theorem winShrink_core_spec {M b b' n d_rem : ℕ} {td dt : ℕ → ℕ}
    (hw : WindowInv M b (n + 1) td dt) (hM : n + 1 ≤ M)
    (htd_b : ∀ i, td i < M) (hdt_b : ∀ i, dt i < M)
    (hrem_lo : b ≤ d_rem) (hrem_hi : d_rem < b + (n + 1))
    (hsub : ∀ d, b' ≤ d → d < b' + n → b ≤ d ∧ d < b + (n + 1) ∧ d ≠ d_rem)
    (hlt_b' : ∀ t < n + 1, td t ≠ d_rem % M → denseOfCirc M b' (td t) < b' + n) :
    let c_rem := d_rem % M
    let t_rem := dt c_rem
    let c_last := td n
    let td' := Function.update td t_rem c_last
    let dt' := Function.update dt c_last t_rem
    WindowInv M b' n td' dt' ∧ (∀ i, td' i < M) ∧ (∀ i, dt' i < M) := by
  have htd_inj : ∀ t₁ < n + 1, ∀ t₂ < n + 1, td t₁ = td t₂ → t₁ = t₂ :=
    fun t₁ h₁ t₂ h₂ h => by rw [← hw.dt_td t₁ h₁, ← hw.dt_td t₂ h₂, h]
  have hne_crem : ∀ d, b' ≤ d → d < b' + n → d % M ≠ d_rem % M := fun d hlo hhi =>
    mt (mod_inj_of_range (hsub d hlo hhi).1 ((hsub d hlo hhi).2.1.trans_le (by omega))
      hrem_lo (by omega)) (hsub d hlo hhi).2.2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> grind [Function.update_apply, hw.td_lt, hw.dt_td,
    hw.owner_valid, hw.owner_valid d_rem hrem_lo hrem_hi, hw.td_lt n (Nat.lt_succ_self n)]

theorem winShrinkRight_spec {M b n : ℕ} {td dt : ℕ → ℕ}
    (hw : WindowInv M b (n + 1) td dt) (hM : n + 1 ≤ M)
    (htd_b : ∀ i, td i < M) (hdt_b : ∀ i, dt i < M) :
    match winShrinkRight M b n (td, dt) with
    | (td', dt') => WindowInv M b n td' dt' ∧ (∀ i, td' i < M) ∧ (∀ i, dt' i < M) :=
  winShrink_core_spec hw hM htd_b hdt_b (d_rem := b + n) (by omega) (by omega)
    (fun _ _ _ => ⟨by omega, by omega, by omega⟩)
    fun t ht hne => by grind [hw.dense_lt t ht, denseOfCirc_mod (base := b) (hw.td_lt t ht)]

/-- Shrink the circular window `[b, b + (n + 1))` on the left by 1 to `[b + 1, b + 1 + n)`. -/
@[expose] def winShrinkLeft (M b n : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) → (ℕ → ℕ) × (ℕ → ℕ)
  | (td, dt) =>
    let c_rem := b % M
    let t_rem := dt c_rem
    let c_last := td n
    (Function.update td t_rem c_last, Function.update dt c_last t_rem)

theorem winShrinkLeft_spec {M b n : ℕ} {td dt : ℕ → ℕ}
    (hw : WindowInv M b (n + 1) td dt) (hM : n + 1 ≤ M)
    (htd_b : ∀ i, td i < M) (hdt_b : ∀ i, dt i < M) :
    match winShrinkLeft M b n (td, dt) with
    | (td', dt') => WindowInv M (b + 1) n td' dt' ∧ (∀ i, td' i < M) ∧ (∀ i, dt' i < M) :=
  winShrink_core_spec hw hM htd_b hdt_b (d_rem := b) le_rfl (by omega)
    (fun _ _ _ => ⟨by omega, by omega, by omega⟩)
    fun t ht hne => by grind [hw.dense_lt t ht, denseOfCirc_succ_of_ne_mod (hw.td_lt t ht) hne]

private theorem physByBase_update_dt {N : ℕ} (b b' L d₀ v : ℕ) {dt : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hd₀_lo : L ≤ d₀) (hd₀_hi : d₀ < L + maxTailItems N) :
    let dt' := Function.update dt (d₀ % maxTailItems N) v
    (¬d₀ < b' → physByBase N b' dt' d₀ = N - 1 - v) ∧
    (∀ d < L + maxTailItems N, (d < b' ↔ d < b) → (¬d < b → L ≤ d) → d ≠ d₀ →
      physByBase N b' dt' d = physByBase N b dt d) := by
  refine ⟨fun h => by simp [physByBase, hb_pos.ne', h], fun d hd hiff hL hne => ?_⟩
  simp only [physByBase, hb_pos.ne', hiff, ↓reduceIte]
  split_ifs with hlt
  · rfl
  · rw [Function.update_of_ne (mt (mod_inj_of_range (hL hlt) hd hd₀_lo hd₀_hi) hne)]

theorem physByBase_winGrowRight {N b n : ℕ} {td dt : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hM : n + 1 ≤ maxTailItems N) :
    match winGrowRight (maxTailItems N) b n (td, dt) with
    | (_, dt') =>
      physByBase N b dt' (b + n) = N - 1 - n ∧
      (∀ d < b + n, physByBase N b dt' d = physByBase N b dt d) :=
  let ⟨h0, hk⟩ := physByBase_update_dt b b b (b + n) n hb_pos (by omega) (by omega)
  ⟨h0 (by omega), fun d hd => hk d (by omega) Iff.rfl (by omega) (by omega)⟩

theorem physByBase_winGrowLeft {N b n : ℕ} {td dt : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hM : n + 1 ≤ maxTailItems N) :
    match winGrowLeft (maxTailItems N) b n (td, dt) with
    | (_, dt') =>
      physByBase N b dt' b = N - 1 - n ∧
      (∀ d < b + 1 + n, d ≠ b → physByBase N b dt' d = physByBase N (b + 1) dt d) :=
  let ⟨h0, hk⟩ := physByBase_update_dt (b + 1) b b b n hb_pos le_rfl (by omega)
  ⟨h0 (by omega), fun d hd hne => hk d (by omega) (by omega) (by omega) hne⟩

private theorem physByBase_update_dt_last {N b n : ℕ} (b' t_rem : ℕ) {td dt : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hw : WindowInv (maxTailItems N) b (n + 1) td dt)
    (hM : n + 1 ≤ maxTailItems N) :
    let d_last := denseOfCirc (maxTailItems N) b (td n)
    let dt' := Function.update dt (td n) t_rem
    b ≤ d_last ∧ d_last < b + n + 1 ∧
    (¬(d_last < b') → physByBase N b' dt' d_last = N - 1 - t_rem) ∧
    (∀ d < b + n + 1, (d < b' ↔ d < b) → d ≠ d_last →
      physByBase N b' dt' d = physByBase N b dt d) := by
  obtain ⟨h0, hk⟩ := physByBase_update_dt b b' b _ t_rem hb_pos (denseOfCirc_ge ..)
    ((hw.dense_lt n (Nat.lt_succ_self n)).trans_le (by omega))
  rw [denseOfCirc_mod (hw.td_lt n (Nat.lt_succ_self n))] at h0 hk
  exact ⟨denseOfCirc_ge .., hw.dense_lt n (Nat.lt_succ_self n), h0,
    fun d hd hiff hne => hk d (by omega) hiff (by omega) hne⟩

theorem physByBase_winShrinkRight {N b n : ℕ} {td dt : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hw : WindowInv (maxTailItems N) b (n + 1) td dt)
    (hM : n + 1 ≤ maxTailItems N) :
    match winShrinkRight (maxTailItems N) b n (td, dt) with
    | (_, dt') =>
      let d_last := denseOfCirc (maxTailItems N) b (td n)
      d_last < b + n + 1 ∧
      physByBase N b dt' d_last = physByBase N b dt (b + n) ∧
      (∀ d < b + n, d ≠ d_last → physByBase N b dt' d = physByBase N b dt d) :=
  let ⟨hge, hlt, hlast, hkeep⟩ := physByBase_update_dt_last b _ hb_pos hw hM
  ⟨hlt, (hlast (by omega)).trans (by simp [physByBase, hb_pos.ne']),
    fun d hd => hkeep d (by omega) Iff.rfl⟩

theorem physByBase_winShrinkLeft {N b n : ℕ} {td dt : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hw : WindowInv (maxTailItems N) b (n + 1) td dt)
    (hM : n + 1 ≤ maxTailItems N) :
    match winShrinkLeft (maxTailItems N) b n (td, dt) with
    | (_, dt') =>
      let d_last := denseOfCirc (maxTailItems N) b (td n)
      b ≤ d_last ∧ d_last < b + n + 1 ∧
      (b < d_last → physByBase N (b + 1) dt' d_last = N - 1 - dt (b % maxTailItems N)) ∧
      (∀ d < b + 1 + n, d ≠ b → d ≠ d_last →
        physByBase N (b + 1) dt' d = physByBase N b dt d) :=
  let ⟨hge, hlt, hlast, hkeep⟩ := physByBase_update_dt_last (b + 1) _ hb_pos hw hM
  ⟨hge, hlt, fun _ => hlast (by omega), fun d hd hneb => hkeep d (by omega) (by omega)⟩

/-! ## Section 2: Direct $O(1)$ Bucket-Owner and Logical-Slot Inversion on Dense Indices -/

/-- Recover the owning Feistel bucket `b < numBuckets N` of dense index `d < totalSlots N gm` from
`GlobalMeta` (`gm`) and `DenseToTail` (`dt`). -/
@[expose] def ownerBucketOfDense (N : ℕ) (gm dt : ℕ → ℕ) (d : ℕ) : ℕ :=
  if bucketBits N = 0 then 0
  else if d < gm 0 * slabSize N then gm (gmSlabOwnerBIdx N (d / slabSize N))
  else gm (gmTailOwnerIdx N (dt (d % maxTailItems N))) / tailCapPerBucket N

/-- Recover the logical within-bucket slot index `j < bCount N gm b` of dense index `d`. -/
@[expose] def logicalIdxOfDense (N : ℕ) (gm dt : ℕ → ℕ) (d : ℕ) : ℕ :=
  if bucketBits N = 0 then d
  else if d < gm 0 * slabSize N then
    let p := d / slabSize N
    gm (gmSlabOwnerSIdx N p) * slabSize N + (slabSize N - 1 - d % slabSize N)
  else
    let desc := gm (gmTailOwnerIdx N (dt (d % maxTailItems N)))
    let b := desc / tailCapPerBucket N
    gm (gmQIdx b) * slabSize N + desc % tailCapPerBucket N

theorem denseOfPhys_slab {N : ℕ} (gm td : ℕ → ℕ) {g : ℕ} (hg : g < gm 0 * slabSize N) :
    denseOfPhys N gm td g = g := by
  simp [denseOfPhys, hg]

theorem denseOfPhys_tail {N : ℕ} (hb : 0 < bucketBits N) {gm : ℕ → ℕ}
    (hSN : gm 0 * slabSize N + gm 1 ≤ N) (td : ℕ → ℕ) {t : ℕ} (ht : t < gm 1) :
    denseOfPhys N gm td (N - 1 - t) =
      denseOfCirc (maxTailItems N) (gm 0 * slabSize N) (td t) := by
  simp [denseOfPhys, hb.ne', show ¬N - 1 - t < gm 0 * slabSize N by omega,
    Nat.sub_sub_self (show t ≤ N - 1 by omega)]

theorem physOfDense_denseOfPhys_slab {N : ℕ} (gm td dt : ℕ → ℕ) {g : ℕ}
    (hg : g < gm 0 * slabSize N) :
    physOfDense N gm dt (denseOfPhys N gm td g) = g := by
  simp [denseOfPhys_slab gm td hg, physOfDense, physByBase, hg]

theorem physOfDense_denseOfPhys_tail {N : ℕ} {gm td dt : ℕ → ℕ}
    (htd : TailDenseInv N (gm 0) (gm 1) td dt) (hb : 0 < bucketBits N)
    (hSN : gm 0 * slabSize N + gm 1 ≤ N) {t : ℕ} (ht : t < gm 1) :
    physOfDense N gm dt (denseOfPhys N gm td (N - 1 - t)) = N - 1 - t := by
  have hge := denseOfCirc_ge (maxTailItems N) (gm 0 * slabSize N) (td t)
  simp [denseOfPhys_tail hb hSN td ht, physOfDense, physByBase, hb.ne', Nat.not_lt.mpr hge,
    denseOfCirc_mod (htd.td_lt t ht), htd.dt_td t ht]

/-- Active slot count (`= Succinct.totalSlots N gm`). -/
abbrev epochTotalSlots (N : ℕ) (gm : ℕ → ℕ) : ℕ :=
  if bucketBits N = 0 then gm 0 else gm 0 * slabSize N + gm 1

/-- Under `SlotStoreInv N gm` and `TailDenseInv N (gm 0) (gm 1) td dt`, every dense index
`d < epochTotalSlots N gm` maps via `(ownerBucketOfDense, logicalIdxOfDense)` to a valid active
bucket slot `(b, j)` with `denseOfPhys N gm td (slotOf N gm b j) = d`. -/
theorem ownerBucketOfDense_lt_and_slotOf {N : ℕ} {gm td dt : ℕ → ℕ}
    (hslot : SlotStoreInv N gm) (htd : 0 < bucketBits N → TailDenseInv N (gm 0) (gm 1) td dt)
    {d : ℕ} (hd : d < epochTotalSlots N gm) :
    let b := ownerBucketOfDense N gm dt d
    let j := logicalIdxOfDense N gm dt d
    b < numBuckets N ∧ j < bCount N gm b ∧ denseOfPhys N gm td (slotOf N gm b j) = d := by
  rcases Nat.eq_zero_or_pos (bucketBits N) with hb0 | hb_pos
  · simp only [epochTotalSlots, hb0, ↓reduceIte] at hd
    simp [ownerBucketOfDense, logicalIdxOfDense, numBuckets, bCount, denseOfPhys, slotOf, hb0, hd]
  · simp only [epochTotalSlots, hb_pos.ne', ↓reduceIte] at hd
    have hK := slabSize_pos N
    by_cases hdS : d < gm 0 * slabSize N
    · obtain ⟨hb_lt, hs_lt, hptr_eq⟩ := (hslot.multi_slab hb_pos).owner_valid (d / slabSize N)
        ((hslot.multi_slab hb_pos).nslabs_eq ▸ (Nat.div_lt_iff_lt_mul hK).mpr hdS)
      simp only [ownerBucketOfDense, logicalIdxOfDense, hb_pos.ne', hdS, ↓reduceIte]
      set s := gm (gmSlabOwnerSIdx N (d / slabSize N))
      have hj_slab : s * slabSize N + (slabSize N - 1 - d % slabSize N) <
          gm (gmQIdx (gm (gmSlabOwnerBIdx N (d / slabSize N)))) * slabSize N := by stride_omega
      refine ⟨hb_lt, by simp only [bCount, hb_pos.ne', hb_lt, ↓reduceIte]; omega,
        (congrArg _ ?_).trans (denseOfPhys_slab gm td hdS)⟩
      have hlt : slabSize N - 1 - d % slabSize N < slabSize N := by omega
      rw [slotOf, ite_eq_right hb_pos.ne', ite_eq_left hj_slab]
      simp only [Nat.mul_comm s (slabSize N), Nat.mul_add_div hK, Nat.div_eq_of_lt hlt,
        Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, hptr_eq]
      stride_omega [Nat.mul_comm (d / slabSize N) (slabSize N)]
    · obtain ⟨ht_lt, htd_eq⟩ := (htd hb_pos).owner_valid d (by omega) hd
      have htail := hslot.multi_tail hb_pos
      obtain ⟨hb_lt, hr_lt, hptr_eq⟩ := htail.owner_valid _ (htail.ntails_eq ▸ ht_lt)
      have := htail.ntails_eq.trans_le htail.ntails_le
      simp only [ownerBucketOfDense, logicalIdxOfDense, hb_pos.ne', hdS, ↓reduceIte]
      refine ⟨hb_lt, by simp only [bCount, hb_pos.ne', hb_lt, ↓reduceIte]; omega, ?_⟩
      rw [show slotOf N gm _ _ = N - 1 - dt (d % maxTailItems N) by
        simp [slotOf, gmTailPtrIdx, hb_pos.ne', Nat.mul_comm, Nat.div_add_mod, hptr_eq],
        denseOfPhys_tail hb_pos (hslot.multi_total_le hb_pos) td ht_lt, htd_eq,
        denseOfCirc_mod_self (by omega) (by omega)]

private theorem slotOf_slab_lt_or_tail_eq {N : ℕ} {gm : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hslot : SlotStoreInv N gm)
    {b j : ℕ} (hb : b < numBuckets N) (hj : j < bCount N gm b) :
    slotOf N gm b j < gm 0 * slabSize N ∨
      ∃ t < gm 1, slotOf N gm b j = N - 1 - t := by
  simp only [bCount, hb_pos.ne', hb, ↓reduceIte] at hj
  by_cases hj_slab : j < gm (gmQIdx b) * slabSize N
  · have hp_lt : slabPtrOf N gm b (j / slabSize N) < gm 0 := (hslot.multi_slab hb_pos).nslabs_eq ▸
      (hslot.multi_slab hb_pos).ptr_lt b hb _ ((Nat.div_lt_iff_lt_mul (slabSize_pos N)).mpr hj_slab)
    have := slabSize_pos N
    exact Or.inl (by simp only [slotOf, hb_pos.ne', hj_slab, ↓reduceIte]; stride_omega)
  · exact Or.inr ⟨_, (hslot.multi_tail hb_pos).ntails_eq ▸
      (hslot.multi_tail hb_pos).ptr_lt b hb (j - gm (gmQIdx b) * slabSize N) (by omega),
      by simp [slotOf, hb_pos.ne', hj_slab]⟩

theorem physOfDense_denseOfPhys_slotOf {N : ℕ} {gm td dt : ℕ → ℕ}
    (hslot : SlotStoreInv N gm) (htd : 0 < bucketBits N → TailDenseInv N (gm 0) (gm 1) td dt)
    {b j : ℕ} (hb : b < numBuckets N) (hj : j < bCount N gm b) :
    physOfDense N gm dt (denseOfPhys N gm td (slotOf N gm b j)) = slotOf N gm b j := by
  rcases Nat.eq_zero_or_pos (bucketBits N) with hb0 | hb_pos
  · simp [physOfDense, physByBase, denseOfPhys, hb0]
  · exact (slotOf_slab_lt_or_tail_eq hb_pos hslot hb hj).elim
      (physOfDense_denseOfPhys_slab gm td dt) fun ⟨_, ht, heq⟩ =>
        heq ▸ physOfDense_denseOfPhys_tail (htd hb_pos) hb_pos (hslot.multi_total_le hb_pos) ht

theorem denseOfPhys_slotOf_lt_and_inv {N : ℕ} {gm td dt : ℕ → ℕ}
    (hslot : SlotStoreInv N gm) (htd : 0 < bucketBits N → TailDenseInv N (gm 0) (gm 1) td dt)
    {b j : ℕ} (hb : b < numBuckets N) (hj : j < bCount N gm b) :
    let d := denseOfPhys N gm td (slotOf N gm b j)
    d < epochTotalSlots N gm ∧ ownerBucketOfDense N gm dt d = b ∧
      logicalIdxOfDense N gm dt d = j := by
  have hd_lt : denseOfPhys N gm td (slotOf N gm b j) < epochTotalSlots N gm := by
    rcases Nat.eq_zero_or_pos (bucketBits N) with hb0 | hb_pos
    · simpa [denseOfPhys, slotOf, epochTotalSlots, bCount,
        show b = 0 by simpa [numBuckets, hb0] using hb, hb0] using hj
    · simp only [epochTotalSlots, hb_pos.ne', ↓reduceIte]
      exact (slotOf_slab_lt_or_tail_eq hb_pos hslot hb hj).elim
        (fun hlt => (denseOfPhys_slab gm td hlt).trans_lt (by omega))
        fun ⟨t, ht, heq⟩ => by
          simpa only [heq, denseOfPhys_tail hb_pos (hslot.multi_total_le hb_pos) td ht] using
            (htd hb_pos).dense_lt t ht
  obtain ⟨hb'_lt, hj'_lt, hd_round⟩ := ownerBucketOfDense_lt_and_slotOf hslot htd hd_lt
  exact ⟨hd_lt, (slotOf_lt_and_injective hslot).2 _ hb'_lt _ hj'_lt b hb j hj <| by
    rw [← physOfDense_denseOfPhys_slotOf hslot htd hb'_lt hj'_lt, hd_round,
      physOfDense_denseOfPhys_slotOf hslot htd hb hj]⟩

theorem physOfDense_eq_slotOf_owner {N : ℕ} {gm td dt : ℕ → ℕ}
    (hslot : SlotStoreInv N gm) (htd : 0 < bucketBits N → TailDenseInv N (gm 0) (gm 1) td dt)
    {d : ℕ} (hd : d < epochTotalSlots N gm) :
    physOfDense N gm dt d =
      slotOf N gm (ownerBucketOfDense N gm dt d) (logicalIdxOfDense N gm dt d) :=
  let ⟨hb_lt, hj_lt, hd_eq⟩ := ownerBucketOfDense_lt_and_slotOf hslot htd hd
  (congrArg _ hd_eq.symm).trans (physOfDense_denseOfPhys_slotOf hslot htd hb_lt hj_lt)

/-! ## Section 3: Fixed-Capacity Array Coupling Invariants (`WindowCoupled`, `FixedCoupled`) -/

/-- Ghost word width `w + 16` used for the mathematical fixed-capacity reference state `s_fix`,
ensuring `Fits (ghostW w) (Succinct.space U V (ghostW w) N)` for all `N ≤ U ≤ 2 ^ w`. -/
@[expose] def ghostW (w : ℕ) : ℕ := w + 16

/-- Coupling invariant between a fixed-capacity state `s_fix` (at `base = 0`, `ghostW w`)
and a compacted state `s` at `(metaBase, itemBase)` over window `[b_win, b_win + n_win)`. -/
structure WindowCoupled (metaBase itemBase U V w N b_win n_win m_items : ℕ)
    (s_fix s : Memory.State) : Prop where
  gm_eq : compGmAt metaBase U w N s.mem =
    gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
  lm_eq : compLmAt metaBase U w N s.mem =
    lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
  win_inv : WindowInv (maxTailItems N) b_win n_win
    (compTDAt metaBase U w N s.mem) (compDTAt metaBase U w N s.mem)
  td_lt : ∀ i, compTDAt metaBase U w N s.mem i < max (maxTailItems N) 1
  dt_lt : ∀ i, compDTAt metaBase U w N s.mem i < max (maxTailItems N) 1
  quot_eq : ∀ d < m_items, compQuotAt itemBase U V w N m_items s.mem d =
    quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
      (physByBase N b_win (compDTAt metaBase U w N s.mem) d)
  val_eq : ∀ d < m_items, compValAt itemBase U V w N m_items s.mem d =
    valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
      (physByBase N b_win (compDTAt metaBase U w N s.mem) d)

/-- Resting window coupling (`b_win = gm 0 * slabSize N`, and `n_win = gm 1` when
`0 < bucketBits N`). -/
@[expose] def FixedCoupled (metaBase itemBase U V w N : ℕ) (s_fix s : Memory.State) : Prop :=
  let gm := compGmAt metaBase U w N s.mem
  WindowCoupled metaBase itemBase U V w N (gm 0 * slabSize N)
    (if bucketBits N = 0 then 0 else gm 1) (epochTotalSlots N gm) s_fix s

/-- Moving a compacted epoch preserves its coupling when the four metadata views and both
dense item views agree at the two locations. -/
theorem FixedCoupled.of_views_eq {srcMeta srcItem dstMeta dstItem U V w N n : ℕ}
    {s_fix s s' : Memory.State} (hcpl : FixedCoupled srcMeta srcItem U V w N s_fix s)
    (hn : epochTotalSlots N (compGmAt srcMeta U w N s.mem) = n)
    (hlm : compLmAt dstMeta U w N s'.mem = compLmAt srcMeta U w N s.mem)
    (hgm : compGmAt dstMeta U w N s'.mem = compGmAt srcMeta U w N s.mem)
    (htd : compTDAt dstMeta U w N s'.mem = compTDAt srcMeta U w N s.mem)
    (hdt : compDTAt dstMeta U w N s'.mem = compDTAt srcMeta U w N s.mem)
    (hq : compQuotAt dstItem U V w N n s'.mem = compQuotAt srcItem U V w N n s.mem)
    (hv : compValAt dstItem U V w N n s'.mem = compValAt srcItem U V w N n s.mem) :
    FixedCoupled dstMeta dstItem U V w N s_fix s' := by
  subst n
  rcases hcpl with ⟨_, _, _, _, _, _, _⟩
  exact ⟨by grind, by grind, by simpa only [hgm, htd, hdt], by simpa only [htd],
    by simpa only [hdt], by simpa only [hgm, hq, hdt], by simpa only [hgm, hv, hdt]⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
