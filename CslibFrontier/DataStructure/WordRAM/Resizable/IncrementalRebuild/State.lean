/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CircularWindow
public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.PhysSwap
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Shared Paged Pair Arena State, Address Translation, and Invariants

Combinatorial state (`PageJob`, `PagePairState`), virtual-to-physical translation (`totalPages`,
`virtLen`, `totalItems`, `effPage`, `ringSlot`, `tailPhys`, `toPhysWith`, `toPhys`, `virtAt`),
structural bijection invariant (`Valid`), and hysteresis/potential invariants (`JobValid`, `dev`,
`phi`, `remTicks`, `ActiveSideBound`, `DriftInv`, `WellBalanced`, `jobPot`).
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable

open Cslib.DataStructure

/-- Background page-promotion / page-demotion cursor state for `PagePairState`. -/
inductive PageJob : Type where
  /-- No page transition in flight. -/
  | idle
  /-- Promoting `B` tail entries `0 .. B - 1` of `side` into physical page `Q` (`cur ≤ B`). -/
  | promote (side : Bool) (cur : ℕ)
  /-- Swapping physical page `pageOf side (q_side - 1)` with `Q - 1` (`cur ≤ B`). -/
  | demoteSwap (side : Bool) (cur : ℕ)
  /-- Staging `B` tail entries for physical page `Q - 1` before decrementing `Q` (`cur ≤ B`). -/
  | demoteBuild (side : Bool) (cur : ℕ)
  deriving DecidableEq, Repr

/-- Pure metadata state of the shared two-array paged arena with exact payload-slot packing
(`totalItems = virtLen false + virtLen true`, circular `4 * B` tail rings, `8 * B` residues). -/
structure PagePairState where
  /-- Page size `B` (`32 ≤ B` under `WellBalanced`). -/
  pageSize : ℕ
  /-- Virtual full-page count `q_side` for `side ∈ {false, true}`. -/
  fullPages : Bool → ℕ
  /-- Tail item count `r_side < 4 * B`. -/
  tailCount : Bool → ℕ
  /-- Circular ring head `< 4 * B` for `side`'s tail directory. -/
  tailHead : Bool → ℕ
  /-- Physical page index `P < totalPages` assigned to `(side, vp)`. -/
  pageOf : Bool → ℕ → ℕ
  /-- Inverse side of physical page `P < totalPages`. -/
  ownerSide : ℕ → Bool
  /-- Inverse virtual page index of physical page `P < totalPages`. -/
  ownerVp : ℕ → ℕ
  /-- Residue `p % (8 * B)` of tail ring slot `k < 4 * B` of `side`. -/
  tailRes : Bool → ℕ → ℕ
  /-- Inverse side of physical tail residue `res = p % (8 * B) < 8 * B`. -/
  tailOwnerSide : ℕ → Bool
  /-- Inverse ring slot `< 4 * B` of physical tail residue `res = p % (8 * B) < 8 * B`. -/
  tailOwnerRing : ℕ → ℕ
  /-- Active incremental page promotion/demotion job. -/
  job : PageJob

namespace PagePairState

/-- Total committed physical pages `Q = fullPages false + fullPages true`. -/
@[expose] def totalPages (st : PagePairState) : ℕ :=
  st.fullPages false + st.fullPages true

/-- Virtual length `n_side = fullPages side * pageSize + tailCount side` of array `side`. -/
@[expose] def virtLen (st : PagePairState) (side : Bool) : ℕ :=
  st.fullPages side * st.pageSize + st.tailCount side

/-- Total physical slot count `n_t = virtLen false + virtLen true`. -/
@[expose] def totalItems (st : PagePairState) : ℕ :=
  st.virtLen false + st.virtLen true

/-- Total physical items equals `totalPages * pageSize + tailCount false + tailCount true`. -/
theorem totalItems_eq (st : PagePairState) :
    st.totalItems = st.totalPages * st.pageSize + st.tailCount false + st.tailCount true := by
  grind [totalItems, virtLen, totalPages]

/-- Effective physical page for `(P, u)` accounting for an in-flight `demoteSwap` on
`0 .. cur - 1`. -/
@[expose] def effPage (st : PagePairState) (P u : ℕ) : ℕ :=
  match st.job with
  | .demoteSwap s cur =>
    if u < cur ∧ 0 < st.fullPages s then
      let P_dem := st.pageOf s (st.fullPages s - 1)
      let P_last := st.totalPages - 1
      if P = P_dem then P_last else if P = P_last then P_dem else P
    else P
  | _ => P

/-- Circular ring index `(tailHead side + t) % (4 * pageSize)` of tail offset `t`. -/
@[expose] def ringSlot (st : PagePairState) (side : Bool) (t : ℕ) : ℕ :=
  (st.tailHead side + t) % (4 * st.pageSize)

/-- Physical slot `p ∈ [totalPages * pageSize, totalItems)` of tail entry `(side, t)`. -/
@[expose] def tailPhys (st : PagePairState) (side : Bool) (t : ℕ) : ℕ :=
  denseOfCirc (8 * st.pageSize) (st.totalPages * st.pageSize)
    (st.tailRes side (st.ringSlot side t))

/-- Virtual-to-physical slot translation parameterized by a per-offset physical page map `eff`. -/
@[expose] def toPhysWith (st : PagePairState) (eff : ℕ → ℕ → ℕ) (side : Bool) (idx : ℕ) : ℕ :=
  let fullLim := st.fullPages side * st.pageSize
  if idx < fullLim then
    eff (st.pageOf side (idx / st.pageSize)) (idx % st.pageSize) * st.pageSize + idx % st.pageSize
  else
    st.tailPhys side (idx - fullLim)

/-- Translation from virtual `(side, idx)` (`idx < virtLen side`) to physical `p < totalItems`. -/
@[expose] def toPhys (st : PagePairState) (side : Bool) (idx : ℕ) : ℕ :=
  st.toPhysWith st.effPage side idx

/-- Logical read at virtual coordinate `(side, idx)` from any physical slot array `arr : ℕ → α`. -/
@[expose] def virtAt {α : Type*} (st : PagePairState) (arr : ℕ → α) (side : Bool) (idx : ℕ) : α :=
  arr (st.toPhys side idx)

/-- Structural bijection invariant certifying that `toPhys` maps `(false, [0, virtLen false)) ⊔
(true, [0, virtLen true))` **bijectively** onto `[0, totalItems)`. -/
structure Valid (st : PagePairState) : Prop where
  /-- Positive page size `0 < st.pageSize`. -/
  pageSize_pos : 0 < st.pageSize
  /-- Each side holds strictly fewer than `4 * st.pageSize` tail items. -/
  tailCount_lt : ∀ side, st.tailCount side < 4 * st.pageSize
  /-- Circular ring head index for each side lies strictly below `4 * st.pageSize`. -/
  tailHead_lt : ∀ side, st.tailHead side < 4 * st.pageSize
  /-- Every committed virtual page `(side, vp)` maps strictly below `st.totalPages`. -/
  page_lt : ∀ side vp, vp < st.fullPages side → st.pageOf side vp < st.totalPages
  /-- `(ownerSide, ownerVp)` is a left inverse to `pageOf` on committed virtual pages. -/
  owner_pageOf : ∀ side vp, vp < st.fullPages side →
    st.ownerSide (st.pageOf side vp) = side ∧ st.ownerVp (st.pageOf side vp) = vp
  /-- `(ownerSide, ownerVp)` inverts `pageOf` on every physical page `P < st.totalPages`. -/
  pageOf_owner : ∀ P, P < st.totalPages →
    st.ownerVp P < st.fullPages (st.ownerSide P) ∧ st.pageOf (st.ownerSide P) (st.ownerVp P) = P
  /-- Every active tail entry stores a residue strictly below `8 * st.pageSize`. -/
  tailRes_lt : ∀ side t, t < st.tailCount side →
    st.tailRes side (st.ringSlot side t) < 8 * st.pageSize
  /-- Every active tail entry maps via `tailPhys` strictly below `st.totalItems`. -/
  tail_lt : ∀ side t, t < st.tailCount side → st.tailPhys side t < st.totalItems
  /-- `(tailOwnerSide, tailOwnerRing)` is a left inverse to `tailRes` on active tail slots. -/
  owner_tail : ∀ side t, t < st.tailCount side →
    let res := st.tailRes side (st.ringSlot side t)
    st.tailOwnerSide res = side ∧ st.tailOwnerRing res = st.ringSlot side t
  /-- Every physical tail slot `p ∈ [totalPages * pageSize, totalItems)` is inverted via
  `(tailOwnerSide, tailOwnerRing)` and `circOffset` to an active tail entry with `tailPhys = p`. -/
  tail_owner : ∀ p, st.totalPages * st.pageSize ≤ p → p < st.totalItems →
    let res := p % (8 * st.pageSize)
    let side := st.tailOwnerSide res
    let k := st.tailOwnerRing res
    let t := circOffset (4 * st.pageSize) (st.tailHead side) k
    k < 4 * st.pageSize ∧ t < st.tailCount side ∧ st.tailPhys side t = p

/-- Every full-page virtual index maps via `eff` strictly below `st.totalPages * st.pageSize`. -/
theorem Valid.toPhysWith_fullSlot_lt {st : PagePairState} (hv : st.Valid) (eff : ℕ → ℕ → ℕ)
    (heff_lt : ∀ P < st.totalPages, ∀ off < st.pageSize, eff P off < st.totalPages)
    {s : Bool} {i : ℕ} (hi : i < st.fullPages s * st.pageSize) :
    eff (st.pageOf s (i / st.pageSize)) (i % st.pageSize) * st.pageSize +
      i % st.pageSize < st.totalPages * st.pageSize := by
  have hP := hv.page_lt s (i / st.pageSize) ((Nat.div_lt_iff_lt_mul hv.pageSize_pos).mpr hi)
  simpa only [Nat.mul_comm] using
    Nat.mul_add_lt_mul_of_lt_of_lt (heff_lt _ hP _ (Nat.mod_lt i hv.pageSize_pos))
      (Nat.mod_lt i hv.pageSize_pos)

/-- Distinct full-page coordinates map to distinct physical pages under `Valid`. -/
theorem Valid.pageOf_inj {st : PagePairState} (hv : st.Valid)
    {s₁ s₂ : Bool} {vp₁ vp₂ : ℕ} (h₁ : vp₁ < st.fullPages s₁) (h₂ : vp₂ < st.fullPages s₂)
    (heq : st.pageOf s₁ vp₁ = st.pageOf s₂ vp₂) : s₁ = s₂ ∧ vp₁ = vp₂ := by
  grind [hv.owner_pageOf s₁ vp₁ h₁, hv.owner_pageOf s₂ vp₂ h₂]

/-- Distinct tail coordinates map to distinct physical slots under `Valid`. -/
theorem Valid.tailPhys_inj {st : PagePairState} (hv : st.Valid)
    {s₁ s₂ : Bool} {t₁ t₂ : ℕ} (ht₁ : t₁ < st.tailCount s₁) (ht₂ : t₂ < st.tailCount s₂)
    (heq : st.tailPhys s₁ t₁ = st.tailPhys s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  have hmod : st.tailRes s₁ (st.ringSlot s₁ t₁) = st.tailRes s₂ (st.ringSlot s₂ t₂) :=
    (denseOfCirc_mod (hv.tailRes_lt s₁ t₁ ht₁)).symm.trans
      ((congrArg (· % (8 * st.pageSize)) heq).trans (denseOfCirc_mod (hv.tailRes_lt s₂ t₂ ht₂)))
  obtain rfl : s₁ = s₂ := by grind [hv.owner_tail s₁ t₁ ht₁, hv.owner_tail s₂ t₂ ht₂]
  exact ⟨rfl, by grind [hv.owner_tail s₁ t₁ ht₁, hv.owner_tail s₁ t₂ ht₂,
    circOffset_add_mod (base := st.tailHead s₁) (ht₁.trans (hv.tailCount_lt s₁)),
    circOffset_add_mod (base := st.tailHead s₁) (ht₂.trans (hv.tailCount_lt s₁)), ringSlot]⟩

/-- `effPage` is an involution in `P` for every intra-page offset `u`. -/
theorem effPage_involutive (st : PagePairState) (P u : ℕ) :
    st.effPage (st.effPage P u) u = P := by
  unfold effPage
  cases st.job <;> grind

private theorem Valid.effPage_lt_aux {st : PagePairState} (hv : st.Valid) {P : ℕ}
    (hP : P < st.totalPages) (u : ℕ) : st.effPage P u < st.totalPages := by
  unfold effPage
  cases st.job with
  | demoteSwap s cur =>
    dsimp only
    split_ifs <;> first | exact hv.page_lt s (st.fullPages s - 1) (by omega) | omega
  | _ => exact hP

/-- Generic range bound `toPhysWith eff side idx < st.totalItems`. -/
theorem Valid.toPhysWith_lt {st : PagePairState} (hv : st.Valid) (eff : ℕ → ℕ → ℕ)
    (heff_lt : ∀ P < st.totalPages, ∀ off < st.pageSize, eff P off < st.totalPages)
    {side : Bool} {idx : ℕ} (hidx : idx < st.virtLen side) :
    st.toPhysWith eff side idx < st.totalItems := by
  unfold toPhysWith
  dsimp only
  split_ifs with hlt
  · grind [hv.toPhysWith_fullSlot_lt eff heff_lt hlt, st.totalItems_eq]
  · exact hv.tail_lt side _ (by grind [virtLen])

/-- Every valid virtual coordinate `(side, idx)` maps strictly below `st.totalItems`. -/
theorem Valid.toPhys_lt {st : PagePairState} (hv : st.Valid) {side : Bool} {idx : ℕ}
    (hidx : idx < st.virtLen side) : st.toPhys side idx < st.totalItems :=
  hv.toPhysWith_lt st.effPage (fun _ hP off _ => hv.effPage_lt_aux hP off) hidx

/-- Generic cross-array injectivity of `toPhysWith` for injective per-offset page maps `eff`. -/
theorem Valid.toPhysWith_inj {st : PagePairState} (hv : st.Valid) (eff : ℕ → ℕ → ℕ)
    (heff_lt : ∀ P < st.totalPages, ∀ off < st.pageSize, eff P off < st.totalPages)
    (heff_inj : ∀ P₁ < st.totalPages, ∀ P₂ < st.totalPages, ∀ off < st.pageSize,
      eff P₁ off = eff P₂ off → P₁ = P₂)
    {side₁ side₂ : Bool} {idx₁ idx₂ : ℕ}
    (h₁ : idx₁ < st.virtLen side₁) (h₂ : idx₂ < st.virtLen side₂)
    (heq : st.toPhysWith eff side₁ idx₁ = st.toPhysWith eff side₂ idx₂) :
    side₁ = side₂ ∧ idx₁ = idx₂ := by
  have hB := hv.pageSize_pos
  unfold toPhysWith at heq
  dsimp only at heq
  split_ifs at heq with hf₁ hf₂ hf₂
  · obtain ⟨hrem, heff⟩ := Nat.eq_of_add_mul_eq
      (Nat.mod_lt idx₁ hB) (Nat.mod_lt idx₂ hB) (by simpa only [Nat.add_comm] using heq)
    have hvp₁ := (Nat.div_lt_iff_lt_mul hB).mpr hf₁
    have hvp₂ := (Nat.div_lt_iff_lt_mul hB).mpr hf₂
    obtain ⟨rfl, _⟩ := hv.pageOf_inj hvp₁ hvp₂
      (heff_inj _ (hv.page_lt _ _ hvp₁) _ (hv.page_lt _ _ hvp₂) _
        (Nat.mod_lt idx₂ hB) (hrem ▸ heff))
    exact ⟨rfl, by grind [Nat.div_add_mod idx₁ st.pageSize, Nat.div_add_mod idx₂ st.pageSize]⟩
  · grind [hv.toPhysWith_fullSlot_lt eff heff_lt hf₁,
      denseOfCirc_ge (8 * st.pageSize) (st.totalPages * st.pageSize)
        (st.tailRes side₂ (st.ringSlot side₂ (idx₂ - st.fullPages side₂ * st.pageSize))), tailPhys]
  · grind [hv.toPhysWith_fullSlot_lt eff heff_lt hf₂,
      denseOfCirc_ge (8 * st.pageSize) (st.totalPages * st.pageSize)
        (st.tailRes side₁ (st.ringSlot side₁ (idx₁ - st.fullPages side₁ * st.pageSize))), tailPhys]
  · obtain ⟨rfl, _⟩ := hv.tailPhys_inj (by grind [virtLen]) (by grind [virtLen]) heq
    exact ⟨rfl, by omega⟩

/-- **Injectivity of `toPhys` across both virtual arrays (`Valid.toPhys_inj`).** -/
theorem Valid.toPhys_inj {st : PagePairState} (hv : st.Valid)
    {side₁ side₂ : Bool} {idx₁ idx₂ : ℕ}
    (h₁ : idx₁ < st.virtLen side₁) (h₂ : idx₂ < st.virtLen side₂)
    (heq : st.toPhys side₁ idx₁ = st.toPhys side₂ idx₂) : side₁ = side₂ ∧ idx₁ = idx₂ :=
  hv.toPhysWith_inj st.effPage (fun _ hP off _ => hv.effPage_lt_aux hP off)
    (fun _ _ _ _ off _ h => by
      simpa only [effPage_involutive] using congrArg (fun P => st.effPage P off) h)
    h₁ h₂ heq

/-- Swapping `P₁ * B + cur` and `P₂ * B + cur` (`P₁, P₂ < Q`, `cur < B`) preserves logical reads
under `toPhysWith` when `eff₀` is the identity at `cur`, `eff₁` swaps `P₁ ↔ P₂` at `cur`, and
`eff₁ = eff₀` elsewhere. -/
theorem pageSwapSlot_virtAt (st : PagePairState)
    {P₁ P₂ cur : ℕ} (eff₀ eff₁ : ℕ → ℕ → ℕ)
    (hP₁ : P₁ < st.totalPages) (hP₂ : P₂ < st.totalPages) (hcur : cur < st.pageSize)
    (heff₀_cur : ∀ P, eff₀ P cur = P)
    (heff₁_cur : ∀ P, eff₁ P cur = if P = P₁ then P₂ else if P = P₂ then P₁ else P)
    (heff_ne : ∀ P off, off ≠ cur → eff₁ P off = eff₀ P off) :
    let sw : PhysSwap := ⟨P₁ * st.pageSize + cur, P₂ * st.pageSize + cur⟩
    (sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    ∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ),
      sw.apply arr (st.toPhysWith eff₁ side idx) = arr (st.toPhysWith eff₀ side idx) := by
  intro sw
  have hlt {P} (hP : P < st.totalPages) : P * st.pageSize + cur < st.totalPages * st.pageSize := by
    simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt hP hcur
  refine ⟨⟨by grind [hlt hP₁, st.totalItems_eq], by grind [hlt hP₂, st.totalItems_eq]⟩,
    fun arr side idx => ?_⟩
  unfold toPhysWith
  dsimp only
  split_ifs
  · exact PhysSwap.apply_effBlock_slot eff₀ eff₁ arr (Nat.mod_lt idx (Nat.zero_lt_of_lt hcur)) hcur
      (heff₀_cur _) (heff₁_cur _) (heff_ne _ _)
  · have := denseOfCirc_ge (8 * st.pageSize) (st.totalPages * st.pageSize)
      (st.tailRes side (st.ringSlot side (idx - st.fullPages side * st.pageSize)))
    exact PhysSwap.apply_of_ne sw arr (by grind [hlt hP₁, tailPhys]) (by grind [hlt hP₂, tailPhys])

/-- Active-job structural invariant for `promote`, `demoteSwap`, and `demoteBuild`. -/
@[expose] def JobValid (st : PagePairState) : Prop :=
  match st.job with
  | .idle => True
  | .promote s cur =>
    cur ≤ st.pageSize ∧ st.pageSize < st.tailCount s ∧
      ∀ u < cur, st.tailPhys s u = st.totalPages * st.pageSize + u
  | .demoteSwap s cur =>
    cur ≤ st.pageSize ∧ 0 < st.fullPages s ∧ st.pageOf s (st.fullPages s - 1) < st.totalPages - 1
  | .demoteBuild s cur =>
    cur ≤ st.pageSize ∧ 0 < st.fullPages s ∧
      st.pageOf s (st.fullPages s - 1) = st.totalPages - 1 ∧
      st.tailCount s < 3 * st.pageSize ∧
      st.tailCount false + st.tailCount true ≤ 7 * st.pageSize ∧
      ∀ u < cur,
        let k := (st.tailHead s + 3 * st.pageSize + u) % (4 * st.pageSize)
        let res := ((st.totalPages - 1) * st.pageSize + u) % (8 * st.pageSize)
        st.tailRes s k = res ∧ st.tailOwnerSide res = s ∧ st.tailOwnerRing res = k

/-- Tail deviation from the interior target `2 * B`. -/
@[expose] def dev (B q r : ℕ) : ℕ :=
  max (r - 2 * B) (if 0 < q then 2 * B - r else 0)

/-- Summed tail deviation across `false` and `true`. -/
@[expose] def phi (st : PagePairState) : ℕ :=
  dev st.pageSize (st.fullPages false) (st.tailCount false) +
    dev st.pageSize (st.fullPages true) (st.tailCount true)

/-- Remaining ticks (`≤ 2 * B + 2`) until `st.job` commits to `.idle`. -/
@[expose] def remTicks (st : PagePairState) : ℕ :=
  match st.job with
  | .idle => 0
  | .promote _ cur => st.pageSize + 1 - cur
  | .demoteSwap _ cur => 2 * st.pageSize + 2 - cur
  | .demoteBuild _ cur => st.pageSize + 1 - cur

/-- Drift bound on the active job's own side with slack `K_side` (`6 * B + 2` at rest). -/
@[expose] def ActiveSideBound (st : PagePairState) (K_side : ℕ) : Prop :=
  match st.job with
  | .idle => True
  | .promote s _ => 16 * (3 * st.pageSize - st.tailCount s) + st.remTicks ≤ K_side
  | .demoteSwap s _ | .demoteBuild s _ =>
    16 * (st.tailCount s - st.pageSize) + st.remTicks ≤ K_side

/-- Parametrized rebalance and hysteresis invariant with at most `slack ≤ 16` pending ticks. -/
structure DriftInv (st : PagePairState) (slack : ℕ) : Prop where
  /-- Underlying structural bijection invariant (`toPhys` is a bijection onto `[0, totalItems)`). -/
  valid : st.Valid
  /-- Minimum page size `32 ≤ st.pageSize`. -/
  pageSize_ge : 32 ≤ st.pageSize
  /-- Structural invariant for the currently active `PageJob`. -/
  jobValid : st.JobValid
  /-- Pending tick slack `slack ≤ 16`. -/
  slack_le : slack ≤ 16
  /-- Global tail-deviation potential bound (`16 * phi ≤ 24 * B - 8` idle,
  `16 * phi + remTicks ≤ 28 * B + slack` active). -/
  pot_bound : if st.job = .idle then 16 * st.phi ≤ 24 * st.pageSize - 8
    else 16 * st.phi + st.remTicks ≤ 28 * st.pageSize + slack
  /-- Active-side tail-drift bound `ActiveSideBound (6 * B + 2 + slack)`. -/
  side_bound : st.ActiveSideBound (6 * st.pageSize + 2 + slack)

/-- **Hysteresis & Deamortization Invariant (`WellBalanced`).** Zero-slack specialization
`st.DriftInv 0` preserved by `stepAppend` (`≤ 16` swaps) and `stepPopBack` (`≤ 17` swaps). -/
abbrev WellBalanced (st : PagePairState) : Prop :=
  st.DriftInv 0

/-- Per-side tail-count bound `4 * st.tailCount side ≤ 15 * st.pageSize` under `WellBalanced`. -/
theorem WellBalanced.tailCount_le {st : PagePairState} (hw : st.WellBalanced) (side : Bool) :
    4 * st.tailCount side ≤ 15 * st.pageSize := by
  cases side <;> grind [hw.pot_bound, hw.pageSize_ge, phi, dev]

/-- Any side with positive virtual length has a nonempty tail under `WellBalanced`. -/
theorem WellBalanced.tailCount_pos_of_virtLen {st : PagePairState} (hw : st.WellBalanced)
    {side : Bool} (hv : 0 < st.virtLen side) : 0 < st.tailCount side := by
  cases side <;> grind [hw.pot_bound, hw.pageSize_ge, phi, dev, virtLen]

/-- Background-job potential `16 * st.phi + (if st.job = .idle then 2 * B + 2 else st.remTicks)`. -/
@[expose] def jobPot (st : PagePairState) : ℕ :=
  16 * st.phi + if st.job = .idle then 2 * st.pageSize + 2 else st.remTicks

end PagePairState

end Cslib.DataStructure.WordRAM.Resizable
