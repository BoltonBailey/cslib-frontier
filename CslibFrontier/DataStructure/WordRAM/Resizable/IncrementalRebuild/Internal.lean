/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.State

/-!
# Internal Invariant and Frame-Preservation Scaffolding for `PagePairState`

Private Layer-A scaffolding shared by `IncrementalRebuild.Tick`, `IncrementalRebuild.Ops`, and
`IncrementalRebuild.Progress`. Never re-exported publicly by `IncrementalRebuild`.
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable.PagePairState

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable

/-- Scoped `grind` bridge for nested 2D `Function.update` evaluation. -/
@[scoped grind =] theorem update2_apply_eq {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β → γ) (a x : α) (b y : β) (v : γ) :
    Function.update f a (Function.update (f a) b v) x y =
      if x = a ∧ y = b then v else f x y := by
  by_cases hx : x = a
  · subst hx
    rw [Function.update_self]
    grind
  · rw [Function.update_of_ne hx]
    grind

/-- Transposing distinct values `v₁ ≠ v₂` in nested 2D `f` and its inverse pair `(g₁, g₂)`. -/
theorem swap2_inv {ι₁ ι₂ α : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq α]
    {f : ι₁ → ι₂ → α} {g₁ : α → ι₁} {g₂ : α → ι₂}
    {a₁ a₂ : ι₁} {b₁ b₂ : ι₂} {v₁ v₂ : α} (hne_v : v₁ ≠ v₂) {i : ι₁} {j : ι₂}
    (hinv : g₁ (f i j) = i ∧ g₂ (f i j) = j)
    (hf₁ : f i j = v₁ ↔ i = a₁ ∧ j = b₁) (hf₂ : f i j = v₂ ↔ i = a₂ ∧ j = b₂) :
    let f₁ := Function.update f a₁ (Function.update (f a₁) b₁ v₂)
    let f₂ := Function.update f₁ a₂ (Function.update (f₁ a₂) b₂ v₁)
    Function.update (Function.update g₁ v₁ a₂) v₂ a₁ (f₂ i j) = i ∧
      Function.update (Function.update g₂ v₁ b₂) v₂ b₁ (f₂ i j) = j := by
  grind

/-- Modular offsets `< M` are determined by `(head + t) % M`. -/
theorem ringSlot_inj_of_lt {M head t₁ t₂ : ℕ} (ht₁ : t₁ < M) (ht₂ : t₂ < M)
    (heq : (head + t₁) % M = (head + t₂) % M) : t₁ = t₂ := by
  grind [circOffset_add_mod (base := head) ht₁, circOffset_add_mod (base := head) ht₂]

/-- Shifting `tailHead s` by `d` modulo `4 * B` adds `d` inside `ringSlot s`. -/
theorem ringSlot_of_shift_head {st st' : PagePairState} {s : Bool} {d : ℕ}
    (hps : st'.pageSize = st.pageSize)
    (hth : st'.tailHead = Function.update st.tailHead s ((st.tailHead s + d) % (4 * st.pageSize)))
    (side : Bool) (t : ℕ) :
    st'.ringSlot side t =
      if side = s then (st.tailHead s + (d + t)) % (4 * st.pageSize) else st.ringSlot side t := by
  unfold ringSlot
  rw [hps, hth]
  by_cases hs : side = s
  · subst hs
    rw [ite_eq_left rfl, Function.update_self, Nat.mod_add_mod, Nat.add_assoc]
  · rw [ite_eq_right hs, Function.update_of_ne hs]

/-- Shifting `tailHead s` modulo `4 * B` keeps every `tailHead u < 4 * B`. -/
theorem Valid.tailHead_shift_lt {st st' : PagePairState} (hv : st.Valid) {s : Bool} {d : ℕ}
    (hps : st'.pageSize = st.pageSize)
    (hth : st'.tailHead = Function.update st.tailHead s ((st.tailHead s + d) % (4 * st.pageSize)))
    (u : Bool) : st'.tailHead u < 4 * st'.pageSize := by
  rw [hps, hth]
  grind [hv.tailHead_lt u,
    Nat.mod_lt (st.tailHead s + d) (Nat.mul_pos (by decide : 0 < 4) hv.pageSize_pos)]

/-- Total live items lie inside the length-`8 * B` tail window `[Q * B, Q * B + 8 * B)`. -/
theorem Valid.totalItems_lt_tailWindow {st : PagePairState} (hv : st.Valid) :
    st.totalItems < st.totalPages * st.pageSize + 8 * st.pageSize := by
  grind [st.totalItems_eq, hv.tailCount_lt false, hv.tailCount_lt true]

/-- Every full-page virtual index maps under `toPhys` strictly below `st.totalPages * B`. -/
theorem Valid.fullSlot_lt {st : PagePairState} (hv : st.Valid) {s : Bool} {i : ℕ}
    (hi : i < st.fullPages s * st.pageSize) :
    st.effPage (st.pageOf s (i / st.pageSize)) (i % st.pageSize) * st.pageSize +
      i % st.pageSize < st.totalPages * st.pageSize :=
  hv.toPhysWith_fullSlot_lt st.effPage (fun P hP _ _ => by
    unfold effPage
    cases st.job with
    | demoteSwap sd _ =>
      dsimp only
      split_ifs <;> first | exact hv.page_lt sd _ (by omega) | omega
    | _ => exact hP) hi

/-- Active tail slot `tailPhys s t` has residue `tailRes s (ringSlot s t)` modulo `8 * B`. -/
theorem Valid.tailPhys_mod {st : PagePairState} (hv : st.Valid)
    {s : Bool} {t : ℕ} (ht : t < st.tailCount s) :
    st.tailPhys s t % (8 * st.pageSize) = st.tailRes s (st.ringSlot s t) :=
  denseOfCirc_mod (hv.tailRes_lt s t ht)

/-- Recover `st.tailPhys s t = p` from residue agreement on `[Q * B, Q * B + 8 * B)`. -/
theorem tailPhys_eq_of_mod {st : PagePairState} {s : Bool} {t p : ℕ}
    (hres : st.tailRes s (st.ringSlot s t) = p % (8 * st.pageSize))
    (hlo : st.totalPages * st.pageSize ≤ p)
    (hhi : p < st.totalPages * st.pageSize + 8 * st.pageSize) : st.tailPhys s t = p :=
  (congrArg (denseOfCirc _ _) hres).trans (denseOfCirc_mod_self hlo hhi)

/-- Transfer `tailPhys` across a transition preserving `pageSize` and the stored tail residue. -/
theorem Valid.tailPhys_transfer {st st' : PagePairState} (hv : st.Valid)
    {s : Bool} {t t' : ℕ} (ht : t < st.tailCount s) (hps : st'.pageSize = st.pageSize)
    (hres : st'.tailRes s (st'.ringSlot s t') = st.tailRes s (st.ringSlot s t))
    (hlo : st'.totalPages * st.pageSize ≤ st.tailPhys s t)
    (hhi : st.tailPhys s t < st'.totalPages * st.pageSize + 8 * st.pageSize) :
    st'.tailPhys s t' = st.tailPhys s t :=
  tailPhys_eq_of_mod (by rw [hps, hres, ← hv.tailPhys_mod ht]) (hps ▸ hlo) (hps ▸ hhi)

/-- Surjectivity of `tailPhys` onto `[totalPages * pageSize, totalItems)` under `Valid`. -/
theorem Valid.tailPhys_surj {st : PagePairState} (hv : st.Valid) {p : ℕ}
    (hlo : st.totalPages * st.pageSize ≤ p) (hhi : p < st.totalItems) :
    ∃ side t, t < st.tailCount side ∧ st.tailPhys side t = p :=
  let ⟨_, ht, htp⟩ := hv.tail_owner p hlo hhi
  ⟨_, _, ht, htp⟩

/-- Recover the active tail offset `t < st.tailCount s` owning physical tail slot `p`. -/
theorem Valid.tail_of_owner {st : PagePairState} (hv : st.Valid) {p : ℕ}
    {s : Bool} {k : ℕ} (hlo : st.totalPages * st.pageSize ≤ p) (hhi : p < st.totalItems)
    (hs : s = st.tailOwnerSide (p % (8 * st.pageSize)))
    (hk : k = st.tailOwnerRing (p % (8 * st.pageSize))) :
    ∃ t < st.tailCount s, st.ringSlot s t = k ∧ st.tailPhys s t = p ∧
      st.tailRes s k = p % (8 * st.pageSize) := by
  obtain ⟨hkp, htp, htpp⟩ := hv.tail_owner p hlo hhi
  subst hs hk
  set s₀ := st.tailOwnerSide (p % (8 * st.pageSize))
  set k₀ := st.tailOwnerRing (p % (8 * st.pageSize))
  have hrs : st.ringSlot s₀ (circOffset (4 * st.pageSize) (st.tailHead s₀) k₀) = k₀ :=
    add_circOffset_mod hkp
  exact ⟨_, htp, hrs, htpp, by rw [← hrs, ← hv.tailPhys_mod htp, htpp]⟩

/-- Writing a fresh `(s, k) ↔ res` entry disjoint from live ring slots and residues preserves
`tailPhys`, `tailRes`, and the tail-directory inverse on every existing live tail entry. -/
theorem Valid.tail_dir_write {st st' : PagePairState} (hv : st.Valid) {s : Bool} {k res : ℕ}
    (hps : st'.pageSize = st.pageSize) (hfp : st'.fullPages = st.fullPages)
    (hth : st'.tailHead = st.tailHead)
    (htr : st'.tailRes = Function.update st.tailRes s (Function.update (st.tailRes s) k res))
    (htos : st'.tailOwnerSide = Function.update st.tailOwnerSide res s)
    (htor : st'.tailOwnerRing = Function.update st.tailOwnerRing res k)
    (hk_ne : ∀ t < st.tailCount s, st.ringSlot s t ≠ k)
    (hres_ne : ∀ u t, t < st.tailCount u → st.tailPhys u t % (8 * st.pageSize) ≠ res) :
    ∀ u t, t < st.tailCount u →
      st'.tailPhys u t = st.tailPhys u t ∧
      st'.tailRes u (st'.ringSlot u t) = st.tailRes u (st.ringSlot u t) ∧
      st'.tailOwnerSide (st'.tailRes u (st'.ringSlot u t)) = u ∧
      st'.tailOwnerRing (st'.tailRes u (st'.ringSlot u t)) = st'.ringSlot u t := by
  intro u t ht
  have htotP : st'.totalPages = st.totalPages := by grind [totalPages]
  have hr : st'.ringSlot u t = st.ringSlot u t := by simp only [ringSlot, hps, hth]
  have hnr : st.tailRes u (st.ringSlot u t) ≠ res := hv.tailPhys_mod ht ▸ hres_ne u t ht
  have hne : ¬(u = s ∧ st.ringSlot u t = k) := fun ⟨h1, h2⟩ => hk_ne t (h1 ▸ ht) (h1 ▸ h2)
  have hres_eq : st'.tailRes u (st'.ringSlot u t) = st.tailRes u (st.ringSlot u t) := by
    rw [htr, hr]
    grind
  refine ⟨hv.tailPhys_transfer ht hps hres_eq (htotP.symm ▸ denseOfCirc_ge _ _ _)
      (htotP.symm ▸ (hv.tail_lt u t ht).trans hv.totalItems_lt_tailWindow), hres_eq, ?_, ?_⟩
  · rw [hres_eq, htos]
    grind [hv.owner_tail u t ht]
  · rw [hres_eq, htor, hr]
    grind [hv.owner_tail u t ht]

/-- Construct `st.Valid` from page-directory and tail-directory properties plus surjectivity. -/
theorem Valid.of_tail_bij {st : PagePairState}
    (hB : 0 < st.pageSize) (htc : ∀ s, st.tailCount s < 4 * st.pageSize)
    (hth : ∀ s, st.tailHead s < 4 * st.pageSize)
    (hpl : ∀ s vp, vp < st.fullPages s → st.pageOf s vp < st.totalPages)
    (hop : ∀ s vp, vp < st.fullPages s →
      st.ownerSide (st.pageOf s vp) = s ∧ st.ownerVp (st.pageOf s vp) = vp)
    (hsp : ∀ P, P < st.totalPages → ∃ s vp, vp < st.fullPages s ∧ st.pageOf s vp = P)
    (htail : ∀ s t, t < st.tailCount s →
      st.tailRes s (st.ringSlot s t) < 8 * st.pageSize ∧ st.tailPhys s t < st.totalItems ∧
      st.tailOwnerSide (st.tailRes s (st.ringSlot s t)) = s ∧
      st.tailOwnerRing (st.tailRes s (st.ringSlot s t)) = st.ringSlot s t)
    (hst : ∀ p, st.totalPages * st.pageSize ≤ p → p < st.totalItems →
      ∃ s t, t < st.tailCount s ∧ st.tailPhys s t = p) : st.Valid := by
  refine ⟨hB, htc, hth, hpl, hop, ?_, fun s t ht => (htail s t ht).1,
    fun s t ht => (htail s t ht).2.1, fun s t ht => (htail s t ht).2.2, ?_⟩
  · intro P hP
    obtain ⟨s, vp, hvp, rfl⟩ := hsp P hP
    grind [hop s vp hvp]
  · intro p hlo hhi
    obtain ⟨s, t, ht, rfl⟩ := hst p hlo hhi
    obtain ⟨htr, _, hos, hor⟩ := htail s t ht
    have hmod : st.tailPhys s t % (8 * st.pageSize) = st.tailRes s (st.ringSlot s t) :=
      denseOfCirc_mod htr
    have hco : circOffset (4 * st.pageSize) (st.tailHead s) (st.ringSlot s t) = t :=
      circOffset_add_mod (ht.trans (htc s))
    dsimp only
    rw [hmod, hos, hor, hco]
    exact ⟨Nat.mod_lt _ (by omega), ht, rfl⟩

/-- Specialize `Valid.of_tail_bij` to transitions preserving the page directory. -/
theorem Valid.with_same_pages {st st' : PagePairState} (hv : st.Valid)
    (hps : st'.pageSize = st.pageSize) (hfp : st'.fullPages = st.fullPages)
    (hpo : st'.pageOf = st.pageOf) (hos : st'.ownerSide = st.ownerSide)
    (hov : st'.ownerVp = st.ownerVp)
    (htc : ∀ s, st'.tailCount s < 4 * st'.pageSize)
    (hth : ∀ s, st'.tailHead s < 4 * st'.pageSize)
    (htail : ∀ s t, t < st'.tailCount s →
      st'.tailRes s (st'.ringSlot s t) < 8 * st'.pageSize ∧ st'.tailPhys s t < st'.totalItems ∧
      st'.tailOwnerSide (st'.tailRes s (st'.ringSlot s t)) = s ∧
      st'.tailOwnerRing (st'.tailRes s (st'.ringSlot s t)) = st'.ringSlot s t)
    (hst : ∀ p, st'.totalPages * st'.pageSize ≤ p → p < st'.totalItems →
      ∃ s t, t < st'.tailCount s ∧ st'.tailPhys s t = p) : st'.Valid := by
  have htp : st'.totalPages = st.totalPages := by grind [totalPages]
  exact Valid.of_tail_bij (hps ▸ hv.pageSize_pos) htc hth
    (fun s vp hvp => htp.symm ▸ hpo.symm ▸ hv.page_lt s vp (hfp ▸ hvp))
    (fun s vp hvp => hos.symm ▸ hov.symm ▸ hpo.symm ▸ hv.owner_pageOf s vp (hfp ▸ hvp))
    (fun P hP => let ⟨hvp, hpe⟩ := hv.pageOf_owner P (htp ▸ hP)
      ⟨st.ownerSide P, st.ownerVp P, hfp.symm ▸ hvp, hpo.symm ▸ hpe⟩)
    htail hst

/-- Staged `demoteBuild` ring slots and residues are disjoint from live slots `< 3 * B` and
live physical tail slots in `[Q * B, Q * B + 7 * B)`. -/
theorem Valid.staged_disjoint {st : PagePairState} (hv : st.Valid)
    {s : Bool} {u : ℕ} (hq : 0 < st.fullPages s) (hu : u < st.pageSize) :
    (∀ t < 3 * st.pageSize,
      st.ringSlot s t ≠ (st.tailHead s + 3 * st.pageSize + u) % (4 * st.pageSize)) ∧
    (∀ p, st.totalPages * st.pageSize ≤ p → p < st.totalPages * st.pageSize + 7 * st.pageSize →
      p % (8 * st.pageSize) ≠ ((st.totalPages - 1) * st.pageSize + u) % (8 * st.pageSize)) := by
  have hB := hv.pageSize_pos
  have hQ_pos : 0 < st.totalPages := by cases s <;> grind [totalPages]
  have hQB : (st.totalPages - 1) * st.pageSize + st.pageSize = st.totalPages * st.pageSize :=
    (Nat.add_one_mul ..).symm.trans (congrArg (· * st.pageSize) (Nat.sub_add_cancel hQ_pos))
  refine ⟨fun t ht heq => Nat.ne_of_lt (by omega : t < 3 * st.pageSize + u)
      (ringSlot_inj_of_lt (by omega : t < 4 * st.pageSize) (by omega)
        (by simpa only [ringSlot, Nat.add_assoc] using heq)),
    fun p hplo hphi_p heq => Nat.ne_of_gt (by omega : (st.totalPages - 1) * st.pageSize + u < p)
      (mod_inj_of_range (M := 8 * st.pageSize) (L := (st.totalPages - 1) * st.pageSize)
        (by omega) (by omega) (Nat.le_add_right _ _) (by omega) heq)⟩

/-- Replacing only `st.job` preserves `Valid`. -/
theorem Valid.with_job {st : PagePairState} (hv : st.Valid) (j : PageJob) :
    ({ st with job := j } : PagePairState).Valid :=
  ⟨hv.pageSize_pos, hv.tailCount_lt, hv.tailHead_lt, hv.page_lt, hv.owner_pageOf,
    hv.pageOf_owner, hv.tailRes_lt, hv.tail_lt, hv.owner_tail, hv.tail_owner⟩

/-- Global potential bound `16 * st.phi ≤ 28 * st.pageSize + slack` from `DriftInv`. -/
theorem DriftInv.phi_le {st : PagePairState} {slack : ℕ} (hd : DriftInv st slack) :
    16 * st.phi ≤ 28 * st.pageSize + slack := by
  grind [hd.pot_bound, hd.pageSize_ge]

/-- Combined tail-count bound `4 * (tailCount false + tailCount true) ≤ 23 * B`. -/
theorem WellBalanced.tailSum_le {st : PagePairState} (hw : st.WellBalanced) :
    4 * (st.tailCount false + st.tailCount true) ≤ 23 * st.pageSize := by
  grind [hw.phi_le, phi, dev]

/-- Monotonicity of `DriftInv` in the slack parameter (`s₁ ≤ s₂ ≤ 16`). -/
theorem DriftInv.mono {st : PagePairState} {s₁ s₂ : ℕ}
    (hd : DriftInv st s₁) (hle : s₁ ≤ s₂) (hs₂ : s₂ ≤ 16) : DriftInv st s₂ where
  valid := hd.valid
  pageSize_ge := hd.pageSize_ge
  jobValid := hd.jobValid
  slack_le := hs₂
  pot_bound := by grind [hd.pot_bound]
  side_bound := by
    have ha := hd.side_bound
    unfold ActiveSideBound at ha ⊢
    cases hj : st.job <;> simp only [hj] at ha ⊢ <;> omega

/-- Shared `DriftInv` and dimension preservation for any non-idle active-job tick preserving
`pageSize`, `fullPages`, and `tailCount` while decrementing `remTicks` by `1`. -/
theorem DriftInv.step_active {st st' : PagePairState} {slack : ℕ}
    (hd : DriftInv st slack) (hv' : st'.Valid) (hjv' : st'.JobValid)
    (hps : st'.pageSize = st.pageSize) (hfp : st'.fullPages = st.fullPages)
    (htc : st'.tailCount = st.tailCount) (hne : st.job ≠ .idle) (hne' : st'.job ≠ .idle)
    (hrem : st'.remTicks + 1 = st.remTicks)
    (hside : st.ActiveSideBound (6 * st.pageSize + 2 + slack) →
      st'.ActiveSideBound (6 * st'.pageSize + 2 + (slack - 1))) :
    DriftInv st' (slack - 1) ∧
    st'.pageSize = st.pageSize ∧ st'.virtLen = st.virtLen ∧ st'.totalItems = st.totalItems := by
  have hvl : st'.virtLen = st.virtLen := by
    ext side
    grind [virtLen]
  exact ⟨⟨hv', hps ▸ hd.pageSize_ge, hjv', by grind [hd.slack_le],
      by grind [hd.pot_bound, hd.slack_le, phi], hside hd.side_bound⟩,
    hps, hvl, by simp [totalItems, hvl]⟩

/-- Balance equation relating `st'.phi` and `st.phi` when only side `s` changes dimensions. -/
theorem phi_eq_add_other {st st' : PagePairState} {s : Bool}
    (hps : st'.pageSize = st.pageSize)
    (hfp : ∀ side ≠ s, st'.fullPages side = st.fullPages side)
    (htc : ∀ side ≠ s, st'.tailCount side = st.tailCount side) :
    st'.phi + dev st.pageSize (st.fullPages s) (st.tailCount s) =
      st.phi + dev st.pageSize (st'.fullPages s) (st'.tailCount s) := by
  cases s <;> grind [phi]

/-- Bound `16 * st₁.phi ≤ 24 * st.pageSize + 49` after a page-commit tick dropping side `s`'s
deviation by at least `4 * B - 2 - 2 * slack`. -/
theorem commit_phi_le {st st₁ : PagePairState} {slack : ℕ} {s : Bool}
    (hd : DriftInv st slack) (hne : st.job ≠ .idle) (hrem : st.remTicks = 1)
    (hps : st₁.pageSize = st.pageSize)
    (hfp_o : ∀ side ≠ s, st₁.fullPages side = st.fullPages side)
    (htc_o : ∀ side ≠ s, st₁.tailCount side = st.tailCount side)
    (hdev : 16 * dev st.pageSize (st₁.fullPages s) (st₁.tailCount s) + 4 * st.pageSize ≤
      16 * dev st.pageSize (st.fullPages s) (st.tailCount s) + 2 + 2 * slack) :
    16 * st₁.phi ≤ 24 * st.pageSize + 49 := by
  grind [hd.pot_bound, hd.slack_le, phi_eq_add_other hps hfp_o htc_o]

/-- Changing one side's `tailCount` by at most `1` raises `phi` by at most `1`. -/
theorem phi_le_succ_of_tailCount_step {st st' : PagePairState} {side : Bool}
    (hps : st'.pageSize = st.pageSize) (hfp : st'.fullPages = st.fullPages)
    (htc_s : st'.tailCount side ≤ st.tailCount side + 1 ∧
      st.tailCount side ≤ st'.tailCount side + 1)
    (htc_o : ∀ s ≠ side, st'.tailCount s = st.tailCount s) : st'.phi ≤ st.phi + 1 := by
  grind [phi_eq_add_other hps (fun _ _ => congrFun hfp _) htc_o, dev]

/-- Dimension delta equations for a single-side `tailCount` change. -/
theorem virtLen_totalItems_of_tailCount_step {st st' : PagePairState} {side : Bool}
    (hps : st'.pageSize = st.pageSize) (hfp : st'.fullPages = st.fullPages)
    (htc_o : ∀ s ≠ side, st'.tailCount s = st.tailCount s) :
    (∀ s ≠ side, st'.virtLen s = st.virtLen s) ∧
    st'.virtLen side + st.tailCount side = st.virtLen side + st'.tailCount side ∧
    st'.totalItems + st.tailCount side = st.totalItems + st'.tailCount side := by
  cases side <;> grind [virtLen, totalItems]

end Cslib.DataStructure.WordRAM.Resizable.PagePairState
