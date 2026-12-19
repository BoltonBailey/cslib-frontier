/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix.RegionC

/-!
# Shared `kmpsStepMat` step dispatchers, register-file helpers, and ripple-carry/borrow arithmetic

Provides the internal macro-step infrastructure shared across `KMPSMatrix.MatAdd`,
`KMPSMatrix.MatMul`, and `KMPSMatrix.MatPow`:

- Fast aligned-step dispatchers (`reaches_align_move_cat`, `kmpsSingle_mat_noflip`,
  `MatCfgOk.align_step`).
- Bundled well-formed configuration predicate (`MatCfgOk`) and `KMPSState.Bounded` update helpers.
- Pointwise-to-`Function.update` and suffix-update register-file helpers.
- Single-bit ripple-carry / ripple-borrow reachability (`reaches_ripple_matEntry`, `modes 25..26`).
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Record-equality, `Bounded`-update, and aligned-step dispatchers (`modes 25..32`) -/

private theorem KMPSHead.eq_of_fields {h₁ h₂ : KMPSHead}
    (h1 : h₁.mode = h₂.mode) (h2 : h₁.inPos = h₂.inPos) (h3 : h₁.tgtIn = h₂.tgtIn)
    (h4 : h₁.catPos = h₂.catPos) (h5 : h₁.tgtCat = h₂.tgtCat) : h₁ = h₂ := by
  cases h₁
  cases h₂
  simp_all

/-- Setting `head.mode` to its current value while aligning heads matches plain head alignment. -/
theorem KMPSHead.with_mode_align_eq (h : KMPSHead) {m : ℕ} (hm : h.mode = m) :
    { h with mode := m, inPos := h.tgtIn, catPos := h.tgtCat } =
      { h with inPos := h.tgtIn, catPos := h.tgtCat } :=
  KMPSHead.eq_of_fields hm.symm rfl rfl rfl rfl

/-- Extensionality helper for `KMPSPow`. -/
theorem KMPSPow.eq_of_fields {p₁ p₂ : KMPSPow}
    (h1 : p₁.stk = p₂.stk) (h2 : p₁.stkLen = p₂.stkLen) (h3 : p₁.dst = p₂.dst)
    (h4 : p₁.regA = p₂.regA) (h5 : p₁.regB = p₂.regB) (h6 : p₁.sign = p₂.sign)
    (h7 : p₁.u = p₂.u) (h8 : p₁.v = p₂.v) (h9 : p₁.w = p₂.w)
    (h10 : p₁.bi = p₂.bi) (h11 : p₁.bj = p₂.bj) : p₁ = p₂ := by
  cases p₁
  cases p₂
  simp_all

/-- Update `pow` inside `KMPSState.Bounded` from a proof mapping current `pow` bounds to new
bounds. -/
theorem KMPSState.Bounded.with_pow_of {st : KMPSState} {B : ℕ} {pw : KMPSPow}
    (h : st.Bounded B)
    (hpw : (st.pow.stk ≤ B ∧ st.pow.stkLen ≤ B ∧ st.pow.dst ≤ B ∧ st.pow.regA ≤ B ∧
      st.pow.regB ≤ B ∧ st.pow.u ≤ B ∧ st.pow.v ≤ B ∧ st.pow.w ≤ B ∧
      st.pow.bi ≤ B ∧ st.pow.bj ≤ B) →
      pw.stk ≤ B ∧ pw.stkLen ≤ B ∧ pw.dst ≤ B ∧ pw.regA ≤ B ∧ pw.regB ≤ B ∧
      pw.u ≤ B ∧ pw.v ≤ B ∧ pw.w ≤ B ∧ pw.bi ≤ B ∧ pw.bj ≤ B) :
    ({ st with pow := pw } : KMPSState).Bounded B := by
  rcases pw with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases hpw h.pow_le with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact h.with_pow h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- Update `head.mode` inside `KMPSState.Bounded` for any mode `m ≤ 64` once `64 ≤ B`. -/
theorem KMPSState.Bounded.with_mode_le64 {st : KMPSState} {B m : ℕ} (h : st.Bounded B)
    (h64 : 64 ≤ B) (hm : m ≤ 64) :
    ({ st with head := { st.head with mode := m } } : KMPSState).Bounded B :=
  h.with_head_mode (hm.trans h64)

/-- Region-`C` entry base address is bounded by `kmpsRegBound`. -/
theorem flatMatAddr_le_regBound {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) {dst u v : ℕ}
    (hdst : dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : v < (kmpsParams M eS dM pM w).kThr + 1) :
    flatMatAddr (kmpsParams M eS dM pM w).extraBase ((kmpsParams M eS dM pM w).kThr + 1)
      (kmpsParams M eS dM pM w).bitW dst u v 0 ≤
      kmpsRegBound k (Fintype.card State) dM pM w.length := by
  obtain ⟨_, _, _, _, _, hcNeed_eq, hcNeed_B, _, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  have h := flatMatAddr_le_cNeed (extraBase := (kmpsParams M eS dM pM w).extraBase)
    (dPow := (kmpsParams M eS dM pM w).dPow) (bitW := (kmpsParams M eS dM pM w).bitW) hdst hu hv
  omega

/-- Bundled well-formedness invariants on `(st, cat)` at catalytic tape length `cTot` for
`kmpsStepMat` (`modes 25..32`) transitions. -/
structure MatCfgOk {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) (cTot : ℕ)
    (st : KMPSState) (cat : List Bool) : Prop where
  /-- Available catalytic tape length covers `kmpsCNeed`. -/
  hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot
  /-- Catalytic tape list has exact length `cTot`. -/
  hlenCat : cat.length = cTot
  /-- Precomputed parameters match `kmpsParams`. -/
  hp : st.params = kmpsParams M eS dM pM w
  /-- All clean-state numeric registers are bounded by `kmpsRegBound`. -/
  hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length)
  /-- Input head lies within `[0, w.length + 2)`. -/
  hin : st.head.inPos < w.length + 2
  /-- Target input head lies within `[0, w.length + 2)`. -/
  htgtIn : st.head.tgtIn < w.length + 2
  /-- Catalytic head lies within `[0, cTot]`. -/
  hcat : st.head.catPos ≤ cTot
  /-- Target catalytic head lies within `[0, cTot]`. -/
  htgtCat : st.head.tgtCat ≤ cTot

/-- Transport `MatCfgOk` to a successor state/tape keeping the same `cTot` and parameters. -/
theorem MatCfgOk.with_state {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {dM : ℕ} {pM : Polynomial ℕ} {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool}
    (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (st' : KMPSState) (cat' : List Bool)
    (hlen' : cat'.length = cTot) (hp' : st'.params = st.params)
    (hB' : st'.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin' : st'.head.inPos < w.length + 2) (htgtIn' : st'.head.tgtIn < w.length + 2)
    (hcat' : st'.head.catPos ≤ cTot) (htgtCat' : st'.head.tgtCat ≤ cTot) :
    MatCfgOk M eS dM pM w cTot st' cat' :=
  ⟨hcfg.hcTot, hlen', hp'.trans hcfg.hp, hB', hin', htgtIn', hcat', htgtCat'⟩

section MatSteps

variable {k : ℕ} {State : Type} [Fintype State]
  (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
  (dM : ℕ) (pM : Polynomial ℕ)

private theorem kmpsStep_aligned_mat (x : StepInput KMPSState)
    (h1 : 25 ≤ x.state.head.mode) (h2 : x.state.head.mode ≤ 32)
    (hi : x.state.head.inPos = x.state.head.tgtIn)
    (hc : x.state.head.catPos = x.state.head.tgtCat) :
    kmpsStep M eS dM pM x = kmpsStepMat x := by
  unfold kmpsStep
  simp only [show x.state.head.mode ≠ 0 by omega, hi, hc, lt_irrefl,
    show ¬ x.state.head.mode ≤ 4 by omega, show ¬ x.state.head.mode ≤ 13 by omega,
    show ¬ x.state.head.mode ≤ 17 by omega, show ¬ x.state.head.mode ≤ 24 by omega, h2, ↓reduceIte]

private theorem reaches_align_mat_noflip {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool}
    (h1 : 25 ≤ st.head.mode) (h2 : st.head.mode ≤ 32) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepMat
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_noflip M eS dM pM (by omega) hB hcat htgtCat
    ((kmpsStep_aligned_mat M eS dM pM _ h1 h2 rfl rfl).trans hstep) hin' hcat'

/-- Align physical heads, transition to `(m', tgtCat := addr)`, and align `catPos` to `addr`. -/
theorem reaches_align_move_cat {w : List Bool} {B cTot m' addr : ℕ}
    {st : KMPSState} {hin : st.head.inPos < w.length + 2}
    {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool}
    (h1 : 25 ≤ st.head.mode) (h2 : st.head.mode ≤ 32) (hB : st.Bounded B) (h64 : 64 ≤ B)
    (hm' : 1 ≤ m') (hm'64 : m' ≤ 64)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (haddr : addr ≤ cTot) (haddrB : addr ≤ B)
    (hstep : kmpsStepMat
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont { st with head := { st.head with
        mode := m', inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := addr } }
        .stay false .stay) :
    let st' : KMPSState :=
      { st with head := { st.head with
        mode := m', inPos := st.head.tgtIn, catPos := addr, tgtCat := addr } }
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat) ∧
      st'.Bounded B := by
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  let stA : KMPSState :=
    { st with head := { st.head with
      mode := m', inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := addr } }
  have hr1 := reaches_align_mat_noflip M eS dM pM (w := w) (st := st) (st' := stA)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) h1 h2 hB hcat htgtCat hstep rfl rfl
  have hBA : stA.Bounded B := hB.with_head (hm'64.trans h64) htiB htiB htcB haddrB
  have hr2 := reaches_align M eS dM pM stA cat (by
    dsimp only [stA]
    omega) hBA htgtIn htgtIn htgtCat haddr
  exact ⟨hr1.trans hr2, hBA.with_head_align⟩

private theorem kmpsSingle_mat {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool} {fl : Bool}
    (h1 : 25 ≤ st.head.mode) (h2 : st.head.mode ≤ 32)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepMat
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay fl .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w st' (hin' ▸ hin) (if fl then flipBitList cat st.head.catPos else cat)) :=
  kmpsSingle_aligned M eS dM pM
    ((kmpsStep_aligned_mat M eS dM pM _ h1 h2 hi hc).trans hstep) hB hcat hin' hcat'

/-- Single aligned non-flipping `kmpsStepMat` step. -/
theorem kmpsSingle_mat_noflip {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool}
    (h1 : 25 ≤ st.head.mode) (h2 : st.head.mode ≤ 32)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepMat
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_mat M eS dM pM h1 h2 hi hc hstep hB hcat hin' hcat'

end MatSteps

/-- Align heads from `hcfg` and execute one non-flipping `kmpsStepMat` step. -/
theorem MatCfgOk.align_step {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {dM : ℕ} {pM : Polynomial ℕ} {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (st' : KMPSState) (h1 : 25 ≤ st.head.mode) (h2 : st.head.mode ≤ 32)
    (hstep : kmpsStepMat
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, hcfg.htgtIn⟩,
          catalyticTape cat (st.head.tgtCat : ℤ)⟩ = .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSReaches M eS dM pM w (kmpsRegBound k (Fintype.card State) dM pM w.length) cTot
      (kmpsCfg w st hcfg.hin cat) (kmpsCfg w st' (hin' ▸ hcfg.htgtIn) cat) :=
  reaches_align_mat_noflip M eS dM pM h1 h2 hcfg.hB hcfg.hcat hcfg.htgtCat hstep hin' hcat'

/-! ### Shared pointwise-to-`Function.update` and suffix-update register-file helpers -/

/-- Lift a pointwise register-`dst` additive update to `Function.update`. -/
theorem fun_update_of_pointwise {d n : ℕ} {R : Type*} [Ring R]
    {S S' : Fin (2 * d + 1) → Matrix (Fin n) (Fin n) R}
    {dst : Fin (2 * d + 1)} {sign : Bool} {M : Matrix (Fin n) (Fin n) R}
    (h : ∀ (r : Fin (2 * d + 1)) (u v : Fin n),
      S' r u v = S r u v + if r.val = dst.val then signedOne sign * M u v else 0) :
    S' = Function.update S dst (S dst + signedOne sign * M) := by
  funext r
  by_cases hr : r = dst
  · subst hr
    ext u v
    have hs : ((signedOne sign : Matrix (Fin n) (Fin n) R) * M) u v = signedOne sign * M u v := by
      cases sign <;> simp [signedOne]
    simpa only [↓reduceIte, Function.update_self, Matrix.add_apply, hs] using h r u v
  · have hr' : r.val ≠ dst.val := fun hEq => hr (Fin.ext hEq)
    ext u v
    simpa only [hr', ↓reduceIte, add_zero, Function.update_of_ne hr] using h r u v

/-- Combine a single-index update at `i = k` with the suffix update `k + 1 ≤ i`. -/
theorem ite_step_add_tail {α : Type*} [AddCommMonoid α] (P : Prop) [Decidable P]
    (i k : ℕ) (f : α) :
    (if P ∧ i = k then f else 0) + (if P ∧ k + 1 ≤ i then f else 0) =
      if P ∧ k ≤ i then f else 0 := by
  by_cases hP : P
  · by_cases hik : i = k
    · simp [hP, hik]
    · by_cases hle : k ≤ i <;> simp [hP, hik, hle, show k + 1 ≤ i ↔ k ≤ i by omega]
  · simp [hP]

/-! ### Ripple-carry / ripple-borrow arithmetic (`modes 25..26`) -/

private theorem flatMatAddr_not_in_entry_range {base n m r₁ u₁ v₁ j₁ r₂ u₂ v₂ : ℕ}
    (hu₁ : u₁ < n) (hv₁ : v₁ < n) (hj₁ : j₁ < m) (hu₂ : u₂ < n) (hv₂ : v₂ < n)
    (hne : ¬(r₁ = r₂ ∧ u₁ = u₂ ∧ v₁ = v₂)) :
    flatMatAddr base n m r₁ u₁ v₁ j₁ < flatMatAddr base n m r₂ u₂ v₂ 0 ∨
    flatMatAddr base n m r₂ u₂ v₂ 0 + m ≤ flatMatAddr base n m r₁ u₁ v₁ j₁ := by
  by_contra hmid
  push Not at hmid
  have hdiff : flatMatAddr base n m r₁ u₁ v₁ j₁ - flatMatAddr base n m r₂ u₂ v₂ 0 < m := by omega
  have heq : flatMatAddr base n m r₁ u₁ v₁ j₁ =
      flatMatAddr base n m r₂ u₂ v₂
        (flatMatAddr base n m r₁ u₁ v₁ j₁ - flatMatAddr base n m r₂ u₂ v₂ 0) := by
    change _ = flatMatAddr base n m r₂ u₂ v₂ 0 + _
    omega
  obtain ⟨hr, hu, hv, _⟩ := flatMatAddr_inj hu₁ hv₁ hj₁ hu₂ hv₂ hdiff heq
  exact hne ⟨hr, hu, hv⟩

private theorem flipBitList_slice_update {cat : List Bool} {base bitW pos : ℕ}
    (hlt : pos < bitW) (haddr : base + pos < cat.length) :
    (fun j : Fin bitW => (flipBitList cat (base + pos)).getD (base + j.val) false) =
      Function.update (fun i : Fin bitW => cat.getD (base + i.val) false)
        ⟨pos, hlt⟩ (!cat.getD (base + pos) false) ∧
    (∀ j, (j < base ∨ base + bitW ≤ j) →
      (flipBitList cat (base + pos)).getD j false = cat.getD j false) := by
  refine ⟨funext fun j => ?_, fun j hout => by
    rw [getD_flipBitList haddr, ite_eq_right fun h => by omega]⟩
  rw [getD_flipBitList haddr]
  by_cases hj : j = ⟨pos, hlt⟩
  · subst hj
    simp
  · simp [hj, show j.val ≠ pos from fun h => hj (Fin.ext h)]

private theorem reaches_ripple_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot bitW : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hmode : st.head.mode = 25) (hbw : st.params.bitW = bitW) (hlt : st.rip.pos < bitW)
    (hbase : st.rip.base + bitW ≤ cTot) (hbaseB : st.rip.base + bitW ≤ B)
    (hB : st.Bounded B) (h64 : 64 ≤ B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let addr := st.rip.base + st.rip.pos
    let contRip := cat.getD addr false == st.rip.sign
    let st1 : KMPSState :=
      { st with
        head := { st.head with
          mode := if contRip then 25 else st.rip.ret,
          inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
        rip := { st.rip with pos := st.rip.pos + 1 } }
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
        (kmpsCfg w st1 htgtIn (flipBitList cat addr)) ∧
      st1.Bounded B := by
  intro addr contRip st1
  obtain ⟨hrbB, _, hrrB⟩ := hB.rip_le
  have haddr_lt : addr < cTot := by omega
  obtain ⟨hr25, hB26b⟩ := reaches_align_move_cat M eS dM pM (w := w) (m' := 26) (addr := addr)
    (st := st) (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB h64
    (by decide) (by decide) hcat htgtCat haddr_lt.le (by omega)
    (by simp [kmpsStepMat, hmode, hbw, hlt, addr])
  let st26b : KMPSState :=
    { st with head := { st.head with
      mode := 26, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr } }
  have hr26 := kmpsSingle_mat M eS dM pM (w := w) (st := st26b) (st' := st1) (hin := htgtIn)
    (cat := cat) (fl := true) (by decide : 25 ≤ 26) (by decide : 26 ≤ 32) rfl rfl
    (by
      have hcr : (if st.rip.sign then cat.getD addr false else !cat.getD addr false) = contRip := by
        dsimp only [contRip]
        cases st.rip.sign <;> cases cat.getD addr false <;> rfl
      simp only [kmpsStepMat, st26b, st1, show 26 ≠ 25 by decide,
        catalyticTape_at_nat (hlenCat.symm ▸ haddr_lt), Option.getD_some, hcr, ↓reduceIte])
    hB26b haddr_lt.le rfl rfl
  have hmB : (if contRip then 25 else st.rip.ret) ≤ B := by
    cases contRip
    · exact hrrB
    · exact (by decide : 25 ≤ 64).trans h64
  exact ⟨hr25.trans hr26, (hB26b.with_head_mode hmB).with_rip hrbB (by omega) hrrB⟩

private theorem reaches_ripple {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot bitW : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hmode : st.head.mode = 25) (hbw : st.params.bitW = bitW)
    (hbase : st.rip.base + bitW ≤ cTot) (hbaseB : st.rip.base + bitW ≤ B)
    (hB : st.Bounded B) (h64 : 64 ≤ B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let bits0 : Fin bitW → Bool := fun j => cat.getD (st.rip.base + j.val) false
    let bits1 : Fin bitW → Bool := rippleBit bitW st.rip.sign st.rip.pos bits0
    ∃ (cat' : List Bool) (pos' tc' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      (∀ j : Fin bitW, cat'.getD (st.rip.base + j.val) false = bits1 j) ∧
      (∀ j < cTot, (j < st.rip.base ∨ st.rip.base + bitW ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.rip.ret, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          rip := { st.rip with pos := pos' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  generalize hrem : bitW - st.rip.pos = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hge : ¬ st.rip.pos < bitW := by omega
    exact ⟨cat, st.rip.pos, st.head.tgtCat, hlenCat, htgtCat,
      fun j => by rw [rippleBit, dite_eq_right hge], fun _ _ _ => rfl,
      reaches_align_mat_noflip M eS dM pM (w := w) (st := st)
        (st' := { st with head := { st.head with
          mode := st.rip.ret, inPos := st.head.tgtIn, catPos := st.head.tgtCat } })
        (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
        (by simp [kmpsStepMat, hmode, hbw, hge]) rfl rfl,
      hB.with_head_align.with_head_mode hB.rip_le.2.2⟩
  | succ r ih =>
    have hlt : st.rip.pos < bitW := by omega
    obtain ⟨hreach1, hB1⟩ := reaches_ripple_step M eS dM pM st cat hlenCat hmode hbw hlt hbase
      hbaseB hB h64 hin htgtIn hcat htgtCat
    let addr := st.rip.base + st.rip.pos
    let cat1 := flipBitList cat addr
    have haddr_lt : addr < cTot := by omega
    obtain ⟨hcat1_in, hcat1_out⟩ := flipBitList_slice_update hlt (hlenCat.symm ▸ haddr_lt)
    have hstep_rip : rippleBit bitW st.rip.sign st.rip.pos
          (fun i : Fin bitW => cat.getD (st.rip.base + i.val) false) =
        if (cat.getD addr false == st.rip.sign) then
          rippleBit bitW st.rip.sign (st.rip.pos + 1)
            (fun i : Fin bitW => cat1.getD (st.rip.base + i.val) false)
        else (fun i : Fin bitW => cat1.getD (st.rip.base + i.val) false) := by
      rw [rippleBit, dite_eq_left hlt]
      dsimp only
      rw [← hcat1_in]
    cases hcr : (cat.getD addr false == st.rip.sign)
    · refine ⟨cat1, st.rip.pos + 1, addr, by simp [cat1, hlenCat], haddr_lt.le,
        fun j => by
          simpa only [hcr, Bool.false_eq_true, ↓reduceIte] using (congrFun hstep_rip j).symm,
        fun j _ hout => hcat1_out j hout,
        by simpa only [addr, hcr, Bool.false_eq_true, ↓reduceIte] using hreach1,
        by simpa only [addr, hcr, Bool.false_eq_true, ↓reduceIte] using hB1⟩
    · let st1 : KMPSState :=
        { st with
          head := { st.head with
            mode := 25, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
          rip := { st.rip with pos := st.rip.pos + 1 } }
      obtain ⟨cat', pos', tc', hlen', htc', hin', hout', hreach2, hB2⟩ :=
        ih st1 cat1 (by simp [cat1, hlenCat]) rfl hbw hbase hbaseB
          (by simpa only [st1, addr, hcr, ↓reduceIte] using hB1) htgtIn htgtIn haddr_lt.le
          haddr_lt.le (by
            dsimp only [st1]
            omega)
      refine ⟨cat', pos', tc', hlen', htc',
        fun j => (hin' j).trans
          (by simpa only [hcr, ↓reduceIte] using (congrFun hstep_rip j).symm),
        fun j hj hout => (hout' j hj hout).trans (hcat1_out j hout),
        (by simpa only [st1, addr, hcr, ↓reduceIte] using hreach1 : KMPSReaches _ _ _ _ _ _ _ _ _)
          |>.trans hreach2, hB2⟩

/-- Macro-step ripple-carry/borrow update on region `C` matrix entry `(dst, u, v)`, adding
`signedOne st.rip.sign * 2 ^ st.rip.pos` modulo `2 ^ bitW` while preserving all other entries and
all bits outside region `C`. -/
theorem reaches_ripple_matEntry {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot dst u v : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 25)
    (hdst : dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : v < (kmpsParams M eS dM pM w).kThr + 1)
    (hbase : st.rip.base = flatMatAddr (kmpsParams M eS dM pM w).extraBase
      ((kmpsParams M eS dM pM w).kThr + 1) (kmpsParams M eS dM pM w).bitW dst u v 0) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∃ (cat' : List Bool) (pos' tc' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            if r.val = dst ∧ u'.val = u ∧ v'.val = v then
              signedOne st.rip.sign * (2 ^ st.rip.pos : ZMod (2 ^ p.bitW))
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.rip.ret, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          rip := { st.rip with pos := pos' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hcfg.hin cat) (kmpsCfg w st' hcfg.htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B
  obtain ⟨_, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  have hend : st.rip.base + p.bitW ≤ cNeed := by
    rw [hbase]
    dsimp only [p, cNeed]
    rw [← hcNeed_eq]
    exact flatMatAddr_le_cNeed hdst hu hv
  obtain ⟨cat', pos', tc', hlen', htc', hin', hout', hreach', hB'⟩ :=
    reaches_ripple M eS dM pM st cat hcfg.hlenCat hmode (by rw [hcfg.hp])
      (hend.trans hcfg.hcTot) (hend.trans hcNeed_B) hcfg.hB h64 hcfg.hin hcfg.htgtIn
      hcfg.hcat hcfg.htgtCat
  refine ⟨cat', pos', tc', hlen', htc', fun j hj hout => hout' j hj ?_, fun r u' v' => ?_,
    hreach', hB'⟩
  · have hge := flatMatAddr_ge p.extraBase (p.kThr + 1) p.bitW dst u v 0
    rcases hout with h1 | h2
    · exact Or.inl (by
        dsimp only [p] at hge h1
        rw [hbase]
        omega)
    · exact Or.inr (by
        dsimp only [cNeed] at hend h2
        omega)
  · by_cases hEq : r.val = dst ∧ u'.val = u ∧ v'.val = v
    · rcases hEq with ⟨hr, hu', hv'⟩
      have hbits : flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat' dst u v =
          rippleBit p.bitW st.rip.sign st.rip.pos
            (flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat dst u v) := by
        funext j
        have h1 := hin' j
        rw [hbase] at h1
        exact h1
      simp only [decodeMatRegFile, Matrix.of_apply, hr, hu', hv', and_self, ↓reduceIte, hbits,
        ofBits_rippleBit]
    · have hbits : flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat' r.val u'.val v'.val =
          flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat r.val u'.val v'.val := by
        funext j
        refine hout' _ (lt_of_lt_of_le
          (by
            dsimp only [p]
            rw [← hcNeed_eq]
            exact flatMatAddr_lt_cNeed r.isLt u'.isLt v'.isLt j.isLt)
          hcfg.hcTot) ?_
        rw [hbase]
        exact flatMatAddr_not_in_entry_range u'.isLt v'.isLt j.isLt hu hv hEq
      simp [decodeMatRegFile, hbits, hEq]

end Cslib.Complexity.CatalyticStep
