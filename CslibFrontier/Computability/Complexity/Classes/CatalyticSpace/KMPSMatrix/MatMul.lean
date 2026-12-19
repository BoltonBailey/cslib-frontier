/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix.RegionC
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix.Ripple

/-!
# Macro-step reachability for KMPS schoolbook matrix multiply-accumulate (`modes 29..31`)

Proves `reaches_matMul`: starting in `mode 29` with loop indices `(u, v, w, bi, bj) = (0, 0, 0, 0,
0)` and destination register `dst` disjoint from `regA` and `regB`, executes the 5-level bitwise
schoolbook multiply-accumulate over `ZMod (2 ^ bitW)` into register `dst` via `reaches_matMul_loop`
and `reaches_ripple_matEntry`, exiting to `mode 32` while preserving all bits outside region `C`.
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

section MatMul

variable {k : ℕ} {State : Type} [Fintype State]
  (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
  (dM : ℕ) (pM : Polynomial ℕ)

/-- Bundled register-index bounds and destination disjointness for `reaches_matMul`. -/
private structure MatMulRegs (dPow dst regA regB : ℕ) : Prop where
  hdst : dst < 2 * dPow + 1
  hrA : regA < 2 * dPow + 1
  hrB : regB < 2 * dPow + 1
  hneA : dst ≠ regA
  hneB : dst ≠ regB

/-- Region-`C` additive reachability postcondition for `modes 29..31`. -/
private def MatDeltaReach (w : List Bool) (cTot : ℕ)
    (st : KMPSState) (hin : st.head.inPos < w.length + 2)
    (htgtIn : st.head.tgtIn < w.length + 2) (cat : List Bool)
    (exitMode : ℕ) (exitPow : KMPSPow)
    (δ : Fin (2 * (kmpsParams M eS dM pM w).dPow + 1) →
      Fin ((kmpsParams M eS dM pM w).kThr + 1) →
      Fin ((kmpsParams M eS dM pM w).kThr + 1) →
      ZMod (2 ^ (kmpsParams M eS dM pM w).bitW)) : Prop :=
  let p := kmpsParams M eS dM pM w
  let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
  let B := kmpsRegBound k (Fintype.card State) dM pM w.length
  ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
    cat'.length = cTot ∧ tc' ≤ cTot ∧
    SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
    (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' + δ r u' v') ∧
    let st' : KMPSState :=
      { st with
        head := { st.head with
          mode := exitMode, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
        pow := exitPow, rip := rp' }
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
      st'.Bounded B

private theorem fin_sum_ge_succ {n : ℕ} {α : Type*} [AddCommMonoid α]
    (k : ℕ) (hk : k < n) (f : Fin n → α) :
    f ⟨k, hk⟩ + (∑ j : Fin n, if k + 1 ≤ j.val then f j else 0) =
      ∑ j : Fin n, if k ≤ j.val then f j else 0 := by
  rw [← Finset.add_sum_erase _ (fun j : Fin n => if k ≤ j.val then f j else 0)
      (Finset.mem_univ (⟨k, hk⟩ : Fin n)),
    ← Finset.add_sum_erase _ (fun j : Fin n => if k + 1 ≤ j.val then f j else 0)
      (Finset.mem_univ (⟨k, hk⟩ : Fin n))]
  simp only [Nat.not_succ_le_self, le_rfl, ↓reduceIte, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  grind

private theorem fin_sum_ge_eq_zero {n : ℕ} {α : Type*} [AddCommMonoid α]
    {k : ℕ} (hk : n ≤ k) (f : Fin n → α) :
    (∑ j : Fin n, if k ≤ j.val then f j else 0) = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

private theorem decodeMatRegFile_pres_at {base n d m : ℕ} {cat cat' : List Bool}
    {P : Fin (2 * d + 1) → Fin n → Fin n → Prop} [∀ r u v, Decidable (P r u v)]
    {δ : Fin (2 * d + 1) → Fin n → Fin n → ZMod (2 ^ m)}
    (hmat : ∀ r u v, decodeMatRegFile base n d m cat' r u v =
      decodeMatRegFile base n d m cat r u v + if P r u v then δ r u v else 0)
    (r : Fin (2 * d + 1)) (hP : ∀ u v, ¬ P r u v) :
    decodeMatRegFile base n d m cat' r = decodeMatRegFile base n d m cat r := by
  ext u v
  simpa only [hP u v, ↓reduceIte, add_zero] using hmat r u v

private theorem flatMatEntryBits_pres_at {base n d m : ℕ} {cat cat' : List Bool}
    {P : Fin (2 * d + 1) → Fin n → Fin n → Prop} [∀ r u v, Decidable (P r u v)]
    {δ : Fin (2 * d + 1) → Fin n → Fin n → ZMod (2 ^ m)}
    (hmat : ∀ r u v, decodeMatRegFile base n d m cat' r u v =
      decodeMatRegFile base n d m cat r u v + if P r u v then δ r u v else 0)
    {r : Fin (2 * d + 1)} (hP : ∀ u v, ¬ P r u v) (u v : Fin n) :
    flatMatEntryBits base n m cat' r.val u.val v.val =
      flatMatEntryBits base n m cat r.val u.val v.val := by
  have h := congrFun (congrFun (decodeMatRegFile_pres_at hmat r hP) u) v
  simpa only [decodeMatRegFile, Matrix.of_apply] using ofBits_injective h

private theorem signedOne_mul_ofBits_mul_sum {m : ℕ} (sign : Bool) (a b : Fin m → Bool) :
    (∑ i : Fin m, if a i then ∑ j : Fin m, if b j then
      signedOne sign * (2 ^ (i.val + j.val) : ZMod (2 ^ m)) else 0 else 0) =
      signedOne sign * (Catalytic.ofBits a * Catalytic.ofBits b) := by
  rw [Catalytic.ofBits, Catalytic.ofBits, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a i
  · simp
  · simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases b j <;> simp [pow_add]

/-- Generic counted loop in `mode = 29` accumulating pointwise `delta` into region `C` and exiting
via a single aligned step into `exitMode` with `exitPow st.pow`. -/
private theorem reaches_matMul_loop {w : List Bool} {cTot : ℕ}
    (lim exitMode : ℕ) (idx : KMPSPow → ℕ)
    (stepPow exitPow : KMPSPow → KMPSPow)
    (hidx_step : ∀ pw, idx (stepPow pw) = idx pw + 1)
    (hexit_step : ∀ pw, exitPow (stepPow pw) = exitPow pw)
    (Inv : KMPSState → List Bool → Prop)
    (delta : List Bool → KMPSPow → Fin (2 * (kmpsParams M eS dM pM w).dPow + 1) →
      Fin ((kmpsParams M eS dM pM w).kThr + 1) →
      Fin ((kmpsParams M eS dM pM w).kThr + 1) →
      ZMod (2 ^ (kmpsParams M eS dM pM w).bitW))
    (hExit : ∀ (st : KMPSState) (cat : List Bool) (hcfg : MatCfgOk M eS dM pM w cTot st cat),
      st.head.mode = 29 → idx st.pow = lim → Inv st cat →
      let stOut : KMPSState :=
        { st with
          head := { st.head with
            mode := exitMode, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
          pow := exitPow st.pow }
      kmpsStepMat ⟨{ st with head := { st.head with
          inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
        inputSymAt w ⟨st.head.tgtIn, hcfg.htgtIn⟩,
        catalyticTape cat (st.head.tgtCat : ℤ)⟩ = .cont stOut .stay false .stay ∧
      stOut.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length) ∧
      (∀ r u' v', delta cat st.pow r u' v' = 0))
    (hBody : ∀ (st : KMPSState) (cat : List Bool) (hcfg : MatCfgOk M eS dM pM w cTot st cat),
      st.head.mode = 29 → idx st.pow < lim → Inv st cat →
      let p := kmpsParams M eS dM pM w
      let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
      let B := kmpsRegBound k (Fintype.card State) dM pM w.length
      ∃ (cat1 : List Bool) (tc1 : ℕ) (rp1 : KMPSRip),
        let st1 : KMPSState :=
          { st with
            head := { st.head with
              mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
            pow := stepPow st.pow, rip := rp1 }
        cat1.length = cTot ∧ tc1 ≤ cTot ∧
        SameOutsideRegionC p.extraBase cNeed cTot cat1 cat ∧
        Inv st1 cat1 ∧
        (∀ r u' v',
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat1 r u' v' +
            delta cat1 (stepPow st.pow) r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            delta cat st.pow r u' v') ∧
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hcfg.hin cat)
            (kmpsCfg w st1 hcfg.htgtIn cat1) ∧
        st1.Bounded B) :
    ∀ {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat),
      st.head.mode = 29 → idx st.pow ≤ lim → Inv st cat →
      MatDeltaReach M eS dM pM w cTot st hcfg.hin hcfg.htgtIn cat exitMode (exitPow st.pow)
        (delta cat st.pow) := by
  intro st cat hcfg hmode hle hInv
  generalize hrem : lim - idx st.pow = rem
  induction rem generalizing st cat with
  | zero =>
    obtain ⟨hstep, hBOut, hδ0⟩ := hExit st cat hcfg hmode (by omega) hInv
    exact ⟨cat, st.head.tgtCat, st.rip, hcfg.hlenCat, hcfg.htgtCat, by simp,
      fun r u' v' => by rw [hδ0 r u' v', add_zero],
      hcfg.align_step _ (by omega) (by omega) hstep rfl rfl, hBOut⟩
  | succ rem' ih =>
    obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hInv1, hcomb, hreach1, hB1⟩ :=
      hBody st cat hcfg hmode (by omega) hInv
    let st1 : KMPSState :=
      { st with
        head := { st.head with mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
        pow := stepPow st.pow, rip := rp1 }
    have hidx1 : idx st1.pow = idx st.pow + 1 := hidx_step st.pow
    obtain ⟨cat', tc', rp', hlen', htc', hout2, hmat2, hreach2, hB2⟩ :=
      ih (hcfg.with_state st1 cat1 hlen1 rfl hB1 hcfg.htgtIn hcfg.htgtIn htc1 htc1) rfl
        (by omega) hInv1 (by omega)
    exact ⟨cat', tc', rp', hlen', htc', hout2.trans hout1,
      fun r u' v' => (hmat2 r u' v').trans (hcomb r u' v'),
      by simpa only [st1, hexit_step] using hreach1.trans hreach2,
      by simpa only [st1, hexit_step] using hB2⟩

/-- Shared `mode 29 → mode 30` bit-`A` read and branch: moves to `mode 31` at `addrB` when bit
`(regA, u, w, bi)` is `true`, or skips directly back to `mode 29` with `(bi + 1, bj := 0)` when
`false`. -/
private theorem reaches_matMul_readA {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 29)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1)
    (hbi : st.pow.bi < (kmpsParams M eS dM pM w).bitW)
    (hbj : st.pow.bj < (kmpsParams M eS dM pM w).bitW) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let addrA := flatMatAddr p.extraBase (p.kThr + 1) p.bitW st.pow.regA st.pow.u st.pow.w st.pow.bi
    let addrB := flatMatAddr p.extraBase (p.kThr + 1) p.bitW st.pow.regB st.pow.w st.pow.v st.pow.bj
    let aBit := flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat
      st.pow.regA st.pow.u st.pow.w ⟨st.pow.bi, hbi⟩
    let stOut : KMPSState :=
      { st with
        head := { st.head with
          mode := if aBit then 31 else 29, inPos := st.head.tgtIn,
          catPos := if aBit then addrB else addrA, tgtCat := if aBit then addrB else addrA },
        pow := if aBit then st.pow else { st.pow with bi := st.pow.bi + 1, bj := 0 } }
    addrA < cNeed ∧ addrB < cNeed ∧
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hcfg.hin cat)
          (kmpsCfg w stOut hcfg.htgtIn cat) ∧
      stOut.Bounded B := by
  intro p cNeed B addrA addrB aBit stOut
  obtain ⟨_, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  obtain ⟨_, _, hbwB, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  have haddrA_lt : addrA < cNeed := by
    dsimp only [addrA, p, cNeed]
    rw [← hcNeed_eq]
    exact flatMatAddr_lt_cNeed hrA hu hw hbi
  have haddrB_lt : addrB < cNeed := by
    dsimp only [addrB, p, cNeed]
    rw [← hcNeed_eq]
    exact flatMatAddr_lt_cNeed hrB hw hv hbj
  obtain ⟨hr_to_30b, hB30b⟩ := reaches_align_move_cat M eS dM pM (w := w) (m' := 30) (addr := addrA)
    (st := st) (hin := hcfg.hin) (htgtIn := hcfg.htgtIn) (cat := cat) (by omega) (by omega)
    hcfg.hB h64 (by decide) (by decide) hcfg.hcat hcfg.htgtCat (haddrA_lt.le.trans hcfg.hcTot)
    (haddrA_lt.le.trans hcNeed_B) (by
      simp [kmpsStepMat, hmode, hcfg.hp, p, Nat.ne_of_lt hu, Nat.ne_of_lt hv, Nat.ne_of_lt hw,
        Nat.ne_of_lt hbi, Nat.ne_of_lt hbj, addrA])
  let st30b : KMPSState :=
    { st with head := { st.head with
      mode := 30, inPos := st.head.tgtIn, catPos := addrA, tgtCat := addrA } }
  have hA : addrA < cat.length := hcfg.hlenCat.symm ▸ (haddrA_lt.trans_le hcfg.hcTot)
  refine ⟨haddrA_lt, haddrB_lt, ?_⟩
  cases ha : aBit
  · simp only [stOut, ha, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hr_to_30b.trans (kmpsSingle_mat_noflip M eS dM pM (w := w) (st := st30b)
        (st' := { st30b with
          head := { st30b.head with mode := 29 },
          pow := { st.pow with bi := st.pow.bi + 1, bj := 0 } })
        (hin := hcfg.htgtIn) (cat := cat) (by decide : 25 ≤ 30) (by decide : 30 ≤ 32) rfl rfl
        (by simp [kmpsStepMat, st30b, catalyticTape_at_nat hA, -List.getD_eq_getElem?_getD,
          show cat.getD addrA false = false from ha])
        hB30b (haddrA_lt.le.trans hcfg.hcTot) rfl rfl),
      (hB30b.with_mode_le64 h64 (by decide)).with_pow_of (by grind)⟩
  · simp only [stOut, ha, ↓reduceIte]
    obtain ⟨hr30_31b, hB31b⟩ := reaches_align_move_cat M eS dM pM (w := w) (m' := 31)
      (addr := addrB) (st := st30b) (hin := hcfg.htgtIn) (htgtIn := hcfg.htgtIn) (cat := cat)
      (by decide : 25 ≤ 30) (by decide : 30 ≤ 32) hB30b h64 (by decide) (by decide)
      (haddrA_lt.le.trans hcfg.hcTot) (haddrA_lt.le.trans hcfg.hcTot)
      (haddrB_lt.le.trans hcfg.hcTot) (haddrB_lt.le.trans hcNeed_B)
      (by simp [kmpsStepMat, st30b, catalyticTape_at_nat hA, -List.getD_eq_getElem?_getD,
        show cat.getD addrA false = true from ha, hcfg.hp, p, addrB])
    exact ⟨hr_to_30b.trans hr30_31b, hB31b⟩

private theorem reaches_matMul_bj_step {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 29)
    (hreg : MatMulRegs (kmpsParams M eS dM pM w).dPow st.pow.dst st.pow.regA st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1)
    (hbi : st.pow.bi < (kmpsParams M eS dM pM w).bitW)
    (hbj : st.pow.bj < (kmpsParams M eS dM pM w).bitW)
    (haBit : flatMatEntryBits (kmpsParams M eS dM pM w).extraBase
      ((kmpsParams M eS dM pM w).kThr + 1) (kmpsParams M eS dM pM w).bitW cat
      st.pow.regA st.pow.u st.pow.w ⟨st.pow.bi, hbi⟩ = true) :
    let p := kmpsParams M eS dM pM w
    let bBit := flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat st.pow.regB st.pow.w st.pow.v
      ⟨st.pow.bj, hbj⟩
    MatDeltaReach M eS dM pM w cTot st hcfg.hin hcfg.htgtIn cat 29
      { st.pow with bj := st.pow.bj + 1 }
      (fun r u' v' =>
        if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
          if bBit then signedOne st.pow.sign * (2 ^ (st.pow.bi + st.pow.bj) : ZMod (2 ^ p.bitW))
          else 0
        else 0) := by
  intro p bBit
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, hbwB, h2bwB, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨_, haddrB_lt, hr_to_31b, hB31b⟩ :=
    reaches_matMul_readA M eS dM pM hcfg hmode hreg.hrA hreg.hrB hu hv hw hbi hbj
  simp only [haBit, ↓reduceIte] at hr_to_31b hB31b
  let addrB := flatMatAddr p.extraBase (p.kThr + 1) p.bitW st.pow.regB st.pow.w st.pow.v st.pow.bj
  let st31b : KMPSState :=
    { st with head := { st.head with
      mode := 31, inPos := st.head.tgtIn, catPos := addrB, tgtCat := addrB } }
  have hB : addrB < cat.length := hcfg.hlenCat.symm ▸ (haddrB_lt.trans_le hcfg.hcTot)
  cases hb : bBit
  · exact ⟨cat, addrB, st.rip, hcfg.hlenCat, haddrB_lt.le.trans hcfg.hcTot, by simp,
      fun r u' v' => by simp,
      hr_to_31b.trans (kmpsSingle_mat_noflip M eS dM pM (w := w) (st := st31b)
        (st' := { st31b with
          head := { st31b.head with mode := 29 }, pow := { st.pow with bj := st.pow.bj + 1 } })
        (hin := hcfg.htgtIn) (cat := cat) (by decide : 25 ≤ 31) (by decide : 31 ≤ 32) rfl rfl
        (by simp [kmpsStepMat, st31b, catalyticTape_at_nat hB, -List.getD_eq_getElem?_getD,
          show cat.getD addrB false = false from hb])
        hB31b (haddrB_lt.le.trans hcfg.hcTot) rfl rfl),
      (hB31b.with_mode_le64 h64 (by decide)).with_pow_of (by grind)⟩
  · let base := flatMatAddr p.extraBase (p.kThr + 1) p.bitW st.pow.dst st.pow.u st.pow.v 0
    let st25 : KMPSState :=
      { st31b with
        head := { st31b.head with mode := 25 }, pow := { st.pow with bj := st.pow.bj + 1 },
        rip := { base := base, pos := st.pow.bi + st.pow.bj, sign := st.pow.sign, ret := 29 } }
    have hr31 := kmpsSingle_mat_noflip M eS dM pM (w := w) (st := st31b) (st' := st25)
      (hin := hcfg.htgtIn) (cat := cat) (by decide : 25 ≤ 31) (by decide : 31 ≤ 32) rfl rfl
      (by simp [kmpsStepMat, st31b, st25, catalyticTape_at_nat hB,
        -List.getD_eq_getElem?_getD, show cat.getD addrB false = true from hb, hcfg.hp, p, base])
      hB31b (haddrB_lt.le.trans hcfg.hcTot) rfl rfl
    have hB25 : st25.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length) :=
      ((hB31b.with_mode_le64 h64 (by decide)).with_pow_of (by grind)).with_rip
        (flatMatAddr_le_regBound M eS dM pM w hreg.hdst hu hv) (by omega)
        ((by decide : 29 ≤ 64).trans h64)
    obtain ⟨cat1, pos1, tc1, hlen1, htc1, hout1, hmat1, hreach25, hB1⟩ :=
      reaches_ripple_matEntry M eS dM pM
        (hcfg.with_state st25 cat hcfg.hlenCat rfl hB25 hcfg.htgtIn hcfg.htgtIn
          (haddrB_lt.le.trans hcfg.hcTot) (haddrB_lt.le.trans hcfg.hcTot)) rfl hreg.hdst hu hv rfl
    exact ⟨cat1, tc1, { st25.rip with pos := pos1 }, hlen1, htc1, hout1,
      fun r u' v' => by simpa only [st25, p, ↓reduceIte] using hmat1 r u' v',
      (hr_to_31b.trans hr31).trans hreach25, hB1⟩

private theorem reaches_matMul_bj {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 29)
    (hreg : MatMulRegs (kmpsParams M eS dM pM w).dPow st.pow.dst st.pow.regA st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1)
    (hbi : st.pow.bi < (kmpsParams M eS dM pM w).bitW)
    (hbj : st.pow.bj ≤ (kmpsParams M eS dM pM w).bitW)
    (haBit : flatMatEntryBits (kmpsParams M eS dM pM w).extraBase
      ((kmpsParams M eS dM pM w).kThr + 1) (kmpsParams M eS dM pM w).bitW cat
      st.pow.regA st.pow.u st.pow.w ⟨st.pow.bi, hbi⟩ = true) :
    let p := kmpsParams M eS dM pM w
    let bBits := flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat st.pow.regB st.pow.w st.pow.v
    MatDeltaReach M eS dM pM w cTot st hcfg.hin hcfg.htgtIn cat 29
      { st.pow with bi := st.pow.bi + 1, bj := 0 }
      (fun r u' v' =>
        if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
          ∑ j : Fin p.bitW, if st.pow.bj ≤ j.val ∧ bBits j then
            signedOne st.pow.sign * (2 ^ (st.pow.bi + j.val) : ZMod (2 ^ p.bitW))
          else 0
        else 0) := by
  let p := kmpsParams M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, hbwB, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  refine reaches_matMul_loop M eS dM pM p.bitW 29 (·.bj)
    (fun pw => { pw with bj := pw.bj + 1 }) (fun pw => { pw with bi := pw.bi + 1, bj := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s ct => MatMulRegs p.dPow s.pow.dst s.pow.regA s.pow.regB ∧ s.pow.u < p.kThr + 1 ∧
      s.pow.v < p.kThr + 1 ∧ s.pow.w < p.kThr + 1 ∧ ∃ hbi' : s.pow.bi < p.bitW,
        flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regA s.pow.u s.pow.w
          ⟨s.pow.bi, hbi'⟩ = true)
    (fun ct pw r u' v' =>
      if r.val = pw.dst ∧ u'.val = pw.u ∧ v'.val = pw.v then
        ∑ j : Fin p.bitW,
          if pw.bj ≤ j.val ∧
              flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct pw.regB pw.w pw.v j then
            signedOne pw.sign * (2 ^ (pw.bi + j.val) : ZMod (2 ^ p.bitW)) else 0
      else 0)
    (fun s ct hcS hm hlim ⟨_, hu', hv', hw', hbi', _⟩ => by
      refine ⟨by
          simp [kmpsStepMat, hm, hcS.hp, p, Nat.ne_of_lt hu', Nat.ne_of_lt hv', Nat.ne_of_lt hw',
            Nat.ne_of_lt hbi', hlim, KMPSHead.with_mode_align_eq _ hm],
        (hcS.hB.with_head_align.with_mode_le64 h64 (by decide)).with_pow_of (by grind),
        fun r u' v' => by simp [ite_and, fin_sum_ge_eq_zero (le_of_eq hlim.symm)]⟩)
    (fun s ct hcS hm hlt ⟨hreg', hu', hv', hw', hbi', haB'⟩ => by
      obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
        reaches_matMul_bj_step M eS dM pM hcS hm hreg' hu' hv' hw' hbi' hlt haB'
      have hregA_eq := flatMatEntryBits_pres_at hmat1 (r := ⟨s.pow.regA, hreg'.hrA⟩)
        (fun _ _ h => hreg'.hneA h.1.symm) ⟨s.pow.u, hu'⟩ ⟨s.pow.w, hw'⟩
      have hregB_eq := flatMatEntryBits_pres_at hmat1 (r := ⟨s.pow.regB, hreg'.hrB⟩)
        (fun _ _ h => hreg'.hneB h.1.symm) ⟨s.pow.w, hw'⟩ ⟨s.pow.v, hv'⟩
      refine ⟨cat1, tc1, rp1, hlen1, htc1, hout1,
        ⟨hreg', hu', hv', hw', hbi', hregA_eq.symm ▸ haB'⟩, fun r u' v' => ?_, hreach1, hB1⟩
      rw [hmat1 r u' v', hregB_eq, add_assoc]
      by_cases hEq : r.val = s.pow.dst ∧ u'.val = s.pow.u ∧ v'.val = s.pow.v
      · simp only [hEq, and_self, ↓reduceIte]
        congr 1
        simpa only [ite_and] using fin_sum_ge_succ s.pow.bj hlt
          (fun j : Fin p.bitW =>
            if flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regB s.pow.w s.pow.v j
            then signedOne s.pow.sign * (2 ^ (s.pow.bi + j.val) : ZMod (2 ^ p.bitW)) else 0)
      · simp only [hEq, ↓reduceIte, add_zero])
    hcfg hmode hbj ⟨hreg, hu, hv, hw, hbi, haBit⟩

private theorem reaches_matMul_bi {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 29)
    (hreg : MatMulRegs (kmpsParams M eS dM pM w).dPow st.pow.dst st.pow.regA st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1)
    (hbi : st.pow.bi ≤ (kmpsParams M eS dM pM w).bitW) (hbj0 : st.pow.bj = 0) :
    let p := kmpsParams M eS dM pM w
    let aBits := flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat st.pow.regA st.pow.u st.pow.w
    let bBits := flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat st.pow.regB st.pow.w st.pow.v
    MatDeltaReach M eS dM pM w cTot st hcfg.hin hcfg.htgtIn cat 29
      { st.pow with w := st.pow.w + 1, bi := 0, bj := 0 }
      (fun r u' v' =>
        if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
          ∑ i : Fin p.bitW, if st.pow.bi ≤ i.val ∧ aBits i then
            ∑ j : Fin p.bitW, if bBits j then
              signedOne st.pow.sign * (2 ^ (i.val + j.val) : ZMod (2 ^ p.bitW))
            else 0
          else 0
        else 0) := by
  let p := kmpsParams M eS dM pM w
  let term (ct : List Bool) (pw : KMPSPow) (i : Fin p.bitW) : ZMod (2 ^ p.bitW) :=
    if flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct pw.regA pw.u pw.w i then
      ∑ j : Fin p.bitW,
        if flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct pw.regB pw.w pw.v j then
          signedOne pw.sign * (2 ^ (i.val + j.val) : ZMod (2 ^ p.bitW)) else 0
    else 0
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨hbwPos, hk1B, hbwB, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  simpa only [term, ite_and] using reaches_matMul_loop M eS dM pM p.bitW 29 (·.bi)
    (fun pw => { pw with bi := pw.bi + 1, bj := 0 })
    (fun pw => { pw with w := pw.w + 1, bi := 0, bj := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ => MatMulRegs p.dPow s.pow.dst s.pow.regA s.pow.regB ∧ s.pow.u < p.kThr + 1 ∧
      s.pow.v < p.kThr + 1 ∧ s.pow.w < p.kThr + 1 ∧ s.pow.bj = 0)
    (fun ct pw r u' v' => if r.val = pw.dst ∧ u'.val = pw.u ∧ v'.val = pw.v then
      ∑ i : Fin p.bitW, if pw.bi ≤ i.val then term ct pw i else 0 else 0)
    (fun s ct hcS hm hlim ⟨_, hu', hv', hw', hbj'⟩ => by
      have hpw := KMPSPow.eq_of_fields (p₁ := { s.pow with w := s.pow.w + 1, bi := 0, bj := 0 })
        (p₂ := { s.pow with w := s.pow.w + 1, bi := 0 })
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hbj'.symm
      refine ⟨by simp [kmpsStepMat, hm, hcS.hp, p, Nat.ne_of_lt hu', Nat.ne_of_lt hv',
          Nat.ne_of_lt hw', hlim, KMPSHead.with_mode_align_eq _ hm, hpw],
        (hcS.hB.with_head_align.with_mode_le64 h64 (by decide)).with_pow_of (by grind),
        fun r u' v' => by simp [fin_sum_ge_eq_zero (le_of_eq hlim.symm)]⟩)
    (fun s ct hcS hm hlt ⟨hreg', hu', hv', hw', hbj'⟩ => by
      obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :
          MatDeltaReach M eS dM pM w cTot s hcS.hin hcS.htgtIn ct 29
            { s.pow with bi := s.pow.bi + 1, bj := 0 }
            (fun r u' v' => if r.val = s.pow.dst ∧ u'.val = s.pow.u ∧ v'.val = s.pow.v then
              term ct s.pow ⟨s.pow.bi, hlt⟩ else 0) := by
        cases ha : flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW ct s.pow.regA s.pow.u s.pow.w
            ⟨s.pow.bi, hlt⟩
        · obtain ⟨haddrA_lt, _, hr_skip, hBskip⟩ :=
            reaches_matMul_readA M eS dM pM hcS hm hreg'.hrA hreg'.hrB hu' hv' hw' hlt (by omega)
          dsimp only [p] at ha
          simp only [ha, Bool.false_eq_true, ↓reduceIte] at hr_skip hBskip
          exact ⟨ct, _, s.rip, hcS.hlenCat, haddrA_lt.le.trans hcS.hcTot, by simp,
            fun r u' v' => by simp [term, p, ha], hr_skip, hBskip⟩
        · simpa only [term, ha, hbj', Nat.zero_le, true_and, ↓reduceIte] using
            reaches_matMul_bj M eS dM pM hcS hm hreg' hu' hv' hw' hlt (by omega) ha
      have hregA_eq := flatMatEntryBits_pres_at hmat1 (r := ⟨s.pow.regA, hreg'.hrA⟩)
        (fun _ _ h => hreg'.hneA h.1.symm) ⟨s.pow.u, hu'⟩ ⟨s.pow.w, hw'⟩
      have hregB_eq := flatMatEntryBits_pres_at hmat1 (r := ⟨s.pow.regB, hreg'.hrB⟩)
        (fun _ _ h => hreg'.hneB h.1.symm) ⟨s.pow.w, hw'⟩ ⟨s.pow.v, hv'⟩
      refine ⟨cat1, tc1, rp1, hlen1, htc1, hout1, ⟨hreg', hu', hv', hw', rfl⟩, fun r u' v' => ?_,
        hreach1, hB1⟩
      rw [hmat1 r u' v', add_assoc]
      dsimp only
      split_ifs
      · congr 1
        have hterm : ∀ i, term cat1 { s.pow with bi := s.pow.bi + 1, bj := 0 } i =
            term ct s.pow i := fun i => by
          dsimp only [term, p]
          rw [hregA_eq, hregB_eq]
        simpa only [hterm] using fin_sum_ge_succ s.pow.bi hlt (term ct s.pow)
      · rw [add_zero])
    hcfg hmode hbi ⟨hreg, hu, hv, hw, hbj0⟩

private theorem reaches_matMul_w {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 29)
    (hreg : MatMulRegs (kmpsParams M eS dM pM w).dPow st.pow.dst st.pow.regA st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0) :
    let p := kmpsParams M eS dM pM w
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    MatDeltaReach M eS dM pM w cTot st hcfg.hin hcfg.htgtIn cat 29
      { st.pow with v := st.pow.v + 1, w := 0, bi := 0, bj := 0 }
      (fun r u' v' =>
        if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
          ∑ wk : Fin (p.kThr + 1), if st.pow.w ≤ wk.val then
            signedOne st.pow.sign *
              (S ⟨st.pow.regA, hreg.hrA⟩ u' wk * S ⟨st.pow.regB, hreg.hrB⟩ wk v')
          else 0
        else 0) := by
  let p := kmpsParams M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, hk1B, _, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  refine reaches_matMul_loop M eS dM pM (p.kThr + 1) 29 (·.w)
    (fun pw => { pw with w := pw.w + 1, bi := 0, bj := 0 })
    (fun pw => { pw with v := pw.v + 1, w := 0, bi := 0, bj := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ => MatMulRegs p.dPow s.pow.dst s.pow.regA s.pow.regB ∧ s.pow.regA = st.pow.regA ∧
      s.pow.regB = st.pow.regB ∧ s.pow.u < p.kThr + 1 ∧ s.pow.v < p.kThr + 1 ∧ s.pow.bi = 0 ∧
      s.pow.bj = 0)
    (fun ct pw r u' v' =>
      if r.val = pw.dst ∧ u'.val = pw.u ∧ v'.val = pw.v then
        ∑ wk : Fin (p.kThr + 1), if pw.w ≤ wk.val then
          signedOne pw.sign *
            (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct
                ⟨st.pow.regA, hreg.hrA⟩ u' wk *
              decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct
                ⟨st.pow.regB, hreg.hrB⟩ wk v')
        else 0
      else 0)
    (fun s ct hcS hm hlim ⟨_, _, _, hu', hv', hbi', hbj'⟩ => by
      have hpw := KMPSPow.eq_of_fields
        (p₁ := { s.pow with v := s.pow.v + 1, w := 0, bi := 0, bj := 0 })
        (p₂ := { s.pow with v := s.pow.v + 1, w := 0 })
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hbi'.symm hbj'.symm
      refine ⟨by
          simp [kmpsStepMat, hm, hcS.hp, p, Nat.ne_of_lt hu', Nat.ne_of_lt hv', hlim,
            KMPSHead.with_mode_align_eq _ hm, hpw],
        (hcS.hB.with_head_align.with_mode_le64 h64 (by decide)).with_pow_of (by grind),
        fun r u' v' => by simp [fin_sum_ge_eq_zero (le_of_eq hlim.symm)]⟩)
    (fun s ct hcS hm hlt ⟨hreg', hrAeq, hrBeq, hu', hv', hbi', hbj'⟩ => by
      obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
        reaches_matMul_bi M eS dM pM hcS hm hreg' hu' hv' hlt (by omega) hbj'
      have hSA := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regA, hreg.hrA⟩
        (fun _ _ h => hreg'.hneA (hrAeq.symm ▸ h.1.symm))
      have hSB := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regB, hreg.hrB⟩
        (fun _ _ h => hreg'.hneB (hrBeq.symm ▸ h.1.symm))
      refine ⟨cat1, tc1, rp1, hlen1, htc1, hout1,
        ⟨hreg', hrAeq, hrBeq, hu', hv', rfl, rfl⟩, fun r u' v' => ?_, hreach1, hB1⟩
      rw [hmat1 r u' v', hSA, hSB, add_assoc]
      by_cases hEq : r.val = s.pow.dst ∧ u'.val = s.pow.u ∧ v'.val = s.pow.v
      · rcases hEq with ⟨hr, hu'e, hv'e⟩
        simp only [hr, hu'e, hv'e, and_self, ↓reduceIte, hbi', Nat.zero_le, true_and]
        congr 1
        rw [← fin_sum_ge_succ s.pow.w hlt]
        congr 1
        rw [signedOne_mul_ofBits_mul_sum]
        simp only [decodeMatRegFile, Matrix.of_apply, hrAeq, hrBeq, hu'e, hv'e, p]
      · simp only [hEq, ↓reduceIte, add_zero])
    hcfg hmode hw ⟨hreg, rfl, rfl, hu, hv, hbi0, hbj0⟩

private theorem reaches_matMul_v {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 29)
    (hreg : MatMulRegs (kmpsParams M eS dM pM w).dPow st.pow.dst st.pow.regA st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hw0 : st.pow.w = 0) (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0) :
    let p := kmpsParams M eS dM pM w
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    MatDeltaReach M eS dM pM w cTot st hcfg.hin hcfg.htgtIn cat 29
      { st.pow with u := st.pow.u + 1, v := 0, w := 0, bi := 0, bj := 0 }
      (fun r u' v' =>
        if (r.val = st.pow.dst ∧ u'.val = st.pow.u) ∧ st.pow.v ≤ v'.val then
          signedOne st.pow.sign * (S ⟨st.pow.regA, hreg.hrA⟩ * S ⟨st.pow.regB, hreg.hrB⟩) u' v'
        else 0) := by
  let p := kmpsParams M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, hk1B, _, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  refine reaches_matMul_loop M eS dM pM (p.kThr + 1) 29 (·.v)
    (fun pw => { pw with v := pw.v + 1, w := 0, bi := 0, bj := 0 })
    (fun pw => { pw with u := pw.u + 1, v := 0, w := 0, bi := 0, bj := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ => MatMulRegs p.dPow s.pow.dst s.pow.regA s.pow.regB ∧ s.pow.regA = st.pow.regA ∧
      s.pow.regB = st.pow.regB ∧ s.pow.u < p.kThr + 1 ∧ s.pow.w = 0 ∧ s.pow.bi = 0 ∧ s.pow.bj = 0)
    (fun ct pw r u' v' =>
      if (r.val = pw.dst ∧ u'.val = pw.u) ∧ pw.v ≤ v'.val then
        signedOne pw.sign *
          (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regA, hreg.hrA⟩ *
            decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regB, hreg.hrB⟩)
            u' v'
      else 0)
    (fun s ct hcS hm hlim ⟨_, _, _, hu', hw', hbi', hbj'⟩ => by
      have hpw := KMPSPow.eq_of_fields
        (p₁ := { s.pow with u := s.pow.u + 1, v := 0, w := 0, bi := 0, bj := 0 })
        (p₂ := { s.pow with u := s.pow.u + 1, v := 0 })
        rfl rfl rfl rfl rfl rfl rfl rfl hw'.symm hbi'.symm hbj'.symm
      refine ⟨by
          simp [kmpsStepMat, hm, hcS.hp, p, Nat.ne_of_lt hu', hlim,
            KMPSHead.with_mode_align_eq _ hm, hpw],
        (hcS.hB.with_head_align.with_mode_le64 h64 (by decide)).with_pow_of (by grind),
        fun r u' v' => by simp [Nat.not_le.mpr (lt_of_lt_of_le v'.isLt (le_of_eq hlim.symm))]⟩)
    (fun s ct hcS hm hlt ⟨hreg', hrAeq, hrBeq, hu', hw', hbi', hbj'⟩ => by
      obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
        reaches_matMul_w M eS dM pM hcS hm hreg' hu' hlt (by omega) hbi' hbj'
      have hSA := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regA, hreg.hrA⟩
        (fun _ _ h => hreg'.hneA (hrAeq.symm ▸ h.1.symm))
      have hSB := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regB, hreg.hrB⟩
        (fun _ _ h => hreg'.hneB (hrBeq.symm ▸ h.1.symm))
      refine ⟨cat1, tc1, rp1, hlen1, htc1, hout1,
        ⟨hreg', hrAeq, hrBeq, hu', rfl, rfl, rfl⟩, fun r u' v' => ?_, hreach1, hB1⟩
      rw [hmat1 r u' v', hSA, hSB, add_assoc]
      dsimp only
      congr 1
      rw [← ite_step_add_tail (r.val = s.pow.dst ∧ u'.val = s.pow.u) v'.val s.pow.v]
      congr 1
      simp only [hw', Nat.zero_le, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum, and_assoc]
      congr 1
      · congr 1
        ext wk
        simp only [hrAeq, hrBeq, p])
    hcfg hmode hv ⟨hreg, rfl, rfl, hu, hw0, hbi0, hbj0⟩

private theorem reaches_matMul_u {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 29)
    (hreg : MatMulRegs (kmpsParams M eS dM pM w).dPow st.pow.dst st.pow.regA st.pow.regB)
    (hu : st.pow.u ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hv0 : st.pow.v = 0) (hw0 : st.pow.w = 0) (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0) :
    let p := kmpsParams M eS dM pM w
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    MatDeltaReach M eS dM pM w cTot st hcfg.hin hcfg.htgtIn cat 32
      { st.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 }
      (fun r u' v' =>
        if r.val = st.pow.dst ∧ st.pow.u ≤ u'.val then
          signedOne st.pow.sign * (S ⟨st.pow.regA, hreg.hrA⟩ * S ⟨st.pow.regB, hreg.hrB⟩) u' v'
        else 0) := by
  let p := kmpsParams M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  refine reaches_matMul_loop M eS dM pM (p.kThr + 1) 32 (·.u)
    (fun pw => { pw with u := pw.u + 1, v := 0, w := 0, bi := 0, bj := 0 })
    (fun pw => { pw with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ => MatMulRegs p.dPow s.pow.dst s.pow.regA s.pow.regB ∧ s.pow.regA = st.pow.regA ∧
      s.pow.regB = st.pow.regB ∧ s.pow.v = 0 ∧ s.pow.w = 0 ∧ s.pow.bi = 0 ∧ s.pow.bj = 0)
    (fun ct pw r u' v' =>
      if r.val = pw.dst ∧ pw.u ≤ u'.val then
        signedOne pw.sign *
          (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regA, hreg.hrA⟩ *
            decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regB, hreg.hrB⟩)
            u' v'
      else 0)
    (fun s ct hcS hm hlim ⟨_, _, _, hv', hw', hbi', hbj'⟩ => by
      have hpwEq : { s.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 } = s.pow :=
        KMPSPow.eq_of_fields rfl rfl rfl rfl rfl rfl hlim.symm hv'.symm hw'.symm hbi'.symm hbj'.symm
      refine ⟨by simp [kmpsStepMat, hm, hcS.hp, p, hlim, hpwEq],
        by simpa only [hpwEq] using hcS.hB.with_head_align.with_mode_le64 h64 (by decide),
        fun r u' v' => by simp [Nat.not_le.mpr (lt_of_lt_of_le u'.isLt (le_of_eq hlim.symm))]⟩)
    (fun s ct hcS hm hlt ⟨hreg', hrAeq, hrBeq, hv', hw', hbi', hbj'⟩ => by
      obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
        reaches_matMul_v M eS dM pM hcS hm hreg' hlt (by omega) hw' hbi' hbj'
      have hSA := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regA, hreg.hrA⟩
        (fun _ _ h => hreg'.hneA (hrAeq.symm ▸ h.1.1.symm))
      have hSB := decodeMatRegFile_pres_at hmat1 ⟨st.pow.regB, hreg.hrB⟩
        (fun _ _ h => hreg'.hneB (hrBeq.symm ▸ h.1.1.symm))
      refine ⟨cat1, tc1, rp1, hlen1, htc1, hout1,
        ⟨hreg', hrAeq, hrBeq, rfl, rfl, rfl, rfl⟩, fun r u' v' => ?_, hreach1, hB1⟩
      rw [hmat1 r u' v', hSA, hSB, hv', add_assoc]
      have hfin : (⟨s.pow.regA, hreg'.hrA⟩ : Fin (2 * p.dPow + 1)) = ⟨st.pow.regA, hreg.hrA⟩ ∧
          (⟨s.pow.regB, hreg'.hrB⟩ : Fin (2 * p.dPow + 1)) = ⟨st.pow.regB, hreg.hrB⟩ :=
        ⟨Fin.ext hrAeq, Fin.ext hrBeq⟩
      rw [hfin.1, hfin.2]
      simpa only [Nat.zero_le, and_true] using
        congrArg (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct r u' v' + ·)
          (ite_step_add_tail (r.val = s.pow.dst) u'.val s.pow.u
            (signedOne s.pow.sign *
              (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct ⟨st.pow.regA, hreg.hrA⟩ *
                decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct
                  ⟨st.pow.regB, hreg.hrB⟩) u' v')))
    hcfg hmode hu ⟨hreg, rfl, rfl, hv0, hw0, hbi0, hbj0⟩

/-- Full schoolbook bitwise matrix multiply-accumulate (`mode 29` to `mode 32`): adds
`signedOne st.pow.sign * (S regA * S regB)` into matrix register `dst` while preserving all other
registers and all bits outside region `C`. -/
theorem reaches_matMul {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu0 : st.pow.u = 0) (hv0 : st.pow.v = 0) (hw0 : st.pow.w = 0)
    (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' =
        Function.update S ⟨st.pow.dst, hdst⟩
          (S ⟨st.pow.dst, hdst⟩ +
            signedOne st.pow.sign * (S ⟨st.pow.regA, hrA⟩ * S ⟨st.pow.regB, hrB⟩)) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hcfg.hin cat)
          (kmpsCfg w st' hcfg.htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B S
  obtain ⟨cat', tc', rp', hlen', htc', hout', hmat', hreach', hB'⟩ :=
    reaches_matMul_u M eS dM pM hcfg hmode ⟨hdst, hrA, hrB, hneA, hneB⟩
      (by omega) hv0 hw0 hbi0 hbj0
  exact ⟨cat', tc', rp', hlen', htc', hout',
    fun_update_of_pointwise fun r u' v' => by
      simpa only [hu0, Nat.zero_le, and_true] using hmat' r u' v',
    hreach', hB'⟩

end MatMul

end Cslib.Complexity.CatalyticStep
