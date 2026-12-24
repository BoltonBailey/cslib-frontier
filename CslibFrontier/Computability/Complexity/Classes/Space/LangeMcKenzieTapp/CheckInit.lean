/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Fence

/-!
# Reversible Blank-Tape Checking and `checkInit` / `checkInit⁻¹`

Verifies the reversible `checkInit` and `checkInit⁻¹` subroutines of `lmtTM M emptyAns` inside
fence `[-S, S]` [LangeMcKenzieTapp2000]:

1. **Specialized fence scans**: origin-to-wall, wall-to-origin, full wall-to-wall blank scan, and
   non-blank leftmost-witness scans (`lmt_scan_*`), all instantiating `lmt_scanLoop_run`.
2. **Reversible `checkBlank` / `checkBlank⁻¹`**: verifies whether data tape `i` is blank on
   `[-S, S]` (`TapeBlankOn S`) and cleanly bounces non-blank tapes straight into `invRetFalseR`.
3. **Tour entry and initial-configuration check**:
   * `lmt_enterTour_from_inv`: unwinds `invRetTrue (Fin.last k) f` to `atChild .init 0 f` at
     `c_init`.
   * `lmt_checkInit_cInit`: confirms `c_init` and lands in `atCInit f`.
   * `lmt_checkInit_ne_cInit`: bounces any non-`c_init` `.init` leaf cleanly back to
     `atChild .init 0 f`.

## Main definitions

* `Cslib.Complexity.LangeMcKenzieTapp.TapeBlankOn`: predicate that a data tape is identically
  `none` on `[-S, S]`.

## Main results

* `Cslib.Complexity.LangeMcKenzieTapp.lmt_enterTour_from_inv`
* `Cslib.Complexity.LangeMcKenzieTapp.lmt_checkInit_cInit`
* `Cslib.Complexity.LangeMcKenzieTapp.lmt_checkInit_ne_cInit`

## Implementation notes

* `ScanProps` packages the `(tape, keep, dir)` specification of a scan loop as a `Prop`-valued
  structure, allowing `lmt_checkBlank_false_generic` to unify the forward and reverse non-blank
  round trips without positional conjunction projections.
* All reachability statements use `originHeads (k + 1)` directly, keeping signatures free of
  inline `let`-bindings.

## References

* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity.LangeMcKenzieTapp

open _root_.Turing _root_.Turing.MultiTapeTM

/-- Predicate: data tape `t` is identically blank (`none`) on `[-S, S]`. -/
@[expose] def TapeBlankOn (S : ℕ) (t : ℤ → Option Bool) : Prop :=
  ∀ z : ℤ, -(S : ℤ) ≤ z → z ≤ (S : ℤ) → t z = none

/-! ### Specialized fence scans -/

section FenceScans

variable {k : ℕ} {State : Type} [Fintype State]
variable (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}

/-- Specification of a scan loop's tape, continuation predicate, and direction. -/
private structure ScanProps (id : ScanId (k + 1)) (i : Fin (k + 1))
    (keep : Option Bool → Option Bool → Bool) (dir : SignType) : Prop where
  tape : scanTape id = i
  keep_eq : scanKeep id = keep
  dir_eq : scanDir id = dir

/-- Generic fence-segment scan on tape `i` from `zStart` to `zEnd` with all other heads at `0`. -/
private theorem lmt_scan_fence_segment (S : ℕ) (id : ScanId (k + 1))
    (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool)
    (i : Fin (k + 1)) (zStart zEnd : ℤ) (len : ℕ) (hlen : 1 ≤ len)
    (htape : scanTape id = i)
    (hend_eq : zStart + (len : ℤ) * (scanDir id : ℤ) = zEnd)
    (hrange : ∀ u ≤ len, -((S + 1 : ℕ) : ℤ) ≤ zStart + (u : ℤ) * (scanDir id : ℤ) ∧
      zStart + (u : ℤ) * (scanDir id : ℤ) ≤ ((S + 1 : ℕ) : ℤ))
    (hstart : scanKeep id (fenceTape S zStart) (dTapes i zStart) = false)
    (hmid : ∀ u, 0 < u → u < len →
      scanKeep id (fenceTape S (zStart + (u : ℤ) * (scanDir id : ℤ)))
        (dTapes i (zStart + (u : ℤ) * (scanDir id : ℤ))) = true)
    (hend : scanKeep id (fenceTape S zEnd) (dTapes i zEnd) = false) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i zStart) [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i zEnd) []) := by
  have hs := lmt_scanLoop_run M emptyAns (B := S + 1) id inPos dTapes (fun _ => fenceTape S)
    (Function.update (originHeads (k + 1)) i zStart) len hlen
    (fun j hj => by
      rw [Function.update_of_ne (htape ▸ hj)]
      dsimp only [originHeads]
      omega)
    (fun u hu => by simpa only [htape, Function.update_self] using hrange u hu)
    (by simpa only [htape, Function.update_self] using hstart)
    (fun u hu1 hu2 => by simpa only [htape, Function.update_self] using hmid u hu1 hu2)
    (by simpa only [htape, Function.update_self, hend_eq] using hend)
  simpa only [htape, Function.update_self, Function.update_idem, hend_eq] using hs

/-- Scan along tape `i` from origin `0` to fence wall `±(S + 1)` under `keepFalse`. -/
private theorem lmt_scan_origin_to_wall (S : ℕ) (id : ScanId (k + 1))
    (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1))
    (zEnd : ℤ) (htape : scanTape id = i) (hkeep : scanKeep id = keepFalse)
    (hdir : (scanDir id = .neg ∧ zEnd = -((S : ℤ) + 1)) ∨
      (scanDir id = .pos ∧ zEnd = (S : ℤ) + 1)) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter id)) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i zEnd) []) := by
  have h := lmt_scan_fence_segment M emptyAns S id inPos dTapes i 0 zEnd (S + 1) (by omega) htape
    (by rcases hdir with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ <;> simp [hd])
    (fun u hu => by rcases hdir with ⟨hd, _⟩ | ⟨hd, _⟩ <;> simp [hd] <;> omega)
    (by simp [hkeep, keepFalse, fenceTape])
    (fun u hu1 hu2 => by
      simp only [hkeep, keepFalse, fenceTape]
      rcases hdir with ⟨hd, _⟩ | ⟨hd, _⟩ <;> rw [hd] <;> simp only [signType_coe_neg,
        signType_coe_pos, zero_add, mul_one, mul_neg_one] <;> split_ifs <;> first | rfl | omega)
    (by
      simp only [hkeep, keepFalse, fenceTape]
      rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> split_ifs <;> first | rfl | omega)
  rwa [Function.update_eq_self] at h

/-- Scan along tape `i` from fence wall `∓(S + 1)` back to origin `0` under `keepFalse`. -/
private theorem lmt_scan_wall_to_origin (S : ℕ) (id : ScanId (k + 1))
    (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1))
    (zStart : ℤ) (htape : scanTape id = i) (hkeep : scanKeep id = keepFalse)
    (hdir : (scanDir id = .pos ∧ zStart = -((S : ℤ) + 1)) ∨
      (scanDir id = .neg ∧ zStart = (S : ℤ) + 1)) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i zStart) [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []) := by
  have h := lmt_scan_fence_segment M emptyAns S id inPos dTapes i zStart 0 (S + 1) (by omega) htape
    (by rcases hdir with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ <;> simp [hd])
    (fun u hu => by rcases hdir with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ <;> simp [hd] <;> omega)
    (by
      simp only [hkeep, keepFalse, fenceTape]
      rcases hdir with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> split_ifs <;> first | rfl | omega)
    (fun u hu1 hu2 => by
      simp only [hkeep, keepFalse, fenceTape]
      rcases hdir with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ <;> rw [hd] <;> simp only [signType_coe_neg,
        signType_coe_pos, mul_one, mul_neg_one] <;> split_ifs <;> first | rfl | omega)
    (by simp [hkeep, keepFalse, fenceTape])
  rwa [Function.update_eq_self] at h

/-- Full wall-to-wall blank-tape scan on `[-S, S]` under `keepInBlank`. -/
private theorem lmt_scan_wall_to_wall_blank (S : ℕ) (id : ScanId (k + 1))
    (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1))
    (zStart zEnd : ℤ) (htape : scanTape id = i) (hkeep : scanKeep id = keepInBlank)
    (hdir : (scanDir id = .pos ∧ zStart = -((S : ℤ) + 1) ∧ zEnd = (S : ℤ) + 1) ∨
      (scanDir id = .neg ∧ zStart = (S : ℤ) + 1 ∧ zEnd = -((S : ℤ) + 1)))
    (hbl : TapeBlankOn S (dTapes i)) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i zStart) [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i zEnd) []) :=
  lmt_scan_fence_segment M emptyAns S id inPos dTapes i zStart zEnd (2 * S + 2) (by omega) htape
    (by rcases hdir with ⟨hd, rfl, rfl⟩ | ⟨hd, rfl, rfl⟩ <;> simp [hd] <;> omega)
    (fun u hu => by rcases hdir with ⟨hd, rfl, _⟩ | ⟨hd, rfl, _⟩ <;> simp [hd] <;> omega)
    (by
      simp only [hkeep, keepInBlank, fenceTape]
      rcases hdir with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> split_ifs <;> first | rfl | omega)
    (fun u hu1 hu2 => by
      have hbd : -(S : ℤ) ≤ zStart + (u : ℤ) * (scanDir id : ℤ) ∧
          zStart + (u : ℤ) * (scanDir id : ℤ) ≤ (S : ℤ) := by
        rcases hdir with ⟨hd, rfl, _⟩ | ⟨hd, rfl, _⟩ <;> rw [hd] <;>
          simp only [signType_coe_pos, signType_coe_neg] <;> omega
      simp only [hkeep, keepInBlank, hbl _ hbd.1 hbd.2, fenceTape]
      split_ifs <;> rfl)
    (by
      simp only [hkeep, keepInBlank, fenceTape]
      rcases hdir with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> split_ifs <;> first | rfl | omega)

/-- Leftmost non-blank cell offset in `[0, 2 * S]` when `¬ TapeBlankOn S t`. -/
private theorem lmt_nonblank_witness (S : ℕ) (t : ℤ → Option Bool) (hnbl : ¬ TapeBlankOn S t) :
    ∃ u0 : ℕ, u0 ≤ 2 * S ∧ t (-(S : ℤ) + (u0 : ℤ)) ≠ none ∧
      ∀ u < u0, t (-(S : ℤ) + (u : ℤ)) = none := by
  classical
  have hex : ∃ u : ℕ, u ≤ 2 * S ∧ t (-(S : ℤ) + (u : ℤ)) ≠ none := by
    by_contra hno
    apply hnbl
    intro z hz1 hz2
    by_contra hne
    have hidx : -(S : ℤ) + ((z + S).toNat : ℤ) = z := by omega
    exact hno ⟨(z + (S : ℤ)).toNat, by omega, by rwa [hidx]⟩
  obtain ⟨hu0_le, hu0_ne⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hu0_le, hu0_ne, fun u hu => ?_⟩
  by_contra hne
  exact Nat.find_min hex hu ⟨by omega, hne⟩

/-- Scan right from left wall `-(S + 1)` to leftmost non-blank cell `zStar = -S + u0`. -/
private theorem lmt_scan_wallL_to_zStar (S : ℕ) (id : ScanId (k + 1))
    (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1))
    (u0 : ℕ) (htape : scanTape id = i) (hkeep : scanKeep id = keepInBlank)
    (hdir : scanDir id = .pos) (hu0_le : u0 ≤ 2 * S)
    (hu0_ne : dTapes i (-(S : ℤ) + (u0 : ℤ)) ≠ none)
    (hu0_min : ∀ u < u0, dTapes i (-(S : ℤ) + (u : ℤ)) = none) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i (-((S : ℤ) + 1))) [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i (-(S : ℤ) + (u0 : ℤ))) []) :=
  lmt_scan_fence_segment M emptyAns S id inPos dTapes i (-((S : ℤ) + 1)) (-(S : ℤ) + (u0 : ℤ))
    (u0 + 1) (by omega) htape
    (by
      simp only [hdir, signType_coe_pos]
      omega)
    (fun u hu => by
      simp only [hdir, signType_coe_pos]
      omega)
    (by
      simp only [hkeep, keepInBlank, fenceTape]
      split_ifs <;> first | rfl | omega)
    (fun u hu1 hu2 => by
      have hd_none : dTapes i (-((S : ℤ) + 1) + (u : ℤ) * (scanDir id : ℤ)) = none := by
        have hprev := hu0_min (u - 1) (by omega)
        have hidx : -(S : ℤ) + ((u - 1 : ℕ) : ℤ) =
            -((S : ℤ) + 1) + (u : ℤ) * (scanDir id : ℤ) := by
          simp only [hdir, signType_coe_pos]
          omega
        rwa [hidx] at hprev
      rw [hkeep, hd_none]
      simp only [keepInBlank, hdir, signType_coe_pos, fenceTape]
      split_ifs <;> first | rfl | omega)
    (by
      simp only [hkeep, keepInBlank]
      cases hdt : dTapes i (-(S : ℤ) + (u0 : ℤ)) with
      | none => exact absurd hdt hu0_ne
      | some _ => simp)

/-- Scan left from leftmost non-blank cell `zStar = -S + u0` back to left wall `-(S + 1)`. -/
private theorem lmt_scan_zStar_to_wallL (S : ℕ) (id : ScanId (k + 1))
    (inPos : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1))
    (u0 : ℕ) (htape : scanTape id = i) (hkeep : scanKeep id = keepInBlank)
    (hdir : scanDir id = .neg) (hu0_le : u0 ≤ 2 * S)
    (hu0_ne : dTapes i (-(S : ℤ) + (u0 : ℤ)) ≠ none)
    (hu0_min : ∀ u < u0, dTapes i (-(S : ℤ) + (u : ℤ)) = none) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i (-(S : ℤ) + (u0 : ℤ))) [])
      (lmtCfg M (some (scanExit M id)) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i (-((S : ℤ) + 1))) []) :=
  lmt_scan_fence_segment M emptyAns S id inPos dTapes i (-(S : ℤ) + (u0 : ℤ)) (-((S : ℤ) + 1))
    (u0 + 1) (by omega) htape
    (by
      simp only [hdir, signType_coe_neg]
      omega)
    (fun u hu => by
      simp only [hdir, signType_coe_neg]
      omega)
    (by
      simp only [hkeep, keepInBlank]
      cases hdt : dTapes i (-(S : ℤ) + (u0 : ℤ)) with
      | none => exact absurd hdt hu0_ne
      | some _ => simp)
    (fun u hu1 hu2 => by
      have hd_none : dTapes i (-(S : ℤ) + (u0 : ℤ) + (u : ℤ) * (scanDir id : ℤ)) = none := by
        have hprev := hu0_min (u0 - u) (by omega)
        have hidx : -(S : ℤ) + ((u0 - u : ℕ) : ℤ) =
            -(S : ℤ) + (u0 : ℤ) + (u : ℤ) * (scanDir id : ℤ) := by
          simp only [hdir, signType_coe_neg]
          omega
        rwa [hidx] at hprev
      rw [hkeep, hd_none]
      simp only [keepInBlank, hdir, signType_coe_neg, fenceTape]
      split_ifs <;> first | rfl | omega)
    (by
      simp only [hkeep, keepInBlank, fenceTape]
      split_ifs <;> first | rfl | omega)

end FenceScans

/-! ### Reversible `checkBlank` and `checkInit` subroutines -/

section CheckInitSubroutines

variable {k : ℕ} {State : Type} [Fintype State]
variable (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}

/-- Single-step marker branch for `cbSplitIn` / `invMergeT` / `invMergeF` at position `z` on tape
`i`. -/
private theorem lmt_checkBlank_branch_step (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1)) (z : ℤ)
    (hz : -((S + 1 : ℕ) : ℤ) ≤ z ∧ z ≤ ((S + 1 : ℕ) : ℤ))
    (q qT qF : LmtState (k + 1) State M)
    (hq : ∀ inp w, lmtTr M emptyAns q inp w =
      if (wMark w i).isNone then noopAct (some qT) else noopAct (some qF))
    (isNone : Bool) (hm : (fenceTape S z).isNone = isNone)
    (hne : (if isNone then qT else qF) ≠ .boot := by simp) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some q) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i z) [])
      (lmtCfg M (some (if isNone then qT else qF)) inPos dTapes (fun _ => fenceTape S)
        (Function.update (originHeads (k + 1)) i z) []) := by
  let h0 : Fin (k + 1) → ℤ := originHeads (k + 1)
  have hir : InRange (S + 1)
      (lmtCfg M (some q) inPos dTapes (fun _ => fenceTape S) (Function.update h0 i z) []) :=
    inRange_lmtCfg fun j => by
      by_cases hj : j = i
      · subst hj
        simpa only [Function.update_self] using hz
      · rw [Function.update_of_ne hj]
        dsimp only [h0, originHeads]
        omega
  refine lmt_reaches_noop M emptyAns hir ?_ hne
  rw [hq, lmtCfg_wMark, Function.update_self, hm]
  cases isNone <;> rfl

/-- Generic `checkBlank` round-trip when tape `i` has a non-blank cell on `[-S, S]`, covering
both forward (`cbGoL → invRetFalseR`) and reverse (`invRetFalseR → scanExit (.invGoR i f)`). -/
private theorem lmt_checkBlank_false_generic (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1))
    (goId scanId retLId retRId : ScanId (k + 1)) (midSt midOtherSt : LmtState (k + 1) State M)
    (hgo : ScanProps goId i keepFalse .neg) (hgo_exit : scanExit M goId = .scanEnter scanId)
    (hscan : ScanProps scanId i keepInBlank .pos) (hscan_exit : scanExit M scanId = midSt)
    (hmid : ∀ inp w, lmtTr M emptyAns midSt inp w =
      if (wMark w i).isNone then noopAct (some midOtherSt) else noopAct (some (.scanEnter retLId)))
    (hretL : ScanProps retLId i keepInBlank .neg)
    (hretL_exit : scanExit M retLId = .scanEnter retRId)
    (hretR : ScanProps retRId i keepFalse .pos)
    (hnbl : ¬ TapeBlankOn S (dTapes i)) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter goId)) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (scanExit M retRId)) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []) := by
  obtain ⟨u0, hu0_le, hu0_ne, hu0_min⟩ := lmt_nonblank_witness S (dTapes i) hnbl
  let zStar : ℤ := -(S : ℤ) + (u0 : ℤ)
  have hs1 := lmt_scan_origin_to_wall M emptyAns S goId inPos dTapes i (-((S : ℤ) + 1))
    hgo.tape hgo.keep_eq (Or.inl ⟨hgo.dir_eq, rfl⟩)
  rw [hgo_exit] at hs1
  have hs2 := lmt_scan_wallL_to_zStar M emptyAns S scanId inPos dTapes i u0
    hscan.tape hscan.keep_eq hscan.dir_eq hu0_le hu0_ne hu0_min
  rw [hscan_exit] at hs2
  have hs3 := lmt_checkBlank_branch_step M emptyAns S inPos dTapes i zStar (by
      dsimp [zStar]
      omega)
    midSt midOtherSt (.scanEnter retLId) hmid false (by
      simp only [fenceTape, zStar]
      split_ifs <;> first | rfl | omega)
  have hs4 := lmt_scan_zStar_to_wallL M emptyAns S retLId inPos dTapes i u0
    hretL.tape hretL.keep_eq hretL.dir_eq hu0_le hu0_ne hu0_min
  rw [hretL_exit] at hs4
  have hs5 := lmt_scan_wall_to_origin M emptyAns S retRId inPos dTapes i (-((S : ℤ) + 1))
    hretR.tape hretR.keep_eq (Or.inl ⟨hretR.dir_eq, rfl⟩)
  exact (((hs1.trans hs2).trans hs3).trans hs4).trans hs5

private theorem lmt_checkBlank_fwd_true (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1)) (f : Option Bool)
    (hbl : TapeBlankOn S (dTapes i)) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter (.cbGoL i f))) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (scanExit M (.cbRetTrue i f))) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []) := by
  have h1 := lmt_scan_origin_to_wall M emptyAns S (.cbGoL i f) inPos dTapes i (-((S : ℤ) + 1))
    rfl rfl (Or.inl ⟨rfl, rfl⟩)
  have h2 := lmt_scan_wall_to_wall_blank M emptyAns S (.cbScanR i f) inPos dTapes i
    (-((S : ℤ) + 1)) ((S : ℤ) + 1) rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩) hbl
  have h3 := lmt_checkBlank_branch_step M emptyAns S inPos dTapes i ((S : ℤ) + 1) (by omega)
    (.cbSplitIn i f) (.scanEnter (.cbRetTrue i f)) (.scanEnter (.cbRetFalseL i f)) (fun _ _ => rfl)
    true (by
      simp only [fenceTape]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl)
  have h4 := lmt_scan_wall_to_origin M emptyAns S (.cbRetTrue i f) inPos dTapes i ((S : ℤ) + 1)
    rfl rfl (Or.inr ⟨rfl, rfl⟩)
  exact ((h1.trans h2).trans h3).trans h4

/-- Forward `checkBlank` on tape `i` when tape `i` has a non-blank cell on `[-S, S]`, bouncing
directly into `invRetFalseR i f`. -/
private theorem lmt_checkBlank_fwd_false (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1)) (f : Option Bool)
    (hnbl : ¬ TapeBlankOn S (dTapes i)) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter (.cbGoL i f))) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (.scanEnter (.invRetFalseR i f))) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []) :=
  lmt_checkBlank_false_generic M emptyAns S inPos dTapes i (.cbGoL i f) (.cbScanR i f)
    (.cbRetFalseL i f) (.cbRetFalseR i f) (.cbSplitIn i f) (.scanEnter (.cbRetTrue i f))
    ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl (fun _ _ => rfl) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩
    hnbl

/-- Reverse `checkBlank⁻¹` on tape `i` from `invRetTrue` when blank, exiting at
`scanExit M (.invGoR i f)`. -/
private theorem lmt_checkBlank_inv_true (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1)) (f : Option Bool)
    (hbl : TapeBlankOn S (dTapes i)) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter (.invRetTrue i f))) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (scanExit M (.invGoR i f))) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []) := by
  have h1 := lmt_scan_origin_to_wall M emptyAns S (.invRetTrue i f) inPos dTapes i ((S : ℤ) + 1)
    rfl rfl (Or.inr ⟨rfl, rfl⟩)
  have h2 := lmt_checkBlank_branch_step M emptyAns S inPos dTapes i ((S : ℤ) + 1) (by omega)
    (.invMergeT i f) (.scanEnter (.invScanL i f)) (.scanEnter (.cbRetTrue i f)) (fun _ _ => rfl)
    true (by
      simp only [fenceTape]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl)
  have h3 := lmt_scan_wall_to_wall_blank M emptyAns S (.invScanL i f) inPos dTapes i
    ((S : ℤ) + 1) (-((S : ℤ) + 1)) rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩) hbl
  have h4 := lmt_scan_wall_to_origin M emptyAns S (.invGoR i f) inPos dTapes i (-((S : ℤ) + 1))
    rfl rfl (Or.inl ⟨rfl, rfl⟩)
  exact ((h1.trans h2).trans h3).trans h4

private theorem lmt_checkBlank_inv_false (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (i : Fin (k + 1)) (f : Option Bool)
    (hnbl : ¬ TapeBlankOn S (dTapes i)) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter (.invRetFalseR i f))) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (scanExit M (.invGoR i f))) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []) :=
  lmt_checkBlank_false_generic M emptyAns S inPos dTapes i (.invRetFalseR i f) (.invRetFalseL i f)
    (.invScanL i f) (.invGoR i f) (.invMergeF i f) (.scanEnter (.cbRetFalseL i f))
    ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl (fun _ _ => rfl) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩
    hnbl

private theorem moveInputPos_pred_succ {m : ℕ} (inPos pPrev : Fin (m + 2))
    (hp : pPrev.val + 1 = inPos.val) :
    moveInputPos inPos (-1 : SignType) = pPrev ∧ moveInputPos pPrev (1 : SignType) = inPos :=
  ⟨Fin.ext (by
    simp only [val_moveInputPos_neg]
    omega),
   Fin.ext (by
    have := inPos.isLt
    simp only [val_moveInputPos_pos]
    omega)⟩

private theorem inRange_origin (S : ℕ) (st : Option (LmtState (k + 1) State M))
    (p : Fin (input.length + 2)) (dTapes : Fin (k + 1) → ℤ → Option Bool) :
    InRange (S + 1)
      (lmtCfg M st p dTapes (fun _ => fenceTape S) (originHeads (k + 1)) []) :=
  inRange_lmtCfg fun _ => by
    dsimp only [originHeads]
    omega

private theorem lmt_reaches_origin_inStep (S : ℕ) {q q' : LmtState (k + 1) State M}
    {p p' : Fin (input.length + 2)} {dIn : SignType} (dTapes : Fin (k + 1) → ℤ → Option Bool)
    (htr : lmtTr M emptyAns q (lmtCfg M (some q) p dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []).inputSymbol
      (lmtCfg M (some q) p dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []).workTapeSymbols = lockstepMoveAct dIn (fun _ => 0) (some q'))
    (hp : moveInputPos p dIn = p') (hne : q' ≠ .boot := by simp) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some q) p dTapes (fun _ => fenceTape S) (originHeads (k + 1)) [])
      (lmtCfg M (some q') p' dTapes (fun _ => fenceTape S) (originHeads (k + 1)) []) :=
  lmt_reaches_lockstep M emptyAns (inRange_origin M S _ _ _) (inRange_origin M S _ _ _) htr hp
    (by simp) hne

/-- Forward `checkBlank` sweep across tapes `0, …, n - 1` when all are blank on `[-S, S]`. -/
private theorem lmt_checkBlank_fwd_prefix (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool) :
    ∀ n ≤ k + 1, (∀ m < n, (hm : m < k + 1) → TapeBlankOn S (dTapes ⟨m, hm⟩)) →
      ReachesWithin M emptyAns (S + 1)
        (lmtCfg M (some (.scanEnter (.cbGoL 0 f))) inPos dTapes (fun _ => fenceTape S)
          (originHeads (k + 1)) [])
        (lmtCfg M (some (if h : n < k + 1 then .scanEnter (.cbGoL ⟨n, h⟩ f) else .atCInit f))
          inPos dTapes (fun _ => fenceTape S) (originHeads (k + 1)) []) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    rw [dite_eq_left (Nat.zero_lt_succ k)]
    exact ReachesWithin.refl (inRange_origin M S _ _ _)
  | succ n ih =>
    intro hn hbl
    have hlt : n < k + 1 := by omega
    have hprev := ih (by omega) fun m hm => hbl m (by omega)
    rw [dite_eq_left hlt] at hprev
    exact hprev.trans
      (lmt_checkBlank_fwd_true M emptyAns S inPos dTapes ⟨n, hlt⟩ f
        (hbl n (Nat.lt_succ_self n) hlt))

/-- Reverse `checkBlank⁻¹` sweep across tapes `n - 1, …, 0` when all are blank on `[-S, S]`. -/
private theorem lmt_checkBlank_inv_prefix (S : ℕ) (inPos : Fin (input.length + 2))
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool) :
    ∀ (n : ℕ) (hn : n ≤ k + 1),
      (∀ m < n, (hm : m < k + 1) → TapeBlankOn S (dTapes ⟨m, hm⟩)) →
      ReachesWithin M emptyAns (S + 1)
        (lmtCfg M (some (if h : 0 < n then .scanEnter (.invRetTrue ⟨n - 1, by omega⟩ f)
            else .inv1StepL f))
          inPos dTapes (fun _ => fenceTape S) (originHeads (k + 1)) [])
        (lmtCfg M (some (.inv1StepL f)) inPos dTapes (fun _ => fenceTape S)
          (originHeads (k + 1)) []) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    rw [dite_eq_right (lt_irrefl 0)]
    exact ReachesWithin.refl (inRange_origin M S _ _ _)
  | succ n ih =>
    intro hn hbl
    rw [dite_eq_left (Nat.succ_pos n)]
    have hstep := lmt_checkBlank_inv_true M emptyAns S inPos dTapes ⟨n, by omega⟩ f
      (hbl n (Nat.lt_succ_self n) (by omega))
    simp only [scanExit] at hstep
    exact hstep.trans (ih (by omega) fun m hm => hbl m (by omega))

private theorem lmt_chk1BackUp_to_upInit (S : ℕ) (inPos pPrev : Fin (input.length + 2))
    (hp : pPrev.val + 1 = inPos.val) (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.chk1BackUp f)) pPrev dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (.atChild .init (initZeroIdx M) f)) inPos dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []) := by
  have hs3 := lmt_reaches_origin_inStep M emptyAns S dTapes
    (q := .chk1BackUp f) (q' := .inv0 f) rfl (moveInputPos_pred_succ inPos pPrev hp).2
  have hs4 := lmt_reaches_noop M emptyAns (q := .inv0 f)
    (q' := .atChild .init (initZeroIdx M) f) (inRange_origin M S _ inPos dTapes) (by
      dsimp only [lmtTr]
      simp [atOriginBool, fenceTape])
  exact hs3.trans hs4

/-- Unwinding `inv1StepL → inv1Test → chk1BackUp → inv0 → atChild .init 0 f` at `inPos = 1`
and `heads = 0`. -/
private theorem lmt_inv_exit_to_upInit (hne : 1 ≤ input.length) (S : ℕ)
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.inv1StepL f)) (initInputPos hne) dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (.atChild .init (initZeroIdx M) f)) (initInputPos hne) dTapes
        (fun _ => fenceTape S) (originHeads (k + 1)) []) := by
  let p1 : Fin (input.length + 2) := initInputPos hne
  let p0 : Fin (input.length + 2) := ⟨0, by omega⟩
  have hs1 := lmt_reaches_origin_inStep M emptyAns S dTapes
    (q := .inv1StepL f) (q' := .inv1Test f) rfl (moveInputPos_pred_succ p1 p0 rfl).1
  have hs2 := lmt_reaches_noop M emptyAns (q := .inv1Test f) (q' := .chk1BackUp f)
    (inRange_origin M S _ p0 dTapes) (by
      dsimp only [lmtTr]
      rw [inputSymbol_eq_none_of_boundary (Or.inl rfl)]
      rfl)
  exact (hs1.trans hs2).trans (lmt_chk1BackUp_to_upInit M emptyAns S p1 p0 rfl dTapes f)

/-- Unwinding `invRetTrue (Fin.last k)` all the way to `atChild .init 0 f` when every tape is blank
on `[-S, S]`, `inPos = 1`, and `heads = 0`. -/
theorem lmt_enterTour_from_inv (hne : 1 ≤ input.length) (S : ℕ)
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool)
    (hbl : ∀ i : Fin (k + 1), TapeBlankOn S (dTapes i)) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) f))) (initInputPos hne) dTapes
        (fun _ => fenceTape S) (originHeads (k + 1)) [])
      (lmtCfg M (some (.atChild .init (initZeroIdx M) f)) (initInputPos hne) dTapes
        (fun _ => fenceTape S) (originHeads (k + 1)) []) := by
  have hdown := lmt_checkBlank_inv_prefix M emptyAns S (initInputPos hne) dTapes f (k + 1) le_rfl
    (fun _ _ _ => hbl _)
  rw [dite_eq_left (Nat.succ_pos k)] at hdown
  exact hdown.trans (lmt_inv_exit_to_upInit M emptyAns hne S dTapes f)

/-- First two steps of `checkInit` at origin `heads = 0`: `chk0 f → chk1StepL f → chk1Test f`
at `pPrev` (`pPrev + 1 = inPos`). -/
private theorem lmt_chk0_to_chk1Test (S : ℕ) (inPos pPrev : Fin (input.length + 2))
    (hp : pPrev.val + 1 = inPos.val) (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.chk0 f)) inPos dTapes (fun _ => fenceTape S) (originHeads (k + 1)) [])
      (lmtCfg M (some (.chk1Test f)) pPrev dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []) := by
  have hc0 := lmt_reaches_noop M emptyAns (q := .chk0 f) (q' := .chk1StepL f)
    (inRange_origin M S _ inPos dTapes) (by
      dsimp only [lmtTr]
      simp [atOriginBool, fenceTape])
  have hc1 := lmt_reaches_origin_inStep M emptyAns S dTapes
    (q := .chk1StepL f) (q' := .chk1Test f) rfl (moveInputPos_pred_succ inPos pPrev hp).1
  exact hc0.trans hc1

/-- Entry prefix of `checkInit` when `heads = 0` and `inPos = 1`: reaches `scanEnter (.cbGoL 0 f)`.
-/
private theorem lmt_chk0_to_cbGoL0 (hne : 1 ≤ input.length) (S : ℕ)
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.chk0 f)) (initInputPos hne) dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (.scanEnter (.cbGoL 0 f))) (initInputPos hne) dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []) := by
  let p1 : Fin (input.length + 2) := initInputPos hne
  let p0 : Fin (input.length + 2) := ⟨0, by omega⟩
  have h01 := lmt_chk0_to_chk1Test M emptyAns S p1 p0 rfl dTapes f
  have hc2 := lmt_reaches_noop M emptyAns (q := .chk1Test f) (q' := .chk1BackTrue f)
    (inRange_origin M S _ p0 dTapes) (by
      dsimp only [lmtTr]
      rw [inputSymbol_eq_none_of_boundary (Or.inl rfl)]
      rfl)
  have hc3 := lmt_reaches_origin_inStep M emptyAns S dTapes
    (q := .chk1BackTrue f) (q' := .scanEnter (.cbGoL 0 f)) rfl
    (moveInputPos_pred_succ p1 p0 rfl).2
  exact (h01.trans hc2).trans hc3

/-- `checkInit` at `c_init` (`inPos = 1`, `heads = 0`, all tapes blank on `[-S, S]`): lands cleanly
in `atCInit f`. -/
theorem lmt_checkInit_cInit (hne : 1 ≤ input.length) (S : ℕ)
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (f : Option Bool)
    (hbl : ∀ i : Fin (k + 1), TapeBlankOn S (dTapes i)) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.chk0 f)) (initInputPos hne) dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) [])
      (lmtCfg M (some (.atCInit f)) (initInputPos hne) dTapes (fun _ => fenceTape S)
        (originHeads (k + 1)) []) := by
  have hall := lmt_checkBlank_fwd_prefix M emptyAns S (initInputPos hne) dTapes f (k + 1) le_rfl
    (fun _ _ _ => hbl _)
  rw [dite_eq_right (lt_irrefl _)] at hall
  exact (lmt_chk0_to_cbGoL0 M emptyAns hne S dTapes f).trans hall

/-- `checkInit` at any non-`c_init` `.init` leaf (`heads ≠ 0 ∨ inPos ≠ 1 ∨ ∃ i, ¬ TapeBlankOn S`):
bounces cleanly via `checkInit⁻¹` straight into `atChild .init 0 f`. -/
theorem lmt_checkInit_ne_cInit (S : ℕ) (inPos : Fin (input.length + 2))
    (hin_lo : 1 ≤ inPos.val) (hin_hi : inPos.val ≤ input.length)
    (dTapes : Fin (k + 1) → ℤ → Option Bool) (heads : Fin (k + 1) → ℤ) (f : Option Bool)
    (hheads_in : ∀ i : Fin (k + 1), -(S : ℤ) ≤ heads i ∧ heads i ≤ (S : ℤ))
    (hnot_init : ¬ (heads = originHeads (k + 1) ∧ inPos.val = 1 ∧
      ∀ i : Fin (k + 1), TapeBlankOn S (dTapes i))) :
    ReachesWithin M emptyAns (S + 1)
      (lmtCfg M (some (.chk0 f)) inPos dTapes (fun _ => fenceTape S) heads [])
      (lmtCfg M (some (.atChild .init (initZeroIdx M) f)) inPos dTapes
        (fun _ => fenceTape S) heads []) := by
  classical
  have hne : 1 ≤ input.length := hin_lo.trans hin_hi
  let mF : Fin (k + 1) → ℤ → Option Bool := fun _ => fenceTape S
  have hir_h (st : Option (LmtState (k + 1) State M)) (p : Fin (input.length + 2)) :
      InRange (S + 1) (lmtCfg M st p dTapes mF heads []) :=
    inRange_lmtCfg fun i => by
      obtain ⟨h1, h2⟩ := hheads_in i
      omega
  by_cases hor : heads = originHeads (k + 1)
  · subst hor
    by_cases hp1 : inPos.val = 1
    · obtain rfl : inPos = initInputPos hne := Fin.ext hp1
      have hex_nb : ∃ n : ℕ, ∃ hn : n < k + 1, ¬ TapeBlankOn S (dTapes ⟨n, hn⟩) := by
        by_contra hno
        exact hnot_init ⟨rfl, rfl, fun i => by_contra fun hnb => hno ⟨i.val, i.isLt, hnb⟩⟩
      let n0 := Nat.find hex_nb
      obtain ⟨hn0_lt, hn0_nb⟩ := Nat.find_spec hex_nb
      have hn0_min : ∀ n < n0, (hn : n < k + 1) → TapeBlankOn S (dTapes ⟨n, hn⟩) := fun n hn hlt =>
        by_contra fun hnb => Nat.find_min hex_nb hn ⟨hlt, hnb⟩
      have hup := lmt_checkBlank_fwd_prefix M emptyAns S (initInputPos hne) dTapes f n0
        (by omega) hn0_min
      rw [dite_eq_left hn0_lt] at hup
      have hdown := lmt_checkBlank_inv_prefix M emptyAns S (initInputPos hne) dTapes f n0
        (by omega) hn0_min
      exact (((((lmt_chk0_to_cbGoL0 M emptyAns hne S dTapes f).trans hup).trans
        (lmt_checkBlank_fwd_false M emptyAns S (initInputPos hne) dTapes ⟨n0, hn0_lt⟩ f
          hn0_nb)).trans
        (lmt_checkBlank_inv_false M emptyAns S (initInputPos hne) dTapes ⟨n0, hn0_lt⟩ f
          hn0_nb)).trans
        hdown).trans (lmt_inv_exit_to_upInit M emptyAns hne S dTapes f)
    · have hin_lt := inPos.isLt
      let pPrev : Fin (input.length + 2) := ⟨inPos.val - 1, by omega⟩
      have hpPrev : pPrev.val + 1 = inPos.val := by
        dsimp only [pPrev]
        omega
      have hc2 := lmt_reaches_noop M emptyAns (q := .chk1Test f) (q' := .chk1BackUp f)
        (hir_h _ pPrev) (by
          dsimp only [lmtTr]
          have hin : (lmtCfg M (some (.chk1Test f)) pPrev dTapes mF
              (originHeads (k + 1)) []).inputSymbol = some (input[inPos.val - 2]'(by omega)) :=
            inputSymbolInner (cfg := lmtCfg M (some (.chk1Test f)) pPrev dTapes mF
              (originHeads (k + 1)) []) (inPos.val - 2) (by
                dsimp only [lmtCfg, pPrev]
                omega) (by omega)
          rw [hin]
          rfl)
      exact ((lmt_chk0_to_chk1Test M emptyAns S inPos pPrev hpPrev dTapes f).trans hc2).trans
        (lmt_chk1BackUp_to_upInit M emptyAns S inPos pPrev hpPrev dTapes f)
  · refine lmt_reaches_noop M emptyAns (hir_h _ _) ?_
    dsimp only [lmtTr]
    have hnot_or : atOriginBool
        (lmtCfg M (some (.chk0 f)) inPos dTapes mF heads []).workTapeSymbols = false := by
      simp only [atOriginBool, decide_eq_false_iff_not, not_forall, lmtCfg_wMark, mF]
      have ⟨i, hi⟩ : ∃ i, heads i ≠ 0 :=
        by_contra fun hno => hor (funext fun i => by_contra fun h => hno ⟨i, h⟩)
      refine ⟨i, ?_⟩
      simp only [fenceTape, ite_eq_right hi]
      split_ifs <;> decide
    rw [hnot_or, ite_eq_right (by decide)]

end CheckInitSubroutines

end Cslib.Complexity.LangeMcKenzieTapp
