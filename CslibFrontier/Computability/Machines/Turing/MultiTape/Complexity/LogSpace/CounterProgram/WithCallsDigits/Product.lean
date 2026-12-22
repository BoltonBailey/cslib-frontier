/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.ProductBand

/-!
# The product of signed-digit streams as a digit procedure

The body `prodBody pl dx dy` computes the digit at the place `t` of a signed-digit stream of the
product `streamVal x * streamVal y` of two signed-digit streams given as digit procedures at the
indices `dx` and `dy` (`Cslib.SignedDigitStream.mulApprox`). It is proved in any program whose
body at its index is `prodBody pl dx dy`, assuming the digit procedures at `dx` and `dy`.

It follows `Cslib.SignedDigitStream.mulResidue_eq_mulApprox_emod`: `mulRes` folds the band sums
of `ProductBand` from the band `maxBand t - 1` down to band `0`, keeping the residue
`Cslib.SignedDigitStream.bandFoldMod` modulo `2 ^ (bandMargin k + 4)`, which gives
`mulApprox x y t % 16`. Run at the places `t` and `t - 1`, `decodeExpr` turns the two residues
into the difference digit. The budget stays `D * t + const` as in `ProductBand`.

## Main results

* `bandsLoop_runs`: the band fold computes `bandFoldMod`.
* `prodBody_digitProc`: the product as a digit procedure, with budget
  `D * t + (b + 16 * D + 2000)` for `8 ≤ D`.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM Finset

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### Halving -/

/-- Divide the residue `A` (local register `6`) by `2 ^ e`, counting down `e`. -/
@[expose] def halfLoop : Stmt :=
  .loop (.const 0) (.reg 5) (.seq (.assign 6 (.div (.reg 6) (.const 2)))
    (.assign 5 (.sub (.reg 5) (.const 1))))

private theorem halfLoop_runs {g : List ℕ} {B N : ℕ} {f : Frame}
    (hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (g, f'.regs))
    (hf : ∀ u ∈ f.regs, u < 2 ^ B) :
    P.Runs w W G halfLoop (g, f.regs) N (g, { f with A := f.A / 2 ^ f.e, e := 0 }.regs) := by
  simp only [Frame.forall_mem_regs] at hf
  have hle : ∀ j, f.A / 2 ^ j ≤ f.A := fun j => Nat.div_le_self _ _
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G) (a := .const 0) (b := .reg 5)
    (s := .seq (.assign 6 (.div (.reg 6) (.const 2))) (.assign 5 (.sub (.reg 5) (.const 1))))
    (N := N) (n := f.e) (fun j => (g, { f with A := f.A / 2 ^ j, e := f.e - j }.regs))
    (fun j hj => by simp [-List.getD_eq_getElem?_getD]; omega)
    (by simp [-List.getD_eq_getElem?_getD])
    (hF _ (by have := hle f.e; frame_bound))
    (fun j hj => by
      have h₁ := hle j
      have h₂ := hle (j + 1)
      exact .seq (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with A := f.A / 2 ^ (j + 1), e := f.e - j } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, pow_succ, Nat.div_div_eq_div_mul]))
        (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with A := f.A / 2 ^ (j + 1), e := f.e - (j + 1) } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, Nat.sub_sub])))
  simpa [halfLoop] using h

/-! ### One band -/

private theorem bandStart_eq (k : ℕ) : bandStart k = 2 ^ (k - 1) * (1 - (1 - k)) := by
  cases k <;> simp [bandStart]

private theorem bandEnd_eq (k : ℕ) : bandEnd k = 2 * bandStart k + (1 - k) := by
  cases k <;> simp [bandStart, bandEnd, pow_succ]; ring

private theorem succ_le_bandStart_add (k : ℕ) : k + 1 ≤ bandStart k + 64 := by
  cases k with
  | zero => simp
  | succ k => have := (Nat.lt_two_pow_self (n := k)); simp only [bandStart]; omega

/-- The registers after band `k`: the residue `A` of the band fold, the margin, the modulus and
the bound of the offsets of band `k`, and the band counter `k`. -/
@[expose] def bandFrame (t k aux A : ℕ) : Frame where
  r0 := 0
  c1 := 0
  c2 := 0
  T := 0
  m := bandEnd k
  e := 0
  A := A
  M := 2 ^ (bandMargin k + 4)
  P := 1
  h := bandMargin k
  E := min (bandMargin k + 4) (t + bandMargin k + 1)
  be := bandEnd k
  kk := k
  aux := aux

/-- Set up band `k = kk - 1`: its start `bandStart k` and end, its margin, the residue shifted from
the margin of the band above, the modulus `2 ^ (bandMargin k + 4)` and the bound of the offsets. -/
@[expose] def bandSetup (pl : ℕ) : Stmt :=
  .seq (.assign 4 (.const 1)) <| .seq (.assign 5 (.sub (.reg 12) (.const 2))) <|
  .seq (dblLoop 4) <|
  .seq (.assign 4
    (.mul (.reg 4) (.sub (.const 1) (.sub (.const 1) (.sub (.reg 12) (.const 1)))))) <|
  .seq (.assign 11
    (.add (.mul (.const 2) (.reg 4)) (.sub (.const 1) (.sub (.reg 12) (.const 1))))) <|
  .seq (.assign 3 (.add (.const 16) (.div (.reg 4) (.const 4)))) <|
  .seq (.assign 5 (.sub (.reg 9) (.reg 3))) <| .seq halfLoop <| .seq (.assign 9 (.reg 3)) <|
  .seq (.assign 3 (.const 0)) <| .seq (.assign 7 (.const 1)) <|
  .seq (.assign 5 (.add (.reg 9) (.const 4))) <| .seq (dblLoop 7) <| .seq (.load 0 pl) <|
  .seq (.assign 10 (.sub (.add (.reg 9) (.const 4))
    (.sub (.add (.reg 9) (.const 4)) (.add (.add (.reg 0) (.reg 9)) (.const 1))))) <|
  .seq (.assign 0 (.const 0)) (.assign 8 (.const 1))

/-- One band: set it up, add its band sum, and count the band counter down. -/
@[expose] def bandBody (pl dx dy : ℕ) : Stmt :=
  .seq (bandSetup pl) <| .seq (bandLoop pl dx dy) (.assign 12 (.sub (.reg 12) (.const 1)))

private theorem bandEnd_le_two_pow (k : ℕ) : bandEnd k ≤ 2 ^ k := by
  cases k <;> simp [bandEnd]

private theorem bandBody_runs {pl dx dy J D b B t k : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {g : List ℕ} (hg : Ok g)
    (hdx : DigitProc P w W G pl dx Ok x J D b) (hdy : DigitProc P w W G pl dy Ok y J D b)
    (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g)) (hD : 8 ≤ D)
    (hR : RoomB W G pl J B g) (ht : t + 16 ≤ J) (hJB : J < 2 ^ B)
    (hMB : 2 ^ (bandMargin k + 4) < 2 ^ B) {f : Frame} (hc1 : f.c1 = 0) (hc2 : f.c2 = 0)
    (hkk : f.kk = k + 1) (haux : f.aux ≤ 64) (hf : ∀ v ∈ f.regs, v < 2 ^ B)
    (hA : f.A / 2 ^ (f.h - bandMargin k) < 2 ^ (bandMargin k + 4)) :
    P.Runs w W G (bandBody pl dx dy) (write g pl t, f.regs) (D * t + (b + 16 * D + 2000))
      (write g pl t, (bandFrame t k f.aux (addMod (f.A / 2 ^ (f.h - bandMargin k))
        (bandWindowSum (x g) (y g) t 4 k) (2 ^ (bandMargin k + 4)))).regs) := by
  have hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (write g pl t, f'.regs) :=
    fun f' h => hR.frame (by omega) f' h
  have hfb := (Frame.forall_mem_regs f).1 hf
  set bs := bandStart k with hbs
  set hn := bandMargin k with hhn
  have hbs' : 2 ^ (k - 1) * (1 - (1 - k)) = bs := (bandStart_eq k).symm
  have hbe' : 2 * bs + (1 - k) = bandEnd k := (bandEnd_eq k).symm
  have hhn' : hn = 16 + bs / 4 := rfl
  have hpk : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hkB : 2 ^ k < 2 ^ B := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num)
    (((by omega : k ≤ 10 + 2 * k).trans (ten_add_two_mul_le_bandMargin k)).trans (by omega))) hMB
  have hn4 : hn + 4 < 2 ^ B := lt_of_lt_of_le Nat.lt_two_pow_self hMB.le
  have hMn : 1 ≤ 2 ^ (hn + 4) := Nat.one_le_two_pow
  have ha' : f.A / 2 ^ (f.h - hn) ≤ f.A := Nat.div_le_self _ _
  have hbek : bandEnd k ≤ 2 ^ k := bandEnd_le_two_pow k
  have hkk' := succ_le_bandStart_add k
  have hEe : hn + 4 - (hn + 4 - (t + hn + 1)) = min (hn + 4) (t + hn + 1) := by omega
  have hAM := addMod_lt (M := 2 ^ (hn + 4)) (by omega) (f.A / 2 ^ (f.h - hn))
    (bandWindowSum (x g) (y g) t 4 k)
  unfold bandBody bandSetup
  have hk1 : f.kk - 1 = k := by omega
  frame_steps [show f.kk - 2 = k - 1 by omega]
  refine .seq (dblLoop_m_runs hF (by frame_bound) (by dsimp only; omega)) ?_
  frame_norm [hk1, one_mul, hbs', hbe', ← hhn']
  frame_steps [hk1, one_mul, hbs', hbe', ← hhn']
  refine .seq (halfLoop_runs hF (by frame_bound)) ?_
  frame_norm
  frame_steps
  refine .seq (dblLoop_M_runs hF (by frame_bound) (by dsimp only; omega)) ?_
  frame_norm [one_mul]
  frame_steps [hEe]
  refine .seq (bandLoop_runs_band (f := { f with
      m := bs, be := bandEnd k, T := 0, h := hn, M := 2 ^ (hn + 4),
      E := min (hn + 4) (t + hn + 1) })
    (a := f.A / 2 ^ (f.h - hn)) hg hdx hdy hx hy hR hc1 hc2 rfl rfl rfl rfl rfl rfl ht hJB
    (by frame_bound) hA (bandNeed_of hD hc2 rfl hhn' (by dsimp only; omega) (by dsimp only; omega)
      le_rfl (by dsimp only; omega) (by dsimp only; omega))) ?_
  frame_steps [bandFrame, hk1, hc1, hc2, ← hhn]

/-! ### The band fold -/

private theorem bandStart_le_of_lt_maxBand {t k : ℕ} (hk : k < maxBand t) :
    bandStart k ≤ t + 16 := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [bandStart]
    unfold maxBand mulBaseMargin at hk
    calc 2 ^ k ≤ 2 ^ Nat.log 2 (t + 16) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ t + 16 := Nat.pow_log_le_self 2 (by omega)

private theorem bandFoldMod_nonneg_lt (x y : ℕ → ℤ) (t : ℕ) {rem : ℕ} (h : rem ≠ 0) :
    0 ≤ bandFoldMod x y t 4 rem ∧
      bandFoldMod x y t 4 rem < 2 ^ (4 + bandMargin (maxBand t - rem)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  simp only [bandFoldMod]
  exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

/-- One step of the band fold on natural numbers: the residue `F` of the bands above, shifted to
the margin of band `k`, plus the band sum of band `k`. -/
private theorem bandFoldMod_succ_toNat (x y : ℕ → ℤ) (t rem : ℕ) :
    (bandFoldMod x y t 4 (rem + 1)).toNat = addMod ((bandFoldMod x y t 4 rem).toNat /
      2 ^ (bandMargin (maxBand t - (rem + 1) + 1) - bandMargin (maxBand t - (rem + 1))))
      (bandWindowSum x y t 4 (maxBand t - (rem + 1)))
      (2 ^ (bandMargin (maxBand t - (rem + 1)) + 4)) := by
  have hnn : 0 ≤ bandFoldMod x y t 4 rem := by
    rcases Nat.eq_zero_or_pos rem with rfl | h
    · simp [bandFoldMod]
    · exact (bandFoldMod_nonneg_lt x y t h.ne').1
  simp only [bandFoldMod, addMod]
  push_cast
  rw [Int.toNat_of_nonneg hnn, add_comm (4 : ℕ), add_comm (bandWindowSum x y t 4 _)]

/-- The fold over the bands `maxBand t - 1, …, 0`, counting down the band counter `kk`. -/
@[expose] def bandsLoop (pl dx dy : ℕ) : Stmt := .loop (.const 0) (.reg 12) (bandBody pl dx dy)

private theorem bandFoldMod_toNat_lt (x y : ℕ → ℤ) (t : ℕ) {rem : ℕ} (h : rem ≠ 0) :
    (bandFoldMod x y t 4 rem).toNat < 2 ^ (bandMargin (maxBand t - rem) + 4) := by
  obtain ⟨h0, h1⟩ := bandFoldMod_nonneg_lt x y t h
  have : ((bandFoldMod x y t 4 rem).toNat : ℤ) < 2 ^ (bandMargin (maxBand t - rem) + 4) := by
    rw [Int.toNat_of_nonneg h0, add_comm]; exact h1
  exact_mod_cast this

private theorem div_two_pow_lt_of_lt {a m m' : ℕ} (h : a < 2 ^ (m' + 4)) (hm : m ≤ m') :
    a / 2 ^ (m' - m) < 2 ^ (m + 4) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  rwa [show m + 4 + (m' - m) = m' + 4 by omega]

private theorem bandFrame_bound {B t k aux A : ℕ} (hkB : 2 ^ k < 2 ^ B)
    (hMB : 2 ^ (bandMargin k + 4) < 2 ^ B) (hA : A < 2 ^ (bandMargin k + 4)) (haux : aux < 2 ^ B) :
    ∀ v ∈ (bandFrame t k aux A).regs, v < 2 ^ B := by
  have h₁ := bandEnd_le_two_pow k
  have h₂ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₃ : bandMargin k + 4 < 2 ^ (bandMargin k + 4) := Nat.lt_two_pow_self
  have h₄ : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  simp only [Frame.forall_mem_regs, bandFrame]
  omega

private theorem two_le_maxBand (t : ℕ) : 2 ≤ maxBand t := by simp [maxBand]

/-- The band fold: from band counter `maxBand t` and residue `0`, the registers end with the
residue `bandFoldMod` of all bands. -/
theorem bandsLoop_runs {pl dx dy J D b B t : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {g : List ℕ} (hg : Ok g)
    (hdx : DigitProc P w W G pl dx Ok x J D b) (hdy : DigitProc P w W G pl dy Ok y J D b)
    (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g)) (hD : 8 ≤ D)
    (hR : RoomB W G pl J B g) (ht : t + 16 ≤ J) (hJB : J < 2 ^ B)
    (hMB : ∀ k < maxBand t, 2 ^ (bandMargin k + 4) < 2 ^ B)
    {f : Frame} (hc1 : f.c1 = 0) (hc2 : f.c2 = 0)
    (hkk : f.kk = maxBand t) (hA : f.A = 0) (haux : f.aux ≤ 64) (hf : ∀ v ∈ f.regs, v < 2 ^ B) :
    P.Runs w W G (bandsLoop pl dx dy) (write g pl t, f.regs) (D * t + (b + 16 * D + 2000))
      (write g pl t,
        (bandFrame t 0 f.aux (bandFoldMod (x g) (y g) t 4 (maxBand t)).toNat).regs) := by
  have hmb := two_le_maxBand t
  obtain ⟨n, hn⟩ : ∃ n, maxBand t = n + 1 := ⟨maxBand t - 1, by omega⟩
  have hkB : ∀ k < maxBand t, 2 ^ k < 2 ^ B := fun k hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num)
      (by have := ten_add_two_mul_le_bandMargin k; omega)) (hMB k hk)
  have h64 : 64 < 2 ^ B := lt_trans (by decide) (hMB 0 (by omega))
  let fr : ℕ → Frame := fun i => match i with
    | 0 => f
    | i + 1 => bandFrame t (maxBand t - (i + 1)) f.aux (bandFoldMod (x g) (y g) t 4 (i + 1)).toNat
  have hfr : ∀ i, i + 1 ≤ maxBand t → ∀ v ∈ (fr (i + 1)).regs, v < 2 ^ B := fun i hi =>
    bandFrame_bound (hkB _ (by omega)) (hMB _ (by omega))
      (bandFoldMod_toNat_lt _ _ _ (by omega)) (by omega)
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G) (a := .const 0) (b := .reg 12)
    (s := bandBody pl dx dy) (N := D * t + (b + 16 * D + 2000)) (n := maxBand t)
    (fun i => (write g pl t, (fr i).regs))
    (fun i hi => by
      rcases i with _ | i <;> simp [-List.getD_eq_getElem?_getD, fr, hkk, bandFrame] <;> omega)
    (by simp [-List.getD_eq_getElem?_getD, fr, bandFrame, hn])
    (hR.frame (by omega) _ (by rw [hn]; exact hfr n (by omega)))
    (fun i hi => by
      set k := maxBand t - (i + 1) with hk
      have hsucc := bandFoldMod_succ_toNat (x g) (y g) t i
      rw [← hk] at hsucc
      rcases i with _ | i
      · have hb := bandBody_runs (k := k) hg hdx hdy hx hy hD hR ht hJB
          (hMB k (by omega)) hc1 hc2 (by omega) haux hf
          (by rw [hA, Nat.zero_div]; positivity)
        refine runs_of_end_eq hb ?_
        change _ = (write g pl t,
          (bandFrame t k f.aux (bandFoldMod (x g) (y g) t 4 (0 + 1)).toNat).regs)
        rw [hsucc, hA]
        simp [bandFoldMod]
      · have hk1 : maxBand t - (i + 1) = k + 1 := by omega
        have hb := bandBody_runs (k := k) (f := fr (i + 1)) hg hdx hdy hx hy hD hR ht hJB
          (hMB k (by omega)) rfl rfl
          (by simp only [fr, bandFrame]; omega) (by simpa [fr, bandFrame] using haux)
          (hfr i (by omega)) (by
            simp only [fr, bandFrame]
            have := bandFoldMod_toNat_lt (x g) (y g) t (rem := i + 1) (by omega)
            rw [hk1] at this ⊢
            exact div_two_pow_lt_of_lt this (bandMargin_mono (Nat.le_succ k)))
        refine runs_of_end_eq hb ?_
        simp only [fr, bandFrame, hk1] at hsucc ⊢
        rw [hsucc])
  have e : fr (n + 1) = bandFrame t 0 f.aux (bandFoldMod (x g) (y g) t 4 (n + 1)).toNat := by
    change bandFrame t (maxBand t - (n + 1)) _ _ = _
    rw [hn, Nat.sub_self]
  rw [hn] at h ⊢
  simpa only [bandsLoop, e, show fr 0 = f from rfl] using h

/-! ### The residue of the product -/

/-- Compute `Nat.log 2 (t + 16)` into the band counter `kk` (local register `12`), doubling `M`
(local register `7`) from `1` while `2 * M ≤ t + 16` for `t` in local register `0`. -/
@[expose] def logLoop : Stmt :=
  .loop (.mul (.const 2) (.reg 7)) (.add (.reg 0) (.const 17))
    (.seq (.assign 7 (.mul (.const 2) (.reg 7))) (.assign 12 (.add (.reg 12) (.const 1))))

private theorem logLoop_runs {g : List ℕ} {B N t : ℕ} {f : Frame}
    (hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (g, f'.regs))
    (hf : ∀ u ∈ f.regs, u < 2 ^ B) (htB : t + 16 < 2 ^ B) :
    P.Runs w W G logLoop (g, { f with r0 := t, M := 1, kk := 0 }.regs) N
      (g, { f with r0 := t, M := 2 ^ Nat.log 2 (t + 16), kk := Nat.log 2 (t + 16) }.regs) := by
  simp only [Frame.forall_mem_regs] at hf
  set L := Nat.log 2 (t + 16) with hL
  have hL1 : 2 ^ L ≤ t + 16 := Nat.pow_log_le_self 2 (by omega)
  have hL2 : t + 16 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hle : ∀ j ≤ L, 2 ^ j ≤ 2 ^ L := fun j hj => Nat.pow_le_pow_right (by norm_num) hj
  have hjL : ∀ j ≤ L, j < 2 ^ j := fun j _ => Nat.lt_two_pow_self
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G)
    (a := .mul (.const 2) (.reg 7)) (b := .add (.reg 0) (.const 17))
    (s := .seq (.assign 7 (.mul (.const 2) (.reg 7))) (.assign 12 (.add (.reg 12) (.const 1))))
    (N := N) (n := L) (fun j => (g, { f with r0 := t, M := 2 ^ j, kk := j }.regs))
    (fun j hj => by
      have := hle (j + 1) hj
      simp [-List.getD_eq_getElem?_getD, pow_succ] at this ⊢; omega)
    (by simp [-List.getD_eq_getElem?_getD, pow_succ] at hL2 ⊢; omega)
    (hF _ (by have := hjL L le_rfl; frame_bound))
    (fun j hj => by
      have h₁ := hle j hj.le
      have h₂ := hle (j + 1) hj
      have h₃ := hjL j hj.le
      exact .seq (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with r0 := t, M := 2 ^ (j + 1), kk := j } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, pow_succ, mul_comm]))
        (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with r0 := t, M := 2 ^ (j + 1), kk := j + 1 } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD])))
  simpa [logLoop] using h

/-- The residue `bandFoldMod` of all bands of the product at the place in the place register
`pl`, in the residue register `A` (local register `6`). -/
@[expose] def mulRes (pl dx dy : ℕ) : Stmt :=
  .seq (.assign 6 (.const 0)) <| .seq (.load 0 pl) <| .seq (.assign 7 (.const 1)) <|
  .seq (.assign 12 (.const 0)) <| .seq logLoop <|
  .seq (.assign 12 (.add (.reg 12) (.const 2))) <| .seq (.assign 0 (.const 0)) (bandsLoop pl dx dy)

private theorem margin_lt_of_lt_maxBand {J B t k : ℕ} (ht : t + 16 ≤ J) (hB : J / 4 + 24 ≤ B)
    (hk : k < maxBand t) : 2 ^ (bandMargin k + 4) < 2 ^ B :=
  Nat.pow_lt_pow_right (by norm_num) (by
    have := bandStart_le_of_lt_maxBand hk
    simp only [bandMargin, mulBaseMargin]
    omega)

private theorem lt_two_pow_of_div {J B : ℕ} (hB : J / 4 + 24 ≤ B) : J + 1 < 2 ^ B := by
  have h₁ : J / 4 < 2 ^ (J / 4) := Nat.lt_two_pow_self
  have h₂ : 2 ^ (J / 4 + 3) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at h₂
  omega

private theorem mulRes_runs {pl dx dy J D b B t : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {g : List ℕ} (hg : Ok g)
    (hdx : DigitProc P w W G pl dx Ok x J D b) (hdy : DigitProc P w W G pl dy Ok y J D b)
    (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g)) (hD : 8 ≤ D)
    (hR : RoomB W G pl J B g) (ht : t + 16 ≤ J) (hB : J / 4 + 24 ≤ B)
    {f : Frame} (hc1 : f.c1 = 0) (hc2 : f.c2 = 0) (haux : f.aux ≤ 64)
    (hf : ∀ v ∈ f.regs, v < 2 ^ B) :
    P.Runs w W G (mulRes pl dx dy) (write g pl t, f.regs) (D * t + (b + 16 * D + 2000))
      (write g pl t,
        (bandFrame t 0 f.aux (bandFoldMod (x g) (y g) t 4 (maxBand t)).toNat).regs) := by
  have hJB := lt_two_pow_of_div hB
  have hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (write g pl t, f'.regs) :=
    fun f' h => hR.frame (by omega) f' h
  have hfb := hf
  simp only [Frame.forall_mem_regs] at hfb
  have hL1 : 2 ^ Nat.log 2 (t + 16) ≤ t + 16 := Nat.pow_log_le_self 2 (by omega)
  have hL2 : Nat.log 2 (t + 16) < 2 ^ Nat.log 2 (t + 16) := Nat.lt_two_pow_self
  unfold mulRes
  frame_steps
  refine .seq (logLoop_runs (f := { f with A := 0 }) hF (by frame_bound) (by omega)) ?_
  frame_steps
  exact bandsLoop_runs hg hdx hdy hx hy hD hR (by omega) (by omega)
    (fun k hk => margin_lt_of_lt_maxBand (by omega) hB hk) hc1 hc2 rfl rfl haux (by frame_bound)

/-- The residue modulo `16` of the product approximation from the band fold residue. -/
private theorem bandFoldMod_toNat_div (x y : ℕ → ℤ) (t : ℕ) :
    (bandFoldMod x y t 4 (maxBand t)).toNat / 65536 = (mulApprox x y t % 16).toNat := by
  have h0 := (bandFoldMod_nonneg_lt x y t (rem := maxBand t) (by have := two_le_maxBand t; omega)).1
  have h := mulResidue_eq_mulApprox_emod x y t 4
  simp only [mulResidue, mulBaseMargin] at h
  have h16 : (0 : ℤ) ≤ mulApprox x y t % 16 := Int.emod_nonneg _ (by norm_num)
  have : (((bandFoldMod x y t 4 (maxBand t)).toNat / 65536 : ℕ) : ℤ) =
      ((mulApprox x y t % 16).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg h16, Int.natCast_div, Int.toNat_of_nonneg h0]
    norm_num at h ⊢
    exact h
  exact_mod_cast this

/-! ### The digit procedure -/

/-- The digit of the product at the place `t`: the residues modulo `16` of the product
approximation at the places `t` and `t - 1` (local registers `1` and `2`) by `mulRes`, decoded by
`decodeExpr`. Between the two, local register `13` keeps the first residue and whether `t ≠ 0`, to
move the place register back. -/
@[expose] def prodBody (pl dx dy : ℕ) : Stmt :=
  .seq (.assign 13 (.const 0)) <| .seq (mulRes pl dx dy) <| .seq (.load 0 pl) <|
  .seq (.assign 13 (.add (.div (.reg 6) (.const 65536))
    (.mul (.const 16) (.sub (.const 1) (.sub (.const 1) (.reg 0)))))) <|
  .seq (.store pl (.sub (.reg 0) (.const 1))) <| .seq (.assign 0 (.const 0)) <|
  .seq (mulRes pl dx dy) <| .seq (.assign 2 (.div (.reg 6) (.const 65536))) <|
  .seq (.load 0 pl) <| .seq (.store pl (.add (.reg 0) (.div (.reg 13) (.const 16)))) <|
  .seq (.assign 0 (.add (.reg 0) (.div (.reg 13) (.const 16)))) <|
  .seq (.assign 1 (.mod (.reg 13) (.const 16))) (.assign 0 decodeExpr)

/-- **The product of signed-digit streams as a digit procedure**: if the body at the index `p` is
`prodBody pl dx dy` and the indices `dx` and `dy` are digit procedures of `x` and `y`, then `p` is
a digit procedure of the difference digits of `Cslib.SignedDigitStream.mulApprox`, a signed-digit
stream of `streamVal x * streamVal y`. -/
theorem prodBody_digitProc {p pl dx dy J J' D b B : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ}
    (hp : P.body p = prodBody pl dx dy) (hdx : DigitProc P w W G pl dx Ok x J D b)
    (hdy : DigitProc P w W G pl dy Ok y J D b) (hx : ∀ g, Ok g → IsSignedStream (x g))
    (hy : ∀ g, Ok g → IsSignedStream (y g)) (hvx : ∀ g, Ok g → |streamVal (x g)| ≤ 1)
    (hvy : ∀ g, Ok g → |streamVal (y g)| ≤ 1) (hD : 8 ≤ D) (hW : 16 * (2 * B + 1) ≤ W)
    (hB : J / 4 + 24 ≤ B) (hJ : J' + 16 ≤ J) :
    DigitProc P w W G pl p Ok (fun g => diffDigit (mulApprox (x g) (y g))) J' D
      (b + 16 * D + 2000) := by
  intro g hg t ht _ rfl
  rw [hp]
  have hR : RoomB W G pl J B g := roomB_of_le hW fun j hj => hdx.width_write_le hg hj
  have hJB := lt_two_pow_of_div hB
  have h20 : 2 ^ 20 < 2 ^ B := by
    simpa [bandMargin, mulBaseMargin] using
      margin_lt_of_lt_maxBand (t := t) (k := 0) (by omega) hB (by simp [maxBand])
  have h20' : 2 ^ 20 = 1048576 := by norm_num
  have hlt : ∀ s, (bandFoldMod (x g) (y g) s 4 (maxBand s)).toNat < 2 ^ 20 := fun s => by
    simpa [bandMargin, mulBaseMargin] using
      bandFoldMod_toNat_lt (x g) (y g) s (rem := maxBand s) (by simp [maxBand])
  set A₁ := (bandFoldMod (x g) (y g) t 4 (maxBand t)).toNat with hA₁
  set A₂ := (bandFoldMod (x g) (y g) (t - 1) 4 (maxBand (t - 1))).toNat with hA₂
  have h₁ : A₁ < 2 ^ 20 := hlt t
  have h₂ : A₂ < 2 ^ 20 := hlt (t - 1)
  have hta : t - 1 + (A₁ / 65536 + 16 * (1 - (1 - t))) / 16 = t := by omega
  have ham : (A₁ / 65536 + 16 * (1 - (1 - t))) % 16 = A₁ / 65536 := by omega
  have hs : bandMargin 0 = 16 ∧ bandEnd 0 = 1 := ⟨rfl, rfl⟩
  have hdc := decodeCode_lt (A₁ / 65536) (A₂ / 65536) t
  have hN : D * (t - 1) + (b + 16 * D + 2000) ≤ D * t + (b + 16 * D + 2000) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left D (Nat.sub_le t 1)) _
  refine ⟨(write g pl t, { bandFrame (t - 1) 0 (A₁ / 65536 + 16 * (1 - (1 - t))) A₂ with
    r0 := decodeCode (A₁ / 65536) (A₂ / 65536) t, c1 := A₁ / 65536, c2 := A₂ / 65536 }.regs), ?_,
    rfl, ?_⟩
  · unfold prodBody
    refine .seq (runs_assign_eq (hR t (by omega) [] (by simp) (by simp))
      (hR.frame (by omega) zeroFrame (by simp [zeroFrame, Frame.regs])) rfl) ?_
    refine .seq (mulRes_runs (f := zeroFrame) hg hdx hdy (hx g hg) (hy g hg) hD hR (by omega) hB
      rfl rfl (by simp [zeroFrame]) (by simp [zeroFrame, Frame.regs])) ?_
    frame_steps [bandFrame, zeroFrame, hs.1, hs.2, Nat.reduceAdd, ← hA₁]
    refine .seq ((mulRes_runs (t := t - 1) hg hdx hdy (hx g hg) (hy g hg) hD hR (by omega) hB
      (by rfl) (by rfl) (by dsimp only; omega) (by frame_bound)).mono hN) ?_
    frame_steps [bandFrame, hs.1, hs.2, Nat.reduceAdd, ← hA₂, hta, ham]
  have hz : |streamVal (x g) * streamVal (y g)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hvx g hg) (hvy g hg) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hdig := diffDigit_isSignedStream hz (mulApprox_isScaledApprox (hx g hg) (hy g hg)) t
  simp only [Frame.getD_regs_0]
  rw [code_diffDigit hdig, hA₁, hA₂, bandFoldMod_toNat_div, bandFoldMod_toNat_div]

end Turing.CounterProgram.WithCalls.Digits
