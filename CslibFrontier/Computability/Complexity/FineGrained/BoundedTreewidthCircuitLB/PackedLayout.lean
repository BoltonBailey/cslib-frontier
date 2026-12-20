/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Formula
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.PolyTime
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Bounds
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Bit-packed variable layout and shift-equivariance for `CookLevin.Quasilinear`

Internal module for `CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB`.
Repacks the variables of `CookLevin.Quasilinear.Layout.formula` so that the `τ`-bit time/wire index
occupies the low `τ` bits (`% Λ.N`) and a `poly(τ)`-bounded metadata tag occupies the high bits
(`/ Λ.N`), establishes shift-equivariance of every repeating gate family (`step`, `inSym`,
`workMove`, `sorted`), builds the resulting `PolySuccinctReduction`, and certifies polynomial-time
computability of `packedWidthR`, `packVar`, and `packedClauseAt`.
-/

public section

namespace Cslib.Complexity.BoundedTreewidthCircuitLB

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Logic.PL Cslib.BitonicSort
open Cslib.Complexity.CookLevin.Quasilinear

/-! ### Bit-packed variable numbering on `CookLevin.Quasilinear.Layout` -/

/-- Uniform machine specification for a bit-packed quasilinear Cook–Levin reduction. -/
structure PackedSpec where
  /-- Number of work tapes in the Cook–Levin layout. -/
  k : ℕ
  /-- State bit-width of the simulated multi-tape Turing machine. -/
  S : ℕ
  /-- Additive exponent offset `κ` giving time horizon `N = 2 ^ (|x| + κ + 1)`. -/
  κ : ℕ
  /-- Encoded transition table and control data of the simulated machine. -/
  D : MachineData
  /-- Compatibility witness that `D` fits the layout on every input length `n`. -/
  fits : ∀ n, D.Fits (Layout.mk k S (n + κ))

/-- Concrete Cook–Levin `Layout` associated with `spec` on input `x`. -/
@[expose] def PackedSpec.layout (spec : PackedSpec) (x : List Bool) : Layout :=
  Layout.mk spec.k spec.S (x.length + spec.κ)

private def packedHighBound (Λ : Layout) (R : ℕ) : ℕ :=
  8 * (Λ.RB + Λ.k * Λ.L * Λ.P + 7 * (Λ.k + 1) * Λ.A R + 2)

/-- Bit width `r = τ + ⌈log₂ (packedHighBound Λ R)⌉` of packed variables. -/
def packedWidthR (Λ : Layout) (R : ℕ) : ℕ :=
  Λ.τ + Nat.clog 2 (packedHighBound Λ R)

private theorem add_sub_assoc_one {a b : ℕ} (hb : 1 ≤ b) : a + b - 1 = a + (b - 1) :=
  Nat.add_sub_assoc hb a

private theorem packedHighBound_pos (Λ : Layout) (R : ℕ) : 0 < packedHighBound Λ R := by
  unfold packedHighBound
  omega

/-- Packed bit width exceeds `Layout.variableBits` by at most `5`. -/
theorem packedWidthR_le_variableBits_add (Λ : Layout) (R : ℕ) :
    packedWidthR Λ R ≤ Λ.variableBits R + 5 := by
  have hN_pos := Λ.N_pos
  have hN_RB : Λ.N * Λ.RB ≤ Λ.AUX := by
    unfold Layout.AUX Layout.inner
    omega
  have hN_kLP : Λ.N * (Λ.k * Λ.L * Λ.P) ≤ Λ.AUX := by
    have h1 : Λ.N * (Λ.k * Λ.L * Λ.P) ≤ (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) := calc
      Λ.N * (Λ.k * Λ.L * Λ.P) = Λ.k * Λ.L * Λ.N * Λ.P := by ring
      _ ≤ _ := by gcongr <;> omega
    unfold Layout.AUX Layout.inner
    omega
  have hN_2 : Λ.N * 2 ≤ Λ.AUX := by
    have h1 : Λ.N ≤ (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    unfold Layout.AUX Layout.inner
    omega
  have hN_aux : Λ.N * (7 * (Λ.k + 1) * Λ.A R) = 7 * Λ.MAXI * Λ.A R := by
    unfold Layout.MAXI
    ring
  have hmul : Λ.N * packedHighBound Λ R ≤ 24 * (Λ.AUX + 7 * Λ.MAXI * Λ.A R) := calc
    Λ.N * packedHighBound Λ R =
        8 * (Λ.N * Λ.RB + Λ.N * (Λ.k * Λ.L * Λ.P) +
          Λ.N * (7 * (Λ.k + 1) * Λ.A R) + Λ.N * 2) := by
      unfold packedHighBound
      ring
    _ ≤ 24 * (Λ.AUX + 7 * Λ.MAXI * Λ.A R) := by omega
  have hvb := Λ.lt_two_pow_variableBits R
  have hclog := Nat.pow_clog_lt_mul (b := 2) (n := packedHighBound Λ R) one_lt_two
    (packedHighBound_pos Λ R).ne'
  have hpow : 2 ^ packedWidthR Λ R < 2 ^ (Λ.variableBits R + 6) := by
    unfold packedWidthR
    rw [pow_add, pow_add]
    have h1 : Λ.N * 2 ^ Nat.clog 2 (packedHighBound Λ R) < Λ.N * (2 * packedHighBound Λ R) :=
      Nat.mul_lt_mul_of_pos_left hclog hN_pos
    have h2 : Λ.N * (2 * packedHighBound Λ R) = 2 * (Λ.N * packedHighBound Λ R) := by ring
    change Λ.N * 2 ^ Nat.clog 2 (packedHighBound Λ R) < 2 ^ Λ.variableBits R * 2 ^ 6
    omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right one_lt_two).mp hpow)

/-- Bit-packed variable numbering: puts the `τ`-bit time/wire index in the low `τ` bits (`% Λ.N`)
and a `poly(τ)`-bounded metadata tag in the high bits (`/ Λ.N`). -/
def packVar (Λ : Layout) (R : ℕ) (v : ℕ) : ℕ :=
  let N := Λ.N
  let A := Λ.A R
  let M := Λ.MAXI
  let k' := max Λ.k 1
  if v < Λ.AUX then
    let m := v % 8
    let q := v / 8
    if m = 0 then 0
    else if m = 1 then N * 8
    else if m = 2 then q / Λ.RB + N * (1 + 8 * (q % Λ.RB))
    else if m = 3 then (q / Λ.P) % N + N * (2 + 8 * ((q / Λ.P / N) * Λ.P + q % Λ.P))
    else if m = 4 then q % N + N * (3 + 8 * (q / N))
    else 0
  else
    let r := v - Λ.AUX
    let i := r % A
    let q := r / A
    let famIdx := q / M
    let inst := q % M
    if famIdx = 5 then
      (inst / k') % N + N * (4 + 8 * ((5 * k' + inst % k') * A + i))
    else
      inst % N + N * (5 + 8 * ((famIdx * (Λ.k + 1) + inst / N) * A + i))

private def unpackVar (Λ : Layout) (R : ℕ) (u : ℕ) : ℕ :=
  let N := Λ.N
  let A := Λ.A R
  let M := Λ.MAXI
  let k' := max Λ.k 1
  let low := u % N
  let high := u / N
  let tag := high % 8
  let p := high / 8
  if tag = 0 then p
  else if tag = 1 then 2 + 8 * (low * Λ.RB + p)
  else if tag = 2 then 3 + 8 * (((p / Λ.P) * N + low) * Λ.P + p % Λ.P)
  else if tag = 3 then 4 + 8 * (p * N + low)
  else if tag = 4 then
    let i := p % A
    let q' := p / A
    let j := q' % k'
    let famIdx := q' / k'
    Λ.AUX + (famIdx * M + (low * k' + j)) * A + i
  else
    let i := p % A
    let q' := p / A
    let hiInst := q' % (Λ.k + 1)
    let famIdx := q' / (Λ.k + 1)
    Λ.AUX + (famIdx * M + (hiInst * N + low)) * A + i

private def IsValidLayoutVar (Λ : Layout) (R v : ℕ) : Prop :=
  v = 0 ∨ v = 1 ∨
  (∃ t < Λ.N, ∃ f < Λ.RB, v = Λ.vRec t f) ∨
  (∃ j < Λ.k, ∃ ℓ < Λ.L, ∃ w < Λ.N, ∃ b < Λ.P, v = Λ.vArr j ℓ w b) ∨
  (∃ j < Λ.k, ∃ ℓ < Λ.L, ∃ w < Λ.N, v = Λ.vFlag j ℓ w) ∨
  (∃ fam : Family, fam ≠ .switch ∧ ∃ inst < Λ.count fam, ∃ i < Λ.A R, v = Λ.vAux R fam inst i)

private theorem div_mod_mul_add {a b c : ℕ} (hb : b < c) :
    (a * c + b) / c = a ∧ (a * c + b) % c = b :=
  (Nat.div_mod_unique (d := a) (Nat.zero_lt_of_lt hb)).2 ⟨by rw [Nat.add_comm, Nat.mul_comm], hb⟩

theorem packVar_zero (Λ : Layout) (R : ℕ) : packVar Λ R 0 = 0 := by
  have hAUX : 0 < Λ.AUX := by unfold Layout.AUX; omega
  simp [packVar, hAUX]

theorem packVar_one (Λ : Layout) (R : ℕ) : packVar Λ R 1 = Λ.N * 8 := by
  have hAUX : 1 < Λ.AUX := by unfold Layout.AUX; omega
  simp [packVar, hAUX]

theorem packVar_vRec (Λ : Layout) (R : ℕ) {t f : ℕ} (ht : t < Λ.N) (hf : f < Λ.RB) :
    packVar Λ R (Λ.vRec t f) = t + Λ.N * (1 + 8 * f) := by
  have hlt := Λ.vRec_lt_AUX ht hf
  have hm : Λ.vRec t f % 8 = 2 := by unfold Layout.vRec; omega
  have hq : Λ.vRec t f / 8 = t * Λ.RB + f := by unfold Layout.vRec; omega
  obtain ⟨hdiv, hmod⟩ := div_mod_mul_add (a := t) hf
  unfold packVar
  simp only [hlt, ↓reduceIte, hm, hq, hdiv, hmod]
  norm_num

theorem packVar_vArr (Λ : Layout) (R : ℕ) {j ℓ w b : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L)
    (hw : w < Λ.N) (hb : b < Λ.P) :
    packVar Λ R (Λ.vArr j ℓ w b) = w + Λ.N * (2 + 8 * ((j * Λ.L + ℓ) * Λ.P + b)) := by
  have hlt : Λ.vArr j ℓ w b < Λ.AUX := by
    simpa [Layout.arrAt] using Λ.arrAt_lt_AUX (j := j) (ℓ := ℓ + 1) (w := w) (b := b) hj
      (by omega) hw hb
  have hm : Λ.vArr j ℓ w b % 8 = 3 := by unfold Layout.vArr; omega
  have hq : Λ.vArr j ℓ w b / 8 = ((j * Λ.L + ℓ) * Λ.N + w) * Λ.P + b := by unfold Layout.vArr; omega
  obtain ⟨hdivP, hmodP⟩ := div_mod_mul_add (a := (j * Λ.L + ℓ) * Λ.N + w) hb
  obtain ⟨hdivN, hmodN⟩ := div_mod_mul_add (a := j * Λ.L + ℓ) hw
  unfold packVar
  simp only [hlt, ↓reduceIte, hm, hq, hdivP, hmodP, hdivN, hmodN]
  norm_num

theorem packVar_vFlag (Λ : Layout) (R : ℕ) {j ℓ w : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L)
    (hw : w < Λ.N) :
    packVar Λ R (Λ.vFlag j ℓ w) = w + Λ.N * (3 + 8 * (j * Λ.L + ℓ)) := by
  have hlt := Λ.vFlag_lt_AUX hj hℓ hw
  have hm : Λ.vFlag j ℓ w % 8 = 4 := by unfold Layout.vFlag; omega
  have hq : Λ.vFlag j ℓ w / 8 = (j * Λ.L + ℓ) * Λ.N + w := by unfold Layout.vFlag; omega
  obtain ⟨hdivN, hmodN⟩ := div_mod_mul_add (a := j * Λ.L + ℓ) hw
  unfold packVar
  simp only [hlt, ↓reduceIte, hm, hq, hdivN, hmodN]
  norm_num

private theorem packVar_vAux_workMove (Λ : Layout) (R : ℕ) {t j i : ℕ}
    (ht : t < Λ.N - 1) (hj : j < Λ.k) (hi : i < Λ.A R) :
    packVar Λ R (Λ.vAux R .workMove (t * Λ.k + j) i) =
      t + Λ.N * (4 + 8 * ((5 * max Λ.k 1 + j) * Λ.A R + i)) := by
  have hnotlt : ¬ Λ.vAux R .workMove (t * Λ.k + j) i < Λ.AUX := by unfold Layout.vAux; omega
  have hk' : max Λ.k 1 = Λ.k := max_eq_left (by omega)
  have hinst : t * Λ.k + j < Λ.MAXI := by
    have : (Λ.N - 1) * Λ.k ≤ Λ.N * (Λ.k + 1) := by gcongr <;> omega
    unfold Layout.MAXI; nlinarith
  have hsub : Λ.vAux R .workMove (t * Λ.k + j) i - Λ.AUX =
      (5 * Λ.MAXI + (t * Λ.k + j)) * Λ.A R + i := by dsimp only [Layout.vAux, Family.index]; omega
  obtain ⟨hdivA, hmodA⟩ := div_mod_mul_add (a := 5 * Λ.MAXI + (t * Λ.k + j)) hi
  obtain ⟨hdivM, hmodM⟩ := div_mod_mul_add (a := 5) hinst
  obtain ⟨hdivk, hmodk⟩ := div_mod_mul_add (a := t) hj
  unfold packVar
  simp only [hnotlt, ↓reduceIte, hsub, hmodA, hdivA, hdivM, hmodM, hk', hdivk, hmodk,
    Nat.mod_eq_of_lt (by omega : t < Λ.N)]

private theorem packVar_vAux_ne_workMove (Λ : Layout) (R : ℕ) {fam : Family}
    (hsw : fam ≠ .switch) (hwm : fam ≠ .workMove) {inst i : ℕ}
    (hinst : inst < Λ.count fam) (hi : i < Λ.A R) :
    packVar Λ R (Λ.vAux R fam inst i) =
      inst % Λ.N + Λ.N * (5 + 8 * ((fam.index * (Λ.k + 1) + inst / Λ.N) * Λ.A R + i)) := by
  have hnotlt : ¬ Λ.vAux R fam inst i < Λ.AUX := by unfold Layout.vAux; omega
  have hM : inst < Λ.MAXI := lt_of_lt_of_le hinst (Λ.count_le_MAXI hsw)
  have hne5 : fam.index ≠ 5 := by cases fam <;> first | decide | exact absurd rfl hwm
  have hsub : Λ.vAux R fam inst i - Λ.AUX = (fam.index * Λ.MAXI + inst) * Λ.A R + i := by
    unfold Layout.vAux; omega
  obtain ⟨hdivA, hmodA⟩ := div_mod_mul_add (a := fam.index * Λ.MAXI + inst) hi
  obtain ⟨hdivM, hmodM⟩ := div_mod_mul_add (a := fam.index) hM
  unfold packVar
  simp only [hnotlt, ↓reduceIte, hsub, hmodA, hdivA, hdivM, hmodM, hne5]

private theorem add_mul_div_mod_N {Λ : Layout} {low high : ℕ} (hlow : low < Λ.N) :
    (low + Λ.N * high) / Λ.N = high ∧ (low + Λ.N * high) % Λ.N = low := by
  simpa only [Nat.add_comm, Nat.mul_comm] using div_mod_mul_add (a := high) hlow

private theorem lt_packedHighBound_of_eq {Λ : Layout} {R x k : ℕ} (heq : x = k)
    (hk : k < 8 * (Λ.RB + Λ.k * Λ.L * Λ.P + 7 * (Λ.k + 1) * Λ.A R) + 16) :
    x < packedHighBound Λ R :=
  heq ▸ hk

private theorem unpackVar_packVar_vAux (Λ : Layout) (R : ℕ) {fam : Family} (hsw : fam ≠ .switch)
    {inst i : ℕ} (hinst : inst < Λ.count fam) (hi : i < Λ.A R) :
    unpackVar Λ R (packVar Λ R (Λ.vAux R fam inst i)) = Λ.vAux R fam inst i ∧
    packVar Λ R (Λ.vAux R fam inst i) / Λ.N < packedHighBound Λ R := by
  have hN0 := Λ.N_pos
  by_cases hwm : fam = .workMove
  · subst hwm
    change inst < (Λ.N - 1) * Λ.k at hinst
    have hk_pos : 0 < Λ.k := Nat.pos_of_ne_zero fun h => by simp [h] at hinst
    have hk' : max Λ.k 1 = Λ.k := max_eq_left hk_pos
    have ht : inst / Λ.k < Λ.N - 1 := (Nat.div_lt_iff_lt_mul hk_pos).2 hinst
    have hj : inst % Λ.k < Λ.k := Nat.mod_lt _ hk_pos
    have hinst_eq : inst = (inst / Λ.k) * Λ.k + inst % Λ.k := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod inst Λ.k).symm
    rw [hinst_eq, packVar_vAux_workMove Λ R ht hj hi]
    set t := inst / Λ.k
    set j := inst % Λ.k
    set p := (5 * max Λ.k 1 + j) * Λ.A R + i
    obtain ⟨hdiv, hmod⟩ := add_mul_div_mod_N (Λ := Λ) (high := 4 + 8 * p) (by omega : t < Λ.N)
    have hp_lt : p < 7 * (Λ.k + 1) * Λ.A R := by
      have : 5 * max Λ.k 1 + j < 7 * (Λ.k + 1) := by
        rw [hk']
        omega
      dsimp only [p]
      nlinarith
    obtain ⟨hp_div, hp_mod⟩ := div_mod_mul_add (a := 5 * max Λ.k 1 + j) hi
    obtain ⟨hq_div, hq_mod⟩ := div_mod_mul_add (a := 5) hj
    refine ⟨?_, lt_packedHighBound_of_eq hdiv (by omega)⟩
    unfold unpackVar Layout.vAux
    simp only [hdiv, hmod, show (4 + 8 * p) % 8 = 4 by omega, show (4 + 8 * p) / 8 = p by omega]
    simp only [p, hp_mod, hp_div]
    simp only [hk', hq_mod, hq_div, Family.index]
    norm_num
  · rw [packVar_vAux_ne_workMove Λ R hsw hwm hinst hi]
    have hM : inst < Λ.MAXI := lt_of_lt_of_le hinst (Λ.count_le_MAXI hsw)
    have hhi : inst / Λ.N < Λ.k + 1 := by
      rw [Nat.div_lt_iff_lt_mul hN0, Nat.mul_comm]
      exact hM
    have hlo : inst % Λ.N < Λ.N := Nat.mod_lt _ hN0
    have hfam : fam.index < 7 := by cases fam <;> first | decide | exact absurd rfl hsw
    set p := (fam.index * (Λ.k + 1) + inst / Λ.N) * Λ.A R + i
    obtain ⟨hdiv, hmod⟩ := add_mul_div_mod_N (Λ := Λ) (high := 5 + 8 * p) hlo
    have hp_lt : p < 7 * (Λ.k + 1) * Λ.A R := by
      have : fam.index * (Λ.k + 1) + inst / Λ.N < 7 * (Λ.k + 1) := by nlinarith
      dsimp only [p]
      nlinarith
    obtain ⟨hp_div, hp_mod⟩ := div_mod_mul_add (a := fam.index * (Λ.k + 1) + inst / Λ.N) hi
    obtain ⟨hq_div, hq_mod⟩ := div_mod_mul_add (a := fam.index) hhi
    have hdm : inst / Λ.N * Λ.N + inst % Λ.N = inst := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod inst Λ.N
    refine ⟨?_, lt_packedHighBound_of_eq hdiv (by omega)⟩
    unfold unpackVar Layout.vAux
    simp only [hdiv, hmod, show (5 + 8 * p) % 8 = 5 by omega, show (5 + 8 * p) / 8 = p by omega,
      p, hp_mod, hp_div, hq_mod, hq_div, hdm]
    norm_num

private theorem packVar_low_high_spec (Λ : Layout) (R : ℕ) {v : ℕ}
    (hv : IsValidLayoutVar Λ R v) :
    unpackVar Λ R (packVar Λ R v) = v ∧
    packVar Λ R v / Λ.N < packedHighBound Λ R ∧
    packVar Λ R v < 2 ^ packedWidthR Λ R := by
  have hN0 := Λ.N_pos
  have hlt_width : ∀ u, u / Λ.N < packedHighBound Λ R → u < 2 ^ packedWidthR Λ R := by
    intro u hu
    unfold packedWidthR; rw [pow_add]
    change u < Λ.N * 2 ^ Nat.clog 2 (packedHighBound Λ R)
    have hdm := Nat.div_add_mod u Λ.N
    have hmod := Nat.mod_lt u hN0
    have hmul := Nat.mul_le_mul_left Λ.N (hu : u / Λ.N + 1 ≤ packedHighBound Λ R)
    rw [Nat.mul_add_one] at hmul
    exact (by omega : u < Λ.N * packedHighBound Λ R).trans_le
      (Nat.mul_le_mul_left Λ.N (Nat.le_pow_clog one_lt_two _))
  suffices h : unpackVar Λ R (packVar Λ R v) = v ∧ packVar Λ R v / Λ.N < packedHighBound Λ R from
    ⟨h.1, h.2, hlt_width _ h.2⟩
  rcases hv with rfl | rfl | ⟨t, ht, f, hf, rfl⟩ | ⟨j, hj, ℓ, hℓ, w, hw, b, hb, rfl⟩ |
    ⟨j, hj, ℓ, hℓ, w, hw, rfl⟩ | ⟨fam, hsw, inst, hinst, i, hi, rfl⟩
  · rw [packVar_zero]
    exact ⟨by simp [unpackVar], lt_packedHighBound_of_eq (Nat.zero_div Λ.N) (by omega)⟩
  · rw [packVar_one]
    have hdiv : Λ.N * 8 / Λ.N = 8 := Nat.mul_div_right 8 hN0
    refine ⟨?_, lt_packedHighBound_of_eq hdiv (by omega)⟩
    unfold unpackVar; simp only [hdiv]; norm_num
  · rw [packVar_vRec Λ R ht hf]
    obtain ⟨hdiv, hmod⟩ := add_mul_div_mod_N (Λ := Λ) (high := 1 + 8 * f) ht
    refine ⟨?_, lt_packedHighBound_of_eq hdiv (by omega)⟩
    unfold unpackVar Layout.vRec
    simp only [hdiv, hmod, show (1 + 8 * f) % 8 = 1 by omega, show (1 + 8 * f) / 8 = f by omega]
    norm_num
  · rw [packVar_vArr Λ R hj hℓ hw hb]
    set p := (j * Λ.L + ℓ) * Λ.P + b
    obtain ⟨hdiv, hmod⟩ := add_mul_div_mod_N (Λ := Λ) (high := 2 + 8 * p) hw
    have hp_lt : p < Λ.k * Λ.L * Λ.P := by
      have : j * Λ.L + ℓ < Λ.k * Λ.L := by nlinarith
      dsimp only [p]; nlinarith
    obtain ⟨hp_div, hp_mod⟩ := div_mod_mul_add (a := j * Λ.L + ℓ) hb
    refine ⟨?_, lt_packedHighBound_of_eq hdiv (by omega)⟩
    unfold unpackVar Layout.vArr
    simp only [hdiv, hmod, show (2 + 8 * p) % 8 = 2 by omega, show (2 + 8 * p) / 8 = p by omega,
      p, hp_div, hp_mod]
    norm_num
  · rw [packVar_vFlag Λ R hj hℓ hw]
    set jl := j * Λ.L + ℓ
    obtain ⟨hdiv, hmod⟩ := add_mul_div_mod_N (Λ := Λ) (high := 3 + 8 * jl) hw
    have hjl_lt : jl < Λ.k * Λ.L * Λ.P :=
      (show jl < Λ.k * Λ.L by dsimp only [jl]; nlinarith).trans_le
        (Nat.le_mul_of_pos_right _ Λ.P_pos)
    refine ⟨?_, lt_packedHighBound_of_eq hdiv (by omega)⟩
    unfold unpackVar Layout.vFlag
    simp only [hdiv, hmod, show (3 + 8 * jl) % 8 = 3 by omega, show (3 + 8 * jl) / 8 = jl by omega]
    dsimp only [jl]
    norm_num
  · exact unpackVar_packVar_vAux Λ R hsw hinst hi

/-! ### Every variable in `Layout.famGates` is a valid layout variable -/

private def GateVarsValid (P : ℕ → Prop) (g : Gate) : Prop :=
  P g.out ∧ P g.a ∧ P g.b ∧ P g.c

private theorem GateVarsValid.mono {P Q : ℕ → Prop} (h : ∀ v, P v → Q v) {g : Gate}
    (hg : GateVarsValid P g) : GateVarsValid Q g :=
  ⟨h _ hg.1, h _ hg.2.1, h _ hg.2.2.1, h _ hg.2.2.2⟩

private theorem gateVarsValid_mem_clause {P : ℕ → Prop} {g : Gate} (hv : GateVarsValid P g)
    {s : ℕ} {l : ℕ × Bool} (hl : l ∈ g.clause s) : P l.1 := by
  unfold Gate.clause at hl
  dsimp only at hl
  split_ifs at hl
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    all_goals first | exact hv.1 | exact hv.2.1 | exact hv.2.2.1 | exact hv.2.2.2

private theorem gateVarsValid_eqGadget {P : ℕ → Prop} {β tt : ℕ} {ps : List (ℕ × ℕ)}
    (h0 : P 0) (htt : P tt) (hps : ∀ p ∈ ps, P p.1 ∧ P p.2)
    (hβ : ∀ i < 2 * ps.length, P (β + i)) :
    ∀ g ∈ eqGadget β tt ps, GateVarsValid P g := by
  intro g hg
  simp only [eqGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, rfl | rfl⟩ := hg
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    exact ⟨hβ _ (by omega), hp.1, hp.2, h0⟩
  · refine ⟨Nat.add_assoc .. ▸ hβ _ (by omega), ?_, hβ _ (by omega), h0⟩
    dsimp only; split_ifs with hi0
    · exact htt
    · rw [Nat.add_sub_assoc (by omega)]; exact hβ _ (by omega)

private theorem gateVarsValid_ltGadget {P : ℕ → Prop} {β ff : ℕ} {ps : List (ℕ × ℕ)}
    (h0 : P 0) (hff : P ff) (hps : ∀ p ∈ ps, P p.1 ∧ P p.2)
    (hβ : ∀ i < 5 * ps.length, P (β + i)) :
    ∀ g ∈ ltGadget β ff ps, GateVarsValid P g := by
  intro g hg
  simp only [ltGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, hg⟩ := hg
  have hp := hps _ (List.getD_mem (0, 0) hi)
  have hβk (k : ℕ) (hk : k < 5) : P (β + 5 * i + k) := Nat.add_assoc .. ▸ hβ _ (by omega)
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hβ _ (by omega), hp.1, hp.2, h0⟩
  · exact ⟨hβk 1 (by omega), hp.1, h0, h0⟩
  · exact ⟨hβk 2 (by omega), hβk 1 (by omega), hp.2, h0⟩
  · refine ⟨hβk 3 (by omega), hβ _ (by omega), ?_, h0⟩
    dsimp only; split_ifs with hi0
    · exact hff
    · rw [Nat.add_sub_assoc (by omega)]; exact hβ _ (by omega)
  · exact ⟨hβk 4 (by omega), hβk 2 (by omega), hβk 3 (by omega), h0⟩

private theorem gateVarsValid_addGadget {P : ℕ → Prop} {β tt vP vQ : ℕ} {ps : List (ℕ × ℕ)}
    (h0 : P 0) (htt : P tt) (hP : P vP) (hQ : P vQ) (hps : ∀ p ∈ ps, P p.1 ∧ P p.2)
    (hβ : ∀ i < 9 * ps.length, P (β + i)) :
    ∀ g ∈ addGadget β tt vP vQ ps, GateVarsValid P g := by
  intro g hg
  simp only [addGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, hg⟩ := hg
  have hp := hps _ (List.getD_mem (0, 0) hi)
  have hβk (k : ℕ) (hk : k < 9) : P (β + 9 * i + k) := Nat.add_assoc .. ▸ hβ _ (by omega)
  have hprev (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : P (if i = 0 then tt else β + 9 * i - d) := by
    split_ifs with hi0
    · exact htt
    · rw [Nat.add_sub_assoc (by omega)]; exact hβ _ (by omega)
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hβ _ (by omega), hp.1, hprev 8 (by omega) (by omega), h0⟩
  · exact ⟨hβk 1 (by omega), hp.1, hprev 8 (by omega) (by omega), h0⟩
  · exact ⟨hβk 2 (by omega), hp.1, h0, h0⟩
  · exact ⟨hβk 3 (by omega), hp.1, hprev 5 (by omega) (by omega), h0⟩
  · exact ⟨hβk 4 (by omega), hβk 2 (by omega), hprev 5 (by omega) (by omega), h0⟩
  · exact ⟨hβk 5 (by omega), hβk 3 (by omega), hp.1, hQ⟩
  · exact ⟨hβk 6 (by omega), hβ _ (by omega), hβk 5 (by omega), hP⟩
  · exact ⟨hβk 7 (by omega), hp.2, hβk 6 (by omega), h0⟩
  · exact ⟨hβk 8 (by omega), hprev 1 (by omega) (by omega), hβk 7 (by omega), h0⟩

private theorem gateVarsValid_matchGadget {P : ℕ → Prop} {β tt : ℕ} {lits : List (ℕ × Bool)}
    (h0 : P 0) (htt : P tt) (hl : ∀ l ∈ lits, P l.1)
    (hβ : ∀ i < 2 * lits.length, P (β + i)) :
    ∀ g ∈ matchGadget β tt lits, GateVarsValid P g := by
  intro g hg
  simp only [matchGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, rfl | rfl⟩ := hg
  · exact ⟨hβ _ (by omega), hl _ (List.getD_mem (0, true) hi), h0, h0⟩
  · refine ⟨Nat.add_assoc .. ▸ hβ _ (by omega), ?_, ?_, h0⟩
    · dsimp only; split_ifs with hi0
      · exact htt
      · rw [Nat.add_sub_assoc (by omega)]; exact hβ _ (by omega)
    · dsimp only; split_ifs
      · exact hl _ (List.getD_mem (0, true) hi)
      · exact hβ _ (by omega)

private theorem gateVarsValid_tableGadget {P : ℕ → Prop} {β tt ff w : ℕ}
    {pats : List (List (ℕ × Bool))}
    (h0 : P 0) (htt : P tt) (hff : P ff)
    (hpats : ∀ π ∈ pats, π.length = w ∧ ∀ l ∈ π, P l.1)
    (hβ : ∀ i < 2 * w * pats.length + pats.length, P (β + i)) :
    ∀ g ∈ tableGadget β tt ff w pats, GateVarsValid P g := by
  intro g hg
  simp only [tableGadget, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hg
  rcases hg with ⟨r, hr, hg⟩ | ⟨r, hr, rfl⟩
  · have hπ := hpats _ (List.getD_mem [] hr)
    have hmul : 2 * w * r + 2 * w ≤ 2 * w * pats.length := by nlinarith
    refine gateVarsValid_matchGadget h0 htt hπ.2 (fun i hi => ?_) g hg
    rw [Nat.add_assoc]; exact hβ _ (by rw [hπ.1] at hi; omega)
  · refine ⟨Nat.add_assoc .. ▸ hβ _ (by omega), ?_, ?_, h0⟩
    · dsimp only; split_ifs with hr0
      · exact hff
      · rw [Nat.add_assoc, Nat.add_sub_assoc (by omega)]; exact hβ _ (by omega)
    · have hπ := hpats _ (List.getD_mem [] hr)
      have hmul : 2 * w * r + 2 * w ≤ 2 * w * pats.length := by nlinarith
      dsimp only [matchOut]; split_ifs with hlen0
      · exact htt
      · rw [Nat.add_assoc, Nat.add_sub_assoc (by omega)]; exact hβ _ (by rw [hπ.1]; omega)

private theorem isValidLayoutVar_pay0 (Λ : Layout) (R : ℕ) {j t b : ℕ}
    (hj : j < Λ.k) (ht : t < Λ.N) (hb : b < Λ.P) :
    IsValidLayoutVar Λ R (Λ.pay0 j t b) := by
  have hW_pos : 0 < Λ.W := by unfold Layout.W Layout.τ; omega
  have hpos : Λ.offPos j + (Λ.W - 1) < Λ.RB := by
    have := Λ.offPos_add_W_le_RB hj
    omega
  have htape : Λ.offTape j + 7 < Λ.RB := by unfold Layout.offTape Layout.RB Layout.C; omega
  unfold Layout.pay0 Layout.vTT Layout.vFF
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, _, by unfold Layout.P at hb; omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, _, by omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, _, by unfold Layout.P at hb; omega, rfl⟩))

private theorem isValidLayoutVar_arrAt (Λ : Layout) (R : ℕ) {j ℓ w b : ℕ}
    (hj : j < Λ.k) (hℓ : ℓ ≤ Λ.L) (hw : w < Λ.N) (hb : b < Λ.P) :
    IsValidLayoutVar Λ R (Λ.arrAt j ℓ w b) := by
  unfold Layout.arrAt
  split_ifs with h0
  · exact isValidLayoutVar_pay0 Λ R hj hw hb
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, ℓ - 1, by omega, w, hw, b, hb, rfl⟩)))

private theorem isValidLayoutVar_fieldLits (Λ : Layout) (R : ℕ) {t off : ℕ} {bs : List Bool}
    (ht : t < Λ.N) (hoff : off + bs.length ≤ Λ.RB) :
    ∀ l ∈ Λ.fieldLits t off bs, IsValidLayoutVar Λ R l.1 := by
  intro l hl
  simp only [Layout.fieldLits, List.mem_map, List.mem_range] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  exact Or.inr (Or.inr (Or.inl ⟨t, ht, off + i, by omega, rfl⟩))

private theorem isValidLayoutVar_vAux_add (Λ : Layout) (R : ℕ) {fam : Family} (hsw : fam ≠ .switch)
    {inst : ℕ} (hinst : inst < Λ.count fam) (i : ℕ) (hi : i < Λ.A R) :
    IsValidLayoutVar Λ R (Λ.vAux R fam inst 0 + i) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fam, hsw, inst, hinst, i, hi, ?_⟩))))
  unfold Layout.vAux; omega

private theorem A_eq (Λ : Layout) (R : ℕ) :
    Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl

private theorem gateVarsValid_famGates_sorted_of {P : ℕ → Prop} (Λ : Layout) (D : MachineData)
    (X : ℕ → Option Bool) {inst : ℕ} (h0 : P 0) (h1 : P 1)
    (hv : ∀ i < Λ.A D.pairs.length, P (Λ.vAux D.pairs.length .sorted inst 0 + i))
    (harr : ∀ w b, (w = inst % Λ.N ∨ w + 1 = inst % Λ.N) → b < Λ.P →
      P (Λ.arrAt (inst / Λ.N) Λ.L w b)) :
    ∀ g ∈ Λ.famGates D X .sorted inst, GateVarsValid P g := by
  set R := D.pairs.length
  have hP_def : Λ.P = Λ.τ + Λ.W + 4 := rfl
  have hA_def := A_eq Λ R
  intro g hg
  unfold Layout.famGates Layout.famDefs Layout.famCons at hg
  by_cases h0u : inst % Λ.N = 0
  · simp only [h0u, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | (rfl | rfl)
    · exact ⟨by simpa using hv 0 (by omega), harr 0 _ (by omega) (by omega), h0, h0⟩
    · exact ⟨hv 1 (by omega), harr 0 _ (by omega) (by omega), h0, h0⟩
    · exact ⟨h0, by simpa using hv 0 (by omega), h0, h0⟩
    · exact ⟨h0, hv 1 (by omega), h0, h0⟩
  · simp only [h0u, ↓reduceIte, List.mem_append] at hg
    have hkp : ∀ p ∈ Λ.keyPairs (inst / Λ.N) (inst % Λ.N), P p.1 ∧ P p.2 := fun p hp => by
      simp only [Layout.keyPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      exact ⟨harr _ b (Or.inr (by omega)) (by omega), harr _ b (Or.inl rfl) (by omega)⟩
    have hsp : ∀ p ∈ Λ.samePairs (inst / Λ.N) (inst % Λ.N), P p.1 ∧ P p.2 := fun p hp => by
      simp only [Layout.samePairs, List.mem_map, List.mem_range] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      exact ⟨harr _ _ (Or.inr (by omega)) (by omega), harr _ _ (Or.inl rfl) (by omega)⟩
    have hv0 : P (Λ.vAux R .sorted inst 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W) := by
      rw [Nat.add_assoc]
      exact hv _ (by omega)
    have hv1 : P (Λ.vAux R .sorted inst 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W + 1) := by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact hv _ (by omega)
    rcases hg with ((hg | hg) | hg) | hg
    · refine gateVarsValid_ltGadget h0 h1 hkp (fun i hi => hv i ?_) g hg
      simp only [Layout.keyPairs, List.length_map, List.length_range] at hi
      omega
    · refine gateVarsValid_eqGadget h0 h0 hsp (fun i hi => ?_) g hg
      simp only [Layout.samePairs, List.length_map, List.length_range] at hi
      rw [Nat.add_assoc]
      exact hv _ (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨hv0, harr _ _ (Or.inl rfl) (by omega), harr _ _ (Or.inr (by omega)) (by omega), h0⟩
      · exact ⟨hv1, harr _ _ (Or.inl rfl) (by omega), harr _ _ (Or.inr (by omega)) (by omega), h0⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      have hltOut : P (ltOut (Λ.vAux R .sorted inst 0) Layout.vFF (Λ.τ + Λ.W)) := by
        unfold ltOut
        split_ifs
        · exact h1
        · rw [Nat.add_sub_assoc (by omega)]
          exact hv _ (by omega)
      have heqOut : P (eqOut (Λ.vAux R .sorted inst 0 + 5 * (Λ.τ + Λ.W)) Layout.vTT Λ.W) := by
        unfold eqOut
        split_ifs
        · exact h0
        · rw [Nat.add_assoc, Nat.add_sub_assoc (by omega)]
          exact hv _ (by omega)
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact ⟨h0, hltOut, h0, h0⟩
      · exact ⟨h0, heqOut, hv0, h0⟩
      · exact ⟨h0, heqOut, hv1, h0⟩
      · exact ⟨h0, harr _ _ (Or.inl rfl) (by omega), heqOut, h0⟩
      · exact ⟨h0, harr _ _ (Or.inl rfl) (by omega), heqOut, h0⟩

private theorem gateVarsValid_matchFamily_of {P : ℕ → Prop} {Λ : Layout} {R : ℕ} {fam : Family}
    {inst : ℕ} {lits : List (ℕ × Bool)} (h0 : P 0)
    (hv : ∀ i < Λ.A R, P (Λ.vAux R fam inst 0 + i)) (hlits : ∀ l ∈ lits, P l.1)
    (hlen : 2 * lits.length ≤ Λ.A R) :
    ∀ g ∈ matchGadget (Λ.vAux R fam inst 0) Layout.vTT lits ++
      [Gate.mk .assert 0 (matchOut (Λ.vAux R fam inst 0) Layout.vTT lits.length) 0 0],
      GateVarsValid P g := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact gateVarsValid_matchGadget h0 h0 hlits (fun i hi => hv i (by omega)) g hg
  · simp only [List.mem_singleton] at hg; subst hg
    refine ⟨h0, ?_, h0, h0⟩
    unfold matchOut; split_ifs
    · exact h0
    · rw [Nat.add_sub_assoc (by omega)]; exact hv _ (by omega)

private theorem gateVarsValid_famGates_step_of {P : ℕ → Prop} (Λ : Layout) (D : MachineData)
    (X : ℕ → Option Bool) {inst : ℕ} (h0 : P 0) (h1 : P 1)
    (hv : ∀ i < Λ.A D.pairs.length, P (Λ.vAux D.pairs.length .step inst 0 + i))
    (hrec : ∀ i < Λ.C, P (Λ.vRec inst i) ∧ P (Λ.vRec (inst + 1) i)) :
    ∀ g ∈ Λ.famGates D X .step inst, GateVarsValid P g := by
  set R := D.pairs.length
  have hA_def := A_eq Λ R
  have hpats : ∀ π ∈ Λ.stepPats D inst, π.length = 2 * Λ.C ∧ ∀ l ∈ π, P l.1 := fun π hπ => by
    simp only [Layout.stepPats, List.mem_map] at hπ
    obtain ⟨bs, -, rfl⟩ := hπ
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_map, List.mem_range] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    dsimp only
    split_ifs with hic
    · exact (hrec i hic).1
    · exact (hrec (i - Λ.C) (by omega)).2
  have hplen : (Λ.stepPats D inst).length = R := by simp [Layout.stepPats, R]
  have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact gateVarsValid_tableGadget h0 h0 h1 hpats
      (fun i hi => hv i (by
        rw [hplen, hmul] at hi
        omega)) g hg
  · simp only [Layout.famCons, List.mem_singleton] at hg
    subst hg
    refine ⟨h0, ?_, h0, h0⟩
    unfold tableOut
    split_ifs
    · exact h1
    · rw [Nat.add_assoc, Nat.add_sub_assoc (by omega)]
      exact hv _ (by
        rw [hplen, hmul]
        omega)

private theorem gateVarsValid_famGates_workMove_of {P : ℕ → Prop} (Λ : Layout) (D : MachineData)
    (X : ℕ → Option Bool) {inst : ℕ} (h0 : P 0)
    (hv : ∀ i < Λ.A D.pairs.length, P (Λ.vAux D.pairs.length .workMove inst 0 + i))
    (htape : P (Λ.vRec (inst / Λ.k) (Λ.offTape (inst % Λ.k) + 4)) ∧
      P (Λ.vRec (inst / Λ.k) (Λ.offTape (inst % Λ.k) + 5)))
    (hpos : ∀ i < Λ.W, P (Λ.vRec (inst / Λ.k) (Λ.offPos (inst % Λ.k) + i)) ∧
      P (Λ.vRec (inst / Λ.k + 1) (Λ.offPos (inst % Λ.k) + i))) :
    ∀ g ∈ Λ.famGates D X .workMove inst, GateVarsValid P g := by
  set R := D.pairs.length
  have hA_def := A_eq Λ R
  have hps : ∀ p ∈ Λ.posPairs (inst / Λ.k) (inst % Λ.k), P p.1 ∧ P p.2 := fun p hp => by
    simp only [Layout.posPairs, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp; exact hpos i hi
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · dsimp only [Layout.famDefs] at hg
    refine gateVarsValid_addGadget h0 h0 htape.1 htape.2 hps (fun i hi => hv i ?_) g hg
    simp only [Layout.posPairs, List.length_map, List.length_range] at hi; omega
  · simp only [Layout.famCons, List.mem_singleton] at hg; subst hg
    refine ⟨h0, ?_, h0, h0⟩
    unfold addOut; split_ifs
    · exact h0
    · rw [Nat.add_sub_assoc (by omega)]; exact hv _ (by omega)

private theorem gateVarsValid_famGates (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    (hD : D.Fits Λ) {fam : Family} {inst : ℕ} (hinst : inst < Λ.count fam) :
    ∀ g ∈ Λ.famGates D X fam inst, GateVarsValid (IsValidLayoutVar Λ D.pairs.length) g := by
  set R := D.pairs.length
  set P := IsValidLayoutVar Λ R
  have h0 : P 0 := Or.inl rfl
  have h1 : P 1 := Or.inr (Or.inl rfl)
  have hN := Λ.two_le_N
  have hC := Λ.C_le_RB
  have hS : Λ.S + 8 ≤ Λ.C := Nat.le_add_right _ _
  have hA_def := A_eq Λ R
  have hrec (t f : ℕ) (ht : t < Λ.N) (hf : f < Λ.RB) : P (Λ.vRec t f) :=
    Or.inr (Or.inr (Or.inl ⟨t, ht, f, hf, rfl⟩))
  intro g hg
  cases fam with
  | consts =>
    have hv := isValidLayoutVar_vAux_add Λ R (fam := .consts) (by decide) hinst
    simp only [Layout.famGates, Layout.famDefs, Layout.famCons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨by simpa using hv 0 (by omega), h1, h0, h0⟩
    · exact ⟨h0, h0, h0, h0⟩
    · exact ⟨h0, by simpa using hv 0 (by omega), h0, h0⟩
  | init =>
    have hq0 := hD.q0
    have hlits : ∀ l ∈ Λ.initLits D, P l.1 := fun l hl => by
      simp only [Layout.initLits, List.mem_append, List.mem_flatMap, List.mem_range] at hl
      rcases hl with (hl | ⟨j, hj, hl⟩) | hl
      · exact isValidLayoutVar_fieldLits Λ R Λ.N_pos (by omega) l hl
      · exact isValidLayoutVar_fieldLits Λ R Λ.N_pos
          (by simpa only [BitString.length_lowBits] using Λ.offPos_add_W_le_RB hj) l hl
      · exact isValidLayoutVar_fieldLits Λ R Λ.N_pos
          (by simpa only [Layout.length_two] using (by omega : Λ.S + 6 + 2 ≤ Λ.RB)) l hl
    have hlen : (Λ.initLits D).length = Λ.S + Λ.k * Λ.W + 2 := by
      simp only [Layout.initLits, List.length_append, List.length_flatMap, Layout.length_fieldLits,
        BitString.length_lowBits, Layout.length_two, hq0, List.map_const', List.sum_replicate,
        List.length_range, smul_eq_mul]
    exact gateVarsValid_matchFamily_of h0
      (isValidLayoutVar_vAux_add Λ R (by decide) hinst) hlits (by omega) g hg
  | final =>
    have hhalt := hD.halt
    have hlits : ∀ l ∈ Λ.finalLits D, P l.1 := fun l hl => by
      simp only [Layout.finalLits, List.mem_append] at hl
      rcases hl with hl | hl
      · exact isValidLayoutVar_fieldLits Λ R (by omega) (by omega) l hl
      · exact isValidLayoutVar_fieldLits Λ R (by omega)
          (by simpa only [Layout.length_two] using (by omega : Λ.S + 6 + 2 ≤ Λ.RB)) l hl
    have hlen : (Λ.finalLits D).length = Λ.S + 2 := by
      simp only [Layout.finalLits, List.length_append, Layout.length_fieldLits, Layout.length_two,
        hhalt]
    exact gateVarsValid_matchFamily_of h0
      (isValidLayoutVar_vAux_add Λ R (by decide) hinst) hlits (by omega) g hg
  | step =>
    change inst < Λ.N - 1 at hinst
    exact gateVarsValid_famGates_step_of Λ D X h0 h1
      (isValidLayoutVar_vAux_add Λ R (fam := .step) (by decide) hinst)
      (fun i hi => ⟨hrec inst i (by omega) (by omega), hrec (inst + 1) i (by omega) (by omega)⟩)
      g hg
  | inSym =>
    have hlits : ∀ l ∈ Λ.inSymLits X inst, P l.1 :=
      isValidLayoutVar_fieldLits Λ R hinst
        (by simpa only [Layout.length_two] using (by omega : Λ.S + 2 ≤ Λ.RB))
    have hlen : (Λ.inSymLits X inst).length = 2 := by simp [Layout.inSymLits]
    exact gateVarsValid_matchFamily_of h0
      (isValidLayoutVar_vAux_add Λ R (by decide) hinst) hlits (by omega) g hg
  | workMove =>
    change inst < (Λ.N - 1) * Λ.k at hinst
    have hk_pos : 0 < Λ.k := Nat.pos_of_ne_zero fun h => by simp [h] at hinst
    have ht : inst / Λ.k < Λ.N - 1 := (Nat.div_lt_iff_lt_mul hk_pos).2 hinst
    have hj : inst % Λ.k < Λ.k := Nat.mod_lt _ hk_pos
    have hpos := Λ.offPos_add_W_le_RB hj
    have htape : Λ.offTape (inst % Λ.k) + 8 ≤ Λ.C := by unfold Layout.offTape Layout.C; omega
    exact gateVarsValid_famGates_workMove_of Λ D X h0
      (isValidLayoutVar_vAux_add Λ R (fam := .workMove) (by decide) hinst)
      ⟨hrec (inst / Λ.k) _ (by omega) (by omega), hrec (inst / Λ.k) _ (by omega) (by omega)⟩
      (fun i hi => ⟨hrec (inst / Λ.k) _ (by omega) (by omega),
        hrec (inst / Λ.k + 1) _ (by omega) (by omega)⟩) g hg
  | sorted =>
    have hj : inst / Λ.N < Λ.k := (Nat.div_lt_iff_lt_mul Λ.N_pos).2 hinst
    have hu : inst % Λ.N < Λ.N := Nat.mod_lt _ Λ.N_pos
    exact gateVarsValid_famGates_sorted_of Λ D X h0 h1
      (isValidLayoutVar_vAux_add Λ R (fam := .sorted) (by decide) hinst)
      (fun w b hw hb => isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) hb) g hg
  | switch =>
    have hb : inst % Λ.P < Λ.P := Nat.mod_lt _ Λ.P_pos
    have hw : inst / Λ.P % Λ.N < Λ.N := Nat.mod_lt _ Λ.N_pos
    have hℓ : inst / Λ.P / Λ.N % Λ.L < Λ.L := Nat.mod_lt _ Λ.L_pos
    have hj : inst / Λ.P / Λ.N / Λ.L < Λ.k :=
      (Nat.div_lt_iff_lt_mul Λ.L_pos).2
        ((Nat.div_lt_iff_lt_mul Λ.N_pos).2 ((Nat.div_lt_iff_lt_mul Λ.P_pos).2 hinst))
    rw [List.mem_singleton.mp hg]
    exact ⟨isValidLayoutVar_arrAt Λ R hj (ℓ := inst / Λ.P / Λ.N % Λ.L + 1) (by omega) hw hb,
      isValidLayoutVar_arrAt Λ R hj (ℓ := inst / Λ.P / Λ.N % Λ.L) (by omega)
        (partner_lt (Λ.expo_lt hℓ) hw) hb,
      isValidLayoutVar_arrAt Λ R hj (ℓ := inst / Λ.P / Λ.N % Λ.L) (by omega) hw hb,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, hj, _, hℓ, _, lt_of_le_of_lt (low_le _ _) hw, rfl⟩))))⟩

private theorem isValidLayoutVar_of_mem_clauseAt (Λ : Layout) (D : MachineData)
    (X : ℕ → Option Bool) (hD : D.Fits Λ) {i : ℕ} {l : ℕ × Bool}
    (hl : l ∈ Λ.clauseAt D X i) : IsValidLayoutVar Λ D.pairs.length l.1 := by
  unfold Layout.clauseAt Layout.blockClause at hl
  split_ifs at hl with hc hb
  · rw [Layout.countAt_index] at hc
    rw [Layout.famGatesAt_index] at hl
    exact gateVarsValid_mem_clause
      (gateVarsValid_famGates Λ D X hD (by omega : i / 4 < Λ.count .switch) _
        (List.getD_mem default Nat.one_pos)) hl
  · obtain ⟨hinst, hj⟩ := hb
    obtain ⟨fam, hfam⟩ := Family.exists_index_eq (Λ.lt_eight_of_lt_countAt hinst)
    rw [← hfam, Λ.countAt_index fam] at hinst
    rw [← hfam, Layout.famGatesAt_index] at hj hl
    exact gateVarsValid_mem_clause
      (gateVarsValid_famGates Λ D X hD hinst _ (List.getD_mem default hj)) hl
  · simp only [Layout.tautClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> exact Or.inl rfl

/-! ### Packed `PolySuccinctReduction` and satisfiability equivalence -/

/-- Packed `i`-th clause of `Layout.clauseAt` under `packVar`. -/
@[expose] def packedClauseAt (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool) (i : ℕ) :
    Clause ℕ :=
  (Λ.clauseAt D X i).relabel (packVar Λ D.pairs.length)

/-- Bit-packed CNF formula matching `Layout.formula` up to `packVar` relabeling. -/
@[expose] def packedFormula (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool) : CNF ℕ :=
  (List.range (2 ^ Λ.addressBits D.pairs.length)).map (packedClauseAt Λ D X)

private theorem eval_packedFormula_eq (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    (a : ℕ → Bool) :
    (packedFormula Λ D X).eval a = (Λ.formula D X).eval (a ∘ packVar Λ D.pairs.length) := by
  rw [Bool.eq_iff_iff, packedFormula, Layout.formula, CNF.eval_map_eq_true_iff,
    CNF.eval_map_eq_true_iff]
  exact forall₂_congr fun i _ => by simp only [packedClauseAt, Clause.eval_relabel]

/-- Satisfiability equivalence between `packedFormula` and `Layout.formula`. -/
theorem satisfiable_packedFormula_iff (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    (hD : D.Fits Λ) :
    (packedFormula Λ D X).Satisfiable ↔ (Λ.formula D X).Satisfiable := by
  constructor
  · rintro ⟨a, ha⟩
    rw [eval_packedFormula_eq] at ha
    exact ⟨a ∘ packVar Λ D.pairs.length, ha⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ ∘ unpackVar Λ D.pairs.length, ?_⟩
    rw [eval_packedFormula_eq, ← hσ]
    refine CNF.eval_congr fun v hv => ?_
    obtain ⟨c, hc, s, hvs⟩ := CNF.mem_vars.1 hv
    rw [Layout.formula, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    have hval := isValidLayoutVar_of_mem_clauseAt Λ D X hD hvs
    simp only [Function.comp_apply, (packVar_low_high_spec Λ D.pairs.length hval).1]

/-! ### Polynomial-time certificates for `packedWidthR`, `packVar`, and `packedClauseAt` -/

section PackedPolyTime

open Layout

attribute [local irreducible] encUnary encNat encBool Layout.τ Layout.N Layout.W Layout.C
  Layout.RB Layout.P Layout.L Layout.AUX Layout.MAXI Layout.A
attribute [local fun_prop] Layout.poly_τ Layout.poly_RB Layout.poly_P Layout.poly_L
  Layout.poly_N Layout.poly_MAXI Layout.poly_AUX Layout.poly_A

/-- Computing `spec.layout (x a)` is polynomial-time when `x` is. -/
theorem computableInPolyTime_specLayout {γ : Type} {encIn : γ ↪ List Bool} (spec : PackedSpec)
    {x : γ → List Bool} (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => spec.layout (x a)) encIn Layout.encLayout := by
  unfold PackedSpec.layout
  polytime

attribute [local fun_prop] computableInPolyTime_specLayout

private theorem computableInPolyTime_packedHighBound (spec : PackedSpec) :
    ComputableInPolyTime (fun x => packedHighBound (spec.layout x) spec.D.pairs.length)
      encBits encNat := by
  have hu : ComputableInPolyTime (fun x => packedHighBound (spec.layout x) spec.D.pairs.length)
      encBits encUnary := by
    unfold packedHighBound
    polytime
  exact ComputableInPolyTime.unary_to_binary.comp hu

/-- Polynomial-time certificate for `packedWidthR`. -/
theorem computableInPolyTime_packedWidthR (spec : PackedSpec) :
    ComputableInPolyTime (fun x => packedWidthR (spec.layout x) spec.D.pairs.length)
      encBits encUnary := by
  have hclog : ComputableInPolyTime
      (fun x => Nat.clog 2 (packedHighBound (spec.layout x) spec.D.pairs.length))
      encBits encUnary :=
    ComputableInPolyTime.binary_clog_two.comp (computableInPolyTime_packedHighBound spec)
  have hτ : ComputableInPolyTime (fun x => (spec.layout x).τ) encBits encUnary := by polytime
  exact (ComputableInPolyTime.unary_add' hτ hclog).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_packVar (spec : PackedSpec) :
    ComputableInPolyTime (fun p : List Bool × ℕ =>
        packVar (spec.layout p.1) spec.D.pairs.length p.2)
      (encProd encBits encNat) encNat := by
  let In := List Bool × ℕ
  let encIn := encProd encBits encNat
  have hN : ComputableInPolyTime (fun p : In => (spec.layout p.1).N) encIn encNat := by polytime
  have hRB : ComputableInPolyTime (fun p : In => (spec.layout p.1).RB) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hP : ComputableInPolyTime (fun p : In => (spec.layout p.1).P) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hA : ComputableInPolyTime (fun p : In => (spec.layout p.1).A spec.D.pairs.length)
      encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hM : ComputableInPolyTime (fun p : In => (spec.layout p.1).MAXI) encIn encNat := by polytime
  have hAUX : ComputableInPolyTime (fun p : In => (spec.layout p.1).AUX) encIn encNat := by polytime
  have hbranchLT : ComputableInPolyTime
      (fun p : In =>
        let Λ := spec.layout p.1
        let m := p.2 % 8
        let q := p.2 / 8
        if m = 0 then 0
        else if m = 1 then Λ.N * 8
        else if m = 2 then q / Λ.RB + Λ.N * (1 + 8 * (q % Λ.RB))
        else if m = 3 then (q / Λ.P) % Λ.N + Λ.N * (2 + 8 * ((q / Λ.P / Λ.N) * Λ.P + q % Λ.P))
        else if m = 4 then q % Λ.N + Λ.N * (3 + 8 * (q / Λ.N))
        else 0) encIn encNat := by
    clear hA hM hAUX
    polytime
  have hbranchGE : ComputableInPolyTime
      (fun p : In =>
        let Λ := spec.layout p.1
        let A := Λ.A spec.D.pairs.length
        let k' := max spec.k 1
        let r := p.2 - Λ.AUX
        let i := r % A
        let q := r / A
        let famIdx := q / Λ.MAXI
        let inst := q % Λ.MAXI
        if famIdx = 5 then (inst / k') % Λ.N + Λ.N * (4 + 8 * ((5 * k' + inst % k') * A + i))
        else inst % Λ.N + Λ.N * (5 + 8 * ((famIdx * (spec.k + 1) + inst / Λ.N) * A + i)))
      encIn encNat := by
    clear hRB hP hbranchLT
    polytime
  exact ((ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd _ _) hAUX).ite
    hbranchLT hbranchGE).of_enc_eq fun p => congrArg encNat (by
      dsimp only [packVar]
      by_cases h : p.2 < (spec.layout p.1).AUX
      · simp only [h, decide_true, ↓reduceIte]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rfl)

/-- Polynomial-time certificates for `packedClauseAt` on both the real input `x` and blank input. -/
theorem computableInPolyTime_packedClauseAt_both (spec : PackedSpec) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => packedClauseAt (spec.layout p.1) spec.D (p.1[·]?) p.2)
      (encProd encBits encNat) (encClause encNat) ∧
    ComputableInPolyTime
      (fun p : List Bool × ℕ => packedClauseAt (spec.layout p.1) spec.D (fun _ => none) p.2)
      (encProd encBits encNat) (encClause encNat) := by
  let R := spec.D.pairs.length
  have hκX : ComputableInPolyTime (fun x : List Bool => x.length + spec.κ) encBits encUnary := by
    polytime
  have hpv := computableInPolyTime_packVar spec
  have hq1 : ComputableInPolyTime (fun ⟨x, v, _⟩ => (x, v))
      (encProd encBits (encProd encNat encBool)) (encProd encBits encNat) := by polytime
  have hq2 : ComputableInPolyTime (fun ⟨_, _, b⟩ => b)
      (encProd encBits (encProd encNat encBool)) encBool := by polytime
  have hpackLit : ComputableInPolyTime
      (fun q : List Bool × (ℕ × Bool) =>
        let lit := q.2
        (packVar (spec.layout q.1) R lit.1, lit.2))
      (encProd encBits (encProd encNat encBool)) (encProd encNat encBool) :=
    ((hpv.comp hq1).prod hq2).of_enc_eq fun _ => rfl
  have hrelabel : ComputableInPolyTime
      (fun q : List Bool × Clause ℕ => q.2.relabel (packVar (spec.layout q.1) R))
      (encProd encBits (encClause encNat)) (encClause encNat) :=
    (ComputableInPolyTime.mapWith hpackLit (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => rfl
  have hcl_real := Layout.computableInPolyTime_clauseAt spec.k spec.S spec.D hκX
  have hnoneArg : ComputableInPolyTime
      (fun p : List Bool × ℕ => ((p.1.length + spec.κ, p.2), (none : Option Bool)))
      (encProd encBits encNat)
      (encProd (encProd encUnary encNat) (encOption encBool)) := by polytime
  have hcl_none : ComputableInPolyTime
      (fun p : List Bool × ℕ => (spec.layout p.1).clauseAt spec.D (fun _ => none) p.2)
      (encProd encBits encNat) (encClause encNat) :=
    ((Layout.computableInPolyTime_clauseAt_symbol spec.k spec.S spec.D).comp hnoneArg).of_enc_eq
      fun _ => rfl
  exact ⟨(hrelabel.comp ((ComputableInPolyTime.fst _ _).prod hcl_real)).of_enc_eq fun _ => rfl,
    (hrelabel.comp ((ComputableInPolyTime.fst _ _).prod hcl_none)).of_enc_eq fun _ => rfl⟩

end PackedPolyTime

private theorem packedSpec_clause_lt (spec : PackedSpec) (x : List Bool) (i : ℕ) (l : ℕ × Bool)
    (hl : l ∈ packedClauseAt (spec.layout x) spec.D (x[·]?) i) :
    l.1 < 2 ^ packedWidthR (spec.layout x) spec.D.pairs.length := by
  simp only [packedClauseAt, Clause.relabel, List.mem_map] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  have hval := isValidLayoutVar_of_mem_clauseAt (spec.layout x) spec.D (x[·]?)
    (spec.fits x.length) hl₀
  exact (packVar_low_high_spec (spec.layout x) spec.D.pairs.length hval).2.2

private theorem packedSpec_variableBits_le (spec : PackedSpec) (x : List Bool) :
    packedWidthR (spec.layout x) spec.D.pairs.length ≤
      x.length + 5 * Nat.log 2 (x.length + 2) +
        ((Layout.exists_addressBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose +
          (Layout.exists_variableBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose + 5) := by
  have h1 := packedWidthR_le_variableBits_add (spec.layout x) spec.D.pairs.length
  have h2 :=
    (Layout.exists_variableBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose_spec x.length
  dsimp only [PackedSpec.layout] at h1 ⊢
  omega

/-- Bit-packed quasilinear `PolySuccinctReduction` derived from `spec`. -/
noncomputable def PackedSpec.toReduction {H : Set (List Bool)} (spec : PackedSpec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable) :
    PolySuccinctReduction H :=
  { addressBits := fun x => (spec.layout x).addressBits spec.D.pairs.length
    variableBits := fun x => packedWidthR (spec.layout x) spec.D.pairs.length
    clause := fun p => packedClauseAt (spec.layout p.1) spec.D (p.1[·]?) p.2
    slack :=
      (Layout.exists_addressBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose +
        (Layout.exists_variableBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose + 5
    addressBits_polyTime :=
      Layout.computableInPolyTime_addressBits spec.k spec.S spec.D.pairs.length (by polytime)
    variableBits_polyTime := computableInPolyTime_packedWidthR spec
    clause_polyTime := (computableInPolyTime_packedClauseAt_both spec).1
    length_clause := fun x i => by
      simp [packedClauseAt, Clause.relabel, Layout.length_clauseAt]
    clause_lt := packedSpec_clause_lt spec
    addressBits_le := fun x =>
      ((Layout.exists_addressBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose_spec
        x.length).trans (by omega)
    variableBits_le := packedSpec_variableBits_le spec
    mem_iff := hH_iff }

/-- `variableBits` of `PackedSpec.toReduction` equals `packedWidthR`. -/
theorem PackedSpec.toReduction_variableBits {H : Set (List Bool)} (spec : PackedSpec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (x : List Bool) :
    (spec.toReduction hH_iff).variableBits x =
      packedWidthR (spec.layout x) spec.D.pairs.length := by rfl

/-- `formula` of `PackedSpec.toReduction` equals `packedFormula`. -/
theorem PackedSpec.toReduction_formula {H : Set (List Bool)} (spec : PackedSpec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (x : List Bool) :
    (spec.toReduction hH_iff).formula x = packedFormula (spec.layout x) spec.D (x[·]?) := by rfl

/-! ### Shift-equivariance of repeating gate families -/

/-- Relabel all four wire indices of a `Gate` by `f`. -/
@[expose] def gateMapVars (f : ℕ → ℕ) (g : Gate) : Gate :=
  ⟨g.op, f g.out, f g.a, f g.b, f g.c⟩

private theorem clause_gateMapVars (f : ℕ → ℕ) (g : Gate) (s : ℕ) :
    (gateMapVars f g).clause s = (g.clause s).relabel f := by
  cases g with | mk op o a b c =>
  cases op <;> unfold Gate.clause gateMapVars Clause.relabel <;>
    simp only [reduceCtorEq, ↓reduceIte] <;>
    split_ifs <;> rfl

/-- Shift the low `τ`-bit field of a non-constant packed variable by `+ t`. -/
@[expose] def shiftPacked (N t u : ℕ) : ℕ :=
  let low := u % N
  let high := u / N
  if high % 8 = 0 then u else (t + low) + N * high

private theorem shiftPacked_zero (N t : ℕ) : shiftPacked N t 0 = 0 := by
  simp [shiftPacked]

private theorem shiftPacked_const_one {N : ℕ} (hN : 0 < N) (t : ℕ) :
    shiftPacked N t (N * 8) = N * 8 := by
  unfold shiftPacked
  rw [Nat.mul_div_right 8 hN]
  simp

private theorem shiftPacked_add_mul {N t low high : ℕ} (hN : 0 < N) (hlow : low < N)
    (hne : high % 8 ≠ 0) :
    shiftPacked N t (low + N * high) = (t + low) + N * high := by
  unfold shiftPacked
  rw [Nat.add_comm low, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow,
    Nat.mul_add_div hN, Nat.div_eq_of_lt hlow, add_zero, ite_eq_right hne]

private theorem packVar_vRec_shift (Λ : Layout) (R : ℕ) {t b f : ℕ}
    (hb : b < Λ.N) (htb : t + b < Λ.N) (hf : f < Λ.RB) :
    packVar Λ R (Λ.vRec (t + b) f) = shiftPacked Λ.N t (packVar Λ R (Λ.vRec b f)) := by
  rw [packVar_vRec Λ R htb hf, packVar_vRec Λ R hb hf,
    shiftPacked_add_mul Λ.N_pos hb (by omega)]

private theorem map_prev_eq {f₁ f₂ : ℕ → ℕ} {β₁ β₂ c i m d n : ℕ} (hc : f₁ c = f₂ c)
    (hβ : ∀ k < n, f₁ (β₁ + k) = f₂ (β₂ + k)) (hd : i ≠ 0 → d ≤ m * i ∧ m * i - d < n) :
    f₁ (if i = 0 then c else β₁ + m * i - d) = f₂ (if i = 0 then c else β₂ + m * i - d) := by
  split_ifs with hi0
  · exact hc
  · obtain ⟨h1, h2⟩ := hd hi0
    rw [Nat.add_sub_assoc h1, Nat.add_sub_assoc h1]; exact hβ _ h2

private theorem map_eqGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt : ℕ}
    {ps₁ ps₂ : List (ℕ × ℕ)} (hlen : ps₁.length = ps₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt)
    (hβ : ∀ i < 2 * ps₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hps : ∀ i < ps₁.length, f₁ (ps₁.getD i (0, 0)).1 = f₂ (ps₂.getD i (0, 0)).1 ∧
      f₁ (ps₁.getD i (0, 0)).2 = f₂ (ps₂.getD i (0, 0)).2) :
    (eqGadget β₁ tt ps₁).map (gateMapVars f₁) = (eqGadget β₂ tt ps₂).map (gateMapVars f₂) := by
  unfold eqGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < ps₁.length := hlen ▸ hi
  have hp := hps i hi1
  have hβ1 : f₁ (β₁ + 2 * i + 1) = f₂ (β₂ + 2 * i + 1) := by
    rw [Nat.add_assoc, Nat.add_assoc]
    exact hβ (2 * i + 1) (by omega)
  have hprev := map_prev_eq (i := i) (m := 2) (d := 1) htt hβ fun hi0 => by omega
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hp.1, hp.2, h0, hβ (2 * i) (by omega), hβ1, hprev]

private theorem map_ltGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ ff : ℕ}
    {ps₁ ps₂ : List (ℕ × ℕ)} (hlen : ps₁.length = ps₂.length)
    (h0 : f₁ 0 = f₂ 0) (hff : f₁ ff = f₂ ff)
    (hβ : ∀ i < 5 * ps₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hps : ∀ i < ps₁.length, f₁ (ps₁.getD i (0, 0)).1 = f₂ (ps₂.getD i (0, 0)).1 ∧
      f₁ (ps₁.getD i (0, 0)).2 = f₂ (ps₂.getD i (0, 0)).2) :
    (ltGadget β₁ ff ps₁).map (gateMapVars f₁) = (ltGadget β₂ ff ps₂).map (gateMapVars f₂) := by
  unfold ltGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < ps₁.length := hlen ▸ hi
  have hp := hps i hi1
  have hβ' (k : ℕ) (hk : k < 5) : f₁ (β₁ + 5 * i + k) = f₂ (β₂ + 5 * i + k) := by
    rw [Nat.add_assoc, Nat.add_assoc]
    exact hβ (5 * i + k) (by omega)
  have hprev := map_prev_eq (i := i) (m := 5) (d := 1) hff hβ fun hi0 => by omega
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hp.1, hp.2, h0, hprev, hβ (5 * i) (by omega), hβ' 1 (by omega), hβ' 2 (by omega),
    hβ' 3 (by omega), hβ' 4 (by omega)]

private theorem map_addGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt P₁ P₂ Q₁ Q₂ : ℕ}
    {ps₁ ps₂ : List (ℕ × ℕ)} (hlen : ps₁.length = ps₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt) (hP : f₁ P₁ = f₂ P₂) (hQ : f₁ Q₁ = f₂ Q₂)
    (hβ : ∀ i < 9 * ps₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hps : ∀ i < ps₁.length, f₁ (ps₁.getD i (0, 0)).1 = f₂ (ps₂.getD i (0, 0)).1 ∧
      f₁ (ps₁.getD i (0, 0)).2 = f₂ (ps₂.getD i (0, 0)).2) :
    (addGadget β₁ tt P₁ Q₁ ps₁).map (gateMapVars f₁) =
      (addGadget β₂ tt P₂ Q₂ ps₂).map (gateMapVars f₂) := by
  unfold addGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < ps₁.length := hlen ▸ hi
  have hp := hps i hi1
  have hβ' (k : ℕ) (hk : k < 9) : f₁ (β₁ + 9 * i + k) = f₂ (β₂ + 9 * i + k) := by
    rw [Nat.add_assoc, Nat.add_assoc]
    exact hβ (9 * i + k) (by omega)
  have hsub (d : ℕ) (hd : 1 ≤ d) (hd9 : d ≤ 8) :=
    map_prev_eq (i := i) (m := 9) (d := d) htt hβ fun hi0 => by omega
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hp.1, hp.2, h0, hP, hQ,
    hsub 8 (by omega) (by omega), hsub 5 (by omega) (by omega), hsub 1 (by omega) (by omega),
    hβ (9 * i) (by omega), hβ' 1 (by omega), hβ' 2 (by omega), hβ' 3 (by omega), hβ' 4 (by omega),
    hβ' 5 (by omega), hβ' 6 (by omega), hβ' 7 (by omega), hβ' 8 (by omega)]

private theorem map_matchGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt : ℕ}
    {l₁ l₂ : List (ℕ × Bool)} (hlen : l₁.length = l₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt)
    (hβ : ∀ i < 2 * l₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hl : ∀ i < l₁.length, f₁ (l₁.getD i (0, true)).1 = f₂ (l₂.getD i (0, true)).1 ∧
      (l₁.getD i (0, true)).2 = (l₂.getD i (0, true)).2) :
    (matchGadget β₁ tt l₁).map (gateMapVars f₁) =
      (matchGadget β₂ tt l₂).map (gateMapVars f₂) := by
  unfold matchGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < l₁.length := hlen ▸ hi
  have hli := hl i hi1
  have hβ1 : f₁ (β₁ + 2 * i + 1) = f₂ (β₂ + 2 * i + 1) := by
    rw [Nat.add_assoc, Nat.add_assoc]
    exact hβ (2 * i + 1) (by omega)
  have hprev := map_prev_eq (i := i) (m := 2) (d := 1) htt hβ fun hi0 => by omega
  have harg : f₁ (if (l₁.getD i (0, true)).2 then (l₁.getD i (0, true)).1 else β₁ + 2 * i) =
      f₂ (if (l₂.getD i (0, true)).2 then (l₂.getD i (0, true)).1 else β₂ + 2 * i) := by
    rw [hli.2]
    split_ifs
    · exact hli.1
    · exact hβ (2 * i) (by omega)
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hli.1, h0, hprev, harg, hβ (2 * i) (by omega), hβ1]

private theorem map_tableGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt ff w : ℕ}
    {p₁ p₂ : List (List (ℕ × Bool))} (hlen : p₁.length = p₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt) (hff : f₁ ff = f₂ ff)
    (hβ : ∀ i < 2 * w * p₁.length + p₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hp : ∀ r < p₁.length, (p₁.getD r []).length = w ∧ (p₂.getD r []).length = w ∧
      ∀ i < w, f₁ ((p₁.getD r []).getD i (0, true)).1 = f₂ ((p₂.getD r []).getD i (0, true)).1 ∧
        ((p₁.getD r []).getD i (0, true)).2 = ((p₂.getD r []).getD i (0, true)).2) :
    (tableGadget β₁ tt ff w p₁).map (gateMapVars f₁) =
      (tableGadget β₂ tt ff w p₂).map (gateMapVars f₂) := by
  unfold tableGadget
  rw [List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, List.map_map,
    List.map_map, hlen]
  congr 1
  · refine congrArg List.flatten (List.map_congr_left fun r hr => ?_)
    rw [List.mem_range] at hr
    have hr1 : r < p₁.length := hlen ▸ hr
    obtain ⟨hl1, hl2, hri⟩ := hp r hr1
    refine map_matchGadget_gateMapVars (hl1.trans hl2.symm) h0 htt (fun i hi => ?_)
      (fun i hi => hri i (hl1 ▸ hi))
    rw [Nat.add_assoc, Nat.add_assoc]
    have hmul : 2 * w * r + 2 * w ≤ 2 * w * p₁.length := by nlinarith
    exact hβ (2 * w * r + i) (by omega)
  · refine List.map_congr_left fun r hr => ?_
    rw [List.mem_range] at hr
    have hr1 : r < p₁.length := hlen ▸ hr
    obtain ⟨hl1, hl2, _⟩ := hp r hr1
    simp only [Function.comp_apply, gateMapVars, ← hlen]
    have h1 : f₁ (β₁ + 2 * w * p₁.length + r) = f₂ (β₂ + 2 * w * p₁.length + r) := by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact hβ _ (by omega)
    have h2 : f₁ (if r = 0 then ff else β₁ + 2 * w * p₁.length + r - 1) =
        f₂ (if r = 0 then ff else β₂ + 2 * w * p₁.length + r - 1) := by
      split_ifs with hr0
      · exact hff
      · rw [Nat.add_assoc, Nat.add_assoc, add_sub_assoc_one (a := β₁) (by omega),
          add_sub_assoc_one (a := β₂) (by omega)]
        exact hβ _ (by omega)
    have h3 : f₁ (matchOut (β₁ + 2 * w * r) tt (p₁.getD r []).length) =
        f₂ (matchOut (β₂ + 2 * w * r) tt (p₂.getD r []).length) := by
      rw [hl1, hl2]
      unfold matchOut
      split_ifs with hw0
      · exact htt
      · have hmul : 2 * w * r + 2 * w ≤ 2 * w * p₁.length := by nlinarith
        rw [Nat.add_assoc, Nat.add_assoc, add_sub_assoc_one (a := β₁) (by omega),
          add_sub_assoc_one (a := β₂) (by omega)]
        exact hβ _ (by omega)
    rw [h0, h1, h2, h3]

/-- Block clause index in `Layout.clauseAt` for `fam ≠ .switch`. -/
@[expose] def blockClauseIdx (Λ : Layout) (R : ℕ) (fam : Family) (inst gIdx s : ℕ) : ℕ :=
  4 * Λ.count .switch + (((fam.index * Λ.MAXI + inst) * Λ.G R + gIdx) * 4 + s)

private theorem clauseAt_blockClauseIdx (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {fam : Family} (hfam : fam ≠ .switch) {inst gIdx s : ℕ}
    (hinst : inst < Λ.count fam) (hg : gIdx < Λ.G D.pairs.length) (hs : s < 4) :
    Λ.clauseAt D X (blockClauseIdx Λ D.pairs.length fam inst gIdx s) =
      if gIdx < (Λ.famGates D X fam inst).length then
        ((Λ.famGates D X fam inst).getD gIdx default).clause s
      else Layout.tautClause := by
  obtain ⟨h4d, h4m⟩ := div_mod_mul_add
    (a := (fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + gIdx) hs
  obtain ⟨hGd, hGm⟩ := div_mod_mul_add (a := fam.index * Λ.MAXI + inst) hg
  obtain ⟨hId, hIm⟩ := div_mod_mul_add (a := fam.index)
    (lt_of_lt_of_le hinst (Λ.count_le_MAXI hfam))
  unfold blockClauseIdx Layout.clauseAt
  rw [Λ.countAt_index .switch, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold Layout.blockClause
  rw [h4d, h4m, hGd, hGm, hId, hIm, Λ.countAt_index fam, Λ.famGatesAt_index]
  simp only [hinst, true_and]

/-- Lift gate-list shift-equivariance to clause-level `shiftPacked` relabeling. -/
theorem packedClauseAt_eq_relabel_of_gateMapVars (Λ : Layout) (D : MachineData)
    (X₁ X₂ : ℕ → Option Bool) {fam : Family} (hfam : fam ≠ .switch)
    {inst₁ inst₂ gIdx s t : ℕ} (hinst₁ : inst₁ < Λ.count fam) (hinst₂ : inst₂ < Λ.count fam)
    (hg : gIdx < Λ.G D.pairs.length) (hs : s < 4)
    (hmap : (Λ.famGates D X₁ fam inst₁).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D X₂ fam inst₂).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v)))) :
    packedClauseAt Λ D X₁ (blockClauseIdx Λ D.pairs.length fam inst₁ gIdx s) =
      (packedClauseAt Λ D X₂ (blockClauseIdx Λ D.pairs.length fam inst₂ gIdx s)).relabel
        (shiftPacked Λ.N t) := by
  have hlen : (Λ.famGates D X₁ fam inst₁).length = (Λ.famGates D X₂ fam inst₂).length := by
    have := congrArg List.length hmap
    simpa only [List.length_map] using this
  unfold packedClauseAt
  rw [clauseAt_blockClauseIdx Λ D X₁ hfam hinst₁ hg hs,
    clauseAt_blockClauseIdx Λ D X₂ hfam hinst₂ hg hs, hlen]
  split_ifs with hlt
  · have hget : gateMapVars (packVar Λ D.pairs.length)
        ((Λ.famGates D X₁ fam inst₁).getD gIdx default) =
      gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))
        ((Λ.famGates D X₂ fam inst₂).getD gIdx default) := by
      have heq := congrArg (fun l => l[gIdx]?) hmap
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem (hlt.trans_eq hlen.symm), List.getElem?_eq_getElem hlt] at heq
      rw [List.getD_eq_getElem _ _ (hlt.trans_eq hlen.symm), List.getD_eq_getElem _ _ hlt]
      exact Option.some.inj (by simpa only [Option.map_some] using heq)
    have hcl := congrArg (fun g => g.clause s) hget
    rw [clause_gateMapVars, clause_gateMapVars] at hcl
    rw [hcl]
    simp only [Clause.relabel, List.map_map]
    rfl
  · simp only [Layout.tautClause, Clause.relabel, List.map_cons, List.map_nil, Prod.map,
      packVar_zero, shiftPacked_zero, id_eq]

private theorem packVar_shift_consts (Λ : Layout) (R t : ℕ) :
    packVar Λ R 0 = shiftPacked Λ.N t (packVar Λ R 0) ∧
    packVar Λ R 1 = shiftPacked Λ.N t (packVar Λ R 1) :=
  ⟨by rw [packVar_zero, shiftPacked_zero],
   by rw [packVar_one, shiftPacked_const_one Λ.N_pos]⟩

private theorem packVar_vAux_shift_ne_workMove (Λ : Layout) (R : ℕ) {fam : Family}
    (hsw : fam ≠ .switch) (hwm : fam ≠ .workMove) {t inst₁ inst₂ : ℕ}
    (h1 : inst₁ < Λ.count fam) (h2 : inst₂ < Λ.count fam)
    (hdiv : inst₁ / Λ.N = inst₂ / Λ.N) (hmod : inst₁ % Λ.N = t + inst₂ % Λ.N)
    {i : ℕ} (hi : i < Λ.A R) :
    packVar Λ R (Λ.vAux R fam inst₁ 0 + i) =
      shiftPacked Λ.N t (packVar Λ R (Λ.vAux R fam inst₂ 0 + i)) := by
  rw [show Λ.vAux R fam inst₁ 0 + i = Λ.vAux R fam inst₁ i by unfold Layout.vAux; omega,
    show Λ.vAux R fam inst₂ 0 + i = Λ.vAux R fam inst₂ i by unfold Layout.vAux; omega,
    packVar_vAux_ne_workMove Λ R hsw hwm h1 hi, packVar_vAux_ne_workMove Λ R hsw hwm h2 hi,
    hdiv, hmod, shiftPacked_add_mul Λ.N_pos (Nat.mod_lt _ Λ.N_pos) (by omega)]

/-- Shift-equivariance of the `.step` gate family. -/
theorem famGates_step_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t : ℕ} (ht : t < Λ.N - 1) :
    (Λ.famGates D X .step t).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .step 0).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N
  have hN0 := Λ.N_pos
  have hC := Λ.C_le_RB
  have hA := A_eq Λ R
  obtain ⟨h0, h1⟩ := packVar_shift_consts Λ R t
  have hβ (i : ℕ) (hi : i < Λ.A R) :=
    packVar_vAux_shift_ne_workMove Λ R (fam := .step) (by decide) (by decide) ht
      (Nat.sub_pos_of_lt hN) (by rw [Nat.div_eq_of_lt (by omega), Nat.zero_div])
      (by rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod, Nat.add_zero]) hi
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [List.map_append, List.map_append]
  congr 1
  · have hplen : (Λ.stepPats D t).length = R := by simp [Layout.stepPats, R]
    have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
    refine map_tableGadget_gateMapVars (by simp [Layout.stepPats]) h0 h0 h1
      (fun i hi => hβ i (by
        rw [hplen, hmul] at hi
        omega)) fun r hr => ?_
    have hrD : r < D.pairs.length := by simpa [Layout.stepPats] using hr
    have hget (m : ℕ) : (Λ.stepPats D m).getD r [] = (List.range (2 * Λ.C)).map fun i =>
        (if i < Λ.C then Λ.vRec m i else Λ.vRec (m + 1) (i - Λ.C),
          (D.pairs[r]'hrD).getD i false) := by
      rw [List.getD_eq_getElem?_getD, Layout.stepPats, List.getElem?_map,
        List.getElem?_eq_getElem hrD, Option.map_some, Option.getD_some]
    rw [hget t, hget 0]
    refine ⟨by simp, by simp, fun i hi => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, and_true]
    split_ifs
    · simpa only [Nat.add_zero] using packVar_vRec_shift Λ R hN0 (by omega) (by omega)
    · exact packVar_vRec_shift Λ R (by omega) (by omega) (by omega)
  · simp only [List.map_cons, List.map_nil, gateMapVars, Layout.stepPats, List.length_map]
    have hout : packVar Λ R (tableOut (Λ.vAux R .step t 0) Layout.vFF (2 * Λ.C) R) =
        shiftPacked Λ.N t (packVar Λ R (tableOut (Λ.vAux R .step 0 0) Layout.vFF (2 * Λ.C) R)) := by
      unfold tableOut
      split_ifs
      · exact h1
      · have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
        rw [Nat.add_assoc, Nat.add_assoc, add_sub_assoc_one (a := Λ.vAux R .step t 0) (by omega),
          add_sub_assoc_one (a := Λ.vAux R .step 0 0) (by omega)]
        exact hβ _ (by omega)
    rw [← h0, hout]

/-- Shift-equivariance of the blank `.inSym` gate family. -/
theorem famGates_inSym_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t : ℕ} (ht : t < Λ.N) (hXt : X t = none) :
    (Λ.famGates D X .inSym t).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .inSym 0).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN0 := Λ.N_pos; have hC := Λ.C_le_RB; have hA := A_eq Λ R
  have hS : Λ.S + 8 ≤ Λ.C := by unfold Layout.C; omega
  obtain ⟨h0, _⟩ := packVar_shift_consts Λ R t
  have hβ (i : ℕ) (hi : i < Λ.A R) :=
    packVar_vAux_shift_ne_workMove Λ R (fam := .inSym) (by decide) (by decide) ht hN0
      (by rw [Nat.div_eq_of_lt ht, Nat.zero_div])
      (by rw [Nat.mod_eq_of_lt ht, Nat.zero_mod, Nat.add_zero]) hi
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [List.map_append, List.map_append]
  congr 1
  · refine map_matchGadget_gateMapVars (by simp [Layout.inSymLits]) h0 h0
      (fun i hi => hβ i (by simp [Layout.inSymLits] at hi; omega)) fun i hi => ?_
    have hi2 : i < 2 := by simpa [Layout.inSymLits] using hi
    simp only [Layout.inSymLits, Layout.fieldLits, Layout.length_two, hXt,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi2,
      Option.map_some, Option.getD_some, and_true]
    simpa only [Nat.add_zero] using packVar_vRec_shift Λ R hN0 (by omega) (by omega)
  · simp only [List.map_cons, List.map_nil, gateMapVars, Layout.inSymLits,
      Layout.length_fieldLits, Layout.length_two]
    have hout : packVar Λ R (matchOut (Λ.vAux R .inSym t 0) Layout.vTT 2) =
        shiftPacked Λ.N t (packVar Λ R (matchOut (Λ.vAux R .inSym 0 0) Layout.vTT 2)) := by
      unfold matchOut
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [add_sub_assoc_one (by decide), add_sub_assoc_one (by decide)]
      exact hβ 3 (by omega)
    rw [← h0, hout]

/-- Shift-equivariance of the `.workMove` gate family. -/
theorem famGates_workMove_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t j : ℕ} (ht : t < Λ.N - 1) (hj : j < Λ.k) :
    (Λ.famGates D X .workMove (t * Λ.k + j)).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .workMove j).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N
  have hN0 := Λ.N_pos
  have hC := Λ.C_le_RB
  have hA := A_eq Λ R
  have htape : Λ.offTape j + 8 ≤ Λ.C := by
    unfold Layout.offTape Layout.C
    omega
  have hpos := Λ.offPos_add_W_le_RB hj
  obtain ⟨h0, _⟩ := packVar_shift_consts Λ R t
  obtain ⟨hdiv, hmod⟩ := div_mod_mul_add (a := t) hj
  have hβ (i : ℕ) (hi : i < Λ.A R) :
      packVar Λ R (Λ.vAux R .workMove (t * Λ.k + j) 0 + i) =
        shiftPacked Λ.N t (packVar Λ R (Λ.vAux R .workMove j 0 + i)) := by
    rw [show Λ.vAux R .workMove (t * Λ.k + j) 0 + i = Λ.vAux R .workMove (t * Λ.k + j) i from
        Nat.add_zero _ ▸ rfl,
      show Λ.vAux R .workMove j 0 + i = Λ.vAux R .workMove (0 * Λ.k + j) i by
        simp only [Layout.vAux, Nat.add_zero, Nat.zero_mul, Nat.zero_add],
      packVar_vAux_workMove Λ R ht hj hi, packVar_vAux_workMove Λ R (by omega) hj hi,
      shiftPacked_add_mul hN0 hN0 (by omega), Nat.add_zero]
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [List.map_append, List.map_append, hdiv, hmod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  congr 1
  · refine map_addGadget_gateMapVars (by simp [Layout.posPairs]) h0 h0
      (by simpa only [Nat.add_zero] using packVar_vRec_shift Λ R hN0 (by omega) (by omega))
      (by simpa only [Nat.add_zero] using packVar_vRec_shift Λ R hN0 (by omega) (by omega))
      (fun i hi => hβ i (by
        simp [Layout.posPairs] at hi
        omega)) fun i hi => ?_
    have hiW : i < Λ.W := by simpa [Layout.posPairs] using hi
    simp only [Layout.posPairs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hiW, Option.map_some, Option.getD_some]
    exact ⟨by simpa only [Nat.add_zero] using packVar_vRec_shift Λ R hN0 (by omega) (by omega),
      packVar_vRec_shift Λ R (by omega) (by omega) (by omega)⟩
  · simp only [List.map_cons, List.map_nil, gateMapVars]
    have hout : packVar Λ R (addOut (Λ.vAux R .workMove (t * Λ.k + j) 0) Layout.vTT Λ.W) =
        shiftPacked Λ.N t (packVar Λ R (addOut (Λ.vAux R .workMove j 0) Layout.vTT Λ.W)) := by
      unfold addOut
      split_ifs
      · exact h0
      · rw [add_sub_assoc_one (by omega), add_sub_assoc_one (by omega)]
        exact hβ _ (by omega)
    rw [← h0, hout]

/-- Shift-equivariance of the `.sorted` gate family at `u = t + 1 ≥ 1`. -/
theorem famGates_sorted_succ_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t j : ℕ} (ht : t < Λ.N - 1) (hj : j < Λ.k) :
    (Λ.famGates D X .sorted (j * Λ.N + (t + 1))).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .sorted (j * Λ.N + 1)).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N
  have hN0 := Λ.N_pos
  have hL0 := Λ.L_pos
  have hA := A_eq Λ R
  have hP_def : Λ.P = Λ.τ + Λ.W + 4 := rfl
  obtain ⟨h0, h1⟩ := packVar_shift_consts Λ R t
  have ht1 : t + 1 < Λ.N := by omega
  obtain ⟨hdiv_t, hmod_t⟩ := div_mod_mul_add (a := j) ht1
  obtain ⟨hdiv_1, hmod_1⟩ := div_mod_mul_add (a := j) (by omega : 1 < Λ.N)
  have hβ (i : ℕ) (hi : i < Λ.A R) :=
    packVar_vAux_shift_ne_workMove Λ R (fam := .sorted) (by decide) (by decide)
      (show j * Λ.N + (t + 1) < Λ.k * Λ.N by nlinarith)
      (show j * Λ.N + 1 < Λ.k * Λ.N by nlinarith)
      (by rw [hdiv_t, hdiv_1]) (by rw [hmod_t, hmod_1]) hi
  have harr (m b : ℕ) (hm : m < Λ.N) (htm : t + m < Λ.N) (hb : b < Λ.P) :
      packVar Λ R (Λ.arrAt j Λ.L (t + m) b) =
        shiftPacked Λ.N t (packVar Λ R (Λ.arrAt j Λ.L m b)) := by
    simp only [Layout.arrAt, Nat.ne_of_gt hL0, ↓reduceIte]
    rw [packVar_vArr Λ R hj (by omega) htm hb, packVar_vArr Λ R hj (by omega) hm hb,
      shiftPacked_add_mul hN0 hm (by omega)]
  have harr0 (b : ℕ) (hb : b < Λ.P) :
      packVar Λ R (Λ.arrAt j Λ.L t b) = shiftPacked Λ.N t (packVar Λ R (Λ.arrAt j Λ.L 0 b)) := by
    simpa only [Nat.add_zero] using harr 0 b hN0 (by omega) hb
  have hx0 : packVar Λ R (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W) =
      shiftPacked Λ.N t (packVar Λ R
        (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W)) := by
    rw [Nat.add_assoc, Nat.add_assoc]
    exact hβ _ (by omega)
  have hx1 :
      packVar Λ R (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W + 1) =
      shiftPacked Λ.N t (packVar Λ R
        (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W + 1)) := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
    exact hβ _ (by omega)
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [hmod_t, hdiv_t, hmod_1, hdiv_1]
  simp only [Nat.succ_ne_zero, one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self,
    List.map_append]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
  · refine map_ltGadget_gateMapVars (by simp [Layout.keyPairs]) h0 h1
      (fun i hi => hβ i (by
        simp [Layout.keyPairs] at hi
        omega)) fun i hi => ?_
    have hiK : i < Λ.τ + Λ.W := by simpa [Layout.keyPairs] using hi
    simp only [Layout.keyPairs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hiK, Option.map_some, Option.getD_some, Nat.add_sub_cancel, Nat.sub_self]
    exact ⟨harr0 i (by omega), harr 1 i (by omega) (by omega) (by omega)⟩
  · refine map_eqGadget_gateMapVars (by simp [Layout.samePairs]) h0 h0
      (fun i hi => by
        rw [Nat.add_assoc, Nat.add_assoc]
        exact hβ _ (by
          simp [Layout.samePairs] at hi
          omega))
      fun i hi => ?_
    have hiW : i < Λ.W := by simpa [Layout.samePairs] using hi
    simp only [Layout.samePairs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hiW, Option.map_some, Option.getD_some, Nat.add_sub_cancel, Nat.sub_self]
    exact ⟨harr0 _ (by omega), harr 1 _ (by omega) (by omega) (by omega)⟩
  · simp only [List.map_cons, List.map_nil, gateMapVars]
    rw [← h0, hx0, hx1, harr 1 _ (by omega) (by omega) (by omega),
      harr 1 _ (by omega) (by omega) (by omega), harr0 _ (by omega), harr0 _ (by omega)]
  · have hltO : packVar Λ R (ltOut (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0) Layout.vFF
        (Λ.τ + Λ.W)) =
        shiftPacked Λ.N t (packVar Λ R
          (ltOut (Λ.vAux R .sorted (j * Λ.N + 1) 0) Layout.vFF (Λ.τ + Λ.W))) := by
      unfold ltOut
      split_ifs
      · exact h1
      · rw [add_sub_assoc_one (by omega), add_sub_assoc_one (by omega)]
        exact hβ _ (by omega)
    have heqO : packVar Λ R (eqOut (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W))
          Layout.vTT Λ.W) =
        shiftPacked Λ.N t (packVar Λ R (eqOut (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W))
          Layout.vTT Λ.W)) := by
      unfold eqOut
      split_ifs
      · exact h0
      · rw [Nat.add_assoc, Nat.add_assoc, Nat.add_sub_assoc (by omega),
          Nat.add_sub_assoc (by omega)]
        exact hβ _ (by omega)
    simp only [List.map_cons, List.map_nil, gateMapVars]
    rw [← h0, hltO, heqO, hx0, hx1, harr 1 _ (by omega) (by omega) (by omega),
      harr 1 _ (by omega) (by omega) (by omega)]

/-- Every variable in the base template of `.step` (`t = 0`), `.inSym` (`t = 0`),
`.workMove` (`j`), or `.sorted` (`j * N + 1`) has `packVar % Λ.N ≤ 1` (and `= 0` for `.inSym`). -/
theorem packed_low_le_one_of_template (Λ : Layout) (D : MachineData)
    {fam : Family} {inst₀ gIdx s : ℕ} (hg : gIdx < Λ.G D.pairs.length) (hs : s < 4)
    (htempl : (fam = .step ∧ inst₀ = 0) ∨ (fam = .inSym ∧ inst₀ = 0) ∨
      (∃ j < Λ.k, fam = .workMove ∧ inst₀ = j) ∨
      (∃ j < Λ.k, fam = .sorted ∧ inst₀ = j * Λ.N + 1))
    {l : ℕ × Bool}
    (hl : l ∈ packedClauseAt Λ D (fun _ => none)
      (blockClauseIdx Λ D.pairs.length fam inst₀ gIdx s)) :
    l.1 % Λ.N ≤ 1 ∧ (fam = .inSym → l.1 % Λ.N = 0) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N
  have hC := Λ.C_le_RB
  have hsw : fam ≠ .switch := by
    rcases htempl with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide
  have hinst : inst₀ < Λ.count fam := by
    rcases htempl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, hinst0⟩ | ⟨j, hj, rfl, hinst0⟩
    · exact Nat.sub_pos_of_lt hN
    · exact Λ.N_pos
    · exact hinst0 ▸ hj.trans_le (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hN))
    · rw [hinst0]
      exact show j * Λ.N + 1 < Λ.k * Λ.N by nlinarith
  unfold packedClauseAt at hl
  rw [clauseAt_blockClauseIdx Λ D _ hsw hinst hg hs] at hl
  split_ifs at hl with hlt
  · simp only [Clause.relabel, List.mem_map] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := hl
    dsimp only [Prod.map]
    have hg_mem := List.getD_mem default hlt
    generalize (Λ.famGates D (fun _ => none) fam inst₀).getD gIdx default = g at hl₀ hg_mem
    have h0_eq : packVar Λ R 0 % Λ.N = 0 := packVar_zero Λ R ▸ Nat.zero_mod _
    have h0_le : packVar Λ R 0 % Λ.N ≤ 1 := h0_eq.trans_le (Nat.zero_le 1)
    have h1_le : packVar Λ R 1 % Λ.N ≤ 1 :=
      packVar_one Λ R ▸ (Nat.mul_mod_right Λ.N 8).trans_le (Nat.zero_le 1)
    have hvRec_mod (t f : ℕ) (ht : t < Λ.N) (hf : f < Λ.RB) :
        packVar Λ R (Λ.vRec t f) % Λ.N = t := by
      rw [packVar_vRec Λ R ht hf, (add_mul_div_mod_N (Λ := Λ) ht).2]
    have hvRec_le (t f : ℕ) (ht : t ≤ 1) (hf : f < Λ.RB) :
        packVar Λ R (Λ.vRec t f) % Λ.N ≤ 1 := (hvRec_mod t f (by omega) hf).trans_le ht
    have hvAux_add (fam' : Family) (inst' i : ℕ) :
        Λ.vAux R fam' inst' 0 + i = Λ.vAux R fam' inst' i := by
      simp only [Layout.vAux, Nat.add_zero]
    have hAux_mod {fam' : Family} (hsw' : fam' ≠ .switch) (hwm' : fam' ≠ .workMove)
        {inst' : ℕ} (hinst' : inst' < Λ.count fam') {i : ℕ} (hi : i < Λ.A R) :
        packVar Λ R (Λ.vAux R fam' inst' 0 + i) % Λ.N = inst' % Λ.N := by
      rw [hvAux_add, packVar_vAux_ne_workMove Λ R hsw' hwm' hinst' hi,
        (add_mul_div_mod_N (Λ := Λ) (Nat.mod_lt _ Λ.N_pos)).2]
    refine gateVarsValid_mem_clause
      (P := fun v => packVar Λ R v % Λ.N ≤ 1 ∧ (fam = .inSym → packVar Λ R v % Λ.N = 0)) ?_ hl₀
    rcases htempl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, hinst0⟩ | ⟨j, hj, rfl, hinst0⟩
    · exact GateVarsValid.mono (P := fun v => packVar Λ R v % Λ.N ≤ 1)
        (fun _ h => ⟨h, fun h' => nomatch h'⟩)
        (gateVarsValid_famGates_step_of (P := fun v => packVar Λ R v % Λ.N ≤ 1) Λ D _ h0_le h1_le
          (fun i hi => (hAux_mod (by decide) (by decide) hinst hi).trans_le
            ((Nat.zero_mod Λ.N).trans_le (Nat.zero_le 1)))
          (fun i hi => ⟨hvRec_le 0 i (by omega) (by omega), hvRec_le 1 i le_rfl (by omega)⟩)
          g hg_mem)
    · have hS : Λ.S + 8 ≤ Λ.C := Nat.le_add_right _ _
      have hA4 : 4 ≤ Λ.A D.pairs.length := Nat.le_add_left _ _
      refine GateVarsValid.mono (P := fun v => packVar Λ R v % Λ.N = 0)
        (fun _ h => ⟨by omega, fun _ => h⟩)
        (gateVarsValid_matchFamily_of (P := fun v => packVar Λ R v % Λ.N = 0) h0_eq
          (fun i hi => (hAux_mod (by decide) (by decide) hinst hi).trans (Nat.zero_mod _))
          (fun l' hl' => ?_)
          (by simpa only [Layout.inSymLits, Layout.length_fieldLits, Layout.length_two] using hA4)
          g hg_mem)
      simp only [Layout.inSymLits, Layout.fieldLits, List.mem_map, List.mem_range,
        Layout.length_two] at hl'
      obtain ⟨i, hi, rfl⟩ := hl'
      exact hvRec_mod 0 _ Λ.N_pos (by omega)
    · rw [hinst0] at hinst hg_mem
      have htape : Λ.offTape j + 8 ≤ Λ.C := by
        unfold Layout.offTape Layout.C
        omega
      have hpos := Λ.offPos_add_W_le_RB hj
      refine GateVarsValid.mono (P := fun v => packVar Λ R v % Λ.N ≤ 1)
        (fun _ h => ⟨h, fun h' => nomatch h'⟩)
        (gateVarsValid_famGates_workMove_of (P := fun v => packVar Λ R v % Λ.N ≤ 1)
          Λ D _ h0_le (fun i hi => ?_) ?_ (fun i hi => ?_) g hg_mem)
      · rw [show Λ.vAux R .workMove j 0 + i = Λ.vAux R .workMove (0 * Λ.k + j) i by
            simp only [Layout.vAux, Nat.add_zero, Nat.zero_mul, Nat.zero_add],
          packVar_vAux_workMove Λ R (by omega) hj hi, (add_mul_div_mod_N (Λ := Λ) Λ.N_pos).2]
        exact Nat.zero_le 1
      · rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
        exact ⟨hvRec_le 0 _ (by omega) (by omega), hvRec_le 0 _ (by omega) (by omega)⟩
      · rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
        exact ⟨hvRec_le 0 _ (by omega) (by omega), hvRec_le 1 _ le_rfl (by omega)⟩
    · rw [hinst0] at hinst hg_mem
      obtain ⟨hdiv1, hmod1⟩ := div_mod_mul_add (a := j) (by omega : 1 < Λ.N)
      refine GateVarsValid.mono (P := fun v => packVar Λ R v % Λ.N ≤ 1)
        (fun _ h => ⟨h, fun h' => nomatch h'⟩)
        (gateVarsValid_famGates_sorted_of (P := fun v => packVar Λ R v % Λ.N ≤ 1) Λ D _ h0_le
          h1_le (fun i hi => (hAux_mod (by decide) (by decide) hinst hi).trans_le hmod1.le)
          (fun w b hw hb => ?_) g hg_mem)
      rw [hdiv1]
      rw [hmod1] at hw
      simp only [Layout.arrAt, Nat.ne_of_gt Λ.L_pos, ↓reduceIte]
      rw [packVar_vArr Λ R hj (Nat.sub_lt Λ.L_pos Nat.one_pos) (by omega) hb,
        (add_mul_div_mod_N (Λ := Λ) (by omega)).2]
      omega
  · simp only [Layout.tautClause, Clause.relabel, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hl
    rcases hl with ⟨_, rfl | rfl | rfl, rfl⟩ <;>
      exact ⟨by simp [packVar_zero], fun _ => by simp [packVar_zero]⟩

end Cslib.Complexity.BoundedTreewidthCircuitLB
