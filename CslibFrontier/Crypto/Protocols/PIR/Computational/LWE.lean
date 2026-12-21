/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.Decoding
public import CslibFrontier.Crypto.Computational.LWE.KeyGen
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# LWE / SimplePIR Single-Server Computational PIR

Single-server computational Private Information Retrieval (cPIR) from the Decision Learning With
Errors (`DecisionLWE`) assumption over power-of-two moduli `2 ^ w`, motivated by the SimplePIR
matrix construction of [HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], the [Regev2009]
LWE assumption, and the 2D matrix paradigm of [KushilevitzOstrovsky1997], tracked under #12909.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.lweBlockScale`,
  `Cslib.Crypto.Protocols.PIR.Computational.lweDecodeBlock`: block scaling factor
  `2 ^ (w - B) : ZMod (2 ^ w)` and rounding decoder modulo `2 ^ B` (guarded against `ℕ`
  subtraction underflow when `w ≤ B`).
* `Cslib.Crypto.Protocols.PIR.Computational.lweBlockMatrixCPIR`: stateless one-round 2D `r × c`
  block-matrix LWE cPIR over `Fin (2 ^ B)` entries with centered-binomial noise parameter `η`.
* `Cslib.Crypto.Protocols.PIR.Computational.lweBitMatrixCPIR`: bit-entry (`Bool`) specialization
  obtained from `lweBlockMatrixCPIR` at `B = 1` via `SingleServerCPIR.comap`.
* `Cslib.Crypto.Protocols.PIR.Computational.addScaleToCol0`: total word-level column-0 shift adding
  `2 ^ (w - B) mod 2 ^ w` to entry `(j, 0)` of a row-major fixed-width binary matrix word.
* `Cslib.Crypto.Protocols.PIR.Computational.simplePIRHint`,
  `Cslib.Crypto.Protocols.PIR.Computational.simplePIROnlineQuery`,
  `Cslib.Crypto.Protocols.PIR.Computational.simplePIROnlineAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.simplePIROnlineReconstruct`: deterministic algebraic
  offline-hint SimplePIR preprocessing split (`H = D * A` offline, `c * w` upload and `r * w`
  download online, independent of the LWE dimension `n`).

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.lweDecodeBlock_eq_of_error`: exact rounding recovery of
  `m < 2 ^ B` under `2 ^ (B + 1) * err.natAbs < 2 ^ w`, including wrap-around at `m = 0, err < 0`.
* `Cslib.Crypto.Protocols.PIR.Computational.lweDecodeBlock_one_eq_decodeResidue`: at `B = 1`,
  `lweDecodeBlock` agrees with `LWE.decodeResidue` on all canonical residues `val < 2 ^ w`.
* `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_lweDecodeBlock`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_addScaleToCol0`: uniform
  polynomial-time certificates.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_lweBlockMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_lweBitMatrixCPIR`: zero-error correctness
  under the deterministic centered-binomial support bound.
* `Cslib.Crypto.Protocols.PIR.Computational.map_addScaleToCol0_uniformEnsemble`: translation
  invariance of uniform encoded matrices under column-0 scaling shifts.
* `Cslib.Crypto.Protocols.PIR.Computational.decisionLWE_chosenIndexPrivate`: generic two-hop
  reduction from `DecisionLWE` to adaptive chosen-index privacy.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_lweBlockMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_lweBitMatrixCPIR`: adaptive
  chosen-index privacy (and hence `IsCompPrivate` via
  `SingleServerCPIR.IsChosenIndexPrivate.isCompPrivate`) from `DecisionLWE`.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_lweBlockMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_lweBitMatrixCPIR`: worst-case unframed
  one-round wire bound `(c + r) * (n κ + 1) * w κ`.
* `Cslib.Crypto.Protocols.PIR.Computational.simplePIROnline_correct_of_rowError_lt`,
  `Cslib.Crypto.Protocols.PIR.Computational.simplePIROnline_correct`: deterministic algebraic
  correctness for the SimplePIR offline-hint split, row by row under the row's own accumulated
  noise and under the worst-case centered-binomial support bound.

## Scope and modeling boundaries

* **Original formalization**: `lweBlockMatrixCPIR` and `lweBitMatrixCPIR` formalize an **original**
  stateless one-round 2D block-matrix LWE cPIR construction motivated by SimplePIR, Regev, and
  Kushilevitz–Ostrovsky (not a registered formalization of a cited theorem from
  [HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023]).
* **Modulus and noise law**: Inherits `Cslib.Crypto.DecisionLWE` at power-of-two modulus `2 ^ w κ`
  with independent centered-binomial noise `LWE.noiseLaw (w κ) (η κ)`, giving deterministic
  coordinatewise error bound `|e_k| ≤ η κ` and hence zero-error correctness.
* **Stateless vs. offline-hint models**: `lweBlockMatrixCPIR` includes the fresh public matrix `A`
  in every one-round query (total wire `(c + r) * (n κ + 1) * w κ` bits), fitting
  `SingleServerCPIR`. Section 5 (`simplePIRHint`, `simplePIROnlineQuery`, `simplePIROnlineAnswer`,
  `simplePIROnlineReconstruct`) formalizes deterministic algebraic correctness only. The
  offline-online protocol built from it in
  `CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.SimplePIR` proves sampled-noise
  statistical correctness (`isStatCorrectFor_simplePIROfflineOnline`) and adaptive multi-query
  privacy under a reused public matrix `A` (`isMultiQueryCompPrivate_simplePIROfflineOnline`);
  honest-party efficiency and `PIR.Preprocessing.Scheme` integration remain open under `#12909`.
* **Growing families**: Asymptotic families with growing matrix dimensions and honest-party
  efficiency (`SingleServerCPIRFamily.IsEfficient`) live in
  `CslibFrontier.Crypto.Protocols.PIR.Computational.LWEFamily`.

## References

This module is an **original** Lean formalization of stateless 2D block-matrix LWE cPIR and the
deterministic algebraic SimplePIR offline-hint split (no internal theorem numbers from
[HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023] are claimed).

* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023,
  pp. 3889–3905 (exact internal theorem numbering not verified against proceedings PDF).
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], JACM 56(6) (2009), Article 34, pp. 1–40.
* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal Encryption

/-! ### 1. Block Scaling and Rounding Decoder -/

/-- Scaling factor `Δ = 2 ^ (w - B)` in `ZMod (2 ^ w)` for encoding `B`-bit blocks inside a
`w`-bit power-of-two residue ring. Totalized to `1` when `w ≤ B`. -/
@[expose] def lweBlockScale (w B : ℕ) : ZMod (2 ^ w) :=
  (2 ^ (w - B) : ZMod (2 ^ w))

/-- Rounding decoder for `B`-bit blocks scaled by `2 ^ (w - B)` modulo `2 ^ w`: adds half a step
`2 ^ (w - B - 1)`, divides by `2 ^ (w - B)`, and reduces modulo `2 ^ B` when `B < w`; guards `ℕ`
subtraction underflow at `w ≤ B` by returning `val % 2 ^ B`. -/
@[expose] def lweDecodeBlock (w B val : ℕ) : ℕ :=
  if B < w then ((val + 2 ^ (w - B - 1)) / 2 ^ (w - B)) % 2 ^ B else val % 2 ^ B

/-- `lweDecodeBlock w B val` always lies in `[0, 2 ^ B)`. -/
theorem lweDecodeBlock_lt (w B val : ℕ) : lweDecodeBlock w B val < 2 ^ B := by
  unfold lweDecodeBlock
  split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos B)

private theorem lweDecodeBlock_div_of_val {w B q val : ℕ} {err : ℤ}
    (hBw : B < w) (herr_nat : err.natAbs < 2 ^ (w - B - 1))
    (hval : (val : ℤ) = (q : ℤ) * ((2 ^ (w - B) : ℕ) : ℤ) + err) :
    (val + 2 ^ (w - B - 1)) / 2 ^ (w - B) = q := by
  have hstep : 2 ^ (w - B) = 2 * 2 ^ (w - B - 1) := by
    conv_lhs => rw [show w - B = w - B - 1 + 1 by omega, pow_succ, mul_comm]
  have hstep_z : ((2 ^ (w - B) : ℕ) : ℤ) = 2 * ((2 ^ (w - B - 1) : ℕ) : ℤ) := by
    exact_mod_cast hstep
  have herr_lo : -((2 ^ (w - B - 1) : ℕ) : ℤ) < err := by omega
  have herr_hi : err < ((2 ^ (w - B - 1) : ℕ) : ℤ) := by omega
  have hlo : q * 2 ^ (w - B) ≤ val + 2 ^ (w - B - 1) := by
    have : ((q * 2 ^ (w - B) : ℕ) : ℤ) ≤ ((val + 2 ^ (w - B - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_add]; linarith
    exact_mod_cast this
  have hhi : val + 2 ^ (w - B - 1) < (q + 1) * 2 ^ (w - B) := by
    have : ((val + 2 ^ (w - B - 1) : ℕ) : ℤ) < (((q + 1) * 2 ^ (w - B) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
    exact_mod_cast this
  exact Nat.div_eq_of_lt_le hlo hhi

/-- Exact block rounding recovery: for `B < w`, `m < 2 ^ B`, and additive integer error `err`
satisfying `2 ^ (B + 1) * err.natAbs < 2 ^ w`, `lweDecodeBlock` recovers `m` from the canonical
residue of `m * 2 ^ (w - B) + err` modulo `2 ^ w` (including wrap-around at `m = 0, err < 0`). -/
theorem lweDecodeBlock_eq_of_error {w B m : ℕ} {err : ℤ} (hBw : B < w) (hm : m < 2 ^ B)
    (herr : 2 ^ (B + 1) * err.natAbs < 2 ^ w) :
    lweDecodeBlock w B (((m : ℤ) * 2 ^ (w - B) + err : ZMod (2 ^ w)).val) = m := by
  set k := w - B - 1
  have hpow_w : 2 ^ w = 2 ^ (B + 1) * 2 ^ k := by rw [show w = B + 1 + k by omega, pow_add]
  have hpow_step : 2 ^ (w - B) = 2 * 2 ^ k := by
    rw [show w - B = k + 1 by omega, pow_succ, mul_comm]
  have hpow_prod : 2 ^ B * 2 ^ (w - B) = 2 ^ w := by rw [← pow_add, Nat.add_sub_of_le hBw.le]
  have herr_nat : err.natAbs < 2 ^ k :=
    (Nat.mul_lt_mul_left (Nat.two_pow_pos (B + 1))).mp (hpow_w ▸ herr)
  have herr_lo : -((2 ^ k : ℕ) : ℤ) < err := by omega
  have herr_hi : err < ((2 ^ k : ℕ) : ℤ) := by omega
  have hstep_z : ((2 ^ (w - B) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hpow_step
  have hprod_z : ((2 ^ B : ℕ) : ℤ) * ((2 ^ (w - B) : ℕ) : ℤ) = ((2 ^ w : ℕ) : ℤ) := by
    exact_mod_cast hpow_prod
  have hcast : ((m : ℤ) * 2 ^ (w - B) + err : ZMod (2 ^ w)) =
      (((m : ℤ) * ((2 ^ (w - B) : ℕ) : ℤ) + err : ℤ) : ZMod (2 ^ w)) := by push_cast; rfl
  simp only [lweDecodeBlock, hBw, ↓reduceIte]
  rw [hcast]
  set x : ℤ := (m : ℤ) * ((2 ^ (w - B) : ℕ) : ℤ) + err
  have hval_of_range (y : ℤ) (hy0 : 0 ≤ y) (hyw : y < (2 ^ w : ℕ)) :
      (((y : ZMod (2 ^ w)).val : ℕ) : ℤ) = y := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hy0 hyw]
  by_cases hx0 : 0 ≤ x
  · have hprod_ge : ((m : ℤ) + 1) * ((2 ^ (w - B) : ℕ) : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by
      exact_mod_cast (show (m + 1) * 2 ^ (w - B) ≤ 2 ^ w from
        (Nat.mul_le_mul_right _ hm).trans_eq hpow_prod)
    have hval := hval_of_range x hx0 (by linarith)
    rw [lweDecodeBlock_div_of_val hBw herr_nat hval, Nat.mod_eq_of_lt hm]
  · have hm0 : m = 0 := by
      by_contra hne
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have hk0 : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := Int.natCast_nonneg _
      nlinarith
    subst hm0
    have hge : ((2 ^ (w - B) : ℕ) : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by
      exact_mod_cast (show 2 ^ (w - B) ≤ 2 ^ w from
        (one_mul _).symm.trans_le ((Nat.mul_le_mul_right _ (Nat.two_pow_pos B)).trans_eq hpow_prod))
    have hx_eq : x = err := by simp [x]
    rw [hx_eq] at hx0 ⊢
    have hval : (((err : ZMod (2 ^ w)).val : ℕ) : ℤ) =
        ((2 ^ B : ℕ) : ℤ) * ((2 ^ (w - B) : ℕ) : ℤ) + err := by
      have h := hval_of_range (err + ((2 ^ w : ℕ) : ℤ)) (by linarith) (by linarith)
      rw [ZMod.val_intCast, Int.add_emod_right, ← ZMod.val_intCast] at h
      linarith
    rw [lweDecodeBlock_div_of_val hBw herr_nat hval, Nat.mod_self]

/-- At block width `B = 1`, `lweDecodeBlock` specializes to `LWE.decodeResidue` on every canonical
residue `val < 2 ^ w` (including `w = 0, 1` and quarter-boundary ties). -/
theorem lweDecodeBlock_one_eq_decodeResidue {w val : ℕ} (hval : val < 2 ^ w) :
    decide (lweDecodeBlock w 1 val = 1) = LWE.decodeResidue w val := by
  rcases w with _ | _ | k
  · have h0 : val = 0 := by omega
    subst h0
    rfl
  · rcases (show val = 0 ∨ val = 1 by omega) with rfl | rfl <;> rfl
  · have hk : 0 < 2 ^ k := Nat.two_pow_pos k
    have h1 : k + 2 - 1 - 1 = k := by omega
    have h2 : k + 2 - 1 = k + 1 := by omega
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have hpow4 : 2 ^ (k + 2) = 4 * 2 ^ k := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, hpow2]
      ring
    have hw : 1 < k + 2 := by omega
    simp only [lweDecodeBlock, hw, ↓reduceIte, pow_one, LWE.decodeResidue]
    rw [h1, h2, hpow2, hpow4]
    apply decide_eq_decide.mpr
    rw [hpow4] at hval
    by_cases hlo : val < 2 ^ k
    · rw [Nat.div_eq_of_lt (by omega)]
      omega
    · by_cases hhi : val < 3 * 2 ^ k
      · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
        omega
      · rw [Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega)]
        omega

/-- `lweDecodeBlock` is computable in polynomial time from unary `w, B` and binary `val`. -/
@[fun_prop]
theorem computableInPolyTime_lweDecodeBlock {α : Type} {input : α ↪ List Bool}
    {w B val : α → ℕ}
    (hw : ComputableInPolyTime w input encUnary)
    (hB : ComputableInPolyTime B input encUnary)
    (hval : ComputableInPolyTime val input encNat) :
    ComputableInPolyTime (fun a => lweDecodeBlock (w a) (B a) (val a)) input encNat := by
  realize_ppt [lweDecodeBlock]

/-! ### 2. 2D Block-Matrix LWE cPIR and Bit Specialization -/

/-- Interpret a 2D database `D : Fin r × Fin c → Fin (2 ^ B)` as an `r × c` matrix over
`ZMod (2 ^ w)` via canonical natural casts. -/
@[expose] def lweDbMatrix {r c w B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B)) :
    _root_.Matrix (Fin r) (Fin c) (ZMod (2 ^ w)) :=
  fun i k => ((D (i, k)).val : ZMod (2 ^ w))

/-- Stateless one-round 2D `r × c` block-matrix LWE single-server cPIR protocol over `B`-bit block
entries `Fin (2 ^ B)`, with LWE dimension `n κ`, modulus `2 ^ w κ`, and centered-binomial noise
parameter `η κ`. The query sends the augmented matrix `[A *ᵥ s + e + Δ · e_j | A]`; the server
returns `D * [qu | A]`; the client multiplies row `i` by `(1, -s)` via `LWE.secretProductResidue`
and rounds with `lweDecodeBlock`. -/
@[expose] noncomputable def lweBlockMatrixCPIR (n w η : ℕ → ℕ) (r c B : ℕ) :
    SingleServerCPIR (Fin r × Fin c) (Fin (2 ^ B)) where
  query κ idx := do
    let inputs ← LWE.sampleKeyInputs (n κ) c (w κ) (η κ)
    let qu : Fin c → ZMod (2 ^ w κ) :=
      inputs.publicPart *ᵥ inputs.secret +
        (fun k => (inputs.error k : ZMod (2 ^ w κ))) +
        (fun k => if k = idx.2 then lweBlockScale (w κ) B else 0)
    return (LWE.serializeSecret inputs.secret,
      Cslib.Matrix.toBinary (LWE.augmentedMatrix inputs.publicPart qu))
  answer κ D qWord :=
    let M := Cslib.Matrix.ofBinary c (n κ + 1) (w κ) qWord
    Cslib.Matrix.toBinary (lweDbMatrix D * M)
  reconstruct κ idx sWord aWord :=
    let res := LWE.secretProductResidue (n κ) (w κ) idx.1.val sWord aWord
    ⟨lweDecodeBlock (w κ) B res, lweDecodeBlock_lt (w κ) B res⟩

/-- Bit-entry (`Bool`) specialization of `lweBlockMatrixCPIR` at `B = 1` via
`SingleServerCPIR.comap`. -/
@[expose] noncomputable def lweBitMatrixCPIR (n w η : ℕ → ℕ) (r c : ℕ) :
    SingleServerCPIR (Fin r × Fin c) Bool :=
  (lweBlockMatrixCPIR n w η r c 1).comap id
    (fun x p => ⟨(x p).toNat, by cases x p <;> decide⟩)
    (fun v => decide (v.val = 1))

private theorem natAbs_rowError_le {r c B η : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (e : Fin c → ℤ) (he : ∀ k, (e k).natAbs ≤ η) (i : Fin r) :
    (∑ k : Fin c, ((D (i, k)).val : ℤ) * e k).natAbs ≤ c * (2 ^ B - 1) * η := by
  calc (∑ k : Fin c, ((D (i, k)).val : ℤ) * e k).natAbs
      ≤ ∑ k : Fin c, (((D (i, k)).val : ℤ) * e k).natAbs := Int.natAbs_sum_le _ _
    _ = ∑ k : Fin c, (D (i, k)).val * (e k).natAbs :=
        Finset.sum_congr rfl fun k _ => by rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ ∑ _k : Fin c, (2 ^ B - 1) * η :=
        Finset.sum_le_sum fun k _ => Nat.mul_le_mul (Nat.le_sub_one_of_lt (D (i, k)).isLt) (he k)
    _ = c * (2 ^ B - 1) * η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

private theorem lweDbMatrix_mulVec_noise_shift {r c w B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (e : Fin c → ℤ) (i : Fin r) (j : Fin c) :
    (lweDbMatrix D *ᵥ fun k =>
        (e k : ZMod (2 ^ w)) + if k = j then lweBlockScale w B else 0) i =
      (((D (i, j)).val : ℤ) * 2 ^ (w - B) +
        (∑ k : Fin c, ((D (i, k)).val : ℤ) * e k : ℤ) : ZMod (2 ^ w)) := by
  simp only [_root_.Matrix.mulVec, dotProduct, lweDbMatrix, lweBlockScale, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [add_comm]
  push_cast
  rfl

/-- **Zero-error correctness of `lweBlockMatrixCPIR`**: whenever `B < w κ` and
`2 ^ (B + 1) * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ` for every `κ`, every supported execution recovers
the exact requested `B`-bit block `D (i, j)`. -/
theorem isCorrect_lweBlockMatrixCPIR {n w η : ℕ → ℕ} {r c B : ℕ}
    (h : ∀ κ, B < w κ ∧ 2 ^ (B + 1) * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ) :
    (lweBlockMatrixCPIR n w η r c B).IsCorrect := by
  rw [SingleServerCPIR.isCorrect_iff_forall_mem_support]
  rintro κ D ⟨i, j⟩ out hout
  rw [SingleServerCPIR.run_eq] at hout
  simp only [lweBlockMatrixCPIR] at hout
  supp_cases hout with ⟨rq, hrq, rfl⟩
  obtain ⟨inputs, hinputs, rfl⟩ := hrq
  have herr := (LWE.mem_support_sampleKeyInputs_iff ..).mp hinputs
  apply Fin.ext
  dsimp only
  rw [Cslib.Matrix.ofBinary_toBinary, LWE.secretProductResidue_eq_dotProduct,
    Cslib.Matrix.ofBinary_toBinary, LWE.decode_serializeSecret]
  have hmul :
      ((lweDbMatrix D *
          LWE.augmentedMatrix inputs.publicPart
            (inputs.publicPart *ᵥ inputs.secret +
              (fun k => (inputs.error k : ZMod (2 ^ w κ))) +
              fun k => if k = j then lweBlockScale (w κ) B else 0) :
          _root_.Matrix (Fin r) (Fin (n κ + 1)) (ZMod (2 ^ w κ))) i) ⬝ᵥ
        LWE.secretVector inputs.secret =
      (((D (i, j)).val : ℤ) * 2 ^ (w κ - B) +
        (∑ k : Fin c, ((D (i, k)).val : ℤ) * inputs.error k : ℤ) : ZMod (2 ^ w κ)) := by
    have haug :
        LWE.augmentedMatrix inputs.publicPart
            (inputs.publicPart *ᵥ inputs.secret +
              (fun k => (inputs.error k : ZMod (2 ^ w κ))) +
              fun k => if k = j then lweBlockScale (w κ) B else 0) =
          LWE.publicMatrix inputs.publicPart inputs.secret
            (fun k => (inputs.error k : ZMod (2 ^ w κ)) +
              if k = j then lweBlockScale (w κ) B else 0) := by
      ext k col
      simp only [LWE.augmentedMatrix, LWE.publicMatrix, Pi.add_apply, add_assoc]
    rw [haug]
    change ((lweDbMatrix D * LWE.publicMatrix inputs.publicPart inputs.secret _) *ᵥ
        LWE.secretVector inputs.secret) i = _
    rw [← _root_.Matrix.mulVec_mulVec, LWE.publicMatrix_mulVec_secretVector]
    exact lweDbMatrix_mulVec_noise_shift D inputs.error i j
  rw [hmul]
  rcases h κ with ⟨hBw, hnoise⟩
  exact lweDecodeBlock_eq_of_error hBw (D (i, j)).isLt
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (natAbs_rowError_le D inputs.error herr i)) hnoise)

/-- **Zero-error correctness of `lweBitMatrixCPIR`**: whenever `1 < w κ` and
`4 * c * η κ < 2 ^ w κ` for every `κ`, every supported execution recovers the exact bit
`D (i, j)`. -/
theorem isCorrect_lweBitMatrixCPIR {n w η : ℕ → ℕ} {r c : ℕ}
    (h : ∀ κ, 1 < w κ ∧ 4 * c * η κ < 2 ^ w κ) :
    (lweBitMatrixCPIR n w η r c).IsCorrect := by
  have hblk : (lweBlockMatrixCPIR n w η r c 1).IsCorrect :=
    isCorrect_lweBlockMatrixCPIR fun κ => by
      rcases h κ with ⟨hw, hn⟩
      refine ⟨hw, ?_⟩
      have : 2 ^ (1 + 1) * (c * (2 ^ 1 - 1) * η κ) = 4 * c * η κ := by ring
      omega
  exact hblk.comap fun x p => by cases h : x p <;> simp [h]

/-! ### 3. Two-Hop `DecisionLWE` Privacy Reduction -/

/-- Shift entry `(j, 0)` of a `c × (n + 1)` augmented LWE matrix by `lweBlockScale w B`. -/
@[expose] def shiftCol0Matrix {c n w : ℕ} (B j : ℕ)
    (M : _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w))) :
    _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) :=
  M + _root_.Matrix.of fun (k : Fin c) (col : Fin (n + 1)) =>
    if k.val = j ∧ col = 0 then lweBlockScale w B else 0

/-- Word-level column-0 shift: reads a `c × (n + 1)` row-major binary matrix word with `w` bits per
entry, adds `2 ^ (w - B) mod 2 ^ w` to entry `(j, 0)`, and writes back the canonical
`c * (n + 1) * w`-bit matrix word (leaving all entries unchanged if `c ≤ j`). -/
@[expose] def addScaleToCol0 (n c w B j : ℕ) (matWord : List Bool) : List Bool :=
  (List.range c).flatMap fun k =>
    (List.range (n + 1)).flatMap fun col =>
      let entry := Cslib.Matrix.binaryEntry (n + 1) w matWord k col
      Cslib.BitString.lowBits w
        (if decide (k = j ∧ col = 0) then (entry + 2 ^ (w - B)) % 2 ^ w else entry)

/-- Word-level `addScaleToCol0` agrees with matrix-level `shiftCol0Matrix` under
`Cslib.Matrix.toBinary`. -/
theorem addScaleToCol0_toBinary {c n w : ℕ} (B j : ℕ)
    (M : _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w))) :
    addScaleToCol0 n c w B j (Cslib.Matrix.toBinary M) =
      Cslib.Matrix.toBinary (shiftCol0Matrix B j M) := by
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [addScaleToCol0, List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))
  refine congrArg List.flatten (congrArg List.ofFn (funext fun col => ?_))
  by_cases h : k.val = j ∧ col = 0
  · rcases h with ⟨hk, rfl⟩
    simp only [hk, Fin.val_zero, and_self, decide_true, ↓reduceIte,
      Cslib.BitString.lowBits_eq_ofFn_val, shiftCol0Matrix, _root_.Matrix.add_apply,
      _root_.Matrix.of_apply, lweBlockScale]
    congr 1 with t
    congr 2
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ← hk]
    simpa [Fin.val_zero] using
      congrArg (· + (2 ^ (w - B) : ZMod (2 ^ w))) (Cslib.Matrix.binaryEntry_toBinary M k 0)
  · have h' : ¬(k.val = j ∧ col.val = 0) := fun ⟨hk, hcol⟩ => h ⟨hk, Fin.ext hcol⟩
    simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte,
      Cslib.BitString.lowBits_eq_ofFn_val, shiftCol0Matrix, _root_.Matrix.add_apply,
      _root_.Matrix.of_apply, h, add_zero]
    congr 1 with t
    congr 2
    exact Cslib.Matrix.binaryEntry_toBinary M k col

/-- Shifting entry `(j, 0)` of `LWE.augmentedMatrix A b` shifts row `j` of the first column `b`
by `lweBlockScale w B`. -/
theorem shiftCol0Matrix_augmentedMatrix {c n w : ℕ} (B : ℕ) (j : Fin c)
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (b : Fin c → ZMod (2 ^ w)) :
    shiftCol0Matrix B j.val (LWE.augmentedMatrix A b) =
      LWE.augmentedMatrix A (b + fun k => if k = j then lweBlockScale w B else 0) := by
  ext k col
  induction col using Fin.cases with
  | zero =>
    simp only [shiftCol0Matrix, _root_.Matrix.add_apply, _root_.Matrix.of_apply,
      LWE.augmentedMatrix, Fin.cons_zero, Pi.add_apply, and_true, Fin.val_inj]
  | succ col' =>
    simp only [shiftCol0Matrix, _root_.Matrix.add_apply, _root_.Matrix.of_apply,
      LWE.augmentedMatrix, Fin.cons_succ, Fin.succ_ne_zero, and_false, ↓reduceIte, add_zero]

private theorem addScaleToCol0_toBinary_augmentedMatrix {c n w : ℕ} (B : ℕ) (j : Fin c)
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (b : Fin c → ZMod (2 ^ w)) :
    addScaleToCol0 n c w B j.val (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
      Cslib.Matrix.toBinary
        (LWE.augmentedMatrix A (b + fun k => if k = j then lweBlockScale w B else 0)) := by
  rw [addScaleToCol0_toBinary, shiftCol0Matrix_augmentedMatrix]

/-- Shifting entry `(j, 0)` preserves the uniform distribution on `c × (n + 1)` matrices over
`ZMod (2 ^ w)`. -/
theorem map_shiftCol0Matrix_uniform (c n w B j : ℕ) :
    (PMF.uniformOfFintype (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)))).map
        (shiftCol0Matrix B j) =
      PMF.uniformOfFintype (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w))) := by
  relabel_uniform (Equiv.addRight (_root_.Matrix.of fun (k : Fin c) (col : Fin (n + 1)) =>
    if k.val = j ∧ col = 0 then lweBlockScale w B else 0))

/-- **Translation invariance (zero-advantage middle hop)**: shifting entry `(j, 0)` of a uniform
encoded matrix preserves `LWE.uniformEnsemble` identically, for every `j : ℕ`. -/
theorem map_addScaleToCol0_uniformEnsemble (n m w B : ℕ → ℕ) (κ j : ℕ) :
    (LWE.uniformEnsemble n m w κ).map (addScaleToCol0 (n κ) (m κ) (w κ) (B κ) j) =
      LWE.uniformEnsemble n m w κ := by
  unfold LWE.uniformEnsemble
  rw [PMF.map_comp]
  have hcomp :
      addScaleToCol0 (n κ) (m κ) (w κ) (B κ) j ∘ Cslib.Matrix.toBinary =
        Cslib.Matrix.toBinary ∘
          (shiftCol0Matrix (c := m κ) (n := n κ) (w := w κ) (B κ) j) :=
    funext fun M => addScaleToCol0_toBinary (B κ) j M
  rw [hcomp, ← PMF.map_comp, map_shiftCol0Matrix_uniform]

/-- Executable distributional equivalence for `lweBlockMatrixCPIR.query`: sampling via
`LWE.keyGenSerialized` and applying `addScaleToCol0` gives the exact same `(state, query)` law. -/
theorem eval_query_lweBlockMatrixCPIR_eq_keyGenSerialized (n w η : ℕ → ℕ) (r c B κ : ℕ)
    (idx : Fin r × Fin c) :
    ProbComp.eval ((lweBlockMatrixCPIR n w η r c B).query κ idx) =
      ProbComp.eval (do
        let keys ← LWE.keyGenSerialized (n κ) c (w κ) (η κ)
        return (keys.2, addScaleToCol0 (n κ) c (w κ) B idx.2.val keys.1)) := by
  simp only [pmf_norm, LWE.eval_keyGenSerialized, LWE.keyGen, LWE.serializePublicMatrix,
    LWE.publicMatrixInt, LWE.publicMatrix_eq_augmentedMatrix, lweBlockMatrixCPIR]
  congr 1 with inputs
  simp only [addScaleToCol0_toBinary_augmentedMatrix]

/-- The server query marginal of `lweBlockMatrixCPIR` at `(i, j)` is `LWE.realEnsemble` shifted at
entry `(j, 0)` by `addScaleToCol0`. -/
theorem eval_serverQuery_lweBlockMatrixCPIR (n w η : ℕ → ℕ) (r c B κ : ℕ)
    (idx : Fin r × Fin c) :
    ProbComp.eval ((lweBlockMatrixCPIR n w η r c B).serverQuery κ idx) =
      (LWE.realEnsemble n (fun _ => c) w (fun k => LWE.noiseLaw (w k) (η k)) κ).map
        (addScaleToCol0 (n κ) c (w κ) B idx.2.val) := by
  rw [SingleServerCPIR.serverQuery_eq, ProbComp.eval_map,
    eval_query_lweBlockMatrixCPIR_eq_keyGenSerialized,
    ← LWE.eval_keyGenSerialized_publicWord n (fun _ => c) w η κ]
  simp only [pmf_norm, Function.comp_def]
  rfl


/-- `addScaleToCol0` is computable in polynomial time for unary `n, c, w, B`, binary `j`, and raw
binary word `matWord`. -/
@[fun_prop]
theorem computableInPolyTime_addScaleToCol0 {α : Type} {input : α ↪ List Bool}
    {n c w B j : α → ℕ} {matWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hB : ComputableInPolyTime B input encUnary)
    (hj : ComputableInPolyTime j input encNat)
    (hmat : ComputableInPolyTime matWord input encBits) :
    ComputableInPolyTime
      (fun a => addScaleToCol0 (n a) (c a) (w a) (B a) (j a) (matWord a)) input encBits := by
  have _ : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => decide (p.1.2 = j p.1.1))
      (encProd (encProd input encUnary) encUnary) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)) (by realize_ppt)
  realize_ppt [addScaleToCol0]

/-- **Generic two-hop `DecisionLWE` privacy reduction**: if a `SingleServerCPIR` scheme's server
query equals `LWE.realEnsemble n m w noise κ` shifted in column `0` at a polynomial-time row
`colOf κ idx`, then `DecisionLWE n m w noise` implies adaptive chosen-index computational privacy.
The two hops go `real + Δ·e_{j₀} ≈_c uniform + Δ·e_{j₀} = uniform = uniform + Δ·e_{j₁} ≈_c
real + Δ·e_{j₁}`. -/
theorem decisionLWE_chosenIndexPrivate {ι β : Type} {encIdx : ι ↪ List Bool}
    {P : SingleServerCPIR ι β} {n m w B : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))}
    {colOf : ℕ → ι → ℕ}
    (hLWE : DecisionLWE n m w noise)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hcol : ComputableInPolyTime (fun p : ℕ × ι => colOf p.1 p.2)
      (encProd encUnary encIdx) encNat)
    (hquery : ∀ κ idx, ProbComp.eval (P.serverQuery κ idx) =
      (LWE.realEnsemble n m w noise κ).map
        (addScaleToCol0 (n κ) (m κ) (w κ) (B κ) (colOf κ idx))) :
    P.IsChosenIndexPrivate encIdx := by
  intro A hA
  let W (bit : Bool) : Crypto.Distinguisher := fun κ matWord => do
    let choice ← A.choose κ
    let q := addScaleToCol0 (n κ) (m κ) (w κ) (B κ)
      (colOf κ (if bit then choice.msg₁ else choice.msg₀)) matWord
    A.guess κ choice.state q
  have hWPPT (bit : Bool) : IsPPT encBool (W bit) := by
    rcases hA with ⟨hchoose, hguess⟩
    unfold Encryption.encGuessInput at hguess
    cases bit <;> realize_ppt [W]
  have hreal (bit : Bool) (κ : ℕ) :
      distinguishingGame (LWE.realEnsemble n m w noise κ) (W bit κ) =
        ProbComp.eval (P.chosenIndexGame A bit κ) := by
    simp only [distinguishingGame_eq_bind, W, SingleServerCPIR.chosenIndexGame_eq, pmf_norm]
    pmf_swap
    rename_i c
    rw [hquery κ (if bit then c.msg₁ else c.msg₀), PMF.bind_map]
    rfl
  have hunif (bit : Bool) (κ : ℕ) :
      distinguishingGame (LWE.uniformEnsemble n m w κ) (W bit κ) =
        (ProbComp.eval (A.choose κ)).bind fun c =>
          (LWE.uniformEnsemble n m w κ).bind fun q => ProbComp.eval (A.guess κ c.state q) := by
    let idxOf : Encryption.ChoiceOut ι → ι := fun c => if bit then c.msg₁ else c.msg₀
    simp only [distinguishingGame_eq_bind, W, pmf_norm]
    conv_rhs =>
      arg 2; ext c
      rw [← map_addScaleToCol0_uniformEnsemble n m w B κ (colOf κ (idxOf c)), PMF.bind_map]
    pmf_swap
  have h0 := hLWE.encoded (W false) (hWPPT false)
  have h1 := hLWE.encoded (W true) (hWPPT true)
  have hle (κ : ℕ) :
      Game.advantage (ProbComp.eval (P.chosenIndexGame A false κ))
          (ProbComp.eval (P.chosenIndexGame A true κ)) ≤
        Game.advantage (distinguishingGame (LWE.realEnsemble n m w noise κ) (W false κ))
            (distinguishingGame (LWE.uniformEnsemble n m w κ) (W false κ)) +
          Game.advantage (distinguishingGame (LWE.realEnsemble n m w noise κ) (W true κ))
            (distinguishingGame (LWE.uniformEnsemble n m w κ) (W true κ)) := by
    rw [← hreal false κ, ← hreal true κ]
    calc Game.advantage (distinguishingGame (LWE.realEnsemble n m w noise κ) (W false κ))
            (distinguishingGame (LWE.realEnsemble n m w noise κ) (W true κ))
        ≤ Game.advantage (distinguishingGame (LWE.realEnsemble n m w noise κ) (W false κ))
              (distinguishingGame (LWE.uniformEnsemble n m w κ) (W false κ)) +
            Game.advantage (distinguishingGame (LWE.uniformEnsemble n m w κ) (W false κ))
              (distinguishingGame (LWE.realEnsemble n m w noise κ) (W true κ)) :=
          Game.advantage_triangle _ _ _
      _ = _ := by
          congr 1
          rw [hunif false κ, ← hunif true κ, Game.advantage_comm]
  negligible using hle

/-- **Adaptive chosen-index computational privacy of `lweBlockMatrixCPIR`**: under `DecisionLWE`
with `c` samples and centered-binomial noise `LWE.noiseLaw (w κ) (η κ)`, and unary-polynomial-time
`n, w`, `lweBlockMatrixCPIR` is adaptively chosen-index private for any index encoding `encIdx`
(and hence `IsCompPrivate` via `SingleServerCPIR.IsChosenIndexPrivate.isCompPrivate`). -/
theorem isChosenIndexPrivate_lweBlockMatrixCPIR {n w η : ℕ → ℕ} {r c B : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    (lweBlockMatrixCPIR n w η r c B).IsChosenIndexPrivate encIdx :=
  decisionLWE_chosenIndexPrivate (B := fun _ => B) (colOf := fun _ idx => idx.2.val)
    hLWE hn (ComputableInPolyTime.const c) hw (ComputableInPolyTime.const B)
    (ComputableInPolyTime.finite_cases (tag := Prod.snd) (tagEncoding := encIdx)
      (branch := fun idx _ => idx.2.val) (.snd _ _) fun _ => ComputableInPolyTime.const _)
    (eval_serverQuery_lweBlockMatrixCPIR n w η r c B)

/-- **Adaptive chosen-index computational privacy of `lweBitMatrixCPIR`**. -/
theorem isChosenIndexPrivate_lweBitMatrixCPIR {n w η : ℕ → ℕ} {r c : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    (lweBitMatrixCPIR n w η r c).IsChosenIndexPrivate encIdx :=
  (isChosenIndexPrivate_lweBlockMatrixCPIR encIdx hLWE hn hw).comap
    ComputableInPolyTime.id' _ _

/-! ### 4. Communication Bounds -/

private theorem length_query_add_answer_lweBlockMatrixCPIR (n w η : ℕ → ℕ) (r c B κ : ℕ)
    (D : Fin r × Fin c → Fin (2 ^ B)) (idx : Fin r × Fin c) (sWord qWord : List Bool)
    (hsupp : (sWord, qWord) ∈
      (ProbComp.eval ((lweBlockMatrixCPIR n w η r c B).query κ idx)).support) :
    qWord.length + ((lweBlockMatrixCPIR n w η r c B).answer κ D qWord).length =
      (c + r) * (n κ + 1) * w κ := by
  simp only [lweBlockMatrixCPIR] at hsupp
  supp_cases hsupp with ⟨_, _, rfl, rfl⟩
  simp only [lweBlockMatrixCPIR, Cslib.Matrix.length_toBinary]
  ring

/-- **Worst-case one-round wire bound for `lweBlockMatrixCPIR`**: `(c + r) * (n κ + 1) * w κ` bits.
-/
theorem hasCommBound_lweBlockMatrixCPIR (n w η : ℕ → ℕ) (r c B : ℕ) :
    (lweBlockMatrixCPIR n w η r c B).HasCommBound (fun κ => (c + r) * (n κ + 1) * w κ) :=
  fun κ D idx sWord qWord hsupp =>
    (length_query_add_answer_lweBlockMatrixCPIR n w η r c B κ D idx sWord qWord hsupp).le

/-- **Worst-case one-round wire bound for `lweBitMatrixCPIR`**: `(c + r) * (n κ + 1) * w κ` bits.
-/
theorem hasCommBound_lweBitMatrixCPIR (n w η : ℕ → ℕ) (r c : ℕ) :
    (lweBitMatrixCPIR n w η r c).HasCommBound (fun κ => (c + r) * (n κ + 1) * w κ) :=
  (hasCommBound_lweBlockMatrixCPIR n w η r c 1).comap

/-! ### 5. SimplePIR Offline-Hint Preprocessing Model (Algebraic Correctness) -/

/-- SimplePIR query-independent offline hint `H = D * A` (`r × n` matrix over `ZMod (2 ^ w)`),
precomputed once from the database `D` and the shared public matrix `A`. -/
@[expose] def simplePIRHint {r c n w B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) :
    _root_.Matrix (Fin r) (Fin n) (ZMod (2 ^ w)) :=
  lweDbMatrix D * A

/-- SimplePIR online query vector `qu = A *ᵥ s + e + Δ · e_j : Fin c → ZMod (2 ^ w)` (`c * w`
bits, independent of the LWE dimension `n`). -/
@[expose] def simplePIROnlineQuery {c n w : ℕ} (B : ℕ)
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w))
    (e : Fin c → ℤ) (j : Fin c) : Fin c → ZMod (2 ^ w) :=
  A *ᵥ s + (fun k => (e k : ZMod (2 ^ w))) +
    fun k => if k = j then lweBlockScale w B else 0

/-- SimplePIR online server answer vector `ans = D *ᵥ qu : Fin r → ZMod (2 ^ w)` (`r * w` bits,
independent of the LWE dimension `n`). -/
@[expose] def simplePIROnlineAnswer {r c w B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (qu : Fin c → ZMod (2 ^ w)) : Fin r → ZMod (2 ^ w) :=
  lweDbMatrix D *ᵥ qu

/-- SimplePIR online client reconstruction: subtracts `⟨H_i, s⟩` from `ans_i` modulo `2 ^ w` and
applies `lweDecodeBlock w B`. -/
@[expose] def simplePIROnlineReconstruct {r n w : ℕ} (B : ℕ)
    (H : _root_.Matrix (Fin r) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w))
    (ans : Fin r → ZMod (2 ^ w)) (i : Fin r) : Fin (2 ^ B) :=
  let res := (ans i - dotProduct (H i) s).val
  ⟨lweDecodeBlock w B res, lweDecodeBlock_lt w B res⟩

/-- **Per-row correctness of SimplePIR online retrieval**: row `i` is reconstructed exactly
whenever its own accumulated noise `∑ k, D (i, k) * e k` satisfies
`2 ^ (B + 1) * |∑ k, D (i, k) * e k| < 2 ^ w`, for an arbitrary integer error vector `e`. -/
theorem simplePIROnline_correct_of_rowError_lt {r c n w B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w))
    (e : Fin c → ℤ) (i : Fin r) (j : Fin c) (hBw : B < w)
    (hrow : 2 ^ (B + 1) * (∑ k : Fin c, ((D (i, k)).val : ℤ) * e k).natAbs < 2 ^ w) :
    simplePIROnlineReconstruct B (simplePIRHint D A) s
      (simplePIROnlineAnswer D (simplePIROnlineQuery B A s e j)) i = D (i, j) := by
  apply Fin.ext
  dsimp only [simplePIROnlineReconstruct, simplePIRHint, simplePIROnlineAnswer,
    simplePIROnlineQuery]
  have hsub :
      (lweDbMatrix D *ᵥ (A *ᵥ s + (fun k => (e k : ZMod (2 ^ w))) +
          fun k => if k = j then lweBlockScale w B else 0)) i -
        dotProduct ((lweDbMatrix (w := w) D * A) i) s =
      (((D (i, j)).val : ℤ) * 2 ^ (w - B) +
        (∑ k : Fin c, ((D (i, k)).val : ℤ) * e k : ℤ) : ZMod (2 ^ w)) := by
    rw [add_assoc, _root_.Matrix.mulVec_add, Pi.add_apply, _root_.Matrix.mulVec_mulVec]
    have hdot : dotProduct ((lweDbMatrix (w := w) D * A) i) s =
        ((lweDbMatrix (w := w) D * A) *ᵥ s) i := rfl
    rw [hdot, add_sub_cancel_left]
    exact lweDbMatrix_mulVec_noise_shift D e i j
  rw [hsub]
  exact lweDecodeBlock_eq_of_error hBw (D (i, j)).isLt hrow

/-- **Exact correctness of SimplePIR online retrieval** under the same noise bound
`2 ^ (B + 1) * (c * (2 ^ B - 1) * η) < 2 ^ w` as `lweBlockMatrixCPIR`. -/
theorem simplePIROnline_correct {r c n w B η : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w))
    (e : Fin c → ℤ) (i : Fin r) (j : Fin c)
    (hBw : B < w) (he : ∀ k, (e k).natAbs ≤ η)
    (hnoise : 2 ^ (B + 1) * (c * (2 ^ B - 1) * η) < 2 ^ w) :
    simplePIROnlineReconstruct B (simplePIRHint D A) s
      (simplePIROnlineAnswer D (simplePIROnlineQuery B A s e j)) i = D (i, j) :=
  simplePIROnline_correct_of_rowError_lt D A s e i j hBw
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (natAbs_rowError_le D e he i)) hnoise)

end Cslib.Crypto.Protocols.PIR.Computational
