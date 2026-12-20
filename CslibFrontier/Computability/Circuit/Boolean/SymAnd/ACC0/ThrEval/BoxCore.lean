/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.MatrixBoundary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity box, reusable `fastBox` combinators, and Stage 0 `MultiTapeTM` certificates

Defines the shared linear-times-polynomial complexity envelope (`fastLen`, `fastWidth`, `fastBox`)
for all non-MatMul stages of `fastEval`, proves reusable streaming/radix/gather/zipWith combinators
under `fastBox`, certifies polynomial-time leaf subroutines (`evalHalfHi`, `evalHalfLo`, `keyBits`,
`checkPrefixGe`, `evalBndCand`, `evalIntLTFCodeBits`), and proves native `ComputableInOWithOutput`
certificates for Stage 0 (`scanMeta`, `inFastRegime`, `evalParamsOf`).

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.maxGateEnc`, `.fastLen`, `.fastWidth`, `.fastBox`:
  shared linear-length and poly-width complexity envelope for `fastEval`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.metaW`: width scale for the initial `scanMeta` pass.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.computableInO_inFastRegime`: native
  `ComputableInOWithOutput`
  certificate for the regime check `inFastRegime`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.box_evalParamsOf`: `fastBox` certificate for
  `evalParamsOf`.
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ThrEval

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! #### 4.1 Complexity box (`fastLen`, `fastWidth`, `fastBox`) and unconditional size lemmas -/

/-- Maximum binary encoding length across all gate lists in `x.gates`. -/
@[expose] def maxGateEnc (x : SymAndThrInstance) : ℕ :=
  listMax (fun g => (encList encIntLTFCode g).length) x.gates

/-- Linear length scale for the three fast-evaluation stages on `x`. -/
@[expose] def fastLen (x : SymAndThrInstance) : ℕ :=
  let p := evalParamsOf x
  p.N₁ * p.N₁ + p.lTot * (p.N₁ + p.N₂ * (p.bucketSz + 1)) + p.N₁ * (p.M + p.dIn) +
    p.M * p.N₂ + (betaTableOf x).length + (matPOf x).length + 1

/-- Width / bit-length scale for all per-record operations in `fastEval x`. -/
@[expose] def fastWidth (x : SymAndThrInstance) : ℕ :=
  let p := evalParamsOf x
  x.n + p.K + p.W + (fastLen x).size + (encSymAndThrInstance x).length.size + maxGateEnc x +
    p.K * (fastLen x).size +
    listMax (fun β => (encNat β).length) (betaTableOf x) +
    listMax (fun z => (encIntBin z).length) (matPOf x) + 1

/-- Shared linear-times-polynomial envelope for every non-MatMul stage of `fastEval`. -/
abbrev fastBox (d : ℕ) (x : SymAndThrInstance) : ℕ :=
  linearPolyBox (encSymAndThrInstance x).length (fastLen x) (fastWidth x) d

private theorem gate_K_W_le_maxGateEnc (x : SymAndThrInstance) :
    x.maxFanIn ≤ maxGateEnc x ∧ x.maxWeightBits ≤ maxGateEnc x := by
  refine ⟨listMax_le fun g hg => ?_, listMax_le fun g hg => listMax_le fun L hL => ?_⟩
  · exact (length_le_length_encList encIntLTFCode g).trans
      (le_listMax (f := fun g => (encList encIntLTFCode g).length) hg)
  · exact (ltfBits_le_encIntLTFCode L).trans
      ((length_le_encList_of_mem encIntLTFCode hL).trans
        (le_listMax (f := fun g => (encList encIntLTFCode g).length) hg))

theorem maxGateEnc_le_enc (x : SymAndThrInstance) :
    maxGateEnc x ≤ (encSymAndThrInstance x).length :=
  listMax_le fun _ hg =>
    (length_le_encList_of_mem (encList encIntLTFCode) hg).trans
      (encSymAndThrInstance_gates_length_le x)

theorem length_gates_le_enc (x : SymAndThrInstance) :
    x.gates.length ≤ (encSymAndThrInstance x).length :=
  (length_le_length_encList (encList encIntLTFCode) x.gates).trans
    (encSymAndThrInstance_gates_length_le x)

private theorem lTot_le_enc (x : SymAndThrInstance) :
    (x.gates.map List.length).sum ≤ (encSymAndThrInstance x).length := by
  have h1 : ∀ gs : List (List IntLTFCode),
      (gs.map List.length).sum ≤ (encList (encList encIntLTFCode) gs).length := by
    intro gs; induction gs with
    | nil => simp
    | cons g rest ih =>
      simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_delimit]
      have := length_le_length_encList encIntLTFCode g
      omega
  exact (h1 x.gates).trans (encSymAndThrInstance_gates_length_le x)

/-- Dimensions and table sizes simultaneously bounded by the length envelope. -/
structure FastLenBounds (x : SymAndThrInstance) : Prop where
  pow_le : 2 ^ x.n ≤ fastLen x
  n_lt : x.n < fastLen x
  N₁_le : (evalParamsOf x).N₁ ≤ fastLen x
  N₂_le : (evalParamsOf x).N₂ ≤ fastLen x
  M_le : (evalParamsOf x).M ≤ fastLen x
  K_le : (evalParamsOf x).K ≤ fastLen x
  lTot_le : (evalParamsOf x).lTot ≤ fastLen x
  dIn_le : (evalParamsOf x).dIn ≤ fastLen x
  bucketSz_le : (evalParamsOf x).bucketSz ≤ fastLen x
  N₁_mul_N₁_le : (evalParamsOf x).N₁ * (evalParamsOf x).N₁ ≤ fastLen x
  lTot_mul_N₁_le : (evalParamsOf x).lTot * (evalParamsOf x).N₁ ≤ fastLen x
  lTot_mul_N₂_le : (evalParamsOf x).lTot * (evalParamsOf x).N₂ ≤ fastLen x
  lTot_mul_N₂_mul_bucketSz_le :
    (evalParamsOf x).lTot * (evalParamsOf x).N₂ * (evalParamsOf x).bucketSz ≤ fastLen x
  N₁_mul_M_le : (evalParamsOf x).N₁ * (evalParamsOf x).M ≤ fastLen x
  N₁_mul_dIn_le : (evalParamsOf x).N₁ * (evalParamsOf x).dIn ≤ fastLen x
  M_mul_N₂_le : (evalParamsOf x).M * (evalParamsOf x).N₂ ≤ fastLen x

/-- The common length envelope covers each stage of fast evaluation. -/
theorem fastLen_dom (x : SymAndThrInstance) : FastLenBounds x := by
  have hN1 := evalParams_N1_pos x
  have hN2 := evalParams_N2_pos x
  have hN21 := evalParams_N2_le_N1 x
  have h2n := evalParams_N1_mul_N2 x
  have h2n_le : 2 ^ x.n ≤ (evalParamsOf x).N₁ * (evalParamsOf x).N₁ :=
    h2n ▸ Nat.mul_le_mul_left (evalParamsOf x).N₁ hN21
  have hK_le : (evalParamsOf x).K ≤ (evalParamsOf x).lTot := by
    rw [evalParams_K x, evalParams_lTot x]
    exact listMax_le fun g hg => List.le_sum_of_mem (List.mem_map_of_mem hg)
  have hbk_le : (evalParamsOf x).bucketSz ≤ (evalParamsOf x).N₁ := by
    dsimp only [evalParamsOf]
    have hBp : 0 < max 1 ((scanMeta x).M * (scanMeta x).K) :=
      lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have hle : 2 ^ ((x.n + 1) / 2) ≤
        2 ^ ((x.n + 1) / 2) * max 1 ((scanMeta x).M * (scanMeta x).K) :=
      Nat.le_mul_of_pos_right _ hBp
    refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
    rw [Nat.mul_succ, Nat.mul_comm (max _ _)]; omega
  have hN1_sq : (evalParamsOf x).N₁ ≤ (evalParamsOf x).N₁ * (evalParamsOf x).N₁ :=
    Nat.le_mul_of_pos_right _ hN1
  have hL1 : (evalParamsOf x).lTot ≤
      (evalParamsOf x).lTot *
        ((evalParamsOf x).N₁ + (evalParamsOf x).N₂ * ((evalParamsOf x).bucketSz + 1)) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hLN1 : (evalParamsOf x).lTot * (evalParamsOf x).N₁ ≤
      (evalParamsOf x).lTot *
        ((evalParamsOf x).N₁ + (evalParamsOf x).N₂ * ((evalParamsOf x).bucketSz + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hLN2 : (evalParamsOf x).lTot * (evalParamsOf x).N₂ ≤
      (evalParamsOf x).lTot *
        ((evalParamsOf x).N₁ + (evalParamsOf x).N₂ * ((evalParamsOf x).bucketSz + 1)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have hLN2b : (evalParamsOf x).lTot * (evalParamsOf x).N₂ * (evalParamsOf x).bucketSz ≤
      (evalParamsOf x).lTot *
        ((evalParamsOf x).N₁ + (evalParamsOf x).N₂ * ((evalParamsOf x).bucketSz + 1)) := by
    have : (evalParamsOf x).lTot * (evalParamsOf x).N₂ * (evalParamsOf x).bucketSz =
        (evalParamsOf x).lTot * ((evalParamsOf x).N₂ * (evalParamsOf x).bucketSz) := by ring
    rw [this]; exact Nat.mul_le_mul_left _ (by nlinarith)
  have hNM : (evalParamsOf x).N₁ * (evalParamsOf x).M ≤
      (evalParamsOf x).N₁ * ((evalParamsOf x).M + (evalParamsOf x).dIn) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hND : (evalParamsOf x).N₁ * (evalParamsOf x).dIn ≤
      (evalParamsOf x).N₁ * ((evalParamsOf x).M + (evalParamsOf x).dIn) :=
    Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hM_le : (evalParamsOf x).M ≤ (evalParamsOf x).N₁ * (evalParamsOf x).M :=
    Nat.le_mul_of_pos_left _ hN1
  have hD_le : (evalParamsOf x).dIn ≤ (evalParamsOf x).N₁ * (evalParamsOf x).dIn :=
    Nat.le_mul_of_pos_left _ hN1
  have hxn : x.n < 2 ^ x.n := Nat.lt_two_pow_self
  constructor <;> dsimp only [fastLen] <;> omega

private theorem size_fastLen_pos (x : SymAndThrInstance) : 0 < (fastLen x).size :=
  Nat.size_pos.mpr (by dsimp only [fastLen]; omega)

theorem size_fastLen_add_one (x : SymAndThrInstance) :
    (fastLen x + 1).size ≤ (fastLen x).size + 1 := by
  have hpos := size_fastLen_pos x
  have h1s : (1 : ℕ).size = 1 := by decide
  have h := Nat.size_add_le_max (fastLen x) 1
  omega

theorem size_B_le_fastWidth (x : SymAndThrInstance) :
    (evalParamsOf x).B.size ≤ 2 * (fastLen x).size + 1 := by
  have hd := fastLen_dom x
  have hB : (evalParamsOf x).B ≤ fastLen x * fastLen x + 1 := by
    have hM : (evalParamsOf x).M ≤ fastLen x := hd.M_le
    have hK : (evalParamsOf x).K ≤ fastLen x := hd.K_le
    have hmul := Nat.mul_le_mul hM hK
    have hBeq : (evalParamsOf x).B = max 1 ((evalParamsOf x).M * (evalParamsOf x).K) := rfl
    omega
  have h1 := (Nat.size_le_size hB).trans (Nat.size_add_le_max _ _)
  have h2 := Nat.size_mul_le (fastLen x) (fastLen x)
  have hpos := size_fastLen_pos x
  have h1s : (1 : ℕ).size = 1 := by decide
  omega

theorem fastLen_size_bigO : (fun x => (fastLen x).size) ≼ fastWidth :=
  ⟨1, fun x => by dsimp only [fastWidth]; omega⟩

theorem encNat_le_fastWidth {f : SymAndThrInstance → ℕ} (hf : ∀ x, f x ≤ fastLen x) :
    (fun x => (encNat (f x)).length) ≼ fastWidth :=
  ⟨1, fun x => by
    dsimp only
    rw [length_encNat_eq_size]
    have := Nat.size_le_size (hf x)
    dsimp only [fastWidth]
    omega⟩

theorem encNat_mem_range_le {nFn : SymAndThrInstance → ℕ}
    (hle : ∀ x, nFn x ≤ fastLen x) :
    ∀ x, ∀ idx ∈ List.range (nFn x), (encNat idx).length ≤ 1 * (fastWidth x + 1) := by
  intro x idx hi
  rw [length_encNat_eq_size]
  have := Nat.size_le_size ((List.mem_range.mp hi).le.trans (hle x))
  dsimp only [fastWidth]
  omega

theorem encNat_mem_div_range_le {nFn dFn : SymAndThrInstance → ℕ}
    (hle : ∀ x, nFn x ≤ fastLen x) :
    ∀ x, ∀ v ∈ (List.range (nFn x)).map (fun idx => idx / dFn x),
      (encNat v).length ≤ 1 * (fastWidth x + 1) := by
  intro x v hv
  obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp hv
  rw [length_encNat_eq_size]
  have := Nat.size_le_size
    ((Nat.div_le_self idx (dFn x)).trans ((List.mem_range.mp hi).le.trans (hle x)))
  dsimp only [fastWidth]
  omega

theorem encNat_mem_mod_range_le {nFn dFn : SymAndThrInstance → ℕ}
    (hle : ∀ x, nFn x ≤ fastLen x) :
    ∀ x, ∀ v ∈ (List.range (nFn x)).map (fun idx => idx % dFn x),
      (encNat v).length ≤ 1 * (fastWidth x + 1) := by
  intro x v hv
  obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp hv
  rw [length_encNat_eq_size]
  have := Nat.size_le_size
    ((Nat.mod_le idx (dFn x)).trans ((List.mem_range.mp hi).le.trans (hle x)))
  dsimp only [fastWidth]
  omega

theorem range_len_bigO {f : SymAndThrInstance → ℕ} (hf : ∀ x, f x ≤ fastLen x) :
    (fun x => (List.range (f x)).length) ≼ fastLen :=
  ⟨1, fun x => by dsimp only; rw [List.length_range]; have := hf x; omega⟩

private theorem length_encEvalParams_le (x : SymAndThrInstance) :
    (encEvalParams (evalParamsOf x)).length ≤ 30 * (fastWidth x + 1) := by
  have hd := fastLen_dom x
  have hB : (encNat (evalParamsOf x).B).length ≤ 2 * (fastLen x).size + 1 := by
    rw [length_encNat_eq_size]; exact size_B_le_fastWidth x
  have hn : (evalParamsOf x).n = x.n := rfl
  have hn1 : (evalParamsOf x).n₁ ≤ x.n + 1 := by dsimp only [evalParamsOf]; omega
  have hn2 : (evalParamsOf x).n₂ ≤ x.n := by dsimp only [evalParamsOf]; omega
  have hsz {m : ℕ} (hm : m ≤ fastLen x) : (encNat m).length ≤ (fastLen x).size := by
    rw [length_encNat_eq_size]; exact Nat.size_le_size hm
  have hN1 := hsz hd.N₁_le; have hN2 := hsz hd.N₂_le; have hM := hsz hd.M_le
  have hL := hsz hd.lTot_le; have hD := hsz hd.dIn_le
  have hbk := hsz hd.bucketSz_le
  have henc : (encEvalParams (evalParamsOf x)).length ≤
      2 * (evalParamsOf x).n + 2 * (evalParamsOf x).n₁ + 2 * (evalParamsOf x).n₂ +
      2 * (encNat (evalParamsOf x).N₁).length + 2 * (encNat (evalParamsOf x).N₂).length +
      2 * (encNat (evalParamsOf x).M).length + 2 * (evalParamsOf x).K +
      2 * (evalParamsOf x).W + 2 * (encNat (evalParamsOf x).B).length +
      2 * (encNat (evalParamsOf x).lTot).length + 2 * (encNat (evalParamsOf x).dIn).length +
      (encNat (evalParamsOf x).bucketSz).length + 12 := by
    enc_len [encEvalParams_apply, encEvalParamsFields, encUnary_apply, List.length_replicate]
  dsimp only [fastWidth]
  omega

theorem size_evalHalf_le_of_enc {n₂ a b : ℕ} {L : IntLTFCode} {M : ℕ}
    (hL : (encIntLTFCode L).length ≤ M) :
    (encIntBin (evalHalfHi n₂ L a)).length ≤ 2 * M + 2 ∧
    (encIntBin (evalHalfLo n₂ L b)).length ≤ 2 * M + 3 := by
  have hzip_sz (ws : List ℤ) (bs : List Bool) (hsub : ∀ w ∈ ws, w ∈ L.weights) :
      ((ws.zip bs).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0).sum.natAbs.size ≤
        M + ws.length.size := by
    have hmem : ∀ z ∈ (ws.zip bs).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0,
        z.natAbs.size ≤ M := by
      intro z hz
      obtain ⟨⟨w, bit⟩, hzb, rfl⟩ := List.mem_map.mp hz
      cases bit
      · simp
      · simp only [↓reduceIte]
        have hw : w ∈ L.weights := hsub w (List.of_mem_zip hzb).1
        have := ((length_le_encList_of_mem encIntBin hw).trans
          (encIntLTFCode_weights_length_le L)).trans hL
        rw [length_encIntBin] at this; omega
    have h1 := Int.size_natAbs_sum_le hmem
    have hlen : ((ws.zip bs).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0).length ≤
        ws.length := by simp
    exact h1.trans (Nat.add_le_add_left (Nat.size_le_size hlen) M)
  have hwl : L.weights.length ≤ M :=
    (length_le_length_encList encIntBin L.weights).trans
      ((encIntLTFCode_weights_length_le L).trans hL)
  have hhi := (hzip_sz (L.weights.drop n₂) (Nat.bits a) fun w h => List.mem_of_mem_drop h).trans
    (Nat.add_le_add_left ((Nat.size_le_size (by simp; omega)).trans (Nat.size_le_self M)) M)
  have hlo_s := (hzip_sz (L.weights.take n₂) (Nat.bits b) fun w h => List.mem_of_mem_take h).trans
    (Nat.add_le_add_left ((Nat.size_le_size (by simp; omega)).trans (Nat.size_le_self M)) M)
  have ht : L.threshold.natAbs.size ≤ M := by
    have := (encIntLTFCode_threshold_length_le L).trans hL
    rw [length_encIntBin] at this; omega
  have hlo := (Int.size_natAbs_sub_le L.threshold
    (((L.weights.take n₂).zip (Nat.bits b)).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0).sum)
  dsimp only [evalHalfHi, evalHalfLo]
  rw [length_encIntBin, length_encIntBin]
  omega

private theorem ofDigits_eq_foldl_reverse (B : ℕ) (v : List ℕ) :
    Nat.ofDigits B v = v.reverse.foldl (fun acc d => acc * B + d) 0 := by
  induction v with
  | nil => rfl
  | cons d ds ih =>
    simp only [Nat.ofDigits_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih]
    ring

private theorem checkTupleGe_eq_foldl (B σ : ℕ) (βs : List ℕ) :
    checkTupleGe B σ βs =
      (βs.foldl (fun st β => (st.1 / B, st.2 && decide (β ≤ st.1 % B))) (σ, true)).2 := by
  have h : ∀ (σ : ℕ) (acc : Bool) (l : List ℕ),
      (l.foldl (fun st β => (st.1 / B, st.2 && decide (β ≤ st.1 % B))) (σ, acc)).2 =
        (acc && checkTupleGe B σ l) := by
    intro σ acc l
    induction l generalizing σ acc with
    | nil => simp [checkTupleGe]
    | cons β rest ih => simp only [List.foldl_cons, checkTupleGe, ih, Bool.and_assoc]
  simpa using (h σ true βs).symm

theorem size_ofDigits_le (B : ℕ) (v : List ℕ) (M : ℕ)
    (hv : ∀ d ∈ v, d.size ≤ M) :
    (Nat.ofDigits B v).size ≤ v.length * (B.size + M + 1) := by
  suffices ∀ (acc : ℕ) (l : List ℕ), (∀ d ∈ l, d.size ≤ M) →
      (l.foldl (fun a d => a * B + d) acc).size ≤ acc.size + l.length * (B.size + M + 1) by
    rw [ofDigits_eq_foldl_reverse]
    simpa only [Nat.size_zero, Nat.zero_add, List.length_reverse] using
      this 0 v.reverse fun d hd => hv d (List.mem_reverse.mp hd)
  intro acc l
  induction l generalizing acc with
  | nil => intro _; simp
  | cons d rest ih =>
    intro hl
    have hd := hl d List.mem_cons_self
    have hstep : (acc * B + d).size ≤ acc.size + B.size + M + 1 := by
      have h1 := Nat.size_add_le_max (acc * B) d
      have h2 := Nat.size_mul_le acc B
      omega
    have hr := ih (acc * B + d) fun u hu => hl u (List.mem_cons_of_mem _ hu)
    simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! #### 4.2 Reusable `fastBox` combinators -/

theorem box_evalParams_sz :
    (fun x => (encEvalParams (evalParamsOf x)).length) ≼ fastWidth :=
  ⟨30, length_encEvalParams_le⟩

theorem box_n :
    ComputableInOWithOutput SymAndThrInstance.n encSymAndThrInstance encNat (fastBox 1)
      (fastBox 1) :=
  encSymAndThrInstance_n_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

theorem box_gates :
    ComputableInOWithOutput SymAndThrInstance.gates encSymAndThrInstance
      (encList (encList encIntLTFCode))
      (fastBox 1) (fastBox 1) :=
  encSymAndThrInstance_gates_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

theorem box_poly {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {d₁ : ℕ} {g : SymAndThrInstance → α} {h : α → β}
    (hg : ComputableInOWithOutput g encSymAndThrInstance encA (fastBox d₁) (fastBox d₁))
    (hh : ComputableInPolyTime h encA encB)
    (hbd : (fun x => (encA (g x)).length) ≼ fastWidth) :
    ∃ d,
      ComputableInOWithOutput (fun x => h (g x)) encSymAndThrInstance encB (fastBox d)
      (fastBox d) := by
  obtain ⟨dh, _, hdeg⟩ := hh.exists_degree
  exact ⟨_, computableInO_comp_polyBox hg hdeg.inO (hbd.add (BigOLe.const 1 fastWidth))⟩

theorem box_listRange_le {d₁ : ℕ} {nFn : SymAndThrInstance → ℕ}
    (hn : ComputableInOWithOutput nFn encSymAndThrInstance encNat (fastBox d₁) (fastBox d₁))
    (hle : ∀ x, nFn x ≤ fastLen x) :
    ∃ d, ComputableInOWithOutput (fun x => List.range (nFn x)) encSymAndThrInstance (encList encNat)
      (fastBox d) (fastBox d) :=
  computableInO_listRange_box hn ⟨1, fun x => by have := hle x; omega⟩ (encNat_le_fastWidth hle)

private theorem box_natToUnary :
    ∃ d, ComputableInOWithOutput (fun x : SymAndThrInstance => x.n) encSymAndThrInstance encUnary
      (fastBox d) (fastBox d) := by
  obtain ⟨dr, hr⟩ := box_listRange_le box_n fun x => (fastLen_dom x).n_lt.le
  have hlen := (ComputableInOWithOutput.listLengthUnary encNat).comp hr
  have hlist : (fun x => (encList encNat (List.range x.n)).length) ≼ fastBox (max dr 1) :=
    BigOLe.encList_linearPolyBox encNat (range_len_bigO fun x => (fastLen_dom x).n_lt.le)
      ⟨1, encNat_mem_range_le fun x => (fastLen_dom x).n_lt.le⟩ (le_max_right _ _)
  have hbox : fastBox dr ≼ fastBox (max dr 1) :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_left _ _)
  exact ⟨max dr 1, (hlen.of_enc_eq fun x => congrArg encUnary List.length_range.symm).weaken
    (hbox.add hlist) (hbox.add hlist)⟩

/-! #### 4.3 Polynomial-time leaf helpers -/

private theorem polyTime_scanMetaStep :
    ComputableInPolyTime (fun q : ScanMeta × List IntLTFCode => scanMetaStep q.1 q.2)
      (encProd encScanMeta (encList encIntLTFCode)) encScanMeta := by
  have hW_g : ComputableInPolyTime (fun q : ScanMeta × List IntLTFCode => listMax ltfBits q.2)
      (encProd encScanMeta (encList encIntLTFCode)) encUnary :=
    ((unary_foldl_max 0).comp ((map computableInPolyTime_ltfBits).comp (snd _ _))).of_enc_eq
      fun q => congrArg encUnary (by simp only [Function.comp_apply, List.foldl_map,
        foldl_max_eq_listMax, Nat.zero_max])
  have hall : ComputableInPolyTime (fun q : ScanMeta × List IntLTFCode =>
      q.2.all fun L => decide (L.weights.length ≤ q.1.n))
      (encProd encScanMeta (encList encIntLTFCode)) encBool :=
    allWithInput (test := fun (q : ScanMeta × List IntLTFCode) (L : IntLTFCode) =>
      decide (L.weights.length ≤ q.1.n)) (snd _ _) (binary_le' (by polytime) (by polytime))
  polytime [scanMetaStep]

private theorem polyTime_inFastRegimeOfMeta :
    ComputableInPolyTime inFastRegimeOfMeta encScanMeta encBool := by
  have hB : ComputableInPolyTime (fun m : ScanMeta => max 1 (m.M * m.K)) encScanMeta encNat :=
    binary_max' (const 1) (by polytime)
  have hpow : ComputableInPolyTime (fun m : ScanMeta =>
      (4 * m.M * max 1 (m.M * m.K) ^ m.K) ^ 9) encScanMeta encNat :=
    binary_pow' (binary_mul' (by polytime) (binary_pow' hB (by polytime))) (const 9)
  have hsz : ComputableInPolyTime (fun m : ScanMeta =>
      ((4 * m.M * max 1 (m.M * m.K) ^ m.K) ^ 9 - 1).size) encScanMeta encNat :=
    unary_to_binary.comp (binary_size.comp (binary_sub' hpow (const 1)))
  have hle : ComputableInPolyTime (fun m : ScanMeta =>
      decide (((4 * m.M * max 1 (m.M * m.K) ^ m.K) ^ 9 - 1).size ≤ (m.n + 1) / 2))
      encScanMeta encBool :=
    binary_le' hsz (by polytime)
  polytime [inFastRegimeOfMeta]

private theorem polyTime_weightedBitSum :
    ComputableInPolyTime
      (fun p : List ℤ × List Bool => ((p.1.zip p.2).map fun q => if q.2 then q.1 else 0).sum)
      (encProd (encList encIntBin) encBits) encIntBin := by
  have hzip := (zip encIntBin encBool).comp
    ((fst (encList encIntBin) encBits).prod (bitsToList.comp (snd _ _)))
  have hsel : ComputableInPolyTime (fun q : ℤ × Bool => if q.2 then q.1 else 0)
      (encProd encIntBin encBool) encIntBin := by polytime
  exact intBin_sum.comp ((map hsel).comp hzip)

theorem polyTime_evalHalfHi :
    ComputableInPolyTime (fun p : (ℕ × IntLTFCode) × ℕ => evalHalfHi p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encIntLTFCode) encNat) encIntBin := by
  have hdrop : ComputableInPolyTime (fun p : (ℕ × IntLTFCode) × ℕ => p.1.2.weights.drop p.1.1)
      (encProd (encProd encUnary encIntLTFCode) encNat) (encList encIntBin) :=
    listDropWithInput (by polytime) (by polytime)
  exact polyTime_weightedBitSum.comp (hdrop.prod (natBits.comp (snd _ _)))

theorem polyTime_evalHalfLo :
    ComputableInPolyTime (fun p : (ℕ × IntLTFCode) × ℕ => evalHalfLo p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encIntLTFCode) encNat) encIntBin := by
  have htake : ComputableInPolyTime (fun p : (ℕ × IntLTFCode) × ℕ => p.1.2.weights.take p.1.1)
      (encProd (encProd encUnary encIntLTFCode) encNat) (encList encIntBin) :=
    listTakeWithInput (by polytime) (by polytime)
  exact intBin_sub' (by polytime)
    (polyTime_weightedBitSum.comp (htake.prod (natBits.comp (snd _ _))))

theorem polyTime_evalIntLTFCodeBits :
    ComputableInPolyTime (fun p : List Bool × IntLTFCode => evalIntLTFCodeBits p.1 p.2)
      (encProd encBits encIntLTFCode) encBool :=
  intBin_le' (by polytime) (polyTime_weightedBitSum.comp
    (by polytime : ComputableInPolyTime (fun p : List Bool × IntLTFCode => (p.2.weights, p.1))
      (encProd encBits encIntLTFCode) (encProd (encList encIntBin) encBits)))

theorem polyTime_keyBits :
    ComputableInPolyTime (fun p : ℕ × ℤ => keyBits p.1 p.2)
      (encProd encUnary encIntBin) encBits := by
  have hneg_low : ComputableInPolyTime (fun p : ℕ × ℤ => lowBits p.1 (p.2.natAbs - 1))
      (encProd encUnary encIntBin) encBits := by polytime
  have hneg := bitsAppend (bitsMapWithInput (f := fun _ b => !b) hneg_low (by polytime))
    (const [false])
  have hpos : ComputableInPolyTime (fun p : ℕ × ℤ => lowBits p.1 p.2.natAbs ++ [true])
      (encProd encUnary encIntBin) encBits := by polytime
  have hnn : ComputableInPolyTime (fun p : ℕ × ℤ => !(decide (p.2 < 0)))
      (encProd encUnary encIntBin) encBool := by polytime
  refine (hnn.ite' hpos hneg).of_enc_eq fun ⟨S, z⟩ => congrArg encBits ?_
  dsimp only [keyBits]
  by_cases h : 0 ≤ z
  · simp [h, show ¬ z < 0 by omega]
  · simp [h, show z < 0 by omega]

theorem polyTime_ofDigits :
    ComputableInPolyTime (fun p : ℕ × List ℕ => Nat.ofDigits p.1 p.2)
      (encProd encNat (encList encNat)) encNat := by
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2 * p.1.1 + p.2)
      (encProd (encProd encNat encNat) encNat) encNat := by polytime
  have hrev := (listReverse encNat).comp (snd encNat (encList encNat))
  have hfold := foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encNat) (par := Prod.fst) (list := fun p => p.2.reverse)
    (init := fun _ => 0) (step := fun B acc d => acc * B + d)
    (fst encNat (encList encNat)) hrev (const 0) hstep
    (growth := fun p => (encProd encNat (encList encNat) p).length + 2)
    (.add .self (.const 2))
    fun p acc d hd => by
      have hB : p.1.size ≤ (encProd encNat (encList encNat) p).length := by
        rw [← length_encNat_eq_size]; exact length_le_encProd_left encNat (encList encNat) p
      have hd_sz : d.size ≤ (encProd encNat (encList encNat) p).length := by
        rw [← length_encNat_eq_size]
        exact (length_le_encList_of_mem encNat (List.mem_reverse.mp hd)).trans
          (length_le_encProd_right encNat (encList encNat) p)
      rw [length_encNat_eq_size, length_encNat_eq_size]
      have h1 := Nat.size_add_le_max (acc * p.1) d
      have h2 := Nat.size_mul_le acc p.1
      omega
  exact hfold.of_enc_eq fun p => congrArg encNat (ofDigits_eq_foldl_reverse p.1 p.2)

theorem polyTime_checkTupleGe :
    ComputableInPolyTime (fun p : ℕ × (ℕ × List ℕ) => checkTupleGe p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat (encList encNat))) encBool := by
  let encIn := encProd encNat (encProd encNat (encList encNat))
  let encSt := encProd encNat encBool
  have hle : ComputableInPolyTime (fun p : (ℕ × (ℕ × Bool)) × ℕ =>
      decide (p.2 ≤ p.1.2.1 % p.1.1)) (encProd (encProd encNat encSt) encNat) encBool :=
    binary_le' (by polytime) (by polytime)
  have hstep : ComputableInPolyTime (fun p : (ℕ × (ℕ × Bool)) × ℕ =>
      (p.1.2.1 / p.1.1, p.1.2.2 && decide (p.2 ≤ p.1.2.1 % p.1.1)))
      (encProd (encProd encNat encSt) encNat) encSt := by polytime
  have hfold := foldlWith_inv (encA := encNat) (encL := encList encNat) (encB := encSt)
    (par := Prod.fst) (list := fun p => p.2.2) (init := fun p => (p.2.1, true))
    (step := fun B st β => (st.1 / B, st.2 && decide (β ≤ st.1 % B)))
    (by polytime) (by polytime) (by polytime) hstep
    (inv := fun p st => st.1 ≤ p.2.1) (fun _ => le_rfl)
    (fun _ st _ _ hle => (Nat.div_le_self _ _).trans hle)
    (size := fun p => 2 * (encIn p).length + 5)
    ((PolyBounded.const 2).mul .self |>.add (.const 5))
    fun p st hle => by
      have h1 : (encNat st.1).length ≤ (encIn p).length := by
        have hσ_le : (encNat p.2.1).length ≤ (encIn p).length :=
          (length_le_encProd_left encNat (encList encNat) p.2).trans
            (length_le_encProd_right encNat _ p)
        exact (length_encNat_mono hle).trans hσ_le
      have h2 := encBool_length_le_two st.2
      dsimp only [encSt]
      enc_len
  exact ((snd encNat encBool).comp hfold).of_enc_eq fun p =>
    congrArg encBool (checkTupleGe_eq_foldl p.1 p.2.1 p.2.2)

private theorem polyTime_checkPrefixGe :
    ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ) => checkPrefixGe p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) (encList encNat))) encBool := by
  have hzip := (zip encNat encNat).comp (snd encUnary (encProd (encList encNat) (encList encNat)))
  have htake := listTakeWithInput hzip (fst _ _)
  exact allWithInput (test := fun _ (q : ℕ × ℕ) => decide (q.2 ≤ q.1)) htake (by polytime)

theorem polyTime_evalBndCand :
    ComputableInPolyTime (fun p : EvalParams × BndCand => evalBndCand p.1 p.2)
      (encProd encEvalParams encBndCand) (encList (encProd encBits encBool)) := by
  have hpre : ComputableInPolyTime (fun p : EvalParams × BndCand =>
      checkPrefixGe p.2.r₀ p.2.bktVec p.2.betaVec) (encProd encEvalParams encBndCand) encBool :=
    polyTime_checkPrefixGe.comp (by polytime : ComputableInPolyTime
      (fun p : EvalParams × BndCand => (p.2.r₀, p.2.bktVec, p.2.betaVec))
      (encProd encEvalParams encBndCand)
      (encProd encUnary (encProd (encList encNat) (encList encNat))))
  have hall : ComputableInPolyTime (fun p : EvalParams × BndCand =>
      p.2.gate.all fun L => decide (evalHalfLo p.1.n₂ L p.2.b ≤ evalHalfHi p.1.n₂ L p.2.a))
      (encProd encEvalParams encBndCand) encBool :=
    allWithInput (by polytime : ComputableInPolyTime (fun p : EvalParams × BndCand => p.2.gate)
      (encProd encEvalParams encBndCand) (encList encIntLTFCode))
      (intBin_le'
        (polyTime_evalHalfLo.comp (by polytime : ComputableInPolyTime
          (fun q : (EvalParams × BndCand) × IntLTFCode => ((q.1.1.n₂, q.2), q.1.2.b))
          (encProd (encProd encEvalParams encBndCand) encIntLTFCode)
          (encProd (encProd encUnary encIntLTFCode) encNat)))
        (polyTime_evalHalfHi.comp (by polytime : ComputableInPolyTime
          (fun q : (EvalParams × BndCand) × IntLTFCode => ((q.1.1.n₂, q.2), q.1.2.a))
          (encProd (encProd encEvalParams encBndCand) encIntLTFCode)
          (encProd (encProd encUnary encIntLTFCode) encNat))))
  polytime [evalBndCand]

/-! #### 4.4 Stage 0 & Stage 1 `ComputableInOWithOutput` certificates -/

/-- Width scale for the initial scalar metadata scan `scanMeta`. -/
@[expose] def metaW (x : SymAndThrInstance) : ℕ :=
  x.n.size + x.gates.length.size + maxGateEnc x + (encSymAndThrInstance x).length.size + 1

private theorem encScanMeta_length_le_fields (r : ScanMeta) :
    (encScanMeta r).length ≤
      2 * (encNat r.n).length + 2 * (encNat r.M).length + 2 * r.K + 2 * r.W +
      2 * (encNat r.lTot).length + (encBool r.valid).length + 6 := by
  enc_len [encScanMeta_apply, encScanMetaFields, encUnary_apply, List.length_replicate]

private theorem scanMeta_state_enc_le (x : SymAndThrInstance) (j : ℕ) :
    (encScanMeta ((x.gates.take j).foldl scanMetaStep ⟨x.n, 0, 0, 0, 0, true⟩)).length ≤
      14 * metaW x := by
  obtain ⟨hn, hM, hK, hW, hL, _⟩ := foldl_scanMetaStep (x.gates.take j) ⟨x.n, 0, 0, 0, 0, true⟩
  set r := (x.gates.take j).foldl scanMetaStep ⟨x.n, 0, 0, 0, 0, true⟩
  dsimp only at hn hM hK hW hL
  have hM_le : r.M ≤ x.gates.length := by
    rw [hM, Nat.zero_add, List.length_take]
    omega
  have hK_le : r.K ≤ maxGateEnc x := by
    rw [hK, Nat.zero_max]
    exact (listMax_le fun g hg =>
      le_listMax (f := List.length) (List.mem_of_mem_take hg)).trans (gate_K_W_le_maxGateEnc x).1
  have hW_le : r.W ≤ maxGateEnc x := by
    rw [hW, Nat.zero_max]
    exact (listMax_le fun g hg =>
      le_listMax (f := fun g => listMax ltfBits g) (List.mem_of_mem_take hg)).trans
      (gate_K_W_le_maxGateEnc x).2
  have hL_le : r.lTot ≤ (encSymAndThrInstance x).length := by
    rw [hL, Nat.zero_add]
    have hsub : ((x.gates.take j).map List.length).sum ≤ (x.gates.map List.length).sum := by
      conv_rhs => rw [← List.take_append_drop j x.gates, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    exact hsub.trans (lTot_le_enc x)
  have henc := encScanMeta_length_le_fields r
  have hMs : (encNat r.M).length ≤ x.gates.length.size := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size hM_le
  have hLs : (encNat r.lTot).length ≤ (encSymAndThrInstance x).length.size := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size hL_le
  have hns : (encNat r.n).length = x.n.size := by
    rw [hn, length_encNat_eq_size]
  have hbv := encBool_length_le_two r.valid
  dsimp only [metaW]; omega

private theorem computableInO_scanMeta :
    ∃ d, ComputableInOWithOutput scanMeta encSymAndThrInstance encScanMeta
      (fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ d)
      (fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ d) := by
  let step : ScanMeta × List IntLTFCode → ScanMeta := fun q => scanMetaStep q.1 q.2
  let lMax (q : ScanMeta × List (List IntLTFCode)) : ℕ :=
    listMax (fun j => (encScanMeta (streamState q.1 step q.2 j)).length)
      (List.range (q.2.length + 1)) +
    listMax (fun g => (encList encIntLTFCode g).length) q.2
  obtain ⟨ds, hsf⟩ := ComputableInOWithOutput.streamFold_pair_final (encA := encList encIntLTFCode)
    (encS := encScanMeta) (encOut := encScanMeta) polyTime_scanMetaStep id' (lMax := lMax)
    (fun q j hj => (le_listMax
      (f := fun j => (encScanMeta (streamState q.1 step q.2 j)).length)
      (List.mem_range.mpr (Nat.lt_add_one_of_le hj))).trans (Nat.le_add_right _ _))
    (fun q j hj => (le_listMax (f := fun g => (encList encIntLTFCode g).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  have hinit :
    ComputableInOWithOutput (fun x : SymAndThrInstance => (⟨x.n, 0, 0, 0, 0, true⟩ : ScanMeta))
      encSymAndThrInstance encScanMeta
      (fun x => (encSymAndThrInstance x).length) (fun x => (encSymAndThrInstance x).length) :=
    (encScanMeta_mk_inO encSymAndThrInstance_n_inO (ComputableInOWithOutput.constZero 0)
      (ComputableInOWithOutput.constZero 0) (ComputableInOWithOutput.constZero 0)
      (ComputableInOWithOutput.constZero 0) (ComputableInOWithOutput.constZero true)).weaken
        (by bigO) (by bigO)
  have hlMax : (fun x : SymAndThrInstance =>
      lMax (⟨x.n, 0, 0, 0, 0, true⟩, x.gates) + 1) ≼ metaW := by
    refine ⟨16, fun x => ?_⟩
    have h1 : listMax (fun j =>
        (encScanMeta (streamState ⟨x.n, 0, 0, 0, 0, true⟩ step x.gates j)).length)
        (List.range (x.gates.length + 1)) ≤ 14 * metaW x :=
      listMax_le fun j _ => scanMeta_state_enc_le x j
    have h2 : listMax (fun g => (encList encIntLTFCode g).length) x.gates ≤ metaW x := by
      dsimp only [maxGateEnc, metaW]; omega
    dsimp only [lMax]; omega
  refine ⟨ds, ((hsf.comp (hinit.prod encSymAndThrInstance_gates_inO)).of_enc_eq
    fun _ => rfl).weaken ?_ ?_⟩
  · exact BigOLe.add ⟨2, fun x => by dsimp only; omega⟩
      (BigOLe.mul_pow_linearPolyBox (e := fun x => (encSymAndThrInstance x).length)
        (N := fun x => x.gates.length) (W := metaW)
        ⟨1, fun x => by dsimp only; omega⟩ hlMax le_rfl)
  · exact BigOLe.add ⟨2, fun x => by dsimp only; omega⟩
      (BigOLe.pow_linearPolyBox (e := fun x => (encSymAndThrInstance x).length)
        (N := fun x => x.gates.length) (W := metaW) hlMax le_rfl)

theorem computableInO_inFastRegime :
    ∃ d, ComputableInOWithOutput inFastRegime encSymAndThrInstance encBool
      (fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ d)
      (fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ d) := by
  obtain ⟨dm, hm⟩ := computableInO_scanMeta
  obtain ⟨dr, _, hdeg⟩ := polyTime_inFastRegimeOfMeta.exists_degree
  have hmlen : (fun x => (encScanMeta (scanMeta x)).length + 1) ≼ metaW :=
    ⟨15, fun x => by
      have h := scanMeta_state_enc_le x x.gates.length
      rw [List.take_length] at h
      dsimp only [scanMeta]; omega⟩
  let D := max dm dr
  have h1 : (fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ dm) ≼
      fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ D :=
    BigOLe.of_le fun x => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_left dm dr)
  have h2 : (fun x => ((encScanMeta (scanMeta x)).length + 1) ^ dr) ≼
      fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ D :=
    BigOLe.pow_linearPolyBox (e := fun x => (encSymAndThrInstance x).length)
      (N := fun x => x.gates.length) (W := metaW) hmlen (le_max_right dm dr)
  exact ⟨D, (hdeg.inO.comp hm).weaken (h1.add h2) (h1.add h2)⟩

private theorem encScanMeta_scanMeta_le_fastWidth (x : SymAndThrInstance) :
    (encScanMeta (scanMeta x)).length ≤ 14 * (fastWidth x + 1) := by
  obtain ⟨hn, hM, hK, hW, hL, _⟩ := scanMeta_spec x
  have hd := fastLen_dom x
  have henc := encScanMeta_length_le_fields (scanMeta x)
  rw [hn, hM, hK, hW, hL, length_encNat_eq_size, length_encNat_eq_size,
    length_encNat_eq_size] at henc
  have hns := Nat.size_le_size hd.n_lt.le
  have hMs : x.gates.length.size ≤ (fastLen x).size := by
    rw [← evalParams_M x]
    exact Nat.size_le_size hd.M_le
  have hLs : (x.gates.map List.length).sum.size ≤ (fastLen x).size := by
    rw [← evalParams_lTot x]
    exact Nat.size_le_size hd.lTot_le
  have hK' : x.maxFanIn = (evalParamsOf x).K := (evalParams_K x).symm
  have hW' : x.maxWeightBits = (evalParamsOf x).W := (evalParams_W x).symm
  have hbv := encBool_length_le_two (scanMeta x).valid
  dsimp only [fastWidth]; omega

private theorem box_scanMeta :
    ∃ d,
      ComputableInOWithOutput scanMeta encSymAndThrInstance encScanMeta (fastBox d) (fastBox d) :=
      by
  obtain ⟨dm, hm⟩ := computableInO_scanMeta
  have hmw : (fun x => metaW x + 1) ≼ fastWidth := ⟨6, fun x => by
    dsimp only
    have hd := fastLen_dom x
    have hMs : x.gates.length.size ≤ (fastLen x).size := by
      rw [← evalParams_M x]; exact Nat.size_le_size hd.M_le
    have hns : x.n.size ≤ (fastLen x).size := Nat.size_le_size hd.n_lt.le
    dsimp only [metaW, fastWidth]; omega⟩
  have hlen : (fun x => x.gates.length + 1) ≼ fastLen :=
    ⟨1, fun x => by dsimp only; rw [← evalParams_M x]; have := (fastLen_dom x).M_le; omega⟩
  exact ⟨dm, hm.weaken
    (BigOLe.linearPolyBox_base.add (BigOLe.mul_pow_linearPolyBox hlen hmw le_rfl))
    (BigOLe.linearPolyBox_base.add (BigOLe.mul_pow_linearPolyBox hlen hmw le_rfl))⟩

theorem innerDim_take_le_dIn (x : SymAndThrInstance) (j : ℕ) :
    innerDim (evalParamsOf x).B (x.gates.take j) ≤ (evalParamsOf x).dIn := by
  change innerDim (evalParamsOf x).B (x.gates.take j) ≤ innerDim (evalParamsOf x).B x.gates
  conv_rhs => rw [← List.take_append_drop j x.gates]
  simp only [innerDim, List.map_append, List.sum_append]
  omega

private theorem foldl_innerDim_eq (B acc : ℕ) (gs : List (List IntLTFCode)) :
    gs.foldl (fun (s : ℕ × ℕ) (g : List IntLTFCode) => (s.1, s.2 + s.1 ^ g.length)) (B, acc) =
      (B, acc + innerDim B gs) := by
  induction gs generalizing acc with
  | nil => simp [innerDim]
  | cons g rest ih =>
    simp only [List.foldl_cons, ih, innerDim, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem box_innerDim :
    ∃ d, ComputableInOWithOutput (fun x : SymAndThrInstance => innerDim (evalParamsOf x).B x.gates)
      encSymAndThrInstance encNat (fastBox d) (fastBox d) := by
  obtain ⟨dm, hm⟩ := box_scanMeta
  have hB_poly : ComputableInPolyTime (fun m : ScanMeta => max 1 (m.M * m.K)) encScanMeta encNat :=
    binary_max' (const 1) (by polytime)
  obtain ⟨dB, hB⟩ := box_poly hm hB_poly ⟨14, fun x => encScanMeta_scanMeta_le_fastWidth x⟩
  let step : (ℕ × ℕ) × List IntLTFCode → ℕ × ℕ := fun q => (q.1.1, q.1.2 + q.1.1 ^ q.2.length)
  have hstep : ComputableInPolyTime step
      (encProd (encProd encNat encNat) (encList encIntLTFCode)) (encProd encNat encNat) := by
    polytime [step]
  let lMax (q : (ℕ × ℕ) × List (List IntLTFCode)) : ℕ :=
    listMax (fun j => (encProd encNat encNat (streamState q.1 step q.2 j)).length)
      (List.range (q.2.length + 1)) + listMax (fun g => (encList encIntLTFCode g).length) q.2
  obtain ⟨ds, hsf⟩ := ComputableInOWithOutput.streamFold_pair_final (encA := encList encIntLTFCode)
    (encS := encProd encNat encNat) (encOut := encNat) hstep (snd encNat encNat) (lMax := lMax)
    (fun q j hj => (le_listMax
      (f := fun j => (encProd encNat encNat (streamState q.1 step q.2 j)).length)
      (List.mem_range.mpr (Nat.lt_add_one_of_le hj))).trans (Nat.le_add_right _ _))
    (fun q j hj => (le_listMax (f := fun g => (encList encIntLTFCode g).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  have hlMax : (fun x => lMax (((evalParamsOf x).B, 0), x.gates) + 1) ≼ fastWidth := by
    refine ⟨12, fun x => ?_⟩
    have h1 : listMax (fun j =>
        (encProd encNat encNat (streamState ((evalParamsOf x).B, 0) step x.gates j)).length)
        (List.range (x.gates.length + 1)) ≤ 8 * fastWidth x := listMax_le fun j _ => by
      have hst_eq : streamState ((evalParamsOf x).B, 0) step x.gates j =
          ((evalParamsOf x).B, innerDim (evalParamsOf x).B (x.gates.take j)) := by
        simpa only [streamState, Nat.zero_add] using
          foldl_innerDim_eq (evalParamsOf x).B 0 (x.gates.take j)
      rw [hst_eq]
      have hBsz := size_B_le_fastWidth x
      have hDsz := Nat.size_le_size
        ((innerDim_take_le_dIn x j).trans (fastLen_dom x).dIn_le)
      enc_len [length_encNat_eq_size, fastWidth]
    have h2 : listMax (fun g => (encList encIntLTFCode g).length) x.gates ≤ fastWidth x := by
      dsimp only [maxGateEnc, fastWidth]
      omega
    dsimp only [lMax]
    omega
  let D := max (max dB 1) ds
  have hcomp := hsf.comp
    (computableInO_prod_box (computableInO_prod_box hB (computableInO_const_box 1 0)) box_gates)
  have hbox : fastBox (max (max dB 1) 1) ≼ fastBox D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)
  have hlen : (fun x => x.gates.length + 1) ≼ fastLen := ⟨1, fun x => by
    dsimp only
    rw [← evalParams_M x]
    have := (fastLen_dom x).M_le
    omega⟩
  refine ⟨D, (hcomp.of_enc_eq fun x => congrArg encNat (by
    dsimp only [Function.comp_apply, evalParamsOf]
    rw [foldl_innerDim_eq, Nat.zero_add])).weaken
    (hbox.add (BigOLe.mul_pow_linearPolyBox hlen hlMax (by omega)))
    (hbox.add (BigOLe.pow_linearPolyBox hlMax (by omega)))⟩

theorem box_evalParamsOf :
    ∃ d,
      ComputableInOWithOutput evalParamsOf encSymAndThrInstance encEvalParams (fastBox d)
      (fastBox d) := by
  obtain ⟨dn, hn⟩ := box_natToUnary
  obtain ⟨dm, hm⟩ := box_scanMeta
  obtain ⟨dD, hD⟩ := box_innerDim
  let encP := encProd encUnary (encProd encScanMeta encNat)
  have hn₁ : ComputableInPolyTime (fun p : ℕ × (ScanMeta × ℕ) => (p.1 + 1) / 2) encP encUnary :=
    unary_div' (by polytime) (const 2)
  have hn₂ : ComputableInPolyTime (fun p : ℕ × (ScanMeta × ℕ) => p.1 / 2) encP encUnary :=
    unary_div' (by polytime) (const 2)
  have hN₁ : ComputableInPolyTime (fun p : ℕ × (ScanMeta × ℕ) => 2 ^ ((p.1 + 1) / 2))
      encP encNat := binary_pow' (const 2) hn₁
  have hN₂ : ComputableInPolyTime (fun p : ℕ × (ScanMeta × ℕ) => 2 ^ (p.1 / 2))
      encP encNat := binary_pow' (const 2) hn₂
  have hB : ComputableInPolyTime (fun p : ℕ × (ScanMeta × ℕ) => max 1 (p.2.1.M * p.2.1.K))
      encP encNat := binary_max' (const 1) (by polytime)
  have hbk : ComputableInPolyTime (fun p : ℕ × (ScanMeta × ℕ) =>
      (2 ^ ((p.1 + 1) / 2) + max 1 (p.2.1.M * p.2.1.K) - 1) / max 1 (p.2.1.M * p.2.1.K))
      encP encNat := binary_div' (binary_sub' (binary_add' hN₁ hB) (const 1)) hB
  have hmk : ComputableInPolyTime (fun p : ℕ × (ScanMeta × ℕ) =>
      (⟨p.1, (p.1 + 1) / 2, p.1 / 2, 2 ^ ((p.1 + 1) / 2), 2 ^ (p.1 / 2), p.2.1.M, p.2.1.K,
        p.2.1.W, max 1 (p.2.1.M * p.2.1.K), p.2.1.lTot, p.2.2,
        (2 ^ ((p.1 + 1) / 2) + max 1 (p.2.1.M * p.2.1.K) - 1) / max 1 (p.2.1.M * p.2.1.K)⟩ :
          EvalParams)) encP encEvalParams :=
    encEvalParams_mk_polyTime (by polytime) hn₁ hn₂ hN₁ hN₂ (by polytime) (by polytime)
      (by polytime) hB (by polytime) (by polytime) hbk
  obtain ⟨d, hd⟩ := box_poly (computableInO_prod_box hn (computableInO_prod_box hm hD)) hmk
    ⟨40, fun x => by
      dsimp only
      have hsc_le := encScanMeta_scanMeta_le_fastWidth x
      have hDs : (innerDim (evalParamsOf x).B x.gates).size ≤ fastWidth x := by
        have := Nat.size_le_size (fastLen_dom x).dIn_le
        dsimp only [evalParamsOf, fastWidth] at this ⊢
        omega
      have hx : x.n ≤ fastWidth x := by dsimp only [fastWidth]; omega
      enc_len [encUnary_apply, List.length_replicate, length_encNat_eq_size]⟩
  exact ⟨d, hd.of_enc_eq fun _ => congrArg encEvalParams rfl⟩

theorem box_evalRange {f : EvalParams → ℕ}
    (hf : ComputableInPolyTime f encEvalParams encNat)
    (hle : ∀ x, f (evalParamsOf x) ≤ fastLen x) :
    ∃ d, ComputableInOWithOutput (fun x => List.range (f (evalParamsOf x)))
      encSymAndThrInstance (encList encNat) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dn, hn⟩ := box_poly hP hf box_evalParams_sz
  exact box_listRange_le hn hle

theorem box_evalRangeMap {f : EvalParams → ℕ} {g : EvalParams × ℕ → ℕ}
    (hf : ComputableInPolyTime f encEvalParams encNat)
    (hg : ComputableInPolyTime g (encProd encEvalParams encNat) encNat)
    (hle : ∀ x, f (evalParamsOf x) ≤ fastLen x) :
    ∃ d, ComputableInOWithOutput (fun x => (List.range (f (evalParamsOf x))).map fun idx =>
        g (evalParamsOf x, idx))
      encSymAndThrInstance (encList encNat) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dr, hr⟩ := box_evalRange hf hle
  exact computableInO_streamMapWith_box hP hr hg box_evalParams_sz
    (range_len_bigO hle) ⟨1, encNat_mem_range_le hle⟩

theorem box_evalShiftBits (extra : ℕ) :
    ∃ d, ComputableInOWithOutput (fun x : SymAndThrInstance =>
        ((evalParamsOf x).W + ((evalParamsOf x).n + 1).size + 1 +
          (evalParamsOf x).lTot.size) + extra)
      encSymAndThrInstance encNat (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  exact box_poly hP (by polytime : ComputableInPolyTime
      (fun p : EvalParams => p.W + (p.n + 1).size + 1 + p.lTot.size + extra) encEvalParams encNat)
    box_evalParams_sz

theorem evalShiftBits_bigO (extra : ℕ) :
    (fun x : SymAndThrInstance =>
      ((evalParamsOf x).W + ((evalParamsOf x).n + 1).size + 1 +
        (evalParamsOf x).lTot.size) + extra) ≼ fastWidth := by
  refine ⟨extra + 4, fun x => ?_⟩
  dsimp only
  have hns : (x.n + 1).size ≤ x.n + 1 := Nat.size_le_self _
  have hLs := Nat.size_le_size (fastLen_dom x).lTot_le
  have hex : extra ≤ extra * (fastWidth x + 1) := Nat.le_mul_of_pos_right extra (Nat.succ_pos _)
  have h4 : (evalParamsOf x).W + (x.n + 1).size + 1 + (evalParamsOf x).lTot.size ≤
      4 * (fastWidth x + 1) := by dsimp only [fastWidth]; omega
  have hsp : (extra + 4) * (fastWidth x + 1) = extra * (fastWidth x + 1) + 4 * (fastWidth x + 1) :=
    by ring
  change (evalParamsOf x).W + (x.n + 1).size + 1 + (evalParamsOf x).lTot.size + extra ≤ _
  rw [hsp]
  omega

end Cslib.Circuits.Boolean.SymAnd.ThrEval
