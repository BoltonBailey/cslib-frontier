/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CompactMatrix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.CounterBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Expr
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.FairCoin.ReadInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.ReadSymbol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Probabilistic logarithmic space lies in catalytic logspace (`PL ⊆ CL`)

This module proves unconditionally on native `CslibFrontier` complexity classes that unbounded-error
probabilistic logarithmic space (`Cslib.Complexity.PL`, the all-branches-halting `MultiTapePTM`
model of #474 corresponding to `PL(poly)`, rather than Gill's unbounded-time almost-surely-halting
model; `PL = PL(poly)` is not formalized here) lies inside deterministic catalytic logarithmic space
(`Cslib.Complexity.CL`):

* `Cslib.Complexity.PL_subset_CL`: **`PL enc ⊆ CL enc`**,
* `Cslib.Complexity.BPL_subset_CL`: **`BPL enc ⊆ CL enc`**,
* `Cslib.Complexity.RL_subset_CL`: **`RL enc ⊆ CL enc`**,
* `Cslib.Complexity.CeqL_subset_CL`: **`CeqL enc ⊆ CL enc`**,
* `Cslib.Complexity.coCeqL_subset_CL`: **`coCeqL enc ⊆ CL enc`**,
* `Cslib.Complexity.NL_subset_CL`: **`NL enc ⊆ CL enc`**,
* `Cslib.Complexity.coNL_subset_CL`: **`coNL enc ⊆ CL enc`**.

## Proof architecture

Given a language `A ∈ PL enc`, `exists_polyClock_of_mem_PL` yields a fair-coin logspace machine
`M : MultiTapePTM k Bool State`, space constant `c`, and polynomial clock exponent `d` deciding `A`
by strict majority at `T = polyClock d |enc a|`. Let `L = 2 ^ Nat.clog 2 (T + 1)` (so `L ≥ 4` and
`L - 1 ≥ T`). On the compact configuration box of size `N = vertexBound (radix D |enc a|)`, form
the `(N + 1) × (N + 1)` augmented `{0, 1, 2}`-entry block matrix
`A_aug = [[C, e_acc], [0, 0]]`, where `C` is the ambient fair-coin count matrix
(`coinCountWithSymbol`) and `e_acc` is the accepting-halt indicator (`bad`).

1. **Exact block-matrix power**: `(A_aug ^ L)[startID, N] = (C ^ (L - 1) *ᵥ e_acc) startID =
   M.acceptCoins (enc a) (L - 1)` (derived via `compactCoinMatrix_pow_accept`).
2. **Strict-majority threshold**: since `M` halts within `T ≤ L - 1` steps,
   `a ∈ A ↔ 2 ^ (L - 2) < (A_aug ^ L)[startID, N]`, i.e., `plMatPowInstance M c d (enc a) ∈
   MatPowThreshold`.
3. **Logspace reduction**: a 51-instruction, 5-register `CounterProgram` (`plWriter`) computes
   `plMatPowInstance M c d` in logarithmic space from the framed input, yielding
   `LogSpaceReducible enc encMatPowThreshold A MatPowThreshold`.
4. **Closure of `CL`**: composing with `LogSpaceReducible.mem_CL` and
   `MatPowThreshold_mem_CL` gives `PL enc ⊆ CL enc`, from which `BPL`, `RL`, `CeqL`,
   `coCeqL`, `NL`, and `coNL ⊆ CL` follow immediately (with `NL ⊆ C=L ⊆ CL`).

This formalizes the inclusion `PL(poly) ⊆ CL` originally implied by Buhrman, Cleve, Koucký, Loff,
and Speelman's `TC¹ ⊆ CL` [BuhrmanCleveKouckyLoffSpeelman2014] via iterated integer matrix powering.

## Main results

* `Cslib.Complexity.logSpaceReducible_matPowThreshold_of_mem_PL`: every `PL` language logspace
  reduces to `MatPowThreshold`.
* `Cslib.Complexity.PL_subset_CL`: **`PL enc ⊆ CL enc`**.
* `Cslib.Complexity.BPL_subset_CL`: **`BPL enc ⊆ CL enc`**.
* `Cslib.Complexity.RL_subset_CL`: **`RL enc ⊆ CL enc`**.
* `Cslib.Complexity.CeqL_subset_CL`: **`CeqL enc ⊆ CL enc`**.
* `Cslib.Complexity.coCeqL_subset_CL`: **`coCeqL enc ⊆ CL enc`**.
* `Cslib.Complexity.NL_subset_CL`: **`NL enc ⊆ CL enc`**.
* `Cslib.Complexity.coNL_subset_CL`: **`coNL enc ⊆ CL enc`**.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
* [E. Allender, M. Ogihara, *Relationships among PL, #L, and the determinant*, RAIRO Theoretical
  Informatics and Applications 30(1):1–21, 1996][AllenderOgihara1996]
* [J. Gill, *Computational complexity of probabilistic Turing machines*, SIAM J. Comput.
  6(4):675–695, 1977][Gill1977]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
  _root_.Turing.MultiTapePTM.ConfigurationGraph Matrix

/-! ### Block-matrix powering for the augmented coin-count matrix -/

/-- Block-augmented `(N + 1) × (N + 1)` matrix `[[C, e], [0, 0]]` over `ℕ`. -/
private def augMat {N : ℕ} (C : Matrix (Fin N) (Fin N) ℕ) (e : Fin N → ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℕ :=
  Matrix.of fun u v =>
    if hv : v.val < N then
      if hu : u.val < N then C ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
    else
      if hu : u.val < N then e ⟨u.val, hu⟩ else 0

private theorem augMat_last {N : ℕ} (C : Matrix (Fin N) (Fin N) ℕ) (e : Fin N → ℕ)
    (v : Fin (N + 1)) : augMat C e (Fin.last N) v = 0 := by
  simp [augMat]

/-! ### Augmented compact fair-coin matrix instance for a `PL` machine -/

section PLInstance

variable {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State)

/-- Power-of-two step count `2 ^ Nat.clog 2 (polyClock d n + 1) ≥ polyClock d n + 1`. -/
private def plSteps (d n : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (polyClock d n + 1)

private theorem polyClock_ge_two (d n : ℕ) : 2 ≤ polyClock d n := by
  have h1 : 1 ≤ (2 * (n + 1)) ^ d := Nat.one_le_pow d _ (by omega)
  change 2 ≤ 2 * (2 * (n + 1)) ^ d
  omega

private theorem plSteps_ge_four (d n : ℕ) : 4 ≤ plSteps d n := by
  have hge : 3 ≤ polyClock d n + 1 := by have := polyClock_ge_two d n; omega
  have hclog : 2 ≤ Nat.clog 2 (polyClock d n + 1) := by
    have hlt : 2 ^ 1 < polyClock d n + 1 := by omega
    have h1 : 1 < Nat.clog 2 (polyClock d n + 1) :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mpr hlt
    omega
  exact (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) hclog)

private theorem polyClock_le_plSteps_pred (d n : ℕ) : polyClock d n ≤ plSteps d n - 1 := by
  have hle : polyClock d n + 1 ≤ plSteps d n := Nat.le_pow_clog (by decide) (polyClock d n + 1)
  omega

private theorem clog_plSteps (d n : ℕ) :
    2 ^ Nat.clog 2 (plSteps d n) = plSteps d n := by
  dsimp only [plSteps]
  rw [Nat.clog_pow _ _ (by decide)]

/-- Entry `(u, v)` of the `(vertexBound + 1) × (vertexBound + 1)` augmented fair-coin matrix:
`coinCountWithSymbol` on base pairs `(u, v)`, and the accepting-halt indicator `bad u` into the
sink column `v = vertexBound`. -/
private noncomputable def sinkCoinCount (D : ℕ) (w : List Bool) (u v : ℕ) : ℕ :=
  if v < vertexBound (k := k) (radix D w.length) then
    coinCountWithSymbol M (radix D w.length) w.length u v
      w[queryIndex (k := k) (radix D w.length) u]?
  else
    (bad (k := k) (State := State) (radix D w.length) w.length u).toNat

private theorem sinkCoinCount_le_two (D : ℕ) (w : List Bool) (u v : ℕ) :
    sinkCoinCount M D w u v ≤ 2 := by
  unfold sinkCoinCount
  split_ifs
  · exact coinCountWithSymbol_le_two ..
  · cases bad (k := k) (State := State) (radix D w.length) w.length u <;> decide

private theorem bad_eq_false_of_ge (B n u : ℕ) (hu : vertexBound (k := k) B ≤ u) :
    bad (k := k) (State := State) B n u = false := by
  cases hb : bad (k := k) (State := State) B n u with
  | false => rfl
  | true =>
    have hv : valid (k := k) (State := State) B n u = true := by
      simp only [bad, Bool.and_eq_true] at hb; exact hb.1.1
    exact absurd (lt_vertexBound_of_valid hv) (not_lt_of_ge hu)

/-- The `MatPowThresholdInstance` encoding the augmented fair-coin configuration matrix of `M`
with space constant `c` and polynomial clock exponent `d` on input `w`. -/
private noncomputable def plMatPowInstance (c d : ℕ) (w : List Bool) : MatPowThresholdInstance where
  n := vertexBound (k := k) (radix (radixExponent State c) w.length) + 1
  entry u v := ⟨sinkCoinCount M (radixExponent State c) w u.val v.val,
    Nat.lt_succ_of_le (sinkCoinCount_le_two M _ w u.val v.val)⟩
  s := ⟨startID M.toNTM (radix (radixExponent State c) w.length),
    (startID_lt (card_succ_lt_radix c w.length)).trans (Nat.lt_succ_self _)⟩
  t := ⟨vertexBound (k := k) (radix (radixExponent State c) w.length), Nat.lt_succ_self _⟩
  steps := plSteps d w.length
  stepsPos := Nat.two_pow_pos _
  thr := plSteps d w.length - 2

/-- Ambient natural-number coin-count matrix `C` satisfies `(C ^ t *ᵥ e) start = M.acceptCoins w t`,
derived directly from `compactCoinMatrix_pow_accept` over `ℚ`. -/
private theorem natCoinMatrix_pow_mulVec_accept (c : ℕ) {w : List Bool}
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (t : ℕ) :
    let B := radix (radixExponent State c) w.length
    let N := vertexBound (k := k) B
    let C : Matrix (Fin N) (Fin N) ℕ := Matrix.of fun u v =>
      coinCountWithSymbol M B w.length u.val v.val w[queryIndex (k := k) B u.val]?
    let e : Fin N → ℕ := fun u => (bad (k := k) (State := State) B w.length u.val).toNat
    (C ^ t *ᵥ e) (compactStart M c hs) = M.acceptCoins w t := by
  intro B N C e
  have hrat := compactCoinMatrix_pow_accept (machine := M) (R := ℚ) c hs t
  have hC : compactCoinMatrix M ℚ B w = (2 : ℚ)⁻¹ • C.map (Nat.cast : ℕ → ℚ) := by
    ext u v
    simp [compactCoinMatrix, C, div_eq_inv_mul]
  have he : compactAcceptVec (k := k) (State := State) ℚ B w.length =
      fun u => (e u : ℚ) := by
    funext u
    simp only [compactAcceptVec, e]
    cases bad (k := k) (State := State) B w.length u.val <;> simp
  have hmap_pow : (C.map (Nat.cast : ℕ → ℚ)) ^ t = (C ^ t).map (Nat.cast : ℕ → ℚ) :=
    (Matrix.map_pow (f := Nat.castRingHom ℚ) C t).symm
  dsimp only at hrat
  rw [hC, he, smul_pow, Matrix.smul_mulVec, Pi.smul_apply, hmap_pow] at hrat
  have hmv : ((C ^ t).map (Nat.cast : ℕ → ℚ) *ᵥ (fun u => (e u : ℚ))) (compactStart M c hs) =
      (((C ^ t *ᵥ e) (compactStart M c hs) : ℕ) : ℚ) := by
    simp [Matrix.mulVec, dotProduct, Nat.cast_sum]
  rw [hmv, smul_eq_mul, inv_pow, ← div_eq_inv_mul] at hrat
  have h2ne : ((2 : ℚ) ^ t) ≠ 0 := by positivity
  have hq : (((C ^ t *ᵥ e) (compactStart M c hs) : ℕ) : ℚ) = (M.acceptCoins w t : ℚ) := by
    have := congrArg (· * (2 : ℚ) ^ t) hrat
    rwa [div_mul_cancel₀ _ h2ne, div_mul_cancel₀ _ h2ne] at this
  exact Nat.cast_injective hq

/-- **Semantic equivalence**: `plMatPowInstance M c d w ∈ MatPowThreshold` iff `M` accepts `w` by
strict majority at the polynomial clock `polyClock d w.length`. -/
private theorem plMatPowInstance_mem_iff (c d : ℕ) {w : List Bool}
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (ht : M.toNTM.RunsInTime w (polyClock d w.length)) :
    plMatPowInstance M c d w ∈ MatPowThreshold ↔
      2 ^ polyClock d w.length < 2 * M.acceptCoins w (polyClock d w.length) := by
  let D := radixExponent State c
  let B := radix D w.length
  let N := vertexBound (k := k) B
  let L := plSteps d w.length
  let C : Matrix (Fin N) (Fin N) ℕ := Matrix.of fun u v =>
    coinCountWithSymbol M B w.length u.val v.val w[queryIndex (k := k) B u.val]?
  let e : Fin N → ℕ := fun u => (bad (k := k) (State := State) B w.length u.val).toNat
  have hmat_eq :
      ((plMatPowInstance M c d w).toMatrix ℕ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℕ) =
        augMat C e := by
    refine Matrix.ext fun (u v : Fin (N + 1)) => ?_
    change sinkCoinCount M D w u.val v.val =
      if hv : v.val < N then
        if hu : u.val < N then C ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
      else
        if hu : u.val < N then e ⟨u.val, hu⟩ else 0
    by_cases hv : v.val < N
    · by_cases hu : u.val < N
      · simp [sinkCoinCount, hv, hu, C, N, B, D]
      · simp only [sinkCoinCount, hv, hu, ↓reduceIte, ↓reduceDIte, N, B, D]
        exact coinCountWithSymbol_eq_zero_of_source_ge M (not_lt.mp hu) _
    · by_cases hu : u.val < N
      · simp [sinkCoinCount, hv, hu, e, N, B, D]
      · simp only [sinkCoinCount, hv, hu, ↓reduceIte, ↓reduceDIte, N, B, D]
        rw [bad_eq_false_of_ge (k := k) (State := State) B w.length u.val (not_lt.mp hu)]
        rfl
  have hL4 : 4 ≤ L := plSteps_ge_four d w.length
  have hLclog : 2 ^ Nat.clog 2 L = L := clog_plSteps d w.length
  have hpow_entry : ((plMatPowInstance M c d w).toMatrix ℕ ^ (2 ^ Nat.clog 2 L))
      (plMatPowInstance M c d w).s (plMatPowInstance M c d w).t = M.acceptCoins w (L - 1) := by
    rw [hLclog]
    have h1 : ((plMatPowInstance M c d w).toMatrix ℕ ^ L)
        (plMatPowInstance M c d w).s (plMatPowInstance M c d w).t =
        (augMat C e ^ L) (compactStart M c hs).castSucc (Fin.last N) :=
      congrFun (congrFun (congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℕ => X ^ L)
        hmat_eq) (compactStart M c hs).castSucc) (Fin.last N)
    have hblk := (blockMatrix_pow_spec (augMat C e) (augMat_last C e) L (by omega)).2.1
      (compactStart M c hs)
    have hCeq : (Matrix.of fun u v : Fin N => augMat C e u.castSucc v.castSucc) = C := by
      ext u v
      simp [augMat]
    have heeq : (fun u : Fin N => augMat C e u.castSucc (Fin.last N)) = e := by
      funext u
      simp [augMat]
    rw [hCeq, heeq] at hblk
    rw [h1, hblk]
    exact natCoinMatrix_pow_mulVec_accept M c hs (L - 1)
  have hT_le : polyClock d w.length ≤ L - 1 := polyClock_le_plSteps_pred d w.length
  have htL : M.toNTM.RunsInTime w (L - 1) := ht.mono hT_le
  have hscale : 2 ^ (L - 1) < 2 * M.acceptCoins w (L - 1) ↔
      2 ^ polyClock d w.length < 2 * M.acceptCoins w (polyClock d w.length) := by
    have hmul := M.acceptCoins_mul_two_pow ht htL
    have hpos1 : 0 < 2 ^ polyClock d w.length := Nat.two_pow_pos _
    have hpos2 : 0 < 2 ^ (L - 1) := Nat.two_pow_pos _
    constructor <;> intro h <;> nlinarith
  have hhalf : 2 ^ (L - 2) < M.acceptCoins w (L - 1) ↔
      2 ^ (L - 1) < 2 * M.acceptCoins w (L - 1) := by
    have hpow : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
      rw [show L - 1 = (L - 2) + 1 by omega, pow_succ']
    omega
  rw [mem_MatPowThreshold]
  change 2 ^ (L - 2) < ((plMatPowInstance M c d w).toMatrix ℕ ^ (2 ^ Nat.clog 2 L))
      (plMatPowInstance M c d w).s (plMatPowInstance M c d w).t ↔ _
  rw [hpow_entry, hhalf, hscale]

/-! ### Logspace counter-program writer for `plMatPowInstance` -/

section PLWriter

open CounterProgram Instr Expr
open Cslib.ForMathlib.List (twoBitTable twoBitTable_eq_flatMap)

private def polyClockExpr (d : ℕ) (n : Expr) : Expr :=
  mul (const 2) (pow (mul (const 2) (add n (const 1))) d)

private theorem eval_polyClockExpr (d : ℕ) (n : Expr) (regs : List ℕ) :
    (polyClockExpr d n).eval regs = polyClock d (n.eval regs) := by
  simp [polyClockExpr, polyClock]

private noncomputable abbrev plNumVerticesExpr (k D : ℕ) : Expr :=
  add (vertexBoundExpr k (radixExpr D (reg 0))) (const 1)

/-- 51-instruction, 5-register `CounterProgram` computing
`encMatPowThreshold (plMatPowInstance M c d w)` from `frame w` in deterministic logarithmic
space.

Register map:
* `reg 0`: input length `w.length`,
* `reg 1`: unary-header counter / outer row index `u`,
* `reg 2`: inner column index `v`,
* `reg 3`: queried input symbol code / entry count scratch (`≤ 2`),
* `reg 4`: power-of-two step count `plSteps d w.length`. -/
private noncomputable def plWriter (D d : ℕ) : CounterProgram where
  registers := 5
  code := List.flatten [
    -- 0..1: count input length into reg 0
    [read (mul (const 2) (reg 0)) 1 2 2,
     assign 0 (add (reg 0) (const 1)) 0],
    -- 2..4: compute reg 4 := 2 ^ Nat.clog 2 (polyClock d (reg 0) + 1)
    [assign 4 (const 1) 3,
     lt (reg 4) (add (polyClockExpr d (reg 0)) (const 1)) 4 5,
     assign 4 (mul (const 2) (reg 4)) 3],
    -- 5..9: unary 1^(VB + 1) 0
    forCode 5 1 (plNumVerticesExpr k D) 8 9, [emit true 7, emit false 10],
    -- 10..14: unary 1^startID 0
    forCode 10 1 (startIDExpr M.toNTM (radixExpr D (reg 0))) 13 14, [emit true 12, emit false 15],
    -- 15..19: unary 1^VB 0
    forCode 15 1 (vertexBoundExpr k (radixExpr D (reg 0))) 18 19, [emit true 17, emit false 20],
    -- 20..24: unary 1^steps 0
    forCode 20 1 (reg 4) 23 24, [emit true 22, emit false 25],
    -- 25..29: unary 1^(steps - 2) 0
    forCode 25 1 (sub (reg 4) (const 2)) 28 29, [emit true 27, emit false 30],
    -- 30..35: nested row/col loops over 0 .. VB
    forCode 30 1 (plNumVerticesExpr k D) 33 50,
    forCode 33 2 (plNumVerticesExpr k D) 36 32,
    -- 36..43: compute sinkCoinCount into reg 3
    [lt (reg 2) (vertexBoundExpr k (radixExpr D (reg 0))) 37 43],
    readSymbolCode 37 3 42 (reg 0) (queryIndexExpr k (radixExpr D (reg 0)) (reg 1)),
    [assign 3 (coinCountExpr M (radixExpr D (reg 0)) (reg 0) (reg 1) (reg 2) (reg 3)) 44,
     assign 3 (badExpr k State (radixExpr D (reg 0)) (reg 0) (reg 1)) 44,
     -- 44..49: emit two threshold bits [decide (0 < reg 3), decide (1 < reg 3)]
     lt (const 0) (reg 3) 45 46,
     emit true 47,
     emit false 47,
     lt (const 1) (reg 3) 48 49,
     emit true 35,
     emit false 35,
     -- 50: halt
     halt []]]

private theorem bounded_regs5 {B a b c e f : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B)
    (he : e ≤ B) (hf : f ≤ B) : ∀ r ∈ [a, b, c, e, f], r ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem reachesOut_plSteps {D d B : ℕ} (w : List Bool)
    (hL : w.length ≤ B) (hP : plSteps d w.length ≤ B) :
    ∀ (rem j : ℕ), j + rem = Nat.clog 2 (polyClock d w.length + 1) →
      (plWriter M D d).ReachesOut (delimit w) ((plWriter M D d).Active B)
        ⟨3, [w.length, 0, 0, 0, 2 ^ j]⟩ ⟨5, [w.length, 0, 0, 0, plSteps d w.length]⟩ [] := by
  intro rem
  induction rem with
  | zero =>
    intro j hj
    obtain rfl : j = Nat.clog 2 (polyClock d w.length + 1) := by omega
    have hge : polyClock d w.length + 1 ≤ plSteps d w.length :=
      Nat.le_pow_clog (by decide) (polyClock d w.length + 1)
    have hB : ∀ r ∈ [w.length, 0, 0, 0, plSteps d w.length], r ≤ B :=
      bounded_regs5 hL (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hP
    have hnotlt : ¬ (2 ^ Nat.clog 2 (polyClock d w.length + 1) < polyClock d w.length + 1) := by
      dsimp only [plSteps] at hge; omega
    refine ReachesOut.lt (show (plWriter M D d).instr 3 = _ from rfl) hB ?_
    simp only [eval_reg, eval_add, eval_polyClockExpr, eval_const, List.getD_cons_zero,
      List.getD_cons_succ, hnotlt, ↓reduceIte]
    exact ReachesOut.refl _
  | succ rem ih =>
    intro j hj
    have hlt : 2 ^ j < polyClock d w.length + 1 := by
      by_contra hge
      have := (Nat.clog_le_iff_le_pow (by decide)).mpr
        (show polyClock d w.length + 1 ≤ 2 ^ j by omega)
      omega
    have hjB : 2 ^ j ≤ B :=
      (Nat.pow_le_pow_right (by decide)
        (by omega : j ≤ Nat.clog 2 (polyClock d w.length + 1))).trans hP
    have hB : ∀ r ∈ [w.length, 0, 0, 0, 2 ^ j], r ≤ B :=
      bounded_regs5 hL (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hjB
    refine ReachesOut.lt (show (plWriter M D d).instr 3 = _ from rfl) hB ?_
    simp only [eval_reg, eval_add, eval_polyClockExpr, eval_const, List.getD_cons_zero,
      List.getD_cons_succ, hlt, ↓reduceIte]
    refine ReachesOut.assign (show (plWriter M D d).instr 4 = _ from rfl) hB ?_
    have hmul : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
    simpa only [eval_mul, eval_const, eval_reg, List.getD_cons_zero, List.getD_cons_succ, hmul,
      List.set_cons_succ, List.set_cons_zero] using ih (j + 1) (by omega)

private theorem reachesOut_plOnes {D d B b body exit Nval : ℕ} {bound : Expr} (w : List Bool)
    (hcode : (plWriter M D d).CodeAt b (forCode b 1 bound body exit))
    (hbody : (plWriter M D d).instr body = emit true (b + 2))
    (hbound : ∀ i, bound.eval [w.length, i, 0, 0, plSteps d w.length] = Nval)
    (hN : Nval ≤ B) (hL : w.length ≤ B) (hP : plSteps d w.length ≤ B)
    {i₀ : ℕ} (hi₀ : i₀ ≤ B) :
    (plWriter M D d).ReachesOut (delimit w) ((plWriter M D d).Active B)
      ⟨b, [w.length, i₀, 0, 0, plSteps d w.length]⟩
      ⟨exit, [w.length, Nval, 0, 0, plSteps d w.length]⟩ (List.replicate Nval true) := by
  obtain ⟨regs', hreach, hinv⟩ := reachesOut_forCode (w := delimit w) (o := fun _ => [true])
    (N := Nval) hcode
    (fun j regs => regs = [w.length, j, 0, 0, plSteps d w.length] ∧ j ≤ Nval) hN
    (by
      rintro j regs ⟨rfl, hj⟩
      exact ⟨rfl, hbound j, by simp,
        bounded_regs5 hL (by omega) (Nat.zero_le _) (Nat.zero_le _) hP⟩)
    (by
      rintro j hj regs ⟨rfl, -⟩
      have hB : ∀ r ∈ [w.length, j, 0, 0, plSteps d w.length], r ≤ B :=
        bounded_regs5 hL (by omega) (Nat.zero_le _) (Nat.zero_le _) hP
      exact ⟨[w.length, j, 0, 0, plSteps d w.length],
        ReachesOut.emit hbody hB (ReachesOut.refl _), rfl, hB, by simp, by omega⟩)
    [w.length, i₀, 0, 0, plSteps d w.length]
    (bounded_regs5 hL hi₀ (Nat.zero_le _) (Nat.zero_le _) hP)
    (by simp)
  obtain ⟨rfl, -⟩ := hinv
  rwa [List.flatMap_def, List.map_const', List.length_range,
    List.flatten_replicate_singleton] at hreach

private theorem reachesOut_plEntry {D d B : ℕ} (w : List Bool)
    (hL : w.length ≤ B) (hN : vertexBound (k := k) (radix D w.length) + 1 ≤ B)
    (h2 : 2 ≤ B) (hP : plSteps d w.length ≤ B) {u v y : ℕ}
    (hu : u ≤ vertexBound (k := k) (radix D w.length) + 1)
    (hv : v < vertexBound (k := k) (radix D w.length) + 1) (hy : y ≤ 2) :
    ∃ y' ≤ 2, (plWriter M D d).ReachesOut (delimit w) ((plWriter M D d).Active B)
      ⟨36, [w.length, u, v, y, plSteps d w.length]⟩
      ⟨35, [w.length, u, v, y', plSteps d w.length]⟩
      [decide (0 < sinkCoinCount M D w u v), decide (1 < sinkCoinCount M D w u v)] := by
  let P := plWriter M D d
  let c := sinkCoinCount M D w u v
  have hc2 : c ≤ 2 := sinkCoinCount_le_two M D w u v
  have hB : ∀ {y'}, y' ≤ 2 → ∀ r ∈ [w.length, u, v, y', plSteps d w.length], r ≤ B := fun hy' =>
    bounded_regs5 hL (by omega) (by omega) (by omega) hP
  have h44 : P.ReachesOut (delimit w) (P.Active B)
      ⟨44, [w.length, u, v, c, plSteps d w.length]⟩
      ⟨35, [w.length, u, v, c, plSteps d w.length]⟩
      [decide (0 < c), decide (1 < c)] := by
    have hbit (lbl tLbl fLbl next thr : ℕ)
        (hlt : P.instr lbl = lt (const thr) (reg 3) tLbl fLbl)
        (hT : P.instr tLbl = emit true next) (hF : P.instr fLbl = emit false next) :
        P.ReachesOut (delimit w) (P.Active B)
          ⟨lbl, [w.length, u, v, c, plSteps d w.length]⟩
          ⟨next, [w.length, u, v, c, plSteps d w.length]⟩ [decide (thr < c)] := by
      refine ReachesOut.lt hlt (hB hc2) ?_
      simp only [eval_const, eval_reg, List.getD_cons_zero, List.getD_cons_succ]
      by_cases h : thr < c
      · simpa [h] using ReachesOut.emit hT (hB hc2) (ReachesOut.refl _)
      · simpa [h] using ReachesOut.emit hF (hB hc2) (ReachesOut.refl _)
    exact ((hbit 44 45 46 47 0 rfl rfl rfl).trans
      (hbit 47 48 49 35 1 rfl rfl rfl)).of_eq (by simp)
  refine ⟨c, hc2, ?_⟩
  refine ReachesOut.lt (show P.instr 36 = _ from rfl) (hB hy) ?_
  simp only [eval_reg, eval_vertexBoundExpr, eval_radixExpr, List.getD_cons_zero,
    List.getD_cons_succ]
  by_cases hvb : v < vertexBound (k := k) (radix D w.length)
  · simp only [hvb, ↓reduceIte]
    have hcode : P.CodeAt 37
        (readSymbolCode 37 3 42 (reg 0) (queryIndexExpr k (radixExpr D (reg 0)) (reg 1))) :=
      codeAt_of_prefix ⟨_, rfl⟩
    let sym := symbolCode w[queryIndex (k := k) (radix D w.length) u]?
    have hsym2 : sym ≤ 2 := Nat.le_of_lt_succ (symbolCode_lt _)
    have hread : P.ReachesOut (delimit w) (P.Active B)
        ⟨37, [w.length, u, v, y, plSteps d w.length]⟩
        ⟨42, [w.length, u, v, sym, plSteps d w.length]⟩ [] := by
      simpa [sym] using reachesOut_readSymbolCode (w := w) hcode (by simp) (hB hy)
    have hassign : P.ReachesOut (delimit w) (P.Active B)
        ⟨42, [w.length, u, v, sym, plSteps d w.length]⟩
        ⟨44, [w.length, u, v, c, plSteps d w.length]⟩ [] := by
      refine ReachesOut.assign (show P.instr 42 = _ from rfl) (hB hsym2) ?_
      have hev := eval_coinCountExpr M (B := radixExpr D (reg 0)) (n := reg 0) (u := reg 1)
        (v := reg 2) (sym := reg 3) (regs := [w.length, u, v, sym, plSteps d w.length]) rfl
      have hceq : coinCountWithSymbol M (radix D w.length) w.length u v
          w[queryIndex (k := k) (radix D w.length) u]? = c := by simp [c, sinkCoinCount, hvb]
      simpa only [hev, eval_radixExpr, eval_reg, List.getD_cons_zero, List.getD_cons_succ, hceq,
        List.set_cons_succ, List.set_cons_zero] using ReachesOut.refl _
    exact ((hread.trans hassign).trans h44).of_eq (by simp [c])
  · simp only [hvb, ↓reduceIte]
    have hassign : P.ReachesOut (delimit w) (P.Active B)
        ⟨43, [w.length, u, v, y, plSteps d w.length]⟩
        ⟨44, [w.length, u, v, c, plSteps d w.length]⟩ [] := by
      refine ReachesOut.assign (show P.instr 43 = _ from rfl) (hB hy) ?_
      have hceq : (bad (k := k) (State := State) (radix D w.length) w.length u).toNat = c := by
        simp [c, sinkCoinCount, hvb]
      simpa only [eval_badExpr, eval_radixExpr, eval_reg, List.getD_cons_zero, List.getD_cons_succ,
        hceq, List.set_cons_succ, List.set_cons_zero] using ReachesOut.refl _
    exact (hassign.trans h44).of_eq (by simp [c])

private theorem reachesOut_plRow {D d B : ℕ} (w : List Bool)
    (hL : w.length ≤ B) (hN : vertexBound (k := k) (radix D w.length) + 1 ≤ B)
    (h2 : 2 ≤ B) (hP : plSteps d w.length ≤ B) {u x y : ℕ}
    (hu : u < vertexBound (k := k) (radix D w.length) + 1)
    (hx : x ≤ vertexBound (k := k) (radix D w.length) + 1) (hy : y ≤ 2) :
    ∃ y' ≤ 2, (plWriter M D d).ReachesOut (delimit w) ((plWriter M D d).Active B)
      ⟨33, [w.length, u, x, y, plSteps d w.length]⟩
      ⟨32, [w.length, u, vertexBound (k := k) (radix D w.length) + 1, y', plSteps d w.length]⟩
      ((List.range (vertexBound (k := k) (radix D w.length) + 1)).flatMap fun v =>
        [decide (0 < sinkCoinCount M D w u v), decide (1 < sinkCoinCount M D w u v)]) := by
  have hcode : (plWriter M D d).CodeAt 33 (forCode 33 2 (plNumVerticesExpr k D) 36 32) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨regs', hreach, y', rfl, -, hy'⟩ := reachesOut_forCode (w := delimit w)
    (o := fun v => [decide (0 < sinkCoinCount M D w u v), decide (1 < sinkCoinCount M D w u v)])
    (N := vertexBound (k := k) (radix D w.length) + 1) hcode
    (fun v regs => ∃ y, regs = [w.length, u, v, y, plSteps d w.length] ∧
      v ≤ vertexBound (k := k) (radix D w.length) + 1 ∧ y ≤ 2) hN
    (by
      rintro v regs ⟨y, rfl, hv, hy⟩
      exact ⟨rfl, by simp, by simp, bounded_regs5 hL (by omega) (by omega) (by omega) hP⟩)
    (by
      rintro v hv regs ⟨y, rfl, -, hy⟩
      obtain ⟨y', hy', hr⟩ := reachesOut_plEntry M w hL hN h2 hP hu.le hv hy
      exact ⟨_, hr, rfl, bounded_regs5 hL (by omega) (by omega) (by omega) hP,
        y', by simp, by omega, hy'⟩)
    [w.length, u, x, y, plSteps d w.length]
    (bounded_regs5 hL (by omega) (by omega) (by omega) hP)
    ⟨y, by simp, by omega, hy⟩
  exact ⟨y', hy', hreach⟩

private theorem reachesOut_plMatrix {D d B : ℕ} (w : List Bool)
    (hL : w.length ≤ B) (hN : vertexBound (k := k) (radix D w.length) + 1 ≤ B)
    (h2 : 2 ≤ B) (hP : plSteps d w.length ≤ B) {i₀ : ℕ} (hi₀ : i₀ ≤ B) :
    ∃ regs, (plWriter M D d).ReachesOut (delimit w) ((plWriter M D d).Active B)
      ⟨30, [w.length, i₀, 0, 0, plSteps d w.length]⟩ ⟨50, regs⟩
      (twoBitTable (vertexBound (k := k) (radix D w.length) + 1) (sinkCoinCount M D w)) ∧
      ∀ r ∈ regs, r ≤ B := by
  have hcode : (plWriter M D d).CodeAt 30 (forCode 30 1 (plNumVerticesExpr k D) 33 50) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨regs', hreach, x, y, rfl, -, hx, hy⟩ := reachesOut_forCode (w := delimit w)
    (o := fun u => (List.range (vertexBound (k := k) (radix D w.length) + 1)).flatMap fun v =>
      [decide (0 < sinkCoinCount M D w u v), decide (1 < sinkCoinCount M D w u v)])
    (N := vertexBound (k := k) (radix D w.length) + 1) hcode
    (fun u regs => ∃ x y, regs = [w.length, u, x, y, plSteps d w.length] ∧
      u ≤ vertexBound (k := k) (radix D w.length) + 1 ∧
      x ≤ vertexBound (k := k) (radix D w.length) + 1 ∧ y ≤ 2) hN
    (by
      rintro u regs ⟨x, y, rfl, hu, hx, hy⟩
      exact ⟨rfl, by simp, by simp, bounded_regs5 hL (by omega) (by omega) (by omega) hP⟩)
    (by
      rintro u hu regs ⟨x, y, rfl, -, hx, hy⟩
      obtain ⟨y', hy', hr⟩ := reachesOut_plRow M w hL hN h2 hP hu hx hy
      exact ⟨_, hr, rfl, bounded_regs5 hL (by omega) (by omega) (by omega) hP,
        _, y', by simp, by omega, le_rfl, hy'⟩)
    [w.length, i₀, 0, 0, plSteps d w.length]
    (bounded_regs5 hL hi₀ (Nat.zero_le _) (Nat.zero_le _) hP)
    ⟨0, 0, by simp, by omega, by omega, by omega⟩
  exact ⟨_, hreach.of_eq (twoBitTable_eq_flatMap _ _).symm,
    bounded_regs5 hL (by omega) (by omega) (by omega) hP⟩

private theorem plSteps_le_bound (E d : ℕ) (w : List Bool) :
    plSteps d w.length ≤ ((delimit w).length + 1) ^ (E + d + 3) := by
  have hframe : (delimit w).length + 1 = 2 * (w.length + 1) := by enc_len
  have hclog_lt : plSteps d w.length < 2 * (polyClock d w.length + 1) :=
    Nat.pow_clog_lt_mul Nat.one_lt_two (Nat.succ_ne_zero _)
  set F := 2 * (w.length + 1)
  have hF2 : 2 ≤ F := by omega
  have hFd : 1 ≤ F ^ d := Nat.one_le_pow _ _ (by omega)
  have hF3 : 8 ≤ F ^ 3 :=
    (show 8 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_left hF2 3)
  have hpoly_eq : polyClock d w.length = 2 * F ^ d := rfl
  have hle1 : 2 * (2 * F ^ d + 1) ≤ F ^ (d + 3) := by
    rw [pow_add]
    nlinarith
  have hle2 : F ^ (d + 3) ≤ F ^ (E + d + 3) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [hframe]
  omega

/-- Computing `plMatPowInstance M c d` from the framed word lies in deterministic logarithmic
space. -/
private theorem computableInLogSpace_plMatPowInstance (c d : ℕ) :
    ComputableInLogSpace (plMatPowInstance M c d) (encDelimited encBits) encMatPowThreshold := by
  set D := radixExponent State c
  refine (plWriter M D d).computableInLogSpace_of_reachesOut
    (D * Fintype.card (Register k) + d + 3) fun w => ?_
  simp only [encDelimited_apply, encBits_apply]
  set VB := vertexBound (k := k) (radix D w.length)
  set S := startID M.toNTM (radix D w.length)
  set L := plSteps d w.length
  set E := D * Fintype.card (Register k)
  set B := ((delimit w).length + 1) ^ (E + d + 3)
  have hS : S < VB := startID_lt (card_succ_lt_radix c w.length)
  obtain ⟨hN0, hL0, h20⟩ := configurationCounter_bounds (k := k) D w
  have hF_ge2 : 2 ≤ (delimit w).length + 1 := by enc_len
  have hB_mono : ((delimit w).length + 1) ^ (E + 1) ≤ B :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hN : VB + 1 ≤ B := hN0.trans hB_mono
  have hLen : w.length ≤ B := hL0.trans hB_mono
  have h2 : 2 ≤ B := h20.trans hB_mono
  have hP : L ≤ B := plSteps_le_bound E d w
  have hreg (i : ℕ) (hi : i ≤ B) : ∀ r ∈ [w.length, i, 0, 0, L], r ≤ B :=
    bounded_regs5 hLen hi (Nat.zero_le _) (Nat.zero_le _) hP
  -- 0 → 2: count input length
  have hcount := reachesOut_count (P := plWriter M D d) (n := w.length) (fun j => [j, 0, 0, 0, 0])
    (u := 0) (show (plWriter M D d).instr 0 = _ from rfl)
    (show (plWriter M D d).instr 1 = _ from rfl)
    (fun _ _ => by simp)
    (fun j hj => bounded_regs5 (hj.trans hLen) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _))
    (fun j hj => by simpa using getElem?_delimit_two_mul hj)
    (by
      simp only [eval_mul, eval_const, eval_reg, List.getD_cons_zero,
        getElem?_delimit_two_mul_length]
      decide)
    0 (Nat.zero_le _)
  -- 2 → 5: compute L = plSteps d w.length into reg 4
  have hinitL : (plWriter M D d).ReachesOut (delimit w) ((plWriter M D d).Active B)
      ⟨2, [w.length, 0, 0, 0, 0]⟩ ⟨5, [w.length, 0, 0, 0, L]⟩ [] := by
    refine ReachesOut.assign (show (plWriter M D d).instr 2 = _ from rfl)
      (bounded_regs5 hLen (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) ?_
    simpa only [eval_const, List.set_cons_succ, List.set_cons_zero, pow_zero] using
      reachesOut_plSteps M w hLen hP (Nat.clog 2 (polyClock d w.length + 1)) 0 (Nat.zero_add _)
  -- 5 → 30: write five unary header fields
  have hones₁ := reachesOut_plOnes M w (codeAt_of_prefix ⟨_, rfl⟩)
    (show (plWriter M D d).instr 8 = _ from rfl) (Nval := VB + 1) (fun _ => by simp [VB])
    hN hLen hP (i₀ := 0) (Nat.zero_le _)
  have hones₂ := reachesOut_plOnes M w (codeAt_of_prefix ⟨_, rfl⟩)
    (show (plWriter M D d).instr 13 = _ from rfl) (Nval := S) (fun _ => by simp [S])
    (by omega) hLen hP (i₀ := VB + 1) hN
  have hones₃ := reachesOut_plOnes M w (codeAt_of_prefix ⟨_, rfl⟩)
    (show (plWriter M D d).instr 18 = _ from rfl) (Nval := VB) (fun _ => by simp [VB])
    (by omega) hLen hP (i₀ := S) (by omega)
  have hones₄ := reachesOut_plOnes M w (codeAt_of_prefix ⟨_, rfl⟩)
    (show (plWriter M D d).instr 23 = _ from rfl) (Nval := L) (fun _ => by simp [L])
    hP hLen hP (i₀ := VB) (by omega)
  have hones₅ := reachesOut_plOnes M w (codeAt_of_prefix ⟨_, rfl⟩)
    (show (plWriter M D d).instr 28 = _ from rfl) (Nval := L - 2) (fun _ => by simp [L])
    (by omega) hLen hP (i₀ := L) hP
  -- 30 → 50: write two-bit matrix table
  obtain ⟨regs, hmat, hregs⟩ := reachesOut_plMatrix M w hLen hN h2 hP (i₀ := L - 2) (by omega)
  have hchain := hcount.trans (hinitL.trans
    (hones₁.trans (ReachesOut.emit (show (plWriter M D d).instr 9 = _ from rfl) (hreg _ hN)
      (hones₂.trans (ReachesOut.emit (show (plWriter M D d).instr 14 = _ from rfl)
        (hreg _ (by omega))
        (hones₃.trans (ReachesOut.emit (show (plWriter M D d).instr 19 = _ from rfl)
          (hreg _ (by omega))
          (hones₄.trans (ReachesOut.emit (show (plWriter M D d).instr 24 = _ from rfl)
            (hreg _ hP)
            (hones₅.trans (ReachesOut.emit (show (plWriter M D d).instr 29 = _ from rfl)
              (hreg _ (by omega)) hmat)))))))))))
  refine ⟨⟨50, regs⟩, _, [], hchain, rfl, ?_, hregs⟩
  have htable_eq : (plMatPowInstance M c d w).matrixBits =
      twoBitTable (VB + 1) (sinkCoinCount M D w) := by
    simp only [MatPowThresholdInstance.matrixBits, MatPowThresholdInstance.entryNat,
      plMatPowInstance, twoBitTable_eq_flatMap, VB, D]
    refine List.flatMap_congr fun u hu => List.flatMap_congr fun v hv => ?_
    have hu' : u < vertexBound (k := k) (radix (radixExponent State c) w.length) + 1 :=
      List.mem_range.mp hu
    have hv' : v < vertexBound (k := k) (radix (radixExponent State c) w.length) + 1 :=
      List.mem_range.mp hv
    simp [hu', hv']
  rw [encMatPowThreshold_apply, MatPowThresholdInstance.encode, htable_eq]
  simp [plMatPowInstance, List.unaryCode, VB, S, L, D]

end PLWriter

end PLInstance

/-! ### Main theorems: `PL`, `BPL`, `RL`, `CeqL`, `coCeqL`, `NL`, and `coNL` in `CL` -/

/-- **Every `PL` language logspace many-one reduces to `MatPowThreshold`**, via the augmented
fair-coin compact configuration matrix. -/
theorem logSpaceReducible_matPowThreshold_of_mem_PL {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ PL enc) : LogSpaceReducible enc encMatPowThreshold A MatPowThreshold := by
  obtain ⟨k, State, _, M, c, d, hlog, hiff⟩ := exists_polyClock_of_mem_PL hA
  let := Fintype.ofFinite State
  refine ⟨fun a => plMatPowInstance M c d (enc a),
    (computableInLogSpace_plMatPowInstance M c d).comp (computableInLogSpace_delimit enc),
    fun a => (hiff a).trans
      (plMatPowInstance_mem_iff M c d (hlog.runsInSpace a) (hlog.runsInTime a)).symm⟩

/-- **`PL ⊆ CL`**: every unbounded-error probabilistic logarithmic-space language (in the
all-branches-halting `MultiTapePTM` / `PL(poly)` model of #474) is decided in deterministic
catalytic logarithmic space (`Cslib.Complexity.CL`)
[BuhrmanCleveKouckyLoffSpeelman2014]. -/
theorem PL_subset_CL {α : Type} {enc : α ↪ List Bool} : PL enc ⊆ CL enc :=
  fun _ hA => (logSpaceReducible_matPowThreshold_of_mem_PL hA).mem_CL MatPowThreshold_mem_CL

/-- **`BPL ⊆ CL`**: every bounded-error probabilistic logarithmic-space language lies in
deterministic catalytic logarithmic space (`Cslib.Complexity.CL`)
[BuhrmanCleveKouckyLoffSpeelman2014]. -/
theorem BPL_subset_CL {α : Type} {enc : α ↪ List Bool} : BPL enc ⊆ CL enc :=
  BPL_subset_PL.trans PL_subset_CL

/-- **`RL ⊆ CL`**: every one-sided-error randomized logarithmic-space language lies in
deterministic catalytic logarithmic space (`Cslib.Complexity.CL`)
[BuhrmanCleveKouckyLoffSpeelman2014]. -/
theorem RL_subset_CL {α : Type} {enc : α ↪ List Bool} : RL enc ⊆ CL enc :=
  RL_subset_BPL.trans BPL_subset_CL

/-- **`C=L ⊆ CL`**: every exact logspace counting language (`CeqL`) lies in deterministic
catalytic logarithmic space (`Cslib.Complexity.CL`)
[BuhrmanCleveKouckyLoffSpeelman2014], [AllenderOgihara1996]. -/
theorem CeqL_subset_CL {α : Type} {enc : α ↪ List Bool} : CeqL enc ⊆ CL enc :=
  CeqL_subset_PL.trans PL_subset_CL

/-- **`coC=L ⊆ CL`**: every complementary exact logspace counting language (`coCeqL`) lies in
deterministic catalytic logarithmic space (`Cslib.Complexity.CL`)
[BuhrmanCleveKouckyLoffSpeelman2014], [AllenderOgihara1996]. -/
theorem coCeqL_subset_CL {α : Type} {enc : α ↪ List Bool} : coCeqL enc ⊆ CL enc :=
  fun _ hA => compl_mem_CL_iff.mp (CeqL_subset_CL hA)

/-- **`NL ⊆ CL`**: every nondeterministic logarithmic-space language is decided in deterministic
catalytic logarithmic space (`Cslib.Complexity.CL`)
[BuhrmanCleveKouckyLoffSpeelman2014], [AllenderOgihara1996]. -/
theorem NL_subset_CL {α : Type} {enc : α ↪ List Bool} : NL enc ⊆ CL enc :=
  NL_subset_CeqL.trans CeqL_subset_CL

/-- **`coNL ⊆ CL`**: every complementary nondeterministic logarithmic-space language is decided in
deterministic catalytic logarithmic space (`Cslib.Complexity.CL`)
[BuhrmanCleveKouckyLoffSpeelman2014], [AllenderOgihara1996]. -/
theorem coNL_subset_CL {α : Type} {enc : α ↪ List Bool} : coNL enc ⊆ CL enc :=
  NL_eq_coNL ▸ NL_subset_CL

end Cslib.Complexity
