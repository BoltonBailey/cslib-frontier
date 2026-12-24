/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Communication.KRWCommon
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Unshared XOR-KRW Composition, `P ⊄ NC¹` Reduction, and `U_n ⊞ KW_g` Embedding

Formalizes Mihajlin–Smal's unshared XOR-KRW composition framework [MihajlinSmal2021]:

* Unshared blockwise XOR-composition `xorBlockCompose f g X Y = f (i ↦ X i + g (Y i))` for
  `f : BooleanFunction (d * m)` and vector function `g : BitString m → BitString m` (at `d = 1`,
  `(f ⊞ g)(x, y) = f (x + g y)` with no shared-mask promise), its KW game `xorKWCompose f g`,
  exact XOR-shift depth invariance `formulaDepth (fun w => g (w + z)) = formulaDepth g`,
  `formulaDepth f ≤ formulaDepth (xorComposeFn f g)`, and exact equality
  `CC(xorKWCompose f g) = formulaDepth (xorComposeFn f g)`.
* Explicit polynomial-time iterated unshared XOR-composition language
  `iterXorKrwLang ∈ P encBits` taking `k` vector truth tables `g_1, ..., g_k : BitString m →
  BitString m` and a `(2 ^ k * m)`-bit input, proving Mihajlin–Smal's reduction
  `WeakXORKRWConjecture → ∃ L ∈ P encBits, L ∉ NC 1`.
* Exact embedding of `urXorFuncCompose n g` (`U_n ⊞ KW_g` for `g : BitString n → BitString n`)
  into `krwURFuncCompose n G` (`U_n ⋄_{KRW} KW_G` for a single Boolean function `G` on
  `1 + Nat.clog 2 n + n` bits).

## Main definitions

* `Cslib.Communication.xorBlockCompose`, `Cslib.Communication.xorComposeFn`,
  `Cslib.Communication.xorKWCompose`, `Cslib.Communication.WeakXORKRWConjecture`,
  `Cslib.Communication.vecTableFn`, `Cslib.Communication.vecTableOfFn`,
  `Cslib.Communication.iterXorFn`, `Cslib.Communication.xorKrwBlockSize`,
  `Cslib.Communication.xorKrwDepthParam`, `Cslib.Communication.iterXorKrwSlice`,
  `Cslib.Communication.iterXorKrwLang`, `Cslib.Communication.krwURFuncCompose`,
  `Cslib.Communication.urXorFuncCompose`, `Cslib.Communication.urXorScalarFn`:
  XOR-KRW composition, polynomial-time iterated language, and universal-with-function composition
  relations [MihajlinSmal2021].

## Main results

* `Cslib.Communication.formulaDepth_comp_add`,
  `Cslib.Communication.formulaDepth_le_formulaDepth_xorComposeFn`,
  `Cslib.Communication.ecomplexity_xorKWCompose_eq_formulaDepth_xorComposeFn`: XOR-shift depth
  invariance and exact unshared `f ⊞ g` KW equivalence.
* `Cslib.Communication.iterXorKrwLang_mem_P`,
  `Cslib.Communication.iterXorKrwLang_notMem_NC_one_of_weakXORKRW`,
  `Cslib.Communication.exists_mem_P_notMem_NC_one_of_weakXORKRW`: polynomial-time uniformity and
  conditional separation `WeakXORKRWConjecture → P ⊄ NC¹` [MihajlinSmal2021].
* `Cslib.Communication.ecomplexity_urXorFuncCompose_le_krwURFuncCompose`: zero-overhead embedding
  `U_n ⊞ KW_g ≤ U_n ⋄_{KRW} KW_G` [MihajlinSmal2021].

## References

* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [I. Mihajlin and A. V. Smal, *Toward Better Depth Lower Bounds: The XOR-KRW
  Conjecture*][MihajlinSmal2021]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.BooleanFunction Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM
open scoped Cslib.Circuits

section XORKRW

/-- **Unshared blockwise XOR-composition `(f ⊞ g)(X, Y) = f (i ↦ X i + g (Y i))`**
[MihajlinSmal2021]: for `f : BooleanFunction (d * m)` and vector function
`g : BitString m → BitString m`, Alice and Bob hold independent (unshared) `d`-block inputs
`(X, Y)`. At `d = 1`, this is `(f ⊞ g)(x, y) = f (x + g y)`. -/
@[expose] def xorBlockCompose {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) (X Y : Fin d → BitString m) : Bool :=
  f (blocksEquiv.symm fun i => X i + g (Y i))

/-- Uncurried Boolean function `xorComposeFn f g : BooleanFunction (d * m + d * m)` computing
`xorBlockCompose f g (block X) (block Y)` on two independent `d * m`-bit halves `(X, Y)`
[MihajlinSmal2021]. -/
@[expose] def xorComposeFn {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) : BooleanFunction (d * m + d * m) :=
  fun w => xorBlockCompose f g (BitString.block (fstBits w)) (BitString.block (sndBits w))

/-- Evaluating `xorComposeFn` on the concatenation of two `d * m`-bit strings recovers
`xorBlockCompose` on their block decompositions. -/
@[simp] theorem xorComposeFn_append {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) (X Y : BitString (d * m)) :
    xorComposeFn f g (Fin.append X Y) =
      xorBlockCompose f g (BitString.block X) (BitString.block Y) := by
  simp only [xorComposeFn, fstBits_append, sndBits_append]

/-- **Unshared XOR-KRW communication game `xorKWCompose f g` (`KW_{f ⊞ g}`)** [MihajlinSmal2021]:
Alice holds `(X, Y)` with `xorBlockCompose f g X Y = true` and Bob holds `(X', Y')` with
`xorBlockCompose f g X' Y' = false` (with NO shared-mask promise between `X` and `X'`); they must
output either `Sum.inl (i, j)` with `DiffersAt (X i) (X' i) j` or `Sum.inr (i, j)` with
`DiffersAt (Y i) (Y' i) j`. -/
def xorKWCompose {d m : ℕ} (f : BooleanFunction (d * m)) (g : BitString m → BitString m)
    (a b : (Fin d → BitString m) × (Fin d → BitString m))
    (out : (Fin d × Fin m) ⊕ (Fin d × Fin m)) : Prop :=
  (xorBlockCompose f g a.1 a.2 = true ∧ xorBlockCompose f g b.1 b.2 = false) →
    match out with
    | .inl p => DiffersAt (a.1 p.1) (b.1 p.1) p.2
    | .inr p => DiffersAt (a.2 p.1) (b.2 p.1) p.2

@[simp] theorem xorKWCompose_iff {d m : ℕ} {f : BooleanFunction (d * m)}
    {g : BitString m → BitString m}
    {a b : (Fin d → BitString m) × (Fin d → BitString m)}
    {out : (Fin d × Fin m) ⊕ (Fin d × Fin m)} :
    xorKWCompose f g a b out ↔
      ((xorBlockCompose f g a.1 a.2 = true ∧ xorBlockCompose f g b.1 b.2 = false) →
        match out with
        | .inl p => DiffersAt (a.1 p.1) (b.1 p.1) p.2
        | .inr p => DiffersAt (a.2 p.1) (b.2 p.1) p.2) :=
  Iff.rfl

/-- **Exact XOR-shift invariance of De Morgan formula depth:** shifting inputs by any mask
`z : BitString n` preserves `formulaDepth` identically, because literal negations have binary cost
`0`. -/
theorem formulaDepth_comp_add {n : ℕ} (g : BooleanFunction n) (z : BitString n) :
    formulaDepth (fun w : BitString n => g (w + z)) = formulaDepth g := by
  have hle (h : BooleanFunction n) : formulaDepth (fun w => h (w + z)) ≤ formulaDepth h :=
    formulaDepth_le_of_literal_sub
      (fun i => if z i then .not (.input i) else .input i)
      (fun i => by cases z i <;> simp [Cslib.Circuits.Formula.depthWith_not, binaryCost_not])
      fun w => congrArg h <| funext fun i => by
        cases hz : z i <;> cases hw : w i <;> simp [hz, hw, Bool.add_eq_xor]
  exact le_antisymm (hle g)
    (by simpa only [BitString.add_cancel_right] using hle (fun w => g (w + z)))

/-- Fixing `Y = 0` and shifting `X` by `g 0` embeds `f` into `xorComposeFn f g` without increasing
formula depth: `formulaDepth f ≤ formulaDepth (xorComposeFn f g)`. -/
theorem formulaDepth_le_formulaDepth_xorComposeFn {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) :
    formulaDepth f ≤ formulaDepth (xorComposeFn f g) := by
  rw [← formulaDepth_comp_add f (blocksEquiv.symm fun _ : Fin d => g 0)]
  let sub (k : Fin (d * m + d * m)) :
      Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature (d * m) :=
    (finSumFinEquiv.symm k).elim .input fun _ => .const false
  refine formulaDepth_le_of_literal_sub sub
    (fun k => by dsimp only [sub]; cases finSumFinEquiv.symm k <;> simp [binaryCost_const])
    fun w => congrArg f <| funext fun k => by
      have h0 : BitString.block (sndBits fun i =>
          (sub i).eval Cslib.Circuits.Boolean.interpretation w) (finProdFinEquiv.symm k).1 = 0 :=
        funext fun _ => by
          simp only [BitString.block_apply, sndBits_apply, sub, finSumFinEquiv_symm_apply_natAdd,
            Sum.elim_inr, Cslib.Circuits.Formula.eval_const]
          rfl
      simp only [blocksEquiv_symm_apply, Pi.add_apply, BitString.block_apply, fstBits_apply, sub,
        finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Cslib.Circuits.Formula.eval_input, h0,
        Prod.mk.eta, Equiv.apply_symm_apply]

/-- **Exact equivalence `CC(xorKWCompose f g) = formulaDepth (xorComposeFn f g)`:** the unshared
communication game `xorKWCompose f g` is isomorphic to the Karchmer–Wigderson game of
`xorComposeFn f g` on `d * m + d * m` bits. -/
theorem ecomplexity_xorKWCompose_eq_formulaDepth_xorComposeFn {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (f : BooleanFunction (d * m)) (g : BitString m → BitString m) :
    Protocol.ecomplexity (xorKWCompose f g) Set.univ Set.univ =
      (formulaDepth (xorComposeFn f g) : ℕ∞) := by
  have : NeZero (d * m + d * m) := ⟨by positivity⟩
  rw [formulaDepth_eq_ecomplexity (xorComposeFn f g)]
  let emb (a : (Fin d → BitString m) × (Fin d → BitString m)) :=
    Fin.append (blocksEquiv.symm a.1) (blocksEquiv.symm a.2)
  let unemb (w : BitString (d * m + d * m)) :=
    (BitString.block (fstBits w), BitString.block (sndBits w))
  refine le_antisymm
    (ecomplexity_le_of_comap_map emb emb
      (fun k => (finSumFinEquiv.symm k).map finProdFinEquiv.symm finProdFinEquiv.symm)
      fun a _ b _ k hk ⟨ha, hb⟩ => ?_)
    (ecomplexity_le_of_comap_map unemb unemb
      (Sum.elim (Fin.castAdd (d * m) ∘ finProdFinEquiv) (Fin.natAdd (d * m) ∘ finProdFinEquiv))
      fun x hx y hy z hz => by
        cases z <;> simpa only [unemb, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
          BitString.block_apply, fstBits_apply, sndBits_apply, differsAt_iff] using
          hz trivial trivial ⟨hx, hy⟩)
  have hdiff : emb a k ≠ emb b k := hk (by simpa [emb] using ha) (by simpa [emb] using hb)
  obtain ⟨k₁ | k₂, rfl⟩ := finSumFinEquiv.surjective k <;>
    (simp only [emb, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
      Fin.append_right, blocksEquiv_symm_apply] at hdiff
     simpa only [Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr, differsAt_iff] using hdiff)

/-- **Weak XOR-KRW composition conjecture** [MihajlinSmal2021]: there exist `ε > 0` and `c : ℝ`
such that for all `1 ≤ d`, `1 ≤ m`, and every surjective `f : BooleanFunction (d * m)`, there
exists a vector function `g : BitString m → BitString m` satisfying
`formulaDepth f + ε * m ≤ CC(xorKWCompose f g) + c` (equivalently
`formulaDepth f + ε * m ≤ formulaDepth (xorComposeFn f g) + c`).
This conjecture is open and is stated as a hypothesis, not an axiom. -/
@[expose] def WeakXORKRWConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, ∀ {d m : ℕ} (f : BooleanFunction (d * m)),
    1 ≤ d → 1 ≤ m → Function.Surjective f →
    ∃ g : BitString m → BitString m,
      (formulaDepth f : ℝ) + ε * (m : ℝ) ≤
        ((Protocol.ecomplexity (xorKWCompose f g) Set.univ Set.univ).toNat : ℝ) + c

/-- Decode a flat `(2 ^ m * m)`-bit truth table `T` as a vector function
`BitString m → BitString m`: on input `y : BitString m`, coordinate `j : Fin m` looks up bit
`finProdFinEquiv (idx, j)` of `T`, where `idx = binaryValue (List.ofFn y)`. -/
@[expose] def vecTableFn (m : ℕ) (T : BitString (2 ^ m * m)) : BitString m → BitString m :=
  fun y j => tableFn m (fun idx : Fin (2 ^ m) => T (finProdFinEquiv (idx, j))) y

/-- Encode any vector function `g : BitString m → BitString m` as a `(2 ^ m * m)`-bit string. -/
@[expose] def vecTableOfFn {m : ℕ} (g : BitString m → BitString m) : BitString (2 ^ m * m) :=
  blocksEquiv.symm fun idx : Fin (2 ^ m) => g (ofList m (binaryWord m idx.val))

@[simp] theorem vecTableFn_vecTableOfFn {m : ℕ} (g : BitString m → BitString m) (y : BitString m) :
    vecTableFn m (vecTableOfFn g) y = g y :=
  funext fun j => by
    dsimp only [vecTableFn]
    convert tableFn_tableOfFn (fun u => g u j) y using 2
    funext idx
    simp only [vecTableOfFn, blocksEquiv_symm_apply, Equiv.symm_apply_apply]
    rfl

private theorem two_pow_succ_mul_eq (m k : ℕ) :
    2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m := by
  rw [pow_succ, mul_two, add_mul]

/-- `k`-fold iterated unshared XOR-composition `iterXorFn k gs : BooleanFunction (2 ^ k * m)`
applying `gs 0, ..., gs (k - 1) : BitString m → BitString m` from outermost to innermost layer
[MihajlinSmal2021]. -/
@[expose] def iterXorFn {m : ℕ} :
    (k : ℕ) → (Fin k → BitString m → BitString m) → BooleanFunction (2 ^ k * m)
  | 0, _ => fun x => if h : 0 < 2 ^ 0 * m then x ⟨0, h⟩ else false
  | k + 1, gs => fun w =>
      xorComposeFn (iterXorFn k (fun r => gs r.succ)) (gs 0) (fun i => w ⟨i.val, by
        rw [two_pow_succ_mul_eq]
        exact i.isLt⟩)

private theorem surjective_iterXorFn {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k : ℕ) (gs : Fin k → BitString m → BitString m), Function.Surjective (iterXorFn k gs)
  | 0, _ => fun b => ⟨fun _ => b, by simp [iterXorFn, show 0 < m by omega]⟩
  | k + 1, gs => fun b => by
      obtain ⟨u, hu⟩ := surjective_iterXorFn hm k (fun r => gs r.succ) b
      let w := Fin.append (u + blocksEquiv.symm fun _ => gs 0 0) (0 : BitString (2 ^ k * m))
      refine ⟨fun i => w ⟨i.val, two_pow_succ_mul_eq m k ▸ i.isLt⟩, ?_⟩
      have h0 (i : Fin (2 ^ k)) : BitString.block (0 : BitString (2 ^ k * m)) i = 0 := rfl
      rw [iterXorFn]
      change xorComposeFn (iterXorFn k _) (gs 0) w = b
      rw [xorComposeFn_append, xorBlockCompose, ← hu]
      refine congrArg _ <| funext fun j => ?_
      simp only [blocksEquiv_symm_apply, Pi.add_apply, BitString.block_apply, h0, Prod.mk.eta,
        Equiv.apply_symm_apply, Bool.add_eq_xor, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Block width `m(n) = ⌊log₂ n / 3⌋` for `iterXorKrwLang`. -/
@[expose] def xorKrwBlockSize (n : ℕ) : ℕ := Nat.log 2 n / 3

/-- Iteration depth `k(n) = ⌊log₂ n / 6⌋` for `iterXorKrwLang`. -/
@[expose] def xorKrwDepthParam (n : ℕ) : ℕ := Nat.log 2 n / 6

/-- Arity fit bound for `iterXorKrwLang`: `k * (2 ^ m * m) + 2 ^ k * m ≤ n` for all `n ≥ 4096`. -/
theorem xorKrwInputBound_le {n : ℕ} (hn : 4096 ≤ n) :
    xorKrwDepthParam n * (2 ^ xorKrwBlockSize n * xorKrwBlockSize n) +
      2 ^ xorKrwDepthParam n * xorKrwBlockSize n ≤ n := by
  set m := xorKrwBlockSize n
  set k := xorKrwDepthParam n
  have hlog : 12 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 12 ≤ n)
  have hkm : k ≤ m ∧ 4 ≤ m := by
    dsimp only [k, m, xorKrwDepthParam, xorKrwBlockSize]
    omega
  have h1 : k * (2 ^ m * m) ≤ 2 ^ m * 2 ^ m := by
    nlinarith [Nat.sq_le_two_pow hkm.2, Nat.mul_le_mul_right m hkm.1]
  have h2 : 2 ^ k * m ≤ 2 ^ m * 2 ^ m :=
    Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hkm.1) Nat.lt_two_pow_self.le
  have h3 : 2 ^ (2 * m + 1) ≤ n :=
    (Nat.pow_le_pow_right two_pos (by omega : 2 * m + 1 ≤ 3 * m)).trans
      (two_pow_mul_log_div_le 3 (by omega))
  rw [pow_succ, two_mul, pow_add] at h3
  omega

/-- Slice `n` of the explicit unshared XOR-KRW iterated vector-table language: for `n ≥ 4096`,
reads `k` independent `(2 ^ m * m)`-bit vector truth tables `T_0, ..., T_{k-1}` followed by a
`(2 ^ k * m)`-bit leaf input `x`, and evaluates `iterXorFn k (r ↦ vecTableFn m (T r)) x`. -/
@[expose] def iterXorKrwSlice (n : ℕ) : BooleanFunction n :=
  if hn : 4096 ≤ n then
    let m := xorKrwBlockSize n
    let k := xorKrwDepthParam n
    have hb : k * (2 ^ m * m) + 2 ^ k * m ≤ n := xorKrwInputBound_le hn
    fun w =>
      let tablesFlat : BitString (k * (2 ^ m * m)) := fun i => w ⟨i.val, by omega⟩
      let x : BitString (2 ^ k * m) := fun i => w ⟨k * (2 ^ m * m) + i.val, by omega⟩
      iterXorFn k (fun r => vecTableFn m (BitString.block tablesFlat r)) x
  else
    fun _ => false

/-- Explicit polynomial-time unshared XOR-KRW iterated truth-table language
`Language.ofSlices iterXorKrwSlice` [MihajlinSmal2021]. -/
@[expose] def iterXorKrwLang : Language Bool :=
  Language.ofSlices iterXorKrwSlice

/-- One bottom-up unshared XOR-composition evaluation step on `(tablesRem, cur)`: pops the front
`(twoPowM * m)`-bit vector truth table `tbl`, evaluates it on every `m`-bit block of the second
half `right` of `cur`, flattens the resulting `m`-bit vectors, and XORs them with the first half
`left` of `cur`. -/
private def xorKrwListStep (m twoPowM : ℕ) (acc : List Bool × List Bool) :
    List Bool × List Bool :=
  let tblSize := twoPowM * m
  let tbl := acc.1.take tblSize
  let tablesNext := acc.1.drop tblSize
  let half := acc.2.length / 2
  let left := acc.2.take half
  let right := acc.2.drop half
  let rows := listRows (right.length / m) m right
  let gVec := rows.flatMap fun row =>
    (tbl.drop (boundedBinaryValue twoPowM row * m)).take m
  (tablesNext, left.zipWith xor gVec)

private theorem xorKrwListStep_ofFn {m j : ℕ} (hm : 0 < m) (T : BitString (2 ^ m * m))
    (tablesTail : List Bool) (x : BitString (2 ^ (j + 1) * m)) :
    xorKrwListStep m (2 ^ m) (List.ofFn T ++ tablesTail, List.ofFn x) =
      (tablesTail, List.ofFn (blocksEquiv.symm fun i : Fin (2 ^ j) =>
        BitString.block (fun k : Fin (2 ^ j * m) =>
            x ⟨k.val, by
              rw [two_pow_succ_mul_eq]
              omega⟩) i +
          vecTableFn m T (BitString.block (fun k : Fin (2 ^ j * m) =>
            x ⟨2 ^ j * m + k.val, by
              rw [two_pow_succ_mul_eq]
              omega⟩) i))) := by
  have hlen : 2 ^ (j + 1) * m = 2 ^ j * m + 2 ^ j * m := two_pow_succ_mul_eq m j
  let X : BitString (2 ^ j * m) := fun k => x ⟨k.val, by omega⟩
  let Y : BitString (2 ^ j * m) := fun k => x ⟨2 ^ j * m + k.val, by omega⟩
  have hhalf : 2 ^ (j + 1) * m / 2 = 2 ^ j * m := by
    rw [hlen, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
  have hleft : (List.ofFn x).take (2 ^ j * m) = List.ofFn X :=
    List.ext_getElem (by simp [hlen]) (by simp [X])
  have hright : (List.ofFn x).drop (2 ^ j * m) = List.ofFn Y :=
    List.ext_getElem (by simp [hlen]) (by simp [Y])
  have hrowLookup (i : Fin (2 ^ j)) :
      ((List.ofFn T).drop
        (boundedBinaryValue (2 ^ m) (List.ofFn (BitString.block Y i)) * m)).take m =
        List.ofFn (vecTableFn m T (BitString.block Y i)) := by
    have hlt : binaryValue (List.ofFn (BitString.block Y i)) < 2 ^ m := by
      simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn (BitString.block Y i))
    rw [boundedBinaryValue_eq, Nat.min_eq_right hlt.le,
      Cslib.ForMathlib.List.drop_take_ofFn T (by nlinarith : binaryValue _ * m + m ≤ 2 ^ m * m)]
    exact congrArg List.ofFn <| funext fun r =>
      congrArg T <| Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
  have hflat : (List.ofFn fun i : Fin (2 ^ j) => List.ofFn (BitString.block Y i)).flatMap
      (fun row => ((List.ofFn T).drop (boundedBinaryValue (2 ^ m) row * m)).take m) =
      List.ofFn (blocksEquiv.symm fun i : Fin (2 ^ j) => vecTableFn m T (BitString.block Y i)) := by
    rw [BitString.ofFn_blocksEquiv_symm, List.flatten_eq_flatMap]
    refine (List.flatMap_map (g := id) ..).symm.trans ?_
    rw [List.map_ofFn]
    exact congrArg (List.flatMap id) (congrArg List.ofFn (funext hrowLookup))
  simp only [xorKrwListStep, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    List.length_ofFn, hhalf, hleft, hright, Nat.mul_div_cancel _ hm, listRows_ofFn, hflat]
  refine Prod.ext rfl (List.ext_getElem (by simp) fun p hp _ => ?_)
  simp only [List.length_zipWith, List.length_ofFn, min_self] at hp
  simp only [List.getElem_zipWith, List.getElem_ofFn, blocksEquiv_symm_apply, Pi.add_apply,
    Bool.add_eq_xor, BitString.block_apply, Prod.mk.eta, Equiv.apply_symm_apply, X, Y]

private theorem iterate_xorKrwListStep_ofFn {m : ℕ} (hm : 0 < m) :
    ∀ (k : ℕ) (Ts : Fin k → BitString (2 ^ m * m)) (x : BitString (2 ^ k * m)),
      (((xorKrwListStep m (2 ^ m))^[k]
          ((List.ofFn fun r : Fin k => List.ofFn (Ts r)).flatten, List.ofFn x)).2[0]?).getD false =
        iterXorFn k (fun r => vecTableFn m (Ts r)) x
  | 0, _, x => by simp [iterXorFn, hm]
  | k + 1, Ts, x => by
      rw [Function.iterate_succ_apply, List.ofFn_succ, List.flatten_cons,
        xorKrwListStep_ofFn hm (Ts 0) _ x]
      exact iterate_xorKrwListStep_ofFn hm k (fun r => Ts r.succ) _

private theorem iterXorKrwSlice_ofList (w : List Bool) :
    iterXorKrwSlice w.length (ofList w.length w) =
      let m := xorKrwBlockSize w.length
      let k := xorKrwDepthParam w.length
      let tblTotal := k * (2 ^ m * m)
      if 4096 ≤ w.length then
        (((xorKrwListStep m (2 ^ m))^[k]
          (w.take tblTotal, (w.drop tblTotal).take (2 ^ k * m))).2[0]?).getD false
      else false := by
  dsimp only
  rw [iterXorKrwSlice]
  split_ifs with hn
  · set m := xorKrwBlockSize w.length
    set k := xorKrwDepthParam w.length
    have hb : k * (2 ^ m * m) + 2 ^ k * m ≤ w.length := xorKrwInputBound_le hn
    have hmpos : 0 < m :=
      Nat.div_pos ((by decide : 3 ≤ 12).trans (Nat.le_log_of_pow_le one_lt_two (by omega)))
        (by decide)
    have hTflat := drop_take_ofList_eq_ofFn w (off := 0) (len := k * (2 ^ m * m)) (by omega)
    simp only [List.drop_zero, zero_add] at hTflat
    have hT : w.take (k * (2 ^ m * m)) = (List.ofFn fun r : Fin k => List.ofFn (BitString.block
        (fun i : Fin (k * (2 ^ m * m)) => ofList w.length w ⟨i.val, by omega⟩) r)).flatten := by
      rw [hTflat, ← BitString.ofFn_blocksEquiv_symm, blocksEquiv_symm_block]
    rw [hT, drop_take_ofList_eq_ofFn w hb, iterate_xorKrwListStep_ofFn hmpos]
  · rfl

/-- Input to one `xorKrwListStep`: block size `m`, table length `2 ^ m`, remaining truth tables,
and current data bits. -/
structure XorKrwStepIn where
  /-- Block width `m`. -/
  blockSize : ℕ
  /-- Truth-table entry count `2 ^ m`. -/
  tableSize : ℕ
  /-- Remaining flattened vector truth tables. -/
  tables : List Bool
  /-- Current data bit list. -/
  data : List Bool

/-- Framing encoding of `XorKrwStepIn` as `(blockSize, (tableSize, (tables, data)))`. -/
public enc_structure encXorKrwStepIn : XorKrwStepIn where
  blockSize : encUnary,
  tableSize : encUnary,
  tables : encBits,
  data : encBits

/-- **Machine-checked polynomial-time uniformity (`iterXorKrwLang ∈ P encBits`)**:
`iterXorKrwLang` is decided in polynomial time on canonical multi-tape Turing machines. -/
theorem iterXorKrwLang_mem_P : (iterXorKrwLang : Set (List Bool)) ∈ P encBits := by
  have hm : ComputableInPolyTime (fun w : List Bool => xorKrwBlockSize w.length)
      encBits encUnary := polyTime_log_div 3
  have hk : ComputableInPolyTime (fun w : List Bool => xorKrwDepthParam w.length)
      encBits encUnary := polyTime_log_div 6
  have h2m : ComputableInPolyTime (fun w : List Bool => 2 ^ xorKrwBlockSize w.length)
      encBits encUnary := polyTime_two_pow_log_div 3
  have h2k : ComputableInPolyTime (fun w : List Bool => 2 ^ xorKrwDepthParam w.length)
      encBits encUnary := polyTime_two_pow_log_div 6
  let encState := encProd encBits encBits
  let initPair (w : List Bool) :=
    let t := xorKrwDepthParam w.length * (2 ^ xorKrwBlockSize w.length * xorKrwBlockSize w.length)
    (w.take t, (w.drop t).take (2 ^ xorKrwDepthParam w.length * xorKrwBlockSize w.length))
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => xorKrwListStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encState) encState := by
    have := ComputableInPolyTime.flatMapToBitsWithInput
      (input := encProd (encProd encUnary encUnary) encState) (enc := encBits)
      (list := fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
        listRows ((p.2.2.drop (p.2.2.length / 2)).length / p.1.1) p.1.1
          (p.2.2.drop (p.2.2.length / 2)))
      (f := fun p row =>
        ((p.2.1.take (p.1.2 * p.1.1)).drop (boundedBinaryValue p.1.2 row * p.1.1)).take p.1.1)
      (by polytime) (by polytime)
    polytime [xorKrwListStep]
  refine ofSlices_mem_P_of_iteratedHead iterXorKrwSlice 4096 (encProd encUnary encUnary) encState
    (fun w => (xorKrwBlockSize w.length, 2 ^ xorKrwBlockSize w.length))
    (fun w => xorKrwDepthParam w.length) initPair (fun p => xorKrwListStep p.1 p.2) Prod.snd
    (by polytime) hk (by polytime [initPair]) hstep (by polytime) (fun w => 4 * w.length + 4)
    (PolyBounded.of_forall_le 4 1 fun _ => by simp [encBits_apply, mul_add])
    (fun w i _ => ?_) iterXorKrwSlice_ofList
  have hle : ((xorKrwListStep (xorKrwBlockSize w.length) (2 ^ xorKrwBlockSize w.length))^[i]
        (initPair w)).1.length ≤ w.length ∧
      ((xorKrwListStep (xorKrwBlockSize w.length) (2 ^ xorKrwBlockSize w.length))^[i]
        (initPair w)).2.length ≤ w.length := by
    induction i with
    | zero =>
      simp only [Function.iterate_zero, id_eq, initPair, List.length_take, List.length_drop]
      omega
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      simp only [xorKrwListStep, List.length_drop, List.length_zipWith, List.length_take]
      omega
  simp only [encState, encProd_apply, List.length_append, length_delimit, encBits_apply]
  omega

/-- Unconditional restriction lower bound: fixing the `k` vector truth tables of
`iterXorKrwSlice n` to `vecTableOfFn (gs r)` embeds `iterXorFn k gs` without increasing formula
depth. -/
private theorem formulaDepth_iterXorFn_le_iterXorKrwSlice {n : ℕ} (hn : 4096 ≤ n)
    (gs : Fin (xorKrwDepthParam n) →
      BitString (xorKrwBlockSize n) → BitString (xorKrwBlockSize n)) :
    formulaDepth (iterXorFn (xorKrwDepthParam n) gs) ≤ formulaDepth (iterXorKrwSlice n) := by
  let m := xorKrwBlockSize n
  let k := xorKrwDepthParam n
  have hb : k * (2 ^ m * m) + 2 ^ k * m ≤ n := xorKrwInputBound_le hn
  let tablesConst : BitString (k * (2 ^ m * m)) := blocksEquiv.symm (vecTableOfFn <| gs ·)
  let s : Fin n → Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature (2 ^ k * m) := fun i =>
    if h1 : i.val < k * (2 ^ m * m) then .const (tablesConst ⟨i.val, h1⟩)
    else if h2 : i.val < k * (2 ^ m * m) + 2 ^ k * m then .input ⟨i.val - k * (2 ^ m * m), by omega⟩
    else .const false
  refine formulaDepth_le_of_literal_sub s
    (fun i => by dsimp only [s]; split_ifs <;> simp [binaryCost_const]) fun x => ?_
  simp only [iterXorKrwSlice, hn, ↓reduceDIte]
  congr 1
  · funext r y
    have hT : (fun i : Fin (k * (2 ^ m * m)) => (s ⟨i.val, by omega⟩).eval
        Cslib.Circuits.Boolean.interpretation x) = tablesConst :=
      funext fun i => by simp [s, i.isLt]
    rw [hT, congrFun (block_blocksEquiv_symm (vecTableOfFn <| gs ·)) r, vecTableFn_vecTableOfFn]
  · funext i
    have := i.isLt
    dsimp only [s, m, k]
    split_ifs <;> first | omega | simp

/-- **Mihajlin–Smal (CCC 2021) (`WeakXORKRWConjecture → iterXorKrwLang ∉ NC¹`):**
assuming `WeakXORKRWConjecture` for the unshared blockwise XOR-composition `f ⊞ g`, the explicit
polynomial-time language `iterXorKrwLang` does not belong to non-uniform `NC 1`
[MihajlinSmal2021]. -/
theorem iterXorKrwLang_notMem_NC_one_of_weakXORKRW (hxor : WeakXORKRWConjecture) :
    iterXorKrwLang ∉ NC 1 := by
  obtain ⟨ε, hε, c, hstep⟩ := hxor
  refine notMem_NC_one_of_depth_amplification iterXorKrwLang (α := 2 * ε) (β := 7) (c := c)
    (by positivity) fun M => ?_
  set t := max 2 (M + 1)
  set n := 2 ^ (6 * t)
  have hlogn : Nat.log 2 n = 6 * t := Nat.log_pow one_lt_two (6 * t)
  have hm_eq : xorKrwBlockSize n = 2 * t := (congrArg (· / 3) hlogn).trans (by omega)
  have hk_eq : xorKrwDepthParam n = t := (congrArg (· / 6) hlogn).trans (by omega)
  have hm_pos : 1 ≤ xorKrwBlockSize n := by omega
  have hind : ∀ j, ∃ gs : Fin j →
      BitString (xorKrwBlockSize n) → BitString (xorKrwBlockSize n),
      (j : ℝ) * (ε * (xorKrwBlockSize n : ℝ) - c) ≤ (formulaDepth (iterXorFn j gs) : ℝ) := by
    intro j
    induction j with
    | zero => exact ⟨Fin.elim0, by simp⟩
    | succ j ih =>
      obtain ⟨gs', hgs'⟩ := ih
      obtain ⟨g₀, hg₀⟩ := hstep (iterXorFn j gs') Nat.one_le_two_pow hm_pos
        (surjective_iterXorFn hm_pos j gs')
      rw [ecomplexity_xorKWCompose_eq_formulaDepth_xorComposeFn Nat.one_le_two_pow hm_pos,
        ENat.toNat_natCast] at hg₀
      have hsucc : formulaDepth (xorComposeFn (iterXorFn j gs') g₀) ≤
          formulaDepth (iterXorFn (j + 1) (Fin.cons g₀ gs')) :=
        formulaDepth_le_of_literal_sub
          (fun i => .input ⟨i.val, two_pow_succ_mul_eq _ _ ▸ i.isLt⟩) (fun _ => rfl) fun _ => rfl
      exact ⟨Fin.cons g₀ gs', by cast_linarith⟩
  obtain ⟨gs, hgs⟩ := hind (xorKrwDepthParam n)
  have hn4096 : 4096 ≤ n :=
    (by decide : 4096 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right two_pos (by omega))
  have ht1 : 1 ≤ t := by omega
  refine ⟨n, t, t, by exact_mod_cast (by omega : M < t), by exact_mod_cast (by omega : M < t),
    by simpa only [hlogn] using show ((6 * t + 1 : ℕ) : ℝ) ≤ 7 * t by cast_linarith, ?_⟩
  have hgs' := hgs.trans <|
    (Nat.cast_le (α := ℝ)).mpr (formulaDepth_iterXorFn_le_iterXorKrwSlice hn4096 gs)
  rw [hk_eq, hm_eq] at hgs'
  rw [iterXorKrwLang, Language.slice_ofSlices]
  cast_linarith

/-- **Mihajlin–Smal (CCC 2021) Separation Reduction (`WeakXORKRWConjecture → P ⊄ NC¹`):**
assuming `WeakXORKRWConjecture`, `iterXorKrwLang ∈ P encBits` lies outside non-uniform `NC 1`
[MihajlinSmal2021]. -/
theorem exists_mem_P_notMem_NC_one_of_weakXORKRW (hxor : WeakXORKRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 :=
  ⟨iterXorKrwLang, iterXorKrwLang_mem_P, iterXorKrwLang_notMem_NC_one_of_weakXORKRW hxor⟩

/-! #### Reverse-direction composition `U_m ⋄_{KRW} KW_g` and `U_n ⊞ KW_g` embedding -/

/-- **Reverse-direction universal-with-function composition `U_m ⋄_{KRW} KW_g`:**
Alice holds `X : Fin m → BitString n`, Bob holds `Y : Fin m → BitString n`; under the promise
`(fun i => g (X i)) ≠ (fun i => g (Y i))`, they must output `(i, j)` with
`DiffersAt (X i) (Y i) j`. -/
def krwURFuncCompose (m : ℕ) {n : ℕ} (g : BooleanFunction n)
    (X Y : Fin m → BitString n) (out : Fin m × Fin n) : Prop :=
  (fun i => g (X i)) ≠ (fun i => g (Y i)) → DiffersAt (X out.1) (Y out.1) out.2

@[simp] theorem krwURFuncCompose_iff {m n : ℕ} {g : BooleanFunction n}
    {X Y : Fin m → BitString n} {out : Fin m × Fin n} :
    krwURFuncCompose m g X Y out ↔
      ((fun i => g (X i)) ≠ (fun i => g (Y i)) → DiffersAt (X out.1) (Y out.1) out.2) :=
  Iff.rfl

/-- **Vector XOR-composition `U_n ⊞ KW_g`** [MihajlinSmal2021] for `g : BitString n → BitString n`:
Alice holds `(xA, yA)`, Bob holds `(xB, yB)`; under `xA + g yA ≠ xB + g yB`, they must output
either `Sum.inl i` with `DiffersAt xA xB i` or `Sum.inr j` with `DiffersAt yA yB j`. -/
def urXorFuncCompose (n : ℕ) (g : BitString n → BitString n)
    (a b : BitString n × BitString n) (out : Fin n ⊕ Fin n) : Prop :=
  (a.1 + g a.2 ≠ b.1 + g b.2) →
    match out with
    | .inl i => DiffersAt a.1 b.1 i
    | .inr j => DiffersAt a.2 b.2 j

@[simp] theorem urXorFuncCompose_iff {n : ℕ} {g : BitString n → BitString n}
    {a b : BitString n × BitString n} {out : Fin n ⊕ Fin n} :
    urXorFuncCompose n g a b out ↔
      ((a.1 + g a.2 ≠ b.1 + g b.2) →
        match out with
        | .inl i => DiffersAt a.1 b.1 i
        | .inr j => DiffersAt a.2 b.2 j) :=
  Iff.rfl

/-- Single Boolean function `urXorScalarFn g` on `1 + Nat.clog 2 n + n` bits computing
`b ^^ g w i` for `(b, indexBits i, w)`. -/
@[expose] def urXorScalarFn {n : ℕ} (hn : 1 ≤ n) (g : BitString n → BitString n) :
    BooleanFunction (1 + Nat.clog 2 n + n) :=
  fun z =>
    let head : BitString (1 + Nat.clog 2 n) := fstBits z
    let b : Bool := fstBits head ⟨0, Nat.zero_lt_one⟩
    let idxBits : BitString (Nat.clog 2 n) := sndBits head
    let i : Fin n := ⟨(BitString.equivFin (Nat.clog 2 n) idxBits : ℕ) % n, Nat.mod_lt _ hn⟩
    let w : BitString n := sndBits z
    xor b (g w i)

/-- **Reduction `U_n ⊞ KW_g ≤ U_n ⋄_{KRW} KW_G`:** for every `1 ≤ n` and
`g : BitString n → BitString n`, the vector XOR-composition `urXorFuncCompose n g` reduces with
zero communication overhead to `krwURFuncCompose n (urXorScalarFn hn g)` on `1 + ⌈log₂ n⌉ + n`
bits. -/
theorem ecomplexity_urXorFuncCompose_le_krwURFuncCompose {n : ℕ} (hn : 1 ≤ n)
    (g : BitString n → BitString n) :
    Protocol.ecomplexity (urXorFuncCompose n g) Set.univ Set.univ ≤
      Protocol.ecomplexity (krwURFuncCompose n (urXorScalarFn hn g)) Set.univ Set.univ := by
  let emb (a : BitString n × BitString n) (i : Fin n) : BitString (1 + Nat.clog 2 n + n) :=
    Fin.append (Fin.append (fun _ : Fin 1 => a.1 i) (BitString.indexBits i)) a.2
  refine ecomplexity_le_of_comap_map emb emb
    (fun out => (finSumFinEquiv.symm out.2).elim (fun _ => .inl out.1) Sum.inr)
    fun a _ b _ ⟨i, k⟩ hout hne => ?_
  have heval (p : BitString n × BitString n) (j : Fin n) :
      urXorScalarFn hn g (emb p j) = (p.1 + g p.2) j := by
    simp [urXorScalarFn, emb, BitString.indexBits, Nat.mod_eq_of_lt j.isLt, Bool.add_eq_xor]
  have hdiff := hout trivial trivial (by simpa only [heval] using hne)
  obtain ⟨k₁ | k₂, rfl⟩ := finSumFinEquiv.surjective k
  · obtain ⟨k₀ | kidx, rfl⟩ := finSumFinEquiv.surjective k₁
    · simpa [emb, differsAt_iff] using hdiff
    · simp [emb, differsAt_iff] at hdiff
  · simpa [emb, differsAt_iff] using hdiff

end XORKRW

end Cslib.Communication
