/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant.Algebra
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant.CoreCircuit
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant.NLHardness
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Division-Free Berkowitz Determinant in `L`-Uniform `NC²` and `NL`-Hardness

Assembles Berkowitz's (1984) division-free Toeplitz determinant theorem, exact evaluation and
`O((log n)²)` depth for `berkowitzDetCircuit`, single-output `L`-uniform `NC²` circuit families for
all six canonical Boolean and signed integer determinant decision languages, and
`intMatDetZero ∈ DSPACE((log₂ n)²)` via Borodin's simulation, while re-exporting:

* `BerkowitzDeterminant.Algebra`: Samuelson–Berkowitz recurrences, Leibniz determinant bounds,
  two's-complement `ZMod (2 ^ W)` arithmetic, matrix decoders, and determinant languages.
* `BerkowitzDeterminant.CoreCircuit`: typed De Morgan circuit compiler (`berkCore`),
  shared `O((log n)²)` depth ceiling, and `Circuit.LinearSpaceCodeOn` certificate.
* `BerkowitzDeterminant.NLHardness`: layered DAG adjugate cofactor reduction
  `STCONᶜ ≤_L intMatDetZero` and `NL`-hardness of integer matrix singularity.

## References

* [S. J. Berkowitz, *On computing the determinant in small parallel time using a small number of
  processors*][Berkowitz1984]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Circuits.Boolean.Berkowitz

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Circuit
open Cslib.Complexity Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Berkowitz Toeplitz characteristic-polynomial and determinant theorems -/

/-- **Full Berkowitz Toeplitz product theorem**: for every `n × n` matrix `A` over a commutative
ring `K`, column `0` of `∏_{k = 0}^{n - 1} berkowitzMatrix A k` holds the coefficients of
`A.charpoly` in descending degree order (`i ↦ A.charpoly.coeff (n - i)`). -/
theorem berkowitz_prod_apply_zero {K : Type*} [CommRing K] {n : ℕ} :
    ∀ (A : Matrix (Fin n) (Fin n) K) (i : Fin (n + 1)),
      ((List.ofFn (berkowitzMatrix A)).prod) i 0 = (Matrix.charpoly A).coeff (n - i.val) := by
  induction n with
  | zero =>
    intro A i
    fin_cases i
    simp
  | succ m ih =>
    intro A i
    rw [berkowitz_prod_succ_apply_zero, samuelson_charpoly_coeff A (i := i.val) (by omega)]
    exact Finset.sum_congr rfl fun j _ => by rw [ih _ j]

/-- **Berkowitz (1984) Toeplitz Determinant Theorem** [Berkowitz1984]: over any commutative ring
`K`, the `(n, 0)` entry of `∏_{k = 0}^{n - 1} berkowitzMatrix A k` equals `(-1) ^ n * A.det`. -/
theorem berkowitz_prod_eq_charpoly {K : Type*} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ((List.ofFn (berkowitzMatrix A)).prod) ⟨n, Nat.lt_succ_self n⟩ 0 = (-1 : K) ^ n * A.det := by
  rw [berkowitz_prod_apply_zero, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
    ← mul_assoc, ← mul_pow]
  simp

/-! ### Input extenders and exact multi-output `berkowitzDetCircuit` -/

private def signedExtendSel (L n b W : ℕ) (hL : n * n * (b + 1) ≤ L) :
    Fin (n * n * W) → Fin L := fun idx =>
  let uvl := finProdFinEquiv.symm idx
  let uv := finProdFinEquiv.symm uvl.1
  ⟨(uv.1.val * n + uv.2.val) * (b + 1) + min uvl.2.val b,
    (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt (List.mul_add_lt_sq uv.1.isLt uv.2.isLt)
      ((Nat.min_le_right uvl.2.val b).trans_lt (Nat.lt_succ_self b))).trans_le hL⟩

private def signedExtendCircuit (L n b W : ℕ) (hL : n * n * (b + 1) ≤ L) :
    Circuit signature L (n * n * W) :=
  Circuit.wiring signature (signedExtendSel L n b W hL)

private theorem eval_signedExtendCircuit_block {L n b W : ℕ} (hL : n * n * (b + 1) ≤ L)
    (x : BitString L) (u v : Fin n) :
    BitString.block ((signedExtendCircuit L n b W hL).eval interpretation x)
        (finProdFinEquiv (u, v)) =
      fun l : Fin W => (List.ofFn x).getD ((u.val * n + v.val) * (b + 1) + min l.val b) false :=
  funext fun l => by
    have hlt : (u.val * n + v.val) * (b + 1) + min l.val b < L :=
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt (List.mul_add_lt_sq u.isLt v.isLt)
        ((Nat.min_le_right l.val b).trans_lt (Nat.lt_succ_self b))).trans_le hL
    simp only [BitString.block_apply, signedExtendCircuit, eval_wiring, Function.comp_apply,
      signedExtendSel, Equiv.symm_apply_apply, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]

@[local simp] private theorem size_signedExtendCircuit (L n b W : ℕ) (hL : n * n * (b + 1) ≤ L) :
    (signedExtendCircuit L n b W hL).size = 0 := by
  simp [signedExtendCircuit]

@[circuit_bound] private theorem depth_signedExtendCircuit_le (L n b W : ℕ)
    (hL : n * n * (b + 1) ≤ L) :
    (signedExtendCircuit L n b W hL).depth ≤ 0 := by
  simp [signedExtendCircuit]

private def boolExtendSel (L n W : ℕ) (hL : n * n ≤ L) : Fin (n * n * W) → Fin (L + 1) :=
  fun idx =>
    let uvl := finProdFinEquiv.symm idx
    let uv := finProdFinEquiv.symm uvl.1
    if uvl.2.val = 0 then
      Fin.castAdd 1 ⟨uv.1.val * n + uv.2.val, (List.mul_add_lt_sq uv.1.isLt uv.2.isLt).trans_le hL⟩
    else Fin.last L

private def boolExtendCircuit (L n W : ℕ) (hL : n * n ≤ L) : Circuit signature L (n * n * W) :=
  (Circuit.wiring signature (boolExtendSel L n W hL)).comp
    ((Circuit.id signature L).append (Circuit.oneGate (Op.const false) Fin.elim0))

private theorem eval_boolExtendCircuit_block {L n W : ℕ} (hL : n * n ≤ L)
    (x : BitString L) (u v : Fin n) :
    BitString.block ((boolExtendCircuit L n W hL).eval interpretation x)
        (finProdFinEquiv (u, v)) =
      if (List.ofFn x).getD (u.val * n + v.val) false then
        fun l : Fin W => decide (l.val = 0)
      else fun _ => false :=
  funext fun l => by
    have hlt : u.val * n + v.val < L := (List.mul_add_lt_sq u.isLt v.isLt).trans_le hL
    simp only [BitString.block_apply, boolExtendCircuit, boolExtendSel, Circuit.eval_comp,
      eval_wiring, Function.comp_apply, eval_append, Circuit.id, Equiv.symm_apply_apply,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
    by_cases hl : l.val = 0
    · simp only [hl, ↓reduceIte, Fin.append_left, Function.comp_apply, id_eq]
      cases x ⟨u.val * n + v.val, hlt⟩ <;> simp [hl]
    · simp only [hl, ↓reduceIte, show Fin.last L = Fin.natAdd L (0 : Fin 1) from rfl,
        Fin.append_right, eval_oneGate, interpretation]
      cases x ⟨u.val * n + v.val, hlt⟩ <;> simp [hl]

@[local simp] private theorem size_boolExtendCircuit (L n W : ℕ) (hL : n * n ≤ L) :
    (boolExtendCircuit L n W hL).size = 1 := by
  simp [boolExtendCircuit, Circuit.id]

@[circuit_bound] private theorem depth_boolExtendCircuit_le (L n W : ℕ) (hL : n * n ≤ L) :
    (boolExtendCircuit L n W hL).depth ≤ 1 := by
  circuit_bound [boolExtendCircuit, Circuit.id]

/-- **Multi-output division-free Berkowitz determinant circuit** [Berkowitz1984]: given `n × n`
`(b + 1)`-bit signed two's-complement inputs (`inLen = n * n * (b + 1)`), computes the exact
`detWordWidth n b`-bit two's-complement value of `A.det` in depth `O((log (n + b + 2))²)`.
(Exact evaluation and depth are proved below; no polynomial-size or `L`-uniformity theorem is
proved for `berkowitzDetCircuit` itself — `LogspaceUniformNC 2` uniformity is proved only for the
single-output decision languages `det = 0`, `det ≥ 0`, and `0/1` parity.) -/
def berkowitzDetCircuit (n b : ℕ) :
    Circuit signature (n * n * (b + 1)) (detWordWidth n b) :=
  (berkCore n (detWordWidth n b)).comp
    (signedExtendCircuit (n * n * (b + 1)) n b (detWordWidth n b) le_rfl)

/-- **Quadratic-logarithmic depth bound for `berkowitzDetCircuit`** [Berkowitz1984]:
there is an absolute constant `C` such that for all `n, b : ℕ`,
`(berkowitzDetCircuit n b).depth ≤ C * (Nat.log 2 (n + b + 2) + 1) ^ 2`. -/
theorem depth_berkowitzDetCircuit_le :
    ∃ C : ℕ, ∀ n b : ℕ,
      (berkowitzDetCircuit n b).depth ≤ C * (Nat.log 2 (n + b + 2) + 1) ^ 2 := by
  refine ⟨1000 * (Nat.size 6 + 4), fun n b => ?_⟩
  have hW : detWordWidth n b ≤ 1 * (n + b + 2 + 1) ^ 2 + 1 := by
    have := Nat.size_le_self (n + 1)
    dsimp only [detWordWidth]
    nlinarith
  have hd : (berkowitzDetCircuit n b).depth ≤ (berkCore n (detWordWidth n b)).depth := by
    circuit_bound [berkowitzDetCircuit]
  exact (hd.trans (depth_berkCore_le n (detWordWidth n b))).trans <|
    (by omega : _ ≤ _).trans (berkDepth_le_log_sq (d := n) (Kw := 1) (by omega) hW)

private theorem twoComplementVal_eval_berkCore {n b : ℕ} {A_int : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ u v : Fin n, |A_int u v| ≤ (2 ^ b : ℕ))
    {v : BitString (n * n * detWordWidth n b)}
    (hv : ∀ u v' : Fin n,
      ((BitString.equivFin (detWordWidth n b)
          (BitString.block v (finProdFinEquiv (u, v'))) : ℕ) :
        ZMod (2 ^ detWordWidth n b)) = (A_int u v' : ZMod (2 ^ detWordWidth n b))) :
    twoComplementVal ((berkCore n (detWordWidth n b)).eval interpretation v) = A_int.det := by
  have hW : 1 ≤ detWordWidth n b := by grind
  have hdet := eval_berkCore_eq_toeplitz (n := n) hW v
    (A_int.map (Int.castRingHom (ZMod (2 ^ detWordWidth n b))))
    (fun u v' => by simpa only [Matrix.map_apply, Int.coe_castRingHom] using hv u v')
  rw [berkowitz_prod_eq_charpoly, ← mul_assoc, ← mul_pow,
    show (-1 : ZMod (2 ^ detWordWidth n b)) * -1 = 1 by ring, one_pow, one_mul,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  exact twoComplementVal_eq_of_zmod_eq hW (abs_det_lt_two_pow_detWordWidth hA)
    (by simpa only [Int.coe_castRingHom] using hdet)

private theorem eval_berkCore_signedMat {L n b : ℕ} (hL : n * n * (b + 1) ≤ L) (x : BitString L) :
    twoComplementVal (((berkCore n (detWordWidth n b)).comp
        (signedExtendCircuit L n b (detWordWidth n b) hL)).eval interpretation x) =
      (decodeSignedMat n b (List.ofFn x)).det := by
  rw [Circuit.eval_comp]
  refine twoComplementVal_eval_berkCore (fun u v => ?_) (fun u v => ?_)
  · have ⟨hlo, hhi⟩ := signedVal_bounds
      (fun l => (List.ofFn x).getD ((u.val * n + v.val) * (b + 1) + l) false) (Nat.succ_pos b)
    simp only [decodeSignedMat_apply, abs_le, Nat.cast_pow, Nat.cast_ofNat] at hlo hhi ⊢
    exact ⟨hlo, hhi.le⟩
  · rw [eval_signedExtendCircuit_block hL x u v, decodeSignedMat_apply]
    exact equivFin_signExt_zmod
      (fun l => (List.ofFn x).getD ((u.val * n + v.val) * (b + 1) + l) false)
      (succ_le_detWordWidth (Nat.pos_of_ne_zero (Fin.pos u).ne') b)

private theorem eval_berkCore_boolMat {L n b : ℕ} (hL : n * n ≤ L) (x : BitString L) :
    twoComplementVal (((berkCore n (detWordWidth n b)).comp
        (boolExtendCircuit L n (detWordWidth n b) hL)).eval interpretation x) =
      (decodeBoolMat n (List.ofFn x)).det := by
  rw [Circuit.eval_comp]
  refine twoComplementVal_eval_berkCore
    (fun _ _ => by
      simp only [decodeBoolMat_apply]
      split_ifs
      · rw [abs_one]
        exact_mod_cast Nat.one_le_two_pow (n := b)
      · simp)
    (fun u v => ?_)
  rw [eval_boolExtendCircuit_block hL x u v, decodeBoolMat_apply]
  cases (List.ofFn x).getD (u.val * n + v.val) false
  · simp [BitString.val_equivFin_false]
  · simpa using equivFin_one_zmod (W := detWordWidth n b) (by grind)

/-- **Exact evaluation of `berkowitzDetCircuit`** [Berkowitz1984]: on every input bitstring
`x : BitString (n * n * (b + 1))`, the signed two's-complement value of the circuit output equals
`(decodeSignedMat n b (List.ofFn x)).det` over `ℤ`. -/
theorem eval_berkowitzDetCircuit_eq (n b : ℕ) (x : BitString (n * n * (b + 1))) :
    twoComplementVal ((berkowitzDetCircuit n b).eval interpretation x) =
      (decodeSignedMat n b (List.ofFn x)).det :=
  eval_berkCore_signedMat le_rfl x

/-! ### Output predicate circuits and `intMatDim` space certificate -/

private theorem lscConstGate {P : ℕ → Prop} (b : Bool) :
    LinearSpaceCodeOn (σ := signature) (n := fun L => L) P
      (fun _ _ => Circuit.oneGate (Op.const b) Fin.elim0) encNat encOp :=
  LinearSpaceCodeOn.oneGate (σ := signature) (Op.const b) (fun _ _ => Fin.elim0)
    (of_inO ComputableInDegree.id'.inO_one) Fin.elim0 (fun j => j.elim0) (fun _ _ j => j.elim0)

private def isZeroCircuit (W : ℕ) : Circuit signature W 1 :=
  (Circuit.oneGate Op.not ![0]).comp
    (Circuit.balanced (Circuit.oneGate Op.or ![0, 1])
      (Circuit.oneGate (Op.const false) Fin.elim0)
      (List.ofFn fun i : Fin W => Circuit.wiring signature fun _ : Fin 1 => i))

private theorem eval_isZeroCircuit {W : ℕ} (v : BitString W) :
    (isZeroCircuit W).eval interpretation v 0 = true ↔ ∀ i : Fin W, v i = false := by
  have hor : (Circuit.balanced (Circuit.oneGate Op.or ![0, 1])
      (Circuit.oneGate (Op.const false) Fin.elim0)
      (List.ofFn fun i : Fin W => Circuit.wiring signature fun _ : Fin 1 => i)).eval
        interpretation v 0 =
      (List.ofFn fun i : Fin W => Circuit.wiring signature fun _ : Fin 1 => i).any
        (fun C => C.eval interpretation v 0) := by
    rw [Circuit.eval_balanced]
    exact List.balancedFold_induction
      (p := fun (cs : List (Circuit signature W 1)) (u : BitString 1) =>
        u 0 = cs.any fun C => C.eval interpretation v 0)
      (by simp [interpretation]) (fun _ => by simp)
      (fun _ _ _ _ _ _ hu hv => by
        simp [interpretation, Fin.append, Fin.addCases, hu, hv, List.any_append]) _
  simp only [isZeroCircuit, Circuit.eval_comp, eval_oneGate, interpretation, Matrix.cons_val_zero,
    hor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_ofFn,
    exists_exists_eq_and, eval_wiring, not_exists]
  rfl

@[circuit_bound] private theorem depth_isZeroCircuit_le (W : ℕ) :
    (isZeroCircuit W).depth ≤ Nat.clog 2 W + 2 := by
  have hbal := depth_balanced_le (Circuit.oneGate Op.or ![0, 1])
    (Circuit.oneGate (Op.const false) Fin.elim0)
    (l := List.ofFn fun i : Fin W => Circuit.wiring signature fun _ : Fin 1 => i) (D := 1)
    (fun _ hC => (List.mem_ofFn.mp hC).elim fun _ h => h ▸ by simp) (fun _ => by rw [depth_oneGate])
  simp only [List.length_ofFn, depth_oneGate, one_mul] at hbal
  circuit_bound [isZeroCircuit]

@[circuit_bound] private theorem size_isZeroCircuit_le (W : ℕ) :
    (isZeroCircuit W).size ≤ W + 2 := by
  have hbal := size_balanced_le (Circuit.oneGate Op.or ![0, 1])
    (Circuit.oneGate (Op.const false) Fin.elim0)
    (List.ofFn fun i : Fin W => Circuit.wiring signature fun _ : Fin 1 => i)
  simp only [List.map_ofFn, Function.comp_def, size_wiring, List.sum_ofFn, Finset.sum_const_zero,
    List.length_ofFn, size_oneGate, mul_one] at hbal
  circuit_bound [isZeroCircuit]

private theorem linearSpaceCode_isZeroCircuit : LinearSpaceCode isZeroCircuit encNat encOp :=
  LinearSpaceCodeOn.comp arity_le_two
    (LinearSpaceCodeOn.oneGate (σ := signature) Op.not (fun _ _ => ![0]) (budget_const 1)
      ![fun _ => 0] (fun j => Fin.eq_zero j ▸ budget_const 0)
      (fun _ _ j => by simp [Fin.eq_zero j]))
    (LinearSpaceCodeOn.balanced arity_le_two (of_inO ComputableInDegree.id'.inO_one)
      (LinearSpaceCodeOn.oneGate (σ := signature) Op.or (fun _ _ => ![0, 1]) (budget_const 2)
        ![fun _ => 0, fun _ => 1]
        (fun j => by fin_cases j <;> exact budget_const _)
        (fun _ _ j => by fin_cases j <;> rfl))
      (lscConstGate false)
      (LinearSpaceCodeOn.wiring (σ := signature) (enc := encProd encNat encNat) (encOp := encOp)
        (P := fun p : ℕ × ℕ => True ∧ p.2 < p.1) (fun p h _ => ⟨p.2, h.2⟩) (fst _ _)
        (budget_const 1) (fun q => q.1.2) (by space) (fun _ _ _ => rfl))
      (fun _ _ _ _ => rfl) (fun _ _ => GateOutputs.oneGate _ _))

private def detPred : Fin 3 → ℤ → Prop
  | 0 => (· = 0)
  | 1 => (0 ≤ ·)
  | 2 => (· % 2 ≠ 0)

private def predCircuit (mode : Fin 3) (W : ℕ) (hW : 1 ≤ W) : Circuit signature W 1 :=
  match mode with
  | 0 => isZeroCircuit W
  | 1 => Circuit.oneGate Op.not ![⟨W - 1, by omega⟩]
  | 2 => Circuit.wiring signature fun _ : Fin 1 => ⟨0, by omega⟩

private theorem size_predCircuit_le (mode : Fin 3) (W : ℕ) (hW : 1 ≤ W) :
    (predCircuit mode W hW).size ≤ W + 2 := by
  fin_cases mode <;> circuit_bound [predCircuit]

@[circuit_bound] private theorem depth_predCircuit_le (mode : Fin 3) (W : ℕ) (hW : 1 ≤ W) :
    (predCircuit mode W hW).depth ≤ Nat.clog 2 W + 2 := by
  fin_cases mode <;> circuit_bound [predCircuit]

private theorem eval_predCircuit (mode : Fin 3) {W : ℕ} (hW : 1 ≤ W) (v : BitString W) :
    (predCircuit mode W hW).eval interpretation v 0 = true ↔ detPred mode (twoComplementVal v) := by
  fin_cases mode
  · simp only [predCircuit, detPred, eval_isZeroCircuit, twoComplementVal,
      signedVal_eq_zero_iff _ hW]
    exact ⟨fun h l hl => by simp [hl, h ⟨l, hl⟩], fun h i => by simpa [i.isLt] using h i.val i.isLt⟩
  · simp only [predCircuit, detPred, eval_oneGate, interpretation, Matrix.cons_val_zero,
      Bool.not_eq_true', twoComplementVal, signedVal_nonneg_iff _ hW,
      show W - 1 < W by omega, ↓reduceDIte]
  · simp only [predCircuit, detPred, eval_wiring, twoComplementVal,
      signedVal_mod_two_ne_zero_iff _ hW, show 0 < W by omega, ↓reduceDIte]
    rfl

private theorem linearSpaceCodeOn_predCircuit (mode : Fin 3) :
    LinearSpaceCodeOn (fun W : ℕ => 1 ≤ W) (fun W hW => predCircuit mode W hW) encNat encOp := by
  fin_cases mode
  · exact linearSpaceCode_isZeroCircuit.mono fun _ _ => trivial
  · exact LinearSpaceCodeOn.oneGate (σ := signature) Op.not (fun W hW => ![⟨W - 1, by omega⟩])
      (of_inO ComputableInDegree.id'.inO_one) ![fun W => W - 1]
      (fun j => Fin.eq_zero j ▸ (by space : ComputableInSpaceWithOutput (fun W => W - 1)
        encNat encNat fun L => (encNat L).length))
      (fun _ _ j => by simp [Fin.eq_zero j])
  · exact LinearSpaceCodeOn.wiring (fun W hW _ => ⟨0, by omega⟩)
      (of_inO ComputableInDegree.id'.inO_one) (budget_const 1) (fun _ => 0) (budget_const 0)
      (fun _ _ _ => rfl)

private theorem intMatDim_inSpace :
    ComputableInSpaceWithOutput intMatDim encNat encNat (fun L => (encNat L).length) := by
  let test : ℕ × ℕ → Bool := fun p => decide ((p.1 + 1) * (p.1 + 1) * (p.1 + 2) ≤ p.2)
  have htest : ComputableInSpaceWithOutput test (encProd encNat encNat) encBool
      (fun p => (encNat p.1).length + (encNat p.2).length) :=
    (by space : ComputableInSpaceWithOutput test (encProd encNat encNat) encBool
      fun p => (encProd encNat encNat p).length).weaken (.of_le_linear 2 2 fun p => by enc_len)
  exact ((countWith (of_inO (ComputableInOWithOutput.of_eq (f := _root_.id) fun _ => rfl))
      htest).weaken (.of_le_linear 2 0 fun L => by
        have := Nat.log2_le_self (encNat L).length
        omega)).of_enc_eq fun _ => rfl

/-! ### Unified `L`-uniform `NC²` slice circuit builder -/

private theorem pos_of_sq_mul_eq {d s L : ℕ} (hL : 0 < L) (heq : d * d * s = L) : 1 ≤ d :=
  Nat.pos_of_ne_zero fun h => hL.ne' (by simpa [h] using heq.symm)

private theorem linearSpaceCodeOn_signedExtendCircuit {P : ℕ → Prop} {dim bitW width : ℕ → ℕ}
    (hL : ∀ L, P L → dim L * dim L * (bitW L + 1) ≤ L)
    (hdim : ComputableInSpaceWithOutput dim encNat encNat fun L => (encNat L).length)
    (hbitW : ComputableInSpaceWithOutput bitW encNat encNat fun L => (encNat L).length)
    (hW : ComputableInSpaceWithOutput width encNat encNat fun L => (encNat L).length) :
    LinearSpaceCodeOn P
      (fun L h => signedExtendCircuit L (dim L) (bitW L) (width L) (hL L h)) encNat encOp :=
  LinearSpaceCodeOn.wiring (σ := signature) (enc := encNat) (encOp := encOp)
    (fun L h => signedExtendSel L (dim L) (bitW L) (width L) (hL L h))
    (of_inO ComputableInDegree.id'.inO_one) (by space)
    (fun q =>
      let uv := q.2 / width q.1
      (uv / dim q.1 * dim q.1 + uv % dim q.1) * (bitW q.1 + 1) + min (q.2 % width q.1) (bitW q.1))
    (by space)
    fun _ _ _ => by
      simp only [signedExtendSel, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]

private theorem linearSpaceCodeOn_boolExtendCircuit {P : ℕ → Prop} {dim width : ℕ → ℕ}
    (hL : ∀ L, P L → dim L * dim L ≤ L)
    (hdim : ComputableInSpaceWithOutput dim encNat encNat fun L => (encNat L).length)
    (hW : ComputableInSpaceWithOutput width encNat encNat fun L => (encNat L).length) :
    LinearSpaceCodeOn P
      (fun L h => boolExtendCircuit L (dim L) (width L) (hL L h)) encNat encOp :=
  LinearSpaceCodeOn.comp arity_le_two
    (LinearSpaceCodeOn.wiring (σ := signature) (enc := encNat) (encOp := encOp) (P := P)
      (fun L h => boolExtendSel L (dim L) (width L) (hL L h)) (by space) (by space)
      (fun q =>
        let uv := q.2 / width q.1
        if q.2 % width q.1 = 0 then uv / dim q.1 * dim q.1 + uv % dim q.1 else q.1)
      (by space)
      fun _ _ _ => by
        simp only [boolExtendSel, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
        split_ifs
        · simp only [Fin.val_castAdd]
        · simp only [Fin.val_last])
    (LinearSpaceCodeOn.append arity_le_two
      (LinearSpaceCodeOn.id (of_inO ComputableInDegree.id'.inO_one)) (lscConstGate false))

private def berkSliceInput (isBool : Bool) (L n b W : ℕ)
    (hL : n * n * (if isBool then 1 else b + 1) = L) : Circuit signature L (n * n * W) :=
  match isBool, hL with
  | true, hL => boolExtendCircuit L n W (by simp only [↓reduceIte, Nat.mul_one] at hL; omega)
  | false, hL => signedExtendCircuit L n b W
      (by simp only [Bool.false_eq_true, ↓reduceIte] at hL; omega)

private theorem size_berkSliceInput_le (isBool : Bool) (L n b W : ℕ)
    (hL : n * n * (if isBool then 1 else b + 1) = L) :
    (berkSliceInput isBool L n b W hL).size ≤ 1 := by
  cases isBool <;> simp [berkSliceInput]

@[circuit_bound] private theorem depth_berkSliceInput_le (isBool : Bool) (L n b W : ℕ)
    (hL : n * n * (if isBool then 1 else b + 1) = L) :
    (berkSliceInput isBool L n b W hL).depth ≤ 1 := by
  cases isBool <;> circuit_bound [berkSliceInput]

private def berkSliceCircuit (dim bitW : ℕ → ℕ) (isBool : Bool) (mode : Fin 3) (L : ℕ) :
    Circuit signature L 1 :=
  let s := if isBool then 1 else bitW L + 1
  if hv : 0 < L ∧ dim L * dim L * s = L then
    let W := detWordWidth (dim L) (bitW L)
    (predCircuit mode W (by grind)).comp
      ((berkCore (dim L) W).comp (berkSliceInput isBool L (dim L) (bitW L) W hv.2))
  else
    Circuit.oneGate (Op.const (if L = 0 then decide (mode ≠ 0) else false)) Fin.elim0

private theorem linearSpaceCode_berkSliceCircuit (dim bitW : ℕ → ℕ) (isBool : Bool) (mode : Fin 3)
    (hdim_sp : ComputableInSpaceWithOutput dim encNat encNat fun L => (encNat L).length)
    (hbitW_sp : ComputableInSpaceWithOutput bitW encNat encNat fun L => (encNat L).length) :
    LinearSpaceCode (berkSliceCircuit dim bitW isBool mode) encNat encOp := by
  let stride (L : ℕ) : ℕ := if isBool then 1 else bitW L + 1
  let width (L : ℕ) : ℕ := detWordWidth (dim L) (bitW L)
  let valid (L : ℕ) : Bool := decide (0 < L ∧ dim L * dim L * stride L = L)
  have hW_sp : ComputableInSpaceWithOutput width encNat encNat fun L => (encNat L).length := by
    space [width, detWordWidth]
  have hval_sp : ComputableInSpaceWithOutput valid encNat encBool fun L => (encNat L).length := by
    cases isBool <;> space [valid, stride]
  have hinp : LinearSpaceCodeOn (fun L => True ∧ valid L = true)
      (fun L h => berkSliceInput isBool L (dim L) (bitW L) (width L) (of_decide_eq_true h.2).2)
      encNat encOp := by
    cases isBool
    · exact linearSpaceCodeOn_signedExtendCircuit
        (fun _ h => by simpa [stride] using (of_decide_eq_true h.2).2.le) hdim_sp hbitW_sp hW_sp
    · exact linearSpaceCodeOn_boolExtendCircuit
        (fun _ h => by simpa [stride] using (of_decide_eq_true h.2).2.le) hdim_sp hW_sp
  have hpos := LinearSpaceCodeOn.comp arity_le_two
    ((linearSpaceCodeOn_predCircuit mode).comp_param hW_sp fun _ _ => by grind)
    (LinearSpaceCodeOn.comp arity_le_two
      (linearSpaceCode_berkCore.comp_param (budget_prod hdim_sp hW_sp) (fun _ _ => trivial)) hinp)
  have hneg : LinearSpaceCodeOn (σ := signature) (n := fun L => L)
      (fun L => True ∧ valid L = false)
      (fun L _ => Circuit.oneGate (Op.const (if L = 0 then decide (mode ≠ 0) else false)) Fin.elim0)
      encNat encOp :=
    (LinearSpaceCodeOn.dite (P := fun L => True ∧ valid L = false)
      (by space : ComputableInSpaceWithOutput (fun L : ℕ => decide (L = 0)) encNat encBool
        fun L => (encNat L).length)
      (lscConstGate (decide (mode ≠ 0)))
      (lscConstGate false)).of_code_eq
      fun L _ => by
        by_cases h0 : L = 0
        · rw [ite_eq_left h0, dite_eq_left (decide_eq_true h0)]
        · rw [ite_eq_right h0, dite_eq_right (by simp [h0])]
  refine (LinearSpaceCodeOn.dite hval_sp hpos hneg).of_code_eq fun L _ => ?_
  dsimp only [berkSliceCircuit, valid, stride, width]
  by_cases hv : 0 < L ∧ dim L * dim L * (if isBool then 1 else bitW L + 1) = L <;>
    simp [hv]

private theorem polySize_berkSliceCircuit (dim bitW : ℕ → ℕ) (isBool : Bool) (mode : Fin 3)
    {Kw : ℕ} (hdim_le : ∀ L, dim L ≤ L + 1)
    (hKw : ∀ L, detWordWidth (dim L) (bitW L) ≤ Kw * (L + 1) ^ 2 + Kw) :
    PolynomiallyBounded fun L => (berkSliceCircuit dim bitW isBool mode L).size := by
  refine (by fun_prop : PolynomiallyBounded fun L =>
      (510 * 64 * (2 * Kw + 2) ^ 2 + 10) * (L + 1) ^ 10).mono_of_le fun L => ?_
  dsimp only [berkSliceCircuit]
  by_cases hv : 0 < L ∧ dim L * dim L * (if isBool then 1 else bitW L + 1) = L
  · rw [dite_eq_left hv]
    set W := detWordWidth (dim L) (bitW L)
    have hW1 : 1 ≤ W := by grind
    have hcore := size_berkCore_le (pos_of_sq_mul_eq hv.1 hv.2) hW1
    have hpred := size_predCircuit_le mode W hW1
    have hinp := size_berkSliceInput_le isBool L (dim L) (bitW L) W hv.2
    have hW_le : W ≤ (2 * Kw + 2) * (L + 1) ^ 2 := by
      have := hKw L
      have := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
      nlinarith
    have hpow := Nat.mul_le_mul
      (Nat.pow_le_pow_left (show dim L + 1 ≤ 2 * (L + 1) by have := hdim_le L; omega) 6)
      (Nat.pow_le_pow_left hW_le 2)
    have : W ≤ W ^ 2 := Nat.le_self_pow (by decide) _
    have : 1 ≤ (dim L + 1) ^ 6 := Nat.one_le_pow 6 _ (Nat.succ_pos _)
    have : 1 ≤ (L + 1) ^ 10 := Nat.one_le_pow 10 _ (Nat.succ_pos L)
    simp only [size_comp]
    nlinarith [show (2 * (L + 1)) ^ 6 * ((2 * Kw + 2) * (L + 1) ^ 2) ^ 2 =
      64 * (2 * Kw + 2) ^ 2 * (L + 1) ^ 10 by ring]
  · rw [dite_eq_right hv, size_oneGate]
    exact (Nat.one_le_pow 10 _ (Nat.succ_pos L)).trans (Nat.le_mul_of_pos_left _ (by omega))

private theorem berkLang_mem_LogspaceUniformNC_two
    (Lang : Language Bool) (dim bitW : ℕ → ℕ) (isBool : Bool) (mode : Fin 3)
    (hLang : ∀ w : List Bool, w ∈ Lang ↔
      let n := dim w.length
      let s := if isBool then 1 else bitW w.length + 1
      n * n * s = w.length ∧
      detPred mode
        (if isBool then (decodeBoolMat n w).det else (decodeSignedMat n (bitW w.length) w).det))
    (hdim0 : dim 0 = 0) (hdim_le : ∀ L, dim L ≤ L + 1) (hbitW_le : ∃ B : ℕ, ∀ L, bitW L ≤ L + B)
    (hdim_sp : ComputableInSpaceWithOutput dim encNat encNat fun L => (encNat L).length)
    (hbitW_sp : ComputableInSpaceWithOutput bitW encNat encNat fun L => (encNat L).length) :
    Lang ∈ LogspaceUniformNC 2 := by
  obtain ⟨Bw, hBw⟩ := hbitW_le
  have hKw : ∀ L, detWordWidth (dim L) (bitW L) ≤ (Bw + 4) * (L + 1) ^ 2 + (Bw + 4) := fun L => by
    have := hdim_le L
    have := hBw L
    have : Nat.size (dim L + 1) ≤ L + 2 := (Nat.size_le_self _).trans (by omega)
    have : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) _
    dsimp only [detWordWidth]
    nlinarith
  refine ⟨berkSliceCircuit dim bitW isBool mode,
    LinearSpaceCode.computableInLogSpace
      (linearSpaceCode_berkSliceCircuit dim bitW isBool mode hdim_sp hbitW_sp)
      (polySize_berkSliceCircuit dim bitW isBool mode hdim_le hKw),
    1000 * (Nat.size (2 * (Bw + 4) + 4) + 4), fun L => ⟨fun x => ?_, ?_⟩⟩
  · funext j
    fin_cases j
    change (berkSliceCircuit dim bitW isBool mode L).eval interpretation x 0 = Lang.slice L x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    have hmem : List.ofFn x ∈ Lang ↔
        dim L * dim L * (if isBool then 1 else bitW L + 1) = L ∧
        detPred mode (if isBool then (decodeBoolMat (dim L) (List.ofFn x)).det
           else (decodeSignedMat (dim L) (bitW L) (List.ofFn x)).det) := by
      generalize hw : List.ofFn x = w
      exact (hw ▸ List.length_ofFn : w.length = L) ▸ hLang w
    dsimp only [berkSliceCircuit]
    by_cases hv : 0 < L ∧ dim L * dim L * (if isBool then 1 else bitW L + 1) = L
    · rw [dite_eq_left hv, Circuit.eval_comp, eval_predCircuit mode (by grind), hmem]
      simp only [hv.2, true_and]
      cases isBool with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, berkSliceInput, eval_berkCore_signedMat]
      | true =>
        simp only [↓reduceIte, berkSliceInput, eval_berkCore_boolMat]
    · rw [dite_eq_right hv, eval_oneGate]
      simp only [not_and_or, not_lt, Nat.le_zero] at hv
      rcases hv with rfl | hne
      · have : IsEmpty (Fin (dim 0)) := hdim0.symm ▸ (inferInstance : IsEmpty (Fin 0))
        have h1 : detPred mode 1 ↔ decide (mode ≠ 0) = true := by fin_cases mode <;> simp [detPred]
        simp only [↓reduceIte, interpretation, hmem, hdim0, Nat.zero_mul, true_and,
          Matrix.det_isEmpty, ite_self, h1]
      · have hL0 : L ≠ 0 := fun h => hne (by simp [h, hdim0])
        simp only [hL0, ↓reduceIte, interpretation, Bool.false_eq_true, false_iff, hmem]
        exact fun hm => hne hm.1
  · dsimp only [berkSliceCircuit]
    by_cases hv : 0 < L ∧ dim L * dim L * (if isBool then 1 else bitW L + 1) = L
    · rw [dite_eq_left hv]
      exact (by circuit_bound : _ ≤ _).trans (berkDepth_le_log_sq (hdim_le L) (hKw L))
    · rw [dite_eq_right hv, depth_oneGate]
      exact (Nat.one_le_pow 2 _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _)))

/-! ### `L`-uniform `NC²` membership for the six canonical determinant languages -/

private theorem boolMatDet_mem_NC2 (mode : Fin 3) :
    ({w | Nat.sqrt w.length * Nat.sqrt w.length = w.length ∧
      detPred mode (decodeBoolMat (Nat.sqrt w.length) w).det} : Language Bool) ∈
      LogspaceUniformNC 2 :=
  berkLang_mem_LogspaceUniformNC_two _ Nat.sqrt (fun _ => 1) true mode
    (fun _ => by
      simp only [↓reduceIte, Nat.mul_one]
      exact Iff.rfl)
    Nat.sqrt_zero (fun L => (Nat.sqrt_le_self L).trans (Nat.le_succ L))
    ⟨1, fun _ => Nat.le_add_left 1 _⟩ natSqrt (budget_const 1)

private theorem signedMatDet_mem_NC2 (b : ℕ) (mode : Fin 3) :
    ({w | let n := Nat.sqrt (w.length / (b + 1))
      n * n * (b + 1) = w.length ∧ detPred mode (decodeSignedMat n b w).det} : Language Bool) ∈
      LogspaceUniformNC 2 :=
  berkLang_mem_LogspaceUniformNC_two _ (fun L => Nat.sqrt (L / (b + 1))) (fun _ => b) false mode
    (fun _ => Iff.rfl) (by simp)
    (fun _ => ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)).trans (Nat.le_succ _))
    ⟨b, fun _ => Nat.le_add_left b _⟩
    (budget_comp_linear natSqrt (budget_natDiv (of_inO ComputableInDegree.id'.inO_one)
      (budget_const (b + 1))))
    (budget_const b)

private theorem intMatDet_mem_NC2 (mode : Fin 3) :
    ({w | let n := intMatDim w.length
      n * n * (n + 1) = w.length ∧ detPred mode (decodeSignedMat n n w).det} : Language Bool) ∈
      LogspaceUniformNC 2 :=
  berkLang_mem_LogspaceUniformNC_two _ intMatDim intMatDim false mode (fun _ => Iff.rfl) rfl
    intMatDim_le_succ ⟨1, intMatDim_le_succ⟩ intMatDim_inSpace intMatDim_inSpace

/-- **Boolean `{0, 1}` matrix singularity lies in `L`-uniform `NC²`** [Berkowitz1984]. -/
theorem boolMatDetZero_mem_LogspaceUniformNC_two : boolMatDetZero ∈ LogspaceUniformNC 2 :=
  boolMatDet_mem_NC2 0

/-- **Boolean `{0, 1}` matrix determinant parity lies in `L`-uniform `NC²`** [Berkowitz1984]. -/
theorem boolMatDetOdd_mem_LogspaceUniformNC_two : boolMatDetOdd ∈ LogspaceUniformNC 2 :=
  boolMatDet_mem_NC2 2

/-- **Fixed-width `b`-bit signed integer matrix singularity lies in `L`-uniform `NC²`**
[Berkowitz1984]. -/
theorem signedMatDetZero_mem_LogspaceUniformNC_two (b : ℕ) :
    signedMatDetZero b ∈ LogspaceUniformNC 2 :=
  signedMatDet_mem_NC2 b 0

/-- **Fixed-width `b`-bit signed integer matrix determinant sign lies in `L`-uniform `NC²`**
[Berkowitz1984]. -/
theorem signedMatDetNonneg_mem_LogspaceUniformNC_two (b : ℕ) :
    signedMatDetNonneg b ∈ LogspaceUniformNC 2 :=
  signedMatDet_mem_NC2 b 1

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix singularity lies in
`L`-uniform `NC²`** [Berkowitz1984]. -/
theorem intMatDetZero_mem_LogspaceUniformNC_two : intMatDetZero ∈ LogspaceUniformNC 2 :=
  intMatDet_mem_NC2 0

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix determinant sign lies in
`L`-uniform `NC²`** [Berkowitz1984]. -/
theorem intMatDetNonneg_mem_LogspaceUniformNC_two : intMatDetNonneg ∈ LogspaceUniformNC 2 :=
  intMatDet_mem_NC2 1

/-- **Signed integer matrix singularity lies in `DSPACE((log₂ n)²)`** (Borodin simulation). -/
theorem intMatDetZero_mem_DSPACE_log2_sq :
    (intMatDetZero : Set (List Bool)) ∈ DSPACE encBits (fun n => Nat.log2 n ^ 2) :=
  LogspaceUniformNC_subset_DSPACE_log2_pow (by decide : 1 ≤ 2)
    intMatDetZero_mem_LogspaceUniformNC_two

end Cslib.Circuits.Boolean.Berkowitz
