/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.MatrixPowerIP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Interactive.GKR.LinePoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration

/-!
# Doubly-efficient deterministic honest prover for repeated matrix squaring

This module constructs a computable, division-free, deterministic honest prover
(`MatrixPower.honestReply`, `MatrixPower.honestProver`) for the repeated-squaring word verifier
`MatrixPower.wordVerifier`:

1. **Repeated matrix squaring modulo `p`.** Given a family `F : MatrixPower.Family I`, the prover
   evaluates `F.evalBase` on all Boolean points `(binaryWord m i, binaryWord m j)` to tabulate
   `M₀ mod p` in row-major order, then repeatedly squares the `2 ^ m × 2 ^ m` matrix table
   `t - 1 - ℓ` times modulo `p`.
2. **Division-free sumcheck and line polynomials.** From the level matrix `N = M ^ 2 ^ (t - 1 - ℓ)`,
   the prover tabulates `Ñ(u, c)` and `Ñ(c, v)` over `c ∈ {0, 1} ^ m`, computes the three
   coefficients of `Sumcheck.roundPoly (summandAt N (u, v)) r` without field division, and
   computes the `2 * m + 1` coefficients of `restrictLine left right (table N)` by multiplying
   `2 * m` linear factors modulo `p`.
3. **Perfect completeness and `2 ^ O(m)` native runtime.** `MatrixPower.honestProver` achieves
   `acceptProb = 1` on every true claim (`MatrixPower.acceptProb_wordVerifier_honestReply`). Under
   the exact same `F.IsPolyTime encI` efficiency hypothesis used by the verifier, each reply is
   computable in native multi-tape `ComputableInOWithOutput` time and space
   `C * 2 ^ (D * F.dim a.index) * (|encReplyInput| + 1) ^ D`
   (`MatrixPower.exists_computableInO_honestReply`), meaning each reply runs in native multi-tape
   time `c * (time + 1)` for an existential constant `c`, and total prover work summed with the
   per-round `+ 1` across all rounds of any interaction satisfies
   `∑ k, (time ... + 1) ≤ C_tot * 2 ^ (D_tot * F.dim a.index) * (|encInstance| + 1) ^ D_tot`, so
   total TM runtime is at most `c` times this bound
   (`MatrixPower.exists_proverTime_honestReply`, `MatrixPower.exists_doublyEfficient_wordVerifier`).

These results are original intermediate steps towards interactive proofs for bounded-space
computation (#892); the bounded-space theorem itself is not claimed here.

## Main definitions

* `Cslib.Interactive.GKR.MatrixPower.honestReply`: the computable deterministic honest prover reply.
* `Cslib.Interactive.GKR.MatrixPower.honestProver`: the deterministic `Prover.ofHistoryFun` prover.

## Main results

* `Cslib.Interactive.GKR.MatrixPower.length_honestReply_le`: unconditional reply-length bound.
* `Cslib.Interactive.GKR.MatrixPower.honestReply_sumcheck_spec`,
  `Cslib.Interactive.GKR.MatrixPower.honestReply_line_spec`: exact polynomial specifications of
  `honestReply` on active sumcheck and line-step requests.
* `Cslib.Interactive.GKR.MatrixPower.acceptProb_wordVerifier_honestReply`: perfect completeness.
* `Cslib.Interactive.GKR.MatrixPower.support_run_wordVerifier_honestProver_bounds`: transcript and
  message-length bounds on every interaction.
* `Cslib.Interactive.GKR.MatrixPower.exists_computableInO_honestReply`: `2 ^ O(m)` per-message
  native multi-tape `ComputableInOWithOutput` time and space bound.
* `Cslib.Interactive.GKR.MatrixPower.exists_proverTime_honestReply`: combined completeness,
  per-message, and total-interaction prover runtime certificate.
* `Cslib.Interactive.GKR.MatrixPower.exists_doublyEfficient_wordVerifier`: full doubly-efficient
  repeated-squaring protocol (poly-time verifier, `2 ^ O(m)`-time honest prover, completeness `1`,
  and soundness `≤ 1 / 4`).

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022]
-/

public section

namespace Cslib.Interactive.GKR.MatrixPower

open MvPolynomial Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity
  Turing.MultiTapeTM
open Cslib.Complexity.Interaction (History encReplyInput)
open scoped ENNReal

variable {I : Type}

/-! ### Computable modular matrix powering and polynomial coefficients -/

/-- Tabulate the base matrix `F.matrix ι mod max p 1` in row-major order as a list of length
`N * N`, querying `F.evalBase` on Boolean points `(binaryWord m i, binaryWord m j)`. -/
private def baseMatrixMod (F : Family I) (ι : I) (p N : ℕ) : List ℕ :=
  let m := F.dim ι
  let q := max p 1
  (List.range (N * N)).map fun idx =>
    let i := idx / N
    let j := idx % N
    F.evalBase ι p ((binaryWord m i ++ binaryWord m j).map Bool.toNat) % q

/-- Square a row-major `N × N` matrix list modulo `max p 1`. -/
private def matSquareMod (p N : ℕ) (A : List ℕ) : List ℕ :=
  (List.range (N * N)).map fun idx =>
    let i := idx / N
    let j := idx % N
    rangeModSum (fun k => A.getD (i * N + k) 0 * A.getD (k * N + j) 0) (max p 1) N

/-- Repeatedly square an `N × N` matrix list `r` times modulo `max p 1`. -/
private def matPowTwoPowMod (p N : ℕ) (A : List ℕ) (r : ℕ) : List ℕ :=
  (List.range r).foldl (fun acc _ => matSquareMod p N acc) A

/-- Tabulate `c ↦ M̃(w, c)` (`isCol = false`) or `c ↦ M̃(c, w)` (`isCol = true`) for `c < N`
modulo `max p 1`. -/
private def sliceTableMod (isCol : Bool) (p m N : ℕ) (A w : List ℕ) : List ℕ :=
  let q := max p 1
  let inds := (List.range N).map fun idx => evalIndicatorMod q (binaryWord m idx) w
  (List.range N).map fun c =>
    rangeModSum (fun idx =>
      A.getD (if isCol then c * N + idx else idx * N + c) 0 * inds.getD idx 0) q N

/-- Single coefficient `d ∈ {0, 1, 2}` modulo `max p 1` for round `k` of sumcheck on the
product of two multilinear tables `R` and `C` of size `N`. -/
private def sumcheckProdCoeff (p m k N : ℕ) (R C zs : List ℕ) (d : ℕ) : ℕ :=
  let q := max p 1
  let S := min N (2 ^ (m - (k + 1)))
  rangeModSum (fun sIdx =>
    let suf := (binaryWord (m - (k + 1)) sIdx).map Bool.toNat
    let f0 := evalTableMLEMod p m R (zs ++ 0 :: suf)
    let df := subModNat q (evalTableMLEMod p m R (zs ++ 1 :: suf)) f0
    let g0 := evalTableMLEMod p m C (zs ++ 0 :: suf)
    let dg := subModNat q (evalTableMLEMod p m C (zs ++ 1 :: suf)) g0
    if d = 0 then f0 * g0 else if d = 1 then f0 * dg + df * g0 else df * dg) q S

/-- Division-free three-coefficient list `[c₀, c₁, c₂]` modulo `max p 1` for round `k` of sumcheck
on the product of two multilinear tables `R` and `C` of size `N`. -/
private def sumcheckProdCoeffs (p m k N : ℕ) (R C zs : List ℕ) : List ℕ :=
  [0, 1, 2].map (sumcheckProdCoeff p m k N R C zs)

/-- Honest prover reply parameterized by an explicit unary table size `N` (`2 ^ F.dim a.index` on
real runs). -/
private def honestReplyWithSize (F : Family I) (a : Instance I) (h : History)
    (_ : List Bool) (N : ℕ) : List Bool :=
  let p := modulus F a.index
  let m := F.dim a.index
  let t := F.steps a.index
  let cs := historyChallenges h
  let ℓ := cs.length / (m + 1)
  let j := cs.length % (m + 1)
  if h.length % 2 = 1 || t ≤ ℓ then []
  else
    let pt := levelPoint p m ((a.row ++ a.col).map Bool.toNat) cs ℓ
    let zs := cs.drop ((m + 1) * ℓ)
    let mat := matPowTwoPowMod p N (baseMatrixMod F a.index p N) (t - 1 - ℓ)
    if j < m then
      let R := sliceTableMod false p m N mat (pt.take m)
      let C := sliceTableMod true p m N mat ((pt.drop m).take m)
      encodeResidues p (sumcheckProdCoeffs p m j N R C zs)
    else
      encodeResidues p (linePolyCoeffs p (m + m) mat
        (pt.take m ++ zs) (zs ++ (pt.drop m).take m) (N * N))

/-- **The computable deterministic honest prover reply** after the history `h`: empty on challenge
announcements or past level `t`; on the `j`-th request of level `ℓ < t`, the encoded sumcheck
round polynomial (`j < m`) or line-restriction polynomial (`j = m`) for `M ^ 2 ^ (t - 1 - ℓ)`
modulo `modulus F a.index`. -/
def honestReply (F : Family I) (a : Instance I) (h : History) (q : List Bool) : List Bool :=
  honestReplyWithSize F a h q (2 ^ F.dim a.index)

/-- The deterministic prover of `honestReply`, whose state is the history. -/
noncomputable abbrev honestProver (F : Family I) (a : Instance I) : Complexity.Prover Unit :=
  Prover.ofHistoryFun (honestReply F a)

/-! ### Basic size and value bounds -/

private theorem length_baseMatrixMod (F : Family I) (ι : I) (p N : ℕ) :
    (baseMatrixMod F ι p N).length = N * N := by
  simp only [baseMatrixMod, List.length_map, List.length_range]

private theorem mem_baseMatrixMod_lt (F : Family I) (ι : I) (p N : ℕ) {v : ℕ}
    (hv : v ∈ baseMatrixMod F ι p N) : v < max p 1 := by
  simp only [baseMatrixMod, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact Nat.mod_lt _ (by omega)

private theorem length_matSquareMod (p N : ℕ) (A : List ℕ) :
    (matSquareMod p N A).length = N * N := by
  simp only [matSquareMod, List.length_map, List.length_range]

private theorem mem_matSquareMod_lt (p N : ℕ) (A : List ℕ) {v : ℕ}
    (hv : v ∈ matSquareMod p N A) : v < max p 1 := by
  simp only [matSquareMod, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact rangeModSum_lt _ (by omega) _

private theorem length_sumcheckProdCoeffs (p m k N : ℕ) (R C zs : List ℕ) :
    (sumcheckProdCoeffs p m k N R C zs).length = 3 := rfl

private theorem mem_sumcheckProdCoeffs_lt (p m k N : ℕ) (R C zs : List ℕ) {v : ℕ}
    (hv : v ∈ sumcheckProdCoeffs p m k N R C zs) : v < max p 1 := by
  simp only [sumcheckProdCoeffs, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact rangeModSum_lt _ (by omega) _

/-- Every reply of `honestReply` has length at most `(2 * m + 3) * elemWidth p`. -/
theorem length_honestReply_le (F : Family I) (a : Instance I) (h : History) (q : List Bool) :
    (honestReply F a h q).length ≤ (2 * F.dim a.index + 3) * elemWidth (modulus F a.index) := by
  unfold honestReply honestReplyWithSize
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · rw [length_encodeResidues (fun _ hc => mem_sumcheckProdCoeffs_lt _ _ _ _ _ _ _ hc),
      length_sumcheckProdCoeffs]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [length_encodeResidues (fun _ hc => mem_linePolyCoeffs_lt _ _ _ _ _ hc),
      length_linePolyCoeffs]
    exact Nat.mul_le_mul_right _ (by omega)

/-! ### Algebraic correctness and perfect completeness -/

/-- Interpret a row-major list `A` as a `2 ^ m × 2 ^ m` matrix over `ZMod p`. -/
private def matOfList (p m : ℕ) (A : List ℕ) :
    Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p) :=
  fun u v =>
    ((A.getD (binaryValue (List.ofFn u) * 2 ^ m + binaryValue (List.ofFn v)) 0 : ℕ) : ZMod p)

private theorem table_matOfList (p m : ℕ) (A : List ℕ) :
    table (matOfList p m A) = tableFn p (m + m) A := by
  funext x
  simp only [table, matOfList, tableFn]
  congr 2
  have happ : List.ofFn x = List.ofFn (x ∘ Fin.castAdd m) ++ List.ofFn (x ∘ Fin.natAdd m) := by
    rw [← List.ofFn_fin_append]
    exact congrArg List.ofFn (Fin.append_castAdd_natAdd (f := x)).symm
  rw [happ, binaryValue_append, List.length_ofFn]

private theorem rowMajor_spec {m : ℕ} (u v : Fin m → Bool) :
    let i := binaryValue (List.ofFn u)
    let j := binaryValue (List.ofFn v)
    i * 2 ^ m + j < 2 ^ m * 2 ^ m ∧ (i * 2 ^ m + j) / 2 ^ m = i ∧
      (i * 2 ^ m + j) % 2 ^ m = j := by
  have hi : binaryValue (List.ofFn u) < 2 ^ m := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn u)
  have hj : binaryValue (List.ofFn v) < 2 ^ m := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn v)
  refine ⟨?_, ?_, ?_⟩
  · have : (binaryValue (List.ofFn u) + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at this
    omega
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private theorem matOfList_baseMatrixMod (F : Family I) (ι : I) (p : ℕ) [hp : Fact p.Prime] :
    matOfList p (F.dim ι) (baseMatrixMod F ι p (2 ^ F.dim ι)) =
      (F.matrix ι).map (Nat.cast : ℕ → ZMod p) := by
  have hmax : max p 1 = p := max_eq_left hp.out.one_le
  funext u v
  dsimp only [matOfList, baseMatrixMod]
  obtain ⟨hidx, hdiv, hmod⟩ := rowMajor_spec u v
  have hwi : binaryWord (F.dim ι) (binaryValue (List.ofFn u)) = List.ofFn u := by
    simpa only [List.length_ofFn] using binaryWord_binaryValue (List.ofFn u)
  have hwj : binaryWord (F.dim ι) (binaryValue (List.ofFn v)) = List.ofFn v := by
    simpa only [List.length_ofFn] using binaryWord_binaryValue (List.ofFn v)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
  simp only [Option.map_some, Option.getD_some, hdiv, hmod, hwi, hwj, hmax, ZMod.natCast_mod]
  rw [F.evalBase_spec ι p hp.out, vecOfList_map_toNat p (by simp),
    ofList_append (by simp) (by simp), ofList_ofFn, ofList_ofFn, eval_multilinearExtension,
    table_append]

private theorem matOfList_matSquareMod {p m : ℕ} [NeZero p] (A : List ℕ) :
    matOfList p m (matSquareMod p (2 ^ m) A) = matOfList p m A * matOfList p m A := by
  funext u v
  obtain ⟨hidx, hdiv, hmod⟩ := rowMajor_spec u v
  set i := binaryValue (List.ofFn u)
  set j := binaryValue (List.ofFn v)
  dsimp only [matOfList, matSquareMod]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
  simp only [Option.map_some, Option.getD_some, hdiv, hmod]
  rw [natCast_rangeModSum, Matrix.mul_apply]
  have hsum := sum_binaryWord m fun w =>
    ((A.getD (i * 2 ^ m + binaryValue w) 0 * A.getD (binaryValue w * 2 ^ m + j) 0 : ℕ) : ZMod p)
  simp only [binaryValue_binaryWord, Nat.cast_mul] at hsum
  simp_rw [Nat.cast_mul]
  exact hsum

private theorem matOfList_matPowTwoPowMod {p m : ℕ} [NeZero p] (A : List ℕ) :
    ∀ r, matOfList p m (matPowTwoPowMod p (2 ^ m) A r) = matOfList p m A ^ 2 ^ r
  | 0 => by simp [matPowTwoPowMod]
  | r + 1 => by
    unfold matPowTwoPowMod
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      matOfList_matSquareMod]
    change matOfList p m (matPowTwoPowMod p (2 ^ m) A r) *
        matOfList p m (matPowTwoPowMod p (2 ^ m) A r) = _
    rw [matOfList_matPowTwoPowMod A r, pow_succ, pow_mul, sq]

private theorem tableFn_sliceTableMod {p m : ℕ} [NeZero p] (isCol : Bool) (A w : List ℕ)
    (c : Fin m → Bool) :
    tableFn p m (sliceTableMod isCol p m (2 ^ m) A w) c =
      eval (if isCol then Fin.append (bitPoint c) (vecOfList p m w)
          else Fin.append (vecOfList p m w) (bitPoint c))
        (multilinearExtension (table (matOfList p m A))) := by
  have hmax : max p 1 = p := max_eq_left (NeZero.one_le (n := p))
  set ic := binaryValue (List.ofFn c)
  have hic : ic < 2 ^ m := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn c)
  dsimp only [tableFn, sliceTableMod]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hic]
  simp only [Option.map_some, Option.getD_some]
  rw [natCast_rangeModSum]
  have hsum := sum_binaryWord m fun bits =>
    ((A.getD (if isCol then ic * 2 ^ m + binaryValue bits
        else binaryValue bits * 2 ^ m + ic) 0 : ℕ) :
      ZMod p) * ((evalIndicatorMod p bits w : ℕ) : ZMod p)
  simp only [binaryValue_binaryWord] at hsum
  have hstep :
      ∑ idx ∈ Finset.range (2 ^ m),
        ((A.getD (if isCol then ic * 2 ^ m + idx else idx * 2 ^ m + ic) 0 *
          ((List.range (2 ^ m)).map fun x =>
            evalIndicatorMod (max p 1) (binaryWord m x) w).getD idx 0 : ℕ) : ZMod p) =
      ∑ b : Fin m → Bool,
        (if isCol then matOfList p m A c b else matOfList p m A b c) *
          eval (vecOfList p m w) (indicatorPoly b) := by
    refine (Finset.sum_congr rfl fun idx hidx => ?_).trans (hsum.trans
      (Finset.sum_congr rfl fun b _ => by rw [natCast_evalIndicatorMod]; cases isCol <;> rfl))
    simp [hmax, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Finset.mem_range.mp hidx)]
  rw [hstep]
  cases isCol
  · simpa only [Bool.false_eq_true, ↓reduceIte] using
      (eval_multilinearExtension_table_append_bitPoint_right (matOfList p m A)
        (vecOfList p m w) c).symm
  · simpa only [↓reduceIte] using
      (eval_multilinearExtension_table_append_bitPoint_left (matOfList p m A)
        c (vecOfList p m w)).symm

private theorem multilinearExtension_rowTableMod {p m : ℕ} [NeZero p] (A u : List ℕ) :
    multilinearExtension (tableFn p m (sliceTableMod false p m (2 ^ m) A u)) =
      rowPoly (matOfList p m A) (vecOfList p m u) := by
  unfold rowPoly
  congr 1
  funext c
  simpa only [Bool.false_eq_true, ↓reduceIte] using tableFn_sliceTableMod false A u c

private theorem multilinearExtension_colTableMod {p m : ℕ} [NeZero p] (A v : List ℕ) :
    multilinearExtension (tableFn p m (sliceTableMod true p m (2 ^ m) A v)) =
      colPoly (matOfList p m A) (vecOfList p m v) := by
  unfold colPoly
  congr 1
  funext c
  simpa only [↓reduceIte] using tableFn_sliceTableMod true A v c

private theorem ofNatCoeffList_sumcheckProdCoeffs {p m k : ℕ} [hp : Fact p.Prime] (hk : k < m)
    (R C zs : List ℕ) (hzs : zs.length = k) :
    Polynomial.ofNatCoeffList p (sumcheckProdCoeffs p m k (2 ^ m) R C zs) =
      Sumcheck.roundPoly
        (multilinearExtension (tableFn p m R) * multilinearExtension (tableFn p m C))
        (vecOfList p k zs) := by
  have hS : min (2 ^ m) (2 ^ (m - (k + 1))) = 2 ^ (m - (k + 1)) :=
    Nat.min_eq_right (Nat.pow_le_pow_right (by decide) (by omega))
  let term (sufBits : List Bool) :=
    let suf := sufBits.map Bool.toNat
    let f b := evalTableMLEMod p m R (zs ++ b :: suf)
    let g b := evalTableMLEMod p m C (zs ++ b :: suf)
    (Polynomial.C (f 0 : ZMod p) +
        Polynomial.C (subModNat p (f 1) (f 0) : ZMod p) * Polynomial.X) *
      (Polynomial.C (g 0 : ZMod p) +
        Polynomial.C (subModNat p (g 1) (g 0) : ZMod p) * Polynomial.X)
  have h3 (a b c : ℕ) :
      Polynomial.ofNatCoeffList p [a, b, c] =
        Polynomial.C (a : ZMod p) + Polynomial.C (b : ZMod p) * Polynomial.X +
          Polynomial.C (c : ZMod p) * Polynomial.X ^ 2 := by
    simp only [Polynomial.ofNatCoeffList, List.map_cons, List.map_nil, Polynomial.ofCoeffList_cons,
      Polynomial.ofCoeffList_nil, mul_zero, add_zero]
    ring
  have hlhs : Polynomial.ofNatCoeffList p (sumcheckProdCoeffs p m k (2 ^ m) R C zs) =
      ∑ sIdx ∈ Finset.range (2 ^ (m - (k + 1))), term (binaryWord (m - (k + 1)) sIdx) := by
    simp only [sumcheckProdCoeffs, List.map_cons, List.map_nil, h3, sumcheckProdCoeff,
      show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
      show (2 : ℕ) ≠ 1 from by decide, ↓reduceIte]
    simp only [natCast_rangeModSum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (congrArg Finset.range hS) fun sIdx _ => ?_
    simp only [term, max_eq_left hp.out.one_le, Nat.cast_add, Nat.cast_mul, map_add, map_mul]
    ring
  rw [hlhs, sum_binaryWord (m - (k + 1)) term, Sumcheck.roundPoly]
  refine Finset.sum_congr rfl fun suf _ => ?_
  subst hzs
  let bits : Fin m → Bool := fun j =>
    if h1 : j.val < zs.length then false else if h2 : j.val = zs.length then false
    else suf ⟨j.val - (zs.length + 1), by omega⟩
  have hdrop : (List.ofFn bits).drop (zs.length + 1) = List.ofFn suf :=
    List.ext_getElem (by simp only [List.length_drop, List.length_ofFn]) fun i _ hi2 => by
      simp only [List.length_ofFn] at hi2
      simp only [List.getElem_drop, List.getElem_ofFn, bits,
        dite_eq_right (by omega : ¬ zs.length + 1 + i < zs.length),
        dite_eq_right (by omega : ¬ zs.length + 1 + i = zs.length), Nat.add_sub_cancel_left]
  have hψ :
      (fun j : Fin m =>
        if h : j.val < zs.length then Polynomial.C (vecOfList p zs.length zs ⟨j.val, h⟩)
        else if j.val = zs.length then Polynomial.X
        else Polynomial.C (if bits j then 1 else 0)) =
      fun j : Fin m =>
        if h : j.val < zs.length then Polynomial.C (vecOfList p zs.length zs ⟨j.val, h⟩)
        else if h2 : j.val = zs.length then Polynomial.X
        else Polynomial.C (if suf ⟨j.val - (zs.length + 1), by
          have := j.isLt
          omega⟩ then 1 else 0) :=
    funext fun j => by
      by_cases h1 : j.val < zs.length
      · simp only [dite_eq_left h1]
      · by_cases h2 : j.val = zs.length
        · simp only [dite_eq_right h1, ite_eq_left h2, dite_eq_left h2]
        · simp only [bits, dite_eq_right h1, ite_eq_right h2, dite_eq_right h2]
  have hφ (T : List ℕ) :=
    hψ ▸ hdrop ▸ aeval_multilinearExtension_slice T zs hk bits
  rw [map_mul, hφ R, hφ C]

private theorem historyChallenges_div_mod {h : History} {m ℓ k : ℕ} (hk : k ≤ m)
    (hlen : h.length = 2 * ((m + 1) * ℓ + k)) :
    (historyChallenges h).length / (m + 1) = ℓ ∧
      (historyChallenges h).length % (m + 1) = k ∧ h.length % 2 = 0 := by
  have hcs : (historyChallenges h).length = (m + 1) * ℓ + k := by
    rw [length_historyChallenges, hlen]
    omega
  refine ⟨?_, ?_, by omega⟩
  · rw [hcs, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  · rw [hcs, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem honestReply_active (F : Family I) (a : Instance I) {h : History} {ℓ k : ℕ}
    (hℓ : ℓ < F.steps a.index) (hk : k ≤ F.dim a.index)
    (hlen : h.length = 2 * ((F.dim a.index + 1) * ℓ + k)) :
    let p := modulus F a.index
    let m := F.dim a.index
    let pt := levelPoint p m ((a.row ++ a.col).map Bool.toNat) (historyChallenges h) ℓ
    let zs := (historyChallenges h).drop ((m + 1) * ℓ)
    let mat := matPowTwoPowMod p (2 ^ m) (baseMatrixMod F a.index p (2 ^ m))
      (F.steps a.index - 1 - ℓ)
    honestReply F a h [] =
      if k < m then
        encodeResidues p (sumcheckProdCoeffs p m k (2 ^ m)
          (sliceTableMod false p m (2 ^ m) mat (pt.take m))
          (sliceTableMod true p m (2 ^ m) mat ((pt.drop m).take m)) zs)
      else
        encodeResidues p (linePolyCoeffs p (m + m) mat
          (pt.take m ++ zs) (zs ++ (pt.drop m).take m) (2 ^ m * 2 ^ m)) := by
  obtain ⟨hdiv, hmod, hpar⟩ := historyChallenges_div_mod hk hlen
  have hnotle : ¬ F.steps a.index ≤ ℓ := by omega
  simp only [honestReply, honestReplyWithSize, hdiv, hmod, hpar, hnotle, zero_ne_one,
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- On an active sumcheck request (level `ℓ < F.steps a.index`, round `k < F.dim a.index`),
`honestReply` encodes `3` canonical residues representing the honest sumcheck round polynomial. -/
theorem honestReply_sumcheck_spec (F : Family I) (a : Instance I) {h : History} {ℓ k : ℕ}
    (hℓ : ℓ < F.steps a.index) (hk : k < F.dim a.index)
    (hlen : h.length = 2 * ((F.dim a.index + 1) * ℓ + k)) :
    haveI : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
    ∃ cs : List ℕ, cs.length = 3 ∧ (∀ c ∈ cs, c < modulus F a.index) ∧
      honestReply F a h [] = encodeResidues (modulus F a.index) cs ∧
      Polynomial.ofNatCoeffList (modulus F a.index) cs =
        Sumcheck.roundPoly
          (summandAt (((F.matrix a.index).map (Nat.cast : ℕ → ZMod (modulus F a.index))) ^
              2 ^ (F.steps a.index - 1 - ℓ))
            (vecOfList (modulus F a.index) (F.dim a.index + F.dim a.index)
              (levelPoint (modulus F a.index) (F.dim a.index)
                ((a.row ++ a.col).map Bool.toNat) (historyChallenges h) ℓ)))
          (vecOfList (modulus F a.index) k
            ((historyChallenges h).drop ((F.dim a.index + 1) * ℓ))) := by
  have hp : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
  have hmax : max (modulus F a.index) 1 = modulus F a.index := max_eq_left hp.out.one_le
  have hrep := honestReply_active F a hℓ hk.le hlen
  simp only [hk, ↓reduceIte] at hrep
  refine ⟨_, length_sumcheckProdCoeffs ..,
    fun c hc => by simpa only [hmax] using mem_sumcheckProdCoeffs_lt _ _ _ _ _ _ _ hc, hrep, ?_⟩
  have hzs : ((historyChallenges h).drop ((F.dim a.index + 1) * ℓ)).length = k := by
    rw [List.length_drop, length_historyChallenges, hlen]
    omega
  rw [ofNatCoeffList_sumcheckProdCoeffs hk _ _ _ hzs, multilinearExtension_rowTableMod,
    multilinearExtension_colTableMod, matOfList_matPowTwoPowMod, matOfList_baseMatrixMod,
    vecOfList_take_castAdd, vecOfList_drop_natAdd]
  rfl

/-- On an active line-step request (level `ℓ < F.steps a.index`, after all `F.dim a.index` sumcheck
rounds), `honestReply` encodes `2 * F.dim a.index + 1` canonical residues representing the honest
line-restriction polynomial. -/
theorem honestReply_line_spec (F : Family I) (a : Instance I) {h : History} {ℓ : ℕ}
    (hℓ : ℓ < F.steps a.index)
    (hlen : h.length = 2 * ((F.dim a.index + 1) * ℓ + F.dim a.index)) :
    haveI : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
    let pt := levelPoint (modulus F a.index) (F.dim a.index)
      ((a.row ++ a.col).map Bool.toNat) (historyChallenges h) ℓ
    let zs := (historyChallenges h).drop ((F.dim a.index + 1) * ℓ)
    ∃ cs : List ℕ, cs.length = F.dim a.index + F.dim a.index + 1 ∧
      (∀ c ∈ cs, c < modulus F a.index) ∧
      honestReply F a h [] = encodeResidues (modulus F a.index) cs ∧
      Polynomial.ofNatCoeffList (modulus F a.index) cs =
        restrictLine
          (vecOfList (modulus F a.index) (F.dim a.index + F.dim a.index)
            (pt.take (F.dim a.index) ++ zs))
          (vecOfList (modulus F a.index) (F.dim a.index + F.dim a.index)
            (zs ++ (pt.drop (F.dim a.index)).take (F.dim a.index)))
          (table (((F.matrix a.index).map (Nat.cast : ℕ → ZMod (modulus F a.index))) ^
            2 ^ (F.steps a.index - 1 - ℓ))) := by
  have hp : Fact (modulus F a.index).Prime := ⟨(modulus_spec F a.index).1⟩
  have hmax : max (modulus F a.index) 1 = modulus F a.index := max_eq_left hp.out.one_le
  have hrep := honestReply_active F a hℓ le_rfl hlen
  simp only [lt_self_iff_false, ↓reduceIte] at hrep
  refine ⟨_, length_linePolyCoeffs ..,
    fun c hc => by
      simpa only [hmax] using mem_linePolyCoeffs_lt (modulus F a.index) _ _ _ _ hc,
    hrep, ?_⟩
  rw [← Nat.pow_add, ofNatCoeffList_linePolyCoeffs, ← table_matOfList,
    matOfList_matPowTwoPowMod, matOfList_baseMatrixMod]

/-- **Perfect completeness of the computable honest prover**: on every true entry claim,
`honestProver F a` is accepted by `wordVerifier F a` with probability `1`. -/
theorem acceptProb_wordVerifier_honestReply (F : Family I) (a : Instance I) (ha : a.Holds F) :
    acceptProb (wordVerifier F a) (honestProver F a) = 1 :=
  acceptProb_wordVerifier_of_honestHistory F a ha (honestReply F a)
    (fun _ _ _ hℓ hk hlen _ =>
      let ⟨cs, hl, hlt, hr, hp⟩ := honestReply_sumcheck_spec F a hℓ hk hlen
      ⟨cs, hl.le, hlt, hr, hp⟩)
    (fun _ _ hℓ hlen _ =>
      let ⟨cs, hl, hlt, hr, hp⟩ := honestReply_line_spec F a hℓ hlen
      ⟨cs, hl.le, hlt, hr, hp⟩)

/-- Every execution of `wordVerifier F a` against `honestProver F a` exchanges at most
`2 * F.steps a.index * (F.dim a.index + 1)` messages, with every verifier message bounded by
`(encNat (modulus F a.index)).length` and every prover reply bounded by
`(2 * F.dim a.index + 3) * elemWidth (modulus F a.index)`. -/
theorem support_run_wordVerifier_honestProver_bounds (F : Family I) (a : Instance I)
    {out : Bool × History}
    (hout : out ∈ ((honestProver F a).run (wordVerifier F a) []).support) :
    out.2.length ≤ 2 * F.steps a.index * (F.dim a.index + 1) ∧
      ∀ e ∈ out.2, e.1.length ≤ (encNat (modulus F a.index)).length ∧
        e.2.length ≤ (2 * F.dim a.index + 3) * elemWidth (modulus F a.index) :=
  support_run_wordVerifier_ofHistoryFun_bounds F a (honestReply F a)
    (fun h msg => length_honestReply_le F a h msg) hout

/-! ### Polynomial-time certificates on padded inputs and `2 ^ O(m)` prover time -/

section Runtime

open ComputableInPolyTime

private theorem historyChallenges_eq_map : ∀ (h : History),
    historyChallenges h =
      (List.range (h.length / 2)).map fun i =>
        Decoder.nat.decode (h.getD (2 * i + 1) ([], [])).1
  | [] => rfl
  | [_] => by simp [historyChallenges]
  | x :: (q, w) :: h => by
    have hlen : (x :: (q, w) :: h).length / 2 = h.length / 2 + 1 := by
      simp only [List.length_cons]
      omega
    rw [historyChallenges, historyChallenges_eq_map h, hlen, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    rfl

private lemma historyChallenges_pt :
    ComputableInPolyTime historyChallenges (encList (encProd encBits encBits)) encNatList := by
  let E := encList (encProd encBits encBits)
  have hlen : ComputableInPolyTime (fun h : History => h.length / 2) E encUnary :=
    (length_list (encProd encBits encBits)).unary_div' (const 2)
  have hidx : ComputableInPolyTime (fun u : History × ℕ => 2 * u.2 + 1)
      (encProd E encUnary) encUnary :=
    ((const 2).unary_mul' (snd E encUnary)).unary_add' (const 1)
  have hget := listGetDWithInput (fst E encUnary) hidx ([], [])
  have hmap : ComputableInPolyTime
      (fun h : History => (List.range (h.length / 2)).map fun i =>
        Decoder.nat.decode (h.getD (2 * i + 1) ([], [])).1) E encNatList :=
    mapWithInput (encA := encUnary) (encB := encNat) (range.comp hlen)
      (bitsToNat.comp ((fst encBits encBits).comp hget))
  exact hmap.of_enc_eq fun h => congrArg encNatList (historyChallenges_eq_map h)

private theorem levelPoint_eq_foldl (p m : ℕ) (pt cs : List ℕ) :
    ∀ ℓ, levelPoint p m pt cs ℓ =
      (List.range ℓ).foldl (fun cur i =>
        nextPoint p m cur ((cs.drop ((m + 1) * i)).take (m + 1))) pt
  | 0 => rfl
  | ℓ + 1 => by
    rw [levelPoint, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      levelPoint_eq_foldl p m pt cs ℓ]

private lemma levelPoint_pt {α : Type} {enc : α ↪ List Bool} {p m ℓ : α → ℕ} {pt cs : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hm : ComputableInPolyTime m enc encUnary)
    (hpt : ComputableInPolyTime pt enc encNatList) (hcs : ComputableInPolyTime cs enc encNatList)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => levelPoint (p x) (m x) (pt x) (cs x) (ℓ x)) enc encNatList := by
  let encP := encProd (encProd encNat encUnary) encNatList
  have hstep : ComputableInPolyTime
      (fun u : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ =>
        nextPoint u.1.1.1.1 u.1.1.1.2 u.1.2
          ((u.1.1.2.drop ((u.1.1.1.2 + 1) * u.2)).take (u.1.1.1.2 + 1)))
      (encProd (encProd encP encNatList) encUnary) encNatList := by
    have hu1 := fst (encProd encP encNatList) encUnary
    have hpm := (fst (encProd encNat encUnary) encNatList).comp ((fst encP encNatList).comp hu1)
    have hm' := (snd encNat encUnary).comp hpm
    have hcur := (snd encP encNatList).comp hu1
    have hm1 := hm'.unary_add' (const 1)
    have hchunk := listTakeWithInput (listDropWithInput
      ((snd (encProd encNat encUnary) encNatList).comp ((fst encP encNatList).comp hu1))
      (hm1.unary_mul' (snd (encProd encP encNatList) encUnary))) hm1
    have hct := listTakeWithInput hchunk hm'
    exact lineMod_pt ((fst encNat encUnary).comp hpm) (hm'.unary_add' hm')
      ((listAppend encNat).comp ((listTakeWithInput hcur hm').prod hct))
      ((listAppend encNat).comp (hct.prod (listTakeWithInput (listDropWithInput hcur hm') hm')))
      (listGetDWithInput hchunk hm' 0)
  have _hMod := hp.polyBounded_length
  have _hPt := hpt.polyBounded_length
  have _hM := hm.polyBounded_length
  exact (foldlWith_inv (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : (ℕ × ℕ) × List ℕ) (cur : List ℕ) (i : ℕ) =>
      nextPoint par.1.1 par.1.2 cur ((par.2.drop ((par.1.2 + 1) * i)).take (par.1.2 + 1)))
    ((hp.prod hm).prod hcs) (range.comp hℓ) hpt hstep
    (fun x cur => cur.length ≤ (pt x).length + (m x + m x) ∧
      ∀ v ∈ cur, (encNat v).length ≤ (encNat (p x)).length + (encNatList (pt x)).length + 1)
    (fun x => ⟨Nat.le_add_right _ _, fun v hv =>
      (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) (pt x) v hv).trans
        (Nat.le_succ_of_le (Nat.le_add_left _ _))⟩)
    (fun x _ _ _ _ => ⟨by simp only [nextPoint, length_lineMod]; omega, fun v hv => by
      rcases Nat.eq_zero_or_pos (p x) with hp0 | hppos
      · simp only [nextPoint, lineMod, hp0, ↓reduceIte, List.mem_replicate] at hv
        rw [hv.2]
        simp [encNat_apply]
      · have := length_encNat_mono (mem_lineMod_lt hppos _ _ _ v hv).le
        omega⟩)
    (size := fun x => ((encNatList (pt x)).length + (m x + m x)) *
      (2 * ((encNat (p x)).length + (encNatList (pt x)).length + 1) + 1))
    (by growth_poly)
    (fun x cur hcur => (length_encList_le_mul encNat hcur.1 hcur.2).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right
        (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) (pt x)) _)))
    ).of_enc_eq fun x => congrArg encNatList (levelPoint_eq_foldl ..)

private lemma baseMatrixMod_pt (F : Family I) {encI : I ↪ List Bool} (hF : F.IsPolyTime encI)
    {α : Type} {enc : α ↪ List Bool} {ι : α → I} {p N : α → ℕ}
    (hι : ComputableInPolyTime ι enc encI) (hp : ComputableInPolyTime p enc encNat)
    (hN : ComputableInPolyTime N enc encUnary) :
    ComputableInPolyTime (fun x => baseMatrixMod F (ι x) (p x) (N x)) enc encNatList := by
  unfold baseMatrixMod
  refine mapWithInput (encA := encUnary) (encB := encNat) (range.comp (hN.unary_mul' hN)) ?_
  let E := encProd enc encUnary
  have hι' : ComputableInPolyTime (fun u : α × ℕ => ι u.1) E encI := hι.comp (fst enc encUnary)
  have hp' : ComputableInPolyTime (fun u : α × ℕ => p u.1) E encNat := hp.comp (fst enc encUnary)
  have hN' : ComputableInPolyTime (fun u : α × ℕ => N u.1) E encUnary := hN.comp (fst enc encUnary)
  have hs : ComputableInPolyTime (fun u : α × ℕ => u.2) E encUnary := snd enc encUnary
  have hm : ComputableInPolyTime (fun u : α × ℕ => F.dim (ι u.1)) E encUnary := hF.dim.comp hι'
  have hi : ComputableInPolyTime (fun u : α × ℕ => u.2 / N u.1) E encNat :=
    unary_to_binary.comp (hs.unary_div' hN')
  have hj : ComputableInPolyTime (fun u : α × ℕ => u.2 % N u.1) E encNat :=
    unary_to_binary.comp (hs.unary_mod' hN')
  have hbits := bitsAppend (binaryWord_polyTime hm hi) (binaryWord_polyTime hm hj)
  have hpt : ComputableInPolyTime (fun u : α × ℕ =>
      (binaryWord (F.dim (ι u.1)) (u.2 / N u.1) ++
        binaryWord (F.dim (ι u.1)) (u.2 % N u.1)).map Bool.toNat) E encNatList :=
    (map (unary_to_binary.comp bool_toUnary)).comp (bitsToList.comp hbits)
  exact binary_mod' (hF.evalBase.comp (hι'.prod (hp'.prod hpt))) (binary_max' hp' (const 1))

private lemma matSquareMod_pt {α : Type} {enc : α ↪ List Bool} {p N : α → ℕ} {A : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hN : ComputableInPolyTime N enc encUnary)
    (hA : ComputableInPolyTime A enc encNatList) :
    ComputableInPolyTime (fun x => matSquareMod (p x) (N x) (A x)) enc encNatList := by
  unfold matSquareMod
  refine mapWithInput (encA := encUnary) (encB := encNat) (range.comp (hN.unary_mul' hN)) ?_
  let E2 := encProd (encProd enc encUnary) encUnary
  have h11 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.1) E2 enc :=
    (fst enc encUnary).comp (fst _ encUnary)
  have h12 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2) E2 encUnary :=
    (snd enc encUnary).comp (fst _ encUnary)
  have hk : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2) E2 encUnary := snd _ encUnary
  have hN' : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => N q.1.1) E2 encUnary := hN.comp h11
  have hA' : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => A q.1.1) E2 encNatList := hA.comp h11
  exact rangeModSum_pt_of_range (binary_mul.comp
      ((listGetDWithInput hA' (((h12.unary_div' hN').unary_mul' hN').unary_add' hk) 0).prod
        (listGetDWithInput hA' ((hk.unary_mul' hN').unary_add' (h12.unary_mod' hN')) 0)))
    (hp.comp (fst enc encUnary)) (range.comp (hN.comp (fst enc encUnary)))

private lemma matPowTwoPowMod_pt {α : Type} {enc : α ↪ List Bool} {p N r : α → ℕ} {A : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hN : ComputableInPolyTime N enc encUnary)
    (hA : ComputableInPolyTime A enc encNatList) (hr : ComputableInPolyTime r enc encUnary)
    (hAlen : ∀ x, (A x).length = N x * N x)
    (hAlt : ∀ x, ∀ v ∈ A x, v < max (p x) 1) :
    ComputableInPolyTime (fun x => matPowTwoPowMod (p x) (N x) (A x) (r x)) enc encNatList := by
  unfold matPowTwoPowMod
  let encP := encProd encNat encUnary
  have hq := binary_max' hp (const 1)
  have hu1 := fst (encProd encP encNatList) encUnary
  have hstep : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × List ℕ) × ℕ => matSquareMod u.1.1.1 u.1.1.2 u.1.2)
      (encProd (encProd encP encNatList) encUnary) encNatList :=
    matSquareMod_pt ((fst encNat encUnary).comp ((fst encP encNatList).comp hu1))
      ((snd encNat encUnary).comp ((fst encP encNatList).comp hu1))
      ((snd encP encNatList).comp hu1)
  have hQ := hq.polyBounded_length
  have hNb := hN.polyBounded_length
  exact foldlWith_inv (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : ℕ × ℕ) (acc : List ℕ) (_ : ℕ) => matSquareMod par.1 par.2 acc)
    (hp.prod hN) (range.comp hr) hA hstep
    (fun x acc => acc.length = N x * N x ∧ ∀ v ∈ acc, v < max (p x) 1)
    (fun x => ⟨hAlen x, hAlt x⟩)
    (fun x _ _ _ _ => ⟨length_matSquareMod .., fun v hv => mem_matSquareMod_lt _ _ _ hv⟩)
    (size := fun x => (N x * N x) * (2 * (encNat (max (p x) 1)).length + 1))
    (by growth_poly)
    (fun x acc hacc => length_encList_le_mul encNat hacc.1.le fun v hv =>
      length_encNat_mono (hacc.2 v hv).le)

private lemma sliceTableMod_pt {α : Type} {enc : α ↪ List Bool} (isCol : Bool)
    {p m N : α → ℕ} {A w : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hm : ComputableInPolyTime m enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary) (hA : ComputableInPolyTime A enc encNatList)
    (hw : ComputableInPolyTime w enc encNatList) :
    ComputableInPolyTime
      (fun x => sliceTableMod isCol (p x) (m x) (N x) (A x) (w x)) enc encNatList := by
  unfold sliceTableMod
  have hinds : ComputableInPolyTime
      (fun x => (List.range (N x)).map fun idx =>
        evalIndicatorMod (max (p x) 1) (binaryWord (m x) idx) (w x)) enc encNatList :=
    mapWithInput (encA := encUnary) (encB := encNat) (range.comp hN)
      (computableInPolyTime_evalIndicatorMod (binary_max' (hp.comp (fst enc encUnary)) (const 1))
        (binaryWord_polyTime (hm.comp (fst enc encUnary)) (unary_to_binary.comp (snd enc encUnary)))
        (hw.comp (fst enc encUnary)))
  refine mapWithInput (encA := encUnary) (encB := encNat) (range.comp hN) ?_
  let E2 := encProd (encProd enc encUnary) encUnary
  have h11 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.1) E2 enc :=
    (fst enc encUnary).comp (fst _ encUnary)
  have h12 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2) E2 encUnary :=
    (snd enc encUnary).comp (fst _ encUnary)
  have h2 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2) E2 encUnary := snd _ encUnary
  have hN' : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => N q.1.1) E2 encUnary := hN.comp h11
  have hidx : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => if isCol then q.1.2 * N q.1.1 + q.2 else q.2 * N q.1.1 + q.1.2)
      E2 encUnary :=
    Bool.rec ((h2.unary_mul' hN').unary_add' h12) ((h12.unary_mul' hN').unary_add' h2) isCol
  exact rangeModSum_pt_of_range
    (binary_mul.comp ((listGetDWithInput (hA.comp h11) hidx 0).prod
      (listGetDWithInput (hinds.comp h11) h2 0)))
    (hp.comp (fst enc encUnary)) (range.comp (hN.comp (fst enc encUnary)))

private lemma sumcheckProdCoeff_pt (d : ℕ) {α : Type} {enc : α ↪ List Bool} {p m k N : α → ℕ}
    {R C zs : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hm : ComputableInPolyTime m enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary) (hR : ComputableInPolyTime R enc encNatList)
    (hC : ComputableInPolyTime C enc encNatList) (hzs : ComputableInPolyTime zs enc encNatList) :
    ComputableInPolyTime
      (fun x => sumcheckProdCoeff (p x) (m x) (k x) (N x) (R x) (C x) (zs x) d) enc encNat := by
  unfold sumcheckProdCoeff
  have hS := binary_min_unary' hN (binary_two_pow.comp (hm.unary_sub' (hk.unary_add' (const 1))))
  have hf := fst enc encUnary
  have hp' := hp.comp hf
  have hm' := hm.comp hf
  have hk' := hk.comp hf
  have hsuf := (map (unary_to_binary.comp bool_toUnary)).comp
    (bitsToList.comp (binaryWord_polyTime (hm'.unary_sub' (hk'.unary_add' (const 1)))
      (unary_to_binary.comp (snd enc encUnary))))
  have hMle (T : α → List ℕ) (hT : ComputableInPolyTime T enc encNatList) (bit : ℕ) :=
    evalTableMLEMod_pt hp' hm' (hT.comp hf)
      ((listAppend encNat).comp ((hzs.comp hf).prod ((const bit).cons' hsuf)))
  let suf (x : α) (sIdx : ℕ) := (binaryWord (m x - (k x + 1)) sIdx).map Bool.toNat
  let f0 (x : α) (sIdx : ℕ) := evalTableMLEMod (p x) (m x) (R x) (zs x ++ 0 :: suf x sIdx)
  let df (x : α) (sIdx : ℕ) :=
    subModNat (max (p x) 1) (evalTableMLEMod (p x) (m x) (R x) (zs x ++ 1 :: suf x sIdx))
      (f0 x sIdx)
  let g0 (x : α) (sIdx : ℕ) := evalTableMLEMod (p x) (m x) (C x) (zs x ++ 0 :: suf x sIdx)
  let dg (x : α) (sIdx : ℕ) :=
    subModNat (max (p x) 1) (evalTableMLEMod (p x) (m x) (C x) (zs x ++ 1 :: suf x sIdx))
      (g0 x sIdx)
  have hf0 : ComputableInPolyTime (fun u : α × ℕ => f0 u.1 u.2) (encProd enc encUnary) encNat :=
    hMle R hR 0
  have hg0 : ComputableInPolyTime (fun u : α × ℕ => g0 u.1 u.2) (encProd enc encUnary) encNat :=
    hMle C hC 0
  have hq := binary_max' hp' (const 1)
  have hdf : ComputableInPolyTime (fun u : α × ℕ => df u.1 u.2) (encProd enc encUnary) encNat :=
    computableInPolyTime_subModNat hq (hMle R hR 1) hf0
  have hdg : ComputableInPolyTime (fun u : α × ℕ => dg u.1 u.2) (encProd enc encUnary) encNat :=
    computableInPolyTime_subModNat hq (hMle C hC 1) hg0
  have finish (g : α → ℕ → ℕ)
      (hg : ComputableInPolyTime (fun u : α × ℕ => g u.1 u.2) (encProd enc encUnary) encNat)
      (heq : ∀ x sIdx, (if d = 0 then f0 x sIdx * g0 x sIdx
        else if d = 1 then f0 x sIdx * dg x sIdx + df x sIdx * g0 x sIdx
        else df x sIdx * dg x sIdx) = g x sIdx) :=
    (rangeModSum_pt_of_range (encI := encUnary) hg hp (range.comp hS)).of_enc_eq fun x =>
      congrArg encNat (rangeModSum_congr fun sIdx _ => heq x sIdx)
  by_cases hd0 : d = 0
  · exact finish (fun x sIdx => f0 x sIdx * g0 x sIdx) (binary_mul.comp (hf0.prod hg0))
      fun _ _ => by simp only [hd0, ↓reduceIte]
  · by_cases hd1 : d = 1
    · exact finish (fun x sIdx => f0 x sIdx * dg x sIdx + df x sIdx * g0 x sIdx)
        (binary_add' (binary_mul.comp (hf0.prod hdg)) (binary_mul.comp (hdf.prod hg0)))
        fun _ _ => by simp only [hd1, Nat.one_ne_zero, ↓reduceIte]
    · exact finish (fun x sIdx => df x sIdx * dg x sIdx) (binary_mul.comp (hdf.prod hdg))
        fun _ _ => by simp only [hd0, hd1, ↓reduceIte]

private lemma sumcheckProdCoeffs_pt {α : Type} {enc : α ↪ List Bool} {p m k N : α → ℕ}
    {R C zs : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hm : ComputableInPolyTime m enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary) (hR : ComputableInPolyTime R enc encNatList)
    (hC : ComputableInPolyTime C enc encNatList) (hzs : ComputableInPolyTime zs enc encNatList) :
    ComputableInPolyTime
      (fun x => sumcheckProdCoeffs (p x) (m x) (k x) (N x) (R x) (C x) (zs x)) enc encNatList :=
  (sumcheckProdCoeff_pt 0 hp hm hk hN hR hC hzs).cons'
    ((sumcheckProdCoeff_pt 1 hp hm hk hN hR hC hzs).cons'
      ((sumcheckProdCoeff_pt 2 hp hm hk hN hR hC hzs).cons' (const [])))

private lemma honestReplyWithSize_pt (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    ComputableInPolyTime
      (fun x : (Instance I × (History × List Bool)) × ℕ =>
        honestReplyWithSize F x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encProd (encReplyInput (encInstance I encI)) encUnary) encBits := by
  let X := (Instance I × (History × List Bool)) × ℕ
  let E := encProd (encReplyInput (encInstance I encI)) encUnary
  have ha : ComputableInPolyTime (fun x : X => x.1.1) E (encInstance I encI) :=
    (fst (encInstance I encI) _).comp (fst _ _)
  have hh : ComputableInPolyTime (fun x : X => x.1.2.1) E (encList (encProd encBits encBits)) :=
    (fst _ _).comp ((snd (encInstance I encI) _).comp (fst _ _))
  have hN : ComputableInPolyTime (fun x : X => x.2) E encUnary := snd _ _
  have hι : ComputableInPolyTime (fun x : X => x.1.1.index) E encI :=
    encInstance_index_polyTime I encI ha
  have hp : ComputableInPolyTime (fun x : X => modulus F x.1.1.index) E encNat :=
    (modulus_polyTime F hF).comp ha
  have hm : ComputableInPolyTime (fun x : X => F.dim x.1.1.index) E encUnary := hF.dim.comp hι
  have ht : ComputableInPolyTime (fun x : X => F.steps x.1.1.index) E encUnary := hF.steps.comp hι
  have hcs : ComputableInPolyTime (fun x : X => historyChallenges x.1.2.1) E encNatList :=
    historyChallenges_pt.comp hh
  have hm1 := hm.unary_add' (const 1)
  have hℓ := (length_list' hcs).unary_div' hm1
  have hj := (length_list' hcs).unary_mod' hm1
  have hpt := levelPoint_pt hp hm
    ((map (unary_to_binary.comp bool_toUnary)).comp (bitsToList.comp
      (bitsAppend (encInstance_row_polyTime I encI ha) (encInstance_col_polyTime I encI ha))))
    hcs hℓ
  have hzs := listDropWithInput hcs (hm1.unary_mul' hℓ)
  have hmat := matPowTwoPowMod_pt hp hN (baseMatrixMod_pt F hF hι hp hN)
    ((ht.unary_sub' (const 1)).unary_sub' hℓ)
    (fun x => length_baseMatrixMod F x.1.1.index (modulus F x.1.1.index) x.2)
    (fun x _ hv => mem_baseMatrixMod_lt F x.1.1.index (modulus F x.1.1.index) x.2 hv)
  have hptL := listTakeWithInput hpt hm
  have hptR := listTakeWithInput (listDropWithInput hpt hm) hm
  exact ((bool_or' (decide_eq' ((length_list' hh).unary_mod' (const 2)) (const 1))
      (unary_le' ht hℓ)).ite (const [])
    (ite_decide (unary_lt' hj hm)
      (encodeResidues_pt hp (sumcheckProdCoeffs_pt hp hm hj hN
        (sliceTableMod_pt false hp hm hN hmat hptL)
        (sliceTableMod_pt true hp hm hN hmat hptR) hzs))
      (encodeResidues_pt hp (linePolyCoeffs_pt hp (hm.unary_add' hm) hmat
        ((listAppend encNat).comp (hptL.prod hzs))
        ((listAppend encNat).comp (hzs.prod hptR)) (hN.unary_mul' hN))))).of_enc_eq fun _ => rfl

/-- **Per-message `2 ^ O(m)` prover runtime**: under `F.IsPolyTime encI`, `honestReply F` is
computable in native multi-tape `ComputableInOWithOutput` time and space
`C * 2 ^ (D * F.dim a.index) * (|encReplyInput| + 1) ^ D`. -/
theorem exists_computableInO_honestReply (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    ∃ C D : ℕ, ComputableInOWithOutput
      (fun x : Instance I × (History × List Bool) => honestReply F x.1 x.2.1 x.2.2)
      (encReplyInput (encInstance I encI)) encBits
      (fun x => C * 2 ^ (D * F.dim x.1.index) *
        ((encReplyInput (encInstance I encI) x).length + 1) ^ D)
      (fun x => C * 2 ^ (D * F.dim x.1.index) *
        ((encReplyInput (encInstance I encI) x).length + 1) ^ D) := by
  have hν : ComputableInPolyTime (fun x : Instance I × (History × List Bool) => F.dim x.1.index)
      (encReplyInput (encInstance I encI)) encUnary :=
    hF.dim.comp (encInstance_index_polyTime I encI (fst _ _))
  exact (honestReplyWithSize_pt F hF).exists_computableInO_pad hν

/-- **Complete `2 ^ O(m)`-time honest prover certificate**: combines perfect completeness,
per-message `ComputableInOWithOutput` runtime (`c * (time + 1)` for an existential constant `c`),
reply-length bound, and total per-round prover work `∑ k, (time ... + 1)` summed over all rounds
of every execution against `wordVerifier F` (so total TM runtime is at most `c` times the stated
`C_tot * 2 ^ (D_tot * F.dim a.index) * (|encInstance| + 1) ^ D_tot` bound). -/
theorem exists_proverTime_honestReply (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    ∃ (time : Instance I × (History × List Bool) → ℕ) (C D C_tot D_tot : ℕ),
      ComputableInOWithOutput
        (fun x : Instance I × (History × List Bool) => honestReply F x.1 x.2.1 x.2.2)
        (encReplyInput (encInstance I encI)) encBits time time ∧
      (∀ (a : Instance I) (h : History) (msg : List Bool),
        time (a, h, msg) ≤ C * 2 ^ (D * F.dim a.index) *
          ((encReplyInput (encInstance I encI) (a, h, msg)).length + 1) ^ D ∧
        (honestReply F a h msg).length ≤
          (2 * F.dim a.index + 3) * elemWidth (modulus F a.index)) ∧
      (∀ (a : Instance I) (out : Bool × History),
        out ∈ ((honestProver F a).run (wordVerifier F a) []).support →
        out.2.length ≤ 2 * F.steps a.index * (F.dim a.index + 1) ∧
        (∑ k : Fin out.2.length, (time (a, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          C_tot * 2 ^ (D_tot * F.dim a.index) * ((encInstance I encI a).length + 1) ^ D_tot) ∧
      (∀ a : Instance I, a.Holds F → acceptProb (wordVerifier F a) (honestProver F a) = 1) := by
  obtain ⟨C, D, hcomp⟩ := exists_computableInO_honestReply F hF
  let E := encInstance I encI
  let time (x : Instance I × (History × List Bool)) : ℕ :=
    C * 2 ^ (D * F.dim x.1.index) * ((encReplyInput E x).length + 1) ^ D
  have hp_pt := modulus_polyTime F hF
  have _hM :=
    (hF.dim.comp (encInstance_index_polyTime I encI (id' (encIn := E)))).polyBounded_length
  have _hT :=
    (hF.steps.comp (encInstance_index_polyTime I encI (id' (encIn := E)))).polyBounded_length
  have _hP := hp_pt.polyBounded_length
  have _hW := (elemWidth_pt hp_pt).polyBounded_length
  let B_in (a : Instance I) : ℕ :=
    2 * (E a).length + 1 +
      2 * (2 * F.steps a.index * (F.dim a.index + 1) *
        (2 * (2 * (encNat (modulus F a.index)).length + 1 +
          (2 * F.dim a.index + 3) * elemWidth (modulus F a.index)) + 1)) + 1 +
      (encNat (modulus F a.index)).length + 1
  obtain ⟨C_tot, D_tot, hC_tot⟩ := (show PolyBounded (fun a => (E a).length)
      (fun a => 2 * F.steps a.index * (F.dim a.index + 1) * ((C + 1) * (B_in a) ^ D))
    by growth_poly).exists_le
  refine ⟨time, C, D, C_tot, max D D_tot, hcomp,
    fun a h msg => ⟨le_rfl, length_honestReply_le F a h msg⟩, fun a out hout => ?_,
    fun a ha => acceptProb_wordVerifier_honestReply F a ha⟩
  obtain ⟨hlen, he⟩ := support_run_wordVerifier_honestProver_bounds F a hout
  have h1_le : C * 2 ^ (D * F.dim a.index) * (B_in a) ^ D + 1 ≤
      (C + 1) * 2 ^ (D * F.dim a.index) * (B_in a) ^ D := by
    have hpos : 1 ≤ 2 ^ (D * F.dim a.index) * (B_in a) ^ D :=
      Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (by dsimp only [B_in]; omega))
    rw [Nat.add_mul C 1, Nat.one_mul, Nat.add_mul]
    omega
  refine ⟨hlen, ((Finset.sum_le_sum fun k _ => (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Interaction.length_encReplyInput_take_le E a hlen he k) 1) D)) 1).trans
    h1_le).trans <|
    (by simp : (∑ _ : Fin out.2.length, (C + 1) * 2 ^ (D * F.dim a.index) * (B_in a) ^ D) =
      out.2.length * ((C + 1) * 2 ^ (D * F.dim a.index) * (B_in a) ^ D)).trans_le <|
    (Nat.mul_le_mul_right _ hlen).trans <|
    (by rw [mul_comm (C + 1) (2 ^ (D * F.dim a.index)), mul_assoc (2 ^ (D * F.dim a.index)),
      mul_left_comm _ (2 ^ (D * F.dim a.index))] : _ = 2 ^ (D * F.dim a.index) *
      (2 * F.steps a.index * (F.dim a.index + 1) * ((C + 1) * (B_in a) ^ D))).trans_le <|
    (Nat.mul_le_mul_left _ (hC_tot a)).trans_eq (by rw [mul_left_comm, mul_assoc])).trans <|
    Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _))))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))⟩

/-- **Doubly-efficient repeated-squaring interactive proof**: for any matrix family `F` with row
sums at most `1` satisfying `F.IsPolyTime encI`, `wordVerifier F` is strict oracle-polynomial-time,
achieves soundness at most `1 / 4` against all stateful provers on false claims, and achieves
completeness `1` on true claims with the explicit deterministic honest prover `honestProver F`
whose per-message `ComputableInOWithOutput` runtime (`c * (time + 1)` for an existential constant
`c`) and total-interaction sum `∑ k, (time ... + 1)` are `2 ^ O(F.dim a.index)` times a polynomial
in the encoded input length (so actual total TM runtime is at most `c` times the stated bound). -/
theorem exists_doublyEfficient_wordVerifier (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) (hrow : ∀ ι u, ∑ v, F.matrix ι u v ≤ 1) :
    IsOraclePPTOn (encInstance I encI) encBool (wordVerifier F) ∧
      (∀ a : Instance I, ¬ a.Holds F → ∀ P : Complexity.Prover Unit,
        acceptProb (wordVerifier F a) P ≤ 1 / 4) ∧
      ∃ (time : Instance I × (History × List Bool) → ℕ) (C D C_tot D_tot : ℕ),
        ComputableInOWithOutput
          (fun x : Instance I × (History × List Bool) => honestReply F x.1 x.2.1 x.2.2)
          (encReplyInput (encInstance I encI)) encBits time time ∧
        (∀ (a : Instance I) (h : History) (msg : List Bool),
          time (a, h, msg) ≤ C * 2 ^ (D * F.dim a.index) *
            ((encReplyInput (encInstance I encI) (a, h, msg)).length + 1) ^ D ∧
          (honestReply F a h msg).length ≤
            (2 * F.dim a.index + 3) * elemWidth (modulus F a.index)) ∧
        (∀ (a : Instance I) (out : Bool × History),
          out ∈ ((honestProver F a).run (wordVerifier F a) []).support →
          out.2.length ≤ 2 * F.steps a.index * (F.dim a.index + 1) ∧
          (∑ k : Fin out.2.length, (time (a, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
            C_tot * 2 ^ (D_tot * F.dim a.index) * ((encInstance I encI a).length + 1) ^ D_tot) ∧
        (∀ a : Instance I, a.Holds F →
          acceptProb (wordVerifier F a) (honestProver F a) = 1) :=
  ⟨isOraclePPTOn_wordVerifier F hF,
    fun a ha P => acceptProb_wordVerifier_le_quarter F a (hrow a.index) ha P,
    exists_proverTime_honestReply F hF⟩

end Runtime

end Cslib.Interactive.GKR.MatrixPower
