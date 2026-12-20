/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.FNP
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses
import CslibFrontier.GameTheory.Bimatrix.PPAD.Internal.Graph
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Two-player Nash equilibrium is in PPAD

Finding a mixed Nash equilibrium of a two-player rational bimatrix game belongs to `PPAD`
[Papadimitriou1994PPAD], [vonStengel2007], Chapter 3. The reduction normalizes `(A, B)` to
positive integers in `[1, H]`, walks Shapley-oriented `k₀ = 0`-almost-completely-labelled basis
pairs of the perturbed best-response polytopes `(P_ε, Q_ε)` via division-free Cramer determinants
(`PPAD.Internal.PolytopeSystem`, `PPAD.Internal.Graph`), and rounds every unbalanced non-origin
vertex to an exact rational Nash equilibrium (`BimatrixNash_mem_PPAD`).

## Main definitions

* `Cslib.GameTheory.BimatrixCode.vertexLen`, `pred`, `succ`: polynomial-time Shapley-oriented
  Lemke–Howson graph maps.
* `Cslib.GameTheory.BimatrixCode.extractNash`: polynomial-time exact rational Nash witness
  extractor.

## Main results

* `Cslib.GameTheory.BimatrixCode.BimatrixNash.isNash`: witnesses of well-formed codes decode to
  mixed Nash equilibria of `c.toGame`.
* `Cslib.GameTheory.BimatrixCode.extractNash_sound`: every end-of-line witness extracts to a valid
  rational Nash equilibrium witness.
* `Cslib.GameTheory.BimatrixCode.BimatrixNash_searchReducible_endOfLineRel`,
  `BimatrixNash_mem_PPAD`, `BimatrixNash_mem_TFNP`, `BimatrixNash_isTotalSearch`,
  `BimatrixNash_searchReducible_EndOfLine`: `PPAD` membership, totality, and `EndOfLine` reduction.

## References

* [C. E. Lemke and J. T. Howson, Jr., *Equilibrium points of bimatrix games*][LemkeHowson1964]
* [L. S. Shapley, *A note on the Lemke–Howson algorithm*][Shapley1974]
* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient proofs of
  existence*][Papadimitriou1994PPAD]
* [B. von Stengel, *Equilibrium computation for two-player games in strategic and extensive
  form*][vonStengel2007], Chapter 3
-/

public section

namespace Cslib.GameTheory.BimatrixCode

open Cslib Cslib.BitString Cslib.Circuits.Rational Cslib.Complexity Cslib.GameTheory.BimatrixGame
  Matrix PPADInternal
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.GameTheory.BimatrixCode.PPADInternal

/-! ### Section 1: Graph surface and rational strategy extractor -/

/-- Vertex bit-length for the PPAD graph: `2 * (rows + cols)` on well-formed inputs, else `0`. -/
@[expose] def vertexLen (c : BimatrixCode) : ℕ :=
  if c.wellFormedB then 2 * (c.rows + c.cols) else 0

/-- Polynomial-time predecessor map on encoded Lemke–Howson graph nodes (`-targetSign c`). -/
def pred (p : BimatrixCode × List Bool) : List Bool := stepGraph true p.1 p.2

/-- Polynomial-time successor map on encoded Lemke–Howson graph nodes (`+targetSign c`). -/
def succ (p : BimatrixCode × List Bool) : List Bool := stepGraph false p.1 p.2

private def allIntRhsP (c : BimatrixCode) : List ℤ :=
  (List.range (c.rows + c.cols)).map fun r => if r < c.rows then 0 else 1

private def allIntRhsQ (c : BimatrixCode) : List ℤ :=
  (List.range (c.rows + c.cols)).map fun r => if r < c.rows then 1 else 0

private def extractStrategyNum (k : ℕ) (allRows : List (List ℤ)) (allRhs : List ℤ)
    (T : List ℕ) : List ℤ :=
  let M := subRows k allRows T
  (cramerVecRows k M allRhs T).map fun x => (detRows M).sign * x

private def normalizeRatList (nums : List ℤ) : List ℚ :=
  nums.map fun num => Rat.divInt num nums.sum

/-- Polynomial-time Nash witness extractor from any non-origin end-of-line basis pair `(T₁, T₂)`.
Produces the canonical bit-encoded pair `(x, y)` on well-formed games and `[]` otherwise. -/
def extractNash (p : BimatrixCode × List Bool) : List Bool :=
  let c := p.1
  let u := p.2
  if c.wellFormedB then
    let x := normalizeRatList
      (extractStrategyNum c.rows (allRowsP c) (allIntRhsP c) (decodeBasis c false u))
    let y := normalizeRatList
      (extractStrategyNum c.cols (allRowsQ c) (allIntRhsQ c) (decodeBasis c true u))
    encWitness ⟨x, y⟩
  else []

private theorem extractNash_polytime :
    ComputableInPolyTime extractNash (encProd encBimatrix encBits) encBits := by
  have _ : ComputableInPolyTime (fun s : StrategyPair => encWitness s) encWitness encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have _ : ComputableInPolyTime allIntRhsP encBimatrix (encList encIntBin) := by
    polytime [allIntRhsP]
  have _ : ComputableInPolyTime allIntRhsQ encBimatrix (encList encIntBin) := by
    polytime [allIntRhsQ]
  polytime [extractNash, normalizeRatList, extractStrategyNum]

/-! ### Section 2: Witness bit-size bounds and Cramer extraction soundness -/

private lemma extractStrategyNum_spec {m n k : ℕ} (S : IntSystem m n k) {T : List ℕ}
    (hT : IsBasisList m n k T) :
    let nums := extractStrategyNum k S.rows S.rhs T
    nums.length = k ∧
      ∀ i : Fin k, nums.getD i.val 0 = basisSignNum S.M S.b (finsetOfList m n T) hT.card i := by
  obtain ⟨_, _, hdet⟩ := subRows_eq_basisMat S hT
  obtain ⟨hcv_len, hcv_get⟩ := cramerVecRows_eq_cramerVec S hT
  refine ⟨by simp [extractStrategyNum, hcv_len], fun i => ?_⟩
  rw [extractStrategyNum, List.getD_map_of_lt _ _ 0 0 (hcv_len.symm ▸ i.isLt), hdet, hcv_get i]
  rfl

private lemma normalizeRatList_spec {k : ℕ} {nums : List ℤ} (hlen : nums.length = k)
    (hnn : ∀ i : Fin k, 0 ≤ nums.getD i.val 0) (hpos : 0 < nums.sum) :
    let v := normalizeRatList nums
    v.length = k ∧ (∀ q ∈ v, 0 ≤ q) ∧ v.sum = 1 ∧
      ∀ i : Fin k, v.getD i.val 0 = (nums.getD i.val 0 : ℚ) / (nums.sum : ℚ) := by
  have hlen_v : (normalizeRatList nums).length = k := by simp [normalizeRatList, hlen]
  have hget (i : Fin k) :
      (normalizeRatList nums).getD i.val 0 = (nums.getD i.val 0 : ℚ) / (nums.sum : ℚ) := by
    rw [normalizeRatList, List.getD_map_of_lt _ nums 0 0 (hlen.symm ▸ i.isLt), Rat.divInt_eq_div]
  refine ⟨hlen_v, fun q hq => ?_, ?_, hget⟩
  · rcases List.mem_map.1 hq with ⟨_, hnum, rfl⟩
    rcases List.mem_iff_getElem.1 hnum with ⟨i, hi, rfl⟩
    rw [Rat.divInt_eq_div]
    exact div_nonneg (by exact_mod_cast List.getD_eq_getElem nums 0 hi ▸ hnn ⟨i, hlen ▸ hi⟩)
      (by exact_mod_cast hpos.le)
  · rw [← List.ofFn_getD_eq_of_length (l := normalizeRatList nums) 0 hlen_v, List.sum_ofFn,
      Finset.sum_congr rfl fun i _ => hget i, ← Finset.sum_div, ← Int.cast_sum, ← List.sum_ofFn,
      List.ofFn_getD_eq_of_length 0 hlen]
    exact div_self (by exact_mod_cast hpos.ne')

/-- Lower bound on the framed bit-length of `encList enc l` from an elementwise lower bound. -/
theorem length_encList_ge_mul {α : Type*} (enc : α ↪ List Bool) (l : List α) (K : ℕ)
    (hK : ∀ a ∈ l, K ≤ (enc a).length) : l.length * (2 * K + 1) ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    have := hK a (by simp)
    have := ih fun b hb => hK b (by simp [hb])
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

private lemma length_encBimatrix_eq (c : BimatrixCode) :
    (encBimatrix c).length = 2 * (encList (encList encRat) c.matA).length + 1 +
      (encList (encList encRat) c.matB).length := by
  rw [encBimatrix_apply, length_encProd]

private lemma size_natAbs_prod_le {α : Type*} (l : List α) (f : α → ℤ) (w : α → ℕ)
    (h : ∀ x ∈ l, (f x).natAbs.size ≤ w x) : (l.map f).prod.natAbs.size ≤ (l.map w).sum + 1 := by
  refine (Int.size_natAbs_prod_le (l.map f)).trans (Nat.add_le_add_right ?_ 1)
  rw [List.map_map]
  exact List.sum_le_sum fun x hx => h x hx

private lemma size_sum_map_le {α : Type} (enc : α ↪ List Bool) (l : List α)
    (f : α → ℕ) (b L : ℕ) (hl : (encList enc l).length ≤ L)
    (hf : ∀ x ∈ l, (enc x).length ≤ L → (f x).size ≤ b) :
    (l.map f).sum.size ≤ L + b := by
  refine (Nat.size_sum_le (l := l.map f) (b := b) fun _ hx => ?_).trans ?_
  · rcases List.mem_map.1 hx with ⟨x, hx', rfl⟩
    exact hf x hx' ((length_le_encList_of_mem enc hx').trans hl)
  · rw [List.length_map]
    have := (Nat.size_le_self l.length).trans ((length_le_length_encList enc l).trans hl)
    omega

private lemma dims_le_length_encBimatrix {c : BimatrixCode} (hc : c.WellFormed) :
    38 * c.rows * c.cols + 1 ≤ (encBimatrix c).length := by
  have hL := length_encBimatrix_eq c
  have hmat {M : List (List ℚ)} (hMlen : M.length = c.rows)
      (hMrow : ∀ row ∈ M, row.length = c.cols) :
      18 * (c.rows * c.cols) + c.rows ≤ (encList (encList encRat) M).length := by
    have h := length_encList_ge_mul (encList encRat) M (c.cols * 9) fun row hrow =>
      hMrow row hrow ▸ length_encList_ge_mul encRat row 4 fun q _ =>
        Turing.MultiTapeTM.four_le_length_encRat q
    rw [hMlen] at h
    nlinarith
  have := hmat rfl hc.2.2.2.1
  have := hmat hc.2.2.1 hc.2.2.2.2
  nlinarith

private lemma size_clearScale_le {c : BimatrixCode} (hc : c.WellFormed) :
    (clearScale c).natAbs.size ≤ (encBimatrix c).length := by
  have hL := length_encBimatrix_eq c
  have hprod (M : List (List ℚ)) :
      ((M.map fun row : List ℚ => (row.map fun q => (q.den : ℤ)).prod).prod).natAbs.size ≤
        (encList (encList encRat) M).length + 1 := by
    refine (size_natAbs_prod_le M _ (fun row => 2 * (encList encRat row).length + 1)
      fun row _ => ?_).trans (by rw [← length_encList (encList encRat) M])
    have hr := (size_natAbs_prod_le row (fun q => (q.den : ℤ)) (fun q => (encRat q).length)
      fun q _ => by
        have := Turing.MultiTapeTM.length_encRat q
        simp only [Int.natAbs_natCast]
        omega).trans (Nat.add_le_add_right (sum_length_le_length_encList encRat row) 1)
    omega
  have hne0 := Nat.le_trans hc.1 (length_le_length_encList (encList encRat) c.matA)
  have := hprod c.matA
  have := hprod c.matB
  have := Nat.size_mul_le
    ((c.matA.map fun row : List ℚ => (row.map fun q => (q.den : ℤ)).prod).prod).natAbs
    ((c.matB.map fun row : List ℚ => (row.map fun q => (q.den : ℤ)).prod).prod).natAbs
  rw [clearScale, Int.natAbs_mul]
  omega

private lemma size_HVal_le {c : BimatrixCode} (hc : c.WellFormed) :
    (HVal c).size ≤ 4 * (encBimatrix c).length + 4 := by
  set L := (encBimatrix c).length
  have hL := length_encBimatrix_eq c
  have hD := size_clearScale_le hc
  have hsum (M : List (List ℚ)) (hML : (encList (encList encRat) M).length ≤ L) :
      (matAbsSumNat (clearScale c) M).size ≤ 4 * L := by
    refine (size_sum_map_le (encList encRat) M _ (3 * L) L hML fun row _ hrowL => ?_).trans
      (by omega)
    refine (size_sum_map_le encRat row _ (2 * L) L hrowL fun q _ hqL => ?_).trans (by omega)
    have hsc : (scaledEntry (clearScale c) q).natAbs ≤ q.num.natAbs * (clearScale c).natAbs := by
      rw [scaledEntry, Int.natAbs_mul, Int.natAbs_tdiv, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    have := Turing.MultiTapeTM.length_encRat q
    have := (Nat.size_le_size hsc).trans (Nat.size_mul_le _ _)
    omega
  have := hsum c.matA (by omega)
  have := hsum c.matB (by omega)
  have := Nat.size_add_le_max (1 + matAbsSumNat (clearScale c) c.matA)
    (matAbsSumNat (clearScale c) c.matB)
  have := Nat.size_add_le_max 1 (matAbsSumNat (clearScale c) c.matA)
  have hm := Nat.size_mul_le 2 (shiftValNat c)
  have : (1 : ℕ).size = 1 := by decide
  have : (2 : ℕ).size = 2 := by decide
  dsimp only [HVal, shiftValNat] at hm ⊢
  omega

private lemma isRationalNash_of_toGame_isNash {c : BimatrixCode} {x y : List ℚ}
    (hx_len : x.length = c.rows) (hy_len : y.length = c.cols)
    (hx_nn : ∀ q ∈ x, 0 ≤ q) (hx_sum : x.sum = 1)
    (hy_nn : ∀ q ∈ y, 0 ≤ q) (hy_sum : y.sum = 1)
    (hGameNash : c.toGame.IsNash (strategyVec x) (strategyVec y)) :
    c.IsRationalNash x y := by
  obtain ⟨h₁, h₂⟩ := BimatrixGame.isNash_iff.1 hGameNash
  refine ⟨hx_len, hy_len, hx_nn, hx_sum, hy_nn, hy_sum, fun i => ?_, fun j => ?_⟩
  · rw [← Rat.cast_le (K := ℝ)]
    have h := h₁.le_payoff₁ i
    rw [BimatrixGame.payoff₁_eq_dotProduct] at h
    simpa only [strategyVec_apply, toGame, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, mul_assoc] using h
  · rw [← Rat.cast_le (K := ℝ)]
    have h := h₂.le_payoff₂ j
    rw [BimatrixGame.payoff₂_eq_dotProduct, dotProduct_comm (strategyVec y)] at h
    simp only [strategyVec_apply, toGame, Matrix.vecMul, dotProduct, Matrix.map_apply,
      Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, mul_assoc] at h ⊢
    rwa [Finset.sum_comm] at h

private lemma strategy_pair_size_bd {k H L : ℕ} (hkL : k ≤ L) (hH_sz : H.size ≤ 4 * L + 4)
    {num_l : List ℤ} (hlen : num_l.length = k)
    (hbd : ∀ i : Fin k, |num_l.getD i.val 0| ≤ ((k.factorial * H ^ k : ℕ) : ℤ))
    (hpos : 0 < num_l.sum) :
    ∀ q ∈ normalizeRatList num_l, (encRat q).length ≤ 3 * (k * (5 * L + 5) + 2) + 3 := by
  intro q hq
  rcases List.mem_map.1 hq with ⟨_, hnum, rfl⟩
  rcases List.mem_iff_getElem.1 hnum with ⟨idx, hidx, rfl⟩
  have hbd_num : num_l[idx].natAbs ≤ k.factorial * H ^ k := Int.ofNat_le.1 <| by
    simpa only [Int.natCast_natAbs, List.getD_eq_getElem num_l 0 hidx] using hbd ⟨idx, hlen ▸ hidx⟩
  have hbd_sum : num_l.sum.natAbs ≤ k * (k.factorial * H ^ k) := Int.ofNat_le.1 <| by
    rw [Int.natAbs_of_nonneg hpos.le, ← List.ofFn_getD_eq_of_length (l := num_l) 0 hlen,
      List.sum_ofFn]
    exact (Finset.sum_le_sum fun i' _ => (le_abs_self _).trans (hbd i')).trans (by simp)
  have hbase_sz : (k.factorial * H ^ k).size ≤ k * (5 * L + 4) + 2 := by
    have := Nat.size_mul_le k.factorial (H ^ k)
    have := Nat.size_factorial_le k
    have := Nat.size_pow_le H k
    have := Nat.size_le_self k
    nlinarith
  have hsum_sz : num_l.sum.natAbs.size ≤ k * (5 * L + 5) + 2 := by
    have := (Nat.size_le_size hbd_sum).trans (Nat.size_mul_le _ _)
    have := Nat.size_le_self k
    nlinarith
  have hnum_sz : num_l[idx].natAbs.size ≤ k * (5 * L + 5) + 2 := by
    have := (Nat.size_le_size hbd_num).trans hbase_sz
    nlinarith
  exact (length_encRat_le _
    (Rat.natAbs_num_divInt_le _ _ hpos.ne') (Rat.den_divInt_le _ _ hpos.ne')).trans (by omega)

private lemma witness_length_arith {m n L ax ay : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hrc : 38 * m * n + 1 ≤ L)
    (hx : ax ≤ m * (6 * (m * (5 * L + 5) + 2) + 7))
    (hy : ay ≤ n * (6 * (n * (5 * L + 5) + 2) + 7)) :
    2 * ax + 1 + ay ≤ 120 * L ^ 3 + 400 * L + 100 := by
  have side_bd {k a : ℕ} (hk : 38 * k ≤ L) (ha : a ≤ k * (6 * (k * (5 * L + 5) + 2) + 7)) :
      a ≤ 2 * L ^ 3 + L := by
    have hk2 : 1444 * k ^ 2 ≤ L ^ 2 := by nlinarith
    have hk2L : 1444 * (k ^ 2 * L) ≤ L ^ 3 := by nlinarith
    have hL2 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have := side_bd (by nlinarith) hx
  have := side_bd (by nlinarith) hy
  omega

private lemma extractSide_spec {m n k H L : ℕ} (S : IntSystem m n k)
    {T : List ℕ} (hT : IsBasisList m n k T)
    (hnum_nn : ∀ i : Fin k, 0 ≤ basisSignNum S.M S.b (finsetOfList m n T) hT.card i)
    (hS_pos : 0 < ∑ i : Fin k, basisSignNum S.M S.b (finsetOfList m n T) hT.card i)
    (hbd : ∀ i : Fin k,
      |basisSignNum S.M S.b (finsetOfList m n T) hT.card i| ≤ ((k.factorial * H ^ k : ℕ) : ℤ))
    (hkL : k ≤ L) (hH_sz : H.size ≤ 4 * L + 4) :
    let v := normalizeRatList (extractStrategyNum k S.rows S.rhs T)
    v.length = k ∧ (∀ q ∈ v, 0 ≤ q) ∧ v.sum = 1 ∧
      (strategyVec v : Fin k → ℝ) =
        (fun i => ((basisSignNum S.M S.b (finsetOfList m n T) hT.card i : ℤ) : ℝ) /
          ((∑ i : Fin k, basisSignNum S.M S.b (finsetOfList m n T) hT.card i : ℤ) : ℝ)) ∧
      (encList encRat v).length ≤ k * (6 * (k * (5 * L + 5) + 2) + 7) := by
  intro v
  obtain ⟨hnum_len, hnum_get⟩ := extractStrategyNum_spec S hT
  have hS_eq : (extractStrategyNum k S.rows S.rhs T).sum =
      ∑ i : Fin k, basisSignNum S.M S.b (finsetOfList m n T) hT.card i := by
    rw [← List.ofFn_getD_eq_of_length 0 hnum_len, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => hnum_get i
  obtain ⟨hv_len, hv_nn, hv_sum, hv_get⟩ :=
    normalizeRatList_spec hnum_len (fun i => hnum_get i ▸ hnum_nn i) (hS_eq ▸ hS_pos)
  have hB := strategy_pair_size_bd hkL hH_sz hnum_len (fun i => hnum_get i ▸ hbd i) (hS_eq ▸ hS_pos)
  refine ⟨hv_len, hv_nn, hv_sum, funext fun i => by
      rw [strategyVec_apply, hv_get i, hnum_get i, hS_eq]
      simp only [Rat.cast_div, Rat.cast_intCast],
    (hv_len ▸ length_encList_le encRat v hB).trans (Nat.mul_le_mul_left _ (by omega))⟩

/-! ### Section 3: Main soundness and complexity-class theorems -/

/-- Every vertex solving `endOfLineRel vertexLen pred succ c` extracts via `extractNash` to a
solution of `BimatrixNash c`. -/
theorem extractNash_sound {c : BimatrixCode} {u : List Bool}
    (hu : endOfLineRel vertexLen pred succ c u) :
    BimatrixNash c (extractNash (c, u)) := by
  by_cases hwb : c.wellFormedB = true
  · have hc : c.WellFormed := (wellFormed_iff_wellFormedB c).2 hwb
    obtain ⟨hT₁, hT₂, hfb₁, hfb₂, huniv, hne0⟩ := endOfLineRel_stepGraph_complete_basis hc hu
    obtain ⟨hnumP_nn, hS₁_pos, hP_bd, hnumQ_nn, hS₂_pos, hQ_bd, hNashPos⟩ :=
      BimatrixGame.isNash_extractNum hc.1 hc.2.1 (one_le_clearDenomBound c.toMatA c.toMatB)
        (fun i j => ⟨(clearDenomPos_bounds _ _ i j).1, (clearDenomPos_bounds _ _ i j).2.1⟩)
        (fun i j => ⟨(clearDenomPos_bounds _ _ i j).2.2.1, (clearDenomPos_bounds _ _ i j).2.2.2⟩)
        hfb₁ hfb₂ huniv hne0
    have hrc := dims_le_length_encBimatrix hc
    have hH_size := HVal_eq_clearDenomBound hc ▸ size_HVal_le hc
    obtain ⟨hx_len, hx_nn, hx_sum, hx_getR, hlen_x⟩ := extractSide_spec
      ⟨intMatP (clearDenomPosB c.toMatA c.toMatB), intRhsP c.rows c.cols,
        allRowsP c, allIntRhsP c, allRowsP_spec hc,
        getD_map_range_sumElim (fun i => ite_eq_left i.isLt) (fun _ => by simp)⟩
      hT₁ hnumP_nn hS₁_pos hP_bd (by nlinarith [hc.2.1]) hH_size
    obtain ⟨hy_len, hy_nn, hy_sum, hy_getR, hlen_y⟩ := extractSide_spec
      ⟨intMatQ (clearDenomPosA c.toMatA c.toMatB), intRhsQ c.rows c.cols,
        allRowsQ c, allIntRhsQ c, allRowsQ_spec hc,
        getD_map_range_sumElim (fun i => ite_eq_left i.isLt) (fun _ => by simp)⟩
      hT₂ hnumQ_nn hS₂_pos hQ_bd (by nlinarith [hc.1]) hH_size
    let x := normalizeRatList
      (extractStrategyNum c.rows (allRowsP c) (allIntRhsP c) (decodeBasis c false u))
    let y := normalizeRatList
      (extractStrategyNum c.cols (allRowsQ c) (allIntRhsQ c) (decodeBasis c true u))
    have hw_eq : extractNash (c, u) = encWitness ⟨x, y⟩ := by simp [extractNash, hwb, x, y]
    simp only [BimatrixNash, hwb, ite_true, witnessPoly_eval]
    refine ⟨?_, ⟨x, y⟩, hw_eq, isRationalNash_of_toGame_isNash hx_len hy_len hx_nn hx_sum
      hy_nn hy_sum ?_⟩
    · rw [hw_eq, encWitness_apply]
      change (encProd (encList encRat) (encList encRat) (x, y)).length ≤ _
      rw [length_encProd]
      exact witness_length_arith hc.1 hc.2.1 hrc hlen_x hlen_y
    · rw [hx_getR, hy_getR]
      exact (BimatrixGame.isNash_clearDenomPos c.toMatA c.toMatB _ _).1 hNashPos
  · simp only [BimatrixNash, extractNash, Bool.eq_false_iff.2 hwb, Bool.false_eq_true, ite_false]

/-- Every solution witness of a well-formed game decodes to a Nash equilibrium of `c.toGame`. -/
theorem BimatrixNash.isNash {c : BimatrixCode} {w : List Bool}
    (hc : c.WellFormed) (hw : BimatrixNash c w) :
    ∃ s : StrategyPair, w = encWitness s ∧ c.toGame.IsNash (strategyVec s.x) (strategyVec s.y) := by
  simp only [BimatrixNash, (wellFormed_iff_wellFormedB c).1 hc, ite_true] at hw
  obtain ⟨-, s, rfl, hrat⟩ := hw
  exact ⟨s, rfl, hrat.toGame_isNash⟩

/-- Two-player rational Nash equilibrium search-reduces in polynomial time to the canonical
PPAD problem `endOfLineRel vertexLen pred succ`. -/
theorem BimatrixNash_searchReducible_endOfLineRel :
    SearchReducible encBimatrix encBimatrix BimatrixNash (endOfLineRel vertexLen pred succ) :=
  .of_isTotalSearch (isTotalSearch_endOfLineRel (length_stepGraph false)) ComputableInPolyTime.id'
    extractNash_polytime fun _ _ hw => extractNash_sound hw

/-- **Two-player rational Nash equilibrium is in `PPAD`.** -/
theorem BimatrixNash_mem_PPAD : BimatrixNash ∈ PPAD encBimatrix :=
  mem_PPAD.2 ⟨BimatrixNash_mem_FNP, vertexLen, pred, succ,
    by polytime [vertexLen], stepGraph_polytime true, stepGraph_polytime false,
    length_stepGraph true, length_stepGraph false,
    BimatrixNash_searchReducible_endOfLineRel⟩

/-- **Two-player rational Nash equilibrium is in `TFNP`** (and hence total by Brouwer /
Lemke–Howson). -/
theorem BimatrixNash_mem_TFNP : BimatrixNash ∈ TFNP encBimatrix :=
  PPAD_subset_TFNP BimatrixNash_mem_PPAD

/-- **Totality of two-player Nash:** every encoded rational game has a valid rational Nash
equilibrium witness (or empty witness on malformed inputs). -/
theorem BimatrixNash_isTotalSearch : IsTotalSearch BimatrixNash :=
  BimatrixNash_mem_TFNP.2

/-- **Reduction to circuit `EndOfLine`:** two-player rational Nash search-reduces in polynomial
time to canonical circuit `EndOfLine`. -/
theorem BimatrixNash_searchReducible_EndOfLine :
    SearchReducible encBimatrix encEndOfLine BimatrixNash EndOfLine :=
  EndOfLine_searchComplete.2 _ _ BimatrixNash_mem_PPAD

end Cslib.GameTheory.BimatrixCode
