/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.LinearCode
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Friedman Hamming-ball linear-code matrix rigidity and Justesen bounds

For an `m × n` generator matrix `G` over a field whose nonzero left linear combinations `u ᵥ* G`
have Hamming weight at least `d`, partitioning the rows into `(r + 1)`-row blocks yields the
classical `Ω(m d / r)` Pudlák–Rödl bound
(`Cslib.ForMathlib.Matrix.linearCode_rigidity_ge_div_mul_dist` in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.LinearCode`). Over a finite field `F` of
cardinality `q = Fintype.card F`, Friedman [Friedman1993] sharpened this bound in the
intermediate rank regime by pruning to the `(K + 1) / 2` sparsest rows of the error matrix `G - L`
and injecting the radius-`t` Hamming ball on those coordinates into the row space of the
corresponding submatrix of a rank-`≤ r` approximation `L`, forcing the `q`-ary Hamming-ball volume
below `q ^ r`.

Instantiating the resulting pure-`ℕ` bound on `Cslib.ForMathlib.Matrix.justesenGenMatrix s` and
stacking three copies via `Cslib.ForMathlib.Matrix.justesenSquareMatrix s` [Justesen1972] proves
`3 * h * N ^ 2 ≤ 2048 * (r + h) * (justesenSquareMatrix s).rigidity r` for
`h = Nat.log 2 ((justesenInDim s + 1) / (4 * r)) ≥ 1` (`1 ≤ r ≤ (justesenInDim s + 1) / 8`),
giving `Ω(min(N ^ 2, (N ^ 2 / r) log₂ (N / r)))` unconditionally over `ZMod 2`. Compared with
`Cslib.ForMathlib.Matrix.justesenSquareMatrix_rigidity_logRank` (`3 * N ^ 2 ≤ 2048 * R` for
`r ≤ Nat.log 2 (justesenInDim s) / 2`) and
`Cslib.ForMathlib.Matrix.justesenSquareMatrix_rigidity_allRank` (`3 * N ^ 2 ≤ 1024 * (r + 1) * R`
for `r + 1 ≤ justesenInDim s / 2`), this bound improves on `allRank` whenever
`2 * (r + h) < h * (r + 1)` (requiring `3 ≤ r` and `3 ≤ h`; at `r = 1` or `h ∈ {1, 2}` the ratio
`h * (r + 1) / (2 * (r + h))` is at most `1`), achieving `143 / 30 > 4.766×` at `s = 1, r = 64`
(`h = 11`), `455 / 46 > 9.891×` at `s = 2, r = 64` (`h = 28`), and a multiplicative
`Θ(log₂ (N / r))` gain across `Ω(log N) ≤ r = o(N)` (for instance `> 4 * s ×` at
`r = 2 ^ (8 * s)` for all `s ≥ 1`). Because `justesenSquareMatrix s` has rank at most
`justesenInDim s ≤ N / 3`, rigidity vanishes at `r ≥ justesenInDim s`, so Valiant's linear-rank
regime `r = Ω(N)` [Valiant1977] remains open.

## Main results

* `Cslib.ForMathlib.Matrix.friedman_hammingBall_le_pow_rank`: Friedman's Hamming-ball packing bound
  `∑_{j ≤ t} C((K + 1) / 2, j) (q - 1) ^ j ≤ q ^ r` whenever
  `2 * t * (G.rigidity r / (K / 2 + 1)) < d`.
* `Cslib.ForMathlib.Matrix.friedman_rigidity_log_lower_bound`: unconditional pure-`ℕ` logarithmic
  lower bounds `(d + 2 * (r / h + 1) - 1) / (2 * (r / h + 1)) * (K / 2 + 1) ≤ G.rigidity r` and
  `h * K * d ≤ 4 * (r + h) * G.rigidity r` whenever `2 * r * q ^ h ≤ (K + 1) / 2`.
* `Cslib.ForMathlib.Matrix.friedman_exists_row_hammingDist_ge`: per-row `ℓ_∞` error lower bound
  showing every `L` of rank at most `r` has a row `i` with
  `d ≤ 2 * (r / h + 1) * hammingDist (G i) (L i)` whenever `2 * r * q ^ h ≤ K`.
* `Cslib.ForMathlib.Matrix.justesenSquareMatrix_rigidity_friedman`: explicit `ZMod 2` Justesen
  square-matrix rigidity
  `3 * h * justesenDim s ^ 2 ≤ 2048 * (r + h) * (justesenSquareMatrix s).rigidity r`.

## References

* [J. Friedman, *A note on matrix rigidity*][Friedman1993]
* [J. Justesen, *A class of constructive asymptotically good algebraic codes*][Justesen1972]
* [S. V. Lokam, *Complexity lower bounds using linear algebra*][Lokam2009]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

open Matrix Finset

namespace Cslib.ForMathlib.Matrix

/-! ### Private Hamming-ball and binomial helpers -/

/-- Exact cardinality of the radius-`j` Hamming sphere in `Fin m → F`. -/
private theorem card_hammingSphere_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ m j : ℕ,
      #(univ.filter fun w : Fin m → F => hammingNorm w = j) =
        m.choose j * (Fintype.card F - 1) ^ j
  | 0, 0 => by
    have hsub : (univ.filter fun w : Fin 0 → F => hammingNorm w = 0) = univ :=
      filter_true_of_mem fun w _ =>
        Nat.eq_zero_of_le_zero (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin 0))
    rw [hsub, card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.choose_zero_right,
      pow_zero, mul_one]
  | 0, k + 1 => by
    have hempty : (univ.filter fun w : Fin 0 → F => hammingNorm w = k + 1) = ∅ := by
      refine filter_eq_empty_iff.2 fun w _ hw => ?_
      have hle : hammingNorm w ≤ 0 :=
        hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin 0)
      omega
    rw [hempty, card_empty, Nat.choose_zero_succ, zero_mul]
  | m + 1, j => by
    let consVec : F → (Fin m → F) → Fin (m + 1) → F := @Fin.cons m (fun _ => F)
    have hcons_norm (a : F) (w : Fin m → F) :
        hammingNorm (consVec a w) = (if a = 0 then 0 else 1) + hammingNorm w := by
      rw [hammingNorm, card_filter, Fin.sum_univ_succ]
      simp only [consVec, Fin.cons_zero, Fin.cons_succ, ← card_filter, hammingNorm]
      by_cases ha : a = 0 <;> simp only [ha, ne_eq, not_true_eq_false, not_false_eq_true,
        ↓reduceIte]
    have hbij :
        #(univ.filter fun v : Fin (m + 1) → F => hammingNorm v = j) =
          ∑ a : F, ∑ w : Fin m → F, if hammingNorm (consVec a w) = j then 1 else 0 := by
      rw [card_filter,
        ← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => F)) _ _ fun _ => rfl,
        Fintype.sum_prod_type]
      rfl
    rw [hbij, ← add_sum_erase univ _ (mem_univ (0 : F))]
    have hzero :
        (∑ w : Fin m → F, if hammingNorm (consVec (0 : F) w) = j then 1 else 0) =
          m.choose j * (Fintype.card F - 1) ^ j := by
      simp_rw [hcons_norm]
      simp only [↓reduceIte, zero_add, ← card_filter]
      exact card_hammingSphere_eq m j
    rw [hzero]
    cases j with
    | zero =>
      have hnonzero :
          ∑ a ∈ univ.erase (0 : F),
              (∑ w : Fin m → F, if hammingNorm (consVec a w) = 0 then 1 else 0) = 0 := by
        refine sum_eq_zero fun a ha => sum_eq_zero fun w _ => ?_
        have ha0 : a ≠ 0 := ne_of_mem_erase ha
        rw [hcons_norm]
        simp only [ha0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, false_and]
      rw [hnonzero, add_zero, Nat.choose_zero_right, Nat.choose_zero_right, pow_zero, mul_one]
    | succ k =>
      have hnonzero :
          ∑ a ∈ univ.erase (0 : F),
              (∑ w : Fin m → F, if hammingNorm (consVec a w) = k + 1 then 1 else 0) =
            (Fintype.card F - 1) * (m.choose k * (Fintype.card F - 1) ^ k) := by
        have hinner (a : F) (ha : a ∈ univ.erase (0 : F)) :
            (∑ w : Fin m → F, if hammingNorm (consVec a w) = k + 1 then 1 else 0) =
              m.choose k * (Fintype.card F - 1) ^ k := by
          have ha0 : a ≠ 0 := ne_of_mem_erase ha
          have heq (w : Fin m → F) : (1 + hammingNorm w = k + 1) ↔ (hammingNorm w = k) := by omega
          simp_rw [hcons_norm]
          simp only [ha0, ↓reduceIte, heq, ← card_filter]
          exact card_hammingSphere_eq m k
        rw [sum_congr rfl hinner, sum_const, card_erase_of_mem (mem_univ (0 : F)), card_univ,
          smul_eq_mul]
      rw [hnonzero, Nat.choose_succ_succ']
      ring

/-- Exact cardinality of the radius-`t` Hamming ball in `Fin m → F`. -/
private theorem card_hammingBall_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (m t : ℕ) :
    #(univ.filter fun w : Fin m → F => hammingNorm w ≤ t) =
      ∑ j ∈ range (t + 1), m.choose j * (Fintype.card F - 1) ^ j := by
  have hpart :
      (univ.filter fun w : Fin m → F => hammingNorm w ≤ t) =
        (range (t + 1)).biUnion fun j => univ.filter fun w : Fin m → F => hammingNorm w = j := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨hammingNorm w, h, rfl⟩, fun ⟨_, hj, hw⟩ => hw ▸ hj⟩
  have hdisj : ((range (t + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun j => univ.filter fun w : Fin m → F => hammingNorm w = j := by
    intro j₁ _ j₂ _ hne
    refine disjoint_left.2 fun w hw₁ hw₂ => hne ?_
    exact (mem_filter.1 hw₁).2.symm.trans (mem_filter.1 hw₂).2
  rw [hpart, card_biUnion hdisj]
  exact sum_congr rfl fun j _ => card_hammingSphere_eq m j

/-- Core Hamming-ball packing bound on a subset of `K'` rows with per-row error at most `a`. -/
private theorem hammingBall_le_pow_rank_of_rowBound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {K' K N d r t a : ℕ} (G L : Matrix (Fin K) (Fin N) F)
    (hdist : ∀ u : Fin K → F, u ≠ 0 → d ≤ hammingNorm (u ᵥ* G))
    (hrk : L.rank ≤ r) (emb : Fin K' → Fin K) (hinj : Function.Injective emb)
    (hrow : ∀ u : Fin K', hammingNorm ((G - L) (emb u)) ≤ a)
    (hlt : 2 * t * a < d) :
    ∑ j ∈ range (t + 1), K'.choose j * (Fintype.card F - 1) ^ j ≤ Fintype.card F ^ r := by
  rw [← card_hammingBall_eq (F := F) K' t]
  let B := univ.filter fun w : Fin K' → F => hammingNorm w ≤ t
  let L' : Matrix (Fin K') (Fin N) F := L.submatrix emb id
  let φ : B → LinearMap.range L'.vecMulLinear :=
    fun w => ⟨w.val ᵥ* L', ⟨w.val, rfl⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ hφ
    by_contra hne
    have hw_ne : w₁.val ≠ w₂.val := fun h => hne (Subtype.ext h)
    let δ : Fin K' → F := w₁.val - w₂.val
    have hδ0 : δ ≠ 0 := sub_ne_zero.2 hw_ne
    have hL'0 : δ ᵥ* L' = 0 := by
      have heq : w₁.val ᵥ* L' = w₂.val ᵥ* L' := congrArg Subtype.val hφ
      rw [sub_vecMul, heq, sub_self]
    obtain ⟨x, hx0, hxM⟩ := exists_vecMul_eq_submatrix_of_injective (n := Fin N) hinj hδ0
    let S : Matrix (Fin K) (Fin N) F := G - L
    have hGS : x ᵥ* G = δ ᵥ* S.submatrix emb id := by
      have hsub : x ᵥ* S = x ᵥ* G - x ᵥ* L := vecMul_sub G L x
      rw [hxM L, hL'0, sub_zero] at hsub
      rw [← hsub, hxM S]
    have hsupp_δ : hammingNorm δ ≤ 2 * t := by
      have hw1 : hammingNorm w₁.val ≤ t := (mem_filter.1 w₁.property).2
      have hw2 : hammingNorm w₂.val ≤ t := (mem_filter.1 w₂.property).2
      have hcard : hammingNorm δ ≤ hammingNorm w₁.val + hammingNorm w₂.val :=
        card_filter_le_add univ fun u _ hdu => or_iff_not_imp_left.mpr fun h1 h2 =>
          hdu (by simp [δ, not_ne_iff.mp h1, h2])
      omega
    have hwt_S : hammingNorm (δ ᵥ* S.submatrix emb id) ≤ 2 * t * a := by
      let suppδ := univ.filter fun u : Fin K' => δ u ≠ 0
      have hsub_col :
          (univ.filter fun j : Fin N => (δ ᵥ* S.submatrix emb id) j ≠ 0) ⊆
            suppδ.biUnion fun u => univ.filter fun j : Fin N => S (emb u) j ≠ 0 := by
        intro j hj
        have hsum_ne : ∑ u : Fin K', δ u * S (emb u) j ≠ 0 := (mem_filter.1 hj).2
        obtain ⟨u, -, hu_ne⟩ := exists_ne_zero_of_sum_ne_zero hsum_ne
        exact mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ u, left_ne_zero_of_mul hu_ne⟩,
          mem_filter.2 ⟨mem_univ j, right_ne_zero_of_mul hu_ne⟩⟩
      calc hammingNorm (δ ᵥ* S.submatrix emb id)
          ≤ #(suppδ.biUnion fun u => univ.filter fun j : Fin N => S (emb u) j ≠ 0) :=
            card_le_card hsub_col
        _ ≤ ∑ u ∈ suppδ, hammingNorm (S (emb u)) := card_biUnion_le
        _ ≤ ∑ _u ∈ suppδ, a := sum_le_sum fun u _ => hrow u
        _ = hammingNorm δ * a := by rw [sum_const, smul_eq_mul]; rfl
        _ ≤ (2 * t) * a := Nat.mul_le_mul_right a hsupp_δ
    have hd_le : d ≤ hammingNorm (δ ᵥ* S.submatrix emb id) := by
      rw [← hGS]
      exact hdist x hx0
    omega
  have hcardB : #B ≤ Fintype.card (LinearMap.range L'.vecMulLinear) := by
    rw [← Fintype.card_coe B]
    exact Fintype.card_le_of_injective φ hφ_inj
  have hfinrank : Module.finrank F (LinearMap.range L'.vecMulLinear) ≤ r := by
    rw [range_vecMulLinear, L'.finrank_span_range_row]
    exact (rank_submatrix_le_of_finite_width L emb id).trans hrk
  calc #B ≤ Fintype.card (LinearMap.range L'.vecMulLinear) := hcardB
    _ = Fintype.card F ^ Module.finrank F (LinearMap.range L'.vecMulLinear) :=
        Module.card_eq_pow_finrank
    _ ≤ Fintype.card F ^ r := Nat.pow_le_pow_right Fintype.card_pos hfinrank

/-- Shared Hamming-ball volume lower bound exceeding `q ^ r` when `2 * r * q ^ h ≤ M`. -/
private theorem pow_lt_hammingBall_of_scale {q r h M : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hh : 1 ≤ h) (hscale : 2 * r * q ^ h ≤ M) :
    let t := r / h + 1
    t ≤ M ∧ q ^ r < ∑ j ∈ range (t + 1), M.choose j * (q - 1) ^ j := by
  intro t
  have ht_le : t ≤ 2 * r := by
    have hdiv : r / h ≤ r := Nat.div_le_self r h
    dsimp only [t]
    omega
  have htq : q ^ h * t ≤ M := by
    calc q ^ h * t = t * q ^ h := mul_comm _ _
      _ ≤ (2 * r) * q ^ h := Nat.mul_le_mul_right _ ht_le
      _ ≤ M := hscale
  have hqh_pos : 1 ≤ q ^ h := Nat.one_le_pow h q (by omega)
  have htM : t ≤ M := by nlinarith
  have hht : r + 1 ≤ h * t := by
    have hdm := Nat.div_add_mod r h
    have hmod := Nat.mod_lt r hh
    dsimp only [t]
    nlinarith
  have hpow_lt : q ^ r < q ^ (r + 1) := by
    have hpos : 0 < q ^ r := Nat.pow_pos (by omega)
    rw [pow_succ']
    nlinarith
  have hchoose : q ^ (r + 1) ≤ M.choose t * (q - 1) ^ t := by
    have hq1 : 1 ≤ (q - 1) ^ t := Nat.one_le_pow t (q - 1) (by omega)
    calc q ^ (r + 1)
        ≤ q ^ (h * t) := Nat.pow_le_pow_right (by omega) hht
      _ = (q ^ h) ^ t * t.choose t := by rw [← pow_mul, Nat.choose_self, mul_one]
      _ ≤ (q ^ h * t).choose t := Nat.pow_mul_choose_le_choose_mul hqh_pos t t
      _ ≤ M.choose t := Nat.choose_le_choose t htq
      _ = M.choose t * 1 := (mul_one _).symm
      _ ≤ M.choose t * (q - 1) ^ t := Nat.mul_le_mul_left _ hq1
  have hterm : M.choose t * (q - 1) ^ t ≤ ∑ j ∈ range (t + 1), M.choose j * (q - 1) ^ j :=
    single_le_sum (f := fun j => M.choose j * (q - 1) ^ j) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (Nat.lt_succ_self t))
  exact ⟨htM, lt_of_lt_of_le hpow_lt (hchoose.trans hterm)⟩

/-! ### Public Friedman rigidity theorems -/

/-- **Friedman Hamming-ball packing bound** ([Friedman1993]). For any `K × N` generator matrix
`G` over a finite field `F` with minimum nonzero codeword weight at least `d`, if
`2 * t * (G.rigidity r / (K / 2 + 1)) < d`, then the volume of the radius-`t` Hamming ball in
`F ^ ((K + 1) / 2)` is at most `|F| ^ r`. -/
theorem friedman_hammingBall_le_pow_rank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {K N d r t : ℕ} (G : Matrix (Fin K) (Fin N) F)
    (hdist : ∀ u : Fin K → F, u ≠ 0 → d ≤ hammingNorm (u ᵥ* G))
    (hlt : 2 * t * (G.rigidity r / (K / 2 + 1)) < d) :
    ∑ j ∈ range (t + 1), ((K + 1) / 2).choose j * (Fintype.card F - 1) ^ j ≤
      Fintype.card F ^ r := by
  obtain ⟨L, hLrk, hGL⟩ := exists_rigidity_eq G r
  let S : Matrix (Fin K) (Fin N) F := G - L
  have hsumS : ∑ i : Fin K, hammingNorm (S i) = G.rigidity r := by
    rw [← hGL, diffCount_eq_sum]
    exact sum_congr rfl fun i _ => Cslib.ForMathlib.hammingNorm_sub (G i) (L i)
  let a : ℕ := G.rigidity r / (K / 2 + 1)
  let I_good : Finset (Fin K) := univ.filter fun i : Fin K => hammingNorm (S i) ≤ a
  let I_bad : Finset (Fin K) := univ.filter fun i : Fin K => ¬ hammingNorm (S i) ≤ a
  have hpart_card : #I_good + #I_bad = K := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin K)))
      (fun i : Fin K => hammingNorm (S i) ≤ a)
    rwa [card_univ, Fintype.card_fin] at h
  have hbad_sum : #I_bad * (a + 1) ≤ G.rigidity r := by
    calc #I_bad * (a + 1)
        = ∑ _i ∈ I_bad, (a + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ I_bad, hammingNorm (S i) := by
          refine sum_le_sum fun i hi => ?_
          have hnot : ¬ hammingNorm (S i) ≤ a := (mem_filter.1 hi).2
          omega
      _ ≤ ∑ i : Fin K, hammingNorm (S i) := sum_le_sum_of_subset (subset_univ _)
      _ = G.rigidity r := hsumS
  have hdiv_lt : G.rigidity r < (K / 2 + 1) * (a + 1) := by
    have hdm := Nat.div_add_mod (G.rigidity r) (K / 2 + 1)
    have hmod := Nat.mod_lt (G.rigidity r) (Nat.succ_pos (K / 2))
    dsimp only [a]
    nlinarith
  have hbad_le : #I_bad ≤ K / 2 := by nlinarith
  have hgood_ge : (K + 1) / 2 ≤ #I_good := by omega
  obtain ⟨I, hI_sub, hI_card⟩ := exists_subset_card_eq hgood_ge
  let eI : Fin ((K + 1) / 2) ≃ I :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hI_card])
  let emb : Fin ((K + 1) / 2) → Fin K := fun u => (eI u).val
  have hinj : Function.Injective emb := Subtype.val_injective.comp eI.injective
  have hrow (u : Fin ((K + 1) / 2)) : hammingNorm (S (emb u)) ≤ a :=
    (mem_filter.1 (hI_sub (eI u).property)).2
  exact hammingBall_le_pow_rank_of_rowBound G L hdist hLrk emb hinj hrow hlt

/-- **Friedman logarithmic linear-code rigidity lower bound** ([Friedman1993]). Over any finite
field `F`, whenever `2 * r * |F| ^ h ≤ (K + 1) / 2` (`r, h ≥ 1`), any `K × N` generator matrix `G`
of minimum nonzero codeword weight at least `d` satisfies both the exact ceiling-quotient bound
`(d + 2 * (r / h + 1) - 1) / (2 * (r / h + 1)) * (K / 2 + 1) ≤ G.rigidity r` and the unconditional
division-free bound `h * K * d ≤ 4 * (r + h) * G.rigidity r`. -/
theorem friedman_rigidity_log_lower_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {K N d r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hscale : 2 * r * Fintype.card F ^ h ≤ (K + 1) / 2)
    (G : Matrix (Fin K) (Fin N) F)
    (hdist : ∀ u : Fin K → F, u ≠ 0 → d ≤ hammingNorm (u ᵥ* G)) :
    (d + 2 * (r / h + 1) - 1) / (2 * (r / h + 1)) * (K / 2 + 1) ≤ G.rigidity r ∧
    h * K * d ≤ 4 * (r + h) * G.rigidity r := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨-, hball_gt⟩ := pow_lt_hammingBall_of_scale hq hr hh hscale
  let t : ℕ := r / h + 1
  let a : ℕ := G.rigidity r / (K / 2 + 1)
  have hd_le : d ≤ 2 * t * a := by
    by_contra hnot
    have hlt : 2 * t * a < d := Nat.lt_of_not_ge hnot
    exact absurd (friedman_hammingBall_le_pow_rank G hdist hlt) (not_le_of_gt hball_gt)
  have hceil : (d + 2 * t - 1) / (2 * t) ≤ a := by
    have hpos : 0 < 2 * t := Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos (r / h))
    have hmul_eq : (a + 1) * (2 * t) = 2 * t * a + 2 * t := by rw [add_one_mul, mul_comm a]
    have hlt_mul : d + 2 * t - 1 < (a + 1) * (2 * t) := by rw [hmul_eq]; omega
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hpos).2 hlt_mul)
  have hfirst : (d + 2 * t - 1) / (2 * t) * (K / 2 + 1) ≤ G.rigidity r := by
    calc (d + 2 * t - 1) / (2 * t) * (K / 2 + 1)
        ≤ a * (K / 2 + 1) := Nat.mul_le_mul_right _ hceil
      _ ≤ G.rigidity r := Nat.div_mul_le_self (G.rigidity r) (K / 2 + 1)
  have hKd : K * d ≤ 4 * t * G.rigidity r := by
    have ha_mul : a * (K / 2 + 1) ≤ G.rigidity r :=
      Nat.div_mul_le_self (G.rigidity r) (K / 2 + 1)
    have hK2 : K ≤ 2 * (K / 2 + 1) := by omega
    calc K * d ≤ (2 * (K / 2 + 1)) * (2 * t * a) := Nat.mul_le_mul hK2 hd_le
      _ = 4 * t * (a * (K / 2 + 1)) := by ring
      _ ≤ 4 * t * G.rigidity r := Nat.mul_le_mul_left _ ha_mul
  have hht_le : h * t ≤ r + h := by
    have hmul : h * (r / h) ≤ r := Nat.mul_div_le r h
    dsimp only [t]
    nlinarith
  have hsecond : h * K * d ≤ 4 * (r + h) * G.rigidity r := by
    calc h * K * d = h * (K * d) := by ring
      _ ≤ h * (4 * t * G.rigidity r) := Nat.mul_le_mul_left h hKd
      _ = 4 * (h * t) * G.rigidity r := by ring
      _ ≤ 4 * (r + h) * G.rigidity r :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hht_le)
  exact ⟨hfirst, hsecond⟩

/-- **Friedman per-row `ℓ_∞` error lower bound** ([Friedman1993]). Every matrix `L` of rank at
most `r` differs from a distance-`d` generator matrix `G` in at least `⌈d / (2 * (r / h + 1))⌉`
entries on some single row `i : Fin K` whenever `2 * r * |F| ^ h ≤ K`. -/
theorem friedman_exists_row_hammingDist_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {K N d r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (hscale : 2 * r * Fintype.card F ^ h ≤ K)
    (G L : Matrix (Fin K) (Fin N) F) (hdist : ∀ u : Fin K → F, u ≠ 0 → d ≤ hammingNorm (u ᵥ* G))
    (hrk : L.rank ≤ r) :
    ∃ i : Fin K, d ≤ 2 * (r / h + 1) * hammingDist (G i) (L i) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨htK, hball_gt⟩ := pow_lt_hammingBall_of_scale hq hr hh hscale
  let t : ℕ := r / h + 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le (Nat.succ_pos (r / h)) htK
  by_contra hno
  push Not at hno
  obtain ⟨i₀, -, hmax⟩ := exists_max_image univ (fun i : Fin K => hammingDist (G i) (L i))
    ⟨⟨0, hK_pos⟩, mem_univ _⟩
  let a : ℕ := hammingDist (G i₀) (L i₀)
  have hrow (i : Fin K) : hammingNorm ((G - L) i) ≤ a :=
    (Cslib.ForMathlib.hammingNorm_sub (G i) (L i)).trans_le (hmax i (mem_univ i))
  have hle :=
    hammingBall_le_pow_rank_of_rowBound G L hdist hrk id Function.injective_id hrow (hno i₀)
  exact absurd hle (not_le_of_gt hball_gt)

/-- **Friedman `Ω(min(N ^ 2, (N ^ 2 / r) log₂ (N / r)))` rigidity on explicit `ZMod 2` Justesen
square matrices** (`1 ≤ r ≤ (justesenInDim s + 1) / 8`). Beats
`Cslib.ForMathlib.Matrix.justesenSquareMatrix_rigidity_allRank` whenever
`2 * (r + h) < h * (r + 1)` (`143 / 30 > 4.766×` at `s = 1, r = 64` and `455 / 46 > 9.891×` at
`s = 2, r = 64`), gaining `Θ(log₂ (N / r))` across `Ω(log N) ≤ r = o(N)` (whereas at `r = 1` or
`h ∈ {1, 2}` the ratio `h * (r + 1) / (2 * (r + h))` is at most `1`, and
`Cslib.ForMathlib.Matrix.justesenSquareMatrix_rigidity_logRank` already gives
`3 * N ^ 2 ≤ 2048 * R` for `r ≤ Nat.log 2 (justesenInDim s) / 2`). -/
theorem justesenSquareMatrix_rigidity_friedman {s r : ℕ} (hr : 1 ≤ r)
    (hh : 1 ≤ Nat.log 2 ((justesenInDim s + 1) / (4 * r))) :
    let h := Nat.log 2 ((justesenInDim s + 1) / (4 * r))
    3 * h * justesenDim s ^ 2 ≤ 2048 * (r + h) * (justesenSquareMatrix s).rigidity r := by
  intro h
  have hs : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    subst hs0
    have hdim0 : justesenInDim 0 = 0 := by simp [justesenInDim]
    rw [hdim0, zero_add, Nat.div_eq_of_lt (by omega : 1 < 4 * r), Nat.log_zero_right] at hh
    omega
  obtain ⟨h3le, hle4⟩ := justesenInDim_bounds hs
  have hscale : 2 * r * Fintype.card (ZMod 2) ^ h ≤ (justesenInDim s + 1) / 2 := by
    rw [ZMod.card 2]
    have hq_ne : (justesenInDim s + 1) / (4 * r) ≠ 0 := by
      intro h0
      rw [h0, Nat.log_zero_right] at hh
      omega
    have hpow_le : 2 ^ h ≤ (justesenInDim s + 1) / (4 * r) := Nat.pow_log_le_self 2 hq_ne
    have hmul4 : 2 ^ h * (4 * r) ≤ justesenInDim s + 1 :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 4 * r)).1 hpow_le
    exact (Nat.le_div_iff_mul_le Nat.zero_lt_two).2 (by nlinarith)
  have hfriedman := (friedman_rigidity_log_lower_bound hr hh hscale
    (justesenGenMatrix s) (justesenGenMatrix_dist hs)).2
  have hstack : 3 * (justesenGenMatrix s).rigidity r ≤ (justesenSquareMatrix s).rigidity r := by
    rw [justesenSquareMatrix_eq]
    exact mul_rigidity_le_stackRows h3le (justesenGenMatrix s) r
  have hd_mul : justesenDim s ≤ 128 * ((justesenDim s + 127) / 128) := by omega
  have hN2 : justesenDim s ^ 2 ≤
      512 * (justesenInDim s * ((justesenDim s + 127) / 128)) := by
    calc justesenDim s ^ 2 = justesenDim s * justesenDim s := sq _
      _ ≤ (4 * justesenInDim s) * (128 * ((justesenDim s + 127) / 128)) :=
          Nat.mul_le_mul hle4 hd_mul
      _ = 512 * (justesenInDim s * ((justesenDim s + 127) / 128)) := by ring
  calc 3 * h * justesenDim s ^ 2
      ≤ 3 * h * (512 * (justesenInDim s * ((justesenDim s + 127) / 128))) :=
        Nat.mul_le_mul_left _ hN2
    _ = 1536 * (h * justesenInDim s * ((justesenDim s + 127) / 128)) := by ring
    _ ≤ 1536 * (4 * (r + h) * (justesenGenMatrix s).rigidity r) :=
        Nat.mul_le_mul_left 1536 hfriedman
    _ = 2048 * (r + h) * (3 * (justesenGenMatrix s).rigidity r) := by ring
    _ ≤ 2048 * (r + h) * (justesenSquareMatrix s).rigidity r :=
        Nat.mul_le_mul_left _ hstack

end Cslib.ForMathlib.Matrix

end
