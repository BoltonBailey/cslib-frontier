/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Protocol
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Linear-Algebraic Masking and Disjoint-Support Bound for String OT

Internal algebraic and probabilistic support for the unconditional UC realization of fixed-length
string OT (`CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/Realize.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.StringOT.branchMat`: systematic `l × (2l + M)` binary matrices
  `[I_l | H | 0]` (`false`) and `[0 | H | I_l]` (`true`).
* `Cslib.Crypto.Protocols.UC.StringOT.IsSurjOn`: full-row-rank condition on unrevealed coordinates.
* `Cslib.Crypto.Protocols.UC.StringOT.GoodMatrices`: disjoint-support non-collapsing property for
  `(H₀, H₁)`.
* `Cslib.Crypto.Protocols.UC.StringOT.affSet`, `fibSet`: affine cosets and linear fibers for
  mask-preimage sampling.

## Main results

* `Cslib.Crypto.Protocols.UC.StringOT.maskMsg_ofFn`: exact agreement between `maskMsg` and matrix
  multiplication by `branchMat`.
* `Cslib.Crypto.Protocols.UC.StringOT.isSurjOn_branchMat_empty`, `goodMatrices_implies_surj`,
  `prob_not_goodMatrices_le`: rank criterion and `2^{-(κ + 1)}` failure probability bound for
  `M = 6l + 3(κ + 1)`.
* `Cslib.Crypto.Protocols.UC.StringOT.uniform_fibSet_eq_bind_insert`,
  `uniform_affSet_eq_bind_insert`, `uniform_mask_disintegrate`: exact coset and fiber
  disintegration laws.
-/

public section

namespace Cslib.Crypto.Protocols.UC.StringOT

open Cslib.BitString
open Cslib.BitString.LinearHash
open Cslib.Probability
open scoped Matrix NNReal ENNReal

/-! ### Systematic branch matrices -/

/-- Systematic branch matrix `[I_l | H | 0]` (`false`) or `[0 | H | I_l]` (`true`). -/
@[expose] def branchMat (b : Bool) (l M : ℕ) (H : Fin l → BitString M) :
    Fin l → BitString (2 * l + M) := fun j i =>
  if _ : i.val < l then
    if !b then decide (j.val = i.val) else false
  else if _ : i.val < l + M then
    H j ⟨i.val - l, by omega⟩
  else
    if b then decide (j.val = i.val - (l + M)) else false

/-- Left systematic block `[0, l)` of `branchMat b l M H`. -/
@[scoped grind =] theorem branchMat_left (b : Bool) (l M : ℕ) (H : Fin l → BitString M)
    (j : Fin l) (i : Fin (2 * l + M)) (hi : i.val < l) :
    branchMat b l M H j i = if !b then decide (j.val = i.val) else false := by
  simp [branchMat, hi]

/-- Middle linear-hash block `[l, l + M)` of `branchMat b l M H`. -/
@[scoped grind =] theorem branchMat_mid (b : Bool) (l M : ℕ) (H : Fin l → BitString M)
    (j : Fin l) (t : Fin M) :
    branchMat b l M H j ⟨l + t.val, by omega⟩ = H j t := by
  simp only [branchMat, show ¬ (l + t.val < l) by omega, show l + t.val < l + M by omega,
    ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Right systematic block `[l + M, 2 * l + M)` of `branchMat b l M H`. -/
@[scoped grind =] theorem branchMat_right (b : Bool) (l M : ℕ) (H : Fin l → BitString M)
    (j : Fin l) (i : Fin l) :
    branchMat b l M H j ⟨l + M + i.val, by omega⟩ =
      if b then decide (j.val = i.val) else false := by
  simp only [branchMat, show ¬ (l + M + i.val < l) by omega,
    show ¬ (l + M + i.val < l + M) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem ofList_branchHead_ofFn (b : Bool) (l M : ℕ) (r : BitString (2 * l + M)) :
    ofList l (branchHead b l M (List.ofFn r)) =
      fun j : Fin l => if b then r ⟨l + M + j.val, by omega⟩ else r ⟨j.val, by omega⟩ := by
  funext j
  cases b <;> simp [ofList, List.getD_eq_getElem?_getD, j.isLt,
    show j.val < 2 * l + M by omega, show l + M + j.val < 2 * l + M by omega]

private theorem branchMid_ofFn (l M : ℕ) (r : BitString (2 * l + M)) :
    branchMid l M (List.ofFn r) = List.ofFn (fun t : Fin M => r ⟨l + t.val, by omega⟩) :=
  List.ext_getElem (by simp [branchMid]; omega) fun _ _ _ => by simp [branchMid]

/-- Inner product of row `j` of systematic branch matrix `branchMat b l M H` with mask vector
`r`. -/
theorem branchMat_dotProduct (b : Bool) (l M : ℕ) (H : Fin l → BitString M)
    (r : BitString (2 * l + M)) (j : Fin l) :
    branchMat b l M H j ⬝ᵥ r =
      (if b then r ⟨l + M + j.val, by omega⟩ else r ⟨j.val, by omega⟩) +
        H j ⬝ᵥ (fun t : Fin M => r ⟨l + t.val, by omega⟩) := by
  let e : Fin ((l + M) + l) ≃ Fin (2 * l + M) := finCongr (by omega)
  rw [dotProduct, ← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_add]
  have hdiag (f : Fin l → Bool) : (∑ i : Fin l, (decide (j.val = i.val) && f i)) = f j :=
    (Finset.sum_eq_single j
      (fun i _ hij => by simp [Fin.val_ne_of_ne hij.symm, Bool.zero_eq_false]) (by simp)).trans
      (by simp)
  cases b <;> simp [e, finCongr, Fin.castAdd, Fin.castLE, Fin.natAdd, branchMat_left, branchMat_mid,
    branchMat_right, Bool.mul_eq_and, hdiag, dotProduct, Bool.add_eq_xor, Bool.xor_comm]

/-- `branchMask` on `List.ofFn r` equals `LinearHash.hash` of `branchMat`. -/
private theorem branchMask_ofFn (b : Bool) (l M : ℕ) (seed : List Bool)
    (r : BitString (2 * l + M)) :
    branchMask b l M seed (List.ofFn r) =
      List.ofFn (LinearHash.hash (branchMat b l M (block (ofList (l * M) seed))) r) := by
  simp only [branchMask, branchMid_ofFn, wordHash_eq_ofFn, listXor_pair, ofList_ofFn,
    ofList_branchHead_ofFn]
  exact congrArg List.ofFn <| funext fun j => (branchMat_dotProduct ..).symm

/-- `maskMsg` on `List.ofFn r` equals `ofList l m + hash (branchMat ...) r`. -/
theorem maskMsg_ofFn (b : Bool) (l M : ℕ) (m seed : List Bool)
    (r : BitString (2 * l + M)) :
    maskMsg b l M m seed (List.ofFn r) =
      List.ofFn (ofList l m +
        LinearHash.hash (branchMat b l M (block (ofList (l * M) seed))) r) := by
  simp only [maskMsg, branchMask_ofFn, listXor_pair, ofList_ofFn]

/-! ### Full-row-rank surjectivity on unrevealed coordinates -/

/-- Zero out the revealed coordinates `S` of a bit vector. -/
@[expose] def maskAt {N : ℕ} (S : Finset (Fin N)) (x : BitString N) : BitString N :=
  fun i => if i ∈ S then false else x i

/-- Pointwise evaluation of `maskAt S x`. -/
@[simp, scoped grind =] theorem maskAt_apply {N : ℕ} (S : Finset (Fin N)) (x : BitString N)
    (i : Fin N) : maskAt S x i = if i ∈ S then false else x i := rfl

/-- Zeroing out the empty revealed set leaves `x` unchanged. -/
@[simp, scoped grind =] theorem maskAt_empty {N : ℕ} (x : BitString N) :
    maskAt ∅ x = x :=
  funext fun _ => rfl

/-- `A` is surjective when restricted to the unrevealed coordinates `Sᶜ`. -/
@[expose] def IsSurjOn {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N)) : Prop :=
  Function.Surjective fun x : BitString N => LinearHash.hash A (maskAt S x)

/-- Surjectivity on unrevealed coordinates is antitone in the revealed set `S`. -/
theorem isSurjOn_antitone {l N : ℕ} {A : Fin l → BitString N} {S T : Finset (Fin N)}
    (hST : S ⊆ T) (hT : IsSurjOn A T) : IsSurjOn A S := fun y =>
  let ⟨x, hx⟩ := hT y
  ⟨maskAt T x, by simpa only [show maskAt S (maskAt T x) = maskAt T x from funext fun _ => by grind]
    using hx⟩

/-- On `S = ∅`, both systematic branch matrices are surjective for every hash key `H`. -/
theorem isSurjOn_branchMat_empty (b : Bool) (l M : ℕ) (H : Fin l → BitString M) :
    IsSurjOn (branchMat b l M H) ∅ := fun y =>
  ⟨fun i => if h1 : i.val < l then if !b then y ⟨i.val, h1⟩ else false
      else if _ : i.val < l + M then false
      else if b then y ⟨i.val - (l + M), by omega⟩ else false,
    funext fun j => by
      simp only [maskAt_empty, LinearHash.hash, branchMat_dotProduct]
      cases b <;> simp [j.isLt, show ¬ (l + M + j.val < l) by omega,
        show ¬ (l + M + j.val < l + M) by omega, dotProduct, Bool.mul_eq_and, Bool.zero_eq_false]⟩

/-- Rank criterion over `GF(2)`: `A` is surjective outside `S` iff every nonzero row combination
has a `true` entry outside `S`. -/
private theorem isSurjOn_iff_forall_ne_zero {l N : ℕ}
    (A : Fin l → BitString N) (S : Finset (Fin N)) :
    IsSurjOn A S ↔ ∀ u : BitString l, u ≠ 0 → ∃ i : Fin N, i ∉ S ∧ (∑ j, u j * A j i) = true := by
  let H : Matrix (Fin l) (Fin N) Bool := Matrix.of fun j i => if i ∈ S then false else A j i
  have hmul : (fun x : BitString N => LinearHash.hash A (maskAt S x)) = H.mulVecLin := by
    funext x j
    simp only [LinearHash.hash, dotProduct, Matrix.mulVecLin_apply, Matrix.mulVec, H,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi, Bool.mul_eq_and]
  have htop : LinearMap.range H.mulVecLin = ⊤ ↔ orthogonal (LinearMap.range H.mulVecLin) = ⊥ :=
    ⟨fun h => (Submodule.eq_bot_iff _).mpr fun y hy => funext fun j => by
        simpa [single_dotProduct] using
          mem_orthogonal.mp hy (Pi.single j 1) (h.symm ▸ Submodule.mem_top),
     fun h => (orthogonal_orthogonal_bool _).symm.trans (h ▸ by ext; simp [mem_orthogonal])⟩
  rw [IsSurjOn, hmul, ← LinearMap.range_eq_top, htop,
    show orthogonal (LinearMap.range H.mulVecLin) = LinearMap.ker H.transpose.mulVecLin by
      simpa [Matrix.transpose_transpose] using orthogonal_range_transpose_mulVecLin H.transpose,
    Submodule.eq_bot_iff]
  have hval (u : BitString l) (i : Fin N) :
      H.transpose.mulVec u i = if i ∈ S then false else ∑ j, u j * A j i := by
    by_cases hi : i ∈ S <;> simp [Matrix.mulVec, dotProduct, H, hi, mul_comm, Bool.mul_eq_and]
  refine ⟨fun hker u hu => ?_, fun h u hu => by_contra fun hu0 => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (mt (hker u) hu)
    have hvi : H.transpose.mulVec u i = true := Bool.eq_true_of_not_eq_false hi
    by_cases hiS : i ∈ S
    · simp [hval, hiS] at hvi
    · exact ⟨i, hiS, by simpa [hval, hiS] using hvi⟩
  · obtain ⟨i, _, _⟩ := h u hu0
    have : H.transpose.mulVec u i = false := congrFun hu i
    grind [hval u i]

/-! ### Disjoint-support non-collapsing matrices and `2^{-(κ + 1)}` failure bound -/

/-- Every pair of nonzero linear combinations of rows of `(H₀, H₁)` shares at least one coordinate
where both evaluate to `true`. -/
@[expose] def GoodMatrices {l M : ℕ} (H₀ H₁ : Fin l → BitString M) : Prop :=
  ∀ u v : BitString l, u ≠ 0 → v ≠ 0 →
    ∃ t : Fin M, (∑ j, u j * H₀ j t) = true ∧ (∑ j, v j * H₁ j t) = true

/-- Under `GoodMatrices H₀ H₁`, for any disjoint revealed sets `S₀, S₁`, at least one branch
matrix remains surjective on its unrevealed coordinates. -/
theorem goodMatrices_implies_surj {l M : ℕ} {H₀ H₁ : Fin l → BitString M}
    (hgood : GoodMatrices H₀ H₁) {S₀ S₁ : Finset (Fin (2 * l + M))} (hdisj : Disjoint S₀ S₁) :
    IsSurjOn (branchMat false l M H₀) S₀ ∨ IsSurjOn (branchMat true l M H₁) S₁ := by
  by_contra hnot
  simp only [not_or, isSurjOn_iff_forall_ne_zero, not_forall, not_exists, not_and] at hnot
  obtain ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩ := hnot
  obtain ⟨t, ht0, ht1⟩ := hgood u v hu hv
  have hmem (b : Bool) (H' : Fin l → BitString M) (w : BitString l)
      {S' : Finset (Fin (2 * l + M))}
      (hw : ∀ i ∉ S', (∑ j, w j * branchMat b l M H' j i) ≠ true)
      (ht : (∑ j, w j * H' j t) = true) :
      (⟨l + t.val, by omega⟩ : Fin (2 * l + M)) ∈ S' :=
    by_contra fun hn => hw _ hn ((Finset.sum_congr rfl fun _ _ => by rw [branchMat_mid]).trans ht)
  exact Finset.disjoint_left.mp hdisj (hmem false H₀ u huS ht0) (hmem true H₁ v hvS ht1)

/-- Exactly `3 ^ M` pairs in `BitString M × BitString M` are pointwise disjoint. -/
theorem card_disjoint_bitPair (M : ℕ) :
    (Finset.univ.filter fun p : BitString M × BitString M =>
      ∀ t : Fin M, ¬ (p.1 t = true ∧ p.2 t = true)).card = 3 ^ M := by
  simpa only [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card {ab : Bool × Bool // ¬ (ab.1 = true ∧ ab.2 = true)} = 3 by decide] using
    Fintype.card_congr (show {p : BitString M × BitString M //
        ∀ t : Fin M, ¬ (p.1 t = true ∧ p.2 t = true)} ≃
        (Fin M → {ab : Bool × Bool // ¬ (ab.1 = true ∧ ab.2 = true)}) from
      { toFun p t := ⟨(p.val.1 t, p.val.2 t), p.prop t⟩
        invFun f := ⟨(fun t => (f t).val.1, fun t => (f t).val.2), fun t => (f t).prop⟩
        left_inv _ := rfl, right_inv _ := rfl })

private theorem prob_pair_disjoint_fixed {l M : ℕ} (u v : BitString l)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (PMF.uniformOfFintype ((Fin l → BitString M) × (Fin l → BitString M))).toOuterMeasure
      {p | ∀ t : Fin M, ¬ ((∑ j, u j * p.1 j t) = true ∧ (∑ j, v j * p.2 j t) = true)} =
      ((3 : ℝ≥0∞) / 4) ^ M := by
  let Φ : ((Fin l → BitString M) × (Fin l → BitString M)) →+ (BitString M × BitString M) :=
    { toFun p := (fun t => ∑ j, u j * p.1 j t, fun t => ∑ j, v j * p.2 j t)
      map_zero' := by ext t <;> simp
      map_add' p q := by ext t <;> simp [mul_add, Finset.sum_add_distrib] }
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hv
  have hsum (w : BitString l) (j' : Fin l) (hj' : w j' ≠ 0) (c : Bool) :
      (∑ j, w j * (if j = j' then c else false)) = c :=
    (Finset.sum_eq_single j' (fun _ _ h => by simp [h, Bool.mul_eq_and, Bool.zero_eq_false])
      (by simp)).trans (by simp [Bool.eq_true_of_not_eq_false hj', Bool.mul_eq_and])
  have hsurj : Function.Surjective Φ := fun ⟨a, b⟩ =>
    ⟨(fun j t => if j = j₀ then a t else false, fun j t => if j = j₁ then b t else false),
      Prod.ext (funext fun t => hsum u j₀ hj₀ (a t)) (funext fun t => hsum v j₁ hj₁ (b t))⟩
  rw [show {p | ∀ t : Fin M, ¬ ((∑ j, u j * p.1 j t) = true ∧ (∑ j, v j * p.2 j t) = true)} =
      Φ ⁻¹' {q | ∀ t : Fin M, ¬ (q.1 t = true ∧ q.2 t = true)} from rfl,
    ← PMF.toOuterMeasure_map_apply, Probability.PMF.uniformOfFintype_map_addHom Φ hsurj,
    PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, Set.mem_ofPred_eq,
    card_disjoint_bitPair, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ← mul_pow, show (2 * 2 : ℕ) = 4 by norm_num, ENNReal.div_eq_inv_mul]
  push_cast
  rw [mul_pow, ENNReal.inv_pow, mul_comm]

private theorem prob_not_goodMatrices_fintype_le (l κ : ℕ) :
    let M := 6 * l + 3 * (κ + 1)
    (PMF.uniformOfFintype ((Fin l → BitString M) × (Fin l → BitString M))).toOuterMeasure
        {p | ¬ GoodMatrices p.1 p.2} ≤ (2 : ℝ≥0∞)⁻¹ ^ (κ + 1) := by
  intro M
  let μ := PMF.uniformOfFintype ((Fin l → BitString M) × (Fin l → BitString M))
  let Q := {q : BitString l × BitString l // q.1 ≠ 0 ∧ q.2 ≠ 0}
  let E (q : Q) : Set ((Fin l → BitString M) × (Fin l → BitString M)) :=
    {p | ∀ t : Fin M, ¬ ((∑ j, q.val.1 j * p.1 j t) = true ∧ (∑ j, q.val.2 j * p.2 j t) = true)}
  calc μ.toOuterMeasure {p | ¬ GoodMatrices p.1 p.2}
      ≤ μ.toOuterMeasure (⋃ q : Q, E q) := μ.toOuterMeasure.mono fun p hp => by
        simp only [Set.mem_ofPred_eq, GoodMatrices, not_forall, not_exists, not_and] at hp
        obtain ⟨u, v, hu, hv, h⟩ := hp
        exact Set.mem_iUnion.mpr ⟨⟨(u, v), hu, hv⟩, fun t ⟨h1, h2⟩ => h t h1 h2⟩
    _ ≤ ∑' q : Q, μ.toOuterMeasure (E q) := MeasureTheory.measure_iUnion_le _
    _ = (Fintype.card Q : ℝ≥0∞) * ((3 : ℝ≥0∞) / 4) ^ M := by
        rw [tsum_fintype, Finset.sum_congr rfl fun q _ =>
          prob_pair_disjoint_fixed _ _ q.prop.1 q.prop.2]
        simp
    _ ≤ (4 : ℝ≥0∞) ^ l * ((3 : ℝ≥0∞) / 4) ^ M := by
        gcongr
        exact_mod_cast (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, ← mul_pow])
    _ = (4 * ((3 : ℝ≥0∞) / 4) ^ 6) ^ l * (((3 : ℝ≥0∞) / 4) ^ 3) ^ (κ + 1) := by
        rw [pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
    _ ≤ 1 ^ l * ((2 : ℝ≥0∞)⁻¹) ^ (κ + 1) := by
        gcongr <;> (ennreal_to_real; norm_num)
    _ = (2 : ℝ≥0∞)⁻¹ ^ (κ + 1) := by rw [one_pow, one_mul]

/-- Uniform independent `(seed0, seed1)` of length `l * (6 * l + 3 * (κ + 1))` fail
`GoodMatrices` with probability at most `2^{-(κ + 1)}`. -/
theorem prob_not_goodMatrices_le (l κ : ℕ) :
    let M := 6 * l + 3 * (κ + 1)
    ((uniformList (l * M)).bind fun s0 =>
      (uniformList (l * M)).map fun s1 => (s0, s1)).toOuterMeasure
        {p | ¬ GoodMatrices (block (ofList (l * M) p.1)) (block (ofList (l * M) p.2))} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (κ + 1) := by
  intro M
  rw [show (uniformList (l * M)).bind (fun s0 => (uniformList (l * M)).map fun s1 => (s0, s1)) =
      (PMF.uniformOfFintype ((Fin l → BitString M) × (Fin l → BitString M))).map
        fun p => (List.ofFn (blocksEquiv.symm p.1), List.ofFn (blocksEquiv.symm p.2)) from by
      rw [← PMF.uniformOfFintype_prod]
      simp only [uniformList, ← PMF.uniformOfFintype_map_equiv blocksEquiv.symm, PMF.bind_map,
        PMF.map_bind, PMF.map_comp, Function.comp_def],
    PMF.toOuterMeasure_map_apply]
  simpa only [Set.preimage_ofPred_eq, ofList_ofFn, block_blocksEquiv_symm] using
    prob_not_goodMatrices_fintype_le l κ

/-! ### Affine coset and linear fiber disintegration -/

/-- All `N`-bit vectors agreeing with `k` on revealed indices `S`. -/
@[expose] def affSet {N : ℕ} (S : Finset (Fin N)) (k : BitString N) : Finset (BitString N) :=
  Finset.univ.filter fun r => ∀ i ∈ S, r i = k i

/-- `affSet S k` is always nonempty (witnessed by `k`). -/
theorem affSet_nonempty {N : ℕ} (S : Finset (Fin N)) (k : BitString N) :
    (affSet S k).Nonempty :=
  ⟨k, by simp [affSet]⟩

/-- `affSet ∅ k` is the full space `Finset.univ`. -/
@[scoped grind =] theorem affSet_empty {N : ℕ} (k : BitString N) :
    affSet ∅ k = Finset.univ := by
  ext r
  simp [affSet]

/-- All `N`-bit vectors in `affSet S k` whose `A`-hash equals `y`. -/
@[expose] def fibSet {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N)) (k : BitString N)
    (y : BitString l) : Finset (BitString N) :=
  (affSet S k).filter fun r => LinearHash.hash A r = y

/-- Membership in `fibSet A S k y`: agreement with `k` on `S` and `A`-hash equal to `y`. -/
@[simp, scoped grind =] theorem mem_fibSet {l N : ℕ} {A : Fin l → BitString N}
    {S : Finset (Fin N)} {k : BitString N} {y : BitString l} {r : BitString N} :
    r ∈ fibSet A S k y ↔ (∀ i ∈ S, r i = k i) ∧ LinearHash.hash A r = y := by
  simp [fibSet, affSet]

private def kerSet {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N)) :
    Finset (BitString N) :=
  fibSet A S 0 0

private theorem kerSet_nonempty {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N)) :
    (kerSet A S).Nonempty :=
  ⟨0, mem_fibSet.mpr ⟨fun _ _ => rfl, funext fun j => by simp [LinearHash.hash, dotProduct]⟩⟩

@[local simp, local grind =]
private theorem hash_add {l N : ℕ} (A : Fin l → BitString N) (x y : BitString N) :
    LinearHash.hash A (x + y) = LinearHash.hash A x + LinearHash.hash A y := by
  funext j
  simp [LinearHash.hash, dotProduct_add]

private theorem card_fibSet_eq_card_kerSet {l N : ℕ} {A : Fin l → BitString N}
    {S : Finset (Fin N)} (hsurj : IsSurjOn A S) (k : BitString N) (y : BitString l) :
    (fibSet A S k y).card = (kerSet A S).card := by
  obtain ⟨x₀, hx₀⟩ := hsurj (y + LinearHash.hash A k)
  let r₀ : BitString N := k + maskAt S x₀
  have hr₀ : (∀ i ∈ S, r₀ i = k i) ∧ LinearHash.hash A r₀ = y :=
    ⟨fun i hi => by simp [r₀, hi, Bool.add_eq_xor], by
      simpa [r₀, add_comm y, BitString.add_cancel_left] using
        congrArg (LinearHash.hash A k + ·) hx₀⟩
  exact Finset.card_bij (fun r _ => r + r₀)
    (fun _ hr => mem_fibSet.mpr ⟨fun i hi => by simp [(mem_fibSet.mp hr).1 i hi, hr₀.1 i hi,
        Bool.add_eq_xor, Bool.zero_eq_false], by simp [(mem_fibSet.mp hr).2, hr₀.2]⟩)
    (fun _ _ _ _ h => by simpa [BitString.add_cancel_right] using congrArg (· + r₀) h)
    (fun z hz => ⟨z + r₀, mem_fibSet.mpr ⟨fun i hi => by simp [(mem_fibSet.mp hz).1 i hi,
        hr₀.1 i hi], by simp [(mem_fibSet.mp hz).2, hr₀.2]⟩, BitString.add_cancel_right z r₀⟩)

/-- When `A` is surjective outside `S`, every fiber `fibSet A S k y` is nonempty. -/
theorem fibSet_nonempty {l N : ℕ} {A : Fin l → BitString N} {S : Finset (Fin N)}
    (hsurj : IsSurjOn A S) (k : BitString N) (y : BitString l) :
    (fibSet A S k y).Nonempty :=
  Finset.card_pos.mp <| (card_fibSet_eq_card_kerSet hsurj k y).symm ▸ (kerSet_nonempty A S).card_pos

/-- Disintegration of a uniform distribution on `A` along a map `f : α → β` with constant positive
fiber cardinality `c`. -/
theorem uniformOfFinset_bind_fibers {α β : Type*} [DecidableEq β]
    [Fintype β] [Nonempty β] (A : Finset α) (hA : A.Nonempty) (f : α → β) (c : ℕ) (hc : 0 < c)
    (hfib : ∀ b : β, (A.filter fun a => f a = b).card = c) :
    PMF.uniformOfFinset A hA =
      (PMF.uniformOfFintype β).bind fun b =>
        PMF.uniformOfFinset (A.filter fun a => f a = b)
          (Finset.card_pos.mp (by rw [hfib b]; exact hc)) := by
  have hcard : A.card = Fintype.card β * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    simp [hfib]
  ext a
  rw [PMF.uniformOfFinset_apply, PMF.bind_apply,
    tsum_eq_single (f a) fun b hb => by simp [PMF.uniformOfFinset_apply, Ne.symm hb],
    PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply, hfib, hcard, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  by_cases ha : a ∈ A <;> simp [ha]

/-- Disintegration of `uniformOfFinset (affSet S k)` by `LinearHash.hash A`. -/
private theorem uniform_affSet_eq_bind_fibSet {l N : ℕ} {A : Fin l → BitString N}
    {S : Finset (Fin N)} (hsurj : IsSurjOn A S) (k : BitString N) :
    PMF.uniformOfFinset (affSet S k) (affSet_nonempty S k) =
      (PMF.uniformOfFintype (BitString l)).bind fun y =>
        PMF.uniformOfFinset (fibSet A S k y) (fibSet_nonempty hsurj k y) :=
  uniformOfFinset_bind_fibers (affSet S k) (affSet_nonempty S k) (LinearHash.hash A)
    (kerSet A S).card (kerSet_nonempty A S).card_pos (card_fibSet_eq_card_kerSet hsurj k)

private theorem filter_fibSet_eq_insert {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N))
    (k : BitString N) (y : BitString l) (idx : Fin N) (hidx : idx ∉ S) (bit : Bool) :
    (fibSet A S k y).filter (fun r => r idx = bit) =
      fibSet A (insert idx S) (Function.update k idx bit) y := by
  ext r
  simp only [Finset.mem_filter, mem_fibSet, Finset.mem_insert]
  grind [Function.update_self, Function.update_of_ne]

/-- A vector `r` in `fibSet A S k y` remains in the updated fiber when coordinate `idx ∉ S` is
revealed with value `r idx`. -/
theorem fibSet_mem_insert_self {l N : ℕ} {A : Fin l → BitString N}
    {S : Finset (Fin N)} {k : BitString N} {y : BitString l} {r : BitString N} {idx : Fin N}
    (hidx : idx ∉ S) (hr : r ∈ fibSet A S k y) :
    r ∈ fibSet A (insert idx S) (Function.update k idx (r idx)) y :=
  filter_fibSet_eq_insert A S k y idx hidx (r idx) ▸ Finset.mem_filter.mpr ⟨hr, rfl⟩

/-- Disintegration of `uniformOfFinset (fibSet A S k y)` by revealing one coordinate `idx ∉ S`. -/
theorem uniform_fibSet_eq_bind_insert {l N : ℕ} {A : Fin l → BitString N}
    {S : Finset (Fin N)} {idx : Fin N} (hidx : idx ∉ S) (hsurj : IsSurjOn A (insert idx S))
    (k : BitString N) (y : BitString l) :
    PMF.uniformOfFinset (fibSet A S k y)
        (fibSet_nonempty (isSurjOn_antitone (Finset.subset_insert idx S) hsurj) k y) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        PMF.uniformOfFinset (fibSet A (insert idx S) (Function.update k idx bit) y)
          (fibSet_nonempty hsurj _ y) :=
  (uniformOfFinset_bind_fibers (fibSet A S k y)
    (fibSet_nonempty (isSurjOn_antitone (Finset.subset_insert idx S) hsurj) k y)
    (fun r => r idx) (kerSet A (insert idx S)).card (kerSet_nonempty A (insert idx S)).card_pos
    fun bit => (congrArg Finset.card (filter_fibSet_eq_insert A S k y idx hidx bit)).trans
      (card_fibSet_eq_card_kerSet hsurj _ y)).trans <|
    Probability.PMF.bind_congr_on_support _ _ _ fun bit _ =>
      by simp only [filter_fibSet_eq_insert A S k y idx hidx bit]

/-- Disintegration of `uniformOfFinset (affSet S k)` by revealing one coordinate `idx ∉ S`. -/
theorem uniform_affSet_eq_bind_insert {N : ℕ} {S : Finset (Fin N)} {idx : Fin N}
    (hidx : idx ∉ S) (k : BitString N) :
    PMF.uniformOfFinset (affSet S k) (affSet_nonempty S k) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        PMF.uniformOfFinset (affSet (insert idx S) (Function.update k idx bit))
          (affSet_nonempty _ _) := by
  have hfib (T : Finset (Fin N)) (v : BitString N) : fibSet (Fin.elim0 : Fin 0 → _) T v 0 =
      affSet T v := Finset.ext fun r => by simp [fibSet, Subsingleton.elim (LinearHash.hash _ r) 0]
  simpa only [hfib] using uniform_fibSet_eq_bind_insert (A := (Fin.elim0 : Fin 0 → _)) hidx
    (fun _ => ⟨0, funext fun j => Fin.elim0 j⟩) k 0

/-- Exact disintegration of masked ciphertext `maskMsg b l M m seed (List.ofFn r)` into uniform
`ct ~ uniformList l` and conditional preimage `r ~ fibSet A S k (ofList l ct + ofList l m)`. -/
theorem uniform_mask_disintegrate {l M : ℕ} (b : Bool) (m seed : List Bool)
    {S : Finset (Fin (2 * l + M))} {k : BitString (2 * l + M)}
    (hsurj : IsSurjOn (branchMat b l M (block (ofList (l * M) seed))) S)
    {β : Type*} (f : List Bool → BitString (2 * l + M) → PMF β) :
    (PMF.uniformOfFinset (affSet S k) (affSet_nonempty S k)).bind
      (fun r => f (maskMsg b l M m seed (List.ofFn r)) r) =
    (uniformList l).bind fun ct =>
      (PMF.uniformOfFinset
        (fibSet (branchMat b l M (block (ofList (l * M) seed))) S k
          (ofList l ct + ofList l m))
        (fibSet_nonempty hsurj k _)).bind (fun r => f ct r) := by
  rw [uniform_affSet_eq_bind_fibSet hsurj k, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun y _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun r hr => by
      rw [maskMsg_ofFn,
        (mem_fibSet.mp ((PMF.mem_support_uniformOfFinset_iff _ _).mp hr)).2]).trans ?_
  rw [← Probability.PMF.uniformOfFintype_bind_add_left (ofList l m), uniformList, PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun ct _ => by
    simp only [Function.comp_apply, BitString.add_cancel_left, ofList_ofFn]
    rw [add_comm (ofList l m) ct]

end Cslib.Crypto.Protocols.UC.StringOT
