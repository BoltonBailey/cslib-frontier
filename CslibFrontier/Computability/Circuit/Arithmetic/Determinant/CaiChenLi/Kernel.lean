/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.CaiChenLi.Deformation
import CslibFrontier.Tactic.FinsetCard

/-!
# Order-0 kernel and matrix-vector identities for the two-parameter permanent deformation

This internal helper module establishes the order-0 linear algebra for this library's
two-parameter permanent deformation in characteristic `≠ 2` (`CaiChenLi.Deformation`): the kernel
characterization
`ker (cclH K n 0) = span {cclV K n k | 2 ≤ k.val}`, scaled formulas for `(cclH K n 0).mulVec`,
the order-0 preimage identity `(cclH K n 0).mulVec (cclZ K n) = cclG K n 0`, orthogonality of
`cclV` to `cclG K n 0` and `cclG K n 1`, and `∑_{k ≥ 2} cclV K n k = coeff 0 (cclPSPoint K n)`
when `(n : K) - 1 = 0`. (The preimages `cclZ1` and `cclW`, Case 2 identities, and Schur complement
live in `CaiChenLi.Preimages` and `CaiChenLi.Schur`.)

## Main results

* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclH_zero_mulVec_cclV`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclH_zero_ker`: kernel characterization of
  `cclH K n 0`.
* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclH_zero_mulVec_cclZ`: order-0 preimage identity
  `(cclH K n 0).mulVec (cclZ K n) = cclG K n 0`.
* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclG_zero_dot_cclV`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclG_one_dot_cclV`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.ccl_sum_cclV_eq_coeff_zero`: gradient orthogonality
  and Case 2 sum identity.
-/

public section

namespace Cslib.Circuits.Arithmetic.CaiChenLi.Internal

/-! ### Sum-splitting, binomial, symmetry, and sparse dot-product helpers -/

/-- Membership `i ∈ cclT n` from `2 ≤ i.val`. -/
lemma cclFin_mem_cclT_of_ge {n : ℕ} {i : Fin n} (hi : 2 ≤ i.val) : i ∈ cclT n :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩

/-- Membership `i ∈ cclS n` from `i.val ≠ 0`. -/
lemma cclFin_mem_cclS_of_ne {n : ℕ} {i : Fin n} (hi : i.val ≠ 0) : i ∈ cclS n :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩

/-- Cardinality of `{k : Fin n // 2 ≤ k.val}` is `n - 2` for `4 ≤ n`. -/
lemma cclCard_ge2 {n : ℕ} (hn : 4 ≤ n) : Fintype.card {k : Fin n // 2 ≤ k.val} = n - 2 :=
  (Fintype.card_subtype _).trans (cclT_card hn)

/-- Distinctness `cclZ0 hn ≠ cclZ1Idx hn`. -/
lemma cclZ0_ne_cclZ1Idx {n : ℕ} (hn : 4 ≤ n) : cclZ0 hn ≠ cclZ1Idx hn := fun h =>
  Nat.zero_ne_one (congrArg Fin.val h)

/-- `cclZ0 hn ∉ cclT n`. -/
private lemma cclZ0_notMem_cclT {n : ℕ} (hn : 4 ≤ n) : cclZ0 hn ∉ cclT n := fun h => by
  have := (Finset.mem_filter.1 h).2; dsimp only [cclZ0] at this; omega

/-- `cclZ1Idx hn ∉ cclT n`. -/
private lemma cclZ1Idx_notMem_cclT {n : ℕ} (hn : 4 ≤ n) : cclZ1Idx hn ∉ cclT n := fun h => by
  have := (Finset.mem_filter.1 h).2; dsimp only [cclZ1Idx] at this; omega

/-- Split a sum over `Fin n` into `0`, `1`, and `cclT n`. -/
lemma sum_fin_split2 {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 4 ≤ n)
    (f : Fin n → M) :
    ∑ i : Fin n, f i = f (cclZ0 hn) + f (cclZ1Idx hn) + ∑ i ∈ cclT n, f i := by
  have hu : Finset.univ = insert (cclZ0 hn) (insert (cclZ1Idx hn) (cclT n)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, cclZ0, cclZ1Idx, cclT,
      Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
    omega
  have h0 : cclZ0 hn ∉ insert (cclZ1Idx hn) (cclT n) := fun h =>
    (Finset.mem_insert.1 h).elim (cclZ0_ne_cclZ1Idx hn) (cclZ0_notMem_cclT hn)
  rw [hu, Finset.sum_insert h0, Finset.sum_insert (cclZ1Idx_notMem_cclT hn), add_assoc]

/-- Sum of a constant over `cclT n`. -/
lemma sum_cclT_const {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (c : RatFunc K) :
    ∑ _i ∈ cclT n, c = ((n : RatFunc K) - 2) * c := by
  rw [Finset.sum_const, cclT_card hn, nsmul_eq_mul, Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_ofNat]

/-- Sum of a constant over `(cclT n).erase k` for `2 ≤ k.val`. -/
lemma sum_cclT_erase_const {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) (c : RatFunc K) :
    ∑ _i ∈ (cclT n).erase k, c = ((n : RatFunc K) - 3) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (cclFin_mem_cclT_of_ge hk), cclT_card hn,
    show n - 2 - 1 = n - 3 by omega, nsmul_eq_mul, Nat.cast_sub (by omega : 3 ≤ n),
    Nat.cast_ofNat]

private lemma cclCard_le_sub_two {n : ℕ} (hn : 4 ≤ n) {U : Finset (Fin n)}
    (hU : U ⊆ cclS n) (h1 : cclZ1Idx hn ∉ U) : U.card ≤ n - 2 := by
  have hS := cclS_card hn
  have h1m := cclZ1Idx_mem_cclS hn
  finset_card

private lemma ccl_choose_two_sub {K : Type*} [Field K] {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n - 2) :
    ((n - 2 - r).choose 2 : RatFunc K) =
      ((n - 2).choose 2 : RatFunc K) - (r : RatFunc K) * ((n : RatFunc K) - 2) +
        ((r + 1).choose 2 : RatFunc K) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : (n - 2 - r).choose 2 = (n - 2 - (r + 1)).choose 2 + (n - 2 - (r + 1)) := by
      have he : n - 2 - r = (n - 2 - (r + 1)) + 1 := by omega
      rw [he, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hcast := congrArg (Nat.cast (R := RatFunc K)) hstep
    rw [Nat.cast_add, Nat.cast_sub (by omega : r + 1 ≤ n - 2), Nat.cast_sub hn,
      Nat.cast_ofNat] at hcast
    have hpas : (r + 2).choose 2 = (r + 1).choose 2 + (r + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hpasc := congrArg (Nat.cast (R := RatFunc K)) hpas
    rw [Nat.cast_add] at hpasc
    have ih' := ih (by omega)
    rw [show r + 1 + 1 = r + 2 by omega, hpasc]
    push_cast at hcast ⊢
    linear_combination -hcast + ih'

/-- Formula for `cclElem K 0 (cclS n \ U)`. -/
lemma cclElem_zero_sdiff {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (U : Finset (Fin n)) :
    cclElem K 0 (cclS n \ U) = if cclZ1Idx hn ∈ U then 1 else RatFunc.X := by
  rw [cclElem_zero hn]
  by_cases h : cclZ1Idx hn ∈ U
  · rw [ite_eq_right fun hm => (Finset.mem_sdiff.1 hm).2 h, ite_eq_left h]
  · rw [ite_eq_left (Finset.mem_sdiff.2 ⟨cclZ1Idx_mem_cclS hn, h⟩), ite_eq_right h]

/-- Formula for `cclElem K 1 (cclS n \ U)` when `U ⊆ cclS n`. -/
lemma cclElem_one_sdiff {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {U : Finset (Fin n)} (hU : U ⊆ cclS n) :
    let m : RatFunc K := (n : RatFunc K) - 2
    let r : RatFunc K := if cclZ1Idx hn ∈ U then (U.card : RatFunc K) - 1 else (U.card : RatFunc K)
    cclElem K 1 (cclS n \ U) =
      if cclZ1Idx hn ∈ U then m - r else (m - r) * RatFunc.X + 1 := by
  intro m r
  have h := cclElem_succ_sdiff (K := K) hn 0 hU
  rw [show (0 : ℕ) + 1 = 1 from rfl] at h
  rw [h, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one]
  by_cases h1 : cclZ1Idx hn ∈ U
  · have hle : U.card ≤ n - 1 := (Finset.card_le_card hU).trans_eq (cclS_card hn)
    simp only [h1, ↓reduceIte, m, r]
    rw [show n - 1 - U.card = n - U.card - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ n - U.card), Nat.cast_sub (by omega : U.card ≤ n),
      Nat.cast_one]
    ring
  · have hle : U.card ≤ n - 2 := cclCard_le_sub_two hn hU h1
    simp only [h1, ↓reduceIte, m, r]
    rw [Nat.choose_one_right, show (n - 2 - U.card : ℕ) = n - U.card - 2 by omega,
      Nat.cast_sub (by omega : 2 ≤ n - U.card), Nat.cast_sub (by omega : U.card ≤ n),
      Nat.cast_ofNat]
    ring

private lemma cclElem_succ_sdiff_rk {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (j : ℕ)
    {U : Finset (Fin n)} (hU : U ⊆ cclS n) :
    let rk : ℕ := if cclZ1Idx hn ∈ U then U.card - 1 else U.card
    rk ≤ n - 2 ∧
      cclElem K (j + 1) (cclS n \ U) =
        if cclZ1Idx hn ∈ U then ((n - 2 - rk).choose (j + 1) : RatFunc K)
        else ((n - 2 - rk).choose (j + 1) : RatFunc K) * RatFunc.X +
          ((n - 2 - rk).choose j : RatFunc K) := by
  intro rk
  by_cases h1 : cclZ1Idx hn ∈ U
  · have hle : U.card ≤ n - 1 := (Finset.card_le_card hU).trans_eq (cclS_card hn)
    have hpos : 1 ≤ U.card := Finset.card_pos.2 ⟨cclZ1Idx hn, h1⟩
    have hrk : rk = U.card - 1 := ite_eq_left h1
    refine ⟨by omega, ?_⟩
    rw [cclElem_succ_sdiff hn j hU]
    simp only [h1, ↓reduceIte, show n - 1 - U.card = n - 2 - rk by omega]
  · have hle : U.card ≤ n - 2 := cclCard_le_sub_two hn hU h1
    have hrk : rk = U.card := ite_eq_right h1
    refine ⟨hrk ▸ hle, ?_⟩
    rw [cclElem_succ_sdiff hn j hU]
    simp only [h1, ↓reduceIte, hrk]

/-- Characteristic-3-safe formula for `cclElem K 2 (cclS n \ U)` when `U ⊆ cclS n`. -/
lemma cclElem_two_sdiff {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {U : Finset (Fin n)} (hU : U ⊆ cclS n) :
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    let rk : ℕ := if cclZ1Idx hn ∈ U then U.card - 1 else U.card
    let r : RatFunc K := (rk : RatFunc K)
    let p2 : RatFunc K := c2 - r * m + ((rk + 1).choose 2 : RatFunc K)
    cclElem K 2 (cclS n \ U) =
      if cclZ1Idx hn ∈ U then p2 else p2 * RatFunc.X + (m - r) := by
  intro m c2 rk r p2
  obtain ⟨hrk, h⟩ := cclElem_succ_sdiff_rk (K := K) hn 1 hU
  rw [show (1 : ℕ) + 1 = 2 from rfl] at h
  rw [h, Nat.choose_one_right, ccl_choose_two_sub (by omega : 2 ≤ n) hrk,
    Nat.cast_sub hrk, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]

/-- Characteristic-3-safe formula for `9 * cclElem K 3 (cclS n \ U)` when `U ⊆ cclS n`. -/
lemma cclElem_three_sdiff_mul9 {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {U : Finset (Fin n)} (hU : U ⊆ cclS n) :
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    let rk : ℕ := if cclZ1Idx hn ∈ U then U.card - 1 else U.card
    let r : RatFunc K := (rk : RatFunc K)
    let p2 : RatFunc K := c2 - r * m + ((rk + 1).choose 2 : RatFunc K)
    9 * cclElem K 3 (cclS n \ U) =
      if cclZ1Idx hn ∈ U then 3 * (m - r - 2) * p2
      else 3 * (m - r - 2) * p2 * RatFunc.X + 9 * p2 := by
  intro m c2 rk r p2
  obtain ⟨hrk, h⟩ := cclElem_succ_sdiff_rk (K := K) hn 2 hU
  change rk ≤ n - 2 at hrk
  change cclElem K 3 (cclS n \ U) =
    if cclZ1Idx hn ∈ U then ((n - 2 - rk).choose 3 : RatFunc K)
    else ((n - 2 - rk).choose 3 : RatFunc K) * RatFunc.X +
      ((n - 2 - rk).choose 2 : RatFunc K) at h
  have h3 := ccl_three_mul_choose_three (K := K) (n - 2 - rk)
  rw [Nat.cast_sub hrk, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
    ccl_choose_two_sub (by omega : 2 ≤ n) hrk] at h3
  rw [h, ccl_choose_two_sub (by omega : 2 ≤ n) hrk]
  split_ifs
  · linear_combination 3 * h3
  · linear_combination 3 * RatFunc.X * h3

/-- Transpose equivariance of `(cclH K n d).mulVec` on arbitrary vectors. -/
private lemma cclH_mulVec_transpose_apply {K : Type*} [Field K] {n d : ℕ}
    (v : Fin n × Fin n → RatFunc K) (a : Fin n × Fin n) :
    (cclH K n d).mulVec v (a.2, a.1) = (cclH K n d).mulVec (fun p => v (p.2, p.1)) a := by
  simp only [Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun ⟨r, c⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [cclH_transpose a (c, r)]

/-- Transpose equivariance of `(cclH K n d).mulVec` on symmetric vectors. -/
lemma cclH_mulVec_transpose {K : Type*} [Field K] {n d : ℕ}
    {v : Fin n × Fin n → RatFunc K} (hv : ∀ p, v (p.2, p.1) = v p) (a : Fin n × Fin n) :
    (cclH K n d).mulVec v (a.2, a.1) = (cclH K n d).mulVec v a := by
  rw [cclH_mulVec_transpose_apply, show (fun p => v (p.2, p.1)) = v from funext hv]

/-- Swap symmetry for symmetric disjunctions `(P c ∧ Q r) ∨ (Q c ∧ P r)`. -/
lemma ccl_swap_pair_iff {α : Type*} (P Q : α → Prop) (r c : α) :
    (P c ∧ Q r) ∨ (Q c ∧ P r) ↔ (P r ∧ Q c) ∨ (Q r ∧ P c) :=
  ⟨fun h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩),
   fun h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩

/-- Transpose symmetry of `cclV K n k`. -/
lemma cclV_transpose {K : Type*} [Field K] {n : ℕ} (k : Fin n) (p : Fin n × Fin n) :
    cclV K n k (p.2, p.1) = cclV K n k p := by
  obtain ⟨r, c⟩ := p
  have h2 : (c.val = 0 ∧ r = k) ∨ (c = k ∧ r.val = 0) ∨ (c = k ∧ r = k) ↔
      (r.val = 0 ∧ c = k) ∨ (r = k ∧ c.val = 0) ∨ (r = k ∧ c = k) := by
    tauto
  dsimp only [cclV]
  rw [if_congr and_comm rfl
    (if_congr (ccl_swap_pair_iff (·.val = 0) (·.val = 1) r c) rfl
      (if_congr and_comm rfl (if_congr h2 rfl rfl)))]

/-- Transpose symmetry of `cclW K n k`. -/
lemma cclW_transpose {K : Type*} [Field K] {n : ℕ} (k : Fin n) (p : Fin n × Fin n) :
    cclW K n k (p.2, p.1) = cclW K n k p := by
  obtain ⟨r, c⟩ := p
  dsimp only [cclW]
  rw [if_congr and_comm rfl (if_congr (ccl_swap_pair_iff (·.val = 0) (·.val = 1) r c) rfl
    (if_congr (ccl_swap_pair_iff (·.val = 0) (· = k) r c) rfl
      (if_congr (ccl_swap_pair_iff (·.val = 1) (· = k) r c) rfl
        (if_congr (ccl_swap_pair_iff (·.val = 0) (2 ≤ ·.val) r c) rfl
          (if_congr (ccl_swap_pair_iff (·.val = 1) (2 ≤ ·.val) r c) rfl
            (if_congr (ccl_swap_pair_iff (2 ≤ ·.val) (· = k) r c)
              (if_congr eq_comm rfl rfl) rfl))))))]

/-- Transpose symmetry of `cclZ K n`. -/
lemma cclZ_transpose {K : Type*} [Field K] {n : ℕ} (p : Fin n × Fin n) :
    cclZ K n (p.2, p.1) = cclZ K n p := by
  obtain ⟨r, c⟩ := p
  dsimp only [cclZ]
  rw [if_congr and_comm rfl
    (if_congr (ccl_swap_pair_iff (·.val = 0) (·.val = 1) r c) rfl
      (if_congr and_comm rfl rfl))]

/-- Transpose symmetry of `cclZ1 K n`. -/
lemma cclZ1_transpose {K : Type*} [Field K] {n : ℕ} (p : Fin n × Fin n) :
    cclZ1 K n (p.2, p.1) = cclZ1 K n p := by
  obtain ⟨r, c⟩ := p
  dsimp only [cclZ1]
  rw [if_congr and_comm rfl (if_congr (ccl_swap_pair_iff (·.val = 0) (·.val = 1) r c) rfl
    (if_congr (ccl_swap_pair_iff (·.val = 0) (2 ≤ ·.val) r c) rfl
      (if_congr (ccl_swap_pair_iff (·.val = 1) (2 ≤ ·.val) r c) rfl rfl)))]

/-- `cclDiagWeight K (cclZ1Idx hn) = RatFunc.X`. -/
lemma cclD_one_eq {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    cclDiagWeight K (cclZ1Idx hn) = RatFunc.X := by
  simp only [cclDiagWeight, cclZ1Idx, ↓reduceIte]

/-- `cclDiagWeight K i = 1` whenever `i.val ≠ 1`. -/
lemma cclD_of_ne_one {K : Type*} [Field K] {n : ℕ} {i : Fin n} (hi : i.val ≠ 1) :
    cclDiagWeight K i = 1 := by
  simp only [cclDiagWeight, hi, ↓reduceIte]

/-- If `u` and `F` are transpose-symmetric on `ι × ι` and `u` vanishes on `Bᶜ × Bᶜ`, then
`dotProduct u F` splits into the `B × B` block plus twice the `B × Bᶜ` cross terms. -/
lemma dotProduct_symm_of_support_block {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (B : Finset ι) {u F : ι × ι → R}
    (hu : ∀ p, u (p.2, p.1) = u p) (hF : ∀ p, F (p.2, p.1) = F p)
    (hzero : ∀ i ∈ Bᶜ, ∀ j ∈ Bᶜ, u (i, j) = 0) :
    dotProduct u F =
      (∑ i ∈ B, ∑ j ∈ B, u (i, j) * F (i, j)) +
        2 * ∑ i ∈ Bᶜ, ∑ j ∈ B, u (j, i) * F (j, i) := by
  rw [dotProduct, Fintype.sum_prod_type, ← Finset.sum_add_sum_compl B]
  simp_rw [← Finset.sum_add_sum_compl B]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcc : ∑ i ∈ Bᶜ, ∑ j ∈ Bᶜ, u (i, j) * F (i, j) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
      rw [hzero i hi j hj, zero_mul]
  have hswap : ∑ i ∈ Bᶜ, ∑ j ∈ B, u (i, j) * F (i, j) =
      ∑ i ∈ Bᶜ, ∑ j ∈ B, u (j, i) * F (j, i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hu (j, i), hF (j, i)]
  rw [hcc, add_zero, hswap, Finset.sum_comm (s := B) (t := Bᶜ), two_mul, add_assoc]

private lemma cclZ_eq_single {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    cclZ K n =
      Pi.single (cclZ0 hn, cclZ0 hn) (-RatFunc.X⁻¹) +
        Pi.single (cclZ0 hn, cclZ1Idx hn) 1 +
        Pi.single (cclZ1Idx hn, cclZ0 hn) 1 +
        Pi.single (cclZ1Idx hn, cclZ1Idx hn) RatFunc.X := by
  ext ⟨r, c⟩
  simp only [cclZ, Pi.add_apply, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, cclZ0, cclZ1Idx]
  by_cases hr0 : r.val = 0 <;> by_cases hc0 : c.val = 0 <;>
    by_cases hr1 : r.val = 1 <;> by_cases hc1 : c.val = 1 <;>
    simp_all

private lemma cclV_eq_single {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) :
    cclV K n k =
      -cclZ K n - Pi.single (cclZ0 hn, cclZ0 hn) 1 +
        Pi.single (cclZ0 hn, k) 1 + Pi.single (k, cclZ0 hn) 1 + Pi.single (k, k) 1 := by
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hk0 : k.val ≠ 0 := by omega
  have hk1 : k.val ≠ 1 := by omega
  ext ⟨r, c⟩
  simp only [cclV, cclZ, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.single_apply, Prod.mk.injEq,
    Fin.ext_iff, cclZ0]
  by_cases h00 : r.val = 0 ∧ c.val = 0
  · simp only [h00, hk0.symm, and_self, and_false, false_and, ↓reduceIte, neg_neg, add_zero]
    field_simp [hs]
  · by_cases h01 : (r.val = 0 ∧ c.val = 1) ∨ (r.val = 1 ∧ c.val = 0)
    · rcases h01 with ⟨hr, hc⟩ | ⟨hr, hc⟩ <;> simp [hr, hc, hk0.symm, hk1.symm]
    · by_cases h11 : r.val = 1 ∧ c.val = 1
      · simp [h11.1, h11.2, hk1.symm]
      · by_cases h0k : r.val = 0 ∧ c.val = k.val
        · simp [h0k.1, h0k.2, hk0, hk0.symm, hk1]
        · by_cases hk0' : r.val = k.val ∧ c.val = 0
          · simp [hk0'.1, hk0'.2, hk0, hk0.symm, hk1]
          · by_cases hkk : r.val = k.val ∧ c.val = k.val
            · simp [hkk.1, hkk.2, hk0, hk1]
            · simp [h00, h01, h11, h0k, hk0', hkk]

private lemma dotProduct_cclZ_apply {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (f : Fin n × Fin n → RatFunc K) :
    dotProduct (cclZ K n) f =
      -RatFunc.X⁻¹ * f (cclZ0 hn, cclZ0 hn) + f (cclZ0 hn, cclZ1Idx hn) +
        f (cclZ1Idx hn, cclZ0 hn) + RatFunc.X * f (cclZ1Idx hn, cclZ1Idx hn) := by
  rw [cclZ_eq_single hn, add_dotProduct, add_dotProduct, add_dotProduct,
    single_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct]
  ring

private lemma dotProduct_cclV_apply {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) (f : Fin n × Fin n → RatFunc K) :
    dotProduct (cclV K n k) f =
      ((1 - RatFunc.X) / RatFunc.X) * f (cclZ0 hn, cclZ0 hn) -
        f (cclZ0 hn, cclZ1Idx hn) - f (cclZ1Idx hn, cclZ0 hn) -
        RatFunc.X * f (cclZ1Idx hn, cclZ1Idx hn) +
        f (cclZ0 hn, k) + f (k, cclZ0 hn) + f (k, k) := by
  rw [cclV_eq_single hn hk, add_dotProduct, add_dotProduct, add_dotProduct, sub_dotProduct,
    neg_dotProduct, dotProduct_cclZ_apply hn, single_dotProduct, single_dotProduct,
    single_dotProduct, single_dotProduct]
  field_simp [RatFunc.X_ne_zero (K := K)]
  ring

/-- Symmetric dot product of `cclV K n k` with a transpose-invariant vector. -/
lemma dotProduct_cclV_symm {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) {f : Fin n × Fin n → RatFunc K}
    (hf : ∀ p, f (p.2, p.1) = f p) :
    dotProduct (cclV K n k) f =
      ((1 - RatFunc.X) / RatFunc.X) * f (cclZ0 hn, cclZ0 hn) -
        2 * f (cclZ0 hn, cclZ1Idx hn) - RatFunc.X * f (cclZ1Idx hn, cclZ1Idx hn) +
        2 * f (cclZ0 hn, k) + f (k, k) := by
  rw [dotProduct_cclV_apply hn hk f, hf (cclZ1Idx hn, cclZ0 hn), hf (k, cclZ0 hn)]; ring

/-- Expanded entry formula for `(cclH K n d).mulVec (cclV K n k)`. -/
lemma mulVec_cclV_eq {K : Type*} [Field K] {n d : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) (a : Fin n × Fin n) :
    (cclH K n d).mulVec (cclV K n k) a =
      ((1 - RatFunc.X) / RatFunc.X) * cclH K n d a (cclZ0 hn, cclZ0 hn) -
        cclH K n d a (cclZ0 hn, cclZ1Idx hn) - cclH K n d a (cclZ1Idx hn, cclZ0 hn) -
        RatFunc.X * cclH K n d a (cclZ1Idx hn, cclZ1Idx hn) +
        cclH K n d a (cclZ0 hn, k) + cclH K n d a (k, cclZ0 hn) + cclH K n d a (k, k) := by
  change dotProduct (cclH K n d a) (cclV K n k) = _
  rw [dotProduct_comm, dotProduct_cclV_apply hn hk]

/-- Symmetric dot product of `cclZ K n` with a transpose-invariant vector. -/
lemma dotProduct_cclZ_symm {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {f : Fin n × Fin n → RatFunc K} (hf : ∀ p, f (p.2, p.1) = f p) :
    dotProduct (cclZ K n) f =
      -RatFunc.X⁻¹ * f (cclZ0 hn, cclZ0 hn) + 2 * f (cclZ0 hn, cclZ1Idx hn) +
        RatFunc.X * f (cclZ1Idx hn, cclZ1Idx hn) := by
  rw [dotProduct_cclZ_apply hn f, hf (cclZ1Idx hn, cclZ0 hn)]; ring

/-- Expanded entry formula for `(cclH K n d).mulVec (cclZ K n)`. -/
lemma mulVec_cclZ_eq {K : Type*} [Field K] {n d : ℕ} (hn : 4 ≤ n)
    (a : Fin n × Fin n) :
    (cclH K n d).mulVec (cclZ K n) a =
      -RatFunc.X⁻¹ * cclH K n d a (cclZ0 hn, cclZ0 hn) +
        cclH K n d a (cclZ0 hn, cclZ1Idx hn) + cclH K n d a (cclZ1Idx hn, cclZ0 hn) +
        RatFunc.X * cclH K n d a (cclZ1Idx hn, cclZ1Idx hn) := by
  change dotProduct (cclH K n d a) (cclZ K n) = _
  rw [dotProduct_comm, dotProduct_cclZ_apply hn]

/-! ### Scaled row identities for `cclH K n 0` and kernel characterization -/

/-- Entry formula for `(cclH K n 0).mulVec u (0, 0)`. -/
private lemma cclH_zero_mulVec_00 {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (u : Fin n × Fin n → RatFunc K) :
    (cclH K n 0).mulVec u (cclZ0 hn, cclZ0 hn) =
      u (cclZ1Idx hn, cclZ1Idx hn) + RatFunc.X * ∑ i ∈ cclT n, u (i, i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ r : Fin n,
      (∑ c : Fin n, cclH K n 0 (cclZ0 hn, cclZ0 hn) (r, c) * u (r, c)) =
      if r.val = 0 then 0 else (RatFunc.X / cclDiagWeight K r) * u (r, r) := fun r => by
    by_cases hr : r.val = 0
    · rw [ite_eq_left hr]
      exact Finset.sum_eq_zero fun c _ => by
        rw [cclH_zero_apply hn, ite_eq_left (Or.inl (Fin.ext hr.symm)), zero_mul]
    · rw [ite_eq_right hr, Finset.sum_eq_single r]
      · have hzr : cclZ0 hn ≠ r := fun e => hr (congrArg Fin.val e.symm)
        rw [cclH_zero_apply hn, ite_eq_right (not_or.2 ⟨hzr, hzr⟩),
          ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
      · intro c _ hcr
        have hzr : cclZ0 hn ≠ r := fun e => hr (congrArg Fin.val e.symm)
        by_cases hzc : cclZ0 hn = c
        · rw [cclH_zero_apply hn, ite_eq_left (Or.inr hzc), zero_mul]
        · rw [cclH_zero_apply hn, ite_eq_right (not_or.2 ⟨hzr, hzc⟩),
            ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (Ne.symm hcr), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hrow]
  rw [sum_fin_split2 hn]
  simp only [cclZ0, cclZ1Idx, one_ne_zero, ↓reduceIte, zero_add, cclDiagWeight,
    div_self (RatFunc.X_ne_zero (K := K)), one_mul]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi2 := (Finset.mem_filter.1 hi).2
  rw [ite_eq_right (by omega : i.val ≠ 0), ite_eq_right (by omega : i.val ≠ 1), div_one]

/-- Scaled formula for `(cclH K n 0).mulVec u (0, x)` when `u` vanishes on the `S`-diagonal. -/
private lemma cclH_zero_mulVec_0x_scaled {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x : Fin n} (hx : x.val ≠ 0) (u : Fin n × Fin n → RatFunc K)
    (hdiag : ∀ i : Fin n, i.val ≠ 0 → u (i, i) = 0) :
    (cclH K n 0).mulVec u (cclZ0 hn, x) =
      RatFunc.X * ∑ q : Fin n, u (x, q) / (cclDiagWeight K x * cclDiagWeight K q) := by
  let s : RatFunc K := RatFunc.X
  let D := cclDiagWeight K (n := n)
  have hzx : cclZ0 hn ≠ x := fun e => hx (congrArg Fin.val e.symm)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hqx : q = x
    · subst hqx
      rw [cclH_zero_apply hn, ite_eq_left (Or.inr rfl), zero_mul, hdiag q hx, zero_div, mul_zero]
    · by_cases hq0 : q.val = 0
      · have hqz : q = cclZ0 hn := Fin.ext hq0; subst hqz
        simp only [cclH_zero_apply hn, cclZ0, cclDiagWeight, Fin.ext_iff, hx, Ne.symm hx,
          zero_ne_one, and_false, and_self, false_and, or_self, ↓reduceIte,
          mul_one]
        ring
      · simp only [cclH_zero_apply hn, cclZ0, Fin.ext_iff, hx, hq0, Ne.symm hx, Ne.symm hqx,
          and_false, or_self, or_true, ↓reduceIte]
        ring
  · intro r _ hrx
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hr0 : r.val = 0
    · rw [cclH_zero_apply hn, ite_eq_left (Or.inl (Fin.ext hr0.symm)), zero_mul]
    · by_cases hqr : q = r
      · subst hqr; rw [hdiag q hr0, mul_zero]
      · by_cases hqx : q = x
        · subst hqx; rw [cclH_zero_apply hn, ite_eq_left (Or.inr rfl), zero_mul]
        · have hrxv : r.val ≠ x.val := fun e => hrx (Fin.ext e)
          have hqrv : q.val ≠ r.val := fun e => hqr (Fin.ext e)
          by_cases hq0 : q.val = 0
          · simp only [cclH_zero_apply hn, cclZ0, Fin.ext_iff, hr0, hq0, hx, Ne.symm hr0,
              hrxv, Ne.symm hqx, and_false, and_self, false_and,
              or_self, ↓reduceIte, zero_mul]
          · simp only [cclH_zero_apply hn, cclZ0, Fin.ext_iff, hr0, hq0, hx, Ne.symm hr0,
              hrxv, Ne.symm hqx, Ne.symm hqrv,
              and_false, or_self, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma cclH_zero_mulVec_x0_scaled {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x : Fin n} (hx : x.val ≠ 0) (u : Fin n × Fin n → RatFunc K)
    (hdiag : ∀ i : Fin n, i.val ≠ 0 → u (i, i) = 0) :
    (cclH K n 0).mulVec u (x, cclZ0 hn) =
      RatFunc.X * ∑ p : Fin n, u (p, x) / (cclDiagWeight K p * cclDiagWeight K x) := by
  rw [show (x, cclZ0 hn) = ((cclZ0 hn, x).2, (cclZ0 hn, x).1) from rfl,
    cclH_mulVec_transpose_apply, cclH_zero_mulVec_0x_scaled hn hx (fun p => u (p.2, p.1)) hdiag]
  congr 1; exact Finset.sum_congr rfl fun p _ => by ring

private lemma cclH_zero_off_term {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {i j p q : Fin n} (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hij : i ≠ j)
    (u : Fin n × Fin n → RatFunc K) (hdiag : ∀ l : Fin n, l.val ≠ 0 → u (l, l) = 0) :
    let s : RatFunc K := RatFunc.X
    let D := cclDiagWeight K (n := n)
    let u' : Fin n × Fin n → RatFunc K := fun a => u a / (D a.1 * D a.2)
    cclH K n 0 (i, j) (p, q) * u (p, q) =
      (if p = j ∧ q = i then
        (if i.val = 1 ∨ j.val = 1 then -(s + 1) / s else -2 * s) * (D j * D i * u' (j, i))
      else 0) +
      (if q = i ∧ p ≠ j then (s / D j) * u' (p, i) else 0) +
      (if p = j ∧ q ≠ i then (s / D i) * u' (j, q) else 0) := by
  intro s D u'
  have hDi := cclDiagWeight_ne_zero (K := K) i
  have hDj := cclDiagWeight_ne_zero (K := K) j
  have hDp := cclDiagWeight_ne_zero (K := K) p
  have hDq := cclDiagWeight_ne_zero (K := K) q
  have hijv : i.val ≠ j.val := fun e => hij (Fin.ext e)
  by_cases hpj : p = j
  · subst p
    by_cases hqi : q = i
    · subst q
      simp only [cclH_zero_apply hn, Fin.ext_iff, hi, hj, hijv, Ne.symm hijv, and_false, and_self,
        or_true, or_self, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, s, D, u',
        mul_div_cancel₀ _ (mul_ne_zero hDj hDi), or_comm]
    · have hqiv : q.val ≠ i.val := fun e => hqi (Fin.ext e)
      by_cases hq0 : q.val = 0
      · have hDq1 := cclD_of_ne_one (K := K) (by omega : q.val ≠ 1)
        simp only [cclH_zero_apply hn, Fin.ext_iff, hi, hj, hq0, Ne.symm hi, hijv, false_and,
          and_false, and_self, or_true, or_self, ne_eq, not_false_eq_true, ↓reduceIte,
          zero_add, add_zero, s, D, u', hDq1]
        field_simp [hDi, hDj]
      · by_cases hjq : q = j
        · subst q
          simp only [cclH_zero_apply hn, or_true, ↓reduceIte, false_and, true_and, hqi,
            ne_eq, not_false_eq_true, add_zero, u', hdiag j hj, zero_div, mul_zero]
        · have hjqv : j.val ≠ q.val := fun e => hjq (Fin.ext e.symm)
          simp only [cclH_zero_apply hn, Fin.ext_iff, hi, hj, hq0, hijv, hqiv, Ne.symm hqiv, hjqv,
            false_and, and_false, and_self, or_self, ne_eq, not_false_eq_true, ↓reduceIte,
            zero_add, add_zero, s, D, u']
          field_simp [hDi, hDj, hDq]
  · by_cases hqi : q = i
    · subst q
      have hpjv : p.val ≠ j.val := fun e => hpj (Fin.ext e)
      by_cases hip : p = i
      · subst p
        simp only [cclH_zero_apply hn, true_or, ↓reduceIte, hpj, false_and, true_and,
          ne_eq, not_false_eq_true, add_zero, u', hdiag i hi, zero_div, mul_zero]
      · have hipv : i.val ≠ p.val := fun e => hip (Fin.ext e.symm)
        by_cases hp0 : p.val = 0
        · have hDp1 := cclD_of_ne_one (K := K) (by omega : p.val ≠ 1)
          simp only [cclH_zero_apply hn, Fin.ext_iff, hi, hj, hp0, Ne.symm hj, hijv, Ne.symm hijv,
            false_and, and_false, and_self, or_true, or_self, ne_eq, not_false_eq_true, ↓reduceIte,
            zero_add, add_zero, s, D, u', hDp1]
          field_simp [hDi, hDj]
        · simp only [cclH_zero_apply hn, Fin.ext_iff, hi, hj, hp0, hijv, Ne.symm hijv, hpjv, hipv,
            Ne.symm hipv, false_and, and_false, and_self, or_self, ne_eq, not_false_eq_true,
            ↓reduceIte, zero_add, add_zero, s, D, u']
          field_simp [hDi, hDj, hDp]
    · simp only [hpj, hqi, false_and, and_false, ↓reduceIte, add_zero]
      by_cases hpq : p = q
      · subst q
        by_cases hp0 : p.val = 0
        · simp only [cclH_zero_apply hn, Fin.ext_iff, hi, hj, hp0, hijv, and_self, or_self,
            ↓reduceIte, zero_mul]
        · rw [hdiag p hp0, mul_zero]
      · have hpqv : p.val ≠ q.val := fun e => hpq (Fin.ext e)
        have hpjv : p.val ≠ j.val := fun e => hpj (Fin.ext e)
        have hqiv : q.val ≠ i.val := fun e => hqi (Fin.ext e)
        simp only [cclH_zero_apply hn, Fin.ext_iff, hi, hj, hijv, hpqv, hpjv, Ne.symm hpjv,
          Ne.symm hqiv, false_and, and_false, or_self, ↓reduceIte]
        by_cases hip : i.val = p.val <;> by_cases hjq : j.val = q.val <;>
          simp only [hip, hjq, true_or, or_true, or_self, ↓reduceIte, ite_self, zero_mul]

/-- Scaled formula for `(cclH K n 0).mulVec u (i, j)` (`i, j ∈ S`, `i ≠ j`). -/
private lemma cclH_zero_mulVec_off_scaled {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {i j : Fin n} (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hij : i ≠ j)
    (u : Fin n × Fin n → RatFunc K) (hdiag : ∀ l : Fin n, l.val ≠ 0 → u (l, l) = 0) :
    let s : RatFunc K := RatFunc.X
    let D := cclDiagWeight K (n := n)
    let u' : Fin n × Fin n → RatFunc K := fun a => u a / (D a.1 * D a.2)
    (cclH K n 0).mulVec u (i, j) =
      (if i.val = 1 ∨ j.val = 1 then -(s + 1) / s else -2 * s) * (D j * D i * u' (j, i)) +
        (s / D j) * ∑ p ∈ Finset.univ.erase j, u' (p, i) +
        (s / D i) * ∑ q ∈ Finset.univ.erase i, u' (j, q) := by
  intro s D u'
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have ht := fun p q => cclH_zero_off_term hn hi hj hij u hdiag (p := p) (q := q)
  simp_rw [ht, Finset.sum_add_distrib]
  have h1 : (∑ p : Fin n, ∑ q : Fin n, if p = j ∧ q = i then
      (if i.val = 1 ∨ j.val = 1 then -(s + 1) / s else -2 * s) * (D j * D i * u' (j, i))
      else 0) =
      (if i.val = 1 ∨ j.val = 1 then -(s + 1) / s else -2 * s) * (D j * D i * u' (j, i)) := by
    rw [Finset.sum_eq_single j]
    · simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro p _ hpj; simp only [hpj, false_and, ↓reduceIte, Finset.sum_const_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : (∑ p : Fin n, ∑ q : Fin n, if q = i ∧ p ≠ j then (s / D j) * u' (p, i) else 0) =
      (s / D j) * ∑ p ∈ Finset.univ.erase j, u' (p, i) := by
    rw [Finset.mul_sum, Finset.sum_comm, Finset.sum_eq_single i]
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp only [true_and, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun p hp => by rw [ite_eq_left (Finset.mem_erase.1 hp).1]
    · intro q _ hqi; simp only [hqi, false_and, ↓reduceIte, Finset.sum_const_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h3 : (∑ p : Fin n, ∑ q : Fin n, if p = j ∧ q ≠ i then (s / D i) * u' (j, q) else 0) =
      (s / D i) * ∑ q ∈ Finset.univ.erase i, u' (j, q) := by
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [true_and, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_left (Finset.mem_erase.1 hq).1]
    · intro p _ hpj; simp only [hpj, false_and, ↓reduceIte, Finset.sum_const_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2, h3]

/-- For a symmetric matrix `u'` with `u' (x, x) = 0`, summing over `(p, q)` avoiding `x` equals
the full sum minus twice the `x`-row sum. -/
private lemma sum_erase_sum_erase_of_symm {α M : Type*} [Fintype α] [DecidableEq α] [AddCommGroup M]
    (u' : α × α → M) (x : α) (hsym : ∀ p q, u' (p, q) = u' (q, p)) (hdiag : u' (x, x) = 0) :
    ∑ p ∈ Finset.univ.erase x, ∑ q ∈ Finset.univ.erase x, u' (p, q) =
      (∑ p : α, ∑ q : α, u' (p, q)) - (∑ q : α, u' (x, q)) - (∑ q : α, u' (x, q)) := by
  have hcol : ∑ p ∈ Finset.univ.erase x, u' (p, x) = ∑ q : α, u' (x, q) := by
    rw [← Finset.add_sum_erase Finset.univ (fun q => u' (x, q)) (Finset.mem_univ x),
      hdiag, zero_add]
    exact Finset.sum_congr rfl fun p _ => hsym p x
  have hsplit : ∑ p : α, ∑ q : α, u' (p, q) =
      (∑ q : α, u' (x, q)) +
        ∑ p ∈ Finset.univ.erase x, (u' (p, x) + ∑ q ∈ Finset.univ.erase x, u' (p, q)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun p => ∑ q : α, u' (p, q)) (Finset.mem_univ x)]
    congr 1
    exact Finset.sum_congr rfl fun p _ =>
      (Finset.add_sum_erase Finset.univ (fun q => u' (p, q)) (Finset.mem_univ x)).symm
  rw [Finset.sum_add_distrib, hcol] at hsplit
  rw [hsplit]
  abel

/-- Scaled off-diagonal formula for `(cclH K n 0).mulVec u (i, j)` given column/row totals. -/
private lemma cclH_zero_mulVec_off_of_sums {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {i j : Fin n} (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hij : i ≠ j)
    (u : Fin n × Fin n → RatFunc K) (hdiag : ∀ l : Fin n, l.val ≠ 0 → u (l, l) = 0)
    {ccol crow : RatFunc K}
    (hcol : ∑ p : Fin n, u (p, i) / (cclDiagWeight K p * cclDiagWeight K i) = ccol)
    (hrow : ∑ q : Fin n, u (j, q) / (cclDiagWeight K j * cclDiagWeight K q) = crow) :
    let s : RatFunc K := RatFunc.X
    let D := cclDiagWeight K (n := n)
    let u' : Fin n × Fin n → RatFunc K := fun a => u a / (D a.1 * D a.2)
    (cclH K n 0).mulVec u (i, j) =
      (if i.val = 1 ∨ j.val = 1 then -(s + 1) / s else -2 * s) * (D j * D i * u' (j, i)) +
        (s / D j) * (ccol - u' (j, i)) +
        (s / D i) * (crow - u' (j, i)) := by
  intro s D u'
  rw [cclH_zero_mulVec_off_scaled hn hi hj hij u hdiag,
    Finset.sum_erase_eq_sub (Finset.mem_univ j), Finset.sum_erase_eq_sub (Finset.mem_univ i),
    hcol, hrow]

/-- Scaled formula for `(cclH K n 0).mulVec u (x, x)` (`x ∈ S`). -/
private lemma cclH_zero_mulVec_diag_scaled {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x : Fin n} (hx : x.val ≠ 0) (u : Fin n × Fin n → RatFunc K)
    (hdiag : ∀ l : Fin n, l.val ≠ 0 → u (l, l) = 0) :
    (cclH K n 0).mulVec u (x, x) =
      (RatFunc.X / cclDiagWeight K x) *
        ∑ p ∈ Finset.univ.erase x, ∑ q ∈ Finset.univ.erase x,
          u (p, q) / (cclDiagWeight K p * cclDiagWeight K q) := by
  have hDx : cclDiagWeight K x ≠ 0 := cclDiagWeight_ne_zero x
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hx0 : ∑ q : Fin n, cclH K n 0 (x, x) (x, q) * u (x, q) = 0 :=
    Finset.sum_eq_zero fun q _ => by rw [cclH_zero_apply hn, ite_eq_left (Or.inl rfl), zero_mul]
  rw [hx0, zero_add]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpx : p ≠ x := (Finset.mem_erase.1 hp).1
  have hpxv : x.val ≠ p.val := fun e => hpx (Fin.ext e.symm)
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    cclH_zero_apply hn, ite_eq_left (Or.inr rfl), zero_mul, zero_add]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqx : q ≠ x := (Finset.mem_erase.1 hq).1
  have hqxv : x.val ≠ q.val := fun e => hqx (Fin.ext e.symm)
  have hDp : cclDiagWeight K p ≠ 0 := cclDiagWeight_ne_zero p
  have hDq : cclDiagWeight K q ≠ 0 := cclDiagWeight_ne_zero q
  by_cases hp0 : p.val = 0
  · have hDp1 : cclDiagWeight K p = 1 := cclD_of_ne_one (by omega : p.val ≠ 1)
    by_cases hq0 : q.val = 0
    · have hDq1 : cclDiagWeight K q = 1 := cclD_of_ne_one (by omega : q.val ≠ 1)
      simp only [cclH_zero_apply hn, Fin.ext_iff, hx, hp0, hq0,
        and_self, or_self, ↓reduceIte, hDp1, hDq1]
      field_simp [hDx]
    · simp only [cclH_zero_apply hn, Fin.ext_iff, hx, hp0, hq0, hqxv,
        and_self, false_and, and_false, or_self, true_or, ↓reduceIte, hDp1]
      field_simp [hDx, hDq]
  · by_cases hq0 : q.val = 0
    · have hDq1 : cclDiagWeight K q = 1 := cclD_of_ne_one (by omega : q.val ≠ 1)
      simp only [cclH_zero_apply hn, Fin.ext_iff, hx, hp0, hq0, hpxv,
        and_self, false_and, or_self, true_or, ↓reduceIte, hDq1]
      field_simp [hDx, hDp]
    · by_cases hpq : p = q
      · subst hpq; rw [hdiag p hp0, mul_zero, zero_div, mul_zero]
      · have hpqv : p.val ≠ q.val := fun e => hpq (Fin.ext e)
        simp only [cclH_zero_apply hn, Fin.ext_iff, hx, hp0, hq0, hpxv, Ne.symm hpxv, hqxv,
          hpqv, and_self, and_false, or_self, ↓reduceIte]
        field_simp [hDx, hDp, hDq]

/-- Entrywise reduction for `(cclH K n 0).mulVec u = rhs` when `u` and `rhs` are symmetric,
`u` vanishes on the `S`-diagonal, and the scaled row sums `row` sum to `0`. -/
lemma cclH_zero_mulVec_eq_of_row_sums {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {u rhs : Fin n × Fin n → RatFunc K}
    (hu_sym : ∀ p, u (p.2, p.1) = u p) (hrhs_sym : ∀ p, rhs (p.2, p.1) = rhs p)
    (hdiag : ∀ i : Fin n, i.val ≠ 0 → u (i, i) = 0)
    (row : Fin n → RatFunc K)
    (hrow : ∀ x : Fin n,
      ∑ q : Fin n, u (x, q) / (cclDiagWeight K x * cclDiagWeight K q) = row x)
    (htot : ∑ x : Fin n, row x = 0)
    (h00 : rhs (cclZ0 hn, cclZ0 hn) = 0)
    (h0x : ∀ x : Fin n, x.val ≠ 0 → RatFunc.X * row x = rhs (cclZ0 hn, x))
    (hdiag_eq : ∀ x : Fin n, x.val ≠ 0 →
      -(2 * RatFunc.X / cclDiagWeight K x) * row x = rhs (x, x))
    (hoff_eq : ∀ i j : Fin n, i.val ≠ 0 → j.val ≠ 0 → i.val < j.val →
      let s : RatFunc K := RatFunc.X
      let D := cclDiagWeight K (n := n)
      let uij := u (i, j) / (D i * D j)
      (if i.val = 1 ∨ j.val = 1 then -(s + 1) / s else -2 * s) * (D j * D i * uij) +
        (s / D j) * (row i - uij) + (s / D i) * (row j - uij) = rhs (i, j)) :
    (cclH K n 0).mulVec u = rhs := by
  let D := cclDiagWeight K (n := n)
  let u' : Fin n × Fin n → RatFunc K := fun p => u p / (D p.1 * D p.2)
  have hu'_sym (p q : Fin n) : u' (p, q) = u' (q, p) := by
    simp only [u', hu_sym (q, p), mul_comm]
  have hcol (x : Fin n) : ∑ p : Fin n, u' (p, x) = row x :=
    (Finset.sum_congr rfl fun p _ => hu'_sym p x).trans (hrow x)
  have htot_u : ∑ p : Fin n, ∑ q : Fin n, u' (p, q) = 0 :=
    (Finset.sum_congr rfl fun p _ => hrow p).trans htot
  have hsymL : ∀ a, (cclH K n 0).mulVec u (a.2, a.1) = (cclH K n 0).mulVec u a :=
    cclH_mulVec_transpose hu_sym
  have hval {r c : Fin n} (hle : r.val ≤ c.val) : (cclH K n 0).mulVec u (r, c) = rhs (r, c) := by
    by_cases hr0 : r.val = 0
    · have hrz : r = cclZ0 hn := Fin.ext hr0; subst r
      by_cases hc0 : c.val = 0
      · have hcz : c = cclZ0 hn := Fin.ext hc0; subst c
        rw [cclH_zero_mulVec_00 hn, hdiag _ one_ne_zero,
          Finset.sum_eq_zero fun i hi => hdiag i (by have := (Finset.mem_filter.1 hi).2; omega),
          mul_zero, add_zero, h00]
      · rw [cclH_zero_mulVec_0x_scaled hn hc0 _ hdiag, hrow c, h0x c hc0]
    · by_cases hrc : r = c
      · subst c
        rw [cclH_zero_mulVec_diag_scaled hn hr0 _ hdiag]
        change (RatFunc.X / D r) *
          ∑ p ∈ Finset.univ.erase r, ∑ q ∈ Finset.univ.erase r, u' (p, q) = rhs (r, r)
        rw [sum_erase_sum_erase_of_symm u' r hu'_sym (by simp only [u', hdiag r hr0, zero_div]),
          htot_u, hrow r, ← hdiag_eq r hr0]
        ring
      · have hlt : r.val < c.val := lt_of_le_of_ne hle fun e => hrc (Fin.ext e)
        have hc0 : c.val ≠ 0 := by omega
        rw [cclH_zero_mulVec_off_of_sums hn hr0 hc0 hrc _ hdiag (hcol r) (hrow c)]
        dsimp only
        rw [show u (c, r) / (D c * D r) = u' (r, c) from hu'_sym c r]
        exact hoff_eq r c hr0 hc0 hlt
  ext ⟨r, c⟩
  by_cases hle : r.val ≤ c.val
  · exact hval hle
  · rw [show (r, c) = ((c, r).2, (c, r).1) from rfl, hsymL (c, r), hrhs_sym (c, r)]
    exact hval (by omega)

/-- Every explicit vector `cclV K n k` (`2 ≤ k.val`) lies in `ker (cclH K n 0)`. -/
theorem cclH_zero_mulVec_cclV {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (k : Fin n) (hk : 2 ≤ k.val) : (cclH K n 0).mulVec (cclV K n k) = 0 := by
  let s : RatFunc K := RatFunc.X
  have hs : s ≠ 0 := RatFunc.X_ne_zero
  have hsym := cclH_mulVec_transpose (d := 0) (cclV_transpose (K := K) k)
  have hval : ∀ {r c : Fin n}, r.val ≤ c.val → (cclH K n 0).mulVec (cclV K n k) (r, c) = 0 := by
    intro r c hle
    rw [mulVec_cclV_eq hn hk (r, c)]
    have hk0 : k.val ≠ 0 := by omega
    have hk1 : k.val ≠ 1 := by omega
    have hclose : ∀ {a b : ℕ}, a ≠ b → b ≠ a := fun h => Ne.symm h
    simp only [cclH_zero_apply hn, cclDiagWeight, Fin.ext_iff, cclZ0, cclZ1Idx]
    by_cases hr0 : r.val = 0
    · by_cases hc0 : c.val = 0
      · simp only [hr0, hc0, hk1, hclose hk0, zero_ne_one, and_self, or_self, true_or,
          or_true, ↓reduceIte]
        field_simp [hs]
        ring
      · by_cases hc1 : c.val = 1
        · simp only [hr0, hc1, hk0, hk1, hclose hk0, hclose hk1, zero_ne_one, one_ne_zero,
            and_self, or_self, true_or, or_true, false_and, and_false, ↓reduceIte]
          field_simp [hs]
          ring
        · by_cases hck : c.val = k.val
          · simp only [hr0, hck, hk0, hk1, hclose hk0, hclose hk1, zero_ne_one, one_ne_zero,
              and_self, or_self, true_or, or_true, false_and, and_false, ↓reduceIte]
            field_simp [hs]
            ring
          · simp only [hr0, hc0, hc1, hck, hclose hck, hk0, hk1, hclose hc1, hclose hk0,
              zero_ne_one, one_ne_zero, and_self, or_self, true_or, false_and, and_false,
              ↓reduceIte]
            field_simp [hs]
            ring
    · by_cases hr1 : r.val = 1
      · have hc0 : c.val ≠ 0 := by omega
        by_cases hc1 : c.val = 1
        · simp only [hr1, hc1, hk0, hk1, hclose hk1, one_ne_zero, and_self, or_self, true_or,
            or_true, false_and, and_false, ↓reduceIte]
          field_simp [hs]
          ring
        · by_cases hck : c.val = k.val
          · simp only [hr1, hck, hk0, hk1, hclose hk1, one_ne_zero, and_self, or_self, true_or,
              or_true, false_and, and_false, ↓reduceIte]
            field_simp [hs]
            ring
          · simp only [hr1, hc0, hc1, hck, hclose hck, hk0, hk1, hclose hc1, hclose hk1,
              one_ne_zero, and_self, or_self, true_or, or_true, false_and, and_false, ↓reduceIte]
            field_simp [hs]
            ring
      · have hc0 : c.val ≠ 0 := by omega
        have hc1 : c.val ≠ 1 := by omega
        by_cases hrc : r.val = c.val
        · by_cases hrk : r.val = k.val
          · simp only [← hrc, hrk, hk0, hk1, hclose hk1, one_ne_zero, and_self, or_self, true_or,
              or_true, false_and, and_false, ↓reduceIte]
            field_simp [hs]
            ring
          · simp only [← hrc, hr0, hr1, hrk, hclose hrk, hk0, hk1, hclose hr1, one_ne_zero,
              and_self, or_self, true_or, or_true, false_and, and_false, ↓reduceIte]
            field_simp [hs]
            ring
        · by_cases hrk : r.val = k.val
          · simp only [hrk, show k.val ≠ c.val from hrk ▸ hrc,
              show c.val ≠ k.val from hrk ▸ hclose hrc, hc0, hc1, hk0, hk1, hclose hc1,
              one_ne_zero, and_self, or_self, true_or, or_true, false_and, and_false, ↓reduceIte]
            field_simp [hs]
            ring
          · by_cases hck : c.val = k.val
            · simp only [hck, show r.val ≠ k.val from hck ▸ hrc, hr0, hr1, hk0, hk1, hclose hk1,
                one_ne_zero, and_self, or_self, or_true, false_and, and_false, ↓reduceIte]
              field_simp [hs]
              ring
            · simp only [hr0, hr1, hc0, hc1, hk0, hk1, hrc, hrk, hck, hclose hck, hclose hc1,
                one_ne_zero, and_self, or_self, false_and, and_false, ↓reduceIte]
              field_simp [hs]
              ring
  ext ⟨r, c⟩
  simp only [Pi.zero_apply]
  exact if hle : r.val ≤ c.val then hval hle else (hsym (c, r)).symm ▸ hval (by omega)

private lemma cclH_zero_ker_of_diag_eq_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (h2 : (2 : K) ≠ 0) (w : Fin n × Fin n → RatFunc K)
    (hw : (cclH K n 0).mulVec w = 0) (hdiag : ∀ k : Fin n, 2 ≤ k.val → w (k, k) = 0) :
    w = 0 := by
  let s : RatFunc K := RatFunc.X
  let D := cclDiagWeight K (n := n)
  let u' : Fin n × Fin n → RatFunc K := fun a => w a / (D a.1 * D a.2)
  have hs : s ≠ 0 := RatFunc.X_ne_zero
  have hs1 : s + 1 ≠ 0 := ccl_X_add_one_ne_zero
  have h2rf : (2 : RatFunc K) ≠ 0 := ccl_two_ne_zero h2
  have hw11 : w (cclZ1Idx hn, cclZ1Idx hn) = 0 := by
    have h00 := congrFun hw (cclZ0 hn, cclZ0 hn)
    rw [cclH_zero_mulVec_00 hn w, Pi.zero_apply,
      Finset.sum_eq_zero (s := cclT n) fun i hi => hdiag i (Finset.mem_filter.1 hi).2,
      mul_zero, add_zero] at h00
    exact h00
  have hdiag_all (i : Fin n) (hi : i.val ≠ 0) : w (i, i) = 0 :=
    if h1 : i.val = 1 then (show i = cclZ1Idx hn from Fin.ext h1) ▸ hw11 else hdiag i (by omega)
  have hrow_sum (x : Fin n) (hx : x.val ≠ 0) : ∑ q : Fin n, u' (x, q) = 0 := by
    have h := congrFun hw (cclZ0 hn, x)
    rw [cclH_zero_mulVec_0x_scaled hn hx w hdiag_all, Pi.zero_apply] at h
    exact (mul_eq_zero.1 h).resolve_left hs
  have hcol_sum (x : Fin n) (hx : x.val ≠ 0) : ∑ p : Fin n, u' (p, x) = 0 := by
    have h := congrFun hw (x, cclZ0 hn)
    rw [cclH_zero_mulVec_x0_scaled hn hx w hdiag_all, Pi.zero_apply] at h
    exact (mul_eq_zero.1 h).resolve_left hs
  have hu'_pos (i j : Fin n) (hi : i.val ≠ 0) (hj : j.val ≠ 0) : u' (j, i) = 0 := by
    by_cases hij : i = j
    · subst hij; simp only [u', hdiag_all i hi, zero_div]
    · have h := congrFun hw (i, j)
      rw [cclH_zero_mulVec_off_of_sums hn hi hj hij w hdiag_all
        (hcol_sum i hi) (hrow_sum j hj), zero_sub, Pi.zero_apply] at h
      by_cases h1 : i.val = 1 ∨ j.val = 1
      · rw [ite_eq_left h1] at h
        have hsum : (-(s + 1) / s) * (D j * D i * u' (j, i)) +
            s / D j * -u' (j, i) + s / D i * -u' (j, i) = (-2 * (s + 1)) * u' (j, i) := by
          rcases h1 with hi1 | hj1
          · have hj1' : j.val ≠ 1 := fun e => hij (Fin.ext (hi1.trans e.symm))
            rw [show D i = s by simp only [D, cclDiagWeight, hi1, ↓reduceIte, s],
              show D j = 1 from cclD_of_ne_one hj1']; field_simp [hs]; ring
          · have hi1' : i.val ≠ 1 := fun e => hij (Fin.ext (e.trans hj1.symm))
            rw [show D i = 1 from cclD_of_ne_one hi1',
              show D j = s by simp only [D, cclDiagWeight, hj1, ↓reduceIte, s]]
            field_simp [hs]; ring
        exact (mul_eq_zero.1 (hsum ▸ h)).resolve_left (mul_ne_zero (neg_ne_zero.2 h2rf) hs1)
      · push Not at h1
        rw [ite_eq_right (not_or.2 h1), cclD_of_ne_one h1.1, cclD_of_ne_one h1.2] at h
        exact (mul_eq_zero.1 (show (-(2 * 2) * s) * u' (j, i) = 0 by
          linear_combination h)).resolve_left
          (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero h2rf h2rf)) hs)
  have hw_edge (p : Fin n × Fin n) (hp : p ≠ (cclZ0 hn, cclZ0 hn)) : w p = 0 := by
    obtain ⟨i, j⟩ := p
    have hu0 : u' (i, j) = 0 := by
      by_cases hi0 : i.val = 0
      · have hj0 : j.val ≠ 0 := fun e => hp (Prod.ext (Fin.ext hi0) (Fin.ext e))
        have hcol := hcol_sum j hj0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (cclZ0 hn)),
          Finset.sum_eq_zero fun q hq => hu'_pos j q hj0
            (fun e => (Finset.mem_erase.1 hq).1 (Fin.ext e)), add_zero] at hcol
        rwa [show i = cclZ0 hn from Fin.ext hi0]
      · by_cases hj0 : j.val = 0
        · have hrow := hrow_sum i hi0
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (cclZ0 hn)),
            Finset.sum_eq_zero fun q hq => hu'_pos q i
              (fun e => (Finset.mem_erase.1 hq).1 (Fin.ext e)) hi0, add_zero] at hrow
          rwa [show j = cclZ0 hn from Fin.ext hj0]
        · exact hu'_pos j i hj0 hi0
    exact (div_eq_zero_iff.1 hu0).resolve_right
      (mul_ne_zero (cclDiagWeight_ne_zero i) (cclDiagWeight_ne_zero j))
  have hw00 : w (cclZ0 hn, cclZ0 hn) = 0 := by
    have h11 := congrFun hw (cclZ1Idx hn, cclZ1Idx hn)
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (cclZ0 hn, cclZ0 hn)),
      Finset.sum_eq_zero fun p hp => by rw [hw_edge p (Finset.mem_erase.1 hp).1, mul_zero],
      add_zero, cclH_zero_apply hn, ite_eq_right (not_or.2
        ⟨(cclZ0_ne_cclZ1Idx hn).symm, (cclZ0_ne_cclZ1Idx hn).symm⟩),
      ite_eq_right fun h => one_ne_zero h.1, ite_eq_left ⟨rfl, rfl⟩,
      ite_eq_left rfl, cclD_one_eq hn, div_self hs, one_mul] at h11
    exact h11
  ext p
  exact if hp : p = (cclZ0 hn, cclZ0 hn) then hp ▸ hw00 else hw_edge p hp

/-- The kernel of `cclH K n 0` is spanned by `{cclV K n k | 2 ≤ k.val}` when `2 ≠ 0`. -/
theorem cclH_zero_ker {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (h2 : (2 : K) ≠ 0)
    (u : Fin n × Fin n → RatFunc K) (hu : (cclH K n 0).mulVec u = 0) :
    ∃ c : {k : Fin n // 2 ≤ k.val} → RatFunc K, u = ∑ k, c k • cclV K n k.val := by
  let c : {k : Fin n // 2 ≤ k.val} → RatFunc K := fun k => u (k.val, k.val)
  refine ⟨c, sub_eq_zero.1 (cclH_zero_ker_of_diag_eq_zero hn h2 _ ?_ ?_)⟩
  · rw [Matrix.mulVec_sub, hu, zero_sub, neg_eq_zero, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Matrix.mulVec_smul, cclH_zero_mulVec_cclV hn k.val k.property, smul_zero]
  · intro k hk
    have hk0 : k.val ≠ 0 := by omega
    have hk1 : k.val ≠ 1 := by omega
    have hV : ∀ k' : {k : Fin n // 2 ≤ k.val},
        cclV K n k'.val (k, k) = if k' = ⟨k, hk⟩ then 1 else 0 := fun k' => by
      dsimp only [cclV]
      rw [ite_eq_right fun h => hk0 h.1,
        ite_eq_right fun h => h.elim (fun e => hk0 e.1) (fun e => hk1 e.1),
        ite_eq_right fun h => hk1 h.1]
      by_cases he : k' = ⟨k, hk⟩
      · subst he; simp only [and_self, or_true, ↓reduceIte]
      · have hne : k ≠ k'.val := fun e => he (Subtype.ext e.symm)
        simp only [hk0, hne, he, and_false, or_self, ↓reduceIte]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hV,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c, sub_self]

/-! ### Gradient dots, `H₀ *ᵥ z = g₀`, and `∑ v_k` -/

/-- `g₀ ⬝ᵥ v_k = 0` for `2 ≤ k.val`. -/
theorem cclG_zero_dot_cclV {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (k : Fin n) (hk : 2 ≤ k.val) : dotProduct (cclG K n 0) (cclV K n k) = 0 := by
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hk0 : k.val ≠ 0 := by omega
  have hk1 : k.val ≠ 1 := by omega
  rw [dotProduct_comm, dotProduct_cclV_symm hn hk (fun p => cclG_transpose p)]
  simp only [cclG_zero_apply hn, cclZ0, cclZ1Idx, hk0, hk1, cclDiagWeight,
    one_ne_zero, and_self, and_false, ↓reduceIte]
  field_simp [hs]; ring

/-- `g₁ ⬝ᵥ v_k = 0` for `2 ≤ k.val`. -/
theorem cclG_one_dot_cclV {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (k : Fin n) (hk : 2 ≤ k.val) : dotProduct (cclG K n 1) (cclV K n k) = 0 := by
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hk0 : k.val ≠ 0 := by omega
  have hk1 : k.val ≠ 1 := by omega
  rw [dotProduct_comm, dotProduct_cclV_symm hn hk (fun p => cclG_transpose p)]
  simp only [cclG_one_apply hn, cclZ0, cclZ1Idx, hk0, hk1, one_ne_zero,
    and_self, and_false, ↓reduceIte]
  field_simp [hs]; ring

/-- `g₀ ⬝ᵥ z = 0`. -/
theorem cclG_zero_dot_cclZ {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    dotProduct (cclG K n 0) (cclZ K n) = 0 := by
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  rw [dotProduct_comm, dotProduct_cclZ_symm hn (fun p => cclG_transpose p)]
  simp only [cclG_zero_apply hn, cclZ0, cclZ1Idx, cclDiagWeight, one_ne_zero,
    and_self, and_false, ↓reduceIte]
  field_simp [hs]; ring

/-- Explicit preimage `H₀ *ᵥ z = g₀`. -/
theorem cclH_zero_mulVec_cclZ {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    (cclH K n 0).mulVec (cclZ K n) = cclG K n 0 := by
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hsym : ∀ a, (cclH K n 0).mulVec (cclZ K n) (a.2, a.1) =
      (cclH K n 0).mulVec (cclZ K n) a := cclH_mulVec_transpose cclZ_transpose
  have hval : ∀ {r c : Fin n}, r.val ≤ c.val →
      (cclH K n 0).mulVec (cclZ K n) (r, c) = cclG K n 0 (r, c) := fun {r c} hle => by
    rw [mulVec_cclZ_eq hn (r, c)]
    simp only [cclH_zero_apply hn, cclG_zero_apply hn, cclDiagWeight, Fin.ext_iff, cclZ0, cclZ1Idx]
    by_cases hr0 : r.val = 0
    · by_cases hc0 : c.val = 0
      · simp only [hr0, hc0, zero_ne_one,
          and_self, or_self, true_or, or_true, ↓reduceIte]
        field_simp [hs]; ring
      · by_cases hc1 : c.val = 1
        · simp only [hr0, hc1, zero_ne_one, one_ne_zero,
            and_self, or_self, true_or, or_true, false_and, and_false, ↓reduceIte]
          field_simp [hs]; ring
        · simp only [hr0, hc0, hc1, Ne.symm hc1, zero_ne_one, one_ne_zero,
            and_self, or_self, true_or, false_and, and_false, ↓reduceIte]
          field_simp [hs]; ring
    · by_cases hr1 : r.val = 1
      · by_cases hc1 : c.val = 1
        · simp only [hr1, hc1, one_ne_zero,
            and_self, or_self, true_or, or_true, ↓reduceIte]
          field_simp [hs]; ring
        · have hc0 : c.val ≠ 0 := by omega
          simp only [hr1, hc0, hc1, Ne.symm hc1, one_ne_zero,
            and_self, or_self, true_or, or_true, false_and, and_false, ↓reduceIte]
          field_simp [hs]; ring
      · have hc0 : c.val ≠ 0 := by omega
        have hc1 : c.val ≠ 1 := by omega
        by_cases hrc : r.val = c.val
        · simp only [hrc, hc0, hc1, Ne.symm hc1,
            one_ne_zero, and_self, or_self, true_or, or_true, false_and, and_false, ↓reduceIte]
          field_simp [hs]; ring
        · simp only [hrc, hr0, hr1, hc0, hc1, Ne.symm hc1,
            one_ne_zero, and_self, or_self, false_and, and_false,
            ↓reduceIte]
          field_simp [hs]; ring
  ext ⟨r, c⟩
  by_cases hle : r.val ≤ c.val
  · exact hval hle
  · rw [show (r, c) = ((c, r).2, (c, r).1) from rfl, hsym (c, r), cclG_transpose (a := (c, r))]
    exact hval (by omega)

/-- `∑_{k ≥ 2} v_k` equals the constant term of `cclPSPoint K n` when `(n : K) - 1 = 0`. -/
theorem ccl_sum_cclV_eq_coeff_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (hn1 : (n : K) - 1 = 0) :
    ∑ k : {k : Fin n // 2 ≤ k.val}, cclV K n k.val =
      fun p => PowerSeries.coeff 0 (cclPSPoint K n p) := by
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hn_rf : (n : RatFunc K) = 1 := by
    simpa only [map_natCast, map_one] using congrArg (algebraMap K (RatFunc K)) (sub_eq_zero.1 hn1)
  have hcard : (Fintype.card {k : Fin n // 2 ≤ k.val} : RatFunc K) = -1 := by
    rw [cclCard_ge2 hn, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat, hn_rf]; ring
  ext ⟨r, c⟩
  simp only [Finset.sum_apply]
  by_cases h00 : r.val = 0 ∧ c.val = 0
  · simp only [cclV, cclPSPoint, cclGenPoint, h00, and_self, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard, cclAPS_coeff_zero hn, hn_rf]
    field_simp [hs]; ring
  · by_cases h01 : (r.val = 0 ∧ c.val = 1) ∨ (r.val = 1 ∧ c.val = 0)
    · have hor : r.val = 0 ∨ c.val = 0 := h01.elim (Or.inl ∘ And.left) (Or.inr ∘ And.right)
      simp only [cclV, cclPSPoint, cclGenPoint, h00, h01, hor, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hcard, mul_neg, mul_one, neg_neg,
        PowerSeries.coeff_zero_eq_constantCoeff, map_one]
    · by_cases h11 : r.val = 1 ∧ c.val = 1
      · simp only [cclV, cclPSPoint, cclGenPoint, h11, one_ne_zero,
          and_false, or_self, and_self, false_and, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, hcard, neg_mul, one_mul, neg_neg]
        change RatFunc.X = PowerSeries.coeff 0
          ((Polynomial.C RatFunc.X : Polynomial (RatFunc K)) : PowerSeries (RatFunc K))
        rw [Polynomial.coeff_coe, Polynomial.coeff_C_zero]
      · by_cases h0 : r.val = 0 ∨ c.val = 0
        · have hrc : 2 ≤ (if r.val = 0 then c else r).val := by split_ifs <;> omega
          have hmem (k : {k : Fin n // 2 ≤ k.val}) :
              ((r.val = 0 ∧ c = k.val) ∨ (r = k.val ∧ c.val = 0) ∨ (r = k.val ∧ c = k.val)) ↔
              k = ⟨if r.val = 0 then c else r, hrc⟩ := by
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact Subtype.ext (by simp [h1, h2])
              · exact Subtype.ext (by
                  have hrne : r.val ≠ 0 := fun e => h00 ⟨e, h2⟩
                  dsimp only
                  rw [ite_eq_right hrne, h1])
              · exfalso; rcases h0 with hr | hc <;> omega
            · rintro rfl; by_cases hr : r.val = 0
              · exact Or.inl ⟨hr, (ite_eq_left hr).symm⟩
              · exact Or.inr (Or.inl ⟨(ite_eq_right hr).symm, h0.resolve_left hr⟩)
          simp only [cclV, cclPSPoint, cclGenPoint, h00, h01, h11, h0, ↓reduceIte,
            hmem, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · by_cases heq : r = c
          · subst heq
            have hmem (k : {k : Fin n // 2 ≤ k.val}) :
                ((r.val = 0 ∧ r = k.val) ∨ (r = k.val ∧ r.val = 0) ∨ (r = k.val ∧ r = k.val)) ↔
                k = ⟨r, by omega⟩ := by
              simp only [show r.val ≠ 0 by omega, false_and, and_false, false_or, and_self,
                Subtype.ext_iff, eq_comm]
            simp only [cclV, cclPSPoint, cclGenPoint, h00, h01, h11, h0, ↓reduceIte,
              hmem, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
            refine (Finset.sum_eq_single (⟨r, by omega⟩ : {k : Fin n // 2 ≤ k.val})
              (fun _ _ hb => ite_eq_right hb)
              (fun h => (h (Finset.mem_univ _)).elim)).trans (ite_eq_left rfl)
          · have hnone (k : {k : Fin n // 2 ≤ k.val}) :
                ¬((r.val = 0 ∧ c = k.val) ∨ (r = k.val ∧ c.val = 0) ∨ (r = k.val ∧ c = k.val)) :=
              fun h => h.elim (fun e => h0 (Or.inl e.1))
                (fun h => h.elim (fun e => h0 (Or.inr e.2)) (fun e => heq (e.1.trans e.2.symm)))
            simp only [cclV, cclPSPoint, cclGenPoint, h00, h01, h11, h0, heq, hnone,
              ↓reduceIte, Finset.sum_const_zero]
            change (0 : RatFunc K) = PowerSeries.coeff 0
              ((Polynomial.X : Polynomial (RatFunc K)) : PowerSeries (RatFunc K))
            rw [Polynomial.coe_X, PowerSeries.coeff_zero_X]

end Cslib.Circuits.Arithmetic.CaiChenLi.Internal
