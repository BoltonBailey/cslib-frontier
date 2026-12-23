/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.CaiChenLi.Kernel

/-!
# Order-1/2 Hessian evaluations and Case 2 identities for the permanent deformation

For this library's two-parameter permanent deformation in characteristic `≠ 2`, this internal
helper module derives uniform order-1 and order-2 entry lemmas for `cclH K n d`
(all characteristic-3-safe via `cclElem_two_sdiff` and `cclElem_three_sdiff_mul9`), proves the
closed forms for `cclH K n 1 *ᵥ cclZ` and `cclH K n 1 *ᵥ cclV`, and establishes the Case 2
identities `cclH_zero_mulVec_cclZ1`, `cclV_dot_cclH_one_cclV`, `ccl_case2_order1_eq_zero`,
`ccl_case2_vr`, and `ccl_case2_val2`.

## Main results

* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclH_one_mulVec_cclV_apply`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclH_zero_mulVec_cclZ1`: order-1 Hessian actions
  and order-0 preimage identity for `cclZ1`.
* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclV_dot_cclH_one_cclV`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.ccl_case2_order1_eq_zero`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.ccl_case2_vr`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.ccl_case2_val2`: Case 2 bilinear and scalar
  identities.
-/

public section

namespace Cslib.Circuits.Arithmetic.CaiChenLi.Internal

/-! ### Reusable binomial, `Finset`, and order-1/order-2 minor helpers -/

/-- Split a sum over `Fin n` into `0`, `1`, `k`, and `(cclT n).erase k`. -/
lemma sum_fin_split3 {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) (f : Fin n → M) :
    ∑ i : Fin n, f i =
      f (cclZ0 hn) + f (cclZ1Idx hn) + f k + ∑ i ∈ (cclT n).erase k, f i := by
  rw [sum_fin_split2 hn f, ← Finset.add_sum_erase (cclT n) f (cclFin_mem_cclT_of_ge hk),
    ← add_assoc]

/-- Sum of a constant over `((cclT n).erase j).erase k` for distinct `j, k ≥ 2`. -/
lemma sum_cclT_erase2_const {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {j k : Fin n} (hj : 2 ≤ j.val) (hk : 2 ≤ k.val) (hjk : j ≠ k) (c : RatFunc K) :
    ∑ _i ∈ ((cclT n).erase j).erase k, c = ((n : RatFunc K) - 4) * c := by
  have hk_mem : k ∈ (cclT n).erase j :=
    Finset.mem_erase.2 ⟨hjk.symm, cclFin_mem_cclT_of_ge hk⟩
  rw [Finset.sum_const, Finset.card_erase_of_mem hk_mem,
    Finset.card_erase_of_mem (cclFin_mem_cclT_of_ge hj), cclT_card hn,
    show n - 2 - 1 - 1 = n - 4 by omega, nsmul_eq_mul, Nat.cast_sub (by omega : 4 ≤ n),
    Nat.cast_ofNat]

private lemma cclH_one_both {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x y : Fin n} (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
    cclH K n 1 (cclZ0 hn, cclZ0 hn) (x, y) =
      if x = y then 0 else if x.val = 1 ∨ y.val = 1 then 1 else RatFunc.X := by
  have hne : ¬(cclZ0 hn = x ∨ cclZ0 hn = y) :=
    not_or.2 ⟨fun e => hx (congrArg Fin.val e.symm), fun e => hy (congrArg Fin.val e.symm)⟩
  have hm := (cclH_mem_both_coeff (K := K) hn hx hy).2.1
  dsimp only at hm
  rw [cclH_eq_minor, ite_eq_right hne, hm]
  by_cases hxy : x = y
  · rw [ite_eq_left hxy, ite_eq_left hxy]
  · rw [ite_eq_right hxy, ite_eq_right hxy, cclElem_zero_sdiff hn,
      if_congr (cclZ1Idx_mem_pair_iff hn x y) rfl rfl]

private lemma cclH_one_both_swap {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x y : Fin n} (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
    cclH K n 1 (cclZ0 hn, x) (y, cclZ0 hn) =
      if x = y then 0 else if x.val = 1 ∨ y.val = 1 then 1 else RatFunc.X := by
  rw [cclH_both_swap_eq hn hx hy, cclH_one_both hn hy hx,
    if_congr eq_comm rfl (if_congr or_comm rfl rfl)]

private lemma cclAPS_coeff_one_eq {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    PowerSeries.coeff 1 (cclAPS K n) =
      -2 * ((n - 2).choose 2 : RatFunc K) - 2 * ((n : RatFunc K) - 2) / RatFunc.X := by
  have h2c := ccl_two_mul_choose_two (K := K) (n - 2)
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at h2c
  rw [cclAPS_coeff_one hn, div_eq_mul_inv]
  linear_combination h2c

/-- Order-2 entry formula for `cclH K n 2 (0, 0) (x, y)` (`x, y ≠ 0`). -/
lemma cclH_two_both {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x y : Fin n} (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    cclH K n 2 (cclZ0 hn, cclZ0 hn) (x, y) =
      if x = y then
        if x.val = 1 then c2 else (c2 - m + 1) * s + (m - 1)
      else if x.val = 1 ∨ y.val = 1 then m - 1 else (m - 2) * s + 1 := by
  intro s m c2
  have hne : ¬(cclZ0 hn = x ∨ cclZ0 hn = y) :=
    not_or.2 ⟨fun e => hx (congrArg Fin.val e.symm), fun e => hy (congrArg Fin.val e.symm)⟩
  have hm := (cclH_mem_both_coeff (K := K) hn hx hy).2.2
  dsimp only at hm
  rw [cclH_eq_minor, ite_eq_right hne, hm]
  by_cases hxy : x = y
  · rw [ite_eq_left hxy, ite_eq_left hxy,
      cclElem_two_sdiff hn (Finset.singleton_subset_iff.2 (cclFin_mem_cclS_of_ne hy)),
      Finset.card_singleton, ← hxy]
    have hiffx : cclZ1Idx hn ∈ ({x} : Finset (Fin n)) ↔ x.val = 1 := by
      simp only [Finset.mem_singleton, Fin.ext_iff, cclZ1Idx, eq_comm]
    by_cases h1 : x.val = 1
    · simp only [hiffx.2 h1, h1, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero,
        Nat.zero_add, show (1 : ℕ).choose 2 = 0 from rfl, add_zero, c2]
    · simp only [mt hiffx.1 h1, h1, ↓reduceIte, Nat.cast_one, one_mul,
        show (1 : ℕ) + 1 = 2 from rfl, Nat.choose_self, m, c2, s]
  · rw [ite_eq_right hxy, ite_eq_right hxy, cclElem_one_sdiff hn (cclPair_sub_S hx hy),
      Finset.card_pair hxy]
    have hiff := cclZ1Idx_mem_pair_iff hn x y
    by_cases h1 : x.val = 1 ∨ y.val = 1
    · simp only [hiff.2 h1, h1, ↓reduceIte, Nat.cast_ofNat, m]; ring
    · simp only [mt hiff.1 h1, h1, ↓reduceIte, Nat.cast_ofNat, m, s]

/-- Order-2 entry formula for `cclH K n 2 (0, x) (y, 0)` (`x, y ≠ 0`). -/
lemma cclH_two_both_swap {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x y : Fin n} (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    cclH K n 2 (cclZ0 hn, x) (y, cclZ0 hn) =
      if x = y then
        if x.val = 1 then c2 else (c2 - m + 1) * s + (m - 1)
      else if x.val = 1 ∨ y.val = 1 then m - 1 else (m - 2) * s + 1 := by
  intro s m c2
  rw [cclH_both_swap_eq hn hx hy, cclH_two_both hn hy hx]
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [ite_eq_right (Ne.symm hxy), ite_eq_right hxy, if_congr or_comm rfl rfl]

/-! ### Wrapper lemmas for `cclH K n d` entries -/

/-- `cclH K n d` vanishes on entries sharing a row. -/
lemma cclH_zero_row {K : Type*} [Field K] {n d : ℕ} {r c c' : Fin n} :
    cclH K n d (r, c) (r, c') = 0 := by
  rw [cclH_eq_minor, ite_eq_left (Or.inl rfl)]

/-- `cclH K n d` vanishes on entries sharing a column. -/
lemma cclH_zero_col {K : Type*} [Field K] {n d : ℕ} {r c r' : Fin n} :
    cclH K n d (r, c) (r', c) = 0 := by
  rw [cclH_eq_minor, ite_eq_left (Or.inr rfl)]

/-- Symmetry and transpose helper putting `(c, 0)` in the first argument as `(0, c)`. -/
lemma cclH_symm_x0 {K : Type*} [Field K] {n d : ℕ} (hn : 4 ≤ n) (c x y : Fin n) :
    cclH K n d (x, y) (c, cclZ0 hn) = cclH K n d (cclZ0 hn, c) (y, x) := by
  rw [cclH_symm, ← cclH_transpose]

private lemma cclZ1Idx_mem_union_pair_iff {n : ℕ} (hn : 4 ≤ n) (x y z : Fin n) :
    cclZ1Idx hn ∈ ({x} ∪ {y, z} : Finset (Fin n)) ↔ x.val = 1 ∨ y.val = 1 ∨ z.val = 1 := by
  rw [Finset.mem_union, Finset.mem_singleton, cclZ1Idx_mem_pair_iff hn y z, Fin.ext_iff,
    cclZ1Idx, eq_comm]

private lemma cclH_one_0x {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {c r' c' : Fin n} (hc : c.val ≠ 0) (hr' : r'.val ≠ 0) (hc' : c'.val ≠ 0) (hcc : c ≠ c') :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    cclH K n 1 (cclZ0 hn, c) (r', c') =
      if r' = c ∨ r' = c' then
        if c.val = 1 ∨ c'.val = 1 then m - 1 else (m - 2) * s + 1
      else if r'.val = 1 ∨ c.val = 1 ∨ c'.val = 1 then 2 else 2 * s := by
  intro s m
  rw [(cclH_mem_left_coeff (K := K) hn hc hr' hc' hcc).2.1]
  by_cases hxy : r' = c ∨ r' = c'
  · rw [ite_eq_left hxy, ite_eq_left hxy, cclElem_one_sdiff hn (cclPair_sub_S hc hc'),
      Finset.card_pair hcc]
    have hiff := cclZ1Idx_mem_pair_iff hn c c'
    by_cases h1 : c.val = 1 ∨ c'.val = 1
    · simp only [hiff.2 h1, h1, ↓reduceIte, Nat.cast_ofNat, m]; ring
    · simp only [mt hiff.1 h1, h1, ↓reduceIte, Nat.cast_ofNat, m, s]
  · rw [ite_eq_right hxy, ite_eq_right hxy, cclElem_zero_sdiff hn]
    have hiff := cclZ1Idx_mem_union_pair_iff hn r' c c'
    by_cases h1 : r'.val = 1 ∨ c.val = 1 ∨ c'.val = 1
    · simp only [hiff.2 h1, h1, ↓reduceIte, mul_one]
    · simp only [mt hiff.1 h1, h1, ↓reduceIte, s]

private lemma cclH_one_pos {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {r r' c c' : Fin n} (hr : r.val ≠ 0) (hr' : r'.val ≠ 0) (hc : c.val ≠ 0) (hc' : c'.val ≠ 0)
    (hrr : r ≠ r') (hcc : c ≠ c') :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    let U : Finset (Fin n) := {r, r'} ∪ {c, c'}
    let k := (({r, r'} : Finset (Fin n)) \ {c, c'}).card
    cclH K n 1 (r, c) (r', c') =
      if k = 0 then
        (-2 * c2 - 2 * m / s) * (if cclZ1Idx hn ∈ U then 1 else s) +
          2 * (if cclZ1Idx hn ∈ U then c2 - m + 1 else (c2 - 2 * m + 3) * s + (m - 2))
      else if k = 1 then
        (-m - s⁻¹) * (if cclZ1Idx hn ∈ U then 1 else s) +
          3 * (if cclZ1Idx hn ∈ U then m - 2 else (m - 3) * s + 1)
      else 4 * (if cclZ1Idx hn ∈ U then 1 else s) := by
  intro s m c2 U k
  have hUS : U ⊆ cclS n := Finset.union_subset (cclPair_sub_S hr hr') (cclPair_sub_S hc hc')
  have hm := (cclMinor_none_coeff (K := K) hn hr hr' hc hc' hrr hcc).2.1
  dsimp only at hm
  rw [cclH_eq_minor, ite_eq_right (not_or.2 ⟨hrr, hcc⟩), hm, cclAPS_coeff_one_eq hn,
    cclAPS_coeff_zero hn, cclElem_zero_sdiff hn U, cclElem_one_sdiff hn hUS,
    cclElem_two_sdiff hn hUS]
  have hUc : U.card = 2 + k := by
    have hi := Finset.card_sdiff_add_card_inter ({r, r'} : Finset (Fin n)) {c, c'}
    have hu := Finset.card_union_add_card_inter ({r, r'} : Finset (Fin n)) {c, c'}
    rw [Finset.card_pair hrr] at hi
    rw [Finset.card_pair hrr, Finset.card_pair hcc] at hu
    exact Nat.add_right_cancel (hu.trans (by rw [add_assoc, hi]))
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0, ite_eq_left hk0, hUc, hk0]
    by_cases hh : cclZ1Idx hn ∈ U
    · simp only [hh, ↓reduceIte, show (2 + 0 : ℕ) - 1 = 1 from rfl, Nat.cast_one,
        show (1 : ℕ) + 1 = 2 from rfl, Nat.choose_self, m, c2, s]; ring
    · simp only [hh, ↓reduceIte, Nat.add_zero, Nat.cast_ofNat,
        show (2 : ℕ) + 1 = 3 from rfl, show (3 : ℕ).choose 2 = 3 by decide, m, c2, s]
  · by_cases hk1 : k = 1
    · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_left hk1, ite_eq_left hk1, hUc, hk1]
      by_cases hh : cclZ1Idx hn ∈ U
      · simp only [hh, ↓reduceIte, Nat.reduceAdd, Nat.cast_ofNat, m, s]; ring
      · simp only [hh, ↓reduceIte, Nat.reduceAdd, Nat.cast_ofNat, m, s]
    · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk1]

/-- Order-2 entry formula for `cclH K n 2 (0, c) (r', c')`. -/
lemma cclH_two_0x {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {c r' c' : Fin n} (hc : c.val ≠ 0) (hr' : r'.val ≠ 0) (hc' : c'.val ≠ 0) (hcc : c ≠ c') :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    cclH K n 2 (cclZ0 hn, c) (r', c') =
      if r' = c ∨ r' = c' then
        3 * (if c.val = 1 ∨ c'.val = 1 then c2 - m + 1 else (c2 - 2 * m + 3) * s + (m - 2))
      else
        4 * (if r'.val = 1 ∨ c.val = 1 ∨ c'.val = 1 then m - 2 else (m - 3) * s + 1) := by
  intro s m c2
  rw [(cclH_mem_left_coeff (K := K) hn hc hr' hc' hcc).2.2]
  by_cases hxy : r' = c ∨ r' = c'
  · rw [ite_eq_left hxy, ite_eq_left hxy, cclElem_two_sdiff hn (cclPair_sub_S hc hc'),
      Finset.card_pair hcc]
    have hiff := cclZ1Idx_mem_pair_iff hn c c'
    by_cases h1 : c.val = 1 ∨ c'.val = 1
    · simp only [hiff.2 h1, h1, ↓reduceIte, show (2 : ℕ) - 1 = 1 from rfl, Nat.cast_one,
        show (1 : ℕ) + 1 = 2 from rfl, Nat.choose_self, m, c2]
      ring
    · simp only [mt hiff.1 h1, h1, ↓reduceIte, Nat.cast_ofNat,
        show (2 : ℕ) + 1 = 3 from rfl, show (3 : ℕ).choose 2 = 3 by decide, m, c2, s]
  · rw [ite_eq_right hxy, ite_eq_right hxy]
    have hUS : ({r'} ∪ {c, c'} : Finset (Fin n)) ⊆ cclS n :=
      Finset.union_subset (Finset.singleton_subset_iff.2 (cclFin_mem_cclS_of_ne hr'))
        (cclPair_sub_S hc hc')
    have hUc : ({r'} ∪ {c, c'} : Finset (Fin n)).card = 3 := by
      have hnot : r' ∉ ({c, c'} : Finset (Fin n)) := fun h =>
        (Finset.mem_insert.1 h).elim (fun e => hxy (Or.inl e))
          (fun e => hxy (Or.inr (Finset.mem_singleton.1 e)))
      rw [Finset.singleton_union, Finset.card_insert_of_notMem hnot, Finset.card_pair hcc]
    rw [cclElem_one_sdiff hn hUS, hUc]
    have hiff := cclZ1Idx_mem_union_pair_iff hn r' c c'
    by_cases h1 : r'.val = 1 ∨ c.val = 1 ∨ c'.val = 1
    · simp only [hiff.2 h1, h1, ↓reduceIte, Nat.cast_ofNat, m]; ring
    · simp only [mt hiff.1 h1, h1, ↓reduceIte, Nat.cast_ofNat, m, s]

/-- Order-2 entry formula for `cclH K n 2 (r, c) (r', c')` with all indices nonzero. -/
private lemma cclH_two_pos {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {r r' c c' : Fin n} (hr : r.val ≠ 0) (hr' : r'.val ≠ 0) (hc : c.val ≠ 0) (hc' : c'.val ≠ 0)
    (hrr : r ≠ r') (hcc : c ≠ c') :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    let a0 : RatFunc K := -m - s⁻¹
    let a1 : RatFunc K := -2 * c2 - 2 * m / s
    let a2 : RatFunc K := -(3 * c2 * (3 + (m - 2) * s) + a0 * (m + c2 * s)) * s⁻¹
    let U : Finset (Fin n) := {r, r'} ∪ {c, c'}
    let k := (({r, r'} : Finset (Fin n)) \ {c, c'}).card
    let e1 : RatFunc K := if cclZ1Idx hn ∈ U then m - (U.card - 1 : ℕ) else (m - U.card) * s + 1
    let rk : ℕ := if cclZ1Idx hn ∈ U then U.card - 1 else U.card
    let p2 : RatFunc K := c2 - (rk : RatFunc K) * m + ((rk + 1).choose 2 : RatFunc K)
    let e2 : RatFunc K := if cclZ1Idx hn ∈ U then p2 else p2 * s + (m - rk)
    let e3x9 : RatFunc K :=
      if cclZ1Idx hn ∈ U then 3 * (m - rk - 2) * p2 else 3 * (m - rk - 2) * p2 * s + 9 * p2
    cclH K n 2 (r, c) (r', c') =
      if k = 0 then a2 * (if cclZ1Idx hn ∈ U then 1 else s) + a0 * e2 + e3x9
      else if k = 1 then a1 * (if cclZ1Idx hn ∈ U then 1 else s) + a0 * e1 + 11 * e2
      else 2 * a0 * (if cclZ1Idx hn ∈ U then 1 else s) + 14 * e1 := by
  intro s m c2 a0 a1 a2 U k e1 rk p2 e2 e3x9
  have hUS : U ⊆ cclS n := Finset.union_subset (cclPair_sub_S hr hr') (cclPair_sub_S hc hc')
  have hm := (cclMinor_none_coeff (K := K) hn hr hr' hc hc' hrr hcc).2.2
  dsimp only at hm
  have ha2 : PowerSeries.coeff 2 (cclAPS K n) = a2 := by
    rw [cclAPS_coeff_two hn, cclQ_coeff_two hn, cclD_coeff_two hn, cclAPS_coeff_zero hn]
    dsimp only [a2, a0, c2, m, s]; ring
  have he1 : cclElem K 1 (cclS n \ U) = e1 := by
    rw [cclElem_one_sdiff hn hUS]
    by_cases hh : cclZ1Idx hn ∈ U
    · have hpos : 1 ≤ U.card := Finset.card_pos.2 ⟨cclZ1Idx hn, hh⟩
      simp only [e1, hh, ↓reduceIte, Nat.cast_sub hpos, Nat.cast_one, m]
    · simp only [e1, hh, ↓reduceIte, m, s]
  rw [cclH_eq_minor, ite_eq_right (not_or.2 ⟨hrr, hcc⟩), hm, cclAPS_coeff_zero hn,
    cclAPS_coeff_one_eq hn, ha2, cclElem_zero_sdiff hn U, he1,
    cclElem_two_sdiff hn hUS, cclElem_three_sdiff_mul9 hn hUS]

/-- Cardinality of `{a, b} \ {c, d}` is `0` when the two pairs agree. -/
private lemma cclCard_sdiff_pair_0 {n : ℕ} {a b c d : Fin n}
    (h : ({a, b} : Finset (Fin n)) = {c, d}) :
    (({a, b} : Finset (Fin n)) \ {c, d}).card = 0 := by
  rw [h, Finset.sdiff_self, Finset.card_empty]

private lemma cclCard_sdiff_pair_1_left {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) :
    (({a, b} : Finset (Fin n)) \ {b, c}).card = 1 := by
  have heq : ({a, b} : Finset (Fin n)) \ {b, c} = {a} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ => hx.elim id (fun e => (h (Or.inl e)).elim),
      fun e => ⟨Or.inl e, fun h => h.elim (e ▸ hab) (e ▸ hac)⟩⟩
  rw [heq, Finset.card_singleton]

/-- Order-2 entry formula for `cclH K n 2 (x, x) (y, y)` with distinct nonzero `x, y`. -/
lemma cclH_two_diag_pair {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x y : Fin n} (hx : x.val ≠ 0) (hy : y.val ≠ 0) (hxy : x ≠ y) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    let a0 : RatFunc K := -m - s⁻¹
    let a2 : RatFunc K := -(3 * c2 * (3 + (m - 2) * s) + a0 * (m + c2 * s)) * s⁻¹
    cclH K n 2 (x, x) (y, y) =
      if x.val = 1 ∨ y.val = 1 then
        a2 + a0 * (c2 - m + 1) + 3 * (m - 3) * (c2 - m + 1)
      else
        a2 * s + a0 * ((c2 - 2 * m + 3) * s + (m - 2)) +
          3 * (m - 4) * (c2 - 2 * m + 3) * s + 9 * (c2 - 2 * m + 3) := by
  intro s m c2 a0 a2
  rw [cclH_two_pos hn hx hy hx hy hxy hxy]
  have hk0 : (({x, y} : Finset (Fin n)) \ {x, y}).card = 0 := cclCard_sdiff_pair_0 rfl
  have hcard : ({x, y} ∪ {x, y} : Finset (Fin n)).card = 2 := by
    rw [Finset.union_self, Finset.card_pair hxy]
  have hiff : cclZ1Idx hn ∈ ({x, y} ∪ {x, y} : Finset (Fin n)) ↔ x.val = 1 ∨ y.val = 1 := by
    rw [Finset.union_self, cclZ1Idx_mem_pair_iff hn x y]
  rw [ite_eq_left hk0, hcard]
  by_cases h1 : x.val = 1 ∨ y.val = 1
  · simp only [h1, hiff.2 h1, ↓reduceIte, show (2 : ℕ) - 1 = 1 from rfl, Nat.cast_one,
      show (1 : ℕ) + 1 = 2 from rfl, Nat.choose_self]
    ring
  · simp only [h1, mt hiff.1 h1, ↓reduceIte, Nat.cast_ofNat,
      show (2 : ℕ) + 1 = 3 from rfl, show (3 : ℕ).choose 2 = 3 by decide]
    ring

/-- Binomial identity `2 * choose (n - 2) 2 = m * (m - 1)` where `m = n - 2`. -/
lemma cclTwo_mul_choose_two_m {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    let m : RatFunc K := (n : RatFunc K) - 2
    2 * ((n - 2).choose 2 : RatFunc K) = m * (m - 1) := by
  intro m
  have h := ccl_two_mul_choose_two (K := K) (n - 2)
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at h
  dsimp only [m]; linear_combination h

/-! ### Closed forms for `H₁ *ᵥ z`, `H₀ *ᵥ z₁`, and `H₁ *ᵥ v_k` -/

private lemma cclH_one_mulVec_cclZ_apply {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (a : Fin n × Fin n) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    (cclH K n 1).mulVec (cclZ K n) a =
      if a.1.val = 0 ∧ a.2.val = 0 then 0
      else if (a.1.val = 0 ∧ a.2.val = 1) ∨ (a.1.val = 1 ∧ a.2.val = 0) then 0
      else if (a.1.val = 0 ∧ 2 ≤ a.2.val) ∨ (2 ≤ a.1.val ∧ a.2.val = 0) then (m - 1) * s + 1
      else if a.1.val = 1 ∧ a.2.val = 1 then 0
      else if (a.1.val = 1 ∧ 2 ≤ a.2.val) ∨ (2 ≤ a.1.val ∧ a.2.val = 1) then
        ((m - 1) * s - 1) / s
      else if a.1 = a.2 then -2 * ((m - 1) * s + 1)
      else 2 * ((m - 3) * s + 1) := by
  intro s m
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hsym := cclH_mulVec_transpose (d := 1) (cclZ_transpose (K := K) (n := n))
  let rhs (r c : Fin n) : RatFunc K :=
    if r.val = 0 ∧ c.val = 0 then 0
    else if (r.val = 0 ∧ c.val = 1) ∨ (r.val = 1 ∧ c.val = 0) then 0
    else if (r.val = 0 ∧ 2 ≤ c.val) ∨ (2 ≤ r.val ∧ c.val = 0) then (m - 1) * s + 1
    else if r.val = 1 ∧ c.val = 1 then 0
    else if (r.val = 1 ∧ 2 ≤ c.val) ∨ (2 ≤ r.val ∧ c.val = 1) then ((m - 1) * s - 1) / s
    else if r = c then -2 * ((m - 1) * s + 1)
    else 2 * ((m - 3) * s + 1)
  change (cclH K n 1).mulVec (cclZ K n) a = rhs a.1 a.2
  have hval {r c : Fin n} (hle : r.val ≤ c.val) :
      (cclH K n 1).mulVec (cclZ K n) (r, c) = rhs r c := by
    rw [mulVec_cclZ_eq hn (r, c)]
    by_cases hr0 : r.val = 0
    · obtain rfl : r = cclZ0 hn := Fin.ext hr0
      simp only [cclH_zero_row]
      by_cases hc0 : c.val = 0
      · obtain rfl : c = cclZ0 hn := Fin.ext hc0
        rw [cclH_one_both hn (x := cclZ1Idx hn) (y := cclZ1Idx hn) one_ne_zero one_ne_zero]
        simp only [rhs, cclH_zero_col, cclZ0, and_self, ↓reduceIte, mul_zero, add_zero]
      · by_cases hc1 : c.val = 1
        · obtain rfl : c = cclZ1Idx hn := Fin.ext hc1
          rw [cclH_one_both_swap hn one_ne_zero one_ne_zero]
          simp only [rhs, cclH_zero_col, cclZ0, cclZ1Idx, one_ne_zero,
            and_false, and_self, true_or, ↓reduceIte, mul_zero, add_zero]
        · have h1c : cclZ1Idx hn ≠ c := fun e => hc1 (congrArg Fin.val e.symm)
          rw [cclH_one_both_swap hn hc0 one_ne_zero,
            cclH_one_0x hn hc0 one_ne_zero one_ne_zero h1c.symm]
          simp only [rhs, cclZ0, cclZ1Idx, show 2 ≤ c.val by omega, hc0, hc1,
            show c ≠ (⟨1, by omega⟩ : Fin n) from h1c.symm,
            and_false, or_self, and_self, true_or, or_true, ↓reduceIte, m, s]
          ring
    · by_cases hr1 : r.val = 1
      · obtain rfl : r = cclZ1Idx hn := Fin.ext hr1
        rw [cclH_symm (cclZ0 hn, cclZ0 hn) (cclZ1Idx hn, c),
          cclH_symm (cclZ0 hn, cclZ1Idx hn) (cclZ1Idx hn, c), cclH_symm_x0]
        simp only [cclH_zero_row, cclH_zero_col]
        by_cases hc1 : c.val = 1
        · obtain rfl : c = cclZ1Idx hn := Fin.ext hc1
          rw [cclH_one_both hn one_ne_zero one_ne_zero]
          simp only [rhs, cclH_zero_col, cclZ1Idx, one_ne_zero,
            and_false, false_and, or_self, and_self, ↓reduceIte, mul_zero, add_zero]
        · have hc0 : c.val ≠ 0 := by omega
          have h1c : cclZ1Idx hn ≠ c := fun e => hc1 (congrArg Fin.val e.symm)
          rw [cclH_one_both hn one_ne_zero hc0, cclH_one_0x hn one_ne_zero one_ne_zero hc0 h1c]
          simp only [rhs, cclZ1Idx, hc0, hc1, show 2 ≤ c.val by omega, one_ne_zero,
            show (⟨1, by omega⟩ : Fin n) ≠ c from h1c,
            and_false, false_and, or_self, and_self, true_or, ↓reduceIte, m, s]
          field_simp [hs]
          ring
      · have hc0 : c.val ≠ 0 := by omega
        have hc1 : c.val ≠ 1 := by omega
        have h1r : cclZ1Idx hn ≠ r := fun e => hr1 (congrArg Fin.val e.symm)
        have h1c : cclZ1Idx hn ≠ c := fun e => hc1 (congrArg Fin.val e.symm)
        rw [cclH_symm (cclZ0 hn, cclZ0 hn) (r, c), cclH_one_both hn hr0 hc0,
          cclH_symm (cclZ0 hn, cclZ1Idx hn) (r, c), cclH_one_0x hn one_ne_zero hr0 hc0 h1c,
          cclH_symm_x0, cclH_one_0x hn one_ne_zero hc0 hr0 h1r,
          cclH_one_pos hn hr0 one_ne_zero hc0 one_ne_zero h1r.symm h1c.symm]
        by_cases hrc : r = c
        · subst c
          have hmem : cclZ1Idx hn ∈ ({r, cclZ1Idx hn} ∪ {r, cclZ1Idx hn} : Finset (Fin n)) :=
            Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rw [ite_eq_left rfl, cclCard_sdiff_pair_0 rfl, ite_eq_left rfl]
          simp_rw [ite_eq_left hmem]
          simp only [rhs, hr0, hr1, h1r.symm, show (cclZ1Idx hn).val = 1 from rfl,
            or_true, or_false, and_false, false_and, ↓reduceIte, m, s]
          field_simp [hs]
          ring
        · have hk1 : (({r, cclZ1Idx hn} : Finset (Fin n)) \ {c, cclZ1Idx hn}).card = 1 := by
            rw [Finset.pair_comm c (cclZ1Idx hn)]
            exact cclCard_sdiff_pair_1_left h1r.symm hrc
          have hmem : cclZ1Idx hn ∈ ({r, cclZ1Idx hn} ∪ {c, cclZ1Idx hn} : Finset (Fin n)) :=
            Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rw [ite_eq_right hrc, hk1, ite_eq_right one_ne_zero, ite_eq_left rfl]
          simp_rw [ite_eq_left hmem]
          simp only [rhs, hr0, hr1, hc0, hc1, hrc, Ne.symm hrc, h1r.symm, h1c.symm,
            show (cclZ1Idx hn).val = 1 from rfl,
            or_true, or_false, and_false, false_and, ↓reduceIte, m, s]
          field_simp [hs]
          ring
  obtain ⟨r, c⟩ := a
  by_cases hle : r.val ≤ c.val
  · exact hval hle
  · rw [show (r, c) = ((c, r).2, (c, r).1) from rfl, hsym (c, r), hval (by omega)]
    dsimp only [rhs]
    exact if_congr and_comm rfl
      (if_congr (ccl_swap_pair_iff (·.val = 0) (·.val = 1) r c) rfl
      (if_congr (ccl_swap_pair_iff (·.val = 0) (2 ≤ ·.val) r c) rfl
      (if_congr and_comm rfl
      (if_congr (ccl_swap_pair_iff (·.val = 1) (2 ≤ ·.val) r c) rfl
      (if_congr eq_comm rfl rfl)))))

private lemma cclG_one_sub_H_one_mulVec_cclZ {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (a : Fin n × Fin n) :
    (cclG K n 1 - (cclH K n 1).mulVec (cclZ K n)) a =
      if (a.1.val = 0 ∧ a.2.val = 1) ∨ (a.1.val = 1 ∧ a.2.val = 0) then (n : RatFunc K) - 2
      else if a.1.val = 1 ∧ a.2.val = 1 then -2 * ((n : RatFunc K) - 2) / RatFunc.X
      else if (a.1.val = 1 ∧ 2 ≤ a.2.val) ∨ (2 ≤ a.1.val ∧ a.2.val = 1) then (n : RatFunc K) - 4
      else 0 := by
  obtain ⟨r, c⟩ := a
  simp only [Pi.sub_apply, cclG_one_apply hn, cclH_one_mulVec_cclZ_apply hn]
  by_cases hr0 : r.val = 0 <;> by_cases hc0 : c.val = 0 <;>
    by_cases hr1 : r.val = 1 <;> by_cases hc1 : c.val = 1 <;>
    by_cases hrc : r = c <;>
    try (exfalso; apply hrc; exact Fin.ext (by omega))
  all_goals
    simp_all [show ∀ x : Fin n, x.val ≠ 0 → x.val ≠ 1 → 2 ≤ x.val by intro x hx0 hx1; omega]
  all_goals
    simp only [div_eq_mul_inv, sub_mul, one_mul, mul_assoc,
      mul_inv_cancel₀ (RatFunc.X_ne_zero (K := K)), mul_one]
    ring

/-- Order-1 orthogonality identity in Case 2: `2 * (g₁ ⬝ᵥ z) - z ⬝ᵥ (H₁ *ᵥ z) = 0`. -/
theorem ccl_case2_order1_eq_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    2 * dotProduct (cclG K n 1) (cclZ K n) -
      dotProduct (cclZ K n) ((cclH K n 1).mulVec (cclZ K n)) = 0 := by
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  rw [dotProduct_comm (cclG K n 1), dotProduct_cclZ_symm hn (fun p => cclG_transpose p),
    dotProduct_cclZ_symm hn (cclH_mulVec_transpose cclZ_transpose)]
  simp only [cclG_one_apply hn, cclH_one_mulVec_cclZ_apply hn, cclZ0, cclZ1Idx,
    one_ne_zero, and_self, and_false, false_and, or_self, true_or, ↓reduceIte]
  field_simp [hs]
  ring

/-- Entry formulas for `cclZ1 K n` on the block decomposition `{0} ∪ {1} ∪ cclT n`. -/
private lemma cclZ1_entries {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    cclZ1 K n (cclZ0 hn, cclZ0 hn) = -2 * m / (s * (s + 1)) ∧
    cclZ1 K n (cclZ0 hn, cclZ1Idx hn) = m / (s + 1) ∧
    cclZ1 K n (cclZ1Idx hn, cclZ1Idx hn) = 0 ∧
    (∀ i ∈ cclT n, cclZ1 K n (cclZ0 hn, i) = -1 / (s + 1)) ∧
    (∀ i ∈ cclT n, cclZ1 K n (cclZ1Idx hn, i) = s / (s + 1)) ∧
    (∀ i ∈ cclT n, ∀ j ∈ cclT n, cclZ1 K n (i, j) = 0) := by
  refine ⟨by simp only [cclZ1, cclZ0, and_self, ↓reduceIte],
    by simp only [cclZ1, cclZ0, cclZ1Idx, one_ne_zero, and_false, and_self, true_or, ↓reduceIte],
    by simp only [cclZ1, cclZ1Idx, one_ne_zero, and_false, false_and, or_self,
      show ¬(2 ≤ 1) by omega, ↓reduceIte],
    fun i hi => by
      have hi2 := (Finset.mem_filter.1 hi).2
      simp only [cclZ1, cclZ0, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, hi2,
        and_false, or_self, and_self, true_or, ↓reduceIte],
    fun i hi => by
      have hi2 := (Finset.mem_filter.1 hi).2
      simp only [cclZ1, cclZ1Idx, one_ne_zero, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
        hi2, and_false, false_and, or_self, and_self, true_or, ↓reduceIte],
    fun i hi j hj => by
      have hi2 := (Finset.mem_filter.1 hi).2
      have hj2 := (Finset.mem_filter.1 hj).2
      simp only [cclZ1, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
        show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, and_false, false_and, or_self,
        ↓reduceIte]⟩

/-- Explicit preimage `H₀ *ᵥ z₁ = g₁ - H₁ *ᵥ z`. -/
theorem cclH_zero_mulVec_cclZ1 {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    (cclH K n 0).mulVec (cclZ1 K n) = cclG K n 1 - (cclH K n 1).mulVec (cclZ K n) := by
  let s : RatFunc K := RatFunc.X
  let m : RatFunc K := (n : RatFunc K) - 2
  let D := cclDiagWeight K (n := n)
  let u' : Fin n × Fin n → RatFunc K := fun p => cclZ1 K n p / (D p.1 * D p.2)
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hs1 : (RatFunc.X : RatFunc K) + 1 ≠ 0 := ccl_X_add_one_ne_zero
  obtain ⟨h00, h01, h11, h0i, h1i, hTT⟩ := cclZ1_entries (K := K) hn
  have hdiag (i : Fin n) (hi : i.val ≠ 0) : cclZ1 K n (i, i) = 0 :=
    if h1 : i.val = 1 then by rw [show i = cclZ1Idx hn from Fin.ext h1, h11]
    else hTT i (cclFin_mem_cclT_of_ge (by omega)) i (cclFin_mem_cclT_of_ge (by omega))
  have hu'_sym (p : Fin n × Fin n) : u' (p.2, p.1) = u' p := by
    simp only [u', cclZ1_transpose, mul_comm]
  have hZ0 : (cclZ0 hn).val ≠ 1 := Nat.zero_ne_one
  have hu'_00 : u' (cclZ0 hn, cclZ0 hn) = -2 * m / (s * (s + 1)) := by
    simp only [u', D, h00, cclD_of_ne_one hZ0, mul_one, div_one, m, s]
  have hu'_01 : u' (cclZ0 hn, cclZ1Idx hn) = m / (s * (s + 1)) := by
    simp only [u', D, h01, cclD_of_ne_one hZ0, cclD_one_eq hn, one_mul, m, s]
    field_simp [hs, hs1]
  have hu'_0i (i : Fin n) (hi : i ∈ cclT n) : u' (cclZ0 hn, i) = -1 / (s + 1) := by
    have hi2 := (Finset.mem_filter.1 hi).2
    simp only [u', D, h0i i hi, cclD_of_ne_one hZ0,
      cclD_of_ne_one (by omega : i.val ≠ 1), mul_one, div_one, s]
  have hu'_1i (i : Fin n) (hi : i ∈ cclT n) : u' (cclZ1Idx hn, i) = 1 / (s + 1) := by
    have hi2 := (Finset.mem_filter.1 hi).2
    simp only [u', D, h1i i hi, cclD_one_eq hn, cclD_of_ne_one (by omega : i.val ≠ 1), mul_one, s]
    field_simp [hs, hs1]
  have hu'_TT (i : Fin n) (hi : i ∈ cclT n) (j : Fin n) (hj : j ∈ cclT n) : u' (i, j) = 0 := by
    simp only [u', hTT i hi j hj, zero_div]
  let row : Fin n → RatFunc K := fun x =>
    if x.val = 0 then -m / s else if x.val = 1 then m / s else 0
  have hrow (x : Fin n) : ∑ q : Fin n, u' (x, q) = row x := by
    by_cases hx0 : x.val = 0
    · obtain rfl : x = cclZ0 hn := Fin.ext hx0
      rw [sum_fin_split2 hn, hu'_00, hu'_01, Finset.sum_congr rfl hu'_0i, sum_cclT_const hn]
      simp only [row, cclZ0, ↓reduceIte, m, s]
      field_simp [hs, hs1]
      ring
    · by_cases hx1 : x.val = 1
      · obtain rfl : x = cclZ1Idx hn := Fin.ext hx1
        rw [sum_fin_split2 hn, hu'_sym (cclZ0 hn, cclZ1Idx hn), hu'_01,
          show u' (cclZ1Idx hn, cclZ1Idx hn) = 0 by simp only [u', h11, zero_div],
          Finset.sum_congr rfl hu'_1i, sum_cclT_const hn]
        simp only [row, cclZ1Idx, one_ne_zero, ↓reduceIte, m, s]
        field_simp [hs, hs1]
        ring
      · have hxT : x ∈ cclT n := cclFin_mem_cclT_of_ge (by omega)
        rw [sum_fin_split2 hn, hu'_sym (cclZ0 hn, x), hu'_0i x hxT,
          hu'_sym (cclZ1Idx hn, x), hu'_1i x hxT, Finset.sum_eq_zero (hu'_TT x hxT)]
        simp only [row, hx0, hx1, ↓reduceIte]
        field_simp [hs1]
        ring
  refine cclH_zero_mulVec_eq_of_row_sums hn cclZ1_transpose
    (fun a => by simp only [Pi.sub_apply, cclG_transpose, cclH_mulVec_transpose cclZ_transpose])
    hdiag row hrow ?_ ?_ ?_ ?_ ?_
  · rw [sum_fin_split2 hn, Finset.sum_eq_zero fun i hi => by
      have hi2 := (Finset.mem_filter.1 hi).2
      simp only [row, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, ↓reduceIte]]
    simp only [row, cclZ0, cclZ1Idx, one_ne_zero, ↓reduceIte]
    ring
  · simp only [cclG_one_sub_H_one_mulVec_cclZ hn, cclZ0, zero_ne_one, show ¬(2 ≤ 0) by omega,
      and_false, false_and, or_self, ↓reduceIte]
  · intro x hx
    by_cases hx1 : x.val = 1
    · simp only [row, cclG_one_sub_H_one_mulVec_cclZ hn, cclZ0, hx1,
        zero_ne_one, one_ne_zero, and_self, true_or, ↓reduceIte, m, s]
      field_simp [hs]
    · simp only [row, cclG_one_sub_H_one_mulVec_cclZ hn, cclZ0, hx, hx1, zero_ne_one,
        show ¬(2 ≤ 0) by omega, and_false, false_and, or_self, ↓reduceIte, mul_zero]
  · intro x hx
    rw [cclG_one_sub_H_one_mulVec_cclZ hn]
    by_cases hx1 : x.val = 1
    · obtain rfl : x = cclZ1Idx hn := Fin.ext hx1
      rw [cclD_one_eq hn]
      simp only [row, cclZ1Idx, one_ne_zero, and_false, false_and, or_self, and_self, ↓reduceIte,
        m, s]
      field_simp [hs]
    · simp only [row, hx, hx1, and_false, false_and, or_self, ↓reduceIte, mul_zero]
  · intro i j hi hj hlt
    dsimp only [u', D] at hu'_1i hu'_TT ⊢
    rw [cclG_one_sub_H_one_mulVec_cclZ hn]
    by_cases hi1 : i.val = 1
    · obtain rfl : i = cclZ1Idx hn := Fin.ext hi1
      have hj2 : 2 ≤ j.val := by omega
      rw [hu'_1i j (cclFin_mem_cclT_of_ge hj2), cclD_one_eq hn,
        cclD_of_ne_one (by omega : j.val ≠ 1)]
      simp only [row, cclZ1Idx, one_ne_zero, hj, show j.val ≠ 1 by omega, hj2,
        true_and, and_false, or_self, true_or, ↓reduceIte, m, s]
      field_simp [hs, hs1]
      ring
    · rw [hu'_TT i (cclFin_mem_cclT_of_ge (by omega)) j (cclFin_mem_cclT_of_ge (by omega))]
      simp only [row, hi, hi1, hj, show j.val ≠ 1 by omega,
        and_false, false_and, or_self, ↓reduceIte, mul_zero]
      ring

private lemma cclH_one_pos_diag {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {r c x : Fin n} (hr : r.val ≠ 0) (hc : c.val ≠ 0) (hx : x.val ≠ 0)
    (hrx : r ≠ x) (hcx : c ≠ x) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    cclH K n 1 (r, c) (x, x) =
      if r = c then
        (-2 * c2 - 2 * m / s) * (if r.val = 1 ∨ c.val = 1 ∨ x.val = 1 then 1 else s) +
          2 * (if r.val = 1 ∨ c.val = 1 ∨ x.val = 1 then c2 - m + 1
            else (c2 - 2 * m + 3) * s + (m - 2))
      else
        (-m - s⁻¹) * (if r.val = 1 ∨ c.val = 1 ∨ x.val = 1 then 1 else s) +
          3 * (if r.val = 1 ∨ c.val = 1 ∨ x.val = 1 then m - 2 else (m - 3) * s + 1) := by
  intro s m c2
  rw [cclH_one_pos hn hr hx hc hx hrx hcx]
  have hiff : cclZ1Idx hn ∈ ({r, x} ∪ {c, x} : Finset (Fin n)) ↔
      r.val = 1 ∨ c.val = 1 ∨ x.val = 1 := by
    rw [Finset.mem_union, cclZ1Idx_mem_pair_iff hn r x, cclZ1Idx_mem_pair_iff hn c x]
    tauto
  by_cases hrc : r = c
  · subst hrc
    rw [ite_eq_left rfl, cclCard_sdiff_pair_0 rfl, ite_eq_left rfl]
    simp_rw [if_congr hiff rfl rfl]
    rfl
  · have hk1 : (({r, x} : Finset (Fin n)) \ {c, x}).card = 1 := by
      rw [Finset.pair_comm c x]; exact cclCard_sdiff_pair_1_left hrx hrc
    rw [ite_eq_right hrc, hk1, ite_eq_right one_ne_zero, ite_eq_left rfl]
    simp_rw [if_congr hiff rfl rfl]
    rfl

private lemma cclH_one_mulVec_cclV_eq_sub_z {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) (x : Fin n × Fin n) :
    (cclH K n 1).mulVec (cclV K n k) x =
      -(cclH K n 1).mulVec (cclZ K n) x - cclH K n 1 x (cclZ0 hn, cclZ0 hn) +
        cclH K n 1 x (cclZ0 hn, k) + cclH K n 1 x (k, cclZ0 hn) + cclH K n 1 x (k, k) := by
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  rw [mulVec_cclV_eq hn hk x, mulVec_cclZ_eq hn x]
  field_simp [hs]
  ring

private lemma cclH_one_mulVec_cclV_nonk {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k r c : Fin n} (hk : 2 ≤ k.val) (hr0 : r.val ≠ 0) (hc0 : c.val ≠ 0)
    (hrk : r ≠ k) (hck : c ≠ k) (hle : r.val ≤ c.val) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    (cclH K n 1).mulVec (cclV K n k) (r, c) =
      if r.val = 1 ∧ c.val = 1 then -2 * m / s
      else if r.val = 1 then m - 2
      else 0 := by
  intro s m
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hk0 : k.val ≠ 0 := by omega
  have hk1 : k.val ≠ 1 := by omega
  rw [cclH_one_mulVec_cclV_eq_sub_z hn hk, cclH_one_mulVec_cclZ_apply hn,
    cclH_symm (cclZ0 hn, cclZ0 hn) (r, c), cclH_one_both hn hr0 hc0,
    cclH_symm (cclZ0 hn, k) (r, c), cclH_one_0x hn hk0 hr0 hc0 (Ne.symm hck),
    cclH_symm_x0, cclH_one_0x hn hk0 hc0 hr0 (Ne.symm hrk),
    cclH_one_pos_diag hn hr0 hc0 hk0 hrk hck]
  by_cases hr1 : r.val = 1
  · by_cases hc1 : c.val = 1
    · rw [(Fin.ext (hr1.trans hc1.symm) : r = c)]
      simp only [hc1, hck, hk1, one_ne_zero, show ¬(2 ≤ 1) by omega, and_false,
        false_and, or_self, or_false, or_true, and_self, ↓reduceIte, m, s]
      field_simp [hs]
      ring
    · have hrc : r ≠ c := fun e => hc1 (e ▸ hr1)
      simp only [hr1, hc0, hc1, hrc, Ne.symm hrc, hrk, hck, hk1, one_ne_zero,
        show 2 ≤ c.val by omega, and_false, false_and, or_self, or_false, or_true, and_self,
        ↓reduceIte, m]
      field_simp [hs]
      ring
  · have hc1 : c.val ≠ 1 := by omega
    by_cases hrc : r = c
    · subst c
      simp only [hr0, hr1, hrk, hk1, show 2 ≤ r.val by omega, and_false, false_and,
        or_self, or_true, and_self, ↓reduceIte]
      field_simp [hs]
      ring
    · simp only [hr0, hr1, hc0, hc1, hrc, Ne.symm hrc, hrk, hck, hk1,
        show 2 ≤ r.val by omega, show 2 ≤ c.val by omega, and_false, false_and, or_self,
        and_self, ↓reduceIte]
      field_simp [hs]
      ring

/-- Closed form for `(cclH K n 1).mulVec (cclV K n k)` for `2 ≤ k.val`. -/
lemma cclH_one_mulVec_cclV_apply {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) (a : Fin n × Fin n) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    (cclH K n 1).mulVec (cclV K n k) a =
      if a.1.val = 0 ∧ a.2.val = 0 then 0
      else if (a.1.val = 0 ∧ a.2.val = 1) ∨ (a.1.val = 1 ∧ a.2.val = 0) then m
      else if (a.1.val = 0 ∧ a.2 = k) ∨ (a.1 = k ∧ a.2.val = 0) then -((m - 1) * s + 1)
      else if a.1.val = 1 ∧ a.2.val = 1 then -2 * m / s
      else if (a.1.val = 1 ∧ a.2 = k) ∨ (a.1 = k ∧ a.2.val = 1) then -(s - 1) / s
      else if (a.1.val = 1 ∧ 2 ≤ a.2.val) ∨ (2 ≤ a.1.val ∧ a.2.val = 1) then m - 2
      else if a.1 = k ∧ a.2 = k then 2 * ((m - 1) * s + 1)
      else if (2 ≤ a.1.val ∧ a.2 = k) ∨ (a.1 = k ∧ 2 ≤ a.2.val) then -((m - 3) * s + 1)
      else 0 := by
  intro s m
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hk0 : k.val ≠ 0 := by omega
  have hk1 : k.val ≠ 1 := by omega
  have hsym := cclH_mulVec_transpose (d := 1) (cclV_transpose (K := K) k)
  let rhs (r c : Fin n) : RatFunc K :=
    if r.val = 0 ∧ c.val = 0 then 0
    else if (r.val = 0 ∧ c.val = 1) ∨ (r.val = 1 ∧ c.val = 0) then m
    else if (r.val = 0 ∧ c = k) ∨ (r = k ∧ c.val = 0) then -((m - 1) * s + 1)
    else if r.val = 1 ∧ c.val = 1 then -2 * m / s
    else if (r.val = 1 ∧ c = k) ∨ (r = k ∧ c.val = 1) then -(s - 1) / s
    else if (r.val = 1 ∧ 2 ≤ c.val) ∨ (2 ≤ r.val ∧ c.val = 1) then m - 2
    else if r = k ∧ c = k then 2 * ((m - 1) * s + 1)
    else if (2 ≤ r.val ∧ c = k) ∨ (r = k ∧ 2 ≤ c.val) then -((m - 3) * s + 1)
    else 0
  have hrhs_sym (r c : Fin n) : rhs c r = rhs r c :=
    if_congr and_comm rfl (if_congr (ccl_swap_pair_iff (·.val = 0) (·.val = 1) r c) rfl
    (if_congr (ccl_swap_pair_iff (·.val = 0) (· = k) r c) rfl (if_congr and_comm rfl
    (if_congr (ccl_swap_pair_iff (·.val = 1) (· = k) r c) rfl
    (if_congr (ccl_swap_pair_iff (·.val = 1) (2 ≤ ·.val) r c) rfl (if_congr and_comm rfl
    (if_congr (ccl_swap_pair_iff (2 ≤ ·.val) (· = k) r c) rfl rfl)))))))
  have hk_pos (c : Fin n) (hc0 : c.val ≠ 0) :
      (cclH K n 1).mulVec (cclV K n k) (k, c) = rhs k c := by
    rw [cclH_one_mulVec_cclV_eq_sub_z hn hk, cclH_one_mulVec_cclZ_apply hn,
      cclH_symm (cclZ0 hn, cclZ0 hn) (k, c), cclH_one_both hn hk0 hc0,
      cclH_symm (cclZ0 hn, k) (k, c), cclH_symm_x0]
    by_cases hck : c = k
    · subst c
      simp only [rhs, cclH_zero_row, cclH_zero_col, hk0, hk1, hk, and_false, false_and, or_self,
        and_self, ↓reduceIte, m, s]
      field_simp [hs]; ring
    · rw [cclH_one_0x hn hk0 hk0 hc0 (Ne.symm hck)]
      by_cases hc1 : c.val = 1
      · simp only [rhs, cclH_zero_row, cclH_zero_col, hk0, hk1, hk, hc1, hck, Ne.symm hck,
          one_ne_zero, and_false, false_and, or_self, and_self, true_or, or_true, ↓reduceIte, m, s]
        field_simp [hs]; ring
      · simp only [rhs, cclH_zero_row, cclH_zero_col, hk0, hk1, hk, hc0, hc1,
          show 2 ≤ c.val by omega, hck, Ne.symm hck,
          and_false, false_and, or_self, and_self, true_or, or_true, ↓reduceIte, m, s]
        field_simp [hs]; ring
  change (cclH K n 1).mulVec (cclV K n k) a = rhs a.1 a.2
  obtain ⟨r, c⟩ := a
  wlog hle : r.val ≤ c.val generalizing r c
  · rw [show (r, c) = ((c, r).2, (c, r).1) from rfl, hsym, hrhs_sym]
    exact this c r (by omega)
  by_cases hr0 : r.val = 0
  · obtain rfl : r = cclZ0 hn := Fin.ext hr0
    rw [cclH_one_mulVec_cclV_eq_sub_z hn hk, cclH_one_mulVec_cclZ_apply hn]
    simp only [cclH_zero_row]
    by_cases hc0 : c.val = 0
    · obtain rfl : c = cclZ0 hn := Fin.ext hc0
      rw [cclH_one_both hn hk0 hk0]
      simp only [rhs, cclH_zero_col, cclZ0, and_self, ↓reduceIte, neg_zero, sub_zero, add_zero]
    · rw [cclH_one_both_swap hn hc0 hk0]
      by_cases hck : c = k
      · subst c
        simp only [rhs, cclH_zero_col, cclZ0, hk0, hk1, hk, and_false, or_self, and_self, true_or,
          ↓reduceIte, m, s]; ring
      · rw [cclH_one_0x hn hc0 hk0 hk0 hck]
        by_cases hc1 : c.val = 1
        · simp only [rhs, cclZ0, hc1, hk1, hck, Ne.symm hck, one_ne_zero, zero_ne_one,
            and_false, and_self, true_or, or_true, ↓reduceIte, m, s]; ring
        · simp only [rhs, cclZ0, hc0, hc1, show 2 ≤ c.val by omega, hk1, hck, Ne.symm hck,
            show (⟨0, by omega⟩ : Fin n) ≠ k from fun e => hk0 (congrArg Fin.val e.symm),
            zero_ne_one, and_false, false_and, or_self, and_self, true_or, or_true,
            ↓reduceIte, m, s]; ring
  · have hc0 : c.val ≠ 0 := by omega
    by_cases hrk : r = k
    · exact hrk ▸ hk_pos c hc0
    · by_cases hck : c = k
      · rw [hck, show (r, k) = ((k, r).2, (k, r).1) from rfl, hsym, hrhs_sym]
        exact hk_pos r hr0
      · rw [cclH_one_mulVec_cclV_nonk hn hk hr0 hc0 hrk hck hle]
        by_cases hr1 : r.val = 1
        · by_cases hc1 : c.val = 1
          · simp only [rhs, hr1, hc1, hrk, hck, one_ne_zero, and_false, false_and, or_self,
              and_self, ↓reduceIte, m, s]
          · simp only [rhs, hr1, hc0, hc1, hrk, hck, one_ne_zero, show 2 ≤ c.val by omega,
              and_false, or_self, and_self, true_or, ↓reduceIte, m]
        · simp only [rhs, hr0, hr1, hc0, show c.val ≠ 1 by omega, hrk, hck, and_false, false_and,
            or_self, ↓reduceIte]

/-! ### Case 2 scalar identities and `v_j ⬝ᵥ (H₁ *ᵥ v_k) = 0` -/

/-- `v_j ⬝ᵥ (H₁ *ᵥ v_k) = 0` for all `2 ≤ j.val, k.val`. -/
theorem cclV_dot_cclH_one_cclV {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (j k : Fin n) (hj : 2 ≤ j.val) (hk : 2 ≤ k.val) :
    dotProduct (cclV K n j) ((cclH K n 1).mulVec (cclV K n k)) = 0 := by
  have hs : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  rw [dotProduct_cclV_symm hn hj (cclH_mulVec_transpose (cclV_transpose k))]
  simp only [cclH_one_mulVec_cclV_apply hn hk, cclZ0, cclZ1Idx,
    one_ne_zero, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega,
    hj, and_false, false_and, or_self, and_self, true_or, ↓reduceIte]
  by_cases hjk : j = k
  · subst hjk
    simp only [and_self, true_or, ↓reduceIte]; field_simp [hs]; ring
  · simp only [hjk,
      show (⟨0, by omega⟩ : Fin n) ≠ k from fun e => by
        have := congrArg Fin.val e; dsimp at this; omega,
      zero_ne_one, and_self, and_false, false_and, or_self, ↓reduceIte]
    field_simp [hs]; ring

private lemma ccl_choose_two_sub2_eq {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    ((n - 2).choose 2 : RatFunc K) = ((n - 3).choose 2 : RatFunc K) + ((n : RatFunc K) - 3) := by
  have hpas : (n - 2).choose 2 = (n - 3).choose 2 + (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hc := congrArg (Nat.cast (R := RatFunc K)) hpas
  rwa [Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat] at hc

private lemma cclG_two_zero_ge2_m {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    cclG K n 2 (cclZ0 hn, k) = 3 * ((c2 - m + 1) * s + (m - 1)) := by
  intro s m c2
  rw [cclG_two_zero_ge2 hn hk]
  dsimp only [m, c2, s]
  linear_combination -3 * RatFunc.X * ccl_choose_two_sub2_eq (K := K) hn

private lemma cclG_two_one_one_m {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    let a0 : RatFunc K := -m - s⁻¹
    let a2 : RatFunc K := -(3 * c2 * (3 + (m - 2) * s) + a0 * (m + c2 * s)) * s⁻¹
    cclG K n 2 (cclZ1Idx hn, cclZ1Idx hn) = a2 + a0 * c2 + 3 * (m - 2) * c2 := by
  intro s m c2 a0 a2
  rw [cclG_two_one_one hn, cclAPS_coeff_two hn, cclQ_coeff_two hn, cclD_coeff_two hn,
    cclAPS_coeff_zero hn]
  have h3 := ccl_three_mul_choose_three (K := K) (n - 2)
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at h3
  dsimp only [a2, a0, c2, m, s]
  linear_combination 3 * h3

private lemma cclG_two_diag_ge2_m {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
    let a0 : RatFunc K := -m - s⁻¹
    let a2 : RatFunc K := -(3 * c2 * (3 + (m - 2) * s) + a0 * (m + c2 * s)) * s⁻¹
    cclG K n 2 (k, k) =
      a2 * s + a0 * ((c2 - m + 1) * s + (m - 1)) +
        3 * (m - 3) * (c2 - m + 1) * s + 9 * (c2 - m + 1) := by
  intro s m c2 a0 a2
  rw [cclG_two_diag_ge2 hn hk, cclAPS_coeff_two hn, cclQ_coeff_two hn, cclD_coeff_two hn,
    cclAPS_coeff_zero hn]
  have h3b := ccl_three_mul_choose_three (K := K) (n - 3)
  rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat] at h3b
  dsimp only [a2, a0, c2, m, s]
  linear_combination 3 * RatFunc.X * h3b +
    (-3 * ((n : RatFunc K) - 5) * RatFunc.X - 9 -
      (-(n : RatFunc K) + 2 - RatFunc.X⁻¹) * RatFunc.X) * ccl_choose_two_sub2_eq (K := K) hn

private lemma dotProduct_cclZ1_symm {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {F : Fin n × Fin n → RatFunc K} (hF : ∀ p, F (p.2, p.1) = F p) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    dotProduct (cclZ1 K n) F =
      (-2 * m / (s * (s + 1))) * F (cclZ0 hn, cclZ0 hn) +
        2 * (m / (s + 1)) * F (cclZ0 hn, cclZ1Idx hn) +
        2 * ∑ i ∈ cclT n,
          ((-1 / (s + 1)) * F (cclZ0 hn, i) + (s / (s + 1)) * F (cclZ1Idx hn, i)) := by
  intro s m
  obtain ⟨h00, h01, h11, h0i, h1i, hTT⟩ := cclZ1_entries (K := K) hn
  let B : Finset (Fin n) := {cclZ0 hn, cclZ1Idx hn}
  have hBc : Bᶜ = cclT n := by
    ext i
    simp only [B, cclT, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and, not_or, Fin.ext_iff, cclZ0, cclZ1Idx]
    omega
  rw [dotProduct_symm_of_support_block B cclZ1_transpose hF (by simpa only [hBc] using hTT), hBc]
  simp only [B, Finset.sum_pair (cclZ0_ne_cclZ1Idx hn)]
  rw [h00, h01, cclZ1_transpose (cclZ0 hn, cclZ1Idx hn), h01, h11, hF (cclZ0 hn, cclZ1Idx hn),
    Finset.sum_congr rfl fun i hi => by rw [h0i i hi, h1i i hi]]
  ring

/-- Order-2 scalar identity in Case 2:
`2 * (g₂ ⬝ᵥ z) - z ⬝ᵥ (H₂ *ᵥ z) + z₁ ⬝ᵥ (H₀ *ᵥ z₁) = 4 * (n - 2) / (s + 1)`. -/
theorem ccl_case2_val2 {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    2 * dotProduct (cclG K n 2) (cclZ K n) -
      dotProduct (cclZ K n) ((cclH K n 2).mulVec (cclZ K n)) +
      dotProduct (cclZ1 K n) ((cclH K n 0).mulVec (cclZ1 K n)) =
      4 * ((n : RatFunc K) - 2) / (RatFunc.X + 1) := by
  let s : RatFunc K := RatFunc.X
  let m : RatFunc K := (n : RatFunc K) - 2
  have hs : s ≠ 0 := RatFunc.X_ne_zero
  have hs1 : s + 1 ≠ 0 := ccl_X_add_one_ne_zero
  have h2c := cclTwo_mul_choose_two_m (K := K) hn
  dsimp only at h2c
  have hg2z : dotProduct (cclG K n 2) (cclZ K n) =
      -s⁻¹ * (m + ((n - 2).choose 2 : RatFunc K) * s) +
        6 * ((n - 2).choose 2 : RatFunc K) +
        s * (-(3 * ((n - 2).choose 2 : RatFunc K) * (3 + (m - 2) * s) +
            (-m - s⁻¹) * (m + ((n - 2).choose 2 : RatFunc K) * s)) * s⁻¹ +
          (-m - s⁻¹) * ((n - 2).choose 2 : RatFunc K) +
          3 * (m - 2) * ((n - 2).choose 2 : RatFunc K)) := by
    rw [dotProduct_comm, dotProduct_cclZ_symm hn (fun p => cclG_transpose p),
      cclG_two_zero_zero hn, cclG_two_zero_one hn, cclG_two_one_one_m hn]
    ring
  have hzH2z : dotProduct (cclZ K n) ((cclH K n 2).mulVec (cclZ K n)) = 0 := by
    rw [dotProduct_cclZ_symm hn (cclH_mulVec_transpose cclZ_transpose),
      mulVec_cclZ_eq hn (cclZ0 hn, cclZ0 hn), mulVec_cclZ_eq hn (cclZ0 hn, cclZ1Idx hn),
      mulVec_cclZ_eq hn (cclZ1Idx hn, cclZ1Idx hn)]
    simp only [cclH_zero_row, cclH_zero_col]
    rw [cclH_two_both hn one_ne_zero one_ne_zero, cclH_two_both_swap hn one_ne_zero one_ne_zero,
      cclH_symm (cclZ0 hn, cclZ0 hn) (cclZ1Idx hn, cclZ1Idx hn),
      cclH_two_both hn one_ne_zero one_ne_zero]
    simp only [cclZ1Idx, ↓reduceIte, mul_zero, add_zero, zero_add]
    dsimp only [s] at hs
    field_simp [hs]
    ring
  have hz1H0z1 : dotProduct (cclZ1 K n) ((cclH K n 0).mulVec (cclZ1 K n)) =
      2 * m * (m + s * (m - 2)) / (s + 1) := by
    let D : Fin n × Fin n → RatFunc K := cclG K n 1 - (cclH K n 1).mulVec (cclZ K n)
    have hDsym (p : Fin n × Fin n) : D (p.2, p.1) = D p := by
      simp only [D, Pi.sub_apply, cclG_transpose, cclH_mulVec_transpose cclZ_transpose]
    rw [cclH_zero_mulVec_cclZ1 hn, dotProduct_cclZ1_symm hn hDsym]
    have hi_term (i : Fin n) (hi : i ∈ cclT n) :
        (-1 / (s + 1)) * D (cclZ0 hn, i) + (s / (s + 1)) * D (cclZ1Idx hn, i) =
          (s / (s + 1)) * (m - 2) := by
      have hi2 := (Finset.mem_filter.1 hi).2
      simp only [D, cclG_one_sub_H_one_mulVec_cclZ hn, cclZ0, cclZ1Idx, one_ne_zero, zero_ne_one,
        show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, hi2,
        and_false, false_and, or_self, and_self, true_or, ↓reduceIte]
      dsimp only [m]
      ring
    rw [Finset.sum_congr rfl hi_term, sum_cclT_const hn]
    simp only [D, cclG_one_sub_H_one_mulVec_cclZ hn, cclZ0, cclZ1Idx, one_ne_zero, zero_ne_one,
      show ¬(2 ≤ 0) by omega, and_false, false_and, or_self, and_self, true_or, ↓reduceIte]
    change _ = 2 * m * (m + s * (m - 2)) / (s + 1)
    dsimp only [m, s] at hs1 ⊢
    field_simp [hs1]
    ring
  rw [hg2z, hzH2z, hz1H0z1]
  change _ = 4 * m / (s + 1)
  field_simp [hs, hs1]
  dsimp only [m]
  linear_combination -4 * s * (s + 1) * h2c

/-- Order-2 pairing with `v_j` in Case 2:
`v_j ⬝ᵥ (g₂ - H₂ *ᵥ z - H₁ *ᵥ z₁) = -4 * (n - 1) / (s + 1)`. -/
theorem ccl_case2_vr {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (j : Fin n) (hj : 2 ≤ j.val) :
    dotProduct (cclV K n j)
      (cclG K n 2 - (cclH K n 2).mulVec (cclZ K n) - (cclH K n 1).mulVec (cclZ1 K n)) =
      -4 * ((n : RatFunc K) - 1) / (RatFunc.X + 1) := by
  let s : RatFunc K := RatFunc.X
  let m : RatFunc K := (n : RatFunc K) - 2
  let c2 : RatFunc K := ((n - 2).choose 2 : RatFunc K)
  let a0 : RatFunc K := -m - s⁻¹
  let a2 : RatFunc K := -(3 * c2 * (3 + (m - 2) * s) + a0 * (m + c2 * s)) * s⁻¹
  have hs : s ≠ 0 := RatFunc.X_ne_zero
  have hs1 : s + 1 ≠ 0 := ccl_X_add_one_ne_zero
  have hj0 : j.val ≠ 0 := by omega
  have hj1 : j.val ≠ 1 := by omega
  have h1j : cclZ1Idx hn ≠ j := fun e => hj1 (congrArg Fin.val e.symm)
  have h2c := cclTwo_mul_choose_two_m (K := K) hn
  dsimp only at h2c
  rw [dotProduct_sub, dotProduct_sub]
  have hv_g2 : dotProduct (cclV K n j) (cclG K n 2) =
      ((1 - s) / s) * (m + c2 * s) - 6 * c2 - s * (a2 + a0 * c2 + 3 * (m - 2) * c2) +
        6 * ((c2 - m + 1) * s + (m - 1)) +
        (a2 * s + a0 * ((c2 - m + 1) * s + (m - 1)) +
          3 * (m - 3) * (c2 - m + 1) * s + 9 * (c2 - m + 1)) := by
    rw [dotProduct_cclV_symm hn hj (fun p => cclG_transpose p),
      cclG_two_zero_zero hn, cclG_two_zero_one hn, cclG_two_one_one_m hn,
      cclG_two_zero_ge2_m hn hj, cclG_two_diag_ge2_m hn hj]
    dsimp only [s, m, c2, a0, a2]
    ring
  have hv_H2z : dotProduct (cclV K n j) ((cclH K n 2).mulVec (cclZ K n)) =
      ((1 - s) / s) * (s * c2) - 2 * c2 - s * (-s⁻¹ * c2) +
      2 * ((m - 1) + s * (3 * (c2 - m + 1))) +
      (-s⁻¹ * ((c2 - m + 1) * s + (m - 1)) + 6 * (c2 - m + 1) +
        s * (a2 + a0 * (c2 - m + 1) + 3 * (m - 3) * (c2 - m + 1))) := by
    rw [dotProduct_cclV_symm hn hj (cclH_mulVec_transpose cclZ_transpose),
      mulVec_cclZ_eq hn (cclZ0 hn, cclZ0 hn), mulVec_cclZ_eq hn (cclZ0 hn, cclZ1Idx hn),
      mulVec_cclZ_eq hn (cclZ1Idx hn, cclZ1Idx hn), mulVec_cclZ_eq hn (cclZ0 hn, j),
      mulVec_cclZ_eq hn (j, j)]
    simp only [cclH_zero_row, cclH_zero_col]
    rw [cclH_two_both hn one_ne_zero one_ne_zero, cclH_two_both_swap hn one_ne_zero one_ne_zero,
      cclH_symm (cclZ0 hn, cclZ0 hn) (cclZ1Idx hn, cclZ1Idx hn),
      cclH_two_both hn one_ne_zero one_ne_zero,
      cclH_two_both_swap hn hj0 one_ne_zero,
      cclH_two_0x hn hj0 one_ne_zero one_ne_zero h1j.symm,
      cclH_symm (cclZ0 hn, cclZ0 hn) (j, j), cclH_two_both hn hj0 hj0,
      cclH_symm (cclZ0 hn, cclZ1Idx hn) (j, j), cclH_two_0x hn one_ne_zero hj0 hj0 h1j,
      cclH_symm_x0, cclH_two_0x hn one_ne_zero hj0 hj0 h1j,
      cclH_two_diag_pair hn hj0 one_ne_zero h1j.symm]
    simp only [cclZ1Idx, hj1, show j ≠ (⟨1, by omega⟩ : Fin n) from h1j.symm,
      true_or, or_true, ↓reduceIte, mul_zero, add_zero, zero_add]
    dsimp only [s, m, c2, a0, a2] at hs ⊢; field_simp [hs]; ring
  have hv_H1z1 : dotProduct (cclV K n j) ((cclH K n 1).mulVec (cclZ1 K n)) =
      2 * (m / (s + 1)) * m +
        2 * (-1 / (s + 1)) * (-((m - 1) * s + 1)) +
        2 * (s / (s + 1)) * (-(s - 1) / s) +
        2 * (m - 1) * (s / (s + 1)) * (m - 2) := by
    let F := (cclH K n 1).mulVec (cclV K n j)
    have hF := fun r c => cclH_one_mulVec_cclV_apply (K := K) hn hj (r, c)
    rw [cclH_isSymm.dotProduct_mulVec_comm,
      dotProduct_cclZ1_symm hn (cclH_mulVec_transpose (cclV_transpose j)),
      ← Finset.add_sum_erase (cclT n) _ (cclFin_mem_cclT_of_ge hj)]
    have hT : ∑ i ∈ (cclT n).erase j,
        ((-1 / (s + 1)) * F (cclZ0 hn, i) + (s / (s + 1)) * F (cclZ1Idx hn, i)) =
        (m - 1) * ((s / (s + 1)) * (m - 2)) := by
      rw [Finset.sum_congr rfl fun i hi => show _ = (s / (s + 1)) * (m - 2) from by
        have ⟨hij, hiT⟩ := Finset.mem_erase.1 hi
        have hi2 := (Finset.mem_filter.1 hiT).2
        simp only [F, hF, cclZ0, cclZ1Idx, one_ne_zero, zero_ne_one, hij,
          show (⟨0, by omega⟩ : Fin n) ≠ j from fun e => hj0 (congrArg Fin.val e.symm),
          show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, hi2,
          and_false, false_and, or_self, and_self, true_or, ↓reduceIte, mul_zero, zero_add, m, s],
        sum_cclT_erase_const hn hj]; dsimp only [m]; ring
    rw [hT]
    simp only [hF, cclZ0, cclZ1Idx, one_ne_zero, zero_ne_one, hj0, hj1,
      and_false, false_and, or_self, and_self, true_or, ↓reduceIte, mul_zero, zero_add, m, s]
    ring
  rw [hv_g2, hv_H2z, hv_H1z1, show (n : RatFunc K) - 1 = m + 1 by dsimp only [m]; ring]
  dsimp only [s, m, c2, a0, a2] at hs hs1 ⊢
  field_simp [hs, hs1]
  linear_combination 4 * RatFunc.X * (RatFunc.X + 1) * h2c

end Cslib.Circuits.Arithmetic.CaiChenLi.Internal
