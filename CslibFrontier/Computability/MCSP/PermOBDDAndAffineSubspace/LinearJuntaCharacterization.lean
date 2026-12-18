/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.AffineCharacterization
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Bitmask
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductSpan
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.ZModSpace

/-!
# Walsh–Hadamard Duality and `𝔽₂` Pivot Rank Characterizations for Linear-Junta MCSP

Establishes the Fourier-analytic and linear-algebraic foundations for the `O((n + 1) * 2 ^ n)`
Word-RAM decider `linearJuntaFWHTCode` (`LinearJuntaDecider`):

1. Exact Fourier duality (`linearJuntaDim_eq_finrank_wht`): the translational invariance subspace
   `invarianceSubspace f` is the `𝔽₂`-orthogonal complement of the span of the Walsh support
   `{γ | wht f γ ≠ 0}`, so the linear-junta dimension equals
   `finrank Bool (span {γ | wht f γ ≠ 0})` [ODonnell2014].
2. Partial Walsh–Hadamard stages `whtStage f s u`, butterfly recurrences
   (`whtStage_succ_false`, `whtStage_succ_true`), and range bounds `|whtStage f s u| ≤ 2 ^ s`
   (`whtStage_bounds`), justifying unsigned offset arithmetic `+ 2 ^ n` without underflow.
3. `IsLowestBit` pivot structure and linear independence (`finrank_span_pivots`): distinct
   lowest-bit `𝔽₂` pivots have `finrank` equal to the number of nonzero pivot entries.

## Main definitions

* `Cslib.MCSP.PermOBDDAndAffineSubspace.wht`: unnormalized integer Walsh–Hadamard transform.
* `Cslib.MCSP.PermOBDDAndAffineSubspace.whtStage`: stage-`s` partial FWHT value.
* `Cslib.MCSP.PermOBDDAndAffineSubspace.IsLowestBit`: structured predicate asserting `p < 2 ^ n`
  has lowest set bit at index `j`.

## Implementation notes

This module is purely algebraic/Fourier-analytic and imports no Word-RAM machinery. Using the
unnormalized integer transform `wht f γ ∈ [-2^n, 2^n]` avoids rational denominators while matching
the offset-unsigned Word-RAM butterfly arithmetic `val = whtStage + 2 ^ n` directly.
-/

public section

namespace Cslib.MCSP.PermOBDDAndAffineSubspace

open Cslib.Circuits.Boolean Cslib.BitString

/-! ### Unnormalized Walsh–Hadamard transform and Fourier duality -/

section WalshHadamard

variable {n : ℕ}

/-- Unnormalized integer Walsh–Hadamard transform of `f : BooleanFunction n` at frequency `γ`. -/
@[expose] def wht (f : BooleanFunction n) (γ : BitString n) : ℤ :=
  ∑ a : BitString n,
    (f a).toNat * BitString.chi ℤ (Finset.univ.filter fun i : Fin n => γ i = true) a

private theorem dotProduct_eq_parityOn (δ γ : BitString n) :
    δ ⬝ᵥ γ = parityOn (Finset.univ.filter fun i : Fin n => γ i = true) δ := by
  rw [parityOn_eq_sum, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hγ : γ i
  · change δ i * (0 : Bool) = if false = true then δ i else 0
    simp
  · change δ i * (1 : Bool) = if true = true then δ i else 0
    simp

private theorem chi_real_eq_one_iff_dotProduct (δ γ : BitString n) :
    BitString.chi ℝ (Finset.univ.filter fun i : Fin n => γ i = true) δ = 1 ↔ δ ⬝ᵥ γ = 0 := by
  rw [BitString.chi_eq_neg_one_pow_parityOn, ← dotProduct_eq_parityOn]
  cases δ ⬝ᵥ γ
  · simp [Bool.zero_eq_false]
  · simp only [Bool.toNat_true, pow_one, Bool.zero_eq_false, reduceCtorEq, iff_false]
    norm_num

private theorem fourierCoeff_toNat_eq_wht (f : BooleanFunction n) (γ : BitString n) :
    BitString.fourierCoeff (fun a => ((f a).toNat : ℝ))
      (Finset.univ.filter fun i : Fin n => γ i = true) = (wht f γ : ℝ) / 2 ^ n := by
  rw [BitString.fourierCoeff_eq_sum, Fintype.card_fin]
  congr 1
  unfold wht
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Int.cast_mul, Int.cast_natCast]
  congr 1
  simp only [BitString.chi, Int.cast_prod, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Exact Fourier duality for translational periods: `invarianceSubspace f` is the `𝔽₂`-orthogonal
complement of the span of the Walsh support `{γ | wht f γ ≠ 0}`. -/
private theorem invarianceSubspace_eq_orthogonal_span_wht (f : BooleanFunction n) :
    invarianceSubspace f = BitString.orthogonal (Submodule.span Bool {γ | wht f γ ≠ 0}) := by
  ext δ
  rw [BitString.mem_orthogonal]
  let fR : BitString n → ℝ := fun a => ((f a).toNat : ℝ)
  -- Characterize translational invariance via Fourier shift coefficients.
  have h1 : δ ∈ invarianceSubspace f ↔ ∀ γ : BitString n, wht f γ ≠ 0 → γ ⬝ᵥ δ = 0 := by
    have hfun : (∀ a : BitString n, f (a + δ) = f a) ↔ (fun a => fR (a + δ)) = fR := by
      rw [funext_iff]
      refine forall_congr' fun a => ?_
      dsimp only [fR]
      cases f (a + δ) <;> cases f a <;> norm_num
    change (∀ a : BitString n, f (a + δ) = f a) ↔ _
    rw [hfun, ← BitString.fourierCoeff_injective.eq_iff, funext_iff]
    constructor
    · intro hS γ hne
      have hEq := hS (Finset.univ.filter fun i : Fin n => γ i = true)
      rw [BitString.fourierCoeff_comp_add fR δ, fourierCoeff_toNat_eq_wht] at hEq
      have hr : ((wht f γ : ℝ) / 2 ^ n) ≠ 0 := by
        apply div_ne_zero
        · exact_mod_cast hne
        · positivity
      have hchi : BitString.chi ℝ (Finset.univ.filter fun i : Fin n => γ i = true) δ = 1 :=
        mul_right_cancel₀ hr (by simpa only [one_mul] using hEq)
      rw [dotProduct_comm]
      exact (chi_real_eq_one_iff_dotProduct δ γ).mp hchi
    · intro hγ S
      let γ : BitString n := fun i => decide (i ∈ S)
      have hS : S = Finset.univ.filter fun i : Fin n => γ i = true :=
        Finset.ext fun i => by simp [γ]
      rw [hS, BitString.fourierCoeff_comp_add fR δ, fourierCoeff_toNat_eq_wht]
      by_cases h0 : wht f γ = 0
      · simp [h0]
      · have hdot : δ ⬝ᵥ γ = 0 := dotProduct_comm γ δ ▸ hγ γ h0
        rw [(chi_real_eq_one_iff_dotProduct δ γ).mpr hdot, one_mul]
  rw [h1]
  constructor
  · exact fun hall x hx => ForMathlib.dotProduct_eq_zero_of_mem_span_left hall hx
  · intro hall γ hγ
    exact hall γ (Submodule.subset_span hγ)

theorem linearJuntaDim_eq_finrank_wht (f : BooleanFunction n) :
    n - Module.finrank Bool (invarianceSubspace f) =
      Module.finrank Bool (Submodule.span Bool {γ | wht f γ ≠ 0}) := by
  let U : Submodule Bool (BitString n) := Submodule.span Bool {γ : BitString n | wht f γ ≠ 0}
  rw [invarianceSubspace_eq_orthogonal_span_wht]
  have h := BitString.finrank_orthogonal_add_finrank_bool U
  change Module.finrank Bool (BitString.orthogonal U) + Module.finrank Bool U =
    Fintype.card (Fin n) at h
  rw [Fintype.card_fin] at h
  change n - Module.finrank Bool (BitString.orthogonal U) = Module.finrank Bool U
  omega

/-! ### Stage-by-stage FWHT butterfly recurrences and range bounds -/

/-- Stage-`s` partial Walsh–Hadamard transform value at index `u`. -/
@[expose] def whtStage (f : BooleanFunction n) (s u : ℕ) : ℤ :=
  ∑ a : BitString n,
    if ∀ i : Fin n, s ≤ i.val → a i = u.testBit i.val then
      (f a).toNat *
        BitString.chi ℤ (Finset.univ.filter fun i : Fin n => i.val < s ∧ u.testBit i.val = true) a
    else 0

theorem whtStage_zero (f : BooleanFunction n) (u : ℕ) :
    whtStage f 0 u = (f (decodeBit n u)).toNat := by
  unfold whtStage
  have hfilt : (Finset.univ.filter fun i : Fin n => i.val < 0 ∧ u.testBit i.val = true) = ∅ :=
    Finset.ext fun i => by simp
  simp only [hfilt, BitString.chi_empty, mul_one, Nat.zero_le, forall_true_left]
  have hcond : ∀ a : BitString n, (∀ i : Fin n, a i = u.testBit i.val) ↔ a = decodeBit n u :=
    fun a => ⟨fun h => funext h, fun h i => congrFun h i⟩
  simp_rw [hcond]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem whtStage_arity (f : BooleanFunction n) (u : ℕ) :
    whtStage f n u = wht f (decodeBit n u) := by
  unfold whtStage wht decodeBit
  refine Finset.sum_congr rfl fun a _ => ?_
  have htr : ∀ i : Fin n, n ≤ i.val → a i = u.testBit i.val :=
    fun i hi => absurd hi (not_le.mpr i.isLt)
  have hfilt : (Finset.univ.filter fun i : Fin n => i.val < n ∧ u.testBit i.val = true) =
      (Finset.univ.filter fun i : Fin n => u.testBit i.val = true) :=
    Finset.ext fun i => by simp
  rw [hfilt, ite_eq_left_of_eq_true _ _ (eq_true htr)]

private theorem whtStage_succ_aux {s p : ℕ} (hs : s < n) (hp : p.testBit s = false)
    (a : BitString n) :
    (Finset.univ.filter fun i : Fin n => i.val < s ∧ (p + 2 ^ s).testBit i.val = true) =
      (Finset.univ.filter fun i : Fin n => i.val < s ∧ p.testBit i.val = true) ∧
    ((∀ i : Fin n, s + 1 ≤ i.val → a i = (p + 2 ^ s).testBit i.val) ↔
      (∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val)) ∧
    ((∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val) →
      ((∀ i : Fin n, s ≤ i.val → a i = p.testBit i.val) ↔ a ⟨s, hs⟩ = false) ∧
      ((∀ i : Fin n, s ≤ i.val → a i = (p + 2 ^ s).testBit i.val) ↔ a ⟨s, hs⟩ = true)) ∧
    (¬(∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val) →
      ¬(∀ i : Fin n, s ≤ i.val → a i = p.testBit i.val) ∧
      ¬(∀ i : Fin n, s ≤ i.val → a i = (p + 2 ^ s).testBit i.val)) := by
  let fs : Fin n := ⟨s, hs⟩
  have hfilt : (Finset.univ.filter fun i : Fin n => i.val < s ∧ (p + 2 ^ s).testBit i.val = true) =
      (Finset.univ.filter fun i : Fin n => i.val < s ∧ p.testBit i.val = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_add_two_pow_of_false hp]
    refine ⟨fun ⟨hlt, hb⟩ => ?_, fun ⟨hlt, hb⟩ => ?_⟩
    · simp only [show i.val ≠ s by omega, ↓reduceIte] at hb
      exact ⟨hlt, hb⟩
    · simp only [show i.val ≠ s by omega, ↓reduceIte]
      exact ⟨hlt, hb⟩
  have hhi_iff : (∀ i : Fin n, s + 1 ≤ i.val → a i = (p + 2 ^ s).testBit i.val) ↔
      (∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val) :=
    forall_congr' fun i => imp_congr_right fun hi => by
      rw [testBit_add_two_pow_of_false hp, ite_eq_right (by omega)]
  refine ⟨hfilt, hhi_iff, fun hhi => ⟨?_, ?_⟩,
    fun hnhi => ⟨fun h => hnhi fun i hi => h i (by omega),
    fun h => hnhi (hhi_iff.mp fun i hi => h i (by omega))⟩⟩
  · refine ⟨fun h => by simpa only [fs, hp] using h fs le_rfl, fun h i hi => ?_⟩
    by_cases his : i.val = s
    · have hifs : i = fs := Fin.ext his
      rw [hifs, h]
      exact hp.symm
    · exact hhi i (by omega)
  · refine ⟨fun h => ?_, fun h i hi => ?_⟩
    · have h' := h fs le_rfl
      rw [testBit_add_two_pow_of_false hp] at h'
      simpa only [fs, ↓reduceIte] using h'
    · rw [testBit_add_two_pow_of_false hp]
      by_cases his : i.val = s
      · have hifs : i = fs := Fin.ext his
        rw [hifs, h]
        simp [fs]
      · simp only [his, ↓reduceIte]
        exact hhi i (by omega)

theorem whtStage_succ_false (f : BooleanFunction n) {s p : ℕ}
    (hs : s < n) (hp : p.testBit s = false) :
    whtStage f (s + 1) p = whtStage f s p + whtStage f s (p + 2 ^ s) := by
  unfold whtStage
  have hfilt_p : (Finset.univ.filter fun i : Fin n => i.val < s + 1 ∧ p.testBit i.val = true) =
      (Finset.univ.filter fun i : Fin n => i.val < s ∧ p.testBit i.val = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hlt, hbit⟩ => ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
      fun heq => Bool.noConfusion ((heq ▸ hp).symm.trans hbit), hbit⟩,
      fun ⟨hlt, hbit⟩ => ⟨by omega, hbit⟩⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨hfilt_q, _, hpos, hneg⟩ := whtStage_succ_aux hs hp a
  rw [hfilt_p, hfilt_q]
  by_cases hhi : ∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val
  · obtain ⟨hcp, hcq⟩ := hpos hhi
    rw [ite_eq_left_of_eq_true _ _ (eq_true hhi)]
    simp only [hcp, hcq]
    cases a ⟨s, hs⟩ <;> simp
  · obtain ⟨hnp, hnq⟩ := hneg hhi
    rw [ite_eq_right_of_eq_false _ _ (eq_false hhi), ite_eq_right_of_eq_false _ _ (eq_false hnp),
      ite_eq_right_of_eq_false _ _ (eq_false hnq), add_zero]

theorem whtStage_succ_true (f : BooleanFunction n) {s p : ℕ}
    (hs : s < n) (hp : p.testBit s = false) :
    whtStage f (s + 1) (p + 2 ^ s) = whtStage f s p - whtStage f s (p + 2 ^ s) := by
  unfold whtStage
  let fs : Fin n := ⟨s, hs⟩
  let Ss := Finset.univ.filter fun i : Fin n => i.val < s ∧ p.testBit i.val = true
  have hfs_not : fs ∉ Ss := by simp [Ss, fs]
  have hfilt_q1 : (Finset.univ.filter fun i : Fin n =>
      i.val < s + 1 ∧ (p + 2 ^ s).testBit i.val = true) = insert fs Ss := by
    ext i
    by_cases his : i.val = s
    · have hifs : i = fs := Fin.ext his
      subst hifs
      simp [Ss, fs, testBit_add_two_pow_of_false hp]
    · have hne : i ≠ fs := fun h => his (congrArg Fin.val h)
      have hbit : (p + 2 ^ s).testBit i.val = p.testBit i.val := by
        rw [testBit_add_two_pow_of_false hp, ite_eq_right his]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Ss, hne,
        false_or, hbit]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨hfilt_q0, hhi_iff, hpos, hneg⟩ := whtStage_succ_aux hs hp a
  rw [hfilt_q1, hfilt_q0]
  have hchi_ins :
      BitString.chi ℤ (insert fs Ss) a = (-1) ^ (a fs).toNat * BitString.chi ℤ Ss a := by
    simp only [BitString.chi, Finset.prod_insert hfs_not]
  by_cases hhi : ∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val
  · obtain ⟨hcp, hcq⟩ := hpos hhi
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hhi_iff.mpr hhi))]
    simp only [hcp, hcq, hchi_ins, Ss]
    cases a fs <;> simp
  · obtain ⟨hnp, hnq⟩ := hneg hhi
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hhi (hhi_iff.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false hnp),
      ite_eq_right_of_eq_false _ _ (eq_false hnq), sub_zero]

theorem whtStage_bounds (f : BooleanFunction n) {s u : ℕ} (hs : s ≤ n) :
    -(2 ^ s : ℤ) ≤ whtStage f s u ∧ whtStage f s u ≤ (2 ^ s : ℤ) := by
  induction s generalizing u with
  | zero =>
    rw [whtStage_zero]
    cases f (decodeBit n u) <;> norm_num
  | succ s ih =>
    have hs_lt : s < n := by omega
    by_cases hbit : u.testBit s = false
    · rw [whtStage_succ_false f hs_lt hbit]
      have h1 := ih (u := u) (by omega)
      have h2 := ih (u := u + 2 ^ s) (by omega)
      rw [pow_succ]
      omega
    · have hbit_t : u.testBit s = true := by cases h : u.testBit s <;> simp_all
      have hlt : 2 ^ s ≤ u := by
        by_contra hgt
        have := Nat.testBit_lt_two_pow (show u < 2 ^ s by omega)
        rw [hbit_t] at this
        exact Bool.noConfusion this
      let p := u - 2 ^ s
      have hp_false : p.testBit s = false := by
        have hdiv : u / 2 ^ s % 2 = 1 := by
          have := Nat.testBit_eq_decide_div_mod_eq (x := u) (i := s)
          rw [hbit_t] at this
          simpa using this
        have hp_div : p / 2 ^ s = u / 2 ^ s - 1 := by
          have hadd : u = p + 2 ^ s := by omega
          have h1 := Nat.add_div_right p (Nat.two_pow_pos s)
          rw [hadd, h1, Nat.add_sub_cancel]
        rw [Nat.testBit_eq_decide_div_mod_eq, hp_div]
        set q := u / 2 ^ s
        change q % 2 = 1 at hdiv
        have : (q - 1) % 2 = 0 := by omega
        simp [this]
      have hu_eq : p + 2 ^ s = u := by omega
      rw [← hu_eq, whtStage_succ_true f hs_lt hp_false]
      have h1 := ih (u := p) (by omega)
      have h2 := ih (u := p + 2 ^ s) (by omega)
      rw [pow_succ]
      omega

end WalshHadamard

/-! ### Lowest-bit `𝔽₂` pivots and rank identity -/

/-- `p` has lowest set bit at position `j` inside `n`-bit vectors. -/
structure IsLowestBit (n p j : ℕ) : Prop where
  /-- `p` fits in `n` bits. -/
  lt : p < 2 ^ n
  /-- Bit `j` of `p` is `true`. -/
  bit_true : p.testBit j = true
  /-- Every bit strictly below `j` is `false`. -/
  below_false : ∀ k < j, p.testBit k = false

/-- Distinct lowest-bit pivots are linearly independent over `𝔽₂`, so their span has dimension
equal to the number of nonzero pivots. -/
theorem finrank_span_pivots {n : ℕ} (piv : ℕ → ℕ)
    (hpiv : ∀ j < n, piv j ≠ 0 → IsLowestBit n (piv j) j) :
    Module.finrank Bool
      (Submodule.span Bool {v : BitString n | ∃ j < n, piv j ≠ 0 ∧ v = decodeBit n (piv j)}) =
      ((Finset.range n).filter fun j => piv j ≠ 0).card := by
  classical
  let J : Finset (Fin n) := Finset.univ.filter fun j => piv j.val ≠ 0
  have hcard_J : J.card = ((Finset.range n).filter fun j => piv j ≠ 0).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩
    · exact fun _ _ _ _ h => Fin.ext h
    · intro j hj
      obtain ⟨hjr, hne⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j, Finset.mem_range.mp hjr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
  let g : J → (Fin n → ZMod 2) := fun j =>
    BitString.toZModSpace (Fin n) (decodeBit n (piv j.val.val))
  -- Prove linear independence over `ZMod 2` by examining the minimum nonzero index `j0`.
  have hli : LinearIndependent (ZMod 2) g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    by_contra hcj
    let S : Finset J := Finset.univ.filter fun k => c k ≠ 0
    have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩⟩
    let j0 : J := S.min' hSne
    have hj0_mem : j0 ∈ S := Finset.min'_mem S hSne
    have hcj0 : c j0 ≠ 0 := (Finset.mem_filter.mp hj0_mem).2
    have hsum0 : (∑ k : J, c k • g k) j0.val = 0 := congrFun hc j0.val
    rw [Finset.sum_apply] at hsum0
    have hterm : ∀ k : J, k ≠ j0 → (c k • g k) j0.val = 0 := by
      intro k hk
      by_cases hck : c k = 0
      · simp [hck]
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
        have hle : j0 ≤ k := Finset.min'_le S k hkS
        have hlt : j0.val.val < k.val.val := by
          have hne : j0.val ≠ k.val := fun h => hk (Subtype.ext h.symm)
          exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
        have hkpiv : piv k.val.val ≠ 0 := (Finset.mem_filter.mp k.property).2
        have hlow := (hpiv k.val.val k.val.isLt hkpiv).below_false j0.val.val hlt
        simp only [Pi.smul_apply, smul_eq_mul, g, BitString.toZModSpace_apply, decodeBit, hlow]
        change c k * BitString.bitEquiv.symm 0 = 0
        rw [map_zero, mul_zero]
    rw [Finset.sum_eq_single j0 (fun k _ hk => hterm k hk) (fun h => absurd (Finset.mem_univ j0) h)]
      at hsum0
    have hj0piv : piv j0.val.val ≠ 0 := (Finset.mem_filter.mp j0.property).2
    have hbit1 := (hpiv j0.val.val j0.val.isLt hj0piv).bit_true
    simp only [Pi.smul_apply, smul_eq_mul, g, BitString.toZModSpace_apply, decodeBit, hbit1]
      at hsum0
    change c j0 * BitString.bitEquiv.symm 1 = 0 at hsum0
    rw [map_one, mul_one] at hsum0
    exact hcj0 hsum0
  -- Transport the `ZMod 2` rank back to `Submodule Bool (BitString n)`.
  have hspan_eq : BitString.submoduleZModIso (Fin n)
      (Submodule.span Bool {v : BitString n | ∃ j < n, piv j ≠ 0 ∧ v = decodeBit n (piv j)}) =
      Submodule.span (ZMod 2) (Set.range g) := by
    rw [BitString.submoduleZModIso_span]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, g]
    constructor
    · rintro ⟨_, ⟨j, hjn, hne, rfl⟩, rfl⟩
      exact ⟨⟨⟨j, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩, rfl⟩
    · rintro ⟨⟨⟨j, hjn⟩, hjmem⟩, rfl⟩
      exact ⟨decodeBit n (piv j), ⟨j, hjn, (Finset.mem_filter.mp hjmem).2, rfl⟩, rfl⟩
  rw [← BitString.finrank_submoduleZModIso, hspan_eq, finrank_span_eq_card hli,
    Fintype.card_coe, hcard_J]

end Cslib.MCSP.PermOBDDAndAffineSubspace
