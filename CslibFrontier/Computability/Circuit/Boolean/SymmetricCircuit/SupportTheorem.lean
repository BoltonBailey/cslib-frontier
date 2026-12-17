/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.Basic
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.GroupTheory.Perm.BlocksWreath
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Group-index `Alt`-support theorem for symmetric groups

This module proves a Dixon–Mortimer-type ([DixonMortimer1996]) small-index
`Alt`-support theorem for subgroups of `Equiv.Perm (Fin n)` with explicit threshold `13 * r ≤ n`
and `H.index < Nat.choose n r` (following [AndersonDawar2017]). Unlike asymptotic
`Sym`-support formulations, we work directly with `Alt`-supports (`altFixingSubgroup S ≤ H`) and the
explicit finite binomial threshold `H.index < Nat.choose n r`.

The proof is completely elementary and self-contained on top of Mathlib's Jordan theorem
(`Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem`) and simplicity of the
alternating group (`alternatingGroup.normal_subgroup_eq_bot_or_eq_top`):

1. **Bochert's bound** ([DixonMortimer1996], private): if `G ≤ Equiv.Perm Ω` acts
   preprimitively on a finite type `Ω` and does not contain `alternatingGroup Ω`, then
   `((Fintype.card Ω + 1) / 2)! ≤ G.index`.
2. **Imprimitive index bound** (private): if `Q ≤ Equiv.Perm Ω` is transitive and imprimitive
   with block size `a ≥ 2` and `b ≥ 2` blocks (`a * b = |Ω|`), then
   `Cslib.GroupTheory.Perm.card_le_wreath_of_nonempty` gives `Nat.card Q ≤ a! ^ b * b!`,
   whence `3 ^ ((|Ω| - 1) / 2) ≤ Q.index`.
3. **Intransitive reduction & simplicity (`exists_altSupport_of_index_lt_choose`)**: if
   `13 * r ≤ n` and `H : Subgroup (Equiv.Perm (Fin n))` has `H.index < Nat.choose n r`, then the
   union `Δ` of all `H`-orbits of size `< r` satisfies `Δ.card < r`, `H` acts transitively on
   `Ω' = Fin n \ Δ` with projected group `Q` containing `alternatingGroup Ω'`, and simplicity of
   `alternatingGroup Ω'` forces `altFixingSubgroup Δ ≤ H`.

## Main results

* `Cslib.Circuits.Boolean.SymmetricCircuit.exists_altSupport_of_index_lt_choose`: Dixon–Mortimer-
  type ([DixonMortimer1996]) `Alt`-support theorem (`H.index < Nat.choose n r`
  implies an `Alt`-support of size `< r`; following [AndersonDawar2017]).
-/

public section

open Equiv Equiv.Perm MulAction Subgroup
open scoped Pointwise

namespace Cslib.Circuits.Boolean.SymmetricCircuit

/-! ### Elementary factorial and binomial inequalities -/

section Combinatorics

/-- Product factorization `(a * b)! = a! ^ b * b! * ∏ j < b, C((j + 1) * a - 1, a - 1)`. -/
private theorem factorial_mul_eq_wreath_mul_prod {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (a * b).factorial =
      a.factorial ^ b * b.factorial *
        ∏ j ∈ Finset.range b, Nat.choose ((j + 1) * a - 1) (a - 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    have hstep :
        (a * (b + 1)).factorial =
          a.factorial * (b + 1) * Nat.choose ((b + 1) * a - 1) (a - 1) * (a * b).factorial := by
      have hsub : (b + 1) * a - 1 - (a - 1) = a * b := by
        have : (b + 1) * a = a * b + a := by ring
        omega
      have hch := Nat.choose_mul_factorial_mul_factorial (n := (b + 1) * a - 1) (k := a - 1)
        (by
          have : a ≤ (b + 1) * a := Nat.le_mul_of_pos_left a (Nat.succ_pos b)
          omega)
      rw [hsub] at hch
      have hpos : 1 ≤ (b + 1) * a := by
        have := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le b)) ha
        omega
      have hfac1 : ((b + 1) * a).factorial = ((b + 1) * a) * ((b + 1) * a - 1).factorial := by
        conv_lhs => rw [show (b + 1) * a = ((b + 1) * a - 1) + 1 by omega]
        rw [Nat.factorial_succ]
        congr 1; omega
      have hfacA : a.factorial = a * (a - 1).factorial := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega]
        rw [Nat.factorial_succ]
        congr 1; omega
      calc
        (a * (b + 1)).factorial = ((b + 1) * a).factorial := by rw [Nat.mul_comm]
        _ = ((b + 1) * a) * ((b + 1) * a - 1).factorial := hfac1
        _ = ((b + 1) * a) *
              (Nat.choose ((b + 1) * a - 1) (a - 1) * (a - 1).factorial * (a * b).factorial) := by
          rw [← hch]
        _ = (a * (a - 1).factorial) * (b + 1) *
              Nat.choose ((b + 1) * a - 1) (a - 1) * (a * b).factorial := by ring
        _ = a.factorial * (b + 1) *
              Nat.choose ((b + 1) * a - 1) (a - 1) * (a * b).factorial := by rw [← hfacA]
    rw [hstep, ih]
    ring

/-- Central odd binomial lower bound: `3 ^ (a - 1) ≤ C(2a - 1, a - 1)` for all `a ≥ 1`. -/
private theorem three_pow_le_choose_two_mul_sub_one : ∀ a : ℕ, 1 ≤ a →
    3 ^ (a - 1) ≤ Nat.choose (2 * a - 1) (a - 1)
  | 0, ha => absurd ha (by omega)
  | 1, _ => by simp
  | a + 2, _ => by
    have ih := three_pow_le_choose_two_mul_sub_one (a + 1) (by omega)
    set k := a + 1
    have hrec : (k + 1) * Nat.choose (2 * k + 1) k =
        2 * (2 * k + 1) * Nat.choose (2 * k - 1) (k - 1) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * k + 1) (k := k) (by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * k - 1) (k := k - 1) (by omega)
      have hsub1 : 2 * k + 1 - k = k + 1 := by omega
      have hsub2 : 2 * k - 1 - (k - 1) = k := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hfac2k1 : (2 * k + 1).factorial = (2 * k + 1) * (2 * k) * (2 * k - 1).factorial := by
        rw [Nat.factorial_succ]
        have h2k : (2 * k).factorial = (2 * k) * (2 * k - 1).factorial := by
          conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega]
          rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega)]
        rw [h2k]; ring
      have hfack : k.factorial = k * (k - 1).factorial := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega)]
      have hpos : 0 < k.factorial * k.factorial :=
        Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc
        (k + 1) * Nat.choose (2 * k + 1) k * (k.factorial * k.factorial)
            = Nat.choose (2 * k + 1) k * k.factorial * ((k + 1) * k.factorial) := by ring
        _ = Nat.choose (2 * k + 1) k * k.factorial * (k + 1).factorial := by
            rw [← Nat.factorial_succ k]
        _ = (2 * k + 1).factorial := h1
        _ = (2 * k + 1) * (2 * k) * (2 * k - 1).factorial := hfac2k1
        _ = (2 * k + 1) * (2 * k) *
              (Nat.choose (2 * k - 1) (k - 1) * (k - 1).factorial * k.factorial) := by rw [← h2]
        _ = 2 * (2 * k + 1) * Nat.choose (2 * k - 1) (k - 1) *
              ((k * (k - 1).factorial) * k.factorial) := by ring
        _ = 2 * (2 * k + 1) * Nat.choose (2 * k - 1) (k - 1) *
              (k.factorial * k.factorial) := by rw [← hfack]
    have hge : 3 * (k + 1) ≤ 2 * (2 * k + 1) := by omega
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ']
    have hmul : (k + 1) * (3 ^ k) ≤ (k + 1) * Nat.choose (2 * k + 1) k := by
      calc
        (k + 1) * 3 ^ k = (k + 1) * (3 * 3 ^ (k - 1)) := by rw [hpow]
        _ = (3 * (k + 1)) * 3 ^ (k - 1) := by ring
        _ ≤ (2 * (2 * k + 1)) * Nat.choose (2 * k - 1) (k - 1) := Nat.mul_le_mul hge ih
        _ = (k + 1) * Nat.choose (2 * k + 1) k := hrec.symm
    have hgoal := Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
    simpa [k, show 2 * (a + 2) - 1 = 2 * (a + 1) + 1 by omega] using hgoal

/-- Wreath-product index bound: for `a, b ≥ 2`,
`3 ^ ((a * b - 1) / 2) * (a! ^ b * b!) ≤ (a * b)!`. -/
private theorem three_pow_half_mul_wreath_le_factorial {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    3 ^ ((a * b - 1) / 2) * (a.factorial ^ b * b.factorial) ≤ (a * b).factorial := by
  rw [factorial_mul_eq_wreath_mul_prod (by omega : 1 ≤ a) b,
    mul_comm (a.factorial ^ b * b.factorial)]
  refine Nat.mul_le_mul_right _ ?_
  have hprod : 3 ^ ((a - 1) * (b - 1)) ≤
      ∏ j ∈ Finset.range b, Nat.choose ((j + 1) * a - 1) (a - 1) := by
    have hsub : Finset.Ico 1 b ⊆ Finset.range b := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact Finset.mem_range.mpr hj.2
    have h1 : ∏ j ∈ Finset.Ico 1 b, Nat.choose ((j + 1) * a - 1) (a - 1) ≤
        ∏ j ∈ Finset.range b, Nat.choose ((j + 1) * a - 1) (a - 1) := by
      refine Finset.prod_le_prod_of_subset_of_one_le hsub fun j hj _ => ?_
      exact Nat.choose_pos (by
        have : a ≤ (j + 1) * a := Nat.le_mul_of_pos_left a (Nat.succ_pos j)
        omega)
    have h2 : ∏ _j ∈ Finset.Ico 1 b, 3 ^ (a - 1) ≤
        ∏ j ∈ Finset.Ico 1 b, Nat.choose ((j + 1) * a - 1) (a - 1) := by
      refine Finset.prod_le_prod fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      refine (three_pow_le_choose_two_mul_sub_one a (by omega)).trans ?_
      refine Nat.choose_le_choose (a - 1) ?_
      have : 2 * a ≤ (j + 1) * a := Nat.mul_le_mul_right a (by omega)
      omega
    rw [Finset.prod_const, Nat.card_Ico, ← pow_mul] at h2
    exact h2.trans h1
  have hexp : (a * b - 1) / 2 ≤ (a - 1) * (b - 1) := by
    have hmul : a * b ≤ 2 * ((a - 1) * (b - 1)) + 2 := by
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
      nlinarith
    omega
  exact (Nat.pow_le_pow_right (by omega : 1 ≤ 3) hexp).trans hprod

/-- For all `m ≥ 5`, `2 ^ ((m - 1) / 2) ≤ ((m + 1) / 2)!`. -/
private theorem two_pow_half_le_factorial_half {m : ℕ} (hm : 5 ≤ m) :
    2 ^ ((m - 1) / 2) ≤ ((m + 1) / 2).factorial := by
  have haux : ∀ t : ℕ, 3 ≤ t → 2 ^ (t - 1) ≤ t.factorial := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le (show 3 ≤ t + 1 from ht) with h3 | hgt
      · have ht2 : t = 2 := by omega
        subst ht2; decide
      · have ht3 : 3 ≤ t := by omega
        have hih := ih ht3
        rw [Nat.add_sub_cancel, Nat.factorial_succ]
        calc
          2 ^ t = 2 * 2 ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega]
            rw [pow_succ']
          _ ≤ (t + 1) * t.factorial := Nat.mul_le_mul (by omega) hih
  have hdiv : (m - 1) / 2 = (m + 1) / 2 - 1 := by omega
  rw [hdiv]
  exact haux ((m + 1) / 2) (by omega)

/-- Elementary binomial upper bound: if `13 ≤ n` and `13 * r ≤ n`, then
`Nat.choose n r ≤ 2 ^ ((n - r) / 2)`. -/
private theorem choose_le_two_pow_half {n r : ℕ} (hn : 13 ≤ n) (hr : 13 * r ≤ n) :
    Nat.choose n r ≤ 2 ^ ((n - r) / 2) := by
  have hrn : r ≤ n := by omega
  have hbin : Nat.choose n r * 7 ^ (n - r) ≤ 8 ^ n := by
    have hsum : 8 ^ n = ∑ m ∈ Finset.range (n + 1), 1 ^ m * 7 ^ (n - m) * Nat.choose n m := by
      simpa using add_pow (1 : ℕ) 7 n
    have hterm : Nat.choose n r * 7 ^ (n - r) = 1 ^ r * 7 ^ (n - r) * Nat.choose n r := by
      simp [mul_comm]
    rw [hterm, hsum]
    exact Finset.single_le_sum (f := fun m => 1 ^ m * 7 ^ (n - m) * Nat.choose n m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hsq : Nat.choose n r ^ 2 * 49 ^ (n - r) ≤ 64 ^ n := by
    have := Nat.pow_le_pow_left hbin 2
    rw [mul_pow, ← pow_mul, ← pow_mul] at this
    simpa [show (7 : ℕ) ^ ((n - r) * 2) = 49 ^ (n - r) by
        rw [mul_comm, pow_mul]; norm_num,
      show (8 : ℕ) ^ (n * 2) = 64 ^ n by
        rw [mul_comm, pow_mul]; norm_num] using this
  have h98 : 2 * 64 ^ n ≤ 98 ^ (n - r) := by
    have hconst : 2 * 64 ^ 13 ≤ 98 ^ 12 := by decide
    have hpow13 : (2 * 64 ^ n) ^ 13 ≤ (98 ^ (n - r)) ^ 13 := by
      calc
        (2 * 64 ^ n) ^ 13 = 2 ^ 13 * (64 ^ n) ^ 13 := by rw [mul_pow]
        _ ≤ 2 ^ n * (64 ^ n) ^ 13 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hn)
        _ = 2 ^ n * (64 ^ 13) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm n 13]
        _ = (2 * 64 ^ 13) ^ n := by rw [mul_pow]
        _ ≤ (98 ^ 12) ^ n := Nat.pow_le_pow_left hconst n
        _ = 98 ^ (12 * n) := by rw [← pow_mul]
        _ ≤ 98 ^ ((n - r) * 13) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = (98 ^ (n - r)) ^ 13 := by rw [pow_mul]
    by_contra hlt
    push Not at hlt
    exact absurd hpow13 (not_le.mpr (Nat.pow_lt_pow_left hlt (by omega)))
  have hmul98 : Nat.choose n r ^ 2 * (2 * 64 ^ n) ≤ 64 ^ n * 2 ^ (n - r) := by
    calc
      Nat.choose n r ^ 2 * (2 * 64 ^ n)
          ≤ Nat.choose n r ^ 2 * 98 ^ (n - r) := Nat.mul_le_mul_left _ h98
      _ = Nat.choose n r ^ 2 * (49 ^ (n - r) * 2 ^ (n - r)) := by
          rw [show (98 : ℕ) = 49 * 2 by rfl, mul_pow]
      _ = (Nat.choose n r ^ 2 * 49 ^ (n - r)) * 2 ^ (n - r) := by ring
      _ ≤ 64 ^ n * 2 ^ (n - r) := Nat.mul_le_mul_right _ hsq
  have h2sq : 2 * Nat.choose n r ^ 2 ≤ 2 ^ (n - r) := by
    have hpos : 0 < 64 ^ n := Nat.pow_pos (by omega)
    have hmul' : 64 ^ n * (2 * Nat.choose n r ^ 2) ≤ 64 ^ n * 2 ^ (n - r) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hmul' hpos
  have hdiv : 2 ^ (n - r) ≤ 2 * (2 ^ ((n - r) / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hsqle : Nat.choose n r ^ 2 ≤ (2 ^ ((n - r) / 2)) ^ 2 := by omega
  by_contra hlt
  push Not at hlt
  exact absurd hsqle (not_le.mpr (Nat.pow_lt_pow_left hlt (by omega)))

/-- Monotonicity of binomial coefficients in the middle range: if `r ≤ k` and `k ≤ n - r`, then
`Nat.choose n r ≤ Nat.choose n k`. -/
private theorem choose_le_choose_of_mem_Icc {n r k : ℕ} (hrk : r ≤ k) (hkn : k ≤ n - r) :
    Nat.choose n r ≤ Nat.choose n k := by
  by_cases hmid : k ≤ n / 2
  · exact Cslib.choose_le_choose_of_le_of_le_half hrk hmid
  · have hsym : Nat.choose n k = Nat.choose n (n - k) := (Nat.choose_symm (by omega)).symm
    rw [hsym]
    exact Cslib.choose_le_choose_of_le_of_le_half (by omega) (by omega)

end Combinatorics

/-! ### Bochert's theorem for primitive permutation groups -/

section Bochert

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- If two permutations `g, h` have supports intersecting in the single point `{x}`, then their
commutator `g * h * g⁻¹ * h⁻¹` is the 3-cycle `swap x (h x) * swap x (g x)`. -/
private theorem commutator_eq_threeCycle_of_support_inter_eq_singleton
    {g h : Equiv.Perm Ω} {x : Ω} (hinter : g.supportFinset ∩ h.supportFinset = {x}) :
    g * h * g⁻¹ * h⁻¹ = Equiv.swap x (h x) * Equiv.swap x (g x) ∧
      (g * h * g⁻¹ * h⁻¹).IsThreeCycle := by
  have hx_mem : x ∈ g.supportFinset ∩ h.supportFinset := hinter ▸ Finset.mem_singleton_self x
  rw [Finset.mem_inter, mem_supportFinset_iff, mem_supportFinset_iff] at hx_mem
  have hgx_ne : g x ≠ x := hx_mem.1
  have hhx_ne : h x ≠ x := hx_mem.2
  have hgx_supp : g x ∈ g.supportFinset :=
    mem_supportFinset_iff.mpr fun heq => hgx_ne (g.injective heq)
  have hhx_supp : h x ∈ h.supportFinset :=
    mem_supportFinset_iff.mpr fun heq => hhx_ne (h.injective heq)
  have hgh_ne : g x ≠ h x := fun heq =>
    hgx_ne (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hgx_supp, heq ▸ hhx_supp⟩))
  have not_g {y : Ω} (hyh : y ∈ h.supportFinset) (hyx : y ≠ x) : y ∉ g.supportFinset := fun hyg =>
    hyx (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hyg, hyh⟩))
  have not_h {y : Ω} (hyg : y ∈ g.supportFinset) (hyx : y ≠ x) : y ∉ h.supportFinset := fun hyh =>
    hyx (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hyg, hyh⟩))
  have hfix {p : Equiv.Perm Ω} {y : Ω} (hy : y ∉ p.supportFinset) : p y = y :=
    notMem_supportFinset_iff.mp hy
  have hfix_inv {p : Equiv.Perm Ω} {y : Ω} (hy : y ∉ p.supportFinset) : p⁻¹ y = y :=
    notMem_supportFinset_iff.mp ((supportFinset_inv p).symm ▸ hy)
  have inv_supp {p : Equiv.Perm Ω} {y : Ω} (hy : y ∈ p.supportFinset) : p⁻¹ y ∈ p.supportFinset :=
    mem_supportFinset_iff.mpr fun heq =>
      (mem_supportFinset_iff.mp hy) (by simpa [Equiv.Perm.inv_def] using congrArg p heq)
  have inv_ne {p : Equiv.Perm Ω} {y : Ω} (hy : y ≠ p x) : p⁻¹ y ≠ x := fun heq =>
    hy (by simpa [Equiv.Perm.inv_def] using congrArg p heq)
  have hcomm : g * h * g⁻¹ * h⁻¹ = Equiv.swap x (h x) * Equiv.swap x (g x) := by
    ext y
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hyx : y = x
    · rw [hyx, hfix_inv (not_g (inv_supp (mem_supportFinset_iff.mpr hhx_ne)) (inv_ne hhx_ne.symm)),
        Equiv.Perm.inv_def, h.apply_symm_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hgx_ne hgh_ne]
    · by_cases hygx : y = g x
      · rw [hygx, hfix_inv (not_h hgx_supp hgx_ne), Equiv.Perm.inv_def, g.symm_apply_apply,
          hfix (not_g hhx_supp hhx_ne), Equiv.swap_apply_right, Equiv.swap_apply_left]
      · by_cases hyhx : y = h x
        · rw [hyhx, show h⁻¹ (h x) = x by rw [Equiv.Perm.inv_def, h.symm_apply_apply],
            hfix (not_h (inv_supp (mem_supportFinset_iff.mpr hgx_ne)) (inv_ne hgx_ne.symm)),
            Equiv.Perm.inv_def, g.apply_symm_apply,
            Equiv.swap_apply_of_ne_of_ne hhx_ne hgh_ne.symm, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hyx hygx, Equiv.swap_apply_of_ne_of_ne hyx hyhx]
          by_cases hyh : y ∈ h.supportFinset
          · rw [hfix_inv (not_g (inv_supp hyh) (inv_ne hyhx)), Equiv.Perm.inv_def,
              h.apply_symm_apply, hfix (not_g hyh hyx)]
          · rw [hfix_inv hyh]
            by_cases hyg : y ∈ g.supportFinset
            · rw [hfix (not_h (inv_supp hyg) (inv_ne hygx)), Equiv.Perm.inv_def, g.apply_symm_apply]
            · rw [hfix_inv hyg, hfix hyh, hfix hyg]
  exact ⟨hcomm, hcomm ▸ isThreeCycle_swap_mul_swap_same hhx_ne.symm hgx_ne.symm hgh_ne.symm⟩

/-- Pigeonhole lemma: if `G.index < S.card.factorial`, then `G` contains a nontrivial permutation
whose support is contained in `S`. -/
private theorem exists_ne_one_mem_support_subset_of_index_lt {G : Subgroup (Equiv.Perm Ω)}
    {S : Finset Ω} (hidx : G.index < S.card.factorial) :
    ∃ g ∈ G, g ≠ 1 ∧ g.supportFinset ⊆ S := by
  classical
  let f : Equiv.Perm {x : Ω // x ∈ S} → Equiv.Perm Ω ⧸ G :=
    fun σ => (Equiv.Perm.ofSubtype σ : Equiv.Perm Ω)
  have hcard : Fintype.card (Equiv.Perm Ω ⧸ G) < Fintype.card (Equiv.Perm {x : Ω // x ∈ S}) := by
    rw [Fintype.card_perm, Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    exact hidx
  obtain ⟨σ₁, σ₂, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmem : (Equiv.Perm.ofSubtype σ₁ : Equiv.Perm Ω)⁻¹ * Equiv.Perm.ofSubtype σ₂ ∈ G :=
    QuotientGroup.eq.mp hEq
  let g : Equiv.Perm Ω := Equiv.Perm.ofSubtype (σ₁⁻¹ * σ₂)
  have hg_eq : g = (Equiv.Perm.ofSubtype σ₁ : Equiv.Perm Ω)⁻¹ * Equiv.Perm.ofSubtype σ₂ := by
    simp [g, map_mul, map_inv]
  refine ⟨g, hg_eq ▸ hmem, ?_, ?_⟩
  · intro hg1
    apply hne
    have h1 : σ₁⁻¹ * σ₂ = 1 := Equiv.Perm.ofSubtype_injective (by simpa [g] using hg1)
    exact inv_mul_eq_one.mp h1
  · intro y hy
    rw [mem_supportFinset_iff] at hy
    by_contra hyS
    exact hy (Equiv.Perm.ofSubtype_apply_of_not_mem _ hyS)

/-- **Bochert's theorem** ([DixonMortimer1996]): if a subgroup `G ≤ Equiv.Perm Ω` acts
preprimitively on a finite type `Ω` and does not contain `alternatingGroup Ω`, then
`((Fintype.card Ω + 1) / 2)! ≤ G.index`. -/
private theorem bochert_index_bound (G : Subgroup (Equiv.Perm Ω))
    [hG : MulAction.IsPreprimitive G Ω] (hnot : ¬ alternatingGroup Ω ≤ G) :
    ((Fintype.card Ω + 1) / 2).factorial ≤ G.index := by
  classical
  by_contra hlt
  push Not at hlt
  set m := Fintype.card Ω
  set k := (m + 1) / 2
  let Free : Finset (Finset Ω) :=
    Finset.univ.filter fun Δ => ∀ g ∈ G, g ≠ 1 → ¬ g.supportFinset ⊆ Δ
  have hFree_ne : Free.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g _ hne hsub => ?_⟩⟩
    exact hne (Equiv.Perm.supportFinset_eq_empty_iff.mp (Finset.subset_empty.mp hsub))
  obtain ⟨Δ, hΔ_mem, hΔ_max⟩ := Finset.exists_max_image Free Finset.card hFree_ne
  have hΔ_free : ∀ g ∈ G, g ≠ 1 → ¬ g.supportFinset ⊆ Δ := (Finset.mem_filter.mp hΔ_mem).2
  have hΔ_lt : Δ.card < k := by
    by_contra hge
    push Not at hge
    have hidx : G.index < Δ.card.factorial := lt_of_lt_of_le hlt (Nat.factorial_le hge)
    obtain ⟨g, hgG, hgne, hgsub⟩ := exists_ne_one_mem_support_subset_of_index_lt hidx
    exact hΔ_free g hgG hgne hgsub
  let Γ : Finset Ω := Finset.univ \ Δ
  have hΓ_ge : k ≤ Γ.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  have hΓ_idx : G.index < Γ.card.factorial := lt_of_lt_of_le hlt (Nat.factorial_le hΓ_ge)
  obtain ⟨h, hhG, hhne, hhsub⟩ := exists_ne_one_mem_support_subset_of_index_lt hΓ_idx
  have hh_nonempty : h.supportFinset.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (mt Equiv.Perm.supportFinset_eq_empty_iff.mp hhne)
  obtain ⟨x, hx_h⟩ := hh_nonempty
  have hx_notΔ : x ∉ Δ := (Finset.mem_sdiff.mp (hhsub hx_h)).2
  have hnotFree : insert x Δ ∉ Free := by
    intro hmem
    have hle := hΔ_max (insert x Δ) hmem
    rw [Finset.card_insert_of_notMem hx_notΔ] at hle
    omega
  have hex_g : ∃ g ∈ G, g ≠ 1 ∧ g.supportFinset ⊆ insert x Δ := by
    simpa [Free] using hnotFree
  obtain ⟨g, hgG, hgne, hgsub⟩ := hex_g
  have hx_g : x ∈ g.supportFinset := by
    by_contra hnotx
    apply hΔ_free g hgG hgne
    intro y hy
    have := Finset.mem_insert.mp (hgsub hy)
    exact this.resolve_left fun hyx => hnotx (hyx ▸ hy)
  have hinter : g.supportFinset ∩ h.supportFinset = {x} := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hyg, hyh⟩
      have hyΓ : y ∉ Δ := (Finset.mem_sdiff.mp (hhsub hyh)).2
      exact (Finset.mem_insert.mp (hgsub hyg)).resolve_right hyΓ
    · rintro rfl
      exact ⟨hx_g, hx_h⟩
  have ⟨_, h3⟩ := commutator_eq_threeCycle_of_support_inter_eq_singleton hinter
  have hcomm_mem : g * h * g⁻¹ * h⁻¹ ∈ G :=
    G.mul_mem (G.mul_mem (G.mul_mem hgG hhG) (G.inv_mem hgG)) (G.inv_mem hhG)
  exact hnot (Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG h3 hcomm_mem)

end Bochert

/-! ### Imprimitive and transitive index bounds -/

section Transitive

/-- **Imprimitive index bound**: if `Q ≤ Equiv.Perm Ω` acts pretransitively and imprimitively on
`Ω`, then `3 ^ ((Fintype.card Ω - 1) / 2) ≤ Q.index`. -/
private theorem imprimitive_index_bound {Ω : Type*} [Fintype Ω] (Q : Subgroup (Equiv.Perm Ω))
    [hQ_trans : MulAction.IsPretransitive Q Ω]
    (hnot_prim : ¬ MulAction.IsPreprimitive Q Ω) :
    3 ^ ((Fintype.card Ω - 1) / 2) ≤ Q.index := by
  classical
  have hex_block : ∃ B : Set Ω, MulAction.IsBlock Q B ∧ ¬ B.Subsingleton ∧ B ≠ Set.univ := by
    by_contra hall
    push Not at hall
    apply hnot_prim
    refine ⟨fun {B} hB => ?_⟩
    by_cases hsub : B.Subsingleton
    · exact Or.inl hsub
    · exact Or.inr (hall B hB (Set.not_subsingleton_iff.mp hsub))
  obtain ⟨B, hB, hB_notSub, hB_ne_univ⟩ := hex_block
  have hB_ne : B.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hB_notSub (hempty ▸ Set.subsingleton_empty)
  let ℬ : Set (Set Ω) := MulAction.orbit Q B
  have hmul_card : B.ncard * ℬ.ncard = Fintype.card Ω := by
    simpa [ℬ, Nat.card_eq_fintype_card] using hB.ncard_block_mul_ncard_orbit_eq hB_ne
  have ha2 : 2 ≤ B.ncard := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hB_notSub
    have h1 : 1 < B.ncard := (Set.one_lt_ncard_iff B.toFinite).mpr ⟨x, y, hx, hy, hxy⟩
    omega
  have hb2 : 2 ≤ ℬ.ncard := by
    have hlt : B.ncard < Fintype.card Ω := by
      have := Set.ncard_lt_ncard (lt_of_le_of_ne (Set.subset_univ B) hB_ne_univ) Set.finite_univ
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using this
    by_contra hb_lt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : ℬ.ncard ≤ 1) with hb0 | hb1
    · rw [hb0, mul_zero] at hmul_card
      have : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨hB_ne.some⟩
      omega
    · rw [hb1, mul_one] at hmul_card
      omega
  have hQ_card : Fintype.card Q ≤ B.ncard.factorial ^ ℬ.ncard * ℬ.ncard.factorial := by
    have h := Cslib.GroupTheory.Perm.card_le_wreath_of_nonempty Q hB_ne
    rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
  have hidx_mul : Q.index * Fintype.card Q = (Fintype.card Ω).factorial := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using Subgroup.index_mul_card Q
  have h3 := three_pow_half_mul_wreath_le_factorial ha2 hb2
  rw [hmul_card] at h3
  have hmul : 3 ^ ((Fintype.card Ω - 1) / 2) * Fintype.card Q ≤ Q.index * Fintype.card Q := by
    rw [hidx_mul]
    exact (Nat.mul_le_mul_left _ hQ_card).trans h3
  exact Nat.le_of_mul_le_mul_right hmul Fintype.card_pos

/-- **Unified transitive index bound**: if `Q ≤ Equiv.Perm Ω` acts pretransitively on a finite type
`Ω` with `5 ≤ Fintype.card Ω` and does not contain `alternatingGroup Ω`, then
`2 ^ ((Fintype.card Ω - 1) / 2) ≤ Q.index`. -/
private theorem transitive_index_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : Subgroup (Equiv.Perm Ω)) [hQ : MulAction.IsPretransitive Q Ω] (hm : 5 ≤ Fintype.card Ω)
    (hnot : ¬ alternatingGroup Ω ≤ Q) :
    2 ^ ((Fintype.card Ω - 1) / 2) ≤ Q.index := by
  by_cases hprim : MulAction.IsPreprimitive Q Ω
  · exact (two_pow_half_le_factorial_half hm).trans (bochert_index_bound Q hnot)
  · refine (Nat.pow_le_pow_left (by omega : 2 ≤ 3) _).trans ?_
    exact imprimitive_index_bound Q hprim

end Transitive

/-! ### Intransitive reduction and the group-index `Alt`-support theorem -/

section SupportTheorem

/-- If `H ≤ Equiv.Perm (Fin n)` stabilizes a subset `U : Finset (Fin n)` setwise, then
`Nat.choose n U.card ≤ H.index`. -/
private theorem choose_le_index_of_stabilizes {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    {U : Finset (Fin n)} (hU : ∀ π ∈ H, ∀ x ∈ U, π x ∈ U) :
    Nat.choose n U.card ≤ H.index := by
  classical
  let P := Finset.powersetCard U.card (Finset.univ : Finset (Fin n))
  let f : Equiv.Perm (Fin n) ⧸ H → P :=
    Quotient.lift
      (fun π => ⟨U.map π.toEmbedding,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩)
      fun π₁ π₂ hrel => by
        have hmem : π₁⁻¹ * π₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
        apply Subtype.ext
        ext y
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have h2 : (π₁⁻¹ * π₂)⁻¹ ∈ H := H.inv_mem hmem
          have hx' : (π₂⁻¹ * π₁) x ∈ U := by
            have := hU _ h2 x hx
            simpa [mul_inv_rev] using this
          exact ⟨(π₂⁻¹ * π₁) x, hx', by simp⟩
        · rintro ⟨x, hx, rfl⟩
          have hx' : (π₁⁻¹ * π₂) x ∈ U := hU _ hmem x hx
          exact ⟨(π₁⁻¹ * π₂) x, hx', by simp⟩
  have hf_surj : Function.Surjective f := by
    intro ⟨V, hV⟩
    have hVcard : V.card = U.card := (Finset.mem_powersetCard.mp hV).2
    have hcompl : (Finset.univ \ U).card = (Finset.univ \ V).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), hVcard]
    let e₁ : {x : Fin n // x ∈ U} ≃ {x : Fin n // x ∈ V} :=
      Fintype.equivOfCardEq (by simp [hVcard])
    let e₂ : {x : Fin n // x ∉ U} ≃ {x : Fin n // x ∉ V} :=
      Fintype.equivOfCardEq (by
        have h1 : Fintype.card {x : Fin n // x ∉ U} = (Finset.univ \ U).card := by
          rw [Fintype.card_subtype]
          congr 1; ext x; simp
        have h2 : Fintype.card {x : Fin n // x ∉ V} = (Finset.univ \ V).card := by
          rw [Fintype.card_subtype]
          congr 1; ext x; simp
        rw [h1, h2, hcompl])
    let π : Equiv.Perm (Fin n) :=
      { toFun := fun x => if hx : x ∈ U then (e₁ ⟨x, hx⟩).val else (e₂ ⟨x, hx⟩).val
        invFun := fun y => if hy : y ∈ V then (e₁.symm ⟨y, hy⟩).val else (e₂.symm ⟨y, hy⟩).val
        left_inv := fun x => by
          by_cases hx : x ∈ U
          · simp [hx, (e₁ ⟨x, hx⟩).property]
          · simp [hx, (e₂ ⟨x, hx⟩).property]
        right_inv := fun y => by
          by_cases hy : y ∈ V
          · simp [hy, (e₁.symm ⟨y, hy⟩).property]
          · simp [hy, (e₂.symm ⟨y, hy⟩).property] }
    refine ⟨π, Subtype.ext ?_⟩
    ext y
    simp only [f, Quotient.lift_mk, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [π, hx, (e₁ ⟨x, hx⟩).property]
    · intro hy
      refine ⟨(e₁.symm ⟨y, hy⟩).val, (e₁.symm ⟨y, hy⟩).property, ?_⟩
      simp [π, (e₁.symm ⟨y, hy⟩).property]
  have hcard := Fintype.card_le_of_surjective f hf_surj
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact hcard

/-- If `f : K →* M` is a surjective group homomorphism and `A ≤ K`, then
`(A.map f).index ≤ A.index`. -/
private theorem index_map_le_of_surjective {K M : Type*} [Group K] [Group M] [Finite K] [Finite M]
    (f : K →* M) (hf : Function.Surjective f) (A : Subgroup K) :
    (A.map f).index ≤ A.index := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  let q : K ⧸ A → M ⧸ A.map f :=
    Quotient.lift (fun k => (f k : M ⧸ A.map f)) fun k₁ k₂ hrel => by
      apply QuotientGroup.eq.mpr
      have hmem : k₁⁻¹ * k₂ ∈ A := QuotientGroup.leftRel_apply.mp hrel
      exact ⟨k₁⁻¹ * k₂, hmem, by simp⟩
  have hq_surj : Function.Surjective q := by
    intro y
    refine Quotient.inductionOn y fun m => ?_
    obtain ⟨k, rfl⟩ := hf m
    exact ⟨k, rfl⟩
  have hcard := Fintype.card_le_of_surjective q hq_surj
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact hcard

/-- On any finite type `Ω` of cardinality at least `2`, `2 * |Alt(Ω)| = |Ω|!`. -/
private theorem two_mul_card_alternatingGroup {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 2 ≤ Fintype.card Ω) :
    2 * Fintype.card (alternatingGroup Ω) = (Fintype.card Ω).factorial := by
  have hidx_mul : (alternatingGroup Ω).index * Fintype.card (alternatingGroup Ω) =
      (Fintype.card Ω).factorial := by
    have := Subgroup.index_mul_card (alternatingGroup Ω)
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using this
  have hidx2 : (alternatingGroup Ω).index = 2 := by
    have hsurj : Function.Surjective (Equiv.Perm.sign (α := Ω)) := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one _⟩
      · obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Ω)
        exact ⟨Equiv.swap a b, Equiv.Perm.sign_swap hab⟩
    have hker : (Equiv.Perm.sign (α := Ω)).ker = alternatingGroup Ω := rfl
    rw [← hker, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv,
      Nat.card_eq_fintype_card]
    decide
  rwa [hidx2] at hidx_mul

/-- Restriction homomorphisms from the setwise stabilizer of `Δ` to `Equiv.Perm {x // x ∉ Δ}`
and `Equiv.Perm {x // x ∈ Δ}`. -/
private def stabilizerRestrictCompl {n : ℕ} (Δ : Finset (Fin n)) :
    MulAction.stabilizer (Equiv.Perm (Fin n)) (Δ : Set (Fin n)) →*
      Equiv.Perm {x : Fin n // x ∉ Δ} where
  toFun π :=
    { toFun := fun x => ⟨(π : Equiv.Perm (Fin n)) x.val, fun hmem => by
        obtain ⟨z, hz, hzx⟩ : (π : Equiv.Perm (Fin n)) x.val ∈
            (π : Equiv.Perm (Fin n)) • (Δ : Set (Fin n)) := π.property.symm ▸ hmem
        exact x.property ((π : Equiv.Perm (Fin n)).injective hzx ▸ hz)⟩
      invFun := fun x => ⟨((π : Equiv.Perm (Fin n))⁻¹) x.val, fun hmem => by
        obtain ⟨z, hz, hzx⟩ : ((π : Equiv.Perm (Fin n))⁻¹) x.val ∈
            ((π : Equiv.Perm (Fin n))⁻¹) • (Δ : Set (Fin n)) := π⁻¹.property.symm ▸ hmem
        exact x.property (((π : Equiv.Perm (Fin n))⁻¹).injective hzx ▸ hz)⟩
      left_inv := fun x => Subtype.ext (by simp [Equiv.Perm.inv_def])
      right_inv := fun x => Subtype.ext (by simp [Equiv.Perm.inv_def]) }
  map_one' := by
    ext x
    rfl
  map_mul' _ _ := by
    ext x
    rfl

private def stabilizerRestrictMem {n : ℕ} (Δ : Finset (Fin n)) :
    MulAction.stabilizer (Equiv.Perm (Fin n)) (Δ : Set (Fin n)) →*
      Equiv.Perm {x : Fin n // x ∈ Δ} where
  toFun π :=
    { toFun := fun x => ⟨(π : Equiv.Perm (Fin n)) x.val, by
        have hfix : (π : Equiv.Perm (Fin n)) • (Δ : Set (Fin n)) = (Δ : Set (Fin n)) := π.property
        exact Finset.mem_coe.mp ((Set.ext_iff.mp hfix _).mp ⟨x.val, x.property, rfl⟩)⟩
      invFun := fun x => ⟨((π : Equiv.Perm (Fin n))⁻¹) x.val, by
        have hfix : ((π : Equiv.Perm (Fin n))⁻¹) • (Δ : Set (Fin n)) = (Δ : Set (Fin n)) :=
          π⁻¹.property
        exact Finset.mem_coe.mp ((Set.ext_iff.mp hfix _).mp ⟨x.val, x.property, rfl⟩)⟩
      left_inv := fun x => Subtype.ext (by simp [Equiv.Perm.inv_def])
      right_inv := fun x => Subtype.ext (by simp [Equiv.Perm.inv_def]) }
  map_one' := by
    ext x
    rfl
  map_mul' _ _ := by
    ext x
    rfl

private theorem stabilizerRestrictCompl_surjective {n : ℕ} (Δ : Finset (Fin n)) :
    Function.Surjective (stabilizerRestrictCompl Δ) := by
  intro τ
  let σ : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype τ
  have hσK : σ ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) (Δ : Set (Fin n)) := by
    rw [MulAction.mem_stabilizer_iff]
    ext y
    simp only [Finset.mem_coe, Set.mem_smul_set, Equiv.Perm.smul_def]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hx)]
    · intro hy
      exact ⟨y, hy, Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hy)⟩
  refine ⟨⟨σ, hσK⟩, ?_⟩
  ext x
  change (Equiv.Perm.ofSubtype τ x.val).val = (τ x).val.val
  rw [Equiv.Perm.ofSubtype_apply_of_mem τ x.property]

/-- If `H.index < n.choose r` and `3 * r ≤ n`, then the union `Δ` of all `H`-orbits of size `< r`
satisfies `Δ.card < r`. -/
private theorem card_smallOrbits_lt {n r : ℕ} (hr : 3 * r ≤ n)
    (H : Subgroup (Equiv.Perm (Fin n))) (hidx : H.index < Nat.choose n r) :
    let Δ : Finset (Fin n) := by
      classical
      exact Finset.univ.filter fun x => (MulAction.orbit H x).ncard < r
    Δ.card < r := by
  classical
  intro Δ
  have hΔ_inv : ∀ π ∈ H, ∀ x ∈ Δ, π x ∈ Δ := fun π hπ x hx => by
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have horb : MulAction.orbit H (π x) = MulAction.orbit H x :=
      MulAction.orbit_eq_iff.mpr ⟨⟨π, hπ⟩, rfl⟩
    rwa [horb]
  by_contra hge
  push Not at hge
  let Cands : Finset (Finset (Fin n)) :=
    Δ.powerset.filter fun U => r ≤ U.card ∧ ∀ π ∈ H, ∀ x ∈ U, π x ∈ U
  have hΔ_cand : Δ ∈ Cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hge, hΔ_inv⟩
  obtain ⟨U, hU_mem, hU_min⟩ := Finset.exists_min_image Cands Finset.card ⟨Δ, hΔ_cand⟩
  have hU_prop := Finset.mem_filter.mp hU_mem
  have hU_sub : U ⊆ Δ := Finset.mem_powerset.mp hU_prop.1
  have hU_ge : r ≤ U.card := hU_prop.2.1
  have hU_inv : ∀ π ∈ H, ∀ x ∈ U, π x ∈ U := hU_prop.2.2
  have hU_ne : U.Nonempty := by
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.choose_zero_right] at hidx
      have := Subgroup.index_pos (H := H)
      omega
    · exact Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hU_ne
  let O : Finset (Fin n) := (MulAction.orbit H x₀).toFinset
  have hO_sub : O ⊆ U := fun y hy => by
    obtain ⟨⟨π, hπ⟩, rfl⟩ := Set.mem_toFinset.mp hy
    exact hU_inv π hπ x₀ hx₀
  have hO_card_lt : O.card < r := by
    have hx₀Δ := (Finset.mem_filter.mp (hU_sub hx₀)).2
    simpa [O, Set.ncard_eq_toFinset_card'] using hx₀Δ
  have hU_diff_inv : ∀ π ∈ H, ∀ x ∈ U \ O, π x ∈ U \ O := fun π hπ x hx => by
    rw [Finset.mem_sdiff] at hx ⊢
    refine ⟨hU_inv π hπ x hx.1, fun hmem => hx.2 ?_⟩
    obtain ⟨⟨γ, hγ⟩, hEq⟩ := Set.mem_toFinset.mp hmem
    refine Set.mem_toFinset.mpr ⟨⟨π⁻¹ * γ, H.mul_mem (H.inv_mem hπ) hγ⟩, ?_⟩
    change (π⁻¹ * γ) x₀ = x
    rw [Equiv.Perm.mul_apply, show γ x₀ = π x from hEq, Equiv.Perm.inv_def, π.symm_apply_apply]
  have hsum : (U \ O).card + O.card = U.card := Finset.card_sdiff_add_card_eq_card hO_sub
  have hU_diff_lt : (U \ O).card < r := by
    by_contra hge'
    push Not at hge'
    have hcand : U \ O ∈ Cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hU_sub), hge', hU_diff_inv⟩
    have hle := hU_min (U \ O) hcand
    have hO_pos : 0 < O.card :=
      Finset.card_pos.mpr ⟨x₀, Set.mem_toFinset.mpr (MulAction.mem_orbit_self x₀)⟩
    omega
  have hU_upper : U.card ≤ n - r := by omega
  have hch_le := choose_le_choose_of_mem_Icc hU_ge hU_upper
  have hidx_ge := choose_le_index_of_stabilizes H hU_inv
  omega

/-- Under `H.index < n.choose r` and `2 * r ≤ n`, the complement of the union `Δ` of small
`H`-orbits is a single `H`-orbit. -/
private theorem exists_mem_apply_eq_of_notMem_smallOrbits {n r : ℕ} (hr : 2 * r ≤ n)
    (H : Subgroup (Equiv.Perm (Fin n))) (hidx : H.index < Nat.choose n r) :
    let Δ : Finset (Fin n) := by
      classical
      exact Finset.univ.filter fun x => (MulAction.orbit H x).ncard < r
    ∀ x y : {x : Fin n // x ∉ Δ}, ∃ π ∈ H, π x.val = y.val := by
  classical
  intro Δ x y
  let Ox : Finset (Fin n) := (MulAction.orbit H x.val).toFinset
  have hOx_inv : ∀ π ∈ H, ∀ z ∈ Ox, π z ∈ Ox := fun π hπ z hz => by
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := Set.mem_toFinset.mp hz
    exact Set.mem_toFinset.mpr ⟨⟨π * γ, H.mul_mem hπ hγ⟩, rfl⟩
  have hOx_ge : r ≤ Ox.card := by
    have hx_not : ¬ (MulAction.orbit H x.val).ncard < r := by simpa [Δ] using x.property
    simpa [Ox, Set.ncard_eq_toFinset_card'] using not_lt.mp hx_not
  have hOx_gt : n - r < Ox.card := by
    by_contra hle
    push Not at hle
    have hch := choose_le_choose_of_mem_Icc hOx_ge hle
    have hge := choose_le_index_of_stabilizes H hOx_inv
    omega
  have hy_in : y.val ∈ Ox := by
    by_contra hnot
    let Oy : Finset (Fin n) := (MulAction.orbit H y.val).toFinset
    have hdisj : Disjoint Ox Oy := Finset.disjoint_left.mpr fun z hzx hzy => by
      rw [Set.mem_toFinset] at hzx hzy
      have heq := MulAction.orbit_eq_iff.mpr hzx
      have heq' := MulAction.orbit_eq_iff.mpr hzy
      have hmem : y.val ∈ MulAction.orbit H x.val := by
        rw [← heq, heq']
        exact MulAction.mem_orbit_self y.val
      exact hnot (Set.mem_toFinset.mpr hmem)
    have hsum : Ox.card + Oy.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans (by simp)
    have hOy_ge : r ≤ Oy.card := by
      have hy_not : ¬ (MulAction.orbit H y.val).ncard < r := by simpa [Δ] using y.property
      simpa [Oy, Set.ncard_eq_toFinset_card'] using not_lt.mp hy_not
    omega
  obtain ⟨⟨π, hπ⟩, hEq⟩ := Set.mem_toFinset.mp hy_in
  exact ⟨π, hπ, hEq⟩

/-- Index of a pullback subgroup along a group homomorphism is bounded by the target index. -/
private theorem index_comap_le {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (f : G₁ →* G₂) (N : Subgroup G₂) : (N.comap f).index ≤ N.index := by
  classical
  let _ := Fintype.ofFinite G₁
  let _ := Fintype.ofFinite G₂
  have hinj : Function.Injective
      (Quotient.lift (fun g : G₁ => (f g : G₂ ⧸ N)) fun g₁ g₂ h => by
        apply QuotientGroup.eq.mpr
        have hmem : g₁⁻¹ * g₂ ∈ N.comap f := QuotientGroup.leftRel_apply.mp h
        simpa [map_mul, map_inv] using hmem) := fun q₁ q₂ hq =>
    Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ hEq => by
      apply QuotientGroup.eq.mpr
      have hmem : (f g₁)⁻¹ * f g₂ ∈ N := QuotientGroup.eq.mp hEq
      simpa [map_mul, map_inv] using hmem) hq
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective _ hinj

/-- Simplicity lifting: if `H` stabilizes `Δ`, `5 ≤ n - Δ.card`, `Δ.card + 1 ≤ n - Δ.card`, and
the projection of `H` to `Ω' = {x // x ∉ Δ}` contains `alternatingGroup Ω'`, then
`altFixingSubgroup Δ ≤ H`. -/
private theorem altFixingSubgroup_le_of_alternating_le_proj {n : ℕ} (Δ : Finset (Fin n))
    (H : Subgroup (Equiv.Perm (Fin n)))
    (hge5 : 5 ≤ Fintype.card {x : Fin n // x ∉ Δ})
    (hΔ_le : Δ.card + 1 ≤ Fintype.card {x : Fin n // x ∉ Δ})
    (halt : alternatingGroup {x : Fin n // x ∉ Δ} ≤
      (H.subgroupOf (MulAction.stabilizer (Equiv.Perm (Fin n)) (Δ : Set (Fin n)))).map
        (stabilizerRestrictCompl Δ)) :
    altFixingSubgroup Δ ≤ H := by
  classical
  let K := MulAction.stabilizer (Equiv.Perm (Fin n)) (Δ : Set (Fin n))
  set Ω' := {x : Fin n // x ∉ Δ}
  change 5 ≤ Fintype.card Ω' at hge5
  change Δ.card + 1 ≤ Fintype.card Ω' at hΔ_le
  let qK := stabilizerRestrictCompl Δ
  let pK := stabilizerRestrictMem Δ
  let HK : Subgroup K := H.subgroupOf K
  let Q : Subgroup (Equiv.Perm Ω') := HK.map qK
  let H₁ : Subgroup K := HK ⊓ pK.ker
  let N_Q : Subgroup Q := (H₁.map qK).subgroupOf Q
  have hN_Q_normal : N_Q.Normal := ⟨fun n hn g => by
    rcases hn with ⟨k, ⟨hkH, hkP⟩, hk_eq⟩
    rcases g.property with ⟨gK, hgH, hg_eq⟩
    refine ⟨gK * k * gK⁻¹, ⟨H.mul_mem (H.mul_mem hgH hkH) (H.inv_mem hgH), ?_⟩, ?_⟩
    · change pK (gK * k * gK⁻¹) = 1
      rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hkP, mul_one, mul_inv_cancel]
    · simp only [map_mul, map_inv, hk_eq, hg_eq]
      rfl⟩
  have hNQ_idx : N_Q.index ≤ Δ.card.factorial := by
    let pH : HK →* Equiv.Perm {x : Fin n // x ∈ Δ} := pK.comp HK.subtype
    have hker : pH.ker = H₁.subgroupOf HK := by
      ext ⟨k, hk⟩
      simp only [pH, H₁, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Subgroup.mem_subgroupOf, Subgroup.mem_inf, hk, true_and]
    have hH₁_idx : (H₁.subgroupOf HK).index ≤ Δ.card.factorial := by
      rw [← hker, Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange pH).toEquiv, Nat.card_eq_fintype_card]
      have hle := Fintype.card_subtype_le
        (fun x : Equiv.Perm {x : Fin n // x ∈ Δ} => x ∈ pH.range)
      simpa [Fintype.card_perm, Fintype.card_coe] using hle
    let qH : HK →* Q :=
      { toFun := fun x => ⟨qK x.val, ⟨x.val, x.property, rfl⟩⟩
        map_one' := Subtype.ext (map_one qK)
        map_mul' := fun x y => Subtype.ext (map_mul qK x.val y.val) }
    have hqH_surj : Function.Surjective qH := fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩
    have hmap : (H₁.subgroupOf HK).map qH = N_Q := by
      ext ⟨y, hy⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, N_Q, qH]
      exact ⟨fun ⟨⟨k, _⟩, hk₁, hEq⟩ => ⟨k, hk₁, congrArg Subtype.val hEq⟩,
        fun ⟨k, hk₁, hEq⟩ => ⟨⟨k, hk₁.1⟩, hk₁, Subtype.ext hEq⟩⟩
    rw [← hmap]
    exact (index_map_le_of_surjective qH hqH_surj _).trans hH₁_idx
  let incl : alternatingGroup Ω' →* Q :=
    { toFun := fun τ => ⟨τ.val, halt τ.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let N_alt : Subgroup (alternatingGroup Ω') := N_Q.comap incl
  have hNalt_normal : N_alt.Normal := ⟨fun a ha g => by
    change incl (g * a * g⁻¹) ∈ N_Q
    rw [map_mul, map_mul, map_inv]
    exact hN_Q_normal.conj_mem _ ha _⟩
  have hNalt_ne_bot : N_alt ≠ ⊥ := by
    intro hbot
    have hidx_le : N_alt.index ≤ Δ.card.factorial := (index_comap_le incl N_Q).trans hNQ_idx
    have hcard_alt := two_mul_card_alternatingGroup (Ω := Ω') (by omega)
    rw [hbot, Subgroup.index_bot, Nat.card_eq_fintype_card] at hidx_le
    have hfac_lt : 2 * Δ.card.factorial < (Fintype.card Ω').factorial := by
      have hpos := Nat.factorial_pos Δ.card
      calc 2 * Δ.card.factorial < 5 * Δ.card.factorial := by omega
        _ ≤ Fintype.card Ω' * (Fintype.card Ω' - 1).factorial :=
          Nat.mul_le_mul hge5 (Nat.factorial_le (by omega))
        _ = (Fintype.card Ω').factorial := Nat.mul_factorial_pred (by omega)
    omega
  have hNalt_top : N_alt = ⊤ :=
    (alternatingGroup.normal_subgroup_eq_bot_or_eq_top
      (by rwa [Nat.card_eq_fintype_card])).resolve_left hNalt_ne_bot
  intro σ hσ
  rw [mem_altFixingSubgroup_iff] at hσ
  have hσK : σ ∈ K := by
    rw [MulAction.mem_stabilizer_iff]
    ext y
    simp only [Finset.mem_coe, Set.mem_smul_set, Equiv.Perm.smul_def]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hσ.1 x hx).symm ▸ hx, fun hy => ⟨y, hy, hσ.1 y hy⟩⟩
  let τ : Equiv.Perm Ω' := qK ⟨σ, hσK⟩
  have hσ_ofSub : σ = Equiv.Perm.ofSubtype τ := by
    ext x
    by_cases hx : x ∈ Δ
    · rw [hσ.1 x hx, Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hx)]
    · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hx]
      rfl
  have hτ_alt : τ ∈ alternatingGroup Ω' := by
    rw [Equiv.Perm.mem_alternatingGroup, ← Equiv.Perm.sign_ofSubtype, ← hσ_ofSub, hσ.2]
  rcases (hNalt_top ▸ trivial : (⟨τ, hτ_alt⟩ : alternatingGroup Ω') ∈ N_alt) with
    ⟨k, ⟨hkH, hkP⟩, hk_eq⟩
  have hk_eq_σ : (k : Equiv.Perm (Fin n)) = σ := by
    ext x
    by_cases hx : x ∈ Δ
    · have h2 : (k : Equiv.Perm (Fin n)) x = x :=
        congrArg Subtype.val (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hkP) ⟨x, hx⟩)
      rw [h2, hσ.1 x hx]
    · exact congrArg Fin.val (congrArg Subtype.val (Equiv.Perm.congr_fun hk_eq ⟨x, hx⟩))
  exact hk_eq_σ ▸ hkH

/-- **Dixon–Mortimer-type `Alt`-support theorem** ([DixonMortimer1996]; following
[AndersonDawar2017]): if `13 * r ≤ n` and a subgroup
`H : Subgroup (Equiv.Perm (Fin n))` has index `H.index < Nat.choose n r`, then there exists
an `Alt`-support `S : Finset (Fin n)` with `S.card < r` such that `altFixingSubgroup S ≤ H`. -/
theorem exists_altSupport_of_index_lt_choose {n r : ℕ} (hr : 13 * r ≤ n)
    (H : Subgroup (Equiv.Perm (Fin n))) (hidx : H.index < Nat.choose n r) :
    ∃ S : Finset (Fin n), S.card < r ∧ altFixingSubgroup S ≤ H := by
  classical
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    have hpos : 0 < H.index := Subgroup.index_pos
    simp only [Nat.choose_zero_right] at hidx
    omega
  have hn : 13 ≤ n := by omega
  let Δ : Finset (Fin n) := Finset.univ.filter fun x => (MulAction.orbit H x).ncard < r
  have hΔ_lt : Δ.card < r := card_smallOrbits_lt (by omega) H hidx
  set Ω' := {x : Fin n // x ∉ Δ}
  have hΩ'_card : Fintype.card Ω' = n - Δ.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hΩ'_ge5 : 5 ≤ Fintype.card Ω' := by omega
  have hH_trans_Ω' := exists_mem_apply_eq_of_notMem_smallOrbits (by omega) H hidx
  let K := MulAction.stabilizer (Equiv.Perm (Fin n)) (Δ : Set (Fin n))
  have hHK : H ≤ K := by
    intro π hπ
    have hΔ_inv : ∀ γ ∈ H, ∀ x ∈ Δ, γ x ∈ Δ := fun γ hγ x hx => by
      simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have horb : MulAction.orbit H (γ x) = MulAction.orbit H x :=
        MulAction.orbit_eq_iff.mpr ⟨⟨γ, hγ⟩, rfl⟩
      rwa [horb]
    rw [MulAction.mem_stabilizer_iff]
    ext y
    simp only [Finset.mem_coe, Set.mem_smul_set, Equiv.Perm.smul_def]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hΔ_inv π hπ x hx,
      fun hy => ⟨π⁻¹ y, hΔ_inv π⁻¹ (H.inv_mem hπ) y hy,
        by rw [Equiv.Perm.inv_def, π.apply_symm_apply]⟩⟩
  let qK := stabilizerRestrictCompl Δ
  let HK : Subgroup K := H.subgroupOf K
  let Q : Subgroup (Equiv.Perm Ω') := HK.map qK
  have hQ_trans : MulAction.IsPretransitive Q Ω' := ⟨fun x y => by
    obtain ⟨π, hπ, hxy⟩ := hH_trans_Ω' x y
    exact ⟨⟨qK ⟨π, hHK hπ⟩, ⟨⟨π, hHK hπ⟩, hπ, rfl⟩⟩, Subtype.ext hxy⟩⟩
  have hQ_idx : Q.index ≤ H.index := by
    have h1 := index_map_le_of_surjective qK (stabilizerRestrictCompl_surjective Δ) HK
    have h2 : HK.index ≤ H.index := by
      have hrel : HK.index * K.index = H.index := Subgroup.relIndex_mul_index hHK
      exact (Nat.le_mul_of_pos_right HK.index Subgroup.index_pos).trans_eq hrel
    exact h1.trans h2
  have halt_le_Q : alternatingGroup Ω' ≤ Q := by
    by_contra hnot
    have hlb := transitive_index_bound Q hΩ'_ge5 hnot
    have hch := choose_le_two_pow_half hn hr
    have hpow : 2 ^ ((n - r) / 2) ≤ 2 ^ ((Fintype.card Ω' - 1) / 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hΔ_le_Ω' : Δ.card + 1 ≤ Fintype.card Ω' := by omega
  exact ⟨Δ, hΔ_lt, altFixingSubgroup_le_of_alternating_le_proj Δ H hΩ'_ge5 hΔ_le_Ω' halt_le_Q⟩

end SupportTheorem

end Cslib.Circuits.Boolean.SymmetricCircuit
