/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Classes.CeqP
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Complexity.Classes.WPP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.WPP.Robustness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Target Robustness of `C=P` and Exponential-Target `LWPP`

This module characterizes `C=P` via accepting path counts, proves polynomial-target robustness
`Poly-C=P = C=P` using `GapP` interpolation products, and establishes `coC=P = Exp-LWPP` and
`NP ⊆ Exp-LWPP` for exponentially many length-dependent nonzero `FP` targets.

## Main definitions

* `Cslib.Complexity.IndexedCeqP`, `Cslib.Complexity.PolyCeqP`: multi-target
  `r-C=P` and polynomial-target `Poly-C=P`.
* `Cslib.Complexity.IndexedLWPP`, `Cslib.Complexity.ExpLWPP`: multi-target
  `r-LWPP` and exponential-target `Exp-LWPP`.

## Main results

* `Cslib.Complexity.mem_CeqP_iff_exists_SharpP_eq`: accepting-path threshold characterization
  of `C=P`.
* `Cslib.Complexity.indexedLWPP_subset_coCeqP`: `r-LWPP ⊆ coC=P` for arbitrary `r : ℕ → ℕ`.
* `Cslib.Complexity.polyCeqP_eq_ceqp`: `Poly-C=P = C=P`.
* `Cslib.Complexity.coCeqP_eq_expLWPP`: `coC=P = Exp-LWPP`.
* `Cslib.Complexity.np_subset_expLWPP`: `NP ⊆ Exp-LWPP`.

## References

* [Edith Hemaspaandra, Lane A. Hemaspaandra, Holger Spakowski, and Osamu Watanabe,
  *The Robustness of LWPP and WPP, with an Application to Graph
  Reconstruction*][HemaspaandraEtAl2018] (arXiv:1711.01250v2):
  - `IndexedLWPP`, `ExpLWPP`: Definitions 2.6 and 5.1 (adapted to encoded inputs: unary input
    length `(enc a).length` and binary target index `1 ≤ i ≤ r (enc a).length`).
  - `mem_CeqP_iff_exists_SharpP_eq`: accepting-count characterization
    (Definition 2.8, Theorem 2.9).
  - `indexedLWPP_subset_coCeqP`: Theorem 2.10 (`r-LWPP ⊆ coC=P` for arbitrary `r`).
  - `coCeqP_eq_expLWPP`, `np_subset_expLWPP`: Theorem 5.2 and Corollary 5.3.
* `polyCeqP_eq_ceqp`: adaptation of the accepting-count product argument to `PolyCeqP`.
-/

public section

namespace Cslib.Complexity

open Cslib.Complexity Turing.MultiTapeTM

variable {α : Type}

/-- Multi-target `r-C=P`: membership holds iff a `#P` count matches one of `r(|enc a|)`
polynomial-time computable integer targets. -/
@[expose] def IndexedCeqP (r : ℕ → ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f ∈ SharpP enc, ∃ h : α × ℕ → ℤ,
    ComputableInPolyTime h (encPair enc encNat) encIntBin ∧
    ∀ a, a ∈ A ↔ ∃ i, 1 ≤ i ∧ i ≤ r (enc a).length ∧ (f a : ℤ) = h (a, i)}

/-- Polynomial-target `Poly-C=P`: `⋃_{c > 0} (n^c + c)-C=P`. -/
@[expose] def PolyCeqP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c ∈ {c : ℕ | 0 < c}, IndexedCeqP (fun n => n ^ c + c) enc

/-- Multi-target `r-LWPP`: languages witnessed by a `GapP` function taking values among `r(|enc a|)`
nonzero length-dependent `FP` targets (indexed by binary `1 ≤ i ≤ r(|enc a|)`) on members and `0`
on nonmembers ([Hemaspaandra et al., Definition 2.6][HemaspaandraEtAl2018]). -/
@[expose] def IndexedLWPP (r : ℕ → ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ g ∈ GapP enc, ∃ f : ℕ × ℕ → ℤ,
    ComputableInPolyTime f (encPair encUnary encNat) encIntBin ∧
    (∀ n i, f (n, i) ≠ 0) ∧
    (∀ a, a ∈ A → ∃ i, 1 ≤ i ∧ i ≤ r (enc a).length ∧ g a = f ((enc a).length, i)) ∧
    (∀ a, a ∉ A → g a = 0)}

/-- Exponential-target `Exp-LWPP`: `⋃_{c > 0} (2^(n^c + c))-LWPP`
([Hemaspaandra et al., Definition 5.1][HemaspaandraEtAl2018]). -/
@[expose] def ExpLWPP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c ∈ {c : ℕ | 0 < c}, IndexedLWPP (fun n => 2 ^ (n ^ c + c)) enc

/-- Accepting-path threshold characterization of `C=P`: `A ∈ C=P` iff there exist `f ∈ #P`
and `h ∈ FP` such that `a ∈ A ↔ (f a : ℤ) = h a`
([Hemaspaandra et al., Definition 2.8 and Theorem 2.9][HemaspaandraEtAl2018]). -/
theorem mem_CeqP_iff_exists_SharpP_eq (enc : α ↪ List Bool) (A : Set α) :
    A ∈ CeqP enc ↔ ∃ f ∈ SharpP enc, ∃ h : α → ℤ,
      ComputableInPolyTime h enc encIntBin ∧ ∀ a, a ∈ A ↔ (f a : ℤ) = h a := by
  symm
  constructor
  · rintro ⟨f, hf, h, hh, hA⟩
    refine ⟨fun a => (f a : ℤ) - h a,
      GapP.sub_mem' (SharpP.natCast_mem_GapP hf) (mem_GapP_of_polyTime hh), fun a => ?_⟩
    rw [hA a, sub_eq_zero]
  · rintro ⟨g, ⟨f₁, hf₁, f₂, hf₂, hg⟩, hA⟩
    obtain ⟨p, hle, hcomp⟩ := SharpP.exists_two_pow_sub_mem hf₂
    have hpow : ComputableInPolyTime (fun a : α => (2 : ℤ) ^ p.eval (enc a).length)
        enc encIntBin :=
      ComputableInPolyTime.intBin_pow' (.const 2) (by fun_prop)
    refine ⟨f₁ + (fun a => 2 ^ p.eval (enc a).length - f₂ a), SharpP.add_mem hf₁ hcomp,
      fun a => (2 : ℤ) ^ p.eval (enc a).length, hpow, fun a => ?_⟩
    rw [hA a, hg a, Pi.add_apply]
    have hfa : f₂ a ≤ 2 ^ p.eval (enc a).length := hle a
    have hcast : ((2 ^ p.eval (enc a).length - f₂ a : ℕ) : ℤ) =
        (2 : ℤ) ^ p.eval (enc a).length - (f₂ a : ℤ) := by
      rw [Nat.cast_sub hfa]
      norm_cast
    dsimp only
    rw [Nat.cast_add, hcast]
    omega

/-- Every `r-LWPP` class is contained in `coC=P`
([Hemaspaandra et al., Theorem 2.10][HemaspaandraEtAl2018]). -/
theorem indexedLWPP_subset_coCeqP (r : ℕ → ℕ) (enc : α ↪ List Bool) :
    IndexedLWPP r enc ⊆ coCeqP enc := by
  rintro A ⟨g, hg, f, -, hfn, hyes, hno⟩
  refine mem_coCeqP_iff_exists_GapP.mpr ⟨g, hg, fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨i, -, -, hgi⟩ := hyes a ha
    exact hgi ▸ hfn (enc a).length i
  · intro hne
    by_contra hna
    exact hne (hno a hna)

private theorem polyTime_shift_unary_nat {f : α × ℕ → ℤ} {enc : α ↪ List Bool}
    (hf : ComputableInPolyTime f (encPair enc encNat) encIntBin) :
    ComputableInPolyTime (fun p : α × ℕ => f (p.1, p.2 + 1)) (encPair enc encUnary) encIntBin :=
  hf.comp ((ComputableInPolyTime.fst enc encUnary).prod
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd enc encUnary) (.const 1))))

private theorem polyTime_polyBound (c : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ c + c) encUnary encUnary :=
  ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_pow c) (.const c)

private theorem ceqp_subset_polyCeqP (enc : α ↪ List Bool) :
    CeqP enc ⊆ PolyCeqP enc := by
  intro A hA
  obtain ⟨f, hf, h, hh, hA⟩ := (mem_CeqP_iff_exists_SharpP_eq enc A).mp hA
  refine Set.mem_iUnion₂.mpr ⟨1, Nat.zero_lt_one, f, hf, fun p => h p.1,
    hh.comp (.fst enc encNat), fun a => ?_⟩
  rw [hA a]
  exact ⟨fun hfa => ⟨1, le_rfl, by dsimp only; omega, hfa⟩, fun ⟨_, _, _, hfa⟩ => hfa⟩

/-- Polynomial-target robustness of exact counting: `Poly-C=P = C=P`. -/
theorem polyCeqP_eq_ceqp (enc : α ↪ List Bool) :
    PolyCeqP enc = CeqP enc := by
  apply Set.Subset.antisymm ?_ (ceqp_subset_polyCeqP enc)
  refine Set.iUnion₂_subset fun c _ A hA => ?_
  obtain ⟨f, hf, h, hh, hA⟩ := hA
  let hShift : α × ℕ → ℤ := fun p => h (p.1, p.2 + 1)
  have hhShift : ComputableInPolyTime hShift (encPair enc encUnary) encIntBin :=
    polyTime_shift_unary_nat hh
  let r : α → ℕ := fun a => (enc a).length ^ c + c
  have hr : ComputableInPolyTime r enc encUnary :=
    (polyTime_polyBound c).comp (.encoding_length enc)
  let targets : α → List ℤ := indexedTargets hShift r
  have htargets : ComputableInPolyTime targets enc (encList encIntBin) :=
    polyTime_indexedTargets hhShift hr
  have hprod : (fun a => ((targets a).map (fun z => z - (f a : ℤ))).prod) ∈ GapP enc :=
    GapP.prod_sub_mem htargets (SharpP.natCast_mem_GapP hf)
  refine ⟨fun a => ((targets a).map (fun z => z - (f a : ℤ))).prod, hprod, fun a => ?_⟩
  rw [hA a, List.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi1, hir, hfi⟩
    dsimp only at hir
    refine List.mem_map.mpr ⟨h (a, i), ?_, sub_eq_zero.mpr hfi.symm⟩
    exact mem_indexedTargets ⟨i - 1, by dsimp only [r]; omega,
      by simp [hShift, Nat.sub_add_cancel hi1]⟩
  · intro hz
    obtain ⟨z, hzt, hzf⟩ := List.mem_map.mp hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hzt
    have hjr : j < r a := List.mem_range.mp hj
    dsimp only [r] at hjr
    exact ⟨j + 1, by omega, by dsimp only; omega, (sub_eq_zero.mp hzf).symm⟩

private def signedIndex (i : ℕ) : ℤ :=
  if i = 0 then 1 else if i % 2 = 0 then ((i / 2 : ℕ) : ℤ) else -(((i + 1) / 2 : ℕ) : ℤ)

private theorem signedIndex_ne_zero (i : ℕ) : signedIndex i ≠ 0 := by
  unfold signedIndex
  split_ifs <;> omega

-- Boundary check: the 1-based signed enumeration maps `1 ↦ -1` and `2 ↦ 1`, while index `0`
-- (excluded from the accepted range `1 ≤ i ≤ r n`) still maps to a nonzero integer.
private example : signedIndex 1 = -1 ∧ signedIndex 2 = 1 ∧ signedIndex 0 ≠ 0 :=
  ⟨rfl, rfl, signedIndex_ne_zero 0⟩

private theorem polyTime_signedIndex :
    ComputableInPolyTime (fun p : ℕ × ℕ => signedIndex p.2)
      (encPair encUnary encNat) encIntBin := by
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encNat) encNat :=
    .snd encUnary encNat
  have hzero : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0))
      (encPair encUnary encNat) encBool :=
    (ComputableInPolyTime.binary_le' h2 (.const 0)).of_enc_eq fun p => congrArg encBool (by simp)
  have heven : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 % 2 = 0))
      (encPair encUnary encNat) encBool := by
    have hbit := ComputableInPolyTime.binary_testBit h2 (.const 0)
    have hnot := ComputableInPolyTime.bool_not.comp hbit
    exact hnot.of_enc_eq fun p => congrArg encBool (by
      simp only [Function.comp_apply, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one p.2 with h | h <;> simp [h])
  have hhalf : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 / 2)
      (encPair encUnary encNat) encNat :=
    (ComputableInPolyTime.binary_shiftRight' h2 (.const 1)).of_enc_eq fun p =>
      congrArg encNat (by simp [Nat.shiftRight_eq_div_pow])
  have hhalf1 : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 + 1) / 2)
      (encPair encUnary encNat) encNat :=
    (ComputableInPolyTime.binary_shiftRight'
      (ComputableInPolyTime.binary_add' h2 (.const 1)) (.const 1)).of_enc_eq fun p =>
      congrArg encNat (by simp [Nat.shiftRight_eq_div_pow])
  have hpos : ComputableInPolyTime (fun p : ℕ × ℕ => ((p.2 / 2 : ℕ) : ℤ))
      (encPair encUnary encNat) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp hhalf
  have hneg : ComputableInPolyTime (fun p : ℕ × ℕ => -(((p.2 + 1) / 2 : ℕ) : ℤ))
      (encPair encUnary encNat) encIntBin :=
    ComputableInPolyTime.intBin_neg.comp (ComputableInPolyTime.intBin_natCast.comp hhalf1)
  exact (hzero.ite' (.const 1) (heven.ite' hpos hneg)).of_enc_eq fun p =>
    congrArg encIntBin (by simp [signedIndex])

private theorem poly_le_pow_add_strong (p : Polynomial ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, p.eval n + 1 ≤ n ^ c + c := by
  let d := max p.natDegree 1
  let K := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  let c := d + 2 * K + 2
  refine ⟨c, by omega, fun n => ?_⟩
  have hsum : p.eval n ≤ K * n ^ d + K := by
    rw [Polynomial.eval_eq_sum_range]
    rcases eq_or_ne n 0 with rfl | hn
    · calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * 0 ^ i
          ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i :=
            Finset.sum_le_sum fun i _ => by cases i <;> simp
        _ ≤ K * 0 ^ d + K := Nat.le_add_left _ _
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i
          ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ d :=
            Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hn1 ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans
                (le_max_left _ _)))
        _ = K * n ^ d := (Finset.sum_mul ..).symm
        _ ≤ K * n ^ d + K := Nat.le_add_right _ _
  rcases le_or_gt n 1 with hn | hn
  · interval_cases n
    · rw [zero_pow (by omega : d ≠ 0), mul_zero, zero_add] at hsum
      rw [zero_pow (by omega : c ≠ 0), zero_add]
      omega
    · simp only [one_pow, mul_one] at hsum ⊢
      omega
  · have hK_le : K ≤ n ^ (c - d) := by
      calc K ≤ c - d := by omega
        _ ≤ 2 ^ (c - d) := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ n ^ (c - d) := Nat.pow_le_pow_left hn _
    have hpow : K * n ^ d ≤ n ^ c := by
      calc K * n ^ d ≤ n ^ (c - d) * n ^ d := Nat.mul_le_mul_right _ hK_le
        _ = n ^ c := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    omega

private theorem coCeqP_subset_expLWPP (enc : α ↪ List Bool) :
    coCeqP enc ⊆ ExpLWPP enc := by
  intro A hA
  obtain ⟨g, hg, hAg⟩ := mem_coCeqP_iff_exists_GapP.mp hA
  obtain ⟨p, hp⟩ := GapP.exists_abs_le_two_pow hg
  obtain ⟨c, hc, hpc⟩ := poly_le_pow_add_strong p
  refine Set.mem_iUnion₂.mpr ⟨c, hc, g, hg, fun q => signedIndex q.2,
    polyTime_signedIndex, fun _ i => signedIndex_ne_zero i, fun a ha => ?_, fun a hna => ?_⟩
  · have hne : g a ≠ 0 := (hAg a).mp ha
    have habs : (g a).natAbs ≤ 2 ^ p.eval (enc a).length := by
      have h1 : ((g a).natAbs : ℤ) ≤ ((2 ^ p.eval (enc a).length : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat]
        exact hp a
      exact_mod_cast h1
    have hpow_le : 2 ^ (p.eval (enc a).length + 1) ≤ 2 ^ ((enc a).length ^ c + c) :=
      Nat.pow_le_pow_right (by norm_num) (hpc (enc a).length)
    by_cases hpos : 0 < g a
    · refine ⟨2 * (g a).natAbs, by omega, ?_, ?_⟩
      · calc 2 * (g a).natAbs ≤ 2 * 2 ^ p.eval (enc a).length := Nat.mul_le_mul_left 2 habs
          _ = 2 ^ (p.eval (enc a).length + 1) := by rw [pow_succ']
          _ ≤ 2 ^ ((enc a).length ^ c + c) := hpow_le
      · unfold signedIndex
        have h0 : 2 * (g a).natAbs ≠ 0 := by omega
        have hev : (2 * (g a).natAbs) % 2 = 0 := by omega
        simp only [h0, ↓reduceIte, hev]
        omega
    · refine ⟨2 * (g a).natAbs - 1, by omega, ?_, ?_⟩
      · calc 2 * (g a).natAbs - 1 ≤ 2 * (g a).natAbs := Nat.sub_le _ _
          _ ≤ 2 * 2 ^ p.eval (enc a).length := Nat.mul_le_mul_left 2 habs
          _ = 2 ^ (p.eval (enc a).length + 1) := by rw [pow_succ']
          _ ≤ 2 ^ ((enc a).length ^ c + c) := hpow_le
      · unfold signedIndex
        have h0 : 2 * (g a).natAbs - 1 ≠ 0 := by omega
        have hodd : (2 * (g a).natAbs - 1) % 2 ≠ 0 := by omega
        simp only [h0, ↓reduceIte, hodd]
        omega
  · by_contra hne
    exact hna ((hAg a).mpr hne)

/-- Equality `coC=P = Exp-LWPP` ([Hemaspaandra et al., Theorem 5.2][HemaspaandraEtAl2018]). -/
theorem coCeqP_eq_expLWPP (enc : α ↪ List Bool) :
    coCeqP enc = ExpLWPP enc :=
  Set.Subset.antisymm (coCeqP_subset_expLWPP enc)
    (Set.iUnion₂_subset fun c _ => indexedLWPP_subset_coCeqP (fun n => 2 ^ (n ^ c + c)) enc)

/-- Inclusion `NP ⊆ Exp-LWPP` ([Hemaspaandra et al., Corollary 5.3][HemaspaandraEtAl2018]). -/
theorem np_subset_expLWPP (enc : α ↪ List Bool) :
    NP enc ⊆ ExpLWPP enc :=
  NP_subset_coCeqP.trans (coCeqP_subset_expLWPP enc)

end Cslib.Complexity
