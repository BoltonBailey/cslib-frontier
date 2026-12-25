/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.Padding
import CslibFrontier.Computability.Complexity.Classes.HardTable
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime

/-!
# Unconditional exponential circuit lower bound in `EXPSPACE`

This module constructs an explicit language `Cslib.Complexity.shannonHardLanguage` in
`EXPSPACE encBits` whose `n`-bit slices require more than `2 ^ n / (n + 1)` De Morgan gates for
all sufficiently large `n` (`Cslib.Complexity.eventually_shannon_lt_complexity_slice`), and hence
separates `EXPSPACE` from `P/poly` (`Cslib.Complexity.not_EXPSPACE_subset_PPolyOn`)
[Shannon1949], [Kannan1982], [AroraBarak09].

At input length `n`, `shannonHardLanguage` evaluates the lexicographically first truth table
`T : List Bool` of length `2 ^ n` (least as a MSB-first binary value `BitString.binaryValue T`)
whose De Morgan circuit complexity exceeds `2 ^ n / (n + 1)`. On padded pairs `(x, N)` encoded by
`qPadInEnc` (`encProd encBits encUnary`, with `N` in unary), recognizing the truth-table value at
threshold `N / (x.length + 1)` lies in `PSPACE` (`paddedFirstHardLanguage_mem_PSPACE`), and
substituting `N = 2 ^ x.length` via `setOf_mem_EXPSPACE_of_mem_PSPACE_pad` places
`shannonHardLanguage` in `DSPACE (2 ^ O(n)) ⊆ EXPSPACE`.

## Main definitions

* `Cslib.Complexity.shannonHardLanguage`: the language in `EXPSPACE encBits` choosing the
  lexicographically least truth table at each length `n` exceeding `2 ^ n / (n + 1)` gates.

## Main results

* `Cslib.Complexity.shannonHardLanguage_mem_EXPSPACE`: `shannonHardLanguage ∈ EXPSPACE encBits`.
* `Cslib.Complexity.eventually_shannon_lt_complexity_slice`: for all sufficiently large `n`,
  `2 ^ n / (n + 1) < complexity interpretation (single (shannonHardLanguage.slice n))`.
* `Cslib.Complexity.shannonHardLanguage_notMem_SIZE_poly`: `shannonHardLanguage ∉ SIZE (c (n+1)^k)`
  for all `c k : ℕ`.
* `Cslib.Complexity.not_EXPSPACE_subset_PPolyOn`: `¬ EXPSPACE encBits ⊆ PPolyOn encBits`.

## References

* [C. E. Shannon, *The Synthesis of Two-Terminal Switching Circuits*][Shannon1949]
* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*][Kannan1982]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean _root_.Turing.MultiTapeTM Filter

/-! ### Shannon-hard truth tables -/

private def IsShannonHard (n N : ℕ) (T : List Bool) : Prop :=
  T.length = N ∧
    N / (n + 1) < complexity interpretation (single (MCSP.tableFunction n T))

/-- **The Shannon-hard `EXPSPACE` language**: at each input length `n`, evaluates on `x` the
lexicographically first truth table of length `2 ^ n` whose De Morgan circuit complexity exceeds
`2 ^ n / (n + 1)` (empty on lengths where no such table exists). -/
def shannonHardLanguage : Language Bool :=
  {x | ∃ T, IsFirstHardTable (IsShannonHard x.length (2 ^ x.length)) T ∧
    MCSP.tableValue T x = true}

/-- **`shannonHardLanguage` lies in `EXPSPACE encBits`.** -/
theorem shannonHardLanguage_mem_EXPSPACE :
    (shannonHardLanguage : Set (List Bool)) ∈ EXPSPACE encBits := by
  have hPSPACE := paddedFirstHardLanguage_mem_PSPACE
    (arity := id) (thresh := fun n N => N / (n + 1)) (Hard := IsShannonHard)
    (ver := MCSP.tableVerifier)
    ComputableInPolyTime.length_bits
    (by polytime)
    MCSP.computableInPolyTime_tableVerifier
    (fun _ _ _ h => h.1)
    (fun _ _ _ hlen hV hH =>
      absurd (MCSP.complexity_le_of_tableVerifier hlen hV) (not_le.2 hH.2))
    (fun x T hlen hnot => by
      have heasy : complexity interpretation (single (MCSP.tableFunction x.length T)) ≤
          2 ^ x.length / (x.length + 1) :=
        not_lt.1 fun h => hnot ⟨hlen, h⟩
      obtain ⟨u, hu, hV⟩ := MCSP.exists_tableVerifier_append hlen heasy
      exact ⟨u, hu.trans_le (certLength_budget_le_qPadLen id x), hV⟩)
  have hmem := setOf_mem_EXPSPACE_of_mem_PSPACE_pad hPSPACE ComputableInPolyTime.length_bits
  simp only [id_eq, Set.mem_ofPred_eq, true_and, List.take_length] at hmem
  exact hmem

/-! ### Exponential circuit lower bound and `EXPSPACE ⊄ P/poly` -/

/-- For all sufficiently large `n`, the `n`-bit slice of `shannonHardLanguage` requires more than
`2 ^ n / (n + 1)` De Morgan gates. -/
theorem eventually_shannon_lt_complexity_slice :
    ∀ᶠ n in atTop,
      2 ^ n / (n + 1) < complexity interpretation (single (shannonHardLanguage.slice n)) := by
  obtain ⟨M₀, hM₀⟩ := exists_shannonHard_div_of_ge (c := 1) le_rfl
  filter_upwards [eventually_ge_atTop M₀] with n hn
  obtain ⟨T, hT⟩ := exists_isFirstHardTable (Hard := IsShannonHard n (2 ^ n))
    (by simpa [IsShannonHard] using hM₀ n hn)
  have hslice : shannonHardLanguage.slice n = MCSP.tableFunction n T :=
    funext (slice_firstHardTableLanguage (proj := id)
      (Hard := fun m => IsShannonHard m (2 ^ m)) (fun _ => Iff.rfl) (fun _ h => h.1) hT)
  rw [hslice]
  exact hT.1.2

/-- `shannonHardLanguage` escapes `SIZE (fun n => c * (n + 1) ^ k)` for every `c` and `k`. -/
theorem shannonHardLanguage_notMem_SIZE_poly (c k : ℕ) :
    shannonHardLanguage ∉ SIZE fun n => c * (n + 1) ^ k := by
  intro hSIZE
  have hpoly : PolynomiallyBounded (fun n => (c + 1) * (n + 1) ^ (k + 1)) := by fun_prop
  obtain ⟨n, hhard, hdom⟩ :=
    (eventually_shannon_lt_complexity_slice.and hpoly.eventually_lt_two_pow).exists
  have hle : complexity interpretation (single (shannonHardLanguage.slice n)) ≤ c * (n + 1) ^ k :=
    hSIZE n
  have hmul : c * (n + 1) ^ k * (n + 1) < 2 ^ n := by
    calc c * (n + 1) ^ k * (n + 1) = c * (n + 1) ^ (k + 1) := by ring
      _ ≤ (c + 1) * (n + 1) ^ (k + 1) := Nat.mul_le_mul_right _ (Nat.le_succ c)
      _ < 2 ^ n := hdom
  have hdiv : c * (n + 1) ^ k ≤ 2 ^ n / (n + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr hmul.le
  exact absurd (hle.trans hdiv) (not_le.mpr hhard)

/-- **`EXPSPACE ⊄ P/poly`**: `shannonHardLanguage` lies in `EXPSPACE encBits` but not in
`PPolyOn encBits`. -/
theorem not_EXPSPACE_subset_PPolyOn : ¬ EXPSPACE encBits ⊆ PPolyOn encBits := by
  intro hsub
  have hP : shannonHardLanguage ∈ PPoly :=
    mem_PPolyOn_encBits_iff.mp (hsub shannonHardLanguage_mem_EXPSPACE)
  obtain ⟨k, hk⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hP
  exact shannonHardLanguage_notMem_SIZE_poly k k hk

end Cslib.Complexity
