/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP
public import CslibFrontier.Computability.Complexity.Classes.QuasiP
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.Constructible.Space
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# Polylogarithmic space (`PolyL`) and separation from linear space and `PSPACE`

`Cslib.Complexity.PolyL enc` is the class of decision problems decidable in deterministic
polylogarithmic space, `⋃ k, DSPACE enc (fun n => Nat.log2 n ^ k)` [AroraBarak09]. It contains
`L = DSPACE (log₂ n)` (`L_subset_PolyL`) and is strictly contained in linear space `DSPACE id`
(`PolyL_ssubset_DSPACE_id`) and therefore in `PSPACE` (`PolyL_ssubset_PSPACE`).

The separation is witnessed by a single language: the space diagonal
`spaceDiagonal (fun n => 4 * (n + 1))` of
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space` lies in `DSPACE encBits id` and
outside `DSPACE encBits (fun n => Nat.log2 n ^ k)` for every `k`, since every polylogarithmic
bound `c * Nat.log2 n ^ k + c` is eventually dominated by `n + 1`.

## Main definitions

* `Cslib.Complexity.PolyL`: deterministic polylogarithmic space `⋃ k, DSPACE (log₂ n ^ k)`.

## Main results

* `Cslib.Complexity.mem_PolyL`: membership characterization.
* `Cslib.Complexity.DSPACE_log2_pow_subset_PolyL`, `Cslib.Complexity.L_subset_PolyL`:
  inclusions of `DSPACE (log₂ n ^ k)` and `L` into `PolyL`.
* `Cslib.Complexity.PolyL_subset_DSPACE_id`, `Cslib.Complexity.PolyL_subset_PSPACE`:
  `PolyL ⊆ DSPACE (n) ⊆ PSPACE`.
* `Cslib.Complexity.DSPACE_id_subset_E`: linear space is contained in `E`.
* `Cslib.Complexity.PolyL_subset_QP`, `Cslib.Complexity.PolyL_subset_NQuasiP`,
  `Cslib.Complexity.PolyL_subset_E`: `PolyL ⊆ QP ⊆ NQuasiP` and `PolyL ⊆ E`.
* `Cslib.Complexity.PolyL_ssubset_DSPACE_id`, `Cslib.Complexity.PolyL_ssubset_PSPACE`,
  `Cslib.Complexity.PolyL_ssubset_E`: strict inclusions `PolyL ⊂ DSPACE (n)`, `PolyL ⊂ PSPACE`,
  and `PolyL ⊂ E` on bit strings.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Filter Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- **Polylogarithmic deterministic space (`PolyL`)**: the union of `DSPACE enc (log₂ n ^ k)` over
all exponents `k : ℕ` [AroraBarak09]. -/
def PolyL (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, DSPACE enc fun n => Nat.log2 n ^ k

/-- Membership in `PolyL`: decidable in deterministic space `O(log₂ n ^ k)` for some `k`. -/
theorem mem_PolyL {A : Set α} :
    A ∈ PolyL enc ↔ ∃ k : ℕ, A ∈ DSPACE enc fun n => Nat.log2 n ^ k :=
  Set.mem_iUnion

/-- Every polylogarithmic space class `DSPACE (log₂ n ^ k)` lies in `PolyL`. -/
theorem DSPACE_log2_pow_subset_PolyL (k : ℕ) :
    DSPACE enc (fun n => Nat.log2 n ^ k) ⊆ PolyL enc :=
  Set.subset_iUnion (fun k => DSPACE enc fun n => Nat.log2 n ^ k) k

/-- **`L ⊆ PolyL`**: deterministic logarithmic space is the `k = 1` level of `PolyL`. -/
theorem L_subset_PolyL : L enc ⊆ PolyL enc := fun _ hA =>
  DSPACE_log2_pow_subset_PolyL 1 (by simpa only [pow_one] using mem_L_iff_mem_DSPACE.mp hA)

/-- Every polylogarithmic function `c * Nat.log2 n ^ k + c` is eventually at most `n + 1`. -/
private theorem eventually_mul_log2_pow_add_le_succ (k c : ℕ) :
    ∀ᶠ n in atTop, c * Nat.log2 n ^ k + c ≤ n + 1 := by
  filter_upwards [(Nat.tendsto_log_atTop one_lt_two).eventually
      (Nat.eventually_mul_pow_le_pow (2 * c + 1) k one_lt_two),
    eventually_ge_atTop (max 1 (2 * c))] with n hmul hn
  have hle : (2 * c + 1) * Nat.log 2 n ^ k ≤ n :=
    hmul.trans (Nat.pow_log_le_self 2 (by omega))
  rw [Nat.log2_eq_log_two]
  rcases Nat.eq_zero_or_pos (Nat.log 2 n ^ k) with h0 | hpos
  · rw [h0]; omega
  · nlinarith

/-- **`PolyL ⊆ DSPACE (n)`**: every polylogarithmic space bound is eventually linear. -/
theorem PolyL_subset_DSPACE_id : PolyL enc ⊆ DSPACE enc id := by
  rintro A hA
  obtain ⟨k, hk⟩ := mem_PolyL.mp hA
  refine DSPACE_mono_of_eventually_le (s₁ := fun n => Nat.log2 n ^ k) (s₂ := id) ?_ hk
  filter_upwards [eventually_mul_log2_pow_add_le_succ k 1, eventually_ge_atTop 1] with n hn _
  simp only [id_eq, one_mul] at hn ⊢
  omega

/-- **`PolyL ⊆ PSPACE`**: polylogarithmic space is contained in polynomial space. -/
theorem PolyL_subset_PSPACE : PolyL enc ⊆ PSPACE enc :=
  PolyL_subset_DSPACE_id.trans (DSPACE_subset_PSPACE (by fun_prop))

/-- **`PolyL ⊂ DSPACE (n)`**: the linear-space diagonal language
`spaceDiagonal (fun n => 4 * (n + 1))` lies in linear space `DSPACE id` and outside
`DSPACE (log₂ n ^ k)` for every `k`. -/
theorem PolyL_ssubset_DSPACE_id : PolyL encBits ⊂ DSPACE encBits id := by
  refine (Set.ssubset_iff_of_subset PolyL_subset_DSPACE_id).mpr ?_
  let G : ℕ → ℕ := fun n => 4 * (n + 1)
  have hG1 : SpaceConstructible (fun n => n + 1) := by
    simpa only [pow_one] using spaceConstructible_succ_pow 1
  have hG : SpaceConstructible G := SpaceConstructible.const_mul hG1 4
  refine ⟨{x | spaceDiagonal G x = true}, ?_, ?_⟩
  · have hmem : {x | spaceDiagonal G x = true} ∈ DSPACE encBits G :=
      setOf_spaceDiagonal_mem_DSPACE hG fun n =>
        (Nat.log2_le_self n).trans (by dsimp only [G]; omega)
    exact DSPACE_mono_of_le_mul_add (C := 4) (fun n => by dsimp only [G, id_eq]; omega) hmem
  · intro hPoly
    obtain ⟨k, hk⟩ := mem_PolyL.mp hPoly
    exact setOf_spaceDiagonal_notMem_DSPACE
      (fun n => by dsimp only [G]; have := Nat.log2_le_self n; omega)
      (fun c => (eventually_mul_log2_pow_add_le_succ k c).mono fun n hn => by
        dsimp only [G]; omega)
      hk

/-- **`DSPACE (n) ⊆ E`**: linear space is contained in deterministic linear exponential time by
configuration counting (`Cslib.Complexity.exists_mem_DTIME_of_mem_DSPACE`) [AroraBarak09]. -/
theorem DSPACE_id_subset_E : DSPACE enc id ⊆ E enc := by
  intro A hA
  obtain ⟨c, hc⟩ := exists_mem_DTIME_of_mem_DSPACE hA
  refine mem_E_iff.mpr ⟨c + 2, DTIME_mono_of_eventually_le ?_ hc⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h1 : n + 2 ≤ 2 ^ (2 * n) := by
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
    rw [two_mul, pow_add]
    nlinarith
  calc (n + 2) * 2 ^ (c * n)
      ≤ 2 ^ (2 * n) * 2 ^ (c * n) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ ((c + 2) * n) := by rw [← pow_add]; congr 1; ring

/-- **`PolyL ⊆ E`**: deterministic polylogarithmic space is contained in deterministic linear
exponential time `E`, via `PolyL ⊆ DSPACE (n) ⊆ E`. -/
theorem PolyL_subset_E : PolyL enc ⊆ E enc :=
  PolyL_subset_DSPACE_id.trans DSPACE_id_subset_E

/-- **`PolyL ⊂ PSPACE`**: deterministic polylogarithmic space is strictly contained in
polynomial space. -/
theorem PolyL_ssubset_PSPACE : PolyL encBits ⊂ PSPACE encBits :=
  PolyL_ssubset_DSPACE_id.trans_subset (DSPACE_subset_PSPACE (by fun_prop))

/-- **`PolyL ⊂ E`**: deterministic polylogarithmic space is strictly contained in deterministic
linear exponential time `E`, via `PolyL ⊂ DSPACE (n) ⊆ E` [AroraBarak09]. -/
theorem PolyL_ssubset_E : PolyL encBits ⊂ E encBits :=
  PolyL_ssubset_DSPACE_id.trans_subset DSPACE_id_subset_E

/-- **`PolyL ⊆ QP`**: deterministic polylogarithmic space is contained in deterministic
quasi-polynomial time, by configuration counting (`Cslib.Complexity.exists_mem_DTIME_of_mem_DSPACE`)
[AroraBarak09]. -/
theorem PolyL_subset_QP : PolyL enc ⊆ QP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_PolyL.mp hA
  obtain ⟨c, hc⟩ := exists_mem_DTIME_of_mem_DSPACE hk
  refine mem_QP_iff.mpr ⟨k + 2, DTIME_mono_of_eventually_le ?_ hc⟩
  filter_upwards [eventually_ge_atTop (2 ^ (c + 2))] with n hn
  set L := Nat.log 2 n + 1
  have hL_ge : c + 2 ≤ L := (Nat.le_log_of_pow_le one_lt_two hn).trans (Nat.le_succ _)
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have h1 : n + 2 ≤ 2 ^ (L + 1) := by
    have hlt : n < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
    rw [pow_succ']
    omega
  have h2 : c * Nat.log2 n ^ k ≤ c * L ^ k := by
    rw [Nat.log2_eq_log_two]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_succ _) k)
  have h3 : L + 1 + c * L ^ k ≤ L ^ (k + 2) := by
    have h1p : 1 ≤ L ^ (k + 1) := Nat.one_le_pow _ _ hL1
    have hLp : L ≤ L ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) L
    have hkp : L ^ k ≤ L ^ (k + 1) := Nat.pow_le_pow_right hL1 (Nat.le_succ k)
    have hmul : (c + 2) * L ^ (k + 1) ≤ L * L ^ (k + 1) := Nat.mul_le_mul_right _ hL_ge
    rw [pow_succ']
    nlinarith
  calc (n + 2) * 2 ^ (c * Nat.log2 n ^ k)
      ≤ 2 ^ (L + 1) * 2 ^ (c * L ^ k) := Nat.mul_le_mul h1 (Nat.pow_le_pow_right two_pos h2)
    _ = 2 ^ (L + 1 + c * L ^ k) := (pow_add ..).symm
    _ ≤ 2 ^ L ^ (k + 2) := Nat.pow_le_pow_right two_pos h3

/-- **`PolyL ⊆ NQuasiP`**: deterministic polylogarithmic space is contained in nondeterministic
quasi-polynomial time via `PolyL ⊆ QP ⊆ NQuasiP`. -/
theorem PolyL_subset_NQuasiP : PolyL enc ⊆ NQuasiP enc :=
  PolyL_subset_QP.trans QP_subset_NQuasiP

end Cslib.Complexity
