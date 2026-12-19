/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NWDesign
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Tactic.PolyTime

/-!
# Executable Bertrand-postulate prime finder for Nisan–Wigderson designs

Provides the executable trial-division search `Cslib.Circuits.Arithmetic.execDesignPrime`, its
exact equality with `Cslib.Circuits.Arithmetic.designPrime`, and its unary polynomial-time
certificate on multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`).

The search imports the design parameters from `NWDesign`. Clients can use the executable
search and its time bound without importing the circuit separation in `UniformKI`.

## Main definitions

* `Cslib.Circuits.Arithmetic.execDesignPrime`: executable bounded search for the least prime
  strictly greater than `m`, bounded by Bertrand's postulate `2 * (m + 1)`.

## Main results

* `Cslib.Circuits.Arithmetic.execDesignPrime_eq`: `execDesignPrime m = designPrime m`.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_execDesignPrime`: `execDesignPrime` is
  computable in polynomial time on unary naturals (`encUnary → encUnary`).
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing Turing.MultiTapeTM

/-- Executable search for the least prime strictly greater than `m`, bounded by Bertrand's
postulate `2 * (m + 1)`. -/
@[expose] def execDesignPrime (m : ℕ) : ℕ :=
  ((List.range (2 * (m + 1) + 1)).find? fun p => decide (m < p) && decide p.Prime).getD 0

/-- `execDesignPrime m` equals the canonical `designPrime m`. -/
theorem execDesignPrime_eq (m : ℕ) : execDesignPrime m = designPrime m := by
  unfold execDesignPrime
  have hmem : designPrime m ∈ List.range (2 * (m + 1) + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (designPrime_le m))
  have hpred : (decide (m < designPrime m) && decide (designPrime m).Prime) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lt_designPrime m, designPrime_prime m⟩
  cases hfind : (List.range (2 * (m + 1) + 1)).find?
      (fun p => decide (m < p) && decide p.Prime) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind (designPrime m) hmem
    exact False.elim (hnone hpred)
  | some q =>
    simp only [Option.getD_some]
    have hq_pred := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq_pred
    obtain ⟨hq_gt, hq_prime⟩ := hq_pred
    apply le_antisymm
    · by_contra hgt
      have hlt : designPrime m < q := Nat.lt_of_not_ge hgt
      obtain ⟨_, l₁, l₂, happ, hnone⟩ := List.find?_eq_some_iff_append.mp hfind
      have hd_mem : designPrime m ∈ l₁ := by
        have h1 : designPrime m ∈ l₁ ++ q :: l₂ := happ ▸ hmem
        rcases List.mem_append.mp h1 with hl₁ | hqr
        · exact hl₁
        · exfalso
          rcases List.mem_cons.mp hqr with rfl | hl₂
          · exact lt_irrefl _ hlt
          · have hnd : (l₁ ++ q :: l₂).Pairwise (· < ·) := happ ▸ List.pairwise_lt_range
            have hcons : (q :: l₂).Pairwise (· < ·) := (List.pairwise_append.mp hnd).right.left
            have hq_lt : ∀ y ∈ l₂, q < y := (List.pairwise_cons.mp hcons).left
            exact lt_asymm hlt (hq_lt _ hl₂)
      have hfalse := hnone (designPrime m) hd_mem
      simp only [hpred, Bool.not_true, Bool.false_eq_true] at hfalse
    · exact designPrime_le_of_prime hq_prime hq_gt

/-- `execDesignPrime` is computable in polynomial time on unary naturals. -/
@[fun_prop]
theorem computableInPolyTime_execDesignPrime :
    ComputableInPolyTime execDesignPrime encUnary encUnary := by
  have _ : ComputableInPolyTime (fun q : ℕ × ℕ => decide q.2.Prime)
      (encProd encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_decide_prime.comp (by polytime)
  polytime [execDesignPrime]

end Cslib.Circuits.Arithmetic
