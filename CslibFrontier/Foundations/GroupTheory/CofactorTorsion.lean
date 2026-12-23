/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Cofactor-Group Torsion Characterization

Provides the elementary group-theoretic characterization of a subgroup whose index is coprime to
its cardinality: in an additive commutative group `E` of cardinality `h * q` with `q ≠ 0` and
`Nat.Coprime h q`, any subgroup `H ≤ E` of cardinality `q` coincides with the `q`-torsion subgroup
(`P ∈ H ↔ q • P = 0`).

Shared by cofactor-curve formalizations such as `CslibFrontier.Crypto.Primitives.Curves.Ed25519`
(`h = 8`, `q = ell25519`) and `CslibFrontier.Crypto.Protocols.ECVRF.Security`.

## Main results

* `Cslib.GroupTheory.mem_iff_nsmul_eq_zero_of_coprime_index`: exact `q`-torsion membership
  characterization `P ∈ H ↔ q • P = 0` for a subgroup `H ≤ E` of cardinality `q` inside a group
  `E` of cardinality `h * q` with `Nat.Coprime h q`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.GroupTheory

/-- In an additive commutative group `E` of cardinality `h * q` with `q ≠ 0` and
`Nat.Coprime h q`, any subgroup `H ≤ E` of cardinality `q` coincides with the `q`-torsion
subgroup: `P ∈ H ↔ q • P = 0`. -/
theorem mem_iff_nsmul_eq_zero_of_coprime_index {E : Type*} [AddCommGroup E]
    (H : AddSubgroup E) {h q : ℕ} (hq : q ≠ 0) (hcardE : Nat.card E = h * q)
    (hcardH : Nat.card H = q) (hcop : Nat.Coprime h q) (P : E) :
    P ∈ H ↔ q • P = 0 := by
  constructor
  · intro hP
    have hqH : q • (⟨P, hP⟩ : H) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (hcardH ▸ addOrderOf_dvd_natCard (⟨P, hP⟩ : H))
    simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using congrArg Subtype.val hqH
  · intro hqP
    have hmul : q * H.index = q * h := by
      calc q * H.index = Nat.card H * H.index := by rw [hcardH]
        _ = Nat.card E := AddSubgroup.card_mul_index H
        _ = q * h := by rw [hcardE, mul_comm]
    have hcardQ : Nat.card (E ⧸ H) = h := by
      rw [← AddSubgroup.index_eq_card]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) hmul
    let qP : E ⧸ H := QuotientAddGroup.mk' H P
    have hdiv_q : addOrderOf qP ∣ q :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [← map_nsmul, hqP, map_zero])
    have hdiv_h : addOrderOf qP ∣ h := hcardQ ▸ addOrderOf_dvd_natCard qP
    have hord1 : addOrderOf qP ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdiv_h hdiv_q
    have hzero : qP = 0 := by simpa only [one_nsmul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp hord1
    exact (QuotientAddGroup.eq_zero_iff P).mp hzero

end Cslib.GroupTheory
