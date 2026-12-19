/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

/-!
# Tests for Banach–CBS, MacNeille Completion, Cantor Normal Form, and Goodstein

Concrete non-vacuous finite witnesses (zero `native_decide`, zero `noncomputable`, zero `Real`,
zero `Complex`), direct computable `decide` checks exercising all `@[expose]` recursive definitions
from a plain `import` client, and choice-free `#print axioms` guards on constructive theorems in
`Cslib.Order.KnasterTarskiAndGoodstein`.
-/

namespace
  CslibFrontierTests.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein

open Cslib.Order.KnasterTarskiAndGoodstein

/-! ### 1. Banach–CBS via Mathlib `OrderHom.lfp` & Computable Finite CBS -/

private def testCyclicFin3 (i : Fin 3) : Fin 3 :=
  ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

example :
    ∃ (hf : Function.Injective (id : Fin 3 → Fin 3)) (hg : Function.Injective testCyclicFin3),
      (∃ h : Fin 3 → Fin 3, Function.Bijective h ∧
        (∀ x, x ∈ banachPartSet id testCyclicFin3 → h x = x) ∧
        (∀ x, x ∉ banachPartSet id testCyclicFin3 → testCyclicFin3 (h x) = x)) ∧
      (∀ i : Fin 3,
        cantorBernsteinFinEquiv hf hg i = i ∨
          testCyclicFin3 (cantorBernsteinFinEquiv hf hg i) = i) ∧
      Function.Bijective (cantorBernsteinFinEquiv hf hg) ∧
      banachSetOrderHom (id : Fin 3 → Fin 3) testCyclicFin3 (banachPartSet id testCyclicFin3) =
        banachPartSet id testCyclicFin3 := by
  have hf : Function.Injective (id : Fin 3 → Fin 3) := Function.injective_id
  have hg : Function.Injective testCyclicFin3 := by decide
  have _ := banach_set_decomposition (id : Fin 3 → Fin 3) testCyclicFin3
  exact ⟨hf, hg, cantor_bernstein_schroeder_of_knasterTarski hf hg,
    cantorBernsteinFinEquiv_spec hf hg, (cantorBernsteinFinEquiv hf hg).bijective,
    OrderHom.map_lfp (banachSetOrderHom id testCyclicFin3)⟩

/-! ### 2. Concrete Witnesses for Dedekind–MacNeille Normal-Cut Completion -/

private def boolToSetUnit : Bool → Set Unit
  | false => ∅
  | true => Set.univ

example :
    IsMacNeilleCompletion boolToSetUnit ∧
      (∃! Φ : MacNeilleCut Bool ≃o Set Unit,
        ∀ b : Bool, Φ (macNeillePrincipal b) = boolToSetUnit b) ∧
      macNeillePrincipal false < macNeillePrincipal true ∧
      sSup (macNeillePrincipal '' ({false, true} : Set Bool)) = macNeillePrincipal true ∧
      sInf (macNeillePrincipal '' ({false, true} : Set Bool)) = macNeillePrincipal false ∧
      macNeillePrincipal true = sSup (macNeillePrincipal '' (macNeillePrincipal true).lower) ∧
      macNeillePrincipal false = sInf (macNeillePrincipal '' (macNeillePrincipal false).upper) := by
  have he : IsMacNeilleCompletion boolToSetUnit :=
    ⟨fun x y => by
      cases x <;> cases y
      · exact ⟨fun _ => le_rfl, fun _ => Set.Subset.rfl⟩
      · exact ⟨fun _ => Bool.false_le true, fun _ => Set.empty_subset _⟩
      · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
        exfalso
        exact h (Set.mem_univ ())
      · exact ⟨fun _ => le_rfl, fun _ => Set.Subset.rfl⟩,
     fun z => by
      refine Set.Subset.antisymm (fun u hu => ?_) (sSup_le ?_)
      · cases u
        have ht_sub : true ∈ {x : Bool | boolToSetUnit x ≤ z} := fun v _ => by
          cases v
          exact hu
        exact le_sSup (Set.mem_image_of_mem boolToSetUnit ht_sub) (Set.mem_univ ())
      · rintro _ ⟨_, hb, rfl⟩
        exact hb,
     fun z => by
      refine Set.Subset.antisymm (le_sInf ?_) (fun u hu => ?_)
      · rintro _ ⟨_, hb, rfl⟩
        exact hb
      · by_cases hz : () ∈ z
        · cases u
          exact hz
        · exfalso
          have hemp : false ∈ {x : Bool | z ≤ boolToSetUnit x} := fun v hv => by
            cases v
            exact absurd hv hz
          exact sInf_le (Set.mem_image_of_mem boolToSetUnit hemp) hu⟩
  have hcomm_f : macNeilleUniversalOrderIso boolToSetUnit he (macNeillePrincipal false) = ∅ :=
    macNeilleUniversalOrderIso_principal boolToSetUnit he false
  have _ := hcomm_f
  have hlub : IsLUB ({false, true} : Set Bool) true :=
    ⟨fun b _ => Bool.le_true b,
     fun _ hu => hu (Set.mem_insert_of_mem false (Set.mem_singleton true))⟩
  have hglb : IsGLB ({false, true} : Set Bool) false :=
    ⟨fun b _ => Bool.false_le b, fun _ hl => hl (Set.mem_insert false {true})⟩
  refine ⟨he, (isMacNeilleCompletion_iff_existsUnique_orderIso boolToSetUnit).mp he, ?_,
    macNeillePrincipal_sSup_of_isLUB hlub, macNeillePrincipal_sInf_of_isGLB hglb,
    macNeilleCut_eq_sSup_lower (macNeillePrincipal true),
    macNeilleCut_eq_sInf_upper (macNeillePrincipal false)⟩
  exact lt_of_le_not_ge ((macNeillePrincipal_le_iff false true).mpr (Bool.false_le true)) fun hge =>
    Bool.false_ne_true
      (le_antisymm (Bool.false_le true) ((macNeillePrincipal_le_iff true false).mp hge))

/-! ### 3. Direct Computable Evaluation & Witnesses for Cantor Normal Form & Gentzen WF -/

/-- Direct `decide` evaluation of exposed computable `cnfLt`, `isCantorNormalBool`, `cnfOfNat`,
`cnfAdd`, `cnfMul`, and `cnfNatAdd` (including non-commutativity vs Hessenberg commutativity). -/
example :
    isCantorNormalBool .zero = true ∧
      isCantorNormalBool (cnfOfNat 3) = true ∧
      isCantorNormalBool cnfOmega = true ∧
      cnfLt .zero (cnfOfNat 1) = true ∧
      cnfLt (cnfOfNat 1) cnfOmega = true ∧
      cnfAdd (cnfOfNat 1) cnfOmega = cnfOmega ∧
      cnfAdd cnfOmega (cnfOfNat 1) ≠ cnfOmega ∧
      cnfLt cnfOmega (cnfAdd cnfOmega (cnfOfNat 1)) = true ∧
      cnfMul (cnfOfNat 2) cnfOmega = cnfOmega ∧
      cnfMul cnfOmega (cnfOfNat 2) = cnfAdd cnfOmega cnfOmega ∧
      cnfMul cnfOmega (cnfOfNat 2) ≠ cnfOmega ∧
      cnfNatAdd (cnfOfNat 1) cnfOmega = cnfAdd cnfOmega (cnfOfNat 1) := by
  decide

example :
    let z0 : NormalCNF := ⟨.zero, by decide⟩
    let z1 : NormalCNF := ⟨cnfOfNat 1, isCantorNormal_cnfOfNat 1⟩
    let zw : NormalCNF := ⟨cnfOmega, isCantorNormal_cnfOfNat 1⟩
    z0 < z1 ∧ z1 < zw ∧
      cnfNatAdd (cnfOfNat 1) cnfOmega = cnfNatAdd cnfOmega (cnfOfNat 1) ∧
      cnfLt (cnfNatAdd cnfOmega (cnfOfNat 1)) (cnfNatAdd cnfOmega cnfOmega) = true ∧
      cnfLt (cnfNatAdd (cnfOfNat 1) cnfOmega) (cnfNatAdd cnfOmega cnfOmega) = true ∧
      omegaPow (cnfAdd (cnfOfNat 1) (cnfOfNat 2)) =
        cnfMul (omegaPow (cnfOfNat 1)) (omegaPow (cnfOfNat 2)) ∧
      Acc CNFOrdLt (omegaPow cnfOmega) := by
  intro z0 z1 zw
  have hn1 : IsCantorNormal (cnfOfNat 1) := isCantorNormal_cnfOfNat 1
  have hnw : IsCantorNormal cnfOmega := hn1
  have hlt1w : cnfLt (cnfOfNat 1) cnfOmega = true := by decide
  exact ⟨by decide, by decide,
    cnfNatAdd_comm (cnfOfNat 1) cnfOmega hn1 hnw,
    cnfLt_cnfNatAdd_right cnfOmega (cnfOfNat 1) cnfOmega hlt1w,
    cnfLt_cnfNatAdd_left hnw hn1 hnw hlt1w,
    omegaPow_cnfAdd (cnfOfNat 1) (cnfOfNat 2),
    gentzen_acc_omegaPow (wellFounded_cnfOrdLt.apply cnfOmega)⟩

/-! ### 4. Direct Computable Goodstein Evaluation, Stopping Times, and Growth Witnesses -/

/-- Direct `decide` evaluation of exposed computable `evalHBase`, `isHereditaryBaseBool`,
`toHereditaryBase`, `hereditaryBump`, `hereditaryToCNF`, and `goodsteinSeq` on `m = 0..4`. -/
example :
    evalHBase 2 (toHereditaryBase 2 4) = 4 ∧
      isHereditaryBaseBool 2 (toHereditaryBase 2 4) = true ∧
      hereditaryBump 2 3 4 = 27 ∧
      hereditaryToCNF 2 2 = cnfOmega ∧
      goodsteinSeq 0 0 = 0 ∧
      goodsteinSeq 1 0 = 1 ∧ goodsteinSeq 1 1 = 0 ∧
      goodsteinSeq 2 2 = 1 ∧ goodsteinSeq 2 3 = 0 ∧
      goodsteinSeq 3 4 = 1 ∧ goodsteinSeq 3 5 = 0 ∧
      goodsteinSeq 4 1 = 26 := by
  decide

/-- Exact Goodstein stopping times `K = 0, 1, 3, 5` for `m = 0, 1, 2, 3`, unique termination for
`m = 4`, quadratic lower bound at `k = 10`, and `G_4(21) = 1058`, `G_4(22) = 1151`. -/
theorem goodstein_exact_stopping_times_and_growth_witnesses :
    (∃! t : HBaseTree, IsHereditaryBase 2 t ∧ evalHBase 2 t = 4) ∧
      CNFOrdLt (hereditaryToCNF 3 (hereditaryBump 2 3 4 - 1)) (hereditaryToCNF 2 4) ∧
      (∀ K : ℕ, (goodsteinSeq 0 K = 0 ∧ (∀ j < K, 1 ≤ goodsteinSeq 0 j) ∧
        ∀ j, K ≤ j → goodsteinSeq 0 j = 0) → K = 0) ∧
      (∀ K : ℕ, (goodsteinSeq 1 K = 0 ∧ (∀ j < K, 1 ≤ goodsteinSeq 1 j) ∧
        ∀ j, K ≤ j → goodsteinSeq 1 j = 0) → K = 1) ∧
      (∀ K : ℕ, (goodsteinSeq 2 K = 0 ∧ (∀ j < K, 1 ≤ goodsteinSeq 2 j) ∧
        ∀ j, K ≤ j → goodsteinSeq 2 j = 0) → K = 3) ∧
      (∀ K : ℕ, (goodsteinSeq 3 K = 0 ∧ (∀ j < K, 1 ≤ goodsteinSeq 3 j) ∧
        ∀ j, K ≤ j → goodsteinSeq 3 j = 0) → K = 5) ∧
      (∃! K : ℕ, goodsteinSeq 4 K = 0 ∧ (∀ j < K, 1 ≤ goodsteinSeq 4 j) ∧
        ∀ j, K ≤ j → goodsteinSeq 4 j = 0) ∧
      2 * (10 + 2) ^ 2 ≤ goodsteinSeq 4 10 ∧
      goodsteinSeq 4 21 = 1058 ∧
      goodsteinSeq 4 22 = 1151 := by
  refine ⟨existsUnique_hereditaryBase (b := 2) (by decide) 4,
    hereditaryToCNF_goodstein_step_lt (b := 2) (by decide) (n := 4) (by decide),
    fun K ⟨_, hpos, _⟩ => by
      by_contra hne
      have h0 : 1 ≤ goodsteinSeq 0 0 := hpos 0 (by omega)
      have hz : goodsteinSeq 0 0 = 0 := by decide
      omega,
    fun K ⟨_, hpos, hafter⟩ => by
      have h10 : goodsteinSeq 1 0 = 1 := by decide
      have h11 : goodsteinSeq 1 1 = 0 := by decide
      by_contra hne
      rcases (show K = 0 ∨ 1 < K by omega) with rfl | hgt
      · have := hafter 0 le_rfl; omega
      · have := hpos 1 hgt; omega,
    fun K ⟨_, hpos, hafter⟩ => by
      have h22 : goodsteinSeq 2 2 = 1 := by decide
      have h23 : goodsteinSeq 2 3 = 0 := by decide
      by_contra hne
      rcases (show K ≤ 2 ∨ 3 < K by omega) with hle | hgt
      · have := hafter 2 hle; omega
      · have := hpos 3 hgt; omega,
    fun K ⟨_, hpos, hafter⟩ => by
      have h34 : goodsteinSeq 3 4 = 1 := by decide
      have h35 : goodsteinSeq 3 5 = 0 := by decide
      by_contra hne
      rcases (show K ≤ 4 ∨ 5 < K by omega) with hle | hgt
      · have := hafter 4 hle; omega
      · have := hpos 5 hgt; omega,
    goodstein_terminates 4,
    goodsteinSeq_four_quad_lower 10 (by decide) (by decide),
    goodsteinSeq_four_21_22.left,
    goodsteinSeq_four_21_22.right⟩

/-! ### Constructive (choice-free) `#print axioms` guards -/

/--
info: 'Cslib.Order.KnasterTarskiAndGoodstein.cnfAdd_assoc' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms cnfAdd_assoc

/--
info: 'Cslib.Order.KnasterTarskiAndGoodstein.cnfMul_assoc' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms cnfMul_assoc

/--
info: 'Cslib.Order.KnasterTarskiAndGoodstein.gentzen_acc_omegaPow' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms gentzen_acc_omegaPow

/--
info: 'Cslib.Order.KnasterTarskiAndGoodstein.wellFounded_cnfOrdLt' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFounded_cnfOrdLt

/--
info: 'Cslib.Order.KnasterTarskiAndGoodstein.wellFounded_normalCNF_lt' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFounded_normalCNF_lt

end CslibFrontierTests.Foundations.Order.KnasterTarskiMacNeilleCantorNormalFormAndGoodstein
