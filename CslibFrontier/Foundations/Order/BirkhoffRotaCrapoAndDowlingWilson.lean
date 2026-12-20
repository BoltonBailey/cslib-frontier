/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SetPartition.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Order.Atoms
public import Mathlib.Order.Irreducible
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.UpperLower.Closure

import CslibFrontier.Foundations.Combinatorics.SetPartition.JoinMatrix
import CslibFrontier.Foundations.Order.Mirsky
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Order.Birkhoff
import Mathlib.Order.JordanHolder
import Mathlib.Order.LatticeIntervals

/-!
# Birkhoff Representation, Rota–Weisner–Crapo Möbius Theory, and Dowling–Wilson Inequalities

Strictly zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
order- and matroid-lattice combinatorics built on Mathlib's `LowerSet`, `SupIrred`/`InfIrred`,
`OrderIso.lowerSetSupIrred`/`OrderIso.supIrredLowerSet`, `CovBy`, `IncidenceAlgebra.mu`,
`IsCompl`/`ComplementedLattice`, `IsAtomistic`, `IsUpperModularLattice`, `IsModularLattice`,
`Order.height`, `Setoid`, `Submodule`, and `Cslib.SetPartition`:

1. **Birkhoff representation extensions for distributive lattices**
   (G. Birkhoff, *Rings of sets*, Duke Math. J. 3(3) (1937), 443–454):
   poset classification `nonempty_orderIso_iff_lowerSet` for arbitrary posets, lower-set/antichain
   bijection `lowerSetEquivAntichain` on finite posets, explicit join/meet-irreducible order
   isomorphism `supIrredOrderIsoInfIrred : {x : L // SupIrred x} ≃o {x : L // InfIrred x}` and
   equal irreducible counts `card_supIrred_eq_card_infIrred` for finite distributive lattices, and
   the Jordan–Dedekind maximal chain theorem `jordan_dedekind_distribLattice` for finite bounded
   distributive lattices.
2. **Rota–Weisner–Crapo Möbius theory and the partition lattice** (L. Weisner, *Abstract theory of
   inversion of finite series*, Trans. Amer. Math. Soc. 38(3) (1935), 474–484; M. P.
   Schützenberger, *Contribution aux applications statistiques de la théorie de l'information*,
   Publ. Inst. Statist. Univ. Paris 3 (1954), 3–117; R. Frucht and G.-C. Rota, *La función de
   Möbius para particiones de un conjunto*, Scientia (Valparaíso) 122 (1963), 111–115; G.-C. Rota,
   *On the foundations of combinatorial theory I. Theory of Möbius functions*, Z. Wahrsch. Verw.
   Gebiete 2(4) (1964), 340–368; H. H. Crapo, *The Möbius function of a lattice*, J. Combin. Theory
   1(1) (1966), 126–131):
   two-way left/right inversion `moebius_inversion_left` and `moebius_inversion_right` over
   arbitrary `[AddCommGroup M]`, Boolean subset formula `mu_finset_subset`, primal/dual Weisner
   vanishing `weisner_sum_join_eq_zero` and `weisner_sum_meet_eq_zero`, Crapo complementation
   `crapo_complementation`, non-complemented vanishing `mu_eq_zero_of_not_complemented`, and the
   closed-form Schützenberger–Frucht–Rota evaluation `mu_partitionLattice`
   (`μ(⊥, ⊤) = (-1)^(n - 1) (n - 1)!` on `Setoid α` for nonempty finite `α`, derived from
   `Cslib.SetPartition.mu_top`).
3. **Finite geometric lattices, Rota sign alternation, Dowling–Wilson top-heavy inequalities, and
   Greene's generalized de Bruijn–Erdős bounds** (C. Greene, *A rank inequality for finite
   geometric lattices*, J. Combin. Theory 9(4) (1970), 357–364; T. A. Dowling and R. M. Wilson,
   *The slimmest geometric lattices*, Trans. Amer. Math. Soc. 196 (1974), 203–215, and *Whitney
   number inequalities for geometric lattices*, Proc. Amer. Math. Soc. 47(2) (1975), 504–512
   [DowlingWilson1975]):
   grading `covBy_iff_height_eq_add_one` and Birkhoff rank submodularity
   `height_sup_add_height_inf_le` for finite upper semimodular lattices, coatomisticity
   `isCoatomistic_of_isAtomistic_isUpperModular`, Rota strict Möbius sign alternation
   `mu_geometric_sign_pos` for locally finite atomistic upper semimodular lattices with `⊥`,
   pure-`ℚ` linear-algebraic proof of `dowling_wilson_top_heavy`
   (`∑_{i ≤ k} W_i ≤ ∑_{j ≤ k} W_{r - j}`), modular symmetry `whitneySnd_symm_of_modular`
   (`W_k = W_{r - k}` under `[IsModularLattice L]`), Greene's atom-coatom and truncation bounds
   `greene_atoms_le_coatoms_and_whitneySnd`, geometric-lattice instances for `Finset α` and
   `Setoid α`, and concrete strict/equality witnesses `exists_geometric_strict_and_eq_whitneySnd`
   (`Setoid (Fin 4)` with `6 < 7`, `U_{3, 4}` with `4 < 6`, and Fano `PG(2, 2)` via
   `Submodule (ZMod 2) (Fin 3 → ZMod 2)` with `7 = 7`).

## Main definitions

* `Cslib.Order.LatticeCombinatorics.lowerSetEquivAntichain`: bijection between `LowerSet P` and
  antichains `{A : Set P // IsAntichain (· ≤ ·) A}` on a finite poset `P`.
* `Cslib.Order.LatticeCombinatorics.supIrredOrderIsoInfIrred`: order isomorphism
  `{x : L // SupIrred x} ≃o {x : L // InfIrred x}` in a finite distributive lattice `L`.
* `Cslib.Order.LatticeCombinatorics.IsMaxBotTopChain`: maximal covering chain from `⊥` to `⊤`.
* `Cslib.Order.LatticeCombinatorics.whitneySnd`: Whitney numbers of the second kind
  `W_k(L) = Nat.card {x : L // Order.height x = k}` for a finite partial order `L`.
* `Cslib.Order.LatticeCombinatorics.instIsAtomisticFinset`,
  `Cslib.Order.LatticeCombinatorics.instIsAtomisticSetoid`,
  `Cslib.Order.LatticeCombinatorics.instIsUpperModularLatticeSetoid`: geometric-lattice instances
  for Boolean subset lattices `Finset α` and partition lattices `Setoid α`.

## Main results

* `Cslib.Order.LatticeCombinatorics.nonempty_orderIso_iff_lowerSet`,
  `Cslib.Order.LatticeCombinatorics.card_supIrred_eq_card_infIrred`,
  `Cslib.Order.LatticeCombinatorics.jordan_dedekind_distribLattice`: poset-isomorphism
  characterization, join/meet-irreducible equinumerosity, and Jordan–Dedekind chain length.
* `Cslib.Order.LatticeCombinatorics.moebius_inversion_left`,
  `Cslib.Order.LatticeCombinatorics.moebius_inversion_right`,
  `Cslib.Order.LatticeCombinatorics.mu_finset_subset`,
  `Cslib.Order.LatticeCombinatorics.weisner_sum_join_eq_zero`,
  `Cslib.Order.LatticeCombinatorics.weisner_sum_meet_eq_zero`,
  `Cslib.Order.LatticeCombinatorics.crapo_complementation`,
  `Cslib.Order.LatticeCombinatorics.mu_eq_zero_of_not_complemented`,
  `Cslib.Order.LatticeCombinatorics.mu_partitionLattice`: Möbius inversion over arbitrary
  `[AddCommGroup M]`, Boolean subset formula, primal/dual Weisner, Crapo complementation,
  non-complemented vanishing, and the partition-lattice formula on `Setoid α`.
* `Cslib.Order.LatticeCombinatorics.covBy_iff_height_eq_add_one`,
  `Cslib.Order.LatticeCombinatorics.height_sup_add_height_inf_le`,
  `Cslib.Order.LatticeCombinatorics.isCoatomistic_of_isAtomistic_isUpperModular`,
  `Cslib.Order.LatticeCombinatorics.mu_geometric_sign_pos`,
  `Cslib.Order.LatticeCombinatorics.dowling_wilson_top_heavy`,
  `Cslib.Order.LatticeCombinatorics.whitneySnd_symm_of_modular`,
  `Cslib.Order.LatticeCombinatorics.greene_atoms_le_coatoms_and_whitneySnd`,
  `Cslib.Order.LatticeCombinatorics.exists_geometric_strict_and_eq_whitneySnd`:
  semimodular grading/submodularity, geometric-lattice coatomisticity, Rota sign alternation,
  Dowling–Wilson top-heavy inequalities, modular symmetry, Greene's bounds, and concrete witnesses.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Order.LatticeCombinatorics

open Finset
open Cslib.ForMathlib.Order (height_lt_top_of_finite)
open scoped BigOperators

universe u v

/-! ### 1. Birkhoff representation extensions for distributive lattices -/

private theorem infIrred_map {L₁ : Type u} {L₂ : Type v} [SemilatticeInf L₁] [SemilatticeInf L₂]
    (e : L₁ ≃o L₂) {x : L₁} (h : InfIrred x) : InfIrred (e x) :=
  ⟨fun hmax => h.1 fun y hy => e.le_iff_le.mp (hmax (e.le_iff_le.mpr hy)),
   fun b c hbc =>
     (h.2 (show e.symm b ⊓ e.symm c = x from
       e.injective (by rw [map_inf, e.apply_symm_apply, e.apply_symm_apply, hbc]))).imp
       (fun hb => by rw [← hb, e.apply_symm_apply])
       (fun hc => by rw [← hc, e.apply_symm_apply])⟩

private def orderIsoInfIrredOfOrderIso {L₁ : Type u} {L₂ : Type v} [SemilatticeInf L₁]
    [SemilatticeInf L₂] (e : L₁ ≃o L₂) :
    {x : L₁ // InfIrred x} ≃o {y : L₂ // InfIrred y} where
  toFun x := ⟨e x.val, infIrred_map e x.property⟩
  invFun y := ⟨e.symm y.val, infIrred_map e.symm y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_rel_iff'

private theorem lowerSet_sSup_lt_ne_iff {P : Type u} [PartialOrder P] (I : LowerSet P) :
    sSup {J : LowerSet P | J < I} ≠ I ↔ ∃ a : P, I = LowerSet.Iic a := by
  refine ⟨fun hne => ?_, ?_⟩
  · have hle : sSup {J : LowerSet P | J < I} ≤ I := sSup_le fun _ hJ => hJ.le
    obtain ⟨a, haI, hanot⟩ := Set.not_subset.mp fun hsub => hne (le_antisymm hle hsub)
    refine ⟨a, le_antisymm ?_ (LowerSet.Iic_le.mpr haI)⟩
    by_contra hnotle
    exact hanot (LowerSet.mem_sSup_iff.mpr ⟨LowerSet.Iic a,
      lt_of_le_of_ne (LowerSet.Iic_le.mpr haI) fun h => hnotle h.ge, le_rfl⟩)
  · rintro ⟨a, rfl⟩ heq
    have ha : a ∈ sSup {J : LowerSet P | J < LowerSet.Iic a} := by rw [heq]; exact le_rfl
    obtain ⟨J, hJlt, haJ⟩ := LowerSet.mem_sSup_iff.mp ha
    exact hJlt.not_ge (LowerSet.Iic_le.mpr haJ)

private theorem lowerSet_map_sSup_lt_ne {P : Type u} {Q : Type v} [PartialOrder P]
    [PartialOrder Q] (F : LowerSet P ≃o LowerSet Q) {I : LowerSet P}
    (hI : sSup {J : LowerSet P | J < I} ≠ I) :
    sSup {K : LowerSet Q | K < F I} ≠ F I := by
  have himg : {K : LowerSet Q | K < F I} = F '' {J : LowerSet P | J < I} := by
    ext K
    exact ⟨fun hK => ⟨F.symm K,
      F.lt_iff_lt.mp (by simpa only [F.apply_symm_apply] using show K < F I from hK),
      F.apply_symm_apply K⟩, fun ⟨J, hJ, hKJ⟩ => hKJ ▸ F.lt_iff_lt.mpr hJ⟩
  rw [himg, sSup_image, ← F.map_sSup]
  exact fun h => hI (F.injective h)

private noncomputable def orderIsoCJLowerSet (P : Type u) [PartialOrder P] :
    P ≃o {I : LowerSet P // sSup {J : LowerSet P | J < I} ≠ I} :=
  RelIso.ofSurjective
    ⟨⟨fun a => ⟨LowerSet.Iic a, (lowerSet_sSup_lt_ne_iff _).mpr ⟨a, rfl⟩⟩,
      fun _ _ h => LowerSet.Iic_injective (congrArg Subtype.val h)⟩,
     LowerSet.Iic_le⟩
    fun ⟨I, hI⟩ =>
      let ⟨a, ha⟩ := (lowerSet_sSup_lt_ne_iff I).mp hI
      ⟨a, Subtype.ext ha.symm⟩

/-- Two posets are order-isomorphic iff their lower-set lattices are. -/
theorem nonempty_orderIso_iff_lowerSet (P : Type u) (Q : Type v) [PartialOrder P]
    [PartialOrder Q] :
    Nonempty (P ≃o Q) ↔ Nonempty (LowerSet P ≃o LowerSet Q) :=
  ⟨fun ⟨e⟩ => ⟨LowerSet.map e⟩,
   fun ⟨E⟩ => ⟨(orderIsoCJLowerSet P).trans
     ((OrderIso.trans
       { toFun := fun I => ⟨E I.val, lowerSet_map_sSup_lt_ne E I.property⟩
         invFun := fun K => ⟨E.symm K.val, lowerSet_map_sSup_lt_ne E.symm K.property⟩
         left_inv := fun I => Subtype.ext (E.symm_apply_apply I.val)
         right_inv := fun K => Subtype.ext (E.apply_symm_apply K.val)
         map_rel_iff' := E.map_rel_iff' }
       (orderIsoCJLowerSet Q).symm))⟩⟩

/-- Explicit bijection between lower sets and antichains of a finite poset `P`. -/
noncomputable def lowerSetEquivAntichain (P : Type u) [PartialOrder P] [Finite P] :
    LowerSet P ≃ {A : Set P // IsAntichain (· ≤ ·) A} where
  toFun I := ⟨{x | Maximal (· ∈ (I : Set P)) x}, setOfPred_maximal_antichain _⟩
  invFun A := lowerClosure A.val
  left_inv I := by
    ext z
    simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_ofPred_eq]
    refine ⟨fun ⟨m, hm, hzm⟩ => I.lower hzm hm.prop, fun hz => ?_⟩
    obtain ⟨m, hm⟩ := (Set.toFinite ((I : Set P) ∩ Set.Ici z)).exists_maximal ⟨z, hz, le_rfl⟩
    refine ⟨m, ⟨hm.prop.1, fun y hy hmy => hm.2 ⟨hy, hm.prop.2.trans hmy⟩ hmy⟩, hm.prop.2⟩
  right_inv A := Subtype.ext <| Set.ext fun _ => A.property.maximal_mem_lowerClosure_iff_mem

/-- Forward map of `lowerSetEquivAntichain`: the maximal elements of a lower set. -/
@[simp] theorem lowerSetEquivAntichain_apply {P : Type u} [PartialOrder P] [Finite P]
    (I : LowerSet P) :
    (lowerSetEquivAntichain P I).val = {x | Maximal (· ∈ (I : Set P)) x} := by rfl

/-- Inverse map of `lowerSetEquivAntichain`: the downward closure of an antichain. -/
@[simp] theorem lowerSetEquivAntichain_symm_apply {P : Type u} [PartialOrder P] [Finite P]
    (A : {A : Set P // IsAntichain (· ≤ ·) A}) :
    (lowerSetEquivAntichain P).symm A = lowerClosure A.val := by rfl

open scoped Classical in
/-- Explicit order isomorphism between join-irreducible and meet-irreducible elements of a finite
distributive lattice `L`, constructed via Birkhoff's representation and upper/lower-set
complementation. -/
noncomputable def supIrredOrderIsoInfIrred (L : Type u) [DistribLattice L] [Finite L] :
    {x : L // SupIrred x} ≃o {x : L // InfIrred x} :=
  if h : Nonempty L then
    letI : Nonempty L := h
    letI : Fintype L := Fintype.ofFinite L
    letI : OrderBot L := Fintype.toOrderBot L
    (OrderIso.infIrredUpperSet (α := {x : L // SupIrred x})).trans
      ((orderIsoInfIrredOfOrderIso (upperSetIsoLowerSet (α := {x : L // SupIrred x}))).trans
        (orderIsoInfIrredOfOrderIso (OrderIso.lowerSetSupIrred (α := L)).symm))
  else
    letI : IsEmpty L := not_nonempty_iff.mp h
    { toEquiv := Equiv.equivOfIsEmpty _ _
      map_rel_iff' := fun {a} => isEmptyElim a.val }

/-- Equal cardinality of join-irreducible and meet-irreducible elements in a finite distributive
lattice. -/
theorem card_supIrred_eq_card_infIrred (L : Type u) [DistribLattice L] [Finite L] :
    Nat.card {x : L // SupIrred x} = Nat.card {x : L // InfIrred x} :=
  Nat.card_congr (supIrredOrderIsoInfIrred L).toEquiv

/-- A maximal chain of length `m` from `⊥` to `⊤` in a bounded poset, with consecutive steps
satisfying Mathlib's covering relation `⋖`. -/
@[expose] def IsMaxBotTopChain {L : Type u} [PartialOrder L] [BoundedOrder L] {m : ℕ}
    (c : Fin (m + 1) → L) : Prop :=
  c 0 = ⊥ ∧ c (Fin.last m) = ⊤ ∧ ∀ i : Fin m, c i.castSucc ⋖ c i.succ

private theorem lowerSet_covBy_card {P : Type u} [PartialOrder P] [Finite P] {I J : LowerSet P}
    (hcov : I ⋖ J) : Set.ncard (J : Set P) = Set.ncard (I : Set P) + 1 := by
  have hsub : (I : Set P) ⊂ J := LowerSet.coe_ssubset_coe.mpr hcov.lt
  obtain ⟨p, hp⟩ := (Set.toFinite ((J : Set P) \ I)).exists_minimal
    (Set.sdiff_nonempty.mpr hsub.not_subset)
  let K : LowerSet P :=
    { carrier := insert p (I : Set P)
      lower' := fun x y hyx hx => by
        rcases hx with rfl | hxI
        · by_cases hyI : y ∈ (I : Set P)
          · exact Or.inr hyI
          · exact Or.inl (le_antisymm hyx (hp.2 ⟨J.lower hyx hp.prop.1, hyI⟩ hyx))
        · exact Or.inr (I.lower hyx hxI) }
  have hIK : I < K := LowerSet.coe_ssubset_coe.mp (Set.ssubset_insert hp.prop.2)
  have hKJ : K ≤ J := Set.insert_subset hp.prop.1 hcov.le
  have hJK : K = J := hKJ.eq_of_not_lt fun hlt => hcov.2 hIK hlt
  rw [← hJK]
  exact Set.ncard_insert_of_notMem hp.prop.2 (Set.toFinite _)

private theorem exists_lowerSet_chain_len {P : Type u} [PartialOrder P] [Finite P] :
    ∀ (k : ℕ), k ≤ Nat.card P →
      ∃ c : Fin (k + 1) → LowerSet P,
        c 0 = ⊥ ∧ Set.ncard (c (Fin.last k) : Set P) = k ∧
        ∀ i : Fin k, c i.castSucc ⋖ c i.succ
  | 0, _ => ⟨fun _ => ⊥, rfl, Set.ncard_empty P, fun i => Fin.elim0 i⟩
  | k + 1, hk => by
    obtain ⟨c₀, hc0, hck, hcov⟩ := exists_lowerSet_chain_len k (Nat.le_of_succ_le hk)
    let Ik := c₀ (Fin.last k)
    have hne : ((Set.univ : Set P) \ Ik).Nonempty := by
      rw [Set.sdiff_nonempty]
      intro hsub
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_univ, hck] at hcard
      omega
    obtain ⟨p, hp⟩ := (Set.toFinite ((Set.univ : Set P) \ Ik)).exists_minimal hne
    let J : LowerSet P :=
      { carrier := insert p (Ik : Set P)
        lower' := fun x y hyx hx => by
          rcases hx with rfl | hxI
          · by_cases hyI : y ∈ (Ik : Set P)
            · exact Or.inr hyI
            · exact Or.inl (le_antisymm hyx (hp.2 ⟨Set.mem_univ y, hyI⟩ hyx))
          · exact Or.inr (Ik.lower hyx hxI) }
    have hIJ : Ik ⋖ J := by
      have hcovSet : (Ik : Set P) ⋖ (J : Set P) := Set.covBy_insert hp.prop.2
      exact ⟨LowerSet.coe_ssubset_coe.mp hcovSet.lt, fun Z h1 h2 =>
        hcovSet.2 (LowerSet.coe_ssubset_coe.mpr h1) (LowerSet.coe_ssubset_coe.mpr h2)⟩
    let c : Fin (k + 2) → LowerSet P := fun i => if hi : i.val < k + 1 then c₀ ⟨i.val, hi⟩ else J
    refine ⟨c, ?_, ?_, fun i => ?_⟩
    · simp only [c, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
      exact hc0
    · simp only [c, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      rw [show (J : Set P) = insert p (Ik : Set P) from rfl,
        Set.ncard_insert_of_notMem hp.prop.2 (Set.toFinite _), hck]
    · by_cases hik : i.val < k
      · have h1 : i.castSucc.val < k + 1 := Nat.lt_succ_of_lt hik
        have h2 : i.succ.val < k + 1 := Nat.succ_lt_succ hik
        simp only [c, h1, h2, ↓reduceDIte]
        exact hcov ⟨i.val, hik⟩
      · have hieq : i.val = k := by omega
        have h1 : i.castSucc.val < k + 1 := by simp only [Fin.val_castSucc, hieq]; omega
        have h2 : ¬ i.succ.val < k + 1 := by simp only [Fin.val_succ, hieq]; omega
        simp only [c, h1, h2, ↓reduceDIte]
        have hfin : (⟨i.castSucc.val, h1⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by
          simp only [Fin.val_castSucc, Fin.val_last, hieq])
        rw [hfin]
        exact hIJ

/-- Jordan–Dedekind chain theorem for finite bounded distributive lattices: a maximal `⊥`-to-`⊤`
covering chain exists, and every such chain has exact length `Nat.card {x : L // SupIrred x}`. -/
theorem jordan_dedekind_distribLattice (L : Type u) [DistribLattice L] [BoundedOrder L]
    [Finite L] :
    (∃ c : Fin (Nat.card {x : L // SupIrred x} + 1) → L, IsMaxBotTopChain c) ∧
    ∀ (m : ℕ) (c : Fin (m + 1) → L), IsMaxBotTopChain c →
      m = Nat.card {x : L // SupIrred x} := by
  classical
  have : Fintype L := Fintype.ofFinite L
  set P := {x : L // SupIrred x}
  let e := OrderIso.lowerSetSupIrred (α := L)
  refine ⟨?_, fun m c ⟨hc0, hcm, hcov⟩ => ?_⟩
  · obtain ⟨cF, hcF0, hcFlast, hcFcov⟩ := exists_lowerSet_chain_len (P := P) (Nat.card P) le_rfl
    have hcFtop : cF (Fin.last (Nat.card P)) = ⊤ := by
      rw [← LowerSet.coe_eq_univ]
      exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [hcFlast, Set.ncard_univ])
        (Set.toFinite _)
    refine ⟨fun i => e.symm (cF i), ?_, ?_, fun i => ?_⟩
    · simp only [hcF0, OrderIso.map_bot]
    · simp only [hcFtop, OrderIso.map_top]
    · exact (apply_covBy_apply_iff e.symm).mpr (hcFcov i)
  · have hstep : ∀ (k : ℕ) (hk : k < m + 1), Set.ncard (e (c ⟨k, hk⟩) : Set P) = k := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [show (⟨0, hk⟩ : Fin (m + 1)) = 0 from rfl, hc0, OrderIso.map_bot, LowerSet.coe_bot,
          Set.ncard_empty]
      | succ k ih =>
        intro hk
        have hk_lt : k < m := Nat.lt_of_succ_lt_succ hk
        have hcovF : e (c ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self m)⟩) ⋖ e (c ⟨k + 1, hk⟩) :=
          (apply_covBy_apply_iff e).mpr (hcov ⟨k, hk_lt⟩)
        rw [lowerSet_covBy_card hcovF, ih]
    have hm_eq := hstep m (Nat.lt_succ_self m)
    rw [show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m from rfl, hcm, OrderIso.map_top,
      LowerSet.coe_top, Set.ncard_univ] at hm_eq
    exact hm_eq.symm

/-! ### 2. Rota–Weisner–Crapo Möbius theory & the partition lattice -/

/-- Rota's two-way left Möbius inversion formula over an arbitrary additive commutative group. -/
theorem moebius_inversion_left {P : Type u} {M : Type v} [PartialOrder P]
    [LocallyFiniteOrder P] [LocallyFiniteOrderBot P] [DecidableEq P] [AddCommGroup M]
    (f g : P → M) :
    (∀ y : P, g y = ∑ x ∈ Iic y, f x) ↔
    (∀ y : P, f y = ∑ x ∈ Iic y, IncidenceAlgebra.mu ℤ x y • g x) := by
  have swap_sum (F : P → P → M) (y : P) :
      ∑ x ∈ Iic y, ∑ z ∈ Iic x, F x z = ∑ z ∈ Iic y, ∑ x ∈ Icc z y, F x z := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun p => ⟨p.snd, p.fst⟩) (fun q => ⟨q.snd, q.fst⟩) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      simp only [mem_sigma, mem_Iic, mem_Icc] at hp ⊢
      exact ⟨hp.2.trans hp.1, hp.2, hp.1⟩
    · intro q hq
      simp only [mem_sigma, mem_Iic, mem_Icc] at hq ⊢
      exact ⟨hq.2.2, hq.2.1⟩
  have collapse (h : P → M) (c : P → ℤ) (y : P)
      (hc : ∀ z ∈ Iic y, c z = if z = y then 1 else 0) :
      ∑ z ∈ Iic y, c z • h z = h y := by
    rw [sum_eq_single_of_mem y (mem_Iic.mpr le_rfl) fun z hz hzy => by
      rw [hc z hz, ite_eq_right hzy, zero_smul], hc y (mem_Iic.mpr le_rfl), ite_eq_left rfl,
      one_smul]
  refine ⟨fun hg y => ?_, fun hf y => ?_⟩
  · simp_rw [hg, smul_sum]
    rw [swap_sum (fun x z => IncidenceAlgebra.mu ℤ x y • f z) y]
    simp_rw [← sum_smul]
    exact (collapse f _ y fun z _ => IncidenceAlgebra.sum_Icc_mu_left z y).symm
  · simp_rw [hf]
    rw [swap_sum (fun x z => IncidenceAlgebra.mu ℤ z x • g z) y]
    simp_rw [← sum_smul]
    exact (collapse g _ y fun z _ => IncidenceAlgebra.sum_Icc_mu_right z y).symm

/-- Rota's two-way right Möbius inversion formula over an arbitrary additive commutative group. -/
theorem moebius_inversion_right {P : Type u} {M : Type v} [PartialOrder P]
    [LocallyFiniteOrder P] [LocallyFiniteOrderTop P] [DecidableEq P] [AddCommGroup M]
    (f g : P → M) :
    (∀ x : P, g x = ∑ y ∈ Ici x, f y) ↔
    (∀ x : P, f x = ∑ y ∈ Ici x, IncidenceAlgebra.mu ℤ x y • g y) := by
  let f' : Pᵒᵈ → M := fun x => f (OrderDual.ofDual x)
  let g' : Pᵒᵈ → M := fun x => g (OrderDual.ofDual x)
  have h1 : (∀ x : P, g x = ∑ y ∈ Ici x, f y) ↔ (∀ y : Pᵒᵈ, g' y = ∑ x ∈ Iic y, f' x) := by
    refine ⟨fun h y => ?_, fun h x => ?_⟩
    · rw [← OrderDual.toDual_ofDual y, Iic_toDual, sum_map]
      exact h (OrderDual.ofDual y)
    · have hx := h (OrderDual.toDual x)
      rw [Iic_toDual, sum_map] at hx
      exact hx
  have h2 : (∀ x : P, f x = ∑ y ∈ Ici x, IncidenceAlgebra.mu ℤ x y • g y) ↔
      (∀ y : Pᵒᵈ, f' y = ∑ x ∈ Iic y, IncidenceAlgebra.mu ℤ x y • g' x) := by
    refine ⟨fun h y => ?_, fun h x => ?_⟩
    · rw [← OrderDual.toDual_ofDual y, Iic_toDual, sum_map]
      simpa only [f', g', Equiv.coe_toEmbedding, IncidenceAlgebra.mu_toDual,
        OrderDual.ofDual_toDual] using h (OrderDual.ofDual y)
    · have hx := h (OrderDual.toDual x)
      rw [Iic_toDual, sum_map] at hx
      simpa only [f', g', Equiv.coe_toEmbedding, IncidenceAlgebra.mu_toDual,
        OrderDual.ofDual_toDual] using hx
  exact h1.trans ((moebius_inversion_left f' g').trans h2.symm)

/-- Möbius function of the Boolean subset lattice `Finset α`: `μ(S, T) = (-1)^#(T \ S)` for
`S ⊆ T` and `0` otherwise. -/
theorem mu_finset_subset {α : Type u} [DecidableEq α] (S T : Finset α) :
    IncidenceAlgebra.mu ℤ S T = if S ⊆ T then (-1 : ℤ) ^ #(T \ S) else 0 := by
  let ν : IncidenceAlgebra ℤ (Finset α) :=
    ⟨fun A B => if A ⊆ B then (-1 : ℤ) ^ #(B \ A) else 0,
     fun _ _ h => ite_eq_right h⟩
  have hmul : ν * IncidenceAlgebra.zeta ℤ = 1 := by
    ext A B
    simp only [IncidenceAlgebra.mul_apply, IncidenceAlgebra.zeta_apply, IncidenceAlgebra.one_apply,
      ν, IncidenceAlgebra.coe_mk]
    by_cases hAB : A ⊆ B
    · have hbij : ∑ Z ∈ Icc A B,
          (if A ⊆ Z then (-1 : ℤ) ^ #(Z \ A) else 0) * (if Z ≤ B then 1 else 0) =
          ∑ D ∈ (B \ A).powerset, (-1 : ℤ) ^ #D := by
        refine sum_bij (fun Z _ => Z \ A) ?_ ?_ ?_ ?_
        · intro Z hZ
          exact mem_powerset.mpr (sdiff_subset_sdiff (mem_Icc.mp hZ).2 Subset.rfl)
        · intro Z₁ hZ₁ Z₂ hZ₂ heq
          rw [← union_sdiff_of_subset (mem_Icc.mp hZ₁).1,
            ← union_sdiff_of_subset (mem_Icc.mp hZ₂).1, heq]
        · intro D hD
          have hDB := mem_powerset.mp hD
          refine ⟨A ∪ D, mem_Icc.mpr ⟨subset_union_left, union_subset hAB (hDB.trans sdiff_subset)⟩,
            ?_⟩
          ext x
          simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨hx, hnx⟩ => hx.resolve_left hnx,
            fun hxD => ⟨Or.inr hxD, (mem_sdiff.mp (hDB hxD)).2⟩⟩
        · intro Z hZ
          have h := mem_Icc.mp hZ
          simp only [h.1, h.2, ↓reduceIte, mul_one]
      rw [hbij, Finset.sum_powerset_neg_one_pow_card]
      by_cases heq : A = B
      · subst heq
        simp only [sdiff_self, Finset.bot_eq_empty, ↓reduceIte]
      · have hne : B \ A ≠ ∅ := fun h =>
          heq (Subset.antisymm hAB (sdiff_eq_empty_iff_subset.mp h))
        simp only [hne, heq, ↓reduceIte]
    · have hne : A ≠ B := fun h => hAB (h ▸ Subset.rfl)
      rw [Icc_eq_empty hAB, sum_empty, ite_eq_right hne]
  have heq : ν = IncidenceAlgebra.mu ℤ := left_inv_eq_right_inv hmul IncidenceAlgebra.zeta_mul_mu
  exact (congrFun (congrFun (congrArg DFunLike.coe heq) S) T).symm

/-- Weisner's primal theorem for locally finite lattices with `⊥`. -/
theorem weisner_sum_join_eq_zero {L : Type u} [Lattice L] [OrderBot L] [LocallyFiniteOrder L]
    [LocallyFiniteOrderBot L] [DecidableEq L] {a : L} (ha : ⊥ < a) (b : L) :
    ∑ x ∈ (Iic b).filter (fun x : L => x ⊔ a = b), IncidenceAlgebra.mu ℤ (⊥ : L) x = 0 := by
  let f : L → ℤ := fun c =>
    ∑ x ∈ (Iic c).filter (fun x : L => x ⊔ a = c), IncidenceAlgebra.mu ℤ (⊥ : L) x
  have hsum (d : L) : (0 : ℤ) = ∑ c ∈ Iic d, f c := by
    classical
    symm
    simp only [f]
    rw [sum_sigma']
    have hbij : ∑ p ∈ (Iic d).sigma (fun c => (Iic c).filter (fun x => x ⊔ a = c)),
        IncidenceAlgebra.mu ℤ (⊥ : L) p.snd =
        ∑ x ∈ (Iic d).filter (fun x : L => x ⊔ a ≤ d), IncidenceAlgebra.mu ℤ (⊥ : L) x := by
      refine sum_bij (fun p _ => p.snd) ?_ ?_ ?_ fun _ _ => rfl
      · intro p hp
        simp only [mem_sigma, mem_Iic, mem_filter] at hp ⊢
        exact ⟨hp.2.1.trans hp.1, hp.2.2 ▸ hp.1⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [mem_sigma, mem_filter] at hp₁ hp₂
        cases p₁; cases p₂
        dsimp only at heq hp₁ hp₂
        subst heq
        exact Sigma.ext (hp₁.2.2.symm.trans hp₂.2.2) HEq.rfl
      · intro x hx
        simp only [mem_filter, mem_Iic] at hx
        exact ⟨⟨x ⊔ a, x⟩, mem_sigma.mpr ⟨mem_Iic.mpr hx.2,
          mem_filter.mpr ⟨mem_Iic.mpr le_sup_left, rfl⟩⟩, rfl⟩
    rw [hbij]
    by_cases had : a ≤ d
    · have hfilt : (Iic d).filter (fun x : L => x ⊔ a ≤ d) = Icc (⊥ : L) d := by
        ext x
        simp only [mem_filter, mem_Iic, mem_Icc, bot_le, true_and, sup_le_iff, had, and_true,
          and_self]
      rw [hfilt, IncidenceAlgebra.sum_Icc_mu_right, ite_eq_right (ne_of_lt (lt_of_lt_of_le ha had))]
    · exact sum_eq_zero fun x hx =>
        False.elim (had (le_sup_right.trans (mem_filter.mp hx).2))
  have hf := (moebius_inversion_left f (fun _ => 0)).mp hsum b
  simpa only [f, smul_zero, sum_const_zero] using hf

/-- Weisner's dual theorem for locally finite lattices with `⊤`. -/
theorem weisner_sum_meet_eq_zero {L : Type u} [Lattice L] [OrderTop L] [LocallyFiniteOrder L]
    [LocallyFiniteOrderTop L] [DecidableEq L] {a : L} (ha : a < ⊤) (b : L) :
    ∑ x ∈ (Ici b).filter (fun x : L => x ⊓ a = b), IncidenceAlgebra.mu ℤ x (⊤ : L) = 0 := by
  have hdual := weisner_sum_join_eq_zero (L := Lᵒᵈ)
    (a := OrderDual.toDual a) ha (OrderDual.toDual b)
  rw [← hdual]
  refine sum_bij (fun x _ => OrderDual.toDual x) ?_ (fun _ _ _ _ h => OrderDual.toDual.injective h)
    ?_ fun x _ => (IncidenceAlgebra.mu_toDual ℤ (⊤ : L) x).symm
  · intro x hx
    simp only [mem_filter, mem_Ici, mem_Iic] at hx ⊢
    exact ⟨hx.1, congrArg OrderDual.toDual hx.2⟩
  · intro y hy
    simp only [mem_filter, mem_Iic, mem_Ici] at hy ⊢
    exact ⟨OrderDual.ofDual y, ⟨hy.1, congrArg OrderDual.ofDual hy.2⟩, rfl⟩

private theorem crapo_meet_bot_sum {L : Type u} [Lattice L] [BoundedOrder L]
    [LocallyFiniteOrder L] [DecidableEq L] (a x : L) :
    ∑ y ∈ (Ici x).filter (fun y : L => y ⊓ a = ⊥), IncidenceAlgebra.mu ℤ y (⊤ : L) =
      ∑ b ∈ (Iic a).filter (fun b : L => x ⊔ b = ⊤), IncidenceAlgebra.mu ℤ (⊥ : L) b := by
  classical
  let G : L → ℤ := fun c =>
    ∑ y ∈ (Ici x).filter (fun y : L => y ⊓ a = c), IncidenceAlgebra.mu ℤ y (⊤ : L)
  let H : L → ℤ := fun b => if b ≤ a ∧ x ⊔ b = ⊤ then 1 else 0
  have hGH (b : L) : H b = ∑ c ∈ Ici b, G c := by
    have hbij : ∑ c ∈ Ici b, G c =
        ∑ y ∈ (Ici x).filter (fun y : L => b ≤ y ⊓ a), IncidenceAlgebra.mu ℤ y (⊤ : L) := by
      simp only [G, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      by_cases hby : b ≤ y ⊓ a
      · rw [sum_eq_single_of_mem (y ⊓ a) (mem_Ici.mpr hby) fun c _ hc => ite_eq_right hc.symm,
          ite_eq_left rfl, ite_eq_left hby]
      · rw [sum_eq_zero fun c hc => ite_eq_right fun (h : y ⊓ a = c) =>
            hby (h.symm ▸ mem_Ici.mp hc), ite_eq_right hby]
    rw [hbij]
    by_cases hba : b ≤ a
    · have hfilt : (Ici x).filter (fun y : L => b ≤ y ⊓ a) = Icc (x ⊔ b) (⊤ : L) := by
        ext y
        simp only [mem_filter, mem_Ici, mem_Icc, le_top, and_true, sup_le_iff, le_inf_iff, hba]
      rw [hfilt, IncidenceAlgebra.sum_Icc_mu_left]
      simp only [H, hba, true_and]
    · simp only [H, hba, false_and, ↓reduceIte]
      exact (sum_eq_zero fun y hy =>
        False.elim (hba (le_inf_iff.mp (mem_filter.mp hy).2).2)).symm
  have hG0 := (moebius_inversion_right G H).mp hGH ⊥
  simp only [G, H, smul_eq_mul, mul_ite, mul_one, mul_zero] at hG0
  rw [hG0, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext b
  simp only [mem_filter, mem_Ici, bot_le, true_and, mem_Iic]

/-- Crapo's complementation theorem for finite bounded lattices, stated with Mathlib's `IsCompl`. -/
theorem crapo_complementation {L : Type u} [Lattice L] [BoundedOrder L]
    [LocallyFiniteOrder L] [DecidableEq L] (a : L) [DecidablePred (IsCompl · a)] :
    IncidenceAlgebra.mu ℤ (⊥ : L) (⊤ : L) =
      ∑ x ∈ (Icc (⊥ : L) ⊤).filter (IsCompl · a),
        ∑ y ∈ (Icc x ⊤).filter (IsCompl · a),
          IncidenceAlgebra.mu ℤ (⊥ : L) x * IncidenceAlgebra.mu ℤ y (⊤ : L) := by
  classical
  have hisCompl (u : L) : IsCompl u a ↔ u ⊓ a = ⊥ ∧ u ⊔ a = ⊤ := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  have hrhs : ∑ x ∈ (Icc (⊥ : L) ⊤).filter (IsCompl · a),
        ∑ y ∈ (Icc x ⊤).filter (IsCompl · a),
          IncidenceAlgebra.mu ℤ (⊥ : L) x * IncidenceAlgebra.mu ℤ y (⊤ : L) =
      ∑ x ∈ (Icc (⊥ : L) ⊤).filter (fun x : L => x ⊔ a = ⊤),
        IncidenceAlgebra.mu ℤ (⊥ : L) x *
          ∑ y ∈ (Ici x).filter (fun y : L => y ⊓ a = ⊥), IncidenceAlgebra.mu ℤ y (⊤ : L) := by
    simp_rw [← mul_sum]
    rw [sum_subset (fun x hx =>
        mem_filter.mpr ⟨(mem_filter.mp hx).1, ((hisCompl x).mp (mem_filter.mp hx).2).2⟩)
      (fun x hx hnot => by
        have hxa : x ⊓ a ≠ ⊥ := fun h0 => hnot (mem_filter.mpr
          ⟨(mem_filter.mp hx).1, (hisCompl x).mpr ⟨h0, (mem_filter.mp hx).2⟩⟩)
        have hempty : (Icc x ⊤).filter (IsCompl · a) = ∅ := by
          ext y
          simp only [mem_filter, mem_Icc, le_top, and_true, hisCompl, notMem_empty, iff_false]
          exact fun ⟨hxy, hya0, _⟩ => hxa (le_bot_iff.mp (hya0 ▸ inf_le_inf_right a hxy))
        rw [hempty, sum_empty, mul_zero])]
    refine sum_congr rfl fun x hx => congrArg (IncidenceAlgebra.mu ℤ (⊥ : L) x * ·)
      (sum_congr ?_ fun _ _ => rfl)
    have hxa_top : x ⊔ a = ⊤ := (mem_filter.mp hx).2
    ext y
    simp only [mem_filter, mem_Icc, mem_Ici, le_top, and_true, hisCompl]
    exact ⟨fun ⟨hxy, hy0, _⟩ => ⟨hxy, hy0⟩,
      fun ⟨hxy, hy0⟩ => ⟨hxy, hy0, top_unique (hxa_top ▸ sup_le_sup_right hxy a)⟩⟩
  rw [hrhs]
  simp_rw [crapo_meet_bot_sum a, mul_sum, sum_filter]
  have hpush :
      (∑ x ∈ Icc (⊥ : L) ⊤, if x ⊔ a = ⊤ then
          ∑ b ∈ Iic a, if x ⊔ b = ⊤ then
            IncidenceAlgebra.mu ℤ (⊥ : L) x * IncidenceAlgebra.mu ℤ (⊥ : L) b else 0 else 0) =
      ∑ x ∈ Icc (⊥ : L) ⊤, ∑ b ∈ Iic a, if x ⊔ a = ⊤ then
          if x ⊔ b = ⊤ then IncidenceAlgebra.mu ℤ (⊥ : L) x * IncidenceAlgebra.mu ℤ (⊥ : L) b
          else 0 else 0 :=
    sum_congr rfl fun x _ => by split_ifs <;> simp only [sum_const_zero]
  rw [hpush, sum_comm]
  have hswap (b : L) (hb : b ∈ Iic a) :
      (∑ x ∈ Icc (⊥ : L) ⊤, if x ⊔ a = ⊤ then
          if x ⊔ b = ⊤ then IncidenceAlgebra.mu ℤ (⊥ : L) x * IncidenceAlgebra.mu ℤ (⊥ : L) b
          else 0
        else 0) =
      IncidenceAlgebra.mu ℤ (⊥ : L) b *
        ∑ x ∈ (Iic (⊤ : L)).filter (fun x : L => x ⊔ b = ⊤), IncidenceAlgebra.mu ℤ (⊥ : L) x := by
    have hba : b ≤ a := mem_Iic.mp hb
    rw [mul_sum, sum_filter]
    have hdom : Icc (⊥ : L) ⊤ = Iic (⊤ : L) := by
      ext x; simp only [mem_Icc, mem_Iic, bot_le, true_and]
    rw [hdom]
    refine sum_congr rfl fun x _ => ?_
    by_cases hxb : x ⊔ b = ⊤
    · have hxa : x ⊔ a = ⊤ := top_unique (hxb ▸ sup_le_sup_left hba x)
      simp only [hxb, hxa, ↓reduceIte, mul_comm]
    · simp only [hxb, ↓reduceIte, ite_self]
  rw [sum_congr rfl hswap, sum_eq_single_of_mem (⊥ : L) (mem_Iic.mpr bot_le) fun b _ hb0 => by
    rw [weisner_sum_join_eq_zero (lt_of_le_of_ne bot_le (Ne.symm hb0)) ⊤, mul_zero]]
  have hset : (Iic (⊤ : L)).filter (fun x : L => x ⊔ ⊥ = ⊤) = {(⊤ : L)} := by
    ext x
    simp only [mem_filter, mem_Iic, le_top, true_and, sup_bot_eq, mem_singleton]
  rw [hset, sum_singleton, IncidenceAlgebra.mu_self, one_mul]

/-- Vanishing of `μ(⊥, ⊤)` on non-complemented finite bounded lattices. -/
theorem mu_eq_zero_of_not_complemented {L : Type u} [Lattice L] [BoundedOrder L]
    [LocallyFiniteOrder L] [DecidableEq L] (hnc : ¬ ComplementedLattice L) :
    IncidenceAlgebra.mu ℤ (⊥ : L) (⊤ : L) = 0 := by
  have hex : ∃ a : L, ∀ x : L, ¬ IsCompl x a := by
    by_contra hno
    push Not at hno
    exact hnc ⟨fun a => (hno a).imp fun _ hx => hx.symm⟩
  obtain ⟨a, ha⟩ := hex
  classical
  rw [crapo_complementation a]
  exact sum_eq_zero fun x hx => False.elim (ha x (mem_filter.mp hx).2)

/-- Schützenberger–Frucht–Rota partition-lattice Möbius formula `μ(⊥, ⊤) = (-1)^(n - 1) (n - 1)!`
on Mathlib's `Setoid α` for nonempty finite `α`, derived from `Cslib.SetPartition.mu_top`. -/
theorem mu_partitionLattice {α : Type u} [Finite α] [Nonempty α] [LocallyFiniteOrder (Setoid α)]
    [DecidableEq (Setoid α)] :
    IncidenceAlgebra.mu ℤ (⊥ : Setoid α) (⊤ : Setoid α) =
      (-1 : ℤ) ^ (Nat.card α - 1) * ((Nat.card α - 1).factorial : ℤ) := by
  rw [Cslib.SetPartition.mu_top (⊥ : Setoid α), Cslib.SetPartition.blocks_bot]
  have hpos : 0 < Nat.card α := Nat.card_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hm, Nat.succ_sub_one, Cslib.SetPartition.derivCoeff_succ]

/-! ### 3. Geometric lattices, Rota sign alternation, Dowling–Wilson top-heavy, & Greene -/

private theorem exists_compositionSeries_dual {L : Type u} [Lattice L] [Finite L]
    [IsUpperModularLattice L] {x y : L} (hxy : x ≤ y) :
    ∃ s : CompositionSeries Lᵒᵈ, s.head = OrderDual.toDual y ∧ s.last = OrderDual.toDual x := by
  induction x using WellFoundedGT.induction with | _ x ih =>
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact ⟨RelSeries.singleton _ (OrderDual.toDual x), rfl, rfl⟩
  · obtain ⟨z, hxz, hzy⟩ := exists_covBy_le_of_lt hlt
    obtain ⟨s, hs_head, hs_last⟩ := ih z hxz.lt hzy
    exact ⟨s.snoc (OrderDual.toDual x) (by rw [hs_last]; exact hxz.toDual),
      by simp only [RelSeries.head_snoc, hs_head], by simp only [RelSeries.last_snoc]⟩

private theorem height_eq_length_of_compositionSeries_dual {L : Type u} [Lattice L]
    [BoundedOrder L] [Finite L] [IsUpperModularLattice L]
    {x : L} (s : CompositionSeries Lᵒᵈ) (hhead : s.head = OrderDual.toDual x)
    (hlast : s.last = OrderDual.toDual (⊥ : L)) :
    Order.height x = s.length := by
  have hle_of_ltSeries : ∀ p : LTSeries L, p.last = x → (p.length : ℕ∞) ≤ s.length := by
    intro p hp
    suffices ∀ (k : ℕ) (q : LTSeries L), q.length = k →
        ∃ t : CompositionSeries Lᵒᵈ, t.head = OrderDual.toDual q.last ∧
          t.last = OrderDual.toDual (⊥ : L) ∧ q.length ≤ t.length by
      obtain ⟨t, ht_head, ht_last, hlen⟩ := this p.length p rfl
      have heq := (CompositionSeries.jordan_holder t s (ht_head.trans (hp ▸ hhead.symm))
        (ht_last.trans hlast.symm)).length_eq
      exact_mod_cast heq ▸ hlen
    intro k
    induction k with
    | zero =>
      intro q hq
      obtain ⟨t, ht1, ht2⟩ := exists_compositionSeries_dual (bot_le : (⊥ : L) ≤ q.last)
      exact ⟨t, ht1, ht2, hq ▸ Nat.zero_le _⟩
    | succ k ih =>
      intro q hq
      obtain ⟨t₁, ht1_head, ht1_last, hlen₁⟩ :=
        ih q.eraseLast (by simp only [RelSeries.eraseLast_length, hq, Nat.add_sub_cancel])
      have hstep : q.eraseLast.last < q.last := q.eraseLast_last_rel_last (by omega)
      obtain ⟨t₂, ht2_head, ht2_last⟩ := exists_compositionSeries_dual hstep.le
      have ht2_pos : 1 ≤ t₂.length := by
        by_contra h0
        have hlen0 : t₂.length = 0 := by omega
        have heq := RelSeries.subsingleton_of_length_eq_zero hlen0 t₂.head_mem t₂.last_mem
        rw [ht2_head, ht2_last] at heq
        exact hstep.ne (OrderDual.toDual.injective heq).symm
      refine ⟨t₂.smash t₁ (ht2_last.trans ht1_head.symm),
        by simp only [RelSeries.head_smash, ht2_head],
        by simp only [RelSeries.last_smash, ht1_last], ?_⟩
      simp only [RelSeries.smash_length, RelSeries.eraseLast_length] at hlen₁ ⊢
      omega
  refine le_antisymm (Order.height_le hle_of_ltSeries) ?_
  let p : LTSeries L :=
    { length := s.length
      toFun := fun i => OrderDual.ofDual (s i.rev)
      step := fun i => by
        have hcov : s i.rev.castSucc ⋖ s i.rev.succ := s.step i.rev
        exact show OrderDual.ofDual (s i.castSucc.rev) < OrderDual.ofDual (s i.succ.rev) by
          rw [Fin.rev_castSucc, Fin.rev_succ]
          exact hcov.ofDual.lt }
  have hp_last : p.last = x := by
    change OrderDual.ofDual (s (Fin.last s.length).rev) = x
    rw [Fin.rev_last]
    exact congrArg OrderDual.ofDual hhead
  simpa only [p, hp_last] using Order.length_le_height_last (p := p)

private theorem height_add_compositionSeries_dual {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [IsUpperModularLattice L] {x y : L} (s : CompositionSeries Lᵒᵈ)
    (hhead : s.head = OrderDual.toDual y) (hlast : s.last = OrderDual.toDual x) :
    Order.height y = Order.height x + s.length := by
  obtain ⟨sx, hsx1, hsx2⟩ := exists_compositionSeries_dual (bot_le : (⊥ : L) ≤ x)
  have hy := height_eq_length_of_compositionSeries_dual (x := y)
    (s.smash sx (hlast.trans hsx1.symm))
    (by simp only [RelSeries.head_smash, hhead]) (by simp only [RelSeries.last_smash, hsx2])
  have hx := height_eq_length_of_compositionSeries_dual (x := x) sx hsx1 hsx2
  rw [hy, hx, RelSeries.smash_length, Nat.cast_add, add_comm]

/-- Grading of finite upper semimodular lattices: `x ⋖ y` iff `x ≤ y` and
`Order.height y = Order.height x + 1`. -/
theorem covBy_iff_height_eq_add_one {L : Type u} [Lattice L] [Finite L]
    [IsUpperModularLattice L] {x y : L} :
    x ⋖ y ↔ x ≤ y ∧ Order.height y = Order.height x + 1 := by
  have : Nonempty L := ⟨x⟩
  have : Fintype L := Fintype.ofFinite L
  have : BoundedOrder L := Fintype.toBoundedOrder L
  refine ⟨fun hcov => ⟨hcov.le, ?_⟩, fun ⟨hxy, hr⟩ => ?_⟩
  · let s : CompositionSeries Lᵒᵈ :=
      (RelSeries.singleton _ (OrderDual.toDual y)).snoc (OrderDual.toDual x) hcov.toDual
    have h := height_add_compositionSeries_dual (x := x) (y := y) s rfl rfl
    change Order.height y = Order.height x + ((1 : ℕ) : ℕ∞) at h
    rwa [Nat.cast_one] at h
  · obtain ⟨s, hs1, hs2⟩ := exists_compositionSeries_dual hxy
    have hadd := height_add_compositionSeries_dual s hs1 hs2
    rw [hr] at hadd
    have hfin := height_lt_top_of_finite x
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    rw [← hn] at hadd
    have hslen : s.length = 1 := by
      have h' : (n + 1 : ℕ) = (n + s.length : ℕ) := by exact_mod_cast hadd
      omega
    have hstep : s ⟨0, by omega⟩ ⋖ s ⟨1, by omega⟩ := by
      have hs := s.step ⟨0, by omega⟩
      exact hs
    have h0 : s ⟨0, by omega⟩ = OrderDual.toDual y := hs1
    have h1 : s ⟨1, by omega⟩ = OrderDual.toDual x := by
      have : (⟨1, by omega⟩ : Fin (s.length + 1)) = Fin.last s.length := Fin.ext hslen.symm
      rw [this]
      exact hs2
    rw [h0, h1] at hstep
    exact hstep.ofDual

/-- Birkhoff rank submodularity for finite upper semimodular lattices. -/
theorem height_sup_add_height_inf_le {L : Type u} [Lattice L] [Finite L]
    [IsUpperModularLattice L] (x y : L) :
    Order.height (x ⊔ y) + Order.height (x ⊓ y) ≤ Order.height x + Order.height y := by
  have : Nonempty L := ⟨x⟩
  have : Fintype L := Fintype.ofFinite L
  have : BoundedOrder L := Fintype.toBoundedOrder L
  obtain ⟨s, hs1, hs2⟩ := exists_compositionSeries_dual (inf_le_left : x ⊓ y ≤ x)
  have hx := height_add_compositionSeries_dual s hs1 hs2
  have hstep : ∀ (k : ℕ) (hk : k < s.length + 1),
      Order.height (y ⊔ OrderDual.ofDual (s ⟨s.length - k, by omega⟩)) ≤ Order.height y + k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hlast : s ⟨s.length - 0, by omega⟩ = OrderDual.toDual (x ⊓ y) := by
        rw [show (⟨s.length - 0, by omega⟩ : Fin (s.length + 1)) = Fin.last s.length from
          Fin.ext (Nat.sub_zero _)]
        exact hs2
      rw [hlast, OrderDual.ofDual_toDual, inf_comm, sup_inf_self, Nat.cast_zero, add_zero]
    | succ k ih =>
      intro hk
      have hlt : s.length - (k + 1) < s.length := by omega
      let uk := OrderDual.ofDual (s ⟨s.length - k, by omega⟩)
      let uk1 := OrderDual.ofDual (s ⟨s.length - (k + 1), by omega⟩)
      have hcov_u : uk ⋖ uk1 := by
        have hstep_s : s ⟨s.length - (k + 1), by omega⟩ ⋖
            s (⟨s.length - (k + 1), hlt⟩ : Fin s.length).succ := s.step ⟨s.length - (k + 1), hlt⟩
        have hidx : (⟨s.length - (k + 1), hlt⟩ : Fin s.length).succ =
            ⟨s.length - k, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hidx] at hstep_s
        exact hstep_s.ofDual
      have ihk : Order.height (y ⊔ uk) ≤ Order.height y + k := ih (by omega)
      change Order.height (y ⊔ uk1) ≤ Order.height y + ↑(k + 1)
      by_cases hle : uk1 ≤ y ⊔ uk
      · have hsup_eq : y ⊔ uk1 = y ⊔ uk :=
          le_antisymm (sup_le le_sup_left hle) (sup_le le_sup_left (hcov_u.le.trans le_sup_right))
        rw [hsup_eq]
        exact ihk.trans (by gcongr; exact Nat.le_succ k)
      · have hinf_u : uk1 ⊓ (y ⊔ uk) = uk := by
          have huk_le : uk ≤ uk1 ⊓ (y ⊔ uk) := le_inf hcov_u.le le_sup_right
          exact (huk_le.eq_of_not_lt fun hlt_i =>
            hle (inf_eq_left.mp (inf_le_left.eq_of_not_lt fun hlt2 => hcov_u.2 hlt_i hlt2))).symm
        have hcov_sup : y ⊔ uk ⋖ uk1 ⊔ (y ⊔ uk) :=
          covBy_sup_of_inf_covBy_left (hinf_u.symm ▸ hcov_u)
        have hsup_eq : uk1 ⊔ (y ⊔ uk) = y ⊔ uk1 := by
          rw [sup_comm, sup_assoc, sup_eq_right.mpr hcov_u.le]
        rw [hsup_eq] at hcov_sup
        rw [(covBy_iff_height_eq_add_one.mp hcov_sup).2, Nat.cast_add, Nat.cast_one, ← add_assoc]
        gcongr
  have htop := hstep s.length (Nat.lt_succ_self _)
  have h0 : s ⟨s.length - s.length, by omega⟩ = OrderDual.toDual x := by
    rw [show (⟨s.length - s.length, by omega⟩ : Fin (s.length + 1)) = 0 from
      Fin.ext (Nat.sub_self _)]
    exact hs1
  rw [h0, OrderDual.ofDual_toDual, sup_comm] at htop
  calc Order.height (x ⊔ y) + Order.height (x ⊓ y)
      ≤ (Order.height y + s.length) + Order.height (x ⊓ y) := by gcongr
    _ = (Order.height (x ⊓ y) + s.length) + Order.height y := by ac_rfl
    _ = Order.height x + Order.height y := by rw [hx]

private theorem exists_maximal_not_le_join_eq {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [IsAtomistic L] [IsUpperModularLattice L]
    {x y a : L} (hxa : x ≤ a) (hay : a ≤ y) (hnax : ¬ a ≤ x) :
    ∃ z : L, x ≤ z ∧ z < y ∧ ¬ a ≤ z ∧ z ⊔ a = y := by
  let F : Set L := {w | x ≤ w ∧ w ≤ y ∧ ¬ a ≤ w}
  obtain ⟨z, hz⟩ := (Set.toFinite F).exists_maximal ⟨x, le_rfl, hxa.trans hay, hnax⟩
  have hzy : z < y := lt_of_le_of_ne hz.prop.2.1 fun h => hz.prop.2.2 (h ▸ hay)
  refine ⟨z, hz.prop.1, hzy, hz.prop.2.2, le_antisymm (sup_le hz.prop.2.1 hay) ?_⟩
  by_contra hnot
  have hatom : ∃ b : L, IsAtom b ∧ b ≤ y ∧ ¬ b ≤ z ⊔ a := by
    by_contra hno
    push Not at hno
    exact hnot (le_iff_atom_le_imp.mpr hno)
  obtain ⟨b, hb_atom, hby, hnb_za⟩ := hatom
  have hnb_z : ¬ b ≤ z := fun hbz => hnb_za (hbz.trans le_sup_left)
  have hbz_inf : b ⊓ z = ⊥ := disjoint_iff.mp (hb_atom.not_le_iff_disjoint.mp hnb_z)
  have hcov_zb : z ⋖ z ⊔ b := by
    rw [sup_comm]
    exact covBy_sup_of_inf_covBy_left (hbz_inf.symm ▸ hb_atom.bot_covBy)
  have hazb : a ≤ z ⊔ b := by
    by_contra hna_zb
    exact hcov_zb.lt.not_ge
      (hz.2 ⟨hz.prop.1.trans le_sup_left, sup_le hz.prop.2.1 hby, hna_zb⟩ hcov_zb.le)
  have hz_lt_za : z < z ⊔ a := lt_of_le_of_ne le_sup_left fun h =>
    hz.prop.2.2 (sup_eq_left.mp h.symm)
  have hza_eq_zb : z ⊔ a = z ⊔ b :=
    (sup_le le_sup_left hazb).eq_of_not_lt fun hlt => hcov_zb.2 hz_lt_za hlt
  exact hnb_za (hza_eq_zb ▸ le_sup_right)

/-- Every finite geometric lattice is coatomistic (every element is the infimum of coatoms above
it). -/
theorem isCoatomistic_of_isAtomistic_isUpperModular {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [IsAtomistic L] [IsUpperModularLattice L] : IsCoatomistic L := by
  refine ⟨fun x => ⟨{c : L | IsCoatom c ∧ x ≤ c}, ⟨fun _ hc => hc.2, fun m hm => ?_⟩,
    fun _ hc => hc.1⟩⟩
  by_contra hnot
  have hatom : ∃ b : L, IsAtom b ∧ b ≤ m ∧ ¬ b ≤ x := by
    by_contra hno
    push Not at hno
    exact hnot (le_iff_atom_le_imp.mpr hno)
  obtain ⟨b, hb_atom, hbm, hnbx⟩ := hatom
  obtain ⟨c, hxc, _, hnbc, hcb_top⟩ :=
    exists_maximal_not_le_join_eq (le_sup_left : x ≤ x ⊔ b) le_top
      (fun h => hnbx (le_sup_right.trans h))
  have hcb : c ⊔ b = ⊤ := by
    rw [← sup_assoc, sup_eq_left.mpr hxc] at hcb_top
    exact hcb_top
  have hnbc' : ¬ b ≤ c := fun hbc => hnbc (sup_le hxc hbc)
  have hbc_inf : b ⊓ c = ⊥ := disjoint_iff.mp (hb_atom.not_le_iff_disjoint.mp hnbc')
  have hcov_top : c ⋖ (⊤ : L) := by
    have h := covBy_sup_of_inf_covBy_left (hbc_inf.symm ▸ hb_atom.bot_covBy)
    rwa [sup_comm, hcb] at h
  exact hnbc' (hbm.trans (hm ⟨covBy_top_iff.mp hcov_top, hxc⟩))

private theorem mu_subtype {P : Type u} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] {s : Set P} [DecidablePred (· ∈ s)] (hs : s.OrdConnected) (x y : s) :
    IncidenceAlgebra.mu ℤ x y = IncidenceAlgebra.mu ℤ x.val y.val := by
  classical
  let ν : IncidenceAlgebra ℤ s :=
    ⟨fun u v => IncidenceAlgebra.mu ℤ u.val v.val,
     fun u v h => IncidenceAlgebra.apply_eq_zero_of_not_le (show ¬ u.val ≤ v.val from h)
       (IncidenceAlgebra.mu ℤ)⟩
  have hmul : ν * IncidenceAlgebra.zeta ℤ = 1 := by
    ext u v
    simp only [IncidenceAlgebra.mul_apply, IncidenceAlgebra.zeta_apply, IncidenceAlgebra.one_apply,
      ν, IncidenceAlgebra.coe_mk]
    have hsum : ∑ w ∈ Icc u v,
        IncidenceAlgebra.mu ℤ u.val w.val * (if w ≤ v then (1 : ℤ) else 0) =
        ∑ w ∈ Icc u.val v.val, IncidenceAlgebra.mu ℤ u.val w := by
      have hmap := Finset.map_subtype_embedding_Icc (p := (· ∈ s)) u v
        fun _ _ _ h1 h2 ha hb => hs.out ha hb ⟨h1, h2⟩
      rw [← hmap, sum_map]
      refine sum_congr rfl fun w hw => ?_
      simp only [(mem_Icc.mp hw).2, ↓reduceIte, mul_one, Function.Embedding.coe_subtype]
    rw [hsum, IncidenceAlgebra.sum_Icc_mu_right]
    simp only [Subtype.ext_iff]
  have heq : ν = IncidenceAlgebra.mu ℤ := left_inv_eq_right_inv hmul IncidenceAlgebra.zeta_mul_mu
  exact (congrFun (congrFun (congrArg DFunLike.coe heq) x) y).symm

private theorem height_natCast_toNat {L : Type u} [Preorder L] [Finite L] (x : L) :
    ((Order.height x).toNat : ℕ∞) = Order.height x :=
  ENat.natCast_toNat (height_lt_top_of_finite x).ne

private theorem height_toNat_mono {L : Type u} [Preorder L] [Finite L] {x y : L} (h : x ≤ y) :
    (Order.height x).toNat ≤ (Order.height y).toNat :=
  Nat.cast_le.mp (by rw [height_natCast_toNat, height_natCast_toNat]; exact Order.height_mono h)

private theorem height_toNat_strictMono {L : Type u} [Preorder L] [Finite L] {x y : L} (h : x < y) :
    (Order.height x).toNat < (Order.height y).toNat :=
  Nat.cast_lt.mp (by
    rw [height_natCast_toNat, height_natCast_toNat]
    exact Order.height_strictMono h (height_lt_top_of_finite x))

/-- Rota's strict Möbius sign-alternation theorem for locally finite atomistic upper semimodular
lattices with `⊥`. -/
theorem mu_geometric_sign_pos {L : Type u} [Lattice L] [OrderBot L] [LocallyFiniteOrder L]
    [DecidableEq L] [IsAtomistic L] [IsUpperModularLattice L] {x y : L} (hxy : x ≤ y) :
    0 < (-1 : ℤ) ^ ((Order.height y).toNat - (Order.height x).toNat) *
      IncidenceAlgebra.mu ℤ x y := by
  classical
  have : IsAtomistic (Set.Iic y) := ⟨fun u =>
    ⟨{a : Set.Iic y | IsAtom a ∧ a ≤ u},
     ⟨fun _ ha => ha.2, fun w hw => (isLUB_atoms_le u.val).2 fun a ⟨ha, hau⟩ =>
       hw ⟨ha.Iic (hau.trans u.prop), hau⟩⟩,
     fun _ ha => ha.1⟩⟩
  have hcov_iff {a b : Set.Iic y} : a.val ⋖ b.val ↔ a ⋖ b :=
    Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Set.Iic y))
      (show (Set.range (OrderEmbedding.subtype (· ∈ Set.Iic y))).OrdConnected by
        rw [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype]
        exact Set.ordConnected_Iic)
  have : IsUpperModularLattice (Set.Iic y) :=
    ⟨fun h => hcov_iff.mp (covBy_sup_of_inf_covBy_left (hcov_iff.mpr h))⟩
  have hheight (z : Set.Iic y) : Order.height z = Order.height z.val :=
    le_antisymm
      (Order.height_le_iff.mpr fun p hp =>
        Order.length_le_height (p := ⟨p.length, fun i => (p i).val, fun i => p.step i⟩) hp)
      (Order.height_le_iff.mpr fun p hp => by
        let q : LTSeries (Set.Iic y) :=
          ⟨p.length, fun i => ⟨p i, (p.monotone (Fin.le_last i)).trans (hp.trans z.prop)⟩,
            fun i => p.step i⟩
        exact Order.length_le_height (p := q) hp)
  rw [← hheight ⟨y, le_rfl⟩, ← hheight ⟨x, hxy⟩,
    ← mu_subtype Set.ordConnected_Iic (⟨x, hxy⟩ : Set.Iic y) ⟨y, le_rfl⟩]
  suffices h : ∀ (d : ℕ) (u v : Set.Iic y), u ≤ v →
      (Order.height v).toNat - (Order.height u).toNat = d →
      0 < (-1 : ℤ) ^ d * IncidenceAlgebra.mu ℤ u v from h _ ⟨x, hxy⟩ ⟨y, le_rfl⟩ hxy rfl
  intro d
  induction d with
  | zero =>
    intro u v huv hd0
    have huv_eq : u = v := huv.eq_of_not_lt fun hlt =>
      Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp hd0) (height_toNat_strictMono hlt)
    subst huv_eq
    simp only [pow_zero, IncidenceAlgebra.mu_self, mul_one, zero_lt_one]
  | succ k ih =>
    intro u v huv hd
    have huv_lt : u < v := lt_of_le_of_ne huv fun h => by
      subst h
      omega
    obtain ⟨a, hua_cov, hav⟩ := exists_covBy_le_of_lt huv_lt
    have : Fact (u ≤ v) := ⟨huv⟩
    have hw := weisner_sum_join_eq_zero (L := Set.Icc u v)
      (a := ⟨a, hua_cov.le, hav⟩) (show (⊥ : Set.Icc u v) < _ from hua_cov.lt) ⊤
    have hw' : ∑ z ∈ (Icc u v).filter (· ⊔ a = v), IncidenceAlgebra.mu ℤ u z = 0 := by
      rw [← hw]
      symm
      refine sum_bij (fun w _ => w.val)
        (fun w hw => mem_filter.mpr
          ⟨mem_Icc.mpr w.property, congrArg Subtype.val (mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, mem_Icc.mp (mem_filter.mp hz).1⟩,
          mem_filter.mpr ⟨mem_Iic.mpr le_top, Subtype.ext (mem_filter.mp hz).2⟩, rfl⟩)
        fun w _ => by rw [mu_subtype Set.ordConnected_Icc (⊥ : Set.Icc u v) w, Set.Icc.coe_bot]
    have hv_in : v ∈ (Icc u v).filter (· ⊔ a = v) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨huv, le_rfl⟩, sup_eq_left.mpr hav⟩
    rw [← add_sum_erase _ _ hv_in] at hw'
    rw [eq_neg_of_add_eq_zero_left hw', pow_succ, mul_neg, mul_comm _ (-1 : ℤ), neg_one_mul,
      neg_mul, neg_neg, mul_sum]
    obtain ⟨z₀, hz₀u, hz₀v, _, hz₀join⟩ :=
      exists_maximal_not_le_join_eq hua_cov.le hav hua_cov.lt.not_ge
    refine Finset.sum_pos (fun z hzS => ?_)
      ⟨z₀, mem_erase.mpr ⟨hz₀v.ne, mem_filter.mpr ⟨mem_Icc.mpr ⟨hz₀u, hz₀v.le⟩, hz₀join⟩⟩⟩
    obtain ⟨hz_ne, hz_f⟩ := mem_erase.mp hzS
    obtain ⟨hz_cc, hz_join⟩ := mem_filter.mp hz_f
    obtain ⟨huz, _⟩ := mem_Icc.mp hz_cc
    have hnaz : ¬ a ≤ z := fun haz => hz_ne ((sup_eq_left.mpr haz).symm.trans hz_join)
    have haz_inf : a ⊓ z = u :=
      ((le_inf hua_cov.le huz).eq_of_not_lt fun hlt =>
        hnaz (inf_eq_left.mp (inf_le_left.eq_of_not_lt fun hlt2 => hua_cov.2 hlt hlt2))).symm
    have hcov_zv : z ⋖ v := by
      have hc := covBy_sup_of_inf_covBy_left (haz_inf.symm ▸ hua_cov)
      rwa [sup_comm, hz_join] at hc
    have hrz := (covBy_iff_height_eq_add_one.mp hcov_zv).2
    rw [← height_natCast_toNat v, ← height_natCast_toNat z] at hrz
    have hrz_nat : (Order.height v).toNat = (Order.height z).toNat + 1 := by exact_mod_cast hrz
    have hru_le : (Order.height u).toNat ≤ (Order.height z).toNat := height_toNat_mono huz
    exact ih u z huz (by omega)

/-- Whitney numbers of the second kind `W_k(L) = Nat.card {x : L // Order.height x = k}` for a
finite partial order `L`. The `[Finite L]` guard ensures that `Nat.card` does not return `0` on an
infinite level set. -/
-- Finiteness restricts the public domain; `Nat.card` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def whitneySnd (L : Type u) [PartialOrder L] [Finite L] (k : ℕ) : ℕ :=
  Nat.card {x : L // Order.height x = k}

private theorem card_height_mem {L : Type u} [PartialOrder L] [Finite L] (s : Finset ℕ) :
    Nat.card {x : L // (Order.height x).toNat ∈ s} = ∑ i ∈ s, whitneySnd L i := by
  classical
  have : Fintype L := Fintype.ofFinite L
  simp only [whitneySnd, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← card_biUnion fun i _ j _ hij => disjoint_left.mpr fun x hxi hxj =>
    hij (Nat.cast_inj.mp ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hxj).2))]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [mem_filter, mem_univ, true_and, mem_biUnion]
  exact ⟨fun hx => ⟨(Order.height x).toNat, hx, (height_natCast_toNat x).symm⟩,
    fun ⟨i, hi, hxi⟩ => Nat.cast_inj.mp ((height_natCast_toNat x).trans hxi) ▸ hi⟩

/-- Dowling–Wilson top-heavy Whitney-number inequality for finite geometric lattices
[DowlingWilson1975, Theorem 2]: for every `k ≤ r(⊤)`,
`∑_{i ≤ k} W_i(L) ≤ ∑_{j ≤ k} W_{r - j}(L)`. -/
theorem dowling_wilson_top_heavy {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [IsAtomistic L] [IsUpperModularLattice L] {k : ℕ} (hk : k ≤ (Order.height (⊤ : L)).toNat) :
    ∑ i ∈ range (k + 1), whitneySnd L i ≤
      ∑ j ∈ range (k + 1), whitneySnd L ((Order.height (⊤ : L)).toNat - j) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder
  let r := (Order.height (⊤ : L)).toNat
  let Low := {x : L // (Order.height x).toNat ≤ k}
  let High := {y : L // r - k ≤ (Order.height y).toNat}
  let Φ : (Low → ℚ) →ₗ[ℚ] (High → ℚ) :=
    { toFun := fun f₀ y => ∑ x : Low, if x.val ≤ y.val then f₀ x else 0
      map_add' := fun _ _ => funext fun _ => by
        simp only [Pi.add_apply, ← sum_add_distrib, ite_add_zero]
      map_smul' := fun _ _ => funext fun _ => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f₀ hf₀
    have hf₀_zero : Φ f₀ = 0 := LinearMap.mem_ker.mp hf₀
    let f : L → ℚ := fun a => if ha : (Order.height a).toNat ≤ k then f₀ ⟨a, ha⟩ else 0
    let g : L → ℚ := fun z => ∑ a ∈ Iic z, f a
    let h : L → ℚ := fun z => (IncidenceAlgebra.mu ℤ z (⊤ : L) : ℚ) * g z
    have hg_high (z : L) (hz : r - k ≤ (Order.height z).toNat) : g z = 0 := by
      have hval := congrFun hf₀_zero ⟨z, hz⟩
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hval
      rw [← hval, ← sum_filter]
      have hfilt : g z = ∑ a ∈ (Iic z).filter fun a : L => (Order.height a).toNat ≤ k, f a :=
        (sum_filter_of_ne fun a _ hne => by_contra fun hnk => hne (dite_eq_right hnk)).symm
      rw [hfilt]
      symm
      exact sum_bij (fun x _ => x.val)
        (fun x hx => mem_filter.mpr ⟨mem_Iic.mpr (mem_filter.mp hx).2, x.property⟩)
        (fun _ _ _ _ he => Subtype.ext he)
        (fun a ha => ⟨⟨a, (mem_filter.mp ha).2⟩,
          mem_filter.mpr ⟨mem_univ _, mem_Iic.mp (mem_filter.mp ha).1⟩, rfl⟩)
        fun x _ => by simp only [f, x.property, ↓reduceDIte, Subtype.eta]
    have hsum_h (b : L) : (0 : ℚ) = ∑ z ∈ Ici b, h z := by
      by_cases hb_hi : r - k ≤ (Order.height b).toNat
      · exact (sum_eq_zero fun z hz => by
          have hle := height_toNat_mono (mem_Ici.mp hz)
          simp only [h, hg_high z (le_trans hb_hi hle), mul_zero]).symm
      · have hswap : ∑ z ∈ Ici b, h z = ∑ a ∈ univ.filter (· ⊔ b = ⊤), f a := by
          simp only [h, g, mul_sum]
          have hdom (z : L) : Iic z = univ.filter (· ≤ z) :=
            Finset.ext fun a => by simp only [mem_Iic, mem_filter, mem_univ, true_and]
          simp_rw [hdom, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          have heq : (∑ z ∈ Ici b, if a ≤ z then
                (IncidenceAlgebra.mu ℤ z (⊤ : L) : ℚ) * f a else 0) =
              (∑ z ∈ Icc (a ⊔ b) (⊤ : L), (IncidenceAlgebra.mu ℤ z (⊤ : L) : ℚ)) * f a := by
            rw [← sum_filter, sum_mul]
            refine sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
            simp only [mem_filter, mem_Ici, mem_Icc, le_top, and_true, sup_le_iff]
            exact and_comm
          rw [heq, ← Int.cast_sum, IncidenceAlgebra.sum_Icc_mu_left]
          by_cases hab : a ⊔ b = ⊤ <;> simp only [hab, ↓reduceIte, Int.cast_one, one_mul,
            Int.cast_zero, zero_mul]
        rw [hswap]
        refine (sum_eq_zero fun a ha => ?_).symm
        have hsub := height_sup_add_height_inf_le a b
        rw [(mem_filter.mp ha).2, ← height_natCast_toNat ⊤, ← height_natCast_toNat (a ⊓ b),
          ← height_natCast_toNat a, ← height_natCast_toNat b] at hsub
        have hsub_nat : r + (Order.height (a ⊓ b)).toNat ≤
            (Order.height a).toNat + (Order.height b).toNat := by exact_mod_cast hsub
        simp only [f, show ¬ (Order.height a).toNat ≤ k by omega, ↓reduceDIte]
    have hh_zero (z : L) : h z = 0 := by
      simpa only [smul_zero, sum_const_zero] using
        (moebius_inversion_right h (fun _ => 0)).mp hsum_h z
    have hg_zero (z : L) : (0 : ℚ) = ∑ a ∈ Iic z, f a := by
      have hpos := mu_geometric_sign_pos (L := L) (le_top : z ≤ ⊤)
      have hmu_ne : (IncidenceAlgebra.mu ℤ z (⊤ : L) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => by
        rw [h0, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      exact ((mul_eq_zero.mp (hh_zero z)).resolve_left hmu_ne).symm
    have hf_zero (a : L) : f a = 0 := by
      simpa only [smul_zero, sum_const_zero] using
        (moebius_inversion_left f (fun _ => 0)).mp hg_zero a
    ext x
    simpa only [f, x.property, ↓reduceDIte, Subtype.eta, Pi.zero_apply] using hf_zero x.val
  have hlow : Nat.card Low = ∑ i ∈ range (k + 1), whitneySnd L i :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_range_succ_iff.symm)).trans
      (card_height_mem (range (k + 1)))
  have hhigh : Nat.card High = ∑ j ∈ range (k + 1), whitneySnd L (r - j) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight
        (q := fun y : L => (Order.height y).toNat ∈ (range (k + 1)).image (r - ·)) fun y => by
      have hyr : (Order.height y).toNat ≤ r := height_toNat_mono le_top
      simp only [mem_image, mem_range]
      exact ⟨fun hy => ⟨r - (Order.height y).toNat, by omega, by omega⟩,
        fun ⟨j, hj, heq⟩ => by omega⟩),
      card_height_mem, sum_image]
    intro i hi j hj hij
    dsimp only [r] at hij
    have _ := mem_range.mp hi
    have _ := mem_range.mp hj
    omega
  have hdim := (LinearMap.range Φ).finrank_le
  rw [LinearMap.finrank_range_of_inj hΦ_inj, Module.finrank_fintype_fun_eq_card ℚ,
    Module.finrank_fintype_fun_eq_card ℚ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    hlow, hhigh] at hdim
  exact hdim

/-- Exact Whitney-number symmetry `W_k(L) = W_{r - k}(L)` for finite modular geometric lattices. -/
theorem whitneySnd_symm_of_modular {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [IsAtomistic L] [IsModularLattice L] {k : ℕ} (hk : k ≤ (Order.height (⊤ : L)).toNat) :
    whitneySnd L k = whitneySnd L ((Order.height (⊤ : L)).toNat - k) := by
  have : IsCoatomistic L := isCoatomistic_of_isAtomistic_isUpperModular
  have : IsAtomistic Lᵒᵈ := isCoatomistic_dual_iff_isAtomistic.mp inferInstance
  set r := (Order.height (⊤ : L)).toNat
  have hrank_dual (x : L) :
      Order.height (OrderDual.toDual x) + Order.height x = Order.height (⊤ : L) := by
    obtain ⟨s, hs1, hs2⟩ := exists_compositionSeries_dual (le_top : x ≤ ⊤)
    let sDual : CompositionSeries (Lᵒᵈ)ᵒᵈ :=
      { length := s.length
        toFun := fun i => OrderDual.toDual (s i.rev)
        step := fun i => by
          have hcov : s i.rev.castSucc ⋖ s i.rev.succ := s.step i.rev
          exact show OrderDual.toDual (s i.castSucc.rev) ⋖ OrderDual.toDual (s i.succ.rev) by
            rw [Fin.rev_castSucc, Fin.rev_succ]
            exact hcov.toDual }
    have hdual : Order.height (OrderDual.toDual x) = s.length :=
      height_eq_length_of_compositionSeries_dual (L := Lᵒᵈ) sDual
        (by
          rw [RelSeries.head]
          dsimp only [sDual]
          rw [Fin.rev_zero]
          exact congrArg OrderDual.toDual hs2)
        (by
          rw [RelSeries.last]
          dsimp only [sDual]
          rw [Fin.rev_last]
          exact congrArg OrderDual.toDual hs1)
    rw [height_add_compositionSeries_dual s hs1 hs2, hdual, add_comm]
  have hW_dual (j : ℕ) (hj : j ≤ r) : whitneySnd Lᵒᵈ j = whitneySnd L (r - j) := by
    refine Nat.card_congr
      { toFun := fun u => ⟨OrderDual.ofDual u.val, ?_⟩
        invFun := fun x => ⟨OrderDual.toDual x.val, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have hsum := hrank_dual (OrderDual.ofDual u.val)
      rw [OrderDual.toDual_ofDual, u.property, ← height_natCast_toNat _,
        ← height_natCast_toNat ⊤] at hsum
      have : j + (Order.height (OrderDual.ofDual u.val)).toNat = r := by exact_mod_cast hsum
      rw [← height_natCast_toNat _]
      exact_mod_cast show (Order.height (OrderDual.ofDual u.val)).toNat = r - j by omega
    · have hsum := hrank_dual x.val
      rw [x.property, ← height_natCast_toNat _, ← height_natCast_toNat ⊤] at hsum
      have : (Order.height (OrderDual.toDual x.val)).toNat + (r - j) = r := by exact_mod_cast hsum
      rw [← height_natCast_toNat _]
      exact_mod_cast show (Order.height (OrderDual.toDual x.val)).toNat = j by omega
  have hr_dual_top : (Order.height (⊤ : Lᵒᵈ)).toNat = r := by
    have h := hrank_dual (⊥ : L)
    rw [Order.height_bot, add_zero] at h
    exact congrArg ENat.toNat h
  have hsum_eq (m : ℕ) (hm : m ≤ r) :
      ∑ i ∈ range (m + 1), whitneySnd L i = ∑ j ∈ range (m + 1), whitneySnd L (r - j) := by
    apply le_antisymm (dowling_wilson_top_heavy (L := L) hm)
    have hdw := dowling_wilson_top_heavy (L := Lᵒᵈ) (k := m) (hr_dual_top.symm ▸ hm)
    rw [hr_dual_top] at hdw
    have hlhs : ∑ i ∈ range (m + 1), whitneySnd Lᵒᵈ i =
        ∑ i ∈ range (m + 1), whitneySnd L (r - i) :=
      sum_congr rfl fun i hi => hW_dual i (le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hm)
    have hrhs : ∑ j ∈ range (m + 1), whitneySnd Lᵒᵈ (r - j) =
        ∑ j ∈ range (m + 1), whitneySnd L j :=
      sum_congr rfl fun j hj => by
        have hj_le : j ≤ r := le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) hm
        rw [hW_dual (r - j) (Nat.sub_le r j), Nat.sub_sub_self hj_le]
    rwa [hlhs, hrhs] at hdw
  cases k with
  | zero =>
    simpa only [Nat.zero_add, range_one, sum_singleton, Nat.sub_zero] using
      hsum_eq 0 (Nat.zero_le r)
  | succ k' =>
    have h1 := hsum_eq (k' + 1) hk
    have h2 := hsum_eq k' (Nat.le_of_succ_le hk)
    rw [sum_range_succ _ (k' + 1), sum_range_succ _ (k' + 1), h2] at h1
    exact Nat.add_left_cancel h1

private theorem whitneySnd_zero_and_top {L : Type u} [PartialOrder L] [BoundedOrder L] [Finite L] :
    whitneySnd L 0 = 1 ∧ whitneySnd L (Order.height (⊤ : L)).toNat = 1 := by
  have heq_top {x : L} (hx : Order.height x = (Order.height (⊤ : L)).toNat) : x = ⊤ :=
    le_top.eq_of_not_lt fun hlt =>
      lt_irrefl _ (hx ▸ height_natCast_toNat (⊤ : L) ▸
        Order.height_strictMono hlt (height_lt_top_of_finite x))
  exact ⟨Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨_, hx⟩ ⟨_, hy⟩ => Subtype.ext
      ((Order.height_eq_zero.mp hx).eq_bot.trans (Order.height_eq_zero.mp hy).eq_bot.symm)⟩,
      ⟨⟨⊥, Order.height_bot L⟩⟩⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨_, hx⟩ ⟨_, hy⟩ =>
      Subtype.ext ((heq_top hx).trans (heq_top hy).symm)⟩,
      ⟨⟨⊤, (height_natCast_toNat ⊤).symm⟩⟩⟩⟩

private structure TruncGeom (L : Type u) [PartialOrder L] [OrderTop L] (k : ℕ) where
  val : L
  prop : Order.height val ≤ k ∨ val = ⊤

private theorem TruncGeom.ext_val {L : Type u} [PartialOrder L] [OrderTop L] {k : ℕ}
    {u v : TruncGeom L k} (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl

private instance instFiniteTruncGeom {L : Type u} [PartialOrder L] [OrderTop L] [Finite L]
    (k : ℕ) : Finite (TruncGeom L k) :=
  Finite.of_injective TruncGeom.val fun _ _ => TruncGeom.ext_val

open scoped Classical in
private noncomputable instance instLatticeTruncGeom {L : Type u} [Lattice L] [OrderTop L] (k : ℕ) :
    Lattice (TruncGeom L k) where
  le u v := u.val ≤ v.val
  le_refl u := le_refl u.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := TruncGeom.ext_val (le_antisymm h1 h2)
  sup u v :=
    if h : Order.height (u.val ⊔ v.val) ≤ k then ⟨u.val ⊔ v.val, Or.inl h⟩ else ⟨⊤, Or.inr rfl⟩
  le_sup_left u v := by
    by_cases h : Order.height (u.val ⊔ v.val) ≤ k
    · simp only [h, ↓reduceDIte]; exact le_sup_left
    · simp only [h, ↓reduceDIte]; exact le_top
  le_sup_right u v := by
    by_cases h : Order.height (u.val ⊔ v.val) ≤ k
    · simp only [h, ↓reduceDIte]; exact le_sup_right
    · simp only [h, ↓reduceDIte]; exact le_top
  sup_le u v w huw hvw := by
    by_cases h : Order.height (u.val ⊔ v.val) ≤ k
    · simp only [h, ↓reduceDIte]; exact sup_le huw hvw
    · simp only [h, ↓reduceDIte]
      rcases w.prop with hwk | hwtop
      · exact False.elim (h ((Order.height_mono (sup_le huw hvw)).trans hwk))
      · exact le_of_eq hwtop.symm
  inf u v := ⟨u.val ⊓ v.val, by
    rcases u.prop with huk | hutop
    · exact Or.inl ((Order.height_mono inf_le_left).trans huk)
    · rcases v.prop with hvk | hvtop
      · exact Or.inl ((Order.height_mono inf_le_right).trans hvk)
      · exact Or.inr (by rw [hutop, hvtop, top_inf_eq])⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2

private instance instBoundedOrderTruncGeom {L : Type u} [Lattice L] [BoundedOrder L] (k : ℕ) :
    BoundedOrder (TruncGeom L k) where
  top := ⟨⊤, Or.inr rfl⟩
  le_top _ := le_top
  bot := ⟨⊥, Or.inl (by rw [Order.height_bot]; exact bot_le)⟩
  bot_le _ := bot_le

private theorem truncGeom_covBy_iff {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [IsUpperModularLattice L] {k : ℕ} (hkr : k + 1 ≤ (Order.height (⊤ : L)).toNat)
    (u v : TruncGeom L k) :
    u ⋖ v ↔ (Order.height u.val < k ∧ u.val ⋖ v.val) ∨ (Order.height u.val = k ∧ v = ⊤) := by
  have hprop_iff (w : TruncGeom L k) : w ≠ ⊤ ↔ Order.height w.val ≤ k :=
    ⟨fun hne => w.prop.resolve_right fun h => hne (TruncGeom.ext_val h),
     fun hle htop => by
      have hwt : w.val = ⊤ := congrArg TruncGeom.val htop
      rw [hwt, ← height_natCast_toNat ⊤] at hle
      have : (Order.height (⊤ : L)).toNat ≤ k := by exact_mod_cast hle
      omega⟩
  have hlt_iff (a b : TruncGeom L k) : a < b ↔ a.val < b.val :=
    ⟨fun h => lt_of_le_of_ne h.le fun he => h.ne (TruncGeom.ext_val he),
     fun h => lt_of_le_of_ne h.le fun he => h.ne (congrArg TruncGeom.val he)⟩
  refine ⟨fun hcov => ?_, fun h => ?_⟩
  · have hu_ne : u ≠ ⊤ := fun h => hcov.lt.ne (h.trans (top_unique (h ▸ hcov.le)).symm)
    have huk : Order.height u.val ≤ k := (hprop_iff u).mp hu_ne
    rcases lt_or_eq_of_le huk with hlt_k | heq_k
    · left
      obtain ⟨z, huz_cov, hzv⟩ := exists_covBy_le_of_lt ((hlt_iff u v).mp hcov.lt)
      have hrz := (covBy_iff_height_eq_add_one.mp huz_cov).2
      rw [← height_natCast_toNat z, ← height_natCast_toNat u.val] at hrz
      have hlt_nat : (Order.height u.val).toNat < k :=
        Nat.cast_lt.mp ((height_natCast_toNat u.val).symm ▸ hlt_k)
      have hrz_le : Order.height z ≤ k := by
        rw [← height_natCast_toNat z]
        have : (Order.height z).toNat = (Order.height u.val).toNat + 1 := by exact_mod_cast hrz
        exact_mod_cast show (Order.height z).toNat ≤ k by omega
      let zT : TruncGeom L k := ⟨z, Or.inl hrz_le⟩
      have hzeq : zT = v := TruncGeom.ext_val (hzv.eq_of_not_lt fun hlt =>
        hcov.2 ((hlt_iff u zT).mpr huz_cov.lt) ((hlt_iff zT v).mpr hlt))
      exact ⟨hlt_k, congrArg TruncGeom.val hzeq ▸ huz_cov⟩
    · right
      refine ⟨heq_k, by_contra fun hv_ne => ?_⟩
      have hlt_r := Order.height_strictMono ((hlt_iff u v).mp hcov.lt)
        (height_lt_top_of_finite u.val)
      exact (heq_k ▸ hlt_r).not_ge ((hprop_iff v).mp hv_ne)
  · rcases h with ⟨_, hcov_L⟩ | ⟨heq_k, rfl⟩
    · exact ⟨(hlt_iff u v).mpr hcov_L.lt, fun z h1 h2 =>
        hcov_L.2 ((hlt_iff u z).mp h1) ((hlt_iff z v).mp h2)⟩
    · refine ⟨lt_of_le_of_ne le_top ((hprop_iff u).mpr (le_of_eq heq_k)), fun z h1 h2 => ?_⟩
      have hlt_r := Order.height_strictMono ((hlt_iff u z).mp h1)
        (height_lt_top_of_finite u.val)
      exact (heq_k ▸ hlt_r).not_ge ((hprop_iff z).mp h2.ne)

private theorem truncGeom_isGeometric {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [IsAtomistic L] [IsUpperModularLattice L] {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k + 1 ≤ (Order.height (⊤ : L)).toNat) :
    IsAtomistic (TruncGeom L k) ∧ IsUpperModularLattice (TruncGeom L k) := by
  have hcov := truncGeom_covBy_iff hkr
  refine ⟨⟨fun u => ⟨{a : TruncGeom L k | IsAtom a ∧ a ≤ u}, ⟨fun _ ha => ha.2, fun w hw => ?_⟩,
      fun _ ha => ha.1⟩⟩, ⟨fun {u v} h => ?_⟩⟩
  · change u.val ≤ w.val
    rw [le_iff_atom_le_imp]
    intro b hb hbu
    have hrb : Order.height b = 1 := by
      simpa only [Order.height_bot, zero_add] using (covBy_iff_height_eq_add_one.mp hb.bot_covBy).2
    let bT : TruncGeom L k := ⟨b, Or.inl (hrb.symm ▸ Nat.cast_le.mpr hk1)⟩
    have hbT_atom : IsAtom bT := bot_covBy_iff.mp ((hcov ⊥ bT).mpr (Or.inl
      ⟨by change Order.height (⊥ : L) < k; rw [Order.height_bot]; exact_mod_cast hk1,
        hb.bot_covBy⟩))
    exact hw ⟨hbT_atom, hbu⟩
  · rw [hcov] at h ⊢
    rcases h with ⟨_, hcov_L⟩ | ⟨heq_inf, hu_top⟩
    · have hcov_sup_L : v.val ⋖ u.val ⊔ v.val := covBy_sup_of_inf_covBy_left hcov_L
      have hv_ne : v ≠ ⊤ := fun h => hcov_L.lt.ne (h ▸ inf_top_eq u.val)
      have hvk : Order.height v.val ≤ k := v.prop.resolve_right fun h => hv_ne (TruncGeom.ext_val h)
      have hr_sup := (covBy_iff_height_eq_add_one.mp hcov_sup_L).2
      rcases lt_or_eq_of_le hvk with hv_lt | hv_eq
      · left
        have hsup_le_k : Order.height (u.val ⊔ v.val) ≤ k := by
          have hv_nat : (Order.height v.val).toNat < k :=
            Nat.cast_lt.mp ((height_natCast_toNat v.val).symm ▸ hv_lt)
          rw [hr_sup, ← height_natCast_toNat v.val]
          exact_mod_cast show (Order.height v.val).toNat + 1 ≤ k by omega
        have hsup_val : (u ⊔ v).val = u.val ⊔ v.val := by
          change (if h : Order.height (u.val ⊔ v.val) ≤ k
            then (⟨u.val ⊔ v.val, Or.inl h⟩ : TruncGeom L k) else ⟨⊤, Or.inr rfl⟩).val = _
          simp only [hsup_le_k, ↓reduceDIte]
        exact ⟨hv_lt, hsup_val.symm ▸ hcov_sup_L⟩
      · right
        have hsup_not_le : ¬ Order.height (u.val ⊔ v.val) ≤ k := by
          rw [hr_sup, hv_eq]
          exact_mod_cast Nat.not_succ_le_self k
        have hsup_top : u ⊔ v = ⊤ := by
          change (if h : Order.height (u.val ⊔ v.val) ≤ k
            then (⟨u.val ⊔ v.val, Or.inl h⟩ : TruncGeom L k) else ⟨⊤, Or.inr rfl⟩) = ⊤
          simp only [hsup_not_le, ↓reduceDIte]
          rfl
        exact ⟨hv_eq, hsup_top⟩
    · subst hu_top
      exact Or.inr ⟨(top_inf_eq v.val) ▸ heq_inf, top_sup_eq v⟩

private theorem truncGeom_isGeometric_and_whitney {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [IsAtomistic L] [IsUpperModularLattice L] {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k + 1 ≤ (Order.height (⊤ : L)).toNat) :
    IsAtomistic (TruncGeom L k) ∧ IsUpperModularLattice (TruncGeom L k) ∧
      (Order.height (⊤ : TruncGeom L k)).toNat = k + 1 ∧
      whitneySnd (TruncGeom L k) 1 = whitneySnd L 1 ∧
      whitneySnd (TruncGeom L k) k = whitneySnd L k := by
  have hcov := truncGeom_covBy_iff hkr
  obtain ⟨hatomistic, hupper⟩ := truncGeom_isGeometric (L := L) hk1 hkr
  have hrank_le_k (u : TruncGeom L k) (huk : Order.height u.val ≤ k) :
      Order.height u = Order.height u.val := by
    obtain ⟨s, hs1, hs2⟩ := exists_compositionSeries_dual (bot_le : (⊥ : L) ≤ u.val)
    have hsi_le (i : Fin (s.length + 1)) : Order.height (OrderDual.ofDual (s i)) ≤ k := by
      have hle := s.head_le i
      rw [hs1] at hle
      exact (Order.height_mono (show OrderDual.ofDual (s i) ≤ u.val from hle)).trans huk
    let sT : CompositionSeries (TruncGeom L k)ᵒᵈ :=
      { length := s.length
        toFun := fun i => OrderDual.toDual ⟨OrderDual.ofDual (s i), Or.inl (hsi_le i)⟩
        step := fun i => by
          have hstep := (s.step i).ofDual
          refine ((hcov _ _).mpr (Or.inl ⟨?_, hstep⟩)).toDual
          exact lt_of_lt_of_le (Order.height_strictMono hstep.lt (height_lt_top_of_finite _))
            (hsi_le i.castSucc) }
    rw [height_eq_length_of_compositionSeries_dual sT
      (congrArg OrderDual.toDual (TruncGeom.ext_val (congrArg OrderDual.ofDual hs1)))
      (congrArg OrderDual.toDual (TruncGeom.ext_val (congrArg OrderDual.ofDual hs2))),
      height_eq_length_of_compositionSeries_dual s hs1 hs2]
  have hrank_topT : Order.height (⊤ : TruncGeom L k) = k + 1 := by
    have hk_lt : (k : ℕ∞) < Order.height (⊤ : L) :=
      height_natCast_toNat (⊤ : L) ▸ Nat.cast_lt.mpr hkr
    obtain ⟨w, _, hwk⟩ := (Order.coe_lt_height_iff (height_lt_top_of_finite (⊤ : L))).mp hk_lt
    let wT : TruncGeom L k := ⟨w, Or.inl (le_of_eq hwk)⟩
    have hcov_wT : wT ⋖ (⊤ : TruncGeom L k) := (hcov wT ⊤).mpr (Or.inr ⟨hwk, rfl⟩)
    rw [(covBy_iff_height_eq_add_one.mp hcov_wT).2, hrank_le_k wT (le_of_eq hwk), hwk]
  have hW_eq (j : ℕ) (hjk : j ≤ k) : whitneySnd (TruncGeom L k) j = whitneySnd L j := by
    refine Nat.card_congr
      { toFun := fun u => ⟨u.val.val, ?_⟩
        invFun := fun x => ⟨⟨x.val, Or.inl (x.property.symm ▸ Nat.cast_le.mpr hjk)⟩, ?_⟩
        left_inv := fun _ => Subtype.ext (TruncGeom.ext_val rfl)
        right_inv := fun _ => Subtype.ext rfl }
    · have hu_ne : u.val ≠ ⊤ := fun h => by
        have h1 := u.property
        rw [h, hrank_topT] at h1
        have : k + 1 = j := Nat.cast_inj.mp h1
        omega
      have huk := u.val.prop.resolve_right fun h => hu_ne (TruncGeom.ext_val h)
      rw [← hrank_le_k u.val huk, u.property]
    · rw [hrank_le_k _ (x.property.symm ▸ Nat.cast_le.mpr hjk), x.property]
  refine ⟨hatomistic, hupper, ?_, hW_eq 1 hk1, hW_eq k le_rfl⟩
  rw [hrank_topT]
  exact ENat.toNat_natCast (k + 1)

/-- Greene's generalized de Bruijn–Erdős atom-coatom inequality and truncation bound for finite
geometric lattices: `W_1 ≤ W_{r - 1}` and `W_1 ≤ W_k` for all `1 ≤ k < r`. -/
theorem greene_atoms_le_coatoms_and_whitneySnd {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [IsAtomistic L] [IsUpperModularLattice L] :
    (1 ≤ (Order.height (⊤ : L)).toNat →
      whitneySnd L 1 ≤ whitneySnd L ((Order.height (⊤ : L)).toNat - 1)) ∧
    (∀ k : ℕ, 1 ≤ k → k + 1 ≤ (Order.height (⊤ : L)).toNat →
      whitneySnd L 1 ≤ whitneySnd L k) := by
  have h1 : ∀ {M : Type u} [Lattice M] [BoundedOrder M] [Finite M]
      [IsAtomistic M] [IsUpperModularLattice M],
      1 ≤ (Order.height (⊤ : M)).toNat →
      whitneySnd M 1 ≤ whitneySnd M ((Order.height (⊤ : M)).toNat - 1) := by
    intro M _ _ _ _ _ hr1
    have hdw := dowling_wilson_top_heavy (L := M) (k := 1) hr1
    have h0t := whitneySnd_zero_and_top (L := M)
    rw [sum_range_succ, range_one, sum_singleton, sum_range_succ, range_one, sum_singleton,
      Nat.sub_zero, h0t.1, h0t.2] at hdw
    omega
  refine ⟨h1, fun k hk1 hkr => ?_⟩
  obtain ⟨_, _, hrT, hW1, hWk⟩ := truncGeom_isGeometric_and_whitney (L := L) hk1 hkr
  have hineq := h1 (M := TruncGeom L k) (by rw [hrT]; omega)
  rwa [hrT, Nat.add_sub_cancel, hW1, hWk] at hineq

/-! #### Geometric-lattice instances and witnesses (`B_n`, `Π_n`, `U_{3, 4}`, `PG(2, 2)`) -/

/-- Every finite subset lattice `Finset α` is atomistic. -/
instance instIsAtomisticFinset {α : Type u} : IsAtomistic (Finset α) where
  isLUB_atoms s :=
    ⟨{A : Finset α | ∃ a ∈ s, A = {a}},
     ⟨by rintro A ⟨a, ha, rfl⟩; exact singleton_subset_iff.mpr ha,
      fun t ht a ha => singleton_subset_iff.mp (ht ⟨a, ha, rfl⟩)⟩,
     by rintro A ⟨a, _, rfl⟩; exact Finset.isAtom_singleton a⟩

private theorem height_finset {α : Type u} [Finite α] (S : Finset α) :
    Order.height S = #S := by
  classical
  have : Fintype α := Fintype.ofFinite α
  induction S using Finset.induction with
  | empty => exact Order.height_bot (Finset α)
  | insert a T haT ih =>
    rw [(covBy_iff_height_eq_add_one.mp (Finset.covBy_insert haT)).2, ih,
      card_insert_of_notMem haT, Nat.cast_add, Nat.cast_one]

private def setoidMerge {α : Type u} (p : Setoid α) (a b : α) : Setoid α where
  r x y := p x y ∨ (p x a ∧ p y b) ∨ (p x b ∧ p y a)
  iseqv :=
    ⟨fun x => Or.inl (p.refl' x),
     fun h => h.elim (fun h1 => Or.inl (p.symm' h1))
       (fun h2 => h2.elim (fun ⟨hxa, hyb⟩ => Or.inr (Or.inr ⟨hyb, hxa⟩))
         (fun ⟨hxb, hya⟩ => Or.inr (Or.inl ⟨hya, hxb⟩))),
     fun h1 h2 => by
       rcases h1 with hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩ <;>
         rcases h2 with hyz | ⟨hya', hzb⟩ | ⟨hyb', hza⟩
       · exact Or.inl (p.trans' hxy hyz)
       · exact Or.inr (Or.inl ⟨p.trans' hxy hya', hzb⟩)
       · exact Or.inr (Or.inr ⟨p.trans' hxy hyb', hza⟩)
       · exact Or.inr (Or.inl ⟨hxa, p.trans' (p.symm' hyz) hyb⟩)
       · exact Or.inr (Or.inl ⟨hxa, hzb⟩)
       · exact Or.inl (p.trans' hxa (p.symm' hza))
       · exact Or.inr (Or.inr ⟨hxb, p.trans' (p.symm' hyz) hya⟩)
       · exact Or.inl (p.trans' hxb (p.symm' hzb))
       · exact Or.inr (Or.inr ⟨hxb, hza⟩)⟩

private theorem setoidMerge_covBy {α : Type u} {p : Setoid α} {a b : α} (h : ¬ p a b) :
    p ⋖ setoidMerge p a b := by
  have hle : p ≤ setoidMerge p a b := fun _ _ hxy => Or.inl hxy
  refine ⟨lt_of_le_of_ne hle fun heq => h (heq.symm ▸ Or.inr (Or.inl ⟨p.refl' a, p.refl' b⟩)),
    fun r hpr hrm => ?_⟩
  have hex : ∃ u v, r u v ∧ ¬ p u v := by
    by_contra hno; push Not at hno; exact hpr.not_ge fun u v huv => hno u v huv
  obtain ⟨u, v, huv_r, huv_np⟩ := hex
  have hr_ab : r a b := by
    rcases (hrm.le huv_r) with h1 | ⟨hua, hvb⟩ | ⟨hub, hva⟩
    · exact False.elim (huv_np h1)
    · exact r.trans' (hpr.le (p.symm' hua)) (r.trans' huv_r (hpr.le hvb))
    · exact r.symm' (r.trans' (hpr.le (p.symm' hub)) (r.trans' huv_r (hpr.le hva)))
  exact hrm.not_ge fun x y hxy => by
    rcases hxy with h1 | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · exact hpr.le h1
    · exact r.trans' (hpr.le hxa) (r.trans' hr_ab (hpr.le (p.symm' hyb)))
    · exact r.trans' (hpr.le hxb) (r.trans' (r.symm' hr_ab) (hpr.le (p.symm' hya)))

private theorem setoid_covBy_iff {α : Type u} {p q : Setoid α} :
    p ⋖ q ↔ ∃ a b : α, ¬ p a b ∧ q = setoidMerge p a b := by
  refine ⟨fun hcov => ?_, fun ⟨a, b, hab, hq⟩ => hq ▸ setoidMerge_covBy hab⟩
  have hex : ∃ a b, q a b ∧ ¬ p a b := by
    by_contra hno; push Not at hno; exact hcov.lt.not_ge fun x y h => hno x y h
  obtain ⟨a, b, hqab, hnpab⟩ := hex
  refine ⟨a, b, hnpab, ?_⟩
  have hle : setoidMerge p a b ≤ q := fun x y hxy => by
    rcases hxy with h1 | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · exact hcov.le h1
    · exact q.trans' (hcov.le hxa) (q.trans' hqab (hcov.le (p.symm' hyb)))
    · exact q.trans' (hcov.le hxb) (q.trans' (q.symm' hqab) (hcov.le (p.symm' hya)))
  exact (hle.eq_of_not_lt fun h => hcov.2 (setoidMerge_covBy hnpab).lt h).symm

/-- Every partition lattice `Setoid α` is atomistic. -/
instance instIsAtomisticSetoid {α : Type u} : IsAtomistic (Setoid α) where
  isLUB_atoms p :=
    ⟨{q : Setoid α | ∃ a b : α, a ≠ b ∧ p a b ∧ q = setoidMerge ⊥ a b},
     ⟨by
        rintro q ⟨a, b, _, hab, rfl⟩ x y hxy
        rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact p.refl' x
        · exact hab
        · exact p.symm' hab,
      fun r hr x y hxy => by
        by_cases heq : x = y
        · exact heq ▸ r.refl' x
        · exact hr ⟨x, y, heq, hxy, rfl⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
     by
        rintro q ⟨a, b, hab, _, rfl⟩
        exact bot_covBy_iff.mp (setoidMerge_covBy hab)⟩

/-- Every partition lattice `Setoid α` is upper semimodular. -/
instance instIsUpperModularLatticeSetoid {α : Type u} : IsUpperModularLattice (Setoid α) where
  covBy_sup_of_inf_covBy {p q} hcov := by
    obtain ⟨a, b, hnpq, hp_eq⟩ := setoid_covBy_iff.mp hcov
    have hpab : p a b := hp_eq ▸ Or.inr (Or.inl ⟨(p ⊓ q).refl' a, (p ⊓ q).refl' b⟩)
    have hnqab : ¬ q a b := fun hqab => hnpq ⟨hpab, hqab⟩
    have hsup_eq : p ⊔ q = setoidMerge q a b := by
      refine le_antisymm (sup_le ?_ fun _ _ h => Or.inl h) ?_
      · intro x y hxy
        rw [hp_eq] at hxy
        rcases hxy with h1 | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · exact Or.inl h1.2
        · exact Or.inr (Or.inl ⟨hxa.2, hyb.2⟩)
        · exact Or.inr (Or.inr ⟨hxb.2, hya.2⟩)
      · intro x y hxy
        have hab_sup : (p ⊔ q) a b := (le_sup_left : p ≤ p ⊔ q) hpab
        rcases hxy with h1 | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · exact (le_sup_right : q ≤ p ⊔ q) h1
        · exact (p ⊔ q).trans' ((le_sup_right : q ≤ p ⊔ q) hxa)
            ((p ⊔ q).trans' hab_sup ((le_sup_right : q ≤ p ⊔ q) (q.symm' hyb)))
        · exact (p ⊔ q).trans' ((le_sup_right : q ≤ p ⊔ q) hxb)
            ((p ⊔ q).trans' ((p ⊔ q).symm' hab_sup) ((le_sup_right : q ≤ p ⊔ q) (q.symm' hya)))
    rw [hsup_eq]
    exact setoidMerge_covBy hnqab

private theorem blocks_setoidMerge {α : Type u} [Finite α] {p : Setoid α} {a b : α}
    (hab : ¬ p a b) :
    Cslib.SetPartition.blocks (setoidMerge p a b) + 1 = Cslib.SetPartition.blocks p := by
  classical
  have : Fintype (Quotient p) := Fintype.ofFinite _
  let g : α → Quotient p := fun x => if p x b then ⟦a⟧ else ⟦x⟧
  have hker : Setoid.ker g = setoidMerge p a b := Setoid.ext fun x y => by
    change (if p x b then (⟦a⟧ : Quotient p) else ⟦x⟧) = (if p y b then ⟦a⟧ else ⟦y⟧) ↔
      p x y ∨ (p x a ∧ p y b) ∨ (p x b ∧ p y a)
    by_cases hxb : p x b <;> by_cases hyb : p y b <;>
      simp only [hxb, hyb, ↓reduceIte, Quotient.eq, and_true, and_false, true_and, false_and,
        or_false, false_or, true_iff]
    · exact Or.inl (p.trans' hxb (p.symm' hyb))
    · exact ⟨fun h => Or.inr (p.symm' h), fun h => h.elim
        (fun hxy => False.elim (hyb (p.trans' (p.symm' hxy) hxb))) p.symm'⟩
    · exact ⟨Or.inr, fun h => h.elim (fun hxy => False.elim (hxb (p.trans' hxy hyb))) id⟩
  have hrange : Set.range g = {c : Quotient p | ¬ c = ⟦b⟧} := Set.ext fun c =>
    Quotient.inductionOn c fun x => by
      simp only [Set.mem_range, Set.mem_ofPred_eq, Quotient.eq, g]
      refine ⟨fun ⟨y, hy⟩ => ?_, fun hnb => ⟨x, by simp only [hnb, ↓reduceIte]⟩⟩
      by_cases hyb : p y b <;> simp only [hyb, ↓reduceIte, Quotient.eq] at hy
      · exact fun hxb => hab (p.trans' hy hxb)
      · exact fun hxb => hyb (p.trans' hy hxb)
  rw [← hker, Cslib.SetPartition.blocks_ker, hrange, Cslib.SetPartition.blocks,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change Fintype.card {c : Quotient p // ¬ c = ⟦b⟧} + 1 = Fintype.card (Quotient p)
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨⟦b⟧⟩)

private theorem height_setoid {α : Type u} [Finite α] (p : Setoid α) :
    Order.height p = ((Nat.card α - Cslib.SetPartition.blocks p : ℕ) : ℕ∞) := by
  induction p using WellFoundedLT.induction with | _ p ih =>
  rcases eq_or_ne p ⊥ with rfl | hne
  · rw [Order.height_bot, Cslib.SetPartition.blocks_bot, Nat.sub_self, Nat.cast_zero]
  · obtain ⟨q, hqp, _⟩ := exists_covBy_le_of_lt (α := (Setoid α)ᵒᵈ)
      (show OrderDual.toDual p < OrderDual.toDual (⊥ : Setoid α) from bot_lt_iff_ne_bot.mpr hne)
    obtain ⟨a, b, hab, rfl⟩ := setoid_covBy_iff.mp hqp.ofDual
    have hcov : OrderDual.ofDual q ⋖ setoidMerge (OrderDual.ofDual q) a b := hqp.ofDual
    have hb := blocks_setoidMerge hab
    have hle := Cslib.SetPartition.blocks_le_card (OrderDual.ofDual q)
    rw [(covBy_iff_height_eq_add_one.mp hcov).2, ih (OrderDual.ofDual q) hcov.lt]
    exact_mod_cast show Nat.card α - Cslib.SetPartition.blocks (OrderDual.ofDual q) + 1 =
      Nat.card α - Cslib.SetPartition.blocks (setoidMerge (OrderDual.ofDual q) a b) by omega

private def fin4Rep : Fin 2 × Fin 3 × Fin 4 → Fin 4 → Fin 4
  | (_, _, _), 0 => 0
  | (a, _, _), 1 => ⟨a.val, by omega⟩
  | (_, b, _), 2 => ⟨b.val, by omega⟩
  | (_, _, c), 3 => c

private theorem whitneySnd_setoid_fin4 (k : ℕ) :
    whitneySnd (Setoid (Fin 4)) k =
      #(univ.filter fun t : Fin 2 × Fin 3 × Fin 4 =>
        (∀ i, fin4Rep t (fin4Rep t i) = fin4Rep t i) ∧ 4 - #(univ.image (fin4Rep t)) = k) := by
  classical
  have hrep_le (t : Fin 2 × Fin 3 × Fin 4) (i : Fin 4) : fin4Rep t i ≤ i := by
    rcases t with ⟨a, b, c⟩
    fin_cases i <;> simp only [fin4Rep, Fin.le_iff_val_le_val] <;> omega
  let minRep (p : Setoid (Fin 4)) (i : Fin 4) : Fin 4 :=
    (univ.filter fun j : Fin 4 => p i j).min' ⟨i, mem_filter.mpr ⟨mem_univ i, p.refl' i⟩⟩
  have hmin_le (p : Setoid (Fin 4)) (i : Fin 4) : minRep p i ≤ i :=
    min'_le _ i (mem_filter.mpr ⟨mem_univ i, p.refl' i⟩)
  have hmin_rel (p : Setoid (Fin 4)) (i : Fin 4) : p i (minRep p i) :=
    (mem_filter.mp (min'_mem _ _)).2
  have hmin_ker (p : Setoid (Fin 4)) : Setoid.ker (minRep p) = p := Setoid.ext fun i j =>
    ⟨fun h => p.trans' (hmin_rel p i) (h ▸ p.symm' (hmin_rel p j)), fun hij => by
      have hf : univ.filter (fun m : Fin 4 => p i m) = univ.filter (fun m : Fin 4 => p j m) :=
        Finset.ext fun m => by
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => p.trans' (p.symm' hij) h, fun h => p.trans' hij h⟩
      simp only [Setoid.ker_def, minRep]
      congr 1⟩
  let toTuple (p : Setoid (Fin 4)) : Fin 2 × Fin 3 × Fin 4 :=
    (⟨(minRep p 1).val, Nat.lt_succ_of_le (hmin_le p 1)⟩,
     ⟨(minRep p 2).val, Nat.lt_succ_of_le (hmin_le p 2)⟩, minRep p 3)
  have hft (p : Setoid (Fin 4)) : fin4Rep (toTuple p) = minRep p := funext fun
    | 0 => (Fin.le_zero_iff.mp (hmin_le p 0)).symm
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  have hblocks_eq (f : Fin 4 → Fin 4) :
      Cslib.SetPartition.blocks (Setoid.ker f) = #(univ.image f) := by
    rw [Cslib.SetPartition.blocks_ker, ← Set.image_univ, ← coe_univ, ← coe_image,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
  let e : {t : Fin 2 × Fin 3 × Fin 4 //
      (∀ i, fin4Rep t (fin4Rep t i) = fin4Rep t i) ∧ 4 - #(univ.image (fin4Rep t)) = k} ≃
      {p : Setoid (Fin 4) // Order.height p = k} :=
    { toFun := fun t => ⟨Setoid.ker (fin4Rep t.val), by
        rw [height_setoid, Nat.card_fin, hblocks_eq, t.property.2]⟩
      invFun := fun p => ⟨toTuple p.val, fun i => by
        rw [hft]
        exact ((Setoid.ext_iff.mp (hmin_ker p.val) i (minRep p.val i)).mpr
          (hmin_rel p.val i)).symm, by
        have hp := (height_setoid p.val).symm.trans p.property
        rw [Nat.card_fin, ← hmin_ker p.val, ← hft, hblocks_eq] at hp
        exact Nat.cast_inj.mp hp⟩
      left_inv := fun t => by
        have hmin_id (i : Fin 4) : minRep (Setoid.ker (fin4Rep t.val)) i = fin4Rep t.val i :=
          le_antisymm
            (min'_le _ (fin4Rep t.val i) (mem_filter.mpr ⟨mem_univ _, (t.property.1 i).symm⟩))
            (le_min' _ _ _ fun j hj => by
              have hij : fin4Rep t.val i = fin4Rep t.val j := (mem_filter.mp hj).2
              exact hij ▸ hrep_le t.val j)
        rcases t with ⟨⟨a, b, c⟩, ht⟩
        dsimp only [toTuple]
        exact Subtype.ext (Prod.ext (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (hmin_id 1)))
          (Prod.ext (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (hmin_id 2))) (hmin_id 3)))
      right_inv := fun p => Subtype.ext (by dsimp only; rw [hft, hmin_ker]) }
  rw [whitneySnd, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem height_submodule {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Finite (Submodule K V)] [Module.Finite K V] (U : Submodule K V) :
    Order.height U = Module.finrank K U := by
  have hcov (A B : Submodule K V) :
      A ⋖ B ↔ A ≤ B ∧ Module.finrank K B = Module.finrank K A + 1 := by
    refine ⟨fun h => ⟨h.le, ?_⟩, fun ⟨hAB, hr⟩ => ?_⟩
    · obtain ⟨v, hvB, hvA⟩ := exists_mem_notMem_of_lt h.lt
      have hcov_span : A ⋖ A ⊔ K ∙ v := by
        rw [sup_comm]; exact Submodule.covBy_span_singleton_sup hvA
      have hle_B : A ⊔ K ∙ v ≤ B := sup_le h.le ((Submodule.span_singleton_le_iff_mem v B).mpr hvB)
      have heq : A ⊔ K ∙ v = B := hle_B.eq_of_not_lt fun hlt => h.2 hcov_span.lt hlt
      rw [← heq, Submodule.finrank_sup_span_singleton hvA]
    · refine ⟨lt_of_le_of_ne hAB fun heq => by rw [heq] at hr; omega, fun Z h1 h2 => ?_⟩
      have hlt1 := Submodule.finrank_lt_finrank_of_lt h1
      have hlt2 := Submodule.finrank_lt_finrank_of_lt h2
      omega
  suffices ∀ (n : ℕ) (W : Submodule K V), Module.finrank K W = n → Order.height W = n from
    this _ U rfl
  intro n
  induction n with
  | zero =>
    intro W hW
    rw [Submodule.finrank_eq_zero.mp hW, Order.height_bot, Nat.cast_zero]
  | succ n ih =>
    intro W hW
    have hne : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hW; omega
    obtain ⟨U', hU'W, _⟩ := exists_covBy_le_of_lt (α := (Submodule K V)ᵒᵈ)
      (show OrderDual.toDual W < OrderDual.toDual (⊥ : Submodule K V) from
        bot_lt_iff_ne_bot.mpr hne)
    have hcovU' : OrderDual.ofDual U' ⋖ W := hU'W.ofDual
    have hU'r := (hcov (OrderDual.ofDual U') W).mp hcovU' |>.2
    rw [(covBy_iff_height_eq_add_one.mp hcovU').2, ih (OrderDual.ofDual U') (by omega),
      Nat.cast_add, Nat.cast_one]

private theorem fano_witness :
    Order.height (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) = 3 ∧
      whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) 1 = 7 ∧
      whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) 2 = 7 := by
  have : Finite (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
    Finite.of_injective ((↑) : Submodule (ZMod 2) (Fin 3 → ZMod 2) → Set (Fin 3 → ZMod 2))
      SetLike.coe_injective
  have htop : Order.height (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) = 3 := by
    rw [height_submodule, finrank_top, Module.finrank_fin_fun]
    rfl
  have hW1 : whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) 1 = 7 := by
    let mkLine : {v : Fin 3 → ZMod 2 // v ≠ 0} →
        {U : Submodule (ZMod 2) (Fin 3 → ZMod 2) // Order.height U = (1 : ℕ)} := fun v =>
      ⟨Submodule.span (ZMod 2) {v.val}, by rw [height_submodule, finrank_span_singleton v.property]⟩
    have hbij : Function.Bijective mkLine := by
      refine ⟨fun v₁ v₂ heq => Subtype.ext ?_, fun U => ?_⟩
      · have hspan : Submodule.span (ZMod 2) {v₁.val} = Submodule.span (ZMod 2) {v₂.val} :=
          congrArg Subtype.val heq
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (hspan ▸ Submodule.mem_span_singleton_self v₁.val)
        rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
        · exact False.elim (v₁.property (by rw [← hc, zero_smul]))
        · rw [← hc, one_smul]
      · have hfr : Module.finrank (ZMod 2) U.val = 1 :=
          Nat.cast_inj.mp ((height_submodule U.val).symm.trans U.property)
        obtain ⟨v, hvU, hv0⟩ := (Submodule.ne_bot_iff U.val).mp fun h =>
          Nat.zero_ne_one (by rwa [h, finrank_bot] at hfr)
        exact ⟨⟨v, hv0⟩, Subtype.ext (eq_span_singleton_of_mem_of_finrank_eq_one hfr hvU hv0).symm⟩
    rw [whitneySnd, ← Nat.card_congr (Equiv.ofBijective mkLine hbij), Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_pi, prod_const, card_univ,
      Fintype.card_fin, ZMod.card]
    rfl
  refine ⟨htop, hW1, ?_⟩
  have hsym := whitneySnd_symm_of_modular (L := Submodule (ZMod 2) (Fin 3 → ZMod 2))
    (k := 2) (by rw [htop]; decide)
  rwa [htop, show (3 : ℕ∞).toNat - 2 = 1 from rfl, hW1] at hsym

/-- Concrete strict and equality witnesses for Dowling–Wilson and Greene inequalities:
partition lattice `Π_4 = Setoid (Fin 4)` (`W_1 = 6 < 7 = W_2`), uniform matroid `U_{3, 4}`
(`W_1 = 4 < 6 = W_2`), and Fano plane `PG(2, 2) = Submodule (ZMod 2) (Fin 3 → ZMod 2)`
(`W_1 = 7 = W_2`). -/
theorem exists_geometric_strict_and_eq_whitneySnd :
    whitneySnd (Setoid (Fin 4)) 1 = 6 ∧ whitneySnd (Setoid (Fin 4)) 2 = 7 ∧
    (∃ (L : Type) (hLat : Lattice L) (hBd : BoundedOrder L) (hFin : Finite L),
      letI := hLat; letI := hBd; letI := hFin
      IsAtomistic L ∧ IsUpperModularLattice L ∧
      Order.height (⊤ : L) = 3 ∧ whitneySnd L 1 = 4 ∧ whitneySnd L 2 = 6) ∧
    (Order.height (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) = 3 ∧
      whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) 1 = 7 ∧
      whitneySnd (Submodule (ZMod 2) (Fin 3 → ZMod 2)) 2 = 7) := by
  refine ⟨(whitneySnd_setoid_fin4 1).trans (by decide),
    (whitneySnd_setoid_fin4 2).trans (by decide), ?_, fano_witness⟩
  have htop4 : (Order.height (⊤ : Finset (Fin 4))).toNat = 4 := by
    simpa only [Finset.top_eq_univ, height_finset, card_univ, Fintype.card_fin] using
      ENat.toNat_natCast 4
  obtain ⟨hA, hU, hrU, hW1U, hW2U⟩ :=
    truncGeom_isGeometric_and_whitney (L := Finset (Fin 4)) (k := 2) (by omega)
      (by rw [htop4]; omega)
  have hW_B4 (j : ℕ) : whitneySnd (Finset (Fin 4)) j =
      #(univ.filter fun S : Finset (Fin 4) => #S = j) := by
    rw [whitneySnd, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card <| Finset.ext fun S => by
      simp only [mem_filter, mem_univ, true_and, height_finset, Nat.cast_inj]
  exact ⟨TruncGeom (Finset (Fin 4)) 2, inferInstance, inferInstance, inferInstance, hA, hU,
    by rw [← height_natCast_toNat, hrU]; rfl,
    hW1U.trans ((hW_B4 1).trans (by decide)), hW2U.trans ((hW_B4 2).trans (by decide))⟩

end Cslib.Order.LatticeCombinatorics
