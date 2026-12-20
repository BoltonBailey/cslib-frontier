/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import CslibFrontier.Foundations.GroupTheory.JordanHolderSchreierSchurZassenhausAndFitting
import CslibFrontier.Foundations.GroupTheory.SL2Basic
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

/-!
# P. Hall `π`-Subgroups of Finite Solvable Groups and the Finite-Field `PSL₂(F)` Dichotomy

Purely algebraic formalizations of finite solvable vs. non-abelian simple group structure theorems
with zero `Real` or `Complex` dependencies and zero use of the Feit–Thompson odd-order theorem:

1. **P. Hall's Hall `π`-subgroup theorem** (P. Hall, *"A note on soluble groups"*, *J. London Math.
   Soc.* s1-3(2):98–105, 1928, DOI `10.1112/jlms/s1-3.2.98`): for every finite solvable group `G`
   and every prime predicate `π : ℕ → Bool`, Hall `π`-subgroups exist (`exists_isHallSubgroup`),
   any two Hall `π`-subgroups are conjugate (`isHallSubgroup_conjugate`), and every `π`-subgroup
   conjugates into any fixed Hall `π`-subgroup (`exists_conj_le_isHallSubgroup`). Complement
   existence and `N`-conjugacy over elementary abelian normal `p`-subgroups
   (`exists_and_conj_complement_of_normal_elemAbelian`, reusing
   `Subgroup.exists_left_complement'_of_coprime` from `Mathlib.GroupTheory.SchurZassenhaus` for
   complement existence and
   `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.schur_zassenhaus_conjugate` for
   `N`-conjugacy), contrasted with the
   non-existence of Hall `{3, 5}`- and `{2, 5}`-subgroups alongside an
   order-`12` Hall `{2, 3}`-subgroup in `alternatingGroup (Fin 5)`
   (`alternatingGroup_fin5_hall_failure_and_witness`).
2. **Exact `Z(SL₂(F))` and `PSL₂(F)` finite-field cardinalities and 5-way simplicity/solvability
   dichotomy** (after C. Jordan, *Traité des substitutions et des équations algébriques*, 1870;
   E. H. Moore, *Bull. New York Math. Soc.* 3:73–78, 1893, and *Mathematical Papers*, Chicago
   Congress, pp. 208–242, 1896; L. E. Dickson, *Linear Groups: With an Exposition of the Galois
   Field Theory*, 1901): stated directly on Mathlib's `Matrix.SpecialLinearGroup (Fin 2) F` and
   `Matrix.ProjectiveSpecialLinearGroup (Fin 2) F`. Built cleanly on the shared finite-field
   `SL₂` lemmas in `CslibFrontier.Foundations.GroupTheory.SL2Basic` (`Cslib.GroupTheory.card_sl2`,
   `Cslib.GroupTheory.mem_center_sl2_iff`), Iwasawa-based
   `PSL₂` simplicity `Matrix.ProjectiveSpecialLinearGroup.rank_two_simple` and commutator lemma
   `SL2Simple.PSL_commutator_eq_top` (`Mathlib.LinearAlgebra.Projectivization.PSL.PSL2` and
   `Mathlib.GroupTheory.GroupAction.Iwasawa`), faithful projective-line permutation representation
   `Projectivization.PSLAction.toPermHom` (`Mathlib.LinearAlgebra.Projectivization.Action`), and
   projective-line cardinality `Projectivization.card_of_finrank_two`
   (`Mathlib.LinearAlgebra.Projectivization.Cardinality`), without duplicating Burnside transfer or
   `Z`-group solvability already present in `Mathlib.GroupTheory.Transfer` and
   `Mathlib.GroupTheory.SpecificGroups.ZGroup`:
   - `card_center_sl2_and_psl2`: exact `ringChar F = 2` vs. `ringChar F ≠ 2` orders of
     `Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)` and
     `Matrix.ProjectiveSpecialLinearGroup (Fin 2) F`.
   - `psl2_and_sl2_finite_field_dichotomy`: across every finite field `F`, `4 ≤ Fintype.card F` is
     equivalent to simplicity of `PSL₂(F)`, non-solvability of `PSL₂(F)`, non-solvability of
     `SL₂(F)`, perfectness `commutator (SL₂(F)) = ⊤`, and perfectness `commutator (PSL₂(F)) = ⊤`.

In the Barrington / Barrington–Thérien bounded-width branching-program classification of `NC¹` vs.
`ACC⁰` ([Barrington1989], [BarringtonTherien1988]; formalized in
`CslibFrontier.Computability.Circuit.Boolean.Barrington`,
`CslibFrontier.Computability.Circuit.Boolean.SL2F4Barrington`,
`CslibFrontier.Computability.Circuit.Boolean.BarringtonNonSolvableAndWordMixing`,
`CslibFrontier.Computability.Circuit.Boolean.BarringtonSolvable`, and
`CslibFrontier.Computability.Circuit.Boolean.BarringtonTherienACC0`), this dichotomy pinpoints the
exact threshold separating finite fields where `SL₂(F)` and `PSL₂(F)` monoid programs collapse into
`ACC⁰` with full Hall `π`-subgroup systems (`Fintype.card F ≤ 3`, i.e., `𝔽₂` and `𝔽₃`) from those
capturing all of nonuniform `NC¹` (`4 ≤ Fintype.card F`, generalizing the `GF4` specialization in
`CslibFrontier.Foundations.GroupTheory.SL2F4`).

## Main definitions

* `Cslib.GroupTheory.HallAndPSL2.IsPiNat`: natural numbers whose prime divisors satisfy `π`.
* `Cslib.GroupTheory.HallAndPSL2.IsHallSubgroup`: Hall `π`-subgroup predicate (`|H|` is a `π`-number
  and `H.index` is a `π'`-number).

## Main results

* `Cslib.GroupTheory.HallAndPSL2.IsHallSubgroup.coprime_card_index`: coprimality of `Nat.card H`
  and `H.index` for a Hall `π`-subgroup of a finite group.
* `Cslib.GroupTheory.HallAndPSL2.exists_and_conj_complement_of_normal_elemAbelian`: elementary
  abelian coprime complement existence and `N`-conjugacy.
* `Cslib.GroupTheory.HallAndPSL2.exists_isHallSubgroup`,
  `Cslib.GroupTheory.HallAndPSL2.isHallSubgroup_conjugate`,
  `Cslib.GroupTheory.HallAndPSL2.exists_conj_le_isHallSubgroup`: P. Hall's existence, conjugacy,
  and domination theorems for finite solvable groups.
* `Cslib.GroupTheory.HallAndPSL2.alternatingGroup_fin5_hall_failure_and_witness`: non-existence of
  Hall `{3, 5}`- and `{2, 5}`-subgroups in `A₅` alongside an order-`12` Hall `{2, 3}`-subgroup.
* `Cslib.GroupTheory.HallAndPSL2.card_center_sl2_and_psl2`: exact cardinalities of
  `Z(SL₂(F))` and `PSL₂(F)` over finite fields (`ringChar F = 2` vs. `ringChar F ≠ 2`).
* `Cslib.GroupTheory.HallAndPSL2.psl2_and_sl2_finite_field_dichotomy`: complete 5-way finite-field
  simplicity, solvability, and perfectness `iff` dichotomy for `PSL₂(F)` and `SL₂(F)`.

## References

* P. Hall, *"A note on soluble groups"*, *J. London Math. Soc.* s1-3(2):98–105, 1928
  (DOI `10.1112/jlms/s1-3.2.98`)
* C. Jordan, *Traité des substitutions et des équations algébriques*, Gauthier-Villars, Paris, 1870
* E. H. Moore, *"A doubly-infinite system of simple groups"*, *Bull. New York Math. Soc.* 3:73–78,
  1893; *Mathematical Papers Read at the International Mathematical Congress, Chicago, 1893*,
  Macmillan, pp. 208–242, 1896
* L. E. Dickson, *Linear Groups: With an Exposition of the Galois Field Theory*, B. G. Teubner,
  Leipzig, 1901
* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*, JCSS 38(1):150–164, 1989][Barrington1989]
* [D. A. Mix Barrington, D. Thérien, *Finite monoids and the fine structure of NC¹*, JACM
  35(4):941–952, 1988][BarringtonTherien1988]
-/

assert_not_exists Real

public section

namespace Cslib.GroupTheory.HallAndPSL2

open JordanHolderAndSchurZassenhaus (schur_zassenhaus_conjugate)
open scoped Pointwise commutatorElement Matrix

universe u

/-! ### 1. P. Hall's (1928) complete Hall `π`-subgroup theorem for finite solvable groups -/

/-- A natural number `n` is a `π`-number if every prime divisor `p ∣ n` satisfies `π p = true`. -/
@[expose] def IsPiNat (π : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → π p = true

/-- A subgroup `H ≤ G` is a Hall `π`-subgroup if `Nat.card H` is a `π`-number and `H.index` is a
`π'`-number. -/
@[expose] def IsHallSubgroup {G : Type*} [Group G] (π : ℕ → Bool) (H : Subgroup G) : Prop :=
  IsPiNat π (Nat.card H) ∧ IsPiNat (fun p => !π p) H.index

/-- For any Hall `π`-subgroup `H` of a finite group `G`, `Nat.card H` and `H.index` are coprime. -/
theorem IsHallSubgroup.coprime_card_index {G : Type*} [Group G] [Finite G]
    {π : ℕ → Bool} {H : Subgroup G} (hH : IsHallSubgroup π H) :
    Nat.Coprime (Nat.card H) H.index := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hgt1 := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ Nat.card_pos) (Ne.symm hne)
  have hp := Nat.minFac_prime hgt1.ne'
  have h := hH.right _ hp ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _))
  simp only [hH.left _ hp ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)),
    Bool.not_true, Bool.false_eq_true] at h

/-- Elementary-abelian coprime Schur–Zassenhaus complement existence and `N`-conjugacy: if `N ⊴ G`
is a normal abelian subgroup of prime exponent `p` in a finite group `G` with
`Nat.Coprime p N.index`, then `N` admits a complement `H` of cardinality `N.index`, and any two
complements to `N` in `G` are conjugate by an element of `N`. -/
theorem exists_and_conj_complement_of_normal_elemAbelian {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [hN : N.Normal] {p : ℕ} (hp : p.Prime)
    (hcomm : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (hexp : ∀ x ∈ N, x ^ p = 1)
    (hcop : Nat.Coprime p N.index) :
    (∃ H : Subgroup G, Disjoint H N ∧ H ⊔ N = ⊤ ∧ Nat.card H = N.index) ∧
    (∀ H₁ H₂ : Subgroup G,
      Disjoint H₁ N → H₁ ⊔ N = ⊤ → Disjoint H₂ N → H₂ ⊔ N = ⊤ →
      ∃ a ∈ N, H₂ = H₁.map (MulAut.conj a).toMonoidHom) := by
  have : Fact p.Prime := ⟨hp⟩
  have hNcop : Nat.Coprime (Nat.card N) N.index := by
    obtain ⟨d, hd⟩ := IsPGroup.iff_card.mp (show IsPGroup p N from fun x =>
      ⟨1, Subtype.ext (by rw [pow_one, Subgroup.coe_pow, hexp x.val x.property, Subgroup.coe_one])⟩)
    exact hd ▸ hcop.pow_left d
  refine ⟨?_, fun H₁ H₂ hD₁ hS₁ hD₂ hS₂ =>
    schur_zassenhaus_conjugate N hNcop
      (Or.inl (Group.isSolvable_of_comm fun a b =>
        Subtype.ext (hcomm a.val a.property b.val b.property)))
      (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hD₁
        (by rw [← Subgroup.mul_normal, hS₁, Subgroup.coe_top])).symm
      (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hD₂
        (by rw [← Subgroup.mul_normal, hS₂, Subgroup.coe_top])).symm⟩
  obtain ⟨H, hH⟩ := Subgroup.exists_left_complement'_of_coprime hNcop
  exact ⟨H, hH.disjoint, hH.sup_eq_top, hH.index_eq_card.symm⟩

private theorem isPiNat_one (π : ℕ → Bool) : IsPiNat π 1 :=
  fun _ hp hd => False.elim (hp.not_dvd_one hd)

private theorem IsPiNat.of_dvd {π : ℕ → Bool} {m n : ℕ} (hn : IsPiNat π n) (hd : m ∣ n) :
    IsPiNat π m :=
  fun p hp hpm => hn p hp (hpm.trans hd)

private theorem IsPiNat.mul {π : ℕ → Bool} {m n : ℕ} (hm : IsPiNat π m) (hn : IsPiNat π n) :
    IsPiNat π (m * n) :=
  fun p hp hpmn => (hp.dvd_mul.mp hpmn).elim (hm p hp) (hn p hp)

private theorem isPiNat_pow {π : ℕ → Bool} {p : ℕ} (hp : p.Prime) (hπ : π p = true) (d : ℕ) :
    IsPiNat π (p ^ d) := fun _ hq hqd =>
  (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd) ▸ hπ

private theorem exists_minimalNormal_abelian_pGroup (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (N : Subgroup G) (p d : ℕ), N.Normal ∧ IsMulCommutative N ∧ p.Prime ∧ 1 ≤ d ∧
      Nat.card N = p ^ d := by
  obtain ⟨N, ⟨hN_norm, hN_ne⟩, hN_min⟩ :=
    (measure (fun M : Subgroup G => Nat.card M)).wf.has_min
      {M : Subgroup G | M.Normal ∧ M ≠ ⊥} ⟨⊤, inferInstance, top_ne_bot⟩
  have hmin_eq {M : Subgroup G} (hMn : M.Normal) (hMb : M ≠ ⊥) (hMN : M ≤ N) : M = N :=
    by_contra fun hne => hN_min M ⟨hMn, hMb⟩ (Subgroup.card_lt_of_lt (lt_of_le_of_ne hMN hne))
  have hD_lt : ⁅N, N⁆ < N := Group.IsSolvable.commutator_lt_of_ne_bot hN_ne
  have hD_bot : ⁅N, N⁆ = ⊥ :=
    by_contra fun hDb => hD_lt.ne (hmin_eq (Subgroup.commutator_normal N N) hDb hD_lt.le)
  have hcomm : IsMulCommutative N := ⟨⟨fun x y => Subtype.ext <|
    commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hD_bot ▸ Subgroup.commutator_mem_commutator x.property y.property))⟩⟩
  have hcard_gt : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hN_ne
  let p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime hcard_gt.ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := N)
  have : P.toSubgroup.Characteristic := Sylow.characteristic_of_normal P inferInstance
  have hP_ne : P.toSubgroup.map N.subtype ≠ ⊥ := by
    rw [ne_eq, Subgroup.map_eq_bot_iff, Subgroup.ker_subtype, le_bot_iff]
    exact P.ne_bot_of_dvd_card (Nat.minFac_dvd _)
  have hPN : P.toSubgroup.map N.subtype = N :=
    hmin_eq inferInstance hP_ne (Subgroup.map_subtype_le _)
  obtain ⟨d, hd⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hcardN : Nat.card N = p ^ d := by
    rw [← hPN,
      Nat.card_congr (P.toSubgroup.equivMapOfInjective N.subtype N.subtype_injective).toEquiv.symm,
      hd]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    hcard_gt.ne' (by simpa only [h0, pow_zero] using hcardN)
  exact ⟨N, p, d, hN_norm, hcomm, hp, hd1, hcardN⟩

private theorem card_quotient_lt_of_card_prime_pow {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) {p d : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d)
    (hcardN : Nat.card N = p ^ d) : Nat.card (G ⧸ N) < Nat.card G := by
  have hmul := Subgroup.card_mul_index N
  rw [Subgroup.index_eq_card, hcardN] at hmul
  exact hmul ▸ lt_mul_of_one_lt_left Nat.card_pos (one_lt_pow₀ hp.one_lt (by omega))

/-- P. Hall's existence theorem (1928): every finite solvable group contains a Hall `π`-subgroup for
every prime predicate `π : ℕ → Bool`. -/
theorem exists_isHallSubgroup (G : Type*) [Group G] [Finite G] [Group.IsSolvable G]
    (π : ℕ → Bool) : ∃ H : Subgroup G, IsHallSubgroup π H := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    rcases subsingleton_or_nontrivial G with _ | _
    · refine ⟨⊥, ?_, ?_⟩
      · rw [Subgroup.card_bot]
        exact isPiNat_one π
      · rw [Subsingleton.elim (⊥ : Subgroup G) ⊤, Subgroup.index_top]
        exact isPiNat_one _
    · obtain ⟨N, p, d, hN_norm, _, hp, hd1, hcardN⟩ := exists_minimalNormal_abelian_pGroup G
      obtain ⟨Qbar, hQbar⟩ := ih (Nat.card (G ⧸ N))
        (hn ▸ card_quotient_lt_of_card_prime_pow N hp hd1 hcardN) (G ⧸ N) rfl
      let qHom := QuotientGroup.mk' N
      let M := Qbar.comap qHom
      have hN_le_M : N ≤ M := QuotientGroup.ker_mk' N ▸ MonoidHom.ker_le_comap qHom Qbar
      have hM_ind : M.index = Qbar.index :=
        Subgroup.index_comap_of_surjective Qbar (QuotientGroup.mk'_surjective N)
      have hNM_ind : (N.subgroupOf M).index = Nat.card Qbar := by
        change N.relIndex M = Nat.card Qbar
        conv_lhs => rw [← QuotientGroup.ker_mk' N]
        rw [Subgroup.relIndex_ker,
          Subgroup.map_comap_eq_self (MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N) ▸
            le_top)]
      have hNM_card : Nat.card (N.subgroupOf M) = p ^ d := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN_le_M).toEquiv, hcardN]
      cases hπp : π p
      · have hnot_dvd : ¬ p ∣ (N.subgroupOf M).index := fun hpd => by
          simpa [hπp] using hQbar.left p hp (hNM_ind ▸ hpd)
        have : (N.subgroupOf M).Normal := Subgroup.normal_subgroupOf
        have hcop : Nat.Coprime (Nat.card (N.subgroupOf M)) (N.subgroupOf M).index :=
          hNM_card ▸ (hp.coprime_pow_of_not_dvd (m := d) hnot_dvd).symm
        obtain ⟨H₀, hH₀⟩ := Subgroup.exists_left_complement'_of_coprime hcop
        refine ⟨H₀.map M.subtype, ?_, ?_⟩
        · rw [← Nat.card_congr (H₀.equivMapOfInjective M.subtype M.subtype_injective).toEquiv,
            ← hH₀.index_eq_card, hNM_ind]
          exact hQbar.left
        · rw [Subgroup.index_map_subtype H₀, hM_ind, hH₀.symm.index_eq_card, hNM_card]
          exact (isPiNat_pow hp (by simp [hπp]) d).mul hQbar.right
      · refine ⟨M, ?_, hM_ind ▸ hQbar.right⟩
        rw [← (N.subgroupOf M).card_mul_index, hNM_card, hNM_ind]
        exact (isPiNat_pow hp hπp d).mul hQbar.left

/-- P. Hall's domination theorem (1928): if `H` is a Hall `π`-subgroup and `K` is any `π`-subgroup
of a finite solvable group `G`, then some conjugate `g K g⁻¹` lies inside `H`. -/
theorem exists_conj_le_isHallSubgroup {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {π : ℕ → Bool} {H K : Subgroup G}
    (hH : IsHallSubgroup π H) (hK : IsPiNat π (Nat.card K)) :
    ∃ g : G, ∀ k ∈ K, g * k * g⁻¹ ∈ H := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    rcases subsingleton_or_nontrivial G with _ | _
    · exact ⟨1, fun k _ => by simpa only [Subsingleton.elim (1 * k * 1⁻¹) 1] using H.one_mem⟩
    · obtain ⟨N, p, d, hN_norm, _, hp, hd1, hcardN⟩ := exists_minimalNormal_abelian_pGroup G
      obtain ⟨gbar, hgbar⟩ := ih _ (hn ▸ card_quotient_lt_of_card_prime_pow N hp hd1 hcardN)
        ⟨hH.left.of_dvd (H.card_map_dvd (QuotientGroup.mk' N)),
          hH.right.of_dvd (H.index_map_dvd (QuotientGroup.mk'_surjective N))⟩
        (hK.of_dvd (K.card_map_dvd (QuotientGroup.mk' N))) rfl
      obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective N gbar
      let K' := K.map (MulAut.conj g₀).toMonoidHom
      have hK'_le : K' ≤ H ⊔ N := by
        rw [← QuotientGroup.ker_mk' N, ← Subgroup.comap_map_eq]
        rintro _ ⟨k, hk, rfl⟩
        simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
          map_inv] using hgbar (QuotientGroup.mk' N k) ⟨k, hk, rfl⟩
      cases hπp : π p
      · let L := K' ⊔ N
        let NL := N.subgroupOf L
        have hcomp {A : Subgroup G} (hA : ¬ p ∣ Nat.card A) (hLA : L ≤ A ⊔ N) :
            (A.subgroupOf L).IsComplement' NL :=
          Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
            (Subgroup.disjoint_def.mpr fun hxA hxN => Subtype.ext <| Subgroup.disjoint_def.mp
              (Subgroup.disjoint_of_coprime_natCard (hcardN ▸ hp.coprime_pow_of_not_dvd hA))
              hxA hxN)
            (Set.eq_univ_of_forall fun x =>
              let ⟨a, ha, v, hv, hav⟩ := Set.mem_mul.mp (Subgroup.mul_normal A N ▸ hLA x.property)
              ⟨⟨a, div_eq_of_eq_mul'' hav.symm ▸ div_mem x.property (Subgroup.mem_sup_right hv)⟩,
                ha, ⟨v, Subgroup.mem_sup_right hv⟩, hv, Subtype.ext hav⟩)
        have hp_not_K : ¬ p ∣ Nat.card K := fun hpd => by simpa [hπp] using hK p hp hpd
        have hK'_card : Nat.card K' = Nat.card K :=
          (Nat.card_congr (K.equivMapOfInjective _ (MulAut.conj g₀).injective).toEquiv).symm
        have hcopL : Nat.Coprime (Nat.card NL) NL.index := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : N ≤ L)).toEquiv, hcardN]
          exact (hp.coprime_pow_of_not_dvd (m := d) hp_not_K).symm.coprime_dvd_right
            (hK'_card ▸ Subgroup.relIndex_sup_right K' N ▸ N.relIndex_dvd_card K' :
              N.relIndex (K' ⊔ N) ∣ Nat.card K)
        obtain ⟨a, _, ha_eq⟩ := schur_zassenhaus_conjugate NL hcopL (Or.inl inferInstance)
          (hcomp (hK'_card.symm ▸ hp_not_K) le_rfl).symm
          (hcomp (fun h => by simpa [hπp] using hH.left p hp h) (sup_le hK'_le le_sup_right)).symm
        exact ⟨a.val * g₀, fun k hk => by
          simpa only [Subgroup.mem_subgroupOf, MulAut.conj_apply, Subgroup.coe_mul,
            Subgroup.coe_inv, mul_inv_rev, mul_assoc] using (ha_eq ▸ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ :
              MulAut.conj a ⟨g₀ * k * g₀⁻¹, Subgroup.mem_sup_left ⟨k, hk, rfl⟩⟩ ∈ H.subgroupOf L)⟩
      · let M := H ⊔ N
        have hdvd : H.relIndex M ∣ p ^ d := ⟨Nat.card (N ⊓ H :),
          Nat.eq_of_mul_eq_mul_left (show 0 < N.relIndex H from Subgroup.index_pos) <| by
            rw [← hcardN, (by simpa only [M, Subgroup.relIndex_sup_right,
                  inf_of_le_left (le_sup_right : N ≤ H ⊔ N)] using N.relIndex_mul_card M :
                N.relIndex H * Nat.card N = Nat.card M),
              ← (by rw [← H.relIndex_mul_card M, inf_of_le_left (show H ≤ M from le_sup_left)] :
                H.relIndex M * Nat.card H = Nat.card M), ← N.relIndex_mul_card H, mul_left_comm]⟩
        have hcop : Nat.Coprime (H.relIndex M) (p ^ d) :=
          Nat.Coprime.coprime_dvd_left (H.relIndex_dvd_index_of_le le_sup_left)
            (hp.coprime_pow_of_not_dvd fun hpd => by simpa [hπp] using hH.right p hp hpd)
        exact ⟨g₀, fun k hk => (hK'_le.trans (sup_le le_rfl (le_sup_right.trans <|
          Subgroup.relIndex_eq_one.mp <| Nat.dvd_one.mp
            (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)))) ⟨k, hk, rfl⟩⟩

/-- P. Hall's conjugacy theorem (1928): any two Hall `π`-subgroups of a finite solvable group `G`
are conjugate in `G`. -/
theorem isHallSubgroup_conjugate {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {π : ℕ → Bool} {H₁ H₂ : Subgroup G}
    (h₁ : IsHallSubgroup π H₁) (h₂ : IsHallSubgroup π H₂) :
    ∃ g : G, H₂ = H₁.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, hg⟩ := exists_conj_le_isHallSubgroup h₂ h₁.left
  obtain ⟨g', hg'⟩ := exists_conj_le_isHallSubgroup h₁ h₂.left
  have hle₁ : H₁.map (MulAut.conj g).toMonoidHom ≤ H₂ := fun _ ⟨x, hx, hx'⟩ => hx' ▸ hg x hx
  have hle₂ : H₂.map (MulAut.conj g').toMonoidHom ≤ H₁ := fun _ ⟨x, hx, hx'⟩ => hx' ▸ hg' x hx
  have hcard (K : Subgroup G) (a : G) :
      Nat.card (K.map (MulAut.conj a).toMonoidHom) = Nat.card K :=
    (Nat.card_congr (K.equivMapOfInjective _ (MulAut.conj a).injective).toEquiv).symm
  refine ⟨g, (Subgroup.eq_of_le_of_card_ge hle₁ ?_).symm⟩
  rw [hcard H₁ g, ← hcard H₂ g']
  exact Subgroup.card_le_of_le hle₂

private theorem not_exists_subgroup_alt5_index_le_four
    (H : Subgroup (alternatingGroup (Fin 5))) (hgt : 1 < H.index) (hle : H.index ≤ 4) : False := by
  let A5 := alternatingGroup (Fin 5)
  have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hcardA5 : Nat.card A5 = 60 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup]
    decide
  let φ := MulAction.toPermHom A5 (A5 ⧸ H)
  have hker_le : φ.ker ≤ H := fun g hg => by
    have hfix : ((g * 1 : A5) : A5 ⧸ H) = ((1 : A5) : A5 ⧸ H) :=
      Equiv.Perm.ext_iff.mp hg ((1 : A5) : A5 ⧸ H)
    rwa [mul_one, QuotientGroup.mk_eq_one_iff] at hfix
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right fun htop =>
      hgt.ne' (by rw [show H = ⊤ from top_unique (htop ▸ hker_le), Subgroup.index_top])
  have hle_perm : Nat.card A5 ≤ Nat.card (Equiv.Perm (A5 ⧸ H)) :=
    Nat.card_le_card_of_injective φ
      ((injective_iff_map_eq_one φ).mpr fun x hx =>
        (Subgroup.mem_bot (G := A5)).mp (hker_bot ▸ show x ∈ φ.ker from hx))
  let : Fintype (A5 ⧸ H) := Fintype.ofFinite (A5 ⧸ H)
  let : DecidableEq (A5 ⧸ H) := Classical.decEq (A5 ⧸ H)
  have hcard_perm : Nat.card (Equiv.Perm (A5 ⧸ H)) = H.index.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card]
  have hfac : H.index.factorial ≤ 24 := (Nat.factorial_le hle).trans (by decide)
  omega

/-- Non-solvable sharpness in `alternatingGroup (Fin 5)` (`|A₅| = 60`): `A₅` has no Hall `{3, 5}`-
subgroup (order `15`) and no Hall `{2, 5}`-subgroup (order `20`), whereas it contains a Hall
`{2, 3}`-subgroup of order `12`. -/
theorem alternatingGroup_fin5_hall_failure_and_witness :
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 5)),
        IsHallSubgroup (fun p => p == 3 || p == 5) H) ∧
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 5)),
        IsHallSubgroup (fun p => p == 2 || p == 5) H) ∧
    (∃ H : Subgroup (alternatingGroup (Fin 5)),
        IsHallSubgroup (fun p => p == 2 || p == 3) H ∧ Nat.card H = 12) := by
  have hcard60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup]
    decide
  have hno {π : ℕ → Bool}
      (hcheck : ∀ k < 61, k ∣ 60 → (∀ p ∈ [2, 3, 5], p ∣ k → π p = false) →
        (∀ p ∈ [2, 3, 5], p ∣ 60 / k → π p = true) → 1 < k ∧ k ≤ 4) :
      ¬ ∃ H : Subgroup (alternatingGroup (Fin 5)), IsHallSubgroup π H := by
    rintro ⟨H, hH⟩
    have hmul : Nat.card H * H.index = 60 := hcard60 ▸ Subgroup.card_mul_index H
    have hdvd : H.index ∣ 60 := ⟨Nat.card H, by rw [mul_comm, hmul]⟩
    have hdiv : 60 / H.index = Nat.card H := by
      rw [← hmul, Nat.mul_div_cancel _ Subgroup.index_pos]
    have hpr : ∀ p ∈ [2, 3, 5], Nat.Prime p := by decide
    obtain ⟨hgt, hle⟩ := hcheck H.index
      (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)) hdvd
      (fun p hp h => by simpa using hH.right p (hpr p hp) h)
      (fun p hp h => hH.left p (hpr p hp) (hdiv ▸ h))
    exact not_exists_subgroup_alt5_index_le_four H hgt hle
  refine ⟨hno (by decide), hno (by decide), ?_⟩
  · let A5 := alternatingGroup (Fin 5)
    let H := MulAction.stabilizer A5 (4 : Fin 5)
    have horb : MulAction.orbit A5 (4 : Fin 5) = Set.univ :=
      Set.eq_univ_of_forall (by decide : ∀ i : Fin 5, ∃ g : A5, g • (4 : Fin 5) = i)
    have hind5 : H.index = 5 := by
      rw [Subgroup.index_eq_card,
        ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer A5 (4 : Fin 5)), horb]
      simp only [Nat.card_eq_fintype_card, Fintype.card_setUniv, Fintype.card_fin]
    have hcard12 : Nat.card H = 12 := by
      have hm := Subgroup.card_mul_index H
      rw [hcard60, hind5] at hm
      omega
    refine ⟨H, ⟨?_, ?_⟩, hcard12⟩
    · rw [hcard12]
      exact show IsPiNat _ (2 ^ 2 * 3 ^ 1) from
        (isPiNat_pow Nat.prime_two rfl 2).mul (isPiNat_pow (by decide) rfl 1)
    · rw [hind5]
      exact show IsPiNat _ (5 ^ 1) from isPiNat_pow (by decide) rfl 1

/-! ### 2. Finite-field `Z(SL₂(F))` and `PSL₂(F)` cardinalities and 5-way dichotomy -/

/-- Exact cardinalities of `Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)` and
`Matrix.ProjectiveSpecialLinearGroup (Fin 2) F` over every finite field `F` of cardinality
`q = Fintype.card F` (`1` and `q * (q ^ 2 - 1)` when `ringChar F = 2`, vs. `2` and
`q * (q ^ 2 - 1) / 2` when `ringChar F ≠ 2`). -/
theorem card_center_sl2_and_psl2 (F : Type u) [Field F] [Fintype F] :
    let q := Fintype.card F
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) =
      (if ringChar F = 2 then 1 else 2) ∧
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      if ringChar F = 2 then q * (q ^ 2 - 1) else q * (q ^ 2 - 1) / 2 := by
  let : DecidableEq F := Classical.decEq F
  let SL2 := Matrix.SpecialLinearGroup (Fin 2) F
  have h20_iff : (2 : F) = 0 ↔ ringChar F = 2 :=
    ⟨fun h => by_contra fun hc => Ring.two_ne_zero hc h,
      fun h => by simpa only [Nat.cast_ofNat] using (ringChar.spec F 2).mpr h.dvd⟩
  have hcard_Z : Nat.card (Subgroup.center SL2) = if ringChar F = 2 then 1 else 2 := by
    have hZcard : Nat.card (Subgroup.center SL2) = ({1, -1} : Finset SL2).card := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr <| Equiv.subtypeEquivRight fun g => by
        simp only [SL2, Finset.mem_insert, Finset.mem_singleton,
          Cslib.GroupTheory.mem_center_sl2_iff]
    rw [hZcard]
    by_cases hc2 : ringChar F = 2
    · have hm1 : (-1 : SL2) = 1 :=
        not_ne_iff.mp (mt (Cslib.GroupTheory.sl2_neg_one_ne_one_iff F).mp
          (not_not.mpr (h20_iff.mpr hc2)))
      simp [hc2, hm1]
    · have hneSL : (-1 : SL2) ≠ 1 :=
        (Cslib.GroupTheory.sl2_neg_one_ne_one_iff F).mpr (mt h20_iff.mp hc2)
      simp [hc2, Finset.card_pair hneSL.symm]
  have hm := Subgroup.card_mul_index (Subgroup.center SL2)
  rw [Subgroup.index_eq_card, Cslib.GroupTheory.card_sl2 F, hcard_Z] at hm
  refine ⟨hcard_Z, ?_⟩
  change (if ringChar F = 2 then 1 else 2) *
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = _ at hm
  split_ifs at hm ⊢ <;> omega

/-- Complete 5-way finite-field simplicity, solvability, and perfectness dichotomy for
`Matrix.ProjectiveSpecialLinearGroup (Fin 2) F` and `Matrix.SpecialLinearGroup (Fin 2) F` across
every finite field `F`. -/
theorem psl2_and_sl2_finite_field_dichotomy (F : Type u) [Field F] [Fintype F] :
    (IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ↔ 4 ≤ Fintype.card F) ∧
    (Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ↔ Fintype.card F ≤ 3) ∧
    (Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) F) ↔ Fintype.card F ≤ 3) ∧
    (commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ ↔ 4 ≤ Fintype.card F) ∧
    (commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = ⊤ ↔ 4 ≤ Fintype.card F) := by
  let : DecidableEq F := Classical.decEq F
  let SL2 := Matrix.SpecialLinearGroup (Fin 2) F
  let PSL2 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F
  have hex_ge4 (h4 : 4 ≤ Fintype.card F) : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
    have hle : ({0, 1, -1} : Finset F).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans <|
        Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
    have hlt : ({0, 1, -1} : Finset F).card < (Finset.univ : Finset F).card := by
      rw [Finset.card_univ]
      omega
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.left, fun h => (sq_eq_one_iff.mp h).elim ha.right.left ha.right.right⟩
  have hsolv_le3 (h3 : Fintype.card F ≤ 3) : Group.IsSolvable PSL2 :=
    have : Group.IsSolvable (Equiv.Perm (Projectivization F (Fin 2 → F))) :=
      Equiv.Perm.isSolvable <| by
        rw [Projectivization.card_of_finrank_two F _ (Module.finrank_fin_fun F),
          Nat.card_eq_fintype_card]
        omega
    Group.isSolvable_of_isSolvable_injective
      (Matrix.ProjectiveSpecialLinearGroup.toPermHom_injective (K := F) (ι := Fin 2))
  have hsolv_sl2_iff : Group.IsSolvable SL2 ↔ Group.IsSolvable PSL2 := by
    rw [Group.isSolvable_iff_subgroup_quotient (Subgroup.center SL2)]
    exact ⟨And.right, fun h => ⟨inferInstance, h⟩⟩
  have : Nontrivial SL2 := (QuotientGroup.mk'_surjective (Subgroup.center SL2)).nontrivial
  have hpsl2_perf : commutator PSL2 = ⊤ ↔ 4 ≤ Fintype.card F :=
    ⟨fun hperf => by_contra fun hnot4 =>
      have : Group.IsSolvable PSL2 := hsolv_le3 (by omega)
      (Group.IsSolvable.commutator_lt_top_of_nontrivial PSL2).ne hperf,
     fun h4 => SL2Simple.PSL_commutator_eq_top (hex_ge4 h4)⟩
  have hsl2_perf : commutator SL2 = ⊤ ↔ 4 ≤ Fintype.card F :=
    ⟨fun hperf => by_contra fun hnot4 =>
      have : Group.IsSolvable SL2 := hsolv_sl2_iff.mpr (hsolv_le3 (by omega))
      (Group.IsSolvable.commutator_lt_top_of_nontrivial SL2).ne hperf,
     fun h4 => let ⟨_, ha0, ha2⟩ := hex_ge4 h4
      _root_.commutator_def SL2 ▸ Matrix.SL2.commutator_eq_top ha0 ha2⟩
  have hpsl2_solv : Group.IsSolvable PSL2 ↔ Fintype.card F ≤ 3 :=
    ⟨fun _ => by_contra fun hnot3 =>
      (Group.IsSolvable.commutator_lt_top_of_nontrivial PSL2).ne (hpsl2_perf.mpr (by omega)),
     hsolv_le3⟩
  have hpsl2_simp : IsSimpleGroup PSL2 ↔ 4 ≤ Fintype.card F := by
    refine ⟨fun hsimp => by_contra fun hnot4 => ?_, fun h4 =>
      Matrix.ProjectiveSpecialLinearGroup.rank_two_simple
        ((Nat.card_eq_fintype_card (α := F)).symm ▸ h4)⟩
    have : Group.IsSolvable PSL2 := hsolv_le3 (by omega)
    have hbot : commutator PSL2 = ⊥ :=
      (@IsSimpleGroup.eq_bot_or_eq_top_of_normal _ _ hsimp _ _).resolve_right
        (Group.IsSolvable.commutator_lt_top_of_nontrivial PSL2).ne
    let U : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    let L : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
    let C : Matrix.SpecialLinearGroup (Fin 2) F := ⁅U, L⁆
    have hmemZ : C ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :=
      (QuotientGroup.eq_one_iff _).mp <| Subgroup.mem_bot.mp <| by
        rw [← hbot]
        change QuotientGroup.mk' _ ⁅U, L⁆ ∈ commutator PSL2
        rw [map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have h10 : (C : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
      dsimp only [C]
      rw [commutatorElement_def, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv]
      simp [U, L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    rcases (Cslib.GroupTheory.mem_center_sl2_iff C).mp hmemZ with h | h <;> simp [h] at h10
  exact ⟨hpsl2_simp, hpsl2_solv, hsolv_sl2_iff.trans hpsl2_solv, hsl2_perf, hpsl2_perf⟩

end Cslib.GroupTheory.HallAndPSL2
