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
   whence `2 ^ ((|Ω| - 1) / 2) ≤ Q.index`.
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

/-- Wreath-product index bound: for `a, b ≥ 2`,
`2 ^ ((a * b - 1) / 2) * (a! ^ b * b!) ≤ (a * b)!`. -/
private theorem two_pow_half_mul_wreath_le_factorial {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    2 ^ ((a * b - 1) / 2) * (a.factorial ^ b * b.factorial) ≤ (a * b).factorial := by
  have hstep (k n : ℕ) (hkn : k ≤ n) : 2 ^ k * k.factorial * n.factorial ≤ (n + k).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Nat.factorial_succ, ← Nat.add_assoc, Nat.factorial_succ]
      calc 2 * 2 ^ k * ((k + 1) * k.factorial) * n.factorial
          = 2 * (k + 1) * (2 ^ k * k.factorial * n.factorial) := by ring
        _ ≤ (n + k + 1) * (n + k).factorial := Nat.mul_le_mul (by omega) (ih (by omega))
  have hmain (c : ℕ) (hc : 1 ≤ c) :
      2 ^ ((a - 1) * (c - 1)) * (a.factorial ^ c * c.factorial) ≤ (a * c).factorial := by
    induction c, hc using Nat.le_induction with
    | base => simp
    | succ c hc ih =>
      have h1 := hstep (a - 1) (a * c) ((Nat.sub_le a 1).trans (Nat.le_mul_of_pos_right a hc))
      have h2 : a * (c + 1) = a * c + (a - 1) + 1 := by
        rw [Nat.mul_succ]
        omega
      rw [Nat.add_sub_cancel, show (a - 1) * c = (a - 1) * (c - 1) + (a - 1) by
          zify [hc]
          ring, pow_add, pow_succ, Nat.factorial_succ]
      calc 2 ^ ((a - 1) * (c - 1)) * 2 ^ (a - 1) *
            (a.factorial ^ c * a.factorial * ((c + 1) * c.factorial))
          = 2 ^ (a - 1) * a.factorial * (c + 1) *
              (2 ^ ((a - 1) * (c - 1)) * (a.factorial ^ c * c.factorial)) := by ring
        _ ≤ 2 ^ (a - 1) * a.factorial * (c + 1) * (a * c).factorial := Nat.mul_le_mul_left _ ih
        _ = a * (c + 1) * (2 ^ (a - 1) * (a - 1).factorial * (a * c).factorial) := by
            rw [← Nat.mul_factorial_pred (by omega : a ≠ 0)]
            ring
        _ ≤ (a * (c + 1)).factorial := by
            rw [h2, Nat.factorial_succ, ← h2]
            exact Nat.mul_le_mul_left _ h1
  have hexp : (a * b - 1) / 2 ≤ (a - 1) * (b - 1) := by
    have : a * b ≤ 2 * ((a - 1) * (b - 1)) + 2 := by
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
      nlinarith
    omega
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hexp)).trans (hmain b (by omega))

/-- Elementary binomial upper bound: if `13 ≤ n` and `13 * r ≤ n`, then
`Nat.choose n r ≤ 2 ^ ((n - r) / 2)`. -/
private theorem choose_le_two_pow_half {n r : ℕ} (hn : 13 ≤ n) (hr : 13 * r ≤ n) :
    Nat.choose n r ≤ 2 ^ ((n - r) / 2) := by
  have hsq : Nat.choose n r ^ 2 * 49 ^ (n - r) ≤ 64 ^ n := by
    have hbin : Nat.choose n r * 7 ^ (n - r) ≤ 8 ^ n := by
      have h := Finset.single_le_sum (f := fun m => 1 ^ m * 7 ^ (n - m) * Nat.choose n m)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : r < n + 1))
      simpa [mul_comm] using h.trans_eq (add_pow (1 : ℕ) 7 n).symm
    have h := Nat.pow_le_pow_left hbin 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n - r), mul_comm n, pow_mul, pow_mul] at h
    norm_num at h
    exact h
  have h98 : 2 * 64 ^ n ≤ 98 ^ (n - r) :=
    (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by omega : 13 ≠ 0)).mp <| calc
      (2 * 64 ^ n) ^ 13 = 2 ^ 13 * (64 ^ 13) ^ n := by
        rw [mul_pow, ← pow_mul, mul_comm n, pow_mul]
      _ ≤ (2 * 64 ^ 13) ^ n := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hn)
      _ ≤ 98 ^ (12 * n) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide) n
      _ ≤ (98 ^ (n - r)) ^ 13 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
  have hmul98 : 64 ^ n * (2 * Nat.choose n r ^ 2) ≤ 64 ^ n * 2 ^ (n - r) := calc
    64 ^ n * (2 * Nat.choose n r ^ 2) = Nat.choose n r ^ 2 * (2 * 64 ^ n) := by ring
    _ ≤ Nat.choose n r ^ 2 * 49 ^ (n - r) * 2 ^ (n - r) := by
        have h1 : Nat.choose n r ^ 2 * (2 * 64 ^ n) ≤ Nat.choose n r ^ 2 * (49 * 2) ^ (n - r) :=
          Nat.mul_le_mul_left _ h98
        rw [mul_pow] at h1
        linarith
    _ ≤ 64 ^ n * 2 ^ (n - r) := Nat.mul_le_mul_right _ hsq
  have h2sq := Nat.le_of_mul_le_mul_left hmul98 (Nat.pow_pos (by omega : 0 < 64))
  have hdiv : 2 ^ (n - r) ≤ 2 * (2 ^ ((n - r) / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).mp (by omega)

end Combinatorics

/-! ### Bochert's theorem and transitive index bounds -/

section Transitive

/-- **Bochert's theorem** ([DixonMortimer1996]): if a subgroup `G ≤ Equiv.Perm Ω` acts
preprimitively on a finite type `Ω` and does not contain `alternatingGroup Ω`, then
`((Fintype.card Ω + 1) / 2)! ≤ G.index`. -/
private theorem bochert_index_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [hG : MulAction.IsPreprimitive G Ω]
    (hnot : ¬ alternatingGroup Ω ≤ G) :
    ((Fintype.card Ω + 1) / 2).factorial ≤ G.index := by
  classical
  have hpigeon {S : Finset Ω} (hidx : G.index < S.card.factorial) :
      ∃ g ∈ G, g ≠ 1 ∧ g.supportFinset ⊆ S := by
    have hcard : Fintype.card (Equiv.Perm Ω ⧸ G) < Fintype.card (Equiv.Perm {x : Ω // x ∈ S}) := by
      rw [Fintype.card_perm, Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
      exact hidx
    obtain ⟨σ₁, σ₂, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun σ : Equiv.Perm {x : Ω // x ∈ S} =>
        ((Equiv.Perm.ofSubtype σ : Equiv.Perm Ω) : Equiv.Perm Ω ⧸ G)) hcard
    refine ⟨Equiv.Perm.ofSubtype (σ₁⁻¹ * σ₂),
      by simpa [map_mul, map_inv] using QuotientGroup.eq.mp hEq,
      fun h1 => hne (inv_mul_eq_one.mp (Equiv.Perm.ofSubtype_injective (by simpa using h1))),
      fun y hy => by
        by_contra hyS
        exact (mem_supportFinset_iff.mp hy) (Equiv.Perm.ofSubtype_apply_of_not_mem _ hyS)⟩
  by_contra hlt
  push Not at hlt
  let Free : Finset (Finset Ω) :=
    Finset.univ.filter fun Δ => ∀ g ∈ G, g ≠ 1 → ¬ g.supportFinset ⊆ Δ
  obtain ⟨Δ, hΔ_mem, hΔ_max⟩ := Finset.exists_max_image Free Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ hne hsub =>
      hne (Equiv.Perm.supportFinset_eq_empty_iff.mp (Finset.subset_empty.mp hsub))⟩⟩
  have hΔ_free := (Finset.mem_filter.mp hΔ_mem).2
  have hΔ_lt : Δ.card < (Fintype.card Ω + 1) / 2 := by
    by_contra hge
    obtain ⟨g, hgG, hgne, hgsub⟩ :=
      hpigeon (S := Δ) (lt_of_lt_of_le hlt (Nat.factorial_le (by omega)))
    exact hΔ_free g hgG hgne hgsub
  have hΓ_ge : (Fintype.card Ω + 1) / 2 ≤ (Finset.univ \ Δ).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨h, hhG, hhne, hhsub⟩ :=
    hpigeon (S := Finset.univ \ Δ) (lt_of_lt_of_le hlt (Nat.factorial_le hΓ_ge))
  obtain ⟨x, hx_h⟩ :=
    Finset.ne_empty_iff_nonempty.mp (mt Equiv.Perm.supportFinset_eq_empty_iff.mp hhne)
  have hx_notΔ : x ∉ Δ := (Finset.mem_sdiff.mp (hhsub hx_h)).2
  obtain ⟨g, hgG, hgne, hgsub⟩ : ∃ g ∈ G, g ≠ 1 ∧ g.supportFinset ⊆ insert x Δ := by
    by_contra hnone
    have hle := hΔ_max (insert x Δ) (by simpa [Free] using hnone)
    rw [Finset.card_insert_of_notMem hx_notΔ] at hle
    omega
  have hx_g : x ∈ g.supportFinset := by
    by_contra hnotx
    exact hΔ_free g hgG hgne fun y hy =>
      (Finset.mem_insert.mp (hgsub hy)).resolve_left fun hyx => hnotx (hyx ▸ hy)
  have hmem : ∀ y, g y ≠ y ∧ h y ≠ y ↔ y = x := fun y =>
    ⟨fun ⟨hyg, hyh⟩ => (Finset.mem_insert.mp (hgsub (mem_supportFinset_iff.mpr hyg))).resolve_right
        (Finset.mem_sdiff.mp (hhsub (mem_supportFinset_iff.mpr hyh))).2,
      fun hyx => hyx ▸ ⟨mem_supportFinset_iff.mp hx_g, mem_supportFinset_iff.mp hx_h⟩⟩
  have ⟨hgx, hhx⟩ := (hmem x).mpr rfl
  have hgh : g x ≠ h x := fun heq => hgx <| (hmem (g x)).mp
    ⟨fun h1 => hgx (g.injective h1), fun h1 => hhx (h.injective (heq ▸ h1))⟩
  have hcomm : g * h * g⁻¹ * h⁻¹ = Equiv.swap x (h x) * Equiv.swap x (g x) := by
    ext y
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    have hgi (z : Ω) : g (g⁻¹ z) = z ∧ g⁻¹ (g z) = z := ⟨g.apply_symm_apply z, g.symm_apply_apply z⟩
    have hhi (z : Ω) : h (h⁻¹ z) = z ∧ h⁻¹ (h z) = z := ⟨h.apply_symm_apply z, h.symm_apply_apply z⟩
    grind
  exact hnot (Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG
    (hcomm ▸ isThreeCycle_swap_mul_swap_same hhx.symm hgx.symm hgh.symm)
    (G.mul_mem (G.mul_mem (G.mul_mem hgG hhG) (G.inv_mem hgG)) (G.inv_mem hhG)))

/-- **Unified transitive index bound**: if `Q ≤ Equiv.Perm Ω` acts pretransitively on a finite type
`Ω` with `5 ≤ Fintype.card Ω` and does not contain `alternatingGroup Ω`, then
`2 ^ ((Fintype.card Ω - 1) / 2) ≤ Q.index`. -/
private theorem transitive_index_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : Subgroup (Equiv.Perm Ω)) [hQ : MulAction.IsPretransitive Q Ω] (hm : 5 ≤ Fintype.card Ω)
    (hnot : ¬ alternatingGroup Ω ≤ Q) :
    2 ^ ((Fintype.card Ω - 1) / 2) ≤ Q.index := by
  classical
  by_cases hprim : MulAction.IsPreprimitive Q Ω
  · have hpow (k : ℕ) : 2 ^ k ≤ (k + 1).factorial := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ', Nat.factorial_succ]
        exact Nat.mul_le_mul (by omega) ih
    exact ((show (Fintype.card Ω - 1) / 2 + 1 = (Fintype.card Ω + 1) / 2 by omega) ▸
      hpow ((Fintype.card Ω - 1) / 2)).trans (bochert_index_bound Q hnot)
  · have ⟨B, hB, hB_notSub, hB_ne_univ⟩ :
        ∃ B : Set Ω, MulAction.IsBlock Q B ∧ ¬ B.Subsingleton ∧ B ≠ Set.univ := by
      by_contra hall
      push Not at hall
      exact hprim ⟨fun {B} hB => (em B.Subsingleton).imp_right fun h =>
        hall B hB (Set.not_subsingleton_iff.mp h)⟩
    have hB_ne : B.Nonempty := Set.ne_empty_iff_nonempty.mp fun h =>
      hB_notSub (h ▸ Set.subsingleton_empty)
    have hmul_card : B.ncard * (MulAction.orbit Q B).ncard = Fintype.card Ω := by
      simpa [Nat.card_eq_fintype_card] using hB.ncard_block_mul_ncard_orbit_eq hB_ne
    have ha2 : 2 ≤ B.ncard := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hB_notSub
      have := (Set.one_lt_ncard_iff B.toFinite).mpr ⟨x, y, hx, hy, hxy⟩
      omega
    have hb2 : 2 ≤ (MulAction.orbit Q B).ncard := by
      have hlt : B.ncard < Fintype.card Ω := by
        simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
          Set.ncard_lt_ncard (lt_of_le_of_ne (Set.subset_univ B) hB_ne_univ) Set.finite_univ
      nlinarith
    have hQ_card : Fintype.card Q ≤
        B.ncard.factorial ^ (MulAction.orbit Q B).ncard *
          (MulAction.orbit Q B).ncard.factorial := by
      have h := Cslib.GroupTheory.Perm.card_le_wreath_of_nonempty Q hB_ne
      rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
    have hidx_mul : Q.index * Fintype.card Q = (Fintype.card Ω).factorial := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using Subgroup.index_mul_card Q
    have h2 := hmul_card ▸ two_pow_half_mul_wreath_le_factorial ha2 hb2
    exact Nat.le_of_mul_le_mul_right
      (((Nat.mul_le_mul_left _ hQ_card).trans h2).trans_eq hidx_mul.symm) Fintype.card_pos

end Transitive

/-! ### Intransitive reduction and the group-index `Alt`-support theorem -/

section SupportTheorem

/-- If `H ≤ Equiv.Perm (Fin n)` stabilizes a subset `U : Finset (Fin n)` setwise, then
`Nat.choose n U.card ≤ H.index`. -/
private theorem choose_le_index_of_stabilizes {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    {U : Finset (Fin n)} (hU : ∀ π ∈ H, ∀ x ∈ U, π x ∈ U) :
    Nat.choose n U.card ≤ H.index := by
  classical
  have hiff (π : H) (x : Fin n) : π.val x ∈ U ↔ x ∈ U :=
    ⟨fun h => by simpa using hU _ (H.inv_mem π.property) _ h, hU _ π.property x⟩
  let f : H → Equiv.Perm {x : Fin n // x ∈ U} × Equiv.Perm {x : Fin n // x ∉ U} :=
    fun π => (π.val.subtypePerm (hiff π), π.val.subtypePerm fun x => not_congr (hiff π x))
  have hf : Function.Injective f := fun _ _ h => Subtype.ext <| Equiv.ext fun x => by
    by_cases hx : x ∈ U
    · exact congrArg Subtype.val (Equiv.Perm.congr_fun (congrArg Prod.fst h) ⟨x, hx⟩)
    · exact congrArg Subtype.val (Equiv.Perm.congr_fun (congrArg Prod.snd h) ⟨x, hx⟩)
  have hle : Fintype.card H ≤ U.card.factorial * (n - U.card).factorial := by
    simpa [Fintype.card_perm, Fintype.card_subtype_compl] using Fintype.card_le_of_injective f hf
  have hfac : Nat.choose n U.card * (U.card.factorial * (n - U.card).factorial) ≤
      H.index * (U.card.factorial * (n - U.card).factorial) := calc
    Nat.choose n U.card * (U.card.factorial * (n - U.card).factorial)
        = n.factorial := by
          rw [← mul_assoc,
            Nat.choose_mul_factorial_mul_factorial (by simpa using Finset.card_le_univ U)]
    _ = H.index * Fintype.card H := by
          simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using (Subgroup.index_mul_card H).symm
    _ ≤ H.index * (U.card.factorial * (n - U.card).factorial) := Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right hfac (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

private theorem stabilizer_mem_iff {n : ℕ} {Δ : Finset (Fin n)}
    (π : MulAction.stabilizer (Equiv.Perm (Fin n)) (Δ : Set (Fin n))) (x : Fin n) :
    (π : Equiv.Perm (Fin n)) x ∈ Δ ↔ x ∈ Δ := by
  have h : (π : Equiv.Perm (Fin n)) • (Δ : Set (Fin n)) = (Δ : Set (Fin n)) := π.property
  have h1 : (π : Equiv.Perm (Fin n)) x ∈ (π : Equiv.Perm (Fin n)) • (Δ : Set (Fin n)) ↔
      x ∈ (Δ : Set (Fin n)) := Set.smul_mem_smul_set_iff
  simpa [Finset.mem_coe, h] using h1

/-- Restriction homomorphisms from the setwise stabilizer of `Δ` to `Equiv.Perm {x // x ∉ Δ}`
and `Equiv.Perm {x // x ∈ Δ}`. -/
private def stabilizerRestrictCompl {n : ℕ} (Δ : Finset (Fin n)) :
    MulAction.stabilizer (Equiv.Perm (Fin n)) (Δ : Set (Fin n)) →*
      Equiv.Perm {x : Fin n // x ∉ Δ} where
  toFun π := (π : Equiv.Perm (Fin n)).subtypePerm fun x => not_congr (stabilizer_mem_iff π x)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

private def stabilizerRestrictMem {n : ℕ} (Δ : Finset (Fin n)) :
    MulAction.stabilizer (Equiv.Perm (Fin n)) (Δ : Set (Fin n)) →*
      Equiv.Perm {x : Fin n // x ∈ Δ} where
  toFun π := (π : Equiv.Perm (Fin n)).subtypePerm (stabilizer_mem_iff π)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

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
  let N : Subgroup (alternatingGroup Ω') := ((HK ⊓ pK.ker).map qK).subgroupOf (alternatingGroup Ω')
  have hN_normal : N.Normal := ⟨fun a ha g => by
    rcases ha with ⟨k, ⟨hkH, hkP⟩, hk_eq⟩
    rcases halt g.property with ⟨gK, hgH, hg_eq⟩
    refine ⟨gK * k * gK⁻¹, ⟨H.mul_mem (H.mul_mem hgH hkH) (H.inv_mem hgH), ?_⟩, ?_⟩
    · change pK (gK * k * gK⁻¹) = 1
      rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hkP, mul_one, mul_inv_cancel]
    · simp only [map_mul, map_inv, hk_eq, qK, hg_eq]
      rfl⟩
  have hN_ne_bot : N ≠ ⊥ := fun hbot => by
    choose f hfH hfq using fun τ : alternatingGroup Ω' => halt τ.property
    have hinj : Function.Injective fun τ : alternatingGroup Ω' => pK (f τ) := fun τ₁ τ₂ hEq => by
      dsimp only at hEq
      have hkP : (f τ₁)⁻¹ * f τ₂ ∈ pK.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel]
      have hmem : τ₁⁻¹ * τ₂ ∈ N :=
        ⟨(f τ₁)⁻¹ * f τ₂, ⟨HK.mul_mem (HK.inv_mem (hfH τ₁)) (hfH τ₂), hkP⟩, by
          simp only [map_mul, map_inv, qK, hfq]
          rfl⟩
      exact inv_mul_eq_one.mp (Subgroup.mem_bot.mp (hbot ▸ hmem))
    have hle : Fintype.card (alternatingGroup Ω') ≤ Δ.card.factorial := by
      simpa [Fintype.card_perm] using Fintype.card_le_of_injective _ hinj
    have : Nontrivial Ω' := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hcard_alt : 2 * Fintype.card (alternatingGroup Ω') = (Fintype.card Ω').factorial := by
      simpa [Fintype.card_perm] using two_mul_card_alternatingGroup (α := Ω')
    have hfac_lt : 2 * Δ.card.factorial < (Fintype.card Ω').factorial := calc
      2 * Δ.card.factorial < 5 * Δ.card.factorial := by
        have := Nat.factorial_pos Δ.card
        omega
      _ ≤ Fintype.card Ω' * (Fintype.card Ω' - 1).factorial :=
          Nat.mul_le_mul hge5 (Nat.factorial_le (by omega))
      _ = (Fintype.card Ω').factorial := Nat.mul_factorial_pred (by omega)
    omega
  have hN_top : N = ⊤ :=
    (alternatingGroup.normal_subgroup_eq_bot_or_eq_top
      (by rwa [Nat.card_eq_fintype_card])).resolve_left hN_ne_bot
  intro σ hσ
  rw [mem_altFixingSubgroup_iff] at hσ
  have hσK : σ ∈ K := by
    rw [MulAction.mem_stabilizer_iff]
    ext y
    simp only [Finset.mem_coe, Set.mem_smul_set, Equiv.Perm.smul_def]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hσ.1 x hx).symm ▸ hx, fun hy => ⟨y, hy, hσ.1 y hy⟩⟩
  let τ : Equiv.Perm Ω' := qK ⟨σ, hσK⟩
  have hσ_ofSub : σ = Equiv.Perm.ofSubtype τ := Equiv.ext fun x => by
    by_cases hx : x ∈ Δ
    · rw [hσ.1 x hx, Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hx)]
    · exact (Equiv.Perm.ofSubtype_apply_of_mem τ hx).symm
  have hτ_alt : τ ∈ alternatingGroup Ω' := by
    rw [Equiv.Perm.mem_alternatingGroup, ← Equiv.Perm.sign_ofSubtype, ← hσ_ofSub, hσ.2]
  rcases (hN_top ▸ trivial : (⟨τ, hτ_alt⟩ : alternatingGroup Ω') ∈ N) with ⟨k, ⟨hkH, hkP⟩, hk_eq⟩
  have hk_eq_σ : (k : Equiv.Perm (Fin n)) = σ := Equiv.ext fun x => by
    by_cases hx : x ∈ Δ
    · exact (congrArg Subtype.val (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hkP) ⟨x, hx⟩)).trans
        (hσ.1 x hx).symm
    · exact congrArg Subtype.val (Equiv.Perm.congr_fun hk_eq ⟨x, hx⟩)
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
    have h0 : r = 0 := by omega
    subst h0
    have := Subgroup.index_pos (H := H)
    simp only [Nat.choose_zero_right] at hidx
    omega
  have hchoose_mid {k : ℕ} (hrk : r ≤ k) (hkn : k ≤ n - r) : Nat.choose n r ≤ Nat.choose n k := by
    by_cases hmid : k ≤ n / 2
    · exact Cslib.choose_le_choose_of_le_of_le_half hrk hmid
    · rw [← Nat.choose_symm (by omega : k ≤ n)]
      exact Cslib.choose_le_choose_of_le_of_le_half (by omega) (by omega)
  let Δ : Finset (Fin n) := Finset.univ.filter fun x => (MulAction.orbit H x).ncard < r
  have hΔ_inv : ∀ π ∈ H, ∀ x ∈ Δ, π x ∈ Δ := fun π hπ x hx => by
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have horb : MulAction.orbit H (π x) = MulAction.orbit H x :=
      MulAction.orbit_eq_iff.mpr ⟨⟨π, hπ⟩, rfl⟩
    rwa [horb]
  have hΔ_lt : Δ.card < r := by
    by_contra hge
    let Cands := Δ.powerset.filter fun U => r ≤ U.card ∧ ∀ π ∈ H, ∀ x ∈ U, π x ∈ U
    obtain ⟨U, hU_mem, hU_min⟩ := Finset.exists_min_image Cands Finset.card
      ⟨Δ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by omega, hΔ_inv⟩⟩
    obtain ⟨hU_sub, hU_ge, hU_inv⟩ := by simpa [Cands] using hU_mem
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    let O : Finset (Fin n) := (MulAction.orbit H x₀).toFinset
    have hO_sub : O ⊆ U := fun _ hy => by
      obtain ⟨⟨π, hπ⟩, rfl⟩ := Set.mem_toFinset.mp hy
      exact hU_inv π hπ x₀ hx₀
    have hO_card_lt : O.card < r := by
      simpa [O, Set.ncard_eq_toFinset_card'] using (Finset.mem_filter.mp (hU_sub hx₀)).2
    have hO_pos : 0 < O.card :=
      Finset.card_pos.mpr ⟨x₀, Set.mem_toFinset.mpr (MulAction.mem_orbit_self x₀)⟩
    have hsum := Finset.card_sdiff_add_card_eq_card hO_sub
    have hU_diff_lt : (U \ O).card < r := by
      by_contra hge'
      have hU_diff_inv : ∀ π ∈ H, ∀ x ∈ U \ O, π x ∈ U \ O := fun π hπ x hx => by
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hU_inv π hπ x hx.1, fun hmem => hx.2 ?_⟩
        obtain ⟨⟨γ, hγ⟩, hEq⟩ := Set.mem_toFinset.mp hmem
        exact Set.mem_toFinset.mpr ⟨⟨π⁻¹ * γ, H.mul_mem (H.inv_mem hπ) hγ⟩, by
          simpa [Equiv.Perm.mul_apply, Equiv.Perm.smul_def] using
            congrArg (π⁻¹ : Equiv.Perm (Fin n)) hEq⟩
      have := hU_min (U \ O) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hU_sub), by omega, hU_diff_inv⟩)
      omega
    have := hchoose_mid hU_ge (by omega)
    have := choose_le_index_of_stabilizes H hU_inv
    omega
  set Ω' := {x : Fin n // x ∉ Δ}
  have hΩ'_card : Fintype.card Ω' = n - Δ.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hΩ'_ge5 : 5 ≤ Fintype.card Ω' := by omega
  let K := MulAction.stabilizer (Equiv.Perm (Fin n)) (Δ : Set (Fin n))
  have hHK : H ≤ K := fun π hπ => by
    rw [MulAction.mem_stabilizer_iff]
    ext y
    simp only [Finset.mem_coe, Set.mem_smul_set, Equiv.Perm.smul_def]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hΔ_inv π hπ x hx,
      fun hy => ⟨π⁻¹ y, hΔ_inv π⁻¹ (H.inv_mem hπ) y hy, by simp⟩⟩
  let qK := stabilizerRestrictCompl Δ
  let HK : Subgroup K := H.subgroupOf K
  let Q : Subgroup (Equiv.Perm Ω') := HK.map qK
  have hQ_trans : MulAction.IsPretransitive Q Ω' := ⟨fun x y => by
    have hO_ge (z : Ω') : r ≤ (MulAction.orbit H z.val).toFinset.card := by
      have : ¬ (MulAction.orbit H z.val).ncard < r := by simpa [Δ] using z.property
      simpa [Set.ncard_eq_toFinset_card'] using not_lt.mp this
    let Ox := (MulAction.orbit H x.val).toFinset
    have hOx_ge : r ≤ Ox.card := hO_ge x
    have hOx_gt : n - r < Ox.card := by
      by_contra hle
      have := hchoose_mid hOx_ge (by omega)
      have := choose_le_index_of_stabilizes H (U := Ox) fun π hπ _ hz => by
        obtain ⟨⟨γ, hγ⟩, rfl⟩ := Set.mem_toFinset.mp hz
        exact Set.mem_toFinset.mpr ⟨⟨π * γ, H.mul_mem hπ hγ⟩, rfl⟩
      omega
    have hy_in : y.val ∈ Ox := by
      by_contra hnot
      have hdisj : Disjoint Ox (MulAction.orbit H y.val).toFinset :=
        Finset.disjoint_left.mpr fun _ hzx hzy => hnot <| Set.mem_toFinset.mpr <|
          (MulAction.orbit_eq_iff.mpr (Set.mem_toFinset.mp hzx)) ▸
            (MulAction.orbit_eq_iff.mpr (Set.mem_toFinset.mp hzy)) ▸ MulAction.mem_orbit_self y.val
      have hsum : Ox.card + (MulAction.orbit H y.val).toFinset.card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans (by simp)
      have := hO_ge y
      omega
    obtain ⟨⟨π, hπ⟩, hEq⟩ := Set.mem_toFinset.mp hy_in
    exact ⟨⟨qK ⟨π, hHK hπ⟩, ⟨⟨π, hHK hπ⟩, hπ, rfl⟩⟩, Subtype.ext hEq⟩⟩
  have hqK_surj : Function.Surjective qK := fun τ => by
    have hK : Equiv.Perm.ofSubtype τ ∈ K := by
      rw [MulAction.mem_stabilizer_iff]
      ext y
      simp only [Finset.mem_coe, Set.mem_smul_set, Equiv.Perm.smul_def]
      exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ by
          rwa [Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hx)],
        fun hy => ⟨y, hy, Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hy)⟩⟩
    exact ⟨⟨Equiv.Perm.ofSubtype τ, hK⟩, Equiv.ext fun x =>
      Subtype.ext (Equiv.Perm.ofSubtype_apply_of_mem τ x.property)⟩
  have hQ_idx : Q.index ≤ H.index :=
    (Nat.le_of_dvd Subgroup.index_pos (Subgroup.index_map_dvd HK hqK_surj)).trans
      (Nat.le_of_dvd Subgroup.index_pos (Subgroup.relIndex_dvd_index_of_le hHK))
  have halt_le_Q : alternatingGroup Ω' ≤ Q := by
    by_contra hnot
    have hlb := transitive_index_bound Q hΩ'_ge5 hnot
    have hch := choose_le_two_pow_half (by omega) hr
    have hpow := Nat.pow_le_pow_right (n := 2) (by omega) (by
      rw [hΩ'_card]
      omega : (n - r) / 2 ≤ (Fintype.card Ω' - 1) / 2)
    omega
  exact ⟨Δ, hΔ_lt, altFixingSubgroup_le_of_alternating_le_proj Δ H hΩ'_ge5 (by
    rw [hΩ'_card]
    omega) halt_le_Q⟩

end SupportTheorem

end Cslib.Circuits.Boolean.SymmetricCircuit
