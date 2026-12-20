/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.Basic
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.SupportTheorem

/-!
# Counting-game invariance of symmetric threshold circuits

This module proves counting-game invariance for arbitrary-depth symmetric relational threshold
circuits (after [AndersonDawar2017]  —
Source→Lean: translation of bounded-support symmetric threshold circuits to counting logic /
bijective pebble-game invariance → `eval_eq_of_bijPebbleWinsForever`, `eval_eq_of_size_lt_choose`;
using the infinite `w`-pebble bijective game `Cslib.Logic.FO.BijPebbleWinsForever`, [Hella1996]):
if `C` is a symmetric circuit (`C.IsSymmetric`) on `n` vertices in which every gate has an
`Alt`-support of size at most `k` (with `2 * k + 3 ≤ n`), and Duplicator wins the infinite
`w`-pebble bijective game between two `L`-structures `A` and `B` on `Fin n` with `2 * k ≤ w`, then
`C.eval A = C.eval B`.

Rather than passing through a rigidification transformation, the proof works directly with the
standard Anderson–Dawar symmetry definition `C.IsSymmetric` (`∀ π, ∃ φ, C.IsAut π φ`):

* Every gate `g` has stabilizer projection
  `C.autGateStabilizer g = {π | ∃ φ, C.IsAut π φ ∧ φ g = g}` of index at most `C.size`.
* Any two circuit automorphisms extending the same vertex permutation evaluate every gate
  identically (`RelCircuit.IsAut.evalGate_eq_of_same_perm`).
* In the inductive step at an internal gate `g` with `Alt`-support `S_g`, the subgroup
  `Γ = {(π, φ) ∈ C.autGroup | π ∈ altFixingSubgroup S_g ∧ φ g = g}` preserves `C.children g` and
  projects surjectively onto `G = altFixingSubgroup S_g`. Counting true children in each `Γ`-orbit
  reduces via uniform kernel-fiber sizes to counting valid `t`-tuples in `G`, which are matched
  bijectively by playing `t` rounds of the bijective pebble game.

Combining this invariance theorem with `exists_altSupport_of_index_lt_choose` from
`SupportTheorem.lean` yields `eval_eq_of_size_lt_choose`: no symmetric threshold circuit
(`C.IsSymmetric`) of size strictly less than `Nat.choose n (k + 1)` can separate two structures
that are equivalent in the infinite `w`-pebble bijective game (`2 * k ≤ w`,
`13 * (k + 1) ≤ n`).

## Main results

* `Cslib.Circuits.Boolean.SymmetricCircuit.evalGate_eq_of_bijPebbleWinsForever`: inductive
  gate-level invariance for symmetric circuits with `Alt`-supports of size `≤ k`.
* `Cslib.Circuits.Boolean.SymmetricCircuit.eval_eq_of_bijPebbleWinsForever`: symmetric circuits
  (`C.IsSymmetric`) with `Alt`-supports of size `≤ k` cannot distinguish structures equivalent in
  the infinite `w`-pebble bijective game (`2 * k ≤ w`, `2 * k + 3 ≤ n`).
* `Cslib.Circuits.Boolean.SymmetricCircuit.eval_eq_of_size_lt_choose`: symmetric circuits
  (`C.IsSymmetric`) of size `< Nat.choose n (k + 1)` cannot distinguish structures equivalent in
  the infinite `w`-pebble bijective game (`2 * k ≤ w`, `13 * (k + 1) ≤ n`).
-/

public section

universe u v

open FirstOrder Language Structure Cslib.Logic.FO

namespace Cslib.Circuits.Boolean.SymmetricCircuit

/-! ### Multi-step bijective pebble game -/

section MultiPebble

variable {L : Language.{u, v}} {M N : Type*} [L.Structure M] [L.Structure N]

/-- Lifting placed pebbles preserves a winning position of the infinite bijective pebble game. -/
private theorem bijPebbleWinsForever_of_subset {w : ℕ} {S T : Set (Fin w)} {a : Fin w → M}
    {b : Fin w → N} (hST : S ⊆ T) (h : BijPebbleWinsForever L T a b) :
    BijPebbleWinsForever L S a b := by
  rw [BijPebbleWinsForever, genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth] at h ⊢
  obtain ⟨I, hI, hT⟩ := h
  refine ⟨fun S' a' b' => ∃ T', S' ⊆ T' ∧ I T' a' b',
    ⟨fun ⟨_, hsub, hIT⟩ => (hI.partialIsoOn hIT).mono hsub, fun ⟨_, hsub, hIT⟩ i => ?_⟩,
    T, hST, hT⟩
  obtain ⟨f, hf⟩ := hI.step hIT i
  exact ⟨f, fun c => ⟨insert i _, Set.insert_subset_insert hsub, hf c⟩⟩

private theorem bijPebbleWinsForever_partialIsoOn {w : ℕ} {S : Set (Fin w)} {a : Fin w → M}
    {b : Fin w → N} (h : BijPebbleWinsForever L S a b) : PartialIsoOn L S a b :=
  (h.genPebbleWins 0).partialIsoOn

/-- Simultaneously update `a : Fin w → M` at the `t` positions `j 0, …, j (t - 1)` with values
`x 0, …, x (t - 1)`. -/
private def updateMany {w : ℕ} {α : Type*} :
    ∀ {t : ℕ}, (Fin w → α) → (Fin t → Fin w) → (Fin t → α) → (Fin w → α)
  | 0, a, _, _ => a
  | _ + 1, a, j, x => updateMany (Function.update a (j 0) (x 0)) (j ∘ Fin.succ) (x ∘ Fin.succ)

private theorem updateMany_apply_of_not_mem_range {w : ℕ} {α : Type*} :
    ∀ {t : ℕ} (a : Fin w → α) (j : Fin t → Fin w) (x : Fin t → α) {p : Fin w},
      p ∉ Set.range j → updateMany a j x p = a p
  | 0, _, _, _, _, _ => rfl
  | _ + 1, a, j, x, p, hp => by
    rw [updateMany, updateMany_apply_of_not_mem_range _ (j ∘ Fin.succ) _
        fun ⟨i, hi⟩ => hp ⟨i.succ, hi⟩,
      Function.update_of_ne fun h => hp ⟨0, h.symm⟩]

private theorem updateMany_apply_self {w : ℕ} {α : Type*} :
    ∀ {t : ℕ} (a : Fin w → α) {j : Fin t → Fin w} (_hj : Function.Injective j) (x : Fin t → α)
      (i : Fin t), updateMany a j x (j i) = x i
  | 0, _, _, _, _, i => i.elim0
  | _ + 1, a, j, hj, x, i => by
    rw [updateMany]
    refine Fin.cases ?_ (fun k => updateMany_apply_self _ (hj.comp (Fin.succ_injective _)) _ k) i
    rw [updateMany_apply_of_not_mem_range _ (j ∘ Fin.succ) _
        fun ⟨k, hk⟩ => Fin.succ_ne_zero k (hj hk),
      Function.update_self]

/-- Playing `t` consecutive rounds of the infinite bijective `w`-pebble game on pebble indices
`j 0, …, j (t - 1)` produces a bijection `Φ : (Fin t → M) ≃ (Fin t → N)` preserving winning
positions. -/
private theorem bijPebbleWinsForever_multi {w : ℕ} :
    ∀ {t : ℕ} {S : Set (Fin w)} {a : Fin w → M} {b : Fin w → N} (j : Fin t → Fin w),
      BijPebbleWinsForever L S a b →
      ∃ Φ : (Fin t → M) ≃ (Fin t → N), ∀ x : Fin t → M,
        BijPebbleWinsForever L (S ∪ Set.range j) (updateMany a j x) (updateMany b j (Φ x))
  | 0, _, _, _, _, h =>
    ⟨⟨fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ => funext fun i => i.elim0,
      fun _ => funext fun i => i.elim0⟩,
      fun _ => by simpa [updateMany, Set.range_eq_empty_iff.mpr inferInstance] using h⟩
  | t + 1, S, a, b, j, h => by
    obtain ⟨I, hI, hS⟩ :=
      (genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth (L := L)).mp h
    obtain ⟨f₀, hf₀⟩ := hI.step hS (j 0)
    choose Ψ hΨ using fun c : M => bijPebbleWinsForever_multi (j ∘ Fin.succ)
      ((genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth (L := L)).mpr ⟨I, hI, hf₀ c⟩)
    let Φ : (Fin (t + 1) → M) ≃ (Fin (t + 1) → N) :=
      { toFun := fun x => Fin.cons (f₀ (x 0)) (Ψ (x 0) fun k => x k.succ)
        invFun := fun y => Fin.cons (f₀.symm (y 0)) ((Ψ (f₀.symm (y 0))).symm fun k => y k.succ)
        left_inv := fun _ => funext <| Fin.cases (by simp) fun _ => by simp
        right_inv := fun _ => funext <| Fin.cases (by simp) fun _ => by simp }
    have hset : insert (j 0) S ∪ Set.range (j ∘ Fin.succ) = S ∪ Set.range j := by
      ext p
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_range, Function.comp_apply,
        Fin.exists_fin_succ]
      tauto
    refine ⟨Φ, fun x => ?_⟩
    rw [← hset, updateMany, updateMany]
    exact hΨ (x 0) (x ∘ Fin.succ)

end MultiPebble

/-! ### Even-permutation extension and double-counting lemmas -/

section GroupCounting

/-- Given disjoint `S, D : Finset (Fin n)` with `S.card + D.card + 2 ≤ n`, an enumeration
`d : Fin t ≃ D`, and an injective tuple `z : Fin t → Fin n` disjoint from `S`, there exists an even
permutation `γ ∈ altFixingSubgroup S` sending `d i ↦ z i` for all `i`. -/
private theorem exists_altFixingSubgroup_extending {n t : ℕ} {S D : Finset (Fin n)}
    (hdisj : Disjoint S D) (hn : S.card + D.card + 2 ≤ n)
    (d : Fin t ≃ D) {z : Fin t → Fin n} (hz_inj : Function.Injective z)
    (hz_disj : ∀ i, z i ∉ S) :
    ∃ γ ∈ altFixingSubgroup S, ∀ i : Fin t, γ (d i).val = z i := by
  classical
  let Z : Finset (Fin n) := Finset.univ.image z
  have hZ_card : Z.card = D.card := by
    have ht : t = D.card := by simpa using Fintype.card_congr d
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin, ht]
  have hdisj_Z : Disjoint S Z := Finset.disjoint_left.mpr fun _ hxS hxZ => by
    rcases Finset.mem_image.mp hxZ with ⟨i, _, rfl⟩
    exact hz_disj i hxS
  obtain ⟨eC⟩ : Nonempty ({x : Fin n // x ∉ S ∪ D} ≃ {x : Fin n // x ∉ S ∪ Z}) :=
    Fintype.card_eq.mp <| by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_coe, Finset.card_union_of_disjoint hdisj,
        Finset.card_union_of_disjoint hdisj_Z, hZ_card]
  let f : Fin n → Fin n := fun x =>
    if hxS : x ∈ S then x
    else if hxD : x ∈ D then z (d.symm ⟨x, hxD⟩)
    else (eC ⟨x, by simp [hxS, hxD]⟩).val
  have hf : Function.Injective f := fun x₁ x₂ hEq => by
    have hmemZ (i : Fin t) : z i ∈ Z := Finset.mem_image_of_mem z (Finset.mem_univ i)
    have heC (x : {x : Fin n // x ∉ S ∪ D}) : (eC x).val ∉ S ∧ (eC x).val ∉ Z := by
      simpa using (eC x).property
    dsimp only [f] at hEq
    split_ifs at hEq <;>
      first
      | exact congrArg Subtype.val (d.symm.injective (hz_inj hEq))
      | exact congrArg Subtype.val (eC.injective (Subtype.ext hEq))
      | grind
  let γ₀ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hγ₀_fix (x : Fin n) (hx : x ∈ S) : γ₀ x = x := by simp [γ₀, f, hx]
  have hγ₀_map (i : Fin t) : γ₀ (d i).val = z i := by
    simp [γ₀, f, Finset.disjoint_right.mp hdisj (d i).property, (d i).property]
  rcases Int.units_eq_one_or (Equiv.Perm.sign γ₀) with hsign | hsign
  · exact ⟨γ₀, mem_altFixingSubgroup_iff.mpr ⟨hγ₀_fix, hsign⟩, hγ₀_map⟩
  · have hrem : 1 < (Finset.univ \ (S ∪ D)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj]
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hrem
    have hu' : u ∉ S ∧ u ∉ D := by simpa using hu
    have hv' : v ∉ S ∧ v ∉ D := by simpa using hv
    refine ⟨γ₀ * Equiv.swap u v, mem_altFixingSubgroup_iff.mpr ⟨fun x hx => ?_, ?_⟩, fun i => ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by grind) (by grind), hγ₀_fix x hx]
    · simp [map_mul, hsign, Equiv.Perm.sign_swap huv]
    · have := (d i).property
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by grind) (by grind), hγ₀_map i]

/-- Uniform-fiber counting for a left-equivariant map `φ : Γ → β` from a finite group `Γ` onto a
finset `T`: `|{γ | φ γ = φ 1}| * |{y ∈ T | P y}| = |{γ | P (φ γ)}|`. -/
private theorem card_filter_group_fiber {Γ β : Type*} [Group Γ] [Fintype Γ] [DecidableEq β]
    (φ : Γ → β) (T : Finset β) (himg : ∀ γ, φ γ ∈ T) (hsurj : ∀ y ∈ T, ∃ γ, φ γ = y)
    (hshift : ∀ γ₁ γ₂, φ γ₁ = φ γ₂ ↔ φ (γ₁⁻¹ * γ₂) = φ 1)
    (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter fun γ : Γ => φ γ = φ 1).card * (T.filter P).card =
      (Finset.univ.filter fun γ : Γ => P (φ γ)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := T.filter P) fun γ hγ =>
    Finset.mem_filter.mpr ⟨himg γ, (Finset.mem_filter.mp hγ).2⟩]
  have hfib : ∀ y ∈ T.filter P,
      ((Finset.univ.filter fun γ => P (φ γ)).filter fun γ => φ γ = y).card =
        (Finset.univ.filter fun γ => φ γ = φ 1).card := by
    intro y hy
    obtain ⟨hyT, hyP⟩ := Finset.mem_filter.mp hy
    obtain ⟨γ₀, rfl⟩ := hsurj y hyT
    refine Finset.card_bij (fun γ _ => γ₀⁻¹ * γ)
      (fun γ hγ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
        exact (hshift γ₀ γ).mp hγ.2.symm)
      (fun _ _ _ _ h => mul_left_cancel h)
      (fun κ hκ => ⟨γ₀ * κ, ?_, by simp⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
    have hEq : φ (γ₀ * κ) = φ γ₀ := ((hshift γ₀ (γ₀ * κ)).mpr (by simpa using hκ)).symm
    exact ⟨hEq ▸ hyP, hEq⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

end GroupCounting

/-! ### Main counting-game invariance theorem -/

section MainTheorem

/-- Shared op-dispatch step: once `trueChildrenCount` agrees at `φA g` and `φB g` and the placed
pebbles form a partial isomorphism matching `πA ∘ e` with `πB ∘ e` on an `Alt`-support `S_g` of `g`,
the gate evaluations agree. -/
private theorem evalGate_eq_of_trueChildrenCount_eq {L : Language.{u, v}} {n w : ℕ}
    (C : RelCircuit L n) (A B : L.Structure (Fin n))
    {g : Fin C.size} {S_g : Finset (Fin n)} (hSg_alt : C.IsAltSupport g S_g)
    (hSg_n : S_g.card + 3 ≤ n) (e : Fin S_g.card ≃ S_g)
    {πA πB : Equiv.Perm (Fin n)} {φA φB : Equiv.Perm (Fin C.size)}
    (hφA : C.IsAut πA φA) (hφB : C.IsAut πB φB)
    (ι : Fin S_g.card ↪ Fin w) (S_peb : Set (Fin w)) (a b : Fin w → Fin n)
    (hι_mem : ∀ i, ι i ∈ S_peb) (ha_eq : ∀ i, a (ι i) = πA (e i).val)
    (hb_eq : ∀ i, b (ι i) = πB (e i).val)
    (hpi : @PartialIsoOn L (Fin n) (Fin n) A B w S_peb a b)
    (hcount_eq : C.trueChildrenCount A (φA g) = C.trueChildrenCount B (φB g)) :
    C.evalGate A (φA g) = C.evalGate B (φB g) := by
  rw [C.evalGate_eq A, C.evalGate_eq B, hφA.card_children, hφB.card_children, hcount_eq,
    hφA.1, hφB.1]
  cases hop : C.op g with
  | const _ | not | and | or | maj | threshold _ => rfl
  | eq u v =>
    have ⟨huS, hvS⟩ := C.mem_altSupport_of_op_eq hSg_alt hSg_n hop
    let iu := e.symm ⟨u, huS⟩
    let iv := e.symm ⟨v, hvS⟩
    have heu : (e iu).val = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, huS⟩)
    have hev : (e iv).val = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hvS⟩)
    simp only [GateOp.map, GateOp.evalCount]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    rw [← heu, ← hev, ← ha_eq iu, ← ha_eq iv, ← hb_eq iu, ← hb_eq iv]
    exact @PartialIsoOn.eq_iff L (Fin n) (Fin n) A B w S_peb a b hpi
      (ι iu) (hι_mem iu) (ι iv) (hι_mem iv)
  | rel R args =>
    have hargsS := C.mem_altSupport_of_op_rel hSg_alt hSg_n hop
    let f : Fin _ → Fin w := fun t => ι (e.symm ⟨args t, hargsS t⟩)
    have halign {c : Fin w → Fin n} {π : Equiv.Perm (Fin n)}
        (hc : ∀ i, c (ι i) = π (e i).val) : π ∘ args = c ∘ f := funext fun t => by
      simp only [Function.comp_apply, f, hc]
      exact congrArg π (congrArg Subtype.val (e.apply_symm_apply ⟨args t, hargsS t⟩)).symm
    simp only [GateOp.map, GateOp.evalCount]
    apply Bool.eq_iff_iff.mpr
    rw [@decide_eq_true_iff _ (Classical.propDecidable _),
      @decide_eq_true_iff _ (Classical.propDecidable _), halign ha_eq, halign hb_eq]
    exact @PartialIsoOn.relMap_iff L (Fin n) (Fin n) A B w S_peb a b hpi _ R f fun _ => hι_mem _

/-- The subgroup of circuit automorphisms whose domain permutation lies in `altFixingSubgroup S_g`
and whose gate permutation fixes `g`. -/
private def gateAltAutSubgroup {L : Language.{u, v}} {n : ℕ} (C : RelCircuit L n)
    (g : Fin C.size) (S_g : Finset (Fin n)) : Subgroup C.autGroup where
  carrier := {p | p.val.1 ∈ altFixingSubgroup S_g ∧ p.val.2 g = g}
  one_mem' := ⟨(altFixingSubgroup S_g).one_mem, rfl⟩
  mul_mem' {p₁ p₂} h₁ h₂ := ⟨(altFixingSubgroup S_g).mul_mem h₁.1 h₂.1, by
    change p₁.val.2 (p₂.val.2 g) = g
    rw [h₂.2, h₁.2]⟩
  inv_mem' {p} h := ⟨(altFixingSubgroup S_g).inv_mem h.1, by
    simpa [Equiv.Perm.inv_def] using (congrArg (p.val.2⁻¹ : Equiv.Perm (Fin C.size)) h.2).symm⟩

/-- Gate-action homomorphism of `gateAltAutSubgroup C g S_g` on `Fin C.size`. -/
private def gateAltAutAct {L : Language.{u, v}} {n : ℕ} (C : RelCircuit L n)
    (g : Fin C.size) (S_g : Finset (Fin n)) :
    gateAltAutSubgroup C g S_g →* Equiv.Perm (Fin C.size) where
  toFun p := p.val.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Domain-projection homomorphism of `gateAltAutSubgroup C g S_g` onto `altFixingSubgroup S_g`. -/
private def gateAltAutProj {L : Language.{u, v}} {n : ℕ} (C : RelCircuit L n)
    (g : Fin C.size) (S_g : Finset (Fin n)) :
    gateAltAutSubgroup C g S_g →* altFixingSubgroup S_g where
  toFun p := ⟨p.val.val.1, p.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped Classical in
/-- Partitioning `C.children g` into `gateAltAutSubgroup C g S_g`-orbits reduces equality of true
child counts to orbit-by-orbit equality. -/
private theorem card_filter_children_eq_of_orbit_eq {L : Language.{u, v}} {n : ℕ}
    (C : RelCircuit L n) (g : Fin C.size) (S_g : Finset (Fin n))
    (PA PB : Fin C.size → Prop) [DecidablePred PA] [DecidablePred PB]
    (horb : ∀ h ∈ C.children g,
      ((Finset.univ.image fun p : gateAltAutSubgroup C g S_g =>
          gateAltAutAct C g S_g p h).filter PA).card =
      ((Finset.univ.image fun p : gateAltAutSubgroup C g S_g =>
          gateAltAutAct C g S_g p h).filter PB).card) :
    ((C.children g).filter PA).card = ((C.children g).filter PB).card := by
  classical
  let act := gateAltAutAct C g S_g
  let orb (h : Fin C.size) : Finset (Fin C.size) := Finset.univ.image fun p => act p h
  have horb_eq {a b} (hb : b ∈ orb a) : orb b = orb a := by
    rcases Finset.mem_image.mp hb with ⟨p, -, rfl⟩
    ext z
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q, hq⟩ => ⟨q * p, by simpa [map_mul] using hq⟩,
      fun ⟨q, hq⟩ => ⟨q * p⁻¹, by simpa [map_mul, map_inv] using hq⟩⟩
  let Orbs := (C.children g).image orb
  have hdisj : (Orbs : Set (Finset (Fin C.size))).PairwiseDisjoint id := fun _ h₁ _ h₂ hne => by
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, rfl⟩
    exact Finset.disjoint_left.mpr fun _ hy₁ hy₂ => hne ((horb_eq hy₁).symm.trans (horb_eq hy₂))
  have hbiUnion : Orbs.biUnion id = C.children g := by
    ext y
    simp only [Orbs, Finset.mem_biUnion, Finset.mem_image, id_eq]
    refine ⟨fun ⟨_, ⟨h, hh, hEq⟩, hy⟩ => ?_,
      fun hy => ⟨orb y, ⟨y, hy, rfl⟩, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩⟩
    rcases Finset.mem_image.mp (hEq ▸ hy) with ⟨p, -, rfl⟩
    have hmem := (((C.mem_autGroup_iff _).mp p.val.property).mem_children_iff g h).mpr hh
    exact (congrArg (fun x => (act p) h ∈ C.children x) p.property.2).mp hmem
  have hsum (P : Fin C.size → Prop) [DecidablePred P] :
      ((C.children g).filter P).card = ∑ O ∈ Orbs, (O.filter P).card := by
    rw [← hbiUnion, Finset.filter_biUnion]
    exact Finset.card_biUnion fun _ h₁ _ h₂ hne =>
      (hdisj h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hsum PA, hsum PB]
  refine Finset.sum_congr rfl fun O hO => ?_
  rcases Finset.mem_image.mp hO with ⟨h, hh, rfl⟩
  exact horb h hh

/-- Pebble embedding for a child support `S_h` reusing pebbles `ι` on `S_h ∩ S_g` and fresh
pebbles `j` on `S_h \ S_g`. -/
private def childPebbleEmb {n w t : ℕ} {S_g S_h : Finset (Fin n)}
    (e : Fin S_g.card ≃ S_g) (dEquiv : Fin t ≃ (S_h \ S_g : Finset (Fin n)))
    (e_h : Fin S_h.card ≃ S_h) (ι : Fin S_g.card ↪ Fin w) (j : Fin t → Fin w)
    (hj_inj : Function.Injective j) (hj_not_range : ∀ i : Fin t, j i ∉ Set.range ι) :
    Fin S_h.card ↪ Fin w :=
  ⟨fun r =>
      if hr : (e_h r).val ∈ S_g then ι (e.symm ⟨(e_h r).val, hr⟩)
      else j (dEquiv.symm ⟨(e_h r).val, Finset.mem_sdiff.mpr ⟨(e_h r).property, hr⟩⟩),
    fun _ _ hEq => by
      dsimp only at hEq
      split_ifs at hEq with h1 h2 h2
      · have hval := congrArg Subtype.val (e.symm.injective (ι.injective hEq))
        exact e_h.injective (Subtype.ext hval)
      · exact absurd ⟨_, hEq⟩ (hj_not_range _)
      · exact absurd ⟨_, hEq.symm⟩ (hj_not_range _)
      · have hval := congrArg Subtype.val (dEquiv.symm.injective (hj_inj hEq))
        exact e_h.injective (Subtype.ext hval)⟩

/-- Aligning updated pebble positions on `S_h = (S_h ∩ S_g) ∪ (S_h \ S_g)` with `(π * γ) ∘ e_h`. -/
private theorem updateMany_pebble_align {n w t : ℕ} {S_g S_h : Finset (Fin n)}
    (e : Fin S_g.card ≃ S_g) (dEquiv : Fin t ≃ (S_h \ S_g : Finset (Fin n)))
    (e_h : Fin S_h.card ≃ S_h) (ι : Fin S_g.card ↪ Fin w) (j : Fin t → Fin w)
    (hj_inj : Function.Injective j) (hj_not_range : ∀ i : Fin t, j i ∉ Set.range ι)
    (a : Fin w → Fin n) (π γ : Equiv.Perm (Fin n)) (v z : Fin t → Fin n)
    (ha_eq : ∀ i, a (ι i) = π (e i).val) (hv_eq : ∀ i, v i = π (z i))
    (hγ_G : γ ∈ altFixingSubgroup S_g) (hγ_map : ∀ i, γ (dEquiv i).val = z i)
    (r : Fin S_h.card) :
    updateMany a j v (childPebbleEmb e dEquiv e_h ι j hj_inj hj_not_range r) =
      (π * γ) (e_h r).val := by
  have happly : childPebbleEmb e dEquiv e_h ι j hj_inj hj_not_range r =
      if hr : (e_h r).val ∈ S_g then ι (e.symm ⟨(e_h r).val, hr⟩)
      else j (dEquiv.symm ⟨(e_h r).val, Finset.mem_sdiff.mpr ⟨(e_h r).property, hr⟩⟩) := rfl
  rw [happly]
  split_ifs with hr
  · rw [updateMany_apply_of_not_mem_range _ _ _ fun ⟨m, hm⟩ => hj_not_range m ⟨_, hm.symm⟩, ha_eq]
    simp [Equiv.Perm.mul_apply, (mem_altFixingSubgroup_iff.mp hγ_G).1 _ hr]
  · rw [updateMany_apply_self _ hj_inj, hv_eq]
    let idx := dEquiv.symm ⟨(e_h r).val, Finset.mem_sdiff.mpr ⟨(e_h r).property, hr⟩⟩
    have hdval : (dEquiv idx).val = (e_h r).val := congrArg Subtype.val (dEquiv.apply_symm_apply _)
    have hγval : γ (e_h r).val = z idx := by simpa [hdval] using hγ_map idx
    simp [Equiv.Perm.mul_apply, hγval, idx]

/-- The bijective-game tuple map `Φ₀ z = πB⁻¹ ∘ Φ(πA ∘ z)` preserves injectivity and disjointness
from the already-pebbled support `S_g`. -/
private theorem pebbleTupleEquiv_valid {L : Language.{u, v}} {n w t : ℕ}
    {A B : L.Structure (Fin n)} {S_g : Finset (Fin n)} (e : Fin S_g.card ≃ S_g)
    (πA πB : Equiv.Perm (Fin n)) (ι : Fin S_g.card ↪ Fin w) (j : Fin t → Fin w)
    (hj_inj : Function.Injective j) (hj_not_range : ∀ i : Fin t, j i ∉ Set.range ι)
    (a b : Fin w → Fin n) (ha_eq : ∀ i, a (ι i) = πA (e i).val)
    (hb_eq : ∀ i, b (ι i) = πB (e i).val)
    (Φ : (Fin t → Fin n) ≃ (Fin t → Fin n))
    (hΦ : ∀ v, @BijPebbleWinsForever L (Fin n) (Fin n) A B w
      (Set.range ι ∪ Set.range j) (updateMany a j v) (updateMany b j (Φ v)))
    (z : Fin t → Fin n) :
    let Φ₀ : (Fin t → Fin n) → (Fin t → Fin n) := fun z i => πB⁻¹ (Φ (fun m => πA (z m)) i)
    (Function.Injective z ∧ ∀ i, z i ∉ S_g) ↔
      (Function.Injective (Φ₀ z) ∧ ∀ i, Φ₀ z i ∉ S_g) := by
  intro Φ₀
  have hpi_z := @bijPebbleWinsForever_partialIsoOn L (Fin n) (Fin n) A B w _ _ _
    (hΦ fun m => πA (z m))
  have hΦ_eq (i : Fin t) : Φ (fun m => πA (z m)) i = πB (Φ₀ z i) := by simp [Φ₀]
  have hzi_eq (i₁ i₂ : Fin t) : z i₁ = z i₂ ↔ Φ₀ z i₁ = Φ₀ z i₂ := by
    have h1 := @PartialIsoOn.eq_iff L (Fin n) (Fin n) A B w _ _ _ hpi_z
      (j i₁) (Or.inr ⟨i₁, rfl⟩) (j i₂) (Or.inr ⟨i₂, rfl⟩)
    simpa [updateMany_apply_self _ hj_inj, hΦ_eq] using h1
  have hzi_mem (i : Fin t) (p : Fin S_g.card) : z i = (e p).val ↔ Φ₀ z i = (e p).val := by
    have h1 := @PartialIsoOn.eq_iff L (Fin n) (Fin n) A B w _ _ _ hpi_z
      (j i) (Or.inr ⟨i, rfl⟩) (ι p) (Or.inl ⟨p, rfl⟩)
    have hι_not_j : ι p ∉ Set.range j := fun ⟨m, hm⟩ => hj_not_range m ⟨p, hm.symm⟩
    simpa [updateMany_apply_self _ hj_inj, updateMany_apply_of_not_mem_range _ _ _ hι_not_j,
      ha_eq, hb_eq, hΦ_eq] using h1
  have hmem_iff (i : Fin t) : z i ∈ S_g ↔ Φ₀ z i ∈ S_g := by
    have hS (x : Fin n) : x ∈ S_g ↔ ∃ p, x = (e p).val :=
      ⟨fun h => ⟨e.symm ⟨x, h⟩, by simp⟩, fun ⟨p, hp⟩ => hp ▸ (e p).property⟩
    simp only [hS, hzi_mem]
  exact and_congr (forall₂_congr fun i₁ i₂ => imp_congr (hzi_eq i₁ i₂) Iff.rfl)
    (forall_congr' fun i => not_congr (hmem_iff i))

/-- Lifting gate evaluation invariance across two `G`-extensions agreeing on `S_h \ S_g`. -/
private theorem evalGate_eq_of_agree_on_sdiff {L : Language.{u, v}} {n t : ℕ}
    (C : RelCircuit L n) (h : Fin C.size) {S_g S_h : Finset (Fin n)}
    (hSh_alt : C.IsAltSupport h S_h) (dEquiv : Fin t ≃ (S_h \ S_g : Finset (Fin n)))
    (M : L.Structure (Fin n)) {πM γ₁ γ₂ : Equiv.Perm (Fin n)}
    {φM ψ₁ ψ₂ : Equiv.Perm (Fin C.size)}
    (hγ₁ : γ₁ ∈ altFixingSubgroup S_g) (hγ₂ : γ₂ ∈ altFixingSubgroup S_g)
    (hagree : ∀ i, γ₁ (dEquiv i).val = γ₂ (dEquiv i).val)
    (hφM : C.IsAut πM φM) (hψ₁ : C.IsAut γ₁ ψ₁) (hψ₂ : C.IsAut γ₂ ψ₂) :
    C.evalGate M (φM (ψ₁ h)) = C.evalGate M (φM (ψ₂ h)) := by
  have hG' := mem_altFixingSubgroup_iff.mp
    ((altFixingSubgroup S_g).mul_mem ((altFixingSubgroup S_g).inv_mem hγ₁) hγ₂)
  have hmem : γ₁⁻¹ * γ₂ ∈ altFixingSubgroup S_h := mem_altFixingSubgroup_iff.mpr ⟨fun x hx => by
    by_cases hxS : x ∈ S_g
    · exact hG'.1 x hxS
    · let i := dEquiv.symm ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxS⟩⟩
      have hdi : (dEquiv i).val = x := congrArg Subtype.val (dEquiv.apply_symm_apply _)
      change γ₁⁻¹ (γ₂ x) = x
      rw [← hdi, ← hagree i, Equiv.Perm.inv_def, γ₁.symm_apply_apply], hG'.2⟩
  obtain ⟨θ, hθ, hθ_fix⟩ := (C.mem_autGateStabilizer_iff h _).mp (hSh_alt hmem)
  have hmul : C.IsAut γ₂ (ψ₁ * θ) := by simpa [mul_inv_cancel_left] using hψ₁.mul hθ
  simpa [Equiv.Perm.mul_apply, hθ_fix] using
    (hφM.mul hmul).evalGate_eq_of_same_perm (hφM.mul hψ₂) M h

open scoped Classical in
/-- Orbit-counting transfer: if two `C`-automorphism-invariant predicates `PA, PB` on a child `h`
induce equinumerous sets of valid `D`-tuples (`D = S_h \ S_g`), then `PA` and `PB` hold equally
often on the `gateAltAutSubgroup C g S_g`-orbit of `h`. -/
private theorem card_filter_orbit_eq_of_tuple_card_eq {L : Language.{u, v}} {n t : ℕ}
    (C : RelCircuit L n) (g h : Fin C.size) {S_g S_h : Finset (Fin n)}
    (hSg_alt : C.IsAltSupport g S_g) (hSh_alt : C.IsAltSupport h S_h)
    (hn_SD : S_g.card + (S_h \ S_g).card + 2 ≤ n)
    (dEquiv : Fin t ≃ (S_h \ S_g : Finset (Fin n)))
    (A B : L.Structure (Fin n)) (πA πB : Equiv.Perm (Fin n)) (φA φB : Equiv.Perm (Fin C.size))
    (hφA : C.IsAut πA φA) (hφB : C.IsAut πB φB)
    (htuple_eq :
      (Finset.univ.filter fun z : Fin t → Fin n =>
        Function.Injective z ∧ (∀ i, z i ∉ S_g) ∧
          ∃ γ ∈ altFixingSubgroup S_g, (∀ i, γ (dEquiv i).val = z i) ∧
            ∃ ψ, C.IsAut γ ψ ∧ C.evalGate A (φA (ψ h)) = true).card =
      (Finset.univ.filter fun z : Fin t → Fin n =>
        Function.Injective z ∧ (∀ i, z i ∉ S_g) ∧
          ∃ γ ∈ altFixingSubgroup S_g, (∀ i, γ (dEquiv i).val = z i) ∧
            ∃ ψ, C.IsAut γ ψ ∧ C.evalGate B (φB (ψ h)) = true).card) :
    ((Finset.univ.image fun p : gateAltAutSubgroup C g S_g =>
        gateAltAutAct C g S_g p h).filter fun y => C.evalGate A (φA y) = true).card =
    ((Finset.univ.image fun p : gateAltAutSubgroup C g S_g =>
        gateAltAutAct C g S_g p h).filter fun y => C.evalGate B (φB y) = true).card := by
  classical
  let G := altFixingSubgroup S_g
  let Γ := gateAltAutSubgroup C g S_g
  let act := gateAltAutAct C g S_g
  let proj := gateAltAutProj C g S_g
  let T := Finset.univ.filter fun z : Fin t → Fin n => Function.Injective z ∧ ∀ i, z i ∉ S_g
  have hproj_surj : Function.Surjective proj := fun ⟨π, hπG⟩ => by
    obtain ⟨φ, hφ, hfix⟩ := (C.mem_autGateStabilizer_iff g π).mp (hSg_alt hπG)
    exact ⟨⟨⟨(π, φ), (C.mem_autGroup_iff _).mpr hφ⟩, hπG, hfix⟩, rfl⟩
  have hcount_side (M : L.Structure (Fin n)) (πM : Equiv.Perm (Fin n))
      (φM : Equiv.Perm (Fin C.size)) (hφM : C.IsAut πM φM) :
      let PM (y : Fin C.size) : Prop := C.evalGate M (φM y) = true
      let QM (z : Fin t → Fin n) : Prop :=
        ∃ γ ∈ G, (∀ i, γ (dEquiv i).val = z i) ∧ ∃ ψ, C.IsAut γ ψ ∧ PM (ψ h)
      (Finset.univ.filter fun p : Γ => act p h = h).card *
          ((Finset.univ.image fun p : Γ => act p h).filter PM).card =
        (Finset.univ.filter fun p : Γ => proj p = 1).card *
          ((Finset.univ.filter fun γ : G => (fun i => γ.val (dEquiv i).val) =
              fun i => (dEquiv i).val).card * (T.filter QM).card) := by
    intro PM QM
    let PM_G (π : Equiv.Perm (Fin n)) : Prop := ∃ ψ, C.IsAut π ψ ∧ PM (ψ h)
    have h1 := card_filter_group_fiber (fun p : Γ => act p h)
      (Finset.univ.image fun p : Γ => act p h)
      (fun p => Finset.mem_image_of_mem _ (Finset.mem_univ p))
      (fun _ hy => by
        rcases Finset.mem_image.mp hy with ⟨p, -, rfl⟩
        exact ⟨p, rfl⟩)
      (fun _ _ => by simpa [Equiv.Perm.inv_def, Equiv.symm_apply_eq] using eq_comm) PM
    have h2 := card_filter_group_fiber proj Finset.univ (fun _ => Finset.mem_univ _)
      (fun x _ => hproj_surj x)
      (fun _ _ => by rw [map_mul, map_inv, map_one, inv_mul_eq_one, eq_comm])
      (fun x : G => PM_G x.val)
    have h3 := card_filter_group_fiber (fun γ : G => fun i => γ.val (dEquiv i).val) T
      (fun γ => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfix := (mem_altFixingSubgroup_iff.mp γ.property).1
        refine ⟨fun _ _ h => dEquiv.injective (Subtype.ext (γ.val.injective h)),
          fun i hmem => Finset.disjoint_right.mp Finset.disjoint_sdiff (dEquiv i).property
            (γ.val.injective (hfix _ hmem).symm ▸ hmem)⟩)
      (fun z hz => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        obtain ⟨γ, hγG, hγm⟩ :=
          exists_altFixingSubgroup_extending Finset.disjoint_sdiff hn_SD dEquiv hz.1 hz.2
        exact ⟨⟨γ, hγG⟩, funext hγm⟩)
      (fun _ _ => by
        simp only [funext_iff, Subgroup.coe_mul, InvMemClass.coe_inv, OneMemClass.coe_one,
          Equiv.Perm.coe_mul, Equiv.Perm.coe_one, Function.comp_apply, id_eq, Equiv.Perm.inv_def,
          Equiv.symm_apply_eq]
        exact forall_congr' fun _ => eq_comm) QM
    have hfilt1 : (Finset.univ.filter fun p : Γ => PM (act p h)) =
        Finset.univ.filter fun p : Γ => PM_G (proj p).val := by
      ext p
      have hp_aut : C.IsAut (proj p).val (act p) := (C.mem_autGroup_iff _).mp p.val.property
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hPM => ⟨act p, hp_aut, hPM⟩, fun ⟨ψ, hψ, hPM⟩ => by
        simpa [PM, act, Equiv.Perm.mul_apply] using
          ((hφM.mul hp_aut).evalGate_eq_of_same_perm (hφM.mul hψ) M h).trans hPM⟩
    have hfilt2 : (Finset.univ.filter fun x : G => PM_G x.val) =
        Finset.univ.filter fun γ : G => QM (fun i => γ.val (dEquiv i).val) := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hP => ⟨γ.val, γ.property, fun _ => rfl, hP⟩,
        fun ⟨γ₁, hγ₁G, hγ₁m, ψ₁, hψ₁, hPM₁⟩ => ?_⟩
      obtain ⟨ψ₂, hψ₂, _⟩ := (C.mem_autGateStabilizer_iff g γ.val).mp (hSg_alt γ.property)
      exact ⟨ψ₂, hψ₂, (evalGate_eq_of_agree_on_sdiff C h hSh_alt dEquiv M
        hγ₁G γ.property hγ₁m hφM hψ₁ hψ₂).symm.trans hPM₁⟩
    simp only [map_one, Equiv.Perm.coe_one, id_eq, OneMemClass.coe_one] at h1 h2 h3
    rw [h1, hfilt1, ← h2, hfilt2, ← h3]
    congr 1
  have hstab_pos : 0 < (Finset.univ.filter fun p : Γ => act p h = h).card :=
    Finset.card_pos.mpr ⟨1, by simp⟩
  refine Nat.eq_of_mul_eq_mul_left hstab_pos ?_
  rw [hcount_side A πA φA hφA, hcount_side B πB φB hφB]
  congr 2
  convert htuple_eq using 1 <;>
  · congr 1
    ext z
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
    rfl

/-- Inductive gate-level invariance: if every gate of `C` has an `Alt`-support of size `≤ k`
(with `2 * k + 3 ≤ n`), `2 * k ≤ w`, `φA` extends `πA`, `φB` extends `πB`, and a winning position
of the infinite `w`-pebble bijective game on `(A, B)` matches `πA ∘ e` with `πB ∘ e` on an
`Alt`-support `S_g` of `g` of size `≤ k`, then `C.evalGate A (φA g) = C.evalGate B (φB g)`. -/
theorem evalGate_eq_of_bijPebbleWinsForever {L : Language.{u, v}} {n k w : ℕ}
    (C : RelCircuit L n)
    (hsupp : ∀ g : Fin C.size, ∃ S : Finset (Fin n), S.card ≤ k ∧ C.IsAltSupport g S)
    (hn : 2 * k + 3 ≤ n) (hw : 2 * k ≤ w)
    (A B : L.Structure (Fin n)) :
    ∀ (d : ℕ) (g : Fin C.size), C.depth g ≤ d →
      ∀ (S_g : Finset (Fin n)), S_g.card ≤ k → C.IsAltSupport g S_g →
        ∀ (e : Fin S_g.card ≃ S_g) (πA πB : Equiv.Perm (Fin n))
          (φA φB : Equiv.Perm (Fin C.size)),
          C.IsAut πA φA → C.IsAut πB φB →
          ∀ (ι : Fin S_g.card ↪ Fin w) (S_peb : Set (Fin w))
            (a b : Fin w → Fin n),
            (∀ i, ι i ∈ S_peb) →
            (∀ i, a (ι i) = πA (e i).val) →
            (∀ i, b (ι i) = πB (e i).val) →
            @BijPebbleWinsForever L (Fin n) (Fin n) A B w S_peb a b →
            C.evalGate A (φA g) = C.evalGate B (φB g) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro g hdepth S_g hSg_card hSg_alt e πA πB φA φB hφA hφB ι S_peb a b hι_mem ha_eq hb_eq hwin
    have hwin_sub : @BijPebbleWinsForever L (Fin n) (Fin n) A B w (Set.range ι) a b :=
      @bijPebbleWinsForever_of_subset L (Fin n) (Fin n) A B w _ _ a b
        (fun _ ⟨i, hi⟩ => hi ▸ hι_mem i) hwin
    refine evalGate_eq_of_trueChildrenCount_eq C A B hSg_alt (by omega) e hφA hφB ι S_peb a b
      hι_mem ha_eq hb_eq (@bijPebbleWinsForever_partialIsoOn L (Fin n) (Fin n) A B w S_peb a b hwin)
      ?_
    rw [hφA.trueChildrenCount_eq, hφB.trueChildrenCount_eq]
    refine card_filter_children_eq_of_orbit_eq C g S_g _ _ fun h hh => ?_
    obtain ⟨S_h, hSh_card, hSh_alt⟩ := hsupp h
    let D : Finset (Fin n) := S_h \ S_g
    have hD_card : D.card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hSh_card
    have hn_SD : S_g.card + D.card + 2 ≤ n := by omega
    set t := D.card
    let dEquiv : Fin t ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
    let freePebbles : Finset (Fin w) := (Finset.univ.image ι)ᶜ
    have hfree_card : t ≤ freePebbles.card := by
      rw [Finset.card_compl, Finset.card_image_of_injective _ ι.injective, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      omega
    let freeEquiv : Fin freePebbles.card ≃ freePebbles :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe freePebbles)).symm
    let j : Fin t → Fin w := fun i => (freeEquiv ⟨i.val, lt_of_lt_of_le i.isLt hfree_card⟩).val
    have hj_inj : Function.Injective j := fun _ _ hEq =>
      Fin.ext (Fin.mk.inj (freeEquiv.injective (Subtype.ext hEq)))
    have hj_not_range : ∀ i : Fin t, j i ∉ Set.range ι := fun i ⟨p, hp⟩ =>
      (Finset.mem_compl.mp (freeEquiv _).property)
        (hp ▸ Finset.mem_image_of_mem ι (Finset.mem_univ p))
    obtain ⟨Φ, hΦ⟩ := @bijPebbleWinsForever_multi L (Fin n) (Fin n) A B w t _ a b j hwin_sub
    let Φ₀ : (Fin t → Fin n) ≃ (Fin t → Fin n) :=
      ((Equiv.arrowCongr (Equiv.refl (Fin t)) πA).trans Φ).trans
        (Equiv.arrowCongr (Equiv.refl (Fin t)) πB.symm)
    have hΦ₀_valid := pebbleTupleEquiv_valid e πA πB ι j hj_inj hj_not_range a b ha_eq hb_eq Φ hΦ
    refine card_filter_orbit_eq_of_tuple_card_eq C g h hSg_alt hSh_alt hn_SD dEquiv A B
      πA πB φA φB hφA hφB ?_
    have hΦ₀_Q (z : Fin t → Fin n) (hz_inj : Function.Injective z) (hz_disj : ∀ i, z i ∉ S_g) :
        (∃ γ ∈ altFixingSubgroup S_g, (∀ i, γ (dEquiv i).val = z i) ∧
          ∃ ψ, C.IsAut γ ψ ∧ C.evalGate A (φA (ψ h)) = true) ↔
        (∃ γ ∈ altFixingSubgroup S_g, (∀ i, γ (dEquiv i).val = Φ₀ z i) ∧
          ∃ ψ, C.IsAut γ ψ ∧ C.evalGate B (φB (ψ h)) = true) := by
      have hvalid' := (hΦ₀_valid z).mp ⟨hz_inj, hz_disj⟩
      obtain ⟨γA, hγA_G, hγA_map⟩ :=
        exists_altFixingSubgroup_extending Finset.disjoint_sdiff hn_SD dEquiv hz_inj hz_disj
      obtain ⟨γB, hγB_G, hγB_map⟩ :=
        exists_altFixingSubgroup_extending Finset.disjoint_sdiff hn_SD dEquiv hvalid'.1 hvalid'.2
      obtain ⟨ψA, hψA, _⟩ := (C.mem_autGateStabilizer_iff g _).mp (hSg_alt hγA_G)
      obtain ⟨ψB, hψB, _⟩ := (C.mem_autGateStabilizer_iff g _).mp (hSg_alt hγB_G)
      let e_h : Fin S_h.card ≃ S_h := (Fintype.equivFinOfCardEq (Fintype.card_coe S_h)).symm
      let ι_h := childPebbleEmb e dEquiv e_h ι j hj_inj hj_not_range
      have heval_eq : C.evalGate A ((φA * ψA) h) = C.evalGate B ((φB * ψB) h) :=
        ih (C.depth h) (lt_of_lt_of_le (C.depth_lt_of_mem_children hh) hdepth) h le_rfl
          S_h hSh_card hSh_alt e_h (πA * γA) (πB * γB) (φA * ψA) (φB * ψB)
          (hφA.mul hψA) (hφB.mul hψB) ι_h (Set.range ι ∪ Set.range j)
          (updateMany a j fun m => πA (z m)) (updateMany b j (Φ fun m => πA (z m)))
          (fun r => by
            have happly : ι_h r = if hr : (e_h r).val ∈ S_g then ι (e.symm ⟨(e_h r).val, hr⟩)
              else j (dEquiv.symm ⟨(e_h r).val, Finset.mem_sdiff.mpr ⟨(e_h r).property, hr⟩⟩) := rfl
            rw [happly]
            split_ifs <;> simp)
          (updateMany_pebble_align e dEquiv e_h ι j hj_inj hj_not_range a πA γA
            (fun m => πA (z m)) z ha_eq (fun _ => rfl) hγA_G hγA_map)
          (updateMany_pebble_align e dEquiv e_h ι j hj_inj hj_not_range b πB γB
            (Φ fun m => πA (z m)) (Φ₀ z) hb_eq (fun i => by
              change Φ (fun m => πA (z m)) i = πB (πB.symm (Φ (fun m => πA (z m)) i))
              rw [πB.apply_symm_apply]) hγB_G hγB_map)
          (hΦ fun m => πA (z m))
      exact ⟨fun ⟨γ, hγG, hγm, ψ, hψ, hA⟩ => ⟨γB, hγB_G, hγB_map, ψB, hψB,
          heval_eq.symm.trans ((evalGate_eq_of_agree_on_sdiff C h hSh_alt dEquiv A hγG hγA_G
            (fun i => (hγm i).trans (hγA_map i).symm) hφA hψ hψA).symm.trans hA)⟩,
        fun ⟨γ, hγG, hγm, ψ, hψ, hB⟩ => ⟨γA, hγA_G, hγA_map, ψA, hψA,
          heval_eq.trans ((evalGate_eq_of_agree_on_sdiff C h hSh_alt dEquiv B hγG hγB_G
            (fun i => (hγm i).trans (hγB_map i).symm) hφB hψ hψB).symm.trans hB)⟩⟩
    simp_rw [Finset.card_filter]
    refine Fintype.sum_equiv Φ₀ _ _ fun z =>
      if_congr ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩ rfl rfl
    · have hv := (hΦ₀_valid z).mp ⟨h1, h2⟩
      exact ⟨hv.1, hv.2, (hΦ₀_Q z h1 h2).mp h3⟩
    · have hv := (hΦ₀_valid z).mpr ⟨h1, h2⟩
      exact ⟨hv.1, hv.2, (hΦ₀_Q z hv.1 hv.2).mpr h3⟩

/-- **Counting-game invariance for symmetric threshold circuits** (after [AndersonDawar2017];
[Hella1996]): if `C` is symmetric
(`C.IsSymmetric`), every gate of `C` has an `Alt`-support of size at most `k` (with
`2 * k + 3 ≤ n`), and Duplicator wins the infinite `w`-pebble bijective game on `(A, B)` from `∅`
(`2 * k ≤ w`), then `C.eval A = C.eval B`. -/
theorem eval_eq_of_bijPebbleWinsForever {L : Language.{u, v}} {n k w : ℕ}
    (C : RelCircuit L n) (hSym : C.IsSymmetric)
    (hsupp : ∀ g : Fin C.size, ∃ S : Finset (Fin n), S.card ≤ k ∧ C.IsAltSupport g S)
    (hn : 2 * k + 3 ≤ n) (hw : 2 * k ≤ w)
    (A B : L.Structure (Fin n)) (a₀ b₀ : Fin w → Fin n)
    (hwin : @BijPebbleWinsForever L (Fin n) (Fin n) A B w ∅ a₀ b₀) :
    C.eval A = C.eval B := by
  have : IsEmpty (Fin (∅ : Finset (Fin n)).card) := by
    rw [Finset.card_empty]
    infer_instance
  simpa using evalGate_eq_of_bijPebbleWinsForever C hsupp hn hw A B
    (C.depth C.out) C.out le_rfl ∅ (by simp) (C.isAltSupport_out_empty hSym)
    (Equiv.equivOfIsEmpty _ _) 1 1 1 1 C.isAut_one C.isAut_one Function.Embedding.ofIsEmpty
    ∅ a₀ b₀ isEmptyElim isEmptyElim isEmptyElim hwin

/-- **Combined support + counting invariance theorem**: if `13 * (k + 1) ≤ n`,
`2 * k ≤ w`, `C` is a symmetric threshold circuit (`C.IsSymmetric`) on `n` vertices of size
`C.size < Nat.choose n (k + 1)`, and Duplicator wins the infinite `w`-pebble bijective game on
`(A, B)` from `∅`, then `C.eval A = C.eval B`. -/
theorem eval_eq_of_size_lt_choose {L : Language.{u, v}} {n k w : ℕ}
    (C : RelCircuit L n) (hSym : C.IsSymmetric)
    (hk : 13 * (k + 1) ≤ n) (hw : 2 * k ≤ w)
    (hsize : C.size < Nat.choose n (k + 1))
    (A B : L.Structure (Fin n)) (a₀ b₀ : Fin w → Fin n)
    (hwin : @BijPebbleWinsForever L (Fin n) (Fin n) A B w ∅ a₀ b₀) :
    C.eval A = C.eval B :=
  eval_eq_of_bijPebbleWinsForever C hSym (fun g => by
    obtain ⟨S, hScard, hSalt⟩ := exists_altSupport_of_index_lt_choose hk (C.autGateStabilizer g)
      (lt_of_le_of_lt (C.autGateStabilizer_index_le_size hSym g) hsize)
    exact ⟨S, Nat.lt_succ_iff.mp hScard, hSalt⟩) (by omega) hw A B a₀ b₀ hwin

end MainTheorem

end Cslib.Circuits.Boolean.SymmetricCircuit
