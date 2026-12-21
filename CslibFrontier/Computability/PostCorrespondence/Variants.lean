/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Morphism
public import CslibFrontier.Computability.PostCorrespondence.Modified
public import CslibFrontier.Foundations.Data.List.ListsUpTo

import Cslib.Computability.Languages.Language
import CslibFrontier.Computability.PostCorrespondence.Undecidable
import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.Foundations.Data.List.Primrec

/-!
# Post correspondence problem variants and decidability boundaries

This module connects `Cslib.PostCorrespondence` to free-monoid morphisms (`Language.Hom`) and
formalizes the decidable and size-reduced PCP variants of Harju and Karhumäki
[HarjuKarhumaki1997, Chapter 7, §§3.1–3.2, pp. 446–450], contrasting them with the undecidability
of binary PCP and MPCP in `CslibFrontier.Computability.PostCorrespondence.Undecidable`.

## Main definitions

* `Cslib.PostCorrespondence.topHom`, `Cslib.PostCorrespondence.bottomHom`,
  `Cslib.PostCorrespondence.dominoesOfHoms`: translation between domino lists and pairs of
  free-monoid morphisms `Language.Hom`.
* `Cslib.PostCorrespondence.BoundedSolvable`: length-bounded (restricted) PCP
  [HarjuKarhumaki1997, §3.1, p. 449].
* `Cslib.PostCorrespondence.GPCPInstance`, `Cslib.PostCorrespondence.GPCPInstance.Solvable`,
  `Cslib.PostCorrespondence.GPCPInstance.toPCP`: generalized PCP instances and the shift-morphism
  reduction to PCP [HarjuKarhumaki1997, §3.2, pp. 449–450].
* `Cslib.PostCorrespondence.PCPSolvableOfSize`, `Cslib.PostCorrespondence.GPCPSolvableOfSize`:
  size-bounded problems `PCP(n)` and `GPCP(n)`.

## Main results

* `Cslib.PostCorrespondence.solvable_iff_equalitySet_nonempty`,
  `Cslib.PostCorrespondence.solvable_dominoesOfHoms_iff`,
  `Cslib.PostCorrespondence.gpcpSolvable_iff_genEqualitySet_nonempty`: equivalence between domino
  (G)PCP and (generalized) equality-set nonemptiness.
* `Cslib.PostCorrespondence.computablePred_boundedSolvable`: length-bounded (restricted) PCP is
  decidable [HarjuKarhumaki1997, §3.1, p. 449].
* `Cslib.PostCorrespondence.computablePred_solvable_unit`: unary-target PCP is decidable
  [HarjuKarhumaki1997, §3.1, p. 448], contrasting with binary undecidability
  (`not_computablePred_solvable_bool`).
* `Cslib.PostCorrespondence.computablePred_periodic_solvable`,
  `Cslib.PostCorrespondence.decidableSolvableOfIsPeriodic`,
  `Cslib.PostCorrespondence.decidableEqualitySetNonemptyOfIsPeriodic`: **PCP is decidable for
  instances with a periodic morphism** [HarjuKarhumaki1997, Theorem 3.1, p. 448].
* `Cslib.PostCorrespondence.GPCPInstance.solvable_toPCP_iff`,
  `Cslib.PostCorrespondence.length_gpcpToPCP_le`,
  `Cslib.PostCorrespondence.gpcpSolvableOfSize_manyOneReducible`,
  `Cslib.PostCorrespondence.not_computablePred_pcpSolvableOfSize_of_gpcp`: **`GPCP(n) ≤₀ PCP(n+2)`**
  via shift morphisms, so undecidability of `GPCP(n)` implies undecidability of `PCP(n + 2)`
  [HarjuKarhumaki1997, Theorem 3.2, pp. 449–450], and `not_computablePred_gpcpSolvable_bool`.

## References

* [T. Harju and J. Karhumäki, *Morphisms*, Handbook of Formal Languages, Vol. 1, Chapter 7,
  pp. 439–510][HarjuKarhumaki1997]
-/

public section

open scoped Computability

namespace Cslib.PostCorrespondence

open Cslib.ForMathlib.Language.Hom (IsPeriodic lift_apply_singleton)
open Cslib.ForMathlib.List (listsUpTo mem_listsUpTo)

variable {α β : Type*}

/-! ### Morphism–domino correspondence (§3.1) -/

/-- The top morphism `Fin P.length → List α` of a PCP instance `P`. -/
def topHom (P : List (Domino α)) : Language.Hom (Fin P.length) α :=
  Language.Hom.lift fun i => (P.get i).top

/-- The bottom morphism `Fin P.length → List α` of a PCP instance `P`. -/
def bottomHom (P : List (Domino α)) : Language.Hom (Fin P.length) α :=
  Language.Hom.lift fun i => (P.get i).bottom

theorem topHom_apply (P : List (Domino α)) (is : List (Fin P.length)) :
    topHom P is = tops (is.map P.get) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [Language.Hom.map_cons, List.map_cons, tops_cons, ih, topHom, lift_apply_singleton]

theorem bottomHom_apply (P : List (Domino α)) (is : List (Fin P.length)) :
    bottomHom P is = bottoms (is.map P.get) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [Language.Hom.map_cons, List.map_cons, bottoms_cons, ih, bottomHom, lift_apply_singleton]

/-- A PCP instance is solvable iff the equality set of its top and bottom morphisms is nonempty
[HarjuKarhumaki1997, §3.1, p. 447]. -/
theorem solvable_iff_equalitySet_nonempty (P : List (Domino α)) :
    Solvable P ↔ (Cslib.Language.equalitySet (topHom P) (bottomHom P)).Nonempty := by
  rw [solvable_iff_exists_indices]
  constructor
  · rintro ⟨is, hne, heq⟩
    exact ⟨is, hne, by rw [topHom_apply, bottomHom_apply, heq]⟩
  · rintro ⟨is, hne, heq⟩
    exact ⟨is, hne, by rwa [topHom_apply, bottomHom_apply] at heq⟩

/-- The PCP domino list of cardinality `n` induced by two morphisms `h, g : Language.Hom (Fin n) α`.
-/
def dominoesOfHoms {n : ℕ} (h g : Language.Hom (Fin n) α) : List (Domino α) :=
  (List.finRange n).map fun i => ⟨h [i], g [i]⟩

@[simp]
theorem length_dominoesOfHoms {n : ℕ} (h g : Language.Hom (Fin n) α) :
    (dominoesOfHoms h g).length = n := by
  simp [dominoesOfHoms]

private theorem tops_map_dominoOfHoms {n : ℕ} (h g : Language.Hom (Fin n) α) (w : List (Fin n)) :
    tops (w.map fun i => (⟨h [i], g [i]⟩ : Domino α)) = h w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, tops_cons, ih, ← Language.Hom.map_cons]

private theorem bottoms_map_dominoOfHoms {n : ℕ} (h g : Language.Hom (Fin n) α)
    (w : List (Fin n)) :
    bottoms (w.map fun i => (⟨h [i], g [i]⟩ : Domino α)) = g w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, bottoms_cons, ih, ← Language.Hom.map_cons]

private theorem exists_word_of_dominoesOfHoms {n : ℕ} (h g : Language.Hom (Fin n) α) :
    ∀ {ds : List (Domino α)}, (∀ d ∈ ds, d ∈ dominoesOfHoms h g) →
      ∃ w : List (Fin n), ds = w.map fun i => ⟨h [i], g [i]⟩
  | [], _ => ⟨[], rfl⟩
  | d :: ds, hmem => by
    have hd : d ∈ dominoesOfHoms h g := hmem d List.mem_cons_self
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
    obtain ⟨w, hw⟩ := exists_word_of_dominoesOfHoms h g fun e he =>
      hmem e (List.mem_cons_of_mem _ he)
    exact ⟨i :: w, by rw [List.map_cons, hw]⟩

/-- The domino list `dominoesOfHoms h g` is solvable iff `E(h, g)` is nonempty. -/
theorem solvable_dominoesOfHoms_iff {n : ℕ} (h g : Language.Hom (Fin n) α) :
    Solvable (dominoesOfHoms h g) ↔ (Cslib.Language.equalitySet h g).Nonempty := by
  constructor
  · rintro ⟨ds, hne, hmem, heq⟩
    obtain ⟨w, rfl⟩ := exists_word_of_dominoesOfHoms h g hmem
    refine ⟨w, fun hw => hne (by rw [hw, List.map_nil]), ?_⟩
    rwa [tops_map_dominoOfHoms, bottoms_map_dominoOfHoms] at heq
  · rintro ⟨w, hne, heq⟩
    refine ⟨w.map fun i => ⟨h [i], g [i]⟩, fun hnil => hne (List.map_eq_nil_iff.mp hnil),
      fun d hd => ?_, by rw [tops_map_dominoOfHoms, bottoms_map_dominoOfHoms, heq]⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-! ### Primitive recursiveness of `tops`, `bottoms`, and `Cslib.ForMathlib.List.listsUpTo` -/

theorem primrec_tops [Primcodable α] : Primrec (tops : List (Domino α) → List α) :=
  Primrec.list_flatMap Primrec.id (Domino.primrec_top.comp Primrec.snd).to₂

theorem primrec_bottoms [Primcodable α] : Primrec (bottoms : List (Domino α) → List α) :=
  Primrec.list_flatMap Primrec.id (Domino.primrec_bottom.comp Primrec.snd).to₂

private theorem primrec₂_listsUpTo [Primcodable α] :
    Primrec₂ (listsUpTo : List α → ℕ → List (List α)) := by
  have hstep : Primrec₂ fun (l : List α) (acc : ℕ × List (List α)) =>
      ([] : List α) :: l.flatMap fun a => acc.2.map (a :: ·) := by
    have hmap : Primrec₂ fun (x : List α × (ℕ × List (List α))) (a : α) =>
        x.2.2.map (a :: ·) := by
      have hcons : Primrec₂ fun (y : (List α × (ℕ × List (List α))) × α) (w : List α) =>
          y.2 :: w :=
        Primrec₂.mk <| Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
      exact Primrec₂.mk <| Primrec.list_map
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hcons
    exact Primrec₂.mk <| Primrec.list_cons.comp (Primrec.const [])
      (Primrec.list_flatMap Primrec.fst hmap)
  refine (Primrec.nat_rec (f := fun _ : List α => ([[]] : List (List α)))
    (Primrec.const [[]]) hstep).of_eq fun l r => ?_
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only
    rw [ih]
    rfl

/-! ### Length-bounded (restricted) PCP (§3.1, p. 449) -/

/-- A PCP instance `P` is `k`-bounded solvable when it has a nonempty match of length at most `k`
[HarjuKarhumaki1997, §3.1, p. 449]. -/
@[expose] def BoundedSolvable (P : List (Domino α)) (k : ℕ) : Prop :=
  ∃ ds : List (Domino α), ds ≠ [] ∧ ds.length ≤ k ∧ (∀ d ∈ ds, d ∈ P) ∧ tops ds = bottoms ds

theorem solvable_iff_exists_boundedSolvable (P : List (Domino α)) :
    Solvable P ↔ ∃ k : ℕ, BoundedSolvable P k := by
  constructor
  · rintro ⟨ds, hne, hmem, heq⟩
    exact ⟨ds.length, ds, hne, le_rfl, hmem, heq⟩
  · rintro ⟨_, ds, hne, -, hmem, heq⟩
    exact ⟨ds, hne, hmem, heq⟩

theorem boundedSolvable_iff_listsUpTo (P : List (Domino α)) (k : ℕ) :
    BoundedSolvable P k ↔ ∃ ds ∈ listsUpTo P k, ds ≠ [] ∧ tops ds = bottoms ds := by
  constructor
  · rintro ⟨ds, hne, hlen, hmem, heq⟩
    exact ⟨ds, mem_listsUpTo.mpr ⟨hlen, hmem⟩, hne, heq⟩
  · rintro ⟨ds, hmem, hne, heq⟩
    obtain ⟨hlen, hP⟩ := mem_listsUpTo.mp hmem
    exact ⟨ds, hne, hlen, hP, heq⟩

/-- Length-bounded PCP is decidable by bounded search over `listsUpTo P k`. -/
instance decidableBoundedSolvable [DecidableEq α] (P : List (Domino α)) (k : ℕ) :
    Decidable (BoundedSolvable P k) :=
  decidable_of_iff' _ (boundedSolvable_iff_listsUpTo P k)

/-- **Restricted (length-bounded) PCP is decidable**: the relation `BoundedSolvable P k` is a
computable predicate [HarjuKarhumaki1997, §3.1, p. 449]. -/
theorem computablePred_boundedSolvable [Primcodable α] :
    ComputablePred (fun p : List (Domino α) × ℕ => BoundedSolvable p.1 p.2) := by
  have hcheck :
      ComputablePred (Function.uncurry fun (_ : List (Domino α) × ℕ) (ds : List (Domino α)) =>
        ds ≠ [] ∧ tops ds = bottoms ds) :=
    Cslib.ForMathlib.ComputablePred.and
      (ComputablePred.eq Computable.snd (Computable.const ([] : List (Domino α)))).not
      (ComputablePred.eq (primrec_tops.to_comp.comp Computable.snd)
        (primrec_bottoms.to_comp.comp Computable.snd))
  exact (ComputablePred.exists_mem_list hcheck primrec₂_listsUpTo.to_comp).of_eq fun ⟨P, k⟩ =>
    (boundedSolvable_iff_listsUpTo P k).symm

/-! ### Unary-target PCP (§3.1, p. 448) -/

private theorem length_tops_replicate (n : ℕ) (d : Domino α) :
    (tops (List.replicate n d)).length = n * d.top.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, tops_cons, List.length_append, ih, Nat.succ_mul]
    omega

private theorem length_bottoms_replicate (n : ℕ) (d : Domino α) :
    (bottoms (List.replicate n d)).length = n * d.bottom.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, bottoms_cons, List.length_append, ih, Nat.succ_mul]
    omega

private theorem length_tops_lt_of_forall_lt {P : List (Domino α)}
    (hP : ∀ d ∈ P, d.top.length < d.bottom.length) :
    ∀ {ds : List (Domino α)}, ds ≠ [] → (∀ d ∈ ds, d ∈ P) →
      (tops ds).length < (bottoms ds).length
  | [], hne, _ => absurd rfl hne
  | [d], _, hmem => by
    simpa [tops_cons, bottoms_cons] using hP d (hmem d List.mem_cons_self)
  | d :: e :: ds, _, hmem => by
    have hd := hP d (hmem d List.mem_cons_self)
    have ih := length_tops_lt_of_forall_lt hP (List.cons_ne_nil e ds)
      fun x hx => hmem x (List.mem_cons_of_mem d hx)
    simp only [tops_cons, bottoms_cons, List.length_append] at ih ⊢
    omega

/-- A unary-target PCP instance is solvable iff it has a domino with `|top| ≤ |bottom|` and a
domino with `|bottom| ≤ |top|` [HarjuKarhumaki1997, §3.1, p. 448]. -/
theorem solvable_unit_iff (P : List (Domino Unit)) :
    Solvable P ↔
      (∃ d ∈ P, d.top.length ≤ d.bottom.length) ∧ (∃ d ∈ P, d.bottom.length ≤ d.top.length) := by
  constructor
  · intro hsol
    constructor
    · by_contra hno
      push Not at hno
      exact not_solvable_of_length_lt hno hsol
    · by_contra hno
      push Not at hno
      obtain ⟨ds, hne, hmem, heq⟩ := hsol
      have hlt := length_tops_lt_of_forall_lt hno hne hmem
      rw [heq] at hlt
      exact lt_irrefl _ hlt
  · rintro ⟨⟨d₁, hd₁, hle₁⟩, ⟨d₂, hd₂, hle₂⟩⟩
    by_cases heq₁ : d₁.top.length = d₁.bottom.length
    · exact ⟨[d₁], List.cons_ne_nil _ _, by simpa using hd₁,
        List.ext_getElem (by simpa using heq₁) fun _ _ _ => rfl⟩
    · by_cases heq₂ : d₂.bottom.length = d₂.top.length
      · exact ⟨[d₂], List.cons_ne_nil _ _, by simpa using hd₂,
          List.ext_getElem (by simpa using heq₂.symm) fun _ _ _ => rfl⟩
      · set a := d₁.bottom.length - d₁.top.length
        set b := d₂.top.length - d₂.bottom.length
        have ha : 0 < a := by omega
        have hb : 0 < b := by omega
        refine ⟨List.replicate b d₁ ++ List.replicate a d₂, ?_, ?_, ?_⟩
        · intro hnil
          have := congrArg List.length hnil
          simp only [List.length_append, List.length_replicate, List.length_nil] at this
          omega
        · intro d hd
          rcases List.mem_append.mp hd with h | h
          · rw [List.eq_of_mem_replicate h]; exact hd₁
          · rw [List.eq_of_mem_replicate h]; exact hd₂
        · refine List.ext_getElem ?_ fun _ _ _ => rfl
          simp only [tops_append, bottoms_append, List.length_append, length_tops_replicate,
            length_bottoms_replicate]
          have h1 : d₁.top.length + a = d₁.bottom.length := by omega
          have h2 : d₂.bottom.length + b = d₂.top.length := by omega
          have hmul : b * d₁.top.length + a * (d₂.bottom.length + b) =
              b * (d₁.top.length + a) + a * d₂.bottom.length := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm a b]
            omega
          rwa [h1, h2] at hmul

/-- Unary-target PCP is decidable. -/
instance decidableSolvableUnit (P : List (Domino Unit)) : Decidable (Solvable P) :=
  decidable_of_iff' _ (solvable_unit_iff P)

/-- **Unary-target PCP is decidable** (`ComputablePred`), in contrast with binary PCP
(`not_computablePred_solvable_bool`) [HarjuKarhumaki1997, §3.1, p. 448]. -/
theorem computablePred_solvable_unit :
    ComputablePred (Solvable : List (Domino Unit) → Prop) := by
  have hdir : ∀ (f g : Domino Unit → List Unit), Primrec f → Primrec g →
      ComputablePred fun P : List (Domino Unit) => ∃ d ∈ P, (f d).length ≤ (g d).length :=
    fun f g hf hg => ComputablePred.exists_mem_list
      (p := fun (_ : List (Domino Unit)) (d : Domino Unit) => (f d).length ≤ (g d).length)
      (ComputablePred.nat_le
        (Computable.list_length.comp (hf.to_comp.comp Computable.snd))
        (Computable.list_length.comp (hg.to_comp.comp Computable.snd)))
      Computable.id
  exact (Cslib.ForMathlib.ComputablePred.and
    (hdir Domino.top Domino.bottom Domino.primrec_top Domino.primrec_bottom)
    (hdir Domino.bottom Domino.top Domino.primrec_bottom Domino.primrec_top)).of_eq
    fun P => (solvable_unit_iff P).symm

/-! ### Periodic-morphism PCP (Theorem 3.1, p. 448) -/

private theorem mem_kstar_singleton_iff (u w : List α) :
    w ∈ ({u} : Language α)∗ ↔ w = (List.replicate (w.length / u.length) u).flatten := by
  constructor
  · intro hw
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
    have hrep : L = List.replicate L.length u :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx => Set.mem_singleton_iff.mp (hL x hx)⟩
    rw [hrep]
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    cases hu : u.length with
    | zero =>
      have hu' : u = [] := List.eq_nil_of_length_eq_zero hu
      subst hu'
      simp
    | succ m =>
      rw [Nat.mul_div_cancel L.length (Nat.succ_pos m)]
  · intro hw
    rw [hw]
    exact Language.mem_kstar.mpr ⟨List.replicate (w.length / u.length) u, rfl, fun x hx =>
      Set.mem_singleton_iff.mpr (List.eq_of_mem_replicate hx)⟩

private theorem eq_of_mem_kstar_singleton_of_length_eq {u x y : List α}
    (hx : x ∈ ({u} : Language α)∗) (hy : y ∈ ({u} : Language α)∗) (hlen : x.length = y.length) :
    x = y := by
  rw [mem_kstar_singleton_iff] at hx hy
  rw [hx, hy, hlen]

private theorem tops_mem_kstar_singleton {u : List α} {P : List (Domino α)}
    (hP : ∀ d ∈ P, d.top ∈ ({u} : Language α)∗) :
    ∀ {ds : List (Domino α)}, (∀ d ∈ ds, d ∈ P) → tops ds ∈ ({u} : Language α)∗
  | [], _ => Language.nil_mem_kstar _
  | d :: ds, hmem => by
    rw [tops_cons]
    exact (kstar_mul_kstar ({u} : Language α)).le
      (Language.append_mem_mul (hP d (hmem d List.mem_cons_self))
        (tops_mem_kstar_singleton hP fun e he => hmem e (List.mem_cons_of_mem d he)))

private theorem isPeriodic_topHom_iff_forall_mem (P : List (Domino α)) :
    IsPeriodic (topHom P) ↔ ∃ u : List α, ∀ d ∈ P, d.top ∈ ({u} : Language α)∗ := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, fun d hd => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
    simpa [topHom, lift_apply_singleton] using hu i
  · rintro ⟨u, hu⟩
    refine ⟨u, fun i => ?_⟩
    rw [topHom, lift_apply_singleton]
    exact hu (P.get i) (List.get_mem P i)

private theorem isPeriodic_topHom_iff_take (P : List (Domino α)) :
    IsPeriodic (topHom P) ↔
      ∃ m < (tops P).length + 1, ∀ d ∈ P, d.top ∈ ({(tops P).take m} : Language α)∗ := by
  rw [isPeriodic_topHom_iff_forall_mem]
  constructor
  · rintro ⟨u, hu⟩
    by_cases hnil : tops P = []
    · refine ⟨0, Nat.succ_pos _, fun d hd => ?_⟩
      have hd_nil : d.top = [] := by
        have hsub : ∀ x ∈ d.top, x ∈ tops P := fun x hx =>
          List.mem_flatMap.mpr ⟨d, hd, hx⟩
        cases ht : d.top with
        | nil => rfl
        | cons a _ =>
          have := hsub a (by simp [ht])
          simp [hnil] at this
      rw [List.take_zero, hd_nil]
      exact Language.mem_kstar.mpr ⟨[], rfl, by simp⟩
    · have htops : tops P ∈ ({u} : Language α)∗ := tops_mem_kstar_singleton hu fun d hd => hd
      obtain ⟨L, hLflat, hLmem⟩ := Language.mem_kstar.mp htops
      cases L with
      | nil =>
        simp only [List.flatten_nil] at hLflat
        exact absurd hLflat hnil
      | cons w rest =>
        have hw : w = u := Set.mem_singleton_iff.mp (hLmem w List.mem_cons_self)
        subst w
        have hpref : u <+: tops P := ⟨rest.flatten, by simpa using hLflat.symm⟩
        have hlen : u.length ≤ (tops P).length := hpref.length_le
        refine ⟨u.length, Nat.lt_succ_of_le hlen, ?_⟩
        have htake : (tops P).take u.length = u := (List.prefix_iff_eq_take.mp hpref).symm
        rw [htake]
        exact hu
  · rintro ⟨m, -, hm⟩
    exact ⟨(tops P).take m, hm⟩

/-- Cyclic single-character scanner for membership in `({u} : Language α)∗`: tracks the current
position modulo `u.length`, returning `none` on mismatch. -/
private def scanChar [DecidableEq α] (u : List α) (s : Option ℕ) (a : α) : Option ℕ :=
  match s with
  | none => none
  | some r =>
    if u[r]? = some a then some ((r + 1) % u.length) else none

/-- Cyclic word scanner for `({u} : Language α)∗`. -/
private def scanWord [DecidableEq α] (u : List α) (s : Option ℕ) (w : List α) : Option ℕ :=
  w.foldl (scanChar u) s

/-- Cyclic scanner applied to the bottom concatenation of a domino sequence. -/
private def scanDominoes [DecidableEq α] (u : List α) (s : Option ℕ) (ds : List (Domino α)) :
    Option ℕ :=
  scanWord u s (bottoms ds)

private theorem scanWord_nil [DecidableEq α] (u : List α) (s : Option ℕ) :
    scanWord u s [] = s := rfl

private theorem scanWord_cons [DecidableEq α] (u : List α) (s : Option ℕ) (a : α) (w : List α) :
    scanWord u s (a :: w) = scanWord u (scanChar u s a) w := rfl

private theorem scanWord_append [DecidableEq α] (u : List α) (s : Option ℕ) (v w : List α) :
    scanWord u s (v ++ w) = scanWord u (scanWord u s v) w :=
  List.foldl_append

private theorem scanWord_none [DecidableEq α] (u : List α) (w : List α) :
    scanWord u none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem scanDominoes_append [DecidableEq α] (u : List α) (s : Option ℕ)
    (ds₁ ds₂ : List (Domino α)) :
    scanDominoes u s (ds₁ ++ ds₂) = scanDominoes u (scanDominoes u s ds₁) ds₂ := by
  simp only [scanDominoes, bottoms_append, scanWord_append]

private theorem scanDominoes_none [DecidableEq α] (u : List α) (ds : List (Domino α)) :
    scanDominoes u none ds = none := scanWord_none u (bottoms ds)

private theorem scanWord_lt [DecidableEq α] {u : List α} (hu : 0 < u.length) :
    ∀ {r : ℕ} {w : List α} {r' : ℕ}, r < u.length → scanWord u (some r) w = some r' →
      r' < u.length
  | r, [], r', hr, h => by
    simp only [scanWord_nil, Option.some.injEq] at h
    exact h ▸ hr
  | r, a :: w, r', hr, h => by
    rw [scanWord_cons, scanChar] at h
    by_cases hmatch : u[r]? = some a
    · simp only [hmatch, ↓reduceIte] at h
      exact scanWord_lt hu (Nat.mod_lt _ hu) h
    · simp only [hmatch, ↓reduceIte, scanWord_none, reduceCtorEq] at h

private theorem scanWord_eq_some_iff [DecidableEq α] {u : List α} (hu : 0 < u.length) :
    ∀ (w : List α) (r : ℕ), r < u.length → ∀ r' : ℕ,
      scanWord u (some r) w = some r' ↔
        r' = (r + w.length) % u.length ∧
          ∀ i (hi : i < w.length), w[i] = u[(r + i) % u.length]'(Nat.mod_lt _ hu)
  | [], r, hr, r' => by
    simp [scanWord_nil, Nat.mod_eq_of_lt hr, eq_comm]
  | a :: w, r, hr, r' => by
    rw [scanWord_cons, scanChar]
    by_cases hmatch : u[r]? = some a
    · simp only [hmatch, ↓reduceIte]
      have ha : a = u[r]'hr := by
        rw [List.getElem?_eq_getElem hr, Option.some.injEq] at hmatch
        exact hmatch.symm
      rw [scanWord_eq_some_iff hu w ((r + 1) % u.length) (Nat.mod_lt _ hu) r']
      constructor
      · rintro ⟨hr', hidx⟩
        refine ⟨?_, ?_⟩
        · rw [hr', List.length_cons, Nat.mod_add_mod]
          congr 1; omega
        · intro i hi
          cases i with
          | zero =>
            simpa [Nat.mod_eq_of_lt hr] using ha
          | succ j =>
            have hj : j < w.length := by simp at hi; omega
            have hstep := hidx j hj
            have hmod : ((r + 1) % u.length + j) % u.length = (r + (j + 1)) % u.length := by
              rw [Nat.mod_add_mod]; congr 1; omega
            simpa [hmod] using hstep
      · rintro ⟨hr', hidx⟩
        refine ⟨?_, ?_⟩
        · rw [hr', List.length_cons, Nat.mod_add_mod]
          congr 1; omega
        · intro j hj
          have hstep := hidx (j + 1) (by simp; omega)
          have hmod : ((r + 1) % u.length + j) % u.length = (r + (j + 1)) % u.length := by
            rw [Nat.mod_add_mod]; congr 1; omega
          simpa [hmod] using hstep
    · simp only [hmatch, ↓reduceIte, scanWord_none, reduceCtorEq, false_iff]
      rintro ⟨-, hidx⟩
      have h0 := hidx 0 (Nat.succ_pos _)
      simp only [List.getElem_cons_zero, Nat.add_zero, Nat.mod_eq_of_lt hr] at h0
      exact hmatch (by rw [List.getElem?_eq_getElem hr, h0])

private theorem scanWord_zero_iff_mem_kstar [DecidableEq α] {u : List α} (hu : 0 < u.length)
    (w : List α) :
    scanWord u (some 0) w = some 0 ↔ w ∈ ({u} : Language α)∗ := by
  have hself : scanWord u (some 0) u = some 0 :=
    (scanWord_eq_some_iff hu u 0 hu 0).mpr
      ⟨by simp, fun i hi => by simp [Nat.mod_eq_of_lt hi]⟩
  constructor
  · induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | ind m ih =>
      intro hw
      by_cases hnil : w = []
      · exact hnil ▸ Language.nil_mem_kstar _
      · obtain ⟨hmod, hidx⟩ := (scanWord_eq_some_iff hu w 0 hu 0).mp hw
        have hu_le : u.length ≤ w.length :=
          Nat.le_of_dvd (List.length_pos_iff.mpr hnil)
            (Nat.dvd_of_mod_eq_zero (by simpa using hmod.symm))
        have htake : w.take u.length = u :=
          List.ext_getElem (by simp [min_eq_left hu_le]) fun i hi₁ hi₂ => by
            simpa [Nat.mod_eq_of_lt hi₂] using hidx i (lt_of_lt_of_le hi₂ hu_le)
        have hdrop : scanWord u (some 0) (w.drop u.length) = some 0 := by
          rw [← List.take_append_drop u.length w, htake, scanWord_append, hself] at hw
          exact hw
        rw [← List.take_append_drop u.length w, htake]
        exact (kstar_mul_kstar ({u} : Language α)).le
          (Language.append_mem_mul (le_kstar (a := ({u} : Language α)) (Set.mem_singleton u))
            (ih (w.drop u.length).length (by simp; omega) (w.drop u.length) rfl hdrop))
  · intro hw
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
    clear hw
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.flatten_cons, scanWord_append, Set.mem_singleton_iff.mp (hL x List.mem_cons_self),
        hself]
      exact ih fun y hy => hL y (List.mem_cons_of_mem x hy)

private theorem scanDominoes_replicate [DecidableEq α] (u : List α) (r : ℕ) (c : List (Domino α))
    (hc : scanDominoes u (some r) c = some r) :
    ∀ k : ℕ, scanDominoes u (some r) (List.replicate k c).flatten = some r
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons, scanDominoes_append, hc,
      scanDominoes_replicate u r c hc k]

private theorem exists_repeat_prefix_state [DecidableEq α] {u : List α} (hu : 0 < u.length)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < u.length) {w : List (Domino α)}
    (hwalk : scanDominoes u (some r₁) w = some r₂) :
    ∃ i j r : ℕ, r < u.length ∧ i < j ∧ j ≤ u.length ∧
      scanDominoes u (some r₁) (w.take i) = some r ∧
      scanDominoes u (some r₁) (w.take j) = some r := by
  have hpref : ∀ i ≤ u.length, ∃ s < u.length,
      scanDominoes u (some r₁) (w.take i) = some s := by
    intro i _
    have hsplit : scanDominoes u (some r₁) (w.take i ++ w.drop i) = some r₂ := by
      rwa [List.take_append_drop]
    rw [scanDominoes_append] at hsplit
    rcases hst : scanDominoes u (some r₁) (w.take i) with _ | s
    · rw [hst, scanDominoes_none] at hsplit
      cases hsplit
    · exact ⟨s, scanWord_lt hu hr₁ hst, rfl⟩
  let st : Fin (u.length + 1) → Fin u.length := fun i =>
    ⟨Classical.choose (hpref i.val (Nat.le_of_lt_succ i.isLt)),
      (Classical.choose_spec (hpref i.val (Nat.le_of_lt_succ i.isLt))).1⟩
  have hst_eq : ∀ i : Fin (u.length + 1),
      scanDominoes u (some r₁) (w.take i.val) = some (st i).val := fun i =>
    (Classical.choose_spec (hpref i.val (Nat.le_of_lt_succ i.isLt))).2
  have hcard : Fintype.card (Fin u.length) < Fintype.card (Fin (u.length + 1)) := by
    simp
  obtain ⟨i₀, j₀, hne, hstij⟩ := Fintype.exists_ne_map_eq_of_card_lt st hcard
  rcases Nat.lt_or_gt.mp (fun h => hne (Fin.ext h)) with h | h
  · exact ⟨i₀.val, j₀.val, (st i₀).val, (st i₀).isLt, h, Nat.le_of_lt_succ j₀.isLt,
      hst_eq i₀, by rw [hst_eq j₀, ← hstij]⟩
  · exact ⟨j₀.val, i₀.val, (st j₀).val, (st j₀).isLt, h, Nat.le_of_lt_succ i₀.isLt,
      hst_eq j₀, by rw [hst_eq i₀, hstij]⟩

private theorem exists_short_walk [DecidableEq α] {u : List α} (hu : 0 < u.length)
    {P : List (Domino α)} {r₁ r₂ : ℕ} (hr₁ : r₁ < u.length) :
    ∀ {w : List (Domino α)}, (∀ d ∈ w, d ∈ P) → scanDominoes u (some r₁) w = some r₂ →
      ∃ q ∈ listsUpTo P u.length, scanDominoes u (some r₁) q = some r₂ := by
  intro w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    intro hmem hwalk
    by_cases hle : w.length ≤ u.length
    · exact ⟨w, mem_listsUpTo.mpr ⟨hle, hmem⟩, hwalk⟩
    · obtain ⟨i, j, _, -, hij, hj_le, hpre_i, hpre_j⟩ := exists_repeat_prefix_state hu hr₁ hwalk
      let w' := w.take i ++ w.drop j
      have hw'_mem : ∀ d ∈ w', d ∈ P := fun d hd => (List.mem_append.mp hd).elim
        (fun h => hmem d (List.mem_of_mem_take h)) (fun h => hmem d (List.mem_of_mem_drop h))
      have hw'_walk : scanDominoes u (some r₁) w' = some r₂ := by
        rwa [scanDominoes_append, hpre_i, ← hpre_j, ← scanDominoes_append, List.take_append_drop]
      exact ih w'.length (by simp [w']; omega) rfl hw'_mem hw'_walk

private def sumWeight (w : Domino α → ℕ) (ds : List (Domino α)) : ℕ :=
  (ds.map w).sum

private theorem sumWeight_append (w : Domino α → ℕ) (ds₁ ds₂ : List (Domino α)) :
    sumWeight w (ds₁ ++ ds₂) = sumWeight w ds₁ + sumWeight w ds₂ := by
  simp [sumWeight]

private theorem sumWeight_flatten_replicate (w : Domino α → ℕ) (k : ℕ) (ds : List (Domino α)) :
    sumWeight w (List.replicate k ds).flatten = k * sumWeight w ds := by
  induction k with
  | zero => simp [sumWeight]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, sumWeight_append, ih, Nat.succ_mul]
    omega

private theorem sumWeight_top_length (ds : List (Domino α)) :
    sumWeight (fun d => d.top.length) ds = (tops ds).length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [sumWeight, List.map_cons, List.sum_cons, tops_cons, List.length_append] at ih ⊢
    omega

private theorem sumWeight_bottom_length (ds : List (Domino α)) :
    sumWeight (fun d => d.bottom.length) ds = (bottoms ds).length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [sumWeight, List.map_cons, List.sum_cons, bottoms_cons, List.length_append] at ih ⊢
    omega

/-- Bounded-walk characterization for one inequality direction on cyclic walks of `scanDominoes`:
a nonempty closed walk from `0` to `0` with `sumMinus ≤ sumPlus` exists iff either one exists of
length `≤ |u|` or some state `r < |u|` is reachable from `0`, reaches `0`, and admits a strictly
positive cycle of length `≤ |u|`. -/
private theorem exists_closed_walk_nonneg_iff [DecidableEq α] {u : List α} (hu : 0 < u.length)
    (P : List (Domino α)) (wPlus wMinus : Domino α → ℕ) :
    (∃ ds : List (Domino α), ds ≠ [] ∧ (∀ d ∈ ds, d ∈ P) ∧
        scanDominoes u (some 0) ds = some 0 ∧ sumWeight wMinus ds ≤ sumWeight wPlus ds) ↔
      (∃ ds ∈ listsUpTo P u.length, ds ≠ [] ∧
          scanDominoes u (some 0) ds = some 0 ∧ sumWeight wMinus ds ≤ sumWeight wPlus ds) ∨
      (∃ r < u.length,
        (∃ p ∈ listsUpTo P u.length, scanDominoes u (some 0) p = some r) ∧
        (∃ q ∈ listsUpTo P u.length, scanDominoes u (some r) q = some 0) ∧
        (∃ c ∈ listsUpTo P u.length, c ≠ [] ∧
          scanDominoes u (some r) c = some r ∧ sumWeight wMinus c < sumWeight wPlus c)) := by
  constructor
  · rintro ⟨ds, hne, hmem, hwalk, hwt⟩
    induction hlen : ds.length using Nat.strong_induction_on generalizing ds with
    | ind m ih =>
      by_cases hle : ds.length ≤ u.length
      · exact Or.inl ⟨ds, mem_listsUpTo.mpr ⟨hle, hmem⟩, hne, hwalk, hwt⟩
      · obtain ⟨i, j, r, hr, hij, hj_le, hpre_st, hpre_j⟩ :=
          exists_repeat_prefix_state hu hu hwalk
        let pre := ds.take i
        let mid := (ds.drop i).take (j - i)
        let suf := ds.drop j
        have hpre_mid : pre ++ mid = ds.take j := by
          simp only [pre, mid, ← List.take_add]; congr 1; omega
        have hds_eq : pre ++ mid ++ suf = ds := by rw [hpre_mid, List.take_append_drop]
        have hmid_ne : mid ≠ [] := List.ne_nil_of_length_pos (by simp [mid]; omega)
        have hpre_mem : ∀ d ∈ pre, d ∈ P := fun d hd => hmem d (List.mem_of_mem_take hd)
        have hsuf_mem : ∀ d ∈ suf, d ∈ P := fun d hd => hmem d (List.mem_of_mem_drop hd)
        have hmid_walk : scanDominoes u (some r) mid = some r := by
          rwa [← hpre_mid, scanDominoes_append, hpre_st] at hpre_j
        have hsuf_walk : scanDominoes u (some r) suf = some 0 := by
          rwa [← List.take_append_drop j ds, scanDominoes_append, hpre_j] at hwalk
        by_cases hpos : sumWeight wMinus mid < sumWeight wPlus mid
        · right
          obtain ⟨q, hq_mem, hq_walk⟩ := exists_short_walk hu hr hsuf_mem hsuf_walk
          refine ⟨r, hr,
            ⟨pre, mem_listsUpTo.mpr ⟨by simp [pre]; omega, hpre_mem⟩, hpre_st⟩,
            ⟨q, hq_mem, hq_walk⟩,
            ⟨mid, mem_listsUpTo.mpr ⟨by simp [mid]; omega, fun d hd =>
              hmem d (List.mem_of_mem_drop (List.mem_of_mem_take hd))⟩, hmid_ne, hmid_walk, hpos⟩⟩
        · have hshort_ne : pre ++ suf ≠ [] := fun hnil => by
            have := congrArg List.length (List.append_eq_nil_iff.mp hnil).2
            simp [suf] at this; omega
          have hshort_wt : sumWeight wMinus (pre ++ suf) ≤ sumWeight wPlus (pre ++ suf) := by
            rw [← hds_eq] at hwt
            simp only [sumWeight_append] at hwt ⊢; omega
          have hshort_len : (pre ++ suf).length < m := by
            have := congrArg List.length hds_eq
            simp only [List.length_append, mid, List.length_take, List.length_drop] at this ⊢; omega
          exact ih (pre ++ suf).length hshort_len (pre ++ suf) hshort_ne
            (fun d hd => (List.mem_append.mp hd).elim (hpre_mem d) (hsuf_mem d))
            (by rw [scanDominoes_append, hpre_st, hsuf_walk]) hshort_wt rfl
  · rintro (⟨ds, hds, hne, hwalk, hwt⟩ |
        ⟨r, -, ⟨p, hp, hp_walk⟩, ⟨q, hq, hq_walk⟩, ⟨c, hc, hc_ne, hc_walk, hc_pos⟩⟩)
    · exact ⟨ds, hne, (mem_listsUpTo.mp hds).2, hwalk, hwt⟩
    · set k := sumWeight wMinus p + sumWeight wMinus q
      let ds := p ++ (List.replicate (k + 1) c).flatten ++ q
      have hds_ne : ds ≠ [] := by simp [ds, List.replicate_succ, hc_ne]
      have hds_mem : ∀ d ∈ ds, d ∈ P := fun d hd => by
        simp only [ds, List.mem_append, List.mem_flatten, List.mem_replicate] at hd
        rcases hd with (hp' | ⟨_, ⟨-, rfl⟩, hc'⟩) | hq'
        · exact (mem_listsUpTo.mp hp).2 d hp'
        · exact (mem_listsUpTo.mp hc).2 d hc'
        · exact (mem_listsUpTo.mp hq).2 d hq'
      have hds_walk : scanDominoes u (some 0) ds = some 0 := by
        simp only [ds, scanDominoes_append, hp_walk,
          scanDominoes_replicate u r c hc_walk (k + 1), hq_walk]
      have hds_wt : sumWeight wMinus ds ≤ sumWeight wPlus ds := by
        simp only [ds, sumWeight_append, sumWeight_flatten_replicate]
        have hmul : (k + 1) * sumWeight wMinus c + (k + 1) ≤ (k + 1) * sumWeight wPlus c := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left (k + 1) (Nat.succ_le_of_lt hc_pos)
        omega
      exact ⟨ds, hds_ne, hds_mem, hds_walk, hds_wt⟩

/-- Bounded-check predicate for periodic-morphism PCP with nonempty period `u`: both a non-negative
and a non-positive cyclic walk in `({u} : Language α)∗` exist. -/
private abbrev PeriodicWalkCheck [DecidableEq α] (P : List (Domino α)) (u : List α) : Prop :=
  ((∃ ds ∈ listsUpTo P u.length, ds ≠ [] ∧
      scanDominoes u (some 0) ds = some 0 ∧ (bottoms ds).length ≤ (tops ds).length) ∨
    (∃ r < u.length,
      (∃ p ∈ listsUpTo P u.length, scanDominoes u (some 0) p = some r) ∧
      (∃ q ∈ listsUpTo P u.length, scanDominoes u (some r) q = some 0) ∧
      (∃ c ∈ listsUpTo P u.length, c ≠ [] ∧
        scanDominoes u (some r) c = some r ∧ (bottoms c).length < (tops c).length))) ∧
  ((∃ ds ∈ listsUpTo P u.length, ds ≠ [] ∧
      scanDominoes u (some 0) ds = some 0 ∧ (tops ds).length ≤ (bottoms ds).length) ∨
    (∃ r < u.length,
      (∃ p ∈ listsUpTo P u.length, scanDominoes u (some 0) p = some r) ∧
      (∃ q ∈ listsUpTo P u.length, scanDominoes u (some r) q = some 0) ∧
      (∃ c ∈ listsUpTo P u.length, c ≠ [] ∧
        scanDominoes u (some r) c = some r ∧ (tops c).length < (bottoms c).length)))

private theorem solvable_iff_periodicWalkCheck [DecidableEq α] {P : List (Domino α)} {u : List α}
    (hu : 0 < u.length) (hP : ∀ d ∈ P, d.top ∈ ({u} : Language α)∗) :
    Solvable P ↔ PeriodicWalkCheck P u := by
  have hsol_len : Solvable P ↔
      ∃ ds : List (Domino α), ds ≠ [] ∧ (∀ d ∈ ds, d ∈ P) ∧
        scanDominoes u (some 0) ds = some 0 ∧ (tops ds).length = (bottoms ds).length := by
    constructor
    · rintro ⟨ds, hne, hmem, heq⟩
      have hbot : bottoms ds ∈ ({u} : Language α)∗ := by
        rw [← heq]; exact tops_mem_kstar_singleton hP hmem
      exact ⟨ds, hne, hmem, (scanWord_zero_iff_mem_kstar hu (bottoms ds)).mpr hbot,
        congrArg List.length heq⟩
    · rintro ⟨ds, hne, hmem, hwalk, hlen⟩
      have htop : tops ds ∈ ({u} : Language α)∗ := tops_mem_kstar_singleton hP hmem
      have hbot : bottoms ds ∈ ({u} : Language α)∗ :=
        (scanWord_zero_iff_mem_kstar hu (bottoms ds)).mp hwalk
      exact ⟨ds, hne, hmem, eq_of_mem_kstar_singleton_of_length_eq htop hbot hlen⟩
  have hsplit : (∃ ds : List (Domino α), ds ≠ [] ∧ (∀ d ∈ ds, d ∈ P) ∧
        scanDominoes u (some 0) ds = some 0 ∧ (tops ds).length = (bottoms ds).length) ↔
      (∃ ds : List (Domino α), ds ≠ [] ∧ (∀ d ∈ ds, d ∈ P) ∧
        scanDominoes u (some 0) ds = some 0 ∧ (bottoms ds).length ≤ (tops ds).length) ∧
      (∃ ds : List (Domino α), ds ≠ [] ∧ (∀ d ∈ ds, d ∈ P) ∧
        scanDominoes u (some 0) ds = some 0 ∧ (tops ds).length ≤ (bottoms ds).length) := by
    constructor
    · rintro ⟨ds, hne, hmem, hwalk, hlen⟩
      exact ⟨⟨ds, hne, hmem, hwalk, le_of_eq hlen.symm⟩,
        ⟨ds, hne, hmem, hwalk, le_of_eq hlen⟩⟩
    · rintro ⟨⟨ds₁, hne₁, hmem₁, hwalk₁, hle₁⟩, ⟨ds₂, hne₂, hmem₂, hwalk₂, hle₂⟩⟩
      by_cases heq₁ : (tops ds₁).length = (bottoms ds₁).length
      · exact ⟨ds₁, hne₁, hmem₁, hwalk₁, heq₁⟩
      · by_cases heq₂ : (tops ds₂).length = (bottoms ds₂).length
        · exact ⟨ds₂, hne₂, hmem₂, hwalk₂, heq₂⟩
        · set a := (tops ds₁).length - (bottoms ds₁).length
          set b := (bottoms ds₂).length - (tops ds₂).length
          have ha : 0 < a := by omega
          have hb : 0 < b := by omega
          let ds := (List.replicate b ds₁).flatten ++ (List.replicate a ds₂).flatten
          refine ⟨ds, ?_, ?_, ?_, ?_⟩
          · intro hnil
            have h1 : (List.replicate b ds₁).flatten = [] := (List.append_eq_nil_iff.mp hnil).1
            obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' hb
            rw [hb', List.replicate_succ, List.flatten_cons, List.append_eq_nil_iff] at h1
            exact hne₁ h1.1
          · intro d hd
            rcases List.mem_append.mp hd with h | h
            · obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp h
              rw [List.eq_of_mem_replicate hl] at hdl
              exact hmem₁ d hdl
            · obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp h
              rw [List.eq_of_mem_replicate hl] at hdl
              exact hmem₂ d hdl
          · simp only [ds, scanDominoes_append, scanDominoes_replicate u 0 ds₁ hwalk₁ b,
              scanDominoes_replicate u 0 ds₂ hwalk₂ a]
          · rw [← sumWeight_top_length, ← sumWeight_bottom_length]
            simp only [ds, sumWeight_append, sumWeight_flatten_replicate,
              sumWeight_top_length, sumWeight_bottom_length]
            have h1 : (bottoms ds₁).length + a = (tops ds₁).length := by omega
            have h2 : (tops ds₂).length + b = (bottoms ds₂).length := by omega
            have hmul : b * ((bottoms ds₁).length + a) + a * (tops ds₂).length =
                b * (bottoms ds₁).length + a * ((tops ds₂).length + b) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm a b]
              omega
            rwa [h1, h2] at hmul
  rw [hsol_len, hsplit]
  have hleft := exists_closed_walk_nonneg_iff hu P
    (fun d => d.top.length) (fun d => d.bottom.length)
  have hright := exists_closed_walk_nonneg_iff hu P
    (fun d => d.bottom.length) (fun d => d.top.length)
  simp only [sumWeight_top_length, sumWeight_bottom_length] at hleft hright
  rw [hleft, hright]

private theorem solvable_iff_periodic_of_mem [DecidableEq α] {P : List (Domino α)} {u : List α}
    (hP : ∀ d ∈ P, d.top ∈ ({u} : Language α)∗) :
    Solvable P ↔
      (u = [] ∧ ∃ d ∈ P, d.bottom = []) ∨ (u ≠ [] ∧ PeriodicWalkCheck P u) := by
  cases u with
  | nil =>
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    have htop_nil : ∀ d ∈ P, d.top = [] := fun d hd => by
      have h := (mem_kstar_singleton_iff [] d.top).mp (hP d hd)
      simpa using h
    constructor
    · rintro ⟨ds, hne, hmem, heq⟩
      obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hd : d ∈ P := hmem d List.mem_cons_self
      have htops : tops (d :: ds') = [] := by
        have h := tops_mem_kstar_singleton hP hmem
        simpa using (mem_kstar_singleton_iff [] _).mp h
      rw [htops, bottoms_cons] at heq
      exact ⟨d, hd, (List.append_eq_nil_iff.mp heq.symm).1⟩
    · rintro ⟨d, hd, hbot⟩
      exact ⟨[d], List.cons_ne_nil _ _, by simpa using hd, by
        simp [tops_cons, bottoms_cons, htop_nil d hd, hbot]⟩
  | cons a u' =>
    have hne : a :: u' ≠ [] := List.cons_ne_nil a u'
    simp only [false_and, false_or, hne, ne_eq, not_false_eq_true, true_and]
    exact solvable_iff_periodicWalkCheck (Nat.succ_pos _) hP

private abbrev PeriodicSolvableCheck [DecidableEq α] (P : List (Domino α)) : Prop :=
  ∃ m < (tops P).length + 1,
    (∀ d ∈ P, d.top = (List.replicate (d.top.length / ((tops P).take m).length)
      ((tops P).take m)).flatten) ∧
    (((tops P).take m = [] ∧ ∃ d ∈ P, d.bottom = []) ∨
      ((tops P).take m ≠ [] ∧ PeriodicWalkCheck P ((tops P).take m)))

private theorem periodic_and_solvable_iff_check [DecidableEq α] (P : List (Domino α)) :
    (IsPeriodic (topHom P) ∧ Solvable P) ↔ PeriodicSolvableCheck P := by
  constructor
  · rintro ⟨hper, hsol⟩
    obtain ⟨m, hm, hP⟩ := (isPeriodic_topHom_iff_take P).mp hper
    refine ⟨m, hm, fun d hd => (mem_kstar_singleton_iff _ _).mp (hP d hd),
      (solvable_iff_periodic_of_mem hP).mp hsol⟩
  · rintro ⟨m, hm, hPeq, hchk⟩
    have hP : ∀ d ∈ P, d.top ∈ ({(tops P).take m} : Language α)∗ := fun d hd =>
      (mem_kstar_singleton_iff _ _).mpr (hPeq d hd)
    exact ⟨(isPeriodic_topHom_iff_take P).mpr ⟨m, hm, hP⟩,
      (solvable_iff_periodic_of_mem hP).mpr hchk⟩

private theorem isPeriodic_topHom_dominoesOfHoms {n : ℕ} (h g : Language.Hom (Fin n) α)
    (hper : IsPeriodic h) : IsPeriodic (topHom (dominoesOfHoms h g)) := by
  rw [isPeriodic_topHom_iff_forall_mem]
  obtain ⟨u, hu⟩ := hper
  refine ⟨u, fun d hd => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
  exact hu i

/-- **Decidability of PCP for periodic instances (computable `Decidable` instance)**
[HarjuKarhumaki1997, Theorem 3.1, p. 448]. -/
def decidableSolvableOfIsPeriodic [DecidableEq α] (P : List (Domino α))
    (hper : IsPeriodic (topHom P)) : Decidable (Solvable P) :=
  decidable_of_iff' _
    ⟨fun h => (periodic_and_solvable_iff_check P).mp ⟨hper, h⟩,
     fun h => ((periodic_and_solvable_iff_check P).mpr h).2⟩

/-- **Decidability of equality-set nonemptiness for periodic morphisms**
[HarjuKarhumaki1997, Theorem 3.1, p. 448]. -/
def decidableEqualitySetNonemptyOfIsPeriodic [DecidableEq α] {n : ℕ}
    (h g : Language.Hom (Fin n) α) (hper : IsPeriodic h) :
    Decidable (Cslib.Language.equalitySet h g).Nonempty :=
  @decidable_of_iff _ _ (solvable_dominoesOfHoms_iff h g)
    (decidableSolvableOfIsPeriodic (dominoesOfHoms h g) (isPeriodic_topHom_dominoesOfHoms h g hper))

private theorem primrec_scanChar [Primcodable α] [DecidableEq α] :
    Primrec fun q : (List α × Option ℕ) × α => scanChar q.1.1 q.1.2 q.2 := by
  have hsome : Primrec₂ fun (q : (List α × Option ℕ) × α) (r : ℕ) =>
      if q.1.1[r]? = some q.2 then some ((r + 1) % q.1.1.length) else none := by
    have hcond : PrimrecPred fun x : ((List α × Option ℕ) × α) × ℕ =>
        x.1.1.1[x.2]? = some x.1.2 :=
      Primrec.eq.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst))
    have hthen : Primrec fun x : ((List α × Option ℕ) × α) × ℕ =>
        some ((x.2 + 1) % x.1.1.1.length) :=
      Primrec.option_some.comp
        (Primrec.nat_mod.comp (Primrec.succ.comp Primrec.snd)
          (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
    exact Primrec₂.mk <| Primrec.ite hcond hthen (Primrec.const none)
  exact (Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const none) hsome).of_eq
    fun ⟨⟨u, s⟩, a⟩ => by cases s <;> rfl

private theorem primrec_scanWord [Primcodable α] [DecidableEq α] :
    Primrec fun q : (List α × Option ℕ) × List α => scanWord q.1.1 q.1.2 q.2 := by
  have hstep : Primrec₂ fun (q : (List α × Option ℕ) × List α) (p : Option ℕ × α) =>
      scanChar q.1.1 p.1 p.2 :=
    Primrec₂.mk <| primrec_scanChar.comp
      ((Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl Primrec.snd (Primrec.snd.comp Primrec.fst) hstep).of_eq fun _ => rfl

private theorem primrec_scanDominoes [Primcodable α] [DecidableEq α] :
    Primrec fun q : (List α × Option ℕ) × List (Domino α) => scanDominoes q.1.1 q.1.2 q.2 :=
  primrec_scanWord.comp (Primrec.pair Primrec.fst (primrec_bottoms.comp Primrec.snd))

private theorem primrec_flatten_replicate [Primcodable α] :
    Primrec₂ fun (k : ℕ) (u : List α) => (List.replicate k u).flatten :=
  Primrec₂.mk <| (Primrec.list_flatMap
    (Cslib.ForMathlib.Primrec.list_replicate.comp Primrec.fst Primrec.snd)
    Primrec.snd.to₂).of_eq fun _ => by rw [List.flatten_eq_flatMap]; rfl

private theorem computable_listsUpTo_len [Primcodable α] :
    Computable fun q : List (Domino α) × List α => listsUpTo q.1 q.2.length :=
  primrec₂_listsUpTo.to_comp.comp Computable.fst
    (Computable.list_length.comp Computable.snd)

private theorem computablePred_periodicHalf_direct [Primcodable α] [DecidableEq α]
    {fPlus fMinus : List (Domino α) → ℕ}
    (hfPlus : Computable fPlus) (hfMinus : Computable fMinus) :
    ComputablePred fun q : List (Domino α) × List α =>
      ∃ ds ∈ listsUpTo q.1 q.2.length, ds ≠ [] ∧
        scanDominoes q.2 (some 0) ds = some 0 ∧ fMinus ds ≤ fPlus ds := by
  have hscan0 : Computable fun x : (List (Domino α) × List α) × List (Domino α) =>
      scanDominoes x.1.2 (some 0) x.2 :=
    (primrec_scanDominoes.comp
      (Primrec.pair
        (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.const (some (0 : ℕ))))
        Primrec.snd)).to_comp
  have hne : ComputablePred fun x : (List (Domino α) × List α) × List (Domino α) => x.2 ≠ [] :=
    (ComputablePred.eq Computable.snd (Computable.const ([] : List (Domino α)))).not
  have hbody : ComputablePred
      (Function.uncurry fun (q : List (Domino α) × List α) (ds : List (Domino α)) =>
        ds ≠ [] ∧ scanDominoes q.2 (some 0) ds = some 0 ∧ fMinus ds ≤ fPlus ds) :=
    (Cslib.ForMathlib.ComputablePred.and hne
      (Cslib.ForMathlib.ComputablePred.and
        (ComputablePred.eq hscan0 (Computable.const (some (0 : ℕ))))
        (ComputablePred.nat_le (hfMinus.comp Computable.snd) (hfPlus.comp Computable.snd)))).of_eq
      fun ⟨_, _⟩ => Iff.rfl
  exact ComputablePred.exists_mem_list hbody computable_listsUpTo_len

private theorem computablePred_periodicHalf_reach0 [Primcodable α] [DecidableEq α] :
    ComputablePred fun qr : (List (Domino α) × List α) × ℕ =>
      ∃ p ∈ listsUpTo qr.1.1 qr.1.2.length, scanDominoes qr.1.2 (some 0) p = some qr.2 := by
  have hscan : Computable fun x : ((List (Domino α) × List α) × ℕ) × List (Domino α) =>
      scanDominoes x.1.1.2 (some 0) x.2 :=
    (primrec_scanDominoes.comp
      (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.const (some (0 : ℕ))))
        Primrec.snd)).to_comp
  have hbody : ComputablePred
      (Function.uncurry fun (qr : (List (Domino α) × List α) × ℕ) (p : List (Domino α)) =>
        scanDominoes qr.1.2 (some 0) p = some qr.2) :=
    (ComputablePred.eq hscan
      (Computable.option_some.comp (Computable.snd.comp Computable.fst))).of_eq
      fun ⟨_, _⟩ => Iff.rfl
  exact ComputablePred.exists_mem_list hbody (computable_listsUpTo_len.comp Computable.fst)

private theorem computablePred_periodicHalf_reachTo0 [Primcodable α] [DecidableEq α] :
    ComputablePred fun qr : (List (Domino α) × List α) × ℕ =>
      ∃ q' ∈ listsUpTo qr.1.1 qr.1.2.length, scanDominoes qr.1.2 (some qr.2) q' = some 0 := by
  have hscan : Computable fun x : ((List (Domino α) × List α) × ℕ) × List (Domino α) =>
      scanDominoes x.1.1.2 (some x.1.2) x.2 :=
    (primrec_scanDominoes.comp
      (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst)))
        Primrec.snd)).to_comp
  have hbody : ComputablePred
      (Function.uncurry fun (qr : (List (Domino α) × List α) × ℕ) (q' : List (Domino α)) =>
        scanDominoes qr.1.2 (some qr.2) q' = some 0) :=
    (ComputablePred.eq hscan (Computable.const (some (0 : ℕ)))).of_eq fun ⟨_, _⟩ => Iff.rfl
  exact ComputablePred.exists_mem_list hbody (computable_listsUpTo_len.comp Computable.fst)

private theorem computablePred_periodicHalf_posCycle [Primcodable α] [DecidableEq α]
    {fPlus fMinus : List (Domino α) → ℕ}
    (hfPlus : Computable fPlus) (hfMinus : Computable fMinus) :
    ComputablePred fun qr : (List (Domino α) × List α) × ℕ =>
      ∃ c ∈ listsUpTo qr.1.1 qr.1.2.length, c ≠ [] ∧
        scanDominoes qr.1.2 (some qr.2) c = some qr.2 ∧ fMinus c < fPlus c := by
  have hscan : Computable fun x : ((List (Domino α) × List α) × ℕ) × List (Domino α) =>
      scanDominoes x.1.1.2 (some x.1.2) x.2 :=
    (primrec_scanDominoes.comp
      (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst)))
        Primrec.snd)).to_comp
  have hne : ComputablePred fun x : ((List (Domino α) × List α) × ℕ) × List (Domino α) =>
      x.2 ≠ [] :=
    (ComputablePred.eq Computable.snd (Computable.const ([] : List (Domino α)))).not
  have hbody : ComputablePred
      (Function.uncurry fun (qr : (List (Domino α) × List α) × ℕ) (c : List (Domino α)) =>
        c ≠ [] ∧ scanDominoes qr.1.2 (some qr.2) c = some qr.2 ∧ fMinus c < fPlus c) :=
    (Cslib.ForMathlib.ComputablePred.and hne
      (Cslib.ForMathlib.ComputablePred.and
        (ComputablePred.eq hscan (Computable.option_some.comp (Computable.snd.comp Computable.fst)))
        (ComputablePred.nat_lt (hfMinus.comp Computable.snd) (hfPlus.comp Computable.snd)))).of_eq
      fun ⟨_, _⟩ => Iff.rfl
  exact ComputablePred.exists_mem_list hbody (computable_listsUpTo_len.comp Computable.fst)

private theorem computablePred_periodicHalf [Primcodable α] [DecidableEq α]
    {fPlus fMinus : List (Domino α) → ℕ}
    (hfPlus : Computable fPlus) (hfMinus : Computable fMinus) :
    ComputablePred fun q : List (Domino α) × List α =>
      (∃ ds ∈ listsUpTo q.1 q.2.length, ds ≠ [] ∧
        scanDominoes q.2 (some 0) ds = some 0 ∧ fMinus ds ≤ fPlus ds) ∨
      (∃ r < q.2.length,
        (∃ p ∈ listsUpTo q.1 q.2.length, scanDominoes q.2 (some 0) p = some r) ∧
        (∃ q' ∈ listsUpTo q.1 q.2.length, scanDominoes q.2 (some r) q' = some 0) ∧
        (∃ c ∈ listsUpTo q.1 q.2.length, c ≠ [] ∧
          scanDominoes q.2 (some r) c = some r ∧ fMinus c < fPlus c)) := by
  have hinner : ComputablePred
      (Function.uncurry fun (q : List (Domino α) × List α) (r : ℕ) =>
        (∃ p ∈ listsUpTo q.1 q.2.length, scanDominoes q.2 (some 0) p = some r) ∧
        (∃ q' ∈ listsUpTo q.1 q.2.length, scanDominoes q.2 (some r) q' = some 0) ∧
        (∃ c ∈ listsUpTo q.1 q.2.length, c ≠ [] ∧
          scanDominoes q.2 (some r) c = some r ∧ fMinus c < fPlus c)) :=
    (Cslib.ForMathlib.ComputablePred.and computablePred_periodicHalf_reach0
      (Cslib.ForMathlib.ComputablePred.and computablePred_periodicHalf_reachTo0
        (computablePred_periodicHalf_posCycle hfPlus hfMinus))).of_eq fun ⟨_, _⟩ => Iff.rfl
  exact (computablePred_periodicHalf_direct hfPlus hfMinus).or
    (Cslib.ForMathlib.ComputablePred.exists_lt hinner (Computable.list_length.comp Computable.snd))

private theorem computablePred_periodicWalkCheck [Primcodable α] [DecidableEq α] :
    ComputablePred fun q : List (Domino α) × List α => PeriodicWalkCheck q.1 q.2 :=
  Cslib.ForMathlib.ComputablePred.and
    (computablePred_periodicHalf (Computable.list_length.comp primrec_tops.to_comp)
      (Computable.list_length.comp primrec_bottoms.to_comp))
    (computablePred_periodicHalf (Computable.list_length.comp primrec_bottoms.to_comp)
      (Computable.list_length.comp primrec_tops.to_comp))

private theorem computablePred_allTopsInPeriod [Primcodable α] :
    ComputablePred fun pm : List (Domino α) × ℕ =>
      ∀ d ∈ pm.1, d.top = (List.replicate (d.top.length / ((tops pm.1).take pm.2).length)
        ((tops pm.1).take pm.2)).flatten := by
  have hu : Computable fun pm : List (Domino α) × ℕ => (tops pm.1).take pm.2 :=
    Primrec.list_take.to_comp.comp Computable.snd (primrec_tops.to_comp.comp Computable.fst)
  have hdom : ComputablePred
      (Function.uncurry fun (pm : List (Domino α) × ℕ) (d : Domino α) =>
        d.top = (List.replicate (d.top.length / ((tops pm.1).take pm.2).length)
          ((tops pm.1).take pm.2)).flatten) :=
    ComputablePred.eq
      (Domino.primrec_top.to_comp.comp Computable.snd)
      (primrec_flatten_replicate.to_comp.comp
        (Primrec.nat_div.to_comp.comp
          (Computable.list_length.comp (Domino.primrec_top.to_comp.comp Computable.snd))
          (Computable.list_length.comp (hu.comp Computable.fst)))
        (hu.comp Computable.fst))
  exact (ComputablePred.exists_mem_list
    (p := fun (pm : List (Domino α) × ℕ) (d : Domino α) =>
      ¬d.top = (List.replicate (d.top.length / ((tops pm.1).take pm.2).length)
        ((tops pm.1).take pm.2)).flatten)
    hdom.not Computable.fst).not.of_eq fun _ => by simp

/-- Periodicity of `topHom P` is a computable predicate on PCP instances. -/
theorem computablePred_isPeriodic_topHom [Primcodable α] :
    ComputablePred fun P : List (Domino α) => IsPeriodic (topHom P) := by
  have hbound : Computable fun P : List (Domino α) => (tops P).length + 1 :=
    Computable.succ.comp (Computable.list_length.comp primrec_tops.to_comp)
  refine (Cslib.ForMathlib.ComputablePred.exists_lt
    (p := fun (P : List (Domino α)) (m : ℕ) =>
      ∀ d ∈ P, d.top = (List.replicate (d.top.length / ((tops P).take m).length)
        ((tops P).take m)).flatten)
    computablePred_allTopsInPeriod hbound).of_eq fun P => ?_
  rw [isPeriodic_topHom_iff_take]
  simp only [mem_kstar_singleton_iff]

/-- **Theorem 3.1**: PCP is decidable for instances `(h, g)` where `h` is periodic
[HarjuKarhumaki1997, Theorem 3.1, p. 448]. -/
theorem computablePred_periodic_solvable [Primcodable α] :
    ComputablePred fun P : List (Domino α) => IsPeriodic (topHom P) ∧ Solvable P := by
  classical
  have hu : Computable fun pm : List (Domino α) × ℕ => (tops pm.1).take pm.2 :=
    Primrec.list_take.to_comp.comp Computable.snd (primrec_tops.to_comp.comp Computable.fst)
  have hnil : ComputablePred fun pm : List (Domino α) × ℕ => (tops pm.1).take pm.2 = [] :=
    ComputablePred.eq hu (Computable.const ([] : List α))
  have hbot_nil : ComputablePred fun pm : List (Domino α) × ℕ => ∃ d ∈ pm.1, d.bottom = [] :=
    ComputablePred.exists_mem_list
      (p := fun (_ : List (Domino α) × ℕ) (d : Domino α) => d.bottom = [])
      (ComputablePred.eq (Domino.primrec_bottom.to_comp.comp Computable.snd)
        (Computable.const ([] : List α)))
      Computable.fst
  have hwalk : ComputablePred fun pm : List (Domino α) × ℕ =>
      PeriodicWalkCheck pm.1 ((tops pm.1).take pm.2) :=
    computablePred_periodicWalkCheck.comp (Computable.pair Computable.fst hu)
  have hinner : ComputablePred
      (Function.uncurry fun (P : List (Domino α)) (m : ℕ) =>
        (∀ d ∈ P, d.top = (List.replicate (d.top.length / ((tops P).take m).length)
          ((tops P).take m)).flatten) ∧
        (((tops P).take m = [] ∧ ∃ d ∈ P, d.bottom = []) ∨
          ((tops P).take m ≠ [] ∧ PeriodicWalkCheck P ((tops P).take m)))) :=
    Cslib.ForMathlib.ComputablePred.and computablePred_allTopsInPeriod
      ((Cslib.ForMathlib.ComputablePred.and hnil hbot_nil).or
        (Cslib.ForMathlib.ComputablePred.and hnil.not hwalk))
  have hbound : Computable fun P : List (Domino α) => (tops P).length + 1 :=
    Computable.succ.comp (Computable.list_length.comp primrec_tops.to_comp)
  exact (Cslib.ForMathlib.ComputablePred.exists_lt
    (p := fun (P : List (Domino α)) (m : ℕ) =>
      (∀ d ∈ P, d.top = (List.replicate (d.top.length / ((tops P).take m).length)
        ((tops P).take m)).flatten) ∧
      (((tops P).take m = [] ∧ ∃ d ∈ P, d.bottom = []) ∨
        ((tops P).take m ≠ [] ∧ PeriodicWalkCheck P ((tops P).take m))))
    hinner hbound).of_eq fun P =>
      (periodic_and_solvable_iff_check P).symm

/-- Promise-problem form of Theorem 3.1: there is a computable Boolean decider that agrees with
`Solvable` on every PCP instance with periodic top morphism [HarjuKarhumaki1997, Theorem 3.1,
p. 448]. -/
theorem exists_computable_decider_periodic_solvable [Primcodable α] :
    ∃ dec : List (Domino α) → Bool,
      Computable dec ∧ ∀ P, IsPeriodic (topHom P) → (dec P = true ↔ Solvable P) := by
  obtain ⟨dec, hdec, hspec⟩ :=
    ComputablePred.computable_iff.mp (computablePred_periodic_solvable (α := α))
  refine ⟨dec, hdec, fun P hper => ?_⟩
  have hP : (IsPeriodic (topHom P) ∧ Solvable P) = (dec P = true) := congrFun hspec P
  rw [← hP]
  exact ⟨fun h => h.2, fun h => ⟨hper, h⟩⟩

/-! ### Generalized PCP and Theorem 3.2 (`GPCP(n) ≤₀ PCP(n + 2)`, pp. 449–450) -/

/-- An instance of the generalized Post correspondence problem (GPCP): prefix pair `(v₁, u₁)`,
suffix pair `(v₂, u₂)`, and a list of middle dominoes [HarjuKarhumaki1997, §3.2, p. 449]. -/
structure GPCPInstance (α : Type*) where
  /-- Prefix words on top and bottom (`v₁` and `u₁`). -/
  prefixPair : Domino α
  /-- Suffix words on top and bottom (`v₂` and `u₂`). -/
  suffixPair : Domino α
  /-- Dominoes that may appear between the prefix and suffix pairs. -/
  dominoes : List (Domino α)

/-- A GPCP instance is solvable when `v₁ ++ tops ds ++ v₂ = u₁ ++ bottoms ds ++ u₂` for some
(possibly empty) sequence `ds` of its dominoes [HarjuKarhumaki1997, §3.2, p. 449]. -/
@[expose] def GPCPInstance.Solvable (I : GPCPInstance α) : Prop :=
  ∃ ds : List (Domino α), (∀ d ∈ ds, d ∈ I.dominoes) ∧
    I.prefixPair.top ++ tops ds ++ I.suffixPair.top =
      I.prefixPair.bottom ++ bottoms ds ++ I.suffixPair.bottom

/-- GPCP solvability is equivalent to nonemptiness of the generalized equality set
`E(topHom, bottomHom, v₁, v₂, u₁, u₂)` [HarjuKarhumaki1997, §§3.2, 5.4]. -/
theorem gpcpSolvable_iff_genEqualitySet_nonempty (I : GPCPInstance α) :
    I.Solvable ↔
      (Cslib.Language.genEqualitySet (topHom I.dominoes) (bottomHom I.dominoes)
        I.prefixPair.top I.suffixPair.top I.prefixPair.bottom I.suffixPair.bottom).Nonempty := by
  constructor
  · rintro ⟨ds, hmem, heq⟩
    have hex : ∀ {l : List (Domino α)}, (∀ d ∈ l, d ∈ I.dominoes) →
        ∃ is : List (Fin I.dominoes.length), is.map I.dominoes.get = l := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons d l ih =>
        intro h
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp (h d List.mem_cons_self)
        obtain ⟨is, his⟩ := ih fun e he => h e (List.mem_cons_of_mem d he)
        exact ⟨i :: is, by rw [List.map_cons, hi, his]⟩
    obtain ⟨is, rfl⟩ := hex hmem
    refine ⟨is, ?_⟩
    change I.prefixPair.top ++ topHom I.dominoes is ++ I.suffixPair.top =
      I.prefixPair.bottom ++ bottomHom I.dominoes is ++ I.suffixPair.bottom
    rw [topHom_apply, bottomHom_apply]
    exact heq
  · rintro ⟨is, heq⟩
    refine ⟨is.map I.dominoes.get, fun d hd => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
      exact List.get_mem I.dominoes i
    · have heq' : I.prefixPair.top ++ topHom I.dominoes is ++ I.suffixPair.top =
          I.prefixPair.bottom ++ bottomHom I.dominoes is ++ I.suffixPair.bottom := heq
      rwa [topHom_apply, bottomHom_apply] at heq'

/-- GPCP instances as `((prefixPair, suffixPair), dominoes)`. -/
def GPCPInstance.equivProd : GPCPInstance α ≃ (Domino α × Domino α) × List (Domino α) where
  toFun I := ((I.prefixPair, I.suffixPair), I.dominoes)
  invFun := fun ((pre, suf), ds) => ⟨pre, suf, ds⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Primcodable α] : Primcodable (GPCPInstance α) :=
  Primcodable.ofEquiv _ GPCPInstance.equivProd

section GPCPPrimrec

variable [Primcodable α]

theorem GPCPInstance.primrec_prefixPair :
    Primrec (GPCPInstance.prefixPair : GPCPInstance α → Domino α) :=
  Primrec.fst.comp (Primrec.fst.comp Primrec.of_equiv)

theorem GPCPInstance.primrec_suffixPair :
    Primrec (GPCPInstance.suffixPair : GPCPInstance α → Domino α) :=
  Primrec.snd.comp (Primrec.fst.comp Primrec.of_equiv)

theorem GPCPInstance.primrec_dominoes :
    Primrec (GPCPInstance.dominoes : GPCPInstance α → List (Domino α)) :=
  Primrec.snd.comp Primrec.of_equiv

theorem GPCPInstance.primrec_mk :
    Primrec fun (((pre, suf), ds) : (Domino α × Domino α) × List (Domino α)) =>
      GPCPInstance.mk pre suf ds :=
  Primrec.of_equiv_symm

end GPCPPrimrec

/-- Embed an MPCP instance as a GPCP instance with empty suffix pair. -/
def GPCPInstance.ofMInstance (I : MInstance α) : GPCPInstance α :=
  ⟨I.start, ⟨[], []⟩, I.dominoes⟩

theorem GPCPInstance.solvable_ofMInstance_iff (I : MInstance α) :
    (GPCPInstance.ofMInstance I).Solvable ↔ I.Solvable := by
  simp [GPCPInstance.ofMInstance, GPCPInstance.Solvable, MInstance.Solvable]

theorem GPCPInstance.primrec_ofMInstance [Primcodable α] :
    Primrec (GPCPInstance.ofMInstance : MInstance α → GPCPInstance α) :=
  GPCPInstance.primrec_mk.comp
    (Primrec.pair (Primrec.pair MInstance.primrec_start (Primrec.const ⟨[], []⟩))
      MInstance.primrec_dominoes)

/-- MPCP many-one reduces to GPCP. -/
theorem mSolvable_manyOneReducible_gpcpSolvable [Primcodable α] :
    (MInstance.Solvable : MInstance α → Prop) ≤₀ (GPCPInstance.Solvable : GPCPInstance α → Prop) :=
  ⟨GPCPInstance.ofMInstance, GPCPInstance.primrec_ofMInstance.to_comp,
    fun I => (GPCPInstance.solvable_ofMInstance_iff I).symm⟩

/-- **GPCP is undecidable** over the binary alphabet. -/
theorem not_computablePred_gpcpSolvable_bool :
    ¬ComputablePred (GPCPInstance.Solvable : GPCPInstance Bool → Prop) := fun h =>
  not_computablePred_mSolvable_bool
    (ComputablePred.computable_of_manyOneReducible mSolvable_manyOneReducible_gpcpSolvable h)

/-- **GPCP is undecidable** over every alphabet with two distinct letters. -/
theorem not_computablePred_gpcpSolvable [Primcodable α] {a b : α} (hab : a ≠ b) :
    ¬ComputablePred (GPCPInstance.Solvable : GPCPInstance α → Prop) := fun h =>
  not_computablePred_mSolvable hab
    (ComputablePred.computable_of_manyOneReducible mSolvable_manyOneReducible_gpcpSolvable h)

/-- Shift-morphism reduction from GPCP to PCP [HarjuKarhumaki1997, Theorem 3.2, pp. 449–450]:
adds two boundary dominoes (for the prefix and suffix pairs) and marks every nonempty domino of the
instance, reusing `markedToPCP`. -/
def GPCPInstance.toPCP (I : GPCPInstance α) : List (Domino (Marked α)) :=
  markedToPCP I.prefixPair I.suffixPair I.dominoes

/-- The shift-morphism reduction increases the number of dominoes by at most `2`
[HarjuKarhumaki1997, Theorem 3.2, p. 449]. -/
theorem length_gpcpToPCP_le (I : GPCPInstance α) :
    I.toPCP.length ≤ I.dominoes.length + 2 :=
  length_markedToPCP_le I.prefixPair I.suffixPair I.dominoes

/-- **Correctness of the shift-morphism GPCP-to-PCP reduction**
[HarjuKarhumaki1997, Theorem 3.2, pp. 449–450]. -/
theorem GPCPInstance.solvable_toPCP_iff (I : GPCPInstance α) :
    Cslib.PostCorrespondence.Solvable I.toPCP ↔ I.Solvable :=
  solvable_markedToPCP_iff I.prefixPair I.suffixPair I.dominoes

theorem GPCPInstance.primrec_toPCP [Primcodable α] :
    Primrec (GPCPInstance.toPCP : GPCPInstance α → List (Domino (Marked α))) :=
  primrec_markedToPCP.comp Primrec.of_equiv

/-- GPCP many-one reduces to PCP. -/
theorem gpcpSolvable_manyOneReducible [Primcodable α] :
    (GPCPInstance.Solvable : GPCPInstance α → Prop) ≤₀
      (Solvable : List (Domino (Marked α)) → Prop) :=
  ⟨GPCPInstance.toPCP, GPCPInstance.primrec_toPCP.to_comp,
    fun I => (GPCPInstance.solvable_toPCP_iff I).symm⟩

/-- Size-bounded PCP (`PCP(n)`): PCP restricted to instances of at most `n` dominoes
[HarjuKarhumaki1997, §3.1, p. 447]. -/
@[expose] def PCPSolvableOfSize (n : ℕ) (P : List (Domino α)) : Prop :=
  P.length ≤ n ∧ Solvable P

/-- Size-bounded GPCP (`GPCP(n)`): GPCP restricted to instances of at most `n` middle dominoes
[HarjuKarhumaki1997, §3.2, p. 449]. -/
@[expose] def GPCPSolvableOfSize (n : ℕ) (I : GPCPInstance α) : Prop :=
  I.dominoes.length ≤ n ∧ I.Solvable

/-- Size-preserving many-one reduction from `GPCP(n)` over any encodable alphabet to `PCP(n + 2)`
over `Bool` [HarjuKarhumaki1997, Theorem 3.2, pp. 449–450]. -/
theorem gpcpSolvableOfSize_manyOneReducible [Primcodable α] (n : ℕ) :
    (GPCPSolvableOfSize n : GPCPInstance α → Prop) ≤₀
      (PCPSolvableOfSize (n + 2) : List (Domino Bool) → Prop) := by
  let f : GPCPInstance α → List (Domino Bool) := fun I =>
    if I.dominoes.length ≤ n then I.toPCP.map (Domino.subst boolCode) else []
  have hf : Primrec f :=
    Primrec.ite
      (Primrec.nat_le.comp (Primrec.list_length.comp GPCPInstance.primrec_dominoes)
        (Primrec.const n))
      ((primrec_map_subst primrec_boolCode).comp GPCPInstance.primrec_toPCP)
      (Primrec.const [])
  refine ⟨f, hf.to_comp, fun I => ?_⟩
  by_cases hle : I.dominoes.length ≤ n
  · simp only [f, hle, ↓reduceIte, PCPSolvableOfSize, GPCPSolvableOfSize, true_and]
    have hlen : (I.toPCP.map (Domino.subst boolCode)).length ≤ n + 2 := by
      rw [List.length_map]
      exact (length_gpcpToPCP_le I).trans (Nat.add_le_add_right hle 2)
    rw [solvable_map_subst_iff flatMap_boolCode_injective, GPCPInstance.solvable_toPCP_iff]
    exact ⟨fun h => ⟨hlen, h⟩, fun h => h.2⟩
  · simp only [f, hle, ↓reduceIte, PCPSolvableOfSize, GPCPSolvableOfSize, false_and, false_iff]
    rintro ⟨-, ds, hne, hmem, -⟩
    obtain ⟨d, _, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact List.not_mem_nil (hmem d List.mem_cons_self)

/-- **Theorem 3.2**: if `GPCP(n)` is undecidable, then `PCP(n + 2)` (even over `Bool`) is
undecidable [HarjuKarhumaki1997, Theorem 3.2, pp. 449–450]. -/
theorem not_computablePred_pcpSolvableOfSize_of_gpcp [Primcodable α] (n : ℕ)
    (h : ¬ComputablePred (GPCPSolvableOfSize n : GPCPInstance α → Prop)) :
    ¬ComputablePred (PCPSolvableOfSize (n + 2) : List (Domino Bool) → Prop) := fun hdec =>
  h (ComputablePred.computable_of_manyOneReducible (gpcpSolvableOfSize_manyOneReducible n) hdec)

/-! ### Checked witnesses -/

/-- Checked witness for length-bounded PCP: `{([false], [false, true]), ([true, false], [false])}`
has no match of length `1`, and has the length-`2` match `([false], [false, true])` followed by
`([true, false], [false])`. -/
private example :
    let P : List (Domino Bool) := [⟨[false], [false, true]⟩, ⟨[true, false], [false]⟩]
    ¬BoundedSolvable P 1 ∧ BoundedSolvable P 2 := by
  decide

/-- Checked witness for unary-target PCP: solvable when lengths straddle `0`, unsolvable when all
bottoms are strictly shorter than tops. -/
private example :
    Solvable ([⟨[()], [(), ()]⟩, ⟨[(), (), ()], [()]⟩] : List (Domino Unit)) ∧
      ¬Solvable ([⟨[(), ()], [()]⟩, ⟨[(), (), ()], [()]⟩] : List (Domino Unit)) := by
  decide

/-- Checked non-trivial periodic-morphism PCP instance: top images lie in `[false, true]∗`,
with match `[0, 1]` giving `[false, true, false, true]`. -/
private example :
    let P : List (Domino Bool) :=
      [⟨[false, true], [false]⟩, ⟨[false, true], [true, false, true]⟩]
    IsPeriodic (topHom P) ∧ Solvable P := by
  refine ⟨?_, [⟨[false, true], [false]⟩, ⟨[false, true], [true, false, true]⟩],
    by decide, by decide, rfl⟩
  rw [isPeriodic_topHom_iff_forall_mem]
  refine ⟨[false, true], fun d hd => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;>
    exact Language.mem_kstar.mpr ⟨[[false, true]], by simp, by simp⟩

/-- Checked positive and negative witnesses for `GPCPInstance.Solvable` and `GPCPInstance.toPCP`. -/
private example :
    let I₁ : GPCPInstance Bool :=
      ⟨⟨[false], [false, true]⟩, ⟨[true], []⟩, [⟨[true], [true]⟩]⟩
    let I₂ : GPCPInstance Bool :=
      ⟨⟨[false], [true]⟩, ⟨[], []⟩, [⟨[false], [false]⟩]⟩
    I₁.Solvable ∧ Solvable I₁.toPCP ∧ I₁.toPCP.length ≤ I₁.dominoes.length + 2 ∧
      ¬I₂.Solvable ∧ ¬Solvable I₂.toPCP := by
  refine ⟨⟨[], by simp, rfl⟩,
    (GPCPInstance.solvable_toPCP_iff _).mpr ⟨[], by simp, rfl⟩,
    length_gpcpToPCP_le _, ?_, ?_⟩
  · rintro ⟨ds, -, h⟩
    have := congrArg List.head? h
    simp at this
  · rw [GPCPInstance.solvable_toPCP_iff]
    rintro ⟨ds, -, h⟩
    have := congrArg List.head? h
    simp at this

end Cslib.PostCorrespondence
