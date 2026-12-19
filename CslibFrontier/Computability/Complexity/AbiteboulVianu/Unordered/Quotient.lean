/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Pullback
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.PebbleGame
public import CslibFrontier.Logics.FirstOrder.Operator.PartialFixedPoint
public import CslibFrontier.Logics.FirstOrder.Operator.Relabel
public import CslibFrontier.Logics.FirstOrder.Ordered.Query
import CslibFrontier.Logics.FirstOrder.Operator.Definability.Finite
import CslibFrontier.Logics.FirstOrder.Operator.InflationaryFixedPoint
import CslibFrontier.Tactic.UpdateSimp

/-!
# Canonical `k`-pebble quotient structure `I_k(M)` and `FO(PFP)` translation

This module implements the core structural quotient engine used in
`CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered` to prove the unordered
Abiteboul–Vianu theorem (`P = PSPACE ↔ LFP = PFP` on unordered finite structures) over any finite
relational vocabulary `v : Vocabulary L` [AbiteboulVianu1995]:

1. **Strict weak orders and finite canonical ranking (`exists_quotRank`):**
   using Mathlib's `IsStrictWeakOrder`, every strict weak order `lt` on a finite type `α`
   determines a canonical surjective rank map `rank : α → Fin q` (where `q` is the number of
   incomparability classes) with `lt x y ↔ rank x < rank y`.
2. **Inflationary canonical pre-order `ltInf` on `M^k`:**
   starting from the lexicographic order on atomic `k`-types (`atomLt`), each inflationary stage
   refines incomparability classes by the smallest coordinate `i : Fin k` at which the successor
   class sets `{[u[i ↦ a]]_t}` and `{[w[i ↦ b]]_t}` differ, ordered by membership of the
   `lt_t`-least distinguishing class. At stabilization (`ltInf := IFP.ifpVal stepRel`), `ltInf` is
   a strict weak order whose incomparability relation `eqvInf` coincides with infinite `k`-pebble
   equivalence `PebbleWinsForever L Set.univ` (`eqvInf_iff_pebbleWinsForever`).
3. **`FO(LFP)` definability via Gurevich–Shelah (`exists_lfp_ltInf`):**
   `ltInf` is synthesized directly as an `IFP.Formula` via `IFP.definable_ifp`, then compiled to a
   single checked positive `LFP.Formula L [] (Fin k ⊕ Fin k)` by `IFP.toLFP` [GurevichShelah1986].
4. **Canonical ordered quotient `I_k(M)` (`quotLang`, `quotStructure`, `quotRelF`):**
   over `Fin q` (with `2 ≤ q` automatically whenever `2 ≤ k` and `2 ≤ |M|`, since `(a, a, …)` and
   `(a, b, …)` already differ on equality at `(0, 1)`), equip `Fin q` with unary atomic-type
   predicates `Atom v k`, binary single-pebble move relations `move i`, and binary arbitrary
   tuple-substitution relations `sub σ` (well-defined because every `σ : Fin k → Fin k` preserves
   `PebbleWinsForever L Set.univ`, `pebbleWinsForever_comp`).
5. **`FO(PFP)` sentence translation (`translatePFPSentence`):**
   every `PFP.Formula L [] Empty` with variable depth bounded by `k` translates to a single
   `PFP.Formula (Ordered.language (quotLang v k)) [] Empty` preserving exact truth on `I_k(M)` by
   encoding each `r`-ary parameter-dependent relation stage as a unary subset of `Fin q` restricted
   to the prefix-reachable classes `reachFrom`.

## Main definitions

* `Cslib.Logic.FO.Unordered.Quotient.Atom`, `ltInf`, `eqvInf`: atomic `k`-formulas and the
  canonical `k`-pebble inflationary refinement order on `Fin k → M`.
* `Cslib.Logic.FO.Unordered.Quotient.quotLang`, `quotStructure`, `quotRelF`: relational quotient
  signature, structure on `Fin q`, and closed `FO(LFP)` pullback formulas.
* `Cslib.Logic.FO.Unordered.Quotient.pfpDepth`, `translatePFPSentence`: depth bound and exact
  quotient `FO(PFP)` sentence translation.

## Main results

* `Cslib.Logic.FO.Unordered.Quotient.ltInf_isStrictWeakOrder`: `ltInf` satisfies Mathlib's
  `IsStrictWeakOrder`.
* `Cslib.Logic.FO.Unordered.Quotient.exists_quotRank`: canonical surjective ranking onto `Fin q`.
* `Cslib.Logic.FO.Unordered.Quotient.eqvInf_iff_pebbleWinsForever`: `eqvInf` equals
  `PebbleWinsForever L Set.univ`.
* `Cslib.Logic.FO.Unordered.Quotient.pebbleWinsForever_comp`: every `σ : Fin k → Fin k` preserves
  `PebbleWinsForever L Set.univ`.
* `Cslib.Logic.FO.Unordered.Quotient.exists_lfp_ltInf`: uniform checked `FO(LFP)` formula for
  `ltInf` via Gurevich–Shelah [GurevichShelah1986].
* `Cslib.Logic.FO.Unordered.Quotient.two_le_quotSize`: `2 ≤ q` whenever `2 ≤ k` and `∃ a b, a ≠ b`.
* `Cslib.Logic.FO.Unordered.Quotient.realize_translatePFPSentence`: exact `FO(PFP)` preservation
  between `M` and `I_k(M)`.

## References

* [S. Abiteboul and V. Vianu, *Computing with First-Order Logic*][AbiteboulVianu1995].
* [Y. Gurevich and S. Shelah, *Fixed-Point Extensions of First-Order Logic*][GurevichShelah1986].
* [L. Libkin, *Elements of Finite Model Theory*, Chapter 11][Libkin2004].
-/

public section

open FirstOrder Language

namespace Cslib.Logic.FO.Unordered.Quotient

/-! ### Part 1: Strict weak orders and canonical ranking onto `Fin q` -/

/-- Incomparability associated with a binary relation `lt`. -/
private def incomp {α : Type*} (lt : α → α → Prop) (x y : α) : Prop :=
  ¬ lt x y ∧ ¬ lt y x

section StrictWeakOrderHelpers

variable {α : Type*} {lt : α → α → Prop}

private theorem swo_mk (hirrefl : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (hcotrans : ∀ x y z, lt x y → lt x z ∨ lt z y) : IsStrictWeakOrder α lt where
  irrefl := hirrefl
  trans := htrans
  incomp_trans a b c hab hbc :=
    ⟨fun hac => (hcotrans a c b hac).elim hab.1 hbc.1,
     fun hca => (hcotrans c a b hca).elim hbc.2 hab.2⟩

private theorem swo_cotrans (h : IsStrictWeakOrder α lt) (x y z : α) (hxy : lt x y) :
    lt x z ∨ lt z y := by
  by_contra hnot
  rw [not_or] at hnot
  have hzx : ¬ lt z x := fun hzx => hnot.2 (h.trans z x y hzx hxy)
  have hyz : ¬ lt y z := fun hyz => hnot.1 (h.trans x y z hxy hyz)
  exact (h.incomp_trans x z y ⟨hnot.1, hzx⟩ ⟨hnot.2, hyz⟩).1 hxy

private theorem swo_incomp_refl (h : IsStrictWeakOrder α lt) (x : α) : incomp lt x x :=
  ⟨h.irrefl x, h.irrefl x⟩

private theorem swo_incomp_symm {x y : α} (hxy : incomp lt x y) : incomp lt y x :=
  ⟨hxy.2, hxy.1⟩

private theorem swo_incomp_trans (h : IsStrictWeakOrder α lt) {x y z : α}
    (hxy : incomp lt x y) (hyz : incomp lt y z) : incomp lt x z :=
  h.incomp_trans x y z hxy hyz

private theorem swo_lt_of_incomp_of_lt (h : IsStrictWeakOrder α lt) {x x' y : α}
    (hxx' : incomp lt x x') (hxy : lt x y) : lt x' y :=
  (swo_cotrans h x y x' hxy).resolve_left hxx'.1

private theorem swo_lt_of_lt_of_incomp (h : IsStrictWeakOrder α lt) {x y y' : α}
    (hxy : lt x y) (hyy' : incomp lt y y') : lt x y' :=
  (swo_cotrans h x y y' hxy).resolve_right hyy'.2

private theorem swo_lt_congr (h : IsStrictWeakOrder α lt) {x x' y y' : α}
    (hx : incomp lt x x') (hy : incomp lt y y') : lt x y ↔ lt x' y' :=
  ⟨fun hxy => swo_lt_of_lt_of_incomp h (swo_lt_of_incomp_of_lt h hx hxy) hy,
   fun hxy => swo_lt_of_lt_of_incomp h
     (swo_lt_of_incomp_of_lt h (swo_incomp_symm hx) hxy) (swo_incomp_symm hy)⟩

/-- Lexicographic refinement of one strict weak order by another. -/
private theorem swo_refine {lt₁ lt₂ : α → α → Prop}
    (h₁ : IsStrictWeakOrder α lt₁) (h₂ : IsStrictWeakOrder α lt₂) :
    IsStrictWeakOrder α (fun x y => lt₁ x y ∨ (incomp lt₁ x y ∧ lt₂ x y)) :=
  swo_mk
    (fun x => by
      rintro (h | ⟨-, h⟩)
      · exact h₁.irrefl x h
      · exact h₂.irrefl x h)
    (fun x y z => by
      rintro (hxy | ⟨exy, hxy⟩) (hyz | ⟨eyz, hyz⟩)
      · exact Or.inl (h₁.trans x y z hxy hyz)
      · exact Or.inl (swo_lt_of_lt_of_incomp h₁ hxy eyz)
      · exact Or.inl (swo_lt_of_incomp_of_lt h₁ (swo_incomp_symm exy) hyz)
      · exact Or.inr ⟨swo_incomp_trans h₁ exy eyz, h₂.trans x y z hxy hyz⟩)
    (fun x y z => by
      rintro (hxy | ⟨exy, hxy⟩)
      · exact (swo_cotrans h₁ x y z hxy).imp Or.inl Or.inl
      · by_cases hxz : lt₁ x z
        · exact Or.inl (Or.inl hxz)
        · by_cases hzx : lt₁ z x
          · exact Or.inr (Or.inl (swo_lt_of_lt_of_incomp h₁ hzx exy))
          · have exz : incomp lt₁ x z := ⟨hxz, hzx⟩
            have ezy : incomp lt₁ z y := swo_incomp_trans h₁ (swo_incomp_symm exz) exy
            exact (swo_cotrans h₂ x y z hxy).imp
              (fun h => Or.inr ⟨exz, h⟩) (fun h => Or.inr ⟨ezy, h⟩))

/-- Canonical surjective rank map `α → Fin q` for any strict weak order on a finite type. -/
private theorem swo_exists_rank [Finite α] (h : IsStrictWeakOrder α lt) :
    ∃ (q : ℕ) (rank : α → Fin q), Function.Surjective rank ∧
      (∀ x y, lt x y ↔ rank x < rank y) ∧
      (∀ x y, incomp lt x y ↔ rank x = rank y) := by
  classical
  let _ := Fintype.ofFinite α
  let S : Setoid α := ⟨incomp lt, ⟨swo_incomp_refl h, fun hxy => swo_incomp_symm hxy,
    fun hxy hyz => swo_incomp_trans h hxy hyz⟩⟩
  let Q := Quotient S
  let _ : Fintype Q := inferInstance
  let q := Fintype.card Q
  let qLt : Q → Q → Prop := Quotient.lift₂ lt fun _ _ _ _ hx hy => propext (swo_lt_congr h hx hy)
  have hqIrrefl (c : Q) : ¬ qLt c c := Quotient.inductionOn c fun x => h.irrefl x
  have hqTrans {a b c : Q} : qLt a b → qLt b c → qLt a c :=
    Quotient.inductionOn₃ a b c fun x y z => h.trans x y z
  have hqTri (a b : Q) : qLt a b ∨ a = b ∨ qLt b a :=
    Quotient.inductionOn₂ a b fun x y => by
      by_cases h1 : lt x y
      · exact Or.inl h1
      · by_cases h2 : lt y x
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl (Quotient.sound ⟨h1, h2⟩))
  let below (c : Q) : Finset Q := Finset.univ.filter fun d => qLt d c
  have hbelow_lt (c : Q) : (below c).card < q :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
      hqIrrefl c (by
        have hc : c ∈ below c := heq ▸ Finset.mem_univ c
        exact (Finset.mem_filter.mp hc).2)⟩)
  let qRank (c : Q) : Fin q := ⟨(below c).card, hbelow_lt c⟩
  have hqMono {a b : Q} (hab : qLt a b) : qRank a < qRank b := by
    rw [Fin.lt_def]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd => ?_, fun heq => ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, hqTrans (Finset.mem_filter.mp hd).2 hab⟩
    · have ha : a ∈ below a := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
      exact hqIrrefl a (Finset.mem_filter.mp ha).2
  have hqInj : Function.Injective qRank := by
    intro a b hab
    rcases hqTri a b with h1 | h1 | h1
    · exact absurd hab (ne_of_lt (hqMono h1))
    · exact h1
    · exact absurd hab.symm (ne_of_lt (hqMono h1))
  have hqSurj : Function.Surjective qRank :=
    (Fintype.bijective_iff_injective_and_card qRank).mpr ⟨hqInj, (Fintype.card_fin q).symm⟩ |>.2
  let rank : α → Fin q := fun x => qRank (Quotient.mk S x)
  have hlt_iff (x y : α) : lt x y ↔ rank x < rank y := by
    constructor
    · exact fun hxy => hqMono hxy
    · intro hr
      rcases hqTri (Quotient.mk S x) (Quotient.mk S y) with h1 | h1 | h1
      · exact h1
      · exact absurd (congrArg qRank h1) (ne_of_lt hr)
      · exact absurd (hqMono h1) (not_lt.mpr (le_of_lt hr))
  refine ⟨q, rank, hqSurj.comp Quotient.mk_surjective, hlt_iff, fun x y => ?_⟩
  simp only [incomp, hlt_iff]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm (not_lt.mp h2) (not_lt.mp h1),
    fun heq => ⟨by rw [heq]; exact lt_irrefl _, by rw [heq]; exact lt_irrefl _⟩⟩

/-- Every nonempty subset of a finite type with a strict weak order has an `lt`-minimal element. -/
private theorem swo_exists_min [Finite α] (h : IsStrictWeakOrder α lt) {P : α → Prop}
    (hex : ∃ x, P x) : ∃ x, P x ∧ ∀ y, lt y x → ¬ P y := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨q, rank, _, hlt_iff, _⟩ := swo_exists_rank h
  let S : Finset (Fin q) := (Finset.univ.filter P).image rank
  have hne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hex
    exact ⟨rank x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩⟩
  let r₀ := S.min' hne
  obtain ⟨x, hx, hrx⟩ := Finset.mem_image.mp (Finset.min'_mem S hne)
  refine ⟨x, (Finset.mem_filter.mp hx).2, fun y hyx hPy => ?_⟩
  have hry : rank y ∈ S :=
    Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hPy⟩, rfl⟩
  have hle : r₀ ≤ rank y := Finset.min'_le S _ hry
  have hlt : rank y < r₀ := by
    change rank y < S.min' hne
    rw [← hrx]
    exact (hlt_iff y x).mp hyx
  exact not_lt.mpr hle hlt

private theorem swo_of_linearOrder [LinearOrder α] :
    IsStrictWeakOrder α (· < · : α → α → Prop) :=
  swo_mk lt_irrefl (fun _ _ _ => lt_trans) fun x _ z hxy =>
    (lt_or_ge x z).imp_right fun hzx => lt_of_le_of_lt hzx hxy

end StrictWeakOrderHelpers

/-- Lexicographic order induced by a finite list of predicates (`false < true`). -/
private def listLexLt {α β : Type*} (holds : β → α → Prop) : List β → α → α → Prop
  | [], _, _ => False
  | b :: bs, x, y =>
    (¬ holds b x ∧ holds b y) ∨ ((holds b x ↔ holds b y) ∧ listLexLt holds bs x y)

private theorem listLexLt_isStrictWeakOrder {α β : Type*} (holds : β → α → Prop) :
    ∀ l : List β, IsStrictWeakOrder α (listLexLt holds l)
  | [] => swo_mk (fun _ h => h) (fun _ _ _ h => False.elim h) (fun _ _ _ h => False.elim h)
  | b :: bs => by
    have hhead : IsStrictWeakOrder α (fun x y => ¬ holds b x ∧ holds b y) :=
      swo_mk (fun _ ⟨h1, h2⟩ => h1 h2)
        (fun _ _ _ ⟨h1, _⟩ ⟨_, h4⟩ => ⟨h1, h4⟩)
        (fun x y z ⟨h1, h2⟩ => by
          by_cases hz : holds b z
          · exact Or.inl ⟨h1, hz⟩
          · exact Or.inr ⟨hz, h2⟩)
    have htail := listLexLt_isStrictWeakOrder holds bs
    have href := swo_refine hhead htail
    have heq : (fun x y => (¬ holds b x ∧ holds b y) ∨
        (incomp (fun u w => ¬ holds b u ∧ holds b w) x y ∧ listLexLt holds bs x y)) =
        listLexLt holds (b :: bs) := by
      funext x y; apply propext
      refine or_congr Iff.rfl (and_congr ?_ Iff.rfl)
      simp only [incomp, not_and]
      tauto
    rwa [heq] at href

private theorem incomp_listLexLt_iff {α β : Type*} (holds : β → α → Prop) :
    ∀ (l : List β) (x y : α),
      incomp (listLexLt holds l) x y ↔ ∀ b ∈ l, holds b x ↔ holds b y
  | [], _, _ => by simp [incomp, listLexLt]
  | b :: bs, x, y => by
    simp only [incomp, listLexLt, List.mem_cons, forall_eq_or_imp]
    have ih := incomp_listLexLt_iff holds bs x y
    simp only [incomp] at ih
    tauto

/-! ### Part 2: Atomic `k`-types and inflationary canonical strict weak order `ltInf` -/

/-- Atomic formulas over `k` variables for a finite relational vocabulary `v`. -/
inductive Atom {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) : Type
  /-- Equality between pebbles `i` and `j`. -/
  | eq : Fin k → Fin k → Atom v k
  /-- Vocabulary relation symbol `s` applied to pebble coordinates `f`. -/
  | rel : (s : Fin v.count) → (Fin (v.arity s) → Fin k) → Atom v k

/-- Truth of an atomic `k`-formula on a tuple `u : Fin k → M`. -/
private def Atom.holds {L : Language.{0, 0}} {v : Vocabulary L} {k : ℕ} {M : Type}
    [L.Structure M] : Atom v k → (Fin k → M) → Prop
  | .eq i j, u => u i = u j
  | .rel s f, u => Structure.RelMap (v.symbol s).2 (u ∘ f)

/-- Fixed finite enumeration of all `Atom v k`, independent of the structure `M`. -/
private noncomputable def atomList {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) :
    List (Atom v k) :=
  let eqs : List (Atom v k) :=
    (List.finRange k).flatMap fun i => (List.finRange k).map fun j => Atom.eq i j
  let rels : List (Atom v k) :=
    (List.finRange v.count).flatMap fun s =>
      (Finset.univ : Finset (Fin (v.arity s) → Fin k)).toList.map fun f => Atom.rel s f
  eqs ++ rels

private theorem mem_atomList {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) (a : Atom v k) :
    a ∈ atomList v k := by
  cases a with
  | eq i j =>
    apply List.mem_append_left
    simp [List.mem_flatMap]
  | rel s f =>
    apply List.mem_append_right
    simp [List.mem_flatMap]

/-- Convert a subset of `Fin (k + k) → M` to a binary relation on `Fin k → M`. -/
private def asRel {M : Type} {k : ℕ} (R : Set (Fin (k + k) → M)) (u w : Fin k → M) : Prop :=
  Pullback.pairTuple u w ∈ R

/-- Base lexicographic ordering on atomic `k`-types. -/
private noncomputable def atomLt {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) {M : Type}
    [L.Structure M] : (Fin k → M) → (Fin k → M) → Prop :=
  listLexLt Atom.holds (atomList v k)

private theorem incomp_atomLt_iff_partialIsoOn {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ)
    {M : Type} [L.Structure M] (u w : Fin k → M) :
    incomp (atomLt v k) u w ↔ PartialIsoOn L Set.univ u w := by
  rw [atomLt, incomp_listLexLt_iff]
  constructor
  · intro h
    refine ⟨fun i _ j _ => h (.eq i j) (mem_atomList v k _), fun {r} R f _ => ?_⟩
    let s : Fin v.count := v.symbol.symm ⟨r, R⟩
    have hs : v.symbol s = ⟨r, R⟩ := v.symbol.apply_symm_apply ⟨r, R⟩
    have hcast : ∀ {r₁ r₂ : ℕ} {R₁ : L.Relations r₁} {R₂ : L.Relations r₂},
        (⟨r₁, R₁⟩ : Σ n, L.Relations n) = ⟨r₂, R₂⟩ →
        (∀ g : Fin r₁ → Fin k, Structure.RelMap R₁ (u ∘ g) ↔ Structure.RelMap R₁ (w ∘ g)) →
        ∀ g : Fin r₂ → Fin k, Structure.RelMap R₂ (u ∘ g) ↔ Structure.RelMap R₂ (w ∘ g) := by
      intro _ _ _ _ heq hg; cases heq; exact hg
    exact hcast hs (fun g => h (.rel s g) (mem_atomList v k _)) f
  · intro h a _
    cases a with
    | eq i j => exact h.eq_iff i trivial j trivial
    | rel s f => exact h.relMap_iff (v.symbol s).2 f fun _ => trivial

/-- `u` has an `i`-successor in the same `lt`-incomparability class as `c`. -/
private def hasSucc {M : Type} {k : ℕ} (lt : (Fin k → M) → (Fin k → M) → Prop)
    (i : Fin k) (u c : Fin k → M) : Prop :=
  ∃ a : M, incomp lt (Function.update u i a) c

/-- `u` and `w` have distinct `i`-successor class sets under `lt`. -/
private def diffAt {M : Type} {k : ℕ} (lt : (Fin k → M) → (Fin k → M) → Prop)
    (i : Fin k) (u w : Fin k → M) : Prop :=
  ∃ c : Fin k → M, ¬ (hasSucc lt i u c ↔ hasSucc lt i w c)

/-- The `lt`-least distinguishing `i`-successor class belongs to `w` and not `u`. -/
private def succLtAt {M : Type} {k : ℕ} (lt : (Fin k → M) → (Fin k → M) → Prop)
    (i : Fin k) (u w : Fin k → M) : Prop :=
  ∃ c : Fin k → M, (¬ hasSucc lt i u c ∧ hasSucc lt i w c) ∧
    ∀ d : Fin k → M, lt d c → (hasSucc lt i u d ↔ hasSucc lt i w d)

/-- Lexicographic refinement across coordinates `0, 1, …, k - 1`. -/
private def lexSuccLt {M : Type} {k : ℕ} (lt : (Fin k → M) → (Fin k → M) → Prop)
    (u w : Fin k → M) : Prop :=
  ∃ i : Fin k, (∀ j : Fin k, j < i → ¬ diffAt lt j u w) ∧ succLtAt lt i u w

/-- Inflationary step operator defining the canonical `k`-pebble strict weak order on `M^k`. -/
private noncomputable def stepRel {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) {M : Type}
    [L.Structure M] (R : Set (Fin (k + k) → M)) : Set (Fin (k + k) → M) :=
  {p |
    let u : Fin k → M := fun i => p (Fin.castAdd k i)
    let w : Fin k → M := fun i => p (Fin.natAdd k i)
    atomLt v k u w ∨ (incomp (asRel R) u w ∧ lexSuccLt (asRel R) u w)}

/-- Stabilized canonical `k`-pebble strict weak order on `Fin k → M`. -/
noncomputable def ltInf {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) {M : Type}
    [L.Structure M] (u w : Fin k → M) : Prop :=
  asRel (IFP.ifpVal (stepRel v k)) u w

/-- Canonical `k`-pebble incomparability relation on `Fin k → M`. -/
@[expose] noncomputable def eqvInf {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) {M : Type}
    [L.Structure M] (u w : Fin k → M) : Prop :=
  ¬ ltInf v k u w ∧ ¬ ltInf v k w u

private theorem hasSucc_congr {M : Type} {k : ℕ} {lt : (Fin k → M) → (Fin k → M) → Prop}
    (h : IsStrictWeakOrder (Fin k → M) lt) (i : Fin k) (u : Fin k → M) {c₁ c₂ : Fin k → M}
    (hc : incomp lt c₁ c₂) : hasSucc lt i u c₁ ↔ hasSucc lt i u c₂ :=
  exists_congr fun _ =>
    ⟨fun h1 => swo_incomp_trans h h1 hc, fun h2 => swo_incomp_trans h h2 (swo_incomp_symm hc)⟩

private theorem succLtAt_isStrictWeakOrder {M : Type} [Finite M] {k : ℕ}
    {lt : (Fin k → M) → (Fin k → M) → Prop} (h : IsStrictWeakOrder (Fin k → M) lt) (i : Fin k) :
    IsStrictWeakOrder (Fin k → M) (succLtAt lt i) :=
  swo_mk
    (fun x => by
      rintro ⟨c, ⟨h1, h2⟩, -⟩; exact h1 h2)
    (fun x y z => by
      rintro ⟨c₁, ⟨hx1, hy1⟩, hm1⟩ ⟨c₂, ⟨hy2, hz2⟩, hm2⟩
      by_cases h12 : lt c₁ c₂
      · refine ⟨c₁, ⟨hx1, (hm2 c₁ h12).mp hy1⟩, fun d hd => ?_⟩
        exact (hm1 d hd).trans (hm2 d (h.trans d c₁ c₂ hd h12))
      · by_cases h21 : lt c₂ c₁
        · refine ⟨c₂, ⟨fun hx2 => hy2 ((hm1 c₂ h21).mp hx2), hz2⟩, fun d hd => ?_⟩
          exact (hm1 d (h.trans d c₂ c₁ hd h21)).trans (hm2 d hd)
        · exact absurd ((hasSucc_congr h i y ⟨h12, h21⟩).mp hy1) hy2)
    (fun x y z => by
      rintro ⟨c, ⟨hxc, hyc⟩, hm⟩
      by_cases hdiff : ∃ d, lt d c ∧ ¬ (hasSucc lt i x d ↔ hasSucc lt i z d)
      · obtain ⟨d₀, ⟨hd₀c, hd₀⟩, hmin⟩ := swo_exists_min h hdiff
        have hmin' (e : Fin k → M) (he : lt e d₀) : hasSucc lt i x e ↔ hasSucc lt i z e := by
          by_contra hne
          exact hmin e he ⟨h.trans e d₀ c he hd₀c, hne⟩
        have hxy := hm d₀ hd₀c
        by_cases hxd : hasSucc lt i x d₀
        · have hzd : ¬ hasSucc lt i z d₀ := fun h => hd₀ ⟨fun _ => h, fun _ => hxd⟩
          exact Or.inr ⟨d₀, ⟨hzd, hxy.mp hxd⟩,
            fun e he => (hmin' e he).symm.trans (hm e (h.trans e d₀ c he hd₀c))⟩
        · have hzd : hasSucc lt i z d₀ := by
            by_contra hnz; exact hd₀ ⟨fun h => absurd h hxd, fun h => absurd h hnz⟩
          exact Or.inl ⟨d₀, ⟨hxd, hzd⟩, hmin'⟩
      · have heq (d : Fin k → M) (hd : lt d c) : hasSucc lt i x d ↔ hasSucc lt i z d := by
          by_contra hne; exact hdiff ⟨d, hd, hne⟩
        by_cases hzc : hasSucc lt i z c
        · exact Or.inl ⟨c, ⟨hxc, hzc⟩, heq⟩
        · exact Or.inr ⟨c, ⟨hzc, hyc⟩, fun d hd => (heq d hd).symm.trans (hm d hd)⟩)

private theorem diffAt_iff_succLtAt_or {M : Type} [Finite M] {k : ℕ}
    {lt : (Fin k → M) → (Fin k → M) → Prop} (h : IsStrictWeakOrder (Fin k → M) lt) (i : Fin k)
    (u w : Fin k → M) : diffAt lt i u w ↔ succLtAt lt i u w ∨ succLtAt lt i w u := by
  constructor
  · intro hd
    obtain ⟨c, hc, hmin⟩ := swo_exists_min h hd
    have hmin' (d : Fin k → M) (hdc : lt d c) : hasSucc lt i u d ↔ hasSucc lt i w d := by
      by_contra hne; exact hmin d hdc hne
    by_cases hu : hasSucc lt i u c
    · have hw : ¬ hasSucc lt i w c := fun h => hc ⟨fun _ => h, fun _ => hu⟩
      exact Or.inr ⟨c, ⟨hw, hu⟩, fun d hdc => (hmin' d hdc).symm⟩
    · have hw : hasSucc lt i w c := by
        by_contra hnw; exact hc ⟨fun h => absurd h hu, fun h => absurd h hnw⟩
      exact Or.inl ⟨c, ⟨hu, hw⟩, hmin'⟩
  · rintro (⟨c, ⟨h1, h2⟩, -⟩ | ⟨c, ⟨h1, h2⟩, -⟩)
    · exact ⟨c, fun h => h1 (h.mpr h2)⟩
    · exact ⟨c, fun h => h1 (h.mp h2)⟩

private theorem lexSuccLt_isStrictWeakOrder {M : Type} [Finite M] {k : ℕ}
    {lt : (Fin k → M) → (Fin k → M) → Prop} (h : IsStrictWeakOrder (Fin k → M) lt) :
    IsStrictWeakOrder (Fin k → M) (lexSuccLt lt) := by
  have hnd_iff (j : Fin k) (u w : Fin k → M) :
      ¬ diffAt lt j u w ↔ ∀ c, hasSucc lt j u c ↔ hasSucc lt j w c := by
    simp [diffAt]
  refine swo_mk
    (fun x => by
      rintro ⟨i, -, hi⟩
      exact (succLtAt_isStrictWeakOrder h i).irrefl x hi)
    (fun x y z => by
      rintro ⟨i₁, hm₁, hi₁⟩ ⟨i₂, hm₂, hi₂⟩
      have hsucc_eq {j : Fin k} {u w : Fin k → M} (heq : ∀ c, hasSucc lt j u c ↔ hasSucc lt j w c) :
          ∀ t, (succLtAt lt j u t ↔ succLtAt lt j w t) ∧
            (succLtAt lt j t u ↔ succLtAt lt j t w) := fun t =>
        ⟨exists_congr fun c => and_congr (and_congr (not_congr (heq c)) Iff.rfl)
            (forall_congr' fun d => imp_congr_right fun _ => iff_congr (heq d) Iff.rfl),
          exists_congr fun c => and_congr (and_congr Iff.rfl (heq c))
            (forall_congr' fun d => imp_congr_right fun _ => iff_congr Iff.rfl (heq d))⟩
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact ⟨i₁, fun j hj => (hnd_iff j x z).mpr fun c =>
            ((hnd_iff j x y).mp (hm₁ j hj) c).trans ((hnd_iff j y z).mp (hm₂ j (hj.trans hlt)) c),
          ((hsucc_eq ((hnd_iff i₁ y z).mp (hm₂ i₁ hlt)) x).2).mp hi₁⟩
      · exact ⟨i₁, fun j hj => (hnd_iff j x z).mpr fun c =>
            ((hnd_iff j x y).mp (hm₁ j hj) c).trans ((hnd_iff j y z).mp (hm₂ j hj) c),
          (succLtAt_isStrictWeakOrder h i₁).trans x y z hi₁ hi₂⟩
      · exact ⟨i₂, fun j hj => (hnd_iff j x z).mpr fun c =>
            ((hnd_iff j x y).mp (hm₁ j (hj.trans hgt)) c).trans ((hnd_iff j y z).mp (hm₂ j hj) c),
          ((hsucc_eq ((hnd_iff i₂ x y).mp (hm₁ i₂ hgt)) z).1).mpr hi₂⟩)
    (fun x y z => by
      classical
      rintro ⟨i, hmi, hi⟩
      by_cases hpre : ∃ j : Fin k, j < i ∧ diffAt lt j x z
      · obtain ⟨j₀, ⟨hj₀_lt, hj₀_diff⟩, hmin'⟩ := swo_exists_min swo_of_linearOrder hpre
        have hmin (j : Fin k) (hj : j < j₀) : ¬ diffAt lt j x z :=
          fun hd => hmin' j hj ⟨hj.trans hj₀_lt, hd⟩
        rcases (diffAt_iff_succLtAt_or h j₀ x z).mp hj₀_diff with hxz | hzx
        · exact Or.inl ⟨j₀, hmin, hxz⟩
        · obtain ⟨c, ⟨hzc, hxc⟩, hmc⟩ := hzx
          have hxy := (hnd_iff j₀ x y).mp (hmi j₀ hj₀_lt)
          exact Or.inr ⟨j₀, fun j hj => (hnd_iff j z y).mpr fun c =>
              ((hnd_iff j x z).mp (hmin j hj) c).symm.trans
                ((hnd_iff j x y).mp (hmi j (hj.trans hj₀_lt)) c),
            ⟨c, ⟨hzc, (hxy c).mp hxc⟩, fun d hd => (hmc d hd).trans (hxy d)⟩⟩
      · have hmin (j : Fin k) (hj : j < i) : ¬ diffAt lt j x z := fun hd => hpre ⟨j, hj, hd⟩
        rcases swo_cotrans (succLtAt_isStrictWeakOrder h i) x y z hi with hxz | hzy
        · exact Or.inl ⟨i, hmin, hxz⟩
        · exact Or.inr ⟨i, fun j hj => (hnd_iff j z y).mpr fun c =>
              ((hnd_iff j x z).mp (hmin j hj) c).symm.trans ((hnd_iff j x y).mp (hmi j hj) c),
            hzy⟩)

private theorem stage_one_eq_atomLt {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ)
    {M : Type} [L.Structure M] (u w : Fin k → M) :
    asRel (IFP.stage (stepRel v k) 1) u w ↔ atomLt v k u w := by
  simp only [asRel, IFP.stage_one, stepRel, Set.mem_ofPred_eq, Pullback.pairTuple_left,
    Pullback.pairTuple_right, or_iff_left_iff_imp]
  rintro ⟨-, i, -, c, ⟨hnot, ⟨a, -⟩⟩, -⟩
  exact False.elim (hnot ⟨a, fun h => h, fun h => h⟩)

private theorem stage_isStrictWeakOrder {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ)
    {M : Type} [L.Structure M] [Finite M] (m : ℕ) :
    IsStrictWeakOrder (Fin k → M) (asRel (IFP.stage (stepRel v k (M := M)) m)) ∧
      (1 ≤ m → ∀ u w, atomLt v k u w → asRel (IFP.stage (stepRel v k (M := M)) m) u w) := by
  induction m with
  | zero =>
    exact ⟨swo_mk (fun _ h => h) (fun _ _ _ h => False.elim h) (fun _ _ _ h => False.elim h),
      fun h => by omega⟩
  | succ m ih =>
    cases m with
    | zero =>
      have heq : asRel (IFP.stage (stepRel v k (M := M)) 1) = atomLt v k :=
        funext fun u => funext fun w => propext (stage_one_eq_atomLt v k u w)
      rw [heq]
      exact ⟨listLexLt_isStrictWeakOrder Atom.holds (atomList v k), fun _ _ _ h => h⟩
    | succ m =>
      obtain ⟨hwo, hat⟩ := ih
      have hat' := hat (Nat.succ_pos m)
      have heq : asRel (IFP.stage (stepRel v k (M := M)) (m + 2)) =
          fun u w => asRel (IFP.stage (stepRel v k (M := M)) (m + 1)) u w ∨
            (incomp (asRel (IFP.stage (stepRel v k (M := M)) (m + 1))) u w ∧
              lexSuccLt (asRel (IFP.stage (stepRel v k (M := M)) (m + 1))) u w) := by
        funext u w; apply propext
        change Pullback.pairTuple u w ∈ IFP.stage (stepRel v k (M := M)) (m + 2) ↔ _
        rw [IFP.stage_succ (stepRel v k (M := M)) (m + 1)]
        simp only [Set.mem_union, stepRel, Set.mem_ofPred_eq, Pullback.pairTuple_left,
          Pullback.pairTuple_right]
        exact ⟨fun h => h.elim Or.inl fun h => h.elim (fun ha => Or.inl (hat' u w ha)) Or.inr,
          fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))⟩
      rw [heq]
      exact ⟨swo_refine hwo (lexSuccLt_isStrictWeakOrder hwo),
        fun _ u w ha => Or.inl (hat' u w ha)⟩

/-- On every finite structure, `ltInf` is a strict weak order. -/
theorem ltInf_isStrictWeakOrder {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ)
    {M : Type} [L.Structure M] [Finite M] :
    IsStrictWeakOrder (Fin k → M) (ltInf v k (M := M)) := by
  let _ := Fintype.ofFinite M
  have h := (stage_isStrictWeakOrder v k (M := M) (Fintype.card (Fin (k + k) → M))).1
  rwa [IFP.stage_card_eq_ifpVal] at h

/-- Canonical surjective ranking of `Fin k → M` onto `Fin q` determined by `ltInf` and `eqvInf`. -/
theorem exists_quotRank {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ)
    {M : Type} [L.Structure M] [Finite M] :
    ∃ (q : ℕ) (rank : (Fin k → M) → Fin q), Function.Surjective rank ∧
      (∀ u w, ltInf v k u w ↔ rank u < rank w) ∧
      (∀ u w, eqvInf v k u w ↔ rank u = rank w) :=
  swo_exists_rank (ltInf_isStrictWeakOrder v k (M := M))

private theorem atomLt_imp_ltInf {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ)
    {M : Type} [L.Structure M] {u w : Fin k → M} (h : atomLt v k u w) :
    ltInf v k u w :=
  IFP.stage_subset_ifpVal (stepRel v k) 1 ((stage_one_eq_atomLt v k u w).mpr h)

private theorem eqvInf_partialIsoOn {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ)
    {M : Type} [L.Structure M] {u w : Fin k → M} (h : eqvInf v k u w) :
    PartialIsoOn L Set.univ u w :=
  (incomp_atomLt_iff_partialIsoOn v k u w).mp
    ⟨fun ha => h.1 (atomLt_imp_ltInf v k ha), fun ha => h.2 (atomLt_imp_ltInf v k ha)⟩

private theorem pebbleWinsForever_symm {L : Language.{0, 0}} {k : ℕ} {M : Type} [L.Structure M]
    {x y : Fin k → M} (hxy : PebbleWinsForever L Set.univ x y) :
    PebbleWinsForever L Set.univ y x := by
  obtain ⟨I, hI, hIxy⟩ := genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.mp hxy
  refine IsGenPebbleBackAndForth.genPebbleWinsForever
    (I := fun S a b => I S b a) ⟨?_, ?_⟩ hIxy
  · exact fun hp => (hI.partialIsoOn hp).symm
  · exact fun hp j => ⟨fun a => (hI.step hp j).2 a, fun b => (hI.step hp j).1 b⟩

/-- Exact characterization: `eqvInf` coincides with infinite `k`-pebble equivalence on all
finite structures. -/
theorem eqvInf_iff_pebbleWinsForever {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ)
    {M : Type} [L.Structure M] [Finite M] (u w : Fin k → M) :
    eqvInf v k u w ↔ PebbleWinsForever L Set.univ u w := by
  classical
  have hwo := ltInf_isStrictWeakOrder v k (M := M)
  constructor
  · intro heqv
    have hfix : ∀ x y, Pullback.pairTuple x y ∈ stepRel v k (IFP.ifpVal (stepRel v k (M := M))) →
        ltInf v k x y := by
      intro x y hxy
      have hi := IFP.inflate_ifpVal (stepRel v k (M := M))
      change Pullback.pairTuple x y ∈ IFP.ifpVal (stepRel v k)
      rw [← hi]
      exact Or.inr hxy
    have hndiff {x y : Fin k → M} (hxy : eqvInf v k x y) (i : Fin k) :
        ¬ diffAt (ltInf v k) i x y := by
      intro hd
      obtain ⟨j₀, hj₀, hmin⟩ :=
        swo_exists_min swo_of_linearOrder
          (P := fun j => diffAt (ltInf v k) j x y) ⟨i, hd⟩
      rcases (diffAt_iff_succLtAt_or hwo j₀ x y).mp hj₀ with hlt | hgt
      · refine hxy.1 (hfix x y ?_)
        simp only [stepRel, Set.mem_ofPred_eq, Pullback.pairTuple_left, Pullback.pairTuple_right]
        exact Or.inr ⟨hxy, j₀, hmin, hlt⟩
      · refine hxy.2 (hfix y x ?_)
        simp only [stepRel, Set.mem_ofPred_eq, Pullback.pairTuple_left, Pullback.pairTuple_right]
        exact Or.inr ⟨swo_incomp_symm hxy, j₀, fun j hj hdj =>
          hmin j hj (by obtain ⟨c, hc⟩ := hdj; exact ⟨c, fun h => hc h.symm⟩), hgt⟩
    refine IsGenPebbleBackAndForth.genPebbleWinsForever
      (I := fun S a b => S = Set.univ ∧ eqvInf v k a b) ⟨?_, ?_⟩ ⟨rfl, heqv⟩
    · rintro S a b ⟨hS, hab⟩; exact hS ▸ eqvInf_partialIsoOn v k hab
    · rintro S x y ⟨hS, hab⟩ i
      have hnd : ∀ c, hasSucc (ltInf v k) i x c ↔ hasSucc (ltInf v k) i y c := by
        intro c; by_contra hne; exact hndiff hab i ⟨c, hne⟩
      refine ⟨fun a => ?_, fun b => ?_⟩
      · obtain ⟨d, hd⟩ := (hnd (Function.update x i a)).mp ⟨a, swo_incomp_refl hwo _⟩
        exact ⟨d, by rw [hS, Set.insert_eq_of_mem (Set.mem_univ i)],
          swo_incomp_symm hd⟩
      · obtain ⟨c, hc⟩ := (hnd (Function.update y i b)).mpr ⟨b, swo_incomp_refl hwo _⟩
        exact ⟨c, by rw [hS, Set.insert_eq_of_mem (Set.mem_univ i)], hc⟩
  · intro hp
    suffices ∀ m x y, PebbleWinsForever L Set.univ x y →
        incomp (asRel (IFP.stage (stepRel v k (M := M)) m)) x y by
      let _ := Fintype.ofFinite M
      have h := this (Fintype.card (Fin (k + k) → M)) u w hp
      rwa [IFP.stage_card_eq_ifpVal] at h
    intro m
    induction m with
    | zero => intro _ _ _; exact ⟨fun h => h, fun h => h⟩
    | succ m ih =>
      have hwo_m := (stage_isStrictWeakOrder v k (M := M) m).1
      have hstep_not {x y : Fin k → M} (hxy : PebbleWinsForever L Set.univ x y) :
          ¬ asRel (IFP.stage (stepRel v k (M := M)) (m + 1)) x y := by
        simp only [asRel, IFP.stage_succ, Set.mem_union, stepRel, Set.mem_ofPred_eq,
          Pullback.pairTuple_left, Pullback.pairTuple_right]
        rintro (hprev | hat | ⟨-, i, -, c, ⟨hnot, ⟨b, hb⟩⟩, -⟩)
        · exact (ih x y hxy).1 hprev
        · exact ((incomp_atomLt_iff_partialIsoOn v k x y).mpr
            (hxy.genPebbleWins 0).partialIsoOn).1 hat
        · obtain ⟨I, hI, hIxy⟩ := genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.mp hxy
          obtain ⟨a, ha⟩ := (hI.step hIxy i).2 b
          have hpw : PebbleWinsForever L Set.univ (Function.update x i a) (Function.update y i b) :=
            hI.genPebbleWinsForever (by rwa [Set.insert_eq_of_mem (Set.mem_univ i)] at ha)
          exact hnot ⟨a, swo_incomp_trans hwo_m (ih _ _ hpw) hb⟩
      exact fun _ _ hxy => ⟨hstep_not hxy, hstep_not (pebbleWinsForever_symm hxy)⟩

/-- Every tuple reindexing `σ : Fin k → Fin k` (not necessarily injective) preserves infinite
`k`-pebble equivalence on `Set.univ`. -/
theorem pebbleWinsForever_comp {L : Language.{0, 0}} {k : ℕ} {M : Type} [L.Structure M]
    {u w : Fin k → M} (h : PebbleWinsForever L Set.univ u w) (σ : Fin k → Fin k) :
    PebbleWinsForever L Set.univ (u ∘ σ) (w ∘ σ) := by
  classical
  let J : Set (Fin k) → (Fin k → M) → (Fin k → M) → Prop := fun _ a b =>
    ∃ (x y : Fin k → M) (τ : Fin k → Fin k),
      PebbleWinsForever L Set.univ x y ∧ a = x ∘ τ ∧ b = y ∘ τ
  have hupd_miss {z : Fin k → M} {τ : Fin k → Fin k} {i r : Fin k}
      (hr : ∀ j, τ j ≠ r) (e : M) :
      Function.update (z ∘ τ) i e = Function.update z r e ∘ Function.update τ i r := by
    funext j; by_cases hji : j = i
    · subst hji; simp only [Function.comp_apply, Function.update_self]
    · simp only [Function.comp_apply, Function.update_of_ne hji, Function.update_of_ne (hr j)]
  have hupd_hit {z : Fin k → M} {τ : Fin k → Fin k} {i : Fin k}
      (huniq : ¬ ∃ j, j ≠ i ∧ τ j = τ i) (e : M) :
      Function.update (z ∘ τ) i e = Function.update z (τ i) e ∘ τ := by
    funext j; by_cases hji : j = i
    · subst hji; simp only [Function.comp_apply, Function.update_self]
    · simp only [Function.comp_apply, Function.update_of_ne hji,
        Function.update_of_ne (fun heq => huniq ⟨j, hji, heq⟩)]
  have hstep : ∀ {x y : Fin k → M} (τ : Fin k → Fin k),
      PebbleWinsForever L Set.univ x y →
      ∀ (i : Fin k) (c : M), ∃ d : M,
        J (insert i Set.univ) (Function.update (x ∘ τ) i c) (Function.update (y ∘ τ) i d) := by
    intro x y τ hxy i c
    obtain ⟨I, hI, hIxy⟩ := genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.mp hxy
    by_cases hdup : ∃ j : Fin k, j ≠ i ∧ τ j = τ i
    · have hnotinj : ¬ Function.Injective τ := fun hinj => by
        obtain ⟨j, hji, heq⟩ := hdup; exact hji (hinj heq)
      have hnotsurj : ¬ Function.Surjective τ := fun hsurj =>
        hnotinj (Finite.injective_iff_surjective.mpr hsurj)
      simp only [Function.Surjective, not_forall, not_exists] at hnotsurj
      obtain ⟨r, hr⟩ := hnotsurj
      obtain ⟨d, hd⟩ := (hI.step hIxy r).1 c
      exact ⟨d, Function.update x r c, Function.update y r d, Function.update τ i r,
        hI.genPebbleWinsForever (by rwa [Set.insert_eq_of_mem (Set.mem_univ r)] at hd),
        hupd_miss hr c, hupd_miss hr d⟩
    · obtain ⟨d, hd⟩ := (hI.step hIxy (τ i)).1 c
      exact ⟨d, Function.update x (τ i) c, Function.update y (τ i) d, τ,
        hI.genPebbleWinsForever (by rwa [Set.insert_eq_of_mem (Set.mem_univ (τ i))] at hd),
        hupd_hit hdup c, hupd_hit hdup d⟩
  refine IsGenPebbleBackAndForth.genPebbleWinsForever (I := J) ⟨?_, ?_⟩ ⟨u, w, σ, h, rfl, rfl⟩
  · rintro S _ _ ⟨x, y, τ, hxy, rfl, rfl⟩
    have hp := (hxy.genPebbleWins 0).partialIsoOn
    exact ⟨fun i _ j _ => hp.eq_iff (τ i) trivial (τ j) trivial,
      fun R f _ => hp.relMap_iff R (τ ∘ f) fun _ => trivial⟩
  · rintro S _ _ ⟨x, y, τ, hxy, rfl, rfl⟩ i
    refine ⟨fun c => hstep τ hxy i c, fun d => ?_⟩
    obtain ⟨c, x', y', τ', h', h1, h2⟩ := hstep τ (pebbleWinsForever_symm hxy) i d
    exact ⟨c, y', x', τ', pebbleWinsForever_symm h', h2, h1⟩

/-! ### Part 3: Uniform `FO(LFP)` definability of `ltInf` via Gurevich–Shelah -/

section DefLtInf

private structure StrIdx (L : Language.{0, 0}) : Type 1 where
  Carrier : Type
  inst : L.Structure Carrier

private instance {L : Language.{0, 0}} (s : StrIdx L) : L.Structure s.Carrier := s.inst

private abbrev StepIdx (L : Language.{0, 0}) (k : ℕ) : Type 1 :=
  (s : StrIdx L) × Set (Fin (k + k) → s.Carrier)

private abbrev StepDef {L : Language.{0, 0}} {k : ℕ} {α : Type}
    (P : ∀ j : StepIdx L k, (α → j.1.Carrier) → Prop) : Prop :=
  Operator.Definable (L := L) IFP.policy (fun j : StepIdx L k => j.1.Carrier)
    (fun _ => IFP.interpretation) (fun j => ScopedEnv.cons j.2 ScopedEnv.empty) P

private theorem stepDef_atom {L : Language.{0, 0}} {v : Vocabulary L} {k : ℕ} {α : Type}
    (a : Atom v k) (u : Fin k → α) :
    StepDef (L := L) (k := k) (fun _ env => a.holds (env ∘ u)) := by
  cases a with
  | eq i j => exact Operator.Definable.var_eq (u i) (u j)
  | rel s f =>
    exact (Operator.Definable.relation_vars (v.symbol s).2 (u ∘ f)).congr fun _ _ => Iff.rfl

private theorem stepDef_listLexLt {L : Language.{0, 0}} {v : Vocabulary L} {k : ℕ} {α : Type}
    (l : List (Atom v k)) (u w : Fin k → α) :
    StepDef (L := L) (k := k) (fun _ env => listLexLt Atom.holds l (env ∘ u) (env ∘ w)) := by
  induction l with
  | nil => exact Operator.Definable.falsity
  | cons a bs ih =>
    have hu := stepDef_atom (L := L) (k := k) a u
    have hw := stepDef_atom (L := L) (k := k) a w
    have hiff := (hu.imp hw).conj (hw.imp hu)
    exact ((hu.neg.conj hw).disj (hiff.conj ih)).congr fun _ _ => by
      simp only [listLexLt, iff_iff_implies_and_implies]

private theorem stepDef_lt {L : Language.{0, 0}} {k : ℕ} {α : Type} (u w : Fin k → α) :
    StepDef (L := L) (k := k) (fun j env => asRel j.2 (env ∘ u) (env ∘ w)) :=
  (Operator.Definable.rel_vars .here (Pullback.pairTuple u w)).congr fun j env => by
    have hc : env ∘ Pullback.pairTuple u w = Pullback.pairTuple (env ∘ u) (env ∘ w) := by
      funext p
      refine Fin.addCases (fun i => ?_) (fun i => ?_) p
      · simp only [Function.comp_apply, Pullback.pairTuple_left]
      · simp only [Function.comp_apply, Pullback.pairTuple_right]
    change env ∘ Pullback.pairTuple u w ∈ j.2 ↔ Pullback.pairTuple (env ∘ u) (env ∘ w) ∈ j.2
    rw [hc]

private theorem stepDef_incomp {L : Language.{0, 0}} {k : ℕ} {α : Type} (u w : Fin k → α) :
    StepDef (L := L) (k := k) (fun j env => incomp (asRel j.2) (env ∘ u) (env ∘ w)) :=
  (stepDef_lt u w).neg.conj (stepDef_lt w u).neg

private theorem stepDef_hasSucc {L : Language.{0, 0}} {k : ℕ} {α : Type}
    (i : Fin k) (u c : Fin k → α) :
    StepDef (L := L) (k := k) (fun j env => hasSucc (asRel j.2) i (env ∘ u) (env ∘ c)) := by
  refine Operator.Definable.ex ?_
  refine (stepDef_incomp (Function.update (fun t => some (u t)) i none)
    (fun t => some (c t))).congr fun _ env => ?_
  have h1 : env ∘ Function.update (fun t => some (u t)) i none =
      Function.update (fun t => env (some (u t))) i (env none) := by
    funext t
    by_cases ht : t = i
    · subst ht; simp only [Function.comp_apply, Function.update_self]
    · simp only [Function.comp_apply, Function.update_of_ne ht]
  rw [h1]; rfl

private theorem stepDef_diffAt {L : Language.{0, 0}} {k : ℕ} {α : Type}
    (i : Fin k) (u w : Fin k → α) :
    StepDef (L := L) (k := k) (fun j env => diffAt (asRel j.2) i (env ∘ u) (env ∘ w)) := by
  refine Operator.Definable.exs ?_
  have hu := stepDef_hasSucc (L := L) i (fun t => Sum.inl (u t)) Sum.inr
  have hw := stepDef_hasSucc (L := L) i (fun t => Sum.inl (w t)) Sum.inr
  exact ((hu.imp hw).conj (hw.imp hu)).neg.congr fun _ _ => by
    simp only [← iff_iff_implies_and_implies]; rfl

private theorem stepDef_succLtAt {L : Language.{0, 0}} {k : ℕ} {α : Type}
    (i : Fin k) (u w : Fin k → α) :
    StepDef (L := L) (k := k) (fun j env => succLtAt (asRel j.2) i (env ∘ u) (env ∘ w)) := by
  refine Operator.Definable.exs ?_
  have huc := stepDef_hasSucc (L := L) i (fun t => Sum.inl (u t)) Sum.inr
  have hwc := stepDef_hasSucc (L := L) i (fun t => Sum.inl (w t)) Sum.inr
  have hall : StepDef (L := L) (k := k) (fun j (env : α ⊕ Fin k → j.1.Carrier) =>
      ∀ d : Fin k → j.1.Carrier, asRel j.2 d (env ∘ Sum.inr) →
        (hasSucc (asRel j.2) i (env ∘ Sum.inl ∘ u) d ↔
         hasSucc (asRel j.2) i (env ∘ Sum.inl ∘ w) d)) := by
    let hlt := stepDef_lt (L := L) (Sum.inr : Fin k → (α ⊕ Fin k) ⊕ Fin k)
      (fun t => Sum.inl (Sum.inr t))
    let hud := stepDef_hasSucc (L := L) i
      (fun t => (Sum.inl (Sum.inl (u t)) : (α ⊕ Fin k) ⊕ Fin k)) Sum.inr
    let hwd := stepDef_hasSucc (L := L) i
      (fun t => (Sum.inl (Sum.inl (w t)) : (α ⊕ Fin k) ⊕ Fin k)) Sum.inr
    have hinner := (hlt.imp ((hud.imp hwd).conj (hwd.imp hud))).neg
    have hex : StepDef (L := L) (k := k) (fun j (env : α ⊕ Fin k → j.1.Carrier) =>
        ∃ d : Fin k → j.1.Carrier, ¬ (asRel j.2 d (env ∘ Sum.inr) →
          (hasSucc (asRel j.2) i (env ∘ Sum.inl ∘ u) d ↔
           hasSucc (asRel j.2) i (env ∘ Sum.inl ∘ w) d))) :=
      Operator.Definable.exs (hinner.congr fun _ _ => by
        simp only [← iff_iff_implies_and_implies]; rfl)
    exact hex.neg.congr fun _ _ => by simp only [not_exists, not_not]
  exact ((huc.neg.conj hwc).conj hall).congr fun _ _ => Iff.rfl

private theorem stepDef_lexSuccLt {L : Language.{0, 0}} {k : ℕ} {α : Type} (u w : Fin k → α) :
    StepDef (L := L) (k := k) (fun j env => lexSuccLt (asRel j.2) (env ∘ u) (env ∘ w)) := by
  have hbranch (i : Fin k) :
      StepDef (L := L) (k := k) (fun j env =>
        (∀ j' : Fin k, j' < i → ¬ diffAt (asRel j.2) j' (env ∘ u) (env ∘ w)) ∧
          succLtAt (asRel j.2) i (env ∘ u) (env ∘ w)) := by
    have hpre : StepDef (L := L) (k := k) (fun j env =>
        ∀ j' ∈ (List.finRange k).filter (fun j' => decide (j' < i)),
          ¬ diffAt (asRel j.2) j' (env ∘ u) (env ∘ w)) :=
      Operator.Definable.forall_mem _ fun j' _ => (stepDef_diffAt j' u w).neg
    exact (hpre.congr fun _ _ => by
      simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]).conj
      (stepDef_succLtAt i u w)
  refine (Operator.Definable.forall_mem (List.finRange k) fun i _ => (hbranch i).neg).neg.congr
    fun _ _ => by simp only [lexSuccLt, List.mem_finRange, true_implies, not_forall, not_not]

/-- **Gurevich–Shelah compilation of `ltInf`**: for every finite relational vocabulary `v` and
tuple width `k`, there exists a single checked positive `FO(LFP)` formula defining `ltInf v k`
uniformly across every `L`-structure `M : Type`. -/
theorem exists_lfp_ltInf {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) :
    ∃ ltF : LFP.Formula L [] (Fin k ⊕ Fin k),
      ∀ {M : Type} [L.Structure M] (u w : Fin k → M),
        ltF.Realize ScopedEnv.empty (Sum.elim u w) ↔ ltInf v k u w := by
  have hbody : StepDef (L := L) (k := k) (α := (Fin k ⊕ Fin k) ⊕ Fin (k + k))
      (fun j env => (env ∘ Sum.inr) ∈ stepRel v k j.2) := by
    let u : Fin k → (Fin k ⊕ Fin k) ⊕ Fin (k + k) := fun i => .inr (Fin.castAdd k i)
    let w : Fin k → (Fin k ⊕ Fin k) ⊕ Fin (k + k) := fun i => .inr (Fin.natAdd k i)
    exact ((stepDef_listLexLt (atomList v k) u w).disj
      ((stepDef_incomp u w).conj (stepDef_lexSuccLt u w))).congr fun _ _ => Iff.rfl
  obtain ⟨φ, -, hφ⟩ := IFP.definable_ifp (L := L) (N := StrIdx.Carrier)
    (ρ := fun _ => ScopedEnv.empty) (α := Fin k ⊕ Fin k)
    (fun s _ => stepRel v k (M := s.Carrier))
    (Pullback.pairTuple (fun i => .var (.inl i)) (fun i => .var (.inr i)))
    hbody
  refine ⟨IFP.toLFP φ, fun {M} inst u w => ?_⟩
  rw [IFP.realize_toLFP, hφ ⟨M, inst⟩ (Sum.elim u w)]
  dsimp only
  rw [Pullback.realize_pairTuple]
  simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  rfl

end DefLtInf

/-! ### Part 4: The canonical quotient language `quotLang`, structure, and pullback formulas -/

/-- Relations of the canonical `k`-pebble quotient structure `I_k(M)`. -/
inductive QuotRel {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) : ℕ → Type
  /-- Unary predicate asserting that a `k`-pebble class satisfies atomic formula `a`. -/
  | atom : Atom v k → QuotRel v k 1
  /-- Binary relation connecting `[u]` to `[Function.update u i a]`. -/
  | move : Fin k → QuotRel v k 2
  /-- Binary functional relation connecting `[u]` to `[u ∘ σ]`. -/
  | sub : (Fin k → Fin k) → QuotRel v k 2

/-- Relational language of the canonical `k`-pebble quotient structure `I_k(M)`. -/
@[expose] def quotLang {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) : Language.{0, 0} where
  Functions _ := PEmpty
  Relations := QuotRel v k

instance {L : Language.{0, 0}} (v : Vocabulary L) (k : ℕ) : (quotLang v k).IsRelational :=
  fun _ => ⟨PEmpty.elim⟩

/-- Canonical quotient structure on `Fin q` induced by `rank : (Fin k → M) → Fin q`. -/
@[instance_reducible]
def quotStructure {L : Language.{0, 0}} (v : Vocabulary L) {k q : ℕ} {M : Type} [L.Structure M]
    (rank : (Fin k → M) → Fin q) : (quotLang v k).Structure (Fin q) where
  funMap f _ := PEmpty.elim f
  RelMap r x := match r with
    | .atom a => ∃ u : Fin k → M, rank u = x 0 ∧ a.holds u
    | .move i => ∃ (u : Fin k → M) (a : M), rank u = x 0 ∧ rank (Function.update u i a) = x 1
    | .sub σ => ∃ u : Fin k → M, rank u = x 0 ∧ rank (u ∘ σ) = x 1

/-- Whenever `2 ≤ k` and `M` has at least two distinct elements, the quotient size satisfies
`2 ≤ q` (tuples `(a, a, …)` and `(a, b, …)` differ on equality of coordinates `0` and `1`). -/
theorem two_le_quotSize {L : Language.{0, 0}} {v : Vocabulary L} {k q : ℕ} {M : Type}
    [L.Structure M] (hk : 2 ≤ k) {a b : M} (hab : a ≠ b)
    {rank : (Fin k → M) → Fin q}
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w) : 2 ≤ q := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let u₁ : Fin k → M := fun _ => a
  let u₂ : Fin k → M := Function.update u₁ i1 b
  have hne : rank u₁ ≠ rank u₂ := by
    intro heq
    have hp := eqvInf_partialIsoOn v k ((heqv u₁ u₂).mpr heq)
    have h12 := (hp.eq_iff i0 trivial i1 trivial).mp rfl
    have hi01 : i0 ≠ i1 := by
      intro h; have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
    exact hab (by update_simp [u₂, u₁] using h12)
  have hlt1 := (rank u₁).isLt
  have hlt2 := (rank u₂).isLt
  have hval : (rank u₁).val ≠ (rank u₂).val := fun hv => hne (Fin.ext hv)
  omega

private theorem quotRel_atom_iff {L : Language.{0, 0}} {v : Vocabulary L} {k q : ℕ} {M : Type}
    [L.Structure M] {rank : (Fin k → M) → Fin q}
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w) (a : Atom v k) (u : Fin k → M) :
    (quotStructure v rank).RelMap (.atom a) ![rank u] ↔ a.holds u := by
  constructor
  · rintro ⟨w, hw, ha⟩
    have hp := eqvInf_partialIsoOn v k ((heqv w u).mpr hw)
    cases a with
    | eq i j => exact (hp.eq_iff i trivial j trivial).mp ha
    | rel s f => exact (hp.relMap_iff (v.symbol s).2 f fun _ => trivial).mp ha
  · intro ha
    exact ⟨u, rfl, ha⟩

private theorem quotRel_move_iff {L : Language.{0, 0}} {v : Vocabulary L} {k q : ℕ} {M : Type}
    [L.Structure M] [Finite M] {rank : (Fin k → M) → Fin q}
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w) (i : Fin k) (u : Fin k → M) (c : Fin q) :
    (quotStructure v rank).RelMap (.move i) ![rank u, c] ↔
      ∃ a : M, rank (Function.update u i a) = c := by
  constructor
  · rintro ⟨w, a, hw, hwa⟩
    have hpw := (eqvInf_iff_pebbleWinsForever v k w u).mp ((heqv w u).mpr hw)
    obtain ⟨I, hI, hIwu⟩ := genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.mp hpw
    obtain ⟨b, hb⟩ := (hI.step hIwu i).1 a
    have hpw' : PebbleWinsForever L Set.univ (Function.update w i a) (Function.update u i b) :=
      hI.genPebbleWinsForever (by rwa [Set.insert_eq_of_mem (Set.mem_univ i)] at hb)
    have hr := (heqv _ _).mp ((eqvInf_iff_pebbleWinsForever v k _ _).mpr hpw')
    exact ⟨b, hr.symm.trans hwa⟩
  · rintro ⟨a, ha⟩
    exact ⟨u, a, rfl, ha⟩

private theorem quotRel_sub_iff {L : Language.{0, 0}} {v : Vocabulary L} {k q : ℕ} {M : Type}
    [L.Structure M] [Finite M] {rank : (Fin k → M) → Fin q}
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w) (σ : Fin k → Fin k)
    (u : Fin k → M) (c : Fin q) :
    (quotStructure v rank).RelMap (.sub σ) ![rank u, c] ↔ rank (u ∘ σ) = c := by
  constructor
  · rintro ⟨w, hw, hwσ⟩
    have hpw := (eqvInf_iff_pebbleWinsForever v k w u).mp ((heqv w u).mpr hw)
    have hcomp := pebbleWinsForever_comp hpw σ
    have hr := (heqv _ _).mp ((eqvInf_iff_pebbleWinsForever v k _ _).mpr hcomp)
    exact hr.symm.trans hwσ
  · intro h
    exact ⟨u, rfl, h⟩

/-- Closed checked `FO(LFP)` formulas defining every relation of `quotLang v k` on `k`-tuples. -/
def quotRelF {L : Language.{0, 0}} (v : Vocabulary L) {k : ℕ}
    (ltF : LFP.Formula L [] (Fin k ⊕ Fin k)) :
    {r : ℕ} → (quotLang v k).Relations r → LFP.Formula L [] (Fin r × Fin k)
  | _, .atom (.eq i j) =>
    ⟨.ofFO ((Term.var (0, i)).equal (.var (0, j))), rfl⟩
  | _, .atom (.rel s f) =>
    ⟨.ofFO ((v.symbol s).2.formula fun t => .var (0, f t)), rfl⟩
  | _, .move i =>
    ⟨.ex ((Pullback.eqvF ltF).val.relabel
        (Sum.elim (Function.update (fun j => some (0, j)) i none) (fun j => some (1, j)))), by
      simp only [Operator.Formula.wellFormed, Operator.Formula.wellFormed_relabel,
        (Pullback.eqvF ltF).property]⟩
  | _, .sub σ =>
    ⟨(Pullback.eqvF ltF).val.relabel (Sum.elim (fun j => (0, σ j)) (fun j => (1, j))), by
      simp only [Operator.Formula.wellFormed_relabel, (Pullback.eqvF ltF).property]⟩

private theorem vec2_eq {β : Type*} (f : Fin 2 → β) : f = ![f 0, f 1] :=
  funext fun i => Fin.cases rfl (fun l => Fin.cases rfl (fun z => z.elim0) l) i

/-- Semantic correctness of `quotRelF` for `Pullback.realize_onLFPSentence`. -/
theorem realize_quotRelF {L : Language.{0, 0}} {v : Vocabulary L} {k q : ℕ} {M : Type}
    [L.Structure M] [Finite M] {ltF : LFP.Formula L [] (Fin k ⊕ Fin k)}
    {rank : (Fin k → M) → Fin q}
    (hr : Pullback.RankSpec ltF rank)
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w)
    {r : ℕ} (R : (quotLang v k).Relations r) (env : Fin r × Fin k → M) :
    (quotRelF v ltF R).Realize ScopedEnv.empty env ↔
      (quotStructure v rank).RelMap R (fun i => rank (fun j => env (i, j))) := by
  cases R with
  | atom a =>
    rw [(funext fun i => Fin.cases rfl (fun l => l.elim0) i :
      (fun i : Fin 1 => rank (fun j => env (i, j))) = ![rank (fun j => env (0, j))]),
      quotRel_atom_iff heqv]
    cases a with
    | eq i j =>
      simp only [quotRelF, LFP.Formula.Realize, Operator.Formula.realize_ofFO, Atom.holds,
        FirstOrder.Language.Formula.realize_equal, Term.realize_var]
    | rel s f =>
      simp only [quotRelF, LFP.Formula.Realize, Operator.Formula.realize_ofFO, Atom.holds,
        FirstOrder.Language.Relations.formula, FirstOrder.Language.Relations.boundedFormula,
        FirstOrder.Language.Formula.Realize]
      change Structure.RelMap (v.symbol s).2
          (fun t => ((Term.var (0, f t) : L.Term (Fin 1 × Fin k)).relabel Sum.inl).realize
            (Sum.elim env default)) ↔ _
      simp only [Term.realize_relabel, Sum.elim_comp_inl, Term.realize_var]
      rfl
  | move i =>
    rw [vec2_eq (fun t : Fin 2 => rank (fun j => env (t, j))), quotRel_move_iff heqv]
    simp only [quotRelF, LFP.Formula.Realize, Operator.Formula.realize_ex,
      Operator.Formula.realize_relabel]
    refine exists_congr fun a => ?_
    have he : ((fun y => Option.elim y a env) ∘
        Sum.elim (Function.update (fun j => some (0, j)) i none) (fun j => some (1, j))) =
        Sum.elim (Function.update (fun j => env (0, j)) i a) (fun j => env (1, j)) := by
      funext x; cases x with
      | inl j =>
        by_cases hj : j = i
        · subst hj
          simp only [Function.comp_apply, Sum.elim_inl, Function.update_self, Option.elim_none]
        · simp only [Function.comp_apply, Sum.elim_inl, Function.update_of_ne hj, Option.elim_some]
      | inr j => rfl
    rw [he]
    exact Pullback.realize_eqvF hr (Function.update (fun j => env (0, j)) i a)
      (fun j => env (1, j))
  | sub σ =>
    rw [vec2_eq (fun t : Fin 2 => rank (fun j => env (t, j))), quotRel_sub_iff heqv]
    simp only [quotRelF, LFP.Formula.Realize, Operator.Formula.realize_relabel]
    have he : (env ∘ Sum.elim (fun j => (0, σ j)) (fun j => (1, j))) =
        Sum.elim ((fun j => env (0, j)) ∘ σ) (fun j => env (1, j)) :=
      funext fun | .inl _ => rfl | .inr _ => rfl
    rw [he]
    exact Pullback.realize_eqvF hr ((fun j => env (0, j)) ∘ σ) (fun j => env (1, j))

/-! ### Part 5: Translating unordered `FO(PFP)` sentences onto `I_k(M)` -/

section TranslatePFP

private def relTermVar {L : Language.{0, 0}} [L.IsRelational] {α : Type} : L.Term α → α
  | .var x => x
  | .func f _ => isEmptyElim f

private theorem realize_relTermVar {L : Language.{0, 0}} [L.IsRelational] {α M : Type}
    [L.Structure M] (v : α → M) (t : L.Term α) : t.realize v = v (relTermVar t) := by
  cases t with
  | var _ => rfl
  | func f _ => exact isEmptyElim f

/-- Maximum quantifier nesting depth inside a `BoundedFormula`. -/
private def bFormDepth {L : Language.{0, 0}} {α : Type} : {n : ℕ} → L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (bFormDepth φ) (bFormDepth ψ)
  | _, .all φ => 1 + bFormDepth φ

/-- Maximum number of simultaneously bound first-order variables in a `PFP.Formula`. -/
def pfpDepth {L : Language.{0, 0}} : {Γ : List ℕ} → {α : Type} → PFP.Formula L Γ α → ℕ
  | _, _, .ofFO φ => bFormDepth φ
  | _, _, .rel _ _ => 0
  | _, _, .neg φ => pfpDepth φ
  | _, _, .conj φ ψ => max (pfpDepth φ) (pfpDepth ψ)
  | _, _, .ex φ => 1 + pfpDepth φ
  | _, _, .op r body _ => r + pfpDepth (body 0)

/-- Collapse every relation arity in a context to `1` (unary sets of `k`-pebble classes). -/
private def toUnary : {Γ : List ℕ} → {r : ℕ} →
    Operator.RelVar Γ r → Operator.RelVar (Γ.map fun _ => 1) 1
  | _, _, .here => .here
  | _, _, .there b => .there (toUnary b)

/-- Splice `args : Fin r → β` into slots `d .. d + r - 1` of `base : Fin k → β`. -/
private def spliceTuple {β : Type*} {k r : ℕ} (d : ℕ) (base : Fin k → β) (args : Fin r → β) :
    Fin k → β := fun i =>
  if _ : i.val < d then base i
  else if h : i.val < d + r then args ⟨i.val - d, by omega⟩
  else base i

private theorem spliceTuple_lt {β : Type*} {k d r : ℕ} (base : Fin k → β) (args : Fin r → β)
    {i : Fin k} (hi : i.val < d) : spliceTuple d base args i = base i := by
  simp only [spliceTuple, hi, ↓reduceDIte]

private theorem spliceTuple_arg {β : Type*} {k d r : ℕ} (hdr : d + r ≤ k) (base : Fin k → β)
    (args : Fin r → β) (j : Fin r) :
    spliceTuple d base args ⟨d + j.val, by omega⟩ = args j := by
  have h1 : ¬ d + j.val < d := by omega
  have h2 : d + j.val < d + r := by omega
  simp only [spliceTuple, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Reindex a `k`-tuple keeping slots `< d` fixed and placing `args` in slots `d .. d + r - 1`. -/
private abbrev subMap {k : ℕ} (d r : ℕ) (args : Fin r → Fin k) : Fin k → Fin k :=
  spliceTuple d id args

private theorem realize_qRel₁ {L : Language.{0, 0}} {N α : Type} [L.Structure N]
    (R : L.Relations 1) (t : L.Term α) (env : α → N) :
    (Relations.formula₁ R t).Realize env ↔ Structure.RelMap R ![t.realize env] := by
  simp only [Relations.formula₁, Relations.formula, Relations.boundedFormula,
    FirstOrder.Language.Formula.Realize, BoundedFormula.Realize, Term.realize_relabel,
    Sum.elim_comp_inl]
  exact iff_of_eq (congrArg (Structure.RelMap R)
    (funext fun i => Fin.cases rfl (fun l => l.elim0) i))

private theorem realize_qRel₂ {L : Language.{0, 0}} {N α : Type} [L.Structure N]
    (R : L.Relations 2) (t₁ t₂ : L.Term α) (env : α → N) :
    (Relations.formula₂ R t₁ t₂).Realize env ↔
      Structure.RelMap R ![t₁.realize env, t₂.realize env] := by
  simp only [Relations.formula₂, Relations.formula, Relations.boundedFormula,
    FirstOrder.Language.Formula.Realize, BoundedFormula.Realize, Term.realize_relabel,
    Sum.elim_comp_inl]
  exact iff_of_eq (congrArg (Structure.RelMap R) (vec2_eq _))

private def exSub {L : Language.{0, 0}} (v : Vocabulary L) {k : ℕ} {Γ : List ℕ}
    (σ : Fin k → Fin k) (ψ : PFP.Formula (quotLang v k) Γ (Option Unit)) :
    PFP.Formula (quotLang v k) Γ Unit :=
  .ex (.conj (.ofFO (Relations.formula₂ (.sub σ) (.var (some ())) (.var none))) ψ)

private theorem realize_exSub {L : Language.{0, 0}} {v : Vocabulary L} {k q : ℕ} {M : Type}
    [L.Structure M] [Finite M] {rank : (Fin k → M) → Fin q}
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w) {Γ : List ℕ}
    (ρQ : Operator.RelEnv Γ (Fin q)) (σ : Fin k → Fin k)
    (ψ : PFP.Formula (quotLang v k) Γ (Option Unit)) (u : Fin k → M) :
    letI := quotStructure v rank
    (exSub v σ ψ).Realize PFP.interpretation ρQ (fun _ => rank u) ↔
      ψ.Realize PFP.interpretation ρQ (Option.elim · (rank (u ∘ σ)) fun _ => rank u) := by
  let _ := quotStructure v rank
  simp only [exSub, Operator.Formula.realize_ex, Operator.Formula.realize_conj,
    Operator.Formula.realize_ofFO]
  have hsub (c : Fin q) :
      (Relations.formula₂ (L := quotLang v k) (.sub σ) (.var (some ())) (.var none)).Realize
        (Option.elim · c fun _ => rank u) ↔ rank (u ∘ σ) = c :=
    (realize_qRel₂ _ _ _ _).trans (quotRel_sub_iff (v := v) heqv σ u c)
  simp only [hsub]
  exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩

/-- Formula expressing that `c₁` is reachable from `c₀` by updating only the last `t` pebble
coordinates (`k - t, …, k - 1`), fixing coordinates `< k - t`. -/
private def reachFrom {L : Language.{0, 0}} (v : Vocabulary L) {k : ℕ} {Γ : List ℕ} :
    (t : ℕ) → t ≤ k → PFP.Formula (quotLang v k) Γ (Fin 2)
  | 0, _ => .ofFO ((Term.var 0).equal (.var 1))
  | t + 1, ht =>
    let idx : Fin k := ⟨k - (t + 1), by omega⟩
    .ex (.conj
      (.ofFO (Relations.formula₂ (.move idx) (.var (some 0)) (.var none)))
      ((reachFrom v t (by omega)).relabel ![none, some 1]))

private theorem realize_reachFrom {L : Language.{0, 0}} {v : Vocabulary L} {k q : ℕ} {M : Type}
    [L.Structure M] [Finite M] {rank : (Fin k → M) → Fin q}
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w) {Γ : List ℕ}
    (ρ : Operator.RelEnv Γ (Fin q)) :
    ∀ (t : ℕ) (ht : t ≤ k) (u : Fin k → M) (c : Fin q),
      letI := quotStructure v rank
      (reachFrom v t ht).Realize PFP.interpretation ρ ![rank u, c] ↔
        ∃ u' : Fin k → M, (∀ i : Fin k, i.val < k - t → u' i = u i) ∧ rank u' = c
  | 0, _, u, c => by
    let _ := quotStructure v rank
    simp only [reachFrom, Operator.Formula.realize_ofFO, Nat.sub_zero]
    have heq : ((Term.var (0 : Fin 2)).equal (.var 1)).Realize (L := quotLang v k) ![rank u, c] ↔
        rank u = c := by
      simp only [FirstOrder.Language.Formula.realize_equal, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [heq]
    exact ⟨fun h => ⟨u, fun _ _ => rfl, h⟩,
      fun ⟨u', hu', hr⟩ => by rw [show u = u' from funext fun i => (hu' i i.isLt).symm, hr]⟩
  | t + 1, ht, u, c => by
    let _ := quotStructure v rank
    let idx : Fin k := ⟨k - (t + 1), by omega⟩
    simp only [reachFrom, Operator.Formula.realize_ex, Operator.Formula.realize_conj,
      Operator.Formula.realize_ofFO, Operator.Formula.realize_relabel]
    have hrel (c₁ : Fin q) :
        (Relations.formula₂ (L := quotLang v k) (.move idx) (.var (some 0)) (.var none)).Realize
          (Option.elim · c₁ ![rank u, c]) ↔
          ∃ a : M, rank (Function.update u idx a) = c₁ :=
      (realize_qRel₂ _ _ _ _).trans (quotRel_move_iff (v := v) heqv idx u c₁)
    have hrec (c₁ : Fin q) :
        ((fun y => Option.elim y c₁ ![rank u, c]) ∘ ![none, some 1]) = ![c₁, c] := vec2_eq _
    constructor
    · rintro ⟨c₁, hmv, hrest⟩
      obtain ⟨a, rfl⟩ := (hrel c₁).mp hmv
      rw [hrec] at hrest
      obtain ⟨u', hu', hr⟩ := (realize_reachFrom heqv ρ t (by omega) _ c).mp hrest
      refine ⟨u', fun i hi => ?_, hr⟩
      have hi' : i.val < k - t := by omega
      have hne : i ≠ idx := by intro heq; rw [heq] at hi; dsimp only [idx] at hi; omega
      simpa only [Function.update_of_ne hne] using hu' i hi'
    · rintro ⟨u', hu', hr⟩
      refine ⟨rank (Function.update u idx (u' idx)), (hrel _).mpr ⟨u' idx, rfl⟩, ?_⟩
      rw [hrec]
      refine (realize_reachFrom heqv ρ t (by omega) _ c).mpr ⟨u', fun i hi => ?_, hr⟩
      by_cases hix : i = idx
      · subst hix; simp only [Function.update_self]
      · have hilt : i.val < k - (t + 1) := by
          have : i.val ≠ idx.val := fun hv => hix (Fin.ext hv)
          dsimp only [idx] at this; omega
        update_simp using hu' i hilt

/-- Translate a `BoundedFormula` over `L` to a single-variable `PFP.Formula` over `quotLang v k`. -/
private def transBForm {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L) {k : ℕ}
    {Γ : List ℕ} {α : Type} :
    {n : ℕ} → (m : ℕ) → (env : α → Fin k) → (φ : L.BoundedFormula α n) →
      m + n + bFormDepth φ ≤ k →
      PFP.Formula (quotLang v k) Γ Unit
  | _, _, _, .falsum, _ => .ofFO ⊥
  | n, m, env, .equal s t, hmn =>
    let idx : α ⊕ Fin n → Fin k := Sum.elim env fun j => ⟨m + j.val, by omega⟩
    .ofFO (Relations.formula₁ (.atom (.eq (idx (relTermVar s)) (idx (relTermVar t)))) (.var ()))
  | n, m, env, .rel R ts, hmn =>
    let idx : α ⊕ Fin n → Fin k := Sum.elim env fun j => ⟨m + j.val, by omega⟩
    let sym : Fin v.count := v.symbol.symm ⟨_, R⟩
    have har : v.arity sym = _ := congrArg Sigma.fst (v.symbol.apply_symm_apply ⟨_, R⟩)
    let f : Fin (v.arity sym) → Fin k := fun j => idx (relTermVar (ts (Fin.cast har j)))
    .ofFO (Relations.formula₁ (.atom (.rel sym f)) (.var ()))
  | _, m, env, .imp φ ψ, hmn =>
    have h1 : m + _ + bFormDepth φ ≤ k := by
      simp only [bFormDepth] at hmn; exact le_trans (Nat.add_le_add_left (le_max_left _ _) _) hmn
    have h2 : m + _ + bFormDepth ψ ≤ k := by
      simp only [bFormDepth] at hmn; exact le_trans (Nat.add_le_add_left (le_max_right _ _) _) hmn
    (transBForm v m env φ h1).neg.disj (transBForm v m env ψ h2)
  | n, m, env, .all φ, hmn =>
    have hlt : m + n < k := by simp only [bFormDepth] at hmn; omega
    have hsub : m + (n + 1) + bFormDepth φ ≤ k := by simp only [bFormDepth] at hmn; omega
    let slot : Fin k := ⟨m + n, hlt⟩
    let mv : PFP.Formula (quotLang v k) Γ (Option Unit) :=
      .ofFO (Relations.formula₂ (L := quotLang v k) (QuotRel.move slot) (.var (some ()))
        (.var none))
    let inner : PFP.Formula (quotLang v k) Γ (Option Unit) :=
      mv.neg.disj ((transBForm v m env φ hsub).relabel fun _ => none)
    inner.all

private theorem realize_transBForm {L : Language.{0, 0}} [L.IsRelational] {v : Vocabulary L}
    {k q : ℕ} {M : Type} [L.Structure M] [Finite M] {rank : (Fin k → M) → Fin q}
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w) {Γ : List ℕ}
    (ρ : Operator.RelEnv Γ (Fin q)) {α : Type} :
    ∀ {n : ℕ} (m : ℕ) (env : α → Fin k) (_henv : ∀ a, (env a).val < m)
      (φ : L.BoundedFormula α n) (hmn : m + n + bFormDepth φ ≤ k) (u : Fin k → M),
      letI := quotStructure v rank
      (transBForm v m env φ hmn).Realize PFP.interpretation ρ (fun _ => rank u) ↔
        φ.Realize (fun a => u (env a)) (fun j => u ⟨m + j.val, by omega⟩)
  | _, _, _, _, .falsum, _, _ => Iff.rfl
  | n, m, env, _, .equal s t, hmn, u => by
    let _ := quotStructure v rank
    let idx : α ⊕ Fin n → Fin k := Sum.elim env fun j => ⟨m + j.val, by omega⟩
    rw [transBForm, Operator.Formula.realize_ofFO]
    refine (realize_qRel₁ _ _ _).trans ?_
    have hq := quotRel_atom_iff heqv (.eq (idx (relTermVar s)) (idx (relTermVar t))) u
    change (quotStructure v rank).RelMap
        (.atom (.eq (idx (relTermVar s)) (idx (relTermVar t)))) ![rank u] ↔
      s.realize (Sum.elim (fun a => u (env a)) (fun j : Fin n => u ⟨m + j.val, by omega⟩)) =
      t.realize (Sum.elim (fun a => u (env a)) (fun j : Fin n => u ⟨m + j.val, by omega⟩))
    rw [hq, realize_relTermVar, realize_relTermVar]
    have heval (x : α ⊕ Fin n) :
        Sum.elim (fun a => u (env a)) (fun j : Fin n => u ⟨m + j.val, by omega⟩) x = u (idx x) := by
      cases x <;> rfl
    simp only [Atom.holds, heval]
  | n, m, env, _, .rel R ts, hmn, u => by
    let _ := quotStructure v rank
    let idx : α ⊕ Fin n → Fin k := Sum.elim env fun j => ⟨m + j.val, by omega⟩
    let sym : Fin v.count := v.symbol.symm ⟨_, R⟩
    have hs : v.symbol sym = ⟨_, R⟩ := v.symbol.apply_symm_apply ⟨_, R⟩
    have har : v.arity sym = _ := congrArg Sigma.fst hs
    rw [transBForm, Operator.Formula.realize_ofFO]
    refine (realize_qRel₁ _ _ _).trans ?_
    change (quotStructure v rank).RelMap
        (.atom (.rel sym fun j => idx (relTermVar (ts (Fin.cast har j))))) ![rank u] ↔
      Structure.RelMap R fun j =>
        (ts j).realize (Sum.elim (fun a => u (env a)) (fun i : Fin n => u ⟨m + i.val, by omega⟩))
    rw [quotRel_atom_iff heqv]
    change Structure.RelMap (v.symbol sym).2
        (fun j => u (idx (relTermVar (ts (Fin.cast har j))))) ↔ _
    have hcast : ∀ {r₁ r₂ : ℕ} {R₁ : L.Relations r₁} {R₂ : L.Relations r₂}
        (h : (⟨r₁, R₁⟩ : Σ l, L.Relations l) = ⟨r₂, R₂⟩)
        (ts' : Fin r₂ → L.Term (α ⊕ Fin n)),
        Structure.RelMap R₁
          (fun j => u (idx (relTermVar (ts' (Fin.cast (congrArg Sigma.fst h) j))))) ↔
          Structure.RelMap R₂ (fun j => u (idx (relTermVar (ts' j)))) := by
      intro _ _ _ _ heq _
      cases heq
      exact Iff.rfl
    refine (hcast hs ts).trans ?_
    apply iff_of_eq
    congr 1
    funext j
    rw [realize_relTermVar]
    cases relTermVar (ts j) <;> rfl
  | _, m, env, henv, .imp φ ψ, hmn, u => by
    let _ := quotStructure v rank
    simp only [transBForm, Operator.Formula.realize_disj, Operator.Formula.realize_neg,
      realize_transBForm heqv ρ m env henv, BoundedFormula.realize_imp,
      or_iff_not_imp_left, not_not]
  | n, m, env, henv, .all φ, hmn, u => by
    let _ := quotStructure v rank
    let slot : Fin k := ⟨m + n, by simp only [bFormDepth] at hmn; omega⟩
    simp only [transBForm, Operator.Formula.realize_all, Operator.Formula.realize_disj,
      Operator.Formula.realize_neg, Operator.Formula.realize_ofFO,
      Operator.Formula.realize_relabel, BoundedFormula.realize_all,
      or_iff_not_imp_left, not_not]
    have hmv (c : Fin q) :
        (Relations.formula₂ (L := quotLang v k) (QuotRel.move slot) (.var (some ()))
          (.var none)).Realize (Option.elim · c fun _ => rank u) ↔
          ∃ a : M, rank (Function.update u slot a) = c :=
      (realize_qRel₂ _ _ _ _).trans (quotRel_move_iff (v := v) heqv slot u c)
    have hbody (a : M) :
        (transBForm v m env φ (by simp only [bFormDepth] at hmn; omega)).Realize
          PFP.interpretation ρ (fun _ => rank (Function.update u slot a)) ↔
          φ.Realize (fun x => u (env x))
            (Fin.snoc (fun j : Fin n => u ⟨m + j.val, by omega⟩) a) := by
      rw [realize_transBForm heqv ρ m env henv]
      have ha : (fun x => Function.update u slot a (env x)) = (fun x => u (env x)) :=
        funext fun x => by dsimp only [slot]; update_simp [henv x]
      have hs : (fun j : Fin (n + 1) => Function.update u slot a
          ⟨m + j.val, by simp only [bFormDepth] at hmn; omega⟩) =
          Fin.snoc (fun j : Fin n => u ⟨m + j.val, by simp only [bFormDepth] at hmn; omega⟩) a :=
        funext fun j =>
          Fin.lastCases (by simp [slot]) (fun i => by
            dsimp only [slot]; simp only [Fin.snoc_castSucc, Fin.val_castSucc]; update_simp) j
      rw [ha, hs]
    constructor
    · intro h a
      exact (hbody a).mp (h (rank (Function.update u slot a)) ((hmv _).mpr ⟨a, rfl⟩))
    · intro h c hc
      obtain ⟨a, rfl⟩ := (hmv c).mp hc
      exact (hbody a).mpr (h a)

/-- Translate any scoped `PFP.Formula` over `L` to a single-variable `PFP.Formula` over
`quotLang v k` where every relation variable is unary. -/
private def transPFP {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L) {k : ℕ} :
    {Γ : List ℕ} → {α : Type} →
    (m : ℕ) → (env : α → Fin k) → (depths : ∀ {r}, Operator.RelVar Γ r → ℕ) →
    (φ : PFP.Formula L Γ α) →
    m + pfpDepth φ ≤ k →
    PFP.Formula (quotLang v k) (Γ.map fun _ => 1) Unit
  | _, _, m, env, _, .ofFO φ, hm =>
    transBForm v m env φ (by simpa only [pfpDepth, Nat.add_zero] using hm)
  | _, _, _, env, depths, .rel b ts, _ =>
    exSub v (subMap (depths b) _ (fun j => env (relTermVar (ts j)))) (.rel (toUnary b) ![.var none])
  | _, _, m, env, depths, .neg φ, hm => .neg (transPFP v m env depths φ hm)
  | _, _, m, env, depths, .conj φ ψ, hm =>
    have h1 : m + pfpDepth φ ≤ k := by
      simp only [pfpDepth] at hm; exact le_trans (Nat.add_le_add_left (le_max_left _ _) _) hm
    have h2 : m + pfpDepth ψ ≤ k := by
      simp only [pfpDepth] at hm; exact le_trans (Nat.add_le_add_left (le_max_right _ _) _) hm
    .conj (transPFP v m env depths φ h1) (transPFP v m env depths ψ h2)
  | _, _, m, env, depths, .ex φ, hm =>
    have hlt : m < k := by simp only [pfpDepth] at hm; omega
    have hsub : m + 1 + pfpDepth φ ≤ k := by simp only [pfpDepth] at hm; omega
    let slot : Fin k := ⟨m, hlt⟩
    let env' : Option _ → Fin k := fun x => Option.elim x slot env
    .ex (.conj
      (.ofFO (Relations.formula₂ (.move slot) (.var (some ())) (.var none)))
      ((transPFP v (m + 1) env' depths φ hsub).relabel fun _ => none))
  | Γ', _, m, env, depths, .op r body ts, hm =>
    have hmr : m + r ≤ k := by simp only [pfpDepth] at hm; omega
    have hsub : m + r + pfpDepth (body 0) ≤ k := by simp only [pfpDepth] at hm; omega
    let env' := Sum.elim env fun j : Fin r => (⟨m + j.val, by omega⟩ : Fin k)
    let depths' : ∀ {s}, Operator.RelVar (r :: Γ') s → ℕ
      | _, .here => m
      | _, .there b => depths b
    let reach : PFP.Formula (quotLang v k) (1 :: _) (Unit ⊕ Fin 1) :=
      (reachFrom v (k - m) (Nat.sub_le k m)).relabel ![.inl (), .inr 0]
    let inner : PFP.Formula (quotLang v k) (1 :: _) (Unit ⊕ Fin 1) :=
      (transPFP v (m + r) env' depths' (body 0) hsub).relabel fun _ => .inr 0
    let fpBody : PFP.Formula (quotLang v k) (1 :: _) (Option Unit ⊕ Fin 1) :=
      (Operator.Formula.conj reach inner).relabel (Sum.map (fun _ => some ()) id)
    exSub v (subMap m r (fun j => env (relTermVar (ts j)))) (PFP.pfp fpBody ![.var none])

/-- Stage-by-stage correspondence between a quotient unary PFP operator `stepQ` supported on
prefix-matching `k`-tuples and an `r`-ary operator `stepM` implies exact equivalence of their
partial fixed points `PFP.pfpVal`. -/
private theorem pfpVal_iff_of_stage_correspondence {M : Type} {k q m r : ℕ} (hmr : m + r ≤ k)
    {rank : (Fin k → M) → Fin q} {u : Fin k → M}
    {stepM : Set (Fin r → M) → Set (Fin r → M)}
    {stepQ : Set (Fin 1 → Fin q) → Set (Fin 1 → Fin q)}
    (hstep : ∀ (t : ℕ),
      (∀ u' : Fin k → M, (∀ i : Fin k, i.val < m → u' i = u i) →
        (![rank u'] ∈ stepQ^[t] ∅ ↔
          (fun j : Fin r => u' ⟨m + j.val, by omega⟩) ∈ stepM^[t] ∅)) →
      (∀ c : Fin q, ![c] ∈ stepQ (stepQ^[t] ∅) →
        ∃ u' : Fin k → M, (∀ i : Fin k, i.val < m → u' i = u i) ∧ rank u' = c) ∧
      (∀ u' : Fin k → M, (∀ i : Fin k, i.val < m → u' i = u i) →
        (![rank u'] ∈ stepQ (stepQ^[t] ∅) ↔
          (fun j : Fin r => u' ⟨m + j.val, by omega⟩) ∈ stepM (stepM^[t] ∅))))
    {w : Fin k → M} (hw : ∀ i : Fin k, i.val < m → w i = u i) :
    ![rank w] ∈ PFP.pfpVal stepQ ↔
      (fun j : Fin r => w ⟨m + j.val, by omega⟩) ∈ PFP.pfpVal stepM := by
  have hiter : ∀ t : ℕ,
      (∀ c : Fin q, ![c] ∈ stepQ^[t] ∅ →
        ∃ u' : Fin k → M, (∀ i : Fin k, i.val < m → u' i = u i) ∧ rank u' = c) ∧
      (∀ u' : Fin k → M, (∀ i : Fin k, i.val < m → u' i = u i) →
        (![rank u'] ∈ stepQ^[t] ∅ ↔
          (fun j : Fin r => u' ⟨m + j.val, by omega⟩) ∈ stepM^[t] ∅)) := by
    intro t
    induction t with
    | zero => exact ⟨fun _ h => False.elim h, fun _ _ => Iff.rfl⟩
    | succ t ih =>
      simpa only [Function.iterate_succ_apply'] using hstep t ih.2
  have hfix_iff (t : ℕ) : stepQ^[t + 1] ∅ = stepQ^[t] ∅ ↔ stepM^[t + 1] ∅ = stepM^[t] ∅ := by
    constructor
    · intro hQ
      ext xs
      let u' := spliceTuple m u xs
      have hxs : (fun j : Fin r => u' ⟨m + j.val, by omega⟩) = xs :=
        funext (spliceTuple_arg hmr u xs)
      rw [← hxs, ← (hiter (t + 1)).2 u' (fun _ => spliceTuple_lt u xs),
        ← (hiter t).2 u' (fun _ => spliceTuple_lt u xs), hQ]
    · intro hM
      ext ys
      rw [(funext fun i => Fin.cases rfl (fun l => l.elim0) i : ys = ![ys 0])]
      constructor
      · intro h1
        obtain ⟨u', hu', hru'⟩ := (hiter (t + 1)).1 (ys 0) h1
        rw [← hru'] at h1 ⊢
        exact ((hiter t).2 u' hu').mpr (hM ▸ ((hiter (t + 1)).2 u' hu').mp h1)
      · intro h0
        obtain ⟨u', hu', hru'⟩ := (hiter t).1 (ys 0) h0
        rw [← hru'] at h0 ⊢
        exact ((hiter (t + 1)).2 u' hu').mpr (hM.symm ▸ ((hiter t).2 u' hu').mp h0)
  simp only [PFP.pfpVal, Set.mem_ofPred_eq]
  exact exists_congr fun t => and_congr (hfix_iff t) ((hiter t).2 w hw)

/-- Existential-quantifier step of `realize_transPFP`: evaluates a single-pebble existential move
at slot `m` on the quotient structure `quotStructure v rank`. -/
private theorem realize_transPFP_ex_step {L : Language.{0, 0}} {v : Vocabulary L}
    {k q m : ℕ} {M : Type} [L.Structure M] [Finite M] {rank : (Fin k → M) → Fin q}
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w)
    {Γ : List ℕ} {α : Type} (hm : m < k) (env : α → Fin k) (henv : ∀ a, (env a).val < m)
    (ρM : Operator.RelEnv Γ M) (ρQ : Operator.RelEnv (Γ.map fun _ => 1) (Fin q))
    (u : Fin k → M) (φ : PFP.Formula L Γ (Option α))
    (ψ : PFP.Formula (quotLang v k) (Γ.map fun _ => 1) Unit)
    (hih : ∀ a : M,
      letI := quotStructure v rank
      ψ.Realize PFP.interpretation ρQ (fun _ => rank (Function.update u ⟨m, hm⟩ a)) ↔
        φ.Realize PFP.interpretation ρM
          (fun x => Function.update u ⟨m, hm⟩ a (Option.elim x ⟨m, hm⟩ env))) :
    letI := quotStructure v rank
    (Operator.Formula.ex (.conj
      (.ofFO (Relations.formula₂ (L := quotLang v k) (.move ⟨m, hm⟩) (.var (some ())) (.var none)))
      (ψ.relabel fun _ => none))).Realize PFP.interpretation ρQ (fun _ => rank u) ↔
      (Operator.Formula.ex φ).Realize PFP.interpretation ρM (fun a => u (env a)) := by
  let _ := quotStructure v rank
  let slot : Fin k := ⟨m, hm⟩
  simp only [Operator.Formula.realize_ex, Operator.Formula.realize_conj,
    Operator.Formula.realize_ofFO, Operator.Formula.realize_relabel]
  have hmv (c : Fin q) :
      (Relations.formula₂ (L := quotLang v k) (.move slot) (.var (some ())) (.var none)).Realize
        (Option.elim · c fun _ => rank u) ↔ ∃ a : M, rank (Function.update u slot a) = c :=
    (realize_qRel₂ _ _ _ _).trans (quotRel_move_iff (v := v) heqv slot u c)
  have hbody (a : M) :
      ψ.Realize PFP.interpretation ρQ (fun _ => rank (Function.update u slot a)) ↔
        φ.Realize PFP.interpretation ρM (Option.elim · a fun x => u (env x)) := by
    rw [hih a]
    apply iff_of_eq
    congr 1
    funext x
    cases x with
    | none => simp only [Option.elim_none, Function.update_self]
    | some y =>
      simp only [Option.elim_some]
      update_simp [henv y]
  exact ⟨fun ⟨c, hc, h⟩ => by
      obtain ⟨a, rfl⟩ := (hmv c).mp hc
      exact ⟨a, (hbody a).mp h⟩,
    fun ⟨a, h⟩ => ⟨rank (Function.update u slot a), (hmv _).mpr ⟨a, rfl⟩, (hbody a).mpr h⟩⟩

/-- Prefix-reachability realization for the PFP-operator body guard `reachFrom`. -/
private theorem realize_pfpReach {L : Language.{0, 0}} {v : Vocabulary L}
    {k q m : ℕ} {M : Type} [L.Structure M] [Finite M] {rank : (Fin k → M) → Fin q}
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w) (hmk : m ≤ k)
    {Γ : List ℕ} (Q : Set (Fin 1 → Fin q)) (ρQ : Operator.RelEnv Γ (Fin q))
    (u : Fin k → M) (xs : Fin 1 → Fin q) :
    letI := quotStructure v rank
    ((reachFrom v (k - m) (Nat.sub_le k m)).relabel ![Sum.inl (), Sum.inr 0]).Realize
        PFP.interpretation (ScopedEnv.cons Q ρQ) (Sum.elim (fun _ => rank u) xs) ↔
      ∃ u' : Fin k → M, (∀ i : Fin k, i.val < m → u' i = u i) ∧ rank u' = xs 0 := by
  let _ := quotStructure v rank
  simp only [Operator.Formula.realize_relabel]
  rw [vec2_eq (Sum.elim (fun _ : Unit => rank u) xs ∘ ![Sum.inl (), Sum.inr 0])]
  dsimp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inl,
    Sum.elim_inr]
  rw [realize_reachFrom heqv, Nat.sub_sub_self hmk]

private theorem realize_transPFP {L : Language.{0, 0}} [L.IsRelational] {v : Vocabulary L}
    {k q : ℕ} {M : Type} [L.Structure M] [Finite M] {rank : (Fin k → M) → Fin q}
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w) :
    ∀ {Γ : List ℕ} {α : Type} (m : ℕ) (env : α → Fin k)
      (_henv : ∀ a, (env a).val < m)
      (depths : ∀ {r}, Operator.RelVar Γ r → ℕ)
      (_hdep : ∀ {r} (b : Operator.RelVar Γ r), depths b ≤ m ∧ depths b + r ≤ k)
      (φ : PFP.Formula L Γ α) (hm : m + pfpDepth φ ≤ k)
      (ρM : Operator.RelEnv Γ M) (ρQ : Operator.RelEnv (Γ.map fun _ => 1) (Fin q))
      (u : Fin k → M)
      (_hρ : ∀ {r} (b : Operator.RelVar Γ r) (u' : Fin k → M),
        (∀ i : Fin k, i.val < depths b → u' i = u i) →
        (![rank u'] ∈ ρQ (toUnary b) ↔
          (fun j : Fin r => u' ⟨depths b + j.val, by have := (_hdep b).2; omega⟩) ∈ ρM b)),
      letI := quotStructure v rank
      (transPFP v m env depths φ hm).Realize PFP.interpretation ρQ (fun _ => rank u) ↔
        φ.Realize PFP.interpretation ρM (fun a => u (env a))
  | _, _, m, env, henv, _, _, .ofFO φ, hm, _, ρQ, u, _ => by
    let _ := quotStructure v rank
    rw [transPFP, realize_transBForm heqv ρQ m env henv]
    exact iff_of_eq (congrArg (BoundedFormula.Realize φ _) (Subsingleton.elim _ _))
  | _, _, m, env, _, depths, hdep, .rel b ts, _, ρM, ρQ, u, hρ => by
    let _ := quotStructure v rank
    let σ := subMap (depths b) _ (fun j => env (relTermVar (ts j)))
    rw [transPFP, realize_exSub heqv]
    simp only [Operator.Formula.realize_rel]
    have hv : (fun j : Fin 1 => ((![Term.var none] : Fin 1 → (quotLang v k).Term (Option Unit))
        j).realize (Option.elim · (rank (u ∘ σ)) fun _ => rank u)) = ![rank (u ∘ σ)] :=
      funext fun i => Fin.cases rfl (fun l => l.elim0) i
    rw [hv, hρ b (u ∘ σ) (fun i hi => congrArg u (spliceTuple_lt id _ hi))]
    apply iff_of_eq
    congr 1
    funext j
    simp only [realize_relTermVar, Function.comp_apply, σ, spliceTuple_arg (hdep b).2]
  | _, _, m, env, henv, depths, hdep, .neg φ, hm, ρM, ρQ, u, hρ => by
    let _ := quotStructure v rank
    exact not_congr (realize_transPFP heqv m env henv depths hdep φ hm ρM ρQ u hρ)
  | _, _, m, env, henv, depths, hdep, .conj φ ψ, hm, ρM, ρQ, u, hρ => by
    let _ := quotStructure v rank
    exact and_congr (realize_transPFP heqv m env henv depths hdep φ _ ρM ρQ u hρ)
      (realize_transPFP heqv m env henv depths hdep ψ _ ρM ρQ u hρ)
  | _, _, m, env, henv, depths, hdep, .ex φ, hm, ρM, ρQ, u, hρ => by
    let _ := quotStructure v rank
    have hlt : m < k := by simp only [pfpDepth] at hm; omega
    have hsub : m + 1 + pfpDepth φ ≤ k := by simp only [pfpDepth] at hm; omega
    refine realize_transPFP_ex_step heqv hlt env henv ρM ρQ u φ _ fun a =>
      realize_transPFP heqv (m + 1) (fun x => Option.elim x ⟨m, hlt⟩ env)
        (fun | none => Nat.lt_succ_self m | some x => Nat.lt_succ_of_lt (henv x))
        depths (fun b => ⟨Nat.le_succ_of_le (hdep b).1, (hdep b).2⟩) φ hsub ρM ρQ
        (Function.update u ⟨m, hlt⟩ a) fun b u' hu' => hρ b u' fun i hi => by
          have hne : i ≠ ⟨m, hlt⟩ :=
            Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (hdep b).1))
          simpa only [Function.update_of_ne hne] using hu' i hi
  | Γ', _, m, env, henv, depths, hdep, .op r body ts, hm, ρM, ρQ, u, hρ => by
    let _ := quotStructure v rank
    have hmr : m + r ≤ k := by simp only [pfpDepth] at hm; omega
    have hsub : m + r + pfpDepth (body 0) ≤ k := by simp only [pfpDepth] at hm; omega
    let env' := Sum.elim env fun j : Fin r => (⟨m + j.val, by omega⟩ : Fin k)
    have henv' : ∀ x, (env' x).val < m + r := fun
      | .inl a => Nat.lt_of_lt_of_le (henv a) (Nat.le_add_right m r)
      | .inr j => Nat.add_lt_add_left j.isLt m
    let depths' : ∀ {s}, Operator.RelVar (r :: Γ') s → ℕ
      | _, .here => m
      | _, .there b => depths b
    have hdep' : ∀ {s} (b : Operator.RelVar (r :: Γ') s),
        depths' b ≤ m + r ∧ depths' b + s ≤ k := fun
      | .here => ⟨Nat.le_add_right m r, hmr⟩
      | .there b => ⟨Nat.le_trans (hdep b).1 (Nat.le_add_right m r), (hdep b).2⟩
    let reach : PFP.Formula (quotLang v k) (1 :: Γ'.map fun _ => 1) (Unit ⊕ Fin 1) :=
      (reachFrom v (k - m) (Nat.sub_le k m)).relabel ![.inl (), .inr 0]
    let inner : PFP.Formula (quotLang v k) (1 :: Γ'.map fun _ => 1) (Unit ⊕ Fin 1) :=
      (transPFP v (m + r) env' depths' (body 0) hsub).relabel fun _ => .inr 0
    let stepM : Set (Fin r → M) → Set (Fin r → M) := PFP.step (body 0) ρM (fun a => u (env a))
    let stepQ : Set (Fin 1 → Fin q) → Set (Fin 1 → Fin q) :=
      PFP.step (Operator.Formula.conj reach inner) ρQ (fun _ => rank u)
    have hfpBody_eq (c : Fin q) :
        PFP.step ((Operator.Formula.conj reach inner).relabel (Sum.map (fun _ => some ()) id)) ρQ
          (Option.elim · c fun _ => rank u) = stepQ :=
      funext fun Q => Set.ext fun xs => by
        simp only [PFP.step, Set.mem_ofPred_eq, Operator.Formula.realize_relabel, stepQ]
        exact iff_of_eq (congrArg _ (funext fun | .inl _ => rfl | .inr _ => rfl))
    let σ := subMap m r (fun j => env (relTermVar (ts j)))
    have hhop : Operator.Formula.op r body ts = PFP.pfp (body 0) ts :=
      congrArg (Operator.Formula.op r · ts) (funext fun i => by cases Subsingleton.elim i 0; rfl)
    rw [transPFP, realize_exSub heqv, hhop, PFP.realize_pfp, PFP.realize_pfp, hfpBody_eq,
      (funext fun i => Fin.cases rfl (fun l => l.elim0) i :
        (fun j : Fin 1 => ((![Term.var none] : Fin 1 → (quotLang v k).Term (Option Unit))
          j).realize (Option.elim · (rank (u ∘ σ)) fun _ => rank u)) = ![rank (u ∘ σ)]),
      (show (fun j : Fin r => (ts j).realize (fun a => u (env a))) =
        (fun j : Fin r => (u ∘ σ) ⟨m + j.val, by omega⟩) from funext fun j => by
          simp only [realize_relTermVar, Function.comp_apply, σ, spliceTuple_arg hmr])]
    refine pfpVal_iff_of_stage_correspondence (stepM := stepM) (stepQ := stepQ) hmr
      (fun t iht => ⟨fun c hc =>
        (realize_pfpReach heqv (by omega) _ ρQ u ![c]).mp (And.left hc), fun u' hu' => ?_⟩)
      (fun i hi => congrArg u (spliceTuple_lt id _ hi))
    change (reach.Realize PFP.interpretation (ScopedEnv.cons (stepQ^[t] ∅) ρQ)
        (Sum.elim (fun _ => rank u) ![rank u']) ∧
      inner.Realize PFP.interpretation (ScopedEnv.cons (stepQ^[t] ∅) ρQ)
        (Sum.elim (fun _ => rank u) ![rank u'])) ↔ _
    rw [realize_pfpReach heqv (by omega)]
    simp only [Matrix.cons_val_zero, show ∃ w : Fin k → M, (∀ i : Fin k, i.val < m → w i = u i) ∧
        rank w = rank u' from ⟨u', hu', rfl⟩, true_and, inner, Operator.Formula.realize_relabel]
    change (transPFP v (m + r) env' depths' (body 0) hsub).Realize PFP.interpretation
      (ScopedEnv.cons (stepQ^[t] ∅) ρQ) (fun _ => rank u') ↔ _
    rw [realize_transPFP heqv (m + r) env' henv' depths' hdep' (body 0) hsub
      (ScopedEnv.cons (stepM^[t] ∅) ρM) (ScopedEnv.cons (stepQ^[t] ∅) ρQ) u' fun
        | .here, u'', hu'' => iht u'' fun i hi => (hu'' i hi).trans (hu' i hi)
        | .there b, u'', hu'' =>
          hρ b u'' fun i hi => (hu'' i hi).trans (hu' i (lt_of_lt_of_le hi (hdep b).1))]
    exact iff_of_eq (congrArg _ (funext fun
      | .inl a => hu' (env a) (henv a)
      | .inr _ => rfl))

private def emptyDepth {r : ℕ} (b : Operator.RelVar [] r) : ℕ := nomatch b

/-- Translate an unordered `FO(PFP)` sentence over `L` to an ordered `FO(PFP)` sentence over
`Ordered.language (quotLang v k)` (with `k ≥ pfpDepth φ`). -/
def translatePFPSentence {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L) {k : ℕ}
    (φ : PFP.Formula L [] Empty) (hk : pfpDepth φ ≤ k) :
    PFP.Formula (Ordered.language (quotLang v k)) [] Empty :=
  let inner : PFP.Formula (quotLang v k) [] Unit :=
    transPFP v 0 Empty.elim emptyDepth φ (by simpa only [Nat.zero_add] using hk)
  let core : PFP.Formula (quotLang v k) [] Empty := .ex (inner.relabel fun _ => none)
  core.mapLHom LHom.sumInl

/-- Exact truth preservation of `translatePFPSentence` on the canonical ordered quotient structure
`I_k(M)` for every finite nonempty `L`-structure `M` with quotient size `2 ≤ q`. -/
theorem realize_translatePFPSentence {L : Language.{0, 0}} [L.IsRelational] {v : Vocabulary L}
    {k q : ℕ} (hq : 2 ≤ q) {M : Type} [L.Structure M] [Finite M] [Nonempty M]
    {rank : (Fin k → M) → Fin q}
    (hsurj : Function.Surjective rank)
    (heqv : ∀ u w, eqvInf v k u w ↔ rank u = rank w)
    (φ : PFP.Formula L [] Empty) (hk : pfpDepth φ ≤ k) :
    letI := quotStructure v rank
    letI : Fact (2 ≤ q) := ⟨hq⟩
    (translatePFPSentence v φ hk).Realize (M := Fin q)
        PFP.interpretation ScopedEnv.empty Empty.elim ↔
      φ.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim := by
  let _ := quotStructure v rank
  let _ : Fact (2 ≤ q) := ⟨hq⟩
  rw [translatePFPSentence, Operator.Formula.realize_mapLHom]
  simp only [Operator.Formula.realize_ex, Operator.Formula.realize_relabel]
  have hpoint (u : Fin k → M) :
      (transPFP v 0 Empty.elim emptyDepth φ
        (by simpa only [Nat.zero_add] using hk)).Realize PFP.interpretation
          ScopedEnv.empty (fun _ => rank u) ↔
        φ.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim := by
    refine (realize_transPFP (v := v) (rank := rank) heqv 0 Empty.elim
      (fun a => a.elim) emptyDepth (fun {_} r => nomatch r) φ
      (by simpa only [Nat.zero_add] using hk) ScopedEnv.empty ScopedEnv.empty u
      (fun {_} r => nomatch r)).trans ?_
    exact iff_of_eq (congrArg (φ.Realize (M := M) PFP.interpretation ScopedEnv.empty)
      (funext fun a => a.elim))
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨u, rfl⟩ := hsurj c
    exact (hpoint u).mp hc
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty M›
    exact ⟨rank (fun _ => x₀), (hpoint (fun _ => x₀)).mpr h⟩

end TranslatePFP

end Cslib.Logic.FO.Unordered.Quotient
