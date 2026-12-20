/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Transducers.Rational
public import CslibFrontier.Computability.Languages.PhraseStructure.Basic
import CslibFrontier.Computability.Languages.PhraseStructure.RecursivelyEnumerable
import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Abstract families of languages (AFL theory)

Formalizes cones, AFLs, full AFLs, closure operators, and the fundamental theorems of AFL theory
[MateescuSalomaa1997]:

* **Cones, AFLs, and full AFLs** (`IsCone`, `IsAFL`, `IsFullAFL`): cones (closed under morphism,
  inverse morphism, intersection with regular languages), full AFLs (cones closed under union and
  Kleene `*`), and AFLs (closed under `ε`-free morphism, inverse morphism, intersection with
  regular languages, union, and Kleene `+`), all over finite alphabets and possessing a nonempty
  language.
* **Automatic catenation closure** (`closedUnderMul_of_closures`): any family closed under union,
  Kleene `*` or `+`, letter-to-letter morphism, inverse morphism, and `∩Reg` is automatically
  closed under catenation; in particular every AFL and every full AFL is closed under catenation.
* **Regular languages in every cone** (`IsCone.mem_of_isRegular`): every cone contains all regular
  languages.
* **Characterization of cones via rational transductions** (`IsCone.closedUnderTransduction`,
  `coneClosure_iff_transduction`, `coneClosure_iff_nivat`): cones are precisely the families closed
  under rational transductions, and the cone closure of any family coincides with its images under
  rational transductions and with its Nivat-form languages `g(h⁻¹(L) ∩ R)`.
* **Full AFL closure order** (`fullAFLClosure_iff_regClosure_coneClosure`): the full AFL closure of
  any language family possessing a nonempty language equals the regular closure of its cone
  (rational-transduction) closure.
* **Concrete full AFLs** (`regular_isFullAFL`, `type0_isFullAFL`): both the regular languages and
  the phrase-structure (type 0) languages form full AFLs.

`Cslib.LanguageFamily` (`IsCone`, `IsAFL`, `IsFullAFL`) is an unbundled predicate over finite
alphabets distinct from `Cslib.Language.AbstractFamily` (`OmegaKleeneClosure.lean`), which is a
bundled structure for ω-Kleene closures omitting the nonemptiness axiom (`HasNonempty`) and
bundling catenation closure rather than deriving it via `closedUnderMul_of_closures`.

## Main definitions

* `Cslib.LanguageFamily`: a family of languages indexed by finite alphabets.
* `Cslib.LanguageFamily.HasNonempty`, `Cslib.LanguageFamily.IsCone`,
  `Cslib.LanguageFamily.IsAFL`, `Cslib.LanguageFamily.IsFullAFL`.
* `Cslib.LanguageFamily.coneClosure`, `Cslib.LanguageFamily.regClosure`,
  `Cslib.LanguageFamily.fullAFLClosure`.
* `Cslib.LanguageFamily.regular`, `Cslib.LanguageFamily.type0`.

## Main results

* `Cslib.LanguageFamily.closedUnderMul_of_closures`: automatic catenation closure.
* `Cslib.LanguageFamily.IsCone.mem_of_isRegular`: every cone contains all regular languages.
* `Cslib.LanguageFamily.IsCone.closedUnderTransduction`,
  `Cslib.LanguageFamily.coneClosure_iff_transduction`,
  `Cslib.LanguageFamily.coneClosure_iff_nivat`: rational-transduction and Nivat characterizations
  of cones and cone closures.
* `Cslib.LanguageFamily.fullAFLClosure_iff_regClosure_coneClosure`: full AFL closure equals regular
  closure of cone closure.
* `Cslib.LanguageFamily.regular_isFullAFL`, `Cslib.LanguageFamily.type0_isFullAFL`.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*, Handbook of Formal
  Languages, Vol. 1, Chapter 4, pp. 175–251][MateescuSalomaa1997]
-/

public section

open scoped Computability

namespace Cslib

open Automata

/-- A collection of formal languages over finite alphabets [MateescuSalomaa1997]. -/
abbrev LanguageFamily : Type 1 :=
  ∀ (α : Type) [Finite α], Language α → Prop

namespace LanguageFamily

/-- A language family possesses a nonempty language [MateescuSalomaa1997]. -/
@[expose] def HasNonempty (𝒞 : LanguageFamily) : Prop :=
  ∃ (α : Type) (_ : Finite α) (L : Language α), 𝒞 α L ∧ L.Nonempty

/-- Closure under union. -/
@[expose] def ClosedUnderAdd (𝒞 : LanguageFamily) : Prop :=
  ∀ {α : Type} [Finite α] {L₁ L₂ : Language α}, 𝒞 α L₁ → 𝒞 α L₂ → 𝒞 α (L₁ + L₂)

/-- Closure under catenation. -/
@[expose] def ClosedUnderMul (𝒞 : LanguageFamily) : Prop :=
  ∀ {α : Type} [Finite α] {L₁ L₂ : Language α}, 𝒞 α L₁ → 𝒞 α L₂ → 𝒞 α (L₁ * L₂)

/-- Closure under Kleene star. -/
@[expose] def ClosedUnderKstar (𝒞 : LanguageFamily) : Prop :=
  ∀ {α : Type} [Finite α] {L : Language α}, 𝒞 α L → 𝒞 α (L∗)

/-- Closure under Kleene plus `L⁺ = L * L∗`. -/
@[expose] def ClosedUnderKplus (𝒞 : LanguageFamily) : Prop :=
  ∀ {α : Type} [Finite α] {L : Language α}, 𝒞 α L → 𝒞 α (L * L∗)

/-- Closure under arbitrary morphisms. -/
@[expose] def ClosedUnderHom (𝒞 : LanguageFamily) : Prop :=
  ∀ {α β : Type} [Finite α] [Finite β] (h : Language.Hom α β) {L : Language α},
    𝒞 α L → 𝒞 β (L.image h)

/-- Closure under `ε`-free (nonerasing) morphisms. Inlines `∀ a, h [a] ≠ []` (equivalent to
`Language.Hom.IsPropagating` in `LanguageHom.lean`) to avoid an extra `public import`. -/
@[expose] def ClosedUnderEpsFreeHom (𝒞 : LanguageFamily) : Prop :=
  ∀ {α β : Type} [Finite α] [Finite β] (h : Language.Hom α β),
    (∀ a, h [a] ≠ []) → ∀ {L : Language α}, 𝒞 α L → 𝒞 β (L.image h)

/-- Closure under letter-to-letter morphisms (codings). Inlines `∀ a, (h [a]).length = 1`
(equivalent to `Language.Hom.IsCoding` in `LanguageHom.lean`) to avoid an extra
`public import`. -/
@[expose] def ClosedUnderLetterHom (𝒞 : LanguageFamily) : Prop :=
  ∀ {α β : Type} [Finite α] [Finite β] (h : Language.Hom α β),
    (∀ a, (h [a]).length = 1) → ∀ {L : Language α}, 𝒞 α L → 𝒞 β (L.image h)

/-- Closure under inverse morphisms. -/
@[expose] def ClosedUnderPreimage (𝒞 : LanguageFamily) : Prop :=
  ∀ {α β : Type} [Finite α] [Finite β] (h : Language.Hom α β) {L : Language β},
    𝒞 β L → 𝒞 α (L.preimage h)

/-- Closure under intersection with regular languages (`∩Reg`). -/
@[expose] def ClosedUnderInterReg (𝒞 : LanguageFamily) : Prop :=
  ∀ {α : Type} [Finite α] {L R : Language α}, 𝒞 α L → R.IsRegular → 𝒞 α (L ⊓ R)

/-- Closure under rational transductions. -/
@[expose] def ClosedUnderTransduction (𝒞 : LanguageFamily) : Prop :=
  ∀ {α β : Type} [Finite α] [Finite β] (T : RationalTransducer α β) {L : Language α},
    𝒞 α L → 𝒞 β (T.apply L)

/-- A cone (full trio): a language family possessing a nonempty language and closed under
morphism, inverse morphism, and intersection with regular languages [MateescuSalomaa1997]. -/
structure IsCone (𝒞 : LanguageFamily) : Prop where
  /-- Contains at least one nonempty language. -/
  hasNonempty : HasNonempty 𝒞
  /-- Closed under morphisms. -/
  hom : ClosedUnderHom 𝒞
  /-- Closed under inverse morphisms. -/
  preimage : ClosedUnderPreimage 𝒞
  /-- Closed under intersection with regular languages. -/
  interReg : ClosedUnderInterReg 𝒞

/-- A full AFL: a cone closed under union and Kleene `*` [MateescuSalomaa1997]. -/
structure IsFullAFL (𝒞 : LanguageFamily) : Prop extends IsCone 𝒞 where
  /-- Closed under union. -/
  add : ClosedUnderAdd 𝒞
  /-- Closed under Kleene star. -/
  kstar : ClosedUnderKstar 𝒞

/-- An AFL: a language family possessing a nonempty language and closed under `ε`-free morphism,
inverse morphism, intersection with regular languages, union, and Kleene `+`
[MateescuSalomaa1997]. -/
structure IsAFL (𝒞 : LanguageFamily) : Prop where
  /-- Contains at least one nonempty language. -/
  hasNonempty : HasNonempty 𝒞
  /-- Closed under `ε`-free morphisms. -/
  epsFreeHom : ClosedUnderEpsFreeHom 𝒞
  /-- Closed under inverse morphisms. -/
  preimage : ClosedUnderPreimage 𝒞
  /-- Closed under intersection with regular languages. -/
  interReg : ClosedUnderInterReg 𝒞
  /-- Closed under union. -/
  add : ClosedUnderAdd 𝒞
  /-- Closed under Kleene plus. -/
  kplus : ClosedUnderKplus 𝒞

/-! ### Automatic closure under catenation -/

/-- Any family closed under union, either Kleene `*` or Kleene `+`, letter-to-letter morphisms,
inverse morphisms, and intersection with regular languages is closed under catenation
[MateescuSalomaa1997]. -/
theorem closedUnderMul_of_closures {𝒞 : LanguageFamily}
    (hadd : ClosedUnderAdd 𝒞)
    (hstar : ClosedUnderKstar 𝒞 ∨ ClosedUnderKplus 𝒞)
    (hlet : ClosedUnderLetterHom 𝒞)
    (hpre : ClosedUnderPreimage 𝒞)
    (hreg : ClosedUnderInterReg 𝒞) : ClosedUnderMul 𝒞 := by
  intro α hfin L₁ L₂ hL₁ hL₂
  let h : Language.Hom (Fin 3 × α) α := Language.Hom.lift fun p => [p.2]
  have hh_eq (w : List (Fin 3 × α)) : h w = w.map Prod.snd := by
    rw [Language.Hom.lift_eq_flatMap]
    induction w <;> simp [*]
  let R₀ : Language (Fin 3 × α) := {w | ∀ p ∈ w, p.1 = 0}
  let R (k : Fin 3) : Language (Fin 3 × α) := (⨆ a : α, {[(k, a)]}) * R₀
  have hR_reg (k : Fin 3) : (R k).IsRegular := Cslib.Language.IsRegular.mul
    (by
      simpa using Cslib.Language.IsRegular.iSup (s := Set.univ)
        (l := fun a : α => ({[(k, a)]} : Language (Fin 3 × α)))
        (fun a _ => Cslib.Language.IsRegular.char (k, a)))
    (Cslib.Language.IsRegular.setOf_forall_mem _)
  have hR_mem (k : Fin 3) (w : List (Fin 3 × α)) :
      w ∈ R k ↔ ∃ a : α, ∃ x : List α, w = (k, a) :: x.map (0, ·) := by
    rw [Language.mem_mul]
    simp only [Language.mem_iSup]
    refine ⟨fun ⟨_, ⟨a, ha⟩, y, hy, hw⟩ => ⟨a, y.map Prod.snd, ?_⟩, fun ⟨a, x, hw⟩ =>
      ⟨[(k, a)], ⟨a, rfl⟩, x.map (0, ·), show ∀ p ∈ x.map (0, ·), p.1 = 0 by simp, hw.symm⟩⟩
    have hy0 : (y.map Prod.snd).map (0, ·) = y := List.map_map.trans <|
      (List.map_congr_left (f := (0, ·) ∘ Prod.snd) (g := id) fun p hp =>
        Prod.ext (hy p hp).symm rfl).trans (List.map_id y)
    rw [← hw, Set.mem_singleton_iff.mp ha, List.singleton_append, hy0]
  let R₃ : Language (Fin 3 × α) := R 1 * R 2
  let L₁' : Language (Fin 3 × α) := L₁.preimage h ⊓ R 1
  let L₂' : Language (Fin 3 × α) := L₂.preimage h ⊓ R 2
  let L₃ : Language (Fin 3 × α) := (L₁' + L₂')∗ ⊓ R₃
  have hL₁' : 𝒞 (Fin 3 × α) L₁' := hreg (hpre h hL₁) (hR_reg 1)
  have hL₂' : 𝒞 (Fin 3 × α) L₂' := hreg (hpre h hL₂) (hR_reg 2)
  have hR₃ : R₃.IsRegular := Cslib.Language.IsRegular.mul (hR_reg 1) (hR_reg 2)
  have hL₃ : 𝒞 (Fin 3 × α) L₃ := hstar.elim (fun hs => hreg (hs (hadd hL₁' hL₂')) hR₃) fun hp => by
    refine (show L₃ = ((L₁' + L₂') * (L₁' + L₂')∗) ⊓ R₃ by
      ext w
      change (w ∈ (L₁' + L₂')∗ ∧ w ∈ R₃) ↔ (w ∈ (L₁' + L₂') * (L₁' + L₂')∗ ∧ w ∈ R₃)
      conv_lhs => rw [← Language.one_add_self_mul_kstar_eq_kstar (L₁' + L₂')]
      refine ⟨fun ⟨hks, hr3⟩ => ⟨hks.resolve_left fun hnil => ?_, hr3⟩,
        fun ⟨hm, hr3⟩ => ⟨.inr hm, hr3⟩⟩
      obtain ⟨u, hu, _, _, huv⟩ := Language.mem_mul.mp (hnil ▸ hr3)
      obtain ⟨_, _, rfl⟩ := (hR_mem 1 u).mp hu
      simp at huv) ▸ hreg (hp (hadd hL₁' hL₂')) hR₃
  have himg_L₃ : 𝒞 α (L₃.image h) := hlet h (fun _ => rfl) hL₃
  have hL₃_img (w : List α) : w ∈ L₃.image h ↔
      ∃ u ∈ L₁, u ≠ [] ∧ ∃ v ∈ L₂, v ≠ [] ∧ u ++ v = w := by
    constructor
    · rintro ⟨z, ⟨hzs, hzr3⟩, rfl⟩
      obtain ⟨ws, rfl, hws⟩ := Language.mem_kstar.mp hzs
      obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp hzr3
      obtain ⟨a, xs, rfl⟩ := (hR_mem 1 u).mp hu
      obtain ⟨b, ys, rfl⟩ := (hR_mem 2 v).mp hv
      have hfilt (k : Fin 3) (hk : k ≠ 0) {x : List (Fin 3 × α)} (hx : x ∈ R k) :
          (x.filter fun p => decide (p.1 ≠ 0)).length = 1 := by
        obtain ⟨_, _, rfl⟩ := (hR_mem k x).mp hx
        simp [List.filter_map, Function.comp_def, hk]
      have hcnt (l : List (List (Fin 3 × α))) (hl : ∀ y ∈ l, y ∈ L₁' + L₂') :
          (l.flatten.filter fun p => decide (p.1 ≠ 0)).length = l.length := by
        induction l with
        | nil => rfl
        | cons x l ih =>
          rw [List.flatten_cons, List.filter_append, List.length_append,
            (hl x List.mem_cons_self).elim (fun h => hfilt 1 (by decide) h.2)
              (fun h => hfilt 2 (by decide) h.2),
            ih fun y hy => hl y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.add_comm]
      have hlen2 : ws.length = 2 := by
        rw [← hcnt ws hws, ← huv, List.filter_append, List.length_append,
          hfilt 1 (by decide) hu, hfilt 2 (by decide) hv]
      rcases ws with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> simp at hlen2
      have hflat : x₁ ++ x₂ = ((1, a) :: xs.map (0, ·)) ++ ((2, b) :: ys.map (0, ·)) := by
        simpa [List.flatten_cons, List.flatten_nil] using huv.symm
      have hx₁_L₁ : x₁ ∈ L₁' := (hws x₁ List.mem_cons_self).resolve_right fun ⟨_, h2⟩ => by
        obtain ⟨_, _, rfl⟩ := (hR_mem 2 x₁).mp h2
        exact absurd (List.cons.inj hflat).1 (by simp)
      have hx₂_L₂ : x₂ ∈ L₂' :=
        (hws x₂ (List.mem_cons_of_mem _ List.mem_cons_self)).resolve_left fun ⟨_, h1⟩ => by
          have hmem2 : (2, b) ∈ x₁ ++ x₂ := hflat ▸ by simp
          obtain ⟨_, _, rfl⟩ := (hR_mem 1 x₁).mp hx₁_L₁.2
          obtain ⟨_, _, rfl⟩ := (hR_mem 1 x₂).mp h1
          simp at hmem2
      obtain ⟨_, _, hEq₁⟩ := (hR_mem 1 x₁).mp hx₁_L₁.2
      obtain ⟨_, _, hEq₂⟩ := (hR_mem 2 x₂).mp hx₂_L₂.2
      exact ⟨h x₁, hx₁_L₁.1, by simp [hh_eq, hEq₁], h x₂, hx₂_L₂.1, by simp [hh_eq, hEq₂], by
        simp [List.flatten_cons, List.flatten_nil, Language.Hom.map_append]⟩
    · rintro ⟨u, huL, hune, v, hvL, hvne, rfl⟩
      obtain ⟨a, xs, rfl⟩ := List.exists_cons_of_ne_nil hune
      obtain ⟨b, ys, rfl⟩ := List.exists_cons_of_ne_nil hvne
      let x₁ : List (Fin 3 × α) := (1, a) :: xs.map (0, ·)
      let x₂ : List (Fin 3 × α) := (2, b) :: ys.map (0, ·)
      have hx₁ : x₁ ∈ L₁' := ⟨show h x₁ ∈ L₁ by
          simpa [x₁, hh_eq, List.map_map, Function.comp_def] using huL,
        (hR_mem 1 x₁).mpr ⟨a, xs, rfl⟩⟩
      have hx₂ : x₂ ∈ L₂' := ⟨show h x₂ ∈ L₂ by
          simpa [x₂, hh_eq, List.map_map, Function.comp_def] using hvL,
        (hR_mem 2 x₂).mpr ⟨b, ys, rfl⟩⟩
      refine ⟨x₁ ++ x₂, ⟨Language.mem_kstar.mpr ⟨[x₁, x₂], by simp, fun y hy =>
        (List.mem_cons.mp hy).elim (· ▸ .inl hx₁) fun hy' =>
          .inr (List.mem_singleton.mp hy' ▸ hx₂)⟩,
        Language.mem_mul.mpr ⟨x₁, hx₁.2, x₂, hx₂.2, rfl⟩⟩, by
        simp [x₁, x₂, hh_eq, List.map_map, Function.comp_def]⟩
  have hmul_mem (w : List α) : w ∈ L₁ * L₂ ↔
      w ∈ L₃.image h ∨ (([] : List α) ∈ L₂ ∧ w ∈ L₁) ∨ (([] : List α) ∈ L₁ ∧ w ∈ L₂) := by
    simp only [Language.mem_mul, hL₃_img]
    refine ⟨fun ⟨u, hu, v, hv, hw⟩ => ?_, fun h => ?_⟩
    · by_cases hu0 : u = []
      · exact .inr (.inr ⟨hu0 ▸ hu, by simpa [hu0, ← hw] using hv⟩)
      · by_cases hv0 : v = []
        · exact .inr (.inl ⟨hv0 ▸ hv, by simpa [hv0, ← hw] using hu⟩)
        · exact .inl ⟨u, hu, hu0, v, hv, hv0, hw⟩
    · rcases h with ⟨u, hu, -, v, hv, -, hw⟩ | ⟨h2, hw⟩ | ⟨h1, hw⟩
      · exact ⟨u, hu, v, hv, hw⟩
      · exact ⟨w, hw, [], h2, by simp⟩
      · exact ⟨[], h1, w, hw, by simp⟩
  classical
  have hopt (P : Prop) {A B : Language α} (hA : 𝒞 α A) (hB : 𝒞 α B) :
      𝒞 α (if P then A + B else A) := by
    split_ifs
    · exact hadd hA hB
    · exact hA
  convert hopt (([] : List α) ∈ L₁) (hopt (([] : List α) ∈ L₂) himg_L₃ hL₁) hL₂ using 1
  ext w
  by_cases h1 : ([] : List α) ∈ L₁ <;> by_cases h2 : ([] : List α) ∈ L₂ <;>
    simp only [hmul_mem, h1, h2, ↓reduceIte, Language.mem_add, true_and, false_and,
      false_or, or_false, or_assoc]

/-- Every full AFL is closed under catenation [MateescuSalomaa1997]. -/
theorem IsFullAFL.mul {𝒞 : LanguageFamily} (h : IsFullAFL 𝒞) : ClosedUnderMul 𝒞 :=
  closedUnderMul_of_closures h.add (.inl h.kstar) (fun f _ _ hL => h.hom f hL) h.preimage h.interReg

/-- Every AFL is closed under catenation [MateescuSalomaa1997]. -/
theorem IsAFL.mul {𝒞 : LanguageFamily} (h : IsAFL 𝒞) : ClosedUnderMul 𝒞 :=
  closedUnderMul_of_closures h.add (.inr h.kplus)
    (fun f hf _ hL => h.epsFreeHom f (fun a h0 => by have := hf a; simp [h0] at this) hL)
    h.preimage h.interReg

/-- Every full AFL is an AFL. -/
theorem IsFullAFL.isAFL {𝒞 : LanguageFamily} (h : IsFullAFL 𝒞) : IsAFL 𝒞 where
  hasNonempty := h.hasNonempty
  epsFreeHom f _ _ hL := h.hom f hL
  preimage := h.preimage
  interReg := h.interReg
  add := h.add
  kplus hL := h.mul hL (h.kstar hL)

/-! ### Every cone contains all regular languages -/

/-- Every cone contains every regular language over a finite alphabet [MateescuSalomaa1997]. -/
theorem IsCone.mem_of_isRegular {𝒞 : LanguageFamily} (hC : IsCone 𝒞)
    {α : Type} [Finite α] {R : Language α} (hR : R.IsRegular) : 𝒞 α R := by
  obtain ⟨β, hβ, L₀, hL₀, w₀, hw₀⟩ := hC.hasNonempty
  let h₁ : Language.Hom β Unit := Language.Hom.lift fun _ => []
  have h1_eq : L₀.image h₁ = (1 : Language Unit) := by
    ext v
    simp only [Language.mem_image, Language.mem_one]
    constructor
    · rintro ⟨u, -, rfl⟩
      change u.flatMap (fun _ => ([] : List Unit)) = []
      simp
    · rintro rfl
      exact ⟨w₀, hw₀, by change w₀.flatMap (fun _ => ([] : List Unit)) = []; simp⟩
  have hunit : 𝒞 Unit (1 : Language Unit) := h1_eq ▸ hC.hom h₁ hL₀
  let h₂ : Language.Hom α Unit := Language.Hom.lift fun _ => []
  have huniv_eq : (1 : Language Unit).preimage h₂ = (⊤ : Language α) := by
    ext w
    change h₂ w = [] ↔ True
    simp [h₂, Language.Hom.lift_eq_flatMap]
  have huniv : 𝒞 α (⊤ : Language α) := huniv_eq ▸ hC.preimage h₂ hunit
  simpa using hC.interReg huniv hR

/-! ### Closure operators and rational-transduction characterization of cones -/

/-- Cone closure `Cl_Cone(𝒞)`: smallest language family containing `𝒞` and closed under morphism,
inverse morphism, and intersection with regular languages [MateescuSalomaa1997]. -/
inductive coneClosure (𝒞 : LanguageFamily) : LanguageFamily
  | base {α : Type} [Finite α] {L : Language α} : 𝒞 α L → coneClosure 𝒞 α L
  | hom {α β : Type} [Finite α] [Finite β] (h : Language.Hom α β) {L : Language α} :
      coneClosure 𝒞 α L → coneClosure 𝒞 β (L.image h)
  | preimage {α β : Type} [Finite α] [Finite β] (h : Language.Hom α β) {L : Language β} :
      coneClosure 𝒞 β L → coneClosure 𝒞 α (L.preimage h)
  | interReg {α : Type} [Finite α] {L R : Language α} :
      coneClosure 𝒞 α L → R.IsRegular → coneClosure 𝒞 α (L ⊓ R)

theorem isCone_coneClosure {𝒞 : LanguageFamily} (hne : HasNonempty 𝒞) :
    IsCone (coneClosure 𝒞) where
  hasNonempty := let ⟨α, hα, L, hL, hneL⟩ := hne; ⟨α, hα, L, .base hL, hneL⟩
  hom := coneClosure.hom
  preimage := coneClosure.preimage
  interReg := coneClosure.interReg

/-- Every cone is closed under rational transductions [MateescuSalomaa1997]. -/
theorem IsCone.closedUnderTransduction {𝒞 : LanguageFamily} (hC : IsCone 𝒞) :
    ClosedUnderTransduction 𝒞 := by
  intro α β _ _ T L hL
  obtain ⟨E, hE, h, g, R, hR, -, heq⟩ := T.exists_nivat_representation
  rw [heq L]
  exact hC.hom g (hC.interReg (hC.preimage h hL) hR)

/-- The cone closure of any family `𝒞` equals the family of all rational-transduction images of
languages in `𝒞` [MateescuSalomaa1997]. -/
theorem coneClosure_iff_transduction {𝒞 : LanguageFamily} {α : Type} [Finite α] {L : Language α} :
    coneClosure 𝒞 α L ↔
      ∃ (β : Type) (_ : Finite β) (L₀ : Language β) (T : RationalTransducer β α),
        𝒞 β L₀ ∧ T.apply L₀ = L := by
  constructor
  · intro h
    induction h with
    | @base α _ L hL =>
      refine ⟨α, inferInstance, L, RationalTransducer.ofHom (Language.Hom.lift fun a => [a]),
        hL, ?_⟩
      rw [RationalTransducer.apply_ofHom]
      ext w
      simp [Language.mem_image, Language.Hom.lift_eq_flatMap]
    | hom f _ ih =>
      obtain ⟨β, hβ, L₀, T, hL₀, rfl⟩ := ih
      exact ⟨β, hβ, L₀, T.comp (RationalTransducer.ofHom f), hL₀, by
        rw [RationalTransducer.apply_comp, RationalTransducer.apply_ofHom]⟩
    | preimage f _ ih =>
      obtain ⟨β, hβ, L₀, T, hL₀, rfl⟩ := ih
      exact ⟨β, hβ, L₀, T.comp (RationalTransducer.ofPreimage f), hL₀, by
        rw [RationalTransducer.apply_comp, RationalTransducer.apply_ofPreimage]⟩
    | interReg _ hR ih =>
      obtain ⟨β, hβ, L₀, T, hL₀, rfl⟩ := ih
      obtain ⟨TR, hTR⟩ := RationalTransducer.exists_ofInterRegular hR
      exact ⟨β, hβ, L₀, T.comp TR, hL₀, by rw [RationalTransducer.apply_comp, hTR]⟩
  · rintro ⟨β, hβ, L₀, T, hL₀, rfl⟩
    obtain ⟨E, hE, h, g, R, hR, -, heq⟩ := T.exists_nivat_representation
    rw [heq L₀]
    exact .hom g (.interReg (.preimage h (.base hL₀)) hR)

/-- The cone closure of any family `𝒞` equals the family of Nivat-form languages `g(h⁻¹(L₀) ∩ R)`
with `L₀ ∈ 𝒞` and `R` regular [MateescuSalomaa1997]. -/
theorem coneClosure_iff_nivat {𝒞 : LanguageFamily} {α : Type} [Finite α] {L : Language α} :
    coneClosure 𝒞 α L ↔
      ∃ (β E : Type) (_ : Finite β) (_ : Finite E) (L₀ : Language β)
        (h : Language.Hom E β) (g : Language.Hom E α) (R : Language E),
        𝒞 β L₀ ∧ R.IsRegular ∧ (L₀.preimage h ⊓ R).image g = L := by
  constructor
  · intro hc
    obtain ⟨β, hβ, L₀, T, hL₀, rfl⟩ := coneClosure_iff_transduction.mp hc
    obtain ⟨E, hE, h, g, R, hR, -, heq⟩ := T.exists_nivat_representation
    exact ⟨β, E, hβ, hE, L₀, h, g, R, hL₀, hR, (heq L₀).symm⟩
  · rintro ⟨β, E, hβ, hE, L₀, h, g, R, hL₀, hR, rfl⟩
    exact .hom g (.interReg (.preimage h (.base hL₀)) hR)

/-! ### Full AFL closure = regular closure of cone closure -/

/-- Regular-operations closure `Cl_Reg(𝒞)`: smallest language family containing `𝒞` and closed
under union, catenation, and Kleene `*` [MateescuSalomaa1997]. -/
inductive regClosure (𝒞 : LanguageFamily) : LanguageFamily
  | base {α : Type} [Finite α] {L : Language α} : 𝒞 α L → regClosure 𝒞 α L
  | add {α : Type} [Finite α] {L₁ L₂ : Language α} :
      regClosure 𝒞 α L₁ → regClosure 𝒞 α L₂ → regClosure 𝒞 α (L₁ + L₂)
  | mul {α : Type} [Finite α] {L₁ L₂ : Language α} :
      regClosure 𝒞 α L₁ → regClosure 𝒞 α L₂ → regClosure 𝒞 α (L₁ * L₂)
  | kstar {α : Type} [Finite α] {L : Language α} :
      regClosure 𝒞 α L → regClosure 𝒞 α (L∗)

/-- Full AFL closure `Cl_fAFL(𝒞)`: smallest language family containing `𝒞` and closed under union,
catenation, Kleene `*`, morphism, inverse morphism, and intersection with regular languages
[MateescuSalomaa1997]. -/
inductive fullAFLClosure (𝒞 : LanguageFamily) : LanguageFamily
  | base {α : Type} [Finite α] {L : Language α} : 𝒞 α L → fullAFLClosure 𝒞 α L
  | add {α : Type} [Finite α] {L₁ L₂ : Language α} :
      fullAFLClosure 𝒞 α L₁ → fullAFLClosure 𝒞 α L₂ → fullAFLClosure 𝒞 α (L₁ + L₂)
  | mul {α : Type} [Finite α] {L₁ L₂ : Language α} :
      fullAFLClosure 𝒞 α L₁ → fullAFLClosure 𝒞 α L₂ → fullAFLClosure 𝒞 α (L₁ * L₂)
  | kstar {α : Type} [Finite α] {L : Language α} :
      fullAFLClosure 𝒞 α L → fullAFLClosure 𝒞 α (L∗)
  | hom {α β : Type} [Finite α] [Finite β] (h : Language.Hom α β) {L : Language α} :
      fullAFLClosure 𝒞 α L → fullAFLClosure 𝒞 β (L.image h)
  | preimage {α β : Type} [Finite α] [Finite β] (h : Language.Hom α β) {L : Language β} :
      fullAFLClosure 𝒞 β L → fullAFLClosure 𝒞 α (L.preimage h)
  | interReg {α : Type} [Finite α] {L R : Language α} :
      fullAFLClosure 𝒞 α L → R.IsRegular → fullAFLClosure 𝒞 α (L ⊓ R)

private theorem regClosure_biSup {𝒞 : LanguageFamily}
    (h0 : ∀ {β : Type} [Finite β], regClosure 𝒞 β 0)
    {ι β : Type} [Finite β] (s : Finset ι) {f : ι → Language β}
    (hf : ∀ i ∈ s, regClosure 𝒞 β (f i)) : regClosure 𝒞 β (⨆ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (⨆ i ∈ (∅ : Finset ι), f i) = 0 := by
      ext w
      simp only [Language.mem_iSup, Finset.notMem_empty, IsEmpty.exists_iff]
      exact iff_of_false (fun ⟨_, h⟩ => h) (Language.notMem_zero w)
    rw [heq]
    exact h0
  | @insert i s hi ih =>
    have heq : (⨆ j ∈ insert i s, f j) = f i + ⨆ j ∈ s, f j := by
      ext w
      rw [Language.mem_add]
      simp only [Language.mem_iSup, Finset.mem_insert]
      exact ⟨fun ⟨j, hj, h⟩ => hj.elim (fun hji => .inl (hji ▸ h)) (fun hjs => .inr ⟨j, hjs, h⟩),
        fun h => h.elim (fun hi' => ⟨i, .inl rfl, hi'⟩) (fun ⟨j, hjs, hj⟩ => ⟨j, .inr hjs, hj⟩)⟩
    rw [heq]
    exact .add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Nonempty state-constrained paths through a language matrix `A : Q → Q → Language β`: words
generated by `k + 1` consecutive matrix entries whose intermediate states lie in `S`. -/
private inductive MatrixPath {Q β : Type} (A : Q → Q → Language β) (S : Finset Q) :
    Q → Q → List β → Prop
  | single {s s' : Q} {v : List β} : v ∈ A s s' → MatrixPath A S s s' v
  | cons {s q s' : Q} {v₁ v₂ : List β} :
      q ∈ S → v₁ ∈ A s q → MatrixPath A S q s' v₂ → MatrixPath A S s s' (v₁ ++ v₂)

private def matrixPathLang {Q β : Type} (A : Q → Q → Language β) (S : Finset Q) (s s' : Q) :
    Language β :=
  {v | MatrixPath A S s s' v}

private theorem matrixPath_trans {Q β : Type} {A : Q → Q → Language β} {S : Finset Q}
    {s q s' : Q} {v₁ v₂ : List β} (hq : q ∈ S)
    (h₁ : MatrixPath A S s q v₁) (h₂ : MatrixPath A S q s' v₂) :
    MatrixPath A S s s' (v₁ ++ v₂) := by
  induction h₁ with
  | single hv => exact .cons hq hv h₂
  | cons hr hv _ ih =>
    simpa [List.append_assoc] using MatrixPath.cons hr hv (ih hq h₂)

private theorem matrixPath_mono {Q β : Type} {A : Q → Q → Language β} {S₁ S₂ : Finset Q}
    (hsub : S₁ ⊆ S₂) {s s' : Q} {v : List β} (h : MatrixPath A S₁ s s' v) :
    MatrixPath A S₂ s s' v := by
  induction h with
  | single hv => exact .single hv
  | cons hq hv _ ih => exact .cons (hsub hq) hv ih

private theorem matrixPathLang_insert {Q β : Type} [DecidableEq Q] (A : Q → Q → Language β)
    (r : Q) (S : Finset Q) (s s' : Q) :
    matrixPathLang A (insert r S) s s' =
      matrixPathLang A S s s' +
        (matrixPathLang A S s r * (matrixPathLang A S r r)∗ * matrixPathLang A S r s') := by
  ext v
  simp only [Language.mem_add, Language.mem_mul, Language.mem_kstar]
  change MatrixPath A (insert r S) s s' v ↔
    MatrixPath A S s s' v ∨
      ∃ u, (∃ p, MatrixPath A S s r p ∧
        ∃ mid, (∃ ls : List (List β), mid = ls.flatten ∧ ∀ x ∈ ls, MatrixPath A S r r x) ∧
          p ++ mid = u) ∧
        ∃ t, MatrixPath A S r s' t ∧ u ++ t = v
  constructor
  · intro h
    induction h with
    | single hv => exact .inl (.single hv)
    | @cons a q b v₁ v₂ hq hv₁ _ ih =>
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · rcases ih with hno | ⟨u, ⟨p, hp, l, ⟨ls, rfl, hls⟩, rfl⟩, t, ht, rfl⟩
        · exact .inr ⟨v₁, ⟨v₁, .single hv₁, [], ⟨[], rfl, fun _ h => nomatch h⟩, by simp⟩,
            v₂, hno, rfl⟩
        · refine .inr ⟨v₁ ++ (p ++ ls.flatten),
            ⟨v₁, .single hv₁, p ++ ls.flatten, ⟨p :: ls, by simp, fun x hx => ?_⟩, rfl⟩,
            t, ht, by simp [List.append_assoc]⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hp
          · exact hls x hx
      · rcases ih with hno | ⟨u, ⟨p, hp, mid, hmid, rfl⟩, t, ht, rfl⟩
        · exact .inl (.cons hqS hv₁ hno)
        · exact .inr ⟨(v₁ ++ p) ++ mid,
            ⟨v₁ ++ p, .cons hqS hv₁ hp, mid, hmid, rfl⟩,
            t, ht, by simp [List.append_assoc]⟩
  · rintro (hno | ⟨_, ⟨p, hp, mid, ⟨ls, rfl, hls⟩, rfl⟩, t, ht, rfl⟩)
    · exact matrixPath_mono (Finset.subset_insert r S) hno
    · have hp' : MatrixPath A (insert r S) s r p :=
        matrixPath_mono (Finset.subset_insert r S) hp
      have ht' : MatrixPath A (insert r S) r s' t :=
        matrixPath_mono (Finset.subset_insert r S) ht
      have hmid_t : MatrixPath A (insert r S) r s' (ls.flatten ++ t) := by
        induction ls with
        | nil => simpa using ht'
        | cons x ls ih =>
          have hx : MatrixPath A (insert r S) r r x :=
            matrixPath_mono (Finset.subset_insert r S) (hls x List.mem_cons_self)
          have hrest := ih fun y hy => hls y (List.mem_cons_of_mem _ hy)
          simpa [List.append_assoc] using matrixPath_trans (Finset.mem_insert_self r S) hx hrest
      simpa [List.append_assoc] using matrixPath_trans (Finset.mem_insert_self r S) hp' hmid_t

private theorem regClosure_matrixPath {𝒞 : LanguageFamily} {Q β : Type} [Finite β]
    {A : Q → Q → Language β} (hA : ∀ s s', regClosure 𝒞 β (A s s'))
    (S : Finset Q) (s s' : Q) :
    regClosure 𝒞 β (matrixPathLang A S s s') := by
  classical
  induction S using Finset.induction_on generalizing s s' with
  | empty =>
    have heq : matrixPathLang A ∅ s s' = A s s' := by
      ext v
      exact ⟨fun h => (by cases h with | single hv => exact hv | cons hq => cases hq),
        MatrixPath.single⟩
    exact heq ▸ hA s s'
  | @insert r S hr ih =>
    rw [matrixPathLang_insert]
    exact .add (ih s s') (.mul (.mul (ih s r) (.kstar (ih r r))) (ih r s'))

private theorem regClosure_coneClosure_transduction {𝒞 : LanguageFamily} (hne : HasNonempty 𝒞) :
    ClosedUnderTransduction (regClosure (coneClosure 𝒞)) := by
  have hCone : IsCone (coneClosure 𝒞) := isCone_coneClosure hne
  have h0 : ∀ {β : Type} [Finite β], regClosure (coneClosure 𝒞) β 0 := fun {_ _} =>
    .base (hCone.mem_of_isRegular Cslib.Language.IsRegular.zero)
  have hbetween : ∀ {α : Type} [Finite α] {L : Language α}, regClosure (coneClosure 𝒞) α L →
      ∀ {β : Type} [Finite β] (T : RationalTransducer α β) (s s' : T.State),
        regClosure (coneClosure 𝒞) β ((T.between s s').apply L) := by
    intro α _ L hL
    induction hL with
    | base hc => exact fun T s s' => .base (hCone.closedUnderTransduction (T.between s s') hc)
    | add _ _ ih₁ ih₂ =>
      intro β _ T s s'
      rw [RationalTransducer.apply_add]
      exact .add (ih₁ T s s') (ih₂ T s s')
    | @mul α _ L₁ L₂ _ _ ih₁ ih₂ =>
      intro β _ T s s'
      let _ : Fintype T.State := Fintype.ofFinite T.State
      rw [RationalTransducer.apply_between_mul,
        show (⨆ r : T.State, (T.between s r).apply L₁ * (T.between r s').apply L₂) =
            ⨆ r ∈ (Finset.univ : Finset T.State),
              (T.between s r).apply L₁ * (T.between r s').apply L₂ from
          Set.ext fun _ => by simp]
      exact regClosure_biSup h0 Finset.univ fun r _ => .mul (ih₁ T s r) (ih₂ T r s')
    | @kstar α _ L _ ih =>
      intro β _ T s s'
      let _ : Fintype T.State := Fintype.ofFinite T.State
      let A : T.State → T.State → Language β := fun q₁ q₂ => (T.between q₁ q₂).apply L
      have hpath_eq : (T.between s s').apply (L * L∗) = matrixPathLang A Finset.univ s s' := by
        ext v
        simp only [RationalTransducer.mem_apply, RationalTransducer.translates_between_iff]
        constructor
        · rintro ⟨u, hu, hrun⟩
          obtain ⟨u₁, hu₁, _, ⟨ls, rfl, hls⟩, rfl⟩ := Language.mem_mul.mp hu
          have hchain : ∀ (w : List α) (ws : List (List α)) (q : T.State) (v : List β),
              w ∈ L → (∀ x ∈ ws, x ∈ L) → T.Run q s' (w :: ws).flatten v →
              MatrixPath A Finset.univ q s' v := by
            intro w ws
            induction ws generalizing w with
            | nil =>
              intro q v hw _ hrun'
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hrun'
              exact .single ⟨w, hw, T.translates_between_iff.mpr hrun'⟩
            | cons w' ws' ihw =>
              intro q v hw hmem hrun'
              obtain ⟨r, v₁, v₂, rfl, h1, h2⟩ := T.run_mul_iff.mp (by simpa using hrun')
              exact .cons (Finset.mem_univ r) ⟨w, hw, T.translates_between_iff.mpr h1⟩
                (ihw w' r v₂ (hmem w' List.mem_cons_self)
                  (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) h2)
          exact hchain u₁ ls s v hu₁ hls (by simpa using hrun)
        · intro hp
          induction hp with
          | single hv =>
            obtain ⟨u, hu, hrun⟩ := hv
            exact ⟨u, Language.mem_mul.mpr
              ⟨u, hu, [], by rw [← Language.one_add_self_mul_kstar_eq_kstar]; exact .inl rfl,
                by simp⟩,
              T.translates_between_iff.mp hrun⟩
          | cons _ hv _ ihp =>
            obtain ⟨u₁, hu₁, hrun₁⟩ := hv
            obtain ⟨u₂, hu₂, hrun₂⟩ := ihp
            have hu₂_ks : u₂ ∈ L∗ := by
              rw [← Language.one_add_self_mul_kstar_eq_kstar]
              exact .inr hu₂
            exact ⟨u₁ ++ u₂, Language.mem_mul.mpr ⟨u₁, hu₁, u₂, hu₂_ks, rfl⟩,
              (T.translates_between_iff.mp hrun₁).trans hrun₂⟩
      rw [← Language.one_add_self_mul_kstar_eq_kstar, RationalTransducer.apply_add, hpath_eq]
      exact .add (.base (hCone.closedUnderTransduction (T.between s s')
        (hCone.mem_of_isRegular Cslib.Language.IsRegular.one)))
        (regClosure_matrixPath (fun q₁ q₂ => ih T q₁ q₂) Finset.univ s s')
  intro α β _ _ T L hL
  classical
  let _ : Fintype T.State := Fintype.ofFinite T.State
  rw [T.apply_eq_iSup_between,
    show (⨆ sf ∈ T.accept, (T.between T.start sf).apply L) =
        ⨆ sf ∈ Finset.univ.filter (· ∈ T.accept), (T.between T.start sf).apply L from
      Set.ext fun _ => by simp]
  exact regClosure_biSup h0 _ fun sf _ => hbetween hL T T.start sf

/-- For any language family `𝒞` possessing a nonempty language, the full AFL closure of `𝒞` is
obtained by first closing `𝒞` under rational transductions (equivalently, cone operations) and then
closing under the regular operations (union, catenation, Kleene `*`) [MateescuSalomaa1997]. -/
theorem fullAFLClosure_iff_regClosure_coneClosure {𝒞 : LanguageFamily} (hne : HasNonempty 𝒞)
    {α : Type} [Finite α] {L : Language α} :
    fullAFLClosure 𝒞 α L ↔ regClosure (coneClosure 𝒞) α L := by
  have htr : ClosedUnderTransduction (regClosure (coneClosure 𝒞)) :=
    regClosure_coneClosure_transduction hne
  constructor
  · intro h
    induction h with
    | base hL => exact .base (.base hL)
    | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
    | mul _ _ ih₁ ih₂ => exact .mul ih₁ ih₂
    | kstar _ ih => exact .kstar ih
    | hom f _ ih =>
      rw [← RationalTransducer.apply_ofHom f]
      exact htr (RationalTransducer.ofHom f) ih
    | preimage f _ ih =>
      rw [← RationalTransducer.apply_ofPreimage f]
      exact htr (RationalTransducer.ofPreimage f) ih
    | interReg _ hR ih =>
      obtain ⟨T, hT⟩ := RationalTransducer.exists_ofInterRegular hR
      rw [← hT]
      exact htr T ih
  · intro h
    induction h with
    | base hc =>
      induction hc with
      | base hL => exact .base hL
      | hom f _ ih => exact .hom f ih
      | preimage f _ ih => exact .preimage f ih
      | interReg _ hR ih => exact .interReg ih hR
    | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
    | mul _ _ ih₁ ih₂ => exact .mul ih₁ ih₂
    | kstar _ ih => exact .kstar ih

/-! ### Concrete full AFL instances: regular and type-0 languages -/

/-- The family of regular languages over finite alphabets. -/
@[expose] def regular : LanguageFamily :=
  fun _ _ L => L.IsRegular

/-- The family of regular languages is a full AFL. -/
theorem regular_isFullAFL : IsFullAFL regular where
  hasNonempty := ⟨Unit, inferInstance, 1, Cslib.Language.IsRegular.one, ⟨[], rfl⟩⟩
  hom f _ hL := Cslib.Language.IsRegular.image f hL
  preimage f _ hL := Cslib.Language.IsRegular.preimage f hL
  interReg hL hR := Cslib.Language.IsRegular.inf hL hR
  add h₁ h₂ := Cslib.Language.IsRegular.add h₁ h₂
  kstar hL := Cslib.Language.IsRegular.kstar hL

/-- The family of phrase-structure (type 0 / recursively enumerable) languages over finite
alphabets. -/
@[expose] def type0 : LanguageFamily :=
  fun _ _ L => Cslib.ForMathlib.Language.IsType0 L

open Cslib.ForMathlib.Language in
/-- The family `ℒ₀` of phrase-structure (type 0 / recursively enumerable) languages is a full AFL
[MateescuSalomaa1997]. -/
theorem type0_isFullAFL : IsFullAFL type0 :=
  { hasNonempty := ⟨Unit, inferInstance, 1,
      IsRegular.isType0 (T := Unit) Cslib.Language.IsRegular.one, ⟨[], rfl⟩⟩
    hom := fun f _ => IsType0.image f
    preimage := fun f _ => IsType0.preimage f
    interReg := IsType0.inter_regular
    add := IsType0.add
    kstar := IsType0.kstar }

end LanguageFamily

end Cslib
