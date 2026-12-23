/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.OmegaCodes

/-!
# Unique decodability of encodings of left-infinite and bi-infinite words

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §5, Definitions 5.1 and 5.3] call an
encoding `f : X → Y⁺` *uniquely η-decodable* if every η-word over `Y` that is an `f`-encoding of
some η-word over `X` is the `f`-encoding of only one η-word over `X`; for a mapping `f`, a word
schema `y` is an `f`-encoding of `x` if `y` has a factorization `φ` over `f(X)` with the index
set of `x` and `φ(i) = f(x(i))`. Theorem 5.1 (p. 544) states that `f` is uniquely η-decodable if
and only if `f` is injective and `f(X)` is an η-code. The cases η = * and η = ω are
`Cslib.Language.injective_languageHom_lift_iff` and `Cslib.Language.injective_flatten_map_iff`.
This file proves the remaining infinite cases:

* η = −ω (`injective_flatten_map_reverse_iff`). A left-infinite word `⋯ x(-2) x(-1) x(0)` is
  represented, read from the right, by the ω-sequence `s` with `s k = x(-k)`, as in the
  definition of (−ω)-codes (`IsNegOmegaCode`). Its encoding `⋯ f(x(-1)) f(x(0))`, read from the
  right, is the concatenation of the reversed words `(f (s k)).reverse`. Since the index set
  `-ω` admits no nontrivial shift (p. 517), unique decodability is injectivity of this map.
* η = ζ (`isUniquelyZetaDecodable_iff`). Bi-infinite words are maps `ℤ → α` taken up to a shift
  of the positions, so `f` is uniquely ζ-decodable (`IsUniquelyZetaDecodable`) if any two
  bi-infinite words `x`, `x'` over `β` for which `f ∘ x` and `f ∘ x'` are factorizations of the
  same bi-infinite word `y` (`zetaFactorizations`) differ only by a shift.

The note after Theorem 5.1 says that unique ζ-decodability implies unique ω- and (−ω)-
decodability (`IsUniquelyZetaDecodable.injective_flatten_map`,
`IsUniquelyZetaDecodable.injective_flatten_map_reverse`).
-/

@[expose] public section

namespace Cslib.Language

open Cslib.ωSequence

variable {α β : Type*} [Inhabited α]

/-- **[JurgensenKonstantinidis1997, Theorem 5.1, η = −ω]** An encoding `f : β → Y⁺` is uniquely
(−ω)-decodable if and only if `f` is injective and its image is a (−ω)-code. A left-infinite word
`⋯ x(-1) x(0)` over `β` is the ω-sequence `s` with `s k = x(-k)`, and its encoding
`⋯ f(x(-1)) f(x(0))`, read from the right, is `(s.map fun b => (f b).reverse).flatten`. -/
theorem injective_flatten_map_reverse_iff {f : β → List α} (hf : ∀ b, f b ≠ []) :
    Function.Injective (fun s : ωSequence β => (s.map fun b => (f b).reverse).flatten) ↔
      Function.Injective f ∧ IsNegOmegaCode (Set.range f) := by
  rw [injective_flatten_map_iff (f := fun b => (f b).reverse) (by simpa using hf)]
  have hr : Set.range (fun b => (f b).reverse) = _root_.Language.reverse (Set.range f) := by
    ext w
    change _ ↔ w.reverse ∈ Set.range f
    simp [List.reverse_eq_iff]
  rw [hr]
  exact and_congr_left' (List.reverse_injective.of_comp_iff f)

/-- An encoding `f : β → Y⁺` is *uniquely ζ-decodable* [JurgensenKonstantinidis1997,
Definitions 5.1 and 5.3, η = ζ] if a bi-infinite word `y` over `α` is the `f`-encoding of at most
one bi-infinite word over `β` up to equivalence: whenever `f ∘ x` and `f ∘ x'` are
factorizations of `y` over the image of `f`, `x` and `x'` differ by a shift of the positions.
The definition is meant for `f : β → Y⁺`; the theorems below assume `∀ b, f b ≠ []`. -/
def IsUniquelyZetaDecodable (f : β → List α) : Prop :=
  ∀ (y : ℤ → α) (x x' : ℤ → β), f ∘ x ∈ zetaFactorizations (Set.range f) y →
    f ∘ x' ∈ zetaFactorizations (Set.range f) y → ∃ n : ℤ, ∀ i, x i = x' (n + i)

/-- **[JurgensenKonstantinidis1997, Theorem 5.1, η = ζ]** An encoding `f : β → Y⁺` is uniquely
ζ-decodable if and only if `f` is injective and its image is a ζ-code. -/
theorem isUniquelyZetaDecodable_iff {f : β → List α} (hf : ∀ b, f b ≠ []) :
    IsUniquelyZetaDecodable f ↔ Function.Injective f ∧ IsZetaCode (Set.range f) := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, ⟨fun ⟨b, hb⟩ => hf b hb, fun y φ hφ φ' hφ' => ?_⟩⟩
    · have hx : f ∘ (fun _ : ℤ => a) ∈
          zetaFactorizations (Set.range f) (zetaFlatten (f ∘ fun _ : ℤ => a)) :=
        ⟨fun _ => ⟨a, rfl⟩, 0, fun i => by rw [zero_add]⟩
      have hx' : f ∘ (fun _ : ℤ => b) = f ∘ (fun _ : ℤ => a) := funext fun _ => hab.symm
      obtain ⟨n, hn⟩ := h _ (fun _ => a) (fun _ => b) hx (by rw [hx']; exact hx)
      exact hn 0
    · choose x hx using hφ.1
      choose x' hx' using hφ'.1
      obtain rfl : φ = f ∘ x := funext fun i => (hx i).symm
      obtain rfl : φ' = f ∘ x' := funext fun i => (hx' i).symm
      obtain ⟨n, hn⟩ := h y x x' hφ hφ'
      exact ⟨n, fun i => by simp only [Function.comp_apply, hn i]⟩
  · rintro ⟨hinj, hK⟩ y x x' hx hx'
    obtain ⟨n, hn⟩ := hK.2 y _ hx _ hx'
    exact ⟨n, fun i => hinj (hn i)⟩

/-- **[JurgensenKonstantinidis1997, §5, p. 544]** A uniquely ζ-decodable encoding is uniquely
ω-decodable. -/
theorem IsUniquelyZetaDecodable.injective_flatten_map {f : β → List α}
    (h : IsUniquelyZetaDecodable f) (hf : ∀ b, f b ≠ []) :
    Function.Injective (fun s : ωSequence β => (s.map f).flatten) :=
  have h' := (isUniquelyZetaDecodable_iff hf).mp h
  (injective_flatten_map_iff hf).mpr ⟨h'.1, h'.2.isOmegaCode⟩

/-- **[JurgensenKonstantinidis1997, §5, p. 544]** A uniquely ζ-decodable encoding is uniquely
(−ω)-decodable. -/
theorem IsUniquelyZetaDecodable.injective_flatten_map_reverse {f : β → List α}
    (h : IsUniquelyZetaDecodable f) (hf : ∀ b, f b ≠ []) :
    Function.Injective (fun s : ωSequence β => (s.map fun b => (f b).reverse).flatten) :=
  have h' := (isUniquelyZetaDecodable_iff hf).mp h
  (injective_flatten_map_reverse_iff hf).mpr ⟨h'.1, h'.2.isNegOmegaCode⟩

end Cslib.Language
