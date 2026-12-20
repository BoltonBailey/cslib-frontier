/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BooleanQuotient
public import CslibFrontier.Logics.Propositional.SemanticDerivation
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.Field.ZMod

/-!
# Semantic polynomial calculus over `ZMod 2`

A line of **semantic polynomial calculus** is a function on the cube, and a line follows from two
earlier ones whenever it vanishes wherever both of them do (Section 2.2 of the ECCC preprint
TR26-316 [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]). Over `ZMod 2` a line is determined
by the set where it vanishes (`Cslib.Logic.PL.SemanticPC.injective_setOf_eq_zero`), so refutations
here are semantic refutations (`Cslib.Logic.PL.IsSemanticRefutation`) from the zero sets of the
axioms whose lines are zero sets of functions of degree at most `d`
(`Cslib.Logic.PL.SemanticPC.RefutableInDegree`). Equal premises cover inferences from one line, and
a derivation may also use the zero function. The empty set is the zero set of the constant `1`
only.

On the cube, semantic polynomial calculus of degree `d` is simulated by polynomial calculus of
degree `3 d`. This is Lemma 2.1 of the report: if `g` vanishes wherever `f₁` and `f₂` do, then
`g = g (1 + f₂) f₁ + g f₂` (`Cslib.Logic.PL.SemanticPC.exists_eq_mul_add_mul`), so `g` is
derivable from `f₁` and `f₂` in degree `3 d`
(`Cslib.Logic.PL.SemanticPC.mem_cubeDerivable_of_semantic`). Applying this to every inference
shows that every line of a semantic derivation with lines of degree at most `d` is derivable in
degree `3 d` (`Cslib.Logic.PL.SemanticPC.mem_cubeDerivable_of_isSemanticDerivation`). So a semantic
refutation gives a polynomial calculus refutation of degree `3 d` on the cube
(`Cslib.Logic.PL.SemanticPC.RefutableInDegree.one_mem_cubeDerivable`). With finitely many variables
it also gives a formal refutation from polynomials with the Boolean axioms, of degree at most
`e + 1`, for every `e ≥ 3 d` such that those polynomials have total degree at most `e + 1`
(`Cslib.Logic.PL.SemanticPC.RefutableInDegree.pc_refutableInDegree`).

Modulo an ideal `I`, the same holds on the common zeros of `I`, which is Lemma 4.10 of the report:
there, `g - (g (1 + f₂) f₁ + g f₂)` vanishes at every common zero of `I`, so lies in `I`
(`Cslib.Logic.PL.SemanticPC.mem_ideal_of_forall_eq_zero`), and `g` is derivable modulo `I` in
degree `3 d` (`Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_semantic`,
`Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_isSemanticDerivation`).

## Main definitions

* `Cslib.Logic.PL.SemanticPC.RefutableInDegree`: semantic refutations of bounded degree.

## Main results

* `Cslib.Logic.PL.SemanticPC.exists_eq_mul_add_mul`,
  `Cslib.Logic.PL.SemanticPC.mem_cubeDerivable_of_semantic`: one semantic inference in polynomial
  calculus.
* `Cslib.Logic.PL.SemanticPC.mem_cubeDerivable_of_isSemanticDerivation`: the simulation of
  derivations.
* `Cslib.Logic.PL.SemanticPC.RefutableInDegree.one_mem_cubeDerivable`,
  `Cslib.Logic.PL.SemanticPC.RefutableInDegree.pc_refutableInDegree`: the simulation of
  refutations.
* `Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_semantic`,
  `Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_isSemanticDerivation`: the simulation
  modulo an ideal, Lemma 4.10.
* `Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_mul_lines`: Lemma 4.10 along a refutation
  multiplied by a function `f`, which derives `f`.
* `Cslib.Logic.PL.SemanticPC.one_mem_cubeDerivableModulo_of_indicator`,
  `Cslib.Logic.PL.SemanticPC.one_mem_cubeDerivable_of_forall_exists_ne_zero`: with point indicators
  of degree at most `D`, axioms of degree at most `d₀` without a common zero are refuted in degree
  `d₀ + D`; on `n` variables, `D = n`.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open MvPolynomial Cslib.BitString Cslib.Logic.PL.Algebraic Cslib.Logic.PL.PC

variable {V : Type*} {F : Set ((V → Bool) → ZMod 2)} {f₁ f₂ g : (V → Bool) → ZMod 2} {d : ℕ}

/-- Over `ZMod 2` a function is determined by the set where it vanishes. -/
theorem injective_setOf_eq_zero {α : Type*} :
    Function.Injective fun f : α → ZMod 2 => {x | f x = 0} := by
  have key : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  exact fun f g h => funext fun x => key _ _ (Set.ext_iff.1 h x)

/-- The functions `F` have a **semantic polynomial calculus refutation of degree at most `d`**: a
semantic refutation from the zero sets of the functions in `F` whose lines are the zero sets of
functions of degree at most `d`. -/
@[expose] def RefutableInDegree (F : Set ((V → Bool) → ZMod 2)) (d : ℕ) : Prop :=
  ∃ (k : ℕ) (L : Fin k → (V → Bool) → ZMod 2), (∀ j, L j ∈ lowDegree (ZMod 2) V d) ∧
    IsSemanticRefutation ((fun f => {x | f x = 0}) '' F) fun j => {x | L j x = 0}

/-- If `g` vanishes wherever `f₁` and `f₂` do, and `f₂` and `g` have degree at most `d`, then
`g = h₁ f₁ + h₂ f₂` with `h₁` and `h₂` of degree at most `2 d`: one may take `h₁ = g (1 + f₂)` and
`h₂ = g`. -/
theorem exists_eq_mul_add_mul (hf₂ : f₂ ∈ lowDegree (ZMod 2) V d)
    (hg : g ∈ lowDegree (ZMod 2) V d) (h : ∀ x, f₁ x = 0 → f₂ x = 0 → g x = 0) :
    ∃ h₁ ∈ lowDegree (ZMod 2) V (2 * d), ∃ h₂ ∈ lowDegree (ZMod 2) V (2 * d),
      g = h₁ * f₁ + h₂ * f₂ :=
  ⟨g * (1 + f₂), Nat.two_mul d ▸ mul_mem_lowDegree hg (add_mem (one_mem_lowDegree d) hf₂),
    g, lowDegree_mono (by omega) hg, funext fun x =>
      (by decide : ∀ a b c : ZMod 2, (a = 0 → b = 0 → c = 0) →
        c = c * (1 + b) * a + c * b) _ _ _ (h x)⟩

/-- **One semantic inference in polynomial calculus.** Let `f₁`, `f₂` and `g` have degree at most
`d`, and let `g` vanish wherever `f₁` and `f₂` do. If `f₁` and `f₂` are derivable in degree `3 d`
on the cube, so is `g`. -/
theorem mem_cubeDerivable_of_semantic (h₁ : f₁ ∈ cubeDerivable F (3 * d))
    (hf₁ : f₁ ∈ lowDegree (ZMod 2) V d) (h₂ : f₂ ∈ cubeDerivable F (3 * d))
    (hf₂ : f₂ ∈ lowDegree (ZMod 2) V d) (hg : g ∈ lowDegree (ZMod 2) V d)
    (h : ∀ x, f₁ x = 0 → f₂ x = 0 → g x = 0) : g ∈ cubeDerivable F (3 * d) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_eq_mul_add_mul hf₂ hg h
  exact add_mem (mul_mem_cubeDerivable h₁ hf₁ ha (by omega))
    (mul_mem_cubeDerivable h₂ hf₂ hb (by omega))

/-- **Polynomial calculus simulates semantic derivations**: every line of a semantic derivation
with lines of degree at most `d` is derivable, on the cube, in degree `3 d`. -/
theorem mem_cubeDerivable_of_isSemanticDerivation {k : ℕ} {L : Fin k → (V → Bool) → ZMod 2}
    (hL : ∀ j, L j ∈ lowDegree (ZMod 2) V d)
    (hder : IsSemanticDerivation ((fun f => {x | f x = 0}) '' F) fun j => {x | L j x = 0})
    (j : Fin k) : L j ∈ cubeDerivable F (3 * d) := by
  induction j using WellFoundedLT.induction with | _ j ih => ?_
  rcases hder j with ⟨f, hf, hfL⟩ | huniv | ⟨i₁, i₂, h₁, h₂, hsub⟩
  · obtain rfl := injective_setOf_eq_zero hfL
    exact mem_cubeDerivable_of_mem hf (lowDegree_mono (by omega) (hL j))
  · exact (injective_setOf_eq_zero (huniv.trans (by simp)) : L j = 0) ▸ zero_mem _
  · exact mem_cubeDerivable_of_semantic (ih i₁ h₁) (hL i₁) (ih i₂ h₂) (hL i₂) (hL j)
      fun x hx₁ hx₂ => hsub ⟨hx₁, hx₂⟩

/-- **Polynomial calculus simulates semantic refutations**: a semantic refutation of degree at most
`d` gives a polynomial calculus refutation, on the cube, of degree at most `3 d`. -/
theorem RefutableInDegree.one_mem_cubeDerivable (h : RefutableInDegree F d) :
    (1 : (V → Bool) → ZMod 2) ∈ cubeDerivable F (3 * d) := by
  obtain ⟨k, L, hL, hder, j₀, hj₀⟩ := h
  have h1 : L j₀ = 1 := funext fun x =>
    ZMod.eq_one_of_ne_zero (Set.eq_empty_iff_forall_notMem.1 hj₀ x)
  exact h1 ▸ mem_cubeDerivable_of_isSemanticDerivation hL hder j₀

/-- A semantic refutation of degree at most `d` of the functions of inputs `G` gives a formal
polynomial calculus refutation of `G` with the Boolean axioms of degree at most `e + 1`, for every
`e ≥ 3 d` such that the inputs in `G` have degree at most `e + 1`. -/
theorem RefutableInDegree.pc_refutableInDegree [Fintype V] {G : List (MvPolynomial V (ZMod 2))}
    {e : ℕ} (h : RefutableInDegree (evalCubeHom V (ZMod 2) '' {g | g ∈ G}) d) (he : 3 * d ≤ e)
    (hG : ∀ g ∈ G, g.totalDegree ≤ e + 1) :
    PC.RefutableInDegree (G ++ boolAxioms V (ZMod 2)) (e + 1) :=
  PC.RefutableInDegree.of_one_mem_cubeDerivable hG
    (cubeDerivable_mono subset_rfl he h.one_mem_cubeDerivable)

/-! ### Modulo an ideal -/

/-- **An ideal of functions on a finite cube is determined by its common zeros**: a function that
vanishes at every common zero of `I` lies in `I`. The indicator of a point where some `e ∈ I` does
not vanish is a multiple of `e`. -/
theorem mem_ideal_of_forall_eq_zero [Finite V] {I : Ideal ((V → Bool) → ZMod 2)}
    {f : (V → Bool) → ZMod 2} (hf : ∀ x, (∀ e ∈ I, e x = 0) → f x = 0) : f ∈ I := by
  classical
  have := Fintype.ofFinite V
  rw [← Finset.univ_sum_single f]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : ∀ e ∈ I, e x = 0
  · simp [hf x hx]
  · obtain ⟨e, he, hex⟩ : ∃ e ∈ I, e x ≠ 0 := by simpa using hx
    exact (funext fun y => by grind [Pi.mul_apply, ZMod.eq_one_of_ne_zero hex] :
      Pi.single x (f x) = Pi.single x (f x) * e) ▸ I.mul_mem_left _ he

/-- **One semantic inference modulo an ideal**, Lemma 4.10 of
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. Let `f₁`, `f₂` and `g` have degree at most `d`,
and let `g` vanish at every common zero of `I` where `f₁` and `f₂` do. If `f₁` and `f₂` are
derivable modulo `I` in degree `3 d`, so is `g`: modulo `I`, `g = g (1 + f₂) f₁ + g f₂`. -/
theorem mem_cubeDerivableModulo_of_semantic [Finite V] {I : Ideal ((V → Bool) → ZMod 2)}
    (h₁ : f₁ ∈ cubeDerivableModulo I F (3 * d)) (hf₁ : f₁ ∈ lowDegree (ZMod 2) V d)
    (h₂ : f₂ ∈ cubeDerivableModulo I F (3 * d)) (hf₂ : f₂ ∈ lowDegree (ZMod 2) V d)
    (hg : g ∈ lowDegree (ZMod 2) V d)
    (h : ∀ x, (∀ e ∈ I, e x = 0) → f₁ x = 0 → f₂ x = 0 → g x = 0) :
    g ∈ cubeDerivableModulo I F (3 * d) :=
  mem_cubeDerivableModulo_of_sub_mem_of_mem
    (add_mem (mul_mem_cubeDerivableModulo h₁ hf₁
        (mul_mem_lowDegree hg (add_mem (one_mem_lowDegree d) hf₂)) (by omega))
      (mul_mem_cubeDerivableModulo h₂ hf₂ hg (by omega)))
    (lowDegree_mono (by omega) hg)
    (mem_ideal_of_forall_eq_zero fun x hx =>
      (by decide : ∀ a b c : ZMod 2, (a = 0 → b = 0 → c = 0) →
        c - (c * (1 + b) * a + c * b) = 0) _ _ _ (h x hx))

/-- Over `ZMod 2`, two values that vanish together are equal. -/
private theorem zmod_two_sub_eq_zero_of_iff {a b : ZMod 2} (h : a = 0 ↔ b = 0) : b - a = 0 := by
  revert a b
  decide

/-- **Polynomial calculus modulo an ideal simulates semantic derivations on its common zeros**,
Lemma 4.10 of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: every line of a semantic
derivation with lines of degree at most `d` is derivable modulo `I` in degree `3 d`. A line is read
through the set of common zeros of `I` where it vanishes, so an initial line is an axiom up to
congruence modulo `I`. -/
theorem mem_cubeDerivableModulo_of_isSemanticDerivation [Finite V]
    {I : Ideal ((V → Bool) → ZMod 2)} {k : ℕ} {L : Fin k → (V → Bool) → ZMod 2}
    (hL : ∀ j, L j ∈ lowDegree (ZMod 2) V d)
    (hder : IsSemanticDerivation ((fun f => {x | (∀ e ∈ I, e x = 0) → f x = 0}) '' F)
      fun j => {x | (∀ e ∈ I, e x = 0) → L j x = 0})
    (j : Fin k) : L j ∈ cubeDerivableModulo I F (3 * d) := by
  induction j using WellFoundedLT.induction with | _ j ih => ?_
  rcases hder j with ⟨f, hf, hfL⟩ | huniv | ⟨i₁, i₂, h₁, h₂, hsub⟩
  · exact mem_cubeDerivableModulo_of_sub_mem (Set.mem_insert_of_mem 0 hf)
      (lowDegree_mono (by omega) (hL j)) (mem_ideal_of_forall_eq_zero fun x hx =>
        zmod_two_sub_eq_zero_of_iff
          ⟨fun h => (Set.ext_iff.1 hfL x).1 (fun _ => h) hx,
           fun h => (Set.ext_iff.1 hfL x).2 (fun _ => h) hx⟩)
  · exact mem_cubeDerivableModulo_of_sub_mem (Set.mem_insert 0 F)
      (lowDegree_mono (by omega) (hL j)) (mem_ideal_of_forall_eq_zero fun x hx => by
        simpa using Set.eq_univ_iff_forall.1 huniv x hx)
  · exact mem_cubeDerivableModulo_of_semantic (ih i₁ h₁) (hL i₁) (ih i₂ h₂) (hL i₂) (hL j)
      fun x hx hx₁ hx₂ => hsub ⟨fun _ => hx₁, fun _ => hx₂⟩ hx

/-- **Lemma 4.10 along a refutation multiplied by `f`.** Let `f` have degree at most `k`, and let
every line `P j` of a semantic refutation of `F` on a set `Ω` of points containing the common zeros
of `I`, multiplied by `f`, be congruent modulo `I` to a function `Q j` of degree at most `k + d`.
Then polynomial calculus modulo `I` derives `f` from `F` in degree `3 (k + max d₀ d)`. -/
theorem mem_cubeDerivableModulo_of_mul_lines [Finite V]
    {I : Ideal ((V → Bool) → ZMod 2)} {Ω : Set (V → Bool)}
    (hΩ : ∀ x, (∀ e ∈ I, e x = 0) → x ∈ Ω) {d₀ k t : ℕ}
    (hF : ∀ g ∈ F, ∃ g' ∈ lowDegree (ZMod 2) V d₀, g' - g ∈ I) {f : (V → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) V k) {P Q : Fin t → (V → Bool) → ZMod 2}
    (hQ : ∀ j, Q j ∈ lowDegree (ZMod 2) V (k + d) ∧ f * P j - Q j ∈ I)
    (hπ : IsSemanticRefutation ((fun g => {x : Ω | g x = 0}) '' F)
      fun j => {x : Ω | P j x = 0}) :
    f ∈ cubeDerivableModulo I F (3 * (k + max d₀ d)) := by
  have hDQ (j : Fin t) : Q j ∈ lowDegree (ZMod 2) V (k + max d₀ d) :=
    lowDegree_mono (by omega) (hQ j).1
  have hval (x : V → Bool) (hx : ∀ e ∈ I, e x = 0) (j : Fin t) : Q j x = f x * P j x :=
    (sub_eq_zero.1 (hx _ (hQ j).2)).symm
  -- every line, multiplied by `f`, is derivable modulo `I`
  have hder (j : Fin t) : Q j ∈ cubeDerivableModulo I F (3 * (k + max d₀ d)) := by
    induction j using WellFoundedLT.induction with | _ j ih => ?_
    rcases hπ.1 j with ⟨g, hg, hgP⟩ | huniv | ⟨i₁, i₂, h₁, h₂, hsub⟩
    · obtain ⟨g', hg', hgg'⟩ := hF g hg
      refine mem_cubeDerivableModulo_of_sub_mem_of_mem
        (mul_mem_cubeDerivableModulo
          (mem_cubeDerivableModulo_of_sub_mem (Set.mem_insert_of_mem 0 hg)
            (lowDegree_mono (by omega) hg') hgg') hg' hf (by omega))
        (lowDegree_mono (by omega) (hQ j).1) (mem_ideal_of_forall_eq_zero fun x hx => by
          simp [hval x hx, sub_eq_zero.1 (hx _ hgg'),
            sub_eq_zero.1 (zmod_two_sub_eq_zero_of_iff (Set.ext_iff.1 hgP ⟨x, hΩ x hx⟩))])
    · exact mem_cubeDerivableModulo_of_sub_mem (Set.mem_insert 0 F)
        (lowDegree_mono (by omega) (hQ j).1) (mem_ideal_of_forall_eq_zero fun x hx => by
          simp [hval x hx, show P j x = 0 from Set.eq_univ_iff_forall.1 huniv ⟨x, hΩ x hx⟩])
    · refine mem_cubeDerivableModulo_of_semantic (ih i₁ h₁) (hDQ i₁) (ih i₂ h₂) (hDQ i₂) (hDQ j)
        fun x hx hx₁ hx₂ => ?_
      rw [hval x hx] at hx₁ hx₂ ⊢
      rcases eq_or_ne (f x) 0 with h0 | h0
      · simp [h0]
      · rw [show P j x = 0 from hsub (a := ⟨x, hΩ x hx⟩)
          ⟨(mul_eq_zero.1 hx₁).resolve_left h0, (mul_eq_zero.1 hx₂).resolve_left h0⟩, mul_zero]
  -- the last line is `1` on the points, so `f` is congruent to its multiple by `f`
  obtain ⟨j₀, hj₀⟩ := hπ.2
  exact mem_cubeDerivableModulo_of_sub_mem_of_mem (hder j₀) (lowDegree_mono (by omega) hf)
    (mem_ideal_of_forall_eq_zero fun x hx => by
      simp [hval x hx, ZMod.eq_one_of_ne_zero fun h =>
        Set.eq_empty_iff_forall_notMem.1 hj₀ ⟨x, hΩ x hx⟩ h])

/-- **A refutation from point indicators.** Let the axioms `F` have degree at most `d₀` modulo `I`
and no common zero among the common zeros of `I`, and let every common zero of `I` have an
indicator of degree at most `D` on the common zeros of `I`. Then polynomial calculus modulo `I`
refutes `F` in degree `d₀ + D`: modulo `I`, `1` is the sum over the common zeros `x` of the
indicator of `x` times an axiom that does not vanish at `x`. -/
theorem one_mem_cubeDerivableModulo_of_indicator [Finite V] {I : Ideal ((V → Bool) → ZMod 2)}
    {d₀ D : ℕ} (hF : ∀ f ∈ F, ∃ f' ∈ lowDegree (ZMod 2) V d₀, f' - f ∈ I)
    (hunsat : ∀ x, (∀ e ∈ I, e x = 0) → ∃ f ∈ F, f x ≠ 0)
    (hind : ∀ x, (∀ e ∈ I, e x = 0) → ∃ χ ∈ lowDegree (ZMod 2) V D,
      χ x = 1 ∧ ∀ y, (∀ e ∈ I, e y = 0) → y ≠ x → χ y = 0) :
    (1 : (V → Bool) → ZMod 2) ∈ cubeDerivableModulo I F (d₀ + D) := by
  classical
  have := Fintype.ofFinite V
  have hpt (x : V → Bool) : ∃ u ∈ cubeDerivableModulo I F (d₀ + D),
      ∀ y, (∀ e ∈ I, e y = 0) → u y = if y = x then 1 else 0 := by
    by_cases hx : ∀ e ∈ I, e x = 0
    · obtain ⟨f, hf, hfx⟩ := hunsat x hx
      obtain ⟨f', hf', hff'⟩ := hF f hf
      obtain ⟨χ, hχ, hχx, hχy⟩ := hind x hx
      refine ⟨χ * f', mul_mem_cubeDerivableModulo (mem_cubeDerivableModulo_of_sub_mem
        (Set.mem_insert_of_mem 0 hf) (lowDegree_mono (by omega) hf') hff') hf' hχ (by omega),
        fun y hy => ?_⟩
      split_ifs with hyx
      · simp [hyx, sub_eq_zero.1 (hx _ hff'), hχx, ZMod.eq_one_of_ne_zero hfx]
      · simp [hχy y hy hyx]
    · exact ⟨0, zero_mem _, fun y hy => by simp [show y ≠ x from fun h => hx (h ▸ hy)]⟩
  choose u hu hux using hpt
  exact mem_cubeDerivableModulo_of_sub_mem_of_mem
    (Submodule.sum_mem _ fun x (_ : x ∈ Finset.univ) => hu x)
    (one_mem_lowDegree _) (mem_ideal_of_forall_eq_zero fun y hy => by
      simp [Finset.sum_apply, hux _ y hy])

/-- **A refutation on few variables.** Axioms of degree at most `d₀` on `n` variables without a
common zero are refuted in degree `d₀ + n`: every point has an indicator of degree at most `n`. -/
theorem one_mem_cubeDerivable_of_forall_exists_ne_zero [Fintype V] {d₀ : ℕ}
    (hF : ∀ f ∈ F, f ∈ lowDegree (ZMod 2) V d₀) (hunsat : ∀ x, ∃ f ∈ F, f x ≠ 0) :
    (1 : (V → Bool) → ZMod 2) ∈ cubeDerivable F (d₀ + Fintype.card V) := by
  classical
  exact cubeDerivableModulo_bot (R := ZMod 2) ▸ one_mem_cubeDerivableModulo_of_indicator
    (fun f hf => ⟨f, hF f hf, Ideal.mem_bot.2 (sub_self f)⟩) (fun x _ => hunsat x)
    fun x _ => ⟨Pi.single x 1, mem_lowDegree_self _, Pi.single_eq_same x 1,
      fun y _ hy => Pi.single_eq_of_ne hy 1⟩

end Cslib.Logic.PL.SemanticPC
