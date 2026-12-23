/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.EilenbergVariety

/-! # Collected results: Eilenberg's variety correspondence for finite semigroups -/

register_result "eilenberg-variety-finite-semigroups" where
  title := "Eilenberg's variety correspondence for finite semigroups and Pin's ordered variant"
  topic := "automata theory"
  sources := [
    { paper := Pin1997,
      theorem := "Propositions 4.4–4.5, Theorems 4.6–4.7, and Corollary 4.8 (Eilenberg's variety \
        theorem for finite ordered semigroups and finite semigroups)",
      locator := "Author PDF (https://www.irif.fr/~jep/PDF/HandBook.pdf, SHA-256 f56fdcdf), \
        §4.2, printed = PDF pp. 18–19" }
  ]
  theorems := [
    Cslib.Language.OrderedPseudovariety.toPosPlusVariety_le_iff,
    Cslib.Language.PosPlusVariety.toOrderedPseudovariety_toPosPlusVariety,
    Cslib.Language.eilenbergOrderedVariety_bijective,
    Cslib.Language.Pseudovariety.toPlusVariety_le_iff,
    Cslib.Language.PlusVariety.toPseudovariety_toPlusVariety,
    Cslib.Language.eilenbergVariety_bijective
  ]
  corollaries := [
    Cslib.Language.PlusLanguage.exists_orderedFactor_syntacticHom,
    Cslib.Language.PlusLanguage.exists_factor_syntacticHom,
    Cslib.Language.PlusLanguage.isRecognizable_iff_finite_syntacticSemigroup,
    Cslib.Language.PlusLanguage.isRecognizable_iff_isRegular_toLanguage,
    Cslib.Language.PlusLanguage.syntacticSemigroupToSyntacticMonoid_injective
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against Pin1997 \
    (https://www.irif.fr/~jep/PDF/HandBook.pdf, 77 pp., printed = PDF pp. 1–77, SHA-256 \
    f56fdcdf4676a3f2e12ca1f9c0e660b07c0f87c39d17560ace669bf40fefa771: §4.2 Propositions 4.4–4.5 & \
    Theorem 4.6 p. 18, Theorem 4.7 & Corollary 4.8 p. 19; published Springer Handbook Vol. 1 Ch. \
    10 pagination not directly inspected). Checked all six ordered and unordered variety bijection \
    theorems in CslibFrontier.Computability.Languages.EilenbergVariety."
  scope := "Universe-polymorphic formalization over finite alphabets A and nonempty-word \
    languages A+ (FreeSemigroup A). Proves both Pin's ordered variety correspondence \
    (Theorem 4.7: order isomorphism eilenbergOrderedVarietyEquiv and bijection \
    eilenbergOrderedVariety_bijective between pseudovarieties of finite ordered semigroups and \
    positive +-varieties of recognizable languages) and Eilenberg's ordinary finite-semigroup \
    correspondence (Corollary 4.8: order isomorphism eilenbergVarietyEquiv and bijection \
    eilenbergVariety_bijective between pseudovarieties of finite semigroups and +-varieties of \
    recognizable languages), together with the explicit bridge and separation between A+ \
    syntactic semigroups and CSLib's A* syntactic monoid API. Author verified statements against \
    the author PDF (SHA-256 f56fdcdf, §3–§4.2, pp. 9–19); the published Springer chapter \
    (Handbook of Formal Languages Vol. 1, Ch. 10, pp. 679–746) was not directly inspected."

/-! ### External `module` client usability checks (ordinary `import` only) -/

section ClientUsability

open Cslib.Language

/-- External `module` witness that `OrderedPseudovariety` and `PosPlusVariety` are strictly richer
than unordered varieties: constructs `{ S | ∀ x y, x * y ≤ x ∧ y * x ≤ x }` via exposed
`FinOrderedSemigroup.{subsemigroup, pi}` carriers, evaluates `eilenbergOrderedVarietyEquiv`, and
exhibits a recognizable language whose complement falls outside `V.toPosPlusVariety`. -/
private example : ∃ V : OrderedPseudovariety.{0},
    ∃ L : PlusLanguage Bool,
      L ∈ (eilenbergOrderedVarietyEquiv V).langs Bool ∧
      Lᶜ ∉ (eilenbergOrderedVarietyEquiv V).langs Bool := by
  let V : OrderedPseudovariety.{0} :=
    { carrier := { S | ∀ x y : S, x * y ≤ x ∧ y * x ≤ x }
      mem_subsemigroup' := fun hS _ x y => hS x.val y.val
      mem_quotient' := fun hS f hf_surj hf_mono x y => by
        obtain ⟨a, rfl⟩ := hf_surj x
        obtain ⟨b, rfl⟩ := hf_surj y
        rw [← map_mul, ← map_mul]
        exact ⟨hf_mono (hS a b).1, hf_mono (hS a b).2⟩
      mem_pi' := fun _ hS x y => ⟨fun i => (hS i (x i) (y i)).1, fun i => (hS i (x i) (y i)).2⟩ }
  let instSemi : Semigroup Bool := { mul := (· && ·), mul_assoc := Bool.and_assoc }
  let S₂ : FinOrderedSemigroup.{0} :=
    { carrier := Bool
      semigroup := instSemi
      partialOrder := inferInstance
      mulLeftMono :=
        ({ elim := fun a b c h => by
            cases a <;> cases b <;> cases c <;>
              first | exact le_rfl | exact Bool.false_le _ | contradiction } :
          @MulLeftMono Bool instSemi.toMul _)
      mulRightMono :=
        ({ elim := fun a b c h => by
            cases a <;> cases b <;> cases c <;>
              first | exact le_rfl | exact Bool.false_le _ | contradiction } :
          @MulRightMono Bool instSemi.toMul _)
      finite := inferInstance }
  have hS₂ : S₂ ∈ V := by
    intro x y
    change (x && y) ≤ x ∧ (y && x) ≤ x
    cases x <;> cases y <;> decide
  let φ : FreeSemigroup Bool →ₙ* S₂ := FreeSemigroup.lift (fun b => !b)
  let L : PlusLanguage Bool := φ ⁻¹' Set.Iic false
  have hL : L ∈ V.toPosPlusVariety.langs Bool := OrderedPseudovariety.mem_toPosPlusVariety_iff.mpr
    ⟨S₂, hS₂, φ, PlusLanguage.orderedRecognizedByHom_iff.mpr
      ⟨Set.Iic false, IsLowerSet.Iic false, rfl⟩⟩
  refine ⟨V, L, by simpa using hL, fun hLc => ?_⟩
  simp only [eilenbergOrderedVarietyEquiv_apply] at hLc
  obtain ⟨S, hS, ψ, hrec'⟩ := OrderedPseudovariety.mem_toPosPlusVariety_iff.mp hLc
  obtain ⟨P, hP_low, hPLc⟩ := PlusLanguage.orderedRecognizedByHom_iff.mp hrec'
  have hf_in : FreeSemigroup.of false ∈ Lᶜ := by
    change ¬ (φ (FreeSemigroup.of false) ≤ false)
    change ¬ (true ≤ false)
    decide
  have hft_not : FreeSemigroup.of false * FreeSemigroup.of true ∉ Lᶜ := by
    rw [Set.notMem_compl_iff]
    change φ (FreeSemigroup.of false * FreeSemigroup.of true) ≤ false
    rw [map_mul]
    change (true && false) ≤ false
    decide
  have hψf : ψ (FreeSemigroup.of false) ∈ P := by rwa [← hPLc] at hf_in
  have hψft : ψ (FreeSemigroup.of false * FreeSemigroup.of true) ∈ P := by
    rw [map_mul]
    exact hP_low (hS (ψ (FreeSemigroup.of false)) (ψ (FreeSemigroup.of true))).1 hψf
  exact hft_not (by rwa [← hPLc])

/-- External `module` check constructing a concrete unordered `Pseudovariety` (commutative finite
semigroups), exercising exposed `FinSemigroup.{subsemigroup, pi, toDiscrete, ofSyntactic}` and
`FinOrderedSemigroup.{toFinSemigroup, dual, ofSyntactic}`, evaluating `eilenbergVarietyEquiv`,
`eilenbergOrderedVarietyEquiv`, and `DiscreteOrder.{toMulHom, ofMulHom}`, and checking
syntactic-semigroup generation and monoid-bridge equations. -/
private example : ∃ V : Pseudovariety.{0},
    (Set.univ : PlusLanguage Unit) ∈ (eilenbergVarietyEquiv V).langs Unit ∧
    eilenbergVarietyEquiv.symm (eilenbergVarietyEquiv V) = V ∧
    eilenbergOrderedVarietyEquiv.symm (eilenbergOrderedVarietyEquiv V.toOrdered) = V.toOrdered := by
  let V : Pseudovariety.{0} :=
    { carrier := { S | ∀ x y : S, x * y = y * x }
      mem_subsemigroup' := fun hS _ x y => Subtype.ext (hS x.val y.val)
      mem_quotient' := fun hS f hf x y => by
        obtain ⟨a, rfl⟩ := hf x
        obtain ⟨b, rfl⟩ := hf y
        rw [← map_mul, ← map_mul, hS a b]
      mem_pi' := fun _ hS x y => funext fun i => hS i (x i) (y i) }
  let L : PlusLanguage Unit := Set.univ
  have hL : L ∈ V.toPlusVariety.langs Unit := V.toPlusVariety.univ_mem' Unit
  obtain ⟨hrec, hSyn⟩ := Pseudovariety.mem_toPlusVariety_iff_ofSyntactic.mp hL
  let S : FinSemigroup.{0} := FinSemigroup.ofSyntactic L hrec
  let So : FinOrderedSemigroup.{0} := FinOrderedSemigroup.ofSyntactic L hrec
  have hS_dual : So.dual ∈ V.toOrdered := Pseudovariety.mem_toOrdered_iff.mpr fun x y =>
    OrderDual.ofDual.injective (hSyn (OrderDual.ofDual x) (OrderDual.ofDual y))
  have hS_disc : S.toDiscrete.toFinSemigroup ∈ V := by
    intro x y
    change DiscreteOrder S at x y
    have hxy : DiscreteOrder.toMulHom x * DiscreteOrder.toMulHom y =
        DiscreteOrder.toMulHom y * DiscreteOrder.toMulHom x := by
      simp only [DiscreteOrder.toMulHom_apply]
      exact hSyn x.val y.val
    have hmul := congrArg DiscreteOrder.ofMulHom hxy
    simp only [map_mul, DiscreteOrder.ofMulHom_apply, DiscreteOrder.toMulHom_apply] at hmul
    exact hmul
  have hle : V.toPlusVariety.toPseudovariety ≤ V :=
    PlusVariety.toPseudovariety_le_iff.mpr fun _ _ _ hM =>
      (Pseudovariety.mem_toPlusVariety_iff_ofSyntactic.mp hM).2
  have hle_ord : V.toOrdered.toPosPlusVariety.toOrderedPseudovariety ≤ V.toOrdered :=
    PosPlusVariety.toOrderedPseudovariety_le_iff.mpr fun _ _ _ hM =>
      (OrderedPseudovariety.mem_toPosPlusVariety_iff_ofSyntactic.mp hM).2
  have hmem : S ∈ V.toPlusVariety.toPseudovariety :=
    V.toPlusVariety.ofSyntactic_mem_toPseudovariety hL
  have hL_ord : L ∈ V.toOrdered.toPosPlusVariety.langs Unit := by
    simpa [Pseudovariety.toPlusVariety_toPosPlusVariety] using hL
  have hmem_ord : So ∈ V.toOrdered.toPosPlusVariety.toOrderedPseudovariety :=
    V.toOrdered.toPosPlusVariety.ofSyntactic_mem_toOrderedPseudovariety hL_ord
  have _ : S ∈ V := hle hmem
  have _ : So ∈ V.toOrdered := hle_ord hmem_ord
  have _ : So.dual ∈ V.toOrdered ∧ S.toDiscrete.toFinSemigroup ∈ V := ⟨hS_dual, hS_disc⟩
  have _ : ∀ m : L.toLanguage.SyntacticMonoid,
      m = 1 ∨ m ∈ Set.range (PlusLanguage.syntacticSemigroupToSyntacticMonoid L) :=
    PlusLanguage.eq_one_or_mem_range_syntacticSemigroupToSyntacticMonoid L
  have _ : ∀ u : FreeSemigroup Unit,
      PlusLanguage.syntacticSemigroupComplIso L (PlusLanguage.syntacticHom Lᶜ u) =
        OrderDual.toDual (PlusLanguage.syntacticHom L u) := fun _ => by simp
  refine ⟨V, by simpa using hL, ?_, ?_⟩
  · simpa [eilenbergVarietyEquiv_apply, eilenbergVarietyEquiv_symm_apply] using
      eilenbergVarietyEquiv.symm_apply_apply V
  · simpa [eilenbergOrderedVarietyEquiv_apply, eilenbergOrderedVarietyEquiv_symm_apply] using
      eilenbergOrderedVarietyEquiv.symm_apply_apply V.toOrdered

end ClientUsability
