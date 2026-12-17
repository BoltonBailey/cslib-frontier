/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.FixedPoints

import Batteries.Linter.Simp
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Iterate

/-!
# Banach–CBS, MacNeille Completion, Cantor Normal Form, and Goodstein Termination

Strictly zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`), and
completely computable (`0` `noncomputable` public declarations) order theory, lattice completions,
and transfinite termination theory below `ε_0`:

1. **Banach–Cantor–Bernstein–Schröder via Mathlib's `OrderHom.lfp`:** S. Banach's (1924) monotone
   complement-image order homomorphism `banachSetOrderHom : Set α →o Set α` and canonical partition
   `banachPartSet f g := (banachSetOrderHom f g).lfp`, yielding the G. Cantor, F. Bernstein, and
   E. Schröder bijection theorem together with a strictly computable finite equivalence
   `cantorBernsteinFinEquiv`. (Ore Galois connections, closure operators, Knaster–Tarski's
   `CompleteLattice (Function.fixedPoints f)`, and Kleene's `ωScottContinuous` `OrderHom.lfp`
   iteration are reused directly from Mathlib's `Mathlib.Order.GaloisConnection.Defs`,
   `Mathlib.Order.Closure`, and `Mathlib.Order.FixedPoints` rather than duplicated here.)
2. **Dedekind–MacNeille Normal-Cut Completion:** H. M. MacNeille's (1937) normal cuts
   `MacNeilleCut P` (`lower = lowerBounds upper` and `upper = upperBounds lower`), their
   `CompleteLattice` structure, the sup/inf-preserving join- and meet-dense principal embedding
   `macNeillePrincipal`, and the universal characterization up to unique `OrderIso`.
3. **Cantor Normal Form Ordinals below `ε_0` and Gentzen Well-Foundedness:** G. Cantor's (1897)
   syntactic ordinal trees `CNFOrd` in `Type` (without universe-polymorphic `Ordinal`s), normal
   form `IsCantorNormal` and computable `LinearOrder NormalCNF`, associative non-commutative
   ordinal arithmetic (`cnfAdd`, `cnfMul`, `omegaPow`), G. Hessenberg's (1906) commutative
   strictly bi-monotone natural sum `cnfNatAdd`, and G. Gentzen's (1936) exponential accessibility
   jump `Acc CNFOrdLt x → Acc CNFOrdLt (omegaPow x)` establishing `wellFounded_cnfOrdLt` and
   `wellFounded_normalCNF_lt`.
4. **Goodstein's Hereditary Base-Bump Termination Theorem:** R. L. Goodstein's (1944) unique
   hereditary base-`b` representation (`HBaseTree`, `toHereditaryBase`), base-bump ordinal
   invariance and strict `CNFOrdLt` descent under base-bump-minus-one, unconditional termination
   with unique stopping time `∃! K` for every starting value `m : ℕ`, and quadratic growth on
   `m = 4`.

Relationship to existing modules: directly reuses `Mathlib.Order.FixedPoints` (`OrderHom.lfp`,
`OrderHom.gfp`, `CompleteLattice (Function.fixedPoints f)`, `OrderHom.lfp_eq_sSup_iterate`);
complements Mathlib's noncomputable `Function.Embedding.schroeder_bernstein` and
universe-polymorphic `Mathlib.SetTheory.Ordinal.CantorNormalForm`, as well as the polynomial-time
Berman–Hartmanis isomorphism in
`CslibFrontier/Computability/Complexity/Reduction/Isomorphism/SchroederBernstein.lean` and the
finite-powerset iteration bound in `CslibFrontier/Foundations/Order/FiniteFixedPoint.lean`.

## Main definitions

* `Cslib.Order.KnasterTarskiAndGoodstein.banachSetOrderHom`, `banachPartSet`,
  `cantorBernsteinFinEquiv`: Banach's monotone complement-image order homomorphism, canonical
  `OrderHom.lfp` partition witness, and computable finite Cantor–Bernstein–Schröder equivalence.
* `Cslib.Order.KnasterTarskiAndGoodstein.MacNeilleCut`, `instCompleteLatticeMacNeilleCut`,
  `macNeillePrincipal`, `IsMacNeilleCompletion`, `macNeilleUniversalOrderIso`: Dedekind–MacNeille
  normal cuts, complete lattice instance, principal cut embedding, completion predicate, and
  canonical universal order isomorphism.
* `Cslib.Order.KnasterTarskiAndGoodstein.CNFOrd`, `cnfLt`, `isCantorNormalBool`, `IsCantorNormal`,
  `instDecidableIsCantorNormal`, `NormalCNF`, `instLinearOrderNormalCNF`, `omegaPow`, `cnfOfNat`,
  `cnfOmega`, `cnfAdd`, `cnfMul`, `cnfNatAdd`, `CNFOrdLt`: computable `@[expose]` Cantor normal
  form trees, decidable normal-form predicate, linear order, ordinal arithmetic, Hessenberg
  natural sum, and restricted strict order below `ε_0`.
* `Cslib.Order.KnasterTarskiAndGoodstein.HBaseTree`, `evalHBase`, `isHereditaryBaseBool`,
  `IsHereditaryBase`, `toHereditaryBase`, `hereditaryBump`, `hTreeToCNF`, `hereditaryToCNF`,
  `goodsteinSeq`: computable `@[expose]` hereditary base-`b` trees, canonical expansion, base-bump
  operator, ordinal valuation below `ε_0`, and Goodstein sequence.

## Main results

* `Cslib.Order.KnasterTarskiAndGoodstein.banach_set_decomposition`,
  `cantor_bernstein_schroeder_of_knasterTarski`, `cantorBernsteinFinEquiv_spec`: Banach's set
  tripartition via `OrderHom.lfp`, the Cantor–Bernstein–Schröder bijection theorem, and the
  piecewise specification of computable `cantorBernsteinFinEquiv`.
* `Cslib.Order.KnasterTarskiAndGoodstein.macNeilleCut_le_iff_upper`, `macNeillePrincipal_le_iff`,
  `macNeillePrincipal_injective`, `macNeillePrincipal_sSup_of_isLUB`,
  `macNeillePrincipal_sInf_of_isGLB`, `macNeilleCut_eq_sSup_lower`, `macNeilleCut_eq_sInf_upper`,
  `macNeilleUniversalOrderIso_principal`, `isMacNeilleCompletion_iff_existsUnique_orderIso`:
  MacNeille order-embedding, sup/inf preservation, join/meet density, and unique universal
  `OrderIso` characterization.
* `Cslib.Order.KnasterTarskiAndGoodstein.isCantorNormal_cnfOfNat`, `isCantorNormal_cnfAdd`,
  `isCantorNormal_cnfMul`, `cnfAdd_assoc`, `cnfMul_assoc`, `cnfMul_cnfAdd`, `omegaPow_cnfAdd`,
  `cnfLt_omegaPow`, `cnfLt_cnfAdd_right`, `cnfLt_cnfMul_right_of_ne_zero`,
  `isCantorNormal_cnfNatAdd`,
  `cnfNatAdd_comm`, `cnfNatAdd_assoc`, `cnfLt_cnfNatAdd_right`, `cnfLt_cnfNatAdd_left`,
  `gentzen_acc_omegaPow`, `wellFounded_cnfOrdLt`, `wellFounded_normalCNF_lt`: Cantor normal form
  arithmetic laws, Hessenberg natural sum laws, Gentzen's accessibility jump, and well-foundedness
  below `ε_0`.
* `Cslib.Order.KnasterTarskiAndGoodstein.toHereditaryBase_spec`, `existsUnique_hereditaryBase`,
  `isCantorNormal_hereditaryToCNF`, `hereditaryToCNF_strictMono`, `hereditaryBump_ge`,
  `hereditaryToCNF_hereditaryBump`, `hereditaryToCNF_goodstein_step_lt`, `goodstein_terminates`,
  `goodsteinSeq_four_quad_lower`, `goodsteinSeq_four_21_22`: canonical hereditary base-`b`
  existence and uniqueness, ordinal descent under base-bump-minus-one, Goodstein's unconditional
  termination theorem with unique stopping time, and `m = 4` quadratic growth.

## References

* G. Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre (Zweiter Artikel)*,
  *Mathematische Annalen* 49 (1897), 207–246
* E. Schröder, *Ueber zwei Definitionen der Endlichkeit und G. Cantor'sche Sätze*, *Nova Acta
  Academiae Caesareae Leopoldino-Carolinae Germanicae Naturae Curiosorum* 71 (1898), 303–362
* F. Bernstein, in É. Borel, *Leçons sur la théorie des fonctions*, Gauthier-Villars (1898),
  103–107
* G. Hessenberg, *Grundbegriffe der Mengenlehre*, Vandenhoeck & Ruprecht (1906)
* S. Banach, *Un théorème sur les transformations biunivoques*, *Fundamenta Mathematicae* 6
  (1924), 236–239
* B. Knaster, *Un théorème sur les fonctions d'ensembles*, *Annales de la Société Polonaise de
  Mathématiques* 6 (1928), 133–134
* G. Gentzen, *Die Widerspruchsfreiheit der reinen Zahlentheorie*, *Mathematische Annalen* 112
  (1936), 493–565
* H. M. MacNeille, *Partially ordered sets*, *Transactions of the American Mathematical Society*
  42 (1937), 416–460
* R. L. Goodstein, *On the restricted ordinal theorem*, *Journal of Symbolic Logic* 9 (1944),
  33–41
* A. Tarski, *A lattice-theoretical fixpoint theorem and its applications*, *Pacific Journal of
  Mathematics* 5 (1955), 285–309
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Order.KnasterTarskiAndGoodstein

universe u v

/-! ### 1. Banach–Cantor–Bernstein–Schröder via `OrderHom.lfp` & Computable Finite CBS -/

/-- Banach's monotone set endomap `X ↦ {x | x ∉ g '' {y | y ∉ f '' X}}` as a Mathlib `OrderHom`. -/
@[expose] def banachSetOrderHom {α : Type u} {β : Type v} (f : α → β) (g : β → α) :
    Set α →o Set α where
  toFun X := {x : α | x ∉ g '' {y : β | y ∉ f '' X}}
  monotone' _ _ hXY _ hx hmem := by
    rcases hmem with ⟨y, hy, hgy⟩
    exact hx ⟨y, fun ⟨a, ha, hfa⟩ => hy ⟨a, hXY ha, hfa⟩, hgy⟩

/-- Banach's canonical partition set `(banachSetOrderHom f g).lfp`. -/
@[expose] def banachPartSet {α : Type u} {β : Type v} (f : α → β) (g : β → α) : Set α :=
  (banachSetOrderHom f g).lfp

/-- S. Banach's set tripartition theorem (1924) via Mathlib's Knaster–Tarski `OrderHom.lfp`. -/
theorem banach_set_decomposition {α : Type u} {β : Type v} (f : α → β) (g : β → α) :
    let A := banachPartSet f g
    g '' {y : β | y ∉ f '' A} = {x : α | x ∉ A} ∧
      (∀ x : α, x ∈ A ↔ ¬ ∃ y : β, y ∉ f '' A ∧ g y = x) := by
  intro A
  have hfix : banachSetOrderHom f g A = A := OrderHom.map_lfp (banachSetOrderHom f g)
  have himg : g '' {y : β | y ∉ f '' A} = {x : α | x ∉ A} := by
    refine Set.ext fun x => ⟨fun hx hxA => ?_, fun hxA => ?_⟩
    · rw [← hfix] at hxA
      exact hxA hx
    · exact Classical.byContradiction fun hne => hxA (hfix ▸ hne)
  refine ⟨himg, fun x => ⟨fun hxA hmem => ?_, fun hnot => ?_⟩⟩
  · rw [← hfix] at hxA
    exact hxA hmem
  · exact hfix ▸ hnot

/-- Computable extraction of the unique element of a singleton-like `Finset`. -/
private def finsetUnique {γ : Type u} (s : Finset γ) (hne : ∃ a, a ∈ s)
    (huniq : ∀ a ∈ s, ∀ b ∈ s, a = b) : {a : γ // a ∈ s} :=
  haveI : Subsingleton {a : γ // a ∈ s} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (huniq a ha b hb)⟩
  have hlift : ∀ (l₁ l₂ : List {a : γ // a ∈ s}), l₁ ≈ l₂ → l₁.head? = l₂.head? := by
    intro l₁ l₂ hp
    cases l₁ with
    | nil =>
      have h0 : l₂ = [] := (List.Perm.nil_eq hp).symm
      subst h0
      rfl
    | cons u₁ _ =>
      cases l₂ with
      | nil => cases (List.Perm.nil_eq hp.symm).symm
      | cons u₂ _ => exact congrArg some (Subsingleton.elim u₁ u₂)
  (Quotient.liftOn s.attach.val (fun l => l.head?) hlift).get (by
    rcases hne with ⟨a, ha⟩
    have hmem : (⟨a, ha⟩ : {x : γ // x ∈ s}) ∈ s.attach.val := Finset.mem_attach s ⟨a, ha⟩
    revert hmem
    refine Quotient.inductionOn s.attach.val fun l hm => ?_
    cases l with
    | nil => cases hm
    | cons _ _ => rfl)

/-- Computable finite Banach operator on `Finset α`. -/
private def banachFinOp {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (g : β → α) (S : Finset α) : Finset α :=
  Finset.univ.filter fun x => x ∉ (Finset.univ.filter fun y => y ∉ S.image f).image g

/-- Computable finite Banach partition `Finset α` obtained after `Fintype.card α` steps. -/
private def banachFinPart {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (g : β → α) : Finset α :=
  (banachFinOp f g)^[Fintype.card α] ∅

private theorem banachFinOp_mono {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (g : β → α) : Monotone (banachFinOp f g) := by
  intro S T hST x hx
  simp only [banachFinOp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hx ⊢
  rintro ⟨y, hy, hgy⟩
  exact hx ⟨y, fun ⟨a, ha, hfa⟩ => hy ⟨a, hST ha, hfa⟩, hgy⟩

private theorem banachFinPart_fixed {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (g : β → α) :
    banachFinOp f g (banachFinPart f g) = banachFinPart f g := by
  have hmono : Monotone fun n : ℕ => (banachFinOp f g)^[n] ∅ :=
    (banachFinOp_mono f g).monotone_iterate_of_le_map (Finset.empty_subset _)
  have hstep : ∀ n : ℕ,
      banachFinOp f g ((banachFinOp f g)^[n] ∅) = (banachFinOp f g)^[n] ∅ ∨
        n ≤ ((banachFinOp f g)^[n] ∅).card := by
    intro n
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rcases ih with hfix | hcard
      · refine Or.inl ?_
        rw [Function.iterate_succ_apply' (banachFinOp f g) k ∅, hfix, hfix]
      · by_cases heq : (banachFinOp f g)^[k] ∅ = (banachFinOp f g)^[k + 1] ∅
        · refine Or.inl ?_
          rw [← heq, ← Function.iterate_succ_apply' (banachFinOp f g) k ∅, ← heq]
        · have hssub : (banachFinOp f g)^[k] ∅ ⊂ (banachFinOp f g)^[k + 1] ∅ :=
            lt_of_le_of_ne (hmono (Nat.le_succ k)) heq
          have hlt : ((banachFinOp f g)^[k] ∅).card < ((banachFinOp f g)^[k + 1] ∅).card :=
            Finset.card_lt_card hssub
          exact Or.inr (by omega)
  rcases hstep (Fintype.card α) with hfix | hcard
  · exact hfix
  · have huniv : banachFinPart f g = Finset.univ :=
      Finset.eq_univ_of_card (banachFinPart f g)
        (le_antisymm (Finset.card_le_univ _) hcard)
    refine Finset.Subset.antisymm (huniv ▸ Finset.subset_univ _) ?_
    have hle : (banachFinOp f g)^[Fintype.card α] ∅ ⊆
        (banachFinOp f g)^[Fintype.card α + 1] ∅ := hmono (Nat.le_succ (Fintype.card α))
    rw [Function.iterate_succ_apply' (banachFinOp f g) (Fintype.card α) ∅] at hle
    exact hle

private theorem banachFin_exists_preG {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (g : β → α) {x : α} (hxA : x ∉ banachFinPart f g) :
    ∃ y, y ∈ (Finset.univ.filter fun y => y ∉ (banachFinPart f g).image f).filter
      fun y => g y = x := by
  have hfix := banachFinPart_fixed f g
  rw [← hfix] at hxA
  have hx_mem : x ∈ (Finset.univ.filter fun y => y ∉ (banachFinPart f g).image f).image g := by
    by_contra hni
    exact hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hni⟩)
  rcases Finset.mem_image.mp hx_mem with ⟨y, hy, hgy⟩
  exact ⟨y, Finset.mem_filter.mpr ⟨hy, hgy⟩⟩

private def banachFinPreGSub {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {f : α → β} {g : β → α} (hg : Function.Injective g) {x : α} (hx : x ∉ banachFinPart f g) :
    {y : β // y ∈ (Finset.univ.filter fun y => y ∉ (banachFinPart f g).image f).filter
      fun y => g y = x} :=
  finsetUnique
    ((Finset.univ.filter fun y => y ∉ (banachFinPart f g).image f).filter fun y => g y = x)
    (banachFin_exists_preG f g hx)
    (fun _ hy₁ _ hy₂ =>
      hg ((Finset.mem_filter.mp hy₁).right.trans (Finset.mem_filter.mp hy₂).right.symm))

private theorem banachFinPreG_spec {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {f : α → β} {g : β → α} (hg : Function.Injective g) {x : α} (hx : x ∉ banachFinPart f g) :
    (banachFinPreGSub (f := f) hg hx).val ∉ (banachFinPart f g).image f ∧
      g (banachFinPreGSub (f := f) hg hx).val = x := by
  have hp := Finset.mem_filter.mp (banachFinPreGSub (f := f) hg hx).property
  exact ⟨(Finset.mem_filter.mp hp.left).right, hp.right⟩

private def banachFinPreFSub {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) {y : β}
    (hy : y ∈ (banachFinPart f g).image f) :
    {a : α // a ∈ (banachFinPart f g).filter fun a => f a = y} :=
  finsetUnique
    ((banachFinPart f g).filter fun a => f a = y)
    (by
      rcases Finset.mem_image.mp hy with ⟨a, ha, hfa⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hfa⟩⟩)
    (fun _ ha₁ _ ha₂ =>
      hf ((Finset.mem_filter.mp ha₁).right.trans (Finset.mem_filter.mp ha₂).right.symm))

private theorem banachFinPreF_spec {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) {y : β}
    (hy : y ∈ (banachFinPart f g).image f) :
    (banachFinPreFSub (g := g) hf hy).val ∈ banachFinPart f g ∧
      f (banachFinPreFSub (g := g) hf hy).val = y :=
  Finset.mem_filter.mp (banachFinPreFSub (g := g) hf hy).property

/-- Computable finite Cantor–Bernstein–Schröder equivalence. -/
def cantorBernsteinFinEquiv {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g) : α ≃ β where
  toFun x := if hx : x ∈ banachFinPart f g then f x else (banachFinPreGSub (f := f) hg hx).val
  invFun y :=
    if hy : y ∈ (banachFinPart f g).image f then (banachFinPreFSub (g := g) hf hy).val else g y
  left_inv x := by
    dsimp only
    by_cases hx : x ∈ banachFinPart f g
    · have hfx : f x ∈ (banachFinPart f g).image f := Finset.mem_image_of_mem f hx
      rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hfx)]
      exact hf (banachFinPreF_spec (g := g) hf hfx).right
    · rcases banachFinPreG_spec (f := f) hg hx with ⟨hnotB, hg_eq⟩
      rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hnotB)]
      exact hg_eq
  right_inv y := by
    dsimp only
    by_cases hy : y ∈ (banachFinPart f g).image f
    · rcases banachFinPreF_spec (g := g) hf hy with ⟨hmemA, hf_eq⟩
      rw [dite_eq_left_of_eq_true (eq_true hy), dite_eq_left_of_eq_true (eq_true hmemA)]
      exact hf_eq
    · have hgy_notA : g y ∉ banachFinPart f g := by
        rw [← banachFinPart_fixed f g]
        intro hmem
        exact (Finset.mem_filter.mp hmem).right
          (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩))
      rw [dite_eq_right_of_eq_false (eq_false hy), dite_eq_right_of_eq_false (eq_false hgy_notA)]
      exact hg (banachFinPreG_spec (f := f) hg hgy_notA).right

/-- Cantor–Bernstein–Schröder bijection theorem (1898) derived via Mathlib's `OrderHom.lfp`. -/
theorem cantor_bernstein_schroeder_of_knasterTarski {α : Type u} {β : Type v}
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : α → β, Function.Bijective h ∧
      (∀ x : α, x ∈ banachPartSet f g → h x = f x) ∧
      (∀ x : α, x ∉ banachPartSet f g → g (h x) = x) := by
  have hdec := banach_set_decomposition f g
  set A := banachPartSet f g
  have hex : ∀ x : α, x ∉ A → ∃ y : β, y ∉ f '' A ∧ g y = x := fun x hx =>
    Classical.byContradiction fun hnot => hx ((hdec.right x).mpr hnot)
  let instDec : DecidablePred (· ∈ A) := fun x => Classical.propDecidable (x ∈ A)
  let h : α → β := fun x =>
    @dite β (x ∈ A) (instDec x) (fun _ => f x) (fun hx => Classical.choose (hex x hx))
  have hhA : ∀ x : α, x ∈ A → h x = f x := fun x hx => by
    dsimp only [h]
    split_ifs
    rfl
  have hhAc : ∀ x : α, (hx : x ∉ A) → h x ∉ f '' A ∧ g (h x) = x := fun x hx => by
    dsimp only [h]
    split_ifs
    exact Classical.choose_spec (hex x hx)
  refine ⟨h, ⟨fun x₁ x₂ heq => ?_, fun y => ?_⟩, hhA, fun x hx => (hhAc x hx).right⟩
  · rcases Classical.em (x₁ ∈ A) with hx₁ | hx₁ <;>
      rcases Classical.em (x₂ ∈ A) with hx₂ | hx₂
    · rw [hhA x₁ hx₁, hhA x₂ hx₂] at heq
      exact hf heq
    · exfalso
      exact (hhAc x₂ hx₂).left ⟨x₁, hx₁, (hhA x₁ hx₁).symm.trans heq⟩
    · exfalso
      exact (hhAc x₁ hx₁).left ⟨x₂, hx₂, (hhA x₂ hx₂).symm.trans heq.symm⟩
    · rw [← (hhAc x₁ hx₁).right, ← (hhAc x₂ hx₂).right, heq]
  · rcases Classical.em (y ∈ f '' A) with ⟨x, hxA, rfl⟩ | hy
    · exact ⟨x, hhA x hxA⟩
    · have hgy_notA : g y ∉ A := fun hgyA =>
        ((hdec.right (g y)).mp hgyA) ⟨y, hy, rfl⟩
      exact ⟨g y, hg (hhAc (g y) hgy_notA).right⟩

/-- Piecewise specification of the computable finite Cantor–Bernstein–Schröder equivalence. -/
theorem cantorBernsteinFinEquiv_spec {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {f : α → β} {g : β → α} (hf : Function.Injective f) (hg : Function.Injective g) (x : α) :
    cantorBernsteinFinEquiv hf hg x = f x ∨ g (cantorBernsteinFinEquiv hf hg x) = x := by
  change (if hx : x ∈ banachFinPart f g then f x else (banachFinPreGSub (f := f) hg hx).val) =
      f x ∨
    g (if hx : x ∈ banachFinPart f g then f x else (banachFinPreGSub (f := f) hg hx).val) = x
  split_ifs with hx
  · exact Or.inl rfl
  · exact Or.inr (banachFinPreG_spec (f := f) hg hx).right

/-! ### 2. H. M. MacNeille's (1937) Dedekind–MacNeille Normal-Cut Completion -/

/-- Normal cut `(lower, upper)` of a preorder `P` satisfying `lower = lowerBounds upper` and
`upper = upperBounds lower`. -/
@[ext]
structure MacNeilleCut (P : Type u) [Preorder P] where
  /-- Lower cut `L ⊆ P`. -/
  lower : Set P
  /-- Upper cut `U ⊆ P`. -/
  upper : Set P
  /-- Normality of lower cut: `lower = lowerBounds upper`. -/
  lower_eq : lower = lowerBounds upper
  /-- Normality of upper cut: `upper = upperBounds lower`. -/
  upper_eq : upper = upperBounds lower

-- `lower_eq` and `upper_eq` cycle under contextual `simp` in auto-generated `mk` lemmas.
attribute [nolint simpNF] MacNeilleCut.mk.injEq MacNeilleCut.mk.sizeOf_spec

private theorem lowerBounds_upperBounds_lowerBounds {P : Type u} [Preorder P] (A : Set P) :
    lowerBounds (upperBounds (lowerBounds A)) = lowerBounds A :=
  Set.Subset.antisymm (lowerBounds_mono_set (subset_upperBounds_lowerBounds A))
    (subset_lowerBounds_upperBounds _)

private theorem upperBounds_lowerBounds_upperBounds {P : Type u} [Preorder P] (A : Set P) :
    upperBounds (lowerBounds (upperBounds A)) = upperBounds A :=
  Set.Subset.antisymm (upperBounds_mono_set (subset_lowerBounds_upperBounds A))
    (subset_upperBounds_lowerBounds _)

private theorem MacNeilleCut.ext_lower {P : Type u} [Preorder P] {C₁ C₂ : MacNeilleCut P}
    (h : C₁.lower = C₂.lower) : C₁ = C₂ := by
  refine MacNeilleCut.ext h ?_
  rw [C₁.upper_eq, C₂.upper_eq, h]

private theorem MacNeilleCut.ext_upper {P : Type u} [Preorder P] {C₁ C₂ : MacNeilleCut P}
    (h : C₁.upper = C₂.upper) : C₁ = C₂ := by
  refine MacNeilleCut.ext ?_ h
  rw [C₁.lower_eq, C₂.lower_eq, h]

/-- Computable `CompleteLattice` on Dedekind–MacNeille normal cuts `MacNeilleCut P`. -/
instance instCompleteLatticeMacNeilleCut (P : Type u) [Preorder P] :
    CompleteLattice (MacNeilleCut P) where
  le C₁ C₂ := C₁.lower ⊆ C₂.lower
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := by exact MacNeilleCut.ext_lower (Set.Subset.antisymm h₁ h₂)
  sSup S :=
    let U : Set P := ⋂ C ∈ S, C.upper
    ⟨lowerBounds U, U, rfl, by
      have hU : U = upperBounds (⋃ C ∈ S, C.lower) := by
        refine Set.ext fun z => ⟨fun hz ⦃x⦄ hx => ?_, fun hz => ?_⟩
        · rcases Set.mem_iUnion₂.mp hx with ⟨C, hCS, hxC⟩
          have hzC : z ∈ C.upper := (Set.mem_iInter₂.mp hz) C hCS
          rw [C.upper_eq] at hzC
          exact hzC hxC
        · refine Set.mem_iInter₂.mpr fun C hCS => ?_
          rw [C.upper_eq]
          exact fun ⦃x⦄ hxC => hz (Set.mem_iUnion₂.mpr ⟨C, hCS, hxC⟩)
      rw [hU, upperBounds_lowerBounds_upperBounds]⟩
  sInf S :=
    let L : Set P := ⋂ C ∈ S, C.lower
    ⟨L, upperBounds L, by
      have hL : L = lowerBounds (⋃ C ∈ S, C.upper) := by
        refine Set.ext fun x => ⟨fun hx ⦃z⦄ hz => ?_, fun hx => ?_⟩
        · rcases Set.mem_iUnion₂.mp hz with ⟨C, hCS, hzC⟩
          have hxC : x ∈ C.lower := (Set.mem_iInter₂.mp hx) C hCS
          rw [C.lower_eq] at hxC
          exact hxC hzC
        · refine Set.mem_iInter₂.mpr fun C hCS => ?_
          rw [C.lower_eq]
          exact fun ⦃z⦄ hzC => hx (Set.mem_iUnion₂.mpr ⟨C, hCS, hzC⟩)
      rw [hL, lowerBounds_upperBounds_lowerBounds], rfl⟩
  bot := ⟨lowerBounds Set.univ, Set.univ, rfl, by
    exact (Set.Subset.antisymm (Set.subset_univ _) (subset_upperBounds_lowerBounds Set.univ)).symm⟩
  top := ⟨Set.univ, upperBounds Set.univ, by
    exact (Set.Subset.antisymm (Set.subset_univ _)
      (subset_lowerBounds_upperBounds Set.univ)).symm, rfl⟩
  sup C₁ C₂ :=
    let U : Set P := C₁.upper ∩ C₂.upper
    ⟨lowerBounds U, U, rfl, by
      have hU : U = upperBounds (C₁.lower ∪ C₂.lower) := by
        refine Set.ext fun z => ⟨fun ⟨hz₁, hz₂⟩ ⦃x⦄ hx => ?_, fun hz => ?_⟩
        · rcases hx with hx₁ | hx₂
          · rw [C₁.upper_eq] at hz₁; exact hz₁ hx₁
          · rw [C₂.upper_eq] at hz₂; exact hz₂ hx₂
        · refine ⟨?_, ?_⟩
          · rw [C₁.upper_eq]; exact fun ⦃x⦄ hx₁ => hz (Or.inl hx₁)
          · rw [C₂.upper_eq]; exact fun ⦃x⦄ hx₂ => hz (Or.inr hx₂)
      rw [hU, upperBounds_lowerBounds_upperBounds]⟩
  inf C₁ C₂ :=
    let L : Set P := C₁.lower ∩ C₂.lower
    ⟨L, upperBounds L, by
      have hL : L = lowerBounds (C₁.upper ∪ C₂.upper) := by
        refine Set.ext fun x => ⟨fun ⟨hx₁, hx₂⟩ ⦃z⦄ hz => ?_, fun hx => ?_⟩
        · rcases hz with hz₁ | hz₂
          · rw [C₁.lower_eq] at hx₁; exact hx₁ hz₁
          · rw [C₂.lower_eq] at hx₂; exact hx₂ hz₂
        · refine ⟨?_, ?_⟩
          · rw [C₁.lower_eq]; exact fun ⦃z⦄ hz₁ => hx (Or.inl hz₁)
          · rw [C₂.lower_eq]; exact fun ⦃z⦄ hz₂ => hx (Or.inr hz₂)
      rw [hL, lowerBounds_upperBounds_lowerBounds], rfl⟩
  le_sup_left C₁ C₂ := by
    change C₁.lower ⊆ lowerBounds (C₁.upper ∩ C₂.upper)
    rw [C₁.lower_eq]
    exact lowerBounds_mono_set Set.inter_subset_left
  le_sup_right C₁ C₂ := by
    change C₂.lower ⊆ lowerBounds (C₁.upper ∩ C₂.upper)
    rw [C₂.lower_eq]
    exact lowerBounds_mono_set Set.inter_subset_right
  sup_le C₁ C₂ D h₁ h₂ := by
    change lowerBounds (C₁.upper ∩ C₂.upper) ⊆ D.lower
    rw [D.lower_eq]
    refine lowerBounds_mono_set fun z hz => ⟨?_, ?_⟩
    · rw [C₁.upper_eq]; exact upperBounds_mono_set h₁ (D.upper_eq ▸ hz)
    · rw [C₂.upper_eq]; exact upperBounds_mono_set h₂ (D.upper_eq ▸ hz)
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  bot_le C := by
    change lowerBounds Set.univ ⊆ C.lower
    rw [C.lower_eq]
    exact lowerBounds_mono_set (Set.subset_univ C.upper)
  le_top C := Set.subset_univ C.lower
  isLUB_sSup S := by
    refine ⟨fun C hCS => ?_, fun D hD => ?_⟩
    · change C.lower ⊆ lowerBounds (⋂ C ∈ S, C.upper)
      rw [C.lower_eq]
      exact lowerBounds_mono_set fun _ hz => (Set.mem_iInter₂.mp hz) C hCS
    · change lowerBounds (⋂ C ∈ S, C.upper) ⊆ D.lower
      rw [D.lower_eq]
      refine lowerBounds_mono_set fun z hz => Set.mem_iInter₂.mpr fun C hCS => ?_
      rw [C.upper_eq]
      exact upperBounds_mono_set (hD hCS) (D.upper_eq ▸ hz)
  isGLB_sInf S := by
    exact ⟨fun C hCS _ hx => (Set.mem_iInter₂.mp hx) C hCS,
      fun _ hD _ hx => Set.mem_iInter₂.mpr fun C hCS => hD hCS hx⟩

/-- Order on `MacNeilleCut P` is antitone inclusion of upper cuts. -/
theorem macNeilleCut_le_iff_upper {P : Type u} [Preorder P]
    (C₁ C₂ : MacNeilleCut P) : C₁ ≤ C₂ ↔ C₂.upper ⊆ C₁.upper := by
  change C₁.lower ⊆ C₂.lower ↔ C₂.upper ⊆ C₁.upper
  exact ⟨fun h => C₂.upper_eq ▸ C₁.upper_eq ▸ upperBounds_mono_set h,
    fun h => C₁.lower_eq ▸ C₂.lower_eq ▸ lowerBounds_mono_set h⟩

/-- Principal Dedekind–MacNeille cut `x ↦ ({y | y ≤ x}, {z | x ≤ z})`. -/
@[expose] def macNeillePrincipal {P : Type u} [Preorder P] (x : P) : MacNeilleCut P where
  lower := {y : P | y ≤ x}
  upper := {z : P | x ≤ z}
  lower_eq := Set.ext fun _ => ⟨fun hy ⦃_⦄ hz => hy.trans hz, fun h => h le_rfl⟩
  upper_eq := Set.ext fun _ => ⟨fun hz ⦃_⦄ hy => hy.trans hz, fun h => h le_rfl⟩

/-- `macNeillePrincipal` reflects and preserves order. -/
theorem macNeillePrincipal_le_iff {P : Type u} [PartialOrder P] (x y : P) :
    macNeillePrincipal x ≤ macNeillePrincipal y ↔ x ≤ y :=
  ⟨fun h => h le_rfl, fun h _ hz => hz.trans h⟩

/-- `macNeillePrincipal` is injective on any partial order. -/
theorem macNeillePrincipal_injective {P : Type u} [PartialOrder P] :
    Function.Injective (macNeillePrincipal (P := P)) :=
  fun x y hxy =>
    le_antisymm ((macNeillePrincipal_le_iff x y).mp hxy.le)
      ((macNeillePrincipal_le_iff y x).mp hxy.ge)

/-- `macNeillePrincipal` preserves existing least upper bounds. -/
theorem macNeillePrincipal_sSup_of_isLUB {P : Type u} [PartialOrder P] {S : Set P} {a : P}
    (ha : IsLUB S a) : sSup (macNeillePrincipal '' S) = macNeillePrincipal a := by
  refine MacNeilleCut.ext_upper (Set.ext fun z => ⟨fun hz => ?_, fun (hz : a ≤ z) => ?_⟩)
  · exact ha.right fun x hx =>
      (Set.mem_iInter₂.mp hz) (macNeillePrincipal x) (Set.mem_image_of_mem macNeillePrincipal hx)
  · refine Set.mem_iInter₂.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (ha.left hx).trans hz

/-- `macNeillePrincipal` preserves existing greatest lower bounds. -/
theorem macNeillePrincipal_sInf_of_isGLB {P : Type u} [PartialOrder P] {S : Set P} {b : P}
    (hb : IsGLB S b) : sInf (macNeillePrincipal '' S) = macNeillePrincipal b := by
  refine MacNeilleCut.ext_lower (Set.ext fun y => ⟨fun hy => ?_, fun (hy : y ≤ b) => ?_⟩)
  · exact hb.right fun x hx =>
      (Set.mem_iInter₂.mp hy) (macNeillePrincipal x) (Set.mem_image_of_mem macNeillePrincipal hx)
  · refine Set.mem_iInter₂.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hy.trans (hb.left hx)

/-- Join-density of principal cuts in `MacNeilleCut P`. -/
theorem macNeilleCut_eq_sSup_lower {P : Type u} [PartialOrder P] (C : MacNeilleCut P) :
    C = sSup (macNeillePrincipal '' C.lower) := by
  refine MacNeilleCut.ext_upper ?_
  rw [C.upper_eq]
  refine Set.ext fun z => ⟨fun hz => ?_, fun hz ⦃x⦄ hx => ?_⟩
  · refine Set.mem_iInter₂.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hz hx
  · exact (Set.mem_iInter₂.mp hz) (macNeillePrincipal x)
      (Set.mem_image_of_mem macNeillePrincipal hx)

/-- Meet-density of principal cuts in `MacNeilleCut P`. -/
theorem macNeilleCut_eq_sInf_upper {P : Type u} [PartialOrder P] (C : MacNeilleCut P) :
    C = sInf (macNeillePrincipal '' C.upper) := by
  refine MacNeilleCut.ext_lower ?_
  rw [C.lower_eq]
  refine Set.ext fun y => ⟨fun hy => ?_, fun hy ⦃z⦄ hz => ?_⟩
  · refine Set.mem_iInter₂.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hy hz
  · exact (Set.mem_iInter₂.mp hy) (macNeillePrincipal z)
      (Set.mem_image_of_mem macNeillePrincipal hz)

/-- Predicate characterizing a Dedekind–MacNeille completion `(L, e)` of `P`: order-embedding that
is simultaneously join-dense and meet-dense. -/
@[expose] def IsMacNeilleCompletion {P : Type u} {L : Type v} [PartialOrder P]
    [CompleteLattice L] (e : P → L) : Prop :=
  (∀ x y : P, e x ≤ e y ↔ x ≤ y) ∧
    (∀ z : L, z = sSup (e '' {x : P | e x ≤ z})) ∧
    (∀ z : L, z = sInf (e '' {x : P | z ≤ e x}))

/-- Computable canonical `OrderIso` `MacNeilleCut P ≃o L` for any Dedekind–MacNeille completion. -/
def macNeilleUniversalOrderIso {P : Type u} {L : Type v} [PartialOrder P]
    [CompleteLattice L] (e : P → L) (he : IsMacNeilleCompletion e) : MacNeilleCut P ≃o L where
  toFun C := sSup (e '' C.lower)
  invFun z :=
    { lower := {x : P | e x ≤ z}
      upper := {y : P | z ≤ e y}
      lower_eq := by
        refine Set.ext fun x => ⟨fun hx ⦃y⦄ hy => (he.left x y).mp (hx.trans hy), fun h => ?_⟩
        rw [he.right.right z]
        refine le_sInf ?_
        rintro _ ⟨y, hy, rfl⟩
        exact (he.left x y).mpr (h hy)
      upper_eq := by
        refine Set.ext fun y => ⟨fun hy ⦃x⦄ hx => (he.left x y).mp (hx.trans hy), fun h => ?_⟩
        rw [he.right.left z]
        refine sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        exact (he.left x y).mpr (h hx) }
  left_inv C := by
    refine MacNeilleCut.ext_lower (Set.ext fun x => ⟨fun (hx : e x ≤ sSup (e '' C.lower)) => ?_,
      fun hx => le_sSup (Set.mem_image_of_mem e hx)⟩)
    rw [C.lower_eq]
    intro y hy
    have hy' : y ∈ upperBounds C.lower := C.upper_eq ▸ hy
    have hsup_le : sSup (e '' C.lower) ≤ e y := by
      refine sSup_le ?_
      rintro _ ⟨w, hw, rfl⟩
      exact (he.left w y).mpr (hy' hw)
    exact (he.left x y).mp (hx.trans hsup_le)
  right_inv z := by exact (he.right.left z).symm
  map_rel_iff' {C₁ C₂} := by
    refine ⟨fun h x hx => ?_, fun h => sSup_le_sSup (Set.image_mono h)⟩
    have hex : e x ≤ sSup (e '' C₂.lower) := (le_sSup (Set.mem_image_of_mem e hx)).trans h
    rw [C₂.lower_eq]
    intro y hy
    have hy' : y ∈ upperBounds C₂.lower := C₂.upper_eq ▸ hy
    have hsup_le : sSup (e '' C₂.lower) ≤ e y := by
      refine sSup_le ?_
      rintro _ ⟨w, hw, rfl⟩
      exact (he.left w y).mpr (hy' hw)
    exact (he.left x y).mp (hex.trans hsup_le)

/-- `macNeilleUniversalOrderIso` commutes with the principal embedding `macNeillePrincipal`. -/
theorem macNeilleUniversalOrderIso_principal {P : Type u} {L : Type v} [PartialOrder P]
    [CompleteLattice L] (e : P → L) (he : IsMacNeilleCompletion e) (x : P) :
    macNeilleUniversalOrderIso e he (macNeillePrincipal x) = e x := by
  refine le_antisymm (sSup_le ?_) (le_sSup (Set.mem_image_of_mem e (le_rfl : x ≤ x)))
  rintro _ ⟨y, (hy : y ≤ x), rfl⟩
  exact (he.left y x).mpr hy

/-- H. M. MacNeille's universal characterization of the normal-cut completion (1937, `iff`). -/
theorem isMacNeilleCompletion_iff_existsUnique_orderIso {P : Type u} {L : Type v} [PartialOrder P]
    [CompleteLattice L] (e : P → L) :
    IsMacNeilleCompletion e ↔
      ∃! Φ : MacNeilleCut P ≃o L, ∀ x : P, Φ (macNeillePrincipal x) = e x := by
  have huniq : ∀ (Φ₁ Φ₂ : MacNeilleCut P ≃o L),
      (∀ x : P, Φ₁ (macNeillePrincipal x) = e x) →
      (∀ x : P, Φ₂ (macNeillePrincipal x) = e x) → Φ₁ = Φ₂ := by
    intro Φ₁ Φ₂ h₁ h₂
    refine RelIso.ext fun C => ?_
    conv_lhs => rw [macNeilleCut_eq_sSup_lower C]
    conv_rhs => rw [macNeilleCut_eq_sSup_lower C]
    rw [Φ₁.map_sSup, Φ₂.map_sSup, ← sSup_image, ← sSup_image, ← Set.image_comp, ← Set.image_comp]
    have hcomp : Φ₁ ∘ macNeillePrincipal = Φ₂ ∘ macNeillePrincipal :=
      funext fun x => (h₁ x).trans (h₂ x).symm
    rw [hcomp]
  refine ⟨fun he => ⟨macNeilleUniversalOrderIso e he,
    macNeilleUniversalOrderIso_principal e he,
    fun Ψ hΨ => huniq Ψ _ hΨ (macNeilleUniversalOrderIso_principal e he)⟩, ?_⟩
  rintro ⟨Φ, hΦ, _⟩
  refine ⟨fun x y => ?_, fun z => ?_, fun z => ?_⟩
  · rw [← hΦ x, ← hΦ y, Φ.map_rel_iff, macNeillePrincipal_le_iff]
  · set C := Φ.symm z
    have hz : z = Φ C := (Φ.toEquiv.apply_symm_apply z).symm
    have hset : {x : P | e x ≤ z} = C.lower := by
      refine Set.ext fun x => ?_
      change e x ≤ z ↔ x ∈ C.lower
      rw [hz, ← hΦ x, Φ.map_rel_iff]
      refine ⟨fun hx => hx le_rfl, fun hx w (hw : w ≤ x) => ?_⟩
      rw [C.lower_eq] at hx ⊢
      exact fun ⦃u⦄ hu => hw.trans (hx hu)
    rw [hset, hz]
    conv_lhs => rw [macNeilleCut_eq_sSup_lower C]
    rw [Φ.map_sSup, ← sSup_image, ← Set.image_comp]
    have hfeq : Φ ∘ macNeillePrincipal = e := funext hΦ
    rw [hfeq]
  · set C := Φ.symm z
    have hz : z = Φ C := (Φ.toEquiv.apply_symm_apply z).symm
    have hset : {x : P | z ≤ e x} = C.upper := by
      refine Set.ext fun x => ?_
      change z ≤ e x ↔ x ∈ C.upper
      rw [hz, ← hΦ x, Φ.map_rel_iff, macNeilleCut_le_iff_upper]
      refine ⟨fun hx => hx le_rfl, fun hx w (hw : x ≤ w) => ?_⟩
      rw [C.upper_eq] at hx ⊢
      exact fun ⦃l⦄ hl => (hx hl).trans hw
    rw [hset, hz]
    conv_lhs => rw [macNeilleCut_eq_sInf_upper C]
    rw [Φ.map_sInf, ← sInf_image, ← Set.image_comp]
    have hfeq : Φ ∘ macNeillePrincipal = e := funext hΦ
    rw [hfeq]

/-! ### 3. G. Cantor's (1897) Computable Syntactic Ordinals below `ε_0` & Gentzen WF -/

/-- Syntactic ordinal trees below `ε_0`: `zero` denotes `0` and `oadd e r` denotes `ω ^ e + r`. -/
inductive CNFOrd : Type
  | zero : CNFOrd
  | oadd : CNFOrd → CNFOrd → CNFOrd
  deriving Repr

/-- Computable exposed structural decidable equality on `CNFOrd`. -/
@[expose] def cnfDecEq : (a b : CNFOrd) → Decidable (a = b)
  | .zero, .zero => isTrue rfl
  | .zero, .oadd _ _ => isFalse (by intro h; cases h)
  | .oadd _ _, .zero => isFalse (by intro h; cases h)
  | .oadd e₁ r₁, .oadd e₂ r₂ =>
    match cnfDecEq e₁ e₂, cnfDecEq r₁ r₂ with
    | isTrue he, isTrue hr => isTrue (by subst he; subst hr; rfl)
    | isFalse he, _ => isFalse (by intro h; cases h; exact he rfl)
    | _, isFalse hr => isFalse (by intro h; cases h; exact hr rfl)

instance instDecidableEqCNFOrd : DecidableEq CNFOrd :=
  cnfDecEq

/-- Computable strict lexicographic order on `CNFOrd`. -/
@[expose] def cnfLt : CNFOrd → CNFOrd → Bool
  | _, .zero => false
  | .zero, .oadd _ _ => true
  | .oadd e₁ r₁, .oadd e₂ r₂ => if e₁ = e₂ then cnfLt r₁ r₂ else cnfLt e₁ e₂

/-- Computable Boolean Cantor normal form predicate (`ω^{e_1} + ⋯ + ω^{e_k}` with
`e_1 ≥ ⋯ ≥ e_k` and each `e_i` recursively normal). -/
@[expose] def isCantorNormalBool : CNFOrd → Bool
  | .zero => true
  | .oadd e .zero => isCantorNormalBool e
  | .oadd e₁ (.oadd e₂ r) =>
    !(cnfLt e₁ e₂) && isCantorNormalBool e₁ && isCantorNormalBool (.oadd e₂ r)

/-- Cantor normal form predicate `isCantorNormalBool x = true`. -/
@[expose] def IsCantorNormal (x : CNFOrd) : Prop :=
  isCantorNormalBool x = true

/-- Computable decidability of `IsCantorNormal`. -/
instance instDecidableIsCantorNormal (x : CNFOrd) : Decidable (IsCantorNormal x) :=
  inferInstanceAs (Decidable (isCantorNormalBool x = true))

/-- Subtype structure of Cantor normal form ordinals below `ε_0`. -/
@[ext]
structure NormalCNF : Type where
  /-- Underlying syntactic tree. -/
  val : CNFOrd
  /-- Cantor normal form certificate. -/
  normal : IsCantorNormal val
  deriving DecidableEq

private theorem cnfLt_irrefl : ∀ a : CNFOrd, cnfLt a a = false
  | .zero => rfl
  | .oadd _ r => by simp only [cnfLt, ↓reduceIte, cnfLt_irrefl r]

private theorem cnfLt_trichotomy : ∀ a b : CNFOrd,
    cnfLt a b = true ∨ a = b ∨ cnfLt b a = true
  | .zero, .zero => Or.inr (Or.inl rfl)
  | .zero, .oadd _ _ => Or.inl rfl
  | .oadd _ _, .zero => Or.inr (Or.inr rfl)
  | .oadd e₁ r₁, .oadd e₂ r₂ => by
    rcases cnfLt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · have hne : e₁ ≠ e₂ := fun h => by rw [h, cnfLt_irrefl] at hlt; cases hlt
      simp only [cnfLt, hne, ↓reduceIte]
      exact Or.inl hlt
    · simp only [cnfLt, ↓reduceIte]
      rcases cnfLt_trichotomy r₁ r₂ with hrlt | rfl | hrgt
      · exact Or.inl hrlt
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrgt)
    · have hne : e₂ ≠ e₁ := fun h => by rw [h, cnfLt_irrefl] at hgt; cases hgt
      simp only [cnfLt, hne, Ne.symm hne, ↓reduceIte]
      exact Or.inr (Or.inr hgt)

private theorem cnfLt_asymm : ∀ {a b : CNFOrd}, cnfLt a b = true → cnfLt b a = false
  | .zero, .zero, h => by cases h
  | .zero, .oadd _ _, _ => rfl
  | .oadd _ _, .zero, h => by cases h
  | .oadd e₁ r₁, .oadd e₂ r₂, h => by
    by_cases he : e₁ = e₂
    · subst he
      simp only [cnfLt, ↓reduceIte] at h ⊢
      exact cnfLt_asymm h
    · simp only [cnfLt, he, Ne.symm he, ↓reduceIte] at h ⊢
      exact cnfLt_asymm h

private theorem cnfLt_trans : ∀ {a b c : CNFOrd},
    cnfLt a b = true → cnfLt b c = true → cnfLt a c = true
  | .zero, .zero, _, hab, _ => by cases hab
  | .zero, .oadd _ _, .zero, _, hbc => by cases hbc
  | .zero, .oadd _ _, .oadd _ _, _, _ => rfl
  | .oadd _ _, .zero, _, hab, _ => by cases hab
  | .oadd _ _, .oadd _ _, .zero, _, hbc => by cases hbc
  | .oadd e₁ r₁, .oadd e₂ r₂, .oadd e₃ r₃, hab, hbc => by
    by_cases h12 : e₁ = e₂ <;> by_cases h23 : e₂ = e₃
    · subst h12; subst h23
      simp only [cnfLt, ↓reduceIte] at hab hbc ⊢
      exact cnfLt_trans hab hbc
    · subst h12
      simp only [cnfLt, h23, ↓reduceIte] at hbc ⊢
      exact hbc
    · subst h23
      simp only [cnfLt, h12, ↓reduceIte] at hab ⊢
      exact hab
    · simp only [cnfLt, h12, h23, ↓reduceIte] at hab hbc
      have h13 : cnfLt e₁ e₃ = true := cnfLt_trans hab hbc
      have hne13 : e₁ ≠ e₃ := fun h => by rw [h, cnfLt_irrefl] at h13; cases h13
      simp only [cnfLt, hne13, ↓reduceIte, h13]

private theorem cnfLe_iff_lt_or_eq (a b : CNFOrd) :
    cnfLt b a = false ↔ cnfLt a b = true ∨ a = b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases cnfLt_trichotomy a b with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · rw [h] at hgt; cases hgt
  · rcases h with hlt | rfl
    · exact cnfLt_asymm hlt
    · exact cnfLt_irrefl a

/-- Computable `LinearOrder` on `NormalCNF` ordered by `cnfLt`. -/
instance instLinearOrderNormalCNF : LinearOrder NormalCNF where
  le a b := cnfLt b.val a.val = false
  lt a b := cnfLt a.val b.val = true
  le_refl a := by exact cnfLt_irrefl a.val
  le_trans a b c hab hbc := by
    rcases (cnfLe_iff_lt_or_eq a.val b.val).mp hab with h1 | h1 <;>
      rcases (cnfLe_iff_lt_or_eq b.val c.val).mp hbc with h2 | h2
    · exact cnfLt_asymm (cnfLt_trans h1 h2)
    · exact h2 ▸ cnfLt_asymm h1
    · exact h1.symm ▸ cnfLt_asymm h2
    · exact (h1.trans h2) ▸ cnfLt_irrefl a.val
  lt_iff_le_not_ge a b := by
    exact ⟨fun h => ⟨cnfLt_asymm h, by rw [h]; decide⟩,
      fun ⟨_, h⟩ => Bool.eq_true_of_not_eq_false h⟩
  le_antisymm a b hab hba := by
    rcases (cnfLe_iff_lt_or_eq a.val b.val).mp hab with hlt | heq
    · rw [hlt] at hba; cases hba
    · exact NormalCNF.ext heq
  le_total a b := by
    rcases cnfLt_trichotomy a.val b.val with hlt | heq | hgt
    · exact Or.inl (cnfLt_asymm hlt)
    · exact Or.inl (heq ▸ cnfLt_irrefl a.val)
    · exact Or.inr (cnfLt_asymm hgt)
  toDecidableLE a b := inferInstanceAs (Decidable (cnfLt b.val a.val = false))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (cnfLt a.val b.val = true))

/-- Base-`ω` exponentiation `ω ^ e = oadd e zero`. -/
@[expose] def omegaPow (e : CNFOrd) : CNFOrd :=
  .oadd e .zero

/-- Finite ordinal embedding `n ↦ ω ^ 0 + ⋯ + ω ^ 0` (`n` summands). -/
@[expose] def cnfOfNat : ℕ → CNFOrd
  | 0 => .zero
  | n + 1 => .oadd .zero (cnfOfNat n)

/-- First infinite ordinal `ω = ω ^ 1`. -/
@[expose] def cnfOmega : CNFOrd :=
  omegaPow (cnfOfNat 1)

/-- Computable non-commutative ordinal addition preserving `IsCantorNormal`. -/
@[expose] def cnfAdd : CNFOrd → CNFOrd → CNFOrd
  | .zero, b => b
  | a, .zero => a
  | .oadd e₁ r₁, .oadd e₂ r₂ =>
    if cnfLt e₁ e₂ then .oadd e₂ r₂ else .oadd e₁ (cnfAdd r₁ (.oadd e₂ r₂))

/-- Computable non-commutative ordinal multiplication preserving `IsCantorNormal`. -/
@[expose] def cnfMul : CNFOrd → CNFOrd → CNFOrd
  | .zero, _ => .zero
  | _, .zero => .zero
  | .oadd e₁ r₁, .oadd e₂ r₂ =>
    let head := if e₂ = .zero then .oadd e₁ r₁ else omegaPow (cnfAdd e₁ e₂)
    cnfAdd head (cnfMul (.oadd e₁ r₁) r₂)

private def cnfSize : CNFOrd → ℕ
  | .zero => 0
  | .oadd e r => 1 + cnfSize e + cnfSize r

/-- Computable Hessenberg (1906) commutative natural sum preserving `IsCantorNormal`. -/
@[expose] def cnfNatAdd : CNFOrd → CNFOrd → CNFOrd
  | .zero, b => b
  | .oadd e₁ r₁, b => merge e₁ r₁ (cnfNatAdd r₁) b
where
  /-- Structural merge helper for `cnfNatAdd`. -/
  merge (e₁ r₁ : CNFOrd) (addR₁ : CNFOrd → CNFOrd) : CNFOrd → CNFOrd
    | .zero => .oadd e₁ r₁
    | .oadd e₂ r₂ =>
      if cnfLt e₁ e₂ then .oadd e₂ (merge e₁ r₁ addR₁ r₂)
      else .oadd e₁ (addR₁ (.oadd e₂ r₂))

private def cnfHeadGe (e : CNFOrd) : CNFOrd → Prop
  | .zero => True
  | .oadd e₂ _ => cnfLt e e₂ = false

private theorem isCantorNormal_oadd_iff (e r : CNFOrd) :
    IsCantorNormal (.oadd e r) ↔ cnfHeadGe e r ∧ IsCantorNormal e ∧ IsCantorNormal r := by
  cases r with
  | zero =>
    simp only [IsCantorNormal, isCantorNormalBool, cnfHeadGe, true_and, and_true]
  | oadd e₂ r₂ =>
    simp only [IsCantorNormal, isCantorNormalBool, cnfHeadGe, Bool.and_eq_true,
      Bool.not_eq_true', and_assoc]

private theorem cnfHeadGe_mono {e₁ e₂ r : CNFOrd} (hle : cnfLt e₂ e₁ = false)
    (hr : cnfHeadGe e₁ r) : cnfHeadGe e₂ r := by
  cases r with
  | zero => trivial
  | oadd e₃ _ =>
    dsimp only [cnfHeadGe] at hr ⊢
    rcases (cnfLe_iff_lt_or_eq e₁ e₂).mp hle with hlt12 | rfl
    · rcases (cnfLe_iff_lt_or_eq e₃ e₁).mp hr with hlt31 | rfl
      · exact cnfLt_asymm (cnfLt_trans hlt31 hlt12)
      · exact cnfLt_asymm hlt12
    · exact hr

private theorem cnfAdd_zero_right (a : CNFOrd) : cnfAdd a .zero = a := by
  cases a <;> rfl

private theorem cnfHeadGe_cnfAdd {e a b : CNFOrd} (ha : cnfHeadGe e a) (hb : cnfHeadGe e b) :
    cnfHeadGe e (cnfAdd a b) := by
  cases a with
  | zero => exact hb
  | oadd e₁ r₁ =>
    cases b with
    | zero => exact ha
    | oadd e₂ r₂ =>
      simp only [cnfAdd]
      split_ifs
      · exact hb
      · exact ha

/-- Ordinal addition preserves `IsCantorNormal`. -/
theorem isCantorNormal_cnfAdd : ∀ {a b : CNFOrd},
    IsCantorNormal a → IsCantorNormal b → IsCantorNormal (cnfAdd a b)
  | .zero, _, _, hb => hb
  | .oadd _ _, .zero, ha, _ => ha
  | .oadd e₁ r₁, .oadd e₂ r₂, ha, hb => by
    rcases (isCantorNormal_oadd_iff e₁ r₁).mp ha with ⟨hhead₁, he₁, hr₁⟩
    simp only [cnfAdd]
    by_cases hlt : cnfLt e₁ e₂ = true
    · simp only [hlt, ↓reduceIte]
      exact hb
    · have hfls : cnfLt e₁ e₂ = false := Bool.eq_false_iff.mpr hlt
      simp only [hfls, Bool.false_eq_true, ↓reduceIte]
      exact (isCantorNormal_oadd_iff e₁ _).mpr
        ⟨cnfHeadGe_cnfAdd hhead₁ hfls, he₁, isCantorNormal_cnfAdd hr₁ hb⟩

/-- Associativity of syntactic ordinal addition `cnfAdd`. -/
theorem cnfAdd_assoc : ∀ a b c : CNFOrd,
    cnfAdd (cnfAdd a b) c = cnfAdd a (cnfAdd b c)
  | .zero, _, _ => rfl
  | a, .zero, c => by rw [cnfAdd_zero_right]; rfl
  | a, b, .zero => by rw [cnfAdd_zero_right, cnfAdd_zero_right]
  | .oadd e₁ r₁, .oadd e₂ r₂, .oadd e₃ r₃ => by
    simp only [cnfAdd]
    by_cases h12 : cnfLt e₁ e₂ = true
    · simp only [h12, ↓reduceIte]
      by_cases h23 : cnfLt e₂ e₃ = true
      · have h13 : cnfLt e₁ e₃ = true := cnfLt_trans h12 h23
        simp only [h23, ↓reduceIte, cnfAdd, h13]
      · have h23f : cnfLt e₂ e₃ = false := Bool.eq_false_iff.mpr h23
        simp only [h23f, Bool.false_eq_true, ↓reduceIte, cnfAdd, h12]
    · have h12f : cnfLt e₁ e₂ = false := Bool.eq_false_iff.mpr h12
      simp only [h12f, Bool.false_eq_true, ↓reduceIte, cnfAdd]
      by_cases h13 : cnfLt e₁ e₃ = true
      · have h23 : cnfLt e₂ e₃ = true := by
          rcases (cnfLe_iff_lt_or_eq e₂ e₁).mp h12f with h21 | rfl
          · exact cnfLt_trans h21 h13
          · exact h13
        simp only [h13, h23, ↓reduceIte, cnfAdd]
      · have h13f : cnfLt e₁ e₃ = false := Bool.eq_false_iff.mpr h13
        simp only [h13f, Bool.false_eq_true, ↓reduceIte]
        by_cases h23 : cnfLt e₂ e₃ = true
        · simp only [h23, ↓reduceIte, cnfAdd, h13f, Bool.false_eq_true]
          have ih := cnfAdd_assoc r₁ (.oadd e₂ r₂) (.oadd e₃ r₃)
          simpa only [cnfAdd, h23, ↓reduceIte] using congrArg (CNFOrd.oadd e₁) ih
        · have h23f : cnfLt e₂ e₃ = false := Bool.eq_false_iff.mpr h23
          simp only [h23f, Bool.false_eq_true, ↓reduceIte, cnfAdd, h12f]
          have ih := cnfAdd_assoc r₁ (.oadd e₂ r₂) (.oadd e₃ r₃)
          simpa only [cnfAdd, h23f, Bool.false_eq_true, ↓reduceIte] using
            congrArg (CNFOrd.oadd e₁) ih

private theorem cnfLt_oadd_ite_right {e₁ e₃ A B C : CNFOrd}
    (hC : cnfLt e₁ e₃ = false → cnfLt A C = true) :
    cnfLt (.oadd e₁ A) (if cnfLt e₁ e₃ then .oadd e₃ B else .oadd e₁ C) = true := by
  by_cases h13 : cnfLt e₁ e₃ = true
  · have hne : e₁ ≠ e₃ := fun h => by rw [h, cnfLt_irrefl] at h13; cases h13
    simp only [h13, ↓reduceIte, cnfLt, hne]
  · have h13f : cnfLt e₁ e₃ = false := Bool.eq_false_iff.mpr h13
    simp only [h13f, Bool.false_eq_true, ↓reduceIte, cnfLt]
    exact hC h13f

private theorem cnfLe_head_of_oadd_lt {e₂ r₂ e₃ r₃ : CNFOrd}
    (hyz : cnfLt (.oadd e₂ r₂) (.oadd e₃ r₃) = true) : cnfLt e₃ e₂ = false := by
  by_cases he : e₂ = e₃
  · exact he ▸ cnfLt_irrefl e₂
  · simp only [cnfLt, he, ↓reduceIte] at hyz
    exact cnfLt_asymm hyz

private theorem cnfLt_of_lt_of_le {a b c : CNFOrd} (hab : cnfLt a b = true)
    (hbc : cnfLt c b = false) : cnfLt a c = true := by
  rcases (cnfLe_iff_lt_or_eq b c).mp hbc with hlt | rfl
  · exact cnfLt_trans hab hlt
  · exact hab

private theorem cnfLt_self_cnfAdd : ∀ (x z : CNFOrd), z ≠ .zero → cnfLt x (cnfAdd x z) = true
  | .zero, .zero, hz => absurd rfl hz
  | .zero, .oadd _ _, _ => rfl
  | .oadd _ _, .zero, hz => absurd rfl hz
  | .oadd e₁ r₁, .oadd e₃ r₃, _ => by
    simp only [cnfAdd]
    exact cnfLt_oadd_ite_right fun _ => cnfLt_self_cnfAdd r₁ (.oadd e₃ r₃) CNFOrd.noConfusion

private theorem cnfLt_zero_right (a : CNFOrd) : cnfLt a .zero = false := by
  cases a <;> rfl

private theorem cnfMul_zero_left (b : CNFOrd) : cnfMul .zero b = .zero := by
  cases b <;> rfl

private theorem cnfMul_zero_right (a : CNFOrd) : cnfMul a .zero = .zero := by
  cases a <;> rfl

/-- Strict right-monotonicity of syntactic ordinal addition `cnfAdd`. -/
theorem cnfLt_cnfAdd_right : ∀ (x y z : CNFOrd),
    cnfLt y z = true → cnfLt (cnfAdd x y) (cnfAdd x z) = true
  | .zero, _, _, hyz => hyz
  | _, _, .zero, hyz => by rw [cnfLt_zero_right] at hyz; cases hyz
  | x, .zero, .oadd e₃ r₃, _ => by
    rw [cnfAdd_zero_right]
    exact cnfLt_self_cnfAdd x (.oadd e₃ r₃) CNFOrd.noConfusion
  | .oadd e₁ r₁, .oadd e₂ r₂, .oadd e₃ r₃, hyz => by
    simp only [cnfAdd]
    by_cases h12 : cnfLt e₁ e₂ = true
    · have h13 : cnfLt e₁ e₃ = true := cnfLt_of_lt_of_le h12 (cnfLe_head_of_oadd_lt hyz)
      simp only [h12, h13, ↓reduceIte]
      exact hyz
    · have h12f : cnfLt e₁ e₂ = false := Bool.eq_false_iff.mpr h12
      simp only [h12f, Bool.false_eq_true, ↓reduceIte]
      exact cnfLt_oadd_ite_right fun _ => cnfLt_cnfAdd_right r₁ (.oadd e₂ r₂) (.oadd e₃ r₃) hyz

private theorem cnfAdd_oadd_of_headGe {e r b : CNFOrd} (hb : cnfHeadGe e b) :
    cnfAdd (.oadd e r) b = .oadd e (cnfAdd r b) := by
  cases b with
  | zero =>
    rw [cnfAdd_zero_right, cnfAdd_zero_right]
  | oadd e₂ r₂ =>
    dsimp only [cnfHeadGe] at hb
    simp only [cnfAdd, hb, Bool.false_eq_true, ↓reduceIte]

private theorem cnfHeadGe_cnfMul (e₁ r₁ e : CNFOrd) :
    ∀ {b : CNFOrd}, IsCantorNormal b → cnfHeadGe e b →
      cnfHeadGe (cnfAdd e₁ e) (cnfMul (.oadd e₁ r₁) b)
  | .zero, _, _ => trivial
  | .oadd e₂ r₂, hb, hhead => by
    rcases (isCantorNormal_oadd_iff e₂ r₂).mp hb with ⟨hhead₂, _, hr₂⟩
    dsimp only [cnfHeadGe] at hhead
    have hle_add : cnfLt (cnfAdd e₁ e) (cnfAdd e₁ e₂) = false := by
      rcases (cnfLe_iff_lt_or_eq e₂ e).mp hhead with hlt | rfl
      · exact cnfLt_asymm (cnfLt_cnfAdd_right e₁ e₂ e hlt)
      · exact cnfLt_irrefl _
    have hrec : cnfHeadGe (cnfAdd e₁ e) (cnfMul (.oadd e₁ r₁) r₂) :=
      cnfHeadGe_cnfMul e₁ r₁ e hr₂ (cnfHeadGe_mono hhead hhead₂)
    simp only [cnfMul]
    refine cnfHeadGe_cnfAdd ?_ hrec
    by_cases he₂ : e₂ = .zero
    · subst he₂
      simp only [↓reduceIte, cnfHeadGe, cnfAdd_zero_right] at hle_add ⊢
      exact hle_add
    · simp only [he₂, ↓reduceIte, omegaPow, cnfHeadGe]
      exact hle_add

/-- Ordinal multiplication preserves `IsCantorNormal`. -/
theorem isCantorNormal_cnfMul {a : CNFOrd} (ha : IsCantorNormal a) :
    ∀ {b : CNFOrd}, IsCantorNormal b → IsCantorNormal (cnfMul a b)
  | .zero, _ => by rw [cnfMul_zero_right]; rfl
  | .oadd e₂ r₂, hb => by
    cases a with
    | zero => exact rfl
    | oadd e₁ r₁ =>
      rcases (isCantorNormal_oadd_iff e₂ r₂).mp hb with ⟨_, he₂, hr₂⟩
      have he₁ : IsCantorNormal e₁ := ((isCantorNormal_oadd_iff e₁ r₁).mp ha).right.left
      simp only [cnfMul]
      refine isCantorNormal_cnfAdd ?_ (isCantorNormal_cnfMul ha hr₂)
      by_cases hz : e₂ = .zero
      · simp only [hz, ↓reduceIte]
        exact ha
      · simp only [hz, ↓reduceIte, omegaPow, IsCantorNormal, isCantorNormalBool]
        exact isCantorNormal_cnfAdd he₁ he₂

private theorem cnfMul_head_shape (e₁ r₁ : CNFOrd) :
    ∀ {e₂ r₂ : CNFOrd}, IsCantorNormal (.oadd e₂ r₂) →
      ∃ R : CNFOrd, cnfMul (.oadd e₁ r₁) (.oadd e₂ r₂) = .oadd (cnfAdd e₁ e₂) R
  | e₂, r₂, hb => by
    rcases (isCantorNormal_oadd_iff e₂ r₂).mp hb with ⟨hhead₂, _, hr₂⟩
    have htail : cnfHeadGe (cnfAdd e₁ e₂) (cnfMul (.oadd e₁ r₁) r₂) :=
      cnfHeadGe_cnfMul e₁ r₁ e₂ hr₂ hhead₂
    simp only [cnfMul]
    by_cases hz : e₂ = .zero
    · subst hz
      simp only [↓reduceIte, cnfAdd_zero_right] at htail ⊢
      exact ⟨_, cnfAdd_oadd_of_headGe htail⟩
    · simp only [hz, ↓reduceIte, omegaPow]
      exact ⟨_, cnfAdd_oadd_of_headGe htail⟩

private theorem cnfMul_absorb_lt {e₁ r₁ d₁ d₂ R : CNFOrd} (hlt : cnfLt d₁ d₂ = true) :
    cnfAdd (if d₁ = .zero then .oadd e₁ r₁ else omegaPow (cnfAdd e₁ d₁))
      (.oadd (cnfAdd e₁ d₂) R) = .oadd (cnfAdd e₁ d₂) R := by
  have hadd_lt : cnfLt (cnfAdd e₁ d₁) (cnfAdd e₁ d₂) = true := cnfLt_cnfAdd_right e₁ d₁ d₂ hlt
  by_cases hd₁ : d₁ = .zero
  · subst hd₁
    rw [cnfAdd_zero_right] at hadd_lt
    simp only [↓reduceIte, cnfAdd, hadd_lt]
  · simp only [hd₁, ↓reduceIte, omegaPow, cnfAdd, hadd_lt]

private theorem cnfMul_cnfAdd_absorb (e₁ r₁ : CNFOrd) :
    ∀ {y : CNFOrd} {e₃ r₃ : CNFOrd},
      IsCantorNormal y → IsCantorNormal (.oadd e₃ r₃) →
      (∀ d s, y = .oadd d s → cnfLt d e₃ = true) →
      cnfAdd (cnfMul (.oadd e₁ r₁) y) (cnfMul (.oadd e₁ r₁) (.oadd e₃ r₃)) =
        cnfMul (.oadd e₁ r₁) (.oadd e₃ r₃)
  | .zero, _, _, _, _, _ => rfl
  | .oadd e₂ r₂, e₃, r₃, hy, hz, hlt_fn => by
    have hlt23 : cnfLt e₂ e₃ = true := hlt_fn e₂ r₂ rfl
    rcases (isCantorNormal_oadd_iff e₂ r₂).mp hy with ⟨hhead₂, _, hr₂⟩
    have hr₂_lt : ∀ d s, r₂ = .oadd d s → cnfLt d e₃ = true := by
      intro d s hds
      subst hds
      dsimp only [cnfHeadGe] at hhead₂
      rcases (cnfLe_iff_lt_or_eq d e₂).mp hhead₂ with hde | rfl
      · exact cnfLt_trans hde hlt23
      · exact hlt23
    have ih := cnfMul_cnfAdd_absorb e₁ r₁ hr₂ hz hr₂_lt
    rcases cnfMul_head_shape e₁ r₁ hz with ⟨Rz, hRz⟩
    calc
      cnfAdd (cnfMul (.oadd e₁ r₁) (.oadd e₂ r₂)) (cnfMul (.oadd e₁ r₁) (.oadd e₃ r₃))
          = cnfAdd (if e₂ = .zero then .oadd e₁ r₁ else omegaPow (cnfAdd e₁ e₂))
              (cnfAdd (cnfMul (.oadd e₁ r₁) r₂) (cnfMul (.oadd e₁ r₁) (.oadd e₃ r₃))) := by
            simp only [cnfMul]
            exact cnfAdd_assoc _ _ _
      _ = cnfAdd (if e₂ = .zero then .oadd e₁ r₁ else omegaPow (cnfAdd e₁ e₂))
            (.oadd (cnfAdd e₁ e₃) Rz) := by rw [ih, hRz]
      _ = .oadd (cnfAdd e₁ e₃) Rz := cnfMul_absorb_lt hlt23
      _ = cnfMul (.oadd e₁ r₁) (.oadd e₃ r₃) := hRz.symm

/-- Left-distributivity of `cnfMul` over `cnfAdd` on Cantor normal forms. -/
theorem cnfMul_cnfAdd (x : CNFOrd) :
    ∀ {y z : CNFOrd}, IsCantorNormal y → IsCantorNormal z →
      cnfMul x (cnfAdd y z) = cnfAdd (cnfMul x y) (cnfMul x z)
  | .zero, _, _, _ => by rw [cnfMul_zero_right]; rfl
  | _, .zero, _, _ => by
    rw [cnfAdd_zero_right, cnfMul_zero_right, cnfAdd_zero_right]
  | .oadd e₂ r₂, .oadd e₃ r₃, hy, hz => by
    cases x with
    | zero => rw [cnfMul_zero_left, cnfMul_zero_left, cnfMul_zero_left]; rfl
    | oadd e₁ r₁ =>
      by_cases h23 : cnfLt e₂ e₃ = true
      · have hadd : cnfAdd (.oadd e₂ r₂) (.oadd e₃ r₃) = .oadd e₃ r₃ := by
          simp only [cnfAdd, h23, ↓reduceIte]
        rw [hadd]
        refine (cnfMul_cnfAdd_absorb e₁ r₁ hy hz fun d _ h => ?_).symm
        cases h
        exact h23
      · have h23f : cnfLt e₂ e₃ = false := Bool.eq_false_iff.mpr h23
        have hr₂ : IsCantorNormal r₂ := ((isCantorNormal_oadd_iff e₂ r₂).mp hy).right.right
        calc
          cnfMul (.oadd e₁ r₁) (cnfAdd (.oadd e₂ r₂) (.oadd e₃ r₃))
              = cnfAdd (if e₂ = .zero then .oadd e₁ r₁ else omegaPow (cnfAdd e₁ e₂))
                  (cnfMul (.oadd e₁ r₁) (cnfAdd r₂ (.oadd e₃ r₃))) := by
                simp only [cnfAdd, h23f, Bool.false_eq_true, ↓reduceIte, cnfMul]
          _ = cnfAdd (if e₂ = .zero then .oadd e₁ r₁ else omegaPow (cnfAdd e₁ e₂))
                (cnfAdd (cnfMul (.oadd e₁ r₁) r₂) (cnfMul (.oadd e₁ r₁) (.oadd e₃ r₃))) := by
                rw [cnfMul_cnfAdd (.oadd e₁ r₁) hr₂ hz]
          _ = cnfAdd (cnfMul (.oadd e₁ r₁) (.oadd e₂ r₂))
                (cnfMul (.oadd e₁ r₁) (.oadd e₃ r₃)) := by
                rw [← cnfAdd_assoc]
                rfl

private theorem cnfMul_omegaPow_zero (a : CNFOrd) : cnfMul a (omegaPow .zero) = a := by
  cases a with
  | zero => rfl
  | oadd e r =>
    simp only [omegaPow, cnfMul, ↓reduceIte, cnfAdd_zero_right]

private theorem cnfMul_assoc_omegaPow {x y : CNFOrd} (hy : IsCantorNormal y) (e : CNFOrd) :
    cnfMul (cnfMul x y) (omegaPow e) = cnfMul x (cnfMul y (omegaPow e)) := by
  by_cases he : e = .zero
  · subst he
    rw [cnfMul_omegaPow_zero, cnfMul_omegaPow_zero]
  · cases x with
    | zero => rw [cnfMul_zero_left, cnfMul_zero_left, cnfMul_zero_left]
    | oadd e₁ r₁ =>
      cases y with
      | zero => rw [cnfMul_zero_right, cnfMul_zero_left, cnfMul_zero_right]
      | oadd e₂ r₂ =>
        rcases cnfMul_head_shape e₁ r₁ hy with ⟨R, hR⟩
        have he2e_ne : cnfAdd e₂ e ≠ .zero := by
          cases e₂ with
          | zero => exact he
          | oadd _ _ =>
            cases e with
            | zero => exact absurd rfl he
            | oadd _ _ => simp only [cnfAdd]; split_ifs <;> exact CNFOrd.noConfusion
        rw [hR]
        simp only [omegaPow, cnfMul, he, he2e_ne, ↓reduceIte, cnfAdd_zero_right, cnfAdd_assoc]

/-- Associativity of `cnfMul` on Cantor normal forms. -/
theorem cnfMul_assoc {x y : CNFOrd} (hy : IsCantorNormal y) :
    ∀ {z : CNFOrd}, IsCantorNormal z → cnfMul (cnfMul x y) z = cnfMul x (cnfMul y z)
  | .zero, _ => by rw [cnfMul_zero_right, cnfMul_zero_right, cnfMul_zero_right]
  | .oadd e₃ r₃, hz => by
    rcases (isCantorNormal_oadd_iff e₃ r₃).mp hz with ⟨hhead₃, he₃, hr₃⟩
    have hz_split : CNFOrd.oadd e₃ r₃ = cnfAdd (omegaPow e₃) r₃ := by
      simpa only [omegaPow, cnfAdd] using (cnfAdd_oadd_of_headGe (r := .zero) hhead₃).symm
    have hnorm_pow : IsCantorNormal (omegaPow e₃) := he₃
    rw [hz_split,
      cnfMul_cnfAdd (cnfMul x y) hnorm_pow hr₃,
      cnfMul_assoc_omegaPow hy e₃,
      cnfMul_assoc hy hr₃,
      ← cnfMul_cnfAdd x (isCantorNormal_cnfMul hy hnorm_pow) (isCantorNormal_cnfMul hy hr₃),
      ← cnfMul_cnfAdd y hnorm_pow hr₃]

private theorem cnfLt_cnfMul_right {e₁ r₁ : CNFOrd} :
    ∀ {y z : CNFOrd}, IsCantorNormal y → IsCantorNormal z → cnfLt y z = true →
      cnfLt (cnfMul (.oadd e₁ r₁) y) (cnfMul (.oadd e₁ r₁) z) = true
  | y, .zero, _, _, hyz => by rw [cnfLt_zero_right] at hyz; cases hyz
  | .zero, .oadd e₃ r₃, _, hz, _ => by
    rcases cnfMul_head_shape e₁ r₁ hz with ⟨Rz, hRz⟩
    rw [hRz]
    rfl
  | .oadd e₂ r₂, .oadd e₃ r₃, hy, hz, hyz => by
    by_cases he : e₂ = e₃
    · subst he
      simp only [cnfLt, ↓reduceIte] at hyz
      have hr₂ : IsCantorNormal r₂ := ((isCantorNormal_oadd_iff e₂ r₂).mp hy).right.right
      have hr₃ : IsCantorNormal r₃ := ((isCantorNormal_oadd_iff e₂ r₃).mp hz).right.right
      simp only [cnfMul]
      exact cnfLt_cnfAdd_right _ _ _ (cnfLt_cnfMul_right hr₂ hr₃ hyz)
    · simp only [cnfLt, he, ↓reduceIte] at hyz
      rcases cnfMul_head_shape e₁ r₁ hy with ⟨Ry, hRy⟩
      rcases cnfMul_head_shape e₁ r₁ hz with ⟨Rz, hRz⟩
      have hlt_exp : cnfLt (cnfAdd e₁ e₂) (cnfAdd e₁ e₃) = true :=
        cnfLt_cnfAdd_right e₁ e₂ e₃ hyz
      have hne_exp : cnfAdd e₁ e₂ ≠ cnfAdd e₁ e₃ :=
        fun h => by rw [h, cnfLt_irrefl] at hlt_exp; cases hlt_exp
      rw [hRy, hRz]
      simp only [cnfLt, hne_exp, ↓reduceIte, hlt_exp]

/-- Every finite ordinal embedding `cnfOfNat n` is in Cantor normal form. -/
theorem isCantorNormal_cnfOfNat : ∀ n : ℕ, IsCantorNormal (cnfOfNat n)
  | 0 => rfl
  | k + 1 =>
    (isCantorNormal_oadd_iff .zero (cnfOfNat k)).mpr
      ⟨by cases k <;> trivial, rfl, isCantorNormal_cnfOfNat k⟩

/-- Base-`ω` exponentiation homomorphism `ω ^ (x + y) = ω ^ x · ω ^ y`. -/
theorem omegaPow_cnfAdd (x y : CNFOrd) :
    omegaPow (cnfAdd x y) = cnfMul (omegaPow x) (omegaPow y) := by
  by_cases hy0 : y = .zero
  · subst hy0
    rw [cnfAdd_zero_right, cnfMul_omegaPow_zero]
  · simp only [omegaPow, cnfMul, hy0, ↓reduceIte, cnfAdd_zero_right]

/-- Base-`ω` exponentiation strictly preserves `cnfLt`. -/
theorem cnfLt_omegaPow (x y : CNFOrd) : cnfLt (omegaPow x) (omegaPow y) = cnfLt x y := by
  simp only [omegaPow, cnfLt]
  split_ifs with heq
  · subst heq
    exact (cnfLt_irrefl x).symm
  · rfl

/-- Strict right-monotonicity of `cnfMul` for nonzero left factors `x ≠ .zero`. -/
theorem cnfLt_cnfMul_right_of_ne_zero {x y z : CNFOrd} (hx : x ≠ .zero)
    (hy : IsCantorNormal y) (hz : IsCantorNormal z) (hyz : cnfLt y z = true) :
    cnfLt (cnfMul x y) (cnfMul x z) = true := by
  cases x with
  | zero => exact absurd rfl hx
  | oadd e₁ r₁ => exact cnfLt_cnfMul_right hy hz hyz

private theorem cnfNatAdd_zero_left (b : CNFOrd) : cnfNatAdd .zero b = b := rfl

private theorem cnfNatAdd_zero_right : ∀ a : CNFOrd, cnfNatAdd a .zero = a
  | .zero => rfl
  | .oadd _ _ => rfl

private theorem cnfNatAdd_oadd_oadd (e₁ r₁ e₂ r₂ : CNFOrd) :
    cnfNatAdd (.oadd e₁ r₁) (.oadd e₂ r₂) =
      if cnfLt e₁ e₂ then .oadd e₂ (cnfNatAdd (.oadd e₁ r₁) r₂)
      else .oadd e₁ (cnfNatAdd r₁ (.oadd e₂ r₂)) := rfl

private theorem cnfHeadGe_cnfNatAdd {e x y : CNFOrd} (hx : cnfHeadGe e x) (hy : cnfHeadGe e y) :
    cnfHeadGe e (cnfNatAdd x y) := by
  cases x with
  | zero =>
    rw [cnfNatAdd_zero_left]
    exact hy
  | oadd e₁ r₁ =>
    cases y with
    | zero =>
      rw [cnfNatAdd_zero_right]
      exact hx
    | oadd e₂ r₂ =>
      rw [cnfNatAdd_oadd_oadd]
      split_ifs
      · exact hy
      · exact hx

/-- Hessenberg natural sum preserves `IsCantorNormal`. -/
theorem isCantorNormal_cnfNatAdd : ∀ (x y : CNFOrd),
    IsCantorNormal x → IsCantorNormal y → IsCantorNormal (cnfNatAdd x y)
  | .zero, y, _, hy => by rw [cnfNatAdd_zero_left]; exact hy
  | x, .zero, hx, _ => by rw [cnfNatAdd_zero_right]; exact hx
  | .oadd e₁ r₁, .oadd e₂ r₂, hx, hy => by
    rcases (isCantorNormal_oadd_iff e₁ r₁).mp hx with ⟨hhead₁, he₁, hr₁⟩
    rcases (isCantorNormal_oadd_iff e₂ r₂).mp hy with ⟨hhead₂, he₂, hr₂⟩
    rw [cnfNatAdd_oadd_oadd]
    by_cases h12 : cnfLt e₁ e₂ = true
    · simp only [h12, ↓reduceIte]
      exact (isCantorNormal_oadd_iff e₂ _).mpr
        ⟨cnfHeadGe_cnfNatAdd (cnfLt_asymm h12) hhead₂, he₂,
          isCantorNormal_cnfNatAdd (.oadd e₁ r₁) r₂ hx hr₂⟩
    · have h12f : cnfLt e₁ e₂ = false := Bool.eq_false_iff.mpr h12
      simp only [h12f, Bool.false_eq_true, ↓reduceIte]
      exact (isCantorNormal_oadd_iff e₁ _).mpr
        ⟨cnfHeadGe_cnfNatAdd hhead₁ h12f, he₁,
          isCantorNormal_cnfNatAdd r₁ (.oadd e₂ r₂) hr₁ hy⟩
termination_by x y => cnfSize x + cnfSize y
decreasing_by
  all_goals
    simp only [cnfSize]
    omega

private theorem cnfNatAdd_oadd_left {e r₁ y : CNFOrd} (hy : cnfHeadGe e y) :
    cnfNatAdd (.oadd e r₁) y = .oadd e (cnfNatAdd r₁ y) := by
  cases y with
  | zero =>
    rw [cnfNatAdd_zero_right, cnfNatAdd_zero_right]
  | oadd e₂ r₂ =>
    dsimp only [cnfHeadGe] at hy
    rw [cnfNatAdd_oadd_oadd]
    simp only [hy, Bool.false_eq_true, ↓reduceIte]

private theorem cnfNatAdd_oadd_right : ∀ {x e r₂ : CNFOrd},
    IsCantorNormal x → cnfHeadGe e x → cnfHeadGe e r₂ →
      cnfNatAdd x (.oadd e r₂) = .oadd e (cnfNatAdd x r₂)
  | .zero, e, r₂, _, _, _ => by
    rw [cnfNatAdd_zero_left, cnfNatAdd_zero_left]
  | .oadd d₁ s₁, e, r₂, hx, hx_head, hr₂_head => by
    dsimp only [cnfHeadGe] at hx_head
    rcases (cnfLe_iff_lt_or_eq d₁ e).mp hx_head with hlt | rfl
    · rw [cnfNatAdd_oadd_oadd]
      simp only [hlt, ↓reduceIte]
    · rcases (isCantorNormal_oadd_iff d₁ s₁).mp hx with ⟨hhead_s₁, _, hs₁⟩
      rw [cnfNatAdd_oadd_oadd]
      simp only [cnfLt_irrefl d₁, Bool.false_eq_true, ↓reduceIte]
      rw [cnfNatAdd_oadd_right hs₁ hhead_s₁ hr₂_head, cnfNatAdd_oadd_left hr₂_head]

/-- Commutativity of Hessenberg's natural sum `cnfNatAdd` on Cantor normal forms. -/
theorem cnfNatAdd_comm : ∀ (x y : CNFOrd),
    IsCantorNormal x → IsCantorNormal y → cnfNatAdd x y = cnfNatAdd y x
  | .zero, y, _, _ => by rw [cnfNatAdd_zero_left, cnfNatAdd_zero_right]
  | x, .zero, _, _ => by rw [cnfNatAdd_zero_right, cnfNatAdd_zero_left]
  | .oadd e₁ r₁, .oadd e₂ r₂, hx, hy => by
    rcases (isCantorNormal_oadd_iff e₁ r₁).mp hx with ⟨hhead₁, _, hr₁⟩
    rcases (isCantorNormal_oadd_iff e₂ r₂).mp hy with ⟨hhead₂, _, hr₂⟩
    rcases cnfLt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · have h21f : cnfLt e₂ e₁ = false := cnfLt_asymm hlt
      rw [cnfNatAdd_oadd_oadd, cnfNatAdd_oadd_oadd]
      simp only [hlt, h21f, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (CNFOrd.oadd e₂) (cnfNatAdd_comm (.oadd e₁ r₁) r₂ hx hr₂)
    · rw [cnfNatAdd_oadd_oadd, cnfNatAdd_oadd_oadd]
      simp only [cnfLt_irrefl e₁, Bool.false_eq_true, ↓reduceIte]
      rw [cnfNatAdd_oadd_right hr₁ hhead₁ hhead₂,
        cnfNatAdd_oadd_right hr₂ hhead₂ hhead₁,
        cnfNatAdd_comm r₁ r₂ hr₁ hr₂]
    · have h12f : cnfLt e₁ e₂ = false := cnfLt_asymm hgt
      rw [cnfNatAdd_oadd_oadd, cnfNatAdd_oadd_oadd]
      simp only [h12f, Bool.false_eq_true, hgt, ↓reduceIte]
      exact congrArg (CNFOrd.oadd e₁) (cnfNatAdd_comm r₁ (.oadd e₂ r₂) hr₁ hy)
termination_by x y => cnfSize x + cnfSize y
decreasing_by
  all_goals
    simp only [cnfSize]
    omega

/-- Associativity of Hessenberg's natural sum `cnfNatAdd` on Cantor normal forms. -/
theorem cnfNatAdd_assoc : ∀ (x y z : CNFOrd),
    IsCantorNormal x → IsCantorNormal y → IsCantorNormal z →
      cnfNatAdd (cnfNatAdd x y) z = cnfNatAdd x (cnfNatAdd y z)
  | .zero, y, z, _, _, _ => by rw [cnfNatAdd_zero_left, cnfNatAdd_zero_left]
  | x, .zero, z, _, _, _ => by rw [cnfNatAdd_zero_right, cnfNatAdd_zero_left]
  | x, y, .zero, _, _, _ => by rw [cnfNatAdd_zero_right, cnfNatAdd_zero_right]
  | .oadd e₁ r₁, .oadd e₂ r₂, .oadd e₃ r₃, hx, hy, hz => by
    rcases (isCantorNormal_oadd_iff e₁ r₁).mp hx with ⟨_, _, hr₁⟩
    rcases (isCantorNormal_oadd_iff e₂ r₂).mp hy with ⟨_, _, hr₂⟩
    rcases (isCantorNormal_oadd_iff e₃ r₃).mp hz with ⟨_, _, hr₃⟩
    by_cases hmax3 : cnfLt e₁ e₃ = true ∧ cnfLt e₂ e₃ = true
    · rcases hmax3 with ⟨h13, h23⟩
      have hxy_lt : ∀ d s, cnfNatAdd (.oadd e₁ r₁) (.oadd e₂ r₂) = .oadd d s →
          cnfLt d e₃ = true := by
        rw [cnfNatAdd_oadd_oadd]
        split_ifs <;> intro d _ h <;> cases h <;> assumption
      have hlhs : cnfNatAdd (cnfNatAdd (.oadd e₁ r₁) (.oadd e₂ r₂)) (.oadd e₃ r₃) =
          .oadd e₃ (cnfNatAdd (cnfNatAdd (.oadd e₁ r₁) (.oadd e₂ r₂)) r₃) := by
        cases hxy_eq : cnfNatAdd (.oadd e₁ r₁) (.oadd e₂ r₂) with
        | zero => rw [cnfNatAdd_zero_left, cnfNatAdd_zero_left]
        | oadd d s =>
          rw [cnfNatAdd_oadd_oadd]
          simp only [hxy_lt d s hxy_eq, ↓reduceIte]
      have hyz : cnfNatAdd (.oadd e₂ r₂) (.oadd e₃ r₃) =
          .oadd e₃ (cnfNatAdd (.oadd e₂ r₂) r₃) := by
        rw [cnfNatAdd_oadd_oadd]; simp only [h23, ↓reduceIte]
      rw [hlhs, hyz]
      conv_rhs => rw [cnfNatAdd_oadd_oadd]
      simp only [h13, ↓reduceIte]
      exact congrArg (CNFOrd.oadd e₃)
        (cnfNatAdd_assoc (.oadd e₁ r₁) (.oadd e₂ r₂) r₃ hx hy hr₃)
    · by_cases h12 : cnfLt e₁ e₂ = true
      · have h23f : cnfLt e₂ e₃ = false :=
          Bool.eq_false_iff.mpr fun h23 => hmax3 ⟨cnfLt_trans h12 h23, h23⟩
        have h21f : cnfLt e₂ e₁ = false := cnfLt_asymm h12
        have hxy : cnfNatAdd (.oadd e₁ r₁) (.oadd e₂ r₂) =
            .oadd e₂ (cnfNatAdd (.oadd e₁ r₁) r₂) := by
          rw [cnfNatAdd_oadd_oadd]; simp only [h12, ↓reduceIte]
        have hyz : cnfNatAdd (.oadd e₂ r₂) (.oadd e₃ r₃) =
            .oadd e₂ (cnfNatAdd r₂ (.oadd e₃ r₃)) := by
          rw [cnfNatAdd_oadd_oadd]; simp only [h23f, Bool.false_eq_true, ↓reduceIte]
        have hhead_r2z : cnfHeadGe e₂ (cnfNatAdd r₂ (.oadd e₃ r₃)) :=
          cnfHeadGe_cnfNatAdd ((isCantorNormal_oadd_iff e₂ r₂).mp hy).left h23f
        rw [hxy, cnfNatAdd_oadd_left (y := .oadd e₃ r₃) h23f, hyz,
          cnfNatAdd_oadd_right hx h21f hhead_r2z]
        exact congrArg (CNFOrd.oadd e₂)
          (cnfNatAdd_assoc (.oadd e₁ r₁) r₂ (.oadd e₃ r₃) hx hr₂ hz)
      · have h12f : cnfLt e₁ e₂ = false := Bool.eq_false_iff.mpr h12
        have h13f : cnfLt e₁ e₃ = false := Bool.eq_false_iff.mpr fun h13 =>
          hmax3 ⟨h13, by
            rcases (cnfLe_iff_lt_or_eq e₂ e₁).mp h12f with h21 | rfl
            · exact cnfLt_trans h21 h13
            · exact h13⟩
        have hhead_yz : cnfHeadGe e₁ (cnfNatAdd (.oadd e₂ r₂) (.oadd e₃ r₃)) :=
          cnfHeadGe_cnfNatAdd h12f h13f
        rw [cnfNatAdd_oadd_left (y := .oadd e₂ r₂) h12f,
          cnfNatAdd_oadd_left (y := .oadd e₃ r₃) h13f,
          cnfNatAdd_oadd_left hhead_yz]
        exact congrArg (CNFOrd.oadd e₁)
          (cnfNatAdd_assoc r₁ (.oadd e₂ r₂) (.oadd e₃ r₃) hr₁ hy hz)
termination_by x y z => cnfSize x + cnfSize y + cnfSize z
decreasing_by
  all_goals
    simp only [cnfSize]
    omega

private theorem cnfLt_self_cnfNatAdd : ∀ (x e₃ r₃ : CNFOrd),
    cnfLt x (cnfNatAdd x (.oadd e₃ r₃)) = true
  | .zero, _, _ => by rw [cnfNatAdd_zero_left]; rfl
  | .oadd e₁ r₁, e₃, r₃ => by
    rw [cnfNatAdd_oadd_oadd]
    exact cnfLt_oadd_ite_right fun _ => cnfLt_self_cnfNatAdd r₁ e₃ r₃

/-- Strict right-monotonicity of Hessenberg's natural sum `cnfNatAdd`. -/
theorem cnfLt_cnfNatAdd_right : ∀ (x y z : CNFOrd),
    cnfLt y z = true → cnfLt (cnfNatAdd x y) (cnfNatAdd x z) = true
  | .zero, y, z, hyz => by rw [cnfNatAdd_zero_left, cnfNatAdd_zero_left]; exact hyz
  | _, _, .zero, hyz => by rw [cnfLt_zero_right] at hyz; cases hyz
  | x, .zero, .oadd e₃ r₃, _ => by
    rw [cnfNatAdd_zero_right]
    exact cnfLt_self_cnfNatAdd x e₃ r₃
  | .oadd e₁ r₁, .oadd e₂ r₂, .oadd e₃ r₃, hyz => by
    rw [cnfNatAdd_oadd_oadd, cnfNatAdd_oadd_oadd]
    by_cases h12 : cnfLt e₁ e₂ = true
    · have h13 : cnfLt e₁ e₃ = true := cnfLt_of_lt_of_le h12 (cnfLe_head_of_oadd_lt hyz)
      simp only [h12, h13, ↓reduceIte]
      by_cases he : e₂ = e₃
      · subst he
        simp only [cnfLt, ↓reduceIte] at hyz ⊢
        exact cnfLt_cnfNatAdd_right (.oadd e₁ r₁) r₂ r₃ hyz
      · simp only [cnfLt, he, ↓reduceIte] at hyz ⊢
        exact hyz
    · have h12f : cnfLt e₁ e₂ = false := Bool.eq_false_iff.mpr h12
      simp only [h12f, Bool.false_eq_true, ↓reduceIte]
      exact cnfLt_oadd_ite_right fun _ => cnfLt_cnfNatAdd_right r₁ (.oadd e₂ r₂) (.oadd e₃ r₃) hyz
termination_by x y z => cnfSize x + cnfSize y + cnfSize z
decreasing_by
  all_goals
    simp only [cnfSize]
    omega

/-- Strict left-monotonicity of Hessenberg's natural sum `cnfNatAdd` on Cantor normal forms. -/
theorem cnfLt_cnfNatAdd_left {x y z : CNFOrd} (hx : IsCantorNormal x) (hy : IsCantorNormal y)
    (hz : IsCantorNormal z) (hyz : cnfLt y z = true) :
    cnfLt (cnfNatAdd y x) (cnfNatAdd z x) = true := by
  rw [cnfNatAdd_comm y x hy hx, cnfNatAdd_comm z x hz hx]
  exact cnfLt_cnfNatAdd_right x y z hyz

/-- Strict order relation restricted to Cantor normal form ordinals below `ε_0`. -/
@[expose] def CNFOrdLt (x y : CNFOrd) : Prop :=
  IsCantorNormal x ∧ IsCantorNormal y ∧ cnfLt x y = true

private theorem acc_cnfOrdLt_zero : Acc CNFOrdLt .zero :=
  Acc.intro CNFOrd.zero fun _ hy => by
    have h := hy.right.right
    rw [cnfLt_zero_right] at h
    cases h

private def GentzenJump (x : CNFOrd) : Prop :=
  ∀ r : CNFOrd, IsCantorNormal (.oadd x r) → Acc CNFOrdLt r → Acc CNFOrdLt (.oadd x r)

private theorem acc_below_exp {x : CNFOrd} (hx_norm : IsCantorNormal x)
    (ih_x : ∀ x' : CNFOrd, CNFOrdLt x' x → GentzenJump x') :
    ∀ y : CNFOrd, IsCantorNormal y →
      (∀ e' r' : CNFOrd, y = .oadd e' r' → cnfLt e' x = true) → Acc CNFOrdLt y
  | .zero, _, _ => acc_cnfOrdLt_zero
  | .oadd e' r', hy, hlt_exp => by
    rcases (isCantorNormal_oadd_iff e' r').mp hy with ⟨hhead', he', hr'⟩
    have he'_lt : cnfLt e' x = true := hlt_exp e' r' rfl
    have hr'_lt : ∀ e'' r'' : CNFOrd, r' = .oadd e'' r'' → cnfLt e'' x = true := by
      intro e'' r'' hr'_eq
      subst hr'_eq
      dsimp only [cnfHeadGe] at hhead'
      rcases (cnfLe_iff_lt_or_eq e'' e').mp hhead' with hlt'' | rfl
      · exact cnfLt_trans hlt'' he'_lt
      · exact he'_lt
    exact ih_x e' ⟨he', hx_norm, he'_lt⟩ r' hy (acc_below_exp hx_norm ih_x r' hr' hr'_lt)

private theorem gentzen_jump_of_acc {x : CNFOrd} (hacc : Acc CNFOrdLt x) : GentzenJump x := by
  induction hacc with
  | intro x _ ih_x =>
    intro r hxr hr_acc
    induction hr_acc with
    | intro r _ ih_r =>
      have hx_norm : IsCantorNormal x := ((isCantorNormal_oadd_iff x r).mp hxr).right.left
      refine Acc.intro (CNFOrd.oadd x r) fun y hy_rel => ?_
      rcases hy_rel with ⟨hy_norm, _, hylt⟩
      cases y with
      | zero => exact acc_cnfOrdLt_zero
      | oadd e' r' =>
        by_cases hex : e' = x
        · subst hex
          simp only [cnfLt, ↓reduceIte] at hylt
          have hr'_norm : IsCantorNormal r' :=
            ((isCantorNormal_oadd_iff e' r').mp hy_norm).right.right
          exact ih_r r' ⟨hr'_norm, ((isCantorNormal_oadd_iff e' r).mp hxr).right.right, hylt⟩
            hy_norm
        · simp only [cnfLt, hex, ↓reduceIte] at hylt
          exact acc_below_exp hx_norm ih_x (.oadd e' r') hy_norm fun d _ hd => by
            cases hd
            exact hylt

/-- G. Gentzen's exponential accessibility jump (1936). -/
theorem gentzen_acc_omegaPow {x : CNFOrd} (hacc : Acc CNFOrdLt x) :
    Acc CNFOrdLt (omegaPow x) := by
  by_cases hx : IsCantorNormal x
  · exact gentzen_jump_of_acc hacc .zero hx acc_cnfOrdLt_zero
  · exact Acc.intro (omegaPow x) fun _ hrel => absurd hrel.right.left hx

private theorem acc_cnfOrdLt_all : ∀ z : CNFOrd, Acc CNFOrdLt z
  | .zero => acc_cnfOrdLt_zero
  | .oadd x r => by
    by_cases hxr : IsCantorNormal (.oadd x r)
    · exact gentzen_jump_of_acc (acc_cnfOrdLt_all x) r hxr (acc_cnfOrdLt_all r)
    · exact Acc.intro (CNFOrd.oadd x r) fun _ hrel => absurd hrel.right.left hxr

/-- Unconditional transfinite well-foundedness of Cantor normal forms below `ε_0` (`CNFOrdLt`). -/
theorem wellFounded_cnfOrdLt : WellFounded CNFOrdLt :=
  ⟨acc_cnfOrdLt_all⟩

/-- Well-foundedness of the strict order `(<)` on `NormalCNF`. -/
theorem wellFounded_normalCNF_lt : WellFounded (fun a b : NormalCNF => a < b) :=
  Subrelation.wf (r := InvImage CNFOrdLt NormalCNF.val)
    (fun {a b} h => ⟨a.normal, b.normal, h⟩)
    (InvImage.wf NormalCNF.val wellFounded_cnfOrdLt)

/-! ### 4. R. L. Goodstein's (1944) Unconditional Hereditary Base-Bump Termination Theorem -/

/-- Syntactic hereditary base tree: `hzero` represents `0` and `hadd e c r` represents
`c * b ^ (evalHBase b e) + evalHBase b r`. -/
inductive HBaseTree : Type
  | hzero : HBaseTree
  | hadd : HBaseTree → ℕ → HBaseTree → HBaseTree
  deriving Repr

/-- Computable exposed structural decidable equality on `HBaseTree`. -/
@[expose] def hBaseDecEq : (a b : HBaseTree) → Decidable (a = b)
  | .hzero, .hzero => isTrue rfl
  | .hzero, .hadd _ _ _ => isFalse (by intro h; cases h)
  | .hadd _ _ _, .hzero => isFalse (by intro h; cases h)
  | .hadd e₁ c₁ r₁, .hadd e₂ c₂ r₂ =>
    match hBaseDecEq e₁ e₂, decEq c₁ c₂, hBaseDecEq r₁ r₂ with
    | isTrue he, isTrue hc, isTrue hr => isTrue (by subst he; subst hc; subst hr; rfl)
    | isFalse he, _, _ => isFalse (by intro h; cases h; exact he rfl)
    | _, isFalse hc, _ => isFalse (by intro h; cases h; exact hc rfl)
    | _, _, isFalse hr => isFalse (by intro h; cases h; exact hr rfl)

instance instDecidableEqHBaseTree : DecidableEq HBaseTree :=
  hBaseDecEq

/-- Computable base-`b` evaluation of a hereditary base tree. -/
@[expose] def evalHBase (b : ℕ) : HBaseTree → ℕ
  | .hzero => 0
  | .hadd e c r => c * b ^ evalHBase b e + evalHBase b r

/-- Canonical Boolean hereditary base-`b` validity predicate (`2 ≤ b`, `1 ≤ c < b`, strictly
descending evaluated exponents, and recursively valid exponent subtrees). -/
@[expose] def isHereditaryBaseBool (b : ℕ) : HBaseTree → Bool
  | .hzero => decide (2 ≤ b)
  | .hadd e c .hzero => decide (2 ≤ b ∧ 1 ≤ c ∧ c < b) && isHereditaryBaseBool b e
  | .hadd e₁ c₁ (.hadd e₂ c₂ r) =>
    decide (2 ≤ b ∧ 1 ≤ c₁ ∧ c₁ < b ∧ evalHBase b e₂ < evalHBase b e₁) &&
      isHereditaryBaseBool b e₁ && isHereditaryBaseBool b (.hadd e₂ c₂ r)

/-- Canonical hereditary base-`b` normal-form predicate. -/
@[expose] def IsHereditaryBase (b : ℕ) (t : HBaseTree) : Prop :=
  isHereditaryBaseBool b t = true

private instance instDecidableIsHereditaryBase (b : ℕ) (t : HBaseTree) :
    Decidable (IsHereditaryBase b t) :=
  inferInstanceAs (Decidable (isHereditaryBaseBool b t = true))

/-- Computable expansion of `n : ℕ` into its unique canonical hereditary base-`b` tree (`2 ≤ b`). -/
@[expose] def toHereditaryBase (b n : ℕ) : HBaseTree :=
  if b < 2 then .hzero else go b n n
where
  /-- Fuel-bounded floor base-`b` logarithm helper for `toHereditaryBase`. -/
  logAux (b : ℕ) : ℕ → ℕ → ℕ
    | 0, _ => 0
    | k + 1, m => if m < b then 0 else 1 + logAux b k (m / b)
  /-- Fuel-bounded recursive hereditary base-`b` tree builder for `toHereditaryBase`. -/
  go (b : ℕ) : ℕ → ℕ → HBaseTree
    | 0, _ => .hzero
    | _ + 1, 0 => .hzero
    | k + 1, m + 1 =>
      let e := logAux b (m + 1) (m + 1)
      let p := b ^ e
      .hadd (go b k e) ((m + 1) / p) (go b k ((m + 1) % p))

private abbrev natBaseLogAux := toHereditaryBase.logAux

private abbrev natBaseLog (b n : ℕ) : ℕ :=
  toHereditaryBase.logAux b n n

private abbrev toHereditaryBaseAux := toHereditaryBase.go

private theorem natBaseLogAux_spec {b : ℕ} (hb : 2 ≤ b) :
    ∀ (k n : ℕ), 1 ≤ n → n ≤ k →
      b ^ natBaseLogAux b k n ≤ n ∧ n < b ^ (natBaseLogAux b k n + 1)
  | 0, n, hn, hnk => by omega
  | k + 1, n, hn, hnk => by
    dsimp only [natBaseLogAux, toHereditaryBase.logAux]
    split_ifs with hlt
    · simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one]
      exact ⟨hn, hlt⟩
    · have hbn : b ≤ n := by omega
      have hdiv_pos : 1 ≤ n / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hdiv_lt : n / b < n := Nat.div_lt_self (by omega) hb
      rcases natBaseLogAux_spec hb k (n / b) hdiv_pos (by omega) with ⟨hlo, hhi⟩
      set e' := natBaseLogAux b k (n / b)
      have hmod : b * (n / b) + n % b = n := Nat.div_add_mod n b
      have hrem : n % b < b := Nat.mod_lt n (by omega)
      refine ⟨?_, ?_⟩
      · calc
          b ^ (1 + e') = b * b ^ e' := by rw [Nat.add_comm 1 e', Nat.pow_succ, Nat.mul_comm]
          _ ≤ b * (n / b) := Nat.mul_le_mul_left b hlo
          _ ≤ n := by omega
      · have hle_pow : n / b + 1 ≤ b ^ (e' + 1) := hhi
        calc
          n = b * (n / b) + n % b := hmod.symm
          _ < b * (n / b) + b := by omega
          _ = b * (n / b + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ b * b ^ (e' + 1) := Nat.mul_le_mul_left b hle_pow
          _ = b ^ (1 + e' + 1) := by
            rw [Nat.add_comm 1 e', Nat.add_assoc, Nat.pow_succ b (e' + 1), Nat.mul_comm]

private theorem natBaseLog_spec {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    b ^ natBaseLog b n ≤ n ∧ n < b ^ (natBaseLog b n + 1) ∧ natBaseLog b n < n := by
  rcases natBaseLogAux_spec hb n n hn le_rfl with ⟨hlo, hhi⟩
  exact ⟨hlo, hhi, lt_of_lt_of_le (Nat.lt_pow_self (by omega)) hlo⟩

private theorem isHereditaryBase_hadd_iff (b : ℕ) (e : HBaseTree) (c : ℕ) (r : HBaseTree) :
    IsHereditaryBase b (.hadd e c r) ↔
      2 ≤ b ∧ 1 ≤ c ∧ c < b ∧ IsHereditaryBase b e ∧ IsHereditaryBase b r ∧
        ∀ e₂ c₂ r₂, r = .hadd e₂ c₂ r₂ → evalHBase b e₂ < evalHBase b e := by
  cases r with
  | hzero =>
    simp only [IsHereditaryBase, isHereditaryBaseBool, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨⟨hb, hc1, hcb⟩, he⟩ => ⟨hb, hc1, hcb, he, hb, fun _ _ _ h => by cases h⟩,
      fun ⟨hb, hc1, hcb, he, _, _⟩ => ⟨⟨hb, hc1, hcb⟩, he⟩⟩
  | hadd e₂ c₂ r₂ =>
    simp only [IsHereditaryBase, isHereditaryBaseBool, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨⟨⟨hb, hc1, hcb, hlt⟩, he⟩, hr⟩ =>
      ⟨hb, hc1, hcb, he, hr, fun _ _ _ h => by cases h; exact hlt⟩,
      fun ⟨hb, hc1, hcb, he, hr, hlt⟩ => ⟨⟨⟨hb, hc1, hcb, hlt e₂ c₂ r₂ rfl⟩, he⟩, hr⟩⟩

private theorem isHereditaryBase_const {b c : ℕ} (hb : 2 ≤ b) (hc1 : 1 ≤ c) (hcb : c < b) :
    IsHereditaryBase b (.hadd .hzero c .hzero) :=
  (isHereditaryBase_hadd_iff b .hzero c .hzero).mpr
    ⟨hb, hc1, hcb, decide_eq_true hb, decide_eq_true hb, fun _ _ _ h => by cases h⟩

private theorem evalHBase_hadd_bounds {b : ℕ} (hb : 2 ≤ b) :
    ∀ {e : HBaseTree} {c : ℕ} {r : HBaseTree},
      IsHereditaryBase b (.hadd e c r) →
      evalHBase b r < b ^ evalHBase b e ∧
        b ^ evalHBase b e ≤ evalHBase b (.hadd e c r) ∧
        evalHBase b (.hadd e c r) < b ^ (evalHBase b e + 1)
  | e, c, .hzero, ht => by
    rcases (isHereditaryBase_hadd_iff b e c .hzero).mp ht with ⟨_, hc1, hcb, _, _, _⟩
    have hpow_pos : 0 < b ^ evalHBase b e := Nat.pow_pos (by omega)
    simp only [evalHBase, Nat.add_zero]
    refine ⟨hpow_pos, ?_, ?_⟩
    · simpa only [Nat.one_mul] using Nat.mul_le_mul_right (b ^ evalHBase b e) hc1
    · rw [Nat.pow_succ]
      simpa only [Nat.mul_comm b] using (Nat.mul_lt_mul_right hpow_pos).mpr hcb
  | e, c, .hadd e₂ c₂ r₂, ht => by
    rcases (isHereditaryBase_hadd_iff b e c (.hadd e₂ c₂ r₂)).mp ht with
      ⟨_, hc1, hcb, _, hr, hlt_fn⟩
    have hlt_exp : evalHBase b e₂ < evalHBase b e := hlt_fn e₂ c₂ r₂ rfl
    rcases evalHBase_hadd_bounds hb hr with ⟨_, _, hr_hi⟩
    have hr_lt : evalHBase b (.hadd e₂ c₂ r₂) < b ^ evalHBase b e :=
      lt_of_lt_of_le hr_hi (Nat.pow_le_pow_right (by omega) hlt_exp)
    refine ⟨hr_lt, ?_, ?_⟩
    · dsimp only [evalHBase]
      have h1 : b ^ evalHBase b e ≤ c * b ^ evalHBase b e := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (b ^ evalHBase b e) hc1
      omega
    · dsimp only [evalHBase]
      have hc_le : c + 1 ≤ b := hcb
      calc
        c * b ^ evalHBase b e + evalHBase b (.hadd e₂ c₂ r₂)
            < c * b ^ evalHBase b e + b ^ evalHBase b e := by omega
        _ = (c + 1) * b ^ evalHBase b e := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ b * b ^ evalHBase b e := Nat.mul_le_mul_right _ hc_le
        _ = b ^ (evalHBase b e + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem toHereditaryBaseAux_spec {b : ℕ} (hb : 2 ≤ b) :
    ∀ (k n : ℕ), n ≤ k →
      IsHereditaryBase b (toHereditaryBaseAux b k n) ∧
        evalHBase b (toHereditaryBaseAux b k n) = n
  | 0, n, hnk => by
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨decide_eq_true hb, rfl⟩
  | k + 1, 0, _ => ⟨decide_eq_true hb, rfl⟩
  | k + 1, n + 1, hnk => by
    rcases natBaseLog_spec hb (Nat.succ_pos n) with ⟨hlo, hhi, he_lt⟩
    set e := natBaseLog b (n + 1)
    set p := b ^ e
    have hp_pos : 0 < p := Nat.pow_pos (by omega)
    have hrem_lt : (n + 1) % p < p := Nat.mod_lt (n + 1) hp_pos
    rcases toHereditaryBaseAux_spec hb k e (by omega) with ⟨he_valid, he_eval⟩
    rcases toHereditaryBaseAux_spec hb k ((n + 1) % p) (by omega) with ⟨hr_valid, hr_eval⟩
    have hq_lo : 1 ≤ (n + 1) / p :=
      (Nat.le_div_iff_mul_le hp_pos).mpr (by simpa only [Nat.one_mul] using hlo)
    have hq_hi : (n + 1) / p < b := by
      refine (Nat.div_lt_iff_lt_mul hp_pos).mpr ?_
      have hhi' : n + 1 < p * b := by simpa only [Nat.pow_succ] using hhi
      simpa only [Nat.mul_comm b p] using hhi'
    have hval : evalHBase b (toHereditaryBaseAux b (k + 1) (n + 1)) = n + 1 := by
      dsimp only [toHereditaryBaseAux, toHereditaryBase.go, evalHBase]
      rw [he_eval, hr_eval, Nat.mul_comm ((n + 1) / p) p]
      exact Nat.div_add_mod (n + 1) p
    refine ⟨?_, hval⟩
    dsimp only [toHereditaryBaseAux, toHereditaryBase.go]
    refine (isHereditaryBase_hadd_iff b _ ((n + 1) / p) _).mpr
      ⟨hb, hq_lo, hq_hi, he_valid, hr_valid, fun e₂ c₂ r₂ hrem_eq => ?_⟩
    rw [he_eval]
    have hr_valid' : IsHereditaryBase b (.hadd e₂ c₂ r₂) := hrem_eq ▸ hr_valid
    have hr_lo : b ^ evalHBase b e₂ ≤ (n + 1) % p := by
      rw [← hr_eval, show toHereditaryBaseAux b k ((n + 1) % p) = .hadd e₂ c₂ r₂ from hrem_eq]
      exact (evalHBase_hadd_bounds hb hr_valid').right.left
    have hpow_lt : b ^ evalHBase b e₂ < b ^ e := lt_of_le_of_lt hr_lo hrem_lt
    by_contra hge
    have hpow_ge : b ^ e ≤ b ^ evalHBase b e₂ := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private theorem hereditaryBase_unique {b : ℕ} (hb : 2 ≤ b) :
    ∀ (t₁ t₂ : HBaseTree),
      IsHereditaryBase b t₁ → IsHereditaryBase b t₂ →
      evalHBase b t₁ = evalHBase b t₂ → t₁ = t₂
  | .hzero, .hzero, _, _, _ => rfl
  | .hzero, .hadd e₂ c₂ r₂, _, ht₂, heq => by
    have hlo := (evalHBase_hadd_bounds hb ht₂).right.left
    have hpos : 1 ≤ b ^ evalHBase b e₂ := Nat.one_le_pow _ b (by omega)
    have hz : evalHBase b .hzero = 0 := rfl
    omega
  | .hadd e₁ c₁ r₁, .hzero, ht₁, _, heq => by
    have hlo := (evalHBase_hadd_bounds hb ht₁).right.left
    have hpos : 1 ≤ b ^ evalHBase b e₁ := Nat.one_le_pow _ b (by omega)
    have hz : evalHBase b .hzero = 0 := rfl
    omega
  | .hadd e₁ c₁ r₁, .hadd e₂ c₂ r₂, ht₁, ht₂, heq => by
    rcases (isHereditaryBase_hadd_iff b e₁ c₁ r₁).mp ht₁ with ⟨_, _, _, he₁, hr₁, _⟩
    rcases (isHereditaryBase_hadd_iff b e₂ c₂ r₂).mp ht₂ with ⟨_, _, _, he₂, hr₂, _⟩
    rcases evalHBase_hadd_bounds hb ht₁ with ⟨hr₁_lt, hb₁_lo, hb₁_hi⟩
    rcases evalHBase_hadd_bounds hb ht₂ with ⟨hr₂_lt, hb₂_lo, hb₂_hi⟩
    have hexp_eq : evalHBase b e₁ = evalHBase b e₂ := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : b ^ (evalHBase b e₁ + 1) ≤ b ^ evalHBase b e₂ :=
          Nat.pow_le_pow_right (by omega) hlt
        omega
      · have hpow : b ^ (evalHBase b e₂ + 1) ≤ b ^ evalHBase b e₁ :=
          Nat.pow_le_pow_right (by omega) hgt
        omega
    have he_eq : e₁ = e₂ := hereditaryBase_unique hb e₁ e₂ he₁ he₂ hexp_eq
    subst he_eq
    simp only [evalHBase] at heq
    set P := b ^ evalHBase b e₁
    have hP_pos : 0 < P := Nat.pow_pos (by omega)
    have hdiv : (P * c₁ + evalHBase b r₁) / P = (P * c₂ + evalHBase b r₂) / P := by
      rw [Nat.mul_comm P c₁, Nat.mul_comm P c₂, heq]
    rw [Nat.mul_add_div hP_pos, Nat.mul_add_div hP_pos,
      Nat.div_eq_of_lt hr₁_lt, Nat.div_eq_of_lt hr₂_lt] at hdiv
    have hc_eq : c₁ = c₂ := by omega
    subst hc_eq
    rw [hereditaryBase_unique hb r₁ r₂ hr₁ hr₂ (by omega)]

/-- Correctness of `toHereditaryBase b n` (`2 ≤ b`): valid hereditary base-`b` tree evaluating to
`n`. -/
theorem toHereditaryBase_spec {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    IsHereditaryBase b (toHereditaryBase b n) ∧ evalHBase b (toHereditaryBase b n) = n := by
  have hnot_lt : ¬ (b < 2) := by omega
  rcases toHereditaryBaseAux_spec hb n n le_rfl with ⟨hvalid, heval⟩
  exact ⟨by simpa only [toHereditaryBase, hnot_lt, ↓reduceIte] using hvalid,
    by simpa only [toHereditaryBase, hnot_lt, ↓reduceIte] using heval⟩

/-- Existence and uniqueness (`∃!`) of the canonical hereditary base-`b` representation
(`2 ≤ b`). -/
theorem existsUnique_hereditaryBase {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∃! t : HBaseTree, IsHereditaryBase b t ∧ evalHBase b t = n := by
  rcases toHereditaryBase_spec hb n with ⟨hvalid, heval⟩
  exact ⟨toHereditaryBase b n, ⟨hvalid, heval⟩, fun t ⟨ht_v, ht_e⟩ =>
    hereditaryBase_unique hb t (toHereditaryBase b n) ht_v hvalid (ht_e.trans heval.symm)⟩

/-- Computable hereditary base-change operator replacing base `b` by `c` throughout the
hereditary representation of `n`. -/
@[expose] def hereditaryBump (b c n : ℕ) : ℕ :=
  evalHBase c (toHereditaryBase b n)

/-- Computable ordinal tree translation mapping each hereditary base node `(e, c, r)` to
`ω ^ (hTreeToCNF e) · c + hTreeToCNF r`. -/
@[expose] def hTreeToCNF : HBaseTree → CNFOrd
  | .hzero => .zero
  | .hadd e c r => cnfAdd (cnfMul (omegaPow (hTreeToCNF e)) (cnfOfNat c)) (hTreeToCNF r)

/-- Computable ordinal valuation of `n : ℕ` in hereditary base `b` (`< ε_0`). -/
@[expose] def hereditaryToCNF (b n : ℕ) : CNFOrd :=
  hTreeToCNF (toHereditaryBase b n)

/-- Computable Goodstein sequence starting at `m` in base `2` (`k = 0`), bumping `k + 2 → k + 3`
and subtracting `1` while positive, and absorbing at `0`. -/
@[expose] def goodsteinSeq (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 =>
    match goodsteinSeq m k with
    | 0 => 0
    | v + 1 => hereditaryBump (k + 2) (k + 3) (v + 1) - 1

private theorem isCantorNormal_hTreeToCNF : ∀ t : HBaseTree, IsCantorNormal (hTreeToCNF t)
  | .hzero => rfl
  | .hadd e c r =>
    isCantorNormal_cnfAdd
      (isCantorNormal_cnfMul (a := omegaPow (hTreeToCNF e)) (isCantorNormal_hTreeToCNF e)
        (isCantorNormal_cnfOfNat c))
      (isCantorNormal_hTreeToCNF r)

private def prependPow : ℕ → CNFOrd → CNFOrd → CNFOrd
  | 0, _, acc => acc
  | k + 1, x, acc => .oadd x (prependPow k x acc)

private theorem cnfHeadGe_prependPow {x acc : CNFOrd} (hacc : cnfHeadGe x acc) :
    ∀ k : ℕ, cnfHeadGe x (prependPow k x acc)
  | 0 => hacc
  | _ + 1 => cnfLt_irrefl x

private theorem cnfAdd_mul_cnfOfNat_eq_prependPow {x acc : CNFOrd} (hacc : cnfHeadGe x acc) :
    ∀ c : ℕ, cnfAdd (cnfMul (omegaPow x) (cnfOfNat c)) acc = prependPow c x acc
  | 0 => rfl
  | k + 1 => by
    calc
      cnfAdd (cnfMul (omegaPow x) (cnfOfNat (k + 1))) acc
          = cnfAdd (cnfAdd (omegaPow x) (cnfMul (omegaPow x) (cnfOfNat k))) acc := by
            simp only [cnfOfNat, omegaPow, cnfMul, ↓reduceIte]
      _ = cnfAdd (.oadd x .zero) (cnfAdd (cnfMul (omegaPow x) (cnfOfNat k)) acc) :=
            cnfAdd_assoc _ _ _
      _ = cnfAdd (.oadd x .zero) (prependPow k x acc) := by
            rw [cnfAdd_mul_cnfOfNat_eq_prependPow hacc k]
      _ = .oadd x (prependPow k x acc) := by
            rw [cnfAdd_oadd_of_headGe (cnfHeadGe_prependPow hacc k)]
            rfl

private theorem cnfLt_prependPow_same_exp (x R₁ R₂ : CNFOrd)
    (hR₁ : ∀ d s, R₁ = .oadd d s → cnfLt d x = true)
    (hR₂ : ∀ d s, R₂ = .oadd d s → cnfLt d x = true) :
    ∀ c₁ c₂ : ℕ,
      cnfLt (prependPow c₁ x R₁) (prependPow c₂ x R₂) =
        if c₁ < c₂ then true else if c₂ < c₁ then false else cnfLt R₁ R₂
  | 0, 0 => by simp only [prependPow, Nat.lt_irrefl, ↓reduceIte]
  | 0, k₂ + 1 => by
    simp only [prependPow, Nat.zero_lt_succ, ↓reduceIte]
    cases hR₁_eq : R₁ with
    | zero => rfl
    | oadd d s =>
      have hlt : cnfLt d x = true := hR₁ d s hR₁_eq
      have hne : d ≠ x := fun h => by rw [h, cnfLt_irrefl] at hlt; cases hlt
      simp only [cnfLt, hne, ↓reduceIte, hlt]
  | k₁ + 1, 0 => by
    have hnot : ¬ (k₁ + 1 < 0) := by omega
    simp only [prependPow, hnot, Nat.zero_lt_succ, ↓reduceIte]
    cases hR₂_eq : R₂ with
    | zero => rfl
    | oadd d s =>
      have hlt : cnfLt d x = true := hR₂ d s hR₂_eq
      have hne : x ≠ d := fun h => by rw [h, cnfLt_irrefl] at hlt; cases hlt
      simp only [cnfLt, hne, ↓reduceIte, cnfLt_asymm hlt]
  | k₁ + 1, k₂ + 1 => by
    simp only [prependPow, cnfLt, ↓reduceIte, Nat.succ_lt_succ_iff]
    exact cnfLt_prependPow_same_exp x R₁ R₂ hR₁ hR₂ k₁ k₂

private def hTreeSize : HBaseTree → ℕ
  | .hzero => 0
  | .hadd e _ r => 1 + hTreeSize e + hTreeSize r

private theorem hTreeToCNF_head_of_pos :
    ∀ {e : HBaseTree} {c : ℕ} {r : HBaseTree}, 1 ≤ c →
      ∃ R : CNFOrd, hTreeToCNF (.hadd e c r) = .oadd (hTreeToCNF e) R ∨
        ∃ d : CNFOrd, cnfLt (hTreeToCNF e) d = true ∧ hTreeToCNF (.hadd e c r) = .oadd d R
  | e, k + 1, r, _ => by
    have hmul : cnfMul (omegaPow (hTreeToCNF e)) (cnfOfNat (k + 1)) =
        .oadd (hTreeToCNF e) (prependPow k (hTreeToCNF e) .zero) := by
      simpa only [cnfAdd_zero_right, prependPow] using
        cnfAdd_mul_cnfOfNat_eq_prependPow (x := hTreeToCNF e) (acc := .zero) trivial (k + 1)
    dsimp only [hTreeToCNF]
    rw [hmul]
    cases hr : hTreeToCNF r with
    | zero =>
      exact ⟨prependPow k (hTreeToCNF e) .zero, Or.inl (cnfAdd_zero_right _)⟩
    | oadd d s =>
      dsimp only [cnfAdd]
      split_ifs with hlt
      · exact ⟨s, Or.inr ⟨d, hlt, rfl⟩⟩
      · exact ⟨cnfAdd (prependPow k (hTreeToCNF e) .zero) (.oadd d s), Or.inl rfl⟩

private theorem cnfLt_hTreeToCNF_iff_eval_lt {b : ℕ} (hb : 2 ≤ b) :
    ∀ (t₁ t₂ : HBaseTree),
      IsHereditaryBase b t₁ → IsHereditaryBase b t₂ →
      (cnfLt (hTreeToCNF t₁) (hTreeToCNF t₂) = true ↔ evalHBase b t₁ < evalHBase b t₂)
  | .hzero, .hzero, _, _ => by simp only [hTreeToCNF, cnfLt, evalHBase, Nat.lt_irrefl]; decide
  | .hzero, .hadd e₂ c₂ r₂, _, ht₂ => by
    rcases (isHereditaryBase_hadd_iff b e₂ c₂ r₂).mp ht₂ with ⟨_, hc₂, _, _, _, _⟩
    have hpos : 0 < evalHBase b (.hadd e₂ c₂ r₂) :=
      lt_of_lt_of_le (Nat.pow_pos (by omega)) (evalHBase_hadd_bounds hb ht₂).right.left
    rcases hTreeToCNF_head_of_pos (e := e₂) (r := r₂) hc₂ with ⟨R, hR | ⟨d, _, hR⟩⟩ <;>
      · change cnfLt .zero (hTreeToCNF (.hadd e₂ c₂ r₂)) = true ↔
          0 < evalHBase b (.hadd e₂ c₂ r₂)
        rw [hR]
        exact ⟨fun _ => hpos, fun _ => rfl⟩
  | .hadd e₁ c₁ r₁, .hzero, ht₁, _ => by
    have hpos : 0 < evalHBase b (.hadd e₁ c₁ r₁) :=
      lt_of_lt_of_le (Nat.pow_pos (by omega)) (evalHBase_hadd_bounds hb ht₁).right.left
    have hz : evalHBase b .hzero = 0 := rfl
    refine ⟨fun h => ?_, fun h => by omega⟩
    dsimp only [hTreeToCNF] at h
    rw [cnfLt_zero_right] at h
    cases h
  | .hadd e₁ c₁ r₁, .hadd e₂ c₂ r₂, ht₁, ht₂ => by
    rcases (isHereditaryBase_hadd_iff b e₁ c₁ r₁).mp ht₁ with ⟨_, hc₁, _, he₁, hr₁, hlt_r₁⟩
    rcases (isHereditaryBase_hadd_iff b e₂ c₂ r₂).mp ht₂ with ⟨_, hc₂, _, he₂, hr₂, hlt_r₂⟩
    have htail_lt : ∀ {e r : HBaseTree},
        IsHereditaryBase b e → IsHereditaryBase b r →
        (∀ d k s, r = .hadd d k s → evalHBase b d < evalHBase b e) →
        hTreeSize e + hTreeSize r <
          hTreeSize (.hadd e₁ c₁ r₁) + hTreeSize (.hadd e₂ c₂ r₂) →
        (cnfHeadGe (hTreeToCNF e) (hTreeToCNF r) ∧
          ∀ d0 s0, hTreeToCNF r = .oadd d0 s0 → cnfLt d0 (hTreeToCNF e) = true) := by
      intro e r he_v hr_v hr_exp hsize_lt
      cases r with
      | hzero => exact ⟨trivial, fun _ _ h => by cases h⟩
      | hadd er cr rr =>
        have hhead_er : ∀ (t : HBaseTree), IsHereditaryBase b t →
            hTreeSize t ≤ hTreeSize (.hadd er cr rr) →
            (∀ d k s, t = .hadd d k s → evalHBase b d < evalHBase b e) →
            ∀ d0 s0, hTreeToCNF t = .oadd d0 s0 → cnfLt d0 (hTreeToCNF e) = true := by
          intro t ht_v htsz ht_exp
          induction t with
          | hzero => intro _ _ h; cases h
          | hadd et ct rt _ iht_r =>
            rcases (isHereditaryBase_hadd_iff b et ct rt).mp ht_v with
              ⟨_, hct, _, het, hrt, hrt_exp⟩
            have het_lt : evalHBase b et < evalHBase b e := ht_exp et ct rt rfl
            have het_cnf : cnfLt (hTreeToCNF et) (hTreeToCNF e) = true := by
              have hsz_et : hTreeSize et + hTreeSize e <
                  hTreeSize (.hadd e₁ c₁ r₁) + hTreeSize (.hadd e₂ c₂ r₂) := by
                simp only [hTreeSize] at htsz hsize_lt ⊢
                omega
              exact (cnfLt_hTreeToCNF_iff_eval_lt hb et e het he_v).mpr het_lt
            have hrt_all : ∀ d0 s0, hTreeToCNF rt = .oadd d0 s0 →
                cnfLt d0 (hTreeToCNF e) = true :=
              iht_r hrt (by simp only [hTreeSize] at htsz ⊢; omega) fun d k s hd =>
                lt_trans (hrt_exp d k s hd) het_lt
            intro d0 s0 hteq
            rcases hTreeToCNF_head_of_pos (e := et) (r := rt) hct with
              ⟨R, hR | ⟨d1, hd1_lt, hR⟩⟩
            · rw [hR] at hteq
              injection hteq with hd0_eq _
              exact hd0_eq ▸ het_cnf
            · have hmul : cnfMul (omegaPow (hTreeToCNF et)) (cnfOfNat ct) =
                  prependPow ct (hTreeToCNF et) .zero := by
                simpa only [cnfAdd_zero_right] using
                  cnfAdd_mul_cnfOfNat_eq_prependPow (acc := .zero) trivial ct
              have hrt_d1 : ∃ s1, hTreeToCNF rt = .oadd d1 s1 := by
                cases hrt_eq : hTreeToCNF rt with
                | zero =>
                  cases ct with
                  | zero => omega
                  | succ k =>
                    simp only [hTreeToCNF, hrt_eq, cnfAdd_zero_right, hmul, prependPow] at hR
                    injection hR with hd1_eq _
                    rw [← hd1_eq, cnfLt_irrefl] at hd1_lt
                    cases hd1_lt
                | oadd d' s' =>
                  cases ct with
                  | zero => omega
                  | succ k =>
                    simp only [hTreeToCNF, hrt_eq, hmul, prependPow, cnfAdd] at hR
                    by_cases hlt' : cnfLt (hTreeToCNF et) d' = true
                    · simp only [hlt', ↓reduceIte] at hR
                      injection hR with hd'_eq _
                      exact ⟨s', congrArg (fun z => CNFOrd.oadd z s') hd'_eq⟩
                    · have hfls' : cnfLt (hTreeToCNF et) d' = false := Bool.eq_false_iff.mpr hlt'
                      simp only [hfls', Bool.false_eq_true, ↓reduceIte] at hR
                      injection hR with hd1_eq _
                      rw [← hd1_eq, cnfLt_irrefl] at hd1_lt
                      cases hd1_lt
              rcases hrt_d1 with ⟨s1, hs1⟩
              rw [hR] at hteq
              injection hteq with hd1_eq _
              exact hd1_eq ▸ hrt_all d1 s1 hs1
        have hall := hhead_er (.hadd er cr rr) hr_v le_rfl hr_exp
        refine ⟨?_, hall⟩
        cases hreq : hTreeToCNF (.hadd er cr rr) with
        | zero => trivial
        | oadd d0 s0 => exact cnfLt_asymm (hall d0 s0 hreq)
    rcases htail_lt he₁ hr₁ hlt_r₁ (by simp only [hTreeSize]; omega) with ⟨hhead₁, hall₁⟩
    rcases htail_lt he₂ hr₂ hlt_r₂ (by simp only [hTreeSize]; omega) with ⟨hhead₂, hall₂⟩
    have hrep₁ : hTreeToCNF (.hadd e₁ c₁ r₁) =
        prependPow c₁ (hTreeToCNF e₁) (hTreeToCNF r₁) :=
      cnfAdd_mul_cnfOfNat_eq_prependPow hhead₁ c₁
    have hrep₂ : hTreeToCNF (.hadd e₂ c₂ r₂) =
        prependPow c₂ (hTreeToCNF e₂) (hTreeToCNF r₂) :=
      cnfAdd_mul_cnfOfNat_eq_prependPow hhead₂ c₂
    have hexp_iff12 : cnfLt (hTreeToCNF e₁) (hTreeToCNF e₂) = true ↔
        evalHBase b e₁ < evalHBase b e₂ :=
      cnfLt_hTreeToCNF_iff_eval_lt hb e₁ e₂ he₁ he₂
    have hexp_iff21 : cnfLt (hTreeToCNF e₂) (hTreeToCNF e₁) = true ↔
        evalHBase b e₂ < evalHBase b e₁ :=
      cnfLt_hTreeToCNF_iff_eval_lt hb e₂ e₁ he₂ he₁
    rcases evalHBase_hadd_bounds hb ht₁ with ⟨hr₁_lt, hb₁_lo, hb₁_hi⟩
    rcases evalHBase_hadd_bounds hb ht₂ with ⟨hr₂_lt, hb₂_lo, hb₂_hi⟩
    rw [hrep₁, hrep₂]
    rcases Nat.lt_trichotomy (evalHBase b e₁) (evalHBase b e₂) with he_lt | he_eq | he_gt
    · have hce_lt : cnfLt (hTreeToCNF e₁) (hTreeToCNF e₂) = true := hexp_iff12.mpr he_lt
      have hne_ce : hTreeToCNF e₁ ≠ hTreeToCNF e₂ :=
        fun h => by rw [h, cnfLt_irrefl] at hce_lt; cases hce_lt
      cases c₁ with
      | zero => omega
      | succ k₁ =>
        cases c₂ with
        | zero => omega
        | succ k₂ =>
          simp only [prependPow, cnfLt, hne_ce, ↓reduceIte, hce_lt, true_iff]
          nat_log
    · have he_same : e₁ = e₂ := hereditaryBase_unique hb e₁ e₂ he₁ he₂ he_eq
      subst he_same
      rw [cnfLt_prependPow_same_exp (hTreeToCNF e₁) (hTreeToCNF r₁) (hTreeToCNF r₂) hall₁ hall₂]
      rcases Nat.lt_trichotomy c₁ c₂ with hc_lt | rfl | hc_gt
      · simp only [hc_lt, ↓reduceIte, true_iff, evalHBase]
        have hle : (c₁ + 1) * b ^ evalHBase b e₁ ≤ c₂ * b ^ evalHBase b e₁ :=
          Nat.mul_le_mul_right _ hc_lt
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
      · simp only [Nat.lt_irrefl, ↓reduceIte, evalHBase]
        rw [cnfLt_hTreeToCNF_iff_eval_lt hb r₁ r₂ hr₁ hr₂]
        omega
      · have hnot : ¬ (c₁ < c₂) := by omega
        simp only [hnot, hc_gt, ↓reduceIte, Bool.false_eq_true, false_iff, evalHBase]
        have hle : (c₂ + 1) * b ^ evalHBase b e₁ ≤ c₁ * b ^ evalHBase b e₁ :=
          Nat.mul_le_mul_right _ hc_gt
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
    · have hce_gt : cnfLt (hTreeToCNF e₂) (hTreeToCNF e₁) = true := hexp_iff21.mpr he_gt
      have hne_ce : hTreeToCNF e₁ ≠ hTreeToCNF e₂ :=
        fun h => by rw [h, cnfLt_irrefl] at hce_gt; cases hce_gt
      cases c₁ with
      | zero => omega
      | succ k₁ =>
        cases c₂ with
        | zero => omega
        | succ k₂ =>
          simp only [prependPow, cnfLt, hne_ce, ↓reduceIte, cnfLt_asymm hce_gt,
            Bool.false_eq_true, false_iff]
          exact not_lt.mpr (by nat_log)
termination_by t₁ t₂ => hTreeSize t₁ + hTreeSize t₂
decreasing_by
  all_goals
    simp only [hTreeSize] at *
    omega

private theorem evalHBase_mono_base {b c : ℕ} (hb : 2 ≤ b) (hbc : b ≤ c) :
    ∀ t : HBaseTree, evalHBase b t ≤ evalHBase c t
  | .hzero => le_rfl
  | .hadd e k r => by
    simp only [evalHBase]
    have hexp : evalHBase b e ≤ evalHBase c e := evalHBase_mono_base hb hbc e
    have hpow : b ^ evalHBase b e ≤ c ^ evalHBase c e :=
      (Nat.pow_le_pow_left hbc _).trans (Nat.pow_le_pow_right (by omega) hexp)
    exact Nat.add_le_add (Nat.mul_le_mul_left k hpow) (evalHBase_mono_base hb hbc r)

private theorem isHereditaryBase_mono_base {b c : ℕ} (hb : 2 ≤ b) (hbc : b ≤ c) :
    ∀ t : HBaseTree, IsHereditaryBase b t → IsHereditaryBase c t
  | .hzero, _ => decide_eq_true (hb.trans hbc)
  | .hadd e k r, ht => by
    rcases (isHereditaryBase_hadd_iff b e k r).mp ht with ⟨_, hk1, hkb, he, hr, hlt_r⟩
    have he_c : IsHereditaryBase c e := isHereditaryBase_mono_base hb hbc e he
    have hr_c : IsHereditaryBase c r := isHereditaryBase_mono_base hb hbc r hr
    refine (isHereditaryBase_hadd_iff c e k r).mpr
      ⟨hb.trans hbc, hk1, lt_of_lt_of_le hkb hbc, he_c, hr_c, fun e₂ c₂ r₂ hr_eq => ?_⟩
    have he₂_b : IsHereditaryBase b e₂ :=
      ((isHereditaryBase_hadd_iff b e₂ c₂ r₂).mp (hr_eq ▸ hr)).right.right.right.left
    have he₂_c : IsHereditaryBase c e₂ :=
      ((isHereditaryBase_hadd_iff c e₂ c₂ r₂).mp (hr_eq ▸ hr_c)).right.right.right.left
    have hcnf : cnfLt (hTreeToCNF e₂) (hTreeToCNF e) = true :=
      (cnfLt_hTreeToCNF_iff_eval_lt hb e₂ e he₂_b he).mpr (hlt_r e₂ c₂ r₂ hr_eq)
    exact (cnfLt_hTreeToCNF_iff_eval_lt (hb.trans hbc) e₂ e he₂_c he_c).mp hcnf

private theorem toHereditaryBase_eq_of_valid {b n : ℕ} (hb : 2 ≤ b) (t : HBaseTree)
    (ht : IsHereditaryBase b t) (heval : evalHBase b t = n) :
    toHereditaryBase b n = t := by
  rcases toHereditaryBase_spec hb n with ⟨hv, he⟩
  exact hereditaryBase_unique hb _ t hv ht (he.trans heval.symm)

/-- Every hereditary base-`b` ordinal valuation is in Cantor normal form. -/
theorem isCantorNormal_hereditaryToCNF (b n : ℕ) : IsCantorNormal (hereditaryToCNF b n) :=
  isCantorNormal_hTreeToCNF (toHereditaryBase b n)

/-- Strict monotonicity of the hereditary base-`b` ordinal valuation (`2 ≤ b`). -/
theorem hereditaryToCNF_strictMono {b : ℕ} (hb : 2 ≤ b) {m n : ℕ} (hmn : m < n) :
    cnfLt (hereditaryToCNF b m) (hereditaryToCNF b n) = true := by
  rcases toHereditaryBase_spec hb m with ⟨hvm, hem⟩
  rcases toHereditaryBase_spec hb n with ⟨hvn, hen⟩
  exact (cnfLt_hTreeToCNF_iff_eval_lt hb _ _ hvm hvn).mpr (hem.symm ▸ hen.symm ▸ hmn)

/-- Base bumping `b → c` (`2 ≤ b ≤ c`) does not decrease `n`. -/
theorem hereditaryBump_ge {b c : ℕ} (hb : 2 ≤ b) (hbc : b ≤ c) (n : ℕ) :
    n ≤ hereditaryBump b c n := by
  rcases toHereditaryBase_spec hb n with ⟨_, he_b⟩
  conv_lhs => rw [← he_b]
  exact evalHBase_mono_base hb hbc (toHereditaryBase b n)

/-- Base bumping `b → c` (`2 ≤ b ≤ c`) leaves the Cantor-normal-form ordinal valuation invariant. -/
theorem hereditaryToCNF_hereditaryBump {b c : ℕ} (hb : 2 ≤ b) (hbc : b ≤ c) (n : ℕ) :
    hereditaryToCNF c (hereditaryBump b c n) = hereditaryToCNF b n := by
  rcases toHereditaryBase_spec hb n with ⟨hv_b, _⟩
  have hv_c : IsHereditaryBase c (toHereditaryBase b n) :=
    isHereditaryBase_mono_base hb hbc _ hv_b
  have htc : toHereditaryBase c (hereditaryBump b c n) = toHereditaryBase b n :=
    toHereditaryBase_eq_of_valid (hb.trans hbc) _ hv_c rfl
  exact congrArg hTreeToCNF htc

/-- Strict `CNFOrdLt` descent under one Goodstein base-bump-minus-one step (`2 ≤ b`, `1 ≤ n`). -/
theorem hereditaryToCNF_goodstein_step_lt {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    CNFOrdLt (hereditaryToCNF (b + 1) (hereditaryBump b (b + 1) n - 1))
      (hereditaryToCNF b n) := by
  have hle_bump : n ≤ hereditaryBump b (b + 1) n := hereditaryBump_ge hb (by omega) n
  have hcnf_eq : hereditaryToCNF (b + 1) (hereditaryBump b (b + 1) n) = hereditaryToCNF b n :=
    hereditaryToCNF_hereditaryBump hb (by omega) n
  have hlt_nat : hereditaryBump b (b + 1) n - 1 < hereditaryBump b (b + 1) n := by omega
  have hlt_cnf :
      cnfLt (hereditaryToCNF (b + 1) (hereditaryBump b (b + 1) n - 1))
        (hereditaryToCNF (b + 1) (hereditaryBump b (b + 1) n)) = true :=
    hereditaryToCNF_strictMono (by omega) hlt_nat
  rw [hcnf_eq] at hlt_cnf
  exact ⟨isCantorNormal_hereditaryToCNF (b + 1) _, isCantorNormal_hereditaryToCNF b n, hlt_cnf⟩

private theorem goodstein_reaches_zero_aux (m : ℕ) :
    ∀ (o : CNFOrd), Acc CNFOrdLt o →
      ∀ k : ℕ, hereditaryToCNF (k + 2) (goodsteinSeq m k) = o →
        ∃ j : ℕ, k ≤ j ∧ goodsteinSeq m j = 0 := by
  intro o hacc
  induction hacc with
  | intro o _ ih =>
    intro k hko
    cases hgk : goodsteinSeq m k with
    | zero => exact ⟨k, le_rfl, hgk⟩
    | succ v =>
      have hnext : goodsteinSeq m (k + 1) = hereditaryBump (k + 2) (k + 3) (v + 1) - 1 := by
        simp only [goodsteinSeq, hgk]
      have hdesc : CNFOrdLt
          (hereditaryToCNF (k + 3) (goodsteinSeq m (k + 1))) o := by
        rw [hnext, ← hko, hgk]
        exact hereditaryToCNF_goodstein_step_lt (b := k + 2) (by omega) (Nat.succ_pos v)
      rcases ih _ hdesc (k + 1) rfl with ⟨j, hkj, hj0⟩
      exact ⟨j, by omega, hj0⟩

private theorem goodsteinSeq_zero_of_le {m K : ℕ} (hK : goodsteinSeq m K = 0) :
    ∀ {j : ℕ}, K ≤ j → goodsteinSeq m j = 0 := by
  intro j hKj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKj
  clear hKj
  induction d with
  | zero => simpa only [Nat.add_zero] using hK
  | succ d ih =>
    rw [Nat.add_succ]
    dsimp only [goodsteinSeq]
    rw [ih]

private theorem exists_least_goodstein_zero (m : ℕ) :
    ∀ n : ℕ, goodsteinSeq m n = 0 →
      ∃ K : ℕ, goodsteinSeq m K = 0 ∧ ∀ j : ℕ, j < K → 1 ≤ goodsteinSeq m j := by
  intro n
  refine Nat.strongRecOn n fun n ih hn0 => ?_
  by_cases hex : ∃ j : ℕ, j < n ∧ goodsteinSeq m j = 0
  · rcases hex with ⟨j, hjn, hj0⟩
    exact ih j hjn hj0
  · refine ⟨n, hn0, fun j hjn => ?_⟩
    have hne : goodsteinSeq m j ≠ 0 := fun hj0 => hex ⟨j, hjn, hj0⟩
    omega

/-- R. L. Goodstein's unconditional termination theorem with unique stopping time (1944, `∃!`). -/
theorem goodstein_terminates (m : ℕ) :
    ∃! K : ℕ, goodsteinSeq m K = 0 ∧ (∀ j : ℕ, j < K → 1 ≤ goodsteinSeq m j) ∧
      ∀ j : ℕ, K ≤ j → goodsteinSeq m j = 0 := by
  have hex : ∃ k : ℕ, goodsteinSeq m k = 0 := by
    rcases goodstein_reaches_zero_aux m (hereditaryToCNF 2 (goodsteinSeq m 0))
      (wellFounded_cnfOrdLt.apply _) 0 rfl with ⟨j, _, hj0⟩
    exact ⟨j, hj0⟩
  rcases hex with ⟨n, hn0⟩
  rcases exists_least_goodstein_zero m n hn0 with ⟨K, hK0, hKmin⟩
  refine ⟨K, ⟨hK0, hKmin, fun _ hj => goodsteinSeq_zero_of_le hK0 hj⟩, ?_⟩
  rintro K' ⟨hK'0, hK'min, _⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpos := hKmin K' hlt
    omega
  · have hpos := hK'min K hgt
    omega

private theorem hereditaryBump_of_valid {b : ℕ} (hb : 2 ≤ b) (c n : ℕ) (t : HBaseTree)
    (ht : IsHereditaryBase b t) (heval : evalHBase b t = n) :
    hereditaryBump b c n = evalHBase c t := by
  rw [hereditaryBump, toHereditaryBase_eq_of_valid hb t ht heval]

private theorem goodsteinSeq_succ_of_pos {m k n : ℕ} (h : goodsteinSeq m k = n) (hn : 1 ≤ n) :
    goodsteinSeq m (k + 1) = hereditaryBump (k + 2) (k + 3) n - 1 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 v] at h ⊢
  simp only [goodsteinSeq, h]

private theorem goodstein_four_phase1 :
    goodsteinSeq 4 1 = 26 ∧ goodsteinSeq 4 2 = 41 ∧ goodsteinSeq 4 3 = 60 := by
  have h1 : goodsteinSeq 4 1 = 26 := by decide
  have h2 : goodsteinSeq 4 2 = 41 := by
    rw [goodsteinSeq_succ_of_pos h1 (by decide)]
    decide
  have h3 : goodsteinSeq 4 3 = 60 := by
    rw [goodsteinSeq_succ_of_pos h2 (by decide)]
    decide
  exact ⟨h1, h2, h3⟩

private theorem isHereditaryBase_hadd_const {b e₁ c₁ c₀ : ℕ} (hb : 2 ≤ b)
    (he₁ : 1 ≤ e₁) (he₁b : e₁ < b) (hc₁ : 1 ≤ c₁) (hc₁b : c₁ < b)
    (hc₀ : 1 ≤ c₀) (hc₀b : c₀ < b) :
    IsHereditaryBase b (.hadd (.hadd .hzero e₁ .hzero) c₁ (.hadd .hzero c₀ .hzero)) :=
  (isHereditaryBase_hadd_iff b _ c₁ _).mpr
    ⟨hb, hc₁, hc₁b, isHereditaryBase_const hb he₁ he₁b, isHereditaryBase_const hb hc₀ hc₀b,
      fun _ _ _ h => by cases h; simp only [evalHBase, Nat.pow_zero]; omega⟩

private theorem goodstein_four_phase2 :
    ∀ j : ℕ, j ≤ 5 →
      goodsteinSeq 4 (4 + j) = 2 * (6 + j) ^ 2 + (6 + j) + (5 - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h3 := goodstein_four_phase1.right.right
    have h4 : goodsteinSeq 4 4 = 83 := by
      rw [goodsteinSeq_succ_of_pos h3 (by decide)]
      decide
    change goodsteinSeq 4 4 = 83
    exact h4
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    set b := 6 + i
    set r := 5 - i
    have hb : 6 ≤ b := by omega
    have hr1 : 1 ≤ r := by omega
    have hrb : r < b := by omega
    let t : HBaseTree :=
      .hadd (.hadd .hzero 2 .hzero) 2 (.hadd (.hadd .hzero 1 .hzero) 1 (.hadd .hzero r .hzero))
    have ht_valid : IsHereditaryBase b t := by
      refine (isHereditaryBase_hadd_iff b _ 2 _).mpr
        ⟨by omega, by omega, by omega,
          isHereditaryBase_const (by omega) (by omega) (by omega),
          isHereditaryBase_hadd_const (by omega) (by omega) (by omega) (by omega) (by omega)
            hr1 hrb,
          fun _ _ _ h => by cases h; simp only [evalHBase, Nat.pow_zero]; omega⟩
    have ht_eval_b : evalHBase b t = 2 * b ^ 2 + b + r := by
      simp only [t, evalHBase, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.add_zero, Nat.pow_one]
      omega
    have ht_eval_b1 : evalHBase (b + 1) t = 2 * (b + 1) ^ 2 + (b + 1) + r := by
      simp only [t, evalHBase, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.add_zero, Nat.pow_one]
      omega
    have hbump : hereditaryBump b (b + 1) (2 * b ^ 2 + b + r) =
        2 * (b + 1) ^ 2 + (b + 1) + r := by
      rw [hereditaryBump_of_valid (by omega) (b + 1) _ t ht_valid ht_eval_b, ht_eval_b1]
    have hstep : 4 + (i + 1) = (4 + i) + 1 := by omega
    have hb_eq : (4 + i) + 2 = b := by omega
    have hb1_eq : (4 + i) + 3 = b + 1 := by omega
    rw [hstep, goodsteinSeq_succ_of_pos hprev (by omega), hb_eq, hb1_eq, hbump]
    have h6 : 6 + (i + 1) = b + 1 := by omega
    have h5 : 5 - (i + 1) = r - 1 := by omega
    rw [h6, h5]
    omega

private theorem goodstein_four_phase3 :
    ∀ j : ℕ, j ≤ 11 →
      goodsteinSeq 4 (10 + j) = 2 * (12 + j) ^ 2 + (11 - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h9_raw := goodstein_four_phase2 5 le_rfl
    have h9 : goodsteinSeq 4 9 = 253 := by omega
    let t9 : HBaseTree :=
      .hadd (.hadd .hzero 2 .hzero) 2 (.hadd (.hadd .hzero 1 .hzero) 1 .hzero)
    have ht9 : IsHereditaryBase 11 t9 := by decide
    have h10 : goodsteinSeq 4 10 = 299 := by
      rw [goodsteinSeq_succ_of_pos h9 (by decide),
        hereditaryBump_of_valid (by decide) 12 253 t9 ht9 (by decide)]
      decide
    change goodsteinSeq 4 10 = 299
    exact h10
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    set b := 12 + i
    set r := 11 - i
    have hr1 : 1 ≤ r := by omega
    have hrb : r < b := by omega
    let t : HBaseTree := .hadd (.hadd .hzero 2 .hzero) 2 (.hadd .hzero r .hzero)
    have ht_valid : IsHereditaryBase b t :=
      isHereditaryBase_hadd_const (by omega) (by omega) (by omega) (by omega) (by omega) hr1 hrb
    have ht_eval_b : evalHBase b t = 2 * b ^ 2 + r := by
      simp only [t, evalHBase, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    have ht_eval_b1 : evalHBase (b + 1) t = 2 * (b + 1) ^ 2 + r := by
      simp only [t, evalHBase, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    have hbump : hereditaryBump b (b + 1) (2 * b ^ 2 + r) = 2 * (b + 1) ^ 2 + r := by
      rw [hereditaryBump_of_valid (by omega) (b + 1) _ t ht_valid ht_eval_b, ht_eval_b1]
    have hstep : 10 + (i + 1) = (10 + i) + 1 := by omega
    have hb_eq : (10 + i) + 2 = b := by omega
    have hb1_eq : (10 + i) + 3 = b + 1 := by omega
    rw [hstep, goodsteinSeq_succ_of_pos hprev (by omega), hb_eq, hb1_eq, hbump]
    have h12 : 12 + (i + 1) = b + 1 := by omega
    have h11 : 11 - (i + 1) = r - 1 := by omega
    rw [h12, h11]
    omega

/-- Quadratic growth lower bound `2 * (k + 2) ^ 2 ≤ goodsteinSeq 4 k` for `1 ≤ k ≤ 21`. -/
theorem goodsteinSeq_four_quad_lower (k : ℕ) (hk1 : 1 ≤ k) (hk21 : k ≤ 21) :
    2 * (k + 2) ^ 2 ≤ goodsteinSeq 4 k := by
  rcases goodstein_four_phase1 with ⟨hg4_1, hg4_2, hg4_3⟩
  by_cases hk3 : k ≤ 3
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · rw [hg4_1]; decide
    · rw [hg4_2]; decide
    · rw [hg4_3]; decide
  · by_cases hk9 : k ≤ 9
    · have hk_eq : k = 4 + (k - 4) := by omega
      have hj_le : k - 4 ≤ 5 := by omega
      have h6_eq : 6 + (k - 4) = k + 2 := by omega
      have hval := goodstein_four_phase2 (k - 4) hj_le
      rw [← hk_eq, h6_eq] at hval
      rw [hval]
      omega
    · have hk_eq : k = 10 + (k - 10) := by omega
      have hj_le : k - 10 ≤ 11 := by omega
      have h12_eq : 12 + (k - 10) = k + 2 := by omega
      have hval := goodstein_four_phase3 (k - 10) hj_le
      rw [← hk_eq, h12_eq] at hval
      rw [hval]
      omega

/-- Exact values `goodsteinSeq 4 21 = 1058` and `goodsteinSeq 4 22 = 1151`. -/
theorem goodsteinSeq_four_21_22 :
    goodsteinSeq 4 21 = 1058 ∧ goodsteinSeq 4 22 = 1151 := by
  have hg4_21 : goodsteinSeq 4 21 = 1058 := by
    have hraw := goodstein_four_phase3 11 le_rfl
    omega
  have hg4_22 : goodsteinSeq 4 22 = 1151 := by
    let t21 : HBaseTree := .hadd (.hadd .hzero 2 .hzero) 2 .hzero
    have ht21 : IsHereditaryBase 23 t21 := by decide
    rw [goodsteinSeq_succ_of_pos hg4_21 (by decide),
      hereditaryBump_of_valid (by decide) 24 1058 t21 ht21 (by decide)]
    decide
  exact ⟨hg4_21, hg4_22⟩

end Cslib.Order.KnasterTarskiAndGoodstein
