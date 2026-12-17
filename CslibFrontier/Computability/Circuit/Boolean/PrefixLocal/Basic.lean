/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization

/-!
# Deterministic prefix-local circuits

An original model. Wires are Boolean functions of the original input. Each step can use
every earlier wire and must expose the new bit by a low-degree penalty on the reachable
rows. This is a constraint on every prefix, including the output. Repeated wires can be
identified since substituting a coordinate for another preserves degree.

The size parameter of `Computes` counts intermediate gates. The total cost is one larger.

## Main definitions

* `Cslib.BitString.PrefixLocal.Step`: a legal next gate exposed by a degree-`k` penalty on
  reachable rows.
* `Cslib.BitString.PrefixLocal.Extends`, `Cslib.BitString.PrefixLocal.Computes`:
  deterministic prefix-local derivations and exact computation.
* `Cslib.BitString.PrefixLocal.Verifies`: existential verification with independent guess bits.
* `Cslib.BitString.PrefixLocal.IndexInput`, `Cslib.BitString.PrefixLocal.indexInputs`,
  `Cslib.BitString.PrefixLocal.index`: the binary table-indexing problem.

## Main results

* `Cslib.BitString.PrefixLocal.Step.comp`: substituting inputs preserves legal steps.
* `Cslib.BitString.PrefixLocal.Computes.verifies`: deterministic circuits specialize verifiers.
-/

public section

namespace Cslib.BitString.PrefixLocal

variable {X : Type} {S T U : Set (X → Bool)} {k m n : ℕ} {f : X → Bool}

/-- Values of the past wires together with a candidate new bit at coordinate `none`. -/
@[expose] def row (S : Set (X → Bool)) (x : X) (b : Bool) : Option S → Bool
  | none => b
  | some w => w.val x

/-- On each reachable past, the unique zero-cost continuation is the correct new bit. -/
@[expose] def Step (k : ℕ) (S : Set (X → Bool)) (f : X → Bool) : Prop :=
  ∃ E ∈ lowDegree ℝ (Option S) k, ∀ x b, 0 ≤ E (row S x b) ∧ (E (row S x b) = 0 ↔ b = f x)

/-- A chronological sequence of `n` steps, retaining all previous wires. -/
inductive Extends (k : ℕ) : Set (X → Bool) → ℕ → Set (X → Bool) → Prop where
  /-- The initial wires need no gates. -/
  | refl (S : Set (X → Bool)) : Extends k S 0 S
  /-- Append one legal gate after the existing prefix. -/
  | snoc {S T : Set (X → Bool)} {n : ℕ} {f : X → Bool} :
      Extends k S n T → Step k T f → Extends k S (n + 1) (insert f T)

/-- Compute `f` by `n` intermediate gates followed by an output gate. -/
@[expose] def Computes (k : ℕ) (S : Set (X → Bool)) (n : ℕ) (f : X → Bool) : Prop :=
  ∃ T, Extends k S n T ∧ Step k T f

theorem Extends.subset (h : Extends k S n T) : S ⊆ T := by
  induction h with
  | refl => exact Set.Subset.rfl
  | snoc _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem Extends.trans (h : Extends k S m T) (h' : Extends k T n U) :
    Extends k S (m + n) U := by
  induction h' with
  | refl => exact h
  | snoc _ hf ih => exact .snoc ih hf

/-- A change of inputs is allowed if each original wire is still available. -/
theorem Step.comp {Y : Type} {V : Set (Y → Bool)} (h : Step k S f) (p : Y → X)
    (hV : ∀ w ∈ S, w ∘ p ∈ V) : Step k V (f ∘ p) := by
  obtain ⟨E, hE, he⟩ := h
  let ρ : Option S → Option V := Option.map fun w => ⟨w.val ∘ p, hV _ w.property⟩
  refine ⟨_, comp_mem_lowDegree (φ := fun y => y ∘ ρ) (fun i => bitVal_mem_lowDegree (ρ i)) hE,
    fun y b => ?_⟩
  have hrow : row V y b ∘ ρ = row S (p y) b := by
    funext i
    cases i <;> rfl
  rw [hrow]
  exact he (p y) b

theorem Step.mono (h : Step k S f) (hST : S ⊆ T) : Step k T f :=
  h.comp id fun _ hw => hST hw

/-- An existential verifier has all `g` guess bits as additional independent inputs.
The existential quantifier is applied only after the last gate. -/
@[expose] def Verifies (k : ℕ) (S : Set (X → Bool)) (g n : ℕ) (r : X → Bool) : Prop :=
  ∃ v : X × (Fin g → Bool) → Bool,
    Computes k ((fun w (x : X × (Fin g → Bool)) => w x.1) '' S ∪
      Set.range (fun i (x : X × (Fin g → Bool)) => x.2 i)) n v ∧
    ∀ x, r x = true ↔ ∃ b, v (x, b) = true

/-- A deterministic circuit is a verifier that can ignore all its guess bits. -/
theorem Computes.verifies (h : Computes k S n f) (g : ℕ) : Verifies k S g n f := by
  let p : X × (Fin g → Bool) → X := Prod.fst
  obtain ⟨T, he, hf⟩ := h
  refine ⟨f ∘ p, ?_, fun x => ⟨fun hx => ⟨fun _ => false, hx⟩, fun ⟨_, hx⟩ => hx⟩⟩
  suffices aux : ∀ {U m}, Extends k S m U → ∃ V, Extends k
      ((fun w => w ∘ p) '' S ∪ Set.range (fun i (x : X × (Fin g → Bool)) => x.2 i)) m V ∧
      ∀ w ∈ U, w ∘ p ∈ V by
    obtain ⟨V, hv, hw⟩ := aux he
    exact ⟨V, hv, hf.comp p hw⟩
  intro U m hu
  induction hu with
  | refl => exact ⟨_, .refl _, fun w hw => .inl ⟨w, hw, rfl⟩⟩
  | snoc _ hstep ih =>
    obtain ⟨V, hv, hw⟩ := ih
    refine ⟨_, hv.snoc (hstep.comp p hw), fun w h => ?_⟩
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (hw _ h)

/-- The uncurried arguments of table lookup, a binary table and its address. -/
abbrev IndexInput (d : ℕ) := ((Fin d → Bool) → Bool) × (Fin d → Bool)

/-- All entries and address bits are available before the first step. -/
@[expose] def indexInputs (d : ℕ) : Set (IndexInput d → Bool) :=
  Set.range (fun i (x : IndexInput d) => x.1 i) ∪ Set.range (fun i (x : IndexInput d) => x.2 i)

/-- Read the entry at the supplied address. -/
@[expose] def index {d : ℕ} (x : IndexInput d) : Bool := x.1 x.2

end Cslib.BitString.PrefixLocal
