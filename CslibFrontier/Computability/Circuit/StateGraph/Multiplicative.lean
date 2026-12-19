/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.StateGraph.Rank
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
public import CslibFrontier.Foundations.Data.BitString.ZModSpace

/-!
# Multiplicative complexity on the graph of reachable spaces

In the Zhegalkin basis free closure is linear span with the constant one adjoined.
For a finite input domain, dimension gives a rank. The reachable spaces form an upper
semimodular lattice graded by the dimension increase above the starting space.

## Main results

* `covBy_iff_mul` identifies covers with extensions by one new product.
* `finrank_defect` measures the difference between intersection and reachable meet.
* `isLeast_grade_multiplicativeComplexity` computes the existing multi-output circuit
  measure as the minimum grade of a space containing all outputs.

These graph interpretations are original.
-/

public section

namespace Cslib.Circuits.Boolean.Zhegalkin

open Module BitString
variable {X : Type*}

/-- With only XOR and one free, saturation gives precisely finite XORs of supplied truth
tables, optionally toggled by the constant one. Their common domain can be infinite. -/
theorem freeClosure_eq_span (S : Set (X → Bool)) :
    freeClosure (interpretation.pointwise X) andCost S =
      (Submodule.span Bool (insert 1 S) : Set (X → Bool)) := by
  let c := freeClosure (interpretation.pointwise X) andCost
  let V := Submodule.span Bool (insert 1 S)
  apply Set.Subset.antisymm
  · apply c.closure_min (fun _ hx => Submodule.subset_span (Or.inr hx))
    intro op args ha hw
    cases op with
    | one => exact Submodule.subset_span (Set.mem_insert _ _)
    | xor => exact V.add_mem (ha 0) (ha 1)
    | and => contradiction
  · have hc : c.IsClosed (c S) := c.isClosed_closure _
    have hone : (1 : X → Bool) ∈ c S := hc Op.one Fin.elim0 (fun i => i.elim0) rfl
    have hadd : ∀ {f g : X → Bool}, f ∈ c S → g ∈ c S → f + g ∈ c S := by
      intro f g hf hg
      exact hc Op.xor ![f, g] (Fin.forall_fin_two.mpr ⟨hf, hg⟩) rfl
    have hz : (0 : X → Bool) ∈ c S := hadd hone hone
    intro f hf
    induction hf using Submodule.span_induction with
    | mem _ h => exact h.elim (fun he => he.symm ▸ hone) fun h' => c.le_closure _ h'
    | zero => exact hz
    | add _ _ _ _ h₁ h₂ => exact hadd h₁ h₂
    | smul a x _ h =>
      cases a
      · change (0 : Bool) • x ∈ c S
        rwa [zero_smul]
      · change (1 : Bool) • x ∈ c S
        rwa [one_smul]

local notation "I" => interpretation.pointwise X

variable {S T : Set (X → Bool)}

/-- A closed set of wires is the carrier of a subspace. -/
theorem coe_span_of_closed (hT : freeClosure I andCost T = T) :
    (Submodule.span Bool T : Set (X → Bool)) = T := by
  rw [← hT, freeClosure_eq_span, Submodule.span_eq]

theorem one_mem_of_closed (hT : freeClosure I andCost T = T) : (1 : X → Bool) ∈ T := by
  rw [← hT, freeClosure_eq_span]
  exact Submodule.subset_span (Set.mem_insert _ _)

/-- The extension adjoining a new truth table is a sum with a single line. -/
theorem freeClosure_insert (hT : freeClosure I andCost T = T) (v : X → Bool) :
    freeClosure I andCost (insert v T) =
      (↑(Submodule.span Bool T ⊔ Submodule.span Bool {v}) : Set (X → Bool)) := by
  have h : (1 : X → Bool) ∈ insert v T := Or.inr (one_mem_of_closed hT)
  rw [freeClosure_eq_span, Submodule.span_insert_eq_span (Submodule.subset_span h),
    Submodule.span_insert, sup_comm]

/-- Embed reachable states into the ambient lattice of truth-table subspaces. -/
def wireSpace : StateVertex I andCost S ↪o Submodule Bool (X → Bool) where
  toFun a := Submodule.span Bool a.carrier
  inj' := by
    intro a b h
    apply SetLike.coe_injective
    exact (coe_span_of_closed a.closed).symm.trans
      ((congrArg SetLike.coe h).trans (coe_span_of_closed b.closed))
  map_rel_iff' := by
    intro a b
    change (Submodule.span Bool a.carrier : Set (X → Bool)) ⊆
      (Submodule.span Bool b.carrier : Set (X → Bool)) ↔ a ≤ b
    rw [coe_span_of_closed a.closed, coe_span_of_closed b.closed]
    rfl

@[simp] theorem coe_wireSpace (a : StateVertex I andCost S) :
    (wireSpace a : Set (X → Bool)) = a.carrier :=
  coe_span_of_closed a.closed

@[simp] theorem wireSpace_sup (a b : StateVertex I andCost S) :
    wireSpace (a ⊔ b) = wireSpace a ⊔ wireSpace b := by
  have h : (1 : X → Bool) ∈ a.carrier ∪ b.carrier := Or.inl (one_mem_of_closed a.closed)
  change Submodule.span Bool (a ⊔ b).carrier = _
  rw [StateVertex.carrier_sup, freeClosure_eq_span, Submodule.span_eq,
    Submodule.span_insert_eq_span (Submodule.subset_span h), Submodule.span_union]
  rfl

theorem andCost_le_one (op : Op) : andCost op ≤ 1 := by cases op <;> decide

-- A paid loop changes the cost even though it preserves the state.
private example {f : X → Bool} (hf : f ∈ S) :
    PaidPath I andCost S (freeClosure I andCost S) 1 := by
  have h := (freeClosure I andCost).le_closure S hf
  have q : PaidPath I andCost S (freeClosure I andCost S) 0 := .refl
  have p := q.gate Op.and ![f, f]
    (Fin.forall_fin_two.mpr ⟨h, h⟩) (by decide)
  have he : I Op.and ![f, f] = f := funext fun x => Bool.and_self (f x)
  rwa [he, Set.insert_eq_of_mem h, ClosureOperator.idempotent] at p

/-- The covers are exactly the enlargements by one genuinely new pointwise product. -/
theorem covBy_iff_mul {a b : StateVertex I andCost S} :
    a ⋖ b ↔ ∃ f ∈ a, ∃ g ∈ a, f * g ∉ a ∧
      wireSpace b = wireSpace a ⊔ Submodule.span Bool {f * g} := by
  constructor
  · intro h
    obtain ⟨op, args, ha, hp, hn, he⟩ := StateVertex.exists_gate_of_covBy h
    cases op with
    | one | xor => exact (Nat.lt_irrefl 0 hp).elim
    | and =>
      refine ⟨args 0, ha 0, args 1, ha 1, hn, ?_⟩
      change Submodule.span Bool b.carrier = _
      rw [← he, freeClosure_insert a.closed, Submodule.span_eq]
      rfl
  · rintro ⟨f, hf, g, hg, hn, he⟩
    have hv : f * g ∉ wireSpace a := by
      change f * g ∉ (wireSpace a : Set (X → Bool))
      rwa [coe_wireSpace]
    apply CovBy.of_image wireSpace
    apply CovBy.of_image (submoduleZModIso X).toOrderEmbedding
    change submoduleZModIso X (wireSpace a) ⋖ submoduleZModIso X (wireSpace b)
    rw [he, map_sup, submoduleZModIso_span X {f * g}, Set.image_singleton, sup_comm]
    exact Submodule.covBy_span_singleton_sup (mt toZModSpace_mem_submoduleZModIso.mp hv)

variable [Finite X]

/-- Each nonredundant paid gate raises dimension by one. -/
theorem isStateRank_finrank :
    IsStateRank I andCost (fun T => finrank Bool (Submodule.span Bool T)) := by
  intro T hT op args _ hw hn
  have he : andCost op = 1 := Nat.le_antisymm (andCost_le_one op) hw
  have hv : I op args ∉ Submodule.span Bool T := by
    change I op args ∉ (Submodule.span Bool T : Set (X → Bool))
    rwa [coe_span_of_closed hT]
  have : Finite (X → ZMod 2) := Finite.of_equiv (X → Bool) (toZModSpace X).toEquiv
  dsimp only
  rw [he, freeClosure_insert hT, Submodule.span_eq, ← finrank_submoduleZModIso,
    ← finrank_submoduleZModIso (Submodule.span Bool T), map_sup,
    submoduleZModIso_span X ({I op args} : Set _), Set.image_singleton]
  exact Submodule.finrank_sup_span_singleton (mt toZModSpace_mem_submoduleZModIso.mp hv)

noncomputable instance : GradeMinOrder ℕ (StateVertex I andCost S) :=
  isStateRank_finrank.gradeMinOrder andCost_le_one S

instance : IsUpperModularLattice (StateVertex I andCost S) :=
  isStateRank_finrank.isUpperModularLattice

theorem grade_eq_finrank_sub (a : StateVertex I andCost S) :
    grade ℕ a = finrank Bool (wireSpace a) - finrank Bool (Submodule.span Bool (insert 1 S)) := by
  change finrank Bool (wireSpace a) -
    finrank Bool (Submodule.span Bool (freeClosure I andCost S)) = _
  rw [freeClosure_eq_span, Submodule.span_eq]

/-- The gap in submodularity counts exactly the shared dimensions lost by taking
the reachable meet instead of the ambient intersection. -/
theorem finrank_defect (a b : StateVertex I andCost S) :
    finrank Bool (wireSpace a) + finrank Bool (wireSpace b) -
        (finrank Bool (wireSpace (a ⊔ b)) + finrank Bool (wireSpace (a ⊓ b))) =
      finrank Bool ↥(wireSpace a ⊓ wireSpace b) - finrank Bool (wireSpace (a ⊓ b)) := by
  rw [wireSpace_sup, ← finrank_sup_add_finrank_inf_bool, Nat.add_sub_add_left]

/-- With the coordinate projections as inputs, the bottom state is the affine functions. -/
abbrev MultiplicativeState (n : ℕ) :=
  StateVertex (interpretation.pointwise (Fin n → Bool)) andCost (inputs n)

variable {n m : ℕ} {f : (Fin n → Bool) → Fin m → Bool} {k : ℕ}

/-- A single state must contain every coordinate of the requested operator. -/
theorem multiplicativeComplexity_le_iff_exists_state :
    multiplicativeComplexity f ≤ k ↔ ∃ a : MultiplicativeState n,
      Set.range (fun i x => f x i) ⊆ a.carrier ∧ grade ℕ a ≤ k := by
  rw [← ENat.natCast_le_natCast, natCast_multiplicativeComplexity,
    ecomplexityFrom_le_iff_stateRank isStateRank_finrank]
  exact exists_congr fun _ => and_congr_right fun _ => Nat.sub_le_iff_le_add'.symm

/-- Multiplicative complexity is the least dimension increase among reachable spaces
containing the outputs. This minimum is attained, also for zero inputs or outputs. -/
theorem isLeast_grade_multiplicativeComplexity (f : (Fin n → Bool) → Fin m → Bool) :
    IsLeast {k | ∃ a : MultiplicativeState n,
      Set.range (fun i x => f x i) ⊆ a.carrier ∧ grade ℕ a = k} (multiplicativeComplexity f) := by
  obtain ⟨a, ha, hk⟩ := multiplicativeComplexity_le_iff_exists_state.mp
    (le_refl (multiplicativeComplexity f))
  have h (b : MultiplicativeState n) (hb : Set.range (fun i x => f x i) ⊆ b.carrier) :
      multiplicativeComplexity f ≤ grade ℕ b :=
    multiplicativeComplexity_le_iff_exists_state.mpr ⟨b, hb, le_rfl⟩
  refine ⟨⟨a, ha, hk.antisymm (h a ha)⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

end Cslib.Circuits.Boolean.Zhegalkin
