/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Syntactically set-multilinear arithmetic DAG circuits

This module defines topologically ordered, fan-in-two syntactically set-multilinear arithmetic
DAG circuits (`SMCircuit R d t`) over an arbitrary commutative semiring `R` on `d` disjoint variable
blocks of size `t` (`Fin d × Fin t`, with canonical block map `Prod.fst`). Every gate carries a
nonempty subset of blocks (`blocks i ⊆ univ`), and scalar multiplication is encoded by unary
`scale` gates rather than binary multiplication by degree-zero gates. This avoids repeated-squaring
constant blowup over `ℤ` and supports zero-blowup formal differentiation.

Canonical `SPFormula.IsSetMultilinear` models trees (exponential unfolding), while `SPCircuit`
models unbounded fan-in without nonempty syntactic gate-block annotations or unary scalar gates.
Every gate of `SMCircuit` computes a polynomial satisfying the canonical predicate
`MvPolynomial.IsSetMultilinear Prod.fst` from
`CslibFrontier/Foundations/Data/MvPolynomial/SetMultilinear.lean`
(`SMCircuit.isSetMultilinear_polyAt`). For rings such as `ZMod 4` where degree-zero multiplication
does not enlarge operand width, `DegZeroCircuit.foldDegZero` folds empty-typed degree-zero gates
into unary `scale` gates without increasing size. Note that `SMCircuit` forbids degree-zero binary
multiplication gates (using unary `scale` gates instead) to avoid `2 ^ (2 ^ s)` constant blowup
over `ℤ`.

## Main definitions

* `Cslib.Circuits.Arithmetic.SetMultilinearPIT.SMGate`, `SMCircuit`: fan-in-two syntactically
  set-multilinear DAG circuits with nonempty block types and no degree-zero multiplication gates.
* `blockChoiceOfAssign`, `blockMon`, `fullBlockMon`, `indicatorAssign`: bridge between per-block
  assignments and canonical `MvPolynomial.BlockChoice` / `MvPolynomial.blockMonomial`.
* `SMCircuit.depthAt`, `SMCircuit.depth`, `SMCircuit.evalAt`, `SMCircuit.polyAt`, `SMCircuit.poly`,
  `SMCircuit.mapConsts`: depth, evaluation, polynomial semantics, and constant transport.
* `DegZeroGate`, `DegZeroCircuit`, `DegZeroCircuit.foldDegZero`: arbitrary-type set-multilinear
  circuits allowing empty-typed degree-zero gates and size-preserving constant folding.

## Main results

* `SMCircuit.isSetMultilinear_polyAt`, `SMCircuit.isSetMultilinear_poly`: every gate (and the root)
  computes a canonically set-multilinear polynomial.
* `SMCircuit.evalAt_indicator_eq_coeff`: single-tuple indicator evaluation gives the exact
  `blockMon` monomial coefficient.
* `SMCircuit.poly_eq_zero_iff_eval_allOnes_t_one`: for `t = 1`, `C.poly = 0` iff evaluating at all
  ones returns `0`.
* `SMCircuit.poly_eq_zero_of_size_one`: any size-1 circuit of degree at least `2` computes `0`.
* `DegZeroCircuit.poly_foldDegZero`: folding degree-zero gates preserves the root polynomial.
-/

public section

namespace Cslib.Circuits.Arithmetic.SetMultilinearPIT

open Finset MvPolynomial

/-- Lift a predecessor gate index `g : Fin i.val` into `Fin s`. -/
abbrev liftChild {s : ℕ} {i : Fin s} (g : Fin i.val) : Fin s :=
  ⟨g.val, lt_trans g.isLt i.isLt⟩

/-- A single gate at topological index `i` of a syntactically set-multilinear DAG circuit over `R`
on `d` blocks of `t` variables. All child pointers lie strictly below `i`. -/
inductive SMGate (R : Type*) (d t i : ℕ) where
  /-- Scaled variable leaf `coeff • X (blk, idx)` of type `{blk}`. -/
  | var (blk : Fin d) (idx : Fin t) (coeff : R)
  /-- Zero leaf carrying an explicit nonempty block set `blocks`. -/
  | zero (blocks : Finset (Fin d))
  /-- Unary scalar multiplication `coeff • child`, preserving the child's block set. -/
  | scale (child : Fin i) (coeff : R)
  /-- Binary addition of two predecessors sharing the same block set. -/
  | add (left right : Fin i)
  /-- Binary multiplication of two predecessors with disjoint nonempty block sets. -/
  | mul (left right : Fin i)

/-- A topologically ordered syntactically set-multilinear DAG circuit over `R` on `d` blocks of
`t` variables, with nonempty gate block types and no degree-zero multiplication gates. -/
structure SMCircuit (R : Type*) (d t : ℕ) where
  /-- Number of gates (`≥ 1`, witnessed by `root : Fin size`). -/
  size : ℕ
  /-- Gate at topological index `i`. -/
  gates : (i : Fin size) → SMGate R d t i.val
  /-- Explicit block-set annotation of each gate. -/
  blocks : Fin size → Finset (Fin d)
  /-- Every gate carries a nonempty block set (no degree-zero gates). -/
  blocks_nonempty : ∀ i, (blocks i).Nonempty
  /-- Syntactic set-multilinearity typing discipline on every gate. -/
  typed : ∀ i, match gates i with
    | .var j _ _ => blocks i = {j}
    | .zero B => blocks i = B
    | .scale g _ => blocks i = blocks (liftChild g)
    | .add g₁ g₂ =>
      blocks i = blocks (liftChild g₁) ∧ blocks (liftChild g₁) = blocks (liftChild g₂)
    | .mul g₁ g₂ =>
      Disjoint (blocks (liftChild g₁)) (blocks (liftChild g₂)) ∧
      blocks i = blocks (liftChild g₁) ∪ blocks (liftChild g₂)
  /-- Designated output gate. -/
  root : Fin size

/-! ### Block assignments and bridge to canonical `MvPolynomial.BlockChoice` -/

/-- View a per-block index tuple `α : (b : S) → Fin t` as a canonical `MvPolynomial.BlockChoice`
for `Prod.fst : Fin d × Fin t → Fin d`. -/
@[expose] def blockChoiceOfAssign {d t : ℕ} (S : Finset (Fin d)) (α : (b : S) → Fin t) :
    MvPolynomial.BlockChoice (Prod.fst : Fin d × Fin t → Fin d) S :=
  fun b => ⟨(b.val, α b), rfl⟩

/-- The canonical set-multilinear monomial exponent vector determined by `α : (b : S) → Fin t`. -/
@[expose] noncomputable def blockMon {d t : ℕ} (S : Finset (Fin d)) (α : (b : S) → Fin t) :
    (Fin d × Fin t) →₀ ℕ :=
  MvPolynomial.blockMonomial (Prod.fst : Fin d × Fin t → Fin d) S (blockChoiceOfAssign S α)

theorem blockMon_injective {d t : ℕ} (S : Finset (Fin d)) :
    Function.Injective (blockMon (t := t) S) := by
  intro α β h
  have hbc := MvPolynomial.blockMonomial_injective (Prod.fst : Fin d × Fin t → Fin d) S h
  funext b
  exact congrArg (fun p => p.val.2) (congrFun hbc b)

theorem blockChoice_eq_ofAssign {d t : ℕ} {S : Finset (Fin d)}
    (x : MvPolynomial.BlockChoice (Prod.fst : Fin d × Fin t → Fin d) S) :
    x = blockChoiceOfAssign S (fun b => let ⟨⟨_, v⟩, _⟩ := x b; v) := by
  funext b
  exact Subtype.ext (Prod.ext (x b).property rfl)

/-- Indicator evaluation point picking coordinate `α b` in each block `b ∈ S` and `0` elsewhere. -/
@[expose] def indicatorAssign {R : Type*} [Zero R] [One R] {d t : ℕ}
    (S : Finset (Fin d)) (α : (b : S) → Fin t) (j : Fin d) (v : Fin t) : R :=
  if h : j ∈ S then if v = α ⟨j, h⟩ then 1 else 0 else 0

/-- Evaluating any canonically set-multilinear polynomial on `S` at `indicatorAssign S α`
yields the exact coefficient of `blockMon S α`. -/
theorem eval_indicator_of_isSetMultilinear {R : Type*} [CommSemiring R] {d t : ℕ}
    {S : Finset (Fin d)} {f : MvPolynomial (Fin d × Fin t) R}
    (hf : MvPolynomial.IsSetMultilinear Prod.fst S f) (α : (b : S) → Fin t) :
    MvPolynomial.eval (fun p => indicatorAssign (R := R) S α p.1 p.2) f =
      f.coeff (blockMon S α) := by
  classical
  have heval_mon : ∀ β : (b : S) → Fin t,
      (∏ p : Fin d × Fin t, (indicatorAssign (R := R) S α p.1 p.2) ^ (blockMon S β) p) =
        if β = α then 1 else 0 := by
    intro β
    have hprod :
        (∏ p : Fin d × Fin t, (indicatorAssign (R := R) S α p.1 p.2) ^ (blockMon S β) p) =
          ∏ b : S, indicatorAssign (R := R) S α b.val (β b) := by
      rw [← Finsupp.prod_fintype (blockMon S β)
        (fun p e => (indicatorAssign (R := R) S α p.1 p.2) ^ e) (fun _ => pow_zero _)]
      have hsub : (blockMon S β).support ⊆ Finset.univ.image (fun b : S => (b.val, β b)) := by
        intro p hp
        rw [Finsupp.mem_support_iff, blockMon, MvPolynomial.blockMonomial_apply] at hp
        split_ifs at hp with hS hpeq
        · exact Finset.mem_image.mpr ⟨⟨p.1, hS⟩, Finset.mem_univ _, hpeq⟩
        · exact absurd rfl hp
        · exact absurd rfl hp
      rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)]
      rw [Finset.prod_image (fun a _ b _ hab => Subtype.ext (congrArg Prod.fst hab))]
      refine Finset.prod_congr rfl fun b _ => ?_
      have hval : blockMon S β (b.val, β b) = 1 := by
        rw [blockMon, MvPolynomial.blockMonomial_apply_of_eq (blockChoiceOfAssign S β)
          (i := b) (v := (b.val, β b)) rfl]
        simp [blockChoiceOfAssign]
      rw [hval, pow_one]
    rw [hprod]
    by_cases hba : β = α
    · subst hba
      rw [ite_eq_left rfl]
      exact Finset.prod_eq_one fun b _ => by simp [indicatorAssign, b.property]
    · rw [ite_eq_right hba]
      have ⟨b, hb⟩ : ∃ b : S, β b ≠ α b := by
        by_contra hall
        push Not at hall
        exact hba (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [indicatorAssign, b.property, hb])
  rw [MvPolynomial.eval_eq']
  by_cases hmem : blockMon S α ∈ f.support
  · rw [Finset.sum_eq_single (blockMon S α)]
    · rw [heval_mon α, ite_eq_left rfl, mul_one]
    · intro m hm hne
      obtain ⟨x, rfl⟩ := hf m hm
      rw [blockChoice_eq_ofAssign x] at hne ⊢
      let β : (b : S) → Fin t := fun b => (x b).val.2
      have hne' : β ≠ α := fun heq => hne (by simp [blockMon, β, heq])
      have hv : (∏ p : Fin d × Fin t,
          indicatorAssign (R := R) S α p.1 p.2 ^ blockMon S β p) = 0 := by
        rw [heval_mon β, ite_eq_right hne']
      exact mul_eq_zero_of_right _ hv
    · intro habs; exact absurd hmem habs
  · have hc0 : f.coeff (blockMon S α) = 0 := by
      rwa [MvPolynomial.mem_support_iff, not_not] at hmem
    rw [hc0]
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨x, rfl⟩ := hf m hm
    rw [blockChoice_eq_ofAssign x] at hm ⊢
    let β : (b : S) → Fin t := fun b => (x b).val.2
    have hne' : β ≠ α := by
      intro heq
      rw [MvPolynomial.mem_support_iff] at hm
      exact hm (by change f.coeff (blockMon S β) = 0; rwa [heq])
    have hv : (∏ p : Fin d × Fin t,
        indicatorAssign (R := R) S α p.1 p.2 ^ blockMon S β p) = 0 := by
      rw [heval_mon β, ite_eq_right hne']
    exact mul_eq_zero_of_right _ hv

/-- Two evaluation maps agreeing on all blocks of `S` give the same value on a set-multilinear
polynomial on `S`. -/
theorem eval_congr_on_blocks {R : Type*} [CommSemiring R] {d t : ℕ}
    {S : Finset (Fin d)} {f : MvPolynomial (Fin d × Fin t) R}
    (hf : MvPolynomial.IsSetMultilinear Prod.fst S f)
    {x y : Fin d × Fin t → R} (hxy : ∀ p, p.1 ∈ S → x p = y p) :
    MvPolynomial.eval x f = MvPolynomial.eval y f := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hpS : p.1 ∈ S
  · rw [hxy p hpS]
  · rw [hf.apply_eq_zero hm hpS, pow_zero, pow_zero]

/-- A set-multilinear polynomial on `S` is `0` iff all its `blockMon S α` coefficients vanish. -/
theorem eq_zero_iff_forall_coeff_blockMon {R : Type*} [CommSemiring R] {d t : ℕ}
    {S : Finset (Fin d)} {f : MvPolynomial (Fin d × Fin t) R}
    (hf : MvPolynomial.IsSetMultilinear Prod.fst S f) :
    f = 0 ↔ ∀ α : (b : S) → Fin t, f.coeff (blockMon S α) = 0 := by
  constructor
  · rintro rfl _; simp
  · intro h
    ext m
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hm : m ∈ f.support
    · obtain ⟨x, rfl⟩ := hf m hm
      rw [blockChoice_eq_ofAssign x]
      exact h (fun b => (x b).val.2)
    · rwa [MvPolynomial.mem_support_iff, not_not] at hm

/-- Splitting `blockMon (S ∪ T) α` into `blockMon S` plus `blockMon T` on disjoint sets. -/
theorem blockMon_union {d t : ℕ} {S T : Finset (Fin d)} (hST : Disjoint S T)
    (α : (b : (S ∪ T : Finset (Fin d))) → Fin t) :
    blockMon (S ∪ T) α =
      blockMon S (fun b => α ⟨b.val, mem_union_left T b.property⟩) +
      blockMon T (fun b => α ⟨b.val, mem_union_right S b.property⟩) := by
  ext p
  rw [add_apply, blockMon, blockMon, blockMon,
    MvPolynomial.blockMonomial_apply, MvPolynomial.blockMonomial_apply,
    MvPolynomial.blockMonomial_apply]
  by_cases hS : p.1 ∈ S
  · have hT : p.1 ∉ T := disjoint_left.mp hST hS
    simp only [blockChoiceOfAssign, hS, hT, Finset.mem_union, or_false, ↓reduceDIte, add_zero]
    rfl
  · by_cases hT : p.1 ∈ T
    · simp only [blockChoiceOfAssign, hS, hT, Finset.mem_union, false_or, ↓reduceDIte, zero_add]
      rfl
    · simp only [hS, hT, Finset.mem_union, or_self, ↓reduceDIte, add_zero]

/-- Exact product rule for `blockMon` coefficients on disjoint block sets. -/
theorem coeff_mul_blockMon_disjoint {R : Type*} [CommSemiring R] {d t : ℕ}
    {S T : Finset (Fin d)} (hST : Disjoint S T)
    {f g : MvPolynomial (Fin d × Fin t) R}
    (hf : MvPolynomial.IsSetMultilinear Prod.fst S f)
    (hg : MvPolynomial.IsSetMultilinear Prod.fst T g)
    (α : (b : (S ∪ T : Finset (Fin d))) → Fin t) :
    (f * g).coeff (blockMon (S ∪ T) α) =
      f.coeff (blockMon S (fun b => α ⟨b.val, mem_union_left T b.property⟩)) *
      g.coeff (blockMon T (fun b => α ⟨b.val, mem_union_right S b.property⟩)) := by
  have h1 := eval_indicator_of_isSetMultilinear (hf.mul hg hST) α
  rw [map_mul] at h1
  rw [← h1, ← eval_indicator_of_isSetMultilinear hf (fun b => α ⟨b.val,
      mem_union_left T b.property⟩),
    ← eval_indicator_of_isSetMultilinear hg (fun b => α ⟨b.val, mem_union_right S b.property⟩)]
  congr 1
  · exact eval_congr_on_blocks hf fun p hp => by
      simp [indicatorAssign, hp, mem_union_left T hp]
  · exact eval_congr_on_blocks hg fun p hp => by
      simp [indicatorAssign, hp, mem_union_right S hp]

/-- Any coefficient of a set-multilinear polynomial product `f * g` on disjoint block sets is either
`0` (outside `blockMon (S ∪ T)`) or splits as `f.coeff * g.coeff`. -/
theorem coeff_mul_eq_zero_or_split {R : Type*} [CommSemiring R] {d t : ℕ}
    {S T : Finset (Fin d)} (hST : Disjoint S T)
    {f g : MvPolynomial (Fin d × Fin t) R}
    (hf : MvPolynomial.IsSetMultilinear Prod.fst S f)
    (hg : MvPolynomial.IsSetMultilinear Prod.fst T g)
    (m : (Fin d × Fin t) →₀ ℕ) :
    (f * g).coeff m = 0 ∨
      ∃ m₁ m₂, (f * g).coeff m = f.coeff m₁ * g.coeff m₂ := by
  classical
  by_cases hm : m ∈ (f * g).support
  · right
    obtain ⟨x, rfl⟩ := (hf.mul hg hST) m hm
    rw [blockChoice_eq_ofAssign x]
    exact ⟨_, _, coeff_mul_blockMon_disjoint hST hf hg _⟩
  · left
    rwa [MvPolynomial.mem_support_iff, not_not] at hm

/-- Canonical bijection between `Fin d → Fin t` and assignments on `Finset.univ : Finset (Fin d)`.
-/
@[expose] noncomputable def fullBlockMon {d t : ℕ} (α : Fin d → Fin t) :
    (Fin d × Fin t) →₀ ℕ :=
  blockMon Finset.univ (fun b => α b.val)

theorem fullBlockMon_injective {d t : ℕ} :
    Function.Injective (fullBlockMon (d := d) (t := t)) := by
  intro α β h
  have h' := blockMon_injective (t := t) (Finset.univ : Finset (Fin d)) h
  funext b
  exact congrFun h' ⟨b, Finset.mem_univ b⟩

/-! ### Depth, evaluation, polynomial semantics, and ring homomorphisms -/

namespace SMCircuit

variable {R : Type*} {d t : ℕ}

/-- Structural depth (longest root-to-leaf edge path; leaves have depth `0`) of gate `i`. -/
@[expose] def depthAt (C : SMCircuit R d t) (i : Fin C.size) : ℕ :=
  match C.gates i with
  | .var _ _ _ => 0
  | .zero _ => 0
  | .scale g _ => C.depthAt (liftChild g) + 1
  | .add g₁ g₂ => max (C.depthAt (liftChild g₁)) (C.depthAt (liftChild g₂)) + 1
  | .mul g₁ g₂ => max (C.depthAt (liftChild g₁)) (C.depthAt (liftChild g₂)) + 1
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

theorem depthAt_eq (C : SMCircuit R d t) (i : Fin C.size) :
    C.depthAt i = match C.gates i with
      | .var _ _ _ => 0
      | .zero _ => 0
      | .scale g _ => C.depthAt (liftChild g) + 1
      | .add g₁ g₂ => max (C.depthAt (liftChild g₁)) (C.depthAt (liftChild g₂)) + 1
      | .mul g₁ g₂ => max (C.depthAt (liftChild g₁)) (C.depthAt (liftChild g₂)) + 1 := by
  rw [depthAt]

/-- Maximum depth across all gates in `C`. -/
@[expose] def depth (C : SMCircuit R d t) : ℕ :=
  Finset.univ.sup C.depthAt

theorem depthAt_le_val (C : SMCircuit R d t) (i : Fin C.size) : C.depthAt i ≤ i.val := by
  rw [depthAt_eq]
  cases h : C.gates i with
  | var _ _ _ => exact Nat.zero_le _
  | zero _ => exact Nat.zero_le _
  | scale g _ =>
    dsimp only
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (C.depthAt_le_val (liftChild g)) g.isLt)
  | add g₁ g₂ =>
    dsimp only
    exact Nat.succ_le_of_lt (max_lt
      (lt_of_le_of_lt (C.depthAt_le_val (liftChild g₁)) g₁.isLt)
      (lt_of_le_of_lt (C.depthAt_le_val (liftChild g₂)) g₂.isLt))
  | mul g₁ g₂ =>
    dsimp only
    exact Nat.succ_le_of_lt (max_lt
      (lt_of_le_of_lt (C.depthAt_le_val (liftChild g₁)) g₁.isLt)
      (lt_of_le_of_lt (C.depthAt_le_val (liftChild g₂)) g₂.isLt))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

theorem depthAt_le_depth (C : SMCircuit R d t) (i : Fin C.size) : C.depthAt i ≤ C.depth :=
  Finset.le_sup (f := C.depthAt) (Finset.mem_univ i)

theorem depth_le_size (C : SMCircuit R d t) : C.depth ≤ C.size :=
  Finset.sup_le fun i _ => le_trans (C.depthAt_le_val i) (Nat.le_of_lt i.isLt)

theorem size_pos (C : SMCircuit R d t) : 0 < C.size :=
  lt_of_le_of_lt (Nat.zero_le _) C.root.isLt

/-- Top-down recursive (unmemoized) evaluation of gate `i` at `x : Fin d → Fin t → R`. -/
@[expose] def evalAt [CommSemiring R] (C : SMCircuit R d t) (x : Fin d → Fin t → R)
    (i : Fin C.size) : R :=
  match C.gates i with
  | .var j v c => c * x j v
  | .zero _ => 0
  | .scale g c => c * C.evalAt x (liftChild g)
  | .add g₁ g₂ => C.evalAt x (liftChild g₁) + C.evalAt x (liftChild g₂)
  | .mul g₁ g₂ => C.evalAt x (liftChild g₁) * C.evalAt x (liftChild g₂)
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Executable evaluation of the root gate of `C`. -/
@[expose] def eval [CommSemiring R] (C : SMCircuit R d t) (x : Fin d → Fin t → R) : R :=
  C.evalAt x C.root

/-- Formal polynomial computed at gate `i` in `MvPolynomial (Fin d × Fin t) R`. -/
@[expose] noncomputable def polyAt [CommSemiring R] (C : SMCircuit R d t) (i : Fin C.size) :
    MvPolynomial (Fin d × Fin t) R :=
  match C.gates i with
  | .var j v c => MvPolynomial.C c * MvPolynomial.X (j, v)
  | .zero _ => 0
  | .scale g c => MvPolynomial.C c * C.polyAt (liftChild g)
  | .add g₁ g₂ => C.polyAt (liftChild g₁) + C.polyAt (liftChild g₂)
  | .mul g₁ g₂ => C.polyAt (liftChild g₁) * C.polyAt (liftChild g₂)
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Formal polynomial computed at the root gate of `C`. -/
@[expose] noncomputable def poly [CommSemiring R] (C : SMCircuit R d t) :
    MvPolynomial (Fin d × Fin t) R :=
  C.polyAt C.root

theorem evalAt_eq [CommSemiring R] (C : SMCircuit R d t) (x : Fin d → Fin t → R)
    (i : Fin C.size) :
    C.evalAt x i = match C.gates i with
      | .var j v c => c * x j v
      | .zero _ => 0
      | .scale g c => c * C.evalAt x (liftChild g)
      | .add g₁ g₂ => C.evalAt x (liftChild g₁) + C.evalAt x (liftChild g₂)
      | .mul g₁ g₂ => C.evalAt x (liftChild g₁) * C.evalAt x (liftChild g₂) := by
  rw [evalAt]

theorem polyAt_eq [CommSemiring R] (C : SMCircuit R d t) (i : Fin C.size) :
    C.polyAt i = match C.gates i with
      | .var j v c => MvPolynomial.C c * MvPolynomial.X (j, v)
      | .zero _ => 0
      | .scale g c => MvPolynomial.C c * C.polyAt (liftChild g)
      | .add g₁ g₂ => C.polyAt (liftChild g₁) + C.polyAt (liftChild g₂)
      | .mul g₁ g₂ => C.polyAt (liftChild g₁) * C.polyAt (liftChild g₂) := by
  rw [polyAt]

theorem eval_polyAt [CommSemiring R] (C : SMCircuit R d t) (x : Fin d → Fin t → R)
    (i : Fin C.size) :
    MvPolynomial.eval (fun p => x p.1 p.2) (C.polyAt i) = C.evalAt x i := by
  rw [polyAt_eq, evalAt_eq]
  cases h : C.gates i with
  | var _ _ _ => simp
  | zero _ => simp
  | scale g c =>
    dsimp only
    rw [map_mul, MvPolynomial.eval_C, C.eval_polyAt x (liftChild g)]
  | add g₁ g₂ =>
    dsimp only
    rw [map_add, C.eval_polyAt x (liftChild g₁), C.eval_polyAt x (liftChild g₂)]
  | mul g₁ g₂ =>
    dsimp only
    rw [map_mul, C.eval_polyAt x (liftChild g₁), C.eval_polyAt x (liftChild g₂)]
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- **Bridge to canonical `MvPolynomial.IsSetMultilinear`.** Every gate `i` of `C` computes a
polynomial that is set-multilinear on `C.blocks i` under `Prod.fst`. -/
theorem isSetMultilinear_polyAt [CommSemiring R] (C : SMCircuit R d t) (i : Fin C.size) :
    MvPolynomial.IsSetMultilinear Prod.fst (C.blocks i) (C.polyAt i) := by
  have ht := C.typed i
  rw [polyAt_eq]
  cases h : C.gates i with
  | var j v c =>
    rw [h] at ht; rw [ht]; dsimp only; rw [MvPolynomial.C_mul']
    exact (MvPolynomial.isSetMultilinear_X Prod.fst (j, v)).smul c
  | zero _ => exact MvPolynomial.IsSetMultilinear.zero
  | scale g c =>
    rw [h] at ht; rw [ht]; dsimp only; rw [MvPolynomial.C_mul']
    exact (C.isSetMultilinear_polyAt (liftChild g)).smul c
  | add g₁ g₂ =>
    rw [h] at ht; rcases ht with ⟨h1, h2⟩; dsimp only
    rw [h1]
    exact (C.isSetMultilinear_polyAt (liftChild g₁)).add
      (h2 ▸ C.isSetMultilinear_polyAt (liftChild g₂))
  | mul g₁ g₂ =>
    rw [h] at ht; rcases ht with ⟨hdisj, hunion⟩; dsimp only
    rw [hunion]
    exact (C.isSetMultilinear_polyAt (liftChild g₁)).mul
      (C.isSetMultilinear_polyAt (liftChild g₂)) hdisj
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- The root polynomial `C.poly` is canonically set-multilinear on `C.blocks C.root`. -/
theorem isSetMultilinear_poly [CommSemiring R] (C : SMCircuit R d t) :
    MvPolynomial.IsSetMultilinear Prod.fst (C.blocks C.root) C.poly :=
  C.isSetMultilinear_polyAt C.root

/-- Executable single-coefficient readout: evaluating `C` at `indicatorAssign (C.blocks i) α`
produces the exact coefficient of `blockMon (C.blocks i) α` in `C.polyAt i`. -/
theorem evalAt_indicator_eq_coeff [CommSemiring R] (C : SMCircuit R d t) (i : Fin C.size)
    (α : (b : C.blocks i) → Fin t) :
    C.evalAt (indicatorAssign (C.blocks i) α) i = (C.polyAt i).coeff (blockMon (C.blocks i) α) := by
  rw [← C.eval_polyAt]
  exact eval_indicator_of_isSetMultilinear (C.isSetMultilinear_polyAt i) α

/-- Special case `t = 1`: evaluating `C` at the all-ones vector gives the unique monomial
coefficient of `C.poly`. -/
theorem eval_allOnes_eq_coeff_t_one [CommSemiring R] (C : SMCircuit R d 1) :
    C.eval (fun _ _ => 1) = C.poly.coeff (blockMon (C.blocks C.root) (fun _ => 0)) := by
  rw [eval, ← C.eval_polyAt, ← eval_indicator_of_isSetMultilinear C.isSetMultilinear_poly]
  refine eval_congr_on_blocks C.isSetMultilinear_poly fun p hp => ?_
  have hp2 : p.2 = 0 := Subsingleton.elim _ _
  simp [indicatorAssign, hp, hp2]

/-- Over any commutative semiring, when `t = 1`, `C.poly = 0` iff `C.eval (fun _ _ => 1) = 0`. -/
theorem poly_eq_zero_iff_eval_allOnes_t_one [CommSemiring R] (C : SMCircuit R d 1) :
    C.poly = 0 ↔ C.eval (fun _ _ => 1) = 0 := by
  rw [eq_zero_iff_forall_coeff_blockMon C.isSetMultilinear_poly, eval_allOnes_eq_coeff_t_one]
  constructor
  · intro h; exact h _
  · intro h α
    have hα : α = fun _ => (0 : Fin 1) := funext fun _ => Subsingleton.elim _ _
    rwa [hα]

/-- Any size-1 syntactically set-multilinear circuit with root block count at least `2` computes
the zero polynomial. -/
theorem poly_eq_zero_of_size_one [CommSemiring R] (C : SMCircuit R d t)
    (hs : C.size = 1) (hd : 2 ≤ (C.blocks C.root).card) : C.poly = 0 := by
  have hroot : C.root.val = 0 := by omega
  have ht := C.typed C.root
  rw [poly, polyAt]
  split
  · rename_i j v c h
    rw [h] at ht; rw [ht, card_singleton] at hd; omega
  · rfl
  · rename_i g _ _; exact absurd g.isLt (by omega)
  · rename_i g₁ _ _; exact absurd g₁.isLt (by omega)
  · rename_i g₁ _ _; exact absurd g₁.isLt (by omega)

/-- Map every scalar constant of a gate through a function `f : R → S`. -/
@[expose] def mapGate {S : Type*} (f : R → S) {i : ℕ} : SMGate R d t i → SMGate S d t i
  | .var j v c => .var j v (f c)
  | .zero B => .zero B
  | .scale g c => .scale g (f c)
  | .add g₁ g₂ => .add g₁ g₂
  | .mul g₁ g₂ => .mul g₁ g₂

/-- Map every scalar constant of `C` through `f : R → S`, preserving size, blocks, root, and
depth. -/
@[expose] def mapConsts {S : Type*} (f : R → S) (C : SMCircuit R d t) : SMCircuit S d t where
  size := C.size
  gates i := mapGate f (C.gates i)
  blocks := C.blocks
  blocks_nonempty := C.blocks_nonempty
  typed i := by
    have ht := C.typed i
    cases h : C.gates i <;> rw [h] at ht <;> exact ht
  root := C.root

theorem depthAt_mapConsts {S : Type*} (f : R → S) (C : SMCircuit R d t) (i : Fin C.size) :
    (C.mapConsts f).depthAt i = C.depthAt i := by
  rw [depthAt_eq (C.mapConsts f) i, depthAt_eq C i]
  have hgate : (C.mapConsts f).gates i = mapGate f (C.gates i) := rfl
  rw [hgate]
  cases h : C.gates i with
  | var _ _ _ => rfl
  | zero _ => rfl
  | scale g _ => exact congrArg (· + 1) (C.depthAt_mapConsts f (liftChild g))
  | add g₁ g₂ =>
    exact congrArg (· + 1) (congrArg₂ max
      (C.depthAt_mapConsts f (liftChild g₁)) (C.depthAt_mapConsts f (liftChild g₂)))
  | mul g₁ g₂ =>
    exact congrArg (· + 1) (congrArg₂ max
      (C.depthAt_mapConsts f (liftChild g₁)) (C.depthAt_mapConsts f (liftChild g₂)))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

theorem polyAt_mapConsts {S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (C : SMCircuit R d t) (i : Fin C.size) :
    (C.mapConsts φ).polyAt i = MvPolynomial.map φ (C.polyAt i) := by
  rw [polyAt_eq (C.mapConsts φ) i, polyAt_eq C i]
  have hgate : (C.mapConsts φ).gates i = mapGate φ (C.gates i) := rfl
  rw [hgate]
  cases h : C.gates i with
  | var j v c => simp [mapGate]
  | zero _ => simp [mapGate]
  | scale g c =>
    dsimp only [mapGate]
    rw [map_mul, MvPolynomial.map_C]
    exact congrArg (MvPolynomial.C (φ c) * ·) (C.polyAt_mapConsts φ (liftChild g))
  | add g₁ g₂ =>
    dsimp only [mapGate]
    rw [map_add]
    exact congrArg₂ (· + ·)
      (C.polyAt_mapConsts φ (liftChild g₁)) (C.polyAt_mapConsts φ (liftChild g₂))
  | mul g₁ g₂ =>
    dsimp only [mapGate]
    rw [map_mul]
    exact congrArg₂ (· * ·)
      (C.polyAt_mapConsts φ (liftChild g₁)) (C.polyAt_mapConsts φ (liftChild g₂))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

theorem poly_mapConsts {S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (C : SMCircuit R d t) :
    (C.mapConsts φ).poly = MvPolynomial.map φ C.poly :=
  C.polyAt_mapConsts φ C.root

end SMCircuit

/-! ### Degree-zero constant folding (for arbitrary set-multilinear circuits over finite rings) -/

/-- Gate of a set-multilinear circuit that additionally allows empty-typed scalar `const` leaves
(and hence degree-zero multiplication gates). -/
inductive DegZeroGate (R : Type*) (d t i : ℕ) where
  /-- Scalar constant leaf `C c` of empty type `∅`. -/
  | const (coeff : R)
  /-- Variable leaf `coeff • X (blk, idx)` of type `{blk}`. -/
  | var (blk : Fin d) (idx : Fin t) (coeff : R)
  /-- Zero leaf of type `blocks` (possibly empty). -/
  | zero (blocks : Finset (Fin d))
  /-- Unary scalar multiplication. -/
  | scale (child : Fin i) (coeff : R)
  /-- Binary addition of equal-typed gates. -/
  | add (left right : Fin i)
  /-- Binary multiplication of disjoint-typed gates (possibly degree-zero). -/
  | mul (left right : Fin i)

/-- A syntactically set-multilinear circuit allowing empty-typed degree-zero gates, whose designated
root has nonempty block set. -/
structure DegZeroCircuit (R : Type*) (d t : ℕ) where
  /-- Number of gates. -/
  size : ℕ
  /-- Gate at topological index `i`. -/
  gates : (i : Fin size) → DegZeroGate R d t i.val
  /-- Explicit block-set annotation (empty allowed on non-root gates). -/
  blocks : Fin size → Finset (Fin d)
  /-- Syntactic set-multilinearity typing discipline. -/
  typed : ∀ i, match gates i with
    | .const _ => blocks i = ∅
    | .var j _ _ => blocks i = {j}
    | .zero B => blocks i = B
    | .scale g _ => blocks i = blocks (liftChild g)
    | .add g₁ g₂ =>
      blocks i = blocks (liftChild g₁) ∧ blocks (liftChild g₁) = blocks (liftChild g₂)
    | .mul g₁ g₂ =>
      Disjoint (blocks (liftChild g₁)) (blocks (liftChild g₂)) ∧
      blocks i = blocks (liftChild g₁) ∪ blocks (liftChild g₂)
  /-- Designated output gate. -/
  root : Fin size
  /-- The root computes a positive-degree (nonempty-block) polynomial. -/
  root_nonempty : (blocks root).Nonempty

namespace DegZeroCircuit

variable {R : Type*} {d t : ℕ}

/-- Formal polynomial at gate `i` of a `DegZeroCircuit`. -/
@[expose] noncomputable def polyAt [CommSemiring R] (C : DegZeroCircuit R d t) (i : Fin C.size) :
    MvPolynomial (Fin d × Fin t) R :=
  match C.gates i with
  | .const c => MvPolynomial.C c
  | .var j v c => MvPolynomial.C c * MvPolynomial.X (j, v)
  | .zero _ => 0
  | .scale g c => MvPolynomial.C c * C.polyAt (liftChild g)
  | .add g₁ g₂ => C.polyAt (liftChild g₁) + C.polyAt (liftChild g₂)
  | .mul g₁ g₂ => C.polyAt (liftChild g₁) * C.polyAt (liftChild g₂)
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Root polynomial of a `DegZeroCircuit`. -/
@[expose] noncomputable def poly [CommSemiring R] (C : DegZeroCircuit R d t) :
    MvPolynomial (Fin d × Fin t) R :=
  C.polyAt C.root

/-- Top-down recursive (unmemoized) scalar evaluation of empty-typed (degree-zero) gates
(`0` on nonempty-typed gates). -/
@[expose] def constVal [CommSemiring R] (C : DegZeroCircuit R d t) (i : Fin C.size) : R :=
  if C.blocks i = ∅ then
    match C.gates i with
    | .const c => c
    | .var _ _ _ => 0
    | .zero _ => 0
    | .scale g c => c * C.constVal (liftChild g)
    | .add g₁ g₂ => C.constVal (liftChild g₁) + C.constVal (liftChild g₂)
    | .mul g₁ g₂ => C.constVal (liftChild g₁) * C.constVal (liftChild g₂)
  else 0
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

theorem polyAt_eq [CommSemiring R] (C : DegZeroCircuit R d t) (i : Fin C.size) :
    C.polyAt i = match C.gates i with
      | .const c => MvPolynomial.C c
      | .var j v c => MvPolynomial.C c * MvPolynomial.X (j, v)
      | .zero _ => 0
      | .scale g c => MvPolynomial.C c * C.polyAt (liftChild g)
      | .add g₁ g₂ => C.polyAt (liftChild g₁) + C.polyAt (liftChild g₂)
      | .mul g₁ g₂ => C.polyAt (liftChild g₁) * C.polyAt (liftChild g₂) := by
  rw [polyAt]

theorem constVal_eq [CommSemiring R] (C : DegZeroCircuit R d t) (i : Fin C.size) :
    C.constVal i = if C.blocks i = ∅ then
      match C.gates i with
      | .const c => c
      | .var _ _ _ => 0
      | .zero _ => 0
      | .scale g c => c * C.constVal (liftChild g)
      | .add g₁ g₂ => C.constVal (liftChild g₁) + C.constVal (liftChild g₂)
      | .mul g₁ g₂ => C.constVal (liftChild g₁) * C.constVal (liftChild g₂)
    else 0 := by
  rw [constVal]

private theorem polyAt_eq_constVal [CommSemiring R] (C : DegZeroCircuit R d t) (i : Fin C.size)
    (he : C.blocks i = ∅) :
    C.polyAt i = MvPolynomial.C (C.constVal i) := by
  have ht := C.typed i
  rw [polyAt_eq, constVal_eq, ite_eq_left he]
  cases hg : C.gates i with
  | const c => rfl
  | var j _ _ =>
    rw [hg, he] at ht
    exact absurd ht.symm (Finset.singleton_nonempty j).ne_empty
  | zero _ => simp
  | scale g c =>
    rw [hg] at ht; dsimp only
    rw [C.polyAt_eq_constVal (liftChild g) (ht.symm.trans he), map_mul]
  | add g₁ g₂ =>
    rw [hg] at ht; rcases ht with ⟨h1, h2⟩; dsimp only
    rw [C.polyAt_eq_constVal (liftChild g₁) (h1.symm.trans he),
      C.polyAt_eq_constVal (liftChild g₂) (h2.symm.trans (h1.symm.trans he)), map_add]
  | mul g₁ g₂ =>
    rw [hg] at ht; rcases ht with ⟨_, hu⟩; dsimp only
    have h12 : C.blocks (liftChild g₁) = ∅ ∧ C.blocks (liftChild g₂) = ∅ :=
      Finset.union_eq_empty.mp (hu.symm.trans he)
    rw [C.polyAt_eq_constVal (liftChild g₁) h12.1,
      C.polyAt_eq_constVal (liftChild g₂) h12.2, map_mul]
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Size-preserving elimination of all empty-typed degree-zero gates into unary `scale` gates,
preserving exact gate count `size = C.size` and root block set. -/
@[expose] def foldDegZero [CommSemiring R] (C : DegZeroCircuit R d t) : SMCircuit R d t where
  size := C.size
  blocks i := if (C.blocks i).Nonempty then C.blocks i else C.blocks C.root
  blocks_nonempty i := by
    split_ifs with hne
    · exact hne
    · exact C.root_nonempty
  gates i :=
    if (C.blocks i).Nonempty then
      match C.gates i with
      | .const _ => .zero (C.blocks i)
      | .var j v c => .var j v c
      | .zero B => .zero B
      | .scale g c => .scale g c
      | .add g₁ g₂ => .add g₁ g₂
      | .mul g₁ g₂ =>
        if C.blocks (liftChild g₁) = ∅ then .scale g₂ (C.constVal (liftChild g₁))
        else if C.blocks (liftChild g₂) = ∅ then .scale g₁ (C.constVal (liftChild g₂))
        else .mul g₁ g₂
    else .zero (C.blocks C.root)
  typed i := by
    have ht := C.typed i
    by_cases hne : (C.blocks i).Nonempty
    · simp only [hne, ↓reduceIte]
      cases hg : C.gates i with
      | const _ => rfl
      | var _ _ _ => rw [hg] at ht; exact ht
      | zero _ => rw [hg] at ht; exact ht
      | scale g _ =>
        rw [hg] at ht; rw [ht] at hne ⊢; simp [hne]
      | add g₁ g₂ =>
        rw [hg] at ht; rcases ht with ⟨h1, h2⟩
        rw [h1] at hne ⊢
        have hne2 : (C.blocks (liftChild g₂)).Nonempty := h2 ▸ hne
        simp [hne2, h2]
      | mul g₁ g₂ =>
        rw [hg] at ht; rcases ht with ⟨hdisj, hu⟩; dsimp only
        split_ifs with he1 he2
        · have heq : C.blocks i = C.blocks (liftChild g₂) := by rw [hu, he1, empty_union]
          rw [heq] at hne ⊢; simp [hne]
        · have heq : C.blocks i = C.blocks (liftChild g₁) := by rw [hu, he2, union_empty]
          rw [heq] at hne ⊢; simp [hne]
        · have h1 := Finset.ne_empty_iff_nonempty.mp he1
          have h2 := Finset.ne_empty_iff_nonempty.mp he2
          simp only [h1, h2, ↓reduceIte]
          exact ⟨hdisj, hu⟩
    · simp [hne]
  root := C.root

private theorem polyAt_foldDegZero [CommSemiring R] (C : DegZeroCircuit R d t) (i : Fin C.size)
    (hne : (C.blocks i).Nonempty) :
    C.foldDegZero.polyAt i = C.polyAt i := by
  have ht := C.typed i
  have hgate : C.foldDegZero.gates i =
      match C.gates i with
      | .const _ => .zero (C.blocks i)
      | .var j v c => .var j v c
      | .zero B => .zero B
      | .scale g c => .scale g c
      | .add g₁ g₂ => .add g₁ g₂
      | .mul g₁ g₂ =>
        if C.blocks (liftChild g₁) = ∅ then .scale g₂ (C.constVal (liftChild g₁))
        else if C.blocks (liftChild g₂) = ∅ then .scale g₁ (C.constVal (liftChild g₂))
        else .mul g₁ g₂ := by
    change (if (C.blocks i).Nonempty then _ else _) = _
    exact ite_eq_left hne
  rw [SMCircuit.polyAt_eq C.foldDegZero i, polyAt_eq C i, hgate]
  cases hg : C.gates i with
  | const _ => rw [hg] at ht; rw [ht] at hne; exact absurd hne not_nonempty_empty
  | var _ _ _ => rfl
  | zero _ => rfl
  | scale g c =>
    rw [hg] at ht; dsimp only
    exact congrArg (MvPolynomial.C c * ·) (C.polyAt_foldDegZero (liftChild g) (ht ▸ hne))
  | add g₁ g₂ =>
    rw [hg] at ht; rcases ht with ⟨h1, h2⟩; dsimp only
    exact congrArg₂ (· + ·)
      (C.polyAt_foldDegZero (liftChild g₁) (h1 ▸ hne))
      (C.polyAt_foldDegZero (liftChild g₂) (h2 ▸ h1 ▸ hne))
  | mul g₁ g₂ =>
    rw [hg] at ht; rcases ht with ⟨_, hu⟩; dsimp only
    split_ifs with he1 he2
    · have hne2 : (C.blocks (liftChild g₂)).Nonempty := by rwa [hu, he1, empty_union] at hne
      rw [C.polyAt_eq_constVal (liftChild g₁) he1]
      exact congrArg (MvPolynomial.C _ * ·) (C.polyAt_foldDegZero (liftChild g₂) hne2)
    · have hne1 : (C.blocks (liftChild g₁)).Nonempty := by rwa [hu, he2, union_empty] at hne
      rw [C.polyAt_eq_constVal (liftChild g₂) he2, mul_comm]
      exact congrArg (MvPolynomial.C _ * ·) (C.polyAt_foldDegZero (liftChild g₁) hne1)
    · exact congrArg₂ (· * ·)
        (C.polyAt_foldDegZero (liftChild g₁) (Finset.ne_empty_iff_nonempty.mp he1))
        (C.polyAt_foldDegZero (liftChild g₂) (Finset.ne_empty_iff_nonempty.mp he2))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- Folding degree-zero gates preserves the root polynomial (exact size holds by definition;
root block set is preserved by `blocks_root_foldDegZero`). -/
theorem poly_foldDegZero [CommSemiring R] (C : DegZeroCircuit R d t) :
    C.foldDegZero.poly = C.poly :=
  C.polyAt_foldDegZero C.root C.root_nonempty

theorem blocks_root_foldDegZero [CommSemiring R] (C : DegZeroCircuit R d t) :
    C.foldDegZero.blocks C.foldDegZero.root = C.blocks C.root := by
  simp [foldDegZero, C.root_nonempty]

/-- Map constants of a `DegZeroCircuit` through a function `f : R → S`. -/
@[expose] def mapConsts {S : Type*} (f : R → S) (C : DegZeroCircuit R d t) :
    DegZeroCircuit S d t where
  size := C.size
  gates i := match C.gates i with
    | .const c => .const (f c)
    | .var j v c => .var j v (f c)
    | .zero B => .zero B
    | .scale g c => .scale g (f c)
    | .add g₁ g₂ => .add g₁ g₂
    | .mul g₁ g₂ => .mul g₁ g₂
  blocks := C.blocks
  typed i := by
    have ht := C.typed i
    cases h : C.gates i <;> rw [h] at ht <;> exact ht
  root := C.root
  root_nonempty := C.root_nonempty

private theorem polyAt_mapConsts {S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (C : DegZeroCircuit R d t) (i : Fin C.size) :
    (C.mapConsts φ).polyAt i = MvPolynomial.map φ (C.polyAt i) := by
  rw [polyAt_eq (C.mapConsts φ) i, polyAt_eq C i]
  have hgate : (C.mapConsts φ).gates i = match C.gates i with
    | .const c => .const (φ c)
    | .var j v c => .var j v (φ c)
    | .zero B => .zero B
    | .scale g c => .scale g (φ c)
    | .add g₁ g₂ => .add g₁ g₂
    | .mul g₁ g₂ => .mul g₁ g₂ := rfl
  rw [hgate]
  cases h : C.gates i with
  | const c => simp
  | var j v c => simp
  | zero _ => simp
  | scale g c =>
    dsimp only
    rw [map_mul, MvPolynomial.map_C]
    exact congrArg (MvPolynomial.C (φ c) * ·) (C.polyAt_mapConsts φ (liftChild g))
  | add g₁ g₂ =>
    dsimp only
    rw [map_add]
    exact congrArg₂ (· + ·)
      (C.polyAt_mapConsts φ (liftChild g₁)) (C.polyAt_mapConsts φ (liftChild g₂))
  | mul g₁ g₂ =>
    dsimp only
    rw [map_mul]
    exact congrArg₂ (· * ·)
      (C.polyAt_mapConsts φ (liftChild g₁)) (C.polyAt_mapConsts φ (liftChild g₂))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

theorem poly_mapConsts {S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (C : DegZeroCircuit R d t) :
    (C.mapConsts φ).poly = MvPolynomial.map φ C.poly :=
  C.polyAt_mapConsts φ C.root

end DegZeroCircuit

end Cslib.Circuits.Arithmetic.SetMultilinearPIT
