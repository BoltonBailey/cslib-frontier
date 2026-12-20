/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear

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
    Function.Injective (blockMon (t := t) S) := fun _ _ h =>
  funext fun b => congrArg (fun p => p.val.2)
    (congrFun (MvPolynomial.blockMonomial_injective (Prod.fst : Fin d × Fin t → Fin d) S h) b)

theorem blockChoice_eq_ofAssign {d t : ℕ} {S : Finset (Fin d)}
    (x : MvPolynomial.BlockChoice (Prod.fst : Fin d × Fin t → Fin d) S) :
    x = blockChoiceOfAssign S (fun b => let ⟨⟨_, v⟩, _⟩ := x b; v) :=
  funext fun b => Subtype.ext (Prod.ext (x b).property rfl)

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
  have heval_mon (β : (b : S) → Fin t) :
      ∏ p ∈ (blockMon S β).support, indicatorAssign (R := R) S α p.1 p.2 ^ blockMon S β p =
        if β = α then 1 else 0 := by
    change (blockMon S β).prod (fun p e => indicatorAssign (R := R) S α p.1 p.2 ^ e) = _
    rw [← one_mul ((blockMon S β).prod _), ← MvPolynomial.eval_monomial, blockMon,
      MvPolynomial.blockMonomial, MvPolynomial.monomial_sum_one, map_prod]
    simp only [blockChoiceOfAssign, MvPolynomial.eval_monomial, one_mul]
    by_cases hba : β = α
    · subst hba
      simp [indicatorAssign]
    · obtain ⟨b, hb⟩ := Function.ne_iff.mp hba
      rw [ite_eq_right hba]
      exact Finset.prod_eq_zero (mem_univ b) (by simp [indicatorAssign, b.property, hb])
  rw [MvPolynomial.eval_eq]
  trans ∑ m ∈ f.support, if m = blockMon S α then f.coeff m else 0
  · refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨x, rfl⟩ := hf m hm
    rw [blockChoice_eq_ofAssign x]
    set β : (b : S) → Fin t := fun b => let ⟨⟨_, v⟩, _⟩ := x b; v
    change f.coeff (blockMon S β) *
        ∏ p ∈ (blockMon S β).support, indicatorAssign (R := R) S α p.1 p.2 ^ blockMon S β p =
      if blockMon S β = blockMon S α then f.coeff (blockMon S β) else 0
    simp [heval_mon, (blockMon_injective S).eq_iff]
  · rw [Finset.sum_ite_eq', ite_eq_left_iff]
    exact fun h => (MvPolynomial.notMem_support_iff.mp h).symm

/-- Two evaluation maps agreeing on all blocks of `S` give the same value on a set-multilinear
polynomial on `S`. -/
theorem eval_congr_on_blocks {R : Type*} [CommSemiring R] {d t : ℕ}
    {S : Finset (Fin d)} {f : MvPolynomial (Fin d × Fin t) R}
    (hf : MvPolynomial.IsSetMultilinear Prod.fst S f)
    {x y : Fin d × Fin t → R} (hxy : ∀ p, p.1 ∈ S → x p = y p) :
    MvPolynomial.eval x f = MvPolynomial.eval y f := by
  simp only [MvPolynomial.eval_eq]
  exact Finset.sum_congr rfl fun m hm => congrArg _ <| Finsupp.prod_congr fun p hp => by
    rw [hxy p (by_contra fun h => Finsupp.mem_support_iff.1 hp (hf.apply_eq_zero hm h))]

/-- A set-multilinear polynomial on `S` is `0` iff all its `blockMon S α` coefficients vanish. -/
theorem eq_zero_iff_forall_coeff_blockMon {R : Type*} [CommSemiring R] {d t : ℕ}
    {S : Finset (Fin d)} {f : MvPolynomial (Fin d × Fin t) R}
    (hf : MvPolynomial.IsSetMultilinear Prod.fst S f) :
    f = 0 ↔ ∀ α : (b : S) → Fin t, f.coeff (blockMon S α) = 0 :=
  ⟨fun h _ => by simp [h], fun h => MvPolynomial.ext _ _ fun m => by
    by_cases hm : m ∈ f.support
    · obtain ⟨x, rfl⟩ := hf m hm
      rw [blockChoice_eq_ofAssign x, AddMonoidAlgebra.coeff_zero]
      exact h _
    · simp [MvPolynomial.notMem_support_iff.mp hm]⟩

/-- Splitting `blockMon (S ∪ T) α` into `blockMon S` plus `blockMon T` on disjoint sets. -/
theorem blockMon_union {d t : ℕ} {S T : Finset (Fin d)} (hST : Disjoint S T)
    (α : (b : (S ∪ T : Finset (Fin d))) → Fin t) :
    blockMon (S ∪ T) α =
      blockMon S (fun b => α ⟨b.val, mem_union_left T b.property⟩) +
      blockMon T (fun b => α ⟨b.val, mem_union_right S b.property⟩) := by
  ext p
  simp only [add_apply, blockMon, MvPolynomial.blockMonomial_apply, blockChoiceOfAssign]
  by_cases hS : p.1 ∈ S
  · simp only [hS, disjoint_left.mp hST hS, mem_union, or_false, ↓reduceDIte, add_zero]
    rfl
  · by_cases hT : p.1 ∈ T
    · simp only [hS, hT, mem_union, false_or, ↓reduceDIte, zero_add]
      rfl
    · simp [hS, hT]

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
  rw [← eval_indicator_of_isSetMultilinear (hf.mul hg hST), map_mul,
    ← eval_indicator_of_isSetMultilinear hf, ← eval_indicator_of_isSetMultilinear hg]
  exact congrArg₂ (· * ·)
    (eval_congr_on_blocks hf fun p hp => by simp [indicatorAssign, hp, mem_union_left T hp])
    (eval_congr_on_blocks hg fun p hp => by simp [indicatorAssign, hp, mem_union_right S hp])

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
  · obtain ⟨x, rfl⟩ := (hf.mul hg hST) m hm
    rw [blockChoice_eq_ofAssign x]
    exact Or.inr ⟨_, _, coeff_mul_blockMon_disjoint hST hf hg _⟩
  · exact Or.inl (MvPolynomial.notMem_support_iff.mp hm)

/-- Canonical bijection between `Fin d → Fin t` and assignments on `Finset.univ : Finset (Fin d)`.
-/
@[expose] noncomputable def fullBlockMon {d t : ℕ} (α : Fin d → Fin t) :
    (Fin d × Fin t) →₀ ℕ :=
  blockMon Finset.univ (fun b => α b.val)

theorem fullBlockMon_injective {d t : ℕ} :
    Function.Injective (fullBlockMon (d := d) (t := t)) := fun _ _ h =>
  funext fun b => congrFun (blockMon_injective (t := t) Finset.univ h) ⟨b, mem_univ b⟩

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
  cases C.gates i with
  | var _ _ _ | zero _ => exact Nat.zero_le _
  | scale g _ => exact Nat.succ_le_of_lt ((C.depthAt_le_val (liftChild g)).trans_lt g.isLt)
  | add g₁ g₂ | mul g₁ g₂ =>
    exact Nat.succ_le_of_lt (max_lt
      ((C.depthAt_le_val (liftChild g₁)).trans_lt g₁.isLt)
      ((C.depthAt_le_val (liftChild g₂)).trans_lt g₂.isLt))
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
  cases C.gates i with
  | var _ _ _ | zero _ => simp
  | scale g _ => simp [C.eval_polyAt x (liftChild g)]
  | add g₁ g₂ | mul g₁ g₂ => simp [C.eval_polyAt x (liftChild g₁), C.eval_polyAt x (liftChild g₂)]
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

/-- **Bridge to canonical `MvPolynomial.IsSetMultilinear`.** Every gate `i` of `C` computes a
polynomial that is set-multilinear on `C.blocks i` under `Prod.fst`. -/
theorem isSetMultilinear_polyAt [CommSemiring R] (C : SMCircuit R d t) (i : Fin C.size) :
    MvPolynomial.IsSetMultilinear Prod.fst (C.blocks i) (C.polyAt i) := by
  have ht := C.typed i
  rw [polyAt_eq]
  generalize C.gates i = g at ht ⊢
  cases g with
  | var j v c =>
    simpa only [ht, MvPolynomial.C_mul'] using
      (MvPolynomial.isSetMultilinear_X Prod.fst (j, v)).smul c
  | zero _ => exact MvPolynomial.IsSetMultilinear.zero
  | scale g c =>
    simpa only [ht, MvPolynomial.C_mul'] using (C.isSetMultilinear_polyAt (liftChild g)).smul c
  | add g₁ g₂ =>
    exact ht.1 ▸ (C.isSetMultilinear_polyAt (liftChild g₁)).add
      (ht.2 ▸ C.isSetMultilinear_polyAt (liftChild g₂))
  | mul g₁ g₂ =>
    exact ht.2 ▸ (C.isSetMultilinear_polyAt (liftChild g₁)).mul
      (C.isSetMultilinear_polyAt (liftChild g₂)) ht.1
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
    C.evalAt (indicatorAssign (C.blocks i) α) i = (C.polyAt i).coeff (blockMon (C.blocks i) α) :=
  (C.eval_polyAt _ i).symm.trans
    (eval_indicator_of_isSetMultilinear (C.isSetMultilinear_polyAt i) α)

/-- Special case `t = 1`: evaluating `C` at the all-ones vector gives the unique monomial
coefficient of `C.poly`. -/
theorem eval_allOnes_eq_coeff_t_one [CommSemiring R] (C : SMCircuit R d 1) :
    C.eval (fun _ _ => 1) = C.poly.coeff (blockMon (C.blocks C.root) (fun _ => 0)) := by
  rw [eval, ← C.eval_polyAt, ← eval_indicator_of_isSetMultilinear C.isSetMultilinear_poly]
  exact eval_congr_on_blocks C.isSetMultilinear_poly fun p hp => by
    simp [indicatorAssign, hp, Subsingleton.elim p.2 0]

/-- Over any commutative semiring, when `t = 1`, `C.poly = 0` iff `C.eval (fun _ _ => 1) = 0`. -/
theorem poly_eq_zero_iff_eval_allOnes_t_one [CommSemiring R] (C : SMCircuit R d 1) :
    C.poly = 0 ↔ C.eval (fun _ _ => 1) = 0 := by
  rw [eq_zero_iff_forall_coeff_blockMon C.isSetMultilinear_poly, eval_allOnes_eq_coeff_t_one]
  exact ⟨fun h => h _, fun h α => Subsingleton.elim α (fun _ => 0) ▸ h⟩

/-- Any size-1 syntactically set-multilinear circuit with root block count at least `2` computes
the zero polynomial. -/
theorem poly_eq_zero_of_size_one [CommSemiring R] (C : SMCircuit R d t)
    (hs : C.size = 1) (hd : 2 ≤ (C.blocks C.root).card) : C.poly = 0 := by
  have hroot : C.root.val = 0 := by omega
  have ht := C.typed C.root
  rw [poly, polyAt_eq]
  generalize C.gates C.root = g at ht ⊢
  cases g with
  | var _ _ _ => simp only [ht, card_singleton] at hd; omega
  | zero _ => rfl
  | scale g _ => exact absurd g.isLt (by omega)
  | add g₁ _ | mul g₁ _ => exact absurd g₁.isLt (by omega)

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
  rw [depthAt_eq (C.mapConsts f) i, depthAt_eq C i,
    show (C.mapConsts f).gates i = mapGate f (C.gates i) from rfl]
  cases C.gates i with
  | var _ _ _ | zero _ => rfl
  | scale g _ => exact congrArg (· + 1) (C.depthAt_mapConsts f (liftChild g))
  | add g₁ g₂ | mul g₁ g₂ =>
    exact congrArg (· + 1) (congrArg₂ max
      (C.depthAt_mapConsts f (liftChild g₁)) (C.depthAt_mapConsts f (liftChild g₂)))
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

theorem polyAt_mapConsts {S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (C : SMCircuit R d t) (i : Fin C.size) :
    (C.mapConsts φ).polyAt i = MvPolynomial.map φ (C.polyAt i) := by
  rw [polyAt_eq (C.mapConsts φ) i, polyAt_eq C i,
    show (C.mapConsts φ).gates i = mapGate φ (C.gates i) from rfl]
  cases C.gates i with
  | var _ _ _ | zero _ => simp [mapGate]
  | scale g _ =>
    simp only [mapGate, map_mul, MvPolynomial.map_C]
    exact C.polyAt_mapConsts φ (liftChild g) ▸ rfl
  | add g₁ g₂ =>
    simp only [mapGate, map_add]
    exact C.polyAt_mapConsts φ (liftChild g₁) ▸ C.polyAt_mapConsts φ (liftChild g₂) ▸ rfl
  | mul g₁ g₂ =>
    simp only [mapGate, map_mul]
    exact C.polyAt_mapConsts φ (liftChild g₁) ▸ C.polyAt_mapConsts φ (liftChild g₂) ▸ rfl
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
  generalize C.gates i = g at ht ⊢
  cases g with
  | const _ => rfl
  | var j _ _ => exact absurd (he ▸ ht).symm (Finset.singleton_nonempty j).ne_empty
  | zero _ => simp
  | scale g _ => simp [C.polyAt_eq_constVal (liftChild g) (ht.symm.trans he)]
  | add g₁ g₂ =>
    simp [C.polyAt_eq_constVal (liftChild g₁) (ht.1.symm.trans he),
      C.polyAt_eq_constVal (liftChild g₂) (ht.2.symm.trans (ht.1.symm.trans he))]
  | mul g₁ g₂ =>
    have h12 := Finset.union_eq_empty.mp (ht.2.symm.trans he)
    simp [C.polyAt_eq_constVal (liftChild g₁) h12.1, C.polyAt_eq_constVal (liftChild g₂) h12.2]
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
  rw [SMCircuit.polyAt_eq C.foldDegZero i, polyAt_eq C i]
  generalize hg : C.gates i = g at ht ⊢
  cases g with
  | const _ => exact absurd (ht ▸ hne) Finset.not_nonempty_empty
  | var _ _ _ | zero _ => simp [foldDegZero, hne, hg]
  | scale g c =>
    rw [show C.foldDegZero.gates i = .scale g c by simp [foldDegZero, hne, hg]]
    exact congrArg (MvPolynomial.C c * ·) (C.polyAt_foldDegZero (liftChild g) (ht ▸ hne))
  | add g₁ g₂ =>
    rw [show C.foldDegZero.gates i = .add g₁ g₂ by simp [foldDegZero, hne, hg]]
    exact congrArg₂ (· + ·) (C.polyAt_foldDegZero (liftChild g₁) (ht.1 ▸ hne))
      (C.polyAt_foldDegZero (liftChild g₂) (ht.2 ▸ ht.1 ▸ hne))
  | mul g₁ g₂ =>
    by_cases he1 : C.blocks (liftChild g₁) = ∅
    · rw [show C.foldDegZero.gates i = .scale g₂ (C.constVal (liftChild g₁)) by
        simp [foldDegZero, hne, hg, he1]]
      exact congrArg₂ (· * ·) (C.polyAt_eq_constVal (liftChild g₁) he1).symm
        (C.polyAt_foldDegZero (liftChild g₂) (by rwa [ht.2, he1, empty_union] at hne))
    · by_cases he2 : C.blocks (liftChild g₂) = ∅
      · rw [show C.foldDegZero.gates i = .scale g₁ (C.constVal (liftChild g₂)) by
          simp [foldDegZero, hne, hg, he1, he2]]
        exact (mul_comm _ _).trans <| congrArg₂ (· * ·)
          (C.polyAt_foldDegZero (liftChild g₁) (by rwa [ht.2, he2, union_empty] at hne))
          (C.polyAt_eq_constVal (liftChild g₂) he2).symm
      · rw [show C.foldDegZero.gates i = .mul g₁ g₂ by simp [foldDegZero, hne, hg, he1, he2]]
        exact congrArg₂ (· * ·)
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
  cases h : C.gates i with
  | const _ | var _ _ _ | zero _ => simp [mapConsts, h]
  | scale g c =>
    simp only [show (C.mapConsts φ).gates i = .scale g (φ c) by simp [mapConsts, h],
      map_mul, MvPolynomial.map_C]
    exact C.polyAt_mapConsts φ (liftChild g) ▸ rfl
  | add g₁ g₂ =>
    simp only [show (C.mapConsts φ).gates i = .add g₁ g₂ by simp [mapConsts, h], map_add]
    exact C.polyAt_mapConsts φ (liftChild g₁) ▸ C.polyAt_mapConsts φ (liftChild g₂) ▸ rfl
  | mul g₁ g₂ =>
    simp only [show (C.mapConsts φ).gates i = .mul g₁ g₂ by simp [mapConsts, h], map_mul]
    exact C.polyAt_mapConsts φ (liftChild g₁) ▸ C.polyAt_mapConsts φ (liftChild g₂) ▸ rfl
termination_by i.val
decreasing_by all_goals first | exact g.isLt | exact g₁.isLt | exact g₂.isLt

theorem poly_mapConsts {S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (C : DegZeroCircuit R d t) :
    (C.mapConsts φ).poly = MvPolynomial.map φ C.poly :=
  C.polyAt_mapConsts φ C.root

end DegZeroCircuit

end Cslib.Circuits.Arithmetic.SetMultilinearPIT
