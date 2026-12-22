/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import Mathlib.Order.WithBot

/-!
# Real-Triangle DAG Protocols and Halfspace Semantic Interpolation

Connects monotone ordered-value circuits (`MonRealDAG`), DAG-like real communication protocols
(`TriangleDagProtocol`), and real-halfspace semantic interpolation:

1. **Exact `TriangleDagProtocol ↔ MonRealDAG` equivalence:** every `MonRealDAG m V` over
   `[LinearOrder V]` separating `A` from `B` compiles to a `TriangleDagProtocol` with exact
   inner-node count `D.binCount` (`exists_triangleDagProtocol_of_monRealDAG`), and conversely every
   `k`-inner-node `TriangleDagProtocol` solving `ExceedsAt` on `A × B` compiles to a separating
   `MonRealDAG m (WithBot (WithTop V))` with `D.binCount ≤ k`
   (`TriangleDagProtocol.exists_monRealDAG`) [Sokolov2017],
   [Hrubeš and Pudlák][HrubesPudlak2018],
   [Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (where the
   triangle-DAG equivalence is stated without proof).
2. **Real-halfspace semantic interpolation:**
   `exists_monRealDAG_of_realTriangle_semanticRefutation` generalizes semantic interpolation
   [Krajíček][Krajicek1997], [Pudlák][Pudlak1997],
   [Filmus, Hrubeš, and Lauria][FilmusHrubesLauria2016]
   from integer linear inequalities to arbitrary `[LinearOrder V]` complement-triangle proof lines
   (pairing with
   `Cslib.Logic.PL.CuttingPlanes.IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport` in
   `CslibFrontier/Logics/Propositional/CuttingPlanes/SemanticLowerBound.lean` and
   `Cslib.Logic.PL.StabbingPlanes.exists_realProtocol_exceedsAt_of_stabbingPlanes` in
   `CslibFrontier/Logics/Propositional/StabbingPlanes/LowerBounds.lean`).

## Main definitions

* `Cslib.Circuits.Fusion.RealTriangle`, `Cslib.Circuits.Fusion.RealTriangle.mem`,
  `Cslib.Circuits.Fusion.RealTriangle.fiber`: ordered comparison triangles and complementary fibers.
* `Cslib.Circuits.Fusion.TriangleDagProtocol`,
  `Cslib.Circuits.Fusion.TriangleDagProtocol.liftChild`,
  `Cslib.Circuits.Fusion.TriangleDagProtocol.nodeMem`,
  `Cslib.Circuits.Fusion.TriangleDagProtocol.Solves`: acyclic Triangle-DAG real communication
  protocols.

## Main results

* `Cslib.Circuits.Fusion.RealTriangle.not_mem_iff_mem_fiber`: fiber characterization of triangle
  complement membership over `[LinearOrder V]`.
* `Cslib.Circuits.Fusion.exists_triangleDagProtocol_of_monRealDAG`,
  `Cslib.Circuits.Fusion.TriangleDagProtocol.exists_monRealDAG`: exact zero-loss equivalence between
  `TriangleDagProtocol` inner-node count and `MonRealDAG.binCount`.
* `Cslib.Circuits.Fusion.exists_monRealDAG_of_realTriangle_semanticRefutation`: general
  real-halfspace semantic refutation interpolation into `MonRealDAG`.

## References

* [Y. Filmus, P. Hrubeš, and M. Lauria, *Semantic Versus Syntactic Cutting
  Planes*][FilmusHrubesLauria2016]
* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from Resolution*,
  Section 3.1, pp. 6–7][GargGoosKamathSokolov2020]
* [P. Hrubeš and P. Pudlák, *A Note on Monotone Real Circuits*][HrubesPudlak2018]
* [J. Krajíček, *Interpolation Theorems, Lower Bounds for Proof Systems, and Independence Results
  for Bounded Arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower Bounds for Resolution and Cutting Plane Proofs and Monotone
  Computations*][Pudlak1997]
* [D. Sokolov, *Dag-Like Communication and Its Applications*][Sokolov2017]
-/

public section

namespace Cslib.Circuits.Fusion

open Finset Cslib.Communication Cslib.Logic.PL

/-! ### Part 1: Real Triangles and `TriangleDagProtocol ↔ MonRealDAG` Equivalence -/

/-- Ordered comparison triangle between `X` and `Y` over a preorder `V`: Alice evaluates
`alice : X → V` and Bob evaluates `bob : Y → V`. -/
structure RealTriangle (X Y V : Type*) [Preorder V] where
  /-- Alice's local valuation on `X`. -/
  alice : X → V
  /-- Bob's local valuation on `Y`. -/
  bob : Y → V

/-- Strict comparison triangle membership `T.bob y < T.alice x` [Sokolov2017],
[Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020]. -/
@[expose] def RealTriangle.mem {X Y V : Type*} [Preorder V]
    (T : RealTriangle X Y V) (x : X) (y : Y) : Prop :=
  T.bob y < T.alice x

/-- Complementary upper-level fiber `{y : Y | T.alice x ≤ T.bob y}` at `x : X`. -/
@[expose] def RealTriangle.fiber {X Y V : Type*} [Preorder V]
    (T : RealTriangle X Y V) (x : X) : Set Y :=
  {y | T.alice x ≤ T.bob y}

/-- Over a linear order, `y` lies outside `T.mem x` if and only if `y ∈ T.fiber x`. -/
@[simp] theorem RealTriangle.not_mem_iff_mem_fiber {X Y V : Type*} [LinearOrder V]
    (T : RealTriangle X Y V) (x : X) (y : Y) :
    ¬ T.mem x y ↔ y ∈ T.fiber x :=
  not_lt

/-- Acyclic **Triangle-DAG real communication protocol** with `k` inner nodes and leaf answers in
`O` over `[LinearOrder V]` [Sokolov2017], [Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (stated there
without proof). Inner nodes are indexed
`0, ..., k - 1` so children in `Option (Fin j ⊕ O)` point strictly earlier (`none` denotes the
empty triangle, handling constant wires and `m = 0` or `k = 0` uniformly without dummy leaves).
Unlike `Cslib.Communication.Lifting.TriangleDag` (which counts total nodes `s` over `ℤ` on all of
`X × Y`), `TriangleDagProtocol` separates the `k` inner nodes from `O`-indexed leaves over an
arbitrary `[LinearOrder V]` and subsets `A × B`, matching `MonRealDAG.binCount` with zero constant
loss. -/
structure TriangleDagProtocol (X Y O V : Type*) [LinearOrder V] (k : ℕ) where
  /-- Strict-comparison triangle at each inner node `j : Fin k`. -/
  innerTri : Fin k → RealTriangle X Y V
  /-- Strict-comparison triangle at each leaf `o : O`. -/
  leafTri : O → RealTriangle X Y V
  /-- Left child of inner node `j` (`none` for the empty triangle). -/
  leftChild : (j : Fin k) → Option (Fin j ⊕ O)
  /-- Right child of inner node `j` (`none` for the empty triangle). -/
  rightChild : (j : Fin k) → Option (Fin j ⊕ O)
  /-- Root node of the protocol (`none` for the empty triangle). -/
  root : Option (Fin k ⊕ O)

/-- Embed a child reference at inner node `j : Fin k` into the global node space
`Option (Fin k ⊕ O)`. -/
@[expose] def TriangleDagProtocol.liftChild {O : Type*} {k : ℕ} (j : Fin k) :
    Option (Fin j ⊕ O) → Option (Fin k ⊕ O) :=
  Option.map (Sum.map (Fin.castLE j.isLt.le) id)

/-- Membership in a `TriangleDagProtocol` node (`False` at `none`). -/
@[expose] def TriangleDagProtocol.nodeMem {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) : Option (Fin k ⊕ O) → X → Y → Prop
  | none, _, _ => False
  | some (.inl j), x, y => (P.innerTri j).mem x y
  | some (.inr o), x, y => (P.leafTri o).mem x y

/-- `P` solves search relation `R` on `A × B` when the root covers `A × B`, each inner node's
triangle is covered on `A × B` by the union of its two children, and each leaf's triangle is
`R`-sound on `A × B`. -/
structure TriangleDagProtocol.Solves {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) (R : X → Y → O → Prop)
    (A : Set X) (B : Set Y) : Prop where
  /-- The root triangle covers all of `A × B`. -/
  root_covers : ∀ x ∈ A, ∀ y ∈ B, P.nodeMem P.root x y
  /-- Every inner node is covered on `A × B` by its two earlier children. -/
  step_covers : ∀ (j : Fin k), ∀ x ∈ A, ∀ y ∈ B,
    (P.innerTri j).mem x y →
      P.nodeMem (TriangleDagProtocol.liftChild j (P.leftChild j)) x y ∨
        P.nodeMem (TriangleDagProtocol.liftChild j (P.rightChild j)) x y
  /-- Every leaf triangle is `R`-monochromatic on `A × B`. -/
  leaf_sound : ∀ (o : O), ∀ x ∈ A, ∀ y ∈ B, (P.leafTri o).mem x y → R x y o

private def binWires {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) : List (Fin D.size) :=
  (List.finRange D.size).filter fun t => (D.gates t).isBin

private theorem length_binWires {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) :
    (binWires D).length = D.binCount := by
  rw [binWires, CuttingPlanes.MonRealDAG.binCount, List.countP_eq_length_filter]

private theorem mem_binWires_iff {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (t : Fin D.size) :
    t ∈ binWires D ↔ (D.gates t).isBin = true := by
  simp only [binWires, List.mem_filter, List.mem_finRange, true_and]

private theorem pairwise_lt_binWires {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) :
    (binWires D).Pairwise (· < ·) :=
  List.pairwise_lt_finRange D.size |>.filter _

private theorem binWires_lt_iff {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (i j : Fin (binWires D).length) :
    (binWires D)[i.val] < (binWires D)[j.val] ↔ i < j :=
  StrictMono.lt_iff_lt (f := fun k : Fin (binWires D).length => (binWires D)[k.val])
    fun _ _ h => List.pairwise_iff_getElem.mp (pairwise_lt_binWires D) _ _ _ _ h

private def wireTargetAux {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) [DecidableEq (Fin D.size)]
    (t : ℕ) (ht : t < D.size) : Option (Fin (binWires D).length ⊕ Fin m) :=
  match hg : D.gates ⟨t, ht⟩ with
  | .const _ => none
  | .var e _ _ _ => some (.inr e)
  | .unary i _ _ => wireTargetAux D i.val (Nat.lt_trans i.isLt ht)
  | .bin _ _ _ _ =>
      have hmem : (⟨t, ht⟩ : Fin D.size) ∈ binWires D :=
        (mem_binWires_iff D ⟨t, ht⟩).mpr (by simp only [hg, CuttingPlanes.MonRealGate.isBin])
      some (.inl ⟨(binWires D).idxOf ⟨t, ht⟩, List.idxOf_lt_length_of_mem hmem⟩)
termination_by t
decreasing_by exact i.isLt

private theorem wireTargetAux_inl_le {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) :
    ∀ (t : ℕ) (ht : t < D.size) (idx : Fin (binWires D).length),
      wireTargetAux D t ht = some (.inl idx) → ((binWires D)[idx.val]).val ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht idx heq
    rw [wireTargetAux] at heq
    split at heq
    · cases heq
    · cases heq
    · rename_i i _ _ _
      exact (ih i.val i.isLt _ idx heq).trans i.isLt.le
    · rename_i _ _ _ _ hg
      have hmem : (⟨t, ht⟩ : Fin D.size) ∈ binWires D :=
        (mem_binWires_iff D ⟨t, ht⟩).mpr (by simp only [hg, CuttingPlanes.MonRealGate.isBin])
      have hidx : (⟨(binWires D).idxOf ⟨t, ht⟩, List.idxOf_lt_length_of_mem hmem⟩ :
          Fin (binWires D).length) = idx := by
        simpa only [Option.some.injEq, Sum.inl.injEq] using heq
      rw [← hidx, List.getElem_idxOf]

private def narrowWireTarget {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length)
    (t : ℕ) (ht : t < ((binWires D)[kIdx.val]).val) :
    Option (Fin kIdx.val ⊕ Fin m) :=
  match h : wireTargetAux D t (Nat.lt_trans ht ((binWires D)[kIdx.val]).isLt) with
  | none => none
  | some (.inr e) => some (.inr e)
  | some (.inl idx) =>
      have hle : ((binWires D)[idx.val]).val ≤ t :=
        wireTargetAux_inl_le D t (Nat.lt_trans ht ((binWires D)[kIdx.val]).isLt) idx h
      have hltFin : (binWires D)[idx.val] < (binWires D)[kIdx.val] :=
        Nat.lt_of_le_of_lt hle ht
      have hltIdx : idx < kIdx := (binWires_lt_iff D idx kIdx).mp hltFin
      some (.inl ⟨idx.val, hltIdx⟩)

private theorem liftChild_narrowWireTarget {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length)
    (t : ℕ) (ht : t < ((binWires D)[kIdx.val]).val) :
    TriangleDagProtocol.liftChild kIdx (narrowWireTarget D kIdx t ht) =
      wireTargetAux D t (Nat.lt_trans ht ((binWires D)[kIdx.val]).isLt) := by
  unfold narrowWireTarget
  split <;> exact Eq.symm (by assumption)

private def gateLeftChild {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length) :
    CuttingPlanes.MonRealGate m V ((binWires D)[kIdx.val]).val →
      Option (Fin kIdx.val ⊕ Fin m)
  | .bin i _ _ _ => narrowWireTarget D kIdx i.val i.isLt
  | _ => none

private def gateRightChild {m : ℕ} {V : Type*} [Preorder V]
    (D : CuttingPlanes.MonRealDAG m V) (kIdx : Fin (binWires D).length) :
    CuttingPlanes.MonRealGate m V ((binWires D)[kIdx.val]).val →
      Option (Fin kIdx.val ⊕ Fin m)
  | .bin _ j _ _ => narrowWireTarget D kIdx j.val j.isLt
  | _ => none

private theorem leafTri_mem_exceedsAt_iff {m : ℕ} {V : Type*} [Preorder V]
    {v₀ v₁ : V} (hv : v₀ < v₁) (e : Fin m) (x y : BitString m) :
    ({ alice := fun z => if z e then v₁ else v₀
       bob := fun z => if z e then v₁ else v₀ } :
      RealTriangle (BitString m) (BitString m) V).mem x y ↔ ExceedsAt x y e := by
  dsimp only [RealTriangle.mem, ExceedsAt]
  cases hx : x e <;> cases hy : y e <;> simp [hv, hv.not_gt]

/-- **Forward `MonRealDAG → TriangleDagProtocol` equivalence** (`innerNodes = D.binCount`)
[Sokolov2017], [Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (stated there
without proof): every `MonRealDAG m V` over `[LinearOrder V]` strictly separating `A` from `B`
compiles to a `TriangleDagProtocol` solving `ExceedsAt` on `A × B` with exact inner-node count
`D.binCount`. -/
theorem exists_triangleDagProtocol_of_monRealDAG {m : ℕ} {V : Type*} [LinearOrder V]
    {A B : Set (BitString m)} (D : CuttingPlanes.MonRealDAG m V)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, D.eval y < D.eval x) :
    ∃ P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V D.binCount,
      P.Solves ExceedsAt A B := by
  classical
  by_cases hAB : A.Nonempty ∧ B.Nonempty
  · obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hAB
    have hvlt : D.eval y₀ < D.eval x₀ := hsep x₀ hx₀ y₀ hy₀
    let P₀ : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V (binWires D).length :=
      { innerTri := fun kIdx =>
          let w := (binWires D)[kIdx.val]
          ⟨fun x => D.evalWire x w, fun y => D.evalWire y w⟩
        leafTri := fun e =>
          ⟨fun x => if x e then D.eval x₀ else D.eval y₀,
           fun y => if y e then D.eval x₀ else D.eval y₀⟩
        leftChild := fun kIdx => gateLeftChild D kIdx (D.gates (binWires D)[kIdx.val])
        rightChild := fun kIdx => gateRightChild D kIdx (D.gates (binWires D)[kIdx.val])
        root := wireTargetAux D (D.size - 1) (Nat.sub_lt D.hPos Nat.zero_lt_one) }
    have hwire : ∀ (t : ℕ) (ht : t < D.size) (x y : BitString m),
        D.evalWire y ⟨t, ht⟩ < D.evalWire x ⟨t, ht⟩ →
          P₀.nodeMem (wireTargetAux D t ht) x y := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ht x y hlt
        rw [wireTargetAux.eq_1]
        split
        · rename_i c hg
          rw [D.evalWire_const y _ c hg, D.evalWire_const x _ c hg] at hlt
          exact absurd hlt (lt_irrefl c)
        · rename_i e u₀ u₁ hle hg
          rw [D.evalWire_var y _ e u₀ u₁ hle hg, D.evalWire_var x _ e u₀ u₁ hle hg] at hlt
          dsimp only [TriangleDagProtocol.nodeMem]
          rw [leafTri_mem_exceedsAt_iff hvlt]
          cases hx : x e <;> cases hy : y e <;> simp_all [hle.not_gt, ExceedsAt]
        · rename_i i f hf hg
          rw [D.evalWire_unary y _ i f hf hg, D.evalWire_unary x _ i f hf hg] at hlt
          exact ih i.val i.isLt _ x y (not_le.mp fun hle => hlt.not_ge (hf hle))
        · rename_i i j g hgm hg
          dsimp only [TriangleDagProtocol.nodeMem, P₀, RealTriangle.mem]
          have hmem : (⟨t, ht⟩ : Fin D.size) ∈ binWires D :=
            (mem_binWires_iff D ⟨t, ht⟩).mpr (by simp only [hg, CuttingPlanes.MonRealGate.isBin])
          simpa only [List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)] using hlt
    refine length_binWires D ▸ ⟨P₀, fun x hx y hy => hwire _ _ x y (hsep x hx y hy), ?_,
      fun o x _ y _ h => (leafTri_mem_exceedsAt_iff hvlt o x y).mp h⟩
    · intro kIdx x _ y _ hmem_k
      let w : Fin D.size := (binWires D)[kIdx.val]
      have hw_bin := (mem_binWires_iff D w).mp (List.getElem_mem kIdx.isLt)
      cases hg : D.gates w with
      | const _ | var _ _ _ _ | unary _ _ _ =>
        simp only [hg, CuttingPlanes.MonRealGate.isBin, Bool.false_eq_true] at hw_bin
      | bin i j g hgm =>
        have hlt_w : D.evalWire y w < D.evalWire x w := hmem_k
        rw [D.evalWire_bin y w i j g hgm hg, D.evalWire_bin x w i j g hgm hg] at hlt_w
        simp only [P₀, gateLeftChild, gateRightChild,
          show D.gates (binWires D)[kIdx.val] = .bin i j g hgm from hg,
          liftChild_narrowWireTarget]
        by_cases hi : D.evalWire y ⟨i.val, Nat.lt_trans i.isLt w.isLt⟩ <
            D.evalWire x ⟨i.val, Nat.lt_trans i.isLt w.isLt⟩
        · exact Or.inl (hwire i.val _ x y hi)
        · exact Or.inr (hwire j.val _ x y
            (not_le.mp fun hj => hlt_w.not_ge (hgm (not_lt.mp hi) hj)))
  · let c₀ : V := D.eval (fun _ => false)
    refine ⟨⟨fun _ => ⟨fun _ => c₀, fun _ => c₀⟩, fun _ => ⟨fun _ => c₀, fun _ => c₀⟩,
      fun _ => none, fun _ => none, none⟩, ?_⟩
    refine ⟨fun x hx y hy => ?_, fun _ x hx y hy _ => ?_, fun _ x hx y hy _ => ?_⟩ <;>
      exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hAB

private abbrev ExtVal (V : Type*) := WithBot (WithTop V)

private def embedVal {V : Type*} (v : V) : ExtVal V :=
  ((v : WithTop V) : WithBot (WithTop V))

private theorem embedVal_le_iff {V : Type*} [Preorder V] {a b : V} :
    embedVal a ≤ embedVal b ↔ a ≤ b :=
  WithBot.coe_le_coe.trans WithTop.coe_le_coe

private theorem embedVal_lt_iff {V : Type*} [Preorder V] {a b : V} :
    embedVal a < embedVal b ↔ a < b :=
  WithBot.coe_lt_coe.trans WithTop.coe_lt_coe

private def nodeAlice {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) : Option (Fin k ⊕ O) → X → ExtVal V
  | none, _ => ⊥
  | some (.inl i), x => embedVal ((P.innerTri i).alice x)
  | some (.inr o), x => embedVal ((P.leafTri o).alice x)

private def nodeBob {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) : Option (Fin k ⊕ O) → Y → ExtVal V
  | none, _ => ⊤
  | some (.inl i), y => embedVal ((P.innerTri i).bob y)
  | some (.inr o), y => embedVal ((P.leafTri o).bob y)

private theorem nodeMem_iff_nodeBob_lt_nodeAlice {X Y O V : Type*} [LinearOrder V] {k : ℕ}
    (P : TriangleDagProtocol X Y O V k) (c : Option (Fin k ⊕ O)) (x : X) (y : Y) :
    P.nodeMem c x y ↔ nodeBob P c y < nodeAlice P c x := by
  rcases c with _ | (i | o)
  · exact iff_of_false id not_top_lt
  · exact embedVal_lt_iff.symm
  · exact embedVal_lt_iff.symm

open Classical in
private noncomputable def dagInnerGate {m k : ℕ} {V : Type*} [LinearOrder V]
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (B : Set (BitString m)) (j : Fin k) (α β : ExtVal V) : ExtVal V :=
  let c₁ := TriangleDagProtocol.liftChild j (P.leftChild j)
  let c₂ := TriangleDagProtocol.liftChild j (P.rightChild j)
  (univ.filter fun y => y ∈ B ∧ α ≤ nodeBob P c₁ y ∧ β ≤ nodeBob P c₂ y).inf
    fun y => embedVal ((P.innerTri j).bob y)

open Classical in
private theorem dagInnerGate_mono {m k : ℕ} {V : Type*} [LinearOrder V]
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (B : Set (BitString m)) (j : Fin k) :
    ∀ ⦃a₁ a₂ b₁ b₂ : ExtVal V⦄, a₁ ≤ a₂ → b₁ ≤ b₂ →
      dagInnerGate P B j a₁ b₁ ≤ dagInnerGate P B j a₂ b₂ :=
  fun _ _ _ _ ha hb => Finset.inf_mono fun y hy => by
    obtain ⟨_, hyB, h1, h2⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ y, hyB, ha.trans h1, hb.trans h2⟩

private def dagNodeWireIdx {m k : ℕ} : Option (Fin k ⊕ Fin m) → ℕ
  | none => 0
  | some (.inr e) => 1 + e.val
  | some (.inl i) => 1 + m + i.val

private theorem dagNodeWireIdx_lt {m k : ℕ} (r : Option (Fin k ⊕ Fin m)) :
    dagNodeWireIdx (m := m) (k := k) r < 1 + m + k := by
  rcases r with _ | (i | e) <;> dsimp only [dagNodeWireIdx]
  · omega
  · have := i.isLt
    omega
  · have := e.isLt
    omega

private theorem dagNodeWireIdx_liftChild_lt {m k : ℕ} (j : Fin k)
    (c : Option (Fin j.val ⊕ Fin m)) :
    dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j c) < 1 + m + j.val := by
  rcases c with _ | (i | e) <;>
    simp only [TriangleDagProtocol.liftChild, Option.map_none, Option.map_some, Sum.map_inl,
      Sum.map_inr, Fin.val_castLE, id_eq, dagNodeWireIdx]
  · omega
  · have := i.isLt
    omega
  · have := e.isLt
    omega

/-- **Converse `TriangleDagProtocol → MonRealDAG` equivalence** (`D.binCount ≤ k`)
[Sokolov2017], [Hrubeš and Pudlák][HrubesPudlak2018],
[Garg, Göös, Kamath, and Sokolov, Section 3.1, pp. 6–7][GargGoosKamathSokolov2020] (stated there
without proof): every `k`-inner-node `TriangleDagProtocol` solving `ExceedsAt` on `A × B` over
`[LinearOrder V]` compiles to a `MonRealDAG m (WithBot (WithTop V))` with `D.binCount ≤ k`
separating `A` from `B` at threshold `tau`. -/
theorem TriangleDagProtocol.exists_monRealDAG {m k : ℕ} {V : Type*} [LinearOrder V]
    {A B : Set (BitString m)}
    (P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k)
    (hP : P.Solves ExceedsAt A B) :
    ∃ (D : CuttingPlanes.MonRealDAG m (WithBot (WithTop V)))
      (tau : WithBot (WithTop V)),
      D.binCount ≤ k ∧
      (∀ x ∈ A, tau ≤ D.eval x) ∧
      (∀ y ∈ B, D.eval y < tau) := by
  classical
  let v₀ (e : Fin m) : ExtVal V :=
    (univ.filter fun x : BitString m => x ∈ A ∧ x e = false).sup
      fun x => embedVal ((P.leafTri e).alice x)
  let v₁ (e : Fin m) : ExtVal V :=
    (univ.filter fun y : BitString m => y ∈ B ∧ y e = true).inf
      fun y => embedVal ((P.leafTri e).bob y)
  have hLeafOrder {e : Fin m} {x y : BitString m} (hxA : x ∈ A) (hyB : y ∈ B)
      (hne : x e = false ∨ y e = true) :
      embedVal ((P.leafTri e).alice x) ≤ embedVal ((P.leafTri e).bob y) :=
    embedVal_le_iff.mpr <| not_lt.mp fun hlt => by
      have ⟨h1, h2⟩ := hP.leaf_sound e x hxA y hyB hlt
      rcases hne with hxe | hye <;> simp_all
  have hvle (e : Fin m) : v₀ e ≤ v₁ e :=
    Finset.sup_le fun x hx => Finset.le_inf fun y hy =>
      hLeafOrder (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1 (.inl (mem_filter.mp hx).2.2)
  let D : CuttingPlanes.MonRealDAG m (ExtVal V) :=
    { size := 1 + m + k + 1
      hPos := by omega
      gates := fun t =>
        if ht0 : t.val = 0 then
          .const ⊥
        else if htm : t.val < 1 + m then
          let e : Fin m := ⟨t.val - 1, by omega⟩
          .var e (v₀ e) (v₁ e) (hvle e)
        else if htk : t.val < 1 + m + k then
          let j : Fin k := ⟨t.val - (1 + m), by omega⟩
          have hj : j.val = t.val - (1 + m) := rfl
          .bin
            ⟨dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j (P.leftChild j)),
              by
                have := dagNodeWireIdx_liftChild_lt j (P.leftChild j)
                omega⟩
            ⟨dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j (P.rightChild j)),
              by
                have := dagNodeWireIdx_liftChild_lt j (P.rightChild j)
                omega⟩
            (dagInnerGate P B j) (dagInnerGate_mono P B j)
        else
          match P.root with
          | none => .const (if B = ∅ then ⊤ else ⊥)
          | some r => .unary ⟨dagNodeWireIdx (m := m) (k := k) (some r),
              Nat.lt_of_lt_of_le (dagNodeWireIdx_lt (m := m) (k := k) (some r))
                (Nat.le_of_not_lt htk)⟩ id monotone_id }
  have hbin : D.binCount ≤ k := by
    rw [CuttingPlanes.MonRealDAG.binCount, List.countP_eq_length_filter]
    have hsub : ((List.finRange D.size).filter fun t => (D.gates t).isBin) ⊆
        (List.finRange k).map fun j =>
          ⟨1 + m + j.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.isLt _)⟩ := by
      intro t ht
      have htb : (D.gates t).isBin = true := (List.mem_filter.mp ht).2
      by_cases ht0 : t.val = 0
      · simp only [D, dite_eq_left ht0, CuttingPlanes.MonRealGate.isBin, Bool.false_eq_true] at htb
      by_cases htm : t.val < 1 + m
      · simp only [D, dite_eq_right ht0, dite_eq_left htm,
          CuttingPlanes.MonRealGate.isBin, Bool.false_eq_true] at htb
      by_cases htk : t.val < 1 + m + k
      · exact List.mem_map.mpr ⟨⟨t.val - (1 + m), by omega⟩, List.mem_finRange _,
          Fin.ext (by
            dsimp only
            omega)⟩
      · dsimp only [D] at htb
        rw [dite_eq_right ht0, dite_eq_right htm, dite_eq_right htk] at htb
        cases hroot : P.root <;>
          simp only [hroot, CuttingPlanes.MonRealGate.isBin, Bool.false_eq_true] at htb
    exact (((List.nodup_finRange D.size).filter _).length_le_of_subset hsub).trans_eq
      (by simp only [List.length_map, List.length_finRange])
  have hLeafInv (e : Fin m) :
      let w : Fin D.size := ⟨1 + e.val, Nat.lt_succ_of_lt
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left e.isLt 1) (Nat.le_add_right _ _))⟩
      (∀ x ∈ A, embedVal ((P.leafTri e).alice x) ≤ D.evalWire x w) ∧
      (∀ y ∈ B, D.evalWire y w ≤ embedVal ((P.leafTri e).bob y)) := by
    intro w
    have hgw : D.gates w = .var e (v₀ e) (v₁ e) (hvle e) := by
      dsimp only [D, w]
      rw [dite_eq_right (by omega), dite_eq_left (Nat.add_lt_add_left e.isLt 1)]
      have heq : (⟨1 + e.val - 1, by omega⟩ : Fin m) = e :=
        Fin.ext (Nat.add_sub_cancel_left 1 e.val)
      simp only [heq]
    refine ⟨fun x hxA => ?_, fun y hyB => ?_⟩
    · rw [D.evalWire_var x w e (v₀ e) (v₁ e) (hvle e) hgw]
      cases hxe : x e <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Finset.le_sup (f := fun x' => embedVal ((P.leafTri e).alice x'))
          (mem_filter.mpr ⟨mem_univ x, hxA, hxe⟩)
      · exact Finset.le_inf fun y hy =>
          hLeafOrder hxA (mem_filter.mp hy).2.1 (.inr (mem_filter.mp hy).2.2)
    · rw [D.evalWire_var y w e (v₀ e) (v₁ e) (hvle e) hgw]
      cases hye : y e <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Finset.sup_le fun x hx =>
          hLeafOrder (mem_filter.mp hx).2.1 hyB (.inl (mem_filter.mp hx).2.2)
      · exact Finset.inf_le (mem_filter.mpr ⟨mem_univ y, hyB, hye⟩)
  have hInnerInv : ∀ (idx : ℕ) (hidx : idx < k),
      let j : Fin k := ⟨idx, hidx⟩
      let w : Fin D.size := ⟨1 + m + idx, Nat.lt_succ_of_lt (Nat.add_lt_add_left hidx _)⟩
      (∀ x ∈ A, embedVal ((P.innerTri j).alice x) ≤ D.evalWire x w) ∧
      (∀ y ∈ B, D.evalWire y w ≤ embedVal ((P.innerTri j).bob y)) := by
    intro idx
    induction idx using Nat.strongRecOn with
    | ind idx ih =>
      intro hidx
      let j : Fin k := ⟨idx, hidx⟩
      let w : Fin D.size := ⟨1 + m + idx, Nat.lt_succ_of_lt (Nat.add_lt_add_left hidx _)⟩
      let c₁ := TriangleDagProtocol.liftChild j (P.leftChild j)
      let c₂ := TriangleDagProtocol.liftChild j (P.rightChild j)
      let w₁ : Fin w.val := ⟨dagNodeWireIdx (m := m) (k := k) c₁,
        dagNodeWireIdx_liftChild_lt j (P.leftChild j)⟩
      let w₂ : Fin w.val := ⟨dagNodeWireIdx (m := m) (k := k) c₂,
        dagNodeWireIdx_liftChild_lt j (P.rightChild j)⟩
      have hgw : D.gates w = .bin w₁ w₂ (dagInnerGate P B j) (dagInnerGate_mono P B j) := by
        dsimp only [D, w]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        have hj : (⟨1 + m + idx - (1 + m), by omega⟩ : Fin k) = j :=
          Fin.ext (Nat.add_sub_cancel_left (1 + m) idx)
        have hstep (j' : Fin k) (h : j' = j)
            (h1 : dagNodeWireIdx (m := m) (k := k)
              (TriangleDagProtocol.liftChild j' (P.leftChild j')) < w.val)
            (h2 : dagNodeWireIdx (m := m) (k := k)
              (TriangleDagProtocol.liftChild j' (P.rightChild j')) < w.val) :
            (CuttingPlanes.MonRealGate.bin (n := m) ⟨_, h1⟩ ⟨_, h2⟩ (dagInnerGate P B j')
              (dagInnerGate_mono P B j')) =
            .bin w₁ w₂ (dagInnerGate P B j) (dagInnerGate_mono P B j) := by
          subst h
          rfl
        exact hstep _ hj _ _
      have hChildInv (c : Option (Fin j.val ⊕ Fin m))
          (hcLt : dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j c) < D.size) :
          let wc : Fin D.size :=
            ⟨dagNodeWireIdx (m := m) (k := k) (TriangleDagProtocol.liftChild j c), hcLt⟩
          (∀ x ∈ A, nodeAlice P (TriangleDagProtocol.liftChild j c) x ≤ D.evalWire x wc) ∧
          (∀ y ∈ B, D.evalWire y wc ≤ nodeBob P (TriangleDagProtocol.liftChild j c) y) := by
        rcases c with _ | (i | e)
        · dsimp only [TriangleDagProtocol.liftChild, Option.map_none, nodeAlice, nodeBob]
          exact ⟨fun _ _ => bot_le, fun _ _ => le_top⟩
        · exact ih i.val i.isLt (Nat.lt_trans i.isLt hidx)
        · exact hLeafInv e
      have h1 := hChildInv (P.leftChild j) (Nat.lt_trans w₁.isLt w.isLt)
      have h2 := hChildInv (P.rightChild j) (Nat.lt_trans w₂.isLt w.isLt)
      refine ⟨fun x hxA => ?_, fun y hyB => ?_⟩
      · rw [D.evalWire_bin x w w₁ w₂ _ _ hgw]
        refine Finset.le_inf fun y hy => embedVal_le_iff.mpr <| not_lt.mp fun hgt => ?_
        obtain ⟨_, hyB, hc1, hc2⟩ := mem_filter.mp hy
        rcases hP.step_covers j x hxA y hyB hgt with hm1 | hm2
        · exact ((nodeMem_iff_nodeBob_lt_nodeAlice P c₁ x y).mp hm1).not_ge
            ((h1.1 x hxA).trans hc1)
        · exact ((nodeMem_iff_nodeBob_lt_nodeAlice P c₂ x y).mp hm2).not_ge
            ((h2.1 x hxA).trans hc2)
      · rw [D.evalWire_bin y w w₁ w₂ _ _ hgw]
        exact Finset.inf_le (mem_filter.mpr ⟨mem_univ y, hyB, h1.2 y hyB, h2.2 y hyB⟩)
  let outW : Fin D.size := ⟨1 + m + k, Nat.lt_succ_self _⟩
  have hEvalEq (z : BitString m) : D.eval z = D.evalWire z outW := rfl
  have hg_out_base : D.gates outW =
      match P.root with
      | none => .const (if B = ∅ then ⊤ else ⊥)
      | some r => .unary ⟨dagNodeWireIdx (m := m) (k := k) (some r),
          dagNodeWireIdx_lt (m := m) (k := k) (some r)⟩ id monotone_id := by
    dsimp only [D, outW]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  cases hroot : P.root with
  | none =>
    have hg_out : D.gates outW = .const (if B = ∅ then ⊤ else ⊥) := by
      rw [hg_out_base, hroot]
    refine ⟨D, ⊤, hbin, fun x hxA => ?_, fun y hyB => ?_⟩
    · rw [hEvalEq, D.evalWire_const x outW _ hg_out]
      by_cases hB0 : B = ∅
      · rw [ite_eq_left hB0]
      · obtain ⟨y, hyB⟩ := Set.ne_empty_iff_nonempty.mp hB0
        have hrc := hP.root_covers x hxA y hyB
        rw [hroot] at hrc
        exact hrc.elim
    · have hB0 : B ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨y, hyB⟩
      rw [hEvalEq, D.evalWire_const y outW _ hg_out, ite_eq_right hB0]
      exact WithBot.bot_lt_coe ⊤
  | some r =>
    let rWire : Fin (1 + m + k) :=
      ⟨dagNodeWireIdx (m := m) (k := k) (some r), dagNodeWireIdx_lt (m := m) (k := k) (some r)⟩
    have hg_out : D.gates outW = .unary rWire id monotone_id := by
      rw [hg_out_base, hroot]
    have hrInv :
        let rwFin : Fin D.size := ⟨rWire.val, Nat.lt_trans rWire.isLt outW.isLt⟩
        (∀ x ∈ A, nodeAlice P (some r) x ≤ D.evalWire x rwFin) ∧
        (∀ y ∈ B, D.evalWire y rwFin ≤ nodeBob P (some r) y) := by
      rcases r with i | e
      · exact hInnerInv i.val i.isLt
      · exact hLeafInv e
    let tau : ExtVal V := (univ.filter (· ∈ A)).inf fun x => nodeAlice P (some r) x
    refine ⟨D, tau, hbin, fun x hxA => ?_, fun y hyB => ?_⟩
    · rw [hEvalEq, D.evalWire_unary x outW rWire id monotone_id hg_out, id_eq]
      exact (Finset.inf_le (mem_filter.mpr ⟨mem_univ x, hxA⟩)).trans (hrInv.1 x hxA)
    · rw [hEvalEq, D.evalWire_unary y outW rWire id monotone_id hg_out, id_eq]
      have hy_le : D.evalWire y ⟨rWire.val, Nat.lt_trans rWire.isLt outW.isLt⟩ ≤
          nodeBob P (some r) y := hrInv.2 y hyB
      have hy_lt_top :
          D.evalWire y ⟨rWire.val, Nat.lt_trans rWire.isLt outW.isLt⟩ < (⊤ : ExtVal V) := by
        rcases r with i | e <;>
          exact lt_of_le_of_lt hy_le (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
      rw [Finset.lt_inf_iff hy_lt_top]
      intro x hxF
      have hrc := hP.root_covers x (mem_filter.mp hxF).2 y hyB
      rw [hroot] at hrc
      exact lt_of_le_of_lt hy_le ((nodeMem_iff_nodeBob_lt_nodeAlice P (some r) x y).mp hrc)

/-! ### Part 2: General Real-Halfspace Semantic Interpolation -/

/-- **General real-halfspace semantic interpolation** [Krajíček][Krajicek1997],
[Pudlák][Pudlak1997], [Filmus, Hrubeš, and Lauria][FilmusHrubesLauria2016], [Sokolov2017]: any
`k`-line semantic refutation whose lines admit complement-triangles on `Models 𝒜 × Models ℬ` over
`[LinearOrder V]` and whose `𝒜`-initial lines each solve `ExceedsAt` at a single coordinate
`e : Fin m` per `𝒜`-axiom (`hleaf`) yields a separating `MonRealDAG m (WithBot (WithTop V))` with
`C.binCount ≤ k`. -/
theorem exists_monRealDAG_of_realTriangle_semanticRefutation {m k : ℕ}
    {Y Z V : Type*} [LinearOrder V]
    {𝒜 : Set (Set (Fin m ⊕ Y → Bool))} {ℬ : Set (Set (Fin m ⊕ Z → Bool))}
    {D : Fin k → Set (Fin m ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (SemanticDerivation.initSets 𝒜 ℬ) D)
    (tri : Fin k → RealTriangle ((Fin m → Bool) × (Y → Bool)) ((Fin m → Bool) × (Z → Bool)) V)
    (htri : ∀ j a b, a ∈ SemanticDerivation.Models 𝒜 →
      b ∈ SemanticDerivation.Models ℬ →
      ((tri j).mem a b ↔ ¬ SemanticDerivation.MemRight (D j) a b))
    (hleaf : ∀ j S, S ∈ 𝒜 → SemanticDerivation.leftCylinder S = D j →
      ∃ e : Fin m, ∀ a ∈ SemanticDerivation.Models 𝒜,
        ∀ b ∈ SemanticDerivation.Models ℬ,
          (tri j).mem a b → ExceedsAt a.fst b.fst e) :
    ∃ (C : CuttingPlanes.MonRealDAG m (WithBot (WithTop V)))
      (tau : WithBot (WithTop V)),
      C.binCount ≤ k ∧
      (∀ u q, (u, q) ∈ SemanticDerivation.Models 𝒜 → tau ≤ C.eval u) ∧
      (∀ v r, (v, r) ∈ SemanticDerivation.Models ℬ → C.eval v < tau) := by
  classical
  let A : Set (BitString m) := {u | ∃ q, (u, q) ∈ SemanticDerivation.Models 𝒜}
  let B : Set (BitString m) := {v | ∃ r, (v, r) ∈ SemanticDerivation.Models ℬ}
  by_cases hAB : A.Nonempty ∧ B.Nonempty
  · obtain ⟨⟨u₀, q₀, hA₀⟩, ⟨v₀, r₀, hB₀⟩⟩ := hAB
    obtain ⟨hder, j₀, hj₀⟩ := hD
    have hmem_j₀ : ∀ a ∈ SemanticDerivation.Models 𝒜, ∀ b ∈ SemanticDerivation.Models ℬ,
        (tri j₀).mem a b := fun a ha b hb =>
      (htri j₀ a b ha hb).mpr (by simp [SemanticDerivation.MemRight, hj₀])
    let v_lo : V := (tri j₀).bob (v₀, r₀)
    let v_hi : V := (tri j₀).alice (u₀, q₀)
    have hvlt : v_lo < v_hi := hmem_j₀ _ hA₀ _ hB₀
    let witA (u : BitString m) : Y → Bool := if hu : u ∈ A then hu.choose else fun _ => false
    let witB (v : BitString m) : Z → Bool := if hv : v ∈ B then hv.choose else fun _ => false
    have hwitA {u : BitString m} (hu : u ∈ A) : (u, witA u) ∈ SemanticDerivation.Models 𝒜 := by
      simp only [witA, dite_eq_left hu]
      exact hu.choose_spec
    have hwitB {v : BitString m} (hv : v ∈ B) : (v, witB v) ∈ SemanticDerivation.Models ℬ := by
      simp only [witB, dite_eq_left hv]
      exact hv.choose_spec
    let P : TriangleDagProtocol (BitString m) (BitString m) (Fin m) V k :=
      { innerTri := fun j =>
          ⟨fun u => (tri j).alice (u, witA u), fun v => (tri j).bob (v, witB v)⟩
        leafTri := fun e =>
          ⟨fun u => if u e then v_hi else v_lo, fun v => if v e then v_hi else v_lo⟩
        leftChild := fun j =>
          if hd : ∃ i₁ i₂ : Fin k, i₁ < j ∧ i₂ < j ∧ D i₁ ∩ D i₂ ⊆ D j then
            some (.inl ⟨hd.choose.val, hd.choose_spec.choose_spec.left⟩)
          else if hAc : ∃ S ∈ 𝒜, SemanticDerivation.leftCylinder S = D j then
            some (.inr (hleaf j hAc.choose hAc.choose_spec.left hAc.choose_spec.right).choose)
          else
            none
        rightChild := fun j =>
          if hd : ∃ i₁ i₂ : Fin k, i₁ < j ∧ i₂ < j ∧ D i₁ ∩ D i₂ ⊆ D j then
            some (.inl ⟨hd.choose_spec.choose.val, hd.choose_spec.choose_spec.right.left⟩)
          else
            none
        root := some (.inl j₀) }
    have hleaf_iff (e : Fin m) (u v : BitString m) :
        (P.leafTri e).mem u v ↔ ExceedsAt u v e :=
      leafTri_mem_exceedsAt_iff hvlt e u v
    have hP : P.Solves ExceedsAt A B := by
      refine ⟨fun u hu v hv => hmem_j₀ _ (hwitA hu) _ (hwitB hv), ?_,
        fun o u _ v _ h => (hleaf_iff o u v).mp h⟩
      intro j u hu v hv hmem_j
      have hnotj : ¬ SemanticDerivation.MemRight (D j) (u, witA u) (v, witB v) :=
        (htri j _ _ (hwitA hu) (hwitB hv)).mp hmem_j
      by_cases hd : ∃ i₁ i₂ : Fin k, i₁ < j ∧ i₂ < j ∧ D i₁ ∩ D i₂ ⊆ D j
      · simp only [P, TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inl, Fin.castLE_mk,
          Fin.eta, dite_eq_left hd]
        dsimp only [TriangleDagProtocol.nodeMem]
        by_cases h1 : SemanticDerivation.MemRight (D hd.choose) (u, witA u) (v, witB v)
        · exact Or.inr ((htri _ _ _ (hwitA hu) (hwitB hv)).mpr fun h2 =>
            hnotj (hd.choose_spec.choose_spec.2.2 ⟨h1, h2⟩))
        · exact Or.inl ((htri _ _ _ (hwitA hu) (hwitB hv)).mpr h1)
      · by_cases hAc : ∃ S ∈ 𝒜, SemanticDerivation.leftCylinder S = D j
        · simp only [P, TriangleDagProtocol.liftChild, Option.map_some, Sum.map_inr, id_eq,
            dite_eq_right hd, dite_eq_left hAc]
          dsimp only [TriangleDagProtocol.nodeMem]
          rw [hleaf_iff]
          exact Or.inl ((hleaf j hAc.choose hAc.choose_spec.1 hAc.choose_spec.2).choose_spec
            _ (hwitA hu) _ (hwitB hv) hmem_j)
        · rcases hder j with (hA' | ⟨S, hS, hSD⟩) | huniv | hd'
          · exact absurd hA' hAc
          · exact absurd (by
              simpa only [SemanticDerivation.MemRight, ← hSD,
                SemanticDerivation.mem_rightCylinder] using hwitB hv S hS) hnotj
          · exact absurd (by simp [SemanticDerivation.MemRight, huniv]) hnotj
          · exact absurd hd' hd
    obtain ⟨C, tau, hbin, hCA, hCB⟩ := P.exists_monRealDAG hP
    exact ⟨C, tau, hbin, fun u q h => hCA u ⟨q, h⟩, fun v r h => hCB v ⟨r, h⟩⟩
  · let valConst : ExtVal V := if B = ∅ then ⊤ else ⊥
    let C : CuttingPlanes.MonRealDAG m (ExtVal V) :=
      { size := 1
        hPos := Nat.zero_lt_one
        gates := fun _ => .const valConst }
    have heval (z : BitString m) : C.eval z = valConst :=
      C.evalWire_const z ⟨0, Nat.zero_lt_one⟩ valConst rfl
    refine ⟨C, ⊤, Nat.zero_le k, fun u q hAq => ?_, fun v r hBr => ?_⟩
    · rw [heval]
      by_cases hB0 : B = ∅
      · simp only [valConst, ite_eq_left hB0, le_refl]
      · obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hB0
        exact absurd ⟨⟨u, q, hAq⟩, ⟨v, hv⟩⟩ hAB
    · have hB0 : B ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨v, r, hBr⟩
      rw [heval]
      simp only [valConst, ite_eq_right hB0]
      exact WithBot.bot_lt_coe ⊤

end Cslib.Circuits.Fusion
