/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GraphBall
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.LocalSupport
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerNorm

/-!
# Local quantum circuits and exact causal light cones

This module formalizes layered `G`-local quantum circuits over canonical `Cslib.Quantum.Circuit`,
exact Heisenberg support growth along graph-metric balls, strict causal light-cone zero-commutator
and correlation-factorization theorems, and distance-preserving local-ancilla graph extensions.

To avoid duplicating operator-support infrastructure, qubit operator support
(`Cslib.Quantum.QubitSupportedOn`) is defined directly in terms of
`Cslib.Quantum.ErrorCorrection.IsSupportedOn` via the canonical equivalence
`Cslib.Quantum.qubitConfigEquiv` between `Fin n → Bool` and `QuditConfig n 2`.

## Main definitions

* `Cslib.Quantum.qubitConfigEquiv`, `Cslib.Quantum.qubitToQuditOp`: canonical transport between
  `n`-qubit operators on `Fin n → Bool` and `QuditOp n 2`.
* `Cslib.Quantum.QubitSupportedOn`, `Cslib.Quantum.singleQubitOp`: support of `n`-qubit operators
  reusing `Cslib.Quantum.ErrorCorrection.IsSupportedOn`.
* `Cslib.Quantum.PlacedGate.wireSet`, `Cslib.Quantum.PlacedGate.inv`,
  `Cslib.Quantum.Circuit.inv`: wire sets and adjoint inverses of placed gates and circuits.
* `Cslib.Quantum.PlacedGate.IsLocal`, `Cslib.Quantum.IsLocalLayer`,
  `Cslib.Quantum.LayeredLocalCircuit`: `r`-local gates, parallel layers, and layered circuits on
  an interaction graph `G : SimpleGraph (Fin n)`.
* `Cslib.Quantum.LayeredLocalCircuit.depth`, `Cslib.Quantum.LayeredLocalCircuit.toCircuit`,
  `Cslib.Quantum.LayeredLocalCircuit.reverse`: depth, flattening to `Cslib.Quantum.Circuit`, and
  exact adjoint reversal of layered local circuits.
* `Cslib.Quantum.DistancePreservingExt`, `Cslib.Quantum.localAncillaExt`,
  `Cslib.Quantum.liftToExt`: distance-preserving graph extensions, explicit local-ancilla
  attachments, and observable lifting into extended registers.

## Main results

* `Cslib.Quantum.qubitSupportedOn_iff_entry`, `Cslib.Quantum.qubitSupportedOn_comm_of_disjoint`,
  `Cslib.Quantum.placedGate_qubitSupportedOn`: entrywise characterization, disjoint-support
  commutativity, and wire-set support of placed gates.
* `Cslib.Quantum.layer_heisenberg_supportedOn`,
  `Cslib.Quantum.layeredLocalCircuit_heisenberg_supportedOn`,
  `Cslib.Quantum.layeredLocalCircuit_forward_supportedOn`: exact `r · depth`-ball support growth
  under backward (`Uᴴ A U`) and forward (`U A Uᴴ`) Heisenberg evolution.
* `Cslib.Quantum.layeredLocalCircuit_comm_of_edist_gt`,
  `Cslib.Quantum.layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt`,
  `Cslib.Quantum.layeredLocalCircuit_run_correlator_factorizes`: strict causal light-cone
  zero-commutator theorems and exact factorization of two-point correlators on shallow states
  ([Bravyi, Hastings, Verstraete][BravyiHastingsVerstraete2006],
  [Lieb, Robinson][LiebRobinson1972]).
* `Cslib.Quantum.localAncillaExt_edist_eq`, `Cslib.Quantum.liftToExt_qubitSupportedOn`,
  `Cslib.Quantum.layeredLocalCircuit_ext_heisenberg_disjoint_of_two_mul_lt`: exact isometry of
  local-ancilla extensions and light-cone separation for circuits with product ancillas.

## References

* [S. Bravyi, M. B. Hastings, F. Verstraete, *Lieb-Robinson Bounds and the Generation of
  Correlations and Topological Quantum Order*][BravyiHastingsVerstraete2006]
* [E. H. Lieb, D. W. Robinson, *The Finite Group Velocity of Quantum Spin Systems*]
  [LiebRobinson1972]
-/

public section

namespace Cslib.Quantum

open Matrix Finset SimpleGraph Cslib.Quantum.ErrorCorrection
open scoped Matrix.Norms.L2Operator Kronecker

/-! ### Canonical qubit-to-qudit equivalence and operator support -/

section QubitSupport

variable {n : ℕ}

/-- Canonical equivalence between `n`-qubit bitstrings `Fin n → Bool` and `n`-qudit
configurations `QuditConfig n 2` (`Fin n → Fin 2`), acting coordinatewise via `finTwoEquiv.symm`. -/
@[expose] def qubitConfigEquiv (n : ℕ) : (Fin n → Bool) ≃ QuditConfig n 2 :=
  Equiv.piCongrRight fun _ => finTwoEquiv.symm

/-- Transport an `n`-qubit operator on `Fin n → Bool` to a `QuditOp n 2` via `qubitConfigEquiv`. -/
@[expose] def qubitToQuditOp (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : QuditOp n 2 :=
  A.submatrix (qubitConfigEquiv n).symm (qubitConfigEquiv n).symm

private theorem qubitToQuditOp_injective : Function.Injective (@qubitToQuditOp n) := fun _ _ h =>
  Matrix.ext fun y x => by
    simpa only [qubitToQuditOp, submatrix_apply, Equiv.symm_apply_apply] using
      congrFun (congrFun h (qubitConfigEquiv n y)) (qubitConfigEquiv n x)

private theorem qubitToQuditOp_mul (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    qubitToQuditOp (A * B) = qubitToQuditOp A * qubitToQuditOp B :=
  (Matrix.submatrix_mul_equiv A B (qubitConfigEquiv n).symm
    (qubitConfigEquiv n).symm (qubitConfigEquiv n).symm).symm

/-- An `n`-qubit operator `A` is supported on `S ⊆ Fin n` if its canonical `QuditOp n 2` transport
satisfies `Cslib.Quantum.ErrorCorrection.IsSupportedOn S`. -/
abbrev QubitSupportedOn (S : Finset (Fin n))
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  IsSupportedOn S (qubitToQuditOp A)

/-- Entrywise characterization of `QubitSupportedOn S A` directly on bitstrings `Fin n → Bool`. -/
theorem qubitSupportedOn_iff_entry {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    QubitSupportedOn S A ↔
      ∃ B : Matrix (S → Bool) (S → Bool) ℂ,
        ∀ y x : Fin n → Bool,
          A y x = if ∀ j, j ∉ S → y j = x j then
            B (fun j => y j.val) (fun j => x j.val)
          else 0 := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨fun u v => B (fun j => finTwoEquiv.symm (u j)) (fun j => finTwoEquiv.symm (v j)),
      fun y x => ?_⟩
    simpa only [qubitToQuditOp, submatrix_apply, Equiv.symm_apply_apply, liftOp_apply,
      qubitConfigEquiv, Equiv.piCongrRight_apply, Pi.map_apply,
      EmbeddingLike.apply_eq_iff_eq] using
      congrFun (congrFun hB (qubitConfigEquiv n y)) (qubitConfigEquiv n x)
  · rintro ⟨B, hB⟩
    refine ⟨Matrix.of fun u v => B (fun j => finTwoEquiv (u j)) (fun j => finTwoEquiv (v j)), ?_⟩
    ext y x
    rw [liftOp_apply]
    simpa only [qubitToQuditOp, submatrix_apply, Matrix.of_apply, qubitConfigEquiv,
      Equiv.piCongrRight, Equiv.symm_mk, Equiv.coe_fn_mk, Pi.map_apply, Equiv.symm_symm,
      EmbeddingLike.apply_eq_iff_eq] using
      hB ((qubitConfigEquiv n).symm y) ((qubitConfigEquiv n).symm x)

/-- Two qubit operators supported on disjoint subsets commute. -/
theorem qubitSupportedOn_comm_of_disjoint {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn T B) :
    A * B = B * A :=
  qubitToQuditOp_injective <| by
    simpa only [qubitToQuditOp_mul] using isSupportedOn_comm_of_disjoint hdisj hA hB

/-- Diagonal entries of products of disjoint-support qubit operators factorize on computational
basis states: `(A * B) x x = A x x * B x x`. -/
private theorem qubitSupportedOn_mul_diag_of_disjoint {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn T B) (x : Fin n → Bool) :
    (A * B) x x = A x x * B x x := by
  have h := isSupportedOn_mul_diag_of_disjoint hdisj hA hB (qubitConfigEquiv n x)
  rw [← qubitToQuditOp_mul] at h
  simpa only [qubitToQuditOp, submatrix_apply, Equiv.symm_apply_apply] using h

theorem qubitSupportedOn_mono {S T : Finset (Fin n)} (hST : S ⊆ T)
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn T A :=
  isSupportedOn_mono hST hA

theorem qubitSupportedOn_one (S : Finset (Fin n)) :
    QubitSupportedOn S (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  simpa only [QubitSupportedOn, qubitToQuditOp, Matrix.submatrix_one_equiv] using
    isSupportedOn_one S

theorem qubitSupportedOn_mul {S T : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn T B) :
    QubitSupportedOn (S ∪ T) (A * B) := by
  simpa only [QubitSupportedOn, qubitToQuditOp_mul] using isSupportedOn_mul hA hB

private theorem qubitSupportedOn_mul_same {S : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn S B) :
    QubitSupportedOn S (A * B) := by
  simpa only [Finset.union_self] using qubitSupportedOn_mul hA hB

theorem qubitSupportedOn_conjTranspose {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn S Aᴴ :=
  isSupportedOn_conjTranspose hA

/-- Conjugating an operator supported on `S` by a unitary supported on a disjoint set `T` leaves
the operator unchanged (`Uᴴ * A * U = A`). -/
private theorem conjTranspose_mul_mul_of_disjoint_support {S T : Finset (Fin n)}
    (hdisj : Disjoint S T) (U : unitaryGroup (Fin n → Bool) ℂ)
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : QubitSupportedOn T (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (hA : QubitSupportedOn S A) :
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = A := by
  rw [Matrix.mul_assoc, qubitSupportedOn_comm_of_disjoint hdisj hA hU, ← Matrix.mul_assoc]
  simpa only [star_eq_conjTranspose, Matrix.one_mul] using
    congrArg (· * A) (mem_unitaryGroup_iff'.mp U.property)

/-- Lift a single-qubit matrix `M : Matrix Bool Bool ℂ` to site `i : Fin n` of an `n`-qubit
register, acting as the identity on every `j ≠ i`, by transporting
`Cslib.Quantum.ErrorCorrection.oneLocalOp` along `qubitConfigEquiv`. -/
@[expose] def singleQubitOp (i : Fin n) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (oneLocalOp i (M.submatrix finTwoEquiv finTwoEquiv)).submatrix
    (qubitConfigEquiv n) (qubitConfigEquiv n)

@[simp] theorem singleQubitOp_apply (i : Fin n) (M : Matrix Bool Bool ℂ) (y x : Fin n → Bool) :
    singleQubitOp i M y x = if ∀ j, j ≠ i → y j = x j then M (y i) (x i) else 0 := by
  simp only [singleQubitOp, submatrix_apply, oneLocalOp, qubitConfigEquiv,
    Equiv.piCongrRight_apply, Pi.map_apply, EmbeddingLike.apply_eq_iff_eq, Equiv.apply_symm_apply]

/-- A single-qubit operator placed on site `i` is supported on `{i}`. -/
theorem qubitSupportedOn_singleQubitOp (i : Fin n) (M : Matrix Bool Bool ℂ) :
    QubitSupportedOn {i} (singleQubitOp i M) := by
  have h : qubitToQuditOp (singleQubitOp i M) =
      oneLocalOp i (M.submatrix finTwoEquiv finTwoEquiv) :=
    Matrix.ext fun y x => by
      simp only [qubitToQuditOp, singleQubitOp, submatrix_apply, Equiv.apply_symm_apply]
  simpa only [QubitSupportedOn, h] using oneLocalOp_isSupportedOn i _

end QubitSupport

/-! ### Wire sets, gate/circuit inversion, and `G`-local layers -/

section LocalCircuits

variable {n : ℕ}

/-- The finite set of qubit indices on which a placed gate `g` acts. -/
@[expose] def PlacedGate.wireSet (g : PlacedGate n) : Finset (Fin n) :=
  Finset.univ.image g.wires

@[simp] theorem PlacedGate.mem_wireSet (g : PlacedGate n) (q : Fin n) :
    q ∈ g.wireSet ↔ ∃ i : Fin g.arity, g.wires i = q := by
  simp only [PlacedGate.wireSet, Finset.mem_image, Finset.mem_univ, true_and]

/-- Every placed gate `g` is supported on its wire set `g.wireSet`. -/
theorem placedGate_qubitSupportedOn (g : PlacedGate n) :
    QubitSupportedOn g.wireSet (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [qubitSupportedOn_iff_entry]
  refine ⟨fun u v =>
    (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)
      (fun i => u ⟨g.wires i, (g.mem_wireSet _).mpr ⟨i, rfl⟩⟩)
      (fun i => v ⟨g.wires i, (g.mem_wireSet _).mpr ⟨i, rfl⟩⟩),
    fun y x => ?_⟩
  simp only [PlacedGate.matrix_apply, PlacedGate.mem_wireSet, Function.comp_def]

/-- If every placed gate of a circuit `C` has wire set contained in `S`, then `C.matrix` is
supported on `S`. -/
theorem circuit_qubitSupportedOn {S : Finset (Fin n)} {C : Circuit n}
    (hC : ∀ g ∈ C, g.wireSet ⊆ S) :
    QubitSupportedOn S (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  induction C with
  | nil => simpa only [Circuit.matrix_nil, OneMemClass.coe_one] using qubitSupportedOn_one S
  | cons g C ih =>
    rw [Circuit.matrix_cons, Submonoid.coe_mul]
    exact qubitSupportedOn_mul_same (ih fun _ h => hC _ (.tail _ h))
      (qubitSupportedOn_mono (hC g List.mem_cons_self) (placedGate_qubitSupportedOn g))

/-- The inverse placed gate `g⁻¹`, acting on the same wires with the inverse unitary `g.gate⁻¹`. -/
@[expose] def PlacedGate.inv (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

private theorem PlacedGate.inv_inv (g : PlacedGate n) : g.inv.inv = g := by
  rcases g with ⟨arity, gate, wires⟩
  exact congrArg (PlacedGate.mk arity · wires) (_root_.inv_inv gate)

/-- The inverse circuit, reversing gate order and inverting each placed gate. -/
@[expose] def Circuit.inv (C : Circuit n) : Circuit n :=
  (C.map PlacedGate.inv).reverse

private theorem Circuit.inv_inv (C : Circuit n) : Circuit.inv (Circuit.inv C) = C := by
  simp only [Circuit.inv, List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    PlacedGate.inv_inv, List.map_id']

theorem Circuit.matrix_inv (C : Circuit n) :
    Circuit.matrix (Circuit.inv C) = (Circuit.matrix C)⁻¹ := by
  induction C with
  | nil => simp [Circuit.inv]
  | cons g C ih =>
    simp only [Circuit.inv, List.map_cons, List.reverse_cons, Circuit.matrix_append,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, PlacedGate.inv,
      map_inv, _root_.mul_inv_rev]
    rw [← Circuit.inv, ih]

/-- A placed gate `g` is **`r`-local** on an interaction graph `G` if every pair of qubits in its
wire set lies at graph distance at most `r`. -/
@[expose] def PlacedGate.IsLocal (G : SimpleGraph (Fin n)) (r : ℕ) (g : PlacedGate n) : Prop :=
  ∀ u ∈ g.wireSet, ∀ v ∈ g.wireSet, G.edist u v ≤ r

/-- A circuit `L` is an **`r`-local parallel layer** on `G` if its gates act on pairwise disjoint
wire sets and every gate in `L` is `r`-local on `G`. -/
@[expose] def IsLocalLayer (G : SimpleGraph (Fin n)) (r : ℕ) (L : Circuit n) : Prop :=
  L.Pairwise (fun g₁ g₂ => Disjoint g₁.wireSet g₂.wireSet) ∧ ∀ g ∈ L, g.IsLocal G r

theorem IsLocalLayer.singleton {G : SimpleGraph (Fin n)} {r : ℕ} {g : PlacedGate n}
    (hg : g.IsLocal G r) : IsLocalLayer G r [g] :=
  ⟨List.pairwise_singleton _ _, fun _ h => List.mem_singleton.mp h ▸ hg⟩

theorem IsLocalLayer.inv {G : SimpleGraph (Fin n)} {r : ℕ} {L : Circuit n}
    (hL : IsLocalLayer G r L) : IsLocalLayer G r L.inv :=
  ⟨by
     rw [Circuit.inv, List.pairwise_reverse, List.pairwise_map]
     exact hL.1.imp (·.symm),
   fun _ hg => by
     rcases List.mem_map.mp (List.mem_reverse.mp hg) with ⟨g', hg', rfl⟩
     exact hL.2 g' hg'⟩

/-- A **layered `r`-local quantum circuit** on a graph `G`: a sequence of `r`-local parallel layers
applied first to last. -/
structure LayeredLocalCircuit (G : SimpleGraph (Fin n)) (r : ℕ) where
  /-- The ordered sequence of parallel `r`-local layers, applied first to last. -/
  layers : List (Circuit n)
  /-- Every layer is a valid `r`-local parallel layer on `G`. -/
  valid : ∀ L ∈ layers, IsLocalLayer G r L

namespace LayeredLocalCircuit

variable {G : SimpleGraph (Fin n)} {r : ℕ}

/-- The layer depth of a layered local circuit. -/
@[expose] def depth (C : LayeredLocalCircuit G r) : ℕ :=
  C.layers.length

/-- The canonical flat `Cslib.Quantum.Circuit` obtained by concatenating all layers in order. -/
@[expose] def toCircuit (C : LayeredLocalCircuit G r) : Circuit n :=
  C.layers.flatten

/-- A single `r`-local parallel layer viewed as a depth-`1` layered local circuit. -/
@[expose] def ofLayer (L : Circuit n) (hL : IsLocalLayer G r L) : LayeredLocalCircuit G r where
  layers := [L]
  valid := fun L' hL' => by
    rw [List.mem_singleton.mp hL']
    exact hL

/-- The adjoint-reversed layered local circuit, reversing the layer order and inverting every
layer so that its unitary equals `(C.toCircuit.matrix)ᴴ` at the same depth. -/
@[expose] def reverse (C : LayeredLocalCircuit G r) : LayeredLocalCircuit G r where
  layers := (C.layers.map Circuit.inv).reverse
  valid := fun L hL => by
    rw [List.mem_reverse, List.mem_map] at hL
    obtain ⟨L', hL', rfl⟩ := hL
    exact (C.valid L' hL').inv

@[simp] theorem depth_reverse (C : LayeredLocalCircuit G r) : C.reverse.depth = C.depth := by
  simp only [depth, reverse, List.length_reverse, List.length_map]

private theorem toCircuit_reverse (C : LayeredLocalCircuit G r) :
    C.reverse.toCircuit = C.toCircuit.inv := by
  simp only [toCircuit, reverse]
  generalize C.layers = layers
  induction layers with
  | nil => rfl
  | cons L Ls ih =>
    simp only [Circuit.inv, List.map_cons, List.reverse_cons, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
      List.reverse_append] at ih ⊢
    rw [ih]

theorem toCircuit_reverse_matrix (C : LayeredLocalCircuit G r) :
    (C.reverse.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := by
  rw [toCircuit_reverse, Circuit.matrix_inv]
  rfl

@[simp] theorem reverse_reverse (C : LayeredLocalCircuit G r) : C.reverse.reverse = C := by
  rcases C with ⟨layers, valid⟩
  simp only [reverse, List.map_reverse, List.reverse_reverse, List.map_map,
    Function.comp_def, Circuit.inv_inv, List.map_id']

end LayeredLocalCircuit

end LocalCircuits

/-! ### Exact Heisenberg light-cone support growth -/

section LightCone

variable {n : ℕ}

/-- Heisenberg conjugation by a product splits sequentially:
`(U * V)ᴴ * A * (U * V) = Vᴴ * (Uᴴ * A * U) * V`. -/
private theorem conjTranspose_mul_conj (U V A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (U * V)ᴴ * A * (U * V) = Vᴴ * (Uᴴ * A * U) * V := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **Single-layer Heisenberg light-cone growth**: conjugating an operator supported on `S` by an
`r`-local parallel layer `L` expands its support by at most radius `r` in the graph metric `G`. -/
theorem layer_heisenberg_supportedOn {G : SimpleGraph (Fin n)} {r : ℕ} {L : Circuit n}
    (hL : IsLocalLayer G r L) {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn (graphBall G S r)
      ((Circuit.matrix L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
        (Circuit.matrix L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  have haux : ∀ L : Circuit n, (L.Pairwise fun g₁ g₂ => Disjoint g₁.wireSet g₂.wireSet) →
      ∃ T : Finset (Fin n),
        (∀ q ∈ T, q ∈ S ∨ ∃ g ∈ L, ¬ Disjoint g.wireSet S ∧ q ∈ g.wireSet) ∧
        QubitSupportedOn T
          ((Circuit.matrix L : Matrix _ _ ℂ)ᴴ * A * (Circuit.matrix L : Matrix _ _ ℂ)) := by
    intro L hpw
    induction L with
    | nil =>
      exact ⟨S, fun _ => Or.inl, by
        simpa only [Circuit.matrix_nil, OneMemClass.coe_one, conjTranspose_one,
          one_mul, mul_one] using hA⟩
    | cons g L ih =>
      obtain ⟨hg, hpw'⟩ := List.pairwise_cons.mp hpw
      obtain ⟨T, hT, hsupp⟩ := ih hpw'
      rw [Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul_conj]
      by_cases hdisj : Disjoint g.wireSet S
      · have hTg : Disjoint T g.wireSet := Finset.disjoint_left.mpr fun q hqT hqg => by
          rcases hT q hqT with hqS | ⟨g', hg', -, hqg'⟩
          · exact Finset.disjoint_left.mp hdisj hqg hqS
          · exact Finset.disjoint_left.mp (hg g' hg') hqg hqg'
        rw [conjTranspose_mul_mul_of_disjoint_support hTg g.matrix
          (placedGate_qubitSupportedOn g) hsupp]
        exact ⟨T, fun q hq => (hT q hq).imp_right fun ⟨g', hg', h⟩ => ⟨g', .tail _ hg', h⟩, hsupp⟩
      · refine ⟨T ∪ g.wireSet, fun q hq => (Finset.mem_union.mp hq).elim
            (fun hqT => (hT q hqT).imp_right fun ⟨g', hg', h⟩ => ⟨g', .tail _ hg', h⟩)
            (fun hqg => Or.inr ⟨g, List.mem_cons_self, hdisj, hqg⟩), ?_⟩
        simpa only [Finset.union_comm g.wireSet T, Finset.union_assoc, Finset.union_self] using
          qubitSupportedOn_mul (qubitSupportedOn_mul
            (qubitSupportedOn_conjTranspose (placedGate_qubitSupportedOn g)) hsupp)
            (placedGate_qubitSupportedOn g)
  obtain ⟨T, hT, hsupp⟩ := haux L hL.1
  refine qubitSupportedOn_mono (fun v hv => ?_) hsupp
  rcases hT v hv with hvS | ⟨g, hgL, hhit, hvg⟩
  · exact subset_graphBall G S r hvS
  · obtain ⟨u, hug, huS⟩ := Finset.not_disjoint_iff.mp hhit
    exact (mem_graphBall_iff G S r v).mpr ⟨u, huS, hL.2 g hgL u hug v hvg⟩

/-- **Exact Heisenberg light-cone support growth**: conjugating an operator supported on `S` by a
layered `r`-local circuit `C` of depth `T` produces an operator supported inside the closed
`r · T`-neighborhood `graphBall G S (r * C.depth)`. -/
theorem layeredLocalCircuit_heisenberg_supportedOn {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn (graphBall G S (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
        (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  rcases C with ⟨layers, valid⟩
  induction layers with
  | nil =>
    simpa only [LayeredLocalCircuit.toCircuit, LayeredLocalCircuit.depth, List.flatten_nil,
      List.length_nil, Circuit.matrix_nil, OneMemClass.coe_one, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one] using qubitSupportedOn_mono (subset_graphBall G S (r * 0)) hA
  | cons L Ls ih =>
    have hstep := layer_heisenberg_supportedOn (valid L List.mem_cons_self)
      (ih fun _ h => valid _ (.tail _ h))
    rw [LayeredLocalCircuit.toCircuit, List.flatten_cons, Circuit.matrix_append,
      Submonoid.coe_mul, conjTranspose_mul_conj]
    refine qubitSupportedOn_mono ?_ hstep
    simp only [LayeredLocalCircuit.depth, List.length_cons, Nat.mul_succ]
    exact graphBall_graphBall_subset G S (r * Ls.length) r

/-- **Exact forward light-cone support growth**: `U A Uᴴ` for a layered `r`-local circuit `C`
of depth `T` is supported inside `graphBall G S (r * C.depth)`. -/
theorem layeredLocalCircuit_forward_supportedOn {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn (graphBall G S (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * A *
        (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) := by
  have h := layeredLocalCircuit_heisenberg_supportedOn C.reverse hA
  rwa [C.depth_reverse, C.toCircuit_reverse_matrix, conjTranspose_conjTranspose] at h

/-- **Strict causal light-cone zero-commutator theorem**: if the graph distance between `X` and
`Y` strictly exceeds `r · C.depth`, then `Uᴴ A U` commutes with `B`. -/
theorem layeredLocalCircuit_comm_of_edist_gt {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {X Y : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdist : ∀ u ∈ X, ∀ v ∈ Y, ((r * C.depth : ℕ) : ℕ∞) < G.edist u v) :
    ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) * B =
    B * ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  refine qubitSupportedOn_comm_of_disjoint (Finset.disjoint_left.mpr fun v hv hvY => ?_)
    (layeredLocalCircuit_heisenberg_supportedOn C hA) hB
  obtain ⟨u, huX, huv⟩ := (mem_graphBall_iff G X (r * C.depth) v).mp hv
  exact not_lt_of_ge huv (hdist u huX v hvY)

/-- **Disjoint light cones beyond distance `2 r · depth`**: when `G.edist u v > 2 r · C.depth`
for all `u ∈ X` and `v ∈ Y`, the `r · C.depth`-balls around `X` and `Y` are disjoint, contain the
Heisenberg-evolved supports of `A` and `B`, and `Uᴴ A U` commutes with `Uᴴ B U`. -/
theorem layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {X Y : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdist : ∀ u ∈ X, ∀ v ∈ Y, ((2 * r * C.depth : ℕ) : ℕ∞) < G.edist u v) :
    Disjoint (graphBall G X (r * C.depth)) (graphBall G Y (r * C.depth)) ∧
    QubitSupportedOn (graphBall G X (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
        (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ∧
    QubitSupportedOn (graphBall G Y (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * B *
        (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ∧
    ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
    ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * B *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
    ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * B *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
    ((C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * A *
      (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  have hdisj : Disjoint (graphBall G X (r * C.depth)) (graphBall G Y (r * C.depth)) :=
    disjoint_graphBall_of_lt_setEdist G <| (lt_setEdist_iff G X Y _).mpr fun u hu v hv => by
      simpa only [← two_mul, mul_assoc] using hdist u hu v hv
  have hA' := layeredLocalCircuit_heisenberg_supportedOn C hA
  have hB' := layeredLocalCircuit_heisenberg_supportedOn C hB
  exact ⟨hdisj, hA', hB', qubitSupportedOn_comm_of_disjoint hdisj hA' hB'⟩

/-- **Exact correlation factorization outside the causal light cone**: for any state
`|ψ⟩ = C.toCircuit.run x` prepared from a computational basis state `|x⟩` by an `r`-local layered
circuit `C` of depth `T`, two observables `A` (on `X`) and `B` (on `Y`) separated by distance
`> 2 r T` have zero connected correlation: `⟨ψ| A B |ψ⟩ = ⟨ψ| A |ψ⟩ ⟨ψ| B |ψ⟩`
([Bravyi, Hastings, Verstraete][BravyiHastingsVerstraete2006]). -/
theorem layeredLocalCircuit_run_correlator_factorizes {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) (x : Fin n → Bool) {X Y : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdist : ∀ u ∈ X, ∀ v ∈ Y, ((2 * r * C.depth : ℕ) : ℕ∞) < G.edist u v) :
    star (C.toCircuit.run x).ofLp ⬝ᵥ ((A * B) *ᵥ (C.toCircuit.run x).ofLp) =
      (star (C.toCircuit.run x).ofLp ⬝ᵥ (A *ᵥ (C.toCircuit.run x).ofLp)) *
        (star (C.toCircuit.run x).ofLp ⬝ᵥ (B *ᵥ (C.toCircuit.run x).ofLp)) := by
  let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := C.toCircuit.matrix
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp C.toCircuit.matrix.property
  have hexp (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
      star (C.toCircuit.run x).ofLp ⬝ᵥ (M *ᵥ (C.toCircuit.run x).ofLp) = (Uᴴ * M * U) x x := by
    rw [show (C.toCircuit.run x).ofLp = fun y => U y x from
      funext (Circuit.eval_ket_apply C.toCircuit x), Matrix.mul_assoc]
    rfl
  have hprod : (Uᴴ * A * U) * (Uᴴ * B * U) = Uᴴ * (A * B) * U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, hUU, Matrix.one_mul]
  rw [hexp (A * B), hexp A, hexp B, ← hprod]
  obtain ⟨hdisj, hA', hB', -⟩ := layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt C hA hB hdist
  exact qubitSupportedOn_mul_diag_of_disjoint hdisj hA' hB' x

end LightCone

/-! ### Distance-preserving ancilla extensions -/

section AncillaExtension

/-- A **distance-preserving graph extension** of an interaction graph `G` on `n` system qubits into
a graph on `N` qubits, embedding the system qubits without contracting graph distances. -/
structure DistancePreservingExt {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ) where
  /-- The interaction graph on the extended `N`-qubit register. -/
  graph : SimpleGraph (Fin N)
  /-- Embedding of the `n` system qubits into the `N`-qubit extended register. -/
  emb : Fin n ↪ Fin N
  /-- Distances between embedded system qubits are at least their distances in `G`. -/
  edist_le : ∀ u v : Fin n, G.edist u v ≤ graph.edist (emb u) (emb v)

/-- Adjacency relation on `Fin (n + m)` obtained by attaching `m` ancilla qubits so that each
ancilla `k : Fin m` is adjacent solely to its host system qubit `host k : Fin n`. -/
private def localAncillaAdj {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (x y : Fin (n + m)) : Prop :=
  match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr k => host k = u
  | Sum.inr k, Sum.inl u => host k = u
  | Sum.inr _, Sum.inr _ => False

/-- The extended interaction graph on `Fin (n + m)` with `m` ancillas attached to their hosts. -/
private def localAncillaGraph {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) : SimpleGraph (Fin (n + m)) where
  Adj := localAncillaAdj G m host
  symm := ⟨fun x y h => by
    unfold localAncillaAdj at h ⊢
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
      simp only [hx, hy] at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨fun x h => by
    unfold localAncillaAdj at h
    cases hx : finSumFinEquiv.symm x <;> simp only [hx] at h
    exact G.loopless.irrefl _ h⟩

/-- Projection `Fin (n + m) → Fin n` sending each system qubit to itself and each ancilla to its
host site. -/
private def localAncillaProj {n m : ℕ} (host : Fin m → Fin n) (x : Fin (n + m)) : Fin n :=
  match finSumFinEquiv.symm x with
  | Sum.inl u => u
  | Sum.inr k => host k

private theorem localAncillaProj_castAdd {n m : ℕ} (host : Fin m → Fin n) (u : Fin n) :
    localAncillaProj host (Fin.castAdd m u) = u := by
  simp only [localAncillaProj, finSumFinEquiv_symm_apply_castAdd]

private theorem localAncillaGraph_adj_proj {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ}
    {host : Fin m → Fin n} {x y : Fin (n + m)}
    (h : (localAncillaGraph G m host).Adj x y) :
    G.Adj (localAncillaProj host x) (localAncillaProj host y) ∨
      localAncillaProj host x = localAncillaProj host y := by
  dsimp only [localAncillaGraph, localAncillaAdj, localAncillaProj] at h ⊢
  cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;> simp_all [eq_comm]

private theorem localAncillaGraph_exists_proj_walk {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ}
    {host : Fin m → Fin n} {x y : Fin (n + m)}
    (p : (localAncillaGraph G m host).Walk x y) :
    ∃ q : G.Walk (localAncillaProj host x) (localAncillaProj host y), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons u v w hadj _ ih =>
    obtain ⟨q, hq⟩ := ih
    rcases localAncillaGraph_adj_proj hadj with hG | heq
    · exact ⟨.cons hG q, Nat.succ_le_succ hq⟩
    · exact ⟨q.copy heq.symm rfl, (q.length_copy heq.symm rfl).trans_le (Nat.le_succ_of_le hq)⟩

private theorem localAncillaGraph_edist_proj_le {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (x y : Fin (n + m)) :
    G.edist (localAncillaProj host x) (localAncillaProj host y) ≤
      (localAncillaGraph G m host).edist x y :=
  le_iInf fun p => by
    obtain ⟨q, hq⟩ := localAncillaGraph_exists_proj_walk p
    exact q.edist_le.trans (Nat.cast_le.mpr hq)

/-- Explicit distance-preserving extension attaching `m` local ancillas to specified host sites
`host : Fin m → Fin n`. -/
def localAncillaExt {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) : DistancePreservingExt G (n + m) where
  graph := localAncillaGraph G m host
  emb := Fin.castAddEmb m
  edist_le := fun u v => by
    have h := localAncillaGraph_edist_proj_le G m host (Fin.castAdd m u) (Fin.castAdd m v)
    simpa only [localAncillaProj_castAdd, Fin.castAddEmb_apply] using h

/-- The system-qubit embedding of `localAncillaExt G m host` is `Fin.castAddEmb m`. -/
@[simp] theorem localAncillaExt_emb {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) :
    (localAncillaExt G m host).emb = Fin.castAddEmb m := by
  rfl

/-- System vertices in `localAncillaExt G m host` are adjacent iff they are adjacent in `G`. -/
@[simp] theorem localAncillaExt_adj_castAdd {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (u v : Fin n) :
    (localAncillaExt G m host).graph.Adj (Fin.castAdd m u) (Fin.castAdd m v) ↔ G.Adj u v := by
  dsimp only [localAncillaExt]
  simp only [localAncillaGraph, localAncillaAdj, finSumFinEquiv_symm_apply_castAdd]

/-- A system vertex `u` is adjacent to ancilla `k` in `localAncillaExt G m host` iff
`host k = u`. -/
@[simp] theorem localAncillaExt_adj_castAdd_natAdd {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (u : Fin n) (k : Fin m) :
    (localAncillaExt G m host).graph.Adj (Fin.castAdd m u) (Fin.natAdd n k) ↔ host k = u := by
  dsimp only [localAncillaExt]
  simp only [localAncillaGraph, localAncillaAdj, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

/-- Ancilla vertices in `localAncillaExt G m host` are never adjacent to one another. -/
@[simp] theorem localAncillaExt_adj_natAdd {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (k₁ k₂ : Fin m) :
    ¬ (localAncillaExt G m host).graph.Adj (Fin.natAdd n k₁) (Fin.natAdd n k₂) := by
  dsimp only [localAncillaExt]
  simp only [localAncillaGraph, localAncillaAdj, finSumFinEquiv_symm_apply_natAdd,
    not_false_eq_true]

/-- `localAncillaExt` is an exact isometry on system qubits: distances between embedded system
vertices equal their exact distances in `G`. -/
theorem localAncillaExt_edist_eq {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (host : Fin m → Fin n) (u v : Fin n) :
    (localAncillaExt G m host).graph.edist (Fin.castAdd m u) (Fin.castAdd m v) = G.edist u v :=
  le_antisymm
    (SimpleGraph.Hom.edist_le
      (⟨Fin.castAdd m, fun h => (localAncillaExt_adj_castAdd G m host _ _).mpr h⟩ :
        G →g (localAncillaExt G m host).graph) u v)
    ((localAncillaExt G m host).edist_le u v)

/-- Lift an `n`-qubit observable `A` to the extended `N`-qubit register of a distance-preserving
extension `ext`, acting as `A` on `ext.emb` and as the identity off `ext.emb`. -/
@[expose] def liftToExt {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  fun y x => if AgreeOff ext.emb y x then A (y ∘ ext.emb) (x ∘ ext.emb) else 0

@[simp] theorem liftToExt_apply {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y x : Fin N → Bool) :
    liftToExt ext A y x = if AgreeOff ext.emb y x then A (y ∘ ext.emb) (x ∘ ext.emb) else 0 :=
  rfl

/-- Lifting an operator supported on `S ⊆ Fin n` yields an operator supported on `S.map ext.emb`. -/
theorem liftToExt_qubitSupportedOn {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) {S : Finset (Fin n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : QubitSupportedOn S A) :
    QubitSupportedOn (S.map ext.emb) (liftToExt ext A) := by
  rw [qubitSupportedOn_iff_entry] at hA ⊢
  obtain ⟨B, hB⟩ := hA
  refine ⟨fun u v =>
    B (fun i => u ⟨ext.emb i.val, Finset.mem_map_of_mem ext.emb i.property⟩)
      (fun i => v ⟨ext.emb i.val, Finset.mem_map_of_mem ext.emb i.property⟩),
    fun y x => ?_⟩
  rw [liftToExt_apply, hB (y ∘ ext.emb) (x ∘ ext.emb), ← ite_and]
  refine if_congr ?_ rfl rfl
  simp only [AgreeOff, Function.comp_apply, Finset.mem_map, not_exists, not_and]
  have := ext.emb.injective
  grind

/-- **Disjoint light cones on a distance-preserving ancilla extension**: if
`G.edist u v > 2 r · C.depth` on system sets `X, Y`, then the `r · C.depth`-balls around
`X.map ext.emb` and `Y.map ext.emb` in `ext.graph` are disjoint, contain the Heisenberg supports of
`liftToExt ext A` and `liftToExt ext B`, and the Heisenberg-evolved observables commute. -/
theorem layeredLocalCircuit_ext_heisenberg_disjoint_of_two_mul_lt {n N : ℕ}
    {G : SimpleGraph (Fin n)} {r : ℕ} (ext : DistancePreservingExt G N)
    (C : LayeredLocalCircuit ext.graph r) {X Y : Finset (Fin n)}
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdist : ∀ u ∈ X, ∀ v ∈ Y, ((2 * r * C.depth : ℕ) : ℕ∞) < G.edist u v) :
    Disjoint (graphBall ext.graph (X.map ext.emb) (r * C.depth))
      (graphBall ext.graph (Y.map ext.emb) (r * C.depth)) ∧
    QubitSupportedOn (graphBall ext.graph (X.map ext.emb) (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext A *
        (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) ∧
    QubitSupportedOn (graphBall ext.graph (Y.map ext.emb) (r * C.depth))
      ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext B *
        (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) ∧
    ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext A *
      (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) *
    ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext B *
      (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) =
    ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext B *
      (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) *
    ((C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * liftToExt ext A *
      (C.toCircuit.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) := by
  refine layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt C
    (liftToExt_qubitSupportedOn ext hA) (liftToExt_qubitSupportedOn ext hB) fun u' hu' v' hv' => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hu'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
  exact (hdist u hu v hv).trans_le (ext.edist_le u v)

private theorem liftToExt_eq_submatrix_kronecker_one {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    liftToExt ext A =
      (A ⊗ₖ (1 : Matrix ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)
        ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool) ℂ)).submatrix
        (splitEquiv ext.emb) (splitEquiv ext.emb) := by
  ext y x
  simp only [liftToExt_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, splitEquiv_apply_fst, splitEquiv_apply_snd, AgreeOff, funext_iff,
    Subtype.forall, not_exists, ne_eq, mul_ite, mul_one, mul_zero]
  convert rfl

/-- Lifting observables to a distance-preserving extension is multiplicative. -/
theorem liftToExt_mul {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    liftToExt ext (A * B) = liftToExt ext A * liftToExt ext B := by
  simp only [liftToExt_eq_submatrix_kronecker_one,
    Matrix.submatrix_mul_equiv _ _ (splitEquiv ext.emb) (splitEquiv ext.emb) (splitEquiv ext.emb),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Tensor product of a system state `ψ_sys : Qubits n` and an ancilla state `ψ_anc` on the
complementary wires of a distance-preserving extension `ext`. -/
@[expose] noncomputable def tensorExt {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (ψ_sys : Qubits n)
    (ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)) : Qubits N :=
  reindexVec (splitEquiv ext.emb).symm (prodState ψ_sys ψ_anc)

/-- Norm of a tensor-product state on a distance-preserving extension. -/
theorem norm_tensorExt {n N : ℕ} {G : SimpleGraph (Fin n)} (ext : DistancePreservingExt G N)
    (ψ_sys : Qubits n)
    (ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)) :
    ‖tensorExt ext ψ_sys ψ_anc‖ = ‖ψ_sys‖ * ‖ψ_anc‖ := by
  rw [tensorExt, LinearIsometryEquiv.norm_map, norm_prodState]

/-- Applying a lifted observable to a tensor-product state acts on the system factor and leaves
the ancilla factor unchanged. -/
theorem liftToExt_mulVec_tensorExt {n N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ_sys : Qubits n)
    (ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)) :
    liftToExt ext A *ᵥ (tensorExt ext ψ_sys ψ_anc).ofLp =
      (tensorExt ext (WithLp.toLp 2 (A *ᵥ ψ_sys.ofLp)) ψ_anc).ofLp := by
  rw [liftToExt_eq_submatrix_kronecker_one, Matrix.submatrix_mulVec_equiv]
  have hcomp : (tensorExt ext ψ_sys ψ_anc).ofLp ∘ (splitEquiv ext.emb).symm =
      (prodState ψ_sys ψ_anc).ofLp :=
    funext fun p => by
      simp only [Function.comp_apply, tensorExt, reindexVec_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
  rw [hcomp, kronecker_mulVec_prodState, Matrix.one_mulVec]
  funext x
  simp only [Function.comp_apply, tensorExt, reindexVec_apply, Equiv.symm_symm, prodState_apply]

/-- Lifting an `n`-qubit observable to a distance-preserving extension preserves its L2 operator
norm. -/
theorem norm_liftToExt {n N : ℕ} {G : SimpleGraph (Fin n)} (ext : DistancePreservingExt G N)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ‖liftToExt ext A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · rw [liftToExt_eq_submatrix_kronecker_one, Matrix.l2_opNorm_submatrix_equiv]
    exact Matrix.l2_opNorm_kronecker_one_le A
  · rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
    intro v
    change ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖liftToExt ext A‖ * ‖v‖
    simpa only [liftToExt_mulVec_tensorExt, WithLp.toLp_ofLp, norm_tensorExt, norm_ket,
      mul_one] using (liftToExt ext A).l2_opNorm_mulVec
        (tensorExt ext v (ket (fun _ => false))).ofLp

end AncillaExtension

end Cslib.Quantum
