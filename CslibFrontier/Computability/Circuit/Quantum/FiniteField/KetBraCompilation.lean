/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.FiniteField.Specializations
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Deformation
import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import CslibFrontier.Computability.Circuit.Quantum.SingleQubitLayer
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Active-qubit doubled ket–bra compilation over arbitrary ring homomorphisms

This module compiles an exact (possibly uniformly postselected) quantum circuit
`Q : Cslib.Quantum.Circuit N` with entries in a conjugate-closed subring `R ⊆ ℂ`, arbitrary
ancillas, and arbitrarily many 1-qubit gates into a sparse doubled ket–bra Boolean tensor network
(`Cslib.Circuits.Frontier.TensorNetwork`) over any commutative ring `K` via a unital ring
homomorphism `π : R →+* K`:

1. **Inactive-ancilla elimination (`restrictCircuit`, `projProb_filter_active`,
   `projProb_restrictCircuit`):**
   Every qubit untouched by any multi-qubit gate (`arity ≥ 2`) or output/postselection projection
   `O` contributes a unitary factor `V† V = 1` (and every `0`-arity global-phase gate cancels as
   `|λ|² = 1`), leaving `k ≤ r * s₂ + |O|` active qubits completely independent of the ancilla
   count `m`.
2. **1-qubit gate fusion (`fuseOneQubit`, `fuseOneQubit_matrix`, `fuseOneQubit_length`):**
   Walking the active circuit with a 1-qubit unitary buffer absorbs arbitrarily long runs of
   1-qubit gates directly into downstream multi-qubit gates plus one final 1-qubit layer
   (`Cslib.Quantum.singleLayerCircuit`), preserving `Q.matrix` and ring membership `HasEntriesIn R`
   while cutting the gate count to `s₂ + k ≤ (r + 1) * s₂ + |O|`, completely independent of the
   number of 1-qubit gates.
3. **Sparse doubled ket–bra tensor network (`ketBraNetwork`, `compiledKetBraNetwork`,
   `compileExactQuantumCircuit`):**
   Compiling the fused active circuit and its conjugate copy into a loopless Boolean
   `TensorNetwork K Bool V E` via `π : R →+* K` produces a network whose underlying multigraph is
   independent of the input `x`, target projection `target`, and specialization `π`, with:
   * `|V| = 2 * s₂ + 3 * k ≤ (3 * r + 2) * s₂ + 3 * |O|` vertices,
   * `|E| ≤ 4 * r * s₂ + 2 * |O|` edges,
   * `MaxDegreeLE (2 * r)` (for `1 ≤ r`),
   * exact contraction `N.contraction = π (projProb Q x O target)`, hence
     `π α * (if y = f x then 1 else 0)` whenever `‖Π_{out=y, post=b} Q |x, 0^m⟩‖² = α [y = f x]`.

## Main definitions

* `Cslib.Quantum.FiniteField.projProb`: the projected measurement probability
  `⟨x| Q† Π_{O, target} Q |x⟩ = ‖Π_{O, target} Q |x⟩‖₂²` in `ℂ`.
* `Cslib.Quantum.FiniteField.padAncilla`: zero-ancilla padding `|x, 0^m⟩` on `n + m` qubits.
* `Cslib.Quantum.FiniteField.multiQubitCount`,
  `Cslib.Quantum.FiniteField.multiQubitWires`,
  `Cslib.Quantum.FiniteField.activeWires`,
  `Cslib.Quantum.FiniteField.isActiveGate`,
  `Cslib.Quantum.FiniteField.restrictCircuit`: active-qubit identification, gate predicate, and
  restriction.
* `Cslib.Quantum.FiniteField.activeEmb`: canonical order embedding of active qubits.
* `Cslib.Quantum.FiniteField.fuseOneQubit`,
  `Cslib.Quantum.FiniteField.activeFusedCircuit`: active-qubit 1-qubit gate fusion.
* `Cslib.Quantum.FiniteField.KetBraVertex`,
  `Cslib.Quantum.FiniteField.ketBraVertexEquiv`,
  `Cslib.Quantum.FiniteField.KetEdge`,
  `Cslib.Quantum.FiniteField.KetBraEdge`,
  `Cslib.Quantum.FiniteField.ketBraNetwork`,
  `Cslib.Quantum.FiniteField.compiledKetBraNetwork`: the sparse doubled ket–bra Boolean
  tensor network over `K`.

## Main results

* `Cslib.Quantum.FiniteField.projProb_eq_sum_norm_sq`,
  `Cslib.Quantum.FiniteField.projProb_mem`,
  `Cslib.Quantum.FiniteField.projProb_smul_unit`: equality with `‖Π_{O, target} Q |x⟩‖₂²`,
  membership in any conjugate-closed subring `R`, and global-phase invariance.
* `Cslib.Quantum.FiniteField.card_activeWires_le`,
  `Cslib.Quantum.FiniteField.activeEmb_strictMono`,
  `Cslib.Quantum.FiniteField.projProb_filter_active`,
  `Cslib.Quantum.FiniteField.projProb_restrictCircuit`: inactive-ancilla elimination.
* `Cslib.Quantum.FiniteField.fuseOneQubit_nil`,
  `Cslib.Quantum.FiniteField.multiQubitCount_fuseOneQubit`,
  `Cslib.Quantum.FiniteField.fuseOneQubit_matrix`,
  `Cslib.Quantum.FiniteField.fuseOneQubit_length`,
  `Cslib.Quantum.FiniteField.fuseOneQubit_hasEntriesIn`: exact 1-qubit gate fusion.
* `Cslib.Quantum.FiniteField.ketBraNetwork_src`,
  `Cslib.Quantum.FiniteField.ketBraNetwork_tgt`,
  `Cslib.Quantum.FiniteField.ketBraNetwork_tensor_ket`,
  `Cslib.Quantum.FiniteField.ketBraNetwork_tensor_bra`,
  `Cslib.Quantum.FiniteField.ketBraNetwork_tensor_glue`,
  `Cslib.Quantum.FiniteField.ketBraNetwork_eq_map`,
  `Cslib.Quantum.FiniteField.contraction_ketBraNetwork`,
  `Cslib.Quantum.FiniteField.loopless_ketBraNetwork`,
  `Cslib.Quantum.FiniteField.maxDegreeLE_ketBraNetwork`,
  `Cslib.Quantum.FiniteField.toMultigraph_ketBraNetwork_eq`: field equations, ring-hom transport,
  contraction, looplessness, degree bound, and multigraph invariance of `ketBraNetwork`.
* `Cslib.Quantum.FiniteField.activeFusedCircuit_hasEntriesIn`,
  `Cslib.Quantum.FiniteField.compiledKetBraNetwork_eq`,
  `Cslib.Quantum.FiniteField.contraction_compiledKetBraNetwork`,
  `Cslib.Quantum.FiniteField.loopless_compiledKetBraNetwork`,
  `Cslib.Quantum.FiniteField.maxDegreeLE_compiledKetBraNetwork`,
  `Cslib.Quantum.FiniteField.card_compiledKetBraVertex_le`,
  `Cslib.Quantum.FiniteField.card_compiledKetBraEdge_le`,
  `Cslib.Quantum.FiniteField.toMultigraph_compiledKetBraNetwork_eq`: standalone API for
  `compiledKetBraNetwork`.
* `Cslib.Quantum.FiniteField.compileExactQuantumCircuit`,
  `Cslib.Quantum.FiniteField.compileExactQuantumCircuit_normalized`: end-to-end exact and uniformly
  postselected quantum circuit compilation on `n + m` qubits with `ℓ` output wires and `p`
  postselection wires.
-/

public section

namespace Cslib.Quantum.FiniteField

open Matrix Cslib.Quantum Cslib.Circuits.Frontier
open scoped Finset

/-! ### Projected measurement probability and exact computation -/

/-- The complex projected measurement probability
`⟨x| Q† Π_{O, target} Q |x⟩ = ∑_{z : ∀ q ∈ O, z q = target q} star (Q z x) * (Q z x)`. -/
noncomputable def projProb {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool) : ℂ :=
  ∑ z : Fin N → Bool,
    if ∀ q ∈ O, z q = target q then
      star ((Circuit.matrix Q : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x) *
        (Circuit.matrix Q : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x
    else 0

theorem projProb_eq {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool) :
    projProb Q x O target =
      ∑ z : Fin N → Bool,
        if ∀ q ∈ O, z q = target q then
          star ((Circuit.matrix Q : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x) *
            (Circuit.matrix Q : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x
        else 0 := by rfl

/-- `projProb` equals the squared Euclidean norm `‖Π_{O, target} Q |x⟩‖₂²`. -/
theorem projProb_eq_sum_norm_sq {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool) :
    projProb Q x O target =
      ((∑ z : Fin N → Bool,
          if ∀ q ∈ O, z q = target q then ‖(Q.run x).ofLp z‖ ^ 2 else 0 : ℝ) : ℂ) := by
  rw [projProb, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · rw [Circuit.run, Circuit.eval_ket_apply, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  · simp

/-- If every gate of `Q` has entries in a conjugate-closed subring `R ⊆ ℂ`, then
`projProb Q x O target ∈ R`. -/
theorem projProb_mem {N : ℕ} {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    {Q : Circuit N}
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    (x : Fin N → Bool) (O : Finset (Fin N)) (target : Fin N → Bool) :
    projProb Q x O target ∈ R :=
  sum_mem fun z _ => by
    split_ifs
    exacts [mul_mem (hstar (HasEntriesIn.circuitMatrix hQ z x)) (HasEntriesIn.circuitMatrix hQ z x),
      zero_mem R]

/-- Global-phase invariance of `projProb`: if two circuit unitaries differ by a scalar multiple `z`
(automatically `‖z‖ = 1` by unitarity), they yield identical `projProb` values. -/
theorem projProb_smul_unit {N : ℕ} {C₁ C₂ : Circuit N} {z : ℂ}
    (h : (C₁.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      z • (C₂.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ))
    (x : Fin N → Bool) (O : Finset (Fin N)) (target : Fin N → Bool) :
    projProb C₁ x O target = projProb C₂ x O target := by
  have hzz : star z * z = 1 := by
    have h1 : (star (C₁.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * C₁.matrix) x x = 1 := by
      rw [Matrix.mem_unitaryGroup_iff'.mp C₁.matrix.property, Matrix.one_apply_eq]
    rw [h, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.mem_unitaryGroup_iff'.mp C₂.matrix.property] at h1
    simpa using h1
  simp only [projProb, h, Matrix.smul_apply, smul_eq_mul, star_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · linear_combination
      (star ((C₂.matrix : Matrix _ _ ℂ) y x) * (C₂.matrix : Matrix _ _ ℂ) y x) * hzz
  · rfl

/-- Padding an `n`-bit input `x` with `m` zero-initialized ancilla qubits `|x, 0^m⟩`. -/
def padAncilla (n m : ℕ) (x : Fin n → Bool) : Fin (n + m) → Bool :=
  fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else false

theorem padAncilla_apply (n m : ℕ) (x : Fin n → Bool) (i : Fin (n + m)) :
    padAncilla n m x i = if h : (i : ℕ) < n then x ⟨i, h⟩ else false := by rfl

/-! ### Inactive-ancilla elimination -/

/-- Number of multi-qubit (`arity ≥ 2`) gates in a circuit. -/
@[expose] def multiQubitCount {N : ℕ} (Q : Circuit N) : ℕ :=
  Q.countP fun g => decide (2 ≤ g.arity)

theorem multiQubitCount_eq {N : ℕ} (Q : Circuit N) :
    multiQubitCount Q = Q.countP (fun g => decide (2 ≤ g.arity)) := by rfl

/-- Mapping circuit wires through an embedding preserves the number of multi-qubit gates. -/
theorem multiQubitCount_mapWires {p N : ℕ} (e : Fin p ↪ Fin N)
    (Q : Circuit p) :
    multiQubitCount (Circuit.mapWires e Q) = multiQubitCount Q := by
  rw [multiQubitCount_eq, multiQubitCount_eq, Circuit.mapWires, List.countP_map]
  rfl

private lemma multiQubitCount_cons {N : ℕ} (g : PlacedGate N) (C : Circuit N) :
    multiQubitCount (g :: C) = multiQubitCount C + if 2 ≤ g.arity then 1 else 0 := by
  simp only [multiQubitCount, List.countP_cons, decide_eq_true_eq]

/-- Set of all qubits touched by at least one multi-qubit (`arity ≥ 2`) gate. -/
@[expose] def multiQubitWires {N : ℕ} : Circuit N → Finset (Fin N)
  | [] => ∅
  | g :: C =>
      if 2 ≤ g.arity then Finset.univ.image g.wires ∪ multiQubitWires C else multiQubitWires C

theorem mem_multiQubitWires_iff {N : ℕ} {Q : Circuit N} {q : Fin N} :
    q ∈ multiQubitWires Q ↔ ∃ g ∈ Q, 2 ≤ g.arity ∧ ∃ i, g.wires i = q := by
  induction Q with
  | nil => simp [multiQubitWires]
  | cons g C ih =>
    simp only [multiQubitWires, List.mem_cons]
    split_ifs with h2
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, ih]
      exact ⟨fun h => h.elim (fun ⟨i, hi⟩ => ⟨g, Or.inl rfl, h2, i, hi⟩)
          (fun ⟨g', hg', h'⟩ => ⟨g', Or.inr hg', h'⟩),
        fun ⟨g', hg', h2', hi⟩ => hg'.elim (· ▸ Or.inl hi) (fun hc => Or.inr ⟨g', hc, h2', hi⟩)⟩
    · simp only [ih]
      exact ⟨fun ⟨g', hg', h'⟩ => ⟨g', Or.inr hg', h'⟩,
        fun ⟨g', hg', h2', hi⟩ =>
          hg'.elim (fun h => absurd (h ▸ h2') h2) (fun hc => ⟨g', hc, h2', hi⟩)⟩

theorem card_multiQubitWires_le {N r : ℕ} {Q : Circuit N} (hr : ∀ g ∈ Q, g.arity ≤ r) :
    (multiQubitWires Q).card ≤ r * multiQubitCount Q := by
  induction Q with
  | nil => simp [multiQubitWires, multiQubitCount]
  | cons g C ih =>
    have hC := ih fun _ hg' => hr _ (List.mem_cons_of_mem _ hg')
    have hg : g.arity ≤ r := hr g (List.mem_cons_self ..)
    rw [multiQubitWires, multiQubitCount_cons]
    split_ifs with h2
    · have himg : (Finset.univ.image g.wires).card ≤ r :=
        Finset.card_image_le.trans (by simpa using hg)
      have hunion := Finset.card_union_le (Finset.univ.image g.wires) (multiQubitWires C)
      linarith
    · simpa using hC

/-- The active qubits of a circuit `Q` with measured/projected qubits `O`: all qubits touched by
multi-qubit gates together with `O`. -/
@[expose] def activeWires {N : ℕ} (Q : Circuit N) (O : Finset (Fin N)) : Finset (Fin N) :=
  multiQubitWires Q ∪ O

theorem activeWires_eq {N : ℕ} (Q : Circuit N) (O : Finset (Fin N)) :
    activeWires Q O = multiQubitWires Q ∪ O := by rfl

theorem mem_activeWires_iff {N : ℕ} {Q : Circuit N} {O : Finset (Fin N)} {q : Fin N} :
    q ∈ activeWires Q O ↔ (∃ g ∈ Q, 2 ≤ g.arity ∧ ∃ i, g.wires i = q) ∨ q ∈ O := by
  rw [activeWires, Finset.mem_union, mem_multiQubitWires_iff]

/-- Active qubit count bound: `|activeWires Q O| ≤ r * s₂ + |O|`, independent of ancilla count. -/
theorem card_activeWires_le {N r : ℕ} {Q : Circuit N} (O : Finset (Fin N))
    (hr : ∀ g ∈ Q, g.arity ≤ r) :
    (activeWires Q O).card ≤ r * multiQubitCount Q + O.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_right (card_multiQubitWires_le hr) _)

/-- Predicate picking active gates (`arity ≥ 1` with all wires inside `A`). -/
@[expose] def isActiveGate {N : ℕ} (A : Finset (Fin N)) (g : PlacedGate N) : Bool :=
  decide (1 ≤ g.arity ∧ ∀ i, g.wires i ∈ A)

theorem isActiveGate_eq {N : ℕ} (A : Finset (Fin N)) (g : PlacedGate N) :
    isActiveGate A g = decide (1 ≤ g.arity ∧ ∀ i, g.wires i ∈ A) := by rfl

private lemma inactive_wire_notMem {N : ℕ} {A : Finset (Fin N)} {Q : Circuit N}
    (hmulti : multiQubitWires Q ⊆ A) {g : PlacedGate N} (hg : g ∈ Q)
    (hinact : isActiveGate A g = false) (i : Fin g.arity) : g.wires i ∉ A := by
  intro hiA
  have hnot : ¬(1 ≤ g.arity ∧ ∀ j, g.wires j ∈ A) := by
    simpa only [isActiveGate, decide_eq_false_iff_not] using hinact
  by_cases h2 : 2 ≤ g.arity
  · exact hnot ⟨by omega, fun j => hmulti (mem_multiQubitWires_iff.mpr ⟨g, hg, h2, j, rfl⟩)⟩
  · have hpos : 0 < g.arity := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ i)
    exact hnot ⟨hpos, fun j => Fin.ext (show (j : ℕ) = i by omega) ▸ hiA⟩

/-- Splitting `Circuit.matrix Q` into its inactive gates followed by its active gates when every
multi-qubit gate wire lies inside `A`. -/
theorem circuit_matrix_split_active {N : ℕ} (A : Finset (Fin N)) (Q : Circuit N)
    (hmulti : multiQubitWires Q ⊆ A) :
    Circuit.matrix Q = Circuit.matrix (Q.filter (fun g => !isActiveGate A g)) *
      Circuit.matrix (Q.filter (isActiveGate A)) := by
  induction Q with
  | nil => simp
  | cons g C ih =>
    have hmultiC : multiQubitWires C ⊆ A := fun _ hq => hmulti <|
      let ⟨g', hg', h'⟩ := mem_multiQubitWires_iff.mp hq
      mem_multiQubitWires_iff.mpr ⟨g', List.mem_cons_of_mem _ hg', h'⟩
    rw [Circuit.matrix_cons, ih hmultiC]
    cases ha : isActiveGate A g
    · simp only [List.filter_cons, ha, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        Circuit.matrix_cons]
      have hcomm : Circuit.matrix (C.filter (isActiveGate A)) * g.matrix =
          g.matrix * Circuit.matrix (C.filter (isActiveGate A)) :=
        Circuit.matrix_comm_gate_of_disjoint fun g' hg' i j hij =>
          inactive_wire_notMem hmulti (List.mem_cons_self ..) ha j <|
            hij ▸ (of_decide_eq_true (List.mem_filter.mp hg').2).2 i
      rw [mul_assoc, hcomm, ← mul_assoc]
    · simp only [List.filter_cons, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Circuit.matrix_cons, mul_assoc]

/-- Canonical order embedding of an active-qubit set `A : Finset (Fin N)` into `Fin N`. -/
@[expose] def activeEmb {N : ℕ} (A : Finset (Fin N)) : Fin A.card ↪ Fin N :=
  (A.orderEmbOfFin rfl).toEmbedding

/-- `activeEmb A` is strictly monotone. -/
theorem activeEmb_strictMono {N : ℕ} (A : Finset (Fin N)) : StrictMono (activeEmb A) :=
  (A.orderEmbOfFin rfl).strictMono

theorem activeEmb_mem {N : ℕ} (A : Finset (Fin N)) (i : Fin A.card) :
    activeEmb A i ∈ A :=
  Finset.orderEmbOfFin_mem A rfl i

theorem exists_activeEmb_eq {N : ℕ} (A : Finset (Fin N)) {q : Fin N} (hq : q ∈ A) :
    ∃ i : Fin A.card, activeEmb A i = q := by
  have hr : Set.range (A.orderEmbOfFin rfl) = (A : Set (Fin N)) :=
    Finset.range_orderEmbOfFin A rfl
  have hq' : q ∈ Set.range (A.orderEmbOfFin rfl) := hr.symm ▸ hq
  exact hq'

/-- Restrict a placed gate `g` whose wires all lie in `A` to the reduced register `Fin A.card`. -/
@[expose] noncomputable def restrictGate {N : ℕ} (A : Finset (Fin N)) (g : PlacedGate N)
    (hg : ∀ i, g.wires i ∈ A) : PlacedGate A.card :=
  ⟨g.arity, g.gate,
    ⟨fun i => (exists_activeEmb_eq A (hg i)).choose, fun i j hij => by
      have hi := (exists_activeEmb_eq A (hg i)).choose_spec
      have hj := (exists_activeEmb_eq A (hg j)).choose_spec
      exact g.wires.injective (hi.symm.trans ((congrArg (activeEmb A) hij).trans hj))⟩⟩

private lemma mapWires_restrictGate {N : ℕ} (A : Finset (Fin N)) (g : PlacedGate N)
    (hg : ∀ i, g.wires i ∈ A) :
    (restrictGate A g hg).mapWires (activeEmb A) = g := by
  rcases g with ⟨arity, gate, wires⟩
  simp only [PlacedGate.mapWires, restrictGate, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  apply Function.Embedding.ext
  intro i
  exact (exists_activeEmb_eq A (hg i)).choose_spec

/-- Restricting a circuit `Q` to its active gates on the reduced register `Fin A.card`. -/
@[expose] noncomputable def restrictCircuit {N : ℕ} (A : Finset (Fin N)) :
    Circuit N → Circuit A.card
  | [] => []
  | g :: C =>
      if h : 1 ≤ g.arity ∧ ∀ i, g.wires i ∈ A then
        restrictGate A g h.2 :: restrictCircuit A C
      else
        restrictCircuit A C

theorem mapWires_restrictCircuit {N : ℕ} (A : Finset (Fin N)) (Q : Circuit N) :
    Circuit.mapWires (activeEmb A) (restrictCircuit A Q) = Q.filter (isActiveGate A) := by
  induction Q with
  | nil => rfl
  | cons g C ih =>
    simp only [restrictCircuit, List.filter_cons, isActiveGate]
    by_cases h : 1 ≤ g.arity ∧ ∀ i, g.wires i ∈ A
    · simp only [h, implies_true, and_self, ↓reduceDIte, decide_true, ↓reduceIte,
        Circuit.mapWires_cons, mapWires_restrictGate, ih]
    · simp only [h, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

private lemma mem_filter_of_mem_restrictCircuit {N : ℕ} (A : Finset (Fin N)) {Q : Circuit N}
    {g : PlacedGate A.card} (hg : g ∈ restrictCircuit A Q) :
    g.mapWires (activeEmb A) ∈ Q ∧ isActiveGate A (g.mapWires (activeEmb A)) = true := by
  have hmem : g.mapWires (activeEmb A) ∈ Circuit.mapWires (activeEmb A) (restrictCircuit A Q) :=
    List.mem_map_of_mem hg
  rw [mapWires_restrictCircuit, List.mem_filter] at hmem
  exact hmem

theorem restrictCircuit_arity_pos {N : ℕ} (A : Finset (Fin N)) (Q : Circuit N) :
    ∀ g ∈ restrictCircuit A Q, 1 ≤ g.arity := fun _ hg => by
  have h := (mem_filter_of_mem_restrictCircuit A hg).2
  rw [isActiveGate, decide_eq_true_iff] at h
  exact h.1

theorem restrictCircuit_arity_le {N r : ℕ} (A : Finset (Fin N)) {Q : Circuit N}
    (hr : ∀ g ∈ Q, g.arity ≤ r) :
    ∀ g ∈ restrictCircuit A Q, g.arity ≤ r :=
  fun _ hg => hr _ (mem_filter_of_mem_restrictCircuit A hg).1

theorem restrictCircuit_multiQubitCount {N : ℕ} (A : Finset (Fin N)) {Q : Circuit N}
    (hmulti : multiQubitWires Q ⊆ A) :
    multiQubitCount (restrictCircuit A Q) = multiQubitCount Q := by
  rw [← multiQubitCount_mapWires (activeEmb A), mapWires_restrictCircuit,
    multiQubitCount, multiQubitCount, List.countP_filter]
  refine List.countP_congr fun g hg => ?_
  simp only [Bool.and_eq_true, decide_eq_true_iff, isActiveGate]
  exact ⟨And.left, fun h2 => ⟨h2, by omega, fun i =>
    hmulti (mem_multiQubitWires_iff.mpr ⟨g, hg, h2, i, rfl⟩)⟩⟩

theorem restrictCircuit_hasEntriesIn {N : ℕ} {R : Subring ℂ} (A : Finset (Fin N)) {Q : Circuit N}
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    ∀ g ∈ restrictCircuit A Q,
      HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
  fun _ hg => hQ _ (mem_filter_of_mem_restrictCircuit A hg).1

/-- Filtering out all inactive gates (off `A`) preserves `projProb` identically (`V† V = I`). -/
theorem projProb_filter_active {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O A : Finset (Fin N)) (target : Fin N → Bool)
    (hOA : O ⊆ A) (hmulti : multiQubitWires Q ⊆ A) :
    projProb Q x O target = projProb (Q.filter (isActiveGate A)) x O target := by
  let Q_act : Circuit N := Q.filter (isActiveGate A)
  let Q_inact : Circuit N := Q.filter (fun g => !isActiveGate A g)
  have hinact_agree : ∀ z v : Fin N → Bool,
      (Circuit.matrix Q_inact : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z v ≠ 0 →
      ((∀ q ∈ O, z q = target q) ↔ (∀ q ∈ O, v q = target q)) := fun z v hzv => by
    have heq : ∀ q ∈ O, z q = v q := fun q hq => by
      by_contra hne
      exact hzv (Circuit.matrix_eq_zero_of_ne (fun g hg i hi =>
        inactive_wire_notMem hmulti (List.mem_filter.mp hg).1
          (by simpa using (List.mem_filter.mp hg).2) i (hi ▸ hOA hq)) hne)
    exact ⟨fun h q hq => heq q hq ▸ h q hq, fun h q hq => (heq q hq).symm ▸ h q hq⟩
  have hproj_norm (C : Circuit N) :
      projProb C x O target =
        ((‖projOutcomes (fun z => ∀ q ∈ O, z q = target q) (C.run x)‖ ^ 2 : ℝ) : ℂ) := by
    rw [projProb_eq_sum_norm_sq, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [projOutcomes_apply]
    split_ifs <;> simp
  have hrun : Q.run x = Q_inact.eval (Q_act.run x) := by
    simp only [Circuit.run, Circuit.eval, circuit_matrix_split_active A Q hmulti, unitaryEquiv_mul,
      Q_inact, Q_act]
  rw [hproj_norm Q, hproj_norm Q_act, hrun, ← Circuit.eval_projOutcomes _ hinact_agree,
    Circuit.norm_eval]

/-- **Inactive-ancilla elimination:** for any active-qubit superset `A` containing `O` and all
multi-qubit wires of `Q`, all inactive qubits drop out identically (`V† V = I`), preserving
`projProb` exactly on `Fin A.card` qubits. -/
theorem projProb_restrictCircuit {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O A : Finset (Fin N)) (target : Fin N → Bool)
    (hOA : O ⊆ A) (hmulti : multiQubitWires Q ⊆ A) :
    projProb Q x O target =
      projProb (restrictCircuit A Q) (x ∘ activeEmb A)
        (Finset.univ.filter fun i : Fin A.card => activeEmb A i ∈ O)
        (target ∘ activeEmb A) := by
  let O' : Finset (Fin A.card) := Finset.univ.filter fun i => activeEmb A i ∈ O
  let f : (Fin A.card → Bool) → ℂ := fun z =>
    if ∀ i ∈ O', z i = (target ∘ activeEmb A) i then
      star ((Circuit.matrix (restrictCircuit A Q) : Matrix _ _ ℂ) z (x ∘ activeEmb A)) *
        (Circuit.matrix (restrictCircuit A Q) : Matrix _ _ ℂ) z (x ∘ activeEmb A)
    else 0
  rw [projProb_filter_active Q x O A target hOA hmulti, projProb, projProb,
    ← mapWires_restrictCircuit A Q]
  refine (Finset.sum_congr rfl fun z _ => ?_).trans (sum_agreeOff_comp (R := ℂ) (activeEmb A) x f)
  have hOiff :
      (∀ q ∈ O, z q = target q) ↔ ∀ i ∈ O', (z ∘ activeEmb A) i = (target ∘ activeEmb A) i := by
    simp only [O', Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    refine ⟨fun h i hi => h _ hi, fun h q hq => ?_⟩
    obtain ⟨i, rfl⟩ := exists_activeEmb_eq A (hOA hq)
    exact h i hq
  rw [Circuit.matrix_mapWires, if_congr hOiff rfl rfl]
  dsimp only [f]
  split_ifs <;> simp

/-! ### 1-qubit gate fusion -/

private lemma hasEntriesIn_singleLayer {d : ℕ} {R : Subring ℂ} {V : Fin d → Gate 1}
    (hV : ∀ i, HasEntriesIn R (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) :
    HasEntriesIn R (singleLayer V : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) := fun y x => by
  rw [singleLayer_apply]
  exact prod_mem fun i _ => hV i _ _

private lemma placed_oneQubit_mul_singleLayer {k : ℕ} (q : Fin k) (U : Gate 1)
    (w : Fin 1 ↪ Fin k) (hw : w 0 = q) (buf : Fin k → Gate 1) :
    place w U * singleLayer buf = singleLayer (Function.update buf q (U * buf q)) := by
  have hU : U = singleLayer (fun _ : Fin 1 => U) := Subtype.ext <| by
    ext y x
    rw [singleLayer_apply, Fin.prod_univ_one,
      show (fun _ : Fin 1 => y 0) = y from funext fun i => by rw [Fin.eq_zero i],
      show (fun _ : Fin 1 => x 0) = x from funext fun i => by rw [Fin.eq_zero i]]
  conv_lhs => rw [hU]
  rw [place_singleLayer, singleLayer_mul]
  congr 1
  funext j
  by_cases hj : j = q
  · subst hj
    rw [Function.update_self, ← hw, w.injective.extend_apply]
  · rw [Function.update_of_ne hj,
      Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hj (by rw [← hi, Fin.eq_zero i, hw])), one_mul]

private lemma placed_multiQubit_mul_singleLayer {k d : ℕ} (U : Gate d) (w : Fin d ↪ Fin k)
    (buf : Fin k → Gate 1) :
    place w U * singleLayer buf =
      singleLayer (fun q => if ∃ i, w i = q then 1 else buf q) *
        place w (U * singleLayer (fun i => buf (w i))) := by
  let buf_off : Fin k → Gate 1 := fun q => if ∃ i, w i = q then 1 else buf q
  have hsplit : singleLayer buf =
      singleLayer buf_off * place w (singleLayer (fun i => buf (w i))) := by
    rw [place_singleLayer, singleLayer_mul]
    congr 1
    funext q
    by_cases hq : ∃ i, w i = q
    · obtain ⟨i, rfl⟩ := hq
      simp only [buf_off, ite_eq_left (show ∃ j, w j = w i from ⟨i, rfl⟩),
        w.injective.extend_apply, one_mul]
    · simp only [buf_off, ite_eq_right hq, Function.extend_apply' _ _ _ hq, mul_one]
  have hcomm : place w U * singleLayer buf_off = singleLayer buf_off * place w U := by
    let L : List (Fin k) := (List.finRange k).filter fun q => decide (¬∃ i, w i = q)
    have hL : singleLayer buf_off =
        Circuit.matrix (L.map fun q => ⟨1, buf q, singleWireEmb q⟩) := by
      rw [singleLayer_map_eq buf L ((List.nodup_finRange k).filter _)]
      congr 1
      funext q
      by_cases hq : ∃ i, w i = q <;> simp [buf_off, L, hq]
    rw [hL]
    exact (Circuit.matrix_comm_gate_of_disjoint (g := ⟨d, U, w⟩) fun g₁ hg₁ i j h => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg₁
      exact (by simpa [L] using hq : ¬∃ a, w a = q) ⟨j, by simpa using h.symm⟩).symm
  rw [hsplit, ← mul_assoc, hcomm, mul_assoc, ← map_mul]

/-- Recursive buffer-carrying pass for `fuseOneQubit`. -/
@[expose] noncomputable def fuseLoop {k : ℕ} (buf : Fin k → Gate 1) : Circuit k → Circuit k
  | [] => singleLayerCircuit buf
  | ⟨1, U, w⟩ :: tail =>
      fuseLoop (Function.update buf (w 0) (U * buf (w 0))) tail
  | ⟨arity, U, w⟩ :: tail =>
      ⟨arity, U * singleLayer (fun i => buf (w i)), w⟩ ::
        fuseLoop (fun q => if ∃ i, w i = q then 1 else buf q) tail

/-- **1-qubit gate fusion:** absorbs arbitrarily many 1-qubit gates into adjacent multi-qubit
gates plus a single final 1-qubit layer of `k` gates. -/
@[expose] noncomputable def fuseOneQubit {k : ℕ} (C : Circuit k) : Circuit k :=
  fuseLoop (fun _ => 1) C

/-- Fusing the empty circuit produces the single identity layer on `k` qubits. -/
theorem fuseOneQubit_nil (k : ℕ) :
    fuseOneQubit ([] : Circuit k) = singleLayerCircuit (fun _ => 1) := by rfl

private lemma fuseLoop_multiQubitCount {k : ℕ} (buf : Fin k → Gate 1) (C : Circuit k) :
    multiQubitCount (fuseLoop buf C) = multiQubitCount C := by
  induction C generalizing buf with
  | nil => simp [fuseLoop, multiQubitCount, singleLayerCircuit_eq]
  | cons g tail ih =>
    rcases g with ⟨arity, U, w⟩
    match arity with
    | 0 => simpa [fuseLoop, multiQubitCount_cons] using ih buf
    | 1 => simpa [fuseLoop, multiQubitCount_cons] using ih _
    | d + 2 => simpa [fuseLoop, multiQubitCount_cons] using ih _

/-- 1-qubit gate fusion preserves `multiQubitCount` without requiring `1 ≤ g.arity`. -/
theorem multiQubitCount_fuseOneQubit {k : ℕ} (C : Circuit k) :
    multiQubitCount (fuseOneQubit C) = multiQubitCount C :=
  fuseLoop_multiQubitCount (fun _ => 1) C

private lemma fuseLoop_matrix {k : ℕ} (buf : Fin k → Gate 1) (C : Circuit k) :
    (fuseLoop buf C).matrix = Circuit.matrix C * singleLayer buf := by
  induction C generalizing buf with
  | nil => rw [fuseLoop, ← singleLayer_eq_matrix, Circuit.matrix_nil, one_mul]
  | cons g tail ih =>
    rcases g with ⟨arity, U, w⟩
    match arity with
    | 1 =>
      simp only [fuseLoop, Circuit.matrix_cons, PlacedGate.matrix]
      rw [ih, ← placed_oneQubit_mul_singleLayer (w 0) U w rfl, mul_assoc]
    | 0 | d + 2 =>
      simp only [fuseLoop, Circuit.matrix_cons, PlacedGate.matrix]
      rw [ih, mul_assoc, ← placed_multiQubit_mul_singleLayer, ← mul_assoc]

/-- 1-qubit gate fusion preserves the circuit unitary exactly. -/
theorem fuseOneQubit_matrix {k : ℕ} (C : Circuit k) :
    (fuseOneQubit C).matrix = C.matrix := by
  rw [fuseOneQubit, fuseLoop_matrix, singleLayer_one, mul_one]

private lemma fuseLoop_length {k : ℕ} (buf : Fin k → Gate 1) {C : Circuit k}
    (hpos : ∀ g ∈ C, 1 ≤ g.arity) :
    (fuseLoop buf C).length = multiQubitCount C + k := by
  induction C generalizing buf with
  | nil => simp [fuseLoop, multiQubitCount]
  | cons g tail ih =>
    have htail := fun g' hg' => hpos g' (List.mem_cons_of_mem _ hg')
    have hg : 1 ≤ g.arity := hpos g (List.mem_cons_self ..)
    rcases g with ⟨arity, U, w⟩
    match arity with
    | 0 => exact absurd hg (by simp)
    | 1 =>
      rw [fuseLoop, multiQubitCount_cons, ih _ htail]
      rfl
    | d + 2 =>
      simp only [fuseLoop, List.length_cons, multiQubitCount_cons, ih _ htail,
        show 2 ≤ d + 2 by omega, ↓reduceIte]
      omega

/-- Fused circuit gate count is `s₂ + k`, completely independent of the number of 1-qubit gates. -/
theorem fuseOneQubit_length {k : ℕ} {C : Circuit k} (hpos : ∀ g ∈ C, 1 ≤ g.arity) :
    (fuseOneQubit C).length = multiQubitCount C + k :=
  fuseLoop_length (fun _ => 1) hpos

private lemma fuseLoop_invariant {k : ℕ}
    (P1 : Gate 1 → Prop) (P : PlacedGate k → Prop)
    (h1 : P1 1)
    (hmul1 : ∀ (U V : Gate 1) (w : Fin 1 ↪ Fin k), P ⟨1, U, w⟩ → P1 V → P1 (U * V))
    (hsing : ∀ q (V : Gate 1), P1 V → P ⟨1, V, singleWireEmb q⟩)
    (hfuse : ∀ {d} (U : Gate d) (w : Fin d ↪ Fin k) (W : Fin d → Gate 1),
      P ⟨d, U, w⟩ → (∀ i, P1 (W i)) → P ⟨d, U * singleLayer W, w⟩)
    (buf : Fin k → Gate 1) (hbuf : ∀ q, P1 (buf q))
    {C : Circuit k} (hC : ∀ g ∈ C, P g) :
    ∀ g ∈ fuseLoop buf C, P g := by
  induction C generalizing buf with
  | nil =>
    intro g hg
    simp only [fuseLoop, singleLayerCircuit_eq] at hg
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    exact hsing q _ (hbuf q)
  | cons g tail ih =>
    have htail := fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')
    have hg := hC g (List.mem_cons_self ..)
    rcases g with ⟨arity, U, w⟩
    match arity with
    | 1 =>
      refine ih _ (fun q => ?_) htail
      by_cases hq : q = w 0
      · subst hq
        rw [Function.update_self]
        exact hmul1 U (buf (w 0)) w hg (hbuf _)
      · rw [Function.update_of_ne hq]
        exact hbuf q
    | 0 | d + 2 =>
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hmem
      · exact hfuse U w _ hg fun i => hbuf (w i)
      · refine ih _ (fun q => ?_) htail g' hmem
        split_ifs
        exacts [h1, hbuf q]

theorem fuseOneQubit_arity_le {k r : ℕ} (hr1 : 1 ≤ r) {C : Circuit k}
    (hr : ∀ g ∈ C, g.arity ≤ r) :
    ∀ g ∈ fuseOneQubit C, g.arity ≤ r :=
  fuseLoop_invariant (fun _ => True) (fun g => g.arity ≤ r) trivial
    (fun _ _ _ _ _ => trivial) (fun _ _ _ => hr1) (fun _ _ _ h _ => h)
    (fun _ => 1) (fun _ => trivial) hr

private lemma fuseLoop_sum_arity_le {k r : ℕ} (buf : Fin k → Gate 1) {C : Circuit k}
    (hr : ∀ g ∈ C, g.arity ≤ r) :
    ((fuseLoop buf C).map PlacedGate.arity).sum ≤ r * multiQubitCount C + k := by
  induction C generalizing buf with
  | nil => simp [fuseLoop, singleLayerCircuit_eq, multiQubitCount, Function.comp_def]
  | cons g tail ih =>
    have htail := fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
    have hg : g.arity ≤ r := hr g (List.mem_cons_self ..)
    rcases g with ⟨arity, U, w⟩
    match arity with
    | 0 =>
      simp only [fuseLoop, multiQubitCount_cons, List.map_cons, List.sum_cons, zero_add]
      simpa using ih _ htail
    | 1 =>
      simp only [fuseLoop, multiQubitCount_cons]
      simpa using ih _ htail
    | d + 2 =>
      simp only [fuseLoop, multiQubitCount_cons, List.map_cons, List.sum_cons,
        show 2 ≤ d + 2 by omega, ↓reduceIte]
      have hih := ih (fun q => if ∃ i, w i = q then 1 else buf q) htail
      linarith

theorem fuseOneQubit_sum_arity_le {k r : ℕ} {C : Circuit k}
    (hr : ∀ g ∈ C, g.arity ≤ r) :
    ((fuseOneQubit C).map PlacedGate.arity).sum ≤ r * multiQubitCount C + k :=
  fuseLoop_sum_arity_le (fun _ => 1) hr

theorem fuseOneQubit_hasEntriesIn {k : ℕ} {R : Subring ℂ} {C : Circuit k}
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    ∀ g ∈ fuseOneQubit C,
      HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
  fuseLoop_invariant
    (fun V => HasEntriesIn R (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (fun g => HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    (HasEntriesIn.one R) (fun _ _ _ hU hV => hU.mul hV) (fun _ _ hV => hV)
    (fun _ _ _ hU hW => hU.mul (hasEntriesIn_singleLayer hW))
    (fun _ => 1) (fun _ => HasEntriesIn.one R) hC

/-! ### Sparse doubled ket–bra Boolean tensor network -/

/-- Vertices of the doubled ket–bra tensor network for a circuit of `L` gates on `k` qubits:
`L` ket gate vertices, `L` bra gate vertices, and `k` final glue/projection vertices. -/
inductive KetBraVertex (L k : ℕ) where
  | ket (t : Fin L)
  | bra (t : Fin L)
  | glue (q : Fin k)
  deriving DecidableEq

/-- Equivalence between `KetBraVertex L k` and `(Fin L ⊕ Fin L) ⊕ Fin k`. -/
@[expose] def ketBraVertexEquiv (L k : ℕ) : KetBraVertex L k ≃ (Fin L ⊕ Fin L) ⊕ Fin k where
  toFun
    | .ket t => .inl (.inl t)
    | .bra t => .inl (.inr t)
    | .glue q => .inr q
  invFun
    | .inl (.inl t) => .ket t
    | .inl (.inr t) => .bra t
    | .inr q => .glue q
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (t | t) | q <;> rfl

instance instFintypeKetBraVertex (L k : ℕ) : Fintype (KetBraVertex L k) :=
  Fintype.ofEquiv _ (ketBraVertexEquiv L k).symm

theorem card_ketBraVertex (L k : ℕ) :
    Fintype.card (KetBraVertex L k) = 2 * L + k := by
  rw [Fintype.card_congr (ketBraVertexEquiv L k)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Single-copy wire-occurrence edges: one Boolean edge per `(gate index t, local port i)`. -/
abbrev KetEdge {k : ℕ} (C : Circuit k) :=
  Σ t : Fin C.length, Fin (C.get t).arity

/-- Doubled ket–bra edges: a ket copy (`Sum.inl`) and a bra copy (`Sum.inr`). -/
abbrev KetBraEdge {k : ℕ} (C : Circuit k) :=
  KetEdge C ⊕ KetEdge C

private lemma sum_get_arity {k : ℕ} (C : Circuit k) :
    (∑ t : Fin C.length, (C.get t).arity) = (C.map PlacedGate.arity).sum := by
  induction C with
  | nil => simp
  | cons g C ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simpa [List.length_cons] using
      Fin.sum_univ_succ (fun t : Fin (C.length + 1) => ((g :: C).get t).arity)

private lemma card_ketEdge {k : ℕ} (C : Circuit k) :
    Fintype.card (KetEdge C) = (C.map PlacedGate.arity).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_get_arity C

theorem card_ketBraEdge {k : ℕ} (C : Circuit k) :
    Fintype.card (KetBraEdge C) = 2 * (C.map PlacedGate.arity).sum := by
  rw [Fintype.card_sum, card_ketEdge]
  omega

/-- Local port index of qubit `q` in gate `g`, or `none` if `q` is not wired to `g`. -/
@[expose] noncomputable def wirePort {k : ℕ} (g : PlacedGate k) (q : Fin k) :
    Option (Fin g.arity) :=
  Function.extend g.wires some (fun _ => none) q

private lemma wirePort_eq_some_iff {k : ℕ} (g : PlacedGate k) (q : Fin k) (i : Fin g.arity) :
    wirePort g q = some i ↔ g.wires i = q := by
  unfold wirePort
  by_cases hex : ∃ j, g.wires j = q
  · obtain ⟨j, rfl⟩ := hex
    simp [g.wires.injective.extend_apply, g.wires.injective.eq_iff, eq_comm]
  · simp [Function.extend_apply' _ _ _ hex, show g.wires i ≠ q from fun h => hex ⟨i, h⟩]

/-- Most recent gate index `< bound` acting on qubit `q`, or `none` if none exists. -/
@[expose] def prevGate {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ) : Option (Fin C.length) :=
  let s := Finset.univ.filter fun t : Fin C.length =>
    (t : ℕ) < bound ∧ ∃ i, (C.get t).wires i = q
  if h : s.Nonempty then some (s.max' h) else none

/-- Earliest gate index `> t` acting on qubit `q`, or `none` if none exists. -/
@[expose] def nextGate {k : ℕ} (C : Circuit k) (q : Fin k) (t : Fin C.length) :
    Option (Fin C.length) :=
  let s := Finset.univ.filter fun u : Fin C.length =>
    t < u ∧ ∃ i, (C.get u).wires i = q
  if h : s.Nonempty then some (s.min' h) else none

private lemma optPick_eq_some_iff {α : Type*} {r : α → α → Prop}
    (hanti : ∀ {a b}, r a b → r b a → a = b) (s : Finset α)
    (pick : s.Nonempty → α) (hmem : ∀ h, pick h ∈ s)
    (hext : ∀ (h : s.Nonempty) y, y ∈ s → r y (pick h)) (x : α) :
    (if h : s.Nonempty then some (pick h) else none) = some x ↔
      x ∈ s ∧ ∀ y ∈ s, r y x := by
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun hx => hx ▸ ⟨hmem h, hext h⟩,
      fun ⟨hx, hall⟩ => hanti (hall _ (hmem h)) (hext h x hx)⟩
  · exact ⟨by simp, fun ⟨hx, _⟩ => absurd ⟨x, hx⟩ h⟩

private lemma optPick_eq_none_iff {α : Type*} (s : Finset α) (pick : s.Nonempty → α) :
    (if h : s.Nonempty then some (pick h) else none) = none ↔ ∀ y, y ∉ s := by
  split_ifs with h
  · exact ⟨by simp, fun hall => let ⟨y, hy⟩ := h; absurd hy (hall y)⟩
  · exact ⟨fun _ y hy => h ⟨y, hy⟩, fun _ => rfl⟩

private lemma prevGate_eq_some_iff {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ)
    (t' : Fin C.length) :
    prevGate C q bound = some t' ↔
      (t' : ℕ) < bound ∧ (∃ i, (C.get t').wires i = q) ∧
        ∀ u : Fin C.length, (u : ℕ) < bound → (∃ i, (C.get u).wires i = q) → u ≤ t' := by
  rw [prevGate, optPick_eq_some_iff le_antisymm _ _ (Finset.max'_mem _)
    (fun _ y hy => Finset.le_max' _ y hy)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp, and_assoc]

private lemma prevGate_eq_none_iff {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ) :
    prevGate C q bound = none ↔
      ∀ u : Fin C.length, (u : ℕ) < bound → ∀ i, (C.get u).wires i ≠ q := by
  rw [prevGate, optPick_eq_none_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]

private lemma nextGate_eq_some_iff {k : ℕ} (C : Circuit k) (q : Fin k) (t u : Fin C.length) :
    nextGate C q t = some u ↔
      t < u ∧ (∃ i, (C.get u).wires i = q) ∧
        ∀ v : Fin C.length, t < v → (∃ i, (C.get v).wires i = q) → u ≤ v := by
  rw [nextGate, optPick_eq_some_iff (r := fun a b => b ≤ a) (fun h1 h2 => le_antisymm h2 h1) _ _
    (Finset.min'_mem _) (fun _ y hy => Finset.min'_le _ y hy)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp, and_assoc]

private lemma nextGate_eq_none_iff {k : ℕ} (C : Circuit k) (q : Fin k) (t : Fin C.length) :
    nextGate C q t = none ↔
      ∀ v : Fin C.length, t < v → ∀ i, (C.get v).wires i ≠ q := by
  rw [nextGate, optPick_eq_none_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]

private lemma prevGate_nextGate_duality {k : ℕ} (C : Circuit k) (q : Fin k)
    (t t' : Fin C.length) (ht : ∃ i, (C.get t).wires i = q) :
    prevGate C q t = some t' ↔
      (∃ i', (C.get t').wires i' = q) ∧ nextGate C q t' = some t := by
  rw [prevGate_eq_some_iff, nextGate_eq_some_iff]
  refine ⟨fun ⟨hlt, ht'q, hmax⟩ => ⟨ht'q, hlt, ht, fun v htv hv => by
      by_contra hltv
      exact not_le_of_gt htv (hmax v (Nat.lt_of_not_le hltv) hv)⟩,
    fun ⟨ht'q, hlt, _, hmin⟩ => ⟨hlt, ht'q, fun u hut hu => by
      by_contra hltu
      exact not_le_of_gt (show u < t from hut) (hmin u (lt_of_not_ge hltu) hu)⟩⟩

private lemma lastGate_nextGate_none_duality {k : ℕ} (C : Circuit k) (q : Fin k)
    (t' : Fin C.length) :
    prevGate C q C.length = some t' ↔
      (∃ i', (C.get t').wires i' = q) ∧ nextGate C q t' = none := by
  rw [prevGate_eq_some_iff, nextGate_eq_none_iff]
  refine ⟨fun ⟨_, ht'q, hmax⟩ => ⟨ht'q, fun v htv i hi => not_le_of_gt htv (hmax v v.isLt ⟨i, hi⟩)⟩,
    fun ⟨ht'q, hnone⟩ => ⟨t'.isLt, ht'q, fun u _ ⟨i, hi⟩ => by
      by_contra hlt
      exact hnone u (lt_of_not_ge hlt) i hi⟩⟩

/-- Most recent wire-occurrence edge `(gate, port)` on qubit `q` strictly before `bound`. -/
@[expose] noncomputable def prevOcc {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ) :
    Option (KetEdge C) :=
  match prevGate C q bound with
  | none => none
  | some t' =>
      match wirePort (C.get t') q with
      | none => none
      | some i' => some ⟨t', i'⟩

private lemma prevOcc_eq_some_iff {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ)
    (e : KetEdge C) :
    prevOcc C q bound = some e ↔
      prevGate C q bound = some e.1 ∧ (C.get e.1).wires e.2 = q := by
  rcases e with ⟨t', i'⟩
  unfold prevOcc
  cases hg : prevGate C q bound with
  | none => simp
  | some u =>
    obtain ⟨j, hj⟩ := ((prevGate_eq_some_iff C q bound u).mp hg).2.1
    dsimp only
    rw [(wirePort_eq_some_iff _ _ _).mpr hj]
    simp only [Option.some.injEq, Sigma.mk.inj_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, hji⟩
      exact ⟨rfl, eq_of_heq hji ▸ hj⟩
    · rintro ⟨rfl, hw⟩
      exact ⟨rfl, heq_of_eq ((C.get u).wires.injective (hj.trans hw.symm))⟩

private lemma prevOcc_eq_none_iff {k : ℕ} (C : Circuit k) (q : Fin k) (bound : ℕ) :
    prevOcc C q bound = none ↔ prevGate C q bound = none := by
  unfold prevOcc
  cases hg : prevGate C q bound with
  | none => simp
  | some u =>
    obtain ⟨i, hi⟩ := ((prevGate_eq_some_iff C q bound u).mp hg).2.1
    dsimp only
    rw [(wirePort_eq_some_iff _ _ _).mpr hi]
    simp

/-- Bit value on qubit `q` immediately before gate `bound`, given initial state `x` and edge
assignment `w`. -/
@[expose] noncomputable def readWire {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (w : KetEdge C → Bool) (q : Fin k) (bound : ℕ) : Bool :=
  match prevOcc C q bound with
  | none => x q
  | some e => w e

/-- Input bit assignment for gate `t` read from previous wire occurrences or `x`. -/
@[expose] noncomputable def ketInBits {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (w : KetEdge C → Bool) (t : Fin C.length) : Fin (C.get t).arity → Bool :=
  fun i => readWire C x w ((C.get t).wires i) t

/-- Output bit assignment for gate `t` read from the wire-occurrence edges `w`. -/
@[expose] def ketOutBits {k : ℕ} {C : Circuit k} (w : KetEdge C → Bool)
    (t : Fin C.length) : Fin (C.get t).arity → Bool :=
  fun i => w ⟨t, i⟩

/-- Final bit assignment at the end of `C` read from the last occurrence on each qubit or `x`. -/
@[expose] noncomputable def ketFinalBits {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (w : KetEdge C → Bool) : Fin k → Bool :=
  fun q => readWire C x w q C.length

private noncomputable def ketProd {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (w : KetEdge C → Bool) : ℂ :=
  ∏ t : Fin C.length,
    ((C.get t).gate : Matrix (Fin (C.get t).arity → Bool) (Fin (C.get t).arity → Bool) ℂ)
      (ketOutBits w t) (ketInBits C x w t)

/-! #### Single-copy sparse path-sum contraction via `List.reverseRecOn` -/

private lemma get_append_left {k : ℕ} (C : Circuit k) (g : PlacedGate k)
    (t : Fin (C ++ [g]).length) (h : (t : ℕ) < C.length) :
    (C ++ [g]).get t = C.get ⟨t, h⟩ := by
  simp [List.get_eq_getElem, List.getElem_append_left h]

private lemma get_append_last {k : ℕ} (C : Circuit k) (g : PlacedGate k)
    (t : Fin (C ++ [g]).length) (h : (t : ℕ) = C.length) :
    (C ++ [g]).get t = g := by
  simp [List.get_eq_getElem, h]

private def ketEdgeAppendEquiv {k : ℕ} (C : Circuit k) (g : PlacedGate k) :
    KetEdge (C ++ [g]) ≃ KetEdge C ⊕ Fin g.arity where
  toFun e :=
    if h : (e.1 : ℕ) < C.length then
      .inl ⟨⟨e.1, h⟩, Fin.cast (congrArg PlacedGate.arity (get_append_left C g e.1 h)) e.2⟩
    else
      have hlen : (e.1 : ℕ) = C.length := by
        have hlt : (e.1 : ℕ) < C.length + 1 := by simpa using e.1.isLt
        omega
      .inr (Fin.cast (congrArg PlacedGate.arity (get_append_last C g e.1 hlen)) e.2)
  invFun
    | .inl e =>
      have hlt : (e.1 : ℕ) < (C ++ [g]).length := by simp [Nat.lt_succ_of_lt e.1.isLt]
      let t' : Fin (C ++ [g]).length := ⟨e.1, hlt⟩
      ⟨t', Fin.cast (congrArg PlacedGate.arity (get_append_left C g t' e.1.isLt).symm) e.2⟩
    | .inr i =>
      have hlt : C.length < (C ++ [g]).length := by simp
      let t' : Fin (C ++ [g]).length := ⟨C.length, hlt⟩
      ⟨t', Fin.cast (congrArg PlacedGate.arity (get_append_last C g t' rfl).symm) i⟩
  left_inv e := by
    rcases e with ⟨⟨t, ht⟩, i⟩
    by_cases h : t < C.length
    · simp [h]
    · have hlen : t = C.length := by
        have hlt : t < C.length + 1 := by simpa using ht
        omega
      subst hlen
      simp
  right_inv e := by
    rcases e with ⟨⟨t, ht⟩, i⟩ | i
    · simp [ht]
    · simp

private lemma gate_eval_cast {k : ℕ} {g₁ g₂ : PlacedGate k} (h : g₁ = g₂)
    (b₁ a₁ : Fin g₁.arity → Bool) (b₂ a₂ : Fin g₂.arity → Bool)
    (hb : ∀ i : Fin g₁.arity, b₁ i = b₂ (Fin.cast (congrArg PlacedGate.arity h) i))
    (ha : ∀ i : Fin g₁.arity, a₁ i = a₂ (Fin.cast (congrArg PlacedGate.arity h) i)) :
    (g₁.gate : Matrix (Fin g₁.arity → Bool) (Fin g₁.arity → Bool) ℂ) b₁ a₁ =
      (g₂.gate : Matrix (Fin g₂.arity → Bool) (Fin g₂.arity → Bool) ℂ) b₂ a₂ := by
  subst h
  have hb' : b₁ = b₂ := funext hb
  have ha' : a₁ = a₂ := funext ha
  rw [hb', ha']

private lemma wires_cast {k : ℕ} {g₁ g₂ : PlacedGate k} (h : g₁ = g₂) (i : Fin g₁.arity) :
    g₁.wires i = g₂.wires (Fin.cast (congrArg PlacedGate.arity h) i) := by
  subst h; rfl

private lemma append_wires_iff {k : ℕ} (C : Circuit k) (g : PlacedGate k)
    (u : Fin (C ++ [g]).length) (q : Fin k) :
    (∃ i, ((C ++ [g]).get u).wires i = q) ↔
      if h : (u : ℕ) < C.length then ∃ i, (C.get ⟨u, h⟩).wires i = q
      else ∃ i, g.wires i = q := by
  split_ifs with h
  · rw [get_append_left C g u h]
  · have hlen : (u : ℕ) = C.length := by
      have hlt : (u : ℕ) < C.length + 1 := by simpa using u.isLt
      omega
    rw [get_append_last C g u hlen]

private lemma readWire_append_le {k : ℕ} (C : Circuit k) (g : PlacedGate k)
    (x : Fin k → Bool) (w₀ : KetEdge C → Bool) (b : Fin g.arity → Bool)
    (q : Fin k) {bound : ℕ} (hbound : bound ≤ C.length) :
    readWire (C ++ [g]) x (Sum.elim w₀ b ∘ ketEdgeAppendEquiv C g) q bound =
      readWire C x w₀ q bound := by
  unfold readWire
  cases hocc : prevOcc C q bound with
  | none =>
    have hnone := (prevGate_eq_none_iff C q bound).mp ((prevOcc_eq_none_iff C q bound).mp hocc)
    rw [(prevOcc_eq_none_iff (C ++ [g]) q bound).mpr <|
      (prevGate_eq_none_iff _ _ _).mpr fun u hub i hi => by
      have huC : (u : ℕ) < C.length := lt_of_lt_of_le hub hbound
      obtain ⟨j, hj⟩ := (append_wires_iff C g u q).mp ⟨i, hi⟩ |> fun h => by simpa [huC] using h
      exact hnone ⟨u, huC⟩ hub j hj]
  | some e =>
    obtain ⟨hg, hw⟩ := (prevOcc_eq_some_iff C q bound e).mp hocc
    obtain ⟨hbt, _, hmax⟩ := (prevGate_eq_some_iff C q bound e.1).mp hg
    let e' : KetEdge (C ++ [g]) := (ketEdgeAppendEquiv C g).symm (.inl e)
    have hocc' : prevOcc (C ++ [g]) q bound = some e' := by
      rw [prevOcc_eq_some_iff, prevGate_eq_some_iff]
      have hget : (C ++ [g]).get e'.1 = C.get e.1 := get_append_left C g e'.1 e.1.isLt
      have hwe' : ((C ++ [g]).get e'.1).wires e'.2 = q := by
        rw [wires_cast hget]
        convert hw using 2
        exact Fin.ext rfl
      refine ⟨⟨hbt, ⟨e'.2, hwe'⟩, fun u hub hu => ?_⟩, hwe'⟩
      have huC : (u : ℕ) < C.length := lt_of_lt_of_le hub hbound
      exact hmax ⟨u, huC⟩ hub (by simpa [huC] using (append_wires_iff C g u q).mp hu)
    rw [hocc']
    simp [e']

private lemma ketFinalBits_append {k : ℕ} (C : Circuit k) (g : PlacedGate k)
    (x : Fin k → Bool) (w₀ : KetEdge C → Bool) (b : Fin g.arity → Bool) :
    ketFinalBits (C ++ [g]) x (Sum.elim w₀ b ∘ ketEdgeAppendEquiv C g) =
      glue g.wires b (ketFinalBits C x w₀) := by
  funext q
  change readWire (C ++ [g]) x (Sum.elim w₀ b ∘ ketEdgeAppendEquiv C g) q (C ++ [g]).length = _
  by_cases hq : ∃ i, g.wires i = q
  · obtain ⟨i, rfl⟩ := hq
    rw [glue_apply_emb]
    let e' : KetEdge (C ++ [g]) := (ketEdgeAppendEquiv C g).symm (.inr i)
    have hocc : prevOcc (C ++ [g]) (g.wires i) (C ++ [g]).length = some e' := by
      rw [prevOcc_eq_some_iff, prevGate_eq_some_iff]
      have hget : (C ++ [g]).get e'.1 = g := get_append_last C g e'.1 rfl
      have hwe' : ((C ++ [g]).get e'.1).wires e'.2 = g.wires i := by
        rw [wires_cast hget]
        congr 1
      refine ⟨⟨e'.1.isLt, ⟨e'.2, hwe'⟩, fun u _ _ => ?_⟩, hwe'⟩
      exact Nat.le_of_lt_succ (by simpa using u.isLt : (u : ℕ) < C.length + 1)
    rw [readWire, hocc]
    simp [e']
  · rw [glue_of_not g.wires b _ fun i hi => hq ⟨i, hi⟩]
    have hset :
        (Finset.univ.filter fun t : Fin (C ++ [g]).length =>
          (t : ℕ) < (C ++ [g]).length ∧ ∃ i, ((C ++ [g]).get t).wires i = q) =
        (Finset.univ.filter fun t : Fin (C ++ [g]).length =>
          (t : ℕ) < C.length ∧ ∃ i, ((C ++ [g]).get t).wires i = q) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, append_wires_iff]
      split_ifs with ht
      · exact ⟨fun ⟨_, h⟩ => ⟨ht, h⟩, fun ⟨_, h⟩ => ⟨t.isLt, h⟩⟩
      · exact ⟨fun ⟨_, h⟩ => absurd h hq, fun ⟨h, _⟩ => absurd h ht⟩
    have hgate : prevGate (C ++ [g]) q (C ++ [g]).length = prevGate (C ++ [g]) q C.length := by
      simp only [prevGate, hset]
    rw [readWire, prevOcc, hgate, ← prevOcc, ← readWire]
    exact readWire_append_le C g x w₀ b q le_rfl

private lemma ketProd_append {k : ℕ} (C : Circuit k) (g : PlacedGate k)
    (x : Fin k → Bool) (w₀ : KetEdge C → Bool) (b : Fin g.arity → Bool) :
    ketProd (C ++ [g]) x (Sum.elim w₀ b ∘ ketEdgeAppendEquiv C g) =
      (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)
        b (ketFinalBits C x w₀ ∘ g.wires) *
      ketProd C x w₀ := by
  let w : KetEdge (C ++ [g]) → Bool := Sum.elim w₀ b ∘ ketEdgeAppendEquiv C g
  let F : Fin (C ++ [g]).length → ℂ := fun t =>
    (((C ++ [g]).get t).gate : Matrix _ _ ℂ) (ketOutBits w t) (ketInBits (C ++ [g]) x w t)
  have hlen : (C ++ [g]).length = C.length + 1 := by simp
  change (∏ t, F t) = _
  rw [ketProd, Fintype.prod_equiv (finCongr hlen) F (fun t => F ((finCongr hlen).symm t))
      (fun t => congrArg F ((finCongr hlen).symm_apply_apply t).symm),
    Fin.prod_univ_castSucc, mul_comm]
  congr 1
  · let tLast : Fin (C ++ [g]).length := (finCongr hlen).symm (Fin.last C.length)
    have htLast : (tLast : ℕ) = C.length := by simp [tLast]
    have hget : (C ++ [g]).get tLast = g := get_append_last C g tLast htLast
    refine gate_eval_cast hget _ _ _ _ (fun i => ?_) (fun i => ?_)
    · simp only [ketOutBits, w, Function.comp_apply, ketEdgeAppendEquiv, Equiv.coe_fn_mk, tLast,
        finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        Sum.elim_inr]
    · simp only [ketInBits, Function.comp_apply, ketFinalBits]
      rw [wires_cast hget, htLast]
      exact readWire_append_le C g x w₀ b _ le_rfl
  · refine Finset.prod_congr rfl fun t _ => ?_
    let t' : Fin (C ++ [g]).length := (finCongr hlen).symm t.castSucc
    have ht' : (t' : ℕ) = (t : ℕ) := by simp [t']
    have hget : (C ++ [g]).get t' = C.get t := get_append_left C g t' (ht' ▸ t.isLt)
    refine gate_eval_cast hget _ _ _ _ (fun i => ?_) (fun i => ?_)
    · simp only [ketOutBits, w, Function.comp_apply, ketEdgeAppendEquiv, Equiv.coe_fn_mk, t',
        finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castSucc, t.isLt, ↓reduceDIte,
        Sum.elim_inl]
      exact congrArg w₀ (Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff rfl).mpr rfl))
    · simp only [ketInBits]
      rw [wires_cast hget, ht']
      exact readWire_append_le C g x w₀ b _ (le_of_lt t.isLt)

private lemma sum_ketProd_eq_matrix {k : ℕ} (C : Circuit k) (x z : Fin k → Bool) :
    (∑ w : KetEdge C → Bool, if ketFinalBits C x w = z then ketProd C x w else 0) =
      (Circuit.matrix C : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z x := by
  induction C using List.reverseRecOn generalizing z with
  | nil =>
    let w0 : KetEdge ([] : Circuit k) → Bool := fun e => Fin.elim0 e.1
    rw [Finset.sum_eq_single w0 (fun _ _ hne => absurd (funext fun e => Fin.elim0 e.1) hne)
      (fun h => absurd (Finset.mem_univ _) h)]
    have hfin : ketFinalBits ([] : Circuit k) x w0 = x :=
      funext fun q => by simp [ketFinalBits, readWire, prevOcc, prevGate]
    simp [hfin, ketProd, Matrix.one_apply, eq_comm]
  | append_singleton C g ih =>
    let eqv : (KetEdge (C ++ [g]) → Bool) ≃ (KetEdge C → Bool) × (Fin g.arity → Bool) :=
      (Equiv.arrowCongr (ketEdgeAppendEquiv C g) (Equiv.refl Bool)).trans
        (Equiv.sumArrowEquivProdArrow (KetEdge C) (Fin g.arity) Bool)
    have hsymm (p : (KetEdge C → Bool) × (Fin g.arity → Bool)) :
        eqv.symm p = Sum.elim p.1 p.2 ∘ ketEdgeAppendEquiv C g :=
      (Equiv.symm_apply_eq eqv).mpr <|
        Prod.ext (funext fun e => by simp [eqv]) (funext fun i => by simp [eqv])
    have hsum := Fintype.sum_equiv eqv.symm
      (fun p => if glue g.wires p.2 (ketFinalBits C x p.1) = z then
          (g.gate : Matrix _ _ ℂ) p.2 (ketFinalBits C x p.1 ∘ g.wires) * ketProd C x p.1 else 0)
      (fun w => if ketFinalBits (C ++ [g]) x w = z then ketProd (C ++ [g]) x w else 0)
      fun p => by rw [hsymm, ketFinalBits_append, ketProd_append]
    have hgate (u : Fin k → Bool) :
        (∑ b : Fin g.arity → Bool, if glue g.wires b u = z then
          (g.gate : Matrix _ _ ℂ) b (u ∘ g.wires) else 0) =
        (g.matrix : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) z u := by
      rw [PlacedGate.matrix_apply]
      have hiff (b : Fin g.arity → Bool) :
          glue g.wires b u = z ↔ AgreeOff g.wires z u ∧ b = z ∘ g.wires :=
        ⟨fun h => ⟨h ▸ agreeOff_glue g.wires b u, (h ▸ glue_comp g.wires b u).symm⟩,
          fun ⟨ha, hb⟩ => hb ▸ glue_comp_of_agreeOff ha⟩
      simp_rw [hiff]
      rw [if_congr (by simp [AgreeOff] : (∀ q, (¬∃ i, g.wires i = q) → z q = u q) ↔
        AgreeOff g.wires z u) rfl rfl]
      by_cases ha : AgreeOff g.wires z u <;> simp [ha]
    rw [← hsum, Fintype.sum_prod_type, Circuit.matrix_append, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, Submonoid.coe_mul, Matrix.mul_apply]
    simp_rw [← hgate, ← ih, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₀ _ => ?_
    rw [Finset.sum_eq_single (ketFinalBits C x w₀)
      (fun u _ hne => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [↓reduceIte]
    split_ifs <;> simp

/-! #### Doubled ket–bra `TensorNetwork` construction -/

/-- Source vertex of an edge in `ketBraNetwork`. -/
@[expose] def ketBraSrc {k : ℕ} {C : Circuit k} :
    KetBraEdge C → KetBraVertex C.length k
  | .inl e => .ket e.1
  | .inr e => .bra e.1

/-- Target vertex of an edge in `ketBraNetwork`. -/
@[expose] def ketBraTgt {k : ℕ} {C : Circuit k} :
    KetBraEdge C → KetBraVertex C.length k
  | .inl e =>
      match nextGate C ((C.get e.1).wires e.2) e.1 with
      | some u => .ket u
      | none => .glue ((C.get e.1).wires e.2)
  | .inr e =>
      match nextGate C ((C.get e.1).wires e.2) e.1 with
      | some u => .bra u
      | none => .glue ((C.get e.1).wires e.2)

private lemma ketInBits_congr_of_incident {k : ℕ} (C : Circuit k)
    (x : Fin k → Bool) (w₁ w₂ : KetBraEdge C → Bool) (t : Fin C.length)
    (mkE : KetEdge C → KetBraEdge C) (mkV : Fin C.length → KetBraVertex C.length k)
    (htgt : ∀ e : KetEdge C, nextGate C ((C.get e.1).wires e.2) e.1 = some t →
      ketBraTgt (mkE e) = mkV t)
    (hw : ∀ e, ketBraTgt e = mkV t → w₁ e = w₂ e) :
    ketInBits C x (fun e => w₁ (mkE e)) t = ketInBits C x (fun e => w₂ (mkE e)) t := by
  funext i
  simp only [ketInBits, readWire]
  cases hocc : prevOcc C ((C.get t).wires i) t with
  | none => rfl
  | some e =>
    obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C ((C.get t).wires i) t e).mp hocc
    have hnext := ((prevGate_nextGate_duality C ((C.get t).wires i) t e.1 ⟨i, rfl⟩).mp hpg).2
    exact hw (mkE e) (htgt e (hwe.symm ▸ hnext))

private lemma ketFinalBits_congr_of_glue {k : ℕ} (C : Circuit k)
    (x : Fin k → Bool) (w₁ w₂ : KetBraEdge C → Bool) (q : Fin k)
    (mkE : KetEdge C → KetBraEdge C)
    (htgt : ∀ e : KetEdge C, (C.get e.1).wires e.2 = q →
      nextGate C q e.1 = none → ketBraTgt (mkE e) = .glue q)
    (hw : ∀ e, ketBraTgt e = .glue q → w₁ e = w₂ e) :
    ketFinalBits C x (fun e => w₁ (mkE e)) q = ketFinalBits C x (fun e => w₂ (mkE e)) q := by
  simp only [ketFinalBits, readWire]
  cases hocc : prevOcc C q C.length with
  | none => rfl
  | some e =>
    obtain ⟨hpg, hwe⟩ := (prevOcc_eq_some_iff C q C.length e).mp hocc
    have hnext := ((lastGate_nextGate_none_duality C q e.1).mp hpg).2
    exact hw (mkE e) (htgt e hwe hnext)

private lemma ketBra_gate_bits_congr {k : ℕ} (C : Circuit k)
    (x : Fin k → Bool) (w₁ w₂ : KetBraEdge C → Bool) (t : Fin C.length)
    (mkE : KetEdge C → KetBraEdge C) (mkV : Fin C.length → KetBraVertex C.length k)
    (hsrc : ∀ i : Fin (C.get t).arity, ketBraSrc (mkE ⟨t, i⟩) = mkV t)
    (htgt : ∀ e : KetEdge C, nextGate C ((C.get e.1).wires e.2) e.1 = some t →
      ketBraTgt (mkE e) = mkV t)
    (hw : ∀ e, ketBraSrc e = mkV t ∨ ketBraTgt e = mkV t → w₁ e = w₂ e) :
    ketOutBits (fun e => w₁ (mkE e)) t = ketOutBits (fun e => w₂ (mkE e)) t ∧
      ketInBits C x (fun e => w₁ (mkE e)) t = ketInBits C x (fun e => w₂ (mkE e)) t :=
  ⟨funext fun i => hw (mkE ⟨t, i⟩) (Or.inl (hsrc i)),
    ketInBits_congr_of_incident C x w₁ w₂ t mkE mkV htgt fun e he => hw e (Or.inr he)⟩

/-- The sparse doubled ket–bra Boolean tensor network over `K` for a circuit `C : Circuit k`
with entries in a conjugate-closed subring `R ⊆ ℂ` specialized via `π : R →+* K`. -/
@[expose] noncomputable def ketBraNetwork {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    TensorNetwork K Bool (KetBraVertex C.length k) (KetBraEdge C) where
  src := ketBraSrc
  tgt := ketBraTgt
  tensor
    | .ket t, w =>
        let wK : KetEdge C → Bool := fun e => w (.inl e)
        π ⟨((C.get t).gate :
              Matrix (Fin (C.get t).arity → Bool) (Fin (C.get t).arity → Bool) ℂ)
            (ketOutBits wK t) (ketInBits C x wK t),
          hC (C.get t) (List.get_mem C t) _ _⟩
    | .bra t, w =>
        let wB : KetEdge C → Bool := fun e => w (.inr e)
        π ⟨star (((C.get t).gate :
              Matrix (Fin (C.get t).arity → Bool) (Fin (C.get t).arity → Bool) ℂ)
            (ketOutBits wB t) (ketInBits C x wB t)),
          hstar (hC (C.get t) (List.get_mem C t) _ _)⟩
    | .glue q, w =>
        let bK := ketFinalBits C x (fun e => w (.inl e)) q
        let bB := ketFinalBits C x (fun e => w (.inr e)) q
        if bK = bB ∧ (q ∈ O → bK = target q) then 1 else 0
  tensor_congr := by
    intro v w₁ w₂ h
    cases v with
    | ket t =>
      obtain ⟨hout, hin⟩ := ketBra_gate_bits_congr C x w₁ w₂ t .inl .ket
        (fun _ => rfl) (fun e hn => by simp only [ketBraTgt, hn]) h
      simp only [hout, hin]
    | bra t =>
      obtain ⟨hout, hin⟩ := ketBra_gate_bits_congr C x w₁ w₂ t .inr .bra
        (fun _ => rfl) (fun e hn => by simp only [ketBraTgt, hn]) h
      simp only [hout, hin]
    | glue q =>
      have hK := ketFinalBits_congr_of_glue C x w₁ w₂ q .inl
        (fun e hwe hn => by simp only [ketBraTgt, hwe, hn]) fun e he => h e (Or.inr he)
      have hB := ketFinalBits_congr_of_glue C x w₁ w₂ q .inr
        (fun e hwe hn => by simp only [ketBraTgt, hwe, hn]) fun e he => h e (Or.inr he)
      simp only [hK, hB]

/-- Source endpoint function of `ketBraNetwork`. -/
theorem ketBraNetwork_src {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (ketBraNetwork C x O target hstar hC π).src = ketBraSrc := rfl

/-- Target endpoint function of `ketBraNetwork`. -/
theorem ketBraNetwork_tgt {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (ketBraNetwork C x O target hstar hC π).tgt = ketBraTgt := rfl

/-- Ket-vertex tensor entry of `ketBraNetwork`. -/
theorem ketBraNetwork_tensor_ket {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) (t : Fin C.length) (w : KetBraEdge C → Bool) :
    (ketBraNetwork C x O target hstar hC π).tensor (.ket t) w =
      π ⟨((C.get t).gate :
            Matrix (Fin (C.get t).arity → Bool) (Fin (C.get t).arity → Bool) ℂ)
          (ketOutBits (fun e => w (.inl e)) t) (ketInBits C x (fun e => w (.inl e)) t),
        hC (C.get t) (List.get_mem C t) _ _⟩ := rfl

/-- Bra-vertex tensor entry of `ketBraNetwork`. -/
theorem ketBraNetwork_tensor_bra {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) (t : Fin C.length) (w : KetBraEdge C → Bool) :
    (ketBraNetwork C x O target hstar hC π).tensor (.bra t) w =
      π ⟨star (((C.get t).gate :
            Matrix (Fin (C.get t).arity → Bool) (Fin (C.get t).arity → Bool) ℂ)
          (ketOutBits (fun e => w (.inr e)) t) (ketInBits C x (fun e => w (.inr e)) t)),
        hstar (hC (C.get t) (List.get_mem C t) _ _)⟩ := rfl

/-- Glue-vertex tensor entry of `ketBraNetwork`. -/
theorem ketBraNetwork_tensor_glue {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) (q : Fin k) (w : KetBraEdge C → Bool) :
    (ketBraNetwork C x O target hstar hC π).tensor (.glue q) w =
      if ketFinalBits C x (fun e => w (.inl e)) q =
          ketFinalBits C x (fun e => w (.inr e)) q ∧
          (q ∈ O → ketFinalBits C x (fun e => w (.inl e)) q = target q)
      then 1 else 0 := rfl

/-- The underlying multigraph of `ketBraNetwork` depends only on `C`, and is completely
independent of the input `x`, projection `(O, target)`, and specialization `π`. -/
theorem toMultigraph_ketBraNetwork_eq {k : ℕ} (C : Circuit k)
    (x₁ x₂ : Fin k → Bool) (O₁ O₂ : Finset (Fin k)) (target₁ target₂ : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (π₁ : R →+* K₁) (π₂ : R →+* K₂) :
    (ketBraNetwork C x₁ O₁ target₁ hstar hC π₁).toMultigraph =
      (ketBraNetwork C x₂ O₂ target₂ hstar hC π₂).toMultigraph := by
  rfl

/-- The sparse doubled ket–bra network is loopless. -/
theorem loopless_ketBraNetwork {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (ketBraNetwork C x O target hstar hC π).Loopless := by
  rintro (e | e) <;>
  · simp only [ketBraNetwork, ketBraSrc, ketBraTgt]
    cases hn : nextGate C ((C.get e.1).wires e.2) e.1 with
    | none => simp
    | some u =>
      rintro ⟨⟩
      exact lt_irrefl _ ((nextGate_eq_some_iff _ _ _ _).mp hn).1

private lemma ncard_le_card_of_subset_finset {α : Type*} {s : Set α} {T : Finset α}
    (hsub : s ⊆ (T : Set α)) : s.ncard ≤ T.card :=
  (Set.ncard_le_ncard hsub T.finite_toSet).trans (Set.ncard_coe_finset T).le

private lemma ketBraTgt_eq_gate_imp {k : ℕ} {C : Circuit k} {e : KetBraEdge C}
    {t : Fin C.length} :
    (ketBraTgt e = .ket t →
      ∃ e' : KetEdge C, e = .inl e' ∧ nextGate C ((C.get e'.1).wires e'.2) e'.1 = some t) ∧
    (ketBraTgt e = .bra t →
      ∃ e' : KetEdge C, e = .inr e' ∧ nextGate C ((C.get e'.1).wires e'.2) e'.1 = some t) := by
  rcases e with e | e <;>
    simp only [ketBraTgt] <;>
    cases hn : nextGate C ((C.get e.1).wires e.2) e.1 with
    | none => simp
    | some u =>
      constructor <;> intro h <;> cases h
      exact ⟨e, rfl, hn⟩

private lemma card_incident_ketBra_gate_le {k r : ℕ} (C : Circuit k) (hr : ∀ g ∈ C, g.arity ≤ r)
    (mkV : Fin C.length → KetBraVertex C.length k) (mkE : KetEdge C → KetBraEdge C)
    (t : Fin C.length)
    (hsrc_char : ∀ e, ketBraSrc e = mkV t → ∃ e' : KetEdge C, e = mkE e' ∧ e'.1 = t)
    (htgt_char : ∀ e, ketBraTgt e = mkV t →
      ∃ e' : KetEdge C, e = mkE e' ∧ nextGate C ((C.get e'.1).wires e'.2) e'.1 = some t) :
    ({e : KetBraEdge C | ketBraSrc e = mkV t ∨ ketBraTgt e = mkV t}).ncard ≤ 2 * r := by
  let outEdges : Finset (KetBraEdge C) := Finset.univ.image fun i => mkE ⟨t, i⟩
  let inEdges : Finset (KetBraEdge C) := Finset.univ.biUnion fun i =>
    match prevOcc C ((C.get t).wires i) t with | none => ∅ | some e => {mkE e}
  refine (ncard_le_card_of_subset_finset (T := outEdges ∪ inEdges) ?_).trans ?_
  · rintro e (hsrc | htgt)
    · obtain ⟨⟨t', i'⟩, rfl, rfl⟩ := hsrc_char e hsrc
      exact Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i')))
    · obtain ⟨e', rfl, hn⟩ := htgt_char e htgt
      obtain ⟨_, ⟨i, hi⟩, _⟩ := (nextGate_eq_some_iff _ _ _ _).mp hn
      have hpg := (prevGate_nextGate_duality C ((C.get t).wires i) t e'.1 ⟨i, rfl⟩).mpr
        ⟨⟨e'.2, hi.symm⟩, hi ▸ hn⟩
      have hocc := (prevOcc_eq_some_iff _ _ _ _).mpr ⟨hpg, hi.symm⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
          rw [hocc]
          simp⟩))
  · have hout : outEdges.card ≤ (C.get t).arity := Finset.card_image_le.trans (by simp)
    have hin : inEdges.card ≤ (C.get t).arity :=
      Finset.card_biUnion_le.trans <| (Finset.sum_le_sum (g := fun _ => 1) fun i _ => by
        cases prevOcc C ((C.get t).wires i) t <;> simp).trans (by simp)
    have har : (C.get t).arity ≤ r := hr (C.get t) (List.get_mem C t)
    exact (Finset.card_union_le _ _).trans (by omega)

/-- Every vertex of `ketBraNetwork` has degree at most `2 * r` whenever every gate has
arity `≤ r`. -/
theorem maxDegreeLE_ketBraNetwork {k r : ℕ} (C : Circuit k)
    (hr : ∀ g ∈ C, g.arity ≤ r) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (ketBraNetwork C x O target hstar hC π).MaxDegreeLE (2 * r) := by
  rintro (t | t | q)
  · exact card_incident_ketBra_gate_le C hr .ket .inl t
      (fun e hsrc => by rcases e with e | e <;> simp_all [ketBraSrc])
      (fun _ => ketBraTgt_eq_gate_imp.1)
  · exact card_incident_ketBra_gate_le C hr .bra .inr t
      (fun e hsrc => by rcases e with e | e <;> simp_all [ketBraSrc])
      (fun _ => ketBraTgt_eq_gate_imp.2)
  · let glueEdges : Finset (KetBraEdge C) :=
      match prevOcc C q C.length with | none => ∅ | some e => {Sum.inl e, Sum.inr e}
    refine (ncard_le_card_of_subset_finset (T := glueEdges) ?_).trans ?_
    · rintro e (hsrc | htgt)
      · rcases e with e | e <;> simp [ketBraNetwork, ketBraSrc] at hsrc
      · rcases e with e | e <;>
        · simp only [ketBraNetwork, ketBraTgt] at htgt
          cases hn : nextGate C ((C.get e.1).wires e.2) e.1 with
          | some u =>
            rw [hn] at htgt
            cases htgt
          | none =>
            rw [hn] at htgt
            cases htgt
            have hocc := (prevOcc_eq_some_iff _ _ _ _).mpr
              ⟨(lastGate_nextGate_none_duality C _ e.1).mpr ⟨⟨e.2, rfl⟩, hn⟩, rfl⟩
            simp only [Finset.mem_coe, glueEdges]
            rw [hocc]
            simp
    · cases hocc : prevOcc C q C.length with
      | none =>
        simp only [glueEdges]
        rw [hocc]
        simp
      | some e =>
        have hlt := e.2.isLt
        have har := hr (C.get e.1) (List.get_mem C e.1)
        have hle2 : ({Sum.inl e, Sum.inr e} : Finset (KetBraEdge C)).card ≤ 2 := Finset.card_le_two
        simp only [glueEdges]
        rw [hocc]
        dsimp only
        omega

private lemma prod_tensor_ketBraNetwork_complex {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    (w : KetBraEdge C → Bool) :
    (∏ v : KetBraVertex C.length k, (ketBraNetwork C x O target hstar hC R.subtype).tensor v w) =
      if ketFinalBits C x (fun e => w (.inl e)) = ketFinalBits C x (fun e => w (.inr e)) ∧
          ∀ q ∈ O, ketFinalBits C x (fun e => w (.inl e)) q = target q then
        star (ketProd C x (fun e => w (.inr e))) * ketProd C x (fun e => w (.inl e))
      else 0 := by
  rw [Fintype.prod_equiv (ketBraVertexEquiv C.length k) _
      (fun v => (ketBraNetwork C x O target hstar hC R.subtype).tensor
        ((ketBraVertexEquiv C.length k).symm v) w) (fun _ => by simp),
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  dsimp only [ketBraVertexEquiv, Equiv.coe_fn_symm_mk]
  simp only [ketBraNetwork_tensor_ket, ketBraNetwork_tensor_bra, ketBraNetwork_tensor_glue,
    Subring.coe_subtype, Finset.prod_boole]
  rw [← star_prod]
  change (ketProd C x _ * star (ketProd C x _)) * _ = _
  split_ifs with h1 h2 h3
  · ring
  · exact absurd (by simpa [funext_iff, forall_and] using h1) h2
  · exact absurd (by simpa [funext_iff, forall_and] using h3) h1
  · ring

private lemma contraction_ketBraNetwork_complex {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    (ketBraNetwork C x O target hstar hC R.subtype).contraction = projProb C x O target := by
  rw [TensorNetwork.contraction, projProb]
  simp_rw [prod_tensor_ketBraNetwork_complex]
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (KetEdge C) (KetEdge C) Bool)
      (fun w : KetBraEdge C → Bool =>
        if ketFinalBits C x (fun e => w (.inl e)) = ketFinalBits C x (fun e => w (.inr e)) ∧
            ∀ q ∈ O, ketFinalBits C x (fun e => w (.inl e)) q = target q then
          star (ketProd C x (fun e => w (.inr e))) * ketProd C x (fun e => w (.inl e)) else 0)
      (fun p => if ketFinalBits C x p.1 = ketFinalBits C x p.2 ∧
          ∀ q ∈ O, ketFinalBits C x p.1 q = target q then
        star (ketProd C x p.2) * ketProd C x p.1 else 0) (fun _ => rfl),
    Fintype.sum_prod_type]
  symm
  refine (Finset.sum_congr rfl fun z _ => show _ =
      ∑ wK : KetEdge C → Bool, ∑ wB : KetEdge C → Bool,
        if ∀ q ∈ O, z q = target q then
          (if ketFinalBits C x wB = z then star (ketProd C x wB) else 0) *
          (if ketFinalBits C x wK = z then ketProd C x wK else 0)
        else 0 by
      split_ifs with hz
      · rw [← sum_ketProd_eq_matrix, star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        split_ifs <;> simp
      · simp).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun wK _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun wB _ => ?_
  rw [Finset.sum_eq_single (ketFinalBits C x wK)
    (fun _ _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hO : ∀ q ∈ O, ketFinalBits C x wK q = target q <;>
    by_cases heq : ketFinalBits C x wK = ketFinalBits C x wB <;>
    simp [hO, heq, Ne.symm]

/-- Functoriality of `ketBraNetwork` under a ring homomorphism `π : R →+* K`: specializing over
`K` agrees with mapping the `R`-valued network along `π`. -/
theorem ketBraNetwork_eq_map {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    ketBraNetwork C x O target hstar hC π =
      (ketBraNetwork C x O target hstar hC (RingHom.id R)).map π := by
  unfold ketBraNetwork TensorNetwork.map
  congr 1
  funext v w
  cases v with
  | ket t | bra t => rfl
  | glue q =>
    change (if _ then (1 : K) else 0) = π (if _ then (1 : R) else 0)
    split_ifs <;> simp

/-- **Exact contraction of `ketBraNetwork` over an arbitrary ring homomorphism `π : R →+* K`:**
`(ketBraNetwork C x O target hstar hC π).contraction = π (projProb C x O target)`. -/
theorem contraction_ketBraNetwork {k : ℕ} (C : Circuit k) (x : Fin k → Bool)
    (O : Finset (Fin k)) (target : Fin k → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hC : ∀ g ∈ C, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (ketBraNetwork C x O target hstar hC π).contraction =
      π ⟨projProb C x O target, projProb_mem hstar hC x O target⟩ := by
  have hR : (ketBraNetwork C x O target hstar hC (RingHom.id R)).contraction =
      ⟨projProb C x O target, projProb_mem hstar hC x O target⟩ := by
    apply Subtype.ext
    change R.subtype _ = _
    rw [← TensorNetwork.contraction_map R.subtype,
      ← ketBraNetwork_eq_map C x O target hstar hC R.subtype]
    exact contraction_ketBraNetwork_complex C x O target hstar hC
  rw [ketBraNetwork_eq_map, TensorNetwork.contraction_map, hR]

/-! ### End-to-end active-qubit fused doubled ket–bra compilation -/

/-- The active-qubit fused circuit obtained from `Q` by eliminating all inactive qubits off
`activeWires Q O` and fusing all 1-qubit gates. -/
@[expose] noncomputable def activeFusedCircuit {N : ℕ} (Q : Circuit N) (O : Finset (Fin N)) :
    Circuit (activeWires Q O).card :=
  fuseOneQubit (restrictCircuit (activeWires Q O) Q)

theorem activeFusedCircuit_def {N : ℕ} (Q : Circuit N) (O : Finset (Fin N)) :
    activeFusedCircuit Q O = fuseOneQubit (restrictCircuit (activeWires Q O) Q) := by rfl

/-- Every gate in `activeFusedCircuit Q O` retains entries in `R` whenever `Q`'s gates do. -/
theorem activeFusedCircuit_hasEntriesIn {N : ℕ} {R : Subring ℂ} {Q : Circuit N}
    (O : Finset (Fin N))
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) :
    ∀ g ∈ activeFusedCircuit Q O,
      HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) :=
  fuseOneQubit_hasEntriesIn (restrictCircuit_hasEntriesIn (activeWires Q O) hQ)

/-- End-to-end compiled doubled ket–bra Boolean tensor network over `K` for a circuit `Q`,
initial basis state `x`, and projection `(O, target)`. -/
@[expose] noncomputable def compiledKetBraNetwork {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    TensorNetwork K Bool
      (KetBraVertex (activeFusedCircuit Q O).length (activeWires Q O).card)
      (KetBraEdge (activeFusedCircuit Q O)) :=
  ketBraNetwork (activeFusedCircuit Q O) (x ∘ activeEmb (activeWires Q O))
    (Finset.univ.filter fun i => activeEmb (activeWires Q O) i ∈ O)
    (target ∘ activeEmb (activeWires Q O))
    hstar (activeFusedCircuit_hasEntriesIn O hQ) π

/-- Unfolding equation for `compiledKetBraNetwork` in terms of `ketBraNetwork` and
`activeFusedCircuit`. -/
theorem compiledKetBraNetwork_eq {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    compiledKetBraNetwork Q x O target hstar hQ π =
      ketBraNetwork (activeFusedCircuit Q O) (x ∘ activeEmb (activeWires Q O))
        (Finset.univ.filter fun i => activeEmb (activeWires Q O) i ∈ O)
        (target ∘ activeEmb (activeWires Q O))
        hstar (activeFusedCircuit_hasEntriesIn O hQ) π := rfl

/-- The underlying multigraph of `compiledKetBraNetwork` depends only on `Q` and `O`, and is
completely independent of the input `x`, target `target`, and specialization `π`. -/
theorem toMultigraph_compiledKetBraNetwork_eq {N : ℕ} (Q : Circuit N)
    (x₁ x₂ : Fin N → Bool) (O : Finset (Fin N)) (target₁ target₂ : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (π₁ : R →+* K₁) (π₂ : R →+* K₂) :
    (compiledKetBraNetwork Q x₁ O target₁ hstar hQ π₁).toMultigraph =
      (compiledKetBraNetwork Q x₂ O target₂ hstar hQ π₂).toMultigraph := by
  rfl

/-- `compiledKetBraNetwork` is always loopless. -/
theorem loopless_compiledKetBraNetwork {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (compiledKetBraNetwork Q x O target hstar hQ π).Loopless :=
  loopless_ketBraNetwork _ _ _ _ hstar _ π

/-- Every vertex of `compiledKetBraNetwork` has degree at most `2 * r` when `1 ≤ r` and every
gate of `Q` has arity `≤ r`. -/
theorem maxDegreeLE_compiledKetBraNetwork {N r : ℕ} (hr1 : 1 ≤ r) (Q : Circuit N)
    (hr : ∀ g ∈ Q, g.arity ≤ r) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (compiledKetBraNetwork Q x O target hstar hQ π).MaxDegreeLE (2 * r) :=
  maxDegreeLE_ketBraNetwork _
    (fuseOneQubit_arity_le hr1 (restrictCircuit_arity_le (activeWires Q O) hr))
    _ _ _ hstar _ π

/-- Vertex count bound for `compiledKetBraNetwork`:
`|V| ≤ (3 * r + 2) * multiQubitCount Q + 3 * O.card`, independent of ancillas and 1-qubit gates. -/
theorem card_compiledKetBraVertex_le {N r : ℕ} {Q : Circuit N} (O : Finset (Fin N))
    (hr : ∀ g ∈ Q, g.arity ≤ r) :
    Fintype.card (KetBraVertex (activeFusedCircuit Q O).length (activeWires Q O).card) ≤
      (3 * r + 2) * multiQubitCount Q + 3 * O.card := by
  have hAcard := card_activeWires_le O hr
  rw [card_ketBraVertex, activeFusedCircuit,
    fuseOneQubit_length (restrictCircuit_arity_pos (activeWires Q O) Q),
    restrictCircuit_multiQubitCount (activeWires Q O) Finset.subset_union_left]
  linarith

/-- Edge count bound for `compiledKetBraNetwork`:
`|E| ≤ 4 * r * multiQubitCount Q + 2 * O.card`, independent of ancillas and 1-qubit gates. -/
theorem card_compiledKetBraEdge_le {N r : ℕ} {Q : Circuit N} (O : Finset (Fin N))
    (hr : ∀ g ∈ Q, g.arity ≤ r) :
    Fintype.card (KetBraEdge (activeFusedCircuit Q O)) ≤
      4 * r * multiQubitCount Q + 2 * O.card := by
  have hAcard := card_activeWires_le O hr
  have hsum := fuseOneQubit_sum_arity_le (restrictCircuit_arity_le (activeWires Q O) hr)
  rw [restrictCircuit_multiQubitCount (activeWires Q O) Finset.subset_union_left] at hsum
  rw [card_ketBraEdge, activeFusedCircuit]
  linarith

/-- Exact contraction of `compiledKetBraNetwork`: equals `π (projProb Q x O target)`. -/
theorem contraction_compiledKetBraNetwork {N : ℕ} (Q : Circuit N) (x : Fin N → Bool)
    (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) :
    (compiledKetBraNetwork Q x O target hstar hQ π).contraction =
      π ⟨projProb Q x O target, projProb_mem hstar hQ x O target⟩ := by
  rw [compiledKetBraNetwork, contraction_ketBraNetwork]
  congr 1
  refine Subtype.ext ?_
  change projProb (activeFusedCircuit Q O) _ _ _ = projProb Q x O target
  rw [projProb_restrictCircuit Q x O (activeWires Q O) target
    Finset.subset_union_right Finset.subset_union_left]
  simp only [projProb, activeFusedCircuit, fuseOneQubit_matrix]

private lemma contraction_compiledKetBraNetwork_of_exact {N : ℕ} (Q : Circuit N)
    (x : Fin N → Bool) (O : Finset (Fin N)) (target : Fin N → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K) (α : R) {P : Prop} [Decidable P]
    (hexact : projProb Q x O target = (α : ℂ) * (if P then 1 else 0)) :
    (compiledKetBraNetwork Q x O target hstar hQ π).contraction =
      π α * (if P then 1 else 0) := by
  rw [contraction_compiledKetBraNetwork]
  have heq : (⟨projProb Q x O target, projProb_mem hstar hQ x O target⟩ : R) =
      α * (if P then 1 else 0) :=
    Subtype.ext <| by
      change projProb Q x O target = _
      rw [hexact]
      split_ifs <;> simp
  rw [heq, map_mul]
  split_ifs <;> simp

/-- **End-to-end exact and uniformly postselected quantum circuit doubled ket–bra compilation:**
for any quantum circuit `Q` on `n + m` qubits with arbitrary ancillas `m`, arbitrary 1-qubit
gates, `s₂ = multiQubitCount Q` multi-qubit gates of arity `≤ r` (`1 ≤ r`), disjoint output and
postselection wires `measWires : Fin ℓ ⊕ Fin p ↪ Fin (n + m)` with postselection target
`postTarget : Fin p → Bool`, entries in a conjugate-closed subring `R ⊆ ℂ`, and any unital ring
homomorphism `π : R →+* K`, whenever
`‖Π_{out=y, post=postTarget} Q |x, 0^m⟩‖₂² = α * (if y = f x then 1 else 0)` uniformly across all
`(x, y)` for a fixed `α : R`:
the compiled loopless Boolean tensor network `N := compiledKetBraNetwork ...` has:
1. at most `r * s₂ + (ℓ + p)` active qubits (completely independent of `m`, `x`, `y`),
2. at most `(3 * r + 2) * s₂ + 3 * (ℓ + p)` vertices (independent of `m`, `x`, `y`, and 1-qubit
   gates),
3. at most `4 * r * s₂ + 2 * (ℓ + p)` edges,
4. maximum degree at most `2 * r` for every `(x, y)`, and
5. exact contraction `N.contraction = π α * (if y = f x then 1 else 0)` for every `(x, y)`.
Setting `p = 0` recovers exact unitary computation (`α = 1`), while `p ≥ 1` models genuine uniform
postselection (`0 < α < 1`). -/
theorem compileExactQuantumCircuit {n m ℓ p r : ℕ} (hr1 : 1 ≤ r)
    (Q : Circuit (n + m)) (hr : ∀ g ∈ Q, g.arity ≤ r)
    (measWires : Fin ℓ ⊕ Fin p ↪ Fin (n + m)) (postTarget : Fin p → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [CommRing K] (π : R →+* K)
    (α : R) (f : (Fin n → Bool) → (Fin ℓ → Bool))
    (hexact : ∀ x y,
      projProb Q (padAncilla n m x) (Finset.univ.image measWires)
          (glue measWires (Sum.elim y postTarget) (fun _ => false)) =
        (α : ℂ) * (if y = f x then 1 else 0)) :
    let O := Finset.univ.image measWires
    (activeWires Q O).card ≤ r * multiQubitCount Q + (ℓ + p) ∧
    Fintype.card (KetBraVertex (activeFusedCircuit Q O).length (activeWires Q O).card) ≤
      (3 * r + 2) * multiQubitCount Q + 3 * (ℓ + p) ∧
    Fintype.card (KetBraEdge (activeFusedCircuit Q O)) ≤
      4 * r * multiQubitCount Q + 2 * (ℓ + p) ∧
    ∀ x y,
      let target := glue measWires (Sum.elim y postTarget) (fun _ => false)
      let N := compiledKetBraNetwork Q (padAncilla n m x) O target hstar hQ π
      N.Loopless ∧
      N.MaxDegreeLE (2 * r) ∧
      N.contraction = π α * (if y = f x then 1 else 0) := by
  intro O
  have hOcard : O.card ≤ ℓ + p := Finset.card_image_le.trans (by simp)
  exact ⟨(card_activeWires_le O hr).trans (by omega),
    (card_compiledKetBraVertex_le O hr).trans (by omega),
    (card_compiledKetBraEdge_le O hr).trans (by omega), fun x y =>
      ⟨loopless_compiledKetBraNetwork _ _ _ _ hstar _ π,
        maxDegreeLE_compiledKetBraNetwork hr1 _ hr _ _ _ hstar _ π,
        contraction_compiledKetBraNetwork_of_exact Q _ O _ hstar hQ π α (hexact x y)⟩⟩

/-- Normalized indicator corollary over a field `K` for uniformly postselected circuits when
`π α ≠ 0`: `(π α)⁻¹ * N.contraction = if y = f x then 1 else 0` uniformly across all `(x, y)`. -/
theorem compileExactQuantumCircuit_normalized {n m ℓ p : ℕ}
    (Q : Circuit (n + m))
    (measWires : Fin ℓ ⊕ Fin p ↪ Fin (n + m)) (postTarget : Fin p → Bool)
    {R : Subring ℂ} (hstar : ∀ {z}, z ∈ R → star z ∈ R)
    (hQ : ∀ g ∈ Q, HasEntriesIn R (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))
    {K : Type*} [Field K] (π : R →+* K)
    {α : R} (hα : π α ≠ 0) (f : (Fin n → Bool) → (Fin ℓ → Bool))
    (hexact : ∀ x y,
      projProb Q (padAncilla n m x) (Finset.univ.image measWires)
          (glue measWires (Sum.elim y postTarget) (fun _ => false)) =
        (α : ℂ) * (if y = f x then 1 else 0)) :
    ∀ x y,
      (π α)⁻¹ * (compiledKetBraNetwork Q (padAncilla n m x) (Finset.univ.image measWires)
          (glue measWires (Sum.elim y postTarget) (fun _ => false)) hstar hQ π).contraction =
        if y = f x then 1 else 0 := fun x y => by
  rw [contraction_compiledKetBraNetwork_of_exact Q _ _ _ hstar hQ π α (hexact x y),
    ← mul_assoc, inv_mul_cancel₀ hα, one_mul]

end Cslib.Quantum.FiniteField
