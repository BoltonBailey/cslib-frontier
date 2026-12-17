/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.RectangleFreeMatrix
public import Mathlib.Data.ENat.Lattice
import CslibFrontier.Foundations.Data.Finset.CardCover
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Rectifier circuits (`OR`-circuits) and Nechiporuk's rectangle-free lower bound

A *rectifier `(α, β)`-circuit* (or *`OR`-circuit*, following [Sergeev2014ORComplement], p. 1;
cf. [JuknaSergeev2013]) on a vertex type `V` is a directed graph with distinct input poles
`inp : β ↪ V` and output poles `out : α ↪ V`, together with this library's additional
`disjoint_poles` requirement (`Disjoint (Set.range inp) (Set.range out)`). It *computes*
(implements) a Boolean matrix `A : Matrix α β Bool` when `A i j = true` iff there is a directed
walk from `inp j` to `out i`. Its *size* (complexity) is `#edges`, and it has *depth at most `d`*
(`HasDepthLE d`) when every directed walk in it has length at most `d` (which in particular forces
acyclicity).

Unlike Lupanov's rectifier `(p, q)`-circuits ([Lupanov1956], section 2°, English translation
PDF pp. 1–2), `RectifierCircuit` does not impose Lupanov's pole-restriction conditions 1)–3) (no
chain between two inputs, none between two outputs, and none from an output to an input): edges
into input poles and out of output poles are allowed. For depth `2`, this gives
`orDepthComplexity 2 Aᵀ ≤ B₂(A)` (transposed because `RectifierCircuit` indexes rows by outputs),
and the inequality can be strict: the `3 × 2` all-`true` matrix has a `4`-edge depth-`2`
`RectifierCircuit` (`a₀ → a₁` and `a₁ → b₀, b₁, b₂`), whereas `B₂ = 5`. Consequently, lower bounds
proved for `orComplexity` (and for `orDepthComplexity d` over circuits of max walk length `≤ d`)
apply to Lupanov's restricted model as well, whereas an upper bound carried over from Lupanov's
restricted measure `B_r` to the more permissive `orDepthComplexity r` is only a weaker corollary;
cited upper bounds on Lupanov's restricted measure have a separate formalization scope (see
`CslibFrontier.Computability.Circuit.Boolean.Rectifier`).

`orComplexity A` (`OR(A) : ℕ∞`) is the minimum size of a finite rectifier circuit computing `A`
(`⊤` when no finite rectifier circuit computes `A`, e.g. on an infinite row or column type), and
`orDepthComplexity d A` (`OR_d(A) : ℕ∞`) is the minimum size over circuits of depth at most `d`
(`⊤` at `d = 0` when `A` has a `true` entry).

For Boolean matrices `A` containing no `k × l` all-`true` submatrix (`2 ≤ k`, `2 ≤ l`),
**Nechiporuk's theorem** ([JuknaSergeev2013], §3.3, Theorem 3.9, pp. 32–33; [Nechiporuk1970];
[Sergeev2014ORComplement], p. 3 quotes the weaker symmetric denominator `K ^ 2` while p. 1 records
the `2`-free consequence) charges each `true` entry `(i, j)` of `A` via Pippenger's threshold-edge
argument to an edge along a walk from `inp j` to `out i` that covers at most `(k - 1) * (l - 1)`
input-output pairs, yielding `boolMatrixWeight A ≤ (k - 1) * (l - 1) * C.size`
(`RectifierCircuit.Computes.boolMatrixWeight_le_mul_size_of_bipartiteFree`) and
`boolMatrixWeight A ≤ (k - 1) * (l - 1) * orComplexity A`
(`boolMatrixWeight_le_mul_orComplexity_of_bipartiteFree`). Taking `k = l = K` for
`K`-rectangle-free matrices gives `boolMatrixWeight A ≤ (K - 1) ^ 2 * C.size`
(`RectifierCircuit.Computes.boolMatrixWeight_le_sq_pred_mul_size`) and
`boolMatrixWeight A ≤ (K - 1) ^ 2 * orComplexity A`
(`boolMatrixWeight_le_sq_pred_mul_orComplexity`). At `K = 2` this matches the trivial depth-`1`
circuit (`RectifierCircuit.direct`), giving the exact identity `orComplexity A = boolMatrixWeight A`
and `orDepthComplexity d A = boolMatrixWeight A` (`1 ≤ d`) for every `2`-free Boolean matrix `A`.

## Main definitions

* `Cslib.Circuits.RectifierCircuit`: directed graph with disjoint injective input and output poles.
* `Cslib.Circuits.RectifierCircuit.Walk`, `Walk.length`, `Walk.append`, `Walk.uncons`: directed
  walks in a rectifier circuit.
* `Cslib.Circuits.RectifierCircuit.size`, `RectifierCircuit.HasDepthLE`,
  `RectifierCircuit.Computes`: edge count, bounded walk depth, and Boolean matrix implementation.
* `Cslib.Circuits.RectifierCircuit.direct`: canonical depth-`1` rectifier circuit of size
  `boolMatrixWeight A`.
* `Cslib.Circuits.orComplexity`, `Cslib.Circuits.orDepthComplexity`: `OR(A)` and `OR_d(A)`.

## Main results

* `Cslib.Circuits.le_orComplexity`, `Cslib.Circuits.le_orDepthComplexity`,
  `Cslib.Circuits.orDepthComplexity_zero_eq_top`: lower-bound introduction rules and the `d = 0`
  `⊤` boundary for nonzero matrices.
* `Cslib.Circuits.orComplexity_le_orDepthComplexity`, `Cslib.Circuits.orDepthComplexity_anti`,
  `Cslib.Circuits.orDepthComplexity_one_le_boolMatrixWeight`,
  `Cslib.Circuits.orComplexity_le_boolMatrixWeight`: monotonicity and depth-`1` upper bounds.
* `Cslib.Circuits.orComplexity_reindex`, `Cslib.Circuits.orDepthComplexity_reindex`: invariance
  under row and column permutations.
* `Cslib.Circuits.RectifierCircuit.Computes.exists_rect_cover_of_bipartiteFree`,
  `Cslib.Circuits.RectifierCircuit.Computes.boolMatrixWeight_le_mul_size_of_bipartiteFree`,
  `Cslib.Circuits.boolMatrixWeight_le_mul_orComplexity_of_bipartiteFree`: Pippenger–Nechiporuk
  `(k, l)`-bounded edge-rectangle cover and asymmetric `(k, l)`-free rectifier lower bound
  `|A| ≤ (k - 1) * (l - 1) * OR(A)` (`2 ≤ k, l`).
* `Cslib.Circuits.RectifierCircuit.Computes.boolMatrixWeight_le_sq_pred_mul_size`,
  `Cslib.Circuits.boolMatrixWeight_le_sq_pred_mul_orComplexity`: Nechiporuk's `K`-free rectifier
  lower bound `|A| ≤ (K - 1) ^ 2 * OR(A)`.
* `Cslib.Circuits.orComplexity_eq_boolMatrixWeight_of_isRectangleFree_two`,
  `Cslib.Circuits.orDepthComplexity_eq_boolMatrixWeight_of_isRectangleFree_two`: for `2`-free `A`,
  `OR(A) = OR_d(A) = |A|` (`1 ≤ d`).

## References

* [O. B. Lupanov, *On rectifier and switching-and-rectifier schemes*][Lupanov1956], section 2°
  (English translation, PDF pp. 1–2; pole-restricted `(p, q)`-circuits and `B_r` contrasted here)
* [E. I. Nechiporuk, *On the topological principles of self-correction*][Nechiporuk1970]
* [S. Jukna, I. Sergeev, *Complexity of linear Boolean operators*][JuknaSergeev2013], §3.3,
  Theorem 3.9, pp. 32–33
* [I. S. Sergeev, *On relative OR-complexity of Boolean matrices and their
  complements*][Sergeev2014ORComplement], pp. 1, 3
-/

public section

namespace Cslib.Circuits

open Finset Function

variable {α β α' β' V V' : Type*}

/-- A *rectifier `(α, β)`-circuit* (`OR`-circuit) on vertex type `V`: a finite directed edge set
with injective input poles `inp : β ↪ V` and output poles `out : α ↪ V` having disjoint ranges.

This follows the oriented-graph model of [Sergeev2014ORComplement], p. 1 (cf. [JuknaSergeev2013]),
with this library's additional `disjoint_poles` requirement. Unlike Lupanov's rectifier
`(p, q)`-circuits ([Lupanov1956], section 2°, English translation PDF pp. 1–2), it omits
conditions 1)–3) (no chain between two inputs, none between two outputs, and none from an output
to an input), so edges into input poles and out of output poles are permitted. Thus at depth `2`,
`orDepthComplexity 2 Aᵀ ≤ B₂(A)` and the inequality can be strict (e.g. `4` vs. `5` on the `3 × 2`
all-`true` matrix): lower bounds on `orComplexity` and `orDepthComplexity` apply to Lupanov's
restricted circuits of the same depth, whereas an upper bound carried over from Lupanov's
restricted measure `B_r` to this more permissive measure is only a weaker corollary; cited bounds
on Lupanov's restricted measure have a separate formalization scope. -/
structure RectifierCircuit (α β V : Type*) where
  /-- Directed edges `(u, w)` from `u` to `w`. -/
  edges : Finset (V × V)
  /-- Input pole labeling. -/
  inp : β ↪ V
  /-- Output pole labeling. -/
  out : α ↪ V
  /-- Input poles and output poles are distinct vertices. -/
  disjoint_poles : Disjoint (Set.range inp) (Set.range out)

namespace RectifierCircuit

/-- Directed walks along the edges of a rectifier circuit `C`. -/
inductive Walk (C : RectifierCircuit α β V) : V → V → Type _ where
  /-- The zero-edge walk at `u`. -/
  | nil (u : V) : C.Walk u u
  /-- Prepend a directed edge `(u, v) ∈ C.edges` to a walk from `v` to `w`. -/
  | cons {u v w : V} (h : (u, v) ∈ C.edges) (p : C.Walk v w) : C.Walk u w

namespace Walk

/-- Number of edges in a directed walk. -/
@[expose] def length {C : RectifierCircuit α β V} {u v : V} : C.Walk u v → ℕ
  | .nil _ => 0
  | .cons _ p => p.length + 1

@[simp] theorem length_nil {C : RectifierCircuit α β V} (u : V) :
    (Walk.nil (C := C) u).length = 0 :=
  rfl

@[simp] theorem length_cons {C : RectifierCircuit α β V} {u v w : V}
    (h : (u, v) ∈ C.edges) (p : C.Walk v w) : (Walk.cons h p).length = p.length + 1 :=
  rfl

/-- Concatenate two directed walks sharing an intermediate endpoint. -/
@[expose] def append {C : RectifierCircuit α β V} {u v w : V} :
    C.Walk u v → C.Walk v w → C.Walk u w
  | .nil _, q => q
  | .cons h p, q => .cons h (p.append q)

end Walk

/-- Complexity (number of edges) of a rectifier circuit ([Sergeev2014ORComplement], p. 1). -/
@[expose] def size (C : RectifierCircuit α β V) : ℕ :=
  #C.edges

/-- `C` has *depth at most `d`* if every directed walk in `C` has length at most `d`
([Sergeev2014ORComplement], p. 1). -/
@[expose] def HasDepthLE (C : RectifierCircuit α β V) (d : ℕ) : Prop :=
  ∀ ⦃u v : V⦄ (p : C.Walk u v), p.length ≤ d

theorem HasDepthLE.mono {C : RectifierCircuit α β V} {d₁ d₂ : ℕ}
    (h : C.HasDepthLE d₁) (hd : d₁ ≤ d₂) : C.HasDepthLE d₂ :=
  fun _ _ p => (h p).trans hd

/-- If a natural-number layer strictly advances by `1` on every edge and never exceeds `d`, then
the circuit has depth at most `d`. -/
theorem hasDepthLE_of_layer {C : RectifierCircuit α β V} {d : ℕ} (layer : V → ℕ)
    (hstep : ∀ ⦃u v : V⦄, (u, v) ∈ C.edges → layer v = layer u + 1)
    (htop : ∀ v : V, layer v ≤ d) : C.HasDepthLE d := by
  have hwalk {u v : V} (p : C.Walk u v) : layer v = layer u + p.length := by
    induction p with
    | nil _ => simp
    | cons h _ ih => rw [ih, hstep h, Walk.length_cons, Nat.add_right_comm, Nat.add_assoc]
  exact fun _ v p => (Nat.le_add_left _ _).trans ((hwalk p).symm ▸ htop v)

/-- `C` *computes* (implements) `A : Matrix α β Bool` if `A i j = true` iff there is a directed walk
from `inp j` to `out i` ([Sergeev2014ORComplement], p. 1). -/
@[expose] def Computes (C : RectifierCircuit α β V) (A : Matrix α β Bool) : Prop :=
  ∀ (i : α) (j : β), A i j = true ↔ Nonempty (C.Walk (C.inp j) (C.out i))

theorem inp_ne_out (C : RectifierCircuit α β V) (j : β) (i : α) : C.inp j ≠ C.out i :=
  Set.disjoint_iff_forall_ne.mp C.disjoint_poles ⟨j, rfl⟩ ⟨i, rfl⟩

/-- Reindex the vertex type of a rectifier circuit along an equivalence `e : V ≃ V'`. -/
@[expose] def reindexVertices (C : RectifierCircuit α β V) (e : V ≃ V') :
    RectifierCircuit α β V' where
  edges := C.edges.map (Equiv.prodCongr e e).toEmbedding
  inp := C.inp.trans e.toEmbedding
  out := C.out.trans e.toEmbedding
  disjoint_poles := by
    refine Set.disjoint_iff_forall_ne.mpr ?_
    rintro _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ h
    exact C.inp_ne_out j i (e.injective h)

@[simp] theorem size_reindexVertices (C : RectifierCircuit α β V) (e : V ≃ V') :
    (C.reindexVertices e).size = C.size :=
  card_map _

private def Walk.mapEquiv {C : RectifierCircuit α β V} (e : V ≃ V') {u v : V} :
    C.Walk u v → (C.reindexVertices e).Walk (e u) (e v)
  | .nil u => .nil (e u)
  | .cons h p => .cons (mem_map.mpr ⟨_, h, rfl⟩) (p.mapEquiv e)

private def Walk.unmapEquiv {C : RectifierCircuit α β V} (e : V ≃ V') {u' v' : V'} :
    (C.reindexVertices e).Walk u' v' → C.Walk (e.symm u') (e.symm v')
  | .nil u' => .nil (e.symm u')
  | @Walk.cons _ _ _ _ u' v' _ h p =>
      have he : (e.symm u', e.symm v') ∈ C.edges := by
        obtain ⟨⟨a, b⟩, hab, heq⟩ := mem_map.mp h
        simp only [Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_apply,
          Prod.mk.injEq] at heq
        rw [← heq.1, ← heq.2, e.symm_apply_apply, e.symm_apply_apply]
        exact hab
      .cons he (p.unmapEquiv e)

private theorem Walk.length_unmapEquiv {C : RectifierCircuit α β V} (e : V ≃ V') {u' v' : V'} :
    (p : (C.reindexVertices e).Walk u' v') → (p.unmapEquiv e).length = p.length
  | .nil _ => rfl
  | .cons _ p => congrArg (· + 1) (p.length_unmapEquiv e)

theorem Computes.reindexVertices {C : RectifierCircuit α β V} {A : Matrix α β Bool}
    (hC : C.Computes A) (e : V ≃ V') : (C.reindexVertices e).Computes A := by
  intro i j
  rw [hC i j]
  refine ⟨fun ⟨p⟩ => ⟨p.mapEquiv e⟩, fun ⟨q⟩ => ⟨?_⟩⟩
  simpa only [RectifierCircuit.reindexVertices, Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.symm_apply_apply] using q.unmapEquiv e

theorem HasDepthLE.reindexVertices {C : RectifierCircuit α β V} {d : ℕ}
    (hC : C.HasDepthLE d) (e : V ≃ V') : (C.reindexVertices e).HasDepthLE d :=
  fun _ _ p => p.length_unmapEquiv e ▸ hC (p.unmapEquiv e)

/-- Reindex the input and output pole types of a rectifier circuit along equivalences. -/
@[expose] def reindexPoles (C : RectifierCircuit α β V) (eα : α ≃ α') (eβ : β ≃ β') :
    RectifierCircuit α' β' V where
  edges := C.edges
  inp := eβ.symm.toEmbedding.trans C.inp
  out := eα.symm.toEmbedding.trans C.out
  disjoint_poles := by
    refine Set.disjoint_iff_forall_ne.mpr ?_
    rintro _ ⟨j', rfl⟩ _ ⟨i', rfl⟩ h
    exact C.inp_ne_out (eβ.symm j') (eα.symm i') h

@[simp] theorem size_reindexPoles (C : RectifierCircuit α β V) (eα : α ≃ α') (eβ : β ≃ β') :
    (C.reindexPoles eα eβ).size = C.size := by
  simp only [size, reindexPoles]

private def Walk.toReindexPoles {C : RectifierCircuit α β V} (eα : α ≃ α') (eβ : β ≃ β')
    {u v : V} : C.Walk u v → (C.reindexPoles eα eβ).Walk u v
  | .nil u => .nil u
  | .cons h p => .cons h (p.toReindexPoles eα eβ)

private def Walk.ofReindexPoles {C : RectifierCircuit α β V} (eα : α ≃ α') (eβ : β ≃ β')
    {u v : V} : (C.reindexPoles eα eβ).Walk u v → C.Walk u v
  | .nil u => .nil u
  | .cons h p => .cons h (p.ofReindexPoles eα eβ)

private theorem Walk.length_ofReindexPoles {C : RectifierCircuit α β V} (eα : α ≃ α')
    (eβ : β ≃ β') {u v : V} :
    (p : (C.reindexPoles eα eβ).Walk u v) → (p.ofReindexPoles eα eβ).length = p.length
  | .nil _ => rfl
  | .cons _ p => congrArg (· + 1) (p.length_ofReindexPoles eα eβ)

theorem HasDepthLE.reindexPoles {C : RectifierCircuit α β V} {d : ℕ}
    (hC : C.HasDepthLE d) (eα : α ≃ α') (eβ : β ≃ β') : (C.reindexPoles eα eβ).HasDepthLE d :=
  fun _ _ p => p.length_ofReindexPoles eα eβ ▸ hC (p.ofReindexPoles eα eβ)

theorem Computes.reindexPoles {C : RectifierCircuit α β V} {A : Matrix α β Bool}
    (hC : C.Computes A) (eα : α ≃ α') (eβ : β ≃ β') :
    (C.reindexPoles eα eβ).Computes (Matrix.reindex eα eβ A) := by
  intro i' j'
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hC (eα.symm i') (eβ.symm j'),
    RectifierCircuit.reindexPoles, Embedding.trans_apply, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨p⟩ => ⟨p.toReindexPoles eα eβ⟩, fun ⟨q⟩ => ⟨q.ofReindexPoles eα eβ⟩⟩

/-- The canonical depth-`1` rectifier circuit for `A : Matrix α β Bool` on vertex set `β ⊕ α`,
placing one directed edge `Sum.inl j → Sum.inr i` for each entry `A i j = true`. -/
@[expose] def direct [Fintype α] [Fintype β] (A : Matrix α β Bool) :
    RectifierCircuit α β (β ⊕ α) where
  edges := ((univ : Finset (α × β)).filter fun p => A p.1 p.2 = true).map
    ⟨fun p => (Sum.inl p.2, Sum.inr p.1), fun p₁ p₂ h => by
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.2 h.1⟩
  inp := Embedding.inl
  out := Embedding.inr
  disjoint_poles := by
    refine Set.disjoint_iff_forall_ne.mpr ?_
    rintro _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ h
    simp only [Embedding.inl_apply, Embedding.inr_apply] at h
    nomatch h

@[simp] theorem size_direct [Fintype α] [Fintype β] (A : Matrix α β Bool) :
    (direct A).size = boolMatrixWeight A := card_map _

theorem hasDepthLE_one_direct [Fintype α] [Fintype β] (A : Matrix α β Bool) :
    (direct A).HasDepthLE 1 := by
  refine hasDepthLE_of_layer (Sum.elim (fun _ => 0) (fun _ => 1)) (fun _ _ huv => ?_)
    fun x => by cases x <;> simp
  rcases mem_map.mp huv with ⟨⟨_, _⟩, -, ⟨⟩⟩
  rfl

/-- Any walk between distinct vertices `u ≠ w` begins with at least one directed edge `(u, v)`
followed by a walk from `v` to `w`. -/
theorem Walk.uncons {C : RectifierCircuit α β V} {u w : V} (hne : u ≠ w) :
    C.Walk u w → ∃ v : V, (u, v) ∈ C.edges ∧ Nonempty (C.Walk v w)
  | .nil _ => False.elim (hne rfl)
  | .cons he q => ⟨_, he, ⟨q⟩⟩

theorem computes_direct [Fintype α] [Fintype β] (A : Matrix α β Bool) :
    (direct A).Computes A := by
  intro i j
  refine ⟨fun hij => ?_, fun ⟨p⟩ => ?_⟩
  · exact ⟨.cons (mem_map.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, rfl⟩) (.nil _)⟩
  · rcases p with _ | ⟨h, q⟩
    obtain ⟨⟨i', j'⟩, hmem, heq⟩ := mem_map.mp h
    cases heq
    rcases q with _ | ⟨h₂, _⟩
    · exact (mem_filter.mp hmem).2
    · obtain ⟨_, -, heq₂⟩ := mem_map.mp h₂
      nomatch heq₂

private theorem card_ite_filter_embedding_le {γ : Type*} [Fintype γ] [DecidableEq V]
    (S : Finset γ) (f : γ ↪ V) (v : V) {K : ℕ} (hK : 1 < K) :
    #(if #S < K then S else univ.filter fun x => f x = v) ≤ K - 1 := by
  split_ifs with hlt
  · omega
  · have hle1 : #(univ.filter fun x : γ => f x = v) ≤ 1 :=
      card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
        f.injective ((mem_filter.mp hx₁).2.trans (mem_filter.mp hx₂).2.symm)
    omega

/-- Walk induction for Pippenger's threshold-edge argument: when `#(inSet u) < l` and `j ∈ inSet u`,
some edge along any nontrivial walk `u →* out i` charges `(i, j)` to `(smallOut e.2, smallIn e.1)`.
-/
private theorem walk_charge_of_bipartiteFree
    {C : RectifierCircuit α β V} {k l : ℕ}
    {inSet smallIn : V → Finset β} {outSet smallOut : V → Finset α}
    (hin_mono : ∀ {u w : V}, (u, w) ∈ C.edges → inSet u ⊆ inSet w)
    (hrect_vertex : ∀ v : V, l ≤ #(inSet v) → #(outSet v) < k)
    (hsmallIn : ∀ {u j}, j ∈ inSet u → #(inSet u) < l → j ∈ smallIn u)
    (hsmallOut : ∀ {v i}, Nonempty (C.Walk v (C.out i)) → #(outSet v) < k → i ∈ smallOut v)
    (hsmallOut_self : ∀ i, i ∈ smallOut (C.out i)) {i : α} {j : β} :
    ∀ {u z : V}, C.Walk u z → z = C.out i → u ≠ z → j ∈ inSet u → #(inSet u) < l →
      ∃ e ∈ C.edges, i ∈ smallOut e.2 ∧ j ∈ smallIn e.1 := by
  intro u z q
  induction q with
  | nil _ => exact fun _ hne => False.elim (hne rfl)
  | @cons u v z he q' ih =>
    intro hz _ hju hul
    have hjin : j ∈ smallIn u := hsmallIn hju hul
    by_cases hv_out : v = z
    · subst hv_out hz
      exact ⟨(u, C.out i), he, hsmallOut_self i, hjin⟩
    · by_cases hvl : #(inSet v) < l
      · exact ih hz hv_out (hin_mono he hju) hvl
      · subst hz
        exact ⟨(u, v), he, hsmallOut ⟨q'⟩ (hrect_vertex v (by omega)), hjin⟩

/-- **Pippenger–Nechiporuk edge-rectangle cover** ([JuknaSergeev2013], §3.3, Theorem 3.9,
pp. 32–33; [Nechiporuk1970]): if a rectifier circuit `C` computes a Boolean matrix `A` containing
no `k × l` all-`true` submatrix (`2 ≤ k`, `2 ≤ l`), then each edge `e ∈ C.edges` can be assigned an
all-`true` subrectangle `R e × L e` of `A` with `#(R e) < k` and `#(L e) < l` covering every `true`
entry of `A`. -/
theorem Computes.exists_rect_cover_of_bipartiteFree [Finite α] [Finite β]
    {C : RectifierCircuit α β V} {A : Matrix α β Bool} (hC : C.Computes A) {k l : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hA : ∀ (I : Finset α) (J : Finset β), #I = k → #J = l →
      ¬ (∀ i ∈ I, ∀ j ∈ J, A i j = true)) :
    ∃ (R : V × V → Finset α) (L : V × V → Finset β),
      (∀ e ∈ C.edges, #(R e) < k ∧ #(L e) < l ∧ ∀ a ∈ R e, ∀ b ∈ L e, A a b = true) ∧
      (∀ i j, A i j = true → ∃ e ∈ C.edges, i ∈ R e ∧ j ∈ L e) := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hk1 : 1 < k := by omega
  have hl1 : 1 < l := by omega
  set inSet : V → Finset β := fun v => univ.filter fun j => Nonempty (C.Walk (C.inp j) v)
  set outSet : V → Finset α := fun v => univ.filter fun i => Nonempty (C.Walk v (C.out i))
  set smallIn : V → Finset β :=
    fun u => if #(inSet u) < l then inSet u else univ.filter fun j => C.inp j = u
  set smallOut : V → Finset α :=
    fun w => if #(outSet w) < k then outSet w else univ.filter fun i => C.out i = w
  have hin_mono {u w : V} (he : (u, w) ∈ C.edges) : inSet u ⊆ inSet w := fun j hj =>
    let ⟨p⟩ := (mem_filter.mp hj).2
    mem_filter.mpr ⟨mem_univ _, ⟨p.append (.cons he (.nil w))⟩⟩
  have hrect_vertex (v : V) (hin : l ≤ #(inSet v)) : #(outSet v) < k := by
    by_contra hout
    obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq (s := outSet v) (Nat.not_lt.mp hout)
    obtain ⟨J, hJsub, hJcard⟩ := exists_subset_card_eq (s := inSet v) hin
    exact hA I J hIcard hJcard fun i hi j hj => (hC i j).mpr <|
      (mem_filter.mp (hJsub hj)).2.elim fun p₁ =>
        (mem_filter.mp (hIsub hi)).2.elim fun p₂ => ⟨p₁.append p₂⟩
  have hmem_in (u : V) {j : β} (hj : j ∈ smallIn u) : Nonempty (C.Walk (C.inp j) u) := by
    dsimp only [smallIn] at hj
    split_ifs at hj
    · exact (mem_filter.mp hj).2
    · exact (mem_filter.mp hj).2 ▸ ⟨.nil _⟩
  have hmem_out (w : V) {i : α} (hi : i ∈ smallOut w) : Nonempty (C.Walk w (C.out i)) := by
    dsimp only [smallOut] at hi
    split_ifs at hi
    · exact (mem_filter.mp hi).2
    · exact (mem_filter.mp hi).2 ▸ ⟨.nil _⟩
  refine ⟨fun e => smallOut e.2, fun e => smallIn e.1, fun e he =>
      ⟨Nat.lt_of_le_pred (by omega) (card_ite_filter_embedding_le (outSet e.2) C.out e.2 hk1),
       Nat.lt_of_le_pred (by omega) (card_ite_filter_embedding_le (inSet e.1) C.inp e.1 hl1),
       fun a ha b hb => ?_⟩, fun i j hij => ?_⟩
  · obtain ⟨p₁⟩ := hmem_in e.1 hb
    obtain ⟨p₂⟩ := hmem_out e.2 ha
    exact (hC a b).mpr ⟨p₁.append (.cons he p₂)⟩
  · obtain ⟨p⟩ := (hC i j).mp hij
    by_cases hjl : #(inSet (C.inp j)) < l
    · exact walk_charge_of_bipartiteFree hin_mono hrect_vertex
        (fun hju hul => by simpa only [smallIn, hul, ↓reduceIte] using hju)
        (fun hq hout => by
          simpa only [smallOut, outSet, hout, ↓reduceIte, mem_filter, mem_univ, true_and] using hq)
        (fun i => by
          dsimp only [smallOut]
          split_ifs
          · exact mem_filter.mpr ⟨mem_univ _, ⟨.nil _⟩⟩
          · exact mem_filter.mpr ⟨mem_univ _, rfl⟩)
        p rfl (C.inp_ne_out j i) (mem_filter.mpr ⟨mem_univ _, ⟨.nil _⟩⟩) hjl
    · obtain ⟨v, he, ⟨q'⟩⟩ := p.uncons (C.inp_ne_out j i)
      have hout_v := hrect_vertex v ((Nat.not_lt.mp hjl).trans (card_le_card (hin_mono he)))
      refine ⟨(C.inp j, v), he, ?_, ?_⟩
      · simpa only [smallOut, outSet, hout_v, ↓reduceIte, mem_filter, mem_univ, true_and] using ⟨q'⟩
      · simp only [smallIn, hjl, ↓reduceIte, mem_filter, mem_univ, and_self]

/-- **Asymmetric Nechiporuk rectangle-free rectifier bound** ([JuknaSergeev2013], §3.3, Theorem 3.9,
pp. 32–33; [Nechiporuk1970]): if a rectifier circuit `C` computes a Boolean matrix `A` containing no
`k × l` all-`true` submatrix (`2 ≤ k`, `2 ≤ l`), then
`boolMatrixWeight A ≤ (k - 1) * (l - 1) * C.size`. -/
theorem Computes.boolMatrixWeight_le_mul_size_of_bipartiteFree [Fintype α] [Fintype β]
    {C : RectifierCircuit α β V} {A : Matrix α β Bool} (hC : C.Computes A) {k l : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hA : ∀ (I : Finset α) (J : Finset β), #I = k → #J = l →
      ¬ (∀ i ∈ I, ∀ j ∈ J, A i j = true)) :
    boolMatrixWeight A ≤ (k - 1) * (l - 1) * C.size := by
  classical
  obtain ⟨R, L, hRL, hcov⟩ := hC.exists_rect_cover_of_bipartiteFree hk hl hA
  refine (card_le_card_mul_of_forall_exists (t := C.edges) (fun e => R e ×ˢ L e)
    (fun ⟨i, j⟩ hp =>
      let ⟨e, he, hi, hj⟩ := hcov i j (mem_filter.mp hp).2
      ⟨e, he, mem_product.mpr ⟨hi, hj⟩⟩)
    fun e he => by
      obtain ⟨hRk, hLl, -⟩ := hRL e he
      rw [card_product]
      exact Nat.mul_le_mul (Nat.le_sub_one_of_lt hRk) (Nat.le_sub_one_of_lt hLl)).trans_eq
    (by rw [size]; ring)

/-- **Nechiporuk's rectangle-free rectifier bound** ([JuknaSergeev2013], §3.3, Theorem 3.9,
pp. 32–33, taking `k = l = K - 1`; [Nechiporuk1970]; [Sergeev2014ORComplement], p. 3 quotes the
weaker denominator `K ^ 2`): if a rectifier circuit `C` computes a `K`-free Boolean matrix `A`, then
`boolMatrixWeight A ≤ (K - 1) ^ 2 * C.size`. -/
theorem Computes.boolMatrixWeight_le_sq_pred_mul_size [Fintype α] [Fintype β]
    {C : RectifierCircuit α β V} {A : Matrix α β Bool} (hC : C.Computes A) {K : ℕ}
    (hA : IsRectangleFreeMatrix A K) :
    boolMatrixWeight A ≤ (K - 1) ^ 2 * C.size := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hA.pos) with rfl | hK2
  · exact hA.boolMatrixWeight_eq_zero.trans_le (Nat.zero_le _)
  · simpa only [sq] using hC.boolMatrixWeight_le_mul_size_of_bipartiteFree hK2 hK2 hA

end RectifierCircuit

/-- **Rectifier (`OR`) complexity** `OR(A)` of a Boolean matrix `A`: the minimum number of edges
in a finite rectifier circuit computing `A`, or `⊤` if no finite rectifier circuit computes `A`
(for example when `α` or `β` is infinite) ([Sergeev2014ORComplement], p. 1). -/
noncomputable def orComplexity (A : Matrix α β Bool) : ℕ∞ :=
  ⨅ (k : ℕ) (C : RectifierCircuit α β (Fin k)) (_ : C.Computes A), (C.size : ℕ∞)

/-- **Bounded-depth rectifier (`OR`) complexity** `OR_d(A)` of a Boolean matrix `A`: the minimum
number of edges in a finite rectifier circuit of depth at most `d` computing `A`, or `⊤` if none
exists ([Sergeev2014ORComplement], p. 1).

Because `RectifierCircuit` omits the pole-restriction conditions 1)–3) of [Lupanov1956],
section 2° (English translation PDF pp. 1–2), this measure is more permissive on poles than
Lupanov's `B_r` (at `d = 2`, `orDepthComplexity 2 Aᵀ ≤ B₂(A)` with strict inequality `4 < 5` on
the `3 × 2` all-`true` matrix). Lower bounds here apply to Lupanov's restricted circuits of the
same depth, while an upper bound carried over from Lupanov's restricted measure `B_r` to
`orDepthComplexity r` is only a weaker corollary; cited bounds on `B_r` have a separate
formalization scope. -/
noncomputable def orDepthComplexity (d : ℕ) (A : Matrix α β Bool) : ℕ∞ :=
  ⨅ (k : ℕ) (C : RectifierCircuit α β (Fin k)) (_ : C.Computes A) (_ : C.HasDepthLE d),
    (C.size : ℕ∞)

/-- Any finite rectifier circuit `C` computing `A` bounds `orComplexity A` by `C.size`. -/
theorem RectifierCircuit.Computes.orComplexity_le [Finite V]
    {C : RectifierCircuit α β V} {A : Matrix α β Bool} (hC : C.Computes A) :
    orComplexity A ≤ C.size := by
  cases nonempty_fintype V
  rw [orComplexity]
  exact iInf_le_of_le (Fintype.card V) <|
    iInf_le_of_le (C.reindexVertices (Fintype.equivFin V)) <|
    iInf_le_of_le (hC.reindexVertices _) <|
    Nat.cast_le.mpr (C.size_reindexVertices _).le

/-- Any finite rectifier circuit `C` of depth at most `d` computing `A` bounds
`orDepthComplexity d A` by `C.size`. -/
theorem RectifierCircuit.Computes.orDepthComplexity_le [Finite V]
    {C : RectifierCircuit α β V} {A : Matrix α β Bool} (hC : C.Computes A) {d : ℕ}
    (hd : C.HasDepthLE d) :
    orDepthComplexity d A ≤ C.size := by
  cases nonempty_fintype V
  rw [orDepthComplexity]
  exact iInf_le_of_le (Fintype.card V) <|
    iInf_le_of_le (C.reindexVertices (Fintype.equivFin V)) <|
    iInf_le_of_le (hC.reindexVertices _) <|
    iInf_le_of_le (hd.reindexVertices _) <|
    Nat.cast_le.mpr (C.size_reindexVertices _).le

/-- A lower bound holds for `orComplexity A` whenever it holds for the size of every finite
rectifier circuit computing `A`. -/
theorem le_orComplexity {A : Matrix α β Bool} {m : ℕ∞}
    (h : ∀ (k : ℕ) (C : RectifierCircuit α β (Fin k)), C.Computes A → m ≤ C.size) :
    m ≤ orComplexity A :=
  le_iInf fun k => le_iInf fun C => le_iInf fun hC => h k C hC

/-- A lower bound holds for `orDepthComplexity d A` whenever it holds for the size of every finite
rectifier circuit of depth at most `d` computing `A`. -/
theorem le_orDepthComplexity {d : ℕ} {A : Matrix α β Bool} {m : ℕ∞}
    (h : ∀ (k : ℕ) (C : RectifierCircuit α β (Fin k)),
      C.Computes A → C.HasDepthLE d → m ≤ C.size) :
    m ≤ orDepthComplexity d A :=
  le_iInf fun k => le_iInf fun C => le_iInf fun hC => le_iInf fun hd => h k C hC hd

/-- When the row index type is infinite, no finite rectifier circuit admits an injective output
pole embedding `α ↪ Fin k`, so `orComplexity A = ⊤`. -/
theorem orComplexity_eq_top_of_infinite_left [Infinite α] (A : Matrix α β Bool) :
    orComplexity A = ⊤ :=
  top_unique <| le_orComplexity fun _ C _ => by
    have : Finite α := Finite.of_injective C.out C.out.injective
    exact False.elim (not_finite α)

/-- When the column index type is infinite, no finite rectifier circuit admits an injective input
pole embedding `β ↪ Fin k`, so `orComplexity A = ⊤`. -/
theorem orComplexity_eq_top_of_infinite_right [Infinite β] (A : Matrix α β Bool) :
    orComplexity A = ⊤ :=
  top_unique <| le_orComplexity fun _ C _ => by
    have : Finite β := Finite.of_injective C.inp C.inp.injective
    exact False.elim (not_finite β)

/-- Every finite Boolean matrix has finite rectifier complexity. -/
theorem orComplexity_ne_top [Finite α] [Finite β] (A : Matrix α β Bool) :
    orComplexity A ≠ ⊤ := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (RectifierCircuit.computes_direct A).orComplexity_le

/-- Every finite Boolean matrix is computed by a finite rectifier circuit achieving
`orComplexity A`. -/
theorem exists_computes_size_eq_orComplexity [Finite α] [Finite β] (A : Matrix α β Bool) :
    ∃ (k : ℕ) (C : RectifierCircuit α β (Fin k)),
      C.Computes A ∧ (C.size : ℕ∞) = orComplexity A := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  let S := {p : Σ k : ℕ, RectifierCircuit α β (Fin k) // p.snd.Computes A}
  have hne : Nonempty S :=
    ⟨⟨⟨Fintype.card (β ⊕ α),
      (RectifierCircuit.direct A).reindexVertices (Fintype.equivFin (β ⊕ α))⟩,
      (RectifierCircuit.computes_direct A).reindexVertices _⟩⟩
  obtain ⟨⟨⟨k, C⟩, hC⟩, hmin⟩ := ENat.exists_eq_iInf fun p : S =>
    let ⟨⟨_, D⟩, _⟩ := p
    (D.size : ℕ∞)
  refine ⟨k, C, hC, hmin.trans (le_antisymm ?_ ?_)⟩
  · exact le_orComplexity fun k' C' hC' => iInf_le_of_le ⟨⟨k', C'⟩, hC'⟩ le_rfl
  · exact le_iInf fun ⟨⟨_, C'⟩, hC'⟩ => hC'.orComplexity_le

/-- At depth `0`, any Boolean matrix with a `true` entry has `orDepthComplexity 0 A = ⊤`, since
distinct input and output poles admit no zero-edge walk. -/
theorem orDepthComplexity_zero_eq_top {A : Matrix α β Bool} {i : α} {j : β}
    (hij : A i j = true) : orDepthComplexity 0 A = ⊤ := by
  refine top_unique (le_orDepthComplexity fun _ C hC hd => False.elim ?_)
  obtain ⟨p⟩ := (hC i j).mp hij
  obtain ⟨_, he, ⟨q⟩⟩ := p.uncons (C.inp_ne_out j i)
  exact Nat.not_succ_le_zero q.length (hd (.cons he q))

/-- Unrestricted `OR`-complexity never exceeds depth-`d` `OR`-complexity. -/
theorem orComplexity_le_orDepthComplexity (d : ℕ) (A : Matrix α β Bool) :
    orComplexity A ≤ orDepthComplexity d A :=
  le_orDepthComplexity fun _ _ hC _ => hC.orComplexity_le

/-- Increasing the allowed depth `d` can only decrease `orDepthComplexity d A`. -/
theorem orDepthComplexity_anti {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (A : Matrix α β Bool) :
    orDepthComplexity d₂ A ≤ orDepthComplexity d₁ A :=
  le_orDepthComplexity fun _ _ hC hd₁ => hC.orDepthComplexity_le (hd₁.mono hd)

/-- Depth-`1` `OR`-complexity is at most `boolMatrixWeight A`. -/
theorem orDepthComplexity_one_le_boolMatrixWeight [Fintype α] [Fintype β] (A : Matrix α β Bool) :
    orDepthComplexity 1 A ≤ boolMatrixWeight A := by
  simpa only [RectifierCircuit.size_direct] using
    (RectifierCircuit.computes_direct A).orDepthComplexity_le
      (RectifierCircuit.hasDepthLE_one_direct A)

/-- Unrestricted `OR`-complexity is at most `boolMatrixWeight A`. -/
theorem orComplexity_le_boolMatrixWeight [Fintype α] [Fintype β] (A : Matrix α β Bool) :
    orComplexity A ≤ boolMatrixWeight A := by
  simpa only [RectifierCircuit.size_direct] using
    (RectifierCircuit.computes_direct A).orComplexity_le

private theorem orComplexity_reindex_le
    (eα : α ≃ α') (eβ : β ≃ β') (A : Matrix α β Bool) :
    orComplexity (Matrix.reindex eα eβ A) ≤ orComplexity A :=
  le_orComplexity fun _ C hC => by
    simpa only [RectifierCircuit.size_reindexPoles] using
      (hC.reindexPoles eα eβ).orComplexity_le

/-- Reindexing rows and columns preserves `orComplexity`. -/
theorem orComplexity_reindex
    (eα : α ≃ α') (eβ : β ≃ β') (A : Matrix α β Bool) :
    orComplexity (Matrix.reindex eα eβ A) = orComplexity A := by
  refine le_antisymm (orComplexity_reindex_le eα eβ A) ?_
  simpa only [← Matrix.reindex_symm, Equiv.symm_apply_apply] using
    orComplexity_reindex_le eα.symm eβ.symm (Matrix.reindex eα eβ A)

private theorem orDepthComplexity_reindex_le (d : ℕ)
    (eα : α ≃ α') (eβ : β ≃ β') (A : Matrix α β Bool) :
    orDepthComplexity d (Matrix.reindex eα eβ A) ≤ orDepthComplexity d A :=
  le_orDepthComplexity fun _ _ hC hd => by
    simpa only [RectifierCircuit.size_reindexPoles] using
      (hC.reindexPoles eα eβ).orDepthComplexity_le (hd.reindexPoles eα eβ)

/-- Reindexing rows and columns preserves `orDepthComplexity`. -/
theorem orDepthComplexity_reindex (d : ℕ) (eα : α ≃ α') (eβ : β ≃ β') (A : Matrix α β Bool) :
    orDepthComplexity d (Matrix.reindex eα eβ A) = orDepthComplexity d A := by
  refine le_antisymm (orDepthComplexity_reindex_le d eα eβ A) ?_
  simpa only [← Matrix.reindex_symm, Equiv.symm_apply_apply] using
    orDepthComplexity_reindex_le d eα.symm eβ.symm (Matrix.reindex eα eβ A)

/-- **Asymmetric Nechiporuk theorem for `OR`-complexity** ([JuknaSergeev2013], §3.3, Theorem 3.9,
pp. 32–33; [Nechiporuk1970]): if a finite Boolean matrix `A` contains no `k × l` all-`true`
submatrix (`2 ≤ k`, `2 ≤ l`), then
`boolMatrixWeight A ≤ (k - 1) * (l - 1) * orComplexity A`. -/
theorem boolMatrixWeight_le_mul_orComplexity_of_bipartiteFree [Fintype α] [Fintype β]
    {A : Matrix α β Bool} {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hA : ∀ (I : Finset α) (J : Finset β), #I = k → #J = l →
      ¬ (∀ i ∈ I, ∀ j ∈ J, A i j = true)) :
    (boolMatrixWeight A : ℕ∞) ≤ ((k - 1) * (l - 1) : ℕ) * orComplexity A := by
  obtain ⟨_, C, hC, hs⟩ := exists_computes_size_eq_orComplexity A
  rw [← hs, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (hC.boolMatrixWeight_le_mul_size_of_bipartiteFree hk hl hA)

/-- **Nechiporuk's theorem for `OR`-complexity** ([JuknaSergeev2013], §3.3, Theorem 3.9, pp. 32–33,
taking `k = l = K - 1`; [Nechiporuk1970]; [Sergeev2014ORComplement], p. 3 quotes the weaker
denominator `K ^ 2`): for every `K`-rectangle-free finite Boolean matrix `A`,
`boolMatrixWeight A ≤ (K - 1) ^ 2 * orComplexity A`. -/
theorem boolMatrixWeight_le_sq_pred_mul_orComplexity [Fintype α] [Fintype β]
    {A : Matrix α β Bool} {K : ℕ} (hA : IsRectangleFreeMatrix A K) :
    (boolMatrixWeight A : ℕ∞) ≤ ((K - 1) ^ 2 : ℕ) * orComplexity A := by
  obtain ⟨_, C, hC, hs⟩ := exists_computes_size_eq_orComplexity A
  rw [← hs, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (hC.boolMatrixWeight_le_sq_pred_mul_size hA)

/-- For every `2`-rectangle-free finite Boolean matrix `A`, `orComplexity A = boolMatrixWeight A`
([JuknaSergeev2013], §3.3, Theorem 3.9, p. 33; [Sergeev2014ORComplement], p. 1;
[Nechiporuk1970]). -/
theorem orComplexity_eq_boolMatrixWeight_of_isRectangleFree_two [Fintype α] [Fintype β]
    {A : Matrix α β Bool} (hA : IsRectangleFreeMatrix A 2) :
    orComplexity A = boolMatrixWeight A :=
  le_antisymm (orComplexity_le_boolMatrixWeight A)
    (by simpa using boolMatrixWeight_le_sq_pred_mul_orComplexity hA)

/-- For every `2`-rectangle-free finite Boolean matrix `A` and every `1 ≤ d`,
`orDepthComplexity d A = boolMatrixWeight A` ([JuknaSergeev2013], §3.3, Theorem 3.9, p. 33;
[Sergeev2014ORComplement], p. 1; [Nechiporuk1970]). -/
theorem orDepthComplexity_eq_boolMatrixWeight_of_isRectangleFree_two [Fintype α] [Fintype β]
    {A : Matrix α β Bool} (hA : IsRectangleFreeMatrix A 2) {d : ℕ} (hd : 1 ≤ d) :
    orDepthComplexity d A = boolMatrixWeight A :=
  le_antisymm ((orDepthComplexity_anti hd A).trans (orDepthComplexity_one_le_boolMatrixWeight A))
    (orComplexity_eq_boolMatrixWeight_of_isRectangleFree_two hA ▸
      orComplexity_le_orDepthComplexity d A)

end Cslib.Circuits
