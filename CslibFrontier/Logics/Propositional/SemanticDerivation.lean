/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.DagProtocol
public import CslibFrontier.Computability.Communication.Operations

/-!
# Feasible interpolation for semantic derivations

A *semantic derivation* [Krajíček, Definition 4.1][Krajicek1997] is a sequence of sets of truth
assignments in which every set is an initial set or contains the intersection of two earlier ones.
Translating each line to its set of models turns a refutation in a sound line-based proof system
whose rules have at most two premises, such as resolution or cutting planes, into a semantic
derivation of `∅` with the same number of lines.

Split the variables into shared variables `X` and private variables `Y` and `Z`, take initial sets
`𝒜` depending only on `X ⊕ Y` and `ℬ` depending only on `X ⊕ Z`, and view them as cylinders on
`X ⊕ (Y ⊕ Z)` (`SemanticDerivation.leftCylinder`, `SemanticDerivation.rightCylinder`). Krajíček's
interpolation theorem [Krajíček, Theorem 5.1][Krajicek1997] says that if a semantic derivation of
`∅` from these cylinders has `k` lines, each of communication complexity at most `t`, then a circuit
with `(k + 2 n) · 2 ^ O(t)` gates, where `n` is the number of shared variables, separates the shared
parts of the models of `𝒜` from those of `ℬ`; in the monotone case the bound is
`(k + n) · 2 ^ O(t)`. The bound proved here, `(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)`, does not depend
on `n` and so sharpens the source's (see the implementation notes). The
two players, Alice holding a model `(u, q)` of `𝒜` and Bob a model `(v, r)` of `ℬ`, walk backwards
through the derivation along lines falsified by the mixed assignment `(v, q, r)`, starting from `∅`.
Such a walk cannot stop at a derived line, and it cannot reach a `ℬ`-cylinder, which `(v, r)`
satisfies. So it ends at an `𝒜`-cylinder satisfied by `(u, q)` and falsified by `(v, q)`, where
the players find a coordinate `i` with `u i ≠ v i`. This is a dag-like protocol for the
Karchmer–Wigderson game (`Cslib.Communication.DagProtocol`), and such protocols give circuits
(`Cslib.Communication.DagProtocol.Solves.exists_circuit`).

## Main definitions

* `Cslib.Logic.PL.IsSemanticDerivation`, `Cslib.Logic.PL.IsSemanticRefutation`: semantic
  derivations [Krajíček, Definition 4.1][Krajicek1997].
* `Cslib.Logic.PL.SemanticDerivation.commComplexity`,
  `Cslib.Logic.PL.SemanticDerivation.monotoneCommComplexity`: the communication complexity `CC` and
  the monotone communication complexity `MCC_U` of a set of assignments
  [Krajíček, Definition 4.3][Krajicek1997].

## Main results

* `Cslib.Logic.PL.IsSemanticDerivation.mem_of_forall_mem`,
  `Cslib.Logic.PL.IsSemanticRefutation.not_exists_forall_mem`: soundness.
* `Cslib.Logic.PL.IsSemanticRefutation.preimage`: refutations pull back along any map, so a
  refutation restricts to any set of points.
* `Cslib.Logic.PL.IsSemanticRefutation.exists_dagProtocol`: the protocol of the proof, with
  communication `2 t` and one inner node per line, under hypotheses weaker than `CC ≤ t`.
* `Cslib.Logic.PL.IsSemanticRefutation.exists_circuit`,
  `Cslib.Logic.PL.IsSemanticRefutation.exists_monotone_circuit`: the resulting separating circuits.
* `Cslib.Logic.PL.IsSemanticRefutation.exists_circuit_of_commComplexity_le`,
  `Cslib.Logic.PL.IsSemanticRefutation.exists_monotone_circuit_of_monotoneCommComplexity_le`:
  **Krajíček's interpolation theorem for semantic derivations**
  [Krajíček, Theorem 5.1][Krajicek1997]. A refutation with `k` lines of communication complexity
  at most `t` gives a separating circuit with at most `(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates,
  and a monotone one under the monotonicity condition. This sharpens the source's bounds
  `(k + 2 n) · 2 ^ O(t)` and `(k + n) · 2 ^ O(t)`.
* `Cslib.Logic.PL.IsSemanticRefutation.lt_of_forall_lt_size`: the transfer of monotone circuit
  lower bounds to lower bounds on the number of lines.

## Implementation notes

* Lines are sets of assignments `W → Bool`. Besides initial sets and the semantic rule, a line may
  be `Set.univ`, so that axioms of a proof system, such as `x ≥ 0` in cutting planes, can be the
  first line of a derivation; Definition 4.1 has no axioms. A refutation contains `∅` somewhere.
* Alice's and Bob's inputs are a model `(u, q)` of `𝒜` and a model `(v, r)` of `ℬ`; in
  Definition 4.3 these are `(u, q_u)` and `(v, r_v)`. The protocol fixes witnesses `q` for `u` and
  `r` for `v` (`Classical.choice`), so it is non-uniform, like the circuit it yields.
* The protocol is a simplification of the one in the proof of Theorem 5.1. That protocol may stop
  at any line where exactly one of `(u, q, r)` and `(v, q, r)` lies; this one always continues to an
  `𝒜`-cylinder, where `(u, q, r)` lies. So it decides membership of `(v, q, r)` (task 2 of
  Definition 4.3) at every line, finds a coordinate (task 3) only at `𝒜`-cylinders, and never
  decides membership of `(u, q, r)` (task 1). Each node sends at most `2 t` bits, and the main
  theorem `IsSemanticRefutation.exists_dagProtocol` assumes bounds only on these two tasks, which
  is weaker than `CC ≤ t`. In the monotone case the second outcome of task 4, some `u' ≥ u` with
  `(u', q, r)` outside the line, cannot occur at an `𝒜`-cylinder when the models of `𝒜` are
  upward closed, so task 4 too is needed only there.
* The `2 n` nodes of the proof labelled `uᵢ = 1 ∧ vᵢ = 0` or `uᵢ = 0 ∧ vᵢ = 1` are answer leaves of
  the dag-like protocol and are not counted, so the circuit bound counts only the `k` lines. This is
  why it has no `n` term, unlike the bound `(k + 2 n) · 2 ^ O(t)` of Theorem 5.1. The constants are
  those of `DagProtocol.Solves.exists_circuit` for communication `2 t`.
* Only the monotone case with respect to `U` (the `𝒜` side) is stated; Theorem 5.1 also has the
  dual case with respect to `V`.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/

@[expose] public section

namespace Cslib.Logic.PL

open Cslib.Communication Cslib.Circuits

variable {W : Type*} {k : ℕ}

/-- A **semantic derivation** from the initial sets `init` [Krajíček, Definition 4.1][Krajicek1997]:
a sequence of `k` sets of points in which every set is an initial set, the whole space, or contains
the intersection of two earlier sets. -/
def IsSemanticDerivation (init : Set (Set W)) (D : Fin k → Set W) : Prop :=
  ∀ j, D j ∈ init ∨ D j = Set.univ ∨ ∃ i₁ i₂ : Fin k, i₁ < j ∧ i₂ < j ∧ D i₁ ∩ D i₂ ⊆ D j

/-- A **semantic refutation** from the initial sets `init`: a semantic derivation containing the
empty set. Its length `k` is the number of lines. -/
def IsSemanticRefutation (init : Set (Set W)) (D : Fin k → Set W) : Prop :=
  IsSemanticDerivation init D ∧ ∃ j, D j = ∅

/-- **Soundness of semantic derivations.** A point lying in every initial set lies in every line.
-/
theorem IsSemanticDerivation.mem_of_forall_mem {init : Set (Set W)} {D : Fin k → Set W}
    (hD : IsSemanticDerivation init D) {w : W} (hw : ∀ S ∈ init, w ∈ S) (j : Fin k) : w ∈ D j := by
  induction j using WellFoundedLT.induction with | _ j ih => ?_
  rcases hD j with h | h | ⟨i₁, i₂, h₁, h₂, h⟩
  · exact hw _ h
  · simp [h]
  · exact h ⟨ih i₁ h₁, ih i₂ h₂⟩

/-- A semantic refutation certifies that no point lies in every initial set. -/
theorem IsSemanticRefutation.not_exists_forall_mem {init : Set (Set W)} {D : Fin k → Set W}
    (hD : IsSemanticRefutation init D) : ¬ ∃ w, ∀ S ∈ init, w ∈ S :=
  fun ⟨_, hw⟩ => let ⟨j, hj⟩ := hD.2; by simpa [hj] using hD.1.mem_of_forall_mem hw j

/-- **Semantic refutations pull back**: the preimages under any map of the lines of a semantic
refutation form a semantic refutation of the preimages of the initial sets. Restricting a
refutation to a set of points is the preimage under its inclusion. -/
theorem IsSemanticRefutation.preimage {X : Type*} {init : Set (Set W)} {D : Fin k → Set W}
    (h : IsSemanticRefutation init D) (φ : X → W) :
    IsSemanticRefutation (Set.preimage φ '' init) fun j => φ ⁻¹' D j :=
  ⟨fun j => (h.1 j).elim (fun hj => .inl ⟨_, hj, rfl⟩)
    (fun hj => hj.elim (fun hu => .inr (.inl (by simp [hu])))
      fun ⟨i₁, i₂, h₁, h₂, hsub⟩ => .inr (.inr ⟨i₁, i₂, h₁, h₂, Set.preimage_mono hsub⟩)),
    let ⟨j, hj⟩ := h.2; ⟨j, by simp [hj]⟩⟩

namespace SemanticDerivation

variable {X Y Z : Type*}

/-- The **cylinder** on `X ⊕ (Y ⊕ Z)` over a set of assignments to `X ⊕ Y`: the assignments whose
restriction to `X ⊕ Y` lies in `S`. Krajíček writes `Ã`. -/
def leftCylinder (S : Set (X ⊕ Y → Bool)) : Set (X ⊕ (Y ⊕ Z) → Bool) :=
  (· ∘ Sum.map id Sum.inl) ⁻¹' S

/-- The **cylinder** on `X ⊕ (Y ⊕ Z)` over a set of assignments to `X ⊕ Z`: the assignments whose
restriction to `X ⊕ Z` lies in `S`. Krajíček writes `B̃`. -/
def rightCylinder (S : Set (X ⊕ Z → Bool)) : Set (X ⊕ (Y ⊕ Z) → Bool) :=
  (· ∘ Sum.map id Sum.inr) ⁻¹' S

/-- The initial sets of a semantic refutation of `𝒜 ∪ ℬ`: the cylinders over the sets in `𝒜` and
those over the sets in `ℬ`. -/
def initSets (𝒜 : Set (Set (X ⊕ Y → Bool))) (ℬ : Set (Set (X ⊕ Z → Bool))) :
    Set (Set (X ⊕ (Y ⊕ Z) → Bool)) :=
  leftCylinder '' 𝒜 ∪ rightCylinder '' ℬ

theorem mem_leftCylinder {S : Set (X ⊕ Y → Bool)} {a : X → Bool} {y : Y → Bool}
    {z : Z → Bool} : Sum.elim a (Sum.elim y z) ∈ leftCylinder S ↔ Sum.elim a y ∈ S := by
  rw [leftCylinder, Set.mem_preimage]
  exact Eq.to_iff (congrArg (· ∈ S) (funext fun | .inl _ | .inr _ => rfl))

theorem mem_rightCylinder {S : Set (X ⊕ Z → Bool)} {a : X → Bool} {y : Y → Bool}
    {z : Z → Bool} : Sum.elim a (Sum.elim y z) ∈ rightCylinder S ↔ Sum.elim a z ∈ S := by
  rw [rightCylinder, Set.mem_preimage]
  exact Eq.to_iff (congrArg (· ∈ S) (funext fun | .inl _ | .inr _ => rfl))

/-- The **models** of a family of sets of assignments to `X ⊕ Y`, as pairs of assignments to `X`
and to `Y`: those lying in every set of the family. -/
def Models (𝒮 : Set (Set (X ⊕ Y → Bool))) : Set ((X → Bool) × (Y → Bool)) :=
  {p | ∀ S ∈ 𝒮, Sum.elim p.1 p.2 ∈ S}

/-- Alice, holding `a = (u, q)`, and Bob, holding `b = (v, r)`: the assignment `(u, q, r)` lies in
`D`. This is task 1 of [Krajíček, Definition 4.3][Krajicek1997]. -/
def MemLeft (D : Set (X ⊕ (Y ⊕ Z) → Bool)) (a : (X → Bool) × (Y → Bool))
    (b : (X → Bool) × (Z → Bool)) : Prop :=
  Sum.elim a.1 (Sum.elim a.2 b.2) ∈ D

/-- Alice, holding `a = (u, q)`, and Bob, holding `b = (v, r)`: the assignment `(v, q, r)` lies in
`D`. This is task 2 of [Krajíček, Definition 4.3][Krajicek1997]. -/
def MemRight (D : Set (X ⊕ (Y ⊕ Z) → Bool)) (a : (X → Bool) × (Y → Bool))
    (b : (X → Bool) × (Z → Bool)) : Prop :=
  Sum.elim b.1 (Sum.elim a.2 b.2) ∈ D

/-- The relation solved by a protocol whose Boolean output **decides** `P`. -/
def Decides {α β : Type*} (P : α → β → Prop) (a : α) (b : β) (z : Bool) : Prop :=
  z = true ↔ P a b

/-- The **search problem** at an initial set `S` of `𝒜`: if `(u, q)` lies in `S` and `(v, q)` does
not, the answer is a coordinate `i` with `R u v i`, such as `u i ≠ v i` (`DiffersAt`) or
`u i = 1 ∧ v i = 0` (`ExceedsAt`). Answers are optional, and `none` is allowed when the promise
fails. -/
def Search (S : Set (X ⊕ Y → Bool)) (R : (X → Bool) → (X → Bool) → X → Prop)
    (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool)) (o : Option X) : Prop :=
  Sum.elim a.1 a.2 ∈ S → Sum.elim b.1 a.2 ∉ S → ∃ i ∈ o, R a.1 b.1 i

section Construction

variable {𝒜 : Set (Set (X ⊕ Y → Bool))} {ℬ : Set (Set (X ⊕ Z → Bool))}
  {D : Fin k → Set (X ⊕ (Y ⊕ Z) → Bool)} {R : (X → Bool) → (X → Bool) → X → Prop} {t : ℕ}
  {mp : Fin k → Protocol ((X → Bool) × (Y → Bool)) ((X → Bool) × (Z → Bool)) Bool}
  {sp : Fin k → Protocol ((X → Bool) × (Y → Bool)) ((X → Bool) × (Z → Bool)) (Option X)}

/-- Alice's witness: an assignment `q` with `(u, q)` a model of `𝒜`, if there is one. -/
private noncomputable def witnessLeft (𝒜 : Set (Set (X ⊕ Y → Bool))) (u : X → Bool) :
    Y → Bool :=
  Classical.epsilon fun q => (u, q) ∈ Models 𝒜

private theorem witnessLeft_mem {u : X → Bool} (h : ∃ q, (u, q) ∈ Models 𝒜) :
    (u, witnessLeft 𝒜 u) ∈ Models 𝒜 :=
  Classical.epsilon_spec h

/-- Bob's witness: an assignment `r` with `(v, r)` a model of `ℬ`, if there is one. -/
private noncomputable def witnessRight (ℬ : Set (Set (X ⊕ Z → Bool))) (v : X → Bool) :
    Z → Bool :=
  Classical.epsilon fun r => (v, r) ∈ Models ℬ

private theorem witnessRight_mem {v : X → Bool} (h : ∃ r, (v, r) ∈ Models ℬ) :
    (v, witnessRight ℬ v) ∈ Models ℬ :=
  Classical.epsilon_spec h

open Classical in
/-- The tree protocol at line `j`, on models `(u, q)` of `𝒜` and `(v, r)` of `ℬ`. The players
decide whether `(v, q, r)` lies in `D j` with `mp j`, and answer `none` if it does. Otherwise, at a
derived line they decide whether `(v, q, r)` lies in the first premise and move to a premise that
does not contain it; at an `𝒜`-cylinder they find a coordinate with `sp j`; at any other line they
answer `none`. -/
private noncomputable def nodeStep (𝒜 : Set (Set (X ⊕ Y → Bool)))
    (D : Fin k → Set (X ⊕ (Y ⊕ Z) → Bool))
    (mp : Fin k → Protocol ((X → Bool) × (Y → Bool)) ((X → Bool) × (Z → Bool)) Bool)
    (sp : Fin k → Protocol ((X → Bool) × (Y → Bool)) ((X → Bool) × (Z → Bool)) (Option X))
    (j : Fin k) :
    Protocol ((X → Bool) × (Y → Bool)) ((X → Bool) × (Z → Bool)) (Option (Fin j ⊕ X)) :=
  if h : ∃ i₁ i₂ : Fin k, i₁ < j ∧ i₂ < j ∧ D i₁ ∩ D i₂ ⊆ D j then
    (mp j).bind fun b => bif b then .output none else
      (mp h.choose).bind fun b' => .output (some (.inl (bif b'
        then ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.1⟩
        else ⟨h.choose, h.choose_spec.choose_spec.1⟩)))
  else if ∃ S ∈ 𝒜, leftCylinder S = D j then
    (mp j).bind fun b => bif b then .output none else (sp j).map (Option.map .inr)
  else .output none

/-- On models of `𝒜` and `ℬ`, the tree protocol at line `j` answers `none` exactly when `(v, q, r)`
lies in `D j`, and otherwise names an earlier line not containing `(v, q, r)` or a coordinate
related by `R`. -/
private theorem nodeStep_spec (hD : IsSemanticDerivation (initSets 𝒜 ℬ) D)
    (hmp : ∀ j, (mp j).Solves (Decides (MemRight (D j))) (Models 𝒜) (Models ℬ))
    (hsp : ∀ j, (∃ S ∈ 𝒜, leftCylinder S = D j) →
      ∃ S ∈ 𝒜, leftCylinder S = D j ∧ (sp j).Solves (Search S R) (Models 𝒜) (Models ℬ))
    {a : (X → Bool) × (Y → Bool)} {b : (X → Bool) × (Z → Bool)} (ha : a ∈ Models 𝒜)
    (hb : b ∈ Models ℬ) (j : Fin k) :
    ((nodeStep 𝒜 D mp sp j).run a b = none ↔ MemRight (D j) a b) ∧
      ∀ s, (nodeStep 𝒜 D mp sp j).run a b = some s →
        s.elim (fun i => ¬ MemRight (D (Fin.castLE j.isLt.le i)) a b) (R a.1 b.1) := by
  have hm (i) : (mp i).run a b = true ↔ MemRight (D i) a b := hmp i a ha b hb
  unfold nodeStep
  split_ifs with h hA
  · obtain ⟨-, -, hsub⟩ := h.choose_spec.choose_spec
    cases hj : (mp j).run a b
    · have hnj : ¬ MemRight (D j) a b := fun h' => Bool.false_ne_true (hj ▸ (hm j).2 h')
      simp only [Protocol.run_bind, hj, Bool.cond_false, Protocol.run_output, reduceCtorEq, hnj,
        true_and, Option.some.injEq, forall_eq']
      cases hi : (mp h.choose).run a b <;>
        simp only [Bool.cond_false, Bool.cond_true, Sum.elim_inl, Fin.castLE_mk, Fin.eta]
      exacts [fun h' => Bool.false_ne_true (hi ▸ (hm _).2 h'),
        fun h' => hnj (hsub ⟨(hm _).1 hi, h'⟩)]
    · simp [Protocol.run_bind, hj, (hm j).1 hj]
  · obtain ⟨S, hS, hSD, hsol⟩ := hsp j hA
    cases hj : (mp j).run a b
    · have hnj : ¬ MemRight (D j) a b := fun h' => Bool.false_ne_true (hj ▸ (hm j).2 h')
      obtain ⟨_, hi, hR⟩ := hsol a ha b hb (ha S hS)
        (by rwa [MemRight, ← hSD, mem_leftCylinder] at hnj)
      simp [Protocol.run_bind, hj, Option.mem_def.1 hi, hnj, hR]
    · simp [Protocol.run_bind, hj, (hm j).1 hj]
  · rcases hD j with (hA' | ⟨S, hS, hSD⟩) | huniv | hder
    exacts [absurd hA' hA, by simp [MemRight, ← hSD, mem_rightCylinder, hb S hS],
      by simp [MemRight, huniv], absurd hder h]

/-- The dag-like protocol of the proof of [Krajíček, Theorem 5.1][Krajicek1997]: one inner node
per line, the source at the line `D j₀ = ∅`, and the tree protocols `nodeStep` run on the inputs
completed by the witnesses. -/
private noncomputable def semanticProtocol (𝒜 : Set (Set (X ⊕ Y → Bool)))
    (ℬ : Set (Set (X ⊕ Z → Bool))) (D : Fin k → Set (X ⊕ (Y ⊕ Z) → Bool))
    (mp : Fin k → Protocol ((X → Bool) × (Y → Bool)) ((X → Bool) × (Z → Bool)) Bool)
    (sp : Fin k → Protocol ((X → Bool) × (Y → Bool)) ((X → Bool) × (Z → Bool)) (Option X))
    (j₀ : Fin k) : DagProtocol (X → Bool) (X → Bool) X k where
  step j := (nodeStep 𝒜 D mp sp j).comap (fun u => (u, witnessLeft 𝒜 u))
    (fun v => (v, witnessRight ℬ v))
  root := .inl j₀

private theorem semanticProtocol_solves {j₀ : Fin k}
    (hD : IsSemanticDerivation (initSets 𝒜 ℬ) D) (hj₀ : D j₀ = ∅)
    (hmp : ∀ j, (mp j).Solves (Decides (MemRight (D j))) (Models 𝒜) (Models ℬ))
    (hsp : ∀ j, (∃ S ∈ 𝒜, leftCylinder S = D j) →
      ∃ S ∈ 𝒜, leftCylinder S = D j ∧ (sp j).Solves (Search S R) (Models 𝒜) (Models ℬ)) :
    (semanticProtocol 𝒜 ℬ D mp sp j₀).Solves R {u | ∃ q, (u, q) ∈ Models 𝒜}
      {v | ∃ r, (v, r) ∈ Models ℬ} :=
  have hspec {u v} (hu : ∃ q, (u, q) ∈ Models 𝒜) (hv : ∃ r, (v, r) ∈ Models ℬ) :=
    nodeStep_spec (R := R) hD hmp hsp (witnessLeft_mem hu) (witnessRight_mem hv)
  ⟨fun _ hu _ hv => by simp [semanticProtocol, (hspec hu hv j₀).1, MemRight, hj₀],
    fun j _ hu _ hv s hs => match s, (hspec hu hv j).2 s (by simpa [semanticProtocol] using hs) with
      | .inl _, h => by simpa [semanticProtocol, (hspec hu hv _).1] using h
      | .inr _, h => h⟩

private theorem depth_semanticProtocol_le {j₀ : Fin k} (hmp : ∀ j, (mp j).depth ≤ t)
    (hsp : ∀ j, (sp j).depth ≤ t) : (semanticProtocol 𝒜 ℬ D mp sp j₀).depth ≤ 2 * t := by
  refine Finset.sup_le fun j _ => ?_
  have hmj := hmp j
  simp only [semanticProtocol, Protocol.depth_comap, nodeStep]
  split_ifs
  · exact (Protocol.depth_bind_le (d := t) fun
      | false => (Protocol.depth_bind_le (d := 0) fun _ => le_rfl).trans (by simpa using hmp _)
      | true => by simp).trans (by omega)
  · exact (Protocol.depth_bind_le (d := t) fun | false => by simp [hsp j] | true => by simp).trans
      (by omega)
  · simp

end Construction

end SemanticDerivation

open SemanticDerivation

variable {X Y Z : Type*} {𝒜 : Set (Set (X ⊕ Y → Bool))} {ℬ : Set (Set (X ⊕ Z → Bool))}
  {D : Fin k → Set (X ⊕ (Y ⊕ Z) → Bool)} {t : ℕ}

/-- **The protocol of Krajíček's interpolation theorem** [Krajíček, Theorem 5.1][Krajicek1997].
Let `D` be a semantic refutation with `k` lines of the cylinders over `𝒜` and `ℬ`. Suppose that on
models `(u, q)` of `𝒜` and `(v, r)` of `ℬ`, deciding whether `(v, q, r)` lies in a line takes at
most `t` bits, and at every line that is the cylinder over some `S ∈ 𝒜`, finding a coordinate `i`
with `R u v i` when `(u, q) ∈ S` and `(v, q) ∉ S` takes at most `t` bits. Then a dag-like protocol
with `k` inner nodes and communication at most `2 t` solves `R` on the shared parts of the models.
-/
theorem IsSemanticRefutation.exists_dagProtocol {R : (X → Bool) → (X → Bool) → X → Prop}
    (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hmem : ∀ j, Protocol.ecomplexity (Decides (MemRight (D j))) (Models 𝒜) (Models ℬ) ≤ t)
    (hsearch : ∀ j, ∀ S ∈ 𝒜, leftCylinder S = D j →
      Protocol.ecomplexity (Search S R) (Models 𝒜) (Models ℬ) ≤ t) :
    ∃ P : DagProtocol (X → Bool) (X → Bool) X k, P.depth ≤ 2 * t ∧
      P.Solves R {u | ∃ q, (u, q) ∈ Models 𝒜} {v | ∃ r, (v, r) ∈ Models ℬ} := by
  obtain ⟨hder, j₀, hj₀⟩ := hD
  choose mp hmp hmpd using fun j => Protocol.ecomplexity_le_iff.1 (hmem j)
  have hsp_ex (j) : ∃ p : Protocol _ _ (Option X), p.depth ≤ t ∧
      ((∃ S ∈ 𝒜, leftCylinder S = D j) →
        ∃ S ∈ 𝒜, leftCylinder S = D j ∧ p.Solves (Search S R) (Models 𝒜) (Models ℬ)) := by
    by_cases hA : ∃ S ∈ 𝒜, leftCylinder S = D j
    · obtain ⟨S, hS, hSD⟩ := hA
      obtain ⟨p, hp, hd⟩ := Protocol.ecomplexity_le_iff.1 (hsearch j S hS hSD)
      exact ⟨p, hd, fun _ => ⟨S, hS, hSD, hp⟩⟩
    · exact ⟨.output none, by simp, fun h => absurd h hA⟩
  choose sp hspd hsp using hsp_ex
  exact ⟨semanticProtocol 𝒜 ℬ D mp sp j₀, depth_semanticProtocol_le hmpd hspd,
    semanticProtocol_solves hder hj₀ hmp hsp⟩

/-- `(k · 2 ^ d + 1) · 2 ^ (d + 1)` is monotone in `d`. -/
private theorem size_bound_mono {d e : ℕ} (h : d ≤ e) :
    (k * 2 ^ d + 1) * 2 ^ (d + 1) ≤ (k * 2 ^ e + 1) * 2 ^ (e + 1) :=
  Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.pow_le_pow_right Nat.two_pos h)) 1)
    (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ h))

/-- **Interpolation for semantic refutations.** Under the hypotheses of
`IsSemanticRefutation.exists_dagProtocol` for `DiffersAt`, a circuit with at most
`(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates is true on the shared part of every model of `𝒜` and
false on the shared part of every model of `ℬ`. -/
theorem IsSemanticRefutation.exists_circuit {n : ℕ} {𝒜 : Set (Set (Fin n ⊕ Y → Bool))}
    {ℬ : Set (Set (Fin n ⊕ Z → Bool))} {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hmem : ∀ j, Protocol.ecomplexity (Decides (MemRight (D j))) (Models 𝒜) (Models ℬ) ≤ t)
    (hsearch : ∀ j, ∀ S ∈ 𝒜, leftCylinder S = D j →
      Protocol.ecomplexity (Search S DiffersAt) (Models 𝒜) (Models ℬ) ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (u, q) ∈ Models 𝒜 → C.eval Boolean.interpretation u 0 = true) ∧
      ∀ v r, (v, r) ∈ Models ℬ → C.eval Boolean.interpretation v 0 = false :=
  let ⟨_, hd, hP⟩ := hD.exists_dagProtocol hmem hsearch
  let ⟨C, hsize, hU, hV⟩ := hP.exists_circuit
  ⟨C, hsize.trans (size_bound_mono hd), fun u q h => hU u ⟨q, h⟩, fun v r h => hV v ⟨r, h⟩⟩

/-- **Monotone interpolation for semantic refutations.** Under the hypotheses of
`IsSemanticRefutation.exists_dagProtocol` for `ExceedsAt`, a monotone circuit with at most
`(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates is true on the shared part of every model of `𝒜` and
false on the shared part of every model of `ℬ`. -/
theorem IsSemanticRefutation.exists_monotone_circuit {n : ℕ} {𝒜 : Set (Set (Fin n ⊕ Y → Bool))}
    {ℬ : Set (Set (Fin n ⊕ Z → Bool))} {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hmem : ∀ j, Protocol.ecomplexity (Decides (MemRight (D j))) (Models 𝒜) (Models ℬ) ≤ t)
    (hsearch : ∀ j, ∀ S ∈ 𝒜, leftCylinder S = D j →
      Protocol.ecomplexity (Search S ExceedsAt) (Models 𝒜) (Models ℬ) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (u, q) ∈ Models 𝒜 → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (v, r) ∈ Models ℬ → C.eval Monotone.interpretation v 0 = false :=
  let ⟨_, hd, hP⟩ := hD.exists_dagProtocol hmem hsearch
  let ⟨C, hsize, hU, hV⟩ := hP.exists_monotone_circuit
  ⟨C, hsize.trans (size_bound_mono hd), fun u q h => hU u ⟨q, h⟩, fun v r h => hV v ⟨r, h⟩⟩

/-- **Lower bounds on the number of lines from monotone circuit lower bounds.** If every monotone
circuit that is true on the shared parts of the models of `𝒜` and false on those of `ℬ` has more
than `L` gates, then a semantic refutation with `k` lines satisfying the hypotheses of
`IsSemanticRefutation.exists_monotone_circuit` has `L < (k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)`. -/
theorem IsSemanticRefutation.lt_of_forall_lt_size {n L : ℕ} {𝒜 : Set (Set (Fin n ⊕ Y → Bool))}
    {ℬ : Set (Set (Fin n ⊕ Z → Bool))} {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hmem : ∀ j, Protocol.ecomplexity (Decides (MemRight (D j))) (Models 𝒜) (Models ℬ) ≤ t)
    (hsearch : ∀ j, ∀ S ∈ 𝒜, leftCylinder S = D j →
      Protocol.ecomplexity (Search S ExceedsAt) (Models 𝒜) (Models ℬ) ≤ t)
    (hL : ∀ C : Circuit Monotone.signature n 1,
      (∀ u q, (u, q) ∈ Models 𝒜 → C.eval Monotone.interpretation u 0 = true) →
      (∀ v r, (v, r) ∈ Models ℬ → C.eval Monotone.interpretation v 0 = false) → L < C.size) :
    L < (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) :=
  let ⟨C, hsize, hU, hV⟩ := hD.exists_monotone_circuit hmem hsearch
  (hL C hU hV).trans_le hsize

/-! ### Krajíček's communication complexity of a set of assignments -/

namespace SemanticDerivation

/-- The **communication complexity** `CC(D)` of a set of assignments to `X ⊕ (Y ⊕ Z)`
[Krajíček, Definition 4.3][Krajicek1997]: the largest number of bits that Alice, holding
`(u, q)`, and Bob, holding `(v, r)`, need in the worst case to decide whether `(u, q, r) ∈ D`
(task 1), to decide whether `(v, q, r) ∈ D` (task 2), and to find `i` with `u i ≠ v i` (answer
`some i`) when exactly one of them lies in `D`, with `none` allowed when the promise fails
(task 3). -/
noncomputable def commComplexity (D : Set (X ⊕ (Y ⊕ Z) → Bool)) : ℕ∞ :=
  max (max (Protocol.ecomplexity (Decides (MemLeft D)) Set.univ Set.univ)
    (Protocol.ecomplexity (Decides (MemRight D)) Set.univ Set.univ))
    (Protocol.ecomplexity (fun (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool))
        (o : Option X) => ¬ (MemLeft D a b ↔ MemRight D a b) → ∃ i ∈ o, a.1 i ≠ b.1 i)
      Set.univ Set.univ)

/-- The **monotone communication complexity** `MCC_U(D)` of a set of assignments
[Krajíček, Definition 4.3][Krajicek1997]: the larger of `CC(D)` and the number of bits needed,
when `(u, q, r) ∈ D` and `(v, q, r) ∉ D`, to either find `i` with `u i = 1` and `v i = 0` (answer
`some i`) or learn that `(u', q, r) ∉ D` for some `u' ≥ u` (answer `none`) (task 4). -/
noncomputable def monotoneCommComplexity (D : Set (X ⊕ (Y ⊕ Z) → Bool)) : ℕ∞ :=
  max (commComplexity D)
    (Protocol.ecomplexity (fun (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool))
        (o : Option X) => MemLeft D a b → ¬ MemRight D a b →
      o.elim (∃ u', a.1 ≤ u' ∧ ¬ MemLeft D (u', a.2) b) fun i => a.1 i = true ∧ b.1 i = false)
      Set.univ Set.univ)

theorem ecomplexity_memRight_le_commComplexity (D : Set (X ⊕ (Y ⊕ Z) → Bool)) :
    Protocol.ecomplexity (Decides (MemRight D)) Set.univ Set.univ ≤ commComplexity D :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem commComplexity_le_monotoneCommComplexity (D : Set (X ⊕ (Y ⊕ Z) → Bool)) :
    commComplexity D ≤ monotoneCommComplexity D :=
  le_max_left _ _

end SemanticDerivation

/-- **Krajíček's interpolation theorem for semantic derivations**
[Krajíček, Theorem 5.1][Krajicek1997]. If a semantic refutation of the cylinders over `𝒜` and `ℬ`
has `k` lines, each of communication complexity at most `t`, then (sharpening the bound
`(k + 2 n) · 2 ^ O(t)` of Theorem 5.1) a circuit with at most `(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)`
gates is true on the shared part of every model of `𝒜` and false on the shared part of every model
of `ℬ`. -/
theorem IsSemanticRefutation.exists_circuit_of_commComplexity_le {n : ℕ}
    {𝒜 : Set (Set (Fin n ⊕ Y → Bool))} {ℬ : Set (Set (Fin n ⊕ Z → Bool))}
    {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)} (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hcc : ∀ j, commComplexity (D j) ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (u, q) ∈ Models 𝒜 → C.eval Boolean.interpretation u 0 = true) ∧
      ∀ v r, (v, r) ∈ Models ℬ → C.eval Boolean.interpretation v 0 = false :=
  hD.exists_circuit
    (fun j => (Protocol.ecomplexity_mono (Set.subset_univ _) (Set.subset_univ _)).trans
      ((ecomplexity_memRight_le_commComplexity _).trans (hcc j)))
    fun j S _ hSD => by
      obtain ⟨p, hp, hd⟩ := Protocol.ecomplexity_le_iff.1 ((le_max_right _ _).trans (hcc j) :)
      refine (Protocol.ecomplexity_le_depth (p := p) ?_).trans (by exact_mod_cast hd)
      intro a _ b _ h₁ h₂
      refine hp a trivial b trivial fun h => ?_
      rw [MemLeft, MemRight, ← hSD, mem_leftCylinder, mem_leftCylinder] at h
      exact h₂ (h.1 h₁)

/-- **Krajíček's monotone interpolation theorem for semantic derivations**
[Krajíček, Theorem 5.1][Krajicek1997]. Suppose that the models of `𝒜` are upward closed in the
shared variables: if `(u, q)` is a model and `u ≤ u'`, then so is `(u', q)`. If a semantic
refutation of the cylinders over `𝒜` and `ℬ` has `k` lines, each of monotone communication
complexity `MCC_U` at most `t`, then (sharpening the bound `(k + n) · 2 ^ O(t)` of Theorem 5.1) a
monotone circuit with at most `(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates is true on the shared
part of every model of `𝒜` and false on the shared part of every model of `ℬ`. -/
theorem IsSemanticRefutation.exists_monotone_circuit_of_monotoneCommComplexity_le {n : ℕ}
    {𝒜 : Set (Set (Fin n ⊕ Y → Bool))} {ℬ : Set (Set (Fin n ⊕ Z → Bool))}
    {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)} (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hmono : ∀ u u' q, (u, q) ∈ Models 𝒜 → u ≤ u' → (u', q) ∈ Models 𝒜)
    (hmcc : ∀ j, monotoneCommComplexity (D j) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (u, q) ∈ Models 𝒜 → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (v, r) ∈ Models ℬ → C.eval Monotone.interpretation v 0 = false :=
  hD.exists_monotone_circuit
    (fun j => (Protocol.ecomplexity_mono (Set.subset_univ _) (Set.subset_univ _)).trans
      ((ecomplexity_memRight_le_commComplexity _).trans
        ((commComplexity_le_monotoneCommComplexity _).trans (hmcc j))))
    fun j S hS hSD => by
      obtain ⟨p, hp, hd⟩ := Protocol.ecomplexity_le_iff.1 (((le_max_right _ _).trans (hmcc j) :) :)
      refine (Protocol.ecomplexity_le_depth (p := p) ?_).trans (by exact_mod_cast hd)
      intro a ha b _ h₁ h₂
      have hrun := hp a trivial b trivial (by rwa [MemLeft, ← hSD, mem_leftCylinder])
        (by rwa [MemRight, ← hSD, mem_leftCylinder])
      cases ho : p.run a b <;> rw [ho] at hrun
      · obtain ⟨u', hu', hn⟩ := hrun
        exact absurd (hmono a.1 u' a.2 ha hu' S hS)
          (by rwa [MemLeft, ← hSD, mem_leftCylinder] at hn)
      · exact ⟨_, rfl, hrun⟩

end Cslib.Logic.PL
