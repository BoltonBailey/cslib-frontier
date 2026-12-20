/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.SemanticDerivation
import CslibFrontier.Computability.Communication.BinarySearch
import CslibFrontier.Logics.Propositional.LineProof.SemanticDerivation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Interval

/-!
# Feasible interpolation for cutting planes

Let `Γ_A(x, y)` and `Γ_B(x, z)` be systems of integer linear inequalities over `n` shared variables
`x` and private variables `y` and `z`. Krajíček's interpolation theorem for cutting
planes [Krajíček, Theorem 6.4][Krajicek1997] says that a cutting planes refutation of
`Γ_A ∪ Γ_B` with `k` lines, all of whose coefficients are at most `M` in absolute value, gives a
circuit with `k · (M N) ^ O(1) · (M n) ^ O(log n)` gates, where `N` counts all variables, that is
true on every `u` with `Γ_A(u, q)` for some `q` and false on every `v` with `Γ_B(v, r)` for some
`r`. If the shared variables occur in `Γ_A` with nonnegative coefficients only, or in `Γ_B` with
nonpositive coefficients only, the circuit can be taken monotone.

The proof goes through Krajíček's interpolation theorem for semantic derivations
(`Cslib.Logic.PL.IsSemanticRefutation.exists_circuit`). The solution sets of the lines of a
cutting planes refutation, read from its first line, form a semantic refutation of the cylinders
over the solution sets of `Γ_A` and `Γ_B`
(`Cslib.Logic.PL.CuttingPlanes.IsProof.isSemanticRefutation`): each rule has at most two premises
and is sound, and the axioms hold everywhere. The communication complexity of a line is small:

* Alice, holding `(u, q)`, and Bob, holding `(v, r)`, decide whether `(v, q, r)` satisfies a line
  when Alice sends the contribution of `q` to its left-hand side, an integer in `[-M |y|, M |y|]`,
  in `⌈log₂ (2 M |y| + 1)⌉` bits (`Cslib.Logic.PL.CuttingPlanes.ecomplexity_memRight_holds_le`);
* if `(u, q)` satisfies an inequality `E` of `Γ_A` and `(v, q)` does not, the contributions
  `Eᵢ uᵢ` of the shared variables add up to more than the `Eᵢ vᵢ`, and binary search
  (`Cslib.Communication.Protocol.exists_search_lt`) finds `i` with `Eᵢ vᵢ < Eᵢ uᵢ`, hence `uᵢ ≠ vᵢ`,
  in `⌈log₂ n⌉ (⌈log₂ (2 M₀ n + 1)⌉ + 1)` bits when the shared coefficients of `E` are at most `M₀`
  (`Cslib.Logic.PL.CuttingPlanes.ecomplexity_search_holds_le`). If `Eᵢ ≥ 0`, moreover `uᵢ = 1` and
  `vᵢ = 0`.

So for `t` at least both costs, a circuit with at most `(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates
interpolates (`Cslib.Logic.PL.CuttingPlanes.IsProof.exists_circuit`). Since `2 ^ t` is polynomial
in `M |y|` and `(M₀ n) ^ O(log n)`, this is the bound of Theorem 6.4.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.IsProof.isSemanticRefutation`: cutting planes refutations are
  semantic refutations.
* `Cslib.Logic.PL.CuttingPlanes.ecomplexity_memRight_holds_le`,
  `Cslib.Logic.PL.CuttingPlanes.ecomplexity_search_holds_le`: the communication complexity of an
  inequality.
* `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_circuit`,
  `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monotone_circuit`: interpolation, with separate
  bounds on the shared coefficients of `Γ_A` and on the coefficients of `y` in the refutation.
* `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_circuit_of_abs_coeff_le`,
  `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monotone_circuit_of_abs_coeff_le`,
  `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monotone_circuit_of_nonpos_of_abs_coeff_le`:
  **Krajíček's interpolation theorem for cutting planes** [Krajíček, Theorem 6.4][Krajicek1997],
  for refutations all of whose coefficients are at most `M` in absolute value: the circuit, the
  monotone circuit when the shared variables have nonnegative coefficients in `Γ_A`, and the
  monotone circuit when they have nonpositive coefficients in `Γ_B`.
* `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monotone_circuit_of_nonpos`: the second monotone
  case, with separate bounds on the shared coefficients of `Γ_B` and on the coefficients of `z` in
  the refutation.

## Implementation notes

* The systems are sets of inequalities over `Fin n ⊕ Y` and `Fin n ⊕ Z`, renamed into
  `Fin n ⊕ (Y ⊕ Z)` along `Sum.map id Sum.inl` and `Sum.map id Sum.inr` (`Ineq.relabel`), the
  layout of `Cslib.Logic.PL.CNF.appendShared`. The private variables range over finite types.
* The protocol of `IsSemanticRefutation.exists_dagProtocol` decides membership of `(v, q, r)` at
  every line and searches only at inequalities of `Γ_A`, so only the coefficients of `y` in the
  refutation (bounded by `M`) and the shared coefficients of `Γ_A` (bounded by `M₀`) matter. For
  translations of clauses `M₀ = 1`. Theorem 6.4 bounds every coefficient of the refutation by `M`;
  the `_of_abs_coeff_le` forms take this hypothesis and discard the inequalities of `Γ_A` that the
  refutation does not use (`CuttingPlanes.IsProof.restrict`).
* In the monotone case the search runs only at inequalities of `Γ_A`, whose shared coefficients
  are nonnegative, so Krajíček's second case (a coordinate of `u` that can be raised) does not
  arise.
* The second monotone case, in which the shared variables occur in `Γ_B` with nonpositive
  coefficients only, is the first with the players exchanged ("the other case is analogous" in the
  source). The refutation is renamed along `Sum.map id Sum.swap`, which exchanges `Γ_A` and `Γ_B`,
  the protocol of `IsSemanticRefutation.exists_dagProtocol` is run for the relation
  `uᵢ = 1 ∧ vᵢ = 0` with Bob's inputs first, and the players of the resulting dag-like protocol are
  exchanged (`Cslib.Communication.DagProtocol.swap`). The search then runs at the inequalities of
  `Γ_B`, where a drop in the contribution of a shared variable with a nonpositive coefficient is a
  coordinate that is one for Alice and zero for Bob. The bound counts the private variables `z` of
  `Γ_B`, as the source's `N` counts all variables. The monotone interpolation theorem for semantic
  derivations itself is stated only with respect to `U`.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*, Theorem 6.4][Krajicek1997]
-/

public section

open Finset Cslib.Communication Cslib.Circuits Cslib.Logic.PL.SemanticDerivation

namespace Cslib.Logic.PL

namespace CuttingPlanes

/-! ### Cutting planes refutations as semantic refutations -/

section Semantic

variable {X Y Z : Type*}

/-- The solution set of an inequality over the shared variables and those of `Γ_A`, renamed into
all variables, is the cylinder over its solution set. -/
theorem setOf_holds_relabel_inl (E : Ineq (X ⊕ Y)) :
    {σ : X ⊕ (Y ⊕ Z) → Bool | (E.relabel (Sum.map id Sum.inl)).Holds σ} =
      leftCylinder {σ | E.Holds σ} :=
  Set.ext fun _ => by simp [leftCylinder]

/-- The solution set of an inequality over the shared variables and those of `Γ_B`, renamed into
all variables, is the cylinder over its solution set. -/
theorem setOf_holds_relabel_inr (E : Ineq (X ⊕ Z)) :
    {σ : X ⊕ (Y ⊕ Z) → Bool | (E.relabel (Sum.map id Sum.inr)).Holds σ} =
      rightCylinder {σ | E.Holds σ} :=
  Set.ext fun _ => by simp [rightCylinder]

/-- **Cutting planes refutations are semantic refutations** [Krajíček, Section 6][Krajicek1997].
The solution sets of the lines of a cutting planes refutation of `Γ_A(x, y) ∪ Γ_B(x, z)`, read
from the first line, form a semantic refutation of the cylinders over the solution sets of the
inequalities of `Γ_A` and of `Γ_B`, with as many lines. -/
theorem IsProof.isSemanticRefutation {ΓA : Set (Ineq (X ⊕ Y))} {ΓB : Set (Ineq (X ⊕ Z))}
    {ls : List (Ineq (X ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) (hc : Ineq.contra ∈ ls) :
    IsSemanticRefutation (initSets ((fun E => {σ | E.Holds σ}) '' ΓA)
      ((fun E => {σ | E.Holds σ}) '' ΓB)) fun j : Fin ls.reverse.length =>
        {σ | ls.reverse[j].Holds σ} :=
  (isProof_iff_lineProof.1 h).toSemanticRefutation (models := fun I => {σ | I.Holds σ})
    (fun _ hI => hI.imp
      (fun ⟨E, hE, hE'⟩ => ⟨_, ⟨E, hE, rfl⟩, hE' ▸ (setOf_holds_relabel_inl E).symm⟩)
      (fun ⟨E, hE, hE'⟩ => ⟨_, ⟨E, hE, rfl⟩, hE' ▸ (setOf_holds_relabel_inr E).symm⟩))
    (fun _ hr => rules_premises_length_le hr) (fun _ hr _ hp => rules_sound hr hp)
    hc Ineq.not_holds_contra

/-- The models of the solution sets of a system of inequalities are its 0/1 solutions. -/
theorem mem_models_iff {Γ : Set (Ineq (X ⊕ Y))} {u : X → Bool} {q : Y → Bool} :
    (u, q) ∈ Models ((fun E => {σ | E.Holds σ}) '' Γ) ↔ ∀ E ∈ Γ, E.Holds (Sum.elim u q) := by
  simp [Models]

end Semantic

/-! ### The communication complexity of an inequality -/

section Communication

variable {n : ℕ} {Y Z : Type*}

/-- A weighted sum of 0/1 values with weights at most `M` in absolute value is at most `M` times
the number of terms in absolute value. -/
private theorem abs_sum_mul_toInt_le {ι : Type*} [Fintype ι] {a : ι → ℤ} {M : ℕ}
    (ha : ∀ i, |a i| ≤ M) (σ : ι → Bool) : |∑ i, a i * (σ i).toInt| ≤ M * Fintype.card ι := by
  have h : ∀ i ∈ (univ : Finset ι), |a i * (σ i).toInt| ≤ M := fun i _ => by
    cases σ i <;> simp [ha i]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa [mul_comm] using sum_le_sum h)

private theorem abs_list_sum_le {ι : Type*} (h : ι → ℤ) {M : ℕ} (hh : ∀ i, |h i| ≤ M)
    (l : List ι) : |(l.map h).sum| ≤ M * l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have := abs_add_le (h i) (l.map h).sum
    have := hh i
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      mul_add_one]
    omega

/-- `(v, q, r)` satisfies an inequality over all variables. -/
private theorem holds_sum_elim_sum_elim_iff [Fintype Y] [Fintype Z] (I : Ineq (Fin n ⊕ (Y ⊕ Z)))
    (v : Fin n → Bool) (q : Y → Bool) (r : Z → Bool) :
    I.Holds (Sum.elim v (Sum.elim q r)) ↔
      I.bound ≤ (∑ i, I.coeff (.inl i) * (v i).toInt + ∑ z, I.coeff (.inr (.inr z)) *
        (r z).toInt) + ∑ y, I.coeff (.inr (.inl y)) * (q y).toInt := by
  rw [Ineq.Holds, Ineq.lhs_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [add_comm (∑ y : Y, _), ← add_assoc]

/-- `(u, q)` satisfies an inequality over the shared variables and those of `Γ_A`. -/
private theorem holds_sum_elim_iff [Fintype Y] (E : Ineq (Fin n ⊕ Y)) (u : Fin n → Bool)
    (q : Y → Bool) :
    E.Holds (Sum.elim u q) ↔ E.bound ≤ ∑ i, E.coeff (.inl i) * (u i).toInt +
      ∑ y, E.coeff (.inr y) * (q y).toInt := by
  rw [Ineq.Holds, Ineq.lhs_eq_sum, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- Alice sending an integer in `[-K, K]` and Bob answering uses at most `⌈log₂ (2 K + 1)⌉ + 1`
bits. -/
private theorem ecomplexityFun_le_of_abs_le {α β : Type*} (K : ℕ) (f : α → ℤ)
    (hf : ∀ a, |f a| ≤ K) (g : ℤ → β → Bool) :
    Protocol.ecomplexityFun (fun a b => g (f a) b) ≤ Nat.clog 2 (2 * K + 1) + 1 := by
  have h := Protocol.ecomplexityFun_le_clog_card_finset_succ (Finset.Icc (-(K : ℤ)) K)
    f (fun a => Finset.mem_Icc.2 (abs_le.1 (hf a))) g
  rwa [Int.card_Icc, show (K : ℤ) + 1 - -(K : ℤ) = (2 * K + 1 : ℕ) by omega,
    Int.toNat_natCast] at h

/-- **Deciding a line** [Krajíček, proof of Theorem 6.4][Krajicek1997]. If the coefficients of the
variables `y` of Alice in an inequality are at most `M` in absolute value, Alice holding `(u, q)`
and Bob holding `(v, r)` decide whether `(v, q, r)` satisfies it with
`⌈log₂ (2 M |y| + 1)⌉ + 1` bits: Alice sends the contribution of `q` to the left-hand side, and Bob
answers. -/
theorem ecomplexity_memRight_holds_le [Fintype Y] [Finite Z] (I : Ineq (Fin n ⊕ (Y ⊕ Z)))
    {M : ℕ} (hM : ∀ y, |I.coeff (.inr (.inl y))| ≤ M) (A : Set ((Fin n → Bool) × (Y → Bool)))
    (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | I.Holds σ})) A B ≤
      Nat.clog 2 (2 * M * Fintype.card Y + 1) + 1 := by
  classical
  have := Fintype.ofFinite Z
  have h := ecomplexityFun_le_of_abs_le (M * Fintype.card Y)
    (fun a : (Fin n → Bool) × (Y → Bool) => ∑ y, I.coeff (.inr (.inl y)) * (a.2 y).toInt)
    (fun a => by simpa [Nat.cast_mul] using abs_sum_mul_toInt_le hM a.2)
    (fun w (b : (Fin n → Bool) × (Z → Bool)) => decide (I.bound ≤
      (∑ i, I.coeff (.inl i) * (b.1 i).toInt + ∑ z, I.coeff (.inr (.inr z)) * (b.2 z).toInt) + w))
  rw [← Nat.mul_assoc] at h
  refine Protocol.ecomplexity_decides_le.trans (le_of_eq_of_le ?_ h)
  congr 1 with a b : 2
  simp only [MemRight, Set.mem_ofPred_eq, holds_sum_elim_sum_elim_iff]

/-- **The search at an inequality of `Γ_A`** [Krajíček, proof of Theorem 6.4][Krajicek1997]. Let
`E` be an inequality over the shared variables and the variables of Alice whose shared
coefficients are at most `M₀` in absolute value, and let `R u v i` hold whenever
`Eᵢ vᵢ < Eᵢ uᵢ`. If `(u, q)` satisfies `E` and `(v, q)` does not, Alice holding `(u, q)` and Bob
holding `(v, r)` find `i` with `R u v i` with `⌈log₂ n⌉ (⌈log₂ (2 M₀ n + 1)⌉ + 1)` bits, by binary
search on the contributions of the shared variables. -/
theorem ecomplexity_search_holds_le [Finite Y] (E : Ineq (Fin n ⊕ Y)) {M₀ : ℕ}
    (hM₀ : ∀ i, |E.coeff (.inl i)| ≤ M₀) {R : (Fin n → Bool) → (Fin n → Bool) → Fin n → Prop}
    (hR : ∀ u v i, E.coeff (.inl i) * (v i).toInt < E.coeff (.inl i) * (u i).toInt → R u v i)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Search {σ | E.Holds σ} R) A B ≤
      Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) := by
  classical
  have := Fintype.ofFinite Y
  set f : (Fin n → Bool) × (Y → Bool) → Fin n → ℤ := fun a i => E.coeff (.inl i) * (a.1 i).toInt
  set g : (Fin n → Bool) × (Z → Bool) → Fin n → ℤ := fun b i => E.coeff (.inl i) * (b.1 i).toInt
  have hcmp (l : List (Fin n)) (hl : l.length ≤ n) : ∃ p : Protocol _ _ Bool,
      p.depth ≤ Nat.clog 2 (2 * M₀ * n + 1) + 1 ∧
        ∀ a b, p.run a b = true ↔ (l.map (g b)).sum < (l.map (f a)).sum := by
    have h := ecomplexityFun_le_of_abs_le (M₀ * n) (fun a => (l.map (f a)).sum) (fun a =>
      (abs_list_sum_le (M := M₀) _ (fun i => by
        dsimp only [f]
        cases a.1 i <;> simp [hM₀ i]) l).trans <| by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (Nat.cast_nonneg _))
      fun w b => decide ((l.map (g b)).sum < w)
    rw [← Nat.mul_assoc] at h
    obtain ⟨p, hp, hd⟩ := Protocol.ecomplexityFun_le_iff.1 (by exact_mod_cast h)
    exact ⟨p, hd, fun a b => by simp [hp]⟩
  obtain ⟨p, hd, hp⟩ := Protocol.exists_search_lt f g n _ hcmp (List.finRange n) (by simp)
  rw [List.length_finRange] at hd
  refine (Protocol.ecomplexity_le_depth (p := p) ?_).trans (by exact_mod_cast hd)
  intro a _ b _ h₁ h₂
  simp only [Set.mem_ofPred_eq, holds_sum_elim_iff] at h₁ h₂
  obtain ⟨i, hi, hgi⟩ := hp a b (by simp only [f, g, ← Fin.sum_univ_def]; omega)
  exact ⟨i, hi, hR _ _ _ hgi⟩

/-- A drop in the contribution of a shared variable is a coordinate where the inputs differ. -/
private theorem differsAt_of_mul_toInt_lt {a : ℤ} {u v : Fin n → Bool} {i : Fin n}
    (h : a * (v i).toInt < a * (u i).toInt) : DiffersAt u v i :=
  fun he => lt_irrefl _ (he ▸ h)

/-- With a nonnegative coefficient, a drop in the contribution of a shared variable is a
coordinate where it is one for Alice and zero for Bob. -/
private theorem exceedsAt_of_mul_toInt_lt {a : ℤ} (ha : 0 ≤ a) {u v : Fin n → Bool} {i : Fin n}
    (h : a * (v i).toInt < a * (u i).toInt) : ExceedsAt u v i := by
  cases hu : u i <;> cases hv : v i <;> simp_all [ExceedsAt]
  omega

end Communication

/-! ### Interpolation -/

variable {n : ℕ} {Y Z : Type*}

/-- **Interpolation for cutting planes**, with separate coefficient bounds
[Krajíček, Theorem 6.4][Krajicek1997]. Let `ls` be a cutting planes refutation of
`Γ_A(x, y) ∪ Γ_B(x, z)` over `n` shared variables. Suppose that the shared coefficients of `Γ_A`
are at most `M₀`, and the coefficients of the variables `y` in `ls` at most `M`, in absolute value,
and that `t` is at least `⌈log₂ (2 M |y| + 1)⌉ + 1` and `⌈log₂ n⌉ (⌈log₂ (2 M₀ n + 1)⌉ + 1)`.
Then a circuit with at most `(|ls| · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates is true on every `u`
with `Γ_A(u, q)` for some `q` and false on every `v` with `Γ_B(v, r)` for some `r`. -/
theorem IsProof.exists_circuit [Fintype Y] [Finite Z] {ΓA : Set (Ineq (Fin n ⊕ Y))}
    {ΓB : Set (Ineq (Fin n ⊕ Z))} {ls : List (Ineq (Fin n ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) (hc : Ineq.contra ∈ ls) {M₀ M t : ℕ}
    (hM₀ : ∀ E ∈ ΓA, ∀ i, |E.coeff (.inl i)| ≤ M₀)
    (hM : ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * Fintype.card Y + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Boolean.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Boolean.interpretation v 0 = false := by
  obtain ⟨C, hsize, hU, hV⟩ := (h.isSemanticRefutation hc).exists_circuit (t := t)
    (fun j => (ecomplexity_memRight_holds_le _ (hM _ (List.mem_reverse.1 (List.getElem_mem _)))
      _ _).trans (by exact_mod_cast ht₂))
    (fun j S hS _ => by
      obtain ⟨E, hE, rfl⟩ := hS
      exact (ecomplexity_search_holds_le E (hM₀ E hE) (fun _ _ _ => differsAt_of_mul_toInt_lt)
        _ _).trans (by exact_mod_cast ht₃))
  rw [List.length_reverse] at hsize
  exact ⟨C, hsize, fun u q hq => hU u q (mem_models_iff.2 hq),
    fun v r hr => hV v r (mem_models_iff.2 hr)⟩

/-- **Monotone interpolation for cutting planes**, with separate coefficient bounds
[Krajíček, Theorem 6.4][Krajicek1997]. If moreover the shared variables occur in `Γ_A` with
nonnegative coefficients only, the circuit of `CuttingPlanes.IsProof.exists_circuit` can be taken
monotone. -/
theorem IsProof.exists_monotone_circuit [Fintype Y] [Finite Z] {ΓA : Set (Ineq (Fin n ⊕ Y))}
    {ΓB : Set (Ineq (Fin n ⊕ Z))} {ls : List (Ineq (Fin n ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) (hc : Ineq.contra ∈ ls) {M₀ M t : ℕ}
    (hpos : ∀ E ∈ ΓA, ∀ i, 0 ≤ E.coeff (.inl i))
    (hM₀ : ∀ E ∈ ΓA, ∀ i, |E.coeff (.inl i)| ≤ M₀)
    (hM : ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * Fintype.card Y + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Monotone.interpretation v 0 = false := by
  obtain ⟨C, hsize, hU, hV⟩ := (h.isSemanticRefutation hc).exists_monotone_circuit (t := t)
    (fun j => (ecomplexity_memRight_holds_le _ (hM _ (List.mem_reverse.1 (List.getElem_mem _)))
      _ _).trans (by exact_mod_cast ht₂))
    (fun j S hS _ => by
      obtain ⟨E, hE, rfl⟩ := hS
      exact (ecomplexity_search_holds_le E (hM₀ E hE)
        (fun _ _ i => exceedsAt_of_mul_toInt_lt (hpos E hE i)) _ _).trans
          (by exact_mod_cast ht₃))
  rw [List.length_reverse] at hsize
  exact ⟨C, hsize, fun u q hq => hU u q (mem_models_iff.2 hq),
    fun v r hr => hV v r (mem_models_iff.2 hr)⟩

/-- A refutation of `Γ_A ∪ Γ_B` is a refutation of `Γ'_A ∪ Γ_B`, where `Γ'_A` consists of the
inequalities of `Γ_A` used in it. -/
private theorem isProof_restrict_left {X : Type*} {ΓA : Set (Ineq (X ⊕ Y))}
    {ΓB : Set (Ineq (X ⊕ Z))} {ls : List (Ineq (X ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) :
    IsProof (Ineq.relabel (Sum.map id Sum.inl) ''
      {E | E ∈ ΓA ∧ E.relabel (Sum.map id Sum.inl) ∈ ls} ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls :=
  h.restrict.mono fun _ ⟨hI, hls⟩ => hI.imp (fun ⟨E, hE, hE'⟩ => ⟨E, ⟨hE, hE' ▸ hls⟩, hE'⟩) id

/-- The coefficients of an inequality of `Γ_A` or `Γ_B` used in `ls` are coefficients of `ls`. -/
private theorem abs_coeff_le_of_relabel_mem {V W : Type*} {f : V → W} (hf : f.Injective)
    {ls : List (Ineq W)} {M : ℕ} (hM : ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M) {E : Ineq V}
    (hE : E.relabel f ∈ ls) (v : V) : |E.coeff v| ≤ M :=
  Ineq.coeff_relabel_apply hf E v ▸ hM _ hE (f v)

private theorem injective_map_inl {X : Type*} :
    (Sum.map (id : X → X) (Sum.inl : Y → Y ⊕ Z)).Injective :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

private theorem injective_map_inr {X : Type*} :
    (Sum.map (id : X → X) (Sum.inr : Z → Y ⊕ Z)).Injective :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩

/-- **Krajíček's interpolation theorem for cutting planes** [Krajíček, Theorem 6.4][Krajicek1997].
If a cutting planes refutation `ls` of `Γ_A(x, y) ∪ Γ_B(x, z)` over `n` shared variables has all
coefficients at most `M` in absolute value, and `t` is at least `⌈log₂ (2 M |y| + 1)⌉ + 1` and
`⌈log₂ n⌉ (⌈log₂ (2 M n + 1)⌉ + 1)`, then a circuit with at most
`(|ls| · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates is true on every `u` with `Γ_A(u, q)` for some `q`
and false on every `v` with `Γ_B(v, r)` for some `r`. -/
theorem IsProof.exists_circuit_of_abs_coeff_le [Fintype Y] [Finite Z]
    {ΓA : Set (Ineq (Fin n ⊕ Y))} {ΓB : Set (Ineq (Fin n ⊕ Z))}
    {ls : List (Ineq (Fin n ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) (hc : Ineq.contra ∈ ls) {M t : ℕ}
    (hM : ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * Fintype.card Y + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Boolean.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Boolean.interpretation v 0 = false := by
  obtain ⟨C, hsize, hU, hV⟩ := (isProof_restrict_left h).exists_circuit hc
    (fun E hE i => abs_coeff_le_of_relabel_mem injective_map_inl hM hE.2 (.inl i))
    (fun I hI y => hM I hI _) ht₂ ht₃
  exact ⟨C, hsize, fun u q hq => hU u q fun E hE => hq E hE.1, hV⟩

/-- **Krajíček's monotone interpolation theorem for cutting planes**
[Krajíček, Theorem 6.4][Krajicek1997]. If moreover the shared variables occur in `Γ_A` with
nonnegative coefficients only, the circuit of
`CuttingPlanes.IsProof.exists_circuit_of_abs_coeff_le` can be taken monotone. -/
theorem IsProof.exists_monotone_circuit_of_abs_coeff_le [Fintype Y] [Finite Z]
    {ΓA : Set (Ineq (Fin n ⊕ Y))} {ΓB : Set (Ineq (Fin n ⊕ Z))}
    {ls : List (Ineq (Fin n ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) (hc : Ineq.contra ∈ ls) {M t : ℕ}
    (hpos : ∀ E ∈ ΓA, ∀ i, 0 ≤ E.coeff (.inl i))
    (hM : ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * Fintype.card Y + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Monotone.interpretation v 0 = false := by
  obtain ⟨C, hsize, hU, hV⟩ := (isProof_restrict_left h).exists_monotone_circuit hc
    (fun E hE i => hpos E hE.1 i)
    (fun E hE i => abs_coeff_le_of_relabel_mem injective_map_inl hM hE.2 (.inl i))
    (fun I hI y => hM I hI _) ht₂ ht₃
  exact ⟨C, hsize, fun u q hq => hU u q fun E hE => hq E hE.1, hV⟩


/-! ### Monotone interpolation when `Γ_B` has nonpositive shared coefficients -/

section Nonpositive

/-- With a nonpositive coefficient, a drop in the contribution of a shared variable is a
coordinate where it is one for the lower input and zero for the other. -/
private theorem exceedsAt_of_mul_toInt_lt_of_nonpos {a : ℤ} (ha : a ≤ 0) {u v : Fin n → Bool}
    {i : Fin n} (h : a * (v i).toInt < a * (u i).toInt) : ExceedsAt v u i := by
  cases hu : u i <;> cases hv : v i <;> simp_all [ExceedsAt]
  omega

private theorem relabel_relabel {U V W : Type*} (f : V → W) (g : U → V) (I : Ineq U) :
    (I.relabel g).relabel f = I.relabel (f ∘ g) :=
  Ineq.ext Finsupp.mapDomain_comp.symm rfl

private theorem injective_map_swap {X : Type*} :
    (Sum.map (id : X → X) (Sum.swap : Y ⊕ Z → Z ⊕ Y)).Injective :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.swap_leftInverse.injective⟩

/-- Exchanging the private variables of `Γ_A` and `Γ_B` in a refutation gives a refutation with
the roles of the two systems exchanged. -/
private theorem isProof_swap {X : Type*} {ΓA : Set (Ineq (X ⊕ Y))} {ΓB : Set (Ineq (X ⊕ Z))}
    {ls : List (Ineq (X ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) :
    IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓB ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓA) (ls.map (Ineq.relabel (Sum.map id Sum.swap))) := by
  refine (h.relabel (Sum.map id Sum.swap)).mono ?_
  rintro _ ⟨_, ⟨E, hE, rfl⟩ | ⟨E, hE, rfl⟩, rfl⟩
  · exact Or.inr ⟨E, hE, ((relabel_relabel _ _ E).trans
      (congrArg (Ineq.relabel · E) (funext fun x => by cases x <;> rfl))).symm⟩
  · exact Or.inl ⟨E, hE, ((relabel_relabel _ _ E).trans
      (congrArg (Ineq.relabel · E) (funext fun x => by cases x <;> rfl))).symm⟩

/-- **Monotone interpolation for cutting planes when the shared variables have nonpositive
coefficients in `Γ_B`**, with separate coefficient bounds [Krajíček, Theorem 6.4][Krajicek1997].
Let `ls` be a cutting planes refutation of `Γ_A(x, y) ∪ Γ_B(x, z)` over `n` shared variables. If
the shared coefficients of `Γ_B` are nonpositive and at most `M₀` in absolute value, the
coefficients of the variables `z` in `ls` are at most `M` in absolute value, and `t` is at least
`⌈log₂ (2 M |z| + 1)⌉ + 1` and `⌈log₂ n⌉ (⌈log₂ (2 M₀ n + 1)⌉ + 1)`, then a monotone circuit with at
most `(|ls| · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates is true on every `u` with `Γ_A(u, q)` for some
`q` and false on every `v` with `Γ_B(v, r)` for some `r`. -/
theorem IsProof.exists_monotone_circuit_of_nonpos [Finite Y] [Fintype Z]
    {ΓA : Set (Ineq (Fin n ⊕ Y))} {ΓB : Set (Ineq (Fin n ⊕ Z))}
    {ls : List (Ineq (Fin n ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) (hc : Ineq.contra ∈ ls) {M₀ M t : ℕ}
    (hneg : ∀ E ∈ ΓB, ∀ i, E.coeff (.inl i) ≤ 0)
    (hM₀ : ∀ E ∈ ΓB, ∀ i, |E.coeff (.inl i)| ≤ M₀)
    (hM : ∀ I ∈ ls, ∀ z, |I.coeff (.inr (.inr z))| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * Fintype.card Z + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Monotone.interpretation v 0 = false := by
  have hM' : ∀ I ∈ ls.map (Ineq.relabel (Sum.map id Sum.swap)), ∀ z,
      |I.coeff (.inr (.inl z))| ≤ M := by
    intro I hI z
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hI
    have h1 : (J.relabel (Sum.map id Sum.swap)).coeff (.inr (.inl z)) =
        J.coeff (.inr (.inr z)) := Ineq.coeff_relabel_apply injective_map_swap J (.inr (.inr z))
    exact h1 ▸ hM J hJ z
  obtain ⟨P, hd, hP⟩ := ((isProof_swap h).isSemanticRefutation
      (List.mem_map.2 ⟨_, hc, Ineq.relabel_contra _⟩)).exists_dagProtocol (t := t)
    (R := fun v u i => ExceedsAt u v i)
    (fun j => (ecomplexity_memRight_holds_le _ (hM' _ (List.mem_reverse.1 (List.getElem_mem _)))
      _ _).trans (by exact_mod_cast ht₂))
    (fun _ _ ⟨E, hE, hS⟩ _ => hS ▸ (ecomplexity_search_holds_le E (hM₀ E hE)
      (fun _ _ i => exceedsAt_of_mul_toInt_lt_of_nonpos (hneg E hE i)) _ _).trans
        (by exact_mod_cast ht₃))
  obtain ⟨C, hsize, hU, hV⟩ := (hP.swap : P.swap.Solves ExceedsAt _ _).exists_monotone_circuit
  rw [DagProtocol.depth_swap] at hsize
  generalize P.depth = d at hsize hd
  rw [List.length_reverse, List.length_map] at hsize
  exact ⟨C, hsize.trans (by gcongr <;> omega),
    fun u q hq => hU u ⟨q, mem_models_iff.2 hq⟩,
    fun v r hr => hV v ⟨r, mem_models_iff.2 hr⟩⟩

/-- A refutation of `Γ_A ∪ Γ_B` is a refutation of `Γ_A ∪ Γ'_B`, where `Γ'_B` consists of the
inequalities of `Γ_B` used in it. -/
private theorem isProof_restrict_right {X : Type*} {ΓA : Set (Ineq (X ⊕ Y))}
    {ΓB : Set (Ineq (X ⊕ Z))} {ls : List (Ineq (X ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) :
    IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) ''
        {E | E ∈ ΓB ∧ E.relabel (Sum.map id Sum.inr) ∈ ls}) ls :=
  h.restrict.mono fun _ ⟨hI, hls⟩ => hI.imp id (fun ⟨E, hE, hE'⟩ => ⟨E, ⟨hE, hE' ▸ hls⟩, hE'⟩)

/-- **Krajíček's monotone interpolation theorem for cutting planes, second case**
[Krajíček, Theorem 6.4][Krajicek1997]. If a cutting planes refutation `ls` of
`Γ_A(x, y) ∪ Γ_B(x, z)` over `n` shared variables has all coefficients at most `M` in absolute
value, the shared variables occur in `Γ_B` with nonpositive coefficients only, and `t` is at least
`⌈log₂ (2 M |z| + 1)⌉ + 1` and `⌈log₂ n⌉ (⌈log₂ (2 M n + 1)⌉ + 1)`, then a monotone circuit with at
most `(|ls| · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates is true on every `u` with `Γ_A(u, q)` for some
`q` and false on every `v` with `Γ_B(v, r)` for some `r`. -/
theorem IsProof.exists_monotone_circuit_of_nonpos_of_abs_coeff_le [Finite Y] [Fintype Z]
    {ΓA : Set (Ineq (Fin n ⊕ Y))} {ΓB : Set (Ineq (Fin n ⊕ Z))}
    {ls : List (Ineq (Fin n ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) (hc : Ineq.contra ∈ ls) {M t : ℕ}
    (hneg : ∀ E ∈ ΓB, ∀ i, E.coeff (.inl i) ≤ 0)
    (hM : ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * Fintype.card Z + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Monotone.interpretation v 0 = false := by
  obtain ⟨C, hsize, hU, hV⟩ := (isProof_restrict_right h).exists_monotone_circuit_of_nonpos hc
    (fun E hE i => hneg E hE.1 i)
    (fun E hE i => abs_coeff_le_of_relabel_mem injective_map_inr hM hE.2 (.inl i))
    (fun I hI z => hM I hI _) ht₂ ht₃
  exact ⟨C, hsize, hU, fun v r hr => hV v r fun E hE => hr E hE.1⟩

end Nonpositive

end CuttingPlanes

end Cslib.Logic.PL
