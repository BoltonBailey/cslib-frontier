/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
public import CslibFrontier.Logics.Propositional.SemanticDerivation
import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus.Internal
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.Interpolation

/-!
# Monotone `ℬ`-Side Semantic Feasible Interpolation and Cutting Planes Client

Dual `ℬ`-side monotone semantic interpolation (`SemanticDerivation.SearchRight`,
`SemanticDerivation.monotoneCommComplexityRight`,
`IsSemanticRefutation.exists_monotone_circuit_right`,
`IsSemanticRefutation.exists_monotone_circuit_of_monotoneCommComplexityRight_le`) via
`IsSemanticRefutation.preimage` and `DagProtocol.Solves.swap`, together with the `ℬ`-side Cutting
Planes client [Krajíček, Definition 4.3, Theorem 5.1 & Theorem 6.4][Krajicek1997].

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/

public section

open Finset Cslib Cslib.Communication Cslib.Circuits Cslib.Circuits.Clique
open Cslib.BitString.Graph Cslib.Logic.PL.SemanticDerivation
open Cslib.Logic.PL.LinearEquationalCalculus.Internal

namespace Cslib.Logic.PL

namespace SemanticDerivation

variable {X Y Z : Type*}

/-- The dual **search problem** at an initial set `S` of `ℬ` [Krajíček, Theorem 5.1][Krajicek1997]:
if `(v, r)` lies in `S` and `(u, r)` does not, the answer is a coordinate `i` with `R u v i`. -/
@[expose] def SearchRight (S : Set (X ⊕ Z → Bool)) (R : (X → Bool) → (X → Bool) → X → Prop)
    (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool)) (o : Option X) : Prop :=
  Sum.elim b.1 b.2 ∈ S → Sum.elim a.1 b.2 ∉ S → ∃ i ∈ o, R a.1 b.1 i

/-- The dual **monotone communication complexity** `MCC_V(D)` with respect to `V` (the `ℬ` side)
[Krajíček, Definition 4.3][Krajicek1997]: the larger of `CC(D)` and the number of bits needed,
when `(v, q, r) ∈ D` and `(u, q, r) ∉ D`, to either find `i` with `u i = 1` and `v i = 0` (answer
`some i`) or learn that `(v', q, r) ∉ D` for some `v' ≤ v` (answer `none`). -/
@[expose] noncomputable def monotoneCommComplexityRight (D : Set (X ⊕ (Y ⊕ Z) → Bool)) : ℕ∞ :=
  max (commComplexity D)
    (Protocol.ecomplexity (fun (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool))
        (o : Option X) => MemRight D a b → ¬ MemLeft D a b →
      o.elim (∃ v', v' ≤ b.1 ∧ ¬ MemRight D a (v', b.2)) fun i => a.1 i = true ∧ b.1 i = false)
      Set.univ Set.univ)

theorem ecomplexity_memLeft_le_commComplexity (D : Set (X ⊕ (Y ⊕ Z) → Bool)) :
    Protocol.ecomplexity (Decides (MemLeft D)) Set.univ Set.univ ≤ commComplexity D :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem commComplexity_le_monotoneCommComplexityRight (D : Set (X ⊕ (Y ⊕ Z) → Bool)) :
    commComplexity D ≤ monotoneCommComplexityRight D :=
  le_max_left _ _

end SemanticDerivation

/-- **Monotone `ℬ`-side interpolation for semantic refutations** [Krajíček, Theorem 5.1]
[Krajicek1997]: dual to `IsSemanticRefutation.exists_monotone_circuit`, deciding `MemLeft (D j)`
at every line and running `SearchRight S ExceedsAt` only at `ℬ`-cylinders yields a monotone
circuit of size at most `(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` that is true on shared parts of
`Models 𝒜` and false on shared parts of `Models ℬ`. -/
theorem IsSemanticRefutation.exists_monotone_circuit_right {n k t : ℕ} {Y Z : Type*}
    {𝒜 : Set (Set (Fin n ⊕ Y → Bool))} {ℬ : Set (Set (Fin n ⊕ Z → Bool))}
    {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hmem : ∀ j, Protocol.ecomplexity (Decides (MemLeft (D j))) (Models 𝒜) (Models ℬ) ≤ t)
    (hsearch : ∀ j, ∀ S ∈ ℬ, rightCylinder S = D j →
      Protocol.ecomplexity (SearchRight S ExceedsAt) (Models 𝒜) (Models ℬ) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (u, q) ∈ Models 𝒜 → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (v, r) ∈ Models ℬ → C.eval Monotone.interpretation v 0 = false := by
  let sw : Fin n ⊕ (Y ⊕ Z) → Fin n ⊕ (Z ⊕ Y) := Sum.map id Sum.swap
  let D' : Fin k → Set (Fin n ⊕ (Z ⊕ Y) → Bool) := fun j => (· ∘ sw) ⁻¹' D j
  have hleft : ∀ S : Set (Fin n ⊕ Y → Bool), (· ∘ sw) ⁻¹' leftCylinder S = rightCylinder S :=
    fun S => Set.ext fun _ => iff_of_eq <| congrArg (· ∈ S) <| funext fun | .inl _ | .inr _ => rfl
  have hright : ∀ S : Set (Fin n ⊕ Z → Bool), (· ∘ sw) ⁻¹' rightCylinder S = leftCylinder S :=
    fun S => Set.ext fun _ => iff_of_eq <| congrArg (· ∈ S) <| funext fun | .inl _ | .inr _ => rfl
  have hinit : ((· ∘ sw) ⁻¹' ·) '' initSets 𝒜 ℬ = initSets ℬ 𝒜 := by
    simp only [initSets, Set.image_union, Set.image_image, hleft, hright, Set.union_comm]
  have hD' : IsSemanticRefutation (initSets ℬ 𝒜) D' := hinit ▸ hD.preimage (· ∘ sw)
  have hmem' : ∀ j, Protocol.ecomplexity (Decides (MemRight (D' j))) (Models ℬ) (Models 𝒜) ≤ t :=
    fun j => (ecomplexity_swap fun _ _ _ _ _ ho => by
      simpa only [Decides, MemLeft, MemRight, D', Set.mem_preimage, sw,
        sumElim_comp_swap] using ho).trans (hmem j)
  have hsearch' : ∀ j, ∀ S ∈ ℬ, leftCylinder S = D' j →
      Protocol.ecomplexity (Search S fun v u i => ExceedsAt u v i) (Models ℬ) (Models 𝒜) ≤ t := by
    intro j S hS hSD'
    have hSD : rightCylinder (Y := Y) S = D j := by
      ext σ
      have h := Set.ext_iff.1 hSD' (σ ∘ Sum.map id Sum.swap)
      have hinv : (σ ∘ Sum.map id Sum.swap) ∘ sw = σ :=
        funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
      rwa [← hright S, Set.mem_preimage, Set.mem_preimage, hinv] at h
    exact (ecomplexity_swap fun _ _ _ _ _ ho => ho).trans (hsearch j S hS hSD)
  obtain ⟨P, hd, hP⟩ := hD'.exists_dagProtocol hmem' hsearch'
  obtain ⟨C, hsize, hU, hV⟩ := (hP.swap : P.swap.Solves ExceedsAt _ _).exists_monotone_circuit
  rw [DagProtocol.depth_swap] at hsize
  refine ⟨C, hsize.trans (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos hd)) 1)
    (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ hd))),
    fun u q h => hU u ⟨q, h⟩, fun v r h => hV v ⟨r, h⟩⟩

/-- **Krajíček's monotone `ℬ`-side interpolation theorem for semantic derivations**
[Krajíček, Theorem 5.1][Krajicek1997]: if `Models ℬ` is downward closed in the shared variables
(`(v, r) ∈ Models ℬ → v' ≤ v → (v', r) ∈ Models ℬ`) and every line of `D` has
`monotoneCommComplexityRight (D j) ≤ t`, then a monotone circuit of size at most
`(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` separates `Models 𝒜` from `Models ℬ`. -/
theorem IsSemanticRefutation.exists_monotone_circuit_of_monotoneCommComplexityRight_le
    {n k t : ℕ} {Y Z : Type*} {𝒜 : Set (Set (Fin n ⊕ Y → Bool))}
    {ℬ : Set (Set (Fin n ⊕ Z → Bool))} {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hmono : ∀ v v' r, (v, r) ∈ Models ℬ → v' ≤ v → (v', r) ∈ Models ℬ)
    (hmcc : ∀ j, monotoneCommComplexityRight (D j) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (u, q) ∈ Models 𝒜 → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (v, r) ∈ Models ℬ → C.eval Monotone.interpretation v 0 = false := by
  refine hD.exists_monotone_circuit_right (fun j => ?_) fun j S hS hSD => ?_
  · exact (Protocol.ecomplexity_mono (Set.subset_univ _) (Set.subset_univ _)).trans
      ((ecomplexity_memLeft_le_commComplexity _).trans
        ((commComplexity_le_monotoneCommComplexityRight _).trans (hmcc j)))
  · obtain ⟨p, hp, hd⟩ := Protocol.ecomplexity_le_iff.1 ((le_max_right _ _).trans (hmcc j) :)
    refine (Protocol.ecomplexity_le_depth (p := p) ?_).trans (by exact_mod_cast hd)
    intro a _ b hb h1 h2
    have hrun := hp a trivial b trivial (by rwa [MemRight, ← hSD, mem_rightCylinder])
      (by rwa [MemLeft, ← hSD, mem_rightCylinder])
    cases ho : p.run a b <;> rw [ho] at hrun
    · obtain ⟨v', hv', hn⟩ := hrun
      rw [MemRight, ← hSD, mem_rightCylinder] at hn
      exact absurd (hmono b.1 v' b.2 hb hv' S hS) hn
    · exact ⟨_, rfl, hrun⟩

/-! ### Cutting Planes `ℬ`-side monotone interpolation -/

/-- Deciding `MemLeft {σ | I.Holds σ}` (`(u, q, r)` satisfies `I`): Bob sends the `Z`-contribution
in `⌈log₂ (2 M |Z| + 1)⌉` bits and Alice answers. -/
theorem CuttingPlanes.ecomplexity_memLeft_holds_le {n : ℕ} {Y Z : Type*} [Finite Y] [Fintype Z]
    (I : Ineq (Fin n ⊕ (Y ⊕ Z))) {M : ℕ} (hM : ∀ z, |I.coeff (.inr (.inr z))| ≤ M)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemLeft {σ | I.Holds σ})) A B ≤
      Nat.clog 2 (2 * M * Fintype.card Z + 1) + 1 := by
  have hsw : (Sum.map (id : Fin n → Fin n) (Sum.swap : Y ⊕ Z → Z ⊕ Y)).Injective :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.swap_leftInverse.injective⟩
  refine ecomplexity_memLeft_of_memRight_swap
    (D' := {σ | (I.relabel (Sum.map id Sum.swap)).Holds σ})
    (fun u q r => by simp only [Set.mem_ofPred_eq, Ineq.holds_relabel, sumElim_comp_swap])
    (CuttingPlanes.ecomplexity_memRight_holds_le (I.relabel (Sum.map id Sum.swap)) (M := M)
      (fun z => by
        have hz := hM z
        rwa [show (Sum.inr (.inl z) : Fin n ⊕ (Z ⊕ Y)) = Sum.map id Sum.swap (.inr (.inr z))
          from rfl, Ineq.coeff_relabel_apply hsw]) B A)

/-- Search at an inequality `E ∈ Γ_B` with nonpositive shared coefficients: if `(v, r)` holds at `E`
and `(u, r)` does not, binary search finds `i` with `E_i u_i < E_i v_i`, hence `u_i = 1, v_i = 0`
(`ExceedsAt u v i`). -/
theorem CuttingPlanes.ecomplexity_searchRight_holds_le {n : ℕ} {Y Z : Type*} [Finite Z]
    (E : Ineq (Fin n ⊕ Z)) {M₀ : ℕ} (hneg : ∀ i, E.coeff (.inl i) ≤ 0)
    (hM₀ : ∀ i, |E.coeff (.inl i)| ≤ M₀)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (SearchRight {σ | E.Holds σ} ExceedsAt) A B ≤
      Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) :=
  (ecomplexity_swap (R' := Search {σ | E.Holds σ} fun v u i => ExceedsAt u v i)
    fun _ _ _ _ _ ho => ho).trans (CuttingPlanes.ecomplexity_search_holds_le E hM₀
      (fun u v i hlt => by
        cases hu : u i <;> cases hv : v i <;> simp_all [ExceedsAt]
        have := hneg i
        omega) B A)

/-- **`ℬ`-side monotone Cutting Planes interpolation on `CNF.cliqueColoring`** using the negative
edge occurrences in `CNF.coloring n r` (`CNF.eq_false_of_mem_coloring`): bounds only the coloring
private-variable coefficients `z` in `ls`. -/
theorem CuttingPlanes.exists_separates_of_isProof_cliqueColoring_right {n k r M t : ℕ}
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)))}
    (h : CuttingPlanes.IsProof (CNF.cliqueColoring n k r).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ z, |I.coeff (.inr (.inr z))| ≤ M)
    (ht₁ : Nat.clog 2 (2 * M * (n * r) + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * edgeCount n + 1) + 1) ≤ t) :
    ∃ C : Circuit Monotone.signature (edgeCount n) 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      Separates k r fun x => C.eval Monotone.interpretation x 0 := by
  rw [CNF.cliqueColoring, CNF.toIneqs_appendShared] at h
  have hcoeff_neg : ∀ {c : Clause (Fin (edgeCount n) ⊕ Fin n × Fin r)}, c ∈ CNF.coloring n r →
      ∀ i, c.toIneq.coeff (.inl i) ≤ 0 ∧ |c.toIneq.coeff (.inl i)| ≤ (1 : ℕ) := by
    intro c hc' i
    have hterm : ∀ l ∈ c.toFinset,
        l.toIneq.coeff (.inl i) = if l = (.inl i, false) then -1 else 0 := by
      rintro ⟨w, b⟩ hl
      by_cases hw : w = .inl i
      · subst hw
        obtain rfl : b = false := CNF.eq_false_of_mem_coloring hc' (List.mem_toFinset.1 hl)
        simp [Literal.toIneq, Ineq.leOne]
      · cases b <;> simp [Literal.toIneq, Ineq.nonneg, Ineq.leOne, Ne.symm hw, hw]
    have hcoeff : c.toIneq.coeff (.inl i) = ∑ l ∈ c.toFinset, l.toIneq.coeff (.inl i) := by
      simp [Clause.toIneq, sum_apply]
    rw [hcoeff, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs <;> decide
  obtain ⟨C, hsize, hU, hV⟩ := h.exists_monotone_circuit_of_nonpos (t := t) hc
    (fun _ ⟨_, hc', hE⟩ i => hE ▸ (hcoeff_neg hc' i).1)
    (fun _ ⟨_, hc', hE⟩ i => hE ▸ (hcoeff_neg hc' i).2)
    hM (by simpa [Fintype.card_prod] using ht₁) (by simpa [one_mul] using ht₃)
  refine ⟨C, hsize, CNF.isInterpolant_clique_coloring_iff.1 ⟨fun u q hq => ?_, fun v z hz => ?_⟩⟩
  · exact hU u q ((CNF.holds_toIneqs_iff (Sum.elim u q) (CNF.clique n k)).2 hq)
  · exact hV v z ((CNF.holds_toIneqs_iff (Sum.elim v z) (CNF.coloring n r)).2 hz)

end Cslib.Logic.PL
