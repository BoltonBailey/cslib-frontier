/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.DominatingSet.Graph
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.DominatingSet.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
import CslibFrontier.Tactic.PolyTime

/-!
# `DominatingSet` is `W[2]`-complete

The graph construction of `Cslib.Complexity.WCS.toDominatingSet` is polynomial-time for every fixed
depth `d` (`WCS.computableInPolyTime_toDominatingSet`), and the number of vertices to choose is at
most `(k + 1) ^ 2 ^ (d + 1) + 1` (`WCS.ToClique.size_le`). With its correctness
(`WCS.toDominatingSet_mem_iff`) it is an fpt-reduction from `WCS 2 d` to `DominatingSet`
(`WCS.fptReducible_DominatingSet`), so `DominatingSet`, parameterized by the number of vertices to
choose, is `W[2]`-hard (`DominatingSet_wHard`) for the library's encoded classes. With its
membership in `W[2]` (`DominatingSet_mem_W`) it is `W[2]`-complete for the library's encoded
classes, and `W 2` collapses to `FPT` over arbitrary instance encodings exactly when
`DominatingSet` is in `FPT` (`W_two_eq_FPT_iff`).

As for `Clique`, the reduction is polynomial-time for each fixed `d`, not uniformly in `d`.

### Scope and classical background

* `DominatingSet` (`encDominatingSet`, `(·.bound)`) asks for a dominating set of *exactly* `k`
  distinct declared vertices and rejects `k > |V(G)|`, whereas Cygan et al., *Parameterized
  Algorithms*, Section 13.3 (Definition 13.16, p. 437; Proposition 13.20, p. 438; Theorem 13.21,
  p. 439, authors' May 30, 2016 PDF) [CyganEtAl2015] work with at-most-`k` domination and effective
  parameter bounds (see also [DowneyFellows1999], book locators not checked).
* `W 2` and `WHard 2` use the library's `FPTReducible`, which admits arbitrary parameter functions
  `h : ℕ → ℕ` and straight-line `WCS 2 d` circuits; the concrete reduction
  `WCS.fptReducible_DominatingSet` supplies the explicit effective parameter bound
  `k ↦ (k + 1) ^ 2 ^ (d + 1) + 1`.

## Main definitions

* `Cslib.Complexity.WCS.ToDominatingSet.encConstraint`: the binary encoding of selection
  constraints.

## Main results

* `Cslib.Complexity.WCS.computableInPolyTime_toDominatingSet`: the construction is polynomial-time.
* `Cslib.Complexity.WCS.fptReducible_DominatingSet`: `WCS 2 d` fpt-reduces to `DominatingSet`.
* `Cslib.Complexity.DominatingSet_wHard`: `DominatingSet` is `W[2]`-hard in the library's encoded
  sense (`WHard 2`).
* `Cslib.Complexity.W_two_eq_FPT_iff`: `W[2] = FPT` over arbitrary encodings exactly when
  `DominatingSet` is in `FPT`.

## References

* [M. Cygan et al., *Parameterized Algorithms*, Section 13.3, pp. 437–439][CyganEtAl2015]
  (classical at-most-`k` and effective-bound background; authors' May 30, 2016 PDF)
* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Circuits.Boolean.Unbounded Turing.MultiTapeTM WCS.ToClique
  WCS.ToDominatingSet
open WeftOne (encClaimList)

namespace WCS.ToDominatingSet

/-- The encoding of selection constraints: a candidate label, an outer-certificate/refuter pair,
or a bracket/index-list pair. -/
enc_inductive encConstraint : Constraint where
  | label : (encSilentOption (encList encUnary))
  | refute : encClaimList, encClaimList
  | compat : encBracket, (encList encUnary)

attribute [nolint defsWithUnderscore] encConstraint_toSum encConstraint_elim

variable {γ : Type} {encIn : γ ↪ List Bool} {nf kf : γ → ℕ}
  {gf : γ → List (Unbounded.Op × List ℕ)}

attribute [local fun_prop] computableInPolyTime_consistent

/-- Whether a candidate meets a constraint is decided in polynomial time. -/
private theorem computableInPolyTime_meets (hn : ComputableInPolyTime nf encIn encUnary)
    (hk : ComputableInPolyTime kf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp))) :
    ComputableInPolyTime (fun p : γ × (Constraint × Vertex) =>
      meets (nf p.1) (kf p.1) (gf p.1) p.2.1 p.2.2)
      (encProd encIn (encProd encConstraint encVertex)) encBool := by
  open scoped Vertex in
  let encP := encProd encIn encVertex
  have hlabel : ComputableInPolyTime
      (fun q : (γ × Vertex) × Option (List ℕ) => label q.1.2 == q.2)
      (encProd encP (encSilentOption (encList encUnary))) encBool := by
    have hmap : ComputableInPolyTime
        (fun q : (γ × Vertex) × Option (List ℕ) => q.1.2.bracket.map Prod.fst)
        (encProd encP (encSilentOption (encList encUnary))) (encList encUnary) := by polytime
    have hlbl : ComputableInPolyTime
        (fun q : (γ × Vertex) × Option (List ℕ) => label q.1.2)
        (encProd encP (encSilentOption (encList encUnary)))
        (encSilentOption (encList encUnary)) :=
      (ComputableInPolyTime.ite' (encC := encBool) (by fun_prop)
        (ComputableInPolyTime.const none)
        ((ComputableInPolyTime.optionSome (encList encUnary)).comp hmap)).of_enc_eq
        fun _ => rfl
    exact ComputableInPolyTime.beq hlbl (.snd _ _)
  have hrefute : ComputableInPolyTime
      (fun q : (γ × Vertex) × List (ℕ × Bool) × List (ℕ × Bool) =>
        if q.1.2.isCert then q.1.2.claims != q.2.1 else refutes (nf q.1.1) (kf q.1.1) (gf q.1.1)
          q.2.2 q.1.2.bracket)
      (encProd encP (encProd encClaimList encClaimList)) encBool := by
    have _ := computableInPolyTime_refutes
      (encIn := encProd encP (encProd encClaimList encClaimList))
      (n := fun q => nf q.1.1) (kk := fun q => kf q.1.1) (gates := fun q => gf q.1.1)
      (cl := fun q => q.2.2) (P := fun q => q.1.2.bracket)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    simp only [bne, Bool.beq_eq_decide_eq]
    polytime
  have hcompat : ComputableInPolyTime
      (fun q : (γ × Vertex) × List (ℕ × ℕ) × List ℕ =>
        !q.1.2.isCert &&
          (q.1.2.bracket.map Prod.fst == q.2.2 && consistent q.2.1 q.1.2.bracket ||
            q.1.2.bracket.map Prod.fst == q.2.1.map Prod.fst && q.1.2.bracket != q.2.1))
      (encProd encP (encProd encBracket (encList encUnary))) encBool := by
    simp only [bne, Bool.beq_eq_decide_eq]
    polytime
  have helim := (encConstraint_elim_polyTime (encP := encP) (encE := encBool)
    hlabel hrefute hcompat).comp
    (show ComputableInPolyTime
      (fun p : γ × (Constraint × Vertex) => ((p.1, p.2.2), p.2.1))
      (encProd encIn (encProd encConstraint encVertex)) (encProd encP encConstraint) by
      fun_prop)
  exact helim.of_enc_eq fun ⟨a, c, v⟩ => by cases c <;> rfl

/-- **Building the graph is polynomial-time**, for a fixed depth. -/
private theorem computableInPolyTime_graph (d : ℕ) {of : γ → ℕ}
    (hn : ComputableInPolyTime nf encIn encUnary) (hk : ComputableInPolyTime kf encIn encNat)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp)))
    (ho : ComputableInPolyTime of encIn encNat) :
    ComputableInPolyTime (fun a => graph d (nf a) (gf a) (of a) (kf a)) encIn encGraph := by
  open scoped Vertex in
  have hkk : ComputableInPolyTime (fun a => min (nf a + 1) (kf a)) encIn encUnary := by fun_prop
  have hB := computableInPolyTime_brackets d hn hkk
  have hI := computableInPolyTime_indexLists d hkk
  have hC := computableInPolyTime_outerCerts d hn hg ho
  have hR := computableInPolyTime_refuters d (cf := fun p : γ × List (ℕ × Bool) => p.2)
    (encIn := encProd encIn encClaimList) (hn.comp (.fst _ _)) (hg.comp (.fst _ _)) (.snd _ _)
  have hcand : ComputableInPolyTime (fun a => candidates d (nf a) (min (nf a + 1) (kf a)) (gf a)
      (of a)) encIn (encList encVertex) := by
    polytime [candidates]
  have hcons : ComputableInPolyTime (fun a => constraints d (nf a) (min (nf a + 1) (kf a)) (gf a)
      (of a)) encIn (encList encConstraint) := by
    polytime [constraints, labels]
  exact DominatingSet.computableInPolyTime_selectionGraph
    (meets := fun a => meets (nf a) (min (nf a + 1) (kf a)) (gf a)) hcand hcons
    (computableInPolyTime_meets (kf := fun a => min (nf a + 1) (kf a)) hn hkk hg)

end WCS.ToDominatingSet

attribute [local fun_prop] WeftCircuit.computableInPolyTime_numInputs
  WeftCircuit.computableInPolyTime_gates WeftCircuit.computableInPolyTime_output

/-- **The graph construction is polynomial-time** for every fixed depth `d`. -/
theorem WCS.computableInPolyTime_toDominatingSet (d : ℕ) :
    ComputableInPolyTime (toDominatingSet (d := d)) (encWCS 2 d) encDominatingSet := by
  have _ := WCS.ToClique.computableInPolyTime_size d
    (nf := fun x : WCSInstance 2 d => x.circuit.toCircuit.1)
    (kf := fun x : WCSInstance 2 d => x.weight) (by fun_prop) (by fun_prop)
  exact encDominatingSet_mk_polyTime
    (computableInPolyTime_graph d (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (by fun_prop)

/-- **Weighted satisfiability of circuits of weft at most `2` and depth at most `d` fpt-reduces to
exact-`k` `DominatingSet`**, by a polynomial-time reduction with explicit effective parameter bound
`(k + 1) ^ 2 ^ (d + 1) + 1`. -/
theorem WCS.fptReducible_DominatingSet (d : ℕ) :
    FPTReducible (encWCS 2 d) encDominatingSet WCSInstance.weight (·.bound)
      (WCS 2 d) DominatingSet :=
  FPTReducible.of_computableInPolyTime (computableInPolyTime_toDominatingSet d)
    (h := fun k => (k + 1) ^ 2 ^ (d + 1) + 1) (fun _ => size_le d _ _)
    fun x => (toDominatingSet_mem_iff x).symm

/-- **Exact-`k` `DominatingSet` is `W[2]`-hard in the library's encoded sense**
(`WHard 2 encDominatingSet (·.bound) DominatingSet`, permitting arbitrary parameter functions in
`FPTReducible`, while the concrete reduction `WCS.fptReducible_DominatingSet` has explicit bound
`(k + 1) ^ 2 ^ (d + 1) + 1`). Background: Cygan et al., *Parameterized Algorithms*, Section 13.3
(Definition 13.16, p. 437; Theorem 13.21, p. 439, authors' May 30, 2016 PDF) [CyganEtAl2015] for
at-most-`k` domination and effective parameter bounds (see also [DowneyFellows1999], book locators
not checked). -/
theorem DominatingSet_wHard : WHard 2 encDominatingSet (·.bound) DominatingSet :=
  wHard_iff.2 WCS.fptReducible_DominatingSet

/-- **Over arbitrary instance encodings, `W[2] = FPT` exactly when exact-`k` `DominatingSet` is
in `FPT`** (under the library's encoded classes `W 2` and `FPT`). -/
theorem W_two_eq_FPT_iff :
    (∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (κ : α → ℕ), W 2 enc κ = FPT enc κ) ↔
      DominatingSet ∈ FPT encDominatingSet (·.bound) :=
  ⟨fun h => h _ _ ▸ DominatingSet_mem_W,
    fun h _ _ _ => Set.Subset.antisymm (DominatingSet_wHard.subset_FPT h) (FPT_subset_W 2)⟩

end Cslib.Complexity
