/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Graph
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.IndependentSet
import CslibFrontier.Computability.Complexity.Parameterized.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# `Clique` is `W[1]`-hard

The graph construction of `Cslib.Complexity.WCS.toClique` is polynomial-time for every fixed depth
`d` (`WCS.computableInPolyTime_toClique`), and its clique size is at most
`(k + 1) ^ 2 ^ (d + 1) + 1` (`WCS.ToClique.size_le`). With the correctness of the construction
(`WCS.toClique_mem_Clique_iff`) it is an fpt-reduction from `WCS 1 d` to `Clique`
(`WCS.fptReducible_Clique`), so `Clique` is `W[1]`-hard (`Clique_wHard`), and so is
`IndependentSet`, by complementing the graph (`IndependentSet_wHard`). With their membership in
`W[1]` (`Clique_mem_W`, `IndependentSet_mem_W`) both are `W[1]`-complete, and `W[1]` collapses to
`FPT` exactly when `Clique` is in `FPT` (`W_one_eq_FPT_iff`)
[Cygan et al., Chapter 13][CyganEtAl2015] [DowneyFellows1999]. The graph of `WCS.toClique`, with
one certificate vertex and bracket vertices, is this library's formulation. Certifying an
unselected input by the consecutive selected inputs around it follows the classical gap technique
of the standard proof [DowneyFellows1999] [FlumGrohe2006]. The locators have not been checked
against the books.

The vertices of the graph are lists of at most `2 ^ d` claims and lists of at most `2 ^ (d + 1)`
index-position pairs, so for fixed `d` there are polynomially many of them; the reduction is
polynomial-time for each fixed `d`, not uniformly in `d`.

## Main results

* `Cslib.Complexity.WCS.computableInPolyTime_toClique`: the construction is polynomial-time.
* `Cslib.Complexity.WCS.ToClique.size_le`: the clique size is bounded in `k` and `d`.
* `Cslib.Complexity.WCS.fptReducible_Clique`: `WCS 1 d` fpt-reduces to `Clique`.
* `Cslib.Complexity.Clique_wHard`, `Cslib.Complexity.IndependentSet_wHard`: `Clique` and
  `IndependentSet` are `W[1]`-hard.
* `Cslib.Complexity.W_one_eq_FPT_iff`: `W[1] = FPT` exactly when `Clique` is in `FPT`.

## References

* [M. Cygan et al., *Parameterized Algorithms*, Chapter 13][CyganEtAl2015]
* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*][FlumGrohe2006]
-/

public section

namespace Cslib.Complexity.WCS.ToClique

open Circuits Circuits.Boolean Circuits.Boolean.Unbounded Turing.MultiTapeTM

/-! ### Polynomial time -/

/-- Binary encoding of wire-value claim lists, with wires in unary. -/
abbrev encClaimList : List (ℕ × Bool) ↪ List Bool :=
  encList (encProd encUnary encBool)

/-- Binary encoding of bracket pair lists, with indices and positions in unary. -/
abbrev encBracket : List (ℕ × ℕ) ↪ List Bool :=
  encList (encProd encUnary encUnary)

/-- The encoding of vertices, with wires, indices and positions in unary. -/
enc_structure encVertex : Vertex where
  isCert : encBool, claims : encClaimList, bracket : encBracket

section

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] computableInPolyTime_know computableInPolyTime_consistent

/-- Refutation is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_refutes {n kk : γ → ℕ}
    {gates : γ → List (Unbounded.Op × List ℕ)}
    {cl : γ → List (ℕ × Bool)} {P : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary) (hkk : ComputableInPolyTime kk encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp)))
    (hcl : ComputableInPolyTime cl encIn (encList (encProd encUnary encBool)))
    (hP : ComputableInPolyTime P encIn (encList (encProd encUnary encUnary))) :
    ComputableInPolyTime (fun a => refutes (n a) (kk a) (gates a) (cl a) (P a)) encIn
      encBool := by
  have _ : ComputableInPolyTime (fun p : Option Bool × Bool => p.1 == some (!p.2))
      (encProd (encSilentOption encBool) encBool) encBool := .of_finite _
  have _ := ComputableInPolyTime.listGetD_binary
    (encIn := encProd encIn (encProd encNat encBool)) (encA := encSilentOption encBool)
    (encL := encList (encSilentOption encBool)) (i := fun p => p.2.1) none
    ((computableInPolyTime_kleeneEval (ρ := fun a => knowList (n a) (kk a) (P a))
      (by polytime [knowList]) hg).comp (ComputableInPolyTime.fst _ _)) (by fun_prop)
  polytime [refutes]

/-- The adjacency is polynomial-time. -/
private theorem computableInPolyTime_vadj {n kk : γ → ℕ} {gates : γ → List (Unbounded.Op × List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary) (hkk : ComputableInPolyTime kk encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate encOp))) :
    ComputableInPolyTime (fun p : γ × (Vertex × Vertex) => vadj (n p.1) (kk p.1) (gates p.1)
      p.2.1 p.2.2) (encProd encIn (encProd encVertex encVertex)) encBool := by
  open scoped Vertex in
  simp only [vadj, bne, Bool.beq_eq_decide_eq]
  polytime

end

/-- **The clique size is bounded in the weight and the depth**: at most
`(k + 1) ^ 2 ^ (d + 1) + 1`. -/
theorem size_le (d n k : ℕ) : size d n k ≤ (k + 1) ^ 2 ^ (d + 1) + 1 := by
  refine Nat.add_le_add_right ((ForMathlib.List.length_listsUpTo_le ..).trans ?_) 1
  rw [List.length_range]
  gcongr
  exact Nat.min_le_right _ _

end Cslib.Complexity.WCS.ToClique

namespace Cslib.Complexity

open Circuits Circuits.Boolean Circuits.Boolean.Unbounded Turing.MultiTapeTM WCS.ToClique

attribute [local fun_prop] WeftOne.computableInPolyTime_claimsValid
  WeftCircuit.computableInPolyTime_numInputs WeftCircuit.computableInPolyTime_gates
  WeftCircuit.computableInPolyTime_outputs

/-- **The graph construction is polynomial-time** for every fixed depth `d`. -/
theorem WCS.computableInPolyTime_toClique (d : ℕ) :
    ComputableInPolyTime (toClique (d := d)) (encWCS 1 d) encCliqueInstance := by
  open scoped Vertex in
  have _ := ComputableInPolyTime.listsUpTo (encA := encProd encUnary encBool)
    (l := fun x : WCSInstance 1 d =>
      claimUniverse x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1.length)
    (by fun_prop [claimUniverse]) (2 ^ d)
  have _ : ComputableInPolyTime (fun x : WCSInstance 1 d =>
      certs d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
        (x.circuit.toCircuit.2.code.2.getD 0 0)) (encWCS 1 d) (encList encClaimList) := by
    polytime [certs]
  have _ := ComputableInPolyTime.listsUpTo (encA := encProd encUnary encUnary)
    (l := fun x : WCSInstance 1 d =>
      pairs x.circuit.toCircuit.1 (min (x.circuit.toCircuit.1 + 1) x.weight))
    (by fun_prop [pairs]) (2 ^ (d + 1))
  have _ := ComputableInPolyTime.listsUpTo (encA := encUnary)
    (l := fun x : WCSInstance 1 d => List.range (min (x.circuit.toCircuit.1 + 1) x.weight))
    (by fun_prop) (2 ^ (d + 1))
  have hv : ComputableInPolyTime (fun x : WCSInstance 1 d =>
      vertices d x.circuit.toCircuit.1 (min (x.circuit.toCircuit.1 + 1) x.weight)
        x.circuit.toCircuit.2.code.1 (x.circuit.toCircuit.2.code.2.getD 0 0))
      (encWCS 1 d) (encList encVertex) := by
    fun_prop [vertices, brackets]
  have ha := computableInPolyTime_vadj (encIn := encWCS 1 d)
    (n := fun x => x.circuit.toCircuit.1) (kk := fun x => min (x.circuit.toCircuit.1 + 1) x.weight)
    (gates := fun x => x.circuit.toCircuit.2.code.1) (by fun_prop) (by fun_prop) (by fun_prop)
  have heq : (toClique (d := d)) = fun x : WCSInstance 1 d =>
      ⟨graph d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
        (x.circuit.toCircuit.2.code.2.getD 0 0) x.weight,
        size d x.circuit.toCircuit.1 x.weight⟩ :=
    funext fun x => by simp [WCS.toClique, Circuit.code]
  rw [heq]
  exact encCliqueInstance_mk_polyTime (Graph.computableInPolyTime_ofAdj hv ha)
    (by fun_prop [size, indexLists])

/-- **Weighted satisfiability of circuits of weft at most `1` and depth at most `d` fpt-reduces to
`Clique`**, by a polynomial-time reduction that bounds the clique size by
`(k + 1) ^ 2 ^ (d + 1) + 1`. -/
theorem WCS.fptReducible_Clique (d : ℕ) :
    FPTReducible (encWCS 1 d) encCliqueInstance WCSInstance.weight (·.m)
      (WCS 1 d) Clique :=
  FPTReducible.of_computableInPolyTime (computableInPolyTime_toClique d)
    (h := fun k => (k + 1) ^ 2 ^ (d + 1) + 1) (fun _ => size_le d _ _)
    fun x => (toClique_mem_Clique_iff x).symm

/-- **`Clique` is `W[1]`-hard** [Cygan et al., Chapter 13][CyganEtAl2015] [DowneyFellows1999]. -/
theorem Clique_wHard : WHard 1 encCliqueInstance (·.m) Clique :=
  wHard_iff.2 WCS.fptReducible_Clique

/-- **`IndependentSet` is `W[1]`-hard** [Cygan et al., Chapter 13][CyganEtAl2015], by
complementing the graph. -/
theorem IndependentSet_wHard : WHard 1 encIndependentSetInstance (·.m) IndependentSet :=
  Clique_wHard.trans fptReducible_Clique_IndependentSet

/-- **`W[1] = FPT` exactly when `Clique` is in `FPT`**, for every problem type, encoding and
parameter. -/
theorem W_one_eq_FPT_iff :
    (∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (κ : α → ℕ), W 1 enc κ = FPT enc κ) ↔
      Clique ∈ FPT encCliqueInstance (·.m) :=
  ⟨fun h => h _ _ ▸ Clique_mem_W,
    fun h _ _ _ => Set.Subset.antisymm (Clique_wHard.subset_FPT h) (FPT_subset_W 1)⟩

end Cslib.Complexity
