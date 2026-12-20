/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ExactOne
public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Logics.Propositional.CNF.GraphCountingEncodings
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Logics.Propositional.CSP.Vars
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time counting CNF reductions for graph problems

Executable polynomial-time CNF encodings for three classical graph counting problems on
`Cslib.Complexity.Graph`, preserving exact solution counts with explicit assignment bijections:

1. **Independent sets** (`Graph.toIndepSetCNF`): `n = |V|` variables, clause width `2`,
   preserving `Nat.card {S // G.induced.IsIndepSet S}`.
2. **Proper `q`-colourings** (`Graph.toColoringCNF q`): `n = q * |V|` variables, clause width
   `≤ max q 2`, preserving `Nat.card (G.induced.Coloring (Fin q))`.
3. **Perfect matchings** (`Graph.toPerfectMatchingCNF`): `n ≤ 1 + 4 |V| + 7 |E| = O(|V| + |E|)`
   variables, exact clause width `3`, compiled via sequential linear-size exact-one De Morgan
   circuits (`Cslib.Circuits.Boolean.seqExactlyOneAll`) and `tseitinSatCNF`, preserving
   `Nat.card {M : G.induced.Subgraph // M.IsPerfectMatching}` ([Tseitin 1983][Tseitin1983],
   [Cygan et al.][CyganEtAl2015]).

## Main definitions

* `Cslib.Complexity.Graph.toIndepSetCNF`, `Cslib.Complexity.Graph.indepSetCNFEquiv`.
* `Cslib.Complexity.Graph.coloringVar`, `Cslib.Complexity.Graph.toColoringCNF`,
  `Cslib.Complexity.Graph.coloringCNFEquiv`.
* `Cslib.Complexity.Graph.perfectMatchingWires`, `Cslib.Complexity.Graph.perfectMatchingCircuit`,
  `Cslib.Complexity.Graph.toPerfectMatchingCNF`, `Cslib.Complexity.Graph.perfectMatchingCNFEquiv`.

## Main results

* `Cslib.Complexity.Graph.modelCount_toIndepSetCNF`,
  `Cslib.Complexity.Graph.computableInPolyTime_toIndepSetCNF`: exact count, width `2`,
  `numVars = |V|`, and polynomial-time compilation for independent sets.
* `Cslib.Complexity.Graph.modelCount_toColoringCNF`,
  `Cslib.Complexity.Graph.computableInPolyTime_toColoringCNF`: exact count, width `≤ max q 2`,
  `numVars = q * |V|`, and polynomial-time compilation for `q`-colourings.
* `Cslib.Complexity.Graph.modelCountOn_toPerfectMatchingCNF`,
  `Cslib.Complexity.Graph.numVars_toPerfectMatchingCNF_le`,
  `Cslib.Complexity.Graph.computableInPolyTime_toPerfectMatchingCNF`: exact count, width `3`,
  linear `O(|V| + |E|)` variables and clauses, and polynomial-time compilation for perfect
  matchings.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  and S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

public section

namespace Cslib.Complexity.Graph

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime Circuits Boolean

/-! ### 1. Independent sets (`n = |V|`, width `2`) -/

/-- Executable width-`2` CNF encoding of the independent sets of `G.induced` on `|V|` variables. -/
@[expose] def toIndepSetCNF (G : Graph) : CNF ℕ :=
  CNF.indepSetCNF G.vertices G.edges

/-- Every clause of `G.toIndepSetCNF` has exact length `2`. -/
theorem length_clause_toIndepSetCNF {G : Graph} {c : Clause ℕ} (hc : c ∈ G.toIndepSetCNF) :
    c.length = 2 :=
  CNF.length_clause_indepSetCNF hc

/-- `G.toIndepSetCNF` has exactly `G.1.toFinset.card` occurring variables. -/
@[simp]
theorem numVars_toIndepSetCNF (G : Graph) : G.toIndepSetCNF.numVars = G.vertices.toFinset.card :=
  CNF.numVars_indepSetCNF G.vertices G.edges

/-- Occurring variables of `G.toIndepSetCNF` are bounded by `(encGraph G).length`. -/
theorem numVars_toIndepSetCNF_le_enc (G : Graph) :
    G.toIndepSetCNF.numVars ≤ (encGraph G).length := by
  rw [numVars_toIndepSetCNF]
  exact G.vertices.toFinset_card_le.trans G.length_vertices_le_encGraph

/-- Explicit bijection between satisfying assignments of `G.toIndepSetCNF` on `G.1.toFinset`
and independent sets of `G.induced`. -/
def indepSetCNFEquiv (G : Graph) :
    {σ : G.vertices.toFinset → Bool //
      G.toIndepSetCNF.eval (fun v => if hv : v ∈ G.vertices.toFinset then σ ⟨v, hv⟩ else false) =
        true} ≃
      {S : Finset {v : ℕ // v ∈ G.vertices} //
        G.induced.IsIndepSet (S : Set {v : ℕ // v ∈ G.vertices})} :=
  CNF.indepSetCNFEquiv (G := G.induced) fun _ _ => Graph.induced_adj.trans Graph.toSimpleGraph_adj

/-- A vertex belongs to the independent set `(G.indepSetCNFEquiv σ).val` iff `σ` assigns it
`true`. -/
@[simp]
theorem mem_indepSetCNFEquiv_val (G : Graph)
    (σ : {σ : G.vertices.toFinset → Bool //
      G.toIndepSetCNF.eval
        (fun v => if hv : v ∈ G.vertices.toFinset then σ ⟨v, hv⟩ else false) = true})
    (u : {v : ℕ // v ∈ G.vertices}) :
    u ∈ (G.indepSetCNFEquiv σ).val ↔
      σ.val ⟨u.val, List.mem_toFinset.mpr u.property⟩ = true :=
  CNF.mem_indepSetCNFEquiv_val
    (fun _ _ => Graph.induced_adj.trans Graph.toSimpleGraph_adj) σ u

/-- The inverse map of `G.indepSetCNFEquiv` assigns `true` to vertex `v` iff `v ∈ S.val`. -/
@[simp]
theorem indepSetCNFEquiv_symm_apply_val (G : Graph)
    (S : {S : Finset {v : ℕ // v ∈ G.vertices} //
      G.induced.IsIndepSet (S : Set {v : ℕ // v ∈ G.vertices})})
    (v : G.vertices.toFinset) :
    ((G.indepSetCNFEquiv).symm S).val v =
      decide (⟨v.val, List.mem_toFinset.mp v.property⟩ ∈ S.val) :=
  CNF.indepSetCNFEquiv_symm_apply_val
    (fun _ _ => Graph.induced_adj.trans Graph.toSimpleGraph_adj) S v

/-- **Exact model count of `G.toIndepSetCNF`**: number of independent sets of `G.induced`. -/
theorem modelCount_toIndepSetCNF (G : Graph) :
    G.toIndepSetCNF.modelCount =
      Nat.card {S : Finset {v : ℕ // v ∈ G.vertices} //
        G.induced.IsIndepSet (S : Set {v : ℕ // v ∈ G.vertices})} :=
  CNF.modelCount_indepSetCNF (G := G.induced) fun _ _ =>
    Graph.induced_adj.trans Graph.toSimpleGraph_adj

private theorem computableInPolyTime_edgePairs :
    ComputableInPolyTime (fun G : Graph => CNF.edgePairs G.vertices G.edges)
      encGraph (encList (encProd encNat encNat)) :=
  (show ComputableInPolyTime
      (fun G : Graph => G.edges.filter fun e =>
        decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && decide (e.1 ≠ e.2))
      encGraph (encList (encProd encNat encNat)) by fun_prop).of_enc_eq fun G =>
    congrArg _ (by simp only [CNF.edgePairs, Bool.decide_and, Bool.and_assoc])

/-- Constructing `G.toIndepSetCNF` from `encGraph` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toIndepSetCNF :
    ComputableInPolyTime toIndepSetCNF encGraph encCNF := by
  have hed := computableInPolyTime_edgePairs
  unfold toIndepSetCNF CNF.indepSetCNF
  fun_prop

/-! ### 2. Proper `q`-colourings (`n = q * |V|`, width `≤ max q 2`) -/

/-- Natural variable index encoding `(v, c)` as `q * G.distinctVertices.idxOf v + c`. -/
@[expose] def coloringVar (q : ℕ) (G : Graph) (p : ℕ × ℕ) : ℕ :=
  q * G.distinctVertices.idxOf p.1 + p.2

/-- Executable CNF encoding of proper `q`-colourings of `G.induced` over dense natural variables
`0, …, q * |V| - 1`, with clause width at most `max q 2`. -/
@[expose] def toColoringCNF (q : ℕ) (G : Graph) : CNF ℕ :=
  (CNF.coloringCNF q G.vertices G.edges).relabel (coloringVar q G)

/-- Every clause of `G.toColoringCNF q` has width at most `max q 2`. -/
theorem length_clause_toColoringCNF_le {q : ℕ} {G : Graph} {c : Clause ℕ}
    (hc : c ∈ G.toColoringCNF q) : c.length ≤ max q 2 := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact (List.length_map _).trans_le (CNF.length_clause_coloringCNF_le hc₀)

/-- Any index `k < q * |V|` implies `0 < q` and `k / q < |V|`. -/
theorem coloringDomain_pos_and_div_lt {q : ℕ} {G : Graph}
    (k : ↥(Finset.range (q * G.distinctVertices.length))) :
    0 < q ∧ k.val / q < G.distinctVertices.length := by
  have hk := Finset.mem_range.mp k.property
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  exact ⟨hq, (Nat.div_lt_iff_lt_mul hq).mpr (by simpa only [Nat.mul_comm] using hk)⟩

/-- `coloringVar q G p` lies in `Finset.range (q * G.distinctVertices.length)`. -/
theorem coloringVar_mem_range {q : ℕ} {G : Graph}
    (p : ↥(G.vertices.toFinset ×ˢ Finset.range q)) :
    coloringVar q G p.val ∈ Finset.range (q * G.distinctVertices.length) := by
  obtain ⟨hvG, hc⟩ := Finset.mem_product.mp p.property
  have hidx : G.distinctVertices.idxOf p.val.1 + 1 ≤ G.distinctVertices.length :=
    List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr (List.mem_toFinset.mp hvG))
  have := Finset.mem_range.mp hc
  simp only [Finset.mem_range, coloringVar]
  nlinarith

/-- Decoding a dense variable index `k < q * |V|` yields a vertex-colour pair in
`G.vertices.toFinset ×ˢ Finset.range q`. -/
private theorem coloringDomainEquiv_invFun_mem {q : ℕ} {G : Graph}
    (k : ↥(Finset.range (q * G.distinctVertices.length))) :
    (G.distinctVertices[k.val / q]'(coloringDomain_pos_and_div_lt k).2, k.val % q) ∈
      G.vertices.toFinset ×ˢ Finset.range q :=
  Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr (Graph.mem_distinctVertices.mp
        (List.getElem_mem (coloringDomain_pos_and_div_lt k).2)),
      Finset.mem_range.mpr (Nat.mod_lt k.val (coloringDomain_pos_and_div_lt k).1)⟩

/-- Left-inverse identity for `coloringDomainEquiv`. -/
private theorem coloringDomainEquiv_left_inv {q : ℕ} {G : Graph}
    (p : ↥(G.vertices.toFinset ×ˢ Finset.range q)) :
    (⟨(G.distinctVertices[coloringVar q G p.val / q]'(coloringDomain_pos_and_div_lt
        ⟨coloringVar q G p.val, coloringVar_mem_range p⟩).2,
        coloringVar q G p.val % q),
      coloringDomainEquiv_invFun_mem ⟨coloringVar q G p.val, coloringVar_mem_range p⟩⟩ :
      ↥(G.vertices.toFinset ×ˢ Finset.range q)) = p := by
  obtain ⟨hvG, hc⟩ := Finset.mem_product.mp p.property
  have hlt : p.val.2 < q := Finset.mem_range.mp hc
  refine Subtype.ext (Prod.ext ?_ (by simp [coloringVar, Nat.mod_eq_of_lt hlt]))
  simp [coloringVar, Nat.mul_add_div (Nat.zero_lt_of_lt hlt), Nat.div_eq_of_lt hlt,
    List.getElem_idxOf
      (List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr (List.mem_toFinset.mp hvG)))]

/-- Right-inverse identity for `coloringDomainEquiv`. -/
private theorem coloringDomainEquiv_right_inv {q : ℕ} {G : Graph}
    (k : ↥(Finset.range (q * G.distinctVertices.length))) :
    coloringVar q G
        (G.distinctVertices[k.val / q]'(coloringDomain_pos_and_div_lt k).2, k.val % q) = k.val := by
  rw [coloringVar,
    (Graph.nodup_distinctVertices G).idxOf_getElem _ (coloringDomain_pos_and_div_lt k).2]
  exact Nat.div_add_mod k.val q

/-- Variable-domain bijection `G.vertices.toFinset ×ˢ Finset.range q ≃ Finset.range (q * |V|)`. -/
private def coloringDomainEquiv (q : ℕ) (G : Graph) :
    ↥(G.vertices.toFinset ×ˢ Finset.range q) ≃ ↥(Finset.range (q * G.distinctVertices.length)) where
  toFun p := ⟨coloringVar q G p.val, coloringVar_mem_range p⟩
  invFun k :=
    ⟨(G.distinctVertices[k.val / q]'(coloringDomain_pos_and_div_lt k).2, k.val % q),
      coloringDomainEquiv_invFun_mem k⟩
  left_inv := coloringDomainEquiv_left_inv
  right_inv k := Subtype.ext (coloringDomainEquiv_right_inv k)

private theorem coloringVar_injOn (q : ℕ) (G : Graph) :
    Set.InjOn (coloringVar q G) {p | p ∈ (CNF.coloringCNF q G.vertices G.edges).vars} :=
  fun p₁ h₁ p₂ h₂ heq => congrArg Subtype.val ((coloringDomainEquiv q G).injective
    (a₁ := ⟨p₁, by simpa [Finset.mem_product] using CNF.mem_vars_coloringCNF.mp h₁⟩)
    (a₂ := ⟨p₂, by simpa [Finset.mem_product] using CNF.mem_vars_coloringCNF.mp h₂⟩)
    (Subtype.ext heq))

/-- The occurring variables of `G.toColoringCNF q` are precisely `Finset.range (q * |V|)`. -/
theorem vars_toColoringCNF (q : ℕ) (G : Graph) :
    (G.toColoringCNF q).vars.toFinset = Finset.range (q * G.distinctVertices.length) := by
  ext k
  rw [toColoringCNF, List.mem_toFinset, CNF.vars_relabel, List.mem_map]
  refine ⟨fun ⟨p, hp, h⟩ => h ▸ coloringVar_mem_range ⟨p, by
      simpa [Finset.mem_product] using CNF.mem_vars_coloringCNF.mp hp⟩, fun hk => ?_⟩
  let p := (coloringDomainEquiv q G).symm ⟨k, hk⟩
  exact ⟨p.val, CNF.mem_vars_coloringCNF.mpr (by
      simpa only [Finset.mem_product, List.mem_toFinset, Finset.mem_range] using p.property),
    coloringDomainEquiv_right_inv ⟨k, hk⟩⟩

/-- `G.toColoringCNF q` uses exactly `q * G.1.toFinset.card` variables. -/
@[simp]
theorem numVars_toColoringCNF (q : ℕ) (G : Graph) :
    (G.toColoringCNF q).numVars = q * G.vertices.toFinset.card := by
  rw [CNF.numVars, vars_toColoringCNF, Finset.card_range, Graph.length_distinctVertices]

theorem validDeclaredInput_toColoringCNF (q : ℕ) (G : Graph) :
    CNF.validDeclaredInput (max q 2) (q * G.distinctVertices.length) (G.toColoringCNF q) =
      true := by
  rw [CNF.validDeclaredInput_eq_true_iff, vars_toColoringCNF]
  exact ⟨fun _ hc => length_clause_toColoringCNF_le hc, Finset.Subset.rfl⟩

/-- Explicit bijection between satisfying assignments of `G.toColoringCNF q` on
`Finset.range (q * |V|)` and proper `q`-colourings of `G.induced`. -/
noncomputable def coloringCNFEquiv (q : ℕ) (G : Graph) :
    {σ : Finset.range (q * G.distinctVertices.length) → Bool //
      (G.toColoringCNF q).eval
        (fun k => if hk : k ∈ Finset.range (q * G.distinctVertices.length) then σ ⟨k, hk⟩
          else false) = true} ≃
      G.induced.Coloring (Fin q) :=
  let eAssign :
      {σ : Finset.range (q * G.distinctVertices.length) → Bool //
        (G.toColoringCNF q).eval
          (fun k => if hk : k ∈ Finset.range (q * G.distinctVertices.length) then σ ⟨k, hk⟩
            else false) = true} ≃
      {σ : G.vertices.toFinset ×ˢ Finset.range q → Bool //
        (CNF.coloringCNF q G.vertices G.edges).eval
          (fun p => if hp : p ∈ G.vertices.toFinset ×ˢ Finset.range q then σ ⟨p, hp⟩ else false) =
            true} :=
    { toFun := fun σ => ⟨fun p => σ.val (coloringDomainEquiv q G p), by
        have h := σ.property
        dsimp only [toColoringCNF] at h
        rw [CNF.eval_relabel] at h
        refine (CNF.eval_congr fun p hp => ?_).trans h
        have hp' : p ∈ G.vertices.toFinset ×ˢ Finset.range q := by
          obtain ⟨hv, hc⟩ := CNF.mem_vars_coloringCNF.mp hp
          exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hv, Finset.mem_range.mpr hc⟩
        have hmem : coloringVar q G p ∈ Finset.range (q * G.distinctVertices.length) :=
          (coloringDomainEquiv q G ⟨p, hp'⟩).property
        simp only [Function.comp_def, hp', ↓reduceDIte, hmem]
        rfl⟩
      invFun := fun σ => ⟨fun k => σ.val ((coloringDomainEquiv q G).symm k), by
        dsimp only [toColoringCNF]
        rw [CNF.eval_relabel]
        refine (CNF.eval_congr fun p hp => ?_).trans σ.property
        have hp' : p ∈ G.vertices.toFinset ×ˢ Finset.range q := by
          obtain ⟨hv, hc⟩ := CNF.mem_vars_coloringCNF.mp hp
          exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hv, Finset.mem_range.mpr hc⟩
        have hmem : coloringVar q G p ∈ Finset.range (q * G.distinctVertices.length) :=
          (coloringDomainEquiv q G ⟨p, hp'⟩).property
        simp only [Function.comp_def, hmem, ↓reduceDIte, hp']
        exact congrArg σ.val ((coloringDomainEquiv q G).symm_apply_apply ⟨p, hp'⟩)⟩
      left_inv := fun σ => Subtype.ext (funext fun k =>
        congrArg σ.val ((coloringDomainEquiv q G).apply_symm_apply k))
      right_inv := fun σ => Subtype.ext (funext fun p =>
        congrArg σ.val ((coloringDomainEquiv q G).symm_apply_apply p)) }
  eAssign.trans (CNF.coloringCNFEquiv (G := G.induced) fun _ _ =>
    Graph.induced_adj.trans Graph.toSimpleGraph_adj)

/-- Vertex `u` receives colour `c` under `G.coloringCNFEquiv q σ` iff `σ` sets the dense one-hot
variable `G.coloringVar q (u.val, c.val)` to `true`. -/
@[simp]
theorem coloringCNFEquiv_apply_eq_iff {q : ℕ} (G : Graph)
    (σ : {σ : Finset.range (q * G.distinctVertices.length) → Bool //
      (G.toColoringCNF q).eval
        (fun k => if hk : k ∈ Finset.range (q * G.distinctVertices.length) then σ ⟨k, hk⟩
          else false) = true})
    (u : {v : ℕ // v ∈ G.vertices}) (c : Fin q) :
    G.coloringCNFEquiv q σ u = c ↔
      σ.val ⟨coloringVar q G (u.val, c.val),
        coloringVar_mem_range
          ⟨(u.val, c.val),
            Finset.mem_product.mpr
              ⟨List.mem_toFinset.mpr u.property, Finset.mem_range.mpr c.isLt⟩⟩⟩ =
        true := by
  dsimp only [coloringCNFEquiv]
  exact CNF.coloringCNFEquiv_apply_eq_iff _ _ u c

/-- The inverse map of `G.coloringCNFEquiv q` sets dense variable `k` to `true` iff `C` assigns
vertex `G.distinctVertices[k.val / q]` colour `k.val % q`. -/
@[simp]
theorem coloringCNFEquiv_symm_apply_val {q : ℕ} (G : Graph)
    (C : G.induced.Coloring (Fin q))
    (k : ↥(Finset.range (q * G.distinctVertices.length))) :
    ((G.coloringCNFEquiv q).symm C).val k =
      decide (k.val % q =
        (C ⟨G.distinctVertices[k.val / q]'(coloringDomain_pos_and_div_lt k).2,
          Graph.mem_distinctVertices.mp
            (List.getElem_mem (coloringDomain_pos_and_div_lt k).2)⟩).val) := by
  dsimp only [coloringCNFEquiv]
  rw [Equiv.symm_trans_apply]
  exact CNF.coloringCNFEquiv_symm_apply_val _ C _

/-- **Exact model count of `G.toColoringCNF q`**: number of proper `q`-colourings of `G.induced`. -/
theorem modelCount_toColoringCNF (q : ℕ) (G : Graph) :
    (G.toColoringCNF q).modelCount = Nat.card (G.induced.Coloring (Fin q)) := by
  rw [toColoringCNF, CNF.modelCount_relabel_of_injOn _ (coloringVar_injOn q G)]
  exact CNF.modelCount_coloringCNF (G := G.induced) fun _ _ =>
    Graph.induced_adj.trans Graph.toSimpleGraph_adj

theorem modelCountOn_toColoringCNF (q : ℕ) (G : Graph) :
    (G.toColoringCNF q).modelCountOn (Finset.range (q * G.distinctVertices.length)) =
      Nat.card (G.induced.Coloring (Fin q)) := by
  rw [← vars_toColoringCNF, CNF.modelCountOn_vars, modelCount_toColoringCNF]

@[local fun_prop]
private theorem polyTime_coloringVar {α : Type} {encIn : α ↪ List Bool}
    {g : α → Graph} {v c : α → ℕ} (q : ℕ)
    (hg : ComputableInPolyTime g encIn encGraph) (hv : ComputableInPolyTime v encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => coloringVar q (g x) (v x, c x)) encIn encNat := by
  polytime [coloringVar]

/-- Constructing `G.toColoringCNF q` from `encGraph` is polynomial-time for every fixed `q`. -/
@[fun_prop]
theorem computableInPolyTime_toColoringCNF (q : ℕ) :
    ComputableInPolyTime (toColoringCNF q) encGraph encCNF := by
  have hE := computableInPolyTime_edgePairs
  have heq : toColoringCNF q = fun G =>
      (G.vertices.flatMap fun v =>
        ((List.range q).map fun c => (coloringVar q G (v, c), true)) ::
          (List.range q).flatMap fun c1 =>
            ((List.range q).filter fun c2 => decide (c2 ≠ c1)).map fun c2 =>
              [(coloringVar q G (v, c1), false), (coloringVar q G (v, c2), false)]) ++
      (CNF.edgePairs G.vertices G.edges).flatMap fun e =>
        (List.range q).map fun c =>
          [(coloringVar q G (e.1, c), false), (coloringVar q G (e.2, c), false)] := by
    funext G
    simp only [toColoringCNF, CNF.coloringCNF, CNF.relabel, Clause.relabel, CNF.exactlyOne,
      CNF.atLeastOne, CNF.atMostOne, List.map_append, List.map_flatMap, List.map_cons,
      List.map_nil, List.map_map, List.flatMap_map, Function.comp_def, Prod.map, id_eq,
      List.filter_map, List.singleton_append, ne_eq, Prod.mk.injEq, true_and]
  rw [heq]
  polytime

/-! ### 3. Perfect matchings (`n = O(|V| + |E|)`, width `3`) -/

/-- Exact-one wire lists for `G.edgeList`: for each distinct vertex `v ∈ G.distinctVertices`,
the positions `i < G.edgeList.length` of edges incident to `v`. -/
@[expose] def perfectMatchingWires (G : Graph) : List (List ℕ) :=
  G.distinctVertices.map fun v =>
    (List.range G.edgeList.length).filter fun i =>
      Graph.incident (G.edgeList.getD i (0, 0)) v

/-- Linear-size sequential exact-one De Morgan gate list and output wire for `G`. -/
@[expose] def perfectMatchingCircuit (G : Graph) : ExactOneCircuitResult :=
  seqExactlyOneAll G.edgeList.length G.perfectMatchingWires

/-- **Width-`3` CNF encoding of perfect matchings** via sequential exact-one De Morgan circuits
and Tseitin compilation: exact clause width `3` and `O(|V| + |E|)` variables and clauses. -/
@[expose] def toPerfectMatchingCNF (G : Graph) : CNF ℕ :=
  tseitinSatCNF [] G.edgeList.length G.perfectMatchingCircuit.gates
    G.perfectMatchingCircuit.outWire

/-- Every clause of `G.toPerfectMatchingCNF` has exact width `3`. -/
theorem length_clause_toPerfectMatchingCNF {G : Graph} {c : Clause ℕ}
    (hc : c ∈ G.toPerfectMatchingCNF) : c.length = 3 :=
  length_of_mem_tseitinSatCNF hc

/-- `G.edgeList` has at most `G.2.length` entries. -/
theorem length_edgeList_le (G : Graph) : G.edgeList.length ≤ G.edges.length :=
  List.eraseDupsBy_sublist.length_le.trans List.filter_sublist.length_le

/-- Every wire index in `G.perfectMatchingWires` is strictly below `G.edgeList.length`. -/
private theorem mem_perfectMatchingWires_lt (G : Graph) :
    ∀ ws ∈ G.perfectMatchingWires, ∀ w ∈ ws, w < G.edgeList.length := fun _ hws _ hw => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hws
  exact List.mem_range.mp (List.mem_filter.mp hw).1

/-- `G.perfectMatchingCircuit.gates` is well-formed (`IsCodeFrom`). -/
theorem isCodeFrom_perfectMatchingCircuit (G : Graph) :
    Program.IsCodeFrom signature G.edgeList.length 0 G.perfectMatchingCircuit.gates :=
  isCodeFrom_seqExactlyOneAll G.edgeList.length (mem_perfectMatchingWires_lt G)

/-- Output wire of `G.perfectMatchingCircuit` is strictly below `|E| + gates.length`. -/
theorem outWire_perfectMatchingCircuit_lt (G : Graph) :
    G.perfectMatchingCircuit.outWire < G.edgeList.length + G.perfectMatchingCircuit.gates.length :=
  outWire_seqExactlyOneAll_lt G.edgeList.length (mem_perfectMatchingWires_lt G)

/-- Total length of all vertex-incidence lists is at most `2 * G.edgeList.length`, since each
edge contributes to at most two vertex constraints. -/
theorem sum_length_perfectMatchingWires_le (G : Graph) :
    (G.perfectMatchingWires.map List.length).sum ≤ 2 * G.edgeList.length := by
  classical
  rw [← List.length_flatten, show G.perfectMatchingWires.flatten = G.perfectMatchingInstance.vars by
    simp [perfectMatchingWires, perfectMatchingInstance, CSP.vars, List.flatMap_map,
      List.flatten_eq_flatMap]]
  exact (CSP.length_vars_le_mul_numVars (Graph.count_vars_perfectMatchingInstance G)).trans
    ((Nat.mul_le_mul_left 2 (Finset.card_le_card fun _ hi => Finset.mem_range.mpr
      (mem_vars_perfectMatchingInstance.mp (List.mem_toFinset.mp hi)))).trans_eq
      (by rw [Finset.card_range]))

/-- Number of gates in `G.perfectMatchingCircuit` is `O(|V| + |E|)`. -/
theorem length_perfectMatchingCircuit_le (G : Graph) :
    G.perfectMatchingCircuit.gates.length ≤
      1 + 4 * G.vertices.toFinset.card + 6 * G.edgeList.length := by
  rw [perfectMatchingCircuit, length_seqExactlyOneAll]
  have hwlen : G.perfectMatchingWires.length = G.vertices.toFinset.card := by
    rw [perfectMatchingWires, List.length_map, Graph.length_distinctVertices]
  have hsum := sum_length_perfectMatchingWires_le G
  omega

/-- Number of clauses of `G.toPerfectMatchingCNF` is linear: `≤ 4 + 12 |V| + 18 |E|`. -/
theorem length_toPerfectMatchingCNF_le (G : Graph) :
    G.toPerfectMatchingCNF.length ≤
      4 + 12 * G.vertices.toFinset.card + 18 * G.edgeList.length := by
  have h := length_perfectMatchingCircuit_le G
  simp only [toPerfectMatchingCNF, length_tseitinSatCNF, List.length_nil]
  omega

theorem vars_toPerfectMatchingCNF_subset (G : Graph) :
    G.toPerfectMatchingCNF.vars.toFinset ⊆
      Finset.range (G.edgeList.length + G.perfectMatchingCircuit.gates.length) :=
  vars_tseitinSatCNF_subset (isCodeFrom_perfectMatchingCircuit G)
    (outWire_perfectMatchingCircuit_lt G)
    (by simp [perfectMatchingCircuit, length_seqExactlyOneAll])

/-- Variable count of `G.toPerfectMatchingCNF` is linear: `≤ 1 + 4 |V| + 7 |E|`. -/
theorem numVars_toPerfectMatchingCNF_le (G : Graph) :
    G.toPerfectMatchingCNF.numVars ≤
      1 + 4 * G.vertices.toFinset.card + 7 * G.edgeList.length := by
  have h1 := (Finset.card_le_card (vars_toPerfectMatchingCNF_subset G)).trans_eq
    (Finset.card_range _)
  have h2 := length_perfectMatchingCircuit_le G
  rw [CNF.numVars]
  omega

/-- Variable count of `G.toPerfectMatchingCNF` in terms of `(encGraph G).length`. -/
theorem numVars_toPerfectMatchingCNF_le_enc (G : Graph) :
    G.toPerfectMatchingCNF.numVars ≤ 7 * (encGraph G).length + 1 := by
  have := numVars_toPerfectMatchingCNF_le G
  have := G.vertices.toFinset_card_le
  have := length_edgeList_le G
  have := Graph.length_vertices_add_length_edges_le_encGraph G
  omega

private theorem evalOutput_perfectMatchingCircuit_iff (G : Graph)
    (x : Fin G.edgeList.length → Bool) :
    evalOutput (List.ofFn x) G.perfectMatchingCircuit.gates G.perfectMatchingCircuit.outWire =
        true ↔
      ∀ v ∈ G.vertices, ∃! i, ∃ hi : i < G.edgeList.length,
        Graph.incident (G.edgeList.getD i (0, 0)) v = true ∧ x ⟨i, hi⟩ = true := by
  have hev := evalOutput_seqExactlyOneAll (x := List.ofFn x) (wss := G.perfectMatchingWires)
    (by simpa only [List.length_ofFn] using mem_perfectMatchingWires_lt G)
  rw [perfectMatchingCircuit, show evalOutput (List.ofFn x) _ _ = _ from by
    simpa only [List.length_ofFn] using hev]
  simp only [List.all_eq_true, perfectMatchingWires, List.mem_map, Graph.mem_distinctVertices,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, decide_eq_true_eq,
    List.countP_eq_length_filter, List.filter_filter, List.length_filter_range_eq_one_iff]
  exact forall₂_congr fun _ _ => existsUnique_congr fun _ =>
    ⟨fun ⟨hi, hp⟩ => ⟨hi, by simpa only [Bool.and_eq_true, List.getD_ofFn_of_lt x hi false,
        and_comm] using hp⟩,
     fun ⟨hi, hinc, hx⟩ => ⟨hi, by simp only [Bool.and_eq_true, List.getD_ofFn_of_lt x hi false,
        hx, hinc, and_self]⟩⟩

/-- Any input assignment accepted by `G.perfectMatchingCircuit` induces a valid exact-one edge
position subset of `G.edgeList`. -/
private theorem perfectMatchingCircuit_to_positions (G : Graph)
    (x : Fin G.edgeList.length → Bool)
    (hx : evalOutput (List.ofFn x) G.perfectMatchingCircuit.gates
      G.perfectMatchingCircuit.outWire = true) :
    let S := (Finset.univ.filter fun i : Fin G.edgeList.length => x i = true).map
      ⟨Fin.val, Fin.val_injective⟩
    (∀ i ∈ S, i < G.edgeList.length) ∧
      ∀ v ∈ G.vertices, ∃! i, i < G.edgeList.length ∧
        Graph.incident (G.edgeList.getD i (0, 0)) v = true ∧ i ∈ S := by
  refine ⟨fun _ hi => let ⟨j, _, hj⟩ := Finset.mem_map.mp hi; hj ▸ j.isLt, fun v hv => ?_⟩
  refine (existsUnique_congr fun i => ?_).mp
    ((evalOutput_perfectMatchingCircuit_iff G x).mp hx v hv)
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨hi, hinc, hxi⟩ => ⟨hi, hinc, ⟨⟨i, hi⟩, hxi, rfl⟩⟩,
    fun ⟨hi, hinc, ⟨j, hj, hji⟩⟩ => ⟨hi, hinc, by subst hji; exact hj⟩⟩

/-- Any exact-one edge-position subset induces an accepting bitstring for
`G.perfectMatchingCircuit`. -/
private theorem perfectMatchingCircuit_of_positions (G : Graph) (S : Finset ℕ)
    (hS : ∀ v ∈ G.vertices, ∃! i, i < G.edgeList.length ∧
      Graph.incident (G.edgeList.getD i (0, 0)) v = true ∧ i ∈ S) :
    evalOutput (List.ofFn fun i : Fin G.edgeList.length => decide (i.val ∈ S))
      G.perfectMatchingCircuit.gates G.perfectMatchingCircuit.outWire = true :=
  (evalOutput_perfectMatchingCircuit_iff G _).mpr fun v hv =>
    (existsUnique_congr fun _ => by simp only [decide_eq_true_eq, exists_prop]).mp (hS v hv)

/-- Explicit bijection between declared-range models of `G.toPerfectMatchingCNF` and perfect
matchings of `G.induced`. -/
noncomputable def perfectMatchingCNFEquiv (G : Graph) :
    {σ : Finset.range (G.edgeList.length + G.perfectMatchingCircuit.gates.length) → Bool //
      G.toPerfectMatchingCNF.eval
        (fun w =>
          if hw : w ∈ Finset.range (G.edgeList.length + G.perfectMatchingCircuit.gates.length) then
            σ ⟨w, hw⟩
          else false) = true} ≃
      {M : G.induced.Subgraph // M.IsPerfectMatching} :=
  let e1 :=
    (tseitinSatAssignmentEquiv (isCodeFrom_perfectMatchingCircuit G)
      (outWire_perfectMatchingCircuit_lt G)).symm
  let e2 : {x : Fin G.edgeList.length → Bool //
        evalOutput (List.ofFn x) G.perfectMatchingCircuit.gates
          G.perfectMatchingCircuit.outWire = true} ≃
      {S : Finset ℕ // (∀ i ∈ S, i < G.edgeList.length) ∧
        ∀ v ∈ G.vertices, ∃! i, i < G.edgeList.length ∧
          Graph.incident (G.edgeList.getD i (0, 0)) v = true ∧ i ∈ S} :=
    { toFun := fun x =>
        ⟨(Finset.univ.filter fun i : Fin G.edgeList.length => x.val i = true).map
            ⟨Fin.val, Fin.val_injective⟩,
          perfectMatchingCircuit_to_positions G x.val x.property⟩
      invFun := fun S =>
        ⟨fun i => decide (i.val ∈ S.val),
          perfectMatchingCircuit_of_positions G S.val S.property.2⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (funext fun i => by cases hxi : x i <;> simp [hxi])
      right_inv := fun ⟨S, hS1, _⟩ => by
        refine Subtype.ext (Finset.ext fun i => ?_)
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, hj, h⟩ => h ▸ decide_eq_true_eq.mp hj,
          fun hi => ⟨⟨i, hS1 i hi⟩, decide_eq_true hi, rfl⟩⟩ }
  e1.trans (e2.trans (Graph.perfectMatchingPositionsEquiv G).symm)

/-- Two vertices are adjacent in the perfect matching `(G.perfectMatchingCNFEquiv σ).val` iff
they are adjacent in `G.induced` and some position `i < G.edgeList.length` representing `{u, w}`
is assigned `true` by `σ`. -/
@[simp]
theorem perfectMatchingCNFEquiv_apply_adj (G : Graph)
    (σ : {σ : Finset.range (G.edgeList.length + G.perfectMatchingCircuit.gates.length) → Bool //
      G.toPerfectMatchingCNF.eval
        (fun w =>
          if hw : w ∈ Finset.range (G.edgeList.length + G.perfectMatchingCircuit.gates.length) then
            σ ⟨w, hw⟩
          else false) = true})
    (u w : {v : ℕ // v ∈ G.vertices}) :
    (G.perfectMatchingCNFEquiv σ).val.Adj u w ↔
      G.induced.Adj u w ∧
        ∃ (i : ℕ) (hi : i < G.edgeList.length),
          (G.edgeList.getD i (0, 0) = (u.val, w.val) ∨
            G.edgeList.getD i (0, 0) = (w.val, u.val)) ∧
          σ.val
            ⟨i, Finset.mem_range.mpr (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩ = true := by
  rw [show (G.perfectMatchingCNFEquiv σ).val = ofPositions G _ from
    Graph.perfectMatchingPositionsEquiv_symm_apply_val G _]
  simp only [ofPositions, Equiv.toFun_as_coe, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨hadj, _, ⟨j, hj, rfl⟩, he⟩ => ⟨hadj, j.val, j.isLt, he,
      (tseitinSatAssignmentEquiv_symm_apply _ _ σ j).symm.trans hj⟩,
    fun ⟨hadj, i, hi, he, h⟩ => ⟨hadj, i,
      ⟨⟨i, hi⟩, (tseitinSatAssignmentEquiv_symm_apply _ _ σ ⟨i, hi⟩).trans h, rfl⟩, he⟩⟩

/-- On an edge-position variable `i < G.edgeList.length`, the inverse map
`(G.perfectMatchingCNFEquiv.symm M).val` equals `true` iff the `i`-th edge of `G.edgeList` belongs
to `M`. -/
@[simp]
theorem perfectMatchingCNFEquiv_symm_apply_lt (G : Graph)
    (M : {M : G.induced.Subgraph // M.IsPerfectMatching})
    {i : ℕ} (hi : i < G.edgeList.length) :
    ((G.perfectMatchingCNFEquiv).symm M).val
        ⟨i, Finset.mem_range.mpr (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩ = true ↔
      Graph.AdjNat M.val (G.edgeList.getD i (0, 0)).1 (G.edgeList.getD i (0, 0)).2 := by
  rw [show ((G.perfectMatchingCNFEquiv).symm M).val
        ⟨i, Finset.mem_range.mpr (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩ =
      (tseitinSatAssignmentEquiv (isCodeFrom_perfectMatchingCircuit G)
        (outWire_perfectMatchingCircuit_lt G)
        ⟨fun j : Fin G.edgeList.length => decide (j.val ∈ (G.perfectMatchingPositionsEquiv M).val),
          perfectMatchingCircuit_of_positions G _
            (G.perfectMatchingPositionsEquiv M).property.2⟩).val
        ⟨(⟨i, hi⟩ : Fin G.edgeList.length).val,
          Finset.mem_range.mpr (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩ from rfl,
    tseitinSatAssignmentEquiv_apply_input]
  simp only [Graph.perfectMatchingPositionsEquiv_apply_val, decide_eq_true_eq, Graph.mem_positions,
    hi, true_and]

/-- **Exact model count of `G.toPerfectMatchingCNF` on `Finset.range (|E| + gates)`**:
equals the number of perfect matchings of `G.induced`. -/
theorem modelCountOn_toPerfectMatchingCNF (G : Graph) :
    G.toPerfectMatchingCNF.modelCountOn
        (Finset.range (G.edgeList.length + G.perfectMatchingCircuit.gates.length)) =
      Nat.card {M : G.induced.Subgraph // M.IsPerfectMatching} := by
  classical
  rw [CNF.modelCountOn, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]).trans (perfectMatchingCNFEquiv G))

/-- **Exact model count of `G.toPerfectMatchingCNF`** (`modelCount`), preserving the number of
perfect matchings up to unused free wires (and exact equality when every wire occurs). -/
theorem modelCount_toPerfectMatchingCNF_mul (G : Graph) :
    2 ^ ((G.edgeList.length + G.perfectMatchingCircuit.gates.length) -
        G.toPerfectMatchingCNF.numVars) *
      G.toPerfectMatchingCNF.modelCount =
      Nat.card {M : G.induced.Subgraph // M.IsPerfectMatching} := by
  rw [← Finset.card_range (G.edgeList.length + G.perfectMatchingCircuit.gates.length),
    ← CNF.modelCountOn_eq_mul_modelCount _ _ (vars_toPerfectMatchingCNF_subset G)]
  exact modelCountOn_toPerfectMatchingCNF G

theorem validDeclaredInput_toPerfectMatchingCNF (G : Graph) :
    CNF.validDeclaredInput 3
        (G.edgeList.length + G.perfectMatchingCircuit.gates.length) G.toPerfectMatchingCNF =
      true :=
  CNF.validDeclaredInput_eq_true_iff.mpr
    ⟨fun _ hc => (length_clause_toPerfectMatchingCNF hc).le, vars_toPerfectMatchingCNF_subset G⟩

/-! ### Polynomial-time certificate for `Graph.toPerfectMatchingCNF` -/

private def seqStepClosed (nw s1 s2 : ℕ) (ws : List ℕ) : List (Op × List ℕ) :=
  ws.zipIdx.flatMap fun p =>
    let nw' := nw + 3 * p.2
    let a1 := if p.2 = 0 then s1 else nw' - 1
    let a2 := if p.2 = 0 then s2 else nw' - 2
    [(.and, [a1, p.1]), (.or, [a2, nw']), (.or, [a1, p.1])]

private theorem seqExactlyOneStep_eq_zipIdx (nextWire seen1 seen2 : ℕ) (ws : List ℕ) :
    (seqExactlyOneStep nextWire seen1 seen2 ws).gates = seqStepClosed nextWire seen1 seen2 ws ∧
    (seqExactlyOneStep nextWire seen1 seen2 ws).seen1Wire =
      (if ws.length = 0 then seen1 else nextWire + 3 * ws.length - 1) ∧
    (seqExactlyOneStep nextWire seen1 seen2 ws).seen2Wire =
      (if ws.length = 0 then seen2 else nextWire + 3 * ws.length - 2) := by
  induction ws generalizing nextWire seen1 seen2 with
  | nil => simp [seqExactlyOneStep, seqStepClosed]
  | cons w ws ih =>
    obtain ⟨hg, h1, h2⟩ := ih (nextWire + 3) (nextWire + 2) (nextWire + 1)
    refine ⟨?_,
      h1.trans (by cases ws with | nil => simp | cons _ _ => simp; omega),
      h2.trans (by cases ws with | nil => simp | cons _ _ => simp; omega)⟩
    rw [seqExactlyOneStep]
    dsimp only
    rw [hg, seqStepClosed, seqStepClosed, List.zipIdx_cons', List.flatMap_cons, List.flatMap_map]
    dsimp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte]
    exact congrArg _ (List.flatMap_congr fun ⟨_, j⟩ _ => by
      cases j <;> simp [show ∀ k, nextWire + 3 * (k + 1) = nextWire + 3 + 3 * k by omega,
        show nextWire + 3 - 1 = nextWire + 2 by omega,
        show nextWire + 3 - 2 = nextWire + 1 by omega])

private theorem seqExactlyOneFold_eq_zipIdx (n base acc : ℕ) (wss : List (List ℕ)) :
    (seqExactlyOneFold n base acc wss).gates =
      wss.zipIdx.flatMap (fun p =>
        let take := wss.take p.2
        let curBase := base + (3 * take.flatten.length + 4 * take.length)
        let curAcc := if p.2 = 0 then acc else n + curBase - 1
        let cl := seqExactlyOneClause n curBase p.1
        cl.gates ++ [(.and, [curAcc, cl.outWire])]) ∧
      (seqExactlyOneFold n base acc wss).outWire =
        if wss.length = 0 then acc
        else n + base + (3 * wss.flatten.length + 4 * wss.length) - 1 := by
  induction wss generalizing base acc with
  | nil => simp [seqExactlyOneFold]
  | cons ws wss ih =>
    let cl := seqExactlyOneClause n base ws
    let nextAcc := n + base + cl.gates.length
    have hlen : cl.gates.length = 3 * ws.length + 3 := length_seqExactlyOneClause n base ws
    obtain ⟨ih1, ih2⟩ := ih (base + cl.gates.length + 1) nextAcc
    refine ⟨?_, ih2.trans (by cases wss with
      | nil => simp [nextAcc, hlen]
      | cons _ _ => simp [nextAcc, hlen]; omega)⟩
    rw [seqExactlyOneFold]
    dsimp only
    rw [ih1, List.zipIdx_cons', List.flatMap_cons, List.flatMap_map]
    dsimp only [List.take_zero, List.flatten_nil, List.length_nil, Nat.mul_zero, Nat.add_zero,
      ↓reduceIte, cl]
    refine congrArg _ (List.flatMap_congr fun ⟨_, j⟩ _ => ?_)
    have hbase : base + (3 * ((ws :: wss).take (j + 1)).flatten.length +
        4 * ((ws :: wss).take (j + 1)).length) =
        base + cl.gates.length + 1 +
          (3 * (wss.take j).flatten.length + 4 * (wss.take j).length) := by
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.length_cons]
      omega
    dsimp only [Prod.map, id_eq]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hbase]
    cases j with
    | zero => simp [hlen, show nextAcc = n + (base + (3 * ws.length + 3) + 1) - 1 by omega]
    | succ _ => simp [hlen]

private theorem gateClauses_eq_ite (w : ℕ) (gate : Op × List ℕ) :
    gateClauses w gate =
      let a := gate.2.getD 0 0
      let b := gate.2.getD 1 0
      if gate.1 = .const false then
        [[(w, false), (w, false), (w, false)],
         [(w, false), (w, false), (w, false)],
         [(w, false), (w, false), (w, false)]]
      else if gate.1 = .const true then
        [[(w, true), (w, true), (w, true)],
         [(w, true), (w, true), (w, true)],
         [(w, true), (w, true), (w, true)]]
      else if gate.1 = .not then
        [[(w, true), (a, true), (a, true)],
         [(w, false), (a, false), (a, false)],
         [(w, true), (a, true), (a, true)]]
      else if gate.1 = .and then
        [[(w, false), (a, true), (a, true)],
         [(w, false), (b, true), (b, true)],
         [(w, true), (a, false), (b, false)]]
      else
        [[(w, true), (a, false), (a, false)],
         [(w, true), (b, false), (b, false)],
         [(w, false), (a, true), (b, true)]] := by
  rcases gate with ⟨op, _⟩
  cases op with
  | const v => cases v <;> rfl
  | _ => rfl

private theorem tseitinCNF_eq_zipIdx (n : ℕ) (gates : List (Op × List ℕ)) :
    tseitinCNF n gates = gates.zipIdx.flatMap fun p => gateClauses (n + p.2) p.1 := by
  have hz : gates.zipIdx = (List.finRange gates.length).map fun i : Fin gates.length =>
      (gates[i], i.val) :=
    List.ext_getElem (by simp) fun i h1 _ => by simp [List.getElem_zipIdx]
  rw [tseitinCNF, hz, List.flatMap_map]

@[local fun_prop]
private theorem polyTime_perfectMatchingWires :
    ComputableInPolyTime perfectMatchingWires encGraph (encList (encList encUnary)) := by
  have hE := computableInPolyTime_edgeList
  unfold perfectMatchingWires Graph.incident
  fun_prop

@[local fun_prop]
private theorem polyTime_seqStepClosed {α : Type} {encIn : α ↪ List Bool}
    {nw s1 s2 : α → ℕ} {ws : α → List ℕ}
    (hnw : ComputableInPolyTime nw encIn encUnary)
    (hs1 : ComputableInPolyTime s1 encIn encUnary)
    (hs2 : ComputableInPolyTime s2 encIn encUnary)
    (hws : ComputableInPolyTime ws encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => seqStepClosed (nw x) (s1 x) (s2 x) (ws x))
      encIn (encList encGate) := by
  polytime [seqStepClosed]

@[local fun_prop]
private theorem polyTime_seqExactlyOneClause {α : Type} {encIn : α ↪ List Bool}
    {n b : α → ℕ} {ws : α → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hws : ComputableInPolyTime ws encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => (seqExactlyOneClause (n x) (b x) (ws x)).gates)
      encIn (encList encGate) := by
  refine ComputableInPolyTime.of_enc_eq (encMid := encList encGate) (f := fun x =>
    let nb := n x + b x
    let nw := nb + 1 + 3 * (ws x).length
    let s1 := if (ws x).length = 0 then nb else nw - 1
    let s2 := if (ws x).length = 0 then nb else nw - 2
    ([(.const false, [])] ++ seqStepClosed (nb + 1) nb nb (ws x)) ++
      [(.not, [s2]), (.and, [s1, nw])]) (by polytime) fun x =>
    congrArg (encList encGate) ?_
  have hs := seqExactlyOneStep_eq_zipIdx (n x + b x + 1) (n x + b x) (n x + b x) (ws x)
  rw [seqExactlyOneClause]
  dsimp only
  rw [length_seqExactlyOneStep, hs.1, hs.2.1, hs.2.2]

@[local fun_prop]
private theorem polyTime_perfectMatchingGates :
    ComputableInPolyTime (fun G : Graph => G.perfectMatchingCircuit.gates)
      encGraph (encList encGate) := by
  have hE := computableInPolyTime_edgeList
  exact ComputableInPolyTime.of_enc_eq (encMid := encList encGate)
    (f := fun G : Graph => (Op.const true, ([] : List ℕ)) ::
      (G.perfectMatchingWires.zipIdx.flatMap fun p =>
        let curBase := 1 + (3 * (G.perfectMatchingWires.take p.2).flatten.length +
          4 * (G.perfectMatchingWires.take p.2).length)
        (seqExactlyOneClause G.edgeList.length curBase p.1).gates ++
          [(.and, [if p.2 = 0 then G.edgeList.length else G.edgeList.length + curBase - 1,
            G.edgeList.length + curBase + 3 * p.1.length + 2])]))
    ((const (Op.const true, ([] : List ℕ))).cons' (flatMapWithInput (by polytime) (by polytime)))
    fun G => congrArg (encList encGate) (by
      simp only [perfectMatchingCircuit, seqExactlyOneAll, outWire_seqExactlyOneClause,
        (seqExactlyOneFold_eq_zipIdx G.edgeList.length 1 G.edgeList.length
          G.perfectMatchingWires).1])

private theorem polyTime_perfectMatchingOutWire :
    ComputableInPolyTime (fun G : Graph => G.perfectMatchingCircuit.outWire)
      encGraph encUnary := by
  have hE := computableInPolyTime_edgeList
  have hfl : ComputableInPolyTime (fun G : Graph => G.perfectMatchingWires.flatten.length)
      encGraph encUnary := by fun_prop
  exact ComputableInPolyTime.of_enc_eq (encMid := encUnary) (f := fun G : Graph =>
    if G.perfectMatchingWires.length = 0 then G.edgeList.length
    else G.edgeList.length + 1 +
      (3 * G.perfectMatchingWires.flatten.length + 4 * G.perfectMatchingWires.length) - 1)
    (by polytime) fun G => by
      simp only [perfectMatchingCircuit, seqExactlyOneAll,
        (seqExactlyOneFold_eq_zipIdx G.edgeList.length 1 G.edgeList.length
          G.perfectMatchingWires).2]

@[local fun_prop]
private theorem polyTime_gateClauses {α : Type} {encIn : α ↪ List Bool}
    {w : α → ℕ} {g : α → Op × List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hg : ComputableInPolyTime g encIn encGate) :
    ComputableInPolyTime (fun x => gateClauses (w x) (g x)) encIn (encList (encClause encNat)) := by
  have hw' : ComputableInPolyTime w encIn encNat := unary_to_binary.comp hw
  have hg0 : ComputableInPolyTime (fun x => (g x).2.getD 0 0) encIn encNat := by polytime
  have hg1 : ComputableInPolyTime (fun x => (g x).2.getD 1 0) encIn encNat := by polytime
  simp only [gateClauses_eq_ite]
  polytime

/-- Constructing `G.toPerfectMatchingCNF` from `encGraph` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toPerfectMatchingCNF :
    ComputableInPolyTime toPerfectMatchingCNF encGraph encCNF := by
  have hE := computableInPolyTime_edgeList
  have hOut := polyTime_perfectMatchingOutWire
  exact ComputableInPolyTime.of_enc_eq (encMid := encCNF)
    (f := fun G : Graph =>
      let lit := (G.perfectMatchingCircuit.outWire, true)
      [lit, lit, lit] :: G.perfectMatchingCircuit.gates.zipIdx.flatMap fun p =>
        gateClauses (G.edgeList.length + p.2) p.1)
    (by polytime) fun G =>
      congrArg encCNF (by
        simp only [toPerfectMatchingCNF, tseitinSatCNF, unitClause, tseitinCNF_eq_zipIdx,
          List.mapIdx_nil, List.singleton_append])

end Cslib.Complexity.Graph
