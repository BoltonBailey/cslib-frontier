/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import CslibFrontier.Logics.Propositional.CNF.NotAllEqual
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# CNF counting encodings for independent sets, vertex colourings, and set splitting

Executable CNF encodings with explicit assignment bijections (`Equiv`), exact model counts, and
clause/variable parameter bounds for three combinatorial counting problems:

1. **Independent sets** (`indepSetCNF`, parameter `n = |V|`, width `2`): one variable per declared
   vertex, a width-2 tautology per vertex so every declared vertex occurs, and `¬x_u ∨ ¬x_v` per
   edge. Bijects satisfying assignments with independent vertex sets (`indepSetCNFEquiv`).
2. **Proper `q`-colourings** (`coloringCNF`, parameter `n = q * |V|`, width `≤ max q 2`): one-hot
   colour indicators `CNF.exactlyOne` per vertex and pairwise conflict clauses `¬x_{u,c} ∨ ¬x_{v,c}`
   per edge and colour `c < q`. Bijects satisfying assignments with `SimpleGraph.Coloring (Fin q)`
   (`coloringCNFEquiv`).
3. **Ordered `k`-set splitting** (`setSplittingCNF`, parameter `n = |U|`, width `≤ k`): positive
   and negative clauses per subset (`CNF.evalNAE`). Bijects satisfying assignments with ordered
   splitting bipartitions `(A, B)` (`setSplittingCNFEquiv`).

## Main definitions

* `Cslib.Logic.PL.CNF.indepSetCNF`, `Cslib.Logic.PL.CNF.indepSetCNFEquiv`.
* `Cslib.Logic.PL.CNF.coloringCNF`, `Cslib.Logic.PL.CNF.coloringCNFEquiv`.
* `Cslib.Logic.PL.CNF.setSplittingCNF`, `Cslib.Logic.PL.CNF.setSplittingCNFEquiv`.

## References

* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
* [L. Valiant, *The complexity of computing the permanent*][Valiant1979]
-/

public section

namespace Cslib.Logic.PL.CNF

variable {V : Type*}

/-! ### Graph adjacency helper from vertex and edge lists -/

/-- Edges between distinct declared vertices of `vs`. -/
@[expose] def edgePairs [DecidableEq V] (vs : List V) (es : List (V × V)) : List (V × V) :=
  es.filter fun e => decide (e.1 ∈ vs ∧ e.2 ∈ vs ∧ e.1 ≠ e.2)

@[local simp]
private theorem mem_edgePairs [DecidableEq V] {vs : List V} {es : List (V × V)} {e : V × V} :
    e ∈ edgePairs vs es ↔ e ∈ es ∧ e.1 ∈ vs ∧ e.2 ∈ vs ∧ e.1 ≠ e.2 := by
  simp only [edgePairs, List.mem_filter, decide_eq_true_eq]

@[local simp]
private theorem eq_false_or_eq_false_iff (a b : Bool) :
    (a = false ∨ b = false) ↔ (a = true → b = false) := by
  cases a <;> cases b <;> decide

private theorem modelCountOn_eq_card_of_equiv {α β : Type*} [DecidableEq α] {φ : CNF α}
    {U : Finset α}
    (e : {σ : U → Bool // φ.eval (fun v => if hv : v ∈ U then σ ⟨v, hv⟩ else false) = true} ≃ β) :
    φ.modelCountOn U = Nat.card β := by
  rw [modelCountOn, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun _ => by simp).trans e)

private theorem modelCount_eq_card_of_equiv {α β : Type*} [DecidableEq α] {φ : CNF α}
    {U : Finset α} (hU : φ.vars.toFinset = U)
    (e : {σ : U → Bool // φ.eval (fun v => if hv : v ∈ U then σ ⟨v, hv⟩ else false) = true} ≃ β) :
    φ.modelCount = Nat.card β :=
  (modelCountOn_vars φ).symm.trans (hU ▸ modelCountOn_eq_card_of_equiv e)

/-! ### 1. Independent sets (`n = |V|`, width `2`) -/

/-- **CNF encoding of independent sets**: one variable per vertex `v ∈ vs`, tautology
`[(v, true), (v, false)]` so all declared vertices occur, and `[(e.1, false), (e.2, false)]` for
every declared edge `e ∈ es`. Every clause has width `2`. -/
@[expose] def indepSetCNF [DecidableEq V] (vs : List V) (es : List (V × V)) : CNF V :=
  (vs.map fun v => [(v, true), (v, false)]) ++
    ((edgePairs vs es).map fun e => [(e.1, false), (e.2, false)])

/-- Every clause of `indepSetCNF vs es` has length `2`. -/
theorem length_clause_indepSetCNF [DecidableEq V] {vs : List V} {es : List (V × V)} {c : Clause V}
    (hc : c ∈ indepSetCNF vs es) : c.length = 2 := by
  simp only [indepSetCNF, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩ <;> rfl

/-- The occurring variables of `indepSetCNF vs es` are precisely the vertices in `vs`. -/
@[simp]
theorem mem_vars_indepSetCNF [DecidableEq V] {vs : List V} {es : List (V × V)} {v : V} :
    v ∈ (indepSetCNF vs es).vars ↔ v ∈ vs := by
  simp only [CNF.mem_vars, indepSetCNF, List.mem_append, List.mem_map, mem_edgePairs]
  refine ⟨?_, fun hv => ⟨_, Or.inl ⟨v, hv, rfl⟩, true, List.mem_cons_self⟩⟩
  rintro ⟨_, ⟨_, _, rfl⟩ | ⟨_, ⟨-, _, _, -⟩, rfl⟩, _, hl⟩ <;>
    rcases List.mem_pair.mp hl with h | h <;> cases h <;> assumption

/-- `indepSetCNF vs es` has at most `vs.toFinset.card` variables (equality holds always). -/
@[simp]
theorem numVars_indepSetCNF [DecidableEq V] (vs : List V) (es : List (V × V)) :
    (indepSetCNF vs es).numVars = vs.toFinset.card :=
  congrArg Finset.card (Finset.ext fun _ => by simp)

/-- Evaluation of `indepSetCNF vs es` under `σ`: no declared edge has both endpoints `true`. -/
theorem eval_indepSetCNF [DecidableEq V] (vs : List V) (es : List (V × V)) (σ : V → Bool) :
    (indepSetCNF vs es).eval σ = true ↔
      ∀ e ∈ es, e.1 ∈ vs → e.2 ∈ vs → e.1 ≠ e.2 → σ e.1 = true → σ e.2 = true → False := by
  have htaut (v : V) : Clause.eval σ [(v, true), (v, false)] = true :=
    (by decide : ∀ b : Bool, ((b == true) || ((b == false) || false)) = true) (σ v)
  have hpair (a b : V) :
      Clause.eval σ [(a, false), (b, false)] = true ↔ (σ a = true → σ b = true → False) :=
    (by decide : ∀ x y : Bool, ((x == false) || ((y == false) || false)) = true ↔
      (x = true → y = true → False)) (σ a) (σ b)
  simp only [indepSetCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff, htaut,
    implies_true, true_and, mem_edgePairs, hpair, and_imp]

/-- **Assignment bijection for `indepSetCNF`**: given a simple graph `G` on vertex subtype
`{v // v ∈ vs}` whose adjacency matches `es`, satisfying assignments on `vs.toFinset` biject with
independent sets of `G`. -/
def indepSetCNFEquiv [DecidableEq V] {vs : List V} {es : List (V × V)}
    {G : SimpleGraph {v : V // v ∈ vs}}
    (hG : ∀ (u w : {v : V // v ∈ vs}), G.Adj u w ↔
      u.val ≠ w.val ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es)) :
    {σ : vs.toFinset → Bool //
      (indepSetCNF vs es).eval (fun v => if hv : v ∈ vs.toFinset then σ ⟨v, hv⟩ else false) =
        true} ≃
      {S : Finset {v : V // v ∈ vs} // G.IsIndepSet (S : Set {v : V // v ∈ vs})} where
  toFun σ :=
    ⟨Finset.univ.filter fun u => σ.val ⟨u.val, List.mem_toFinset.mpr u.property⟩ = true, by
      intro u hu w hw hne hadj
      rw [Finset.coe_filter, Set.mem_ofPred_eq] at hu hw
      obtain ⟨-, h1 | h2⟩ := (hG u w).mp hadj
      · exact ((eval_indepSetCNF vs es _).mp σ.property (u.val, w.val) h1 u.property w.property
          (fun h => hne (Subtype.ext h)))
          (by simpa [List.mem_toFinset.mpr u.property] using hu.2)
          (by simpa [List.mem_toFinset.mpr w.property] using hw.2)
      · exact ((eval_indepSetCNF vs es _).mp σ.property (w.val, u.val) h2 w.property u.property
          (fun h => hne (Subtype.ext h.symm)))
          (by simpa [List.mem_toFinset.mpr w.property] using hw.2)
          (by simpa [List.mem_toFinset.mpr u.property] using hu.2)⟩
  invFun S :=
    ⟨fun v => decide (⟨v.val, List.mem_toFinset.mp v.property⟩ ∈ S.val), by
      rw [eval_indepSetCNF]
      intro e he h1 h2 hne hs1 hs2
      have hm1 : e.1 ∈ vs.toFinset := List.mem_toFinset.mpr h1
      have hm2 : e.2 ∈ vs.toFinset := List.mem_toFinset.mpr h2
      simp only [hm1, ↓reduceDIte, decide_eq_true_eq] at hs1
      simp only [hm2, ↓reduceDIte, decide_eq_true_eq] at hs2
      have hadj : G.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ := (hG _ _).mpr ⟨hne, Or.inl he⟩
      exact S.property hs1 hs2 (fun h => hne (congrArg Subtype.val h)) hadj⟩
  left_inv σ := by
    obtain ⟨σ, hσ⟩ := σ
    ext v
    have hmv := List.mem_toFinset.mp v.property
    simp
  right_inv S := by
    obtain ⟨S, hS⟩ := S
    ext v
    simp

/-- A vertex belongs to the independent set `indepSetCNFEquiv hG σ` iff `σ` assigns it `true`. -/
@[simp]
theorem mem_indepSetCNFEquiv_val [DecidableEq V] {vs : List V} {es : List (V × V)}
    {G : SimpleGraph {v : V // v ∈ vs}}
    (hG : ∀ (u w : {v : V // v ∈ vs}), G.Adj u w ↔
      u.val ≠ w.val ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es))
    (σ : {σ : vs.toFinset → Bool //
      (indepSetCNF vs es).eval (fun v => if hv : v ∈ vs.toFinset then σ ⟨v, hv⟩ else false) =
        true})
    (u : {v : V // v ∈ vs}) :
    u ∈ (indepSetCNFEquiv hG σ).val ↔
      σ.val ⟨u.val, List.mem_toFinset.mpr u.property⟩ = true := by
  simp [indepSetCNFEquiv]

/-- The inverse map of `indepSetCNFEquiv` assigns `true` iff the vertex belongs to `S`. -/
@[simp]
theorem indepSetCNFEquiv_symm_apply_val [DecidableEq V] {vs : List V} {es : List (V × V)}
    {G : SimpleGraph {v : V // v ∈ vs}}
    (hG : ∀ (u w : {v : V // v ∈ vs}), G.Adj u w ↔
      u.val ≠ w.val ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es))
    (S : {S : Finset {v : V // v ∈ vs} // G.IsIndepSet (S : Set {v : V // v ∈ vs})})
    (v : vs.toFinset) :
    ((indepSetCNFEquiv hG).symm S).val v =
      decide (⟨v.val, List.mem_toFinset.mp v.property⟩ ∈ S.val) := by
  rfl

/-- **`indepSetCNF` preserves the exact count of independent sets.** -/
theorem modelCount_indepSetCNF [DecidableEq V] {vs : List V} {es : List (V × V)}
    {G : SimpleGraph {v : V // v ∈ vs}}
    (hG : ∀ (u w : {v : V // v ∈ vs}), G.Adj u w ↔
      u.val ≠ w.val ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es)) :
    (indepSetCNF vs es).modelCount =
      Nat.card {S : Finset {v : V // v ∈ vs} // G.IsIndepSet (S : Set {v : V // v ∈ vs})} :=
  modelCount_eq_card_of_equiv (Finset.ext fun _ => by simp) (indepSetCNFEquiv hG)

/-! ### 2. Proper `q`-colourings (`n = q * |V|`, width `≤ max q 2`) -/

/-- **CNF encoding of proper `q`-colourings**: one-hot variables `(v, c)` (`c < q`) per vertex
`v ∈ vs`, `CNF.exactlyOne` constraints for every vertex, and edge exclusions
`[((e.1, c), false), ((e.2, c), false)]` for every declared edge `e` and colour `c < q`. -/
@[expose] def coloringCNF [DecidableEq V] (q : ℕ) (vs : List V) (es : List (V × V)) : CNF (V × ℕ) :=
  (vs.flatMap fun v => CNF.exactlyOne ((List.range q).map fun c => (v, c))) ++
    ((edgePairs vs es).flatMap fun e =>
      (List.range q).map fun c => [((e.1, c), false), ((e.2, c), false)])

/-- Every clause of `coloringCNF q vs es` has width at most `max q 2`. -/
theorem length_clause_coloringCNF_le [DecidableEq V] {q : ℕ} {vs : List V} {es : List (V × V)}
    {c : Clause (V × ℕ)} (hc : c ∈ coloringCNF q vs es) : c.length ≤ max q 2 := by
  simp only [coloringCNF, CNF.exactlyOne, CNF.atLeastOne, CNF.atMostOne, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨_, _, rfl | ⟨_, _, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩ <;> simp

/-- The occurring variables of `coloringCNF q vs es` are `{v ∈ vs} × {c < q}`. -/
@[simp]
theorem mem_vars_coloringCNF [DecidableEq V] {q : ℕ} {vs : List V} {es : List (V × V)}
    {p : V × ℕ} :
    p ∈ (coloringCNF q vs es).vars ↔ p.1 ∈ vs ∧ p.2 < q := by
  simp only [CNF.mem_vars, coloringCNF, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, mem_edgePairs]
  refine ⟨?_, fun ⟨hv, hq⟩ => ⟨_, Or.inl ⟨p.1, hv, List.mem_append_left _ List.mem_cons_self⟩,
    true, List.mem_map.mpr ⟨p, List.mem_map.mpr ⟨p.2, List.mem_range.mpr hq, rfl⟩, rfl⟩⟩⟩
  rintro ⟨_, ⟨w, hw, hc⟩ | ⟨_, ⟨-, _, _, -⟩, _, hcol, rfl⟩, _, hl⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (CNF.fst_mem_of_mem_exactlyOne hc hl)
    exact ⟨hw, List.mem_range.mp hk⟩
  · rcases List.mem_pair.mp hl with h | h <;> cases h <;> exact ⟨‹_›, hcol⟩

/-- `coloringCNF q vs es` has `q * |vs.toFinset|` occurring variables. -/
theorem numVars_coloringCNF [DecidableEq V] (q : ℕ) (vs : List V) (es : List (V × V)) :
    (coloringCNF q vs es).numVars = vs.toFinset.card * q := by
  rw [← Finset.card_range q, ← Finset.card_product]
  exact congrArg Finset.card (Finset.ext fun ⟨_, _⟩ => by simp)

/-- Evaluation of `coloringCNF q vs es` under `σ`: every `v ∈ vs` has a unique true colour `< q`,
and adjacent vertices never share a colour. -/
theorem eval_coloringCNF [DecidableEq V] (q : ℕ) (vs : List V) (es : List (V × V))
    (σ : V × ℕ → Bool) :
    (coloringCNF q vs es).eval σ = true ↔
      (∀ v ∈ vs, (∃ c < q, σ (v, c) = true) ∧
        ∀ c₁ < q, ∀ c₂ < q, σ (v, c₁) = true → σ (v, c₂) = true → c₁ = c₂) ∧
      (∀ e ∈ es, e.1 ∈ vs → e.2 ∈ vs → e.1 ≠ e.2 →
        ∀ c < q, σ (e.1, c) = true → σ (e.2, c) = true → False) := by
  simp [coloringCNF, CNF.eval_append, CNF.eval_flatMap_eq_true_iff, CNF.eval_exactlyOne,
    CNF.eval_map_eq_true_iff, and_imp]

private noncomputable def coloringDecode [DecidableEq V] {q : ℕ} {vs : List V} {es : List (V × V)}
    {σ : (vs.toFinset ×ˢ Finset.range q : Finset (V × ℕ)) → Bool}
    (hσ : (coloringCNF q vs es).eval
      (fun p => if hp : p ∈ vs.toFinset ×ˢ Finset.range q then σ ⟨p, hp⟩ else false) = true)
    (u : {v : V // v ∈ vs}) : Fin q :=
  let h := ((eval_coloringCNF q vs es _).mp hσ).1 u.val u.property
  ⟨h.1.choose, h.1.choose_spec.1⟩

private def coloringEncode [DecidableEq V] {q : ℕ} {vs : List V}
    {G : SimpleGraph {v : V // v ∈ vs}}
    (C : G.Coloring (Fin q)) : (vs.toFinset ×ˢ Finset.range q : Finset (V × ℕ)) → Bool :=
  fun p => decide (p.val.2 =
    (C ⟨p.val.1, List.mem_toFinset.mp (Finset.mem_product.mp p.property).1⟩).val)

private theorem coloringDecode_eq_iff [DecidableEq V] {q : ℕ} {vs : List V} {es : List (V × V)}
    {σ : (vs.toFinset ×ˢ Finset.range q : Finset (V × ℕ)) → Bool}
    (hσ : (coloringCNF q vs es).eval
      (fun p => if hp : p ∈ vs.toFinset ×ˢ Finset.range q then σ ⟨p, hp⟩ else false) = true)
    (u : {v : V // v ∈ vs}) (c : Fin q) :
    coloringDecode hσ u = c ↔
      σ ⟨(u.val, c.val),
        Finset.mem_product.mpr ⟨List.mem_toFinset.mpr u.property, Finset.mem_range.mpr c.isLt⟩⟩ =
        true := by
  have h := ((eval_coloringCNF q vs es _).mp hσ).1 u.val u.property
  have hm (k : Fin q) : (u.val, k.val) ∈ vs.toFinset ×ˢ Finset.range q :=
    Finset.mem_product.mpr ⟨List.mem_toFinset.mpr u.property, Finset.mem_range.mpr k.isLt⟩
  refine ⟨?_, fun hc => Fin.ext <| h.2 _ (coloringDecode hσ u).isLt c.val c.isLt
    h.1.choose_spec.2 (by simpa only [hm, ↓reduceDIte] using hc)⟩
  rintro rfl
  exact (dite_eq_left (hm (coloringDecode hσ u))).symm.trans h.1.choose_spec.2

/-- **Assignment bijection for `coloringCNF`**: satisfying assignments on the one-hot variables
`vs.toFinset ×ˢ Finset.range q` biject with proper `Fin q`-colourings of `G`. -/
noncomputable def coloringCNFEquiv [DecidableEq V] {q : ℕ} {vs : List V} {es : List (V × V)}
    {G : SimpleGraph {v : V // v ∈ vs}}
    (hG : ∀ (u w : {v : V // v ∈ vs}), G.Adj u w ↔
      u.val ≠ w.val ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es)) :
    {σ : (vs.toFinset ×ˢ Finset.range q : Finset (V × ℕ)) → Bool //
      (coloringCNF q vs es).eval
        (fun p => if hp : p ∈ vs.toFinset ×ˢ Finset.range q then σ ⟨p, hp⟩ else false) =
          true} ≃
      G.Coloring (Fin q) where
  toFun σ := SimpleGraph.Coloring.mk (coloringDecode σ.property) fun {u w} hadj h => by
    have hs (x : {v : V // v ∈ vs}) :=
      (((eval_coloringCNF q vs es _).mp σ.property).1 x.val x.property).1.choose_spec.2
    obtain ⟨hne, h1 | h2⟩ := (hG u w).mp hadj
    · exact ((eval_coloringCNF q vs es _).mp σ.property).2 (u.val, w.val) h1 u.property
        w.property hne _ (coloringDecode σ.property u).isLt (hs u) (congrArg Fin.val h ▸ hs w)
    · exact ((eval_coloringCNF q vs es _).mp σ.property).2 (w.val, u.val) h2 w.property
        u.property hne.symm _ (coloringDecode σ.property u).isLt (congrArg Fin.val h ▸ hs w) (hs u)
  invFun C := ⟨coloringEncode C, by
    rw [eval_coloringCNF]
    refine ⟨fun v hv => ⟨⟨(C ⟨v, hv⟩).val, (C ⟨v, hv⟩).isLt, by simp [coloringEncode, hv]⟩,
      fun c₁ hc₁ c₂ hc₂ h1 h2 => ?_⟩, fun e he h1 h2 hne c hc hs1 hs2 => ?_⟩
    · simp only [coloringEncode, Finset.mem_product, List.mem_toFinset, Finset.mem_range,
        hv, hc₁, hc₂, and_self, ↓reduceDIte, decide_eq_true_eq] at h1 h2
      exact h1.trans h2.symm
    · simp only [coloringEncode, Finset.mem_product, List.mem_toFinset, Finset.mem_range,
        h1, h2, hc, and_self, ↓reduceDIte, decide_eq_true_eq] at hs1 hs2
      exact C.valid ((hG _ _).mpr ⟨hne, Or.inl he⟩) (Fin.ext (hs1.symm.trans hs2))⟩
  left_inv σ := by
    ext ⟨⟨v, c⟩, hp⟩
    have hc : c < q := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have hv : v ∈ vs := List.mem_toFinset.mp (Finset.mem_product.mp hp).1
    change decide (c = (coloringDecode σ.property ⟨v, hv⟩).val) = σ.val ⟨(v, c), hp⟩
    rw [Bool.eq_iff_iff, decide_eq_true_eq, eq_comm]
    exact Fin.ext_iff.symm.trans (coloringDecode_eq_iff σ.property ⟨v, hv⟩ ⟨c, hc⟩)
  right_inv C := DFunLike.ext _ _ fun u => by
    simp [SimpleGraph.Coloring.mk, coloringDecode_eq_iff, coloringEncode]

/-- Vertex `u` receives colour `c` under `coloringCNFEquiv hG σ` iff `σ` sets the one-hot variable
`(u, c)` to `true`. -/
@[simp]
theorem coloringCNFEquiv_apply_eq_iff [DecidableEq V] {q : ℕ} {vs : List V} {es : List (V × V)}
    {G : SimpleGraph {v : V // v ∈ vs}}
    (hG : ∀ (u w : {v : V // v ∈ vs}), G.Adj u w ↔
      u.val ≠ w.val ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es))
    (σ : {σ : (vs.toFinset ×ˢ Finset.range q : Finset (V × ℕ)) → Bool //
      (coloringCNF q vs es).eval
        (fun p => if hp : p ∈ vs.toFinset ×ˢ Finset.range q then σ ⟨p, hp⟩ else false) =
          true})
    (u : {v : V // v ∈ vs}) (c : Fin q) :
    coloringCNFEquiv hG σ u = c ↔
      σ.val ⟨(u.val, c.val),
        Finset.mem_product.mpr ⟨List.mem_toFinset.mpr u.property, Finset.mem_range.mpr c.isLt⟩⟩ =
        true := by
  exact coloringDecode_eq_iff σ.property u c

/-- The inverse map of `coloringCNFEquiv` sets `(v, c)` to `true` iff `C` assigns vertex `v` the
colour `c`. -/
@[simp]
theorem coloringCNFEquiv_symm_apply_val [DecidableEq V] {q : ℕ} {vs : List V} {es : List (V × V)}
    {G : SimpleGraph {v : V // v ∈ vs}}
    (hG : ∀ (u w : {v : V // v ∈ vs}), G.Adj u w ↔
      u.val ≠ w.val ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es))
    (C : G.Coloring (Fin q))
    (p : (vs.toFinset ×ˢ Finset.range q : Finset (V × ℕ))) :
    ((coloringCNFEquiv hG).symm C).val p =
      decide (p.val.2 =
        (C ⟨p.val.1, List.mem_toFinset.mp (Finset.mem_product.mp p.property).1⟩).val) := by
  rfl

/-- **`coloringCNF` preserves the exact count of proper `q`-colourings.** -/
theorem modelCount_coloringCNF [DecidableEq V] {q : ℕ} {vs : List V} {es : List (V × V)}
    {G : SimpleGraph {v : V // v ∈ vs}}
    (hG : ∀ (u w : {v : V // v ∈ vs}), G.Adj u w ↔
      u.val ≠ w.val ∧ ((u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es)) :
    (coloringCNF q vs es).modelCount = Nat.card (G.Coloring (Fin q)) :=
  modelCount_eq_card_of_equiv (Finset.ext fun ⟨_, _⟩ => by simp) (coloringCNFEquiv hG)

/-! ### 3. Ordered `k`-set splitting (`n = |U|`, width `≤ k`) -/

/-- **CNF encoding of ordered `k`-set splitting**: each subset `s ∈ sets` produces both its
positive clause `s.map (·, true)` and its negative clause `s.map (·, false)`. -/
@[expose] def setSplittingCNF (sets : List (List V)) : CNF V :=
  sets.flatMap fun s => [s.map (·, true), s.map (·, false)]

/-- Every clause of `setSplittingCNF sets` has length at most `k` when every set has size `≤ k`. -/
theorem length_clause_setSplittingCNF_le {k : ℕ} {sets : List (List V)}
    (hsets : ∀ s ∈ sets, s.length ≤ k) {c : Clause V} (hc : c ∈ setSplittingCNF sets) :
    c.length ≤ k := by
  simp only [setSplittingCNF, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨s, hs, rfl | rfl⟩ := hc <;> simpa using hsets s hs

/-- All variables of `setSplittingCNF sets` belong to `sets.flatten`. -/
theorem mem_vars_setSplittingCNF {sets : List (List V)} {v : V} :
    v ∈ (setSplittingCNF sets).vars ↔ v ∈ sets.flatten := by
  simp [CNF.mem_vars, setSplittingCNF, exists_or, and_or_left, or_and_right]

/-- Evaluation of `setSplittingCNF sets` matches `CNF.evalNAE` on the positive clauses:
every set contains at least one `true` and one `false` element. -/
theorem eval_setSplittingCNF (sets : List (List V)) (σ : V → Bool) :
    (setSplittingCNF sets).eval σ = true ↔
      ∀ s ∈ sets, (∃ x ∈ s, σ x = true) ∧ (∃ y ∈ s, σ y = false) := by
  simp only [setSplittingCNF, CNF.eval_flatMap_eq_true_iff, CNF.eval_cons, CNF.eval_nil,
    Bool.and_true, Bool.and_eq_true, Clause.eval_eq_true_iff, List.mem_map,
    exists_exists_and_eq_and, Bool.eq_false_iff]

/-- Bridge to `CNF.evalNAE`: `setSplittingCNF` evaluates identically to `evalNAE` on the
positive hyperedge clauses. -/
theorem eval_setSplittingCNF_eq_evalNAE (sets : List (List V)) (σ : V → Bool) :
    (setSplittingCNF sets).eval σ = CNF.evalNAE σ (sets.map fun s => s.map (·, true)) := by
  rw [CNF.evalNAE, Bool.eq_iff_iff, eval_setSplittingCNF, Bool.and_eq_true]
  simp only [CNF.eval_map_eq_true_iff, Clause.eval_eq_true_iff, List.mem_map,
    exists_exists_and_eq_and, Bool.not_eq_true', imp_and, forall_and]

/-- **Assignment bijection for `setSplittingCNF`**: on any declared universe `U : Finset V`
covering `sets`, satisfying assignments on `U` biject with ordered bipartitions `(A, B)` of `U`
such that every `s ∈ sets` meets both `A` and `B`. -/
def setSplittingCNFEquiv [DecidableEq V] (U : Finset V) (sets : List (List V))
    (hsets : ∀ s ∈ sets, ∀ x ∈ s, x ∈ U) :
    {σ : U → Bool //
      (setSplittingCNF sets).eval (fun v => if hv : v ∈ U then σ ⟨v, hv⟩ else false) = true} ≃
      {P : Finset V × Finset V //
        P.1 ∪ P.2 = U ∧ Disjoint P.1 P.2 ∧
          ∀ s ∈ sets, (∃ x ∈ s, x ∈ P.1) ∧ (∃ y ∈ s, y ∈ P.2)} where
  toFun σ :=
    ⟨(U.filter fun v => if hv : v ∈ U then σ.val ⟨v, hv⟩ = true else False,
      U.filter fun v => if hv : v ∈ U then σ.val ⟨v, hv⟩ = false else False),
      ⟨Finset.ext fun v => by
        simp only [Finset.mem_union, Finset.mem_filter]
        grind,
       Finset.disjoint_left.mpr fun v h1 h2 => by
        simp only [Finset.mem_filter] at h1 h2
        grind,
       fun s hs => by
        obtain ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyf⟩⟩ := (eval_setSplittingCNF sets _).mp σ.property s hs
        exact ⟨⟨x, hx, by simpa [hsets s hs x hx] using hxt⟩,
          ⟨y, hy, by simpa [hsets s hs y hy] using hyf⟩⟩⟩⟩
  invFun := fun ⟨(A, _), _, hdisj, hsplit⟩ =>
    ⟨fun v => decide (v.val ∈ A), (eval_setSplittingCNF sets _).mpr fun s hs => by
      obtain ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩⟩ := hsplit s hs
      exact ⟨⟨x, hx, by simp [hsets s hs x hx, hxA]⟩,
        ⟨y, hy, by simp [hsets s hs y hy, Finset.disjoint_right.mp hdisj hyB]⟩⟩⟩
  left_inv σ := Subtype.ext (funext fun v => by simp [v.property])
  right_inv := fun ⟨(A, B), hAB, hdisj, _⟩ => Subtype.ext <| Prod.ext
    (Finset.ext fun v => by
      simp only [Finset.mem_filter, decide_eq_true_eq]
      have : v ∈ A → v ∈ U := fun h => hAB ▸ Finset.mem_union_left B h
      grind)
    (Finset.ext fun v => by
      simp only [Finset.mem_filter, decide_eq_false_iff_not]
      have h1 : v ∈ U → v ∈ A ∨ v ∈ B := fun h => Finset.mem_union.mp (hAB ▸ h)
      have h2 : v ∈ B → v ∈ U ∧ v ∉ A := fun h =>
        ⟨hAB ▸ Finset.mem_union_right A h, Finset.disjoint_right.mp hdisj h⟩
      grind)

/-- An element belongs to the first part of `setSplittingCNFEquiv U sets hsets σ` iff it lies in
`U` and is assigned `true` by `σ`. -/
@[simp]
theorem mem_setSplittingCNFEquiv_fst [DecidableEq V] (U : Finset V) (sets : List (List V))
    (hsets : ∀ s ∈ sets, ∀ x ∈ s, x ∈ U)
    (σ : {σ : U → Bool //
      (setSplittingCNF sets).eval (fun v => if hv : v ∈ U then σ ⟨v, hv⟩ else false) = true})
    (v : V) :
    v ∈ (setSplittingCNFEquiv U sets hsets σ).val.1 ↔ ∃ hv : v ∈ U, σ.val ⟨v, hv⟩ = true := by
  simp only [setSplittingCNFEquiv, Equiv.coe_fn_mk, Finset.mem_filter]
  grind

/-- An element belongs to the second part of `setSplittingCNFEquiv U sets hsets σ` iff it lies in
`U` and is assigned `false` by `σ`. -/
@[simp]
theorem mem_setSplittingCNFEquiv_snd [DecidableEq V] (U : Finset V) (sets : List (List V))
    (hsets : ∀ s ∈ sets, ∀ x ∈ s, x ∈ U)
    (σ : {σ : U → Bool //
      (setSplittingCNF sets).eval (fun v => if hv : v ∈ U then σ ⟨v, hv⟩ else false) = true})
    (v : V) :
    v ∈ (setSplittingCNFEquiv U sets hsets σ).val.2 ↔ ∃ hv : v ∈ U, σ.val ⟨v, hv⟩ = false := by
  simp only [setSplittingCNFEquiv, Equiv.coe_fn_mk, Finset.mem_filter]
  grind

/-- The inverse map of `setSplittingCNFEquiv` assigns `true` iff the element belongs to the first
part of the bipartition. -/
@[simp]
theorem setSplittingCNFEquiv_symm_apply_val [DecidableEq V] (U : Finset V) (sets : List (List V))
    (hsets : ∀ s ∈ sets, ∀ x ∈ s, x ∈ U)
    (P : {P : Finset V × Finset V //
      P.1 ∪ P.2 = U ∧ Disjoint P.1 P.2 ∧
        ∀ s ∈ sets, (∃ x ∈ s, x ∈ P.1) ∧ (∃ y ∈ s, y ∈ P.2)})
    (v : U) :
    ((setSplittingCNFEquiv U sets hsets).symm P).val v = decide (v.val ∈ P.val.1) := by
  rcases P with ⟨⟨A, B⟩, _, _, _⟩
  rfl

/-- **`setSplittingCNF` preserves the exact count of ordered splitting bipartitions.** -/
theorem modelCountOn_setSplittingCNF [DecidableEq V] (U : Finset V) (sets : List (List V))
    (hsets : ∀ s ∈ sets, ∀ x ∈ s, x ∈ U) :
    (setSplittingCNF sets).modelCountOn U =
      Nat.card {P : Finset V × Finset V //
        P.1 ∪ P.2 = U ∧ Disjoint P.1 P.2 ∧
          ∀ s ∈ sets, (∃ x ∈ s, x ∈ P.1) ∧ (∃ y ∈ s, y ∈ P.2)} :=
  modelCountOn_eq_card_of_equiv (setSplittingCNFEquiv U sets hsets)

end Cslib.Logic.PL.CNF
