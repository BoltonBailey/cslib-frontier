/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.Completeness
public import CslibFrontier.Logics.Propositional.Frege.Resolution

/-!
# Unbounded-fan-in De Morgan formulas (`DMFormula`), `DMFrege`, and `Formula.toDM`

Syntax, evaluation, normalization, proof system (`DMFrege`), Resolution simulation, and normalized
Hilbert `Frege` translation (`Formula.toDM`, `Formula.altDepth`, `IsAxiom.exists_schema`).

## Main definitions

* `Cslib.Logic.PL.PHP.DMFormula`: unbounded-fan-in De Morgan formulas (`lit`, `or`, `and`).
* `Cslib.Logic.PL.PHP.DMFrege.IsProof`, `Cslib.Logic.PL.PHP.DMFrege.proofSize`: unbounded-fan-in
  De Morgan `AC⁰`-Frege proof system and symbol-size measure.
* `Cslib.Logic.PL.Frege.Formula.toDM`, `Cslib.Logic.PL.Frege.Formula.altDepth`: normalized
  `IsNormal` De Morgan translation and alternation depth of canonical `Frege.Formula`s.

## Main results

* `Cslib.Logic.PL.PHP.DMFrege.IsProof.eval`, `Cslib.Logic.PL.PHP.DMFrege.IsProof.append`,
  `Cslib.Logic.PL.CNF.IsProof.dmFrege`: soundness, concatenation, and depth-`1`, linear-line
  simulation of Resolution in `DMFrege`.
* `Cslib.Logic.PL.Frege.Formula.eval_toDM`, `Cslib.Logic.PL.Frege.Formula.subSize_toDM_le`,
  `Cslib.Logic.PL.Frege.Formula.altDepth_toFormula_clause_le`,
  `Cslib.Logic.PL.Frege.IsAxiom.exists_schema`: semantic faithfulness, size bound, clause depth
  bound, and 3-variable tautology schema witness for `Formula.toDM`.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
-/

public section

namespace Cslib.Logic.PL.PHP

/-! ### Unbounded-fan-in De Morgan formulas (`DMFormula`) -/

/-- Unbounded-fan-in De Morgan formulas with literals, unbounded `∨`, and unbounded `∧`.
The empty disjunction `.or []` represents `⊥` and the empty conjunction `.and []` represents `⊤`. -/
inductive DMFormula (V : Type*) where
  /-- A literal `(v, true)` (positive) or `(v, false)` (negated). -/
  | lit (v : V) (pos : Bool)
  /-- Unbounded-fan-in disjunction. -/
  | or (fs : List (DMFormula V))
  /-- Unbounded-fan-in conjunction. -/
  | and (fs : List (DMFormula V))

namespace DMFormula

variable {V : Type*}

/-- Structural induction principle for `DMFormula`. -/
theorem ind {P : DMFormula V → Prop}
    (lit : ∀ v pos, P (.lit v pos))
    (or : ∀ fs, (∀ f ∈ fs, P f) → P (.or fs))
    (and : ∀ fs, (∀ f ∈ fs, P f) → P (.and fs)) : ∀ f, P f
  | .lit v pos => lit v pos
  | .or fs => or fs fun f _ => ind lit or and f
  | .and fs => and fs fun f _ => ind lit or and f

private theorem map_attach_eq {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun ⟨x, _⟩ => f x) = l.map f := by
  rw [List.map_attach_eq_pmap]
  simp [List.pmap_eq_map]

/-- Boolean evaluation of a De Morgan formula. -/
def eval (σ : V → Bool) : DMFormula V → Bool
  | .lit v pos => if pos then σ v else !σ v
  | .or fs => fs.attach.any fun ⟨f, _⟩ => eval σ f
  | .and fs => fs.attach.all fun ⟨f, _⟩ => eval σ f

@[simp] theorem eval_lit (σ : V → Bool) (v : V) (pos : Bool) :
    (DMFormula.lit v pos).eval σ = if pos then σ v else !σ v := by
  rw [eval]

@[simp] theorem eval_or (σ : V → Bool) (fs : List (DMFormula V)) :
    (DMFormula.or fs).eval σ = fs.any fun f => f.eval σ := by
  rw [eval, Bool.eq_iff_iff]
  simp

@[simp] theorem eval_and (σ : V → Bool) (fs : List (DMFormula V)) :
    (DMFormula.and fs).eval σ = fs.all fun f => f.eval σ := by
  rw [eval, Bool.eq_iff_iff]
  simp

/-- Negation pushed to the literals via De Morgan's laws. -/
def neg : DMFormula V → DMFormula V
  | .lit v pos => .lit v (!pos)
  | .or fs => .and (fs.attach.map fun ⟨f, _⟩ => neg f)
  | .and fs => .or (fs.attach.map fun ⟨f, _⟩ => neg f)

@[simp] theorem neg_lit (v : V) (pos : Bool) : (lit v pos).neg = lit v (!pos) := by
  rw [neg]

@[simp] theorem neg_or (fs : List (DMFormula V)) : (DMFormula.or fs).neg = .and (fs.map neg) := by
  rw [neg, map_attach_eq]

@[simp] theorem neg_and (fs : List (DMFormula V)) : (DMFormula.and fs).neg = .or (fs.map neg) := by
  rw [neg, map_attach_eq]

@[simp] theorem neg_neg (f : DMFormula V) : f.neg.neg = f := by
  induction f using ind with
  | lit _ _ => simp
  | or fs ih | and fs ih =>
    simp only [neg_or, neg_and, List.map_map, Function.comp_def]
    congr 1
    simpa using List.map_congr_left ih

@[simp] theorem eval_neg (σ : V → Bool) (f : DMFormula V) : f.neg.eval σ = !f.eval σ := by
  induction f using ind with
  | lit v pos => cases pos <;> cases h : σ v <;> simp [h]
  | or fs ih =>
    rw [neg_or, eval_and, eval_or, List.all_map, Bool.eq_iff_iff]
    simp only [List.all_eq_true, Bool.not_eq_true', List.any_eq_false, Function.comp_apply]
    exact forall_congr' fun g => imp_congr_right fun hg => by simp [ih g hg]
  | and fs ih =>
    rw [neg_and, eval_or, eval_and, List.any_map, Bool.eq_iff_iff]
    simp only [List.any_eq_true, Bool.not_eq_true', List.all_eq_false, Function.comp_apply]
    exact exists_congr fun g => and_congr_right fun hg => by simp [ih g hg]

/-- Syntax-tree size (number of nodes) of a De Morgan formula. -/
def subSize : DMFormula V → ℕ
  | .lit _ _ => 1
  | .or fs => 1 + (fs.attach.map fun ⟨f, _⟩ => subSize f).sum
  | .and fs => 1 + (fs.attach.map fun ⟨f, _⟩ => subSize f).sum

@[simp] theorem subSize_lit (v : V) (pos : Bool) : (DMFormula.lit v pos).subSize = 1 := by
  rw [subSize]

@[simp, scoped grind =] theorem subSize_or (fs : List (DMFormula V)) :
    (DMFormula.or fs).subSize = 1 + (fs.map subSize).sum := by
  rw [subSize, map_attach_eq]

@[simp, scoped grind =] theorem subSize_and (fs : List (DMFormula V)) :
    (DMFormula.and fs).subSize = 1 + (fs.map subSize).sum := by
  rw [subSize, map_attach_eq]

theorem subSize_pos (f : DMFormula V) : 1 ≤ f.subSize := by
  cases f <;> simp

@[simp, scoped grind =] theorem subSize_neg (f : DMFormula V) : f.neg.subSize = f.subSize := by
  induction f using ind with
  | lit _ _ => simp
  | or fs ih | and fs ih =>
    simp only [neg_or, neg_and, subSize_or, subSize_and, List.map_map]
    exact congrArg (fun l => 1 + l.sum) (List.map_congr_left ih)

/-- Uncollapsed syntactic gate depth of a De Morgan formula (literals and `.or []`/`.and []`
have depth `0`, while every nonempty `.or`/`.and` node adds `1`, matching alternation depth on
normalized `IsNormal` formulas). -/
def depth : DMFormula V → ℕ
  | .lit _ _ => 0
  | .or [] => 0
  | .or (f :: fs) => 1 + ((f :: fs).attach.map fun ⟨g, _⟩ => depth g).foldr max 0
  | .and [] => 0
  | .and (f :: fs) => 1 + ((f :: fs).attach.map fun ⟨g, _⟩ => depth g).foldr max 0

/-- Maximum syntactic gate depth across a list of De Morgan formulas (`0` for the empty list). -/
def listDepth (fs : List (DMFormula V)) : ℕ :=
  (fs.map depth).foldr max 0

@[simp] theorem depth_lit (v : V) (pos : Bool) : (DMFormula.lit v pos).depth = 0 := by
  rw [depth]

@[simp] theorem depth_or_nil : (DMFormula.or ([] : List (DMFormula V))).depth = 0 := by
  rw [depth]

@[simp, scoped grind =] theorem depth_and_nil :
    (DMFormula.and ([] : List (DMFormula V))).depth = 0 := by
  rw [depth]

@[simp] theorem listDepth_nil : listDepth ([] : List (DMFormula V)) = 0 := by
  unfold listDepth
  rfl

@[simp] theorem listDepth_cons (f : DMFormula V) (fs : List (DMFormula V)) :
    listDepth (f :: fs) = max f.depth (listDepth fs) := by
  unfold listDepth
  rfl

theorem depth_or_cons (f : DMFormula V) (fs : List (DMFormula V)) :
    (DMFormula.or (f :: fs)).depth = 1 + listDepth (f :: fs) := by
  rw [depth, listDepth, map_attach_eq]

theorem depth_and_cons (f : DMFormula V) (fs : List (DMFormula V)) :
    (DMFormula.and (f :: fs)).depth = 1 + listDepth (f :: fs) := by
  rw [depth, listDepth, map_attach_eq]

theorem depth_le_listDepth {f : DMFormula V} {fs : List (DMFormula V)} (h : f ∈ fs) :
    f.depth ≤ listDepth fs := by
  induction fs with
  | nil => cases h
  | cons _ _ ih =>
    exact (List.mem_cons.mp h).elim (· ▸ Nat.le_max_left _ _)
      fun hl => (ih hl).trans (Nat.le_max_right _ _)

theorem listDepth_le_iff {fs : List (DMFormula V)} {k : ℕ} :
    listDepth fs ≤ k ↔ ∀ f ∈ fs, f.depth ≤ k := by
  induction fs with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem depth_or_le {fs : List (DMFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (DMFormula.or fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp
  | cons _ _ =>
    have := listDepth_le_iff.mpr h
    rw [depth_or_cons]
    omega

theorem depth_and_le {fs : List (DMFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (DMFormula.and fs).depth ≤ d + 1 := by
  cases fs with
  | nil => simp
  | cons _ _ =>
    have := listDepth_le_iff.mpr h
    rw [depth_and_cons]
    omega

theorem depth_lt_of_mem_or {f : DMFormula V} {fs : List (DMFormula V)} (h : f ∈ fs) :
    f.depth < (DMFormula.or fs).depth := by
  cases fs with
  | nil => cases h
  | cons _ _ =>
    have := depth_le_listDepth h
    rw [depth_or_cons]
    omega

scoped grind_pattern depth_lt_of_mem_or => f ∈ fs, (DMFormula.or fs).depth

@[simp, scoped grind =] theorem depth_neg (f : DMFormula V) : f.neg.depth = f.depth := by
  have hlist (fs : List (DMFormula V)) (ih : ∀ g ∈ fs, g.neg.depth = g.depth) :
      listDepth (fs.map neg) = listDepth fs := by
    simp only [listDepth, List.map_map]
    exact congrArg (List.foldr max 0) (List.map_congr_left ih)
  induction f using ind with
  | lit _ _ => simp
  | or fs ih | and fs ih =>
    cases fs with
    | nil => simp
    | cons _ _ =>
      simp only [neg_or, neg_and, List.map_cons, depth_and_cons, depth_or_cons]
      rw [← List.map_cons, hlist _ ih]

/-- Canonical unbounded-fan-in De Morgan clause formula. -/
@[expose] def ofClause (c : Clause V) : DMFormula V :=
  .or (c.map fun l => .lit l.1 l.2)

@[simp] theorem eval_ofClause (σ : V → Bool) (c : Clause V) :
    (ofClause c).eval σ = c.eval σ := by
  rw [ofClause, eval_or, List.any_map, Clause.eval]
  exact congrArg (List.any c) (funext fun l => by cases hl : l.2 <;> simp [Literal.eval, hl])

theorem depth_ofClause_le (c : Clause V) : (ofClause c).depth ≤ 1 :=
  depth_or_le fun _ hf => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hf
    simp

/-! #### Normalization for `DMFormula` -/

/-- Immediate disjuncts of a De Morgan formula (unwrapping a top-level `.or`). -/
@[expose] def disjuncts : DMFormula V → List (DMFormula V)
  | .or fs => fs
  | f => [f]

/-- Flatten one level of nested top-level `.or` nodes across a list of De Morgan formulas. -/
@[expose] def flattenOr : List (DMFormula V) → List (DMFormula V)
  | [] => []
  | f :: fs => disjuncts f ++ flattenOr fs

/-- Normalized disjunction flattening nested `.or` nodes and collapsing singletons. -/
@[expose] def mkOr (fs : List (DMFormula V)) : DMFormula V :=
  match flattenOr fs with
  | [f] => f
  | gs => .or gs

/-- Normalized conjunction defined by De Morgan duality from `mkOr`. -/
@[expose] def mkAnd (fs : List (DMFormula V)) : DMFormula V :=
  (mkOr (fs.map neg)).neg

/-- Normalized implication `a → b` as `mkOr [a.neg, b]`. -/
@[expose] def mkImp (a b : DMFormula V) : DMFormula V :=
  mkOr [a.neg, b]

theorem flattenOr_eq_flatMap (fs : List (DMFormula V)) :
    flattenOr fs = fs.flatMap disjuncts := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => simp [flattenOr, ih]

private theorem eval_mkOr (σ : V → Bool) (fs : List (DMFormula V)) :
    (mkOr fs).eval σ = fs.any (eval σ) := by
  have hfl : (flattenOr fs).any (eval σ) = fs.any (eval σ) := by
    rw [flattenOr_eq_flatMap, List.any_flatMap]
    exact congrArg (List.any fs) (funext fun f => by cases f <;> simp [disjuncts])
  unfold mkOr
  split
  · rename_i _ heq
    simpa [heq] using hfl
  · simpa using hfl

private theorem eval_mkAnd (σ : V → Bool) (fs : List (DMFormula V)) :
    (mkAnd fs).eval σ = fs.all (eval σ) := by
  rw [mkAnd, eval_neg, eval_mkOr, List.any_map, Bool.eq_iff_iff]
  simp

private theorem eval_mkImp (σ : V → Bool) (a b : DMFormula V) :
    (mkImp a b).eval σ = (!a.eval σ || b.eval σ) := by
  simp [mkImp, eval_mkOr]

/-- Predicate holding on non-empty disjunctions `.or (_ :: _)`. -/
@[expose] def IsNonemptyOr : DMFormula V → Prop
  | .or (_ :: _) => True
  | _ => False

instance : DecidablePred (IsNonemptyOr (V := V))
  | .lit _ _ => isFalse id
  | .or [] => isFalse id
  | .or (_ :: _) => isTrue trivial
  | .and _ => isFalse id

/-- Children of a top-level `.or` node, or `[]` for literals and conjunctions. -/
@[expose] def orChildren : DMFormula V → List (DMFormula V)
  | .or fs => fs
  | _ => []

/-- Strictly alternating De Morgan normal form: no singleton `.or`/`.and` and no adjacent identical
connectives. -/
inductive IsNormal : DMFormula V → Prop
  /-- Every literal is in normal form. -/
  | lit (v : V) (pos : Bool) : IsNormal (.lit v pos)
  /-- A disjunction is normal when non-unary and all children are normal non-disjunctions. -/
  | or {fs : List (DMFormula V)} (hlen : fs.length ≠ 1)
      (hno : ∀ g ∈ fs, ∀ hs, g ≠ .or hs) (hch : ∀ g ∈ fs, IsNormal g) : IsNormal (.or fs)
  /-- A conjunction is normal when non-unary and all children are normal non-conjunctions. -/
  | and {fs : List (DMFormula V)} (hlen : fs.length ≠ 1)
      (hno : ∀ g ∈ fs, ∀ hs, g ≠ .and hs) (hch : ∀ g ∈ fs, IsNormal g) : IsNormal (.and fs)

private theorem neg_mem_map_ne {fs : List (DMFormula V)}
    {ctor₁ ctor₂ : List (DMFormula V) → DMFormula V}
    (hdual : ∀ hs, (ctor₂ hs).neg = ctor₁ (hs.map neg))
    (hno : ∀ g ∈ fs, ∀ hs, g ≠ ctor₁ hs) :
    ∀ g ∈ fs.map neg, ∀ hs, g ≠ ctor₂ hs := fun _ hg _ hEq => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  have hx' := congrArg neg hEq
  rw [neg_neg, hdual] at hx'
  exact hno x hx _ hx'

theorem IsNormal.neg {f : DMFormula V} (h : f.IsNormal) : f.neg.IsNormal := by
  induction f using ind with
  | lit v pos => exact neg_lit v pos ▸ .lit v (!pos)
  | or fs ih =>
    cases h with
    | or hlen hno hch =>
      exact neg_or fs ▸ .and (by simp [hlen]) (neg_mem_map_ne neg_and hno) fun _ hg =>
        let ⟨x, hx, hEq⟩ := List.mem_map.mp hg
        hEq ▸ ih x hx (hch x hx)
  | and fs ih =>
    cases h with
    | and hlen hno hch =>
      exact neg_and fs ▸ .or (by simp [hlen]) (neg_mem_map_ne neg_or hno) fun _ hg =>
        let ⟨x, hx, hEq⟩ := List.mem_map.mp hg
        hEq ▸ ih x hx (hch x hx)

private theorem IsNormal.disjuncts_spec {f : DMFormula V} (hf : f.IsNormal) :
    ∀ g ∈ disjuncts f, (∀ hs, g ≠ .or hs) ∧ g.IsNormal := by
  cases hf with
  | lit v pos => exact fun _ hg => List.mem_singleton.mp hg ▸ ⟨(fun _ h => by cases h), .lit v pos⟩
  | and hlen hno hch =>
    exact fun _ hg => List.mem_singleton.mp hg ▸ ⟨(fun _ h => by cases h), .and hlen hno hch⟩
  | or _ hno hch => exact fun g hg => ⟨hno g hg, hch g hg⟩

theorem IsNormal.mkOr {fs : List (DMFormula V)} (h : ∀ f ∈ fs, f.IsNormal) :
    (DMFormula.mkOr fs).IsNormal := by
  have hall : ∀ g ∈ flattenOr fs, (∀ hs, g ≠ .or hs) ∧ g.IsNormal := fun g hg => by
    obtain ⟨f, hf, hgf⟩ := List.mem_flatMap.mp (flattenOr_eq_flatMap fs ▸ hg)
    exact (h f hf).disjuncts_spec g hgf
  unfold DMFormula.mkOr
  cases hfl : flattenOr fs with
  | nil => exact .or (by simp) (fun _ hm => by cases hm) (fun _ hm => by cases hm)
  | cons a l =>
    cases l with
    | nil => exact (hall a (hfl ▸ List.mem_cons_self)).2
    | cons _ _ =>
      exact .or (by simp) (fun g hg => (hall g (hfl ▸ hg)).1) (fun g hg => (hall g (hfl ▸ hg)).2)

theorem IsNormal.mkAnd {fs : List (DMFormula V)} (h : ∀ f ∈ fs, f.IsNormal) :
    (DMFormula.mkAnd fs).IsNormal :=
  (IsNormal.mkOr fun _ hg => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact (h f hf).neg).neg

theorem IsNormal.mkImp {a b : DMFormula V} (ha : a.IsNormal) (hb : b.IsNormal) :
    (DMFormula.mkImp a b).IsNormal :=
  IsNormal.mkOr fun _ hf =>
    (List.mem_cons.mp hf).elim (· ▸ ha.neg) fun hb' => List.mem_singleton.mp hb' ▸ hb

theorem disjuncts_mkOr_of_isNormal {fs : List (DMFormula V)} (h : ∀ f ∈ fs, f.IsNormal) :
    disjuncts (mkOr fs) = flattenOr fs := by
  unfold mkOr
  cases hf : flattenOr fs with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil =>
      obtain ⟨f, hfmem, hamem⟩ :=
        List.mem_flatMap.mp (flattenOr_eq_flatMap fs ▸ hf ▸ List.mem_cons_self)
      have hno := ((h f hfmem).disjuncts_spec a hamem).1
      cases a with
      | or hs => exact absurd rfl (hno hs)
      | lit _ _ | and _ => rfl
    | cons _ _ => rfl

/-- If flattening two normal formulas produces a singleton `[z]`, then `z` is one of them. -/
theorem IsNormal.eq_of_flattenOr_pair_eq_singleton {x y z : DMFormula V}
    (hx : x.IsNormal) (hy : y.IsNormal) (h : flattenOr [x, y] = [z]) : z = x ∨ z = y := by
  have eqSing {f : DMFormula V} (hf : f.IsNormal) (hs : f.disjuncts = [z]) : z = f := by
    cases f with
    | lit _ _ | and _ => exact (List.cons.inj hs).1.symm
    | or _ => cases hf with | or hlen _ _ => exact absurd (congrArg List.length hs) hlen
  simp only [flattenOr, List.append_nil] at h
  exact (List.append_eq_singleton_iff.mp h).elim
    (fun ⟨_, h2⟩ => Or.inr (eqSing hy h2)) (fun ⟨h1, _⟩ => Or.inl (eqSing hx h1))

/-- The sum of syntax-tree sizes of a formula's top-level `disjuncts` never exceeds its own size. -/
theorem sum_subSize_disjuncts_le (f : DMFormula V) :
    (f.disjuncts.map subSize).sum ≤ f.subSize := by
  cases f <;> simp [disjuncts]

/-- Normalized disjunction `mkOr fs` has syntax-tree size at most `1 + ∑ f ∈ fs, f.subSize`. -/
theorem subSize_mkOr_le (fs : List (DMFormula V)) :
    (mkOr fs).subSize ≤ 1 + (fs.map subSize).sum := by
  have hfl : ((flattenOr fs).map subSize).sum ≤ (fs.map subSize).sum := by
    induction fs with
    | nil => exact le_rfl
    | cons a _ ih =>
      simp only [flattenOr, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (sum_subSize_disjuncts_le a) ih
  unfold mkOr
  cases h : flattenOr fs with
  | nil => simp
  | cons _ l =>
    rw [h] at hfl
    cases l with
    | nil =>
      dsimp only
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hfl
      omega
    | cons _ _ =>
      dsimp only
      rw [subSize_or]
      omega

/-- Any normal member of `fs` has depth at most `(mkOr fs).depth`. -/
theorem depth_le_mkOr {f : DMFormula V} {fs : List (DMFormula V)}
    (hf : f.IsNormal) (hmem : f ∈ fs) : f.depth ≤ (mkOr fs).depth := by
  have hsub : ∀ x ∈ f.disjuncts, x ∈ flattenOr fs := fun x hx =>
    flattenOr_eq_flatMap fs ▸ List.mem_flatMap.mpr ⟨f, hmem, hx⟩
  have hlen : f.disjuncts.length ≤ (flattenOr fs).length := by
    clear hsub
    induction fs with
    | nil => cases hmem
    | cons _ _ ih =>
      simp only [flattenOr, List.length_append]
      grind
  unfold mkOr
  split
  · rename_i a hfl
    rw [hfl] at hsub hlen
    cases f with
    | lit _ _ => simp
    | and _ => rw [List.mem_singleton.mp (hsub _ List.mem_cons_self)]
    | or gs =>
      cases gs with
      | nil => simp
      | cons _ gs' =>
        cases gs' with
        | nil => cases hf with | or hne _ _ => exact absurd rfl hne
        | cons _ _ => simp [disjuncts] at hlen
  · cases f with
    | lit _ _ => simp
    | and _ => exact (depth_lt_of_mem_or (hsub _ List.mem_cons_self)).le
    | or ys =>
      cases ys with
      | nil => simp
      | cons y ys' =>
        cases hfl : flattenOr fs with
        | nil => cases (hfl ▸ hsub y List.mem_cons_self)
        | cons g gs' =>
          rw [depth_or_cons, depth_or_cons]
          have := (listDepth_le_iff (fs := y :: ys')).mpr fun x hx =>
            depth_le_listDepth (hfl ▸ hsub x hx)
          omega

end DMFormula

/-! ### Unbounded-fan-in De Morgan `AC⁰`-Frege (`DMFrege`) -/

namespace DMFrege

variable {V : Type*}

/-- Unbounded-fan-in De Morgan `AC⁰`-Frege proof system
[Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996],
listed from the last line to the first. -/
inductive IsProof (Γ : List (DMFormula V)) : List (DMFormula V) → Prop
  /-- The empty proof. -/
  | nil : IsProof Γ []
  /-- A hypothesis from `Γ`. -/
  | hyp {L : List (DMFormula V)} {f : DMFormula V} : IsProof Γ L → f ∈ Γ → IsProof Γ (f :: L)
  /-- Excluded middle axiom `f ∨ ¬f`. -/
  | excludedMiddle {L : List (DMFormula V)} (f : DMFormula V) :
      IsProof Γ L → IsProof Γ (.or [f, f.neg] :: L)
  /-- Arbitrary-arity weakening, permutation, and contraction of a disjunction. -/
  | weaken {L : List (DMFormula V)} {fs gs : List (DMFormula V)} :
      IsProof Γ L → .or fs ∈ L → (∀ x ∈ fs, x ∈ gs) → IsProof Γ (.or gs :: L)
  /-- Merging a nested disjunction `fs₁ ∨ (⋁ fs₂) ∨ fs₃ ⊢ fs₁ ∨ fs₂ ∨ fs₃`. -/
  | orMerge {L : List (DMFormula V)} {fs₁ fs₂ fs₃ : List (DMFormula V)} :
      IsProof Γ L → .or (fs₁ ++ [.or fs₂] ++ fs₃) ∈ L →
      IsProof Γ (.or (fs₁ ++ fs₂ ++ fs₃) :: L)
  /-- Unmerging a disjunction `fs₁ ∨ fs₂ ∨ fs₃ ⊢ fs₁ ∨ (⋁ fs₂) ∨ fs₃`. -/
  | orUnmerge {L : List (DMFormula V)} {fs₁ fs₂ fs₃ : List (DMFormula V)} :
      IsProof Γ L → .or (fs₁ ++ fs₂ ++ fs₃) ∈ L →
      IsProof Γ (.or (fs₁ ++ [.or fs₂] ++ fs₃) :: L)
  /-- Unbounded-fan-in conjunction introduction with arbitrary side disjuncts `fs`. -/
  | andIntro {L : List (DMFormula V)} {fs gs : List (DMFormula V)} :
      IsProof Γ L → (∀ g ∈ gs, .or (g :: fs) ∈ L) →
      IsProof Γ (.or (.and gs :: fs) :: L)
  /-- Cut rule: from `a ∨ fs` and `¬a ∨ gs`, infer `fs ∨ gs`. -/
  | cut {L : List (DMFormula V)} {fs gs : List (DMFormula V)} {a : DMFormula V} :
      IsProof Γ L → .or (a :: fs) ∈ L → .or (a.neg :: gs) ∈ L →
      IsProof Γ (.or (fs ++ gs) :: L)

/-- Soundness of unbounded-fan-in De Morgan `AC⁰`-Frege proofs. -/
theorem IsProof.eval {Γ L : List (DMFormula V)} (h : IsProof Γ L) {σ : V → Bool}
    (hσ : ∀ γ ∈ Γ, γ.eval σ = true) : ∀ f ∈ L, f.eval σ = true := by
  induction h with
  | nil => exact fun _ hm => by cases hm
  | hyp _ hγ ih => exact List.forall_mem_cons.mpr ⟨hσ _ hγ, ih⟩
  | excludedMiddle g _ ih =>
    exact List.forall_mem_cons.mpr ⟨by cases hg : g.eval σ <;> simp [hg], ih⟩
  | weaken _ hmem hsub ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp (by simpa using ih _ hmem)
    exact by simpa using List.any_eq_true.mpr ⟨x, hsub x hx, hxe⟩
  | orMerge _ hmem ih | orUnmerge _ hmem ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    simpa only [DMFormula.eval_or, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false] using ih _ hmem
  | @andIntro _ fs _ _ hprem ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    simp only [DMFormula.eval_or, List.any_cons, DMFormula.eval_and, List.all_eq_true,
      Bool.or_eq_true]
    by_cases hfs : fs.any (DMFormula.eval σ) = true
    · exact Or.inr hfs
    · refine Or.inl fun g hg => ?_
      have hp := ih _ (hprem g hg)
      simp only [DMFormula.eval_or, List.any_cons, Bool.or_eq_true] at hp
      exact hp.resolve_right hfs
  | @cut _ _ _ a _ h1 h2 ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    have hp1 := ih _ h1
    have hp2 := ih _ h2
    simp only [DMFormula.eval_or, List.any_cons, List.any_append, DMFormula.eval_neg,
      Bool.or_eq_true] at hp1 hp2 ⊢
    cases ha : a.eval σ <;> simp_all

/-- Prepend a `DMFrege` proof `M` from `Δ` onto a proof `L` from `Γ`, discharging each hypothesis
`f ∈ Δ` via `hhyp` on top of any extension of `L`. -/
theorem IsProof.append_of_hyp {Γ Δ M L : List (DMFormula V)}
    (hM : IsProof Δ M) (hL : IsProof Γ L)
    (hhyp : ∀ {L' : List (DMFormula V)} {f : DMFormula V},
      IsProof Γ L' → (∀ x ∈ L, x ∈ L') → f ∈ Δ → IsProof Γ (f :: L')) :
    IsProof Γ (M ++ L) := by
  induction hM with
  | nil => exact hL
  | hyp _ hf ih => exact hhyp ih (fun _ hx => List.mem_append_right _ hx) hf
  | excludedMiddle f _ ih => exact .excludedMiddle f ih
  | weaken _ hm hsub ih => exact .weaken ih (List.mem_append_left _ hm) hsub
  | orMerge _ hm ih => exact .orMerge ih (List.mem_append_left _ hm)
  | orUnmerge _ hm ih => exact .orUnmerge ih (List.mem_append_left _ hm)
  | andIntro _ hprem ih => exact .andIntro ih fun g hg => List.mem_append_left _ (hprem g hg)
  | cut _ h1 h2 ih => exact .cut ih (List.mem_append_left _ h1) (List.mem_append_left _ h2)

/-- Concatenating two `DMFrege` proofs from the same hypotheses `Γ` yields a `DMFrege` proof. -/
theorem IsProof.append {Γ L₁ L₂ : List (DMFormula V)}
    (h₁ : IsProof Γ L₁) (h₂ : IsProof Γ L₂) : IsProof Γ (L₁ ++ L₂) :=
  h₁.append_of_hyp h₂ fun ih _ hf => .hyp ih hf

/-- Total symbol size (sum of `DMFormula.subSize`) of a `DMFrege` proof. -/
@[expose] def proofSize (L : List (DMFormula V)) : ℕ :=
  (L.map DMFormula.subSize).sum

theorem proofSize_nil : proofSize ([] : List (DMFormula V)) = 0 := rfl

@[scoped grind =] theorem proofSize_cons (f : DMFormula V) (L : List (DMFormula V)) :
    proofSize (f :: L) = f.subSize + proofSize L := rfl

theorem proofSize_append (L₁ L₂ : List (DMFormula V)) :
    proofSize (L₁ ++ L₂) = proofSize L₁ + proofSize L₂ := by
  simp [proofSize]

end DMFrege

end Cslib.Logic.PL.PHP

namespace Cslib.Logic.PL.CNF

/-- Depth-`1`, linear-line (`L.length ≤ 4 * ls.length`) simulation of Resolution proofs in
unbounded-fan-in De Morgan `AC⁰`-Frege (`PHP.DMFrege.IsProof`). -/
theorem IsProof.dmFrege {V : Type*} [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) :
    ∃ L, PHP.DMFrege.IsProof (φ.map PHP.DMFormula.ofClause) L ∧
      (∀ c ∈ ls, PHP.DMFormula.ofClause c ∈ L) ∧
      (∀ f ∈ L, f.depth ≤ 1) ∧ L.length ≤ 4 * ls.length := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp⟩
  | @mem _ c _ hc ih =>
    obtain ⟨L, hL, hmem, hdep, hlen⟩ := ih
    exact ⟨PHP.DMFormula.ofClause c :: L, hL.hyp (List.mem_map_of_mem hc), by grind,
      List.forall_mem_cons.mpr ⟨PHP.DMFormula.depth_ofClause_le c, hdep⟩, by grind⟩
  | @resolvent _ c₁ c₂ v _ hc₁ hc₂ _ _ ih =>
    obtain ⟨L, hL, hmem, hdep, hlen⟩ := ih
    let lits (c : Clause V) : List (PHP.DMFormula V) := c.map fun l => .lit l.1 l.2
    have hsub (b : Bool) (c : Clause V) :
        ∀ x ∈ lits c, x ∈ PHP.DMFormula.lit v b :: lits (c.filter (· ≠ (v, b))) := fun _ hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      by_cases hlv : l = (v, b)
      · subst hlv
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, by simp [hlv]⟩))
    have hL₁ := hL.weaken (hmem c₁ hc₁) (hsub true c₁)
    have hL₂ := hL₁.weaken (List.mem_cons_of_mem _ (hmem c₂ hc₂)) (hsub false c₂)
    have hL₃ := hL₂.cut (a := .lit v true) (gs := lits (c₂.filter (· ≠ (v, false))))
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (by simpa only [PHP.DMFormula.neg_lit, Bool.not_true] using List.mem_cons_self)
    have hres : PHP.DMFormula.ofClause (c₁.resolvent c₂ v) =
        .or (lits (c₁.filter (· ≠ (v, true))) ++ lits (c₂.filter (· ≠ (v, false)))) := by
      simp [PHP.DMFormula.ofClause, Clause.resolvent, lits, List.map_append]
    have hd := PHP.DMFormula.depth_ofClause_le (c₁.resolvent c₂ v)
    have hd1 := PHP.DMFormula.depth_ofClause_le ((v, true) :: c₁.filter (· ≠ (v, true)))
    have hd2 := PHP.DMFormula.depth_ofClause_le ((v, false) :: c₂.filter (· ≠ (v, false)))
    exact ⟨_, hL₃, by grind, by grind [PHP.DMFormula.ofClause], by grind⟩

end Cslib.Logic.PL.CNF

/-! ### Normalized translation from canonical Hilbert `Frege` (`Formula.toDM`) -/

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL.PHP
open scoped Cslib.Logic.PL.PHP.DMFormula

namespace Formula

variable {V : Type*}

/-- Translation of a canonical `Frege.Formula` (`Cslib.Logic.PL.Proposition`) into a normalized
alternating unbounded-fan-in De Morgan formula (`DMFormula`). -/
@[expose] def toDM : Formula V → DMFormula V
  | .atom v => .lit v true
  | .falsum => .or []
  | .and a b => DMFormula.mkAnd [toDM a, toDM b]
  | .or a b => DMFormula.mkOr [toDM a, toDM b]
  | .imp a b => DMFormula.mkImp (toDM a) (toDM b)

/-- Alternation depth of a canonical `Frege.Formula`, measured as the syntactic gate depth of
its normalized `IsNormal` De Morgan translation `toDM φ` (`(toDM φ).depth`, so chains of `∨`, `∧`,
or right-nested clause implications flatten to depth `1` under `toDM`). -/
@[expose] def altDepth (φ : Formula V) : ℕ :=
  (toDM φ).depth

@[simp] theorem toDM_atom (v : V) : toDM (.atom v) = .lit v true := rfl

@[simp] theorem toDM_falsum : toDM (⊥ : Formula V) = .or [] := rfl

/-- `Formula.toDM` preserves Boolean truth value under every assignment. -/
@[simp] theorem eval_toDM (σ : V → Bool) : ∀ φ : Formula V, (toDM φ).eval σ = φ.eval σ
  | .atom v => by simp [toDM]
  | .falsum => by simp [toDM]
  | .and a b => by
    simp only [toDM, DMFormula.eval_mkAnd, List.all_cons, List.all_nil, Bool.and_true,
      Proposition.eval_and_bool, eval_toDM σ a, eval_toDM σ b]
  | .or a b => by
    simp only [toDM, DMFormula.eval_mkOr, List.any_cons, List.any_nil, Bool.or_false,
      Proposition.eval_or_bool, eval_toDM σ a, eval_toDM σ b]
  | .imp a b => by
    simp only [toDM, DMFormula.eval_mkImp, Proposition.eval_imp_bool,
      eval_toDM σ a, eval_toDM σ b]

theorem isNormal_toDM (φ : Formula V) : (toDM φ).IsNormal := by
  induction φ with
  | atom v => exact .lit v true
  | falsum => exact .or (by simp) (fun _ h => by cases h) (fun _ h => by cases h)
  | and _ _ iha ihb => exact DMFormula.IsNormal.mkAnd (by grind)
  | or _ _ iha ihb => exact DMFormula.IsNormal.mkOr (by grind)
  | imp _ _ iha ihb => exact DMFormula.IsNormal.mkImp iha ihb

/-- Normalized translation `Formula.toDM` does not increase syntax-tree size. -/
theorem subSize_toDM_le : ∀ φ : Formula V, (toDM φ).subSize ≤ φ.size
  | .atom _ | .falsum => by simp [toDM, Proposition.size]
  | .or a b | .imp a b | .and a b => by
    have ha := subSize_toDM_le a
    have hb := subSize_toDM_le b
    have h2 (x y : DMFormula V) : (DMFormula.mkOr [x, y]).subSize ≤ 1 + x.subSize + y.subSize := by
      simpa [add_assoc] using DMFormula.subSize_mkOr_le [x, y]
    simp only [toDM, DMFormula.mkImp, DMFormula.mkAnd, List.map_cons, List.map_nil,
      DMFormula.subSize_neg, Proposition.size]
    first
    | exact (h2 (toDM a) (toDM b)).trans (by grind)
    | exact (h2 (toDM a).neg (toDM b)).trans (by grind)
    | exact (h2 (toDM a).neg (toDM b).neg).trans (by grind)

private theorem toDM_negFormula_neg (l : Literal V) :
    (toDM (Literal.negFormula l)).neg = .lit l.1 l.2 := by
  rcases l with ⟨v, _ | _⟩
  · simp [Literal.negFormula]
  · change (DMFormula.mkImp (.lit v true) (.or [])).neg = .lit v true
    simp [DMFormula.mkImp, DMFormula.mkOr, DMFormula.flattenOr, DMFormula.disjuncts]

theorem disjuncts_toDM_clause [DecidableEq V] (c : Clause V) :
    (toDM (Clause.toFormula c)).disjuncts = c.dedup.map fun l => .lit l.1 l.2 := by
  unfold Clause.toFormula
  suffices ∀ ls : List (Literal V),
      (toDM (imps (ls.map Literal.negFormula) ⊥)).disjuncts = ls.map fun l => .lit l.1 l.2 from
    this c.dedup
  intro ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, imps_cons]
    have hnorm : ∀ f ∈ [(toDM (Literal.negFormula l)).neg,
        toDM (imps (ls.map Literal.negFormula) ⊥)], f.IsNormal := by
      have := (isNormal_toDM (Literal.negFormula l)).neg
      have := isNormal_toDM (imps (ls.map Literal.negFormula) ⊥)
      grind
    change (DMFormula.mkOr [(toDM (Literal.negFormula l)).neg,
        toDM (imps (ls.map Literal.negFormula) ⊥)]).disjuncts = _
    rw [DMFormula.disjuncts_mkOr_of_isNormal hnorm]
    simp only [DMFormula.flattenOr, List.append_nil, toDM_negFormula_neg, ih]
    rfl

/-- Every CNF clause translated by `Clause.toFormula` has alternation depth at most `1`,
independently of the number of literals in the clause. -/
theorem altDepth_toFormula_clause_le [DecidableEq V] (c : Clause V) :
    altDepth (Clause.toFormula c) ≤ 1 := by
  have hdisj := disjuncts_toDM_clause c
  unfold altDepth
  cases hf : toDM (Clause.toFormula c) with
  | lit _ _ => simp
  | or fs =>
    rw [hf, DMFormula.disjuncts] at hdisj
    refine DMFormula.depth_or_le fun g hg => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp (hdisj ▸ hg)
    simp
  | and fs =>
    rw [hf] at hdisj
    obtain ⟨_, -, hEq⟩ := List.mem_map.mp
      (hdisj ▸ List.mem_cons_self : DMFormula.and fs ∈ c.dedup.map fun l => .lit l.1 l.2)
    cases hEq

end Formula

/-! ### Three-variable tautology schemas for Hilbert `Frege` axioms -/

private def hasAtom {α : Type*} [DecidableEq α] (j : α) : Proposition α → Bool
  | .atom i => i == j
  | .falsum => false
  | .and x y | .or x y | .imp x y => hasAtom j x || hasAtom j y

private theorem depth_le_mkOr_pair {V : Type*} {a b : DMFormula V}
    (ha : a.IsNormal) (hb : b.IsNormal) :
    a.depth ≤ (DMFormula.mkOr [a, b]).depth ∧ b.depth ≤ (DMFormula.mkOr [a, b]).depth :=
  ⟨DMFormula.depth_le_mkOr ha List.mem_cons_self,
    DMFormula.depth_le_mkOr hb (List.mem_cons_of_mem _ List.mem_cons_self)⟩

private theorem size_and_altDepth_le_of_hasAtom {α V : Type*} [DecidableEq α]
    {σ : α → Formula V} {j : α} {P : Proposition α} (h : hasAtom j P = true) :
    (σ j).size ≤ (P.subst σ).size ∧ Formula.altDepth (σ j) ≤ Formula.altDepth (P.subst σ) := by
  induction P with
  | atom _ =>
    simp only [hasAtom, beq_iff_eq] at h
    exact h ▸ ⟨le_rfl, le_rfl⟩
  | falsum => cases h
  | or x y ihx ihy =>
    have hd := depth_le_mkOr_pair (Formula.isNormal_toDM (x.subst σ))
      (Formula.isNormal_toDM (y.subst σ))
    simp only [hasAtom, Bool.or_eq_true, subst_or, Proposition.size, Formula.altDepth,
      Formula.toDM] at h ihx ihy ⊢
    grind
  | imp x y ihx ihy =>
    have hd := depth_le_mkOr_pair (Formula.isNormal_toDM (x.subst σ)).neg
      (Formula.isNormal_toDM (y.subst σ))
    simp only [hasAtom, Bool.or_eq_true, subst_imp, Proposition.size, Formula.altDepth,
      Formula.toDM, DMFormula.mkImp, DMFormula.depth_neg] at h hd ihx ihy ⊢
    grind
  | and x y ihx ihy =>
    have hd := depth_le_mkOr_pair (Formula.isNormal_toDM (x.subst σ)).neg
      (Formula.isNormal_toDM (y.subst σ)).neg
    simp only [hasAtom, Bool.or_eq_true, subst_and, Proposition.size, Formula.altDepth,
      Formula.toDM, DMFormula.mkAnd, List.map_cons, List.map_nil,
      DMFormula.depth_neg] at h hd ihx ihy ⊢
    grind

private def env3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

private theorem exists_schema_of_taut {V : Type*} (P : Proposition (Fin 3)) (A B C : Formula V)
    (hsz : P.size ≤ 14) (htaut : ∀ a b c : Bool, P.eval (env3 a b c) = true)
    (hocc : ∀ i : Fin 3, ∃ j : Fin 3, hasAtom j P = true ∧ env3 A B C i = env3 A B C j) :
    ∃ (P' : Proposition (Fin 3)) (σ : Fin 3 → Formula V),
      P.subst (env3 A B C) = P'.subst σ ∧ P'.size ≤ 14 ∧
        (∀ val : Fin 3 → Bool, P'.eval val = true) ∧
        ∀ i : Fin 3, (σ i).size ≤ (P.subst (env3 A B C)).size ∧
          Formula.altDepth (σ i) ≤ Formula.altDepth (P.subst (env3 A B C)) :=
  ⟨P, env3 A B C, rfl, hsz, fun val => by
      have hEq : val = env3 (val 0) (val 1) (val 2) := funext fun | 0 | 1 | 2 => rfl
      rw [hEq]
      exact htaut (val 0) (val 1) (val 2),
    fun i => let ⟨_, hj, hij⟩ := hocc i; hij ▸ size_and_altDepth_le_of_hasAtom hj⟩

/-- Every canonical Hilbert `Frege` axiom is a substitution instance of a 3-variable propositional
tautology schema of size at most `14`, with every substituted argument bounded in size and
alternation depth by the axiom itself. -/
theorem IsAxiom.exists_schema {V : Type*} {φ : Formula V} (hax : IsAxiom φ) :
    ∃ (P : Proposition (Fin 3)) (σ : Fin 3 → Formula V),
      φ = P.subst σ ∧ P.size ≤ 14 ∧ (∀ val : Fin 3 → Bool, P.eval val = true) ∧
        ∀ i : Fin 3, (σ i).size ≤ φ.size ∧ Formula.altDepth (σ i) ≤ Formula.altDepth φ := by
  have mk2 (P : Proposition (Fin 3)) (A B : Formula V) (hsz : P.size ≤ 14 := by decide)
      (ht : ∀ a b c : Bool, P.eval (env3 a b c) = true := by decide)
      (h0 : hasAtom 0 P = true := by decide) (h1 : hasAtom 1 P = true := by decide) :=
    exists_schema_of_taut P A B A hsz ht
      fun | 0 => ⟨0, h0, rfl⟩ | 1 => ⟨1, h1, rfl⟩ | 2 => ⟨0, h0, rfl⟩
  have mk3 (P : Proposition (Fin 3)) (A B C : Formula V) (hsz : P.size ≤ 14 := by decide)
      (ht : ∀ a b c : Bool, P.eval (env3 a b c) = true := by decide)
      (h0 : hasAtom 0 P = true := by decide) (h1 : hasAtom 1 P = true := by decide)
      (h2 : hasAtom 2 P = true := by decide) :=
    exists_schema_of_taut P A B C hsz ht
      fun | 0 => ⟨0, h0, rfl⟩ | 1 => ⟨1, h1, rfl⟩ | 2 => ⟨2, h2, rfl⟩
  cases hax with
  | k A B => exact mk2 (.imp (.atom 0) (.imp (.atom 1) (.atom 0))) A B
  | s A B C =>
    exact mk3 (.imp (.imp (.atom 0) (.imp (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 0) (.atom 1)) (.imp (.atom 0) (.atom 2)))) A B C
  | dne A =>
    exact exists_schema_of_taut (.imp (.imp (.imp (.atom 0) .falsum) .falsum) (.atom 0)) A A A
      (by decide) (by decide) fun | 0 | 1 | 2 => ⟨0, by decide, rfl⟩
  | andElimL A B => exact mk2 (.imp (.and (.atom 0) (.atom 1)) (.atom 0)) A B
  | andElimR A B => exact mk2 (.imp (.and (.atom 0) (.atom 1)) (.atom 1)) A B
  | andIntro A B => exact mk2 (.imp (.atom 0) (.imp (.atom 1) (.and (.atom 0) (.atom 1)))) A B
  | orIntroL A B => exact mk2 (.imp (.atom 0) (.or (.atom 0) (.atom 1))) A B
  | orIntroR A B => exact mk2 (.imp (.atom 1) (.or (.atom 0) (.atom 1))) A B
  | orElim A B C =>
    exact mk3 (.imp (.imp (.atom 0) (.atom 2))
      (.imp (.imp (.atom 1) (.atom 2)) (.imp (.or (.atom 0) (.atom 1)) (.atom 2)))) A B C

end Cslib.Logic.PL.Frege
