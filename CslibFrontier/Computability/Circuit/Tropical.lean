/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.NAry

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tropical Polynomials and Tropical Circuits

Formalizes tropical `(max, +)` (and dual `(min, +)`) monomials, formal polynomial expressions
`TropPoly`, semantic monomial-set equivalence `TropPoly.Equiv`, characteristic valuations `charVal`,
equivalence of multilinear tropical polynomials via pointwise real valuations, DAG tropical circuits
`TropCircuit`, variable projection `TropCircuit.mapVars`, and balanced and degree-balanced
rectangle decompositions for multilinear tropical circuits.

## Provenance

The rectangle decompositions (`TropCircuit.balanced_rect_decomp` and
`TropCircuit.degreeBalanced_rect_decomp`) formalize the standard greedy threshold-gate
decomposition for multilinear and homogeneous tropical `(max, +)` circuits via live-gate masks
(related to the balanced decomposition for tropical circuits in Stasys Jukna's tropical circuit
notes, e.g., Lemma 4.16; the present formalization operates directly on formal monomial sets and
does not claim a verbatim match to a specific numbered lemma).
-/

public section

namespace Cslib.Circuits.Tropical

section Monomials

variable {Var : Type*}

/-- A tropical monomial over variable type `Var` is a finitely supported exponent map
`Var →₀ ℕ`. -/
abbrev TropMonomial (Var : Type*) := Var →₀ ℕ

/-- Degree of a monomial `m` (sum of exponents). -/
@[expose] def monomialDeg (m : TropMonomial Var) : ℕ :=
  m.sum fun _ e => e

/-- A monomial is multilinear if every variable occurs with exponent at most `1`. -/
@[expose] def IsMultilinearMonomial (m : TropMonomial Var) : Prop :=
  ∀ x, m x ≤ 1

/-- Characteristic valuation `χ_m` of a monomial `m`: `1` on `m.support`, `-1` elsewhere. -/
@[expose] noncomputable def charVal [DecidableEq Var] (m : TropMonomial Var) (x : Var) : ℝ :=
  if x ∈ m.support then 1 else -1

/-- Tropical `(max, +)` evaluation of a monomial `m` at valuation `v : Var → ℝ`. -/
@[expose] noncomputable def evalMonomial (m : TropMonomial Var) (v : Var → ℝ) : ℝ :=
  m.sum fun x e => (e : ℝ) * v x

@[simp]
theorem evalMonomial_zero (v : Var → ℝ) : evalMonomial (0 : TropMonomial Var) v = 0 := by
  simp [evalMonomial]

@[simp]
theorem evalMonomial_single (x : Var) (v : Var → ℝ) :
    evalMonomial (Finsupp.single x 1) v = v x := by
  simp [evalMonomial]

theorem evalMonomial_add (m₁ m₂ : TropMonomial Var) (v : Var → ℝ) :
    evalMonomial (m₁ + m₂) v = evalMonomial m₁ v + evalMonomial m₂ v := by
  classical
  simp only [evalMonomial]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

/-- A multilinear monomial is uniquely determined by its support. -/
theorem IsMultilinearMonomial.eq_of_support_eq {m₁ m₂ : TropMonomial Var}
    (h₁ : IsMultilinearMonomial m₁) (h₂ : IsMultilinearMonomial m₂)
    (hsup : m₁.support = m₂.support) : m₁ = m₂ := by
  ext x
  by_cases hx : x ∈ m₁.support
  · have hx2 : x ∈ m₂.support := hsup ▸ hx
    rw [Finsupp.mem_support_iff] at hx hx2
    have h1 := h₁ x
    have h2 := h₂ x
    omega
  · have hx2 : x ∉ m₂.support := hsup ▸ hx
    rw [Finsupp.notMem_support_iff] at hx hx2
    rw [hx, hx2]

/-- On `χ_m`, `m` evaluates to `|m.support|` when `m` is multilinear. -/
theorem evalMonomial_charVal_self [DecidableEq Var] {m : TropMonomial Var}
    (hm : IsMultilinearMonomial m) :
    evalMonomial m (charVal m) = m.support.card := by
  rw [evalMonomial, Finsupp.sum]
  have hterm : ∀ x ∈ m.support, (m x : ℝ) * charVal m x = 1 := by
    intro x hx
    have hle := hm x
    rw [Finsupp.mem_support_iff] at hx
    have h1 : m x = 1 := by omega
    simp [h1, charVal, Finsupp.mem_support_iff.mpr hx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For multilinear `m'`, `evalMonomial m' (charVal m) < |m.support|` whenever `m' ≠ m`. -/
theorem evalMonomial_charVal_lt_of_ne [DecidableEq Var] {m m' : TropMonomial Var}
    (hm : IsMultilinearMonomial m) (hm' : IsMultilinearMonomial m') (hne : m' ≠ m) :
    evalMonomial m' (charVal m) < m.support.card := by
  have hsupp_ne : m'.support ≠ m.support := fun h =>
    hne (IsMultilinearMonomial.eq_of_support_eq hm' hm h)
  have hsum : evalMonomial m' (charVal m) =
      ∑ x ∈ m'.support, (if x ∈ m.support then (1 : ℝ) else -1) := by
    rw [evalMonomial, Finsupp.sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle := hm' x
    rw [Finsupp.mem_support_iff] at hx
    have h1 : m' x = 1 := by omega
    simp [h1, charVal]
  rw [hsum]
  have hsplit : ∑ x ∈ m'.support, (if x ∈ m.support then (1 : ℝ) else -1) =
      ((m'.support ∩ m.support).card : ℝ) - ((m'.support \ m.support).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not m'.support (fun x => x ∈ m.support)]
    have h1 : ∑ x ∈ m'.support.filter (fun x => x ∈ m.support),
        (if x ∈ m.support then (1 : ℝ) else -1) =
        ((m'.support ∩ m.support).card : ℝ) := by
      have hf : m'.support.filter (fun x => x ∈ m.support) = m'.support ∩ m.support := by
        ext x; simp
      rw [hf, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun x hx => ?_]
      · simp
      · split_ifs with hmem
        · rfl
        · exact absurd (Finset.mem_inter.mp hx).2 hmem
    have h2 : ∑ x ∈ m'.support.filter (fun x => x ∉ m.support),
        (if x ∈ m.support then (1 : ℝ) else -1) =
        -((m'.support \ m.support).card : ℝ) := by
      have hf : m'.support.filter (fun x => x ∉ m.support) = m'.support \ m.support := by
        ext x; simp
      rw [hf, Finset.sum_congr rfl (g := fun _ => (-1 : ℝ)) fun x hx => ?_]
      · simp
      · split_ifs with hmem
        · exact absurd hmem (Finset.mem_sdiff.mp hx).2
        · rfl
    rw [h1, h2]
    ring
  rw [hsplit]
  have hinter : (m'.support ∩ m.support).card ≤ m.support.card :=
    Finset.card_le_card Finset.inter_subset_right
  by_cases hs : m'.support ⊆ m.support
  · have hss : m'.support ⊂ m.support := lt_of_le_of_ne hs hsupp_ne
    have hlt : (m'.support ∩ m.support).card < m.support.card := by
      rw [Finset.inter_eq_left.mpr hs]
      exact Finset.card_lt_card hss
    have hdiff : (m'.support \ m.support).card = 0 := by
      simp [Finset.sdiff_eq_empty_iff_subset.mpr hs]
    rw [hdiff, Nat.cast_zero, sub_zero]
    exact Nat.cast_lt.mpr hlt
  · obtain ⟨x, hx', hnx⟩ := Finset.not_subset.mp hs
    have hpos : 0 < (m'.support \ m.support).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx', hnx⟩⟩
    cast_linarith

/-- Indicator monomial of a finite set `S : Finset Var`. -/
@[expose] noncomputable def finsetMonomial (S : Finset Var) : TropMonomial Var :=
  ∑ x ∈ S, Finsupp.single x 1

theorem finsetMonomial_apply [DecidableEq Var] (S : Finset Var) (x : Var) :
    finsetMonomial S x = if x ∈ S then 1 else 0 := by
  classical
  rw [finsetMonomial, sum_apply]
  split_ifs with hx
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [Ne.symm hyx]
    · intro hnx
      exact absurd hx hnx
  · refine Finset.sum_eq_zero fun y hy => ?_
    have hyx : y ≠ x := fun h => hx (h ▸ hy)
    simp [hyx]

theorem finsetMonomial_support (S : Finset Var) :
    (finsetMonomial S).support = S := by
  classical
  ext x
  simp [Finsupp.mem_support_iff, finsetMonomial_apply]

theorem isMultilinear_finsetMonomial (S : Finset Var) :
    IsMultilinearMonomial (finsetMonomial S) := by
  classical
  intro x
  rw [finsetMonomial_apply]
  split_ifs <;> omega

theorem finsetMonomial_inj : Function.Injective (finsetMonomial (Var := Var)) := by
  intro S₁ S₂ h
  have := congrArg Finsupp.support h
  rwa [finsetMonomial_support, finsetMonomial_support] at this

theorem evalMonomial_finsetMonomial (S : Finset Var) (v : Var → ℝ) :
    evalMonomial (finsetMonomial S) v = ∑ x ∈ S, v x := by
  classical
  rw [evalMonomial, Finsupp.sum, finsetMonomial_support]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [finsetMonomial_apply, hx]

theorem monomialDeg_eq_sum (m : TropMonomial Var) :
    monomialDeg m = ∑ x ∈ m.support, m x := rfl

end Monomials

section Polynomials

variable {Var : Type*}

/-- Formal tropical polynomial expression in the `(max, +)` semiring (non-empty sum-product
of constant `0` and variables). -/
inductive TropPoly (Var : Type*) where
  | constZero : TropPoly Var
  | var : Var → TropPoly Var
  | add : TropPoly Var → TropPoly Var → TropPoly Var
  | mul : TropPoly Var → TropPoly Var → TropPoly Var
  deriving DecidableEq

open Classical in
/-- The finset of distinct monomials appearing in a formal tropical polynomial `p`. -/
@[expose] noncomputable def TropPoly.monomialSet (p : TropPoly Var) :
    Finset (TropMonomial Var) :=
  match p with
  | .constZero => {0}
  | .var x => {Finsupp.single x 1}
  | .add p q => p.monomialSet ∪ q.monomialSet
  | .mul p q => Finset.image₂ (· + ·) p.monomialSet q.monomialSet

theorem TropPoly.monomialSet_nonempty (p : TropPoly Var) : p.monomialSet.Nonempty := by
  classical
  induction p with
  | constZero => exact ⟨0, Finset.mem_singleton_self 0⟩
  | var x => exact ⟨Finsupp.single x 1, Finset.mem_singleton_self _⟩
  | add p q ihp _ => exact ihp.mono Finset.subset_union_left
  | mul p q ihp ihq =>
    obtain ⟨m₁, hm₁⟩ := ihp
    obtain ⟨m₂, hm₂⟩ := ihq
    exact ⟨m₁ + m₂, Finset.mem_image₂.mpr ⟨m₁, hm₁, m₂, hm₂, rfl⟩⟩

/-- Monomial membership `m ∈ p`. -/
@[expose] def TropPoly.MemMonomial (m : TropMonomial Var) (p : TropPoly Var) : Prop :=
  m ∈ p.monomialSet

/-- Size `|p|` of a tropical polynomial: number of distinct monomials `m ∈ p`. -/
@[expose] noncomputable def TropPoly.size (p : TropPoly Var) : ℕ :=
  p.monomialSet.card

/-- Support `sup(p)` of a tropical polynomial `p`. -/
@[expose] noncomputable def TropPoly.sup [DecidableEq Var] (p : TropPoly Var) : Finset Var :=
  p.monomialSet.biUnion Finsupp.support

/-- Inclusion `p ⊆ q` of monomial sets. -/
@[expose] def TropPoly.Subset (p q : TropPoly Var) : Prop :=
  p.monomialSet ⊆ q.monomialSet

/-- Semantic equivalence `p ≃ q` iff `p ⊆ q` and `q ⊆ p`. -/
@[expose] def TropPoly.Equiv (p q : TropPoly Var) : Prop :=
  p.Subset q ∧ q.Subset p

theorem TropPoly.equiv_iff_monomialSet_eq {p q : TropPoly Var} :
    p.Equiv q ↔ p.monomialSet = q.monomialSet :=
  ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => ⟨h.subset, h.symm.subset⟩⟩

/-- A tropical polynomial `p` is multilinear if all its monomials are multilinear. -/
@[expose] def TropPoly.IsMultilinear (p : TropPoly Var) : Prop :=
  ∀ m ∈ p.monomialSet, IsMultilinearMonomial m

/-- A tropical polynomial `p` is homogeneous if all its monomials have a common degree `d`. -/
@[expose] def TropPoly.IsHomogeneous (p : TropPoly Var) : Prop :=
  ∃ d : ℕ, ∀ m ∈ p.monomialSet, monomialDeg m = d

/-- Evaluation of a formal tropical polynomial in the `(max, +)` semiring. -/
@[expose] noncomputable def TropPoly.eval (p : TropPoly Var) (v : Var → ℝ) : ℝ :=
  match p with
  | .constZero => 0
  | .var x => v x
  | .add p q => max (p.eval v) (q.eval v)
  | .mul p q => p.eval v + q.eval v

@[simp]
theorem TropPoly.eval_constZero (v : Var → ℝ) :
    (TropPoly.constZero : TropPoly Var).eval v = 0 := rfl

@[simp]
theorem TropPoly.eval_var (x : Var) (v : Var → ℝ) :
    (TropPoly.var x).eval v = v x := rfl

@[simp]
theorem TropPoly.eval_add (p q : TropPoly Var) (v : Var → ℝ) :
    (TropPoly.add p q).eval v = max (p.eval v) (q.eval v) := rfl

@[simp]
theorem TropPoly.eval_mul (p q : TropPoly Var) (v : Var → ℝ) :
    (TropPoly.mul p q).eval v = p.eval v + q.eval v := rfl

/-- Evaluation of a formal tropical polynomial in the `(min, +)` semiring. -/
@[expose] noncomputable def TropPoly.evalMin (p : TropPoly Var) (v : Var → ℝ) : ℝ :=
  match p with
  | .constZero => 0
  | .var x => v x
  | .add p q => min (p.evalMin v) (q.evalMin v)
  | .mul p q => p.evalMin v + q.evalMin v

theorem TropPoly.evalMin_eq_neg_eval (p : TropPoly Var) (v : Var → ℝ) :
    p.evalMin v = -(p.eval (fun x => -v x)) := by
  induction p with
  | constZero => simp [TropPoly.evalMin, TropPoly.eval]
  | var x => simp [TropPoly.evalMin, TropPoly.eval]
  | add p q ihp ihq =>
    simp only [TropPoly.evalMin, TropPoly.eval, ihp, ihq]
    rw [← min_neg_neg]
  | mul p q ihp ihq =>
    simp only [TropPoly.evalMin, TropPoly.eval, ihp, ihq]
    ring

/-- Evaluation equals the maximum of `evalMonomial m v` over `m ∈ p.monomialSet`. -/
theorem TropPoly.eval_eq_sup' (p : TropPoly Var) (v : Var → ℝ) :
    p.eval v = p.monomialSet.sup' p.monomialSet_nonempty (fun m => evalMonomial m v) := by
  classical
  induction p with
  | constZero => simp [TropPoly.eval, TropPoly.monomialSet]
  | var x => simp [TropPoly.eval, TropPoly.monomialSet]
  | add p q ihp ihq =>
    simp only [TropPoly.eval, TropPoly.monomialSet, ihp, ihq]
    rw [Finset.sup'_union]
  | mul p q ihp ihq =>
    simp only [TropPoly.eval, TropPoly.monomialSet, ihp, ihq]
    apply le_antisymm
    · obtain ⟨m₁, hm₁, hmax₁⟩ := Finset.exists_mem_eq_sup' p.monomialSet_nonempty
        (fun m => evalMonomial m v)
      obtain ⟨m₂, hm₂, hmax₂⟩ := Finset.exists_mem_eq_sup' q.monomialSet_nonempty
        (fun m => evalMonomial m v)
      rw [hmax₁, hmax₂, ← evalMonomial_add]
      exact Finset.le_sup' (fun m => evalMonomial m v)
        (Finset.mem_image₂.mpr ⟨m₁, hm₁, m₂, hm₂, rfl⟩)
    · rw [Finset.sup'_le_iff]
      intro m hm
      rcases Finset.mem_image₂.mp hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      rw [evalMonomial_add]
      exact add_le_add
        (Finset.le_sup' (fun m => evalMonomial m v) hm₁)
        (Finset.le_sup' (fun m => evalMonomial m v) hm₂)

/-- For multilinear tropical polynomials `f` and `g`, `f.Equiv g` holds if and only if
`f.eval v = g.eval v` for all valuations `v : Var → ℝ`. -/
theorem TropPoly.equiv_iff_forall_eval_eq_of_isMultilinear {f g : TropPoly Var}
    (hf : f.IsMultilinear) (hg : g.IsMultilinear) :
    f.Equiv g ↔ ∀ v : Var → ℝ, f.eval v = g.eval v := by
  classical
  have hsub : ∀ {p q : TropPoly Var}, p.IsMultilinear → q.IsMultilinear →
      (∀ v : Var → ℝ, p.eval v = q.eval v) → p.monomialSet ⊆ q.monomialSet := by
    intro p q hp hq hval m hm
    by_contra hnq
    have heval_p : p.eval (charVal m) = m.support.card := by
      rw [TropPoly.eval_eq_sup']
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro m' hm'
        by_cases hmeq : m' = m
        · rw [hmeq, evalMonomial_charVal_self (hp m hm)]
        · exact (evalMonomial_charVal_lt_of_ne (hp m hm) (hp m' hm') hmeq).le
      · rw [← evalMonomial_charVal_self (hp m hm)]
        exact Finset.le_sup' (fun x => evalMonomial x (charVal m)) hm
    have heval_q : q.eval (charVal m) < m.support.card := by
      rw [TropPoly.eval_eq_sup', Finset.sup'_lt_iff]
      intro m' hm'
      have hne : m' ≠ m := fun h => hnq (h ▸ hm')
      exact evalMonomial_charVal_lt_of_ne (hp m hm) (hq m' hm') hne
    linarith [hval (charVal m)]
  constructor
  · intro heq v
    rw [TropPoly.eval_eq_sup', TropPoly.eval_eq_sup']
    have hset : f.monomialSet = g.monomialSet := TropPoly.equiv_iff_monomialSet_eq.mp heq
    simp [hset]
  · intro hval
    exact ⟨hsub hf hg hval, hsub hg hf fun v => (hval v).symm⟩

/-- Power `x^e` in the `(max, +)` tropical semiring (`x^0 = constZero`). -/
@[expose] noncomputable def TropPoly.varPow (x : Var) : ℕ → TropPoly Var
  | 0 => .constZero
  | e + 1 => .mul (.var x) (TropPoly.varPow x e)

/-- Build a formal `TropPoly` from a monomial `m`. -/
@[expose] noncomputable def TropPoly.ofMonomial (m : TropMonomial Var) : TropPoly Var :=
  m.support.toList.foldl (fun acc x => .mul acc (TropPoly.varPow x (m x))) .constZero

end Polynomials

section Circuits

variable {Var : Type*}

/-- A gate in a topologically ordered tropical circuit of size `n`. -/
inductive TropGate (Var : Type*) (n : ℕ) (i : Fin n) where
  | constZero : TropGate Var n i
  | var : Var → TropGate Var n i
  | maxGate : (u v : Fin n) → u.val < i.val → v.val < i.val → TropGate Var n i
  | plusGate : (u v : Fin n) → u.val < i.val → v.val < i.val → TropGate Var n i

/-- A tropical circuit (DAG in topological order) with `size ≥ 1` nodes and designated `output`. -/
structure TropCircuit (Var : Type*) where
  /-- Number of gates (nodes) in the circuit. -/
  size : ℕ
  size_pos : 0 < size
  /-- Topological gate specification for each node `i < size`. -/
  gates : ∀ i : Fin size, TropGate Var size i
  /-- Designated output node of the circuit. -/
  output : Fin size

/-- Semantic polynomial `B_w` calculated at node `w` of `Γ`. -/
@[expose] def TropCircuit.belowPoly (Γ : TropCircuit Var) (w : Fin Γ.size) : TropPoly Var :=
  match Γ.gates w with
  | .constZero => .constZero
  | .var x => .var x
  | .maxGate u v _hu _hv => .add (Γ.belowPoly u) (Γ.belowPoly v)
  | .plusGate u v _hu _hv => .mul (Γ.belowPoly u) (Γ.belowPoly v)
termination_by w.val
decreasing_by all_goals simp_wf; assumption

theorem TropCircuit.belowPoly_eq (Γ : TropCircuit Var) (w : Fin Γ.size) :
    Γ.belowPoly w =
      match Γ.gates w with
      | .constZero => .constZero
      | .var x => .var x
      | .maxGate u v _ _ => .add (Γ.belowPoly u) (Γ.belowPoly v)
      | .plusGate u v _ _ => .mul (Γ.belowPoly u) (Γ.belowPoly v) := by
  conv_lhs => rw [TropCircuit.belowPoly]

@[simp]
theorem TropCircuit.belowPoly_constZero {Γ : TropCircuit Var} {w : Fin Γ.size}
    (h : Γ.gates w = .constZero) : Γ.belowPoly w = .constZero := by
  rw [belowPoly_eq, h]

@[simp]
theorem TropCircuit.belowPoly_var {Γ : TropCircuit Var} {w : Fin Γ.size} {x : Var}
    (h : Γ.gates w = .var x) : Γ.belowPoly w = .var x := by
  rw [belowPoly_eq, h]

theorem TropCircuit.belowPoly_max {Γ : TropCircuit Var} {w u v : Fin Γ.size}
    {hu : u.val < w.val} {hv : v.val < w.val}
    (h : Γ.gates w = .maxGate u v hu hv) :
    Γ.belowPoly w = .add (Γ.belowPoly u) (Γ.belowPoly v) := by
  rw [belowPoly_eq, h]

theorem TropCircuit.belowPoly_plus {Γ : TropCircuit Var} {w u v : Fin Γ.size}
    {hu : u.val < w.val} {hv : v.val < w.val}
    (h : Γ.gates w = .plusGate u v hu hv) :
    Γ.belowPoly w = .mul (Γ.belowPoly u) (Γ.belowPoly v) := by
  rw [belowPoly_eq, h]

/-- Output polynomial of a tropical circuit `Γ`. -/
@[expose] def TropCircuit.outputPoly (Γ : TropCircuit Var) : TropPoly Var :=
  Γ.belowPoly Γ.output

/-- Evaluation of a tropical circuit `Γ` in the `(max, +)` semiring. -/
@[expose] noncomputable def TropCircuit.eval (Γ : TropCircuit Var) (v : Var → ℝ) : ℝ :=
  Γ.outputPoly.eval v

/-- Evaluation of a tropical circuit `Γ` in the `(min, +)` semiring. -/
@[expose] noncomputable def TropCircuit.evalMin (Γ : TropCircuit Var) (v : Var → ℝ) : ℝ :=
  Γ.outputPoly.evalMin v

/-- A tropical circuit `Γ` calculates polynomial `f` iff `Γ.eval v = f.eval v` for all `v`. -/
@[expose] def TropCircuit.Calculates (Γ : TropCircuit Var) (f : TropPoly Var) : Prop :=
  ∀ v : Var → ℝ, Γ.eval v = f.eval v

/-- A tropical circuit `Γ` calculates `f` in `(min, +)` iff `Γ.evalMin v = f.evalMin v` for all
`v`. -/
@[expose] def TropCircuit.CalculatesMin (Γ : TropCircuit Var) (f : TropPoly Var) : Prop :=
  ∀ v : Var → ℝ, Γ.evalMin v = f.evalMin v

theorem TropCircuit.calculatesMin_iff_calculates {Γ : TropCircuit Var} {f : TropPoly Var} :
    Γ.CalculatesMin f ↔ Γ.Calculates f := by
  constructor
  · intro h v
    have hv := h (fun x => -v x)
    simp only [TropCircuit.evalMin, TropPoly.evalMin_eq_neg_eval] at hv
    simpa [TropCircuit.eval] using neg_inj.mp hv
  · intro h v
    simp only [TropCircuit.evalMin, TropPoly.evalMin_eq_neg_eval]
    have hv := h (fun x => -v x)
    simp only [TropCircuit.eval] at hv
    rw [hv]

/-- For multilinear tropical polynomials `f` and `g`, if `Γ` calculates `f`, then `Γ`
calculates `g` if and only if `f.Equiv g`. -/
theorem TropCircuit.calculates_iff_equiv_of_isMultilinear {Γ : TropCircuit Var} {f g : TropPoly Var}
    (hf : f.IsMultilinear) (hg : g.IsMultilinear) (hcalc : Γ.Calculates f) :
    Γ.Calculates g ↔ f.Equiv g := by
  rw [TropPoly.equiv_iff_forall_eval_eq_of_isMultilinear hf hg]
  constructor
  · intro h v
    rw [← hcalc v, h v]
  · intro h v
    rw [hcalc v, h v]

theorem TropPoly.isMultilinear_of_forall_eval_eq {p q : TropPoly Var}
    (hq : q.IsMultilinear) (heval : ∀ v : Var → ℝ, p.eval v = q.eval v) :
    p.IsMultilinear := by
  classical
  intro m hm x₀
  by_contra hgt
  have hge2 : 2 ≤ m x₀ := by omega
  let v : Var → ℝ := fun x => if x = x₀ then 1 else 0
  have heval_m : (2 : ℝ) ≤ evalMonomial m v := by
    rw [evalMonomial, Finsupp.sum]
    have hx₀ : x₀ ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hx₀]
    have hrest : ∑ x ∈ m.support.erase x₀, (m x : ℝ) * v x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
      simp [v, hne]
    rw [hrest, add_zero]
    have hm_real : (2 : ℝ) ≤ (m x₀ : ℝ) := by exact_mod_cast hge2
    simpa [v] using hm_real
  have hp_ge : (2 : ℝ) ≤ p.eval v := by
    rw [TropPoly.eval_eq_sup']
    exact le_trans heval_m (Finset.le_sup' (fun m' => evalMonomial m' v) hm)
  have hq_le : q.eval v ≤ 1 := by
    rw [TropPoly.eval_eq_sup', Finset.sup'_le_iff]
    intro m' hm'
    rw [evalMonomial, Finsupp.sum]
    by_cases hx₀ : x₀ ∈ m'.support
    · rw [← Finset.add_sum_erase _ _ hx₀]
      have hrest : ∑ x ∈ m'.support.erase x₀, (m' x : ℝ) * v x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
        simp [v, hne]
      rw [hrest, add_zero]
      have hm'_real : (m' x₀ : ℝ) ≤ 1 := by exact_mod_cast hq m' hm' x₀
      simpa [v] using hm'_real
    · have hzero : ∑ x ∈ m'.support, (m' x : ℝ) * v x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
        simp [v, hne]
      rw [hzero]
      norm_num
  linarith [heval v]

theorem TropCircuit.outputPoly_equiv_of_calculates {Γ : TropCircuit Var} {f : TropPoly Var}
    (hcalc : Γ.Calculates f) (hf : f.IsMultilinear) :
    Γ.outputPoly.Equiv f :=
  (TropPoly.equiv_iff_forall_eval_eq_of_isMultilinear
    (TropPoly.isMultilinear_of_forall_eval_eq hf hcalc) hf).mpr hcalc

/-- Support `sup(S)` of a finset `S` of monomials. -/
@[expose] def monomialFinsetSup [DecidableEq Var] (S : Finset (TropMonomial Var)) : Finset Var :=
  S.biUnion Finsupp.support

theorem mem_monomialFinsetSup [DecidableEq Var] {S : Finset (TropMonomial Var)} {x : Var} :
    x ∈ monomialFinsetSup S ↔ ∃ m ∈ S, x ∈ m.support :=
  Finset.mem_biUnion

@[simp]
theorem monomialFinsetSup_singleton_zero [DecidableEq Var] :
    monomialFinsetSup ({0} : Finset (TropMonomial Var)) = ∅ := by
  ext x
  simp [monomialFinsetSup]

/-- Product of two finsets of monomials `S₁ · S₂`. -/
@[expose] noncomputable def monomialFinsetMul [DecidableEq Var]
    (S₁ S₂ : Finset (TropMonomial Var)) : Finset (TropMonomial Var) :=
  Finset.image₂ (· + ·) S₁ S₂

theorem mem_monomialFinsetMul [DecidableEq Var]
    {S₁ S₂ : Finset (TropMonomial Var)} {m : TropMonomial Var} :
    m ∈ monomialFinsetMul S₁ S₂ ↔ ∃ m₁ ∈ S₁, ∃ m₂ ∈ S₂, m₁ + m₂ = m :=
  Finset.mem_image₂

@[simp]
theorem monomialFinsetMul_empty_left [DecidableEq Var] (S : Finset (TropMonomial Var)) :
    monomialFinsetMul ∅ S = ∅ := by
  ext m; simp [mem_monomialFinsetMul]

@[simp]
theorem monomialFinsetMul_empty_right [DecidableEq Var] (S : Finset (TropMonomial Var)) :
    monomialFinsetMul S ∅ = ∅ := by
  ext m; simp [mem_monomialFinsetMul]

theorem monomialFinsetSup_union [DecidableEq Var] (S₁ S₂ : Finset (TropMonomial Var)) :
    monomialFinsetSup (S₁ ∪ S₂) = monomialFinsetSup S₁ ∪ monomialFinsetSup S₂ := by
  rw [monomialFinsetSup, Finset.union_biUnion]
  rfl

theorem monomialFinsetSup_mul_subset [DecidableEq Var] (S₁ S₂ : Finset (TropMonomial Var)) :
    monomialFinsetSup (monomialFinsetMul S₁ S₂) ⊆
      monomialFinsetSup S₁ ∪ monomialFinsetSup S₂ := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
  rcases mem_monomialFinsetMul.mp hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  simp only [Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply] at hxm
  rw [Finset.mem_union]
  by_cases h1 : m₁ x = 0
  · right
    exact Finset.mem_biUnion.mpr ⟨m₂, hm₂, Finsupp.mem_support_iff.mpr (by omega)⟩
  · left
    exact Finset.mem_biUnion.mpr ⟨m₁, hm₁, Finsupp.mem_support_iff.mpr h1⟩

/-- Monomial set at node `w` of `Γ` with nodes in `dead` masked out to `∅`. -/
@[expose] noncomputable def TropCircuit.belowMask [DecidableEq Var] (Γ : TropCircuit Var)
    (dead : Finset (Fin Γ.size)) (w : Fin Γ.size) : Finset (TropMonomial Var) :=
  if w ∈ dead then ∅
  else
    match Γ.gates w with
    | .constZero => {0}
    | .var x => {Finsupp.single x 1}
    | .maxGate u v _hu _hv => Γ.belowMask dead u ∪ Γ.belowMask dead v
    | .plusGate u v _hu _hv => monomialFinsetMul (Γ.belowMask dead u) (Γ.belowMask dead v)
termination_by w.val
decreasing_by all_goals simp_wf; assumption

theorem TropCircuit.belowMask_eq [DecidableEq Var] (Γ : TropCircuit Var)
    (dead : Finset (Fin Γ.size)) (w : Fin Γ.size) :
    Γ.belowMask dead w =
      if w ∈ dead then ∅
      else
        match Γ.gates w with
        | .constZero => {0}
        | .var x => {Finsupp.single x 1}
        | .maxGate u v _ _ => Γ.belowMask dead u ∪ Γ.belowMask dead v
        | .plusGate u v _ _ => monomialFinsetMul (Γ.belowMask dead u) (Γ.belowMask dead v) := by
  conv_lhs => rw [TropCircuit.belowMask]

theorem TropCircuit.belowMask_empty [DecidableEq Var] (Γ : TropCircuit Var) (w : Fin Γ.size) :
    Γ.belowMask ∅ w = (Γ.belowPoly w).monomialSet := by
  fun_induction Γ.belowMask ∅ w with
  | case1 w hw => exact (Finset.notMem_empty _ hw).elim
  | case2 w _ hgate => simp [TropCircuit.belowPoly_constZero hgate, TropPoly.monomialSet]
  | case3 w _ x hgate => simp [TropCircuit.belowPoly_var hgate, TropPoly.monomialSet]
  | case4 w _ u v _ _ hgate ihu ihv =>
    ext m
    simp [TropCircuit.belowPoly_max hgate, TropPoly.monomialSet, ihu, ihv]
  | case5 w _ u v _ _ hgate ihu ihv =>
    ext m
    simp [TropCircuit.belowPoly_plus hgate, TropPoly.monomialSet, mem_monomialFinsetMul,
      Finset.mem_image₂, ihu, ihv]

/-- Relative above-set from target node `t` down to source node `u₀`, representing all monomials `a`
such that `a + B(u₀)` contributes to `B(t)`. Defined by recursion on `t.1`. -/
@[expose] noncomputable def TropCircuit.relAbove [DecidableEq Var] (Γ : TropCircuit Var)
    (dead : Finset (Fin Γ.size)) (u₀ t : Fin Γ.size) : Finset (TropMonomial Var) :=
  if t ∈ dead then ∅
  else if t = u₀ then {0}
  else
    match Γ.gates t with
    | .constZero => ∅
    | .var _ => ∅
    | .maxGate u v _hu _hv => Γ.relAbove dead u₀ u ∪ Γ.relAbove dead u₀ v
    | .plusGate u v _hu _hv =>
      monomialFinsetMul (Γ.relAbove dead u₀ u) (Γ.belowMask dead v) ∪
        monomialFinsetMul (Γ.relAbove dead u₀ v) (Γ.belowMask dead u)
termination_by t.val
decreasing_by all_goals simp_wf; assumption

theorem TropCircuit.belowMask_split [DecidableEq Var] (Γ : TropCircuit Var)
    (dead : Finset (Fin Γ.size)) (u₀ t : Fin Γ.size) :
    Γ.belowMask dead t =
      monomialFinsetMul (Γ.relAbove dead u₀ t) (Γ.belowMask dead u₀) ∪
        Γ.belowMask (insert u₀ dead) t := by
  fun_induction Γ.relAbove dead u₀ t with
  | case1 t htd =>
    rw [TropCircuit.belowMask_eq (dead := dead), TropCircuit.belowMask_eq (dead := insert u₀ dead)]
    simp [htd]
  | case2 htd =>
    rw [TropCircuit.belowMask_eq (dead := insert u₀ dead)]
    simp only [Finset.mem_insert_self, ↓reduceIte, Finset.union_empty]
    ext m
    simp [mem_monomialFinsetMul]
  | case3 t htd htu hgate =>
    rw [TropCircuit.belowMask_eq (dead := dead), TropCircuit.belowMask_eq (dead := insert u₀ dead)]
    simp [htd, htu, hgate]
  | case4 t htd htu x hgate =>
    rw [TropCircuit.belowMask_eq (dead := dead), TropCircuit.belowMask_eq (dead := insert u₀ dead)]
    simp [htd, htu, hgate]
  | case5 t htd htu u v _ _ hgate ihu ihv =>
    rw [TropCircuit.belowMask_eq (dead := dead), TropCircuit.belowMask_eq (dead := insert u₀ dead)]
    simp only [htd, htu, Finset.mem_insert, false_or, ↓reduceIte, hgate, ihu, ihv,
      monomialFinsetMul, Finset.image₂_union_left]
    ext m
    simp only [Finset.mem_union, or_assoc]
    exact or_congr_right or_left_comm
  | case6 t htd htu u v _ _ hgate ihu ihv =>
    rw [TropCircuit.belowMask_eq (dead := dead), TropCircuit.belowMask_eq (dead := insert u₀ dead)]
    simp only [htd, htu, Finset.mem_insert, false_or, ↓reduceIte, hgate]
    have hsub_u : Γ.belowMask (insert u₀ dead) u ⊆ Γ.belowMask dead u :=
      ihu ▸ Finset.subset_union_right
    have hsub_v : Γ.belowMask (insert u₀ dead) v ⊆ Γ.belowMask dead v :=
      ihv ▸ Finset.subset_union_right
    ext m
    simp only [Finset.mem_union, mem_monomialFinsetMul]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rw [ihu, Finset.mem_union, mem_monomialFinsetMul] at hx
      rcases hx with ⟨a, ha, b, hb, rfl⟩ | hxu
      · exact Or.inl ⟨a + y, Or.inl ⟨a, ha, y, hy, rfl⟩, b, hb, by abel⟩
      · rw [ihv, Finset.mem_union, mem_monomialFinsetMul] at hy
        rcases hy with ⟨a, ha, b, hb, rfl⟩ | hyv
        · exact Or.inl ⟨a + x, Or.inr ⟨a, ha, x, hsub_u hxu, rfl⟩, b, hb, by abel⟩
        · exact Or.inr ⟨x, hxu, y, hyv, rfl⟩
    · rintro (⟨c, ⟨a, ha, y, hy, rfl⟩ | ⟨a, ha, x, hx, rfl⟩, b, hb, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
      · exact ⟨a + b, ihu ▸ Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b, hb, rfl⟩),
          y, hy, by abel⟩
      · exact ⟨x, hx, a + b,
          ihv ▸ Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b, hb, rfl⟩), by abel⟩
      · exact ⟨x, hsub_u hx, y, hsub_v hy, rfl⟩

/-- Shared threshold-gate selection for subadditive monomial-set measures: whenever the masked
output exceeds threshold `B`, there is a live gate `u₀ ∉ dead` whose masked monomial set is
nonempty and satisfies `μ (belowMask dead u₀) ≤ B < 2 * μ (belowMask dead u₀)`. -/
private theorem TropCircuit.exists_threshold_gate [DecidableEq Var] {Γ : TropCircuit Var}
    {dead : Finset (Fin Γ.size)} {μ : Finset (TropMonomial Var) → ℕ} {B : ℕ}
    (hμ_empty : μ ∅ = 0)
    (hμ_constZero : μ {0} ≤ B)
    (hμ_var : ∀ x, μ {Finsupp.single x 1} ≤ B)
    (hμ_max : ∀ S₁ S₂, μ (S₁ ∪ S₂) ≤ μ S₁ + μ S₂)
    (hμ_plus : ∀ S₁ S₂, μ (monomialFinsetMul S₁ S₂) ≤ μ S₁ + μ S₂)
    (hbig : B < μ (Γ.belowMask dead Γ.output)) :
    ∃ u₀ : Fin Γ.size, u₀ ∉ dead ∧ (Γ.belowMask dead u₀).Nonempty ∧
      μ (Γ.belowMask dead u₀) ≤ B ∧ B < 2 * μ (Γ.belowMask dead u₀) := by
  let bad := Finset.univ.filter fun w : Fin Γ.size => B < μ (Γ.belowMask dead w)
  have hbad_ne : bad.Nonempty := ⟨Γ.output, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbig⟩⟩
  let w₀ := bad.min' hbad_ne
  have hw₀_big : B < μ (Γ.belowMask dead w₀) :=
    (Finset.mem_filter.mp (Finset.min'_mem bad hbad_ne)).2
  have hw₀_min : ∀ z : Fin Γ.size, z.val < w₀.val → μ (Γ.belowMask dead z) ≤ B := by
    intro z hlt
    by_contra hcon
    have hz_mem : z ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    exact absurd (Finset.min'_le bad z hz_mem) (not_le_of_gt hlt)
  have hw₀_ndead : w₀ ∉ dead := by
    intro hmem
    rw [TropCircuit.belowMask_eq] at hw₀_big
    simp [hmem, hμ_empty] at hw₀_big
  have hstep : ∃ u v : Fin Γ.size, u.val < w₀.val ∧ v.val < w₀.val ∧
      μ (Γ.belowMask dead w₀) ≤ μ (Γ.belowMask dead u) + μ (Γ.belowMask dead v) := by
    rw [TropCircuit.belowMask_eq] at hw₀_big ⊢
    simp only [hw₀_ndead, ↓reduceIte] at hw₀_big ⊢
    cases hgate : Γ.gates w₀ with
    | constZero =>
      rw [hgate] at hw₀_big
      dsimp only at hw₀_big
      omega
    | var x =>
      rw [hgate] at hw₀_big
      dsimp only at hw₀_big
      have := hμ_var x
      omega
    | maxGate u v hu hv =>
      exact ⟨u, v, hu, hv, hμ_max _ _⟩
    | plusGate u v hu hv =>
      exact ⟨u, v, hu, hv, hμ_plus _ _⟩
  obtain ⟨u, v, hu, hv, hsum_uv⟩ := hstep
  have hsu := hw₀_min u hu
  have hsv := hw₀_min v hv
  let u₀ : Fin Γ.size := if μ (Γ.belowMask dead u) ≤ μ (Γ.belowMask dead v) then v else u
  have hu₀_bounds : μ (Γ.belowMask dead u₀) ≤ B ∧ B < 2 * μ (Γ.belowMask dead u₀) := by
    dsimp only [u₀]
    split_ifs with hle
    · exact ⟨hsv, by omega⟩
    · exact ⟨hsu, by omega⟩
  have hu₀_ne : (Γ.belowMask dead u₀).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, hμ_empty] at hu₀_bounds
    omega
  have hu₀_ndead : u₀ ∉ dead := by
    intro hmem
    rw [TropCircuit.belowMask_eq] at hu₀_ne
    simp [hmem] at hu₀_ne
  exact ⟨u₀, hu₀_ndead, hu₀_ne, hu₀_bounds.1, hu₀_bounds.2⟩

/-- Shared recursive mask-peeling rectangle cover: given a subset-hereditary invariant `P` and
per-step rectangle producer `hstep` (either finishing with a single rectangle `(belowMask, {0})`
or selecting a live gate `u₀ ∉ dead` to peel off via `belowMask_split`), produces a cover of
`Γ.belowMask dead Γ.output` by at most `(Finset.univ \ dead).card` rectangles satisfying `R`. -/
private theorem TropCircuit.rect_mask_decomp_aux [DecidableEq Var] {Γ : TropCircuit Var}
    {P : Finset (TropMonomial Var) → Prop}
    {R : Finset (TropMonomial Var) → Finset (TropMonomial Var) → Prop}
    (hP_mono : ∀ {S₁ S₂}, S₁ ⊆ S₂ → P S₂ → P S₁)
    (hstep : ∀ (dead : Finset (Fin Γ.size)),
      P (Γ.belowMask dead Γ.output) → (Γ.belowMask dead Γ.output).Nonempty →
      R (Γ.belowMask dead Γ.output) {0} ∨
      ∃ (u₀ : Fin Γ.size) (_ : u₀ ∉ dead) (g₀ h₀ : Finset (TropMonomial Var)),
        monomialFinsetMul g₀ h₀ =
          monomialFinsetMul (Γ.relAbove dead u₀ Γ.output) (Γ.belowMask dead u₀) ∧
        R g₀ h₀) :
    ∀ (n : ℕ) (dead : Finset (Fin Γ.size)),
      P (Γ.belowMask dead Γ.output) →
      (Finset.univ \ dead).card = n →
      (Γ.belowMask dead Γ.output).Nonempty →
      ∃ (r : ℕ) (_ : r ≤ n) (g h : Fin r → Finset (TropMonomial Var)),
        Γ.belowMask dead Γ.output =
          Finset.univ.biUnion (fun i => monomialFinsetMul (g i) (h i)) ∧
        ∀ i, R (g i) (h i) := by
  intro n
  induction n with
  | zero =>
    intro dead _ hcard hne
    have hout : Γ.output ∈ dead := by
      by_contra hnot
      have : 0 < (Finset.univ \ dead).card :=
        Finset.card_pos.mpr ⟨Γ.output, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩
      omega
    rw [TropCircuit.belowMask_eq] at hne
    simp [hout] at hne
  | succ n ih =>
    intro dead hP hcard hne
    rcases hstep dead hP hne with hbase | ⟨u₀, hu₀_ndead, g₀, h₀, hrect_eq, hrect_R⟩
    · refine ⟨1, by omega, fun _ => Γ.belowMask dead Γ.output, fun _ => {0}, ?_, fun _ => hbase⟩
      ext m
      simp [mem_monomialFinsetMul]
    · have hsplit := Γ.belowMask_split dead u₀ Γ.output
      let dead' := insert u₀ dead
      have hcard' : (Finset.univ \ dead').card = n := by
        have hsub : Finset.univ \ dead' = (Finset.univ \ dead).erase u₀ := by
          ext z
          simp [dead', Finset.mem_sdiff, Finset.mem_erase]
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀_ndead⟩),
          hcard]
        omega
      by_cases hne' : (Γ.belowMask dead' Γ.output).Nonempty
      · have hP' : P (Γ.belowMask dead' Γ.output) :=
          hP_mono (fun m hm => hsplit ▸ Finset.mem_union_right _ hm) hP
        obtain ⟨r', hr', g', h', heq', hR'⟩ := ih dead' hP' hcard' hne'
        refine ⟨r' + 1, by omega, Fin.cons g₀ g', Fin.cons h₀ h', ?_,
          fun i => Fin.cases hrect_R hR' i⟩
        ext m
        rw [hsplit, ← hrect_eq, heq']
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
      · have hemp' : Γ.belowMask dead' Γ.output = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
        refine ⟨1, by omega, fun _ => g₀, fun _ => h₀, ?_, fun _ => hrect_R⟩
        rw [hsplit, hemp', Finset.union_empty, ← hrect_eq]
        ext m
        simp

/-- Balanced rectangle decomposition: if a multilinear polynomial `f` is calculated by a
tropical circuit `Γ` and `X` is a finset of variables with `2 ≤ X.card`, then `f.monomialSet`
decomposes as a union of `r ≤ Γ.size` rectangles `g i · h i` satisfying
`|(sup (g i)) ∩ X| ≤ 2 * X.card / 3` and `|(sup (h i)) ∩ X| ≤ 2 * X.card / 3` for every `i`. -/
theorem TropCircuit.balanced_rect_decomp [DecidableEq Var] {Γ : TropCircuit Var}
    {f : TropPoly Var} {X : Finset Var}
    (hcalc : Γ.Calculates f) (hf : f.IsMultilinear) (hX : 2 ≤ X.card) :
    ∃ (r : ℕ) (_ : r ≤ Γ.size) (g h : Fin r → Finset (TropMonomial Var)),
      f.monomialSet = Finset.univ.biUnion (fun i => monomialFinsetMul (g i) (h i)) ∧
      (∀ i, (monomialFinsetSup (g i) ∩ X).card ≤ 2 * X.card / 3 ∧
            (monomialFinsetSup (h i) ∩ X).card ≤ 2 * X.card / 3) := by
  have hequiv := Γ.outputPoly_equiv_of_calculates hcalc hf
  have hset : Γ.belowMask ∅ Γ.output = f.monomialSet := by
    rw [TropCircuit.belowMask_empty]
    exact TropPoly.equiv_iff_monomialSet_eq.mp hequiv
  have hcard : (Finset.univ \ (∅ : Finset (Fin Γ.size))).card = Γ.size := by simp
  have hmult : ∀ m ∈ Γ.belowMask ∅ Γ.output, IsMultilinearMonomial m := by
    rw [hset]; exact hf
  have hne : (Γ.belowMask ∅ Γ.output).Nonempty := by
    rw [hset]; exact f.monomialSet_nonempty
  let μ : Finset (TropMonomial Var) → ℕ := fun S => (monomialFinsetSup S ∩ X).card
  have hstep : ∀ (dead : Finset (Fin Γ.size)),
      (∀ m ∈ Γ.belowMask dead Γ.output, IsMultilinearMonomial m) →
      (Γ.belowMask dead Γ.output).Nonempty →
      (μ (Γ.belowMask dead Γ.output) ≤ 2 * X.card / 3 ∧ μ {0} ≤ 2 * X.card / 3) ∨
      ∃ (u₀ : Fin Γ.size) (_ : u₀ ∉ dead) (g₀ h₀ : Finset (TropMonomial Var)),
        monomialFinsetMul g₀ h₀ =
          monomialFinsetMul (Γ.relAbove dead u₀ Γ.output) (Γ.belowMask dead u₀) ∧
        (μ g₀ ≤ 2 * X.card / 3 ∧ μ h₀ ≤ 2 * X.card / 3) := by
    intro dead hmult_d _
    by_cases hsmall : μ (Γ.belowMask dead Γ.output) ≤ 2 * X.card / 3
    · left
      exact ⟨hsmall, by simp [μ]⟩
    · right
      have hμ_var : ∀ x : Var, μ {Finsupp.single x 1} ≤ 2 * X.card / 3 := by
        intro x
        have hsub : monomialFinsetSup ({Finsupp.single x 1} : Finset (TropMonomial Var)) ⊆ {x} := by
          intro y hy
          simp only [monomialFinsetSup, Finset.mem_biUnion, Finset.mem_singleton,
            exists_eq_left, Finsupp.mem_support_iff] at hy
          rw [Finset.mem_singleton]
          by_contra hyx
          simp [hyx] at hy
        have hle1 : μ {Finsupp.single x 1} ≤ 1 :=
          (Finset.card_le_card (Finset.inter_subset_left.trans hsub)).trans (by simp)
        omega
      have hμ_union : ∀ S₁ S₂ : Finset (TropMonomial Var), μ (S₁ ∪ S₂) ≤ μ S₁ + μ S₂ := by
        intro S₁ S₂
        dsimp only [μ]
        rw [monomialFinsetSup_union, Finset.union_inter_distrib_right]
        exact Finset.card_union_le _ _
      have hμ_mul : ∀ S₁ S₂ : Finset (TropMonomial Var),
          μ (monomialFinsetMul S₁ S₂) ≤ μ S₁ + μ S₂ := by
        intro S₁ S₂
        have hsub : monomialFinsetSup (monomialFinsetMul S₁ S₂) ∩ X ⊆
            (monomialFinsetSup S₁ ∩ X) ∪ (monomialFinsetSup S₂ ∩ X) := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
          rcases Finset.mem_union.mp (monomialFinsetSup_mul_subset S₁ S₂ hx1) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hx2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, hx2⟩)
        dsimp only [μ]
        finset_card
      obtain ⟨u₀, hu₀_ndead, _, hu₀_le, hu₀_gt⟩ :=
        TropCircuit.exists_threshold_gate (Γ := Γ) (dead := dead) (μ := μ) (B := 2 * X.card / 3)
          (by simp [μ, monomialFinsetSup]) (by simp [μ]) hμ_var hμ_union hμ_mul (by omega)
      have hsplit := Γ.belowMask_split dead u₀ Γ.output
      have habove_bound : μ (Γ.relAbove dead u₀ Γ.output) ≤ 2 * X.card / 3 := by
        have hdisj : Disjoint (monomialFinsetSup (Γ.relAbove dead u₀ Γ.output) ∩ X)
            (monomialFinsetSup (Γ.belowMask dead u₀) ∩ X) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hx1).1 with ⟨a, ha, hxa⟩
          rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hx2).1 with ⟨b, hb, hxb⟩
          have hab_mem : a + b ∈ Γ.belowMask dead Γ.output :=
            hsplit ▸ Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b, hb, rfl⟩)
          have hmult_ab := hmult_d (a + b) hab_mem x
          simp only [Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply] at hxa hxb hmult_ab
          omega
        dsimp only [μ] at hu₀_gt ⊢
        finset_card
      exact ⟨u₀, hu₀_ndead, Γ.relAbove dead u₀ Γ.output, Γ.belowMask dead u₀, rfl,
        habove_bound, hu₀_le⟩
  obtain ⟨r, hr, g, h, hdecomp, hbal⟩ :=
    TropCircuit.rect_mask_decomp_aux
      (P := fun S => ∀ m ∈ S, IsMultilinearMonomial m)
      (R := fun A B => μ A ≤ 2 * X.card / 3 ∧ μ B ≤ 2 * X.card / 3)
      (fun hsub hP m hm => hP m (hsub hm)) hstep Γ.size ∅ hmult hcard hne
  exact ⟨r, hr, g, h, hset ▸ hdecomp, hbal⟩

@[simp]
theorem monomialDeg_zero : monomialDeg (0 : TropMonomial Var) = 0 := by
  simp [monomialDeg]

@[simp]
theorem monomialDeg_single (x : Var) (e : ℕ) :
    monomialDeg (Finsupp.single x e) = e := by
  simp [monomialDeg]

theorem monomialDeg_add (m₁ m₂ : TropMonomial Var) :
    monomialDeg (m₁ + m₂) = monomialDeg m₁ + monomialDeg m₂ := by
  classical
  simp only [monomialDeg]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem monomialDeg_finsetMonomial (S : Finset Var) :
    monomialDeg (finsetMonomial S) = S.card := by
  classical
  rw [finsetMonomial]
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, monomialDeg_add, monomialDeg_single, ih,
      Finset.card_insert_of_notMem ha]
    omega

/-- Maximum monomial degree in a finite set of monomials (`0` if empty). -/
@[expose] noncomputable def maxMonomialDeg (S : Finset (TropMonomial Var)) : ℕ :=
  S.sup monomialDeg

private theorem maxMonomialDeg_union [DecidableEq Var] (S₁ S₂ : Finset (TropMonomial Var)) :
    maxMonomialDeg (S₁ ∪ S₂) = max (maxMonomialDeg S₁) (maxMonomialDeg S₂) := by
  dsimp only [maxMonomialDeg]
  rw [Finset.sup_union]

private theorem maxMonomialDeg_mul_le [DecidableEq Var] (S₁ S₂ : Finset (TropMonomial Var)) :
    maxMonomialDeg (monomialFinsetMul S₁ S₂) ≤ maxMonomialDeg S₁ + maxMonomialDeg S₂ := by
  rw [maxMonomialDeg, Finset.sup_le_iff]
  intro m hm
  rcases mem_monomialFinsetMul.mp hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [monomialDeg_add]
  exact Nat.add_le_add (Finset.le_sup (f := monomialDeg) hm₁)
    (Finset.le_sup (f := monomialDeg) hm₂)

/-- Degree-balanced rectangle decomposition for homogeneous multilinear polynomials of degree
`D ≥ 2`: every monomial `a ∈ g i` and `b ∈ h i` satisfies `D / 3 ≤ deg ≤ 2 D / 3`
(`D ≤ 3 * deg` and `3 * deg ≤ 2 * D`). -/
theorem TropCircuit.degreeBalanced_rect_decomp [DecidableEq Var] {Γ : TropCircuit Var}
    {f : TropPoly Var}
    {D : ℕ} (hcalc : Γ.Calculates f) (hf : f.IsMultilinear)
    (hdeg : ∀ m ∈ f.monomialSet, monomialDeg m = D) (hD : 2 ≤ D) :
    ∃ (r : ℕ) (_ : r ≤ Γ.size) (g h : Fin r → Finset (TropMonomial Var)),
      f.monomialSet = Finset.univ.biUnion (fun i => monomialFinsetMul (g i) (h i)) ∧
      (∀ i, (∀ a ∈ g i, D ≤ 3 * monomialDeg a ∧ 3 * monomialDeg a ≤ 2 * D) ∧
            (∀ b ∈ h i, D ≤ 3 * monomialDeg b ∧ 3 * monomialDeg b ≤ 2 * D)) := by
  have hequiv := Γ.outputPoly_equiv_of_calculates hcalc hf
  have hset : Γ.belowMask ∅ Γ.output = f.monomialSet := by
    rw [TropCircuit.belowMask_empty]
    exact TropPoly.equiv_iff_monomialSet_eq.mp hequiv
  have hcard : (Finset.univ \ (∅ : Finset (Fin Γ.size))).card = Γ.size := by simp
  have hdeg₀ : ∀ m ∈ Γ.belowMask ∅ Γ.output, monomialDeg m = D := by
    rw [hset]; exact hdeg
  have hne : (Γ.belowMask ∅ Γ.output).Nonempty := by
    rw [hset]; exact f.monomialSet_nonempty
  let R : Finset (TropMonomial Var) → Finset (TropMonomial Var) → Prop := fun A B =>
    (∀ a ∈ A, D ≤ 3 * monomialDeg a ∧ 3 * monomialDeg a ≤ 2 * D) ∧
    (∀ b ∈ B, D ≤ 3 * monomialDeg b ∧ 3 * monomialDeg b ≤ 2 * D)
  have hstep : ∀ (dead : Finset (Fin Γ.size)),
      (∀ m ∈ Γ.belowMask dead Γ.output, monomialDeg m = D) →
      (Γ.belowMask dead Γ.output).Nonempty →
      R (Γ.belowMask dead Γ.output) {0} ∨
      ∃ (u₀ : Fin Γ.size) (_ : u₀ ∉ dead) (g₀ h₀ : Finset (TropMonomial Var)),
        monomialFinsetMul g₀ h₀ =
          monomialFinsetMul (Γ.relAbove dead u₀ Γ.output) (Γ.belowMask dead u₀) ∧
        R g₀ h₀ := by
    intro dead hdeg_d hne_d
    right
    have hmax_out : maxMonomialDeg (Γ.belowMask dead Γ.output) = D := by
      apply le_antisymm
      · exact Finset.sup_le fun m hm => le_of_eq (hdeg_d m hm)
      · rcases hne_d with ⟨m, hm⟩
        have hle := Finset.le_sup (f := monomialDeg) hm
        rw [hdeg_d m hm] at hle
        exact hle
    obtain ⟨u₀, hu₀_ndead, hu₀_ne, hu₀_le, hu₀_gt⟩ :=
      TropCircuit.exists_threshold_gate (Γ := Γ) (dead := dead) (μ := maxMonomialDeg)
        (B := 2 * D / 3)
        (by simp [maxMonomialDeg]) (by simp [maxMonomialDeg])
        (fun x => by simp [maxMonomialDeg]; omega)
        (fun S₁ S₂ => by rw [maxMonomialDeg_union]; omega)
        maxMonomialDeg_mul_le (by rw [hmax_out]; omega)
    obtain ⟨b₀, hb₀, hb₀_deg⟩ := Finset.exists_mem_eq_sup (Γ.belowMask dead u₀) hu₀_ne monomialDeg
    change maxMonomialDeg (Γ.belowMask dead u₀) = monomialDeg b₀ at hb₀_deg
    have hsplit := Γ.belowMask_split dead u₀ Γ.output
    let g₀ := Γ.relAbove dead u₀ Γ.output
    let h₀ := if (Γ.relAbove dead u₀ Γ.output).Nonempty then Γ.belowMask dead u₀ else ∅
    have hrect_eq : monomialFinsetMul g₀ h₀ =
        monomialFinsetMul (Γ.relAbove dead u₀ Γ.output) (Γ.belowMask dead u₀) := by
      dsimp only [g₀, h₀]
      by_cases hra : (Γ.relAbove dead u₀ Γ.output).Nonempty
      · simp only [hra, ↓reduceIte]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hra]
    have hrect_R : R g₀ h₀ := by
      dsimp only [R, g₀, h₀]
      by_cases hra : (Γ.relAbove dead u₀ Γ.output).Nonempty
      · simp only [hra, ↓reduceIte]
        rcases hra with ⟨a₀, ha₀⟩
        have ha₀b₀ : a₀ + b₀ ∈ Γ.belowMask dead Γ.output :=
          hsplit ▸ Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a₀, ha₀, b₀, hb₀, rfl⟩)
        have hsum₀ : monomialDeg a₀ + monomialDeg b₀ = D := by
          rw [← monomialDeg_add]; exact hdeg_d _ ha₀b₀
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · have hab₀ : a + b₀ ∈ Γ.belowMask dead Γ.output :=
            hsplit ▸ Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b₀, hb₀, rfl⟩)
          have hsum_ab : monomialDeg a + monomialDeg b₀ = D := by
            rw [← monomialDeg_add]; exact hdeg_d _ hab₀
          omega
        · have ha₀b : a₀ + b ∈ Γ.belowMask dead Γ.output :=
            hsplit ▸ Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a₀, ha₀, b, hb, rfl⟩)
          have hsum_a0b : monomialDeg a₀ + monomialDeg b = D := by
            rw [← monomialDeg_add]; exact hdeg_d _ ha₀b
          omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hra]
    exact ⟨u₀, hu₀_ndead, g₀, h₀, hrect_eq, hrect_R⟩
  obtain ⟨r, hr, g, h, hdecomp, hbal⟩ :=
    TropCircuit.rect_mask_decomp_aux
      (P := fun S => ∀ m ∈ S, monomialDeg m = D) (R := R)
      (fun hsub hP m hm => hP m (hsub hm)) hstep Γ.size ∅ hdeg₀ hcard hne
  exact ⟨r, hr, g, h, hset ▸ hdecomp, hbal⟩


/-- Map variables of a tropical gate through `f : Var₁ → Option Var₂`, mapping `none` to
the multiplicative unit `constZero`. -/
@[expose] def TropGate.mapVars {Var₁ Var₂ : Type*} {n : ℕ} {i : Fin n}
    (f : Var₁ → Option Var₂) : TropGate Var₁ n i → TropGate Var₂ n i
  | .constZero => .constZero
  | .var x => match f x with | some y => .var y | none => .constZero
  | .maxGate u v hu hv => .maxGate u v hu hv
  | .plusGate u v hu hv => .plusGate u v hu hv

/-- Map variables of a tropical circuit through `f : Var₁ → Option Var₂` without increasing
circuit size. -/
@[expose] def TropCircuit.mapVars {Var₁ Var₂ : Type*} (Γ : TropCircuit Var₁)
    (f : Var₁ → Option Var₂) : TropCircuit Var₂ where
  size := Γ.size
  size_pos := Γ.size_pos
  gates i := (Γ.gates i).mapVars f
  output := Γ.output

/-- Semantic evaluation of `Γ.mapVars f` at `v` equals `Γ.eval` at `x ↦ (f x).elim 0 v`. -/
theorem TropCircuit.mapVars_eval {Var₁ Var₂ : Type*} (Γ : TropCircuit Var₁)
    (f : Var₁ → Option Var₂) (v : Var₂ → ℝ) :
    (Γ.mapVars f).eval v = Γ.eval (fun x => match f x with | some y => v y | none => 0) := by
  let w : Var₁ → ℝ := fun x => match f x with | some y => v y | none => 0
  suffices ∀ node : Fin Γ.size,
      ((Γ.mapVars f).belowPoly node).eval v = (Γ.belowPoly node).eval w from this Γ.output
  intro node
  fun_induction Γ.belowPoly node with
  | case1 node hgate =>
    have hgate' : (Γ.mapVars f).gates node = .constZero := by
      change (Γ.gates node).mapVars f = _; rw [hgate]; rfl
    simp [TropCircuit.belowPoly_constZero hgate']
  | case2 node x hgate =>
    have hgate' : (Γ.mapVars f).gates node = (TropGate.var x).mapVars f := by
      change (Γ.gates node).mapVars f = _; rw [hgate]; rfl
    dsimp only [TropGate.mapVars] at hgate'
    cases hfx : f x with
    | none =>
      rw [hfx] at hgate'
      simp [TropCircuit.belowPoly_constZero hgate', w, hfx]
    | some y =>
      rw [hfx] at hgate'
      simp [TropCircuit.belowPoly_var hgate', w, hfx]
  | case3 node a b ha hb hgate iha ihb =>
    have hgate' : (Γ.mapVars f).gates node = .maxGate a b ha hb := by
      change (Γ.gates node).mapVars f = _; rw [hgate]; rfl
    rw [TropCircuit.belowPoly_max hgate', TropPoly.eval_add, TropPoly.eval_add, iha, ihb]
  | case4 node a b ha hb hgate iha ihb =>
    have hgate' : (Γ.mapVars f).gates node = .plusGate a b ha hb := by
      change (Γ.gates node).mapVars f = _; rw [hgate]; rfl
    rw [TropCircuit.belowPoly_plus hgate', TropPoly.eval_mul, TropPoly.eval_mul, iha, ihb]

end Circuits

section ProblemPolynomials

/-- Build a formal `TropPoly Var` as a sum over a nonempty list of monomials. -/
@[expose] noncomputable def TropPoly.ofList {Var : Type*} (ms : List (TropMonomial Var))
    (hne : ms ≠ []) : TropPoly Var :=
  match ms with
  | [] => absurd rfl hne
  | [m] => TropPoly.ofMonomial m
  | m :: m' :: ms'' => .add (TropPoly.ofMonomial m) (TropPoly.ofList (m' :: ms'') (by simp))

/-- Formal tropical polynomial associated to a nonempty finset of monomials `S`. -/
@[expose] noncomputable def TropPoly.ofFinset {Var : Type*}
    (S : Finset (TropMonomial Var)) (hne : S.Nonempty) : TropPoly Var :=
  TropPoly.ofList S.toList (by
    obtain ⟨m, hm⟩ := hne
    exact List.ne_nil_of_mem (Finset.mem_toList.mpr hm))

/-- Notice `TropPoly.ofMonomial` has `monomialSet = {m}`. -/
theorem TropPoly.monomialSet_ofMonomial {Var : Type*} (m : TropMonomial Var) :
    (TropPoly.ofMonomial m).monomialSet = {m} := by
  classical
  have hstep : ∀ (x : Var) (e : ℕ),
      (TropPoly.varPow x e).monomialSet = {Finsupp.single x e} := by
    intro x e
    induction e with
    | zero => simp [TropPoly.varPow, TropPoly.monomialSet]
    | succ e ih =>
      simp only [TropPoly.varPow, TropPoly.monomialSet, ih, Finset.image₂_singleton]
      congr 1
      rw [← Finsupp.single_add]
      congr 1
      omega
  have hfold : ∀ (l : List Var) (acc : TropPoly Var) (M : TropMonomial Var),
      acc.monomialSet = {M} →
      (l.foldl (fun a x => .mul a (TropPoly.varPow x (m x))) acc).monomialSet =
        {M + (l.map fun x => Finsupp.single x (m x)).sum} := by
    intro l
    induction l with
    | nil =>
      intro acc M hacc
      simpa using hacc
    | cons a l ih =>
      intro acc M hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hacc' : (TropPoly.mul acc (TropPoly.varPow a (m a))).monomialSet =
          {M + Finsupp.single a (m a)} := by
        simp only [TropPoly.monomialSet, hacc, hstep a (m a), Finset.image₂_singleton]
      rw [ih _ (M + Finsupp.single a (m a)) hacc']
      congr 1
      abel
  have hres := hfold m.support.toList .constZero 0 (by simp [TropPoly.monomialSet])
  rw [TropPoly.ofMonomial, hres, zero_add]
  have hsum : (m.support.toList.map fun x => Finsupp.single x (m x)).sum = m := by
    rw [← List.sum_toFinset _ m.support.nodup_toList, Finset.toList_toFinset]
    exact Finsupp.sum_single m
  rw [hsum]

theorem TropPoly.monomialSet_ofList {Var : Type*} [DecidableEq Var]
    (ms : List (TropMonomial Var)) (hne : ms ≠ []) :
    (TropPoly.ofList ms hne).monomialSet = ms.toFinset := by
  match ms with
  | [] => exact absurd rfl hne
  | [m] =>
    simp [TropPoly.ofList, TropPoly.monomialSet_ofMonomial]
  | m :: m' :: ms'' =>
    have ih := TropPoly.monomialSet_ofList (m' :: ms'') (by simp)
    rw [TropPoly.ofList, TropPoly.monomialSet, TropPoly.monomialSet_ofMonomial, ih]
    ext x
    simp

theorem TropPoly.monomialSet_ofFinset {Var : Type*}
    (S : Finset (TropMonomial Var)) (hne : S.Nonempty) :
    (TropPoly.ofFinset S hne).monomialSet = S := by
  classical
  rw [TropPoly.ofFinset, TropPoly.monomialSet_ofList]
  ext m
  simp

theorem TropPoly.isMultilinear_ofFinset_finsetMonomial {Var : Type*} [DecidableEq Var]
    (F : Finset (Finset Var)) (hne : F.Nonempty) :
    (TropPoly.ofFinset (F.image finsetMonomial) (hne.image _)).IsMultilinear := by
  intro m hm
  rw [TropPoly.monomialSet_ofFinset] at hm
  rcases Finset.mem_image.mp hm with ⟨S, _, rfl⟩
  exact isMultilinear_finsetMonomial S

end ProblemPolynomials

end Cslib.Circuits.Tropical

