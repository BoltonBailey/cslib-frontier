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
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

/-- A multilinear monomial is uniquely determined by its support. -/
theorem IsMultilinearMonomial.eq_of_support_eq {m₁ m₂ : TropMonomial Var}
    (h₁ : IsMultilinearMonomial m₁) (h₂ : IsMultilinearMonomial m₂)
    (hsup : m₁.support = m₂.support) : m₁ = m₂ := by
  ext x
  have h1 := h₁ x
  have h2 := h₂ x
  have hiff : m₁ x ≠ 0 ↔ m₂ x ≠ 0 := by
    simpa only [Finsupp.mem_support_iff] using Finset.ext_iff.mp hsup x
  omega

private theorem IsMultilinearMonomial.eq_one_of_mem_support {m : TropMonomial Var}
    (hm : IsMultilinearMonomial m) {x : Var} (hx : x ∈ m.support) : m x = 1 :=
  Nat.le_antisymm (hm x) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))

/-- On `χ_m`, `m` evaluates to `|m.support|` when `m` is multilinear. -/
theorem evalMonomial_charVal_self [DecidableEq Var] {m : TropMonomial Var}
    (hm : IsMultilinearMonomial m) :
    evalMonomial m (charVal m) = m.support.card := by
  rw [evalMonomial, Finsupp.sum, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun x hx => by
    simp [hm.eq_one_of_mem_support hx, charVal, hx]]
  simp

/-- For multilinear `m'`, `evalMonomial m' (charVal m) < |m.support|` whenever `m' ≠ m`. -/
theorem evalMonomial_charVal_lt_of_ne [DecidableEq Var] {m m' : TropMonomial Var}
    (hm : IsMultilinearMonomial m) (hm' : IsMultilinearMonomial m') (hne : m' ≠ m) :
    evalMonomial m' (charVal m) < m.support.card := by
  have hsum : evalMonomial m' (charVal m) =
      ((m'.support.filter (· ∈ m.support)).card : ℝ) -
        ((m'.support.filter (· ∉ m.support)).card : ℝ) := by
    rw [evalMonomial, Finsupp.sum, Finset.sum_congr rfl
      (g := fun x => if x ∈ m.support then (1 : ℝ) else -1) fun x hx => by
        simp [hm'.eq_one_of_mem_support hx, charVal]]
    simp [Finset.sum_ite, sub_eq_add_neg, add_comm]
  have hle : (m'.support.filter (· ∈ m.support)).card ≤ m.support.card :=
    Finset.card_le_card fun _ hx => (Finset.mem_filter.mp hx).2
  by_cases hs : m'.support ⊆ m.support
  · have hlt : (m'.support.filter (· ∈ m.support)).card < m.support.card :=
      (Finset.filter_true_of_mem fun _ hx => hs hx).symm ▸
        Finset.card_lt_card (lt_of_le_of_ne hs fun h => hne (hm'.eq_of_support_eq hm h))
    cast_linarith
  · obtain ⟨x, hx', hnx⟩ := Finset.not_subset.mp hs
    have hpos : 0 < (m'.support.filter (· ∉ m.support)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx', hnx⟩⟩
    cast_linarith

/-- Indicator monomial of a finite set `S : Finset Var`. -/
@[expose] noncomputable def finsetMonomial (S : Finset Var) : TropMonomial Var :=
  ∑ x ∈ S, Finsupp.single x 1

theorem finsetMonomial_apply [DecidableEq Var] (S : Finset Var) (x : Var) :
    finsetMonomial S x = if x ∈ S then 1 else 0 := by
  classical
  simp [finsetMonomial, sum_apply, Finsupp.single_apply]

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

theorem finsetMonomial_inj : Function.Injective (finsetMonomial (Var := Var)) :=
  fun _ _ h => by simpa [finsetMonomial_support] using congrArg Finsupp.support h

theorem evalMonomial_finsetMonomial (S : Finset Var) (v : Var → ℝ) :
    evalMonomial (finsetMonomial S) v = ∑ x ∈ S, v x := by
  classical
  rw [evalMonomial, Finsupp.sum, finsetMonomial_support]
  exact Finset.sum_congr rfl fun x hx => by simp [finsetMonomial_apply, hx]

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
  | constZero | var _ => exact Finset.singleton_nonempty _
  | add _ _ ihp _ => exact ihp.mono Finset.subset_union_left
  | mul _ _ ihp ihq => exact ihp.image₂ ihq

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
  | constZero | var _ => simp [TropPoly.evalMin, TropPoly.eval]
  | add _ _ ihp ihq => simp [TropPoly.evalMin, TropPoly.eval, ihp, ihq, min_neg_neg]
  | mul _ _ ihp ihq => simp [TropPoly.evalMin, TropPoly.eval, ihp, ihq, add_comm]

/-- Evaluation equals the maximum of `evalMonomial m v` over `m ∈ p.monomialSet`. -/
theorem TropPoly.eval_eq_sup' (p : TropPoly Var) (v : Var → ℝ) :
    p.eval v = p.monomialSet.sup' p.monomialSet_nonempty (fun m => evalMonomial m v) := by
  classical
  induction p with
  | constZero | var _ => simp [TropPoly.eval, TropPoly.monomialSet]
  | add _ _ ihp ihq => simp [TropPoly.eval, TropPoly.monomialSet, ihp, ihq, ← Finset.sup'_union]
  | mul p q ihp ihq =>
    simp only [TropPoly.eval, TropPoly.monomialSet, ihp, ihq]
    obtain ⟨m₁, hm₁, h₁⟩ := Finset.exists_mem_eq_sup' p.monomialSet_nonempty (evalMonomial · v)
    obtain ⟨m₂, hm₂, h₂⟩ := Finset.exists_mem_eq_sup' q.monomialSet_nonempty (evalMonomial · v)
    exact le_antisymm
      (h₁ ▸ h₂ ▸ (evalMonomial_add m₁ m₂ v).symm ▸
        Finset.le_sup' (evalMonomial · v) (Finset.mem_image₂.mpr ⟨m₁, hm₁, m₂, hm₂, rfl⟩))
      (Finset.sup'_le _ _ fun _ hm =>
        let ⟨m₁, hm₁, m₂, hm₂, h⟩ := Finset.mem_image₂.mp hm
        h ▸ (evalMonomial_add m₁ m₂ v).trans_le <|
          add_le_add (Finset.le_sup' (evalMonomial · v) hm₁)
            (Finset.le_sup' (evalMonomial · v) hm₂))

/-- For multilinear tropical polynomials `f` and `g`, `f.Equiv g` holds if and only if
`f.eval v = g.eval v` for all valuations `v : Var → ℝ`. -/
theorem TropPoly.equiv_iff_forall_eval_eq_of_isMultilinear {f g : TropPoly Var}
    (hf : f.IsMultilinear) (hg : g.IsMultilinear) :
    f.Equiv g ↔ ∀ v : Var → ℝ, f.eval v = g.eval v := by
  classical
  have hsub {p q : TropPoly Var} (hp : p.IsMultilinear) (hq : q.IsMultilinear)
      (hval : ∀ v : Var → ℝ, p.eval v = q.eval v) : p.monomialSet ⊆ q.monomialSet := fun m hm => by
    by_contra hnq
    have heval_p : (m.support.card : ℝ) ≤ p.eval (charVal m) :=
      (evalMonomial_charVal_self (hp m hm)).symm.trans_le
        ((TropPoly.eval_eq_sup' p _).symm ▸ Finset.le_sup' (evalMonomial · (charVal m)) hm)
    have heval_q : q.eval (charVal m) < m.support.card :=
      (TropPoly.eval_eq_sup' q _).trans_lt <| (Finset.sup'_lt_iff _).mpr fun m' hm' =>
        evalMonomial_charVal_lt_of_ne (hp m hm) (hq m' hm') fun h => hnq (h ▸ hm')
    linarith [hval (charVal m)]
  exact ⟨fun heq v => by simp [TropPoly.eval_eq_sup', TropPoly.equiv_iff_monomialSet_eq.mp heq],
    fun hval => ⟨hsub hf hg hval, hsub hg hf fun v => (hval v).symm⟩⟩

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
  constructor <;> intro h v <;>
    simpa [TropCircuit.eval, TropCircuit.evalMin, TropPoly.evalMin_eq_neg_eval] using
      h (fun x => -v x)

/-- For multilinear tropical polynomials `f` and `g`, if `Γ` calculates `f`, then `Γ`
calculates `g` if and only if `f.Equiv g`. -/
theorem TropCircuit.calculates_iff_equiv_of_isMultilinear {Γ : TropCircuit Var} {f g : TropPoly Var}
    (hf : f.IsMultilinear) (hg : g.IsMultilinear) (hcalc : Γ.Calculates f) :
    Γ.Calculates g ↔ f.Equiv g := by
  rw [TropPoly.equiv_iff_forall_eval_eq_of_isMultilinear hf hg]
  exact ⟨fun h v => (hcalc v).symm.trans (h v), fun h v => (hcalc v).trans (h v)⟩

theorem TropPoly.isMultilinear_of_forall_eval_eq {p q : TropPoly Var}
    (hq : q.IsMultilinear) (heval : ∀ v : Var → ℝ, p.eval v = q.eval v) :
    p.IsMultilinear := by
  classical
  intro m hm x₀
  let v : Var → ℝ := fun x => if x = x₀ then 1 else 0
  have heval_v (m' : TropMonomial Var) : evalMonomial m' v = m' x₀ := by
    rw [evalMonomial, Finsupp.sum_eq_single x₀ (fun _ _ h => by simp [v, h]) (by simp)]
    simp [v]
  have hp_ge : (m x₀ : ℝ) ≤ p.eval v :=
    (heval_v m).symm.trans_le
      ((TropPoly.eval_eq_sup' p v).symm ▸ Finset.le_sup' (evalMonomial · v) hm)
  have hq_le : q.eval v ≤ 1 := (TropPoly.eval_eq_sup' q v).trans_le <|
    Finset.sup'_le _ _ fun m' hm' => (heval_v m').trans_le (Nat.cast_le_one.mpr (hq m' hm' x₀))
  exact_mod_cast (hp_ge.trans_eq (heval v)).trans hq_le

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
    monomialFinsetMul ∅ S = ∅ :=
  Finset.image₂_empty_left

@[simp]
theorem monomialFinsetMul_empty_right [DecidableEq Var] (S : Finset (TropMonomial Var)) :
    monomialFinsetMul S ∅ = ∅ :=
  Finset.image₂_empty_right

theorem monomialFinsetSup_union [DecidableEq Var] (S₁ S₂ : Finset (TropMonomial Var)) :
    monomialFinsetSup (S₁ ∪ S₂) = monomialFinsetSup S₁ ∪ monomialFinsetSup S₂ :=
  Finset.union_biUnion

theorem monomialFinsetSup_mul_subset [DecidableEq Var] (S₁ S₂ : Finset (TropMonomial Var)) :
    monomialFinsetSup (monomialFinsetMul S₁ S₂) ⊆
      monomialFinsetSup S₁ ∪ monomialFinsetSup S₂ := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨_, hm, hxm⟩
  rcases mem_monomialFinsetMul.mp hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  exact Finset.mem_union.mpr <| (Finset.mem_union.mp (Finsupp.support_add hxm)).imp
    (fun h => Finset.mem_biUnion.mpr ⟨m₁, hm₁, h⟩) (fun h => Finset.mem_biUnion.mpr ⟨m₂, hm₂, h⟩)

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
  | case1 _ hw => exact (Finset.notMem_empty _ hw).elim
  | case2 _ _ hgate | case3 _ _ _ hgate => simp [hgate, TropPoly.monomialSet]
  | case4 _ _ _ _ _ _ hgate ihu ihv =>
    ext m
    simp [TropCircuit.belowPoly_max hgate, TropPoly.monomialSet, ihu, ihv]
  | case5 _ _ _ _ _ _ hgate ihu ihv =>
    ext m
    simp [TropCircuit.belowPoly_plus hgate, TropPoly.monomialSet, mem_monomialFinsetMul, ihu, ihv]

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
  | case1 _ h | case3 _ h _ _ | case4 _ h _ _ _ =>
    rw [TropCircuit.belowMask_eq (dead := dead), TropCircuit.belowMask_eq (dead := insert u₀ dead)]
    simp [*]
  | case2 =>
    rw [TropCircuit.belowMask_eq (dead := insert u₀ dead)]
    ext m
    simp [mem_monomialFinsetMul]
  | case5 _ htd htu _ _ _ _ hgate ihu ihv =>
    rw [TropCircuit.belowMask_eq (dead := dead), TropCircuit.belowMask_eq (dead := insert u₀ dead)]
    simp only [htd, htu, Finset.mem_insert, false_or, ↓reduceIte, hgate, ihu, ihv,
      monomialFinsetMul, Finset.image₂_union_left]
    exact Finset.union_union_union_comm _ _ _ _
  | case6 _ htd htu _ _ _ _ hgate ihu ihv =>
    rw [TropCircuit.belowMask_eq (dead := dead), TropCircuit.belowMask_eq (dead := insert u₀ dead)]
    simp only [htd, htu, Finset.mem_insert, false_or, ↓reduceIte, hgate]
    ext m
    simp only [Finset.mem_union, mem_monomialFinsetMul]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases Finset.mem_union.mp (ihu ▸ hx) with hxu | hxu
      · rcases mem_monomialFinsetMul.mp hxu with ⟨a, ha, b, hb, rfl⟩
        exact Or.inl ⟨a + y, Or.inl ⟨a, ha, y, hy, rfl⟩, b, hb, by abel⟩
      · rcases Finset.mem_union.mp (ihv ▸ hy) with hyv | hyv
        · rcases mem_monomialFinsetMul.mp hyv with ⟨a, ha, b, hb, rfl⟩
          exact Or.inl ⟨a + x, Or.inr ⟨a, ha, x, hx, rfl⟩, b, hb, by abel⟩
        · exact Or.inr ⟨x, hxu, y, hyv, rfl⟩
    · rintro (⟨_, ⟨a, ha, y, hy, rfl⟩ | ⟨a, ha, x, hx, rfl⟩, b, hb, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
      · exact ⟨a + b, ihu ▸ Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b, hb, rfl⟩),
          y, hy, by abel⟩
      · exact ⟨x, hx, a + b,
          ihv ▸ Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b, hb, rfl⟩), by abel⟩
      · exact ⟨x, ihu ▸ Finset.mem_union_right _ hx, y, ihv ▸ Finset.mem_union_right _ hy, rfl⟩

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
  let w₀ := bad.min' ⟨Γ.output, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbig⟩⟩
  have hw₀_big : B < μ (Γ.belowMask dead w₀) := (Finset.mem_filter.mp (bad.min'_mem _)).2
  have hw₀_min (z : Fin Γ.size) (hlt : z.val < w₀.val) : μ (Γ.belowMask dead z) ≤ B :=
    not_lt.mp fun hgt =>
      not_le_of_gt hlt (bad.min'_le z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
  rw [TropCircuit.belowMask_eq] at hw₀_big
  split_ifs at hw₀_big with hdead
  · omega
  have hstep : ∃ u v : Fin Γ.size, u.val < w₀.val ∧ v.val < w₀.val ∧
      B < μ (Γ.belowMask dead u) + μ (Γ.belowMask dead v) := by
    cases hgate : Γ.gates w₀ <;> simp only [hgate] at hw₀_big
    · omega
    · exact absurd hw₀_big (not_lt_of_ge (hμ_var _))
    · exact ⟨_, _, ‹_›, ‹_›, hw₀_big.trans_le (hμ_max _ _)⟩
    · exact ⟨_, _, ‹_›, ‹_›, hw₀_big.trans_le (hμ_plus _ _)⟩
  obtain ⟨u, v, hu, hv, hsum_uv⟩ := hstep
  let u₀ : Fin Γ.size := if μ (Γ.belowMask dead u) ≤ μ (Γ.belowMask dead v) then v else u
  have hu₀ : μ (Γ.belowMask dead u₀) ≤ B ∧ B < 2 * μ (Γ.belowMask dead u₀) := by
    have := hw₀_min u hu
    have := hw₀_min v hv
    dsimp only [u₀]
    split_ifs <;> omega
  have hu₀_ne : (Γ.belowMask dead u₀).Nonempty := Finset.ne_empty_iff_nonempty.mp fun h => by
    rw [h, hμ_empty] at hu₀
    omega
  refine ⟨u₀, fun hmem => ?_, hu₀_ne, hu₀.1, hu₀.2⟩
  rw [TropCircuit.belowMask_eq] at hu₀_ne
  simp [hmem] at hu₀_ne

/-- Shared recursive mask-peeling rectangle cover: given a circuit `Γ` calculating a multilinear
polynomial `f`, a subset-hereditary invariant `P` holding on `f.monomialSet`, and a per-step
rectangle producer `hstep`, produces a cover of `f.monomialSet` by at most `Γ.size` rectangles
satisfying `R`. -/
private theorem TropCircuit.rect_mask_decomp [DecidableEq Var] {Γ : TropCircuit Var}
    {f : TropPoly Var} (hcalc : Γ.Calculates f) (hf : f.IsMultilinear)
    {P : Finset (TropMonomial Var) → Prop}
    {R : Finset (TropMonomial Var) → Finset (TropMonomial Var) → Prop}
    (hP₀ : P f.monomialSet)
    (hP_mono : ∀ {S₁ S₂}, S₁ ⊆ S₂ → P S₂ → P S₁)
    (hstep : ∀ (dead : Finset (Fin Γ.size)),
      P (Γ.belowMask dead Γ.output) → (Γ.belowMask dead Γ.output).Nonempty →
      R (Γ.belowMask dead Γ.output) {0} ∨
      ∃ (u₀ : Fin Γ.size) (_ : u₀ ∉ dead) (g₀ h₀ : Finset (TropMonomial Var)),
        monomialFinsetMul g₀ h₀ =
          monomialFinsetMul (Γ.relAbove dead u₀ Γ.output) (Γ.belowMask dead u₀) ∧
        R g₀ h₀) :
    ∃ (r : ℕ) (_ : r ≤ Γ.size) (g h : Fin r → Finset (TropMonomial Var)),
      f.monomialSet = Finset.univ.biUnion (fun i => monomialFinsetMul (g i) (h i)) ∧
      ∀ i, R (g i) (h i) := by
  have hset : Γ.belowMask ∅ Γ.output = f.monomialSet :=
    (Γ.belowMask_empty Γ.output).trans
      (TropPoly.equiv_iff_monomialSet_eq.mp (Γ.outputPoly_equiv_of_calculates hcalc hf))
  suffices ∀ (n : ℕ) (dead : Finset (Fin Γ.size)),
      P (Γ.belowMask dead Γ.output) → Γ.size - dead.card = n →
      ∃ (r : ℕ) (_ : r ≤ n) (g h : Fin r → Finset (TropMonomial Var)),
        Γ.belowMask dead Γ.output =
          Finset.univ.biUnion (fun i => monomialFinsetMul (g i) (h i)) ∧
        ∀ i, R (g i) (h i) by
    obtain ⟨r, hr, g, h, hdecomp, hR⟩ := this Γ.size ∅ (hset ▸ hP₀) rfl
    exact ⟨r, hr, g, h, hset ▸ hdecomp, hR⟩
  intro n
  induction n with
  | zero =>
    intro dead _ hcard
    have hle := (Finset.card_le_univ dead).trans_eq (Fintype.card_fin _)
    have hfin := Fintype.card_fin Γ.size
    refine ⟨0, le_rfl, Fin.elim0, Fin.elim0, ?_, fun i => i.elim0⟩
    rw [TropCircuit.belowMask_eq]
    simp [(Finset.eq_univ_of_card dead (by omega)).symm ▸ Finset.mem_univ _]
  | succ n ih =>
    intro dead hP hcard
    rcases (Γ.belowMask dead Γ.output).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, by simp [hemp], fun i => i.elim0⟩
    · rcases hstep dead hP hne with hbase | ⟨u₀, hu₀_ndead, g₀, h₀, hrect_eq, hrect_R⟩
      · refine ⟨1, by omega, fun _ => Γ.belowMask dead Γ.output, fun _ => {0}, ?_, fun _ => hbase⟩
        ext m
        simp [mem_monomialFinsetMul]
      · have hsplit := Γ.belowMask_split dead u₀ Γ.output
        have hle := (Finset.card_le_univ dead).trans_eq (Fintype.card_fin _)
        have hcard' : Γ.size - (insert u₀ dead).card = n := by
          rw [Finset.card_insert_of_notMem hu₀_ndead]
          omega
        obtain ⟨r', hr', g', h', heq', hR'⟩ := ih (insert u₀ dead)
          (hP_mono (fun _ hm => hsplit ▸ Finset.mem_union_right _ hm) hP) hcard'
        refine ⟨r' + 1, by omega, Fin.cons g₀ g', Fin.cons h₀ h', ?_, Fin.cases hrect_R hR'⟩
        ext m
        rw [hsplit, ← hrect_eq, heq']
        simp [Fin.exists_fin_succ]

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
  let μ : Finset (TropMonomial Var) → ℕ := fun S => (monomialFinsetSup S ∩ X).card
  refine TropCircuit.rect_mask_decomp hcalc hf (P := fun S => ∀ m ∈ S, IsMultilinearMonomial m) hf
    (fun hsub hP m hm => hP m (hsub hm))
    (R := fun A B => μ A ≤ 2 * X.card / 3 ∧ μ B ≤ 2 * X.card / 3) fun dead hmult_d _ => ?_
  by_cases hsmall : μ (Γ.belowMask dead Γ.output) ≤ 2 * X.card / 3
  · exact Or.inl ⟨hsmall, by simp [μ]⟩
  · right
    obtain ⟨u₀, hu₀_ndead, _, hu₀_le, hu₀_gt⟩ :=
      TropCircuit.exists_threshold_gate (Γ := Γ) (dead := dead) (μ := μ) (B := 2 * X.card / 3)
        (by simp [μ, monomialFinsetSup]) (by simp [μ])
        (fun x => (Finset.card_le_card (Finset.inter_subset_left.trans (c := {x})
          (by simp [monomialFinsetSup]))).trans <| (Finset.card_singleton x).trans_le (by omega))
        (fun S₁ S₂ => (congrArg Finset.card <|
          (congrArg (· ∩ X) (monomialFinsetSup_union S₁ S₂)).trans
            (Finset.union_inter_distrib_right _ _ _)).trans_le (Finset.card_union_le _ _))
        (fun S₁ S₂ =>
          (Finset.card_le_card ((Finset.inter_subset_inter_right
            (monomialFinsetSup_mul_subset S₁ S₂)).trans_eq
              (Finset.union_inter_distrib_right _ _ _))).trans (Finset.card_union_le _ _))
        (by omega)
    refine ⟨u₀, hu₀_ndead, Γ.relAbove dead u₀ Γ.output, Γ.belowMask dead u₀, rfl, ?_, hu₀_le⟩
    have hdisj : Disjoint (monomialFinsetSup (Γ.relAbove dead u₀ Γ.output) ∩ X)
        (monomialFinsetSup (Γ.belowMask dead u₀) ∩ X) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hx1).1 with ⟨a, ha, hxa⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hx2).1 with ⟨b, hb, hxb⟩
        have hmult_ab := hmult_d (a + b) (Γ.belowMask_split dead u₀ Γ.output ▸
          Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b, hb, rfl⟩)) x
        simp only [Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply] at hxa hxb hmult_ab
        omega
    dsimp only [μ] at hu₀_gt ⊢
    finset_card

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
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem monomialDeg_finsetMonomial (S : Finset Var) :
    monomialDeg (finsetMonomial S) = S.card := by
  classical
  rw [monomialDeg_eq_sum, finsetMonomial_support,
    Finset.sum_congr rfl (g := fun _ => 1) fun x hx => by simp [finsetMonomial_apply, hx]]
  simp

/-- Maximum monomial degree in a finite set of monomials (`0` if empty). -/
@[expose] noncomputable def maxMonomialDeg (S : Finset (TropMonomial Var)) : ℕ :=
  S.sup monomialDeg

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
  refine TropCircuit.rect_mask_decomp hcalc hf (P := fun S => ∀ m ∈ S, monomialDeg m = D) hdeg
    (fun hsub hP m hm => hP m (hsub hm))
    (R := fun A B => (∀ a ∈ A, D ≤ 3 * monomialDeg a ∧ 3 * monomialDeg a ≤ 2 * D) ∧
      (∀ b ∈ B, D ≤ 3 * monomialDeg b ∧ 3 * monomialDeg b ≤ 2 * D)) fun dead hdeg_d hne_d => ?_
  right
  have hmax_out : maxMonomialDeg (Γ.belowMask dead Γ.output) = D :=
    le_antisymm (Finset.sup_le fun m hm => (hdeg_d m hm).le)
      (let ⟨m, hm⟩ := hne_d; hdeg_d m hm ▸ Finset.le_sup (f := monomialDeg) hm)
  obtain ⟨u₀, hu₀_ndead, hu₀_ne, hu₀_le, hu₀_gt⟩ :=
    TropCircuit.exists_threshold_gate (Γ := Γ) (dead := dead) (μ := maxMonomialDeg) (B := 2 * D / 3)
      (by simp [maxMonomialDeg]) (by simp [maxMonomialDeg])
      (fun x => (Finset.sup_singleton.trans (monomialDeg_single x 1)).trans_le (by omega))
      (fun S₁ S₂ => Finset.sup_union.trans_le (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))
      (fun S₁ S₂ => Finset.sup_le fun _ hm =>
        let ⟨m₁, hm₁, m₂, hm₂, h⟩ := mem_monomialFinsetMul.mp hm
        h ▸ monomialDeg_add m₁ m₂ ▸
          Nat.add_le_add (Finset.le_sup (f := monomialDeg) hm₁)
            (Finset.le_sup (f := monomialDeg) hm₂))
      (by omega)
  obtain ⟨b₀, hb₀, hb₀_deg⟩ := Finset.exists_mem_eq_sup (Γ.belowMask dead u₀) hu₀_ne monomialDeg
  change maxMonomialDeg (Γ.belowMask dead u₀) = monomialDeg b₀ at hb₀_deg
  rcases (Γ.relAbove dead u₀ Γ.output).eq_empty_or_nonempty with hemp | ⟨a₀, ha₀⟩
  · exact ⟨u₀, hu₀_ndead, ∅, ∅, by simp [hemp], by simp⟩
  · have hsum_deg : ∀ a ∈ Γ.relAbove dead u₀ Γ.output, ∀ b ∈ Γ.belowMask dead u₀,
        monomialDeg a + monomialDeg b = D := fun a ha b hb =>
      (monomialDeg_add a b).symm.trans <| hdeg_d _ <| Γ.belowMask_split dead u₀ Γ.output ▸
        Finset.mem_union_left _ (mem_monomialFinsetMul.mpr ⟨a, ha, b, hb, rfl⟩)
    refine ⟨u₀, hu₀_ndead, Γ.relAbove dead u₀ Γ.output, Γ.belowMask dead u₀, rfl,
      fun a ha => ?_, fun b hb => ?_⟩
    · have := hsum_deg a ha b₀ hb₀
      omega
    · have := hsum_deg a₀ ha₀ b₀ hb₀
      have := hsum_deg a₀ ha₀ b hb
      omega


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
  suffices ∀ node : Fin Γ.size,
      ((Γ.mapVars f).belowPoly node).eval v =
        (Γ.belowPoly node).eval (fun x => match f x with | some y => v y | none => 0) from
    this Γ.output
  intro node
  fun_induction Γ.belowPoly node with
  | case1 node hgate =>
    rw [TropCircuit.belowPoly_eq (Γ := Γ.mapVars f) node]
    simp [TropCircuit.mapVars, TropGate.mapVars, hgate]
  | case2 node x hgate =>
    rw [TropCircuit.belowPoly_eq (Γ := Γ.mapVars f) node]
    cases hfx : f x <;> simp [TropCircuit.mapVars, TropGate.mapVars, hgate, hfx]
  | case3 node _ _ _ _ hgate iha ihb | case4 node _ _ _ _ hgate iha ihb =>
    rw [TropCircuit.belowPoly_eq (Γ := Γ.mapVars f) node]
    simp [show (Γ.mapVars f).gates node = (Γ.gates node).mapVars f from rfl, hgate,
      TropGate.mapVars, iha, ihb]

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
  have hstep (x : Var) (e : ℕ) : (TropPoly.varPow x e).monomialSet = {Finsupp.single x e} := by
    induction e with
    | zero => simp [TropPoly.varPow, TropPoly.monomialSet]
    | succ e ih =>
      simp [TropPoly.varPow, TropPoly.monomialSet, ih, ← Finsupp.single_add, Nat.one_add]
  have hfold (l : List Var) (acc : TropPoly Var) (M : TropMonomial Var)
      (hacc : acc.monomialSet = {M}) :
      (l.foldl (fun a x => .mul a (TropPoly.varPow x (m x))) acc).monomialSet =
        {M + (l.map fun x => Finsupp.single x (m x)).sum} := by
    induction l generalizing acc M with
    | nil => simpa using hacc
    | cons a l ih =>
      simpa [add_assoc] using ih _ (M + Finsupp.single a (m a))
        (by simp [TropPoly.monomialSet, hacc, hstep])
  rw [TropPoly.ofMonomial, hfold _ .constZero 0 (by simp [TropPoly.monomialSet]), zero_add,
    ← List.sum_toFinset _ m.support.nodup_toList, Finset.toList_toFinset]
  exact congrArg singleton (Finsupp.sum_single m)

theorem TropPoly.monomialSet_ofList {Var : Type*} [DecidableEq Var]
    (ms : List (TropMonomial Var)) (hne : ms ≠ []) :
    (TropPoly.ofList ms hne).monomialSet = ms.toFinset := by
  match ms with
  | [] => exact absurd rfl hne
  | [m] => simp [TropPoly.ofList, TropPoly.monomialSet_ofMonomial]
  | m :: m' :: ms'' =>
    ext x
    simp [TropPoly.ofList, TropPoly.monomialSet, TropPoly.monomialSet_ofMonomial,
      TropPoly.monomialSet_ofList (m' :: ms'') (by simp)]

theorem TropPoly.monomialSet_ofFinset {Var : Type*}
    (S : Finset (TropMonomial Var)) (hne : S.Nonempty) :
    (TropPoly.ofFinset S hne).monomialSet = S := by
  classical
  simp [TropPoly.ofFinset, TropPoly.monomialSet_ofList]

theorem TropPoly.isMultilinear_ofFinset_finsetMonomial {Var : Type*} [DecidableEq Var]
    (F : Finset (Finset Var)) (hne : F.Nonempty) :
    (TropPoly.ofFinset (F.image finsetMonomial) (hne.image _)).IsMultilinear := by
  intro m hm
  rcases Finset.mem_image.mp (TropPoly.monomialSet_ofFinset _ _ ▸ hm) with ⟨S, _, rfl⟩
  exact isMultilinear_finsetMonomial S

end ProblemPolynomials

end Cslib.Circuits.Tropical

