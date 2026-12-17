/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.CuttingPlanes
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance
import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Reification by redundance

Proof-producing combinators for the method of [Demirović, McCreesh, McIlree, Nordström, Oertel
and Sidorov][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024], which certifies dynamic programs
with VeriPB proofs about states and transitions: an extension variable `z` *reifies* a constraint
`C`, `z ⇔ C`, and the proof reasons about implications `⋀ R ⇒ C` (§2.1 of the paper;
`Cslib.Logic.PL.PBConstr.impl`). Each combinator emits steps of the kernel checker
`Cslib.Logic.PL.VeriPB.checkRed`, and each has a lemma that the checker accepts them. No checker
rule is added.

* **Reification** (§2.2). `reifyFwd z C` is `red z ⇒ C : z ↦ 0` and `reifyBwd z C` is
  `red ¬z ⇒ ¬C : z ↦ 1`, each with an empty subproof, as the kernel format requires (CakePB
  rejects `red` without one). For `z` fresh, every goal is autoproven: `C|ω` and the objective goal
  are trivially true, `ω` touches no constraint of the database, and for the second step the goal
  of `z ⇒ C` is weakly syntactically implied by `¬(C ⇒ z)` (proved through the linear forms of
  normalized constraints). So `Cslib.Logic.PL.VeriPB.runTop_reify` derives both halves for every
  `C` not mentioning `z` that is not a contradiction after normalization. That last hypothesis is
  needed: for a contradiction of slack above `1`, `negate` truncates its degree and the autoproof
  fails.
* **Wrapping and unwrapping** (§2.2). `resolveGuard a b K` adds `K` times the clause `b` to the
  implication `a`: from `r ⇒ C` and `s ⇒ r` it derives `s ⇒ C`, and from `r ⇒ C` and `r` it
  unwraps `C`; `runStep_resolveGuard_wrap` and `runStep_resolveGuard_unwrap` show that the derived
  constraint has exactly the linear form of `s ⇒ C`, or of `C`, so it is that constraint up to the
  order of its terms. Lifting a whole integer cutting-planes derivation under a guard, an
  unsaturated step after the paper's Theorem 1, is in
  `CslibFrontier.Logics.Propositional.CuttingPlanes.Reification`; lifting VeriPB derivations,
  with saturation and RUP, remains open in #7222.

Fusion resolution under implications (§3.2) is not provided here; it is also open in #7222.
The certified knapsack of `CslibFrontier.Logics.Propositional.PseudoBoolean.Knapsack` reifies its
layer states `S^i_{w,p}` and their partial sums by `reify`; its transitions add the halves of these
reifications and close by RUP.

## Main definitions

* `Cslib.Logic.PL.PBConstr.impl`: the implication `⋀ R ⇒ C`.
* `Cslib.Logic.PL.VeriPB.State.fresh`: a variable occurs nowhere in the checker state.
* `Cslib.Logic.PL.VeriPB.reifyFwd`, `Cslib.Logic.PL.VeriPB.reifyBwd`,
  `Cslib.Logic.PL.VeriPB.reify`: the reification steps.
* `Cslib.Logic.PL.VeriPB.resolveGuard`: wrapping and unwrapping.

## Main results

* `Cslib.Logic.PL.PBConstr.holds_impl`: the meaning of `⋀ R ⇒ C`.
* `Cslib.Logic.PL.VeriPB.stepTop_red_of_covered`: a `red` step whose goals are all autoproven is
  accepted.
* `Cslib.Logic.PL.VeriPB.stepTop_reifyFwd`, `Cslib.Logic.PL.VeriPB.stepTop_reifyBwd`,
  `Cslib.Logic.PL.VeriPB.runTop_reify`: the reification is accepted for a fresh variable.
* `Cslib.Logic.PL.VeriPB.runStep_resolveGuard`, `Cslib.Logic.PL.VeriPB.runStep_resolveGuard_wrap`,
  `Cslib.Logic.PL.VeriPB.runStep_resolveGuard_unwrap`: a guard resolution is accepted, and wraps or
  unwraps exactly.

## References

* [E. Demirović, C. McCreesh, M. J. McIlree, J. Nordström, A. Oertel, K. Sidorov, *Pseudo-Boolean
  Reasoning About States and Transitions to Certify Dynamic Programming and Decision Diagram
  Algorithms*][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024]
-/

public section

namespace Cslib.Logic.PL

open Std.Sat (Literal)

namespace PBConstr

/-! ### Implications -/

/-- **The implication `⋀ R ⇒ c`** (§2.1 of the paper): each literal `ℓ` of `R` adds the term
`d ¬ℓ`, for the degree `d` of `c`. A false literal of `R` satisfies it on its own. -/
@[expose] def impl (R : List (Literal ℕ)) (c : PBConstr) : PBConstr :=
  ⟨R.map (fun l => (c.degree, Std.Sat.Literal.negate l)) ++ c.terms, c.degree⟩

theorem holds_impl (σ : ℕ → Bool) (R : List (Literal ℕ)) (c : PBConstr) :
    (impl R c).Holds σ ↔ ((∀ l ∈ R, Literal.eval σ l = true) → c.Holds σ) := by
  unfold impl Holds
  simp only [lhs_append]
  by_cases h : ∀ l ∈ R, Literal.eval σ l = true
  · have h0 : lhs σ (R.map fun l => (c.degree, Std.Sat.Literal.negate l)) = 0 := List.sum_eq_zero
      (List.forall_mem_map.2 (List.forall_mem_map.2 fun l hl => by simp [termVal, h l hl]))
    rw [h0, Nat.zero_add]
    exact ⟨fun h' _ => h', fun h' => h' h⟩
  · push Not at h
    obtain ⟨l, hl, hf⟩ := h
    have hle : c.degree ≤ lhs σ (R.map fun l => (c.degree, Std.Sat.Literal.negate l)) := by
      simpa [lhs, termVal, hf] using List.le_sum_of_mem (List.mem_map_of_mem (f := termVal σ)
        (List.mem_map_of_mem (f := fun l => (c.degree, Std.Sat.Literal.negate l)) hl))
    exact ⟨fun _ h' => absurd (h' l hl) hf, fun _ => le_trans hle (Nat.le_add_right _ _)⟩

/-- `c ⇒ z`, as `¬z ⇒ ¬c`. -/
theorem holds_impl_neg_negate (σ : ℕ → Bool) (z : ℕ) (c : PBConstr) :
    (impl [(z, false)] c.negate).Holds σ ↔ (c.Holds σ → σ z = true) := by
  rw [holds_impl, holds_negate]
  simp only [List.mem_singleton, forall_eq, Literal.eval_mk]
  cases σ z <;> simp

/-! ### Linear forms of normalized constraints -/

/-- The variables of a linear form. -/
private abbrev keys (L : List (ℕ × ℤ)) : List ℕ := L.map Prod.fst

/-- The coefficients of a linear form. -/
private noncomputable abbrev sing (L : List (ℕ × ℤ)) : ℕ →₀ ℤ :=
  (L.map fun e => Finsupp.single e.1 e.2).sum

private theorem nodup_keys_subLinear {L : List (ℕ × ℤ)} (h : (keys L).Nodup) :
    ∀ L' : List (ℕ × ℤ), (keys (VeriPB.subLinear L L')).Nodup
  | [] => h
  | _ :: L' => nodup_map_fst_insertCoeff (nodup_keys_subLinear h L')

private theorem sing_insertCoeff (v : ℕ) (a : ℤ) (L : List (ℕ × ℤ)) :
    sing (insertCoeff v a L) = Finsupp.single v a + sing L := by
  induction L with
  | nil => simp [sing, insertCoeff]
  | cons e L ih =>
    obtain ⟨u, b⟩ := e
    by_cases h : u = v
    · subst h
      simp only [sing, insertCoeff, ↓reduceIte, List.map_cons, List.sum_cons, Finsupp.single_add]
      abel
    · simp only [sing, insertCoeff, h, ↓reduceIte, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      abel

private theorem sing_subLinear (L : List (ℕ × ℤ)) :
    ∀ L' : List (ℕ × ℤ), sing (VeriPB.subLinear L L') = sing L - sing L'
  | [] => by simp [sing, VeriPB.subLinear]
  | e :: L' => by
    rw [show VeriPB.subLinear L (e :: L') = insertCoeff e.1 (-e.2) (VeriPB.subLinear L L') from rfl,
      sing_insertCoeff, sing_subLinear L L']
    simp only [sing, List.map_cons, List.sum_cons, Finsupp.single_neg]
    abel

private theorem sing_apply_of_not_mem {x : ℕ} {L : List (ℕ × ℤ)} (h : x ∉ keys L) :
    sing L x = 0 := by
  induction L with
  | nil => simp [sing]
  | cons e L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have := ih h.2
    simp only [sing] at this ⊢
    simp [Ne.symm h.1, this]

private theorem sing_apply_of_mem {L : List (ℕ × ℤ)} (h : (keys L).Nodup) {e : ℕ × ℤ}
    (he : e ∈ L) : sing L e.1 = e.2 := by
  induction L with
  | nil => simp at he
  | cons f L ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 he with rfl | he
    · have := sing_apply_of_not_mem h.1
      simp only [sing] at this ⊢
      simp [this]
    · have hne : f.1 ≠ e.1 := fun hfe => h.1 (hfe ▸ List.mem_map_of_mem he)
      have := ih h.2 he
      simp only [sing] at this ⊢
      simp [hne, this]

/-- **Weak syntactic implication from coefficients**: `D` weakly syntactically implies `C` when
each coefficient of the linear form of `D` is at most that of `C` and the bound of `C` is at most
that of `D`. -/
theorem weakImplies_of_le {D C : PBConstr} (hcf : ∀ v, cf D.terms v ≤ cf C.terms v)
    (hb : (C.degree : ℤ) - negSum C.terms ≤ (D.degree : ℤ) - negSum D.terms) :
    VeriPB.weakImplies D C = true := by
  unfold VeriPB.weakImplies
  have hnd := nodup_keys_subLinear (nodup_map_fst_toLinear D.terms) (toLinear C.terms)
  have h0 : VeriPB.posMass (VeriPB.subLinear (toLinear D.terms) (toLinear C.terms)) = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun e he => by
      have hs := sing_apply_of_mem hnd he
      rw [sing_subLinear, FunLike.coe_sub, Pi.sub_apply, sing, sing, ← cf_eq_lin,
        ← cf_eq_lin] at hs
      have := hcf e.1
      omega)
  simp [h0, hb]

/-- A constraint of degree `0` normalizes to degree `0`. -/
theorem normalize_degree_of_degree_zero (ts : List (ℕ × Literal ℕ)) :
    (⟨ts, 0⟩ : PBConstr).normalize.degree = 0 :=
  normalize_degree_eq_zero fun _ => Nat.zero_le _

theorem not_mem_vars_negate {z : ℕ} {c : PBConstr} (h : z ∉ c.vars) : z ∉ c.negate.vars := by
  intro hm
  apply h
  apply mem_vars_of_mem_vars_normalize
  have hv : c.negate.vars = c.normalize.vars := by
    simp only [vars, negate, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  rwa [hv] at hm

private theorem find_single (z : ℕ) (w : VeriPB.WVal) (v : ℕ) :
    VeriPB.Witness.find [(z, w)] v = if v = z then some w else none := by
  by_cases h : v = z
  · subst h
    simp [VeriPB.Witness.find]
  · have hb : (z == v) = false := by simp [Ne.symm h]
    simp [VeriPB.Witness.find, List.find?, hb, h]

/-- The objective goal of a witness on a variable outside the objective is trivially true. -/
theorem objGoal_normalize_degree {z : ℕ} {w : VeriPB.WVal} {f : VeriPB.Objective}
    (h : z ∉ f.lin.map (·.1)) : (VeriPB.objGoal f [(z, w)]).normalize.degree = 0 :=
  normalize_degree_eq_zero fun σ => (VeriPB.holds_objGoal σ f [(z, w)]).2 <| le_of_eq <| by
    rw [VeriPB.Objective.eval, VeriPB.Objective.eval]
    congr 1
    refine linVal_congr fun e he => ?_
    have hne : e.1 ≠ z := fun h' => h (h' ▸ List.mem_map_of_mem he)
    simp [VeriPB.Witness.apply, find_single, hne]

/-- `(z ⇒ c)|_{z ↦ 0}` is trivially true. -/
private theorem substC_zero_impl_pos (z : ℕ) (c : PBConstr) :
    (VeriPB.Witness.substC [(z, .zero)] (impl [(z, true)] c)).normalize.degree = 0 :=
  normalize_degree_eq_zero fun σ => (VeriPB.Witness.holds_substC σ [(z, .zero)] _).2
    ((holds_impl ..).2 fun h => by
      have := h (z, true) List.mem_cons_self
      simp [VeriPB.Witness.apply, find_single] at this)

/-- `(c ⇒ z)|_{z ↦ 1}` is trivially true. -/
private theorem substC_one_impl_neg (z : ℕ) (c : PBConstr) :
    (VeriPB.Witness.substC [(z, .one)] (impl [(z, false)] c)).normalize.degree = 0 :=
  normalize_degree_eq_zero fun σ => (VeriPB.Witness.holds_substC σ [(z, .one)] _).2
    ((holds_impl ..).2 fun h => by
      have := h (z, false) List.mem_cons_self
      simp [VeriPB.Witness.apply, find_single] at this)

theorem touchedTrue_of_not_mem {z : ℕ} {w : VeriPB.WVal} {c : PBConstr} (h : z ∉ c.vars) :
    VeriPB.Witness.touchedTrue [(z, w)] c = true := by
  simp only [VeriPB.Witness.touchedTrue, List.all_eq_true]
  intro t ht
  have : termVar t ≠ z := fun he => h (he ▸ List.mem_map_of_mem ht)
  simp [find_single, this]

/-! ### The linear-form calculus

The linear form of a constraint is its coefficient function `cf` and its bound
`bnd = degree - negSum`. Normalization keeps the coefficients and clamps the bound at `-nP`, the
negative part; sums, multiples, negation and division act linearly on the forms, up to that
clamp and to rounding. -/

/-- The negative part `∑ᵥ max(0, -aᵥ)` of a coefficient function. -/
private noncomputable def nP (f : ℕ →₀ ℤ) : ℕ := f.sum fun _ a => (-a).toNat

/-- The bound of the linear form of a constraint. -/
private def bnd (c : PBConstr) : ℤ := c.degree - negSum c.terms

private theorem nP_add_single {f : ℕ →₀ ℤ} {v : ℕ} (a : ℤ) (h : f v = 0) :
    nP (f + Finsupp.single v a) = nP f + (-a).toNat := by
  rw [nP, nP, Finsupp.sum_add_index_of_disjoint, Finsupp.sum_single_index rfl]
  rw [Finset.disjoint_iff_ne]
  intro x hx y hy hxy
  subst hxy
  have := Finsupp.support_single_subset hy
  simp only [Finset.mem_singleton] at this
  subst this
  exact (Finsupp.mem_support_iff.1 hx) h

private theorem nP_cf_of_nodup {ts : List (ℕ × Literal ℕ)} (h : (ts.map termVar).Nodup) :
    nP (cf ts) = negSum ts := by
  induction ts with
  | nil => simp [nP]
  | cons t ts ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [cf_cons, add_comm, nP_add_single _ (cf_apply_of_notMem h.1), ih h.2, negSum_cons]
    obtain ⟨a, v, b⟩ := t
    cases b <;> simp [termCoeff, Nat.add_comm]

private theorem negMass_toLinear_eq (ts : List (ℕ × Literal ℕ)) :
    negMass (toLinear ts) = nP (cf ts) := by
  have h1 : negSum (⟨ts, 0⟩ : PBConstr).normalize.terms = negMass (toLinear ts) :=
    negSum_fromLinear _ _
  rw [← h1, ← nP_cf_of_nodup (nodup_termVar_normalize ⟨ts, 0⟩), cf_normalize]

private theorem nP_cf_le_negSum (ts : List (ℕ × Literal ℕ)) : nP (cf ts) ≤ negSum ts := by
  have h0 := normalize_degree_of_degree_zero ts
  have h1 := bound_toIneq_le_normalize ⟨ts, 0⟩
  rw [toIneq_eq, toIneq_eq, h0, ← nP_cf_of_nodup (nodup_termVar_normalize ⟨ts, 0⟩),
    cf_normalize] at h1
  simp only [Nat.cast_zero, zero_sub] at h1
  omega

private theorem bnd_normalize (c : PBConstr) :
    bnd c.normalize = max (bnd c) (-(nP (cf c.terms) : ℤ)) := by
  rw [bnd, normalize, negSum_fromLinear]
  simp only [bnd, fromLinear, negMass_toLinear_eq]
  omega

private theorem bnd_negate {c : PBConstr} (hnc : ¬ c.normalize.IsContradiction) :
    bnd c.negate = 1 - bnd c.normalize := by
  unfold IsContradiction at hnc
  have := negSum_add_negSum_negate c.normalize.terms
  simp only [bnd, negate]
  omega

private theorem bnd_le_nP_neg {c : PBConstr} (hnc : ¬ c.normalize.IsContradiction) :
    bnd c.normalize ≤ nP (-cf c.terms) := by
  have hnd : (c.negate.terms.map termVar).Nodup := by
    have := nodup_termVar_normalize c
    simp only [negate, List.map_map]
    convert this using 2
    ext ⟨_, _, _⟩
    rfl
  have h1 := nP_cf_of_nodup hnd
  rw [show cf c.negate.terms = -cf c.terms by rw [negate, cf_map_negate, cf_normalize]] at h1
  have h2 := negSum_add_negSum_negate c.normalize.terms
  unfold IsContradiction at hnc
  simp only [bnd, negate] at h1 h2 ⊢
  omega

private theorem cf_add' (c d : PBConstr) : cf (c.add d).terms = cf c.terms + cf d.terms := by
  rw [add, cf_normalize, cf_append]

private theorem bnd_add (c d : PBConstr) :
    bnd (c.add d) = max (bnd c + bnd d) (-(nP (cf c.terms + cf d.terms) : ℤ)) := by
  rw [add, bnd_normalize, cf_append]
  simp only [bnd, negSum_append]
  push_cast
  ring_nf

private theorem cf_mul' (k : ℕ) (c : PBConstr) : cf (c.mul k).terms = (k : ℤ) • cf c.terms := by
  rw [mul, cf_normalize, cf_map_mul]

private theorem bnd_mul (k : ℕ) (c : PBConstr) :
    bnd (c.mul k) = max (k * bnd c) (-(nP ((k : ℤ) • cf c.terms) : ℤ)) := by
  rw [mul, bnd_normalize, cf_map_mul]
  simp only [bnd, negSum_map_mul]
  push_cast
  ring_nf

/-- The negated-guard term of `⋀ R ⇒ c` on the literal `l`, as a coefficient. -/
private theorem termCoeff_guard (a : ℕ) (l : Literal ℕ) :
    termCoeff (a, Std.Sat.Literal.negate l) = if l.2 then -(a : ℤ) else a := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [termCoeff, Std.Sat.Literal.negate]

private theorem cf_impl_single (l : Literal ℕ) (c : PBConstr) :
    cf (impl [l] c).terms =
      cf c.terms + Finsupp.single l.1 (if l.2 then -(c.degree : ℤ) else c.degree) := by
  rw [show (impl [l] c).terms = (c.degree, Std.Sat.Literal.negate l) :: c.terms from rfl, cf_cons,
    termCoeff_guard, add_comm]
  obtain ⟨v, b⟩ := l
  rfl

private theorem bnd_impl_single (l : Literal ℕ) (c : PBConstr) :
    bnd (impl [l] c) = bnd c - (if l.2 then (c.degree : ℤ) else 0) := by
  simp only [bnd, impl, List.map_cons, List.map_nil, List.singleton_append, negSum_cons]
  obtain ⟨v, b⟩ := l
  cases b <;> simp [Std.Sat.Literal.negate]

private theorem nP_impl_single {l : Literal ℕ} {c : PBConstr} (h : l.1 ∉ c.vars) :
    nP (cf (impl [l] c).terms) = nP (cf c.terms) + (if l.2 then c.degree else 0) := by
  rw [cf_impl_single, nP_add_single _ (cf_apply_of_notMem h)]
  cases l.2 <;> simp

/-! ### Autoproof of reverse reification -/

/-- The part of a constraint on the variable `z`, all of whose literals are negative. -/
private theorem zpart {z : ℕ} :
    ∀ ts : List (ℕ × Literal ℕ), (∀ t ∈ ts, termVar t = z → termPos t = false) →
      (negSum (ts.filter (termVar · == z)) : ℤ) = -(cf ts z) ∧
        cf (ts.filter (termVar · == z)) = Finsupp.single z (cf ts z)
  | [], _ => by simp
  | t :: ts, h => by
    obtain ⟨ih₁, ih₂⟩ := zpart ts fun u hu => h u (List.mem_cons_of_mem _ hu)
    by_cases ht : termVar t = z
    · have hp := h t List.mem_cons_self ht
      simp only [List.filter_cons, ht, beq_self_eq_true, ↓reduceIte, negSum_cons, hp,
        Bool.false_eq_true, cf_cons, add_apply, Finsupp.single_eq_same, ih₂]
      refine ⟨?_, by rw [Finsupp.single_add]⟩
      push_cast [ih₁]
      simp [termCoeff, hp]
      ring
    · have hz : (Finsupp.single (termVar t) (termCoeff t)) z = 0 :=
        Finsupp.single_eq_of_ne (Ne.symm ht)
      simp only [List.filter_cons, beq_iff_eq, ht, ↓reduceIte, cf_cons, add_apply, hz,
        zero_add]
      exact ⟨ih₁, ih₂⟩

/-- `z ↦ 1` on a constraint whose terms on `z` are negative drops those terms. -/
private theorem substC_one {z : ℕ} {c : PBConstr}
    (h : ∀ t ∈ c.terms, termVar t = z → termPos t = false) :
    VeriPB.Witness.substC [(z, .one)] c = ⟨c.terms.filter (termVar · != z), c.degree⟩ := by
  suffices ∀ ts : List (ℕ × Literal ℕ), (∀ t ∈ ts, termVar t = z → termPos t = false) →
      ts.flatMap (fun t => (VeriPB.Witness.substTerm [(z, .one)] t).1) =
        ts.filter (termVar · != z) ∧
        (ts.map fun t => (VeriPB.Witness.substTerm [(z, .one)] t).2).sum = 0 by
    obtain ⟨h₁, h₂⟩ := this c.terms h
    simp [VeriPB.Witness.substC, h₁, h₂]
  intro ts hts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
    by_cases ht : termVar t = z
    · have hp := hts t List.mem_cons_self ht
      have : VeriPB.Witness.substTerm [(z, .one)] t = ([], 0) := by
        simp [VeriPB.Witness.substTerm, find_single, ht, hp]
      simp [this, ih₁, ih₂, ht]
    · have : VeriPB.Witness.substTerm [(z, .one)] t = ([t], 0) := by
        simp [VeriPB.Witness.substTerm, find_single, ht]
      simp [this, ih₁, ih₂, ht]

/-- **The reverse reification is autoproven against the forward one**: `¬(c ⇒ z)` weakly
syntactically implies `(z ⇒ c)|_{z ↦ 1}`, for `z` not in `c` and `c` not a contradiction after
normalization. Both have the linear form of `c`, and the first adds `-K z`. -/
private theorem weakImplies_reify {z : ℕ} {c : PBConstr} (hz : z ∉ c.vars)
    (hnc : ¬ c.normalize.IsContradiction) :
    VeriPB.weakImplies (impl [(z, false)] c.negate).negate
      (VeriPB.Witness.substC [(z, .one)] (impl [(z, true)] c).normalize) = true := by
  set γ := cf c.terms
  set Q := c.negate
  set Y := impl [(z, false)] Q
  set X := impl [(z, true)] c
  have hγz : γ z = 0 := cf_apply_of_notMem hz
  have hQcf : cf Q.terms = -γ := by
    rw [show Q.terms = c.normalize.terms.map fun t => (t.1, Std.Sat.Literal.negate t.2) from rfl,
      cf_map_negate, cf_normalize]
  have hYcf : cf Y.terms = -γ + Finsupp.single z (Q.degree : ℤ) := by
    simpa [Y, hQcf] using cf_impl_single (z, false) Q
  have hMcf : cf Y.negate.terms = γ - Finsupp.single z (Q.degree : ℤ) := by
    rw [show Y.negate.terms = Y.normalize.terms.map fun t => (t.1, Std.Sat.Literal.negate t.2)
      from rfl, cf_map_negate, cf_normalize, hYcf]
    abel
  have hYnc : ¬ Y.normalize.IsContradiction := fun hc =>
    hc.not_holds (fun _ => true) ((holds_normalize ..).2
      ((holds_impl ..).2 fun h => by simp at h))
  have hMbnd : bnd Y.negate = bnd c.normalize := by
    have h1 := bnd_negate hYnc
    have h2 := bnd_normalize Y
    have h3 : bnd Y = bnd Q := by simpa [Y] using bnd_impl_single (z, false) Q
    have h4 : bnd Q = 1 - bnd c.normalize := bnd_negate hnc
    have h5 : nP (cf Y.terms) = nP (-γ) := by
      simpa [Y, hQcf] using nP_impl_single (l := (z, false)) (c := Q) (not_mem_vars_negate hz)
    have h6 : bnd c.normalize ≤ nP (-γ) := bnd_le_nP_neg hnc
    omega
  have hXcf : cf X.terms = γ + Finsupp.single z (-(c.degree : ℤ)) := by
    simpa [X] using cf_impl_single (z, true) c
  have hneg : ∀ t ∈ X.normalize.terms, termVar t = z → termPos t = false := by
    intro t ht htz
    have hpos := pos_of_mem_normalize ht
    have hcoef := cf_apply_of_nodup (nodup_termVar_normalize X) ht
    rw [cf_normalize, hXcf, htz] at hcoef
    simp only [add_apply, Finsupp.single_eq_same, hγz, zero_add] at hcoef
    cases hp : termPos t
    · rfl
    · simp only [termCoeff, hp, ↓reduceIte] at hcoef
      omega
  obtain ⟨hzs, hzc⟩ := zpart X.normalize.terms hneg
  have hfc := cf_filter_add (fun t => termVar t != z) X.normalize.terms
  have hfs := negSum_filter_add (fun t => termVar t != z) X.normalize.terms
  rw [VeriPB.filter_not_bne] at hfc hfs
  rw [cf_normalize, hXcf] at hzc hfc hzs
  simp only [add_apply, Finsupp.single_eq_same, hγz, zero_add] at hzc hzs
  rw [substC_one hneg]
  have hGcf : cf (X.normalize.terms.filter (termVar · != z)) = γ := by
    rw [hzc] at hfc
    exact add_right_cancel hfc
  have hGbnd : bnd ⟨X.normalize.terms.filter (termVar · != z), X.normalize.degree⟩ =
      bnd c.normalize := by
    have h1 := bnd_normalize X
    have h2 : bnd X = bnd c - c.degree := by simpa [X] using bnd_impl_single (z, true) c
    have h3 : nP (cf X.terms) = nP (cf c.terms) + c.degree := by
      simpa [X] using nP_impl_single (l := (z, true)) hz
    have h4 := bnd_normalize c
    have h5 : bnd ⟨X.normalize.terms.filter (termVar · != z), X.normalize.degree⟩ =
        bnd X.normalize + c.degree := by
      simp only [bnd] at hzs ⊢
      omega
    omega
  refine weakImplies_of_le (fun v => ?_) ?_
  · rw [hMcf, hGcf, sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  · change bnd _ ≤ bnd Y.negate
    omega

/-- The linear form of the normal form of `C`, from its coefficients and the bound `β`. -/
private theorem toIneq_eq' (c : PBConstr) : c.toIneq = ⟨cf c.terms, bnd c⟩ := toIneq_eq c

private theorem nP_single (v : ℕ) (a : ℤ) : nP (Finsupp.single v a) = (-a).toNat :=
  Finsupp.sum_single_index (by simp)

private theorem nP_pair {u v : ℕ} (huv : u ≠ v) (a b : ℤ) :
    nP (Finsupp.single u a + Finsupp.single v b) = (-a).toNat + (-b).toNat := by
  rw [nP_add_single _ (by simp [huv]), nP_single]

/-- The clause `l ∨ z` of two literals on distinct variables. -/
private theorem toPB_pair {l : Literal ℕ} {z : ℕ} (h : l.1 ≠ z) :
    Clause.toPB [l, (z, true)] = ⟨[(1, l), (1, (z, true))], 1⟩ := by
  have : [l, (z, true)].Nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    rintro rfl
    exact h rfl
  simp [Clause.toPB, List.dedup_eq_self.2 this]

/-- The common computation of guard resolution: `z ⇒ C` plus `deg C` times a constraint `d` of
coefficients `z + a u`, for `a ∈ {-1, 0, 1}`, a variable `u` outside `C` and other than `z`, and
bound `1 - max(0, -a)`. -/
private theorem toIneq_add_mul_of {z u : ℕ} {a : ℤ} {c d : PBConstr} (hz : z ∉ c.vars)
    (hu : u ∉ c.vars) (huz : u ≠ z) (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hδ : cf d.terms = Finsupp.single z 1 + Finsupp.single u a) (hdb : bnd d = 1 - (-a).toNat) :
    ((impl [(z, true)] c).normalize.add (d.normalize.mul c.degree)).toIneq =
      ⟨cf c.terms + Finsupp.single u (c.degree * a),
        max (bnd c) (-(nP (cf c.terms) : ℤ)) - c.degree * (-a).toNat⟩ := by
  have hγu := cf_apply_of_notMem hu
  have hsum : cf (impl [(z, true)] c).terms + (c.degree : ℤ) • cf d.terms =
      cf c.terms + Finsupp.single u (c.degree * a) := by
    rw [cf_impl_single, hδ, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp only [↓reduceIte, smul_eq_mul, mul_one]
    abel_nf
    simp
  have hnsum : nP (cf c.terms + Finsupp.single u (c.degree * a)) =
      nP (cf c.terms) + (-(c.degree * a)).toNat := nP_add_single _ hγu
  have hdn : nP (cf d.terms) = (-a).toNat := by
    rw [hδ, nP_pair (Ne.symm huz)]
    simp
  have hmn : nP ((c.degree : ℤ) • cf d.terms) = (-(c.degree * a)).toNat := by
    rw [hδ, smul_add, Finsupp.smul_single, Finsupp.smul_single, nP_pair (Ne.symm huz)]
    simp only [smul_eq_mul, mul_one]
    omega
  have h1 := bnd_normalize (impl [(z, true)] c)
  have h2 := bnd_normalize d
  have h3 := bnd_mul c.degree d.normalize
  have h4 := bnd_add (impl [(z, true)] c).normalize (d.normalize.mul c.degree)
  simp only [cf_normalize, cf_mul'] at h3 h4
  rw [hsum, hnsum] at h4
  have hb1 := bnd_impl_single (z, true) c
  have hn1 := nP_impl_single (l := (z, true)) hz
  have hnc := nP_cf_le_negSum c.terms
  rw [toIneq_eq', cf_add', cf_mul', cf_normalize, cf_normalize, hsum]
  congr 1
  rw [h4, h3, h2, h1, hb1, hn1, hdb, hdn, hmn]
  simp only [bnd, ↓reduceIte] at *
  rcases ha with rfl | rfl | rfl <;> simp <;> omega

/-- **Wrapping by guard resolution, exactly**: `z ⇒ C` plus `deg C` times the clause `¬s ∨ z`
(that is, `s ⇒ z`), both normalized, has the linear form of `s ⇒ C`, normalized, so it is that
implication up to the order of its terms. Here `z` and the variable of `s` are distinct and not in
`C`. -/
theorem toIneq_resolveGuard_clause {z : ℕ} {s : Literal ℕ} {c : PBConstr} (hz : z ∉ c.vars)
    (hs : s.1 ∉ c.vars) (hsz : s.1 ≠ z) :
    ((impl [(z, true)] c).normalize.add
        ((Clause.toPB [Std.Sat.Literal.negate s, (z, true)]).normalize.mul c.degree)).toIneq =
      (impl [s] c).normalize.toIneq := by
  obtain ⟨v, b⟩ := s
  have hne : (Std.Sat.Literal.negate (v, b)).1 ≠ z := hsz
  rw [toPB_pair hne]
  rw [toIneq_add_mul_of (u := v) (a := if b then -1 else 1) hz hs hsz
    (by cases b <;> simp) (by
      simp only [cf_cons, cf_nil, add_zero, termCoeff_guard]
      cases b <;> simp [termCoeff, Std.Sat.Literal.negate, add_comm])
    (by cases b <;> simp [bnd, negSum, Std.Sat.Literal.negate])]
  rw [toIneq_eq' (impl [(v, b)] c).normalize, cf_normalize, cf_impl_single, bnd_normalize,
    bnd_impl_single, nP_impl_single hs]
  have hnc := nP_cf_le_negSum c.terms
  congr 1
  · cases b <;> simp
  · simp only [bnd] at *
    cases b
    · simp
    · simp
      omega

/-- **Unwrapping by guard resolution, exactly**: `z ⇒ C` plus `deg C` times the unit clause `z`,
both normalized, has the linear form of `C`, normalized, for `z` not in `C`. -/
theorem toIneq_resolveGuard_unit {z : ℕ} {c : PBConstr} (hz : z ∉ c.vars) :
    ((impl [(z, true)] c).normalize.add
        ((⟨[(1, (z, true))], 1⟩ : PBConstr).normalize.mul c.degree)).toIneq =
      c.normalize.toIneq := by
  obtain ⟨u, hu, huz⟩ : ∃ u, u ∉ c.vars ∧ u ≠ z := by
    refine ⟨(z :: c.vars).sum + 1, fun h => ?_, fun h => ?_⟩
    · have := List.le_sum_of_mem (List.mem_cons_of_mem z h)
      omega
    · have := List.le_sum_of_mem (List.mem_cons_self (a := z) (l := c.vars))
      omega
  rw [toIneq_add_mul_of (u := u) (a := 0) hz hu huz (by simp) (by simp [termCoeff])
    (by simp [bnd, negSum]), toIneq_eq' c.normalize, cf_normalize, bnd_normalize]
  simp

end PBConstr

namespace VeriPB

open PBConstr

/-! ### Accepted `red` steps -/

/-- **An autoproven `red` step is accepted**: `red C : ω` without a subproof, whose goals are all
covered without one, adds `C` at the next number. The witness leaves the preserved set and the
loaded order alone; the goal `C|ω` and the objective goal are trivially true after normalization;
and for each constraint `D` of the goal set (the database, or the core set in
strengthening-to-core mode), `ω` sets every literal of `D` it touches true or `¬C` weakly
syntactically implies `D|ω`. -/
theorem stepTop_red_of_covered {F : List PBConstr} {obj : Option Objective} {s : State}
    {c : PBConstr} {ω : Witness} {sub : Option (List RedItem)} (hsub : sub.getD [] = [])
    (hp : presFree s.pres ω = true)
    (hord : ∀ L, s.order = some L → L.untouched ω = true)
    (h1 : (Witness.substC ω c).normalize.degree = 0)
    (hobj : ∀ f, s.obj = some f → (objGoal f ω).normalize.degree = 0)
    (hgs : ∀ e ∈ (if s.tcb then s.core else s.db),
      Witness.touchedTrue ω e.2 = true ∨ weakImplies c.negate (Witness.substC ω e.2) = true) :
    stepTop F obj s (.red c ω sub none) =
      some (s.addStrengthened (if sub.isSome then s.next + 1 else s.next) c) := by
  have hok : redOk s.obj s.order s.db (if s.tcb then s.core else s.db) ω c false
      ((s.next, c.negate) :: s.db) [] none = true := by
    dsimp only [redOk, visible, goalCovered, objuCovered, substCovered]
    simp only [List.filter_nil, List.map_nil, Bool.false_or, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨?_, by simp [h1]⟩, ?_⟩, ?_, fun e he => ?_⟩
    · cases ho : s.order <;> simp [hord, ho]
    · cases ho : s.order <;> simp [hord, ho]
    · cases hf : s.obj <;> simp [hobj, hf]
    · rcases hgs e he with h | h <;> simp [h]
  dsimp only [stepTop, redCheckP, redCheckOn]
  simp [hp, hsub, runGoals, hok]


/-! ### Reification -/

/-- `z` is not a variable of the objective, the preserved set or the loaded order of `s`. -/
@[expose] def State.avoidsVar (s : State) (z : ℕ) : Bool :=
  s.obj.all (fun f => !(f.lin.map (·.1)).contains z) && s.pres.all (fun P => !P.contains z) &&
    s.order.all (fun L => !(L.lits.map (·.1)).contains z)

/-- `z` is **fresh** in `s`: it occurs in no constraint of the database or the core set, and
`s.avoidsVar z`. -/
@[expose] def State.fresh (s : State) (z : ℕ) : Bool :=
  (s.db ++ s.core).all (fun e => !e.2.vars.contains z) && s.avoidsVar z

/-- `red z ⇒ C : z ↦ 0`: introduce half of the reification of `C` by `z`. -/
@[expose] def reifyFwd (z : ℕ) (c : PBConstr) : TopStep :=
  .red (impl [(z, true)] c) [(z, .zero)] (some []) none

/-- `red C ⇒ z : z ↦ 1`, with `C ⇒ z` written `¬z ⇒ ¬C`: the other half. -/
@[expose] def reifyBwd (z : ℕ) (c : PBConstr) : TopStep :=
  .red (impl [(z, false)] c.negate) [(z, .one)] (some []) none

/-- **The reification `z ⇔ C`** (§2.2 of the paper): `z ⇒ C`, then `C ⇒ z`. -/
@[expose] def reify (z : ℕ) (c : PBConstr) : List TopStep := [reifyFwd z c, reifyBwd z c]

private theorem avoidsVar_parts {s : State} {z : ℕ} {w : WVal} (h : s.avoidsVar z = true) :
    presFree s.pres [(z, w)] = true ∧ (∀ L, s.order = some L → L.untouched [(z, w)] = true) ∧
      ∀ f, s.obj = some f → (objGoal f [(z, w)]).normalize.degree = 0 := by
  simp only [State.avoidsVar, Bool.and_eq_true] at h
  obtain ⟨⟨ho, hp⟩, hl⟩ := h
  refine ⟨?_, fun L hL => ?_, fun f hf => ?_⟩
  · cases hP : s.pres with
    | none => rfl
    | some P =>
      simp only [hP, Option.all_some, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.contains_iff_mem] at hp
      simp [presFree, hp]
  · simp only [hL, Option.all_some, Bool.not_eq_true'] at hl
    simp only [LoadedOrder.untouched, List.all_eq_true, Option.isNone_iff_eq_none]
    intro l hl'
    have : l.1 ≠ z := fun he => by
      simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hl
      exact hl (he ▸ List.mem_map_of_mem hl')
    simp [find_single, this]
  · simp only [hf, Option.all_some, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem] at ho
    exact objGoal_normalize_degree ho

/-- **`z ⇒ C` is accepted** for a fresh `z` not in `C`: the step adds it at the next number. -/
theorem stepTop_reifyFwd {F : List PBConstr} {obj : Option Objective} {s : State} {z : ℕ}
    {c : PBConstr} (hs : s.fresh z = true) (hc : z ∉ c.vars) :
    stepTop F obj s (reifyFwd z c) =
      some (s.addStrengthened (s.next + 1) (impl [(z, true)] c)) := by
  let _ := hc
  simp only [State.fresh, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hs
  obtain ⟨hdb, hv⟩ := hs
  obtain ⟨hp, hord, hobj⟩ := avoidsVar_parts (w := .zero) hv
  refine stepTop_red_of_covered rfl hp hord (substC_zero_impl_pos z c) hobj fun e he => ?_
  refine Or.inl (touchedTrue_of_not_mem (hdb e ?_))
  split at he <;> simp [he]

/-- **`C ⇒ z` is accepted** once `z ⇒ C` is the only constraint mentioning `z`, for `C` not a
contradiction after normalization. -/
theorem stepTop_reifyBwd {F : List PBConstr} {obj : Option Objective} {s : State} {z : ℕ}
    {c : PBConstr} (hs : s.avoidsVar z = true) (hc : z ∉ c.vars)
    (hnc : ¬ c.normalize.IsContradiction)
    (hdb : ∀ e ∈ s.db ++ s.core, z ∈ e.2.vars → e.2 = (impl [(z, true)] c).normalize) :
    stepTop F obj s (reifyBwd z c) =
      some (s.addStrengthened (s.next + 1) (impl [(z, false)] c.negate)) := by
  obtain ⟨hp, hord, hobj⟩ := avoidsVar_parts (w := .one) hs
  refine stepTop_red_of_covered rfl hp hord (substC_one_impl_neg z c.negate) hobj
    fun e he => ?_
  have he' : e ∈ s.db ++ s.core := by split at he <;> simp [he]
  by_cases hz : z ∈ e.2.vars
  · rw [hdb e he' hz]
    exact Or.inr (weakImplies_reify hc hnc)
  · exact Or.inl (touchedTrue_of_not_mem hz)

/-- **The reification `z ⇔ C` is accepted** for a fresh `z` not in `C`, and `C` not a
contradiction after normalization: `z ⇒ C` takes the next number and `C ⇒ z` the one after. -/
theorem runTop_reify {F : List PBConstr} {obj : Option Objective} {s : State} {z : ℕ}
    {c : PBConstr} (hs : s.fresh z = true) (hc : z ∉ c.vars)
    (hnc : ¬ c.normalize.IsContradiction) :
    runTop F obj s (reify z c) =
      some ((s.addStrengthened (s.next + 1) (impl [(z, true)] c)).addStrengthened (s.next + 3)
        (impl [(z, false)] c.negate)) := by
  simp only [reify, runTop, stepTop_reifyFwd hs hc]
  simp only [State.fresh, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hs
  obtain ⟨hdb, hv⟩ := hs
  rw [stepTop_reifyBwd (s := s.addStrengthened (s.next + 1) (impl [(z, true)] c)) hv hc hnc]
  · rfl
  · intro e he hz
    simp only [State.addStrengthened, List.mem_append, List.mem_cons] at he
    rcases he with (rfl | he) | he
    · rfl
    · exact absurd hz (hdb e (List.mem_append_left _ he))
    · split at he
      · rcases List.mem_cons.1 he with rfl | he
        exacts [rfl, absurd hz (hdb e (List.mem_append_right _ he))]
      · exact absurd hz (hdb e (List.mem_append_right _ he))

/-! ### Wrapping and unwrapping -/

/-- **Resolving a guard**: `pol a b K * +`, the constraint `a` plus `K` times the constraint `b`.
For `a` the implication `r ⇒ C` with reification coefficient `K` and `b` the clause `¬s ∨ r`
(`s ⇒ r`), it derives `s ⇒ C`; for `b` the unit clause `r`, it unwraps `C` (§2.2 of the paper). -/
@[expose] def resolveGuard (a b K : ℕ) : Step := .pol [.id a, .id b, .mul K, .add]

/-- **A guard resolution is accepted** when both constraints exist and `K` is positive: it adds
`c₁ + K c₂`, normalized, at the next number. -/
theorem runStep_resolveGuard {db : List (ℕ × PBConstr)} {n a b K : ℕ} {c₁ c₂ : PBConstr}
    (ha : lookup db a = some c₁) (hb : lookup db b = some c₂) (hK : 0 < K) :
    runStep db n (resolveGuard a b K) = some ((n, c₁.add (c₂.mul K)) :: db, n + 1) := by
  obtain ⟨K, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp [runStep, resolveGuard, polEval, ha, hb]

/-- **Wrapping is exact**: guard resolution of `z ⇒ C`, as `reifyFwd` stores it, against the
clause `s ⇒ z` with `K = deg C` derives a constraint with the linear form of `s ⇒ C`, normalized:
the same implication, up to the order of its terms. -/
theorem runStep_resolveGuard_wrap {db : List (ℕ × PBConstr)} {n a b z : ℕ} {s : Literal ℕ}
    {c : PBConstr} (ha : lookup db a = some (impl [(z, true)] c).normalize)
    (hb : lookup db b = some (Clause.toPB [Std.Sat.Literal.negate s, (z, true)]).normalize)
    (hK : 0 < c.degree) (hz : z ∉ c.vars) (hs : s.1 ∉ c.vars) (hsz : s.1 ≠ z) :
    ∃ d, runStep db n (resolveGuard a b c.degree) = some ((n, d) :: db, n + 1) ∧
      d.toIneq = (impl [s] c).normalize.toIneq ∧ ∀ σ, d.Holds σ ↔ (impl [s] c).Holds σ := by
  refine ⟨_, runStep_resolveGuard ha hb hK, toIneq_resolveGuard_clause hz hs hsz, fun σ => ?_⟩
  rw [← holds_toIneq_iff, toIneq_resolveGuard_clause hz hs hsz, holds_toIneq_iff,
    holds_normalize]

/-- **Unwrapping is exact**: guard resolution of `z ⇒ C` against the unit clause `z` with
`K = deg C` derives a constraint with the linear form of `C`, normalized. -/
theorem runStep_resolveGuard_unwrap {db : List (ℕ × PBConstr)} {n a b z : ℕ} {c : PBConstr}
    (ha : lookup db a = some (impl [(z, true)] c).normalize)
    (hb : lookup db b = some (⟨[(1, (z, true))], 1⟩ : PBConstr).normalize)
    (hK : 0 < c.degree) (hz : z ∉ c.vars) :
    ∃ d, runStep db n (resolveGuard a b c.degree) = some ((n, d) :: db, n + 1) ∧
      d.toIneq = c.normalize.toIneq ∧ ∀ σ, d.Holds σ ↔ c.Holds σ := by
  refine ⟨_, runStep_resolveGuard ha hb hK, toIneq_resolveGuard_unit hz, fun σ => ?_⟩
  rw [← holds_toIneq_iff, toIneq_resolveGuard_unit hz, holds_toIneq_iff, holds_normalize]

end VeriPB

end Cslib.Logic.PL

end
