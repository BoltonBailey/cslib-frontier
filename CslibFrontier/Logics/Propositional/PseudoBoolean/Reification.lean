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

open Std.Internal.Sat (Literal)

namespace PBConstr

/-! ### Implications -/

/-- **The implication `⋀ R ⇒ c`** (§2.1 of the paper): each literal `ℓ` of `R` adds the term
`d ¬ℓ`, for the degree `d` of `c`. A false literal of `R` satisfies it on its own. -/
@[expose] def impl (R : List (Literal ℕ)) (c : PBConstr) : PBConstr :=
  ⟨R.map (fun l => (c.degree, Std.Internal.Sat.Literal.negate l)) ++ c.terms, c.degree⟩

theorem holds_impl (σ : ℕ → Bool) (R : List (Literal ℕ)) (c : PBConstr) :
    (impl R c).Holds σ ↔ ((∀ l ∈ R, Literal.eval σ l = true) → c.Holds σ) := by
  unfold impl Holds
  simp only [lhs_append]
  by_cases h : ∀ l ∈ R, Literal.eval σ l = true
  · have h0 : lhs σ (R.map fun l => (c.degree, Std.Internal.Sat.Literal.negate l)) = 0 :=
      List.sum_eq_zero (List.forall_mem_map.2 <| List.forall_mem_map.2 fun l hl => by
        simp [termVal, h l hl])
    rw [h0, Nat.zero_add]
    exact ⟨fun h' _ => h', (· h)⟩
  · push Not at h
    obtain ⟨l, hl, hf⟩ := h
    have hle : c.degree ≤ lhs σ (R.map fun l => (c.degree, Std.Internal.Sat.Literal.negate l)) := by
      simpa [lhs, termVal, hf] using List.le_sum_of_mem (List.mem_map_of_mem (f := termVal σ)
        (List.mem_map_of_mem (f := fun l => (c.degree, Std.Internal.Sat.Literal.negate l)) hl))
    exact ⟨fun _ h' => absurd (h' l hl) hf, fun _ => le_trans hle (Nat.le_add_right _ _)⟩

/-- `c ⇒ z`, as `¬z ⇒ ¬c`. -/
theorem holds_impl_neg_negate (σ : ℕ → Bool) (z : ℕ) (c : PBConstr) :
    (impl [(z, false)] c.negate).Holds σ ↔ (c.Holds σ → σ z = true) := by
  rw [holds_impl, holds_negate]
  cases h : σ z <;> simp [h]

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

private theorem sing_insertCoeff (v : ℕ) (a : ℤ) (L : List (ℕ × ℤ)) (x : ℕ) :
    sing (insertCoeff v a L) x = (if x = v then a else 0) + sing L x := by
  fun_induction insertCoeff v a L with
  | case1 => simp [sing, Finsupp.single_apply]
  | case2 =>
    simp only [sing, List.map_cons, List.sum_cons, add_apply, Finsupp.single_apply]
    omega
  | case3 _ _ _ _ ih =>
    simp only [sing, List.map_cons, List.sum_cons, add_apply, Finsupp.single_apply, ih]
    omega

private theorem sing_subLinear (L : List (ℕ × ℤ)) :
    ∀ L' : List (ℕ × ℤ), ∀ x, sing (VeriPB.subLinear L L') x = sing L x - sing L' x
  | [], _ => by simp [sing, VeriPB.subLinear]
  | e :: L', x => by
    rw [show VeriPB.subLinear L (e :: L') = insertCoeff e.1 (-e.2) (VeriPB.subLinear L L') from rfl,
      sing_insertCoeff, sing_subLinear L L']
    simp only [sing, List.map_cons, List.sum_cons, add_apply, Finsupp.single_apply]
    omega

private theorem sing_apply_of_not_mem {x : ℕ} {L : List (ℕ × ℤ)} (h : x ∉ keys L) :
    sing L x = 0 := by
  induction L <;> simp_all [sing]

private theorem sing_apply_of_mem {L : List (ℕ × ℤ)} (h : (keys L).Nodup) {e : ℕ × ℤ}
    (he : e ∈ L) : sing L e.1 = e.2 := by
  induction L with
  | nil => cases he
  | cons f L ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 he with rfl | he
    · simp [sing, sing_apply_of_not_mem h.1]
    · simp [sing, show f.1 ≠ e.1 from fun hfe => h.1 (hfe ▸ List.mem_map_of_mem he), ih h.2 he]

/-- **Weak syntactic implication from coefficients**: `D` weakly syntactically implies `C` when
each coefficient of the linear form of `D` is at most that of `C` and the bound of `C` is at most
that of `D`. -/
theorem weakImplies_of_le {D C : PBConstr} (hcf : ∀ v, cf D.terms v ≤ cf C.terms v)
    (hb : (C.degree : ℤ) - negSum C.terms ≤ (D.degree : ℤ) - negSum D.terms) :
    VeriPB.weakImplies D C = true := by
  have hnd := nodup_keys_subLinear (nodup_map_fst_toLinear D.terms) (toLinear C.terms)
  have h0 : VeriPB.posMass (VeriPB.subLinear (toLinear D.terms) (toLinear C.terms)) = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun e he => by
      have hs := sing_apply_of_mem hnd he
      rw [sing_subLinear, sing, sing, ← cf_eq_lin, ← cf_eq_lin] at hs
      have := hcf e.1
      omega)
  simp [VeriPB.weakImplies, h0, hb]

/-- A constraint of degree `0` normalizes to degree `0`. -/
theorem normalize_degree_of_degree_zero (ts : List (ℕ × Literal ℕ)) :
    (⟨ts, 0⟩ : PBConstr).normalize.degree = 0 :=
  normalize_degree_eq_zero fun _ => Nat.zero_le _

theorem not_mem_vars_negate {z : ℕ} {c : PBConstr} (h : z ∉ c.vars) : z ∉ c.negate.vars :=
  fun hm => h <| mem_vars_of_mem_vars_normalize <| by
    simpa [vars, negate, List.map_map, Function.comp_def, termVar,
      Std.Internal.Sat.Literal.negate] using hm

private theorem find_single (z : ℕ) (w : VeriPB.WVal) (v : ℕ) :
    VeriPB.Witness.find [(z, w)] v = if v = z then some w else none := by
  simp only [VeriPB.Witness.find, List.find?_cons, List.find?_nil]
  split_ifs <;> grind

/-- The objective goal of a witness on a variable outside the objective is trivially true. -/
theorem objGoal_normalize_degree {z : ℕ} {w : VeriPB.WVal} {f : VeriPB.Objective}
    (h : z ∉ f.lin.map (·.1)) : (VeriPB.objGoal f [(z, w)]).normalize.degree = 0 :=
  normalize_degree_eq_zero fun σ => (VeriPB.holds_objGoal σ f [(z, w)]).2 <| le_of_eq <| by
    simp only [VeriPB.Objective.eval]
    congr 1
    exact linVal_congr fun e he => by
      simp [VeriPB.Witness.apply, find_single,
        show e.1 ≠ z from fun h' => h (h' ▸ List.mem_map_of_mem he)]

/-- Substituting the falsifying value of the guard literal makes `l ⇒ c` trivially true. -/
private theorem substC_impl_cancel (z : ℕ) (b : Bool) (c : PBConstr) :
    (VeriPB.Witness.substC [(z, if b then .zero else .one)] (impl [(z, b)] c)).normalize.degree =
      0 :=
  normalize_degree_eq_zero fun σ => (VeriPB.Witness.holds_substC ..).2 <|
    (holds_impl ..).2 fun h => by
      have := h (z, b) List.mem_cons_self
      cases b <;> simp [VeriPB.Witness.apply, find_single] at this

theorem touchedTrue_of_not_mem {z : ℕ} {w : VeriPB.WVal} {c : PBConstr} (h : z ∉ c.vars) :
    VeriPB.Witness.touchedTrue [(z, w)] c = true := by
  simp only [VeriPB.Witness.touchedTrue, List.all_eq_true]
  exact fun t ht => by
    simp [find_single, show termVar t ≠ z from fun he => h (he ▸ List.mem_map_of_mem ht)]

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
  refine Finset.disjoint_right.2 fun x hx => ?_
  simp [Finset.mem_singleton.1 (Finsupp.support_single_subset hx), h]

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
  rw [← cf_normalize ⟨ts, 0⟩, nP_cf_of_nodup (nodup_termVar_normalize ⟨ts, 0⟩), normalize,
    negSum_fromLinear]

private theorem nP_cf_le_negSum (ts : List (ℕ × Literal ℕ)) : nP (cf ts) ≤ negSum ts := by
  have h1 := bound_toIneq_le_normalize ⟨ts, 0⟩
  rw [toIneq_eq, toIneq_eq, normalize_degree_of_degree_zero,
    ← nP_cf_of_nodup (nodup_termVar_normalize ⟨ts, 0⟩), cf_normalize] at h1
  lia

private theorem bnd_normalize (c : PBConstr) :
    bnd c.normalize = max (bnd c) (-(nP (cf c.terms) : ℤ)) := by
  rw [bnd, normalize, negSum_fromLinear]
  simp only [bnd, fromLinear, negMass_toLinear_eq]
  omega

private theorem bnd_negate {c : PBConstr} (hnc : ¬ c.normalize.IsContradiction) :
    bnd c.negate = 1 - bnd c.normalize := by
  have := negSum_add_negSum_negate c.normalize.terms
  simp only [bnd, negate, IsContradiction] at hnc ⊢
  omega

private theorem bnd_le_nP_neg {c : PBConstr} (hnc : ¬ c.normalize.IsContradiction) :
    bnd c.normalize ≤ nP (-cf c.terms) := by
  have hnd : (c.negate.terms.map termVar).Nodup := by
    rw [negate, List.map_map,
      show (termVar ∘ fun t => (t.1, Std.Internal.Sat.Literal.negate t.2)) = termVar from
        funext fun ⟨_, _, _⟩ => rfl]
    exact nodup_termVar_normalize c
  have h1 := nP_cf_of_nodup hnd
  have h2 := negSum_add_negSum_negate c.normalize.terms
  simp only [bnd, negate, cf_map_negate, cf_normalize, IsContradiction] at h1 h2 hnc ⊢
  omega

private theorem bnd_add (c d : PBConstr) :
    bnd (c.add d) = max (bnd c + bnd d) (-(nP (cf c.terms + cf d.terms) : ℤ)) := by
  rw [add, bnd_normalize, cf_append]
  simp only [bnd, negSum_append]
  lia

private theorem cf_mul' (k : ℕ) (c : PBConstr) : cf (c.mul k).terms = (k : ℤ) • cf c.terms := by
  rw [mul, cf_normalize, cf_map_mul]

private theorem bnd_mul (k : ℕ) (c : PBConstr) :
    bnd (c.mul k) = max (k * bnd c) (-(nP ((k : ℤ) • cf c.terms) : ℤ)) := by
  rw [mul, bnd_normalize, cf_map_mul]
  simp only [bnd, negSum_map_mul, Nat.cast_mul, mul_sub]

private theorem cf_impl_single (l : Literal ℕ) (c : PBConstr) :
    cf (impl [l] c).terms =
      cf c.terms + Finsupp.single l.1 (if l.2 then -(c.degree : ℤ) else c.degree) := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [impl, termCoeff, Std.Internal.Sat.Literal.negate, add_comm]

private theorem bnd_impl_single (l : Literal ℕ) (c : PBConstr) :
    bnd (impl [l] c) = bnd c - (if l.2 then (c.degree : ℤ) else 0) := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [bnd, impl, Std.Internal.Sat.Literal.negate]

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
        Bool.false_eq_true, cf_cons, add_apply, Finsupp.single_eq_same, ih₂, termCoeff,
        Finsupp.single_add]
      exact ⟨by omega, trivial⟩
    · simp [ht, Ne.symm ht, ih₁, ih₂]

/-- `z ↦ 1` on a constraint whose terms on `z` are negative drops those terms. -/
private theorem substC_one {z : ℕ} {c : PBConstr}
    (h : ∀ t ∈ c.terms, termVar t = z → termPos t = false) :
    VeriPB.Witness.substC [(z, .one)] c = ⟨c.terms.filter (termVar · != z), c.degree⟩ := by
  obtain ⟨ts, d⟩ := c
  suffices ts.flatMap (fun t => (VeriPB.Witness.substTerm [(z, .one)] t).1) =
      ts.filter (termVar · != z) ∧
      (ts.map fun t => (VeriPB.Witness.substTerm [(z, .one)] t).2).sum = 0 by
    simp [VeriPB.Witness.substC, this.1, this.2]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.filter_cons, ih₁, ih₂]
    by_cases ht : termVar t = z
    · simp [VeriPB.Witness.substTerm, find_single, ht, h t List.mem_cons_self ht]
    · simp [VeriPB.Witness.substTerm, find_single, ht]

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
  have hQcf : cf Q.terms = -γ := by simp only [Q, negate, cf_map_negate, cf_normalize, γ]
  have hMcf : cf Y.negate.terms = γ - Finsupp.single z (Q.degree : ℤ) := by
    simp only [negate, cf_map_negate, cf_normalize, Y, cf_impl_single, hQcf, Bool.false_eq_true,
      ↓reduceIte, neg_add, neg_neg, sub_eq_add_neg]
  have hYnc : ¬ Y.normalize.IsContradiction := fun hc =>
    hc.not_holds (fun _ => true) ((holds_normalize ..).2 <| (holds_impl ..).2 (by simp))
  have hMbnd : bnd Y.negate = bnd c.normalize := by
    have := bnd_le_nP_neg hnc
    simp only [bnd_negate hYnc, bnd_normalize Y, bnd_impl_single, nP_impl_single (l := (z, false))
      (c := Q) (not_mem_vars_negate hz), bnd_negate hnc, Y, Q, hQcf, γ, Bool.false_eq_true,
      ↓reduceIte, sub_zero, add_zero]
    omega
  have hXcf : cf X.terms = γ + Finsupp.single z (-(c.degree : ℤ)) := by
    simpa [X] using cf_impl_single (z, true) c
  have hneg : ∀ t ∈ X.normalize.terms, termVar t = z → termPos t = false := fun t ht htz => by
    have := pos_of_mem_normalize ht
    have := cf_apply_of_nodup (nodup_termVar_normalize X) ht
    simp only [cf_normalize, hXcf, htz, add_apply, Finsupp.single_eq_same, hγz, zero_add,
      termCoeff] at this
    cases hp : termPos t <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at this ⊢
    omega
  obtain ⟨hzs, hzc⟩ := zpart X.normalize.terms hneg
  have hfc := cf_filter_add (fun t => termVar t != z) X.normalize.terms
  have hfs := negSum_filter_add (fun t => termVar t != z) X.normalize.terms
  rw [VeriPB.filter_not_bne] at hfc hfs
  rw [cf_normalize, hXcf] at hzc hfc hzs
  simp only [add_apply, Finsupp.single_eq_same, hγz, zero_add] at hzc hzs
  rw [substC_one hneg]
  have hGcf : cf (X.normalize.terms.filter (termVar · != z)) = γ := add_right_cancel (hzc ▸ hfc)
  refine weakImplies_of_le (fun v => ?_) ?_
  · rw [hMcf, hGcf, sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  · change bnd _ ≤ bnd Y.negate
    have h1 := bnd_normalize X
    have h4 := bnd_normalize c
    simp only [bnd_impl_single, nP_impl_single (l := (z, true)) hz, X, ↓reduceIte] at h1
    simp only [bnd, X] at hfs hzs h1 h4 hMbnd ⊢
    omega

/-- The linear form of the normal form of `C`, from its coefficients and the bound `β`. -/
private theorem toIneq_eq' (c : PBConstr) : c.toIneq = ⟨cf c.terms, bnd c⟩ := toIneq_eq c

private theorem nP_pair {u v : ℕ} (huv : u ≠ v) (a b : ℤ) :
    nP (Finsupp.single u a + Finsupp.single v b) = (-a).toNat + (-b).toNat := by
  rw [nP_add_single _ (by simp [huv]), nP, Finsupp.sum_single_index (by simp)]

/-- The clause `l ∨ z` of two literals on distinct variables. -/
private theorem toPB_pair {l : Literal ℕ} {z : ℕ} (h : l.1 ≠ z) :
    Clause.toPB [l, (z, true)] = ⟨[(1, l), (1, (z, true))], 1⟩ := by
  have : l ≠ (z, true) := fun he => h (congrArg Prod.fst he)
  rw [Clause.toPB, List.dedup_eq_self.2 (by simp [this])]
  rfl

/-- The common computation of guard resolution: `z ⇒ C` plus `deg C` times a constraint `d` of
coefficients `z + a u`, for `a ∈ {-1, 0, 1}`, a variable `u` outside `C` and other than `z`, and
bound `1 - max(0, -a)`. -/
private theorem toIneq_add_mul_of {z u : ℕ} {a : ℤ} {c d : PBConstr} (hz : z ∉ c.vars)
    (hu : u ∉ c.vars) (huz : u ≠ z) (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hδ : cf d.terms = Finsupp.single z 1 + Finsupp.single u a) (hdb : bnd d = 1 - (-a).toNat) :
    ((impl [(z, true)] c).normalize.add (d.normalize.mul c.degree)).toIneq =
      ⟨cf c.terms + Finsupp.single u (c.degree * a),
        max (bnd c) (-(nP (cf c.terms) : ℤ)) - c.degree * (-a).toNat⟩ := by
  have hsum : cf (impl [(z, true)] c).terms + (c.degree : ℤ) • cf d.terms =
      cf c.terms + Finsupp.single u (c.degree * a) := by
    rw [cf_impl_single, hδ, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp only [↓reduceIte, smul_eq_mul, mul_one, Finsupp.single_neg, ← add_assoc,
      add_assoc (cf c.terms), neg_add_cancel, add_zero]
  have hmn : nP ((c.degree : ℤ) • cf d.terms) = (-(c.degree * a)).toNat := by
    rw [hδ, smul_add, Finsupp.smul_single, Finsupp.smul_single, nP_pair (Ne.symm huz)]
    simp only [smul_eq_mul, mul_one]
    omega
  have hnc := nP_cf_le_negSum c.terms
  rw [toIneq_eq']
  congr 1
  · rw [add, cf_normalize, cf_append, cf_mul', cf_normalize, cf_normalize, hsum]
  · simp only [bnd_add, cf_normalize, cf_mul', hsum, nP_add_single _ (cf_apply_of_notMem hu),
      bnd_mul, bnd_normalize, bnd_impl_single, nP_impl_single (l := (z, true)) hz, hdb,
      show nP (cf d.terms) = (-a).toNat by simp [hδ, nP_pair (Ne.symm huz)], hmn, ↓reduceIte]
    simp only [bnd] at hnc ⊢
    rcases ha with rfl | rfl | rfl <;> simp <;> omega

/-- **Wrapping by guard resolution, exactly**: `z ⇒ C` plus `deg C` times the clause `¬s ∨ z`
(that is, `s ⇒ z`), both normalized, has the linear form of `s ⇒ C`, normalized, so it is that
implication up to the order of its terms. Here `z` and the variable of `s` are distinct and not in
`C`. -/
theorem toIneq_resolveGuard_clause {z : ℕ} {s : Literal ℕ} {c : PBConstr} (hz : z ∉ c.vars)
    (hs : s.1 ∉ c.vars) (hsz : s.1 ≠ z) :
    ((impl [(z, true)] c).normalize.add
        ((Clause.toPB [Std.Internal.Sat.Literal.negate s, (z, true)]).normalize.mul
          c.degree)).toIneq =
      (impl [s] c).normalize.toIneq := by
  obtain ⟨v, b⟩ := s
  rw [toPB_pair (show (Std.Internal.Sat.Literal.negate (v, b)).1 ≠ z from hsz),
    toIneq_add_mul_of (u := v) (a := if b then -1 else 1) hz hs hsz
      (by cases b <;> simp)
      (by cases b <;> simp [termCoeff, termVar, termPos, Std.Internal.Sat.Literal.negate, add_comm])
      (by cases b <;> simp [bnd, negSum, termPos, Std.Internal.Sat.Literal.negate]),
    toIneq_eq' (impl [(v, b)] c).normalize, cf_normalize, cf_impl_single, bnd_normalize,
    bnd_impl_single, nP_impl_single hs]
  have := nP_cf_le_negSum c.terms
  cases b
  · simp
  · simp only [↓reduceIte, mul_neg, mul_one, neg_neg, Int.toNat_one, Nat.cast_one, bnd]
    congr 1
    omega

/-- **Unwrapping by guard resolution, exactly**: `z ⇒ C` plus `deg C` times the unit clause `z`,
both normalized, has the linear form of `C`, normalized, for `z` not in `C`. -/
theorem toIneq_resolveGuard_unit {z : ℕ} {c : PBConstr} (hz : z ∉ c.vars) :
    ((impl [(z, true)] c).normalize.add
        ((⟨[(1, (z, true))], 1⟩ : PBConstr).normalize.mul c.degree)).toIneq =
      c.normalize.toIneq := by
  obtain ⟨u, hu, huz⟩ : ∃ u, u ∉ c.vars ∧ u ≠ z :=
    ⟨(z :: c.vars).sum + 1,
      fun h => Nat.not_succ_le_self _ (List.le_sum_of_mem (.tail _ h)),
      Nat.ne_of_gt (Nat.lt_succ_of_le
        (List.le_sum_of_mem (List.mem_cons_self (a := z) (l := c.vars))))⟩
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
    simp only [redOk, visible, goalCovered, objuCovered, substCovered, List.filter_nil,
      List.map_nil, Bool.false_or, Bool.and_eq_true, List.all_eq_true, h1, beq_self_eq_true,
      Bool.true_or, and_true]
    refine ⟨⟨by cases ho : s.order <;> simp [hord, ho], by cases ho : s.order <;> simp [hord, ho]⟩,
      by cases hf : s.obj <;> simp [hobj, hf],
      fun e he => by rcases hgs e he with h | h <;> simp [h]⟩
  simp [stepTop, redCheckP, redCheckOn, hp, hsub, runGoals, hok]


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
  simp only [State.avoidsVar, Bool.and_eq_true, Option.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at h
  refine ⟨?_, fun L hL => ?_, fun f hf => objGoal_normalize_degree (h.1.1 f hf)⟩
  · cases hP : s.pres <;> simp [presFree, h.1.2, hP]
  · simp only [LoadedOrder.untouched, List.all_eq_true, Option.isNone_iff_eq_none]
    exact fun l hl => by
      simp [find_single, show l.1 ≠ z from fun he => h.2 L hL (he ▸ List.mem_map_of_mem hl)]

/-- **`z ⇒ C` is accepted** for a fresh `z`: the step adds it at the next number. -/
theorem stepTop_reifyFwd {F : List PBConstr} {obj : Option Objective} {s : State} {z : ℕ}
    {c : PBConstr} (hs : s.fresh z = true) :
    stepTop F obj s (reifyFwd z c) =
      some (s.addStrengthened (s.next + 1) (impl [(z, true)] c)) := by
  simp only [State.fresh, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hs
  obtain ⟨hp, hord, hobj⟩ := avoidsVar_parts (w := .zero) hs.2
  refine stepTop_red_of_covered rfl hp hord (substC_impl_cancel z true c) hobj fun e he =>
    Or.inl (touchedTrue_of_not_mem (hs.1 e (by split at he <;> simp [he])))

/-- **`C ⇒ z` is accepted** once `z ⇒ C` is the only constraint mentioning `z`, for `C` not a
contradiction after normalization. -/
theorem stepTop_reifyBwd {F : List PBConstr} {obj : Option Objective} {s : State} {z : ℕ}
    {c : PBConstr} (hs : s.avoidsVar z = true) (hc : z ∉ c.vars)
    (hnc : ¬ c.normalize.IsContradiction)
    (hdb : ∀ e ∈ s.db ++ s.core, z ∈ e.2.vars → e.2 = (impl [(z, true)] c).normalize) :
    stepTop F obj s (reifyBwd z c) =
      some (s.addStrengthened (s.next + 1) (impl [(z, false)] c.negate)) := by
  obtain ⟨hp, hord, hobj⟩ := avoidsVar_parts (w := .one) hs
  refine stepTop_red_of_covered rfl hp hord (substC_impl_cancel z false c.negate) hobj
    fun e he => ?_
  by_cases hz : z ∈ e.2.vars
  · exact Or.inr (hdb e (by split at he <;> simp [he]) hz ▸ weakImplies_reify hc hnc)
  · exact Or.inl (touchedTrue_of_not_mem hz)

/-- **The reification `z ⇔ C` is accepted** for a fresh `z` not in `C`, and `C` not a
contradiction after normalization: `z ⇒ C` takes the next number and `C ⇒ z` the one after. -/
theorem runTop_reify {F : List PBConstr} {obj : Option Objective} {s : State} {z : ℕ}
    {c : PBConstr} (hs : s.fresh z = true) (hc : z ∉ c.vars)
    (hnc : ¬ c.normalize.IsContradiction) :
    runTop F obj s (reify z c) =
      some ((s.addStrengthened (s.next + 1) (impl [(z, true)] c)).addStrengthened (s.next + 3)
        (impl [(z, false)] c.negate)) := by
  simp only [reify, runTop, stepTop_reifyFwd hs]
  simp only [State.fresh, Bool.and_eq_true, List.all_eq_true, List.mem_append, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hs
  rw [stepTop_reifyBwd (s := s.addStrengthened (s.next + 1) (impl [(z, true)] c)) hs.2 hc hnc]
  · rfl
  · intro e he hz
    simp only [State.addStrengthened, List.mem_append, List.mem_cons] at he
    split at he <;> grind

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
    (hb : lookup db b = some (Clause.toPB [Std.Internal.Sat.Literal.negate s, (z, true)]).normalize)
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
