/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Foundations.Data.BitString.Flip
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
import CslibFrontier.Foundations.Data.BitString.Agree
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.GroupTheory.Perm.Last
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The satisfiability coding lemma

The coding lemma of Paturi, Pudlák and Zane [PaturiPudlakZane1999], with exact sums over all
orders of the variables in place of probabilities. Fix a formula `φ` in conjunctive normal form
over `N` variables and an order `σ` of the variables. A variable `v` is *forced* on a solution `x`
(`CNF.forced`) when some clause contains the literal of `v` true under `x` and all its other
literals are on earlier variables and false under `x`. The words agreeing with a solution `x`
off its forced variables are disjoint for distinct solutions: at the first variable where two
solutions differ, a clause forcing it in one of them is false under the other
(`CNF.disjoint_agreeOffForced`). Hence `∑ₓ 2 ^ |forced σ x| ≤ 2 ^ N` for every order
(`CNF.sum_two_pow_card_forced_le`), and by the inequality of arithmetic and geometric means the
same holds with the average number of forced variables over all orders in the exponent
(`CNF.sum_two_rpow_average_card_forced_le`).

If every clause has at most `k` literals and `x` is isolated in direction `i` (flipping bit `i`
of `x` gives no solution), some clause is *critical* for `i` (`CNF.exists_critical`), and `i` is
forced whenever it comes last among the variables of that clause, for at least a `1 / k` fraction
of the orders (`CNF.factorial_le_mul_card_filter_mem_forced`, from
`Cslib.ForMathlib.Equiv.Perm.card_mul_card_filter_forall_le_eq_factorial`). Hence
`∑ₓ 2 ^ (ι(x) / k) ≤ 2 ^ N`, where `ι(x)` is the number of directions in which `x` is isolated
(`CNF.sum_two_rpow_card_isolated_div_le`), and a `k`-CNF has at most `2 ^ ((1 - 1 / k) N)`
solutions isolated in every direction (`CNF.card_isolatedInputs_mul_two_rpow_le`).

## Main definitions

* `Cslib.Logic.PL.CNF.Forces`, `Cslib.Logic.PL.CNF.forced`,
  `Cslib.Logic.PL.CNF.agreeOffForced`: forcing of a variable by a clause under an order of the
  variables, the variables forced on a solution, and the assignments agreeing off the forced
  variables.
* `Cslib.Logic.PL.CNF.Critical`, `Cslib.Logic.PL.CNF.critWidth`: critical clauses for a direction
  at an assignment, and the minimum width of a critical clause.

## Main results

* `Cslib.Logic.PL.CNF.sum_two_pow_card_forced_le`: the coding bound for one order.
* `Cslib.Logic.PL.CNF.sum_two_rpow_average_card_forced_le`: the coding lemma.
* `Cslib.Logic.PL.CNF.sum_two_rpow_sum_inv_critWidth_le`: the weighted coding lemma.
* `Cslib.Logic.PL.CNF.sum_two_rpow_card_isolated_div_le`: the coding lemma for `k`-CNFs.
* `Cslib.Logic.PL.CNF.card_isolatedInputs_mul_two_rpow_le`: few isolated solutions.

## References

* [R. Paturi, P. Pudlák, F. Zane, *Satisfiability coding lemma*][PaturiPudlakZane1999]
-/

@[expose] public section

namespace Cslib.Logic.PL

open Finset
open Cslib.ForMathlib.Equiv.Perm (card_mul_card_filter_forall_le_eq_factorial)

variable {N : ℕ}

namespace CNF

/-- The clause `c` forces `v` on `x` for the order `σ`: it contains the literal of `v` true under
`x`, and all its other literals are on variables before `v` (in the order `σ`) and false under
`x`. This is the deletion rule of Paturi, Pudlák and Zane: such a clause is critical for `v` at `x`
and `v` comes last among its variables, so the decoder meets it as a unit clause on `v`. A clause
also containing the literal of `v` false under `x` forces nothing, as the decoder would not see a
unit clause there; the definition rules it out, since that literal would need `σ v < σ v`. -/
def Forces (σ : Equiv.Perm (Fin N)) (x : BitString N) (c : Clause (Fin N)) (v : Fin N) : Prop :=
  (v, x v) ∈ c ∧ ∀ l ∈ c, l ≠ (v, x v) → σ l.1 < σ v ∧ x l.1 ≠ l.2

/-- Whether a clause forces a variable on an assignment for a given order is decidable. -/
instance (σ : Equiv.Perm (Fin N)) (x : BitString N) (c : Clause (Fin N)) (v : Fin N) :
    Decidable (Forces σ x c v) :=
  inferInstanceAs (Decidable (_ ∧ ∀ l ∈ c, _))

/-- The variables forced on `x` for the order `σ`: those forced by some clause. -/
def forced (φ : CNF (Fin N)) (σ : Equiv.Perm (Fin N)) (x : BitString N) : Finset (Fin N) :=
  univ.filter fun v => ∃ c ∈ φ, Forces σ x c v

variable {φ : CNF (Fin N)} {σ : Equiv.Perm (Fin N)}

/-- A variable `v` belongs to `φ.forced σ x` if and only if some clause of `φ` forces `v` on `x`
for `σ`. -/
@[simp] theorem mem_forced {φ : CNF (Fin N)} {σ : Equiv.Perm (Fin N)} {x : BitString N}
    {v : Fin N} : v ∈ φ.forced σ x ↔ ∃ c ∈ φ, Forces σ x c v := by
  simp [forced]

/-- The words agreeing with `x` outside the variables forced on `x`. -/
def agreeOffForced (φ : CNF (Fin N)) (σ : Equiv.Perm (Fin N)) (x : BitString N) :
    Finset (BitString N) :=
  univ.filter fun y => ∀ v ∉ φ.forced σ x, y v = x v

/-- **The words agreeing with distinct solutions off their forced variables are disjoint**: at the
first variable, in the order `σ`, where two solutions differ, one of them is forced, and the clause
forcing it is false under the other solution. -/
theorem disjoint_agreeOffForced {x x' : BitString N} (hx : φ.eval x = true) (hx' : φ.eval x' = true)
    (hne : x ≠ x') : Disjoint (φ.agreeOffForced σ x) (φ.agreeOffForced σ x') := by
  refine disjoint_left.2 fun y hy hy' => ?_
  have : Nonempty {v // x v ≠ x' v} := nonempty_subtype.2 (Function.ne_iff.1 hne)
  obtain ⟨⟨v, hxv⟩, hmin⟩ := Finite.exists_min (fun v : {v // x v ≠ x' v} => σ v)
  have hagree (u) (hu : σ u < σ v) : x u = x' u := by_contra fun h => hu.not_ge (hmin ⟨u, h⟩)
  have key {a b : BitString N} (hb : φ.eval b = true) (hab : a v ≠ b v)
      (hagr : ∀ u, σ u < σ v → a u = b u) (hf : v ∈ φ.forced σ a) : False := by
    obtain ⟨c, hc, _, hrest⟩ := mem_forced.1 hf
    obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff b c).1 ((CNF.eval_eq_true_iff b φ).1 hb c hc)
    grind
  exact if hfx : v ∈ φ.forced σ x then key hx' hxv hagree hfx
    else if hfx' : v ∈ φ.forced σ x' then key hx hxv.symm (fun u hu => (hagree u hu).symm) hfx'
    else hxv (((mem_filter.1 hy).2 v hfx).symm.trans ((mem_filter.1 hy').2 v hfx'))

/-- **The coding bound for one order**: the solutions `x` of `φ` satisfy
`∑ₓ 2 ^ |forced σ x| ≤ 2 ^ N`. -/
theorem sum_two_pow_card_forced_le (φ : CNF (Fin N)) (σ : Equiv.Perm (Fin N)) :
    ∑ x ∈ univ.filter fun x : BitString N => φ.eval x = true, 2 ^ (φ.forced σ x).card ≤ 2 ^ N := by
  simpa [-mem_forced, agreeOffForced, BitString.card_filter_forall_notMem_eq, card_biUnion
    fun _ hx _ hx' h => disjoint_agreeOffForced (mem_filter.1 hx).2 (mem_filter.1 hx').2 h] using
    card_le_univ (({x | φ.eval x = true} : Finset (BitString N)).biUnion (φ.agreeOffForced σ))

/-! ### Isolated directions are forced often -/

/-- The clause `c` is *critical* for the direction `i` at `x`: it contains the literal of `i` true
under `x`, and all its other literals are on other variables and false under `x`. Flipping bit `i`
of `x` falsifies a critical clause. -/
def Critical (x : BitString N) (c : Clause (Fin N)) (i : Fin N) : Prop :=
  (i, x i) ∈ c ∧ ∀ l ∈ c, l ≠ (i, x i) → l.1 ≠ i ∧ x l.1 ≠ l.2

/-- Whether a clause is critical for a direction at an assignment is decidable. -/
instance (x : BitString N) (c : Clause (Fin N)) (i : Fin N) : Decidable (Critical x c i) :=
  inferInstanceAs (Decidable (_ ∧ ∀ l ∈ c, _))

/-- A direction `i` in which a solution `x` is isolated has a critical clause. -/
theorem exists_critical {x : BitString N} {i : Fin N} (hx : φ.eval x = true)
    (hi : φ.eval (Function.update x i (!x i)) = false) : ∃ c ∈ φ, Critical x c i := by
  obtain ⟨c, hc, hfalse⟩ : ∃ c ∈ φ, ∀ u, (u, Function.update x i (!x i) u) ∉ c := by
    simpa [CNF.eval, ← Bool.not_eq_true, Clause.eval_eq_true_iff] using hi
  obtain ⟨⟨u, e⟩, hl, hle⟩ := (Clause.eval_eq_true_iff x c).1 ((CNF.eval_eq_true_iff x φ).1 hx c hc)
  obtain rfl : u = i := by_contra fun h => hfalse u (by simpa [h, hle] using hl)
  refine ⟨c, hc, hle ▸ hl, fun ⟨v, b⟩ hl' hne => ?_⟩
  have := hfalse v
  cases b <;> cases h : x v <;> grind [Function.update_apply]

/-- Criticality depends only on the literals of the clause. -/
theorem critical_congr {x : BitString N} {i : Fin N} {c c' : Clause (Fin N)}
    (h : ∀ l, l ∈ c ↔ l ∈ c') : Critical x c i ↔ Critical x c' i := by
  simp only [Critical, h]

/-- **A clause is critical at few inputs**: for each direction, a clause with `v` variables is
critical at at most `2 ^ (N - v)` inputs, since they all agree on its variables. -/
private theorem card_filter_critical_le (c : Clause (Fin N)) (i : Fin N) :
    #{x : BitString N | Critical x c i} ≤ 2 ^ (N - (c.map Prod.fst).toFinset.card) := by
  refine (BitString.card_le_of_forall_agree fun x hx x₀ hx₀ u hu => ?_).trans_eq
    (by rw [Fintype.card_fin])
  obtain ⟨⟨v, b⟩, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hu)
  cases h : x v <;> cases h₀ : x₀ v <;> cases b <;> grind [Critical]

/-- A clause with `v` variables is critical for at most `v 2 ^ (N - v)` pairs of an input and a
direction. -/
theorem card_filter_critical_prod_le (c : Clause (Fin N)) :
    #{p : BitString N × Fin N | Critical p.1 c p.2} ≤
      (c.map Prod.fst).toFinset.card * 2 ^ (N - (c.map Prod.fst).toFinset.card) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := (c.map Prod.fst).toFinset) fun p hp =>
    List.mem_toFinset.2 (List.mem_map.2 ⟨_, (mem_filter.1 hp).2.1, rfl⟩)]
  refine (sum_le_sum fun i _ => (card_le_card_of_injOn Prod.fst (fun p hp => by grind)
    fun p hp q hq h => by grind [Prod.ext_iff]).trans (card_filter_critical_le c i)).trans_eq
    (by rw [sum_const, smul_eq_mul])

/-- **Critical clauses force often.** A direction `i` with a critical clause `c` at `x` is forced
whenever it comes last among the variables of `c`, so for at least a `1 / v` fraction of the
orders, where `v` is the number of variables of `c`. -/
private theorem factorial_le_card_mul_card_filter_mem_forced {x : BitString N} {i : Fin N}
    {c : Clause (Fin N)} (hc : c ∈ φ) (hcrit : Critical x c i) :
    N.factorial ≤ (c.map Prod.fst).toFinset.card *
      (univ.filter fun σ : Equiv.Perm (Fin N) => i ∈ φ.forced σ x).card := by
  refine (Fintype.card_fin N ▸ card_mul_card_filter_forall_le_eq_factorial
    (S := (c.map Prod.fst).toFinset)
    (List.mem_toFinset.2 (List.mem_map.2 ⟨_, hcrit.1, rfl⟩))).ge.trans
    (Nat.mul_le_mul_left _ (card_le_card fun σ hσ => ?_))
  simp only [mem_filter, mem_univ, true_and, mem_forced] at hσ ⊢
  exact ⟨c, hc, hcrit.1, fun l hl hne =>
    ⟨lt_of_le_of_ne (hσ l.1 (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)))
      fun h => (hcrit.2 l hl hne).1 (σ.injective h), (hcrit.2 l hl hne).2⟩⟩

/-- **Isolated directions are forced often.** If every clause of `φ` has at most `k` literals,
every direction `i` in which a solution `x` is isolated is forced for at least a `1 / k` fraction
of the orders. -/
theorem factorial_le_mul_card_filter_mem_forced {k : ℕ} (hk : ∀ c ∈ φ, c.length ≤ k)
    {x : BitString N} {i : Fin N} (hx : φ.eval x = true)
    (hi : φ.eval (Function.update x i (!x i)) = false) :
    N.factorial ≤ k * (univ.filter fun σ : Equiv.Perm (Fin N) => i ∈ φ.forced σ x).card := by
  obtain ⟨c, hc, hcrit⟩ := exists_critical hx hi
  exact (factorial_le_card_mul_card_filter_mem_forced hc hcrit).trans
    (Nat.mul_le_mul_right _
      ((List.toFinset_card_le _).trans ((List.length_map _).trans_le (hk c hc))))

/-- Summed over the variables, the orders forcing each count the forced variables of every
order. -/
private theorem sum_card_filter_mem_forced (x : BitString N) :
    ∑ i, (univ.filter fun σ : Equiv.Perm (Fin N) => i ∈ φ.forced σ x).card =
      ∑ σ : Equiv.Perm (Fin N), (φ.forced σ x).card := by
  simpa only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, univ_inter] using
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := univ) (t := univ) (fun i (σ : Equiv.Perm (Fin N)) => i ∈ φ.forced σ x)

/-! ### Averaging over the orders -/

private theorem card_mul_two_rpow_le_sum {s t : Finset (BitString N)} {f : BitString N → ℝ} {μ : ℝ}
    (hst : s ⊆ t) (hμ : ∀ x ∈ s, μ ≤ f x) : (#s : ℝ) * 2 ^ μ ≤ ∑ x ∈ t, (2 : ℝ) ^ f x := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun x hx => Real.rpow_le_rpow_of_exponent_le (by norm_num) (hμ x hx)).trans
    (sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => by positivity)

/-- **The coding lemma** [Paturi, Pudlák and Zane, Lemma 1 and Fact 3][PaturiPudlakZane1999]: with
`E(x)` the average, over all `N!` orders, of the number of variables forced on a solution `x`, the
solutions satisfy `∑ₓ 2 ^ E(x) ≤ 2 ^ N`. -/
theorem sum_two_rpow_average_card_forced_le (φ : CNF (Fin N)) :
    ∑ x ∈ univ.filter fun x : BitString N => φ.eval x = true,
        (2 : ℝ) ^ ((∑ σ : Equiv.Perm (Fin N), ((φ.forced σ x).card : ℝ)) / N.factorial) ≤
      2 ^ N := by
  have hP : ∑ _σ : Equiv.Perm (Fin N), (1 / N.factorial : ℝ) = 1 := by
    simp [Fintype.card_perm, mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).2 N.factorial_ne_zero)]
  refine (sum_le_sum fun x _ => Eq.trans_le ?_ (Real.geom_mean_le_arith_mean_weighted univ
    (fun _ => (1 / N.factorial : ℝ)) (fun σ => (2 : ℝ) ^ (φ.forced σ x).card)
    (fun _ _ => by positivity) hP (fun _ _ => by positivity))).trans ?_
  · rw [div_eq_mul_one_div, sum_mul, Real.rpow_sum_of_pos two_pos]
    exact prod_congr rfl fun σ _ => by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  · rw [sum_comm]
    refine (sum_le_sum fun σ _ => ?_).trans_eq (by rw [← sum_mul, hP, one_mul])
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (mod_cast sum_two_pow_card_forced_le φ σ) (by positivity)

/-- **The coding lemma for formulas of width `k`**
[Paturi, Pudlák and Zane, Lemma 2][PaturiPudlakZane1999]: if every clause has at most `k ≥ 1`
literals, the solutions `x` satisfy `∑ₓ 2 ^ (ι(x) / k) ≤ 2 ^ N`, where `ι(x)` is the number of
directions in which `x` is isolated. -/
theorem sum_two_rpow_card_isolated_div_le {k : ℕ} (hk1 : 1 ≤ k) (hk : ∀ c ∈ φ, c.length ≤ k) :
    ∑ x ∈ univ.filter fun x : BitString N => φ.eval x = true,
        (2 : ℝ) ^ (((univ.filter fun i => φ.eval (Function.update x i (!x i)) = false).card : ℝ) /
          k) ≤ 2 ^ N := by
  refine le_trans (sum_le_sum fun x hx => Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (sum_two_rpow_average_card_forced_le φ)
  rw [div_le_div_iff₀ (mod_cast hk1) (mod_cast N.factorial_pos), mul_comm _ (k : ℝ)]
  norm_cast
  rw [← smul_eq_mul, ← sum_const, ← sum_card_filter_mem_forced, mul_sum]
  exact (sum_le_sum fun i hi => factorial_le_mul_card_filter_mem_forced hk (mem_filter.1 hx).2
    (mem_filter.1 hi).2).trans (sum_le_sum_of_subset (filter_subset _ _))

/-- **Few isolated solutions** [Paturi, Pudlák and Zane, Lemma 4][PaturiPudlakZane1999]: a formula
whose clauses have at most `k ≥ 1` literals has at most `2 ^ ((1 - 1 / k) N)` solutions isolated in
every direction. -/
theorem card_isolatedInputs_mul_two_rpow_le {k : ℕ} (hk1 : 1 ≤ k) (hk : ∀ c ∈ φ, c.length ≤ k) :
    (#(BitString.isolatedInputs φ.eval true) : ℝ) * 2 ^ ((N : ℝ) / k) ≤
      2 ^ N :=
  (card_mul_two_rpow_le_sum (fun x hx => by grind [BitString.mem_isolatedInputs]) fun x hx =>
    le_of_eq <| by simp [← Bool.not_true, filter_true_of_mem fun i _ =>
      (BitString.mem_isolatedInputs.1 hx).2 i]).trans
    (sum_two_rpow_card_isolated_div_le hk1 hk)

/-! ### Weights of solutions -/

/-- The minimum distinct-variable width (number of distinct variables, as opposed to
distinct-literal `Clause.width`) of a clause of `φ` critical for the direction `i` at `x`, or `⊤`
if no clause of `φ` is critical for `i` at `x`. -/
noncomputable def critWidth (φ : CNF (Fin N)) (x : BitString N) (i : Fin N) : ℕ∞ :=
  ⨅ c : {c : Clause (Fin N) // c ∈ φ ∧ Critical x c i}, ((c.val.map Prod.fst).toFinset.card : ℕ∞)

/-- Every critical clause upper-bounds `φ.critWidth x i` by its number of distinct variables. -/
theorem critWidth_le_card {x : BitString N} {i : Fin N} {c : Clause (Fin N)}
    (hc : c ∈ φ) (hcrit : Critical x c i) :
    φ.critWidth x i ≤ (c.map Prod.fst).toFinset.card :=
  ENat.iInf_subtype_natCast_le (d := fun c : Clause (Fin N) => #(c.map Prod.fst).toFinset)
    ⟨hc, hcrit⟩

/-- `φ.critWidth x i = ⊤` if and only if no clause of `φ` is critical for `i` at `x`. -/
theorem critWidth_eq_top_iff {x : BitString N} {i : Fin N} :
    φ.critWidth x i = ⊤ ↔ ¬ ∃ c ∈ φ, Critical x c i := by
  rw [← not_ne_iff, critWidth, ENat.iInf_subtype_natCast_ne_top_iff
    (d := fun c : Clause (Fin N) => #(c.map Prod.fst).toFinset)]

/-- When some clause of `φ` is critical for direction `i` at `x`, there is a critical clause whose
number of distinct variables equals `φ.critWidth x i`. -/
theorem exists_critical_card_eq_critWidth {x : BitString N} {i : Fin N}
    (h : ∃ c ∈ φ, Critical x c i) :
    ∃ c ∈ φ, Critical x c i ∧ ((c.map Prod.fst).toFinset.card : ℕ∞) = φ.critWidth x i :=
  (ENat.exists_eq_iInf_subtype_natCast h).imp fun _ ⟨⟨hc, hcrit⟩, hcard⟩ => ⟨hc, hcrit, hcard⟩

/-- Every critical width is positive (at least `1` when a critical clause exists, and `⊤`
otherwise). -/
theorem critWidth_pos (φ : CNF (Fin N)) (x : BitString N) (i : Fin N) :
    0 < φ.critWidth x i :=
  lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) <|
    (ENat.le_iInf_subtype_natCast_iff (d := fun c : Clause (Fin N) => #(c.map Prod.fst).toFinset)).2
      fun _ ⟨_, h⟩ => ENat.natCast_le_natCast.2
        (card_pos.2 ⟨i, List.mem_toFinset.2 (List.mem_map.2 ⟨_, h.1, rfl⟩)⟩)

/-- When some clause of `φ` is critical for direction `i` at `x`, `(φ.critWidth x i).toNat` is
positive. -/
theorem critWidth_toNat_pos {x : BitString N} {i : Fin N} (h : ∃ c ∈ φ, Critical x c i) :
    0 < (φ.critWidth x i).toNat :=
  ENat.toNat_pos (φ.critWidth_pos x i).ne' (mt critWidth_eq_top_iff.1 (not_not.2 h))

/-- The average number of variables forced on `x` is at least its *weight*, summing
`1 / (φ.critWidth x i).toNat` over the directions `i` having a critical clause at `x`. -/
private theorem sum_inv_critWidth_le (x : BitString N) :
    ∑ i ∈ univ.filter fun i => ∃ c ∈ φ, Critical x c i, 1 / ((φ.critWidth x i).toNat : ℝ) ≤
      (∑ σ : Equiv.Perm (Fin N), ((φ.forced σ x).card : ℝ)) / N.factorial := by
  rw [← Nat.cast_sum, ← sum_card_filter_mem_forced, Nat.cast_sum, sum_div]
  refine (sum_le_sum fun i hi => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
  obtain ⟨c, hc, hcrit, hcard⟩ := exists_critical_card_eq_critWidth (mem_filter.1 hi).2
  rw [div_le_div_iff₀ (mod_cast critWidth_toNat_pos (mem_filter.1 hi).2) (by positivity),
    one_mul, mul_comm, ← hcard, ENat.toNat_natCast]
  exact_mod_cast factorial_le_card_mul_card_filter_mem_forced hc hcrit

/-- **The weighted coding lemma**, after [Paturi, Pudlák and Zane, Lemma 5][PaturiPudlakZane1999]:
the solutions `x` of any formula satisfy `∑ₓ 2 ^ w(x) ≤ 2 ^ N`, where the weight
`w(x) = ∑ᵢ 1 / critWidth φ x i` sums, over the directions `i` with a critical clause at `x`, the
inverse number of variables of a shortest critical clause. -/
theorem sum_two_rpow_sum_inv_critWidth_le (φ : CNF (Fin N)) :
    ∑ x ∈ univ.filter fun x : BitString N => φ.eval x = true,
      (2 : ℝ) ^ (∑ i ∈ univ.filter fun i => ∃ c ∈ φ, Critical x c i,
        1 / ((φ.critWidth x i).toNat : ℝ)) ≤ 2 ^ N :=
  le_trans (sum_le_sum fun x _ => Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (sum_inv_critWidth_le x)) (sum_two_rpow_average_card_forced_le φ)

/-- **Few solutions of large weight** [Paturi, Pudlák and Zane, Lemma 5][PaturiPudlakZane1999]: at
most `2 ^ (N - μ)` solutions have weight at least `μ`. -/
theorem card_filter_le_sum_inv_critWidth_mul_two_rpow_le (φ : CNF (Fin N)) (μ : ℝ) :
    (#{x : BitString N | φ.eval x = true ∧
      μ ≤ ∑ i ∈ univ.filter fun i => ∃ c ∈ φ, Critical x c i,
        1 / ((φ.critWidth x i).toNat : ℝ)} : ℝ) * 2 ^ μ ≤ 2 ^ N :=
  (card_mul_two_rpow_le_sum (fun x hx => mem_filter.2 ⟨mem_univ x, (mem_filter.1 hx).2.1⟩)
    fun _ hx => (mem_filter.1 hx).2.2).trans (sum_two_rpow_sum_inv_critWidth_le φ)

end CNF

end Cslib.Logic.PL
