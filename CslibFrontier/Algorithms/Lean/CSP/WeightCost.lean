/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CSP.VariableElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.TreeEval.Ary.IterativeEncoding
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Foundations.Data.Rat.Basic

/-!
# Weight-cost, bit-length bounds, and encoded factor tables for variable elimination

This module analyses weight growth and binary representation cost of variable elimination
(`Cslib.Algorithms.Lean.CSP.eliminateOrder`) over integer (`ℤ`), rational (`ℚ`), and finite-field
(`ZMod p`) weights, together with concrete `enc_structure`-encoded factor table records:

* **Integers (`ℤ`):** Using a subtree step-and-multiplicity budget invariant along
  `eliminateOrder`, every intermediate table entry `z` and final contraction result satisfy
  `z.natAbs ≤ d ^ order.length * W ^ init.live.length`, avoiding doubly-exponential bit growth
  and keeping `encIntBin z` within `order.length * d.size + init.live.length * W.size + 3` bits
  (`natAbs_entry_eliminateOrder_le`, `length_encIntBin_entry_eliminateOrder_le`).
* **Finite fields (`ZMod p`, `NeZero p`):** Every intermediate entry remains below `p`, so
  `Cslib.TreeEval.Ary.Iter.encField p` uses at most `p.size` bits per entry and actual encoded
  bit storage `liveFieldBits p` at any prefix step `order.take k` is bounded by
  `peakLiveEntries d order init * p.size` (`liveFieldBits_eliminateOrder_take_le_peak`,
  `liveFieldBits_eliminateOrder_le`).
* **Rationals (`ℚ`):** Direct fraction reduction satisfies `den (a + b) ≤ a.den * b.den`,
  `|num (a + b)| ≤ |a.num| * b.den + |b.num| * a.den`, and multiplicative step bounds on
  `elimBucketTable` (`rat_elimBucketTable_bounds`, bounded under `Turing.MultiTapeTM.encRat`).
  Clearing a positive common denominator `D_i ≤ D` per initial factor reduces rational
  elimination to integer elimination plus a single division by `∏ D_i ≤ D ^ M₀`
  (`result_eliminateOrder_ratScaled`), giving linear result bit-length under `encRat`
  (`length_encRat_cleared_result_le`).
* **Encoded records (`#4391`):** `NatFactorRecord`, `IntFactorRecord`, `RatFactorRecord`, and
  `ModFactorRecord` paired with `enc_structure` multi-tape encodings and conversions to
  `FactorTable`.

## Main definitions

* `Cslib.Algorithms.Lean.CSP.mapFactorHom`,
  `Cslib.Algorithms.Lean.CSP.scaleFactor`: ring-homomorphism transport and factor scaling.
* `Cslib.Algorithms.Lean.CSP.liveFieldBits`: total `encField p` bit length of live finite-field
  tables.
* `Cslib.Algorithms.Lean.CSP.NatFactorRecord`, `Cslib.Algorithms.Lean.CSP.IntFactorRecord`,
  `Cslib.Algorithms.Lean.CSP.RatFactorRecord`, `Cslib.Algorithms.Lean.CSP.ModFactorRecord`:
  documented monomorphic factor records with `enc_structure` encodings.

## Main results

* `Cslib.Algorithms.Lean.CSP.natAbs_entry_eliminateOrder_le`,
  `Cslib.Algorithms.Lean.CSP.length_encIntBin_entry_eliminateOrder_le`: integer weight and
  bit-length bounds across `eliminateOrder`.
* `Cslib.Algorithms.Lean.CSP.liveFieldBits_eliminateOrder_take_le_peak`,
  `Cslib.Algorithms.Lean.CSP.liveFieldBits_eliminateOrder_le`: finite-field bit-storage bounds at
  every elimination prefix `order.take k`.
* `Cslib.Algorithms.Lean.CSP.rat_elimBucketTable_bounds`,
  `Cslib.Algorithms.Lean.CSP.result_eliminateOrder_ratScaled`,
  `Cslib.Algorithms.Lean.CSP.length_encRat_cleared_result_le`: rational elimination fraction and
  `encRat` bit-length bounds.
-/

public section

namespace Cslib.Algorithms.Lean.CSP

open Cslib.Logic.PL.CSP Turing.MultiTapeTM

/-! ### Integer (`ℤ`) weight growth and `encIntBin` bounds -/

section IntegerCost

variable {V : Type*}

private def IntBudgetInvariant (d W M₀ k : ℕ) (s : ElimState ℤ V) : Prop :=
  ∃ (iso : ℕ) (bs : List (FactorTable ℤ V × ℕ × ℕ)),
    bs.map Prod.fst = s.live ∧
    (∀ p ∈ bs, ∀ z ∈ p.1.entries.toList, z.natAbs ≤ d ^ p.2.1 * W ^ p.2.2) ∧
    s.scalar.natAbs ≤ d ^ iso ∧
    iso + (bs.map fun p => p.2.1).sum ≤ k ∧
    (bs.map fun p => p.2.2).sum ≤ M₀

private theorem prod_natAbs_le_of_budget {d W : ℕ}
    {bs : List (FactorTable ℤ V × ℕ × ℕ)}
    (hb : ∀ p ∈ bs, ∀ z ∈ p.1.entries.toList, z.natAbs ≤ d ^ p.2.1 * W ^ p.2.2) (σ : V → ℕ) :
    (((bs.map Prod.fst).map fun f : FactorTable ℤ V => f.evalAt d σ).prod).natAbs ≤
      d ^ (bs.map fun p => p.2.1).sum * W ^ (bs.map fun p => p.2.2).sum := by
  induction bs with
  | nil => simp
  | cons p bs ih =>
    simp only [List.map_cons, List.prod_cons, Int.natAbs_mul, List.sum_cons, pow_add]
    refine (Nat.mul_le_mul (n₂ := d ^ p.2.1 * W ^ p.2.2) ?_
      (ih fun q hq => hb q (List.mem_cons_of_mem _ hq))).trans_eq (by ring)
    rw [FactorTable.evalAt, Array.getD]
    split_ifs with hidx
    · exact hb p List.mem_cons_self _ (Array.getElem_mem_toList hidx)
    · simp

private theorem intBudgetInvariant_elimVar [DecidableEq V] {d W M₀ k : ℕ} (x : V)
    {s : ElimState ℤ V} (hs : IntBudgetInvariant d W M₀ k s) :
    IntBudgetInvariant d W M₀ (k + 1) (elimVar d x s) := by
  rcases hs with ⟨iso, bs, hmap, hbud, hiso, hfst, hsnd⟩
  simp only [elimVar]
  split_ifs with hx hb
  · exact ⟨iso + 1, bs, hmap, hbud, by
      rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
      exact Nat.mul_le_mul_right d hiso, by omega, hsnd⟩
  · let bsB := bs.filter fun p => decide (x ∈ p.1.scope)
    let bsR := bs.filter fun p => decide (x ∉ p.1.scope)
    have hBmap : bsB.map Prod.fst = s.live.filter fun f => decide (x ∈ f.scope) := by
      simpa [bsB, List.filter_map, Function.comp_def] using
        congrArg (List.filter fun f => decide (x ∈ f.scope)) hmap
    have hRmap : bsR.map Prod.fst = s.live.filter fun f => decide (x ∉ f.scope) := by
      simpa [bsR, List.filter_map, Function.comp_def] using
        congrArg (List.filter fun f => decide (x ∉ f.scope)) hmap
    have h₁ := List.sum_map_filter_add_sum_map_filter_not
      (fun p : FactorTable ℤ V × ℕ × ℕ => x ∈ p.1.scope) (·.2.1) bs
    have h₂ := List.sum_map_filter_add_sum_map_filter_not
      (fun p : FactorTable ℤ V × ℕ × ℕ => x ∈ p.1.scope) (·.2.2) bs
    refine ⟨iso, (elimBucketTable d x (s.live.filter fun f => decide (x ∈ f.scope)),
        (bsB.map fun p => p.2.1).sum + 1, (bsB.map fun p => p.2.2).sum) :: bsR,
      by simp [hRmap], fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ fun z hz => ?_)
        fun hp => hbud p (List.mem_filter.1 hp).1,
      hiso, by simp only [List.map_cons, List.sum_cons, bsB, bsR]; omega,
      by simp only [List.map_cons, List.sum_cons, bsB, bsR]; omega⟩
    obtain ⟨idx, rfl⟩ := by simpa [elimBucketTable] using hz
    let out := bucketOutScope x (s.live.filter fun f => decide (x ∈ f.scope))
    refine (Int.natAbs_sum_le _ _).trans <| (Finset.sum_le_card_nsmul Finset.univ _
      (d ^ (bsB.map fun p => p.2.1).sum * W ^ (bsB.map fun p => p.2.2).sum) fun a _ => by
        have hp := prod_natAbs_le_of_budget (bs := bsB)
          (fun p hp => hbud p (List.mem_filter.1 hp).1)
          (fun v => if v = x then a.val else assignScope out (lsbDecode d out.length idx.val) v)
        rwa [hBmap] at hp).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']
    ring
  · exact ⟨iso, bs, hmap, hbud, hiso, by omega, hsnd⟩

private theorem intBudgetInvariant_eliminateOrder [DecidableEq V] (d W M₀ : ℕ) :
    ∀ (order : List V) (k : ℕ) (s : ElimState ℤ V),
      IntBudgetInvariant d W M₀ k s →
      IntBudgetInvariant d W M₀ (k + order.length) (eliminateOrder d order s)
  | [], _, _, hs => by simpa [eliminateOrder] using hs
  | x :: xs, k, s, hs => by
    simpa [eliminateOrder, Nat.add_assoc, Nat.add_comm 1 xs.length] using
      intBudgetInvariant_eliminateOrder d W M₀ xs (k + 1) (elimVar d x s)
        (intBudgetInvariant_elimVar x hs)

private theorem intBudgetInvariant_ofFactors [DecidableEq V] (d W : ℕ)
    (factors : List (FactorTable ℤ V)) (declared order : List V)
    (hinit : ∀ f ∈ factors, ∀ z ∈ f.entries.toList, z.natAbs ≤ W) :
    IntBudgetInvariant d W factors.length order.length
      (eliminateOrder d order (ElimState.ofFactors factors declared)) :=
  Nat.zero_add order.length ▸ intBudgetInvariant_eliminateOrder d W factors.length order 0 _
    ⟨0, factors.map fun f => (f, 0, 1), by simp [ElimState.ofFactors, Function.comp_def],
      by simpa using hinit, by simp [ElimState.ofFactors], by simp [Function.comp_def],
      by simp [Function.comp_def]⟩

/-- Final `ℤ` scalar contraction result has magnitude at most
`d ^ order.length * W ^ factors.length`. -/
theorem natAbs_result_eliminateOrder_le [DecidableEq V] {d W : ℕ} (hd : 0 < d) (hW : 0 < W)
    (factors : List (FactorTable ℤ V)) (declared order : List V)
    (hinit : ∀ f ∈ factors, ∀ z ∈ f.entries.toList, z.natAbs ≤ W) :
    (eliminateOrder d order (ElimState.ofFactors factors declared)).result.natAbs ≤
      d ^ order.length * W ^ factors.length := by
  obtain ⟨iso, bs, hmap, hbud, hiso, hfst, hsnd⟩ :=
    intBudgetInvariant_ofFactors d W factors declared order hinit
  have hprod := prod_natAbs_le_of_budget hbud (fun _ => 0)
  simp only [hmap, FactorTable.evalAt, ofDigits_map_zero] at hprod
  rw [ElimState.result, Int.natAbs_mul]
  refine (Nat.mul_le_mul hiso hprod).trans ?_
  rw [← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hd hfst) (Nat.pow_le_pow_right hW hsnd)

/-- Every live `ℤ` entry produced at any step along `order` has magnitude at most
`d ^ order.length * W ^ factors.length`. -/
theorem natAbs_entry_eliminateOrder_le [DecidableEq V] {d W : ℕ} (hd : 0 < d) (hW : 0 < W)
    (factors : List (FactorTable ℤ V)) (declared order : List V)
    (hinit : ∀ f ∈ factors, ∀ z ∈ f.entries.toList, z.natAbs ≤ W)
    {f : FactorTable ℤ V}
    (hf : f ∈ (eliminateOrder d order (ElimState.ofFactors factors declared)).live)
    {z : ℤ} (hz : z ∈ f.entries.toList) :
    z.natAbs ≤ d ^ order.length * W ^ factors.length := by
  obtain ⟨iso, bs, hmap, hbud, _, hfst, hsnd⟩ :=
    intBudgetInvariant_ofFactors d W factors declared order hinit
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hmap.symm ▸ hf)
  have := List.le_sum_of_mem (List.mem_map.2 ⟨p, hp, rfl⟩ : p.2.1 ∈ bs.map fun p => p.2.1)
  have := List.le_sum_of_mem (List.mem_map.2 ⟨p, hp, rfl⟩ : p.2.2 ∈ bs.map fun p => p.2.2)
  exact (hbud p hp z hz).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right hd (by omega)) (Nat.pow_le_pow_right hW (by omega)))

/-- Every live `ℤ` entry throughout `order` has binary code length at most
`order.length * d.size + factors.length * W.size + 3` under `encIntBin`. -/
theorem length_encIntBin_entry_eliminateOrder_le [DecidableEq V] {d W : ℕ} (hd : 0 < d)
    (hW : 0 < W) (factors : List (FactorTable ℤ V)) (declared order : List V)
    (hinit : ∀ f ∈ factors, ∀ z ∈ f.entries.toList, z.natAbs ≤ W)
    {f : FactorTable ℤ V}
    (hf : f ∈ (eliminateOrder d order (ElimState.ofFactors factors declared)).live)
    {z : ℤ} (hz : z ∈ f.entries.toList) :
    (encIntBin z).length ≤ order.length * d.size + factors.length * W.size + 3 := by
  rw [length_encIntBin]
  grind [Nat.size_le_size (natAbs_entry_eliminateOrder_le hd hW factors declared order hinit hf hz),
    Nat.size_mul_le (d ^ order.length) (W ^ factors.length),
    Nat.size_pow_le d order.length, Nat.size_pow_le W factors.length]

end IntegerCost

/-! ### Finite-field (`ZMod p`) weight and bit-storage bounds -/

section FiniteFieldCost

variable {V : Type*}

/-- Total encoded bit length across all live `ZMod p` factor tables using
`Cslib.TreeEval.Ary.Iter.encField p`. -/
@[expose] def liveFieldBits (p : ℕ) [NeZero p] (live : List (FactorTable (ZMod p) V)) : ℕ :=
  (live.map fun f =>
    (f.entries.toList.map fun x => (Cslib.TreeEval.Ary.Iter.encField p x).length).sum).sum

/-- Any list of `ZMod p` factor tables has total `encField` bit length at most
`liveEntries live * p.size`. -/
theorem liveFieldBits_le_liveEntries_mul_size (p : ℕ) [NeZero p]
    (live : List (FactorTable (ZMod p) V)) :
    liveFieldBits p live ≤ liveEntries live * p.size := by
  rw [liveFieldBits, liveEntries, ← List.sum_map_mul_right]
  refine List.Forall₂.sum_le_sum ?_
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun f _ => (List.sum_map_le_length_mul fun x _ =>
    Cslib.TreeEval.Ary.Iter.length_encField_le p x).trans_eq (by simp)

/-- Encoded bit storage across all live `ZMod p` factor tables at every prefix `order.take k`
is bounded by `peakLiveEntries d order init * p.size`. -/
theorem liveFieldBits_eliminateOrder_take_le_peak [DecidableEq V] (d : ℕ) {p : ℕ} [NeZero p]
    (order : List V) (init : ElimState (ZMod p) V) (k : ℕ) :
    liveFieldBits p (eliminateOrder d (order.take k) init).live ≤
      peakLiveEntries d order init * p.size :=
  le_trans (liveFieldBits_le_liveEntries_mul_size p _)
    (Nat.mul_le_mul_right p.size (liveEntries_eliminateOrder_take_le d order init k))

/-- Encoded bit storage across all live `ZMod p` factor tables at every prefix `order.take k`
is bounded by `init.live.length` times the intermediate-scope table bound times `p.size`. -/
theorem liveFieldBits_eliminateOrder_le [DecidableEq V] {d p : ℕ} [NeZero p] (hd : 0 < d)
    (order : List V) (init : ElimState (ZMod p) V) (k : ℕ) :
    liveFieldBits p (eliminateOrder d (order.take k) init).live ≤
      init.live.length * max (maxTableEntries init.live) (d ^ maxOutScopeLen d order init) *
        p.size :=
  le_trans (liveFieldBits_eliminateOrder_take_le_peak d order init k)
    (Nat.mul_le_mul_right p.size (peakLiveEntries_le hd order init))

end FiniteFieldCost

/-! ### Rational (`ℚ`) direct step bounds and denominator-cleared polynomial bounds -/

section RationalCost

/-- Reduced rational multiplication bounds: `|(a * b).num| ≤ |a.num| * |b.num|` and
`(a * b).den ≤ a.den * b.den`. -/
theorem rat_mul_bounds (a b : ℚ) :
    (a * b).num.natAbs ≤ a.num.natAbs * b.num.natAbs ∧ (a * b).den ≤ a.den * b.den :=
  ⟨Rat.natAbs_num_mul_le a b, Rat.den_mul_le a b⟩

/-- Reduced rational addition bounds: `|(a + b).num| ≤ |a.num| * b.den + |b.num| * a.den` and
`(a + b).den ≤ a.den * b.den`. -/
theorem rat_add_bounds (a b : ℚ) :
    (a + b).num.natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den ∧
      (a + b).den ≤ a.den * b.den :=
  ⟨Rat.natAbs_num_add_le a b, Rat.den_add_le a b⟩

/-- Height and denominator bounds for a rational list product. -/
theorem rat_list_prod_bounds {A B : ℕ} :
    ∀ rs : List ℚ, (∀ r ∈ rs, r.num.natAbs ≤ A ∧ r.den ≤ B) →
      rs.prod.num.natAbs ≤ A ^ rs.length ∧ rs.prod.den ≤ B ^ rs.length
  | [], _ => by simp
  | r :: rs, h => by
    have ⟨hrn, hrd⟩ := h r List.mem_cons_self
    have ⟨hsn, hsd⟩ := rat_list_prod_bounds rs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact ⟨(Rat.natAbs_num_mul_le ..).trans (Nat.mul_le_mul hrn hsn),
      (Rat.den_mul_le ..).trans (Nat.mul_le_mul hrd hsd)⟩

/-- Height and denominator bounds for a sum over `Finset.range c` of bounded rationals. -/
theorem rat_sum_finset_bounds {P Q : ℕ} (hQ : 1 ≤ Q) (f : ℕ → ℚ) :
    ∀ c : ℕ, (∀ i < c, (f i).num.natAbs ≤ P ∧ (f i).den ≤ Q) →
      (∑ i ∈ Finset.range c, f i).num.natAbs ≤ c * P * Q ^ (c - 1) ∧
        (∑ i ∈ Finset.range c, f i).den ≤ Q ^ c
  | 0, _ => by simp
  | 1, h => by simpa using h 0 (by decide)
  | c + 2, h => by
    have ⟨ihn, ihd⟩ := rat_sum_finset_bounds hQ f (c + 1) fun i hi => h i (by omega)
    have ⟨hln, hld⟩ := h (c + 1) (by omega)
    rw [Finset.sum_range_succ]
    exact ⟨(Rat.natAbs_num_add_le ..).trans <|
        (Nat.add_le_add (Nat.mul_le_mul ihn hld) (Nat.mul_le_mul hln ihd)).trans_eq
          (by simp only [show c + 2 - 1 = c + 1 by omega, Nat.add_sub_cancel]; ring),
      (Rat.den_add_le ..).trans ((Nat.mul_le_mul ihd hld).trans_eq (pow_succ Q (c + 1)).symm)⟩

/-- Single-step direct rational elimination bounds on `elimBucketTable d x bucket`. -/
theorem rat_elimBucketTable_bounds {V : Type*} [DecidableEq V] {d A B : ℕ} (hB : 1 ≤ B)
    (x : V) (bucket : List (FactorTable ℚ V))
    (hb : ∀ f ∈ bucket, ∀ q ∈ f.entries.toList, q.num.natAbs ≤ A ∧ q.den ≤ B)
    {q : ℚ} (hq : q ∈ (elimBucketTable d x bucket).entries.toList) :
    q.num.natAbs ≤ d * A ^ bucket.length * B ^ (bucket.length * (d - 1)) ∧
      q.den ≤ B ^ (bucket.length * d) := by
  obtain ⟨idx, rfl⟩ := by simpa [elimBucketTable] using hq
  let eval (i : ℕ) (f : FactorTable ℚ V) := f.evalAt d fun v => if v = x then i else
    assignScope (bucketOutScope x bucket) (lsbDecode d (bucketOutScope x bucket).length idx.val) v
  have hs := rat_sum_finset_bounds (Nat.one_le_pow bucket.length B hB)
      (fun i => (bucket.map (eval i)).prod) d fun i _ => by
    simpa [List.length_map] using rat_list_prod_bounds (bucket.map (eval i)) fun r hr => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
      simp only [eval, FactorTable.evalAt, Array.getD]
      split_ifs with hidx
      · exact hb f hf _ (Array.getElem_mem_toList hidx)
      · exact ⟨by simp, hB⟩
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simpa only [← pow_mul, mul_assoc] using hs

/-- Ring-homomorphism transport on factor tables (`entries.map φ`). -/
@[expose] def mapFactorHom {R S V : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (f : FactorTable R V) : FactorTable S V :=
  { scope := f.scope, entries := f.entries.map φ }

/-- Uniform scaling of every entry of a factor table (`c * ·`). -/
@[expose] def scaleFactor {R V : Type*} [Mul R] (c : R) (f : FactorTable R V) :
    FactorTable R V :=
  { scope := f.scope, entries := f.entries.map (c * ·) }

/-- Ring-homomorphism transport on `ElimState`. -/
@[expose] def ElimState.mapHom {R S V : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (s : ElimState R V) : ElimState S V :=
  { scalar := φ s.scalar, live := s.live.map (mapFactorHom φ), remaining := s.remaining }

private theorem array_map_getD_zero {α β : Type*} [Zero α] [Zero β]
    (g : α → β) (hg : g 0 = 0) (a : Array α) (i : ℕ) :
    (a.map g).getD i 0 = g (a.getD i 0) := by
  by_cases h : i < a.size <;> simp [Array.getD, h, hg]

/-- Scaling a factor list entrywise multiplies `contractionOn` by the product of the scales. -/
theorem contractionOn_zipWith_scale {R V : Type*} [CommSemiring R] [DecidableEq V] (d : ℕ) :
    ∀ (scales : List R) (factors : List (FactorTable R V)) (declared : Finset V),
      scales.length = factors.length →
      FactorTable.contractionOn d (List.zipWith scaleFactor scales factors) declared =
        scales.prod * FactorTable.contractionOn d factors declared := by
  intro scales factors declared hlen
  rw [FactorTable.contractionOn, FactorTable.contractionOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  induction scales generalizing factors with
  | nil => cases factors <;> simp_all
  | cons c cs ih =>
    rcases factors with _ | ⟨f, fs⟩
    · simp at hlen
    · rw [List.zipWith_cons_cons, List.map_cons, List.prod_cons, ih fs (by simpa using hlen)]
      simp only [List.map_cons, List.prod_cons, FactorTable.evalAt, scaleFactor,
        array_map_getD_zero (c * ·) (mul_zero c)]
      ring

private theorem elimVar_mapHom {R S V : Type*} [Semiring R] [Semiring S] [DecidableEq V]
    (φ : R →+* S) (d : ℕ) (x : V) (s : ElimState R V) :
    (elimVar d x s).mapHom φ = elimVar d x (s.mapHom φ) := by
  have hsc : ∀ f : FactorTable R V, (mapFactorHom φ f).scope = f.scope := fun _ => rfl
  simp only [elimVar, ElimState.mapHom, List.filter_map, Function.comp_def, hsc, List.isEmpty_map]
  split_ifs
  · simp [map_mul, map_natCast]
  · simp only [List.map_cons, elimBucketTable]
    rw [show bucketOutScope x ((s.live.filter fun f => decide (x ∈ f.scope)).map
        (mapFactorHom φ)) = bucketOutScope x (s.live.filter fun f => decide (x ∈ f.scope)) by
      simp only [bucketOutScope, bucketJointScope, List.flatMap_map, hsc]]
    simp only [mapFactorHom, Array.map_ofFn, map_sum, map_list_prod, List.map_map,
      Function.comp_def, FactorTable.evalAt, array_map_getD_zero φ (map_zero φ)]
  · rfl

/-- `eliminateOrder` commutes with any ring homomorphism `φ : R →+* S`. -/
theorem eliminateOrder_mapHom {R S V : Type*} [Semiring R] [Semiring S] [DecidableEq V]
    (φ : R →+* S) (d : ℕ) :
    ∀ (order : List V) (s : ElimState R V),
      (eliminateOrder d order s).mapHom φ = eliminateOrder d order (s.mapHom φ)
  | [], _ => rfl
  | x :: xs, s => by
    rw [eliminateOrder, eliminateOrder, ← elimVar_mapHom, eliminateOrder_mapHom φ d xs]

/-- Denominator-cleared rational variable elimination: scaling integer factor tables `factorsℤ`
by positive denominators `denoms` preserves the exact rational contraction modulo a single division
by `denoms.prod`. -/
theorem result_eliminateOrder_ratScaled {V : Type*} [DecidableEq V] (d : ℕ)
    (denoms : List ℕ) (factorsℤ : List (FactorTable ℤ V)) (declared order : List V)
    (hlen : denoms.length = factorsℤ.length)
    (hcover : declared.toFinset ⊆ order.toFinset) :
    let factorsℚ := List.zipWith (fun (D : ℕ) f =>
      scaleFactor ((D : ℚ)⁻¹) (mapFactorHom (Int.castRingHom ℚ) f)) denoms factorsℤ
    (eliminateOrder d order (ElimState.ofFactors factorsℚ declared)).result =
      ((eliminateOrder d order (ElimState.ofFactors factorsℤ declared)).result : ℚ) /
        (denoms.prod : ℚ) := by
  dsimp only
  rw [result_eliminateOrder_of_subset d (by simpa [ElimState.ofFactors] using hcover),
    result_eliminateOrder_of_subset d (s := ElimState.ofFactors factorsℤ declared)
      (by simpa [ElimState.ofFactors] using hcover)]
  simp only [ElimState.eval, ElimState.ofFactors, one_mul, ← List.zipWith_map_left,
    ← List.zipWith_map_right]
  rw [contractionOn_zipWith_scale d _ _ declared.toFinset (by simpa using hlen),
    div_eq_mul_inv, mul_comm]
  congr 1
  · simp only [FactorTable.contractionOn, Int.cast_sum, Int.cast_list_prod, List.map_map,
      Function.comp_def, FactorTable.evalAt, mapFactorHom,
      array_map_getD_zero (Int.castRingHom ℚ) (map_zero _), eq_intCast]
  · simpa [Nat.cast_list_prod, Function.comp_def] using
      (map_list_prod (invMonoidHom : ℚ →* ℚ) (denoms.map Nat.cast)).symm

/-- Cleared-denominator rational contraction height and denominator bounds. -/
theorem rat_cleared_result_bounds {V : Type*} [DecidableEq V] {d W D : ℕ}
    (hd : 0 < d) (hW : 0 < W)
    (denoms : List ℕ) (factorsℤ : List (FactorTable ℤ V)) (declared order : List V)
    (hlen : denoms.length = factorsℤ.length)
    (hDpos : ∀ q ∈ denoms, 0 < q)
    (hDle : ∀ q ∈ denoms, q ≤ D)
    (hWle : ∀ f ∈ factorsℤ, ∀ z ∈ f.entries.toList, z.natAbs ≤ W)
    (hcover : declared.toFinset ⊆ order.toFinset) :
    let factorsℚ := List.zipWith (fun (q : ℕ) f =>
      scaleFactor ((q : ℚ)⁻¹) (mapFactorHom (Int.castRingHom ℚ) f)) denoms factorsℤ
    let res : ℚ := (eliminateOrder d order (ElimState.ofFactors factorsℚ declared)).result
    res.num.natAbs ≤ d ^ order.length * W ^ factorsℤ.length ∧
      res.den ≤ D ^ factorsℤ.length := by
  dsimp only
  rw [result_eliminateOrder_ratScaled d denoms factorsℤ declared order hlen hcover,
    ← Int.cast_natCast denoms.prod]
  have hPpos : (denoms.prod : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr fun h0 =>
    Nat.lt_irrefl 0 (hDpos 0 (List.prod_eq_zero_iff.mp h0))
  exact ⟨(Rat.natAbs_num_intCast_div_le _ _).trans
      (natAbs_result_eliminateOrder_le hd hW factorsℤ declared order hWle),
    le_trans (by simpa only [Int.natAbs_natCast] using Rat.den_intCast_div_le _ hPpos)
      (hlen ▸ List.prod_le_pow_length denoms D hDle)⟩

/-- Under cleared denominators, the `encRat` bit length of the final contraction result is linear
in `order.length` and `factorsℤ.length`. -/
theorem length_encRat_cleared_result_le {V : Type*} [DecidableEq V] {d W D : ℕ}
    (hd : 0 < d) (hW : 0 < W)
    (denoms : List ℕ) (factorsℤ : List (FactorTable ℤ V)) (declared order : List V)
    (hlen : denoms.length = factorsℤ.length)
    (hDpos : ∀ q ∈ denoms, 0 < q)
    (hDle : ∀ q ∈ denoms, q ≤ D)
    (hWle : ∀ f ∈ factorsℤ, ∀ z ∈ f.entries.toList, z.natAbs ≤ W)
    (hcover : declared.toFinset ⊆ order.toFinset) :
    let factorsℚ := List.zipWith (fun (q : ℕ) f =>
      scaleFactor ((q : ℚ)⁻¹) (mapFactorHom (Int.castRingHom ℚ) f)) denoms factorsℤ
    let res : ℚ := (eliminateOrder d order (ElimState.ofFactors factorsℚ declared)).result
    (encRat res).length ≤
      2 * (order.length * d.size + factorsℤ.length * W.size) + factorsℤ.length * D.size + 8 := by
  obtain ⟨hnum, hden⟩ :=
    rat_cleared_result_bounds hd hW denoms factorsℤ declared order hlen hDpos hDle hWle hcover
  grind [length_encRat_le _ hnum hden,
    Nat.size_mul_le (d ^ order.length) (W ^ factorsℤ.length),
    Nat.size_pow_le d order.length, Nat.size_pow_le W factorsℤ.length,
    Nat.size_pow_le D factorsℤ.length]

end RationalCost

/-! ### Documented encoded factor-table records (`enc_structure`) -/

section EncodedRecords

/-- Explicit natural-number factor table record with list-backed entries for multi-tape
encodings. -/
structure NatFactorRecord where
  /-- Ordered scope variable indices. -/
  scope : List ℕ
  /-- Table entries in LSB base-`d` order. -/
  entries : List ℕ
  deriving DecidableEq, Repr

/-- Explicit integer factor table record using sign-magnitude binary weights (`encIntBin`). -/
structure IntFactorRecord where
  /-- Ordered scope variable indices. -/
  scope : List ℕ
  /-- Integer table entries in LSB base-`d` order. -/
  entries : List ℤ
  deriving DecidableEq, Repr

/-- Explicit rational factor table record using reduced rational encodings (`encRat`). -/
structure RatFactorRecord where
  /-- Ordered scope variable indices. -/
  scope : List ℕ
  /-- Rational table entries in LSB base-`d` order. -/
  entries : List ℚ
  deriving DecidableEq, Repr

/-- Explicit modular factor table record over `ZMod modulus` with binary residue entries. -/
structure ModFactorRecord where
  /-- Modulus `p` (positive for `ZMod p`). -/
  modulus : ℕ
  /-- Ordered scope variable indices. -/
  scope : List ℕ
  /-- Residue table entries in LSB base-`d` order. -/
  entries : List ℕ
  deriving DecidableEq, Repr

/-- Multi-tape binary encoding of `NatFactorRecord`. -/
enc_structure encNatFactorRecord : NatFactorRecord where
  scope : (encList encNat), entries : (encList encNat)

/-- Multi-tape binary encoding of `IntFactorRecord`. -/
enc_structure encIntFactorRecord : IntFactorRecord where
  scope : (encList encNat), entries : (encList encIntBin)

/-- Multi-tape binary encoding of `RatFactorRecord`. -/
enc_structure encRatFactorRecord : RatFactorRecord where
  scope : (encList encNat), entries : (encList encRat)

/-- Multi-tape binary encoding of `ModFactorRecord`. -/
enc_structure encModFactorRecord : ModFactorRecord where
  modulus : encNat, scope : (encList encNat), entries : (encList encNat)

/-- Convert a `NatFactorRecord` into a `FactorTable ℕ ℕ`. -/
@[expose] def NatFactorRecord.toFactorTable (rec : NatFactorRecord) : FactorTable ℕ ℕ :=
  { scope := rec.scope, entries := rec.entries.toArray }

/-- Convert an `IntFactorRecord` into a `FactorTable ℤ ℕ`. -/
@[expose] def IntFactorRecord.toFactorTable (rec : IntFactorRecord) : FactorTable ℤ ℕ :=
  { scope := rec.scope, entries := rec.entries.toArray }

/-- Convert a `RatFactorRecord` into a `FactorTable ℚ ℕ`. -/
@[expose] def RatFactorRecord.toFactorTable (rec : RatFactorRecord) : FactorTable ℚ ℕ :=
  { scope := rec.scope, entries := rec.entries.toArray }

/-- Convert a `ModFactorRecord` into a `FactorTable (ZMod rec.modulus) ℕ`. -/
@[expose] def ModFactorRecord.toFactorTable (rec : ModFactorRecord) :
    FactorTable (ZMod rec.modulus) ℕ :=
  { scope := rec.scope, entries := (rec.entries.map fun k : ℕ => (k : ZMod rec.modulus)).toArray }

private theorem length_encList_encNat_le (l : List ℕ) {B : ℕ} (hl : ∀ x ∈ l, x.size ≤ B) :
    (encList encNat l).length ≤ l.length * (2 * B + 1) :=
  length_encList_le encNat l fun x hx => (length_encNat_eq_size x).trans_le (hl x hx)

/-- Encoded bit length of an `IntFactorRecord` bounded by variable and entry bit lengths. -/
theorem length_encIntFactorRecord_le (rec : IntFactorRecord) {VBits WBits : ℕ}
    (hv : ∀ v ∈ rec.scope, v.size ≤ VBits)
    (hw : ∀ z ∈ rec.entries, z.natAbs.size + 1 ≤ WBits) :
    (encIntFactorRecord rec).length ≤
      2 * (rec.scope.length * (2 * VBits + 1)) + 1 + rec.entries.length * (2 * WBits + 1) := by
  simp only [encIntFactorRecord_apply, length_encProd]
  grind [length_encList_encNat_le rec.scope hv,
    length_encList_le encIntBin rec.entries fun z h => (length_encIntBin z).trans_le (hw z h)]

/-- Encoded bit length of a `RatFactorRecord` bounded by scope variable and `encRat` entry
lengths. -/
theorem length_encRatFactorRecord_le (rec : RatFactorRecord) {VBits RBits : ℕ}
    (hv : ∀ v ∈ rec.scope, v.size ≤ VBits)
    (hq : ∀ q ∈ rec.entries, (encRat q).length ≤ RBits) :
    (encRatFactorRecord rec).length ≤
      2 * (rec.scope.length * (2 * VBits + 1)) + 1 + rec.entries.length * (2 * RBits + 1) := by
  simp only [encRatFactorRecord_apply, length_encProd]
  grind [length_encList_encNat_le rec.scope hv, length_encList_le encRat rec.entries hq]

/-- Encoded bit length of a `ModFactorRecord` bounded by modulus, scope variable, and residue bit
lengths. -/
theorem length_encModFactorRecord_le (rec : ModFactorRecord) {VBits : ℕ}
    (hv : ∀ v ∈ rec.scope, v.size ≤ VBits)
    (hw : ∀ k ∈ rec.entries, k < rec.modulus) :
    (encModFactorRecord rec).length ≤
      2 * rec.modulus.size + 1 + 2 * (rec.scope.length * (2 * VBits + 1)) + 1 +
        rec.entries.length * (2 * rec.modulus.size + 1) := by
  simp only [encModFactorRecord_apply, length_encProd, length_encNat_eq_size]
  grind [length_encList_encNat_le rec.scope hv,
    length_encList_encNat_le rec.entries fun k h => Nat.size_le_size (hw k h).le]

end EncodedRecords

end Cslib.Algorithms.Lean.CSP
