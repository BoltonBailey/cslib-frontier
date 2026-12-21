/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.PartitionFunction
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size

/-!
# Sign-wire compilation of integer-weighted Boolean CSPs

An integer-weighted Boolean CSP instance `F : CSP Rel ℕ` with `wt : Rel → List Bool → ℤ` compiles
into two natural-weight Boolean CSP instances `F.signWireCSP false` and `F.signWireCSP true` over
the tagged relation alphabet `Bool ⊕ Rel`.

Original variables are placed at even indices `2 * v` and `F.length + 1` Boolean sign-wire
variables occupy odd indices `2 * i + 1`. Wire `0` is pinned to `false`, each constraint `c` at
index `i` adds a local factor on `(2 * i + 1) :: (2 * (i + 1) + 1) :: c.scope.map (2 * ·)` that
enforces `pOut = pIn ^^ decide (wt c.rel w < 0)` with natural weight `(wt c.rel w).natAbs`, and
wire `F.length` is pinned to `target`. For every assignment to the original variables, the forced
wire history routes the product of local magnitudes into the even (`false`) or odd (`true`)
channel, while zero weights kill both channels. Subtracting the two natural partition functions in
`ℤ` recovers `F.partitionFunction wt` (`CSP.partitionFunction_eq_signWire_sub`).

The compilation increases each constraint arity by at most two, ensures every compiled constraint
has nonempty scope (even on empty `F` or empty-scope constraints), adds `2 * F.length + 2`
variable occurrences, and preserves any weight bit-length bound `B ≥ 1`.

## Main definitions

* `Cslib.Logic.PL.CSP.signWireWeight`: natural weight table enforcing sign-wire transitions and
  endpoint pins.
* `Cslib.Logic.PL.CSP.signWireCSP`: the compiled natural-weight CSP for sign channel `target`.

## Main results

* `Cslib.Logic.PL.CSP.partitionFunction_eq_signWire_sub`: exact recovery of an integer partition
  function as the integer difference of the two compiled natural partition functions.
* `Cslib.Logic.PL.CSP.scope_length_signWireCSP`: scope-length bounds `1 ≤ len ≤ k + 2`.
* `Cslib.Logic.PL.CSP.length_vars_signWireCSP`: exact occurrence count
  `F.vars.length + 2 * F.length + 2`.
* `Cslib.Logic.PL.CSP.size_signWireWeight_le`: transfer of local weight bit-length bounds `B ≥ 1`.
-/

public section

namespace Cslib.Logic.PL.CSP

variable {Rel : Type*}

/-- Natural weights for the sign-wire compilation of an integer weighting `wt`.
`Sum.inl b` pins a single sign wire to `b`; `Sum.inr r` on `pIn :: pOut :: w` forces
`pOut = pIn ^^ decide (wt r w < 0)` and contributes `(wt r w).natAbs`. -/
@[expose] def signWireWeight (wt : Rel → List Bool → ℤ) : Bool ⊕ Rel → List Bool → ℕ
  | Sum.inl b, [p] => if p = b then 1 else 0
  | Sum.inl _, _ => 0
  | Sum.inr r, pIn :: pOut :: w =>
      if pOut = (pIn ^^ decide (wt r w < 0)) then (wt r w).natAbs else 0
  | Sum.inr _, _ => 0

/-- Compile a Boolean CSP instance `F : CSP Rel ℕ` into a natural-weight instance for sign channel
`target` (`false` for positive/even parity, `true` for negative/odd parity). Original variables
are placed at even indices `2 * v` and the `F.length + 1` sign-wire variables occupy odd indices
`2 * i + 1`. -/
@[expose] def signWireCSP (F : CSP Rel ℕ) (target : Bool) : CSP (Bool ⊕ Rel) ℕ :=
  ⟨Sum.inl false, [1]⟩ ::
    ((F.zipIdx.map fun p =>
      ⟨Sum.inr p.1.rel, (2 * p.2 + 1) :: (2 * (p.2 + 1) + 1) :: p.1.scope.map (2 * ·)⟩) ++
    [⟨Sum.inl target, [2 * F.length + 1]⟩])

private theorem mem_vars_signWireCSP {F : CSP Rel ℕ} {target : Bool} {v : ℕ} :
    v ∈ (signWireCSP F target).vars ↔
      (∃ u ∈ F.vars, v = 2 * u) ∨ (∃ i < F.length + 1, v = 2 * i + 1) := by
  simp only [signWireCSP, vars, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map, Prod.exists, List.mem_zipIdx_iff_getElem?,
    List.getElem?_eq_some_iff]
  constructor
  · rintro (rfl | ⟨c, i, ⟨hi, hget⟩, rfl | rfl | ⟨u, hu, rfl⟩⟩ | rfl)
    · exact Or.inr ⟨0, by omega, rfl⟩
    · exact Or.inr ⟨i, by omega, rfl⟩
    · exact Or.inr ⟨i + 1, by omega, rfl⟩
    · exact Or.inl ⟨u, ⟨c, hget ▸ List.getElem_mem hi, hu⟩, rfl⟩
    · exact Or.inr ⟨F.length, by omega, rfl⟩
  · rintro (⟨u, ⟨c, hc, hu⟩, rfl⟩ | ⟨i, hi, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact Or.inr <| Or.inl ⟨F[i], i, ⟨hi, rfl⟩, Or.inr <| Or.inr ⟨u, hu, rfl⟩⟩
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact Or.inr <| Or.inr rfl
      · exact Or.inr <| Or.inl ⟨F[i], i, ⟨hlt, rfl⟩, Or.inl rfl⟩

private def signWireAssignEquiv (F : CSP Rel ℕ) (target : Bool) :
    ((signWireCSP F target).vars.toFinset → Bool) ≃
      (F.vars.toFinset → Bool) × (Fin (F.length + 1) → Bool) where
  toFun τ :=
    (fun u => τ ⟨2 * u.val, List.mem_toFinset.mpr
        (mem_vars_signWireCSP.mpr (Or.inl ⟨u.val, List.mem_toFinset.mp u.property, rfl⟩))⟩,
     fun i => τ ⟨2 * i.val + 1, List.mem_toFinset.mpr
        (mem_vars_signWireCSP.mpr (Or.inr ⟨i.val, i.isLt, rfl⟩))⟩)
  invFun p v :=
    if h : v.val % 2 = 0 then
      p.1 ⟨v.val / 2, by
        rcases mem_vars_signWireCSP.mp (List.mem_toFinset.mp v.property) with
          ⟨u, hu, hvu⟩ | ⟨i, _, hvi⟩
        · simpa only [hvu, Nat.mul_div_right _ (by decide : 0 < 2)] using List.mem_toFinset.mpr hu
        · omega⟩
    else
      p.2 ⟨v.val / 2, by
        rcases mem_vars_signWireCSP.mp (List.mem_toFinset.mp v.property) with
          ⟨u, _, hvu⟩ | ⟨i, hi, hvi⟩
        · omega
        · omega⟩
  left_inv τ := by
    funext v
    by_cases h : v.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      exact congrArg τ (Subtype.ext (show 2 * (v.val / 2) = v.val by omega))
    · simp only [h, ↓reduceDIte]
      exact congrArg τ (Subtype.ext (show 2 * (v.val / 2) + 1 = v.val by omega))
  right_inv p := by
    ext u
    · simp
    · simp only [Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (show (2 * u.val + 1) / 2 = u.val by omega))

private def chainSum {n : ℕ} (z : Fin n → ℤ) (start target : Bool) : ℕ :=
  ∑ p : Fin (n + 1) → Bool,
    (if p 0 = start then 1 else 0) *
      ((∏ i : Fin n,
        if p i.succ = (p i.castSucc ^^ decide (z i < 0)) then (z i).natAbs else 0) *
      (if p (Fin.last n) = target then 1 else 0))

private theorem chainSum_succ {n : ℕ} (z : Fin (n + 1) → ℤ) (start target : Bool) :
    chainSum z start target =
      (z 0).natAbs * chainSum (fun i => z i.succ) (start ^^ decide (z 0 < 0)) target := by
  unfold chainSum
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.castSucc_zero, Fin.castSucc_succ, show Fin.last (n + 1) = (Fin.last n).succ from rfl]
  rw [Fintype.sum_eq_single start fun b hb => by simp [hb]]
  simp only [↓reduceIte, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by
    by_cases h0 : p 0 = (start ^^ decide (z 0 < 0)) <;> simp [h0]

private theorem chainSum_sub : ∀ {n : ℕ} (z : Fin n → ℤ) (start : Bool),
    (chainSum z start false : ℤ) - chainSum z start true =
      (if start then -1 else 1) * ∏ i : Fin n, z i
  | 0, _, start => by
    simp only [chainSum, Fin.prod_univ_zero, one_mul, mul_one]
    cases start <;> decide
  | n + 1, z, start => by
    rw [chainSum_succ, chainSum_succ, Nat.cast_mul, Nat.cast_mul, ← mul_sub,
      chainSum_sub (fun i => z i.succ), Fin.prod_univ_succ]
    have ha : ((z 0).natAbs : ℤ) = if z 0 < 0 then -z 0 else z 0 := by omega
    cases start <;> by_cases hz : z 0 < 0 <;> simp [hz, ha]

private theorem partitionFunction_signWireCSP_eq_sum_chainSum
    (wt : Rel → List Bool → ℤ) (F : CSP Rel ℕ) (target : Bool) :
    (signWireCSP F target).partitionFunction (signWireWeight wt) =
      ∑ σ : F.vars.toFinset → Bool,
        chainSum (fun i : Fin F.length => wt F[i].rel (F[i].scope.map fun v =>
          if h : v ∈ F.vars.toFinset then σ ⟨v, h⟩ else default)) false target := by
  rw [partitionFunction]
  simp only [chainSum]
  rw [← Fintype.sum_prod_type', ← (signWireAssignEquiv F target).sum_comp]
  refine Finset.sum_congr rfl fun τ _ => ?_
  set τe : ℕ → Bool := fun v =>
    if h : v ∈ (signWireCSP F target).vars.toFinset then τ ⟨v, h⟩ else default
  have hodd {i : ℕ} (hi : i < F.length + 1) :
      τe (2 * i + 1) = (signWireAssignEquiv F target τ).2 ⟨i, hi⟩ :=
    dite_eq_left (List.mem_toFinset.mpr (mem_vars_signWireCSP.mpr (Or.inr ⟨i, hi, rfl⟩)))
  have heven {v : ℕ} (hv : v ∈ F.vars) :
      τe (2 * v) = (signWireAssignEquiv F target τ).1 ⟨v, List.mem_toFinset.mpr hv⟩ :=
    dite_eq_left (List.mem_toFinset.mpr (mem_vars_signWireCSP.mpr (Or.inl ⟨v, hv, rfl⟩)))
  simp only [weight, signWireCSP, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
    List.map_nil, List.prod_nil, mul_one, signWireWeight,
    show τe 1 = _ from hodd (Nat.succ_pos _), hodd (Nat.lt_succ_self _), ← Fin.prod_ofFn]
  congr 3
  refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
  have hiF : i < F.length := by simpa using hi₁
  have hscope : F[i].scope.map (fun x => τe (2 * x)) = F[i].scope.map (fun v =>
      if h : v ∈ F.vars.toFinset then (signWireAssignEquiv F target τ).1 ⟨v, h⟩ else default) :=
    List.map_congr_left fun v hv => by
      have hvF : v ∈ F.vars := List.mem_flatMap.mpr ⟨F[i], List.getElem_mem hiF, hv⟩
      simp [heven hvF, hvF]
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_ofFn,
    List.map_cons, List.map_map, Function.comp_def, Fin.getElem_fin,
    hodd (Nat.lt_succ_of_lt hiF), hodd (Nat.succ_lt_succ hiF), hscope]
  rfl

/-- **Exact sign-parity splitting of an integer CSP partition function**: subtracting the odd
sign-wire channel from the even sign-wire channel in `ℤ` recovers `F.partitionFunction wt`. -/
theorem partitionFunction_eq_signWire_sub (wt : Rel → List Bool → ℤ) (F : CSP Rel ℕ) :
    F.partitionFunction wt =
      (((signWireCSP F false).partitionFunction (signWireWeight wt) : ℕ) : ℤ) -
        (((signWireCSP F true).partitionFunction (signWireWeight wt) : ℕ) : ℤ) := by
  simp only [partitionFunction_signWireCSP_eq_sum_chainSum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [chainSum_sub]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ← Fin.prod_ofFn, weight]
  exact congrArg List.prod <| List.ext_getElem (by simp) fun _ _ _ => by simp

/-- Every constraint of `signWireCSP F target` has scope length between `1` and `k + 2` whenever
every constraint of `F` has scope length at most `k`. -/
theorem scope_length_signWireCSP {F : CSP Rel ℕ} {k : ℕ} (hk : ∀ c ∈ F, c.scope.length ≤ k)
    (target : Bool) :
    ∀ c ∈ signWireCSP F target, 1 ≤ c.scope.length ∧ c.scope.length ≤ k + 2 := by
  intro c hc
  simp only [signWireCSP, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false, Prod.exists, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hc
  rcases hc with rfl | ⟨c₀, _, ⟨hi, hget⟩, rfl⟩ | rfl
  · simp
  · have := hk c₀ (hget ▸ List.getElem_mem hi)
    simp only [List.length_cons, List.length_map]
    omega
  · simp

/-- The compiled sign-wire instance has exactly `F.vars.length + 2 * F.length + 2` variable
occurrences. -/
theorem length_vars_signWireCSP (F : CSP Rel ℕ) (target : Bool) :
    (signWireCSP F target).vars.length = F.vars.length + 2 * F.length + 2 := by
  simp only [signWireCSP, vars, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    List.flatMap_nil, List.append_nil, List.length_append, List.length_flatMap,
    List.length_cons, List.length_nil, List.length_map]
  have hmap : (F.zipIdx.map fun p => p.1.scope.length + 1 + 1) =
      F.map fun c => c.scope.length + 2 :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [hmap, List.sum_map_add, List.map_const', List.sum_replicate]
  simp only [smul_eq_mul]
  omega

/-- Any local bit-length bound `B ≥ 1` on the magnitudes of `wt` transfers to every constraint of
`signWireCSP F target`. -/
theorem size_signWireWeight_le {wt : Rel → List Bool → ℤ} {F : CSP Rel ℕ} {B : ℕ}
    (hB1 : 1 ≤ B)
    (hwt : ∀ c ∈ F, ∀ w : List Bool, w.length = c.scope.length → (wt c.rel w).natAbs.size ≤ B)
    (target : Bool) :
    ∀ c ∈ signWireCSP F target, ∀ w : List Bool, w.length = c.scope.length →
      (signWireWeight wt c.rel w).size ≤ B := by
  intro c hc w hw
  simp only [signWireCSP, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false, Prod.exists, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hc
  rcases hc with rfl | ⟨c₀, _, ⟨hi, hget⟩, rfl⟩ | rfl
  · rcases w with _ | ⟨_, _ | _⟩ <;> simp_all [signWireWeight, apply_ite Nat.size]
    grind
  · rcases w with _ | ⟨_, _ | ⟨_, u⟩⟩ <;> simp_all [signWireWeight, apply_ite Nat.size]
    split_ifs <;> simp [hwt c₀ (hget ▸ List.getElem_mem hi) u hw]
  · rcases w with _ | ⟨_, _ | _⟩ <;> simp_all [signWireWeight, apply_ite Nat.size]
    grind

/-- Checked boundary witnesses: cancellation to a negative total (`2 - 6 = -4`), zero-factor
annihilation in both channels, and the empty instance (`1 - 0 = 1`). -/
private example :
    let wt : Bool → List Bool → ℤ := fun r w =>
      match r, w with
      | false, [false] => -3
      | false, [true] => 2
      | true, [false] => 2
      | true, [true] => 1
      | _, _ => 0
    let F : CSP Bool ℕ := [⟨false, [0]⟩, ⟨true, [0]⟩]
    let Z : CSP Bool ℕ := [⟨false, [0]⟩, ⟨true, [0, 0]⟩]
    (signWireCSP F false).partitionFunction (signWireWeight wt) = 2 ∧
      (signWireCSP F true).partitionFunction (signWireWeight wt) = 6 ∧
      F.partitionFunction wt = -4 ∧
      (signWireCSP Z false).partitionFunction (signWireWeight wt) = 0 ∧
      (signWireCSP Z true).partitionFunction (signWireWeight wt) = 0 ∧
      (signWireCSP ([] : CSP Bool ℕ) false).partitionFunction (signWireWeight wt) = 1 ∧
      (signWireCSP ([] : CSP Bool ℕ) true).partitionFunction (signWireWeight wt) = 0 := by
  decide

end Cslib.Logic.PL.CSP
