/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Palindrome
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Basic
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Tactic.SumRing

/-!
# Noncommutative interval decomposition and `{0, ±1}` permanent/determinant projections

Unconditional algebraic and combinatorial ingredients for exponential noncommutative arithmetic
circuit lower bounds, following Hrubeš, Wigderson, and Yehudayoff
[HrubesWigdersonYehudayoff2010] and Nisan [Nisan1991NonCommutative]:

1. **Homogeneous degree-`d` word-coefficient tensors (`noncommWordTensor`)** and **balanced
   contiguous intervals (`BalancedInterval d`)**: for `d ≥ 3`, every interval `[start, stop)` has
   length `d / 3 < stop - start ≤ 2 * d / 3`, and for every `d ≥ 6` (as well as `d = 4`, hence all
   even `d ≥ 4`), `Fintype.card (BalancedInterval d) ≤ d ^ 2 / 4`.
2. **HWY noncommutative interval flattening decomposition
   (`exists_interval_decomposition_of_circuit`)**: over any commutative semiring `K`, if
   `c : Circuit (arithSignature K) q 1` has `c.program.cost ArithOp.mulCost` multiplication gates
   (with arbitrary additions and scalar constants free, and unrestricted intermediate degrees),
   then for every `d ≥ 3` the degree-`d` word-coefficient tensor of `c.noncommPolynomial 0`
   decomposes as an ordinary sum over `I : BalancedInterval d` of tensors `T I`, each of
   flattening rank at most `c.program.cost ArithOp.mulCost` across `I.mem | ¬ I.mem`.
3. **Antipodal wire factorization of `doubled` (`antisymmRel_noncommWordTensor_doubled`)**: the
   degree-`2m` word-coefficient tensor of Nisan's double-repeat polynomial `doubled K (Fin q) m`
   (`∑_{u ∈ [q]^m} u · u`) is restriction-equivalent (`AntisymmRel (· ≤ ·)`) to the product of `m`
   wires `wire K q r (r + m)` pairing position `r` with `r + m`.
4. **Characteristic-free `1 : 1` `{0, 1, -1}` block projections from `noncommPermanent` and
   `cayleyDeterminant`**: over every commutative semiring (respectively commutative ring) `K`—of
   arbitrary characteristic, including `char K = 2`—and every `2 * m ≤ N`, `doubled K (Fin 2) m`
   is obtained from `noncommPermanent K N` by a `{0, 1, X₀, X₁}` entry substitution (costing at
   most `2` extra gates via `Circuit.comp`) and from `cayleyDeterminant K N` by a
   `{0, 1, ±X₀, ±X₁}` entry substitution (costing at most `5` extra gates via `Circuit.comp`).

## Main definitions

* `Cslib.Circuits.Arithmetic.noncommWordTensor`: degree-`d` word-coefficient `PartyTensor` of an
  element of `FreeAlgebra K (Fin q)`.
* `Cslib.Circuits.Arithmetic.BalancedInterval`: contiguous balanced subintervals `[start, stop)`
  with `d / 3 < stop - start ≤ 2 * d / 3`.
* `Cslib.Circuits.Arithmetic.permWord`: the word of a permutation, a tuple of `n` variables.
* `Cslib.Circuits.Arithmetic.noncommPermanent`, `Cslib.Circuits.Arithmetic.cayleyDeterminant`:
  ordered row-by-row noncommutative permanent and Cayley determinant in
  `FreeAlgebra K (Fin (N * N))`.

## Main results

* `Cslib.Circuits.Arithmetic.BalancedInterval.card_balancedInterval_le`:
  `#(BalancedInterval d) ≤ d ^ 2 / 4` for `d = 4` and all `d ≥ 6`.
* `Cslib.Circuits.Arithmetic.exists_interval_decomposition_of_circuit`: unconditional HWY
  multiplication-gate interval decomposition.
* `Cslib.Circuits.Arithmetic.antisymmRel_noncommWordTensor_doubled`: equivalence between
  `noncommWordTensor K (doubled K (Fin q) m) (2 * m)` and `m` antipodal `q`-state wires.
* `Cslib.Circuits.Arithmetic.lift_permProjEntry_noncommPermanent`,
  `Cslib.Circuits.Arithmetic.lift_detProjEntry_cayleyDeterminant`,
  `Cslib.Circuits.Arithmetic.exists_doubled_circuit_of_noncommPermanent`,
  `Cslib.Circuits.Arithmetic.exists_doubled_circuit_of_cayleyDeterminant`: exact projections and
  circuit reductions to `doubled K (Fin 2) m`.

## References

* [P. Hrubeš, A. Wigderson, A. Yehudayoff, *Non-commutative Circuits and the Sum-of-Squares
  Problem*][HrubesWigdersonYehudayoff2010]
* [N. Nisan, *Lower Bounds for Non-Commutative Computation*][Nisan1991NonCommutative]
-/

public section

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra Finset

/-! ### Homogeneous degree-`d` word-coefficient tensors -/

/-- Homogeneous degree-`d` word-coefficient tensor of a noncommutative polynomial
`g : FreeAlgebra K (Fin q)`: a `d`-party tensor whose `j`-th leg has index set `Fin q` and whose
entry at `w : Fin d → Fin q` is the coefficient of the word `FreeMonoid.ofFn w` in `g`. -/
@[implicit_reducible, expose] noncomputable def noncommWordTensor (K : Type) [CommSemiring K]
    {q : ℕ} (g : FreeAlgebra K (Fin q)) (d : ℕ) : PartyTensor K (Fin d) where
  Index _ := Fin q
  entry w := coeff (FreeMonoid.ofFn w) g

@[simp]
theorem noncommWordTensor_index (K : Type) [CommSemiring K] {q : ℕ}
    (g : FreeAlgebra K (Fin q)) (d : ℕ) (j : Fin d) :
    (noncommWordTensor K g d).Index j = Fin q := rfl

@[simp]
theorem noncommWordTensor_entry (K : Type) [CommSemiring K] {q : ℕ}
    (g : FreeAlgebra K (Fin q)) (d : ℕ) (w : Fin d → Fin q) :
    (noncommWordTensor K g d).entry w = coeff (FreeMonoid.ofFn w) g := rfl

/-! ### Balanced contiguous intervals `[start, stop)` -/

/-- A balanced contiguous subinterval `[start, stop)` of `{0, …, d - 1}` of length
`d / 3 < stop - start ≤ 2 * d / 3`. -/
@[ext]
structure BalancedInterval (d : ℕ) where
  /-- Inclusive start position. -/
  start : ℕ
  /-- Exclusive stop position. -/
  stop : ℕ
  /-- `stop` lies within `0, …, d`. -/
  stop_le : stop ≤ d
  /-- Strict lower bound `d / 3 < stop - start`. -/
  lt_len : d / 3 < stop - start
  /-- Upper bound `stop - start ≤ 2 * d / 3`. -/
  len_le : stop - start ≤ 2 * d / 3
  deriving DecidableEq

namespace BalancedInterval

/-- Membership predicate `start ≤ j < stop` on `Fin d`. -/
abbrev mem {d : ℕ} (I : BalancedInterval d) (j : Fin d) : Prop :=
  I.start ≤ j.val ∧ j.val < I.stop

noncomputable instance instFintype (d : ℕ) : Fintype (BalancedInterval d) :=
  Fintype.ofInjective
    (fun I : BalancedInterval d =>
      ((⟨I.start, by have := I.stop_le; have := I.lt_len; omega⟩ : Fin (d + 1)),
       (⟨I.stop, by have := I.stop_le; omega⟩ : Fin (d + 1))))
    fun I₁ I₂ h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact BalancedInterval.ext (Fin.mk.inj h1) (Fin.mk.inj h2)

private def pairFinset (d : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc (d / 3) (2 * d / 3)).biUnion fun k =>
    (range (d + 1 - k)).map ⟨fun a => (a, k), fun _ _ h => (Prod.mk.inj h).1⟩

private theorem pairFinset_bounds {d : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairFinset d) :
    p.1 + p.2 ≤ d ∧ d / 3 < p.2 ∧ p.2 ≤ 2 * d / 3 := by
  obtain ⟨k, hk, ha⟩ := mem_biUnion.1 hp
  obtain ⟨a, ha', heq⟩ := mem_map.1 ha
  have hk' := mem_Ioc.1 hk
  have ha'' := mem_range.1 ha'
  have h1 : a = p.1 := congrArg Prod.fst heq
  have h2 : k = p.2 := congrArg Prod.snd heq
  omega

private def equivPairFinset (d : ℕ) : BalancedInterval d ≃ pairFinset d where
  toFun I := ⟨(I.start, I.stop - I.start), mem_biUnion.2
    ⟨I.stop - I.start, mem_Ioc.2 ⟨I.lt_len, I.len_le⟩,
      mem_map.2 ⟨I.start, mem_range.2 (by have := I.stop_le; have := I.lt_len; omega), rfl⟩⟩⟩
  invFun p :=
    let h := pairFinset_bounds p.property
    ⟨p.val.1, p.val.1 + p.val.2, h.1, by omega, by omega⟩
  left_inv I := by
    ext
    · rfl
    · dsimp only
      have := I.lt_len
      omega
  right_inv p := Subtype.ext (Prod.ext rfl (Nat.add_sub_cancel_left _ _))

/-- For `d ≥ 3`, `[0, 2 * d / 3)` is a balanced interval, so `BalancedInterval d` is nonempty. -/
theorem nonempty_of_three_le {d : ℕ} (hd : 3 ≤ d) : Nonempty (BalancedInterval d) :=
  ⟨⟨0, 2 * d / 3, by omega, by omega, by omega⟩⟩

/-- Exact cardinality formula `#(BalancedInterval d) = ∑_{d/3 < k ≤ 2d/3} (d + 1 - k)`. -/
theorem card_eq_sum (d : ℕ) :
    Fintype.card (BalancedInterval d) = ∑ k ∈ Ioc (d / 3) (2 * d / 3), (d + 1 - k) := by
  rw [Fintype.card_congr (equivPairFinset d), Fintype.card_coe, pairFinset, card_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [card_map, card_range]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.2 fun p hp₁ hp₂ => ?_
    obtain ⟨_, _, heq₁⟩ := mem_map.1 hp₁
    obtain ⟨_, _, heq₂⟩ := mem_map.1 hp₂
    exact hne ((congrArg Prod.snd heq₁).trans (congrArg Prod.snd heq₂).symm)

private theorem two_mul_sum_Ioc_int (d a b : ℕ) (hab : a ≤ b) :
    (2 : ℤ) * (∑ k ∈ Ioc a b, ((d : ℤ) + 1 - (k : ℤ))) =
      ((b : ℤ) - (a : ℤ)) * (2 * (d : ℤ) + 1 - (a : ℤ) - (b : ℤ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIoc : Ioc a (m + 1) = insert (m + 1) (Ioc a m) := by
      ext x
      simp only [mem_Ioc, mem_insert]
      omega
    have hnot : m + 1 ∉ Ioc a m := by
      simp only [mem_Ioc]
      omega
    rw [hIoc, sum_insert hnot, mul_add, ih]
    push_cast
    ring

private theorem four_mul_balancedSum_le_int {d : ℕ} (hd : d = 4 ∨ 6 ≤ d) :
    2 * (((2 * d / 3 : ℕ) : ℤ) - ((d / 3 : ℕ) : ℤ)) *
      (2 * (d : ℤ) + 1 - ((d / 3 : ℕ) : ℤ) - ((2 * d / 3 : ℕ) : ℤ)) ≤ (d : ℤ) ^ 2 := by
  rcases hd with rfl | hd6
  · norm_num
  · set q : ℕ := d / 6
    set r : ℕ := d % 6
    have hd_eq : d = 6 * q + r := (Nat.div_add_mod d 6).symm
    have hr : r < 6 := Nat.mod_lt d (by decide)
    have hq1 : 1 ≤ q := by omega
    have hmod6 (a b : ℕ) (ha : d / 3 = a) (hb : 2 * d / 3 = b)
        (hpoly : 2 * ((b : ℤ) - a) * (2 * (6 * (q : ℤ) + r) + 1 - a - b) ≤
          (6 * (q : ℤ) + r) ^ 2) :
        2 * (((2 * d / 3 : ℕ) : ℤ) - ((d / 3 : ℕ) : ℤ)) *
          (2 * (d : ℤ) + 1 - ((d / 3 : ℕ) : ℤ) - ((2 * d / 3 : ℕ) : ℤ)) ≤ (d : ℤ) ^ 2 := by
      rw [ha, hb, hd_eq]
      push_cast
      exact hpoly
    interval_cases r
    · exact hmod6 (2 * q) (4 * q) (by omega) (by omega) (by push_cast; nlinarith)
    · exact hmod6 (2 * q) (4 * q) (by omega) (by omega) (by push_cast; nlinarith)
    · exact hmod6 (2 * q) (4 * q + 1) (by omega) (by omega) (by push_cast; nlinarith)
    · exact hmod6 (2 * q + 1) (4 * q + 2) (by omega) (by omega) (by push_cast; nlinarith)
    · exact hmod6 (2 * q + 1) (4 * q + 2) (by omega) (by omega) (by push_cast; nlinarith)
    · exact hmod6 (2 * q + 1) (4 * q + 3) (by omega) (by omega) (by push_cast; nlinarith)

/-- **Interval count bound**: for `d = 4` and all `d ≥ 6` (in particular for all even `d ≥ 4`),
there are at most `d ^ 2 / 4` balanced contiguous intervals. -/
theorem card_balancedInterval_le {d : ℕ} (hd : d = 4 ∨ 6 ≤ d) :
    Fintype.card (BalancedInterval d) ≤ d ^ 2 / 4 := by
  rw [card_eq_sum]
  refine Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.2 ?_
  have hab : d / 3 ≤ 2 * d / 3 := by omega
  have hcast :
      ((∑ k ∈ Ioc (d / 3) (2 * d / 3), (d + 1 - k) : ℕ) : ℤ) =
        ∑ k ∈ Ioc (d / 3) (2 * d / 3), ((d : ℤ) + 1 - (k : ℤ)) := by
    push_cast
    refine sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d + 1 := by
      have := (mem_Ioc.1 hk).2
      omega
    exact Int.ofNat_sub hk_le
  have hfour :
      (4 : ℤ) * ((∑ k ∈ Ioc (d / 3) (2 * d / 3), (d + 1 - k) : ℕ) : ℤ) =
        2 * (((2 * d / 3 : ℕ) : ℤ) - ((d / 3 : ℕ) : ℤ)) *
          (2 * (d : ℤ) + 1 - ((d / 3 : ℕ) : ℤ) - ((2 * d / 3 : ℕ) : ℤ)) := by
    rw [hcast, show (4 : ℤ) * ∑ k ∈ Ioc (d / 3) (2 * d / 3), ((d : ℤ) + 1 - k) =
      2 * (2 * ∑ k ∈ Ioc (d / 3) (2 * d / 3), ((d : ℤ) + 1 - k)) by ring,
      two_mul_sum_Ioc_int d (d / 3) (2 * d / 3) hab]
    ring
  have hint :
      (4 : ℤ) * ((∑ k ∈ Ioc (d / 3) (2 * d / 3), (d + 1 - k) : ℕ) : ℤ) ≤ (d : ℤ) ^ 2 := by
    rw [hfour]
    exact four_mul_balancedSum_le_int hd
  exact_mod_cast (by linarith :
    ((∑ k ∈ Ioc (d / 3) (2 * d / 3), (d + 1 - k) : ℕ) : ℤ) * 4 ≤ (d : ℤ) ^ 2)

end BalancedInterval

/-! ### Unconditional HWY noncommutative interval flattening decomposition -/

section HWYDecomposition

variable {K : Type} [CommSemiring K] {q : ℕ}

private noncomputable def tracePoly (c : Circuit (arithSignature K) q 1)
    (w : Wire q c.size) : FreeAlgebra K (Fin q) :=
  c.program.trace (arithInterpretationWith K (algebraMap K _)) (ι K) w

private def mulGateSet (c : Circuit (arithSignature K) q 1) : Finset (Fin c.size) :=
  univ.filter fun g => (c.program.lines g).op.mulCost = 1

omit [CommSemiring K] in
private theorem card_mulGateSet (c : Circuit (arithSignature K) q 1) :
    #(mulGateSet c) = c.program.cost ArithOp.mulCost := by
  rw [Program.cost_eq_sum, mulGateSet, card_filter]
  refine sum_congr rfl fun g _ => ?_
  cases (c.program.lines g).op <;> rfl

private theorem coeff_ofList_const_eq_zero {a : K} {v : List (Fin q)} (hv : 1 ≤ v.length) :
    coeff (FreeMonoid.ofList v) (algebraMap K (FreeAlgebra K (Fin q)) a) = 0 := by
  rw [coeff_algebraMap]
  refine Finsupp.single_eq_of_ne' fun h => ?_
  have hlen := congrArg (fun x => x.toList.length) h
  simp only [FreeMonoid.toList_one, List.length_nil] at hlen
  omega

private theorem tracePoly_gate_add {c : Circuit (arithSignature K) q 1} {g : Fin c.size}
    {wires : Fin 2 → Wire q c.size} (hl : c.program.lines g = ⟨.add, wires⟩) :
    tracePoly c (.gate g) = tracePoly c (wires 0) + tracePoly c (wires 1) := by
  rw [tracePoly, c.program.trace_gate, hl]
  rfl

/-- For every wire `w` and degree `m ≥ 2`, expanding additions while stopping at multiplication
gates expresses the degree-`m` coefficients of `tracePoly c w` as a `ℕ`-linear combination of
the degree-`m` coefficients at multiplication gates `g ∈ mulGateSet c`. -/
private theorem exists_mulGate_linear_comb (c : Circuit (arithSignature K) q 1)
    (w : Wire q c.size) :
    ∃ coeffGate : Fin c.size → ℕ,
      ∀ (v : List (Fin q)), 2 ≤ v.length →
        coeff (FreeMonoid.ofList v) (tracePoly c w) =
          ∑ g ∈ mulGateSet c,
            (coeffGate g : K) * coeff (FreeMonoid.ofList v) (tracePoly c (.gate g)) := by
  refine c.program.wire_induction
    (P := fun w =>
      ∃ coeffGate : Fin c.size → ℕ,
        ∀ (v : List (Fin q)), 2 ≤ v.length →
          coeff (FreeMonoid.ofList v) (tracePoly c w) =
            ∑ g ∈ mulGateSet c,
              (coeffGate g : K) * coeff (FreeMonoid.ofList v) (tracePoly c (.gate g)))
    (fun i => ⟨fun _ => 0, fun v hv => ?_⟩) (fun g ih => ?_) w
  · simp only [Nat.cast_zero, zero_mul, sum_const_zero, tracePoly, Program.trace_input, coeff_ι]
    refine Finsupp.single_eq_of_ne' fun h => ?_
    have hlen := congrArg (fun x => x.toList.length) h
    simp only [FreeMonoid.toList_of, List.length_singleton] at hlen
    omega
  · rcases hl : c.program.lines g with ⟨op, wires⟩
    rw [hl] at ih
    cases op with
    | const a =>
      refine ⟨fun _ => 0, fun v hv => ?_⟩
      have hgate : tracePoly c (.gate g) = algebraMap K _ a := by
        rw [tracePoly, c.program.trace_gate, hl]
        rfl
      simp only [hgate, Nat.cast_zero, zero_mul, sum_const_zero]
      exact coeff_ofList_const_eq_zero (by omega)
    | add =>
      obtain ⟨c₀, hc₀⟩ := ih 0
      obtain ⟨c₁, hc₁⟩ := ih 1
      refine ⟨fun u => c₀ u + c₁ u, fun v hv => ?_⟩
      sum_ring [tracePoly_gate_add hl, map_add, hc₀ v hv, hc₁ v hv, Nat.cast_add]
    | mul =>
      refine ⟨fun u => if u = g then 1 else 0, fun v _ => ?_⟩
      have hmem : g ∈ mulGateSet c := by
        rw [mulGateSet, mem_filter]
        exact ⟨mem_univ g, by rw [hl]; rfl⟩
      rw [sum_eq_single g]
      · simp
      · intro u _ hug
        simp [hug]
      · intro hg
        exact absurd hmem hg

/-- If `d ≥ 2` and `c.noncommPolynomial 0` has a nonzero coefficient at a word of length `d`, then
`c` has at least one multiplication gate (`1 ≤ c.program.cost ArithOp.mulCost`). -/
theorem one_le_cost_mulCost_of_coeff_ne_zero {d : ℕ} (hd : 2 ≤ d)
    (c : Circuit (arithSignature K) q 1) {w : Fin d → Fin q}
    (hne : coeff (FreeMonoid.ofFn w) (c.noncommPolynomial 0) ≠ 0) :
    1 ≤ c.program.cost ArithOp.mulCost := by
  obtain ⟨cg, hcg⟩ := exists_mulGate_linear_comb c (c.outputs 0)
  have heq := hcg (List.ofFn w) (by simp [hd])
  have hout : coeff (FreeMonoid.ofList (List.ofFn w)) (tracePoly c (c.outputs 0)) =
      coeff (FreeMonoid.ofFn w) (c.noncommPolynomial 0) := by
    rw [c.noncommPolynomial_eq_eval, FreeMonoid.ofFn, tracePoly]
    rfl
  rw [hout] at heq
  by_contra h0
  have hempty : mulGateSet c = ∅ := card_eq_zero.1 (by rw [card_mulGateSet]; omega)
  rw [hempty, sum_empty] at heq
  exact hne heq

/-- Subintervals `(a, b)` of `0 .. k` whose length `b - a` satisfies `d / 3 < b - a ≤ 2 * d / 3`. -/
private def localIntervals (d k : ℕ) : Finset (ℕ × ℕ) :=
  ((range (k + 1)) ×ˢ (range (k + 1))).filter fun p =>
    p.1 ≤ p.2 ∧ d / 3 < p.2 - p.1 ∧ p.2 - p.1 ≤ 2 * d / 3

private theorem hwy_mul_left_base {d k j : ℕ} (hd : 3 ≤ d) (hjk : j ≤ k)
    (hj_gt : d / 3 < j) (hj_hi : j ≤ 2 * d / 3)
    (c : Circuit (arithSignature K) q 1) (w₀ w₁ : Wire q c.size)
    {cg₀ : Fin c.size → ℕ}
    (hcg₀ : ∀ (v : List (Fin q)), 2 ≤ v.length →
      coeff (FreeMonoid.ofList v) (tracePoly c w₀) =
        ∑ g ∈ mulGateSet c,
          (cg₀ g : K) * coeff (FreeMonoid.ofList v) (tracePoly c (.gate g))) :
    ∃ env : Fin c.size → (ℕ × ℕ) → List (Fin q) → List (Fin q) → K,
      ∀ (v : List (Fin q)), v.length = k →
        coeff (FreeMonoid.ofList (v.take j)) (tracePoly c w₀) *
          coeff (FreeMonoid.ofList (v.drop j)) (tracePoly c w₁) =
        ∑ p ∈ localIntervals d k, ∑ g ∈ mulGateSet c,
          coeff (FreeMonoid.ofList ((v.drop p.1).take (p.2 - p.1))) (tracePoly c (.gate g)) *
            env g p (v.take p.1) (v.drop p.2) := by
  refine ⟨fun g p _ suf =>
    if p = (0, j) then (cg₀ g : K) * coeff (FreeMonoid.ofList suf) (tracePoly c w₁) else 0,
    fun v hv => ?_⟩
  have hj2 : 2 ≤ (v.take j).length := by
    rw [List.length_take, hv]
    omega
  have hmem : (0, j) ∈ localIntervals d k := by
    simp only [localIntervals, mem_filter, mem_product, mem_range]
    omega
  rw [hcg₀ (v.take j) hj2, sum_mul, sum_eq_single (0, j)]
  · simp only [↓reduceIte, List.drop_zero, Nat.sub_zero]
    refine sum_congr rfl fun g _ => ?_
    ring
  · intro p _ hp
    simp [hp]
  · intro hp
    exact absurd hmem hp

private theorem hwy_mul_left_rec {d k j : ℕ} (hjk : j ≤ k)
    (c : Circuit (arithSignature K) q 1) (w₀ w₁ : Wire q c.size)
    {eL : Fin c.size → (ℕ × ℕ) → List (Fin q) → List (Fin q) → K}
    (heL : ∀ (v : List (Fin q)), v.length = j →
      coeff (FreeMonoid.ofList v) (tracePoly c w₀) =
        ∑ p ∈ localIntervals d j, ∑ g ∈ mulGateSet c,
          coeff (FreeMonoid.ofList ((v.drop p.1).take (p.2 - p.1))) (tracePoly c (.gate g)) *
            eL g p (v.take p.1) (v.drop p.2)) :
    ∃ env : Fin c.size → (ℕ × ℕ) → List (Fin q) → List (Fin q) → K,
      ∀ (v : List (Fin q)), v.length = k →
        coeff (FreeMonoid.ofList (v.take j)) (tracePoly c w₀) *
          coeff (FreeMonoid.ofList (v.drop j)) (tracePoly c w₁) =
        ∑ p ∈ localIntervals d k, ∑ g ∈ mulGateSet c,
          coeff (FreeMonoid.ofList ((v.drop p.1).take (p.2 - p.1))) (tracePoly c (.gate g)) *
            env g p (v.take p.1) (v.drop p.2) := by
  refine ⟨fun g p pre suf =>
    if p.2 ≤ j then
      eL g p pre (suf.take (j - p.2)) *
        coeff (FreeMonoid.ofList (suf.drop (j - p.2))) (tracePoly c w₁)
    else 0, fun v hv => ?_⟩
  have hvj : (v.take j).length = j := by
    rw [List.length_take, hv]
    omega
  rw [heL (v.take j) hvj, sum_mul]
  have hsub : localIntervals d j ⊆ localIntervals d k := by
    intro p hp
    simp only [localIntervals, mem_filter, mem_product, mem_range] at hp ⊢
    omega
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun p hp => ?_
    simp only [localIntervals, mem_filter, mem_product, mem_range] at hp
    have hp2j : p.2 ≤ j := by omega
    rw [sum_mul]
    refine sum_congr rfl fun g _ => ?_
    have hmid : ((v.take j).drop p.1).take (p.2 - p.1) = (v.drop p.1).take (p.2 - p.1) := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have hpre : (v.take j).take p.1 = v.take p.1 := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hsuf1 : (v.take j).drop p.2 = (v.drop p.2).take (j - p.2) := List.drop_take
    have hsuf2 : (v.drop p.2).drop (j - p.2) = v.drop j := by
      rw [List.drop_drop, show p.2 + (j - p.2) = j by omega]
    simp only [hp2j, ↓reduceIte, hmid, hpre, hsuf1, hsuf2, mul_assoc]
  · intro p hp hpnot
    have hp2 : ¬ p.2 ≤ j := by
      intro hle
      apply hpnot
      simp only [localIntervals, mem_filter, mem_product, mem_range] at hp ⊢
      omega
    simp [hp2]

private theorem hwy_mul_right_base {d k j : ℕ} (hd : 3 ≤ d) (hjk : j ≤ k)
    (hkj_gt : d / 3 < k - j) (hkj_hi : k - j ≤ 2 * d / 3)
    (c : Circuit (arithSignature K) q 1) (w₀ w₁ : Wire q c.size)
    {cg₁ : Fin c.size → ℕ}
    (hcg₁ : ∀ (v : List (Fin q)), 2 ≤ v.length →
      coeff (FreeMonoid.ofList v) (tracePoly c w₁) =
        ∑ g ∈ mulGateSet c,
          (cg₁ g : K) * coeff (FreeMonoid.ofList v) (tracePoly c (.gate g))) :
    ∃ env : Fin c.size → (ℕ × ℕ) → List (Fin q) → List (Fin q) → K,
      ∀ (v : List (Fin q)), v.length = k →
        coeff (FreeMonoid.ofList (v.take j)) (tracePoly c w₀) *
          coeff (FreeMonoid.ofList (v.drop j)) (tracePoly c w₁) =
        ∑ p ∈ localIntervals d k, ∑ g ∈ mulGateSet c,
          coeff (FreeMonoid.ofList ((v.drop p.1).take (p.2 - p.1))) (tracePoly c (.gate g)) *
            env g p (v.take p.1) (v.drop p.2) := by
  refine ⟨fun g p pre _ =>
    if p = (j, k) then coeff (FreeMonoid.ofList pre) (tracePoly c w₀) * (cg₁ g : K) else 0,
    fun v hv => ?_⟩
  have hkj2 : 2 ≤ (v.drop j).length := by
    rw [List.length_drop, hv]
    omega
  have hmem : (j, k) ∈ localIntervals d k := by
    simp only [localIntervals, mem_filter, mem_product, mem_range]
    omega
  rw [hcg₁ (v.drop j) hkj2, mul_sum, sum_eq_single (j, k)]
  · simp only [↓reduceIte]
    have htake : (v.drop j).take (k - j) = v.drop j := by
      rw [List.take_of_length_le (by rw [List.length_drop, hv])]
    rw [htake]
    refine sum_congr rfl fun g _ => ?_
    ring
  · intro p _ hp
    simp [hp]
  · intro hp
    exact absurd hmem hp

private theorem hwy_mul_right_rec {d k j : ℕ} (hjk : j ≤ k)
    (c : Circuit (arithSignature K) q 1) (w₀ w₁ : Wire q c.size)
    {eR : Fin c.size → (ℕ × ℕ) → List (Fin q) → List (Fin q) → K}
    (heR : ∀ (v : List (Fin q)), v.length = k - j →
      coeff (FreeMonoid.ofList v) (tracePoly c w₁) =
        ∑ p ∈ localIntervals d (k - j), ∑ g ∈ mulGateSet c,
          coeff (FreeMonoid.ofList ((v.drop p.1).take (p.2 - p.1))) (tracePoly c (.gate g)) *
            eR g p (v.take p.1) (v.drop p.2)) :
    ∃ env : Fin c.size → (ℕ × ℕ) → List (Fin q) → List (Fin q) → K,
      ∀ (v : List (Fin q)), v.length = k →
        coeff (FreeMonoid.ofList (v.take j)) (tracePoly c w₀) *
          coeff (FreeMonoid.ofList (v.drop j)) (tracePoly c w₁) =
        ∑ p ∈ localIntervals d k, ∑ g ∈ mulGateSet c,
          coeff (FreeMonoid.ofList ((v.drop p.1).take (p.2 - p.1))) (tracePoly c (.gate g)) *
            env g p (v.take p.1) (v.drop p.2) := by
  refine ⟨fun g p pre suf =>
    if j ≤ p.1 then
      coeff (FreeMonoid.ofList (pre.take j)) (tracePoly c w₀) *
        eR g (p.1 - j, p.2 - j) (pre.drop j) suf
    else 0, fun v hv => ?_⟩
  have hvkj : (v.drop j).length = k - j := by rw [List.length_drop, hv]
  rw [heR (v.drop j) hvkj, mul_sum]
  let shift : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun q => (j + q.1, j + q.2), fun q₁ q₂ h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (by omega) (by omega)⟩
  have hshift (q : ℕ × ℕ) : shift q = (j + q.1, j + q.2) := rfl
  have himg : (localIntervals d (k - j)).map shift ⊆ localIntervals d k := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
    rw [hshift]
    simp only [localIntervals, mem_filter, mem_product, mem_range] at hq ⊢
    omega
  symm
  rw [← sum_subset himg]
  · rw [sum_map]
    refine sum_congr rfl fun q hq => ?_
    simp only [localIntervals, mem_filter, mem_product, mem_range] at hq
    rw [hshift]
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    have hmid : ((v.drop j).drop q.1).take (q.2 - q.1) =
        (v.drop (j + q.1)).take (j + q.2 - (j + q.1)) := by
      rw [List.drop_drop, show j + q.2 - (j + q.1) = q.2 - q.1 by omega]
    have hpre1 : (v.take (j + q.1)).take j = v.take j := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hpre2 : (v.take (j + q.1)).drop j = (v.drop j).take q.1 := by
      rw [List.drop_take, show j + q.1 - j = q.1 by omega]
    have hsuf : (v.drop j).drop q.2 = v.drop (j + q.2) := List.drop_drop
    rw [hmid, hpre1, hpre2, hsuf]
    ring
  · intro p hp hpnot
    have hjp : ¬ j ≤ p.1 := by
      intro hle
      apply hpnot
      refine mem_map.2 ⟨(p.1 - j, p.2 - j), ?_, ?_⟩
      · simp only [localIntervals, mem_filter, mem_product, mem_range] at hp ⊢
        omega
      · simp only [localIntervals, mem_filter, mem_product, mem_range] at hp
        rw [hshift]
        exact Prod.ext (by omega) (by omega)
    simp [hjp]

private theorem hwy_wire_decomp_mul {d k : ℕ} (hd : 3 ≤ d) (hk : 2 * d / 3 < k) (hkd : k ≤ d)
    (c : Circuit (arithSignature K) q 1) {g₀ : Fin c.size} {wires : Fin 2 → Wire q c.size}
    (hl : c.program.lines g₀ = ⟨.mul, wires⟩)
    (ih : ∀ i : Fin 2, ∀ k' : ℕ, 2 * d / 3 < k' → k' ≤ d →
      ∃ env : Fin c.size → (ℕ × ℕ) → List (Fin q) → List (Fin q) → K,
        ∀ (v : List (Fin q)), v.length = k' →
          coeff (FreeMonoid.ofList v) (tracePoly c (wires i)) =
            ∑ p ∈ localIntervals d k', ∑ g ∈ mulGateSet c,
              coeff (FreeMonoid.ofList ((v.drop p.1).take (p.2 - p.1))) (tracePoly c (.gate g)) *
                env g p (v.take p.1) (v.drop p.2)) :
    ∃ env : Fin c.size → (ℕ × ℕ) → List (Fin q) → List (Fin q) → K,
      ∀ (v : List (Fin q)), v.length = k →
        coeff (FreeMonoid.ofList v) (tracePoly c (.gate g₀)) =
          ∑ p ∈ localIntervals d k, ∑ g ∈ mulGateSet c,
            coeff (FreeMonoid.ofList ((v.drop p.1).take (p.2 - p.1))) (tracePoly c (.gate g)) *
              env g p (v.take p.1) (v.drop p.2) := by
  obtain ⟨cg₀, hcg₀⟩ := exists_mulGate_linear_comb c (wires 0)
  obtain ⟨cg₁, hcg₁⟩ := exists_mulGate_linear_comb c (wires 1)
  have hterm : ∀ j : Fin (k + 1),
      ∃ env_j : Fin c.size → (ℕ × ℕ) → List (Fin q) → List (Fin q) → K,
        ∀ (v : List (Fin q)), v.length = k →
          coeff (FreeMonoid.ofList (v.take j.val)) (tracePoly c (wires 0)) *
            coeff (FreeMonoid.ofList (v.drop j.val)) (tracePoly c (wires 1)) =
          ∑ p ∈ localIntervals d k, ∑ g ∈ mulGateSet c,
            coeff (FreeMonoid.ofList ((v.drop p.1).take (p.2 - p.1))) (tracePoly c (.gate g)) *
              env_j g p (v.take p.1) (v.drop p.2) := by
    intro ⟨j, hj⟩
    have hjk : j ≤ k := Nat.lt_succ_iff.1 hj
    by_cases hcmp : k - j ≤ j
    · by_cases hj_hi : j ≤ 2 * d / 3
      · exact hwy_mul_left_base hd hjk (by omega) hj_hi c (wires 0) (wires 1) hcg₀
      · obtain ⟨eL, heL⟩ := ih 0 j (by omega) (hjk.trans hkd)
        exact hwy_mul_left_rec hjk c (wires 0) (wires 1) heL
    · by_cases hkj_hi : k - j ≤ 2 * d / 3
      · exact hwy_mul_right_base hd hjk (by omega) hkj_hi c (wires 0) (wires 1) hcg₁
      · obtain ⟨eR, heR⟩ := ih 1 (k - j) (by omega) (by omega)
        exact hwy_mul_right_rec hjk c (wires 0) (wires 1) heR
  choose env_j henv_j using hterm
  refine ⟨fun g p pre suf => ∑ j : Fin (k + 1), env_j j g p pre suf, fun v hv => ?_⟩
  have hgate : tracePoly c (.gate g₀) = tracePoly c (wires 0) * tracePoly c (wires 1) := by
    rw [tracePoly, c.program.trace_gate, hl]
    rfl
  rw [hgate, coeff_mul, FreeMonoid.toList_ofList, hv, ← Fin.sum_univ_eq_sum_range]
  sum_ring [henv_j _ v hv]

/-- Inductive HWY decomposition for every wire `w` and every degree `k` with `2 * d / 3 < k ≤ d`
(`d ≥ 3`): every length-`k` word coefficient of `tracePoly c w` splits into balanced middle slices
at multiplication gates `g ∈ mulGateSet c` times prefix/suffix environments. -/
private theorem hwy_wire_decomp {d : ℕ} (hd : 3 ≤ d) (c : Circuit (arithSignature K) q 1)
    (w : Wire q c.size) :
    ∀ k : ℕ, 2 * d / 3 < k → k ≤ d →
      ∃ env : Fin c.size → (ℕ × ℕ) → List (Fin q) → List (Fin q) → K,
        ∀ (v : List (Fin q)), v.length = k →
          coeff (FreeMonoid.ofList v) (tracePoly c w) =
            ∑ p ∈ localIntervals d k, ∑ g ∈ mulGateSet c,
              coeff (FreeMonoid.ofList ((v.drop p.1).take (p.2 - p.1))) (tracePoly c (.gate g)) *
                env g p (v.take p.1) (v.drop p.2) := by
  refine c.program.wire_induction
    (P := fun w =>
      ∀ k : ℕ, 2 * d / 3 < k → k ≤ d →
        ∃ env : Fin c.size → (ℕ × ℕ) → List (Fin q) → List (Fin q) → K,
          ∀ (v : List (Fin q)), v.length = k →
            coeff (FreeMonoid.ofList v) (tracePoly c w) =
              ∑ p ∈ localIntervals d k, ∑ g ∈ mulGateSet c,
                coeff (FreeMonoid.ofList ((v.drop p.1).take (p.2 - p.1))) (tracePoly c (.gate g)) *
                  env g p (v.take p.1) (v.drop p.2))
    (fun i k hk _ => ?_) (fun g₀ ih k hk hkd => ?_) w
  · refine ⟨fun _ _ _ _ => 0, fun v hv => ?_⟩
    simp only [mul_zero, sum_const_zero, tracePoly, Program.trace_input, coeff_ι]
    refine Finsupp.single_eq_of_ne' fun h => ?_
    have hlen := congrArg (fun x => x.toList.length) h
    simp only [FreeMonoid.toList_of, List.length_singleton] at hlen
    omega
  · rcases hl : c.program.lines g₀ with ⟨op, wires⟩
    rw [hl] at ih
    cases op with
    | const a =>
      refine ⟨fun _ _ _ _ => 0, fun v hv => ?_⟩
      have hgate : tracePoly c (.gate g₀) = algebraMap K _ a := by
        rw [tracePoly, c.program.trace_gate, hl]
        rfl
      simp only [hgate, mul_zero, sum_const_zero]
      exact coeff_ofList_const_eq_zero (by omega)
    | add =>
      obtain ⟨e₀, he₀⟩ := ih 0 k hk hkd
      obtain ⟨e₁, he₁⟩ := ih 1 k hk hkd
      refine ⟨fun g p pre suf => e₀ g p pre suf + e₁ g p pre suf, fun v hv => ?_⟩
      sum_ring [tracePoly_gate_add hl, map_add, he₀ v hv, he₁ v hv]
    | mul =>
      exact hwy_wire_decomp_mul hd hk hkd c hl ih

private def balancedToPair (d : ℕ) : BalancedInterval d ↪ ℕ × ℕ :=
  ⟨fun I => (I.start, I.stop), fun _ _ h =>
    BalancedInterval.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2⟩

private theorem map_balancedInterval_eq_localIntervals (d : ℕ) :
    (univ : Finset (BalancedInterval d)).map (balancedToPair d) = localIntervals d d := by
  ext p
  simp only [mem_map, mem_univ, true_and, localIntervals, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨I, rfl⟩
    change (I.start < d + 1 ∧ I.stop < d + 1) ∧ I.start ≤ I.stop ∧
      d / 3 < I.stop - I.start ∧ I.stop - I.start ≤ 2 * d / 3
    have h1 := I.stop_le
    have h2 := I.lt_len
    have h3 := I.len_le
    omega
  · rintro ⟨⟨h1, h2⟩, hle, hlt, hhi⟩
    exact ⟨⟨p.1, p.2, by omega, hlt, hhi⟩, rfl⟩

private theorem slice_ofFn_eq_of_eq_on_mem {d : ℕ} (I : BalancedInterval d)
    {w w' : Fin d → Fin q} (hw : ∀ j, I.mem j → w j = w' j) :
    ((List.ofFn w).drop I.start).take (I.stop - I.start) =
      ((List.ofFn w').drop I.start).take (I.stop - I.start) := by
  refine List.ext_getElem
    (by simp only [List.length_take, List.length_drop, List.length_ofFn]) fun t ht₁ _ => ?_
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  simp only [List.length_take, List.length_drop, List.length_ofFn] at ht₁
  have hle := I.stop_le
  exact hw ⟨I.start + t, by omega⟩ ⟨Nat.le_add_right _ _, by change I.start + t < I.stop; omega⟩

private theorem outside_ofFn_eq_of_eq_on_not_mem {d : ℕ} (I : BalancedInterval d)
    {w w' : Fin d → Fin q} (hw : ∀ j, ¬ I.mem j → w j = w' j) :
    (List.ofFn w).take I.start = (List.ofFn w').take I.start ∧
      (List.ofFn w).drop I.stop = (List.ofFn w').drop I.stop := by
  constructor
  · refine List.ext_getElem (by simp only [List.length_take, List.length_ofFn]) fun t ht₁ _ => ?_
    simp only [List.getElem_take, List.getElem_ofFn]
    simp only [List.length_take, List.length_ofFn] at ht₁
    exact hw ⟨t, by omega⟩ fun hmem => by
      change I.start ≤ t ∧ t < I.stop at hmem
      omega
  · refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn]) fun t ht₁ _ => ?_
    simp only [List.getElem_drop, List.getElem_ofFn]
    simp only [List.length_drop, List.length_ofFn] at ht₁
    exact hw ⟨I.stop + t, by omega⟩ fun hmem => by
      change I.start ≤ I.stop + t ∧ I.stop + t < I.stop at hmem
      omega

/-- **Unconditional Hrubeš–Wigderson–Yehudayoff interval decomposition**
([HrubesWigdersonYehudayoff2010], sharpened to count only multiplication gates): over any
commutative semiring `K`, for every `d ≥ 3` and every circuit `c : Circuit (arithSignature K) q 1`,
the homogeneous degree-`d` word-coefficient tensor of `c.noncommPolynomial 0` decomposes as an
ordinary sum over `I : BalancedInterval d` of tensors `T I`, each of flattening rank at most
`c.program.cost ArithOp.mulCost` across `I.mem | ¬ I.mem`. -/
theorem exists_interval_decomposition_of_circuit {d : ℕ} (hd : 3 ≤ d)
    (c : Circuit (arithSignature K) q 1) :
    ∃ T : BalancedInterval d → PartyTensor K (Fin d),
      (∀ I j, Fintype.card ((T I).Index j) = q) ∧
      (noncommWordTensor K (c.noncommPolynomial 0) d).CoveredBy T ∧
      ∀ I : BalancedInterval d,
        ∃ α β : Fin (c.program.cost ArithOp.mulCost) → (∀ j, (T I).Index j) → K,
          (∀ r w w', (∀ j, I.mem j → w j = w' j) → α r w = α r w') ∧
          (∀ r w w', (∀ j, ¬ I.mem j → w j = w' j) → β r w = β r w') ∧
          ∀ w, (T I).entry w = ∑ r, α r w * β r w := by
  classical
  obtain ⟨env, henv⟩ := hwy_wire_decomp hd c (c.outputs 0) d (by omega) le_rfl
  let M := mulGateSet c
  let eM : Fin (c.program.cost ArithOp.mulCost) ≃ M :=
    (finCongr (card_mulGateSet c).symm).trans M.equivFin.symm
  let αI (I : BalancedInterval d) (r : Fin (c.program.cost ArithOp.mulCost))
      (w : Fin d → Fin q) : K :=
    coeff (FreeMonoid.ofList (((List.ofFn w).drop I.start).take (I.stop - I.start)))
      (tracePoly c (.gate (eM r).val))
  let βI (I : BalancedInterval d) (r : Fin (c.program.cost ArithOp.mulCost))
      (w : Fin d → Fin q) : K :=
    env (eM r).val (I.start, I.stop) ((List.ofFn w).take I.start) ((List.ofFn w).drop I.stop)
  refine ⟨fun I => ⟨fun _ => Fin q,
      fun w => ∑ r : Fin (c.program.cost ArithOp.mulCost), αI I r w * βI I r w⟩,
    fun _ _ => Fintype.card_fin q, ?_, fun I => ⟨αI I, βI I, ?_, ?_, fun _ => rfl⟩⟩
  · refine PartyTensor.CoveredBy.withEntry (noncommWordTensor K (c.noncommPolynomial 0) d)
      (fun I w => ∑ r : Fin (c.program.cost ArithOp.mulCost), αI I r w * βI I r w) fun w => ?_
    have hout : (noncommWordTensor K (c.noncommPolynomial 0) d).entry w =
        coeff (FreeMonoid.ofList (List.ofFn w)) (tracePoly c (c.outputs 0)) := by
      rw [noncommWordTensor_entry, c.noncommPolynomial_eq_eval, FreeMonoid.ofFn, tracePoly]
      rfl
    rw [hout, henv (List.ofFn w) List.length_ofFn, ← map_balancedInterval_eq_localIntervals d,
      sum_map]
    refine sum_congr rfl fun I _ => ?_
    change ∑ g ∈ M, coeff (FreeMonoid.ofList (((List.ofFn w).drop I.start).take (I.stop - I.start)))
        (tracePoly c (.gate g)) *
        env g (I.start, I.stop) ((List.ofFn w).take I.start) ((List.ofFn w).drop I.stop) = _
    rw [← Finset.sum_coe_sort M]
    exact (Fintype.sum_equiv eM _ _ fun _ => rfl).symm
  · intro r w w' hw
    dsimp only [αI]
    rw [slice_ofFn_eq_of_eq_on_mem I hw]
  · intro r w w' hw
    dsimp only [βI]
    obtain ⟨h1, h2⟩ := outside_ofFn_eq_of_eq_on_not_mem I hw
    rw [h1, h2]

end HWYDecomposition

/-! ### Antipodal wire factorization of Nisan's double-repeat polynomial `doubled` -/

section DoubledWires

/-- First half index `r < m` inside `Fin (2 * m)`. -/
@[expose] def firstSlot {m : ℕ} (r : Fin m) : Fin (2 * m) :=
  ⟨r.val, by omega⟩

/-- Paired antipodal second-half index `r + m` inside `Fin (2 * m)`. -/
@[expose] def secondSlot {m : ℕ} (r : Fin m) : Fin (2 * m) :=
  ⟨r.val + m, by omega⟩

/-- The entry of `noncommWordTensor K (doubled K (Fin q) m) (2 * m)` at `w` is `1` when
`w` matches at every antipodal pair `(firstSlot r, secondSlot r)` and `0` otherwise. -/
theorem noncommWordTensor_doubled_entry (K : Type) [CommSemiring K] (m q : ℕ)
    (w : Fin (2 * m) → Fin q) :
    (noncommWordTensor K (doubled K (Fin q) m) (2 * m)).entry w =
      if ∀ r : Fin m, w (firstSlot r) = w (secondSlot r) then 1 else 0 := by
  let u : Fin m → Fin q := fun r => w (firstSlot r)
  let v : Fin m → Fin q := fun r => w (secondSlot r)
  have hsplit : FreeMonoid.ofFn w = FreeMonoid.ofFn u * FreeMonoid.ofFn v := by
    simp only [FreeMonoid.ofFn, ← FreeMonoid.ofList_append]
    congr 1
    refine List.ext_getElem (by simp; omega) fun i hi₁ _ => ?_
    simp only [List.getElem_ofFn, List.length_ofFn] at hi₁ ⊢
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp [him]), List.getElem_ofFn]
      rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      simp only [List.length_ofFn, secondSlot, v]
      congr 1
      exact Fin.ext (by dsimp only; omega)
  rw [noncommWordTensor_entry, hsplit, coeff_doubled]
  have heq_uv : (u = v) ↔ ∀ r : Fin m, w (firstSlot r) = w (secondSlot r) := funext_iff
  simp [heq_uv]

open scoped Classical in
private theorem wire_entry_eq_ite {K : Type} [CommSemiring K] {m q : ℕ} (r : Fin m)
    (x : ∀ j, (PartyTensor.wire K q (firstSlot r) (secondSlot r)).Index j) :
    (PartyTensor.wire K q (firstSlot r) (secondSlot r)).entry x =
      if x (firstSlot r) ⟨0, rfl⟩ = x (secondSlot r) ⟨1, rfl⟩ then (1 : K) else 0 := by
  dsimp only [PartyTensor.wire, PartyTensor.push, PartyTensor.unit_entry]
  by_cases h : x (firstSlot r) ⟨0, rfl⟩ = x (secondSlot r) ⟨1, rfl⟩
  · rw [ite_eq_left h]
    refine ite_eq_left fun a b => ?_
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    interval_cases a <;> interval_cases b
    · rfl
    · exact h
    · exact h.symm
    · rfl
  · rw [ite_eq_right h]
    exact ite_eq_right fun hall => h (hall 0 1)

private theorem prod_ite_eq_ite_forall {K : Type} [CommSemiring K] {m : ℕ}
    (P : Fin m → Prop) [DecidablePred P] :
    (∏ r : Fin m, if P r then (1 : K) else 0) = if ∀ r : Fin m, P r then 1 else 0 := by
  by_cases hall : ∀ r : Fin m, P r
  · rw [ite_eq_left hall]
    exact Finset.prod_eq_one fun r _ => ite_eq_left (hall r)
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨r₀, hr₀⟩ := hall
    exact Finset.prod_eq_zero (mem_univ r₀) (ite_eq_right hr₀)

private theorem noncommWordTensor_doubled_le_prod_wire (K : Type) [CommSemiring K] (m q : ℕ) :
    noncommWordTensor K (doubled K (Fin q) m) (2 * m) ≤
      PartyTensor.prod fun r : Fin m => PartyTensor.wire K q (firstSlot r) (secondSlot r) := by
  classical
  let fromWires : ∀ j : Fin (2 * m), Fin q →
      (PartyTensor.prod fun r : Fin m =>
        PartyTensor.wire K q (firstSlot r) (secondSlot r)).Index j :=
    fun _ val _ _ => val
  refine PartyTensor.le_of_entry_eq fromWires fun w => ?_
  rw [noncommWordTensor_doubled_entry, PartyTensor.prod_entry]
  simp_rw [wire_entry_eq_ite, prod_ite_eq_ite_forall]
  exact if_congr Iff.rfl rfl rfl

private def slotWire {m : ℕ} (j : Fin (2 * m)) : Fin m :=
  if h : j.val < m then ⟨j.val, h⟩ else ⟨j.val - m, by omega⟩

private def slotEndpoint {m : ℕ} (j : Fin (2 * m)) :
    {i : Fin 2 // ![firstSlot (slotWire j), secondSlot (slotWire j)] i = j} :=
  if h : j.val < m then
    ⟨0, by
      dsimp only [slotWire, firstSlot]
      rw [dite_eq_left h]
      exact Fin.ext rfl⟩
  else
    ⟨1, by
      dsimp only [slotWire, secondSlot]
      rw [dite_eq_right h]
      exact Fin.ext (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega)⟩

private theorem slotWire_eval_eq {K : Type} [CommSemiring K] {m q : ℕ}
    (x : ∀ j : Fin (2 * m),
      (PartyTensor.prod fun r : Fin m => PartyTensor.wire K q (firstSlot r) (secondSlot r)).Index j)
    (r : Fin m) :
    x (firstSlot r) r ⟨0, rfl⟩ =
      x (firstSlot r) (slotWire (firstSlot r)) (slotEndpoint (firstSlot r)) ∧
    x (secondSlot r) r ⟨1, rfl⟩ =
      x (secondSlot r) (slotWire (secondSlot r)) (slotEndpoint (secondSlot r)) := by
  have hrOf_first : slotWire (firstSlot r) = r := by
    dsimp only [slotWire, firstSlot]
    rw [dite_eq_left r.isLt]
  have hep_first : (slotEndpoint (firstSlot r)).val = 0 := by
    dsimp only [slotEndpoint, firstSlot]
    rw [dite_eq_left r.isLt]
  have hnot : ¬ r.val + m < m := by omega
  have hrOf_second : slotWire (secondSlot r) = r := by
    dsimp only [slotWire, secondSlot]
    rw [dite_eq_right hnot]
    exact Fin.ext (by dsimp only; omega)
  have hep_second : (slotEndpoint (secondSlot r)).val = 1 := by
    dsimp only [slotEndpoint, secondSlot]
    rw [dite_eq_right hnot]
  constructor
  · rcases h_ep : slotEndpoint (firstSlot r) with ⟨i, hi⟩
    have hi0 : i = 0 := by
      rw [h_ep] at hep_first
      exact hep_first
    subst hi0
    clear h_ep
    revert hi
    rw [hrOf_first]
    intro _
    rfl
  · rcases h_ep : slotEndpoint (secondSlot r) with ⟨i, hi⟩
    have hi1 : i = 1 := by
      rw [h_ep] at hep_second
      exact hep_second
    subst hi1
    clear h_ep
    revert hi
    rw [hrOf_second]
    intro _
    rfl

private theorem prod_wire_le_noncommWordTensor_doubled (K : Type) [CommSemiring K] (m q : ℕ) :
    (PartyTensor.prod fun r : Fin m => PartyTensor.wire K q (firstSlot r) (secondSlot r)) ≤
      noncommWordTensor K (doubled K (Fin q) m) (2 * m) := by
  classical
  let toWires : ∀ j : Fin (2 * m),
      (PartyTensor.prod fun r : Fin m => PartyTensor.wire K q (firstSlot r) (secondSlot r)).Index j
        → Fin q :=
    fun j f => f (slotWire j) (slotEndpoint j)
  refine PartyTensor.le_of_entry_eq toWires fun x => ?_
  rw [PartyTensor.prod_entry, noncommWordTensor_doubled_entry]
  simp_rw [wire_entry_eq_ite]
  rw [prod_ite_eq_ite_forall]
  refine if_congr ?_ rfl rfl
  exact forall_congr' fun r => by
    rw [(slotWire_eval_eq x r).1, (slotWire_eval_eq x r).2]
    exact Iff.rfl

/-- The degree-`2m` word-coefficient tensor of `doubled K (Fin q) m` is restriction-equivalent to
the product of `m` antipodal equality wires `wire K q (firstSlot r) (secondSlot r)`. -/
theorem antisymmRel_noncommWordTensor_doubled (K : Type) [CommSemiring K] (m q : ℕ) :
    AntisymmRel (· ≤ ·)
      (noncommWordTensor K (doubled K (Fin q) m) (2 * m))
      (PartyTensor.prod fun r : Fin m => PartyTensor.wire K q (firstSlot r) (secondSlot r)) :=
  ⟨noncommWordTensor_doubled_le_prod_wire K m q, prod_wire_le_noncommWordTensor_doubled K m q⟩

end DoubledWires

/-! ### Noncommutative permanent, Cayley determinant, and `1 : 1` `{0, ±1}` projections -/

section PermAndDet

/-- The word of a permutation `σ`, in row order: `x_{0,σ 0} x_{1,σ 1} ⋯ x_{n-1,σ(n-1)}`, as a
tuple of `n` variables of the free algebra on `Fin (n * n)`, the variable `n * i + j` standing for
the entry in row `i` and column `j` (`finProdFinEquiv`). -/
@[expose] def permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n → Fin (n * n) :=
  fun i => finProdFinEquiv (i, σ i)

@[simp] theorem permWord_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permWord σ i = finProdFinEquiv (i, σ i) := rfl

/-- The word of a permutation determines the permutation. -/
theorem permWord_injective {n : ℕ} : Function.Injective (permWord (n := n)) := fun _ _ h =>
  Equiv.ext fun i => (Prod.mk.inj (finProdFinEquiv.injective (congrFun h i))).2

/-- Ordered row-by-row noncommutative permanent
`Per_N^{nc}(X) = ∑_{σ ∈ S_N} X_{0, σ(0)} ⋯ X_{N-1, σ(N-1)}` in `FreeAlgebra K (Fin (N * N))`
(variables indexed in row-major order via `finProdFinEquiv`, matching `genericMatrix K N`). -/
@[expose] noncomputable def noncommPermanent (K : Type*) [CommSemiring K] (N : ℕ) :
    FreeAlgebra K (Fin (N * N)) :=
  ∑ σ : Equiv.Perm (Fin N), FreeMonoid.lift (ι K) (FreeMonoid.ofFn (permWord σ))

/-- Ordered row-by-row Cayley noncommutative determinant
`Det_N^{nc}(X) = ∑_{σ ∈ S_N} sgn(σ) · X_{0, σ(0)} ⋯ X_{N-1, σ(N-1)}` in
`FreeAlgebra K (Fin (N * N))`. -/
@[expose] noncomputable def cayleyDeterminant (K : Type*) [CommRing K] (N : ℕ) :
    FreeAlgebra K (Fin (N * N)) :=
  ∑ σ : Equiv.Perm (Fin N),
    (Equiv.Perm.sign σ : ℤ) •
      FreeMonoid.lift (ι K) (FreeMonoid.ofFn (permWord σ))

private theorem lift_lift_ofFn {K : Type*} [CommSemiring K] {A : Type*} [Semiring A] [Algebra K A]
    {M : ℕ} (sub : Fin M → A) :
    ∀ {k : ℕ} (f : Fin k → Fin M),
      FreeAlgebra.lift K sub (FreeMonoid.lift (ι K) (FreeMonoid.ofFn f)) =
        (List.ofFn fun i : Fin k => sub (f i)).prod
  | 0, _ => by simp
  | k + 1, f => by
    have hf : f = Fin.cons (f 0) (fun i => f i.succ) := (Fin.cons_self_tail f).symm
    conv_lhs => rw [hf]
    rw [FreeMonoid.ofFn_cons, map_mul, FreeMonoid.lift_eval_of, map_mul, lift_ι_apply,
      lift_lift_ofFn sub (fun i => f i.succ), List.ofFn_succ, List.prod_cons]

private theorem prod_finProdFinEquiv_eq_inv (K : Type*) [CommSemiring K] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) :
    (∏ i : Fin N, MvPolynomial.X (R := K) (finProdFinEquiv (i, σ i))) =
      ∏ j : Fin N, (genericMatrix K N) (σ⁻¹ j) j := by
  simp only [genericMatrix, Matrix.of_apply]
  refine (prod_congr rfl fun i _ => ?_).trans
    (Equiv.prod_comp σ fun j => MvPolynomial.X (finProdFinEquiv (σ⁻¹ j, j)))
  have hinv : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
  rw [hinv]

/-- Abelianizing `noncommPermanent K N` recovers `(genericMatrix K N).permanent`. -/
theorem lift_X_noncommPermanent (K : Type*) [CommSemiring K] (N : ℕ) :
    FreeAlgebra.lift K MvPolynomial.X (noncommPermanent K N) =
      (genericMatrix K N).permanent := by
  rw [noncommPermanent, Matrix.permanent, map_sum]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin N))) _ _ fun σ => ?_
  rw [lift_lift_ofFn, List.prod_ofFn]
  exact prod_finProdFinEquiv_eq_inv K σ

/-- Abelianizing `cayleyDeterminant K N` recovers `(genericMatrix K N).det`. -/
theorem lift_X_cayleyDeterminant (K : Type*) [CommRing K] (N : ℕ) :
    FreeAlgebra.lift K MvPolynomial.X (cayleyDeterminant K N) =
      (genericMatrix K N).det := by
  rw [cayleyDeterminant, Matrix.det_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin N))) _ _ fun σ => ?_
  rw [map_zsmul, lift_lift_ofFn, List.prod_ofFn]
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def]
  exact congrArg _ (prod_finProdFinEquiv_eq_inv K σ)

private theorem list_ofFn_eq_append {α : Type*} {a b : ℕ} (f : Fin (a + b) → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin a => f (Fin.castAdd b i)) ++
        List.ofFn (fun j : Fin b => f (Fin.natAdd a j)) := by
  refine List.ext_getElem (by simp) fun t ht₁ _ => ?_
  simp only [List.length_ofFn] at ht₁
  by_cases hta : t < a
  · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hta]), List.getElem_ofFn]
    rfl
  · rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    simp only [List.length_ofFn, Fin.natAdd]
    congr 1
    exact Fin.ext (by dsimp only; omega)

private theorem list_ofFn_prod_append {M : Type*} [Monoid M] {a b : ℕ} (f : Fin (a + b) → M) :
    (List.ofFn f).prod =
      (List.ofFn fun i : Fin a => f (Fin.castAdd b i)).prod *
        (List.ofFn fun j : Fin b => f (Fin.natAdd a j)).prod := by
  rw [list_ofFn_eq_append, List.prod_append]

private theorem doubled_eq_sum (K : Type*) [CommSemiring K] (X : Type*) [Fintype X] (m : ℕ) :
    doubled K X m =
      ∑ u : Fin m → X, FreeMonoid.lift (ι K) (FreeMonoid.ofFn u * FreeMonoid.ofFn u) := by
  classical
  refine FreeAlgebra.ext_coeff fun w => ?_
  rw [map_sum]
  by_cases hlen : w.toList.length = m + m
  · obtain ⟨f, rfl⟩ := FreeMonoid.exists_ofFn_eq w hlen
    let a : Fin m → X := fun i => f (Fin.castAdd m i)
    let b : Fin m → X := fun j => f (Fin.natAdd m j)
    have hsplit : FreeMonoid.ofFn f = FreeMonoid.ofFn a * FreeMonoid.ofFn b := by
      simp only [FreeMonoid.ofFn, ← FreeMonoid.ofList_append]
      exact congrArg FreeMonoid.ofList (list_ofFn_eq_append f)
    rw [hsplit, coeff_doubled]
    by_cases hab : a = b
    · rw [ite_eq_left hab, hab, sum_eq_single b]
      · rw [coeff_lift_ι, Finsupp.single_eq_same]
      · intro u _ hub
        rw [coeff_lift_ι]
        exact Finsupp.single_eq_of_ne' fun h => hub (FreeMonoid.ofFn_mul_ofFn_injective h).1
      · intro hb
        exact absurd (mem_univ b) hb
    · rw [ite_eq_right hab]
      refine (sum_eq_zero fun u _ => ?_).symm
      rw [coeff_lift_ι]
      exact Finsupp.single_eq_of_ne' fun h =>
        hab ((FreeMonoid.ofFn_mul_ofFn_injective h).1.symm.trans
          (FreeMonoid.ofFn_mul_ofFn_injective h).2)
  · rw [isHomogeneous_doubled.coeff_eq_zero hlen]
    refine (sum_eq_zero fun u _ => ?_).symm
    rw [coeff_lift_ι]
    refine Finsupp.single_eq_of_ne' fun h => hlen ?_
    rw [← h, FreeMonoid.toList_mul, List.length_append]
    simp [FreeMonoid.ofFn]

/-- `{0, 1, X₀, X₁}` block specialization mapping `noncommPermanent K N` (`2 * m ≤ N`) to
`doubled K (Fin 2) m`. -/
noncomputable def permProjEntry (K : Type*) [CommSemiring K] (m N : ℕ)
    (idx : Fin (N * N)) : FreeAlgebra K (Fin 2) :=
  let (row, col) := finProdFinEquiv.symm idx
  let i := row.val
  let j := col.val
  if i < m then
    if j = 2 * i then ι K 0
    else if j = 2 * i + 1 then ι K 1
    else 0
  else if i < 2 * m then
    let r := i - m
    if j = 2 * r then ι K 1
    else if j = 2 * r + 1 then ι K 0
    else 0
  else
    if j = i then 1 else 0

private def wordPermFun {m N : ℕ} (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) (i : Fin N) : Fin N :=
  if h1 : i.val < m then
    ⟨2 * i.val + (u ⟨i.val, h1⟩).val, by have := (u ⟨i.val, h1⟩).isLt; omega⟩
  else if h2 : i.val < 2 * m then
    ⟨2 * (i.val - m) + (1 - (u ⟨i.val - m, by omega⟩).val), by omega⟩
  else i

private def wordPermInv {m N : ℕ} (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) (j : Fin N) : Fin N :=
  if hj : j.val < 2 * m then
    let r : Fin m := ⟨j.val / 2, by omega⟩
    if j.val % 2 = (u r).val then ⟨r.val, by omega⟩ else ⟨r.val + m, by omega⟩
  else j

private theorem wordPerm_left_inv {m N : ℕ} (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) (i : Fin N) :
    wordPermInv hmN u (wordPermFun hmN u i) = i := by
  ext
  by_cases h1 : i.val < m
  · have hu := (u ⟨i.val, h1⟩).isLt
    have hlt : 2 * i.val + (u ⟨i.val, h1⟩).val < 2 * m := by omega
    have hdiv : (2 * i.val + (u ⟨i.val, h1⟩).val) / 2 = i.val := by omega
    have hmod : (2 * i.val + (u ⟨i.val, h1⟩).val) % 2 = (u ⟨i.val, h1⟩).val := by omega
    dsimp only [wordPermFun, wordPermInv]
    rw [dite_eq_left h1]
    dsimp only
    rw [dite_eq_left hlt]
    have hr : (⟨(2 * i.val + (u ⟨i.val, h1⟩).val) / 2, by omega⟩ : Fin m) = ⟨i.val, h1⟩ :=
      Fin.ext hdiv
    have hcond : (2 * i.val + (u ⟨i.val, h1⟩).val) % 2 =
        (u ⟨(2 * i.val + (u ⟨i.val, h1⟩).val) / 2, by omega⟩).val := by
      rw [congrArg (fun z => (u z).val) hr]
      exact hmod
    rw [ite_eq_left hcond]
    exact hdiv
  · by_cases h2 : i.val < 2 * m
    · have hu := (u ⟨i.val - m, by omega⟩).isLt
      have hlt : 2 * (i.val - m) + (1 - (u ⟨i.val - m, by omega⟩).val) < 2 * m := by omega
      have hdiv :
          (2 * (i.val - m) + (1 - (u ⟨i.val - m, by omega⟩).val)) / 2 = i.val - m := by omega
      have hmod : (2 * (i.val - m) + (1 - (u ⟨i.val - m, by omega⟩).val)) % 2 ≠
          (u ⟨i.val - m, by omega⟩).val := by omega
      dsimp only [wordPermFun, wordPermInv]
      rw [dite_eq_right h1, dite_eq_left h2]
      dsimp only
      rw [dite_eq_left hlt]
      have hr : (⟨(2 * (i.val - m) + (1 - (u ⟨i.val - m, by omega⟩).val)) / 2, by omega⟩ : Fin m) =
          ⟨i.val - m, by omega⟩ := Fin.ext hdiv
      have hcond : (2 * (i.val - m) + (1 - (u ⟨i.val - m, by omega⟩).val)) % 2 ≠
          (u ⟨(2 * (i.val - m) + (1 - (u ⟨i.val - m, by omega⟩).val)) / 2, by omega⟩).val := by
        rw [congrArg (fun z => (u z).val) hr]
        exact hmod
      rw [ite_eq_right hcond]
      dsimp only
      omega
    · dsimp only [wordPermFun, wordPermInv]
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h2]

private theorem wordPerm_right_inv {m N : ℕ} (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) (j : Fin N) :
    wordPermFun hmN u (wordPermInv hmN u j) = j := by
  ext
  by_cases hj : j.val < 2 * m
  · have hu := (u ⟨j.val / 2, by omega⟩).isLt
    by_cases hpar : j.val % 2 = (u ⟨j.val / 2, by omega⟩).val
    · dsimp only [wordPermFun, wordPermInv]
      rw [dite_eq_left hj, ite_eq_left hpar]
      have hr_lt : j.val / 2 < m := by omega
      dsimp only
      rw [dite_eq_left hr_lt]
      dsimp only
      omega
    · dsimp only [wordPermFun, wordPermInv]
      rw [dite_eq_left hj, ite_eq_right hpar]
      have hnot1 : ¬ j.val / 2 + m < m := by omega
      have hlt2 : j.val / 2 + m < 2 * m := by omega
      dsimp only
      rw [dite_eq_right hnot1, dite_eq_left hlt2]
      dsimp only
      have hsub : (⟨j.val / 2 + m - m, by omega⟩ : Fin m) = ⟨j.val / 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [congrArg (fun z => (u z).val) hsub]
      omega
  · dsimp only [wordPermFun, wordPermInv]
    rw [dite_eq_right hj]
    have hnot1 : ¬ j.val < m := by omega
    rw [dite_eq_right hnot1, dite_eq_right hj]

/-- Permutations associated to binary words `u : Fin m → Fin 2` on `{0, …, 2m - 1}` padded by the
identity on `{2m, …, N - 1}`. -/
private def wordPerm {m N : ℕ} (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) : Equiv.Perm (Fin N) where
  toFun := wordPermFun hmN u
  invFun := wordPermInv hmN u
  left_inv := wordPerm_left_inv hmN u
  right_inv := wordPerm_right_inv hmN u

private theorem wordPerm_injective {m N : ℕ} (hmN : 2 * m ≤ N) :
    Function.Injective (wordPerm hmN) := by
  intro u₁ u₂ h
  funext r
  have hr := congrArg (fun σ : Equiv.Perm (Fin N) => (σ ⟨r.val, by omega⟩).val) h
  dsimp only [wordPerm, Equiv.coe_fn_mk, wordPermFun] at hr
  rw [dite_eq_left r.isLt, dite_eq_left r.isLt] at hr
  dsimp only at hr
  have hr_eq : (⟨r.val, r.isLt⟩ : Fin m) = r := rfl
  rw [hr_eq] at hr
  exact Fin.ext (by omega)

/-- Every permutation `σ` with no zero factor under `permProjEntry` equals `wordPerm hmN u` for
some `u : Fin m → Fin 2`. -/
private theorem exists_wordPerm_of_forall_entry_ok {m N : ℕ} (hmN : 2 * m ≤ N)
    {σ : Equiv.Perm (Fin N)}
    (h1 : ∀ i : Fin N, i.val < m → (σ i).val = 2 * i.val ∨ (σ i).val = 2 * i.val + 1)
    (h2 : ∀ i : Fin N, m ≤ i.val → i.val < 2 * m →
      (σ i).val = 2 * (i.val - m) ∨ (σ i).val = 2 * (i.val - m) + 1)
    (h3 : ∀ i : Fin N, 2 * m ≤ i.val → (σ i).val = i.val) :
    ∃ u : Fin m → Fin 2, σ = wordPerm hmN u := by
  let u (r : Fin m) : Fin 2 := ⟨(σ ⟨r.val, by omega⟩).val - 2 * r.val, by
    have hrc := h1 ⟨r.val, by omega⟩ (by dsimp only; exact r.isLt)
    dsimp only at hrc
    rcases hrc with h | h <;> omega⟩
  refine ⟨u, ?_⟩
  ext i
  by_cases hi1 : i.val < m
  · have hrc := h1 i hi1
    dsimp only [wordPerm, Equiv.coe_fn_mk, wordPermFun, u]
    rw [dite_eq_left hi1]
    dsimp only
    have hi_eq : (⟨i.val, _⟩ : Fin N) = i := Fin.ext rfl
    rw [hi_eq]
    rcases hrc with h | h <;> omega
  · by_cases hi2 : i.val < 2 * m
    · have hrc1 := h1 ⟨i.val - m, by omega⟩ (by dsimp only; omega)
      dsimp only at hrc1
      have hrc2 := h2 i (by omega) hi2
      have hne : (σ i).val ≠ (σ ⟨i.val - m, by omega⟩).val := fun heq => by
        have hinj := σ.injective (Fin.ext heq)
        have hval := congrArg Fin.val hinj
        dsimp only at hval
        omega
      dsimp only [wordPerm, Equiv.coe_fn_mk, wordPermFun, u]
      rw [dite_eq_right hi1, dite_eq_left hi2]
      dsimp only
      rcases hrc1 with ha | ha <;> rcases hrc2 with hb | hb <;> omega
    · dsimp only [wordPerm, Equiv.coe_fn_mk, wordPermFun]
      rw [dite_eq_right hi1, dite_eq_right hi2]
      exact h3 i (by omega)

private theorem permProjEntry_wordPerm_first (K : Type*) [CommSemiring K] {m N : ℕ}
    (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) (r : Fin m) :
    permProjEntry K m N (finProdFinEquiv (⟨r.val, by omega⟩, wordPerm hmN u ⟨r.val, by omega⟩)) =
      ι K (u r) := by
  dsimp only [permProjEntry, wordPerm, Equiv.coe_fn_mk, wordPermFun]
  rw [Equiv.symm_apply_apply]
  simp only [r.isLt, ↓reduceIte, ↓reduceDIte]
  rcases u r with ⟨b, hb⟩
  interval_cases b <;> simp

private theorem permProjEntry_wordPerm_second (K : Type*) [CommSemiring K] {m N : ℕ}
    (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) (r : Fin m) :
    permProjEntry K m N
        (finProdFinEquiv (⟨m + r.val, by omega⟩, wordPerm hmN u ⟨m + r.val, by omega⟩)) =
      ι K (u r) := by
  dsimp only [permProjEntry, wordPerm, Equiv.coe_fn_mk, wordPermFun]
  rw [Equiv.symm_apply_apply]
  have hnot1 : ¬ m + r.val < m := by omega
  have hlt2 : m + r.val < 2 * m := by omega
  have hsub : m + r.val - m = r.val := by omega
  simp only [hnot1, hlt2, ↓reduceIte, ↓reduceDIte, hsub]
  rcases u r with ⟨b, hb⟩
  interval_cases b <;> simp

private theorem permProjEntry_wordPerm_tail (K : Type*) [CommSemiring K] {m N : ℕ}
    (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) (t : Fin (N - 2 * m)) :
    permProjEntry K m N
        (finProdFinEquiv (⟨2 * m + t.val, by omega⟩, wordPerm hmN u ⟨2 * m + t.val, by omega⟩)) =
      1 := by
  dsimp only [permProjEntry, wordPerm, Equiv.coe_fn_mk, wordPermFun]
  rw [Equiv.symm_apply_apply]
  have hnot1 : ¬ 2 * m + t.val < m := by omega
  have hnot2 : ¬ 2 * m + t.val < 2 * m := by omega
  simp [hnot1, hnot2]

private theorem lift_permProjEntry_wordPerm (K : Type*) [CommSemiring K] {m N : ℕ}
    (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) :
    FreeAlgebra.lift K (permProjEntry K m N)
      (FreeMonoid.lift (ι K)
        (FreeMonoid.ofFn fun i : Fin N => finProdFinEquiv (i, wordPerm hmN u i))) =
      FreeMonoid.lift (ι K) (FreeMonoid.ofFn u * FreeMonoid.ofFn u) := by
  have hlift_id : FreeAlgebra.lift K (ι K : Fin 2 → FreeAlgebra K (Fin 2)) = AlgHom.id K _ := by
    ext
    simp
  rw [lift_lift_ofFn]
  let fN : Fin N → FreeAlgebra K (Fin 2) :=
    fun i => permProjEntry K m N (finProdFinEquiv (i, wordPerm hmN u i))
  have hcast_prod :
      (List.ofFn fN).prod =
        (List.ofFn fun i : Fin (m + m) => fN ⟨i.val, by omega⟩).prod *
          (List.ofFn fun t : Fin (N - 2 * m) => fN ⟨2 * m + t.val, by omega⟩).prod := by
    have heq_fn : List.ofFn fN =
        List.ofFn (fun i : Fin ((m + m) + (N - 2 * m)) => fN ⟨i.val, by omega⟩) :=
      List.ext_getElem (by simp; omega) fun i _ _ => by simp
    rw [heq_fn, list_ofFn_prod_append]
    congr 2
    exact List.ext_getElem (by simp) fun t _ _ => by
      simp only [List.getElem_ofFn, Fin.natAdd]
      congr 1
      exact Fin.ext (by dsimp only; omega)
  have htail_list : (List.ofFn fun t : Fin (N - 2 * m) => fN ⟨2 * m + t.val, by omega⟩) =
      List.replicate (N - 2 * m) 1 :=
    List.ext_getElem (by simp) fun t ht _ => by
      simp only [List.length_ofFn] at ht
      rw [List.getElem_ofFn, List.getElem_replicate]
      exact permProjEntry_wordPerm_tail K hmN u ⟨t, ht⟩
  rw [hcast_prod, htail_list, List.prod_replicate, one_pow, mul_one, list_ofFn_prod_append]
  have hhalf (idx : Fin m → Fin N) (h : ∀ r : Fin m, fN (idx r) = ι K (u r)) :
      (List.ofFn fun r : Fin m => fN (idx r)).prod =
        FreeMonoid.lift (ι K) (FreeMonoid.ofFn u) := by
    have heq : (List.ofFn fun r : Fin m => fN (idx r)) = List.ofFn (fun r : Fin m => ι K (u r)) :=
      List.ext_getElem (by simp) fun r hr _ => by
        simp only [List.length_ofFn] at hr
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact h ⟨r, hr⟩
    rw [heq, ← lift_lift_ofFn (K := K) (ι K) u, hlift_id, AlgHom.id_apply]
  rw [hhalf (fun i => ⟨(Fin.castAdd m i).val, by omega⟩) (permProjEntry_wordPerm_first K hmN u),
    hhalf (fun j => ⟨(Fin.natAdd m j).val, by omega⟩) (permProjEntry_wordPerm_second K hmN u),
    map_mul]

private theorem prod_proj_eq_zero_of_not_mem_wordPerm {R : Type*} [MonoidWithZero R] {m N : ℕ}
    (hmN : 2 * m ≤ N) (entry : Fin (N * N) → R)
    (hzero : ∀ i j : Fin N, entry (finProdFinEquiv (i, j)) ≠ 0 →
      (i.val < m → j.val = 2 * i.val ∨ j.val = 2 * i.val + 1) ∧
      (m ≤ i.val → i.val < 2 * m → j.val = 2 * (i.val - m) ∨ j.val = 2 * (i.val - m) + 1) ∧
      (2 * m ≤ i.val → j.val = i.val))
    {σ : Equiv.Perm (Fin N)}
    (hnot : ∀ u : Fin m → Fin 2, wordPerm hmN u ≠ σ) :
    (List.ofFn fun i : Fin N => entry (finProdFinEquiv (i, σ i))).prod = 0 := by
  by_contra hprod_ne
  have hall : ∀ i : Fin N, entry (finProdFinEquiv (i, σ i)) ≠ 0 := fun i hi0 =>
    hprod_ne (List.prod_eq_zero (List.mem_ofFn.2 ⟨i, hi0⟩))
  obtain ⟨u, rfl⟩ := exists_wordPerm_of_forall_entry_ok hmN (σ := σ)
    (fun i hi => (hzero i (σ i) (hall i)).1 hi)
    (fun i hmi hi2 => (hzero i (σ i) (hall i)).2.1 hmi hi2)
    (fun i hi => (hzero i (σ i) (hall i)).2.2 hi)
  exact hnot u rfl

private theorem proj_core_ne_zero_bounds {R : Type*} [Zero R] {m N : ℕ} {i j : Fin N}
    {a₀ a₁ b₀ b₁ c : R}
    (hne : (if i.val < m then
        if j.val = 2 * i.val then a₀ else if j.val = 2 * i.val + 1 then a₁ else 0
      else if i.val < 2 * m then
        if j.val = 2 * (i.val - m) then b₀ else if j.val = 2 * (i.val - m) + 1 then b₁ else 0
      else if j.val = i.val then c else 0) ≠ 0) :
    (i.val < m → j.val = 2 * i.val ∨ j.val = 2 * i.val + 1) ∧
    (m ≤ i.val → i.val < 2 * m → j.val = 2 * (i.val - m) ∨ j.val = 2 * (i.val - m) + 1) ∧
    (2 * m ≤ i.val → j.val = i.val) := by
  refine ⟨fun hi => ?_, fun hmi hi2 => ?_, fun hi => ?_⟩
  · rw [ite_eq_left hi] at hne
    by_contra hc
    push Not at hc
    simp [hc.1, hc.2] at hne
  · have hnot1 : ¬ i.val < m := by omega
    rw [ite_eq_right hnot1, ite_eq_left hi2] at hne
    by_contra hc
    push Not at hc
    simp [hc.1, hc.2] at hne
  · have hnot1 : ¬ i.val < m := by omega
    have hnot2 : ¬ i.val < 2 * m := by omega
    rw [ite_eq_right hnot1, ite_eq_right hnot2] at hne
    by_contra hc
    rw [ite_eq_right hc] at hne
    exact hne rfl

private theorem sum_perm_eq_sum_wordPerm {A : Type*} [AddCommMonoid A] {m N : ℕ} (hmN : 2 * m ≤ N)
    (F : Equiv.Perm (Fin N) → A) (hzero : ∀ σ, (∀ u, wordPerm hmN u ≠ σ) → F σ = 0) :
    ∑ σ : Equiv.Perm (Fin N), F σ = ∑ u : Fin m → Fin 2, F (wordPerm hmN u) := by
  classical
  let emb : (Fin m → Fin 2) ↪ Equiv.Perm (Fin N) := ⟨wordPerm hmN, wordPerm_injective hmN⟩
  rw [← sum_subset (subset_univ (univ.map emb)), sum_map]
  · rfl
  · intro σ _ hnot
    exact hzero σ fun u hu => hnot (mem_map.2 ⟨u, mem_univ _, hu⟩)

/-- **Unconditional `{0, 1, X₀, X₁}` projection of `noncommPermanent` onto `doubled`**: over any
commutative semiring `K` and any `2 * m ≤ N`, substituting `permProjEntry K m N` into
`noncommPermanent K N` yields `doubled K (Fin 2) m`. -/
theorem lift_permProjEntry_noncommPermanent (K : Type*) [CommSemiring K] {m N : ℕ}
    (hmN : 2 * m ≤ N) :
    FreeAlgebra.lift K (permProjEntry K m N) (noncommPermanent K N) =
      doubled K (Fin 2) m := by
  rw [noncommPermanent, map_sum, doubled_eq_sum, sum_perm_eq_sum_wordPerm hmN]
  · exact sum_congr rfl fun u _ => lift_permProjEntry_wordPerm K hmN u
  · intro σ hnot
    rw [lift_lift_ofFn]
    refine prod_proj_eq_zero_of_not_mem_wordPerm hmN (permProjEntry K m N)
      (fun i j hne => ?_) hnot
    simp only [permProjEntry, Equiv.symm_apply_apply] at hne
    exact proj_core_ne_zero_bounds hne

/-- Base sign `sgn(wordPerm hmN 0) ∈ {1, -1}` of the zero-word block permutation. -/
private def basePermSign {m N : ℕ} (hmN : 2 * m ≤ N) : ℤˣ :=
  Equiv.Perm.sign (wordPerm hmN (fun _ => 0))

/-- `{0, 1, ±X₀, ±X₁}` block specialization mapping `cayleyDeterminant K N` (`2 * m ≤ N`) to
`doubled K (Fin 2) m` in every characteristic (including `char K = 2`). -/
noncomputable def detProjEntry (K : Type*) [CommRing K] (m N : ℕ) (hmN : 2 * m ≤ N)
    (idx : Fin (N * N)) : FreeAlgebra K (Fin 2) :=
  let (row, col) := finProdFinEquiv.symm idx
  let i := row.val
  let j := col.val
  let row0Sign : ℤ := if i = 0 then (basePermSign hmN : ℤ) else 1
  row0Sign • (
    if i < m then
      if j = 2 * i then ι K 0
      else if j = 2 * i + 1 then ι K 1
      else 0
    else if i < 2 * m then
      let r := i - m
      if j = 2 * r then -ι K 1
      else if j = 2 * r + 1 then ι K 0
      else 0
    else
      if j = i then 1 else 0)

private def swapPrefix {m N : ℕ} (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) :
    ∀ k : ℕ, k ≤ m → Equiv.Perm (Fin N)
  | 0, _ => 1
  | k + 1, hk =>
    (if u ⟨k, hk⟩ = 1 then
      Equiv.swap (⟨2 * k, by omega⟩ : Fin N) ⟨2 * k + 1, by omega⟩
    else 1) * swapPrefix hmN u k (by omega)

private theorem swapPrefix_apply {m N : ℕ} (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) :
    ∀ (k : ℕ) (hk : k ≤ m) (x : Fin N),
      swapPrefix hmN u k hk x =
        if hx : x.val < 2 * k then
          if u ⟨x.val / 2, by omega⟩ = 1 then
            if x.val % 2 = 0 then ⟨2 * (x.val / 2) + 1, by omega⟩ else ⟨2 * (x.val / 2), by omega⟩
          else x
        else x
  | 0, _, x => by simp [swapPrefix]
  | k + 1, hk, x => by
    rw [swapPrefix, Equiv.Perm.mul_apply, swapPrefix_apply hmN u k (by omega) x]
    have hswap_outside {z : Fin N} (hne0 : z.val ≠ 2 * k) (hne1 : z.val ≠ 2 * k + 1) :
        (if u ⟨k, hk⟩ = 1 then
          Equiv.swap (⟨2 * k, by omega⟩ : Fin N) ⟨2 * k + 1, by omega⟩
        else 1) z = z := by
      by_cases huk : u ⟨k, hk⟩ = 1
      · rw [ite_eq_left huk, Equiv.swap_apply_of_ne_of_ne]
        · exact fun hy => hne0 (congrArg Fin.val hy)
        · exact fun hy => hne1 (congrArg Fin.val hy)
      · simp [huk]
    by_cases hx0 : x.val < 2 * k
    · have hx1 : x.val < 2 * (k + 1) := by omega
      rw [dite_eq_left hx0, dite_eq_left hx1]
      set y : Fin N :=
        if u ⟨x.val / 2, by omega⟩ = 1 then
          if x.val % 2 = 0 then ⟨2 * (x.val / 2) + 1, by omega⟩ else ⟨2 * (x.val / 2), by omega⟩
        else x
      have hy_lt : y.val < 2 * k := by
        dsimp only [y]
        split_ifs <;> (try dsimp only) <;> omega
      exact hswap_outside (by omega) (by omega)
    · rw [dite_eq_right hx0]
      by_cases hx1 : x.val < 2 * (k + 1)
      · rw [dite_eq_left hx1]
        have hdiv : x.val / 2 = k := by omega
        have hrk : (⟨x.val / 2, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext hdiv
        rw [congrArg (fun z => u z) hrk]
        by_cases huk : u ⟨k, hk⟩ = 1
        · rw [ite_eq_left huk, ite_eq_left huk]
          by_cases hmod : x.val % 2 = 0
          · have hxeq : x = ⟨2 * k, by omega⟩ := Fin.ext (by change x.val = 2 * k; omega)
            rw [ite_eq_left hmod,
              (congrArg (Equiv.swap _ _) hxeq).trans (Equiv.swap_apply_left _ _)]
            exact Fin.ext (by change 2 * k + 1 = 2 * (x.val / 2) + 1; omega)
          · have hxeq : x = ⟨2 * k + 1, by omega⟩ := Fin.ext (by change x.val = 2 * k + 1; omega)
            rw [ite_eq_right hmod,
              (congrArg (Equiv.swap _ _) hxeq).trans (Equiv.swap_apply_right _ _)]
            exact Fin.ext (by change 2 * k = 2 * (x.val / 2); omega)
        · simp [huk]
      · rw [dite_eq_right hx1]
        exact hswap_outside (by omega) (by omega)

private theorem sign_swapPrefix {m N : ℕ} (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (Equiv.Perm.sign (swapPrefix hmN u k hk) : ℤ) =
        ∏ r : Fin k, if u ⟨r.val, by omega⟩ = 1 then (-1 : ℤ) else 1
  | 0, _ => by simp [swapPrefix]
  | k + 1, hk => by
    rw [swapPrefix, map_mul, Units.val_mul, sign_swapPrefix hmN u k (by omega),
      Fin.prod_univ_castSucc]
    have hfac :
        (Equiv.Perm.sign
          (if u ⟨k, hk⟩ = 1 then
            Equiv.swap (⟨2 * k, by omega⟩ : Fin N) ⟨2 * k + 1, by omega⟩
          else 1) : ℤ) =
        if u ⟨k, hk⟩ = 1 then (-1 : ℤ) else 1 := by
      split_ifs with hu
      · have hne : (⟨2 * k, by omega⟩ : Fin N) ≠ ⟨2 * k + 1, by omega⟩ := fun h => by
          have hval := congrArg Fin.val h
          dsimp only at hval
          omega
        rw [Equiv.Perm.sign_swap hne]
        rfl
      · simp
    rw [hfac]
    simp only [Fin.val_last, Fin.val_castSucc]
    ring

private theorem fin2_val_eq_zero_of_ne_one {x : Fin 2} (hx : x ≠ 1) : x.val = 0 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · rfl
  · exact absurd rfl hx
  · omega

private theorem wordPerm_eq_swapPrefix_mul_base {m N : ℕ} (hmN : 2 * m ≤ N)
    (u : Fin m → Fin 2) :
    wordPerm hmN u = swapPrefix hmN u m le_rfl * wordPerm hmN (fun _ => 0) := by
  ext i
  change (wordPerm hmN u i).val = (swapPrefix hmN u m le_rfl (wordPerm hmN (fun _ => 0) i)).val
  rw [swapPrefix_apply]
  by_cases hi1 : i.val < m
  · have hbase : (wordPerm hmN (fun _ => 0) i).val = 2 * i.val := by
      dsimp only [wordPerm, Equiv.coe_fn_mk, wordPermFun]
      rw [dite_eq_left hi1]
      rfl
    have hlt : (wordPerm hmN (fun _ => 0) i).val < 2 * m := by omega
    rw [dite_eq_left hlt]
    have hr₀ : (⟨(wordPerm hmN (fun _ => 0) i).val / 2, by omega⟩ : Fin m) = ⟨i.val, hi1⟩ :=
      Fin.ext (by dsimp only; omega)
    have hmod : (wordPerm hmN (fun _ => 0) i).val % 2 = 0 := by omega
    have hlhs : (wordPerm hmN u i).val = 2 * i.val + (u ⟨i.val, hi1⟩).val := by
      dsimp only [wordPerm, Equiv.coe_fn_mk, wordPermFun]
      rw [dite_eq_left hi1]
    rw [congrArg (fun z => u z) hr₀, ite_eq_left hmod, hlhs]
    by_cases hu : u ⟨i.val, hi1⟩ = 1
    · rw [ite_eq_left hu]
      change 2 * i.val + (u ⟨i.val, hi1⟩).val = 2 * ((wordPerm hmN (fun _ => 0) i).val / 2) + 1
      rw [hbase, hu, Fin.val_one]
      omega
    · rw [ite_eq_right hu, hbase, fin2_val_eq_zero_of_ne_one hu]
      omega
  · by_cases hi2 : i.val < 2 * m
    · have hbase : (wordPerm hmN (fun _ => 0) i).val = 2 * (i.val - m) + 1 := by
        dsimp only [wordPerm, Equiv.coe_fn_mk, wordPermFun]
        rw [dite_eq_right hi1, dite_eq_left hi2]
        rfl
      have hlt : (wordPerm hmN (fun _ => 0) i).val < 2 * m := by omega
      rw [dite_eq_left hlt]
      have hr₀ : (⟨(wordPerm hmN (fun _ => 0) i).val / 2, by omega⟩ : Fin m) =
          ⟨i.val - m, by omega⟩ :=
        Fin.ext (by change (wordPerm hmN (fun _ => 0) i).val / 2 = i.val - m; omega)
      have hmod : ¬ (wordPerm hmN (fun _ => 0) i).val % 2 = 0 := by omega
      have hlhs :
          (wordPerm hmN u i).val = 2 * (i.val - m) + (1 - (u ⟨i.val - m, by omega⟩).val) := by
        dsimp only [wordPerm, Equiv.coe_fn_mk, wordPermFun]
        rw [dite_eq_right hi1, dite_eq_left hi2]
      rw [congrArg (fun z => u z) hr₀, ite_eq_right hmod, hlhs]
      by_cases hu : u ⟨i.val - m, by omega⟩ = 1
      · rw [ite_eq_left hu]
        change 2 * (i.val - m) + (1 - (u ⟨i.val - m, by omega⟩).val) =
          2 * ((wordPerm hmN (fun _ => 0) i).val / 2)
        rw [hbase, hu, Fin.val_one]
        omega
      · rw [ite_eq_right hu, hbase, fin2_val_eq_zero_of_ne_one hu]
    · have hbase : (wordPerm hmN (fun _ => 0) i).val = i.val := by
        dsimp only [wordPerm, Equiv.coe_fn_mk, wordPermFun]
        rw [dite_eq_right hi1, dite_eq_right hi2]
      have hnot : ¬ (wordPerm hmN (fun _ => 0) i).val < 2 * m := by omega
      rw [dite_eq_right hnot, hbase]
      dsimp only [wordPerm, Equiv.coe_fn_mk, wordPermFun]
      rw [dite_eq_right hi1, dite_eq_right hi2]

private theorem sign_wordPerm {m N : ℕ} (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) :
    (Equiv.Perm.sign (wordPerm hmN u) : ℤ) =
      (∏ r : Fin m, if u r = 1 then (-1 : ℤ) else 1) * (basePermSign hmN : ℤ) := by
  rw [wordPerm_eq_swapPrefix_mul_base hmN u, map_mul, Units.val_mul, basePermSign,
    sign_swapPrefix hmN u m le_rfl]

private theorem zsmul_prod_list_ofFn {A : Type*} [Ring A]
    {n : ℕ} (s : Fin n → ℤ) (f : Fin n → A) :
    (List.ofFn fun i => s i • f i).prod = (∏ i : Fin n, s i) • (List.ofFn f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => s i.succ) (fun i => f i.succ),
      Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, smul_mul_assoc, mul_smul_comm,
      mul_smul]

private def detProjRowSign {m N : ℕ} (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) (i : Fin N) : ℤ :=
  (if i.val = 0 then (basePermSign hmN : ℤ) else 1) *
    (if h : m ≤ i.val ∧ i.val < 2 * m then
      if u ⟨i.val - m, by omega⟩ = 1 then (-1 : ℤ) else 1
    else 1)

private theorem detProjEntry_eq_rowSign_smul_permProjEntry (K : Type*) [CommRing K] {m N : ℕ}
    (hmN : 2 * m ≤ N) (u : Fin m → Fin 2) (i : Fin N) :
    detProjEntry K m N hmN (finProdFinEquiv (i, wordPerm hmN u i)) =
      detProjRowSign hmN u i • permProjEntry K m N (finProdFinEquiv (i, wordPerm hmN u i)) := by
  simp only [detProjEntry, permProjEntry, detProjRowSign, Equiv.symm_apply_apply, mul_smul]
  congr 1
  by_cases hi1 : i.val < m
  · have hnot : ¬ (m ≤ i.val ∧ i.val < 2 * m) := fun h => by
      have := h.1
      omega
    rw [dite_eq_right hnot, one_smul, ite_eq_left hi1, ite_eq_left hi1]
  · by_cases hi2 : i.val < 2 * m
    · have hmi : m ≤ i.val ∧ i.val < 2 * m := ⟨by omega, hi2⟩
      rw [dite_eq_left hmi, ite_eq_right hi1, ite_eq_right hi1, ite_eq_left hi2, ite_eq_left hi2]
      have hw_val :
          (wordPerm hmN u i).val = 2 * (i.val - m) + (1 - (u ⟨i.val - m, by omega⟩).val) := by
        dsimp only [wordPerm, Equiv.coe_fn_mk, wordPermFun]
        rw [dite_eq_right hi1, dite_eq_left hi2]
      rw [hw_val]
      rcases h_ur : u ⟨i.val - m, by omega⟩ with ⟨b, hb⟩
      interval_cases b
      · simp
      · have h1 : (⟨1, hb⟩ : Fin 2) = 1 := rfl
        simp [h1]
    · have hnot : ¬ (m ≤ i.val ∧ i.val < 2 * m) := fun h => hi2 h.2
      rw [dite_eq_right hnot, one_smul, ite_eq_right hi1, ite_eq_right hi1,
        ite_eq_right hi2, ite_eq_right hi2]

private theorem prod_detProjRowSign {m N : ℕ} (hN : 0 < N) (hmN : 2 * m ≤ N)
    (u : Fin m → Fin 2) :
    (∏ i : Fin N, detProjRowSign hmN u i) =
      (basePermSign hmN : ℤ) * (∏ r : Fin m, if u r = 1 then (-1 : ℤ) else 1) := by
  dsimp only [detProjRowSign]
  rw [prod_mul_distrib]
  congr 1
  · rw [prod_eq_single (⟨0, hN⟩ : Fin N)]
    · simp
    · intro i _ hi0
      have hval : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      simp [hval]
    · intro h
      exact absurd (mem_univ _) h
  · let embSecond : Fin m ↪ Fin N :=
      ⟨fun r => ⟨m + r.val, by omega⟩, fun r₁ r₂ h => by
        have hval := congrArg Fin.val h
        dsimp only at hval
        exact Fin.ext (by omega)⟩
    have hembSecond (r : Fin m) : (embSecond r).val = m + r.val := rfl
    rw [← prod_subset (subset_univ (univ.map embSecond)), prod_map]
    · refine prod_congr rfl fun r _ => ?_
      have hcond : m ≤ (embSecond r).val ∧ (embSecond r).val < 2 * m := by
        rw [hembSecond]
        exact ⟨Nat.le_add_right m r.val, by omega⟩
      rw [dite_eq_left hcond]
      have hsub : (⟨(embSecond r).val - m, by omega⟩ : Fin m) = r :=
        Fin.ext (by simp only [hembSecond]; omega)
      rw [hsub]
    · intro i _ hnot
      have hcond : ¬ (m ≤ i.val ∧ i.val < 2 * m) := by
        rintro ⟨h1, h2⟩
        exact hnot (mem_map.2
          ⟨⟨i.val - m, by omega⟩, mem_univ _, Fin.ext (by simp only [hembSecond]; omega)⟩)
      rw [dite_eq_right hcond]

private theorem sign_wordPerm_mul_prod_detProjRowSign {m N : ℕ} (hN : 0 < N) (hmN : 2 * m ≤ N)
    (u : Fin m → Fin 2) :
    (Equiv.Perm.sign (wordPerm hmN u) : ℤ) * (∏ i : Fin N, detProjRowSign hmN u i) = 1 := by
  rw [sign_wordPerm hmN u, prod_detProjRowSign hN hmN u]
  have hbase_sq : (basePermSign hmN : ℤ) * (basePermSign hmN : ℤ) = 1 := by
    rcases Int.units_eq_one_or (basePermSign hmN) with h | h <;> simp [h]
  have hprod_sq :
      (∏ r : Fin m, if u r = 1 then (-1 : ℤ) else 1) *
        (∏ r : Fin m, if u r = 1 then (-1 : ℤ) else 1) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun r _ => ?_
    split_ifs <;> norm_num
  calc ((∏ r : Fin m, if u r = 1 then (-1 : ℤ) else 1) * (basePermSign hmN : ℤ)) *
        ((basePermSign hmN : ℤ) * (∏ r : Fin m, if u r = 1 then (-1 : ℤ) else 1))
      = ((basePermSign hmN : ℤ) * (basePermSign hmN : ℤ)) *
          ((∏ r : Fin m, if u r = 1 then (-1 : ℤ) else 1) *
            (∏ r : Fin m, if u r = 1 then (-1 : ℤ) else 1)) := by ring
    _ = 1 * 1 := by rw [hbase_sq, hprod_sq]
    _ = 1 := one_mul 1

/-- **Unconditional `{0, 1, ±X₀, ±X₁}` projection of `cayleyDeterminant` onto `doubled`**: over
every commutative ring `K` (including `char K = 2`) and every `2 * m ≤ N`, substituting
`detProjEntry K m N hmN` into `cayleyDeterminant K N` yields `doubled K (Fin 2) m`. -/
theorem lift_detProjEntry_cayleyDeterminant (K : Type*) [CommRing K] {m N : ℕ}
    (hmN : 2 * m ≤ N) :
    FreeAlgebra.lift K (detProjEntry K m N hmN) (cayleyDeterminant K N) =
      doubled K (Fin 2) m := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : m = 0 := by omega
    rw [cayleyDeterminant, doubled_eq_sum]
    simp
  rw [cayleyDeterminant, map_sum, doubled_eq_sum, sum_perm_eq_sum_wordPerm hmN]
  · refine sum_congr rfl fun u _ => ?_
    simp only [map_zsmul, lift_lift_ofFn, permWord_apply]
    simp_rw [detProjEntry_eq_rowSign_smul_permProjEntry K hmN u]
    rw [zsmul_prod_list_ofFn, smul_smul, sign_wordPerm_mul_prod_detProjRowSign hN hmN u, one_smul,
      ← lift_lift_ofFn (K := K)]
    exact lift_permProjEntry_wordPerm K hmN u
  · intro σ hnot
    simp only [map_zsmul, lift_lift_ofFn, permWord_apply]
    suffices h0 :
        (List.ofFn fun i : Fin N => detProjEntry K m N hmN (finProdFinEquiv (i, σ i))).prod = 0 by
      rw [h0, smul_zero]
    refine prod_proj_eq_zero_of_not_mem_wordPerm hmN (detProjEntry K m N hmN)
      (fun i j hne => ?_) hnot
    refine proj_core_ne_zero_bounds (a₀ := ι K 0) (a₁ := ι K 1) (b₀ := -ι K 1) (b₁ := ι K 0)
      (c := (1 : FreeAlgebra K (Fin 2))) fun h0 => hne ?_
    simp only [detProjEntry, Equiv.symm_apply_apply]
    rw [h0, smul_zero]

/-! ### Circuit specialization wrappers via `Circuit.comp` -/

/-- Any circuit computing `noncommPermanent K N` (`2 * m ≤ N`) specializes via `2` constant gates
(`0` and `1`) to a circuit of size `c.size + 2` computing `doubled K (Fin 2) m`. -/
theorem exists_doubled_circuit_of_noncommPermanent {K : Type*} [CommSemiring K] {m N : ℕ}
    (hmN : 2 * m ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = noncommPermanent K N) :
    ∃ c' : Circuit (arithSignature K) 2 1,
      c'.noncommPolynomial 0 = doubled K (Fin 2) m ∧ c'.size = c.size + 2 := by
  let p0 : Program (arithSignature K) 2 1 := Program.empty.gate ⟨.const 0, Fin.elim0⟩
  let p1 : Program (arithSignature K) 2 2 := p0.gate ⟨.const 1, Fin.elim0⟩
  let sel (idx : Fin (N * N)) : Wire 2 2 :=
    let (row, col) := finProdFinEquiv.symm idx
    let i := row.val
    let j := col.val
    if i < m then
      if j = 2 * i then .input 0
      else if j = 2 * i + 1 then .input 1
      else .gate 0
    else if i < 2 * m then
      let r := i - m
      if j = 2 * r then .input 1
      else if j = 2 * r + 1 then .input 0
      else .gate 0
    else
      if j = i then .gate 1 else .gate 0
  let gad : Circuit (arithSignature K) 2 (N * N) := ⟨p1, sel⟩
  refine ⟨c.comp gad, ?_, Nat.add_comm 2 c.size⟩
  let I := arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin 2)))
  have hp1_0 : p1.eval I (ι K) 0 = 0 := by
    change p1.eval I (ι K) (Fin.castSucc (Fin.last 0)) = 0
    dsimp only [p1, p0, I]
    rw [Program.eval_gate_castSucc, Program.eval_gate_last]
    simp [Line.eval, arithInterpretationWith]
  have hp1_1 : p1.eval I (ι K) 1 = 1 := by
    change p1.eval I (ι K) (Fin.last 1) = 1
    dsimp only [p1, I]
    rw [Program.eval_gate_last]
    simp [Line.eval, arithInterpretationWith]
  have hgad : gad.eval I (ι K) = permProjEntry K m N := by
    funext idx
    change p1.trace I (ι K) (sel idx) = permProjEntry K m N idx
    rcases hrc : finProdFinEquiv.symm idx with ⟨row, col⟩
    simp only [sel, permProjEntry, hrc]
    split_ifs <;> simp [Program.trace, hp1_0, hp1_1]
  rw [Circuit.noncommPolynomial_eq_eval, Circuit.eval_comp, hgad, ← c.lift_noncommPolynomial, hc,
    lift_permProjEntry_noncommPermanent K hmN]

private def detProjGadgetProg (K : Type*) [CommRing K] : Program (arithSignature K) 2 5 :=
  let p0 : Program (arithSignature K) 2 1 := Program.empty.gate ⟨.const 0, Fin.elim0⟩
  let p1 : Program (arithSignature K) 2 2 := p0.gate ⟨.const 1, Fin.elim0⟩
  let p2 : Program (arithSignature K) 2 3 := p1.gate ⟨.const (-1), Fin.elim0⟩
  let p3 : Program (arithSignature K) 2 4 := p2.gate ⟨.mul, ![.gate 2, .input 0]⟩
  p3.gate ⟨.mul, ![.gate 2, .input 1]⟩

private theorem detProjGadgetProg_eval (K : Type*) [CommRing K] :
    let I := arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin 2)))
    let p4 := detProjGadgetProg K
    p4.eval I (ι K) 0 = 0 ∧ p4.eval I (ι K) 1 = 1 ∧ p4.eval I (ι K) 2 = -1 ∧
      p4.eval I (ι K) 3 = -ι K 0 ∧ p4.eval I (ι K) 4 = -ι K 1 := by
  let I := arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin 2)))
  let p0 : Program (arithSignature K) 2 1 := Program.empty.gate ⟨.const 0, Fin.elim0⟩
  let p1 : Program (arithSignature K) 2 2 := p0.gate ⟨.const 1, Fin.elim0⟩
  let p2 : Program (arithSignature K) 2 3 := p1.gate ⟨.const (-1), Fin.elim0⟩
  let p3 : Program (arithSignature K) 2 4 := p2.gate ⟨.mul, ![.gate 2, .input 0]⟩
  let p4 : Program (arithSignature K) 2 5 := p3.gate ⟨.mul, ![.gate 2, .input 1]⟩
  have hp2_2 : p2.eval I (ι K) 2 = -1 := by
    change p2.eval I (ι K) (Fin.last 2) = -1
    rw [Program.eval_gate_last]
    simp [Line.eval, I]
  have hp3_2 : p3.eval I (ι K) 2 = -1 := by
    change p3.eval I (ι K) (Fin.castSucc (Fin.last 2)) = -1
    rw [Program.eval_gate_castSucc]
    exact hp2_2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change p4.eval I (ι K)
        (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 0))))) = 0
    simp only [p4, p3, p2, p1, p0, Program.eval_gate_castSucc, Program.eval_gate_last]
    simp [Line.eval, I]
  · change p4.eval I (ι K) (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 1)))) = 1
    simp only [p4, p3, p2, p1, Program.eval_gate_castSucc, Program.eval_gate_last]
    simp [Line.eval, I]
  · change p4.eval I (ι K) (Fin.castSucc (Fin.castSucc (Fin.last 2))) = -1
    simp only [p4, p3, Program.eval_gate_castSucc]
    exact hp2_2
  · change p4.eval I (ι K) (Fin.castSucc (Fin.last 3)) = -ι K 0
    rw [Program.eval_gate_castSucc]
    dsimp only [p3]
    rw [Program.eval_gate_last, Line.eval]
    change p2.eval I (ι K) 2 * ι K 0 = -ι K 0
    rw [hp2_2]
    simp
  · change p4.eval I (ι K) (Fin.last 4) = -ι K 1
    dsimp only [p4]
    rw [Program.eval_gate_last, Line.eval]
    change p3.eval I (ι K) 2 * ι K 1 = -ι K 1
    rw [hp3_2]
    simp

private def detPickX0 (flip : Bool) : Wire 2 5 := if flip then .gate 3 else .input 0
private def detPickX1 (flip : Bool) : Wire 2 5 := if flip then .gate 4 else .input 1
private def detPickOne (flip : Bool) : Wire 2 5 := if flip then .gate 2 else .gate 1

private def detProjGadget (K : Type*) [CommRing K] {m N : ℕ} (hmN : 2 * m ≤ N) :
    Circuit (arithSignature K) 2 (N * N) :=
  let negB : Bool := decide ((basePermSign hmN : ℤ) = -1)
  ⟨detProjGadgetProg K, fun idx =>
    let (row, col) := finProdFinEquiv.symm idx
    let i := row.val
    let j := col.val
    if i < m then
      if j = 2 * i then detPickX0 (decide (i = 0) && negB)
      else if j = 2 * i + 1 then detPickX1 (decide (i = 0) && negB)
      else .gate 0
    else if i < 2 * m then
      let r := i - m
      if j = 2 * r then detPickX1 (!(decide (i = 0) && negB))
      else if j = 2 * r + 1 then detPickX0 (decide (i = 0) && negB)
      else .gate 0
    else
      if j = i then detPickOne (decide (i = 0) && negB) else .gate 0⟩

private theorem detProjGadget_eval (K : Type*) [CommRing K] {m N : ℕ} (hmN : 2 * m ≤ N) :
    (detProjGadget K hmN).eval
        (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin 2)))) (ι K) =
      detProjEntry K m N hmN := by
  let I := arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin 2)))
  let p4 := detProjGadgetProg K
  let negB : Bool := decide ((basePermSign hmN : ℤ) = -1)
  obtain ⟨hp4_0, hp4_1, hp4_2, hp4_3, hp4_4⟩ := detProjGadgetProg_eval K
  have hpickX0 (flip : Bool) :
      p4.trace I (ι K) (detPickX0 flip) = (if flip then (-1 : ℤ) else 1) • ι K 0 := by
    cases flip <;> simp [detPickX0, Program.trace, p4, I, hp4_3]
  have hpickX1 (flip : Bool) :
      p4.trace I (ι K) (detPickX1 flip) = (if flip then (-1 : ℤ) else 1) • ι K 1 := by
    cases flip <;> simp [detPickX1, Program.trace, p4, I, hp4_4]
  have hpickOne (flip : Bool) :
      p4.trace I (ι K) (detPickOne flip) =
        (if flip then (-1 : ℤ) else 1) • (1 : FreeAlgebra K (Fin 2)) := by
    cases flip <;> simp [detPickOne, Program.trace, p4, I, hp4_2, hp4_1]
  have hgate0 : p4.trace I (ι K) (.gate 0) = 0 := by
    simp [Program.trace, p4, I, hp4_0]
  have hbase_or : (basePermSign hmN : ℤ) = 1 ∨ (basePermSign hmN : ℤ) = -1 := by
    rcases Int.units_eq_one_or (basePermSign hmN) with h | h <;> simp [h]
  have hflipSign (P : Prop) [Decidable P] :
      (if (decide P && negB) then (-1 : ℤ) else 1) =
        if P then (basePermSign hmN : ℤ) else 1 := by
    by_cases hP : P <;> rcases hbase_or with hbs | hbs <;> simp [hP, negB, hbs]
  have hflipSign_not (P : Prop) [Decidable P] :
      (if !(decide P && negB) then (-1 : ℤ) else 1) =
        -(if P then (basePermSign hmN : ℤ) else 1) := by
    by_cases hP : P <;> rcases hbase_or with hbs | hbs <;> simp [hP, negB, hbs]
  funext idx
  change p4.trace I (ι K) ((detProjGadget K hmN).outputs idx) = detProjEntry K m N hmN idx
  rcases hrc : finProdFinEquiv.symm idx with ⟨row, col⟩
  simp only [detProjGadget, detProjEntry, hrc]
  split_ifs <;> (
    (try rw [hpickX0])
    (try rw [hpickX1])
    (try rw [hpickOne])
    (try rw [hgate0])
    (try rw [hflipSign])
    (try rw [hflipSign_not])
    (try split_ifs)
    simp [neg_smul, smul_neg])

/-- Any circuit computing `cayleyDeterminant K N` (`2 * m ≤ N`) specializes via `5` gates
(`0, 1, -1, -X₀, -X₁`) to a circuit of size `c.size + 5` computing `doubled K (Fin 2) m`. -/
theorem exists_doubled_circuit_of_cayleyDeterminant {K : Type*} [CommRing K] {m N : ℕ}
    (hmN : 2 * m ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = cayleyDeterminant K N) :
    ∃ c' : Circuit (arithSignature K) 2 1,
      c'.noncommPolynomial 0 = doubled K (Fin 2) m ∧ c'.size = c.size + 5 := by
  refine ⟨c.comp (detProjGadget K hmN), ?_, Nat.add_comm 5 c.size⟩
  rw [Circuit.noncommPolynomial_eq_eval, Circuit.eval_comp, detProjGadget_eval K hmN,
    ← c.lift_noncommPolynomial, hc, lift_detProjEntry_cayleyDeterminant K hmN]

end PermAndDet

end Cslib.Circuits.Arithmetic
