/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ParityCheck
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Foundations.Data.ZMod.TwoSum

/-!
# Odd circuits and one extra parity check

A finite set `S` of vectors is a *zero-sum circuit* (`Cslib.Code.IsZeroSumCircuit`) when it is
nonempty, sums to zero, and no nonempty proper subset sums to zero. Over `𝔽₂ = ZMod 2` these are
exactly the inclusion-minimal linearly dependent sets of vectors.

Saglam's refinement of the folklore union-bound argument for linear codes [Saglam2027] rests on
two facts about a finite set `K` of vectors over `𝔽₂`.

* If every zero-sum subset of `K` has even size, then one more parity check maps every element
  of `K` to `1`: there is `v` with `v ⬝ᵥ x = 1` for all `x ∈ K`
  (`Cslib.Code.exists_dotProduct_eq_one_of_even`). Every odd zero-sum subset contains an odd
  circuit (`Cslib.Code.exists_isZeroSumCircuit_odd`), so it suffices that `K` contains no odd
  circuit.
* A circuit `S` spans a space of dimension at least `|S| - 1`
  (`Cslib.Code.card_sub_one_le_finrank_span`), so a uniformly random `m`-row matrix kills all of
  `S` with probability at most `2 ^ (-m (|S| - 1))`
  (`Cslib.Code.card_filter_forall_mulVec_eq_zero_mul_le`).

Counting matrices then gives: if the odd circuits `S` of a finite set `B` satisfy
`∑_S 2 ^ (-m (|S| - 1)) < 1`, some `M ∈ 𝔽₂^{m × ι}` leaves no odd circuit of `B` in its kernel,
and appending the extra row to `M` gives an `(m + 1)`-row matrix whose kernel misses `B`
(`Cslib.Code.exists_mulVec_ne_zero_of_sum_lt_one`). For `B` the nonzero words of weight less than
`d` this is a parity-check matrix of a linear code of minimum distance at least `d`
(`Cslib.Code.exists_le_minDist_parityCheckCode_of_sum_lt_one`). This is the deterministic part of
[Saglam2027, Sections 1–2]; the sum is the expected number `𝔼 Z` of odd circuits in the kernel,
bounded there by Fourier analysis (`Cslib.Code.OddCircuitFourier`).

## Main definitions

* `Cslib.Code.IsZeroSumCircuit`: a nonempty zero-sum finite set with no nonempty proper zero-sum
  subset.

## Main results

* `Cslib.Code.exists_isZeroSumCircuit_of_sum_eq_zero`,
  `Cslib.Code.exists_isZeroSumCircuit_odd`: nonempty (resp. odd) zero-sum sets contain a
  (resp. odd) circuit.
* `Cslib.Code.exists_dotProduct_eq_one_of_even`: without odd dependencies, one linear form is `1`
  on every vector.
* `Cslib.Code.card_sub_one_le_finrank_span`: the rank of a circuit.
* `Cslib.Code.card_filter_forall_mulVec_eq_zero_mul_le`: few matrices kill a circuit.
* `Cslib.Code.exists_mulVec_ne_zero_of_sum_lt_one`,
  `Cslib.Code.exists_le_minDist_parityCheckCode_of_sum_lt_one`: the odd-circuit existence
  argument.
* `Cslib.Code.card_filter_not_linearIndepOn_div_le`: Markov bound on the fraction of matrices
  whose kernel intersection with `B` is linearly dependent [Saglam2027, Remark 3.2].

## References

* [M. Saglam, *Linear codes exceeding the Gilbert–Varshamov bound*][Saglam2027], STOC 2027
  submission 1516, Sections 1–2.
-/

public section

namespace Cslib.Code

open Finset Matrix

section Circuit

variable {G : Type*} [AddCommGroup G]

/-- A *zero-sum circuit*: a nonempty finite set `S` whose elements sum to zero while no nonempty
proper subset of `S` sums to zero. Over `ZMod 2` these are the inclusion-minimal linearly dependent
sets of vectors. -/
def IsZeroSumCircuit (S : Finset G) : Prop :=
  S.Nonempty ∧ ∑ x ∈ S, x = 0 ∧ ∀ T ⊂ S, T.Nonempty → ∑ x ∈ T, x ≠ 0

theorem isZeroSumCircuit_iff {S : Finset G} :
    IsZeroSumCircuit S ↔
      S.Nonempty ∧ ∑ x ∈ S, x = 0 ∧ ∀ T ⊂ S, T.Nonempty → ∑ x ∈ T, x ≠ 0 :=
  Iff.rfl

/-- A zero-sum circuit sums to zero. -/
theorem IsZeroSumCircuit.sum_eq_zero {S : Finset G} (hS : IsZeroSumCircuit S) :
    ∑ x ∈ S, x = 0 :=
  hS.2.1

instance [DecidableEq G] : DecidablePred (IsZeroSumCircuit (G := G)) := fun S =>
  decidable_of_iff (S.Nonempty ∧ ∑ x ∈ S, x = 0 ∧ ∀ T ∈ S.ssubsets, T.Nonempty → ∑ x ∈ T, x ≠ 0)
    (by simp [IsZeroSumCircuit])

/-- **Nonempty zero-sum sets contain circuits** [Saglam2027, Section 2 and Remark 3.2]. A smallest
nonempty zero-sum subset is a circuit. -/
theorem exists_isZeroSumCircuit_of_sum_eq_zero {T : Finset G} (hTne : T.Nonempty)
    (hT : ∑ x ∈ T, x = 0) : ∃ S ⊆ T, IsZeroSumCircuit S := by
  classical
  obtain ⟨S, hS, hmin⟩ := ({S ∈ T.powerset | S.Nonempty ∧ ∑ x ∈ S, x = 0}).exists_min_image card
    ⟨T, by simp [hTne, hT]⟩
  simp only [mem_filter, mem_powerset] at hS hmin
  exact ⟨S, hS.1, hS.2.1, hS.2.2, fun U hUS hUne hU0 =>
    (card_lt_card hUS).not_ge (hmin U ⟨hUS.subset.trans hS.1, hUne, hU0⟩)⟩

/-- **Odd zero-sum sets contain odd circuits** [Saglam2027, Section 2]. A smallest odd zero-sum
subset is a circuit: removing a nonempty zero-sum proper subset would leave a smaller odd one. -/
theorem exists_isZeroSumCircuit_odd {T : Finset G} (hT : ∑ x ∈ T, x = 0) (hodd : Odd #T) :
    ∃ S ⊆ T, IsZeroSumCircuit S ∧ Odd #S := by
  classical
  obtain ⟨S, hS, hmin⟩ := ({S ∈ T.powerset | ∑ x ∈ S, x = 0 ∧ Odd #S}).exists_min_image card
    ⟨T, by simp [hT, hodd]⟩
  simp only [mem_filter, mem_powerset] at hS hmin
  refine ⟨S, hS.1, ⟨card_pos.1 hS.2.2.pos, hS.2.1, fun U hUS hUne hU0 => ?_⟩, hS.2.2⟩
  rcases Nat.even_or_odd #U with hev | hUodd
  · exact (card_lt_card (sdiff_ssubset hUS.subset hUne)).not_ge <| hmin (S \ U)
      ⟨sdiff_subset.trans hS.1, by rw [sum_sdiff_eq_sub hUS.subset, hS.2.1, hU0, sub_zero],
        card_sdiff_of_subset hUS.subset ▸ Nat.Odd.sub_even (card_le_card hUS.subset) hS.2.2 hev⟩
  · exact (card_lt_card hUS).not_ge (hmin U ⟨hUS.subset.trans hS.1, hU0, hUodd⟩)

end Circuit

section ZModTwo

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

/-- Over `𝔽₂`, a finite set in which no nonempty subset sums to zero is linearly independent. -/
theorem linearIndepOn_of_forall_sum_ne_zero {s : Finset G}
    (hs : ∀ T ⊆ s, T.Nonempty → ∑ x ∈ T, x ≠ 0) : LinearIndepOn (ZMod 2) id (s : Set G) :=
  linearIndepOn_finset_iff.2 fun a ha i hi => not_not.1 fun hai =>
    hs _ (filter_subset _ _) ⟨i, mem_filter.2 ⟨hi, hai⟩⟩
      (ForMathlib.sum_zmodTwo_smul_eq_sum_filter s a id ▸ ha)

/-- **The rank of a circuit** [Saglam2027, Section 2]. Removing one element of a zero-sum circuit
leaves a linearly independent set, so the circuit spans a space of dimension at least `|S| - 1`
(in fact exactly `|S| - 1`). -/
theorem card_sub_one_le_finrank_span {S : Finset G} (hS : IsZeroSumCircuit S) :
    #S - 1 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set G)) := by
  classical
  obtain ⟨⟨x, hx⟩, -, hmin⟩ := hS
  have := FiniteDimensional.span_finset (ZMod 2) S
  rw [← card_erase_of_mem hx,
    ← (by simp [-coe_erase] : Fintype.card ↑((S.erase x : Finset G) : Set G) = #(S.erase x)),
    ← finrank_span_eq_card (linearIndepOn_of_forall_sum_ne_zero fun T hT =>
      hmin T (hT.trans_ssubset (erase_ssubset hx)))]
  exact Submodule.finrank_mono (Submodule.span_mono (by simp [Set.subset_def]))

end ZModTwo

section Vectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **One extra parity check** [Saglam2027, Section 2]. If every zero-sum subset of a finite set
`K` of vectors over `𝔽₂` has even size, then some vector `v` has `v ⬝ᵥ x = 1` for every `x ∈ K`:
the all-ones row lies in the row space of the matrix whose columns are the elements of `K`. -/
theorem exists_dotProduct_eq_one_of_even {K : Finset (ι → ZMod 2)}
    (hK : ∀ T ⊆ K, ∑ x ∈ T, x = 0 → Even #T) : ∃ v : ι → ZMod 2, ∀ x ∈ K, v ⬝ᵥ x = 1 := by
  classical
  let M : Matrix ι K (ZMod 2) := Matrix.of fun i x => (x : ι → ZMod 2) i
  have ⟨v, hv⟩ : (fun _ : K => (1 : ZMod 2)) ∈ LinearMap.range M.transpose.mulVecLin := by
    rw [← BitString.orthogonal_ker_mulVecLin, BitString.mem_orthogonal]
    intro a ha
    have hsum : ∑ x ∈ (univ.filter fun x : K => a x ≠ 0).image Subtype.val, x = 0 := by
      rw [sum_image fun _ _ _ _ h => Subtype.ext h, ← ForMathlib.sum_zmodTwo_smul_eq_sum_filter]
      exact funext fun i => by simpa [M, mulVec, dotProduct, mul_comm] using congr_fun ha i
    have hev := card_image_of_injective (univ.filter fun x : K => a x ≠ 0) Subtype.val_injective ▸
      hK _ (image_subset_iff.2 fun (x : K) _ => x.property) hsum
    simpa [dotProduct, ForMathlib.sum_zmodTwo_eq_card_filter, ZMod.natCast_eq_zero_iff_even]
  exact ⟨v, fun x hx => by simpa [M, mulVec, dotProduct_comm] using congr_fun hv ⟨x, hx⟩⟩

/-- **Few matrices kill a circuit** [Saglam2027, Section 2]. At most a `2 ^ (-m (|S| - 1))`
fraction of the matrices with `m` rows over `𝔽₂` kill every vector of a zero-sum circuit `S`. -/
theorem card_filter_forall_mulVec_eq_zero_mul_le {S : Finset (ι → ZMod 2)} (hS : IsZeroSumCircuit S)
    (m : ℕ) :
    #{M : Matrix (Fin m) ι (ZMod 2) | ∀ x ∈ S, M *ᵥ x = 0} * 2 ^ (m * (#S - 1)) ≤
      2 ^ (m * Fintype.card ι) := by
  classical
  let B : Matrix S ι (ZMod 2) := Matrix.of Subtype.val
  rw [card_filter_forall_mulVec_eq_zero,
    show #{r : ι → ZMod 2 | ∀ x ∈ S, r ⬝ᵥ x = 0} = #{r : ι → ZMod 2 | B *ᵥ r = 0} from
      congrArg card <| filter_congr fun r _ => by simp [B, funext_iff, mulVec, dotProduct_comm],
    pow_mul', pow_mul', ← mul_pow]
  refine Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ?_)).trans_eq
    (card_ker_mul_two_pow_rank B)) m
  rw [← finrank_span_range_row, show Set.range B.row = ↑S from Subtype.range_coe]
  exact card_sub_one_le_finrank_span hS

/-- Double-counting bound for any family `C` of zero-sum circuits: summing over all `m`-row
matrices the number of circuits in `C` killed by `M` gives at most
`2 ^ (m * |ι|) * ∑_{S ∈ C} 2 ^ (-m (|S| - 1))`. -/
private theorem sum_card_filter_circuit_le (C : Finset (Finset (ι → ZMod 2)))
    (hC : ∀ S ∈ C, IsZeroSumCircuit S) (m : ℕ) :
    (∑ M : Matrix (Fin m) ι (ZMod 2), (#{S ∈ C | ∀ x ∈ S, M *ᵥ x = 0} : ℝ)) ≤
      2 ^ (m * Fintype.card ι) * ∑ S ∈ C, ((2 : ℝ) ^ m)⁻¹ ^ (#S - 1) := by
  classical
  simp_rw [card_filter, Nat.cast_sum]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun S hS => ?_
  rw [← Nat.cast_sum, ← card_filter, inv_pow, ← pow_mul, le_mul_inv_iff₀ (by positivity)]
  exact_mod_cast card_filter_forall_mulVec_eq_zero_mul_le (hC S hS) m

omit [DecidableEq ι] in
/-- **The odd-circuit existence argument** [Saglam2027, Sections 1–2]. Let `B` be a finite set of
vectors over `𝔽₂`. If its odd zero-sum circuits `S` satisfy `∑_S 2 ^ (-m (|S| - 1)) < 1`, then
some `(m + 1)`-row matrix `H` maps every element of `B` to a nonzero vector.

The sum bounds the expected number of odd circuits of `B` inside the kernel of a uniformly random
`m`-row matrix `M`. Some `M` therefore has none, and then every zero-sum subset of `B ∩ ker M` is
even, so one extra row `v` with `v ⬝ᵥ x = 1` on `B ∩ ker M` completes `H`. The hypothesis forces
`0 ∉ B`, as `{0}` is an odd circuit. -/
theorem exists_mulVec_ne_zero_of_sum_lt_one (B : Finset (ι → ZMod 2)) (m : ℕ)
    (h : ∑ S ∈ B.powerset with IsZeroSumCircuit S ∧ Odd #S, ((2 : ℝ) ^ m)⁻¹ ^ (#S - 1) < 1) :
    ∃ H : Matrix (Fin (m + 1)) ι (ZMod 2), ∀ x ∈ B, H *ᵥ x ≠ 0 := by
  classical
  set C := {S ∈ B.powerset | IsZeroSumCircuit S ∧ Odd #S}
  obtain ⟨M, -, hM⟩ := exists_lt_of_sum_lt_card_mul (s := Finset.univ)
    (f := fun M : Matrix (Fin m) ι (ZMod 2) => (#{S ∈ C | ∀ x ∈ S, M *ᵥ x = 0} : ℝ)) (c := 1) <| by
      rw [card_univ, show (Fintype.card (Matrix (Fin m) ι (ZMod 2)) : ℝ) =
          2 ^ (m * Fintype.card ι) by
        change ((Fintype.card (Fin m → ι → ZMod 2) : ℕ) : ℝ) = _
        simp [ZMod.card, ← pow_mul, mul_comm]]
      exact (sum_card_filter_circuit_le C (fun S hS => (mem_filter.1 hS).2.1) m).trans_lt <|
        mul_lt_mul_of_pos_left h (by positivity)
  have hZ := filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.lt_one_iff.1 (by exact_mod_cast hM)))
  obtain ⟨v, hv⟩ := exists_dotProduct_eq_one_of_even (K := {x ∈ B | M *ᵥ x = 0}) fun T hT hT0 =>
    by_contra fun hodd =>
      let ⟨_, hST, hS, hSodd⟩ := exists_isZeroSumCircuit_odd hT0 (Nat.not_even_iff_odd.1 hodd)
      hZ (mem_filter.2 ⟨mem_powerset.2 fun x hx => (mem_filter.1 (hT (hST hx))).1,
        hS, hSodd⟩) fun x hx => (mem_filter.1 (hT (hST hx))).2
  refine ⟨Matrix.of (vecCons v fun i => M i), fun x hx h0 => (one_ne_zero : (1 : ZMod 2) ≠ 0) ?_⟩
  rw [← hv x (mem_filter.2 ⟨hx, funext fun i => by simpa [mulVec] using congr_fun h0 i.succ⟩)]
  simpa [mulVec] using congr_fun h0 0

open Classical in
/-- **Linear independence failure bound** [Saglam2027, Remark 3.2]. For any finite set `B` of
vectors over `𝔽₂`, the fraction of `m`-row matrices `M` for which `K = {x ∈ B | M *ᵥ x = 0}` is
not linearly independent over `𝔽₂` is at most `∑_{S ⊆ B circuit} 2 ^ (-m (|S| - 1))`. -/
theorem card_filter_not_linearIndepOn_div_le (B : Finset (ι → ZMod 2)) (m : ℕ) :
    (#{M : Matrix (Fin m) ι (ZMod 2) |
        ¬ LinearIndepOn (ZMod 2) id
          (({x ∈ B | M *ᵥ x = 0} : Finset (ι → ZMod 2)) : Set (ι → ZMod 2))} : ℝ) /
      2 ^ (m * Fintype.card ι) ≤
    ∑ S ∈ B.powerset with IsZeroSumCircuit S, ((2 : ℝ) ^ m)⁻¹ ^ (#S - 1) := by
  set C := {S ∈ B.powerset | IsZeroSumCircuit S}
  rw [div_le_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (sum_card_filter_circuit_le C (fun S hS => (mem_filter.1 hS).2) m)
  rw [← Nat.cast_sum, card_filter]
  refine Nat.cast_le.2 (sum_le_sum fun M _ => ?_)
  split_ifs with hdep
  · exact Nat.zero_le _
  · by_contra! h0
    have hZ := filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.lt_one_iff.1 h0))
    exact hdep <| linearIndepOn_of_forall_sum_ne_zero fun T hTK hTne hT0 =>
      let ⟨_, hST, hSc⟩ := exists_isZeroSumCircuit_of_sum_eq_zero hTne hT0
      hZ (mem_filter.2 ⟨mem_powerset.2 fun x hx => (mem_filter.1 (hTK (hST hx))).1, hSc⟩)
        fun x hx => (mem_filter.1 (hTK (hST hx))).2

/-- **Codes from the odd-circuit argument** [Saglam2027, Sections 1–2]. If the odd zero-sum
circuits `S` among the nonzero words of weight less than `d` satisfy
`∑_S 2 ^ (-m (|S| - 1)) < 1`, then some `(m + 1)`-row parity-check matrix over `𝔽₂` defines a
linear code of minimum distance at least `d`, with at least `2 ^ (|ι| - (m + 1))` codewords. -/
theorem exists_le_minDist_parityCheckCode_of_sum_lt_one (d m : ℕ)
    (h : ∑ S ∈ ({x : ι → ZMod 2 | x ≠ 0 ∧ hammingNorm x < d} : Finset _).powerset
      with IsZeroSumCircuit S ∧ Odd #S, ((2 : ℝ) ^ m)⁻¹ ^ (#S - 1) < 1) :
    ∃ H : Matrix (Fin (m + 1)) ι (ZMod 2),
      (d : ℕ∞) ≤ minDist (parityCheckCode H : Set (ι → ZMod 2)) ∧
        2 ^ (Fintype.card ι - (m + 1)) ≤ Nat.card (parityCheckCode H) := by
  obtain ⟨H, hH⟩ := exists_mulVec_ne_zero_of_sum_lt_one _ m h
  exact ⟨H, (le_minDist_iff_hammingNorm _).2 fun x hx hx0 => not_lt.1 fun hlt =>
      hH x (by simp [hx0, Nat.cast_lt.1 hlt]) (mem_parityCheckCode.1 hx),
    by simpa [ZMod.card] using pow_sub_le_card_parityCheckCode H⟩

end Vectors

end Cslib.Code
