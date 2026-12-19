/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphAdviceResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PlaceColumn
public import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AdviceColumn
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A signed binary column over one explicit finite field

The proof of Proposition 17.2 of [OpenAI2026HamiltonianPermanent] chooses all hyperplane
coefficients, cut parameters and the displacement in one finite extension of the prime field,
larger than the degree of every product of equations that the choices must avoid, with binary
length polynomial in the size of the circuit. This module fixes that extension: it is the
Galois field `graphAdviceField p m s n` of least degree over `ZMod p` with more than
`graphDisplacementFieldBudget m s n` elements. Over this field the signed coefficients in the
closure of the coefficient image give compressed graph advice whose cleared equations have a
signed binary column. The advice, written in a basis over `ZMod p`, has binary length bounded in
terms of the number of parameters and the binary lengths of `p` and of the budget.

## Main definitions

* `graphAdviceGridBits`: an explicit bound on the binary length of the displacement budget.
* `graphAdviceField`: the Galois field of least degree over `ZMod p` that exceeds the budget.
* `GraphEvaluatorAdvice.equations`: the cleared equations described by graph evaluator advice.
* `HasEffectiveGraphColumn`: some graph evaluator advice over `graphAdviceField` has cleared
  equations with a signed binary column.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.graphAdviceField_width`: the field's binary width and
  its dimension over `ZMod p` are at most the bits of `p` plus `graphAdviceGridBits`.
* `Cslib.Circuits.Arithmetic.ParseTable.HasEffectiveGraphColumn.exists_encoded_advice`: an
  effective column supplies its advice, with bounds on equation degrees and encoded lengths that
  hold for any advice over `graphAdviceField`.
* `Cslib.Circuits.Arithmetic.ParseTable.hasEffectiveGraphColumn_of_coefficientClosure`: in
  characteristic `p`, signed coefficients in the closure of the coefficient image give an
  effective column at `p`.
* `Cslib.Circuits.Arithmetic.ParseTable.exists_prime_hasEffectiveGraphColumn_of_coefficientClosure`:
  in characteristic zero they give a bounded prime that avoids a given factor and an effective
  column at that prime.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17.1, Lemma 17.1, and Section 17.2, proof of
  Proposition 17.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Turing.MultiTapeTM.Universal.Signed

/-- An explicit bound on the binary length of the displacement budget
`graphDisplacementFieldBudget m s n`, polynomial in `m`, `s` and `n`. -/
@[expose] def graphAdviceGridBits (m s n : ℕ) : ℕ :=
  let h := Fintype.card (Param m s n)
  let u := graphRationalDegreeBudget m s n * (h + 2) + 2 * n + m + h + 8
  u * (2 * h + m + 5)

/-- The binary length of the displacement budget is at most `graphAdviceGridBits`. -/
theorem clog_graphDisplacementFieldBudget_le (m s n : ℕ) :
    Nat.clog 2 (max (graphDisplacementFieldBudget m s n) 1) ≤ graphAdviceGridBits m s n := by
  let h := Fintype.card (Param m s n)
  let R := graphRationalDegreeBudget m s n
  let u := R * (h + 2) + 2 * n + m + h + 8
  let B := 2 ^ u
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hB : 2 ≤ B := (Nat.pow_le_pow_right (by decide : 0 < 2) hu : 2 ^ 1 ≤ 2 ^ u)
  have hsmall {x : ℕ} (hx : x ≤ u) : x ≤ B := hx.trans (Nat.lt_two_pow_self (n := u)).le
  have hs (a : ℕ) : B ^ a + 1 ≤ B ^ (a + 1) := by
    have hpos : 0 < B ^ a := pow_pos (by omega) _
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (B ^ a) hB]
  have hmono {a b : ℕ} (hab : a ≤ b) : B ^ a ≤ B ^ b :=
    Nat.pow_le_pow_right (by omega) hab
  apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
  change max ((h + 2) * (R * (h + 2) + 1) ^ (h + 1) + 1) 1 ≤ 2 ^ (u * (2 * h + m + 5))
  rw [pow_mul]
  have hR : R * (h + 2) + 1 ≤ B := hsmall (by dsimp [u]; omega)
  have hh : h + 2 ≤ B := hsmall (by dsimp [u]; omega)
  refine max_le ?_ (Nat.one_le_pow _ _ (by omega : 0 < B))
  have h₂ := Nat.mul_le_mul hh (Nat.pow_le_pow_left hR (h + 1))
  rw [← pow_succ'] at h₂
  exact ((Nat.add_le_add_right h₂ 1).trans (hs _)).trans (hmono (by omega))

noncomputable section

attribute [local instance] degreeIndexFintype

/-- The cleared equation of each row of the advice on its chart, displaced by the advice's
displacement for that row. -/
abbrev GraphEvaluatorAdvice.equations {m s n : ℕ} {F : Type} [Field F]
    (a : GraphEvaluatorAdvice (Param m s n) F) (i : Param m s n) :=
  (a.rows i).equation a.chart i (a.displacement i)

/-- The Galois field of least degree over `ZMod p` with more than
`graphDisplacementFieldBudget m s n` elements. -/
abbrev graphAdviceField (p m s n : ℕ) [Fact p.Prime] :=
  GaloisField p (Nat.log p (max (graphDisplacementFieldBudget m s n) 1) + 1)

/-- `graphAdviceField p m s n` has more than `D = graphDisplacementFieldBudget m s n` elements,
and at most `p * max D 1`. -/
theorem graphAdviceField_card (p m s n : ℕ) [Fact p.Prime] :
    let D := graphDisplacementFieldBudget m s n
    D < Nat.card (graphAdviceField p m s n) ∧
      Nat.card (graphAdviceField p m s n) ≤ p * max D 1 := by
  intro D
  rw [graphAdviceField, GaloisField.card _ _ (Nat.succ_ne_zero _)]
  refine ⟨(le_max_left D 1).trans_lt (Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _), ?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

/-- If `p ≤ 2 ^ P`, the binary width of `graphAdviceField p m s n` and its dimension over
`ZMod p` are both at most `P + graphAdviceGridBits m s n`. -/
theorem graphAdviceField_width {p P : ℕ} [Fact p.Prime] (m s n : ℕ) (hp : p ≤ 2 ^ P) :
    let F := graphAdviceField p m s n
    let K := P + graphAdviceGridBits m s n
    Nat.clog 2 (Nat.card F) ≤ K ∧ Module.finrank (ZMod p) F ≤ K := by
  intro F K
  have hc : Nat.card F ≤ 2 ^ K := by
    unfold K
    rw [pow_add]
    exact (graphAdviceField_card p m s n).2.trans (Nat.mul_le_mul hp
      ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mp (clog_graphDisplacementFieldBudget_le m s n)))
  refine ⟨(Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hc, ?_⟩
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card (α := ZMod p),
    ZMod.card] at hc
  exact (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans hc

/-- Some graph evaluator advice over `graphAdviceField p (n * 2) s n` has cleared equations with
a signed binary column of degree bound `2 * n`, for the basis `Module.finBasis` of the field over
`ZMod p` and the parameter numbering `eParam`. -/
def HasEffectiveGraphColumn.{v} (Q : Type*) [Fintype Q]
    {n s h : ℕ} (eParam : Param (n * 2) s n ≃ Fin h) (p : ℕ) [Fact p.Prime] : Prop :=
  let F := graphAdviceField p (n * 2) s n
  ∃ a : GraphEvaluatorAdvice (Param (n * 2) s n) F,
    HasSignedBinaryColumn.{0, v} Q (Module.finBasis (ZMod p) F) eParam
      (Equiv.refl _) a.equations (2 * n)

/-- An effective column supplies its advice, together with bounds that hold for any advice over
`graphAdviceField` when `p ≤ 2 ^ P`: the total degrees of the cleared equations sum to at most
`h * (2 * n)`, and the binary encoding of the advice and the field arithmetic advice have the
stated lengths. -/
theorem HasEffectiveGraphColumn.exists_encoded_advice.{v} {Q : Type*} [Fintype Q]
    {n s h p P : ℕ} [Fact p.Prime] {eParam : Param (n * 2) s n ≃ Fin h}
    (hc : HasEffectiveGraphColumn.{v} Q eParam p) (hp : p ≤ 2 ^ P) (hn : 1 ≤ n) :
    let m := n * 2
    let F := graphAdviceField p m s n
    let B := Module.finBasis (ZMod p) F
    let K := P + graphAdviceGridBits m s n
    let w := 5 * K
    let row := (h + 3) * (2 * w + 1)
    ∃ a : GraphEvaluatorAdvice (Param m s n) F,
      let g := a.equations
      HasSignedBinaryColumn.{0, v} Q B eParam (Equiv.refl _) g (2 * n) ∧
      (∑ i, (g i).totalDegree) ≤ h * (2 * n) ∧
      (encGraphEvaluatorAdvice (encBasisField B) a).length ≤
        2 * (Nat.clog 2 h + 1) + 1 + (2 * (h * (2 * row + 1)) + 1) + h * (2 * w + 1) ∧
      (basisArithmeticAdvice B).length ≤
        2 * (P + 1) + 1 + (K * K + 1) * (2 * (K * (2 * P + 1)) + 1) := by
  intro m F B K w row
  have he : Fintype.card (Param m s n) = h := (Fintype.card_congr eParam).trans (Fintype.card_fin h)
  obtain ⟨hK, hb⟩ := graphAdviceField_width m s n hp
  have hfield : ∀ t : F, (encBasisField B t).length ≤ w :=
    fun t => (length_encBasisField_le_card_width B t).trans (Nat.mul_le_mul_left 5 hK)
  obtain ⟨a, hcol⟩ := hc
  change GraphEvaluatorAdvice (Param m s n) F at a
  refine ⟨a, hcol, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ _ : Param m s n, 2 * n := Finset.sum_le_sum fun i _ =>
        (a.rows i).totalDegree_equation_le hn a.chart i (a.displacement i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, he, nsmul_eq_mul, Nat.cast_id]
  · have ha := length_encGraphEvaluatorAdvice_le (encBasisField B) a hfield
    simpa only [he] using ha
  · have hbase : Nat.clog 2 p ≤ P := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hp
    apply (length_basisArithmeticAdvice_le B).trans
    gcongr

/-- In characteristic `p`, if the signed coefficients lie in the Zariski closure of the
coefficient image, there is an effective column at `p`. The base field may be finite and need
not contain a graph point above the coefficients. -/
theorem hasEffectiveGraphColumn_of_coefficientClosure
    {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {Q : Type*} [Fintype Q] {n s h : ℕ} (hn : 1 ≤ n)
    (eParam : Param (n * 2) s n ≃ Fin h)
    (hclosure : (fun v : DegreeIndex (n * 2) n =>
      (((rename (wordVariable n) (polynomial n)).coeff v.val : ℤ) : K)) ∈
      zeroLocus K (vanishingIdeal K (coefficientImage K (n * 2) s n))) :
    HasEffectiveGraphColumn Q eParam p := by
  let m := n * 2
  let c (v : DegreeIndex m n) := (rename (wordVariable n) (polynomial n)).coeff v.val
  let F := graphAdviceField p m s n
  let L := AlgebraicClosure K
  let : Algebra (ZMod p) L := ZMod.algebra _ _
  let ι : F →ₐ[ZMod p] L := IsAlgClosed.lift
  obtain ⟨j, P, _, hP⟩ := exists_graph_point_of_coefficientClosure m s n c
    (coefficientClosure_baseChange (K := L) m s n c hclosure)
  obtain ⟨r, v, hcol⟩ := exists_binary_column_of_marked_graph_cut_budget (Q := Q)
    ι.toRingHom (Module.finBasis (ZMod p) F) eParam (Equiv.refl _) hn j P hP
    (graphAdviceField_card p m s n).1.le
  exact ⟨⟨j, r, v⟩, hcol⟩

/-- In characteristic zero, if the signed coefficients lie in the Zariski closure of the
coefficient image, then for every positive `E` there are a prime `p` with the stated bound that
does not divide `E` and an effective column at `p`. -/
theorem exists_prime_hasEffectiveGraphColumn_of_coefficientClosure
    {L₀ Q : Type*} [Field L₀] [CharZero L₀] [Fintype Q]
    {n s h : ℕ} (E : ℕ) (hE : 0 < E) (hn : 1 ≤ n)
    (eParam : Param (n * 2) s n ≃ Fin h)
    (hclosure : (fun v : DegreeIndex (n * 2) n =>
      (((rename (wordVariable n) (polynomial n)).coeff v.val : ℤ) : L₀)) ∈
      zeroLocus L₀ (vanishingIdeal L₀ (coefficientImage L₀ (n * 2) s n))) :
    let m := n * 2
    let h₀ := Fintype.card (Param m s n)
    let d := 2 * n - 1
    let B₀ := max 1 (max m (n * (s + 1) ^ 2))
    ∃ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      p ≤ 2 ^ (2 * (Nat.clog 2 E + B₀ * d + (d + 1) * (h₀ + 1) * (h₀ + 1) * 3 + 8)) ∧
      ¬p ∣ E ∧ HasEffectiveGraphColumn Q eParam p := by
  intro m h₀ d B₀
  let c (v : DegreeIndex m n) := (rename (wordVariable n) (polynomial n)).coeff v.val
  obtain ⟨p, hp, hpb, hpE, hcl⟩ :=
    exists_prime_preserving_coefficient_closure m s n E hn hE c hclosure
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, ?_, hpE, ?_⟩
  · simpa only [h₀, card_param] using hpb
  exact hasEffectiveGraphColumn_of_coefficientClosure hn eParam
    (hcl (AlgebraicClosure (ZMod p)))

end

end Cslib.Circuits.Arithmetic.ParseTable
