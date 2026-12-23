/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.FieldOps.BivariateInterp
public import CslibFrontier.Computability.PolyTime.FieldOps.RothRuckenstein
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time Reed–Solomon list decoding over represented finite fields

Given pairs of evaluation points and received symbols, interpolate with multiplicity
`m`, find all roots of degree below `k`, then check agreement by Horner evaluation.
Dimension one uses an exhaustive constant check. The output consists of
constant-term-first rows padded to length `k`. We compare their
polynomials, so the choice of a kernel vector during interpolation is immaterial.

Multiplicity one gives Sudan [Sudan1997]. The integer Johnson parameters from
`Code.guruswamiSudan_johnson_ineq` give Guruswami–Sudan [GuruswamiSudan1999].
The implementation uses exhaustive field enumeration in the Roth–Ruckenstein step
[RothRuckenstein2000]. Its multi-tape bound charges the field size in unary.
-/

public section

namespace Cslib.FieldOps

open Polynomial Turing.MultiTapeTM

variable {α : Type} [DecidableEq α]

/-- List-decode at radius `e` using multiplicity `m`. An agreement count of at least
`n - e` forces a root when the weighted degree is at most `m * (n - e) - 1`. -/
@[expose] def rsDecode (ops : FieldOps α) (q k e m : ℕ) (pts : List (α × α)) : List (List α) :=
  let candidates := if k = 1 then (ops.nodeEnum q).map fun a => [a] else
    ops.rrRoots (ops.nodeEnum q) (ops.gsInterpolant m (k - 1) (m * (pts.length - e) - 1) pts) k
  candidates.filter fun cs =>
    decide (pts.length - e ≤ pts.countP fun z =>
      decide (ops.norm (ops.peval cs z.1) = ops.norm z.2))

/-- Guruswami–Sudan list decoding with multiplicity computed from the received length,
dimension and requested radius. -/
@[expose] def gsDecode (ops : FieldOps α) (q k e : ℕ) (pts : List (α × α)) : List (List α) :=
  let b := pts.length * (k - 1)
  ops.rsDecode q k e (b / ((pts.length - e) ^ 2 - b) + 1) pts

namespace Lawful

variable {F : Type*} [Field F] {ops : FieldOps α}
  {toField : α → F} {q k e m : ℕ} {pts : List (α × α)}

/-- The bound counts actual rows, including any repetitions. In dimension one the
degree weight is zero and the algorithm just checks all field constants. -/
theorem length_rsDecode_mul_le (h : ops.Lawful toField q) (k e m : ℕ) (pts : List (α × α)) :
    (ops.rsDecode q k e m pts).length * (k - 1) ≤ m * (pts.length - e) - 1 := by
  by_cases hk : k = 1
  · simp [hk]
  simp only [rsDecode, hk, ↓reduceIte]
  have hw := h.weightedDegreeLE_bivariateOfCoeffs_gsWeightedInterpolant (k - 1)
    (m * (pts.length - e) - 1) (pts.map fun p => (p.1, p.2, m))
  exact (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans
    (h.length_rrRoots_le h.nodup_map_nodeEnum _ k))).trans hw.natDegree_mul_le

variable [Fintype F] [DecidableEq F]

private theorem mem_rsDecode (h : ops.Lawful toField q) (hq : Fintype.card F = q)
    (hinj : Function.Injective fun i : Fin pts.length => toField pts[i].1)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (he : e < pts.length)
    (hsize : pts.length * (k - 1) * m * (m + 1) <
      (m * (pts.length - e) - 1 + 1) * (m * (pts.length - e) - 1 + 2)) (P : F[X]) :
    P ∈ (ops.rsDecode q k e m pts).map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧ hammingDist (fun i : Fin pts.length => P.eval (toField pts[i].1))
        (fun i => toField pts[i].2) ≤ e := by
  let Q := ops.gsInterpolant m (k - 1) (m * (pts.length - e) - 1) pts
  have agree (cs : List α) (hc : ofCoeffList (cs.map toField) = P) :
      (pts.countP fun z => decide (ops.norm (ops.peval cs z.1) = ops.norm z.2)) =
        Finset.card {i : Fin pts.length | P.eval (toField pts[i].1) = toField pts[i].2} := by
    simp only [List.countP_eq_card_filter_getElem, decide_eq_true_eq, h.norm_eq_iff,
      h.toRingLawful.toRing_peval, hc]
  have hsum := card_filter_eq_add_hammingDist
    (fun i : Fin pts.length => P.eval (toField pts[i].1)) (fun i => toField pts[i].2)
  rw [Fintype.card_fin] at hsum
  by_cases hk1 : k = 1
  · subst k
    simp only [rsDecode, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨cs, ⟨⟨a, _, rfl⟩, ha⟩, hc⟩
      rw [agree [a] hc] at ha
      refine ⟨?_, by lia⟩
      rw [← hc]
      simpa only [List.length_map, List.length_cons, List.length_nil] using
        degree_ofCoeffList_lt ([a].map toField)
    · rintro ⟨hd, he'⟩
      obtain ⟨a, ha, hval⟩ := List.mem_map.mp (h.mem_map_nodeEnum hq (P.coeff 0))
      have hc : ofCoeffList ([a].map toField) = P := by
        have hp := natDegree_le_pred_of_degree_lt hd
        simpa [ofCoeffList_cons, hval] using
          (eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by lia)).symm
      exact ⟨[a], ⟨⟨a, ha, rfl⟩, by rw [agree [a] hc]; lia⟩, hc⟩
  have hQ := h.isInterpolant_bivariateOfCoeffs_gsInterpolant_of_lt (by lia) hsize
  simp only [rsDecode, hk1, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨cs, ⟨hcs, ha⟩, hc⟩
    rw [agree cs hc] at ha
    exact ⟨by rw [← hc]; exact (h.eval_eq_zero_of_mem_rrRoots hcs).2.1, by lia⟩
  · rintro ⟨hd, hdistance⟩
    have hroot : (bivariateOfCoeffs toField Q).eval P = 0 := by
      apply Code.GuruswamiSudan.IsInterpolant.eval_eq_zero hinj hQ
        (natDegree_le_pred_of_degree_lt hd)
      exact lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos hm (Nat.sub_pos_of_lt he)) Nat.zero_lt_one)
        (Nat.mul_le_mul_left m (Nat.sub_le_iff_le_add.mpr
          (hsum.ge.trans (Nat.add_le_add le_rfl hdistance))))
    obtain ⟨cs, hcs, _, hc⟩ := h.exists_mem_rrRoots_of_eval_eq_zero
      (h.mem_map_nodeEnum hq) hQ.ne_zero hd hroot
    exact ⟨cs, ⟨hcs, by rw [agree cs hc]; lia⟩, hc⟩

/-- Sudan decoding with multiplicity one lists exactly the messages within `e` errors
when the agreement exceeds `√(2n(k-1))`. -/
theorem mem_sudanDecode_iff (h : ops.Lawful toField q) (hq : Fintype.card F = q)
    (hinj : Function.Injective fun i : Fin pts.length => toField pts[i].1)
    (hk : 1 ≤ k) (he : pts.length * (k - 1) * 2 < (pts.length - e) ^ 2) (P : F[X]) :
    P ∈ (ops.rsDecode q k e 1 pts).map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧ hammingDist (fun i : Fin pts.length => P.eval (toField pts[i].1))
        (fun i => toField pts[i].2) ≤ e := by
  have ht : e < pts.length := by
    by_contra! hn
    simp [Nat.sub_eq_zero_of_le hn] at he
  apply h.mem_rsDecode hq hinj hk le_rfl ht _ P
  rw [mul_one, one_mul, Nat.sub_add_cancel (Nat.sub_pos_of_lt ht)]
  exact he.trans_le (by rw [sq]; exact Nat.mul_le_mul_left _ (by lia))

/-- Guruswami–Sudan decoding at every integer radius strictly below the Johnson bound.
Membership is exact, including at distance `e` and for the zero polynomial. -/
theorem mem_gsDecode_iff (h : ops.Lawful toField q) (hq : Fintype.card F = q)
    (hinj : Function.Injective fun i : Fin pts.length => toField pts[i].1)
    (hk : 1 ≤ k) (he : pts.length * (k - 1) < (pts.length - e) ^ 2) (P : F[X]) :
    P ∈ (ops.gsDecode q k e pts).map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧ hammingDist (fun i : Fin pts.length => P.eval (toField pts[i].1))
        (fun i => toField pts[i].2) ≤ e := by
  obtain ⟨hm, _, hsize⟩ := Code.guruswamiSudan_johnson_ineq he
  exact h.mem_rsDecode hq hinj hk hm (by
    by_contra! hn
    simp [Nat.sub_eq_zero_of_le hn] at he) hsize P

end Lawful

/-- Framed list of pairs, each encoding the evaluation point followed by its received symbol. -/
abbrev encReceived {α : Type} (encα : α ↪ List Bool) : List (α × α) ↪ List Bool :=
  encList (encProd encα encα)

namespace IsPolyTime

open ComputableInPolyTime

variable {π γ : Type} {ops : π → FieldOps α} {encπ : π ↪ List Bool}
  {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
  {s : γ → π} {q k e m : γ → ℕ} {pts : γ → List (α × α)}

/-- Multi-tape polynomial time for the entire decoder, including the agreement filter.
The field size, dimension, error budget and multiplicity are charged in unary. -/
theorem rsDecode (h : IsPolyTime ops encπ encα) (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary)
    (he : ComputableInPolyTime e encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encReceived encα))
    (hLaw : ∀ x, ∃ (F : Type _) (_ : Field F) (toField : α → F),
      (ops (s x)).Lawful toField (q x)) :
    ComputableInPolyTime (fun x => (ops (s x)).rsDecode (q x) (k x) (e x) (m x) (pts x))
      encIn (encCoeffTable encα) := by
  have ht := unary_sub' hpts.length_list' he
  have hQ := h.gsInterpolant hs hm (unary_sub' hk (const 1))
    (unary_sub' (unary_mul' hm ht) (const 1)) hpts
  have hconst : ComputableInPolyTime
      (fun x => ((ops (s x)).nodeEnum (q x)).map fun a => [a]) encIn (encCoeffTable encα) :=
    mapWithInput (h.nodeEnum hs hq) (by polytime)
  have hcandidates := (decide_eq' hk (const 1)).ite' hconst
    (h.rrRootsNodeEnum hs hq hk hQ hLaw)
  simp only [decide_eq_true_eq] at hcandidates
  unfold FieldOps.rsDecode
  refine filterWithInput hcandidates ?_
  have hinput := fst encIn (encList encα)
  refine unary_le' (ht.comp hinput) (countPWithInput (hpts.comp hinput) ?_)
  have hrow := fst (encProd encIn (encList encα)) (encProd encα encα)
  have hz := snd (encProd encIn (encList encα)) (encProd encα encα)
  have hparam := hs.comp hrow.fst'
  exact decide_eq' (h.norm hparam (h.peval hparam hrow.snd' hz.fst')) (h.norm hparam hz.snd')

/-- Polynomial time with no supplied interpolation parameters. In particular the division
in the exact Johnson multiplicity is part of the algorithm. -/
theorem gsDecode (h : IsPolyTime ops encπ encα) (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary)
    (he : ComputableInPolyTime e encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encReceived encα))
    (hLaw : ∀ x, ∃ (F : Type _) (_ : Field F) (toField : α → F),
      (ops (s x)).Lawful toField (q x)) :
    ComputableInPolyTime (fun x => (ops (s x)).gsDecode (q x) (k x) (e x) (pts x))
      encIn (encCoeffTable encα) := by
  have hn := hpts.length_list'
  have hb := unary_mul' hn (unary_sub' hk (const 1))
  have ht := unary_sub' hn he
  unfold FieldOps.gsDecode
  refine h.rsDecode hs hq hk he ?_ hpts hLaw
  simp only [sq]
  exact unary_add' (unary_div' hb (unary_sub' (unary_mul' ht ht) hb)) (const 1)

end IsPolyTime

/-- Prime-field input. Both the prime and the code parameters can vary between runs. -/
structure RSInput where
  /-- The prime modulus. -/
  modulus : {p : ℕ // p.Prime}
  /-- Strict degree bound for messages. -/
  dimension : ℕ
  /-- Maximum Hamming distance. -/
  radius : ℕ
  /-- Evaluation points paired with the received values, represented modulo the prime. -/
  received : List (ℕ × ℕ)

/-- The prime in unary, with no proof data in the encoding. -/
abbrev encUnaryPrime : {p : ℕ // p.Prime} ↪ List Bool :=
  ⟨fun p => encUnary p.val, fun _ _ h => Subtype.ext (encUnary.injective h)⟩

/-- Framed unary modulus, dimension and radius, followed by binary point/symbol pairs. -/
enc_structure encRSInput : RSInput where
  modulus : encUnaryPrime,
  dimension : encUnary,
  radius : encUnary,
  received : (encReceived encNat)

private example (x : RSInput) : encRSInput x =
    encProd encUnary (encProd encUnary (encProd encUnary (encReceived encNat)))
      (x.modulus.val, x.dimension, x.radius, x.received) := rfl

private theorem modulus_polyTime :
    ComputableInPolyTime (fun x : RSInput => x.modulus.val) encRSInput encUnary :=
  (show ComputableInPolyTime RSInput.modulus encRSInput encUnaryPrime from by polytime).of_enc_eq
    fun _ => rfl

private theorem primeLaw (x : RSInput) :
    ∃ (F : Type) (_ : Field F) (toField : ℕ → F),
      (zmodBinOps x.modulus.val).Lawful toField x.modulus.val := by
  let _ : Fact x.modulus.val.Prime := ⟨x.modulus.property⟩
  exact ⟨ZMod x.modulus.val, inferInstance, Nat.cast, zmodBinOps_lawful⟩

/-- Uniform multi-tape polynomial time for Sudan decoding over prime fields. The field
size is unary and the coefficients are binary. -/
theorem sudanDecode_polyTime :
    ComputableInPolyTime (fun x : RSInput =>
      (zmodBinOps x.modulus.val).rsDecode x.modulus.val x.dimension x.radius 1 x.received)
      encRSInput (encCoeffTable encNat) :=
  zmodBinOps_isPolyTime.rsDecode (ComputableInPolyTime.unary_to_binary.comp modulus_polyTime)
    modulus_polyTime (by polytime) (by polytime) (ComputableInPolyTime.const 1)
    (by polytime) primeLaw

/-- Uniform multi-tape polynomial time for Guruswami–Sudan decoding over prime fields,
including the Johnson parameter choice. Field size is unary and coefficients are binary. -/
theorem gsDecode_polyTime :
    ComputableInPolyTime (fun x : RSInput =>
      (zmodBinOps x.modulus.val).gsDecode x.modulus.val x.dimension x.radius x.received)
      encRSInput (encCoeffTable encNat) :=
  zmodBinOps_isPolyTime.gsDecode (ComputableInPolyTime.unary_to_binary.comp modulus_polyTime)
    modulus_polyTime (by polytime) (by polytime) (by polytime) primeLaw

end Cslib.FieldOps
