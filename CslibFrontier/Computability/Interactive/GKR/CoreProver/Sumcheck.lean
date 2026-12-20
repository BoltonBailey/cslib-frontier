/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.Protocol
public import CslibFrontier.Computability.Interactive.GKR.TableEvaluation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Interactive.GKR.LinePoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import CslibFrontier.Tactic.PolyTime

/-!
# Division-free honest GKR sumcheck round polynomial

Computes the 3 coefficients (degree `≤ 2`) of `Sumcheck.roundPoly (C.summand i W_i z) r` modulo
`max p 1` without division (`Cslib.Interactive.GKR.sumcheckRoundCoeffs`), proves exact algebraic
agreement over `ZMod p` (`ofNatCoeffList_sumcheckRoundCoeffs`), and establishes its padded
polynomial-time certificate (`exists_computableInPolyTime_sumcheckRoundCoeffs_of_padded`).

## Main definitions

* `Cslib.Interactive.GKR.SumcheckRoundQuery`, `Cslib.Interactive.GKR.encSumcheckRoundQuery`:
  padded sumcheck round-polynomial query record and encoding.
* `Cslib.Interactive.GKR.sumcheckRoundCoeffs`: 3-coefficient honest GKR sumcheck round polynomial.

## Main results

* `Cslib.Interactive.GKR.ofNatCoeffList_sumcheckRoundCoeffs`: `sumcheckRoundCoeffs` computes the
  exact honest GKR sumcheck round polynomial.
* `Cslib.Interactive.GKR.exists_computableInPolyTime_sumcheckRoundCoeffs_of_padded`: polynomial-time
  padded evaluation agreeing with `sumcheckRoundCoeffs` whenever the unary size pad dominates the
  two layer sizes `2 ^ kIn` and `2 ^ kOut`.
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-! ### Division-free honest GKR sumcheck round polynomial -/

/-- Padded query for computing the 3 coefficients of a GKR sumcheck round polynomial modulo
`max modulus 1` under unary size pad `pad`. -/
structure SumcheckRoundQuery (I : Type) where
  /-- Circuit-family index. -/
  index : I
  /-- Input layer index `i`. -/
  layer : ℕ
  /-- Bit-width of input layer `i`. -/
  kIn : ℕ
  /-- Bit-width of output layer `i + 1`. -/
  kOut : ℕ
  /-- Field modulus. -/
  modulus : ℕ
  /-- Evaluated values of layer `i`. -/
  table : List ℕ
  /-- Layer-`i + 1` evaluation point `z`. -/
  point : List ℕ
  /-- Sumcheck challenges received so far for layer `i`. -/
  challenges : List ℕ
  /-- Unary size pad dominating `2 ^ kIn` and `2 ^ kOut`. -/
  pad : ℕ

/-- Tuple encoding of `SumcheckRoundQuery I`, encoding `kIn`, `kOut`, and `pad` in unary and
`layer` and `modulus` in binary. -/
enc_structure encSumcheckRoundQuery (I : Type) (encI : I ↪ List Bool) :
    SumcheckRoundQuery I where
  index : encI,
  layer : encNat,
  kIn : encUnary,
  kOut : encUnary,
  modulus : encNat,
  table : encNatList,
  point : encNatList,
  challenges : encNatList,
  pad : encUnary

/-- Linear evaluations `((L0, L1), (R0, R1))` of the two `valuePoly` halves for a wiring triple
`(uBits, vBits)` at challenges `ch` modulo `max p 1`. -/
private def sumcheckLinearCoeffs (p kIn : ℕ) (tbl ch : List ℕ) (uBits vBits : List Bool)
    (vIdx : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let m := max p 1
  let j := ch.length
  let L0 :=
    if j < kIn then
      evalTableMLEMod p kIn tbl (ch ++ 0 :: (uBits.drop (j + 1)).map Bool.toNat)
    else evalTableMLEMod p kIn tbl (ch.take kIn)
  let L1 :=
    if j < kIn then
      subModNat p (evalTableMLEMod p kIn tbl (ch ++ 1 :: (uBits.drop (j + 1)).map Bool.toNat)) L0
    else 0
  let R0 :=
    if j < kIn then tbl.getD vIdx 0 % m
    else
      let j' := j - kIn
      evalTableMLEMod p kIn tbl (ch.drop kIn ++ 0 :: (vBits.drop (j' + 1)).map Bool.toNat)
  let R1 :=
    if j < kIn then 0
    else
      let j' := j - kIn
      subModNat p
        (evalTableMLEMod p kIn tbl (ch.drop kIn ++ 1 :: (vBits.drop (j' + 1)).map Bool.toNat)) R0
  ((L0, L1), (R0, R1))

/-- Combine the gate flags, linear half-evaluations, indicator weight, and current bit into
coefficient `coeffIdx ∈ {0, 1, 2}` modulo `max p 1`. -/
private def sumcheckCombineCoeff (p : ℕ) (isAdd isMul uvBit : Bool)
    (coeffIdx weight L0 L1 R0 R1 : ℕ) : ℕ :=
  let m := max p 1
  let add0 := if isAdd then (L0 + R0) % m else 0
  let add1 := if isAdd then (L1 + R1) % m else 0
  let mul0 := if isMul then (L0 * R0) % m else 0
  let mul1 := if isMul then (L0 * R1 + L1 * R0) % m else 0
  let A0 := (add0 + mul0) % m
  let A1 := (add1 + mul1) % m
  if uvBit then
    match coeffIdx with
    | 0 => 0
    | 1 => (weight * A0) % m
    | _ => (weight * A1) % m
  else
    match coeffIdx with
    | 0 => (weight * A0) % m
    | 1 => (weight * subModNat p A1 A0) % m
    | _ => (weight * subModNat p 0 A1) % m

/-- Coefficient `coeffIdx` (`0`, `1`, or `2`) of the contribution of bit-label triple
`(aBits, uBits, vBits)` to the GKR sumcheck round polynomial modulo `max q.modulus 1`. -/
private def sumcheckTripleCoeffBits {I : Type} (wiring : WiringQuery I → Bool)
    (q : SumcheckRoundQuery I) (coeffIdx : ℕ) (aBits uBits vBits : List Bool) (vIdx : ℕ) : ℕ :=
  let m := max q.modulus 1
  let isAdd := wiring ⟨q.index, .add, q.layer, aBits, uBits, vBits⟩
  let isMul := wiring ⟨q.index, .mul, q.layer, aBits, uBits, vBits⟩
  if !(isAdd || isMul) then 0
  else
    let uvBits := uBits ++ vBits
    let j := q.challenges.length
    let zWeight := evalIndicatorMod q.modulus aBits q.point
    let chWeight := evalIndicatorMod q.modulus (uvBits.take j) q.challenges
    let weight := (zWeight * chWeight) % m
    let lr := sumcheckLinearCoeffs q.modulus q.kIn q.table q.challenges uBits vBits vIdx
    sumcheckCombineCoeff q.modulus isAdd isMul (uvBits.getD j false) coeffIdx weight
      lr.1.1 lr.1.2 lr.2.1 lr.2.2

/-- Coefficient `coeffIdx` of wiring triple `t` modulo `max q.modulus 1`. -/
private def sumcheckTripleCoeff {I : Type} (wiring : WiringQuery I → Bool)
    (q : SumcheckRoundQuery I) (coeffIdx t : ℕ) : ℕ :=
  let n := 2 ^ q.kIn
  sumcheckTripleCoeffBits wiring q coeffIdx
    (binaryWord q.kOut (t / n / n)) (binaryWord q.kIn (t / n % n)) (binaryWord q.kIn (t % n))
    (t % n)

/-- Single coefficient `d ∈ {0, 1, 2}` of the honest GKR sumcheck round polynomial. -/
private def sumcheckRoundCoeff {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (i p : ℕ) (W z ch : List ℕ) (d : ℕ) : ℕ :=
  let kIn := (C ι).width i
  let kOut := (C ι).width (i + 1)
  rangeModSum (sumcheckTripleCoeff wiring ⟨ι, i, kIn, kOut, p, W, z, ch, 0⟩ d)
    (max p 1) (2 ^ kOut * 2 ^ kIn * 2 ^ kIn)

/-- Compute the 3 coefficients `[c₀, c₁, c₂]` (modulo `max p 1`) of the honest GKR sumcheck round
polynomial for layer `i`, table `W`, layer-`i + 1` point `z`, and challenges `ch`. -/
def sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (i p : ℕ) (W z ch : List ℕ) : List ℕ :=
  [0, 1, 2].map fun d => sumcheckRoundCoeff C wiring ι i p W z ch d

theorem length_sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) (W z ch : List ℕ) :
    (sumcheckRoundCoeffs C wiring ι i p W z ch).length = 3 := by
  simp [sumcheckRoundCoeffs]

theorem mem_sumcheckRoundCoeffs_lt {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) (W z ch : List ℕ) {c : ℕ}
    (hc : c ∈ sumcheckRoundCoeffs C wiring ι i p W z ch) : c < max p 1 := by
  simp only [sumcheckRoundCoeffs, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨_, _, rfl⟩ := hc
  exact rangeModSum_lt _ (by omega) _

/-! ### Algebraic correctness of `sumcheckRoundCoeffs` -/

/-- Univariate evaluation map substituting `r` on `< j`, `X` at `j`, and Boolean `b` on `> j`. -/
private noncomputable def roundPhi {R : Type*} [CommRing R] {n j : ℕ} (r : Fin j → R)
    (b : Fin (n - (j + 1)) → Bool) : Fin n → Polynomial R := fun l =>
  if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
  else if h' : l.val = j then Polynomial.X
  else Polynomial.C (if b ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)

/-- Suffix of Boolean assignment `uv` above coordinate `j`. -/
private def suffixBits {n j : ℕ} (uv : Fin n → Bool) : Fin (n - (j + 1)) → Bool :=
  fun m => uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩

private theorem aeval_C_comp {R : Type*} [CommRing R] {σ : Type*}
    (f : σ → R) (P : MvPolynomial σ R) :
    MvPolynomial.aeval (Polynomial.C ∘ f) P = Polynomial.C (MvPolynomial.eval f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_indicatorAt_mul_phi {R : Type*} [CommRing R] {kIn j : ℕ}
    (hj : j < kIn + kIn) (r : Fin j → R) (u v : Fin kIn → Bool)
    (b : Fin (kIn + kIn - (j + 1)) → Bool) :
    let uv := Fin.append u v
    MvPolynomial.aeval (roundPhi r b)
        (indicatorAt (R := R) (Fin.castAdd kIn) u * indicatorAt (R := R) (Fin.natAdd kIn) v) =
      if b = suffixBits uv then
        Polynomial.C (∏ l : Fin j, WireLit.litFactor (uv ⟨l.val, by omega⟩) (r l)) *
          (if uv ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X)
      else 0 := by
  intro uv
  have hprod : MvPolynomial.aeval (roundPhi r b)
      (indicatorAt (R := R) (Fin.castAdd kIn) u * indicatorAt (R := R) (Fin.natAdd kIn) v) =
      ∏ l : Fin (kIn + kIn), if uv l then roundPhi r b l else 1 - roundPhi r b l := by
    rw [map_mul, indicatorAt, indicatorAt, map_prod, map_prod, Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun m _ => ?_
    · simp only [uv, Fin.append_left]
      cases u m <;> simp
    · simp only [uv, Fin.append_right]
      cases v m <;> simp
  rw [hprod]
  by_cases hb : b = suffixBits uv
  · subst hb
    simp only [↓reduceIte]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin (kIn + kIn) => l.val < j),
      ← Finset.prod_filter_mul_prod_filter_not
        (Finset.univ.filter fun l : Fin (kIn + kIn) => ¬l.val < j) (fun l => l.val = j)]
    have hlt : ∏ l ∈ Finset.univ.filter (fun l : Fin (kIn + kIn) => l.val < j),
        (if uv l then roundPhi r (suffixBits uv) l else 1 - roundPhi r (suffixBits uv) l) =
        Polynomial.C (∏ l : Fin j, WireLit.litFactor (uv ⟨l.val, by omega⟩) (r l)) := by
      rw [map_prod]
      refine Finset.prod_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun m _ => ⟨⟨m.val, by omega⟩, by simp [m.isLt], rfl⟩) fun l hl => ?_
      have hlj : l.val < j := (Finset.mem_filter.mp hl).2
      simp only [roundPhi, hlj, ↓reduceDIte, WireLit.litFactor]
      cases uv l <;> simp
    have heq : Finset.filter (fun l : Fin (kIn + kIn) => l.val = j)
        (Finset.filter (fun l : Fin (kIn + kIn) => ¬l.val < j) Finset.univ) = {⟨j, hj⟩} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hgt : ∏ l ∈ Finset.filter (fun l : Fin (kIn + kIn) => ¬l.val = j)
        (Finset.filter (fun l : Fin (kIn + kIn) => ¬l.val < j) Finset.univ),
        (if uv l then roundPhi r (suffixBits uv) l else 1 - roundPhi r (suffixBits uv) l) = 1 := by
      refine Finset.prod_eq_one fun l hl => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hlLt := l.isLt
      have hidx : (⟨j + 1 + (l.val - (j + 1)), by omega⟩ : Fin (kIn + kIn)) = l :=
        Fin.ext (Nat.add_sub_of_le (by omega))
      simp only [roundPhi, hl.1, hl.2, ↓reduceDIte, suffixBits, hidx]
      cases uv l <;> simp
    rw [hlt, heq, Finset.prod_singleton, hgt, mul_one]
    simp [roundPhi]
  · simp only [hb, ↓reduceIte]
    obtain ⟨m, hm⟩ := Classical.not_forall.mp fun hall => hb (funext hall)
    have hmLt := m.isLt
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j + 1 + m.val, by omega⟩) ?_
    have hsub : (⟨j + 1 + m.val - (j + 1), by omega⟩ : Fin (kIn + kIn - (j + 1))) = m :=
      Fin.ext (by simp)
    simp only [roundPhi, show ¬ j + 1 + m.val < j by omega, ↓reduceDIte,
      show ¬ j + 1 + m.val = j by omega, hsub]
    cases hb' : b m <;> cases huv : uv ⟨j + 1 + m.val, by omega⟩ <;> simp_all [suffixBits]

private theorem evalIndicatorMod_take_append {p kIn j : ℕ} [NeZero p] (hj : j < kIn + kIn)
    (u v : Fin kIn → Bool) (ch : List ℕ) :
    ((evalIndicatorMod p ((List.ofFn u ++ List.ofFn v).take j) ch : ℕ) : ZMod p) =
      ∏ l : Fin j, WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (vecOfList p j ch l) := by
  let pref : Fin j → Bool := fun l => Fin.append u v ⟨l.val, by omega⟩
  have htake : (List.ofFn u ++ List.ofFn v).take j = List.ofFn pref := by
    rw [← List.ofFn_fin_append]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hj.le]
    · intro idx _ _; simp only [List.getElem_take, List.getElem_ofFn, pref]
  rw [htake, natCast_evalIndicatorMod, eval_indicatorPoly_apply]
  rfl

private theorem aeval_valuePoly_linear {p kIn : ℕ} [Fact p.Prime] (W ch : List ℕ)
    (hj : ch.length < kIn + kIn) (u v : Fin kIn → Bool) :
    let φ := roundPhi (vecOfList p ch.length ch) (suffixBits (Fin.append u v))
    let lr := sumcheckLinearCoeffs p kIn W ch (List.ofFn u) (List.ofFn v)
      (binaryValue (List.ofFn v))
    MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) (tableFn p kIn W)) =
        Polynomial.C (lr.1.1 : ZMod p) + Polynomial.C (lr.1.2 : ZMod p) * Polynomial.X ∧
      MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) (tableFn p kIn W)) =
        Polynomial.C (lr.2.1 : ZMod p) + Polynomial.C (lr.2.2 : ZMod p) * Polynomial.X ∧
      (lr.1.2 : ZMod p) * (lr.2.2 : ZMod p) = 0 := by
  intro φ lr
  have hvp {e : Fin kIn → Fin (kIn + kIn)} :
      MvPolynomial.aeval φ (LayeredCircuit.valuePoly e (tableFn p kIn W)) =
        MvPolynomial.aeval (φ ∘ e) (multilinearExtension (tableFn p kIn W)) := by
    simp [LayeredCircuit.valuePoly, multilinearExtension, indicatorAt, indicatorPoly,
      map_sum, map_mul, map_prod, apply_ite]
  rw [hvp, hvp]
  by_cases hlt : ch.length < kIn
  · have hφL : φ ∘ Fin.castAdd kIn = fun m =>
        if h : m.val < ch.length then Polynomial.C (vecOfList p ch.length ch ⟨m.val, h⟩)
        else if m.val = ch.length then Polynomial.X
        else Polynomial.C (if u m then 1 else 0) := funext fun m => by
      simp only [Function.comp_apply, φ, roundPhi, Fin.val_castAdd]
      by_cases h1 : m.val < ch.length
      · simp [h1]
      · by_cases h2 : m.val = ch.length
        · simp [h2]
        · have hidx : (⟨ch.length + 1 + (m.val - (ch.length + 1)), by omega⟩ : Fin (kIn + kIn)) =
              Fin.castAdd kIn m := Fin.ext (Nat.add_sub_of_le (by omega))
          simp [h1, h2, suffixBits, hidx, Fin.append_left]
    have hφR : φ ∘ Fin.natAdd kIn = Polynomial.C ∘ (bitPoint v : Fin kIn → ZMod p) :=
      funext fun m => by
        have hidx : (⟨ch.length + 1 + (kIn + m.val - (ch.length + 1)), by omega⟩ :
            Fin (kIn + kIn)) = Fin.natAdd kIn m := Fin.ext (Nat.add_sub_of_le (by omega))
        simp only [Function.comp_apply, φ, roundPhi, Fin.val_natAdd,
          show ¬ kIn + m.val < ch.length by omega, ↓reduceDIte,
          show ¬ kIn + m.val = ch.length by omega, suffixBits, hidx, Fin.append_right,
          bitPoint, bitVal]
    exact ⟨by simpa only [hφL, lr, sumcheckLinearCoeffs, hlt, ↓reduceIte] using
        aeval_multilinearExtension_slice W ch hlt u,
      by simp [hφR, aeval_C_comp, eval_multilinearExtension, lr, sumcheckLinearCoeffs, hlt,
          max_eq_left (Nat.Prime.one_le Fact.out), tableFn, ZMod.natCast_mod],
      by simp [lr, sumcheckLinearCoeffs, hlt]⟩
  · have hdropLen : (ch.drop kIn).length = ch.length - kIn := List.length_drop
    have hφL : φ ∘ Fin.castAdd kIn = Polynomial.C ∘ vecOfList p kIn (ch.take kIn) := funext fun m =>
      by simp [φ, roundPhi, vecOfList, List.getD_eq_getElem?_getD, show m.val < ch.length by omega]
    have hφR : φ ∘ Fin.natAdd kIn = fun m =>
        if h : m.val < (ch.drop kIn).length then
          Polynomial.C (vecOfList p (ch.drop kIn).length (ch.drop kIn) ⟨m.val, h⟩)
        else if m.val = (ch.drop kIn).length then Polynomial.X
        else Polynomial.C (if v m then 1 else 0) := funext fun m => by
      simp only [Function.comp_apply, φ, roundPhi, Fin.val_natAdd]
      by_cases h1 : kIn + m.val < ch.length
      · simp only [h1, show m.val < (ch.drop kIn).length by omega, ↓reduceDIte,
          vecOfList, List.getD_eq_getElem?_getD, List.getElem?_drop]
      · by_cases h2 : kIn + m.val = ch.length
        · simp only [h1, show ¬ m.val < (ch.drop kIn).length by omega, eq_true h2,
            eq_true (show m.val = (ch.drop kIn).length by omega), ↓reduceDIte, ↓reduceIte]
        · have hidx : (⟨ch.length + 1 + (kIn + m.val - (ch.length + 1)), by omega⟩ :
              Fin (kIn + kIn)) = Fin.natAdd kIn m := Fin.ext (Nat.add_sub_of_le (by omega))
          simp only [h1, h2, show ¬ m.val < (ch.drop kIn).length by omega,
            show m.val ≠ (ch.drop kIn).length by omega, ↓reduceDIte, ↓reduceIte,
            suffixBits, hidx, Fin.append_right]
    exact ⟨by simpa only [hφL, aeval_C_comp, lr, sumcheckLinearCoeffs, hlt, ↓reduceIte,
          Nat.cast_zero, map_zero, zero_mul, add_zero] using
        congrArg Polynomial.C (natCast_evalTableMLEMod (p := p) (k := kIn) W (ch.take kIn)).symm,
      by simpa only [hφR, lr, sumcheckLinearCoeffs, hlt, ↓reduceIte, hdropLen] using
        aeval_multilinearExtension_slice W (ch.drop kIn) (by omega) v,
      by simp [lr, sumcheckLinearCoeffs, hlt]⟩

private theorem ofNatCoeffList_three {p : ℕ} (a b c : ℕ) :
    Polynomial.ofNatCoeffList p [a, b, c] =
      Polynomial.C (a : ZMod p) + Polynomial.C (b : ZMod p) * Polynomial.X +
        Polynomial.C (c : ZMod p) * Polynomial.X ^ 2 := by
  simp only [Polynomial.ofNatCoeffList, List.map_cons, List.map_nil, Polynomial.ofCoeffList_cons,
    Polynomial.ofCoeffList_nil, mul_zero, add_zero]
  ring

private theorem linear_mul_linear_of_mul_eq_zero {R : Type*} [CommRing R] {a₀ a₁ b₀ b₁ : R}
    (h0 : a₁ * b₁ = 0) :
    (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) *
      (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X) =
      Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X := by
  have hX2 : (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) = 0 := by
    rw [show (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) =
      Polynomial.C (a₁ * b₁) * Polynomial.X ^ 2 by rw [map_mul]; ring, h0, map_zero, zero_mul]
  calc _ = Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X +
        (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) := by
          simp only [map_add, map_mul]; ring
    _ = _ := by rw [hX2, add_zero]

private theorem sumcheckTripleCoeffBits_poly {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) [Fact p.Prime]
    (W z ch : List ℕ) (hj : ch.length < (C ι).width i + (C ι).width i)
    (a : Fin ((C ι).width (i + 1)) → Bool) (u v : Fin ((C ι).width i) → Bool)
    (hw : ∀ g, wiring ⟨ι, g, i, List.ofFn a, List.ofFn u, List.ofFn v⟩ =
      (C ι).isWiring g i a u v) :
    let kIn := (C ι).width i
    let kOut := (C ι).width (i + 1)
    let q : SumcheckRoundQuery I := ⟨ι, i, kIn, kOut, p, W, z, ch, 0⟩
    let φ := roundPhi (vecOfList p ch.length ch) (suffixBits (Fin.append u v))
    let Wf := tableFn p kIn W
    let zf := vecOfList p kOut z
    Polynomial.ofNatCoeffList p
        ([0, 1, 2].map fun d =>
          sumcheckTripleCoeffBits wiring q d (List.ofFn a) (List.ofFn u) (List.ofFn v)
            (binaryValue (List.ofFn v))) =
      Polynomial.C (MvPolynomial.eval zf (indicatorPoly a)) *
        Polynomial.C (∏ l : Fin ch.length,
          WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (vecOfList p ch.length ch l)) *
        (if Fin.append u v ⟨ch.length, hj⟩ then Polynomial.X else 1 - Polynomial.X) *
        ((if (C ι).isWiring .add i a u v then
            MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) Wf) +
              MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) Wf)
          else 0) +
         (if (C ι).isWiring .mul i a u v then
            MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) Wf) *
              MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) Wf)
          else 0)) := by
  intro kIn kOut q φ Wf zf
  have hm : max p 1 = p := max_eq_left (Nat.Prime.pos Fact.out)
  have hbit : (List.ofFn u ++ List.ofFn v).getD ch.length false =
      Fin.append u v ⟨ch.length, hj⟩ := by
    rw [← List.ofFn_fin_append]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte, Option.getD_some]
  have hadd := hw .add
  have hmul := hw .mul
  simp only [List.map_cons, List.map_nil, ofNatCoeffList_three]
  cases hA : (C ι).isWiring .add i a u v <;> cases hM : (C ι).isWiring .mul i a u v
  · simp [sumcheckTripleCoeffBits, q, hadd, hmul, hA, hM]
  all_goals
    obtain ⟨hL, hR, hLR0⟩ := aeval_valuePoly_linear (p := p) W ch hj u v
    rw [hL, hR, linear_mul_linear_of_mul_eq_zero hLR0]
    dsimp only [sumcheckTripleCoeffBits, sumcheckCombineCoeff, q]
    rw [hadd, hmul, hA, hM, hm, hbit, ← natCast_evalIndicatorMod a z,
      ← evalIndicatorMod_take_append hj u v ch]
    cases (Fin.append u v ⟨ch.length, hj⟩) <;>
      simp only [Bool.or_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, natCast_subModNat,
        map_mul, map_add, map_sub, map_zero, add_zero, zero_add] <;> ring

private theorem wiringPoly_eq_sum_triples {I : Type} (C : I → LayeredCircuit) (ι : I)
    (g : Gate) (i p : ℕ) [Fact p.Prime] (z : Fin ((C ι).width (i + 1)) → ZMod p) :
    let kIn := (C ι).width i
    (C ι).wiringPoly g i z =
      ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
        if (C ι).isWiring g i a u v then
          MvPolynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
            (indicatorAt (Fin.castAdd kIn) u * indicatorAt (Fin.natAdd kIn) v)
        else 0 := by
  intro kIn
  rw [LayeredCircuit.wiringPoly]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single ((C ι).left i a)]
  · rw [Finset.sum_eq_single ((C ι).right i a)]
    · by_cases hg : (C ι).gate i a = g <;> simp [kIn, LayeredCircuit.isWiring, hg]
    · intro v _ hv; simp [LayeredCircuit.isWiring, hv.symm]
    · simp
  · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [LayeredCircuit.isWiring, hu.symm]
  · simp

private theorem roundPoly_summand_eq_sum_triples {I : Type} (C : I → LayeredCircuit) (ι : I)
    (i p : ℕ) [Fact p.Prime] (W : (Fin ((C ι).width i) → Bool) → ZMod p)
    (z : Fin ((C ι).width (i + 1)) → ZMod p) {j : ℕ} (hj : j < (C ι).width i + (C ι).width i)
    (r : Fin j → ZMod p) :
    let kIn := (C ι).width i
    let φ (u v : Fin kIn → Bool) := roundPhi r (suffixBits (Fin.append u v))
    Sumcheck.roundPoly ((C ι).summand i W z) r =
      ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
        Polynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
          Polynomial.C (∏ l : Fin j,
            WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (r l)) *
          (if Fin.append u v ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X) *
          ((if (C ι).isWiring .add i a u v then
              MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) +
                MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
            else 0) +
           (if (C ι).isWiring .mul i a u v then
              MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) *
                MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
            else 0)) := by
  classical
  intro kIn φ
  have hterm (b' : Fin (kIn + kIn - (j + 1)) → Bool) :
      MvPolynomial.aeval (roundPhi r b') ((C ι).summand i W z) =
        ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
          Polynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
            MvPolynomial.aeval (roundPhi r b')
              (indicatorAt (R := ZMod p) (Fin.castAdd kIn) u *
                indicatorAt (R := ZMod p) (Fin.natAdd kIn) v) *
            ((if (C ι).isWiring .add i a u v then
                MvPolynomial.aeval (roundPhi r b') (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) +
                  MvPolynomial.aeval (roundPhi r b') (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
              else 0) +
             (if (C ι).isWiring .mul i a u v then
                MvPolynomial.aeval (roundPhi r b') (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) *
                  MvPolynomial.aeval (roundPhi r b') (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
              else 0)) := by
    simp only [LayeredCircuit.summand, wiringPoly_eq_sum_triples, map_add, map_mul, map_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_
    cases (C ι).isWiring .add i a u v <;> cases (C ι).isWiring .mul i a u v <;>
      simp [kIn, Polynomial.algebraMap_eq]
    ring
  rw [Sumcheck.roundPoly]
  change (∑ b', MvPolynomial.aeval (roundPhi r b') ((C ι).summand i W z)) = _
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (suffixBits (Fin.append u v))]
  · rw [aeval_indicatorAt_mul_phi hj r u v (suffixBits (Fin.append u v)),
      ite_eq_left_iff.mpr fun h => absurd rfl h]
    simp only [φ, mul_assoc]
  · intro b' _ hb'
    rw [aeval_indicatorAt_mul_phi hj r u v b', ite_eq_right_iff.mpr fun h => absurd h hb']
    simp
  · simp

/-- `sumcheckRoundCoeffs` computes the exact honest GKR sumcheck round polynomial for layer `i`. -/
theorem ofNatCoeffList_sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) [Fact p.Prime]
    (W z ch : List ℕ) (hj : ch.length < (C ι).width i + (C ι).width i)
    (hw : ∀ g (a : Fin ((C ι).width (i + 1)) → Bool) (u v : Fin ((C ι).width i) → Bool),
      wiring ⟨ι, g, i, List.ofFn a, List.ofFn u, List.ofFn v⟩ = (C ι).isWiring g i a u v) :
    Polynomial.ofNatCoeffList p (sumcheckRoundCoeffs C wiring ι i p W z ch) =
      Sumcheck.roundPoly
        ((C ι).summand i (tableFn p ((C ι).width i) W) (vecOfList p ((C ι).width (i + 1)) z))
        (vecOfList p ch.length ch) := by
  set kIn := (C ι).width i
  set kOut := (C ι).width (i + 1)
  set n := 2 ^ kIn
  set m := 2 ^ kOut
  let q : SumcheckRoundQuery I := ⟨ι, i, kIn, kOut, p, W, z, ch, 0⟩
  let termPoly (aBits uBits vBits : List Bool) : Polynomial (ZMod p) :=
    Polynomial.ofNatCoeffList p ([0, 1, 2].map fun d =>
      sumcheckTripleCoeffBits wiring q d aBits uBits vBits (binaryValue vBits))
  have hlhs : Polynomial.ofNatCoeffList p (sumcheckRoundCoeffs C wiring ι i p W z ch) =
      ∑ t ∈ Finset.range (m * n * n),
        termPoly (binaryWord kOut (t / n / n)) (binaryWord kIn (t / n % n))
          (binaryWord kIn (t % n)) := by
    simp only [sumcheckRoundCoeffs, List.map_cons, List.map_nil, ofNatCoeffList_three,
      sumcheckRoundCoeff, natCast_rangeModSum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [termPoly, List.map_cons, List.map_nil, ofNatCoeffList_three, sumcheckTripleCoeff,
      q, n, kIn, kOut, binaryValue_binaryWord]
  have hpair : ∀ (a b : ℕ) (f : ℕ → ℕ → Polynomial (ZMod p)),
      (∑ t ∈ Finset.range (a * b), f (t / b) (t % b)) =
        ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, f x y := fun a b f => by
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact (finProdFinEquiv.symm.sum_comp fun t : Fin a × Fin b => f t.1.val t.2.val).trans
      (Fintype.sum_prod_type _)
  rw [hlhs, roundPoly_summand_eq_sum_triples C ι i p _ _ hj]
  rw [hpair (m * n) n (fun au vIdx =>
      termPoly (binaryWord kOut (au / n)) (binaryWord kIn (au % n)) (binaryWord kIn vIdx)),
    hpair m n (fun aIdx uIdx => ∑ vIdx ∈ Finset.range n,
      termPoly (binaryWord kOut aIdx) (binaryWord kIn uIdx) (binaryWord kIn vIdx)),
    sum_binaryWord kOut (fun aBits => ∑ uIdx ∈ Finset.range n, ∑ vIdx ∈ Finset.range n,
      termPoly aBits (binaryWord kIn uIdx) (binaryWord kIn vIdx))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_binaryWord kIn (fun uBits => ∑ vIdx ∈ Finset.range n,
    termPoly (List.ofFn a) uBits (binaryWord kIn vIdx))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_binaryWord kIn (fun vBits => termPoly (List.ofFn a) (List.ofFn u) vBits)]
  exact Finset.sum_congr rfl fun v _ =>
    sumcheckTripleCoeffBits_poly C wiring ι i p W z ch hj a u v (fun g => hw g a u v)

/-! ### Padded polynomial-time sumcheck round polynomial -/

section PaddedPolyTime

open ComputableInPolyTime

attribute [local fun_prop] binaryWord_polyTime binary_max'

@[local fun_prop]
private theorem bitsGetD_false {α : Type} {enc : α ↪ List Bool}
    {l : α → List Bool} {i : α → ℕ} (hl : ComputableInPolyTime l enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => (l x)[i x]?.getD false) enc encBool := by
  simpa only [List.getD_eq_getElem?_getD] using bitsGetDWithInput hl hi false

private theorem map_boolToNat_bits {α : Type} {enc : α ↪ List Bool} {l : α → List Bool}
    (hl : ComputableInPolyTime l enc encBits) :
    ComputableInPolyTime (fun x => (l x).map Bool.toNat) enc encNatList :=
  mapWithInput (bitsToList.comp hl) (by polytime)

private theorem sumcheckLinearCoeffs_pt {α : Type} {enc : α ↪ List Bool}
    {p kIn vIdx : α → ℕ} {tbl ch : α → List ℕ} {uBits vBits : α → List Bool}
    (hp : ComputableInPolyTime p enc encNat) (hk : ComputableInPolyTime kIn enc encUnary)
    (htbl : ComputableInPolyTime tbl enc encNatList) (hch : ComputableInPolyTime ch enc encNatList)
    (hu : ComputableInPolyTime uBits enc encBits) (hv : ComputableInPolyTime vBits enc encBits)
    (hvIdx : ComputableInPolyTime vIdx enc encNat) :
    ComputableInPolyTime
      (fun x => sumcheckLinearCoeffs (p x) (kIn x) (tbl x) (ch x) (uBits x) (vBits x) (vIdx x))
      enc (encProd (encProd encNat encNat) (encProd encNat encNat)) := by
  have huDrop : ComputableInPolyTime
      (fun x => ((uBits x).drop ((ch x).length + 1)).map Bool.toNat) enc encNatList :=
    map_boolToNat_bits (bitsDropWithInput hu (by polytime))
  have hvDrop : ComputableInPolyTime
      (fun x => ((vBits x).drop ((ch x).length - kIn x + 1)).map Bool.toNat) enc encNatList :=
    map_boolToNat_bits (bitsDropWithInput hv (by polytime))
  have hchDrop := listDropWithInput hch hk
  have hL : ∀ b : ℕ, ComputableInPolyTime
      (fun x => evalTableMLEMod (p x) (kIn x) (tbl x)
        (ch x ++ b :: ((uBits x).drop ((ch x).length + 1)).map Bool.toNat)) enc encNat := fun b =>
    evalTableMLEMod_pt hp hk htbl (by
      have _ : ComputableInPolyTime (fun _ : α => b) enc encNat := const b
      polytime)
  have hR : ∀ b : ℕ, ComputableInPolyTime
      (fun x => evalTableMLEMod (p x) (kIn x) (tbl x)
        ((ch x).drop (kIn x) ++ b :: ((vBits x).drop ((ch x).length - kIn x + 1)).map Bool.toNat))
      enc encNat := fun b =>
    evalTableMLEMod_pt hp hk htbl (by
      have _ : ComputableInPolyTime (fun _ : α => b) enc encNat := const b
      polytime)
  have hcond : ComputableInPolyTime (fun x => decide ((ch x).length < kIn x)) enc encBool := by
    polytime
  have hL0 := ite_decide hcond (hL 0) (evalTableMLEMod_pt hp hk htbl (listTakeWithInput hch hk))
  have hL1 := ite_decide hcond (computableInPolyTime_subModNat hp (hL 1) hL0) (const 0)
  have hR0 := ite_decide hcond
    (binary_mod' (listGetD_binary (encA := encNat) 0 htbl hvIdx) (binary_max' hp (const 1))) (hR 0)
  have hR1 := ite_decide hcond (const 0) (computableInPolyTime_subModNat hp (hR 1) hR0)
  exact (hL0.prod hL1).prod (hR0.prod hR1)

private theorem sumcheckCombineCoeff_pt {α : Type} {enc : α ↪ List Bool}
    {p coeffIdx weight L0 L1 R0 R1 : α → ℕ} {isAdd isMul uvBit : α → Bool}
    (hp : ComputableInPolyTime p enc encNat) (hadd : ComputableInPolyTime isAdd enc encBool)
    (hmul : ComputableInPolyTime isMul enc encBool) (huv : ComputableInPolyTime uvBit enc encBool)
    (hci : ComputableInPolyTime coeffIdx enc encUnary)
    (hwt : ComputableInPolyTime weight enc encNat) (hL0 : ComputableInPolyTime L0 enc encNat)
    (hL1 : ComputableInPolyTime L1 enc encNat) (hR0 : ComputableInPolyTime R0 enc encNat)
    (hR1 : ComputableInPolyTime R1 enc encNat) :
    ComputableInPolyTime
      (fun x => sumcheckCombineCoeff (p x) (isAdd x) (isMul x) (uvBit x) (coeffIdx x) (weight x)
        (L0 x) (L1 x) (R0 x) (R1 x)) enc encNat := by
  have hmatch : ∀ {f0 f1 f2 : α → ℕ},
      ComputableInPolyTime f0 enc encNat → ComputableInPolyTime f1 enc encNat →
      ComputableInPolyTime f2 enc encNat →
      ComputableInPolyTime (fun x => match coeffIdx x with | 0 => f0 x | 1 => f1 x | _ => f2 x)
        enc encNat := fun h0 h1 h2 =>
    (ite_decide (by polytime : ComputableInPolyTime (fun x => decide (coeffIdx x = 0)) enc encBool)
      h0 (ite_decide
        (by polytime : ComputableInPolyTime (fun x => decide (coeffIdx x = 1)) enc encBool)
        h1 h2)).of_enc_eq fun x => by
      cases coeffIdx x with
      | zero => rfl
      | succ d => cases d <;> rfl
  have hA0 : ComputableInPolyTime (fun x =>
      ((if isAdd x then (L0 x + R0 x) % max (p x) 1 else 0) +
        (if isMul x then (L0 x * R0 x) % max (p x) 1 else 0)) % max (p x) 1) enc encNat := by
    polytime
  have hA1 : ComputableInPolyTime (fun x =>
      ((if isAdd x then (L1 x + R1 x) % max (p x) 1 else 0) +
        (if isMul x then (L0 x * R1 x + L1 x * R0 x) % max (p x) 1 else 0)) %
        max (p x) 1) enc encNat := by polytime
  have hm1 := binary_max' hp (const 1)
  have hscale : ∀ {f : α → ℕ}, ComputableInPolyTime f enc encNat →
      ComputableInPolyTime (fun x => (weight x * f x) % max (p x) 1) enc encNat :=
    fun hf => binary_mod' (binary_mul' hwt hf) hm1
  unfold sumcheckCombineCoeff
  exact ite' huv (hmatch (const 0) (hscale hA0) (hscale hA1))
    (hmatch (hscale hA0) (hscale (computableInPolyTime_subModNat hp hA1 hA0))
      (hscale (computableInPolyTime_subModNat hp (const 0) hA1)))

private def paddedSumcheckRoundCoeff {I : Type} (wiringP : WiringQuery I × ℕ → Bool)
    (q : SumcheckRoundQuery I) (coeffIdx : ℕ) : ℕ :=
  let nIn := min q.pad (2 ^ q.kIn)
  let nOut := min q.pad (2 ^ q.kOut)
  rangeModSum (sumcheckTripleCoeff (fun wq => wiringP (wq, q.pad)) q coeffIdx)
    (max q.modulus 1) (nOut * nIn * nIn)

private theorem computableInPolyTime_paddedSumcheckRoundCoeff {I : Type} {encI : I ↪ List Bool}
    {wiringP : WiringQuery I × ℕ → Bool}
    (hwiring_pt :
      ComputableInPolyTime wiringP (encProd (encWiringQuery I encI encNat) encUnary) encBool) :
    ComputableInPolyTime
      (fun u : SumcheckRoundQuery I × ℕ => paddedSumcheckRoundCoeff wiringP u.1 u.2)
      (encProd (encSumcheckRoundQuery I encI) encUnary) encNat := by
  let P := (SumcheckRoundQuery I × ℕ) × ℕ
  let encP := encProd (encProd (encSumcheckRoundQuery I encI) encUnary) encNat
  have hterm : ComputableInPolyTime
      (fun p : P => sumcheckTripleCoeff (fun wq => wiringP (wq, p.1.1.pad)) p.1.1 p.1.2 p.2)
      encP encNat := by
    have hwp : ∀ g : Gate, ComputableInPolyTime
        (fun p : P => wiringP (⟨p.1.1.index, g, p.1.1.layer,
          binaryWord p.1.1.kOut (p.2 / 2 ^ p.1.1.kIn / 2 ^ p.1.1.kIn),
          binaryWord p.1.1.kIn (p.2 / 2 ^ p.1.1.kIn % 2 ^ p.1.1.kIn),
          binaryWord p.1.1.kIn (p.2 % 2 ^ p.1.1.kIn)⟩, p.1.1.pad)) encP encBool := fun g => by
      refine hwiring_pt.comp (ComputableInPolyTime.prod ?_ (by polytime))
      exact encWiringQuery_mk_polyTime I encI encNat (by polytime) (const g)
        (by polytime) (by polytime) (by polytime) (by polytime)
    have hlr : ComputableInPolyTime (fun p : P =>
        sumcheckLinearCoeffs p.1.1.modulus p.1.1.kIn p.1.1.table p.1.1.challenges
          (binaryWord p.1.1.kIn (p.2 / 2 ^ p.1.1.kIn % 2 ^ p.1.1.kIn))
          (binaryWord p.1.1.kIn (p.2 % 2 ^ p.1.1.kIn)) (p.2 % 2 ^ p.1.1.kIn))
        encP (encProd (encProd encNat encNat) (encProd encNat encNat)) :=
      sumcheckLinearCoeffs_pt (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
        (by polytime) (by polytime)
    have huvBit : ComputableInPolyTime (fun p : P =>
        (binaryWord p.1.1.kIn (p.2 / 2 ^ p.1.1.kIn % 2 ^ p.1.1.kIn) ++
          binaryWord p.1.1.kIn (p.2 % 2 ^ p.1.1.kIn)).getD p.1.1.challenges.length false)
        encP encBool := by polytime
    have hwt : ComputableInPolyTime (fun p : P =>
        (evalIndicatorMod p.1.1.modulus
            (binaryWord p.1.1.kOut (p.2 / 2 ^ p.1.1.kIn / 2 ^ p.1.1.kIn)) p.1.1.point *
          evalIndicatorMod p.1.1.modulus
            ((binaryWord p.1.1.kIn (p.2 / 2 ^ p.1.1.kIn % 2 ^ p.1.1.kIn) ++
              binaryWord p.1.1.kIn (p.2 % 2 ^ p.1.1.kIn)).take p.1.1.challenges.length)
            p.1.1.challenges) % max p.1.1.modulus 1) encP encNat := by polytime
    have hL0 := (fst encNat encNat).comp ((fst _ _).comp hlr)
    have hL1 := (snd encNat encNat).comp ((fst _ _).comp hlr)
    have hR0 := (fst encNat encNat).comp ((snd _ _).comp hlr)
    have hR1 := (snd encNat encNat).comp ((snd _ _).comp hlr)
    have hcomb := sumcheckCombineCoeff_pt
      (by polytime : ComputableInPolyTime (fun p : P => p.1.1.modulus) encP encNat)
      (hwp .add) (hwp .mul) huvBit
      (by polytime : ComputableInPolyTime (fun p : P => p.1.2) encP encUnary)
      hwt hL0 hL1 hR0 hR1
    unfold sumcheckTripleCoeff sumcheckTripleCoeffBits
    exact ite' (by polytime) (const 0) hcomb
  unfold paddedSumcheckRoundCoeff
  exact rangeModSum_pt_of_range (encI := encUnary)
    (hterm.comp ((fst _ _).prod (unary_to_binary.comp (snd _ _)))) (by polytime) (by polytime)

/-- Any polynomial-time padded wiring oracle yields a polynomial-time evaluator on
`SumcheckRoundQuery I` agreeing with `sumcheckRoundCoeffs C wiring` whenever the query carries the
true layer widths, its unary size pad dominates `2 ^ kIn` and `2 ^ kOut`, and `wiringP` agrees with
`wiring` on that layer. -/
theorem exists_computableInPolyTime_sumcheckRoundCoeffs_of_padded {I : Type}
    {encI : I ↪ List Bool} {wiringP : WiringQuery I × ℕ → Bool}
    (hwiring_pt :
      ComputableInPolyTime wiringP (encProd (encWiringQuery I encI encNat) encUnary) encBool) :
    ∃ f : SumcheckRoundQuery I → List ℕ,
      ComputableInPolyTime f (encSumcheckRoundQuery I encI) encNatList ∧
      ∀ (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool) (q : SumcheckRoundQuery I),
        q.kIn = (C q.index).width q.layer →
        q.kOut = (C q.index).width (q.layer + 1) →
        2 ^ q.kIn ≤ q.pad → 2 ^ q.kOut ≤ q.pad →
        (∀ (g : Gate) (a u v : List Bool),
          wiringP (⟨q.index, g, q.layer, a, u, v⟩, q.pad) =
            wiring ⟨q.index, g, q.layer, a, u, v⟩) →
        f q = sumcheckRoundCoeffs C wiring q.index q.layer q.modulus q.table q.point
          q.challenges := by
  let encIn := encSumcheckRoundQuery I encI
  have hsc := computableInPolyTime_paddedSumcheckRoundCoeff hwiring_pt
  have hcoeff : ∀ d : ℕ, ComputableInPolyTime
      (fun q : SumcheckRoundQuery I => paddedSumcheckRoundCoeff wiringP q d) encIn encNat :=
    fun d => hsc.comp ((ComputableInPolyTime.id' (encIn := encIn)).prod (const d))
  refine ⟨fun q => [0, 1, 2].map fun d => paddedSumcheckRoundCoeff wiringP q d,
    by
      have _ := hcoeff 0
      have _ := hcoeff 1
      have _ := hcoeff 2
      simpa only [List.map_cons, List.map_nil] using
        (by polytime : ComputableInPolyTime (fun q =>
          [paddedSumcheckRoundCoeff wiringP q 0,
           paddedSumcheckRoundCoeff wiringP q 1,
           paddedSumcheckRoundCoeff wiringP q 2]) encIn encNatList),
    fun C wiring q hkIn hkOut h1 h2 hwiring_eq => ?_⟩
  refine List.map_congr_left fun d _ => ?_
  simp only [paddedSumcheckRoundCoeff, sumcheckRoundCoeff, ← hkIn, ← hkOut,
    Nat.min_eq_right h1, Nat.min_eq_right h2]
  refine rangeModSum_congr fun t _ => ?_
  simp only [sumcheckTripleCoeff, sumcheckTripleCoeffBits,
    hwiring_eq .add _ _ _, hwiring_eq .mul _ _ _]

end PaddedPolyTime

end Cslib.Interactive.GKR
