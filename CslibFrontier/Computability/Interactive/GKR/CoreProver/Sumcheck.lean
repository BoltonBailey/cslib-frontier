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
  let j := ch.length
  if j < kIn then
    let L0 := evalTableMLEMod p kIn tbl (ch ++ 0 :: (uBits.drop (j + 1)).map Bool.toNat)
    let L1 := subModNat p
      (evalTableMLEMod p kIn tbl (ch ++ 1 :: (uBits.drop (j + 1)).map Bool.toNat)) L0
    ((L0, L1), (tbl.getD vIdx 0 % max p 1, 0))
  else
    let j' := j - kIn
    let R0 := evalTableMLEMod p kIn tbl (ch.drop kIn ++ 0 :: (vBits.drop (j' + 1)).map Bool.toNat)
    let R1 := subModNat p
      (evalTableMLEMod p kIn tbl (ch.drop kIn ++ 1 :: (vBits.drop (j' + 1)).map Bool.toNat)) R0
    ((evalTableMLEMod p kIn tbl (ch.take kIn), 0), (R0, R1))

/-- Combine the gate flags, linear half-evaluations, indicator weight, and current bit into
coefficient `coeffIdx ∈ {0, 1, 2}` modulo `max p 1`. -/
private def sumcheckCombineCoeff (p : ℕ) (isAdd isMul uvBit : Bool)
    (coeffIdx weight : ℕ) (lr : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  let m := max p 1
  let A0 := ((if isAdd then (lr.1.1 + lr.2.1) % m else 0) +
    (if isMul then (lr.1.1 * lr.2.1) % m else 0)) % m
  let A1 := ((if isAdd then (lr.1.2 + lr.2.2) % m else 0) +
    (if isMul then (lr.1.1 * lr.2.2 + lr.1.2 * lr.2.1) % m else 0)) % m
  (weight * (if uvBit then [0, A0, A1]
    else [A0, subModNat p A1 A0, subModNat p 0 A1]).getD coeffIdx 0) % m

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
    sumcheckCombineCoeff q.modulus isAdd isMul (uvBits.getD j false) coeffIdx weight lr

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
  induction P using MvPolynomial.induction_on <;> simp [*]

private theorem roundPhi_suffixBits {R : Type*} [CommRing R] {n j : ℕ} (r : Fin j → R)
    (uv : Fin n → Bool) (l : Fin n) :
    roundPhi r (suffixBits uv) l =
      if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
      else if l.val = j then Polynomial.X
      else Polynomial.C (if uv l then 1 else 0) := by
  by_cases h1 : l.val < j
  · simp [roundPhi, h1]
  · by_cases h2 : l.val = j
    · simp [roundPhi, h2]
    · simp [roundPhi, suffixBits, h1, h2,
        show (⟨j + 1 + (l.val - (j + 1)), by omega⟩ : Fin n) = l from
          Fin.ext (Nat.add_sub_of_le (by omega))]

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
    · cases hm : u m <;> simp [uv, Fin.append_left, hm]
    · simp only [uv, Fin.append_right]
      cases v m <;> simp
  rw [hprod]
  by_cases hb : b = suffixBits uv
  · subst hb
    rw [ite_eq_left rfl,
      ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hj)))
        (fun l _ hl => by
          have hgt : j < l.val := by
            contrapose! hl
            exact Finset.mem_image.mpr ⟨⟨l.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          cases huv : uv l <;>
            simp [roundPhi_suffixBits, show ¬ l.val < j by omega, show l.val ≠ j by omega, huv]),
      Finset.prod_image (fun _ _ _ _ h => Fin.castLE_injective hj h), Fin.prod_univ_castSucc,
      map_prod]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun l _ => ?_)
      (by simp [show Fin.castLE hj (Fin.last j) = ⟨j, hj⟩ from Fin.ext rfl, roundPhi])
    have hidx : Fin.castLE hj l.castSucc = (⟨l.val, by omega⟩ : Fin (kIn + kIn)) := Fin.ext rfl
    simp only [hidx, roundPhi, l.isLt, ↓reduceDIte, WireLit.litFactor]
    cases uv ⟨l.val, by omega⟩ <;> simp
  · rw [ite_eq_right hb]
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hb
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j + 1 + m.val, by omega⟩) ?_
    simp only [roundPhi, show ¬ j + 1 + m.val < j by omega, show j + 1 + m.val ≠ j by omega,
      ↓reduceDIte, show (⟨j + 1 + m.val - (j + 1), by omega⟩ : Fin _) = m from Fin.ext (by simp)]
    cases hb' : b m <;> cases huv : uv ⟨j + 1 + m.val, by omega⟩ <;> simp_all [suffixBits]

private theorem evalIndicatorMod_take_append {p kIn j : ℕ} [NeZero p] (hj : j < kIn + kIn)
    (u v : Fin kIn → Bool) (ch : List ℕ) :
    ((evalIndicatorMod p ((List.ofFn u ++ List.ofFn v).take j) ch : ℕ) : ZMod p) =
      ∏ l : Fin j, WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (vecOfList p j ch l) := by
  have htake : (List.ofFn u ++ List.ofFn v).take j =
      List.ofFn (fun l : Fin j => Fin.append u v ⟨l.val, by omega⟩) := by
    rw [← List.ofFn_fin_append]
    exact List.ext_getElem (by simp [Nat.min_eq_left hj.le]) fun _ _ _ => by
      simp only [List.getElem_take, List.getElem_ofFn]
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
  · simp only [lr, sumcheckLinearCoeffs, hlt, ↓reduceIte]
    refine ⟨(congrArg (MvPolynomial.aeval · _) (funext fun m => by
          simp [φ, roundPhi_suffixBits])).trans (aeval_multilinearExtension_slice W ch hlt u),
      (congrArg (MvPolynomial.aeval · _) (funext fun m => by
        simp only [Function.comp_apply, φ, roundPhi_suffixBits, Fin.val_natAdd, Fin.append_right,
          show ¬ kIn + m.val < ch.length by omega, show kIn + m.val ≠ ch.length by omega,
          ↓reduceDIte, ↓reduceIte, bitPoint, bitVal] :
        φ ∘ Fin.natAdd kIn = Polynomial.C ∘ (bitPoint v : Fin kIn → ZMod p))).trans
        (by simp [aeval_C_comp, eval_multilinearExtension, max_eq_left (Nat.Prime.one_le Fact.out),
          tableFn, ZMod.natCast_mod]), by simp⟩
  · simp only [lr, sumcheckLinearCoeffs, hlt, ↓reduceIte]
    refine ⟨(congrArg (MvPolynomial.aeval · _) (funext fun m => by
        simp [φ, roundPhi_suffixBits, vecOfList, List.getD_eq_getElem?_getD,
          show m.val < ch.length by omega] :
        φ ∘ Fin.castAdd kIn = Polynomial.C ∘ vecOfList p kIn (ch.take kIn))).trans
        (by simpa only [aeval_C_comp, Nat.cast_zero, map_zero, zero_mul, add_zero] using
          congrArg Polynomial.C (natCast_evalTableMLEMod (p := p) (k := kIn) W (ch.take kIn)).symm),
      (congrArg (MvPolynomial.aeval · _) (funext fun m => ?_)).trans
        (by simpa only [List.length_drop] using aeval_multilinearExtension_slice W (ch.drop kIn)
              (List.length_drop.symm ▸ (by omega : ch.length - kIn < kIn)) v), by simp⟩
    simp only [Function.comp_apply, φ, roundPhi_suffixBits, Fin.val_natAdd, Fin.append_right]
    split_ifs <;> first | omega | rfl | simp [vecOfList, List.getD_eq_getElem?_getD,
      List.getElem?_drop]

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
  rw [← add_zero (Polynomial.C (a₀ * b₀) + _), ← zero_mul (Polynomial.X ^ 2),
    ← map_zero Polynomial.C, ← h0]
  simp only [map_add, map_mul]
  ring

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
  have hbit : (List.ofFn u ++ List.ofFn v).getD ch.length false =
      Fin.append u v ⟨ch.length, hj⟩ := by
    rw [← List.ofFn_fin_append]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte, Option.getD_some]
  simp only [List.map_cons, List.map_nil, ofNatCoeffList_three]
  cases hA : (C ι).isWiring .add i a u v <;> cases hM : (C ι).isWiring .mul i a u v
  · simp [sumcheckTripleCoeffBits, q, hw .add, hw .mul, hA, hM]
  all_goals
    obtain ⟨hL, hR, hLR0⟩ := aeval_valuePoly_linear (p := p) W ch hj u v
    rw [hL, hR, linear_mul_linear_of_mul_eq_zero hLR0]
    dsimp only [sumcheckTripleCoeffBits, sumcheckCombineCoeff, q]
    rw [hw .add, hw .mul, hA, hM, max_eq_left (Nat.Prime.pos Fact.out), hbit,
      ← natCast_evalIndicatorMod a z, ← evalIndicatorMod_take_append hj u v ch]
    cases (Fin.append u v ⟨ch.length, hj⟩) <;>
      simp only [Bool.or_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.getD_cons_zero, List.getD_cons_succ, ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_mul, Nat.cast_zero, natCast_subModNat,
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
  rw [Finset.sum_eq_single ((C ι).left i a)
      (fun _ _ hu => Finset.sum_eq_zero fun _ _ => by simp [LayeredCircuit.isWiring, hu.symm])
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single ((C ι).right i a)
      (fun _ _ hv => by simp [LayeredCircuit.isWiring, hv.symm])
      (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hg : (C ι).gate i a = g <;> simp [kIn, LayeredCircuit.isWiring, hg]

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
  rw [Sumcheck.roundPoly]
  change (∑ b', MvPolynomial.aeval (roundPhi r b') ((C ι).summand i W z)) = _
  simp only [LayeredCircuit.summand, wiringPoly_eq_sum_triples, map_add, map_mul, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun u _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (suffixBits (Fin.append u v))
    (fun b' _ hb' => by
      cases (C ι).isWiring .add i a u v <;> cases (C ι).isWiring .mul i a u v <;>
        simp [aeval_indicatorAt_mul_phi hj r u v b', hb'])
    (fun h => absurd (Finset.mem_univ _) h)]
  cases (C ι).isWiring .add i a u v <;> cases (C ι).isWiring .mul i a u v <;>
    simp only [Bool.false_eq_true, ↓reduceIte, map_zero, map_mul, MvPolynomial.aeval_C,
      Polynomial.algebraMap_eq, aeval_indicatorAt_mul_phi hj r u v _, zero_mul, add_zero,
      zero_add, mul_zero, φ] <;> ring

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
  let termPoly (aBits uBits vBits : List Bool) : Polynomial (ZMod p) :=
    Polynomial.ofNatCoeffList p ([0, 1, 2].map fun d =>
      sumcheckTripleCoeffBits wiring ⟨ι, i, kIn, kOut, p, W, z, ch, 0⟩ d aBits uBits vBits
        (binaryValue vBits))
  trans ∑ t ∈ Finset.range (2 ^ kOut * n * n),
      termPoly (binaryWord kOut (t / n / n)) (binaryWord kIn (t / n % n)) (binaryWord kIn (t % n))
  · simp only [sumcheckRoundCoeffs, List.map_cons, List.map_nil, ofNatCoeffList_three,
      sumcheckRoundCoeff, natCast_rangeModSum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by
      simp only [termPoly, List.map_cons, List.map_nil, ofNatCoeffList_three, sumcheckTripleCoeff,
        n, kIn, kOut, binaryValue_binaryWord]
  rw [roundPoly_summand_eq_sum_triples C ι i p _ _ hj,
    sum_range_mul_div_mod (2 ^ kOut * n) n (fun au vIdx =>
      termPoly (binaryWord kOut (au / n)) (binaryWord kIn (au % n)) (binaryWord kIn vIdx)),
    sum_binaryWord_mul kOut kIn (fun aBits uBits =>
      ∑ vIdx ∈ Finset.range n, termPoly aBits uBits (binaryWord kIn vIdx))]
  simp_rw [n, sum_binaryWord]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ =>
      sumcheckTripleCoeffBits_poly C wiring ι i p W z ch hj a u v (fun g => hw g a u v)

/-! ### Padded polynomial-time sumcheck round polynomial -/

section PaddedPolyTime

open ComputableInPolyTime

attribute [local fun_prop] binaryWord_polyTime binary_max' evalTableMLEMod_pt
  computableInPolyTime_subModNat bitsGetD_false listGetD_binary_zero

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
  have hSlice {pref : α → List ℕ} {bits : α → List Bool} {d : α → ℕ}
      (hpref : ComputableInPolyTime pref enc encNatList)
      (hbits : ComputableInPolyTime bits enc encBits)
      (hd : ComputableInPolyTime d enc encUnary) (b : ℕ) :
      ComputableInPolyTime (fun x => evalTableMLEMod (p x) (kIn x) (tbl x)
        (pref x ++ b :: ((bits x).drop (d x)).map Bool.toNat)) enc encNat := by
    have _ := map_boolToNat_bits (bitsDropWithInput hbits hd)
    have _ : ComputableInPolyTime (fun _ : α => b) enc encNat := const b
    polytime
  have hL := hSlice hch hu (by polytime :
    ComputableInPolyTime (fun x => (ch x).length + 1) enc encUnary)
  have hR := hSlice (listDropWithInput hch hk) hv (by polytime :
    ComputableInPolyTime (fun x => (ch x).length - kIn x + 1) enc encUnary)
  have hcond : ComputableInPolyTime (fun x => decide ((ch x).length < kIn x)) enc encBool := by
    polytime
  unfold sumcheckLinearCoeffs
  exact ite_decide hcond
    (prod ((hL 0).prod (computableInPolyTime_subModNat hp (hL 1) (hL 0))) (by polytime))
    (prod (by polytime) ((hR 0).prod (computableInPolyTime_subModNat hp (hR 1) (hR 0))))

private theorem sumcheckCombineCoeff_pt {α : Type} {enc : α ↪ List Bool}
    {p coeffIdx weight : α → ℕ} {isAdd isMul uvBit : α → Bool}
    {lr : α → (ℕ × ℕ) × (ℕ × ℕ)}
    (hp : ComputableInPolyTime p enc encNat) (hadd : ComputableInPolyTime isAdd enc encBool)
    (hmul : ComputableInPolyTime isMul enc encBool) (huv : ComputableInPolyTime uvBit enc encBool)
    (hci : ComputableInPolyTime coeffIdx enc encUnary)
    (hwt : ComputableInPolyTime weight enc encNat)
    (hlr : ComputableInPolyTime lr enc (encProd (encProd encNat encNat) (encProd encNat encNat))) :
    ComputableInPolyTime
      (fun x => sumcheckCombineCoeff (p x) (isAdd x) (isMul x) (uvBit x) (coeffIdx x) (weight x)
        (lr x)) enc encNat := by
  let A0 (x : α) := ((if isAdd x then ((lr x).1.1 + (lr x).2.1) % max (p x) 1 else 0) +
    (if isMul x then ((lr x).1.1 * (lr x).2.1) % max (p x) 1 else 0)) % max (p x) 1
  let A1 (x : α) := ((if isAdd x then ((lr x).1.2 + (lr x).2.2) % max (p x) 1 else 0) +
    (if isMul x then ((lr x).1.1 * (lr x).2.2 + (lr x).1.2 * (lr x).2.1) % max (p x) 1
      else 0)) % max (p x) 1
  have hA0 : ComputableInPolyTime A0 enc encNat := by polytime
  have hA1 : ComputableInPolyTime A1 enc encNat := by polytime
  have _ := computableInPolyTime_subModNat hp hA1 hA0
  have _ := computableInPolyTime_subModNat hp (const 0) hA1
  have _ : ComputableInPolyTime coeffIdx enc encNat := unary_to_binary.comp hci
  change ComputableInPolyTime (fun x => (weight x *
    (if uvBit x then [0, A0 x, A1 x]
      else [A0 x, subModNat (p x) (A1 x) (A0 x), subModNat (p x) 0 (A1 x)]).getD (coeffIdx x) 0) %
    max (p x) 1) enc encNat
  polytime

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
  let encP := encProd (encProd (encSumcheckRoundQuery I encI) encUnary) encNat
  have hterm : ComputableInPolyTime
      (fun p : (SumcheckRoundQuery I × ℕ) × ℕ =>
        sumcheckTripleCoeff (fun wq => wiringP (wq, p.1.1.pad)) p.1.1 p.1.2 p.2) encP encNat := by
    have hwp (g : Gate) : ComputableInPolyTime
        (fun p : (SumcheckRoundQuery I × ℕ) × ℕ => wiringP (⟨p.1.1.index, g, p.1.1.layer,
          binaryWord p.1.1.kOut (p.2 / 2 ^ p.1.1.kIn / 2 ^ p.1.1.kIn),
          binaryWord p.1.1.kIn (p.2 / 2 ^ p.1.1.kIn % 2 ^ p.1.1.kIn),
          binaryWord p.1.1.kIn (p.2 % 2 ^ p.1.1.kIn)⟩, p.1.1.pad)) encP encBool := by
      polytime
    have _ := hwp .add
    have _ := hwp .mul
    unfold sumcheckTripleCoeff sumcheckTripleCoeffBits
    exact ite' (by polytime) (const 0)
      (sumcheckCombineCoeff_pt (by polytime) (hwp .add) (hwp .mul) (by polytime) (by polytime)
        (by polytime)
        (sumcheckLinearCoeffs_pt (by polytime) (by polytime) (by polytime) (by polytime)
          (by polytime) (by polytime) (by polytime)))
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
  have _ := computableInPolyTime_paddedSumcheckRoundCoeff hwiring_pt
  refine ⟨fun q => [0, 1, 2].map fun d => paddedSumcheckRoundCoeff wiringP q d,
    by
      simp only [List.map_cons, List.map_nil]
      polytime,
    fun C wiring q hkIn hkOut h1 h2 hwiring_eq => ?_⟩
  refine List.map_congr_left fun d _ => ?_
  simp only [paddedSumcheckRoundCoeff, sumcheckRoundCoeff, ← hkIn, ← hkOut,
    Nat.min_eq_right h1, Nat.min_eq_right h2]
  refine rangeModSum_congr fun t _ => ?_
  simp only [sumcheckTripleCoeff, sumcheckTripleCoeffBits,
    hwiring_eq .add _ _ _, hwiring_eq .mul _ _ _]

end PaddedPolyTime

end Cslib.Interactive.GKR
