/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.BinaryWeightedCounting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Logics.Propositional.CSP.SignWire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Logics.Propositional.CSP.Vars
import CslibFrontier.Tactic.PolyTime

/-!
# Native signed weighted counting with polynomially many weight bits

For fixed arity bound `k` and polynomial weight-bit degree `d`, one native machine computes the
integer partition function `F.partitionFunction wt : ℤ` of a Boolean CSP with integer weights
`wt : Rel → List Bool → ℤ`. The reduction compiles `F` via `CSP.signWireCSP` into two
natural-weight Boolean CSPs of arity at most `k + 2` (one for the even/positive sign channel and
one for the odd/negative sign channel), evaluates both with `BinaryWeightedCounting.certificate`,
and subtracts their outputs in `ℤ` under `Turing.MultiTapeTM.encIntBin`.

The outer guard checks the arity promise (`1 ≤ c.scope.length ≤ k`) and answers the empty instance
directly with `1` (and other rejected inputs with `0`), so the resource certificate holds on every
encoded input while ensuring `(signWireCSP F b).vars.length ≤ 3 * (F.vars.length + 1)` on the
contracted branch. On promised inputs with local weight magnitudes of at most
`(F.vars.length + 1) ^ d` bits, the machine computes `F.partitionFunction wt` in polynomial space
and time `2 ^ (A * (N + 1) / √⌊log₂ (N + 2)⌋) * poly(L)`, where `N = F.vars.length` and `L` is the
encoded input length. Bounded variable occurrences convert the numerator to `F.numVars + 1`, and a
finite relation alphabet discharges the weight-computability and bit-length premises automatically.

## Main definitions

* `SignedWeightedCounting.count`: total signed counting function.
* `SignedWeightedCounting.certificate`: native machine certificate into `encIntBin`.

## Main results

* `SignedWeightedCounting.count_eq`: exact correctness on arity- and bit-bounded inputs.
* `SignedWeightedCounting.certificate_bound`: uniform subexponential time and polynomial space
  bound for `certificate`.
* `SignedWeightedCounting.exists_signedPartitionFunctionCounter_of_weightBits`: uniform
  occurrence-rate signed weighted `#CSP` counter with polynomial weight bits.
* `SignedWeightedCounting.exists_signedPartitionFunctionCounter_boundedDegree_of_weightBits`:
  bounded-occurrence variable-rate signed weighted `#CSP` counter.
* `SignedWeightedCounting.exists_signedPartitionFunctionCounter_of_finite`: signed weighted `#CSP`
  counter over any finite relation alphabet.
-/

public section

namespace Cslib.Complexity.SignedWeightedCounting

open Cslib.Logic.PL Cslib.Circuits.Frontier Cslib.Circuits.Frontier.ClauseNetwork
  Turing.MultiTapeTM Cslib.GenericRAM ComputableInPolyTime

variable {Rel : Type}

/-- Total signed weighted counting function: on arity-valid nonempty instances, evaluate the even
and odd sign-wire channels with `BinaryWeightedCounting.count` and subtract in `ℤ`; otherwise
return `1` on the empty instance and `0` on rejected inputs. -/
@[expose] def count (k d : ℕ) (wt : Rel → List Bool → ℤ) (F : CSP Rel ℕ) : ℤ :=
  if ContractionPartitionFunction.guard k F then
    (BinaryWeightedCounting.count (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1)
      (CSP.signWireWeight wt) (CSP.signWireCSP F false) : ℤ) -
    (BinaryWeightedCounting.count (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1)
      (CSP.signWireWeight wt) (CSP.signWireCSP F true) : ℤ)
  else
    (ContractionPartitionFunction.fallback F : ℤ)

/-- On arity-valid instances whose local integer weight magnitudes have at most
`(F.vars.length + 1) ^ d` bits, `count` equals the exact integer partition function. -/
theorem count_eq {k d : ℕ} {wt : Rel → List Bool → ℤ} {F : CSP Rel ℕ}
    (hk : ∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k)
    (hw : ∀ c ∈ F, ∀ w : List Bool, w.length = c.scope.length →
      (wt c.rel w).natAbs.size ≤ (F.vars.length + 1) ^ d) :
    count k d wt F = F.partitionFunction wt := by
  by_cases hF : F = []
  · subst F
    have hcard : Fintype.card { x // x ∈ CSP.vars ([] : CSP Rel ℕ) } = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, h⟩ => by simp [CSP.vars] at h⟩
    simp [count, ContractionPartitionFunction.guard, ContractionPartitionFunction.fallback,
      CSP.partitionFunction, CSP.weight, hcard]
  · have hg := ContractionPartitionFunction.guard_eq_true_iff.mpr ⟨hF, hk⟩
    have hch (b : Bool) := by
      have hk' := CSP.scope_length_signWireCSP (fun c hc => (hk c hc).2) b
      exact BinaryWeightedCounting.count_eq hk' <| binaryTableBound_cspNetwork_le d hk' <|
        CSP.size_signWireWeight_le (wt := wt)
          (B := ((CSP.signWireCSP F b).vars.length + 1) ^ d) (Nat.one_le_pow _ _ (Nat.succ_pos _))
          (fun c hc w hwlen => (hw c hc w hwlen).trans
            (Nat.pow_le_pow_left (by simp only [CSP.length_vars_signWireCSP]; omega) d)) b
    rw [count, ite_eq_left hg, hch false, hch true, CSP.partitionFunction_eq_signWire_sub]

private theorem signWireWeight_polyTime (encRel : Rel ↪ List Bool) (k : ℕ)
    (wt : Rel → List Bool → ℤ)
    (hwt : ∀ w : List Bool, w.length ≤ k →
      ComputableInPolyTime (fun R : Rel => wt R w) encRel encIntBin)
    (w : List Bool) (hw : w.length ≤ k + 2) :
    ComputableInPolyTime (fun R : Bool ⊕ Rel => CSP.signWireWeight wt R w)
      (encSum encBool encRel) encNat := by
  refine (sumElim (of_finite _)
    (g := fun r : Rel => CSP.signWireWeight wt (Sum.inr r) w) ?_).of_enc_eq fun R => by
      cases R <;> rfl
  rcases w with _ | ⟨pIn, _ | ⟨pOut, u⟩⟩
  · exact const 0
  · exact const 0
  · have _ := hwt u (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hw))
    have _ : ComputableInPolyTime (fun _ : Rel => pOut) encRel encBool := const pOut
    polytime [CSP.signWireWeight]

private theorem signWireCSP_polyTime (encRel : Rel ↪ List Bool) (target : Bool) :
    ComputableInPolyTime (fun F : CSP Rel ℕ => CSP.signWireCSP F target)
      (encCSP encRel encNat) (encCSP (encSum encBool encRel) encNat) := by
  polytime [CSP.signWireCSP]

private theorem natSubToInt_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (encProd encNat encNat) encIntBin := by
  polytime

private theorem exp_div_le {A c N N' : ℕ} (hlo : N ≤ N') (hhi : N' + 1 ≤ c * (N + 1)) :
    A * (N' + 1) / Nat.sqrt (Nat.log 2 (N' + 2)) ≤
      c * A * (N + 1) / Nat.sqrt (Nat.log 2 (N + 2)) :=
  Nat.div_le_div
    ((Nat.mul_le_mul_left A hhi).trans_eq (by ring))
    (Nat.sqrt_le_sqrt (Nat.log_mono_right (by omega)))
    (Nat.sqrt_eq_zero.not.mpr (Nat.log_pos (by decide) (by omega)).ne')

variable (encRel : Rel ↪ List Bool) (k d : ℕ) (wt : Rel → List Bool → ℤ)
  (hwt : ∀ w : List Bool, w.length ≤ k →
    ComputableInPolyTime (fun R : Rel => wt R w) encRel encIntBin)

include hwt

private noncomputable def channelCertificate (b : Bool) :
    NativeCertificate
      (fun F : CSP Rel ℕ =>
        BinaryWeightedCounting.count (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1)
          (CSP.signWireWeight wt) (CSP.signWireCSP F b))
      (encCSP encRel encNat) encNat :=
  (BinaryWeightedCounting.certificate (encSum encBool encRel) (k + 2)
      (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1) (CSP.signWireWeight wt)
      (signWireWeight_polyTime encRel k wt hwt)).comp
    (NativeCertificate.ofPolyTime (signWireCSP_polyTime encRel b))

private noncomputable def coreCertificate :
    NativeCertificate
      (fun F : CSP Rel ℕ =>
        (BinaryWeightedCounting.count (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1)
          (CSP.signWireWeight wt) (CSP.signWireCSP F false) : ℤ) -
        (BinaryWeightedCounting.count (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1)
          (CSP.signWireWeight wt) (CSP.signWireCSP F true) : ℤ))
      (encCSP encRel encNat) encIntBin :=
  (NativeCertificate.ofPolyTime natSubToInt_polyTime).comp
    ((channelCertificate encRel k d wt hwt false).prod
      (channelCertificate encRel k d wt hwt true))

/-- Guarded native machine certificate computing `count k d wt` into `encIntBin`. -/
noncomputable def certificate :
    NativeCertificate (count k d wt) (encCSP encRel encNat) encIntBin :=
  (NativeCertificate.branch
    (NativeCertificate.ofPolyTime
      (ContractionPartitionFunction.computableInPolyTime_guard encRel k))
    (coreCertificate encRel k d wt hwt)
    (NativeCertificate.ofPolyTime
      (intBin_natCast.comp
        (ContractionPartitionFunction.computableInPolyTime_fallback encRel)))).congr
    fun _ => rfl

/-- One fixed occurrence exponent and polynomial bound control the total guarded signed counter,
including rejected inputs. -/
theorem certificate_bound :
    ∃ A C e : ℕ, ∀ F : CSP Rel ℕ,
      (certificate encRel k d wt hwt).time F ≤
          C * ((encCSP encRel encNat F).length + 1) ^ e *
            2 ^ (A * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2))) ∧
        (certificate encRel k d wt hwt).space F ≤
          C * ((encCSP encRel encNat F).length + 1) ^ e := by
  open NativeCertificate in
  obtain ⟨A₀, C₀, e₀, hB⟩ := BinaryWeightedCounting.certificate_bound (encSum encBool encRel)
    (k + 2) (3 * 2 ^ (max (k + 2) 4) + 1) (d + 1) (CSP.signWireWeight wt)
    (signWireWeight_polyTime encRel k wt hwt)
  let E₀ (N : ℕ) := A₀ * (N + 1) / Nat.sqrt (Nat.log 2 (N + 2))
  let K₀ (F : CSP Rel ℕ) := 2 ^ E₀ (F.vars.length + 2 * F.length + 2)
  have hbase : FactorTimePolySpace _ (fun F : CSP (Bool ⊕ Rel) ℕ => 2 ^ E₀ F.vars.length) :=
    ⟨C₀, e₀, fun F => ⟨(hB F).1.trans_eq (by ring), (hB F).2⟩⟩
  have hch (b : Bool) : (channelCertificate encRel k d wt hwt b).FactorTimePolySpace K₀ := by
    simpa only [channelCertificate, K₀, CSP.length_vars_signWireCSP] using
      hbase.comp_polyPre (signWireCSP_polyTime encRel b) fun _ => Nat.one_le_two_pow
  obtain ⟨C, e, h⟩ : (certificate encRel k d wt hwt).FactorTimePolySpace
      (fun F => 2 ^ (3 * A₀ * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2)))) :=
    (FactorTimePolySpace.branch
      ((FactorTimePolySpace.ofPolyTime _).mono fun _ => Nat.one_le_two_pow)
      (((hch false).prod_same (hch true)).comp_ofPolyTime (fun _ => Nat.one_le_two_pow)
        natSubToInt_polyTime)
      (fun F hg => Nat.pow_le_pow_right (by decide) <| exp_div_le (by omega) <| by
        have := CSP.length_le_length_vars fun c hc =>
          ((ContractionPartitionFunction.guard_eq_true_iff.mp hg).2 c hc).1
        omega)
      ((FactorTimePolySpace.ofPolyTime _).mono fun _ => Nat.one_le_two_pow)).congr fun _ => rfl
  exact ⟨3 * A₀, C, e, fun F => ⟨(h F).1.trans_eq (by ring), (h F).2⟩⟩

/-- **Exact signed weighted `#CSP` with polynomial weight bits.** For fixed arity `k` and bit-length
degree `d`, one native machine computes `F.partitionFunction wt : ℤ` (into `encIntBin`) on every
instance whose constraints have between `1` and `k` variables and whose local weight magnitudes
have at most `(F.vars.length + 1) ^ d` bits, in time
`2 ^ (A * (N + 1) / √⌊log₂ (N + 2)⌋) * poly(L)` and polynomial space. -/
theorem exists_signedPartitionFunctionCounter_of_weightBits :
    ∃ (counter : CSP Rel ℕ → ℤ) (A e b : ℕ),
      (∀ F : CSP Rel ℕ, (∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k) →
        (∀ c ∈ F, ∀ w : List Bool, w.length = c.scope.length →
          (wt c.rel w).natAbs.size ≤ (F.vars.length + 1) ^ d) →
        counter F = F.partitionFunction wt) ∧
      ComputableInOWithOutput counter (encCSP encRel encNat) encIntBin
        (fun F => 2 ^ (A * (F.vars.length + 1) / Nat.sqrt (Nat.log 2 (F.vars.length + 2))) *
          ((encCSP encRel encNat F).length + 1) ^ e)
        (fun F => ((encCSP encRel encNat F).length + 1) ^ b) := by
  obtain ⟨A, C, e, h⟩ := certificate_bound encRel k d wt hwt
  exact ⟨count k d wt, A, e, e, fun _ => count_eq,
    (certificate encRel k d wt hwt).computes.mono C
      (fun F => Nat.le_trans (by simpa only [mul_assoc, mul_comm, mul_left_comm] using (h F).1)
        (Nat.mul_le_mul_left C (Nat.le_succ _)))
      fun F => (h F).2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

/-- **Bounded-occurrence signed weighted `#CSP` with polynomial weight bits**: one fixed machine
(chosen before `Δ`) runs in polynomial space and time
`2 ^ (A(Δ) * (n + 1) / √⌊log₂ (n + 2)⌋) * poly(L)` on instances in which every variable occurs at
most `Δ` times. -/
theorem exists_signedPartitionFunctionCounter_boundedDegree_of_weightBits :
    ∃ (counter : CSP Rel ℕ → ℤ) (T S : CSP Rel ℕ → ℕ) (e b : ℕ),
      (∀ F : CSP Rel ℕ, (∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k) →
        (∀ c ∈ F, ∀ w : List Bool, w.length = c.scope.length →
          (wt c.rel w).natAbs.size ≤ (F.vars.length + 1) ^ d) →
        counter F = F.partitionFunction wt) ∧
      ComputableInOWithOutput counter (encCSP encRel encNat) encIntBin T S ∧
      (∀ F, S F = ((encCSP encRel encNat F).length + 1) ^ b) ∧
      ∀ Δ : ℕ, ∃ A : ℕ, ∀ F : CSP Rel ℕ, (∀ v, F.vars.count v ≤ Δ) →
        T F ≤ 2 ^ (A * (F.numVars + 1) / Nat.sqrt (Nat.log 2 (F.numVars + 2))) *
          ((encCSP encRel encNat F).length + 1) ^ e := by
  obtain ⟨counter, A, e, b, hcorrect, hc⟩ :=
    exists_signedPartitionFunctionCounter_of_weightBits encRel k d wt hwt
  exact ⟨counter, _, _, e, b, hcorrect, hc, fun _ => rfl, fun Δ => ⟨(Δ + 1) * A, fun F hF =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (exp_div_le (List.toFinset_card_le _) (by nlinarith [CSP.length_vars_le_mul_numVars hF])))⟩⟩

omit hwt

/-- **Signed weighted `#CSP` over a finite relation alphabet**: every integer weighting on a finite
relation alphabet is polynomial-time and bounded on patterns of length at most `k`, giving a native
bounded-degree signed counter without weight-size premises. -/
theorem exists_signedPartitionFunctionCounter_of_finite [Finite Rel]
    (encRel : Rel ↪ List Bool) (k : ℕ) (wt : Rel → List Bool → ℤ) :
    ∃ (counter : CSP Rel ℕ → ℤ) (T S : CSP Rel ℕ → ℕ) (e b : ℕ),
      (∀ F : CSP Rel ℕ, (∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k) →
        counter F = F.partitionFunction wt) ∧
      ComputableInOWithOutput counter (encCSP encRel encNat) encIntBin T S ∧
      (∀ F, S F = ((encCSP encRel encNat F).length + 1) ^ b) ∧
      ∀ Δ : ℕ, ∃ A : ℕ, ∀ F : CSP Rel ℕ, (∀ v, F.vars.count v ≤ Δ) →
        T F ≤ 2 ^ (A * (F.numVars + 1) / Nat.sqrt (Nat.log 2 (F.numVars + 2))) *
          ((encCSP encRel encNat F).length + 1) ^ e := by
  obtain ⟨B, hB⟩ := ((Set.finite_univ.prod (List.finite_length_le Bool k)).image
    (fun p : Rel × List Bool => (wt p.1 p.2).natAbs.size)).bddAbove
  obtain ⟨counter, T, S, e, b, hcorrect, hc, hS, hT⟩ :=
    exists_signedPartitionFunctionCounter_boundedDegree_of_weightBits encRel k B wt
      (fun _ _ => of_finite _)
  refine ⟨counter, T, S, e, b, fun F hk => hcorrect F hk fun c hc w hw => ?_, hc, hS, hT⟩
  have h1 := (List.length_pos_iff.mpr (List.ne_nil_of_mem hc)).trans_le
    (CSP.length_le_length_vars fun c' hc' => (hk c' hc').1)
  exact (hB ⟨(c.rel, w), ⟨Set.mem_univ _, hw.le.trans (hk c hc).2⟩, rfl⟩).trans <|
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) B)

end Cslib.Complexity.SignedWeightedCounting
