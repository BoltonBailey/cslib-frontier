/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ModP.Time
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonal
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript
public import Mathlib.Analysis.Asymptotics.Defs
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# The lower bound of the parity-time diagonal

Count certificates accepted by a described deterministic verifier on the diagonal input
itself and complement the parity. The certificate length and step budget depend on the
input length and on the length of its framed description envelope. Padding the envelope
can accommodate the verifier's own linear clock constant.

This module proves the lower bound. Constructing a native bounded-time counter for the
diagonal requires the count-preserving verifier simulator.
-/

namespace Cslib.Complexity.Diagonal

open Filter _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open WorkTranscriptRow (AcceptsBinaryTranscript acceptsBinaryTranscript_desc_iff)
open Encoding (delimit undelimit undelimit_delimit_append length_delimit)
open Cslib.ForMathlib.Asymptotics

/-- Count accepted certificates on the input itself. The first framed word is the
description envelope, which starts with a framed machine code and may contain padding.
A failed short-description test contributes zero certificates. A certificate counts
when its verifier has a complete accepting transcript with binary work-tape reads. -/
@[expose] public noncomputable def parityDiagonalCount (certificate budget : ℕ → ℕ → ℕ)
    (x : List Bool) : ℕ :=
  let envelope := undelimit x
  if shortDesc envelope then
    (BitString.enumList (certificate envelope.length x.length)).countP
      (fun v => @decide (AcceptsBinaryTranscript (decodeDesc (undelimit envelope))
        (delimit x ++ v) (budget envelope.length x.length)) (Classical.propDecidable _))
  else 0

/-- Complement the parity of the verifier count on the same input. -/
@[expose] public def parityDiagonal (certificate budget : ℕ → ℕ → ℕ) : Set (List Bool) :=
  {x | ¬ Odd (parityDiagonalCount certificate budget x)}

/-- The parity diagonal differs from every problem in the lower class. A sufficiently
long fixed envelope accommodates the verifier's linear clock, and sufficiently long
inputs carrying that envelope supply enough certificate bits and simulated steps. -/
public theorem parityDiagonal_notMem_ParityTIME {f : ℕ → ℕ}
    {certificate budget : ℕ → ℕ → ℕ}
    (hcertificate : ∀ envelopeLength c, ∀ᶠ n in atTop,
      c * f n + c ≤ certificate envelopeLength n)
    (hbudget : ∀ C, ∀ᶠ envelopeLength in atTop, ∀ᶠ n in atTop,
      C * (2 * n + certificate envelopeLength n + 2) ≤ budget envelopeLength n) :
    parityDiagonal certificate budget ∉ ParityTIME encBits f := by
  classical
  rintro ⟨count, hcount, hparity⟩
  obtain ⟨V, c, hV, hcounts⟩ := exists_verifier_of_mem_SharpTIME hcount
  obtain ⟨C, ⟨k, State, hfinite, tm, htm⟩, _⟩ := hV
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let code := eDesc (desc eS eBit tm)
  obtain ⟨E, hE⟩ := eventually_atTop.mp (hbudget C)
  let padding := List.replicate (2 ^ code.length + E) true
  let envelope := delimit code ++ padding
  have henv : undelimit envelope = code := undelimit_delimit_append _ _
  have helen : envelope.length = 2 * code.length + 1 + (2 ^ code.length + E) := by
    simp [envelope, padding]
  have hshort : shortDesc envelope = true := by
    rw [shortDesc, decide_eq_true_eq, henv, helen]
    omega
  have hEE : E ≤ envelope.length := by
    rw [helen]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have hEl := hE envelope.length hEE
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hEl.and (hcertificate envelope.length c))
  let n := N + (2 * envelope.length + 1)
  let x := delimit envelope ++ List.replicate N false
  have hx : undelimit x = envelope := undelimit_delimit_append _ _
  have hlen : x.length = n := by simp [x, n, Nat.add_comm]
  let L := certificate envelope.length n
  let J := budget envelope.length n
  obtain ⟨hticks, hcert⟩ := hN n (Nat.le_add_right _ _)
  have hc : c * f (encBits x).length + c ≤ L := by
    simpa only [encBits_apply, hlen] using hcert
  have hsim (v : List Bool) (hv : v ∈ BitString.enumList L) :
      @decide (AcceptsBinaryTranscript (decodeDesc code) (delimit x ++ v) J)
        (Classical.propDecidable _) = V (x, v) := by
    have hl := BitString.length_of_mem_enumList hv
    have hlength : (encProd encBits encBits (x, v)).length + 1 = 2 * n + L + 2 := by
      enc_len [hlen, hl]
    have htime : C * ((encProd encBits encBits (x, v)).length + 1) ≤ J := by
      rw [hlength]
      exact hticks
    obtain ⟨hhalt, hout⟩ := (htm (x, v)).runFrom_of_le htime
    simp only [encProd_apply, encBits_apply, encBool_apply] at hhalt hout
    have acceptIff : AcceptsBinaryTranscript (decodeDesc code) (delimit x ++ v) J ↔
        (tm.runFrom (tm.initCfg (delimit x ++ v)) J).Halted ∧
        (tm.runFrom (tm.initCfg (delimit x ++ v)) J).output = [true] := by
      rw [show decodeDesc code = desc eS eBit tm from decodeDesc_eDesc _]
      exact acceptsBinaryTranscript_desc_iff eS tm (delimit x ++ v) J
    cases hval : V (x, v)
    · apply decide_eq_false
      intro haccept
      have h := (acceptIff.mp haccept).2
      rw [hout, hval] at h
      cases h
    · exact decide_eq_true (acceptIff.mpr ⟨hhalt, hout.trans (by rw [hval])⟩)
  have he : parityDiagonalCount certificate budget x = count x := by
    simp only [parityDiagonalCount, hx, hshort, ↓reduceIte, henv, hlen]
    change (BitString.enumList L).countP _ = count x
    rw [← hcounts x L hc]
    calc
      (BitString.enumList L).countP _ =
          (BitString.enumList L).countP (fun v => V (x, v)) :=
        List.countP_congr (fun v hv => by rw [← hsim v hv])
      _ = acceptCount V x L := BitString.countP_enumList L _
  have contradiction : ¬Odd (count x) ↔ Odd (count x) := by
    simpa only [parityDiagonal, Set.mem_ofPred_eq, he] using hparity x
  by_cases h : Odd (count x)
  · exact (contradiction.mpr h) h
  · exact h (contradiction.mp h)

/-- The diagonal's lower bound under the same-input little-o gap. Its simulation clock
divides the upper budget by a factor depending on the fixed envelope. Dividing the
certificate length once more leaves room for the described verifier's linear overhead. -/
public theorem parityDiagonal_div_notMem_ParityTIME_of_isLittleO {f g : ℕ → ℕ}
    (overhead : ℕ → ℕ)
    (h : (fun n => ((n + f n : ℕ) : ℝ)) =o[atTop] (fun n => (g n : ℝ))) :
    parityDiagonal (fun e n => g n / (overhead e + 1) / (e + 1))
      (fun e n => g n / (overhead e + 1)) ∉ ParityTIME encBits f := by
  apply parityDiagonal_notMem_ParityTIME
  · intro e c
    let A := overhead e + 1
    filter_upwards [IsLittleO.eventually_nat_mul_le_div h (c * (e + 1)) A
      (Nat.succ_pos _), eventually_ge_atTop 1] with n hn hn1
    change c * f n + c ≤ g n / A / (e + 1)
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos e)]
    calc
      (c * f n + c) * (e + 1) ≤ c * (n + f n) * (e + 1) := by
        have hc := Nat.mul_le_mul_left c (show f n + 1 ≤ n + f n by omega)
        rw [Nat.mul_add, Nat.mul_one] at hc
        exact Nat.mul_le_mul_right (e + 1) hc
      _ = c * (e + 1) * (n + f n) := Nat.mul_right_comm ..
      _ ≤ g n / A := hn
  · intro C
    filter_upwards [eventually_ge_atTop (2 * C)] with e he
    let A := overhead e + 1
    filter_upwards [IsLittleO.eventually_nat_mul_le_div h (8 * C) A
      (Nat.succ_pos _), eventually_ge_atTop 1] with n hn hn1
    let J := g n / A
    let L := J / (e + 1)
    have hinput : 2 * C * (2 * n + 2) ≤ J := by
      calc
        2 * C * (2 * n + 2) ≤ 2 * C * (4 * (n + f n)) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = 8 * C * (n + f n) := by ring
        _ ≤ J := hn
    have hcert : 2 * C * L ≤ J := by
      calc
        2 * C * L ≤ (e + 1) * L := Nat.mul_le_mul_right _ (he.trans (Nat.le_succ _))
        _ = L * (e + 1) := Nat.mul_comm _ _
        _ ≤ J := Nat.div_mul_le_self _ _
    have ht := Nat.add_le_add hinput hcert
    have htotal : 2 * (C * (2 * n + L + 2)) ≤ 2 * J := by
      calc
        2 * (C * (2 * n + L + 2)) = 2 * C * (2 * n + 2) + 2 * C * L := by ring
        _ ≤ J + J := ht
        _ = 2 * J := (Nat.two_mul J).symm
    exact Nat.le_of_mul_le_mul_left htotal (by decide)

end Cslib.Complexity.Diagonal
