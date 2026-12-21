/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
public import CslibFrontier.Foundations.Data.Nat.Radix.Measurement
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeRadix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime

/-!
# Streaming signed measurement values

The dimension is a runtime unary natural and the radius a runtime binary natural. The decoder
uses the existing radix digits to produce ordinary signed integer lists. Count preparation and
individual visits are polynomial in their full encoded input, even though the number of visits
need not be. All coordinates remain present at radius zero; dimension zero has one empty tuple.

Only the current binary index, full parameters and captured accumulator persist. The decoder
may use polynomial scratch (including a dimension-length range), but never constructs the whole
measurement box. Index/box lists in the ordered-fold specification are not used by the native
loop. The generic callback may grow its accumulator: polynomial whole-loop workspace requires an
actual all-prefix accumulator invariant, not just a polynomial per-visit certificate.

This is the measurement-VALUE enumeration of [OpenAI2026ETH], Lemma 3.2 and Proposition 3.4
(pp. 22–26). It is not formal mode-exponent enumeration, subset-pair
traversal, rational coefficient accumulation or a complete runtime/ETH result.
-/

@[expose] public section
namespace Cslib.GenericRAM.MeasurementFold

open Turing.MultiTapeTM

/-- Box parameters `(dim, radius)` of a signed measurement enumeration `[-radius, radius]^dim`. -/
@[ext] structure Params where
  /-- Number of coordinates (dimension `c`), encoded in unary. -/
  dim : ℕ
  /-- Per-coordinate radius bound `D` (`-D ≤ v ≤ D`), encoded in binary. -/
  radius : ℕ
  deriving DecidableEq, Inhabited

/-- Native encoding of `Params`: unary `dim` framed before binary `radius`
(`encProd encUnary encNat`). -/
enc_structure encParams : Params where
  dim : encUnary, radius : encNat

/-- The actual number of signed measurement tuples in dimension `p.dim` and radius `p.radius`. -/
def count (p : Params) : ℕ := (2 * p.radius + 1) ^ p.dim

private theorem radix_polyTime :
    ComputableInPolyTime (fun D : ℕ => 2 * D + 1) encNat encNat :=
  (ComputableInPolyTime.bitsCons (.const true)
    (ComputableInPolyTime.of_eq (f := Nat.bits) fun _ => rfl)).of_enc_eq Nat.bit1_bits

/-- Prepare the visit count in binary, charging the unary dimension and binary radius. -/
theorem count_polyTime : ComputableInPolyTime count encParams encNat := by
  have _ := radix_polyTime
  exact ComputableInPolyTime.binary_pow.comp' (g := fun p : Params => (2 * p.radius + 1, p.dim))
    (by polytime)

/-- An actual fixed native count-preparation machine; no unary exponential count is produced. -/
noncomputable def clock : NativeCertificate count encParams encNat :=
  NativeCertificate.ofPolyTime count_polyTime

/-- Both preparation bounds are polynomial in the complete runtime pair encoding. -/
theorem clock_isPolynomial : clock.IsPolynomial :=
  NativeCertificate.ofPolyTime_isPolynomial count_polyTime

/-- The binary count has polynomial bit length, rather than polynomial numeric value. -/
theorem length_count_le (p : Params) :
    (encNat (count p)).length ≤ p.dim * (p.radius.size + 1) + 1 := by
  change ((2 * p.radius + 1) ^ p.dim).bits.length ≤ _
  rw [Nat.size_eq_bits_len]
  have hb := Nat.size_bit (b := true) (n := p.radius) (by simp [Nat.bit])
  simp only [Nat.bit_val, Bool.toNat_true, Nat.succ_eq_add_one] at hb
  simpa only [hb] using Nat.size_pow_le (2 * p.radius + 1) p.dim

/-- Decode the actual signed measurement values with unary dimension and binary radius/index.
No fitting-index hypothesis is needed for this total polynomial-time decoder. -/
theorem decoder_polyTime :
    ComputableInPolyTime (fun p : Params × ℕ =>
      Cslib.Radix.measurementValues p.1.dim p.1.radius p.2)
      (encProd encParams encNat) (encList encIntBin) := by
  let ei := encProd encParams encNat
  have _ := radix_polyTime
  have _ := ComputableInPolyTime.radix_digit.comp' (encIn := encProd ei encUnary)
    (g := fun (((par, j), i) : (Params × ℕ) × ℕ) => ((2 * par.radius + 1, j), i)) (by polytime)
  have _ := ComputableInPolyTime.intBin_subNatNat.comp' (encIn := encProd ei encUnary)
    (g := fun (((par, j), i) : (Params × ℕ) × ℕ) =>
      (Cslib.Radix.digit (2 * par.radius + 1) j i, par.radius)) (by polytime)
  have hm : ComputableInPolyTime
      (fun ((par, j) : Params × ℕ) =>
        (List.range par.dim).map fun i =>
          Int.subNatNat (Cslib.Radix.digit (2 * par.radius + 1) j i) par.radius)
      ei (encList encIntBin) := by polytime
  convert hm using 1
  funext ⟨⟨c, D⟩, j⟩
  simp only [Cslib.Radix.measurementValues, Int.subNatNat_eq_coe]

/-- The fixed signed-tuple decoder has an actual polynomial native implementation. -/
noncomputable def decoder :
    NativeCertificate (fun p : Params × ℕ =>
      Cslib.Radix.measurementValues p.1.dim p.1.radius p.2)
      (encProd encParams encNat) (encList encIntBin) :=
  NativeCertificate.ofPolyTime decoder_polyTime

/-- The two selected decoder bounds are polynomial in its complete encoded runtime input. -/
theorem decoder_isPolynomial : decoder.IsPolynomial :=
  NativeCertificate.ofPolyTime_isPolynomial decoder_polyTime

/-- The tuple code is polynomial in dimension and binary radius length, not in radius value. -/
theorem length_values_le (c D j : ℕ) :
    (encList encIntBin (Cslib.Radix.measurementValues c D j)).length ≤
      c * (2 * (D.size + 1) + 1) := by
  have h := length_encList_le encIntBin (Cslib.Radix.measurementValues c D j)
    (b := D.size + 1) (by
      intro z hz
      have hr := Cslib.Radix.measurementValues_bounds c D j z hz
      have ha : (z.natAbs : ℤ) ≤ D := by grind
      have hs := Nat.size_le_size (Int.ofNat_le.mp ha)
      rw [length_encIntBin]
      omega)
  simpa only [Cslib.Radix.length_measurementValues] using h

variable {β : Type}

/-- Retained streaming accumulator of `MeasurementFold`, pairing invariant measurement-box
parameters with the caller's fold accumulator `acc`. -/
@[ext (flat := false)] structure StreamAcc (β : Type) extends Params where
  /-- Caller's running fold accumulator. -/
  acc : β
  deriving DecidableEq, Inhabited

/-- Encoding of `StreamAcc β`, framing `encParams` before the caller's accumulator under `encB`
(`encProd (encProd encUnary encNat) encB`). -/
enc_structure encStreamAcc (encB : β ↪ List Bool) : StreamAcc β where
  toParams : encParams, acc : encB

/-- Decoded measurement-box visit `(params, values)` pairing box parameters with the decoded signed
integer tuple `values`. -/
structure VisitItem extends Params where
  /-- Signed measurement tuple of length `dim` with entries in `[-radius, radius]`. -/
  values : List ℤ
  deriving DecidableEq, Inhabited

/-- Encoding of `VisitItem`, framing `encParams` before the signed integer list
(`encProd (encProd encUnary encNat) (encList encIntBin)`). -/
enc_structure encVisitItem : VisitItem where
  toParams : encParams, values : (encList encIntBin)

/-- Input to one `MeasurementFold` callback, pairing the decoded `VisitItem` with the caller's
running fold accumulator `acc`. -/
structure CallbackInput (β : Type) extends VisitItem where
  /-- Caller's running fold accumulator. -/
  acc : β
  deriving DecidableEq, Inhabited

/-- Encoding of `CallbackInput β`, framing `encVisitItem` before the caller's accumulator under
`encB` (`encProd (encProd (encProd encUnary encNat) (encList encIntBin)) encB`). -/
enc_structure encCallbackInput (encB : β ↪ List Bool) : CallbackInput β where
  toVisitItem : encVisitItem, acc : encB

/-- Decode the current index while retaining the full runtime parameters outside the user body. -/
def visit (body : CallbackInput β → β) (p : ℕ × StreamAcc β) : StreamAcc β :=
  let (j, st) := p
  ⟨st.toParams, body ⟨⟨st.toParams, Cslib.Radix.measurementValues st.dim st.radius j⟩, st.acc⟩⟩

/-- A streaming prefix stores only the binary index, complete parameters and captured state. -/
def runPrefix (body : CallbackInput β → β) (p : Params) (j : ℕ) (initial : β) :
    ℕ × StreamAcc β :=
  IndexFold.run (visit body) j ⟨p, initial⟩

/-- Traverse the signed measurement-value box by increasing binary index. -/
def run (body : CallbackInput β → β) (p : Params) (initial : β) : ℕ × StreamAcc β :=
  runPrefix body p (count p) initial

/-- Neither dimension nor radius can be overwritten by the callback. -/
@[simp] theorem prefix_parameters (body : CallbackInput β → β)
    (p : Params) (j : ℕ) (initial : β) :
    (runPrefix body p j initial).2.toParams = p :=
  IndexFold.run_proj_eq_of_step (visit body) StreamAcc.toParams (fun _ => rfl) j ⟨p, initial⟩

/-- All prefixes follow the increasing-index order, with full parameters and captured state. -/
theorem prefix_accumulator (body : CallbackInput β → β)
    (p : Params) (j : ℕ) (initial : β) :
    (runPrefix body p j initial).2.acc = (List.range j).foldl
      (fun acc i => body ⟨⟨p, Cslib.Radix.measurementValues p.dim p.radius i⟩, acc⟩) initial :=
  IndexFold.run_acc_eq_foldl_range (visit body) StreamAcc.toParams StreamAcc.acc
    (fun acc i => body ⟨⟨p, Cslib.Radix.measurementValues p.dim p.radius i⟩, acc⟩) ⟨p, initial⟩
    (fun _ => rfl) (fun _ _ h => by simp only [visit, h]) j

/-- Exact ordered-fold specification. With `measurementValues_coverage`, every fitting signed
word is visited once. The materialized index/word lists occur only in this specification. -/
theorem run_accumulator (body : CallbackInput β → β) (p : Params) (initial : β) :
    (run body p initial).2.acc =
      ((List.range (count p)).map (Cslib.Radix.measurementValues p.dim p.radius)).foldl
        (fun acc word => body ⟨⟨p, word⟩, acc⟩) initial :=
  IndexFold.run_acc_eq_foldl_map (visit body) StreamAcc.toParams StreamAcc.acc
    (Cslib.Radix.measurementValues p.dim p.radius) (fun acc word => body ⟨⟨p, word⟩, acc⟩)
    ⟨p, initial⟩ (fun _ => rfl) (fun _ _ h => by simp only [visit, h]) (count p)

/-- Streaming state `(j, st)` of `runPrefix`: the current index `j` in binary framed before the
retained `StreamAcc β` (`encProd encNat (encStreamAcc encB)`). -/
abbrev encStreamState (encB : β ↪ List Bool) : ℕ × StreamAcc β ↪ List Bool :=
  encProd encNat (encStreamAcc encB)

variable {encB : β ↪ List Bool}

/-- Full encoded persistent-state bound under the actual prefix accumulator bound. It includes
both retained parameters and the final binary counter, including at base one/dimension zero. -/
theorem length_prefix_le (body : CallbackInput β → β)
    (p : Params) (j B : ℕ) (initial : β) (hj : j ≤ count p)
    (hB : (encB (runPrefix body p j initial).2.acc).length ≤ B) :
    (encStreamState encB (runPrefix body p j initial)).length ≤
      2 * (p.dim * (p.radius.size + 1) + 1) + 4 * p.dim + 2 * p.radius.size + 4 + B := by
  have hi := IndexFold.length_run_le_of_proj (encB := encStreamAcc encB) (encP := encParams)
    (encG := encB) (visit body) StreamAcc.toParams StreamAcc.acc (fun _ => rfl)
    (fun s => by rw [encStreamAcc_apply, encStreamAccFields, length_encProd]) ⟨p, initial⟩ hj hB
  dsimp only at hi
  have hp : (encParams p).length = 2 * p.dim + 1 + p.radius.size := by
    simp [encParams_apply, encParamsFields, Nat.size_eq_bits_len]
  have hn := length_count_le p
  exact hi.trans (by omega)

/-- Preparing a callback charges both parameters, every signed coordinate and the full captured
accumulator. This bound is about the encoded input, not uncharged machine scratch. -/
theorem length_callback_input_le (p : Params) (j : ℕ) (acc : β) :
    (encCallbackInput encB ⟨⟨p, Cslib.Radix.measurementValues p.dim p.radius j⟩, acc⟩).length ≤
      4 * (2 * p.dim + 1 + p.radius.size) + 2 * (p.dim * (2 * (p.radius.size + 1) + 1)) + 3 +
        (encB acc).length := by
  have ht := length_values_le p.dim p.radius j
  simp only [encCallbackInput_apply, encCallbackInputFields, encVisitItem_apply,
    encVisitItemFields, encParams_apply, encParamsFields, length_encProd, encUnary_apply,
    List.length_replicate, encNat_apply, Nat.size_eq_bits_len] at ht ⊢
  omega

/-- Prepare the complete runtime parameter/tuple/captured-state input to the callback. -/
theorem prepare_polyTime :
    ComputableInPolyTime (fun p : ℕ × StreamAcc β =>
      CallbackInput.mk ⟨p.2.toParams, Cslib.Radix.measurementValues p.2.dim p.2.radius p.1⟩
        p.2.acc)
      (encStreamState encB) (encCallbackInput encB) :=
  encCallbackInput_mk_polyTime encB
    (encVisitItem_mk_polyTime (by fun_prop)
      (decoder_polyTime.comp (g := fun p : ℕ × StreamAcc β => (p.2.toParams, p.1)) (by fun_prop)))
    (by fun_prop)

/-- The actual captured callback uses the proved direct decoder, retaining both parameters. -/
noncomputable def visitCertificate {body : CallbackInput β → β}
    (cb : NativeCertificate body (encCallbackInput encB) encB) :
    NativeCertificate (visit body) (encStreamState encB) (encStreamAcc encB) :=
  ((NativeCertificate.linear ((encStreamAcc_toParams_inO encB).comp_linear
    (ComputableInOWithOutput.snd encNat (encStreamAcc encB)))).prod
      (cb.comp (NativeCertificate.ofPolyTime prepare_polyTime))).post
    (encStreamAcc_mk_deg encB).inO_one

/-- Polynomial per-visit bounds are derived from the actual callback and decoder machines. -/
theorem visitCertificate_isPolynomial {body : CallbackInput β → β}
    (cb : NativeCertificate body (encCallbackInput encB) encB)
    (hcb : cb.IsPolynomial) : (visitCertificate cb).IsPolynomial :=
  NativeCertificate.prod_isPolynomial _ _ (NativeCertificate.linear_isPolynomial _)
    (NativeCertificate.comp_isPolynomial cb _ hcb
      (NativeCertificate.ofPolyTime_isPolynomial prepare_polyTime))

/-- One fixed native machine streams all measurement values. Count preparation is charged,
time retains the visit-count factor, and workspace uses the existing all-prefix maxima.
No whole-loop polynomial-time bound or polynomial accumulator invariant is assumed. -/
noncomputable def certificate {α : Type} {encIn : α ↪ List Bool}
    {parameters : α → Params} {initial : α → β} {body : CallbackInput β → β}
    (cp : NativeCertificate parameters encIn encParams)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encCallbackInput encB) encB) :
    NativeCertificate (fun a => run body (parameters a) (initial a)) encIn (encStreamState encB) :=
  IndexFold.certificate (clock.comp cp)
    ((cp.prod ci).post (encStreamAcc_mk_deg encB).inO_one) (visitCertificate cb)

end Cslib.GenericRAM.MeasurementFold
