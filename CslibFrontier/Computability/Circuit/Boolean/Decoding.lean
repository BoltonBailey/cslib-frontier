/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Total decoders for De Morgan circuit codes

The gates of a De Morgan circuit and its output wire are written as the word `gatesOutputWord C`,
with operations written by `encOp`. `decOp` and `decGatesOutput` are total polynomial-time
decoders for these encodings: they read every word, and they invert the encodings on their
images.

## Main definitions

* `Cslib.Circuits.Boolean.decOp`: the decoder of `encOp`.
* `Cslib.Circuits.Boolean.decGatesOutput`: the decoder of a gate list and an output wire.
* `Cslib.Circuits.Boolean.gatesOutputWord`: the gates and the output wire of a single-output
  circuit, encoded.

## Main results

* `Cslib.Circuits.Boolean.length_gatesOutputWord_le`: the word of a circuit of size `T` on `n`
  inputs has `O((T + 1) log (n + T + 2))` bits.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

/-- Total left inverse of `Boolean.Op.toNat`, saturating values `≥ 4` to `.or`. -/
private def opOfNat : ℕ → Op
  | 0 => .const false
  | 1 => .const true
  | 2 => .not
  | 3 => .and
  | _ => .or

private theorem opOfNat_toNat (op : Op) : opOfNat op.toNat = op := by
  cases op with
  | const b => cases b <;> rfl
  | _ => rfl

private theorem toNat_opOfNat (n : ℕ) : (opOfNat n).toNat = min n 4 := by
  rcases n with _ | _ | _ | _ | n <;> simp only [opOfNat, Op.toNat] <;> omega

/-- Total polynomial-time decoder for `Boolean.encOp`. -/
def decOp : Decoder encOp where
  decode w := opOfNat w.length
  decode_enc op := by
    simp only [encOp, Function.Embedding.coeFn_mk, encUnary_apply, List.length_replicate,
      opOfNat_toNat]
  computable := by
    have hmin : ComputableInPolyTime (fun w : List Bool => min w.length 4) encBits encUnary := by
      have hlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
        ComputableInPolyTime.of_enc_eq (f := fun w : List Bool => w.length)
          Decoder.unary.computableInPolyTime (fun _ => rfl)
      fun_prop
    exact (hmin.of_enc_eq (encD := encOp) (g := fun w : List Bool => opOfNat w.length) fun w => by
      simp only [encOp, Function.Embedding.coeFn_mk, toNat_opOfNat]).exists_degree

/-- Total polynomial-time decoder for `(gates, outputWire)` pairs. -/
def decGatesOutput : Decoder (encPair (encList encGate) encNat) :=
  Decoder.pair (Decoder.list (Decoder.pair decOp (Decoder.list Decoder.nat))) Decoder.nat

/-- The gates and the output wire of a single-output circuit, encoded: the word that
`decGatesOutput` reads. -/
@[expose] def gatesOutputWord {n : ℕ} (C : Circuit signature n 1) : List Bool :=
  encPair (encList encGate) encNat (C.code.1, (C.outputs 0).toNat)

/-- `decGatesOutput` reads the gates and the output wire back from `gatesOutputWord`. -/
@[simp] theorem decode_gatesOutputWord {n : ℕ} (C : Circuit signature n 1) :
    decGatesOutput.decode (gatesOutputWord C) = (C.code.1, (C.outputs 0).toNat) :=
  decGatesOutput.decode_enc _

/-- **Length of a circuit word**: with `L = log₂ (n + C.size + 1) + 1` bits per wire number, each
gate takes at most `23 + 8 L` bits and the output wire `L` bits. -/
theorem length_gatesOutputWord_le {n : ℕ} (C : Circuit signature n 1) :
    (gatesOutputWord C).length ≤ 2 * (C.size * (23 + 8 * (Nat.log 2 (n + C.size + 1) + 1))) +
      1 + (Nat.log 2 (n + C.size + 1) + 1) := by
  have hwire (w : Wire n C.size) :
      (encNat w.toNat).length ≤ Nat.log 2 (n + C.size + 1) + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_size (Wire.toNat_lt w).le).trans ((Nat.size_le_size (Nat.le_succ _)).trans
      (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + C.size + 1))))
  have hgates := length_encList_encGate_le C hwire
  have hout := hwire (C.outputs 0)
  rw [gatesOutputWord, length_encPair]
  dsimp only
  omega

/-- The word of a circuit with at most `M` inputs and at most `R` gates has at most
`62 (R + 1) (M + R + 2)` bits. -/
theorem length_gatesOutputWord_le_of_le {m R M : ℕ} (hm : m ≤ M) (C : Circuit signature m 1)
    (hC : C.size ≤ R) : (gatesOutputWord C).length ≤ 62 * (R + 1) * (M + R + 2) := by
  have h := length_gatesOutputWord_le C
  have hL : Nat.log 2 (m + C.size + 1) + 1 ≤ M + R + 2 := by
    have := Nat.log_le_self 2 (m + C.size + 1)
    omega
  have hL1 : 1 ≤ Nat.log 2 (m + C.size + 1) + 1 := Nat.le_add_left 1 _
  refine h.trans ?_
  generalize Nat.log 2 (m + C.size + 1) + 1 = L at hL hL1 ⊢
  generalize C.size = s at hC ⊢
  calc 2 * (s * (23 + 8 * L)) + 1 + L ≤ 62 * (s + 1) * L := by nlinarith
    _ ≤ 62 * (R + 1) * (M + R + 2) := by gcongr

end Cslib.Circuits.Boolean
