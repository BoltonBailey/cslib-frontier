/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CoeffScheme
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Envelope
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.EncLen

/-!
# The native packet evaluator

The native packet evaluator (`Cslib.Circuits.Frontier.NativePacket`) computes the entries of the
packet vertices of the child networks of the contraction algorithm of [OpenAI2026ETH] on
coefficient lists (§D.4.6, p. 63). This file makes it one native machine with the source's
bounds: time `exp(O(L log s))` and polynomial space.

* **Row terms in polynomial time.** Kernel values, cross ratios, local forms, mode coefficients
  and values, and the row terms are polynomial-time
  (`NativePacket.kernelValueList_polyTime`, …, `NativePacket.rowTermList_polyTime`), with the
  precision `p`, the bit counts `a` and `i`, the number of slots `L` and the number of exponents
  `nb` in unary, and the integers in binary sign-magnitude form (`Turing.MultiTapeTM.encIntBin`).
  The `2`-adic valuation needs at most `size |n|` halvings (`NativePacket.twoVal_polyTime`).
* **A packet context** (`NativePacket.PacketCtx`) holds what the row terms and the modes need,
  with the number of tiles `2 ^ (i + 1)` in unary. Coefficient extraction for a packet
  (`NativePacket.packetTerms`) is an instance of `CoeffScheme.Terms` with polynomial-time data
  (`NativePacket.packetTerms_polyTime`).
* **The native packet entry** (`NativePacket.packetEntryNative`) multiplies the value of the stack
  recursion by the powers of the source mode values. Its value in `A_p` is `packetEntry`
  (`NativePacket.val_packetEntryNative_eq`), and one native machine computes it
  (`NativePacket.entryCertificate`) in time `K (m + 2) ^ L Z ^ K` and space `K Z ^ K`, for `m`
  target modes, `L` row ports and `Z` polynomial in the input and the reduced coefficient lists
  (`NativePacket.entryCertificate_le`). The exponents are read in unary, since the source's are
  below the precision.
* **Descriptors** (`NativePacket.PacketDesc`): a packet context, the ports `(isRow, slot)` of the
  vertex in its port order and the dense exponents, "its packet data, the tuple `β`, the
  interpolation value, and the creation precision" (p. 63). `NativePacket.vertexCertificate`
  computes the entry at the bits on the ports, the evaluator of
  `Cslib.Circuits.Frontier.DescribedNetwork` direct summation at coefficient lists, with the same
  bounds (`NativePacket.vertexCertificate_le`).

## Main definitions

* `Cslib.Circuits.Frontier.NativePacket.encPortBits`: the encoding of ports with the bits on them.
* `Cslib.Circuits.Frontier.NativePacket.PacketCtx`: the context of a packet entry.
* `Cslib.Circuits.Frontier.NativePacket.packetTerms`: coefficient extraction for a packet.
* `Cslib.Circuits.Frontier.NativePacket.packetEntryNative`: the native packet entry.
* `Cslib.Circuits.Frontier.NativePacket.entryCertificate`: its native machine.
* `Cslib.Circuits.Frontier.NativePacket.PacketDesc`,
  `Cslib.Circuits.Frontier.NativePacket.packetVertexEntry`,
  `Cslib.Circuits.Frontier.NativePacket.vertexCertificate`: descriptors of packet vertices, their
  entries at the bits on their ports, and the native machine for them.

## Main results

* `Cslib.Circuits.Frontier.NativePacket.twoVal_polyTime`: the `2`-adic valuation.
* `Cslib.Circuits.Frontier.NativePacket.PacketCtx.mk_polyTime`: construction from certified fields
  with the existing unary/binary packet encoding.
* `Cslib.Circuits.Frontier.NativePacket.kernelValueList_polyTime`,
  `Cslib.Circuits.Frontier.NativePacket.crossRatioList_polyTime`: kernel values and cross ratios.
* `Cslib.Circuits.Frontier.NativePacket.rowTermList_polyTime`: the row terms.
* `Cslib.Circuits.Frontier.NativePacket.val_packetEntryNative_eq`,
  `Cslib.Circuits.Frontier.NativePacket.map_val_packetEntryNative`: the native entry is the
  packet entry, in `A_p` and in every ring receiving it.
* `Cslib.Circuits.Frontier.NativePacket.entryCertificate_le`,
  `Cslib.Circuits.Frontier.NativePacket.vertexCertificate_le`: their time and space.
* `Cslib.Circuits.Frontier.NativePacket.val_packetVertexEntry`: the entry of a packet vertex is
  the packet entry at the ports read from its bits.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §D.4.6 (p. 63).
-/

@[expose] public section

namespace Cslib.Circuits.Frontier

namespace NativePacket

open GaloisRingArith TensorNetwork Turing.MultiTapeTM Cslib.GenericRAM

/-! ### The `2`-adic valuation by halving -/

/-- The valuation by halving is `multiplicity 2` whenever the fuel exceeds the valuation. -/
theorem twoValAux_eq_of_lt : ∀ (k m : ℕ), (m = 0 ∨ multiplicity 2 m < k) →
    twoValAux k m = multiplicity 2 m
  | 0, _, h => by
    rcases h with rfl | h
    · simp [twoValAux]
    · omega
  | k + 1, m, h => by
    rw [twoValAux]
    split_ifs with hm
    · have hv : multiplicity 2 m = multiplicity 2 (m / 2) + 1 := by
        conv_lhs => rw [show m = 2 * (m / 2) by omega, Nat.multiplicity_mul two_ne_zero (by omega),
          Nat.Prime.multiplicity_self, add_comm]
      rw [hv, twoValAux_eq_of_lt k (m / 2) (by omega)]
    · by_cases hm0 : m = 0
      · simp [hm0]
      · exact (multiplicity_eq_zero_of_not_dvd fun h2 => hm ⟨hm0, by omega⟩).symm

/-- The valuation of a nonzero natural is below its bit length. -/
theorem multiplicity_two_lt_size {m : ℕ} (hm : m ≠ 0) : multiplicity 2 m < m.size :=
  (Nat.pow_lt_pow_iff_right one_lt_two).mp
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (pow_multiplicity_dvd _ _)).trans_lt
      (Nat.lt_size_self m))

/-- **The valuation needs only `size |n|` halvings.** -/
theorem twoVal_eq_twoValAux_size (n : ℤ) : twoVal n = twoValAux n.natAbs.size n.natAbs := by
  rw [twoVal_eq, twoValAux_eq_of_lt _ _ ((em (n.natAbs = 0)).imp_right multiplicity_two_lt_size)]
  rfl

/-- One step of the valuation by halving, on the value, the count and whether it has stopped. -/
def twoValStep : ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | (m, v, stopped) =>
    if stopped = false ∧ m ≠ 0 ∧ m % 2 = 0 then (m / 2, v + 1, false) else (m, v, true)

/-- The valuation by halving as a fold over `size |n|` steps. -/
theorem twoVal_eq_foldl (n : ℤ) :
    twoVal n = (Prod.fst ∘ Prod.snd)
      ((List.range n.natAbs.size).foldl (fun s _ => twoValStep s) (n.natAbs, 0, false)) := by
  suffices ∀ k m v b, (Prod.fst ∘ Prod.snd)
      ((List.range k).foldl (fun s _ => twoValStep s) (m, v, b)) =
      v + if b then 0 else twoValAux k m by
    rw [twoVal_eq_twoValAux_size, this]
    simp
  intro k
  induction k with
  | zero =>
    intro _ _ b
    cases b <;> simp [twoValAux]
  | succ k ih =>
    intro m v b
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [twoValAux, show twoValStep (m, v, false) = if m ≠ 0 ∧ m % 2 = 0 then (m / 2, v + 1, false)
        else (m, v, true) by simp [twoValStep]]
      split_ifs
      · rw [ih]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [ih]
        simp
    · exact ih m v true

section PolyTime

attribute [local fun_prop] ComputableInPolyTime.binary_div' ComputableInPolyTime.binary_mod'

variable {α : Type} {encIn : α ↪ List Bool}

/-- **The `2`-adic valuation is polynomial-time**, on binary integers, in unary. -/
theorem twoVal_polyTime : ComputableInPolyTime twoVal encIntBin encUnary := by
  let encS := encProd encNat (encProd encUnary encBool)
  exact ((ComputableInPolyTime.fst encUnary encBool).comp
    ((ComputableInPolyTime.snd encNat _).comp
      (ComputableInPolyTime.foldlWithInput_of_bounded_growth
        (encA := encUnary) (encL := encList encUnary)
        (list := fun z : ℤ => List.range z.natAbs.size) (step := fun _ s _ => twoValStep s)
        (by fun_prop : ComputableInPolyTime (fun z : ℤ => (z.natAbs, 0, false)) encIntBin encS)
        ⟨by fun_prop, by polytime [twoValStep], inferInstance, inferInstance⟩
        (growth := fun _ => 2) ⟨PolyBounded.const 2, fun _ ⟨m, v, b⟩ _ _ => by
          have hdiv : (encNat (m / 2)).length ≤ (encNat m).length :=
            Nat.size_eq_bits_len (m / 2) ▸ Nat.size_eq_bits_len m ▸
              Nat.size_le_size (Nat.div_le_self _ _)
          simp only [twoValStep]
          split_ifs <;> cases b <;> enc_len [encS]⟩))).of_enc_eq fun z =>
    congrArg encUnary (twoVal_eq_foldl z)

end PolyTime


/-! ### Residues of integers -/

/-- The odd part of an integer in sign-magnitude form. -/
theorem ediv_two_pow_twoVal (n : ℤ) :
    n / 2 ^ twoVal n = if n < 0 then -((n.natAbs / 2 ^ twoVal n : ℕ) : ℤ)
      else ((n.natAbs / 2 ^ twoVal n : ℕ) : ℤ) := by
  have hdvd : (2 : ℤ) ^ twoVal n ∣ (n.natAbs : ℤ) := by
    rw [twoVal_eq]; exact_mod_cast pow_multiplicity_dvd 2 n.natAbs
  generalize twoVal n = v at *
  split_ifs with h
  · rw [Int.natCast_ediv, Nat.cast_pow, Nat.cast_ofNat, ← Int.neg_ediv_of_dvd hdvd,
      Int.ofNat_natAbs_of_nonpos h.le, neg_neg]
  · rw [Int.natCast_ediv, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_of_nonneg (not_lt.mp h)]

/-- The residue of an integer power of two. -/
theorem toNat_two_pow_emod (k p : ℕ) : ((2 : ℤ) ^ k % 2 ^ p).toNat = 2 ^ k % 2 ^ p := by
  rw [show (2 : ℤ) ^ k % 2 ^ p = ((2 ^ k % 2 ^ p : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]

/-- The residue of a natural number. -/
theorem toNat_natCast_emod (m p : ℕ) : ((m : ℤ) % 2 ^ p).toNat = m % 2 ^ p := by
  rw [show (m : ℤ) % 2 ^ p = ((m % 2 ^ p : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]

section PolyTime

variable {α : Type} {encIn : α ↪ List Bool}

attribute [local fun_prop] twoVal_polyTime ComputableInPolyTime.binary_div'
  ComputableInPolyTime.binary_mod'

/-- The odd part of a binary integer. -/
theorem oddPart_polyTime {z : α → ℤ} (hz : ComputableInPolyTime z encIn encIntBin) :
    ComputableInPolyTime (fun x => z x / 2 ^ twoVal (z x)) encIn encIntBin :=
  (ComputableInPolyTime.intBin_signMagnitude'
    (by fun_prop : ComputableInPolyTime (fun x => decide (z x < 0)) encIn encBool)
    (by fun_prop : ComputableInPolyTime (fun x => (z x).natAbs / 2 ^ twoVal (z x)) encIn encNat)
  ).of_enc_eq fun x => by
    simp only [decide_eq_true_eq, ediv_two_pow_twoVal (z x)]

/-- The residue modulo `2 ^ p` of a binary integer, with `p` in unary. -/
theorem residue_polyTime {n : α → ℤ} {p : α → ℕ}
    (hn : ComputableInPolyTime n encIn encIntBin) (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x => (n x % 2 ^ p x).toNat) encIn encNat :=
  (ComputableInPolyTime.intBin_emodNat' hn
    (ComputableInPolyTime.binary_two_pow.comp hp)).of_enc_eq fun x => by
    simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]

/-- An integer as a constant coefficient list, from its residue. -/
theorem intConst_polyTime {p : α → ℕ} {fl : α → List ℕ} {n : α → ℤ}
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hres : ComputableInPolyTime (fun x => (n x % 2 ^ p x).toNat) encIn encNat) :
    ComputableInPolyTime (fun x => intConst (p x) (fl x) (n x)) encIn (encList encNat) := by
  have := hres.comp (ComputableInPolyTime.fst encIn encUnary)
  polytime [intConst]

/-- The constant list of a power of two `2 ^ k`, with `k` in unary. -/
theorem intConst_two_pow_polyTime {p : α → ℕ} {fl : α → List ℕ} {k : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => intConst (p x) (fl x) ((2 : ℤ) ^ k x)) encIn
      (encList encNat) :=
  intConst_polyTime hfl ((by fun_prop : ComputableInPolyTime (fun x => 2 ^ k x % 2 ^ p x)
    encIn encNat).of_enc_eq fun x => by simp only [toNat_two_pow_emod])

/-- The constant list of a binary natural number. -/
theorem intConst_natCast_polyTime {p : α → ℕ} {fl : α → List ℕ} {m : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x => intConst (p x) (fl x) (m x : ℤ)) encIn (encList encNat) :=
  intConst_polyTime hfl ((by fun_prop : ComputableInPolyTime (fun x => m x % 2 ^ p x)
    encIn encNat).of_enc_eq fun x => by simp only [toNat_natCast_emod])

/-- The constant list of the odd part of a binary integer. -/
theorem intConst_oddPart_polyTime {p : α → ℕ} {fl : α → List ℕ} {z : α → ℤ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hz : ComputableInPolyTime z encIn encIntBin) :
    ComputableInPolyTime (fun x => intConst (p x) (fl x) (z x / 2 ^ twoVal (z x))) encIn
      (encList encNat) :=
  intConst_polyTime hfl (residue_polyTime (oddPart_polyTime hz) hp)

/-! ### Sums and products of lists -/

/-- **Products of computed lists of coefficient lists are polynomial-time.** -/
theorem prodList_polyTime {p : α → ℕ} {fl : α → List ℕ} {cs : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hcs : ComputableInPolyTime cs encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => prodList (p x) (fl x) (cs x)) encIn (encList encNat) :=
  ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encList encNat) (encL := encList (encList encNat))
    (step := fun x acc c => mul (p x) (fl x) acc c) (computableInPolyTime_one hfl)
    ⟨hcs, by fun_prop, inferInstance, inferInstance⟩
    ⟨polyBounded_reducedLength hp hfl, fun _ _ _ _ =>
      (length_encList_le (length_mul ..) fun _ h => lt_of_mem_mul h).trans (Nat.le_add_left _ _)⟩

/-- **Sums of computed lists of coefficient lists are polynomial-time.** -/
theorem sumList_polyTime {p : α → ℕ} {fl : α → List ℕ} {cs : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hcs : ComputableInPolyTime cs encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => sumList (p x) (fl x) (cs x)) encIn (encList encNat) :=
  ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encList encNat) (encL := encList (encList encNat))
    (step := fun x acc c => add (p x) (fl x) acc c) (by polytime [zero])
    ⟨hcs, by fun_prop, inferInstance, inferInstance⟩
    ⟨polyBounded_reducedLength hp hfl, fun _ _ _ _ =>
      (length_encList_le (length_add ..) fun _ h => lt_of_mem_add h).trans (Nat.le_add_left _ _)⟩

/-! ### Kernel values and cross ratios -/

/-- The linear factor `u + 2 ^ k ζ` for the odd part `u` of a binary integer. -/
theorem linFactor_polyTime {p : α → ℕ} {fl : α → List ℕ} {z : α → ℤ} {k : α → ℕ}
    {ζ : α → List ℕ} (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hz : ComputableInPolyTime z encIn encIntBin) (hk : ComputableInPolyTime k encIn encUnary)
    (hζ : ComputableInPolyTime ζ encIn (encList encNat)) :
    ComputableInPolyTime (fun x => linFactor (p x) (fl x) (z x / 2 ^ twoVal (z x)) (k x) (ζ x))
      encIn (encList encNat) :=
  computableInPolyTime_add hp hfl (intConst_oddPart_polyTime hp hfl hz)
    (computableInPolyTime_mul hp hfl (intConst_two_pow_polyTime hp hfl hk) hζ)

/-- The grid of `L` slots, with `L` in unary, as binary integers. -/
theorem gridList_polyTime : ComputableInPolyTime gridList encUnary (encList encIntBin) := by
  polytime [gridList]

end PolyTime


section PolyTime

attribute [local fun_prop] twoVal_polyTime intConst_two_pow_polyTime intConst_natCast_polyTime
  intConst_oddPart_polyTime prodList_polyTime sumList_polyTime linFactor_polyTime gridList_polyTime

variable {α : Type} {encIn : α ↪ List Bool}

/-- **The odd part of `C'(0)` is polynomial-time**, with `L` in unary. -/
theorem kernelUnitDen_polyTime {p : α → ℕ} {fl : α → List ℕ} {L : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hL : ComputableInPolyTime L encIn encUnary) :
    ComputableInPolyTime (fun x => kernelUnitDen (p x) (fl x) (L x)) encIn (encList encNat) := by
  polytime [kernelUnitDen]

/-- **The kernel unit is polynomial-time.** -/
theorem kernelUnitList_polyTime {p : α → ℕ} {fl : α → List ℕ} {L : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hL : ComputableInPolyTime L encIn encUnary) :
    ComputableInPolyTime (fun x => kernelUnitList (p x) (fl x) (L x)) encIn (encList encNat) :=
  computableInPolyTime_inv hp hfl (kernelUnitDen_polyTime hp hfl hL)

attribute [local fun_prop] kernelUnitList_polyTime

/-- **Kernel values are polynomial-time**, with `a` and `L` in unary and `t`, `d` binary. -/
theorem kernelValueList_polyTime {p : α → ℕ} {fl : α → List ℕ} {a L : α → ℕ} {t d : α → ℤ}
    {ζ : α → List ℕ} (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary) (hL : ComputableInPolyTime L encIn encUnary)
    (ht : ComputableInPolyTime t encIn encIntBin) (hd : ComputableInPolyTime d encIn encIntBin)
    (hζ : ComputableInPolyTime ζ encIn (encList encNat)) :
    ComputableInPolyTime (fun x => kernelValueList (p x) (fl x) (a x) (L x) (t x) (d x) (ζ x))
      encIn (encList encNat) := by
  polytime [kernelValueList]

/-- **Cross ratios are polynomial-time.** -/
theorem crossRatioList_polyTime {p : α → ℕ} {fl : α → List ℕ} {a i : α → ℕ} {t d : α → ℤ}
    {ζ : α → List ℕ} (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (ht : ComputableInPolyTime t encIn encIntBin) (hd : ComputableInPolyTime d encIn encIntBin)
    (hζ : ComputableInPolyTime ζ encIn (encList encNat)) :
    ComputableInPolyTime (fun x => crossRatioList (p x) (fl x) (a x) (i x) (t x) (d x) (ζ x))
      encIn (encList encNat) := by
  polytime [crossRatioList]

end PolyTime


/-- Ports with the bits on them, such as the column ports of a packet context: each port is the pair
`(slot, b)` of its slot in binary and the bit `b` on it. The pairs are framed and concatenated in
port order, each with its slot framed. -/
abbrev encPortBits : List (ℕ × Bool) ↪ List Bool := encList (encProd encNat encBool)

section PolyTime

attribute [local fun_prop] intConst_natCast_polyTime sumList_polyTime kernelValueList_polyTime
  crossRatioList_polyTime ComputableInPolyTime.binary_div' ComputableInPolyTime.binary_mod'

variable {α : Type} {encIn : α ↪ List Bool}

/-- **Local forms are polynomial-time**, with the column ports in binary. -/
theorem localFormList_polyTime {p : α → ℕ} {fl : α → List ℕ} {a L : α → ℕ} {t : α → ℤ}
    {cols : α → List (ℕ × Bool)} {x : α → ℕ} {ζ : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary) (hL : ComputableInPolyTime L encIn encUnary)
    (ht : ComputableInPolyTime t encIn encIntBin)
    (hcols : ComputableInPolyTime cols encIn encPortBits)
    (hx : ComputableInPolyTime x encIn encNat)
    (hζ : ComputableInPolyTime ζ encIn (encList encNat)) :
    ComputableInPolyTime (fun z => localFormList (p z) (fl z) (a z) (L z) (t z) (cols z) (x z)
      (ζ z)) encIn (encList encNat) := by
  polytime [localFormList, zero]

/-- **Mode coefficients are polynomial-time**, with the slots in binary and the exponent `b` in
unary. -/
theorem modeCoeffList_polyTime {p : α → ℕ} {fl : α → List ℕ} {a L i : α → ℕ} {t : α → ℤ}
    {differ : α → Bool} {x y₀ b : α → ℕ} {ζ : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary) (hL : ComputableInPolyTime L encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) (ht : ComputableInPolyTime t encIn encIntBin)
    (hdiffer : ComputableInPolyTime differ encIn encBool)
    (hx : ComputableInPolyTime x encIn encNat) (hy₀ : ComputableInPolyTime y₀ encIn encNat)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hζ : ComputableInPolyTime ζ encIn (encList encNat)) :
    ComputableInPolyTime (fun z => modeCoeffList (p z) (fl z) (a z) (L z) (i z) (t z) (differ z)
      (x z) (y₀ z) (b z) (ζ z)) encIn (encList encNat) := by
  polytime [modeCoeffList, zero]

/-- **Mode values are polynomial-time**, with the exponent `b` in unary. -/
theorem modeValueList_polyTime {p : α → ℕ} {fl : α → List ℕ} {i : α → ℕ} {differ : α → Bool}
    {cols : α → List (ℕ × Bool)} {y₀ b : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hdiffer : ComputableInPolyTime differ encIn encBool)
    (hcols : ComputableInPolyTime cols encIn encPortBits)
    (hy₀ : ComputableInPolyTime y₀ encIn encNat) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun z => modeValueList (p z) (fl z) (i z) (differ z) (cols z) (y₀ z)
      (b z)) encIn (encList encNat) := by
  polytime [modeValueList, zero]

attribute [local fun_prop] localFormList_polyTime modeCoeffList_polyTime

/-- **Row terms are polynomial-time**, with `nb` in unary and the mode index in binary. -/
theorem rowTermList_polyTime {p : α → ℕ} {fl : α → List ℕ} {a L i nb : α → ℕ} {t : α → ℤ}
    {differ : α → Bool} {cols : α → List (ℕ × Bool)} {ζ : α → List ℕ} {r : α → ℕ × Bool}
    {o : α → Option ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary) (hL : ComputableInPolyTime L encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) (ht : ComputableInPolyTime t encIn encIntBin)
    (hnb : ComputableInPolyTime nb encIn encUnary)
    (hdiffer : ComputableInPolyTime differ encIn encBool)
    (hcols : ComputableInPolyTime cols encIn encPortBits)
    (hζ : ComputableInPolyTime ζ encIn (encList encNat))
    (hr : ComputableInPolyTime r encIn (encProd encNat encBool))
    (ho : ComputableInPolyTime o encIn (encSilentOption encNat)) :
    ComputableInPolyTime (fun z => rowTermList (p z) (fl z) (a z) (L z) (i z) (t z) (nb z)
      (differ z) (cols z) (ζ z) (r z) (o z)) encIn (encList encNat) := by
  let m (q : α × ℕ) := modeCoeffList (p q.1) (fl q.1) (a q.1) (L q.1) (i q.1) (t q.1)
    (differ q.1) (r q.1).1 (q.2 / nb q.1) (min (nb q.1) (q.2 % nb q.1)) (ζ q.1)
  have : ComputableInPolyTime m (encProd encIn encNat) (encList encNat) := by fun_prop
  unfold rowTermList
  option_match_to_elim
  refine ComputableInPolyTime.optionElimWithInput ho (by fun_prop)
    ((by polytime [zero] : ComputableInPolyTime (fun q : α × ℕ =>
      if nb q.1 = 0 then zero (fl q.1) else if (r q.1).2 then m q else neg (p q.1) (fl q.1) (m q))
      (encProd encIn encNat) (encList encNat)).of_enc_eq fun q => ?_)
  by_cases h0 : nb q.1 = 0
  · simp [h0]
  · simp [m, h0, min_eq_right (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le]

end PolyTime


/-! ### Coefficient extraction for a packet -/

/-- **The context of a packet entry**: the precision `p` and the coefficients `fl` of `f`, the
bit counts `a` and `i`, the number of slots `L = 2 ^ a` and of tiles `tiles = 2 ^ (i + 1)`, the
grid point `t`, the number `nb` of exponents per tile, whether the two symbols of the packet are
the group (`e₁`, `e₂`) and whether they differ, the column ports, and `ζ`. -/
structure PacketCtx where
  /-- The precision. -/
  p : ℕ
  /-- The coefficients of `f` below the leading one. -/
  fl : List ℕ
  /-- The number of slot bits. -/
  a : ℕ
  /-- The number of slots, `2 ^ a`. -/
  L : ℕ
  /-- The digit of the tiles. -/
  i : ℕ
  /-- The number of tiles, `2 ^ (i + 1)`. -/
  tiles : ℕ
  /-- The grid point. -/
  t : ℤ
  /-- The number of exponents per tile. -/
  nb : ℕ
  /-- Whether the first symbol is the group. -/
  e₁ : Bool
  /-- Whether the second symbol is the group. -/
  e₂ : Bool
  /-- Whether the two symbols differ. -/
  differ : Bool
  /-- The column ports: slots and bits. -/
  cols : List (ℕ × Bool)
  /-- The interpolation value. -/
  ζ : List ℕ
  deriving Inhabited

namespace PacketCtx

/-- A packet context as nested pairs. -/
def equivProd : PacketCtx ≃ (ℕ × List ℕ) × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℤ × (ℕ ×
    ((Bool × Bool × Bool) × (List (ℕ × Bool) × List ℕ)))))) where
  toFun c := ((c.p, c.fl), ((c.a, c.L), ((c.i, c.tiles), (c.t, (c.nb,
    ((c.e₁, c.e₂, c.differ), (c.cols, c.ζ)))))))
  invFun
    | ((p, fl), ((a, L), ((i, tiles), (t, (nb, ((e₁, e₂, differ), (cols, ζ))))))) =>
      ⟨p, fl, a, L, i, tiles, t, nb, e₁, e₂, differ, cols, ζ⟩
  left_inv _ := rfl
  right_inv
    | ((_, _), ((_, _), ((_, _), (_, (_, ((_, _, _), (_, _))))))) => rfl

/-- The encoding of the nested pairs of a packet context. -/
abbrev encFields : (ℕ × List ℕ) × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℤ × (ℕ ×
    ((Bool × Bool × Bool) × (List (ℕ × Bool) × List ℕ)))))) ↪ List Bool :=
  encProd (encProd encUnary (encList encNat))
    (encProd (encProd encUnary encUnary) (encProd (encProd encUnary encUnary)
      (encProd encIntBin (encProd encUnary (encProd (encProd encBool (encProd encBool encBool))
        (encProd encPortBits (encList encNat)))))))

/-- **The encoding of a packet context**: the counts in unary, `t` in binary sign-magnitude
form, and the lists in binary. -/
def enc : PacketCtx ↪ List Bool := encOfEquiv equivProd encFields

/-- Construct a packet context from polynomial-time fields, using its existing encoding:
counts are unary, the grid point is in binary sign-magnitude form, and list entries are binary. -/
@[fun_prop]
theorem mk_polyTime {δ : Type} {encIn : δ ↪ List Bool}
    {p a L i tiles nb : δ → ℕ} {fl ζ : δ → List ℕ} {t : δ → ℤ}
    {e₁ e₂ differ : δ → Bool} {cols : δ → List (ℕ × Bool)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary)
    (hL : ComputableInPolyTime L encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (htiles : ComputableInPolyTime tiles encIn encUnary)
    (ht : ComputableInPolyTime t encIn encIntBin)
    (hnb : ComputableInPolyTime nb encIn encUnary)
    (he₁ : ComputableInPolyTime e₁ encIn encBool)
    (he₂ : ComputableInPolyTime e₂ encIn encBool)
    (hdiffer : ComputableInPolyTime differ encIn encBool)
    (hcols : ComputableInPolyTime cols encIn encPortBits)
    (hζ : ComputableInPolyTime ζ encIn (encList encNat)) :
    ComputableInPolyTime (fun x => PacketCtx.mk (p x) (fl x) (a x) (L x) (i x) (tiles x)
      (t x) (nb x) (e₁ x) (e₂ x) (differ x) (cols x) (ζ x)) encIn enc :=
  ((hp.prod hfl).prod ((ha.prod hL).prod ((hi.prod htiles).prod (ht.prod
    (hnb.prod ((he₁.prod (he₂.prod hdiffer)).prod (hcols.prod hζ))))))).of_enc_eq fun _ => rfl

private theorem toProd_polyTime : ComputableInPolyTime equivProd enc encFields :=
  ComputableInPolyTime.of_eq fun _ => rfl

attribute [local fun_prop] toProd_polyTime

/-- The precision, in polynomial time. -/
theorem p_polyTime : ComputableInPolyTime PacketCtx.p enc encUnary := by
  change ComputableInPolyTime (fun c => (equivProd c).1.1) enc encUnary; fun_prop
/-- The coefficients of `f`, in polynomial time. -/
theorem fl_polyTime : ComputableInPolyTime PacketCtx.fl enc (encList encNat) := by
  change ComputableInPolyTime (fun c => (equivProd c).1.2) enc (encList encNat); fun_prop
/-- The number of slot bits, in polynomial time. -/
theorem a_polyTime : ComputableInPolyTime PacketCtx.a enc encUnary := by
  change ComputableInPolyTime (fun c => (equivProd c).2.1.1) enc encUnary; fun_prop
/-- The number of slots, in polynomial time. -/
theorem L_polyTime : ComputableInPolyTime PacketCtx.L enc encUnary := by
  change ComputableInPolyTime (fun c => (equivProd c).2.1.2) enc encUnary; fun_prop
/-- The digit of the tiles, in polynomial time. -/
theorem i_polyTime : ComputableInPolyTime PacketCtx.i enc encUnary := by
  change ComputableInPolyTime (fun c => (equivProd c).2.2.1.1) enc encUnary; fun_prop
/-- The number of tiles, in polynomial time. -/
theorem tiles_polyTime : ComputableInPolyTime PacketCtx.tiles enc encUnary := by
  change ComputableInPolyTime (fun c => (equivProd c).2.2.1.2) enc encUnary; fun_prop
/-- The grid point, in polynomial time. -/
theorem t_polyTime : ComputableInPolyTime PacketCtx.t enc encIntBin := by
  change ComputableInPolyTime (fun c => (equivProd c).2.2.2.1) enc encIntBin; fun_prop
/-- The number of exponents per tile, in polynomial time. -/
theorem nb_polyTime : ComputableInPolyTime PacketCtx.nb enc encUnary := by
  change ComputableInPolyTime (fun c => (equivProd c).2.2.2.2.1) enc encUnary; fun_prop
/-- Whether the first symbol is the group, in polynomial time. -/
theorem e₁_polyTime : ComputableInPolyTime PacketCtx.e₁ enc encBool := by
  change ComputableInPolyTime (fun c => (equivProd c).2.2.2.2.2.1.1) enc encBool; fun_prop
/-- Whether the second symbol is the group, in polynomial time. -/
theorem e₂_polyTime : ComputableInPolyTime PacketCtx.e₂ enc encBool := by
  change ComputableInPolyTime (fun c => (equivProd c).2.2.2.2.2.1.2.1) enc encBool; fun_prop
/-- Whether the symbols differ, in polynomial time. -/
theorem differ_polyTime : ComputableInPolyTime PacketCtx.differ enc encBool := by
  change ComputableInPolyTime (fun c => (equivProd c).2.2.2.2.2.1.2.2) enc encBool; fun_prop
/-- The column ports, in polynomial time. -/
theorem cols_polyTime : ComputableInPolyTime PacketCtx.cols enc encPortBits := by
  change ComputableInPolyTime (fun c => (equivProd c).2.2.2.2.2.2.1) enc encPortBits; fun_prop
/-- The interpolation value, in polynomial time. -/
theorem ζ_polyTime : ComputableInPolyTime PacketCtx.ζ enc (encList encNat) := by
  change ComputableInPolyTime (fun c => (equivProd c).2.2.2.2.2.2.2) enc (encList encNat); fun_prop

end PacketCtx

attribute [local fun_prop] PacketCtx.p_polyTime PacketCtx.fl_polyTime PacketCtx.a_polyTime
  PacketCtx.L_polyTime PacketCtx.i_polyTime PacketCtx.tiles_polyTime PacketCtx.t_polyTime
  PacketCtx.nb_polyTime PacketCtx.e₁_polyTime PacketCtx.e₂_polyTime PacketCtx.differ_polyTime
  PacketCtx.cols_polyTime PacketCtx.ζ_polyTime rowTermList_polyTime
  ComputableInPolyTime.binary_div' ComputableInPolyTime.binary_mod'

/-- The dense indices of the modes of a packet whose tiles target the group. -/
def targetModes (c : PacketCtx) : List ℕ :=
  (List.range (c.tiles * c.nb)).filter fun k => modeTargets c.i c.e₁ c.e₂ (k / c.nb)

/-- **Coefficient extraction for a packet**: the precision, the target modes and the row
terms. -/
def packetTerms : CoeffScheme.Terms PacketCtx (ℕ × Bool) where
  prec c := (c.p, c.fl)
  modes := targetModes
  term c r o := rowTermList c.p c.fl c.a c.L c.i c.t c.nb c.differ c.cols c.ζ r o

/-- **The data of coefficient extraction for a packet are polynomial-time.** -/
theorem packetTerms_polyTime : packetTerms.PolyTime PacketCtx.enc (encProd encNat encBool) where
  prec := by dsimp only [packetTerms]; fun_prop
  modes := by
    have := ComputableInPolyTime.range_binary
    unfold packetTerms targetModes modeTargets
    fun_prop
  term := by dsimp only [packetTerms]; fun_prop

/-- **Coefficient extraction for a packet is correct**: with `tiles = 2 ^ (i + 1)`, the value of
the recursion in `A_p` is that of the coefficient extraction of `packetEntryList`. -/
theorem val_packetTerms_value (c : PacketCtx) (htiles : c.tiles = 2 ^ (c.i + 1))
    (rows : List (ℕ × Bool)) (γ : List ℕ) :
    val c.p c.fl (packetTerms.value c rows γ) =
      val c.p c.fl (listCoeffList c.p c.fl ((List.range (2 ^ (c.i + 1) * c.nb)).filter fun k =>
          modeTargets c.i c.e₁ c.e₂ (k / c.nb))
        (rows.map (rowTermList c.p c.fl c.a c.L c.i c.t c.nb c.differ c.cols c.ζ))
        (fun k => γ.getD k 0)) := by
  rw [val_listCoeffList (List.nodup_range.filter _), List.map_map]
  have h := packetTerms.val_value c (List.nodup_range.filter _) rows γ
  simp only [packetTerms, targetModes, htiles] at h
  exact h


/-! ### Packet entries natively -/

/-- The dense indices of the modes of a packet whose tiles have the group as source. -/
def sourceModes (c : PacketCtx) : List ℕ :=
  (List.range (c.tiles * c.nb)).filter fun k => modeSources c.i c.e₁ c.e₂ (k / c.nb)

/-- The product of the powers of the values of the source modes, at the exponents of a dense
list. -/
def sourceProduct (c : PacketCtx) (β : List ℕ) : List ℕ :=
  prodList c.p c.fl ((sourceModes c).map fun k =>
    pow c.p c.fl (modeValueList c.p c.fl c.i c.differ c.cols (k / c.nb) (k % c.nb)) (β.getD k 0))

/-- **A packet entry, natively**: coefficient extraction by the stack recursion, at the
exponents of the dense list `β`, times the product of the powers of the source mode values. -/
def packetEntryNative (c : PacketCtx) (rows : List (ℕ × Bool)) (β : List ℕ) : List ℕ :=
  mul c.p c.fl (packetTerms.value c rows β) (sourceProduct c β)

/-- **The native packet entry is `packetEntryList`** in `A_p`, when `tiles = 2 ^ (i + 1)`. -/
theorem val_packetEntryNative (c : PacketCtx) (htiles : c.tiles = 2 ^ (c.i + 1))
    (rows : List (ℕ × Bool)) (β : List ℕ) :
    val c.p c.fl (packetEntryNative c rows β) =
      val c.p c.fl (packetEntryList c.p c.fl c.a c.L c.i c.t c.nb c.e₁ c.e₂ c.differ
        (fun k => β.getD k 0) rows c.cols c.ζ) := by
  rw [packetEntryNative, packetEntryList, val_mul, val_mul, val_packetTerms_value c htiles,
    sourceProduct, sourceModes, htiles]

/-- **The native packet entry is the packet entry** (§D.4.6, p. 63): for a grid point `t` of
valuation `i < a`, `L = 2 ^ a`, `tiles = 2 ^ (i + 1)` and ports in slots below `L`, its value in
`A_p` is `packetEntry` at the reduction of `ℤ_(2)`, the value of `ζ`, and the exponents of `β`
at the dense indices of the modes. -/
theorem val_packetEntryNative_eq (c : PacketCtx) (hL : c.L = 2 ^ c.a) (hia : c.i < c.a)
    (htiles : c.tiles = 2 ^ (c.i + 1)) (ht : c.t ∈ cauchyGrid (2 ^ c.a))
    (hti : (2 : ℤ) ^ c.i ∣ c.t) (hti' : ¬ (2 : ℤ) ^ (c.i + 1) ∣ c.t)
    {rows : List (ℕ × Bool)} (hrows : ∀ r ∈ rows, r.1 < 2 ^ c.a)
    (hcols : ∀ r ∈ c.cols, r.1 < 2 ^ c.a) (β : List ℕ) :
    val c.p c.fl (packetEntryNative c rows β) =
      packetEntry (p := c.nb) (scalarHom c.p c.fl) (val c.p c.fl c.ζ) c.a c.i c.t c.e₁ c.e₂
        c.differ (fun Z => β.getD (finProdFinEquiv Z) 0) rows c.cols := by
  rw [val_packetEntryNative c htiles, val_packetEntryList hL hia ht hti hti' c.nb c.e₁ c.e₂
    c.differ _ hrows hcols]

/-- **The native packet entry in every ring receiving `A_p`.** Along a ring map `ψ : A_p → S`
with `2` nilpotent in `S`, the value of the native entry is `packetEntry` over `S` at any ring
map `κ : ℤ_(2) → S` and at the image of `ζ`; with `child_tensor_inr_cauchyModeSplitting`, it is
the entry of a packet vertex of a child network over `S`. -/
theorem map_val_packetEntryNative {S : Type*} [CommRing S] (c : PacketCtx)
    (ψ : Ring c.p c.fl →+* S) {n : ℕ} (hn : (2 : S) ^ n = 0) (κ : ℤ₍₂₎ →+* S)
    (hL : c.L = 2 ^ c.a) (hia : c.i < c.a) (htiles : c.tiles = 2 ^ (c.i + 1))
    (ht : c.t ∈ cauchyGrid (2 ^ c.a)) (hti : (2 : ℤ) ^ c.i ∣ c.t)
    (hti' : ¬ (2 : ℤ) ^ (c.i + 1) ∣ c.t) {rows : List (ℕ × Bool)}
    (hrows : ∀ r ∈ rows, r.1 < 2 ^ c.a) (hcols : ∀ r ∈ c.cols, r.1 < 2 ^ c.a) (β : List ℕ) :
    ψ (val c.p c.fl (packetEntryNative c rows β)) =
      packetEntry (p := c.nb) κ (ψ (val c.p c.fl c.ζ)) c.a c.i c.t c.e₁ c.e₂ c.differ
        (fun Z => β.getD (finProdFinEquiv Z) 0) rows c.cols := by
  rw [val_packetEntryNative c htiles, map_val_packetEntryList ψ hn κ hL hia ht hti hti' c.nb
    c.e₁ c.e₂ c.differ _ hrows hcols]

section Certificate

/-- The input of the native packet evaluator: a context, the row ports and the dense exponents,
the exponents in unary. -/
abbrev encEntryInput : PacketCtx × (List (ℕ × Bool) × List ℕ) ↪ List Bool :=
  encProd PacketCtx.enc (encProd (encList (encProd encNat encBool)) (encList encUnary))

/-- The root of coefficient extraction, with the exponents re-encoded in binary. -/
theorem node_polyTime :
    ComputableInPolyTime (fun q : PacketCtx × (List (ℕ × Bool) × List ℕ) =>
        (⟨q.1, q.2.1, q.2.2⟩ : CoeffScheme.Node PacketCtx (ℕ × Bool)))
      encEntryInput (CoeffScheme.Terms.encNode PacketCtx.enc (encProd encNat encBool)) := by
  have hβ' : ComputableInPolyTime (fun q : PacketCtx × (List (ℕ × Bool) × List ℕ) => q.2.2)
      encEntryInput (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (g := fun q : PacketCtx × (List (ℕ × Bool) × List ℕ) => q.2.2) (by fun_prop)).of_enc_eq
      fun _ => by simp
  open scoped CoeffScheme.Terms in fun_prop

attribute [local fun_prop] prodList_polyTime modeValueList_polyTime

/-- The source product is polynomial-time, with the exponents in unary. -/
theorem sourceProduct_polyTime :
    ComputableInPolyTime (fun q : PacketCtx × (List (ℕ × Bool) × List ℕ) =>
      sourceProduct q.1 q.2.2) encEntryInput (encList encNat) := by
  have := ComputableInPolyTime.range_binary
  have := ComputableInPolyTime.listGetD_binary (encIn := encProd encEntryInput encNat)
    (encA := encUnary) (l := fun z => Prod.snd (Prod.snd z.1)) (i := Prod.snd) 0
    (by fun_prop) (by fun_prop)
  refine (by polytime [modeSources] : ComputableInPolyTime
      (fun q : PacketCtx × (List (ℕ × Bool) × List ℕ) =>
        prodList q.1.p q.1.fl (((List.range (q.1.tiles * q.1.nb)).filter fun k =>
          modeSources q.1.i q.1.e₁ q.1.e₂ (k / q.1.nb)).map fun k =>
            pow q.1.p q.1.fl (modeValueList q.1.p q.1.fl q.1.i q.1.differ q.1.cols
              (k / q.1.nb) (min q.1.nb (k % q.1.nb))) ((Prod.snd q.2).getD k 0)))
      encEntryInput (encList encNat)).of_enc_eq fun q =>
    congrArg (encList encNat) (congrArg (prodList q.1.p q.1.fl)
      (List.map_congr_left fun k hk => by
        have := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [min_eq_right (Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at this)).le]))

/-- The final product of the native packet evaluator is polynomial-time. -/
theorem mulFinal_polyTime :
    ComputableInPolyTime (fun z : (PacketCtx × (List (ℕ × Bool) × List ℕ)) × (List ℕ × List ℕ) =>
      mul z.1.1.p z.1.1.fl z.2.1 z.2.2)
      (encProd encEntryInput (encProd (encList encNat) (encList encNat))) (encList encNat) := by
  fun_prop

/-- **The native packet evaluator**: one native machine for `packetEntryNative` on every
context, row ports and dense exponents (in unary). Its time is that of the stack recursion of
coefficient extraction (`CoeffScheme.Terms.valueCertificate_le`, `exp(O(L log m))` times a
polynomial), plus polynomial time. -/
noncomputable def entryCertificate :
    NativeCertificate (Function.uncurry fun c : PacketCtx => Function.uncurry (packetEntryNative c))
      encEntryInput (encList encNat) :=
  ((NativeCertificate.ofPolyTime mulFinal_polyTime).comp
    ((NativeCertificate.ofPolyTime ComputableInPolyTime.id').prod
      (((CoeffScheme.Terms.valueCertificate packetTerms_polyTime).comp
        (NativeCertificate.ofPolyTime node_polyTime)).prod
        (NativeCertificate.ofPolyTime sourceProduct_polyTime)))).congr fun _ => rfl


/-- The value of coefficient extraction is reduced. -/
theorem reduced_value {C Rw : Type} (S : CoeffScheme.Terms C Rw) (x : C) (rows : List Rw)
    (γ : List ℕ) : SumOps.galois.Reduced (S.prec x) (S.value x rows γ) :=
  rows.casesOn (S.reduced_leafValue x γ) fun _ _ =>
    SumOps.galois.reduced_foldl (S.prec x) _ (SumOps.galois.reduced_add (S.prec x)) _ _
      (SumOps.galois.reduced_zero (S.prec x))

/-- The source product is reduced. -/
theorem reduced_sourceProduct (c : PacketCtx) (β : List ℕ) :
    SumOps.galois.Reduced (c.p, c.fl) (sourceProduct c β) :=
  SumOps.galois.reduced_foldl (c.p, c.fl) _ (SumOps.galois.reduced_mul (c.p, c.fl)) id _
    (SumOps.galois.reduced_one (c.p, c.fl))

/-- **The resources of the native packet evaluator.** There is `K` such that on an input of
length `n` with `m` target modes and `L` row ports, if the reduced coefficient lists of its
precision are at most `Rv` bits long, then with `Z = n + m + Rv + 2` the time is at most
`K (m + 2) ^ L Z ^ K` and the space at most `K Z ^ K`: the `exp(O(L log s))` time and polynomial
space of §D.4.6 (p. 63). -/
theorem entryCertificate_le :
    ∃ K : ℕ, ∀ (q : PacketCtx × (List (ℕ × Bool) × List ℕ)) (Rv : ℕ),
      (∀ y, SumOps.galois.Reduced (q.1.p, q.1.fl) y → (encList encNat y).length ≤ Rv) →
      entryCertificate.time q ≤
          K * ((targetModes q.1).length + 2) ^ ((Prod.fst ∘ Prod.snd) q).length *
          ((encEntryInput q).length + (targetModes q.1).length + Rv + 2) ^ K ∧
        entryCertificate.space q ≤
          K * ((encEntryInput q).length + (targetModes q.1).length + Rv + 2) ^ K := by
  let cI := NativeCertificate.ofPolyTime (ComputableInPolyTime.id' (encIn := encEntryInput))
  let cN := NativeCertificate.ofPolyTime node_polyTime
  let cP := NativeCertificate.ofPolyTime sourceProduct_polyTime
  let cM := NativeCertificate.ofPolyTime mulFinal_polyTime
  let overhead (z : (PacketCtx × (List (ℕ × Bool) × List ℕ)) × (List ℕ × List ℕ)) :=
    cI.time z.1 + cI.space z.1 + (cN.time z.1 + cN.space z.1) +
      (cP.time z.1 + cP.space z.1) + (cM.time z + cM.space z)
  obtain ⟨c, d, hover⟩ := (by
    growth_poly [NativeCertificate.ofPolyTime_isPolynomial _,
      NativeCertificate.ofPolyTime_isPolynomial node_polyTime,
      NativeCertificate.ofPolyTime_isPolynomial sourceProduct_polyTime,
      NativeCertificate.ofPolyTime_isPolynomial mulFinal_polyTime] :
    PolyBounded
      (fun z => (encProd encEntryInput (encProd (encList encNat) (encList encNat)) z).length)
      overhead).exists_le
  obtain ⟨K₁, hK₁⟩ := CoeffScheme.Terms.valueCertificate_le packetTerms_polyTime
  obtain ⟨K, hK⟩ :=
    (by growth_poly :
      PolyBounded id (fun Z : ℕ => c * (8 * Z) ^ d + K₁ * Z ^ K₁)).exists_le_self_pow
  refine ⟨K, fun ⟨ctx, rows, β⟩ Rv hRv => ?_⟩
  let q : PacketCtx × (List (ℕ × Bool) × List ℕ) := (ctx, rows, β)
  let Z := (encEntryInput q).length + (targetModes ctx).length + Rv + 2
  let nd : CoeffScheme.Node PacketCtx (ℕ × Bool) := ⟨ctx, rows, β⟩
  let E := ((targetModes ctx).length + 2) ^ rows.length
  let z := (q, (packetTerms.value ctx rows β, sourceProduct ctx β))
  have hnode : (CoeffScheme.Terms.encNode PacketCtx.enc (encProd encNat encBool) nd).length ≤
      (encEntryInput q).length := by
    have hβ : (encList encNat β).length ≤ (encList encUnary β).length := by
      simp only [length_encList, encUnary_apply, List.length_replicate]
      exact List.sum_le_sum fun k _ => Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (Nat.size_eq_bits_len k ▸ Nat.size_le.mpr Nat.lt_two_pow_self)) 1
    enc_len [q, nd, CoeffScheme.Terms.encNode_apply, CoeffScheme.Terms.encNodeFields]
  have := hRv _ (reduced_value packetTerms ctx rows β)
  have := hRv _ (reduced_sourceProduct ctx β)
  have hpow := Nat.pow_le_pow_left (show (CoeffScheme.Terms.encNode PacketCtx.enc
      (encProd encNat encBool) nd).length + (targetModes ctx).length + Rv + 2 ≤ Z by
    dsimp only [Z]
    omega) K₁
  have ⟨hvt, hvs⟩ := hK₁ nd Rv (by simpa only [packetTerms] using hRv)
  have htot : overhead z + K₁ * Z ^ K₁ ≤ K * Z ^ K :=
    (Nat.add_le_add_right ((hover z).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [z, Z]) _))) _).trans
      (hK Z (by dsimp only [id, Z]; omega))
  change cI.time q + (cN.time q +
      (CoeffScheme.Terms.valueCertificate packetTerms_polyTime).time nd +
      cP.time q) + cM.time z ≤ K * E * Z ^ K ∧
    cI.space q + (cN.space q + (CoeffScheme.Terms.valueCertificate packetTerms_polyTime).space nd +
      cP.space q) + cM.space z ≤ K * Z ^ K
  dsimp only [overhead, z, E, packetTerms, nd] at htot hvt hvs ⊢
  exact ⟨by nlinarith [hvt.trans (Nat.mul_le_mul_left _ hpow),
      Nat.one_le_pow rows.length ((targetModes ctx).length + 2) (by omega)],
    by linarith [hvs.trans (Nat.mul_le_mul_left _ hpow)]⟩

end Certificate

/-! ### Descriptors of packet vertices -/

/-- **The descriptor of a packet vertex**: a packet context, whose column ports are read from
the bits instead, the ports of the vertex in its port order, each `(isRow, slot)`, and the dense
exponents of the modes of the packet. -/
structure PacketDesc where
  /-- The packet context of a descriptor. -/
  ctx : PacketCtx
  /-- The ports of a descriptor, each `(isRow, slot)`. -/
  ports : List (Bool × ℕ)
  /-- The dense mode exponents of a descriptor. -/
  exponents : List ℕ
  deriving Inhabited

/-- The ports of one side, with the bits on them: the slots of the ports with `isRow = side`,
paired with their bits, in port order. -/
def sidePorts (ports : List (Bool × ℕ)) (bs : List Bool) (side : Bool) : List (ℕ × Bool) :=
  ((List.range ports.length).filter fun j => (ports.getD j (false, 0)).1 == side).map fun j =>
    ((ports.getD j (false, 0)).2, bs.getD j false)

/-- **The entry of a packet vertex at the bits on its ports**: the native packet entry, with the
row ports and the column ports read from the bits. -/
def packetVertexEntry (d : PacketDesc) (bs : List Bool) : List ℕ :=
  packetEntryNative { d.ctx with cols := sidePorts d.ports bs false }
    (sidePorts d.ports bs true) d.exponents

/-- Encoding of `PacketDesc`, encoding `(ctx, ports, exponents)` in field order as
`encProd PacketCtx.enc (encProd (encList (encProd encBool encNat)) (encList encUnary))`
(ports in binary, exponents in unary). -/
enc_structure encPacketDesc : PacketDesc where
  ctx : PacketCtx.enc, ports : (encList (encProd encBool encNat)), exponents : (encList encUnary)

/-- The ports of one side are polynomial-time. -/
theorem sidePorts_polyTime {α : Type} {encIn : α ↪ List Bool} {ports : α → List (Bool × ℕ)}
    {bs : α → List Bool} {side : α → Bool}
    (hports : ComputableInPolyTime ports encIn (encList (encProd encBool encNat)))
    (hbs : ComputableInPolyTime bs encIn encBits)
    (hside : ComputableInPolyTime side encIn encBool) :
    ComputableInPolyTime (fun x => sidePorts (ports x) (bs x) (side x)) encIn encPortBits := by
  polytime [sidePorts]

attribute [local fun_prop] sidePorts_polyTime

/-- The input of the native packet evaluator from a descriptor and the bits on its ports. -/
theorem entryInput_polyTime :
    ComputableInPolyTime (fun q : PacketDesc × List Bool =>
      (({ q.1.ctx with cols := sidePorts q.1.ports q.2 false } : PacketCtx),
        (sidePorts q.1.ports q.2 true, q.1.exponents)))
      (encProd encPacketDesc encBits) encEntryInput := by
  fun_prop

/-- **The native packet evaluator on descriptors**: one native machine for the entry of a packet
vertex at the bits on its ports, the `ev` of the direct summation of
`Cslib.Circuits.Frontier.DescribedNetwork` at coefficient lists (`SumOps.galois`). -/
noncomputable def vertexCertificate :
    NativeCertificate (fun q : PacketDesc × List Bool => packetVertexEntry q.1 q.2)
      (encProd encPacketDesc encBits) (encList encNat) :=
  (entryCertificate.comp (NativeCertificate.ofPolyTime entryInput_polyTime)).congr fun _ => rfl

/-- **The resources of the native packet evaluator on descriptors.** There is `K` such that on a
descriptor and bits of total length `n`, with `m` target modes and `L` row ports, if the reduced
coefficient lists of its precision are at most `Rv` bits long, then with `Z = n + m + Rv + 2` the
time is at most `K (m + 2) ^ L Z ^ K` and the space at most `K Z ^ K`. -/
theorem vertexCertificate_le :
    ∃ K : ℕ, ∀ (q : PacketDesc × List Bool) (Rv : ℕ),
      (∀ y, SumOps.galois.Reduced (q.1.ctx.p, q.1.ctx.fl) y → (encList encNat y).length ≤ Rv) →
      vertexCertificate.time q ≤ K * ((targetModes q.1.ctx).length + 2) ^
          (sidePorts q.1.ports q.2 true).length *
          ((encProd encPacketDesc encBits q).length + (targetModes q.1.ctx).length + Rv + 2) ^ K ∧
        vertexCertificate.space q ≤ K * ((encProd encPacketDesc encBits q).length +
          (targetModes q.1.ctx).length + Rv + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := entryCertificate_le
  let cI := NativeCertificate.ofPolyTime entryInput_polyTime
  let prepare (q : PacketDesc × List Bool) :=
    (({ q.1.ctx with cols := sidePorts q.1.ports q.2 false } : PacketCtx),
      (sidePorts q.1.ports q.2 true, q.1.exponents))
  let size : (PacketDesc × List Bool) × (ℕ × ℕ) → ℕ := fun ⟨q, m, Rv⟩ =>
    (encProd encPacketDesc encBits q).length + m + Rv + 2
  let bound : (PacketDesc × List Bool) × (ℕ × ℕ) → ℕ := fun ⟨q, m, Rv⟩ =>
    cI.time q + cI.space q + K₀ * ((encEntryInput (prepare q)).length + m + Rv + 2) ^ K₀
  obtain ⟨K, hK⟩ := (by
    growth_poly [NativeCertificate.ofPolyTime_isPolynomial entryInput_polyTime, entryInput_polyTime,
      show ∀ x, (encProd encPacketDesc encBits x.fst).length ≤ size x from
        fun ⟨_, _, _⟩ => by dsimp only [size]; omega,
      show ∀ x, x.snd.fst ≤ size x from fun ⟨_, _, _⟩ => by dsimp only [size]; omega,
      show ∀ x, x.snd.snd ≤ size x from fun ⟨_, _, _⟩ => by dsimp only [size]; omega] :
    PolyBounded size bound).exists_le_self_pow
  refine ⟨K, fun q Rv hRv => ?_⟩
  let E := ((targetModes q.1.ctx).length + 2) ^ (sidePorts q.1.ports q.2 true).length
  have hbound := hK (q, ((targetModes q.1.ctx).length, Rv)) (by dsimp only [size]; omega)
  have hv : entryCertificate.time (prepare q) ≤
      K₀ * E * ((encEntryInput (prepare q)).length + (targetModes q.1.ctx).length + Rv + 2) ^ K₀ ∧
    entryCertificate.space (prepare q) ≤
      K₀ * ((encEntryInput (prepare q)).length + (targetModes q.1.ctx).length + Rv + 2) ^ K₀ :=
    hK₀ (prepare q) Rv hRv
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
  change cI.time q + entryCertificate.time (prepare q) ≤ K * E * size (q, _, Rv) ^ K ∧
    cI.space q + entryCertificate.space (prepare q) ≤ K * size (q, _, Rv) ^ K
  dsimp only [bound] at hbound
  exact ⟨by nlinarith [hv.1], by linarith [hv.2]⟩

/-- **The entry of a packet vertex is the packet entry** at the row and column ports read from
its bits. -/
theorem val_packetVertexEntry (d : PacketDesc) (bs : List Bool) (hL : d.ctx.L = 2 ^ d.ctx.a)
    (hia : d.ctx.i < d.ctx.a) (htiles : d.ctx.tiles = 2 ^ (d.ctx.i + 1))
    (ht : d.ctx.t ∈ cauchyGrid (2 ^ d.ctx.a)) (hti : (2 : ℤ) ^ d.ctx.i ∣ d.ctx.t)
    (hti' : ¬ (2 : ℤ) ^ (d.ctx.i + 1) ∣ d.ctx.t) (hports : ∀ x ∈ d.ports, x.2 < 2 ^ d.ctx.a) :
    val d.ctx.p d.ctx.fl (packetVertexEntry d bs) =
      packetEntry (p := d.ctx.nb) (scalarHom d.ctx.p d.ctx.fl) (val d.ctx.p d.ctx.fl d.ctx.ζ)
        d.ctx.a d.ctx.i d.ctx.t d.ctx.e₁ d.ctx.e₂ d.ctx.differ
        (fun Z => d.exponents.getD (finProdFinEquiv Z) 0)
        (sidePorts d.ports bs true) (sidePorts d.ports bs false) := by
  have hside (side : Bool) : ∀ r ∈ sidePorts d.ports bs side, r.1 < 2 ^ d.ctx.a := fun r hr => by
    obtain ⟨_, hj, rfl⟩ := List.mem_map.mp hr
    exact hports _ (List.getD_eq_getElem _ _ (List.mem_range.mp (List.mem_filter.mp hj).1) ▸
      List.getElem_mem _)
  exact val_packetEntryNative_eq { d.ctx with cols := sidePorts d.ports bs false } hL hia htiles ht
    hti hti' (hside true) (hside false) d.exponents


end NativePacket

end Cslib.Circuits.Frontier
