/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.Karatsuba
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Computability.Circuit.Boolean.BitListSynthesis

/-!
# Stage Parameters, Canonical Fermat Encodings, and `B₂` Word Primitives

This module lays the foundation for the `Synthesis`-based `B₂` Schönhage–Strassen
Fermat-negacyclic multiplication circuit-size bounds in
`CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2`:

1. Dyadic stage parameters (`FermatStageParams`, `FermatStageParams.ofExp`) and the sharp
   multiplier-free Garner CRT congruence `(2 ^ m + 1) % 2 ^ (k + 2) = 1` for all `N ≥ 2`.
2. The `m`-bit pigeonhole obstruction (`not_injective_mBitFermat`) and canonical `(m + 1)`-bit
   Fermat residue encodings (`fermatWordMod`, `canonicalFermatBits`, `canonicalFermatWord`,
   `fermatAddBits`, `fermatSubBits`, `fermatMulPow2Bits`).
3. Core word-level synthesis primitives over `B2Interp = fullInterpretation (k := 2)`: De Morgan
   1-for-1 simulation, Karatsuba word multiplication, bitwise complement/mask/mux, ripple-carry
   addition/subtraction with unsigned comparison `ult`, and zero testing.

## Main definitions

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.B2Interp`: canonical full binary basis interpretation.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams.ofExp`: dyadic stage parameters.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatWordMod`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.canonicalFermatBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.canonicalFermatWord`: canonical `(m + 1)`-bit Fermat
  residue encoding.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatAddBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatSubBits`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatMulPow2Bits`: canonical Fermat-ring operations.

## Main results

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.FermatStageParams.garner_fermat_mod_pow_two_eq_one`:
  `(2 ^ m + 1) % 2 ^ (k + 2) = 1` for all `N ≥ 2`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.not_injective_mBitFermat`: `m`-bit pigeonhole
  obstruction for `ZMod (2 ^ m + 1)`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatWordMod_canonicalFermatBits`: left-inverse
  property of `(m + 1)`-bit Fermat residue decoding.

## Implementation notes

* Every residue in `ZMod (2 ^ m + 1)` is represented in `[0, 2 ^ m]` as an `(m + 1)`-bit `BitVec`
  (`canonicalFermatWord m z`) so that `2 ^ m ≡ -1 (mod 2 ^ m + 1)` has a unique bit pattern with
  top bit `m` set and all lower `m` bits clear.
* Word-synthesis lemmas operate in `Synthesis B2Interp s`, taking explicit availability hypotheses
  for `false` and `true` so downstream compound circuits pay the 2-gate constant cost once via
  `synthesis_b2_with_consts`.
-/

public section

namespace Cslib.Circuits.Boolean.FermatNegacyclicB2

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.BitListSynthesis

/-- Canonical full binary basis interpretation `fullInterpretation (k := 2)`. -/
abbrev B2Interp : Interpretation (fullSignature 2 Bool) Bool :=
  fullInterpretation (k := 2)

/-- Structured parameters for one Schönhage–Strassen dyadic Fermat-negacyclic stage at
`W = 2 ^ expN`. -/
structure FermatStageParams where
  /-- Dyadic exponent `N` with `W = 2 ^ N`. -/
  expN : ℕ
  /-- Transform log-length `k = (expN + 1) / 2` (`R = 2 ^ k`). -/
  fftLogLen : ℕ := (expN + 1) / 2
  /-- Limb log-width `β = expN / 2` (`b = 2 ^ β`, `R * b = 2 ^ expN`). -/
  limbLogWidth : ℕ := expN / 2
  /-- Recursive Fermat log-width `μ = β + 1` (`m = 2 ^ μ = 2 * b`). -/
  subFermatExp : ℕ := expN / 2 + 1

namespace FermatStageParams

/-- Canonical stage parameters at dyadic exponent `N`. -/
@[expose] def ofExp (N : ℕ) : FermatStageParams :=
  { expN := N }

@[simp] theorem fftLogLen_ofExp (N : ℕ) : (ofExp N).fftLogLen = (N + 1) / 2 := rfl

@[simp] theorem limbLogWidth_ofExp (N : ℕ) : (ofExp N).limbLogWidth = N / 2 := rfl

@[simp] theorem subFermatExp_ofExp (N : ℕ) : (ofExp N).subFermatExp = N / 2 + 1 := rfl

/-- Product of transform length `2 ^ k` and limb width `2 ^ β` equals `2 ^ N`. -/
theorem transformLen_mul_limbWidth (N : ℕ) :
    2 ^ (ofExp N).fftLogLen * 2 ^ (ofExp N).limbLogWidth = 2 ^ N := by
  rw [fftLogLen_ofExp, limbLogWidth_ofExp, ← pow_add, show (N + 1) / 2 + N / 2 = N by omega]

/-- Product of transform length `2 ^ k` and recursive Fermat width `2 ^ μ` equals `2 * 2 ^ N`. -/
theorem transformLen_mul_subFermatWidth (N : ℕ) :
    2 ^ (ofExp N).fftLogLen * 2 ^ (ofExp N).subFermatExp = 2 * 2 ^ N := by
  rw [fftLogLen_ofExp, subFermatExp_ofExp, ← pow_add, ← pow_succ',
    show (N + 1) / 2 + (N / 2 + 1) = N + 1 by omega]

/-- Exact shifted-halving identity `subFermatExp - 2 = (N - 2) / 2` for all `N ≥ 2`. -/
theorem subFermatExp_sub_two (N : ℕ) (hN : 2 ≤ N) :
    (ofExp N).subFermatExp - 2 = (N - 2) / 2 := by
  grind [subFermatExp_ofExp]

/-- Strict recursion decrease `subFermatExp < N` for all `N ≥ 4`. -/
theorem subFermatExp_lt {N : ℕ} (hN : 4 ≤ N) : (ofExp N).subFermatExp < N := by
  grind [subFermatExp_ofExp]

/-- Lower bound `3 ≤ subFermatExp` for all `N ≥ 4`. -/
theorem three_le_subFermatExp {N : ℕ} (hN : 4 ≤ N) : 3 ≤ (ofExp N).subFermatExp := by
  grind [subFermatExp_ofExp]

/-- Lower bound `2 ≤ fftLogLen` for all `N ≥ 4`. -/
theorem two_le_fftLogLen {N : ℕ} (hN : 4 ≤ N) : 2 ≤ (ofExp N).fftLogLen := by
  grind [fftLogLen_ofExp]

/-- Lower bound `2 ≤ limbLogWidth` for all `N ≥ 4`. -/
theorem two_le_limbLogWidth {N : ℕ} (hN : 4 ≤ N) : 2 ≤ (ofExp N).limbLogWidth := by
  grind [limbLogWidth_ofExp]

/-- Monotonicity `fftLogLen ≤ subFermatExp` for all `N : ℕ`. -/
theorem fftLogLen_le_subFermatExp (N : ℕ) : (ofExp N).fftLogLen ≤ (ofExp N).subFermatExp := by
  grind [fftLogLen_ofExp, subFermatExp_ofExp]

/-- Sharp Garner exponent inequality `k + 2 ≤ 2 ^ (β + 1)` for all `N ≥ 2` (failing at `N = 1`). -/
theorem modPowBits_le_subFermatWidth {N : ℕ} (hN : 2 ≤ N) :
    (ofExp N).fftLogLen + 2 ≤ 2 ^ (ofExp N).subFermatExp := by
  have := Nat.lt_two_pow_self (n := N / 2 - 1)
  have := Nat.pow_add 2 2 (N / 2 - 1)
  grind [fftLogLen_ofExp, subFermatExp_ofExp]

/-- Transform length `R = 2 ^ k` is strictly smaller than `2 ^ b` for `N ≥ 4`. -/
theorem transformLen_lt_two_pow_limbWidth {N : ℕ} (hN : 4 ≤ N) :
    2 ^ (ofExp N).fftLogLen < 2 ^ (2 ^ (ofExp N).limbLogWidth) := by
  have := Nat.lt_two_pow_self (n := N / 2 - 1)
  have := Nat.pow_succ 2 (N / 2 - 1)
  exact Nat.pow_lt_pow_right (by decide) (by grind [fftLogLen_ofExp, limbLogWidth_ofExp])

/-- **Multiplier-free Garner CRT inverse identity:** `(2 ^ m + 1) % 2 ^ (k + 2) = 1` for all
`N ≥ 2`. -/
theorem garner_fermat_mod_pow_two_eq_one {N : ℕ} (hN : 2 ≤ N) :
    (2 ^ (2 ^ (ofExp N).subFermatExp) + 1) % 2 ^ ((ofExp N).fftLogLen + 2) = 1 := by
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 (modPowBits_le_subFermatWidth hN)),
    zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]

end FermatStageParams

/-! ### 1. Pigeonhole obstruction, arithmetic helpers, and canonical `(m + 1)`-bit residues -/

/-- `2 ^ m + 1 ≤ 2 ^ (m + 1)` for all `m : ℕ`. -/
theorem two_pow_add_one_le_two_pow_succ (m : ℕ) : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
  grind [pow_succ, Nat.one_le_two_pow]

/-- Product of two numbers strictly below `2 ^ w` is strictly below `2 ^ (w + w)`. -/
theorem mul_lt_two_pow_add {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    a * b < 2 ^ (w + w) :=
  pow_add 2 w w ▸ Nat.mul_lt_mul'' ha hb

/-- Ceiling-power bound `2 ^ Nat.clog 2 y ≤ 2 * y` for every positive `y`. -/
theorem two_pow_clog_le_two_mul {y : ℕ} (hy : 1 ≤ y) : 2 ^ Nat.clog 2 y ≤ 2 * y := by
  rcases eq_or_lt_of_le hy with rfl | hy2
  · decide
  · have := Nat.pow_pred_clog_lt_self 2 hy2
    have := pow_succ' 2 (Nat.clog 2 y - 1)
    have := Nat.sub_add_cancel (Nat.clog_pos (by decide : 1 < 2) hy2)
    grind [Nat.pred_eq_sub_one]

/-- Wrapping subtraction-addition helper: `(M - y + x) % M = x - y` when `y ≤ x < M`. -/
theorem sub_add_mod_self {M x y : ℕ} (hyx : y ≤ x) (hxM : x < M) :
    (M - y + x) % M = x - y := by
  rw [show M - y + x = (x - y) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Modular reduction in the single-wrap range `[M, 2 * M)`: `x % M = x - M`. -/
theorem mod_eq_sub_of_le_of_lt {M x : ℕ} (hle : M ≤ x) (hlt : x < 2 * M) :
    x % M = x - M := by
  rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]

/-- `2 ^ m = -1` in `ZMod (2 ^ m + 1)`. -/
theorem two_pow_eq_neg_one_zmod (m : ℕ) :
    ((2 : ZMod (2 ^ m + 1)) ^ m) = -1 :=
  eq_neg_of_add_eq_zero_left
    (by simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      ZMod.natCast_self (2 ^ m + 1))

/-- `2 ^ (2 * m) = 1` in `ZMod (2 ^ m + 1)`. -/
theorem two_pow_two_mul_eq_one_zmod (m : ℕ) :
    ((2 : ZMod (2 ^ m + 1)) ^ (2 * m)) = 1 := by
  rw [mul_comm, pow_mul, two_pow_eq_neg_one_zmod, neg_one_sq]

/-- Exponents of `2` in `ZMod (2 ^ m + 1)` reduce modulo `2 * m`. -/
theorem two_pow_mod_two_mul_zmod (m t : ℕ) :
    (2 : ZMod (2 ^ m + 1)) ^ t = (2 : ZMod (2 ^ m + 1)) ^ (t % (2 * m)) := by
  conv_lhs => rw [← Nat.mod_add_div t (2 * m)]
  rw [pow_add, pow_mul, two_pow_two_mul_eq_one_zmod, one_pow, mul_one]

/-- No `m`-bit encoding can injectively represent `ZMod (2 ^ m + 1)` (`2 ^ m < 2 ^ m + 1`). -/
theorem not_injective_mBitFermat (m : ℕ) (enc : ZMod (2 ^ m + 1) → BitString m) :
    ¬ Function.Injective enc := fun hinj => by
  simpa [ZMod.card, BitString.card] using Fintype.card_le_of_injective enc hinj

/-- Unsigned integer value of an `(m + 1)`-bit wire vector reduced modulo `2 ^ m + 1`. -/
@[expose] def fermatWordMod (m : ℕ) (u : BitString (m + 1)) : ZMod (2 ^ m + 1) :=
  ((BitString.equivFin (m + 1) u).val : ZMod (2 ^ m + 1))

/-- Canonical `(m + 1)`-bit representative in `[0, 2 ^ m]` of a residue in `ZMod (2 ^ m + 1)`. -/
@[expose] def canonicalFermatBits (m : ℕ) (z : ZMod (2 ^ m + 1)) : BitString (m + 1) :=
  fun i => z.val.testBit i.val

/-- Canonical `(m + 1)`-bit `BitVec` representative of a residue in `ZMod (2 ^ m + 1)`. -/
@[expose] def canonicalFermatWord (m : ℕ) (z : ZMod (2 ^ m + 1)) : BitVec (m + 1) :=
  BitVec.ofNat (m + 1) z.val

/-- Canonical `(m + 1)`-bit addition on `[0, 2 ^ m]` modulo `2 ^ m + 1`. -/
@[expose] def fermatAddBits (m : ℕ) (uv : BitString ((m + 1) + (m + 1))) : BitString (m + 1) :=
  let u := (BitString.equivFin (m + 1) (BitString.fstBits uv)).val
  let v := (BitString.equivFin (m + 1) (BitString.sndBits uv)).val
  canonicalFermatBits m (((u + v) % (2 ^ m + 1) : ℕ) : ZMod (2 ^ m + 1))

/-- Canonical `(m + 1)`-bit subtraction on `[0, 2 ^ m]` modulo `2 ^ m + 1`. -/
@[expose] def fermatSubBits (m : ℕ) (uv : BitString ((m + 1) + (m + 1))) : BitString (m + 1) :=
  let u := (BitString.equivFin (m + 1) (BitString.fstBits uv)).val
  let v := (BitString.equivFin (m + 1) (BitString.sndBits uv)).val
  canonicalFermatBits m ((u : ZMod (2 ^ m + 1)) - (v : ZMod (2 ^ m + 1)))

/-- Canonical `(m + 1)`-bit power-of-2 twiddle scaling `(u * 2 ^ s) mod (2 ^ m + 1)`. -/
@[expose] def fermatMulPow2Bits (m s : ℕ) (u : BitString (m + 1)) : BitString (m + 1) :=
  let uVal := (BitString.equivFin (m + 1) u).val
  canonicalFermatBits m ((uVal : ZMod (2 ^ m + 1)) * (2 : ZMod (2 ^ m + 1)) ^ s)

/-- The canonical `(m + 1)`-bit word has unsigned value `z.val ≤ 2 ^ m`. -/
theorem toNat_canonicalFermatWord (m : ℕ) (z : ZMod (2 ^ m + 1)) :
    (canonicalFermatWord m z).toNat = z.val := by
  simpa only [canonicalFermatWord, BitVec.toNat_ofNat] using
    Nat.mod_eq_of_lt (lt_of_lt_of_le z.val_lt (two_pow_add_one_le_two_pow_succ m))

/-- Bit `i` of `canonicalFermatWord m z` agrees with `canonicalFermatBits m z i`. -/
theorem getLsbD_canonicalFermatWord (m : ℕ) (z : ZMod (2 ^ m + 1)) (i : Fin (m + 1)) :
    (canonicalFermatWord m z).getLsbD i.val = canonicalFermatBits m z i := by
  simp only [canonicalFermatWord, canonicalFermatBits, BitVec.getLsbD_ofNat, i.isLt,
    decide_true, Bool.true_and]

/-- `fermatWordMod m` is a left inverse to `canonicalFermatBits m`, witnessing injectivity of
`(m + 1)`-bit Fermat encodings. -/
theorem fermatWordMod_canonicalFermatBits (m : ℕ) (z : ZMod (2 ^ m + 1)) :
    fermatWordMod m (canonicalFermatBits m z) = z := by
  rw [fermatWordMod,
    show canonicalFermatBits m z = fun i => (canonicalFermatWord m z).getLsbD i.val from
      funext fun i => (getLsbD_canonicalFermatWord m z i).symm,
    ← BitString.toNat_equivBitVec_eq_equivFin, BitString.equivBitVec_getLsbD,
    toNat_canonicalFermatWord, ZMod.natCast_zmod_val]

/-- Every `u : BitString (m + 1)` whose unsigned value is at most `2 ^ m` is already
`canonicalFermatWord m (fermatWordMod m u)`. -/
theorem canonicalFermatWord_fermatWordMod {m : ℕ} {u : BitString (m + 1)}
    (hu : (BitString.equivFin (m + 1) u).val ≤ 2 ^ m) :
    canonicalFermatWord m (fermatWordMod m u) = BitString.equivBitVec u :=
  BitVec.eq_of_toNat_eq (by
    rw [toNat_canonicalFermatWord, BitString.toNat_equivBitVec_eq_equivFin, fermatWordMod,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)])

/-- Any `(m + 1)`-bit word with unsigned value `≤ 2 ^ m` is its own canonical Fermat word. -/
theorem canonicalFermatWord_natCast_of_le {m : ℕ} {q : BitVec (m + 1)} (hle : q.toNat ≤ 2 ^ m) :
    canonicalFermatWord m (q.toNat : ZMod (2 ^ m + 1)) = q :=
  BitVec.eq_of_toNat_eq (by
    rw [toNat_canonicalFermatWord, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle)])

/-- Zero-extending a word with `w.toNat < 2 ^ m` gives `canonicalFermatWord m (w.toNat)`. -/
theorem canonicalFermatWord_of_lt {k m : ℕ} (w : BitVec k) (hlt : w.toNat < 2 ^ m) :
    canonicalFermatWord m (w.toNat : ZMod (2 ^ m + 1)) = w.setWidth (m + 1) := by
  have := two_pow_add_one_le_two_pow_succ m
  exact BitVec.eq_of_toNat_eq (by
    rw [toNat_canonicalFermatWord, BitVec.toNat_setWidth, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ m + 1),
      Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ (m + 1))])

/-! ### 2. Core `B₂` word-synthesis primitives -/

section WordPrimitives

variable {n w : ℕ} {s : Set (BooleanFunction n)}

/-- Adjoining both Boolean constants `false` and `true` to `inputs n` costs `2` `B₂` gates. -/
theorem synthesis_b2_with_consts {T : Set (BooleanFunction n)} {g : ℕ}
    (hbody : ∀ {s₀ : Set (BooleanFunction n)},
      inputs n ⊆ s₀ → (fun _ => false) ∈ s₀ → (fun _ => true) ∈ s₀ →
      Synthesis B2Interp s₀ T g) :
    Synthesis B2Interp (inputs n) T (2 + g) :=
  ((Synthesis.full_const false).union (Synthesis.full_const true)).trans
    (hbody Set.subset_union_left (by simp) (by simp))

/-- Wires of an input word `BitString.equivBitVec` are available whenever `inputs w ⊆ s`. -/
theorem wordWires_equivBitVec_subset {s : Set (BooleanFunction w)} (hin : inputs w ⊆ s) :
    wordWires (fun u : BitString w => BitString.equivBitVec u) ⊆ s :=
  fun _ ⟨i, hi⟩ => hi ▸ hin ⟨i, funext fun _ => (BitString.getLsbD_equivBitVec _ _).symm⟩

/-- Wires of the first half `BitString.fstBits` are available whenever `inputs (w + w) ⊆ s`. -/
theorem wordWires_fstBits_subset (w : ℕ) {s : Set (BooleanFunction (w + w))}
    (hin : inputs (w + w) ⊆ s) :
    wordWires (fun uv : BitString (w + w) => BitString.equivBitVec (BitString.fstBits uv)) ⊆ s :=
  fun _ ⟨i, hi⟩ => hi ▸ hin ⟨Fin.castAdd w i, funext fun _ => by simp⟩

/-- Wires of the second half `BitString.sndBits` are available whenever `inputs (w + w) ⊆ s`. -/
theorem wordWires_sndBits_subset (w : ℕ) {s : Set (BooleanFunction (w + w))}
    (hin : inputs (w + w) ⊆ s) :
    wordWires (fun uv : BitString (w + w) => BitString.equivBitVec (BitString.sndBits uv)) ⊆ s :=
  fun _ ⟨i, hi⟩ => hi ▸ hin ⟨Fin.natAdd w i, funext fun _ => by simp⟩

/-- Constant word wires are already available whenever `false` and `true` are in `s`. -/
theorem wordWires_const_subset (v : BitVec w)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    wordWires (fun _ : BitString n => v) ⊆ s :=
  fun _ ⟨i, hi⟩ => hi ▸ by cases h : v.getLsbD i.val <;> simpa only [h]

/-- `B2Interp` simulates the De Morgan basis `Boolean.interpretation` with `1` gate per gate. -/
private theorem b2_simulates_deMorgan :
    B2Interp.SimulatesWithCost Boolean.interpretation (fun _ => 1) :=
  fullInterpretation_simulatesWithCost _ fun op => by cases op <;> simp

/-- Any `B₂` circuit computing `f` can be plugged into a `Synthesis` context whose wires supply
its inputs, paying `c.size` gates. -/
private theorem synthesis_of_b2_circuit {m r : ℕ}
    {c : Circuit (fullSignature 2 Bool) m r} {f : BitString m → BitString r}
    (hc : c.Computes B2Interp f) {args : Fin m → BooleanFunction n} (hargs : ∀ i, args i ∈ s) :
    Synthesis B2Interp s (Set.range fun j : Fin r => fun x => f (fun i => args i x) j) c.size := by
  intro g₁ p₁ hp₁
  choose feed hfeed using fun i => mem_available.mp (hp₁ (hargs i))
  refine ⟨g₁ + c.size, p₁.append feed c.program, le_rfl, fun h hh => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := mem_available.mp hh
    exact mem_available.mpr ⟨w.castAdd c.size, fun x =>
      (Program.trace_append_castAdd p₁ feed B2Interp x _ w).trans (hw x)⟩
  · rintro _ ⟨j, rfl⟩
    refine mem_available.mpr ⟨Program.appendedWire feed (c.outputs j), fun x => ?_⟩
    rw [Program.trace_append_appendedWire, show (fun i => p₁.trace B2Interp x (feed i)) =
      fun i => args i x from funext fun i => hfeed i x]
    exact congrFun (hc _) j

/-- Reusing `Karatsuba.complexity_mulBits_le` inside `B₂` via 1-for-1 De Morgan simulation:
multiplying two available `w`-bit words into `2w` bits costs at most `Karatsuba.gates w + 1`
`B₂` gates. -/
theorem synthesis_b2_word_mul_karatsuba
    (a b : BitString n → BitVec w) (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis B2Interp s
      (wordWires fun x => (a x).setWidth (w + w) * (b x).setWidth (w + w))
      (Karatsuba.gates w + 1) := by
  obtain ⟨cDM, hcDM, hszDM⟩ := complexity_le_iff.mp (complexity_mulBits_le w)
  obtain ⟨cB2, hcB2, hszB2⟩ := cDM.exists_simulation_le b2_simulates_deMorgan
  let args : Fin (w + w) → BooleanFunction n :=
    Fin.append (fun i x => (a x).getLsbD i.val) (fun i x => (b x).getLsbD i.val)
  have hargs : ∀ i, args i ∈ s :=
    Fin.addCases (fun i => by simpa only [args, Fin.append_left] using ha ⟨i, rfl⟩)
      (fun i => by simpa only [args, Fin.append_right] using hb ⟨i, rfl⟩)
  refine (synthesis_of_b2_circuit (fun x => (congrFun hcB2 x).trans (hcDM x)) hargs).mono
    Set.Subset.rfl (fun _ ⟨j, hj⟩ => hj ▸ ⟨j, funext fun x => ?_⟩) (by omega)
  have hpow : 2 ^ w ≤ 2 ^ (w + w) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : ((a x).setWidth (w + w) * (b x).setWidth (w + w)).toNat =
      (a x).toNat * (b x).toNat := by
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (a x).isLt hpow),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (b x).isLt hpow),
      Nat.mod_eq_of_lt (mul_lt_two_pow_add (a x).isLt (b x).isLt)]
  simp only [mulBits,
    show BitString.fstBits (fun i => args i x) = fun i => (a x).getLsbD i.val from
      funext fun i => by simp only [BitString.fstBits_apply, args, Fin.append_left],
    show BitString.sndBits (fun i => args i x) = fun i => (b x).getLsbD i.val from
      funext fun i => by simp only [BitString.sndBits_apply, args, Fin.append_right],
    ← BitString.toNat_equivBitVec_eq_equivFin, BitString.equivBitVec_getLsbD, ← hmul,
    BitVec.testBit_toNat]

/-- Bitwise complement of an available `w`-bit word uses `w` `B₂` gates. -/
private theorem synthesis_b2_word_not (a : BitString n → BitVec w) (ha : wordWires a ⊆ s) :
    Synthesis B2Interp s (wordWires fun x => ~~~a x) w :=
  (Synthesis.family (I := B2Interp) (fun i : Fin w => fun x => !(a x).getLsbD i.val) (fun _ => 1)
    fun i => full_bin_mem (ha ⟨i, rfl⟩) (ha ⟨i, rfl⟩) (fun u _ => !u)).mono Set.Subset.rfl
    (fun _ ⟨i, hi⟩ => hi ▸ ⟨i, funext fun _ => by simp [i.isLt]⟩) (by simp)

/-- Masking an available `w`-bit word by a flag bit uses `w` `B₂` gates. -/
theorem synthesis_b2_word_mask (flag : BooleanFunction n) (negateFlag : Bool)
    (a : BitString n → BitVec w) (hf : flag ∈ s) (ha : wordWires a ⊆ s) :
    Synthesis B2Interp s
      (wordWires fun x => if (if negateFlag then !flag x else flag x) then a x else 0) w := by
  let op : Bool → Bool → Bool := fun fl bit => (if negateFlag then !fl else fl) && bit
  exact (Synthesis.family (I := B2Interp)
    (fun i : Fin w => fun x => op (flag x) ((a x).getLsbD i.val)) (fun _ => 1)
    fun i => full_bin_mem hf (ha ⟨i, rfl⟩) op).mono Set.Subset.rfl
    (fun _ ⟨i, hi⟩ => hi ▸ ⟨i, funext fun x => by
      dsimp only [op]
      cases negateFlag <;> cases flag x <;> simp⟩) (by simp)

/-- Multiplexing two available `w`-bit words by an available flag uses `3 * w` `B₂` gates. -/
theorem synthesis_b2_word_mux (flag : BooleanFunction n) (a b : BitString n → BitVec w)
    (hf : flag ∈ s) (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis B2Interp s (wordWires fun x => if flag x then a x else b x) (3 * w) :=
  (Synthesis.family (I := B2Interp)
    (fun i : Fin w => fun x => if flag x then (a x).getLsbD i.val else (b x).getLsbD i.val)
    (fun _ => 3) fun i => synthesis_mux hf (hb ⟨i, rfl⟩) (ha ⟨i, rfl⟩)).mono Set.Subset.rfl
    (fun _ ⟨i, hi⟩ => hi ▸ ⟨i, funext fun x => by
      dsimp only
      cases flag x <;> rfl⟩) (by simp [Nat.mul_comm])

/-- Prefix ripple-carry adder in `B₂`: computes the low `k` sum bits and carry bit `k` in `5 * k`
`B₂` gates. -/
private theorem synthesis_b2_word_addCarry_prefix (a b : BitString n → BitVec w) (c : Bool) :
    ∀ (k : ℕ), k ≤ w → ∀ {s : Set (BooleanFunction n)},
      wordWires a ⊆ s → wordWires b ⊆ s → (fun _ => c) ∈ s →
      Synthesis B2Interp s
        ((Set.range fun i : Fin k =>
            fun x => (a x + b x + BitVec.setWidth w (BitVec.ofBool c)).getLsbD i.val) ∪
          {fun x => BitVec.carry k (a x) (b x) c})
        (5 * k)
  | 0, _, _, _, _, hc => Synthesis.of_subset fun
      | _, Or.inl ⟨i, _⟩ => i.elim0
      | _, Or.inr rfl => by simpa only [BitVec.carry_zero] using hc
  | k + 1, hk, s, ha, hb, hc => by
    refine ((synthesis_b2_word_addCarry_prefix a b c k (by omega) ha hb hc).comp
      (synthesis_fullAdder (a := fun x => (a x).getLsbD k) (b := fun x => (b x).getLsbD k)
        (c := fun x => BitVec.carry k (a x) (b x) c)
        (Set.mem_union_left _ (ha ⟨⟨k, by omega⟩, rfl⟩))
        (Set.mem_union_left _ (hb ⟨⟨k, by omega⟩, rfl⟩))
        (Set.mem_union_right _ (Set.mem_union_right _ rfl)))).mono Set.Subset.rfl ?_ (by omega)
    rintro _ (⟨i, rfl⟩ | rfl)
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hi | hik
      · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨⟨i.val, hi⟩, rfl⟩)
      · refine Set.mem_union_right _ (Set.mem_union_left _ (funext fun x => ?_))
        simp [hik, BitVec.getLsbD_add_add_bool (by omega : k < w), faSum]
    · refine Set.mem_union_right _ (Set.mem_union_right _ (funext fun x => ?_))
      rw [BitVec.carry_succ, faCarry]
      cases (a x).getLsbD k <;> cases (b x).getLsbD k <;> cases BitVec.carry k (a x) (b x) c <;>
        decide

/-- Full `w`-bit ripple-carry addition with initial carry `c` and carry-out bit in `5 * w`
`B₂` gates. -/
private theorem synthesis_b2_word_addCarry (a b : BitString n → BitVec w) (c : Bool)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hc : (fun _ => c) ∈ s) :
    Synthesis B2Interp s
      (wordWires (fun x => a x + b x + BitVec.setWidth w (BitVec.ofBool c)) ∪
        {fun x => BitVec.carry w (a x) (b x) c})
      (5 * w) :=
  synthesis_b2_word_addCarry_prefix a b c w le_rfl ha hb hc

/-- `a + b` modulo `2 ^ w` in `5 * w` `B₂` gates. -/
theorem synthesis_b2_word_add (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hF : (fun _ => false) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => a x + b x) (5 * w) :=
  (synthesis_b2_word_addCarry a b false ha hb hF).mono Set.Subset.rfl
    (fun _ ⟨i, hi⟩ => hi ▸ Set.mem_union_left _ ⟨i, funext fun _ => by simp [BitVec.ofBool]⟩) le_rfl

/-- Full `w`-bit ripple-carry addition without overflow: computes
`a.setWidth (w + 1) + b.setWidth (w + 1)` in `5 * w` `B₂` gates. -/
theorem synthesis_b2_word_add_ext (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hF : (fun _ => false) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => (a x).setWidth (w + 1) + (b x).setWidth (w + 1))
      (5 * w) := by
  have hcarry (u v : BitVec w) (t : ℕ) (ht : t ≤ w) :
    BitVec.carry t (u.setWidth (w + 1)) (v.setWidth (w + 1)) false = BitVec.carry t u v false := by
    simp only [BitVec.carry, BitVec.toNat_setWidth,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : t ≤ w + 1))]
  refine (synthesis_b2_word_addCarry a b false ha hb hF).mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hi | hiw
  · exact Set.mem_union_left _ ⟨⟨i.val, hi⟩, funext fun x => by
      dsimp only
      rw [show BitVec.setWidth w (BitVec.ofBool false) = 0#w by simp [BitVec.ofBool],
        BitVec.add_zero, BitVec.getLsbD_add hi, BitVec.getLsbD_add (by omega : i.val < w + 1),
        hcarry (a x) (b x) i.val hi.le]
      simp [show i.val < w + 1 by omega]⟩
  · exact Set.mem_union_right _ (funext fun x => by
      dsimp only
      rw [hiw, BitVec.getLsbD_add (by omega : w < w + 1), hcarry (a x) (b x) w le_rfl]
      simp)

private theorem synthesis_b2_word_sub_of_not (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hnb : wordWires (fun x => ~~~b x) ⊆ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires (fun x => a x - b x) ∪ {fun x => (a x).ult (b x)}) (5 * w + 1) := by
  refine ((synthesis_b2_word_addCarry a (fun x => ~~~b x) true ha hnb hT).comp
    (full_bin_mem (f := fun x => BitVec.carry w (a x) (~~~b x) true)
      (g := fun x => BitVec.carry w (a x) (~~~b x) true)
      (Set.mem_union_right _ (Set.mem_union_right _ rfl))
      (Set.mem_union_right _ (Set.mem_union_right _ rfl)) (fun u _ => !u))).mono
    Set.Subset.rfl ?_ (by omega)
  rintro _ (⟨i, rfl⟩ | rfl)
  · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨i, funext fun x =>
      (congrArg (BitVec.getLsbD · i.val) (by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
        exact congrArg _ (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth])))).symm⟩)
  · exact Set.mem_union_right _ (funext fun x => BitVec.ult_eq_not_carry (x := a x) (y := b x))

/-- Subtraction `a - b` modulo `2 ^ w` in `6 * w` `B₂` gates. -/
theorem synthesis_b2_word_sub (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => a x - b x) (6 * w) :=
  ((synthesis_b2_word_not b hb).trans (synthesis_b2_word_addCarry a (fun x => ~~~b x) true
    (ha.trans Set.subset_union_left) Set.subset_union_right (Set.mem_union_left _ hT))).mono
    Set.Subset.rfl (fun _ ⟨i, hi⟩ => hi ▸ Set.mem_union_left _ ⟨i, funext fun x =>
      (congrArg (BitVec.getLsbD · i.val) (by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
        exact congrArg _ (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth])))).symm⟩)
    (by omega)

/-- Subtraction `a - b` together with unsigned comparison `a.ult b` in `6 * w + 1` `B₂` gates. -/
theorem synthesis_b2_word_sub_ult (a b : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires (fun x => a x - b x) ∪ {fun x => (a x).ult (b x)})
      (6 * w + 1) :=
  ((synthesis_b2_word_not b hb).trans (synthesis_b2_word_sub_of_not a b
    (ha.trans Set.subset_union_left) Set.subset_union_right (Set.mem_union_left _ hT))).mono
    Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Subtraction by a compile-time constant `v` together with `a.ult v` in `5 * w + 1` `B₂` gates
(since `~~~v` is a constant). -/
theorem synthesis_b2_word_sub_const_ult (a : BitString n → BitVec w) (v : BitVec w)
    (ha : wordWires a ⊆ s) (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires (fun x => a x - v) ∪ {fun x => (a x).ult v})
      (5 * w + 1) :=
  synthesis_b2_word_sub_of_not a (fun _ => v) ha (wordWires_const_subset (~~~v) hF hT) hT

/-- `w`-bit equality-to-zero test `decide (a x = 0)` in `w` `B₂` gates via `synthesis_cmpEq`. -/
theorem synthesis_b2_word_isZero (a : BitString n → BitVec w)
    (ha : wordWires a ⊆ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s {fun x => decide (a x = 0)} w := by
  suffices h : ∀ k ≤ w, Synthesis B2Interp s
      {fun x => decide (∀ i : Fin k, (a x).getLsbD i.val = false)} k from
    (h w le_rfl).mono Set.Subset.rfl (Set.singleton_subset_iff.mpr (funext fun x =>
      decide_eq_decide.mpr ⟨fun hx i => by simp [hx],
        fun hx => BitVec.eq_of_getLsbD_eq fun i hi => by simpa using hx ⟨i, hi⟩⟩)) le_rfl
  intro k hk
  induction k with
  | zero => exact (Synthesis.of_mem hT).mono Set.Subset.rfl (by simp) le_rfl
  | succ k ih =>
    exact ((ih (by omega)).comp (full_bin_mem (Set.mem_union_right _ rfl)
      (Set.mem_union_left _ (ha ⟨⟨k, by omega⟩, rfl⟩)) (fun u v => u && !v))).mono Set.Subset.rfl
      (Set.singleton_subset_iff.mpr (Set.mem_union_right _ (funext fun x => by
        simp [Fin.forall_fin_succ', Bool.and_comm]))) (by omega)

end WordPrimitives

end Cslib.Circuits.Boolean.FermatNegacyclicB2
