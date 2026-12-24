/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagCache
import CslibFrontier.Computability.Circuit.Encoding.EntryLookup

/-!
# Gate and output lookup in balanced circuit codes

Prefix counts give the dimensions of each half of a nonempty interval. A query follows the
half that contains the requested entry. At each join the lookup shifts the right child's
wires and substitutes both children's outputs into the combining operator. The descriptions
can be arbitrary raw codes. No well-formedness assumptions on gate arguments are needed.

## Main results

* `dagBalOut_eq` and `dagBalGate_eq` identify the lookups with indexing the balanced code.
* `two_mul_le_two_pow_dagBalFuel` supplies enough recursion fuel for both lookups.
-/

public section

namespace Cslib.Circuits.Boolean

open Circuit

/-- `compCodeWire` with the earlier code's `s` gates and `m` outputs, its outputs read by `out`. -/
@[expose] def dagCompWire (n s m : ℕ) (out : ℕ → Option ℕ) (w : ℕ) : ℕ :=
  if w < m then (out w).getD 0 else n + s + (w - m)

/-- Output lookup in `appendCode n L R`, from lookups in `L` (with `sL` gates and `oL` outputs)
and `R`. -/
@[expose] def dagAppendOut (n sL oL : ℕ) (outL outR : ℕ → Option ℕ) : ℕ → Option ℕ :=
  fun w => if w < oL then outL w else (outR (w - oL)).map (shiftCodeWire n sL)

/-- Gate lookup in `appendCode n L R`, from lookups in `L` (with `sL` gates) and `R`. -/
@[expose] def dagAppendGate (n sL : ℕ) (gateL gateR : ℕ → Option (Op × List ℕ)) :
    ℕ → Option (Op × List ℕ) :=
  fun g => if g < sL then gateL g
    else (gateR (g - sL)).map (Prod.map _root_.id (List.map (shiftCodeWire n sL)))

/-- Gate lookup in `compCode n d c`, from lookups in `c` (with `sc` gates) and `d`, and the wire
renaming `compCodeWire n c`. -/
@[expose] def dagCompGate (sc : ℕ) (gateC gateD : ℕ → Option (Op × List ℕ)) (wire : ℕ → ℕ) :
    ℕ → Option (Op × List ℕ) :=
  fun g => if g < sc then gateC g else (gateD (g - sc)).map (Prod.map _root_.id (List.map wire))

private theorem dagCompWire_of {n s m : ℕ} {out : ℕ → Option ℕ} (c : List (Op × List ℕ) × List ℕ)
    (hs : s = c.1.length) (hm : m = c.2.length) (hout : ∀ w, out w = c.2[w]?) :
    dagCompWire n s m out = compCodeWire n c := by
  funext w
  subst hs hm
  rw [compCodeWire_eq_of_lookup n c out fun w _ => hout w]
  rfl

private theorem dagAppendOut_of {n sL oL : ℕ} {outL outR : ℕ → Option ℕ}
    (L R : List (Op × List ℕ) × List ℕ) (hs : sL = L.1.length) (ho : oL = L.2.length)
    (hL : ∀ w, outL w = L.2[w]?) (hR : ∀ w, outR w = R.2[w]?) (o : ℕ) :
    dagAppendOut n sL oL outL outR o = (appendCode n L R).2[o]? := by
  subst hs ho
  rw [getElem?_appendCode_snd]
  simp only [dagAppendOut, hL, hR]

private theorem dagAppendGate_of {n sL : ℕ} {gateL gateR : ℕ → Option (Op × List ℕ)}
    (L R : List (Op × List ℕ) × List ℕ) (hs : sL = L.1.length)
    (hL : ∀ g, gateL g = L.1[g]?) (hR : ∀ g, gateR g = R.1[g]?) (g : ℕ) :
    dagAppendGate n sL gateL gateR g = (appendCode n L R).1[g]? := by
  subst hs
  rw [getElem?_appendCode_fst]
  simp only [dagAppendGate, hL, hR]

private theorem dagCompGate_of {n sc : ℕ} {gateC gateD : ℕ → Option (Op × List ℕ)} {wire : ℕ → ℕ}
    (d c : List (Op × List ℕ) × List ℕ) (hs : sc = c.1.length)
    (hC : ∀ g, gateC g = c.1[g]?) (hD : ∀ g, gateD g = d.1[g]?) (hw : wire = compCodeWire n c)
    (g : ℕ) : dagCompGate sc gateC gateD wire g = (compCode n d c).1[g]? := by
  subst hs hw
  rw [getElem?_compCode_fst]
  simp only [dagCompGate, hC, hD]

/-- A sum over a range splits at any point into a prefix and an interval. -/
private theorem dag_sum_range_add (f : ℕ → ℕ) (lo len : ℕ) :
    ((List.range (lo + len)).map f).sum =
      ((List.range lo).map f).sum + ((List.range' lo len).map f).sum := by
  rw [List.range_add, List.map_append, List.sum_append, List.range'_eq_map_range, List.map_map]

section Intervals

/-- The balanced code of members `lo, …, lo + len - 1`. -/
@[expose] def dagBalancedRange (n : ℕ) (op unit : List (Op × List ℕ) × List ℕ)
    (B : ℕ → List (Op × List ℕ) × List ℕ) (lo len : ℕ) : List (Op × List ℕ) × List ℕ :=
  balancedCode n op unit ((List.range' lo len).map B)

variable (n : ℕ) (op unit : List (Op × List ℕ) × List ℕ) (B : ℕ → List (Op × List ℕ) × List ℕ)

/-- A one-member interval has the member's code. -/
theorem dagBalancedRange_one (lo : ℕ) : dagBalancedRange n op unit B lo 1 = B lo := by
  simp [dagBalancedRange, balancedCode_eq_balancedFold]

/-- An interval of length at least two combines its halves by `op`. -/
theorem dagBalancedRange_split {lo len : ℕ} (h : 2 ≤ len) :
    dagBalancedRange n op unit B lo len = compCode n op (appendCode n
      (dagBalancedRange n op unit B lo (len / 2))
      (dagBalancedRange n op unit B (lo + len / 2) (len - len / 2))) := by
  rw [dagBalancedRange, balancedCode_eq_balancedFold,
    List.balancedFold_of_two_le (by simpa using h)]
  simp only [List.length_map, List.length_range', ← List.map_take, ← List.map_drop,
    List.take_range'_of_length_ge (show len / 2 ≤ len by omega), List.drop_range', Nat.mul_one,
    dagBalancedRange, balancedCode_eq_balancedFold]

/-- The gate count of a nonempty interval. -/
private theorem length_dagBalancedRange {lo len : ℕ} (h : 0 < len) :
    (dagBalancedRange n op unit B lo len).1.length =
      ((List.range' lo len).map fun t => (B t).1.length).sum + (len - 1) * op.1.length := by
  rw [dagBalancedRange, length_balancedCode _ _ _ (by simp; omega)]
  simp [Function.comp_def]

/-- The output count of an interval of length at least two is `op`'s. -/
private theorem length_dagBalancedRange_outputs {lo len : ℕ} (h : 2 ≤ len) :
    (dagBalancedRange n op unit B lo len).2.length = op.2.length := by
  rw [dagBalancedRange, length_balancedCode_outputs _ _ _ (by simpa using h)]

end Intervals

section Balanced

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F]

/-- The fuel of the interval descents of a balanced node with `k` members: halving `[0, k)`
reaches single members within `⌊log₂ k⌋ + 1` steps. -/
@[expose] def dagBalFuel (k : ℕ) : ℕ :=
  Nat.log 2 k + 2

theorem two_mul_le_two_pow_dagBalFuel (k : ℕ) : 2 * k ≤ 2 ^ dagBalFuel k := by
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  rw [dagBalFuel, pow_succ]
  omega

/-- Both halves of an interval of length `len ≥ 2` with `2 len ≤ 2 ^ (f + 1)` satisfy the
bound for fuel `f`. -/
theorem two_mul_halves_le_two_pow {fuel len : ℕ} (h₁ : 2 ≤ len) (h₂ : 2 * len ≤ 2 ^ (fuel + 1)) :
    2 * (len / 2) ≤ 2 ^ fuel ∧ 2 * (len - len / 2) ≤ 2 ^ fuel := by
  rw [pow_succ] at h₂
  cases fuel with
  | zero => simp at h₂; omega
  | succ f => rw [pow_succ] at h₂ ⊢; omega

/-- The gate count of the balanced code of members `[lo, lo + len)`, for `len ≥ 1`, where `op`
has `sop` gates. -/
@[expose] def dagBalSize (sop : ℕ) (fam : F) (lo len : ℕ) : ℕ :=
  memberSizeSum fam (lo + len) - memberSizeSum fam lo + (len - 1) * sop

/-- A one-member interval has the member's gate count. -/
theorem dagBalSize_one (sop : ℕ) (fam : F) (lo : ℕ) :
    dagBalSize sop fam lo 1 = (DagCodeFamily.member fam lo).1.length := by
  rw [dagBalSize, DagCodeFamilySums.memberSizeSum_eq, DagCodeFamilySums.memberSizeSum_eq,
    dagPrefix_succ, Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_mul, Nat.add_zero]

/-- The two halves of an interval of at least two members, and the operator that joins them, have
the gate count of the interval. -/
theorem dagBalSize_halves (sop : ℕ) (fam : F) (lo : ℕ) {len : ℕ} (hlen : 2 ≤ len) :
    dagBalSize sop fam lo (len / 2) + dagBalSize sop fam (lo + len / 2) (len - len / 2) + sop =
      dagBalSize sop fam lo len := by
  have left := dagPrefix_mono (q := (·.1.length)) (B := DagCodeFamily.member fam)
    (show lo ≤ lo + len / 2 by omega)
  have right := dagPrefix_mono (q := (·.1.length)) (B := DagCodeFamily.member fam)
    (show lo + len / 2 ≤ lo + len by omega)
  have ops : (len - 1) * sop = (len / 2 - 1) * sop + (len - len / 2 - 1) * sop + sop := by
    rw [← Nat.add_mul, ← Nat.succ_mul]
    congr 1
    omega
  simp only [dagBalSize, DagCodeFamilySums.memberSizeSum_eq,
    show lo + len / 2 + (len - len / 2) = lo + len by omega, ops]
  omega

/-- The output count of the balanced code of members `[lo, lo + len)`, for `len ≥ 1`, where `op`
has `oop` outputs. -/
@[expose] def dagBalOutputs (oop : ℕ) (fam : F) (lo len : ℕ) : ℕ :=
  if len = 1 then memberOutputSum fam (lo + 1) - memberOutputSum fam lo else oop

/-- Output `o` of the balanced code of members `[lo, lo + len)`, by halving the interval. The
outputs of `op` are read by `opOut`. -/
@[expose] def dagBalOut (n : ℕ) (fam : F) (sop oop : ℕ) (opOut : ℕ → Option ℕ) :
    ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | fuel + 1, lo, len, o =>
    if len ≤ 1 then (DagCodeFamily.member fam lo).2[o]?
    else (opOut o).map (dagCompWire n
      (dagBalSize sop fam lo (len / 2) + dagBalSize sop fam (lo + len / 2) (len - len / 2))
      (dagBalOutputs oop fam lo (len / 2) + dagBalOutputs oop fam (lo + len / 2) (len - len / 2))
      (dagAppendOut n (dagBalSize sop fam lo (len / 2)) (dagBalOutputs oop fam lo (len / 2))
        (dagBalOut n fam sop oop opOut fuel lo (len / 2))
        (dagBalOut n fam sop oop opOut fuel (lo + len / 2) (len - len / 2))))

/-- The wire renaming of `op`'s arguments in the balanced code of members `[lo, lo + len)`,
`len ≥ 2`: `compCodeWire` of the appended halves. -/
@[expose] def dagBalWire (n : ℕ) (fam : F) (sop oop : ℕ) (opOut : ℕ → Option ℕ) (fuel lo len : ℕ) :
    ℕ → ℕ :=
  dagCompWire n
    (dagBalSize sop fam lo (len / 2) + dagBalSize sop fam (lo + len / 2) (len - len / 2))
    (dagBalOutputs oop fam lo (len / 2) + dagBalOutputs oop fam (lo + len / 2) (len - len / 2))
    (dagAppendOut n (dagBalSize sop fam lo (len / 2)) (dagBalOutputs oop fam lo (len / 2))
      (dagBalOut n fam sop oop opOut fuel lo (len / 2))
      (dagBalOut n fam sop oop opOut fuel (lo + len / 2) (len - len / 2)))

private theorem dagBalOut_succ (n : ℕ) (fam : F) (sop oop : ℕ) (opOut : ℕ → Option ℕ)
    (fuel lo len o : ℕ) :
    dagBalOut n fam sop oop opOut (fuel + 1) lo len o =
      if len ≤ 1 then (DagCodeFamily.member fam lo).2[o]?
      else (opOut o).map (dagBalWire n fam sop oop opOut fuel lo len) :=
  rfl

/-- Gate `g` of the balanced code of members `[lo, lo + len)`, by halving the interval. The gates
and outputs of `op` are read by `opGate` and `opOut`. -/
@[expose] def dagBalGate (n : ℕ) (fam : F) (sop oop : ℕ) (opGate : ℕ → Option (Op × List ℕ))
    (opOut : ℕ → Option ℕ) : ℕ → ℕ → ℕ → ℕ → Option (Op × List ℕ)
  | 0, _, _, _ => none
  | fuel + 1, lo, len, g =>
    if len ≤ 1 then (DagCodeFamily.member fam lo).1[g]?
    else dagCompGate
      (dagBalSize sop fam lo (len / 2) + dagBalSize sop fam (lo + len / 2) (len - len / 2))
      (dagAppendGate n (dagBalSize sop fam lo (len / 2))
        (dagBalGate n fam sop oop opGate opOut fuel lo (len / 2))
        (dagBalGate n fam sop oop opGate opOut fuel (lo + len / 2) (len - len / 2)))
      opGate (dagBalWire n fam sop oop opOut fuel lo len) g

variable (n : ℕ) (fam : F) (opc unit : List (Op × List ℕ) × List ℕ)

/-- The interval gate count is that of the code. -/
theorem dagBalSize_eq {lo len : ℕ} (h : 0 < len) :
    dagBalSize opc.1.length fam lo len =
      (dagBalancedRange n opc unit (DagCodeFamily.member fam) lo len).1.length := by
  rw [dagBalSize, length_dagBalancedRange _ _ _ _ h, DagCodeFamilySums.memberSizeSum_eq,
    DagCodeFamilySums.memberSizeSum_eq, dagPrefix, dagPrefix, dag_sum_range_add,
    Nat.add_sub_cancel_left]

/-- The interval output count is that of the code. -/
theorem dagBalOutputs_eq {lo len : ℕ} (h : 0 < len) :
    dagBalOutputs opc.2.length fam lo len =
      (dagBalancedRange n opc unit (DagCodeFamily.member fam) lo len).2.length := by
  rw [dagBalOutputs]
  split_ifs with h1
  · subst h1
    rw [dagBalancedRange_one, DagCodeFamilySums.memberOutputSum_eq,
      DagCodeFamilySums.memberOutputSum_eq, dagPrefix_succ, Nat.add_sub_cancel_left]
  · rw [length_dagBalancedRange_outputs _ _ _ _ (by omega)]

variable {opOut : ℕ → Option ℕ} (hop : ∀ o, opOut o = opc.2[o]?)
include hop

/-- Interval output descent reads the interval's code. -/
theorem dagBalOut_eq : ∀ fuel lo len, 0 < len → 2 * len ≤ 2 ^ fuel → ∀ o,
    dagBalOut n fam opc.1.length opc.2.length opOut fuel lo len o =
      (dagBalancedRange n opc unit (DagCodeFamily.member fam) lo len).2[o]?
  | 0, _, _, h₁, h₂, _ => absurd h₂ (by rw [pow_zero]; omega)
  | fuel + 1, lo, len, h₁, h₂, o => by
    rw [dagBalOut_succ]
    split_ifs with h
    · obtain rfl : len = 1 := by omega
      rw [dagBalancedRange_one]
    · rw [dagBalancedRange_split _ _ _ _ (by omega), getElem?_compCode_snd, hop]
      congr 1
      exact dagCompWire_of _ (by simp only [length_appendCode, dagBalSize_eq n fam opc unit
          (show 0 < len / 2 by omega), dagBalSize_eq n fam opc unit (show 0 < len - len / 2 by
            omega)])
        (by simp only [length_appendCode_outputs, dagBalOutputs_eq n fam opc unit
          (show 0 < len / 2 by omega), dagBalOutputs_eq n fam opc unit (show 0 < len - len / 2 by
            omega)])
        (dagAppendOut_of _ _ (dagBalSize_eq n fam opc unit (by omega))
          (dagBalOutputs_eq n fam opc unit (by omega))
          (dagBalOut_eq fuel lo (len / 2) (by omega) (two_mul_halves_le_two_pow (by omega) h₂).1)
          (dagBalOut_eq fuel (lo + len / 2) (len - len / 2) (by omega)
            (two_mul_halves_le_two_pow (by omega) h₂).2))

/-- For an interval of length at least two, `dagBalWire` is the renaming of `op`'s arguments. -/
theorem dagBalWire_eq {fuel lo len : ℕ} (h₁ : 2 ≤ len) (h₂ : 2 * len ≤ 2 ^ (fuel + 1)) :
    dagBalWire n fam opc.1.length opc.2.length opOut fuel lo len = compCodeWire n (appendCode n
      (dagBalancedRange n opc unit (DagCodeFamily.member fam) lo (len / 2))
      (dagBalancedRange n opc unit (DagCodeFamily.member fam) (lo + len / 2) (len - len / 2))) :=
  dagCompWire_of _ (by simp only [length_appendCode, dagBalSize_eq n fam opc unit
      (show 0 < len / 2 by omega), dagBalSize_eq n fam opc unit (show 0 < len - len / 2 by
        omega)])
    (by simp only [length_appendCode_outputs, dagBalOutputs_eq n fam opc unit
      (show 0 < len / 2 by omega), dagBalOutputs_eq n fam opc unit (show 0 < len - len / 2 by
        omega)])
    (dagAppendOut_of _ _ (dagBalSize_eq n fam opc unit (by omega))
      (dagBalOutputs_eq n fam opc unit (by omega))
      (dagBalOut_eq n fam opc unit hop fuel lo (len / 2) (by omega)
        (two_mul_halves_le_two_pow h₁ h₂).1)
      (dagBalOut_eq n fam opc unit hop fuel (lo + len / 2) (len - len / 2) (by omega)
        (two_mul_halves_le_two_pow h₁ h₂).2))

omit hop in
/-- Interval gate descent reads the interval's code. -/
theorem dagBalGate_eq {opGate : ℕ → Option (Op × List ℕ)} (hgate : ∀ g, opGate g = opc.1[g]?)
    (hop : ∀ o, opOut o = opc.2[o]?) : ∀ fuel lo len, 0 < len → 2 * len ≤ 2 ^ fuel → ∀ g,
    dagBalGate n fam opc.1.length opc.2.length opGate opOut fuel lo len g =
      (dagBalancedRange n opc unit (DagCodeFamily.member fam) lo len).1[g]?
  | 0, _, _, h₁, h₂, _ => absurd h₂ (by rw [pow_zero]; omega)
  | fuel + 1, lo, len, h₁, h₂, g => by
    rw [dagBalGate]
    split_ifs with h
    · obtain rfl : len = 1 := by omega
      rw [dagBalancedRange_one]
    · rw [dagBalancedRange_split _ _ _ _ (by omega)]
      exact dagCompGate_of _ _ (by simp only [length_appendCode, dagBalSize_eq n fam opc unit
          (show 0 < len / 2 by omega), dagBalSize_eq n fam opc unit (show 0 < len - len / 2 by
            omega)])
        (dagAppendGate_of _ _ (dagBalSize_eq n fam opc unit (by omega))
          (dagBalGate_eq hgate hop fuel lo (len / 2) (by omega)
            (two_mul_halves_le_two_pow (by omega) h₂).1)
          (dagBalGate_eq hgate hop fuel (lo + len / 2) (len - len / 2) (by omega)
            (two_mul_halves_le_two_pow (by omega) h₂).2))
        hgate (dagBalWire_eq n fam opc unit hop (by omega) h₂) g

end Balanced

end Cslib.Circuits.Boolean
