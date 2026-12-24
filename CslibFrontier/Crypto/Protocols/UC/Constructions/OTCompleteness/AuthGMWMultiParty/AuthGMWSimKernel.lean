/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealStep

/-!
# Slot Decoders, Coin Space, and Single-Pivot Coupling Kernel for `authGMWProtocol`

Defines the exact slot and multiplication-session decoders inverting `mpGMWMultiSlot`,
`mpGMWPairSlot`, and `mpGMWMulId`, the finite coin space `Coins n κ c` for the four lazily sampled
coin families of the canonical honest pivot party `h₀ = (Finset.univ \ C).min'`, the non-recursive
real-state reconstruction `mkRealSnap` and coupling kernel `authGMWKernel`, the corrupt-only
multiplicative-error parity identity `corruptMulDelta_eq_parity`, opening-list separation lemmas,
and invariant-free reply/occupancy congruence lemmas for `mkRealSnap`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.decodeSyncKind`, `decodeMultiSlot`, `decodePairSlot`,
  `decodeMulId`, `mulIdOutSlot`: exact inverses of the `AuthGMWLayout` encoders.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.CoinKey`, `Coins`: finite lazy-coin index and table.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.liftMH`, `liftEdge`, `mkRealSnap`, `mkReal`,
  `authGMWKernel`: fixed-state reconstruction lifters, single-pivot real-state reconstruction, and
  uniform-coin coupling kernel.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.decodeMultiSlot_encode`, `decodePairSlot_encode`,
  `decodeMulId_encode`, `isPad1MulId_eq_true_iff`: decoder round-trip laws.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.corruptMulDelta_eq_parity`: identifies `corruptMulDelta`
  with the global multiplicative error `⊕_i z_i ^^ (⊕_i x_i && ⊕_i y_i)`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.mkRealSnap_init`: initial-state reconstruction.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

open Cslib.Probability

/-! ### Pivot, edge, and `Fin 2` role helpers -/

/-- Canonical smallest honest party when `Finset.univ \ C` is nonempty. -/
@[expose] def pivot {n : ℕ} (C : Finset (Fin n)) (hH : (Finset.univ \ C).Nonempty) : Fin n :=
  (Finset.univ \ C).min' hH

/-- The canonical pivot is honest. -/
theorem pivot_notMem {n : ℕ} {C : Finset (Fin n)} (hH : (Finset.univ \ C).Nonempty) :
    pivot C hH ∉ C :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).2

/-- The canonical pivot is strictly smaller than every other honest party. -/
private theorem pivot_lt {n : ℕ} {C : Finset (Fin n)} (hH : (Finset.univ \ C).Nonempty)
    {h : Fin n} (hh : h ∉ C) (hne : h ≠ pivot C hH) : pivot C hH < h :=
  lt_of_le_of_ne (Finset.min'_le _ h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hh⟩)) hne.symm

/-- `pivot? C` returns `some (pivot C hH)` when `Finset.univ \ C` is nonempty. -/
theorem pivot?_eq_some {n : ℕ} {C : Finset (Fin n)} (hH : (Finset.univ \ C).Nonempty) :
    pivot? C = some (pivot C hH) := by
  simp only [pivot?, dite_eq_left hH, pivot]

/-- `isPivot C i` holds iff `i = pivot C hH`. -/
theorem isPivot_eq_true_iff {n : ℕ} {C : Finset (Fin n)} (hH : (Finset.univ \ C).Nonempty)
    (i : Fin n) : isPivot C i = true ↔ i = pivot C hH := by
  simp [isPivot, pivot?_eq_some hH, eq_comm]

/-- `isPivot` is `true` on the pivot. -/
theorem isPivot_pivot {n : ℕ} {C : Finset (Fin n)} (hH : (Finset.univ \ C).Nonempty) :
    isPivot C (pivot C hH) = true :=
  (isPivot_eq_true_iff hH _).mpr rfl

/-- `isPivot` is `false` on every non-pivot party. -/
theorem isPivot_of_ne {n : ℕ} {C : Finset (Fin n)} (hH : (Finset.univ \ C).Nonempty)
    {i : Fin n} (hne : i ≠ pivot C hH) : isPivot C i = false :=
  Bool.eq_false_iff.mpr fun h => hne ((isPivot_eq_true_iff hH i).mp h)

/-- Role `0` of edge `e` is `pair0 e`. -/
@[simp] theorem edgeParty_zero {n : ℕ} (e : Fin (pairCount n)) : edgeParty e 0 = pair0 e :=
  pairEmb_zero (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- Role `1` of edge `e` is `pair1 e`. -/
@[simp] theorem edgeParty_one {n : ℕ} (e : Fin (pairCount n)) : edgeParty e 1 = pair1 e :=
  pairEmb_one (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- The two endpoints of an edge are distinct. -/
theorem edgeParty_ne_other {n : ℕ} (e : Fin (pairCount n)) (r : Fin 2) :
    edgeParty e r ≠ edgeParty e (1 - r) := by
  fin_cases r
  · simpa using pair0_ne_pair1 e
  · simpa using (pair0_ne_pair1 e).symm

/-- `edgeParty` is injective in the role. -/
theorem edgeParty_inj {n : ℕ} (e : Fin (pairCount n)) {r₁ r₂ : Fin 2}
    (h : edgeParty e r₁ = edgeParty e r₂) : r₁ = r₂ :=
  (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e)).injective h

/-- `edgeParty` of `findPair i j hne` at `pairRoleOf i j` is `i`. -/
theorem edgeParty_findPair_self {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    edgeParty (findPair i j hne) (pairRoleOf i j) = i :=
  pairEmb_findPair_self hne

/-- `edgeParty` of `findPair i j hne` at `1 - pairRoleOf i j` is `j`. -/
theorem edgeParty_findPair_other {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    edgeParty (findPair i j hne) (1 - pairRoleOf i j) = j :=
  pairEmb_findPair_other hne

/-- `pairIndex` of `edgeParty e r` on edge `e` is `some r`. -/
theorem pairIndex_edgeParty {n : ℕ} (e : Fin (pairCount n)) (r : Fin 2) :
    pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (edgeParty e r) = some r :=
  pairIndex_pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) r

/-- Membership in `edgeCorrupt C e`. -/
theorem mem_edgeCorrupt {n : ℕ} (C : Finset (Fin n)) (e : Fin (pairCount n)) (r : Fin 2) :
    r ∈ edgeCorrupt C e ↔ edgeParty e r ∈ C :=
  mem_pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C r

/-- `edgeCorrupt C e = ∅` iff both endpoints are honest. -/
theorem edgeCorrupt_eq_empty_iff {n : ℕ} (C : Finset (Fin n)) (e : Fin (pairCount n)) :
    edgeCorrupt C e = ∅ ↔ pair0 e ∉ C ∧ pair1 e ∉ C := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    exact ⟨by simpa [mem_edgeCorrupt] using h 0, by simpa [mem_edgeCorrupt] using h 1⟩
  · rintro ⟨h0, h1⟩ r
    fin_cases r <;> simpa [mem_edgeCorrupt] using (by assumption)

/-- On any edge between the pivot and another honest party, the pivot occupies role `0`. -/
theorem pivot_role_eq_zero {n : ℕ} {C : Finset (Fin n)} (hH : (Finset.univ \ C).Nonempty)
    {e : Fin (pairCount n)} {r0 : Fin 2} (hr : edgeParty e r0 = pivot C hH)
    (hk : edgeParty e (1 - r0) ∉ C) : r0 = 0 := by
  fin_cases r0
  · rfl
  · have hr' : pair1 e = pivot C hH := (edgeParty_one e).symm.trans hr
    have h0 : pair0 e ∉ C := by simpa using hk
    have hlt := pair0_lt_pair1 e
    rw [hr'] at hlt
    exact absurd (Finset.min'_le _ (pair0 e) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩))
      (not_le.mpr hlt)

/-- On `findPair h₀ h` for honest `h ≠ h₀`, `pairRoleOf h₀ h = 0` and `pairRoleOf h h₀ = 1`. -/
theorem pairRoleOf_pivot_honest {n : ℕ} {C : Finset (Fin n)} (hH : (Finset.univ \ C).Nonempty)
    {h : Fin n} (hh : h ∉ C) (hne : h ≠ pivot C hH) :
    pairRoleOf (pivot C hH) h = 0 ∧ pairRoleOf h (pivot C hH) = 1 :=
  ⟨pairRoleOf_of_lt (pivot_lt hH hh hne), pairRoleOf_of_gt (pivot_lt hH hh hne)⟩

/-- Pack `(b0, bk)` into a `Bool × Bool` placing `b0` at `r0` and `bk` at `1 - r0`. -/
@[expose] def mkRolePair (r0 : Fin 2) (b0 bk : Bool) : Bool × Bool :=
  if r0 = 0 then (b0, bk) else (bk, b0)

/-- Read `r0`'s component of `mkRolePair r0 b0 bk`. -/
@[simp] theorem roleShare_mkRolePair_self (r0 : Fin 2) (b0 bk : Bool) :
    roleShare r0 (mkRolePair r0 b0 bk) = b0 := by
  fin_cases r0 <;> rfl

/-- Read `(1 - r0)`'s component of `mkRolePair r0 b0 bk`. -/
@[simp] theorem roleShare_mkRolePair_other (r0 : Fin 2) (b0 bk : Bool) :
    roleShare (1 - r0) (mkRolePair r0 b0 bk) = bk := by
  fin_cases r0 <;> rfl

/-- Read `i`'s pairwise `HComState` bank on edge `{i, j}`. -/
@[expose] def pairBank {n : ℕ} (hm : PairMap n) (i j : Fin n) (hne : i ≠ j) : HComState :=
  (hm (findPair i j hne)).hcomAnd.hcom.bank (pairRoleOf i j)

/-- Read `i`'s committed bit at `id` in pairwise session `{i, j}`. -/
@[expose] def pairBit {n : ℕ} (hm : PairMap n) (i j : Fin n) (hne : i ≠ j) (id : ℕ) : Option Bool :=
  (pairBank hm i j hne).bits id

/-- `findPair` and `pairRoleOf` recover `e` and `r` from `edgeParty e r = i`. -/
theorem findPair_edgeParty {n : ℕ} {e : Fin (pairCount n)} {r : Fin 2} {i : Fin n}
    (hi : edgeParty e r = i) :
    ∃ hne : i ≠ edgeParty e (1 - r),
      findPair i (edgeParty e (1 - r)) hne = e ∧ pairRoleOf i (edgeParty e (1 - r)) = r := by
  subst hi
  exact findPair_of_pairEmb e r

/-- `pairMulShare` on `findPair i j hne` equals `roleShare` of `shares`. -/
theorem pairMulShare_eq_of_shares {n : ℕ} {hm : PairMap n} {i j : Fin n} (hne : i ≠ j)
    {mId : ℕ} {uv : Bool × Bool}
    (hs : ((hm (findPair i j hne)).mulSlots mId).shares = some uv) :
    pairMulShare hm i j hne mId = roleShare (pairRoleOf i j) uv := by
  simp [pairMulShare, hs]

/-! ### Exact slot and multiplication-session decoders -/

/-- Decode a natural number back into an `AuthGMWSyncKind`. -/
@[expose] def decodeSyncKind : ℕ → AuthGMWSyncKind
  | 0 => .share
  | 1 => .locAnd
  | 2 => .cross
  | k + 3 => .sacMask k

/-- `decodeSyncKind` is a left inverse of `AuthGMWSyncKind.toNat`. -/
@[simp] theorem decodeSyncKind_toNat (k : AuthGMWSyncKind) : decodeSyncKind k.toNat = k := by
  cases k with
  | share | locAnd | cross => rfl
  | sacMask r =>
    change decodeSyncKind (3 + r) = .sacMask r
    rw [Nat.add_comm 3 r]
    rfl

/-- `decodeSyncKind` is a right inverse of `AuthGMWSyncKind.toNat`. -/
private theorem toNat_decodeSyncKind (m : ℕ) : (decodeSyncKind m).toNat = m := by
  match m with
  | 0 | 1 | 2 => rfl
  | k + 3 =>
    change 3 + k = k + 3
    omega

/-- `decodeSyncKind m` is in bounds for `κ` whenever `m < κ + 4`. -/
theorem decodeSyncKind_inBounds {κ m : ℕ} (hm : m < κ + 4) : (decodeSyncKind m).inBounds κ := by
  match m with
  | 0 | 1 | 2 => trivial
  | k + 3 =>
    change k < κ + 1
    omega

/-- `inBoundsBool` reflects `inBounds`. -/
private theorem syncKind_inBoundsBool_iff {κ : ℕ} (k : AuthGMWSyncKind) :
    k.inBoundsBool κ = true ↔ k.inBounds κ := by
  cases k <;> simp [AuthGMWSyncKind.inBoundsBool, AuthGMWSyncKind.inBounds]

/-- Unpack `AuthGMWSyncKey.valid`. -/
theorem syncKey_valid_iff {n κ c : ℕ} (sk : AuthGMWSyncKey n) :
    sk.valid κ c = true ↔
      sk.verifier ≠ sk.sender ∧ sk.wire < c ∧ sk.round < κ + 1 ∧ sk.kind.inBounds κ := by
  simp only [AuthGMWSyncKey.valid, Bool.and_eq_true, decide_eq_true_eq, syncKind_inBoundsBool_iff,
    and_assoc]

/-- Decode a physical `fMultiHCom n` slot index into `(wire, role)`. -/
@[expose] def decodeMultiSlot (n κ id : ℕ) : ℕ × AuthGMWMultiSlot n :=
  let stride := mpGMWMultiStride n κ
  let w := id / stride
  let rem := id % stride
  if h0 : rem = 0 then (w, .share)
  else if h1 : rem = 1 then (w, .locAnd)
  else if hp : rem < n + 2 then (w, .cross ⟨rem - 2, by omega⟩)
  else if rem < (n + 2) + (κ + 1) then (w, .sacMask (rem - (n + 2)))
  else if rem < (n + 2) + 2 * (κ + 1) then (w, .sacProd (rem - ((n + 2) + (κ + 1))))
  else if rem < (n + 2) + 3 * (κ + 1) then (w, .sacCoin (rem - ((n + 2) + 2 * (κ + 1))))
  else
    let off := rem - ((n + 2) + 3 * (κ + 1))
    let q := off / (κ + 1)
    if hv : q / (κ + 4) < n then
      (w, .mask ⟨q / (κ + 4), hv⟩ (decodeSyncKind (q % (κ + 4))) (off % (κ + 1)))
    else (w, .share)

private theorem mpGMWMultiStride_pos (n κ : ℕ) : 0 < mpGMWMultiStride n κ := by
  unfold mpGMWMultiStride
  omega

/-- `decodeMultiSlot` always produces an in-bounds role and re-encodes to `id`. -/
theorem decodeMultiSlot_spec (n κ id : ℕ) :
    (decodeMultiSlot n κ id).2.inBounds κ ∧
      mpGMWMultiSlot n κ (decodeMultiSlot n κ id).1 (decodeMultiSlot n κ id).2 = id := by
  have hpos := mpGMWMultiStride_pos n κ
  have hrem : id % mpGMWMultiStride n κ < mpGMWMultiStride n κ := Nat.mod_lt id hpos
  have hdm : id / mpGMWMultiStride n κ * mpGMWMultiStride n κ + id % mpGMWMultiStride n κ = id :=
    Nat.div_add_mod' id (mpGMWMultiStride n κ)
  dsimp only [decodeMultiSlot]
  split_ifs with h0 h1 h2 h3 h4 h5 hv
  · exact ⟨trivial, by simpa [mpGMWMultiSlot, AuthGMWMultiSlot.offset, h0] using hdm⟩
  · exact ⟨trivial, by simpa [mpGMWMultiSlot, AuthGMWMultiSlot.offset, h1] using hdm⟩
  · refine ⟨trivial, ?_⟩
    simp only [mpGMWMultiSlot, AuthGMWMultiSlot.offset]
    omega
  · refine ⟨by change _ < κ + 1; omega, ?_⟩
    simp only [mpGMWMultiSlot, AuthGMWMultiSlot.offset]
    omega
  · refine ⟨by change _ < κ + 1; omega, ?_⟩
    simp only [mpGMWMultiSlot, AuthGMWMultiSlot.offset]
    omega
  · refine ⟨by change _ < κ + 1; omega, ?_⟩
    simp only [mpGMWMultiSlot, AuthGMWMultiSlot.offset]
    omega
  · set off := id % mpGMWMultiStride n κ - ((n + 2) + 3 * (κ + 1))
    set q := off / (κ + 1)
    refine ⟨⟨decodeSyncKind_inBounds (Nat.mod_lt q (by omega)), Nat.mod_lt off (by omega)⟩, ?_⟩
    simp only [mpGMWMultiSlot, AuthGMWMultiSlot.offset, toNat_decodeSyncKind]
    have hq : q / (κ + 4) * (κ + 4) + q % (κ + 4) = q := Nat.div_add_mod' q (κ + 4)
    have ho : q * (κ + 1) + off % (κ + 1) = off := Nat.div_add_mod' off (κ + 1)
    rw [hq, Nat.add_assoc _ (q * (κ + 1)), ho]
    omega
  · exfalso
    set off := id % mpGMWMultiStride n κ - ((n + 2) + 3 * (κ + 1))
    have hrem' : id % mpGMWMultiStride n κ <
        (n + 2) + 3 * (κ + 1) + n * (κ + 4) * (κ + 1) := hrem
    have hoff : off < n * (κ + 4) * (κ + 1) := by omega
    have hq : off / (κ + 1) < n * (κ + 4) := (Nat.div_lt_iff_lt_mul (by omega)).mpr hoff
    exact hv ((Nat.div_lt_iff_lt_mul (by omega)).mpr hq)

/-- `decodeMultiSlot` inverts `mpGMWMultiSlot` on every in-bounds role. -/
theorem decodeMultiSlot_encode {n κ w : ℕ} {sl : AuthGMWMultiSlot n} (hsl : sl.inBounds κ) :
    decodeMultiSlot n κ (mpGMWMultiSlot n κ w sl) = (w, sl) := by
  obtain ⟨hib, henc⟩ := decodeMultiSlot_spec n κ (mpGMWMultiSlot n κ w sl)
  obtain ⟨hw, hs⟩ := mpGMWMultiSlot_inj hib hsl henc
  exact Prod.ext hw hs

/-- Decode a shifted nonzero pairwise `fHComMul` slot index `m = id - 1` into `(wire, role)`. -/
@[expose] def decodePairSlotPos (κ m : ℕ) : ℕ × AuthGMWPairSlot :=
  let stride := mpGMWPairStride κ
  let w := m / stride
  match m % stride with
  | 0 => (w, .share)
  | 1 => (w, .inShare)
  | 2 => (w, .locAnd)
  | 3 => (w, .mulAB)
  | 4 => (w, .mulBA)
  | 5 => (w, .cross)
  | 6 => (w, .pad 0)
  | 7 => (w, .pad 1)
  | r + 8 =>
    if r < κ + 1 then (w, .sacMask r)
    else if r < 2 * (κ + 1) then (w, .sacMulAY (r - (κ + 1)))
    else if r < 3 * (κ + 1) then (w, .sacMulYA (r - 2 * (κ + 1)))
    else
      let off := r - 3 * (κ + 1)
      (w, .mask (decodeSyncKind (off / (κ + 1))) (off % (κ + 1)))

/-- Decode a physical pairwise `fHComMul` slot index (`none` for `mpGMWPairZero = 0`). -/
@[expose] def decodePairSlot (κ id : ℕ) : Option (ℕ × AuthGMWPairSlot) :=
  if id = 0 then none else some (decodePairSlotPos κ (id - 1))

/-- `decodePairSlotPos` always returns an in-bounds role and re-encodes to `m + 1`. -/
private theorem decodePairSlotPos_spec (κ m : ℕ) :
    (decodePairSlotPos κ m).2.inBounds κ ∧
      mpGMWPairSlot κ (decodePairSlotPos κ m).1 (decodePairSlotPos κ m).2 = m + 1 := by
  have hpos : 0 < mpGMWPairStride κ := by unfold mpGMWPairStride; omega
  have hrem : m % mpGMWPairStride κ < mpGMWPairStride κ := Nat.mod_lt m hpos
  have hdm : m / mpGMWPairStride κ * mpGMWPairStride κ + m % mpGMWPairStride κ = m :=
    Nat.div_add_mod' m (mpGMWPairStride κ)
  have hrem' : m % mpGMWPairStride κ < 8 + 3 * (κ + 1) + (κ + 4) * (κ + 1) := hrem
  dsimp only [decodePairSlotPos]
  match hr : m % mpGMWPairStride κ with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    exact ⟨trivial, by simp only [mpGMWPairSlot, AuthGMWPairSlot.offset]; omega⟩
  | 6 => exact ⟨trivial, by simp only [mpGMWPairSlot, AuthGMWPairSlot.offset, Fin.val_zero]; omega⟩
  | 7 => exact ⟨trivial, by simp only [mpGMWPairSlot, AuthGMWPairSlot.offset, Fin.val_one]; omega⟩
  | r + 8 =>
    dsimp only
    split_ifs with h1 h2 h3
    · exact ⟨h1, by simp only [mpGMWPairSlot, AuthGMWPairSlot.offset]; omega⟩
    · exact ⟨by change _ < κ + 1; omega,
        by simp only [mpGMWPairSlot, AuthGMWPairSlot.offset]; omega⟩
    · exact ⟨by change _ < κ + 1; omega,
        by simp only [mpGMWPairSlot, AuthGMWPairSlot.offset]; omega⟩
    · set off := r - 3 * (κ + 1)
      have hoff : off < (κ + 4) * (κ + 1) := by omega
      have hk : off / (κ + 1) < κ + 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hoff
      refine ⟨⟨decodeSyncKind_inBounds hk, Nat.mod_lt off (by omega)⟩, ?_⟩
      simp only [mpGMWPairSlot, AuthGMWPairSlot.offset, toNat_decodeSyncKind]
      have ho : off / (κ + 1) * (κ + 1) + off % (κ + 1) = off := Nat.div_add_mod' off (κ + 1)
      omega

/-- `decodePairSlot` maps `mpGMWPairZero` to `none`. -/
@[simp] theorem decodePairSlot_zero (κ : ℕ) : decodePairSlot κ mpGMWPairZero = none := rfl

/-- `decodePairSlot` inverts `mpGMWPairSlot` on every in-bounds role. -/
theorem decodePairSlot_encode {κ w : ℕ} {sl : AuthGMWPairSlot} (hsl : sl.inBounds κ) :
    decodePairSlot κ (mpGMWPairSlot κ w sl) = some (w, sl) := by
  have hne : mpGMWPairSlot κ w sl ≠ 0 := mpGMWPairSlot_ne_zero κ w sl
  simp only [decodePairSlot, ite_eq_right hne, Option.some.injEq]
  obtain ⟨hib, henc⟩ := decodePairSlotPos_spec κ (mpGMWPairSlot κ w sl - 1)
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at henc
  obtain ⟨hw, hs⟩ := mpGMWPairSlot_inj hib hsl henc
  exact Prod.ext hw hs

/-- Case-split a pairwise slot `id` into `mpGMWPairZero` or an in-bounds `mpGMWPairSlot`. -/
theorem decodePairSlot_cases (κ id : ℕ) :
    id = mpGMWPairZero ∨ ∃ w sl, sl.inBounds κ ∧ id = mpGMWPairSlot κ w sl := by
  by_cases h0 : id = 0
  · exact .inl h0
  · obtain ⟨hib, henc⟩ := decodePairSlotPos_spec κ (id - 1)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at henc
    exact .inr ⟨_, _, hib, henc.symm⟩

/-- Decode a physical pairwise multiplication session ID into `(wire, role)`. -/
@[expose] def decodeMulId (κ mId : ℕ) : ℕ × AuthGMWMulId :=
  let stride := mpGMWMulStride κ
  let w := mId / stride
  let rem := mId % stride
  if rem = 0 then (w, .input)
  else if rem = 1 then (w, .ab)
  else if rem = 2 then (w, .ba)
  else if rem = 3 then (w, .pad 0)
  else if rem = 4 then (w, .pad 1)
  else if rem < 5 + (κ + 1) then (w, .sacAY (rem - 5))
  else (w, .sacYA (rem - (5 + (κ + 1))))

/-- `decodeMulId` always returns an in-bounds role and re-encodes to `mId`. -/
theorem decodeMulId_spec (κ mId : ℕ) :
    (decodeMulId κ mId).2.inBounds κ ∧
      mpGMWMulId κ (decodeMulId κ mId).1 (decodeMulId κ mId).2 = mId := by
  have hpos : 0 < mpGMWMulStride κ := by unfold mpGMWMulStride; omega
  have hrem : mId % mpGMWMulStride κ < mpGMWMulStride κ := Nat.mod_lt mId hpos
  have hdm : mId / mpGMWMulStride κ * mpGMWMulStride κ + mId % mpGMWMulStride κ = mId :=
    Nat.div_add_mod' mId (mpGMWMulStride κ)
  dsimp only [decodeMulId]
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact ⟨trivial, by simp only [mpGMWMulId, AuthGMWMulId.offset]; omega⟩
  · exact ⟨trivial, by simp only [mpGMWMulId, AuthGMWMulId.offset]; omega⟩
  · exact ⟨trivial, by simp only [mpGMWMulId, AuthGMWMulId.offset]; omega⟩
  · exact ⟨trivial, by simp only [mpGMWMulId, AuthGMWMulId.offset, Fin.val_zero]; omega⟩
  · exact ⟨trivial, by simp only [mpGMWMulId, AuthGMWMulId.offset, Fin.val_one]; omega⟩
  · exact ⟨by change _ < κ + 1; omega, by simp only [mpGMWMulId, AuthGMWMulId.offset]; omega⟩
  · have hrem' : mId % mpGMWMulStride κ < 5 + 2 * (κ + 1) := hrem
    refine ⟨by change _ < κ + 1; omega, ?_⟩
    simp only [mpGMWMulId, AuthGMWMulId.offset]
    omega

/-- `decodeMulId` inverts `mpGMWMulId` on every in-bounds role. -/
theorem decodeMulId_encode {κ w : ℕ} {mid : AuthGMWMulId} (hm : mid.inBounds κ) :
    decodeMulId κ (mpGMWMulId κ w mid) = (w, mid) := by
  obtain ⟨hib, henc⟩ := decodeMulId_spec κ (mpGMWMulId κ w mid)
  obtain ⟨hw, hs⟩ := mpGMWMulId_inj hib hm henc
  exact Prod.ext hw hs

/-- `isPad1MulId κ mId = true` iff `decodeMulId κ mId` has role `.pad 1`. -/
theorem isPad1MulId_eq_true_iff (κ mId : ℕ) :
    isPad1MulId κ mId = true ↔ (decodeMulId κ mId).2 = .pad 1 := by
  simp only [isPad1MulId, decide_eq_true_eq, decodeMulId]
  split_ifs <;> simp_all

/-- Pairwise output-slot role corresponding to each `AuthGMWMulId`. -/
@[expose] def mulIdOutSlot : AuthGMWMulId → AuthGMWPairSlot
  | .input => .inShare
  | .ab => .mulAB
  | .ba => .mulBA
  | .pad r => .pad r
  | .sacAY t => .sacMulAY t
  | .sacYA t => .sacMulYA t

/-- `mulIdOutSlot` preserves `inBounds`. -/
theorem mulIdOutSlot_inBounds {κ : ℕ} {mid : AuthGMWMulId} (hm : mid.inBounds κ) :
    (mulIdOutSlot mid).inBounds κ := by
  cases mid <;> exact hm

/-! ### Pairwise opening-list separation lemmas -/

/-- `mpGMWPairLinOpen` is injective in `(w, rRole)`. -/
theorem mpGMWPairLinOpen_inj {κ w₁ w₂ : ℕ} {r₁ r₂ : Fin 2}
    (h : mpGMWPairLinOpen κ w₁ r₁ = mpGMWPairLinOpen κ w₂ r₂) : w₁ = w₂ ∧ r₁ = r₂ := by
  simp only [mpGMWPairLinOpen, List.cons.injEq, and_true] at h
  obtain ⟨hw, hs⟩ := mpGMWPairSlot_inj (s₁ := .pad r₁) (s₂ := .pad r₂) trivial trivial h.2
  exact ⟨hw, AuthGMWPairSlot.pad.inj hs⟩

/-- `mpGMWPairLinOpen` differs from `mpGMWPairLinIn`. -/
theorem mpGMWPairLinOpen_ne_linIn (κ w₁ w₂ : ℕ) (r : Fin 2) :
    mpGMWPairLinOpen κ w₁ r ≠ mpGMWPairLinIn κ w₂ := fun h => by
  simp only [mpGMWPairLinOpen, mpGMWPairLinIn, List.cons.injEq, and_true] at h
  cases (mpGMWPairSlot_inj (s₁ := .pad r) (s₂ := .inShare) trivial trivial h.2).2

/-- `mpGMWPairLinOpen` differs from `mpGMWPairLinCross`. -/
theorem mpGMWPairLinOpen_ne_linCross (κ w₁ w₂ : ℕ) (r : Fin 2) :
    mpGMWPairLinOpen κ w₁ r ≠ mpGMWPairLinCross κ w₂ := fun h => by
  have hl := congrArg List.length h
  simp [mpGMWPairLinOpen, mpGMWPairLinCross] at hl

/-- `mpGMWPairLinOpen` differs from every in-bounds `mpGMWPairCheckIds`. -/
theorem mpGMWPairLinOpen_ne_pairCheck {κ w₁ w₂ t : ℕ} (r : Fin 2) {k : AuthGMWSyncKind}
    (hk : k.inBounds κ) (ht : t < κ + 1) (ch : Bool) :
    mpGMWPairLinOpen κ w₁ r ≠ mpGMWPairCheckIds κ w₂ k t ch := fun h => by
  cases ch <;>
    simp only [mpGMWPairLinOpen, mpGMWPairCheckIds, ↓reduceIte, Bool.false_eq_true,
      List.cons.injEq] at h <;>
    cases (mpGMWPairSlot_inj (s₁ := .share) (s₂ := .mask k t) trivial ⟨hk, ht⟩ h.1).2

/-! ### Finite lazy-coin space for the honest pivot -/

/-- Index of the four lazily sampled Boolean coin families of the honest pivot `h₀`. -/
inductive CoinKey (n κ c : ℕ) : Type
  | syncMask (verifier : Fin n) (kind : Fin (κ + 4)) (wire : Fin c) (round : Fin (κ + 1))
  | sacMask (wire : Fin c) (round : Fin (κ + 1))
  | sacCoin (wire : Fin c) (round : Fin (κ + 1))
  | openPad (wire : Fin c) (recipient : Fin n)
  deriving DecidableEq

/-- `CoinKey n κ c` is finite. -/
instance instFintypeCoinKey (n κ c : ℕ) : Fintype (CoinKey n κ c) :=
  let e : CoinKey n κ c ≃
      (Fin n × Fin (κ + 4) × Fin c × Fin (κ + 1)) ⊕
        (Fin c × Fin (κ + 1)) ⊕ (Fin c × Fin (κ + 1)) ⊕ (Fin c × Fin n) :=
    { toFun
        | .syncMask v k w r => .inl (v, k, w, r)
        | .sacMask w t => .inr (.inl (w, t))
        | .sacCoin w t => .inr (.inr (.inl (w, t)))
        | .openPad w r => .inr (.inr (.inr (w, r)))
      invFun
        | .inl (v, k, w, r) => .syncMask v k w r
        | .inr (.inl (w, t)) => .sacMask w t
        | .inr (.inr (.inl (w, t))) => .sacCoin w t
        | .inr (.inr (.inr (w, r))) => .openPad w r
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Product space of all lazily sampled pivot coins. -/
abbrev Coins (n κ c : ℕ) : Type := CoinKey n κ c → Bool

/-! ### Non-recursive single-pivot real-state reconstruction -/

section Reconstruct

variable {n : ℕ}

/-- Input-bit shift absorbed into the `0 × 0` `.input` mask on edge `{h₀, h}` when non-pivot honest
party `h` has started wire `w` as its own input. -/
@[expose] def inShift (s : AuthGMWSimState n) (sF : AuthGMWState n) (w : ℕ) (h : Fin n) : Bool :=
  if (s.st.party h).wireCmd w = some (.input h) then (sF.inputVal w h).getD false else false

/-- Reconstructed pivot share on a ready wire `w`, determined by `sF.wires w` and all non-pivot
`fMultiHCom` `.share` bits. -/
@[expose] def realReadyShare0 (κ : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (w : ℕ) : Bool :=
  (sF.wires w).getD false ^^ xorPeers h₀ fun k => mhBit s.mh k (mpGMWMultiSlot n κ w .share)

/-- Reconstructed pivot sacrifice mask `a_{t, h₀}` on `(w, t)`. -/
@[expose] def realSacMask0 (κ c : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (ω : Coins n κ c) (w t : ℕ) : Bool :=
  let p := s.st.party h₀
  if p.sacDOpened (w, t) then
    match p.wireCmd w with
    | some (.gate (.and w₁ _)) =>
      s.pivotSacD (w, t) ^^ (p.sacCoinVal (w, t) && realReadyShare0 κ h₀ s sF w₁)
    | _ => false
  else if h : p.sacStarted (w, t) = true ∧ w < c ∧ t < κ + 1 then
    ω (.sacMask ⟨w, h.2.1⟩ ⟨t, h.2.2⟩)
  else false

/-- Reconstructed `0 × 0` opening pad on edge `{h₀, r}` for honest recipient `r ≠ h₀`. -/
@[expose] def realPad0 (κ c : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (ω : Coins n κ c) (w : ℕ) (r : Fin n) : Bool :=
  if (s.st.party h₀).openSent (w, r) then
    realReadyShare0 κ h₀ s sF w ^^ s.pivotOpenD (w, r)
  else if hw : w < c then ω (.openPad ⟨w, hw⟩ r)
  else false

/-- Reconstructed pivot local-AND bit on wire `w`. -/
@[expose] def realLocAnd0 (κ : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (w : ℕ) : Bool :=
  let p := s.st.party h₀
  if p.started w then
    match p.wireCmd w with
    | some (.gate (.and w₁ w₂)) =>
      realReadyShare0 κ h₀ s sF w₁ && realReadyShare0 κ h₀ s sF w₂
    | _ => false
  else false

/-- Reconstructed pivot input bit referenced by a pairwise `MulSpec` (`0`, `.share`, or
`.sacMask t`). -/
@[expose] def realMulInputBit0 (κ c : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (ω : Coins n κ c) (id : ℕ) : Bool :=
  match decodePairSlot κ id with
  | some (w, .share) => realReadyShare0 κ h₀ s sF w
  | some (w, .sacMask t) => realSacMask0 κ c h₀ s sF ω w t
  | _ => false

/-- Reconstructed additive share pair for multiplication session `mId` on an edge `e` where the
pivot occupies role `r0`. -/
@[expose] def realMulShares (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (e : Fin (pairCount n)) (r0 : Fin 2)
    (mId : ℕ) (slot : MulSlot) (uv : Bool × Bool) : Bool × Bool :=
  let k := edgeParty e (1 - r0)
  let cs := roleShare (1 - r0) uv
  let prod : Bool :=
    match slot.req r0 with
    | some sp =>
      let id0 := if r0 = 0 then sp.idA else sp.idB
      let idk := if r0 = 0 then sp.idB else sp.idA
      realMulInputBit0 κ c h₀ s sF ω id0 &&
        (((s.hm e).hcomAnd.hcom.bank (1 - r0)).bits idk).getD false
    | none => false
  let d := decodeMulId κ mId
  if k ∉ C then
    match d.2 with
    | .pad r =>
      if r = 1 then
        let pd := realPad0 κ c h₀ s sF ω d.1 k
        (pd, pd)
      else mkRolePair r0 (cs ^^ prod) cs
    | .input =>
      let sh := cs ^^ inShift s sF d.1 k
      (sh, sh)
    | _ => mkRolePair r0 (cs ^^ prod) cs
  else mkRolePair r0 (cs ^^ prod) cs

/-- Reconstructed pivot share of session `mId` on edge `e` (where pivot is role `r0`), defaulting
to `false` if uncomputed. -/
@[expose] def realEdgeMulShare0 (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (e : Fin (pairCount n)) (r0 : Fin 2) (mId : ℕ) : Bool :=
  let slot := (s.hm e).mulSlots mId
  match slot.shares with
  | some uv => roleShare r0 (realMulShares κ c C h₀ s sF ω e r0 mId slot uv)
  | none => false

/-- Reconstructed pivot share of session `mId` toward peer `k ≠ h₀`. -/
@[expose] def realMulShare0 (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    {k : Fin n} (hne : h₀ ≠ k) (mId : ℕ) : Bool :=
  realEdgeMulShare0 κ c C h₀ s sF ω (findPair h₀ k hne) (pairRoleOf h₀ k) mId

/-- Reconstructed pivot combined cross-term share `uAB ^^ uBA` on AND wire `w` toward `k`. -/
@[expose] def realCross0 (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (w : ℕ) (k : Fin n) : Bool :=
  let p := s.st.party h₀
  if p.shareCommitted w then
    match p.wireCmd w with
    | some (.gate (.and _ _)) =>
      if h : h₀ ≠ k then
        realMulShare0 κ c C h₀ s sF ω h (mpGMWMulId κ w .ab) ^^
          realMulShare0 κ c C h₀ s sF ω h (mpGMWMulId κ w .ba)
      else false
    | _ => false
  else false

/-- Reconstructed pivot sacrifice product share `c_{t, h₀}` on `(w, t)`. -/
@[expose] def realSacProd0 (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (w t : ℕ) : Bool :=
  let p := s.st.party h₀
  if p.sacProdCommitted (w, t) then
    match p.wireCmd w with
    | some (.gate (.and _ w₂)) =>
      (realSacMask0 κ c h₀ s sF ω w t && realReadyShare0 κ h₀ s sF w₂) ^^
        xorPeers h₀ fun k =>
          if h : h₀ ≠ k then
            realMulShare0 κ c C h₀ s sF ω h (mpGMWMulId κ w (.sacAY t)) ^^
              realMulShare0 κ c C h₀ s sF ω h (mpGMWMulId κ w (.sacYA t))
          else false
    | _ => false
  else false

/-- Reconstructed pivot wire share on `w` (one-step acyclic formula prior to `ready w`). -/
@[expose] def realShare0 (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (w : ℕ) : Bool :=
  let p := s.st.party h₀
  if p.ready w then realReadyShare0 κ h₀ s sF w
  else if p.shareCommitted w then
    match p.wireCmd w with
    | some (.input owner) =>
      if h : h₀ = owner then
        (sF.inputVal w h₀).getD false ^^
          xorPeers h₀ fun k =>
            if hk : h₀ ≠ k then realMulShare0 κ c C h₀ s sF ω hk (mpGMWMulId κ w .input)
            else false
      else realMulShare0 κ c C h₀ s sF ω h (mpGMWMulId κ w .input)
    | some (.gate (.and _ _)) =>
      realLocAnd0 κ h₀ s sF w ^^ xorPeers h₀ (realCross0 κ c C h₀ s sF ω w)
    | some (.gate g) => mpGMWLocalShare h₀ (realReadyShare0 κ h₀ s sF) g
    | none => false
  else false

/-- Reconstructed pivot sacrifice coin share `e_{t, h₀}` on `(w, t)`. -/
@[expose] def realSacCoin0 (κ c : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n)
    (ω : Coins n κ c) (w t : ℕ) : Bool :=
  let p := s.st.party h₀
  if p.sacCoinOpened (w, t) then p.sacCoinBit (w, t)
  else if h : p.sacCoinCommitted (w, t) = true ∧ w < c ∧ t < κ + 1 then
    ω (.sacCoin ⟨w, h.2.1⟩ ⟨t, h.2.2⟩)
  else false

/-- Reconstructed pivot data bit for sync kind `k` on wire `w` toward verifier `v`. -/
@[expose] def realSyncLocalBit0 (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (w : ℕ) (v : Fin n) : AuthGMWSyncKind → Bool
  | .share => realShare0 κ c C h₀ s sF ω w
  | .locAnd => realLocAnd0 κ h₀ s sF w
  | .cross => realCross0 κ c C h₀ s sF ω w v
  | .sacMask t => realSacMask0 κ c h₀ s sF ω w t

/-- Reconstructed pivot sync-mask bit for `sk`. -/
@[expose] def realSyncMask0 (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (sk : AuthGMWSyncKey n) : Bool :=
  if h : (s.st.party h₀).syncMaskCommitted sk = true ∧
      sk.wire < c ∧ sk.round < κ + 1 ∧ sk.kind.toNat < κ + 4 then
    match s.st.pub.syncChallenge sk, s.st.pub.syncResponse sk with
    | some ch, some z => z ^^ (ch && realSyncLocalBit0 κ c C h₀ s sF ω sk.wire sk.verifier sk.kind)
    | _, _ =>
      ω (.syncMask sk.verifier ⟨sk.kind.toNat, h.2.2.2⟩ ⟨sk.wire, h.2.1⟩ ⟨sk.round, h.2.2.1⟩)
  else false

/-- Reconstructed pivot bit at `fMultiHCom` slot `id`. -/
@[expose] def realMHBit0 (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) (id : ℕ) : Bool :=
  let d := decodeMultiSlot n κ id
  match d.2 with
  | .share => realShare0 κ c C h₀ s sF ω d.1
  | .locAnd => realLocAnd0 κ h₀ s sF d.1
  | .cross peer => realCross0 κ c C h₀ s sF ω d.1 peer
  | .sacMask t => realSacMask0 κ c h₀ s sF ω d.1 t
  | .sacProd t => realSacProd0 κ c C h₀ s sF ω d.1 t
  | .sacCoin t => realSacCoin0 κ c h₀ s ω d.1 t
  | .mask v k r => realSyncMask0 κ c C h₀ s sF ω ⟨h₀, v, k, d.1, r⟩

/-- Reconstructed pivot bit at pairwise `fHComMul` slot `id` on edge `e` (pivot at role `r0`). -/
@[expose] def realPairBit0 (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (e : Fin (pairCount n)) (r0 : Fin 2) (id : ℕ) : Bool :=
  let peer := edgeParty e (1 - r0)
  match decodePairSlot κ id with
  | none => false
  | some (w, .share) => realShare0 κ c C h₀ s sF ω w
  | some (w, .inShare) => realEdgeMulShare0 κ c C h₀ s sF ω e r0 (mpGMWMulId κ w .input)
  | some (w, .locAnd) => realLocAnd0 κ h₀ s sF w
  | some (w, .mulAB) => realEdgeMulShare0 κ c C h₀ s sF ω e r0 (mpGMWMulId κ w .ab)
  | some (w, .mulBA) => realEdgeMulShare0 κ c C h₀ s sF ω e r0 (mpGMWMulId κ w .ba)
  | some (w, .cross) => realCross0 κ c C h₀ s sF ω w peer
  | some (w, .pad r) => realEdgeMulShare0 κ c C h₀ s sF ω e r0 (mpGMWMulId κ w (.pad r))
  | some (w, .sacMask t) => realSacMask0 κ c h₀ s sF ω w t
  | some (w, .sacMulAY t) => realEdgeMulShare0 κ c C h₀ s sF ω e r0 (mpGMWMulId κ w (.sacAY t))
  | some (w, .sacMulYA t) => realEdgeMulShare0 κ c C h₀ s sF ω e r0 (mpGMWMulId κ w (.sacYA t))
  | some (w, .mask k r) => realSyncMask0 κ c C h₀ s sF ω ⟨h₀, peer, k, w, r⟩

/-- Reconstructed non-pivot honest peer bit at pairwise slot `id` on edge `{h₀, h}`: shifts
`.inShare` by `inShift` and replaces `.pad 1` by `realPad0`, leaving all other slots unchanged. -/
@[expose] def realPeerPairBit (κ c : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (ω : Coins n κ c) (h : Fin n) (id : ℕ) (b : Bool) : Bool :=
  match decodePairSlot κ id with
  | some (w, .inShare) => b ^^ inShift s sF w h
  | some (w, .pad r) => if r = 1 then realPad0 κ c h₀ s sF ω w h else b
  | _ => b

/-- Reconstructed local state of party `i`. -/
@[expose] def mkRealParty (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (i : Fin n) : AuthGMWPartyState n :=
  if i ∈ C then {}
  else if i = h₀ then
    { s.st.party h₀ with
      wireCmd := fun w => sF.wireCmd w h₀
      inputVal := fun w => sF.inputVal w h₀
      openVote := fun wr => sF.openVote wr.1 wr.2 h₀
      opened := fun w => if sF.opened w h₀ then sF.wires w else none
      share := realShare0 κ c C h₀ s sF ω
      locAnd := realLocAnd0 κ h₀ s sF
      crossShare := fun wk => realCross0 κ c C h₀ s sF ω wk.1 wk.2
      syncMaskBit := realSyncMask0 κ c C h₀ s sF ω
      sacMask := fun wt => realSacMask0 κ c h₀ s sF ω wt.1 wt.2
      sacProd := fun wt => realSacProd0 κ c C h₀ s sF ω wt.1 wt.2
      sacCoinBit := fun wt => realSacCoin0 κ c h₀ s ω wt.1 wt.2 }
  else
    { s.st.party i with
      wireCmd := fun w => sF.wireCmd w i
      inputVal := fun w => sF.inputVal w i
      openVote := fun wr => sF.openVote wr.1 wr.2 i
      opened := fun w => if sF.opened w i then sF.wires w else none }

/-- Fixed-state `fMultiHCom` reconstruction map parameterized by an arbitrary `mh`. -/
@[expose] def liftMH (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (mh : MultiHComState n) : MultiHComState n :=
  let bk0 := mh.bank h₀
  { bank := Function.update mh.bank h₀
      { bk0 with bits := fun id => (bk0.bits id).map fun _ => realMHBit0 κ c C h₀ s sF ω id } }

/-- Fixed-state pairwise `fHComMul` reconstruction map parameterized by an arbitrary `hs`. -/
@[expose] def liftEdge (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (e : Fin (pairCount n)) (hs : HComMulState) :
    HComMulState :=
  match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
  | none => hs
  | some r0 =>
    let peer := edgeParty e (1 - r0)
    let bank' : Fin 2 → HComState := fun role =>
      let bk := hs.hcomAnd.hcom.bank role
      if role = r0 then
        { bk with bits := fun id => (bk.bits id).map fun _ =>
            realPairBit0 κ c C h₀ s sF ω e r0 id }
      else if peer ∈ C then bk
      else
        { bk with bits := fun id => (bk.bits id).map (realPeerPairBit κ c h₀ s sF ω peer id) }
    let mul' : ℕ → MulSlot := fun mId =>
      let slot := hs.mulSlots mId
      { slot with shares := slot.shares.map (realMulShares κ c C h₀ s sF ω e r0 mId slot) }
    { hs with
      hcomAnd := { hs.hcomAnd with hcom := { bank := bank' } }
      mulSlots := mul' }

/-- Reconstructed `fMultiHCom n` state (replaces only the pivot's committed bit values). -/
@[expose] def mkRealMH (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) : MultiHComState n :=
  liftMH κ c C h₀ s sF ω s.mh

/-- Reconstructed pairwise `fHComMul` state on edge `e`. -/
@[expose] def mkRealHMEdge (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (e : Fin (pairCount n)) : HComMulState :=
  liftEdge κ c C h₀ s sF ω e (s.hm e)

/-- Reconstructed unpacked real-world snapshot. -/
@[expose] def mkRealSnap (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) : RealSnap n :=
  { st := { party := mkRealParty κ c C h₀ s sF ω, pub := s.st.pub }
    mh := mkRealMH κ c C h₀ s sF ω
    hm := mkRealHMEdge κ c C h₀ s sF ω }

/-- Reconstructed packed real-world state of `corruptRouter C (authGMWProtocol n cap κ C)`. -/
@[expose] def mkReal (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (ω : Coins n κ (cap κ)) (st : IdealState n) :
    (corruptRouter C (authGMWProtocol n cap κ C)).State :=
  packReal cap κ C (mkRealSnap κ (cap κ) C h₀ st.1 st.2 ω)

/-- Coupling kernel from ideal states to real states, drawing uniform lazy pivot coins `ω`. -/
@[expose] noncomputable def authGMWKernel (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (st : IdealState n) : PMF (corruptRouter C (authGMWProtocol n cap κ C)).State :=
  (PMF.uniformOfFintype (Coins n κ (cap κ))).map fun ω => mkReal cap κ C h₀ ω st

/-- `mkRealSnap` maps the initial ideal state to the initial real snapshot for every `ω`. -/
theorem mkRealSnap_init (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (ω : Coins n κ c) :
    mkRealSnap κ c C h₀ (initState n κ c C) { cap := c } ω =
      ⟨{}, (initState n κ c C).mh, (initState n κ c C).hm⟩ := by
  let s0 := initState n κ c C
  let sF0 : AuthGMWState n := { cap := c }
  refine RealSnap.ext (AuthGMWHybridState.ext (funext fun i => ?_) rfl) ?_ (funext fun e => ?_)
  · dsimp only [mkRealSnap, mkRealParty]
    by_cases hi : i ∈ C
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi]
      by_cases h0 : i = h₀
      · rw [ite_eq_left h0]
        apply AuthGMWPartyState.ext <;> rfl
      · rw [ite_eq_right h0]
        apply AuthGMWPartyState.ext <;> rfl
  · refine MultiHComState.ext (funext fun k => ?_)
    dsimp only [mkRealSnap, mkRealMH, liftMH]
    by_cases hk : k = h₀
    · subst hk
      rw [Function.update_self]
      exact MultiHComBank.ext rfl (funext fun _ => rfl) rfl rfl rfl rfl
    · exact Function.update_of_ne hk _ _
  · dsimp only [mkRealSnap, mkRealHMEdge, liftEdge]
    cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
    | none => rfl
    | some r0 =>
      have hb : (fun role : Fin 2 =>
          let bk := (s0.hm e).hcomAnd.hcom.bank role
          if role = r0 then
            { bk with bits := fun id => (bk.bits id).map fun _ =>
                realPairBit0 κ c C h₀ s0 sF0 ω e r0 id }
          else if edgeParty e (1 - r0) ∈ C then bk
          else
            { bk with
              bits := fun id =>
                (bk.bits id).map (realPeerPairBit κ c h₀ s0 sF0 ω (edgeParty e (1 - r0)) id) }) =
          (s0.hm e).hcomAnd.hcom.bank := by
        funext role
        dsimp only
        split_ifs <;> rfl
      have hm : (fun mId =>
          let slot := (s0.hm e).mulSlots mId
          { slot with shares := slot.shares.map (realMulShares κ c C h₀ s0 sF0 ω e r0 mId slot) }) =
          (s0.hm e).mulSlots := funext fun _ => rfl
      change HComMulState.mk _ (HComAndState.mk (HCom2State.mk _) _) _ = _
      rw [hb, hm]

/-! ### Invariant-free occupancy, metadata, and query-reply congruence -/

/-- `mkRealMH` preserves every non-pivot bank verbatim. -/
theorem mkRealMH_bank_of_ne (κ c : ℕ) (C : Finset (Fin n)) {h₀ k : Fin n} (hk : k ≠ h₀)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) :
    (mkRealMH κ c C h₀ s sF ω).bank k = s.mh.bank k :=
  Function.update_of_ne hk _ _

/-- `liftMH` preserves `bits.isSome` on every bank and slot. -/
theorem liftMH_bits_isSome (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (mh : MultiHComState n) (k : Fin n) (id : ℕ) :
    (((liftMH κ c C h₀ s sF ω mh).bank k).bits id).isSome = ((mh.bank k).bits id).isSome := by
  dsimp only [liftMH]
  by_cases hk : k = h₀
  · subst hk
    simp [Option.isSome_map]
  · simp [Function.update_of_ne hk]

/-- `mkRealMH` preserves `bits.isSome` on every bank and slot. -/
theorem mkRealMH_bits_isSome (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) (k : Fin n) (id : ℕ) :
    (((mkRealMH κ c C h₀ s sF ω).bank k).bits id).isSome = ((s.mh.bank k).bits id).isSome :=
  liftMH_bits_isSome κ c C h₀ s sF ω s.mh k id

/-- `liftMH` preserves all non-`bits` fields of every bank. -/
theorem liftMH_meta (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (mh : MultiHComState n) (k : Fin n) :
    let bk := (liftMH κ c C h₀ s sF ω mh).bank k
    bk.cap = (mh.bank k).cap ∧ bk.comDelivered = (mh.bank k).comDelivered ∧
      bk.opened = (mh.bank k).opened ∧ bk.openDelivered = (mh.bank k).openDelivered ∧
      bk.aborted = (mh.bank k).aborted := by
  dsimp only [liftMH]
  by_cases hk : k = h₀
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

/-- `mkRealMH` preserves all non-`bits` fields of every bank. -/
theorem mkRealMH_meta (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) (k : Fin n) :
    let bk := (mkRealMH κ c C h₀ s sF ω).bank k
    bk.cap = (s.mh.bank k).cap ∧ bk.comDelivered = (s.mh.bank k).comDelivered ∧
      bk.opened = (s.mh.bank k).opened ∧ bk.openDelivered = (s.mh.bank k).openDelivered ∧
      bk.aborted = (s.mh.bank k).aborted :=
  liftMH_meta κ c C h₀ s sF ω s.mh k

/-- `mhReply` on `mkRealMH` equals `mhReply` on `s.mh` for every input. -/
theorem mhReply_mkRealMH (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (i : Fin n) (x : MultiHComInput n) :
    mhReply (mkRealMH κ c C h₀ s sF ω) i x = mhReply s.mh i x := by
  cases x with
  | commit id b =>
    dsimp only [mhReply, MultiHComState.stepInput]
    split_ifs <;> rfl
  | openLin ids =>
    dsimp only [mhReply, MultiHComState.stepInput]
    split_ifs <;> rfl
  | queryCommit sender id =>
    obtain ⟨_, hcd, _, _, hab⟩ := mkRealMH_meta κ c C h₀ s sF ω sender
    simp only [mhReply, MultiHComState.stepInput, hcd, hab]
    split_ifs <;> rfl
  | queryOpen sender ids =>
    obtain ⟨_, _, hop, hod, hab⟩ := mkRealMH_meta κ c C h₀ s sF ω sender
    simp only [mhReply, MultiHComState.stepInput, hop, hod, hab]
    cases (s.mh.bank sender).opened ids <;> split_ifs <;> rfl

/-- `collectPeerMHOpen` on `mkRealMH` matches `s.mh`. -/
theorem collectPeerMHOpen_mkRealMH (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) (i : Fin n) (ids : List ℕ) :
    collectPeerMHOpen (mkRealMH κ c C h₀ s sF ω) i ids = collectPeerMHOpen s.mh i ids :=
  foldOptXorPeers_congr i fun j _ => by rw [mhReply_mkRealMH]

/-- `liftEdge` preserves `corrupt`, `andSlots`, and every bank's non-`bits` fields. -/
theorem liftEdge_meta (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (e : Fin (pairCount n)) (hs₀ : HComMulState) :
    let hs := liftEdge κ c C h₀ s sF ω e hs₀
    hs.corrupt = hs₀.corrupt ∧
      hs.cap = hs₀.cap ∧
      hs.hcomAnd.andSlots = hs₀.hcomAnd.andSlots ∧
      (∀ r, (hs.hcomAnd.hcom.bank r).cap = (hs₀.hcomAnd.hcom.bank r).cap ∧
        (hs.hcomAnd.hcom.bank r).comDelivered = (hs₀.hcomAnd.hcom.bank r).comDelivered ∧
        (hs.hcomAnd.hcom.bank r).opened = (hs₀.hcomAnd.hcom.bank r).opened ∧
        (hs.hcomAnd.hcom.bank r).openDelivered = (hs₀.hcomAnd.hcom.bank r).openDelivered ∧
        (hs.hcomAnd.hcom.bank r).aborted = (hs₀.hcomAnd.hcom.bank r).aborted ∧
        ∀ id, ((hs.hcomAnd.hcom.bank r).bits id).isSome =
          ((hs₀.hcomAnd.hcom.bank r).bits id).isSome) ∧
      (∀ mId, (hs.mulSlots mId).req = (hs₀.mulSlots mId).req ∧
        (hs.mulSlots mId).shares.isSome = (hs₀.mulSlots mId).shares.isSome ∧
        (hs.mulSlots mId).outCommitted = (hs₀.mulSlots mId).outCommitted ∧
        (hs.mulSlots mId).delivered = (hs₀.mulSlots mId).delivered ∧
        (hs.mulSlots mId).aborted = (hs₀.mulSlots mId).aborted) := by
  dsimp only [liftEdge]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
  | none =>
    exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | some r0 =>
    refine ⟨rfl, ?_, rfl, fun r => ?_, fun mId => ⟨rfl, Option.isSome_map, rfl, rfl, rfl⟩⟩
    · dsimp only [HComMulState.cap]
      split_ifs <;> rfl
    · dsimp only
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => by simp⟩

/-- `mkRealHMEdge` preserves `corrupt`, `andSlots`, and every bank's non-`bits` fields. -/
theorem mkRealHMEdge_meta (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) (e : Fin (pairCount n)) :
    let hs := mkRealHMEdge κ c C h₀ s sF ω e
    hs.corrupt = (s.hm e).corrupt ∧
      hs.cap = (s.hm e).cap ∧
      hs.hcomAnd.andSlots = (s.hm e).hcomAnd.andSlots ∧
      (∀ r, (hs.hcomAnd.hcom.bank r).cap = ((s.hm e).hcomAnd.hcom.bank r).cap ∧
        (hs.hcomAnd.hcom.bank r).comDelivered = ((s.hm e).hcomAnd.hcom.bank r).comDelivered ∧
        (hs.hcomAnd.hcom.bank r).opened = ((s.hm e).hcomAnd.hcom.bank r).opened ∧
        (hs.hcomAnd.hcom.bank r).openDelivered = ((s.hm e).hcomAnd.hcom.bank r).openDelivered ∧
        (hs.hcomAnd.hcom.bank r).aborted = ((s.hm e).hcomAnd.hcom.bank r).aborted ∧
        ∀ id, ((hs.hcomAnd.hcom.bank r).bits id).isSome =
          (((s.hm e).hcomAnd.hcom.bank r).bits id).isSome) ∧
      (∀ mId, (hs.mulSlots mId).req = ((s.hm e).mulSlots mId).req ∧
        (hs.mulSlots mId).shares.isSome = ((s.hm e).mulSlots mId).shares.isSome ∧
        (hs.mulSlots mId).outCommitted = ((s.hm e).mulSlots mId).outCommitted ∧
        (hs.mulSlots mId).delivered = ((s.hm e).mulSlots mId).delivered ∧
        (hs.mulSlots mId).aborted = ((s.hm e).mulSlots mId).aborted) :=
  liftEdge_meta κ c C h₀ s sF ω e (s.hm e)

/-- `mkRealHMEdge` leaves edges not containing `h₀` unchanged. -/
private theorem mkRealHMEdge_of_not_incident (κ c : ℕ) (C : Finset (Fin n)) {h₀ : Fin n}
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) {e : Fin (pairCount n)}
    (h0 : h₀ ≠ pair0 e) (h1 : h₀ ≠ pair1 e) :
    mkRealHMEdge κ c C h₀ s sF ω e = s.hm e := by
  simp [mkRealHMEdge, liftEdge, pairIndex_of_ne (pair0_ne_pair1 e) h0 h1]

/-- `pairReply` on `mkRealHMEdge` matches `s.hm` for every non-`queryMul` input. -/
theorem pairReply_mkRealHM_ne_mul (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    {i j : Fin n} (hne : i ≠ j) (x : HComMulInput) (hx : ∀ m, x ≠ .queryMul m) :
    pairReply (mkRealHMEdge κ c C h₀ s sF ω) i j hne x = pairReply s.hm i j hne x := by
  obtain ⟨_, hcap, hand, hbk, _⟩ := mkRealHMEdge_meta κ c C h₀ s sF ω (findPair i j hne)
  obtain ⟨_, hcd, hop, hod, hab, _⟩ := hbk (1 - pairRoleOf i j)
  cases x with
  | commit _ _ | openLin _ =>
    dsimp only [pairReply, HComMulState.stepInput, HComMulState.stepHComAnd,
      HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    split_ifs <;> rfl
  | proveAnd _ _ _ =>
    dsimp only [pairReply, HComMulState.stepInput, HComMulState.stepHComAnd,
      HComAndState.stepInput]
    split_ifs <;> rfl
  | reqMul _ _ =>
    dsimp only [pairReply, HComMulState.stepInput]
    split_ifs <;> rfl
  | queryCommit id =>
    simp only [pairReply, HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepReceiver, hcap, hcd, hab]
    split_ifs <;> rfl
  | queryOpen ids =>
    simp only [pairReply, HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepReceiver, hcap, hop, hod, hab]
    cases ((s.hm (findPair i j hne)).hcomAnd.hcom.bank (1 - pairRoleOf i j)).opened ids <;>
      split_ifs <;> rfl
  | queryAnd a b d =>
    simp only [pairReply, HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      hcap, hand, hab]
    cases (s.hm (findPair i j hne)).hcomAnd.andSlots (1 - pairRoleOf i j) d <;>
      dsimp only <;> split_ifs <;> rfl
  | queryMul m => exact absurd rfl (hx m)

/-- `authGMWExtractMulShare` on `pairReply ... (.queryMul mId)` preserves `isSome` under
`mkRealHMEdge`. -/
theorem extractMulShare_mkRealHM_isSome (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    {i j : Fin n} (hne : i ≠ j) (mId : ℕ) :
    (authGMWExtractMulShare
        (pairReply (mkRealHMEdge κ c C h₀ s sF ω) i j hne (.queryMul mId))).isSome =
      (authGMWExtractMulShare (pairReply s.hm i j hne (.queryMul mId))).isSome := by
  obtain ⟨_, hcap, _, _, hmul⟩ := mkRealHMEdge_meta κ c C h₀ s sF ω (findPair i j hne)
  obtain ⟨_, hsh, _, hdel, hab⟩ := hmul mId
  dsimp only [pairReply, HComMulState.stepInput]
  rw [hcap, hdel, hab]
  split_ifs <;> try rfl
  all_goals
    cases h1 : ((mkRealHMEdge κ c C h₀ s sF ω (findPair i j hne)).mulSlots mId).shares <;>
      cases h2 : ((s.hm (findPair i j hne)).mulSlots mId).shares <;>
      simp [h1, h2, authGMWExtractMulShare] at hsh ⊢

/-- Exact characterization of `authGMWExtractMulShare (pairReply hm i j hne (.queryMul mId))`. -/
theorem extractMulShare_eq_some_iff {hm : PairMap n} {i j : Fin n} (hne : i ≠ j)
    {mId : ℕ} {b : Bool} :
    authGMWExtractMulShare (pairReply hm i j hne (.queryMul mId)) = some b ↔
      mId < (hm (findPair i j hne)).cap ∧
        ((hm (findPair i j hne)).mulSlots mId).delivered (pairRoleOf i j) = true ∧
        ∃ uv, ((hm (findPair i j hne)).mulSlots mId).shares = some uv ∧
          roleShare (pairRoleOf i j) uv = b := by
  dsimp only [pairReply, HComMulState.stepInput]
  by_cases h1 : mId < (hm (findPair i j hne)).cap
  · rw [ite_eq_left h1]
    by_cases h2 : ((hm (findPair i j hne)).mulSlots mId).delivered (pairRoleOf i j) = true
    · rw [ite_eq_left h2]
      by_cases h3 : pairRoleOf i j = 0 <;>
        cases ((hm (findPair i j hne)).mulSlots mId).shares <;>
        simp_all [authGMWExtractMulShare, roleShare]
    · rw [ite_eq_right h2]
      split_ifs <;> simp [authGMWExtractMulShare, h2]
  · rw [ite_eq_right h1]
    simp [authGMWExtractMulShare, h1]

/-- Exact characterization of `authGMWExtractMulShare` on `mkRealHMEdge` when `s.hm` yields `some`.
-/
theorem extractMulShare_mkRealHM_of_some (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    {i j : Fin n} (hne : i ≠ j) {mId : ℕ} {b : Bool}
    (hb : authGMWExtractMulShare (pairReply s.hm i j hne (.queryMul mId)) = some b) :
    authGMWExtractMulShare
        (pairReply (mkRealHMEdge κ c C h₀ s sF ω) i j hne (.queryMul mId)) =
      some (pairMulShare (mkRealHMEdge κ c C h₀ s sF ω) i j hne mId) := by
  obtain ⟨hlt, hdel, uv, huv, _⟩ := (extractMulShare_eq_some_iff hne).mp hb
  obtain ⟨_, hcap, _, _, hmul⟩ := mkRealHMEdge_meta κ c C h₀ s sF ω (findPair i j hne)
  obtain ⟨_, hsh, _, hdel', _⟩ := hmul mId
  rw [huv, Option.isSome_some] at hsh
  obtain ⟨uv', huv'⟩ := Option.isSome_iff_exists.mp hsh
  refine (extractMulShare_eq_some_iff hne).mpr ⟨hcap ▸ hlt, hdel' ▸ hdel, uv', huv', ?_⟩
  exact (pairMulShare_eq_of_shares hne huv').symm

/-- `pairMulShare` on `mkRealHMEdge` for the pivot equals `realMulShare0`. -/
theorem pairMulShare_mkRealHM_pivot (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    {k : Fin n} (hne : h₀ ≠ k) (mId : ℕ) :
    pairMulShare (mkRealHMEdge κ c C h₀ s sF ω) h₀ k hne mId =
      realMulShare0 κ c C h₀ s sF ω hne mId := by
  dsimp only [pairMulShare, mkRealHMEdge, liftEdge, realMulShare0, realEdgeMulShare0]
  rw [pairIndex_findPair_self hne]
  dsimp only
  cases ((s.hm (findPair h₀ k hne)).mulSlots mId).shares <;> rfl

/-- `pairMulShare` on `mkRealHMEdge` for a non-pivot `i ≠ h₀` toward `j ≠ h₀` equals `s.hm`. -/
theorem pairMulShare_mkRealHM_of_ne_pivot (κ c : ℕ) (C : Finset (Fin n)) {h₀ i j : Fin n}
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (hne : i ≠ j) (hi : i ≠ h₀) (hj : j ≠ h₀) (mId : ℕ) :
    pairMulShare (mkRealHMEdge κ c C h₀ s sF ω) i j hne mId = pairMulShare s.hm i j hne mId := by
  have hat := pairAt_findPair hne
  have h0 : h₀ ≠ pair0 (findPair i j hne) := by
    dsimp only [pair0]
    rw [hat]
    dsimp only [orderedPair]
    split_ifs <;> first | exact hi.symm | exact hj.symm
  have h1 : h₀ ≠ pair1 (findPair i j hne) := by
    dsimp only [pair1]
    rw [hat]
    dsimp only [orderedPair]
    split_ifs <;> first | exact hi.symm | exact hj.symm
  simp only [pairMulShare, mkRealHMEdge_of_not_incident κ c C s sF ω h0 h1]

/-- `pairMulShare` on `mkRealHMEdge` for a non-pivot peer `k` toward `h₀` on a non-`input`,
non-`pad 1` session (or for any `k ∈ C`) equals `s.hm`. -/
theorem pairMulShare_mkRealHM_peer_eq (κ c : ℕ) (C : Finset (Fin n)) {h₀ k : Fin n}
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (hne : k ≠ h₀) (mId : ℕ)
    (hok : k ∈ C ∨ ((decodeMulId κ mId).2 ≠ .input ∧ (decodeMulId κ mId).2 ≠ .pad 1)) :
    pairMulShare (mkRealHMEdge κ c C h₀ s sF ω) k h₀ hne mId = pairMulShare s.hm k h₀ hne mId := by
  have hfp : findPair k h₀ hne = findPair h₀ k hne.symm := findPair_comm hne.symm
  have hr : pairRoleOf k h₀ = 1 - pairRoleOf h₀ k := pairRoleOf_comm hne.symm
  dsimp only [pairMulShare, mkRealHMEdge, liftEdge]
  rw [hfp, pairIndex_findPair_self hne.symm, hr]
  dsimp only
  cases hs : ((s.hm (findPair h₀ k hne.symm)).mulSlots mId).shares with
  | none => rfl
  | some uv =>
    dsimp only [Option.map_some, realMulShares]
    rw [edgeParty_findPair_other hne.symm]
    rcases hok with hkC | ⟨hni, hnp⟩
    · simp [hkC]
    · by_cases hkC : k ∈ C
      · simp [hkC]
      · simp only [hkC, not_false_eq_true, ↓reduceIte]
        cases hd : (decodeMulId κ mId).2 with
        | input => exact absurd hd hni
        | pad r =>
          have hr1 : r ≠ 1 := fun h => hnp (by rw [hd, h])
          simp [hr1]
        | ab | ba | sacAY _ | sacYA _ => simp

/-- `sacCommitCoinOk` is preserved by `mkRealMH` when `syncVerified` agrees. -/
theorem sacCommitCoinOk_mkRealMH (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (w t : ℕ) (i : Fin n) {p₁ p₂ : AuthGMWPartyState n} (hsv : p₁.syncVerified = p₂.syncVerified) :
    sacCommitCoinOk κ w t i p₁ (mkRealMH κ c C h₀ s sF ω) = sacCommitCoinOk κ w t i p₂ s.mh := by
  simp only [sacCommitCoinOk, authGMWAllSyncVerified, hsv, mhReply_mkRealMH]

/-- `sacOpenCoinOk` is preserved by `mkRealMH`. -/
theorem sacOpenCoinOk_mkRealMH (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) (w t : ℕ) (i : Fin n) :
    sacOpenCoinOk κ w t i (mkRealMH κ c C h₀ s sF ω) = sacOpenCoinOk κ w t i s.mh := by
  simp only [sacOpenCoinOk, mhReply_mkRealMH]

/-- `syncChalReady` is preserved by `mkRealMH` and `mkRealHMEdge`. -/
theorem syncChalReady_mkReal (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (sk : AuthGMWSyncKey n) (hne : sk.verifier ≠ sk.sender) :
    syncChalReady κ sk hne (mkRealMH κ c C h₀ s sF ω) (mkRealHMEdge κ c C h₀ s sF ω) =
      syncChalReady κ sk hne s.mh s.hm := by
  simp only [syncChalReady, mhReply_mkRealMH,
    pairReply_mkRealHM_ne_mul κ c C h₀ s sF ω hne (.queryCommit _) (fun _ h => by cases h)]

/-- `syncVerReady` is preserved by `mkRealMH` and `mkRealHMEdge`. -/
theorem syncVerReady_mkReal (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (sk : AuthGMWSyncKey n) (hne : sk.verifier ≠ sk.sender) (ch z : Bool) :
    syncVerReady κ sk hne ch z (mkRealMH κ c C h₀ s sF ω) (mkRealHMEdge κ c C h₀ s sF ω) =
      syncVerReady κ sk hne ch z s.mh s.hm := by
  simp only [syncVerReady, mhReply_mkRealMH,
    pairReply_mkRealHM_ne_mul κ c C h₀ s sF ω hne (.queryOpen _) (fun _ h => by cases h)]

/-- `checkPeerWirePure` is preserved by `mkRealMH` and `mkRealHMEdge` when `syncVerified` agrees. -/
theorem checkPeerWirePure_mkReal (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    {i j : Fin n} (hne : i ≠ j) {p₁ p₂ : AuthGMWPartyState n}
    (hsv : p₁.syncVerified = p₂.syncVerified) (w : ℕ) (op : AuthGMWWireOp n) :
    checkPeerWirePure κ i j hne p₁ (mkRealMH κ c C h₀ s sF ω) (mkRealHMEdge κ c C h₀ s sF ω) w op =
      checkPeerWirePure κ i j hne p₂ s.mh s.hm w op := by
  have hall : ∀ k, authGMWAllSyncVerified κ p₁ j i k w = authGMWAllSyncVerified κ p₂ j i k w :=
    fun k => by simp only [authGMWAllSyncVerified, hsv]
  dsimp only [checkPeerWirePure]
  rw [hall .share]
  by_cases hs : (!authGMWAllSyncVerified κ p₂ j i .share w) = true
  · rw [ite_eq_left hs, ite_eq_left hs]
  · rw [ite_eq_right hs, ite_eq_right hs]
    cases op with
    | input owner =>
      simp only [mhReply_mkRealMH,
        pairReply_mkRealHM_ne_mul κ c C h₀ s sF ω hne (.queryOpen _) (fun _ h => by cases h)]
    | gate g =>
      cases g with
      | and _ _ =>
        simp only [hall .locAnd, hall .cross, mhReply_mkRealMH,
          pairReply_mkRealHM_ne_mul κ c C h₀ s sF ω hne (.queryAnd _ _ _) (fun _ h => by cases h),
          pairReply_mkRealHM_ne_mul κ c C h₀ s sF ω hne (.queryOpen _) (fun _ h => by cases h)]
      | const _ | not _ | xor _ _ =>
        simp only [mpGMWGateOpen, mhReply_mkRealMH]

/-- `authGMWAllOpenStarted` is preserved by `mkRealSnap`. -/
theorem allOpenStarted_mkReal (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) (w : ℕ) (r : Fin n) :
    authGMWAllOpenStarted C (mkRealSnap κ c C h₀ s sF ω).st w r =
      authGMWAllOpenStarted C s.st w r := by
  dsimp only [authGMWAllOpenStarted, mkRealSnap, mkRealParty]
  congr 1
  funext k
  by_cases hk : k ∈ C
  · simp [hk]
  · by_cases h0 : k = h₀
    · subst h0
      simp [hk]
    · simp [hk, h0]

/-- `authGMWSyncLocalBit` of `mkRealParty ... h₀` equals `realSyncLocalBit0`. -/
theorem syncLocalBit_mkRealParty_pivot (κ c : ℕ) {C : Finset (Fin n)} {h₀ : Fin n} (hh0 : h₀ ∉ C)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (w : ℕ) (v : Fin n) (k : AuthGMWSyncKind) :
    authGMWSyncLocalBit (mkRealParty κ c C h₀ s sF ω h₀) w v k =
      realSyncLocalBit0 κ c C h₀ s sF ω w v k := by
  cases k <;> simp [authGMWSyncLocalBit, mkRealParty, hh0, realSyncLocalBit0]

/-- `realMHBit0` on a sync data slot equals `realSyncLocalBit0`. -/
theorem realMHBit0_syncData (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (w : ℕ) (v : Fin n) {k : AuthGMWSyncKind} (hk : k.inBounds κ) :
    realMHBit0 κ c C h₀ s sF ω (mpGMWMultiSlot n κ w (k.multiSlot v)) =
      realSyncLocalBit0 κ c C h₀ s sF ω w v k := by
  dsimp only [realMHBit0]
  rw [decodeMultiSlot_encode (syncKind_multiSlot_inBounds hk)]
  cases k <;> rfl

/-- `realPairBit0` on a sync data slot equals `realSyncLocalBit0`. -/
theorem realPairBit0_syncData (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (e : Fin (pairCount n)) (r0 : Fin 2) (w : ℕ) {k : AuthGMWSyncKind} (hk : k.inBounds κ) :
    realPairBit0 κ c C h₀ s sF ω e r0 (mpGMWPairSlot κ w k.pairSlot) =
      realSyncLocalBit0 κ c C h₀ s sF ω w (edgeParty e (1 - r0)) k := by
  dsimp only [realPairBit0]
  rw [decodePairSlot_encode (syncKind_pairSlot_inBounds hk)]
  cases k <;> rfl

/-- `realPairBit0` on `mulIdOutSlot mid` equals `realEdgeMulShare0` at `mpGMWMulId κ w mid`. -/
theorem realPairBit0_mulOut (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    (e : Fin (pairCount n)) (r0 : Fin 2) (w : ℕ) {mid : AuthGMWMulId} (hm : mid.inBounds κ) :
    realPairBit0 κ c C h₀ s sF ω e r0 (mpGMWPairSlot κ w (mulIdOutSlot mid)) =
      realEdgeMulShare0 κ c C h₀ s sF ω e r0 (mpGMWMulId κ w mid) := by
  dsimp only [realPairBit0]
  rw [decodePairSlot_encode (mulIdOutSlot_inBounds hm)]
  cases mid <;> rfl

/-- `canFinalizePure` holds iff `partyCanFinalizePure` holds for every party `i`. -/
theorem canFinalizePure_eq_true_iff (κ c : ℕ) (C : Finset (Fin n))
    (st : AuthGMWHybridState n) (mh : MultiHComState n) (hm : PairMap n)
    (w : ℕ) (op : AuthGMWWireOp n) :
    canFinalizePure κ c C st mh hm w op = true ↔
      ∀ i : Fin n, partyCanFinalizePure κ c C i (st.party i) mh hm w op = true := by
  have haux : ∀ (l : List (Fin n)) (init : Bool),
      l.foldl (fun ok i => ok && partyCanFinalizePure κ c C i (st.party i) mh hm w op) init = true ↔
        init = true ∧ ∀ i ∈ l, partyCanFinalizePure κ c C i (st.party i) mh hm w op = true := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons i rest ih =>
      intro init
      simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons]
      constructor
      · rintro ⟨⟨h0, hi⟩, hr⟩
        exact ⟨h0, fun k hk => hk.elim (fun e => e ▸ hi) (hr k)⟩
      · rintro ⟨h0, hall⟩
        exact ⟨⟨h0, hall i (.inl rfl)⟩, fun k hk => hall k (.inr hk)⟩
  simpa [canFinalizePure] using haux (List.finRange n) true

/-- `corruptMulDelta` equals `parityOn C` of each corrupt party's local residual. -/
private theorem corruptMulDelta_eq_parityOn_C (C : Finset (Fin n)) (x y z : Fin n → Bool)
    (hm : PairMap n) (m1 m2 : ℕ) :
    corruptMulDelta C x y z hm m1 m2 =
      parityOn C fun k =>
        z k ^^ ((x k && y k) ^^ xorPeers k (corruptExpectedCross C x y hm m1 m2 k)) := by
  rw [parityOn_eq_sum]
  change ((List.finRange n).filter (· ∈ C)).foldl (fun acc k =>
    acc + (z k ^^ ((x k && y k) ^^ xorPeers k (corruptExpectedCross C x y hm m1 m2 k)))) 0 = _
  rw [← List.foldl_map, ← List.sum_eq_foldl,
    ← List.sum_toFinset _ ((List.nodup_finRange n).filter _)]
  congr 1
  ext k
  simp

/-- `corruptMulDelta` is `false` when `C = ∅`. -/
theorem corruptMulDelta_empty (x y z : Fin n → Bool) (hm : PairMap n) (m1 m2 : ℕ) :
    corruptMulDelta ∅ x y z hm m1 m2 = false := by
  rw [corruptMulDelta_eq_parityOn_C, parityOn_eq_sum, Finset.sum_empty]
  rfl

/-- `corruptMulDelta` equals the global multiplicative error
`parityOn univ z ^^ (parityOn univ x && parityOn univ y)` whenever `x, y, z` agree with the
simulator's corrupt-party shares, every honest party's `z h` equals its diagonal-plus-cross share,
and every pair `(i, j)` with at least one honest endpoint satisfies the pairwise multiplication
equation. -/
theorem corruptMulDelta_eq_parity (C : Finset (Fin n))
    (xS yS zS x y z : Fin n → Bool) (hm : PairMap n) (m1 m2 : ℕ)
    (hCross : Fin n → Fin n → Bool)
    (hxC : ∀ k ∈ C, xS k = x k) (hyC : ∀ k ∈ C, yS k = y k) (hzC : ∀ k ∈ C, zS k = z k)
    (hHon : ∀ h ∉ C, z h = ((x h && y h) ^^ xorPeers h (hCross h)))
    (hHH : ∀ i j : Fin n, i ∉ C → j ∉ C → i < j →
      (hCross i j ^^ hCross j i) = ((x i && y j) ^^ (y i && x j)))
    (hHC : ∀ h k : Fin n, h ∉ C → k ∈ C → ∀ hne : k ≠ h,
      (hCross h k ^^ (pairMulShare hm k h hne m1 ^^ pairMulShare hm k h hne m2)) =
        ((x h && y k) ^^ (y h && x k))) :
    corruptMulDelta C xS yS zS hm m1 m2 =
      (parityOn Finset.univ z ^^ (parityOn Finset.univ x && parityOn Finset.univ y)) := by
  let cr : Fin n → Fin n → Bool := fun i j =>
    if i ∈ C then corruptExpectedCross C x y hm m1 m2 i j else hCross i j
  have hbilin : parityOn Finset.univ (fun i => (x i && y i) ^^ xorPeers i (cr i)) =
      (parityOn Finset.univ x && parityOn Finset.univ y) := by
    refine parityOn_and_eq_diag_xor_cross x y cr fun i j hij => ?_
    have hne : i ≠ j := ne_of_lt hij
    by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
    · simp [cr, corruptExpectedCross, hi, hj, hne, hne.symm, hij, not_lt.mpr (le_of_lt hij)]
    · have h := hHC j i hj hi hne
      simp only [cr, corruptExpectedCross, hi, hj, dite_eq_left hne, ↓reduceIte]
      rw [Bool.xor_comm, h, Bool.and_comm (x j), Bool.and_comm (y j), Bool.xor_comm]
    · have h := hHC i j hi hj hne.symm
      simpa only [cr, corruptExpectedCross, hi, hj, dite_eq_left hne.symm, ↓reduceIte] using h
    · simpa only [cr, hi, hj, ↓reduceIte] using hHH i j hi hj hij
  rw [← hbilin, corruptMulDelta_eq_parityOn_C]
  simp only [parityOn_eq_sum, ← Bool.add_eq_xor]
  rw [← Finset.sum_add_distrib]
  have hsub : C ⊆ Finset.univ := Finset.subset_univ C
  symm
  refine (Finset.sum_subset hsub fun h _ hh => ?_).symm.trans ?_
  · have hzh := hHon h hh
    simp only [cr, hh, ↓reduceIte, hzh]
    exact Bool.xor_self _
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [cr, hk, ↓reduceIte, hxC k hk, hyC k hk, hzC k hk]
    congr 2
    refine xorPeers_congr fun j hjk => ?_
    dsimp only [corruptExpectedCross]
    by_cases hj : j ∈ C
    · simp [hjk.symm, hj, hxC k hk, hyC k hk, hxC j hj, hyC j hj]
    · simp [hjk.symm, hj]

/-- `corruptMulDelta` depends only on `x, y, z` on `C` and `pairMulShare` from `k ∈ C` to `h ∉ C`.
-/
theorem corruptMulDelta_congr (C : Finset (Fin n)) {x₁ x₂ y₁ y₂ z₁ z₂ : Fin n → Bool}
    {hm₁ hm₂ : PairMap n} (m1 m2 : ℕ)
    (hx : ∀ k ∈ C, x₁ k = x₂ k) (hy : ∀ k ∈ C, y₁ k = y₂ k) (hz : ∀ k ∈ C, z₁ k = z₂ k)
    (hm : ∀ k ∈ C, ∀ h ∉ C, ∀ hne : k ≠ h,
      pairMulShare hm₁ k h hne m1 = pairMulShare hm₂ k h hne m1 ∧
      pairMulShare hm₁ k h hne m2 = pairMulShare hm₂ k h hne m2) :
    corruptMulDelta C x₁ y₁ z₁ hm₁ m1 m2 = corruptMulDelta C x₂ y₂ z₂ hm₂ m1 m2 := by
  rw [corruptMulDelta_eq_parityOn_C, corruptMulDelta_eq_parityOn_C]
  refine parityOn_congr fun k hk => ?_
  rw [hx k hk, hy k hk, hz k hk]
  congr 2
  refine xorPeers_congr fun j hjk => ?_
  dsimp only [corruptExpectedCross]
  rw [dite_eq_left hjk.symm, dite_eq_left hjk.symm]
  by_cases hj : j ∈ C
  · simp [hj, hx k hk, hy k hk, hx j hj, hy j hj]
  · obtain ⟨h1, h2⟩ := hm k hk j hj hjk.symm
    simp [hj, h1, h2]

end Reconstruct

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
