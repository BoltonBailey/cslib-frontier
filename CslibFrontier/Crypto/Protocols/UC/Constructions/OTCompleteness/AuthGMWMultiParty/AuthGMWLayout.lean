/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMul
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHCom
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Slot Layout, Parity/Sacrifice Algebra, and Share Checks for General `n`-Party `authGMWProtocol`

Defines the disjoint `fMultiHCom n` and pairwise `fHComMul` slot/session layout, polynomial
capacity schedules, cross-functionality sync keys, global `(κ + 1)`-round sacrificing
multiplication-check opening lists, Boolean-ring parity/sacrifice soundness identities, and
share-algebra steps consumed by `AuthGMWProtocol.lean`, `AuthGMWHonest.lean`, and
`AuthGMWCollusion.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.xorPeers`: executable peer XOR helper bridged to `Cslib.parityOn`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSyncKind`, `AuthGMWSyncKey`, `AuthGMWMultiSlot`,
  `AuthGMWPairSlot`, `AuthGMWMulId`, `authGMWMultiCap`, `authGMWPairCap`, `mpGMWMultiSlot`,
  `mpGMWPairSlot`, `mpGMWMulId`, `mpGMWSacCoinIds`, `mpGMWSacDIds`, `mpGMWSacVIds`,
  `mpGMWSpecIn`, `mpGMWSpecAB`, `mpGMWSpecBA`, `mpGMWSpecPad`, `mpGMWSpecSacAY`,
  `mpGMWSpecSacYA`: sync keys, capacities, disjoint slots, and multiplication specs.

## Main results

* `Cslib.Crypto.Protocols.UC.xorPeers_eq_parityOn`, `parityOn_and_eq_diag_xor_cross`,
  `parityOn_sacrifice_eq`, `sacrifice_soundness_pmf`: Boolean-ring parity bridge, bilinear AND
  identity, sacrificing-check cancellation, and exact `2^{-m}` soundness bound.
* `Cslib.Crypto.Protocols.UC.authGMWMultiCap_polynomiallyBounded`,
  `authGMWPairCap_polynomiallyBounded`, `mpGMWMultiSlot_lt`, `mpGMWPairSlot_lt`, `mpGMWMulId_lt`,
  `mpGMWMultiSlot_inj`, `mpGMWPairSlot_inj`, `mpGMWMulId_inj`, `mpGMWSpecIn_inBounds`,
  `mpGMWSpecAB_inBounds`, `mpGMWSpecBA_inBounds`, `mpGMWSpecPad_inBounds`,
  `mpGMWSpecSacAY_inBounds`, `mpGMWSpecSacYA_inBounds`: capacity closure, bounds, and
  full-parameter injectivity.
* `Cslib.Crypto.Protocols.UC.honestInputShares_correct`, `honestLinGateShares_correct`,
  `honestAndGateShares_correct`, `honestOpen_reconstruct_eq`, `honestSyncCheck_eq`,
  `honestSacrificeOpenings_eq`: share-algebra and opening-check steps.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Peer XOR bridge, bilinear AND identity, and sacrificing-check soundness -/

/-- Executable XOR of `f j` across all peers `j : Fin n` distinct from `i`. -/
@[expose] def xorPeers {n : ℕ} (i : Fin n) (f : Fin n → Bool) : Bool :=
  ((List.finRange n).filter (· ≠ i)).foldl (fun acc j => acc ^^ f j) false

/-- Bridge from executable `xorPeers i f` to `Cslib.parityOn (Finset.univ.erase i) f`. -/
theorem xorPeers_eq_parityOn {n : ℕ} (i : Fin n) (f : Fin n → Bool) :
    xorPeers i f = parityOn (Finset.univ.erase i) f := by
  rw [parityOn_eq_sum]
  change ((List.finRange n).filter (· ≠ i)).foldl (fun acc j => acc + f j) 0 = _
  rw [← List.foldl_map, ← List.sum_eq_foldl,
    ← List.sum_toFinset _ ((List.nodup_finRange n).filter _)]
  congr 1
  ext j
  simp

/-- `xorPeers` congruence on peers `j ≠ i`. -/
theorem xorPeers_congr {n : ℕ} {i : Fin n} {f g : Fin n → Bool} (h : ∀ j, j ≠ i → f j = g j) :
    xorPeers i f = xorPeers i g := by
  rw [xorPeers_eq_parityOn, xorPeers_eq_parityOn]
  exact parityOn_congr fun j hj => h j (Finset.mem_erase.mp hj).1

/-- Shifting `f` at a single peer `k ≠ i` by `d` shifts `xorPeers i f` by `d`. -/
theorem xorPeers_update_xor {n : ℕ} {i k : Fin n} (hki : k ≠ i) (f : Fin n → Bool) (d : Bool) :
    xorPeers i (Function.update f k (f k ^^ d)) = (xorPeers i f ^^ d) := by
  rw [xorPeers_eq_parityOn, xorPeers_eq_parityOn, parityOn_eq_sum, parityOn_eq_sum]
  have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ f hmem, Function.update_self]
  have hrest : ∑ x ∈ (Finset.univ.erase i).erase k, Function.update f k (f k ^^ d) x =
      ∑ x ∈ (Finset.univ.erase i).erase k, f x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
  rw [hrest, Bool.add_eq_xor, Bool.add_eq_xor]
  cases f k <;> cases d <;> cases ∑ x ∈ (Finset.univ.erase i).erase k, f x <;> rfl

private theorem sum_erase_eq_sum_lt_pair {n : ℕ} (g : Fin n → Fin n → Bool) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (g i j + g j i) := by
  have hsplit : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, g i j) =
      (∑ j ∈ Finset.univ.filter (i < ·), g i j) +
        (∑ j ∈ Finset.univ.filter (· < i), g i j) := fun i => by
    rw [← Finset.sum_union]
    · congr 1
      ext j
      simp [lt_or_lt_iff_ne, eq_comm]
    · rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      exact lt_asymm h1 h2
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), g i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), g j i := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  simp_rw [hsplit, Finset.sum_add_distrib, hswap]

/-- General `n`-party bilinear Boolean identity for additive-share multiplication: if each
unordered pair `(i, j)` with `i < j` holds cross-term shares `c i j ^^ c j i =
(a i && b j) ^^ (b i && a j)`, then `parityOn Finset.univ` of the combined shares
`(a i && b i) ^^ xorPeers i (c i)` equals `parityOn Finset.univ a && parityOn Finset.univ b`. -/
theorem parityOn_and_eq_diag_xor_cross {n : ℕ} (a b : Fin n → Bool) (c : Fin n → Fin n → Bool)
    (hcross : ∀ i j : Fin n, i < j → (c i j ^^ c j i) = ((a i && b j) ^^ (b i && a j))) :
    parityOn Finset.univ (fun i => (a i && b i) ^^ xorPeers i (c i)) =
      (parityOn Finset.univ a && parityOn Finset.univ b) := by
  simp only [xorPeers_eq_parityOn, parityOn_eq_sum, ← Bool.add_eq_xor, ← Bool.mul_eq_and]
  rw [Finset.sum_add_distrib, Finset.sum_mul_sum]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, a i * b j) =
      (∑ i : Fin n, a i * b i) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, a i * b j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      (Finset.add_sum_erase Finset.univ (fun j => a i * b j) (Finset.mem_univ i)).symm
  rw [hdiag, sum_erase_eq_sum_lt_pair c, sum_erase_eq_sum_lt_pair (fun i j => a i * b j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hc := hcross i j hij
  simp only [← Bool.add_eq_xor, ← Bool.mul_eq_and] at hc
  rw [hc, mul_comm (b i) (a j)]

/-- Global sacrificing multiplication-check identity over `Fin n`: for arbitrary committed shares
`x, y, z, a, c : Fin n → Bool` and public challenge `e : Bool`, setting
`d := parityOn Finset.univ (fun i => a i ^^ (e && x i))`, the XOR of all parties' check openings
`v_i := c i ^^ (e && z i) ^^ (d && y i)` equals `Δc ^^ (e && Δz)`, where
`Δz := parityOn univ z ^^ (parityOn univ x && parityOn univ y)` and
`Δc := parityOn univ c ^^ (parityOn univ a && parityOn univ y)`. -/
theorem parityOn_sacrifice_eq {n : ℕ} (x y z a c : Fin n → Bool) (e : Bool) :
    let d : Bool := parityOn Finset.univ fun i => a i ^^ (e && x i)
    let Δz : Bool := parityOn Finset.univ z ^^ (parityOn Finset.univ x && parityOn Finset.univ y)
    let Δc : Bool := parityOn Finset.univ c ^^ (parityOn Finset.univ a && parityOn Finset.univ y)
    (parityOn Finset.univ fun i => c i ^^ (e && z i) ^^ (d && y i)) = (Δc ^^ (e && Δz)) := by
  dsimp only
  simp only [parityOn_eq_sum, ← Bool.add_eq_xor, ← Bool.mul_eq_and, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  cases ∑ i : Fin n, x i <;> cases ∑ i : Fin n, y i <;> cases ∑ i : Fin n, z i <;>
    cases ∑ i : Fin n, a i <;> cases ∑ i : Fin n, c i <;> cases e <;> rfl

/-- Exact `2^{-m}` soundness bound for `m` independent uniform sacrificing challenges: whenever the
output wire carries a nonzero multiplicative error `Δz = true`, for any pre-committed round errors
`Δc : Fin m → Bool`, all `m` rounds pass with probability exactly `(2⁻¹ : ℝ≥0∞) ^ m`. -/
theorem sacrifice_soundness_pmf (m : ℕ) (Δc : Fin m → Bool) {Δz : Bool} (hz : Δz = true) :
    ((PMF.uniformOfFintype (Fin m → Bool)).map fun e =>
      decide (∀ t : Fin m, (Δc t ^^ (e t && Δz)) = false)) true = (2⁻¹ : ℝ≥0∞) ^ m := by
  subst hz
  rw [PMF.map_apply]
  have hiff : ∀ e : Fin m → Bool,
      (true = decide (∀ t : Fin m, (Δc t ^^ (e t && true)) = false)) ↔ e = Δc := fun e => by
    constructor
    · intro h
      have hall : ∀ t : Fin m, (Δc t ^^ (e t && true)) = false :=
        of_decide_eq_true h.symm
      funext t
      have ht := hall t
      cases h1 : Δc t <;> cases h2 : e t <;> simp [h1, h2] at ht ⊢
    · rintro rfl
      symm
      exact decide_eq_true fun t => by cases e t <;> rfl
  rw [tsum_eq_single Δc]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_pi, ENNReal.inv_pow]
  · intro e hne
    rw [ite_eq_right (fun h => hne ((hiff e).mp h))]

/-! ### Sync keys, capacities, and disjoint slot/session layout -/

/-- Slot families synchronized between `fMultiHCom n` and pairwise `fHComMul` banks. -/
inductive AuthGMWSyncKind : Type
  | share
  | locAnd
  | cross
  | sacMask (sacRound : ℕ)
  deriving DecidableEq, Repr

/-- Canonical injective index for `AuthGMWSyncKind`. -/
@[expose] def AuthGMWSyncKind.toNat : AuthGMWSyncKind → ℕ
  | .share => 0
  | .locAnd => 1
  | .cross => 2
  | .sacMask r => 3 + r

/-- Validity predicate on `AuthGMWSyncKind` requiring `sacRound < κ + 1`. -/
@[expose] def AuthGMWSyncKind.inBounds (κ : ℕ) : AuthGMWSyncKind → Prop
  | .sacMask r => r < κ + 1
  | _ => True

/-- Decidable check corresponding to `AuthGMWSyncKind.inBounds`. -/
@[expose] def AuthGMWSyncKind.inBoundsBool (κ : ℕ) : AuthGMWSyncKind → Bool
  | .sacMask r => decide (r < κ + 1)
  | _ => true

private theorem syncKind_toNat_inj {k₁ k₂ : AuthGMWSyncKind} (h : k₁.toNat = k₂.toNat) :
    k₁ = k₂ := by
  cases k₁ <;> cases k₂ <;> simp only [AuthGMWSyncKind.toNat] at h <;>
    first | rfl | exact congrArg AuthGMWSyncKind.sacMask (by omega) | omega

/-- Canonical index `k.toNat` is bounded by `κ + 4` whenever `k.inBounds κ`. -/
theorem syncKind_toNat_lt {κ : ℕ} {k : AuthGMWSyncKind} (hk : k.inBounds κ) :
    k.toNat < κ + 4 := by
  cases k with
  | share | locAnd | cross => simp [AuthGMWSyncKind.toNat]
  | sacMask r =>
    simp only [AuthGMWSyncKind.inBounds] at hk
    simp only [AuthGMWSyncKind.toNat]
    omega

/-- Identifier for one cross-functionality equality-check round proving `sender`'s committed bit
in `fMultiHCom n` equals its bit in pairwise `fHComMul({sender, verifier})`. -/
structure AuthGMWSyncKey (n : ℕ) : Type where
  /-- Committing party. -/
  sender : Fin n
  /-- Verifying peer (`verifier ≠ sender`). -/
  verifier : Fin n
  /-- Slot family being synchronized. -/
  kind : AuthGMWSyncKind
  /-- Logical wire ID `< cap κ`. -/
  wire : ℕ
  /-- Cut-and-choose repetition index `< κ + 1`. -/
  round : ℕ
  deriving DecidableEq, Repr

/-- Whether a sync key is in bounds for `(κ, c)` with distinct `verifier ≠ sender`. -/
@[expose] def AuthGMWSyncKey.valid {n : ℕ} (κ c : ℕ) (sk : AuthGMWSyncKey n) : Bool :=
  decide (sk.verifier ≠ sk.sender) && decide (sk.wire < c) &&
    decide (sk.round < κ + 1) && sk.kind.inBoundsBool κ

/-- Per-wire slot roles in `fMultiHCom n`. -/
inductive AuthGMWMultiSlot (n : ℕ) : Type
  | share
  | locAnd
  | cross (peer : Fin n)
  | sacMask (t : ℕ)
  | sacProd (t : ℕ)
  | sacCoin (t : ℕ)
  | mask (verifier : Fin n) (kind : AuthGMWSyncKind) (round : ℕ)
  deriving DecidableEq, Repr

/-- Per-wire slot roles in pairwise `fHComMul`. -/
inductive AuthGMWPairSlot : Type
  | share
  | inShare
  | locAnd
  | mulAB
  | mulBA
  | cross
  | pad (rRole : Fin 2)
  | sacMask (t : ℕ)
  | sacMulAY (t : ℕ)
  | sacMulYA (t : ℕ)
  | mask (kind : AuthGMWSyncKind) (round : ℕ)
  deriving DecidableEq, Repr

/-- Per-wire multiplication session roles in pairwise `fHComMul`. -/
inductive AuthGMWMulId : Type
  | input
  | ab
  | ba
  | pad (rRole : Fin 2)
  | sacAY (t : ℕ)
  | sacYA (t : ℕ)
  deriving DecidableEq, Repr

/-- Number of `fMultiHCom n` slots allocated per logical wire `w < cap κ`. -/
@[expose] def mpGMWMultiStride (n κ : ℕ) : ℕ :=
  (n + 2) + 3 * (κ + 1) + n * (κ + 4) * (κ + 1)

/-- Dynamic `fMultiHCom n` slot capacity used by `authGMWProtocol n cap`. -/
@[expose] def authGMWMultiCap (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) : ℕ := mpGMWMultiStride n κ * cap κ

/-- `authGMWMultiCap n` preserves polynomial boundedness. -/
theorem authGMWMultiCap_polynomiallyBounded (n : ℕ) {cap : ℕ → ℕ}
    (hcap : PolynomiallyBounded cap) : PolynomiallyBounded (authGMWMultiCap n cap) := by
  unfold authGMWMultiCap mpGMWMultiStride
  fun_prop

/-- Number of pairwise `fHComMul` slots allocated per logical wire `w < cap κ`. -/
@[expose] def mpGMWPairStride (κ : ℕ) : ℕ := 8 + 3 * (κ + 1) + (κ + 4) * (κ + 1)

/-- Dynamic pairwise `fHComMul` slot capacity used by `authGMWProtocol n cap`. -/
@[expose] def authGMWPairCap (cap : ℕ → ℕ) (κ : ℕ) : ℕ := 1 + mpGMWPairStride κ * cap κ

/-- `authGMWPairCap` preserves polynomial boundedness. -/
theorem authGMWPairCap_polynomiallyBounded {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    PolynomiallyBounded (authGMWPairCap cap) := by
  unfold authGMWPairCap mpGMWPairStride
  fun_prop

/-- Number of pairwise `fHComMul` multiplication session IDs allocated per wire `w < cap κ`. -/
@[expose] def mpGMWMulStride (κ : ℕ) : ℕ := 5 + 2 * (κ + 1)

/-- Offset within one wire's `fMultiHCom n` slot block. -/
@[expose] def AuthGMWMultiSlot.offset {n : ℕ} (κ : ℕ) : AuthGMWMultiSlot n → ℕ
  | .share => 0
  | .locAnd => 1
  | .cross peer => 2 + peer.val
  | .sacMask t => (n + 2) + t
  | .sacProd t => (n + 2) + (κ + 1) + t
  | .sacCoin t => (n + 2) + 2 * (κ + 1) + t
  | .mask v k r => (n + 2) + 3 * (κ + 1) + (v.val * (κ + 4) + k.toNat) * (κ + 1) + r

/-- Physical `fMultiHCom n` slot index for wire `w` and role `sl`. -/
@[expose] def mpGMWMultiSlot (n κ w : ℕ) (sl : AuthGMWMultiSlot n) : ℕ :=
  w * mpGMWMultiStride n κ + sl.offset κ

/-- Pairwise `fHComMul` zero slot storing each honest party's constant `false` bit. -/
@[expose] def mpGMWPairZero : ℕ := 0

/-- Offset within one wire's pairwise `fHComMul` slot block. -/
@[expose] def AuthGMWPairSlot.offset (κ : ℕ) : AuthGMWPairSlot → ℕ
  | .share => 0
  | .inShare => 1
  | .locAnd => 2
  | .mulAB => 3
  | .mulBA => 4
  | .cross => 5
  | .pad rRole => 6 + rRole.val
  | .sacMask t => 8 + t
  | .sacMulAY t => 8 + (κ + 1) + t
  | .sacMulYA t => 8 + 2 * (κ + 1) + t
  | .mask k r => 8 + 3 * (κ + 1) + k.toNat * (κ + 1) + r

/-- Physical pairwise `fHComMul` slot index for wire `w` and role `sl`. -/
@[expose] def mpGMWPairSlot (κ w : ℕ) (sl : AuthGMWPairSlot) : ℕ :=
  1 + w * mpGMWPairStride κ + sl.offset κ

/-- Offset within one wire's pairwise `fHComMul` multiplication session block. -/
@[expose] def AuthGMWMulId.offset (κ : ℕ) : AuthGMWMulId → ℕ
  | .input => 0
  | .ab => 1
  | .ba => 2
  | .pad rRole => 3 + rRole.val
  | .sacAY t => 5 + t
  | .sacYA t => 5 + (κ + 1) + t

/-- Physical pairwise `fHComMul` multiplication session ID for wire `w` and role `mid`. -/
@[expose] def mpGMWMulId (κ w : ℕ) (mid : AuthGMWMulId) : ℕ :=
  w * mpGMWMulStride κ + mid.offset κ

/-- `fMultiHCom` data slot role targeted by sync parameters `(v, k)`. -/
@[expose] def AuthGMWSyncKind.multiSlot {n : ℕ} (v : Fin n) :
    AuthGMWSyncKind → AuthGMWMultiSlot n
  | .share => .share
  | .locAnd => .locAnd
  | .cross => .cross v
  | .sacMask t => .sacMask t

/-- Pairwise `fHComMul` data slot role targeted by sync kind `k`. -/
@[expose] def AuthGMWSyncKind.pairSlot : AuthGMWSyncKind → AuthGMWPairSlot
  | .share => .share
  | .locAnd => .locAnd
  | .cross => .cross
  | .sacMask t => .sacMask t

/-- `fMultiHCom` linear-opening list for sync challenge `c`. -/
@[expose] def mpGMWSyncCheckIds {n : ℕ} (κ w : ℕ) (v : Fin n) (k : AuthGMWSyncKind) (t : ℕ)
    (c : Bool) : List ℕ :=
  if c then [mpGMWMultiSlot n κ w (.mask v k t), mpGMWMultiSlot n κ w (k.multiSlot v)]
  else [mpGMWMultiSlot n κ w (.mask v k t)]

/-- Pairwise `fHComMul` linear-opening list for sync challenge `c`. -/
@[expose] def mpGMWPairCheckIds (κ w : ℕ) (k : AuthGMWSyncKind) (t : ℕ) (c : Bool) : List ℕ :=
  if c then [mpGMWPairSlot κ w (.mask k t), mpGMWPairSlot κ w k.pairSlot]
  else [mpGMWPairSlot κ w (.mask k t)]

/-- `fMultiHCom` linear-opening list verifying `share(w) = locAnd(w) ^^ ⊕_{j ≠ i} cross(w, j)`. -/
@[expose] def mpGMWLinAnd {n : ℕ} (κ w : ℕ) (i : Fin n) : List ℕ :=
  mpGMWMultiSlot n κ w .share :: mpGMWMultiSlot n κ w .locAnd ::
    ((List.finRange n).filter (· ≠ i)).map fun j => mpGMWMultiSlot n κ w (.cross j)

/-- `fMultiHCom` linear-opening list opening party `i`'s sacrifice coin share `e_{t, i}`. -/
@[expose] def mpGMWSacCoinIds (n κ w t : ℕ) : List ℕ :=
  [mpGMWMultiSlot n κ w (.sacCoin t)]

/-- `fMultiHCom` linear-opening list opening `d_{t, i} = a_{t, i} ^^ (e && x_i)`. -/
@[expose] def mpGMWSacDIds (n κ w w₁ t : ℕ) (e : Bool) : List ℕ :=
  if e then [mpGMWMultiSlot n κ w (.sacMask t), mpGMWMultiSlot n κ w₁ .share]
  else [mpGMWMultiSlot n κ w (.sacMask t)]

/-- `fMultiHCom` linear-opening list opening `v_{t, i} = c_{t, i} ^^ (e && z_i) ^^ (d && y_i)`. -/
@[expose] def mpGMWSacVIds (n κ w w₂ t : ℕ) (e d : Bool) : List ℕ :=
  [mpGMWMultiSlot n κ w (.sacProd t)] ++
    (if e then [mpGMWMultiSlot n κ w .share] else []) ++
    (if d then [mpGMWMultiSlot n κ w₂ .share] else [])

/-- Public `fMultiHCom` linear-opening check `(ids, expected)` for linear gates (`const`, `not`,
`xor`); returns `none` for `.input` and `.and`. -/
@[expose] def mpGMWGateOpen {n : ℕ} (κ : ℕ) (i : Fin n) (w : ℕ) :
    AuthGMWWireOp n → Option (List ℕ × Bool)
  | .input _ | .gate (.and _ _) => none
  | .gate (.const b) => some ([mpGMWMultiSlot n κ w .share], if i.val = 0 then b else false)
  | .gate (.not w₁) =>
    some ([mpGMWMultiSlot n κ w .share, mpGMWMultiSlot n κ w₁ .share], decide (i.val = 0))
  | .gate (.xor w₁ w₂) =>
    some ([mpGMWMultiSlot n κ w .share, mpGMWMultiSlot n κ w₁ .share,
      mpGMWMultiSlot n κ w₂ .share], false)

/-- Local additive share computed by party `i` for a linear gate (`const`, `not`, `xor`). -/
@[expose] def mpGMWLocalShare {n : ℕ} (i : Fin n) (sh : ℕ → Bool) : AuthGMWGateOp → Bool
  | .const b => if i.val = 0 then b else false
  | .not w₁ => if i.val = 0 then !(sh w₁) else sh w₁
  | .xor w₁ w₂ => sh w₁ ^^ sh w₂
  | .and _ _ => false

/-- `MulSpec` for `0 × 0` input sharing of wire `w`. -/
@[expose] def mpGMWSpecIn (κ w : ℕ) : MulSpec :=
  ⟨mpGMWPairZero, mpGMWPairZero, mpGMWPairSlot κ w .inShare, mpGMWPairSlot κ w .inShare⟩

/-- `MulSpec` for cross-term `s_{w₁, p0} && s_{w₂, p1}` of AND gate `w`. -/
@[expose] def mpGMWSpecAB (κ w w₁ w₂ : ℕ) : MulSpec :=
  ⟨mpGMWPairSlot κ w₁ .share, mpGMWPairSlot κ w₂ .share,
    mpGMWPairSlot κ w .mulAB, mpGMWPairSlot κ w .mulAB⟩

/-- `MulSpec` for cross-term `s_{w₂, p0} && s_{w₁, p1}` of AND gate `w`. -/
@[expose] def mpGMWSpecBA (κ w w₁ w₂ : ℕ) : MulSpec :=
  ⟨mpGMWPairSlot κ w₂ .share, mpGMWPairSlot κ w₁ .share,
    mpGMWPairSlot κ w .mulBA, mpGMWPairSlot κ w .mulBA⟩

/-- `MulSpec` for `0 × 0` opening pad of `(w, rRole)`. -/
@[expose] def mpGMWSpecPad (κ w : ℕ) (rRole : Fin 2) : MulSpec :=
  ⟨mpGMWPairZero, mpGMWPairZero, mpGMWPairSlot κ w (.pad rRole), mpGMWPairSlot κ w (.pad rRole)⟩

/-- `MulSpec` for sacrifice cross-term `a_{t, p0} && s_{w₂, p1}` on AND gate `w`, round `t`. -/
@[expose] def mpGMWSpecSacAY (κ w w₂ t : ℕ) : MulSpec :=
  ⟨mpGMWPairSlot κ w (.sacMask t), mpGMWPairSlot κ w₂ .share,
    mpGMWPairSlot κ w (.sacMulAY t), mpGMWPairSlot κ w (.sacMulAY t)⟩

/-- `MulSpec` for sacrifice cross-term `s_{w₂, p0} && a_{t, p1}` on AND gate `w`, round `t`. -/
@[expose] def mpGMWSpecSacYA (κ w w₂ t : ℕ) : MulSpec :=
  ⟨mpGMWPairSlot κ w₂ .share, mpGMWPairSlot κ w (.sacMask t),
    mpGMWPairSlot κ w (.sacMulYA t), mpGMWPairSlot κ w (.sacMulYA t)⟩

/-- Pairwise `fHComMul` opening proving non-owner input share equals `inShare`. -/
@[expose] def mpGMWPairLinIn (κ w : ℕ) : List ℕ :=
  [mpGMWPairSlot κ w .share, mpGMWPairSlot κ w .inShare]

/-- Pairwise `fHComMul` opening proving `cross = mulAB ^^ mulBA`. -/
@[expose] def mpGMWPairLinCross (κ w : ℕ) : List ℕ :=
  [mpGMWPairSlot κ w .cross, mpGMWPairSlot κ w .mulAB, mpGMWPairSlot κ w .mulBA]

/-- Pairwise `fHComMul` opening carrying the padded share `share ^^ pad`. -/
@[expose] def mpGMWPairLinOpen (κ w : ℕ) (rRole : Fin 2) : List ℕ :=
  [mpGMWPairSlot κ w .share, mpGMWPairSlot κ w (.pad rRole)]

/-! ### Slot-bound and full-parameter injectivity lemmas -/

/-- Validity predicate on `AuthGMWMultiSlot n` requiring round indices `< κ + 1`. -/
@[expose] def AuthGMWMultiSlot.inBounds {n : ℕ} (κ : ℕ) : AuthGMWMultiSlot n → Prop
  | .sacMask t | .sacProd t | .sacCoin t => t < κ + 1
  | .mask _ k r => k.inBounds κ ∧ r < κ + 1
  | _ => True

/-- Validity predicate on `AuthGMWPairSlot` requiring round indices `< κ + 1`. -/
@[expose] def AuthGMWPairSlot.inBounds (κ : ℕ) : AuthGMWPairSlot → Prop
  | .sacMask t | .sacMulAY t | .sacMulYA t => t < κ + 1
  | .mask k r => k.inBounds κ ∧ r < κ + 1
  | _ => True

/-- Validity predicate on `AuthGMWMulId` requiring sacrifice round indices `< κ + 1`. -/
@[expose] def AuthGMWMulId.inBounds (κ : ℕ) : AuthGMWMulId → Prop
  | .sacAY t | .sacYA t => t < κ + 1
  | _ => True

private theorem multiSlot_offset_lt {n κ : ℕ} {sl : AuthGMWMultiSlot n} (hsl : sl.inBounds κ) :
    sl.offset κ < mpGMWMultiStride n κ := by
  cases sl with
  | share | locAnd =>
    simp only [AuthGMWMultiSlot.offset, mpGMWMultiStride]
    omega
  | cross peer =>
    have := peer.isLt
    simp only [AuthGMWMultiSlot.offset, mpGMWMultiStride]
    omega
  | sacMask t | sacProd t | sacCoin t =>
    simp only [AuthGMWMultiSlot.inBounds] at hsl
    simp only [AuthGMWMultiSlot.offset, mpGMWMultiStride]
    omega
  | mask v k r =>
    have hvk := Nat.mul_add_lt_mul_of_lt_of_lt v.isLt (syncKind_toNat_lt hsl.1)
    simp only [Nat.mul_comm (κ + 4)] at hvk
    have h2 := Nat.mul_add_lt_mul_of_lt_of_lt hvk hsl.2
    simp only [Nat.mul_comm (κ + 1)] at h2
    simp only [AuthGMWMultiSlot.offset, mpGMWMultiStride]
    omega

private theorem pairSlot_offset_lt {κ : ℕ} {sl : AuthGMWPairSlot} (hsl : sl.inBounds κ) :
    sl.offset κ < mpGMWPairStride κ := by
  cases sl with
  | share | inShare | locAnd | mulAB | mulBA | cross =>
    simp only [AuthGMWPairSlot.offset, mpGMWPairStride]
    omega
  | pad rRole =>
    have := rRole.isLt
    simp only [AuthGMWPairSlot.offset, mpGMWPairStride]
    omega
  | sacMask t | sacMulAY t | sacMulYA t =>
    simp only [AuthGMWPairSlot.inBounds] at hsl
    simp only [AuthGMWPairSlot.offset, mpGMWPairStride]
    omega
  | mask k r =>
    have h2 := Nat.mul_add_lt_mul_of_lt_of_lt (syncKind_toNat_lt hsl.1) hsl.2
    simp only [Nat.mul_comm (κ + 1)] at h2
    simp only [AuthGMWPairSlot.offset, mpGMWPairStride]
    omega

private theorem mulId_offset_lt {κ : ℕ} {mid : AuthGMWMulId} (hm : mid.inBounds κ) :
    mid.offset κ < mpGMWMulStride κ := by
  cases mid with
  | input | ab | ba =>
    simp only [AuthGMWMulId.offset, mpGMWMulStride]
    omega
  | pad rRole =>
    have := rRole.isLt
    simp only [AuthGMWMulId.offset, mpGMWMulStride]
    omega
  | sacAY t | sacYA t =>
    simp only [AuthGMWMulId.inBounds] at hm
    simp only [AuthGMWMulId.offset, mpGMWMulStride]
    omega

/-- Every valid `fMultiHCom` slot for `w < c` lies below `mpGMWMultiStride n κ * c`. -/
theorem mpGMWMultiSlot_lt {n κ c w : ℕ} {sl : AuthGMWMultiSlot n}
    (hw : w < c) (hsl : sl.inBounds κ) : mpGMWMultiSlot n κ w sl < mpGMWMultiStride n κ * c := by
  have h := Nat.mul_add_lt_mul_of_lt_of_lt hw (multiSlot_offset_lt hsl)
  simp only [mpGMWMultiSlot, Nat.mul_comm (mpGMWMultiStride n κ)] at h ⊢
  exact h

/-- Every valid pairwise `fHComMul` slot for `w < c` lies below `1 + mpGMWPairStride κ * c`. -/
theorem mpGMWPairSlot_lt {κ c w : ℕ} {sl : AuthGMWPairSlot}
    (hw : w < c) (hsl : sl.inBounds κ) : mpGMWPairSlot κ w sl < 1 + mpGMWPairStride κ * c := by
  have h := Nat.mul_add_lt_mul_of_lt_of_lt hw (pairSlot_offset_lt hsl)
  simp only [Nat.mul_comm (mpGMWPairStride κ)] at h
  unfold mpGMWPairSlot
  rw [Nat.mul_comm (mpGMWPairStride κ) c]
  omega

/-- Every valid pairwise multiplication session ID for `w < c` lies below
`1 + mpGMWPairStride κ * c`. -/
theorem mpGMWMulId_lt {κ c w : ℕ} {mid : AuthGMWMulId} (hw : w < c) (hm : mid.inBounds κ) :
    mpGMWMulId κ w mid < 1 + mpGMWPairStride κ * c := by
  have h1 := Nat.mul_add_lt_mul_of_lt_of_lt hw (mulId_offset_lt hm)
  simp only [mpGMWMulId, Nat.mul_comm (mpGMWMulStride κ)] at h1 ⊢
  have hs : mpGMWMulStride κ ≤ mpGMWPairStride κ := by
    unfold mpGMWMulStride mpGMWPairStride
    omega
  have hmul : mpGMWMulStride κ * c ≤ mpGMWPairStride κ * c := Nat.mul_le_mul_right c hs
  rw [Nat.mul_comm (mpGMWMulStride κ) c] at hmul
  omega

private theorem multiSlot_offset_inj {n κ : ℕ} {s₁ s₂ : AuthGMWMultiSlot n}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ) (heq : s₁.offset κ = s₂.offset κ) : s₁ = s₂ := by
  cases s₁ with
  | share | locAnd =>
    cases s₂ <;> simp only [AuthGMWMultiSlot.offset] at heq <;> first | rfl | omega
  | cross p₁ =>
    have hp₁ := p₁.isLt
    cases s₂ with
    | cross p₂ =>
      simp only [AuthGMWMultiSlot.offset] at heq
      exact congrArg AuthGMWMultiSlot.cross (Fin.ext (by omega))
    | _ => simp only [AuthGMWMultiSlot.offset] at heq; omega
  | sacMask t₁ | sacProd t₁ | sacCoin t₁ =>
    simp only [AuthGMWMultiSlot.inBounds] at h1
    cases s₂ with
    | cross p₂ =>
      have := p₂.isLt; simp only [AuthGMWMultiSlot.offset] at heq; omega
    | sacMask t₂ | sacProd t₂ | sacCoin t₂ =>
      simp only [AuthGMWMultiSlot.inBounds] at h2
      simp only [AuthGMWMultiSlot.offset] at heq
      first | exact congrArg _ (by omega) | omega
    | _ => simp only [AuthGMWMultiSlot.offset] at heq; omega
  | mask v₁ k₁ r₁ =>
    cases s₂ with
    | cross p₂ => have := p₂.isLt; simp only [AuthGMWMultiSlot.offset] at heq; omega
    | sacMask t₂ | sacProd t₂ | sacCoin t₂ =>
      simp only [AuthGMWMultiSlot.inBounds] at h2
      simp only [AuthGMWMultiSlot.offset] at heq; omega
    | mask v₂ k₂ r₂ =>
      simp only [AuthGMWMultiSlot.offset] at heq
      have heq' : (v₁.val * (κ + 4) + k₁.toNat) * (κ + 1) + r₁ =
          (v₂.val * (κ + 4) + k₂.toNat) * (κ + 1) + r₂ := by omega
      obtain ⟨hvk, hr⟩ := Nat.mul_add_inj_right h1.2 h2.2 heq'
      obtain ⟨hv, hk⟩ := Nat.mul_add_inj_right (syncKind_toNat_lt h1.1) (syncKind_toNat_lt h2.1) hvk
      rw [Fin.ext hv, syncKind_toNat_inj hk, hr]
    | _ => simp only [AuthGMWMultiSlot.offset] at heq; omega

private theorem pairSlot_offset_inj {κ : ℕ} {s₁ s₂ : AuthGMWPairSlot}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ) (heq : s₁.offset κ = s₂.offset κ) : s₁ = s₂ := by
  cases s₁ with
  | share | inShare | locAnd | mulAB | mulBA | cross =>
    cases s₂ <;> simp only [AuthGMWPairSlot.offset] at heq <;> first | rfl | omega
  | pad r₁ =>
    have hr₁ := r₁.isLt
    cases s₂ with
    | pad r₂ =>
      simp only [AuthGMWPairSlot.offset] at heq
      exact congrArg AuthGMWPairSlot.pad (Fin.ext (by omega))
    | _ => simp only [AuthGMWPairSlot.offset] at heq; omega
  | sacMask t₁ | sacMulAY t₁ | sacMulYA t₁ =>
    simp only [AuthGMWPairSlot.inBounds] at h1
    cases s₂ with
    | pad r₂ => have := r₂.isLt; simp only [AuthGMWPairSlot.offset] at heq; omega
    | sacMask t₂ | sacMulAY t₂ | sacMulYA t₂ =>
      simp only [AuthGMWPairSlot.inBounds] at h2
      simp only [AuthGMWPairSlot.offset] at heq
      first | exact congrArg _ (by omega) | omega
    | _ => simp only [AuthGMWPairSlot.offset] at heq; omega
  | mask k₁ r₁ =>
    cases s₂ with
    | pad r₂ => have := r₂.isLt; simp only [AuthGMWPairSlot.offset] at heq; omega
    | sacMask t₂ | sacMulAY t₂ | sacMulYA t₂ =>
      simp only [AuthGMWPairSlot.inBounds] at h2
      simp only [AuthGMWPairSlot.offset] at heq; omega
    | mask k₂ r₂ =>
      simp only [AuthGMWPairSlot.offset] at heq
      have heq' : k₁.toNat * (κ + 1) + r₁ = k₂.toNat * (κ + 1) + r₂ := by omega
      obtain ⟨hk, hr⟩ := Nat.mul_add_inj_right h1.2 h2.2 heq'
      rw [syncKind_toNat_inj hk, hr]
    | _ => simp only [AuthGMWPairSlot.offset] at heq; omega

private theorem mulId_offset_inj {κ : ℕ} {m₁ m₂ : AuthGMWMulId}
    (h1 : m₁.inBounds κ) (h2 : m₂.inBounds κ) (heq : m₁.offset κ = m₂.offset κ) : m₁ = m₂ := by
  cases m₁ with
  | input | ab | ba =>
    cases m₂ <;> simp only [AuthGMWMulId.offset] at heq <;> first | rfl | omega
  | pad r₁ =>
    have hr₁ := r₁.isLt
    cases m₂ with
    | pad r₂ =>
      simp only [AuthGMWMulId.offset] at heq
      exact congrArg AuthGMWMulId.pad (Fin.ext (by omega))
    | _ => simp only [AuthGMWMulId.offset] at heq; omega
  | sacAY t₁ | sacYA t₁ =>
    simp only [AuthGMWMulId.inBounds] at h1
    cases m₂ with
    | pad r₂ => have := r₂.isLt; simp only [AuthGMWMulId.offset] at heq; omega
    | sacAY t₂ | sacYA t₂ =>
      simp only [AuthGMWMulId.inBounds] at h2
      simp only [AuthGMWMulId.offset] at heq
      first | exact congrArg _ (by omega) | omega
    | _ => simp only [AuthGMWMulId.offset] at heq; omega

/-- Equal valid `fMultiHCom` slots recover both the wire ID and full `AuthGMWMultiSlot`. -/
theorem mpGMWMultiSlot_inj {n κ w₁ w₂ : ℕ} {s₁ s₂ : AuthGMWMultiSlot n}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ)
    (heq : mpGMWMultiSlot n κ w₁ s₁ = mpGMWMultiSlot n κ w₂ s₂) : w₁ = w₂ ∧ s₁ = s₂ := by
  obtain ⟨hw, ho⟩ := Nat.mul_add_inj_right (multiSlot_offset_lt h1) (multiSlot_offset_lt h2) heq
  exact ⟨hw, multiSlot_offset_inj h1 h2 ho⟩

/-- Equal valid pairwise `fHComMul` slots recover both the wire ID and full `AuthGMWPairSlot`. -/
theorem mpGMWPairSlot_inj {κ w₁ w₂ : ℕ} {s₁ s₂ : AuthGMWPairSlot}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ)
    (heq : mpGMWPairSlot κ w₁ s₁ = mpGMWPairSlot κ w₂ s₂) : w₁ = w₂ ∧ s₁ = s₂ := by
  have h : w₁ * mpGMWPairStride κ + s₁.offset κ = w₂ * mpGMWPairStride κ + s₂.offset κ := by
    unfold mpGMWPairSlot at heq
    omega
  obtain ⟨hw, ho⟩ := Nat.mul_add_inj_right (pairSlot_offset_lt h1) (pairSlot_offset_lt h2) h
  exact ⟨hw, pairSlot_offset_inj h1 h2 ho⟩

/-- Equal valid pairwise multiplication session IDs recover both the wire ID and full
`AuthGMWMulId`. -/
theorem mpGMWMulId_inj {κ w₁ w₂ : ℕ} {m₁ m₂ : AuthGMWMulId}
    (h1 : m₁.inBounds κ) (h2 : m₂.inBounds κ)
    (heq : mpGMWMulId κ w₁ m₁ = mpGMWMulId κ w₂ m₂) : w₁ = w₂ ∧ m₁ = m₂ := by
  obtain ⟨hw, ho⟩ := Nat.mul_add_inj_right (mulId_offset_lt h1) (mulId_offset_lt h2) heq
  exact ⟨hw, mulId_offset_inj h1 h2 ho⟩

/-- `fMultiHCom` slot equality is equivalent to equality of wire and slot role. -/
@[simp] theorem mpGMWMultiSlot_eq_iff {n κ w₁ w₂ : ℕ} {s₁ s₂ : AuthGMWMultiSlot n}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ) :
    mpGMWMultiSlot n κ w₁ s₁ = mpGMWMultiSlot n κ w₂ s₂ ↔ w₁ = w₂ ∧ s₁ = s₂ :=
  ⟨mpGMWMultiSlot_inj h1 h2, fun ⟨hw, hs⟩ => hw ▸ hs ▸ rfl⟩

/-- Pairwise slot equality is equivalent to equality of wire and slot role. -/
@[simp] theorem mpGMWPairSlot_eq_iff {κ w₁ w₂ : ℕ} {s₁ s₂ : AuthGMWPairSlot}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ) :
    mpGMWPairSlot κ w₁ s₁ = mpGMWPairSlot κ w₂ s₂ ↔ w₁ = w₂ ∧ s₁ = s₂ :=
  ⟨mpGMWPairSlot_inj h1 h2, fun ⟨hw, hs⟩ => hw ▸ hs ▸ rfl⟩

/-- Pairwise multiplication-session equality is equivalent to equality of wire and role. -/
@[simp] theorem mpGMWMulId_eq_iff {κ w₁ w₂ : ℕ} {m₁ m₂ : AuthGMWMulId}
    (h1 : m₁.inBounds κ) (h2 : m₂.inBounds κ) :
    mpGMWMulId κ w₁ m₁ = mpGMWMulId κ w₂ m₂ ↔ w₁ = w₂ ∧ m₁ = m₂ :=
  ⟨mpGMWMulId_inj h1 h2, fun ⟨hw, hm⟩ => hw ▸ hm ▸ rfl⟩

/-- Distinct in-bounds `(w, sl)` pairs give distinct `fMultiHCom` slots. -/
theorem mpGMWMultiSlot_ne_of {n κ w₁ w₂ : ℕ} {s₁ s₂ : AuthGMWMultiSlot n}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ) (hne : w₁ ≠ w₂ ∨ s₁ ≠ s₂) :
    mpGMWMultiSlot n κ w₁ s₁ ≠ mpGMWMultiSlot n κ w₂ s₂ := fun h => by
  obtain ⟨hw, hs⟩ := mpGMWMultiSlot_inj h1 h2 h
  exact hne.elim (fun f => f hw) (fun f => f hs)

/-- Distinct in-bounds `(w, sl)` pairs give distinct pairwise `fHComMul` slots. -/
theorem mpGMWPairSlot_ne_of {κ w₁ w₂ : ℕ} {s₁ s₂ : AuthGMWPairSlot}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ) (hne : w₁ ≠ w₂ ∨ s₁ ≠ s₂) :
    mpGMWPairSlot κ w₁ s₁ ≠ mpGMWPairSlot κ w₂ s₂ := fun h => by
  obtain ⟨hw, hs⟩ := mpGMWPairSlot_inj h1 h2 h
  exact hne.elim (fun f => f hw) (fun f => f hs)

/-- Distinct in-bounds `(w, m)` pairs give distinct pairwise multiplication session IDs. -/
theorem mpGMWMulId_ne_of {κ w₁ w₂ : ℕ} {m₁ m₂ : AuthGMWMulId}
    (h1 : m₁.inBounds κ) (h2 : m₂.inBounds κ) (hne : w₁ ≠ w₂ ∨ m₁ ≠ m₂) :
    mpGMWMulId κ w₁ m₁ ≠ mpGMWMulId κ w₂ m₂ := fun h => by
  obtain ⟨hw, hm⟩ := mpGMWMulId_inj h1 h2 h
  exact hne.elim (fun f => f hw) (fun f => f hm)

/-- Every per-wire pairwise slot differs from the pairwise zero slot. -/
theorem mpGMWPairSlot_ne_zero (κ w : ℕ) (sl : AuthGMWPairSlot) :
    mpGMWPairSlot κ w sl ≠ mpGMWPairZero := by
  unfold mpGMWPairSlot mpGMWPairZero
  omega

/-- Simp orientation of `mpGMWPairSlot_ne_zero`. -/
@[simp] theorem mpGMWPairSlot_eq_pairZero (κ w : ℕ) (sl : AuthGMWPairSlot) :
    (mpGMWPairSlot κ w sl = mpGMWPairZero) = False :=
  eq_false (mpGMWPairSlot_ne_zero κ w sl)

/-- Reversed simp orientation of `mpGMWPairSlot_ne_zero`. -/
@[simp] theorem mpGMWPairZero_eq_pairSlot (κ w : ℕ) (sl : AuthGMWPairSlot) :
    (mpGMWPairZero = mpGMWPairSlot κ w sl) = False :=
  eq_false (mpGMWPairSlot_ne_zero κ w sl).symm

section InBoundsSimp

variable {n κ : ℕ}

/-- In-bounds `fMultiHCom` share slot. -/
@[simp] theorem multiSlot_inBounds_share :
    (AuthGMWMultiSlot.share : AuthGMWMultiSlot n).inBounds κ := trivial
/-- In-bounds `fMultiHCom` local-AND slot. -/
@[simp] theorem multiSlot_inBounds_locAnd :
    (AuthGMWMultiSlot.locAnd : AuthGMWMultiSlot n).inBounds κ := trivial
/-- In-bounds `fMultiHCom` cross slot. -/
@[simp] theorem multiSlot_inBounds_cross (p : Fin n) :
    (AuthGMWMultiSlot.cross p : AuthGMWMultiSlot n).inBounds κ := trivial
/-- Bounds of an `fMultiHCom` sacrifice-mask slot. -/
@[simp] theorem multiSlot_inBounds_sacMask (t : ℕ) :
    (AuthGMWMultiSlot.sacMask t : AuthGMWMultiSlot n).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of an `fMultiHCom` sacrifice-product slot. -/
@[simp] theorem multiSlot_inBounds_sacProd (t : ℕ) :
    (AuthGMWMultiSlot.sacProd t : AuthGMWMultiSlot n).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of an `fMultiHCom` sacrifice-coin slot. -/
@[simp] theorem multiSlot_inBounds_sacCoin (t : ℕ) :
    (AuthGMWMultiSlot.sacCoin t : AuthGMWMultiSlot n).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of an `fMultiHCom` sync mask slot. -/
@[simp] theorem multiSlot_inBounds_mask (v : Fin n) (k : AuthGMWSyncKind) (r : ℕ) :
    (AuthGMWMultiSlot.mask v k r : AuthGMWMultiSlot n).inBounds κ ↔ k.inBounds κ ∧ r < κ + 1 :=
  Iff.rfl
/-- In-bounds pairwise share slot. -/
@[simp] theorem pairSlot_inBounds_share : AuthGMWPairSlot.share.inBounds κ := trivial
/-- In-bounds pairwise input-share slot. -/
@[simp] theorem pairSlot_inBounds_inShare : AuthGMWPairSlot.inShare.inBounds κ := trivial
/-- In-bounds pairwise local-AND slot. -/
@[simp] theorem pairSlot_inBounds_locAnd : AuthGMWPairSlot.locAnd.inBounds κ := trivial
/-- In-bounds pairwise `mulAB` slot. -/
@[simp] theorem pairSlot_inBounds_mulAB : AuthGMWPairSlot.mulAB.inBounds κ := trivial
/-- In-bounds pairwise `mulBA` slot. -/
@[simp] theorem pairSlot_inBounds_mulBA : AuthGMWPairSlot.mulBA.inBounds κ := trivial
/-- In-bounds pairwise cross slot. -/
@[simp] theorem pairSlot_inBounds_cross : AuthGMWPairSlot.cross.inBounds κ := trivial
/-- In-bounds pairwise pad slot. -/
@[simp] theorem pairSlot_inBounds_pad (r : Fin 2) : (AuthGMWPairSlot.pad r).inBounds κ := trivial
/-- Bounds of a pairwise sacrifice-mask slot. -/
@[simp] theorem pairSlot_inBounds_sacMask (t : ℕ) :
    (AuthGMWPairSlot.sacMask t).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of a pairwise sacrifice `a · y` slot. -/
@[simp] theorem pairSlot_inBounds_sacMulAY (t : ℕ) :
    (AuthGMWPairSlot.sacMulAY t).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of a pairwise sacrifice `y · a` slot. -/
@[simp] theorem pairSlot_inBounds_sacMulYA (t : ℕ) :
    (AuthGMWPairSlot.sacMulYA t).inBounds κ ↔ t < κ + 1 := Iff.rfl
/-- Bounds of a pairwise sync mask slot. -/
@[simp] theorem pairSlot_inBounds_mask (k : AuthGMWSyncKind) (r : ℕ) :
    (AuthGMWPairSlot.mask k r).inBounds κ ↔ k.inBounds κ ∧ r < κ + 1 := Iff.rfl
/-- In-bounds input multiplication session. -/
@[simp] theorem mulId_inBounds_input : AuthGMWMulId.input.inBounds κ := trivial
/-- In-bounds `ab` multiplication session. -/
@[simp] theorem mulId_inBounds_ab : AuthGMWMulId.ab.inBounds κ := trivial
/-- In-bounds `ba` multiplication session. -/
@[simp] theorem mulId_inBounds_ba : AuthGMWMulId.ba.inBounds κ := trivial
/-- In-bounds pad multiplication session. -/
@[simp] theorem mulId_inBounds_pad (r : Fin 2) : (AuthGMWMulId.pad r).inBounds κ := trivial
/-- Bounds of a sacrifice `a · y` multiplication session. -/
@[simp] theorem mulId_inBounds_sacAY (t : ℕ) : (AuthGMWMulId.sacAY t).inBounds κ ↔ t < κ + 1 :=
  Iff.rfl
/-- Bounds of a sacrifice `y · a` multiplication session. -/
@[simp] theorem mulId_inBounds_sacYA (t : ℕ) : (AuthGMWMulId.sacYA t).inBounds κ ↔ t < κ + 1 :=
  Iff.rfl
/-- In-bounds share sync kind. -/
@[simp] theorem syncKind_inBounds_share : AuthGMWSyncKind.share.inBounds κ := trivial
/-- In-bounds local-AND sync kind. -/
@[simp] theorem syncKind_inBounds_locAnd : AuthGMWSyncKind.locAnd.inBounds κ := trivial
/-- In-bounds cross sync kind. -/
@[simp] theorem syncKind_inBounds_cross : AuthGMWSyncKind.cross.inBounds κ := trivial
/-- Bounds of a sacrifice-mask sync kind. -/
@[simp] theorem syncKind_inBounds_sacMask (t : ℕ) :
    (AuthGMWSyncKind.sacMask t).inBounds κ ↔ t < κ + 1 := Iff.rfl

/-- An in-bounds sync kind maps to an in-bounds `fMultiHCom` data slot. -/
theorem syncKind_multiSlot_inBounds {v : Fin n} {k : AuthGMWSyncKind} (hk : k.inBounds κ) :
    (k.multiSlot v).inBounds κ := by
  cases k with
  | share | locAnd | cross => trivial
  | sacMask _ => exact hk

/-- An in-bounds sync kind maps to an in-bounds pairwise data slot. -/
theorem syncKind_pairSlot_inBounds {k : AuthGMWSyncKind} (hk : k.inBounds κ) :
    k.pairSlot.inBounds κ := by
  cases k with
  | share | locAnd | cross => trivial
  | sacMask _ => exact hk

/-- An `fMultiHCom` sync data slot differs from every sync mask slot on the same wire. -/
theorem syncData_ne_mask_multi {w r : ℕ} {v v' : Fin n} {k : AuthGMWSyncKind}
    (hk : k.inBounds κ) (hr : r < κ + 1) :
    mpGMWMultiSlot n κ w (k.multiSlot v) ≠ mpGMWMultiSlot n κ w (.mask v' k r) :=
  mpGMWMultiSlot_ne_of (syncKind_multiSlot_inBounds hk) ⟨hk, hr⟩
    (.inr fun h => by cases k <;> cases h)

/-- A pairwise sync data slot differs from every sync mask slot on the same wire. -/
theorem syncData_ne_mask_pair {w r : ℕ} {k : AuthGMWSyncKind}
    (hk : k.inBounds κ) (hr : r < κ + 1) :
    mpGMWPairSlot κ w k.pairSlot ≠ mpGMWPairSlot κ w (.mask k r) :=
  mpGMWPairSlot_ne_of (syncKind_pairSlot_inBounds hk) ⟨hk, hr⟩
    (.inr fun h => by cases k <;> cases h)

/-- `mpGMWLinAnd` differs from any list whose length is not `n + 1`. -/
theorem mpGMWLinAnd_ne_of_length {w : ℕ} {i : Fin n} {ids : List ℕ} (h : ids.length ≠ n + 1) :
    mpGMWLinAnd κ w i ≠ ids := fun heq => by
  have hlen : (mpGMWLinAnd κ w i).length = n + 1 := by
    have hsum : ∀ l : List (Fin n), (l.filter (· ≠ i)).length + l.count i = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        by_cases ha : a = i <;> simp [ha] at ih ⊢ <;> omega
    have hfilt := hsum (List.finRange n)
    rw [List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i),
      List.length_finRange] at hfilt
    simp only [mpGMWLinAnd, List.length_cons, List.length_map]
    omega
  exact h (heq ▸ hlen)

/-- `mpGMWSyncCheckIds` has length at most `2`, hence not `4`. -/
theorem mpGMWSyncCheckIds_length_ne_four {n : ℕ} (κ w r : ℕ) (v : Fin n) (k : AuthGMWSyncKind)
    (ch : Bool) : (mpGMWSyncCheckIds κ w v k r ch).length ≠ 4 := by
  cases ch <;> simp [mpGMWSyncCheckIds]

/-- `mpGMWSacCoinIds` has length `1 ≠ 4`. -/
theorem mpGMWSacCoinIds_length_ne_four {n : ℕ} (κ w t : ℕ) :
    (mpGMWSacCoinIds n κ w t).length ≠ 4 := by
  simp [mpGMWSacCoinIds]

/-- `mpGMWSacDIds` has length `1` or `2`, hence not `4`. -/
theorem mpGMWSacDIds_length_ne_four {n : ℕ} (κ w w₁ t : ℕ) (e : Bool) :
    (mpGMWSacDIds n κ w w₁ t e).length ≠ 4 := by
  cases e <;> simp [mpGMWSacDIds]

/-- `mpGMWSacVIds` has length at most `3`, hence not `4`. -/
theorem mpGMWSacVIds_length_ne_four {n : ℕ} (κ w w₂ t : ℕ) (e d : Bool) :
    (mpGMWSacVIds n κ w w₂ t e d).length ≠ 4 := by
  cases e <;> cases d <;> simp [mpGMWSacVIds]

/-- `mpGMWPairLinCross` (length `3`) differs from every pairwise sync-check list. -/
theorem mpGMWPairLinCross_ne_pairCheck (κ w r : ℕ) (k : AuthGMWSyncKind) (ch : Bool) :
    mpGMWPairLinCross κ w ≠ mpGMWPairCheckIds κ w k r ch := fun h => by
  have hl := congrArg List.length h
  cases ch <;> simp [mpGMWPairLinCross, mpGMWPairCheckIds] at hl

end InBoundsSimp

/-- `mpGMWSpecIn κ w` is in bounds for `1 + mpGMWPairStride κ * c` whenever `w < c`. -/
theorem mpGMWSpecIn_inBounds {κ c w : ℕ} (hw : w < c) :
    (mpGMWSpecIn κ w).inBounds (1 + mpGMWPairStride κ * c) = true :=
  decide_eq_true ⟨Nat.add_pos_left Nat.zero_lt_one _, Nat.add_pos_left Nat.zero_lt_one _,
    mpGMWPairSlot_lt hw trivial, mpGMWPairSlot_lt hw trivial,
    mpGMWPairSlot_ne_zero κ w .inShare, mpGMWPairSlot_ne_zero κ w .inShare⟩

/-- `mpGMWSpecAB κ w w₁ w₂` is in bounds whenever `w, w₁, w₂ < c`. -/
theorem mpGMWSpecAB_inBounds {κ c w w₁ w₂ : ℕ} (hw : w < c) (h₁ : w₁ < c) (h₂ : w₂ < c) :
    (mpGMWSpecAB κ w w₁ w₂).inBounds (1 + mpGMWPairStride κ * c) = true :=
  decide_eq_true ⟨mpGMWPairSlot_lt h₁ trivial, mpGMWPairSlot_lt h₂ trivial,
    mpGMWPairSlot_lt hw trivial, mpGMWPairSlot_lt hw trivial,
    mpGMWPairSlot_ne_of trivial trivial (.inr (by decide)),
    mpGMWPairSlot_ne_of trivial trivial (.inr (by decide))⟩

/-- `mpGMWSpecBA κ w w₁ w₂` is in bounds whenever `w, w₁, w₂ < c`. -/
theorem mpGMWSpecBA_inBounds {κ c w w₁ w₂ : ℕ} (hw : w < c) (h₁ : w₁ < c) (h₂ : w₂ < c) :
    (mpGMWSpecBA κ w w₁ w₂).inBounds (1 + mpGMWPairStride κ * c) = true :=
  decide_eq_true ⟨mpGMWPairSlot_lt h₂ trivial, mpGMWPairSlot_lt h₁ trivial,
    mpGMWPairSlot_lt hw trivial, mpGMWPairSlot_lt hw trivial,
    mpGMWPairSlot_ne_of trivial trivial (.inr (by decide)),
    mpGMWPairSlot_ne_of trivial trivial (.inr (by decide))⟩

/-- `mpGMWSpecPad κ w rRole` is in bounds whenever `w < c`. -/
theorem mpGMWSpecPad_inBounds {κ c w : ℕ} (hw : w < c) (rRole : Fin 2) :
    (mpGMWSpecPad κ w rRole).inBounds (1 + mpGMWPairStride κ * c) = true :=
  decide_eq_true ⟨Nat.add_pos_left Nat.zero_lt_one _, Nat.add_pos_left Nat.zero_lt_one _,
    mpGMWPairSlot_lt hw trivial, mpGMWPairSlot_lt hw trivial,
    mpGMWPairSlot_ne_zero κ w (.pad rRole), mpGMWPairSlot_ne_zero κ w (.pad rRole)⟩

/-- `mpGMWSpecSacAY κ w w₂ t` is in bounds whenever `w, w₂ < c` and `t < κ + 1`. -/
theorem mpGMWSpecSacAY_inBounds {κ c w w₂ t : ℕ} (hw : w < c) (h₂ : w₂ < c) (ht : t < κ + 1) :
    (mpGMWSpecSacAY κ w w₂ t).inBounds (1 + mpGMWPairStride κ * c) = true :=
  decide_eq_true ⟨mpGMWPairSlot_lt hw ht, mpGMWPairSlot_lt h₂ trivial,
    mpGMWPairSlot_lt hw ht, mpGMWPairSlot_lt hw ht,
    mpGMWPairSlot_ne_of ht ht (.inr (by simp)),
    mpGMWPairSlot_ne_of ht trivial (.inr (by simp))⟩

/-- `mpGMWSpecSacYA κ w w₂ t` is in bounds whenever `w, w₂ < c` and `t < κ + 1`. -/
theorem mpGMWSpecSacYA_inBounds {κ c w w₂ t : ℕ} (hw : w < c) (h₂ : w₂ < c) (ht : t < κ + 1) :
    (mpGMWSpecSacYA κ w w₂ t).inBounds (1 + mpGMWPairStride κ * c) = true :=
  decide_eq_true ⟨mpGMWPairSlot_lt h₂ trivial, mpGMWPairSlot_lt hw ht,
    mpGMWPairSlot_lt hw ht, mpGMWPairSlot_lt hw ht,
    mpGMWPairSlot_ne_of ht trivial (.inr (by simp)),
    mpGMWPairSlot_ne_of ht ht (.inr (by simp))⟩

/-! ### Share-algebra and opening-check steps -/

/-- Share-algebra step for `commitInput w owner b`: given `0 × 0` masks `r : Fin n → Bool` matching
the pairwise `inShare` and `share` banks, the shares `sh i := if i = owner then b ^^ xorPeers owner
r else r i` satisfy `parityOn Finset.univ sh = b` and every non-owner's `mpGMWPairLinIn` check
evaluates to `false`. -/
theorem honestInputShares_correct {n : ℕ} (κ w : ℕ) (owner : Fin n) (b : Bool)
    (r : Fin n → Bool) (pBits : Fin n → ℕ → Option Bool)
    (hpShare : ∀ j ≠ owner, pBits j (mpGMWPairSlot κ w .share) = some (r j))
    (hpIn : ∀ j ≠ owner, pBits j (mpGMWPairSlot κ w .inShare) = some (r j)) :
    let sh : Fin n → Bool := fun i => if i = owner then b ^^ xorPeers owner r else r i
    parityOn Finset.univ sh = b ∧ ∀ j ≠ owner, xorBits (pBits j) (mpGMWPairLinIn κ w) = false := by
  intro sh
  refine ⟨?_, fun j hj => ?_⟩
  · rw [parityOn_eq_xor_erase (Finset.mem_univ owner) sh]
    have hpeers : parityOn (Finset.univ.erase owner) sh = xorPeers owner r := by
      rw [xorPeers_eq_parityOn]
      exact parityOn_congr fun j hj => by simp [sh, (Finset.mem_erase.mp hj).1]
    rw [hpeers]
    simp only [sh, ↓reduceIte]
    cases b <;> cases xorPeers owner r <;> rfl
  · simp [xorBits, mpGMWPairLinIn, hpShare j hj, hpIn j hj]

private theorem honestLinGate_xorBits {n : ℕ} (κ w : ℕ) (g : AuthGMWGateOp)
    (sh : ℕ → Fin n → Bool) (mhBits : Fin n → ℕ → Option Bool)
    (hmhNew : ∀ i : Fin n, mhBits i (mpGMWMultiSlot n κ w .share) =
      some (mpGMWLocalShare i (fun u => sh u i) g))
    (hmhDep : ∀ i : Fin n, ∀ u ∈ (AuthGMWWireOp.gate (n := n) g).deps,
      mhBits i (mpGMWMultiSlot n κ u .share) = some (sh u i)) :
    ∀ (i : Fin n) (ids : List ℕ) (exp : Bool),
      mpGMWGateOpen κ i w (.gate g) = some (ids, exp) → xorBits (mhBits i) ids = exp := by
  intro i ids exp h
  cases g with
  | const b =>
    simp only [mpGMWGateOpen, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [xorBits, hmhNew i, mpGMWLocalShare]
  | not w₁ =>
    simp only [mpGMWGateOpen, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd := hmhDep i w₁ (by simp [AuthGMWWireOp.deps])
    simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor, hmhNew i, hd,
      Option.getD_some, mpGMWLocalShare]
    by_cases h0 : i.val = 0 <;> simp [h0]
  | xor w₁ w₂ =>
    simp only [mpGMWGateOpen, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd1 := hmhDep i w₁ (by simp [AuthGMWWireOp.deps])
    have hd2 := hmhDep i w₂ (by simp [AuthGMWWireOp.deps])
    simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor, hmhNew i, hd1, hd2,
      Option.getD_some, mpGMWLocalShare]
    cases sh w₁ i <;> cases sh w₂ i <;> rfl
  | and _ _ => simp [mpGMWGateOpen] at h

/-- Share-algebra step for linear gates (`const`, `not`, `xor`) for every `n > 0`: given prior wire
shares matching `sF.wires` and matching `fMultiHCom` bank entries, the `mpGMWLocalShare` shares
have parity `v` (`sF.evalWireOp w (.gate g) = some v`) and satisfy `mpGMWGateOpen`. -/
theorem honestLinGateShares_correct {n : ℕ} (hn : 0 < n) (κ w : ℕ) (sF : AuthGMWState n)
    (g : AuthGMWGateOp) (hg : ∀ u₁ u₂, g ≠ .and u₁ u₂) (v : Bool)
    (heval : sF.evalWireOp w (.gate g) = some v) (sh : ℕ → Fin n → Bool)
    (hwire : ∀ u b, sF.wires u = some b → parityOn Finset.univ (sh u) = b)
    (mhBits : Fin n → ℕ → Option Bool)
    (hmhNew : ∀ i : Fin n, mhBits i (mpGMWMultiSlot n κ w .share) =
      some (mpGMWLocalShare i (fun u => sh u i) g))
    (hmhDep : ∀ i : Fin n, ∀ u ∈ (AuthGMWWireOp.gate (n := n) g).deps,
      mhBits i (mpGMWMultiSlot n κ u .share) = some (sh u i)) :
    parityOn Finset.univ (fun i => mpGMWLocalShare i (fun u => sh u i) g) = v ∧
      ∀ (i : Fin n) (ids : List ℕ) (exp : Bool),
        mpGMWGateOpen κ i w (.gate g) = some (ids, exp) → xorBits (mhBits i) ids = exp := by
  refine ⟨?_, honestLinGate_xorBits κ w g sh mhBits hmhNew hmhDep⟩
  let i0 : Fin n := ⟨0, hn⟩
  have hi0 : ∀ i : Fin n, (i.val = 0) ↔ (i = i0) := fun i =>
    ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  cases g with
  | const b =>
    simp only [AuthGMWState.evalWireOp, Option.some.injEq] at heval
    subst heval
    simp only [parityOn_eq_sum, mpGMWLocalShare, hi0]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hne
      simp [hne, Bool.zero_eq_false]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  | not w₁ =>
    cases hw₁ : sF.wires w₁ with
    | none => simp [AuthGMWState.evalWireOp, hw₁] at heval
    | some b₁ =>
      simp only [AuthGMWState.evalWireOp, hw₁, Option.map_some, Option.some.injEq] at heval
      subst heval
      have heq : (fun i : Fin n => mpGMWLocalShare i (fun u => sh u i) (.not w₁)) =
          (fun i => if i = i0 then true else false) + sh w₁ := by
        funext i
        simp only [mpGMWLocalShare, hi0 i, Pi.add_apply, Bool.add_eq_xor]
        by_cases h : i = i0 <;> simp [h]
      have hsingle : parityOn Finset.univ (fun i : Fin n => if i = i0 then true else false) =
          true := by
        rw [parityOn_eq_sum, Finset.sum_eq_single i0]
        · simp
        · intro i _ hne
          simp [hne, Bool.zero_eq_false]
        · intro h
          exact absurd (Finset.mem_univ i0) h
      rw [heq, parityOn_add, hsingle, hwire w₁ b₁ hw₁]
      cases b₁ <;> rfl
  | xor w₁ w₂ =>
    cases hw₁ : sF.wires w₁ with
    | none => simp [AuthGMWState.evalWireOp, hw₁] at heval
    | some b₁ =>
      cases hw₂ : sF.wires w₂ with
      | none => simp [AuthGMWState.evalWireOp, hw₁, hw₂] at heval
      | some b₂ =>
        simp only [AuthGMWState.evalWireOp, hw₁, hw₂, Option.some.injEq] at heval
        subst heval
        have heq : (fun i : Fin n => mpGMWLocalShare i (fun u => sh u i) (.xor w₁ w₂)) =
            sh w₁ + sh w₂ := funext fun i => by simp [mpGMWLocalShare, Bool.add_eq_xor]
        rw [heq, parityOn_add, hwire w₁ b₁ hw₁, hwire w₂ b₂ hw₂]
  | and w₁ w₂ => exact absurd rfl (hg w₁ w₂)

/-- Share-algebra step for `and w₁ w₂` for every `n`: given prior shares matching `sF.wires`,
cross-term shares `(uAB, uBA)` satisfying the pairwise multiplication equations, and matching
`fMultiHCom` / `fHComMul` bank entries, the combined shares have parity `v` and both
`mpGMWPairLinCross` and `mpGMWLinAnd` evaluate to `false`. -/
theorem honestAndGateShares_correct {n : ℕ} (κ w w₁ w₂ : ℕ) (sF : AuthGMWState n) (v : Bool)
    (heval : sF.evalWireOp w (.gate (.and w₁ w₂)) = some v)
    (sh : ℕ → Fin n → Bool) (hwire : ∀ u b, sF.wires u = some b → parityOn Finset.univ (sh u) = b)
    (uAB uBA : Fin n → Fin n → Bool)
    (hAB : ∀ i j : Fin n, i < j → (uAB i j ^^ uAB j i) = (sh w₁ i && sh w₂ j))
    (hBA : ∀ i j : Fin n, i < j → (uBA i j ^^ uBA j i) = (sh w₂ i && sh w₁ j))
    (mhBits : Fin n → ℕ → Option Bool) (pBits : Fin n → Fin n → ℕ → Option Bool)
    (hmhShare : ∀ i : Fin n, mhBits i (mpGMWMultiSlot n κ w .share) =
      some ((sh w₁ i && sh w₂ i) ^^ xorPeers i (fun j => uAB i j ^^ uBA i j)))
    (hmhLoc : ∀ i : Fin n, mhBits i (mpGMWMultiSlot n κ w .locAnd) = some (sh w₁ i && sh w₂ i))
    (hmhCross : ∀ i j : Fin n, i ≠ j →
      mhBits i (mpGMWMultiSlot n κ w (.cross j)) = some (uAB i j ^^ uBA i j))
    (hpCross : ∀ i j : Fin n, i ≠ j →
      pBits i j (mpGMWPairSlot κ w .cross) = some (uAB i j ^^ uBA i j))
    (hpAB : ∀ i j : Fin n, i ≠ j → pBits i j (mpGMWPairSlot κ w .mulAB) = some (uAB i j))
    (hpBA : ∀ i j : Fin n, i ≠ j → pBits i j (mpGMWPairSlot κ w .mulBA) = some (uBA i j)) :
    let cross : Fin n → Fin n → Bool := fun i j => uAB i j ^^ uBA i j
    let shNew : Fin n → Bool := fun i => (sh w₁ i && sh w₂ i) ^^ xorPeers i (cross i)
    parityOn Finset.univ shNew = v ∧
      (∀ i j : Fin n, i ≠ j → xorBits (pBits i j) (mpGMWPairLinCross κ w) = false) ∧
      (∀ i : Fin n, xorBits (mhBits i) (mpGMWLinAnd κ w i) = false) := by
  intro cross shNew
  cases hw₁ : sF.wires w₁ with
  | none => simp [AuthGMWState.evalWireOp, hw₁] at heval
  | some b₁ =>
    cases hw₂ : sF.wires w₂ with
    | none => simp [AuthGMWState.evalWireOp, hw₁, hw₂] at heval
    | some b₂ =>
      simp only [AuthGMWState.evalWireOp, hw₁, hw₂, Option.some.injEq] at heval
      subst heval
      refine ⟨?_, fun i j hij => ?_, fun i => ?_⟩
      · rw [← hwire w₁ b₁ hw₁, ← hwire w₂ b₂ hw₂]
        refine parityOn_and_eq_diag_xor_cross (sh w₁) (sh w₂) cross fun i j hij => ?_
        have h1 := hAB i j hij
        have h2 := hBA i j hij
        dsimp only [cross]
        rw [← h1, ← h2]
        cases uAB i j <;> cases uBA i j <;> cases uAB j i <;> cases uBA j i <;> rfl
      · simp only [xorBits, mpGMWPairLinCross, List.foldl_cons, List.foldl_nil, Bool.false_xor,
          hpCross i j hij, hpAB i j hij, hpBA i j hij, Option.getD_some]
        cases uAB i j <;> cases uBA i j <;> rfl
      · simp only [xorBits, mpGMWLinAnd, List.foldl_cons, Bool.false_xor, hmhShare i, hmhLoc i,
          Option.getD_some]
        rw [List.foldl_map, ← List.foldl_map (f := fun j =>
          (mhBits i (mpGMWMultiSlot n κ w (.cross j))).getD false) (g := Bool.xor)]
        rw [Cslib.BitString.foldl_xor_init]
        have htail : (((List.finRange n).filter (· ≠ i)).map fun j =>
            (mhBits i (mpGMWMultiSlot n κ w (.cross j))).getD false).foldl Bool.xor false =
            xorPeers i (cross i) := by
          rw [xorPeers_eq_parityOn, parityOn_eq_sum]
          change (((List.finRange n).filter (· ≠ i)).map fun j =>
            (mhBits i (mpGMWMultiSlot n κ w (.cross j))).getD false).foldl (· + ·) 0 = _
          rw [← List.sum_eq_foldl, ← List.sum_toFinset _ ((List.nodup_finRange n).filter _)]
          refine Finset.sum_congr (by ext j; simp) fun j hj => ?_
          have hne : j ≠ i := by simpa using hj
          simp [hmhCross i j hne.symm, cross]
        rw [htail]
        cases sh w₁ i && sh w₂ i <;> cases xorPeers i (cross i) <;> rfl

/-- Share-algebra step for `openTo w r`: with arbitrary `0 × 0` pads `pad : Fin n → Bool` and
matching pairwise `mpGMWPairLinOpen` bank entries, recipient `r` reconstructs
`parityOn Finset.univ sh`. -/
theorem honestOpen_reconstruct_eq {n : ℕ} (κ w : ℕ) (r : Fin n) (sh pad : Fin n → Bool)
    (pBits : Fin n → ℕ → Option Bool)
    (hpShare : ∀ j ≠ r, pBits j (mpGMWPairSlot κ w .share) = some (sh j))
    (hpPad : ∀ j ≠ r, pBits j (mpGMWPairSlot κ w (.pad (pairRoleOf r j))) = some (pad j)) :
    (sh r ^^ xorPeers r fun j =>
      xorBits (pBits j) (mpGMWPairLinOpen κ w (pairRoleOf r j)) ^^ pad j) =
      parityOn Finset.univ sh := by
  rw [parityOn_eq_xor_erase (Finset.mem_univ r) sh, xorPeers_eq_parityOn]
  congr 1
  refine parityOn_congr fun j hj => ?_
  have hne : j ≠ r := (Finset.mem_erase.mp hj).1
  simp only [xorBits, mpGMWPairLinOpen, List.foldl_cons, List.foldl_nil, Bool.false_xor,
    hpShare j hne, hpPad j hne, Option.getD_some]
  cases sh j <;> cases pad j <;> rfl

/-- Share-algebra step for cross-functionality sync: whenever `fMultiHCom n` and pairwise `fHComMul`
hold the same data bit `bit` and random mask `mask`, both `mpGMWSyncCheckIds` and
`mpGMWPairCheckIds` open to `mask ^^ (ch && bit)`. -/
theorem honestSyncCheck_eq {n : ℕ} (κ w t : ℕ) (v : Fin n) (k : AuthGMWSyncKind)
    (bit mask ch : Bool) (mhBits pBits : ℕ → Option Bool)
    (hmhD : mhBits (mpGMWMultiSlot n κ w (k.multiSlot v)) = some bit)
    (hmhM : mhBits (mpGMWMultiSlot n κ w (.mask v k t)) = some mask)
    (hpD : pBits (mpGMWPairSlot κ w k.pairSlot) = some bit)
    (hpM : pBits (mpGMWPairSlot κ w (.mask k t)) = some mask) :
    xorBits mhBits (mpGMWSyncCheckIds κ w v k t ch) = (mask ^^ (ch && bit)) ∧
      xorBits pBits (mpGMWPairCheckIds κ w k t ch) = (mask ^^ (ch && bit)) := by
  cases ch <;> simp [mpGMWSyncCheckIds, mpGMWPairCheckIds, xorBits, hmhD, hmhM, hpD, hpM]

/-- Share-algebra step for sacrificing check openings: for any `fMultiHCom` bank `mhBits` holding
`x`, `y`, `z`, `a`, `c`, `eBit` at the corresponding wire and sacrifice slots, `mpGMWSacCoinIds`,
`mpGMWSacDIds`, and `mpGMWSacVIds` open to `eBit`, `a ^^ (e && x)`, and
`c ^^ (e && z) ^^ (d && y)` respectively. -/
theorem honestSacrificeOpenings_eq {n : ℕ} (κ w w₁ w₂ t : ℕ)
    (x y z a c eBit e d : Bool) (mhBits : ℕ → Option Bool)
    (hx : mhBits (mpGMWMultiSlot n κ w₁ .share) = some x)
    (hy : mhBits (mpGMWMultiSlot n κ w₂ .share) = some y)
    (hz : mhBits (mpGMWMultiSlot n κ w .share) = some z)
    (ha : mhBits (mpGMWMultiSlot n κ w (.sacMask t)) = some a)
    (hc : mhBits (mpGMWMultiSlot n κ w (.sacProd t)) = some c)
    (he : mhBits (mpGMWMultiSlot n κ w (.sacCoin t)) = some eBit) :
    xorBits mhBits (mpGMWSacCoinIds n κ w t) = eBit ∧
      xorBits mhBits (mpGMWSacDIds n κ w w₁ t e) = (a ^^ (e && x)) ∧
      xorBits mhBits (mpGMWSacVIds n κ w w₂ t e d) = (c ^^ (e && z) ^^ (d && y)) := by
  refine ⟨by simp [mpGMWSacCoinIds, xorBits, he],
    by cases e <;> simp [mpGMWSacDIds, xorBits, ha, hx],
    by cases e <;> cases d <;> simp [mpGMWSacVIds, xorBits, hc, hz, hy]⟩

end Cslib.Crypto.Protocols.UC

end
