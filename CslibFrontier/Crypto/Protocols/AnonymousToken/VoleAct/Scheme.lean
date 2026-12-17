/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleCommon
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Proof-Free Degree-32 `VOLE-ACT` Scheme, Circuit Equivalence, and Ablations

Concrete instantiation of Anonymous Credit Tokens (`VOLE-ACT`) building on [VOLEACT2026] and
[VoleMole2026] over `Keccak-p[800, 12]` (`KP800`, [NISTFIPS202]) with `u64` credit fields
(`maxCredit = 2^64 - 1`) and a `32`-byte `challenge_digest`. Proof-free four-argument tagged
issuance (`Tag(c, is_init, x, ctx_iss)` with `is_init → t = 0` and `IssueProof := Unit`), the
single-state `s7` (`4 + 3 + 5`) degree-`32` `KP800` meet-in-the-middle split, and the sparse
`6`-bit checkpoint-carry `65`-bit balance check are extensions aligned with `vole-mole-rs` beyond
the pinned [VOLEACT2026] (`8869b725`) and [VoleMole2026] (`87af6871`) revisions (which use
two-argument `Tag(c, x)` and, in [VoleMole2026], a degree-`9` two-state `KP800` split).

## Scope

* **Permutation and circuit scope (`#7068`).** The scheme definitions (`voleActConfig`,
  `voleActScheme`), tag-overlap identity (`kp800ActTag2_eq_kp800ActTag4`), correctness theorem
  (`voleActScheme_correct`), and necessity ablations hold for any fixed permutation
  `π : Equiv.Perm (FixedBytes 100)`. The spend-circuit equivalence `voleActSpendCircuit_iff` holds
  specifically for `keccakP800Perm rc` (for arbitrary `rc : Fin 12 → Fin 32 → Bool`).
  In `VoleActSpendCircuit`, wires live directly in `ZMod 2` (no extension-field bit constraints and
  no combined `totalDegree ≤ 32` theorem on the full relation) and `sig.verify` is left abstract.
  Protocol-level security reductions (conservation, challenge binding, unlinkability), the
  hash-and-sign view, collision-injectivity bridges, and standalone bidirectional `KP800`
  ideal-permutation bounds are not proved here and are tracked under `#7068`.
* **Correctness hypothesis.** `voleActScheme_correct` takes a generic `sig : Signature.Scheme` with
  perfect correctness `sig.Correct` and a complete `spendSys` (`spendSys.Complete`). Because
  `sig.Correct` quantifies over the entire key-generation support, schemes whose key generator
  admits degenerate keys (such as the all-zero map in raw ideal UOV) do not satisfy it directly.
* **Necessity ablations.** Assuming `sig.Correct` and spend-system completeness (`spendSys.Complete`
  or `baseSpend.Complete`), dropping any one of `is_init` from `Tag`, `ctx_iss` from `Tag`, or the
  `is_init → t = 0` spend-circuit guard yields an explicit adversary winning `ACT.consExperiment`
  with probability `1`. The `2`-query bound (`1` `.issue` + `1` `.spend`) is an oracle-query bound
  proved separately in `actInflationAblationAdv_queryBound` and `actCrossCtxAblationAdv_queryBound`,
  with no running-time bound.

## Main definitions

* `kp800ActCom`, `toActTagInput`, `kp800ActTag4`, `kp800ActTag2`: concrete `VOLE-ACT` `KP800`
  commitment and tag wrappers over `MintPresent` record types.
* `voleActCarriers`, `voleActBlindCom`, `VoleActSpendStmt`, `VoleActSpendWit`, `voleActConfig`,
  `voleActScheme`: concrete `VOLE-ACT` carriers, configuration, and `ACT.Scheme` instantiation.
* `VoleActSpendAux`, `VoleActSpendCircuit`: `ZMod 2`-wired spend-circuit auxiliary witness and
  constraint relation (with abstract `sig.verify`).
* `kp800ActTagNoIsInit`, `kp800ActTagNoCtxIss`, `actInflationAblationAdv`,
  `actCrossCtxAblationAdv`, `VoleActSpendRelNoInitZero`: ablated tags/relation and explicit
  `2`-oracle-query `ACT.consExperiment` attack adversaries.

## Main results

* `toActTagInput_inj_of_le`, `kp800ActTag2_eq_kp800ActTag4`: tag-encoding injectivity on
  `u64`-bounded deltas and `2`-arg vs. `4`-arg overlap.
* `voleActSpendCircuit_iff`, `voleActScheme_correct`: exact spend-circuit equivalence at
  `keccakP800Perm rc` and multi-round correctness.
* `actInflationAblationAdv_queryBound`, `actCrossCtxAblationAdv_queryBound`,
  `ablation_noIsInit_cons_eq_one`, `ablation_noCtxIss_cons_eq_one`,
  `ablation_noInitZero_cons_eq_one`: `2`-oracle-query bounds and probability-`1` conservation
  breaks (assuming `sig.Correct` and spend-system completeness) for all three
  proof-free-issuance ablations.

## References

* [NIST, *SHA-3 Standard*, FIPS PUB 202][NISTFIPS202], Section 3.1.2.
* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

open scoped ENNReal NNReal

namespace Cslib.Crypto.AnonymousToken.VoleAct

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.Circuits
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open Cslib.Crypto.AnonymousToken.Circuits.SparseCarryAndRange

/-! ### Concrete `VOLE-ACT` `KP800` record wrappers -/

/-- Exact `VOLE-ACT` commitment evaluation `KP800(actComState(nf, ctxIss, t_le8, r))[..32]`. -/
@[expose] def kp800ActCom (π : Equiv.Perm (FixedBytes 100))
    (m : ActComMsg (FixedBytes 24) (FixedBytes 16)) (r : FixedBytes 16) : FixedBytes 32 :=
  (kp800StateSplitEquiv (π (actComState ⟨m.nfSec, m.ctxIss, natToFixedBytesLE 8 m.credit, r⟩))).1

/-- Encode a `MintPresent` ACT tag pair into the finite `449`-bit `ActTagInput`. -/
@[expose] def toActTagInput (c : FixedBytes 32) (attr : ActTagAttr (FixedBytes 16)) :
    ActTagInput :=
  ⟨c, attr.isInit, natToFixedBytesLE 8 attr.delta, attr.ctxIss⟩

/-- `toActTagInput` is injective on pairs with `delta ≤ 2^64 - 1`. -/
theorem toActTagInput_inj_of_le {c₁ c₂ : FixedBytes 32} {a₁ a₂ : ActTagAttr (FixedBytes 16)}
    (h₁ : a₁.delta ≤ 2 ^ 64 - 1) (h₂ : a₂.delta ≤ 2 ^ 64 - 1)
    (heq : toActTagInput c₁ a₁ = toActTagInput c₂ a₂) :
    c₁ = c₂ ∧ a₁ = a₂ := by
  rcases a₁ with ⟨b₁, d₁, ctx₁⟩
  rcases a₂ with ⟨b₂, d₂, ctx₂⟩
  simp only [toActTagInput, ActTagInput.mk.injEq] at heq
  obtain ⟨rfl, rfl, hd, rfl⟩ := heq
  have hlt : (2 : ℕ) ^ 64 - 1 < 2 ^ (8 * 8) := Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos
  exact ⟨rfl, congrArg (ActTagAttr.mk b₁ · ctx₁)
    (natToFixedBytesLE_injOn 8 (Nat.lt_of_le_of_lt h₁ hlt) (Nat.lt_of_le_of_lt h₂ hlt) hd)⟩

/-- Exact four-argument `VOLE-ACT` tag `Tag(c, is_init, x, ctx_iss)`. -/
@[expose] def kp800ActTag4 (π : Equiv.Perm (FixedBytes 100))
    (c : FixedBytes 32) (attr : ActTagAttr (FixedBytes 16)) : FixedBytes 45 :=
  kp800ActTag4OfInput π (toActTagInput c attr)

/-- Exact standalone two-argument `VOLE-ACT` tag `Tag(c, x)` (`VERSION = 0`, `L = 8`). -/
@[expose] def kp800ActTag2 (π : Equiv.Perm (FixedBytes 100))
    (c : FixedBytes 32) (attr : ActTagAttr (FixedBytes 16)) : FixedBytes 45 :=
  (uovTargetOutputEquiv (π (tagState 0 (L := 8) (by decide) c (natToFixedBytesLE 8 attr.delta)))).1

/-- `kp800ActTag2` coincides with `kp800ActTag4` at `isInit = false` and `ctxIss = 0`
(via `VoleMoleLayout.actTagState_eq_tagState_iff`). -/
theorem kp800ActTag2_eq_kp800ActTag4 (π : Equiv.Perm (FixedBytes 100))
    (c : FixedBytes 32) (attr : ActTagAttr (FixedBytes 16)) :
    kp800ActTag2 π c attr = kp800ActTag4 π c ⟨false, attr.delta, 0⟩ := by
  have hst : actTagState (toActTagInput c ⟨false, attr.delta, 0⟩) =
      tagState 0 (L := 8) (by decide) c (natToFixedBytesLE 8 attr.delta) :=
    (actTagState_eq_tagState_iff _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩
  simp only [kp800ActTag2, kp800ActTag4, kp800ActTag4OfInput, hst]

/-! ### Concrete `VOLE-ACT` scheme -/

/-- Concrete `ActCarriers` for proof-free degree-`32` `VOLE-ACT` with `45`-byte `Tag` target
(`IssueProof := Unit` for proof-free issuance, `Challenge := FixedBytes 32` for the `32`-byte
`challenge_digest`, `NfSecret = Nullifier = FixedBytes 24` for raw-`nf` mode). -/
abbrev voleActCarriers (PK SK Sig SpendProof : Type) : ActCarriers where
  PK := PK
  SK := SK
  Context := FixedBytes 16
  Challenge := FixedBytes 32
  NfSecret := FixedBytes 24
  Nullifier := FixedBytes 24
  Com := FixedBytes 32
  Opening := FixedBytes 16
  Target := FixedBytes 45
  Sig := Sig
  IssueProof := Unit
  SpendProof := SpendProof

/-- Concrete `VOLE-ACT` `BlindCom` using uniform `16`-byte opening `r` and `kp800ActCom π`. -/
@[expose] noncomputable def voleActBlindCom (π : Equiv.Perm (FixedBytes 100)) :
    BlindCom (ActComMsg (FixedBytes 24) (FixedBytes 16)) (FixedBytes 32) (FixedBytes 16) where
  openSample := ProbComp.uniform (FixedBytes 16)
  eval := kp800ActCom π

/-- Concrete `VOLE-ACT` spend statement type (`144`-byte `hash_instance` payload). -/
abbrev VoleActSpendStmt (PK : Type) : Type :=
  ActSpendStmt PK (FixedBytes 16) (FixedBytes 32) (FixedBytes 24) (FixedBytes 32)

/-- Concrete `VOLE-ACT` spend witness type. -/
abbrev VoleActSpendWit (Sig : Type) : Type :=
  ActSpendWit (FixedBytes 24) (FixedBytes 16) (FixedBytes 32) Sig

/-- Concrete `VOLE-ACT` `ActConfig` (`FixedBytes 45` target view, `maxCredit = 2^64 - 1`,
`proofFreeIssue = true`, `deriveNf = id`). -/
@[expose] noncomputable def voleActConfig {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) (kp800ActTag4 π) sig stmt wit) :
    ActConfig (voleActCarriers PK SK Sig SpendProof) where
  maxCredit := u64Max
  maxCredit_pos := by decide
  nfSecretGen := ProbComp.uniform (FixedBytes 24)
  deriveNf := id
  proofFreeIssue := true
  mint :=
    { com := voleActBlindCom π
      tag := kp800ActTag4 π
      sig := sig
      issueProof := proofFreeIssueSystem _ _ }
  spendSys := spendSys
  spendRel_iff := hRel
  issueRel_iff := fun _ _ => Iff.rfl

/-- Concrete proof-free degree-`32` `VOLE-ACT` `ACT.Scheme`. -/
@[expose] noncomputable def voleActScheme {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) (kp800ActTag4 π) sig stmt wit) :
    ACT.Scheme (actTypes (voleActCarriers PK SK Sig SpendProof)) :=
  commitProveACT (voleActConfig π sig spendSys hRel)

/-! ### Exact spend-circuit equivalence -/

/-- Auxiliary circuit witness for proof-free `VOLE-ACT` spend (`302 B` for `aux` alone: three
`Keccak-p[800, 12]` round-`7` meet-in-the-middle midpoint states of `100 B` each, the sparse `6`-bit
carry/borrow byte of `1 B`, and the `flags` byte of `1 B`; `533 B` total in Variant A including the
`231 B` private witness fields when `s` is `119 B`). -/
structure VoleActSpendAux where
  /-- Round-7 MitM midpoint for `Com(nf, ctx_iss, t, r) = c`. -/
  s7ComOld : KState (ZMod 2)
  /-- Round-7 MitM midpoint for `Tag(c, is_init, x, ctx_iss) = y`. -/
  s7Tag : KState (ZMod 2)
  /-- Round-7 MitM midpoint for `Com(nf_next, ctx_iss, t_next, r_next) = c_next`. -/
  s7ComNew : KState (ZMod 2)
  /-- Sparse 16-bit-chunk carry/borrow byte (bits `0..5` active, bits `6..7 = 0`). -/
  carryByte : Fin 8 → ZMod 2
  /-- Flag byte (bit `0 = is_init`, bits `1..7 = 0`). -/
  flagByte : Fin 8 → ZMod 2

/-- `ZMod 2`-wired proof-free `VOLE-ACT` spend-circuit constraint relation combining
`Keccak-p[800, 12]` `s7` MitM residuals, `sparseBalanceConstraints` (supporting `65`-bit `t + x`),
`flagByteConstraints`, `initZeroConstraints`, and abstract `sig.verify` against the `45`-byte `Tag`
output. Circuit wires live directly in `ZMod 2` (no extension-field bit constraints and no combined
`totalDegree ≤ 32` theorem on the full relation; component degree bounds live in `Keccak800Mitm` and
`SparseCarryAndRange`), and `sig.verify` is left abstract rather than arithmetized. -/
structure VoleActSpendCircuit {PK SK Sig : Type}
    (rc : Fin 12 → Fin 32 → Bool)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleActSpendStmt PK) (wit : VoleActSpendWit Sig)
    (aux : VoleActSpendAux) : Prop where
  /-- Old committed credit `t` fits in `u64`. -/
  t_le : wit.t ≤ u64Max
  /-- Old tag-bound delta `x` fits in `u64`. -/
  x_le : wit.x ≤ u64Max
  /-- New committed credit `tNext` fits in `u64`. -/
  tNext_le : wit.tNext ≤ u64Max
  /-- Public `debit` fits in `u64`. -/
  debit_le : stmt.debit ≤ u64Max
  /-- Raw nullifier matches statement (`deriveNf = id`). -/
  nf_eq : wit.nfSec = stmt.nf
  /-- `Com(old)` MitM meet constraint at round 4 (degree `≤ 27`). -/
  comOld_meet :
    meetResidual rc
      (fixedBytes100ToKState
        (actComState ⟨wit.nfSec, stmt.ctxIss, natToFixedBytesLE 8 wit.t, wit.r⟩))
      aux.s7ComOld = 0
  /-- `Com(old)` `32`-byte output prefix match (degree `≤ 32`). -/
  comOld_out :
    (kp800StateSplitEquiv (kStateToFixedBytes100 (forward5 rc aux.s7ComOld))).1 = wit.c
  /-- `Tag(c, is_init, x, ctx_iss)` MitM meet constraint at round 4 (degree `≤ 27`). -/
  tag_meet :
    meetResidual rc
      (fixedBytes100ToKState
        (actTagState ⟨wit.c, wit.isInit, natToFixedBytesLE 8 wit.x, stmt.ctxIss⟩))
      aux.s7Tag = 0
  /-- Signature verification on the `45`-byte `Tag` output prefix. -/
  sig_ok :
    sig.verify stmt.pk
      (uovTargetOutputEquiv (kStateToFixedBytes100 (forward5 rc aux.s7Tag))).1 wit.s = true
  /-- `Com(new)` MitM meet constraint at round 4 (degree `≤ 27`). -/
  comNew_meet :
    meetResidual rc
      (fixedBytes100ToKState
        (actComState ⟨wit.nfSecNext, stmt.ctxIss, natToFixedBytesLE 8 wit.tNext, wit.rNext⟩))
      aux.s7ComNew = 0
  /-- `Com(new)` `32`-byte output prefix match (degree `≤ 32`). -/
  comNew_out :
    (kp800StateSplitEquiv (kStateToFixedBytes100 (forward5 rc aux.s7ComNew))).1 = stmt.cNext
  /-- Sparse-carry `65`-bit balance constraint `t + x = t_next + debit`. -/
  balance_ok :
    sparseBalanceConstraints
      (fixedBytesToBits (natToFixedBytesLE 8 wit.t))
      (fixedBytesToBits (natToFixedBytesLE 8 wit.x))
      (fixedBytesToBits (natToFixedBytesLE 8 wit.tNext))
      (fixedBytesToBits (natToFixedBytesLE 8 stmt.debit))
      aux.carryByte
  /-- `flags` byte encodes `isInit` in bit `0`. -/
  flag_bit0 : aux.flagByte 0 = BitString.bitVal (ZMod 2) wit.isInit
  /-- `flags` byte satisfies `flagByteConstraints` (boolean bits, zero padding in bits `1..7`). -/
  flag_ok : flagByteConstraints aux.flagByte
  /-- Quadratic `is_init · t_i = 0` constraint on all `64` bits of `t`. -/
  init_zero : initZeroConstraints (aux.flagByte 0) (fixedBytesToBits (natToFixedBytesLE 8 wit.t))

private lemma bitsToNat_u64 {n : ℕ} (hn : n ≤ u64Max) :
    bitsToNat 64 (fixedBytesToBits (natToFixedBytesLE 8 n)) = n :=
  bitsToNat_fixedBytesToBits_natToFixedBytesLE (k := 8)
    (Nat.lt_of_le_of_lt hn (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos))

/-- Exact circuit-to-relation equivalence at `keccakP800Perm rc` (for arbitrary
`rc : Fin 12 → Fin 32 → Bool`): `∃ aux, VoleActSpendCircuit rc sig stmt wit aux` iff `ActSpendRel`
holds for `keccakP800Perm rc`. Wires live directly in `ZMod 2` (no extension-field bit constraints
or combined `totalDegree ≤ 32` theorem on the full relation), and `sig.verify` is left abstract. -/
theorem voleActSpendCircuit_iff {PK SK Sig SpendProof : Type}
    (rc : Fin 12 → Fin 32 → Bool)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleActSpendStmt PK) (wit : VoleActSpendWit Sig) :
    (∃ aux : VoleActSpendAux, VoleActSpendCircuit rc sig stmt wit aux) ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom (keccakP800Perm rc)) (kp800ActTag4 (keccakP800Perm rc)) sig stmt wit := by
  constructor
  · rintro ⟨aux, h⟩
    have hOld := (meetResidual_eq_zero_iff rc _ aux.s7ComOld).mp h.comOld_meet
    have hTag := (meetResidual_eq_zero_iff rc _ aux.s7Tag).mp h.tag_meet
    have hNew := (meetResidual_eq_zero_iff rc _ aux.s7ComNew).mp h.comNew_meet
    have hBal := ((sparseBalanceConstraints_iff _ _ _ _ _).mp h.balance_ok).1
    rw [bitsToNat_u64 h.t_le, bitsToNat_u64 h.x_le, bitsToNat_u64 h.tNext_le,
      bitsToNat_u64 h.debit_le] at hBal
    exact
      { t_le := h.t_le
        x_le := h.x_le
        tNext_le := h.tNext_le
        debit_le := h.debit_le
        balance_eq := hBal
        init_guard := fun hinit => by
          have hbits := (initZeroConstraints_iff_imp (h.flag_ok.1 0) _).mp h.init_zero
            (by simp only [h.flag_bit0, hinit, BitString.bitVal_true])
          exact (bitsToNat_u64 h.t_le).symm.trans ((bitsToNat_eq_zero_iff 64 _).mpr hbits)
        nf_eq := h.nf_eq
        com_eq := by
          simpa only [voleActBlindCom, kp800ActCom, keccakP800Perm_apply, ← hOld] using h.comOld_out
        sig_valid := by
          simpa only [kp800ActTag4, kp800ActTag4OfInput, toActTagInput, keccakP800Perm_apply,
            ← hTag] using h.sig_ok
        comNext_eq := by
          simpa only [voleActBlindCom, kp800ActCom, keccakP800Perm_apply, ← hNew] using
            h.comNew_out }
  · intro h
    let tb := fixedBytesToBits (natToFixedBytesLE 8 wit.t)
    let xb := fixedBytesToBits (natToFixedBytesLE 8 wit.x)
    let tnb := fixedBytesToBits (natToFixedBytesLE 8 wit.tNext)
    let db := fixedBytesToBits (natToFixedBytesLE 8 stmt.debit)
    let fb : Fin 8 → ZMod 2 := fun i => if i = 0 then BitString.bitVal (ZMod 2) wit.isInit else 0
    have hfb : flagByteConstraints fb := (flagByteConstraints_iff fb).mpr
      ⟨by cases hi : wit.isInit <;> simp [fb, hi], fun i hi => ite_eq_right hi⟩
    refine ⟨⟨middle3 rc (forward4 rc (fixedBytes100ToKState
          (actComState ⟨wit.nfSec, stmt.ctxIss, natToFixedBytesLE 8 wit.t, wit.r⟩))),
        middle3 rc (forward4 rc (fixedBytes100ToKState
          (actTagState ⟨wit.c, wit.isInit, natToFixedBytesLE 8 wit.x, stmt.ctxIss⟩))),
        middle3 rc (forward4 rc (fixedBytes100ToKState
          (actComState ⟨wit.nfSecNext, stmt.ctxIss, natToFixedBytesLE 8 wit.tNext, wit.rNext⟩))),
        encodeCarries tb xb tnb db, fb⟩,
      { t_le := h.t_le
        x_le := h.x_le
        tNext_le := h.tNext_le
        debit_le := h.debit_le
        nf_eq := h.nf_eq
        comOld_meet := (meetResidual_eq_zero_iff _ _ _).mpr rfl
        comOld_out := by
          simpa only [voleActBlindCom, kp800ActCom, keccakP800Perm_apply] using h.com_eq
        tag_meet := (meetResidual_eq_zero_iff _ _ _).mpr rfl
        sig_ok := by
          simpa only [kp800ActTag4, kp800ActTag4OfInput, toActTagInput, keccakP800Perm_apply] using
            h.sig_valid
        comNew_meet := (meetResidual_eq_zero_iff _ _ _).mpr rfl
        comNew_out := by
          simpa only [voleActBlindCom, kp800ActCom, keccakP800Perm_apply] using h.comNext_eq
        balance_ok := (sparseBalanceConstraints_iff tb xb tnb db _).mpr
          ⟨by
            rw [bitsToNat_u64 h.t_le, bitsToNat_u64 h.x_le, bitsToNat_u64 h.tNext_le,
              bitsToNat_u64 h.debit_le]
            exact h.balance_eq, rfl⟩
        flag_bit0 := rfl
        flag_ok := hfb
        init_zero := (initZeroConstraints_iff_imp (hfb.1 0) tb).mpr fun hb0 => by
          have hinit : wit.isInit = true := by
            cases hi : wit.isInit <;> simp [fb, hi] at hb0 ⊢
          exact (bitsToNat_eq_zero_iff 64 tb).mp
            ((bitsToNat_u64 h.t_le).trans (h.init_guard hinit)) }⟩

/-! ### Multi-round correctness -/

/-- Full multi-round `ACT.Scheme.Correct` for `voleActScheme` over any signature scheme `sig`
satisfying perfect `sig.Correct` and any complete spend proof system `spendSys`
(`spendSys.Complete`). Note that `sig.Correct` is not satisfied by schemes whose key-generation
support includes degenerate keys (such as the all-zero map in raw ideal UOV). -/
theorem voleActScheme_correct {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) (kp800ActTag4 π) sig stmt wit) :
    (voleActScheme π sig spendSys hRel).Correct :=
  commitProveACT_correct (voleActConfig π sig spendSys hRel) hSig
    (proofFreeIssueSystem_complete _ _) hSpend

/-! ### Three proof-free-issuance necessity ablations (probability-1, 2-oracle-query attacks) -/

/-- Ablation 1 tag: drops `is_init` from `kp800ActTag4` (forces `isInit := false`). -/
@[expose] def kp800ActTagNoIsInit (π : Equiv.Perm (FixedBytes 100))
    (c : FixedBytes 32) (attr : ActTagAttr (FixedBytes 16)) : FixedBytes 45 :=
  kp800ActTag4 π c { attr with isInit := false }

/-- Ablation 2 tag: drops `ctx_iss` from `kp800ActTag4` (forces `ctxIss := 0`). -/
@[expose] def kp800ActTagNoCtxIss (π : Equiv.Perm (FixedBytes 100))
    (c : FixedBytes 32) (attr : ActTagAttr (FixedBytes 16)) : FixedBytes 45 :=
  kp800ActTag4 π c { attr with ctxIss := 0 }

/-- Two-query inflation adversary for Ablation 1 (no `is_init`) and Ablation 3
(no `is_init → t = 0`): issues `c = Com(0, ctx, 1, 0)` with `c₀ = 1`, then spends `debit = 2`
claiming `isInit = claimInit`, `t = 1`, `x = 1`, `tNext = 0`. -/
@[expose] def actInflationAblationAdv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleActSpendStmt PK → VoleActSpendWit Sig → ProbComp SpendProof)
    (claimInit : Bool) (ctx : FixedBytes 16) (chal : FixedBytes 32) :
    ACT.ConsAdversary (actTypes (voleActCarriers PK SK Sig SpendProof)) :=
  fun pk _vk? => do
    let nf : FixedBytes 24 := 0
    let r : FixedBytes 16 := 0
    let c := kp800ActCom π ⟨nf, ctx, 1⟩ r
    let resp? ← ProbOracleComp.query
      (ACT.ConsQuery.issue (T := actTypes (voleActCarriers PK SK Sig SpendProof)) ⟨c, ()⟩ 1 ctx)
    match resp? with
    | none => return ()
    | some resp =>
      let cNext := kp800ActCom π ⟨nf, ctx, 0⟩ r
      let stmt : VoleActSpendStmt PK := ⟨pk, ctx, chal, nf, 2, cNext⟩
      let wit : VoleActSpendWit Sig := ⟨nf, 1, r, 1, claimInit, c, resp.sig, nf, 0, r⟩
      let pf ← ProbOracleComp.sample (prove stmt wit)
      let _ ← ProbOracleComp.query
        (ACT.ConsQuery.spend (T := actTypes (voleActCarriers PK SK Sig SpendProof))
          ⟨nf, 2, cNext, pf⟩ ctx chal)
      return ()

/-- `actInflationAblationAdv` makes at most `2` oracle queries (`1` `.issue` + `1` `.spend`). -/
theorem actInflationAblationAdv_queryBound {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleActSpendStmt PK → VoleActSpendWit Sig → ProbComp SpendProof)
    (claimInit : Bool) (ctx : FixedBytes 16) (chal : FixedBytes 32)
    (pk : PK) (vk? : Option PK) :
    (actInflationAblationAdv (SK := SK) π prove claimInit ctx chal pk vk?).IsQueryBounded 2 := by
  dsimp only [actInflationAblationAdv]
  refine ProbOracleComp.isCostBounded_query_bind fun resp? => ?_
  cases resp? with
  | none => exact .pure () 1
  | some _ =>
    exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind fun _ => .pure () 0

/-- Two-query cross-context laundering adversary for Ablation 2 (no `ctx_iss` in `Tag`): commits
`c = Com(0, ctx₂, 0, 0)`, issues `1` credit under `ctx₁`, then spends `1` credit under `ctx₂`
(where `totalIssued ctx₂ = 0 < 1 = totalSpent ctx₂`). -/
@[expose] def actCrossCtxAblationAdv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleActSpendStmt PK → VoleActSpendWit Sig → ProbComp SpendProof)
    (ctx₁ ctx₂ : FixedBytes 16) (chal : FixedBytes 32) :
    ACT.ConsAdversary (actTypes (voleActCarriers PK SK Sig SpendProof)) :=
  fun pk _vk? => do
    let nf : FixedBytes 24 := 0
    let r : FixedBytes 16 := 0
    let c := kp800ActCom π ⟨nf, ctx₂, 0⟩ r
    let resp? ← ProbOracleComp.query
      (ACT.ConsQuery.issue (T := actTypes (voleActCarriers PK SK Sig SpendProof)) ⟨c, ()⟩ 1 ctx₁)
    match resp? with
    | none => return ()
    | some resp =>
      let cNext := kp800ActCom π ⟨nf, ctx₂, 0⟩ r
      let stmt : VoleActSpendStmt PK := ⟨pk, ctx₂, chal, nf, 1, cNext⟩
      let wit : VoleActSpendWit Sig := ⟨nf, 0, r, 1, true, c, resp.sig, nf, 0, r⟩
      let pf ← ProbOracleComp.sample (prove stmt wit)
      let _ ← ProbOracleComp.query
        (ACT.ConsQuery.spend (T := actTypes (voleActCarriers PK SK Sig SpendProof))
          ⟨nf, 1, cNext, pf⟩ ctx₂ chal)
      return ()

/-- `actCrossCtxAblationAdv` makes at most `2` oracle queries (`1` `.issue` + `1` `.spend`). -/
theorem actCrossCtxAblationAdv_queryBound {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (prove : VoleActSpendStmt PK → VoleActSpendWit Sig → ProbComp SpendProof)
    (ctx₁ ctx₂ : FixedBytes 16) (chal : FixedBytes 32)
    (pk : PK) (vk? : Option PK) :
    (actCrossCtxAblationAdv (SK := SK) π prove ctx₁ ctx₂ chal pk vk?).IsQueryBounded 2 := by
  dsimp only [actCrossCtxAblationAdv]
  refine ProbOracleComp.isCostBounded_query_bind fun resp? => ?_
  cases resp? with
  | none => exact .pure () 1
  | some _ =>
    exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind fun _ => .pure () 0

private lemma one_le_u64Max : 1 ≤ u64Max := by decide
private lemma two_le_u64Max : 2 ≤ u64Max := by decide

private lemma twoQueryConsAttack_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (tag : FixedBytes 32 → ActTagAttr (FixedBytes 16) → FixedBytes 45)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) tag sig stmt wit)
    (mode : ACT.VerifiabilityMode)
    (c cNext : FixedBytes 32) (ctxIss ctxSpend : FixedBytes 16) (chal : FixedBytes 32)
    (debit : ℕ) (hDebit : debit ≤ u64Max)
    (mkWit : Sig → VoleActSpendWit Sig)
    (adv : ACT.ConsAdversary (actTypes (voleActCarriers PK SK Sig SpendProof)))
    (hAdv : ∀ pk vk?, adv pk vk? = do
      let resp? ← ProbOracleComp.query
        (ACT.ConsQuery.issue (T := actTypes (voleActCarriers PK SK Sig SpendProof))
          ⟨c, ()⟩ 1 ctxIss)
      match resp? with
      | none => return ()
      | some resp =>
        let pf ← ProbOracleComp.sample
          (spendSys.prove ⟨pk, ctxSpend, chal, 0, debit, cNext⟩ (mkWit resp.sig))
        let _ ← ProbOracleComp.query
          (ACT.ConsQuery.spend (T := actTypes (voleActCarriers PK SK Sig SpendProof))
            ⟨0, debit, cNext, pf⟩ ctxSpend chal)
        return ())
    (hWin : (if ctxIss = ctxSpend then 1 else 0) < debit)
    (hVer : ∀ (pk : PK) (σ : Sig),
      sig.verify pk (tag c ⟨true, 1, ctxIss⟩) σ = true →
      ∀ pf ∈ (spendSys.prove ⟨pk, ctxSpend, chal, 0, debit, cNext⟩
          (mkWit σ)).eval.support,
        spendSys.verify ⟨pk, ctxSpend, chal, 0, debit, cNext⟩ pf = true) :
    let cfg : ActConfig (voleActCarriers PK SK Sig SpendProof) :=
      { maxCredit := u64Max, maxCredit_pos := one_le_u64Max,
        nfSecretGen := ProbComp.uniform (FixedBytes 24), deriveNf := id,
        proofFreeIssue := true,
        mint := ⟨voleActBlindCom π, tag, sig, proofFreeIssueSystem _ _⟩,
        spendSys := spendSys, spendRel_iff := hRel, issueRel_iff := fun _ _ => Iff.rfl }
    Experiment.succProbability (ACT.consExperiment (commitProveACT cfg) mode adv) = 1 := by
  intro cfg
  have heval : (ACT.consExperiment (commitProveACT cfg) mode adv).eval = PMF.pure true := by
    simp only [ACT.consExperiment,
      show (commitProveACT cfg).keyGen = (fun kp => ⟨kp.1, kp.1, kp.2⟩) <$> sig.keyGen from rfl,
      pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp => ?_
    rw [hAdv]
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      pmf_norm]
    have hq1 : ((ACT.consOracle (commitProveACT cfg) ⟨kp.1, kp.1, kp.2⟩
        (.issue ⟨c, ()⟩ 1 ctxIss)).run ⟨[], [], [], [], []⟩).eval =
        (sig.sign kp.2 (tag c ⟨true, 1, ctxIss⟩)).eval.bind fun σ =>
          PMF.pure (some ⟨1, σ⟩, ⟨[(ctxIss, 1)], [], [], [], []⟩) := by
      simp only [StateT.run, ACT.consOracle, commitProveACT, cfg, actValidInitCredit, actIssueAttr,
        proofFreeIssueSystem, Nat.zero_lt_one, one_le_u64Max, and_self, decide_true, Bool.true_or,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    rw [hq1]
    simp only [pmf_norm, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_lift, StateT.run_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun σ hσ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun pf hpf => ?_
    have hok := hVer kp.1 σ (hSig kp hkp _ σ hσ) pf hpf
    simp only [StateT.run, ACT.consOracle, commitProveACT, cfg, hDebit, decide_true, hok,
      Bool.and_self, ↓reduceIte, List.not_mem_nil, decide_false, Bool.false_eq_true,
      ACT.consAccept, ACT.ConsState.totalIssued, ACT.ConsState.totalRefunded,
      ACT.ConsState.totalSpent, ACT.sumForCtx, List.map_cons, List.map_nil, List.any_cons,
      List.any_nil, List.filter_cons, List.filter_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Bool.or_false, pmf_norm]
    by_cases hctx : ctxIss = ctxSpend
    · simp only [hctx, ↓reduceIte] at hWin
      simp only [hctx, decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, hWin]
    · simp only [hctx, ↓reduceIte] at hWin
      simp only [hctx, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil,
        hWin, decide_true]
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-- **Ablation 1 (`is_init` in `Tag` is necessary):** assuming `sig.Correct` (perfect correctness,
not satisfied by raw ideal UOV) and `spendSys.Complete`, omitting `is_init` from `Tag` in proof-free
`VOLE-ACT` lets `actInflationAblationAdv` (with `claimInit = false`) win `ACT.consExperiment` with
probability `1`. Its `2`-query oracle-query bound is proved in `actInflationAblationAdv_queryBound`
(no running-time bound). -/
theorem ablation_noIsInit_cons_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) (kp800ActTagNoIsInit π) sig stmt wit)
    (mode : ACT.VerifiabilityMode) (ctx : FixedBytes 16) (chal : FixedBytes 32) :
    let cfg : ActConfig (voleActCarriers PK SK Sig SpendProof) :=
      { maxCredit := u64Max, maxCredit_pos := by decide,
        nfSecretGen := ProbComp.uniform (FixedBytes 24), deriveNf := id,
        proofFreeIssue := true,
        mint := ⟨voleActBlindCom π, kp800ActTagNoIsInit π, sig, proofFreeIssueSystem _ _⟩,
        spendSys := spendSys, spendRel_iff := hRel, issueRel_iff := fun _ _ => Iff.rfl }
    Experiment.succProbability
      (ACT.consExperiment (commitProveACT cfg) mode
        (actInflationAblationAdv π spendSys.prove false ctx chal)) = 1 :=
  twoQueryConsAttack_eq_one π (kp800ActTagNoIsInit π) sig hSig spendSys hRel mode
    (kp800ActCom π ⟨0, ctx, 1⟩ 0)
    (kp800ActCom π ⟨0, ctx, 0⟩ 0)
    ctx ctx chal 2 two_le_u64Max
    (fun σ => ⟨0, 1, 0, 1, false, kp800ActCom π ⟨0, ctx, 1⟩ 0, σ, 0, 0, 0⟩)
    (actInflationAblationAdv π spendSys.prove false ctx chal)
    (fun _ _ => congrArg (ProbOracleComp.query _ >>= ·) (funext fun | none => rfl | some _ => rfl))
    (by simp only [↓reduceIte, Nat.one_lt_ofNat])
    fun _ _ hsig pf hpf => hSpend _ _ ((hRel _ _).mpr
      { t_le := one_le_u64Max
        x_le := one_le_u64Max
        tNext_le := Nat.zero_le _
        debit_le := two_le_u64Max
        balance_eq := rfl
        init_guard := fun h => Bool.noConfusion h
        nf_eq := rfl
        com_eq := rfl
        sig_valid := hsig
        comNext_eq := rfl }) pf hpf

/-- **Ablation 2 (`ctx_iss` in `Tag` is necessary):** assuming `sig.Correct` (perfect correctness,
not satisfied by raw ideal UOV) and `spendSys.Complete`, omitting `ctx_iss` from `Tag` in proof-free
`VOLE-ACT` lets `actCrossCtxAblationAdv` win per-context `ACT.consExperiment` with probability `1`
for any `ctx₁ ≠ ctx₂`. Its `2`-query oracle-query bound is proved in
`actCrossCtxAblationAdv_queryBound` (no running-time bound). -/
theorem ablation_noCtxIss_cons_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) (kp800ActTagNoCtxIss π) sig stmt wit)
    (mode : ACT.VerifiabilityMode) {ctx₁ ctx₂ : FixedBytes 16} (hne : ctx₁ ≠ ctx₂)
    (chal : FixedBytes 32) :
    let cfg : ActConfig (voleActCarriers PK SK Sig SpendProof) :=
      { maxCredit := u64Max, maxCredit_pos := by decide,
        nfSecretGen := ProbComp.uniform (FixedBytes 24), deriveNf := id,
        proofFreeIssue := true,
        mint := ⟨voleActBlindCom π, kp800ActTagNoCtxIss π, sig, proofFreeIssueSystem _ _⟩,
        spendSys := spendSys, spendRel_iff := hRel, issueRel_iff := fun _ _ => Iff.rfl }
    Experiment.succProbability
      (ACT.consExperiment (commitProveACT cfg) mode
        (actCrossCtxAblationAdv π spendSys.prove ctx₁ ctx₂ chal)) = 1 :=
  twoQueryConsAttack_eq_one π (kp800ActTagNoCtxIss π) sig hSig spendSys hRel mode
    (kp800ActCom π ⟨0, ctx₂, 0⟩ 0)
    (kp800ActCom π ⟨0, ctx₂, 0⟩ 0)
    ctx₁ ctx₂ chal 1 one_le_u64Max
    (fun σ => ⟨0, 0, 0, 1, true, kp800ActCom π ⟨0, ctx₂, 0⟩ 0, σ, 0, 0, 0⟩)
    (actCrossCtxAblationAdv π spendSys.prove ctx₁ ctx₂ chal)
    (fun _ _ => congrArg (ProbOracleComp.query _ >>= ·) (funext fun | none => rfl | some _ => rfl))
    (by simp only [hne, ↓reduceIte, Nat.zero_lt_one])
    fun _ _ hsig pf hpf => hSpend _ _ ((hRel _ _).mpr
      { t_le := Nat.zero_le _
        x_le := one_le_u64Max
        tNext_le := Nat.zero_le _
        debit_le := one_le_u64Max
        balance_eq := rfl
        init_guard := fun _ => rfl
        nf_eq := rfl
        com_eq := rfl
        sig_valid := hsig
        comNext_eq := rfl }) pf hpf

/-- Ablated ACT spend relation identical to `ActSpendRel` except the `init_guard`
(`isInit = true → t = 0`) field is dropped (allowing `isInit = true` with arbitrary
`t ≤ u64Max`). -/
structure VoleActSpendRelNoInitZero {PK SK Sig : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleActSpendStmt PK) (wit : VoleActSpendWit Sig) : Prop where
  /-- Old committed credit `t` fits in `u64`. -/
  t_le : wit.t ≤ u64Max
  /-- Old tag-bound delta `x` fits in `u64`. -/
  x_le : wit.x ≤ u64Max
  /-- New committed credit `tNext` fits in `u64`. -/
  tNext_le : wit.tNext ≤ u64Max
  /-- Public `debit` fits in `u64`. -/
  debit_le : stmt.debit ≤ u64Max
  /-- Exact non-wrapping balance conservation `t + x = tNext + debit`. -/
  balance_eq : wit.t + wit.x = wit.tNext + stmt.debit
  /-- Raw nullifier matches statement (`deriveNf = id`). -/
  nf_eq : wit.nfSec = stmt.nf
  /-- Old commitment opens to `(nfSec, ctxIss, t)` under `r`. -/
  com_eq : kp800ActCom π ⟨wit.nfSec, stmt.ctxIss, wit.t⟩ wit.r = wit.c
  /-- Issuer signature verifies on the full four-argument tag. -/
  sig_valid : sig.verify stmt.pk
    (kp800ActTag4 π wit.c ⟨wit.isInit, wit.x, stmt.ctxIss⟩) wit.s = true
  /-- New commitment `cNext` opens to `(nfSecNext, ctxIss, tNext)` under `rNext`. -/
  comNext_eq : kp800ActCom π ⟨wit.nfSecNext, stmt.ctxIss, wit.tNext⟩ wit.rNext = stmt.cNext

/-- **Ablation 3 (`is_init → t = 0` constraint is necessary):** assuming `sig.Correct` (perfect
correctness, not satisfied by raw ideal UOV) and `baseSpend.Complete` for a relation implied by
`VoleActSpendRelNoInitZero`, keeping the full four-argument `kp800ActTag4` and proof-free issuance
while dropping the `is_init → t = 0` spend guard lets `actInflationAblationAdv` (with
`claimInit = true`) win `ACT.consExperiment` with probability `1`. Its `2`-query oracle-query bound
is proved in `actInflationAblationAdv_queryBound` (no running-time bound). -/
theorem ablation_noInitZero_cons_eq_one {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (baseSpend : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hBase : baseSpend.Complete)
    (hRelaxed : ∀ (stmt : VoleActSpendStmt PK) (wit : VoleActSpendWit Sig),
      VoleActSpendRelNoInitZero π sig stmt wit → baseSpend.rel stmt wit)
    (mode : ACT.VerifiabilityMode) (ctx : FixedBytes 16) (chal : FixedBytes 32) :
    let ablatedScheme : ACT.Scheme (actTypes (voleActCarriers PK SK Sig SpendProof)) :=
      voleActScheme π sig
        { rel := ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
            (voleActBlindCom π) (kp800ActTag4 π) sig
          prove := baseSpend.prove, verify := baseSpend.verify, simProve := baseSpend.simProve }
        (fun _ _ => Iff.rfl)
    Experiment.succProbability
      (ACT.consExperiment ablatedScheme mode
        (actInflationAblationAdv π baseSpend.prove true ctx chal)) = 1 :=
  twoQueryConsAttack_eq_one π (kp800ActTag4 π) sig hSig
    { rel := ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom π) (kp800ActTag4 π) sig
      prove := baseSpend.prove, verify := baseSpend.verify, simProve := baseSpend.simProve }
    (fun _ _ => Iff.rfl) mode
    (kp800ActCom π ⟨0, ctx, 1⟩ 0)
    (kp800ActCom π ⟨0, ctx, 0⟩ 0)
    ctx ctx chal 2 two_le_u64Max
    (fun σ => ⟨0, 1, 0, 1, true, kp800ActCom π ⟨0, ctx, 1⟩ 0, σ, 0, 0, 0⟩)
    (actInflationAblationAdv π baseSpend.prove true ctx chal)
    (fun _ _ => congrArg (ProbOracleComp.query _ >>= ·) (funext fun | none => rfl | some _ => rfl))
    (by simp only [↓reduceIte, Nat.one_lt_ofNat])
    fun _ _ hsig pf hpf => hBase _ _ (hRelaxed _ _
      { t_le := one_le_u64Max
        x_le := one_le_u64Max
        tNext_le := Nat.zero_le _
        debit_le := two_le_u64Max
        balance_eq := rfl
        nf_eq := rfl
        com_eq := rfl
        sig_valid := hsig
        comNext_eq := rfl }) pf hpf

/-! ### Checked non-vacuity and boundary witnesses -/

private example :
    let rc : Fin 12 → Fin 32 → Bool := fun _ _ => false
    let π := keccakP800Perm rc
    let sig : Signature.Scheme Bool Bool (FixedBytes 45) (Bool × FixedBytes 45) :=
      ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
    let spendSys : PresentationSystem (VoleActSpendStmt Bool)
        (VoleActSpendWit (Bool × FixedBytes 45)) (VoleActSpendWit (Bool × FixedBytes 45)) :=
      ⟨fun stmt wit => ∃ aux, VoleActSpendCircuit rc sig stmt wit aux,
        fun _ wit => pure wit,
        fun stmt pf => checkActSpendRel (C := voleActCarriers Bool Bool (Bool × FixedBytes 45)
            (VoleActSpendWit (Bool × FixedBytes 45)))
          u64Max true id (voleActBlindCom π) (kp800ActTag4 π) sig stmt pf,
        fun _ => pure ⟨0, 0, 0, 0, false, 0, (false, 0), 0, 0, 0⟩⟩
    let hRel := fun stmt wit => voleActSpendCircuit_iff
      (SpendProof := VoleActSpendWit (Bool × FixedBytes 45)) rc sig stmt wit
    let S := voleActScheme π sig spendSys hRel
    let badStmt : VoleActSpendStmt Bool := ⟨true, 0, 0, 0, 2, 0⟩
    let badWit : VoleActSpendWit (Bool × FixedBytes 45) :=
      ⟨0, 1, 0, 1, true, 0, (true, 0), 0, 0, 0⟩
    S.Correct ∧
      (¬ ∃ aux, VoleActSpendCircuit rc sig badStmt badWit aux) ∧
      Experiment.succProbability (ACT.consExperiment S .pub (fun _ _ => pure ())) < 1 := by
  intro rc π sig spendSys hRel S badStmt badWit
  have hSig : sig.Correct := fun keys hkeys msg s hs => by
    simp only [sig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hs
    subst hkeys hs
    simp only [sig, decide_true]
  have hSpend : spendSys.Complete := fun stmt wit hrel pf hpf => by
    simp only [spendSys, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpf
    subst hpf
    exact (checkActSpendRel_eq_true_iff (C := voleActCarriers Bool Bool (Bool × FixedBytes 45)
      (VoleActSpendWit (Bool × FixedBytes 45))) _ _ _ _ _ _ _ _).mpr ((hRel stmt pf).mp hrel)
  have hconsZero :
      Experiment.succProbability (ACT.consExperiment S .pub (fun _ _ => pure ())) = 0 := by
    simp only [Experiment.succProbability, Game.succProbability, ACT.consExperiment, S,
      voleActScheme, voleActConfig, commitProveACT, sig, ProbOracleComp.runState_pure,
      StateT.run_pure, ACT.consAccept, List.map_nil, List.any_nil, pmf_norm, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]
  exact ⟨voleActScheme_correct π sig hSig spendSys hSpend hRel,
    fun h => Nat.one_ne_zero (((hRel badStmt badWit).mp h).init_guard rfl),
    hconsZero.symm ▸ zero_lt_one⟩

private example :
    let π : Equiv.Perm (FixedBytes 100) := Equiv.refl _
    let sig : Signature.Scheme Bool Bool (FixedBytes 45) (Bool × FixedBytes 45) :=
      ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
    let mkSys (tag : FixedBytes 32 → ActTagAttr (FixedBytes 16) → FixedBytes 45) :
        PresentationSystem (VoleActSpendStmt Bool) (VoleActSpendWit (Bool × FixedBytes 45))
          (VoleActSpendWit (Bool × FixedBytes 45)) :=
      ⟨ActSpendRel (C := voleActCarriers Bool Bool (Bool × FixedBytes 45)
          (VoleActSpendWit (Bool × FixedBytes 45))) u64Max true id (voleActBlindCom π) tag sig,
        fun _ wit => pure wit,
        checkActSpendRel (C := voleActCarriers Bool Bool (Bool × FixedBytes 45)
          (VoleActSpendWit (Bool × FixedBytes 45))) u64Max true id (voleActBlindCom π) tag sig,
        fun _ => pure ⟨0, 0, 0, 0, false, 0, (false, 0), 0, 0, 0⟩⟩
    let ctx₁ : FixedBytes 16 := 0
    let ctx₂ : FixedBytes 16 := fun _ => 1
    let chal : FixedBytes 32 := 0
    let sys1 := mkSys (kp800ActTagNoIsInit π)
    let sys2 := mkSys (kp800ActTagNoCtxIss π)
    let sys3 : PresentationSystem (VoleActSpendStmt Bool)
        (VoleActSpendWit (Bool × FixedBytes 45)) (VoleActSpendWit (Bool × FixedBytes 45)) :=
      ⟨VoleActSpendRelNoInitZero π sig, fun _ wit => pure wit,
        fun stmt wit =>
          decide (wit.t ≤ u64Max ∧ wit.x ≤ u64Max ∧ wit.tNext ≤ u64Max ∧
            stmt.debit ≤ u64Max ∧ wit.t + wit.x = wit.tNext + stmt.debit ∧
            wit.nfSec = stmt.nf ∧
            kp800ActCom π ⟨wit.nfSec, stmt.ctxIss, wit.t⟩ wit.r = wit.c ∧
            kp800ActCom π ⟨wit.nfSecNext, stmt.ctxIss, wit.tNext⟩ wit.rNext = stmt.cNext) &&
          sig.verify stmt.pk (kp800ActTag4 π wit.c ⟨wit.isInit, wit.x, stmt.ctxIss⟩) wit.s,
        fun _ => pure ⟨0, 0, 0, 0, false, 0, (false, 0), 0, 0, 0⟩⟩
    let cfg1 : ActConfig (voleActCarriers Bool Bool (Bool × FixedBytes 45)
        (VoleActSpendWit (Bool × FixedBytes 45))) :=
      { maxCredit := u64Max, maxCredit_pos := one_le_u64Max,
        nfSecretGen := ProbComp.uniform (FixedBytes 24), deriveNf := id,
        proofFreeIssue := true,
        mint := ⟨voleActBlindCom π, kp800ActTagNoIsInit π, sig, proofFreeIssueSystem _ _⟩,
        spendSys := sys1, spendRel_iff := fun _ _ => Iff.rfl, issueRel_iff := fun _ _ => Iff.rfl }
    let cfg2 : ActConfig (voleActCarriers Bool Bool (Bool × FixedBytes 45)
        (VoleActSpendWit (Bool × FixedBytes 45))) :=
      { maxCredit := u64Max, maxCredit_pos := one_le_u64Max,
        nfSecretGen := ProbComp.uniform (FixedBytes 24), deriveNf := id,
        proofFreeIssue := true,
        mint := ⟨voleActBlindCom π, kp800ActTagNoCtxIss π, sig, proofFreeIssueSystem _ _⟩,
        spendSys := sys2, spendRel_iff := fun _ _ => Iff.rfl, issueRel_iff := fun _ _ => Iff.rfl }
    let s3 := voleActScheme π sig
      { rel := ActSpendRel (C := voleActCarriers Bool Bool (Bool × FixedBytes 45)
            (VoleActSpendWit (Bool × FixedBytes 45)))
          u64Max true id (voleActBlindCom π) (kp800ActTag4 π) sig
        prove := sys3.prove, verify := sys3.verify, simProve := sys3.simProve }
      (fun _ _ => Iff.rfl)
    kp800ActTag2 π 0 ⟨true, 7, ctx₂⟩ = kp800ActTag4 π 0 ⟨false, 7, 0⟩ ∧
      Experiment.succProbability (ACT.consExperiment (commitProveACT cfg1) .priv
        (actInflationAblationAdv π sys1.prove false ctx₁ chal)) = 1 ∧
      Experiment.succProbability (ACT.consExperiment (commitProveACT cfg2) .priv
        (actCrossCtxAblationAdv π sys2.prove ctx₁ ctx₂ chal)) = 1 ∧
      Experiment.succProbability (ACT.consExperiment s3 .priv
        (actInflationAblationAdv π sys3.prove true ctx₁ chal)) = 1 := by
  intro π sig mkSys ctx₁ ctx₂ chal sys1 sys2 sys3 cfg1 cfg2 s3
  have hSig : sig.Correct := fun keys hkeys msg s hs => by
    simp only [sig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hs
    subst hkeys hs
    simp only [sig, decide_true]
  have hComp (tag) : (mkSys tag).Complete := fun stmt wit hrel pf hpf => by
    simp only [mkSys, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpf
    subst hpf
    exact (checkActSpendRel_eq_true_iff (C := voleActCarriers Bool Bool (Bool × FixedBytes 45)
      (VoleActSpendWit (Bool × FixedBytes 45))) _ _ _ _ _ _ _ _).mpr hrel
  have hComp3 : sys3.Complete := fun stmt wit hrel pf hpf => by
    simp only [sys3, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpf
    subst hpf
    simp only [sys3, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hrel.t_le, hrel.x_le, hrel.tNext_le, hrel.debit_le, hrel.balance_eq, hrel.nf_eq,
      hrel.com_eq, hrel.comNext_eq⟩, hrel.sig_valid⟩
  have hctxNe : ctx₁ ≠ ctx₂ := fun h =>
    absurd (congrFun h ⟨0, by decide⟩) (by decide : (0 : Byte) ≠ 1)
  exact ⟨kp800ActTag2_eq_kp800ActTag4 π _ _,
    ablation_noIsInit_cons_eq_one π sig hSig sys1 (hComp _) (fun _ _ => Iff.rfl) .priv ctx₁ chal,
    ablation_noCtxIss_cons_eq_one π sig hSig sys2 (hComp _) (fun _ _ => Iff.rfl) .priv hctxNe chal,
    ablation_noInitZero_cons_eq_one π sig hSig sys3 hComp3 (fun _ _ => id) .priv ctx₁ chal⟩

end Cslib.Crypto.AnonymousToken.VoleAct
