/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Multi-Party Globally Consistent XOR-Homomorphic Bit Commitment (`fMultiHCom`)

This module defines the `n`-party globally consistent (1-to-all) XOR-homomorphic bit-commitment
ideal functionality `fMultiHCom n cap` for this library's call-bounded, static-corruption,
pull-based UC execution model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, adapting
[Canetti2020], Section 4, and [CanettiFischlin2001], Figure 2; oracle call counts only, with
unbounded local computation). It also provides the consistency-check keys (`CheckKey`, `VerKey`)
and disjoint pairwise slot layout (`multiHComPairCap`, `multiHComDataSlot`, `multiHComMaskSlot`,
`multiHComCheckIds`) used by `MultiHComProtocol.lean` in targeting `fMultiHCom n cap` from
pairwise two-party `fHCom2` instances (reusing unordered-pair session indexing from
`CslibFrontier/Crypto/Protocols/UC/PairEmbed.lean`). This module provides the ideal functionality,
consistency-check keys, and slot layout only; the simulator, invariant proofs, honest-run
completeness, and UC realization proofs are open and tracked under `#1212`.

## Boundary cases (`n = 0`, `n = 1`, `n = 2`)

* `n = 0`: `Fin 0` is empty, `pairCount 0 = 0`, and no party or backdoor query can be formed.
* `n = 1`: `pairCount 1 = 0`; the unique party `0 : Fin 1` has no distinct peer `j ≠ 0`, so party
  inputs `queryCommit` and `queryOpen` (`stepInput`) always return `none`, whereas `stepBackdoor`
  still inspects bank `0`'s status.
* `n = 2`: `pairCount 2 = 1` with unique pair `(0, 1)`, making `fMultiHCom 2 cap` analogous to
  `fHCom2 cap` with `sender`-tagged ports (no formal equivalence theorem is proved here).

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComInput`, `MultiHComOutput`, `MultiHComBackdoor`,
  `MultiHComBank`, `MultiHComState`, `fMultiHCom`: interface, state, and ideal functionality for
  `n`-party globally consistent XOR-homomorphic bit commitment.
* `Cslib.Crypto.Protocols.UC.CheckKey`, `VerKey`, `multiHComPairCap`, `multiHComDataSlot`,
  `multiHComMaskSlot`, `multiHComCheckIds`: consistency-check keys, capacity schedule, and disjoint
  pairwise slot layout (`κ + 1` check rounds per challenger so `κ = 0` has non-empty verification).

## Main results

* `Cslib.Crypto.Protocols.UC.fMultiHCom_polyBounded`: zero-call budget bound for `fMultiHCom`.
* `Cslib.Crypto.Protocols.UC.MultiHComState.stepInput_queryCommit_snd`,
  `Cslib.Crypto.Protocols.UC.MultiHComState.stepInput_queryOpen_snd`: read-only query preservation
  for `MultiHComState.stepInput`.
* `Cslib.Crypto.Protocols.UC.multiHComPairCap_polynomiallyBounded`,
  `multiHComDataSlot_ne_maskSlot`, `multiHComCheckIds_ne_map_dataSlot`,
  `multiHComCheckIds_inj`: polynomial capacity closure and slot/opening-key distinctness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution and ideal
  functionalities.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized here to multi-verifier XOR-homomorphic banks.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Ideal `n`-party globally consistent XOR-homomorphic commitment (`fMultiHCom`) -/

/-- Party inputs to `fMultiHCom n cap`: commit a bit in one's own bank, open a linear XOR
combination in one's own bank, or poll another sender's bank for a receipt or opening. -/
inductive MultiHComInput (n : ℕ) : Type
  | commit (id : ℕ) (b : Bool)
  | openLin (ids : List ℕ)
  | queryCommit (sender : Fin n) (id : ℕ)
  | queryOpen (sender : Fin n) (ids : List ℕ)
  deriving DecidableEq, Repr

/-- Party and backdoor outputs of `fMultiHCom n cap`. -/
inductive MultiHComOutput (n : ℕ) : Type
  | committed (sender : Fin n) (id : ℕ)
  | openedLin (sender : Fin n) (ids : List ℕ) (val : Bool)
  | aborted
  deriving DecidableEq, Repr

/-- Backdoor queries of `fMultiHCom n cap`: inspect status, deliver receipts or openings to a
receiver `r ≠ sender`, or abort `sender`'s bank. -/
inductive MultiHComBackdoor (n : ℕ) : Type
  | queryCommit (sender : Fin n) (id : ℕ)
  | queryOpen (sender : Fin n) (ids : List ℕ)
  | deliverCommit (sender : Fin n) (id : ℕ) (receiver : Fin n)
  | deliverOpen (sender : Fin n) (ids : List ℕ) (receiver : Fin n)
  | abort (sender : Fin n)
  deriving DecidableEq, Repr

/-- Single globally consistent commitment bank owned by one sender in `fMultiHCom n cap`. -/
@[ext]
structure MultiHComBank (n : ℕ) : Type where
  /-- Dynamic slot capacity `cap κ` captured at initialization. -/
  cap : ℕ
  /-- Write-once globally consistent committed bits at slots `id < cap`. -/
  bits : ℕ → Option Bool := fun _ => none
  /-- Per-receiver commitment delivery flags keyed by `(id, receiver)`. -/
  comDelivered : ℕ × Fin n → Bool := fun _ => false
  /-- Linear combinations opened by the sender, storing their XOR value. -/
  opened : List ℕ → Option Bool := fun _ => none
  /-- Per-receiver linear-opening delivery flags keyed by `(ids, receiver)`. -/
  openDelivered : List ℕ × Fin n → Bool := fun _ => false
  /-- Sticky abort flag for this sender's bank (already-delivered outputs persist). -/
  aborted : Bool := false

/-- Whether every slot in `ids` has been committed in bank `bk`. -/
def MultiHComBank.allCommitted {n : ℕ} (bk : MultiHComBank n) (ids : List ℕ) : Bool :=
  ids.all fun id => (bk.bits id).isSome

/-- Internal state of `fMultiHCom n cap`: one globally consistent bank per sender `Fin n`. -/
@[ext]
structure MultiHComState (n : ℕ) : Type where
  /-- Globally consistent commitment bank owned by each sender. -/
  bank : Fin n → MultiHComBank n

/-- Initial `MultiHComState` with slot capacity `c` in every sender's bank. -/
def MultiHComState.init (n c : ℕ) : MultiHComState n :=
  { bank := fun _ => { cap := c } }

/-- Pure party-port step of `fMultiHCom n cap`. -/
def MultiHComState.stepInput {n : ℕ} (i : Fin n) (x : MultiHComInput n) (s : MultiHComState n) :
    Option (MultiHComOutput n) × MultiHComState n :=
  match x with
  | .commit id b =>
    let bk := s.bank i
    if id < bk.cap && (bk.bits id).isNone then
      let bk' : MultiHComBank n := { bk with bits := Function.update bk.bits id (some b) }
      (none, { bank := Function.update s.bank i bk' })
    else (none, s)
  | .openLin ids =>
    let bk := s.bank i
    if bk.allCommitted ids then
      let bk' : MultiHComBank n :=
        { bk with opened := Function.update bk.opened ids (some (xorBits bk.bits ids)) }
      (none, { bank := Function.update s.bank i bk' })
    else (none, s)
  | .queryCommit sender id =>
    if i ≠ sender then
      let bk := s.bank sender
      (if bk.comDelivered (id, i) then some (.committed sender id)
        else if bk.aborted then some .aborted else none, s)
    else (none, s)
  | .queryOpen sender ids =>
    if i ≠ sender then
      let bk := s.bank sender
      (if bk.openDelivered (ids, i) then (bk.opened ids).map (.openedLin sender ids)
        else if bk.aborted then some .aborted else none, s)
    else (none, s)

/-- Pure backdoor step of `fMultiHCom n cap`. -/
def MultiHComState.stepBackdoor {n : ℕ} (q : MultiHComBackdoor n) (s : MultiHComState n) :
    Option (MultiHComOutput n) × MultiHComState n :=
  match q with
  | .queryCommit sender id =>
    let bk := s.bank sender
    (if (bk.bits id).isSome then some (.committed sender id)
      else if bk.aborted then some .aborted else none, s)
  | .queryOpen sender ids =>
    let bk := s.bank sender
    (match bk.opened ids with
      | some v => some (.openedLin sender ids v)
      | none => if bk.aborted then some .aborted else none, s)
  | .deliverCommit sender id r =>
    let bk := s.bank sender
    if r ≠ sender && !bk.aborted && (bk.bits id).isSome then
      let bk' : MultiHComBank n :=
        { bk with comDelivered := Function.update bk.comDelivered (id, r) true }
      (none, { bank := Function.update s.bank sender bk' })
    else (none, s)
  | .deliverOpen sender ids r =>
    let bk := s.bank sender
    if r ≠ sender && !bk.aborted && (bk.opened ids).isSome then
      let bk' : MultiHComBank n :=
        { bk with openDelivered := Function.update bk.openDelivered (ids, r) true }
      (none, { bank := Function.update s.bank sender bk' })
    else (none, s)
  | .abort sender =>
    let bk := s.bank sender
    (none, { bank := Function.update s.bank sender { bk with aborted := true } })

/-- Ideal `n`-party globally consistent XOR-homomorphic bit-commitment functionality
`fMultiHCom n cap`. -/
def fMultiHCom (n : ℕ) (cap : ℕ → ℕ) :
    IdealFunctionality n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) where
  State := MultiHComState n
  init κ _ := pure (MultiHComState.init n (cap κ))
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-- `fMultiHCom n cap` is deterministic and has constant polynomial call budget `0`. -/
theorem fMultiHCom_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (fMultiHCom n cap).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;>
    exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)

/-- `MultiHComState.stepInput` on `.queryCommit` leaves the state unchanged. -/
theorem MultiHComState.stepInput_queryCommit_snd {n : ℕ} (s : MultiHComState n)
    (i sender : Fin n) (id : ℕ) :
    (s.stepInput i (.queryCommit sender id)).2 = s := by
  dsimp only [MultiHComState.stepInput]
  split_ifs <;> rfl

/-- `MultiHComState.stepInput` on `.queryOpen` leaves the state unchanged. -/
theorem MultiHComState.stepInput_queryOpen_snd {n : ℕ} (s : MultiHComState n)
    (i sender : Fin n) (ids : List ℕ) :
    (s.stepInput i (.queryOpen sender ids)).2 = s := by
  dsimp only [MultiHComState.stepInput]
  split_ifs <;> rfl

/-- `MultiHComState.stepInput` on `.commit` at a fresh in-bounds slot returns `none` and writes
`some b` into sender `i`'s `bits` table. -/
theorem MultiHComState.stepInput_commit_eq {n : ℕ} {s : MultiHComState n} {i : Fin n} {id : ℕ}
    {b : Bool} (hlt : id < (s.bank i).cap) (hnone : (s.bank i).bits id = none) :
    s.stepInput i (.commit id b) =
      (none,
        { bank := Function.update s.bank i
            { s.bank i with bits := Function.update (s.bank i).bits id (some b) } }) := by
  simp [MultiHComState.stepInput, hlt, hnone]

/-- `MultiHComState.stepInput` on `.openLin` when all slots in `ids` are committed returns `none`
and records `xorBits` in sender `i`'s `opened` table. -/
theorem MultiHComState.stepInput_openLin_eq {n : ℕ} {s : MultiHComState n} {i : Fin n}
    {ids : List ℕ} (hall : (s.bank i).allCommitted ids = true) :
    s.stepInput i (.openLin ids) =
      (none,
        { bank := Function.update s.bank i
            { s.bank i with
              opened := Function.update (s.bank i).opened ids
                (some (xorBits (s.bank i).bits ids)) } }) := by
  simp [MultiHComState.stepInput, hall]

/-! ### Check keys, pairwise `fHCom2` capacity, and disjoint slot layout -/

/-- Identifier for one cross-verifier consistency-check round on `(sender, id)` challenged by
`challenger` at repetition index `round < κ + 1`. -/
structure CheckKey (n : ℕ) : Type where
  /-- Committer whose slot is being checked. -/
  sender : Fin n
  /-- Logical slot index `< cap κ`. -/
  id : ℕ
  /-- Party supplying the challenge bit (`challenger ≠ sender`). -/
  challenger : Fin n
  /-- Repetition index `< κ + 1`. -/
  round : ℕ
  deriving DecidableEq, Repr

/-- Identifier for verifier `verifier`'s check of one consistency round `check`. -/
structure VerKey (n : ℕ) : Type where
  /-- Verifier (`verifier ≠ check.sender`). -/
  verifier : Fin n
  /-- Underlying consistency-check round. -/
  check : CheckKey n
  deriving DecidableEq, Repr

/-- Per-pair `fHCom2` slot capacity for `n` parties, logical slot capacity `cap κ`, and `κ + 1`
consistency-check mask slots per challenger (reserving `n` challenger blocks per logical slot,
including an unused `k = sender` block). -/
def multiHComPairCap (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  (n * (κ + 1) + 1) * cap κ

/-- `multiHComPairCap` preserves polynomial boundedness. -/
theorem multiHComPairCap_polynomiallyBounded (n : ℕ) {cap : ℕ → ℕ}
    (hcap : PolynomiallyBounded cap) : PolynomiallyBounded (multiHComPairCap n cap) := by
  unfold multiHComPairCap
  fun_prop

/-- Pairwise `fHCom2` slot storing logical slot `id`'s committed bit. -/
def multiHComDataSlot (n κ id : ℕ) : ℕ :=
  id * (n * (κ + 1) + 1)

/-- Pairwise `fHCom2` slot storing the consistency-check mask bit for `(id, k, t)`. -/
def multiHComMaskSlot {n : ℕ} (κ id : ℕ) (k : Fin n) (t : ℕ) : ℕ :=
  id * (n * (κ + 1) + 1) + 1 + k.val * (κ + 1) + t

/-- Pairwise `openLin` index list opened in response to challenge `c` on `(id, k, t)`. -/
def multiHComCheckIds {n : ℕ} (κ id : ℕ) (k : Fin n) (t : ℕ) (c : Bool) : List ℕ :=
  if c then [multiHComMaskSlot κ id k t, multiHComDataSlot n κ id]
  else [multiHComMaskSlot κ id k t]

private theorem maskOffset_lt {n κ t : ℕ} (k : Fin n) (ht : t < κ + 1) :
    1 + (k.val * (κ + 1) + t) < n * (κ + 1) + 1 := by
  have h := Nat.mul_add_lt_mul_of_lt_of_lt k.isLt ht
  simp only [Nat.mul_comm (κ + 1)] at h
  omega

/-- Every logical slot `id < c` maps strictly below `multiHComPairCap`. -/
theorem multiHComDataSlot_lt {n κ c id : ℕ} (hid : id < c) :
    multiHComDataSlot n κ id < (n * (κ + 1) + 1) * c := by
  rw [multiHComDataSlot, Nat.mul_comm (n * (κ + 1) + 1) c]
  exact Nat.mul_lt_mul_of_pos_right hid (Nat.succ_pos _)

/-- Every mask slot with `id < c` and `t < κ + 1` maps strictly below `multiHComPairCap`. -/
theorem multiHComMaskSlot_lt {n κ c id t : ℕ} (hid : id < c) (k : Fin n) (ht : t < κ + 1) :
    multiHComMaskSlot κ id k t < (n * (κ + 1) + 1) * c := by
  have h := Nat.mul_add_lt_mul_of_lt_of_lt hid (maskOffset_lt k ht)
  simp only [Nat.mul_comm (n * (κ + 1) + 1)] at h
  rw [Nat.mul_comm (n * (κ + 1) + 1) c]
  unfold multiHComMaskSlot
  omega

/-- Logical data slots determine `id`. -/
theorem multiHComDataSlot_inj {n κ id₁ id₂ : ℕ}
    (h : multiHComDataSlot n κ id₁ = multiHComDataSlot n κ id₂) : id₁ = id₂ :=
  Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) h

/-- Data slots are disjoint from valid mask slots (`t < κ + 1`). -/
theorem multiHComDataSlot_ne_maskSlot {n κ id₁ id₂ t : ℕ} (k : Fin n) (ht : t < κ + 1) :
    multiHComDataSlot n κ id₁ ≠ multiHComMaskSlot κ id₂ k t := by
  intro h
  have heq : id₁ * (n * (κ + 1) + 1) + 0 =
      id₂ * (n * (κ + 1) + 1) + (1 + (k.val * (κ + 1) + t)) := by
    unfold multiHComDataSlot multiHComMaskSlot at h
    omega
  have hrem := (Nat.mul_add_inj_right (Nat.succ_pos _) (maskOffset_lt k ht) heq).2
  omega

/-- Valid mask slots (`t < κ + 1`) determine `(id, k, t)`. -/
theorem multiHComMaskSlot_inj {n κ id₁ id₂ t₁ t₂ : ℕ} {k₁ k₂ : Fin n}
    (ht₁ : t₁ < κ + 1) (ht₂ : t₂ < κ + 1)
    (h : multiHComMaskSlot κ id₁ k₁ t₁ = multiHComMaskSlot κ id₂ k₂ t₂) :
    id₁ = id₂ ∧ k₁ = k₂ ∧ t₁ = t₂ := by
  have heq : id₁ * (n * (κ + 1) + 1) + (1 + (k₁.val * (κ + 1) + t₁)) =
      id₂ * (n * (κ + 1) + 1) + (1 + (k₂.val * (κ + 1) + t₂)) := by
    unfold multiHComMaskSlot at h
    omega
  obtain ⟨hid, hrem⟩ := Nat.mul_add_inj_right (maskOffset_lt k₁ ht₁) (maskOffset_lt k₂ ht₂) heq
  obtain ⟨hk, ht⟩ := Nat.mul_add_inj_right ht₁ ht₂ (by omega : k₁.val * (κ + 1) + t₁ =
    k₂.val * (κ + 1) + t₂)
  exact ⟨hid, Fin.ext hk, ht⟩

/-- Every consistency-check linear-opening list is distinct from every user
`ids.map (multiHComDataSlot n κ)` (for `c = true` and `ids = [id]`, both still contain
`multiHComDataSlot n κ id`). -/
theorem multiHComCheckIds_ne_map_dataSlot {n κ id t : ℕ} (k : Fin n) (ht : t < κ + 1)
    (c : Bool) (ids : List ℕ) :
    multiHComCheckIds κ id k t c ≠ ids.map (multiHComDataSlot n κ) := by
  intro h
  cases ids <;> cases c <;>
    simp only [multiHComCheckIds, ↓reduceIte, Bool.false_eq_true, List.map_nil, List.map_cons,
      List.cons.injEq, reduceCtorEq] at h
  all_goals exact multiHComDataSlot_ne_maskSlot k ht h.1.symm

/-- Equal `multiHComCheckIds` lists force equal `(id, k, t, c)` parameters. -/
theorem multiHComCheckIds_inj {n κ id₁ id₂ t₁ t₂ : ℕ} {k₁ k₂ : Fin n} {c₁ c₂ : Bool}
    (ht₁ : t₁ < κ + 1) (ht₂ : t₂ < κ + 1)
    (h : multiHComCheckIds κ id₁ k₁ t₁ c₁ = multiHComCheckIds κ id₂ k₂ t₂ c₂) :
    id₁ = id₂ ∧ k₁ = k₂ ∧ t₁ = t₂ ∧ c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> simp only [multiHComCheckIds, ↓reduceIte, Bool.false_eq_true,
    List.cons.injEq, and_true, and_false, reduceCtorEq] at h
  · obtain ⟨hid, hk, ht⟩ := multiHComMaskSlot_inj ht₁ ht₂ h
    exact ⟨hid, hk, ht, rfl⟩
  · obtain ⟨hid, hk, ht⟩ := multiHComMaskSlot_inj ht₁ ht₂ h.1
    exact ⟨hid, hk, ht, rfl⟩

end Cslib.Crypto.Protocols.UC

end
