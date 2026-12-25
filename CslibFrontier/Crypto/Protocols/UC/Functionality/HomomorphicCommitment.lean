/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Ideal UC XOR-Homomorphic Bit Commitment Functionalities (`fHCom`, `fHCom2`, `fHComAnd`)

Deterministic zero-call two-party ideal functionalities in this library's call-bounded,
static-corruption, pull-based UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, adapting [Canetti2020], Section 4, and
[CanettiFischlin2001], Figure 2; budgets bound oracle call counts only with unbounded local
computation, while computational polynomial-time execution is open in #11047):

* `fHCom sender cap`: unidirectional XOR-homomorphic bit commitment with dynamic slot capacity
  `cap κ`; `sender` commits bits at unused slots `id < cap κ` and opens XOR linear combinations
  `⊕_{id ∈ ids} b_{id}` of already-committed slots.
* `fHCom2 cap`: bidirectional pairing of `fHCom 0 cap` and `fHCom 1 cap` in one
  `IdealFunctionality` (matching
  `CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannel.lean`) for single-subroutine
  `UC.compose`.
* `fHComAnd cap`: extends `fHCom2 cap` with committed-AND verification (`proveAnd` / `queryAnd`)
  checking `b_{idD} = (b_{idA} && b_{idB})` on three committed slots of `sender`, admitting at most
  one committed-AND proof per target slot `idD`, and outputting `.andVerified sender idA idB idD`
  to `1 - sender` (or `.aborted` on abort).

All port types are `κ`-independent (slot indices in `ℕ`, dynamically checked against `cap κ`), so
every functionality composes under `UC.compose`, `UC.composeMulti`, `UC.composeHetFamily`, and
`UC.composeDyn`. Matching `CslibFrontier/Crypto/Protocols/UC/SFE.lean`, party submissions record
state independently of `aborted` while backdoor deliveries require `!aborted`, and delivered outputs
persist after a later abort.

## Main definitions

* `Cslib.Crypto.Protocols.UC.xorBits`, `HComInput`, `HComOutput`, `HComBackdoor`, `HComState`,
  `HComState.BitsRel`, `HComState.PubEq`, `fHCom`: unidirectional XOR-homomorphic bit commitment.
* `Cslib.Crypto.Protocols.UC.HCom2Backdoor`, `HCom2State`, `fHCom2`: bidirectional pairing.
* `Cslib.Crypto.Protocols.UC.HComAndInput`, `HComAndOutput`, `HComAndBackdoor`, `AndSlotState`,
  `HComAndState`, `fHComAnd`: bidirectional XOR-homomorphic commitment with committed-AND checks.

## Main results

* `Cslib.Crypto.Protocols.UC.xorBits_append`: XOR linearity over list concatenation.
* `Cslib.Crypto.Protocols.UC.HComState.BitsRel.stepBackdoor`, `HComState.PubEq.stepBackdoor`,
  `HComAndState.stepBackdoor_bits`: backdoor equivalence preservation and frame lemmas.
* `Cslib.Crypto.Protocols.UC.HComAndState.stepInput_bits_none_of_none`: party-input steps never
  erase a committed bit.
* `Cslib.Crypto.Protocols.UC.fHCom_polyBounded`, `fHCom2_polyBounded`, `fHComAnd_polyBounded`:
  zero-call budget bounds.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### XOR helper over committed bit tables -/

/-- XOR of the committed bits at indices `ids` in `bits` (uncommitted entries default to
`false`). -/
@[expose] def xorBits (bits : ℕ → Option Bool) (ids : List ℕ) : Bool :=
  ids.foldl (fun acc id => acc ^^ (bits id).getD false) false

private theorem foldl_xor_init (bits : ℕ → Option Bool) (init : Bool) (ids : List ℕ) :
    ids.foldl (fun acc id => acc ^^ (bits id).getD false) init = (init ^^ xorBits bits ids) := by
  induction ids generalizing init with
  | nil => simp [xorBits]
  | cons id rest ih =>
    simp only [xorBits, List.foldl_cons, Bool.false_xor]
    rw [ih, ih ((bits id).getD false)]
    cases init <;> cases (bits id).getD false <;> cases xorBits bits rest <;> rfl

/-- `xorBits` is additive (XOR-homomorphic) over list concatenation. -/
theorem xorBits_append (bits : ℕ → Option Bool) (l₁ l₂ : List ℕ) :
    xorBits bits (l₁ ++ l₂) = (xorBits bits l₁ ^^ xorBits bits l₂) := by
  simp only [xorBits, List.foldl_append]
  exact foldl_xor_init bits _ l₂

/-- `List.all` commitment-status check depends only on `Option.isSome` at indices in `ids`. -/
theorem allCommitted_congr {b₁ b₂ : ℕ → Option Bool} {ids : List ℕ}
    (h : ∀ id ∈ ids, (b₁ id).isSome = (b₂ id).isSome) :
    ids.all (fun id => (b₁ id).isSome) = ids.all (fun id => (b₂ id).isSome) := by
  induction ids with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- `xorBits` depends only on the entries of `bits` at indices appearing in `ids`. -/
theorem xorBits_congr {b₁ b₂ : ℕ → Option Bool} {ids : List ℕ}
    (h : ∀ id ∈ ids, b₁ id = b₂ id) : xorBits b₁ ids = xorBits b₂ ids := by
  induction ids with
  | nil => rfl
  | cons a t ih =>
    rw [← List.singleton_append, xorBits_append, xorBits_append,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    simp [xorBits, h a List.mem_cons_self]

/-- Writing to an uncommitted slot leaves `xorBits` unchanged on any already-committed list. -/
theorem xorBits_update_of_allCommitted {b : ℕ → Option Bool} {ids : List ℕ} {id₀ : ℕ}
    {v : Bool} (hall : ids.all (fun id => (b id).isSome) = true) (hnone : (b id₀).isNone = true) :
    xorBits (Function.update b id₀ (some v)) ids = xorBits b ids := by
  refine xorBits_congr fun id hid => Function.update_of_ne ?_ _ _
  rintro rfl
  have hs := (List.all_eq_true.mp hall) id hid
  cases h : b id <;> simp [h] at hs hnone

/-- `xorBits` is unchanged under write-once extension when all slots in `ids` are committed. -/
theorem xorBits_eq_of_mono {b₁ b₂ : ℕ → Option Bool} {ids : List ℕ}
    (hall : ids.all (fun id => (b₁ id).isSome) = true)
    (hmono : ∀ id v, b₁ id = some v → b₂ id = some v) :
    xorBits b₂ ids = xorBits b₁ ids := by
  refine xorBits_congr fun id hid => ?_
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((List.all_eq_true.mp hall) id hid)
  exact (hmono id v hv).trans hv.symm

/-- Writing to an uncommitted `Option` slot is a write-once extension. -/
theorem update_option_mono {α β : Type*} [DecidableEq α] {f : α → Option β} {k : α} {v : β}
    (hnone : f k = none) {x : α} {y : β} (hx : f x = some y) :
    Function.update f k (some v) x = some y := by
  have hne : x ≠ k := fun h => by
    rw [h, hnone] at hx
    cases hx
  rwa [Function.update_of_ne hne]

/-- Committing a bit at any slot preserves `allCommitted` on any already-committed list. -/
theorem allCommitted_update_of_allCommitted {b : ℕ → Option Bool} {ids : List ℕ} {id₀ : ℕ}
    {v : Bool} (hall : ids.all (fun id => (b id).isSome) = true) :
    ids.all (fun id => (Function.update b id₀ (some v) id).isSome) = true := by
  rw [List.all_eq_true] at hall ⊢
  intro id hid
  by_cases heq : id = id₀
  · subst heq
    simp
  · rw [Function.update_of_ne heq]
    exact hall id hid

/-! ### Unidirectional XOR-homomorphic bit commitment (`fHCom`) -/

/-- Party inputs to `fHCom` and `fHCom2`: commit a bit at `id < cap κ`, open the XOR of committed
slots `ids`, or poll for a commitment receipt or linear opening. -/
inductive HComInput : Type
  | commit (id : ℕ) (b : Bool)
  | openLin (ids : List ℕ)
  | queryCommit (id : ℕ)
  | queryOpen (ids : List ℕ)
  deriving DecidableEq, Repr

/-- Party outputs of `fHCom` and `fHCom2`: commitment receipt, linear opening, or abort. -/
inductive HComOutput : Type
  | committed (id : ℕ)
  | openedLin (ids : List ℕ) (val : Bool)
  | aborted
  deriving DecidableEq, Repr

/-- Backdoor queries of `fHCom`: poll commitment/opening status, deliver receipts or openings, or
abort the commitment bank. -/
inductive HComBackdoor : Type
  | queryCommit (id : ℕ)
  | queryOpen (ids : List ℕ)
  | deliverCommit (id : ℕ)
  | deliverOpen (ids : List ℕ)
  | abort
  deriving DecidableEq, Repr

/-- Internal state of one directional XOR-homomorphic bit-commitment bank (`fHCom`). -/
@[ext]
structure HComState : Type where
  /-- Dynamic slot capacity `cap κ` fixed at initialization. -/
  cap : ℕ
  /-- Write-once committed bits at slots `id < cap`. -/
  bits : ℕ → Option Bool := fun _ => none
  /-- Slots whose `.committed id` receipt has been delivered to the receiver. -/
  comDelivered : ℕ → Bool := fun _ => false
  /-- Linear combinations opened by the committer, storing their XOR value. -/
  opened : List ℕ → Option Bool := fun _ => none
  /-- Linear combinations whose `.openedLin ids v` opening has been delivered to the receiver. -/
  openDelivered : List ℕ → Bool := fun _ => false
  /-- Sticky abort flag. -/
  aborted : Bool := false

/-- Whether every slot index in `ids` has already been committed in `s`. -/
@[expose] def HComState.allCommitted (s : HComState) (ids : List ℕ) : Bool :=
  ids.all fun id => (s.bits id).isSome

/-- Pure committer-side transition of `HComState`. -/
@[expose] def HComState.stepSender (x : HComInput) (s : HComState) :
    Option HComOutput × HComState :=
  match x with
  | .commit id b =>
    if id < s.cap && (s.bits id).isNone then
      (none, { s with bits := Function.update s.bits id (some b) })
    else (none, s)
  | .openLin ids =>
    if s.allCommitted ids then
      (none, { s with opened := Function.update s.opened ids (some (xorBits s.bits ids)) })
    else (none, s)
  | .queryCommit _ | .queryOpen _ => (none, s)

/-- Pure receiver-side poll of `HComState` (non-consuming; delivered outputs persist after
abort). -/
@[expose] def HComState.stepReceiver (x : HComInput) (s : HComState) :
    Option HComOutput × HComState :=
  match x with
  | .queryCommit id =>
    (if s.comDelivered id then some (.committed id)
      else if s.aborted then some .aborted else none, s)
  | .queryOpen ids =>
    (if s.openDelivered ids then (s.opened ids).map (.openedLin ids)
      else if s.aborted then some .aborted else none, s)
  | .commit _ _ | .openLin _ => (none, s)

/-- Pure party-port transition of `fHCom sender cap`. -/
@[expose] def HComState.stepInput (sender i : Fin 2) (x : HComInput) (s : HComState) :
    Option HComOutput × HComState :=
  if i = sender then s.stepSender x else s.stepReceiver x

/-- Pure backdoor transition of `fHCom sender cap`. -/
@[expose] def HComState.stepBackdoor (q : HComBackdoor) (s : HComState) :
    Option HComOutput × HComState :=
  match q with
  | .queryCommit id =>
    (if (s.bits id).isSome then some (.committed id)
      else if s.aborted then some .aborted else none, s)
  | .queryOpen ids =>
    (match s.opened ids with
      | some v => some (.openedLin ids v)
      | none => if s.aborted then some .aborted else none, s)
  | .deliverCommit id =>
    if !s.aborted && (s.bits id).isSome then
      (none, { s with comDelivered := Function.update s.comDelivered id true })
    else (none, s)
  | .deliverOpen ids =>
    if !s.aborted && (s.opened ids).isSome then
      (none, { s with openDelivered := Function.update s.openDelivered ids true })
    else (none, s)
  | .abort => (none, { s with aborted := true })

/-- Ideal unidirectional two-party XOR-homomorphic bit-commitment functionality with dynamic slot
capacity `cap κ`, committer `sender : Fin 2`, and receiver `1 - sender`. -/
@[expose] def fHCom (sender : Fin 2) (cap : ℕ → ℕ) :
    IdealFunctionality 2 HComInput HComOutput HComBackdoor (Option HComOutput) where
  State := HComState
  init κ _ := pure { cap := cap κ }
  onInput i x s := pure (s.stepInput sender i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-! ### Bidirectional XOR-homomorphic bit commitment (`fHCom2`) -/

/-- Backdoor query of `fHCom2`: targets directional bank `sender` with `cmd`. -/
structure HCom2Backdoor : Type where
  /-- Committer whose commitment bank is addressed (`0` or `1`). -/
  sender : Fin 2
  /-- Backdoor command for that directional bank. -/
  cmd : HComBackdoor
  deriving DecidableEq, Repr

/-- Internal state of `fHCom2`: one independent `HComState` bank per sender `Fin 2`. -/
structure HCom2State : Type where
  /-- Directional commitment bank owned by each sender (`0` or `1`). -/
  bank : Fin 2 → HComState

/-- Initial `HCom2State` with slot capacity `c` in both banks. -/
@[expose] def HCom2State.init (c : ℕ) : HCom2State :=
  { bank := fun _ => { cap := c } }

/-- Pure party-port transition of `fHCom2`: party `i` commits/opens in bank `i` and polls bank
`1 - i`. -/
@[expose] def HCom2State.stepInput (i : Fin 2) (x : HComInput) (s : HCom2State) :
    Option HComOutput × HCom2State :=
  match x with
  | .commit _ _ | .openLin _ =>
    let res := (s.bank i).stepSender x
    (res.1, { bank := Function.update s.bank i res.2 })
  | .queryCommit _ | .queryOpen _ =>
    (((s.bank (1 - i)).stepReceiver x).1, s)

/-- Pure backdoor transition of `fHCom2`. -/
@[expose] def HCom2State.stepBackdoor (q : HCom2Backdoor) (s : HCom2State) :
    Option HComOutput × HCom2State :=
  let res := (s.bank q.sender).stepBackdoor q.cmd
  (res.1, { bank := Function.update s.bank q.sender res.2 })

/-- Ideal bidirectional two-party XOR-homomorphic bit-commitment functionality pairing `fHCom 0 cap`
and `fHCom 1 cap` in one `IdealFunctionality`. -/
@[expose] def fHCom2 (cap : ℕ → ℕ) :
    IdealFunctionality 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) where
  State := HCom2State
  init κ _ := pure (HCom2State.init (cap κ))
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-! ### XOR-homomorphic commitment with committed-AND verification (`fHComAnd`) -/

/-- Party inputs to `fHComAnd`: extends `HComInput` with `proveAnd` (committer proves
`b_{idD} = b_{idA} && b_{idB}`) and `queryAnd` (peer polls verification of an AND triple). -/
inductive HComAndInput : Type
  | commit (id : ℕ) (b : Bool)
  | openLin (ids : List ℕ)
  | queryCommit (id : ℕ)
  | queryOpen (ids : List ℕ)
  | proveAnd (idA idB idD : ℕ)
  | queryAnd (idA idB idD : ℕ)
  deriving DecidableEq, Repr

/-- Party outputs of `fHComAnd`: commitment receipt, linear opening, verified AND triple, or
abort. -/
inductive HComAndOutput : Type
  | committed (id : ℕ)
  | openedLin (ids : List ℕ) (val : Bool)
  | andVerified (sender : Fin 2) (idA idB idD : ℕ)
  | aborted
  deriving DecidableEq, Repr

/-- Embed a base `HComOutput` into `HComAndOutput`. -/
@[expose] def HComOutput.toAnd : HComOutput → HComAndOutput
  | .committed id => .committed id
  | .openedLin ids v => .openedLin ids v
  | .aborted => .aborted

/-- Backdoor queries of `fHComAnd`: base `fHCom2` backdoor plus AND-proof status, delivery, and
per-slot abort. -/
inductive HComAndBackdoor : Type
  | hcom (q : HCom2Backdoor)
  | queryAnd (sender : Fin 2) (idD : ℕ)
  | deliverAnd (sender : Fin 2) (idD : ℕ)
  | abortAnd (sender : Fin 2) (idD : ℕ)
  deriving DecidableEq, Repr

/-- Lifecycle of one committed-AND target slot `idD` on a committer's bank. -/
inductive AndSlotState : Type
  | idle
  | pending (idA idB : ℕ)
  | verified (idA idB : ℕ)
  | aborted
  deriving DecidableEq, Repr

/-- Internal state of `fHComAnd`: bidirectional `HCom2State` plus per-sender AND-slot states. -/
structure HComAndState : Type where
  /-- Underlying bidirectional XOR-homomorphic commitment banks. -/
  hcom : HCom2State
  /-- Per-sender, per-target-slot AND verification state. -/
  andSlots : Fin 2 → ℕ → AndSlotState := fun _ _ => .idle

/-- Initial `HComAndState` with slot capacity `c`. -/
@[expose] def HComAndState.init (c : ℕ) : HComAndState :=
  { hcom := HCom2State.init c }

/-- Whether slots `idA`, `idB`, `idD` are all committed in bit table `bits` and satisfy
`b_{idD} = (b_{idA} && b_{idB})`. -/
@[expose] def bitsAndHolds (bits : ℕ → Option Bool) (idA idB idD : ℕ) : Bool :=
  match bits idA, bits idB, bits idD with
  | some a, some b, some d => decide (d = (a && b))
  | _, _, _ => false

/-- Extract the committed bit triple witnessing `bitsAndHolds bits idA idB idD = true`. -/
theorem exists_bits_of_bitsAndHolds {bits : ℕ → Option Bool} {idA idB idD : ℕ}
    (h : bitsAndHolds bits idA idB idD = true) :
    ∃ a b, bits idA = some a ∧ bits idB = some b ∧ bits idD = some (a && b) := by
  dsimp only [bitsAndHolds] at h
  split at h <;> simp_all

/-- `bitsAndHolds` is preserved under write-once extensions of the bit table. -/
theorem bitsAndHolds_mono {bits bits' : ℕ → Option Bool} {idA idB idD : ℕ}
    (hmono : ∀ id b, bits id = some b → bits' id = some b)
    (h : bitsAndHolds bits idA idB idD = true) :
    bitsAndHolds bits' idA idB idD = true := by
  obtain ⟨a, b, ha, hb, hd⟩ := exists_bits_of_bitsAndHolds h
  simp [bitsAndHolds, hmono _ _ ha, hmono _ _ hb, hmono _ _ hd]

/-- Writing to an uncommitted slot preserves `bitsAndHolds`. -/
theorem bitsAndHolds_update_of_isNone {bits : ℕ → Option Bool} {id idA idB idD : ℕ}
    {v : Bool} (hh : bitsAndHolds bits idA idB idD = true) (hnone : (bits id).isNone = true) :
    bitsAndHolds (Function.update bits id (some v)) idA idB idD = true :=
  bitsAndHolds_mono (fun _ _ => update_option_mono (Option.isNone_iff_eq_none.mp hnone)) hh

/-- Whether slots `idA`, `idB`, `idD` are all committed in bank `sender` and satisfy
`b_{idD} = (b_{idA} && b_{idB})`. -/
@[expose] def HComAndState.andHolds (s : HComAndState) (sender : Fin 2) (idA idB idD : ℕ) : Bool :=
  bitsAndHolds (s.hcom.bank sender).bits idA idB idD

/-- Update `andSlots sender idD` to `st` in `HComAndState`. -/
@[expose] def HComAndState.setAnd (s : HComAndState) (sender : Fin 2) (idD : ℕ)
    (st : AndSlotState) : HComAndState :=
  { s with
    andSlots := Function.update s.andSlots sender (Function.update (s.andSlots sender) idD st) }

/-- Pure party-port transition of `fHComAnd`. -/
@[expose] def HComAndState.stepInput (i : Fin 2) (x : HComAndInput) (s : HComAndState) :
    Option HComAndOutput × HComAndState :=
  match x with
  | .commit id b =>
    let res := s.hcom.stepInput i (.commit id b)
    (res.1.map HComOutput.toAnd, { s with hcom := res.2 })
  | .openLin ids =>
    let res := s.hcom.stepInput i (.openLin ids)
    (res.1.map HComOutput.toAnd, { s with hcom := res.2 })
  | .queryCommit id => ((s.hcom.stepInput i (.queryCommit id)).1.map HComOutput.toAnd, s)
  | .queryOpen ids => ((s.hcom.stepInput i (.queryOpen ids)).1.map HComOutput.toAnd, s)
  | .proveAnd idA idB idD =>
    if s.andSlots i idD = .idle && s.andHolds i idA idB idD then
      (none, s.setAnd i idD (.pending idA idB))
    else (none, s)
  | .queryAnd idA idB idD =>
    let sender := 1 - i
    match s.andSlots sender idD with
    | .verified idA' idB' =>
      if idA' = idA && idB' = idB then (some (.andVerified sender idA idB idD), s)
      else if (s.hcom.bank sender).aborted then (some .aborted, s) else (none, s)
    | .aborted => (some .aborted, s)
    | .idle | .pending _ _ =>
      (if (s.hcom.bank sender).aborted then some .aborted else none, s)

/-- Pure backdoor transition of `fHComAnd`. -/
@[expose] def HComAndState.stepBackdoor (q : HComAndBackdoor) (s : HComAndState) :
    Option HComAndOutput × HComAndState :=
  match q with
  | .hcom bq =>
    let res := s.hcom.stepBackdoor bq
    (res.1.map HComOutput.toAnd, { s with hcom := res.2 })
  | .queryAnd sender idD =>
    match s.andSlots sender idD with
    | .pending idA idB | .verified idA idB => (some (.andVerified sender idA idB idD), s)
    | .aborted => (some .aborted, s)
    | .idle => (if (s.hcom.bank sender).aborted then some .aborted else none, s)
  | .deliverAnd sender idD =>
    if !(s.hcom.bank sender).aborted then
      match s.andSlots sender idD with
      | .pending idA idB => (none, s.setAnd sender idD (.verified idA idB))
      | _ => (none, s)
    else (none, s)
  | .abortAnd sender idD =>
    match s.andSlots sender idD with
    | .verified _ _ => (none, s)
    | _ => (none, s.setAnd sender idD .aborted)

/-- Ideal bidirectional XOR-homomorphic bit-commitment functionality extended with committed-AND
verification (`proveAnd` / `queryAnd`), with dynamic capacity `cap κ`. Each target slot `idD`
admits at most one committed-AND proof per committer (subsequent `proveAnd _ _ idD` calls once
`andSlots sender idD` leaves `.idle` are ignored). Operates in this library's call-bounded,
static-corruption, pull-based UC model (oracle call counts only; #6043). -/
@[expose] def fHComAnd (cap : ℕ → ℕ) :
    IdealFunctionality 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) where
  State := HComAndState
  init κ _ := pure (HComAndState.init (cap κ))
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-! ### Public equivalence and backdoor frame lemmas -/

/-- Two `HComState` banks agree on all public metadata (`cap`, `comDelivered`, `opened`,
`openDelivered`, `aborted`) and relate their committed bit tables via `P`. -/
structure HComState.BitsRel (P : (ℕ → Option Bool) → (ℕ → Option Bool) → Prop)
    (b₁ b₂ : HComState) : Prop where
  /-- Equal slot capacities. -/
  cap_eq : b₁.cap = b₂.cap
  /-- Committed bit tables satisfy `P`. -/
  bits_rel : P b₁.bits b₂.bits
  /-- Equal delivered-commitment flags. -/
  comDeliv_eq : b₁.comDelivered = b₂.comDelivered
  /-- Equal opened linear-combination tables. -/
  opened_eq : b₁.opened = b₂.opened
  /-- Equal delivered-opening flags. -/
  openDeliv_eq : b₁.openDelivered = b₂.openDelivered
  /-- Equal sticky abort flags. -/
  aborted_eq : b₁.aborted = b₂.aborted

/-- Two `HComState.BitsRel`-related banks with equal `bits` tables are equal. -/
theorem HComState.BitsRel.eq_of_bits_eq {P : (ℕ → Option Bool) → (ℕ → Option Bool) → Prop}
    {b₁ b₂ : HComState} (h : b₁.BitsRel P b₂) (hb : b₁.bits = b₂.bits) : b₁ = b₂ :=
  HComState.ext h.cap_eq hb h.comDeliv_eq h.opened_eq h.openDeliv_eq h.aborted_eq

/-- Backdoor steps preserve `HComState.BitsRel P` and produce equal backdoor outputs whenever `P`
implies equal slot occupancy (`Option.isSome`). -/
theorem HComState.BitsRel.stepBackdoor {P : (ℕ → Option Bool) → (ℕ → Option Bool) → Prop}
    (hIsSome : ∀ {x y}, P x y → ∀ id, (x id).isSome = (y id).isSome)
    {b₁ b₂ : HComState} (h : b₁.BitsRel P b₂) (q : HComBackdoor) :
    (b₁.stepBackdoor q).1 = (b₂.stepBackdoor q).1 ∧
      (b₁.stepBackdoor q).2.BitsRel P (b₂.stepBackdoor q).2 := by
  cases q with
  | queryCommit id =>
    exact ⟨by simp [HComState.stepBackdoor, hIsSome h.bits_rel id, h.aborted_eq], h⟩
  | queryOpen _ =>
    exact ⟨by simp [HComState.stepBackdoor, h.opened_eq, h.aborted_eq], h⟩
  | deliverCommit id =>
    dsimp only [HComState.stepBackdoor]
    rw [h.aborted_eq, hIsSome h.bits_rel id]
    split_ifs
    · exact ⟨rfl, h.cap_eq, h.bits_rel, by simp [h.comDeliv_eq], h.opened_eq,
        h.openDeliv_eq, rfl⟩
    · exact ⟨rfl, h⟩
  | deliverOpen _ =>
    dsimp only [HComState.stepBackdoor]
    rw [h.aborted_eq, h.opened_eq]
    split_ifs
    · exact ⟨rfl, h.cap_eq, h.bits_rel, h.comDeliv_eq, rfl,
        by simp [h.openDeliv_eq], rfl⟩
    · exact ⟨rfl, h⟩
  | abort =>
    exact ⟨rfl, h.cap_eq, h.bits_rel, h.comDeliv_eq, h.opened_eq, h.openDeliv_eq, rfl⟩

/-- Two `HComState` banks agree on all public metadata and commitment occupancy
(`Option.isSome`). -/
abbrev HComState.PubEq (b₁ b₂ : HComState) : Prop :=
  b₁.BitsRel (fun x y => ∀ id, (x id).isSome = (y id).isSome) b₂

/-- Symmetry of `HComState.PubEq`. -/
theorem HComState.PubEq.symm {b₁ b₂ : HComState} (h : b₁.PubEq b₂) : b₂.PubEq b₁ :=
  ⟨h.cap_eq.symm, fun id => (h.bits_rel id).symm, h.comDeliv_eq.symm, h.opened_eq.symm,
    h.openDeliv_eq.symm, h.aborted_eq.symm⟩

/-- Transitivity of `HComState.PubEq`. -/
theorem HComState.PubEq.trans {b₁ b₂ b₃ : HComState} (h₁ : b₁.PubEq b₂) (h₂ : b₂.PubEq b₃) :
    b₁.PubEq b₃ :=
  ⟨h₁.cap_eq.trans h₂.cap_eq, fun id => (h₁.bits_rel id).trans (h₂.bits_rel id),
    h₁.comDeliv_eq.trans h₂.comDeliv_eq, h₁.opened_eq.trans h₂.opened_eq,
    h₁.openDeliv_eq.trans h₂.openDeliv_eq, h₁.aborted_eq.trans h₂.aborted_eq⟩

/-- Backdoor steps preserve `HComState.PubEq` and return equal backdoor outputs. -/
theorem HComState.PubEq.stepBackdoor {b₁ b₂ : HComState} (h : b₁.PubEq b₂) (q : HComBackdoor) :
    (b₁.stepBackdoor q).1 = (b₂.stepBackdoor q).1 ∧
      (b₁.stepBackdoor q).2.PubEq (b₂.stepBackdoor q).2 :=
  HComState.BitsRel.stepBackdoor (fun hP => hP) h q

/-- Sender input steps on `HComState` preserve `cap`. -/
theorem HComState.stepSender_cap (s : HComState) (x : HComInput) :
    (s.stepSender x).2.cap = s.cap := by
  cases x <;> dsimp only [HComState.stepSender] <;> split_ifs
  all_goals rfl

private theorem HComState.stepBackdoor_fields (s : HComState) (q : HComBackdoor) :
    (s.stepBackdoor q).2.cap = s.cap ∧ (s.stepBackdoor q).2.bits = s.bits ∧
      (s.stepBackdoor q).2.opened = s.opened := by
  cases q <;> dsimp only [HComState.stepBackdoor] <;> (try split_ifs) <;> exact ⟨rfl, rfl, rfl⟩

/-- Backdoor steps on `HComState` preserve `cap`. -/
theorem HComState.stepBackdoor_cap (s : HComState) (q : HComBackdoor) :
    (s.stepBackdoor q).2.cap = s.cap :=
  (s.stepBackdoor_fields q).1

/-- Backdoor steps on `HComState` preserve `bits`. -/
theorem HComState.stepBackdoor_bits (s : HComState) (q : HComBackdoor) :
    (s.stepBackdoor q).2.bits = s.bits :=
  (s.stepBackdoor_fields q).2.1

/-- Backdoor steps on `HComState` preserve `opened`. -/
theorem HComState.stepBackdoor_opened (s : HComState) (q : HComBackdoor) :
    (s.stepBackdoor q).2.opened = s.opened :=
  (s.stepBackdoor_fields q).2.2

/-- Non-abort backdoor steps on `HComState` preserve `aborted`. -/
theorem HComState.stepBackdoor_aborted_of_ne (s : HComState) {q : HComBackdoor}
    (hq : q ≠ .abort) : (s.stepBackdoor q).2.aborted = s.aborted := by
  cases q with
  | abort => exact (hq rfl).elim
  | queryCommit _ | queryOpen _ => rfl
  | deliverCommit _ | deliverOpen _ =>
    dsimp only [HComState.stepBackdoor]
    split_ifs <;> rfl

private theorem HCom2State.stepBackdoor_bank_eq {s : HCom2State} {q : HCom2Backdoor} {k : Fin 2}
    {α : Type*} (f : HComState → α) (hf : ∀ b cmd, f (b.stepBackdoor cmd).2 = f b) :
    f ((s.stepBackdoor q).2.bank k) = f (s.bank k) := by
  dsimp only [HCom2State.stepBackdoor]
  by_cases hk : k = q.sender
  · subst hk
    simpa using hf (s.bank q.sender) q.cmd
  · simp [hk]

/-- Backdoor steps on `HCom2State` preserve each directional bank's `cap`. -/
theorem HCom2State.stepBackdoor_cap (s : HCom2State) (q : HCom2Backdoor) (k : Fin 2) :
    ((s.stepBackdoor q).2.bank k).cap = (s.bank k).cap :=
  HCom2State.stepBackdoor_bank_eq HComState.cap HComState.stepBackdoor_cap

/-- Backdoor steps on `HCom2State` preserve each directional bank's `bits`. -/
theorem HCom2State.stepBackdoor_bits (s : HCom2State) (q : HCom2Backdoor) (k : Fin 2) :
    ((s.stepBackdoor q).2.bank k).bits = (s.bank k).bits :=
  HCom2State.stepBackdoor_bank_eq HComState.bits HComState.stepBackdoor_bits

/-- Backdoor steps on `HCom2State` preserve each directional bank's `opened`. -/
theorem HCom2State.stepBackdoor_opened (s : HCom2State) (q : HCom2Backdoor) (k : Fin 2) :
    ((s.stepBackdoor q).2.bank k).opened = (s.bank k).opened :=
  HCom2State.stepBackdoor_bank_eq HComState.opened HComState.stepBackdoor_opened

private theorem HComAndState.stepBackdoor_hcom_eq {s : HComAndState} {q : HComAndBackdoor}
    {k : Fin 2} {α : Type*} (f : HComState → α)
    (hf : ∀ b cmd, f (b.stepBackdoor cmd).2 = f b) :
    f ((s.stepBackdoor q).2.hcom.bank k) = f (s.hcom.bank k) := by
  cases q with
  | hcom bq => exact HCom2State.stepBackdoor_bank_eq f hf
  | queryAnd _ _ | abortAnd _ _ =>
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots _ _ <;> rfl
  | deliverAnd _ _ =>
    dsimp only [HComAndState.stepBackdoor]
    split_ifs
    · cases s.andSlots _ _ <;> rfl
    · rfl

/-- Backdoor steps on `HComAndState` preserve each directional bank's `cap`. -/
theorem HComAndState.stepBackdoor_cap (s : HComAndState) (q : HComAndBackdoor) (k : Fin 2) :
    ((s.stepBackdoor q).2.hcom.bank k).cap = (s.hcom.bank k).cap :=
  HComAndState.stepBackdoor_hcom_eq HComState.cap HComState.stepBackdoor_cap

/-- Backdoor steps on `HComAndState` preserve each directional bank's `bits`. -/
theorem HComAndState.stepBackdoor_bits (s : HComAndState) (q : HComAndBackdoor) (k : Fin 2) :
    ((s.stepBackdoor q).2.hcom.bank k).bits = (s.hcom.bank k).bits :=
  HComAndState.stepBackdoor_hcom_eq HComState.bits HComState.stepBackdoor_bits

/-- Backdoor steps on `HComAndState` preserve each directional bank's `opened`. -/
theorem HComAndState.stepBackdoor_opened (s : HComAndState) (q : HComAndBackdoor) (k : Fin 2) :
    ((s.stepBackdoor q).2.hcom.bank k).opened = (s.hcom.bank k).opened :=
  HComAndState.stepBackdoor_hcom_eq HComState.opened HComState.stepBackdoor_opened

/-- Party-input steps on `HComAndState` never erase a committed bit: a slot of bank `k` that is
uncommitted after the step was already uncommitted before it. -/
theorem HComAndState.stepInput_bits_none_of_none (s : HComAndState) (i : Fin 2)
    (x : HComAndInput) {k : Fin 2} {id : ℕ}
    (hnone : ((s.stepInput i x).2.hcom.bank k).bits id = none) :
    (s.hcom.bank k).bits id = none := by
  cases x with
  | commit cid b =>
    dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender] at hnone
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self] at hnone
      split_ifs at hnone
      · dsimp only at hnone
        by_cases hid : id = cid
        · subst hid
          simp at hnone
        · simpa [Function.update_of_ne hid] using hnone
      · exact hnone
    · simpa [Function.update_of_ne hki] using hnone
  | openLin ids =>
    dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender] at hnone
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self] at hnone
      split_ifs at hnone <;> exact hnone
    · simpa [Function.update_of_ne hki] using hnone
  | queryCommit _ | queryOpen _ => exact hnone
  | proveAnd _ _ _ =>
    dsimp only [HComAndState.stepInput] at hnone
    split_ifs at hnone <;> exact hnone
  | queryAnd _ _ idD =>
    dsimp only [HComAndState.stepInput] at hnone
    cases hst : s.andSlots (1 - i) idD with
    | verified _ _ =>
      simp only [hst] at hnone
      split_ifs at hnone <;> exact hnone
    | idle | pending _ _ | aborted =>
      simpa only [hst] using hnone

/-! ### Zero-call budget bounds -/

private theorem det_polyBounded {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (hinit : ∀ κ C, (F.init κ C).IsQueryBounded 0)
    (hin : ∀ i x s, ((F.onInput i x).run s).IsQueryBounded 0)
    (hback : ∀ q s, ((F.onBackdoor q).run s).IsQueryBounded 0) :
    F.toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  refine ⟨hinit κ C, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · exact Machine.isQueryBounded_sample (hin i x s)
  · exact Machine.isQueryBounded_sample (hback q s)

/-- `fHCom sender cap` is purely deterministic and has call budget `0`. -/
theorem fHCom_polyBounded (sender : Fin 2) (cap : ℕ → ℕ) :
    (fHCom sender cap).toProtocol.PolyBounded 0 :=
  det_polyBounded (fHCom sender cap) (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ => OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ => OracleComp.IsCostBounded.pure _ 0)

/-- `fHCom2 cap` is purely deterministic and has call budget `0`. -/
theorem fHCom2_polyBounded (cap : ℕ → ℕ) :
    (fHCom2 cap).toProtocol.PolyBounded 0 :=
  det_polyBounded (fHCom2 cap) (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ => OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ => OracleComp.IsCostBounded.pure _ 0)

/-- `fHComAnd cap` is purely deterministic and has call budget `0`. -/
theorem fHComAnd_polyBounded (cap : ℕ → ℕ) :
    (fHComAnd cap).toProtocol.PolyBounded 0 :=
  det_polyBounded (fHComAnd cap) (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ => OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ => OracleComp.IsCostBounded.pure _ 0)

/-! ### Checked boundary witnesses -/

/-- Valid XOR opening and out-of-capacity rejection in `fHCom`. -/
private example :
    let s0 : HComState := { cap := 2 }
    let s1 := (s0.stepSender (.commit 0 true)).2
    let s2 := (s1.stepSender (.commit 1 true)).2
    let s3 := (s2.stepSender (.commit 2 true)).2
    let s4 := (s3.stepSender (.openLin [0, 1])).2
    let s5 := (s4.stepBackdoor (.deliverOpen [0, 1])).2
    s3.bits 2 = none ∧
      (s5.stepReceiver (.queryOpen [0, 1])).1 = some (.openedLin [0, 1] false) :=
  ⟨rfl, rfl⟩

/-- Valid AND triple verifies while false AND triple (`true && true ≠ false`) is rejected even
after `deliverAnd`, and `abortAnd` reports `.aborted` while keeping already-verified outputs. -/
private example :
    let s0 := HComAndState.init 4
    let s1 := (s0.stepInput 0 (.commit 0 true)).2
    let s2 := (s1.stepInput 0 (.commit 1 true)).2
    let s3 := (s2.stepInput 0 (.commit 2 true)).2
    let s4 := (s3.stepInput 0 (.commit 3 false)).2
    let s5 := (s4.stepInput 0 (.proveAnd 0 1 2)).2
    let s6 := (s5.stepBackdoor (.deliverAnd 0 2)).2
    let s7 := (s6.stepInput 0 (.proveAnd 0 1 3)).2
    let s8 := (s7.stepBackdoor (.deliverAnd 0 3)).2
    let s9 := (s8.stepBackdoor (.abortAnd 0 3)).2
    (s6.stepInput 1 (.queryAnd 0 1 2)).1 = some (.andVerified 0 0 1 2) ∧
    (s8.stepInput 1 (.queryAnd 0 1 3)).1 = none ∧
    (s9.stepInput 1 (.queryAnd 0 1 3)).1 = some .aborted ∧
    (s9.stepInput 1 (.queryAnd 0 1 2)).1 = some (.andVerified 0 0 1 2) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC
