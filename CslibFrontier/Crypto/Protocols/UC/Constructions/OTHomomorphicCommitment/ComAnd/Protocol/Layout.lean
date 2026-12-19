/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment

import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Tactic.UpdateSimp

/-!
# Committed-AND Slot Layout, Wire Types, and Pure `HComState` Mirrors

Foundational definitions and pure `HComState` loop specifications shared by `Hybrid`, `Sim`,
`Completeness`, `Invariant`, and `Security`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.extCap`, `andRSlot`, `andUSlot`, `andLin1`, `andLin2`, `sampleBits`:
  extended capacity, disjoint auxiliary slot/opening layout, and fair bit-vector sampling.
* `Cslib.Crypto.Protocols.UC.ComAndNetQ`, `ComAndNetR`, `VerifyStatus`, `ProverProofState`,
  `VerifierProofState`, `ComAndFullNetQ`, `ComAndFullNetR`, `ComAndExecSpec`: shared wire and
  proof-state types.
* `Cslib.Crypto.Protocols.UC.evalCheckAuxCom`, `evalVerifyAux`, `markAuxCommitted`,
  `recordAuxOpen`, `applyCommitAux`, `applyOpenAux`: pure `HComState` auxiliary loop mirrors.

## Main results

* `Cslib.Crypto.Protocols.UC.decode_aux_slot`, `decode_andRSlot`, `decode_andUSlot`,
  `andCheck_sound_unique`, `eval_sampleBits`, `sampleBits_isQueryBounded`,
  `markAuxCommitted_spec`, `recordAuxOpen_spec`, `evalCheckAuxCom_iff`,
  `evalVerifyAux_ne_rejected`, `evalVerifyAux_accepted_iff`, `applyCommitAux_fields`,
  `applyCommitAux_bits`, `applyOpenAux_spec`: layout decoding, algebra, and pure mirror specs.
-/

public meta section

/-- Domain `simp` set for `ComAnd` slot layout, state setters, sync mirrors, and handler lemmas. -/
register_simp_attr com_and_simps

end

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Extended capacity, slot layout, and 5-line AND algebra -/

/-- Extended slot capacity of `fHCom2`: `cap κ` user slots plus `2 * κ` auxiliary slots (`[r]` and
`[u]`) for each target slot `idD < cap κ`. -/
@[expose] def extCap (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  cap κ + 2 * κ * cap κ

/-- Auxiliary `[r]` slot index for target `idD` and repetition `r`. -/
@[expose] def andRSlot (c κ idD r : ℕ) : ℕ :=
  c + 2 * (idD * κ + r)

/-- Auxiliary `[u]` slot index for target `idD` and repetition `r`. -/
@[expose] def andUSlot (c κ idD r : ℕ) : ℕ :=
  c + 2 * (idD * κ + r) + 1

/-- Linear combination `[r] ⊕ e·[a]` opened in repetition `r`. -/
@[expose] def andLin1 (c κ idD idA r : ℕ) (e : Bool) : List ℕ :=
  if e then [andRSlot c κ idD r, idA] else [andRSlot c κ idD r]

/-- Linear combination `[u] ⊕ e·[d] ⊕ t·[b]` opened in repetition `r`. -/
@[expose] def andLin2 (c κ idD idB r : ℕ) (e t : Bool) : List ℕ :=
  andUSlot c κ idD r :: ((if e then [idD] else []) ++ (if t then [idB] else []))

/-- Sample `k` independent uniform fair bits via `OracleComp.replicate`. -/
def sampleBits (k : ℕ) : ProbComp (List Bool) :=
  OracleComp.replicate k unifBool

/-- Extended capacity `extCap cap κ` is at least the user capacity `cap κ`. -/
theorem le_extCap (cap : ℕ → ℕ) (κ : ℕ) : cap κ ≤ extCap cap κ :=
  Nat.le_add_right _ _
scoped grind_pattern le_extCap => extCap cap κ

/-- Auxiliary `[r]` slot indices lie at or above the user capacity `c`. -/
theorem le_andRSlot (c κ idD r : ℕ) : c ≤ andRSlot c κ idD r :=
  Nat.le_add_right _ _
scoped grind_pattern le_andRSlot => andRSlot c κ idD r

/-- Auxiliary `[u]` slot indices lie at or above the user capacity `c`. -/
theorem le_andUSlot (c κ idD r : ℕ) : c ≤ andUSlot c κ idD r :=
  Nat.le_succ_of_le (Nat.le_add_right _ _)
scoped grind_pattern le_andUSlot => andUSlot c κ idD r

/-- Auxiliary `[r]` slot indices lie strictly below `c + 2 * κ * c`. -/
theorem andRSlot_lt {c κ idD r : ℕ} (hd : idD < c) (hr : r < κ) :
    andRSlot c κ idD r < c + 2 * κ * c := by
  unfold andRSlot
  nlinarith
scoped grind_pattern andRSlot_lt => andRSlot c κ idD r

/-- Auxiliary `[u]` slot indices lie strictly below `c + 2 * κ * c`. -/
theorem andUSlot_lt {c κ idD r : ℕ} (hd : idD < c) (hr : r < κ) :
    andUSlot c κ idD r < c + 2 * κ * c := by
  unfold andUSlot
  nlinarith
scoped grind_pattern andUSlot_lt => andUSlot c κ idD r

/-- Auxiliary `[r]` and `[u]` slot indices are always disjoint (even vs. odd offset). -/
@[simp]
theorem andRSlot_ne_andUSlot (c κ idD₁ r₁ idD₂ r₂ : ℕ) :
    andRSlot c κ idD₁ r₁ ≠ andUSlot c κ idD₂ r₂ := by
  unfold andRSlot andUSlot
  omega
scoped grind_pattern andRSlot_ne_andUSlot => andRSlot c κ idD₁ r₁, andUSlot c κ idD₂ r₂

/-- Injectivity of `andRSlot` in `(idD, r)` for `r < κ`. -/
theorem andRSlot_inj {c κ idD₁ r₁ idD₂ r₂ : ℕ} (hr₁ : r₁ < κ) (hr₂ : r₂ < κ)
    (h : andRSlot c κ idD₁ r₁ = andRSlot c κ idD₂ r₂) : idD₁ = idD₂ ∧ r₁ = r₂ :=
  Nat.mul_add_inj_right hr₁ hr₂ (by grind [andRSlot])

/-- Injectivity of `andUSlot` in `(idD, r)` for `r < κ`. -/
theorem andUSlot_inj {c κ idD₁ r₁ idD₂ r₂ : ℕ} (hr₁ : r₁ < κ) (hr₂ : r₂ < κ)
    (h : andUSlot c κ idD₁ r₁ = andUSlot c κ idD₂ r₂) : idD₁ = idD₂ ∧ r₁ = r₂ :=
  Nat.mul_add_inj_right hr₁ hr₂ (by grind [andUSlot])

/-- `andLin1` always contains an auxiliary slot `≥ c`, so it is never a user-only opening list. -/
@[simp, scoped grind =]
theorem andLin1_not_user (c κ idD idA r : ℕ) (e : Bool) :
    (andLin1 c κ idD idA r e).all (· < c) = false := by
  cases e <;> simp [andLin1, andRSlot]

/-- `andLin2` always starts with an auxiliary slot `≥ c`, so it is never a user-only opening list.
-/
@[simp, scoped grind =]
theorem andLin2_not_user (c κ idD idB r : ℕ) (e t : Bool) :
    (andLin2 c κ idD idB r e t).all (· < c) = false := by
  simp [andLin2, Nat.not_lt.mpr (le_andUSlot c κ idD r)]

/-- First and second auxiliary linear-combination opening lists are always distinct. -/
@[simp]
theorem andLin1_ne_andLin2 (c κ idD₁ idA r₁ : ℕ) (e₁ : Bool) (idD₂ idB r₂ : ℕ) (e₂ t₂ : Bool) :
    andLin1 c κ idD₁ idA r₁ e₁ ≠ andLin2 c κ idD₂ idB r₂ e₂ t₂ := by
  cases e₁ <;> intro h <;>
    simp only [andLin1, andLin2, ↓reduceIte, Bool.false_eq_true, List.cons.injEq] at h <;>
    exact andRSlot_ne_andUSlot c κ idD₁ r₁ idD₂ r₂ h.1
scoped grind_pattern andLin1_ne_andLin2 =>
  andLin1 c κ idD₁ idA r₁ e₁, andLin2 c κ idD₂ idB r₂ e₂ t₂

theorem decode_aux_slot {c κ id : ℕ} (hκ : 0 < κ) (hlo : c ≤ id) (hhi : id < c + 2 * κ * c) :
    let idD := ((id - c) / 2) / κ
    let r := ((id - c) / 2) % κ
    idD < c ∧ r < κ ∧
      (id = andRSlot c κ idD r ∧ (id - c) % 2 = 0 ∨
        id = andUSlot c κ idD r ∧ (id - c) % 2 = 1) := by
  have h1 : (id - c) / 2 < κ * c := Nat.div_lt_of_lt_mul (by grind)
  have hdiv : ((id - c) / 2) / κ < c := by rwa [Nat.div_lt_iff_lt_mul hκ, Nat.mul_comm]
  have hdm : ((id - c) / 2) / κ * κ + ((id - c) / 2) % κ = (id - c) / 2 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  refine ⟨hdiv, Nat.mod_lt _ hκ, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one (id - c) with hpar | hpar
  · exact Or.inl ⟨by grind [andRSlot], hpar⟩
  · exact Or.inr ⟨by grind [andUSlot], hpar⟩

private theorem decode_andSlot {c κ idD r off : ℕ} (hr : r < κ) (hoff : off < 2) :
    ((andRSlot c κ idD r + off - c) / 2) / κ = idD ∧
    ((andRSlot c κ idD r + off - c) / 2) % κ = r ∧
    (andRSlot c κ idD r + off - c) % 2 = off := by
  have h1 : (andRSlot c κ idD r + off - c) / 2 = idD * κ + r := by grind [andRSlot]
  have h2 : (andRSlot c κ idD r + off - c) % 2 = off := by grind [andRSlot]
  rw [h1, Nat.mul_comm idD κ, Nat.mul_add_div (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl, h2⟩

theorem decode_andRSlot {c κ idD r : ℕ} (hr : r < κ) :
    ((andRSlot c κ idD r - c) / 2) / κ = idD ∧
    ((andRSlot c κ idD r - c) / 2) % κ = r ∧
    (andRSlot c κ idD r - c) % 2 = 0 :=
  decode_andSlot (off := 0) hr (by omega)

theorem decode_andUSlot {c κ idD r : ℕ} (hr : r < κ) :
    ((andUSlot c κ idD r - c) / 2) / κ = idD ∧
    ((andUSlot c κ idD r - c) / 2) % κ = r ∧
    (andUSlot c κ idD r - c) % 2 = 1 :=
  decode_andSlot (off := 1) hr (by omega)

/-- Evaluating `xorBits` on `andLin1` yields `rBit ^^ (e && a)`. -/
theorem xorBits_andLin1 {bits : ℕ → Option Bool} {c κ idD idA r : ℕ} {e rBit a : Bool}
    (hr : bits (andRSlot c κ idD r) = some rBit) (ha : bits idA = some a) :
    xorBits bits (andLin1 c κ idD idA r e) = (rBit ^^ (e && a)) := by
  cases e <;> simp [andLin1, xorBits, hr, ha]

/-- Evaluating `xorBits` on `andLin2` yields `(uBit ^^ (e && d)) ^^ (t && b)`. -/
theorem xorBits_andLin2 {bits : ℕ → Option Bool} {c κ idD idB r : ℕ} {e t uBit d b : Bool}
    (hu : bits (andUSlot c κ idD r) = some uBit) (hd : bits idD = some d)
    (hb : bits idB = some b) :
    xorBits bits (andLin2 c κ idD idB r e t) = ((uBit ^^ (e && d)) ^^ (t && b)) := by
  cases e <;> cases t <;> simp [andLin2, xorBits, hu, hd, hb]

private theorem andCheck_complete (r a b e : Bool) :
    (((r && b) ^^ (e && (a && b))) ^^ ((r ^^ (e && a)) && b)) = false := by
  cases r <;> cases a <;> cases b <;> cases e <;> rfl

theorem andCheck_sound_unique {r u a b d e₁ e₂ : Bool} (hd : d ≠ (a && b))
    (h1 : ((u ^^ (e₁ && d)) ^^ ((r ^^ (e₁ && a)) && b)) = false)
    (h2 : ((u ^^ (e₂ && d)) ^^ ((r ^^ (e₂ && a)) && b)) = false) : e₁ = e₂ := by
  cases r <;> cases u <;> cases a <;> cases b <;> cases d <;> cases e₁ <;> cases e₂ <;> simp_all

theorem eval_sampleBits (k : ℕ) :
    (sampleBits k).eval = (PMF.uniformOfFintype (Fin k → Bool)).map List.ofFn := by
  rw [sampleBits, ProbComp.eval_replicate, eval_unifBool, Probability.PMF.pi_uniformOfFintype]

/-- `sampleBits k` makes at most `k` fair-coin queries. -/
theorem sampleBits_isQueryBounded : ∀ k, (sampleBits k).IsQueryBounded k
  | 0 => OracleComp.IsCostBounded.pure [] 0
  | k + 1 => by
    rw [sampleBits, OracleComp.replicate_succ, Nat.add_comm]
    exact unifBool_isQueryBounded.bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (sampleBits_isQueryBounded k)

/-! ### Shared wire, proof-state, and execution types -/

/-- Outer network queries of `comAndHybrid`: read a prover's proof announcement, trigger a
verifier's challenge vector, deliver a challenge to a prover, or trigger verification. -/
inductive ComAndNetQ : Type
  | readProof (sender : Fin 2) (idD : ℕ)
  | sendChallenge (sender : Fin 2) (idA idB idD : ℕ)
  | deliverChallenge (sender : Fin 2) (idD : ℕ) (es : List Bool)
  | finishVerify (sender : Fin 2) (idD : ℕ)
  deriving DecidableEq, Repr

/-- Outer network replies of `comAndHybrid`. -/
inductive ComAndNetR : Type
  | proofAnn (ann : Option (ℕ × ℕ))
  | challenge (es : Option (List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Outcome of checking all `κ` repetitions of an AND proof in `fHCom2`. -/
inductive VerifyStatus : Type
  | waiting
  | accepted
  | rejected
  deriving DecidableEq, Repr

/-- Honest prover's per-target-slot state in `comAndHybrid`. -/
inductive ProverProofState : Type
  | idle
  | committed (idA idB : ℕ) (rBits : List Bool)
  | responded (idA idB : ℕ)
  deriving DecidableEq, Repr

/-- Read the announced `(idA, idB)` pair from a `ProverProofState`, if any. -/
@[expose, simp, scoped grind =] def ProverProofState.ann? : ProverProofState → Option (ℕ × ℕ)
  | .idle => none
  | .committed idA idB _ | .responded idA idB => some (idA, idB)

/-- Honest verifier's per-target-slot state in `comAndHybrid` and `comAndSim`. -/
inductive VerifierProofState : Type
  | idle
  | challenged (idA idB : ℕ) (es : List Bool)
  | verified (idA idB : ℕ)
  | aborted
  deriving DecidableEq, Repr

/-- Full network query type of `comAndProtocol cap`. -/
abbrev ComAndFullNetQ : Type := ComAndNetQ ⊕ RoutedNetQ 2 HComInput HCom2Backdoor

/-- Full network reply type of `comAndProtocol cap`. -/
abbrev ComAndFullNetR : Type := ComAndNetR ⊕ RoutedNetR HComOutput (Option HComOutput)

/-- Execution oracle specification for `comAndProtocol` and `midMachine` with dummy adversary. -/
abbrev ComAndExecSpec :=
  execSpec 2 HComAndInput HComAndOutput
    (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)

/-! ### Pure `HComState` mirrors of auxiliary loops and specifications -/

/-- Pure mirror of `checkAuxComLoop` on an `HComState` bank. -/
@[expose] def evalCheckAuxCom (bank : HComState) (c κ idD : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    evalCheckAuxCom bank c κ idD k &&
      bank.comDelivered (andRSlot c κ idD k) &&
      bank.comDelivered (andUSlot c κ idD k)

/-- Pure mirror of `verifyAuxLoop` on a non-aborted `HComState` bank. -/
@[expose] def evalVerifyAux (bank : HComState) (c κ idD idA idB : ℕ) (es : List Bool) :
    ℕ → VerifyStatus
  | 0 => .accepted
  | k + 1 =>
    let st := evalVerifyAux bank c κ idD idA idB es k
    if st == .rejected then .rejected
    else
      let e := es.getD k false
      let l1 := andLin1 c κ idD idA k e
      if bank.openDelivered l1 then
        match bank.opened l1 with
        | some t =>
          let l2 := andLin2 c κ idD idB k e t
          if bank.openDelivered l2 then
            match bank.opened l2 with
            | some false => st
            | some true => .rejected
            | none => .waiting
          else .waiting
        | none => .waiting
      else .waiting

/-- Mark auxiliary `[r]` and `[u]` slots committed (with placeholder `false`) for repetitions
`0, ..., k - 1`. -/
@[expose] def markAuxCommitted (bank : HComState) (c κ idD : ℕ) : ℕ → HComState
  | 0 => bank
  | k + 1 =>
    let b1 := markAuxCommitted bank c κ idD k
    let b2 := { b1 with bits := Function.update b1.bits (andRSlot c κ idD k) (some false) }
    { b2 with bits := Function.update b2.bits (andUSlot c κ idD k) (some false) }

/-- Record simulated openings `andLin1 ↦ t_r` and `andLin2 ↦ false` for repetitions
`0, ..., k - 1`. -/
@[expose] def recordAuxOpen (bank : HComState) (c κ idD idA idB : ℕ) (es tBits : List Bool) :
    ℕ → HComState
  | 0 => bank
  | k + 1 =>
    let b1 := recordAuxOpen bank c κ idD idA idB es tBits k
    let e := es.getD k false
    let t := tBits.getD k false
    let b2 := { b1 with opened := Function.update b1.opened (andLin1 c κ idD idA k e) (some t) }
    { b2 with opened := Function.update b2.opened (andLin2 c κ idD idB k e t) (some false) }

/-- Pure mirror of `commitAuxLoop`: commits auxiliary `[r]` and `[u]` pairs for `0, ..., k - 1`
on `HComState`. -/
@[expose] def applyCommitAux (bank : HComState) (c κ idD : ℕ) (b : Bool) (rBits : List Bool) :
    ℕ → HComState
  | 0 => bank
  | k + 1 =>
    let b1 := applyCommitAux bank c κ idD b rBits k
    let rBit := rBits.getD k false
    let b2 := (b1.stepSender (.commit (andRSlot c κ idD k) rBit)).2
    (b2.stepSender (.commit (andUSlot c κ idD k) (rBit && b))).2

/-- Pure mirror of `openAuxLoop`: opens auxiliary linear combinations `andLin1` and `andLin2` for
`0, ..., k - 1` on `HComState`. -/
@[expose] def applyOpenAux (bank : HComState) (c κ idD idA idB : ℕ) (a : Bool)
    (rBits es : List Bool) : ℕ → HComState
  | 0 => bank
  | k + 1 =>
    let b1 := applyOpenAux bank c κ idD idA idB a rBits es k
    let rBit := rBits.getD k false
    let e := es.getD k false
    let t := rBit ^^ (e && a)
    let b2 := (b1.stepSender (.openLin (andLin1 c κ idD idA k e))).2
    (b2.stepSender (.openLin (andLin2 c κ idD idB k e t))).2

theorem markAuxCommitted_spec (bank : HComState) (c κ idD : ℕ) :
    ∀ k, (markAuxCommitted bank c κ idD k).cap = bank.cap ∧
      (markAuxCommitted bank c κ idD k).comDelivered = bank.comDelivered ∧
      (markAuxCommitted bank c κ idD k).opened = bank.opened ∧
      (markAuxCommitted bank c κ idD k).openDelivered = bank.openDelivered ∧
      (markAuxCommitted bank c κ idD k).aborted = bank.aborted ∧
      ∀ id, ((markAuxCommitted bank c κ idD k).bits id).isSome = true ↔
        (bank.bits id).isSome = true ∨
          ∃ r < k, id = andRSlot c κ idD r ∨ id = andUSlot c κ idD r
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl, fun id => by simp [markAuxCommitted]⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4, h5, hbits⟩ := markAuxCommitted_spec bank c κ idD k
    refine ⟨h1, h2, h3, h4, h5, fun id => ?_⟩
    dsimp only [markAuxCommitted]
    rcases eq_or_ne id (andUSlot c κ idD k) with rfl | hu
    · exact iff_of_true (by simp) (Or.inr ⟨k, Nat.lt_succ_self k, Or.inr rfl⟩)
    · rcases eq_or_ne id (andRSlot c κ idD k) with rfl | hr
      · update_simp
        exact iff_of_true rfl (Or.inr ⟨k, Nat.lt_succ_self k, Or.inl rfl⟩)
      · update_simp [hbits]
        grind

theorem recordAuxOpen_spec (bank : HComState) (c κ idD idA idB : ℕ) (es tBits : List Bool) :
    ∀ k, (recordAuxOpen bank c κ idD idA idB es tBits k).cap = bank.cap ∧
      (recordAuxOpen bank c κ idD idA idB es tBits k).bits = bank.bits ∧
      (recordAuxOpen bank c κ idD idA idB es tBits k).comDelivered = bank.comDelivered ∧
      (recordAuxOpen bank c κ idD idA idB es tBits k).openDelivered = bank.openDelivered ∧
      (recordAuxOpen bank c κ idD idA idB es tBits k).aborted = bank.aborted ∧
      (∀ ids, ids.all (· < c) = true →
        (recordAuxOpen bank c κ idD idA idB es tBits k).opened ids = bank.opened ids) ∧
      (∀ ids, (bank.opened ids).isSome = true →
        ((recordAuxOpen bank c κ idD idA idB es tBits k).opened ids).isSome = true) ∧
      (∀ idD' idB' r e t,
        bank.opened (andLin2 c κ idD' idB' r e t) ≠ some true →
        (recordAuxOpen bank c κ idD idA idB es tBits k).opened
          (andLin2 c κ idD' idB' r e t) ≠ some true)
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => h, fun _ _ _ _ _ h => h⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4, h5, huser, hmono, hno⟩ :=
      recordAuxOpen_spec bank c κ idD idA idB es tBits k
    refine ⟨h1, h2, h3, h4, h5, fun ids hu => ?_, fun ids hsome => ?_,
      fun idD' idB' r e t hnt => ?_⟩
    · dsimp only [recordAuxOpen]
      rw [Function.update_of_ne (by grind), Function.update_of_ne (by grind), huser ids hu]
    · dsimp only [recordAuxOpen]
      by_cases h2' : ids = andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false)
      · simp [h2']
      · by_cases h1' : ids = andLin1 c κ idD idA k (es.getD k false)
        · update_simp [h2', h1']
        · update_simp [h2', h1'] using hmono ids hsome
    · dsimp only [recordAuxOpen]
      by_cases h2' : andLin2 c κ idD' idB' r e t =
          andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false)
      · simp [h2']
      · update_simp [h2',
          Ne.symm (andLin1_ne_andLin2 c κ idD idA k (es.getD k false) idD' idB' r e t)]
        exact hno idD' idB' r e t hnt

theorem evalCheckAuxCom_iff (bank : HComState) (c κ idD : ℕ) :
    ∀ k, evalCheckAuxCom bank c κ idD k = true ↔
      ∀ r < k, bank.comDelivered (andRSlot c κ idD r) = true ∧
        bank.comDelivered (andUSlot c κ idD r) = true
  | 0 => by simp [evalCheckAuxCom]
  | k + 1 => by
    simp only [evalCheckAuxCom, Bool.and_eq_true, evalCheckAuxCom_iff bank c κ idD k]
    grind

theorem evalVerifyAux_ne_rejected {bank : HComState} {c κ idD idB : ℕ}
    (idA : ℕ) (es : List Bool)
    (hno : ∀ r e t, bank.opened (andLin2 c κ idD idB r e t) ≠ some true) :
    ∀ k, evalVerifyAux bank c κ idD idA idB es k ≠ .rejected
  | 0 => by simp [evalVerifyAux]
  | k + 1 => by
    have ih := evalVerifyAux_ne_rejected idA es hno k
    dsimp only [evalVerifyAux]
    simp only [beq_iff_eq, ih, ↓reduceIte]
    split_ifs <;> try decide
    rcases bank.opened (andLin1 c κ idD idA k (es.getD k false)) with _ | t
    · simp
    · dsimp only
      split_ifs <;> try decide
      rcases h2 : bank.opened (andLin2 c κ idD idB k (es.getD k false) t) with _ | (_ | _)
      · simp
      · exact ih
      · exact (hno k (es.getD k false) t h2).elim

theorem evalVerifyAux_accepted_iff (bank : HComState) (c κ idD idA idB : ℕ) (es : List Bool) :
    ∀ k, evalVerifyAux bank c κ idD idA idB es k = .accepted ↔
      ∀ r < k, ∃ t,
        bank.openDelivered (andLin1 c κ idD idA r (es.getD r false)) = true ∧
        bank.opened (andLin1 c κ idD idA r (es.getD r false)) = some t ∧
        bank.openDelivered (andLin2 c κ idD idB r (es.getD r false) t) = true ∧
        bank.opened (andLin2 c κ idD idB r (es.getD r false) t) = some false
  | 0 => by simp [evalVerifyAux]
  | k + 1 => by
    have ih := evalVerifyAux_accepted_iff bank c κ idD idA idB es k
    dsimp only [evalVerifyAux]
    constructor
    · intro h
      split_ifs at h with hr hd1
      rcases ho1 : bank.opened (andLin1 c κ idD idA k (es.getD k false)) with _ | t
      · simp_all
      · simp only [ho1] at h
        split_ifs at h with hd2
        rcases ho2 : bank.opened (andLin2 c κ idD idB k (es.getD k false) t) with _ | (_ | _)
        · simp_all
        · simp only [ho2] at h
          exact fun r hlt => (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (ih.mp h r)
            fun heq => heq ▸ ⟨t, hd1, ho1, hd2, ho2⟩
        · simp_all
    · intro h
      have hk := ih.mpr fun r hlt => h r (Nat.lt_succ_of_lt hlt)
      obtain ⟨t, hd1, ho1, hd2, ho2⟩ := h k (Nat.lt_succ_self k)
      simp only [hk, hd1, ho1, hd2, ho2, beq_iff_eq, reduceCtorEq, ↓reduceIte]

theorem applyCommitAux_fields (bank : HComState) (c κ idD : ℕ) (b : Bool) (rBits : List Bool) :
    ∀ k,
      (applyCommitAux bank c κ idD b rBits k).cap = bank.cap ∧
      (applyCommitAux bank c κ idD b rBits k).comDelivered = bank.comDelivered ∧
      (applyCommitAux bank c κ idD b rBits k).opened = bank.opened ∧
      (applyCommitAux bank c κ idD b rBits k).openDelivered = bank.openDelivered ∧
      (applyCommitAux bank c κ idD b rBits k).aborted = bank.aborted
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := applyCommitAux_fields bank c κ idD b rBits k
    dsimp only [applyCommitAux, HComState.stepSender]
    split_ifs <;> exact ⟨h1, h2, h3, h4, h5⟩

private theorem andSlot_ne_of_lt {c κ idD r k : ℕ} (hr : r < k) (hk : k < κ) :
    andRSlot c κ idD r ≠ andRSlot c κ idD k ∧ andUSlot c κ idD r ≠ andUSlot c κ idD k :=
  ⟨fun h => Nat.ne_of_lt hr (andRSlot_inj (Nat.lt_trans hr hk) hk h).2,
   fun h => Nat.ne_of_lt hr (andUSlot_inj (Nat.lt_trans hr hk) hk h).2⟩

theorem applyCommitAux_bits (bank : HComState) (c κ idD : ℕ) (b : Bool)
    (rVec : Fin κ → Bool) (hcap : bank.cap = c + 2 * κ * c) (hD : idD < c)
    (hnone : ∀ r < κ, bank.bits (andRSlot c κ idD r) = none ∧
      bank.bits (andUSlot c κ idD r) = none) :
    ∀ k, k ≤ κ →
      (∀ r : Fin κ, r.val < k →
        (applyCommitAux bank c κ idD b (List.ofFn rVec) k).bits (andRSlot c κ idD r.val) =
          some (rVec r) ∧
        (applyCommitAux bank c κ idD b (List.ofFn rVec) k).bits (andUSlot c κ idD r.val) =
          some (rVec r && b)) ∧
      (∀ id, (∀ r < k, id ≠ andRSlot c κ idD r ∧ id ≠ andUSlot c κ idD r) →
        (applyCommitAux bank c κ idD b (List.ofFn rVec) k).bits id = bank.bits id)
  | 0, _ => ⟨fun _ hr => (Nat.not_lt_zero _ hr).elim, fun _ _ => rfl⟩
  | k + 1, hk => by
    have hlt : k < κ := Nat.lt_of_succ_le hk
    dsimp only [applyCommitAux, HComState.stepSender]
    set b1 := applyCommitAux bank c κ idD b (List.ofFn rVec) k
    obtain ⟨haux, hother⟩ :=
      applyCommitAux_bits bank c κ idD b rVec hcap hD hnone k (Nat.le_of_succ_le hk)
    have hcapk : b1.cap = c + 2 * κ * c :=
      (applyCommitAux_fields bank c κ idD b (List.ofFn rVec) k).1.trans hcap
    have hRnone : b1.bits (andRSlot c κ idD k) = none :=
      (hother _ fun r hr =>
        ⟨(andSlot_ne_of_lt hr hlt).1.symm, andRSlot_ne_andUSlot c κ idD k idD r⟩).trans
        (hnone k hlt).1
    have hUnone : b1.bits (andUSlot c κ idD k) = none :=
      (hother _ fun r hr =>
        ⟨(andRSlot_ne_andUSlot c κ idD r idD k).symm, (andSlot_ne_of_lt hr hlt).2.symm⟩).trans
        (hnone k hlt).2
    have hget : (List.ofFn rVec).getD k false = rVec ⟨k, hlt⟩ := by
      simp [List.getD_eq_getElem?_getD, hlt]
    simp only [hcapk, andRSlot_lt hD hlt, andUSlot_lt hD hlt, hRnone, hUnone, hget,
      Function.update_of_ne (Ne.symm (andRSlot_ne_andUSlot c κ idD k idD k)),
      Option.isNone_none, decide_true, Bool.and_self, ↓reduceIte]
    refine ⟨fun r hr => ?_, fun id hid => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | heq
      · obtain ⟨hneR, hneU⟩ := andSlot_ne_of_lt (c := c) (idD := idD) hr' hlt
        update_simp [andRSlot_ne_andUSlot] using haux r hr'
      · obtain rfl : r = ⟨k, hlt⟩ := Fin.ext heq
        update_simp [andRSlot_ne_andUSlot]
        exact ⟨rfl, rfl⟩
    · update_simp [(hid k (Nat.lt_succ_self k)).2, (hid k (Nat.lt_succ_self k)).1]
      exact hother id fun r hr => hid r (Nat.lt_succ_of_lt hr)

theorem applyOpenAux_spec (bank : HComState) (bS : HComState) (c κ idD idA idB : ℕ)
    (a b : Bool) (rVec : Fin κ → Bool) (es : List Bool)
    (ha : bank.bits idA = some a) (hb : bank.bits idB = some b) (hd : bank.bits idD = some (a && b))
    (haux : ∀ r : Fin κ, bank.bits (andRSlot c κ idD r.val) = some (rVec r) ∧
      bank.bits (andUSlot c κ idD r.val) = some (rVec r && b))
    (hopen : ∀ ids, bank.opened ids = if ids.all (· < c) then bank.opened ids else bS.opened ids) :
    let tVec : Fin κ → Bool := fun r => rVec r ^^ (es.getD r.val false && a)
    ∀ k, k ≤ κ →
      (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).cap = bank.cap ∧
      (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).bits = bank.bits ∧
      (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).comDelivered = bank.comDelivered ∧
      (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).openDelivered =
        bank.openDelivered ∧
      (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).aborted = bank.aborted ∧
      ∀ ids, (applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k).opened ids =
        if ids.all (· < c) then bank.opened ids
        else (recordAuxOpen bS c κ idD idA idB es (List.ofFn tVec) k).opened ids
  | 0, _ => ⟨rfl, rfl, rfl, rfl, rfl, hopen⟩
  | k + 1, hk => by
    have hlt : k < κ := Nat.lt_of_succ_le hk
    have hget : ∀ f : Fin κ → Bool, (List.ofFn f).getD k false = f ⟨k, hlt⟩ := fun f => by
      simp [List.getD_eq_getElem?_getD, hlt]
    dsimp only [applyOpenAux, HComState.stepSender, recordAuxOpen]
    simp only [hget]
    set b1 := applyOpenAux bank c κ idD idA idB a (List.ofFn rVec) es k
    set e := es.getD k false
    set t := rVec ⟨k, hlt⟩ ^^ (e && a)
    obtain ⟨h1, h2, h3, h4, h5, hop⟩ :=
      applyOpenAux_spec bank bS c κ idD idA idB a b rVec es ha hb hd haux hopen k
        (Nat.le_of_succ_le hk)
    have hall1 : b1.allCommitted (andLin1 c κ idD idA k e) = true := by
      rw [HComState.allCommitted, h2]
      cases e <;> simp [andLin1, (haux ⟨k, hlt⟩).1, ha]
    have hall2 : ∀ op, HComState.allCommitted { b1 with opened := op }
        (andLin2 c κ idD idB k e t) = true := fun _ => by
      rw [HComState.allCommitted, h2]
      cases e <;> cases t <;> simp [andLin2, (haux ⟨k, hlt⟩).2, hd, hb]
    have hxor1 : xorBits b1.bits (andLin1 c κ idD idA k e) = t := by
      rw [h2, xorBits_andLin1 (haux ⟨k, hlt⟩).1 ha]
    have hxor2 : xorBits b1.bits (andLin2 c κ idD idB k e t) = false := by
      rw [h2, xorBits_andLin2 (haux ⟨k, hlt⟩).2 hd hb, andCheck_complete]
    simp only [hall1, ↓reduceIte, hxor1, hall2, hxor2]
    refine ⟨h1, h2, h3, h4, h5, fun ids => ?_⟩
    rcases eq_or_ne ids (andLin2 c κ idD idB k e t) with rfl | eq2
    · simp [andLin2_not_user]
    · rcases eq_or_ne ids (andLin1 c κ idD idA k e) with rfl | eq1
      · update_simp
        simp [andLin1_not_user]
      · update_simp using hop ids

end Cslib.Crypto.Protocols.UC
