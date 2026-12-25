/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.RandomOracle
public import CslibFrontier.DataStructure.Dictionary.CuckooHashing.StashZero
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.HashFamily.Uniform
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Semi-Honest Circuit-PSI in the `(F_OPPRF, F_EQ)`-Hybrid Model

Formalizes the two-party Circuit-PSI protocol in the `(F_OPPRF, F_EQ)`-hybrid model using a stash-0
Cuckoo hashing scheme (`Cslib.DataStructure.Dictionary.CuckooHashing.CuckooScheme`) and simple-hash
sender expansion (`simpleHashSender`), motivated by the Cuckoo-hashing Circuit-PSI construction of
[RindalSchoppmann2021]. This is an original formalization; no correspondence to a numbered theorem
of the cited paper is claimed.

Given a stash-0 Cuckoo scheme `S : CuckooScheme ID CSeed p`, a domain-separated query-key derivation
`deriveQueryKey : CSeed → Fin p.numHashes → ID → F`, sender key-payload pairs
`senderIn : List (ID × Payload)`, and receiver items `recvIn : List ID`:

1. A shared Cuckoo seed `seed ← S.seedDist` is sampled; the sender (party 0) samples uniform
   per-bin equality tags `rTag : Fin p.numBins → Tag` and additive payload masks
   `rPay : Fin p.numBins → Payload`, while the receiver (party 1) samples uniform empty-bin dummy
   keys `dummies : Fin p.numBins → F`.
2. The sender submits `opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay` — programming
   `(rTag pt.bin, v - rPay pt.bin)` at each `simpleHashSender` point — and the receiver queries
   `opprfReceiverQueries S deriveQueryKey seed recvIn dummies` against `idealOpprfDist`, obtaining
   `opprfAns : Fin p.numBins → Tag × Payload`.
3. Both parties invoke `idealEqMuxDist` on `(rTag, rPay)` and `opprfAns`, receiving XOR/additive
   secret shares `(out₀, out₁)` of `(eq_b, if eq_b then rPay b + (opprfAns b).2 else 0)` per bin,
   where `eq_b := decide ((opprfAns b).1 = rTag b)`.

## Scope and limitations

* **Hybrid model (`F_OPPRF`, `F_EQ`) and repeated-query caveat:** Both the OPPRF and equality-mux
  sub-functionalities are modeled as ideal `PMF` gates (`idealOpprfDist`, `idealEqMuxDist`).
  `idealOpprfDist` samples independent uniform answers for unprogrammed queries across distinct
  bins, so it models a consistent function on repeated unprogrammed queries only when receiver bin
  query keys are injective (an additional `Nat.choose p.numBins 2 / |F|` term in a concrete
  OKVS/OPPRF instantiation). Instantiating `F_OPPRF` with a concrete OKVS/VOLE sub-protocol
  (which also appends the encoded OKVS table to the receiver's view and leaks
  `senderIn.length * p.numHashes`) and instantiating `F_EQ` are separate downstream compositions.
* **Semi-honest information-theoretic simulation and relation to `MPC.RandomOracle`:**
  `circuitPSIHybrid_sender_closeTo_sim` and `circuitPSIHybrid_receiver_closeTo_sim` bound total
  variation (`CloseTo`) directly between the real `(view, (out₀, out₁))` distribution and the
  explicit `PMF` simulators (`circuitPSISenderSim`, `circuitPSIReceiverSim`), holding against
  arbitrary computationally unbounded distinguishers with no PPT or query-bound certificate.
  `CloseTo` directly implies oracle-free (`qD = 0`) simulation in `MPC.TwoPartyNPROMAdvBound`.
  `circuitPSIFunctionality` returns `PMF (MPC.TwoPartyOutcome ...)` rather than
  `MPC.TwoPartyFunctionality` (`ProbComp`) so `CuckooScheme.seedDist : PMF CSeed` remains
  unrestricted without `[Fintype CSeed]`; `CslibFrontier.Crypto.Protocols.MPC.RandomOracle` is
  imported for the four-field `MPC.TwoPartyOutcome` record.
* **Explicit leakage and input preconditions:** Both parties receive leakage `seed : CSeed` via
  `circuitPSIFunctionality`. Security and correctness require duplicate-free receiver items
  (`recvIn.Nodup`), `recvIn.length ≤ S.maxItems`, and a seed-level query-key injectivity error
  bound `keyCollErr` on `senderIn.map Prod.fst ∪ recvIn` (no `Nodup` hypothesis is needed on
  `senderIn`: both `opprfSenderQueries` and `idealBinTarget` select the first matching entry).
* **Fallback table on Cuckoo failure:** When `S.cuckooPlace seed recvIn = none`, `idealBinTable`
  places items into bins `0..recvIn.length - 1` so the ideal functionality has no hidden aborts
  (requiring `recvIn.length ≤ p.numBins` for the unconditional unique-bin property in
  `idealBinTable_unique_bin`).
* **Instantiation failure bound:** The library's current `CuckooScheme` instance
  `CuckooScheme.ofCuckooHashPair` inherits `failBound = 1 / 2` from
  `IsCuckooHashPair.rehash_prob_le_half`, so every bound instantiated through it is at least
  `1 / 2`; sharper `d ≥ 3` stash-0 schemes can supply smaller `failBound` via `CuckooScheme`.

## Main definitions

* `Cslib.Crypto.Protocols.CircuitPSI.idealOpprfDist`,
  `Cslib.Crypto.Protocols.CircuitPSI.idealEqMuxDist`: ideal `F_OPPRF` and `F_EQ` hybrid gates.
* `Cslib.Crypto.Protocols.CircuitPSI.idealBinTable`,
  `Cslib.Crypto.Protocols.CircuitPSI.idealBinTarget`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIFunctionality`: ideal per-bin Circuit-PSI
  functionality with explicit shared-seed leakage.
* `Cslib.Crypto.Protocols.CircuitPSI.CircuitPSISenderView`,
  `Cslib.Crypto.Protocols.CircuitPSI.CircuitPSIReceiverView`,
  `Cslib.Crypto.Protocols.CircuitPSI.CircuitPSIExec`: party views and full hybrid execution record.
* `Cslib.Crypto.Protocols.CircuitPSI.opprfSenderQueries`,
  `Cslib.Crypto.Protocols.CircuitPSI.opprfReceiverQueries`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIHybridExec`: `(F_OPPRF, F_EQ)`-hybrid protocol
  execution.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSISenderSim`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIReceiverSim`,
  `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIHybridBound`: explicit semi-honest simulators and
  statistical error bound.

## Main results

* `Cslib.Crypto.Protocols.CircuitPSI.idealBinTable_unique_bin`: under `recvIn.Nodup` and
  `recvIn.length ≤ p.numBins`, `idealBinTable` assigns each receiver item a unique bin.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIHybrid_sender_closeTo_sim`: semi-honest sender
  (party 0) statistical simulation within `circuitPSIHybridBound`.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIHybrid_correct_closeTo`: statistical joint outcome
  correctness (`⟨out₀, out₁, senderView.seed, receiverView.seed⟩` against `circuitPSIFunctionality`)
  within `circuitPSIHybridBound`.
* `Cslib.Crypto.Protocols.CircuitPSI.circuitPSIHybrid_receiver_closeTo_sim`: semi-honest receiver
  (party 1) statistical simulation within `circuitPSIHybridBound`.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from Vector-OLE*]
  [RindalSchoppmann2021].
-/

public section

namespace Cslib.Crypto.Protocols.CircuitPSI

open Cslib.Crypto.Protocols Cslib.DataStructure.Dictionary.CuckooHashing Cslib.Probability
open scoped ENNReal NNReal

section Definitions

/-- Ideal `F_OPPRF` gate: returns the first programmed `(Tag × Payload)` in `pts` when `queries b`
appears in `pts`, and an independent uniform `(Tag × Payload)` per bin otherwise (modeling a
consistent function on repeated unprogrammed queries only when `queries` is injective across empty
and non-member bins). -/
@[expose] noncomputable def idealOpprfDist {F Tag Payload : Type} [DecidableEq F] [Fintype Tag]
    [Nonempty Tag] [Fintype Payload] [Nonempty Payload] (p : CuckooParams)
    (pts : List (F × (Tag × Payload))) (queries : Fin p.numBins → F) :
    PMF (Fin p.numBins → Tag × Payload) :=
  (PMF.uniformOfFintype (Fin p.numBins → Tag × Payload)).map fun fresh b =>
    ((pts.find? (fun kv => decide (kv.1 = queries b))).map Prod.snd).getD (fresh b)

/-- Ideal `F_EQ` equality-and-conditional-mux gate: compares `(opprfAns b).1 = rTag b` per bin and
outputs XOR/additive secret shares `(out₀, out₁)` of
`(eq_b, if eq_b then rPay b + (opprfAns b).2 else 0)`. -/
@[expose] noncomputable def idealEqMuxDist {Tag Payload : Type} [DecidableEq Tag]
    [AddCommGroup Payload] [Fintype Payload] [Nonempty Payload] (p : CuckooParams)
    (rTag : Fin p.numBins → Tag) (rPay : Fin p.numBins → Payload)
    (opprfAns : Fin p.numBins → Tag × Payload) :
    PMF ((Fin p.numBins → Bool × Payload) × (Fin p.numBins → Bool × Payload)) :=
  (PMF.uniformOfFintype (Fin p.numBins → Bool × Payload)).map fun out₀ =>
    (out₀, fun b =>
      let eq_b := decide ((opprfAns b).1 = rTag b)
      (Bool.xor (out₀ b).1 eq_b, (if eq_b then rPay b + (opprfAns b).2 else 0) - (out₀ b).2))

/-- Ideal bin-to-receiver-index assignment induced by `S.cuckooPlace seed recvIn`, falling back to
distinct bins `0..recvIn.length - 1` on `none` so the ideal functionality has no hidden aborts. -/
@[expose] def idealBinTable {ID CSeed : Type} {p : CuckooParams} (S : CuckooScheme ID CSeed p)
    (seed : CSeed) (recvIn : List ID) : Fin p.numBins → Option ℕ :=
  match S.cuckooPlace seed recvIn with
  | some table => fun b => (table b).map BinEntry.itemIndex
  | none => fun b => if b.val < recvIn.length then some b.val else none

/-- Ideal per-bin target `(1[y_b ∈ senderIn], payload(y_b))` for bin `b : Fin p.numBins`, taking
the first matching payload in `senderIn`. -/
@[expose] def idealBinTarget {ID CSeed Payload : Type} [DecidableEq ID] [Zero Payload]
    {p : CuckooParams} (S : CuckooScheme ID CSeed p) (seed : CSeed)
    (senderIn : List (ID × Payload)) (recvIn : List ID) (b : Fin p.numBins) : Bool × Payload :=
  match idealBinTable S seed recvIn b with
  | none => (false, 0)
  | some idx =>
    match recvIn[idx]? with
    | none => (false, 0)
    | some y =>
      match senderIn.find? (fun kv => decide (kv.1 = y)) with
      | none => (false, 0)
      | some (_, v) => (true, v)

/-- Ideal two-party Circuit-PSI functionality outputting XOR/additive secret shares `(out₀, out₁)`
of `idealBinTarget` per bin, with explicit shared-seed leakage `seed` to both parties. -/
@[expose] noncomputable def circuitPSIFunctionality {ID CSeed : Type} (Payload : Type)
    [DecidableEq ID] [AddCommGroup Payload] [Fintype Payload] [Nonempty Payload]
    {p : CuckooParams} (S : CuckooScheme ID CSeed p)
    (senderIn : List (ID × Payload)) (recvIn : List ID) :
    PMF (MPC.TwoPartyOutcome (Fin p.numBins → Bool × Payload)
      (Fin p.numBins → Bool × Payload) CSeed CSeed) :=
  S.seedDist.bind fun seed =>
    (PMF.uniformOfFintype (Fin p.numBins → Bool × Payload)).map fun out₀ =>
      { out₀ := out₀
        out₁ := fun b =>
          let tgt := idealBinTarget S seed senderIn recvIn b
          (Bool.xor (out₀ b).1 tgt.1, tgt.2 - (out₀ b).2)
        leak₀ := seed
        leak₁ := seed }

/-- Corrupted sender (party 0) view in `(F_OPPRF, F_EQ)`-hybrid Circuit-PSI. -/
structure CircuitPSISenderView (ID CSeed Tag Payload : Type) (p : CuckooParams) where
  /-- Sender key-payload input list. -/
  items : List (ID × Payload)
  /-- Shared Cuckoo seed. -/
  seed : CSeed
  /-- Per-bin random equality tags drawn by the sender. -/
  rTag : Fin p.numBins → Tag
  /-- Per-bin random payload masks drawn by the sender. -/
  rPay : Fin p.numBins → Payload
  /-- Sender output share returned from `F_EQ`. -/
  out₀ : Fin p.numBins → Bool × Payload

/-- Corrupted receiver (party 1) view in `(F_OPPRF, F_EQ)`-hybrid Circuit-PSI. -/
structure CircuitPSIReceiverView (ID F CSeed Tag Payload : Type) (p : CuckooParams) where
  /-- Receiver key list. -/
  items : List ID
  /-- Shared Cuckoo seed. -/
  seed : CSeed
  /-- Empty-bin dummy query keys drawn by the receiver. -/
  dummies : Fin p.numBins → F
  /-- Answers returned from `F_OPPRF`. -/
  opprfAns : Fin p.numBins → Tag × Payload
  /-- Receiver output share returned from `F_EQ`. -/
  out₁ : Fin p.numBins → Bool × Payload

/-- Full execution outcome of `(F_OPPRF, F_EQ)`-hybrid Circuit-PSI. -/
structure CircuitPSIExec (ID F CSeed Tag Payload : Type) (p : CuckooParams) where
  /-- Corrupted sender (party 0) view. -/
  senderView : CircuitPSISenderView ID CSeed Tag Payload p
  /-- Corrupted receiver (party 1) view. -/
  receiverView : CircuitPSIReceiverView ID F CSeed Tag Payload p
  /-- Sender primary output share. -/
  out₀ : Fin p.numBins → Bool × Payload
  /-- Receiver primary output share. -/
  out₁ : Fin p.numBins → Bool × Payload

/-- Sender's programmed `(queryKey, (rTag pt.bin, v - rPay pt.bin))` list submitted to `F_OPPRF`. -/
@[expose] def opprfSenderQueries {ID F CSeed Tag Payload : Type} [Zero Payload] [Sub Payload]
    {p : CuckooParams} (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F) (seed : CSeed)
    (senderIn : List (ID × Payload)) (rTag : Fin p.numBins → Tag) (rPay : Fin p.numBins → Payload) :
    List (F × (Tag × Payload)) :=
  (simpleHashSender (S.hashBin seed) (deriveQueryKey seed) (senderIn.map Prod.fst)).map fun pt =>
    (pt.queryKey, (rTag pt.bin, (senderIn[pt.itemIndex]?.map Prod.snd |>.getD 0) - rPay pt.bin))

/-- Receiver's per-bin `F_OPPRF` queries (`receiverQueryKeys` on placement, `dummies` otherwise). -/
@[expose] def opprfReceiverQueries {ID F CSeed : Type} {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (seed : CSeed) (recvIn : List ID) (dummies : Fin p.numBins → F) : Fin p.numBins → F :=
  match S.cuckooPlace seed recvIn with
  | some table => receiverQueryKeys (deriveQueryKey seed) recvIn table dummies
  | none => dummies

/-- Execution distribution of `(F_OPPRF, F_EQ)`-hybrid Circuit-PSI using `idealOpprfDist` and
`idealEqMuxDist`. -/
@[expose] noncomputable def circuitPSIHybridExec {ID F CSeed Tag Payload : Type}
    [DecidableEq F] [Fintype F] [Nonempty F] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Payload] [Fintype Payload] [Nonempty Payload] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (senderIn : List (ID × Payload)) (recvIn : List ID) :
    PMF (CircuitPSIExec ID F CSeed Tag Payload p) :=
  S.seedDist.bind fun seed =>
    (PMF.uniformOfFintype (Fin p.numBins → Tag)).bind fun rTag =>
      (PMF.uniformOfFintype (Fin p.numBins → Payload)).bind fun rPay =>
        (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun dummies =>
          (idealOpprfDist p (opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay)
            (opprfReceiverQueries S deriveQueryKey seed recvIn dummies)).bind fun opprfAns =>
            (idealEqMuxDist p rTag rPay opprfAns).map fun eqRes =>
              { senderView := ⟨senderIn, seed, rTag, rPay, eqRes.1⟩
                receiverView := ⟨recvIn, seed, dummies, opprfAns, eqRes.2⟩
                out₀ := eqRes.1
                out₁ := eqRes.2 }

/-- Explicit semi-honest simulator for the corrupted sender (party 0). -/
@[expose] noncomputable def circuitPSISenderSim {ID CSeed Tag Payload : Type}
    [Fintype Tag] [Nonempty Tag] [Fintype Payload] [Nonempty Payload] (p : CuckooParams)
    (senderIn : List (ID × Payload)) (out₀ : Fin p.numBins → Bool × Payload) (seed : CSeed) :
    PMF (CircuitPSISenderView ID CSeed Tag Payload p) :=
  (PMF.uniformOfFintype (Fin p.numBins → Tag)).bind fun rTag =>
    (PMF.uniformOfFintype (Fin p.numBins → Payload)).map fun rPay =>
      ⟨senderIn, seed, rTag, rPay, out₀⟩

/-- Explicit semi-honest simulator for the corrupted receiver (party 1). -/
@[expose] noncomputable def circuitPSIReceiverSim {ID F CSeed Tag Payload : Type}
    [Fintype F] [Nonempty F] [Fintype Tag] [Nonempty Tag] [Fintype Payload] [Nonempty Payload]
    (p : CuckooParams) (recvIn : List ID) (out₁ : Fin p.numBins → Bool × Payload)
    (seed : CSeed) : PMF (CircuitPSIReceiverView ID F CSeed Tag Payload p) :=
  (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun dummies =>
    (PMF.uniformOfFintype (Fin p.numBins → Tag × Payload)).map fun opprfAns =>
      ⟨recvIn, seed, dummies, opprfAns, out₁⟩

/-- Concrete statistical error bound for `(F_OPPRF, F_EQ)`-hybrid Circuit-PSI:
`S.failBound + keyCollErr + (p.numBins * (nSender * p.numHashes)) / |F| + p.numBins / |Tag|`. -/
@[expose] noncomputable def circuitPSIHybridBound (F Tag : Type) {ID CSeed : Type}
    [Fintype F] [Fintype Tag] {p : CuckooParams} (S : CuckooScheme ID CSeed p)
    (keyCollErr : ℝ≥0∞) (nSender : ℕ) : ℝ≥0∞ :=
  S.failBound + keyCollErr +
    ((p.numBins * (nSender * p.numHashes) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
    (p.numBins : ℝ≥0∞) / (Fintype.card Tag : ℝ≥0∞)

end Definitions

section Functionality

/-- Every supported outcome of `circuitPSIFunctionality` yields exact XOR/additive secret shares
of `idealBinTarget` per bin. -/
theorem circuitPSIFunctionality_shares_reconstruct {ID CSeed : Type} (Payload : Type)
    [DecidableEq ID] [AddCommGroup Payload] [Fintype Payload] [Nonempty Payload]
    {p : CuckooParams} (S : CuckooScheme ID CSeed p)
    (senderIn : List (ID × Payload)) (recvIn : List ID)
    {out : MPC.TwoPartyOutcome (Fin p.numBins → Bool × Payload) (Fin p.numBins → Bool × Payload)
      CSeed CSeed}
    (hmem : out ∈ (circuitPSIFunctionality Payload S senderIn recvIn).support) (b : Fin p.numBins) :
    Bool.xor (out.out₀ b).1 (out.out₁ b).1 = (idealBinTarget S out.leak₀ senderIn recvIn b).1 ∧
      (out.out₀ b).2 + (out.out₁ b).2 = (idealBinTarget S out.leak₀ senderIn recvIn b).2 := by
  supp_cases hmem [circuitPSIFunctionality] with ⟨seed, _, out₀, rfl⟩
  refine ⟨?_, add_sub_cancel (out₀ b).2 _⟩
  dsimp only; cases (out₀ b).1 <;> cases (idealBinTarget S seed senderIn recvIn b).1 <;> rfl

/-- Under `recvIn.Nodup` and `recvIn.length ≤ p.numBins`, `idealBinTable` assigns each receiver
item index a unique bin (both on Cuckoo placement success and on fallback). -/
theorem idealBinTable_unique_bin {ID CSeed : Type} {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (seed : CSeed) (recvIn : List ID)
    (hsNodup : recvIn.Nodup) (hsLenBins : recvIn.length ≤ p.numBins) (i : Fin recvIn.length) :
    ∃! b : Fin p.numBins, idealBinTable S seed recvIn b = some i.val := by
  cases hplace : S.cuckooPlace seed recvIn with
  | some table =>
    have hvalidT := S.cuckooPlace_spec seed recvIn table hsNodup hplace
    obtain ⟨b, l, htb⟩ := hvalidT.every_item_placed i
    refine ⟨b, by simp only [idealBinTable, hplace, htb, Option.map_some], fun b' hb' => ?_⟩
    simp only [idealBinTable, hplace] at hb'
    cases htb' : table b' with
    | none => simp only [htb', Option.map_none] at hb'; cases hb'
    | some e' =>
      simp only [htb', Option.map_some, Option.some.injEq] at hb'
      exact hvalidT.unique_bin_per_item b' b e' ⟨i.val, l⟩ htb' htb hb'
  | none =>
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hsLenBins⟩,
      by simp only [idealBinTable, hplace, i.isLt, ↓reduceIte], fun b' hb' => ?_⟩
    simp only [idealBinTable, hplace] at hb'
    split_ifs at hb'
    exact Fin.ext (Option.some.inj hb')

end Functionality

section Helpers

/-- Deterministic evaluation of ideal `F_OPPRF` outputs given programmed sender queries and
independent uniform fallback answers `fresh`. -/
@[expose] def opprfAnsFn {ID F CSeed Tag Payload : Type} [DecidableEq F] [Zero Payload]
    [Sub Payload] {p : CuckooParams} (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F) (seed : CSeed)
    (senderIn : List (ID × Payload)) (recvIn : List ID) (dummies : Fin p.numBins → F)
    (rTag : Fin p.numBins → Tag) (rPay : Fin p.numBins → Payload)
    (fresh : Fin p.numBins → Tag × Payload) : Fin p.numBins → Tag × Payload := fun b =>
  (((opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay).find?
    (fun kv => decide (kv.1 = opprfReceiverQueries S deriveQueryKey seed recvIn dummies b))).map
      Prod.snd).getD (fresh b)

/-- Deterministic receiver output share produced by `idealEqMuxDist` for fixed sender masks
`(rTag, rPay)`, OPPRF answers `opprfAns`, and sender output share `out₀`. -/
@[expose] def eqMuxOut1Fn {Tag Payload : Type} [DecidableEq Tag] [AddCommGroup Payload]
    (p : CuckooParams) (rTag : Fin p.numBins → Tag) (rPay : Fin p.numBins → Payload)
    (opprfAns : Fin p.numBins → Tag × Payload) (out₀ : Fin p.numBins → Bool × Payload) :
    Fin p.numBins → Bool × Payload := fun b =>
  let eq_b := decide ((opprfAns b).1 = rTag b)
  (Bool.xor (out₀ b).1 eq_b, (if eq_b then rPay b + (opprfAns b).2 else 0) - (out₀ b).2)

/-- Deterministic ideal receiver output share produced by `circuitPSIFunctionality` for fixed
shared seed `seed` and sender output share `out₀`. -/
@[expose] def idealOut1Fn {ID CSeed Payload : Type} [DecidableEq ID] [AddCommGroup Payload]
    {p : CuckooParams} (S : CuckooScheme ID CSeed p) (seed : CSeed)
    (senderIn : List (ID × Payload)) (recvIn : List ID)
    (out₀ : Fin p.numBins → Bool × Payload) : Fin p.numBins → Bool × Payload := fun b =>
  let tgt := idealBinTarget S seed senderIn recvIn b
  (Bool.xor (out₀ b).1 tgt.1, tgt.2 - (out₀ b).2)

/-- Union bound `p.numBins / |Tag|` for a fixed tag vector `f` colliding with uniform `rTag` in
at least one bin. -/
theorem prob_tag_hit_le {Tag : Type} [Fintype Tag] [Nonempty Tag]
    (p : CuckooParams) (f : Fin p.numBins → Tag) :
    (PMF.uniformOfFintype (Fin p.numBins → Tag)).toOuterMeasure
        {rTag | ∃ b : Fin p.numBins, f b = rTag b} ≤
      (p.numBins : ℝ≥0∞) / (Fintype.card Tag : ℝ≥0∞) := by
  have hsub : {rTag : Fin p.numBins → Tag | ∃ b : Fin p.numBins, f b = rTag b} ⊆
      {rTag | ∃ b : Fin p.numBins, rTag b ∈ [f b]} := fun _ ⟨b, hb⟩ => ⟨b, by simp [hb]⟩
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono hsub).trans
    ((PMF.toOuterMeasure_uniformOfFintype_pi_exists_mem_le (fun b : Fin p.numBins => [f b])).trans
      ?_)
  simp only [List.length_singleton, Nat.cast_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, le_refl]

/-- Whenever `idealBinTarget` reports a non-match (`false`), its payload coordinate is `0`. -/
theorem idealBinTarget_false_snd {ID CSeed Payload : Type} [DecidableEq ID] [Zero Payload]
    {p : CuckooParams} (S : CuckooScheme ID CSeed p) (seed : CSeed)
    (senderIn : List (ID × Payload)) (recvIn : List ID) (b : Fin p.numBins)
    (hf : (idealBinTarget S seed senderIn recvIn b).1 = false) :
    (idealBinTarget S seed senderIn recvIn b).2 = 0 := by
  unfold idealBinTarget at hf ⊢
  cases ht : idealBinTable S seed recvIn b with
  | none => rfl
  | some idx =>
    simp only [ht] at hf ⊢
    cases hs : recvIn[idx]? with
    | none => rfl
    | some y =>
      simp only [hs] at hf ⊢
      cases hc : senderIn.find? (fun kv => decide (kv.1 = y)) with
      | none => rfl
      | some _ => simp only [hc] at hf; cases hf

/-- Under a valid Cuckoo placement, injective query keys on `senderIn ∪ recvIn`, and empty-bin
dummy disjointness, `opprfAnsFn` returns `(rTag b, payload - rPay b)` on matched bins and `fresh b`
on unmatched bins. -/
theorem opprfAns_eq_of_good {ID F CSeed Tag Payload : Type} [DecidableEq ID] [DecidableEq F]
    [Zero Payload] [Sub Payload] {p : CuckooParams} (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (senderIn : List (ID × Payload)) (recvIn : List ID)
    (hsNodup : recvIn.Nodup) (seed : CSeed)
    (table : Fin p.numBins → Option (BinEntry p.numHashes))
    (hPlace : S.cuckooPlace seed recvIn = some table)
    (hInj : Set.InjOn (Function.uncurry (deriveQueryKey seed))
      (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn}))
    (dummies : Fin p.numBins → F)
    (hDum : DummiesDisjointFrom table dummies
      (simpleHashSender (S.hashBin seed) (deriveQueryKey seed) (senderIn.map Prod.fst)))
    (rTag : Fin p.numBins → Tag) (rPay : Fin p.numBins → Payload)
    (fresh : Fin p.numBins → Tag × Payload) (b : Fin p.numBins) :
    opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies rTag rPay fresh b =
      if (idealBinTarget S seed senderIn recvIn b).1 then
        (rTag b, (idealBinTarget S seed senderIn recvIn b).2 - rPay b)
      else fresh b := by
  have htValid := S.cuckooPlace_spec seed recvIn table hsNodup hPlace
  have hq : opprfReceiverQueries S deriveQueryKey seed recvIn dummies b =
      receiverQueryKeys (deriveQueryKey seed) recvIn table dummies b := by
    simp only [opprfReceiverQueries, hPlace]
  unfold opprfAnsFn
  rw [show (opprfSenderQueries S deriveQueryKey seed senderIn rTag rPay).find?
      (fun kv => decide (kv.1 = opprfReceiverQueries S deriveQueryKey seed recvIn dummies b)) =
      ((simpleHashSender (S.hashBin seed) (deriveQueryKey seed) (senderIn.map Prod.fst)).find?
        (fun pt => decide (pt.queryKey =
          receiverQueryKeys (deriveQueryKey seed) recvIn table dummies b))).map
        fun pt => (pt.queryKey,
          (rTag pt.bin, (senderIn[pt.itemIndex]?.map Prod.snd |>.getD 0) - rPay pt.bin)) by
    simp only [opprfSenderQueries, hq, List.find?_map, Function.comp_def]]
  cases hf : (simpleHashSender (S.hashBin seed) (deriveQueryKey seed)
      (senderIn.map Prod.fst)).find?
      (fun pt => decide (pt.queryKey =
        receiverQueryKeys (deriveQueryKey seed) recvIn table dummies b)) with
  | some pt =>
    obtain ⟨e, y, htb, hsIdx, hcIdx, hbin, _, hmin⟩ := find_senderPoint_some (S.hashBin seed)
      (deriveQueryKey seed) (senderIn.map Prod.fst) recvIn table dummies htValid hInj hDum b hf
    have hlt : pt.itemIndex < senderIn.length := by
      simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp hcIdx).1
    have hy : senderIn[pt.itemIndex].1 = y := by
      simpa only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
        Option.some.injEq] using hcIdx
    have hfindC : senderIn.find? (fun kv => decide (kv.1 = y)) = some senderIn[pt.itemIndex] := by
      refine List.find?_eq_some_iff_getElem.mpr ⟨decide_eq_true hy, pt.itemIndex, hlt, rfl, ?_⟩
      intro j hj
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hEq
      exact hmin j hj (by
        rw [List.getElem?_map, List.getElem?_eq_getElem (lt_trans hj hlt), Option.map_some, hEq])
    rw [show idealBinTarget S seed senderIn recvIn b = (true, senderIn[pt.itemIndex].2) by
      simp only [idealBinTarget, idealBinTable, hPlace, htb, Option.map_some, hsIdx, hfindC]]
    simp only [Option.map_some, Option.getD_some, ↓reduceIte, hbin,
      List.getElem?_eq_getElem hlt]
  | none =>
    have hnone := find_senderPoint_none (S.hashBin seed) (deriveQueryKey seed)
      (senderIn.map Prod.fst) recvIn table dummies b hf
    have htgtF : (idealBinTarget S seed senderIn recvIn b).1 = false := by
      simp only [idealBinTarget, idealBinTable, hPlace]
      cases htb : table b with
      | none => simp only [Option.map_none]
      | some e =>
        have hidx := htValid.index_lt b e htb
        have hsIdx : recvIn[e.itemIndex]? = some (recvIn[e.itemIndex]'hidx) :=
          List.getElem?_eq_getElem hidx
        simp only [Option.map_some, hsIdx]
        cases hcFind : senderIn.find? (fun kv => decide (kv.1 = recvIn[e.itemIndex]'hidx)) with
        | none => rfl
        | some kv =>
          exfalso
          have hdec : kv.1 = recvIn[e.itemIndex]'hidx := of_decide_eq_true (List.find?_some
            (p := fun kv : ID × Payload => decide (kv.1 = recvIn[e.itemIndex]'hidx)) hcFind)
          exact hnone ⟨e, recvIn[e.itemIndex]'hidx, htb, hsIdx,
            List.mem_map.mpr ⟨kv, List.mem_of_find?_eq_some hcFind, hdec⟩⟩
    simp only [Option.map_none, Option.getD_none, htgtF, Bool.false_eq_true, ↓reduceIte]

private noncomputable def seedDummiesBind (F : Type) {ID CSeed β : Type} [Fintype F] [Nonempty F]
    {p : CuckooParams} (S : CuckooScheme ID CSeed p)
    (k : CSeed → (Fin p.numBins → F) → PMF β) : PMF β :=
  S.seedDist.bind fun seed => (PMF.uniformOfFintype (Fin p.numBins → F)).bind fun dummies =>
    k seed dummies

private theorem peel_seed_dummies_closeTo {ID F CSeed Payload β : Type} [Fintype F] [Nonempty F]
    {p : CuckooParams} (S : CuckooScheme ID CSeed p)
    (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (senderIn : List (ID × Payload)) (recvIn : List ID)
    (hsNodup : recvIn.Nodup) (hsLen : recvIn.length ≤ S.maxItems) {keyCollErr ε : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr)
    (f g : CSeed → (Fin p.numBins → F) → PMF β)
    (hgood : ∀ seed table, S.cuckooPlace seed recvIn = some table →
      Set.InjOn (Function.uncurry (deriveQueryKey seed))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn}) →
      ∀ dummies, DummiesDisjointFrom table dummies
        (simpleHashSender (S.hashBin seed) (deriveQueryKey seed) (senderIn.map Prod.fst)) →
      CloseTo (f seed dummies) (g seed dummies) ε) :
    CloseTo (seedDummiesBind F S f) (seedDummiesBind F S g)
      (S.failBound + keyCollErr +
        (((p.numBins * (senderIn.length * p.numHashes) : ℕ) : ℝ≥0∞) /
          (Fintype.card F : ℝ≥0∞)) + ε) := by
  unfold seedDummiesBind
  let badSeed : Set CSeed :=
    {s | S.cuckooPlace s recvIn = none} ∪
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})}
  have hbadSeed : S.seedDist.toOuterMeasure badSeed ≤ S.failBound + keyCollErr :=
    (MeasureTheory.measure_union_le _ _).trans
      (add_le_add (S.cuckooPlace_fail_le recvIn hsNodup hsLen) hColl)
  let errInner : ℝ≥0∞ :=
    (((p.numBins * (senderIn.length * p.numHashes) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) + ε
  refine (CloseTo.bind_of_bad S.seedDist badSeed (δ := errInner) fun seed _ hseed => ?_).mono ?_
  · obtain ⟨table, hPlace⟩ := Option.ne_none_iff_exists'.mp fun h => hseed (Or.inl h)
    have hInj : Set.InjOn (Function.uncurry (deriveQueryKey seed))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn}) :=
      not_not.mp fun h => hseed (Or.inr h)
    let pts := simpleHashSender (S.hashBin seed) (deriveQueryKey seed) (senderIn.map Prod.fst)
    refine (CloseTo.bind_of_bad (PMF.uniformOfFintype (Fin p.numBins → F))
      {d | ¬ DummiesDisjointFrom table d pts} (δ := ε) fun dummies _ hdum =>
      hgood seed table hPlace hInj dummies (not_not.mp hdum)).mono ?_
    refine add_le_add ?_ le_rfl
    simpa only [pts, simpleHashSender_length, List.length_map] using
      toOuterMeasure_not_dummiesDisjointFrom_le (F := F) table pts
  · dsimp only [errInner]
    rw [add_assoc (S.failBound + keyCollErr)]
    exact add_le_add hbadSeed le_rfl

private def receiverSwapEquiv {Tag Payload : Type} [AddCommGroup Payload]
    (p : CuckooParams) (tgt : Fin p.numBins → Bool × Payload) :
    Equiv.Perm ((Fin p.numBins → Tag) × (Fin p.numBins → Payload) ×
      (Fin p.numBins → Tag × Payload)) where
  toFun := fun (rTag, rPay, opprf) =>
    (fun b => if (tgt b).1 then (opprf b).1 else rTag b,
     fun b => if (tgt b).1 then (tgt b).2 - (opprf b).2 else rPay b,
     fun b => if (tgt b).1 then (rTag b, rPay b) else opprf b)
  invFun := fun (rTag, rPay, fresh) =>
    (fun b => if (tgt b).1 then (fresh b).1 else rTag b,
     fun b => if (tgt b).1 then (fresh b).2 else rPay b,
     fun b => if (tgt b).1 then (rTag b, (tgt b).2 - rPay b) else fresh b)
  left_inv := by
    rintro ⟨rTag, rPay, opprf⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext b; cases h : (tgt b).1 <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
    · funext b; cases h : (tgt b).1 <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
    · funext b; cases h : (tgt b).1 <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
  right_inv := by
    rintro ⟨rTag, rPay, fresh⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext b; cases h : (tgt b).1 <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
    · funext b; cases h : (tgt b).1 <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
    · funext b; cases h : (tgt b).1 <;> simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem receiverSwap_good_eq {ID F CSeed Tag Payload : Type} [DecidableEq ID]
    [DecidableEq F] [DecidableEq Tag] [AddCommGroup Payload] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (senderIn : List (ID × Payload)) (recvIn : List ID)
    (hsNodup : recvIn.Nodup) (seed : CSeed)
    (table : Fin p.numBins → Option (BinEntry p.numHashes))
    (hPlace : S.cuckooPlace seed recvIn = some table)
    (hInj : Set.InjOn (Function.uncurry (deriveQueryKey seed))
      (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn}))
    (dummies : Fin p.numBins → F)
    (hDum : DummiesDisjointFrom table dummies
      (simpleHashSender (S.hashBin seed) (deriveQueryKey seed) (senderIn.map Prod.fst)))
    (out₀ : Fin p.numBins → Bool × Payload) (rTag' : Fin p.numBins → Tag)
    (rPay' : Fin p.numBins → Payload) (opprf' : Fin p.numBins → Tag × Payload)
    (hNoHit : ∀ b, (opprf' b).1 ≠ rTag' b) :
    let triple := receiverSwapEquiv p (idealBinTarget S seed senderIn recvIn) (rTag', rPay', opprf')
    opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies triple.1 triple.2.1 triple.2.2 =
      opprf' ∧
    eqMuxOut1Fn p triple.1 triple.2.1
      (opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies triple.1 triple.2.1 triple.2.2)
      out₀ = idealOut1Fn S seed senderIn recvIn out₀ := by
  intro triple
  have hop : opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies
      triple.1 triple.2.1 triple.2.2 = opprf' := by
    funext b
    rw [opprfAns_eq_of_good S deriveQueryKey senderIn recvIn hsNodup seed table hPlace hInj
      dummies hDum]
    simp only [triple, receiverSwapEquiv, Equiv.coe_fn_mk]
    cases (idealBinTarget S seed senderIn recvIn b).1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, sub_sub_cancel, Prod.mk.eta]
  refine ⟨hop, ?_⟩
  rw [hop]; funext b; unfold eqMuxOut1Fn idealOut1Fn
  simp only [triple, receiverSwapEquiv, Equiv.coe_fn_mk]
  cases h : (idealBinTarget S seed senderIn recvIn b).1
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false (hNoHit b), Bool.xor_false,
      idealBinTarget_false_snd S seed senderIn recvIn b h]
  · simp only [↓reduceIte, decide_true, sub_add_cancel]

end Helpers

section SecurityAndCorrectness

/-- **Semi-honest sender (party 0) privacy** of `(F_OPPRF, F_EQ)`-hybrid Circuit-PSI:
`(senderView, (out₀, out₁))` in `circuitPSIHybridExec` is within `circuitPSIHybridBound` of the
ideal functionality `circuitPSIFunctionality` composed with `circuitPSISenderSim`. -/
theorem circuitPSIHybrid_sender_closeTo_sim {ID F CSeed Tag Payload : Type} [DecidableEq ID]
    [DecidableEq F] [Fintype F] [Nonempty F] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Payload] [Fintype Payload] [Nonempty Payload] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (senderIn : List (ID × Payload)) (recvIn : List ID)
    (hsNodup : recvIn.Nodup) (hsLen : recvIn.length ≤ S.maxItems)
    {keyCollErr : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr) :
    CloseTo
      ((circuitPSIHybridExec (Tag := Tag) (Payload := Payload) S deriveQueryKey senderIn recvIn).map
        fun e => (e.senderView, (e.out₀, e.out₁)))
      ((circuitPSIFunctionality Payload S senderIn recvIn).bind fun o =>
        (circuitPSISenderSim p senderIn o.out₀ o.leak₀).map fun v => (v, (o.out₀, o.out₁)))
      (circuitPSIHybridBound F Tag S keyCollErr senderIn.length) := by
  have hreal :
      ((circuitPSIHybridExec (Tag := Tag) (Payload := Payload) S deriveQueryKey senderIn recvIn).map
        fun e => (e.senderView, (e.out₀, e.out₁))) =
      seedDummiesBind F S fun seed dummies =>
      (PMF.uniformOfFintype (Fin p.numBins → Bool × Payload)).bind fun out₀ =>
      (PMF.uniformOfFintype (Fin p.numBins → Tag × Payload)).bind fun fresh =>
      (PMF.uniformOfFintype (Fin p.numBins → Payload)).bind fun rPay =>
      (PMF.uniformOfFintype (Fin p.numBins → Tag)).map fun rTag =>
        (⟨senderIn, seed, rTag, rPay, out₀⟩,
          (out₀, eqMuxOut1Fn p rTag rPay
            (opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies rTag rPay fresh) out₀)) := by
    simp only [circuitPSIHybridExec, idealOpprfDist, idealEqMuxDist, seedDummiesBind]
    pmf_swap
  have hideal :
      ((circuitPSIFunctionality Payload S senderIn recvIn).bind fun o =>
        (circuitPSISenderSim p senderIn o.out₀ o.leak₀).map fun v => (v, (o.out₀, o.out₁))) =
      seedDummiesBind F S fun seed _ =>
      (PMF.uniformOfFintype (Fin p.numBins → Bool × Payload)).bind fun out₀ =>
      (PMF.uniformOfFintype (Fin p.numBins → Tag × Payload)).bind fun _ =>
      (PMF.uniformOfFintype (Fin p.numBins → Payload)).bind fun rPay =>
      (PMF.uniformOfFintype (Fin p.numBins → Tag)).map fun rTag =>
        (⟨senderIn, seed, rTag, rPay, out₀⟩, (out₀, idealOut1Fn S seed senderIn recvIn out₀)) := by
    simp only [circuitPSIFunctionality, circuitPSISenderSim, seedDummiesBind]
    pmf_swap
  rw [hreal, hideal, circuitPSIHybridBound]
  refine peel_seed_dummies_closeTo S deriveQueryKey senderIn recvIn hsNodup hsLen hColl _ _
    fun seed table hPlace hInj dummies hDum => ?_
  peel_binds out₀ fresh rPay
  let badTag : Set (Fin p.numBins → Tag) := {rTag | ∃ b : Fin p.numBins, (fresh b).1 = rTag b}
  have hcb := CloseTo.bind_of_bad (PMF.uniformOfFintype (Fin p.numBins → Tag)) badTag
    (f := fun rTag => PMF.pure (CircuitPSISenderView.mk senderIn seed rTag rPay out₀,
      (out₀, eqMuxOut1Fn p rTag rPay
        (opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies rTag rPay fresh) out₀)))
    (g := fun rTag => PMF.pure (CircuitPSISenderView.mk senderIn seed rTag rPay out₀,
      (out₀, idealOut1Fn S seed senderIn recvIn out₀)))
    (δ := 0) fun rTag _ hrTag => by
      have hNoHit : ∀ b, (fresh b).1 ≠ rTag b := fun b heq => hrTag ⟨b, heq⟩
      have hout : eqMuxOut1Fn p rTag rPay
          (opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies rTag rPay fresh) out₀ =
          idealOut1Fn S seed senderIn recvIn out₀ := by
        funext b
        unfold eqMuxOut1Fn idealOut1Fn
        rw [opprfAns_eq_of_good S deriveQueryKey senderIn recvIn hsNodup seed table hPlace hInj
          dummies hDum]
        cases htgt : (idealBinTarget S seed senderIn recvIn b).1
        · simp only [htgt, Bool.false_eq_true, ↓reduceIte, decide_eq_false (hNoHit b),
            Bool.xor_false, idealBinTarget_false_snd S seed senderIn recvIn b htgt]
        · simp only [htgt, ↓reduceIte, decide_true, add_sub_cancel]
      rw [hout]
      exact CloseTo.refl _
  rw [add_zero] at hcb
  simpa only [PMF.map, Function.comp_def] using hcb.mono (prob_tag_hit_le p fun b => (fresh b).1)

/-- **Statistical joint outcome correctness** of `(F_OPPRF, F_EQ)`-hybrid Circuit-PSI: the joint
outcome `⟨out₀, out₁, senderView.seed, receiverView.seed⟩` of `circuitPSIHybridExec` is within
`circuitPSIHybridBound` of `circuitPSIFunctionality`. -/
theorem circuitPSIHybrid_correct_closeTo {ID F CSeed Tag Payload : Type} [DecidableEq ID]
    [DecidableEq F] [Fintype F] [Nonempty F] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Payload] [Fintype Payload] [Nonempty Payload] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (senderIn : List (ID × Payload)) (recvIn : List ID)
    (hsNodup : recvIn.Nodup) (hsLen : recvIn.length ≤ S.maxItems)
    {keyCollErr : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr) :
    CloseTo
      ((circuitPSIHybridExec (Tag := Tag) (Payload := Payload) S deriveQueryKey senderIn recvIn).map
        fun e => MPC.TwoPartyOutcome.mk e.out₀ e.out₁ e.senderView.seed e.receiverView.seed)
      (circuitPSIFunctionality Payload S senderIn recvIn)
      (circuitPSIHybridBound F Tag S keyCollErr senderIn.length) := by
  have hc := (circuitPSIHybrid_sender_closeTo_sim (Tag := Tag) (Payload := Payload) S
    deriveQueryKey senderIn recvIn hsNodup hsLen hColl).map
    fun x => MPC.TwoPartyOutcome.mk x.2.1 x.2.2 x.1.seed x.1.seed
  have hreal :
      ((circuitPSIHybridExec (Tag := Tag) (Payload := Payload) S deriveQueryKey senderIn recvIn).map
        fun e => (e.senderView, (e.out₀, e.out₁))).map
        (fun x => MPC.TwoPartyOutcome.mk x.2.1 x.2.2 x.1.seed x.1.seed) =
      (circuitPSIHybridExec (Tag := Tag) (Payload := Payload) S deriveQueryKey senderIn recvIn).map
        fun e => MPC.TwoPartyOutcome.mk e.out₀ e.out₁ e.senderView.seed e.receiverView.seed := by
    simp only [circuitPSIHybridExec, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  have hideal :
      ((circuitPSIFunctionality Payload S senderIn recvIn).bind fun o =>
        (circuitPSISenderSim (Tag := Tag) p senderIn o.out₀ o.leak₀).map fun v =>
          (v, (o.out₀, o.out₁))).map
        (fun x => MPC.TwoPartyOutcome.mk x.2.1 x.2.2 x.1.seed x.1.seed) =
      circuitPSIFunctionality Payload S senderIn recvIn := by
    simp only [circuitPSIFunctionality, circuitPSISenderSim, PMF.map, Function.comp_def,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
  simpa only [hreal, hideal] using hc

/-- Pointwise receiver-view simulation step on fixed good `(seed, dummies)`: within
`p.numBins / |Tag|`, the `(F_OPPRF, F_EQ)`-hybrid receiver view and joint outputs match uniform
`opprfAns` paired with `idealOut1Fn`. -/
theorem receiverJoint_good_closeTo {ID F CSeed Tag Payload : Type} [DecidableEq ID]
    [DecidableEq F] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Payload] [Fintype Payload] [Nonempty Payload] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (senderIn : List (ID × Payload)) (recvIn : List ID)
    (hsNodup : recvIn.Nodup) (seed : CSeed)
    (table : Fin p.numBins → Option (BinEntry p.numHashes))
    (hPlace : S.cuckooPlace seed recvIn = some table)
    (hInj : Set.InjOn (Function.uncurry (deriveQueryKey seed))
      (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn}))
    (dummies : Fin p.numBins → F)
    (hDum : DummiesDisjointFrom table dummies
      (simpleHashSender (S.hashBin seed) (deriveQueryKey seed) (senderIn.map Prod.fst))) :
    CloseTo
      ((PMF.uniformOfFintype (Fin p.numBins → Bool × Payload)).bind fun out₀ =>
        (PMF.uniformOfFintype ((Fin p.numBins → Tag) × (Fin p.numBins → Payload) ×
          (Fin p.numBins → Tag × Payload))).map fun mp =>
          let (rTag, rPay, fresh) := mp
          let opprfAns := opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies rTag rPay fresh
          let out₁ := eqMuxOut1Fn p rTag rPay opprfAns out₀
          (CircuitPSIReceiverView.mk recvIn seed dummies opprfAns out₁, (out₀, out₁)))
      ((PMF.uniformOfFintype (Fin p.numBins → Bool × Payload)).bind fun out₀ =>
        (PMF.uniformOfFintype ((Fin p.numBins → Tag) × (Fin p.numBins → Payload) ×
          (Fin p.numBins → Tag × Payload))).map fun mp =>
          let (_, _, opprfAns) := mp
          let out₁ := idealOut1Fn S seed senderIn recvIn out₀
          (CircuitPSIReceiverView.mk recvIn seed dummies opprfAns out₁, (out₀, out₁)))
      ((p.numBins : ℝ≥0∞) / (Fintype.card Tag : ℝ≥0∞)) := by
  let e := receiverSwapEquiv (Tag := Tag) p (idealBinTarget S seed senderIn recvIn)
  peel_binds out₀
  let fReal : (Fin p.numBins → Tag) × (Fin p.numBins → Payload) ×
      (Fin p.numBins → Tag × Payload) → _ := fun mp =>
    let (rTag, rPay, fresh) := mp
    let opprfAns := opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies rTag rPay fresh
    let out₁ := eqMuxOut1Fn p rTag rPay opprfAns out₀
    (CircuitPSIReceiverView.mk recvIn seed dummies opprfAns out₁, (out₀, out₁))
  have hperm : (PMF.uniformOfFintype _).map fReal = (PMF.uniformOfFintype _).map (fReal ∘ e) := by
    relabel_uniform e with mp
  have hunpack : ∀ {α : Type} (f : (Fin p.numBins → Tag) × (Fin p.numBins → Payload) ×
      (Fin p.numBins → Tag × Payload) → α), (PMF.uniformOfFintype _).map f =
        (PMF.uniformOfFintype (Fin p.numBins → Tag × Payload)).bind fun opprf' =>
        (PMF.uniformOfFintype (Fin p.numBins → Payload)).bind fun rPay' =>
        (PMF.uniformOfFintype (Fin p.numBins → Tag)).map fun rTag' => f (rTag', rPay', opprf') :=
    fun f => by rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]; pmf_swap
  change CloseTo ((PMF.uniformOfFintype _).map fReal) _ _
  rw [hperm, hunpack, hunpack]
  peel_binds opprf' rPay'
  let badTag : Set (Fin p.numBins → Tag) := {rTag' | ∃ b : Fin p.numBins, (opprf' b).1 = rTag' b}
  have hcb := CloseTo.bind_of_bad (PMF.uniformOfFintype (Fin p.numBins → Tag)) badTag
    (f := fun rTag' => PMF.pure (fReal (e (rTag', rPay', opprf'))))
    (g := fun _ => PMF.pure (CircuitPSIReceiverView.mk recvIn seed dummies opprf'
      (idealOut1Fn S seed senderIn recvIn out₀), (out₀, idealOut1Fn S seed senderIn recvIn out₀)))
    (δ := 0) fun rTag' _ hrTag => by
      obtain ⟨hop, ho1⟩ := receiverSwap_good_eq S deriveQueryKey senderIn recvIn hsNodup seed table
        hPlace hInj dummies hDum out₀ rTag' rPay' opprf' (fun b heq => hrTag ⟨b, heq⟩)
      dsimp only [fReal] at hop ho1 ⊢
      rw [ho1, hop]
      exact CloseTo.refl _
  rw [add_zero] at hcb
  simpa only [PMF.map, Function.comp_def] using hcb.mono (prob_tag_hit_le p fun b => (opprf' b).1)

/-- **Semi-honest receiver (party 1) privacy** of `(F_OPPRF, F_EQ)`-hybrid Circuit-PSI:
`(receiverView, (out₀, out₁))` in `circuitPSIHybridExec` is within `circuitPSIHybridBound` of the
ideal functionality `circuitPSIFunctionality` composed with `circuitPSIReceiverSim`. -/
theorem circuitPSIHybrid_receiver_closeTo_sim {ID F CSeed Tag Payload : Type} [DecidableEq ID]
    [DecidableEq F] [Fintype F] [Nonempty F] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Payload] [Fintype Payload] [Nonempty Payload] {p : CuckooParams}
    (S : CuckooScheme ID CSeed p) (deriveQueryKey : CSeed → Fin p.numHashes → ID → F)
    (senderIn : List (ID × Payload)) (recvIn : List ID)
    (hsNodup : recvIn.Nodup) (hsLen : recvIn.length ≤ S.maxItems)
    {keyCollErr : ℝ≥0∞}
    (hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤ keyCollErr) :
    CloseTo
      ((circuitPSIHybridExec (Tag := Tag) (Payload := Payload) S deriveQueryKey senderIn recvIn).map
        fun e => (e.receiverView, (e.out₀, e.out₁)))
      ((circuitPSIFunctionality Payload S senderIn recvIn).bind fun o =>
        (circuitPSIReceiverSim p recvIn o.out₁ o.leak₁).map fun v => (v, (o.out₀, o.out₁)))
      (circuitPSIHybridBound F Tag S keyCollErr senderIn.length) := by
  have hreal :
      ((circuitPSIHybridExec (Tag := Tag) (Payload := Payload) S deriveQueryKey senderIn recvIn).map
        fun e => (e.receiverView, (e.out₀, e.out₁))) =
      seedDummiesBind F S fun seed dummies =>
      (PMF.uniformOfFintype (Fin p.numBins → Bool × Payload)).bind fun out₀ =>
      (PMF.uniformOfFintype ((Fin p.numBins → Tag) × (Fin p.numBins → Payload) ×
        (Fin p.numBins → Tag × Payload))).map fun mp =>
        let (rTag, rPay, fresh) := mp
        let opprfAns := opprfAnsFn S deriveQueryKey seed senderIn recvIn dummies rTag rPay fresh
        let out₁ := eqMuxOut1Fn p rTag rPay opprfAns out₀
        (CircuitPSIReceiverView.mk recvIn seed dummies opprfAns out₁, (out₀, out₁)) := by
    simp only [circuitPSIHybridExec, idealOpprfDist, idealEqMuxDist,
      seedDummiesBind, ← PMF.uniformOfFintype_prod]
    pmf_swap
  have hideal :
      ((circuitPSIFunctionality Payload S senderIn recvIn).bind fun o =>
        (circuitPSIReceiverSim (F := F) (Tag := Tag) p recvIn o.out₁ o.leak₁).map fun v =>
          (v, (o.out₀, o.out₁))) =
      seedDummiesBind F S fun seed dummies =>
      (PMF.uniformOfFintype (Fin p.numBins → Bool × Payload)).bind fun out₀ =>
      (PMF.uniformOfFintype ((Fin p.numBins → Tag) × (Fin p.numBins → Payload) ×
        (Fin p.numBins → Tag × Payload))).map fun mp =>
        let (_, _, opprfAns) := mp
        let out₁ := idealOut1Fn S seed senderIn recvIn out₀
        (CircuitPSIReceiverView.mk recvIn seed dummies opprfAns out₁, (out₀, out₁)) := by
    simp only [circuitPSIFunctionality, circuitPSIReceiverSim, seedDummiesBind,
      ← PMF.uniformOfFintype_prod]
    pmf_swap
  rw [hreal, hideal, circuitPSIHybridBound]
  exact peel_seed_dummies_closeTo S deriveQueryKey senderIn recvIn hsNodup hsLen hColl _ _
    fun seed table hPlace hInj dummies hDum =>
      receiverJoint_good_closeTo S deriveQueryKey senderIn recvIn hsNodup seed table hPlace hInj
        dummies hDum

end SecurityAndCorrectness

section Witness

/-- Concrete witness instantiating `CuckooScheme.ofCuckooHashPair` with `2` hashes, `4` bins,
`ZMod 101` query keys and equality tags, `ZMod 17` payloads, `senderIn = [(0, 5)]`, and
`recvIn = [0, 1]`: verifies sender privacy, correctness, receiver privacy, and `< 1` total
statistical distance (`1 / 2 + 27 / 101 < 1`). -/
private example :
    let seedDist := PMF.uniformOfFintype (Fin 2 × Fin 3 → ZMod 101)
    let h₁ : (Fin 2 × Fin 3 → ZMod 101) → Fin 3 → Fin 2 :=
      fun _ x => ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
    let h₂ : (Fin 2 × Fin 3 → ZMod 101) → Fin 3 → Fin 2 :=
      fun _ x => ⟨(x.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
    let S := CuckooScheme.ofCuckooHashPair
      (isCuckooHashPair_le_two seedDist h₁ h₂ le_rfl Nat.zero_lt_one)
    let derive : (Fin 2 × Fin 3 → ZMod 101) → Fin 2 → Fin 3 → ZMod 101 := fun f l x => f (l, x)
    let senderIn : List (Fin 3 × ZMod 17) := [(0, 5)]
    let recvIn : List (Fin 3) := [0, 1]
    let ε := circuitPSIHybridBound (ZMod 101) (ZMod 101) S
      ((Nat.choose (2 * (senderIn.length + recvIn.length)) 2 : ℕ) * (101 : ℝ≥0∞)⁻¹)
      senderIn.length
    ε < 1 ∧
      CloseTo
        ((circuitPSIHybridExec (Tag := ZMod 101) (Payload := ZMod 17) S derive senderIn recvIn).map
          fun e => (e.senderView, (e.out₀, e.out₁)))
        ((circuitPSIFunctionality (ZMod 17) S senderIn recvIn).bind fun o =>
          (circuitPSISenderSim ⟨2, 2 + 2⟩ senderIn o.out₀ o.leak₀).map fun v =>
            (v, (o.out₀, o.out₁))) ε ∧
      CloseTo
        ((circuitPSIHybridExec (Tag := ZMod 101) (Payload := ZMod 17) S derive senderIn recvIn).map
          fun e => MPC.TwoPartyOutcome.mk e.out₀ e.out₁ e.senderView.seed e.receiverView.seed)
        (circuitPSIFunctionality (ZMod 17) S senderIn recvIn) ε ∧
      CloseTo
        ((circuitPSIHybridExec (Tag := ZMod 101) (Payload := ZMod 17) S derive senderIn recvIn).map
          fun e => (e.receiverView, (e.out₀, e.out₁)))
        ((circuitPSIFunctionality (ZMod 17) S senderIn recvIn).bind fun o =>
          (circuitPSIReceiverSim ⟨2, 2 + 2⟩ recvIn o.out₁ o.leak₁).map fun v =>
            (v, (o.out₀, o.out₁))) ε := by
  intro seedDist h₁ h₂ S derive senderIn recvIn ε
  have hUniv : IsUniversalHash S.seedDist (fun s => Function.uncurry (derive s))
      (Fintype.card (ZMod 101) : ℝ≥0∞)⁻¹ := by
    rw [CuckooScheme.ofCuckooHashPair_seedDist]
    have hfun : (fun s => Function.uncurry (derive s)) = id := by funext s ⟨l, x⟩; rfl
    rw [hfun]
    exact (isDeltaUniversalHash_uniformOfFintype
      (X := Fin 2 × Fin 3) (G := ZMod 101)).isUniversalHash
  have hColl : S.seedDist.toOuterMeasure
      {s | ¬ Set.InjOn (Function.uncurry (derive s))
        (Set.univ ×ˢ {x | x ∈ senderIn.map Prod.fst ∨ x ∈ recvIn})} ≤
      ((Nat.choose (2 * (senderIn.length + recvIn.length)) 2 : ℕ) : ℝ≥0∞) * (101 : ℝ≥0∞)⁻¹ := by
    simpa only [List.length_map, ZMod.card, Nat.cast_ofNat] using
      toOuterMeasure_not_queryKeyInjOn_le (p := ⟨2, 2 + 2⟩) hUniv (senderIn.map Prod.fst) recvIn
  have hlt : ε < 1 := by
    simp only [ε, circuitPSIHybridBound, S, CuckooScheme.ofCuckooHashPair_failBound, senderIn,
      recvIn, List.length_cons, List.length_nil, ZMod.card]
    have h0 : Nat.choose (2 * (0 + 1 + (0 + 1 + 1))) 2 = 15 := by decide
    have h1 : (2 + 2) * ((0 + 1) * 2) = 8 := by decide
    have h2 : (2 + 2 : ℕ) = 4 := by decide
    rw [h0, h1, h2]
    have hnn : (((2 : ℝ≥0)⁻¹ + 15 * 101⁻¹ + 8 * 101⁻¹ + 4 * 101⁻¹ : ℝ≥0) : ℝ≥0∞) < 1 := by
      exact_mod_cast (by norm_num : (2 : ℝ≥0)⁻¹ + 15 * 101⁻¹ + 8 * 101⁻¹ + 4 * 101⁻¹ < 1)
    have h2ne : (2 : ℝ≥0) ≠ 0 := by norm_num
    have h101ne : (101 : ℝ≥0) ≠ 0 := by norm_num
    simpa only [one_div, div_eq_mul_inv, one_mul, ENNReal.coe_add, ENNReal.coe_mul,
      ENNReal.coe_inv h2ne, ENNReal.coe_inv h101ne, ENNReal.coe_ofNat, Nat.cast_ofNat] using hnn
  have hlen : recvIn.length ≤ S.maxItems := by
    rw [CuckooScheme.ofCuckooHashPair_maxItems]; decide
  exact ⟨hlt,
    circuitPSIHybrid_sender_closeTo_sim S derive senderIn recvIn (by decide) hlen hColl,
    circuitPSIHybrid_correct_closeTo S derive senderIn recvIn (by decide) hlen hColl,
    circuitPSIHybrid_receiver_closeTo_sim S derive senderIn recvIn (by decide) hlen hColl⟩

end Witness

end Cslib.Crypto.Protocols.CircuitPSI
