/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Scheme
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Adaptive ROM unforgeability game and collision-free hop for BFKW09 signatures

Defines the adaptive random-oracle unforgeability experiment (`lhsUnforgeabilityGame`,
`LHSSecure`) for the word-level BFKW09 `NCS_1` linearly homomorphic signature scheme
(`Scheme.lean`) over a `DecodablePairingGroupFamily`, together with:

1. **Hop 1 (`advantage_lhsUnforgeabilityDescGame_uniform_le`):** replacing finite-precision
   key-generation exponent sampling by exact uniform `ZMod q` draws with statistical loss
   `(1 + d) / 2 ^ n`.
2. **Hop 2 (`succProbability_lhsRealBody_le_clean`):** replacing `lhsRealOracle` by the
   collision-aborting oracle `lhsNoCollOracle` via `ProbOracleComp.IdenticalUntilBad` and the
   birthday bound `2 * Q.choose 2 / 2 ^ idLen`.
3. **Real-game invariants (`LHSRealHashInv`, `LHSRealSignedEntryInv`, `LHSRealInv`):**
   structural invariants preserved by `lhsNoCollOracle`, together with batch tag-filling
   characterizations (`lhsRealFillTags_fresh_eq`) used by the simulator coupling.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.LHSAdversary`: word-level adaptive ROM adversary.
* `Cslib.Crypto.LinearHomomorphicSig.LHSRealHashEntry`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSRealState`: real-game lazy ROM and signing state.
* `Cslib.Crypto.LinearHomomorphicSig.lhsRealOracle`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsNoCollOracle`: real and collision-aborting oracle handlers.
* `Cslib.Crypto.LinearHomomorphicSig.lhsIsForgery`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsUnforgeabilityGame`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSSecure`: winning predicate, adaptive ROM game, and
  asymptotic security definition.
* `Cslib.Crypto.LinearHomomorphicSig.LHSRealHashInv`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSRealSignedEntryInv`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSRealInv`: real-game oracle invariants.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.advantage_lhsUnforgeabilityDescGame_uniform_le`: Hop 1
  distance from word-level key generation to exact uniform exponents.
* `Cslib.Crypto.LinearHomomorphicSig.succProbability_lhsRealBody_le_clean`: Hop 2 collision-free
  reduction with birthday-collision loss.
* `Cslib.Crypto.LinearHomomorphicSig.lhsNoCollOracle_preserves_inv`: invariant preservation for
  `lhsNoCollOracle`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsRealFillTags_fresh_eq`: exact batch distribution for
  filling fresh tag indices.

## Implementation notes

The per-description experiment body is factored as `lhsUnforgeabilityDescGame` so that
`lhsUnforgeabilityGame` is definitionally `(setup n).bind (lhsUnforgeabilityDescGame ...)` while
game-hop lemmas state fixed-description bounds cleanly without repeated `let`-bindings.
Oracle-state invariants are packaged as `Prop`-valued `structure`s (`LHSRealHashInv`,
`LHSRealSignedEntryInv`, `LHSRealInv`, `LHSRealFillResult`) with named fields so downstream
coupling and extraction proofs avoid tuple projection chains.

## References

* D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*, PKC 2009, Sections 2 and 4.1 (`NCS_1`, Theorem 1).
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Probability OracleComp Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Adaptive ROM unforgeability game and security definition -/

/-- Word-level adaptive chosen-ID adversary with access to a shared random oracle (channel
`true`) and basis signing oracle (channel `false`). -/
abbrev LHSAdversary := ℕ → List Bool → FunctionOracleComp Bool LHSWordForgery

/-- Real-game hash table entry recording whether `(fid, idx)` came from a direct `Hash` query
(`fromHash = true`) or a `Sign` query (`fromHash = false`). -/
structure LHSRealHashEntry (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) where
  /-- File identifier. -/
  fid : List Bool
  /-- Tag index `< m`. -/
  idx : ℕ
  /-- Group element `H(fid, idx)`. -/
  elem : P.G₀.Carrier desc
  /-- `true` when allocated by a `Hash` query rather than a `Sign` query. -/
  fromHash : Bool

/-- State of the real adaptive ROM unforgeability game. -/
structure LHSRealState (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) where
  /-- Lazy random oracle table. -/
  hashTable : List (LHSRealHashEntry P desc)
  /-- Previously signed `(fid, basis)` records. -/
  signedTable : List (List Bool × List (List ℕ))
  /-- Distinct or seen file identifiers (for collision accounting). -/
  seenIds : List (List Bool)
  /-- Collision flag triggered when `Sign` samples an already seen identifier. -/
  collided : Bool

/-- Initial empty real-game oracle state. -/
@[expose] def lhsRealInit (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) :
    LHSRealState P desc :=
  ⟨[], [], [], false⟩

/-- Look up `(fid, idx)` in a real-game hash table. -/
@[expose] def lhsLookupRealHash {P : DecodablePairingGroupFamily} {desc : P.G₀.Desc}
    (table : List (LHSRealHashEntry P desc)) (fid : List Bool) (j : ℕ) :
    Option (LHSRealHashEntry P desc) :=
  table.find? fun e => e.fid == fid && e.idx == j

/-- Add `fid` to `seen` if not already present. -/
@[expose] def lhsInsertSeen (fid : List Bool) (seen : List (List Bool)) : List (List Bool) :=
  if seen.any (· == fid) then seen else fid :: seen

/-- Evaluate the tag map `H : List Bool → Fin m → P.G₀.Carrier desc` backed by `table`. -/
@[expose] def lhsRealTagMap {P : DecodablePairingGroupFamily} {desc : P.G₀.Desc} (m : ℕ)
    (table : List (LHSRealHashEntry P desc)) : List Bool → Fin m → P.G₀.Carrier desc :=
  fun fid j => match lhsLookupRealHash table fid j.val with
    | some e => e.elem
    | none => 0

/-- Lazily resolve `(fid, j)` against `st`, sampling a uniform `P.G₀.Carrier desc` element via
`ZMod (P.G₀.order desc)` if absent. -/
@[expose] noncomputable def lhsRealHashStep (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (fromHash : Bool) (fid : List Bool) (j : ℕ) (st : LHSRealState P desc) :
    PMF (P.G₀.Carrier desc × LHSRealState P desc) :=
  match lhsLookupRealHash st.hashTable fid j with
  | some e => PMF.pure (e.elem, st)
  | none =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map fun y =>
      let h := y • P.G₀.generator desc
      (h, { st with
        hashTable := ⟨fid, j, h, fromHash⟩ :: st.hashTable
        seenIds := lhsInsertSeen fid st.seenIds })

/-- Populate `(fid, j)` for all indices `j ∈ js` in sequence via `lhsRealHashStep`. -/
@[expose] noncomputable def lhsRealFillTags (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (fromHash : Bool) (fid : List Bool) :
    List ℕ → StateT (LHSRealState P desc) PMF (List (P.G₀.Carrier desc))
  | [] => fun st => PMF.pure ([], st)
  | j :: js => fun st =>
    (lhsRealHashStep P desc fromHash fid j st).bind fun ⟨h, st'⟩ =>
      (lhsRealFillTags P desc fromHash fid js st').map fun ⟨hs, st''⟩ => (h :: hs, st'')

/-- Partial decoder for `Hash` oracle requests `encProd encBits encUnary (fid, j)`. -/
@[expose] def lhsHashReqDecoder : PartialDecoder (encProd encBits encUnary) :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
    (PartialDecoder.ofDecoder Decoder.unary)

/-- Partial decoder for `Sign` oracle requests `encList (encList encNat) basis`. -/
@[expose] def lhsSignReqDecoder : PartialDecoder (encList (encList encNat)) :=
  PartialDecoder.list (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat))

/-- Sample a uniform `idLen`-bit identifier as `List Bool`. -/
@[expose] noncomputable def lhsSampleId (idLen : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (BitString idLen)).map (encBitString idLen)

/-- Real adaptive ROM oracle handler parameterized by collision-abort mode (`abortOnColl = false`
for `lhsRealOracle`, `abortOnColl = true` for `lhsNoCollOracle`). -/
@[expose] noncomputable def lhsRealOracleStep (abortOnColl : Bool)
    (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    Bool × List Bool → StateT (LHSRealState P desc) PMF (List Bool) :=
  fun q st =>
    if abortOnColl && st.collided then PMF.pure ([], st)
    else if q.1 then
      match lhsHashReqDecoder.decode q.2 with
      | some (fid, j) =>
        if j < m then
          (lhsRealHashStep P desc true fid j st).map fun ⟨h, st'⟩ =>
            (P.G₀.encode desc h, st')
        else PMF.pure ([], st)
      | none => PMF.pure ([], st)
    else
      match lhsSignReqDecoder.decode q.2 with
      | some basis =>
        if isValidBasis d m basis then
          (lhsSampleId idLen).bind fun fid =>
            if abortOnColl && st.seenIds.any (· == fid) then
              PMF.pure ([], { st with collided := true })
            else
              let st0 := if abortOnColl then st
                else { st with collided := st.collided || st.seenIds.any (· == fid) }
              (lhsRealFillTags P desc false fid (List.range m) st0).map fun ⟨hs, st1⟩ =>
                let B := toBasis (q := P.G₀.order desc) d m basis
                let sigs := List.ofFn fun j : Fin m =>
                  P.G₀.encode desc (sk • (∑ i : Fin d, B j i • gs i + hs.getD j.val 0))
                let st2 := { st1 with
                  signedTable := (fid, basis) :: st1.signedTable
                  seenIds := lhsInsertSeen fid st1.seenIds }
                (encLHSWordBasisSig ⟨fid, sigs⟩, st2)
        else PMF.pure ([], st)
      | none => PMF.pure ([], st)

/-- Real adaptive ROM oracle handler (`true` = `Hash`, `false` = `Sign`). -/
@[expose] noncomputable def lhsRealOracle (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    Bool × List Bool → StateT (LHSRealState P desc) PMF (List Bool) :=
  lhsRealOracleStep false P desc d m idLen gs sk

/-- Collision-aborting variant of `lhsRealOracle` (`IdenticalUntilBad` up to `st.collided`). -/
@[expose] noncomputable def lhsNoCollOracle (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    Bool × List Bool → StateT (LHSRealState P desc) PMF (List Bool) :=
  lhsRealOracleStep true P desc d m idLen gs sk

/-- Winning forgery predicate against completed tag table `H` and signed basis history
`signedTable`: verification holds, `(w, α) ≠ (0, 0)`, and for every signed `(fid, basis)` matching
`forgery.id`, `w ≠ ∑ j, α j • basis j` (BFKW09 Section 2 / Section 4.1 `NCS_1`, including
mismatched-tag forgeries where `w ∈ span (range basis)` with `α` not matching `w`). -/
@[expose] def lhsIsForgery (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (pk : LHSWordPublicKey P.G₀)
    (H : List Bool → Fin m → P.G₀.Carrier desc)
    (signedTable : List (List Bool × List (List ℕ))) (forgery : LHSWordForgery) : Bool :=
  let tv := forgery.vec.toTaggedVec (P.G₀.order desc) d m
  lhsVerifyPred P desc d m pk H forgery &&
    decide (tv ≠ ⟨0, 0⟩) &&
    signedTable.all fun p =>
      !(p.1 == forgery.id) ||
        decide (tv.data ≠
          fun i => ∑ j : Fin m, tv.coeff j * toBasis (q := P.G₀.order desc) d m p.2 j i)

/-- Post-adversary evaluation completing `H(forgery.id, 0..m-1)` via `lhsRealFillTags` and
checking `lhsIsForgery`. -/
@[expose] noncomputable def lhsRealEvalForgery (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (pk : LHSWordPublicKey P.G₀)
    (out : LHSWordForgery × LHSRealState P desc) : Game :=
  (lhsRealFillTags P desc true out.1.id (List.range m) out.2).map fun ⟨_, stF⟩ =>
    lhsIsForgery P desc d m pk (lhsRealTagMap m stF.hashTable) stF.signedTable out.1

/-- Fixed-description body of `lhsUnforgeabilityGame` using `lhsWordKeyGen`. -/
@[expose] noncomputable def lhsUnforgeabilityDescGame (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    Game :=
  (ProbComp.eval (lhsWordKeyGen P dataDim n desc)).bind fun kp =>
    let d := dataDim n
    let m := tagDim n
    let gs := decode₀Fin P desc kp.publicKey.dataGenerators d
    let sk : ZMod (P.G₀.order desc) := (kp.secretKey : ZMod (P.G₀.order desc))
    let pkWord := encLHSWordPublicKey P.G₀ kp.publicKey
    (ProbOracleComp.runWith (lhsRealOracle P desc d m (idLen n) gs sk)
      (adversary n pkWord) (lhsRealInit P desc)).bind
      (lhsRealEvalForgery P desc d m kp.publicKey)

/-- Adaptive ROM unforgeability game for word-level BFKW09 signatures. -/
@[expose] noncomputable def lhsUnforgeabilityGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (dataDim tagDim idLen : ℕ → ℕ)
    (adversary : LHSAdversary) (n : ℕ) : Game :=
  (setup n).bind (lhsUnforgeabilityDescGame P dataDim tagDim idLen adversary n)

/-- Adaptive ROM unforgeability against all uniform oracle-PPT word adversaries. -/
@[expose] def LHSSecure (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (dataDim tagDim idLen : ℕ → ℕ) : Prop :=
  ∀ adversary : LHSAdversary,
    IsOraclePPT encLHSWordForgery adversary →
      Negligible fun n =>
        (lhsUnforgeabilityGame P setup dataDim tagDim idLen adversary n).succProbability

/-- Uniformly parameterized public key `⟨desc, gs, sk • g₁⟩`. -/
@[expose] def lhsUniformPK (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    LHSWordPublicKey P.G₀ :=
  ⟨desc, List.ofFn fun i => P.G₀.encode desc (gs i), P.G₁.encode desc (sk • P.G₁.generator desc)⟩

/-- Real adaptive ROM game body at fixed `(desc, sk, ys)` (`gs i = ys i • g₀`). -/
@[expose] noncomputable def lhsRealBody (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (adversary : LHSAdversary) (n : ℕ)
    (sk : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc)) : Game :=
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let pk := lhsUniformPK P desc d gs sk
  (ProbOracleComp.runWith (lhsRealOracle P desc d m idLen gs sk)
    (adversary n (encLHSWordPublicKey P.G₀ pk)) (lhsRealInit P desc)).bind
    (lhsRealEvalForgery P desc d m pk)

/-- Collision-free non-aborting adaptive ROM game body at fixed `(desc, sk, ys)`. -/
@[expose] noncomputable def lhsCleanBody (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (adversary : LHSAdversary) (n : ℕ)
    (sk : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc)) : Game :=
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let pk := lhsUniformPK P desc d gs sk
  (ProbOracleComp.runWith (lhsNoCollOracle P desc d m idLen gs sk)
    (adversary n (encLHSWordPublicKey P.G₀ pk)) (lhsRealInit P desc)).bind fun out =>
      if out.2.collided then PMF.pure false else lhsRealEvalForgery P desc d m pk out

/-! ### Hop 1 (uniform key generation) and Hop 2 (collision-free oracle) -/

private theorem lhsUnforgeabilityGame_desc_eq (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    lhsUnforgeabilityDescGame P dataDim tagDim idLen adversary n desc =
      (ProbComp.eval (P.G₀.sampleExp n desc)).bind fun sk0 =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n desc)) (dataDim n)).bind fun rs =>
          lhsRealBody P desc (dataDim n) (tagDim n) (idLen n) adversary n
            (sk0 : ZMod (P.G₀.order desc)) (fun i => (rs i : ZMod (P.G₀.order desc))) := by
  dsimp only [lhsUnforgeabilityDescGame, lhsWordKeyGen]
  simp only [pmf_norm, ProbComp.eval_replicate_iid]
  peel_binds sk0 rs
  have hgs : (List.ofFn rs).map (fun r => P.G₀.smul (desc, r, P.G₀.encode desc
      (P.G₀.generator desc))) = List.ofFn fun i : Fin (dataDim n) =>
      P.G₀.encode desc ((rs i : ZMod (P.G₀.order desc)) • P.G₀.generator desc) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_ofFn, P.G₀.smul_encode]
  have hdec : decode₀Fin P desc (List.ofFn fun i : Fin (dataDim n) =>
      P.G₀.encode desc ((rs i : ZMod (P.G₀.order desc)) • P.G₀.generator desc)) (dataDim n) =
      fun i => (rs i : ZMod (P.G₀.order desc)) • P.G₀.generator desc := by
    ext i
    simp [decode₀Fin, List.getD_eq_getElem?_getD, P.decode₀_encode]
  have hpk1 : P.G₁.smul (desc, sk0, P.G₁.encode desc (P.G₁.generator desc)) =
      P.G₁.encode desc ((sk0 : ZMod (P.G₀.order desc)) • P.G₁.generator desc) := by
    rw [P.G₁.smul_encode]
  simp only [lhsRealBody, lhsUniformPK, hgs, hpk1, hdec]

/-- **Hop 1:** Replacing finite-precision key-generation exponent sampling by exact uniform
`ZMod (P.G₀.order desc)` draws incurs advantage at most `(1 + dataDim n) / 2 ^ n`. -/
theorem advantage_lhsUnforgeabilityDescGame_uniform_le (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    Game.advantage
      (lhsUnforgeabilityDescGame P dataDim tagDim idLen adversary n desc)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) (dataDim n)).bind fun ys =>
          lhsRealBody P desc (dataDim n) (tagDim n) (idLen n) adversary n sk ys) ≤
      ((1 + dataDim n : ℕ) : ℝ≥0) / 2 ^ n := by
  rw [lhsUnforgeabilityGame_desc_eq]
  let mid : Game := (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
    (PMF.iid (ProbComp.eval (P.G₀.sampleExp n desc)) (dataDim n)).bind fun rs =>
      lhsRealBody P desc (dataDim n) (tagDim n) (idLen n) adversary n sk
        fun i => (rs i : ZMod (P.G₀.order desc))
  refine (Game.advantage_triangle _ mid _).trans ?_
  have h1 : Game.advantage _ mid ≤ 1 / 2 ^ n := P.G₀.advantage_bind_sampleExp_le n desc _
  have h2 : Game.advantage mid _ ≤ (dataDim n : ℝ≥0) / 2 ^ n :=
    Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) _ _ fun sk =>
      P.G₀.advantage_bind_iid_sampleExp_le n desc (dataDim n) fun ys =>
        lhsRealBody P desc (dataDim n) (tagDim n) (idLen n) adversary n sk ys
  simpa only [Nat.cast_add, Nat.cast_one, add_div] using add_le_add h1 h2

private theorem lhsRealHashStep_collided (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (fromHash : Bool) (fid : List Bool) (j : ℕ) (st : LHSRealState P desc)
    {h : P.G₀.Carrier desc} {st' : LHSRealState P desc}
    (hmem : (h, st') ∈ (lhsRealHashStep P desc fromHash fid j st).support) :
    st'.collided = st.collided ∧
      (st'.seenIds = st.seenIds ∨
        (st.seenIds.any (· == fid) = false ∧ st'.seenIds = fid :: st.seenIds)) := by
  dsimp only [lhsRealHashStep] at hmem
  cases hlu : lhsLookupRealHash st.hashTable fid j with
  | some e =>
    supp_cases hmem [hlu]
    exact ⟨rfl, Or.inl rfl⟩
  | none =>
    supp_cases hmem [hlu]
    dsimp only [lhsInsertSeen]
    split_ifs with hseen
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr ⟨Bool.eq_false_iff.mpr hseen, rfl⟩⟩

private theorem lhsRealFillTags_collided_seenIds (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fromHash : Bool) (fid : List Bool) :
    ∀ (js : List ℕ) (st : LHSRealState P desc) {hs : List (P.G₀.Carrier desc)}
      {st' : LHSRealState P desc},
      (hs, st') ∈ (lhsRealFillTags P desc fromHash fid js st).support →
        st'.collided = st.collided ∧
        (st'.seenIds = st.seenIds ∨
          (st.seenIds.any (· == fid) = false ∧ st'.seenIds = fid :: st.seenIds))
  | [], st, _, _, hmem => by
    supp_cases hmem [lhsRealFillTags]
    exact ⟨rfl, Or.inl rfl⟩
  | j :: js, st, _, _, hmem => by
    supp_cases hmem [lhsRealFillTags] with ⟨⟨h, st1⟩, h1, ⟨hs1, st2⟩, h2, _, rfl⟩
    obtain ⟨hc1, hs1'⟩ := lhsRealHashStep_collided P desc fromHash fid j st h1
    obtain ⟨hc2, hs2'⟩ := lhsRealFillTags_collided_seenIds P desc fromHash fid js st1 h2
    refine ⟨hc2.trans hc1, ?_⟩
    rcases hs1' with hst1 | ⟨hf1, hst1⟩
    · rcases hs2' with hst2 | ⟨hf2, hst2⟩
      · exact Or.inl (hst2.trans hst1)
      · exact Or.inr ⟨hst1 ▸ hf2, hst2.trans (congrArg (fid :: ·) hst1)⟩
    · have hfidIn : (fid :: st.seenIds).any (· == fid) = true := by simp
      rcases hs2' with hst2 | ⟨hf2, _⟩
      · exact Or.inr ⟨hf1, hst2.trans hst1⟩
      · rw [hst1, hfidIn] at hf2
        cases hf2

private theorem lhsRealOracleStep_support_cases (abortOnColl : Bool)
    (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc))
    (q : Bool × List Bool) (st : LHSRealState P desc) {x : List Bool × LHSRealState P desc}
    (hmem : x ∈ (lhsRealOracleStep abortOnColl P desc d m idLen gs sk q st).support) :
    x.2 = st ∨
      (∃ fid j h, q.1 = true ∧ j < m ∧
        (h, x.2) ∈ (lhsRealHashStep P desc true fid j st).support) ∨
      (abortOnColl = true ∧ x.2 = { st with collided := true }) ∨
      (∃ basis fid hs st1, q.1 = false ∧ isValidBasis d m basis = true ∧
        (abortOnColl = false ∨ st.seenIds.any (· == fid) = false) ∧
        (hs, st1) ∈ (lhsRealFillTags P desc false fid (List.range m)
          (if abortOnColl then st
            else { st with collided := st.collided || st.seenIds.any (· == fid) })).support ∧
        x.2 = { st1 with
          signedTable := (fid, basis) :: st1.signedTable
          seenIds := lhsInsertSeen fid st1.seenIds }) := by
  dsimp only [lhsRealOracleStep] at hmem
  by_cases habort : (abortOnColl && st.collided) = true
  · supp_cases hmem [habort]
    exact Or.inl rfl
  · simp only [habort, Bool.false_eq_true, ↓reduceIte] at hmem
    rcases hq : q.1 with _ | _
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hmem
      cases hdec : lhsSignReqDecoder.decode q.2 with
      | none =>
        supp_cases hmem [hdec]
        exact Or.inl rfl
      | some basis =>
        simp only [hdec] at hmem
        by_cases hval : isValidBasis d m basis = true
        · simp only [hval, ↓reduceIte, PMF.support_bind, Set.mem_iUnion] at hmem
          rcases hmem with ⟨fid, _, hmem⟩
          by_cases hcoll : (abortOnColl && st.seenIds.any (· == fid)) = true
          · supp_cases hmem [hcoll]
            exact Or.inr (Or.inr (Or.inl ⟨((Bool.and_eq_true _ _).mp hcoll).1, rfl⟩))
          · simp only [hcoll, Bool.false_eq_true, ↓reduceIte] at hmem
            supp_cases hmem with ⟨⟨hs, st1⟩, h1, rfl⟩
            have hcond : abortOnColl = false ∨ st.seenIds.any (· == fid) = false := by
              cases abortOnColl
              · exact Or.inl rfl
              · exact Or.inr (Bool.eq_false_iff.mpr fun hs' => hcoll (by simp [hs']))
            exact Or.inr (Or.inr (Or.inr ⟨basis, fid, hs, st1, rfl, hval, hcond, h1, rfl⟩))
        · supp_cases hmem [hval]
          exact Or.inl rfl
    · simp only [hq, ↓reduceIte] at hmem
      cases hdec : lhsHashReqDecoder.decode q.2 with
      | none =>
        supp_cases hmem [hdec]
        exact Or.inl rfl
      | some p =>
        simp only [hdec] at hmem
        by_cases hlt : p.2 < m
        · supp_cases hmem [hlt] with ⟨⟨h, st1⟩, h1, rfl⟩
          exact Or.inr (Or.inl ⟨p.1, p.2, h, rfl, hlt, h1⟩)
        · supp_cases hmem [hlt]
          exact Or.inl rfl

private theorem lhsIdenticalUntilBad_agree (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    ∀ q st, ¬st.collided = true → ∀ a s', ¬s'.collided = true →
      lhsRealOracle P desc d m idLen gs sk q st (a, s') =
        lhsNoCollOracle P desc d m idLen gs sk q st (a, s') := by
  intro q st hgood1 a s' hgood2
  rcases st with ⟨ht, stbl, seen, _ | _⟩
  · dsimp only [lhsRealOracle, lhsNoCollOracle, lhsRealOracleStep]
    cases q.1
    · -- `Sign` query: both oracles agree on fresh `fid` and have zero mass at good `s'` on clash.
      simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      cases lhsSignReqDecoder.decode q.2 with
      | none => rfl
      | some basis =>
        by_cases hval : isValidBasis d m basis = true
        · simp only [hval, ↓reduceIte]
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun fid => congrArg _ ?_
          by_cases hseen : seen.any (· == fid) = true
          · have hL : ∀ f : List (P.G₀.Carrier desc) × LHSRealState P desc →
                List Bool × LHSRealState P desc,
                (∀ x, (f x).2.collided = x.2.collided) →
                ((lhsRealFillTags P desc false fid (List.range m)
                  { hashTable := ht, signedTable := stbl, seenIds := seen,
                    collided := false || seen.any (· == fid) }).map f) (a, s') = 0 := by
              intro f hf
              rw [PMF.apply_eq_zero_iff, PMF.support_map, Set.mem_image]
              rintro ⟨x, hx, hfx⟩
              have hcol := (lhsRealFillTags_collided_seenIds P desc false fid _ _ hx).1
              have hcol2 : (f x).2.collided = s'.collided := congrArg (fun z => z.2.collided) hfx
              exact absurd (hcol2.symm.trans ((hf x).trans (hcol.trans (by simp [hseen])))) hgood2
            rw [hL _ (fun _ => rfl)]
            simp only [hseen, ↓reduceIte]
            symm
            rw [PMF.apply_eq_zero_iff, PMF.support_pure, Set.mem_singleton_iff]
            rintro ⟨⟩
            exact absurd rfl hgood2
          · have hseenF : seen.any (· == fid) = false := Bool.eq_false_iff.mpr hseen
            simp only [hseenF, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        · simp only [hval, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · exact absurd rfl hgood1

private theorem lhsIdenticalUntilBad_absorb_first (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (sk : ZMod (P.G₀.order desc)) :
    ∀ q st, st.collided = true →
      ∀ res ∈ (lhsRealOracle P desc d m idLen gs sk q st).support, res.2.collided = true := by
  intro q st hbad res hmem
  rcases lhsRealOracleStep_support_cases false P desc d m idLen gs sk q st hmem with
    h | ⟨fid, j, h, _, _, h1⟩ | ⟨hab, -⟩ | ⟨_, fid, _, _, _, _, _, h1, heq⟩
  · exact h ▸ hbad
  · exact (lhsRealHashStep_collided P desc true fid j st h1).1.trans hbad
  · cases hab
  · rw [heq]
    exact (lhsRealFillTags_collided_seenIds P desc false fid _ _ h1).1.trans (by simp [hbad])

private theorem lhsIdenticalUntilBad (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    ProbOracleComp.IdenticalUntilBad
      (lhsRealOracle P desc d m idLen gs sk)
      (lhsNoCollOracle P desc d m idLen gs sk)
      (fun st => st.collided = true) :=
  OracleComp.IdenticalUntilBad.sumHandler_lift_left ProbComp.unifOracle
    { agree := lhsIdenticalUntilBad_agree P desc d m idLen gs sk
      absorb_first := lhsIdenticalUntilBad_absorb_first P desc d m idLen gs sk
      absorb_second := fun q st hbad res hmem => by
        supp_cases hmem [lhsNoCollOracle, lhsRealOracleStep, Bool.true_and, hbad]
        exact hbad }

private theorem lhsSampleId_bad_le (idLen : ℕ) (seen : List (List Bool)) :
    (lhsSampleId idLen).toOuterMeasure {fid | seen.any (· == fid) = true} ≤
      (seen.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ idLen)⁻¹ := by
  classical
  rw [lhsSampleId, PMF.toOuterMeasure_map_apply,
    Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hcard : (Finset.univ.filter (· ∈ encBitString idLen ⁻¹'
      {fid | seen.any (· == fid) = true})).card ≤ seen.length := by
    refine (Finset.card_le_card_of_injOn (encBitString idLen) ?_ ?_).trans
      (List.toFinset_card_le seen)
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Set.mem_preimage,
        Set.mem_ofPred_eq, true_and, List.any_eq_true, beq_iff_eq] at hf
      rcases hf with ⟨w, hw, rfl⟩
      exact List.mem_toFinset.mpr hw
    · intro f _ g _ hfg
      exact (encBitString idLen).injective hfg
  have hcard' : (Fintype.card (BitString idLen) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ idLen := by
    simp [BitString]
  rw [hcard']
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

private theorem lhsRealOracle_bad_sign_le (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc))
    (payload : List Bool) (st : LHSRealState P desc) (hcF : st.collided = false) :
    (lhsRealOracle P desc d m idLen gs sk (false, payload) st).toOuterMeasure
        {x : List Bool × LHSRealState P desc | x.2.collided = true} ≤
      st.seenIds.length * ((2 : ℝ≥0∞) ^ idLen)⁻¹ := by
  dsimp only [lhsRealOracle, lhsRealOracleStep]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases lhsSignReqDecoder.decode payload with
  | none =>
    simp [hcF]
  | some basis =>
    by_cases hval : isValidBasis d m basis = true
    · simp only [hval, ↓reduceIte, PMF.toOuterMeasure_bind_apply]
      -- Bound the collision probability pointwise by the indicator that `fid` is already seen.
      refine (tsum_le_tsum (g := fun fid : List Bool =>
          if st.seenIds.any (· == fid) = true then lhsSampleId idLen fid else 0)
        fun fid => ?_).trans ?_
      · by_cases hs : st.seenIds.any (· == fid) = true
        · simp only [hs, ↓reduceIte]
          exact mul_le_of_le_one_right (by positivity) (Probability.PMF.toOuterMeasure_le_one _ _)
        · have hsf : st.seenIds.any (· == fid) = false := Bool.eq_false_iff.mpr hs
          have hzero : ∀ f : List (P.G₀.Carrier desc) × LHSRealState P desc →
              List Bool × LHSRealState P desc, (∀ x, (f x).2.collided = x.2.collided) →
              ((lhsRealFillTags P desc false fid (List.range m)
                { st with collided := st.collided || st.seenIds.any (· == fid) }).map
                f).toOuterMeasure {x | x.2.collided = true} = 0 := by
            intro f hf
            refine Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun x hx => ?_
            supp_cases hx with ⟨y, hy, rfl⟩
            have hcol := (lhsRealFillTags_collided_seenIds P desc false fid _ _ hy).1
            simp [Set.mem_ofPred_eq, hf y, hcol, hcF, hsf]
          rw [hzero _ (fun _ => rfl), mul_zero]
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, le_rfl]
      · have hmeas : (∑' fid : List Bool, if st.seenIds.any (· == fid) = true then
            lhsSampleId idLen fid else 0) =
            (lhsSampleId idLen).toOuterMeasure {fid | st.seenIds.any (· == fid) = true} := by
          rw [PMF.toOuterMeasure_apply]
          refine tsum_congr fun fid => ?_
          by_cases hs : st.seenIds.any (· == fid) = true
          · rw [Set.indicator_of_mem hs]
            simp only [hs, ↓reduceIte]
          · rw [Set.indicator_of_notMem hs]
            have hsf : st.seenIds.any (· == fid) = false := Bool.eq_false_iff.mpr hs
            simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        rw [hmeas]
        exact lhsSampleId_bad_le idLen st.seenIds
    · simp [hval, hcF]

private theorem lhsRealOracle_bad_hash_zero (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc))
    (payload : List Bool) (st : LHSRealState P desc) (hcF : st.collided = false) :
    (lhsRealOracle P desc d m idLen gs sk (true, payload) st).toOuterMeasure
        {x : List Bool × LHSRealState P desc | x.2.collided = true} = 0 := by
  refine Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun x hx => ?_
  rcases lhsRealOracleStep_support_cases false P desc d m idLen gs sk (true, payload) st hx with
    h | ⟨fid, j, _, _, _, h1⟩ | ⟨hab, -⟩ | ⟨_, _, _, _, hq, -⟩
  · simp [h, hcF]
  · simp [(lhsRealHashStep_collided P desc true fid j st h1).1, hcF]
  · cases hab
  · cases hq

private theorem lhsRealOracle_bad_step_le (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    ∀ q (st : LHSRealState P desc), ¬st.collided = true →
      (lhsRealOracle P desc d m idLen gs sk q st).toOuterMeasure {x | x.2.collided = true} ≤
        st.seenIds.length * ((2 : ℝ≥0∞) ^ idLen)⁻¹ := by
  intro q st hgood
  have hcF : st.collided = false := Bool.eq_false_iff.mpr hgood
  rcases q with ⟨_ | _, payload⟩
  · exact lhsRealOracle_bad_sign_le P desc d m idLen gs sk payload st hcF
  · rw [lhsRealOracle_bad_hash_zero P desc d m idLen gs sk payload st hcF]
    exact by positivity

private theorem lhsRealOracle_seenIds_grow (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    ∀ q (st : LHSRealState P desc), ¬st.collided = true →
      ∀ x ∈ (lhsRealOracle P desc d m idLen gs sk q st).support, ¬x.2.collided = true →
        x.2.seenIds.length ≤ st.seenIds.length + 1 := by
  intro q st _ x hx _
  rcases lhsRealOracleStep_support_cases false P desc d m idLen gs sk q st hx with
    h | ⟨fid, j, _, _, _, h1⟩ | ⟨hab, -⟩ | ⟨_, fid, _, _, _, _, _, h1, heq⟩
  · rw [h]
    exact Nat.le_add_right _ _
  · rcases (lhsRealHashStep_collided P desc true fid j st h1).2 with h | ⟨_, h⟩
    · rw [h]
      exact Nat.le_add_right _ _
    · rw [h]
      simp
  · cases hab
  · rw [heq]
    have hfill := (lhsRealFillTags_collided_seenIds P desc false fid _ _ h1).2
    dsimp only [lhsInsertSeen]
    rcases hfill with hsame | ⟨_, hcons⟩
    · rw [hsame]
      split_ifs <;> simp
    · rw [hcons]
      have hmem : (fid :: st.seenIds).any (· == fid) = true := by simp
      simp [hmem]

private theorem succProbability_lhsNoColl_le_clean (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m idLen : ℕ) (adversary : LHSAdversary) (n : ℕ)
    (sk : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc)) :
    Game.succProbability
        ((ProbOracleComp.runWith
            (lhsNoCollOracle P desc d m idLen (fun i => ys i • P.G₀.generator desc) sk)
            (adversary n (encLHSWordPublicKey P.G₀
              (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) sk)))
            (lhsRealInit P desc)).bind
          (lhsRealEvalForgery P desc d m
            (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) sk))) ≤
      Game.succProbability (lhsCleanBody P desc d m idLen adversary n sk ys) +
        ((ProbOracleComp.runWith
            (lhsNoCollOracle P desc d m idLen (fun i => ys i • P.G₀.generator desc) sk)
            (adversary n (encLHSWordPublicKey P.G₀
              (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) sk)))
            (lhsRealInit P desc)).toOuterMeasure {x | x.2.collided = true}).toNNReal := by
  have hle :
      ((ProbOracleComp.runWith
          (lhsNoCollOracle P desc d m idLen (fun i => ys i • P.G₀.generator desc) sk)
          (adversary n (encLHSWordPublicKey P.G₀
            (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) sk)))
          (lhsRealInit P desc)).bind
        (lhsRealEvalForgery P desc d m
          (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) sk))) true ≤
      (lhsCleanBody P desc d m idLen adversary n sk ys) true +
        (ProbOracleComp.runWith
          (lhsNoCollOracle P desc d m idLen (fun i => ys i • P.G₀.generator desc) sk)
          (adversary n (encLHSWordPublicKey P.G₀
            (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) sk)))
          (lhsRealInit P desc)).toOuterMeasure {x | x.2.collided = true} := by
    rw [lhsCleanBody, PMF.bind_apply, PMF.bind_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    refine tsum_le_tsum fun out => ?_
    by_cases hc : out.2.collided = true
    · rw [Set.indicator_of_mem hc]
      simp only [hc, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, mul_zero, zero_add]
      exact mul_le_of_le_one_right (by positivity) (PMF.coe_le_one _ _)
    · rw [Set.indicator_of_notMem hc]
      simp only [hc, Bool.false_eq_true, ↓reduceIte, add_zero, le_rfl]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Hop 2:** Passing from `lhsRealBody` to the collision-free `lhsCleanBody` loses at most
`2 * Q.choose 2 / 2 ^ idLen`. -/
theorem succProbability_lhsRealBody_le_clean (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) {d : ℕ} (m idLen : ℕ) (adversary : LHSAdversary) (n : ℕ)
    {sk : ZMod (P.G₀.order desc)} (ys : Fin d → ZMod (P.G₀.order desc)) {Q : ℕ}
    (hQ : (adversary n (encLHSWordPublicKey P.G₀
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) sk))).IsQueryBounded Q) :
    (Game.succProbability (lhsRealBody P desc d m idLen adversary n sk ys) : ℝ) ≤
      (Game.succProbability (lhsCleanBody P desc d m idLen adversary n sk ys) : ℝ) +
        2 * ((Q.choose 2 : ℕ) : ℝ) / 2 ^ idLen := by
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let pk := lhsUniformPK P desc d gs sk
  let prog := adversary n (encLHSWordPublicKey P.G₀ pk)
  let ub := lhsIdenticalUntilBad P desc d m idLen gs sk
  -- Apply `IdenticalUntilBad` and the birthday collision bound on `seenIds.length`.
  have hadv := ub.advantage_le prog (lhsRealInit P desc) (lhsRealEvalForgery P desc d m pk)
  have hbad := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (bad := fun st : LHSRealState P desc => st.collided = true)
    (fun st : LHSRealState P desc => st.seenIds.length) (((2 : ℝ≥0∞) ^ idLen)⁻¹)
    (lhsRealOracle_bad_step_le P desc d m idLen gs sk)
    (lhsRealOracle_seenIds_grow P desc d m idLen gs sk) hQ
    (show ¬(lhsRealInit P desc).collided = true from fun h => by simp [lhsRealInit] at h)
  simp only [lhsRealInit, List.length_nil] at hbad
  have hbadReal : ((ProbOracleComp.runWith (lhsRealOracle P desc d m idLen gs sk) prog
      (lhsRealInit P desc)).toOuterMeasure {x | x.2.collided = true}).toReal ≤
      ((Q.choose 2 : ℕ) : ℝ) / 2 ^ idLen := by
    ennreal_to_real at hbad
    simpa only [gs, pk, prog, lhsRealInit, Nat.mul_zero, Nat.zero_add, div_eq_mul_inv] using hbad
  have hnoCollEq :
      (ProbOracleComp.runWith (lhsRealOracle P desc d m idLen gs sk) prog
          (lhsRealInit P desc)).toOuterMeasure {x | x.2.collided = true} =
        (ProbOracleComp.runWith (lhsNoCollOracle P desc d m idLen gs sk) prog
          (lhsRealInit P desc)).toOuterMeasure {x | x.2.collided = true} :=
    ub.bad_eq prog (lhsRealInit P desc)
  -- Combine the switching loss with the abort-event probability in `lhsNoCollOracle`.
  have hsucc := succProbability_lhsNoColl_le_clean P desc d m idLen adversary n sk ys
  have h1 := NNReal.coe_le_coe.mpr hsucc
  rw [NNReal.coe_add, ← hnoCollEq] at h1
  have hnoCollLe :
      (Game.succProbability ((ProbOracleComp.runWith (lhsNoCollOracle P desc d m idLen gs sk)
          prog (lhsRealInit P desc)).bind (lhsRealEvalForgery P desc d m pk)) : ℝ) ≤
        (Game.succProbability (lhsCleanBody P desc d m idLen adversary n sk ys) : ℝ) +
          ((Q.choose 2 : ℕ) : ℝ) / 2 ^ idLen :=
    h1.trans (add_le_add le_rfl hbadReal)
  have h2 := (Game.coe_succProbability_le_add_of_advantage_le hadv).trans
    (add_le_add hnoCollLe hbadReal)
  calc
    (Game.succProbability (lhsRealBody P desc d m idLen adversary n sk ys) : ℝ) ≤ _ := h2
    _ = _ := by ring

/-! ### Real-game oracle state invariants and fresh tag-filling -/

/-- Hash-table key uniqueness and seen-identifier invariant for `LHSRealState`. -/
structure LHSRealHashInv (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (m : ℕ)
    (st : LHSRealState P desc) : Prop where
  /-- Every `(fid, idx)` pair appears at most once in `st.hashTable`. -/
  nodup : (st.hashTable.map fun e => (e.fid, e.idx)).Nodup
  /-- Every hash entry has tag index `< m`. -/
  idx_lt : ∀ e ∈ st.hashTable, e.idx < m
  /-- Every hash entry's identifier is recorded in `st.seenIds`. -/
  fid_mem : ∀ e ∈ st.hashTable, e.fid ∈ st.seenIds

/-- Per-record invariant for a signed entry `p = (fid, basis)` in `st.signedTable`. -/
structure LHSRealSignedEntryInv (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (d m : ℕ)
    (st : LHSRealState P desc) (p : List Bool × List (List ℕ)) : Prop where
  /-- The signed basis has valid dimensions `(d, m)`. -/
  validBasis : isValidBasis d m p.2 = true
  /-- The signed file identifier is recorded in `st.seenIds`. -/
  fid_mem : p.1 ∈ st.seenIds
  /-- Every tag index `j < m` has a `Sign`-allocated hash entry for `p.1`. -/
  hasTag : ∀ j < m, ∃ e ∈ st.hashTable, e.fid = p.1 ∧ e.idx = j ∧ e.fromHash = false

/-- Full oracle-state invariant preserved by `lhsNoCollOracle`. -/
structure LHSRealInv (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (d m : ℕ)
    (st : LHSRealState P desc) : Prop where
  /-- Hash-table uniqueness and index/seen-ID bounds. -/
  hashInv : LHSRealHashInv P desc m st
  /-- Signed file identifiers are pairwise distinct. -/
  signedNodup : (st.signedTable.map Prod.fst).Nodup
  /-- Every signed record satisfies `LHSRealSignedEntryInv`. -/
  signedSpec : ∀ p ∈ st.signedTable, LHSRealSignedEntryInv P desc d m st p
  /-- Every `Sign`-allocated hash entry belongs to some signed record. -/
  hashFromSigned : ∀ e ∈ st.hashTable, e.fromHash = false →
    ∃ p ∈ st.signedTable, p.1 = e.fid

/-- Post-state guarantees from one or more `lhsRealHashStep` calls. -/
structure LHSRealFillResult (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (m : ℕ)
    (st st' : LHSRealState P desc) (isNew : LHSRealHashEntry P desc → Prop) : Prop where
  /-- Hash-table invariant is preserved. -/
  hashInv : LHSRealHashInv P desc m st'
  /-- `signedTable` is unchanged. -/
  signedTable_eq : st'.signedTable = st.signedTable
  /-- `collided` flag is unchanged. -/
  collided_eq : st'.collided = st.collided
  /-- `seenIds` grows monotonically. -/
  seenIds_subset : ∀ id', id' ∈ st.seenIds → id' ∈ st'.seenIds
  /-- `hashTable` entries are preserved. -/
  hashTable_subset : ∀ e ∈ st.hashTable, e ∈ st'.hashTable
  /-- Any entry in `st'.hashTable` was either already present or satisfies `isNew`. -/
  hashTable_mem_or_new : ∀ e ∈ st'.hashTable, e ∈ st.hashTable ∨ isNew e

/-- The initial empty real-game state satisfies `LHSRealInv`. -/
theorem lhsRealInv_init (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (d m : ℕ) :
    LHSRealInv P desc d m (lhsRealInit P desc) :=
  ⟨⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
    List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- If `fid` does not appear in `st.signedTable`, every hash entry for `fid` was allocated by a
direct `Hash` query rather than `Sign`. -/
theorem LHSRealInv.fromHash_of_not_signed {P : DecodablePairingGroupFamily} {desc : P.G₀.Desc}
    {d m : ℕ} {st : LHSRealState P desc} (hinv : LHSRealInv P desc d m st) {fid : List Bool}
    (hnone : (st.signedTable.filter fun p => decide (p.1 = fid)).isEmpty = true) :
    ∀ e ∈ st.hashTable, e.fid = fid → e.fromHash = true := fun e he hfid => by
  cases hfrom : e.fromHash with
  | true => rfl
  | false =>
    obtain ⟨p, hp, hpe⟩ := hinv.hashFromSigned e he hfrom
    exact absurd (List.isEmpty_iff.mp hnone ▸
      List.mem_filter.mpr ⟨hp, decide_eq_true (hpe.trans hfid)⟩) List.not_mem_nil

/-- Idempotence of `lhsInsertSeen`. -/
theorem lhsInsertSeen_idem (fid : List Bool) (seen : List (List Bool)) :
    lhsInsertSeen fid (lhsInsertSeen fid seen) = lhsInsertSeen fid seen := by
  by_cases h : seen.any (· == fid) = true <;> simp [lhsInsertSeen, h]

private theorem lhsLookupRealHash_eq_none_of_not_mem {P : DecodablePairingGroupFamily}
    {desc : P.G₀.Desc} {m : ℕ} {st : LHSRealState P desc}
    (hinv : LHSRealHashInv P desc m st) {fid : List Bool} (hf : fid ∉ st.seenIds) (j : ℕ) :
    lhsLookupRealHash st.hashTable fid j = none := by
  rw [lhsLookupRealHash, List.find?_eq_none]
  intro e he hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  exact hf (hmatch.1 ▸ hinv.fid_mem e he)

/-- A single `lhsRealHashStep` preserves `LHSRealHashInv` and tracks newly inserted entries. -/
theorem lhsRealHashStep_preserves_hashInv {P : DecodablePairingGroupFamily}
    {desc : P.G₀.Desc} {fromHash : Bool} {fid : List Bool} {j m : ℕ} (hj : j < m)
    {st : LHSRealState P desc} (hinv : LHSRealHashInv P desc m st)
    {h : P.G₀.Carrier desc} {st' : LHSRealState P desc}
    (hmem : (h, st') ∈ (lhsRealHashStep P desc fromHash fid j st).support) :
    LHSRealFillResult P desc m st st'
      (fun e => e.fid = fid ∧ e.idx = j ∧ e.elem = h ∧ e.fromHash = fromHash) := by
  dsimp only [lhsRealHashStep] at hmem
  cases hlu : lhsLookupRealHash st.hashTable fid j with
  | some e =>
    supp_cases hmem [hlu]
    exact ⟨hinv, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => Or.inl h⟩
  | none =>
    supp_cases hmem [hlu] with ⟨y, rfl, rfl⟩
    have hnd : (((⟨fid, j, y • P.G₀.generator desc, fromHash⟩ : LHSRealHashEntry P desc) ::
        st.hashTable).map fun e => (e.fid, e.idx)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, hinv.nodup⟩
      simp only [List.mem_map, Prod.mk.injEq, not_exists, not_and]
      intro e he hfid hidx
      have hnone := List.find?_eq_none.mp hlu e he
      simp [hfid, hidx] at hnone
    have hseenSub : ∀ id', id' ∈ st.seenIds → id' ∈ lhsInsertSeen fid st.seenIds :=
      fun id' hid' => by
        dsimp only [lhsInsertSeen]
        split_ifs <;> simp [hid']
    refine ⟨⟨hnd, ?_, ?_⟩, rfl, rfl, hseenSub, fun _ => List.mem_cons_of_mem _, ?_⟩
    · rintro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hj
      · exact hinv.idx_lt e he
    · rintro e he
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only [lhsInsertSeen]
        by_cases hs : st.seenIds.any (· == fid) = true
        · simp_all [List.any_eq_true]
        · simp [hs]
      · exact hseenSub _ (hinv.fid_mem e he)
    · rintro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inl he

/-- `lhsRealFillTags` preserves `LHSRealHashInv` and tracks newly inserted indices. -/
theorem lhsRealFillTags_preserves_hashInv {P : DecodablePairingGroupFamily}
    {desc : P.G₀.Desc} {fromHash : Bool} {fid : List Bool} {m : ℕ}
    (js : List ℕ) {st : LHSRealState P desc} (hinv : LHSRealHashInv P desc m st)
    (hbnd : ∀ j ∈ js, j < m)
    {hs : List (P.G₀.Carrier desc)} {st' : LHSRealState P desc}
    (hmem : (hs, st') ∈ (lhsRealFillTags P desc fromHash fid js st).support) :
    LHSRealFillResult P desc m st st'
      (fun e => e.fid = fid ∧ e.idx ∈ js ∧ e.fromHash = fromHash) := by
  induction js generalizing st hs st' with
  | nil =>
    supp_cases hmem [lhsRealFillTags]
    exact ⟨hinv, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => Or.inl h⟩
  | cons j js ih =>
    supp_cases hmem [lhsRealFillTags] with ⟨⟨h, st1⟩, h1, ⟨hs1, st2⟩, h2, rfl, rfl⟩
    have r1 := lhsRealHashStep_preserves_hashInv (hbnd j List.mem_cons_self) hinv h1
    have r2 := ih r1.hashInv (fun k hk => hbnd k (List.mem_cons_of_mem _ hk)) h2
    refine ⟨r2.hashInv, r2.signedTable_eq.trans r1.signedTable_eq,
      r2.collided_eq.trans r1.collided_eq,
      fun _ h => r2.seenIds_subset _ (r1.seenIds_subset _ h),
      fun _ h => r2.hashTable_subset _ (r1.hashTable_subset _ h), fun e he => ?_⟩
    rcases r2.hashTable_mem_or_new e he with he1 | ⟨hf, hjIn, hfh⟩
    · rcases r1.hashTable_mem_or_new e he1 with he0 | ⟨hf, hjEq, _, hfh⟩
      · exact Or.inl he0
      · exact Or.inr ⟨hf, hjEq ▸ List.mem_cons_self, hfh⟩
    · exact Or.inr ⟨hf, List.mem_cons_of_mem _ hjIn, hfh⟩

/-- Batch state produced by filling fresh tag indices `js` with exponent vector `yVec`. -/
@[expose] def lhsFreshFillOutcome (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (fromHash : Bool) (fid : List Bool) (js : List ℕ) (st : LHSRealState P desc)
    (yVec : Fin js.length → ZMod (P.G₀.order desc)) :
    List (P.G₀.Carrier desc) × LHSRealState P desc :=
  (List.ofFn fun k : Fin js.length => yVec k • P.G₀.generator desc,
    { st with
      hashTable := (List.ofFn fun k : Fin js.length =>
        (⟨fid, js[k], yVec k • P.G₀.generator desc, fromHash⟩ :
          LHSRealHashEntry P desc)).reverse ++ st.hashTable
      seenIds := if js.isEmpty then st.seenIds else lhsInsertSeen fid st.seenIds })

private theorem lhsRealFillTags_fresh_cons_step (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fromHash : Bool) (fid : List Bool) (j : ℕ) (js : List ℕ)
    (st : LHSRealState P desc) (hnd : j ∉ js)
    (hfresh : ∀ j' ∈ j :: js, lhsLookupRealHash st.hashTable fid j' = none)
    (ih : ∀ st1 : LHSRealState P desc,
      (∀ j' ∈ js, lhsLookupRealHash st1.hashTable fid j' = none) →
      lhsRealFillTags P desc fromHash fid js st1 =
        (PMF.uniformOfFintype (Fin js.length → ZMod (P.G₀.order desc))).map
          (lhsFreshFillOutcome P desc fromHash fid js st1))
    (y : ZMod (P.G₀.order desc)) :
    (lhsRealFillTags P desc fromHash fid js
        { st with
          hashTable := ⟨fid, j, y • P.G₀.generator desc, fromHash⟩ :: st.hashTable
          seenIds := lhsInsertSeen fid st.seenIds }).map
        (fun x => (y • P.G₀.generator desc :: x.1, x.2)) =
      (PMF.uniformOfFintype (Fin js.length → ZMod (P.G₀.order desc))).map fun yVec =>
        lhsFreshFillOutcome P desc fromHash fid (j :: js) st
          (Fin.cons (α := fun _ => ZMod (P.G₀.order desc)) y yVec) := by
  let st1 : LHSRealState P desc := { st with
    hashTable := ⟨fid, j, y • P.G₀.generator desc, fromHash⟩ :: st.hashTable
    seenIds := lhsInsertSeen fid st.seenIds }
  have hfresh' : ∀ j' ∈ js, lhsLookupRealHash st1.hashTable fid j' = none := by
    intro j' hj'
    have hne : j ≠ j' := fun h => hnd (h ▸ hj')
    have hneB : (fid == fid && j == j') = false := by simp [hne]
    dsimp only [lhsLookupRealHash, st1]
    rw [List.find?_cons, hneB]
    exact hfresh j' (List.mem_cons_of_mem _ hj')
  rw [ih st1 hfresh', PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun yVec => ?_)
  have hseen : (if js.isEmpty then lhsInsertSeen fid st.seenIds
      else lhsInsertSeen fid (lhsInsertSeen fid st.seenIds)) =
      lhsInsertSeen fid st.seenIds := by
    cases js <;> simp [lhsInsertSeen_idem]
  dsimp only [Function.comp_def, lhsFreshFillOutcome, st1]
  rw [hseen, List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.append_assoc,
    List.singleton_append]
  simp only [Fin.cons_zero, Fin.cons_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Filling a duplicate-free list of fresh tag indices `js` is equivalent to sampling a uniform
vector `yVec : Fin js.length → ZMod q` and applying `lhsFreshFillOutcome`. -/
theorem lhsRealFillTags_fresh_eq {P : DecodablePairingGroupFamily}
    {desc : P.G₀.Desc} (fromHash : Bool) {fid : List Bool} {js : List ℕ}
    (st : LHSRealState P desc) (hnd : js.Nodup)
    (hfresh : ∀ j ∈ js, lhsLookupRealHash st.hashTable fid j = none) :
    lhsRealFillTags P desc fromHash fid js st =
      (PMF.uniformOfFintype (Fin js.length → ZMod (P.G₀.order desc))).map
        (lhsFreshFillOutcome P desc fromHash fid js st) := by
  induction js generalizing st with
  | nil =>
    simp only [lhsRealFillTags]
    ext x
    rw [PMF.map_apply]
    by_cases hx : x = ([], st) <;> simp [lhsFreshFillOutcome, PMF.pure_apply, hx]
  | cons j js ih =>
    have hnd' : j ∉ js ∧ js.Nodup := List.nodup_cons.mp hnd
    have hjfresh : lhsLookupRealHash st.hashTable fid j = none :=
      hfresh j List.mem_cons_self
    dsimp only [lhsRealFillTags, lhsRealHashStep]
    rw [hjfresh, PMF.bind_map]
    have hstep := fun y => lhsRealFillTags_fresh_cons_step P desc fromHash fid j js st hnd'.1
      hfresh (fun st1 => ih st1 hnd'.2) y
    have hfun := congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order desc)))) (funext hstep)
    change (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind (fun y =>
        (lhsRealFillTags P desc fromHash fid js _).map (fun x =>
          (y • P.G₀.generator desc :: x.1, x.2))) = _
    rw [hfun]
    have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
    change _ = (PMF.uniformOfFintype (Fin (js.length + 1) → ZMod (P.G₀.order desc))).map
      (lhsFreshFillOutcome P desc fromHash fid (j :: js) st)
    relabel_uniform (Fin.consEquiv (fun _ : Fin (js.length + 1) => ZMod (P.G₀.order desc)))

/-- If `st.seenIds.any (· == fid) = false`, then `fid ∉ st.seenIds` and all tags `j < m` are
currently absent from `st.hashTable`. -/
theorem lhsLookupRealHash_eq_none_of_any_false {P : DecodablePairingGroupFamily}
    {desc : P.G₀.Desc} {m : ℕ} {st : LHSRealState P desc}
    (hinv : LHSRealHashInv P desc m st) {fid : List Bool}
    (hseen : st.seenIds.any (· == fid) = false) :
    fid ∉ st.seenIds ∧
      ∀ j ∈ List.range m, lhsLookupRealHash st.hashTable fid j = none := by
  have hfidNot : fid ∉ st.seenIds := fun hf => by
    have : st.seenIds.any (· == fid) = true := List.any_eq_true.mpr ⟨fid, hf, beq_self_eq_true _⟩
    simp [this] at hseen
  exact ⟨hfidNot, fun j _ => lhsLookupRealHash_eq_none_of_not_mem hinv hfidNot j⟩

private theorem lhsNoCollOracle_sign_preserves_inv (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (fid : List Bool) (basis : List (List ℕ))
    (st : LHSRealState P desc) (hinv : LHSRealInv P desc d m st)
    (hval : isValidBasis d m basis = true) (hseen : st.seenIds.any (· == fid) = false)
    {hs : List (P.G₀.Carrier desc)} {st1 : LHSRealState P desc}
    (h1 : (hs, st1) ∈ (lhsRealFillTags P desc false fid (List.range m) st).support) :
    LHSRealInv P desc d m { st1 with
      signedTable := (fid, basis) :: st1.signedTable
      seenIds := lhsInsertSeen fid st1.seenIds } := by
  have hfill := lhsRealFillTags_preserves_hashInv (List.range m) hinv.hashInv
    (fun j hj => by simpa using hj) h1
  obtain ⟨hfidNot, hfresh⟩ := lhsLookupRealHash_eq_none_of_any_false hinv.hashInv hseen
  -- Extract the exact newly inserted hash entries from `lhsRealFillTags_fresh_eq`.
  have h1' := h1
  rw [lhsRealFillTags_fresh_eq false st List.nodup_range hfresh,
    PMF.mem_support_map_iff] at h1'
  obtain ⟨yVec, -, hyEq⟩ := h1'
  have hst1 : st1 = (lhsFreshFillOutcome P desc false fid (List.range m) st yVec).2 :=
    (congrArg Prod.snd hyEq).symm
  have hhi2 : LHSRealHashInv P desc m { st1 with
      signedTable := (fid, basis) :: st1.signedTable
      seenIds := lhsInsertSeen fid st1.seenIds } :=
    ⟨hfill.hashInv.nodup, hfill.hashInv.idx_lt, fun e he => by
      dsimp only [lhsInsertSeen]
      split_ifs
      · exact hfill.hashInv.fid_mem e he
      · exact List.mem_cons_of_mem _ (hfill.hashInv.fid_mem e he)⟩
  -- Verify signed-table uniqueness, per-record tag coverage, and back-pointers.
  refine ⟨hhi2, List.nodup_cons.mpr ⟨?_, hfill.signedTable_eq.symm ▸ hinv.signedNodup⟩,
    fun p hp => ?_, fun e he hfh => ?_⟩
  · intro hp
    rcases List.mem_map.mp hp with ⟨p, hp', hpf⟩
    exact hfidNot (by simpa [hpf] using (hinv.signedSpec p (hfill.signedTable_eq ▸ hp')).fid_mem)
  · rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨hval, ?_, fun j hj => ?_⟩
      · dsimp only [lhsInsertSeen]
        by_cases hsf : st1.seenIds.any (· == fid) = true
        · simp only [hsf, ↓reduceIte]
          simpa [List.any_eq_true, beq_iff_eq] using hsf
        · simp [hsf]
      · rw [hst1]
        let k : Fin (List.range m).length := ⟨j, by simpa using hj⟩
        refine ⟨⟨fid, (List.range m)[k], yVec k • P.G₀.generator desc, false⟩,
          ?_, rfl, by simp [k], rfl⟩
        simp only [lhsFreshFillOutcome, List.mem_append, List.mem_reverse, List.mem_ofFn]
        exact Or.inl ⟨k, rfl⟩
    · have hspec := hinv.signedSpec p (hfill.signedTable_eq ▸ hp)
      refine ⟨hspec.validBasis, ?_, fun j hj => ?_⟩
      · have hps1 := hfill.seenIds_subset p.1 hspec.fid_mem
        dsimp only [lhsInsertSeen]
        split_ifs <;> simp [hps1]
      · obtain ⟨e, he, hf, hi, hfh⟩ := hspec.hasTag j hj
        exact ⟨e, hfill.hashTable_subset e he, hf, hi, hfh⟩
  · rcases hfill.hashTable_mem_or_new e he with he0 | ⟨hf, _, _⟩
    · obtain ⟨p, hp, hpf⟩ := hinv.hashFromSigned e he0 hfh
      exact ⟨p, List.mem_cons_of_mem _ (hfill.signedTable_eq.symm ▸ hp), hpf⟩
    · exact ⟨(fid, basis), List.mem_cons_self, hf.symm⟩

private theorem lhsNoCollOracle_hash_preserves_inv (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (fid : List Bool) (j : ℕ) (hj : j < m)
    (st : LHSRealState P desc) (hinv : LHSRealInv P desc d m st)
    {h : P.G₀.Carrier desc} {st1 : LHSRealState P desc}
    (h1 : (h, st1) ∈ (lhsRealHashStep P desc true fid j st).support) :
    LHSRealInv P desc d m st1 := by
  have r1 := lhsRealHashStep_preserves_hashInv hj hinv.hashInv h1
  refine ⟨r1.hashInv, r1.signedTable_eq ▸ hinv.signedNodup, fun sp hsp => ?_, fun e he hfh => ?_⟩
  · have hspec := hinv.signedSpec sp (r1.signedTable_eq ▸ hsp)
    refine ⟨hspec.validBasis, r1.seenIds_subset _ hspec.fid_mem, fun k hk => ?_⟩
    obtain ⟨e, he, hf, hi, hfh⟩ := hspec.hasTag k hk
    exact ⟨e, r1.hashTable_subset e he, hf, hi, hfh⟩
  · rcases r1.hashTable_mem_or_new e he with he0 | ⟨_, _, _, htrue⟩
    · obtain ⟨sp, hsp, hf⟩ := hinv.hashFromSigned e he0 hfh
      exact ⟨sp, r1.signedTable_eq ▸ hsp, hf⟩
    · simp [htrue] at hfh

/-- `lhsNoCollOracle` preserves `LHSRealInv` on every transition in its support. -/
theorem lhsNoCollOracle_preserves_inv (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) {d : ℕ} (m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (sk : ZMod (P.G₀.order desc)) :
    ∀ q st, LHSRealInv P desc d m st →
      ∀ a st', (a, st') ∈ (lhsNoCollOracle P desc d m idLen gs sk q st).support →
        LHSRealInv P desc d m st' := by
  intro q st hinv a st' hmem
  rcases lhsRealOracleStep_support_cases true P desc d m idLen gs sk q st hmem with
    h | ⟨fid, j, _, _, hlt, h1⟩ | ⟨_, heq⟩ |
    ⟨basis, fid, _, _, _, hval, hseen, h1, heq⟩
  · dsimp only at h
    exact h ▸ hinv
  · exact lhsNoCollOracle_hash_preserves_inv P desc d m fid j hlt st hinv h1
  · dsimp only at heq
    rw [heq]
    exact ⟨⟨hinv.hashInv.nodup, hinv.hashInv.idx_lt, hinv.hashInv.fid_mem⟩,
      hinv.signedNodup,
      fun p hp => ⟨(hinv.signedSpec p hp).validBasis, (hinv.signedSpec p hp).fid_mem,
        (hinv.signedSpec p hp).hasTag⟩,
      hinv.hashFromSigned⟩
  · dsimp only at heq
    rw [heq]
    exact lhsNoCollOracle_sign_preserves_inv P desc d m fid basis st hinv hval
      (hseen.resolve_left (by decide)) h1

end Cslib.Crypto.LinearHomomorphicSig
