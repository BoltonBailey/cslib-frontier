/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security.Game
public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security.Reduction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Exact simulator coupling and reversal invariance for BFKW09 co-CDH reduction

Establishes the two exact-distribution simulation equivalences linking the collision-free real
oracle `lhsNoCollOracle` to the exact-sampling co-CDH simulator `lhsSimExactOracle`:

1. **Observable-state reversal invariance (`runWith_lhsSimRevExact_obs_eq`):** reversing the order
   of `Sign`-query hash-table insertions (`lhsSimRevExactOracle` vs `lhsSimExactOracle`) preserves
   the observable state projection `lhsSimToObs` (lookup map, signed table, seen IDs, collision
   flag), because every `(fid, idx)` key inserted by the simulator is unique (`LHSSimHashInv`).
2. **Real-to-simulator coupling (`runWith_lhsNoColl_simRev`):** under the relational coupling
   `lhsRealRelate` and caller specification `LHSCallerSpec`, `lhsNoCollOracle` simulates
   `lhsSimRevExactOracle` identically on every `Hash` and `Sign` query.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.lhsDlog`: discrete logarithm in `P.G₀` base `P.G₀.generator`.
* `Cslib.Crypto.LinearHomomorphicSig.LHSSimObsState`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsSimToObs`: observable projection of `LHSSimState`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsSimExactSample`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsSimRevExactOracle`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsSimExactOracle`: exact uniform-exponent simulator oracles.
* `Cslib.Crypto.LinearHomomorphicSig.lhsRealHTToSim`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsRealSignedEntryOf`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsSimStateOfReal`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsRealRelate`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSCallerSpec`: relational coupling from real to simulated
  oracle states.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.runWith_lhsSimRevExact_obs_eq`: forward and reversed exact
  simulator oracles induce identical observable output distributions.
* `Cslib.Crypto.LinearHomomorphicSig.runWith_lhsNoColl_simRev`: exact simulation of
  `lhsSimRevExactOracle` by `lhsNoCollOracle` through `lhsRealRelate`.

## Implementation notes

`lhsSimExactSample` returns `PMF LHSSimSample` (reusing the named record from `Reduction.lean`)
rather than a bare 4-tuple, eliminating positional `.2.2.1`/`.2.2.2` projections across the
simulation and closeness modules. The simulator hash-table invariant `LHSSimHashInv` is a
`Prop`-valued `structure` mirroring `LHSRealHashInv`, and `lhsSimStateOfReal` factors the common
record assembly used throughout the coupling and extraction proofs.

## References

* D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*, PKC 2009, Section 4.1 (`NCS_1`, Theorem 1).
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Probability OracleComp Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Discrete logarithm and observable-state equivalence for the exact simulator -/

/-- Discrete logarithm of `h : P.G₀.Carrier desc` with respect to `P.G₀.generator desc`. -/
noncomputable def lhsDlog (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (h : P.G₀.Carrier desc) : ZMod (P.G₀.order desc) :=
  (P.G₀.smul_generator_surjective desc h).choose

/-- Defining property of `lhsDlog`: `lhsDlog P desc h • g₀ = h`. -/
theorem lhsDlog_spec (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (h : P.G₀.Carrier desc) :
    lhsDlog P desc h • P.G₀.generator desc = h :=
  (P.G₀.smul_generator_surjective desc h).choose_spec

private theorem smul_eq_lhsDlog (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {x : ZMod (P.G₀.order desc)} {h : P.G₀.Carrier desc}
    (hx : x • P.G₀.generator desc = h) : x = lhsDlog P desc h :=
  P.G₀.smul_generator_injective desc (hx.trans (lhsDlog_spec P desc h).symm)

private theorem isEmpty_filter_iff_find?_eq_none {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).isEmpty = true ↔ l.find? p = none := by
  rw [← List.head?_filter]
  cases l.filter p <;> simp

/-- Observable projection of `LHSSimState`, replacing the hash table list by its first-match
lookup function. -/
structure LHSSimObsState where
  /-- First-match lookup map `(fid, idx) ↦ Option LHSHashWordEntry`. -/
  hashMap : List Bool → ℕ → Option LHSHashWordEntry
  /-- Signed basis records. -/
  signedTable : List LHSSignedWordEntry
  /-- Seen file identifiers. -/
  seenIds : List (List Bool)
  /-- Collision abort flag. -/
  collided : Bool

/-- Project a concrete `LHSSimState` to its observable view `LHSSimObsState`. -/
@[expose] def lhsSimToObs (st : LHSSimState) : LHSSimObsState where
  hashMap fid j := (lhsLookupSimHash st.hashTable fid j).head?
  signedTable := st.signedTable
  seenIds := st.seenIds
  collided := st.collided

private def lhsSimObsUpdate (m : ℕ) (fid : List Bool)
    (entries : List LHSHashWordEntry) (base : List Bool → ℕ → Option LHSHashWordEntry) :
    List Bool → ℕ → Option LHSHashWordEntry :=
  fun fid' j' => if fid' = fid ∧ j' < m then
    (entries.find? fun e => decide (e.fid = fid') && decide (e.idx = j'))
  else base fid' j'

private def lhsSimObsStep (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ) (c : LHSSimCaller P)
    (req : Bool × List Bool)
    (st : LHSSimObsState) (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) :
    List Bool × LHSSimObsState :=
  let m := tagDim c.secParam
  let q := P.G₀.order c.desc
  if st.collided then ([], st)
  else if req.1 then
    (lhsHashReqDecoder.decode req.2).elim ([], st) fun p =>
      if p.2 < m then
        match st.hashMap p.1 p.2 with
        | none =>
          let cv := modOrder q r1
          let cg := modOrder q r2
          let hWord := lhsHashWordOfExps P c.desc c.v₀Word cv cg
          let e : LHSHashWordEntry := ⟨p.1, p.2, cv, cg, hWord⟩
          let hm' := fun fid' j' => if fid' = p.1 ∧ j' = p.2 then some e else st.hashMap fid' j'
          (hWord, { st with hashMap := hm', seenIds := lhsInsertSeen p.1 st.seenIds })
        | some e => (e.elemWord, st)
      else ([], st)
  else
    (lhsSignReqDecoder.decode req.2).elim ([], st) fun basis =>
      if isValidBasis c.gensEnc.length m basis then
        if st.seenIds.any (· == fid) then ([], { st with collided := true })
        else
          let (hEntries, sigs) := lhsSimSignEntries P c fid basis μs
          let hm' := lhsSimObsUpdate m fid hEntries st.hashMap
          let st' : LHSSimObsState :=
            { hashMap := hm'
              signedTable := ⟨fid, basis, sigs⟩ :: st.signedTable
              seenIds := lhsInsertSeen fid st.seenIds
              collided := st.collided }
          (encLHSWordBasisSig ⟨fid, sigs⟩, st')
      else ([], st)

/-- Hash-table uniqueness and seen-identifier invariant for `LHSSimState`. -/
private structure LHSSimHashInv (m : ℕ) (st : LHSSimState) : Prop where
  nodup : (st.hashTable.map fun e => (e.fid, e.idx)).Nodup
  idx_lt : ∀ e ∈ st.hashTable, e.idx < m
  fid_mem : ∀ e ∈ st.hashTable, e.fid ∈ st.seenIds

/-- Exact uniform-exponent randomness sample for one simulator oracle call. -/
@[expose] noncomputable def lhsSimExactSample (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (c : LHSSimCaller P) : PMF LHSSimSample :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).bind fun r1 =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).bind fun r2 =>
      (lhsSampleId (idLen c.secParam)).bind fun fid =>
        (PMF.uniformOfFintype (Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc))).map
          fun μs => ⟨r1.val, r2.val, fid, List.ofFn fun j => (μs j).val⟩

private theorem mem_support_lhsSimExactSample {tagDim idLen : ℕ → ℕ}
    {P : DecodablePairingGroupFamily} {c : LHSSimCaller P} {r : LHSSimSample}
    (hr : r ∈ (lhsSimExactSample P tagDim idLen c).support) :
    r.mus.length = tagDim c.secParam := by
  dsimp only [lhsSimExactSample] at hr
  supp_cases hr
  simp

/-- Exact simulator oracle inserting `Sign`-query hash entries in reversed order. -/
@[expose] noncomputable def lhsSimRevExactOracle (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (c : LHSSimCaller P) :
    Bool × List Bool → StateT LHSSimState PMF (List Bool) :=
  fun req st =>
    (lhsSimExactSample P tagDim idLen c).map fun r =>
      lhsSimGenStep tagDim P c true req st r.r1 r.r2 r.fid r.mus

/-- Exact simulator oracle inserting `Sign`-query hash entries in forward order. -/
@[expose] noncomputable def lhsSimExactOracle (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (c : LHSSimCaller P) :
    Bool × List Bool → StateT LHSSimState PMF (List Bool) :=
  fun req st =>
    (lhsSimExactSample P tagDim idLen c).map fun r =>
      lhsSimStep tagDim P c req st r.r1 r.r2 r.fid r.mus

private noncomputable def lhsSimObsOracle (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (c : LHSSimCaller P) :
    Bool × List Bool → StateT LHSSimObsState PMF (List Bool) :=
  fun req st =>
    (lhsSimExactSample P tagDim idLen c).map fun r =>
      lhsSimObsStep P tagDim c req st r.r1 r.r2 r.fid r.mus

private theorem lhsSimGenStep_hash_preserves_inv (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (c : LHSSimCaller P) (rev : Bool) (payload : List Bool)
    (st : LHSSimState) (hc : st.collided = false) (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ)
    (hinv : LHSSimHashInv (tagDim c.secParam) st) :
    LHSSimHashInv (tagDim c.secParam)
      (lhsSimGenStep tagDim P c rev (true, payload) st r1 r2 fid μs).2 := by
  dsimp only [Function.comp_def, lhsSimGenStep]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsHashReqDecoder.decode payload with
  | none => exact hinv
  | some p =>
    dsimp only [Option.elim]
    split_ifs with hlt his
    · refine ⟨List.nodup_cons.mpr ⟨?_, hinv.nodup⟩, fun e he => ?_, fun e he => ?_⟩
      · simp only [List.mem_map, Prod.mk.injEq, not_exists, not_and]
        intro e he hfid hidx
        have := List.find?_eq_none.mp ((isEmpty_filter_iff_find?_eq_none _ _).mp his) e he
        simp [hfid, hidx] at this
      · exact (List.mem_cons.mp he).elim (fun h => h ▸ hlt) (hinv.idx_lt e)
      · rcases List.mem_cons.mp he with rfl | he
        · dsimp only [lhsInsertSeen]
          split_ifs with hs <;> simp_all [List.any_eq_true]
        · have hs := hinv.fid_mem e he
          dsimp only [lhsInsertSeen]
          split_ifs <;> simp [hs]
    · exact hinv
    · exact hinv

private theorem lhsSimSignEntries_key_spec (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (fid : List Bool) (basis : List (List ℕ)) (μs : List ℕ) (m : ℕ)
    (hbas : basis.length = m) (hμ : μs.length = m) :
    ((lhsSimSignEntries P c fid basis μs).1.map fun e => (e.fid, e.idx)).Nodup ∧
      ∀ e ∈ (lhsSimSignEntries P c fid basis μs).1, e.fid = fid ∧ e.idx < m := by
  dsimp only [lhsSimSignEntries]
  refine ⟨?_, ?_⟩
  · have hnd2 : (((basis.zip μs).zipIdx).map Prod.snd).Nodup := by
      have hseq : ((basis.zip μs).zipIdx).map Prod.snd = List.range (basis.zip μs).length := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_range]
      rw [hseq]
      exact List.nodup_range
    have hfun : (fun e : LHSHashWordEntry => (e.fid, e.idx)) ∘
        (fun (((row, μ), j) : (List ℕ × ℕ) × ℕ) => (⟨fid, j, 0, 0, P.G₀.add (c.desc, P.G₀.smul
          (c.desc, μ, P.G₀.encode c.desc (P.G₀.generator c.desc)),
          lhsNegWord₀ P c.desc (wordLinearComb₀ P c.desc row c.gensEnc))⟩ :
          LHSHashWordEntry)) = (fun j => (fid, j)) ∘ Prod.snd := rfl
    rw [List.map_map, hfun, ← List.map_map]
    exact hnd2.map fun _ _ h => (Prod.mk.inj h).2
  · intro e he
    simp only [List.mem_map] at he
    rcases he with ⟨⟨⟨_, _⟩, j⟩, hmem, rfl⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, heq⟩
    have hje := congrArg Prod.snd heq
    simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, List.length_zip, hbas, hμ,
      min_self] at hk hje
    exact ⟨rfl, by simpa [← hje] using hk⟩

private theorem perm_if_reverse {α : Type*} (rev : Bool) (l : List α) :
    (if rev then l.reverse else l).Perm l := by
  cases rev <;> simp [List.reverse_perm]

private theorem lhsSimGenStep_sign_preserves_inv (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (rev : Bool) (payload : List Bool)
    (st : LHSSimState) (hc : st.collided = false) (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ)
    (hμ : μs.length = tagDim c.secParam) (hinv : LHSSimHashInv (tagDim c.secParam) st) :
    LHSSimHashInv (tagDim c.secParam)
      (lhsSimGenStep tagDim P c rev (false, payload) st r1 r2 fid μs).2 := by
  dsimp only [Function.comp_def, lhsSimGenStep]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsSignReqDecoder.decode payload with
  | none => exact hinv
  | some basis =>
    dsimp only [Option.elim]
    by_cases hval : isValidBasis c.gensEnc.length (tagDim c.secParam) basis = true
    · by_cases hseen : st.seenIds.any (· == fid) = true
      · simp only [hval, ↓reduceIte, hseen]
        exact ⟨hinv.nodup, hinv.idx_lt, hinv.fid_mem⟩
      · -- Fresh `fid`: verify key disjointness and membership bounds for the prepended block.
        simp only [hval, ↓reduceIte, hseen, Bool.false_eq_true]
        have hbas : basis.length = tagDim c.secParam :=
          (by simpa [isValidBasis, Bool.and_eq_true] using hval :
            basis.length = tagDim c.secParam ∧ _).1
        obtain ⟨hkeysND, hkeySpec⟩ :=
          lhsSimSignEntries_key_spec P c fid basis μs (tagDim c.secParam) hbas hμ
        have hfidNot : fid ∉ st.seenIds := by
          simpa [List.any_eq_true, beq_iff_eq] using hseen
        let blk := if rev then (lhsSimSignEntries P c fid basis μs).1.reverse
          else (lhsSimSignEntries P c fid basis μs).1
        have hperm : blk.Perm (lhsSimSignEntries P c fid basis μs).1 := perm_if_reverse rev _
        have hmemBlk : ∀ e ∈ blk, e ∈ (lhsSimSignEntries P c fid basis μs).1 :=
          fun _ he => hperm.subset he
        have hpermND : (blk.map fun e => (e.fid, e.idx)).Nodup :=
          (hperm.map _).nodup_iff.mpr hkeysND
        refine ⟨?_, fun e he => ?_, fun e he => ?_⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨hpermND, hinv.nodup, fun x hx y hy hxy => ?_⟩
          rcases List.mem_map.mp hx with ⟨ex, hex, rfl⟩
          rcases List.mem_map.mp hy with ⟨ey, hey, rfl⟩
          have hfidEq : ey.fid = fid :=
            (congrArg Prod.fst hxy).symm.trans (hkeySpec ex (hmemBlk ex hex)).1
          exact absurd (hfidEq ▸ hinv.fid_mem ey hey) hfidNot
        · exact (List.mem_append.mp he).elim (fun h => (hkeySpec e (hmemBlk e h)).2) (hinv.idx_lt e)
        · dsimp only [lhsInsertSeen]
          simp only [hseen, Bool.false_eq_true, ↓reduceIte]
          exact (List.mem_append.mp he).elim
            (fun h => (hkeySpec e (hmemBlk e h)).1 ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ (hinv.fid_mem e h))
    · simp only [hval, Bool.false_eq_true, ↓reduceIte]
      exact hinv

private theorem lhsSimGenStep_preserves_inv (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (rev : Bool) (req : Bool × List Bool) (st : LHSSimState)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) (hμ : μs.length = tagDim c.secParam)
    (hinv : LHSSimHashInv (tagDim c.secParam) st) :
    LHSSimHashInv (tagDim c.secParam)
      (lhsSimGenStep tagDim P c rev req st r1 r2 fid μs).2 := by
  rcases hc : st.collided with _ | _
  · rcases req with ⟨_ | _, payload⟩
    · exact lhsSimGenStep_sign_preserves_inv P tagDim c rev payload st hc r1 r2 fid μs hμ hinv
    · exact lhsSimGenStep_hash_preserves_inv P tagDim c rev payload st hc r1 r2 fid μs hinv
  · simp only [lhsSimGenStep, hc, ↓reduceIte]
    exact hinv

private theorem find?_perm_of_nodup {α β : Type*} (key : α → β)
    (p : α → Bool) (hp : ∀ a b, p a = true → p b = true → key a = key b) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → (l₁.map key).Nodup → l₁.find? p = l₂.find? p := by
  intro l₁ l₂ hperm hnd
  rw [← List.head?_filter, ← List.head?_filter]
  have hfperm : (l₁.filter p).Perm (l₂.filter p) := hperm.filter p
  have hfnd : ((l₁.filter p).map key).Nodup := hnd.sublist (List.filter_sublist.map key)
  cases h : l₁.filter p with
  | nil =>
    rw [h] at hfperm
    simp [hfperm.symm.eq_nil]
  | cons a as =>
    cases as with
    | nil =>
      rw [h] at hfperm
      have heq : l₂.filter p = [a] := hfperm.symm.eq_singleton
      simp [heq]
    | cons b bs =>
      exfalso
      rw [h, List.map_cons, List.map_cons, List.nodup_cons] at hfnd
      have ha : p a = true := (List.mem_filter.mp (h ▸ List.mem_cons_self)).2
      have hb : p b = true := (List.mem_filter.mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
      exact hfnd.1 (by simp [hp a b ha hb])

private theorem lhsSimObsUpdate_sign_spec (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (rev : Bool) (st : LHSSimState) (fid : List Bool) (basis : List (List ℕ)) (μs : List ℕ)
    (m : ℕ) (hbas : basis.length = m) (hμ : μs.length = m) :
    (fun fid' j' => (lhsLookupSimHash
        ((if rev then (lhsSimSignEntries P c fid basis μs).1.reverse
          else (lhsSimSignEntries P c fid basis μs).1) ++ st.hashTable)
        fid' j').head?) =
      lhsSimObsUpdate m fid (lhsSimSignEntries P c fid basis μs).1
        (lhsSimToObs st).hashMap := by
  funext fid' j'
  dsimp only [lhsSimObsUpdate, lhsSimToObs, lhsLookupSimHash]
  rw [List.head?_filter, List.head?_filter, List.find?_append]
  obtain ⟨hkeysND, hkeySpec⟩ := lhsSimSignEntries_key_spec P c fid basis μs m hbas hμ
  let blk := if rev then (lhsSimSignEntries P c fid basis μs).1.reverse
    else (lhsSimSignEntries P c fid basis μs).1
  have hperm : blk.Perm (lhsSimSignEntries P c fid basis μs).1 := perm_if_reverse rev _
  by_cases hf : fid' = fid ∧ j' < m
  · -- Matching `(fid, j' < m)`: lookup hits the new block regardless of reversal.
    simp only [hf]
    rcases hf with ⟨rfl, hj'⟩
    have hnd : (blk.map fun e => (e.fid, e.idx)).Nodup := (hperm.map _).nodup_iff.mpr hkeysND
    rw [find?_perm_of_nodup (fun e : LHSHashWordEntry => (e.fid, e.idx))
      (fun e => decide (e.fid = fid') && decide (e.idx = j'))
      (fun a b ha hb => by simp_all) hperm hnd]
    cases hne : ((lhsSimSignEntries P c fid' basis μs).1.find?
        fun e => decide (e.fid = fid') && decide (e.idx = j')) with
    | some e => simp
    | none =>
      exfalso
      have hm1 : (basis.zip μs).length = m := by simp [hbas, hμ]
      let rowp := (basis.zip μs)[j']
      have hmem : (rowp, j') ∈ (basis.zip μs).zipIdx :=
        List.mem_iff_getElem.mpr ⟨j', by simp [hm1, hj'], by simp [rowp]⟩
      have heIn : (⟨fid', j', 0, 0, P.G₀.add (c.desc, P.G₀.smul (c.desc, rowp.2,
          P.G₀.encode c.desc (P.G₀.generator c.desc)),
          lhsNegWord₀ P c.desc (wordLinearComb₀ P c.desc rowp.1 c.gensEnc))⟩ :
          LHSHashWordEntry) ∈ (lhsSimSignEntries P c fid' basis μs).1 :=
        List.mem_map.mpr ⟨(rowp, j'), hmem, rfl⟩
      have := List.find?_eq_none.mp hne _ heIn
      simp at this
  · -- Non-matching `(fid', j')`: lookup skips the new block and delegates to `st.hashTable`.
    simp only [hf]
    have hnone1 : (blk.find? fun e => decide (e.fid = fid') && decide (e.idx = j')) = none := by
      rw [List.find?_eq_none]
      intro e he hmatch
      have he' : e ∈ (lhsSimSignEntries P c fid basis μs).1 := hperm.subset he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
      exact hf ⟨hmatch.1 ▸ (hkeySpec e he').1, hmatch.2 ▸ (hkeySpec e he').2⟩
    simp [blk, hnone1]

private theorem lhsSimGenStep_sign_toObs (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (rev : Bool) (payload : List Bool) (st : LHSSimState)
    (hc : st.collided = false) (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ)
    (hμ : μs.length = tagDim c.secParam) :
    ((lhsSimGenStep tagDim P c rev (false, payload) st r1 r2 fid μs).1,
        lhsSimToObs (lhsSimGenStep tagDim P c rev (false, payload) st r1 r2 fid μs).2) =
      lhsSimObsStep P tagDim c (false, payload) (lhsSimToObs st) r1 r2 fid μs := by
  dsimp only [lhsSimGenStep, lhsSimObsStep, lhsSimToObs]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsSignReqDecoder.decode payload with
  | none =>
    dsimp only [Option.elim]
    simp [hc]
  | some basis =>
    dsimp only [Option.elim]
    by_cases hval : isValidBasis c.gensEnc.length (tagDim c.secParam) basis = true
    · simp only [hval, ↓reduceIte]
      by_cases hseen : st.seenIds.any (· == fid) = true
      · simp [hseen]
      · have hsf : st.seenIds.any (· == fid) = false := Bool.eq_false_iff.mpr hseen
        have hbas : basis.length = tagDim c.secParam :=
          (by simpa [isValidBasis, Bool.and_eq_true] using hval :
            basis.length = tagDim c.secParam ∧ _).1
        have hmap := lhsSimObsUpdate_sign_spec P c rev st fid basis μs (tagDim c.secParam) hbas hμ
        simp only [lhsSimToObs] at hmap
        simp [hsf, hmap]
    · simp [hval, hc]

private theorem lhsSimGenStep_hash_toObs (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (rev : Bool) (payload : List Bool) (st : LHSSimState)
    (hc : st.collided = false) (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) :
    ((lhsSimGenStep tagDim P c rev (true, payload) st r1 r2 fid μs).1,
        lhsSimToObs (lhsSimGenStep tagDim P c rev (true, payload) st r1 r2 fid μs).2) =
      lhsSimObsStep P tagDim c (true, payload) (lhsSimToObs st) r1 r2 fid μs := by
  dsimp only [lhsSimGenStep, lhsSimObsStep, lhsSimToObs]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsHashReqDecoder.decode payload with
  | none =>
    dsimp only [Option.elim]
    simp [hc]
  | some p =>
    dsimp only [Option.elim]
    by_cases hlt : p.2 < tagDim c.secParam
    · simp only [hlt, ↓reduceIte]
      have hnone : (lhsLookupSimHash st.hashTable p.1 p.2).head? = none ↔
          (lhsLookupSimHash st.hashTable p.1 p.2).isEmpty = true := by
        cases lhsLookupSimHash st.hashTable p.1 p.2 <;> simp
      cases hm : (lhsSimToObs st).hashMap p.1 p.2 with
      | none =>
        have hm' : (lhsLookupSimHash st.hashTable p.1 p.2).head? = none := hm
        have his : (lhsLookupSimHash st.hashTable p.1 p.2).isEmpty = true := hnone.mp hm'
        have hmap : (fun fid' j' => (lhsLookupSimHash
            (⟨p.1, p.2, modOrder (P.G₀.order c.desc) r1, modOrder (P.G₀.order c.desc) r2,
              lhsHashWordOfExps P c.desc c.v₀Word (modOrder (P.G₀.order c.desc) r1)
                (modOrder (P.G₀.order c.desc) r2)⟩ :: st.hashTable) fid' j').head?) =
            fun fid' j' => if fid' = p.1 ∧ j' = p.2 then
              some ⟨p.1, p.2, modOrder (P.G₀.order c.desc) r1, modOrder (P.G₀.order c.desc) r2,
                lhsHashWordOfExps P c.desc c.v₀Word (modOrder (P.G₀.order c.desc) r1)
                  (modOrder (P.G₀.order c.desc) r2)⟩
            else (lhsLookupSimHash st.hashTable fid' j').head? := by
          funext fid' j'
          dsimp only [lhsLookupSimHash]
          rw [List.head?_filter, List.find?_cons]
          by_cases hp : fid' = p.1 ∧ j' = p.2
          · simp [hp]
          · have hne : (decide (p.1 = fid') && decide (p.2 = j')) = false :=
              Bool.eq_false_iff.mpr fun h => by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                exact hp ⟨h.1.symm, h.2.symm⟩
            simp [hp, hne]
        simp [his, hm', hmap]
      | some e =>
        have hm' : (lhsLookupSimHash st.hashTable p.1 p.2).head? = some e := hm
        have his : (lhsLookupSimHash st.hashTable p.1 p.2).isEmpty = false := by
          cases hlu : lhsLookupSimHash st.hashTable p.1 p.2 <;> simp_all
        simp [his, hm', hc]
    · simp [hlt, hc]

private theorem lhsSimGenStep_toObs (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (rev : Bool) (req : Bool × List Bool) (st : LHSSimState)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) (hμ : μs.length = tagDim c.secParam) :
    ((lhsSimGenStep tagDim P c rev req st r1 r2 fid μs).1,
        lhsSimToObs (lhsSimGenStep tagDim P c rev req st r1 r2 fid μs).2) =
      lhsSimObsStep P tagDim c req (lhsSimToObs st) r1 r2 fid μs := by
  rcases hc : st.collided with _ | _
  · rcases req with ⟨_ | _, payload⟩
    · exact lhsSimGenStep_sign_toObs P tagDim c rev payload st hc r1 r2 fid μs hμ
    · exact lhsSimGenStep_hash_toObs P tagDim c rev payload st hc r1 r2 fid μs
  · simp [lhsSimGenStep, lhsSimObsStep, hc, lhsSimToObs]

private theorem runWith_lhsSimGenExact_obs (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (c : LHSSimCaller P) (rev : Bool)
    (prog : FunctionOracleComp Bool LHSWordForgery) :
    (ProbOracleComp.runWith (fun req st => (lhsSimExactSample P tagDim idLen c).map fun r =>
        lhsSimGenStep tagDim P c rev req st r.r1 r.r2 r.fid r.mus)
        prog ⟨[], [], [], false⟩).map (fun x => (x.1, lhsSimToObs x.2)) =
      ProbOracleComp.runWith (lhsSimObsOracle P tagDim idLen c) prog
        (lhsSimToObs ⟨[], [], [], false⟩) := by
  have h := ProbOracleComp.runWith_simulation_of_invariant
    (fun req st => (lhsSimExactSample P tagDim idLen c).map fun r =>
      lhsSimGenStep tagDim P c rev req st r.r1 r.r2 r.fid r.mus)
    (lhsSimObsOracle P tagDim idLen c)
    (fun st => PMF.pure (lhsSimToObs st))
    (LHSSimHashInv (tagDim c.secParam))
    (fun q st hinv a st' hx => by
      supp_cases hx with ⟨r, hr, ha⟩
      have heq : (lhsSimGenStep tagDim P c rev q st r.r1 r.r2 r.fid r.mus).2 = st' :=
        congrArg Prod.snd ha
      exact heq ▸ lhsSimGenStep_preserves_inv P tagDim c rev q st r.r1 r.r2 r.fid r.mus
        (mem_support_lhsSimExactSample hr) hinv)
    (fun q st _ => by
      simp only [pmf_norm, lhsSimObsOracle]
      exact Cslib.Probability.PMF.map_congr_on_support (lhsSimExactSample P tagDim idLen c) _ _
        fun r hr => lhsSimGenStep_toObs P tagDim c rev q st r.r1 r.r2 r.fid r.mus
          (mem_support_lhsSimExactSample hr))
    prog ⟨[], [], [], false⟩
    ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  simp only [pmf_norm] at h
  exact h

/-- Reversing `Sign`-query hash insertions does not change the observable output distribution of
running `prog` against the exact simulator oracle. -/
theorem runWith_lhsSimRevExact_obs_eq {P : DecodablePairingGroupFamily} (tagDim idLen : ℕ → ℕ)
    (c : LHSSimCaller P) (prog : FunctionOracleComp Bool LHSWordForgery) :
    (ProbOracleComp.runWith (lhsSimRevExactOracle P tagDim idLen c) prog ⟨[], [], [], false⟩).map
        (fun x => (x.1, lhsSimToObs x.2)) =
      (ProbOracleComp.runWith (lhsSimExactOracle P tagDim idLen c) prog ⟨[], [], [], false⟩).map
        (fun x => (x.1, lhsSimToObs x.2)) :=
  (runWith_lhsSimGenExact_obs P tagDim idLen c true prog).trans
    (runWith_lhsSimGenExact_obs P tagDim idLen c false prog).symm

/-! ### Relational coupling between `lhsNoCollOracle` and `lhsSimRevExactOracle` -/

private theorem lhsSimRevExactOracle_hash (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (c : LHSSimCaller P) (payload : List Bool) (st : LHSSimState) :
    lhsSimRevExactOracle P tagDim idLen c (true, payload) st =
      (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).bind fun r1 =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).map fun r2 =>
          lhsSimGenStep tagDim P c true (true, payload) st r1.val r2.val [] [] := by
  dsimp only [lhsSimRevExactOracle, lhsSimExactSample]
  have hind : ∀ r1 r2 fid (μs : Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc)),
      lhsSimGenStep tagDim P c true (true, payload) st r1 r2 fid
        (List.ofFn fun j => (μs j).val) =
      lhsSimGenStep tagDim P c true (true, payload) st r1 r2 [] [] := fun _ _ _ _ => by
    cases hc : st.collided <;> simp [lhsSimGenStep, hc]
  simp only [pmf_norm, hind, PMF.map, PMF.bind_const]

private theorem lhsSimRevExactOracle_sign (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (c : LHSSimCaller P) (payload : List Bool) (st : LHSSimState) :
    lhsSimRevExactOracle P tagDim idLen c (false, payload) st =
      (lhsSampleId (idLen c.secParam)).bind fun fid =>
        (PMF.uniformOfFintype (Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc))).map
          fun μs => lhsSimGenStep tagDim P c true (false, payload) st 0 0 fid
            (List.ofFn fun j => (μs j).val) := by
  dsimp only [lhsSimRevExactOracle, lhsSimExactSample]
  have hind : ∀ r1 r2 fid μs,
      lhsSimGenStep tagDim P c true (false, payload) st r1 r2 fid μs =
        lhsSimGenStep tagDim P c true (false, payload) st 0 0 fid μs := fun _ _ _ _ => by
    cases hc : st.collided <;> simp [lhsSimGenStep, hc]
  simp only [pmf_norm, hind, PMF.bind_const]

/-- Randomized translation of a real hash table into a simulator hash table, sampling fresh
`v₀`-exponents `cv` for `Hash`-allocated entries and `(0, 0)` for `Sign`-allocated entries. -/
@[expose] noncomputable def lhsRealHTToSim (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (β : ZMod (P.G₀.order desc)) :
    List (LHSRealHashEntry P desc) → PMF (List LHSHashWordEntry)
  | [] => PMF.pure []
  | e :: es =>
    if e.fromHash then
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun cv =>
        (lhsRealHTToSim P desc β es).map fun rest =>
          let cg := lhsDlog P desc e.elem - cv * β
          ⟨e.fid, e.idx, cv.val, cg.val, P.G₀.encode desc e.elem⟩ :: rest
    else
      (lhsRealHTToSim P desc β es).map fun rest =>
        ⟨e.fid, e.idx, 0, 0, P.G₀.encode desc e.elem⟩ :: rest

/-- Translate a real signed-basis record `(fid, basis)` into a simulator `LHSSignedWordEntry`
using the real signing key `sk` and hash table `ht`. -/
@[expose] noncomputable def lhsRealSignedEntryOf (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (sk : ZMod (P.G₀.order desc)) (ht : List (LHSRealHashEntry P desc))
    (p : List Bool × List (List ℕ)) : LHSSignedWordEntry :=
  let B := toBasis (q := P.G₀.order desc) d m p.2
  let sigs := List.ofFn fun j : Fin m =>
    let h := match lhsLookupRealHash ht p.1 j.val with
      | some e => e.elem
      | none => 0
    P.G₀.encode desc (sk • (∑ i : Fin d, B j i • gs i + h))
  ⟨p.1, p.2, sigs⟩

/-- Assemble a simulator state from real state `st` and a translated simulator hash table
`simHT`. -/
@[expose] noncomputable def lhsSimStateOfReal (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (sk : ZMod (P.G₀.order desc)) (st : LHSRealState P desc)
    (simHT : List LHSHashWordEntry) : LHSSimState where
  hashTable := simHT
  signedTable := st.signedTable.map (lhsRealSignedEntryOf P desc d m gs sk st.hashTable)
  seenIds := st.seenIds
  collided := st.collided

/-- Relational coupling distribution from a real oracle state `st` to a simulator state. -/
@[expose] noncomputable def lhsRealRelate (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk β : ZMod (P.G₀.order desc))
    (st : LHSRealState P desc) : PMF LHSSimState :=
  (lhsRealHTToSim P desc β st.hashTable).map (lhsSimStateOfReal P desc d m gs sk st)

/-- Consistency specification linking a simulator caller `c` to challenge exponents `(α, β)` and
data generators `gs`. -/
structure LHSCallerSpec (P : DecodablePairingGroupFamily) (d m : ℕ) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) : Prop where
  /-- Caller security parameter matches tag dimension `m`. -/
  hm : tagDim c.secParam = m
  /-- `u₀Word` encodes `α • g₀`. -/
  hu₀ : c.u₀Word = P.G₀.encode c.desc (α • P.G₀.generator c.desc)
  /-- `u₁Word` encodes `α • g₁`. -/
  hu₁ : c.u₁Word = P.G₁.encode c.desc (α • P.G₁.generator c.desc)
  /-- `v₀Word` encodes `β • g₀`. -/
  hv₀ : c.v₀Word = P.G₀.encode c.desc (β • P.G₀.generator c.desc)
  /-- Length of `aList` equals `d`. -/
  haLen : c.aList.length = d
  /-- Length of `bList` equals `d`. -/
  hbLen : c.bList.length = d
  /-- Length of `gensEnc` equals `d`. -/
  hgensLen : c.gensEnc.length = d
  /-- Each encoded generator `gensEnc[i]` equals `encode (gs i)`. -/
  hgens : ∀ i : Fin d, c.gensEnc.getD i.val [] = P.G₀.encode c.desc (gs i)
  /-- Each generator `gs i` equals `a_i • (β • g₀) + b_i • g₀`. -/
  hgs : ∀ i : Fin d, gs i =
    (c.aList.getD i.val 0 : ZMod (P.G₀.order c.desc)) • (β • P.G₀.generator c.desc) +
      (c.bList.getD i.val 0 : ZMod (P.G₀.order c.desc)) • P.G₀.generator c.desc

/-- Every translated hash table in `(lhsRealHTToSim P desc β ht).support` preserves `(fid, idx,
encode elem)` entrywise. -/
theorem lhsRealHTToSim_spec {P : DecodablePairingGroupFamily} {desc : P.G₀.Desc}
    {β : ZMod (P.G₀.order desc)} :
    ∀ {ht : List (LHSRealHashEntry P desc)} {simHT : List LHSHashWordEntry},
      simHT ∈ (lhsRealHTToSim P desc β ht).support →
      (simHT.map fun w => (w.fid, w.idx, w.elemWord)) =
        ht.map fun e => (e.fid, e.idx, P.G₀.encode desc e.elem)
  | [], _, h => by
    supp_cases h [lhsRealHTToSim]
    rfl
  | e :: es, simHT, h => by
    dsimp only [lhsRealHTToSim] at h
    split_ifs at h
    · supp_cases h with ⟨_, rest, hr, rfl⟩
      simp only [List.map_cons, lhsRealHTToSim_spec hr]
    · supp_cases h with ⟨rest, hr, rfl⟩
      simp only [List.map_cons, lhsRealHTToSim_spec hr]

private theorem lhsRealHTToSim_append_noHash (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (β : ZMod (P.G₀.order desc)) (xs ht : List (LHSRealHashEntry P desc)) :
    (∀ e ∈ xs, e.fromHash = false) →
    lhsRealHTToSim P desc β (xs ++ ht) =
      (lhsRealHTToSim P desc β ht).map fun rest =>
        (xs.map fun e =>
          (⟨e.fid, e.idx, 0, 0, P.G₀.encode desc e.elem⟩ : LHSHashWordEntry)) ++ rest := by
  induction xs with
  | nil =>
    intro _
    change lhsRealHTToSim P desc β ht =
      (lhsRealHTToSim P desc β ht).map fun rest => rest
    exact (PMF.bind_pure (lhsRealHTToSim P desc β ht)).symm
  | cons x xs ih =>
    intro hxs
    have hx : x.fromHash = false := hxs x List.mem_cons_self
    dsimp only [List.cons_append, lhsRealHTToSim]
    simp only [hx, Bool.false_eq_true, ↓reduceIte,
      ih fun e he => hxs e (List.mem_cons_of_mem _ he), PMF.map_comp]
    rfl

/-- Lookups in a translated simulator hash table agree in emptiness and encoded element with
lookups in the underlying real hash table. -/
theorem lhsLookupSimHash_htToSim {P : DecodablePairingGroupFamily} {desc : P.G₀.Desc}
    (fid : List Bool) (j : ℕ) :
    ∀ {ht : List (LHSRealHashEntry P desc)} {simHT : List LHSHashWordEntry},
      (simHT.map fun w => (w.fid, w.idx, w.elemWord)) =
        ht.map (fun e => (e.fid, e.idx, P.G₀.encode desc e.elem)) →
      (lhsLookupSimHash simHT fid j).isEmpty = (lhsLookupRealHash ht fid j).isNone ∧
        ∀ e, lhsLookupRealHash ht fid j = some e →
          ((lhsLookupSimHash simHT fid j).headD ⟨[], 0, 0, 0, []⟩).elemWord =
            P.G₀.encode desc e.elem
  | [], [], _ => ⟨rfl, fun _ h => by simp [lhsLookupRealHash] at h⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | e :: es, w :: ws, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨hf, hi, hew⟩, htl⟩
    have ih := lhsLookupSimHash_htToSim fid j htl
    by_cases hm : e.fid = fid ∧ e.idx = j
    · have hw : (decide (w.fid = fid) && decide (w.idx = j)) = true := by
        simp [hf, hi, hm]
      have he : (e.fid == fid && e.idx == j) = true := by simp [hm]
      refine ⟨?_, fun e' he' => ?_⟩
      · simp [lhsLookupSimHash, lhsLookupRealHash, hw, he]
      · simp only [lhsLookupRealHash, List.find?_cons, he, Option.some.injEq] at he'
        subst he'
        simp [lhsLookupSimHash, hw, hew]
    · have hw : (decide (w.fid = fid) && decide (w.idx = j)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases h1 : e.fid = fid
        · right
          exact fun h2 => hm ⟨h1, hi.symm.trans h2⟩
        · left
          exact fun h1' => h1 (hf.symm.trans h1')
      have he : (e.fid == fid && e.idx == j) = false := by
        by_cases h1 : e.fid = fid
        · simp [h1, show e.idx ≠ j from fun h2 => hm ⟨h1, h2⟩]
        · simp [h1]
      refine ⟨?_, fun e' he' => ?_⟩
      · simpa [lhsLookupSimHash, lhsLookupRealHash, hw, he] using ih.1
      · simp only [lhsLookupRealHash, List.find?_cons, he] at he'
        simpa [lhsLookupSimHash, hw] using ih.2 e' he'

private theorem lhsRealSignedEntryOf_cons_miss (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (sk : ZMod (P.G₀.order desc)) (st : LHSRealState P desc) (hinv : LHSRealInv P desc d m st)
    (fid : List Bool) (j : ℕ) (y : P.G₀.Carrier desc) (fromHash : Bool)
    (hlu : lhsLookupRealHash st.hashTable fid j = none) :
    st.signedTable.map (lhsRealSignedEntryOf P desc d m gs sk
        (⟨fid, j, y, fromHash⟩ :: st.hashTable)) =
      st.signedTable.map (lhsRealSignedEntryOf P desc d m gs sk st.hashTable) := by
  refine List.map_congr_left fun p hp => ?_
  dsimp only [lhsRealSignedEntryOf]
  refine congrArg (LHSSignedWordEntry.mk p.1 p.2) (congrArg List.ofFn (funext fun k => ?_))
  have hne : (fid == p.1 && j == k.val) = false := by
    by_cases hfp : fid = p.1 ∧ j = k.val
    · obtain ⟨e, he, hf, hi, _⟩ := (hinv.signedSpec p hp).hasTag k.val k.isLt
      have hb := List.find?_eq_none.mp hlu e he
      exact absurd (by simp [hfp, hf, hi]) hb
    · by_cases h1 : fid = p.1
      · simp [h1, show j ≠ k.val from fun h2 => hfp ⟨h1, h2⟩]
      · simp [h1]
  have hluEq : lhsLookupRealHash (⟨fid, j, y, fromHash⟩ :: st.hashTable) p.1 k.val =
      lhsLookupRealHash st.hashTable p.1 k.val := by
    dsimp only [lhsLookupRealHash]
    rw [List.find?_cons, hne]
  rw [hluEq]

private theorem lhsRealSignedEntryOf_append_not_mem (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (sk : ZMod (P.G₀.order desc)) (st : LHSRealState P desc) (hinv : LHSRealInv P desc d m st)
    (fid : List Bool) (hfid : fid ∉ st.seenIds) (entries : List (LHSRealHashEntry P desc))
    (hent : ∀ e ∈ entries, e.fid = fid) :
    st.signedTable.map (lhsRealSignedEntryOf P desc d m gs sk (entries ++ st.hashTable)) =
      st.signedTable.map (lhsRealSignedEntryOf P desc d m gs sk st.hashTable) := by
  refine List.map_congr_left fun p hp => ?_
  dsimp only [lhsRealSignedEntryOf]
  refine congrArg (LHSSignedWordEntry.mk p.1 p.2) (congrArg List.ofFn (funext fun k => ?_))
  have hnone : entries.find? (fun e => e.fid == p.1 && e.idx == k.val) = none := by
    rw [List.find?_eq_none]
    intro e he hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    have hpf := (hinv.signedSpec p hp).fid_mem
    exact hfid ((hent e he).symm ▸ hmatch.1 ▸ hpf)
  have hluEq : lhsLookupRealHash (entries ++ st.hashTable) p.1 k.val =
      lhsLookupRealHash st.hashTable p.1 k.val := by
    dsimp only [lhsLookupRealHash]
    rw [List.find?_append, hnone]
    rfl
  rw [hluEq]

private theorem lhsLookupRealHash_entries_reverse (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fid : List Bool) (m : ℕ)
    (yVec : Fin (List.range m).length → ZMod (P.G₀.order desc))
    (fromHash : Bool) (ht : List (LHSRealHashEntry P desc)) (j : Fin m) :
    lhsLookupRealHash
        ((List.ofFn fun k : Fin (List.range m).length =>
          (⟨fid, (List.range m)[k], yVec k • P.G₀.generator desc, fromHash⟩ :
            LHSRealHashEntry P desc)).reverse ++ ht) fid j.val =
      some ⟨fid, j.val, yVec (j.cast List.length_range.symm) • P.G₀.generator desc, fromHash⟩ := by
  let entries := List.ofFn fun k : Fin (List.range m).length =>
    (⟨fid, (List.range m)[k], yVec k • P.G₀.generator desc, fromHash⟩ : LHSRealHashEntry P desc)
  dsimp only [lhsLookupRealHash]
  let k0 : Fin (List.range m).length := j.cast List.length_range.symm
  let e0 : LHSRealHashEntry P desc :=
    ⟨fid, j.val, yVec k0 • P.G₀.generator desc, fromHash⟩
  have he0 : e0 ∈ entries.reverse := by
    rw [List.mem_reverse, List.mem_ofFn]
    refine ⟨k0, ?_⟩
    simp [e0, k0]
  rw [List.find?_append]
  cases hfind : entries.reverse.find? (fun e => e.fid == fid && e.idx == j.val) with
  | none =>
    have hbad := List.find?_eq_none.mp hfind e0 he0
    simp [e0] at hbad
  | some e =>
    have heMem := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
    rw [List.mem_ofFn] at heMem
    rcases heMem with ⟨k, rfl⟩
    have heCond := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at heCond
    have hkj : k = k0 := Fin.ext (by simpa [k0] using heCond.2)
    simp [hkj, k0]

/-- Word-level `lhsHashWordOfExps` encodes `(cv * β + cg) • g₀` when `v₀Word` encodes `β • g₀`. -/
theorem lhsHashWordOfExps_of_eq_encode (P : DecodablePairingGroupFamily) {desc : P.G₀.Desc}
    {v₀Word : List Bool} {β : ZMod (P.G₀.order desc)}
    (hv₀ : v₀Word = P.G₀.encode desc (β • P.G₀.generator desc))
    (cv cg : ZMod (P.G₀.order desc)) :
    lhsHashWordOfExps P desc v₀Word cv.val cg.val =
      P.G₀.encode desc ((cv * β + cg) • P.G₀.generator desc) := by
  dsimp only [lhsHashWordOfExps]
  rw [hv₀, DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode, P.G₀.smul_encode,
    P.G₀.add_encode]
  simp only [ZMod.natCast_zmod_val, smul_smul, add_smul]

/-- `wordLinearComb₀` computes the exact encoded `ZMod q`-linear combination of `gs`. -/
theorem wordLinearComb₀_row_eq {P : DecodablePairingGroupFamily} {d : ℕ} (c : LHSSimCaller P)
    (gs : Fin d → P.G₀.Carrier c.desc)
    (hglen : c.gensEnc.length = d)
    (hgens : ∀ i : Fin d, c.gensEnc.getD i.val [] = P.G₀.encode c.desc (gs i))
    {row : List ℕ} (hrow : row.length = d) :
    wordLinearComb₀ P c.desc row c.gensEnc =
      P.G₀.encode c.desc (∑ i : Fin d, (row.getD i.val 0 : ZMod (P.G₀.order c.desc)) • gs i) := by
  rw [wordLinearComb₀_eq P c.desc hrow hglen]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgens i]
  congr 1
  exact P.G₀.encode_injective c.desc
    (by rw [← DecodablePairingGroupFamily.elem₀OrZero_eq_encode,
      DecodablePairingGroupFamily.elem₀OrZero_encode])

private theorem lhsSimSignEntries_eq_real (P : DecodablePairingGroupFamily) (d m : ℕ)
    (tagDim : ℕ → ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs)
    (fid : List Bool) (basis : List (List ℕ)) (hval : isValidBasis d m basis = true)
    (yVec : Fin m → ZMod (P.G₀.order c.desc)) :
    lhsSimSignEntries P c fid basis
        (List.ofFn fun j : Fin m =>
          (lhsDlog P c.desc
              (∑ i : Fin d, toBasis (q := P.G₀.order c.desc) d m basis j i • gs i) +
            yVec j).val) =
      (List.ofFn fun j : Fin m =>
        (⟨fid, j.val, 0, 0, P.G₀.encode c.desc (yVec j • P.G₀.generator c.desc)⟩ :
          LHSHashWordEntry),
       List.ofFn fun j : Fin m =>
        P.G₀.encode c.desc
          (α • (∑ i : Fin d, toBasis (q := P.G₀.order c.desc) d m basis j i • gs i +
            yVec j • P.G₀.generator c.desc))) := by
  let B := toBasis (q := P.G₀.order c.desc) d m basis
  let rowSums : Fin m → ZMod (P.G₀.order c.desc) := fun j =>
    lhsDlog P c.desc (∑ i : Fin d, B j i • gs i)
  simp only [isValidBasis, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hval
  rcases hval with ⟨hbm, hrows⟩
  dsimp only [lhsSimSignEntries]
  ext1
  · -- Programmed hash entries satisfy `(rowSums j + yVec j) • g₀ - rowSums j • g₀ = yVec j • g₀`.
    refine List.ext_getElem (by simp [hbm]) fun k hk _ => ?_
    have hkm : k < m := by simpa [hbm] using hk
    have hkB : k < basis.length := hbm ▸ hkm
    let j : Fin m := ⟨k, hkm⟩
    have hjrow : wordLinearComb₀ P c.desc basis[k] c.gensEnc =
        P.G₀.encode c.desc (rowSums j • P.G₀.generator c.desc) := by
      rw [wordLinearComb₀_row_eq c gs hcSpec.hgensLen hcSpec.hgens
          (hrows _ (List.getElem_mem hkB)), lhsDlog_spec]
      exact congrArg (P.G₀.encode c.desc) (Finset.sum_congr rfl fun i _ => by
        simp [B, toBasis, j, List.getD_eq_getElem?_getD, hkB])
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add,
      List.getElem_ofFn]
    rw [hjrow, lhsNegWord₀_encode, P.G₀.smul_encode, P.G₀.add_encode]
    congr 2
    simp only [ZMod.natCast_zmod_val, add_smul, rowSums, B, j]
    abel
  · -- Basis signatures match `α • (∑ i, B j i • gs i + yVec j • g₀)`.
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, hcSpec.hu₀,
      DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode, ZMod.natCast_zmod_val]
    congr 1
    rw [smul_smul, mul_comm, mul_add, add_smul, ← smul_smul α (rowSums _), lhsDlog_spec,
      ← smul_smul α (yVec _), ← smul_add]

private theorem lhsHashStep_relate_miss (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs)
    (st : LHSRealState P c.desc) (hinv : LHSRealInv P c.desc d m st)
    (hc : st.collided = false) (payload : List Bool) (fid : List Bool) (j : ℕ)
    (hdec : lhsHashReqDecoder.decode payload = some (fid, j)) (hj : j < m)
    (hlu : lhsLookupRealHash st.hashTable fid j = none) :
    ((lhsRealHashStep P c.desc true fid j st).bind fun (h, st') =>
        (lhsRealRelate P c.desc d m gs α β st').map (P.G₀.encode c.desc h, ·)) =
      (lhsRealRelate P c.desc d m gs α β st).bind fun simSt =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).bind fun r1 =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).map fun r2 =>
            lhsSimGenStep tagDim P c true (true, payload) simSt r1.val r2.val [] [] := by
  have : Fact (P.G₀.order c.desc).Prime := ⟨P.G₀.prime_order c.desc⟩
  have hq : 0 < P.G₀.order c.desc := (P.G₀.prime_order c.desc).pos
  dsimp only [lhsRealHashStep, lhsRealRelate, lhsSimStateOfReal]
  rw [hlu]
  simp only [lhsRealHTToSim, ↓reduceIte, pmf_norm]
  pmf_hoist (lhsRealHTToSim P c.desc β st.hashTable)
  peel_binds rest
  have his : (lhsLookupSimHash rest fid j).isEmpty = true := by
    rw [(lhsLookupSimHash_htToSim fid j (lhsRealHTToSim_spec rest_mem)).1, hlu]
    rfl
  rw [PMF.bind_comm]
  peel_binds r1
  symm
  relabel_uniform (fun r2 : ZMod (P.G₀.order c.desc) => r1 * β + r2) with r2
  symm
  have hr1 : modOrder (P.G₀.order c.desc) r1.val = r1.val := by
    simp [modOrder, hq.ne', Nat.mod_eq_of_lt (ZMod.val_lt r1)]
  have hr2 : modOrder (P.G₀.order c.desc) r2.val = r2.val := by
    simp [modOrder, hq.ne', Nat.mod_eq_of_lt (ZMod.val_lt r2)]
  have hcons := lhsRealSignedEntryOf_cons_miss P c.desc d m gs α st hinv fid j
    ((r1 * β + r2) • P.G₀.generator c.desc) true hlu
  dsimp only [Function.comp_def, lhsSimGenStep, lhsSimStateOfReal]
  rw [hc]
  simp only [Bool.false_eq_true, ↓reduceIte, hdec, Option.elim, hcSpec.hm, hj, his]
  rw [hr1, hr2, lhsHashWordOfExps_of_eq_encode P hcSpec.hv₀ r1 r2, hcons,
    ← smul_eq_lhsDlog P c.desc rfl, add_sub_cancel_left]

private theorem lhsRealRelate_bind_const (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (st : LHSRealState P c.desc)
    (req : Bool × List Bool) (out : List Bool)
    (hconst : ∀ rest ∈ (lhsRealHTToSim P c.desc β st.hashTable).support, ∀ r : LHSSimSample,
      lhsSimGenStep tagDim P c true req (lhsSimStateOfReal P c.desc d m gs α st rest)
        r.r1 r.r2 r.fid r.mus = (out, lhsSimStateOfReal P c.desc d m gs α st rest)) :
    (lhsRealRelate P c.desc d m gs α β st).map (out, ·) =
      (lhsRealRelate P c.desc d m gs α β st).bind (lhsSimRevExactOracle P tagDim idLen c req) := by
  simp only [lhsRealRelate, pmf_norm]
  peel_binds rest
  dsimp only [lhsSimRevExactOracle]
  simp only [hconst rest rest_mem, PMF.map, Function.comp_def, PMF.bind_const]

private theorem lhsNoColl_simRev_hash (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs)
    (st : LHSRealState P c.desc) (hinv : LHSRealInv P c.desc d m st)
    (hc : st.collided = false) (payload : List Bool) :
    ((lhsNoCollOracle P c.desc d m (idLen c.secParam) gs α (true, payload) st).bind fun (a, st') =>
        (lhsRealRelate P c.desc d m gs α β st').map (a, ·)) =
      (lhsRealRelate P c.desc d m gs α β st).bind
        (lhsSimRevExactOracle P tagDim idLen c (true, payload)) := by
  dsimp only [lhsNoCollOracle, lhsRealOracleStep]
  simp only [Bool.true_and, hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsHashReqDecoder.decode payload with
  | none =>
    simp only [PMF.pure_bind]
    exact lhsRealRelate_bind_const P tagDim idLen d m c α β gs st (true, payload) []
      fun _ _ _ => by simp [lhsSimGenStep, lhsSimStateOfReal, hc, hdec]
  | some p =>
    dsimp only
    by_cases hj : p.2 < m
    · simp only [hj, ↓reduceIte, PMF.bind_map]
      cases hlu : lhsLookupRealHash st.hashTable p.1 p.2 with
      | none =>
        change _ = (lhsRealRelate P c.desc d m gs α β st).bind fun simSt =>
          lhsSimRevExactOracle P tagDim idLen c (true, payload) simSt
        simp_rw [lhsSimRevExactOracle_hash]
        exact lhsHashStep_relate_miss P tagDim d m c α β gs hcSpec st hinv hc payload p.1 p.2
          hdec hj hlu
      | some e =>
        -- Cache hit: both sides return `encode e.elem` without modifying state.
        dsimp only [lhsRealHashStep]
        rw [hlu, PMF.pure_bind]
        refine lhsRealRelate_bind_const P tagDim idLen d m c α β gs st (true, payload)
          (P.G₀.encode c.desc e.elem) fun rest rest_mem r => ?_
        have hlu' := lhsLookupSimHash_htToSim p.1 p.2 (lhsRealHTToSim_spec rest_mem)
        have his : (lhsLookupSimHash rest p.1 p.2).isEmpty = false := by
          rw [hlu'.1, hlu]
          rfl
        dsimp only [lhsSimGenStep, lhsSimStateOfReal]
        rw [hc]
        simp only [Bool.false_eq_true, ↓reduceIte, hdec, Option.elim, hcSpec.hm, hj, his]
        rw [hlu'.2 e hlu]
    · simp only [hj, ↓reduceIte, PMF.pure_bind]
      exact lhsRealRelate_bind_const P tagDim idLen d m c α β gs st (true, payload) []
        fun _ _ _ => by simp [lhsSimGenStep, lhsSimStateOfReal, hc, hdec, hcSpec.hm, hj]

private noncomputable def lhsSignRelateTarget (P : DecodablePairingGroupFamily) (d m : ℕ)
    (c : LHSSimCaller P)
    (α : ZMod (P.G₀.order c.desc)) (gs : Fin d → P.G₀.Carrier c.desc)
    (st : LHSRealState P c.desc) (basis : List (List ℕ)) (fid : List Bool)
    (yVec : Fin m → ZMod (P.G₀.order c.desc)) (rest : List LHSHashWordEntry) :
    List Bool × LHSSimState :=
  let B := toBasis (q := P.G₀.order c.desc) d m basis
  let hEntries := List.ofFn fun j : Fin m =>
    (⟨fid, j.val, 0, 0, P.G₀.encode c.desc (yVec j • P.G₀.generator c.desc)⟩ : LHSHashWordEntry)
  let sigs := List.ofFn fun j : Fin m =>
    P.G₀.encode c.desc (α • (∑ i : Fin d, B j i • gs i + yVec j • P.G₀.generator c.desc))
  (encLHSWordBasisSig ⟨fid, sigs⟩,
    { hashTable := hEntries.reverse ++ rest
      signedTable := ⟨fid, basis, sigs⟩ ::
        st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α st.hashTable)
      seenIds := lhsInsertSeen fid st.seenIds
      collided := false })

private theorem lhsSign_relate_lhs (P : DecodablePairingGroupFamily)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (st : LHSRealState P c.desc)
    (hinv : LHSRealInv P c.desc d m st) (hc : st.collided = false)
    (basis : List (List ℕ)) (fid : List Bool) (hfidNot : fid ∉ st.seenIds)
    (yVec' : Fin (List.range m).length → ZMod (P.G₀.order c.desc)) :
    (lhsRealRelate P c.desc d m gs α β
        { (lhsFreshFillOutcome P c.desc false fid (List.range m) st yVec').2 with
          signedTable := (fid, basis) :: st.signedTable
          seenIds := lhsInsertSeen fid
            (lhsFreshFillOutcome P c.desc false fid (List.range m) st yVec').2.seenIds }).map
      (encLHSWordBasisSig
          ⟨fid, List.ofFn fun j : Fin m =>
            P.G₀.encode c.desc
              (α • (∑ i : Fin d, toBasis (q := P.G₀.order c.desc) d m basis j i • gs i +
                (lhsFreshFillOutcome P c.desc false fid (List.range m) st yVec').1.getD j.val 0))⟩,
        ·) =
    (lhsRealHTToSim P c.desc β st.hashTable).map
      (lhsSignRelateTarget P d m c α gs st basis fid
        (fun j => yVec' (j.cast List.length_range.symm))) := by
  let yVec : Fin m → ZMod (P.G₀.order c.desc) := fun j => yVec' (j.cast List.length_range.symm)
  let entries := List.ofFn fun k : Fin (List.range m).length =>
    (⟨fid, (List.range m)[k], yVec' k • P.G₀.generator c.desc, false⟩ :
      LHSRealHashEntry P c.desc)
  have hmemRev : ∀ e ∈ entries.reverse, e.fid = fid ∧ e.fromHash = false := fun e he => by
    rcases List.mem_ofFn.mp (List.mem_reverse.mp he) with ⟨k, rfl⟩
    exact ⟨rfl, rfl⟩
  have hseenIdem : lhsInsertSeen fid (if (List.range m).isEmpty then st.seenIds
      else lhsInsertSeen fid st.seenIds) = lhsInsertSeen fid st.seenIds := by
    cases (List.range m).isEmpty <;> simp [lhsInsertSeen_idem]
  have hOld := lhsRealSignedEntryOf_append_not_mem P c.desc d m gs α st hinv fid hfidNot
    entries.reverse fun e he => (hmemRev e he).1
  have hNew : lhsRealSignedEntryOf P c.desc d m gs α (entries.reverse ++ st.hashTable)
      (fid, basis) =
      ⟨fid, basis, List.ofFn fun j : Fin m =>
        P.G₀.encode c.desc (α • (∑ i : Fin d, toBasis (q := P.G₀.order c.desc) d m basis j i •
          gs i + yVec j • P.G₀.generator c.desc))⟩ := by
    dsimp only [lhsRealSignedEntryOf]
    congr 2
    ext j
    rw [lhsLookupRealHash_entries_reverse]
  have hHS : ∀ j : Fin m, (List.ofFn fun k => yVec' k • P.G₀.generator c.desc).getD j.val 0 =
      yVec j • P.G₀.generator c.desc := fun j => by
    simp [yVec, List.getD_eq_getElem?_getD, j.isLt]
  have hEntEq : entries.reverse.map (fun e =>
      (⟨e.fid, e.idx, 0, 0, P.G₀.encode c.desc e.elem⟩ : LHSHashWordEntry)) =
      (List.ofFn fun j : Fin m =>
        (⟨fid, j.val, 0, 0, P.G₀.encode c.desc (yVec j • P.G₀.generator c.desc)⟩ :
          LHSHashWordEntry)).reverse := by
    rw [List.map_reverse]
    congr 1
    exact List.ext_getElem (by simp [entries]) fun k hk _ => by simp [entries, yVec]
  dsimp only [lhsRealRelate, lhsSimStateOfReal, lhsFreshFillOutcome, lhsSignRelateTarget]
  rw [lhsRealHTToSim_append_noHash P c.desc β entries.reverse st.hashTable
    (fun e he => (hmemRev e he).2), PMF.map_comp, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun rest => ?_)
  dsimp only [Function.comp_def, lhsSimStateOfReal]
  rw [List.map_cons, hOld, hNew, hseenIdem, hc]
  simp only [hHS, hEntEq]
  rfl

private theorem lhsSign_relate_ok (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs)
    (st : LHSRealState P c.desc) (hinv : LHSRealInv P c.desc d m st)
    (hc : st.collided = false) (payload : List Bool) (basis : List (List ℕ))
    (hdec : lhsSignReqDecoder.decode payload = some basis)
    (hval : isValidBasis d m basis = true) (fid : List Bool)
    (hseen : st.seenIds.any (· == fid) = false) :
    (((lhsRealFillTags P c.desc false fid (List.range m) st).map fun (hs, st1) =>
        (encLHSWordBasisSig ⟨fid, List.ofFn fun j : Fin m =>
          P.G₀.encode c.desc
            (α • (∑ i : Fin d, toBasis (q := P.G₀.order c.desc) d m basis j i • gs i +
              hs.getD j.val 0))⟩,
          { st1 with
            signedTable := (fid, basis) :: st1.signedTable
            seenIds := lhsInsertSeen fid st1.seenIds })).bind fun (a, st') =>
        (lhsRealRelate P c.desc d m gs α β st').map (a, ·)) =
      (lhsRealRelate P c.desc d m gs α β st).bind fun simSt =>
        (PMF.uniformOfFintype (Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc))).map fun μs =>
          lhsSimGenStep tagDim P c true (false, payload) simSt 0 0 fid
            (List.ofFn fun j => (μs j).val) := by
  have : Fact (P.G₀.order c.desc).Prime := ⟨P.G₀.prime_order c.desc⟩
  obtain ⟨hfidNot, hfresh⟩ := lhsLookupRealHash_eq_none_of_any_false hinv.hashInv hseen
  rw [lhsRealFillTags_fresh_eq false st List.nodup_range hfresh]
  simp only [pmf_norm]
  refine (congrArg (PMF.bind _) (funext fun yVec' =>
    lhsSign_relate_lhs P d m c α β gs st hinv hc basis fid hfidNot yVec')).trans ?_
  -- Re-index the uniform masking vector `μs` by shifting by `rowSums`.
  let rowSums : Fin m → ZMod (P.G₀.order c.desc) := fun j =>
    lhsDlog P c.desc (∑ i : Fin d, toBasis (q := P.G₀.order c.desc) d m basis j i • gs i)
  dsimp only [lhsRealRelate, lhsSimStateOfReal, lhsSignRelateTarget]
  simp only [pmf_norm]
  pmf_hoist (lhsRealHTToSim P c.desc β st.hashTable)
  peel_binds rest
  relabel_uniform ((Equiv.arrowCongr (finCongr (List.length_range.trans hcSpec.hm.symm))
    (Equiv.refl _)).trans (Equiv.addLeft fun j : Fin (tagDim c.secParam) =>
      rowSums (j.cast hcSpec.hm))) with yVec'
  let yVec : Fin m → ZMod (P.G₀.order c.desc) := fun j => yVec' (j.cast List.length_range.symm)
  have hSim := lhsSimSignEntries_eq_real P d m tagDim c α β gs hcSpec fid basis hval yVec
  have hμCast : (List.ofFn fun j : Fin (tagDim c.secParam) =>
      (rowSums (j.cast hcSpec.hm) + yVec' (j.cast (hcSpec.hm.trans List.length_range.symm))).val) =
      List.ofFn fun j : Fin m => (rowSums j + yVec j).val := by
    apply List.ext_getElem (by simp [hcSpec.hm])
    intro k hk _
    simp [yVec]
  simp only [Equiv.trans_apply, Equiv.coe_addLeft, Pi.add_apply, Equiv.arrowCongr_apply,
    Function.comp_apply, Equiv.refl_apply, finCongr_symm, finCongr_apply]
  rw [hμCast]
  dsimp only [lhsSimGenStep, lhsSimStateOfReal]
  rw [hc]
  simp only [Bool.false_eq_true, ↓reduceIte, hdec, Option.elim, hcSpec.hgensLen, hcSpec.hm, hval,
    hseen]
  dsimp only [rowSums]
  rw [hSim]
  rfl

private theorem lhsNoColl_simRev_sign (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs)
    (st : LHSRealState P c.desc) (hinv : LHSRealInv P c.desc d m st)
    (hc : st.collided = false) (payload : List Bool) :
    ((lhsNoCollOracle P c.desc d m (idLen c.secParam) gs α (false, payload) st).bind
        fun (a, st') => (lhsRealRelate P c.desc d m gs α β st').map (a, ·)) =
      (lhsRealRelate P c.desc d m gs α β st).bind
        (lhsSimRevExactOracle P tagDim idLen c (false, payload)) := by
  dsimp only [lhsNoCollOracle, lhsRealOracleStep]
  simp only [Bool.true_and, hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsSignReqDecoder.decode payload with
  | none =>
    simp only [PMF.pure_bind]
    exact lhsRealRelate_bind_const P tagDim idLen d m c α β gs st (false, payload) []
      fun _ _ _ => by simp [lhsSimGenStep, lhsSimStateOfReal, hc, hdec]
  | some basis =>
    dsimp only
    by_cases hval : isValidBasis d m basis = true
    · change _ = (lhsRealRelate P c.desc d m gs α β st).bind fun simSt =>
        lhsSimRevExactOracle P tagDim idLen c (false, payload) simSt
      simp_rw [lhsSimRevExactOracle_sign]
      simp only [hval, ↓reduceIte]
      peel_binds fid
      by_cases hseen : st.seenIds.any (· == fid) = true
      · -- Collision case: both sides set `collided := true` and output `[]`.
        simp only [hseen, ↓reduceIte, lhsRealRelate, lhsSimStateOfReal, pmf_norm]
        peel_binds rest
        have hconst : ∀ (μs : Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc)),
            lhsSimGenStep tagDim P c true (false, payload)
              (lhsSimStateOfReal P c.desc d m gs α st rest) 0 0 fid
              (List.ofFn fun j => (μs j).val) =
            ([], { lhsSimStateOfReal P c.desc d m gs α st rest with collided := true }) := by
          intro μs
          simp [lhsSimGenStep, lhsSimStateOfReal, hc, hdec, hcSpec.hgensLen, hcSpec.hm, hval,
            hseen]
        simp only [lhsSimStateOfReal] at hconst
        simp only [hconst, PMF.map, Function.comp_def, PMF.bind_const]
      · have hsf : st.seenIds.any (· == fid) = false := Bool.eq_false_iff.mpr hseen
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        exact lhsSign_relate_ok P tagDim d m c α β gs hcSpec st hinv hc payload basis hdec hval
          fid hsf
    · simp only [hval, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact lhsRealRelate_bind_const P tagDim idLen d m c α β gs st (false, payload) []
        fun _ _ _ => by
          simp [lhsSimGenStep, lhsSimStateOfReal, hc, hdec, hcSpec.hgensLen, hcSpec.hm, hval]

private theorem lhsNoColl_simRev_step (P : DecodablePairingGroupFamily) (tagDim idLen : ℕ → ℕ)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs) :
    ∀ req st, LHSRealInv P c.desc d m st →
      ((lhsNoCollOracle P c.desc d m (idLen c.secParam) gs α req st).bind fun (a, st') =>
          (lhsRealRelate P c.desc d m gs α β st').map (a, ·)) =
        (lhsRealRelate P c.desc d m gs α β st).bind
          (lhsSimRevExactOracle P tagDim idLen c req) := by
  intro req st hinv
  rcases hc : st.collided with _ | _
  · rcases req with ⟨_ | _, payload⟩
    · exact lhsNoColl_simRev_sign P tagDim idLen d m c α β gs hcSpec st hinv hc payload
    · exact lhsNoColl_simRev_hash P tagDim idLen d m c α β gs hcSpec st hinv hc payload
  · simp only [lhsNoCollOracle, lhsRealOracleStep, Bool.true_and, hc, ↓reduceIte, PMF.pure_bind]
    exact lhsRealRelate_bind_const P tagDim idLen d m c α β gs st req [] fun _ _ _ => by
      simp [lhsSimGenStep, lhsSimStateOfReal, hc]

/-- **Exact simulation coupling:** Running `prog` against `lhsNoCollOracle` and then translating
the final state via `lhsRealRelate` produces the exact same joint distribution as running `prog`
against `lhsSimRevExactOracle`. -/
theorem runWith_lhsNoColl_simRev {P : DecodablePairingGroupFamily} {tagDim : ℕ → ℕ}
    (idLen : ℕ → ℕ) {d m : ℕ} {c : LHSSimCaller P}
    {α β : ZMod (P.G₀.order c.desc)} {gs : Fin d → P.G₀.Carrier c.desc}
    (hcSpec : LHSCallerSpec P d m tagDim c α β gs) (prog : FunctionOracleComp Bool LHSWordForgery) :
    (ProbOracleComp.runWith (lhsNoCollOracle P c.desc d m (idLen c.secParam) gs α)
        prog (lhsRealInit P c.desc)).bind (fun (a, st') =>
          (lhsRealRelate P c.desc d m gs α β st').map (a, ·)) =
      ProbOracleComp.runWith (lhsSimRevExactOracle P tagDim idLen c) prog ⟨[], [], [], false⟩ := by
  have h := ProbOracleComp.runWith_simulation_of_invariant
    (lhsNoCollOracle P c.desc d m (idLen c.secParam) gs α)
    (lhsSimRevExactOracle P tagDim idLen c)
    (lhsRealRelate P c.desc d m gs α β)
    (LHSRealInv P c.desc d m)
    (lhsNoCollOracle_preserves_inv P c.desc m (idLen c.secParam) gs α)
    (lhsNoColl_simRev_step P tagDim idLen d m c α β gs hcSpec)
    prog (lhsRealInit P c.desc) (lhsRealInv_init P c.desc d m)
  have hinit : lhsRealRelate P c.desc d m gs α β (lhsRealInit P c.desc) =
      PMF.pure (⟨[], [], [], false⟩ : LHSSimState) := by
    simp [lhsRealRelate, lhsSimStateOfReal, lhsRealInit, lhsRealHTToSim, PMF.pure_map]
  rw [hinit, PMF.pure_bind] at h
  exact h

end Cslib.Crypto.LinearHomomorphicSig
