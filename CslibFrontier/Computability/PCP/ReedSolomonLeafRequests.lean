/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonQueryPlan
public import CslibFrontier.Computability.PCP.ReedSolomonFunctionOracle
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.FieldTheory.Finite.Coordinates
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizeOraclePPT
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD

/-!
# Reading an encoded Reed–Solomon leaf query plan

A supplied plan lists the function-oracle requests for one leaf and routes a reply to each
evaluation point. Several points can refer to the same reply. The program reads only
the requested prefix of each reply and fills missing bits with zeros. Its strict oracle
PPT certificate covers reading the plan and assembling the leaf word. The plan compiler
deduplicates the requests from supplied point/source rows and resolves their reply indices.
Reading the plan built from a typed plan reproduces the same leaf word. Generating
the leaf plan from encoded path frames and a terminal basis also has a deterministic
polynomial-time certificate. The compiler enumerates the terminal points and routes each
request to the root.
-/

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM

/-- Enumerate terminal evaluation-point words by taking every binary combination of the
first six vectors. The dimension-six cap is the stopping rule for a Reed–Solomon leaf. -/
@[expose] def reedSolomonLeafPointWords (width : ℕ)
    (vectors : List (List Bool)) : List (List Bool) :=
  (BitString.enumList (min vectors.length 6)).map fun mask =>
    BitString.listXorSelected width mask (vectors.take 6)

/-- The terminal enumeration has at most 64 words, even for oversized basis lists. -/
theorem length_reedSolomonLeafPointWords_le (width : ℕ) (vectors : List (List Bool)) :
    (reedSolomonLeafPointWords width vectors).length ≤ 64 := by
  simp only [reedSolomonLeafPointWords, List.length_map, BitString.length_enumList]
  exact Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)

/-- Enumerating the encoded leaf points is polynomial in the unary width and framed basis list. -/
theorem computableInPolyTime_reedSolomonLeafPointWords {α : Type} {input : α ↪ List Bool}
    {width : α → ℕ} {vectors : α → List (List Bool)}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hvectors : ComputableInPolyTime vectors input (encList encBits)) :
    ComputableInPolyTime (fun x => reedSolomonLeafPointWords (width x) (vectors x))
      input (encList encBits) := by
  have _ := ComputableInPolyTime.bitsEnumList_of_polyBounded
    (by polytime : ComputableInPolyTime (fun x => min (vectors x).length 6) input encUnary)
    (by growth_poly)
  have _ := ComputableInPolyTime.bitsXorSelected
  polytime [reedSolomonLeafPointWords]

/-- With a basis of rank at most six, the executable words are exactly its coordinate
enumeration in the ambient basis. The mask order is the order of `BitString.enum`. -/
theorem reedSolomonLeafPointWords_of_basis {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {n k : ℕ} (B : Module.Basis (Fin n) (ZMod 2) M) {L : Submodule (ZMod 2) M}
    (b : Module.Basis (Fin k) (ZMod 2) L) (hk : k ≤ 6) :
    reedSolomonLeafPointWords n
        (List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (b i).val)) =
      (BitString.enum k).map fun s =>
        List.ofFn (BinaryField.basisEquivBits B ((BinaryField.basisEquivBits b).symm s).val) := by
  let vectors := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (b i).val)
  have htake : vectors.take 6 = vectors :=
    List.take_of_length_le (by simpa only [vectors, List.length_ofFn] using hk)
  change reedSolomonLeafPointWords n vectors = _
  simp only [reedSolomonLeafPointWords, show vectors.length = k from List.length_ofFn,
    min_eq_left hk, htake, BitString.enumList_eq_map_ofFn, List.map_map]
  apply List.map_congr_left
  intro mask _
  exact BinaryField.listXorSelected_basisEquivBits B b mask

/-- Route one oracle reply to a point of the Reed–Solomon leaf. -/
structure ReedSolomonLeafRoutingRow where
  /-- The evaluation point as a raw field coordinate word. -/
  point : List Bool
  /-- One-based index into the list of replies. Zero or an out-of-range index gives zero. -/
  replyIndex : ℕ

namespace ReedSolomonLeafRoutingRow

/-- The framed raw point word followed by the unary reply index. -/
enc_structure enc : ReedSolomonLeafRoutingRow where
  point : encBits, replyIndex : encUnary

end ReedSolomonLeafRoutingRow

/-- The word requests and reply routing for one Reed–Solomon leaf. -/
structure ReedSolomonLeafRequestPlan where
  /-- Number of bits of each field-value word. -/
  width : ℕ
  /-- Requests in call order, with `false` selecting input and `true` selecting proof. -/
  requests : List (Bool × List Bool)
  /-- Reply routing in evaluation-point order. -/
  rows : List ReedSolomonLeafRoutingRow

/-- The encoded point and optional oracle source before assigning reply indices. -/
structure ReedSolomonLeafSourceRow where
  /-- The evaluation point as a raw field coordinate word. -/
  point : List Bool
  /-- The channel and request word. A missing source supplies zero. -/
  source : Option (Bool × List Bool)

namespace ReedSolomonLeafSourceRow

/-- The framed point, followed by an optional channel/payload pair. An absent source has
an empty word and a present source has a leading tag before the encoded pair. -/
enc_structure enc : ReedSolomonLeafSourceRow where
  point : encBits, source : (encSilentOption (encProd encBool encBits))

end ReedSolomonLeafSourceRow

namespace ReedSolomonLeafRequestPlan

/-- Framed unary width and framed request list, followed by the row list. Each request
frames the channel bit before the raw payload. Each row frames the point before the unary index. -/
enc_structure enc : ReedSolomonLeafRequestPlan where
  width : encUnary, requests : (encList (encProd encBool encBits)),
  rows : (encList ReedSolomonLeafRoutingRow.enc)

private def assemble (p : ReedSolomonLeafRequestPlan) (replies : List (List Bool)) :
    List (List Bool × List Bool) :=
  p.rows.map fun row =>
    (row.point, BitString.listRow p.width 0 (([] :: replies).getD row.replyIndex []))

/-- Issue each listed request once and return the point/value pairs in row order, using at most
the first `width` bits of each reply. Short replies are padded with zeros. An index of zero
or past the last reply supplies an all-zero word. -/
def read (p : ReedSolomonLeafRequestPlan) : FunctionOracleComp Bool
    (List (List Bool × List Bool)) :=
  p.assemble <$> p.requests.mapM fun request =>
    List.take p.width <$> ProbOracleComp.query request

/-- The reader draws no private coins and pays one external charge per listed request. -/
theorem isCostBounded_read (p : ReedSolomonLeafRequestPlan) (coinCost : ℕ → ℕ) (queryCost : ℕ) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost)) p.read
      (p.requests.length * queryCost) := by
  unfold read
  rw [OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.mapM (inputs := p.requests)
    (cost := Sum.elim coinCost (fun _ => queryCost)) (n := queryCost)
    (program := fun request => List.take p.width <$> ProbOracleComp.query request)
    (fun request _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (Sum.inr request)))

/-- Every external query is one of the listed requests. -/
theorem queriesSatisfy_read (p : ReedSolomonLeafRequestPlan) :
    p.read.QueriesSatisfy (· ∈ p.requests) := by
  unfold read
  apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
  apply OracleComp.QueriesSatisfy.mapM
  intro request hrequest
  exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query hrequest)

/-- With fixed replies, reading selects the indexed word and interprets it at the field width. -/
theorem run_read (p : ReedSolomonLeafRequestPlan) (reply : Bool × List Bool → List Bool) :
    p.read.run (fun request => pure (reply request)) =
      pure (p.rows.map fun row =>
        (row.point, List.ofFn (BitString.ofList p.width
          (([] :: p.requests.map reply).getD row.replyIndex [])))) := by
  simp only [read, ProbOracleComp.run_map, ProbOracleComp.run_mapM, ProbOracleComp.run_query,
    map_pure, List.mapM_pure, assemble, BitString.listRow_zero]
  congr 1
  apply List.map_congr_left
  rintro ⟨point, index⟩ _
  cases index with
  | zero => rfl
  | succ index =>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map]
    cases p.requests[index]? <;> simp [BitString.ofList_take]

/-- Fixed replies with the same capped, zero-padded bits give the same assembled leaf word. -/
theorem run_read_congr (p : ReedSolomonLeafRequestPlan)
    {left right : Bool × List Bool → List Bool}
    (h : ∀ q ∈ p.requests, BitString.ofList p.width (left q) = BitString.ofList p.width (right q)) :
    p.read.run (fun q => pure (left q)) = p.read.run (fun q => pure (right q)) := by
  have hviews : ([] :: p.requests.map left).map (BitString.ofList p.width) =
      ([] :: p.requests.map right).map (BitString.ofList p.width) := by
    simp only [List.map_cons, List.map_map]
    exact congrArg (BitString.ofList p.width [] :: ·) (List.map_congr_left h)
  simp only [run_read, ← List.getD_map, hviews]

open scoped ReedSolomonLeafRoutingRow in
private theorem polyTime_assemble :
    ComputableInPolyTime (Function.uncurry assemble)
      (encProd enc (encList encBits)) (encList (encProd encBits encBits)) := by
  have _ : ComputableInPolyTime
      (fun x : (ReedSolomonLeafRequestPlan × List (List Bool)) × ReedSolomonLeafRoutingRow =>
        BitString.listRow x.1.1.width 0 (([] :: x.1.2).getD x.2.replyIndex []))
      (encProd (encProd enc (encList encBits)) ReedSolomonLeafRoutingRow.enc) encBits := by
    have hcons : ComputableInPolyTime
        (fun x : (ReedSolomonLeafRequestPlan × List (List Bool)) × ReedSolomonLeafRoutingRow =>
          ([] : List Bool) :: x.1.2)
        (encProd (encProd enc (encList encBits)) ReedSolomonLeafRoutingRow.enc) (encList encBits) :=
      (ComputableInPolyTime.const (encOut := encBits) []).cons' (by polytime)
    exact ComputableInPolyTime.bitsRowWithInput (by polytime) (by polytime)
      (ComputableInPolyTime.listGetDWithInput hcons (by polytime) [])
  polytime [Function.uncurry, assemble]

/-- Collecting a supplied encoded plan's replies and assembling the leaf word is strict oracle
PPT, including for arbitrary reply lengths. The unary width caps the prefix consumed. -/
theorem isOraclePPTOn_read :
    IsOraclePPTOn enc (encList (encProd encBits encBits)) read := by
  have _ := polyTime_assemble
  realize_oracle_ppt [read]

private def sourceRequests (rows : List ReedSolomonLeafSourceRow) : List (Bool × List Bool) :=
  (rows.filterMap (·.source)).eraseDupsBy fun a b => decide (a = b)

/-- Compile point/source rows into an encoded leaf plan. Requests appear in first-use
order, and any rows sharing a request refer to its single reply. -/
def ofSourceRows (width : ℕ) (rows : List ReedSolomonLeafSourceRow) : ReedSolomonLeafRequestPlan :=
  let requests := sourceRequests rows
  ⟨width, requests, rows.map fun row =>
    ⟨row.point, row.source.elim 0 fun a => requests.idxOf a + 1⟩⟩

open scoped ReedSolomonLeafRoutingRow ReedSolomonLeafSourceRow in
/-- Build the plan in deterministic polynomial time from its unary width and encoded source rows. -/
theorem computableInPolyTime_ofSourceRows {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {rows : γ → List ReedSolomonLeafSourceRow}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hrows : ComputableInPolyTime rows input (encList ReedSolomonLeafSourceRow.enc)) :
    ComputableInPolyTime (fun x => ofSourceRows (width x) (rows x)) input enc := by
  let request := encProd encBool encBits
  have _ : ComputableInPolyTime (fun x => sourceRequests (rows x)) input (encList request) := by
    unfold sourceRequests
    simp only [List.filterMap_eq_map_filter _ _ (false, [])]
    exact ComputableInPolyTime.eraseDupsByWithInput (by polytime) (by polytime)
  have _ : ComputableInPolyTime
      (fun x : (γ × ReedSolomonLeafSourceRow) × (Bool × List Bool) =>
        (sourceRequests (rows x.1.1)).idxOf x.2)
      (encProd (encProd input ReedSolomonLeafSourceRow.enc) request) encUnary := by
    have hidx := (ComputableInPolyTime.idxOf request).comp'
      (g := fun x : (γ × ReedSolomonLeafSourceRow) × (Bool × List Bool) =>
        (sourceRequests (rows x.1.1), x.2))
      (by polytime : ComputableInPolyTime
        (fun x : (γ × ReedSolomonLeafSourceRow) × (Bool × List Bool) =>
          (sourceRequests (rows x.1.1), x.2))
        (encProd (encProd input ReedSolomonLeafSourceRow.enc) request)
        (encProd (encList request) request))
    simpa only [Function.comp_def, List.idxOf, Bool.beq_eq_decide_eq] using hidx
  polytime [ofSourceRows]

/-- Compiling and reading routes every fixed reply to its source row in point order. -/
theorem run_read_ofSourceRows (width : ℕ) (rows : List ReedSolomonLeafSourceRow)
    (reply : Bool × List Bool → List Bool) :
    (ofSourceRows width rows).read.run (fun a => pure (reply a)) =
      pure (rows.map fun row =>
        (row.point, List.ofFn (BitString.ofList width (row.source.elim [] reply)))) := by
  simp only [run_read, ofSourceRows, List.map_map]
  congr 1
  apply List.map_congr_left
  intro row hrow
  cases h : row.source with
  | none => simp [h]
  | some a =>
    have ha : a ∈ sourceRequests rows :=
      List.mem_eraseDupsBy_eq.mpr (List.mem_filterMap.mpr ⟨row, hrow, h⟩)
    simp [h, List.getD_eq_getElem?_getD, List.getElem?_idxOf ha]

/-- Compile the terminal points and root requests from a supplied encoded path and terminal
basis. Frames are in root-to-leaf order, and the points are in terminal mask order. -/
def ofPathFrames (width : ℕ) (table : List (List (List Bool))) (frames : List ReedSolomonPathFrame)
    (terminal : List (List Bool)) : ReedSolomonLeafRequestPlan :=
  ofSourceRows width ((reedSolomonLeafPointWords width terminal).map fun point =>
    ⟨point, some (reedSolomonPathRequest table frames point)⟩)

/-- A prepended frame can be interpreted by pulling the fixed reply oracle back to the child.
The resulting data are equal even when routing merges several child requests. -/
theorem run_read_ofPathFrames_cons (width : ℕ) (table : List (List (List Bool)))
    (frame : ReedSolomonPathFrame) (frames : List ReedSolomonPathFrame)
    (terminal : List (List Bool)) (reply : Bool × List Bool → List Bool) :
    (ofPathFrames width table (frame :: frames) terminal).read.run (fun a => pure (reply a)) =
      (ofPathFrames width table frames terminal).read.run (fun a => pure
        (reply (reedSolomonPullbackRequest table frame.parent frame.row frame.choice a))) := by
  simp only [ofPathFrames, run_read_ofSourceRows, List.map_map, reedSolomonPathRequest_cons]
  rfl

/-- The compiled plan reads replies at the supplied coordinate width. -/
theorem width_ofPathFrames (width : ℕ) (table : List (List (List Bool)))
    (frames : List ReedSolomonPathFrame) (terminal : List (List Bool)) :
    (ofPathFrames width table frames terminal).width = width := by
  rfl

/-- The compiled path requests at most 64 oracle values, including for arbitrary frame words. -/
theorem length_requests_ofPathFrames_le (width : ℕ) (table : List (List (List Bool)))
    (frames : List ReedSolomonPathFrame) (terminal : List (List Bool)) :
    (ofPathFrames width table frames terminal).requests.length ≤ 64 := by
  unfold ofPathFrames ofSourceRows sourceRequests
  exact List.eraseDupsBy_sublist.length_le.trans
    ((List.length_filterMap_le _ _).trans
      ((List.length_map ..).trans_le (length_reedSolomonLeafPointWords_le width terminal)))

open scoped ReedSolomonLeafSourceRow in
/-- Compiling the encoded query plan is polynomial time in the unary width, multiplication
table, framed path and terminal basis. -/
theorem computableInPolyTime_ofPathFrames {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {frames : γ → List ReedSolomonPathFrame}
    {terminal : γ → List (List Bool)}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hframes : ComputableInPolyTime frames input (encList ReedSolomonPathFrame.enc))
    (hterminal : ComputableInPolyTime terminal input (encList encBits)) :
    ComputableInPolyTime (fun x => ofPathFrames (width x) (table x) (frames x) (terminal x))
      input enc := by
  have _ := computableInPolyTime_reedSolomonLeafPointWords hwidth hterminal
  have _ : ComputableInPolyTime
      (fun p : γ × List Bool => reedSolomonPathRequest (table p.1) (frames p.1) p.2)
      (encProd input encBits) (encProd encBool encBits) :=
    computableInPolyTime_reedSolomonPathRequest (by polytime) (by polytime) (by polytime)
  exact computableInPolyTime_ofSourceRows hwidth (by polytime)

section TypedPlan

variable {F Addr : Type} [Field F] [Algebra (ZMod 2) F] {n : ℕ}

private noncomputable def typedSourceRows (B : Module.Basis (Fin n) (ZMod 2) F)
    (plan : ReedSolomonQueryPlan F Addr) (encode : Addr → Bool × List Bool)
    (points : List plan.domain) : List ReedSolomonLeafSourceRow :=
  points.map fun z => ⟨List.ofFn (BinaryField.basisEquivBits B z.val), (plan.source z).map encode⟩

/-- Represent a typed plan using binary point coordinates and a word address encoder.
The given points specify the output order. Only their distinct encoded sources are queried. -/
noncomputable def ofQueryPlan (B : Module.Basis (Fin n) (ZMod 2) F)
    (plan : ReedSolomonQueryPlan F Addr) (encode : Addr → Bool × List Bool)
    (points : List plan.domain) : ReedSolomonLeafRequestPlan :=
  ofSourceRows n (typedSourceRows B plan encode points)

/-- The encoded plan takes its reply width from the coordinate basis. -/
theorem width_ofQueryPlan (B : Module.Basis (Fin n) (ZMod 2) F)
    (plan : ReedSolomonQueryPlan F Addr) (encode : Addr → Bool × List Bool)
    (points : List plan.domain) : (ofQueryPlan B plan encode points).width = n := by
  simp [ofQueryPlan, ofSourceRows]

/-- A represented typed plan uses at most 64 requests. -/
theorem length_requests_ofQueryPlan (B : Module.Basis (Fin n) (ZMod 2) F)
    (plan : ReedSolomonQueryPlan F Addr) (encode : Addr → Bool × List Bool)
    (points : List plan.domain) : (ofQueryPlan B plan encode points).requests.length ≤ 64 := by
  classical
  let : FiniteDimensional (ZMod 2) F := B.finiteDimensional_of_finite
  let rows := typedSourceRows B plan encode points
  have hn : (sourceRequests rows).Nodup := List.nodup_eraseDupsBy_eq _
  have hsubset : (sourceRequests rows).toFinset ⊆ plan.addresses.image encode := by
    intro req hreq
    have hm := List.mem_eraseDupsBy_eq.mp (List.mem_toFinset.mp hreq)
    simp only [rows, typedSourceRows, List.filterMap_map, Function.comp_apply,
      List.mem_filterMap] at hm
    obtain ⟨point, _, hpoint⟩ := hm
    cases h : plan.source point with
    | none => simp [h] at hpoint
    | some a =>
      exact Finset.mem_image.mpr
        ⟨a, plan.mem_addresses_of_source_eq_some h, by simpa [h] using hpoint⟩
  change (sourceRequests rows).length ≤ 64
  rw [← List.toFinset_card_of_nodup hn]
  exact (Finset.card_le_card hsubset).trans (Finset.card_image_le.trans plan.card_addresses_le)

/-- Against fixed word replies, the encoded plan computes the typed leaf word in point order.
The basis decodes each reply at its fixed width. -/
theorem run_read_ofQueryPlan (B : Module.Basis (Fin n) (ZMod 2) F)
    (plan : ReedSolomonQueryPlan F Addr) (encode : Addr → Bool × List Bool)
    (points : List plan.domain) (reply : Bool × List Bool → List Bool) :
    (ofQueryPlan B plan encode points).read.run (fun request => pure (reply request)) =
      pure (points.map fun z =>
        (List.ofFn (BinaryField.basisEquivBits B z.val),
          List.ofFn (BinaryField.basisEquivBits B
            (plan.word (fun a => BinaryField.fieldOfBits B (reply (encode a))) z)))) := by
  simp only [ofQueryPlan, run_read_ofSourceRows, typedSourceRows, List.map_map]
  congr 1
  apply List.map_congr_left
  intro z _
  have hbits (word : List Bool) :
      BinaryField.basisEquivBits B (BinaryField.fieldOfBits B word) =
        BitString.ofList n word := by
    change BinaryField.basisEquivBits B (BinaryField.ofBits B (BitString.ofList n word)) = _
    rw [← BinaryField.basisEquivBits_symm_apply, AddEquiv.apply_symm_apply]
  cases h : plan.source z with
  | none => simp [ReedSolomonQueryPlan.word, h, ← hbits]
  | some a => simp [ReedSolomonQueryPlan.word, h, hbits]

/-- A terminal basis and agreement on every encoded source identify the compiled plan. -/
theorem ofPathFrames_eq_ofQueryPlan_of_source {k : ℕ} (B : Module.Basis (Fin n) (ZMod 2) F)
    (table : List (List (List Bool))) (frames : List ReedSolomonPathFrame)
    (plan : ReedSolomonQueryPlan F Addr) (encode : Addr → Bool × List Bool)
    (terminal : Module.Basis (Fin k) (ZMod 2) plan.domain)
    (hsource : ∀ z, (plan.source z).map encode =
      some (reedSolomonPathRequest table frames
        (List.ofFn (BinaryField.basisEquivBits B z.val)))) :
    let points := (BitString.enum k).map (BinaryField.basisEquivBits terminal).symm
    ofPathFrames n table frames
      (List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (terminal i).val)) =
      ofQueryPlan B plan encode points := by
  have hk : k ≤ 6 := by
    have hsmall := plan.small
    rwa [Module.finrank_eq_card_basis terminal, Fintype.card_fin] at hsmall
  dsimp only
  unfold ofPathFrames ofQueryPlan typedSourceRows
  rw [reedSolomonLeafPointWords_of_basis B terminal hk]
  simp only [List.map_map, Function.comp_def, hsource]

end TypedPlan

/-- For a typed path, the executable compiler yields the same leaf plan as the typed
source specification, in the order of the terminal basis masks. -/
theorem ofPathFrames_eq_ofQueryPlan {F : Type} [Field F] [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] {n : ℕ} {bases : ReedSolomonBases F}
    {L : Submodule (ZMod 2) F} (B : Module.Basis (Fin n) (ZMod 2) F)
    {table : List (List (List Bool))} (htable : BinaryField.IsMulTable B table)
    (path : AdditiveReedSolomonPath bases L)
    (terminal : Module.Basis (Fin (Module.finrank (ZMod 2) path.queryPlan.domain))
      (ZMod 2) path.queryPlan.domain) :
    let points := (BitString.enum _).map (BinaryField.basisEquivBits terminal).symm
    ofPathFrames n table (path.requestFrames B)
      (List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (terminal i).val)) =
      ofQueryPlan B path.queryPlan (reedSolomonOracleCodec B bases L).encodeQuery points := by
  exact ofPathFrames_eq_ofQueryPlan_of_source B table (path.requestFrames B) path.queryPlan
    (reedSolomonOracleCodec B bases L).encodeQuery terminal
    (reedSolomonPathRequest_eq_encodeQuery B htable path)

end ReedSolomonLeafRequestPlan

end Cslib.PCP
