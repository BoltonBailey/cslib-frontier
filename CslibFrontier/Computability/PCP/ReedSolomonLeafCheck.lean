/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
public import CslibFrontier.Computability.PCP.ReedSolomonLeafRequests
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.RealizePPT

/-!
# The terminal Reed–Solomon codeword check in coordinates

Given the full leaf word as ordered evaluation-point and value pairs, interpolate from
the first eighth of the pairs and check agreement at every point. This implements the membership
test in the base case of [BenSassonSudan2008], Definition 6.7, which checks the entire word when
the domain has at most 64 points. For a leaf size divisible by eight, the strict cutoff
`size / 8` corresponds to the paper's inclusive degree `size / 8 - 1`.
A multiplication table and the coordinate width are inputs to the machine.
For an encoded query plan the reader assembles the leaf word before running the membership
test. This step is used in the assembled encoded verifier tracked in #10719.
-/

public section

namespace Cslib.PCP

open BinaryField HardnessEncoding Probability Turing.MultiTapeTM

/-- Check a list of point-value pairs against the interpolant of its first eighth.
All values are compared as fixed-width basis words. -/
def reedSolomonLeafCheck (tab : List (List (List Bool))) (w : ℕ)
    (word : List (List Bool × List Bool)) : Bool :=
  let samples := word.take (word.length / 8)
  word.all fun (point, value) => decide (interpolateVal tab w samples point = value)

/-- Over an explicit binary field of width at least two, the check decides Reed–Solomon
membership at cutoff `points.length / 8` from the distinct evaluation points and their
encoded values. An empty interpolation sample gives the zero polynomial. -/
theorem reedSolomonLeafCheck_eq_true {ι : Type*} {w : ℕ} (hw : 2 ≤ w)
    {tab : List (List (List Bool))} (htab : IsMulTable (basis (by omega : w ≠ 0)) tab)
    (α : ι ↪ BinaryField w) (v : ι → BinaryField w)
    (points : List ι) (hn : points.Nodup) (hall : ∀ i, i ∈ points) :
    let bits := equivBits (by omega : w ≠ 0)
    let rows := points.map fun i => (List.ofFn (bits (α i)), List.ofFn (bits (v i)))
    reedSolomonLeafCheck tab w rows = true ↔ v ∈ Code.reedSolomon α (points.length / 8) := by
  classical
  have hw0 : w ≠ 0 := by omega
  let bits := equivBits hw0
  let encode := bits.toEquiv.toEmbedding.trans (encBitString w)
  let decode := fieldOfBits (basis hw0)
  let row (i : ι) := (encode (α i), encode (v i))
  let nodes := points.take (points.length / 8)
  have hnodes : nodes.Nodup := hn.take
  have hsize : nodes.toFinset.card = points.length / 8 := by
    rw [List.toFinset_card_of_nodup hnodes]
    simp only [nodes, List.length_take, min_eq_left (Nat.div_le_self _ _)]
  have hdecode (x : BinaryField w) : decode (encode x) = x := by
    change fieldOfBits (basis hw0) (List.ofFn (bits x)) = x
    rw [fieldOfBits_ofFn, AddEquiv.symm_apply_apply]
  let interpolant := Lagrange.interpolate nodes.toFinset α v
  have hpoint (i : ι) :
      interpolateVal tab w (nodes.map row) (row i).1 = (row i).2 ↔
        interpolant.eval (α i) = v i := by
    have hx : decode ∘ α.trans encode = α := funext fun j => hdecode (α j)
    have hy : decode ∘ (encode ∘ v) = v := funext fun j => hdecode (v j)
    have heval := fieldOfBits_interpolateVal hw htab (α.trans encode) nodes hnodes
      (encode ∘ v) (row i).1
    dsimp only at heval
    change decode (interpolateVal tab w (nodes.map row) (row i).1) =
      (Lagrange.interpolate nodes.toFinset (decode ∘ α.trans encode) (decode ∘ (encode ∘ v))).eval
        (decode (encode (α i))) at heval
    rw [hx, hy, hdecode] at heval
    constructor
    · intro h
      rw [← heval, h]
      exact hdecode _
    · intro h
      apply (fieldOfBits_eq_iff_of_length (basis hw0)
        (by simp [interpolateVal]) List.length_ofFn).mp
      exact heval.trans (h.trans (hdecode (v i)).symm)
  have hcheck : reedSolomonLeafCheck tab w (points.map row) = true ↔
      ∀ i, interpolant.eval (α i) = v i := by
    simp only [reedSolomonLeafCheck, List.length_map, ← List.map_take, List.all_map,
      List.all_eq_true, Function.comp_apply]
    constructor
    · intro h i
      exact (hpoint i).mp (of_decide_eq_true (h i (hall i)))
    · intro h i _
      exact decide_eq_true ((hpoint i).mpr (h i))
  change reedSolomonLeafCheck tab w (points.map row) = true ↔ _
  rw [hcheck, Code.mem_reedSolomon]
  constructor
  · intro h
    exact ⟨interpolant, hsize ▸ Lagrange.degree_interpolate_lt v α.injective.injOn, funext h⟩
  · rintro ⟨p, hp, h⟩ i
    have hinterp : p = interpolant :=
      Lagrange.eq_interpolate_of_eval_eq v α.injective.injOn (hsize.symm ▸ hp)
        (fun j _ => congrFun h j)
    exact hinterp ▸ congrFun h i

attribute [local fun_prop] computableInPolyTime_interpolateVal

/-- The terminal check runs in polynomial time in the table, unary coordinate width,
and the framed list of pairs of raw coordinate words. -/
theorem computableInPolyTime_reedSolomonLeafCheck {γ : Type} {input : γ ↪ List Bool}
    {tab : γ → List (List (List Bool))} {w : γ → ℕ} {word : γ → List (List Bool × List Bool)}
    (htab : ComputableInPolyTime tab input encTable) (hw : ComputableInPolyTime w input encUnary)
    (hword : ComputableInPolyTime word input (encList (encProd encBits encBits))) :
    ComputableInPolyTime (fun x => reedSolomonLeafCheck (tab x) (w x) (word x)) input encBool := by
  realize_ppt [reedSolomonLeafCheck]

/-- Read the supplied plan's oracle replies and check the assembled Reed–Solomon leaf word. -/
def reedSolomonLeafOracleCheck (tab : List (List (List Bool)))
    (plan : ReedSolomonLeafRequestPlan) : FunctionOracleComp Bool Bool :=
  reedSolomonLeafCheck tab plan.width <$> plan.read

/-- With fixed replies the leaf oracle checker evaluates the explicitly assembled word. -/
theorem run_reedSolomonLeafOracleCheck_eq_assemble (tab : List (List (List Bool)))
    (plan : ReedSolomonLeafRequestPlan) (reply : Bool × List Bool → List Bool) :
    (reedSolomonLeafOracleCheck tab plan).run (fun q => pure (reply q)) =
      pure (reedSolomonLeafCheck tab plan.width (plan.assemble (plan.requests.map reply))) := by
  simp only [reedSolomonLeafOracleCheck, ProbOracleComp.run_map, plan.run_read_eq_assemble,
    map_pure]

/-- Leaf membership pays only the reader's charge for the listed external requests. -/
theorem isCostBounded_reedSolomonLeafOracleCheck (tab : List (List (List Bool)))
    (plan : ReedSolomonLeafRequestPlan) (coinCost : ℕ → ℕ) (queryCost : ℕ) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (reedSolomonLeafOracleCheck tab plan) (plan.requests.length * queryCost) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (plan.isCostBounded_read coinCost queryCost)

/-- Checking the assembled leaf adds no external queries to the reader's list. -/
theorem queriesSatisfy_reedSolomonLeafOracleCheck (tab : List (List (List Bool)))
    (plan : ReedSolomonLeafRequestPlan) :
    (reedSolomonLeafOracleCheck tab plan).QueriesSatisfy (· ∈ plan.requests) :=
  (OracleComp.queriesSatisfy_map_iff _ _).mpr plan.queriesSatisfy_read

/-- Interpreting the first frame in the fixed reply oracle preserves the leaf decision. -/
theorem run_reedSolomonLeafOracleCheck_ofPathFrames_cons (width : ℕ)
    (table : List (List (List Bool)))
    (frame : ReedSolomonPathFrame) (frames : List ReedSolomonPathFrame)
    (terminal : List (List Bool)) (reply : Bool × List Bool → List Bool) :
    (reedSolomonLeafOracleCheck table
      (ReedSolomonLeafRequestPlan.ofPathFrames width table (frame :: frames) terminal)).run
      (fun a => pure (reply a)) =
    (reedSolomonLeafOracleCheck table
      (ReedSolomonLeafRequestPlan.ofPathFrames width table frames terminal)).run
      (fun a => pure
        (reply (reedSolomonPullbackRequest table frame.parent frame.row frame.choice a))) := by
  simp only [reedSolomonLeafOracleCheck, ProbOracleComp.run_map,
    ReedSolomonLeafRequestPlan.width_ofPathFrames,
    ReedSolomonLeafRequestPlan.run_read_ofPathFrames_cons]

/-- The leaf decision depends only on the fixed-width views of the planned replies. -/
theorem run_reedSolomonLeafOracleCheck_congr (tab : List (List (List Bool)))
    (plan : ReedSolomonLeafRequestPlan) {left right : Bool × List Bool → List Bool}
    (h : ∀ q ∈ plan.requests,
      BitString.ofList plan.width (left q) = BitString.ofList plan.width (right q)) :
    (reedSolomonLeafOracleCheck tab plan).run (fun q => pure (left q)) =
      (reedSolomonLeafOracleCheck tab plan).run (fun q => pure (right q)) := by
  simp only [reedSolomonLeafOracleCheck, ProbOracleComp.run_map, plan.run_read_congr h]

attribute [local fun_prop] computableInPolyTime_reedSolomonLeafCheck

/-- Reading a computed encoded plan and checking the assembled word is strict oracle PPT.
The runtime charges for the encoded plan, the supplied multiplication table, the reply prefixes
and the deterministic leaf test. -/
theorem isOraclePPTOn_reedSolomonLeafOracleCheck {γ : Type} {input : γ ↪ List Bool}
    {tab : γ → List (List (List Bool))} {plan : γ → ReedSolomonLeafRequestPlan}
    (htab : ComputableInPolyTime tab input encTable)
    (hplan : ComputableInPolyTime plan input ReedSolomonLeafRequestPlan.enc) :
    IsOraclePPTOn input encBool (fun x => reedSolomonLeafOracleCheck (tab x) (plan x)) := by
  have _ := ReedSolomonLeafRequestPlan.isOraclePPTOn_read
  have _ := ReedSolomonLeafRequestPlan.enc_width_polyTime hplan
  realize_ppt [reedSolomonLeafOracleCheck]

/-- With fixed word replies and each leaf point listed once, the encoded reader and checker
return the same decision as the typed query plan over the decoded replies. -/
theorem run_reedSolomonLeafOracleCheck_ofQueryPlan {Addr : Type} {w : ℕ} (hw : 2 ≤ w)
    {tab : List (List (List Bool))} (htab : IsMulTable (basis (by omega : w ≠ 0)) tab)
    (plan : ReedSolomonQueryPlan (BinaryField w) Addr) (encode : Addr → Bool × List Bool)
    (points : List plan.domain) (hn : points.Nodup) (hall : ∀ i, i ∈ points)
    (reply : Bool × List Bool → List Bool) :
    let B := basis (by omega : w ≠ 0)
    let encoded := ReedSolomonLeafRequestPlan.ofQueryPlan B plan encode points
    (reedSolomonLeafOracleCheck tab encoded).run (fun a => pure (reply a)) =
      pure (OracleComp.evalPure (fun a => fieldOfBits B (reply (encode a))) plan.oracleCheck) := by
  classical
  dsimp only
  rw [reedSolomonLeafOracleCheck, ProbOracleComp.run_map,
    ReedSolomonLeafRequestPlan.run_read_ofQueryPlan, map_pure]
  apply congrArg pure
  apply Bool.eq_iff_iff.mpr
  have hcard : Nat.card plan.domain = points.length := by
    let := Fintype.ofFinite plan.domain
    rw [Nat.card_eq_fintype_card, hn.length_eq_card_of_forall_mem hall]
  rw [plan.evalPure_oracleCheck, hcard, ReedSolomonLeafRequestPlan.width_ofQueryPlan]
  exact reedSolomonLeafCheck_eq_true hw htab
    (Function.Embedding.subtype (· ∈ plan.domain)) _ points hn hall

private theorem run_reedSolomonLeafOracleCheck_ofQueryPlan_basis
    {Addr : Type} {w k : ℕ} (hw : 2 ≤ w)
    {tab : List (List (List Bool))} (htab : IsMulTable (basis (by omega : w ≠ 0)) tab)
    (plan : ReedSolomonQueryPlan (BinaryField w) Addr) (encode : Addr → Bool × List Bool)
    (terminal : Module.Basis (Fin k) (ZMod 2) plan.domain)
    (reply : Bool × List Bool → List Bool) :
    let B := basis (by omega : w ≠ 0)
    let points := (BitString.enum k).map (basisEquivBits terminal).symm
    let encoded := ReedSolomonLeafRequestPlan.ofQueryPlan B plan encode points
    (reedSolomonLeafOracleCheck tab encoded).run (fun a => pure (reply a)) =
      pure (OracleComp.evalPure (fun a => fieldOfBits B (reply (encode a))) plan.oracleCheck) :=
  run_reedSolomonLeafOracleCheck_ofQueryPlan hw htab plan encode _
    ((BitString.nodup_enum _).map (basisEquivBits terminal).symm.injective)
    (fun z => List.mem_map.mpr
      ⟨basisEquivBits terminal z, BitString.mem_enum _ _, AddEquiv.symm_apply_apply _ _⟩) reply

open Classical in
/-- A terminal plan with no routing frames decides Reed–Solomon membership of the
decoded input-channel word. Only the first `w` bits of each reply contribute. -/
theorem run_reedSolomonLeafOracleCheck_ofPathFrames_nil {w k : ℕ} (hw : 2 ≤ w) (hk : k ≤ 6)
    {tab : List (List (List Bool))} (htab : IsMulTable (basis (by omega : w ≠ 0)) tab)
    {L : Submodule (ZMod 2) (BinaryField w)} (b : Module.Basis (Fin k) (ZMod 2) L)
    (reply : Bool × List Bool → List Bool) :
    let B := basis (by omega : w ≠ 0)
    let parent := List.ofFn fun i => List.ofFn (basisEquivBits B (b i).val)
    let word := fun z : L => fieldOfBits B (reply (false, List.ofFn (basisEquivBits B z.val)))
    (reedSolomonLeafOracleCheck tab (ReedSolomonLeafRequestPlan.ofPathFrames w tab [] parent)).run
      (fun a => pure (reply a)) =
        pure (decide (word ∈ Code.reedSolomon Subtype.val (Nat.card L / 8))) := by
  intro B parent word
  have hsmall : Module.finrank (ZMod 2) L ≤ 6 := by
    simpa only [Module.finrank_eq_card_basis b, Fintype.card_fin] using hk
  let plan : ReedSolomonQueryPlan (BinaryField w) L := ⟨L, hsmall, some⟩
  let encode := fun z : L => (false, List.ofFn (basisEquivBits B z.val))
  have hsource (z : plan.domain) : (plan.source z).map encode =
      some (reedSolomonPathRequest tab [] (List.ofFn (basisEquivBits B z.val))) := by
    simp only [plan, encode, Option.map_some, reedSolomonPathRequest_nil]
  rw [ReedSolomonLeafRequestPlan.ofPathFrames_eq_ofQueryPlan_of_source
    B tab [] plan encode b hsource]
  have hrun := run_reedSolomonLeafOracleCheck_ofQueryPlan_basis hw htab plan encode b reply
  rw [hrun]
  apply congrArg pure
  apply Bool.eq_iff_iff.mpr
  rw [plan.evalPure_oracleCheck, decide_eq_true_eq]
  rfl

/-- Compile a typed path from its encoded frames and terminal basis. For every fixed function
oracle, the resulting leaf check returns the typed plan's decision on its decoded replies. -/
theorem run_reedSolomonLeafOracleCheck_ofPathFrames {w : ℕ} (hw : 2 ≤ w)
    {tab : List (List (List Bool))} (htab : IsMulTable (basis (by omega : w ≠ 0)) tab)
    {bases : ReedSolomonBases (BinaryField w)} {L : Submodule (ZMod 2) (BinaryField w)}
    (path : AdditiveReedSolomonPath bases L)
    (terminal : Module.Basis (Fin (Module.finrank (ZMod 2) path.queryPlan.domain))
      (ZMod 2) path.queryPlan.domain)
    (reply : Bool × List Bool → List Bool) :
    let B := basis (by omega : w ≠ 0)
    let encoded := ReedSolomonLeafRequestPlan.ofPathFrames w tab (path.requestFrames B)
      (List.ofFn fun i => List.ofFn (basisEquivBits B (terminal i).val))
    (reedSolomonLeafOracleCheck tab encoded).run (fun a => pure (reply a)) =
      pure (OracleComp.evalPure
        (fun a => fieldOfBits B (reply ((reedSolomonOracleCodec B bases L).encodeQuery a)))
        path.queryPlan.oracleCheck) := by
  dsimp only
  rw [ReedSolomonLeafRequestPlan.ofPathFrames_eq_ofQueryPlan _ htab path terminal]
  exact run_reedSolomonLeafOracleCheck_ofQueryPlan_basis hw htab _ _ terminal reply

end Cslib.PCP
