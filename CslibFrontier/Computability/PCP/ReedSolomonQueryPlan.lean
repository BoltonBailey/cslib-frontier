/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonProofTree
public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import Mathlib.FieldTheory.Finiteness

/-!
# Query addresses for additive Reed–Solomon paths

For fixed row and column choices in [BenSassonSudan2008], Definition 6.7 and
Remark 6.8, each coordinate of the leaf word can be routed back to a single
coordinate of the original word or proof. The route is independent of the
answers. The resulting finite query set has size at most 64, as in the query
part of Proposition 6.9. The oracle program reads those addresses and tests
the reconstructed leaf word. The encoded verifier and other resource bounds
are tracked in #10719.
-/

public section

namespace Cslib.PCP

open Code Module

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- An address of one proof value at some node of the recursive tree. -/
inductive AdditiveReedSolomonProofAddress (bases : ReedSolomonBases F) :
    Submodule (ZMod 2) F → Type _
  | value {L : Submodule (ZMod 2) F} (h : 7 ≤ finrank (ZMod 2) L)
      (a : (reedSolomonSplitOfSubmodule bases L h).proofAddresses L) :
      AdditiveReedSolomonProofAddress bases L
  | row {L : Submodule (ZMod 2) F} (h : 7 ≤ finrank (ZMod 2) L)
      (label : (reedSolomonSplitOfSubmodule bases L h).rowLabels)
      (a : AdditiveReedSolomonProofAddress bases
        ((reedSolomonSplitOfSubmodule bases L h).rowSpace label)) :
      AdditiveReedSolomonProofAddress bases L
  | column {L : Submodule (ZMod 2) F} (h : 7 ≤ finrank (ZMod 2) L)
      (x : (reedSolomonSplitOfSubmodule bases L h).columnLabels)
      (a : AdditiveReedSolomonProofAddress bases
        (reedSolomonSplitOfSubmodule bases L h).columnSpace) :
      AdditiveReedSolomonProofAddress bases L

variable {bases : ReedSolomonBases F}

/-- Read a single off-graph value from the indicated node of the proof tree. -/
@[expose] noncomputable def AdditiveReedSolomonProofTree.read :
    {L : Submodule (ZMod 2) F} → AdditiveReedSolomonProofTree bases L →
      AdditiveReedSolomonProofAddress bases L → F
  | _, .node _ values _ _, .value _ a => values a
  | _, .node _ _ rows _, .row _ label a => (rows label).read a
  | _, .node _ _ _ columns, .column _ x a => (columns x).read a
  | _, .leaf hsmall, .value h _ => False.elim (by omega)
  | _, .leaf hsmall, .row h _ _ => False.elim (by omega)
  | _, .leaf hsmall, .column h _ _ => False.elim (by omega)

/-- Fill a recursive proof tree with replies to its typed addresses. -/
noncomputable def AdditiveReedSolomonProofTree.ofReplies [FiniteDimensional (ZMod 2) F]
    {L : Submodule (ZMod 2) F} (reply : AdditiveReedSolomonProofAddress bases L → F) :
    AdditiveReedSolomonProofTree bases L :=
  if hsmall : finrank (ZMod 2) L ≤ 6 then .leaf hsmall else
    have hlarge : 7 ≤ finrank (ZMod 2) L := by omega
    .node hlarge (fun a => reply (.value hlarge a))
      (fun label => ofReplies (fun a => reply (.row hlarge label a)))
      (fun x => ofReplies (fun a => reply (.column hlarge x a)))
termination_by finrank (ZMod 2) L
decreasing_by
  · exact (finrank_children_lt_of_reedSolomonSplitOfSubmodule bases L hlarge).1 label
  · exact (finrank_children_lt_of_reedSolomonSplitOfSubmodule bases L hlarge).2

/-- Reading the tree filled by a reply function recovers that function at every address. -/
theorem AdditiveReedSolomonProofTree.read_ofReplies [FiniteDimensional (ZMod 2) F]
    {L : Submodule (ZMod 2) F} (reply : AdditiveReedSolomonProofAddress bases L → F)
    (a : AdditiveReedSolomonProofAddress bases L) : (ofReplies reply).read a = reply a := by
  induction a with
  | value h a => rw [ofReplies, dite_eq_right (by omega), read]
  | row h label a ih | column h label a ih =>
    rw [ofReplies, dite_eq_right (by omega), read]
    exact ih _

/-- Addresses sufficient to reconstruct a single leaf word. A missing source means that
the combined table gives zero at that coordinate. -/
structure ReedSolomonQueryPlan (F : Type*) [Field F] [Algebra (ZMod 2) F] (Addr : Type*) where
  /-- The leaf evaluation subspace. -/
  domain : Submodule (ZMod 2) F
  /-- The leaf stops at dimension at most six. -/
  small : finrank (ZMod 2) domain ≤ 6
  /-- Source address of each field value of the leaf word. -/
  source : domain → Option Addr

namespace ReedSolomonQueryPlan

variable {Addr Src : Type*}

/-- Compose each planned address with a partial address translation. -/
@[expose] def pullback (plan : ReedSolomonQueryPlan F Addr) (route : Addr → Option Src) :
    ReedSolomonQueryPlan F Src :=
  ⟨plan.domain, plan.small, fun z => (plan.source z).bind route⟩

/-- Recover the leaf word from replies to the planned addresses. -/
@[expose] def word (plan : ReedSolomonQueryPlan F Addr) (reply : Addr → F) : plan.domain → F :=
  fun z => ((plan.source z).map reply).getD 0

/-- Reading a pulled-back plan gives the original plan the routed replies, with zero
at addresses that have no route. -/
theorem word_pullback (plan : ReedSolomonQueryPlan F Addr) (route : Addr → Option Src)
    (reply : Src → F) :
    (plan.pullback route).word reply =
      plan.word (fun a => ((route a).map reply).getD 0) := by
  funext z
  cases h : plan.source z <;> simp [word, pullback, h]

variable [FiniteDimensional (ZMod 2) F]

/-- The distinct oracle addresses used by the plan. -/
@[expose] noncomputable def addresses (plan : ReedSolomonQueryPlan F Addr) : Finset Addr :=
  open Classical in
  letI : Finite F := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite plan.domain
  Finset.univ.biUnion fun z => (plan.source z).toFinset

/-- A source address of any leaf point belongs to the plan's query set. -/
theorem mem_addresses_of_source_eq_some (plan : ReedSolomonQueryPlan F Addr)
    {z : plan.domain} {a : Addr} (h : plan.source z = some a) : a ∈ plan.addresses := by
  classical
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite plan.domain
  exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, by simp [h]⟩

/-- At most one source per leaf coordinate and at most 64 coordinates. -/
theorem card_addresses_le (plan : ReedSolomonQueryPlan F Addr) : plan.addresses.card ≤ 64 := by
  classical
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite plan.domain
  refine Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ => 1) fun z _ => ?_).trans ?_)
  · cases plan.source z <;> simp
  · rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    exact Nat.pow_le_pow_right (by decide) plan.small

/-- Oracles that agree on the query set give the same leaf word. -/
theorem word_eq_of_eqOn_addresses (plan : ReedSolomonQueryPlan F Addr) {a b : Addr → F}
    (h : Set.EqOn a b plan.addresses) : plan.word a = plan.word b := by
  funext z
  cases hz : plan.source z with
  | none => simp only [word, hz, Option.map_none, Option.getD_none]
  | some addr =>
    simpa only [word, hz, Option.map_some, Option.getD_some] using
      h (plan.mem_addresses_of_source_eq_some hz)

end ReedSolomonQueryPlan

namespace AdditiveReedSolomonPath

/-- Translate a request from a selected row to the parent word or proof. -/
@[expose] noncomputable def routeRow {L : Submodule (ZMod 2) F}
    (h : 7 ≤ finrank (ZMod 2) L) (label : (reedSolomonSplitOfSubmodule bases L h).rowLabels) :
    let child := (reedSolomonSplitOfSubmodule bases L h).rowSpace label
    (child ⊕ AdditiveReedSolomonProofAddress bases child) →
      Option (L ⊕ AdditiveReedSolomonProofAddress bases L) :=
  let split := reedSolomonSplitOfSubmodule bases L h
  Sum.elim
    (fun z => (split.tableSource L z (split.vertical.eval label)).map (Sum.map id (.value h)))
    (fun a => some (.inr (.row h label a)))

/-- Translate a request from a selected column to the parent word or proof. -/
@[expose] noncomputable def routeColumn {L : Submodule (ZMod 2) F}
    (h : 7 ≤ finrank (ZMod 2) L) (x : (reedSolomonSplitOfSubmodule bases L h).columnLabels) :
    let child := (reedSolomonSplitOfSubmodule bases L h).columnSpace
    (child ⊕ AdditiveReedSolomonProofAddress bases child) →
      Option (L ⊕ AdditiveReedSolomonProofAddress bases L) :=
  let split := reedSolomonSplitOfSubmodule bases L h
  Sum.elim
    (fun y => (split.tableSource L x y).map (Sum.map id (.value h)))
    (fun a => some (.inr (.column h x a)))

/-- Compile a path to the original word and proof addresses. A recursive word address
is routed through the parent table, while a recursive proof address gains a branch
prefix. -/
@[expose] noncomputable def queryPlan : {L : Submodule (ZMod 2) F} →
    AdditiveReedSolomonPath bases L →
      ReedSolomonQueryPlan F (L ⊕ AdditiveReedSolomonProofAddress bases L)
  | L, .leaf hsmall => ⟨L, hsmall, fun z => some (.inl z)⟩
  | _, .row h label path => path.queryPlan.pullback (routeRow h label)
  | _, .column h x path => path.queryPlan.pullback (routeColumn h x)

/-- Reconstructing the planned leaf word and testing Reed–Solomon membership gives exactly
the fixed-path check. -/
theorem acceptsPath_iff_queryPlan {L : Submodule (ZMod 2) F}
    (path : AdditiveReedSolomonPath bases L) (tree : AdditiveReedSolomonProofTree bases L)
    (word : L → F) :
    tree.AcceptsPath path word ↔
      path.queryPlan.word (Sum.elim word tree.read) ∈
        reedSolomon Subtype.val (Nat.card path.queryPlan.domain / 8) := by
  induction path with
  | leaf hsmall =>
    cases tree with
    | leaf => rfl
    | node h => omega
  | @row L h choice path ih | @column L h choice path ih =>
    cases tree with
    | leaf hsmall => omega
    | node hlarge values rows columns =>
      rw [AdditiveReedSolomonProofTree.AcceptsPath, ih, queryPlan,
        ReedSolomonQueryPlan.word_pullback]
      refine Iff.of_eq (congrArg (· ∈ reedSolomon _ _) (congrArg _ (funext fun a => ?_)))
      cases a with
      | inr => rfl
      | inl z =>
        dsimp only [routeRow, routeColumn, ReedSolomonSplit.combinedTable, Sum.elim_inl]
        cases (reedSolomonSplitOfSubmodule bases L h).tableSource L _ _ with
        | none => rfl
        | some s => cases s <;> rfl

end AdditiveReedSolomonPath

namespace ReedSolomonQueryPlan

open OracleComp

variable {G Addr : Type} [Field G] [Algebra (ZMod 2) G] [FiniteDimensional (ZMod 2) G]

/-- Read each planned address once, and check the reconstructed leaf word. -/
@[expose] noncomputable def oracleCheck (plan : ReedSolomonQueryPlan G Addr) :
    OracleComp (fun _ : Addr => G) Bool :=
  open Classical in do
  let replies ← plan.addresses.toList.mapM fun a => do
    let value ← query (spec := fun _ : Addr => G) a
    return (a, value)
  return decide (plan.word (fun a => (replies.lookup a).getD 0) ∈
    reedSolomon Subtype.val (Nat.card plan.domain / 8))

/-- The oracle program uses at most 64 field-value queries for any reply sequence. -/
theorem isQueryBounded_oracleCheck (plan : ReedSolomonQueryPlan G Addr) :
    plan.oracleCheck.IsQueryBounded 64 := by
  classical
  exact ((IsCostBounded.mapM (n := 1) fun a _ =>
    (IsCostBounded.query a).bind fun _ => .pure _ 0).bind fun _ => .pure _ 0).mono (by
      simpa only [Nat.mul_one, Nat.add_zero, Finset.length_toList] using plan.card_addresses_le)

/-- Every query belongs to the plan's address set, regardless of the preceding replies. -/
theorem queriesSatisfy_oracleCheck (plan : ReedSolomonQueryPlan G Addr) :
    QueriesSatisfy (· ∈ plan.addresses) plan.oracleCheck := by
  classical
  exact (QueriesSatisfy.mapM fun a ha =>
    (QueriesSatisfy.query (Finset.mem_toList.mp ha)).bind fun _ => .pure _).bind fun _ => .pure _

/-- With deterministic oracle replies, the program checks precisely the reconstructed
leaf word. -/
theorem evalPure_oracleCheck (plan : ReedSolomonQueryPlan G Addr) (reply : Addr → G) :
    evalPure reply plan.oracleCheck = true ↔
      plan.word reply ∈ reedSolomon Subtype.val (Nat.card plan.domain / 8) := by
  classical
  simp only [oracleCheck, evalPure_bind, evalPure_mapM, evalPure_query, evalPure_pure,
    decide_eq_true_eq]
  rw [plan.word_eq_of_eqOn_addresses fun a ha => by
    rw [List.lookup_graph reply (Finset.mem_toList.mpr ha), Option.getD_some]]

end ReedSolomonQueryPlan

open OracleComp in
/-- The fixed-path oracle program agrees with the path semantics under the original word
and proof-tree replies. -/
theorem AdditiveReedSolomonPath.evalPure_queryPlan_oracleCheck
    {G : Type} [Field G] [Algebra (ZMod 2) G] [FiniteDimensional (ZMod 2) G]
    {bases : ReedSolomonBases G} {L : Submodule (ZMod 2) G}
    (path : AdditiveReedSolomonPath bases L) (tree : AdditiveReedSolomonProofTree bases L)
    (word : L → G) :
    evalPure (Sum.elim word tree.read) path.queryPlan.oracleCheck = true ↔
      tree.AcceptsPath path word :=
  (path.queryPlan.evalPure_oracleCheck _).trans (path.acceptsPath_iff_queryPlan tree word).symm

end Cslib.PCP
