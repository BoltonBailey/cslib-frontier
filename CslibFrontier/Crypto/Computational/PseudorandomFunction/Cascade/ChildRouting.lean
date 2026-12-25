/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFree
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixHybrid.Split
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixHybrid.Independent
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Sum
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Split

/-!
# Prefix hybrids and adaptive child routing for the word cascade

Prefix-hybrid games, eager child-function tables, adaptive first-use child-channel routing, and
distribution-level equivalence laws for the word-cascade security proof of [BonehShoup2023],
v0.6, Sections 4.6.1 (printed pp. 151-154) and 6.4.2 (printed pp. 229-230).

## Main definitions

* `Cslib.Crypto.cascadePrefixHybridGame`: prefix hybrid game at block depth `depth`.
* `Cslib.Crypto.cascadeChildTableGame`: eager child-function game for adjacent cascade hybrids.
* `Cslib.Crypto.CascadeChildRouterState`, `Cslib.Crypto.cascadeChildRoute`,
  `Cslib.Crypto.cascadeChildRouter`: adaptive router assigning first-use channels to parents.
* `Cslib.Crypto.cascadeChildChannelOracle`, `Cslib.Crypto.CascadeChildPrefixState`,
  `Cslib.Crypto.cascadeChildPrefixOracle`, `Cslib.Crypto.cascadeChildPrefixGame`: channel-indexed
  and prefix-indexed lazy child oracles.
* `Cslib.Crypto.cascadeChildFiniteOracle`: finite presampled child-channel table oracle.

## Main results

* `Cslib.Crypto.eval_cascadePrefixHybridGame_zero`,
  `Cslib.Crypto.eval_cascadePrefixHybridGame_eq_ideal`,
  `Cslib.Crypto.isPPTOn_cascadePrefixHybridGame`: endpoint laws and PPT certificate for cascade
  prefix hybrids.
* `Cslib.Crypto.eval_cascadePrefixHybridGame_eq_childTables_real`,
  `Cslib.Crypto.eval_cascadePrefixHybridGame_succ_eq_childTables_ideal`: real and ideal
  child-table identities for adjacent cascade hybrids.
* `Cslib.Crypto.isQueryBounded_cascadeChildRouter`: query-budget preservation for the router.
* `Cslib.Crypto.runWith_cascadeChildRouter_eq_prefixGame`: channel-order routing preserves the
  prefix-indexed output law.
* `Cslib.Crypto.cascadeChildPrefixGame_eq_childTableGame`: lazy prefix game agrees with the eager
  child-table game.
* `Cslib.Crypto.runWith_cascadeChildChannelOracle_eq_finite`: lazy channel oracle agrees with a
  finite independent table for query-bounded clients.

## References

* [BonehShoup2023], v0.6, Section 4.6.1 (printed pp. 151-154) and Section 6.4.2
  (printed pp. 229-230).
-/

public section

namespace Cslib.Crypto

/-! ## Prefix hybrids -/

section PrefixHybrids

open Probability Turing.MultiTapeTM

/-- Run a cascade prefix hybrid. The level counts whole blocks; the shared word hybrid
cuts after `depth * inLen n` bits. -/
@[expose]
noncomputable def cascadePrefixHybridGame (valid : ℕ → List Bool → Bool)
    (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) (n depth : ℕ) : ProbComp Bool :=
  prefixHybridGame valid (cascadeFamily inLen family) adversary n (depth * inLen n)

/-- At depth zero the suffix is the entire query and the shared root is the real key. -/
theorem eval_cascadePrefixHybridGame_zero (valid : ℕ → List Bool → Bool)
    (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n 0) =
      ProbComp.eval (prfRealGameOn valid (cascadeFamily inLen family) adversary n) := by
  simpa only [cascadePrefixHybridGame, Nat.zero_mul] using
    eval_prefixHybridGame_zero valid (cascadeFamily inLen family) adversary n

/-- If the cut covers every valid query then the labels are independent ideal oracle replies. -/
theorem eval_cascadePrefixHybridGame_eq_ideal {valid : ℕ → List Bool → Bool}
    {inLen : ℕ → ℕ} (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) {n depth : ℕ}
    (hcut : ∀ query, valid n query = true → query.length ≤ depth * inLen n) :
    ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n depth) =
      ProbComp.eval (prfIdealGameOn valid id adversary n) := by
  simp only [cascadePrefixHybridGame, prefixHybridGame, prfIdealGameOn, id_eq,
    prefixHybridOracle_eq_cachedRandomFunctionOracle hcut (cascadeFamily_nil inLen family)]

/-- Certify the complete word-cascade hybrid against a strict oracle-PPT adversary. The evaluator,
block width and validity test are polynomial-time computable, and the base evaluator preserves the
key width on valid blocks. The parameter and depth are unary and the certificate charges the
encoded prefix cache. -/
theorem isPPTOn_cascadePrefixHybridGame {valid : ℕ → List Bool → Bool}
    {inLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    {adversary : OracleDistinguisher}
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hLen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hAdversary : IsOraclePPT encBool adversary) :
    IsPPTOn (encProd encUnary encUnary) encBool
      (fun p => cascadePrefixHybridGame valid inLen family adversary p.1 p.2) := by
  have hGame := isPPTOn_prefixHybridGame hValid (computableInPolyTime_cascadeFamily hIn hLen hEval)
    (fun seed suffix => (length_cascadeFamily hLen seed suffix).le) hAdversary
  exact hGame.preprocess (show ComputableInPolyTime (fun p : ℕ × ℕ => (p.1, p.2 * inLen p.1))
    (encProd encUnary encUnary) (encProd encUnary encUnary) by fun_prop)

end PrefixHybrids

/-! ## Eager child-function games -/

section ChildTables

open Probability

/-- Run the cascade client with prescribed child-function distribution and independent uniform
labels for words ending at or before the old depth. Invalid queries receive the empty word. -/
@[expose]
noncomputable def cascadeChildTableGame (valid : ℕ → List Bool → Bool)
    (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) (n depth : ℕ)
    [Fintype {word : List Bool // word.length ≤ depth * inLen n}]
    (children : PMF (BitString (depth * inLen n) → BitString (inLen n) → BitString n)) :
    PMF Bool :=
  (PMF.uniformOfFintype ({word : List Bool // word.length ≤ depth * inLen n} → BitString n)).bind
    fun short => children.bind fun child =>
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun request => PMF.pure (if valid n request.2 then
          prefixHybridSplitAnswer (cascadeFamily inLen family) short child request.2 else [])))
        (adversary n [])

/-- A multiple of `width` strictly larger than `depth * width` contains at least one more full
block of length `width`. -/
theorem add_width_le_of_dvd {width depth length : ℕ} (hdvd : width ∣ length)
    (hdepth : depth * width < length) : depth * width + width ≤ length := by
  obtain ⟨blocks, rfl⟩ := hdvd
  rw [← Nat.succ_mul, Nat.mul_comm width blocks]
  exact Nat.mul_le_mul_right width <| Nat.lt_of_not_ge fun h =>
    hdepth.not_ge (by simpa only [Nat.mul_comm width blocks] using Nat.mul_le_mul_right width h)

private theorem realChildAnswer_eq {inLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {valid : List Bool → Bool} {n depth : ℕ}
    (hwidth : 0 < inLen n)
    (hlen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (short parents : {word : List Bool // word.length ≤ depth * inLen n} → BitString n)
    (query : List Bool) (hv : valid query = true) (ha : inLen n ∣ query.length) :
    prefixHybridIndependentLabelOracle valid (cascadeFamily inLen family) short parents query =
      prefixHybridSplitAnswer (width := inLen n) (cascadeFamily inLen family) short
        (fun parent block => BitString.ofList n
          (family (List.ofFn (parents ⟨List.ofFn parent, by simp⟩)) (List.ofFn block))) query := by
  let cut := depth * inLen n
  by_cases h : cut < query.length
  · rw [prefixHybridSplitAnswer_of_lt_length h]
    have hcut : cut + inLen n ≤ query.length := add_width_le_of_dvd ha h
    have hparent : List.ofFn (BitString.ofList cut query) = query.take cut := by
      rw [← BitString.ofList_take]
      exact BitString.ofFn_ofList (by simp [Nat.min_eq_left h.le])
    let block := (query.drop cut).take (inLen n)
    have hblock : block.length = inLen n := by
      simp only [block, List.length_take, List.length_drop]
      omega
    have hbits : List.ofFn (BitString.ofList (inLen n) (query.drop cut)) = block := by
      rw [← BitString.ofList_take]
      exact BitString.ofFn_ofList hblock
    have hsplit : block ++ query.drop (cut + inLen n) = query.drop cut := by
      rw [← List.drop_drop]
      exact List.take_append_drop _ _
    let key := List.ofFn (parents ⟨query.take cut,
      (List.length_take ..).trans_le (Nat.min_le_left ..)⟩)
    have hkey : key.length = n := List.length_ofFn
    have hbase : (family key block).length = n :=
      (hlen key block (by rw [hkey, hblock])).trans hkey
    simp only [prefixHybridIndependentLabelOracle, hv, ↓reduceIte,
      show depth * inLen n < query.length from h, hparent, hbits]
    change cascadeFamily inLen family key (query.drop cut) =
      cascadeFamily inLen family (List.ofFn (BitString.ofList n (family key block)))
        (query.drop (cut + inLen n))
    rw [BitString.ofFn_ofList hbase, ← hsplit,
      cascadeFamily_append hlen key (by rw [hkey, hblock]),
      cascadeFamily_oneBlock (key := key) (block := block) (by rwa [hkey]) (by rw [hkey, hblock])]
  · have hs : query.length ≤ depth * inLen n := Nat.le_of_not_gt h
    rw [prefixHybridSplitAnswer_of_length_le hs]
    simp [prefixHybridIndependentLabelOracle, hv, show ¬ depth * inLen n < query.length from h,
      List.take_of_length_le hs, List.drop_eq_nil_of_le hs]

/-- In the real child-function world, independent parent keys reproduce the previous cascade
hybrid for a prefix-free client. The domain uses whole blocks, and the base family preserves
key width on such blocks. -/
theorem eval_cascadePrefixHybridGame_eq_childTables_real (valid : ℕ → List Bool → Bool)
    (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) (n depth : ℕ)
    [Fintype {word : List Bool // word.length ≤ depth * inLen n}]
    (hwidth : 0 < inLen n) (halign : ∀ query, valid n query = true → inLen n ∣ query.length)
    (hlen : ∀ key block, block.length = inLen key.length → (family key block).length = key.length)
    (hpf : IsPrefixFreeOn (valid n) n (adversary n [])) :
    ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n depth) =
      cascadeChildTableGame valid inLen family adversary n depth
        ((PMF.uniformOfFintype (BitString (depth * inLen n) → BitString n)).map fun keys =>
          fun parent block => BitString.ofList n
            (family (List.ofFn (keys parent)) (List.ofFn block))) := by
  let cut := depth * inLen n
  let Word := {word : List Bool // word.length ≤ cut}
  let encodeParent : BitString cut ↪ Word :=
    ⟨fun parent => ⟨List.ofFn parent, by simp⟩,
      fun _ _ h => List.ofFn_injective (congrArg Subtype.val h)⟩
  have hparents := PMF.uniformOfFintype_pi_map_comp_embedding (α := BitString n) encodeParent
  rw [cascadePrefixHybridGame, eval_prefixHybridGame_eq_independentLabels _ _ _ _ _
    (fun key word hk => (length_cascadeFamily hlen key word).trans hk) hpf]
  have horacle (short parents : Word → BitString n) (query : List Bool) :
      prefixHybridIndependentLabelOracle (valid n) (cascadeFamily inLen family)
        short parents query =
        if valid n query then
          prefixHybridSplitAnswer (width := inLen n) (cascadeFamily inLen family) short
            (fun parent block => BitString.ofList n
              (family (List.ofFn (parents (encodeParent parent))) (List.ofFn block))) query
        else [] := by
    cases hv : valid n query
    · simp [prefixHybridIndependentLabelOracle, hv]
    · simp only [↓reduceIte]
      exact realChildAnswer_eq hwidth hlen short parents query hv (halign query hv)
  unfold cascadeChildTableGame
  rw [← hparents, PMF.map_comp, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, horacle]
  rfl

/-- Independent uniform child functions reproduce the next cascade hybrid on aligned queries. -/
theorem eval_cascadePrefixHybridGame_succ_eq_childTables_ideal (valid : ℕ → List Bool → Bool)
    (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) (n depth : ℕ)
    [Fintype {word : List Bool // word.length ≤ depth * inLen n}]
    (hwidth : 0 < inLen n) (halign : ∀ query, valid n query = true → inLen n ∣ query.length) :
    ProbComp.eval (cascadePrefixHybridGame valid inLen family adversary n (depth + 1)) =
      cascadeChildTableGame valid inLen family adversary n depth
        (PMF.uniformOfFintype
          (BitString (depth * inLen n) → BitString (inLen n) → BitString n)) := by
  rw [cascadePrefixHybridGame, Nat.succ_mul, eval_prefixHybridGame_add_eq_split _ _ _ _ _ _
    hwidth (cascadeFamily_nil inLen family)
    (fun query hv h => add_width_le_of_dvd (halign query hv) h)]
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp [cascadeChildTableGame, PMF.bind_map, Function.comp_def]

end ChildTables

/-! ## Adaptive child routing -/

section ChildRouting

open Probability

/-- State of the adaptive router. A parent's position in `parents` is its channel number. -/
structure CascadeChildRouterState where
  /-- Parent prefixes of previously forwarded queries, in order of first appearance. -/
  parents : List (List Bool)
  /-- Uniform labels already assigned to valid queries ending at or before the cut. -/
  shortLabels : List (List Bool × List Bool)

/-- Route one cascade query. An invalid query leaves the state untouched.
A long query sends its next block to the channel for its parent prefix. Only the first
`n` bits of a child reply are used, which preserves replies of the intended width. -/
@[expose]
noncomputable def cascadeChildRoute (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n depth : ℕ) (query : List Bool)
    (state : CascadeChildRouterState) : FunctionOracleComp ℕ
    (List Bool × CascadeChildRouterState) :=
  if valid query then
    let width := inLen n
    let cut := depth * width
    if cut < query.length then do
      let parent := query.take cut
      let channel := state.parents.idxOf parent
      let parents := if channel = state.parents.length then state.parents ++ [parent]
        else state.parents
      let suffix := query.drop cut
      let label ← ProbOracleComp.query (spec := fun _ : ℕ × List Bool => List Bool)
        (channel, suffix.take width)
      return (cascadeFamily inLen family (label.take n) (suffix.drop width),
        { state with parents })
    else do
      let (label, shortLabels) ← ProbOracleComp.sample
        (cachedRandomFunctionOracle (fun _ => true) n query state.shortLabels)
      return (label, { state with shortLabels })
  else pure ([], state)

/-- Run the adaptive client using private random labels and child-oracle channels numbered
by the order in which parent prefixes are first encountered. -/
@[expose]
noncomputable def cascadeChildRouter (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n depth : ℕ)
    (program : FunctionOracleComp Unit Bool) : FunctionOracleComp ℕ Bool :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (fun request state => cascadeChildRoute valid inLen family n depth request.2 state))
    program).run ⟨[], []⟩

/-- Each original external query produces at most one child-oracle query. -/
theorem isQueryBounded_cascadeChildRouter (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n depth : ℕ)
    {program : FunctionOracleComp Unit Bool} {budget : ℕ}
    (h : program.IsQueryBounded budget) :
    (cascadeChildRouter valid inLen family n depth program).IsQueryBounded budget := by
  refine ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun q state => ?_) h _
  dsimp only [cascadeChildRoute]
  split
  · split
    · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
    · exact (ProbOracleComp.IsQueryBounded.sample _).bind_pure.mono (Nat.zero_le 1)
  · exact .pure _ _

end ChildRouting

/-! ## Distribution of adaptive child routing -/

section ChildRoutingLaw

open Probability

/-- The child oracle assigns an independent function to the next channel on its first use.
It reuses earlier functions and gives an empty reply to a channel that skips this order. -/
@[expose]
noncomputable def cascadeChildChannelOracle {width n : ℕ}
    (distribution : PMF (BitString width → BitString n)) (request : ℕ × List Bool) :
    StateT (List (BitString width → BitString n)) PMF (List Bool) := fun rows =>
  let respond := fun row : BitString width → BitString n =>
    List.ofFn (row (BitString.ofList width request.2))
  match rows[request.1]? with
  | some row => PMF.pure (respond row, rows)
  | none => if request.1 = rows.length then
      distribution.map fun row => (respond row, rows ++ [row])
    else PMF.pure ([], rows)

/-- The cached assignments in the prefix-indexed child game.
`width` is the input size of each child function and `n` is its output size. -/
structure CascadeChildPrefixState (width n : ℕ) where
  /-- Labels already assigned to valid queries at or before the cut. -/
  shortLabels : List (List Bool × List Bool)
  /-- Child functions already assigned to parents, keyed by the parent prefix word. -/
  parentRows : RandomOracle.Cache (fun _ : List Bool => BitString width → BitString n)

/-- Read or sample a short label or the child function for a long query's parent.
Invalid queries return the empty word and leave both caches untouched. -/
@[expose]
noncomputable def cascadeChildPrefixOracle (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n depth : ℕ)
    (distribution : PMF (BitString (inLen n) → BitString n)) (query : List Bool) :
    StateT (CascadeChildPrefixState (inLen n) n) PMF (List Bool) := fun cache =>
  if valid query then
    let width := inLen n
    let cut := depth * width
    if cut < query.length then
      let suffix := query.drop cut
      (RandomOracle.answer (fun _ => distribution) (query.take cut) cache.parentRows).map
        fun (row, rows) =>
          (cascadeFamily inLen family (List.ofFn (row (BitString.ofList width (suffix.take width))))
            (suffix.drop width), { cache with parentRows := rows })
    else
      (cachedDistOracle (fun _ => true) (BitString.uniformList n) query cache.shortLabels).map
        fun (label, short) => (label, { cache with shortLabels := short })
  else PMF.pure ([], cache)

/-- Sample each valid short word's label independently, and each long query's child function
independently at its parent prefix. Both assignments are retained for subsequent queries.
The child's input is the next block padded to width if the caller allows a partial block. -/
@[expose]
noncomputable def cascadeChildPrefixGame (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n depth : ℕ)
    (distribution : PMF (BitString (inLen n) → BitString n))
    (program : FunctionOracleComp Unit Bool) : PMF Bool :=
  (ProbOracleComp.runWith (fun request =>
    cascadeChildPrefixOracle valid inLen family n depth distribution request.2)
      program ⟨[], fun _ => none⟩).map Prod.fst

private theorem cache_append {α : Type} (parents : List (List Bool)) (rows : List α)
    (hlen : parents.length = rows.length) (parent : List Bool) (hfresh : parent ∉ parents)
    (row : α) :
    (fun key => (rows ++ [row])[(parents ++ [parent]).idxOf key]?) =
      Function.update (fun key => rows[parents.idxOf key]?) parent (some row) := by
  funext key
  by_cases heq : key = parent
  · subst key
    simp [List.idxOf_append_of_notMem hfresh, hlen]
  · rw [Function.update_of_ne heq]
    by_cases hmem : key ∈ parents
    · rw [List.idxOf_append_of_mem hmem,
        List.getElem?_append_left (hlen ▸ List.idxOf_lt_length_iff.mpr hmem)]
    · simp [List.idxOf_append_of_notMem hmem, List.idxOf_eq_length_iff.mpr hmem, heq, hlen]

private def toPrefixState {width n : ℕ} (router : CascadeChildRouterState)
    (rows : List (BitString width → BitString n)) : CascadeChildPrefixState width n :=
  ⟨router.shortLabels, fun key => rows[router.parents.idxOf key]?⟩

private def alignedState {width n : ℕ} (router : CascadeChildRouterState)
    (rows : List (BitString width → BitString n)) : Prop :=
  router.parents.length = rows.length

private theorem routedOracle_step (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n depth : ℕ)
    (distribution : PMF (BitString (inLen n) → BitString n)) (query : List Bool)
    (router : CascadeChildRouterState) (rows : List (BitString (inLen n) → BitString n))
    (hstate : alignedState router rows) :
    ((ProbOracleComp.runWith (cascadeChildChannelOracle distribution)
        (cascadeChildRoute valid inLen family n depth query router) rows).map
      (fun x => (x.1.1, toPrefixState x.1.2 x.2)) =
      cascadeChildPrefixOracle valid inLen family n depth distribution query
        (toPrefixState router rows)) ∧
    ∀ reply router' rows', ((reply, router'), rows') ∈
      (ProbOracleComp.runWith (cascadeChildChannelOracle distribution)
        (cascadeChildRoute valid inLen family n depth query router) rows).support →
        alignedState router' rows' := by
  obtain ⟨parents, short⟩ := router
  change parents.length = rows.length at hstate
  by_cases hv : valid query = true
  · by_cases hl : depth * inLen n < query.length
    · let parent := query.take (depth * inLen n)
      let suffix := query.drop (depth * inLen n)
      let respond (row : BitString (inLen n) → BitString n) :=
        cascadeFamily inLen family
          (List.ofFn (row (BitString.ofList (inLen n) (suffix.take (inLen n)))))
          (suffix.drop (inLen n))
      by_cases hmem : parent ∈ parents
      · have hi : parents.idxOf parent < parents.length := List.idxOf_lt_length_iff.mpr hmem
        have hrow : rows[parents.idxOf parent]? = some (rows[parents.idxOf parent]'(hstate ▸ hi)) :=
          List.getElem?_eq_getElem (hstate ▸ hi)
        have hrouted : ProbOracleComp.runWith (cascadeChildChannelOracle distribution)
              (cascadeChildRoute valid inLen family n depth query ⟨parents, short⟩) rows =
            PMF.pure ((respond (rows[parents.idxOf parent]'(hstate ▸ hi)),
              ⟨parents, short⟩), rows) := by
          simp [cascadeChildRoute, hv, hl, parent, suffix, hi.ne, hrow,
            cascadeChildChannelOracle, pmf_norm, respond, List.take_of_length_le]
        rw [hrouted]
        refine ⟨by simp [cascadeChildPrefixOracle, hv, hl, toPrefixState, RandomOracle.answer,
            parent, suffix, hrow, respond, pmf_norm], fun _ _ _ hnext => ?_⟩
        obtain ⟨⟨_, rfl⟩, rfl⟩ := (PMF.mem_support_pure_iff _ _).mp hnext
        exact hstate
      · have hi : parents.idxOf parent = parents.length := List.idxOf_eq_length_iff.mpr hmem
        have hrow : rows[parents.idxOf parent]? = none := List.getElem?_eq_none (hi.trans hstate).ge
        have hrouted : ProbOracleComp.runWith (cascadeChildChannelOracle distribution)
              (cascadeChildRoute valid inLen family n depth query ⟨parents, short⟩) rows =
            distribution.map (fun row => ((respond row, ⟨parents ++ [parent], short⟩),
              rows ++ [row])) := by
          simp [cascadeChildRoute, hv, hl, cascadeChildChannelOracle,
            parent, suffix, hi, hstate, respond, List.take_of_length_le, pmf_norm]
        rw [hrouted]
        refine ⟨by simp [cascadeChildPrefixOracle, hv, hl, toPrefixState, RandomOracle.answer,
            hrow, parent, suffix, cache_append parents rows hstate parent hmem, respond,
            PMF.map_comp, Function.comp_def], fun _ _ _ hnext => ?_⟩
        obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
        cases heq
        simp [alignedState, hstate]
    · have hrouted : ProbOracleComp.runWith (cascadeChildChannelOracle distribution)
            (cascadeChildRoute valid inLen family n depth query ⟨parents, short⟩) rows =
          (cachedDistOracle (fun _ => true) (BitString.uniformList n) query short).map
            (fun (reply, short') => ((reply, ⟨parents, short'⟩), rows)) := by
        simp [cascadeChildRoute, hv, hl, cachedRandomFunctionOracle,
          eval_cachedSamplerOracle, BitString.eval_sampleList, PMF.map_comp, Function.comp_def,
          pmf_norm]
      rw [hrouted]
      refine ⟨by simp [cascadeChildPrefixOracle, hv, hl, toPrefixState, PMF.map_comp,
          Function.comp_def], fun _ _ _ hnext => ?_⟩
      obtain ⟨⟨_, _⟩, _, ⟨⟨_, rfl⟩, rfl⟩⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
      exact hstate
  · simp [cascadeChildRoute, cascadeChildPrefixOracle, hv, hstate, alignedState, PMF.pure_map]

/-- The first-use numbering of child functions preserves the output law for arbitrary adaptive
cascade clients. The channel oracle is used in order even though its interface accepts any
natural number. -/
theorem runWith_cascadeChildRouter_eq_prefixGame (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n depth : ℕ)
    (distribution : PMF (BitString (inLen n) → BitString n))
    (program : FunctionOracleComp Unit Bool) :
    (ProbOracleComp.runWith (cascadeChildChannelOracle distribution)
      (cascadeChildRouter valid inLen family n depth program) []).map Prod.fst =
      cascadeChildPrefixGame valid inLen family n depth distribution program := by
  unfold cascadeChildRouter cascadeChildPrefixGame
  rw [ProbOracleComp.runWith_map]
  let rstep := routedOracle_step valid inLen family n depth distribution
  simpa only [toPrefixState, StateT.run, List.getElem?_nil, PMF.map_comp, Function.comp_def,
    Prod.map_fst] using congrArg (PMF.map Prod.fst)
      (ProbOracleComp.runWith_run_interpret_map_state_of_invariant
        (fun req : Unit × List Bool => cascadeChildRoute valid inLen family n depth req.2)
        (cascadeChildChannelOracle distribution)
        (fun req => cascadeChildPrefixOracle valid inLen family n depth distribution req.2)
        toPrefixState alignedState (fun req s e hs => (rstep req.2 s e hs).2)
        (fun req s e hs => (rstep req.2 s e hs).1) program ⟨[], []⟩ [] rfl)

end ChildRoutingLaw

/-! ## Eager table law -/

section ChildTableLaw

open Probability
open scoped Cslib

private abbrev ShortWord (cut : ℕ) := {word : List Bool // word.length ≤ cut}

private abbrev ShortSpec (cut n : ℕ) := fun _ : ShortWord cut => BitString n

private abbrev ChildSpec (cut width n : ℕ) :=
  ShortSpec cut n ⊕ₒ (fun _ : BitString cut => BitString width → BitString n)

private noncomputable def tableDist {cut width n : ℕ}
    (child : PMF (BitString width → BitString n)) :
    (q : ShortWord cut ⊕ BitString cut) → PMF (ChildSpec cut width n q) :=
  OracleComp.sumHandler (fun _ => PMF.uniformOfFintype (BitString n)) (fun _ => child)

private def shortCache {cut n : ℕ} (cache : List (List Bool × List Bool)) :
    RandomOracle.Cache (ShortSpec cut n) :=
  fun query => (cache.lookup query.val).map (BitString.ofList n)

private def tableCache {cut width n : ℕ} (state : CascadeChildPrefixState width n) :
    RandomOracle.Cache (ChildSpec cut width n) :=
  RandomOracle.Cache.sum (shortCache state.shortLabels)
    (fun parent => state.parentRows (List.ofFn parent))

private def tableQuery {n : ℕ} (valid : List Bool → Bool) (cut width : ℕ)
    (evaluate : List Bool → List Bool → List Bool) (request : Unit × List Bool) :
    ProbOracleComp (ChildSpec cut width n) (List Bool) :=
  let query := request.2
  if valid query then
    if h : query.length ≤ cut then
      List.ofFn <$> ProbOracleComp.query (spec := ChildSpec cut width n) (.inl ⟨query, h⟩)
    else
      (fun row => evaluate (List.ofFn (row (BitString.ofList width (query.drop cut))))
        (query.drop (cut + width))) <$>
        ProbOracleComp.query (spec := ChildSpec cut width n) (.inr (BitString.ofList cut query))
  else pure []

private theorem shortCache_cons {cut n : ℕ} (cache : List (List Bool × List Bool))
    (query : ShortWord cut) (label : BitString n) :
    shortCache ((query.val, List.ofFn label) :: cache) =
      Function.update (shortCache cache) query (some label) := by
  funext word
  by_cases h : word = query
  · subst word
    simp [shortCache, BitString.ofList_ofFn]
  · simp [shortCache, Function.update_of_ne h, List.lookup_cons,
      beq_eq_false_iff_ne.mpr fun hv => h (Subtype.ext hv)]

private theorem shortCall_map {cut n : ℕ} (query : ShortWord cut)
    (cache : List (List Bool × List Bool))
    (hlen : ∀ entry ∈ cache, entry.2.length = n) :
    (cachedDistOracle (fun _ => true) (BitString.uniformList n) query.val cache).map
      (fun (label, next) => (label, shortCache next)) =
      (RandomOracle.answer (fun _ => PMF.uniformOfFintype (BitString n)) query
        (shortCache cache)).map (fun (label, next) => (List.ofFn label, next)) := by
  cases hc : cache.lookup query.val with
  | none =>
    rw [cachedDistOracle, ite_eq_left rfl, memoize_of_none _ _ _ hc,
      RandomOracle.answer_of_none _ _ _ (by simp [shortCache, hc])]
    simp [BitString.uniformList, shortCache_cons, PMF.map, pmf_norm]
  | some label =>
    obtain ⟨_, _, hcache, _⟩ := List.lookup_eq_some_iff.mp hc
    simp [cachedDistOracle, memoize_of_some _ _ _ _ hc, RandomOracle.answer, shortCache,
      hc, BitString.ofFn_ofList (hlen (query.val, label) (by simp [hcache])), pmf_norm]

private theorem tableStep {n depth : ℕ} (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (child : PMF (BitString (inLen n) → BitString n))
    (request : Unit × List Bool) (state : CascadeChildPrefixState (inLen n) n)
    (hlen : ∀ entry ∈ state.shortLabels, entry.2.length = n) :
    (cascadeChildPrefixOracle valid inLen family n depth child request.2 state).map
      (fun (reply, next) => (reply, tableCache (cut := depth * inLen n) next)) =
      ProbOracleComp.runWith (RandomOracle.answer (tableDist child))
        (tableQuery valid (depth * inLen n) (inLen n) (cascadeFamily inLen family) request)
        (tableCache state) := by
  by_cases hv : valid request.2 = true
  · by_cases hl : request.2.length ≤ depth * inLen n
    · simp only [cascadeChildPrefixOracle, tableQuery, hv, ↓reduceIte, Nat.not_lt.mpr hl,
        dite_eq_left hl, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, tableCache,
        tableDist, RandomOracle.answer_sum_inl, PMF.map_comp, Function.comp_def, Prod.map_apply,
        id_eq]
      simpa only [PMF.map_comp, Function.comp_def] using congrArg
        (PMF.map fun (label, next) => (label, RandomOracle.Cache.sum next
          fun parent : BitString (depth * inLen n) => state.parentRows (List.ofFn parent)))
        (shortCall_map ⟨request.2, hl⟩ state.shortLabels hlen)
    · let parent := BitString.ofList (depth * inLen n) request.2
      have hparent : List.ofFn parent = request.2.take (depth * inLen n) :=
        (congrArg List.ofFn (BitString.ofList_take _ _).symm).trans
          (BitString.ofFn_ofList (by simp [Nat.min_eq_left (Nat.le_of_not_ge hl)]))
      simp only [cascadeChildPrefixOracle, tableQuery, hv, ↓reduceIte, Nat.lt_of_not_ge hl,
        dite_eq_right hl,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, tableCache, tableDist,
        RandomOracle.answer_sum_inr, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq,
        BitString.ofList_take, List.drop_drop]
      cases hc : state.parentRows (List.ofFn parent) with
      | none =>
        simp [RandomOracle.answer, parent, hc, hparent ▸ hc, ← hparent, PMF.map_comp,
          Function.comp_def,
          Function.update_comp_eq_of_injective' state.parentRows List.ofFn_injective]
      | some row => simp [RandomOracle.answer, parent, hc, hparent ▸ hc, pmf_norm]
  · simp [cascadeChildPrefixOracle, tableQuery, hv, pmf_norm]

private theorem tableStep_width {n depth : ℕ} (valid : List Bool → Bool) (inLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (child : PMF (BitString (inLen n) → BitString n))
    (request : Unit × List Bool) (state : CascadeChildPrefixState (inLen n) n)
    (hlen : ∀ entry ∈ state.shortLabels, entry.2.length = n) (reply : List Bool)
    (next : CascadeChildPrefixState (inLen n) n)
    (hs : (reply, next) ∈
      (cascadeChildPrefixOracle valid inLen family n depth child request.2 state).support) :
    ∀ entry ∈ next.shortLabels, entry.2.length = n := by
  by_cases hv : valid request.2 = true
  · by_cases hl : depth * inLen n < request.2.length
    · simp only [cascadeChildPrefixOracle, hv, hl, ↓reduceIte, PMF.mem_support_map_iff] at hs
      obtain ⟨_, _, heq⟩ := hs
      exact (Prod.mk.inj heq).2 ▸ hlen
    · simp only [cascadeChildPrefixOracle, hv, hl, ↓reduceIte, PMF.mem_support_map_iff,
        cachedDistOracle] at hs
      obtain ⟨⟨label, cache⟩, hb, heq⟩ := hs
      exact (Prod.mk.inj heq).2 ▸ (RandomOracle.memoize_invariant
        (fun _ : List Bool => BitString.uniformList n) (fun _ l => l.length = n) request.2
        state.shortLabels hlen (fun _ => BitString.length_of_mem_support_uniformList)
        (label, cache) hb).2
  · simp only [cascadeChildPrefixOracle, ite_eq_right hv, PMF.mem_support_pure_iff] at hs
    exact (Prod.mk.inj hs).2 ▸ hlen

/-- The lazy prefix game has the eager child-table law with independent child functions.
This holds for adaptive clients with private coins and repeated queries. -/
theorem cascadeChildPrefixGame_eq_childTableGame (valid : ℕ → List Bool → Bool)
    (inLen : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) (n depth : ℕ)
    [Fintype {word : List Bool // word.length ≤ depth * inLen n}]
    (child : PMF (BitString (inLen n) → BitString n)) :
    cascadeChildPrefixGame (valid n) inLen family n depth child (adversary n []) =
      cascadeChildTableGame valid inLen family adversary n depth (PMF.pi (fun _ => child)) := by
  let cut := depth * inLen n
  let adapt := tableQuery (n := n) (valid n) cut (inLen n) (cascadeFamily inLen family)
  let distribution := tableDist (cut := cut) child
  let program := ProbOracleComp.simulate adapt (adversary n [])
  let initial : CascadeChildPrefixState (inLen n) n := ⟨[], fun _ => none⟩
  have hnil : tableCache (cut := cut) initial = fun _ => none := funext fun k => by cases k <;> rfl
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (fun request : Unit × List Bool => cascadeChildPrefixOracle (valid n) inLen family n depth
      child request.2)
    (fun request => ProbOracleComp.runWith (RandomOracle.answer distribution) (adapt request))
    (tableCache (cut := cut)) (fun state => ∀ entry ∈ state.shortLabels, entry.2.length = n)
    (tableStep_width (valid n) inLen family child)
    (tableStep (valid n) inLen family child) (adversary n []) initial (by simp [initial])
  calc
    _ = (ProbOracleComp.runWith (RandomOracle.answer distribution) program
          (fun _ => none)).map Prod.fst := by
      simpa only [cascadeChildPrefixGame, PMF.map_comp, Function.comp_def, hnil, program,
        ProbOracleComp.runWith_simulate] using congrArg (PMF.map Prod.fst) hsim
    _ = (PMF.pi distribution).bind (fun table =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
            (fun key => PMF.pure (table key))) program) :=
      (RandomOracle.interpret_prob_eq_lazy distribution program).symm
    _ = _ := by
      have hreply (table : (key : ShortWord cut ⊕ BitString cut) →
          ChildSpec cut (inLen n) n key) (request : Unit × List Bool) :
          OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle (fun key => PMF.pure (table key)))
            (adapt request) = PMF.pure (if valid n request.2 then
              prefixHybridSplitAnswer (cascadeFamily inLen family)
                (fun word => table (.inl word)) (fun parent => table (.inr parent)) request.2
            else []) := by
        by_cases hv : valid n request.2 = true
        · by_cases hl : request.2.length ≤ cut
          · simp [adapt, tableQuery, hv, hl, prefixHybridSplitAnswer_of_length_le hl, pmf_norm]
          · simp [adapt, tableQuery, hv, hl,
              prefixHybridSplitAnswer_of_lt_length (Nat.lt_of_not_ge hl), pmf_norm]
        · simp [adapt, tableQuery, hv, pmf_norm]
      simp only [program, ProbOracleComp.interpret_simulate, hreply]
      let eager (short : ShortWord cut → BitString n)
          (children : BitString cut → BitString (inLen n) → BitString n) :=
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun request =>
          PMF.pure (if valid n request.2 then
            prefixHybridSplitAnswer (cascadeFamily inLen family) short children request.2
          else []))) (adversary n [])
      rw [PMF.bind_pi_sum (β := ChildSpec cut (inLen n) n) distribution eager]
      change ((PMF.pi fun _ : ShortWord cut => PMF.uniformOfFintype (BitString n)).bind
        fun short => (PMF.pi fun _ : BitString cut => child).bind (eager short)) = _
      rw [PMF.pi_uniformOfFintype]; rfl

end ChildTableLaw

/-! ## Finite channel tables -/

section FiniteChildTable

open Probability

/-- Answer a child query from a finite table. The state counts the assigned channels.
Only the next unused channel may be assigned. A request outside the table or skipping ahead
returns the empty word and preserves the state. -/
@[expose]
noncomputable def cascadeChildFiniteOracle {count width n : ℕ}
    (table : Fin count → BitString width → BitString n) (request : ℕ × List Bool) :
    StateT ℕ PMF (List Bool) := fun assigned =>
  if h : request.1 < count ∧ request.1 ≤ assigned then
    PMF.pure
      (List.ofFn (table ⟨request.1, h.1⟩ (BitString.ofList width request.2)),
        max assigned (request.1 + 1))
  else PMF.pure ([], assigned)

private theorem channelCache_append {Row : Type} {count : ℕ} (rows : List Row) (row : Row)
    (hlen : rows.length < count) :
    (fun index : Fin count => (rows ++ [row])[index.val]?) =
      Function.update (fun index : Fin count => rows[index.val]?)
        ⟨rows.length, hlen⟩ (some row) := by
  funext index
  by_cases heq : index.val = rows.length
  · obtain rfl : index = ⟨rows.length, hlen⟩ := Fin.ext heq
    simp
  · rw [Function.update_of_ne (fun h => heq (congrArg Fin.val h))]
    by_cases hlt : index.val < rows.length
    · exact List.getElem?_append_left hlt
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hlt), List.getElem?_eq_none (by simp; omega)]

private noncomputable def completeChannels {Row : Type} [Finite Row] (count : ℕ)
    (source : PMF Row) (rows : List Row) : PMF (Fin count → Row) :=
  RandomOracle.complete (fun _ => source) (fun index => rows[index.val]?)

private theorem finiteStep {count width n : ℕ}
    (source : PMF (BitString width → BitString n))
    (remaining : ℕ) (request : ℕ × List Bool) (rows : List (BitString width → BitString n))
    (hinv : rows.length + (remaining + 1) ≤ count) :
    ((cascadeChildChannelOracle source request rows).bind fun x =>
        (completeChannels count source x.2).map fun table => (table, x.1, x.2.length)) =
      ((completeChannels count source rows).bind fun table =>
        (cascadeChildFiniteOracle table request rows.length).map fun y => (table, y.1, y.2)) ∧
    ∀ reply next, (reply, next) ∈ (cascadeChildChannelOracle source request rows).support →
      next.length + remaining ≤ count := by
  let respond (row : BitString width → BitString n) :=
    List.ofFn (row (BitString.ofList width request.2))
  cases hrow : rows[request.1]? with
  | some row =>
    have hindex : request.1 < rows.length := (List.getElem?_eq_some_iff.mp hrow).choose
    have hcap : request.1 < count := by omega
    refine ⟨?_, fun reply next hmem => ?_⟩
    · simp only [cascadeChildChannelOracle, hrow, cascadeChildFiniteOracle,
        dite_eq_left (And.intro hcap hindex.le), max_eq_left (Nat.succ_le_of_lt hindex),
        PMF.pure_bind, PMF.pure_map]
      change _ = (completeChannels count source rows).map
        fun table => (table, respond (table ⟨request.1, hcap⟩), rows.length)
      refine PMF.map_congr_on_support _ _ _ fun table htable => ?_
      rw [RandomOracle.complete_agrees (fun _ : Fin count => source)
        (fun index => rows[index.val]?) table htable ⟨request.1, hcap⟩ row hrow]
    · simp only [cascadeChildChannelOracle, hrow, PMF.mem_support_pure_iff] at hmem
      have := congrArg List.length (Prod.mk.inj hmem).2
      omega
  | none =>
    by_cases hnew : request.1 = rows.length
    · have hcap : rows.length < count := by omega
      let index : Fin count := ⟨rows.length, hcap⟩
      let cache : RandomOracle.Cache (fun _ : Fin count => BitString width → BitString n) :=
        fun index => rows[index.val]?
      have hmiss : cache index = none := List.getElem?_eq_none le_rfl
      have hread := RandomOracle.answer_complete (fun _ => source) cache index
      rw [RandomOracle.answer_of_none _ _ _ hmiss] at hread
      refine ⟨?_, fun reply next hmem => ?_⟩
      · simp only [cascadeChildChannelOracle, hnew, show rows[rows.length]? = none from hmiss,
          ↓reduceIte, PMF.bind_map, cascadeChildFiniteOracle, dite_eq_left (And.intro hcap le_rfl),
          max_eq_right (Nat.le_succ _), PMF.pure_map, List.length_append, List.length_singleton,
          Function.comp_def, completeChannels, channelCache_append rows _ hcap]
        simpa only [pmf_norm, cache, index, respond, PMF.map] using congrArg (PMF.map fun
          (e : (BitString width → BitString n) × (Fin count → BitString width → BitString n)) =>
          (e.2, respond e.1, rows.length + 1)) hread
      · simp only [cascadeChildChannelOracle, hnew, show rows[rows.length]? = none from hmiss,
          ↓reduceIte, PMF.mem_support_map_iff] at hmem
        obtain ⟨row, _, heq⟩ := hmem
        have hlen := congrArg List.length (Prod.mk.inj heq).2
        simp only [List.length_append, List.length_singleton] at hlen; omega
    · have hskip : ¬ (request.1 < count ∧ request.1 ≤ rows.length) := by
        have := List.getElem?_eq_none_iff.mp hrow
        omega
      refine ⟨by simp [cascadeChildChannelOracle, hrow, hnew, cascadeChildFiniteOracle, hskip,
        PMF.map, Function.comp_def], fun reply next hmem => ?_⟩
      simp only [cascadeChildChannelOracle, hrow, hnew, ↓reduceIte, PMF.mem_support_pure_iff]
        at hmem
      have := congrArg List.length (Prod.mk.inj hmem).2
      omega

/-- At most `count` child queries can consume at most `count` independent functions.
Drawing all of them up front preserves the output distribution, including adaptive calls,
repeated channels, and requests that skip an unseen channel. -/
theorem runWith_cascadeChildChannelOracle_eq_finite {α : Type} {count width n : ℕ}
    (source : PMF (BitString width → BitString n)) {program : FunctionOracleComp ℕ α}
    (hbudget : program.IsQueryBounded count) :
    (ProbOracleComp.runWith (cascadeChildChannelOracle source) program []).map Prod.fst =
      (PMF.pi (fun _ : Fin count => source)).bind fun table =>
        (ProbOracleComp.runWith (cascadeChildFiniteOracle table) program 0).map Prod.fst := by
  have hmap := congrArg (PMF.map fun output : (Fin count → BitString width → BitString n) ×
    α × ℕ => output.2.1) (hbudget.run_interpret_bind_comm_of_invariant
      (cascadeChildChannelOracle source) (fun table => cascadeChildFiniteOracle table)
      (completeChannels count source) List.length (fun rem rows => rows.length + rem ≤ count)
      (fun _ _ h => by omega) (finiteStep source) (s := []) (by simp)).1
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
    ← ProbOracleComp.runWith_eq_run_interpret, Probability.PMF.bind_map_const,
    completeChannels, List.getElem?_nil, RandomOracle.complete_empty, List.length_nil] at hmap
  exact hmap

end FiniteChildTable

end Cslib.Crypto
