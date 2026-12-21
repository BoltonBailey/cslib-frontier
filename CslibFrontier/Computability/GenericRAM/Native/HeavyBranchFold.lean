/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.GenericRAM.Native.BooleanFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.PolyTime.CNF.SparsePolyCompile
public import CslibFrontier.Foundations.BooleanAnalysis.SparseEquations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.Range
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower

/-!
# Heavy-variable branching and streaming common-zero accumulation

Implements the heavy-variable branching reduction and space-efficient streaming accumulator from
§5.5 (*Proof of Theorem 2.2*, pp. 38–39) of [OpenAI, *The Exponential Time Hypothesis is
False*][OpenAI2026ETH] over `SparsePolyCompile`, bridged to `SparseEquations` and `BooleanFold`.

## Main definitions

* `extendAssignment`, `rootCount`, `toFinsetEquation`, `heavyVarList`, `relabelFreeVar`,
  `freeVarEquiv`: common-zero count `N(P)`, heavy-variable filter, and dense `[n] \ S ≃ [n - |S|]`.
* `substituteEquation`, `relabelEquation`, `BranchOutcome`, `prepareBranch`, `branchRootCount`,
  `branchCountOracle`: simultaneous `(S, vals)` substitution, short-circuiting, and oracle dispatch.
* `BranchInput`, `encBranchInput`, `BranchAcc`, `encBranchAcc`, `branchBody`, `streamBranches`,
  `countByBranching`, `branchCountCertificate`, `branchBodyCertificate`, `certificate`,
  `countCertificate`, `stepOverhead`: streaming `BooleanFold` combinator and native time/space
  certificates.
* `reducedCost`, `maxReducedCost`: the cost of a solver on a reduced branch, and its maximum over
  the branches.

## Main results

* `rootCount_eq_commonZeroCount`, `toFinset_heavyVarList_eq_heavyVars`,
  `length_heavyVarList_le_div`, `prepareBranch_reduced_canonical`,
  `prepareBranch_reduced_degree_le`, `prepareBranch_reduced_length_le`,
  `prepareBranch_reduced_varDegree_le`, `length_enc_reduced_le_parent`, `length_enc_reduced_le`.
* `branchRootCount_prepareBranch`, `sum_branch_count_eq_rootCount`, `streamBranches_correct`,
  `countByBranching_eq_rootCount`, `runPrefix_sum_le_two_pow`, `computableInPolyTime_prepareBranch`,
  `streamBranches_computableInO`, `countByBranching_computableInO`, `polyBounded_branchWorkspace`,
  `encBranchOutcome_eq`, `branchCountCertificate_bounds`, `branchBodyCertificate_eq`.
* `le_maxReducedCost`, `maxReducedCost_le`: bounds on the maximum branch cost.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.5 (pp. 38–39)
-/

@[expose] public section
namespace Cslib.GenericRAM.HeavyBranchFold
open Cslib Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Common-Zero Counting, `SparseEquations` Bridges, and `heavyVarList` -/

/-- Extend a finite assignment `σ : BitString n` (`Fin n → Bool`) by `false` outside `[n]`. -/
def extendAssignment {n : ℕ} (σ : BitString n) (i : ℕ) : Bool :=
  if h : i < n then σ ⟨i, h⟩ else false
/-- Exact number of common zeros `N(P)` of `sys` over `BitString n` (`Fin n → Bool`). -/
def rootCount (n : ℕ) (sys : List (List (List ℕ))) : ℕ :=
  (Finset.univ.filter fun σ : BitString n => evalSystem sys (extendAssignment σ)).card
/-- Lift a sparse `𝔽₂` equation `eq : List (List ℕ)` to `Finset (Finset (Fin n))`. -/
def toFinsetEquation (n : ℕ) (eq : List (List ℕ)) : Finset (Finset (Fin n)) :=
  (eq.map fun m => Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ m).toFinset
/-- Forgetting the variable bounds in a sparse equation recovers its original set of monomials
when every listed variable lies below the bound. -/
theorem image_toFinsetEquation_val {n : ℕ} {eq : List (List ℕ)}
    (hvars : ∀ m ∈ eq, ∀ v ∈ m, v < n) :
    (toFinsetEquation n eq).image (Finset.image Fin.val) = (eq.map List.toFinset).toFinset := by
  have himg (m) (hm : m ∈ eq) :
      Finset.image Fin.val ({i : Fin n | i.val ∈ m} : Finset (Fin n)) = m.toFinset := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun ⟨_, hi, he⟩ => he ▸ hi, fun hv => ⟨⟨v, hvars m hm v hv⟩, hv, rfl⟩⟩
  ext S
  simp only [toFinsetEquation, Finset.mem_image, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨_, ⟨m, hm, rfl⟩, h⟩ => ⟨m, hm, (himg m hm).symm.trans h⟩,
    fun ⟨m, hm, h⟩ => ⟨_, ⟨m, hm, rfl⟩, (himg m hm).trans h⟩⟩

/-- A list-length degree bound on every monomial bounds the cardinality of every finite
monomial in the lifted equation. -/
theorem card_le_of_mem_toFinsetEquation {n k : ℕ} {eq : List (List ℕ)}
    (hk : ∀ m ∈ eq, m.length ≤ k) {M : Finset (Fin n)} (hM : M ∈ toFinsetEquation n eq) :
    M.card ≤ k := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hM)
  have hcard := Finset.card_le_card_of_injOn (s := {i : Fin n | i.val ∈ m}) (t := m.toFinset)
    Fin.val (fun _ hi => List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2)
    Fin.val_injective.injOn
  exact (hcard.trans (List.toFinset_card_le m)).trans (hk m hm)

open Finset in
/-- A finite variable belongs to the semantic scope exactly when a sparse monomial lists it. -/
theorem mem_equationScope_toFinsetEquation {n : ℕ} {eq : List (List ℕ)} {v : Fin n} :
    v ∈ equationScope (toFinsetEquation n eq) ↔
      (eq.any fun m => decide ((v : ℕ) ∈ m)) = true := by
  simp only [equationScope, toFinsetEquation, mem_biUnion, List.mem_toFinset,
    List.mem_map, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, ⟨m, hm, rfl⟩, hvm⟩ => ⟨m, hm, (mem_filter.mp hvm).2⟩,
    fun ⟨m, hm, hvm⟩ => ⟨univ.filter fun i : Fin n => (i : ℕ) ∈ m, ⟨m, hm, rfl⟩,
      mem_filter.mpr ⟨mem_univ _, hvm⟩⟩⟩

/-- The variable names occurring in a well-scoped sparse equation are exactly the image of its
finite-coordinate scope. -/
theorem image_equationScope_toFinsetEquation {n : ℕ} {eq : List (List ℕ)}
    (hvars : ∀ m ∈ eq, ∀ v ∈ m, v < n) :
    (equationScope (toFinsetEquation n eq)).image Fin.val = (equationVars eq).toFinset := by
  ext v
  simp only [Finset.mem_image, mem_equationScope_toFinsetEquation, List.any_eq_true,
    decide_eq_true_eq, List.mem_toFinset, mem_equationVars]
  constructor
  · rintro ⟨i, ⟨m, hm, hv⟩, he⟩
    exact ⟨m, hm, he ▸ hv⟩
  · rintro ⟨m, hm, hv⟩
    exact ⟨(⟨v, hvars m hm v hv⟩ : Fin n), ⟨m, hm, hv⟩, rfl⟩

/-- Sorted list of heavy variables `v < n` with `b₀ < varDegree v sys` (§5.5 of [OpenAI2026ETH]). -/
def heavyVarList (n b₀ : ℕ) (sys : List (List (List ℕ))) : List ℕ :=
  (List.range n).filter fun v => decide (b₀ < varDegree v sys)

@[simp] theorem evalMonomialList_contradiction (σ : ℕ → Bool) :
    evalMonomialList [[]] σ = true := rfl
@[simp] theorem evalSystem_nil (σ : ℕ → Bool) : evalSystem [] σ = true := rfl
@[simp] theorem extendAssignment_coe {n : ℕ} (σ : BitString n) (i : Fin n) :
    extendAssignment σ i = σ i := by simp only [extendAssignment, i.isLt, ↓reduceDIte, Fin.eta]
theorem rootCount_le_two_pow (n : ℕ) (sys : List (List (List ℕ))) : rootCount n sys ≤ 2 ^ n :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, BitString.card])

private theorem monomialSum_toFinsetEquation {n : ℕ} {eq : List (List ℕ)}
    (heq : IsCanonicalEquation eq) (hvars : ∀ m ∈ eq, ∀ v ∈ m, v < n) (σ : BitString n) :
    monomialSum (ZMod 2) (toFinsetEquation n eq) σ =
      bitVal (ZMod 2) (evalMonomialList eq (extendAssignment σ)) := by
  rw [monomialSum, bitVal_evalMonomialList_eq_sum_monomial heq, ← image_toFinsetEquation_val hvars,
    Finset.sum_image (Finset.image_injective Fin.val_injective).injOn]
  apply Finset.sum_congr rfl
  intro S _
  simp only [monomial_apply, Finset.forall_mem_image, extendAssignment_coe]
  split_ifs <;> rfl

/-- **Specification bridge to `SparseEquations.commonZeroCount`**: for any canonical sparse `𝔽₂`
system `sys` on `< n` variables, `rootCount n sys` agrees with `Cslib.BitString.commonZeroCount`. -/
theorem rootCount_eq_commonZeroCount {n : ℕ} {sys : List (List (List ℕ))}
    (hcan : ∀ eq ∈ sys, IsCanonicalEquation eq) (hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n) :
    rootCount n sys =
      commonZeroCount Finset.univ (fun i : Fin sys.length => toFinsetEquation n sys[i]) := by
  rw [rootCount, commonZeroCount]
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalSystem_eq_true_iff, IsCommonZero]
  refine ⟨fun h i _ => ?_, fun h eq heq => ?_⟩
  · rw [monomialSum_toFinsetEquation (hcan sys[i] (List.getElem_mem i.isLt))
      (hvars sys[i] (List.getElem_mem i.isLt)) σ, h sys[i] (List.getElem_mem i.isLt), bitVal_false]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem heq
    have hz := (monomialSum_toFinsetEquation (hcan sys[k] heq) (hvars sys[k] heq) σ).symm.trans
      (h ⟨k, hk⟩ trivial)
    cases hb : evalMonomialList sys[k] (extendAssignment σ) <;> simp_all

theorem pairwise_lt_heavyVarList (n b₀ : ℕ) (sys : List (List (List ℕ))) :
    (heavyVarList n b₀ sys).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem nodup_heavyVarList (n b₀ : ℕ) (sys : List (List (List ℕ))) :
    (heavyVarList n b₀ sys).Nodup := (pairwise_lt_heavyVarList n b₀ sys).imp ne_of_lt
@[simp] theorem mem_heavyVarList_iff {n b₀ v : ℕ} {sys : List (List (List ℕ))} :
    v ∈ heavyVarList n b₀ sys ↔ v < n ∧ b₀ < varDegree v sys := by
  simp only [heavyVarList, List.mem_filter, List.mem_range, decide_eq_true_eq]
theorem lt_of_mem_heavyVarList {n b₀ v : ℕ} {sys : List (List (List ℕ))}
    (hv : v ∈ heavyVarList n b₀ sys) : v < n := (mem_heavyVarList_iff.mp hv).1
theorem varDegree_le_of_not_mem_heavyVarList {n b₀ u : ℕ} {sys : List (List (List ℕ))}
    (hun : u < n) (hu : u ∉ heavyVarList n b₀ sys) : varDegree u sys ≤ b₀ := by
  rw [mem_heavyVarList_iff, not_and, not_lt] at hu; exact hu hun

private theorem varIncidence_eq_varDegree (sys : List (List (List ℕ))) (v : ℕ) :
    varIncidence Finset.univ (fun i : Fin sys.length => (equationVars sys[i]).toFinset) v =
      varDegree v sys := by
  simp only [varIncidence, varDegree, List.countP_eq_card_filter_getElem,
    List.mem_toFinset, decide_eq_true_eq]

/-- **Specification bridge to `SparseEquations.heavyVars`**: `heavyVarList n b₀ sys` enumerates
`Cslib.BitString.heavyVars` in strictly increasing order. -/
theorem toFinset_heavyVarList_eq_heavyVars (n b₀ : ℕ) (sys : List (List (List ℕ))) :
    (heavyVarList n b₀ sys).toFinset = heavyVars (Finset.range n) Finset.univ
      (fun i : Fin sys.length => (equationVars sys[i]).toFinset) b₀ := by
  ext v; simp only [List.mem_toFinset, mem_heavyVarList_iff, heavyVars, Finset.mem_filter,
    Finset.mem_range, varIncidence_eq_varDegree]

/-- **Markov heavy-variable bound (§5.5, p. 38)**: for `0 < b₀`,
`(heavyVarList n b₀ sys).length ≤ (sys.map fun eq => (equationVars eq).length).sum / b₀`. -/
theorem length_heavyVarList_le_div (n : ℕ) (sys : List (List (List ℕ))) {b₀ : ℕ} (hb₀ : 0 < b₀) :
    (heavyVarList n b₀ sys).length ≤ (sys.map fun eq => (equationVars eq).length).sum / b₀ := by
  rw [← List.toFinset_card_of_nodup (nodup_heavyVarList n b₀ sys),
    toFinset_heavyVarList_eq_heavyVars]
  refine (card_heavyVars_le_div _ _ _ hb₀).trans (Nat.div_le_div_right (le_of_eq ?_))
  rw [totalIncidence, ← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl fun i _ =>
    List.toFinset_card_of_nodup (nodup_sortDedup _)

/-! ### 2. Order-Preserving Dense Free-Variable Relabeling -/

/-- Densely relabel a free variable `v : ℕ` outside `S` as `v - (S.filter (· < v)).length` (defined
totally for all `v : ℕ`, with natural subtraction truncated at `0` if `(S.filter (· < v)).length`
is at least `v`). -/
def relabelFreeVar (S : List ℕ) (v : ℕ) : ℕ := v - (S.filter (· < v)).length

/-- For `S.Nodup`, `relabelFreeVar S` is strictly increasing from `u ∉ S` to any larger `v`. -/
theorem relabelFreeVar_strictMono {S : List ℕ} (hS : S.Nodup) {u v : ℕ}
    (hu : u ∉ S) (huv : u < v) : relabelFreeVar S u < relabelFreeVar S v := by
  have hle_u := List.length_filter_lt_le hS u
  have hsub : (S.filter (· < v)).toFinset ⊆ (S.filter (· < u)).toFinset ∪ Finset.Ioo u v := by
    intro s hs; obtain ⟨hsS, hsv⟩ := List.mem_filter.mp (List.mem_toFinset.mp hs)
    rcases lt_or_gt_of_ne (fun h : s = u => hu (h ▸ hsS)) with hsu | hus
    · exact Finset.mem_union_left _
        (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hsS, decide_eq_true hsu⟩))
    · exact Finset.mem_union_right _ (Finset.mem_Ioo.mpr ⟨hus, of_decide_eq_true hsv⟩)
  finset_card [relabelFreeVar, Nat.card_Ioo u v,
    List.toFinset_card_of_nodup (hS.filter (· < v)),
    List.toFinset_card_of_nodup (hS.filter (· < u))]

/-- For `S.Nodup` in `< n`, every free variable `u < n` outside `S` maps below `n - S.length`. -/
theorem relabelFreeVar_lt_sub {n : ℕ} {S : List ℕ} (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n)
    {u : ℕ} (hu : u ∉ S) (hun : u < n) : relabelFreeVar S u < n - S.length := by
  have hfil : S.filter (· < n) = S := List.filter_eq_self.mpr fun s hs => decide_eq_true (hSn s hs)
  simpa only [relabelFreeVar, hfil] using relabelFreeVar_strictMono hS hu hun

/-- For `S.Nodup`, `relabelFreeVar S` is injective on all variables outside `S`. -/
theorem relabelFreeVar_injOn {S : List ℕ} (hS : S.Nodup) {u v : ℕ}
    (hu : u ∉ S) (hv : v ∉ S) (heq : relabelFreeVar S u = relabelFreeVar S v) : u = v := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact absurd heq (ne_of_lt (relabelFreeVar_strictMono hS hu huv))
  · rfl
  · exact absurd heq.symm (ne_of_lt (relabelFreeVar_strictMono hS hv hvu))

private theorem card_freeVars {n : ℕ} {S : List ℕ} (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n) :
    Fintype.card {i : Fin n // (i : ℕ) ∉ S} = n - S.length := by
  rw [Fintype.card_subtype_compl (fun i : Fin n => (i : ℕ) ∈ S), Fintype.card_fin,
    Fintype.card_subtype]
  have hmap : (Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ S).map
      ⟨Fin.val, Fin.val_injective⟩ = S.toFinset := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, List.mem_toFinset]
    exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ⟨⟨x, hSn x hx⟩, hx, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, List.toFinset_card_of_nodup hS]

/-- Order-preserving bijection `[n] \ S ≃ Fin (n - S.length)` for `S.Nodup` in `< n`. -/
noncomputable def freeVarEquiv {n : ℕ} {S : List ℕ} (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n) :
    {i : Fin n // (i : ℕ) ∉ S} ≃ Fin (n - S.length) :=
  Equiv.ofBijective
    (fun i => ⟨relabelFreeVar S i.val, relabelFreeVar_lt_sub hS hSn i.property i.val.isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij => Subtype.ext <| Fin.ext <|
        relabelFreeVar_injOn hS i.property j.property (congrArg Fin.val hij),
       by rw [card_freeVars hS hSn, Fintype.card_fin]⟩)

/-! ### 3. Multi-Variable Substitution, Canonicalization, and `prepareBranch` -/

/-- Substitute `(S, vals)` across `eq` and cancel duplicate monomials modulo `2` (looking up the
first index `S.idxOf v` if `S` has duplicates, defaulting missing entries `≥ vals.length` to
`false`, and ignoring trailing `vals` entries past `S.length`). -/
def substituteEquation (S : List ℕ) (vals : List Bool) (eq : List (List ℕ)) : List (List ℕ) :=
  reduceEquation
    ((eq.filter fun m => !m.any fun v => decide (v ∈ S) && !vals.getD (S.idxOf v) false).map
      fun m => m.filter fun v => decide (v ∉ S))

/-- Relabel all free variables in an equation using `relabelFreeVar S`. -/
def relabelEquation (S : List ℕ) (eq : List (List ℕ)) : List (List ℕ) :=
  eq.map fun m => m.map (relabelFreeVar S)

/-- Outcome of preparing a single heavy-variable branch `(S ↦ vals)` (§5.5 of [OpenAI2026ETH]). -/
inductive BranchOutcome where
  /-- Contradictory constant equation `1 = 0` (`[[]]`) appeared; `0` satisfying completions. -/
  | contradiction : BranchOutcome
  /-- All equations simplified to `0 = 0`; all `2 ^ freeVars` completions satisfy the system. -/
  | tautology (freeVars : ℕ) : BranchOutcome
  /-- Non-empty reduced system on `freeVars = n - |S|` densely relabeled free variables. -/
  | reduced (freeVars : ℕ) (sys : List (List (List ℕ))) : BranchOutcome
  deriving DecidableEq, Repr

/-- Structural option view of `BranchOutcome` for native encoding and option elimination. -/
def BranchOutcome.toOption : BranchOutcome → Option (ℕ × Option (List (List (List ℕ))))
  | .contradiction => none
  | .tautology n' => some (n', none)
  | .reduced n' sys' => some (n', some sys')

theorem BranchOutcome.toOption_injective : Function.Injective BranchOutcome.toOption := by
  rintro (_ | n₁ | ⟨n₁, s₁⟩) (_ | n₂ | ⟨n₂, s₂⟩) h <;> cases h <;> rfl

/-- Native binary encoding of `BranchOutcome` (`n'` in unary, `sys'` as framed nested lists). -/
@[irreducible] def encBranchOutcome : BranchOutcome ↪ List Bool :=
  (⟨BranchOutcome.toOption, BranchOutcome.toOption_injective⟩ : BranchOutcome ↪ _).trans
    (encSilentOption (encProd encUnary (encSilentOption encSparseSystem)))

/-- Explicit encoded representation of `BranchOutcome`. -/
theorem encBranchOutcome_eq (o : BranchOutcome) : encBranchOutcome o =
    encSilentOption (encProd encUnary (encSilentOption encSparseSystem))
      o.toOption := by
  unfold encBranchOutcome; rfl

/-- Restrict `sys` to `S ↦ vals`, drop `0 = 0` (`[]`), short-circuit `1 = 0` (`[[]]`) and empty
systems, or densely relabel `[n] \ S ≃ [n - S.length]` (truncated at `0` if `n < |S|`). -/
def prepareBranch (n : ℕ) (S : List ℕ) (vals : List Bool) (sys : List (List (List ℕ))) :
    BranchOutcome :=
  let nonZero := (sys.map (substituteEquation S vals)).filter fun eq => !eq.isEmpty
  if decide ([[]] ∈ nonZero) then .contradiction
  else if nonZero.isEmpty then .tautology (n - S.length)
  else .reduced (n - S.length) (nonZero.map (relabelEquation S))

theorem nodup_substituteEquation (S : List ℕ) (vals : List Bool) (eq : List (List ℕ)) :
    (substituteEquation S vals eq).Nodup := nodup_reduceEquation _
theorem length_substituteEquation_le (S : List ℕ) (vals : List Bool) (eq : List (List ℕ)) :
    (substituteEquation S vals eq).length ≤ eq.length :=
  (length_reduceEquation_le _).trans ((List.length_map _).trans_le (List.length_filter_le _ _))
theorem mem_substituteEquation_exists {S : List ℕ} {vals : List Bool} {eq : List (List ℕ)}
    {m' : List ℕ} (hm' : m' ∈ substituteEquation S vals eq) :
    ∃ m ∈ eq, m' = m.filter (fun v => decide (v ∉ S)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (mem_of_mem_reduceEquation hm')
  exact ⟨m, (List.mem_filter.mp hm).1, rfl⟩
theorem isCanonicalEquation_substituteEquation (S : List ℕ) (vals : List Bool)
    {eq : List (List ℕ)} (heq : IsCanonicalEquation eq) :
    IsCanonicalEquation (substituteEquation S vals eq) := by
  refine ⟨nodup_substituteEquation S vals eq, fun m' hm' => ?_⟩
  obtain ⟨m, hm, rfl⟩ := mem_substituteEquation_exists hm'; exact (heq.2 m hm).filter _

private theorem isCanonicalMonomial_relabel {S : List ℕ} (hS : S.Nodup) {m : List ℕ}
    (hm : IsCanonicalMonomial m) (hfree : ∀ u ∈ m, u ∉ S) :
    IsCanonicalMonomial (m.map (relabelFreeVar S)) := by
  unfold IsCanonicalMonomial at hm ⊢; induction m with
  | nil => exact List.Pairwise.nil
  | cons u ms ih =>
    rw [List.pairwise_cons] at hm
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact ⟨fun v hv => relabelFreeVar_strictMono hS (hfree u List.mem_cons_self) (hm.1 v hv),
      ih hm.2 fun v hv => hfree v (List.mem_cons_of_mem u hv)⟩

theorem isCanonicalEquation_relabelEquation {S : List ℕ} (hS : S.Nodup)
    {eq : List (List ℕ)} (heq : IsCanonicalEquation eq) (hfree : ∀ m ∈ eq, ∀ u ∈ m, u ∉ S) :
    IsCanonicalEquation (relabelEquation S eq) := by
  refine ⟨heq.1.map_on fun m₁ hm₁ m₂ hm₂ hmap =>
    List.ext_getElem (by simpa only [List.length_map] using congrArg List.length hmap)
      fun i h₁ h₂ => relabelFreeVar_injOn hS (hfree m₁ hm₁ _ (List.getElem_mem h₁))
        (hfree m₂ hm₂ _ (List.getElem_mem h₂)) (Option.some.inj <| by
          simpa only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
            Option.map_some] using congrArg (·[i]?) hmap), fun m'' hm'' => ?_⟩
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm''
  exact isCanonicalMonomial_relabel hS (heq.2 m' hm') (hfree m' hm')

theorem prepareBranch_freeVars_eq {n n' : ℕ} {S : List ℕ} {vals : List Bool}
    {sys : List (List (List ℕ))} :
    (prepareBranch n S vals sys = .tautology n' → n' = n - S.length) ∧
      (∀ sys', prepareBranch n S vals sys = .reduced n' sys' → n' = n - S.length) := by
  unfold prepareBranch; dsimp only; split_ifs <;> refine ⟨fun h => ?_, fun _ h => ?_⟩ <;>
    cases h <;> rfl

theorem prepareBranch_eq_reduced_iff {n n' : ℕ} {S : List ℕ} {vals : List Bool}
    {sys sys' : List (List (List ℕ))} :
    prepareBranch n S vals sys = .reduced n' sys' ↔
      let nonZero := (sys.map (substituteEquation S vals)).filter fun eq => !eq.isEmpty
      [[]] ∉ nonZero ∧ nonZero ≠ [] ∧ n' = n - S.length ∧
        sys' = nonZero.map (relabelEquation S) := by
  unfold prepareBranch; dsimp only; split_ifs with hc he
  · exact ⟨(fun h => by cases h), fun ⟨h1, _⟩ => absurd (of_decide_eq_true hc) h1⟩
  · exact ⟨(fun h => by cases h), fun ⟨_, h2, _⟩ => absurd (List.isEmpty_iff.mp he) h2⟩
  · exact ⟨fun h => by cases h; exact ⟨hc ∘ decide_eq_true, he ∘ List.isEmpty_iff.mpr, rfl, rfl⟩,
      fun ⟨_, _, hn, hs⟩ => by subst hn hs; rfl⟩

private theorem mem_reduced_exists {n n' : ℕ} {S : List ℕ} {vals : List Bool}
    {sys sys' : List (List (List ℕ))} (hred : prepareBranch n S vals sys = .reduced n' sys')
    {eq' : List (List ℕ)} (heq' : eq' ∈ sys') :
    ∃ eq₀ ∈ sys, substituteEquation S vals eq₀ ≠ [] ∧
      eq' = relabelEquation S (substituteEquation S vals eq₀) := by
  obtain ⟨_, _, _, rfl⟩ := prepareBranch_eq_reduced_iff.mp hred
  obtain ⟨eq₁, heq₁, rfl⟩ := List.mem_map.mp heq'
  obtain ⟨hmap, hne⟩ := List.mem_filter.mp heq₁
  obtain ⟨eq₀, heq₀, rfl⟩ := List.mem_map.mp hmap
  exact ⟨eq₀, heq₀, (fun h => by rw [h] at hne; cases hne), rfl⟩

/-- For `S.Nodup` in `< n` and canonical `sys` on `< n`, any `.reduced n' sys'` branch has
`n' = n - S.length`, `sys' ≠ []`, `[] ∉ sys'`, `[[]] ∉ sys'`, and canonical `< n'` equations. -/
theorem prepareBranch_reduced_canonical {n : ℕ} {S : List ℕ} {vals : List Bool}
    {sys sys' : List (List (List ℕ))} {n' : ℕ}
    (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n) (hcan : ∀ eq ∈ sys, IsCanonicalEquation eq)
    (hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n)
    (hred : prepareBranch n S vals sys = .reduced n' sys') :
    n' = n - S.length ∧ sys' ≠ [] ∧ [] ∉ sys' ∧ [[]] ∉ sys' ∧
      (∀ eq' ∈ sys', IsCanonicalEquation eq') ∧
      (∀ eq' ∈ sys', ∀ m' ∈ eq', ∀ v' ∈ m', v' < n') := by
  obtain ⟨hcontra, hne_nz, rfl, hsys'⟩ := prepareBranch_eq_reduced_iff.mp hred
  refine ⟨rfl, fun h => hne_nz (List.map_eq_nil_iff.mp (hsys'.symm.trans h)), ?_, ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨_, _, hne, heq⟩ := mem_reduced_exists hred hmem
    exact hne (List.map_eq_nil_iff.mp heq.symm)
  · simp only [hsys', relabelEquation, List.mem_map, List.map_eq_cons_iff, List.map_eq_nil_iff]
    rintro ⟨_, heq₁, _, _, rfl, rfl, rfl⟩
    exact hcontra heq₁
  · intro eq' heq'
    obtain ⟨eq₀, heq₀, _, rfl⟩ := mem_reduced_exists hred heq'
    refine isCanonicalEquation_relabelEquation hS
      (isCanonicalEquation_substituteEquation S vals (hcan eq₀ heq₀)) fun m' hm' u hu => ?_
    obtain ⟨_, _, rfl⟩ := mem_substituteEquation_exists hm'
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  · intro eq' heq' m' hm' v' hv'
    obtain ⟨eq₀, heq₀, _, rfl⟩ := mem_reduced_exists hred heq'
    obtain ⟨m₁, hm₁, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
    obtain ⟨m₀, hm₀, rfl⟩ := mem_substituteEquation_exists hm₁
    obtain ⟨hum₀, huS⟩ := List.mem_filter.mp hu
    exact relabelFreeVar_lt_sub hS hSn (of_decide_eq_true huS) (hvars eq₀ heq₀ m₀ hm₀ u hum₀)

/-- Degree preservation: if `sys` has degree at most `k`, so does any reduced branch `sys'`. -/
theorem prepareBranch_reduced_degree_le {n k : ℕ} {S : List ℕ} {vals : List Bool}
    {sys sys' : List (List (List ℕ))} {n' : ℕ} (hdeg : ∀ eq ∈ sys, ∀ m ∈ eq, m.length ≤ k)
    (hred : prepareBranch n S vals sys = .reduced n' sys') :
    ∀ eq' ∈ sys', ∀ m' ∈ eq', m'.length ≤ k := by
  intro eq' heq' m' hm'; obtain ⟨eq₀, heq₀, _, rfl⟩ := mem_reduced_exists hred heq'
  obtain ⟨m₁, hm₁, rfl⟩ := List.mem_map.mp hm'; obtain ⟨m₀, hm₀, rfl⟩ :=
    mem_substituteEquation_exists hm₁
  rw [List.length_map]; exact (List.length_filter_le _ _).trans (hdeg eq₀ heq₀ m₀ hm₀)

/-- Monomial-count and scope-width preservation across `prepareBranch`. -/
theorem prepareBranch_reduced_length_le {n : ℕ} {S : List ℕ} {vals : List Bool}
    {sys sys' : List (List (List ℕ))} {n' : ℕ}
    (hred : prepareBranch n S vals sys = .reduced n' sys') :
    sys'.length ≤ sys.length ∧ ∀ eq' ∈ sys', ∃ eq ∈ sys,
      eq'.length ≤ eq.length ∧ (equationVars eq').length ≤ (equationVars eq).length := by
  refine ⟨?_, fun eq' heq' => ?_⟩
  · obtain ⟨_, _, _, rfl⟩ := prepareBranch_eq_reduced_iff.mp hred
    rw [List.length_map]; exact (List.length_filter_le _ _).trans (by rw [List.length_map])
  · obtain ⟨eq₀, heq₀, _, rfl⟩ := mem_reduced_exists hred heq'
    have hlen : (relabelEquation S (substituteEquation S vals eq₀)).length ≤ eq₀.length := by
      rw [relabelEquation, List.length_map]; exact length_substituteEquation_le _ _ _
    refine ⟨eq₀, heq₀, hlen, ?_⟩
    rw [equationVars, equationVars, ← List.toFinset_card_of_nodup (nodup_sortDedup _),
      ← List.toFinset_card_of_nodup (nodup_sortDedup _), toFinset_sortDedup, toFinset_sortDedup]
    have hsub : ((relabelEquation S (substituteEquation S vals eq₀)).flatten).toFinset ⊆
        (eq₀.flatten.filter fun u => decide (u ∉ S)).toFinset.image (relabelFreeVar S) := by
      intro v' hv'
      obtain ⟨m'', hm'', hv''⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv')
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm''
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv''
      obtain ⟨m₀, hm₀, rfl⟩ := mem_substituteEquation_exists hm'
      obtain ⟨hum₀, huS⟩ := List.mem_filter.mp hu
      exact Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨m₀, hm₀, hum₀⟩, huS⟩), rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (Finset.card_le_card fun u hu => List.mem_toFinset.mpr
        (List.mem_filter.mp (List.mem_toFinset.mp hu)).1))

/-- Per-variable incidence preservation: for `S.Nodup` and `u ∉ S`, `varDegree (relabelFreeVar S u)`
on any `.reduced` branch `sys'` never exceeds `varDegree u sys`. -/
theorem varDegree_relabelFreeVar_le {n : ℕ} {S : List ℕ} {vals : List Bool}
    {sys sys' : List (List (List ℕ))} {n' : ℕ} (hS : S.Nodup) {u : ℕ} (hu : u ∉ S)
    (hred : prepareBranch n S vals sys = .reduced n' sys') :
    varDegree (relabelFreeVar S u) sys' ≤ varDegree u sys := by
  obtain ⟨_, _, _, rfl⟩ := prepareBranch_eq_reduced_iff.mp hred
  simp only [varDegree, List.countP_map]
  refine List.filter_sublist.countP_le.trans ?_
  rw [List.countP_map]; apply List.countP_mono_left; intro eq₀ _ hmem
  simp only [Function.comp_apply, decide_eq_true_eq, mem_equationVars] at hmem ⊢
  obtain ⟨m'', hm'', hu'⟩ := hmem
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm''
  obtain ⟨w, hw, hrel⟩ := List.mem_map.mp hu'
  obtain ⟨m₀, hm₀, rfl⟩ := mem_substituteEquation_exists hm'
  obtain ⟨hwm₀, hwS⟩ := List.mem_filter.mp hw
  exact ⟨m₀, hm₀, (relabelFreeVar_injOn hS (of_decide_eq_true hwS) hu hrel) ▸ hwm₀⟩

/-- Uniform free-variable incidence preservation (§5.5 of [OpenAI2026ETH]): for `S.Nodup` in `< n`,
if every `u < n` outside `S` has `varDegree u sys ≤ b₀`, every `u' < n'` in `sys'` has `≤ b₀`. -/
theorem prepareBranch_reduced_varDegree_le {n b₀ : ℕ} {S : List ℕ} {vals : List Bool}
    {sys sys' : List (List (List ℕ))} {n' : ℕ}
    (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n) (hinc : ∀ u < n, u ∉ S → varDegree u sys ≤ b₀)
    (hred : prepareBranch n S vals sys = .reduced n' sys') :
    ∀ u' < n', varDegree u' sys' ≤ b₀ := by
  have hn' := prepareBranch_freeVars_eq.2 sys' hred; subst hn'
  intro u' hu'; let i := (freeVarEquiv hS hSn).symm ⟨u', hu'⟩
  have hrel : relabelFreeVar S i.val = u' :=
    congrArg Fin.val ((freeVarEquiv hS hSn).apply_symm_apply ⟨u', hu'⟩)
  rw [← hrel]
  exact (varDegree_relabelFreeVar_le hS i.property hred).trans (hinc i.val i.val.isLt i.property)

/-! ### 4. Exact Common-Zero Count Preservation -/

/-- Exact common-zero count represented by a `BranchOutcome`. -/
def branchRootCount : BranchOutcome → ℕ
  | .contradiction => 0
  | .tautology n' => 2 ^ n'
  | .reduced n' sys' => rootCount n' sys'

/-- Dispatch a `BranchOutcome` to an external counting oracle `solver` on `.reduced` branches. -/
def branchCountOracle (solver : ℕ → List (List (List ℕ)) → ℕ) : BranchOutcome → ℕ
  | .contradiction => 0
  | .tautology n' => 2 ^ n'
  | .reduced n' sys' => solver n' sys'

@[simp] theorem branchCountOracle_rootCount : branchCountOracle rootCount = branchRootCount := by
  funext o; cases o <;> rfl

private theorem evalMonomialList_substituteEquation {S : List ℕ} {vals : List Bool} {σ : ℕ → Bool}
    (hagree : ∀ v ∈ S, vals.getD (S.idxOf v) false = σ v) (eq : List (List ℕ)) :
    evalMonomialList (substituteEquation S vals eq) σ = evalMonomialList eq σ := by
  rw [substituteEquation, evalMonomialList_reduceEquation]
  induction eq with
  | nil => rfl
  | cons m ms ih =>
    rw [List.filter_cons, evalMonomialList_cons]
    split_ifs with hkeep
    · simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
        not_and, Bool.not_eq_false] at hkeep
      rw [List.map_cons, evalMonomialList_cons, ih]
      congr 1; rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine ⟨fun h v hvm => ?_, fun h v hv => h v (List.mem_filter.mp hv).1⟩
      by_cases hvS : v ∈ S
      · exact (hagree v hvS).symm.trans (hkeep v hvm hvS)
      · exact h v (List.mem_filter.mpr ⟨hvm, decide_eq_true hvS⟩)
    · have hany := by simpa only [Bool.not_eq_true', Bool.not_eq_false] using hkeep
      obtain ⟨v, hvm, hv⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
      have hall : m.all σ = false := Bool.eq_false_iff.mpr fun h =>
        Bool.false_ne_true (((hagree v hv.1).symm.trans hv.2).symm.trans
          (List.all_eq_true.mp h v hvm))
      rw [hall, Bool.false_xor, ih]

private theorem evalMonomialList_relabelEquation {S : List ℕ} {σ τ : ℕ → Bool} {eq : List (List ℕ)}
    (hrel : ∀ m ∈ eq, ∀ u ∈ m, τ (relabelFreeVar S u) = σ u) :
    evalMonomialList (relabelEquation S eq) τ = evalMonomialList eq σ := by
  induction eq with
  | nil => rfl
  | cons m ms ih =>
    simp only [relabelEquation, List.map_cons, evalMonomialList_cons, List.all_map]
    have hm : m.all (τ ∘ relabelFreeVar S) = m.all σ := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun h u hu => (hrel m List.mem_cons_self u hu).symm.trans (h u hu),
        fun h u hu => (hrel m List.mem_cons_self u hu).trans (h u hu)⟩
    rw [hm, ← relabelEquation, ih fun m' hm' u hu => hrel m' (List.mem_cons_of_mem m hm') u hu]

private noncomputable def mergeAssignment {n : ℕ} {S : List ℕ}
    (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n) (vals : List Bool)
    (τ : BitString (n - S.length)) : BitString n :=
  fun i => if hiS : (i : ℕ) ∈ S then vals.getD (S.idxOf (i : ℕ)) false
    else τ (freeVarEquiv hS hSn ⟨i, hiS⟩)

private theorem map_extend_mergeAssignment {n : ℕ} {S : List ℕ}
    (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n) {vals : List Bool} (hvals : vals.length = S.length)
    (τ : BitString (n - S.length)) :
    S.map (extendAssignment (mergeAssignment hS hSn vals τ)) = vals := by
  apply List.ext_getElem (by rw [List.length_map, hvals]); intro k hk₁ hk₂
  rw [List.length_map] at hk₁
  have hs_mem : S[k] ∈ S := List.getElem_mem hk₁
  have hs_lt : S[k] < n := hSn S[k] hs_mem
  have hidx : S.idxOf S[k] = k := List.Nodup.idxOf_getElem hS k hk₁
  simp only [List.getElem_map, extendAssignment, hs_lt, ↓reduceDIte, mergeAssignment, hs_mem,
    hidx, List.getD_eq_getElem vals false hk₂]

private noncomputable def fiberEquiv {n : ℕ} {S : List ℕ} {vals : List Bool}
    (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n) (hvals : vals.length = S.length) :
    BitString (n - S.length) ≃ {σ : BitString n // S.map (extendAssignment σ) = vals} where
  toFun τ := ⟨mergeAssignment hS hSn vals τ, map_extend_mergeAssignment hS hSn hvals τ⟩
  invFun σ := fun j => σ.val ((freeVarEquiv hS hSn).symm j).val
  left_inv τ := by
    funext j; let u := (freeVarEquiv hS hSn).symm j
    simp only [mergeAssignment, u.property, ↓reduceDIte, Subtype.eta, Equiv.apply_symm_apply, u]
  right_inv := fun ⟨σ, hσ⟩ => by
    apply Subtype.ext; funext i; simp only [mergeAssignment]; split_ifs with hiS
    · rw [← hσ]
      simp [List.getD_eq_getElem?_getD, hiS, extendAssignment_coe]
    · simp only [Equiv.symm_apply_apply]

private theorem evalSystem_mergeAssignment {n : ℕ} {S : List ℕ} {vals : List Bool}
    {sys : List (List (List ℕ))} (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n)
    (hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n) (τ : BitString (n - S.length)) :
    let nonZero := (sys.map (substituteEquation S vals)).filter fun eq => !eq.isEmpty
    evalSystem sys (extendAssignment (mergeAssignment hS hSn vals τ)) =
      if decide ([[]] ∈ nonZero) then false
      else if nonZero.isEmpty then true
      else evalSystem (nonZero.map (relabelEquation S)) (extendAssignment τ) := by
  intro nonZero; set σ := extendAssignment (mergeAssignment hS hSn vals τ)
  have hagree : ∀ v ∈ S, vals.getD (S.idxOf v) false = σ v := fun v hv => by
    have hvn : v < n := hSn v hv
    simp only [σ, extendAssignment, hvn, ↓reduceDIte, mergeAssignment, hv]
  have hsys_eq : evalSystem sys σ = evalSystem nonZero σ := by
    rw [Bool.eq_iff_iff, evalSystem_eq_true_iff, evalSystem_eq_true_iff]
    refine ⟨fun h eq₁ heq₁ => ?_, fun h eq₀ heq₀ => ?_⟩
    · obtain ⟨eq₀, heq₀, rfl⟩ := List.mem_map.mp (List.mem_filter.mp heq₁).1
      exact (evalMonomialList_substituteEquation hagree eq₀).trans (h eq₀ heq₀)
    · rw [← evalMonomialList_substituteEquation hagree eq₀]
      by_cases hemp : (substituteEquation S vals eq₀).isEmpty
      · rw [List.isEmpty_iff.mp hemp, evalMonomialList_nil]
      · exact h _ (List.mem_filter.mpr
          ⟨List.mem_map_of_mem heq₀, by simp only [hemp, Bool.not_false]⟩)
  rw [hsys_eq]; split_ifs with hcontra hempty
  · rw [decide_eq_true_iff] at hcontra
    exact Bool.eq_false_iff.mpr fun ht =>
      Bool.false_ne_true (((evalSystem_eq_true_iff _ _).mp ht [[]] hcontra).symm.trans
        (evalMonomialList_contradiction σ))
  · rw [List.isEmpty_iff.mp hempty, evalSystem_nil]
  · rw [Bool.eq_iff_iff, evalSystem_eq_true_iff, evalSystem_eq_true_iff]
    have heq_rel : ∀ eq₁ ∈ nonZero,
        evalMonomialList (relabelEquation S eq₁) (extendAssignment τ) = evalMonomialList eq₁ σ := by
      intro eq₁ heq₁; obtain ⟨eq₀, heq₀, rfl⟩ := List.mem_map.mp (List.mem_filter.mp heq₁).1
      apply evalMonomialList_relabelEquation; intro m' hm' u hu
      obtain ⟨m₀, hm₀, rfl⟩ := mem_substituteEquation_exists hm'
      obtain ⟨hum₀, huS_dec⟩ := List.mem_filter.mp hu
      have huS : u ∉ S := of_decide_eq_true huS_dec
      have hun : u < n := hvars eq₀ heq₀ m₀ hm₀ u hum₀
      have hrel_lt : relabelFreeVar S u < n - S.length := relabelFreeVar_lt_sub hS hSn huS hun
      simp only [extendAssignment, hrel_lt, ↓reduceDIte, σ, hun, mergeAssignment, huS]; rfl
    exact ⟨fun h eq' heq' => by
        obtain ⟨eq₁, heq₁, rfl⟩ := List.mem_map.mp heq'
        exact (heq_rel eq₁ heq₁).trans (h eq₁ heq₁),
      fun h eq₁ heq₁ => (heq_rel eq₁ heq₁).symm.trans (h _ (List.mem_map_of_mem heq₁))⟩

/-- Single-branch exactness: for `S.Nodup` in `< n`, `sys` on `< n`, and `vals.length = S.length`,
`branchRootCount (prepareBranch n S vals sys)` counts common zeros extending `(S, vals)`. -/
theorem branchRootCount_prepareBranch {n : ℕ} {S : List ℕ} {vals : List Bool}
    {sys : List (List (List ℕ))} (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n)
    (hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n) (hvals : vals.length = S.length) :
    branchRootCount (prepareBranch n S vals sys) =
      (Finset.univ.filter fun σ : BitString n =>
        S.map (extendAssignment σ) = vals ∧ evalSystem sys (extendAssignment σ) = true).card := by
  have hbij : (Finset.univ.filter fun σ : BitString n =>
        S.map (extendAssignment σ) = vals ∧ evalSystem sys (extendAssignment σ) = true).card =
      (Finset.univ.filter fun τ : BitString (n - S.length) =>
        evalSystem sys (extendAssignment (mergeAssignment hS hSn vals τ)) = true).card := by
    symm
    refine Finset.card_bij (fun τ _ => (fiberEquiv hS hSn hvals τ).val)
      (fun τ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fiberEquiv hS hSn hvals τ).property,
        (Finset.mem_filter.mp hτ).2⟩)
      (fun _ _ _ _ h => (fiberEquiv hS hSn hvals).injective (Subtype.ext h)) fun σ hσ => ?_
    obtain ⟨-, hmap, hev⟩ := Finset.mem_filter.mp hσ
    let τ := (fiberEquiv hS hSn hvals).symm ⟨σ, hmap⟩
    have hτ : (fiberEquiv hS hSn hvals τ).val = σ :=
      congrArg Subtype.val ((fiberEquiv hS hSn hvals).apply_symm_apply ⟨σ, hmap⟩)
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hτ⟩
    change evalSystem sys (extendAssignment (fiberEquiv hS hSn hvals τ).val) = true
    rwa [hτ]
  rw [hbij]
  simp only [fun τ => evalSystem_mergeAssignment (vals := vals) hS hSn hvars τ]
  unfold prepareBranch
  dsimp only
  split_ifs
  · simp only [branchRootCount, Finset.filter_false, Finset.card_empty]
  · simp only [branchRootCount, Finset.filter_true_of_mem, implies_true, Finset.card_univ]
    exact BitString.card.symm
  · rfl

/-- **Exponential-branching decomposition identity**: for `S.Nodup` in `< n` and `sys` on `< n`,
summing `branchCountOracle solver` over `0 ≤ idx < 2 ^ S.length` via `lowBits S.length idx` equals
`rootCount n sys` whenever `solver` is exact on `.reduced` branches. -/
theorem sum_branch_count_eq_rootCount
    {n : ℕ} {S : List ℕ} {sys : List (List (List ℕ))} {solver : ℕ → List (List (List ℕ)) → ℕ}
    (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n) (hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n)
    (hsolver : ∀ vals, vals.length = S.length → ∀ n' sys',
      prepareBranch n S vals sys = .reduced n' sys' → solver n' sys' = rootCount n' sys') :
    ((List.range (2 ^ S.length)).map fun idx =>
      branchCountOracle solver (prepareBranch n S (lowBits S.length idx) sys)).sum =
      rootCount n sys := by
  have hmap : ((List.range (2 ^ S.length)).map fun idx =>
      branchCountOracle solver (prepareBranch n S (lowBits S.length idx) sys)) =
      (enumList S.length).map fun vals =>
        branchCountOracle solver (prepareBranch n S vals sys) := by
    rw [← BooleanFold.decoded_range_eq_enumList, List.map_map]; rfl
  have horacle : ∀ vals ∈ enumList S.length,
      branchCountOracle solver (prepareBranch n S vals sys) =
        branchRootCount (prepareBranch n S vals sys) := fun vals hvals => by
    cases hout : prepareBranch n S vals sys with
    | contradiction | tautology _ => rfl
    | reduced n' sys' => exact hsolver vals (BitString.length_of_mem_enumList hvals) n' sys' hout
  have hnd : (enumList S.length).Nodup := BitString.nodup_enumList S.length
  rw [hmap, List.map_congr_left horacle, ← List.sum_toFinset _ hnd]
  let roots := Finset.univ.filter fun σ : BitString n => evalSystem sys (extendAssignment σ) = true
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := roots) (t := (enumList S.length).toFinset)
    (f := fun σ : BitString n => S.map (extendAssignment σ))
    (fun σ _ => List.mem_toFinset.mpr (BitString.mem_enumList.mpr (List.length_map _)))
  rw [rootCount, hpart]; refine Finset.sum_congr rfl fun vals hvals => ?_
  rw [branchRootCount_prepareBranch hS hSn hvars
    (BitString.length_of_mem_enumList (List.mem_toFinset.mp hvals))]
  congr 1; ext σ; simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

/-! ### 5. Plain Polynomial-Time Certificates for `heavyVarList` and `prepareBranch` -/

private theorem length_enc_substituteEquation_le (S : List ℕ) (vals : List Bool)
    (eq : List (List ℕ)) :
    (encList (encList encNat) (substituteEquation S vals eq)).length ≤
      (encList (encList encNat) eq).length :=
  (length_enc_reduceEquation_le _).trans
    ((length_encList_map_le _ _ fun _ _ => length_encList_sublist encNat List.filter_sublist).trans
      (length_encList_sublist _ List.filter_sublist))

/-- Computing `heavyVarList n b₀ sys` (`n` in unary, `b₀` in binary) is polynomial-time. -/
theorem computableInPolyTime_heavyVarList :
    ComputableInPolyTime
      (fun (((n, b₀), sys) : (ℕ × ℕ) × List (List (List ℕ))) => heavyVarList n b₀ sys)
      (encProd (encProd encUnary encNat) encSparseSystem)
      (encList encNat) := by
  have _ := computableInPolyTime_varDegree
  refine ComputableInPolyTime.filterWithInput
    (test := fun (x : (ℕ × ℕ) × List (List (List ℕ))) v => decide (x.1.2 < varDegree v x.2))
    ((ComputableInPolyTime.range.comp (by polytime)).reencodeList .unary_to_binary)
    (ComputableInPolyTime.binary_lt' (by polytime) (by polytime))

@[fun_prop] theorem computableInPolyTime_heavyVarList_comp {α : Type} {encIn : α ↪ List Bool}
    {fn fb : α → ℕ} {fsys : α → List (List (List ℕ))}
    (hn : ComputableInPolyTime fn encIn encUnary) (hb : ComputableInPolyTime fb encIn encNat)
    (hsys : ComputableInPolyTime fsys encIn encSparseSystem) :
    ComputableInPolyTime (fun a => heavyVarList (fn a) (fb a) (fsys a)) encIn (encList encNat) :=
  computableInPolyTime_heavyVarList.comp ((hn.prod hb).prod hsys)

/-- `relabelFreeVar` is computable in polynomial time. -/
theorem computableInPolyTime_relabelFreeVar :
    ComputableInPolyTime (fun p : List ℕ × ℕ => relabelFreeVar p.1 p.2)
      (encProd (encList encNat) encNat) encNat := by
  polytime [relabelFreeVar]

@[fun_prop] theorem computableInPolyTime_relabelFreeVar_comp {α : Type} {encIn : α ↪ List Bool}
    {S : α → List ℕ} {v : α → ℕ} (hS : ComputableInPolyTime S encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => relabelFreeVar (S a) (v a)) encIn encNat :=
  computableInPolyTime_relabelFreeVar.comp (hS.prod hv)

/-- `relabelEquation` is computable in polynomial time. -/
theorem computableInPolyTime_relabelEquation :
    ComputableInPolyTime (fun p : List ℕ × List (List ℕ) => relabelEquation p.1 p.2)
      (encProd (encList encNat) encSparseEquation) encSparseEquation := by
  polytime [relabelEquation]

@[fun_prop] theorem computableInPolyTime_relabelEquation_comp {α : Type} {encIn : α ↪ List Bool}
    {S : α → List ℕ} {eq : α → List (List ℕ)} (hS : ComputableInPolyTime S encIn (encList encNat))
    (heq : ComputableInPolyTime eq encIn encSparseEquation) :
    ComputableInPolyTime (fun a => relabelEquation (S a) (eq a)) encIn encSparseEquation :=
  computableInPolyTime_relabelEquation.comp (hS.prod heq)

/-- `substituteEquation` is computable in polynomial time. -/
theorem computableInPolyTime_substituteEquation :
    ComputableInPolyTime
      (fun ((S, vals, eq) : List ℕ × (List Bool × List (List ℕ))) =>
        substituteEquation S vals eq)
      (encProd (encList encNat) (encProd encBits encSparseEquation))
      encSparseEquation := by
  have _ := computableInPolyTime_reduceEquation
  polytime [substituteEquation]

@[fun_prop] theorem computableInPolyTime_substituteEquation_comp {α : Type} {encIn : α ↪ List Bool}
    {S : α → List ℕ} {vals : α → List Bool} {eq : α → List (List ℕ)}
    (hS : ComputableInPolyTime S encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn encBits)
    (heq : ComputableInPolyTime eq encIn encSparseEquation) :
    ComputableInPolyTime (fun a => substituteEquation (S a) (vals a) (eq a))
      encIn encSparseEquation :=
  computableInPolyTime_substituteEquation.comp (hS.prod (hvals.prod heq))

/-- `prepareBranch` is computable in polynomial time. -/
theorem computableInPolyTime_prepareBranch :
    ComputableInPolyTime
      (fun ((n, S, vals, sys) : ℕ × List ℕ × List Bool × List (List (List ℕ))) =>
        prepareBranch n S vals sys)
      (encProd encUnary (encProd (encList encNat)
        (encProd encBits encSparseSystem))) encBranchOutcome := by
  let P := ℕ × List ℕ × List Bool × List (List (List ℕ))
  let encOptSys := encSilentOption encSparseSystem
  let encInner := encProd encUnary encOptSys
  let encOut := encSilentOption encInner
  let encIn := encProd encUnary (encProd (encList encNat) (encProd encBits encSparseSystem))
  let nz (p : P) := (p.2.2.2.map (substituteEquation p.2.1 p.2.2.1)).filter fun eq => !eq.isEmpty
  have hnonZero : ComputableInPolyTime nz encIn encSparseSystem := by polytime [nz]
  have hrelMap : ComputableInPolyTime (fun p : P => (nz p).map (relabelEquation p.2.1))
      encIn encSparseSystem := by polytime
  have hn' : ComputableInPolyTime (fun p : P => p.1 - p.2.1.length) encIn encUnary := by polytime
  have hc2 : ComputableInPolyTime (fun p : P => (nz p).isEmpty) encIn encBool := by polytime
  have hopt := (ComputableInPolyTime.decide_mem hnonZero (.const [[]])).ite'
    (.const (encOut := encOut) none)
    (hc2.ite' ((ComputableInPolyTime.optionSome encInner).comp
        (hn'.prod (.const (encOut := encOptSys) none)))
      ((ComputableInPolyTime.optionSome encInner).comp
        (hn'.prod ((ComputableInPolyTime.optionSome encSparseSystem).comp hrelMap))))
  exact hopt.of_enc_eq fun ⟨n, S, vals, sys⟩ =>
    (encBranchOutcome_eq _).trans <| congrArg encOut <| by
      dsimp only [nz, prepareBranch, BranchOutcome.toOption]
      split_ifs <;> rfl

@[fun_prop] theorem computableInPolyTime_prepareBranch_comp {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {S : α → List ℕ} {vals : α → List Bool} {sys : α → List (List (List ℕ))}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hS : ComputableInPolyTime S encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn encBits)
    (hsys : ComputableInPolyTime sys encIn encSparseSystem) :
    ComputableInPolyTime (fun a => prepareBranch (n a) (S a) (vals a) (sys a))
      encIn encBranchOutcome := by
  simpa only [Function.comp_def] using
    computableInPolyTime_prepareBranch.comp (hn.prod (hS.prod (hvals.prod hsys)))

/-! ### 6. Space-Efficient Streaming `BooleanFold` Combinator -/

/-- Input record for streaming heavy-variable branching. -/
structure BranchInput where
  /-- Total variable count `n`. -/
  numVars : ℕ
  /-- Heavy-variable list `S`. -/
  vars : List ℕ
  /-- Sparse equation system `sys`. -/
  system : List (List (List ℕ))
  deriving DecidableEq, Inhabited

/-- Native encoding of `BranchInput`, encoding `(numVars, vars, system)` in field order as
`encProd encUnary (encProd (encList encNat) encSparseSystem)` (`numVars` in unary, `vars` and
`system` as framed lists). -/
enc_structure encBranchInput : BranchInput where
  numVars : encUnary, vars : (encList encNat), system : encSparseSystem

/-- Streaming accumulator of `HeavyBranchFold`, pairing the invariant `BranchInput` with the
running common-zero `totalCount`. -/
structure BranchAcc where
  /-- Fixed heavy-variable branching input `(numVars, vars, system)`. -/
  input : BranchInput
  /-- Running sum of common-zero counts across processed branches. -/
  totalCount : ℕ
  deriving DecidableEq, Inhabited

/-- Native encoding of `BranchAcc`, framing `encBranchInput` before the binary `totalCount`
(`encProd encBranchInput encNat`). -/
enc_structure encBranchAcc : BranchAcc where
  input : encBranchInput, totalCount : encNat

/-- Encoded-size non-expansion against the parent system: every `.reduced n' sys'` branch produced
by `prepareBranch` has encoded solver input `(n', sys')` no longer than the parent `(n, sys)`. -/
theorem length_enc_reduced_le_parent {n n' : ℕ} {S : List ℕ} {vals : List Bool}
    {sys sys' : List (List (List ℕ))} (hred : prepareBranch n S vals sys = .reduced n' sys') :
    (encProd encUnary encSparseSystem (n', sys')).length ≤
      (encProd encUnary encSparseSystem (n, sys)).length := by
  obtain ⟨_, _, rfl, rfl⟩ := prepareBranch_eq_reduced_iff.mp hred
  have hrel : ∀ eq₁ : List (List ℕ), (encList (encList encNat) (relabelEquation S eq₁)).length ≤
      (encList (encList encNat) eq₁).length := fun eq₁ =>
    length_encList_map_le (encList encNat) (encList encNat) fun m _ =>
      length_encList_map_le encNat encNat fun v _ => by
        simpa [Nat.size_eq_bits_len, relabelFreeVar] using Nat.size_le_size (Nat.sub_le v _)
  have hsys : (encSparseSystem
      (((sys.map (substituteEquation S vals)).filter fun eq => !eq.isEmpty).map
        (relabelEquation S))).length ≤ (encSparseSystem sys).length :=
    (length_encList_map_le _ _ fun eq₁ _ => hrel eq₁).trans
      ((length_encList_sublist _ List.filter_sublist).trans
        (length_encList_map_le _ _ fun eq₀ _ => length_enc_substituteEquation_le S vals eq₀))
  enc_len

/-- Encoded-size non-expansion: every `.reduced n' sys'` branch produced by `prepareBranch` has
encoded solver input `(n', sys')` no longer than the parent `encBranchInput ⟨n, S, sys⟩`. -/
theorem length_enc_reduced_le {n n' : ℕ} {S : List ℕ} {vals : List Bool}
    {sys sys' : List (List (List ℕ))} (hred : prepareBranch n S vals sys = .reduced n' sys') :
    (encProd encUnary encSparseSystem (n', sys')).length ≤
      (encBranchInput ⟨n, S, sys⟩).length := by
  refine (length_enc_reduced_le_parent hred).trans ?_
  enc_len [encBranchInput_apply, encBranchInputFields]

/-- Single streaming step of heavy-variable branching. -/
def branchBody (solver : ℕ → List (List (List ℕ)) → ℕ)
    (p : BooleanFold.CallbackInput BranchAcc) : BranchAcc :=
  ⟨p.acc.input, p.acc.totalCount +
    branchCountOracle solver
      (prepareBranch p.acc.input.numVars p.acc.input.vars p.word p.acc.input.system)⟩
/-- Stream all `2 ^ |S|` heavy-variable assignments via `BooleanFold.run` without materializing the
assignment list, returning `(finalIdx, ⟨|S|, ⟨inp, totalCount⟩⟩)`. -/
def streamBranches (solver : ℕ → List (List (List ℕ)) → ℕ) (inp : BranchInput) :
    ℕ × BooleanFold.StreamAcc BranchAcc :=
  BooleanFold.run (branchBody solver) inp.vars.length ⟨inp, 0⟩
/-- Total common-zero count computed by streaming `2 ^ |S|` heavy-variable branches. -/
def countByBranching (solver : ℕ → List (List (List ℕ)) → ℕ) (inp : BranchInput) : ℕ :=
  (streamBranches solver inp).2.acc.totalCount

/-- Prefix invariant of `BooleanFold.runPrefix`: `inp` is preserved and the accumulator holds the
sum of the first `j` decoded branch counts. -/
theorem runPrefix_branchBody_accumulator (solver : ℕ → List (List (List ℕ)) → ℕ)
    (inp : BranchInput) (j : ℕ) :
    (BooleanFold.runPrefix (branchBody solver) inp.vars.length j ⟨inp, 0⟩).2.acc =
      ⟨inp, ((List.range j).map fun idx =>
        branchCountOracle solver
          (prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system)).sum⟩ := by
  have hinp := congrArg Prod.snd (IndexFold.run_proj_eq_of_step
    (BooleanFold.visit (branchBody solver)) (fun st => (st.width, st.acc.input))
    (fun _ => rfl) j ⟨inp.vars.length, ⟨inp, 0⟩⟩)
  have hsum := IndexFold.run_acc_eq_sum_range (BooleanFold.visit (branchBody solver))
    (fun st => (st.width, st.acc.input)) (fun st => st.acc.totalCount)
    (fun idx => branchCountOracle solver
      (prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system))
    ⟨inp.vars.length, ⟨inp, 0⟩⟩ rfl (fun _ => rfl)
    (fun _ _ h => by
      obtain ⟨hw, hi⟩ := Prod.mk.inj h
      simp only [BooleanFold.visit, branchBody, hw, hi]) j
  cases h : (BooleanFold.runPrefix (branchBody solver) inp.vars.length j ⟨inp, 0⟩).2.acc
  simp_all [BooleanFold.runPrefix]

/-- **Streaming correctness**: for `S.Nodup` in `< n` and `sys` on `< n`,
`(streamBranches solver ⟨n, S, sys⟩).2.acc = ⟨⟨n, S, sys⟩, rootCount n sys⟩`
when `solver` is exact on `.reduced` branches. -/
theorem streamBranches_correct {n : ℕ} {S : List ℕ} {sys : List (List (List ℕ))}
    {solver : ℕ → List (List (List ℕ)) → ℕ}
    (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n) (hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n)
    (hsolver : ∀ vals, vals.length = S.length → ∀ n' sys',
      prepareBranch n S vals sys = .reduced n' sys' → solver n' sys' = rootCount n' sys') :
    (streamBranches solver ⟨n, S, sys⟩).2.acc =
      ⟨⟨n, S, sys⟩, rootCount n sys⟩ := by
  rw [streamBranches, BooleanFold.run, runPrefix_branchBody_accumulator,
    sum_branch_count_eq_rootCount hS hSn hvars hsolver]

/-- **Streaming count correctness**: for `S.Nodup` in `< n` and `sys` on `< n`, `countByBranching
solver ⟨n, S, sys⟩ = rootCount n sys` when `solver` is exact on `.reduced` branches. -/
theorem countByBranching_eq_rootCount {n : ℕ} {S : List ℕ} {sys : List (List (List ℕ))}
    {solver : ℕ → List (List (List ℕ)) → ℕ}
    (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n) (hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n)
    (hsolver : ∀ vals, vals.length = S.length → ∀ n' sys',
      prepareBranch n S vals sys = .reduced n' sys' → solver n' sys' = rootCount n' sys') :
    countByBranching solver ⟨n, S, sys⟩ = rootCount n sys :=
  congrArg BranchAcc.totalCount (streamBranches_correct hS hSn hvars hsolver)

end Cslib.GenericRAM.HeavyBranchFold
end

public section
namespace Cslib.GenericRAM.HeavyBranchFold
open Cslib Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-- The cost `f (n', sys')` of a reduced branch outcome `.reduced n' sys'`, and `0` on the other
outcomes, on which no solver runs. -/
@[expose] def reducedCost (f : ℕ × List (List (List ℕ)) → ℕ) : BranchOutcome → ℕ
  | .reduced n' sys' => f (n', sys')
  | _ => 0

/-- `reducedCost` returns `0` on a `.contradiction` outcome. -/
@[simp] theorem reducedCost_contradiction (f : ℕ × List (List (List ℕ)) → ℕ) :
    reducedCost f .contradiction = 0 :=
  rfl

/-- `reducedCost` returns `0` on a `.tautology n'` outcome. -/
@[simp] theorem reducedCost_tautology (f : ℕ × List (List (List ℕ)) → ℕ) (n' : ℕ) :
    reducedCost f (.tautology n') = 0 :=
  rfl

/-- `reducedCost` evaluates `f (n', sys')` on a `.reduced n' sys'` outcome. -/
@[simp] theorem reducedCost_reduced (f : ℕ × List (List (List ℕ)) → ℕ) (n' : ℕ)
    (sys' : List (List (List ℕ))) :
    reducedCost f (.reduced n' sys') = f (n', sys') :=
  rfl

/-- The largest cost `cost (n', sys')` over the reduced branches `.reduced n' sys'` of the
streaming input `⟨n, S, eqs⟩`, over all `2 ^ |S|` assignments to `S`. -/
noncomputable def maxReducedCost (cost : ℕ × List (List (List ℕ)) → ℕ) (inp : BranchInput) : ℕ :=
  let ⟨n, S, eqs⟩ := inp
  ((List.range (2 ^ S.length)).map fun idx =>
    reducedCost cost (prepareBranch n S (lowBits S.length idx) eqs)).foldl max 0

/-- The cost of every reduced branch is at most `maxReducedCost`. -/
theorem le_maxReducedCost (cost : ℕ × List (List (List ℕ)) → ℕ) {n : ℕ} {S : List ℕ}
    {eqs : List (List (List ℕ))} {idx : ℕ} (hidx : idx < 2 ^ S.length) {n' : ℕ}
    {sys' : List (List (List ℕ))}
    (hred : prepareBranch n S (lowBits S.length idx) eqs = .reduced n' sys') :
    cost (n', sys') ≤ maxReducedCost cost ⟨n, S, eqs⟩ := by
  unfold maxReducedCost
  refine List.le_max_of_mem
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, ?_⟩))
  rw [hred, reducedCost]

/-- `maxReducedCost` is at most any bound on the costs of the reduced branches. -/
theorem maxReducedCost_le {cost : ℕ × List (List (List ℕ)) → ℕ} {n : ℕ} {S : List ℕ}
    {eqs : List (List (List ℕ))} {B : ℕ}
    (hB : ∀ idx < 2 ^ S.length, ∀ n' sys',
      prepareBranch n S (lowBits S.length idx) eqs = .reduced n' sys' → cost (n', sys') ≤ B) :
    maxReducedCost cost ⟨n, S, eqs⟩ ≤ B := by
  unfold maxReducedCost
  refine (List.max_le_iff (l := _ :: _) (by simp)).mpr ?_
  simp only [List.mem_cons, forall_eq_or_imp]
  refine ⟨Nat.zero_le B, fun x hx => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hx
  cases hout : prepareBranch n S (lowBits S.length idx) eqs with
  | contradiction | tautology _ => exact Nat.zero_le B
  | reduced n' sys' => exact hB idx (List.mem_range.mp hidx) n' sys' hout

/-- Selected-branch native certificate for `branchCountOracle solver`: a fixed `csolver` runs ONLY
on `.reduced n' sys'` outcomes, while `.contradiction` emits `0` and `.tautology n'` emits `2 ^ n'`
via `BooleanFold.clock` in linear time and space. -/
@[expose] noncomputable def branchCountCertificate {solver : ℕ → List (List (List ℕ)) → ℕ}
    (csolver : NativeCertificate (fun p : ℕ × List (List (List ℕ)) => solver p.1 p.2)
      (encProd encUnary encSparseSystem) encNat) :
    NativeCertificate (branchCountOracle solver) encBranchOutcome encNat :=
  let encSys := encSparseSystem
  let encInner := encProd encUnary (encSilentOption encSys)
  let cpair : NativeCertificate
      (fun (((n, _), sys) :
          (ℕ × Option (List (List (List ℕ)))) × List (List (List ℕ))) => (n, sys))
      (encProd encInner encSys) (encProd encUnary encSys) :=
    ((NativeCertificate.linear (ComputableInOWithOutput.fst encInner encSys)).fst).prod
      (NativeCertificate.payload encInner encSys)
  let innerCert : NativeCertificate
      (fun q : ℕ × Option (List (List (List ℕ))) =>
        q.2.elim (2 ^ q.1) (fun sys' => solver q.1 sys')) encInner encNat :=
    NativeCertificate.option (NativeCertificate.payload encUnary (encSilentOption encSys))
      (BooleanFold.clock.pull (encSilentOption encSys)) (csolver.comp cpair)
  (NativeCertificate.option (value := BranchOutcome.toOption)
    (NativeCertificate.linear (f := BranchOutcome.toOption)
      (ei := encBranchOutcome) (em := encSilentOption encInner)
      (.of_eq fun o => (encBranchOutcome_eq o).symm))
    (NativeCertificate.const 0)
    (innerCert.comp (NativeCertificate.payload encBranchOutcome encInner))).congr
    fun o => by cases o <;> rfl

/-- Time and workspace bounds for `branchCountCertificate csolver` on a branch outcome `o`:
linear encoding overhead plus `reducedCost csolver.time o` / `reducedCost csolver.space o`. -/
theorem branchCountCertificate_bounds {solver : ℕ → List (List (List ℕ)) → ℕ}
    (csolver : NativeCertificate (fun p : ℕ × List (List (List ℕ)) => solver p.1 p.2)
      (encProd encUnary encSparseSystem) encNat) (o : BranchOutcome) :
    (branchCountCertificate csolver).time o ≤
        20 * (encBranchOutcome o).length + 5 + reducedCost csolver.time o ∧
      (branchCountCertificate csolver).space o ≤
        20 * (encBranchOutcome o).length + 5 + reducedCost csolver.space o := by
  cases o with
  | contradiction =>
    dsimp only [branchCountCertificate, NativeCertificate.congr, NativeCertificate.option,
      NativeCertificate.linear, NativeCertificate.const, BranchOutcome.toOption, Option.elim,
      reducedCost]
    omega
  | tautology _ | reduced _ _ =>
    rw [encBranchOutcome_eq]
    dsimp only [branchCountCertificate, NativeCertificate.congr, NativeCertificate.option,
      NativeCertificate.linear, NativeCertificate.comp, NativeCertificate.payload,
      NativeCertificate.pull, NativeCertificate.prod, NativeCertificate.fst, NativeCertificate.post,
      BooleanFold.clock, BranchOutcome.toOption, Option.elim, reducedCost]
    enc_len [encBranchOutcome_eq, BranchOutcome.toOption]

/-- Preparing a branch from one `BooleanFold` callback input is polynomial-time. -/
theorem computableInPolyTime_prepareStep :
    ComputableInPolyTime
      (fun p : BooleanFold.CallbackInput BranchAcc =>
        prepareBranch p.acc.input.numVars p.acc.input.vars p.word p.acc.input.system)
      (BooleanFold.encCallbackInput encBranchAcc) encBranchOutcome := by
  open scoped BooleanFold in
  fun_prop
private theorem computableInPolyTime_dim :
    ComputableInPolyTime (fun inp : BranchInput => inp.vars.length) encBranchInput encUnary := by
  fun_prop
/-- Native polynomial-time certificate for preparing one `BranchOutcome` callback step. -/
noncomputable def prepareStepCert :
    NativeCertificate
      (fun p : BooleanFold.CallbackInput BranchAcc =>
        prepareBranch p.acc.input.numVars p.acc.input.vars p.word p.acc.input.system)
      (BooleanFold.encCallbackInput encBranchAcc) encBranchOutcome :=
  NativeCertificate.ofPolyTime computableInPolyTime_prepareStep

/-- Both resource bounds of `prepareStepCert` are polynomial in the encoded callback input. -/
theorem prepareStepCert_isPolynomial : prepareStepCert.IsPolynomial :=
  NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_prepareStep

/-- Native polynomial-time certificate for binary natural-number addition. -/
noncomputable def binaryAddCert :
    NativeCertificate (fun p : ℕ × ℕ => p.1 + p.2) (encProd encNat encNat) encNat :=
  NativeCertificate.ofPolyTime ComputableInPolyTime.binary_add

/-- Both resource bounds of `binaryAddCert` are polynomial in the encoded operand pair. -/
theorem binaryAddCert_isPolynomial : binaryAddCert.IsPolynomial :=
  NativeCertificate.ofPolyTime_isPolynomial ComputableInPolyTime.binary_add

/-- Native polynomial-time certificate for extracting the branching dimension `inp.vars.length`. -/
noncomputable def dimCert :
    NativeCertificate (fun inp : BranchInput => inp.vars.length) encBranchInput encUnary :=
  NativeCertificate.ofPolyTime computableInPolyTime_dim

/-- Both resource bounds of `dimCert` are polynomial in the encoded branching input. -/
theorem dimCert_isPolynomial : dimCert.IsPolynomial :=
  NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_dim
/-- Native certificate initializing the streaming branch accumulator `⟨inp, 0⟩`. -/
@[expose] noncomputable def initAccCert :
    NativeCertificate (fun inp : BranchInput => BranchAcc.mk inp 0)
      encBranchInput encBranchAcc :=
  ((NativeCertificate.linear
      (ComputableInOWithOutput.of_eq (encIn := encBranchInput) (encMid := encBranchInput) fun _ =>
        rfl)).prod
      (NativeCertificate.const 0)).post
    encBranchAcc_mk_deg.inO_one

/-- Per-branch native callback certificate for `branchBody solver` (for a fixed `solver`). -/
@[expose] noncomputable def branchBodyCertificate {solver : ℕ → List (List (List ℕ)) → ℕ}
    (csolver : NativeCertificate (fun p : ℕ × List (List (List ℕ)) => solver p.1 p.2)
      (encProd encUnary encSparseSystem) encNat) :
    NativeCertificate (branchBody solver)
      (BooleanFold.encCallbackInput encBranchAcc) encBranchAcc :=
  let cpay := NativeCertificate.linear (BooleanFold.encCallbackInput_acc_inO encBranchAcc)
  ((cpay.post encBranchAcc_input_inO).prod
    (binaryAddCert.comp
      ((cpay.post encBranchAcc_totalCount_inO).prod
        ((branchCountCertificate csolver).comp prepareStepCert)))).post
    encBranchAcc_mk_deg.inO_one
/-- Full streaming native certificate for `streamBranches solver` (for a fixed `solver`). -/
@[expose] noncomputable def certificate {solver : ℕ → List (List (List ℕ)) → ℕ}
    (csolver : NativeCertificate (fun p : ℕ × List (List (List ℕ)) => solver p.1 p.2)
      (encProd encUnary encSparseSystem) encNat) :
    NativeCertificate (streamBranches solver)
      encBranchInput (BooleanFold.encStreamState encBranchAcc) :=
  BooleanFold.certificate dimCert initAccCert (branchBodyCertificate csolver)
/-- Full streaming native certificate for `countByBranching solver` (for a fixed `solver`). -/
@[expose] noncomputable def countCertificate {solver : ℕ → List (List (List ℕ)) → ℕ}
    (csolver : NativeCertificate (fun p : ℕ × List (List (List ℕ)) => solver p.1 p.2)
      (encProd encUnary encSparseSystem) encNat) :
    NativeCertificate (countByBranching solver) encBranchInput encNat :=
  (((certificate csolver).snd).post (BooleanFold.encStreamAcc_acc_inO encBranchAcc)).post
    encBranchAcc_totalCount_inO

/-- The counting certificate inherits the full streaming branch certificate's time bound. -/
@[simp] theorem countCertificate_time {solver : ℕ → List (List (List ℕ)) → ℕ}
    (csolver : NativeCertificate (fun p : ℕ × List (List (List ℕ)) => solver p.1 p.2)
      (encProd encUnary encSparseSystem) encNat) :
    (countCertificate csolver).time = (certificate csolver).time := rfl

/-- The counting certificate inherits the full streaming branch certificate's space bound. -/
@[simp] theorem countCertificate_space {solver : ℕ → List (List (List ℕ)) → ℕ}
    (csolver : NativeCertificate (fun p : ℕ × List (List (List ℕ)) => solver p.1 p.2)
      (encProd encUnary encSparseSystem) encNat) :
    (countCertificate csolver).space = (certificate csolver).space := rfl
private theorem length_le_encBranchInput (inp : BranchInput) :
    2 * inp.numVars + 2 * inp.vars.length + 2 ≤ (encBranchInput inp).length := by
  have hS : inp.vars.length ≤ (encList encNat inp.vars).length :=
    SizedListEncoding.length_le (encA := encNat) inp.vars
  enc_len [encBranchInput_apply, encBranchInputFields]

/-- Prefix sum bound: when `solver n' sys' ≤ 2 ^ n'` on reduced branches of `inp`, every streaming
prefix `j ≤ 2 ^ |S|` keeps the running sum at most `j * 2 ^ (n - |S|)`. -/
theorem runPrefix_sum_le {solver : ℕ → List (List (List ℕ)) → ℕ} {inp : BranchInput}
    (hbound : ∀ idx, idx < 2 ^ inp.vars.length → ∀ n' sys',
      prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system =
        .reduced n' sys' →
      solver n' sys' ≤ 2 ^ n')
    {j : ℕ} (hj : j ≤ 2 ^ inp.vars.length) :
    (BooleanFold.runPrefix (branchBody solver) inp.vars.length j ⟨inp, 0⟩).2.acc.totalCount ≤
      j * 2 ^ (inp.numVars - inp.vars.length) := by
  rw [runPrefix_branchBody_accumulator]
  have hterm : ∀ x ∈ (List.range j).map (fun idx =>
      branchCountOracle solver
        (prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system)),
      x ≤ 2 ^ (inp.numVars - inp.vars.length) := by
    intro x hx; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hx
    have hlt : idx < 2 ^ inp.vars.length := Nat.lt_of_lt_of_le (List.mem_range.mp hidx) hj
    cases hout : prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system with
    | contradiction => exact Nat.zero_le _
    | tautology n' => rw [prepareBranch_freeVars_eq.1 hout]; exact le_rfl
    | reduced n' sys' => exact (prepareBranch_freeVars_eq.2 sys' hout) ▸ hbound idx hlt n' sys' hout
  simpa only [List.length_map, List.length_range, smul_eq_mul] using
    List.sum_le_length_nsmul _ (2 ^ (inp.numVars - inp.vars.length)) hterm

/-- When `|S| ≤ n` and `solver n' sys' ≤ 2 ^ n'` on reduced branches, the running sum satisfies
`Z ≤ 2 ^ n` throughout the entire streaming traversal (§5.5 p. 39 of [OpenAI2026ETH]). -/
theorem runPrefix_sum_le_two_pow {solver : ℕ → List (List (List ℕ)) → ℕ} {inp : BranchInput}
    (hSn : inp.vars.length ≤ inp.numVars)
    (hbound : ∀ idx, idx < 2 ^ inp.vars.length → ∀ n' sys',
      prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system =
        .reduced n' sys' →
      solver n' sys' ≤ 2 ^ n')
    {j : ℕ} (hj : j ≤ 2 ^ inp.vars.length) :
    (BooleanFold.runPrefix (branchBody solver) inp.vars.length j ⟨inp, 0⟩).2.acc.totalCount ≤
      2 ^ inp.numVars :=
  (runPrefix_sum_le hbound hj).trans <| (Nat.mul_le_mul_right _ hj).trans_eq <|
    (Nat.pow_add 2 _ _).symm.trans (by rw [Nat.add_sub_of_le hSn])

private noncomputable def bodyOverhead (L : ℕ) : ℕ :=
  12 * L + 13 + polyEnvelope prepareStepCert_isPolynomial.1 (6 * L + 4) +
    polyEnvelope prepareStepCert_isPolynomial.2 (6 * L + 4) +
    20 * polyEnvelope computableInPolyTime_prepareStep.polyBounded_length (6 * L + 4) +
    polyEnvelope binaryAddCert_isPolynomial.1 (3 * L + 1) +
    polyEnvelope binaryAddCert_isPolynomial.2 (3 * L + 1)

/-- Solver-independent polynomial overhead per streaming round and for initialization. -/
noncomputable def stepOverhead (L : ℕ) : ℕ :=
  polyEnvelope dimCert_isPolynomial.1 L + polyEnvelope dimCert_isPolynomial.2 L +
    BooleanFold.prepareOverhead encBranchAcc (5 * L + 5) + bodyOverhead L +
    (L + 2) ^ 2 + 7 * L + 3

/-- `stepOverhead` is polynomially bounded in the encoded input length. -/
@[fun_prop] theorem polynomiallyBounded_stepOverhead : PolynomiallyBounded stepOverhead := by
  unfold stepOverhead bodyOverhead; fun_prop

/-- Exact per-step time and workspace decomposition for `branchBodyCertificate csolver`. -/
theorem branchBodyCertificate_eq {solver : ℕ → List (List (List ℕ)) → ℕ}
    (csolver : NativeCertificate (fun p : ℕ × List (List (List ℕ)) => solver p.1 p.2)
      (encProd encUnary encSparseSystem) encNat)
    (w : ℕ) (vals : List Bool) (acc : BranchAcc) :
    let q : BooleanFold.CallbackInput BranchAcc := ⟨⟨w, vals⟩, acc⟩
    let o := prepareBranch acc.input.numVars acc.input.vars vals acc.input.system
    let lq := (BooleanFold.encCallbackInput encBranchAcc q).length
    (branchBodyCertificate csolver).time q =
        2 * lq + prepareStepCert.time q + (branchCountCertificate csolver).time o +
          binaryAddCert.time (acc.totalCount, branchCountOracle solver o) ∧
      (branchBodyCertificate csolver).space q =
        2 * lq + prepareStepCert.space q + (branchCountCertificate csolver).space o +
          binaryAddCert.space (acc.totalCount, branchCountOracle solver o) := by
  dsimp only [branchBodyCertificate, NativeCertificate.prod,
    NativeCertificate.comp, NativeCertificate.linear,
    NativeCertificate.post, Function.comp_def]
  omega

private theorem branch_step_bounds {solver : ℕ → List (List (List ℕ)) → ℕ}
    (csolver : NativeCertificate (fun p : ℕ × List (List (List ℕ)) => solver p.1 p.2)
      (encProd encUnary encSparseSystem) encNat)
    {R_solver Q_solver : BranchInput → ℕ}
    (hbound : ∀ (inp : BranchInput) idx, idx < 2 ^ inp.vars.length → ∀ n' sys',
      prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system =
        .reduced n' sys' →
      solver n' sys' ≤ 2 ^ n')
    (hR : ∀ (inp : BranchInput) idx, idx < 2 ^ inp.vars.length → ∀ n' sys',
      prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system =
        .reduced n' sys' →
      csolver.time (n', sys') ≤ R_solver inp)
    (hQ : ∀ (inp : BranchInput) idx, idx < 2 ^ inp.vars.length → ∀ n' sys',
      prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system =
        .reduced n' sys' →
      csolver.space (n', sys') ≤ Q_solver inp)
    (inp : BranchInput) {j : ℕ} (hj : j ≤ 2 ^ inp.vars.length) :
    let L := (encBranchInput inp).length
    let acc := (BooleanFold.runPrefix (branchBody solver) inp.vars.length j ⟨inp, 0⟩).2.acc
    let q : BooleanFold.CallbackInput BranchAcc :=
      ⟨⟨inp.vars.length, lowBits inp.vars.length j⟩, acc⟩
    (encBranchAcc acc).length ≤ 3 * L + 1 ∧
      (branchBodyCertificate csolver).time q ≤ bodyOverhead L + R_solver inp ∧
      (branchBodyCertificate csolver).space q ≤ bodyOverhead L + Q_solver inp := by
  intro L acc q
  have hL : 2 * inp.numVars + 2 * inp.vars.length + 2 ≤ L := length_le_encBranchInput inp
  have hst_inp : acc.input = inp :=
    congrArg BranchAcc.input (runPrefix_branchBody_accumulator solver inp j)
  have hsum_le : acc.totalCount ≤ 2 ^ (inp.vars.length + inp.numVars) :=
    (runPrefix_sum_le (hbound inp) hj).trans <|
      (Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))).trans_eq
        (Nat.pow_add 2 _ _).symm
  have hlen_accSum : (encNat acc.totalCount).length ≤ L := by
    have := length_encNat_le_of_le_two_pow hsum_le; omega
  have hlen_acc : (encBranchAcc acc).length ≤ 3 * L + 1 := by
    enc_len [encBranchAcc_apply, encBranchAccFields, hst_inp]
  have hlen_q : (BooleanFold.encCallbackInput encBranchAcc q).length ≤ 6 * L + 4 := by
    have := BooleanFold.length_callback_input (encB := encBranchAcc) inp.vars.length j acc
    dsimp only [q]; omega
  let idx' := j % 2 ^ inp.vars.length
  have hidx'_lt : idx' < 2 ^ inp.vars.length := Nat.mod_lt j (Nat.two_pow_pos _)
  have hlow_eq : lowBits inp.vars.length j = lowBits inp.vars.length idx' :=
    (lowBits_mod_two_pow inp.vars.length j).symm
  let o :=
    prepareBranch acc.input.numVars acc.input.vars (lowBits inp.vars.length j) acc.input.system
  have ho_eq :
      o = prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx') inp.system := by
    dsimp only [o]; rw [hst_inp, hlow_eq]
  obtain ⟨hbc_le, hsolT, hsolS⟩ : branchCountOracle solver o ≤ 2 ^ inp.numVars ∧
      reducedCost csolver.time o ≤ R_solver inp ∧ reducedCost csolver.space o ≤ Q_solver inp := by
    rw [ho_eq]
    cases hout : prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx') inp.system with
    | contradiction => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | tautology n' =>
      rw [prepareBranch_freeVars_eq.1 hout]
      exact ⟨Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _), Nat.zero_le _, Nat.zero_le _⟩
    | reduced n' sys' =>
      have hn' := prepareBranch_freeVars_eq.2 sys' hout
      exact ⟨(hbound inp idx' hidx'_lt n' sys' hout).trans
          (hn' ▸ Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)),
        hR inp idx' hidx'_lt n' sys' hout, hQ inp idx' hidx'_lt n' sys' hout⟩
  have hlen_bc : (encNat (branchCountOracle solver o)).length ≤ L := by
    have := length_encNat_le_of_le_two_pow hbc_le; omega
  have hlen_add : (encProd encNat encNat (acc.totalCount, branchCountOracle solver o)).length ≤
      3 * L + 1 := by rw [length_encProd]; dsimp only; omega
  have hpsT := le_polyEnvelope prepareStepCert_isPolynomial.1 q hlen_q
  have hpsS := le_polyEnvelope prepareStepCert_isPolynomial.2 q hlen_q
  have houtL := le_polyEnvelope computableInPolyTime_prepareStep.polyBounded_length q hlen_q
  have haddT := le_polyEnvelope binaryAddCert_isPolynomial.1 _ hlen_add
  have haddS := le_polyEnvelope binaryAddCert_isPolynomial.2 _ hlen_add
  obtain ⟨hbcT, hbcS⟩ := branchCountCertificate_bounds csolver o
  obtain ⟨hbodyT, hbodyS⟩ :=
    branchBodyCertificate_eq csolver inp.vars.length (lowBits inp.vars.length j) acc
  exact ⟨hlen_acc, by dsimp only [bodyOverhead, q, o] at *; omega,
    by dsimp only [bodyOverhead, q, o] at *; omega⟩

/-- **Space-efficient streaming `ComputableInOWithOutput` bound for `streamBranches`** (§5.5 of
[OpenAI2026ETH]): for fixed `solver` bounded by `2 ^ n'` with time `≤ R_solver` and space
`≤ Q_solver` on `.reduced` branches, runs in time `O(stepOverhead |inp| + (2 ^ |S| + 1) *
(stepOverhead |inp| + R_solver inp))` and workspace `O(stepOverhead |inp| + Q_solver inp)`. -/
theorem streamBranches_computableInO {solver : ℕ → List (List (List ℕ)) → ℕ}
    (csolver : NativeCertificate (fun p : ℕ × List (List (List ℕ)) => solver p.1 p.2)
      (encProd encUnary encSparseSystem) encNat)
    (R_solver Q_solver : BranchInput → ℕ)
    (hbound : ∀ (inp : BranchInput) idx,
      idx < 2 ^ inp.vars.length → ∀ n' sys',
      prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system =
        .reduced n' sys' →
      solver n' sys' ≤ 2 ^ n')
    (hR : ∀ (inp : BranchInput) idx,
      idx < 2 ^ inp.vars.length → ∀ n' sys',
      prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system =
        .reduced n' sys' →
      csolver.time (n', sys') ≤ R_solver inp)
    (hQ : ∀ (inp : BranchInput) idx,
      idx < 2 ^ inp.vars.length → ∀ n' sys',
      prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system =
        .reduced n' sys' →
      csolver.space (n', sys') ≤ Q_solver inp) :
    ComputableInOWithOutput (streamBranches solver)
      encBranchInput (BooleanFold.encStreamState encBranchAcc)
      (fun inp =>
        stepOverhead (encBranchInput inp).length +
          (2 ^ inp.vars.length + 1) * (stepOverhead (encBranchInput inp).length + R_solver inp))
      (fun inp => stepOverhead (encBranchInput inp).length + Q_solver inp) := by
  have hfold := BooleanFold.computableInO dimCert initAccCert (branchBodyCertificate csolver)
    (B := fun inp => 3 * (encBranchInput inp).length + 1)
    (R := fun inp => bodyOverhead (encBranchInput inp).length + R_solver inp)
    (Q := fun inp => bodyOverhead (encBranchInput inp).length + Q_solver inp)
    (fun inp j hj => (branch_step_bounds csolver hbound hR hQ inp hj).1)
    (fun inp j hj => (branch_step_bounds csolver hbound hR hQ inp hj).2.1)
    (fun inp j hj => (branch_step_bounds csolver hbound hR hQ inp hj).2.2)
  refine hfold.mono_le (fun inp => ?_) (fun inp => ?_)
  all_goals
    let L := (encBranchInput inp).length
    have hL : 2 * inp.numVars + 2 * inp.vars.length + 2 ≤ L := length_le_encBranchInput inp
    have hprep := BooleanFold.monotone_prepareOverhead encBranchAcc
      (show 4 * inp.vars.length + 4 + (3 * L + 1) ≤ 5 * L + 5 by omega)
  · have hdT := le_polyEnvelope dimCert_isPolynomial.1 inp le_rfl
    have hsq : (inp.vars.length + 2) ^ 2 ≤ (L + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    simp only [initAccCert, NativeCertificate.post_time, NativeCertificate.prod_time,
      NativeCertificate.linear_time, NativeCertificate.const_time]
    have hmul := Nat.mul_le_mul_left (2 ^ inp.vars.length + 1)
      (show (inp.vars.length + 2) ^ 2 + (3 * L + 1) +
          BooleanFold.prepareOverhead encBranchAcc (4 * inp.vars.length + 4 + (3 * L + 1)) +
          (bodyOverhead L + R_solver inp) ≤ stepOverhead L + R_solver inp by
        dsimp only [stepOverhead, L] at hprep hsq ⊢; omega)
    dsimp only [stepOverhead, L] at hdT hmul ⊢; omega
  · have hdS := le_polyEnvelope dimCert_isPolynomial.2 inp le_rfl
    simp only [initAccCert, NativeCertificate.post_space, NativeCertificate.prod_space,
      NativeCertificate.linear_space, NativeCertificate.const_space]
    dsimp only [stepOverhead, L] at hdS hprep ⊢; omega

/-- **Space-efficient streaming `ComputableInOWithOutput` bound for `countByBranching`** (§5.5 of
[OpenAI2026ETH]): for fixed `solver` bounded by `2 ^ n'` with time `≤ R_solver` and space
`≤ Q_solver` on `.reduced` branches, returns the total count in time `O(stepOverhead |inp| +
(2 ^ |S| + 1) * (stepOverhead |inp| + R_solver inp))` and workspace `O(stepOverhead |inp| +
Q_solver inp)` (with no `2 ^ |S|` factor in workspace). -/
theorem countByBranching_computableInO {solver : ℕ → List (List (List ℕ)) → ℕ}
    (csolver : NativeCertificate (fun p : ℕ × List (List (List ℕ)) => solver p.1 p.2)
      (encProd encUnary encSparseSystem) encNat)
    (R_solver Q_solver : BranchInput → ℕ)
    (hbound : ∀ (inp : BranchInput) idx,
      idx < 2 ^ inp.vars.length → ∀ n' sys',
      prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system =
        .reduced n' sys' →
      solver n' sys' ≤ 2 ^ n')
    (hR : ∀ (inp : BranchInput) idx,
      idx < 2 ^ inp.vars.length → ∀ n' sys',
      prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system =
        .reduced n' sys' →
      csolver.time (n', sys') ≤ R_solver inp)
    (hQ : ∀ (inp : BranchInput) idx,
      idx < 2 ^ inp.vars.length → ∀ n' sys',
      prepareBranch inp.numVars inp.vars (lowBits inp.vars.length idx) inp.system =
        .reduced n' sys' →
      csolver.space (n', sys') ≤ Q_solver inp) :
    ComputableInOWithOutput (countByBranching solver) encBranchInput encNat
      (fun inp =>
        stepOverhead (encBranchInput inp).length +
          (2 ^ inp.vars.length + 1) * (stepOverhead (encBranchInput inp).length + R_solver inp))
      (fun inp => stepOverhead (encBranchInput inp).length + Q_solver inp) :=
  encBranchAcc_totalCount_inO.comp_linear <|
    (BooleanFold.encStreamAcc_acc_inO encBranchAcc).comp_linear <|
      (ComputableInOWithOutput.snd encNat (BooleanFold.encStreamAcc encBranchAcc)).comp_linear
        (streamBranches_computableInO csolver R_solver Q_solver hbound hR hQ)

/-- Polynomial-workspace preservation: whenever `Q_solver` is polynomially bounded in the encoded
input length, the total streaming workspace `stepOverhead |inp| + Q_solver inp` is also
polynomially bounded (independent of `2 ^ |S|`). -/
theorem polyBounded_branchWorkspace {Q_solver : BranchInput → ℕ}
    (hQ : PolyBounded (fun inp => (encBranchInput inp).length) Q_solver) :
    PolyBounded (fun inp => (encBranchInput inp).length)
      (fun inp => stepOverhead (encBranchInput inp).length + Q_solver inp) :=
  (PolyBounded.of_polynomiallyBounded _ polynomiallyBounded_stepOverhead).add hQ

end Cslib.GenericRAM.HeavyBranchFold
end
