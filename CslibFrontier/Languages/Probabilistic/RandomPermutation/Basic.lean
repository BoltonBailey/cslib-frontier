/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import CslibFrontier.Languages.Probabilistic.RandomOracle

/-!
# Bidirectional permutation queries, partial-bijection caches, and extension sets

Core definitions and combinatorial properties for bidirectional random permutation oracles over a
type `α`:

* **Query interface (`PermQuery`, `PermOracleSpec`, `evalPerm`, `liftForward`, `liftBoolProd`)**:
  bidirectional queries `.forward x` and `.inverse y`, conversion to and from `Bool × α`
  (`PermQuery.ofBoolProd`, `PermQuery.equivBoolProd`), orientation into `(input, output)` cache
  entries (`PermQuery.toCacheEntry`), and query-bound-preserving program liftings.
* **Partial-bijection caches (`Cache`, `invLookup`, `AgreesWith`, `IsPartialBijection`,
  `cachedAnswer`, `cacheStep`)**: association-list partial permutations, forward/inverse lookups,
  agreement and swap-extension lemmas, and a shared cache-lookup-and-branch step combinator.
* **Finite complements and extension sets (`unusedDomain`, `unusedRange`, `extPerms`,
  `freshAnswers`)**: cardinality lower bounds, nonemptiness on misses of partial bijections,
  collision-set cardinality (`card_notMem_freshAnswers_le`), and uniform fiber counting
  (`card_extPerms_eq_card_freshAnswers_mul`).

## Main definitions

* `Cslib.RandomPermutation.PermQuery`, `PermQuery.ofBoolProd`, `PermQuery.equivBoolProd`,
  `PermQuery.toCacheEntry`, `PermOracleSpec`, `evalPerm`, `liftForward`, `liftBoolProd`:
  bidirectional permutation queries, evaluation, and query liftings.
* `Cslib.RandomPermutation.Cache`, `invLookup`, `AgreesWith`, `IsPartialBijection`,
  `cachedAnswer`, `cacheStep`: partial-bijection caches and lookup-and-branch combinator.
* `Cslib.RandomPermutation.unusedDomain`, `unusedRange`, `extPerms`, `freshAnswers`: finite
  domain/range complements, fresh-answer sets, and permutation extension finsets.

## Main results

* `Cslib.RandomPermutation.isQueryBounded_liftForward`,
  `Cslib.RandomPermutation.isQueryBounded_liftBoolProd`: query-bound preservation for liftings.
* `Cslib.RandomPermutation.card_unusedDomain_ge`, `Cslib.RandomPermutation.card_unusedRange_ge`,
  `Cslib.RandomPermutation.freshAnswers_nil`, `Cslib.RandomPermutation.card_freshAnswers_ge`,
  `Cslib.RandomPermutation.card_notMem_freshAnswers_le`: fresh-answer empty-cache and cardinality
  bounds.
* `Cslib.RandomPermutation.IsPartialBijection.freshAnswers_nonempty`,
  `Cslib.RandomPermutation.IsPartialBijection.cons_toCacheEntry`: partial-bijection preservation.
* `Cslib.RandomPermutation.card_extPerms_eq_card_freshAnswers_mul`,
  `Cslib.RandomPermutation.card_extPerms_eq_card_unusedRange_mul`,
  `Cslib.RandomPermutation.card_extPerms_eq_card_unusedDomain_mul`: uniform fiber decomposition
  of `extPerms`.
-/

public section

namespace Cslib.RandomPermutation

open Probability OracleComp

/-! ### Bidirectional permutation query interface -/

/-- A bidirectional query to a permutation on `α`: either evaluate in the forward direction or
evaluate the inverse permutation. -/
inductive PermQuery (α : Type) where
  /-- Forward query `x ↦ π(x)`. -/
  | forward (x : α)
  /-- Inverse query `y ↦ π⁻¹(y)`. -/
  | inverse (y : α)
  deriving DecidableEq

/-- The oracle specification of a bidirectional permutation on `α`. -/
abbrev PermOracleSpec (α : Type) : OracleSpec (PermQuery α) :=
  fun _ => α

/-- Deterministically answer a bidirectional permutation query using `π : Equiv.Perm α`. -/
@[expose] def evalPerm {α : Type} (π : Equiv.Perm α) : PermQuery α → α
  | .forward x => π x
  | .inverse y => π.symm y

/-- Evaluating `evalPerm π` on a forward query `.forward x` applies `π` to `x`. -/
@[simp] theorem evalPerm_forward {α : Type} (π : Equiv.Perm α) (x : α) :
    evalPerm π (.forward x) = π x := rfl

/-- Evaluating `evalPerm π` on an inverse query `.inverse y` applies `π.symm` to `y`. -/
@[simp] theorem evalPerm_inverse {α : Type} (π : Equiv.Perm α) (y : α) :
    evalPerm π (.inverse y) = π.symm y := rfl

/-- Lift a forward-only oracle program into a bidirectional permutation oracle program. -/
@[expose] def liftForward {α β : Type} (program : OracleComp (fun _ : α => α) β) :
    OracleComp (PermOracleSpec α) β :=
  OracleComp.interpret (fun x => OracleComp.query (spec := PermOracleSpec α) (.forward x)) program

/-- Interpreting `liftForward program` against `evalPerm π` is interpreting `program` against
`π`. -/
theorem interpret_evalPerm_liftForward {α β : Type} (π : Equiv.Perm α)
    (program : OracleComp (fun _ : α => α) β) :
    OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) (liftForward program) =
      OracleComp.interpret (fun x => PMF.pure (π x)) program := by
  rw [liftForward, OracleComp.interpret_interpret]
  simp

/-- Lifting a forward-only program preserves query bounds. -/
theorem isQueryBounded_liftForward {α β : Type} {program : OracleComp (fun _ : α => α) β} {Q : ℕ}
    (hQ : IsQueryBounded program Q) : IsQueryBounded (liftForward program) Q :=
  hQ.interpret fun x => IsCostBounded.query (spec := PermOracleSpec α) (.forward x)

/-- Convert a boolean-tagged query `(false, x)` (forward) or `(true, y)` (inverse) into a
`PermQuery α`. -/
@[expose] def PermQuery.ofBoolProd {α : Type} : Bool × α → PermQuery α
  | (false, x) => .forward x
  | (true, y) => .inverse y

/-- Tag `false` converts `(false, x)` into the forward query `.forward x`. -/
@[simp] theorem PermQuery.ofBoolProd_false {α : Type} (x : α) :
    PermQuery.ofBoolProd (false, x) = .forward x := rfl

/-- Tag `true` converts `(true, y)` into the inverse query `.inverse y`. -/
@[simp] theorem PermQuery.ofBoolProd_true {α : Type} (y : α) :
    PermQuery.ofBoolProd (true, y) = .inverse y := rfl

/-- Bidirectional queries as channel-tagged points: `.forward x` is `(false, x)` and `.inverse y` is
`(true, y)`. The inverse is `PermQuery.ofBoolProd`. -/
@[expose] def PermQuery.equivBoolProd (α : Type) : PermQuery α ≃ Bool × α where
  toFun
    | .forward x => (false, x)
    | .inverse y => (true, y)
  invFun := PermQuery.ofBoolProd
  left_inv
    | .forward _ => rfl
    | .inverse _ => rfl
  right_inv
    | (false, _) => rfl
    | (true, _) => rfl

@[simp] theorem PermQuery.equivBoolProd_forward {α : Type} (x : α) :
    PermQuery.equivBoolProd α (.forward x) = (false, x) := rfl

@[simp] theorem PermQuery.equivBoolProd_inverse {α : Type} (y : α) :
    PermQuery.equivBoolProd α (.inverse y) = (true, y) := rfl

@[simp] theorem PermQuery.equivBoolProd_symm_apply {α : Type} (p : Bool × α) :
    (PermQuery.equivBoolProd α).symm p = PermQuery.ofBoolProd p := rfl

/-- Lift a `Bool × α` bidirectional oracle program into a `PermOracleSpec α` program. -/
@[expose] def liftBoolProd {α β : Type} (program : OracleComp (fun _ : Bool × α => α) β) :
    OracleComp (PermOracleSpec α) β :=
  OracleComp.interpret
    (fun q => OracleComp.query (spec := PermOracleSpec α) (PermQuery.ofBoolProd q)) program

/-- Lifting a `Bool × α` program preserves query bounds. -/
theorem isQueryBounded_liftBoolProd {α β : Type}
    {program : OracleComp (fun _ : Bool × α => α) β} {Q : ℕ}
    (hQ : IsQueryBounded program Q) : IsQueryBounded (liftBoolProd program) Q :=
  hQ.interpret fun q => IsCostBounded.query (spec := PermOracleSpec α) (PermQuery.ofBoolProd q)

/-- Orient a bidirectional query-answer pair `⟨q, a⟩` into an `(input, output)` cache entry:
`⟨.forward x, y⟩ ↦ (x, y)` and `⟨.inverse y, x⟩ ↦ (x, y)`. -/
@[expose] def PermQuery.toCacheEntry {α : Type} : (q : PermQuery α) × PermOracleSpec α q → α × α
  | ⟨.forward x, y⟩ => (x, y)
  | ⟨.inverse y, x⟩ => (x, y)

/-- A forward query-answer pair `⟨.forward x, y⟩` records the cache entry `(x, y)`. -/
@[simp] theorem PermQuery.toCacheEntry_forward {α : Type} (x y : α) :
    PermQuery.toCacheEntry ⟨.forward x, y⟩ = (x, y) := rfl

/-- An inverse query-answer pair `⟨.inverse y, x⟩` records the cache entry `(x, y)`. -/
@[simp] theorem PermQuery.toCacheEntry_inverse {α : Type} (y x : α) :
    PermQuery.toCacheEntry ⟨.inverse y, x⟩ = (x, y) := rfl

/-! ### Partial bijection cache and lookup lemmas -/

/-- A partial permutation table stored as a list of input-output pairs `(x, y)`. -/
abbrev Cache (α : Type) := List (α × α)

variable {α : Type} [DecidableEq α]

/-- Lookup the preimage `x` of `y` in `cache` by searching `(y, x)` in `cache.map Prod.swap`. -/
@[expose] def invLookup (cache : Cache α) (y : α) : Option α :=
  (cache.map Prod.swap).lookup y

/-- Inverse lookup in the empty cache returns `none`. -/
@[simp] theorem invLookup_nil (y : α) : invLookup ([] : Cache α) y = none := rfl

/-- Unfolding `invLookup` on a non-empty cache `e :: cache`. -/
theorem invLookup_cons (e : α × α) (cache : Cache α) (y : α) :
    invLookup (e :: cache) y =
      match y == e.2 with
      | true => some e.1
      | false => invLookup cache y := rfl

/-- If `cache.lookup x = some y`, then the pair `(x, y)` belongs to `cache`. -/
theorem mem_of_lookup_eq_some {cache : Cache α} {x y : α} (h : cache.lookup x = some y) :
    (x, y) ∈ cache := by
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- If `invLookup cache y = some x`, then the pair `(x, y)` belongs to `cache`. -/
theorem mem_of_invLookup_eq_some {cache : Cache α} {y x : α} (h : invLookup cache y = some x) :
    (x, y) ∈ cache := by
  simpa using mem_of_lookup_eq_some h

/-- Forward lookup of `x` in `cache` returns `none` iff no entry in `cache` has first component
`x`. -/
theorem lookup_eq_none_iff {cache : Cache α} {x : α} :
    cache.lookup x = none ↔ ∀ e ∈ cache, e.1 ≠ x := by
  simp only [List.lookup_eq_none_iff, bne_iff_ne, ne_comm]

/-- Inverse lookup of `y` in `cache` returns `none` iff no entry in `cache` has second component
`y`. -/
theorem invLookup_eq_none_iff {cache : Cache α} {y : α} :
    invLookup cache y = none ↔ ∀ e ∈ cache, e.2 ≠ y := by
  simp only [invLookup, List.lookup_eq_none_iff, bne_iff_ne, ne_comm, List.forall_mem_map,
    Prod.fst_swap]

/-- A permutation `π : Equiv.Perm α` agrees with `cache` if `π e.1 = e.2` for all `e ∈ cache`. -/
@[expose] def AgreesWith (cache : Cache α) (π : Equiv.Perm α) : Prop :=
  ∀ e ∈ cache, π e.1 = e.2

/-- Decidability of `AgreesWith cache π`. -/
instance decidableAgreesWith (cache : Cache α) (π : Equiv.Perm α) :
    Decidable (AgreesWith cache π) :=
  inferInstanceAs (Decidable (∀ e ∈ cache, π e.1 = e.2))

omit [DecidableEq α] in
/-- Every permutation agrees with the empty cache. -/
@[simp] theorem agreesWith_nil (π : Equiv.Perm α) : AgreesWith ([] : Cache α) π :=
  fun _ h => False.elim (List.not_mem_nil h)

omit [DecidableEq α] in
/-- A permutation `π` agrees with `e :: cache` iff `π e.1 = e.2` and `π` agrees with `cache`. -/
@[simp] theorem agreesWith_cons (e : α × α) (cache : Cache α) (π : Equiv.Perm α) :
    AgreesWith (e :: cache) π ↔ π e.1 = e.2 ∧ AgreesWith cache π :=
  List.forall_mem_cons

/-- If `π` agrees with `cache` and `cache.lookup x = some y`, then `π x = y`. -/
theorem AgreesWith.apply_of_lookup_eq_some {cache : Cache α} {π : Equiv.Perm α}
    (hπ : AgreesWith cache π) {x y : α} (h : cache.lookup x = some y) :
    π x = y :=
  hπ (x, y) (mem_of_lookup_eq_some h)

/-- If `π` agrees with `cache` and `invLookup cache y = some x`, then `π.symm y = x`. -/
theorem AgreesWith.symm_apply_of_invLookup_eq_some {cache : Cache α} {π : Equiv.Perm α}
    (hπ : AgreesWith cache π) {y x : α} (h : invLookup cache y = some x) :
    π.symm y = x :=
  π.symm_apply_eq.mpr (hπ (x, y) (mem_of_invLookup_eq_some h)).symm

/-- If `π` agrees with `cache` and `x` is not in the domain of `cache`, then `π x` is not in the
range of `cache`. -/
theorem AgreesWith.invLookup_apply_eq_none {cache : Cache α} {π : Equiv.Perm α}
    (hπ : AgreesWith cache π) {x : α} (hx : cache.lookup x = none) :
    invLookup cache (π x) = none :=
  invLookup_eq_none_iff.mpr fun e he heq =>
    lookup_eq_none_iff.mp hx e he (π.injective ((hπ e he).trans heq))

/-- If `π` agrees with `cache` and `y` is not in the range of `cache`, then `π.symm y` is not in
the domain of `cache`. -/
theorem AgreesWith.lookup_symm_apply_eq_none {cache : Cache α} {π : Equiv.Perm α}
    (hπ : AgreesWith cache π) {y : α} (hy : invLookup cache y = none) :
    cache.lookup (π.symm y) = none :=
  lookup_eq_none_iff.mpr fun e he heq =>
    invLookup_eq_none_iff.mp hy e he ((hπ e he).symm.trans (π.eq_symm_apply.mp heq))

/-- Post-composing a permutation agreeing with `cache` by `Equiv.swap (π x) y` extends agreement
to `(x, y) :: cache` when `x` and `y` are fresh. -/
theorem AgreesWith.trans_swap_of_lookup_eq_none {cache : Cache α} {π : Equiv.Perm α}
    (hπ : AgreesWith cache π) {x y : α} (hx : cache.lookup x = none)
    (hy : invLookup cache y = none) :
    AgreesWith ((x, y) :: cache) (π.trans (Equiv.swap (π x) y)) := by
  refine (agreesWith_cons _ _ _).mpr ⟨by simp, fun e he => ?_⟩
  have hne1 : e.2 ≠ π x := hπ e he ▸ fun h => lookup_eq_none_iff.mp hx e he (π.injective h)
  simp [hπ e he, Equiv.swap_apply_of_ne_of_ne hne1 (invLookup_eq_none_iff.mp hy e he)]

/-- Pre-composing a permutation agreeing with `cache` by `Equiv.swap (π.symm y) x` extends
agreement to `(x, y) :: cache` when `x` and `y` are fresh. -/
theorem AgreesWith.swap_trans_of_invLookup_eq_none {cache : Cache α} {π : Equiv.Perm α}
    (hπ : AgreesWith cache π) {x y : α} (hx : cache.lookup x = none)
    (hy : invLookup cache y = none) :
    AgreesWith ((x, y) :: cache) ((Equiv.swap (π.symm y) x).trans π) := by
  refine (agreesWith_cons _ _ _).mpr ⟨by simp, fun e he => ?_⟩
  have hne1 : e.1 ≠ π.symm y := fun h =>
    invLookup_eq_none_iff.mp hy e he ((hπ e he).symm.trans (π.eq_symm_apply.mp h))
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 (lookup_eq_none_iff.mp hx e he), hπ e he]

/-- A cache is a partial bijection when at least one permutation on `α` extends it. -/
@[expose] def IsPartialBijection (cache : Cache α) : Prop :=
  ∃ π : Equiv.Perm α, AgreesWith cache π

omit [DecidableEq α] in
/-- The empty cache is a partial bijection, witnessed by the identity permutation. -/
theorem isPartialBijection_nil : IsPartialBijection ([] : Cache α) :=
  ⟨1, agreesWith_nil 1⟩

/-- Extending a partial bijection `cache` with a fresh domain element `x` and fresh range element
`y` yields a partial bijection. -/
theorem IsPartialBijection.cons_of_lookup_eq_none {cache : Cache α}
    (h : IsPartialBijection cache) {x y : α} (hx : cache.lookup x = none)
    (hy : invLookup cache y = none) :
    IsPartialBijection ((x, y) :: cache) :=
  let ⟨π, hπ⟩ := h
  ⟨π.trans (Equiv.swap (π x) y), hπ.trans_swap_of_lookup_eq_none hx hy⟩

omit [DecidableEq α] in
/-- If `π` agrees with `cache` and the domain entries of `cache` are pairwise distinct, then the
range entries of `cache` are pairwise distinct. -/
theorem AgreesWith.pairwise_snd_of_pairwise_fst {cache : Cache α} {π : Equiv.Perm α}
    (hπ : AgreesWith cache π) (hp1 : cache.Pairwise (fun a b => a.1 ≠ b.1)) :
    cache.Pairwise (fun a b => a.2 ≠ b.2) :=
  hp1.imp_of_mem fun {_ _} ha hb hne h2 =>
    hne (π.injective ((hπ _ ha).trans (h2.trans (hπ _ hb).symm)))

/-! Most arguments below treat forward and inverse queries alike: a query either hits `cache`,
or misses it and records the cache entry `PermQuery.toCacheEntry ⟨q, a⟩` for its answer `a`. The
recorded answer `cachedAnswer`, the generic step `cacheStep`, and the facts about them below put
both directions in this form. -/

/-- The recorded answer to `q` in `cache`: its image for a forward query, its preimage for an
inverse query. -/
@[expose] def cachedAnswer (cache : Cache α) : PermQuery α → Option α
  | .forward x => cache.lookup x
  | .inverse y => invLookup cache y

/-- A recorded answer `a` to `q` is stored in `cache` as the entry
`PermQuery.toCacheEntry ⟨q, a⟩`. -/
theorem toCacheEntry_mem_of_cachedAnswer_eq_some {cache : Cache α} {q : PermQuery α} {a : α}
    (h : cachedAnswer cache q = some a) : PermQuery.toCacheEntry ⟨q, a⟩ ∈ cache := by
  cases q with
  | forward x => exact mem_of_lookup_eq_some h
  | inverse y => exact mem_of_invLookup_eq_some h

/-- A permutation that agrees with `cache` gives every query the answer recorded in `cache`. -/
theorem AgreesWith.evalPerm_eq_of_cachedAnswer_eq_some {cache : Cache α}
    {π : Equiv.Perm α} (hπ : AgreesWith cache π) {q : PermQuery α} {a : α}
    (h : cachedAnswer cache q = some a) : evalPerm π q = a := by
  cases q with
  | forward x => exact hπ.apply_of_lookup_eq_some h
  | inverse y => exact hπ.symm_apply_of_invLookup_eq_some h

omit [DecidableEq α] in
/-- `π` agrees with the entry recording the answer `a` to `q` iff `π` answers `q` with `a`. -/
theorem agreesWith_cons_toCacheEntry_iff {cache : Cache α} {π : Equiv.Perm α}
    {q : PermQuery α} {a : α} :
    AgreesWith (PermQuery.toCacheEntry ⟨q, a⟩ :: cache) π ↔
      evalPerm π q = a ∧ AgreesWith cache π := by
  cases q with
  | forward x => exact agreesWith_cons _ _ _
  | inverse y =>
    rw [agreesWith_cons]
    exact and_congr_left' (π.symm_apply_eq.trans eq_comm).symm

/-- Shared lookup-and-branch step for a bidirectional permutation cache in monad `m`: return
`(a, cache)` on a hit `cachedAnswer cache q = some a`, and otherwise run `onMiss cache q` to draw
an answer `a` and prepend `PermQuery.toCacheEntry ⟨q, a⟩` to `cache`. -/
@[expose] def cacheStep {m : Type → Type} [Monad m]
    (onMiss : Cache α → PermQuery α → m α) (q : PermQuery α) :
    StateT (Cache α) m α := fun cache =>
  match cachedAnswer cache q with
  | some a => pure (a, cache)
  | none => do
    let a ← onMiss cache q
    pure (a, PermQuery.toCacheEntry ⟨q, a⟩ :: cache)

/-- Shared lookup-and-branch step in `PMF` for a bidirectional permutation cache: return
`PMF.pure (a, cache)` on a hit `cachedAnswer cache q = some a`, and otherwise map `onMiss cache q`
to prepend `PermQuery.toCacheEntry ⟨q, a⟩` to `cache`. -/
@[expose] noncomputable def cacheStepPMF
    (onMiss : Cache α → PermQuery α → PMF α) (q : PermQuery α) :
    StateT (Cache α) PMF α := fun cache =>
  match cachedAnswer cache q with
  | some a => PMF.pure (a, cache)
  | none => (onMiss cache q).map fun a => (a, PermQuery.toCacheEntry ⟨q, a⟩ :: cache)

/-- On a cache hit `cachedAnswer cache q = some a`, `cacheStep` returns `(a, cache)` without
invoking `onMiss`. -/
theorem cacheStep_of_some {m : Type → Type} [Monad m]
    (onMiss : Cache α → PermQuery α → m α) {q : PermQuery α} {cache : Cache α} {a : α}
    (h : cachedAnswer cache q = some a) :
    cacheStep onMiss q cache = pure (a, cache) := by
  simp [cacheStep, h]

/-- On a cache miss `cachedAnswer cache q = none`, `cacheStep` invokes `onMiss cache q` and
prepends `PermQuery.toCacheEntry ⟨q, a⟩` to `cache`. -/
theorem cacheStep_of_none {m : Type → Type} [Monad m]
    (onMiss : Cache α → PermQuery α → m α) {q : PermQuery α} {cache : Cache α}
    (h : cachedAnswer cache q = none) :
    cacheStep onMiss q cache = (do
      let a ← onMiss cache q
      pure (a, PermQuery.toCacheEntry ⟨q, a⟩ :: cache)) := by
  simp [cacheStep, h]

/-- On a cache hit `cachedAnswer cache q = some a`, `cacheStepPMF` returns `PMF.pure (a, cache)`. -/
theorem cacheStepPMF_of_some (onMiss : Cache α → PermQuery α → PMF α)
    {q : PermQuery α} {cache : Cache α} {a : α} (h : cachedAnswer cache q = some a) :
    cacheStepPMF onMiss q cache = PMF.pure (a, cache) := by
  simp [cacheStepPMF, h]

/-- On a cache miss `cachedAnswer cache q = none`, `cacheStepPMF` maps `onMiss cache q` to prepend
`PermQuery.toCacheEntry ⟨q, a⟩` to `cache`. -/
theorem cacheStepPMF_of_none (onMiss : Cache α → PermQuery α → PMF α)
    {q : PermQuery α} {cache : Cache α} (h : cachedAnswer cache q = none) :
    cacheStepPMF onMiss q cache =
      (onMiss cache q).map fun a => (a, PermQuery.toCacheEntry ⟨q, a⟩ :: cache) := by
  simp [cacheStepPMF, h]

/-! ### Finite domain/range complements and extension finsets -/

section Finite

variable [Fintype α]

/-- Elements of `α` not yet present in the domain of `cache`. -/
@[expose] def unusedDomain (cache : Cache α) : Finset α :=
  Finset.univ.filter fun x => cache.lookup x = none

/-- Elements of `α` not yet present in the range of `cache`. -/
@[expose] def unusedRange (cache : Cache α) : Finset α :=
  Finset.univ.filter fun y => invLookup cache y = none

/-- Permutations `π : Equiv.Perm α` that agree with every entry in `cache`. -/
@[expose] def extPerms (cache : Cache α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun π => AgreesWith cache π

/-- An element `x` belongs to `unusedDomain cache` iff `cache.lookup x = none`. -/
@[simp] theorem mem_unusedDomain_iff {cache : Cache α} {x : α} :
    x ∈ unusedDomain cache ↔ cache.lookup x = none := by
  simp [unusedDomain]

/-- An element `y` belongs to `unusedRange cache` iff `invLookup cache y = none`. -/
@[simp] theorem mem_unusedRange_iff {cache : Cache α} {y : α} :
    y ∈ unusedRange cache ↔ invLookup cache y = none := by
  simp [unusedRange]

private lemma card_sdiff_map_ge {cache : Cache α} (proj : α × α → α) (s : Finset α)
    (hs : Finset.univ \ (cache.map proj).toFinset ⊆ s) :
    Fintype.card α - cache.length ≤ s.card := by
  calc Fintype.card α - cache.length
      ≤ Fintype.card α - (cache.map proj).toFinset.card := by
        have h1 : (cache.map proj).toFinset.card ≤ cache.length := by
          simpa using (cache.map proj).toFinset_card_le
        omega
    _ = (Finset.univ \ (cache.map proj).toFinset).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    _ ≤ s.card := Finset.card_le_card hs

/-- The number of unused domain elements is at least `|α| - cache.length`. -/
theorem card_unusedDomain_ge (cache : Cache α) :
    Fintype.card α - cache.length ≤ (unusedDomain cache).card := by
  refine card_sdiff_map_ge Prod.fst (unusedDomain cache) fun x hx => ?_
  rw [Finset.mem_sdiff, List.mem_toFinset] at hx
  rw [mem_unusedDomain_iff]
  by_contra hne
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
  exact hx.2 (List.mem_map.mpr ⟨(x, y), mem_of_lookup_eq_some hy, rfl⟩)

/-- The number of unused range elements is at least `|α| - cache.length`. -/
theorem card_unusedRange_ge (cache : Cache α) :
    Fintype.card α - cache.length ≤ (unusedRange cache).card := by
  refine card_sdiff_map_ge Prod.snd (unusedRange cache) fun y hy => ?_
  rw [Finset.mem_sdiff, List.mem_toFinset] at hy
  rw [mem_unusedRange_iff]
  by_contra hne
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
  exact hy.2 (List.mem_map.mpr ⟨(x, y), mem_of_invLookup_eq_some hx, rfl⟩)

/-- A permutation `π` belongs to `extPerms cache` iff `AgreesWith cache π`. -/
@[simp] theorem mem_extPerms_iff {cache : Cache α} {π : Equiv.Perm α} :
    π ∈ extPerms cache ↔ AgreesWith cache π := by
  simp [extPerms]

/-- Every permutation extends the empty cache. -/
@[simp] theorem extPerms_nil : extPerms ([] : Cache α) = Finset.univ := by
  ext π
  simp

/-- The extension finset `extPerms cache` is nonempty iff `cache` is a partial bijection. -/
theorem extPerms_nonempty_iff {cache : Cache α} :
    (extPerms cache).Nonempty ↔ IsPartialBijection cache := by
  simp [Finset.Nonempty, IsPartialBijection]

/-- When `cache` is a partial bijection and `x` is outside its domain, `unusedRange cache` is
nonempty. -/
theorem IsPartialBijection.unusedRange_nonempty {cache : Cache α}
    (h : IsPartialBijection cache) {x : α} (hx : cache.lookup x = none) :
    (unusedRange cache).Nonempty := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π x, mem_unusedRange_iff.mpr (hπ.invLookup_apply_eq_none hx)⟩

/-- When `cache` is a partial bijection and `y` is outside its range, `unusedDomain cache` is
nonempty. -/
theorem IsPartialBijection.unusedDomain_nonempty {cache : Cache α}
    (h : IsPartialBijection cache) {y : α} (hy : invLookup cache y = none) :
    (unusedDomain cache).Nonempty := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π.symm y, mem_unusedDomain_iff.mpr (hπ.lookup_symm_apply_eq_none hy)⟩

/-- Post-composing with `Equiv.swap y₁ y₂` bijects extensions of `(x, y₁) :: cache` onto
extensions of `(x, y₂) :: cache` whenever `y₁, y₂ ∈ unusedRange cache`. -/
private theorem card_extPerms_cons_eq_of_unusedRange {cache : Cache α} (x : α)
    {y₁ y₂ : α} (hy₁ : y₁ ∈ unusedRange cache) (hy₂ : y₂ ∈ unusedRange cache) :
    (extPerms ((x, y₁) :: cache)).card = (extPerms ((x, y₂) :: cache)).card := by
  refine Finset.card_equiv (Equiv.mulLeft (Equiv.swap y₁ y₂)) fun π => ?_
  have hfix (e : α × α) (he : e ∈ cache) : Equiv.swap y₁ y₂ e.2 = e.2 :=
    Equiv.swap_apply_of_ne_of_ne (invLookup_eq_none_iff.mp (mem_unusedRange_iff.mp hy₁) e he)
      (invLookup_eq_none_iff.mp (mem_unusedRange_iff.mp hy₂) e he)
  simp only [mem_extPerms_iff, agreesWith_cons, Equiv.coe_mulLeft, Equiv.Perm.mul_apply,
    Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  exact and_congr_right' (forall₂_congr fun e he => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff, hfix e he])

/-- Pre-composing with `Equiv.swap x₁ x₂` bijects extensions of `(x₁, y) :: cache` onto
extensions of `(x₂, y) :: cache` whenever `x₁, x₂ ∈ unusedDomain cache`. -/
private theorem card_extPerms_cons_eq_of_unusedDomain {cache : Cache α} (y : α)
    {x₁ x₂ : α} (hx₁ : x₁ ∈ unusedDomain cache) (hx₂ : x₂ ∈ unusedDomain cache) :
    (extPerms ((x₁, y) :: cache)).card = (extPerms ((x₂, y) :: cache)).card := by
  refine Finset.card_equiv (Equiv.mulRight (Equiv.swap x₁ x₂)) fun π => ?_
  have hfix (e : α × α) (he : e ∈ cache) : Equiv.swap x₁ x₂ e.1 = e.1 :=
    Equiv.swap_apply_of_ne_of_ne (lookup_eq_none_iff.mp (mem_unusedDomain_iff.mp hx₁) e he)
      (lookup_eq_none_iff.mp (mem_unusedDomain_iff.mp hx₂) e he)
  simp only [mem_extPerms_iff, agreesWith_cons, Equiv.coe_mulRight, Equiv.Perm.mul_apply,
    Equiv.swap_apply_right]
  exact and_congr_right' (forall₂_congr fun e he => by rw [Equiv.Perm.mul_apply, hfix e he])

/-- The answers still available to a query that misses `cache`: `unusedRange cache` for a forward
query and `unusedDomain cache` for an inverse query. -/
@[expose] def freshAnswers (cache : Cache α) : PermQuery α → Finset α
  | .forward _ => unusedRange cache
  | .inverse _ => unusedDomain cache

/-- Every element of `α` is a fresh answer for any query against the empty cache. -/
@[simp]
theorem freshAnswers_nil (q : PermQuery α) :
    freshAnswers ([] : Cache α) q = Finset.univ := by
  cases q <;> ext a <;> simp [freshAnswers]

/-- The number of fresh answers for any query is at least `|α| - cache.length`. -/
theorem card_freshAnswers_ge (cache : Cache α) (q : PermQuery α) :
    Fintype.card α - cache.length ≤ (freshAnswers cache q).card := by
  cases q with
  | forward _ => exact card_unusedRange_ge cache
  | inverse _ => exact card_unusedDomain_ge cache

/-- A permutation agreeing with `cache` answers any missed query with an element of
`freshAnswers cache q`. -/
theorem AgreesWith.evalPerm_mem_freshAnswers {cache : Cache α} {π : Equiv.Perm α}
    (hπ : AgreesWith cache π) {q : PermQuery α} (hq : cachedAnswer cache q = none) :
    evalPerm π q ∈ freshAnswers cache q := by
  cases q with
  | forward x => exact mem_unusedRange_iff.mpr (hπ.invLookup_apply_eq_none hq)
  | inverse y => exact mem_unusedDomain_iff.mpr (hπ.lookup_symm_apply_eq_none hq)

/-- A query that misses a partial bijection still has a fresh answer available. -/
theorem IsPartialBijection.freshAnswers_nonempty {cache : Cache α}
    (h : IsPartialBijection cache) {q : PermQuery α} (hq : cachedAnswer cache q = none) :
    (freshAnswers cache q).Nonempty :=
  let ⟨_, hπ⟩ := h
  ⟨_, hπ.evalPerm_mem_freshAnswers hq⟩

/-- Recording a fresh answer `a` to a query `q` that misses `cache` adds an entry whose input and
output are both new to `cache`. -/
theorem lookup_and_invLookup_toCacheEntry_eq_none {cache : Cache α} {q : PermQuery α}
    (hq : cachedAnswer cache q = none) {a : α} (ha : a ∈ freshAnswers cache q) :
    cache.lookup (PermQuery.toCacheEntry ⟨q, a⟩).1 = none ∧
      invLookup cache (PermQuery.toCacheEntry ⟨q, a⟩).2 = none := by
  cases q with
  | forward x => exact ⟨hq, mem_unusedRange_iff.mp ha⟩
  | inverse y => exact ⟨mem_unusedDomain_iff.mp ha, hq⟩

/-- Recording a fresh answer to a query that misses a partial bijection keeps it a partial
bijection. -/
theorem IsPartialBijection.cons_toCacheEntry {cache : Cache α}
    (h : IsPartialBijection cache) {q : PermQuery α} (hq : cachedAnswer cache q = none) {a : α}
    (ha : a ∈ freshAnswers cache q) :
    IsPartialBijection (PermQuery.toCacheEntry ⟨q, a⟩ :: cache) :=
  h.cons_of_lookup_eq_none (lookup_and_invLookup_toCacheEntry_eq_none hq ha).1
    (lookup_and_invLookup_toCacheEntry_eq_none hq ha).2

/-- At most `cache.length` elements of `α` lie outside `freshAnswers cache q`. -/
theorem card_notMem_freshAnswers_le (cache : Cache α) (q : PermQuery α) :
    (Finset.univ.filter fun a : α => a ∉ freshAnswers cache q).card ≤ cache.length := by
  cases q with
  | forward x =>
    simpa [freshAnswers, invLookup, Option.ne_none_iff_isSome] using
      RandomOracle.card_filter_lookup_isSome_le (cache.map Prod.swap)
  | inverse y =>
    simpa [freshAnswers, Option.ne_none_iff_isSome] using
      RandomOracle.card_filter_lookup_isSome_le cache

/-- Partitioning `extPerms cache` by the answer `evalPerm π q` to a query `q` that misses `cache`
shows that all fibers over `freshAnswers cache q` have equal size. -/
theorem card_extPerms_eq_card_freshAnswers_mul {cache : Cache α} {q : PermQuery α}
    (hq : cachedAnswer cache q = none) {a : α} (ha : a ∈ freshAnswers cache q) :
    (extPerms cache).card =
      (freshAnswers cache q).card * (extPerms (PermQuery.toCacheEntry ⟨q, a⟩ :: cache)).card := by
  have hmaps : ∀ π ∈ extPerms cache, evalPerm π q ∈ freshAnswers cache q := fun π hπ =>
    (mem_extPerms_iff.mp hπ).evalPerm_mem_freshAnswers hq
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber (a' : α) (ha' : a' ∈ freshAnswers cache q) :
      {π ∈ extPerms cache | evalPerm π q = a'}.card =
        (extPerms (PermQuery.toCacheEntry ⟨q, a⟩ :: cache)).card := by
    have hset : {π ∈ extPerms cache | evalPerm π q = a'} =
        extPerms (PermQuery.toCacheEntry ⟨q, a'⟩ :: cache) := by
      ext π
      simp only [Finset.mem_filter, mem_extPerms_iff, agreesWith_cons_toCacheEntry_iff, and_comm]
    rw [hset]
    cases q with
    | forward x => exact card_extPerms_cons_eq_of_unusedRange x ha' ha
    | inverse y => exact card_extPerms_cons_eq_of_unusedDomain y ha' ha
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- Partitioning `extPerms cache` by the image `π x` of a fresh input `x` shows that all fibers over
`unusedRange cache` have equal size. -/
theorem card_extPerms_eq_card_unusedRange_mul {cache : Cache α} {x y : α}
    (hx : cache.lookup x = none) (hy : y ∈ unusedRange cache) :
    (extPerms cache).card = (unusedRange cache).card * (extPerms ((x, y) :: cache)).card :=
  card_extPerms_eq_card_freshAnswers_mul (q := .forward x) hx hy

/-- Partitioning `extPerms cache` by the preimage `π.symm y` of a fresh output `y` shows that all
fibers over `unusedDomain cache` have equal size. -/
theorem card_extPerms_eq_card_unusedDomain_mul {cache : Cache α} {x y : α}
    (hx : x ∈ unusedDomain cache) (hy : invLookup cache y = none) :
    (extPerms cache).card = (unusedDomain cache).card * (extPerms ((x, y) :: cache)).card :=
  card_extPerms_eq_card_freshAnswers_mul (q := .inverse y) hy hx

end Finite

end Cslib.RandomPermutation
