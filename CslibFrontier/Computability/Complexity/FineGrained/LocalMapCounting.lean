/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.CountingCSP
public import CslibFrontier.Computability.Complexity.Problems.SAT.Declared
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Preimage counting and self-reduction for constant-locality Boolean maps

In [OpenAI2026ETH] (`7ef5c0cc`, Appendix C.2, p. 52):

> **C.2. Inverting Boolean maps with constant output locality.** Fix a constant $d$. Consider a
> Boolean map $G : \{0, 1\}^n \to \{0, 1\}^m$ whose $i$th output bit has the form
> $$G(\vec{x})_i = g_i(\vec{x}|_{S_i}), \qquad S_i \subseteq [n], \qquad |S_i| \leqslant d.$$
> The input description of $G$ lists the sets $S_i$ and the truth tables of the Boolean functions
> $g_i$. Thus each output inspects only constantly many input bits, although the sets $S_i$ may
> overlap arbitrarily. Given a target $\vec{b} \in \{0, 1\}^m$, inversion asks for any $\vec{x}$
> with $G(\vec{x}) = \vec{b}$.
>
> **Corollary C.2.** For every fixed $d$ and $n \geqslant 20$, the number $|G^{-1}(\vec{b})|$ can be
> computed exactly, and a preimage can be found whenever one exists, in deterministic time
> $$(n + m)^{O_d(1)} 2^{O_d(\rho(n))}$$
> and space $(n + m)^{O_d(1)}$.

## Notation mapping and deliberate differences from the source

* Locality bound $d \mapsto k$.
* Scope $S_i \mapsto$ `LocalOutput.scope`: an ordered `List ℕ` of variable indices `< n` of length
  at most `k` in which repeated variable indices are allowed (whereas the source's $S_i \subseteq
  [n]$ is a subset).
* Truth table of $g_i \mapsto$ `LocalOutput.accepts`: the explicit list of accepted local bit
  patterns on `scope`.
* Subexponential exponent $\rho(n) \mapsto$ `interpolationScale n`, which on `main` is
  $n (\log \log (n + 16))^2 / \sqrt{\log (n + 16)}$ (the paper's $\rho(n)$ shifted by $16$).
  Because Corollary C.2 states its time bound with $2^{O_d(\rho(n))}$, the Lean bound matches
  Corollary C.2's stated bound directly; only the sharper Theorem 1.1 / Appendix D exponent used
  inside Corollary C.2's proof is out of scope here.
* Polynomial overhead $(n + m)^{O_d(1)} \mapsto (L + 1)^e$, where $L =
  (\mathrm{encLocalMapQuery}\,(G, b)).\mathrm{length}$ is the framed binary encoding length of the
  query. Since $n$ is encoded in unary and each of the $m$ output coordinates is framed, $L \ge n$
  and $L \ge m$ (while redundant or wrong-length patterns in $G$ can make $L$ larger than
  $\mathrm{poly}(n + m)$).
* The threshold $n \geqslant 20$ is absorbed into the multiplicative and additive constants of the
  machine bounds, so the Lean theorems hold for all $n : \mathbb{N}$.
* Decision (`decidableInSubexpTime_localMapHasPreimage`) is proved as an extra corollary not stated
  in Corollary C.2.

## Main definitions

* `Cslib.Complexity.LocalOutput`, `Cslib.Complexity.LocalMap`: explicit representations of local
  output coordinates and constant-locality Boolean maps $\{0, 1\}^n \to \{0, 1\}^m$.
* `Cslib.Complexity.LocalMap.eval`, `Cslib.Complexity.LocalMap.evalBits`: evaluation of a local map
  on variable assignments $\mathbb{N} \to \mathrm{Bool}$ and on $n$-bit strings `List Bool`.
* `Cslib.Complexity.LocalMap.preimageCount`: the number of preimages of a target output in
  $\{0, 1\}^n$.
* `Cslib.Complexity.LocalMap.cspSem`, `Cslib.Complexity.LocalMap.toCSP`,
  `Cslib.Complexity.LocalMap.toDeclaredCNF`, `Cslib.Complexity.LocalMap.toKSAT`: compilation of a
  local map preimage equation $G(x) = b$ into a Boolean `CSP` and a declared-variable `CNF`.
* `Cslib.Complexity.LocalMapHasPreimage`: the decision problem of local map inversion.
* `Cslib.Complexity.LocalMap.findPreimage`: variable-by-variable self-reduction using a declared
  CNF counter.

## Main results

* `Cslib.Complexity.LocalMap.eval_toCSP`,
  `Cslib.Complexity.LocalMap.preimageCount_eq_modelCountOn_toCSP`,
  `Cslib.Complexity.LocalMap.modelCountOn_toDeclaredCNF`: satisfying assignments of `G.toCSP target`
  and `LocalMap.toDeclaredCNF k (G, target)` on `Finset.range G.numVars` match preimages of `target`
  under `G`.
* `Cslib.Complexity.CountingNativeEndpoint.exists_localMapPreimageCounter`: exact subexponential
  preimage counting in polynomial space for every fixed locality `k`.
* `Cslib.Complexity.CountingNativeEndpoint.decidableInSubexpTime_localMapHasPreimage`:
  subexponential-time preimage existence for every fixed locality `k`.
* `Cslib.Complexity.CountingNativeEndpoint.exists_localMapPreimageFinder`: subexponential
  preimage finding in polynomial space via self-reduction for every fixed locality `k`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix C.2, Corollary C.2,
  p. 52 (via Section 6.4, Proposition 6.4, pp. 43–44).
* [O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*][Goldreich2001]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Logic.PL.CNF Turing.MultiTapeTM SubexponentialSAT

/-! ## Local outputs and constant-locality Boolean maps -/

/-- A single output coordinate of a local Boolean map: an ordered list `scope` of input variable
indices and the list `accepts` of local bit patterns on `scope` for which the output bit is
`true`. -/
structure LocalOutput where
  /-- Input variable indices inspected by this output coordinate. -/
  scope : List ℕ
  /-- Local bit patterns on `scope` for which the output bit is `true`. -/
  accepts : List (List Bool)
  deriving DecidableEq, Repr

/-- Framed encoding of a single local output coordinate (`scope`, then `accepts`); encoded words
match `encProd (encList encNat) (encList (encList encBool))`. -/
enc_structure encLocalOutput : LocalOutput where
  scope : (encList encNat),
  accepts : (encList (encList encBool))

/-- A Boolean map $G : \{0, 1\}^n \to \{0, 1\}^m$ represented by its number of declared input
variables `numVars = n` and its list of `m` local output coordinates `outputs`. -/
structure LocalMap where
  /-- Number of declared input variables $n$ of $G : \{0, 1\}^n \to \{0, 1\}^m$. -/
  numVars : ℕ
  /-- List of local output coordinates of $G$. -/
  outputs : List LocalOutput
  deriving DecidableEq, Repr

/-- Framed encoding of a local map, with the declared variable count `numVars` in unary and
`outputs` in a framed list; encoded words match `encProd encUnary (encList encLocalOutput)`. -/
enc_structure encLocalMap : LocalMap where
  numVars : encUnary,
  outputs : (encList encLocalOutput)

/-- Framed encoding of a local map inversion / preimage query `(G, target)`. -/
abbrev encLocalMapQuery : LocalMap × List Bool ↪ List Bool :=
  encProd encLocalMap encBits

namespace LocalOutput

/-- Evaluate a local output coordinate on a local bit pattern `α`. -/
def evalLocal (c : LocalOutput) (α : List Bool) : Bool :=
  c.accepts.contains α

/-- Evaluate a local output coordinate under a global variable assignment `σ : ℕ → Bool`. -/
def eval (c : LocalOutput) (σ : ℕ → Bool) : Bool :=
  c.evalLocal (c.scope.map σ)

/-- Construct a `LocalOutput` on `scope` from any Boolean predicate `f : List Bool → Bool` by
tabulating the accepted patterns in `BitString.enumList scope.length`. -/
def ofFn (scope : List ℕ) (f : List Bool → Bool) : LocalOutput :=
  ⟨scope, (BitString.enumList scope.length).filter f⟩

/-- Evaluating `ofFn scope f` under `σ` agrees with `f (scope.map σ)`. -/
@[simp]
theorem eval_ofFn (scope : List ℕ) (f : List Bool → Bool) (σ : ℕ → Bool) :
    (ofFn scope f).eval σ = f (scope.map σ) := by
  unfold ofFn eval evalLocal
  dsimp only
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, BitString.mem_enumList]
  exact ⟨And.right, fun hf => ⟨List.length_map σ, hf⟩⟩

/-- Validity of a local output coordinate for locality `k` and `N` declared input variables:
its scope has length at most `k` and every variable index lies in `< N`. -/
def Valid (k N : ℕ) (c : LocalOutput) : Bool :=
  decide (c.scope.length ≤ k) && c.scope.all (fun v => decide (v < N))

/-- Characterization of `LocalOutput.Valid k N c = true`. -/
theorem valid_eq_true_iff {k N : ℕ} {c : LocalOutput} :
    c.Valid k N = true ↔ c.scope.length ≤ k ∧ ∀ v ∈ c.scope, v < N := by
  simp [Valid]

end LocalOutput

namespace LocalMap

/-- Framed encoding of a CSP relation `(accepts, targetBit)` for local map inversion. -/
abbrev encCSPRel : (List (List Bool) × Bool) ↪ List Bool :=
  encProd (encList (encList encBool)) encBool

/-- Number of output bits $m$ of $G : \{0, 1\}^n \to \{0, 1\}^m$. -/
def numOutputs (G : LocalMap) : ℕ := G.outputs.length

/-- Evaluate a local map under an assignment `σ : ℕ → Bool`. -/
def eval (G : LocalMap) (σ : ℕ → Bool) : List Bool :=
  G.outputs.map fun c => c.eval σ

/-- The output list of `G.eval σ` has length `G.numOutputs`. -/
@[simp]
theorem length_eval (G : LocalMap) (σ : ℕ → Bool) :
    (G.eval σ).length = G.numOutputs := by
  simp [eval, numOutputs]

/-- Evaluate a local map on a bitstring `x : List Bool` (reading `false` past `x.length`). -/
def evalBits (G : LocalMap) (x : List Bool) : List Bool :=
  G.eval (fun v => x.getD v false)

/-- The output list of `G.evalBits x` has length `G.numOutputs`. -/
@[simp]
theorem length_evalBits (G : LocalMap) (x : List Bool) :
    (G.evalBits x).length = G.numOutputs :=
  G.length_eval _

/-- Validity of a local map for locality bound `k`: every output coordinate has scope length `≤ k`
and only inspects input variables `< G.numVars`. -/
def Valid (k : ℕ) (G : LocalMap) : Bool :=
  G.outputs.all (LocalOutput.Valid k G.numVars)

/-- Characterization of `LocalMap.Valid k G = true`. -/
theorem valid_eq_true_iff {k : ℕ} {G : LocalMap} :
    G.Valid k = true ↔ ∀ c ∈ G.outputs, c.scope.length ≤ k ∧ ∀ v ∈ c.scope, v < G.numVars := by
  simp [Valid, LocalOutput.valid_eq_true_iff]

/-- Evaluation of a valid local map depends only on variable values below `G.numVars`. -/
theorem eval_congr {k : ℕ} {G : LocalMap} (hG : G.Valid k = true) {σ τ : ℕ → Bool}
    (h : ∀ v < G.numVars, σ v = τ v) : G.eval σ = G.eval τ := by
  rw [valid_eq_true_iff] at hG
  simp only [eval, List.map_inj_left]
  intro c hc
  simp only [LocalOutput.eval]
  congr 1
  exact List.map_congr_left fun v hv => h v ((hG c hc).2 v hv)

/-- The number of preimages of `target` under `G` in $\{0, 1\}^{G.\mathrm{numVars}}$. -/
def preimageCount (G : LocalMap) (target : List Bool) : ℕ :=
  (Finset.univ.filter fun σ : Finset.range G.numVars → Bool =>
    G.eval (fun v => if h : v ∈ Finset.range G.numVars then σ ⟨v, h⟩ else false) = target).card

/-- `preimageCount` is the cardinality of preimages in `Fin G.numVars → Bool`. -/
theorem preimageCount_eq_card_fin (G : LocalMap) (target : List Bool) :
    G.preimageCount target =
      (Finset.univ.filter fun σ : Fin G.numVars → Bool =>
        G.eval (fun v => if h : v < G.numVars then σ ⟨v, h⟩ else false) = target).card := by
  refine Finset.card_bij
    (fun σ _ v => σ ⟨v.val, Finset.mem_range.mpr v.isLt⟩)
    (fun σ hσ => by simpa [Finset.mem_range] using hσ)
    (fun σ₁ _ σ₂ _ h => funext fun ⟨v, hv⟩ => congrFun h ⟨v, Finset.mem_range.mp hv⟩)
    (fun τ hτ => ⟨fun v => τ ⟨v.val, Finset.mem_range.mp v.property⟩,
      by simpa [Finset.mem_range] using hτ, funext fun ⟨_, _⟩ => rfl⟩)

/-- When `target.length ≠ G.numOutputs`, `G.preimageCount target = 0`. -/
theorem preimageCount_eq_zero_of_length_ne {G : LocalMap} {target : List Bool}
    (hne : target.length ≠ G.numOutputs) : G.preimageCount target = 0 := by
  rw [preimageCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ heq => hne (heq ▸ G.length_eval _)

/-- CSP relation semantics for local map preimage constraints `(accepts, targetBit)`. -/
def cspSem (rel : List (List Bool) × Bool) (w : List Bool) : Bool :=
  rel.1.contains w == rel.2

/-- Express the local map preimage equation `G(x) = target` as a Boolean CSP over relation
alphabet `List (List Bool) × Bool`, emitting one constraint `⟨(c.accepts, target_i), c.scope⟩` per
output coordinate. -/
def toCSP (G : LocalMap) (target : List Bool) : CSP (List (List Bool) × Bool) ℕ :=
  (G.outputs.zip target).map fun p => ⟨(p.1.accepts, p.2), p.1.scope⟩

private theorem eval_map_zip_toCSP (cs : List LocalOutput) (bs : List Bool)
    (hlen : bs.length = cs.length) (σ : ℕ → Bool) :
    CSP.eval cspSem σ ((cs.zip bs).map fun p => ⟨(p.1.accepts, p.2), p.1.scope⟩) =
      decide (cs.map (fun c => c.eval σ) = bs) := by
  induction cs generalizing bs with
  | nil => exact List.eq_nil_of_length_eq_zero hlen ▸ rfl
  | cons c cs ih =>
    rcases bs with _ | ⟨b, bs⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      change (Constraint.eval cspSem σ ⟨(c.accepts, b), c.scope⟩ &&
          CSP.eval cspSem σ ((cs.zip bs).map fun p => ⟨(p.1.accepts, p.2), p.1.scope⟩)) =
        decide (c.eval σ :: cs.map (fun c => c.eval σ) = b :: bs)
      rw [ih bs hlen]
      change ((c.eval σ == b) && decide (cs.map (fun c => c.eval σ) = bs)) =
        decide (c.eval σ :: cs.map (fun c => c.eval σ) = b :: bs)
      by_cases h1 : c.eval σ = b <;> by_cases h2 : cs.map (fun c => c.eval σ) = bs <;>
        simp [h1, h2]

/-- When `target.length = G.numOutputs`, `(G.toCSP target).eval cspSem σ` holds if and only if
`G.eval σ = target`. -/
theorem eval_toCSP {G : LocalMap} {target : List Bool} (hlen : target.length = G.numOutputs)
    (σ : ℕ → Bool) :
    (G.toCSP target).eval cspSem σ = decide (G.eval σ = target) :=
  eval_map_zip_toCSP G.outputs target hlen σ

/-- When `target.length = G.numOutputs`, `G.evalBits x = target` holds if and only if the
assignment `fun v => x.getD v false` satisfies `G.toCSP target`. -/
theorem evalBits_eq_iff_eval_toCSP {G : LocalMap} {target : List Bool}
    (hlen : target.length = G.numOutputs) (x : List Bool) :
    G.evalBits x = target ↔
      (G.toCSP target).eval cspSem (fun v => x.getD v false) = true := by
  rw [eval_toCSP hlen, decide_eq_true_eq, evalBits]

/-- **Exact-multiplicity CSP preimage preservation:** When `target.length = G.numOutputs`,
`G.preimageCount target` equals the declared-variable CSP model count of `G.toCSP target` on
`Finset.range G.numVars`. -/
theorem preimageCount_eq_modelCountOn_toCSP {G : LocalMap} {target : List Bool}
    (hlen : target.length = G.numOutputs) :
    G.preimageCount target =
      (G.toCSP target).modelCountOn cspSem (Finset.range G.numVars) := by
  simp only [preimageCount, CSP.modelCountOn, eval_toCSP hlen, decide_eq_true_eq]
  rfl

/-- For any `k`-valid local map `G`, `G.toCSP target` satisfies
`CSP.validDeclaredCSP k G.numVars`. -/
theorem validDeclaredCSP_toCSP {k : ℕ} {G : LocalMap} (hG : G.Valid k = true)
    (target : List Bool) :
    CSP.validDeclaredCSP k G.numVars (G.toCSP target) = true := by
  rw [valid_eq_true_iff] at hG
  rw [CSP.validDeclaredCSP_eq_true_iff]
  refine ⟨fun c hc => ?_, fun v hv => ?_⟩
  · obtain ⟨⟨out, _⟩, hmem, rfl⟩ := List.mem_map.mp hc
    exact (hG out (List.of_mem_zip hmem).1).1
  · simp only [CSP.vars, toCSP, List.mem_toFinset, List.mem_flatMap, List.mem_map] at hv
    rcases hv with ⟨_, ⟨⟨out, _⟩, hmem, rfl⟩, hv_in⟩
    exact Finset.mem_range.mpr ((hG out (List.of_mem_zip hmem).1).2 v hv_in)

/-- A valid `k`-local map has a positive preimage count for `target` if and only if there exists
an `n`-bit input `x : List Bool` with `x.length = G.numVars` and `G.evalBits x = target`. -/
theorem preimageCount_pos_iff {k : ℕ} {G : LocalMap} (hG : G.Valid k = true)
    (target : List Bool) :
    0 < G.preimageCount target ↔
      ∃ x : List Bool, x.length = G.numVars ∧ G.evalBits x = target := by
  rw [preimageCount, Finset.card_pos, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨σ, -, hσ⟩
    let ext (v : ℕ) : Bool := if h : v ∈ Finset.range G.numVars then σ ⟨v, h⟩ else false
    refine ⟨(List.range G.numVars).map ext, by simp, ?_⟩
    rw [evalBits, ← hσ]
    refine eval_congr hG fun v hv => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv,
      Option.map_some, Option.getD_some]
    rfl
  · rintro ⟨x, hxlen, hx⟩
    refine ⟨fun v => x.getD v.val false, Finset.mem_univ _, ?_⟩
    rw [← hx, evalBits]
    exact eval_congr hG fun v hv => by simp [Finset.mem_range.mpr hv]

end LocalMap

/-! ## Polynomial-time computability of local map operations -/

section PolyTime

open ComputableInPolyTime CSP

/-- `LocalOutput.evalLocal` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_localOutput_evalLocal :
    ComputableInPolyTime (fun p : LocalOutput × List Bool => p.1.evalLocal p.2)
      (encProd encLocalOutput (encList encBool)) encBool := by
  simp only [LocalOutput.evalLocal, List.contains_eq_any_beq]
  polytime

/-- `LocalMap.cspSem` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_cspSem :
    ComputableInPolyTime (fun p : (List (List Bool) × Bool) × List Bool =>
      LocalMap.cspSem p.1 p.2)
      (encProd LocalMap.encCSPRel encBits) encBool := by
  simp only [LocalMap.cspSem, List.contains_eq_any_beq]
  polytime

/-- `LocalOutput.Valid k` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_localOutput_valid (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × LocalOutput => p.2.Valid k p.1)
      (encProd encUnary encLocalOutput) encBool := by
  polytime [LocalOutput.Valid]

/-- `LocalMap.Valid k` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_localMap_valid (k : ℕ) :
    ComputableInPolyTime (LocalMap.Valid k) encLocalMap encBool := by
  polytime [LocalMap.Valid]

/-- `LocalMap.toCSP` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_localMap_toCSP :
    ComputableInPolyTime (fun q : LocalMap × List Bool => q.1.toCSP q.2)
      encLocalMapQuery (encCSP LocalMap.encCSPRel encNat) := by
  have : ComputableInPolyTime (fun q : LocalMap × List Bool => q.1.outputs.zip q.2)
      encLocalMapQuery (encList (encProd encLocalOutput encBool)) :=
    (zip encLocalOutput encBool).comp
      (ComputableInPolyTime.prod (by polytime) (bitsToList.comp (by polytime)))
  polytime [LocalMap.toCSP]

/-- `LocalMap.evalBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_localMap_evalBits :
    ComputableInPolyTime (fun q : LocalMap × List Bool => q.1.evalBits q.2)
      encLocalMapQuery (encList encBool) := by
  have : ComputableInPolyTime
      (fun p : (LocalMap × List Bool) × LocalOutput => p.2.scope.map fun v => p.1.2.getD v false)
      (encProd encLocalMapQuery encLocalOutput) (encList encBool) :=
    mapWithInput (by polytime) (listGetD_binary false (by polytime) (by polytime))
  polytime [LocalMap.evalBits, LocalMap.eval, LocalOutput.eval]

end PolyTime

/-! ## Section 4: Preimage counting and decision endpoints via `CSP.toCNFBounded` -/

/-- The decision problem of whether a `k`-local map query `(G, target)` is `k`-valid and has at
least one preimage in `{0, 1}^{G.numVars}`. -/
def LocalMapHasPreimage (k : ℕ) : Set (LocalMap × List Bool) :=
  {q | q.1.Valid k = true ∧ 0 < q.1.preimageCount q.2}

namespace LocalMap

/-- Guard checking that `G` is `k`-valid and `target` has length `G.numOutputs`. -/
def ValidQuery (k : ℕ) (q : LocalMap × List Bool) : Bool :=
  q.1.Valid k && decide (q.2.length = q.1.numOutputs)

/-- `LocalMap.ValidQuery k` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_validQuery (k : ℕ) :
    ComputableInPolyTime (ValidQuery k) encLocalMapQuery encBool := by
  polytime [ValidQuery, LocalMap.numOutputs]

/-- Convert a local map query `(G, target)` into a declared-variable CNF instance `DeclaredCNF` for
width `k` by compiling `G.toCSP target` via `CSP.toCNFBounded k LocalMap.cspSem` when
`LocalMap.ValidQuery k q` holds, and emitting `⟨G.numVars, [[]]⟩` otherwise. -/
def toDeclaredCNF (k : ℕ) (q : LocalMap × List Bool) : DeclaredCNF where
  numVars := q.1.numVars
  formula :=
    if ValidQuery k q then
      (q.1.toCSP q.2).toCNFBounded k LocalMap.cspSem
    else
      [[]]

/-- The declared variable count of `LocalMap.toDeclaredCNF k q` is `q.1.numVars`. -/
@[simp]
theorem toDeclaredCNF_numVars (k : ℕ) (q : LocalMap × List Bool) :
    (toDeclaredCNF k q).numVars = q.1.numVars := rfl

/-- For `k ≤ k'`, `LocalMap.toDeclaredCNF k q` always produces a valid declared `k'`-CNF input. -/
theorem validDeclaredInput_toDeclaredCNF {k k' : ℕ} (hk : k ≤ k') (q : LocalMap × List Bool) :
    validDeclaredInput k' (toDeclaredCNF k q).numVars (toDeclaredCNF k q).formula = true := by
  unfold toDeclaredCNF ValidQuery
  dsimp only
  split_ifs with hq
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    have h := CSP.validDeclaredInput_toCNFBounded LocalMap.cspSem
      (q.1.validDeclaredCSP_toCSP hq.1 q.2)
    rw [validDeclaredInput_eq_true_iff] at h ⊢
    exact ⟨fun cl hcl => (h.1 cl hcl).trans hk, h.2⟩
  · rw [validDeclaredInput_eq_true_iff]
    simp [CNF.vars]

/-- Evaluating the CNF produced by `LocalMap.toDeclaredCNF k q` under `σ` tests whether `q.1` is
`k`-valid and `q.1.eval σ = q.2`. -/
theorem eval_toDeclaredCNF (k : ℕ) (q : LocalMap × List Bool) (σ : ℕ → Bool) :
    (toDeclaredCNF k q).formula.eval σ = (q.1.Valid k && decide (q.1.eval σ = q.2)) := by
  unfold toDeclaredCNF ValidQuery
  dsimp only
  by_cases hG : q.1.Valid k = true
  · by_cases hlen : q.2.length = q.1.numOutputs
    · have hwidth : ∀ c ∈ q.1.toCSP q.2, c.scope.length ≤ k :=
        (CSP.validDeclaredCSP_eq_true_iff.mp (q.1.validDeclaredCSP_toCSP hG q.2)).1
      simp only [hG, hlen, decide_true, Bool.and_self, ↓reduceIte,
        CSP.toCNFBounded_eq_toCNF hwidth, CSP.eval_toCNF, q.1.eval_toCSP hlen, Bool.true_and]
    · have hne : q.1.eval σ ≠ q.2 := fun heq => hlen (heq ▸ q.1.length_eval σ)
      simp [hG, hlen, hne, CNF.eval, Clause.eval]
  · simp [hG, CNF.eval, Clause.eval]

/-- The declared-variable model count of `LocalMap.toDeclaredCNF k q` equals `q.1.preimageCount q.2`
when `q.1` is `k`-valid, and `0` otherwise. -/
theorem modelCountOn_toDeclaredCNF (k : ℕ) (q : LocalMap × List Bool) :
    (toDeclaredCNF k q).formula.modelCountOn (Finset.range (toDeclaredCNF k q).numVars) =
      if q.1.Valid k then q.1.preimageCount q.2 else 0 := by
  unfold CNF.modelCountOn LocalMap.preimageCount
  dsimp only [toDeclaredCNF_numVars]
  split_ifs with hG
  · simp only [eval_toDeclaredCNF, hG, Bool.true_and, decide_eq_true_eq]
    rfl
  · simp only [eval_toDeclaredCNF, hG, Bool.false_and, Bool.false_eq_true, Finset.filter_false,
      Finset.card_empty]

/-- `LocalMap.toDeclaredCNF k` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toDeclaredCNF (k : ℕ) :
    ComputableInPolyTime (toDeclaredCNF k) encLocalMapQuery encDeclaredCNF := by
  have :=
    CSP.computableInPolyTime_toCNFBounded encCSPRel encNat k cspSem computableInPolyTime_cspSem
  polytime [toDeclaredCNF]

/-- Polynomial-time reduction from `LocalMapHasPreimage k` to `KSAT k`. -/
def toKSAT (k : ℕ) (q : LocalMap × List Bool) : CNF ℕ :=
  (toDeclaredCNF k q).formula

open ComputableInPolyTime in
/-- `LocalMap.toKSAT k` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toKSAT (k : ℕ) :
    ComputableInPolyTime (toKSAT k) encLocalMapQuery encCNF :=
  encDeclaredCNF_formula_polyTime (computableInPolyTime_toDeclaredCNF k)

/-- The number of occurring variables in `LocalMap.toKSAT k q` is at most `q.1.numVars`. -/
theorem numVars_toKSAT_le (k : ℕ) (q : LocalMap × List Bool) :
    (toKSAT k q).numVars ≤ q.1.numVars := by
  have hsub :=
    (validDeclaredInput_eq_true_iff.mp (validDeclaredInput_toDeclaredCNF (le_rfl : k ≤ k) q)).2
  simpa only [toKSAT, toDeclaredCNF_numVars, CNF.numVars, Finset.card_range] using
    Finset.card_le_card hsub

/-- `LocalMap.toKSAT k` is a many-one reduction from `LocalMapHasPreimage k` to `KSAT k`. -/
theorem mem_localMapHasPreimage_iff_toKSAT_mem_KSAT (k : ℕ) (q : LocalMap × List Bool) :
    q ∈ LocalMapHasPreimage k ↔ toKSAT k q ∈ KSAT k := by
  have hvalid :=
    validDeclaredInput_eq_true_iff.mp (validDeclaredInput_toDeclaredCNF (le_rfl : k ≤ k) q)
  have hmc := CNF.modelCountOn_eq_mul_modelCount (toDeclaredCNF k q).formula
    (Finset.range (toDeclaredCNF k q).numVars) hvalid.2
  rw [modelCountOn_toDeclaredCNF] at hmc
  simp only [LocalMapHasPreimage, KSAT, toKSAT, Set.mem_ofPred_eq, ← CNF.modelCount_pos_iff]
  by_cases hG : q.1.Valid k = true
  · simp only [hG, ↓reduceIte, true_and] at hmc ⊢
    rw [hmc]
    exact ⟨fun h => ⟨hvalid.1, pos_of_mul_pos_right h (Nat.zero_le _)⟩,
      fun h => Nat.mul_pos (Nat.two_pow_pos _) h.2⟩
  · simp only [hG, Bool.false_eq_true, ↓reduceIte, false_and, false_iff] at hmc ⊢
    rintro ⟨-, hpos⟩
    exact absurd hmc (Nat.mul_pos (Nat.two_pow_pos _) hpos).ne

end LocalMap

namespace CountingNativeEndpoint

open SubexponentialSAT

private theorem computableInO_of_declared_localMap_bounds {β : Type*} {encOut : β ↪ List Bool}
    {f : LocalMap × List Bool → β} {T S : LocalMap × List Bool → ℕ} {A c e a b : ℕ}
    (hf : ComputableInOWithOutput f encLocalMapQuery encOut T S)
    (hT : ∀ q : LocalMap × List Bool,
      (T q : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale q.1.numVars) *
        (((encLocalMapQuery q).length : ℝ) + 1) ^ e) + c)
    (hS : ∀ q : LocalMap × List Bool, S q ≤ a * ((encLocalMapQuery q).length + 1) ^ b) :
    ComputableInOWithOutput f encLocalMapQuery encOut
      (fun q => ⌈(2 : ℝ) ^ ((A : ℝ) * interpolationScale q.1.numVars)⌉₊ *
        ((encLocalMapQuery q).length + 1) ^ e)
      (fun q => ((encLocalMapQuery q).length + 1) ^ b) := by
  refine hf.mono (c + c + a + 1) (fun q => ?_)
    (fun q => (hS q).trans (Nat.mul_le_mul (by omega) (by omega)))
  set Y := (encLocalMapQuery q).length + 1
  set N := ⌈(2 : ℝ) ^ ((A : ℝ) * interpolationScale q.1.numVars)⌉₊
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by positivity)
  have hNY1 : 1 ≤ N * Y ^ e := Nat.mul_pos hN1 (Nat.one_le_pow _ _ (Nat.le_add_left 1 _))
  have hT_nat : T q ≤ c * (N * Y ^ e) + c := Nat.cast_le (α := ℝ) |>.mp <| by
    dsimp only [Y]; push_cast
    exact (hT q).trans (by gcongr; exact Nat.le_ceil _)
  nlinarith [Nat.le_mul_of_pos_right c hNY1]

/-- **Declared-form local map preimage counter (Corollary C.2):** For every fixed locality bound
`k`, one native machine computes the exact preimage count `G.preimageCount target` for every valid
`k`-local map `G` (and `0` when `G` is invalid), in time
$2^{O_k(\mathrm{interpolationScale}(n))} \cdot \mathrm{poly}(L)$ and polynomial space
$\mathrm{poly}(L)$. -/
public theorem exists_localMapPreimageCounter_declared (k : ℕ) :
    ∃ (count : LocalMap × List Bool → ℕ) (T S : LocalMap × List Bool → ℕ) (A c e a b : ℕ),
      ComputableInOWithOutput count encLocalMapQuery encNat T S ∧
      (∀ q : LocalMap × List Bool,
        count q = if q.1.Valid k then q.1.preimageCount q.2 else 0) ∧
      (∀ q : LocalMap × List Bool,
        (T q : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale q.1.numVars) *
          (((encLocalMapQuery q).length : ℝ) + 1) ^ e) + c) ∧
      (∀ q : LocalMap × List Bool, S q ≤ a * ((encLocalMapQuery q).length + 1) ^ b) := by
  have hvalid : ComputableInPolyTime (fun q : LocalMap × List Bool => q.1.Valid k)
      encLocalMapQuery encBool :=
    (computableInPolyTime_localMap_valid k).comp (ComputableInPolyTime.fst encLocalMap encBits)
  obtain ⟨count, T, S, A, c, e, a, b, hcount, hspec, hT, hS⟩ :=
    exists_counter_of_polyTime_toDeclared k (LocalMap.computableInPolyTime_toDeclaredCNF k) hvalid
      (fun q _ => LocalMap.validDeclaredInput_toDeclaredCNF (le_rfl : k ≤ k) q)
  refine ⟨count, T, S, A, c, e, a, b, hcount, fun q => ?_, hT, hS⟩
  rw [hspec q, LocalMap.modelCountOn_toDeclaredCNF]
  split_ifs <;> rfl

/-- **Subexponential local map preimage counting (Corollary C.2):** For every fixed locality bound
`k`, one native machine computes `G.preimageCount target` for every valid `k`-local map `G` and
target `target`, within time `⌈2 ^ (A * interpolationScale G.numVars)⌉₊ * (L + 1) ^ e` and space
`(L + 1) ^ b`. -/
public theorem exists_localMapPreimageCounter (k : ℕ) :
    ∃ (count : LocalMap × List Bool → ℕ) (A e b : ℕ),
      (∀ q : LocalMap × List Bool, q.1.Valid k = true → count q = q.1.preimageCount q.2) ∧
      ComputableInOWithOutput count encLocalMapQuery encNat
        (fun q => ⌈(2 : ℝ) ^ ((A : ℝ) * interpolationScale q.1.numVars)⌉₊ *
          ((encLocalMapQuery q).length + 1) ^ e)
        (fun q => ((encLocalMapQuery q).length + 1) ^ b) := by
  obtain ⟨count, T, S, A, c, e, a, b, hcount, hspec, hT, hS⟩ :=
    exists_localMapPreimageCounter_declared k
  exact ⟨count, A, e, b, fun q hG => by simp [hspec, hG],
    computableInO_of_declared_localMap_bounds hcount hT hS⟩

/-- **Subexponential-time preimage existence for constant-locality maps (Corollary C.2):**
For every fixed locality bound `k`, `LocalMapHasPreimage k` is decidable in subexponential time in
the number of input variables `G.numVars`. -/
public theorem decidableInSubexpTime_localMapHasPreimage (k : ℕ) :
    DecidableInSubexpTime (LocalMapHasPreimage k) encLocalMapQuery (fun q => q.1.numVars) :=
  DecidableInSubexpTime.of_reduction
    (LocalMap.computableInPolyTime_toKSAT k)
    (LocalMap.mem_localMapHasPreimage_iff_toKSAT_mem_KSAT k)
    (c := 1)
    (fun q => by have := LocalMap.numVars_toKSAT_le k q; omega)
    (decidableInSubexpTime_KSAT k)

end CountingNativeEndpoint

/-! ## Section 5: Prefix self-reduction and preimage finding -/

namespace LocalMap

/-- Unit clauses fixing the first `u.length` input variables `0, ..., u.length - 1` to the bits of
`u`. -/
def prefixUnits (u : List Bool) : CNF ℕ :=
  (List.range u.length).map fun j => [(j, u.getD j false)]

@[simp]
private theorem prefixUnits_nil : prefixUnits [] = [] := rfl

private theorem eval_prefixUnits (u : List Bool) (σ : ℕ → Bool) :
    (prefixUnits u).eval σ = true ↔ ∀ j < u.length, σ j = u.getD j false := by
  simp only [prefixUnits, CNF.eval_map_eq_true_iff, List.mem_range, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_iff_eq]

private theorem eval_prefixUnits_append_singleton (u : List Bool) (b : Bool) (σ : ℕ → Bool) :
    (prefixUnits (u ++ [b])).eval σ = true ↔
      (prefixUnits u).eval σ = true ∧ σ u.length = b := by
  rw [eval_prefixUnits, eval_prefixUnits, List.length_append, List.length_singleton]
  refine ⟨fun h => ⟨fun j hj => ?_, ?_⟩, fun ⟨hu, hb⟩ j hj => ?_⟩
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hj] using
      h j (Nat.lt_succ_of_lt hj)
  · simpa [List.getD_eq_getElem?_getD] using h u.length (Nat.lt_succ_self _)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hu j hlt
    · simpa [List.getD_eq_getElem?_getD] using hb

private theorem modelCountOn_append_prefixUnits_split (φ : CNF ℕ) (u : List Bool)
    (declared : Finset ℕ) :
    (φ ++ prefixUnits u).modelCountOn declared =
      (φ ++ prefixUnits (u ++ [false])).modelCountOn declared +
        (φ ++ prefixUnits (u ++ [true])).modelCountOn declared := by
  let ext (σ : declared → Bool) (v : ℕ) : Bool := if h : v ∈ declared then σ ⟨v, h⟩ else false
  let S : Finset (declared → Bool) :=
    Finset.univ.filter fun σ => (φ ++ prefixUnits u).eval (ext σ) = true
  have hfalse : (Finset.univ.filter fun σ : declared → Bool =>
      (φ ++ prefixUnits (u ++ [false])).eval (ext σ) = true) =
      S.filter (fun σ => ¬(ext σ u.length = true)) := by
    ext σ; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, CNF.eval_append,
      Bool.and_eq_true, eval_prefixUnits_append_singleton, Bool.not_eq_true, and_assoc]
  have htrue : (Finset.univ.filter fun σ : declared → Bool =>
      (φ ++ prefixUnits (u ++ [true])).eval (ext σ) = true) =
      S.filter (fun σ => ext σ u.length = true) := by
    ext σ; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, CNF.eval_append,
      Bool.and_eq_true, eval_prefixUnits_append_singleton, and_assoc]
  dsimp only [CNF.modelCountOn]
  rw [hfalse, htrue, Nat.add_comm]
  exact (Finset.card_filter_add_card_filter_not (s := S)
    (p := fun σ => ext σ u.length = true)).symm

private theorem validDeclaredInput_append_prefixUnits {k N : ℕ} {φ : CNF ℕ}
    (hφ : validDeclaredInput (max 1 k) N φ = true) {u : List Bool} (hu : u.length ≤ N) :
    validDeclaredInput (max 1 k) N (φ ++ prefixUnits u) = true := by
  rw [validDeclaredInput_eq_true_iff] at hφ ⊢
  refine ⟨fun cl hcl => ?_, fun v hv => ?_⟩
  · rcases List.mem_append.mp hcl with hcl | hcl
    · exact hφ.1 cl hcl
    · simp only [prefixUnits, List.mem_map, List.mem_range] at hcl
      obtain ⟨j, _, rfl⟩ := hcl
      exact le_max_left 1 k
  · obtain ⟨cl, hcl, pol, hl⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hv)
    rcases List.mem_append.mp hcl with hcl | hcl
    · exact hφ.2 (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨cl, hcl, pol, hl⟩))
    · simp only [prefixUnits, List.mem_map, List.mem_range] at hcl
      obtain ⟨j, hj, rfl⟩ := hcl
      simp only [List.mem_singleton, Prod.mk.injEq] at hl
      exact Finset.mem_range.mpr (hl.1 ▸ hj.trans_le hu)

/-- State of the prefix self-reduction loop: the fixed declared-variable CNF instance `cnf`
together with the partial assignment prefix `prefixBits : List Bool` constructed so far. -/
structure PreimageSearchState where
  /-- The fixed declared-variable CNF instance being solved. -/
  cnf : DeclaredCNF
  /-- The partial assignment prefix constructed so far. -/
  prefixBits : List Bool
  deriving DecidableEq, Repr

instance : Inhabited PreimageSearchState := ⟨⟨⟨0, []⟩, []⟩⟩

/-- Encoding of `LocalMap.PreimageSearchState`; encoded words match the left-grouped tuple
`encProd (encProd encUnary encCNF) encBits`. -/
private enc_structure encPreimageSearchState : PreimageSearchState where
  cnf : encDeclaredCNF,
  prefixBits : encBits

/-- Build the declared-variable CNF query testing whether `st.prefixBits ++ [false]` can be
extended to a satisfying assignment of `st.cnf.formula` on `Finset.range st.cnf.numVars`. -/
def makePreimageQuery (st : PreimageSearchState) : ℕ × CNF ℕ :=
  (st.cnf.numVars, st.cnf.formula ++ prefixUnits (st.prefixBits ++ [false]))

/-- One step of prefix self-reduction parameterized by a declared-variable counter `count`:
append `false` if `u ++ [false]` has at least one extension (`count (...) != 0`), and `true`
otherwise (`count (...) == 0`). -/
def preimageStepWith (count : ℕ × CNF ℕ → ℕ) (st : PreimageSearchState) : PreimageSearchState :=
  ⟨st.cnf, st.prefixBits ++ [count (makePreimageQuery st) == 0]⟩

@[simp]
private theorem iterate_preimageStepWith_cnf (count : ℕ × CNF ℕ → ℕ) (i : ℕ)
    (st : PreimageSearchState) :
    ((preimageStepWith count)^[i] st).cnf = st.cnf :=
  congrFun (Function.iterate_invariant (f := preimageStepWith count)
    (g := PreimageSearchState.cnf) rfl i) st

@[simp]
private theorem length_prefixBits_iterate_preimageStepWith (count : ℕ × CNF ℕ → ℕ) (i : ℕ)
    (st : PreimageSearchState) :
    ((preimageStepWith count)^[i] st).prefixBits.length = st.prefixBits.length + i := by
  induction i generalizing st with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [preimageStepWith, List.length_append, List.length_singleton]
    omega

/-- Canonical mathematical declared-variable counter on `Finset.range p.1`. -/
def canonicalDeclaredCount (p : ℕ × CNF ℕ) : ℕ :=
  p.2.modelCountOn (Finset.range p.1)

private theorem iterate_preimageStepWith_congr {k : ℕ} {count : ℕ × CNF ℕ → ℕ}
    (hcount : ∀ p : ℕ × CNF ℕ, validDeclaredInput (max 1 k) p.1 p.2 = true →
      count p = canonicalDeclaredCount p)
    {d : DeclaredCNF} (hd : validDeclaredInput (max 1 k) d.numVars d.formula = true) :
    ∀ (i : ℕ) (u : List Bool), u.length + i ≤ d.numVars →
      (preimageStepWith count)^[i] ⟨d, u⟩ =
        (preimageStepWith canonicalDeclaredCount)^[i] ⟨d, u⟩
  | 0, _, _ => rfl
  | i + 1, u, hu => by
    have hu1 : (u ++ [false]).length ≤ d.numVars := by
      simp only [List.length_append, List.length_singleton]; omega
    have hstep : preimageStepWith count ⟨d, u⟩ =
        preimageStepWith canonicalDeclaredCount ⟨d, u⟩ := by
      simp only [preimageStepWith, makePreimageQuery,
        hcount (d.numVars, _) (validDeclaredInput_append_prefixUnits hd hu1)]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep]
    exact iterate_preimageStepWith_congr hcount hd i _
      (by simp only [List.length_append, List.length_singleton]; omega)

private theorem modelCountOn_pos_preimageStepWith_canonical (d : DeclaredCNF) (u : List Bool)
    (hpos : 0 < (d.formula ++ prefixUnits u).modelCountOn (Finset.range d.numVars)) :
    0 < (d.formula ++ prefixUnits
        (preimageStepWith canonicalDeclaredCount ⟨d, u⟩).prefixBits).modelCountOn
      (Finset.range d.numVars) := by
  have hsplit := modelCountOn_append_prefixUnits_split d.formula u (Finset.range d.numVars)
  simp only [preimageStepWith, makePreimageQuery, canonicalDeclaredCount]
  by_cases h0 :
      (d.formula ++ prefixUnits (u ++ [false])).modelCountOn (Finset.range d.numVars) = 0
  · simp only [h0, beq_self_eq_true]
    omega
  · simp only [beq_eq_false_iff_ne.mpr h0]
    omega

private theorem modelCountOn_pos_iterate_preimageStepWith_canonical (d : DeclaredCNF) (i : ℕ)
    (u : List Bool)
    (hpos : 0 < (d.formula ++ prefixUnits u).modelCountOn (Finset.range d.numVars)) :
    0 < (d.formula ++ prefixUnits
        ((preimageStepWith canonicalDeclaredCount)^[i] ⟨d, u⟩).prefixBits).modelCountOn
      (Finset.range d.numVars) := by
  induction i generalizing u with
  | zero => exact hpos
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (modelCountOn_pos_preimageStepWith_canonical d u hpos)

/-- Final verification step of prefix self-reduction: check whether the candidate bitstring
`st.prefixBits` satisfies `st.cnf.formula`, returning `some st.prefixBits` if so and `none`
otherwise. -/
def finishPreimageSearch (st : PreimageSearchState) : Option (List Bool) :=
  if st.cnf.formula.eval (fun v => st.prefixBits.getD v false) then some st.prefixBits else none

/-- Run `G.numVars` steps of prefix self-reduction with counter `count` and verify the resulting
candidate bitstring. -/
def findPreimageWith (k : ℕ) (count : ℕ × CNF ℕ → ℕ) (G : LocalMap) (target : List Bool) :
    Option (List Bool) :=
  finishPreimageSearch
    ((preimageStepWith count)^[G.numVars] ⟨toDeclaredCNF k (G, target), []⟩)

private theorem eval_toDeclaredCNF_getD (k : ℕ) (q : LocalMap × List Bool) (u : List Bool) :
    (toDeclaredCNF k q).formula.eval (fun v => u.getD v false) =
      (q.1.Valid k && decide (q.1.evalBits u = q.2)) :=
  eval_toDeclaredCNF k q (fun v => u.getD v false)

/-- Canonical mathematical preimage finder for a `k`-local map `G` and target `target` via prefix
self-reduction. -/
def findPreimage (k : ℕ) (G : LocalMap) (target : List Bool) : Option (List Bool) :=
  findPreimageWith k canonicalDeclaredCount G target

private theorem findPreimageWith_eq_findPreimage {k : ℕ} {count : ℕ × CNF ℕ → ℕ}
    (hcount : ∀ p : ℕ × CNF ℕ, validDeclaredInput (max 1 k) p.1 p.2 = true →
      count p = canonicalDeclaredCount p)
    (G : LocalMap) (target : List Bool) :
    findPreimageWith k count G target = G.findPreimage k target := by
  simp only [findPreimage, findPreimageWith]
  congr 1
  exact iterate_preimageStepWith_congr hcount
    (validDeclaredInput_toDeclaredCNF (le_max_right 1 k) (G, target)) G.numVars [] (by simp)

/-- **Soundness of `findPreimage`:** Whenever `G.findPreimage k target = some x`, `G` is `k`-valid,
`x` has length `G.numVars`, and `G.evalBits x = target`. -/
theorem findPreimage_eq_some {k : ℕ} {G : LocalMap} {target x : List Bool}
    (h : G.findPreimage k target = some x) :
    G.Valid k = true ∧ x.length = G.numVars ∧ G.evalBits x = target := by
  simp only [findPreimage, findPreimageWith, finishPreimageSearch,
    iterate_preimageStepWith_cnf, eval_toDeclaredCNF_getD] at h
  split_ifs at h with hcond
  · simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨hcond.1, by simp [length_prefixBits_iterate_preimageStepWith], hcond.2⟩

/-- **Completeness of `findPreimage`:** For any valid `k`-local map `G` and target `target` with
`0 < G.preimageCount target`, `G.findPreimage k target` returns `some x` for an `n`-bit preimage
`x` of `target`. -/
theorem findPreimage_isSome_of_preimageCount_pos {k : ℕ} {G : LocalMap} (hG : G.Valid k = true)
    {target : List Bool} (hpos : 0 < G.preimageCount target) :
    (G.findPreimage k target).isSome = true := by
  let d := toDeclaredCNF k (G, target)
  let u := ((preimageStepWith canonicalDeclaredCount)^[G.numVars] ⟨d, []⟩).prefixBits
  have h0 : 0 < (d.formula ++ prefixUnits []).modelCountOn (Finset.range d.numVars) := by
    simpa only [d, prefixUnits_nil, List.append_nil,
      modelCountOn_toDeclaredCNF, hG, ↓reduceIte] using hpos
  have hfinal := modelCountOn_pos_iterate_preimageStepWith_canonical d G.numVars [] h0
  rw [CNF.modelCountOn, Finset.card_pos, Finset.filter_nonempty_iff] at hfinal
  obtain ⟨σ, -, hσ⟩ := hfinal
  simp only [CNF.eval_append, Bool.and_eq_true, eval_prefixUnits] at hσ
  have hσ1 :
      G.eval (fun v => if h : v ∈ Finset.range d.numVars then σ ⟨v, h⟩ else false) = target := by
    have h1 := hσ.1
    dsimp only [d] at h1
    rwa [eval_toDeclaredCNF, hG, Bool.true_and, decide_eq_true_eq] at h1
  have heval_d : d.formula.eval (fun v => u.getD v false) = true := by
    dsimp only [d]
    rw [eval_toDeclaredCNF_getD, Bool.and_eq_true, decide_eq_true_eq, LocalMap.evalBits, ← hσ1]
    exact ⟨hG, G.eval_congr hG fun v hv => (hσ.2 v (by simpa [u] using hv)).symm⟩
  simp only [findPreimage, findPreimageWith, finishPreimageSearch,
    iterate_preimageStepWith_cnf]
  change (if d.formula.eval (fun v => u.getD v false) then some u else none).isSome = true
  simp only [heval_d, ↓reduceIte, Option.isSome_some]

/-- For a valid `k`-local map `G`, `G.findPreimage k target` returns `some x` if and only if
`0 < G.preimageCount target`. -/
theorem findPreimage_isSome_iff {k : ℕ} {G : LocalMap} (hG : G.Valid k = true)
    (target : List Bool) :
    (G.findPreimage k target).isSome = true ↔ 0 < G.preimageCount target := by
  refine ⟨fun h => ?_, findPreimage_isSome_of_preimageCount_pos hG⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_, hxlen, hxeval⟩ := findPreimage_eq_some hx
  exact (G.preimageCount_pos_iff hG target).mpr ⟨x, hxlen, hxeval⟩

/-- For a valid `k`-local map `G`, `G.findPreimage k target` returns `none` if and only if
`G.preimageCount target = 0`. -/
theorem findPreimage_eq_none_iff {k : ℕ} {G : LocalMap} (hG : G.Valid k = true)
    (target : List Bool) :
    G.findPreimage k target = none ↔ G.preimageCount target = 0 := by
  rw [← Option.not_isSome_iff_eq_none, Bool.not_eq_true, ← Bool.not_eq_true,
    findPreimage_isSome_iff hG, Nat.pos_iff_ne_zero, not_not]

section SelfReductionPolyTime

@[local fun_prop]
private theorem computableInPolyTime_prefixUnits :
    ComputableInPolyTime prefixUnits encBits encCNF := by
  polytime [prefixUnits]

private theorem computableInPolyTime_makePreimageQuery :
    ComputableInPolyTime makePreimageQuery encPreimageSearchState (encProd encUnary encCNF) := by
  polytime [makePreimageQuery]

private theorem computableInPolyTime_finishPreimageSearch :
    ComputableInPolyTime finishPreimageSearch encPreimageSearchState (encSilentOption encBits) := by
  have : ComputableInPolyTime
      (fun st : PreimageSearchState => st.cnf.formula.eval fun v => st.prefixBits.getD v false)
      encPreimageSearchState encBool :=
    CNF.computableInPolyTime_eval (by polytime)
      (ComputableInPolyTime.listGetD_binary false (by polytime) (by polytime))
  polytime [finishPreimageSearch]

end SelfReductionPolyTime

end LocalMap

namespace CountingNativeEndpoint

open SubexponentialSAT ComputableInPolyTime LocalMap

private theorem numVars_le_length_encLocalMapQuery (q : LocalMap × List Bool) :
    q.1.numVars ≤ (encLocalMapQuery q).length := by
  enc_len [encLocalMapQuery, encLocalMap_apply, encLocalMapFields]

open LocalMap in
/-- **Declared-form local map preimage finder (Corollary C.2):** For every fixed locality bound
`k`, `LocalMap.findPreimage k` is computed on native multi-tape Turing machines in time
$2^{O_k(\mathrm{interpolationScale}(n))} \cdot \mathrm{poly}(L)$ and polynomial space
$\mathrm{poly}(L)$. -/
public theorem exists_localMapPreimageFinder_declared (k : ℕ) :
    ∃ (T S : LocalMap × List Bool → ℕ) (A c e a b : ℕ),
      ComputableInOWithOutput (fun q : LocalMap × List Bool => q.1.findPreimage k q.2)
        encLocalMapQuery (encSilentOption encBits) T S ∧
      (∀ q : LocalMap × List Bool,
        (T q : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale q.1.numVars) *
          (((encLocalMapQuery q).length : ℝ) + 1) ^ e) + c) ∧
      (∀ q : LocalMap × List Bool, S q ≤ a * ((encLocalMapQuery q).length + 1) ^ b) := by
  obtain ⟨count, T₀, S₀, A, c, e, a, b, hcount, hspec, hT₀, hS₀⟩ :=
    exists_declaredCounter (max 1 k)
  have hcount_valid : ∀ p : ℕ × CNF ℕ, validDeclaredInput (max 1 k) p.1 p.2 = true →
      count p = canonicalDeclaredCount p :=
    fun p hp => by simp [hspec p, hp, canonicalDeclaredCount]
  obtain ⟨dn, _, hdn⟩ :=
    (unary_to_binary.comp (encLocalMap_numVars_polyTime (fst encLocalMap encBits))).exists_degree
  obtain ⟨di, _, hdi⟩ :=
    (encPreimageSearchState_mk_polyTime (computableInPolyTime_toDeclaredCNF k)
      (const ([] : List Bool))).exists_degree
  obtain ⟨d_mk, _, hd_mk⟩ := computableInPolyTime_makePreimageQuery.exists_degree
  obtain ⟨p_mk, q_mk, hp_mk⟩ := computableInPolyTime_makePreimageQuery.polyBounded_length.exists_le
  have hnext :
      ComputableInOWithOutput (fun st : PreimageSearchState => count (makePreimageQuery st) == 0)
        encPreimageSearchState encBool _ _ :=
    (ComputableInOWithOutput.natIsZero.comp_linear hcount).comp hd_mk.inO
  have hstep : ComputableInOWithOutput (preimageStepWith count)
      encPreimageSearchState encPreimageSearchState _ _ :=
    (ComputableInOWithOutput.of_eq (encIn := encPreimageSearchState)
      (encMid := encPreimageSearchState) fun _ => rfl).append hnext fun st => by
        simp [preimageStepWith, encPreimageSearchState_apply, encPreimageSearchStateFields,
          encProd_apply, encBits_apply, encBool_apply, List.append_assoc]
  let B (q : LocalMap × List Bool) : ℕ :=
    2 * (encDeclaredCNF (toDeclaredCNF k q)).length + 1 + q.1.numVars
  let stateAt (q : LocalMap × List Bool) (i : ℕ) :=
    (preimageStepWith count)^[i] ⟨toDeclaredCNF k q, []⟩
  let queryAt (q : LocalMap × List Bool) (i : ℕ) := makePreimageQuery (stateAt q i)
  have hstate (q : LocalMap × List Bool) (i : ℕ) (hi : i ≤ q.1.numVars) :
      (encPreimageSearchState (stateAt q i)).length ≤ B q := by
    enc_len [stateAt, encPreimageSearchState_apply, encPreimageSearchStateFields,
      iterate_preimageStepWith_cnf, length_prefixBits_iterate_preimageStepWith, B]
  let M (q : LocalMap × List Bool) : ℕ := p_mk * (B q + 1) ^ q_mk
  have hM_le (q : LocalMap × List Bool) (i : ℕ) (hi : i ≤ q.1.numVars) :
      (encProd encUnary encCNF (queryAt q i)).length ≤ M q :=
    (hp_mk _).trans
      (Nat.mul_le_mul_left p_mk (Nat.pow_le_pow_left (Nat.add_le_add_right (hstate q i hi) 1) q_mk))
  let N_exp (q : LocalMap × List Bool) : ℕ :=
    ⌈(2 : ℝ) ^ ((A : ℝ) * interpolationScale q.1.numVars)⌉₊
  let R (q : LocalMap × List Bool) : ℕ :=
    B q + ((B q + 1) ^ d_mk + (c * N_exp q * (M q + 1) ^ e + c))
  let Q (q : LocalMap × List Bool) : ℕ :=
    B q + ((B q + 1) ^ d_mk + a * (M q + 1) ^ b)
  have hround {cost : ℕ × CNF ℕ → ℕ} {limit : LocalMap × List Bool → ℕ}
      (hcost : ∀ q i, i ≤ q.1.numVars → cost (queryAt q i) ≤ limit q)
      (q : LocalMap × List Bool) (i : ℕ) (hi : i ≤ q.1.numVars) :
      let len := (encPreimageSearchState (stateAt q i)).length
      len + ((len + 1) ^ d_mk + cost (queryAt q i)) ≤ B q + ((B q + 1) ^ d_mk + limit q) :=
    Nat.add_le_add (hstate q i hi)
      (Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right (hstate q i hi) 1) d_mk)
        (hcost q i hi))
  have htime (q : LocalMap × List Bool) (i : ℕ) (hi : i ≤ q.1.numVars) :
      T₀ (queryAt q i) ≤ c * N_exp q * (M q + 1) ^ e + c := by
    have ht := hT₀ (queryAt q i)
    rw [show (queryAt q i).1 = q.1.numVars by
      simp [queryAt, stateAt, makePreimageQuery, iterate_preimageStepWith_cnf]] at ht
    refine Nat.cast_le (α := ℝ) |>.mp ?_
    push_cast
    rw [mul_assoc]
    exact ht.trans <| by
      gcongr
      · exact (two_pow_mul_sharpCountingExponent_le_interpolationScale A _).trans (Nat.le_ceil _)
      · exact_mod_cast hM_le q i hi
  have hiter := ComputableInOWithOutput.iterate (R := R) (Q := Q) hdn.inO hdi.inO hstep
    (hround htime)
    (hround fun q i hi => (hS₀ _).trans
      (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.add_le_add_right (hM_le q i hi) 1) b)))
    hstate
  obtain ⟨df, _, hdf⟩ := computableInPolyTime_finishPreimageSearch.exists_degree
  have hcomp : ComputableInOWithOutput (fun q : LocalMap × List Bool => q.1.findPreimage k q.2)
      encLocalMapQuery (encSilentOption encBits) _ _ :=
    (hdf.inO.comp hiter).of_enc_eq fun q =>
      congrArg (encSilentOption encBits)
        (LocalMap.findPreimageWith_eq_findPreimage hcount_valid q.1 q.2).symm
  let size (q : LocalMap × List Bool) : ℕ := (encLocalMapQuery q).length
  have hn_poly : PolyBounded size (fun q => q.1.numVars) :=
    PolyBounded.self.mono numVars_le_length_encLocalMapQuery
  have hB_poly : PolyBounded size B :=
    (((PolyBounded.const 2).mul
      (computableInPolyTime_toDeclaredCNF k).polyBounded_length).add (.const 1)).add hn_poly
  have hencNat_n_le (q : LocalMap × List Bool) : (encNat q.1.numVars).length ≤ size q :=
    (by simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_self _ :
      (encNat q.1.numVars).length ≤ q.1.numVars).trans (numVars_le_length_encLocalMapQuery q)
  let R_poly (q : LocalMap × List Bool) : ℕ := B q + ((B q + 1) ^ d_mk + (c * (M q + 1) ^ e + c))
  let T_poly (q : LocalMap × List Bool) : ℕ :=
    (size q + 1) ^ dn + (size q + 1) ^ di +
      (q.1.numVars + 1) * (R_poly q + B q + ((encNat q.1.numVars).length + 1) ^ 2) +
      (B q + 1) ^ df
  let S_poly (q : LocalMap × List Bool) : ℕ :=
    (size q + 1) ^ dn + (size q + 1) ^ di + Q q + B q +
      (encNat q.1.numVars).length + (B q + 1) ^ df
  obtain ⟨C_T, d_T, hCT⟩ := (show PolyBounded size T_poly by
    dsimp only [T_poly, R_poly, M]
    growth_poly).exists_le
  obtain ⟨C_S, d_S, hCS⟩ := (show PolyBounded size S_poly by
    dsimp only [S_poly, Q, M]
    growth_poly).exists_le
  have hfin_le (q : LocalMap × List Bool) :
      ((encPreimageSearchState (stateAt q q.1.numVars)).length + 1) ^ df ≤ (B q + 1) ^ df :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (hstate q q.1.numVars le_rfl) 1) df
  refine ⟨_, _, A, 2 * C_T, d_T, C_S, d_S, hcomp, fun q => ?_,
    fun q => (Nat.add_le_add_left (hfin_le q) _).trans (hCS q)⟩
  have hN1 : 1 ≤ N_exp q := Nat.one_le_ceil_iff.mpr (by positivity)
  have hscale (z : ℕ) : z ≤ N_exp q * z := Nat.le_mul_of_pos_left z hN1
  have hR_le : R q ≤ N_exp q * R_poly q := by
    dsimp only [R, R_poly]
    rw [Nat.mul_right_comm c (N_exp q), Nat.mul_comm _ (N_exp q)]
    simp only [Nat.mul_add (N_exp q)]
    exact Nat.add_le_add (hscale _) (Nat.add_le_add (hscale _) (Nat.add_le_add le_rfl (hscale _)))
  have hT_le_N :
      (size q + 1) ^ dn + (size q + 1) ^ di +
        (q.1.numVars + 1) * (R q + B q + ((encNat q.1.numVars).length + 1) ^ 2) +
        ((encPreimageSearchState (stateAt q q.1.numVars)).length + 1) ^ df ≤
      N_exp q * T_poly q := by
    dsimp only [T_poly]
    simp only [Nat.mul_add (N_exp q), Nat.mul_left_comm (N_exp q) (q.1.numVars + 1)]
    have hroundCost := Nat.add_le_add (Nat.add_le_add hR_le (hscale (B q)))
      (hscale (((encNat q.1.numVars).length + 1) ^ 2))
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hscale _) (hscale _))
      (Nat.mul_le_mul_left _ hroundCost)) ((hfin_le q).trans (hscale _))
  clear_value B M R Q R_poly T_poly S_poly
  set X : ℝ := (2 : ℝ) ^ ((A : ℝ) * interpolationScale q.1.numVars)
  set Y : ℝ := ((encLocalMapQuery q).length : ℝ) + 1
  have hX1 : (1 : ℝ) ≤ X :=
    Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg A) (interpolationScale_nonneg _))
  have hNX : (N_exp q : ℝ) ≤ 2 * X := Nat.ceil_le_two_mul (by linarith only [hX1])
  clear_value N_exp
  calc _ ≤ (N_exp q : ℝ) * ((C_T : ℝ) * Y ^ d_T) := by
        dsimp only [Y, size]
        exact_mod_cast hT_le_N.trans (Nat.mul_le_mul_left _ (hCT q))
    _ ≤ 2 * X * ((C_T : ℝ) * Y ^ d_T) := by gcongr
    _ ≤ _ := by
        push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) C_T]

/-- **Subexponential local map preimage finding (Corollary C.2):** For every fixed locality bound
`k`, one native machine computes `G.findPreimage k target` (returning `some x` with `x.length =
G.numVars` and `G.evalBits x = target` whenever `G` is `k`-valid and a preimage exists, and `none`
otherwise) within time `⌈2 ^ (A * interpolationScale G.numVars)⌉₊ * (L + 1) ^ e` and space
`(L + 1) ^ b`. -/
public theorem exists_localMapPreimageFinder (k : ℕ) :
    ∃ (find : LocalMap × List Bool → Option (List Bool)) (A e b : ℕ),
      (∀ q : LocalMap × List Bool, find q = q.1.findPreimage k q.2) ∧
      (∀ (q : LocalMap × List Bool) (x : List Bool),
        find q = some x →
          q.1.Valid k = true ∧ x.length = q.1.numVars ∧ q.1.evalBits x = q.2) ∧
      (∀ q : LocalMap × List Bool, q.1.Valid k = true →
        ((find q).isSome = true ↔ 0 < q.1.preimageCount q.2)) ∧
      ComputableInOWithOutput find encLocalMapQuery (encSilentOption encBits)
        (fun q => ⌈(2 : ℝ) ^ ((A : ℝ) * interpolationScale q.1.numVars)⌉₊ *
          ((encLocalMapQuery q).length + 1) ^ e)
        (fun q => ((encLocalMapQuery q).length + 1) ^ b) := by
  obtain ⟨T, S, A, c, e, a, b, hfind, hT, hS⟩ := exists_localMapPreimageFinder_declared k
  exact ⟨fun q => q.1.findPreimage k q.2, A, e, b,
    fun _ => rfl,
    fun _ _ hx => LocalMap.findPreimage_eq_some hx,
    fun q hG => LocalMap.findPreimage_isSome_iff hG q.2,
    computableInO_of_declared_localMap_bounds hfind hT hS⟩

end CountingNativeEndpoint

end Cslib.Complexity
