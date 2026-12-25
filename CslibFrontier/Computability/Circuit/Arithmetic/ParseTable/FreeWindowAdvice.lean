/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowRanges
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedFreeSites
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAdviceSlice

/-!
# Advice slices of a free-diagram window

A window `[first, first + count)` of literals of the free diagram reads the links of the octets
`[first / 8, (first + count + 7) / 8)` and the gates from the vertex index `vertBound` of `first`
on. The augmented circuit DAG locates the advice rows of these links and gates by counting the
comparator leaves of the advice checker's sorter (`adviceLinkSliceRange`,
`adviceGateSliceRange`), and its root and cache do not depend on the advice slice. So the two
ranges can be computed on the DAG of the empty slice, and this file defines them there.

A local verifier cannot rebuild the DAG. `WindowConfig.ranges` instead reads the leaf counts from
two static tables with `FindLeafLoop.offset`, and this file shows that the window ranges have this
form. At a sort root whose two half-sorters have equal half-sorters at every level
(`Dag.SortTraceSymm`), the subtree measured by the count only depends on the level, and the count
is `FindLeafLoop.offset` of the table of subtree weights along the left spine
(`Dag.sortTraceTable`). The sort roots built by `DagState.buildSortTrace` have this symmetry, and
so does the sorter of the advice checker of `augmentedDagSlice`.

## Main definitions

* `Cslib.Circuits.Boolean.Dag.sortTraceTable`: the subtree weights of the two half-sorters at
  each level of the left spine below a sort root.
* `Cslib.Circuits.Boolean.Dag.SortTraceSymm`: the half-sorters of the two half-sorters agree at
  every level.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.windowLinkRange`,
  `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.windowGateRange`: the advice rows of the
  links and of the gates that a literal window reads.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.windowArgTable`,
  `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.windowGateTable`: the tables of subtree
  weights of the advice checker's sorter, by argument slots and by gates.

## Main results

* `Cslib.Circuits.Boolean.Dag.countSortLeaves_eq_offset`: at a symmetric sort root of positive
  depth, the leaf count is `FindLeafLoop.offset` of the table of subtree weights.
* `Cslib.Circuits.Boolean.Dag.buildSortTrace_sortTraceSymm`: the sort root built by
  `DagState.buildSortTrace` is symmetric.
* `Cslib.WordRAM.RegisterTrace.Compiler.augmentedDagSlice_sortTraceSymm`: the sorter of the
  advice checker of `augmentedDagSlice` is symmetric.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.windowRanges_len_le`: a window of `count`
  literals has at most `count / 4 + 8` link rows and `2 * count + 4` gate rows.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.windowLinkRange_eq_offset`,
  `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.windowGateRange_eq_offset`: from depth one
  on, the window ranges are read from the two tables with `FindLeafLoop.offset`, as
  `WindowConfig.ranges` reads them.
-/

public section

/-! ### Tables of subtree weights at a sort root -/

namespace Cslib.Circuits.Boolean.Dag

open scoped DagState

variable {W S F : Type*}

/-- The table of subtree weights below the sort root `node` of depth `d`: for each level of the
left spine from the root down, the weights `(f l, f r)` of the two half-sorters `l` and `r`.
It has `d - 1` rows when the root is symmetric (`sortTraceTable_length`). -/
@[expose] def sortTraceTable (D : Dag W S F) (f : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | 1, _ => []
  | d + 2, node =>
    match sortTraceChildren D node with
    | none => []
    | some (l, r) => (f l, f r) :: sortTraceTable D f (d + 1) l

/-- The sort root `node` of depth `d` is symmetric: from depth two on it has two half-sorters,
from depth three on these have the same half-sorters, and both are symmetric of depth `d - 1`. -/
@[expose] def SortTraceSymm (D : Dag W S F) : ℕ → ℕ → Prop
  | 0, _ => True
  | 1, _ => True
  | d + 2, node =>
    ∃ l r, sortTraceChildren D node = some (l, r) ∧
      (d = 0 ∨ sortTraceChildren D l = sortTraceChildren D r) ∧
      SortTraceSymm D (d + 1) l ∧ SortTraceSymm D (d + 1) r

private theorem sortTraceTable_eq_of_children_eq {D : Dag W S F} {f : ℕ → ℕ} :
    ∀ d {a b : ℕ}, (d ≤ 1 ∨ sortTraceChildren D a = sortTraceChildren D b) →
      sortTraceTable D f d a = sortTraceTable D f d b
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | d + 2, _, _, h => by simp only [sortTraceTable, h.resolve_left (by omega)]

/-- The table of a symmetric sort root of depth `d` has `d - 1` rows. -/
theorem sortTraceTable_length {D : Dag W S F} {f : ℕ → ℕ} :
    ∀ d {node : ℕ}, SortTraceSymm D d node → (sortTraceTable D f d node).length = d - 1
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | d + 2, _, ⟨_, _, hch, _, hSl, _⟩ => by
    simp [sortTraceTable, hch, sortTraceTable_length (d + 1) hSl]

/-- **Leaf counts from a table.** At a symmetric sort root of depth `d ≥ 1`, the number of
leaves that start before `cut`, with subtrees measured by `weight`, is `FindLeafLoop.offset` of
the table of subtree weights. -/
theorem countSortLeaves_eq_offset {D : Dag W S F} {weight : ℕ → ℕ} :
    ∀ d {node : ℕ} (cut : ℕ), 1 ≤ d → SortTraceSymm D d node →
      countSortLeaves (sortTraceChildren D) weight d node cut =
        WordRAM.FindLeafLoop.offset (sortTraceTable D weight d node) cut
  | 0, _, _, hd, _ => by omega
  | 1, _, _, _, _ => rfl
  | d + 2, _, cut, _, ⟨l, _, hch, hlr, hSl, hSr⟩ => by
    simp only [countSortLeaves, sortTraceTable, hch, WordRAM.FindLeafLoop.offset,
      sortTraceTable_length (d + 1) hSl, Nat.add_sub_cancel]
    split
    · exact countSortLeaves_eq_offset (d + 1) cut (by omega) hSl
    · split
      · rw [countSortLeaves_eq_offset (d + 1) (cut - weight l) (by omega) hSr,
          sortTraceTable_eq_of_children_eq (d + 1) (hlr.imp_left fun _ => by omega)]
      · rfl

private theorem buildSortTraceAux_symm {D : Dag WireExpr S F} {r cmpT cmpF : ℕ} :
    ∀ d {st next : DagState WireExpr S F} {mergeT mergeF sortT sortF : ℕ},
      DagState.buildSortTraceAux r cmpT cmpF d st = (next, mergeT, mergeF, sortT, sortF) →
      next.InDag D →
      SortTraceSymm D d sortT ∧ SortTraceSymm D d sortF ∧
        (d ≤ 1 ∨ sortTraceChildren D sortT = sortTraceChildren D sortF)
  | 0, _, _, _, _, _, _, _, _ => ⟨trivial, trivial, Or.inl (by omega)⟩
  | 1, _, _, _, _, _, _, _, _ => ⟨trivial, trivial, Or.inl (by omega)⟩
  | d + 2, st, _, _, _, _, _, h, hIn => by
    rcases hp : DagState.buildSortTraceAux r cmpT cmpF (d + 1) st with ⟨_, _, _, _, _⟩
    obtain ⟨hPrev, hT, hF⟩ := buildSortTraceAux_sortTraceChildren h hIn hp
    obtain ⟨hl, hr, heq⟩ := buildSortTraceAux_symm (d + 1) hp hPrev
    have same := heq.imp_left fun _ => show d = 0 by omega
    exact ⟨⟨_, _, hT, same, hl, hr⟩, ⟨_, _, hF, same, hl, hr⟩, Or.inr (hT.trans hF.symm)⟩

/-- **The built sort root is symmetric.** If the state after `DagState.buildSortTrace` of depth
`d` sits in `D`, then its sort root is symmetric of depth `d` in `D`. -/
theorem buildSortTrace_sortTraceSymm {D : Dag WireExpr S F} {k r d : ℕ} {key : Fin k → Fin r}
    {st : DagState WireExpr S F} (hIn : (st.buildSortTrace key d).1.InDag D) :
    SortTraceSymm D d (st.buildSortTrace key d).2 := by
  dsimp only [DagState.buildSortTrace] at hIn ⊢
  exact (buildSortTraceAux_symm d rfl hIn).1

private theorem buildTraceCheck_sortTraceSymm
    {D : Dag WireExpr SubstExpr WordRAM.RegisterTrace.Compiler.AugFamily} {d a w : ℕ}
    {st : DagState WireExpr SubstExpr WordRAM.RegisterTrace.Compiler.AugFamily}
    (hIn : (st.buildTraceCheck d a w).1.InDag D) :
    ∃ mid srt sort, compChild? D Prod.snd (st.buildTraceCheck d a w).2 = some mid ∧
      compChild? D Prod.snd mid = some srt ∧ compChild? D Prod.snd srt = some sort ∧
      SortTraceSymm D d sort := by
  dsimp only [DagState.buildTraceCheck, DagState.buildBitonicSort] at hIn ⊢
  peel_pushes hIn => [_h1x, h2x, _h3x, h4x, _h5x, _h6x, _h7x, h8x]
  simp only [compChild?, h8x, h4x, h2x, Option.some.injEq, exists_and_left, exists_eq_left']
  exact buildSortTrace_sortTraceSymm hIn

end Cslib.Circuits.Boolean.Dag

/-! ### The sorter of the advice checker -/

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Circuits.Boolean.Dag Jobs

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)

/-- **The advice sorter is symmetric.** On every slice of `augmentedDagSlice`, the sorter below
the advice check node, of depth `d = Nat.clog 2 (adviceLen + t)`, is symmetric of depth `d`. -/
theorem augmentedDagSlice_sortTraceSymm (adviceLen base : ℕ) (addrs vals : List ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals
    let d := Nat.clog 2 (adviceLen + t)
    ∃ st, sortTraceOfAtc D (augmentedDagAdviceSubIdx t p + 12 + 39 * d) = some st ∧
      SortTraceSymm D d st := by
  obtain ⟨s₄, s₅, tc, -, htc, hatc, hIn⟩ :=
    augmentedDagSlice_traceCheck emit addr sel cmp family alu w n t p pc dst adviceLen base
      addrs vals
  dsimp only at hatc hIn ⊢
  have hIn₅ : (s₄.buildTraceCheck (Nat.clog 2 (adviceLen + t)) (w + 1 + 1) (w + 1)).1.InDag
      (augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs
        vals) := by
    rw [htc]
    exact hIn
  obtain ⟨_, _, st, h₁, h₂, h₃, hSym⟩ := buildTraceCheck_sortTraceSymm hIn₅
  rw [htc] at h₁
  have h₀ : compChild? (augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen
      base addrs vals) Prod.fst (augmentedDagAdviceSubIdx t p + 12 + 39 * Nat.clog 2
      (adviceLen + t)) = some tc := by rw [compChild?, hatc]
  exact ⟨st, by simp only [sortTraceOfAtc, h₀, h₁, h₂, h₃, Option.bind_eq_bind, Option.bind_some],
    hSym⟩

end Cslib.WordRAM.RegisterTrace.Compiler

/-! ### The advice slices of a window -/

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Boolean.Dag (sortTraceTable sortTraceTable_length countSortLeaves_eq_offset)

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)

/-- The advice rows `(base, len)` of the links that the literal window `[first, first + count)`
reads: `adviceLinkSliceRange` of the empty slice of `augmentedDagSlice` for the argument slots of
the octets `[first / 8, (first + count + 7) / 8)`. -/
@[expose] def windowLinkRange (adviceLen first count : ℕ) : ℕ × ℕ :=
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  let kLo := first / 8
  let kHi := (first + count + 7) / 8
  adviceLinkSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) adviceLen t kLo (kHi - kLo)

/-- The advice rows `(base, len)` of the gates that the literal window `[first, first + count)`
reads: `adviceGateSliceRange` of the empty slice of `augmentedDagSlice` for `count + 1` gates
from the vertex index `vertBound litBase rowLen headLen first`, less the `augmentedInputWidth`
inputs. -/
@[expose] def windowGateRange (adviceLen litBase rowLen headLen first count : ℕ) : ℕ × ℕ :=
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  let gLo := vertBound litBase rowLen headLen first - augmentedInputWidth r (w + 1) n t pc
  adviceGateSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) adviceLen t gLo (count + 1)

/-- A window of `count` literals has at most `count / 4 + 8` link rows and at most
`2 * count + 4` gate rows. -/
theorem windowRanges_len_le (adviceLen litBase rowLen headLen first count : ℕ) :
    (windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceLen first count).2 ≤
      count / 4 + 8 ∧
    (windowGateRange emit addr sel cmp family alu w n t p pc dst adviceLen litBase rowLen headLen
      first count).2 ≤ 2 * count + 4 := by
  have hle := adviceLinkSliceRange_len_le emit addr sel cmp family alu w n t p pc dst
    adviceLen 0 [] [] (first / 8) ((first + count + 7) / 8 - first / 8)
  refine ⟨?_, adviceGateSliceRange_len_le emit addr sel cmp family alu w n t p pc dst adviceLen
    0 [] [] _ (count + 1)⟩
  unfold windowLinkRange
  dsimp only at hle ⊢
  omega

/-- The table of subtree weights, counted in argument slots, of the sorter of the advice checker
of the empty slice of `augmentedDagSlice`. -/
@[expose] def windowArgTable (adviceLen : ℕ) : List (ℕ × ℕ) :=
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  let d := Nat.clog 2 (adviceLen + t)
  let st := (sortTraceOfAtc D0 (augmentedDagAdviceSubIdx t p + 12 + 39 * d)).getD 0
  sortTraceTable D0 D0.cache.arity d st

/-- The table of subtree weights, counted in gates, of the sorter of the advice checker of the
empty slice of `augmentedDagSlice`. -/
@[expose] def windowGateTable (adviceLen : ℕ) : List (ℕ × ℕ) :=
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  let d := Nat.clog 2 (adviceLen + t)
  let st := (sortTraceOfAtc D0 (augmentedDagAdviceSubIdx t p + 12 + 39 * d)).getD 0
  sortTraceTable D0 D0.cache.size d st

/-- Both tables have `Nat.clog 2 (adviceLen + t) - 1` rows. -/
theorem windowTables_length (adviceLen : ℕ) :
    (windowArgTable emit addr sel cmp family alu w n t p pc dst adviceLen).length =
        Nat.clog 2 (adviceLen + t) - 1 ∧
      (windowGateTable emit addr sel cmp family alu w n t p pc dst adviceLen).length =
        Nat.clog 2 (adviceLen + t) - 1 := by
  obtain ⟨st, hst, hsym⟩ :=
    augmentedDagSlice_sortTraceSymm emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  simp only [windowArgTable, windowGateTable, hst, Option.getD_some]
  exact ⟨sortTraceTable_length _ hsym, sortTraceTable_length _ hsym⟩

/-- **Link rows from a table.** From depth one on, the link rows of the window
`[first, first + count)` are read from `windowArgTable` with `FindLeafLoop.offset`. -/
theorem windowLinkRange_eq_offset (adviceLen : ℕ) (hd : 1 ≤ Nat.clog 2 (adviceLen + t))
    (first count : ℕ) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
    let Z := 2 ^ Nat.clog 2 (adviceLen + t) - (adviceLen + t)
    let kOff := D0.cache.arity (augmentedDagAdviceSubIdx t p - 3)
    let kLo := first / 8
    let kHi := (first + count + 7) / 8
    let tbl := windowArgTable emit addr sel cmp family alu w n t p pc dst adviceLen
    let base := min adviceLen (2 * (WordRAM.FindLeafLoop.offset tbl (kLo - kOff + 1) - 2) - Z)
    let hiRow := min adviceLen (2 * WordRAM.FindLeafLoop.offset tbl (kLo + (kHi - kLo) - kOff) - Z)
    windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceLen first count =
      (base, hiRow - base) := by
  obtain ⟨st, hst, hsym⟩ :=
    augmentedDagSlice_sortTraceSymm emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  simp only [windowLinkRange, adviceLinkSliceRange, adviceSliceRange, windowArgTable, hst,
    Option.getD_some, Circuits.Boolean.Dag.findLeafForArg, countSortLeaves_eq_offset _ _ hd hsym]

/-- **Gate rows from a table.** From depth one on, the gate rows of the window
`[first, first + count)` are read from `windowGateTable` with `FindLeafLoop.offset`. -/
theorem windowGateRange_eq_offset (adviceLen : ℕ) (hd : 1 ≤ Nat.clog 2 (adviceLen + t))
    (litBase rowLen headLen first count : ℕ) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
    let Z := 2 ^ Nat.clog 2 (adviceLen + t) - (adviceLen + t)
    let gOff := D0.cache.size (augmentedDagAdviceSubIdx t p - 3) + 2
    let gLo := vertBound litBase rowLen headLen first - augmentedInputWidth r (w + 1) n t pc
    let tbl := windowGateTable emit addr sel cmp family alu w n t p pc dst adviceLen
    let base := min adviceLen (2 * (WordRAM.FindLeafLoop.offset tbl (gLo - gOff + 1) - 1) - Z)
    let hiRow := min adviceLen (2 * WordRAM.FindLeafLoop.offset tbl (gLo + (count + 1) - gOff) - Z)
    windowGateRange emit addr sel cmp family alu w n t p pc dst adviceLen litBase rowLen headLen
      first count = (base, hiRow - base) := by
  obtain ⟨st, hst, hsym⟩ :=
    augmentedDagSlice_sortTraceSymm emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  simp only [windowGateRange, adviceGateSliceRange, adviceSliceRange, windowGateTable, hst,
    Option.getD_some, Circuits.Boolean.Dag.findLeafForGate, countSortLeaves_eq_offset _ _ hd hsym]

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
