/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Program
public import CslibFrontier.Computability.WordRAM.Realization.While
public import CslibFrontier.Foundations.Data.Nat.PairSwap
import CslibFrontier.Tactic.Realize

/-!
# A program that tightens a constraint and visits only what changes

This is the program for `IncrementalPathConsistency.tightenLocal`, with the certificate that it
compiles to a fixed word-RAM program. Numbers have the codes of `Signed.encode`, and `1` stands for
`⊤`.

Every edge of the graph is stored once, as the two arcs `2 k` and `2 k + 1`. Every vertex has a list
of the arcs into it from vertices visited in full, and there is a stack of arcs for every length of
these lists. The next vertex is the head of an arc from the highest nonempty stack. A vertex that
was visited in the meantime is skipped. The workspace is not cleared: cells that were never written
hold `0`, and the codes of the stored distances are changed so that `0` stands for `⊤`.
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.ConstraintTightening
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.ForMathlib.Nat (pairSwap)
open EntryRemoval (cle cadd leP addP)

/-- The number of vertices and the number of edges, which determine the addresses of all arrays. -/
structure Lay where
  /-- The number of vertices. -/
  n : ℕ
  /-- The number of edges. -/
  m : ℕ

/-- The first cell of the offsets of the vertices in the array of arcs. -/
@[wram_arith] abbrev Lay.off (_ : Lay) := 3
/-- The first cell of the arcs, sorted by their tails. -/
@[wram_arith] abbrev Lay.arcs (l : Lay) := 4 + l.n
/-- The first cell of the tails of the arcs. -/
@[wram_arith] abbrev Lay.tail (l : Lay) := l.arcs + 2 * l.m
/-- The cell of the new bound, and later of the length of the output. -/
@[wram_arith] abbrev Lay.bound (l : Lay) := l.tail + 2 * l.m
/-- The cell of the arc with the new bound, and later of the first output word. -/
@[wram_arith] abbrev Lay.arc (l : Lay) := l.bound + 1
/-- The first cell of the entries of the network, by arcs. -/
@[wram_arith] abbrev Lay.wt (l : Lay) := l.bound + 2
/-- The first cell of the marks of the visited vertices, where the workspace starts. -/
@[wram_arith] abbrev Lay.mark (l : Lay) := l.wt + 2 * l.m
/-- The first cell of the lengths of the lists. -/
@[wram_arith] abbrev Lay.cnt (l : Lay) := l.mark + l.n
/-- The first cell of the distances to `a`. -/
@[wram_arith] abbrev Lay.toA (l : Lay) := l.cnt + l.n
/-- The first cell of the distances from `b`. -/
@[wram_arith] abbrev Lay.fromB (l : Lay) := l.toA + l.n
/-- The first cell of the lists. -/
@[wram_arith] abbrev Lay.lst (l : Lay) := l.fromB + l.n
/-- The first cell of the stacks. -/
@[wram_arith] abbrev Lay.stk (l : Lay) := l.lst + l.n
/-- The first cell of the links of the lists. -/
@[wram_arith] abbrev Lay.lstNext (l : Lay) := l.stk + l.n + 1
/-- The first cell of the links of the stacks. -/
@[wram_arith] abbrev Lay.stkNext (l : Lay) := l.lstNext + 2 * l.m
/-- A scratch cell, the last one of the workspace. -/
@[wram_arith] abbrev Lay.scratch (l : Lay) := l.stkNext + 2 * l.m
/-- The number of cells of the workspace. -/
@[wram_arith] abbrev Lay.size (l : Lay) := 6 * l.n + 4 * l.m + 2

/-- A layout as two words, so that it can be an argument of a call. -/
word_enc_structure layWords : Lay where
  n : wordWords, m : wordWords

instance : WordEncoding Lay := ⟨2, layWords⟩

/-- Exchanges the codes `0` of `0` and `1` of `⊤`. -/
def swapTop (x : ℕ) : ℕ := if x = 0 then 1 else if x = 1 then 0 else x

/-- The arc in the other direction. -/
def revP (j : ℕ) : Memory.Prog ℕ := pure (pairSwap j)

/-- `swapTop` as a call. -/
def swapTopP (x : ℕ) : Memory.Prog ℕ := pure (swapTop x)

/-- The lower one of a stored distance `d` and `x + y`, as a stored distance. -/
def relaxP (q : ℕ × ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let (c, d, x, y) := q
  let v ← addP c x y
  let u ← swapTopP d
  let r ← leP u v
  if r = 1 then pure d else swapTopP v

theorem relaxP_eq (c d x y : ℕ) :
    relaxP (c, d, x, y) = Memory.write c (x + y + 1) >>= fun _ =>
      pure (if cle (swapTop d) (cadd x y) = 1 then d else swapTop (cadd x y)) := by
  simp only [relaxP, EntryRemoval.addP_eq, swapTopP, leP, bind_assoc, pure_bind, apply_ite]

/-- `addP` twice. -/
def add3P (c x y z : ℕ) : Memory.Prog ℕ := do
  let u ← addP c x y
  addP c u z

/-- Lowers the entry of the arc `j` to `x + c + y`. The result is `1` if it changes, and `ch`
otherwise. -/
def lower (q : Lay × ℕ × ℕ × ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let (l, c, j, x, y, ch) := q
  let w ← Memory.read (l.wt + j)
  let v ← add3P l.scratch x c y
  let r ← leP w v
  if r = 1 then pure ch else do
    Memory.write (l.wt + j) v
    pure 1

/-- Takes the first arc off the list of the vertex `v`, which has the distances `x` and `y`, and
lowers both entries for it. The result says whether an entry has changed so far. -/
def compareStep (q : ((Lay × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((l, c, v, x, y), _), ch) := q
  let e ← Memory.read (l.lst + v)
  if e = 0 then pure ch else do
    let j := e - 1
    let e' ← Memory.read (l.lstNext + j)
    Memory.write (l.lst + v) e'
    let u ← Memory.read (l.tail + j)
    let xu ← Memory.read (l.toA + u)
    let yu ← Memory.read (l.fromB + u)
    let xu ← swapTopP xu
    let yu ← swapTopP yu
    let i ← revP j
    let ch' ← lower (l, c, j, xu, y, ch)
    lower (l, c, i, x, yu, ch')

/-- Puts the arc `j` on the list of its head `u` and on the stack for the new length. The result is
the largest length so far. -/
def link (q : Lay × ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let (l, j, u, top) := q
  let e ← Memory.read (l.lst + u)
  Memory.write (l.lstNext + j) e
  Memory.write (l.lst + u) (j + 1)
  let k ← Memory.read (l.cnt + u)
  Memory.write (l.cnt + u) (k + 1)
  let e' ← Memory.read (l.stk + (k + 1))
  Memory.write (l.stkNext + j) e'
  Memory.write (l.stk + (k + 1)) (j + 1)
  if top < k + 1 then pure (k + 1) else pure top

/-- Passes the distances `x` and `y` of a vertex on along the arc at the position `o + i`, if its
head has not been visited. -/
def passStep (q : ((Lay × ℕ × ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((l, o, x, y), i), top) := q
  let j ← Memory.read (l.arcs + (o + i))
  let i ← revP j
  let u ← Memory.read (l.tail + i)
  let t ← Memory.read (l.mark + u)
  if t = 1 then pure top else do
    let w ← Memory.read (l.wt + i)
    let d ← Memory.read (l.toA + u)
    let d ← relaxP (l.scratch, d, w, x)
    Memory.write (l.toA + u) d
    let w ← Memory.read (l.wt + j)
    let d ← Memory.read (l.fromB + u)
    let d ← relaxP (l.scratch, d, y, w)
    Memory.write (l.fromB + u) d
    link (l, j, u, top)

/-- Visits `v`. If `ch = 1`, the visit is a full one in any case. -/
def visitP (q : Lay × ℕ × ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let (l, c, v, ch, top) := q
  Memory.write (l.mark + v) 1
  let k ← Memory.read (l.cnt + v)
  let x ← Memory.read (l.toA + v)
  let y ← Memory.read (l.fromB + v)
  let x ← swapTopP x
  let y ← swapTopP y
  let ch' ← forRangeFoldProg compareStep (l, c, v, x, y) k ch
  if ch' = 1 then do
    let o ← Memory.read (l.off + v)
    let o' ← Memory.read (l.off + (v + 1))
    if o < o' then forRangeFoldProg passStep (l, o, x, y) (o' - o) top else pure top
  else pure top

/-- One round: goes one stack down, or takes an arc from the stack `top` and visits its head, unless
it was visited before. -/
def roundP (q : (Lay × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((l, c), top) := q
  let e ← Memory.read (l.stk + top)
  if e = 0 then pure (top - 1) else do
    let j := e - 1
    let e' ← Memory.read (l.stkNext + j)
    Memory.write (l.stk + top) e'
    let i ← revP j
    let u ← Memory.read (l.tail + i)
    let t ← Memory.read (l.mark + u)
    if t = 1 then pure top else visitP (l, c, u, 0, top)

/-- A bound for the number of rounds. It is not computed. -/
def rounds (l : Lay) : ℕ := 4 * l.m + l.n + 1

/-- The visits of `a` and `b`. -/
def startP (q : Lay × ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let (l, c, a, b) := q
  Memory.write (l.toA + a) 1
  Memory.write (l.fromB + b) 1
  let top ← visitP (l, c, a, 1, 0)
  visitP (l, c, b, 0, top)

/-- All visits. -/
def searchP (q : Lay × ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let (l, c, _) := q
  let top ← startP q
  let _ ← boundedWhile (fun _ top => 1 < top) roundP (l, c) (rounds l) top
  pure ()

/-- Tightens the bound of an arc. The output is `0` if the network becomes inconsistent, and
otherwise `1` and the entries. -/
def tightenProg (q : ℕ × ℕ) : Memory.Prog ℕ := do
  let l : Lay := ⟨q.1, q.2⟩
  let _ ← Memory.allocDirty l.size
  let c ← Memory.read l.bound
  let j ← Memory.read l.arc
  let i ← revP j
  let w' ← Memory.read (l.wt + i)
  let s ← addP l.scratch c w'
  let r ← leP 0 s
  if r = 1 then do
    let w ← Memory.read (l.wt + j)
    let a ← Memory.read (l.tail + j)
    let b ← Memory.read (l.tail + i)
    let r ← leP c w
    if r = 1 then searchP (l, c, a, b) else pure ()
    Memory.write l.bound (2 * l.m + 1)
    Memory.write l.arc 1
    pure l.bound
  else do
    Memory.write l.bound 1
    Memory.write l.arc 0
    pure l.bound

/-! ### Certificates -/

open EntryRemoval (realizes_leP realizes_addP)

local macro "unpack_hv" : tactic => `(tactic|
  simp_all only [ite_true, ite_false, and_self, true_and, and_false, false_and,
    ne_eq, not_false_eq_true, not_true_eq_false, true_implies,
    StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift_bind',
    StateTransitionSpec.runClient_lift, StateTransitionSpec.validHistory_cons,
    StateTransitionSpec.stepFn, Memory.read, Memory.write, Memory.step_read,
    Memory.step_write, Memory.valid])

local macro "cert_close" : tactic => `(tactic| (
  try simp only [add3P, relaxP_eq, revP, swapTopP, leP, EntryRemoval.addP_eq, bind_assoc, pure_bind,
    client_simps] at *
  try unpack_hv
  try (have := ‹Memory.WellFormed _ _›.frontier_fits; grind [Fits, pairSwap])))

private theorem realizes_revP : Realizes .exact revP
    WordEncoding.encode WordEncoding.encode (fun w j _ => Fits w 4 ∧ Fits w (j + 1))
    (fun _ _ => 0) := by
  unfold revP pairSwap
  realize with hv
  all_goals grind [Fits]

private theorem realizes_swapTopP : Realizes .exact swapTopP
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold swapTopP swapTop
  realize with hv
  all_goals cert_close

private theorem realizes_relaxP : Realizes .exact relaxP
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold relaxP
  realize [realizes_addP, realizes_swapTopP, realizes_leP]
  all_goals exact h.of_le (by omega)

private theorem realizes_add3P : Realizes .exact
    (fun q : ℕ × ℕ × ℕ × ℕ => add3P q.1 q.2.1 q.2.2.1 q.2.2.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold add3P
  realize [realizes_addP] with hv
  cert_close

private theorem realizes_lower : Realizes .exact lower
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold lower
  realize [realizes_add3P, realizes_leP] with hv
  all_goals cert_close

private theorem realizes_compareStep : Realizes .exact compareStep
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold compareStep
  realize [realizes_lower, realizes_revP, realizes_swapTopP] with hv
  all_goals cert_close

private theorem realizes_link : Realizes .exact link
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold link
  realize with hv
  all_goals cert_close

private theorem realizes_passStep : Realizes .exact passStep
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold passStep
  realize [realizes_link, realizes_relaxP, realizes_revP] with hv
  all_goals cert_close

private theorem query_compareStep (x) (s : Memory.State) : 1 ≤ memoryCost (compareStep x) s := by
  unfold compareStep
  exact one_le_memoryCost_bind_left le_rfl

private theorem query_passStep (x) (s : Memory.State) : 1 ≤ memoryCost (passStep x) s := by
  unfold passStep
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_compare_loop :
    Realizes .exact (fun (((env, n), init) : ((Lay × ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) =>
      forRangeFoldProg compareStep env n init)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_compareStep fun x _ => query_compareStep x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem realizes_pass_loop :
    Realizes .exact (fun (((env, n), init) : ((Lay × ℕ × ℕ × ℕ) × ℕ) × ℕ) =>
      forRangeFoldProg passStep env n init)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_passStep fun x _ => query_passStep x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem realizes_visitP : Realizes .exact visitP
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold visitP
  realize [realizes_compare_loop, realizes_pass_loop, realizes_swapTopP] with hv
  all_goals cert_close

private theorem realizes_roundP : Realizes .exact roundP
    WordEncoding.encode WordEncoding.encode (fun w q _ => Fits w 4 ∧ 1 ≤ q.2) (fun _ _ => 0) := by
  unfold roundP
  realize [realizes_visitP, realizes_revP] with hv
  all_goals obtain ⟨h, h₁⟩ := h
  all_goals cert_close

private theorem query_roundP (x) (s : Memory.State) : 1 ≤ memoryCost (roundP x) s := by
  unfold roundP
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_startP : Realizes .exact startP
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold startP
  realize [realizes_visitP] with hv
  all_goals cert_close

/-- The condition for `searchP`: a word has at least three bits, and the search ends within
`rounds` rounds. -/
def SearchSafe (w : ℕ) (q : Lay × ℕ × ℕ × ℕ) (s : Memory.State) : Prop :=
  let (l, c, _) := q
  Fits w 4 ∧ whileSafe (fun _ top => 1 < top) roundP (fun w q _ => Fits w 4 ∧ 1 ≤ q.2) w
    (l, c) (rounds l) ((Memory.spec 0).clientResult s (startP q))
    ((Memory.spec 0).clientState s (startP q))

private theorem realizes_searchP : Realizes .exact searchP
    WordEncoding.encode WordEncoding.encode SearchSafe (fun _ _ => 0) := by
  unfold searchP
  realize [realizes_startP, realizes_roundP, query_roundP]
  all_goals first | exact h.1 | exact fun _ => h.2 | exact h.1.of_le (by omega)

/-- The memory after the check for inconsistency. -/
def checked (l : Lay) (s : Memory.State) : Memory.State :=
  ⟨Function.update s.mem l.scratch (s.mem l.bound + s.mem (l.wt + pairSwap (s.mem l.arc)) + 1),
    s.frontier + l.size⟩

/-- The condition for `tightenProg`: if there is a search, it meets its condition. -/
def TightenSafe (w : ℕ) (q : ℕ × ℕ) (s : Memory.State) : Prop :=
  let l : Lay := ⟨q.1, q.2⟩
  let c := s.mem l.bound
  let j := s.mem l.arc
  Fits w 4 ∧ Fits w (s.frontier + l.size) ∧
    (cle 0 (cadd c (s.mem (l.wt + pairSwap j))) = 1 → cle c ((checked l s).mem (l.wt + j)) = 1 →
      SearchSafe w (l, c, (checked l s).mem (l.tail + j), (checked l s).mem (l.tail + pairSwap j))
        (checked l s))

theorem realizes_tightenProg : Realizes .exact tightenProg
    WordEncoding.encode WordEncoding.encode TightenSafe (fun _ _ => 0) := by
  unfold tightenProg
  realize [realizes_searchP, realizes_addP, realizes_revP, realizes_leP] with hv
  all_goals obtain ⟨h, h₁, h₂⟩ := h
  all_goals cert_close
  exact h₂ ‹_›

end Cslib.Algorithms.WordRAM.ConstraintTightening
