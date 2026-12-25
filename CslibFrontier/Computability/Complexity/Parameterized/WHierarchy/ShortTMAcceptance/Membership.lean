/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.ShortTMAcceptance.Defs
public import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.XP
import CslibFrontier.Computability.Complexity.Problems.Clique.OfAdj
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.SingleTape
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Tactic.PolyTime

/-!
# `ShortTMAcceptance` is in `W[1]`

This module reduces `Cslib.Complexity.ShortTMAcceptance` to `Cslib.Complexity.Clique` in fpt time
(`ShortTMAcceptance.fptReducible_Clique`), placing `ShortTMAcceptance` in `W[1]`
(`ShortTMAcceptance_mem_W`) and hence in `XP` (`ShortTMAcceptance_mem_XP`).

## Proof idea

Given `(M, x, k)`, if `M.start ∈ M.accept` the reduction emits the trivial yes-instance
`(∅, 0)`; otherwise, if `k = 0`, it emits the trivial no-instance `(∅, 1)`. For `k ≥ 1` and
`M.start ∉ M.accept`, acceptance within `k` steps is equivalent to an accepting run of some length
`1 ≤ m ≤ k`.

Instead of a full `O(k ^ 2)`-slot space-time tableau, the graph has `k` time slots
`t ∈ {0, …, k - 1}` and target clique size `k`. Each vertex for slot `t` is either:

* an *active* step `(t, h, p, r)` claiming that step `t` fires rule `r ∈ M.transitions` with the
  head at shifted coordinate `h` (representing tape cell `(h : ℤ) - k`, with `1 ≤ h ≤ 2 * k`), and
  that `p ≤ t` is the most recent earlier step visiting `h` (with `p = t` meaning a first visit);
* an *idle* post-acceptance padding vertex at slot `t > 0`.

Unary validity checks fix `h = k` and `r.state = M.start` at `t = 0`, require
`r.nextState ∈ M.accept` if `t + 1 = k`, and require `r.read` to match the initial tape cell at `h`
when `p = t`. Pairwise edges are oriented from smaller to larger `t`, forcing one vertex per slot:
idle slots remain idle; the transition from an active slot `t` to an idle slot `t + 1` requires
`r.nextState ∈ M.accept`; consecutive active slots agree on control state and shifted head move; and
for active slots `s < t`, slot `s` must avoid `h_t` when `p_t = t` or `p_t < s`, while at `s = p_t`
it must satisfy `h_s = h_t` and `r_t.read = r_s.write`. Thus the target clique size is at most
`max k 1`.

Because `k = a.steps` is encoded in binary, the reduction computes `k.size` in unary, pads the
input by `2 ^ k.size` in unary (`ComputableInPolyTime.exists_computableInO_pad`), recovers `k` in
unary as `min (2 ^ k.size) k`, and builds the graph in polynomial time in the padded input. This
yields a multi-tape running time and workspace of `O(2 ^ (D * k.size) * (|enc a| + 1) ^ D)` (where
`2 ^ k.size ≤ 2 * k + 1`), hence `ComputableInFPTTime`.

This is an independent formulation of the membership half of the classical `W[1]`-completeness of
short single-tape nondeterministic Turing machine acceptance under the library's `FPTReducible`
convention; see [DowneyFellows1999] and [FlumGrohe2006] for background (no specific theorem or
section locators are asserted).

## Main definitions

* `Cslib.Complexity.ShortTMAcceptance.toClique`: the fpt-reduction from `ShortTMAcceptance` to
  `Clique`.

## Main results

* `Cslib.Complexity.ShortTMAcceptance.toClique_mem_Clique_iff`: correctness of `toClique`.
* `Cslib.Complexity.ShortTMAcceptance.toClique_m_le`: the target clique size is at most
  `max a.steps 1`.
* `Cslib.Complexity.ShortTMAcceptance.computableInFPTTime_toClique`: `toClique` is computable in
  fpt time.
* `Cslib.Complexity.ShortTMAcceptance.fptReducible_Clique`: `ShortTMAcceptance` fpt-reduces to
  `Clique`.
* `Cslib.Complexity.ShortTMAcceptance_mem_W`: `ShortTMAcceptance ∈ W 1`.
* `Cslib.Complexity.ShortTMAcceptance_mem_XP`: `ShortTMAcceptance ∈ XP`.

## References

* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*][FlumGrohe2006]
-/

public section

namespace Cslib.Complexity

open Cslib.Computability.Turing.SingleTape (Cfg)
open Relation Turing.MultiTapeTM

namespace ShortTMAcceptance

/-! ### Graph construction -/

/-- A vertex of the reduction graph: one active or idle choice at time slot `time`. -/
private structure StepVertex where
  /-- Time slot in `0 .. k - 1`. -/
  time : ℕ
  /-- Shifted head position representing cell `(head : ℤ) - k` (unused when idle). -/
  head : ℕ
  /-- Most recent earlier step visiting `head`, or `time` on a first visit (unused when idle). -/
  prev : ℕ
  /-- `true` for a fired transition, `false` for post-acceptance padding. -/
  active : Bool
  /-- The fired transition rule (dummy when idle). -/
  rule : SingleTapeNTMTransition
  deriving DecidableEq

/-- Placeholder transition stored in idle vertices. -/
private def dummyRule : SingleTapeNTMTransition := ⟨0, none, 0, none, .zero⟩

/-- Shift a natural-number head coordinate by a `SignType` move (exact whenever `1 ≤ h`). -/
private def moveNat (h : ℕ) (d : SignType) : ℕ :=
  if decide (d = .neg) then h - 1 else if decide (d = .pos) then h + 1 else h

private theorem natCast_moveNat {h : ℕ} (hh : 1 ≤ h) (d : SignType) :
    (moveNat h d : ℤ) = (h : ℤ) + (d : ℤ) := by
  cases d <;> simp [moveNat, SignType.cast]
  omega

/-- Initial tape cell at shifted coordinate `h` (representing `(h : ℤ) - k`). -/
private def initCell (x : List ℕ) (k h : ℕ) : Option ℕ :=
  if decide (h < k) then none else (x.map some).getD (h - k) none

private theorem initCell_eq_tapeOfList (x : List ℕ) (k h : ℕ) :
    initCell x k h = _root_.Turing.tapeOfList x ((h : ℤ) - k) := by
  by_cases hlt : h < k
  · have hneg : (h : ℤ) - k = Int.negSucc (k - h - 1) := by omega
    simp [initCell, hlt, hneg]
  · have hnat : (h : ℤ) - k = ((h - k : ℕ) : ℤ) := by omega
    simp only [initCell, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hnat,
      _root_.Turing.tapeOfList_ofNat, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases x[h - k]? <;> rfl

/-- Unary validity condition for an active vertex `(t, h, p, r)`. -/
private def validActive (M : SingleTapeNTMDesc) (x : List ℕ) (k t h p : ℕ)
    (r : SingleTapeNTMTransition) : Bool :=
  decide (1 ≤ h) &&
    (!decide (t = 0) || (decide (h = k) && decide (r.state = M.start))) &&
    (!decide (t + 1 = k) || decide (r.nextState ∈ M.accept)) &&
    (!decide (p = t) || decide (r.read = initCell x k h))

/-- All candidate vertices for step bound `k`. -/
private def vertices (M : SingleTapeNTMDesc) (x : List ℕ) (k : ℕ) : List StepVertex :=
  ((List.range k).flatMap fun t =>
    (List.range (2 * k + 1)).flatMap fun h =>
      (List.range (t + 1)).flatMap fun p =>
        (M.transitions.filter fun r => validActive M x k t h p r).map fun r =>
          ⟨t, h, p, true, r⟩) ++
  (((List.range k).filter fun t => decide (0 < t)).map fun t =>
    ⟨t, 0, 0, false, dummyRule⟩)

/-- Pairwise compatibility between two active vertices with `v.time < w.time`. -/
private def activeCompat (v w : StepVertex) : Bool :=
  (!decide (v.time + 1 = w.time) ||
      (decide (w.rule.state = v.rule.nextState) &&
        decide (w.head = moveNat v.head v.rule.move))) &&
    (!decide (w.prev = w.time) || !decide (v.head = w.head)) &&
    (!decide (v.time = w.prev) ||
      (decide (v.head = w.head) && decide (w.rule.read = v.rule.write))) &&
    (!decide (w.prev < v.time) || !decide (v.head = w.head))

/-- Directed adjacency from an earlier time slot `v` to a later time slot `w`. -/
private def vadj (M : SingleTapeNTMDesc) (v w : StepVertex) : Bool :=
  decide (v.time < w.time) &&
    if v.active then
      if w.active then activeCompat v w
      else !decide (v.time + 1 = w.time) || decide (v.rule.nextState ∈ M.accept)
    else !w.active

/-- Build the `Clique` instance for `(M, x)` and an explicit step bound `k`. -/
private def toCliqueAux (M : SingleTapeNTMDesc) (x : List ℕ) (k : ℕ) : CliqueInstance :=
  if decide (M.start ∈ M.accept) then ⟨⟨[], []⟩, 0⟩
  else if decide (k = 0) then ⟨⟨[], []⟩, 1⟩
  else ⟨Graph.ofAdj (vertices M x k) (vadj M), k⟩

/-- **Reduction from `ShortTMAcceptance` to `Clique`.** Maps `(M, x, k)` to a `Clique` instance of
target size at most `max k 1` whose `k`-cliques (when `M.start ∉ M.accept` and `k ≥ 1`) select one
active transition (with shifted head position and last-visit step) or idle padding step per time
slot `0, …, k - 1`. -/
def toClique (a : ShortTMAcceptanceInstance) : CliqueInstance :=
  toCliqueAux a.machine a.input a.steps

/-- The target clique size of `toClique a` is at most `max a.steps 1`. -/
theorem toClique_m_le (a : ShortTMAcceptanceInstance) :
    (toClique a).m ≤ max a.steps 1 := by
  simp only [toClique, toCliqueAux]
  split_ifs <;> simp

/-! ### Shared trace-tape helpers -/

/-- Head position after applying the first `t` rules of `rs` starting from `0`. -/
private def tracePos (rs : ℕ → SingleTapeNTMTransition) : ℕ → ℤ
  | 0 => 0
  | t + 1 => tracePos rs t + (rs t).move

/-- Tape contents after applying the first `t` rules of `rs` to `Turing.tapeOfList x`. -/
private def traceTape (x : List ℕ) (rs : ℕ → SingleTapeNTMTransition) : ℕ → ℤ → Option ℕ
  | 0 => _root_.Turing.tapeOfList x
  | t + 1 => Function.update (traceTape x rs t) (tracePos rs t) (rs t).write

/-- Configuration after applying the first `t` rules of `rs` from `Cfg.mk₁ q₀ x`. -/
private def traceCfg (q₀ : ℕ) (x : List ℕ) (rs : ℕ → SingleTapeNTMTransition) : ℕ → Cfg ℕ ℕ
  | 0 => Cfg.mk₁ q₀ x
  | t + 1 => (rs t).apply (traceCfg q₀ x rs t)

private theorem traceCfg_represents (q₀ : ℕ) (x : List ℕ) (rs : ℕ → SingleTapeNTMTransition)
    (t : ℕ) : (traceCfg q₀ x rs t).tape.Represents (traceTape x rs t) (tracePos rs t) := by
  induction t with
  | zero => exact represents_tapeOfList x
  | succ t ih => exact ih.step (some (rs t).write, (rs t).move)

private theorem tracePos_bounds (rs : ℕ → SingleTapeNTMTransition) (t : ℕ) :
    -(t : ℤ) ≤ tracePos rs t ∧ tracePos rs t ≤ (t : ℤ) := by
  induction t with
  | zero => simp [tracePos]
  | succ t ih =>
    simp only [tracePos]
    cases (rs t).move <;> simp [SignType.cast] <;> omega

private theorem traceTape_eq_of_ne (x : List ℕ) (rs : ℕ → SingleTapeNTMTransition)
    {a b : ℕ} (hab : a ≤ b) {z : ℤ} (hne : ∀ u, a ≤ u → u < b → tracePos rs u ≠ z) :
    traceTape x rs b z = traceTape x rs a z := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · rw [traceTape, Function.update_of_ne (hne b (by omega) (by omega)).symm]
      exact ih (by omega) fun u hau hub => hne u hau (by omega)

private theorem traceTape_eq_initCell (x : List ℕ) (rs : ℕ → SingleTapeNTMTransition)
    (k t : ℕ) (h : ℕ → ℕ) (hpos : ∀ u ≤ t, tracePos rs u = (h u : ℤ) - k)
    (hne : ∀ u < t, h u ≠ h t) :
    traceTape x rs t (tracePos rs t) = initCell x k (h t) := by
  rw [initCell_eq_tapeOfList, ← hpos t le_rfl, traceTape_eq_of_ne x rs (Nat.zero_le t), traceTape]
  intro u _ hut
  have := hne u hut
  have := hpos u hut.le
  have := hpos t le_rfl
  omega

private theorem traceTape_eq_write (x : List ℕ) (rs : ℕ → SingleTapeNTMTransition)
    (k p t : ℕ) (h : ℕ → ℕ) (hlt : p < t)
    (hpos : ∀ u ≤ t, tracePos rs u = (h u : ℤ) - k)
    (heq : h p = h t) (hne : ∀ u, p < u → u < t → h u ≠ h t) :
    traceTape x rs t (tracePos rs t) = (rs p).write := by
  have hp := hpos p hlt.le
  have ht := hpos t le_rfl
  rw [traceTape_eq_of_ne x rs (a := p + 1) hlt, traceTape,
    show tracePos rs p = tracePos rs t by omega, Function.update_self]
  intro u hpu hut
  have := hne u hpu hut
  have := hpos u hut.le
  omega

private theorem vadj_self (M : SingleTapeNTMDesc) (v : StepVertex) : vadj M v v = false := by
  simp [vadj]

private theorem validActive_eq_true_iff {M : SingleTapeNTMDesc} {x : List ℕ} {k t h p : ℕ}
    {r : SingleTapeNTMTransition} :
    validActive M x k t h p r = true ↔
      1 ≤ h ∧ (t = 0 → h = k ∧ r.state = M.start) ∧
        (t + 1 = k → r.nextState ∈ M.accept) ∧ (p = t → r.read = initCell x k h) := by
  simp only [validActive, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, imp_iff_not_or, and_assoc]

private theorem activeCompat_eq_true_iff {v w : StepVertex} :
    activeCompat v w = true ↔
      (v.time + 1 = w.time → w.rule.state = v.rule.nextState ∧
          w.head = moveNat v.head v.rule.move) ∧
        (w.prev = w.time → v.head ≠ w.head) ∧
        (v.time = w.prev → v.head = w.head ∧ w.rule.read = v.rule.write) ∧
        (w.prev < v.time → v.head ≠ w.head) := by
  simp only [activeCompat, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, imp_iff_not_or, and_assoc]

private theorem mem_vertices_iff {M : SingleTapeNTMDesc} {x : List ℕ} {k : ℕ} {v : StepVertex} :
    v ∈ vertices M x k ↔
      (v.active = true ∧ v.time < k ∧ v.head < 2 * k + 1 ∧ v.prev ≤ v.time ∧
        v.rule ∈ M.transitions ∧ validActive M x k v.time v.head v.prev v.rule = true) ∨
      (v.active = false ∧ v.time < k ∧ 0 < v.time ∧ v.head = 0 ∧ v.prev = 0 ∧
        v.rule = dummyRule) := by
  rcases v with ⟨t, h, p, act, r⟩
  simp only [vertices, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq, StepVertex.mk.injEq]
  constructor
  · rintro (⟨_, ht, _, hh, _, hp, _, ⟨hr, hv⟩, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨_, ⟨ht, hpos⟩, rfl, rfl, rfl, rfl, rfl⟩)
    · exact .inl ⟨rfl, ht, hh, Nat.lt_succ_iff.mp hp, hr, hv⟩
    · exact .inr ⟨rfl, ht, hpos, rfl, rfl, rfl⟩
  · rintro (⟨rfl, ht, hh, hp, hr, hv⟩ | ⟨rfl, ht, hpos, rfl, rfl, rfl⟩)
    · exact .inl ⟨t, ht, h, hh, p, Nat.lt_succ_iff.mpr hp, r, ⟨hr, hv⟩, rfl, rfl, rfl, rfl, rfl⟩
    · exact .inr ⟨t, ⟨ht, hpos⟩, rfl, rfl, rfl, rfl, rfl⟩

private theorem active_slot_spec {M : SingleTapeNTMDesc} {x : List ℕ} {k t : ℕ} {v : StepVertex}
    (hv : v ∈ vertices M x k ∧ v.time = t) (ha : v.active = true) :
    v.prev ≤ t ∧ v.rule ∈ M.transitions ∧ validActive M x k t v.head v.prev v.rule = true := by
  rcases mem_vertices_iff.mp hv.1 with ⟨_, _, _, hp, hr, hva⟩ | ⟨hf, _⟩
  · exact ⟨hv.2 ▸ hp, hr, hv.2 ▸ hva⟩
  · simp [ha] at hf

/-! ### Completeness: accepting run to clique -/

private theorem exists_trace_of_relatesInSteps (M : SingleTapeNTMDesc) (x : List ℕ) :
    ∀ {m : ℕ} {c : Cfg ℕ ℕ}, RelatesInSteps M.Step (Cfg.mk₁ M.start x) c m →
      ∃ rs : ℕ → SingleTapeNTMTransition, traceCfg M.start x rs m = c ∧
        ∀ t < m, rs t ∈ M.transitions ∧ (rs t).state = (traceCfg M.start x rs t).state ∧
          (rs t).read = (traceCfg M.start x rs t).tape.head
  | 0, _, h => ⟨fun _ => dummyRule, h.zero, fun _ ht => by omega⟩
  | m + 1, _, h => by
    obtain ⟨c₁, hrun, r, hr, hs, hread, rfl⟩ := h.succ
    obtain ⟨rs, hcm, hrs⟩ := exists_trace_of_relatesInSteps M x hrun
    let rs' : ℕ → SingleTapeNTMTransition := fun t => if t = m then r else rs t
    have hagree : ∀ t ≤ m, traceCfg M.start x rs' t = traceCfg M.start x rs t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih => simp [traceCfg, rs', show t ≠ m by omega, ih (by omega)]
    refine ⟨rs', by simp [traceCfg, rs', hagree m le_rfl, hcm], fun t ht => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
    · simp [rs', hagree t le_rfl, hcm, hr, hs, hread]
    · simpa [rs', show t ≠ m by omega, hagree t hlt.le] using hrs t hlt

/-- Last step before `t` visiting the same shifted head position, or `t` if none exists. -/
private def lastVisit (h : ℕ → ℕ) (t : ℕ) : ℕ :=
  let S := (Finset.range t).filter fun s => h s = h t
  if hne : S.Nonempty then S.max' hne else t

private theorem lastVisit_spec (h : ℕ → ℕ) (t : ℕ) :
    lastVisit h t ≤ t ∧
      (lastVisit h t = t → ∀ s < t, h s ≠ h t) ∧
      (lastVisit h t < t → h (lastVisit h t) = h t ∧ ∀ u, lastVisit h t < u → u < t →
        h u ≠ h t) := by
  dsimp only [lastVisit]
  set S := (Finset.range t).filter fun s => h s = h t
  split_ifs with hne
  · have hmem := Finset.mem_filter.mp (S.max'_mem hne)
    have hlt : S.max' hne < t := Finset.mem_range.mp hmem.1
    refine ⟨hlt.le, fun heq => by omega, fun _ => ⟨hmem.2, fun u hpu hut hu => ?_⟩⟩
    have : u ≤ S.max' hne := S.le_max' u (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hut, hu⟩)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨le_rfl, fun _ s hs hsh => ?_, fun hlt => by omega⟩
    have : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hsh⟩
    simp [hne] at this

/-- Shifted natural-number head position along a rule trace for step bound `k`. -/
private def shiftedHead (rs : ℕ → SingleTapeNTMTransition) (k t : ℕ) : ℕ :=
  (tracePos rs t + k).toNat

private theorem shiftedHead_spec (rs : ℕ → SingleTapeNTMTransition) {k t : ℕ} (ht : t < k) :
    (shiftedHead rs k t : ℤ) = tracePos rs t + k ∧
      1 ≤ shiftedHead rs k t ∧ shiftedHead rs k t < 2 * k + 1 := by
  obtain ⟨hlo, hhi⟩ := tracePos_bounds rs t
  dsimp only [shiftedHead]
  omega

/-- The vertex chosen at slot `t` for an `m`-step accepting trace `rs`. -/
private def traceVertex (rs : ℕ → SingleTapeNTMTransition) (k m t : ℕ) : StepVertex :=
  if t < m then ⟨t, shiftedHead rs k t, lastVisit (shiftedHead rs k) t, true, rs t⟩
  else ⟨t, 0, 0, false, dummyRule⟩

private theorem traceVertex_mem {M : SingleTapeNTMDesc} {x : List ℕ} {k m t : ℕ}
    (hm0 : 0 < m) (hmk : m ≤ k) (ht : t < k) {rs : ℕ → SingleTapeNTMTransition}
    (hlast : (rs (m - 1)).nextState ∈ M.accept)
    (hrs : ∀ j < m, rs j ∈ M.transitions ∧ (rs j).state = (traceCfg M.start x rs j).state ∧
      (rs j).read = (traceCfg M.start x rs j).tape.head) :
    traceVertex rs k m t ∈ vertices M x k := by
  dsimp only [traceVertex]
  split_ifs with htm
  · obtain ⟨_, hge1, hlt2⟩ := shiftedHead_spec rs ht
    obtain ⟨hple, hpeq, _⟩ := lastVisit_spec (shiftedHead rs k) t
    refine mem_vertices_iff.mpr (.inl ⟨rfl, ht, hlt2, hple, (hrs t htm).1, by
      dsimp only
      refine validActive_eq_true_iff.mpr ⟨hge1,
        fun h0 => h0 ▸ ⟨by simp [shiftedHead, tracePos], (hrs 0 hm0).2.1⟩,
        fun _ => (show t = m - 1 by omega) ▸ hlast, fun heq => ?_⟩
      rw [(hrs t htm).2.2, (traceCfg_represents M.start x rs t).head]
      exact traceTape_eq_initCell x rs k t (shiftedHead rs k)
        (fun u hu => by have := (shiftedHead_spec rs (Nat.lt_of_le_of_lt hu ht)).1; omega)
        (hpeq heq)⟩)
  · exact mem_vertices_iff.mpr (.inr ⟨rfl, ht, show 0 < t by omega, rfl, rfl, rfl⟩)

private theorem traceVertex_vadj {M : SingleTapeNTMDesc} {x : List ℕ} {k m s t : ℕ}
    (hst : s < t) (htk : t < k) {rs : ℕ → SingleTapeNTMTransition}
    (hlast : (rs (m - 1)).nextState ∈ M.accept)
    (hrs : ∀ j < m, rs j ∈ M.transitions ∧ (rs j).state = (traceCfg M.start x rs j).state ∧
      (rs j).read = (traceCfg M.start x rs j).tape.head) :
    vadj M (traceVertex rs k m s) (traceVertex rs k m t) = true := by
  dsimp only [traceVertex]
  split_ifs with hsm htm htm
  · obtain ⟨_, hge1, _⟩ := shiftedHead_spec rs (hst.trans htk)
    obtain ⟨hct, _, _⟩ := shiftedHead_spec rs htk
    obtain ⟨_, hpeq, hplt⟩ := lastVisit_spec (shiftedHead rs k) t
    simp only [vadj, hst, decide_true, ↓reduceIte, Bool.true_and, activeCompat_eq_true_iff]
    refine ⟨fun hst1 => ?_, fun h => hpeq h s hst, fun hsp => ?_,
      fun h => (hplt (h.trans hst)).2 s h hst⟩
    · subst hst1
      have hmv := natCast_moveNat hge1 (rs s).move
      simp only [tracePos] at hct
      exact ⟨(hrs (s + 1) htm).2.1, by omega⟩
    · obtain ⟨hhs, hno⟩ := hplt (hsp ▸ hst)
      rw [← hsp] at hhs hno
      refine ⟨hhs, ?_⟩
      rw [(hrs t htm).2.2, (traceCfg_represents M.start x rs t).head]
      exact traceTape_eq_write x rs k s t (shiftedHead rs k) hst
        (fun u hu => by have := (shiftedHead_spec rs (Nat.lt_of_le_of_lt hu htk)).1; omega)
        hhs hno
  · simp only [vadj, hst, decide_true, ↓reduceIte, Bool.false_eq_true, Bool.true_and,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    exact (eq_or_ne (s + 1) t).elim (fun h => .inr (by rwa [show s = m - 1 by omega])) .inl
  · omega
  · simp [vadj, hst]

private theorem clique_of_trace {M : SingleTapeNTMDesc} {x : List ℕ} {k m : ℕ}
    (hm0 : 0 < m) (hmk : m ≤ k) {rs : ℕ → SingleTapeNTMTransition}
    (hacc : (traceCfg M.start x rs m).state ∈ M.accept)
    (hrs : ∀ t < m, rs t ∈ M.transitions ∧ (rs t).state = (traceCfg M.start x rs t).state ∧
      (rs t).read = (traceCfg M.start x rs t).tape.head) :
    (⟨Graph.ofAdj (vertices M x k) (vadj M), k⟩ : CliqueInstance) ∈ Clique := by
  have hlast : (rs (m - 1)).nextState ∈ M.accept := (show m = (m - 1) + 1 by omega) ▸ hacc
  have htime : ∀ t, (traceVertex rs k m t).time = t := fun t => by
    unfold traceVertex; split_ifs <;> rfl
  refine (Graph.mem_Clique_ofAdj_iff_entries (vadj_self M)).mpr
    ⟨(Finset.range k).image (traceVertex rs k m), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ fun a b h => by
      simpa [htime] using congrArg StepVertex.time h, Finset.card_range]
  · simp only [Finset.mem_image, Finset.mem_range, forall_exists_index, and_imp]
    rintro _ t ht rfl
    exact traceVertex_mem hm0 hmk ht hlast hrs
  · simp only [Finset.mem_image, Finset.mem_range, forall_exists_index, and_imp, Bool.or_eq_true]
    rintro _ s hs rfl _ t ht rfl hab
    exact (lt_or_gt_of_ne fun h => hab (congrArg _ h)).elim
      (fun hlt => .inl (traceVertex_vadj hlt ht hlast hrs))
      (fun hgt => .inr (traceVertex_vadj hgt hs hlast hrs))

/-! ### Soundness: clique to accepting run -/

private theorem exists_slot_family {M : SingleTapeNTMDesc} {x : List ℕ} {k : ℕ}
    (hcl : (⟨Graph.ofAdj (vertices M x k) (vadj M), k⟩ : CliqueInstance) ∈ Clique) :
    ∃ v : ℕ → StepVertex, (∀ t < k, v t ∈ vertices M x k ∧ (v t).time = t) ∧
      ∀ s t, s < t → t < k → vadj M (v s) (v t) = true := by
  classical
  obtain ⟨T, hcard, hmem, hadj⟩ := (Graph.mem_Clique_ofAdj_iff_entries (vadj_self M)).mp hcl
  have hinj : Set.InjOn StepVertex.time T := fun a ha b hb hab => by_contra fun hne => by
    simpa [vadj, hab] using hadj a ha b hb hne
  have himg : T.image StepVertex.time = Finset.range k := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun w hw =>
      Finset.mem_range.mpr ((mem_vertices_iff.mp (hmem w hw)).elim (·.2.1) (·.2.1)))
    (by rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_range])
  let v : ℕ → StepVertex := fun t => if ht : t < k then
    (Finset.mem_image.mp (himg.symm ▸ Finset.mem_range.mpr ht)).choose
  else ⟨0, 0, 0, false, dummyRule⟩
  have hv : ∀ t < k, v t ∈ T ∧ (v t).time = t := fun t ht => by
    simpa [v, ht] using (Finset.mem_image.mp (himg.symm ▸ Finset.mem_range.mpr ht)).choose_spec
  refine ⟨v, fun t ht => ⟨hmem _ (hv t ht).1, (hv t ht).2⟩, fun s t hst htk => ?_⟩
  have hne : v s ≠ v t := fun h => Nat.ne_of_lt hst
    (by rw [← (hv s (hst.trans htk)).2, ← (hv t htk).2, h])
  simpa [vadj, (hv s (hst.trans htk)).2, (hv t htk).2, hst, show ¬ t < s by omega] using
    hadj _ (hv s (hst.trans htk)).1 _ (hv t htk).1 hne

private theorem active_prefix_pos {M : SingleTapeNTMDesc} {x : List ℕ} {k m : ℕ}
    {v : ℕ → StepVertex} (htime : ∀ t < m, (v t).time = t)
    (hval : ∀ t < m, validActive M x k t (v t).head (v t).prev (v t).rule = true)
    (hcmp : ∀ s t, s < t → t < m → activeCompat (v s) (v t) = true) :
    ∀ t < m, tracePos (fun j => (v j).rule) t = ((v t).head : ℤ) - k
  | 0, h0 => by simp [tracePos, ((validActive_eq_true_iff.mp (hval 0 h0)).2.1 rfl).1]
  | t + 1, ht => by
    have hge1 := (validActive_eq_true_iff.mp (hval t (by omega))).1
    have hc := (activeCompat_eq_true_iff.mp (hcmp t (t + 1) (Nat.lt_succ_self t) ht)).1
      (by simp [htime t (by omega), htime (t + 1) ht])
    rw [tracePos, active_prefix_pos htime hval hcmp t (by omega), hc.2, natCast_moveNat hge1]
    omega

private theorem active_prefix_read {M : SingleTapeNTMDesc} {x : List ℕ} {k m t : ℕ}
    {v : ℕ → StepVertex} (ht : t < m) (htime : ∀ j < m, (v j).time = j)
    (hple : (v t).prev ≤ t) (hva : validActive M x k t (v t).head (v t).prev (v t).rule = true)
    (hcmp : ∀ s j, s < j → j < m → activeCompat (v s) (v j) = true)
    (hpos : ∀ j < m, tracePos (fun i => (v i).rule) j = ((v j).head : ℤ) - k) :
    (v t).rule.read =
      traceTape x (fun i => (v i).rule) t (tracePos (fun i => (v i).rule) t) := by
  rcases Nat.eq_or_lt_of_le hple with hpeq | hplt
  · rw [(validActive_eq_true_iff.mp hva).2.2.2 hpeq]
    exact (traceTape_eq_initCell x _ k t _ (fun u hu => hpos u (Nat.lt_of_le_of_lt hu ht))
      fun u hut => (activeCompat_eq_true_iff.mp (hcmp u t hut ht)).2.1
        (by rw [htime t ht, hpeq])).symm
  · have hcp := (activeCompat_eq_true_iff.mp (hcmp (v t).prev t hplt ht)).2.2.1
      (htime (v t).prev (hplt.trans ht))
    rw [hcp.2]
    exact (traceTape_eq_write x _ k (v t).prev t _ hplt
      (fun u hu => hpos u (Nat.lt_of_le_of_lt hu ht)) hcp.1 fun u hpu hut =>
        (activeCompat_eq_true_iff.mp (hcmp u t hut ht)).2.2.2
          (by rw [htime u (hut.trans ht)]; omega)).symm

private theorem accepts_of_active_prefix {M : SingleTapeNTMDesc} {x : List ℕ} {k m : ℕ}
    (hm0 : 0 < m) (hmk : m ≤ k) {v : ℕ → StepVertex}
    (hv : ∀ t < k, v t ∈ vertices M x k ∧ (v t).time = t)
    (hadj : ∀ s t, s < t → t < k → vadj M (v s) (v t) = true)
    (hact : ∀ t < m, (v t).active = true)
    (hacc : (v (m - 1)).rule.nextState ∈ M.accept) :
    M.AcceptsWithin x k := by
  let rs : ℕ → SingleTapeNTMTransition := fun t => (v t).rule
  have htime : ∀ t < m, (v t).time = t := fun t ht => (hv t (ht.trans_le hmk)).2
  have hval : ∀ t < m, (v t).prev ≤ t ∧ rs t ∈ M.transitions ∧
      validActive M x k t (v t).head (v t).prev (rs t) = true :=
    fun t ht => active_slot_spec (hv t (ht.trans_le hmk)) (hact t ht)
  have hcmp : ∀ s t, s < t → t < m → activeCompat (v s) (v t) = true := fun s t hst htm => by
    simpa [vadj, htime s (hst.trans htm), htime t htm, hst,
      hact s (hst.trans htm), hact t htm] using hadj s t hst (htm.trans_le hmk)
  have hpos := active_prefix_pos htime (fun t ht => (hval t ht).2.2) hcmp
  have hrun : ∀ t ≤ m, RelatesInSteps M.Step (Cfg.mk₁ M.start x) (traceCfg M.start x rs t) t :=
    Nat.rec (fun _ => .refl _) fun t ih ht => by
      have hst : (rs t).state = (traceCfg M.start x rs t).state := match t with
        | 0 => ((validActive_eq_true_iff.mp (hval 0 ht).2.2).2.1 rfl).2
        | s + 1 => ((activeCompat_eq_true_iff.mp (hcmp s (s + 1) (by omega) ht)).1
          (by simp [htime s (by omega), htime (s + 1) ht])).1
      exact (ih (by omega)).tail _ _ _ _ ⟨rs t, (hval t ht).2.1, hst,
        (active_prefix_read ht htime (hval t ht).1 (hval t ht).2.2 hcmp hpos).trans
          (traceCfg_represents M.start x rs t).head.symm, rfl⟩
  exact ⟨traceCfg M.start x rs m, ⟨m, hmk, hrun m le_rfl⟩,
    (show m = (m - 1) + 1 by omega) ▸ hacc⟩

private theorem accepts_of_clique {M : SingleTapeNTMDesc} {x : List ℕ} {k : ℕ} (hk : 0 < k)
    (hcl : (⟨Graph.ofAdj (vertices M x k) (vadj M), k⟩ : CliqueInstance) ∈ Clique) :
    M.AcceptsWithin x k := by
  obtain ⟨v, hv, hadj⟩ := exists_slot_family hcl
  obtain ⟨m, hmk, hm_spec, hm_min⟩ :=
    Nat.exists_least_le (P := fun t => ¬ (t < k ∧ (v t).active = true)) (b := k) (by simp)
  have hact : ∀ t < m, (v t).active = true := fun t ht => (not_not.mp (hm_min t ht)).2
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hm_spec <| h ▸ ⟨hk,
    (mem_vertices_iff.mp (hv 0 hk).1).elim (·.1) fun hf => False.elim <| by
      have := (hv 0 hk).2; omega⟩
  have hacc : (v (m - 1)).rule.nextState ∈ M.accept := by
    rcases Nat.eq_or_lt_of_le hmk with rfl | hmlt
    · exact (validActive_eq_true_iff.mp
        (active_slot_spec (hv (m - 1) (by omega)) (hact (m - 1) (by omega))).2.2).2.2.1
        (by omega)
    · have hmf : (v m).active = false := Bool.eq_false_iff.mpr fun h => hm_spec ⟨hmlt, h⟩
      simpa [vadj, (hv (m - 1) (by omega)).2, (hv m hmlt).2, hact (m - 1) (by omega), hmf,
        show m - 1 < m by omega, show m - 1 + 1 = m by omega] using
        hadj (m - 1) m (by omega) hmlt
  exact accepts_of_active_prefix hm0 hmk hv hadj hact hacc

/-- **Correctness of `ShortTMAcceptance.toClique`.** -/
theorem toClique_mem_Clique_iff (a : ShortTMAcceptanceInstance) :
    toClique a ∈ Clique ↔ a ∈ ShortTMAcceptance := by
  rcases a with ⟨M, x, k⟩
  simp only [toClique, toCliqueAux, mem_ShortTMAcceptance]
  split_ifs with hstart hk
  · simp only [decide_eq_true_eq] at hstart
    simp only [mem_Clique_iff_mk]
    exact ⟨fun _ => (M.acceptsWithin_zero_iff x |>.mpr hstart).mono (Nat.zero_le k),
      fun _ => ⟨∅, by simp, by simp⟩⟩
  · simp only [decide_eq_true_eq] at hstart hk
    subst hk
    simp only [SingleTapeNTMDesc.acceptsWithin_zero_iff, hstart, iff_false]
    exact fun h => absurd (Graph.le_card_of_mem_Clique h) (by simp)
  · simp only [decide_eq_true_eq] at hstart hk
    refine ⟨accepts_of_clique (Nat.pos_of_ne_zero hk), ?_⟩
    rintro ⟨c', ⟨m, hmk, hrun⟩, hacc⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hm => by
      subst hm; cases hrun.zero; exact hstart hacc
    obtain ⟨rs, rfl, hrs⟩ := exists_trace_of_relatesInSteps M x hrun
    exact clique_of_trace hm0 hmk hacc hrs

/-! ### FPT-time computability -/

/-- Encoding of `StepVertex` with unary time, head, and last-visit indices. -/
private enc_structure encStepVertex : StepVertex where
  time : encUnary,
  head : encUnary,
  prev : encUnary,
  active : encBool,
  rule : encSingleTapeNTMTransition

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

@[local fun_prop]
private theorem computableInPolyTime_moveNat {h : γ → ℕ} {d : γ → SignType}
    (hh : ComputableInPolyTime h encIn encUnary) (hd : ComputableInPolyTime d encIn encSign) :
    ComputableInPolyTime (fun a => moveNat (h a) (d a)) encIn encUnary := by
  have _ := hd.decide_eq' (.const .neg)
  have _ := hd.decide_eq' (.const .pos)
  polytime [moveNat]

@[local fun_prop]
private theorem computableInPolyTime_initCell {x : γ → List ℕ} {k h : γ → ℕ}
    (hx : ComputableInPolyTime x encIn (encList encNat))
    (hk : ComputableInPolyTime k encIn encUnary) (hh : ComputableInPolyTime h encIn encUnary) :
    ComputableInPolyTime (fun a => initCell (x a) (k a) (h a)) encIn encTapeSymbol := by
  unfold initCell
  have hmap : ComputableInPolyTime (fun a => (x a).map some) encIn (encList encTapeSymbol) := by
    polytime
  exact (ComputableInPolyTime.unary_lt' hh hk).ite' (.const none)
    (ComputableInPolyTime.listGetDWithInput hmap (by fun_prop) none)

@[local fun_prop]
private theorem computableInPolyTime_validActive {M : γ → SingleTapeNTMDesc} {x : γ → List ℕ}
    {k t h p : γ → ℕ} {r : γ → SingleTapeNTMTransition}
    (hM : ComputableInPolyTime M encIn encSingleTapeNTMDesc)
    (hx : ComputableInPolyTime x encIn (encList encNat))
    (hk : ComputableInPolyTime k encIn encUnary) (ht : ComputableInPolyTime t encIn encUnary)
    (hh : ComputableInPolyTime h encIn encUnary) (hp : ComputableInPolyTime p encIn encUnary)
    (hr : ComputableInPolyTime r encIn encSingleTapeNTMTransition) :
    ComputableInPolyTime (fun a => validActive (M a) (x a) (k a) (t a) (h a) (p a) (r a))
      encIn encBool := by
  have _ : ComputableInPolyTime (fun a => decide ((r a).read = initCell (x a) (k a) (h a)))
      encIn encBool :=
    (encSingleTapeNTMTransition_read_polyTime hr).decide_eq'
      (computableInPolyTime_initCell hx hk hh)
  have _ : ComputableInPolyTime (fun a => decide ((r a).state = (M a).start)) encIn encBool :=
    (encSingleTapeNTMTransition_state_polyTime hr).decide_eq'
      (encSingleTapeNTMDesc_start_polyTime hM)
  have _ : ComputableInPolyTime (fun a => decide ((r a).nextState ∈ (M a).accept)) encIn encBool :=
    ComputableInPolyTime.decide_mem (encSingleTapeNTMDesc_accept_polyTime hM)
      (encSingleTapeNTMTransition_nextState_polyTime hr)
  polytime [validActive]

private theorem computableInPolyTime_vadj {M : γ → SingleTapeNTMDesc}
    (hM : ComputableInPolyTime M encIn encSingleTapeNTMDesc) :
    ComputableInPolyTime (fun q : γ × (StepVertex × StepVertex) => vadj (M q.1) q.2.1 q.2.2)
      (encProd encIn (encProd encStepVertex encStepVertex)) encBool := by
  have _ : ComputableInPolyTime
      (fun q : γ × (StepVertex × StepVertex) => decide (q.2.1.rule.nextState ∈ (M q.1).accept))
      (encProd encIn (encProd encStepVertex encStepVertex)) encBool :=
    ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  polytime [vadj, activeCompat]

private theorem computableInPolyTime_toCliquePadded :
    ComputableInPolyTime
      (fun q : ShortTMAcceptanceInstance × ℕ =>
        toCliqueAux q.1.machine q.1.input (min q.2 q.1.steps))
      (encProd encShortTMAcceptance encUnary) encCliqueInstance := by
  have hk : ComputableInPolyTime
      (fun q : ShortTMAcceptanceInstance × ℕ => min q.2 q.1.steps)
      (encProd encShortTMAcceptance encUnary) encUnary := by fun_prop
  have hvs : ComputableInPolyTime
      (fun q : ShortTMAcceptanceInstance × ℕ =>
        vertices q.1.machine q.1.input (min q.2 q.1.steps))
      (encProd encShortTMAcceptance encUnary) (encList encStepVertex) := by
    polytime [vertices]
  have hadj := computableInPolyTime_vadj (encIn := encProd encShortTMAcceptance encUnary)
    (M := fun q => q.1.machine) (by fun_prop)
  have hmain : ComputableInPolyTime
      (fun q : ShortTMAcceptanceInstance × ℕ =>
        (⟨Graph.ofAdj (vertices q.1.machine q.1.input (min q.2 q.1.steps)) (vadj q.1.machine),
          min q.2 q.1.steps⟩ : CliqueInstance))
      (encProd encShortTMAcceptance encUnary) encCliqueInstance :=
    encCliqueInstance_mk_polyTime (Graph.computableInPolyTime_ofAdj hvs hadj)
      (ComputableInPolyTime.unary_to_binary.comp hk)
  have hstart : ComputableInPolyTime
      (fun q : ShortTMAcceptanceInstance × ℕ => decide (q.1.machine.start ∈ q.1.machine.accept))
      (encProd encShortTMAcceptance encUnary) encBool :=
    ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  have hzero : ComputableInPolyTime
      (fun q : ShortTMAcceptanceInstance × ℕ => decide (min q.2 q.1.steps = 0))
      (encProd encShortTMAcceptance encUnary) encBool :=
    hk.decide_eq' (.const 0)
  exact hstart.ite' (.const (⟨⟨[], []⟩, 0⟩ : CliqueInstance))
    (hzero.ite' (.const (⟨⟨[], []⟩, 1⟩ : CliqueInstance)) hmain)

end PolyTime

/-- **`ShortTMAcceptance.toClique` is computable in fpt time** with respect to the binary-encoded
step bound `ShortTMAcceptanceInstance.steps`, by padding with `2 ^ a.steps.size` in unary. -/
theorem computableInFPTTime_toClique :
    ComputableInFPTTime toClique encShortTMAcceptance encCliqueInstance
      ShortTMAcceptanceInstance.steps := by
  have hν : ComputableInPolyTime (fun a : ShortTMAcceptanceInstance => a.steps.size)
      encShortTMAcceptance encUnary :=
    ComputableInPolyTime.binary_size.comp
      (encShortTMAcceptance_steps_polyTime ComputableInPolyTime.id')
  obtain ⟨C, D, hO⟩ := computableInPolyTime_toCliquePadded.exists_computableInO_pad hν
  have heq : (fun a : ShortTMAcceptanceInstance =>
      toCliqueAux a.machine a.input (min (2 ^ a.steps.size) a.steps)) = toClique := by
    funext a
    simp [toClique, Nat.min_eq_right (Nat.lt_size_self a.steps).le]
  rw [heq] at hO
  exact hO.computableInFPTTime (F := fun k => C * 2 ^ (D * k.size)) (c := D)

/-- **`ShortTMAcceptance` fpt-reduces to `Clique`**, with target clique size at most `max k 1`. -/
theorem fptReducible_Clique :
    FPTReducible encShortTMAcceptance encCliqueInstance ShortTMAcceptanceInstance.steps
      CliqueInstance.m ShortTMAcceptance Clique :=
  ⟨toClique, ⟨computableInFPTTime_toClique, fun k => max k 1, toClique_m_le⟩,
    fun a => (toClique_mem_Clique_iff a).symm⟩

/-! ### Concrete sanity check on `toClique` -/

private example :
    (toClique ⟨⟨0, [0], []⟩, [], 0⟩).m = 0 ∧
    (toClique ⟨⟨0, [], []⟩, [], 0⟩).m = 1 ∧
    (toClique ⟨⟨0, [], []⟩, [], 2⟩).graph.vertices.length = 1 ∧
    (toClique ⟨⟨0, [1], [⟨0, some 7, 1, none, .pos⟩]⟩, [7], 1⟩).graph.vertices.length = 1 ∧
    (toClique ⟨⟨0, [1], [⟨0, some 7, 1, none, .pos⟩]⟩, [8], 1⟩).graph.vertices.length = 0 := by
  decide

end ShortTMAcceptance

/-- **`ShortTMAcceptance` belongs to `W[1]`**, parameterized by the step bound `steps`. -/
theorem ShortTMAcceptance_mem_W :
    ShortTMAcceptance ∈ W 1 encShortTMAcceptance ShortTMAcceptanceInstance.steps :=
  ShortTMAcceptance.fptReducible_Clique.mem_W Clique_mem_W

/-- **`ShortTMAcceptance` belongs to `XP`**, parameterized by the step bound `steps`. -/
theorem ShortTMAcceptance_mem_XP :
    ShortTMAcceptance ∈ XP encShortTMAcceptance ShortTMAcceptanceInstance.steps :=
  W_subset_XP 1 ShortTMAcceptance_mem_W

end Cslib.Complexity
