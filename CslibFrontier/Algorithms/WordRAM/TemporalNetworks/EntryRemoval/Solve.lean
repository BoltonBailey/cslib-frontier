/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Rows
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Distances
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Tables
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Tests
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Correctness and cost of the entry-removal program

On a network in memory, `shrinkProg` writes the entries of `ExtendedSTNU.shrink` within
`150 (n + 1)³` memory operations (`shrinkProg_triple`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.ShortestPaths (zeroDiag)
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}
variable {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {T : Fin n → Fin n → WithTop ℤ}
  {Q : Fin n → Fin m → WithTop ℤ}

/-! ### The tests of all entries -/

/-- The network after the tests of the entries `e j`. -/
private def testAll {p : ℕ} (T : Fin n → Fin n → WithTop ℤ) (Q : Fin n → Fin m → WithTop ℤ)
    (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (e : Fin p → Entry (Fin n) (Fin m)) :
    ExtendedSTNU (Fin n) (Fin m) ℤ :=
  (List.finRange p).foldl (fun N j => step T Q N (e j)) N

private theorem Fine.testAll {p : ℕ} (h : Fine N T Q M b) (e : Fin p → Entry (Fin n) (Fin m)) :
    Fine (testAll T Q N e) T Q M b :=
  List.foldlRecOn (motive := fun N => Fine N T Q M b) _ _ h fun _ h _ _ => h.step _

private theorem Fine.testRows {p : ℕ} (h : Fine N T Q M b)
    (e : Fin n → Fin p → Entry (Fin n) (Fin m)) (l : List (Fin n)) :
    Fine (l.foldl (fun N i => EntryRemoval.testAll T Q N (e i)) N) T Q M b :=
  List.foldlRecOn (motive := fun N => Fine N T Q M b) _ _ h fun _ h _ _ => h.testAll _

private theorem Has.pos (h : Has w ws N T Q s) : 0 < s.frontier := by
  obtain ⟨σ, -, -, -, h⟩ := h; exact h.pos

/-- The tests of a matrix of entries, row by row, from the test of one entry. -/
private theorem testRows_loop {p c : ℕ} {row : Lay × ℕ → Memory.Prog Unit}
    {test : (Lay × ℕ) × ℕ → Memory.Prog Unit} {e : Fin n → Fin p → Entry (Fin n) (Fin m)}
    (hrow : ∀ i, row (⟨n, m, ws⟩, i) =
      Memory.read 0 >>= fun _ => forRangeProg test (⟨n, m, ws⟩, i) p)
    (htest : ∀ {N s}, Has w ws N T Q s → Fine N T Q M b → ∀ (i : Fin n) (j : Fin p),
      HT w s (test ((⟨n, m, ws⟩, i), j)) c fun _ t => Has w ws (step T Q N (e i j)) T Q t)
    (h : Has w ws N T Q s) (hF : Fine N T Q M b) :
    HT w s (forRangeProg row ⟨n, m, ws⟩ n) ((c * p + 1) * n) fun _ t =>
      Has w ws ((List.finRange n).foldl (fun N i => testAll T Q N (e i)) N) T Q t := by
  refine loop (fun i t => Has w ws
      (((List.finRange n).take i).foldl (fun N i => testAll T Q N (e i)) N) T Q t)
    (by simpa using h) (fun i t ht => ?_)
    fun t ht => by rwa [List.take_of_length_le (by simp)] at ht
  have hF₁ := hF.testRows e ((List.finRange n).take i)
  rw [List.take_succ_finRange (Fin.isLt _), List.foldl_concat]
  generalize ((List.finRange n).take i).foldl _ N = N₁ at *
  rw [hrow]
  refine rd ht.pos rfl ?_
  refine (loop (c := c) (fun j t => Has w ws
    (((List.finRange p).take j).foldl (fun N j => step T Q N (e i j)) N₁) T Q t)
    (by simpa using ht) (fun j t ht => ?_)
    fun t ht => by rwa [List.take_of_length_le (by simp)] at ht).mono
      (show c * p ≤ _ by omega) fun _ _ h => h
  rw [List.take_succ_finRange (Fin.isLt _), List.foldl_concat]
  exact htest ht (List.foldlRecOn (motive := fun N => Fine N T Q M b) _ _ hF₁
    fun _ h _ _ => h.step _) i j

/-- The order of the tests: the requirements row by row, then the waits row by row. -/
def entries (n m : ℕ) : List (Entry (Fin n) (Fin m)) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => .inl (i, j)) ++
    (List.finRange n).flatMap fun x => (List.finRange m).map fun k => .inr (x, k)

theorem mem_entries (e : Entry (Fin n) (Fin m)) : e ∈ entries n m := by
  rcases e with ⟨i, j⟩ | ⟨x, k⟩ <;> simp [entries]

private theorem foldl_rows (N : ExtendedSTNU (Fin n) (Fin m) ℤ) :
    (List.finRange n).foldl (fun N x => testAll T Q N fun k => .inr (x, k))
      ((List.finRange n).foldl (fun N i => testAll T Q N fun j => .inl (i, j)) N) =
        ExtendedSTNU.quickShrink T Q (entries n m) N := by
  rw [quickShrink_eq_foldl, entries, List.foldl_append, List.foldl_flatMap, List.foldl_flatMap]
  simp only [List.foldl_map]
  rfl

/-! ### The whole computation -/

/-- The conditions under which the program removes the right entries. -/
structure Good (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : Prop where
  dispatchable : N.IsDispatchable
  wellFormed : N.WellFormed
  lower_lt_upper k : N.lower k < N.upper k
  onlyLinksFix : N.OnlyLinksFix

/-- The state after the workspace has been cleared. -/
private def cleared (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : St n m :=
  ⟨N, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => false, fun _ => 0, fun _ => 0⟩

/-- A bound for the memory operations of `solve`. -/
private def solveCost (n m : ℕ) : ℕ :=
  1 + (9 * n + 21 * m + 2) * n + n + ((5 * n + 1) * n + 1) * n +
    ((9 * n + 21 * m + 2) * n + (5 * n + 8 * m + 2) * n + (5 * n + 5) * m + 7 * n + 21 * m + 3) * n
    + ((12 * n + 27 * m + 5) * n + 1) * n + ((11 * n + 21 * m + 10) * m + 1) * n

private theorem solve_triple (h : Holds w ws (cleared N) s) (hw : Room w (2 * (n * M) + M))
    (hbd : NetBd N M) (hN : Good N) :
    HT w s (solve ⟨n, m, ws⟩) (solveCost n m) fun _ t =>
      ∃ σ : St n m, σ.net = ExtendedSTNU.shrink (List.finRange n) (entries n m) N ∧
        Holds w ws σ t := by
  have h0 : ∀ x y, 0 ≤ zeroDiag N.nonnegPart x y := fun x y => by
    unfold zeroDiag; split_ifs; exacts [le_rfl, ExtendedSTNU.zero_le_nonnegPart x y]
  unfold solve solveCost
  refine rd h.pos rfl ?_
  refine cl (initP_loop h (hw.mono (by omega)) hbd) fun _ _ ⟨rN, rP, h₁⟩ => ?_
  refine cl (diag_loop h₁) fun _ _ h₂ => ?_
  refine cl (fwPivot_loop h₂ (hw.mono (b := n * M) (by omega)) h0 fun k hk x y => bd_fw hbd hk x y)
    fun _ _ h₃ => ?_
  refine cl (rounds_loop h₃ hw hbd hN.dispatchable hN.wellFormed rfl (fw_eq_nonnegDist N)
    (fun _ => rfl) (fun _ _ => bd_zero) fun _ _ => bd_zero)
    fun _ _ ⟨σ, hnet, hT, hQ, hbT, hbQ, h₄⟩ => ?_
  have hF : Fine N σ.T σ.Q M (2 * (n * M) + M) :=
    ⟨hbd, by omega, fun i j => (hbT i j).mono (by omega),
      fun i k => (hbQ i k).mono (by omega)⟩
  refine cl (testRows_loop (c := 12 * n + 27 * m + 5) (row := testReqRow)
    (e := fun i j => .inl (i, j))
    (fun _ => rfl) (fun h hF => testReq_triple h hw hF) ⟨σ, hnet, rfl, rfl, h₄⟩ hF) fun _ _ h₅ => ?_
  refine (testRows_loop (c := 11 * n + 21 * m + 10) (row := testWaitRow)
    (e := fun x k => .inr (x, k))
    (fun _ => rfl) (fun h hF => testWait_triple h hw hF) h₅ (hF.testRows _ _)).mono (by omega)
    fun _ _ ⟨σ', h₆, _, _, h₇⟩ => ⟨σ', ?_, h₇⟩
  rw [h₆, foldl_rows, hT, hQ]
  exact hN.dispatchable.quickShrink_eq hN.wellFormed (List.mem_finRange ·) hN.lower_lt_upper
    hN.onlyLinksFix _

/-! ### Writing the output -/

/-- A matrix row by row. -/
def grid {p q : ℕ} (f : Fin p → Fin q → ℕ) : List ℕ :=
  (List.finRange p).flatMap fun i => (List.finRange q).map fun j => f i j

theorem length_grid {p q : ℕ} (f : Fin p → Fin q → ℕ) : (grid f).length = p * q := by
  simp [grid, List.length_flatMap]

/-- An array that agrees with a matrix holds it row by row. -/
private theorem holds_grid {p q : ℕ} {f : Fin p → Fin q → ℕ} {g : ℕ → ℕ} {a : ℕ}
    (h : ∀ (i : Fin p) (j : Fin q), g (a + (i * q + j)) = f i j) :
    Block.HoldsList a (grid f) g := by
  rintro ⟨c, hc⟩
  rw [length_grid] at hc
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hc
  have e : c / q * q + c % q = c := by rw [mul_comm]; exact Nat.div_add_mod c q
  have h₁ := h ⟨c / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨c % q, Nat.mod_lt _ hq⟩
  have h₂ := List.getD_flatMap_ofFn f 0 ⟨c / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    ⟨c % q, Nat.mod_lt _ hq⟩
  simp only [e] at h₁ h₂
  change g (a + c) = (grid f)[c]
  rw [h₁, ← h₂, List.getElem_eq_getD 0]
  simp only [grid, List.ofFn_eq_map]

/-- The entries of a network as words: the requirements row by row, then the waits. -/
def netWords (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : List ℕ :=
  grid (fun i j => encodeDist (N.req i j)) ++ grid fun i k => encodeDist (N.wait i k)

private theorem length_netWords (N : ExtendedSTNU (Fin n) (Fin m) ℤ) :
    (netWords N).length = n * n + n * m := by
  simp [netWords, length_grid]

private theorem writeOut_triple (h : Holds w ws σ s) (hf : Fits w (ws + wsSize n m)) :
    HT w s (writeOut ⟨n, m, ws⟩) (1 + 2 * (n * n) + 2 * (n * m)) fun r t =>
      outputList t.mem r = netWords σ.net ∧ r + (netWords σ.net).length < ws + wsSize n m := by
  have hfr := h.fr
  have hb := h.base
  have ho : Lay.out ⟨n, m, ws⟩ = ws + n * n + n * n + n * m + n + n + n := rfl
  have hl : n * n + n * m < wsSize n m := by unfold wsSize; omega
  set o := Lay.out ⟨n, m, ws⟩
  have hsz : o + 1 + n * n + n * m = ws + wsSize n m := by unfold wsSize; omega
  have h₁ := h.setOut (v := n * n + n * m) (hf.of_le (by omega))
  unfold writeOut
  refine Memory.FramedTriple.mono (c := (1 + 2 * (n * n) + 2 * (n * m) - 1) + 1)
    (Memory.FramedTriple.write_bind_of_mem h.lt_out (hf.of_le (show n * n + n * m ≤ _ by omega))
      trivial ?_) (by omega) fun _ _ h => h
  refine cl ((Memory.FramedTriple.copy (src := 3) (dst := o + 1) (n := n * n)
    (Q := fun _ t => t = _) (.inl (by omega)) (by dsimp only; omega) (by dsimp only; omega)
    (fun _ _ => h₁.fit _) rfl).frame_mono (Set.subset_univ _)) fun _ t ht => ?_
  subst ht
  refine cl ((Memory.FramedTriple.copy (src := 3 + n * n + m + m + m + m) (dst := o + 1 + n * n)
    (n := n * m) (Q := fun _ t => t = _) (.inl (by omega)) (by dsimp only; omega)
    (by dsimp only; omega) (fun i hi => ?_) rfl).frame_mono (Set.subset_univ _)) fun _ t ht => ?_
  · dsimp only
    rw [ArrayCopy.copyPrefix_outside (by omega)]; exact h₁.fit _
  subst ht
  refine .pure ⟨outputList_eq_iff.mpr ⟨?_, Block.HoldsList.append (holds_grid fun i j => ?_)
    (holds_grid fun i k => ?_)⟩, by rw [length_netWords]; omega⟩
  · rw [length_netWords]
    dsimp only
    rw [ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega),
      Function.update_self]
  · have := cell_lt i.isLt j.isLt
    dsimp only
    rw [ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_read (by omega),
      Function.update_of_ne (by omega), ← h.req]
    congr 1; omega
  · have := cell_lt i.isLt k.isLt
    rw [length_grid]
    dsimp only
    rw [ArrayCopy.copyPrefix_read (by omega), ArrayCopy.copyPrefix_outside (by omega),
      Function.update_of_ne (by omega), ← h.wait]
    congr 1; omega

/-- The memory holds the network `N` as the input, and nothing else is allocated. -/
structure Input (w : ℕ) (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (s : Memory.State) : Prop where
  fit a : Fits w (s.mem a)
  fr : s.frontier = 3 + n * n + 4 * m + n * m
  req (i j : Fin n) : s.mem (3 + i * n + j) = encodeDist (N.req i j)
  act (k : Fin m) : s.mem (3 + n * n + k) = N.act k
  tgt (k : Fin m) : s.mem (3 + n * n + m + k) = N.tgt k
  low (k : Fin m) : s.mem (3 + n * n + m + m + k) = encodeDist (N.lower k)
  upp (k : Fin m) : s.mem (3 + n * n + m + m + m + k) = encodeDist (N.upper k)
  wait (i : Fin n) (k : Fin m) :
    s.mem (3 + n * n + m + m + m + m + i * m + k) = encodeDist (N.wait i k)

private theorem Input.holds (h : Input w N s) :
    Holds w s.frontier (cleared N)
      ⟨clear s.mem s.frontier (wsSize n m), s.frontier + wsSize n m⟩ := by
  have hfr := h.fr
  have lo {a : ℕ} (ha : a < s.frontier) : clear s.mem s.frontier (wsSize n m) a = s.mem a :=
    clear_of_not_owns fun h => absurd h.1 (by dsimp only; omega)
  have hi {a : ℕ} (ha : s.frontier ≤ a) (ha' : a < s.frontier + wsSize n m) :
      clear s.mem s.frontier (wsSize n m) a = 0 := clear_of_owns ⟨ha, ha'⟩
  have hsz : wsSize n m = 3 * (n * n) + 2 * (n * m) + 3 * n + 1 := rfl
  exact
  { fit a := by
      unfold clear; dsimp only; split_ifs
      exacts [Nat.two_pow_pos w, h.fit a]
    fr := le_rfl
    base := by omega
    req i j := by have := cell_lt i.isLt j.isLt; exact (lo (by omega)).trans (h.req i j)
    act k := by have := k.isLt; exact (lo (by omega)).trans (h.act k)
    tgt k := by have := k.isLt; exact (lo (by omega)).trans (h.tgt k)
    low k := by have := k.isLt; exact (lo (by omega)).trans (h.low k)
    upp k := by have := k.isLt; exact (lo (by omega)).trans (h.upp k)
    wait i j := by have := cell_lt i.isLt j.isLt; exact (lo (by omega)).trans (h.wait i j)
    P i j := by have := cell_lt i.isLt j.isLt; exact hi (by omega) (by omega)
    T i j := by have := cell_lt i.isLt j.isLt; exact hi (by omega) (by omega)
    Q i j := by have := cell_lt i.isLt j.isLt; exact hi (by omega) (by omega)
    done k := by have := k.isLt; exact hi (by omega) (by omega)
    rN k := by have := k.isLt; exact hi (by omega) (by omega)
    rP k := by have := k.isLt; exact hi (by omega) (by omega) }

/-- The cost of the program in memory operations is cubic. -/
private theorem cost_le (hmn : m ≤ n) :
    solveCost n m + (1 + 2 * (n * n) + 2 * (n * m)) + (wsSize n m + 1) ≤ 150 * (n + 1) ^ 3 := by
  have h₁ : n * m ≤ n * n := Nat.mul_le_mul_left n hmn
  have h₂ : m * m ≤ n * n := Nat.mul_le_mul hmn hmn
  have h₃ : n * (n * m) ≤ n * (n * n) := Nat.mul_le_mul_left n h₁
  have h₄ : n * (m * m) ≤ n * (n * n) := Nat.mul_le_mul_left n h₂
  unfold wsSize solveCost
  nlinarith only [h₁, h₂, h₃, h₄, hmn]

theorem shrinkProg_triple (h : Input w N s) (hw : Room w (2 * (n * M) + M))
    (hf : Fits w (s.frontier + wsSize n m)) (hbd : NetBd N M) (hN : Good N) :
    HT w s (shrinkProg (n, m)) (150 * (n + 1) ^ 3) fun r t =>
      outputList t.mem r = netWords (ExtendedSTNU.shrink (List.finRange n) (entries n m) N) ∧
        Fits w (r + (netWords (ExtendedSTNU.shrink (List.finRange n) (entries n m) N)).length) := by
  have hmn : m ≤ n := by
    simpa using Fintype.card_le_of_injective _ hN.wellFormed.tgt_injective
  refine Memory.FramedTriple.mono ?_ (cost_le hmn) fun _ _ h => h
  unfold shrinkProg
  refine Memory.FramedTriple.allocBlock_bind hf ?_
  refine cl (c₁ := solveCost n m) (solve_triple h.holds hw hbd hN) fun _ t ⟨σ, hσ, h₁⟩ => ?_
  refine (writeOut_triple h₁ hf).mono (by dsimp only; omega) fun r t ⟨h₂, h₃⟩ => ?_
  rw [hσ] at h₂ h₃
  exact ⟨h₂, hf.of_le h₃.le⟩
end Cslib.Algorithms.WordRAM.EntryRemoval
