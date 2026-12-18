/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.BernoulliSimulation
public import CslibFrontier.Algorithms.WordRAM.DFS.Visit
public import CslibFrontier.GameTheory.Network.ReverseInfluenceSampling.ReachabilityCost
public import CslibFrontier.GameTheory.Network.TriggeringModel.Exploration
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

/-!
# Online reverse exploration on the word RAM

The root instruction is uniform. An indexed Bernoulli instruction reads each incoming
slot just before the DFS would follow it. Only two words per active row are needed,
the cursor and the end offset. For dependent incoming edges the cursor also stores
the prefix of previous trial outcomes. Each bias is a conditional probability.
We record vertices on discovery to reset the flags in time proportional to
the size of the sample.

## Main definitions

* `rrBias` indexes real edge probabilities by location in the incoming adjacency lists.
* `rrSearch` implements a single search from a uniform root.
* `Triggering.rowBias` addresses the conditional probabilities of a triggering model.

## Main results

* `rrBias_slot` identifies the activation probability at each address.
* `rrSearch_spec` couples the independent trials to `rrDraw` and bounds their cost.
* `Triggering.search` realizes the joint triggering law with the same time bound.
-/

public section

namespace Cslib.Algorithms.WordRAM.DFS

open Cslib.WordRAM Cslib.GameTheory.Network Cslib.OracleComp Reg
open scoped unitInterval

variable {n : ℕ} {G : Digraph (Fin n)} (IC : IndependentCascadeModel G)
  (rows : Fin n → List (Fin n))

/-- The real-valued input table in the order of the incoming CSR slots.
Each row lists predecessors. A dummy self-slot at a vertex of indegree zero has
probability zero because edge probabilities vanish outside the graph. -/
@[expose] noncomputable def rrBias (j : ℕ) : I :=
  let row (v : Fin n) := (rows v).map fun u => IC.edgeBias u v
  ((List.finRange n).flatMap row)[j]?.getD 0

/-- The edge at offset k in the incoming list of v uses the probability from its
predecessor to v, independently of the order and lengths of the other rows. -/
theorem rrBias_slot (v : Fin n) (k : ℕ) (hk : k < (rows v).length) :
    (rrBias IC rows (csrOffset rows v.val + k) : ℝ) = IC.edgeProb (rows v)[k] v := by
  dsimp only [rrBias]
  rw [getElem?_csrOffset rows (fun v u => IC.edgeBias u v) v k hk]
  rfl

private def testVertex : Code .standard 28 := ram[
  addr ← visB + vReg; jReg ← *addr ]

private def discover : Code .standard 28 := ram[
  *addr ← cOne;
  addr ← finB + finCnt; *addr ← vReg; finCnt ← finCnt + cOne;
  addr ← offB + vReg; jReg ← *addr;
  addr ← addr + cOne; jEndReg ← *addr;
  vReg ← jEndReg - jReg; iReg ← iReg + vReg;
  *pReg ← jReg; pReg ← pReg + cOne;
  *pReg ← jEndReg; pReg ← pReg + cOne ]

private def readTop : Code .standard 28 := ram[
  addr ← pReg - cOne; jEndReg ← *addr;
  addr ← addr - cOne; jReg ← *addr ]

-- In the dependent case the low digit is a CSR slot and the high digit is
-- the prefix of live bits. The stride is the address of the visited flags.
private def decode (history : Bool) : Code .standard 28 :=
  if history then ram[ vReg ← jReg % visB ] else .skip

private def cursor (history : Bool) := if history then vReg else jReg

private def advance (history : Bool) : Code .standard 28 :=
  if history then ram[
    uReg ← jReg - vReg; uReg ← uReg + jReg; jReg ← vReg;
    vReg ← jEndReg * visB; vReg ← uReg + vReg;
    vReg ← vReg + cOne; *addr ← vReg ]
  else ram[ vReg ← jReg + cOne; *addr ← vReg ]

private def successor : Code .standard 28 := ram[
  addr ← edgeB + jReg; vReg ← *addr ]

private def pop : Code .standard 28 := ram[ pReg ← addr ]

private def checkPC (b : ℕ) (h : Bool) := b + 23 + (decode h).size
private def failPC (b : ℕ) (h : Bool) := checkPC b h + 2 + (advance h).size

/-- The root draw is untagged. In independent mode the trial is at offset 24
and the exit at 33. Remembering the row prefix moves them to 25 and 39. -/
def rrSearch (b : ℕ) (history : Bool := false) : Program .standard 28 :=
  let test := checkPC b history
  let fail := failPC b history
  .rand vReg oldFinReg ::
  (testVertex.assemble (b + 1) ++
  (.branch (.eq jReg cOne) (b + 18) ::
  (discover.assemble (b + 4) ++
  (.branch (.eq pReg stkB) (fail + 6) ::
  (readTop.assemble (b + 19) ++ (decode history).assemble (b + 23) ++
  (.branch (.eq (cursor history) jEndReg) (fail + 4) ::
  .rand jEndReg jReg :: ((advance history).assemble (test + 2) ++
  (.branch (.eq jEndReg cZero) (b + 18) ::
  (successor.assemble (fail + 1) ++
  (.jump (b + 1) :: (pop.assemble (fail + 4) ++ [.jump (b + 18)])))))))))))

theorem length_rrSearch (b : ℕ) (h : Bool := false) :
    (rrSearch b h).length = if h then 39 else 33 := by
  simp only [rrSearch, List.length_cons, List.length_append, Code.length_assemble]
  cases h <;> rfl

variable {b w : ℕ} {p : Bernoulli.Code .standard 28} {h : Bool}

private structure Segments (p : Bernoulli.Code .standard 28) (b : ℕ) (h : Bool) : Prop where
  root : p.program[b]? = some (.rand vReg oldFinReg)
  test : p.program.Contains (b + 1) (testVertex.assemble (b + 1))
  seen : p.program[b + 3]? = some (.branch (.eq jReg cOne) (b + 18))
  enter : p.program.Contains (b + 4) (discover.assemble (b + 4))
  done : p.program[b + 18]? = some (.branch (.eq pReg stkB) (failPC b h + 6))
  top : p.program.Contains (b + 19) (readTop.assemble (b + 19))
  decode : p.program.Contains (b + 23) ((decode h).assemble (b + 23))
  exhausted : p.program[checkPC b h]? =
    some (.branch (.eq (cursor h) jEndReg) (failPC b h + 4))
  trial : p.program[checkPC b h + 1]? = some (.rand jEndReg jReg)
  save : p.program.Contains (checkPC b h + 2) ((advance h).assemble (checkPC b h + 2))
  failed : p.program[failPC b h]? = some (.branch (.eq jEndReg cZero) (b + 18))
  load : p.program.Contains (failPC b h + 1) (successor.assemble (failPC b h + 1))
  visit : p.program[failPC b h + 3]? = some (.jump (b + 1))
  leave : p.program.Contains (failPC b h + 4) (pop.assemble (failPC b h + 4))
  restart : p.program[failPC b h + 5]? = some (.jump (b + 18))

private theorem segments (hp : p.program.Contains b (rrSearch b h)) : Segments p b h := by
  simp only [rrSearch, List.append_assoc] at hp
  have a := hp.cons_tail
  have a' := a.append_right
  rw [Code.length_assemble] at a'
  have c := a'.cons_tail
  have c' := c.append_right
  rw [Code.length_assemble] at c'
  have d := c'.cons_tail
  have d' := d.append_right
  rw [Code.length_assemble] at d'
  have e := d'.append_right
  rw [Code.length_assemble] at e
  have f := e.cons_tail.cons_tail
  have f' := f.append_right
  rw [Code.length_assemble] at f'
  have g := f'.cons_tail
  have g' := g.append_right
  rw [Code.length_assemble] at g'
  have i := g'.cons_tail
  have i' := i.append_right
  rw [Code.length_assemble] at i'
  exact ⟨hp.head, a.append_left, a'.head, c.append_left, c'.head, d.append_left, d'.append_left,
    e.head, e.cons_tail.head, f.append_left, f'.head, g.append_left, g'.head,
    i.append_left, i'.head⟩

end Cslib.Algorithms.WordRAM.DFS

end

namespace Cslib.Algorithms.WordRAM.DFS

open Cslib.WordRAM Cslib.GameTheory.Network Cslib.OracleComp Reg
variable {n : ℕ} {G : Digraph (Fin n)} (IC : IndependentCascadeModel G)
  {incoming : Fin n → List (Fin n)} {b w : ℕ} {p : Bernoulli.Code .standard 28}

private structure Layout (w : ℕ)
    (incoming : Fin n → List (Fin n)) where
  off : ℕ
  edge : ℕ
  vis : ℕ
  fin : ℕ
  stk : ℕ
  init : Data 28
  offs : off + n + 1 ≤ vis
  edges : edge + csrOffset (rrRow incoming) n ≤ vis
  flags : vis + n ≤ fin
  output : fin + n ≤ stk
  width : Fits w (stk + 2 * n + init.regs iReg + rrCost incoming Finset.univ + 2)
  regs : DfsRegs off edge vis fin stk init
  csr : CSRAt (rrRow incoming) off edge init.mem

private def Fixed (r : Fin 28) : Prop := r.val < 18 ∨ r = compIdxReg ∨ r = oldFinReg

private structure SearchInv (l : Layout w incoming) (Z : Finset (Fin n)) (stack : List ℕ)
    (x : Data 28) : Prop where
  regs : ∀ r, Fixed r → x.regs r = l.init.regs r
  mem : ∀ a, a < l.vis ∨ l.stk + 2 * n ≤ a → x.mem a = l.init.mem a
  seen : VisAt Z l.vis x.mem
  count : x.regs finCnt = Z.card
  cost : x.regs iReg = l.init.regs iReg + rrCost incoming Z
  vertices : ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = Z ∧
    ∀ i (hi : i < L.length), x.mem (l.fin + i) = L[i].val
  depth : stack.length ≤ 2 * Z.card
  ptr : x.regs pReg = l.stk + stack.length
  saved : ∀ i (hi : i < stack.length), x.mem (l.stk + i) = stack[i]

variable {l : Layout w incoming} {Z : Finset (Fin n)} {st : List ℕ} {x y : Data 28}

private theorem SearchInv.dfs (h : SearchInv l Z st x) : DfsRegs l.off l.edge l.vis l.fin l.stk x :=
  dfsRegs_of_frame l.regs (fun r hr => h.regs r (.inl hr))

private theorem SearchInv.temp (h : SearchInv l Z st x) (hm : y.mem = x.mem)
    (hr : ∀ r : Fin 28, r.val < 23 → y.regs r = x.regs r) : SearchInv l Z st y := by
  refine ⟨fun r h' => (hr r ?_).trans (h.regs r h'), hm ▸ h.mem, hm ▸ h.seen,
    (hr _ (by decide)).trans h.count, (hr _ (by decide)).trans h.cost, hm ▸ h.vertices,
    h.depth, (hr _ (by decide)).trans h.ptr, hm ▸ h.saved⟩
  rcases h' with h' | rfl | rfl
  · omega
  · decide
  · decide

private theorem test_spec (h : SearchInv l Z st x) (v : Fin n) (hv : x.regs vReg = v.val) :
    ∃ y, ExecWithin w testVertex x y 2 ∧ SearchInv l Z st y ∧ y.regs vReg = v.val ∧
      y.regs addr = l.vis + v.val ∧ y.regs jReg = (decide (v ∈ Z)).toNat := by
  have := l.flags
  have := l.output
  have := l.width
  have hread := h.seen v
  wram_exec * [testVertex, h.dfs.hvis, hv, hread]
  exact ⟨h.temp rfl (by intro r hr; regs_lt), by wram_simp [hv], rfl, rfl⟩

private theorem grow_cost {v : Fin n} (hv : v ∉ Z) :
    rrCost incoming (insert v Z) = rrCost incoming Z + (rrRow incoming v).length := by
  rw [rrCost, Finset.sum_insert hv, Nat.add_comm, rrCost]

private theorem discover_spec (h : SearchInv l Z st x) (v : Fin n) (hv : v ∉ Z)
    (hval : x.regs vReg = v.val) (ha : x.regs addr = l.vis + v.val) :
    ∃ y, ExecWithin w discover x y 14 ∧ SearchInv l (insert v Z)
      (st ++ [csrOffset (rrRow incoming) v.val,
        csrOffset (rrRow incoming) v.val + (rrRow incoming v).length]) y := by
  have ho := l.offs
  have he := l.edges
  have hf := l.flags
  have hs := l.output
  have hw := l.width
  have hd := h.depth
  have hc := Finset.card_insert_of_notMem hv
  have hb : (insert v Z).card ≤ n := by simpa using Finset.card_le_univ (insert v Z)
  have hcost := grow_cost (incoming := incoming) hv
  have hm := rrCost_le_univ incoming (insert v Z)
  have hout := csrOffset_mono (rrRow incoming) v.isLt
  rw [csrOffset_succ (rrRow incoming) v.isLt] at hout
  have h₀ := (h.mem (l.off + v.val) (by omega)).trans (l.csr.1 _ v.isLt.le)
  have h₁ : x.mem (l.off + v.val + 1) =
      csrOffset (rrRow incoming) v.val + (rrRow incoming v).length := by
    rw [Nat.add_assoc, h.mem _ (by omega), l.csr.1 _ v.isLt, csrOffset_succ (rrRow incoming) v.isLt]
  obtain ⟨L, hnd, heq, harr⟩ := h.vertices
  have hlen : L.length = Z.card := (List.toFinset_card_of_nodup hnd).symm.trans
    (congrArg Finset.card heq)
  wram_exec * [discover, hval, ha, h.dfs.cone, h.dfs.hfin, h.dfs.hoff, h.count, h.cost,
    h.ptr, h₀, h₁]
  refine ⟨fun r hr => ?_, fun a ha => ?_, fun u => ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [← h.regs r hr]
    rcases hr with hr | rfl | rfl <;> regs_lt
  · update_simp using h.mem a ha
  · have := u.isLt
    update_simp using visAt_insert h.seen v u
  · wram_simp [hc]
  · wram_simp [hcost]
    omega
  · refine ⟨L ++ [v], ?_, by simp [heq], fun i hi => ?_⟩
    · simpa [List.nodup_append, hnd, List.disjoint_singleton, ← List.mem_toFinset,
        heq] using hv
    · simp only [List.length_append, List.length_singleton] at hi
      by_cases hi' : i < L.length
      · rw [List.getElem_append_left hi']
        update_simp using harr i hi'
      · obtain rfl : i = L.length := by omega
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        update_simp
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · wram_simp
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have hprev : Block.HoldsList l.stk st x.mem := fun j => h.saved j j.isLt
    refine (Block.HoldsList.append (hprev.frame ?_) ?_).get i hi
    · intro a ha hb
      update_simp
    · intro j
      fin_cases j <;> simp [Block.read]

variable {i j : ℕ}

private theorem top_spec (h : SearchInv l Z (st ++ [i, j]) x) :
    ∃ y, ExecWithin w readTop x y 4 ∧ SearchInv l Z (st ++ [i, j]) y ∧
      y.regs addr = l.stk + st.length ∧ y.regs jReg = i ∧ y.regs jEndReg = j := by
  have hd := h.depth
  have hp := h.ptr
  have hZ : Z.card ≤ n := by simpa using Finset.card_le_univ Z
  have hw := l.width
  simp only [List.length_append, List.length_cons, List.length_nil] at hd hp
  have h₀ : x.mem (l.stk + st.length) = i := by
    rw [h.saved _ (by simp), List.getElem_append_right le_rfl]
    simp
  have h₁ : x.mem (l.stk + st.length + 1) = j := by
    rw [Nat.add_assoc, h.saved _ (by simp), List.getElem_append_right (by omega)]
    simp
  have hsub : l.stk + (st.length + 2) - 1 = l.stk + st.length + 1 := by omega
  wram_exec * [readTop, h.dfs.cone, hp, h₀, h₁, hsub]
  exact ⟨h.temp rfl (by intro r hr; regs_lt), rfl, rfl, rfl⟩

private theorem pop_spec (h : SearchInv l Z (st ++ [i, j]) x)
    (ha : x.regs addr = l.stk + st.length) :
    ∃ y, ExecWithin w pop x y 1 ∧ SearchInv l Z st y := by
  have hd := h.depth
  have hZ : Z.card ≤ n := by simpa using Finset.card_le_univ Z
  have hw := l.width
  simp only [List.length_append, List.length_cons, List.length_nil] at hd
  wram_exec * [pop, ha]
  refine ⟨fun r hr => ?_, h.mem, h.seen, h.count, h.cost, h.vertices, by omega, rfl,
    fun k hk => ?_⟩
  · rw [← h.regs r hr]
    rcases hr with hr | rfl | rfl <;> regs_lt
  · rw [Data.set_mem, h.saved _ (by simp; omega), List.getElem_append_left hk]

private theorem save_spec (h : SearchInv l Z (st ++ [i, j]) x)
    (v : ℕ) : SearchInv l Z (st ++ [v, j]) (x.write (l.stk + st.length) v) := by
  have hd := h.depth
  have hp := h.ptr
  have hZ : Z.card ≤ n := by simpa using Finset.card_le_univ Z
  have hw := l.width
  have he := l.edges
  have hf := l.flags
  have hs := l.output
  simp only [List.length_append, List.length_cons, List.length_nil] at hd
  refine ⟨h.regs, fun a ha => ?_, fun u => ?_, h.count, h.cost, ?_,
    by simpa using h.depth, by simpa using hp, fun k hk => ?_⟩
  · update_simp using h.mem a ha
  · have := u.isLt
    update_simp using h.seen u
  · obtain ⟨L, hnd, heq, harr⟩ := h.vertices
    have hlen := List.toFinset_card_of_nodup hnd
    rw [heq] at hlen
    refine ⟨L, hnd, heq, fun a ha => ?_⟩
    update_simp using harr a ha
  · simp only [List.length_append, List.length_cons, List.length_nil] at hk
    have hread := h.saved k (by simpa using hk)
    by_cases hk' : k < st.length
    · rw [List.getElem_append_left hk'] at hread ⊢
      update_simp using hread
    rw [List.getElem_append_right (by omega)] at hread ⊢
    rcases (show k = st.length ∨ k = st.length + 1 by omega) with rfl | rfl
    · simp only [Nat.sub_self, List.getElem_cons_zero]
      update_simp
    · simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
        at hread ⊢
      update_simp using hread

private theorem successor_spec (h : SearchInv l Z st x) (u : Fin n)
    {k : ℕ} (hk : k < (rrRow incoming u).length)
    (hi : x.regs jReg = csrOffset (rrRow incoming) u.val + k) :
    ∃ y, ExecWithin w successor x y 2 ∧ SearchInv l Z st y ∧
      y.regs vReg = (rrRow incoming u)[k].val := by
  have hw := l.width
  have he := l.edges
  have hf := l.flags
  have hs := l.output
  have ht := csrOffset_add_lt (rrRow incoming) u hk
  have hr : x.mem (l.edge + (csrOffset (rrRow incoming) u.val + k)) =
      (rrRow incoming u)[k].val := by
    rw [h.mem _ (by omega), ← Nat.add_assoc, l.csr.2 u k hk]
  wram_exec * [successor, h.dfs.hedge, hi, hr]
  exact ⟨h.temp rfl (by intro r hr; regs_lt), rfl⟩

open Bernoulli

private abbrev SearchState (n : ℕ) := Cslib.Algorithms.Lean.DFS.State (Fin n)


open scoped unitInterval
open Cslib.Probability

private def bump (h : Bool) (z : ℕ) (a : Bool) := if h then 2 * z + a.toNat else 0

private def Valid (h : Bool) (i z : ℕ) := z < 2 ^ i ∧ (h = false → z = 0)

private theorem Valid.next {h : Bool} {z : ℕ} (hz : Valid h i z) (a : Bool) :
    Valid h (i + 1) (bump h z a) := by
  obtain ⟨hz, -⟩ := hz
  cases h <;> cases a <;> simp [Valid, bump, pow_succ] <;> omega

private structure Room (l : Layout w incoming) (h : Bool) : Prop where
  stride : h = true → csrOffset (rrRow incoming) n < l.vis
  fits : h = true → ∀ u, Fits w (l.vis * 2 ^ (rrRow incoming u).length)

variable {hist : Bool} {z : ℕ}

private theorem address_fit (room : Room l hist) (u : Fin n)
    (hi : i ≤ (rrRow incoming u).length) (hz : Valid hist i z) :
    Fits w (csrOffset (rrRow incoming) u.val + i + l.vis * z) := by
  have he := l.edges
  have hf := l.flags
  have hs := l.output
  have hw := l.width
  have h := csrOffset_mono (rrRow incoming) u.isLt
  rw [csrOffset_succ (rrRow incoming) u.isLt, Fin.eta] at h
  cases hist
  · rw [hz.2 rfl, Nat.mul_zero, Nat.add_zero]
    fits
  · have ht := room.stride rfl
    have hb : z + 1 ≤ 2 ^ (rrRow incoming u).length :=
      hz.1.trans_le (Nat.pow_le_pow_right (by decide) hi)
    have hm := Nat.mul_le_mul_left l.vis hb
    rw [Nat.mul_succ] at hm
    exact (room.fits rfl u).of_le (by omega)

private theorem decode_spec (room : Room l hist) (h : SearchInv l Z st x)
    (hi : x.regs jReg = i + l.vis * z) (hi' : i ≤ csrOffset (rrRow incoming) n)
    (hz : hist = false → z = 0) :
    ∃ y, ExecWithin w (decode hist) x y 1 ∧ SearchInv l Z st y ∧
      y.regs addr = x.regs addr ∧ y.regs jReg = i + l.vis * z ∧
      y.regs jEndReg = x.regs jEndReg ∧ y.regs (cursor hist) = i := by
  cases hist
  · refine ⟨x, ?_, h, rfl, hi, rfl, ?_⟩
    · exact Cslib.Program.ExecWithin.skip
    · simpa [cursor, hz rfl] using hi
  · have ht := room.stride rfl
    have hm : (i + l.vis * z) % l.vis = i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hw := l.width
    have hf := l.flags
    have hs := l.output
    simp only [decode, ↓reduceIte]
    wram_exec * [h.dfs.hvis, hi, hm]
    exact ⟨h.temp rfl (by intro r hr; regs_lt), rfl, hi, rfl, rfl⟩

private theorem advance_spec (h : SearchInv l Z (st ++ [i + l.vis * z, j]) x)
    (ha : x.regs addr = l.stk + st.length) (hi : x.regs jReg = i + l.vis * z)
    (hv : x.regs (cursor hist) = i) (a : Bool) (hb : x.regs jEndReg = a.toNat)
    (hw : Fits w (i + 1 + l.vis * bump hist z a)) :
    ∃ y, ExecWithin w (advance hist) x y (if hist then 7 else 2) ∧
      SearchInv l Z (st ++ [i + 1 + l.vis * bump hist z a, j]) y ∧
      y.regs jReg = i ∧ y.regs jEndReg = a.toNat := by
  have hd := h.depth
  have hZ : Z.card ≤ n := by simpa using Finset.card_le_univ Z
  have hf := l.width
  simp only [List.length_append, List.length_cons, List.length_nil] at hd
  cases hist
  · change x.regs jReg = i at hv
    simp only [bump, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hw ⊢
    simp only [advance, Bool.false_eq_true, ↓reduceIte]
    wram_exec * [h.dfs.cone, hv]
    refine ⟨save_spec (i := i + l.vis * z) ?_ _, hv, hb⟩
    exact h.temp rfl (by intro r hr; regs_lt)
  · change x.regs vReg = i at hv
    have eq : l.vis * z + (i + l.vis * z) + a.toNat * l.vis + 1 =
        i + 1 + l.vis * bump true z a := by
      simp only [bump, ↓reduceIte, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a.toNat,
        Nat.mul_right_comm l.vis 2 z]
      omega
    have fit := eq.symm ▸ hw
    simp only [advance, ↓reduceIte]
    wram_exec * [hi, hv, h.dfs.cone, h.dfs.hvis, hb, Nat.add_sub_cancel_left]
    rw [eq]
    refine ⟨save_spec (i := i + l.vis * z) ?_ _, by wram_simp [hv], hb⟩
    exact h.temp rfl (by intro r hr; regs_lt)


-- The row law can describe individual edge queries or the posterior of a
-- whole triggering set. The DFS simulation only needs its one-slot equation.
private structure SearchLaw (incoming : Fin n → List (Fin n)) (hist : Bool) (stride : ℕ)
    (bias : ℕ → I) where
  visit : ℕ → Fin n → SearchState n → PMF (SearchState n)
  row : ℕ → Fin n → List (Fin n) → ℕ → ℕ → SearchState n → PMF (SearchState n)
  seen : ∀ d u s, u ∈ s.visited → visit d u s = PMF.pure s
  fresh : ∀ d u s, u ∉ s.visited → visit (d + 1) u s =
    (row d u (rrRow incoming u) 0 0 ⟨insert u s.visited, s.finished⟩).bind fun t =>
      PMF.pure ⟨t.visited, u :: t.finished⟩
  nil : ∀ d u i z s, row d u [] i z s = PMF.pure s
  cons : ∀ d u vs i z s, u ∈ s.visited → Valid hist i z →
    ∀ hi : i < (rrRow incoming u).length,
    row d u ((rrRow incoming u)[i] :: vs) i z s =
      (PMF.coin (bias (csrOffset (rrRow incoming) u.val + i + stride * z))).bind fun a =>
        (if a then visit d (rrRow incoming u)[i] s else PMF.pure s).bind fun t =>
          row d u vs (i + 1) (bump hist z a) t

private structure Return (l : Layout w incoming) (b : ℕ) (st : List ℕ)
    (Z required : Finset (Fin n)) (pending extra : ℕ)
    (t : SearchState n) (out : State 28) (time : ℕ) : Prop where
  atTest : out.pc = b + 18
  inv : SearchInv l t.visited st out.data
  grows : required ⊆ t.visited
  lower : pending + rrCost incoming t.visited ≤ rrCost incoming Z + time
  upper : time + 64 * rrCost incoming Z ≤ 64 * rrCost incoming t.visited + 22 * pending + extra

variable {lay : Layout w incoming} {depth : ℕ} {s : SearchState n} {bias : ℕ → I}
  {law : SearchLaw incoming hist lay.vis bias}

private def Visits (lay : Layout w incoming) (law : SearchLaw incoming hist lay.vis bias)
    (p : Bernoulli.Code .standard 28) (b depth : ℕ) : Prop :=
  ∀ (v : Fin n) (s : SearchState n) (st : List ℕ) (x : Data 28),
    n ≤ s.visited.card + depth → SearchInv lay s.visited st x → x.regs vReg = v.val →
    Simulates bias w p ⟨b + 1, x⟩ (law.visit depth v s)
      (Return lay b st s.visited (insert v s.visited) 0 3)

private theorem row_spec (hp : Segments p b hist) (htag : checkPC b hist + 1 ∈ p.tagged)
    (room : Room lay hist) (ih : Visits lay law p b depth) (u : Fin n) (es : List (Fin n))
    (hu : u ∈ s.visited) (hDepth : n ≤ s.visited.card + depth)
    (he : (rrRow incoming u).drop i = es) (hlen : i + es.length = (rrRow incoming u).length)
    (hz : Valid hist i z)
    (h : SearchInv lay s.visited
      (st ++ [csrOffset (rrRow incoming) u.val + i + lay.vis * z,
        csrOffset (rrRow incoming) u.val + (rrRow incoming u).length]) x) :
    Simulates bias w p ⟨b + 18, x⟩ (law.row depth u es i z s)
      (Return lay b st s.visited s.visited es.length 9) := by
  induction es generalizing i z s x
  all_goals
    apply Simulates.branch hp.done
    have hne : x.regs pReg ≠ x.regs stkB := by
      rw [h.ptr, h.dfs.hstk, List.length_append]
      simp
    simp only [Cond.Holds, hne, ↓reduceIte]
    obtain ⟨y, hy, hy', ha, hcur, hend⟩ := top_spec h
    refine Simulates.block hp.top hy fun m hm => ?_
    have ht := csrOffset_mono (rrRow incoming) u.isLt
    rw [csrOffset_succ (rrRow incoming) u.isLt, Fin.eta] at ht
    obtain ⟨d, hd, hd', ha', hj, hend', hv⟩ := decode_spec room hy' hcur (by omega) hz.2
    refine Simulates.block hp.decode hd fun q hq => ?_
    apply Simulates.branch hp.exhausted
    simp only [Cond.Holds, hv, hend', hend, Nat.add_right_inj]
  case nil =>
    simp only [List.length_nil, Nat.add_zero] at hlen
    simp only [hlen, ↓reduceIte, law.nil]
    obtain ⟨r, hr, hr'⟩ := pop_spec hd' (ha'.trans ha)
    refine Simulates.block hp.leave hr fun k hk => ?_
    apply Simulates.jump hp.restart
    refine .done ⟨rfl, hr', Finset.Subset.refl _, ?_, ?_⟩ <;>
      simp only [List.length_nil] <;> omega
  case cons v es il =>
    rw [List.length_cons] at hlen
    have hi : i < (rrRow incoming u).length := by omega
    rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    rw [law.cons _ _ _ _ _ _ hu hz hi, ite_eq_right hi.ne]
    have hw := lay.width
    have hw' : 0 < w := hw.lt_of_pow_le (k := 0) (by omega)
    have trial := eval_trial bias (p := p) (s := ⟨checkPC b hist + 1, d⟩)
      hp.trial htag hw' (hj.symm ▸ address_fit room u hi.le hz)
    simp only [hj] at trial
    refine Simulates.instr
      (next := fun a : Bool => ⟨checkPC b hist + 2, d.set jEndReg a.toNat⟩) trial ?_
    intro a
    have hd'' : SearchInv lay _ _ (d.set jEndReg a.toNat) :=
      hd'.temp rfl fun r hr => by regs_lt
    obtain ⟨r, hr, hr', hcur', hbit⟩ := advance_spec (hist := hist) hd''
      (by wram_simp [ha', ha]) (by wram_simp [hj]) (by cases hist <;> exact hv) a
      (by wram_simp) (by simpa only [Nat.add_assoc _ i 1] using address_fit room u hi (hz.next a))
    refine Simulates.block hp.save hr fun k hk => ?_
    have hk' : k ≤ 7 := hk.trans (by split <;> decide)
    have follow : Simulates bias w p ⟨failPC b hist, r⟩
        (if a then law.visit depth (rrRow incoming u)[i] s else PMF.pure s)
        (Return lay b (st ++ [csrOffset (rrRow incoming) u.val + (i + 1) +
          lay.vis * bump hist z a, csrOffset (rrRow incoming) u.val + (rrRow incoming u).length])
          s.visited s.visited 0 7) := by
      apply Simulates.branch hp.failed
      simp only [Cond.Holds, hbit, hr'.dfs.czero]
      cases a with
      | false =>
        simp only [Bool.toNat_false, ↓reduceIte, Bool.false_eq_true]
        exact .done ⟨rfl, hr', Finset.Subset.refl _, by omega, by omega⟩
      | true =>
        simp only [Bool.toNat_true, Nat.one_ne_zero, ↓reduceIte]
        obtain ⟨o, ho, ho', hv'⟩ := successor_spec hr' u hi hcur'
        refine Simulates.block hp.load ho fun m hm => ?_
        apply Simulates.jump hp.visit
        refine (ih _ _ _ _ hDepth ho' hv').mono ?_
        rintro t o time ⟨pc, inv, grows, lo, up⟩
        exact ⟨pc, inv, (Finset.subset_insert _ _).trans grows, by omega, by omega⟩
    refine follow.bind ?_
    rintro t ⟨pc, data⟩ time ⟨hpc, inv, grows, lo, up⟩
    change pc = b + 18 at hpc
    subst pc
    have hcard := Finset.card_le_card grows
    have tail := il (i := i + 1) (s := t) (x := data) (grows hu) (by omega) he
      (by omega) (hz.next a) inv
    refine tail.mono ?_
    rintro a o q ⟨hpc, hinv, hg, hl, hu'⟩
    refine ⟨hpc, hinv, grows.trans hg, ?_, ?_⟩ <;> rw [List.length_cons] <;> omega

private theorem visits (hp : Segments p b hist) (htag : checkPC b hist + 1 ∈ p.tagged)
    (room : Room lay hist) (depth : ℕ) : Visits lay law p b depth := by
  induction depth
  all_goals
    intro v s st x hDepth hx hv
    obtain ⟨y, hy, hy', hv', ha, hseen⟩ := test_spec hx v hv
    refine Simulates.block hp.test hy fun m hm => ?_
    apply Simulates.branch hp.seen
    by_cases hs : v ∈ s.visited
    · simp only [Cond.Holds, hseen, hs, decide_true, Bool.toNat_true, hy'.dfs.cone,
        ↓reduceIte, law.seen _ _ _ hs, Finset.insert_eq_of_mem hs]
      exact .done ⟨rfl, hy', Finset.Subset.refl _, by omega, by omega⟩
    have hsize : (insert v s.visited).card ≤ n := by
      simpa using Finset.card_le_univ (insert v s.visited)
    have hcard := Finset.card_insert_of_notMem hs
  · omega
  · rename_i depth ih
    simp only [Cond.Holds, hseen, hs, decide_false, Bool.toNat_false, hy'.dfs.cone,
      Nat.zero_ne_one, ↓reduceIte, law.fresh _ _ _ hs]
    obtain ⟨z, hz, hz'⟩ := discover_spec hy' v hs hv' ha
    refine Simulates.block hp.enter hz fun r hr => ?_
    have row := row_spec hp htag room ih v (rrRow incoming v)
      (s := ⟨insert v s.visited, s.finished⟩) (i := 0) (st := st) (x := z)
      (Finset.mem_insert_self _ _) (by change n ≤ (insert v s.visited).card + depth; omega)
      List.drop_zero (Nat.zero_add _) (z := 0) (by simp [Valid]) (by simpa using hz')
    refine row.bind ?_
    rintro t o time ⟨pc, inv, grows, lo, up⟩
    have hd := grow_cost (incoming := incoming) hs
    have hp : 1 ≤ (rrRow incoming v).length := by
      simpa [rrCost] using card_le_rrCost incoming {v}
    change (rrRow incoming v).length + rrCost incoming t.visited ≤
      rrCost incoming (insert v s.visited) + time at lo
    change time + 64 * rrCost incoming (insert v s.visited) ≤ _ at up
    refine .done ⟨pc, inv, grows, ?_, ?_⟩ <;> dsimp only <;> omega

private theorem search_spec [Nonempty (Fin n)] (hp : p.program.Contains b (rrSearch b hist))
    (hroot : b ∉ p.tagged) (htag : checkPC b hist + 1 ∈ p.tagged)
    (off edge vis fin stk : ℕ)
    (ho : off + n + 1 ≤ vis) (he : edge + csrOffset (rrRow incoming) n ≤ vis)
    (hf : vis + n ≤ fin) (hs : fin + n ≤ stk)
    (hw : Fits w (stk + 2 * n + x.regs iReg + rrCost incoming Finset.univ + 2))
    (hr : DfsRegs off edge vis fin stk x) (hc : CSRAt (rrRow incoming) off edge x.mem)
    (hv : VisAt (∅ : Finset (Fin n)) vis x.mem)
    (hn : x.regs oldFinReg + 1 = n) (hcnt : x.regs finCnt = 0) (hptr : x.regs pReg = stk) :
    ∀ (model : SearchLaw incoming hist vis bias),
    (hist = true → csrOffset (rrRow incoming) n < vis) →
    (hist = true → ∀ u, Fits w (vis * 2 ^ (rrRow incoming u).length)) →
    Simulates bias w p ⟨b, x⟩ ((PMF.uniformOfFintype (Fin n)).bind fun v =>
      (model.visit n v ⟨∅, []⟩).bind fun t => PMF.pure t.visited)
      fun Z o time => o.pc = failPC b hist + 6 ∧ Z.Nonempty ∧
        rrCost incoming Z ≤ time ∧ time ≤ 64 * rrCost incoming Z + 5 ∧
        VisAt Z vis o.data.mem ∧ o.data.regs finCnt = Z.card ∧ o.data.regs pReg = stk ∧
        o.data.regs iReg = x.regs iReg + rrCost incoming Z ∧
        (∀ r : Fin 28, r.val < 18 ∨ r = compIdxReg ∨ r = oldFinReg →
          o.data.regs r = x.regs r) ∧
        (∀ a, a < vis ∨ stk + 2 * n ≤ a → o.data.mem a = x.mem a) ∧
        ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = Z ∧
          ∀ i (hi : i < L.length), o.data.mem (fin + i) = L[i].val := by
  intro model stride width
  let lay : Layout w incoming :=
    ⟨off, edge, vis, fin, stk, x, ho, he, hf, hs, hw, hr, hc⟩
  have start : SearchInv lay ∅ [] x := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, hv, hcnt, ?_, ⟨[], by simp⟩, le_rfl, hptr, ?_⟩
    · simp [lay, rrCost]
    · simp
  have seg := segments hp
  have hfit : Fits w (x.regs oldFinReg) := by fits
  have unif : Bernoulli.eval bias w p 1 ⟨b, x⟩ =
      (Probability.PMF.uniformOfFintype (Fin n)).map fun v =>
        RandCfg.running ⟨b + 1, x.set vReg v.val⟩ := by
    rw [eval_uniform _ (s := ⟨b, x⟩) seg.root hroot hfit]
    relabel_uniform (finCongr hn)
  refine Simulates.instr (next := fun v : Fin n => ⟨b + 1, x.set vReg v.val⟩) unif ?_
  intro v
  have visit := visits (lay := lay) (law := model) seg htag ⟨stride, width⟩ n v ⟨∅, []⟩ []
    (x.set vReg v.val) (by simp) (start.temp rfl (by intro r hr; regs_lt)) (by wram_simp)
  refine visit.bind ?_
  rintro t ⟨pc, data⟩ time ⟨hpc, inv, grows, lo, up⟩
  change pc = b + 18 at hpc
  subst pc
  have htop : data.regs pReg = stk := inv.ptr
  have hb : data.regs stkB = stk := inv.dfs.hstk
  apply Simulates.branch seg.done
  simp only [Cond.Holds, htop, hb, ↓reduceIte]
  simp only [Finset.insert_empty, Finset.singleton_subset_iff] at grows
  have hc0 : rrCost incoming ∅ = 0 := by simp [rrCost]
  simp only [hc0] at lo up
  exact .done ⟨rfl, ⟨v, grows⟩, by omega, by omega, inv.seen, inv.count, htop, inv.cost,
    inv.regs, inv.mem, inv.vertices⟩

private noncomputable def independent (incoming : Fin n → List (Fin n)) (stride : ℕ) :
    SearchLaw incoming false stride (rrBias IC (rrRow incoming)) where
  visit d u s := evalWith (spec := fun _ : Fin n × Fin n => Bool)
    IC.edgeTrial (rrVisit incoming d u s)
  row d u es _ _ s := evalWith (spec := fun _ : Fin n × Fin n => Bool)
    IC.edgeTrial (es.foldlM (rrScanStep (rrVisit incoming d) u) s)
  seen d u s hu := by cases d <;> simp [rrVisit, hu]
  fresh d u s hu := by simp only [rrVisit, hu, ↓reduceIte, evalWith_bind, evalWith_pure]
  nil _ _ _ _ _ := by simp
  cons d u vs i z s hu hz hi := by
    have slot : rrBias IC (rrRow incoming) (csrOffset (rrRow incoming) u.val + i) =
        IC.edgeBias (rrRow incoming u)[i] u := Subtype.ext (rrBias_slot IC _ u i hi)
    simp only [List.foldlM_cons, rrScanStep, evalWith_bind, evalWith_query, PMF.bind_bind,
      hz.2 rfl, Nat.mul_zero, Nat.add_zero, slot]
    apply congrArg (PMF.bind (IC.edgeTrial ((rrRow incoming u)[i], u)))
    funext a
    cases a
    · cases d <;> simp [rrVisit, hu]
    · rfl


public section

/-- Sample one RR set by a uniform root draw and online reverse DFS. The actual
instruction count lies between the number of inspected slots and 64 times that
number plus five. The list stored at `fin` enumerates the RR set without duplicates.
No initialization of the discovery array or the stack is required. -/
theorem rrSearch_spec [Nonempty (Fin n)] (hp : p.program.Contains b (rrSearch b))
    (hroot : b ∉ p.tagged) (htag : b + 24 ∈ p.tagged)
    (off edge vis fin stk : ℕ)
    (ho : off + n + 1 ≤ vis) (he : edge + csrOffset (rrRow incoming) n ≤ vis)
    (hf : vis + n ≤ fin) (hs : fin + n ≤ stk)
    (hw : Fits w (stk + 2 * n + x.regs iReg + rrCost incoming Finset.univ + 2))
    (hr : DfsRegs off edge vis fin stk x) (hc : CSRAt (rrRow incoming) off edge x.mem)
    (hv : VisAt (∅ : Finset (Fin n)) vis x.mem)
    (hn : x.regs oldFinReg + 1 = n) (hcnt : x.regs finCnt = 0) (hptr : x.regs pReg = stk) :
    Simulates (rrBias IC (rrRow incoming)) w p ⟨b, x⟩ (evalWith IC.rrHandler (rrDraw incoming))
      fun Z o time => o.pc = b + 33 ∧ Z.Nonempty ∧
        rrCost incoming Z ≤ time ∧ time ≤ 64 * rrCost incoming Z + 5 ∧
        VisAt Z vis o.data.mem ∧ o.data.regs finCnt = Z.card ∧ o.data.regs pReg = stk ∧
        o.data.regs iReg = x.regs iReg + rrCost incoming Z ∧
        (∀ r : Fin 28, r.val < 18 ∨ r = compIdxReg ∨ r = oldFinReg →
          o.data.regs r = x.regs r) ∧
        (∀ a, a < vis ∨ stk + 2 * n ≤ a → o.data.mem a = x.mem a) ∧
        ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = Z ∧
          ∀ i (hi : i < L.length), o.data.mem (fin + i) = L[i].val := by
  simp only [rrDraw, IndependentCascadeModel.rrHandler, evalWith_bind,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_uniform,
    evalWith_sumHandler_liftRight, evalWith_pure, Fintype.card_fin]
  exact search_spec hp hroot htag off edge vis fin stk ho he hf hs hw hr hc hv hn hcnt hptr
    (independent IC incoming vis) (by simp) (by simp)

end

namespace Triggering

open Cslib.GameTheory.Network.TriggeringModel

variable (M : TriggeringModel G) (rows : Fin n → List (Fin n))

private def live (u v : Fin n) (r : Reply G u) := decide (v ∈ r.val)

-- At position i the low bit is the most recent observation. The list index
-- supplies the depth, so no sentinel is needed for leading zeroes.
private noncomputable def posterior (u : Fin n) : ℕ → ℕ → PMF (Reply G u)
  | 0, _ => M.trigger u
  | i + 1, z =>
    let v := (rrRow rows u)[i]?.getD u
    PMF.conditionalSnd ((posterior u i (z / 2)).map fun r => (live u v r, r)) (z % 2 == 1)

private noncomputable def biasOf (p : PMF Bool) : I :=
  ⟨(p true).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using p.coe_le_one true)⟩

private theorem coin_biasOf (p : PMF Bool) : PMF.coin (biasOf p) = p := by
  have h := PMF.sum_toReal p
  rw [Fintype.sum_bool] at h
  ext b
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (p.apply_ne_top _)).mp
  rw [PMF.coin_apply_toReal]
  cases b
  · exact sub_eq_of_eq_add' h.symm
  · rfl

/-- Preprocessed triggering distribution. Address `slot + stride * z` supplies the
probability of the next live edge given the prefix `z` of the current row. -/
public noncomputable def rowBias (stride j : ℕ) : I :=
  let label (u v : Fin n) :=
    let i := j % stride - csrOffset (rrRow rows) u.val
    biasOf ((posterior M rows u i (j / stride)).map (live u v))
  ((List.finRange n).flatMap fun u => (rrRow rows u).map (label u))[j % stride]?.getD 0

variable {stride : ℕ}

private theorem trial (hs : csrOffset (rrRow rows) n < stride) (u : Fin n)
    (hi : i < (rrRow rows u).length) (z : ℕ) :
    PMF.coin (rowBias M rows stride (csrOffset (rrRow rows) u.val + i + stride * z)) =
      (posterior M rows u i z).map (live u (rrRow rows u)[i]) := by
  have ht := (csrOffset_add_lt (rrRow rows) u hi).trans hs
  have hd : 0 < stride := by omega
  unfold rowBias
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht, Nat.add_mul_div_left _ _ hd,
    Nat.div_eq_of_lt ht, Nat.zero_add, getElem?_csrOffset (rrRow rows) _ u i hi, Option.getD_some,
    Nat.add_sub_cancel_left, coin_biasOf]

private theorem posterior_next (u : Fin n) (hi : i < (rrRow rows u).length)
    (z : ℕ) (a : Bool) :
    posterior M rows u (i + 1) (bump true z a) =
      PMF.conditionalSnd ((posterior M rows u i z).map fun r =>
        (live u (rrRow rows u)[i] r, r)) a := by
  have hdiv : bump true z a / 2 = z := by cases a <;> simp [bump]; omega
  have hmod : (bump true z a % 2 == 1) = a := by cases a <;> simp [bump]
  rw [posterior, hdiv, hmod, List.getElem?_eq_getElem hi, Option.getD_some]

private noncomputable def lawOf [DecidableRel G.Adj]
    (hrows : rows = fun v => (G.inNeighbors v).toList)
    (hs : csrOffset (rrRow rows) n < stride) :
    SearchLaw rows true stride (rowBias M rows stride) where
  visit d u s := evalWith M.trigger (TriggeringModel.rrVisit G d u s)
  row d u es i z s := (posterior M rows u i z).bind fun r =>
    evalWith M.trigger ((es.filter (fun v => live u v r)).foldlM
      (fun t v => TriggeringModel.rrVisit G d v t) s)
  seen d u s hu := by cases d <;> simp [TriggeringModel.rrVisit, hu]
  fresh d u s hu := by
    simp only [TriggeringModel.rrVisit, hu, ↓reduceIte, evalWith_bind, evalWith_query,
      evalWith_pure, posterior, PMF.bind_bind]
    have hr : ∀ r, liveRow G u r = (rrRow rows u).filter (fun v => live u v r) := by
      intro r
      subst rows
      unfold liveRow live
      congr
      funext v
      congr 2
    simp only [hr]
  nil _ _ _ _ _ := by simp
  cons d u vs i z s _ _ hi := by
    let f := live (G := G) u (rrRow rows u)[i]
    let visit (t) (v) := TriggeringModel.rrVisit G d v t
    let tail (r : Reply G u) (t : SearchState n) :=
      evalWith M.trigger ((vs.filter (fun v => live u v r)).foldlM visit t)
    let step (a : Bool) := if a then evalWith M.trigger (visit s (rrRow rows u)[i]) else PMF.pure s
    rw [trial M rows hs u hi]
    -- Reveal the bit, then resume the row under its conditional law after the visit.
    have reveal := congrArg (fun q : PMF (PMF (SearchState n)) => q.bind id)
      (PMF.bind_pure_eq_bind_conditionalSnd_map (posterior M rows u i z) f
        fun a r => (step a).bind (tail r))
    simp only [PMF.bind_bind, PMF.pure_bind, id_eq] at reveal
    refine Eq.trans ?_ (reveal.trans ?_)
    · apply congrArg (PMF.bind _)
      funext r
      simp only [List.filter_cons, step, f, tail, visit]
      split <;> simp only [List.foldlM_cons, evalWith_bind, PMF.pure_bind]
    · apply congrArg (PMF.bind _)
      funext a
      rw [PMF.bind_map, posterior_next M rows u hi, PMF.bind_comm]
      rfl

/-- A uniform root followed by indexed conditional edge trials realizes an
arbitrary triggering law. The width covers a binary history for one row and
the stride is the first address after the read-only region. -/
public theorem search [Nonempty (Fin n)] [DecidableRel G.Adj]
    (hrows : incoming = fun v => (G.inNeighbors v).toList)
    (hp : p.program.Contains b (rrSearch b true))
    (hroot : b ∉ p.tagged) (htag : b + 25 ∈ p.tagged)
    (off edge vis fin stk : ℕ)
    (ho : off + n + 1 ≤ vis) (he : edge + csrOffset (rrRow incoming) n ≤ vis)
    (hwidth : ∀ u, Fits w (vis * 2 ^ (rrRow incoming u).length))
    (hf : vis + n ≤ fin) (hs : fin + n ≤ stk)
    (hw : Fits w (stk + 2 * n + x.regs iReg + rrCost incoming Finset.univ + 2))
    (hr : DfsRegs off edge vis fin stk x) (hc : CSRAt (rrRow incoming) off edge x.mem)
    (hv : VisAt (∅ : Finset (Fin n)) vis x.mem)
    (hn : x.regs oldFinReg + 1 = n) (hcnt : x.regs finCnt = 0) (hptr : x.regs pReg = stk) :
    Simulates (rowBias M incoming vis) w p ⟨b, x⟩ (evalWith M.rrHandler (TriggeringModel.rrDraw G))
      fun Z o time => o.pc = b + 39 ∧ Z.Nonempty ∧
        rrCost incoming Z ≤ time ∧ time ≤ 64 * rrCost incoming Z + 5 ∧
        VisAt Z vis o.data.mem ∧ o.data.regs finCnt = Z.card ∧ o.data.regs pReg = stk ∧
        o.data.regs iReg = x.regs iReg + rrCost incoming Z ∧
        (∀ r : Fin 28, r.val < 18 ∨ r = compIdxReg ∨ r = oldFinReg →
          o.data.regs r = x.regs r) ∧
        (∀ a, a < vis ∨ stk + 2 * n ≤ a → o.data.mem a = x.mem a) ∧
        ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = Z ∧
          ∀ i (hi : i < L.length), o.data.mem (fin + i) = L[i].val := by
  have hstride : csrOffset (rrRow incoming) n < vis := by
    -- At equality the edge array starts at zero and overlaps the final offset.
    -- Every edge word is a vertex, whereas that offset is at least n.
    by_contra! h
    have small (j : ℕ) (hj : j ≤ n) (ha : off + n < csrOffset (rrRow incoming) j) :
        x.mem (off + n) < n := by
      induction j with
      | zero => simp at ha
      | succ j ih =>
        by_cases lt : off + n < csrOffset (rrRow incoming) j
        · exact ih (by omega) lt
        rw [csrOffset_succ _ hj] at ha
        have slot := hc.2 ⟨j, hj⟩ (off + n - csrOffset (rrRow incoming) j) (by omega)
        simp only at slot
        rw [show edge + csrOffset (rrRow incoming) j +
          (off + n - csrOffset (rrRow incoming) j) = off + n by omega] at slot
        rw [slot]
        exact Fin.isLt _
    have last := small n le_rfl (by omega)
    rw [hc.1 n le_rfl] at last
    omega
  simp only [TriggeringModel.rrDraw, TriggeringModel.rrHandler, evalWith_bind,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_uniform,
    evalWith_sumHandler_liftRight, evalWith_pure, Fintype.card_fin]
  exact search_spec hp hroot htag off edge vis fin stk ho he hf hs hw hr hc hv hn hcnt hptr
    (lawOf M incoming hrows hstride) (fun _ => hstride) (fun _ => hwidth)

end Triggering

end Cslib.Algorithms.WordRAM.DFS
