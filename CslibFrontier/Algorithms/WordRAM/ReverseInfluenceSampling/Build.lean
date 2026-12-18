/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ReverseInfluenceSampling.Exploration
public import CslibFrontier.Algorithms.WordRAM.ReverseInfluenceSampling.Packed
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import CslibFrontier.GameTheory.Network.ReverseInfluenceSampling
import CslibFrontier.Algorithms.WordRAM.DFS.Collect
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Building a reverse sample buffer on the word RAM

Algorithm 1 of [BorgsBrautbarChayesLucier2016], p. 6, checks the budget between
completed samples. Each iteration stores the length followed by the discovered
vertices and clears just those flags. The last search finishes even if it reaches or exceeds
the budget. Each search inspects at least one slot, so the simulation uses the same
B coordinates as the online sampler. Unused coordinates occupy no buffer space.

## Main definitions

* `risInput` places the seed count and inspection budget before the padded CSR.
* `Sampling.code` appends completed samples while the cumulative count is below the budget.

## Main results

* `Sampling.code_spec` relates the packed buffer to the coverage of the stopped prefix.
  It also bounds elapsed instructions and the space needed for greedy selection.

## References

* [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §3, Algorithm 1, p. 6 and Lemma 3.4, p. 7.
-/

namespace Cslib.Algorithms.WordRAM

open Cslib.WordRAM DFS DFS.Reg Cslib.GameTheory.Network Cslib.OracleComp Bernoulli

variable {n B k w : ℕ} {incoming : Fin n → List (Fin n)} {G : Digraph (Fin n)}
  {x : Data 28}

/-- Input words for Algorithm 1. The seed count and budget precede the incoming
CSR graph, with a self-slot at every empty row. The read-only bias table is
`rrBias IC (rrRow incoming)` in the same order as the CSR slots. -/
@[expose] public def risInput (incoming : Fin n → List (Fin n)) (k B : ℕ) : List ℕ :=
  k :: B :: (Graph.mk n (rrRow incoming)).encodeCSR

/-- A linear bound for the CSR, budget, counters, DFS stack, packed samples, scores,
and inverse incidence lists. The seed count must fit separately. `mSlot` counts padded
incoming slots, including one per empty row. -/
@[expose] public def risWordBound (n mSlot B : ℕ) : ℕ := 32 * (n + mSlot + B + 1)

namespace Sampling

private def setup : Cslib.WordRAM.Code .standard 28 := ram[
  cOne ← #1; cThree ← #3;
  compIdxReg ← *cOne; addr ← #2; revOffB ← *addr;
  nVerts ← *cThree; addr ← #4; vReg ← *addr;
  offB ← #5; edgeB ← offB + nVerts; edgeB ← edgeB + cOne;
  visB ← edgeB + vReg; finB ← visB + nVerts; stkB ← finB + nVerts;
  pReg ← stkB; ordB ← stkB + nVerts; ordB ← ordB + nVerts;
  curB ← ordB; oldFinReg ← nVerts - cOne ]

private def header : Cslib.WordRAM.Code .standard 28 := ram[
  *curB ← finCnt; curB ← curB + cOne ]

/-- Append the length and discovery order of one RR set, clearing its visited bits. -/
public def record := header.seq collectCode

private def handoff : Cslib.WordRAM.Code .standard 28 := ram[ offB ← ordB ]

private def start (n mSlot : ℕ) : ℕ := 5 + n + 1 + mSlot

private def buffer (n mSlot : ℕ) : ℕ := start n mSlot + n + n + 2 * n

attribute [local wram_arith] start buffer risWordBound

private structure Ready (rows : Fin n → List (Fin n)) (k B : ℕ) (x : Data 28) : Prop where
  dfs : let a := start n (csrOffset rows n)
        DfsRegs 5 (5 + n + 1) a (a + n) (a + n + n) x
  csr : CSRAt rows 5 (5 + n + 1) x.mem
  flags : VisAt (∅ : Finset (Fin n)) (start n (csrOffset rows n)) x.mem
  ptr : x.regs pReg = start n (csrOffset rows n) + n + n
  count : x.regs finCnt = 0
  upper : x.regs oldFinReg + 1 = n
  verts : x.regs nVerts = n
  seeds : x.regs compIdxReg = k
  budget : x.regs revOffB = B
  base : x.regs ordB = buffer n (csrOffset rows n)
  lo : buffer n (csrOffset rows n) ≤ x.regs curB
  hi : x.regs curB ≤ buffer n (csrOffset rows n) + 2 * x.regs iReg

/-- The padded CSR has one slot per unit of full-graph inspection cost. -/
public theorem csrOffset_rrRow (incoming : Fin n → List (Fin n)) :
    csrOffset (rrRow incoming) n = rrCost incoming Finset.univ := by
  rw [csrOffset_eq_outDegreeSum, Cslib.Algorithms.Lean.DFS.outDegreeSum, ← Fin.sum_univ_def, rrCost]

private theorem input_length :
    (risInput incoming k B).length + 1 = start n (csrOffset (rrRow incoming) n) := by
  rw [risInput, List.length_cons, List.length_cons, Graph.length_encodeCSR]
  simp only [Graph.m]
  wram_omega

private theorem setup_spec (hn : 0 < n)
    (hw : Fits w (risWordBound n (csrOffset (rrRow incoming) n) B)) :
    ∃ y, ExecWithin w setup (Data.init (risInput incoming k B)) y 19 ∧
      Ready (rrRow incoming) k B y ∧ y.regs iReg = 0 ∧
      y.regs curB = buffer n (csrOffset (rrRow incoming) n) := by
  let H := Graph.mk n (rrRow incoming)
  let mSlot := H.m
  let data : Data 28 := Data.init (risInput incoming k B)
  have shift (a : ℕ) : data.mem (a + 3) = (Data.init H.encodeCSR : Data 28).mem (a + 1) := rfl
  have csr : CSRAt (rrRow incoming) 5 (5 + n + 1) data.mem := by
    obtain ⟨ho, he⟩ := H.csrAt_init
    refine ⟨fun u hu => ?_, fun u i hi => ?_⟩
    · rw [show 5 + u = (2 + u) + 3 by omega, shift]
      rw [show 2 + u + 1 = 3 + u by omega]
      exact ho u hu
    · let a := 2 + n + 1 + csrOffset (rrRow incoming) u.val + i
      rw [show 5 + n + 1 + csrOffset (rrRow incoming) u.val + i = a + 3 by omega,
        shift, show a + 1 = 3 + n + 1 + csrOffset (rrRow incoming) u.val + i by omega]
      exact he u i hi
  have len : (risInput incoming k B).length + 1 = start n mSlot := input_length
  have empty (a : ℕ) (ha : start n mSlot ≤ a) : data.mem a = 0 :=
    Data.init_mem_of_length_lt (by omega)
  have hk' : data.mem 1 = k := rfl
  have hr : data.mem 2 = B := rfl
  have hn' : data.mem 3 = n := rfl
  have hSlots : data.mem 4 = mSlot := rfl
  change Fits w (risWordBound n mSlot B) at hw
  unfold risWordBound at hw
  change ∃ y, ExecWithin w setup data y 19 ∧ _
  wram_exec * [setup, hk', hr, hn', hSlots]
  refine ⟨⟨?_, csr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · constructor <;> wram_simp [data, Data.init_regs, start, mSlot, H, Graph.m]
  · intro u
    simp only [Data.set_mem, Finset.notMem_empty, decide_false, Bool.toNat_false]
    exact empty _ (Nat.le_add_right _ _)
  all_goals wram_simp [data, Data.init_regs, buffer, start, mSlot, H, Graph.m]
  all_goals omega

/-- Collect a completed reverse search in the packed buffer. The earlier records and
input words before the DFS workspace are untouched. -/
public theorem record_exec {off edge a o : ℕ} {y : Data 28} (L : List (Fin n)) (hnd : L.Nodup)
    (hd : DfsRegs off edge a (a + n) (a + n + n) y) (hcur : y.regs curB = o)
    (hspace : a + n + n + 2 * n ≤ o) (hf : Fits w (o + 1 + L.length))
    (hv : VisAt L.toFinset a y.mem) (hc : y.regs finCnt = L.length)
    (ha : ∀ i (hi : i < L.length), y.mem (a + n + i) = L[i].val) :
    ∃ z, ExecWithin w record y z (2 + (9 * L.length + 5)) ∧
      VisAt (∅ : Finset (Fin n)) a z.mem ∧
      (∀ i (hi : i < L.length), z.mem (o + 1 + i) = L[i].val) ∧
      z.regs curB = o + 1 + L.length ∧ z.regs finCnt = 0 ∧ z.mem o = L.length ∧
      (∀ j, j < a ∨ a + n + n + 2 * n ≤ j ∧ j < o → z.mem j = y.mem j) ∧
      (∀ r : Fin 28, r ≠ curB ∧ r ≠ finCnt ∧ r.val < 23 → z.regs r = y.regs r) := by
  have hL : L.length ≤ n := by simpa using hnd.length_le_card
  let mid := (y.write (o) L.length).set curB (o + 1)
  have hhead : ExecWithin w header y mid 2 := by
    wram_exec * [header, mid, hcur, hc, hd.cone]
  have hb : ∀ i, i < o → mid.mem i = y.mem i := by
    intro i h
    simp [mid, Data.write_mem, Function.update_of_ne h.ne]
  have hflags : VisAt L.toFinset a mid.mem := fun u =>
    (hb _ (by omega)).trans (hv u)
  obtain ⟨z, hz, hzv, harr, hptr, hcnt, hmem, hregs⟩ := collectCode_spec L a (a + n)
    (o + 1) le_rfl (by omega) hf (x := mid) hd.czero hd.cone hd.hvis
    hd.hfin rfl hc (fun u hu => by simpa [hu] using hflags u)
    (fun i h => (hb _ (by omega)).trans (ha i h))
  have keep (r : Fin 28) (h : r ≠ curB ∧ r ≠ finCnt ∧ r.val < 23) :
      z.regs r = y.regs r := by
    obtain ⟨hne, hcnt, hr⟩ := h
    rw [hregs r hne hcnt (by reg_ne) (by reg_ne) (by reg_ne)]
    unfold mid
    regs_lt
  refine ⟨z, hhead.seq hz, hzv, harr, hptr, hcnt, ?_, ?_, keep⟩
  · rw [hmem _ (by omega)]
    simp [mid, Data.write_mem]
  · intro j hj
    rw [hmem _ (by omega), hb _ (by omega)]

private theorem record_spec {rows : Fin n → List (Fin n)} (hx : Ready rows k B x)
    {y : Data 28} (L : List (Fin n)) (hnd : L.Nodup)
    (hf : Fits w (x.regs curB + 1 + L.length))
    (hv : VisAt L.toFinset (start n (csrOffset rows n)) y.mem)
    (hc : y.regs finCnt = L.length) (hp : y.regs pReg = start n (csrOffset rows n) + n + n)
    (hi : x.regs iReg + L.length ≤ y.regs iReg) (hl : 1 ≤ L.length)
    (hr : ∀ r : Fin 28, r.val < 18 ∨ r = compIdxReg ∨ r = oldFinReg → y.regs r = x.regs r)
    (hm : ∀ a, a < start n (csrOffset rows n) ∨ buffer n (csrOffset rows n) ≤ a →
      y.mem a = x.mem a)
    (ha : ∀ i (hi : i < L.length), y.mem (start n (csrOffset rows n) + n + i) = L[i].val) :
    ∃ z, ExecWithin w record y z (2 + (9 * L.length + 5)) ∧ Ready rows k B z ∧
      z.regs iReg = y.regs iReg ∧ z.regs curB = x.regs curB + 1 + L.length ∧
      z.mem (x.regs curB) = L.length ∧
      (∀ i (hi : i < L.length), z.mem (x.regs curB + 1 + i) = L[i].val) ∧
      (∀ a, buffer n (csrOffset rows n) ≤ a → a < x.regs curB → z.mem a = x.mem a) := by
  let a := start n (csrOffset rows n)
  have hlo := hx.lo
  have hhi := hx.hi
  have hspace : a + n + n + 2 * n ≤ x.regs curB := hx.lo
  have hd := dfsRegs_of_frame hx.dfs (fun r h => hr r (.inl h))
  have hcur := hr curB (.inl (by decide))
  obtain ⟨z, hz, hzv, harr, hptr, hcnt, hlen, hmem, keep⟩ :=
    record_exec L hnd hd hcur hspace hf hv hc ha
  have pre (i : ℕ) (hi : i < 5 + n + 1 + csrOffset rows n) : z.mem i = x.mem i := by
    change i < a at hi
    rw [hmem _ (.inl hi), hm _ (.inl hi)]
  have low (r : Fin 28) (hr' : r.val < 18) (hne : r ≠ curB) : z.regs r = x.regs r :=
    (keep r ⟨hne, by reg_ne, by omega⟩).trans (hr r (.inl hr'))
  refine ⟨z, hz, ?_, keep iReg (by decide), hptr, hlen, harr, ?_⟩
  · refine ⟨?_, ?_, hzv, ?_, hcnt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hx.dfs
      constructor <;> exact (low _ (by decide) (by decide)).trans (by assumption)
    · exact hx.csr.of_eqOn (fun _ _ => pre _ (by omega)) (fun _ _ => pre _ (by omega))
    · exact (keep pReg (by decide)).trans hp
    · rw [keep oldFinReg (by decide)]
      exact (congrArg (· + 1) (hr oldFinReg (by simp))).trans hx.upper
    · exact (low _ (by decide) (by decide)).trans hx.verts
    · rw [keep compIdxReg (by decide)]
      exact (hr compIdxReg (by simp)).trans hx.seeds
    · exact (low _ (by decide) (by decide)).trans hx.budget
    · exact (low _ (by decide) (by decide)).trans hx.base
    · rw [hptr]
      omega
    · rw [hptr, keep iReg (by decide)]
      omega
  · intro i hi hj
    rw [hmem _ (.inr ⟨hi, hj⟩), hm _ (.inr hi)]

private def exitPC : ℕ := setup.size + 35 + record.size + 1

/-- The sampling stage, starting at instruction zero. It falls through to seed
selection after moving the start of the buffer into `offB`. -/
public def code : Program .standard 28 :=
  setup.assemble 0 ++
  (.branch (.lt iReg revOffB) (setup.size + 2) :: .jump exitPC ::
  (rrSearch (setup.size + 2) ++ (record.assemble (setup.size + 35) ++
  (.jump setup.size :: handoff.assemble exitPC))))

/-- The unique indexed trial inside the sampling loop. -/
public def trialPC : ℕ := setup.size + 2 + 24

/-- The uniform root draw precedes the edge trial by 24 instructions. -/
public def rootPC : ℕ := setup.size + 2

public theorem rootPC_ne_trialPC : rootPC ≠ trialPC := by
  decide

variable {p : Bernoulli.Code .standard 28} {N : ℕ}

private structure Loop (p : Bernoulli.Code .standard 28) : Prop where
  more : p.program[setup.size]? = some (.branch (.lt iReg revOffB) (setup.size + 2))
  exit : p.program[setup.size + 1]? = some (.jump exitPC)
  draw : p.program.Contains (setup.size + 2) (rrSearch (setup.size + 2))
  save : p.program.Contains (setup.size + 35) (record.assemble (setup.size + 35))
  back : p.program[setup.size + 35 + record.size]? = some (.jump setup.size)
  root : rootPC ∉ p.tagged
  trial : trialPC ∈ p.tagged

private structure Built (k B : ℕ)
    (incoming : Fin n → List (Fin n)) (x : Data 28) (ω : Fin N → Finset (Fin n))
    (out : State 28) (time : ℕ) : Prop where
  pc : out.pc = exitPC
  ready : Ready (rrRow incoming) k B out.data
  lower : B ≤ x.regs iReg + time
  upper : time + 88 * x.regs iReg ≤ 88 * (B + rrCost incoming Finset.univ) + 1
  used : out.data.regs iReg ≤ B + rrCost incoming Finset.univ
  frame : ∀ a, buffer n (csrOffset (rrRow incoming) n) ≤ a → a < x.regs curB →
    out.data.mem a = x.mem a
  packed : ∃ ls : List (List (Fin n)), Packed out.data.mem (x.regs curB) (out.data.regs curB) ls ∧
    rrCoverage (fun i => (ls.get i).toFinset) =
      rrCoverage (fun i : ↥(rrPrefix (rrCost incoming) (B - x.regs iReg) ω) => ω i)

private theorem cons_coverage (L : List (Fin n)) (ls : List (List (Fin n))) (S : Finset (Fin n)) :
    rrCoverage (fun i => ((L :: ls).get i).toFinset) S =
      (if (S ∩ L.toFinset).Nonempty then 1 else 0) +
      rrCoverage (fun i => (ls.get i).toFinset) S := by
  simp only [rrCoverage_eq_card_filter, Finset.card_filter, Nat.cast_add, Nat.cast_sum,
    Nat.cast_ite,
    Nat.cast_zero, Nat.cast_one, List.length_cons, Fin.sum_univ_succ]
  rfl

private theorem empty_build [Nonempty (Fin n)] (IC : IndependentCascadeModel G)
    (incoming : Fin n → List (Fin n)) (N : ℕ) :
    evalWith IC.rrHandler (rrBuild incoming N 0) = PMF.pure (fun _ => ∅) := by
  cases N <;> simp [rrBuild]

variable [Nonempty (Fin n)] (IC : IndependentCascadeModel G)

private theorem loop_spec (hp : Loop p)
    (hw : Fits w (risWordBound n (rrCost incoming Finset.univ) B))
    (hx : Ready (rrRow incoming) k B x)
    (hxB : x.regs iReg < B + rrCost incoming Finset.univ) (hN : B - x.regs iReg ≤ N) :
    Simulates (rrBias IC (rrRow incoming)) w p ⟨setup.size, x⟩
      (evalWith IC.rrHandler (rrBuild incoming N (B - x.regs iReg)))
      (Built k B incoming x) := by
  induction N using Nat.strong_induction_on generalizing x with
  | ind N ih =>
    apply Simulates.branch hp.more
    simp only [Cond.Holds, hx.budget]
    by_cases hB : x.regs iReg < B
    case neg =>
      rw [ite_eq_right hB, Nat.sub_eq_zero_of_le (by omega), empty_build]
      apply Simulates.jump hp.exit
      refine .done ⟨rfl, hx, by omega, by omega, hxB.le, fun _ _ _ => rfl,
        [], .nil _, ?_⟩
      funext S
      simp [rrCoverage_eq_card_filter, rrPrefix]
    have hpos : 0 < B - x.regs iReg := by omega
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    simp only [hB, ↓reduceIte, rrBuild, hpos.ne', evalWith_bind, evalWith_pure]
    let mSlot := csrOffset (rrRow incoming) n
    let a := start n mSlot
    have hSlots : mSlot = rrCost incoming Finset.univ := csrOffset_rrRow incoming
    have hf : Fits w (a + n + n + 2 * n + x.regs iReg + rrCost incoming Finset.univ + 2) := by
      wram_omega
    refine (rrSearch_spec IC hp.draw
      hp.root hp.trial
      5 (5 + n + 1) a (a + n) (a + n + n) (Nat.le_add_right _ _)
      le_rfl le_rfl le_rfl hf hx.dfs hx.csr hx.flags hx.upper hx.count hx.ptr).bind ?_
    rintro Z ⟨pc, y⟩ time ⟨hpc, hne, lo, up, hv, hc, hptr, hi, hr, hmem, L, hL, heq, ha⟩
    simp only at hpc hi
    subst pc
    have hcard := card_le_rrCost incoming Z
    have hmax := rrCost_le_univ incoming Z
    have hZ := Finset.card_pos.mpr hne
    have hlen : L.length = Z.card := (List.toFinset_card_of_nodup hL).symm.trans
      (congrArg Finset.card heq)
    have hf' : Fits w (x.regs curB + 1 + L.length) := by
      have h : x.regs curB ≤ buffer n mSlot + _ := hx.hi
      wram_omega
    obtain ⟨z, hz, hready, hcost, hcur, hhead, hdata, hframe⟩ :=
      record_spec hx (y := y) L hL hf' (heq.symm ▸ hv : VisAt L.toFinset a y.mem)
        (hc.trans hlen.symm) hptr (by omega) (by omega) hr hmem ha
    refine Simulates.block hp.save hz fun r hr' => ?_
    apply Simulates.jump hp.back
    have hsub : B - x.regs iReg - rrCost incoming Z = B - z.regs iReg := by omega
    rw [hsub]
    refine (ih N (Nat.lt_succ_self N) hready (by omega) (by omega)).bind ?_
    rintro tail out q ⟨pc, ready, lower, upper, used, frame, ls, packed, coverage⟩
    refine .done ⟨pc, ready, by omega, by omega, used,
      fun i hi' hi'' => (frame i hi' (by omega)).trans (hframe i hi' hi''), L :: ls,
      .cons hL ?_ ?_ ?_, ?_⟩
    · exact (frame _ hx.lo (by omega)).trans hhead
    · intro i h
      have := hx.lo
      exact (frame _ (by omega) (by omega)).trans (hdata i h)
    · rwa [← hcur]
    · funext S
      rw [cons_coverage, heq, coverage, rrCoverage_prefix_cons (rrCost incoming) hpos, hsub]

omit [Nonempty (Fin n)] in
/-- All input words fit the same width as the working storage. -/
public theorem inputFits_risInput (hk : Fits w k)
    (hw : Fits w (risWordBound n (rrCost incoming Finset.univ) B)) :
    InputFits w (risInput incoming k B) := by
  let H := Graph.mk n (rrRow incoming)
  have hm : H.m = rrCost incoming Finset.univ := csrOffset_rrRow incoming
  unfold risWordBound at hw
  have hc := input_length (incoming := incoming) (k := k) (B := B)
  change (k :: B :: H.encodeCSR).length + 1 = start n H.m at hc
  unfold start at hc
  have hin := H.inputFits_encodeCSR (w := w)
    (by change Fits w (16 * (n + H.m + 1)); fits)
  change InputFits w (k :: B :: H.encodeCSR)
  refine ⟨by fits, fun v hv => ?_⟩
  simp only [List.mem_cons] at hv
  rcases hv with rfl | rfl | hv
  · exact hk
  · fits
  · exact hin.2 _ hv

/-- From the ordinary initial state, execute exactly the stopped sampler. The packed
records give the same coverage function on every candidate set as the indexed prefix.
This counts repeated hits at distinct indices without specifying record order.
The postcondition supplies the address bound needed for greedy selection. -/
public theorem code_spec (hp : p.program.Contains 0 code)
    (hr : rootPC ∉ p.tagged) (ht : trialPC ∈ p.tagged)
    (hw : Fits w (risWordBound n (rrCost incoming Finset.univ) B)) :
    Simulates (rrBias IC (rrRow incoming)) w p (State.init (risInput incoming k B))
      (evalWith IC.rrHandler (rrBuild incoming B B)) fun ω o time =>
        o.pc = code.length ∧ B ≤ time ∧ time ≤ 88 * (B + rrCost incoming Finset.univ) + 21 ∧
        ∃ b e : ℕ, ∃ ls : List (List (Fin n)), Packed o.data.mem b e ls ∧
          e - b ≤ 2 * (B + rrCost incoming Finset.univ) ∧ Fits w (e + 2 * n + 3 * (e - b) + 1) ∧
          o.data.regs cZero = 0 ∧ o.data.regs cOne = 1 ∧
          o.data.regs nVerts = n ∧ o.data.regs offB = b ∧ o.data.regs curB = e ∧
          o.data.regs compIdxReg = k ∧ rrCoverage (fun i => (ls.get i).toFinset) =
            rrCoverage (fun i : ↥(rrPrefix (rrCost incoming) B ω) => ω i) := by
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr inferInstance
  have hm := csrOffset_rrRow incoming
  obtain ⟨x, hx, ready, hi, hb⟩ := setup_spec (k := k) (incoming := incoming) hn (by rwa [hm])
  have hs := hp
  unfold code at hs
  have h₁ := hs.append_right
  rw [Code.length_assemble, Nat.zero_add] at h₁
  have h₂ := h₁.cons_tail.cons_tail
  have h₃ := h₂.append_right
  rw [length_rrSearch] at h₃
  have h₄ := h₃.append_right
  rw [Code.length_assemble] at h₄
  have loop : Loop p :=
    ⟨h₁.head, h₁.cons_tail.head, h₂.append_left, h₃.append_left, h₄.head, hr, ht⟩
  have done : code.length = exitPC + handoff.size := by
    simp only [code, List.length_append, List.length_cons, Code.length_assemble,
      length_rrSearch, Bool.false_eq_true, ↓reduceIte, exitPC]
    omega
  refine Simulates.block hs.append_left hx fun m hm' => ?_
  rw [Nat.zero_add]
  have hpos := (Finset.card_pos.mpr Finset.univ_nonempty).trans_le
    (card_le_rrCost incoming Finset.univ)
  have h := loop_spec IC (N := B) loop hw ready (by omega) (by omega)
  rw [hi, Nat.sub_zero] at h
  rw [← PMF.bind_pure (evalWith IC.rrHandler (rrBuild incoming B B))]
  refine h.bind ?_
  rintro ω ⟨pc, y⟩ q ⟨hpc, hy, hlo, hup, used, _, ls, packed, cov⟩
  change pc = exitPC at hpc
  subst pc
  let b := buffer n (csrOffset (rrRow incoming) n)
  have hcopy : ExecWithin w handoff y (y.set offB b) 1 := by
    have hyb : y.regs ordB = b := hy.base
    wram_exec * [handoff, hyb]
  refine Simulates.block h₄.cons_tail hcopy fun r hr => ?_
  have hyhi := hy.hi
  change y.regs iReg ≤ _ at used
  change y.regs curB ≤ b + 2 * y.regs iReg at hyhi
  rw [hb] at packed
  rw [hi, Nat.sub_zero] at cov
  rw [hi] at hlo hup
  refine .done ⟨done.symm, by omega, by omega, b, y.regs curB, ls, packed, by omega,
    hw.of_le ?_, hy.dfs.czero, hy.dfs.cone, hy.verts, ?_, rfl, hy.seeds, cov⟩
  · wram_omega
  · simp [Data.set_regs]

end Sampling
end Cslib.Algorithms.WordRAM
