/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import CslibFrontier.GameTheory.Network.ReverseReachability
public import CslibFrontier.Algorithms.WordRAM.ReverseInfluenceSampling.Packed
import CslibFrontier.Algorithms.WordRAM.ReverseInfluenceSampling.Selection
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp

/-!
# Greedy coverage of packed reverse samples

An implementation of `BuildSeedSet` from [BorgsBrautbarChayesLucier2016],
arXiv:1212.0884v5, Algorithm 1, p. 6. Length-prefixed samples are read-only.
Each vertex has a linked list of incident records. Selecting a vertex walks that
list once. A record is visited in full only on the first hit, when its vertices'
scores are decremented. The scores equal one plus residual degree for unselected
vertices, and zero for selected vertices.

## Main results

* `buildSeedSetCode_spec` identifies the selected vertices with coverage greedy.
  Charging a deleted record once bounds the work by the buffer size and the candidate scans.

## References

* [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §3, Algorithm 1, p. 6 and
  runtime analysis, p. 10.
-/

section

namespace Cslib.Algorithms.WordRAM

open Cslib.WordRAM DFS.Reg Cslib.GameTheory.Network Cslib.Algorithms.Lean.Submodular Finset

namespace Seed

variable {n sampleCount w : ℕ}

-- The buffer [b, e) holds sampleCount records. Equal samples at different indices count separately.
-- Scores start at e, followed by heads and three arrays indexed by input address.
-- The node for an incidence uses its address in the input, which is always positive.
private structure Layout (n sampleCount w : ℕ) where
  b : ℕ
  e : ℕ
  hd : ℕ
  link : ℕ
  back : ℕ
  flag : ℕ
  p : ℕ → ℕ
  row : Fin sampleCount → List (Fin n)
  mono : StrictMono p
  start : p 0 = b
  stop : p sampleCount = e
  next : ∀ i : Fin sampleCount, p (i.val + 1) = p i.val + 1 + (row i).length
  nd : ∀ i, (row i).Nodup
  total : b + sampleCount + (∑ i, (row i).length) = e
  spaces : e + n ≤ hd ∧ hd + n ≤ link + b ∧ link + e ≤ back + b ∧ back + e ≤ flag + b
  fit : Fits w (flag + e + 1)

variable (d : Layout n sampleCount w)
private def Layout.sample (i : Fin sampleCount) := (d.row i).toFinset

private theorem Layout.bounds (i : Fin sampleCount) :
    d.b ≤ d.p i.val ∧ d.p i.val + 1 + (d.row i).length ≤ d.e := by
  rw [← d.start, ← d.stop, ← d.next]
  exact ⟨d.mono.monotone (Nat.zero_le _), d.mono.monotone i.isLt⟩

private def Inputs (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin sampleCount, mem (d.p i.val) = (d.row i).length ∧
    ∀ j (hj : j < (d.row i).length), mem (d.p i.val + 1 + j) = (d.row i)[j].val

private structure Bases (x : Data 28) : Prop where
  zero : x.regs cZero = 0
  one : x.regs cOne = 1
  num : x.regs nVerts = n
  stop : x.regs curB = d.e
  sc : x.regs compB = d.e
  hd : x.regs visB = d.hd
  link : x.regs edgeB = d.link
  back : x.regs finB = d.back
  flag : x.regs stkB = d.flag

private theorem Bases.frame {d : Layout n sampleCount w} {x y : Data 28} (h : Bases d x)
    (hf : ∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) : Bases d y := by
  obtain ⟨⟩ := h
  constructor <;> wram_simp [*]

-- The limit bounds the node addresses so that newly allocated nodes are fresh.
private inductive Chain (mem : ℕ → ℕ) (limit : ℕ) : ℕ → Finset (Fin sampleCount) → Prop
  | nil : Chain mem limit 0 ∅
  | cons {q : ℕ} {i : Fin sampleCount} {I : Finset (Fin sampleCount)}
      (hlo : d.b < q) (hhi : q < limit) (hrow : mem (d.back + q) = d.p i.val)
      (hfresh : i ∉ I) (htail : Chain mem limit (mem (d.link + q)) I) :
      Chain mem limit q (insert i I)

private theorem Chain.frame {d : Layout n sampleCount w} {a b : ℕ → ℕ}
    {q l l' : ℕ} {I : Finset (Fin sampleCount)}
    (h : Chain d a l q I) (hle : l ≤ l')
    (hf : ∀ j, d.b < j → j < l → b (d.link + j) = a (d.link + j) ∧
      b (d.back + j) = a (d.back + j)) : Chain d b l' q I := by
  induction h with
  | nil => exact .nil
  | @cons q i I hlo hhi hrow hfresh _ ih =>
    exact .cons hlo (hhi.trans_le hle) ((hf q hlo hhi).2.trans hrow) hfresh
      (by rw [(hf q hlo hhi).1]; exact ih)

private def incident (I : Finset (Fin sampleCount)) (v : Fin n) := I.filter fun i => v ∈ d.sample i

private def Building (l : ℕ) (idx : Fin n → Finset (Fin sampleCount)) (mem : ℕ → ℕ) : Prop :=
  ∀ v, Chain d mem l (mem (d.hd + v.val)) (idx v) ∧ mem (d.e + v.val) = (idx v).card + 1

-- Vertex and incidence updates leave records and header flags intact.
private def IndexFrame (a b : ℕ → ℕ) :=
  ∀ j, j < d.e ∨ d.flag + d.b ≤ j → b j = a j

private theorem Inputs.of_eqOn {d : Layout n sampleCount w} {a b : ℕ → ℕ}
    (ha : Inputs d a) (h : ∀ j < d.e, b j = a j) : Inputs d b := by
  intro i
  have := d.bounds i
  exact ⟨(h _ (by omega)).trans (ha i).1, fun j hj =>
    (h _ (by omega)).trans ((ha i).2 j hj)⟩

private theorem IndexFrame.inputs {d : Layout n sampleCount w} {a b : ℕ → ℕ}
    (h : IndexFrame d a b) (ha : Inputs d a) : Inputs d b :=
  ha.of_eqOn fun j hj => h j (.inl hj)

private def addNode : Code .standard 28 := ram[
  vReg ← *oldFinReg;
  addr ← compB + vReg; uReg ← *addr; uReg ← uReg + cOne; *addr ← uReg;
  addr ← visB + vReg; uReg ← *addr; *addr ← oldFinReg;
  addr ← edgeB + oldFinReg; *addr ← uReg;
  addr ← finB + oldFinReg; *addr ← iReg;
  oldFinReg ← oldFinReg + cOne ]

private theorem addNode_spec (q : ℕ) (hq : d.b < q) (hq' : q < d.e)
    (i : Fin sampleCount) (v : Fin n) (idx : Fin n → Finset (Fin sampleCount)) (hi : i ∉ idx v)
    {x : Data 28} (hx : Bases d x) (hpos : x.regs oldFinReg = q)
    (hr : x.regs iReg = d.p i.val) (hm : x.mem q = v.val) (hidx : Building d q idx x.mem) :
    ∃ y, ExecWithin w addNode x y 13 ∧ y.regs oldFinReg = q + 1 ∧
      Building d (q + 1) (Function.update idx v (insert i (idx v))) y.mem ∧
      IndexFrame d x.mem y.mem := by
  have hv := v.isLt
  have hb := d.spaces
  have hf := d.fit
  have ht := d.total
  have hc : (idx v).card ≤ sampleCount := by simpa using card_le_univ (idx v)
  have hs := (hidx v).2
  obtain ⟨_, ho, _, _, hsc, hhd, hlink, hback, _⟩ := hx
  wram_exec * [addNode, hpos, hr, hm, hsc, hhd, hlink, hback, hs, ho]
  wram_simp [Building, IndexFrame]
  refine ⟨fun u => ?_, fun a ha => by update_simp⟩
  have hu := u.isLt
  let mem := Function.update (Function.update (Function.update
    (Function.update x.mem (d.e + v.val) ((idx v).card + 1 + 1))
      (d.hd + v.val) q) (d.link + q) (x.mem (d.hd + v.val))) (d.back + q) (d.p i.val)
  have hchain : Chain d mem (q + 1) (x.mem (d.hd + u.val)) (idx u) := by
    apply (hidx u).1.frame (Nat.le_succ q)
    intro j hj hj'
    unfold mem
    constructor <;> update_simp
  by_cases he : u = v
  · subst u
    rw [Function.update_self]
    refine ⟨?_, ?_⟩
    · update_simp
      refine Chain.cons hq (Nat.lt_succ_self q) ?_ hi ?_
      · update_simp
      · update_simp using hchain
    · rw [card_insert_of_notMem hi]
      update_simp
  · have hne : u.val ≠ v.val := mt Fin.ext he
    rw [Function.update_of_ne he]
    exact ⟨by update_simp using hchain, by update_simp using (hidx u).2⟩

private def extend (i : Fin sampleCount) (l : List (Fin n))
    (idx : Fin n → Finset (Fin sampleCount)) (v : Fin n) :=
  if v ∈ l then insert i (idx v) else idx v

private theorem addList_spec (i : Fin sampleCount) (q : ℕ) (l : List (Fin n))
    (idx : Fin n → Finset (Fin sampleCount)) (hq : d.b < q) (he : q + l.length ≤ d.e)
    (hnd : l.Nodup) (hi : ∀ v ∈ l, i ∉ idx v)
    {x : Data 28} (hx : Bases d x) (hpos : x.regs oldFinReg = q)
    (hr : x.regs iReg = d.p i.val) (hl : x.regs pReg = q + l.length)
    (hm : ∀ j (hj : j < l.length), x.mem (q + j) = l[j].val) (hidx : Building d q idx x.mem) :
    ∃ y, ExecWithin w (.loop (.lt oldFinReg pReg) addNode) x y (15 * l.length + 2) ∧
      Building d (q + l.length) (extend i l idx) y.mem ∧ IndexFrame d x.mem y.mem := by
  induction l generalizing q idx x with
  | nil =>
    have hstop : ¬ (Cond.lt oldFinReg pReg).Holds x := by
      simp [Cond.holds_lt, hl, hpos]
    exact ⟨x, ExecWithin.loop_exit hstop, by simpa [Building, extend] using hidx, fun _ _ => rfl⟩
  | cons v l ih =>
    simp only [List.length_cons] at hl he ⊢
    have hgo : (Cond.lt oldFinReg pReg).Holds x := by
      simp [Cond.holds_lt, hl, hpos]
    obtain ⟨a, ha, hap, hai, haf⟩ := addNode_spec d q hq (by omega) i v idx
      (hi v List.mem_cons_self) hx hpos hr (hm 0 (by simp)) hidx
    have hfr (r : Fin 28) (h : r.val < 22) : a.regs r = x.regs r :=
      ha.regs_eq (by revert r h; decide +kernel)
    let idx' := Function.update idx v (insert i (idx v))
    obtain ⟨hv, htail⟩ := List.nodup_cons.mp hnd
    have hfresh (u) (hu : u ∈ l) : i ∉ idx' u := by
      rw [show idx' u = idx u from Function.update_of_ne (by rintro rfl; contradiction) ..]
      exact hi u (List.mem_cons_of_mem _ hu)
    have hread (j : ℕ) (hj : j < l.length) : a.mem (q + 1 + j) = l[j].val := by
      rw [haf _ (.inl (by omega)), Nat.add_right_comm q 1, Nat.add_assoc]
      exact hm (j + 1) (by simp [hj])
    obtain ⟨y, hy, hyi, hyf⟩ := ih (q + 1) idx' (by omega) (by omega) htail hfresh
      (hx.frame fun r hr => hfr r (by omega)) hap ((hfr iReg (by decide)).trans hr)
      (by rw [hfr pReg (by decide), hl]; omega) hread hai
    refine ⟨y, (ExecWithin.loop_iter hgo ha hy).mono (by omega), ?_,
      fun j hj => (hyf j hj).trans (haf j hj)⟩
    have hfun : extend i (v :: l) idx = extend i l idx' := by
      funext u
      by_cases hu : u = v
      · subst u
        simp [extend, hv, idx']
      · simp [extend, idx', hu]
    rwa [hfun, show q + (l.length + 1) = q + 1 + l.length by omega]


private def addRow : Code .standard 28 := ram[
  oldFinReg ← iReg + cOne; pReg ← *iReg; pReg ← oldFinReg + pReg;
  ⟪.loop (.lt oldFinReg pReg) addNode⟫;
  addr ← stkB + iReg; *addr ← cZero; iReg ← pReg ]

private def prefixRows (sampleCount j : ℕ) : Finset (Fin sampleCount) :=
  univ.filter fun i => i.val < j

private theorem addRow_spec (i : Fin sampleCount) {x : Data 28} (hx : Bases d x)
    (hr : x.regs iReg = d.p i.val) (hin : Inputs d x.mem)
    (hidx : Building d (d.p i.val) (incident d (prefixRows sampleCount i.val)) x.mem) :
    ∃ y, ExecWithin w addRow x y (15 * (d.row i).length + 8) ∧
      y.regs iReg = d.p (i.val + 1) ∧
      Building d (d.p (i.val + 1)) (incident d (prefixRows sampleCount (i.val + 1))) y.mem ∧
      y.mem (d.flag + d.p i.val) = 0 ∧
      (∀ j, j < d.e ∨ d.flag + d.b ≤ j → j ≠ d.flag + d.p i.val → y.mem j = x.mem j) := by
  have hb := d.bounds i
  have hf := d.fit
  have ht := d.spaces
  have hnext : incident d (prefixRows sampleCount (i.val + 1)) =
      extend i (d.row i) (incident d (prefixRows sampleCount i.val)) := by
    funext u
    simp only [incident, prefixRows, Finset.filter_fin_lt_succ i.isLt, filter_insert,
      Layout.sample, List.mem_toFinset, extend]
  have hinit : Building d (d.p i.val + 1) (incident d (prefixRows sampleCount i.val)) x.mem :=
    fun v => ⟨(hidx v).1.frame (Nat.le_succ _) (fun _ _ _ => ⟨rfl, rfl⟩), (hidx v).2⟩
  wram_exec * [addRow, hr, hx.one, (hin i).1]
  wram_call (addList_spec d i (d.p i.val + 1) (d.row i) (incident d (prefixRows sampleCount i.val))
    (by omega) hb.2 (d.nd i) (by simp [incident, prefixRows])
    (hx.frame fun r hr => by wram_simp) (by wram_simp) (by wram_simp [hr])
    (by wram_simp) (hin i).2 hinit) framed with v a ⟨hidx', hfr⟩
  wram_exec * [hx.flag, hx.zero, hr]
  wram_simp [hnext, d.next]
  refine ⟨fun u => ?_, fun j hj hne => by update_simp using hfr j hj⟩
  have := u.isLt
  obtain ⟨hc, hs⟩ := hidx' u
  update_simp
  exact ⟨hc.frame le_rfl (fun j hj hj' => by constructor <;> update_simp), hs⟩

private def indexRows : Code .standard 28 := .loop (.lt iReg curB) addRow

private theorem indexRows_spec {x : Data 28} (hx : Bases d x)
    (hr : x.regs iReg = d.b) (hin : Inputs d x.mem)
    (hidx : Building d d.b (fun _ => ∅) x.mem) :
    ∃ y, ExecWithin w indexRows x y (15 * (d.e - d.b) + 2) ∧
      Building d d.e (incident d univ) y.mem ∧
      (∀ j, j < d.e ∨ d.flag + d.e ≤ j → y.mem j = x.mem j) ∧
      (∀ i : Fin sampleCount, y.mem (d.flag + d.p i.val) = 0) := by
  let I (j : ℕ) (y : Data 28) := j ≤ sampleCount ∧ y.regs iReg = d.p j ∧ Bases d y ∧
    Building d (d.p j) (incident d (prefixRows sampleCount j)) y.mem ∧
    (∀ a, a < d.e ∨ d.flag + d.e ≤ a → y.mem a = x.mem a) ∧
    (∀ i : Fin sampleCount, i.val < j → y.mem (d.flag + d.p i.val) = 0)
  have h0 : I 0 x := ⟨Nat.zero_le _, by rwa [d.start], hx,
    by simpa [Building, d.start, incident, prefixRows] using hidx, fun _ _ => rfl, by simp⟩
  have hstep : ∀ j a, I j a → (Cond.lt iReg curB).Holds a →
      ∃ l y t, ExecWithin w addRow a y t ∧ I l y ∧
        t + 2 + 15 * (d.e - d.p l) ≤ 15 * (d.e - d.p j) := by
    rintro j a ⟨hj, ha, hbase, hi, hfr, hz⟩ hgo
    rw [Cond.holds_lt, ha, hbase.stop, ← d.stop] at hgo
    let i : Fin sampleCount := ⟨j, d.mono.lt_iff_lt.mp hgo⟩
    obtain ⟨y, hy, hpos, hb, hnew, hf⟩ :=
      addRow_spec d i hbase ha (hin.of_eqOn fun a h => hfr a (.inl h)) hi
    have h := d.bounds i
    have hsp := d.spaces
    refine ⟨j + 1, y, _, hy, ⟨i.isLt, hpos,
      hbase.frame (fun r hr => hy.regs_eq (by revert r hr; decide +kernel)), hb,
      fun a ha => (hf a (by omega) (by omega)).trans (hfr a ha), ?_⟩, ?_⟩
    · intro l hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt | he
      · have hlt : d.p l.val < d.p i.val := d.mono lt
        have := d.bounds l
        exact (hf _ (by omega) (by omega)).trans (hz l lt)
      · exact (show l = i from Fin.ext he).symm ▸ hnew
    rw [show j + 1 = i.val + 1 from rfl, d.next]
    change d.b ≤ d.p j ∧ d.p j + 1 + (d.row i).length ≤ d.e at h
    dsimp [i] at *
    omega
  obtain ⟨j, y, hy, ⟨hj, ha, hbase, hi, hf, hz⟩, hstop⟩ :=
    ExecWithin.loop_potential_state I (fun j => 15 * (d.e - d.p j)) hstep h0
  rw [Cond.holds_lt, ha, hbase.stop, ← d.stop, d.mono.lt_iff_lt] at hstop
  have he : j = sampleCount := by omega
  subst j
  rw [d.start] at hy
  rw [d.stop, show prefixRows sampleCount sampleCount = univ by ext i; simp [prefixRows]] at hi
  exact ⟨y, hy, hi, hf, fun i => hz i i.isLt⟩


private def initialBody : Code .standard 28 := ram[
  addr ← compB + jReg; *addr ← cOne;
  addr ← visB + jReg; *addr ← cZero;
  jReg ← jReg + cOne ]

private def initial : Code .standard 28 := ram[
  jReg ← cZero;
  ⟪.loop (.lt jReg nVerts) initialBody⟫ ]

private theorem initial_spec {x : Data 28} (hx : Bases d x) :
    ∃ y, ExecWithin w initial x y (7 * n + 3) ∧
      Building d d.b (fun _ => ∅) y.mem ∧ IndexFrame d x.mem y.mem := by
  have hb := d.spaces
  have hf := d.fit
  have ht := d.total
  wram_exec * [initial, hx.zero]
  wram_loop_count
    (fun k y => (∀ j < k, y.mem (d.e + j) = 1 ∧ y.mem (d.hd + j) = 0) ∧
      IndexFrame d x.mem y.mem)
    limit n cost 5 [hx.num]
  · exact fun _ _ => rfl
  · rintro k hk v m hpos ⟨hpre, hfr⟩
    wram_exec * [initialBody, hpos, hx.sc, hx.hd, hx.zero, hx.one]
    wram_simp [IndexFrame]
    refine ⟨fun j hj => ?_, fun a ha => by update_simp using hfr a ha⟩
    by_cases he : j = k
    · subst j
      constructor <;> update_simp
    · obtain ⟨hs, hh⟩ := hpre j (by omega)
      exact ⟨by update_simp using hs, by update_simp using hh⟩
  · rintro v m _ ⟨hpre, hfr⟩
    refine ⟨by omega, fun u => ?_, hfr⟩
    obtain ⟨hs, hh⟩ := hpre u.val u.isLt
    rw [hh, hs]
    exact ⟨.nil, rfl⟩

private def indexCode : Code .standard 28 := initial.seq indexRows

private theorem indexCode_spec {x : Data 28} (hx : Bases d x) (hr : x.regs iReg = d.b)
    (hin : Inputs d x.mem) :
    ∃ y, ExecWithin w indexCode x y (7 * n + 15 * (d.e - d.b) + 5) ∧
      Building d d.e (incident d univ) y.mem ∧
      (∀ j, j < d.e ∨ d.flag + d.e ≤ j → y.mem j = x.mem j) ∧
      (∀ i : Fin sampleCount, y.mem (d.flag + d.p i.val) = 0) := by
  obtain ⟨a, ha, hinit, hf⟩ := initial_spec d hx
  have hbase := hx.frame (y := a) (fun r hr => ha.regs_eq (by revert r hr; decide +kernel))
  obtain ⟨y, hy, hi, hg, hz⟩ := indexRows_spec d hbase
    ((ha.regs_eq (by decide : initial.Preserves iReg)).trans hr) (hf.inputs hin) hinit
  have := d.total
  exact ⟨y, (ha.seq hy).mono (by omega), hi, fun j hj => (hg j hj).trans (hf j (by omega)), hz⟩


-- Throughout an update F is the set of records which have not yet been deleted.
private def Scores (S : Finset (Fin n)) (F : Finset (Fin sampleCount)) (a : ℕ → ℕ) : Prop :=
  ∀ v : Fin n, a (d.e + v.val) = if v ∈ S then 0 else (incident d F v).card + 1

private def Flags (F : Finset (Fin sampleCount)) (a : ℕ → ℕ) : Prop :=
  ∀ i : Fin sampleCount, a (d.flag + d.p i.val) = if i ∈ F then 0 else 1

private def Stable (a b : ℕ → ℕ) : Prop :=
  ∀ j, ¬ ((d.e ≤ j ∧ j < d.e + n) ∨ (d.flag + d.b ≤ j ∧ j < d.flag + d.e)) → b j = a j

private theorem Stable.inputs {d : Layout n sampleCount w} {a b : ℕ → ℕ}
    (h : Stable d a b) (ha : Inputs d a) : Inputs d b := by
  have := d.spaces
  exact ha.of_eqOn fun j hj => h j (by omega)

private theorem Stable.chain {d : Layout n sampleCount w} {a b : ℕ → ℕ}
    {q : ℕ} {I : Finset (Fin sampleCount)}
    (h : Stable d a b) (ha : Chain d a d.e q I) : Chain d b d.e q I := by
  have := d.spaces
  have := d.total
  exact ha.frame le_rfl fun j hj hj' => ⟨h _ (by omega), h _ (by omega)⟩

private def decBody : Code .standard 28 := ram[
  addr ← pReg + jReg; vReg ← *addr;
  addr ← compB + vReg; uReg ← *addr; uReg ← uReg - cOne; *addr ← uReg;
  jReg ← jReg + cOne ]

private def decrement : Code .standard 28 := ram[
  jEndReg ← *pReg; pReg ← pReg + cOne; jReg ← cZero;
  ⟪.loop (.lt jReg jEndReg) decBody⟫ ]

private theorem decrement_spec (i : Fin sampleCount) {x : Data 28} (hx : Bases d x)
    (hp : x.regs pReg = d.p i.val) (hin : Inputs d x.mem)
    (hb : ∀ u : Fin n, x.mem (d.e + u.val) ≤ sampleCount + 1) :
    ∃ y, ExecWithin w decrement x y (9 * (d.row i).length + 5) ∧
      (∀ u : Fin n, y.mem (d.e + u.val) = x.mem (d.e + u.val) -
        if u ∈ d.sample i then 1 else 0) ∧
      (∀ a, ¬ (d.e ≤ a ∧ a < d.e + n) → y.mem a = x.mem a) := by
  have hsp := d.spaces
  have ht := d.total
  have hf := d.fit
  have hbd := d.bounds i
  wram_exec * [decrement, hp, hx.zero, hx.one, (hin i).1]
  wram_loop_count
    (fun k y => (∀ u : Fin n, y.mem (d.e + u.val) = x.mem (d.e + u.val) -
        if u ∈ (d.row i).take k then 1 else 0) ∧
      (∀ a, ¬ (d.e ≤ a ∧ a < d.e + n) → y.mem a = x.mem a))
    limit (d.row i).length cost 7
  · simp
  · rintro k hk v a hpos ⟨hpre, hfr⟩
    have hread := (hfr (d.p i.val + 1 + k) (by omega)).trans ((hin i).2 k hk)
    let z := (d.row i)[k]
    have hz := z.isLt
    have hnot : z ∉ (d.row i).take k := by
      rw [List.mem_take_iff_idxOf_lt (List.getElem_mem hk), (d.nd i).idxOf_getElem k hk]
      exact lt_irrefl _
    have hscore := hpre z
    rw [ite_eq_right hnot, Nat.sub_zero] at hscore
    have hmax := hb z
    change a (d.p i.val + 1 + k) = z.val at hread
    wram_exec * [decBody, hpos, hx.sc, hx.one, hread, hscore]
    refine ⟨by wram_simp, fun u => ?_, fun j hj => by update_simp using hfr j hj⟩
    rw [List.take_succ_eq_append_getElem hk]
    by_cases he : u = z
    · subst u
      update_simp
      simp only [List.mem_append, List.mem_singleton, z, or_true, ite_true]
    · have hne : u.val ≠ z.val := mt Fin.ext he
      update_simp
      simpa only [List.mem_append, List.mem_singleton, show u ≠ (d.row i)[k] from he,
        or_false] using hpre u
  · rintro v a _ ⟨hpre, hfr⟩
    exact ⟨by omega, fun u => by simpa [Layout.sample] using hpre u, hfr⟩


private theorem Scores.erase {d : Layout n sampleCount w} {S : Finset (Fin n)}
    {F : Finset (Fin sampleCount)}
    {a b : ℕ → ℕ} {i : Fin sampleCount} (ha : Scores d S F a) (hi : i ∈ F)
    (hb : ∀ u : Fin n, b (d.e + u.val) = a (d.e + u.val) - if u ∈ d.sample i then 1 else 0) :
    Scores d S (F.erase i) b := by
  intro u
  rw [hb, ha, incident, incident, filter_erase]
  split
  · simp
  · by_cases hu : u ∈ d.sample i
    · have hmem : i ∈ F.filter (fun j => u ∈ d.sample j) := mem_filter.mpr ⟨hi, hu⟩
      have := card_pos.mpr ⟨i, hmem⟩
      rw [card_erase_of_mem hmem, ite_eq_left hu]
      omega
    · rw [erase_eq_of_notMem (by simp [hu]), ite_eq_right hu, Nat.sub_zero]

private def removeRow : Code .standard 28 := ram[
  addr ← finB + iReg; pReg ← *addr;
  addr ← edgeB + iReg; iReg ← *addr;
  addr ← stkB + pReg; vReg ← *addr;
  if vReg = cZero then [ *addr ← cOne; ⟪decrement⟫ ] else [ vReg ← vReg ] ]

private def mass (F : Finset (Fin sampleCount)) := ∑ i ∈ F, (d.row i).length

private theorem removeRow_spec (i : Fin sampleCount) (q : ℕ) (hlo : d.b < q) (hhi : q < d.e)
    {x : Data 28} (hx : Bases d x) (hq : x.regs iReg = q)
    (hr : x.mem (d.back + q) = d.p i.val) (hin : Inputs d x.mem)
    (S : Finset (Fin n)) (F : Finset (Fin sampleCount)) (hs : Scores d S F x.mem)
    (hfl : Flags d F x.mem) :
    ∃ y, ExecWithin w removeRow x y (16 + 9 * (mass d F - mass d (F.erase i))) ∧
      y.regs iReg = x.mem (d.link + q) ∧ Scores d S (F.erase i) y.mem ∧
      Flags d (F.erase i) y.mem ∧ Stable d x.mem y.mem := by
  have hsp := d.spaces
  have ht := d.total
  have hf := d.fit
  have hb := d.bounds i
  have hflag := hfl i
  by_cases hi : i ∈ F
  · rw [ite_eq_left hi] at hflag
    have htotal : mass d F - mass d (F.erase i) = (d.row i).length := by
      unfold mass
      exact Nat.sub_eq_of_eq_add (add_sum_erase _ _ hi).symm
    rw [htotal]
    have hread : Inputs d (Function.update x.mem (d.flag + d.p i.val) 1) := by
      exact hin.of_eqOn fun j hj => Function.update_of_ne (by omega) _ _
    have hmax (u : Fin n) :
        Function.update x.mem (d.flag + d.p i.val) 1 (d.e + u.val) ≤ sampleCount + 1 := by
      have := u.isLt
      have hcard : (incident d F u).card ≤ sampleCount := by
        simpa using card_le_univ (incident d F u)
      update_simp
      rw [hs]
      split <;> omega
    wram_exec * [removeRow, hq, hx.back, hx.link, hx.flag, hr, hflag, hx.zero, hx.one]
    wram_call (decrement_spec d i (hx.frame fun r hr => by wram_simp)
      (by wram_simp) hread hmax) framed with v a ⟨hdec, hfr⟩
    refine ⟨by omega, hs.erase hi ?_, fun j => ?_, fun j hj => ?_⟩
    · intro u
      have := u.isLt
      rw [hdec]
    · have := d.bounds j
      rw [hfr _ (by omega)]
      by_cases he : j = i
      · subst j
        simp
      · have hne : d.p j.val ≠ d.p i.val := fun h => he (Fin.ext (d.mono.injective h))
        update_simp
        simp [hfl j, he]
    · rw [hfr _ (by omega)]
      update_simp
  · rw [ite_eq_right hi] at hflag
    rw [erase_eq_of_notMem hi]
    wram_exec * [removeRow, hq, hx.back, hx.link, hx.flag, hr, hflag, hx.zero]
    exact ⟨by wram_simp, by simpa using hs, by simpa using hfl, fun _ _ => rfl⟩


private def removeList : Code .standard 28 := .loop (.lt cZero iReg) removeRow

private theorem removeList_spec (q : ℕ) (I : Finset (Fin sampleCount)) {x : Data 28}
    (hx : Bases d x) (hq : x.regs iReg = q) (hc : Chain d x.mem d.e q I)
    (hin : Inputs d x.mem) (S : Finset (Fin n)) (F : Finset (Fin sampleCount))
    (hs : Scores d S F x.mem) (hfl : Flags d F x.mem) :
    ∃ y, ExecWithin w removeList x y
        (18 * I.card + 9 * (mass d F - mass d (F \ I)) + 2) ∧
      Scores d S (F \ I) y.mem ∧ Flags d (F \ I) y.mem ∧ Stable d x.mem y.mem := by
  cases hc with
  | nil =>
    have hstop : ¬ (Cond.lt cZero iReg).Holds x := by simp [Cond.holds_lt, hq]
    simp only [sdiff_empty, card_empty, mul_zero, Nat.sub_self, zero_add]
    exact ⟨x, ExecWithin.loop_exit hstop, hs, hfl, fun _ _ => rfl⟩
  | @cons q i I hlo hhi hrow hi htail =>
    have hgo : (Cond.lt cZero iReg).Holds x := by
      rw [Cond.holds_lt, hx.zero, hq]
      omega
    obtain ⟨a, ha, hap, has, haf, hfr⟩ :=
      removeRow_spec d i q hlo hhi hx hq hrow hin S F hs hfl
    obtain ⟨y, hy, hys, hyf, hyfr⟩ :=
      removeList_spec _ I (hx.frame (y := a) fun r hr =>
        ha.regs_eq (by revert r hr; decide +kernel)) hap (hfr.chain htail)
        (hfr.inputs hin) S (F.erase i) has haf
    rw [sdiff_insert, ← erase_sdiff_comm, card_insert_of_notMem hi]
    refine ⟨y, (ExecWithin.loop_iter hgo ha hy).mono ?_, hys, hyf,
      fun j hj => (hyfr j hj).trans (hfr j hj)⟩
    have h1 : mass d (F.erase i) ≤ mass d F := sum_le_sum_of_subset (erase_subset _ _)
    have h2 : mass d (F.erase i \ I) ≤ mass d (F.erase i) := sum_le_sum_of_subset sdiff_subset
    omega
termination_by I.card
decreasing_by
  subst_vars
  rw [card_insert_of_notMem hi]
  exact Nat.lt_succ_self _


private def active (S : Finset (Fin n)) := univ.filter fun i => Disjoint S (d.sample i)

private theorem active_insert (S : Finset (Fin n)) (v : Fin n) :
    active d (insert v S) = active d S \ incident d univ v := by
  ext i
  simp [active, incident, disjoint_insert_left, and_comm]

private theorem card_incident_active (S : Finset (Fin n)) (u : Fin n) :
    (incident d (active d S) u).card = rrResidualDegree d.sample S u := by
  simp [rrResidualDegree, incident, active, filter_filter, and_comm]

private structure Ready (S : Finset (Fin n)) (a : ℕ → ℕ) : Prop where
  inputs : Inputs d a
  lists : ∀ u : Fin n, Chain d a d.e (a (d.hd + u.val)) (incident d univ u)
  scores : Scores d S (active d S) a
  flags : Flags d (active d S) a

private def prepare : Code .standard 28 := ram[
  jEndReg ← jEndReg - cOne; oldFinReg ← oldFinReg + jEndReg;
  addr ← compB + uReg; *addr ← cZero;
  addr ← visB + uReg; iReg ← *addr ]

private theorem prepare_spec {x : Data 28} (hx : Bases d x)
    (S : Finset (Fin n)) (h : Ready d S x.mem) (v : Fin n) (hv : x.regs uReg = v.val)
    (hbest : x.regs jEndReg = rrResidualDegree d.sample S v + 1)
    (hcount : (x.regs oldFinReg : ℝ) = rrCoverage d.sample S) :
    ∃ y, ExecWithin w prepare x y 6 ∧ y.regs iReg = x.mem (d.hd + v.val) ∧
      (y.regs oldFinReg : ℝ) = rrCoverage d.sample (insert v S) ∧
      Scores d (insert v S) (active d S) y.mem ∧
      Flags d (active d S) y.mem ∧ Stable d x.mem y.mem := by
  have hsp := d.spaces
  have ht := d.total
  have hf := d.fit
  have hval := v.isLt
  have hsum : ((x.regs oldFinReg + rrResidualDegree d.sample S v : ℕ) : ℝ) =
      rrCoverage d.sample (insert v S) := by
    rw [Nat.cast_add, hcount, ← marginalGain_rrCoverage, marginalGain, add_sub_cancel]
  have hle : x.regs oldFinReg + rrResidualDegree d.sample S v ≤ sampleCount := by
    rw [← Nat.cast_le (α := ℝ), hsum, rrCoverage_eq_card_filter, Nat.cast_le]
    exact (card_le_univ _).trans (Fintype.card_fin _).le
  wram_exec * [prepare, hv, hx.sc, hx.hd, hx.zero, hx.one, hbest, Nat.add_sub_cancel]
  wram_simp [Scores, Flags, Stable, hsum]
  refine ⟨fun u => ?_, fun i => ?_, fun j hj => by update_simp⟩
  · by_cases he : u = v
    · subst u
      simp
    · have hne : u.val ≠ v.val := mt Fin.ext he
      update_simp
      simp [he, h.scores u]
  · have := d.bounds i
    update_simp using h.flags i

private def choose : Code .standard 28 := selectSeedCode.seq (prepare.seq removeList)

private noncomputable def greedyStep (S : Finset (Fin n)) :=
  submodularGreedyStep (rrCoverage d.sample) (List.finRange n) S

private def visits (S : Finset (Fin n)) :=
  ∑ v ∈ univ \ S, (incident d univ v).card

private def credit (S : Finset (Fin n)) := 18 * visits d S + 9 * mass d (active d S)

private theorem credit_insert (S : Finset (Fin n)) (v : Fin n) (hv : v ∉ S) :
    18 * (incident d univ v).card +
      9 * (mass d (active d S) - mass d (active d S \ incident d univ v)) +
      credit d (insert v S) = credit d S := by
  unfold credit visits
  rw [sdiff_insert, active_insert]
  have h := add_sum_erase (univ \ S) (fun u => (incident d univ u).card)
    (show v ∈ univ \ S by simp [hv])
  have hle : mass d (active d S \ incident d univ v) ≤ mass d (active d S) :=
    sum_le_sum_of_subset sdiff_subset
  omega

private theorem choose_spec {x : Data 28} (hx : Bases d x)
    (S : Finset (Fin n)) (hS : S.card < n) (h : Ready d S x.mem)
    (hcount : (x.regs oldFinReg : ℝ) = rrCoverage d.sample S) :
    ∃ y t, ExecWithin w choose x y t ∧
      t + credit d (greedyStep d S) ≤ 9 * n + 12 + credit d S ∧
      (y.regs oldFinReg : ℝ) = rrCoverage d.sample (greedyStep d S) ∧
      Ready d (greedyStep d S) y.mem ∧ Stable d x.mem y.mem ∧
      (∀ r : Fin 28, r.val < 18 ∨ r = finCnt ∨ r = compIdxReg → y.regs r = x.regs r) := by
  have hsp := d.spaces
  have ht := d.total
  have hf := d.fit
  obtain ⟨a, ha, hma, hra, v, hv, hav, hbest, hstep⟩ :=
    selectSeedCode_spec (w := w) d.sample S hS d.e (by fits) hx.zero hx.one hx.num hx.sc
      (fun u => by rw [h.scores, card_incident_active])
  have hba := hx.frame fun r hr => hra r (by omega)
  obtain ⟨b, hb, hbq, hcount', hbs, hbf, hfr⟩ :=
    prepare_spec d hba S (by rwa [hma]) v hav hbest (by rwa [hra oldFinReg (by decide)])
  have hbb := hba.frame (y := b) fun r hr => hb.regs_eq (by revert r hr; decide +kernel)
  rw [hma] at hfr hbq
  obtain ⟨y, hy, hys, hyf, hyfr⟩ := removeList_spec d _ _ hbb hbq
    (hfr.chain (h.lists v)) (hfr.inputs h.inputs) _ _ hbs hbf
  have hf' : Stable d x.mem y.mem := fun j hj => (hyfr j hj).trans (hfr j hj)
  rw [greedyStep, hstep]
  refine ⟨y, _, ha.seq (hb.seq hy), ?_, ?_, ⟨hf'.inputs h.inputs, fun u => ?_, ?_, ?_⟩,
    hf', fun r hr => ?_⟩
  · have := credit_insert d S v hv
    omega
  · rwa [hy.regs_eq (by decide : removeList.Preserves oldFinReg)]
  · have := u.isLt
    rw [hf' _ (by omega)]
    exact hf'.chain (h.lists u)
  · rwa [active_insert]
  · rwa [active_insert]
  · have hpres : (prepare.seq removeList).Preserves r := by revert r hr; decide +kernel
    refine ((hb.seq hy).regs_eq hpres).trans (hra r ?_)
    rcases hr with h | rfl | rfl <;> first | decide | omega

private theorem credit_empty : credit d ∅ = 27 * (∑ i, (d.row i).length) := by
  have hsum : visits d ∅ = ∑ i, (d.row i).length := by
    unfold visits
    rw [sdiff_empty]
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := univ) (t := univ) (fun (v : Fin n) (i : Fin sampleCount) => v ∈ d.sample i)
    refine h.trans (sum_congr rfl fun i _ => ?_)
    rw [bipartiteBelow, filter_mem_eq_inter, univ_inter, Layout.sample,
      List.toFinset_card_of_nodup (d.nd i)]
  have hact : active d ∅ = univ := by simp [active]
  rw [credit, hsum, hact, mass]
  omega

private def roundBody : Code .standard 28 := choose.seq (ram[ finCnt ← finCnt + cOne ])
private def rounds : Code .standard 28 :=
  (ram[ oldFinReg ← cZero ]).seq (.loop (.lt finCnt compIdxReg) roundBody)

private theorem rounds_spec (k : ℕ) (hk : k ≤ n) {x : Data 28} (hx : Bases d x)
    (hkx : x.regs compIdxReg = k) (hc : x.regs finCnt = 0) (h : Ready d ∅ x.mem) :
    ∃ y, ExecWithin w rounds x y
        ((9 * n + 15) * k + 27 * (∑ i, (d.row i).length) + 3) ∧
      Ready d (submodularGreedy (rrCoverage d.sample) (List.finRange n) k) y.mem ∧
      Stable d x.mem y.mem ∧ y.regs compB = d.e ∧
      (y.regs oldFinReg : ℝ) = rrCoverage d.sample
        (submodularGreedy (rrCoverage d.sample) (List.finRange n) k) := by
  let S := submodularGreedy (rrCoverage d.sample) (List.finRange n)
  let I (j : ℕ) (a : Data 28) := j ≤ k ∧ a.regs finCnt = j ∧ a.regs compIdxReg = k ∧
    Bases d a ∧ Ready d (S j) a.mem ∧ Stable d x.mem a.mem ∧
      (a.regs oldFinReg : ℝ) = rrCoverage d.sample (S j)
  let μ (j : ℕ) := (9 * n + 15) * (k - j) + credit d (S j)
  let z := x.set oldFinReg 0
  have hz : ExecWithin (B := .standard) w (ram[ oldFinReg ← cZero ]) x z 1 := by
    wram_exec * [z, hx.zero]
  have h0 : I 0 z := by
    refine ⟨Nat.zero_le _, by wram_simp [z, hc], by wram_simp [z, hkx],
      hx.frame (fun r hr => by wram_simp [z]), by simpa [z, S] using h, fun _ _ => rfl, ?_⟩
    simp [z, S, rrCoverage_eq_card_filter]
  have hstep : ∀ j a, I j a → (Cond.lt finCnt compIdxReg).Holds a →
      ∃ l y t, ExecWithin w roundBody a y t ∧ I l y ∧ t + 2 + μ l ≤ μ j := by
    rintro j a ⟨hj, hc', hk', hb, hready, hf, hcount⟩ hgo
    rw [Cond.holds_lt, hc', hk'] at hgo
    have hcard : (S j).card < n := (card_submodularGreedy_le _ _ _).trans_lt (hgo.trans_le hk)
    obtain ⟨b, t, hrun, htime, hsum, hr, hfr, hreg⟩ :=
      choose_spec d hb (S j) hcard hready hcount
    have hsucc : greedyStep d (S j) = S (j + 1) := by
      unfold S greedyStep
      rw [submodularGreedy_succ, List.eraseDups_eq_self.mpr (List.nodup_finRange n)]
    rw [hsucc] at htime hr hsum
    let y := b.set finCnt (j + 1)
    have hinc : ExecWithin (B := .standard) w (ram[ finCnt ← finCnt + cOne ]) b y 1 := by
      have hsp := d.spaces
      have ht := d.total
      have hfit := d.fit
      wram_exec * [y, hreg finCnt (by simp), hreg cOne (.inl (by decide)), hc', hb.one]
    refine ⟨j + 1, y, _, hrun.seq hinc,
      ⟨hgo, by wram_simp [y], by wram_simp [y, hreg compIdxReg (by simp), hk'],
        hb.frame (fun r hr => by wram_simp [y, hreg r (.inl hr)]),
        by simpa only [y, Data.set_mem] using hr,
        fun f h => by rw [show y.mem = b.mem by simp [y], hfr f h, hf f h],
        by wram_simp [y, hsum]⟩, ?_⟩
    unfold μ
    rw [show k - j = k - (j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨j, y, hy, ⟨hj, hc', hk', hbase, hr, hf, hsum⟩, hstop⟩ :=
    ExecWithin.loop_potential_state I μ hstep h0
  rw [Cond.holds_lt, hc', hk'] at hstop
  have he : j = k := by omega
  rw [he] at hr hsum
  refine ⟨y, (hz.seq hy).mono ?_, hr, hf, hbase.sc, hsum⟩
  simp [μ, S, credit_empty]
  omega


private def setup : Code .standard 28 := ram[
  compB ← curB; visB ← curB + nVerts;
  edgeB ← visB + nVerts; edgeB ← edgeB - offB;
  pReg ← curB - offB; finB ← edgeB + pReg; stkB ← finB + pReg;
  iReg ← offB; finCnt ← cZero ]

private theorem setup_spec (hhd : d.hd = d.e + n) (hlink : d.link = d.hd + n - d.b)
    (hback : d.back = d.link + (d.e - d.b)) (hflag : d.flag = d.back + (d.e - d.b))
    {x : Data 28} (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hn : x.regs nVerts = n)
    (hb : x.regs offB = d.b) (he : x.regs curB = d.e) :
    ∃ y, ExecWithin w setup x y 9 ∧ Bases d y ∧ y.mem = x.mem ∧
      y.regs iReg = d.b ∧ y.regs finCnt = 0 := by
  have ht := d.total
  have hf := d.fit
  have hsp := d.spaces
  wram_exec * [setup, hc0, hn, hb, he, ← hhd, ← hlink, ← hback, ← hflag]
  exact ⟨by constructor <;> wram_simp [hc0, hc1, hn, he, hhd, hlink, hback, hflag],
    rfl, by wram_simp, by wram_simp⟩

private theorem ready_of_building {a b : ℕ → ℕ} (hin : Inputs d a)
    (hzero : ∀ i : Fin sampleCount, b (d.flag + d.p i.val) = 0)
    (hb : Building d d.e (incident d univ) b) (hf : ∀ j, j < d.e ∨ d.flag + d.e ≤ j → b j = a j) :
    Ready d ∅ b := by
  refine ⟨hin.of_eqOn (fun j hj => hf j (.inl hj)), fun u => (hb u).1, fun u => ?_, fun i => ?_⟩
  · simpa [active] using (hb u).2
  · simp [hzero, active]

private theorem run_spec {x : Data 28} (hbase : Bases d x)
    (hin : Inputs d x.mem)
    (hb : x.regs iReg = d.b) (hc : x.regs finCnt = 0)
    (k : ℕ) (hk : k ≤ n) (hkx : x.regs compIdxReg = k) :
    ∃ y, ExecWithin w (indexCode.seq rounds) x y
        (7 * n + 42 * (d.e - d.b) + (9 * n + 15) * k + 8) ∧
      (∀ u : Fin n, let S := submodularGreedy (rrCoverage d.sample) (List.finRange n) k
        y.mem (d.e + u.val) = if u ∈ S then 0 else rrResidualDegree d.sample S u + 1) ∧
      (∀ j, j < d.e ∨ d.flag + d.e ≤ j → y.mem j = x.mem j) ∧
      y.regs compB = d.e ∧ (y.regs oldFinReg : ℝ) = rrCoverage d.sample
        (submodularGreedy (rrCoverage d.sample) (List.finRange n) k) := by
  obtain ⟨a, ha, hi, hf, hzero⟩ := indexCode_spec d hbase hb hin
  have hba := hbase.frame (y := a) fun r hr => ha.regs_eq (by revert r hr; decide +kernel)
  obtain ⟨y, hy, hready, hfr, hsc⟩ := rounds_spec d k hk hba
    ((ha.regs_eq (by decide : indexCode.Preserves compIdxReg)).trans hkx)
    ((ha.regs_eq (by decide : indexCode.Preserves finCnt)).trans hc)
    (ready_of_building d hin hzero hi hf)
  have ht := d.total
  have hsp := d.spaces
  refine ⟨y, (ha.seq hy).mono (by omega), fun u => ?_, fun j hj => ?_, hsc⟩
  · intro S
    rw [hready.scores, card_incident_active]
  · exact (hfr j (by omega)).trans (hf j (by omega))

end Seed

open Seed

/-- Greedy seed selection on a packed sample buffer. The score array follows the input.
Register `compB` points to this array, whose zero entries are the selected vertices.
Register `oldFinReg` accumulates the winning residual degrees, counting hits without
a second pass over the records. -/
public def buildSeedSetCode : Code .standard 28 := setup.seq (indexCode.seq rounds)

/-- Run `k` greedy rounds over the length-prefixed records at `[b,e)`. The score array
and linked lists occupy the next `2*n + 3*(e-b)` words. Indexing initializes each flag
at its record header, so the workspace can be reused without clearing it. The code preserves
all memory outside its scratch area. Ties follow increasing vertex order. -/
public theorem buildSeedSetCode_spec {n w b e k : ℕ} {rows : List (List (Fin n))}
    {x : Data 28} (hk : k ≤ n) (hbuf : Packed x.mem b e rows)
    (hfit : Fits w (e + 2 * n + 3 * (e - b) + 1))
    (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hn : x.regs nVerts = n)
    (hb : x.regs offB = b) (he : x.regs curB = e) (hkx : x.regs compIdxReg = k) :
    let samples := fun i => (rows.get i).toFinset
    let S := submodularGreedy (rrCoverage samples) (List.finRange n) k
    ∃ y, ExecWithin w buildSeedSetCode x y
        (7 * n + 42 * (e - b) + (9 * n + 15) * k + 17) ∧
      (∀ u : Fin n, y.mem (e + u.val) = if u ∈ S then 0 else rrResidualDegree samples S u + 1) ∧
      (∀ j, j < e ∨ e + 2 * n + 3 * (e - b) ≤ j → y.mem j = x.mem j) ∧
      y.regs compB = e ∧ (y.regs oldFinReg : ℝ) = rrCoverage samples S := by
  obtain ⟨ht, p, hp, hstart, hstop, hrow⟩ := hbuf.layout
  let link := e + n + n - b
  let d : Layout n rows.length w :=
    { b := b, e := e, hd := e + n, link := link, back := link + (e - b)
      flag := link + (e - b) + (e - b), p := p, row := rows.get
      mono := hp, start := hstart, stop := hstop, next := fun i => (hrow i).1
      nd := fun i => (hrow i).2.1, total := ht
      spaces := by omega
      fit := by wram_omega }
  obtain ⟨a, ha, hbase, hmem, hr, hc⟩ := setup_spec d rfl rfl rfl rfl hc0 hc1 hn hb he
  have hin : Inputs d a.mem := by rw [hmem]; exact fun i => (hrow i).2.2
  obtain ⟨y, hy, hs, hf, hsc⟩ := run_spec d hbase hin hr hc k hk
    ((ha.regs_eq (by decide : setup.Preserves compIdxReg)).trans hkx)
  intro samples S
  refine ⟨y, (ha.seq hy).mono ?_, hs, fun j hj => ?_, hsc⟩
  · dsimp only [d]
    omega
  · rw [← hmem]
    apply hf
    dsimp only [d, link]
    omega

/-- The greedy pass leaves the sampler's control registers and the buffer bounds intact. -/
public theorem buildSeedSetCode_preserves (r : Fin 28)
    (h : r.val ≤ 8 ∨ 13 ≤ r.val ∧ r.val ≤ 16 ∨ r = compIdxReg) :
    buildSeedSetCode.Preserves r := by
  refine ⟨?_, ?_, ?_, ⟨⟨selectSeedCode_preserves r (by rcases h with h | h | rfl <;>
    first | decide | omega), ?_⟩, ?_⟩⟩ <;> revert r h <;> decide +kernel

-- The two copies of [2] make vertex 2 win first. Vertices 0 and 1 then tie.
-- Choosing 0 encounters [0, 1, 2] again. Only [1] remains, so there are four hits.
-- The scratch area starts with stale flags from an earlier pass.
private example :
    let x : Data 28 :=
      ⟨fun r => if r = nVerts then 3 else if r = cOne then 1 else if r = curB then 12
        else if r = compIdxReg then 2 else 0,
        fun i => [1, 0, 1, 1, 1, 2, 1, 2, 3, 0, 1, 2].getD i 1⟩
    ∃ y, ExecWithin 6 buildSeedSetCode x y 626 ∧
      y.mem 12 = 0 ∧ y.mem 13 = 2 ∧ y.mem 14 = 0 ∧ y.regs oldFinReg = 4 := by
  intro x
  let rows : List (List (Fin 3)) := [[0], [1], [2], [2], [0, 1, 2]]
  have hbuf : Packed x.mem 0 12 rows := by
    unfold rows
    repeat' first | apply Packed.cons | apply Packed.nil | rfl | decide
  obtain ⟨y, hy, hs, -, -, hits⟩ := buildSeedSetCode_spec (w := 6) (k := 2) (by decide)
    hbuf (by decide) rfl rfl rfl rfl rfl rfl
  let samples := fun i => (rows.get i).toFinset
  have he : submodularGreedy (rrCoverage samples) (List.finRange 3) 2 = {0, 2} := by
    rw [show List.finRange 3 = [0, 1, 2] by decide]
    simp +decide [submodularGreedy, submodularGreedyLoop, submodularGreedyStep,
      scanCandidates, rrCoverage_eq_card_filter, List.eraseDups_eq_self.mpr
        (by decide : ([0, 1, 2] : List (Fin 3)).Nodup), samples, rows]
  refine ⟨y, hy, ?_⟩
  change ∀ u : Fin 3, y.mem (12 + u.val) = if u ∈ submodularGreedy (rrCoverage samples)
    (List.finRange 3) 2 then 0 else _ at hs
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  rw [he] at h0 h1 h2
  refine ⟨h0.trans (by decide), h1.trans (by decide), h2.trans (by decide), ?_⟩
  change (y.regs oldFinReg : ℝ) = rrCoverage samples
    (submodularGreedy (rrCoverage samples) (List.finRange 3) 2) at hits
  rw [he, rrCoverage_eq_card_filter] at hits
  exact (Nat.cast_injective (R := ℝ) hits).trans (by decide)

end Cslib.Algorithms.WordRAM

end
