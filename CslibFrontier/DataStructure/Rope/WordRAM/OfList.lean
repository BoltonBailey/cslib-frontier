/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.DataStructure.Rope.WordRAM.Encoding
import CslibFrontier.Computability.WordRAM.Procedure.Compile
import CslibFrontier.Computability.WordRAM.Procedure.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Bounded
import CslibFrontier.Tactic.UpdateSimp

/-!
# Bulk construction of bounded-chunk ropes on the Word RAM

The recursive procedure follows the balanced fold of the input chunks. Each leaf copies a
consecutive input slice to the allocation frontier. An internal node saves its right subtree's
chunk count and the pointer returned by the left call. The join writes the two pointers and
cached length and height after both children.

The source proof tracks the allocation interval, the number of native instructions and the
maximum call depth. The compiler turns its two saved registers into three words per suspended call.

## Main definitions

* `ofListCode` builds a rope using a single call stack.

## Main results

* `ofListCode_spec` bounds the native instructions, heap allocation and stack footprint in terms
  of the number of chunks. `ofListCode_linear_spec` expresses the bounds in the input length.
-/

open Cslib.ForMathlib.List (flatten_toChunks length_toChunks length_toChunks_le toChunks_of_ne_nil)

namespace Cslib.DataStructure.Rope.WordRAM.Bulk

open Cslib.WordRAM Cslib.WordRAM.Procedure

abbrev src : Fin 21 := 0
abbrev remn : Fin 21 := 1
abbrev chunk : Fin 21 := 2
abbrev freep : Fin 21 := 3
abbrev stack : Fin 21 := 4
abbrev node : Fin 21 := 6
abbrev one : Fin 21 := 7
abbrev two : Fin 21 := 8
abbrev zero : Fin 21 := 9
abbrev count : Fin 21 := 10
abbrev later : Fin 21 := 11
abbrev leftp : Fin 21 := 12
abbrev tmp : Fin 21 := 13
abbrev len : Fin 21 := 14
abbrev height : Fin 21 := 15
abbrev val : Fin 21 := 16
abbrev stop : Fin 21 := 17
def saved : Fin 2 ↪ Fin 21 := ⟨![later, leftp], by decide⟩
def copyStep : Code .standard 21 := ram[
  val ← *src; *freep ← val; src ← src + one; freep ← freep + one ]

def copyLoop : Code .standard 21 := .loop (.lt src stop) copyStep

def record (fields : List (Fin 21)) : Code .standard 21 :=
  fields.foldr (fun field rest =>
    .seq (ram[ *freep ← field; freep ← freep + one ]) rest) .skip

def leafArgs : Code .standard 21 := ram[
  remn ← remn - len; stop ← src + len; node ← freep ]

def leaf : Code .standard 21 :=
  .seq (ram[ if chunk < remn then [ len ← chunk ] else [ len ← remn ] ])
    (.seq leafArgs (.seq (record [one, len]) (.seq copyLoop (.op (.const height 0)))))

def joinArgs : Code .standard 21 := ram[
  height ← height + one; tmp ← leftp + one; val ← *tmp; len ← val + len;
  tmp ← node; node ← freep ]

def join : Code .standard 21 := .seq joinArgs (record [two, len, height, leftp, tmp])

def body : Body 21 := proc[
  if count = one then [ ⟪leaf⟫; return ] else [
    tmp ← count / two; later ← count - tmp;
    call [ count ← tmp ];
    leftp ← node;
    call [ count ← later ];
    ⟪join⟫; return ] ]

private theorem copyStep_exec {w top pos dst : ℕ} (x : Data 21)
    (hs : x.regs src = pos) (hd : x.regs freep = dst) (h1 : x.regs one = 1)
    (hp : pos < top) (hf : dst < top) (hfit : Fits w top) :
    ∃ y, ExecBounded w top copyStep x y 4 ∧
      y.regs src = pos + 1 ∧ y.regs freep = dst + 1 ∧
      y.mem = Function.update x.mem dst (x.mem pos) := by
  wram_exec bounded [hs, hd, h1]

private theorem copyLoop_exec {w top pos dst k : ℕ} (x : Data 21)
    (hs : x.regs src = pos) (hd : x.regs freep = dst)
    (he : x.regs stop = pos + k) (h1 : x.regs one = 1)
    (hdis : pos + k ≤ dst) (hroom : dst + k ≤ top) (hfit : Fits w top) :
    ∃ y, ExecBounded w top copyLoop x y (6 * k + 2) ∧
      y.regs src = pos + k ∧ y.regs freep = dst + k ∧
      (∀ i < k, y.mem (dst + i) = x.mem (pos + i)) ∧
      ∀ d, d < dst ∨ dst + k ≤ d → y.mem d = x.mem d := by
  induction k generalizing x pos dst with
  | zero =>
    exact ⟨x, .loop_exit (by simp [Cond.holds_lt, hs, he]), by simpa using hs, by simpa using hd,
      by simp, by simp⟩
  | succ k ih =>
    obtain ⟨s, stepRun, ss, sd, sm⟩ := copyStep_exec x hs hd h1 (by lia) (by lia) hfit
    have se : s.regs stop = (pos + 1) + k := (stepRun.regs_eq (by decide)).trans (by lia)
    obtain ⟨y, rest, ys, yd, reads, outside⟩ := ih s ss sd se
      ((stepRun.regs_eq (by decide)).trans h1) (by lia) (by lia)
    refine ⟨y, (ExecBounded.loop_iter (by simp only [Cond.holds_lt, hs, he]; lia)
      stepRun rest).mono (by lia), by lia, by lia, ?_, fun d hd => ?_⟩
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero, outside _ (Or.inl (by lia)), sm, Function.update_self]
      | succ i =>
        have rr := reads i (by lia)
        rw [sm] at rr
        update_simp at rr
        rw [show dst + (i + 1) = dst + 1 + i by lia, show pos + (i + 1) = pos + 1 + i by lia]
        exact rr
    · rw [outside d (by lia), sm]
      update_simp

private theorem record_exec {w top a : ℕ} (fields : List (Fin 21)) (x : Data 21)
    (hf : x.regs freep = a) (ho : x.regs one = 1) (hr : a + fields.length ≤ top)
    (hs : freep ∉ fields) (hfit : Fits w top) :
    ∃ y, ExecBounded w top (record fields) x y (2 * fields.length) ∧
      y.regs = Function.update x.regs freep (a + fields.length) ∧
      (∀ i : Fin fields.length, y.mem (a + i.val) = x.regs fields[i]) ∧
      ∀ d, d < a ∨ a + fields.length ≤ d → y.mem d = x.mem d := by
  induction fields generalizing x a with
  | nil => wram_exec bounded [record, ← hf]
  | cons field fields ih =>
    let m := (x.write a (x.regs field)).set freep (a + 1)
    have ha : a < top := by simp at hr; lia
    have run : ExecBounded w top (ram[ *freep ← field; freep ← freep + one ]) x m 2 := by
      wram_exec bounded [m, hf, ho]
    obtain ⟨y, rest, regs, read, outside⟩ := ih m (a := a + 1) (by simp [m])
      (by simp +decide [m, ho]) (by simp at hr; lia) (fun h => hs (by simp [h]))
    refine ⟨y, (run.seq rest).mono (by simp; lia), ?_, ?_, fun d hd => ?_⟩
    · rw [regs]; simp [m, Function.update_idem, Nat.add_assoc, Nat.add_comm 1]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [show a + (0 : Fin (_ + 1)).val = a by rfl, outside a (Or.inl (by lia))]
        simp [m, Data.write_mem]
      · have hi := read j
        have hj : fields[j] ≠ freep := fun he => hs (by rw [← he]; simp)
        have hv : m.regs fields[j] = x.regs fields[j] := by wram_simp [m, hj]
        rw [hv] at hi
        simpa [Nat.add_assoc, Nat.add_comm 1] using hi
    · simp only [List.length_cons] at hd
      rw [outside d (by lia)]
      simp only [m, Data.set_mem, Data.write_mem]
      update_simp

private theorem leafArgs_exec {w top pos free avail m : ℕ} (x : Data 21)
    (hs : x.regs src = pos) (hf : x.regs freep = free) (ha : x.regs remn = avail)
    (hl : x.regs len = m) (hem : m ≤ avail) (he : pos + avail ≤ top) (hfit : Fits w top) :
    ∃ y, ExecBounded w top leafArgs x y 3 ∧
      y.regs remn = avail - m ∧ y.regs stop = pos + m ∧ y.regs node = free ∧ y.mem = x.mem := by
  wram_exec bounded [hs, hf, ha, hl]

/-- Register conventions shared by leaf and internal subtrees. -/
private structure Constants (B : ℕ) (x : Data 21) : Prop where
  chunk_eq : x.regs chunk = B
  one_eq : x.regs one = 1
  two_eq : x.regs two = 2

private theorem Constants.of_exec {B w top t : ℕ} {x y : Data 21} {c : Code .standard 21}
    (h : Constants B x) (he : ExecBounded w top c x y t)
    (hc : c.Preserves chunk) (ho : c.Preserves one) (ht : c.Preserves two) : Constants B y :=
  ⟨(he.regs_eq hc).trans h.chunk_eq, (he.regs_eq ho).trans h.one_eq,
    (he.regs_eq ht).trans h.two_eq⟩

private theorem leaf_exec {w top pos free avail B : ℕ} (x : Data 21) (xs : List ℕ)
    (hregs : Constants B x) (hxs : xs.length = min B avail)
    (hs : x.regs src = pos) (hf : x.regs freep = free) (ha : x.regs remn = avail)
    (hinput : ∀ i (hi : i < xs.length), x.mem (pos + i) = xs[i])
    (hi : pos + avail ≤ free) (hr : free + 2 + xs.length ≤ top) (hfit : Fits w top) :
    ∃ y, ExecBounded w top leaf x y (6 * xs.length + 13) ∧ Constants B y ∧
      y.regs src = pos + xs.length ∧ y.regs remn = avail - xs.length ∧
      y.regs freep = free + 2 + xs.length ∧ y.regs node = free ∧
      y.regs len = xs.length ∧ y.regs height = 0 ∧
      Encodes (free + 2 + xs.length) y.mem free (.leaf xs) ∧
      ∀ d, d < free ∨ free + 2 + xs.length ≤ d → y.mem d = x.mem d := by
  let m := xs.length
  have hm : m ≤ avail := by dsimp [m]; lia
  let s := x.set len m
  let select : Code .standard 21 := ram[ if chunk < remn then [ len ← chunk ] else [ len ← remn ] ]
  have sel : ExecBounded w top select x s 3 := by
    apply ExecBounded.of_execWithin_regOnly (by decide)
    wram_exec * [select, hregs.chunk_eq, ha]
    · simp [s, m, hxs, min_eq_left (by lia : B ≤ avail)]
    · simp [s, m, hxs, min_eq_right (by lia : avail ≤ B)]
  obtain ⟨a, arun, ar, ae, an, am⟩ := leafArgs_exec (pos := pos) (free := free)
    (avail := avail) (m := m) s (by simp +decide [s, hs])
    (by simp +decide [s, hf]) (by simp +decide [s, ha]) (by simp [s]) hm (by lia) hfit
  have af : a.regs freep = free := (arun.regs_eq (by decide)).trans (by simp +decide [s, hf])
  have ao : a.regs one = 1 := (arun.regs_eq (by decide)).trans (by simp +decide [s, hregs.one_eq])
  have asrc : a.regs src = pos := (arun.regs_eq (by decide)).trans (by simp +decide [s, hs])
  have al : a.regs len = m := (arun.regs_eq (by decide)).trans (by simp [s])
  obtain ⟨b, brun, br, bread, bframe⟩ :=
    record_exec [one, len] a af ao (by simp; lia) (by decide) hfit
  have bsrc : b.regs src = pos := (brun.regs_eq (by decide)).trans asrc
  have bf : b.regs freep = free + 2 := by simp [br]
  have be : b.regs stop = pos + m := (brun.regs_eq (by decide)).trans ae
  have bo : b.regs one = 1 := (brun.regs_eq (by decide)).trans ao
  obtain ⟨c, crun, cs, cf, cread, cframe⟩ :=
    copyLoop_exec b bsrc bf be bo (by lia) hr hfit
  have endRun := ExecBounded.const (L := top) (B := .standard) (w := w) (x := c) (d := height)
    (fits_zero w)
  have run : ExecBounded w top leaf x (c.set height 0) (6 * m + 13) :=
    (sel.seq (arun.seq (brun.seq (crun.seq endRun)))).mono (by simp; lia)
  have nc := hregs.of_exec run (by decide) (by decide) (by decide)
  refine ⟨_, run, nc, by simpa +decide using cs, ?_, by simpa +decide using cf, ?_, ?_,
    by simp, ?_, fun d hd => ?_⟩
  · simpa +decide using (crun.regs_eq (reg := remn) (by decide)).trans
      ((brun.regs_eq (by decide)).trans ar)
  · simpa +decide using (crun.regs_eq (reg := node) (by decide)).trans
      ((brun.regs_eq (by decide)).trans an)
  · simpa +decide using (crun.regs_eq (reg := len) (by decide)).trans
      ((brun.regs_eq (by decide)).trans al)
  · refine ⟨le_rfl, ?_, ?_, fun i hi' => ?_⟩
    · simpa using (cframe free (Or.inl (by lia))).trans ((bread 0).trans ao)
    · simpa using (cframe (free + 1) (Or.inl (by lia))).trans ((bread 1).trans al)
    · rw [Data.set_mem, cread i hi', bframe _ (Or.inl (by lia)), am]
      exact hinput i hi'
  · rw [Data.set_mem, cframe _ (by dsimp [m]; lia), bframe _ (by simp; lia), am, Data.set_mem]

private theorem joinArgs_exec {w top free lp rp ln rn h : ℕ} (x : Data 21)
    (hf : x.regs freep = free) (hl : x.regs leftp = lp) (hroot : x.regs node = rp)
    (hh : x.regs height = h) (hn : x.regs len = rn) (ho : x.regs one = 1)
    (hm : x.mem (lp + 1) = ln) (hread : lp + 1 < top) (hsize : ln + rn ≤ top)
    (hhfit : h + 1 ≤ top) (hfit : Fits w top) :
    ∃ y, ExecBounded w top joinArgs x y 6 ∧ y.mem = x.mem ∧ y.regs node = free ∧
      y.regs len = ln + rn ∧ y.regs height = h + 1 ∧ y.regs tmp = rp := by
  wram_exec bounded [hf, hl, hroot, hh, hn, ho, hm]

private theorem join_exec {w top free lp rp B : ℕ} (x : Data 21) (l r : Rope ℕ)
    (hregs : Constants B x) (hf : x.regs freep = free) (hl : x.regs leftp = lp)
    (hroot : x.regs node = rp) (hh : x.regs height = r.height) (hn : x.regs len = r.length)
    (heL : Encodes free x.mem lp l) (heR : Encodes free x.mem rp r)
    (hneL : l.isEmpty = false) (hneR : r.isEmpty = false) (hle : l.height ≤ r.height)
    (hsize : l.length + r.length ≤ top) (hhfit : r.height + 1 ≤ top)
    (hr : free + 5 ≤ top) (hfit : Fits w top) :
    ∃ y, ExecBounded w top join x y 16 ∧ Constants B y ∧
      y.regs freep = free + 5 ∧ y.regs node = free ∧
      y.regs len = (mkNode l r).length ∧ y.regs height = (mkNode l r).height ∧
      Encodes (free + 5) y.mem free (mkNode l r) ∧
      ∀ d, d < free ∨ free + 5 ≤ d → y.mem d = x.mem d := by
  have hpos := heL.le
  obtain ⟨a, arun, am, an, al, ah, atmp⟩ := joinArgs_exec x hf hl hroot hh hn hregs.one_eq
    heL.length (by lia) hsize hhfit hfit
  have af : a.regs freep = free := (arun.regs_eq (by decide)).trans hf
  have ao : a.regs one = 1 := (arun.regs_eq (by decide)).trans hregs.one_eq
  obtain ⟨y, recRun, regs, read, frame⟩ :=
    record_exec [two, len, height, leftp, tmp] a af ao (by simpa using hr) (by decide) hfit
  have run : ExecBounded w top join x y 16 := arun.seq recRun
  have kept (d : ℕ) (hd : d < free ∨ free + 5 ≤ d) : y.mem d = x.mem d := (frame d hd).trans
    (congrFun am d)
  have leftStored := (heL.congr (fun d hd => (kept d (Or.inl hd)).symm)).mono
    (show free ≤ free + 5 by lia)
  have rightStored := (heR.congr (fun d hd => (kept d (Or.inl hd)).symm)).mono
    (show free ≤ free + 5 by lia)
  rw [mkNode_of_isEmpty_eq_false hneL hneR, max_eq_right hle]
  have twoA := (arun.regs_eq (reg := two) (by decide)).trans hregs.two_eq
  have linkA := (arun.regs_eq (reg := leftp) (by decide)).trans hl
  refine ⟨y, run, hregs.of_exec run (by decide) (by decide) (by decide),
    by simp [regs], (recRun.regs_eq (by decide)).trans an,
    (recRun.regs_eq (by decide)).trans al, (recRun.regs_eq (by decide)).trans ah,
    ⟨le_rfl, (read 0).trans twoA, (read 1).trans al, (read 2).trans ah, ?_, ?_⟩, kept⟩
  · have h : y.mem (free + 3) = lp := (read 3).trans linkA
    exact h.symm ▸ leftStored
  · have h : y.mem (free + 4) = rp := (read 4).trans atmp
    exact h.symm ▸ rightStored

private def fold (cs : List (List ℕ)) : Rope ℕ :=
  cs.balancedFold mkNode .empty Rope.leaf

private theorem length_fold (cs : List (List ℕ)) : (fold cs).length = cs.flatten.length := by
  refine List.balancedFold_induction (op := mkNode) (e := Rope.empty) (f := Rope.leaf)
    (p := fun cs (t : Rope ℕ) => t.length = cs.flatten.length) ?_ ?_ ?_ cs
  · rfl
  · intro u; simp [Rope.length]
  · intro l r a b _ _ ha hb
    rw [List.flatten_append, List.length_append, ← ha, ← hb]
    cases a <;> cases b <;> simp [mkNode, Rope.length]

private def words (cs : List (List ℕ)) : ℕ := cs.flatten.length + 7 * cs.length - 5

private theorem words_append {l r : List (List ℕ)} (hl : 0 < l.length) (hr : 0 < r.length) :
    words (l ++ r) = words l + words r + 5 := by
  simp only [words, List.flatten_append, List.length_append]; lia

/-- The next leaf takes a full chunk or all remaining input, whichever is shorter. -/
private def ChunkSizes (B : ℕ) : List (List ℕ) → ℕ → Prop
  | [], _ => True
  | c :: cs, available => c.length = min B available ∧ ChunkSizes B cs (available - c.length)

private theorem ChunkSizes.append {B available : ℕ} (l r : List (List ℕ))
    (h : ChunkSizes B (l ++ r) available) :
    ChunkSizes B l available ∧ ChunkSizes B r (available - l.flatten.length) := by
  induction l generalizing available with
  | nil => simpa [ChunkSizes] using h
  | cons c cs ih =>
    obtain ⟨hl, hr⟩ := ih h.2
    exact ⟨⟨h.1, hl⟩, by simpa [Nat.sub_sub] using hr⟩

private theorem ChunkSizes.total_le {B n : ℕ} {cs : List (List ℕ)} (h : ChunkSizes B cs n) :
    cs.flatten.length ≤ n := by
  induction cs generalizing n with
  | nil => simp
  | cons c cs ih =>
    have h₁ := h.1
    have h₂ := ih h.2
    simp only [List.flatten_cons, List.length_append]; lia

private theorem chunkSizes_toChunks {B : ℕ} (hB : 0 < B) (xs : List ℕ) :
    ChunkSizes B (xs.toChunks B) xs.length := by
  by_cases hn : xs = []
  · subst xs
    have hz : ([] : List ℕ).toChunks B = [] := List.eq_nil_of_length_eq_zero (by
      rw [length_toChunks hB]; exact Nat.div_eq_of_lt (by simp; lia))
    rw [hz]; trivial
  · rw [toChunks_of_ne_nil hB hn]
    refine ⟨by simp, ?_⟩
    have he : xs.length - (xs.take B).length = (xs.drop B).length := by simp; lia
    rw [he]
    exact chunkSizes_toChunks hB (xs.drop B)
termination_by xs.length
decreasing_by simp; have := List.length_pos_iff.2 hn; lia

private structure Built (B pos avail free : ℕ) (cs : List (List ℕ)) (x y : Data 21) : Prop where
  constants : Constants B y
  source : y.regs src = pos + cs.flatten.length
  remaining : y.regs remn = avail - cs.flatten.length
  frontier : y.regs freep = free + words cs
  length : y.regs len = (fold cs).length
  height : y.regs Bulk.height = (fold cs).height
  encoded : Encodes (free + words cs) y.mem (y.regs node) (fold cs)
  preserved : ∀ d, d < free ∨ free + words cs ≤ d → y.mem d = x.mem d

private theorem evalLeaf {B w top pos avail free : ℕ} (xs : List ℕ) (x : Data 21)
    (cfg : Constants B x) (hc : x.regs count = 1) (sizes : ChunkSizes B [xs] avail)
    (hs : x.regs src = pos) (hr : x.regs remn = avail) (hf : x.regs freep = free)
    (input : ∀ i (hi : i < xs.length), x.mem (pos + i) = xs[i])
    (hsep : pos + avail ≤ free) (hspace : free + words [xs] ≤ top) (hfit : Fits w top) :
    ∃ y cost depth, Body.EvalNative w top saved body body x y cost depth ∧
      cost + 71 ≤ 6 * xs.length + 105 ∧ depth ≤ Nat.clog 2 1 ∧ Built B pos avail free [xs] x y := by
  have hw : words [xs] = xs.length + 2 := by simp [words]
  obtain ⟨y, hy, c, ys, yr, yf, yn, yl, yh, he, hm⟩ :=
    leaf_exec x xs cfg sizes.1 hs hf hr input hsep (by lia) hfit
  have ev : Body.EvalNative w top saved body body x y ((6 * xs.length + 13) + 20 + 1) 0 :=
    .branch_pos (hc.trans cfg.one_eq.symm) (.exec hy .ret)
  refine ⟨y, _, _, ev, by lia, by simp, ?_⟩
  have fr : free + words [xs] = free + 2 + xs.length := by lia
  refine ⟨c, by simpa using ys, by simpa using yr, by simpa only [fr] using yf, ?_, ?_, ?_, ?_⟩
  · simpa [fold, Rope.length] using yl
  · simpa [fold, Rope.height] using yh
  · simpa only [fr, yn, fold, List.balancedFold_singleton] using he
  · rwa [fr]

private theorem nonempty_fold {cs : List (List ℕ)} (h : 0 < cs.length) :
    (fold cs).isEmpty = false :=
  (balanced_foldChunks cs).2.2 (List.length_pos_iff.mp h)

private theorem restoreConstants {B : ℕ} (p c : Data 21) (h : Constants B c) :
    Constants B (restore saved p c) :=
  ⟨(restore_other _ _ _ (by decide)).trans h.chunk_eq,
   (restore_other _ _ _ (by decide)).trans h.one_eq,
   (restore_other _ _ _ (by decide)).trans h.two_eq⟩

private def Reads (mem : ℕ → ℕ) (pos : ℕ) (xs : List ℕ) : Prop :=
  ∀ i (hi : i < xs.length), mem (pos + i) = xs[i]

private theorem Reads.left {mem : ℕ → ℕ} {pos : ℕ} {l r : List ℕ}
    (h : Reads mem pos (l ++ r)) : Reads mem pos l := by
  intro i hi
  have hv := h i (by simp; lia)
  simpa only [List.getElem_append_left hi] using hv

private theorem Reads.right {m m' : ℕ → ℕ} {pos : ℕ} {l r : List ℕ}
    (h : Reads m pos (l ++ r)) (keep : ∀ i < pos + (l ++ r).length, m' i = m i) :
    Reads m' (pos + l.length) r := by
  intro i hi
  have hv := h (l.length + i) (by simp; lia)
  rw [Nat.add_assoc, keep _ (by simp; lia), hv, List.getElem_append_right (by lia)]
  simp

private theorem fold_halves {cs : List (List ℕ)} (h : 2 ≤ cs.length) :
    fold cs = mkNode (fold (cs.take (cs.length / 2))) (fold (cs.drop (cs.length / 2))) :=
  List.balancedFold_of_two_le h

private def splitState (x : Data 21) (k : ℕ) := (x.set tmp (k / 2)).set later (k - k / 2)

private noncomputable def resumeLeft (p left : Data 21) :=
  (restore saved p left).set leftp (left.regs node)

private theorem node_control {w top k tL tR dL dR : ℕ} {x left right y : Data 21}
    (hc : x.regs count = k) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hk : 2 ≤ k) (hfit : Fits w k)
    (evL : Body.EvalNative w top saved body body ((splitState x k).set count (k / 2)) left tL dL)
    (evR : Body.EvalNative w top saved body body
      ((resumeLeft (splitState x k) left).set count (k - k / 2)) right tR dR)
    (jrun : ExecBounded w top join (restore saved (resumeLeft (splitState x k) left) right) y 16) :
    Body.EvalNative w top saved body body x y (tL + tR + 71) (max (dL + 1) (dR + 1)) := by
  let a := x.set tmp (k / 2)
  let p := splitState x k
  let m := restore saved p left
  let q := resumeLeft p left
  have hdiv : ExecBounded w top (ram[ tmp ← count / two ]) x a 1 := by
    wram_exec bounded [a, hc, h2]
  have hsub : ExecBounded w top (ram[ later ← count - tmp ]) a p 1 := by
    wram_exec bounded [a, p, splitState, hc]
  have hleft : ExecBounded (B := .standard) w top (ram[ count ← tmp ])
      p (p.set count (k / 2)) 1 := by
    wram_exec bounded [p, splitState]
  have hsave : ExecBounded (B := .standard) w top (ram[ leftp ← node ]) m q 1 := by
    wram_exec bounded [m, q, resumeLeft, restore_other]
  have hlater : m.regs later = k - k / 2 := by
    calc
      m.regs later = p.regs later := restore_saved saved p left 0
      _ = _ := by simp [p, splitState]
  have hright : ExecBounded (B := .standard) w top (ram[ count ← later ])
      q (q.set count (k - k / 2)) 1 := by
    have readLater : q.regs later = k - k / 2 := (Data.set_regs_of_ne (by decide) _).trans hlater
    wram_exec bounded [readLater]
  have htest : ¬(Cond.eq count one).Holds x := by simp only [Cond.holds_eq, hc, h1]; lia
  have he : Body.EvalNative w top saved body body x y
      (1 + (1 + (1 + tL + (1 + (1 + tR + (16 + 20) + 14)) + 14)) + 2)
      (max (dL + 1) (max (dR + 1) 0)) :=
    .branch_neg htest (.exec hdiv (.exec hsub (.call hleft evL (.exec hsave
      (.call hright evR (.exec jrun .ret))))))
  convert he using 1 <;> lia

private theorem evalTree {w top B : ℕ} (cs : List (List ℕ)) (x : Data 21) {pos avail free : ℕ}
    (nonempty : 0 < cs.length) (cfg : Constants B x) (hc : x.regs count = cs.length)
    (hs : x.regs src = pos) (ha : x.regs remn = avail) (hf : x.regs freep = free)
    (sizes : ChunkSizes B cs avail) (input : Reads x.mem pos cs.flatten)
    (hsep : pos + avail ≤ free) (hspace : free + words cs ≤ top) (hfit : Fits w top) :
    ∃ y cost depth, Body.EvalNative w top saved body body x y cost depth ∧
      cost + 71 ≤ 6 * cs.flatten.length + 105 * cs.length ∧ depth ≤ Nat.clog 2 cs.length ∧
      Built B pos avail free cs x y := by
  by_cases single : cs.length = 1
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp single
    simp only [List.length_singleton] at hc
    simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_singleton,
      Nat.mul_one] using
      evalLeaf c x cfg hc sizes hs ha hf (by simpa [Reads] using input) hsep hspace hfit
  · let k := cs.length
    let l := cs.take (k / 2)
    let r := cs.drop (k / 2)
    have hk : 2 ≤ k := by lia
    have hl : l.length = k / 2 := by simp [l, k, Nat.div_le_self]
    have hr : r.length = k - k / 2 := by simp [r, k]
    have cat : l ++ r = cs := List.take_append_drop _ _
    have flat : l.flatten ++ r.flatten = cs.flatten := by rw [← List.flatten_append, cat]
    have lengths : l.flatten.length + r.flatten.length = cs.flatten.length := by
      rw [← List.length_append, flat]
    have recWords : words cs = words l + words r + 5 := cat ▸ words_append (by lia) (by lia)
    have ⟨lsizes, rsizes⟩ := ChunkSizes.append l r (cat.symm ▸ sizes)
    have inWords : Reads x.mem pos (l.flatten ++ r.flatten) := flat.symm ▸ input
    let p := splitState x k
    let xL := p.set count (k / 2)
    have getL {i : Fin 21} (h : i ≠ count ∧ i ≠ later ∧ i ≠ tmp) : xL.regs i = x.regs i := by
      simp [xL, p, splitState, h.1, h.2.1, h.2.2]
    have lcfg : Constants B xL :=
      ⟨(getL (by decide)).trans cfg.chunk_eq, (getL (by decide)).trans cfg.one_eq,
        (getL (by decide)).trans cfg.two_eq⟩
    obtain ⟨left, tL, dL, evL, boundL, depthL, bl⟩ := evalTree l xL (by lia) lcfg
      (by simp [xL, hl]) ((getL (by decide)).trans hs) ((getL (by decide)).trans ha)
      ((getL (by decide)).trans hf) lsizes inWords.left hsep (by lia) hfit
    let q := resumeLeft p left
    let xR := q.set count (k - k / 2)
    have getR {i : Fin 21} (h : (∀ j, saved j ≠ i) ∧ i ≠ count ∧ i ≠ leftp) :
        xR.regs i = left.regs i :=
      (Data.set_regs_of_ne h.2.1 _).trans
        ((Data.set_regs_of_ne h.2.2 _).trans (restore_other _ _ _ h.1))
    have rcfg : Constants B xR :=
      ⟨(getR (by decide)).trans bl.constants.chunk_eq, (getR (by decide)).trans bl.constants.one_eq,
        (getR (by decide)).trans bl.constants.two_eq⟩
    have rmem : xR.mem = left.mem := restore_mem saved p left
    have htotal := sizes.total_le
    have llen := lsizes.total_le
    have rinput : Reads xR.mem (pos + l.flatten.length) r.flatten := inWords.right fun i hi => by
      rw [List.length_append] at hi
      exact (congrFun rmem _).trans (bl.preserved i (Or.inl (by lia)))
    obtain ⟨right, tR, dR, evR, boundR, depthR, br⟩ := evalTree r xR (by lia) rcfg
      (by simp [xR, hr]) ((getR (by decide)).trans bl.source)
      ((getR (by decide)).trans bl.remaining) ((getR (by decide)).trans bl.frontier)
      rsizes rinput (by lia) (by lia) hfit
    let z := restore saved q right
    have getZ {i : Fin 21} (hi : ∀ j, saved j ≠ i) : z.regs i = right.regs i :=
      restore_other _ _ _ hi
    have zp : z.regs leftp = left.regs node :=
      (restore_saved saved q right (1 : Fin 2)).trans (Data.set_regs_self _ _ _)
    have zm : z.mem = right.mem := restore_mem ..
    have leftTree := (bl.encoded.congr (mem' := z.mem) fun i hi => by
      rw [zm, br.preserved i (Or.inl hi), rmem]).mono
      (show free + words l ≤ free + words l + words r by lia)
    have htree : fold cs = mkNode (fold l) (fold r) := fold_halves hk
    have hright : (fold r).height ≤ r.length :=
      (height_foldChunks r).trans_le (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
    have hwords : free + (cs.flatten.length + 7 * k - 5) ≤ top := hspace
    obtain ⟨y, jrun, constants, yF, yn, yl, yh, enc, keep⟩ := join_exec z (fold l) (fold r)
      (restoreConstants _ _ br.constants) ((getZ (by decide)).trans br.frontier) zp
      (getZ (by decide)) ((getZ (by decide)).trans br.height) ((getZ (by decide)).trans br.length)
      leftTree (zm.symm ▸ br.encoded) (nonempty_fold (by lia)) (nonempty_fold (by lia))
      ((height_foldChunks l).trans_le
        ((Nat.clog_mono_right 2 (by lia)).trans_eq (height_foldChunks r).symm))
      (length_fold l ▸ length_fold r ▸ (by lia)) (by lia) (by lia) hfit
    have ev := node_control hc cfg.one_eq cfg.two_eq hk (by fits) evL evR jrun
    have fEnd : free + words cs = free + words l + words r + 5 := by lia
    refine ⟨y, _, _, ev, by lia, ?_,
      ⟨constants, ?_, ?_, by rwa [fEnd], htree.symm ▸ yl, htree.symm ▸ yh,
        htree.symm ▸ fEnd.symm ▸ yn.symm ▸ enc, fun d hd => ?_⟩⟩
    · have dmax : max (Nat.clog 2 l.length + 1) (Nat.clog 2 r.length + 1) = Nat.clog 2 k := by
        rw [max_eq_right (Nat.add_le_add_right (Nat.clog_mono_right 2 (by lia)) 1),
          Nat.clog_of_two_le (by decide) hk, hr, show k - k / 2 = (k + 2 - 1) / 2 by lia]
      exact dmax ▸ max_le_max (Nat.add_le_add_right depthL 1) (Nat.add_le_add_right depthR 1)
    · exact ((jrun.regs_eq (reg := src) (by decide)).trans
        ((getZ (by decide)).trans br.source)).trans (by lia)
    · exact ((jrun.regs_eq (reg := remn) (by decide)).trans
        ((getZ (by decide)).trans br.remaining)).trans (by lia)
    · rw [keep d (by lia), zm, br.preserved d (by lia), rmem, bl.preserved d (by lia)]
      rfl
termination_by cs.length
decreasing_by
  all_goals dsimp [l, r, k] at *
  all_goals lia

/-- The recursive source ranges over the actual chunks, writes their balanced fold and modifies
only the words between its initial and final allocation frontiers. -/
theorem sourceRoot {w I A T B : ℕ} {xs : List ℕ} (x : Data 21) (hB : 0 < B)
    (hne : xs ≠ []) (hIA : I + xs.length ≤ A)
    (hAT : A + xs.length + 7 * (xs.toChunks B).length + 2 ≤ T) (hfit : Fits w T)
    (hin : ∀ i (hi : i < xs.length), x.mem (I + i) = xs[i])
    (hI : x.regs src = I) (hn : x.regs remn = xs.length) (hb : x.regs chunk = B)
    (hA : x.regs freep = A) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hc : x.regs count = (xs.toChunks B).length) :
    ∃ y cost depth, Body.EvalNative w T saved body body x y cost depth ∧
      cost ≤ 7 * xs.length + 113 * (xs.toChunks B).length - 40 ∧
      depth ≤ Nat.clog 2 (xs.toChunks B).length ∧
      y.regs freep = A + (xs.length + 7 * (xs.toChunks B).length - 5) ∧
      Encodes (y.regs freep) y.mem (y.regs node) (ofList B xs) ∧
      ∀ d, d < A ∨ A + (xs.length + 7 * (xs.toChunks B).length - 5) ≤ d → y.mem d = x.mem d := by
  let cs := xs.toChunks B
  have hk : 0 < cs.length := by
    rw [show cs = xs.toChunks B from rfl, length_toChunks hB]
    exact Nat.div_pos (by have := List.length_pos_iff.2 hne; lia) hB
  have flat : cs.flatten = xs := flatten_toChunks B xs
  have hw : words cs = xs.length + 7 * cs.length - 5 := by simp only [words, flat]
  have same : fold cs = ofList B xs := by simp [fold, ofList, cs, Nat.max_eq_right hB]
  obtain ⟨y, t, d, ev, bound, depth, post⟩ := evalTree cs x hk ⟨hb, h1, h2⟩ hc hI hn hA
    (chunkSizes_toChunks hB xs) (by rwa [flat]) hIA (by rw [hw]; dsimp [cs]; lia) hfit
  rw [flat] at bound
  refine ⟨y, t, d, ev, by dsimp [cs] at bound; lia, depth,
    by simpa only [hw] using post.frontier, ?_, ?_⟩
  · rw [post.frontier, ← same]
    exact post.encoded
  · simpa only [hw] using post.preserved

end Cslib.DataStructure.Rope.WordRAM.Bulk

public section

namespace Cslib.DataStructure.Rope.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Procedure Bulk

namespace OfListReg
/-- The start of the input block. -/
@[expose] def rIn : Fin 29 := 0
/-- The number of input elements. -/
@[expose] def rN : Fin 29 := 1
/-- The chunk bound `B`. -/
@[expose] def rB : Fin 29 := 2
/-- The allocation frontier; the start of the free region on entry, its new end on exit. -/
@[expose] def rF : Fin 29 := 3
/-- Base address of the saved call frames. -/
@[expose] def rTasks : Fin 29 := 4
/-- The address of the root on exit. -/
@[expose] def rRoot : Fin 29 := 6
end OfListReg

open OfListReg

/-- Build a rope from the input block, allocating its records in postorder. -/
def ofListCode : Code .standard 29 :=
  let one := userReg one
  let two := userReg two
  let zero := userReg zero
  let remn := userReg remn
  let chunk := userReg chunk
  let count := userReg count
  let tmp := userReg tmp
  let freep := userReg freep
  let node := userReg Bulk.node
  ram[ one ← #1; two ← #2; zero ← #0;
    if remn = zero then [
      node ← freep; *freep ← zero; freep ← freep + one;
      *freep ← zero; freep ← freep + one ] else [
      tmp ← remn - one; count ← tmp / chunk; count ← count + one;
      ⟪body.compile saved stack⟫ ] ]
/-- Build the rope for chunks of at most `B` words in the input block. For `k` chunks,
the clock is at most `7 * xs.length + 113 * k + 17`. The stack needs three words for each
suspended call and reaches depth at most `⌈log₂ k⌉`. -/
theorem ofListCode_spec {w I A T B : ℕ} {xs : List ℕ} {x : Data 29} (hB : 0 < B)
    (hIA : I + xs.length ≤ A) (hAT : A + xs.length + 7 * (xs.toChunks B).length + 2 ≤ T)
    (hfit : Fits w (T + 3 * Nat.clog 2 (xs.toChunks B).length))
    (hin : ∀ q (h : q < xs.length), x.mem (I + q) = xs[q])
    (hI : x.regs rIn = I) (hn : x.regs rN = xs.length) (hb : x.regs rB = B)
    (hF : x.regs rF = A) (hT : x.regs rTasks = T) :
    ∃ y, ExecWithin w ofListCode x y (7 * xs.length + 113 * (xs.toChunks B).length + 17) ∧
      y.regs rF ≤ A + xs.length + 7 * (xs.toChunks B).length + 2 ∧
      Encodes (y.regs rF) y.mem (y.regs rRoot) (ofList B xs) ∧
      ∀ b, b < A ∨ y.regs rF ≤ b ∧ b < T ∨ T + 3 * Nat.clog 2 (xs.toChunks B).length ≤ b →
        y.mem b = x.mem b := by
  have run (hne : xs ≠ []) (q : Data 29) (hq : q.mem = x.mem)
      (hi : q.regs (userReg src) = I) (hn : q.regs (userReg remn) = xs.length)
      (hb : q.regs (userReg chunk) = B)
      (hf : q.regs (userReg freep) = A) (hs : q.regs (userReg stack) = T)
      (h1 : q.regs (userReg one) = 1)
      (h2 : q.regs (userReg two) = 2) (hk : q.regs (userReg count) = (xs.toChunks B).length) :
      ∃ y, ExecWithin w (body.compile saved stack) q y
        (7 * xs.length + 113 * (xs.toChunks B).length + 8) ∧
        y.regs rF ≤ A + xs.length + 7 * (xs.toChunks B).length + 2 ∧
        Encodes (y.regs rF) y.mem (y.regs rRoot) (ofList B xs) ∧
        ∀ b, b < A ∨ y.regs rF ≤ b ∧ b < T ∨ T + 3 * Nat.clog 2 (xs.toChunks B).length ≤ b →
          y.mem b = x.mem b := by
    obtain ⟨z, t, d, eval, ht, hd, front, tree, frame⟩ :=
      sourceRoot (w := w) (q.comap userReg) hB hne hIA hAT (by fits)
        (fun i hi => (congrFun hq (I + i)).trans (hin i hi)) hi hn hb hf h1 h2 hk
    have hpos : 0 < (xs.toChunks B).length := by
      rw [length_toChunks hB]
      have hlen := List.length_pos_iff.2 hne
      exact Nat.div_pos (by lia) hB
    have hw : Fits w 3 := by fits
    have hbase : q.regs (userReg stack) = T := hs
    have hr : Fits w (q.regs (userReg stack) + d * 3) := by
      rw [hbase]
      fits [hd]
    rw [← hbase] at eval
    obtain ⟨y, hy, ready⟩ := eval.execWithin stack hw (show Fits w body.blocks.length from hw) hr
    have low := ready.mem
    have high := ready.high
    rw [hbase] at low high
    have yf : y.regs rF = z.regs freep := ready.regs freep
    have yn : y.regs rRoot = z.regs Bulk.node := ready.regs Bulk.node
    refine ⟨y, hy.mono (by lia), by lia, ?_, fun b h => ?_⟩
    · rw [yf, yn]
      exact tree.congr fun a ha => (low a (by lia)).symm
    · by_cases hb : b < T
      · exact (low b hb).trans ((frame b (by lia)).trans (congrFun hq b))
      · exact (high b (by lia)).trans (congrFun hq b)
  change x.regs (userReg src) = I at hI
  change x.regs (userReg remn) = xs.length at hn
  change x.regs (userReg chunk) = B at hb
  change x.regs (userReg freep) = A at hF
  change x.regs (userReg stack) = T at hT
  change ∃ y, ExecWithin _ _ _ y _ ∧ y.regs (userReg freep) ≤ _ ∧
    Encodes (y.regs (userReg freep)) y.mem (y.regs (userReg Bulk.node)) _ ∧
    ∀ b, b < A ∨ y.regs (userReg freep) ≤ b ∧ b < T ∨ _ ≤ b → _
  rcases eq_or_ne xs [] with rfl | hne
  · have hc : ([] : List ℕ).toChunks B = [] := List.eq_nil_of_length_eq_zero (by
      rw [length_toChunks hB, List.length_nil]
      exact Nat.div_eq_of_lt (by lia))
    simp only [hc, List.length_nil] at hAT hn ⊢
    wram_exec * [ofListCode, hn, hF]
    refine ⟨?_, ?_, fun b hb => ?_⟩
    · wram_simp
      lia
    · simp only [ofList, Nat.max_eq_right hB, hc, List.balancedFold_nil]
      wram_simp
      exact ⟨le_rfl, by simp, by simp⟩
    · change b < A ∨ A + 1 + 1 ≤ b ∧ b < T ∨ T + 3 * Nat.clog 2 0 ≤ b at hb
      rw [Nat.clog_zero_right] at hb
      have h0 : b ≠ A := by lia
      have h1 : b ≠ A + 1 := by lia
      wram_simp [h0, h1]
  · have hpos := List.length_pos_iff.2 hne
    have hk : xs.length.pred / B + 1 = (xs.toChunks B).length := by
      rw [length_toChunks hB, Nat.pred_eq_sub_one,
        show xs.length + B - 1 = xs.length - 1 + B by lia, Nat.add_div_right _ hB]
    wram_exec * [ofListCode, hn, hb, hpos.ne']
    wram_call (run hne _ rfl (by wram_simp [hI]) (by wram_simp [hn]) (by wram_simp [hb])
      (by wram_simp [hF]) (by wram_simp [hT]) (by wram_simp) (by wram_simp)
      (by
        wram_simp [hn, hb]
        exact hk)) with y ⟨hf, he, hm⟩
    exact ⟨by lia, hf, he, hm⟩

/-- For an input of length `n`, construction takes at most `120 * n + 17` instructions,
allocates at most `8 * n + 2` words, and uses at most `3 * ⌈log₂ n⌉` stack words. -/
theorem ofListCode_linear_spec {w I A T B : ℕ} {xs : List ℕ} {x : Data 29} (hB : 0 < B)
    (hIA : I + xs.length ≤ A) (hAT : A + 8 * xs.length + 2 ≤ T)
    (hfit : Fits w (T + 3 * Nat.clog 2 xs.length))
    (hin : ∀ q (h : q < xs.length), x.mem (I + q) = xs[q])
    (hI : x.regs rIn = I) (hn : x.regs rN = xs.length) (hb : x.regs rB = B)
    (hF : x.regs rF = A) (hT : x.regs rTasks = T) :
    ∃ y, ExecWithin w ofListCode x y (120 * xs.length + 17) ∧
      y.regs rF ≤ A + 8 * xs.length + 2 ∧
      Encodes (y.regs rF) y.mem (y.regs rRoot) (ofList B xs) ∧
      ∀ b, b < A ∨ y.regs rF ≤ b ∧ b < T ∨ T + 3 * Nat.clog 2 xs.length ≤ b →
        y.mem b = x.mem b := by
  have hk := length_toChunks_le hB xs
  have hc := Nat.clog_mono_right 2 hk
  obtain ⟨y, hy, hf, he, hm⟩ :=
    ofListCode_spec (w := w) hB hIA (by lia) (by fits [hc]) hin hI hn hb hF hT
  exact ⟨y, hy.mono (by lia), by lia, he, fun b h => hm b (by lia)⟩

end Cslib.DataStructure.Rope.WordRAM
