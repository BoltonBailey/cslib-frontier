/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ConstraintTightening.Memory
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.WramOmega

/-!
# The steps of the constraint-tightening program

What the parts of the program do to the abstract state, and what they cost: comparing with the
vertices on the list (`compare_triple`), passing distances on (`pass_triple`), a visit
(`visit_triple`) and a round (`round_triple`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.ConstraintTightening
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe encode_ne_one)
open EntryRemoval (HT rd wr cl foldLoop Bd Room cle cadd cadd_eq cle_eq fit_add)
open Cslib.ForMathlib.Nat (pairSwap_lt_two_mul)

variable {n m : ℕ}

/-! ### What the steps do -/

/-- Lowers the entry of an arc to `v`. -/
def St.low (σ : St n m) (j : Fin (2 * m)) (v : WithTop ℤ) : St n m :=
  { σ with weight := Function.update σ.weight j (σ.weight j ⊓ v) }

/-- `1` if lowering the entry to `v` changes it, and `ch` otherwise. -/
def St.changed (σ : St n m) (j : Fin (2 * m)) (v : WithTop ℤ) (ch : ℕ) : ℕ :=
  if σ.weight j ≤ v then ch else 1

/-- Takes the first arc off the list of `v` and lowers both entries for it. -/
def St.compare (g : Arrays n m) (c : WithTop ℤ) (v : Fin n) (p : St n m × ℕ) : St n m × ℕ :=
  match p.1.lst v with
  | [] => p
  | j :: L =>
    let σ : St n m := { p.1 with lst := Function.update p.1.lst v L }
    let x := σ.toA (g.tail j) + c + σ.fromB v
    let y := σ.toA v + c + σ.fromB (g.tail j)
    ((σ.low j x).low (back j) y, (σ.low j x).changed (back j) y (σ.changed j x p.2))

/-- Passes the distances `x` and `y` on along the arc `j`, unless its head is marked. -/
def St.pass (g : Arrays n m) (x y : WithTop ℤ) (p : St n m × ℕ) (j : Fin (2 * m)) : St n m × ℕ :=
  let σ := p.1
  let u := g.head j
  if σ.mark u then p else
    ({ σ with
        toA := Function.update σ.toA u (σ.toA u ⊓ (σ.weight (back j) + x))
        fromB := Function.update σ.fromB u (σ.fromB u ⊓ (y + σ.weight j))
        lst := Function.update σ.lst u (j :: σ.lst u)
        cnt := Function.update σ.cnt u (σ.cnt u + 1)
        stk := Function.update σ.stk (σ.cnt u + 1) (j :: σ.stk (σ.cnt u + 1)) },
      max p.2 (σ.cnt u + 1))

/-- The state after `v` was compared with the vertices on its list. -/
def St.compared (g : Arrays n m) (c : WithTop ℤ) (v : Fin n) (ch : ℕ) (σ : St n m) : St n m × ℕ :=
  (St.compare g c v)^[σ.cnt v] ({ σ with mark := Function.update σ.mark v true }, ch)

/-- A visit. -/
def St.visit (g : Arrays n m) (c : WithTop ℤ) (v : Fin n) (ch : ℕ) (p : St n m × ℕ) :
    St n m × ℕ :=
  let q := p.1.compared g c v ch
  if q.2 = 1 then (g.out v).foldl (St.pass g (p.1.toA v) (p.1.fromB v)) (q.1, p.2) else (q.1, p.2)

/-- A round. -/
def St.round (g : Arrays n m) (c : WithTop ℤ) (p : St n m × ℕ) : St n m × ℕ :=
  match p.1.stk p.2 with
  | [] => (p.1, p.2 - 1)
  | j :: L =>
    let σ : St n m := { p.1 with stk := Function.update p.1.stk p.2 L }
    if σ.mark (g.head j) then (σ, p.2) else St.visit g c (g.head j) 0 (σ, p.2)

/-! ### Correctness and cost -/

private theorem swapTop_swapTop (x : ℕ) : swapTop (swapTop x) = x := by
  unfold swapTop
  grind

private theorem swapTop_le (x : ℕ) : swapTop x ≤ x + 1 := by
  unfold swapTop
  split_ifs <;> omega

variable {w M : ℕ} {g : Arrays n m} {σ : St n m} {s : Memory.State}

private theorem Holds.add3 (h : Holds w g σ s) {x c y : WithTop ℤ} (hw : Room w M) (hx : Bd M x)
    (hc : Bd M c) (hxc : Bd M (x + c)) (hy : Bd M y) :
    HT w s (add3P (Lay.scratch ⟨n, m⟩) (encodeDist x) (encodeDist c) (encodeDist y)) 2
      fun r t => r = encodeDist (x + c + y) ∧ Holds w g σ t := by
  have hlt : Lay.scratch ⟨n, m⟩ < s.frontier := h.lt
  unfold add3P
  simp only [EntryRemoval.addP_eq, bind_assoc, pure_bind, cadd_eq]
  exact wr hlt (hw.add hx hc) <| wr hlt (hw.add hxc hy)
    (.pure ⟨rfl, (h.setScratch (hw.add hx hc)).setScratch (hw.add hxc hy)⟩)

private theorem lower_triple (h : Holds w g σ s) {x c y : WithTop ℤ} (hw : Room w M) (hx : Bd M x)
    (hc : Bd M c) (hxc : Bd M (x + c)) (hy : Bd M y) (j : Fin (2 * m)) (ch : ℕ) :
    HT w s (lower (⟨n, m⟩, encodeDist c, j, encodeDist x, encodeDist y, ch)) 4
      fun r t => r = σ.changed j (x + c + y) ch ∧ Holds w g (σ.low j (x + c + y)) t := by
  have hj := j.isLt
  unfold lower
  refine rd h.lt (h.weight j) ?_
  refine cl (h.add3 hw hx hc hxc hy) fun _ t ⟨hr, ht⟩ => ?_
  subst hr
  simp only [EntryRemoval.leP, pure_bind, cle_eq, St.changed, St.low]
  split_ifs with hle
  · refine .pure ⟨rfl, ?_⟩
    rw [inf_eq_left.mpr hle, Function.update_eq_self]
    exact ht
  · have hv := fit_add (hw.add hxc hy)
    refine wr ht.lt hv (.pure ⟨rfl, ?_⟩)
    rw [inf_eq_right.mpr (le_of_not_ge hle)]
    exact ht.setWeight j hv

/-- The bounds under which all numbers of a comparison fit. -/
structure Small (M : ℕ) (c : WithTop ℤ) (σ : St n m) : Prop where
  bound : Bd M c
  toA v : Bd M (σ.toA v)
  fromB v : Bd M (σ.fromB v)
  sum v : Bd M (σ.toA v + c)

private theorem compare_triple (h : Holds w g σ s) {c : WithTop ℤ} (hw : Room w M)
    (hS : Small M c σ) (v : Fin n) (i ch : ℕ) :
    HT w s (compareStep (((⟨n, m⟩, encodeDist c, v, encodeDist (σ.toA v), encodeDist (σ.fromB v)),
      i), ch)) 14 fun r t => r = (St.compare g c v (σ, ch)).2 ∧
        Holds w g (St.compare g c v (σ, ch)).1 t := by
  have hv := v.isLt
  have hL := h.lst v
  unfold compareStep St.compare
  refine rd h.lt rfl ?_
  dsimp only
  generalize hl : σ.lst v = L at hL
  cases L with
  | nil =>
    rw [ite_eq_left (show s.mem _ = 0 from hL)]
    exact .pure ⟨rfl, h⟩
  | cons j L =>
    obtain ⟨he, hL⟩ := hL
    have hj := j.isLt
    rw [ite_eq_right (by omega), he, Nat.add_sub_cancel]
    have h₁ := h.setLst v (h.fit _) hL
    have hu := (g.tail j).isLt
    refine rd h.lt rfl <| wr h.lt (h.fit _) <|
      rd h₁.lt (h₁.tail j) <| rd h₁.lt (h₁.toA _) <|
      rd h₁.lt (h₁.fromB _) ?_
    simp only [swapTopP, revP, pure_bind, swapTop_swapTop]
    refine cl (lower_triple h₁ hw (hS.toA _) hS.bound (hS.sum _) (hS.fromB _) j ch)
      fun _ t ⟨hr, ht⟩ => ?_
    subst hr
    exact (lower_triple ht hw (hS.toA _) hS.bound (hS.sum _) (hS.fromB _) (back j) _).mono
      (by omega) fun _ _ h => h

/-- What passing distances on along `j` needs: the arc is on no list and no stack, and the numbers
fit. -/
structure PassOk (M : ℕ) (g : Arrays n m) (x y : WithTop ℤ) (σ : St n m) (j : Fin (2 * m)) :
    Prop where
  lst u : j ∉ σ.lst u
  stk k : j ∉ σ.stk k
  cnt : σ.cnt (g.head j) < n
  left : Bd M (σ.weight (back j))
  right : Bd M (σ.weight j)
  toA : Bd M x
  fromB : Bd M y

private theorem relax_triple (h : Holds w g σ s) (hw : Room w M) {d x y : WithTop ℤ}
    (hd : Fits w (swapTop (encodeDist d))) (hx : Bd M x) (hy : Bd M y) :
    HT w s (relaxP (Lay.scratch ⟨n, m⟩, swapTop (encodeDist d), encodeDist x, encodeDist y)) 1
      fun r t => r = swapTop (encodeDist (d ⊓ (x + y))) ∧ Fits w r ∧ Holds w g σ t := by
  rw [relaxP_eq]
  have hxy := hw.add hx hy
  refine wr h.lt hxy (.pure ?_)
  rw [swapTop_swapTop, cadd_eq]
  simp only [cle_eq]
  split_ifs with hle
  · rw [inf_eq_left.mpr hle]
    exact ⟨rfl, hd, h.setScratch hxy⟩
  · rw [inf_eq_right.mpr (le_of_not_ge hle)]
    have := (hx.add hy).encode_le
    exact ⟨rfl, hw.fits.of_le ((swapTop_le _).trans (by omega)), h.setScratch hxy⟩

private theorem link_triple (h : Holds w g σ s) (j : Fin (2 * m)) (u : Fin n) (top : ℕ)
    (hl : ∀ u, j ∉ σ.lst u) (hs : ∀ k, j ∉ σ.stk k) (hc : σ.cnt u < n) :
    HT w s (link (⟨n, m⟩, j, u, top)) 8 fun r t => r = max top (σ.cnt u + 1) ∧
      Holds w g { σ with
        lst := Function.update σ.lst u (j :: σ.lst u)
        cnt := Function.update σ.cnt u (σ.cnt u + 1)
        stk := Function.update σ.stk (σ.cnt u + 1) (j :: σ.stk (σ.cnt u + 1)) } t := by
  have hj := j.isLt
  have hu := u.isLt
  have hfj : Fits w (j + 1) := h.fits_le
  have hfk : Fits w (σ.cnt u + 1) := h.fits_le
  unfold link
  have h₁ := h.setLstNext j (h.fit (Lay.lst ⟨n, m⟩ + u)) hl
  have hb := h₁.lst u
  dsimp only at hb
  rw [Function.update_of_ne (by wram_omega)] at hb
  have h₂ := h₁.setLst u (L := j :: σ.lst u) hfj ⟨rfl, by simpa using hb⟩
  have h₃ := h₂.setCnt u hfk
  let k : Fin (n + 1) := ⟨σ.cnt u + 1, by omega⟩
  have h₄ := h₃.setStkNext j (h₃.fit (Lay.stk ⟨n, m⟩ + k)) hs
  have hk : (k : ℕ) = σ.cnt u + 1 := rfl
  have hb := h₄.stk k
  dsimp only at hb
  rw [Function.update_of_ne
    (show Lay.stk ⟨n, m⟩ + (k : ℕ) ≠ Lay.stkNext ⟨n, m⟩ + j by wram_omega)] at hb
  have h₅ := h₄.setStk k (L := j :: σ.stk k) hfj ⟨rfl, by simpa using hb⟩
  refine rd h.lt rfl <| wr h.lt (h.fit _) <|
    wr h.lt hfj <| rd h.lt (h₂.cnt u) <|
    wr h.lt hfk <| rd h.lt rfl <|
    wr h.lt (h₃.fit _) <| wr h.lt hfj ?_
  dsimp only
  split_ifs with ht
  · exact .pure ⟨(max_eq_right ht.le).symm, h₅⟩
  · exact .pure ⟨(max_eq_left (Nat.le_of_not_lt ht)).symm, h₅⟩

private theorem pass_triple (h : Holds w g σ s) {x y : WithTop ℤ} (hw : Room w M) (v : Fin n)
    (i top : ℕ) (hi : i < (g.out v).length)
    (hP : σ.mark (g.head (g.out v)[i]) = false → PassOk M g x y σ (g.out v)[i]) :
    HT w s (passStep (((⟨n, m⟩, g.start v, encodeDist x, encodeDist y), i), top)) 19
      fun r t => r = (St.pass g x y (σ, top) (g.out v)[i]).2 ∧
        Holds w g (St.pass g x y (σ, top) (g.out v)[i]).1 t := by
  have hlt := h.out_lt v i hi
  have hout := h.out v i hi
  generalize (g.out v)[i] = j at hP hout ⊢
  have hj := j.isLt
  have hb := pairSwap_lt_two_mul j.isLt
  have hu := (g.head j).isLt
  unfold passStep St.pass
  refine rd h.lt hout ?_
  simp only [revP, pure_bind]
  refine rd (v := (g.head j : ℕ)) h.lt (h.tail (back j)) ?_
  refine rd h.lt (h.mark _) ?_
  cases hm : σ.mark (g.head j) with
  | true => exact .pure ⟨rfl, h⟩
  | false =>
    obtain ⟨hl, hs, hc, hleft, hright, hx, hy⟩ := hP hm
    rw [ite_eq_right (by simp)]
    refine rd h.lt (h.weight (back j)) <| rd h.lt (h.toA _) ?_
    refine cl (relax_triple h hw (h.toA (g.head j) ▸ h.fit _) hleft hx) fun _ t ⟨hr, hf, ht⟩ => ?_
    subst hr
    refine wr ht.lt hf ?_
    have h₁ := ht.setToA (g.head j) hf
    refine rd h₁.lt (h₁.weight j) <|
      rd h₁.lt (h₁.fromB _) ?_
    refine cl (relax_triple h₁ hw (h₁.fromB (g.head j) ▸ h₁.fit _) hy hright)
      fun _ t ⟨hr, hf, ht⟩ => ?_
    subst hr
    refine wr ht.lt hf ?_
    exact (link_triple (ht.setFromB (g.head j) hf) j _ top hl hs hc).mono (by omega)
      fun _ _ h => h

/-! ### What the comparisons leave alone -/

section Compare

variable (g) (c : WithTop ℤ) (v : Fin n) (p : St n m × ℕ) (k : ℕ)

@[simp] theorem compare_mark : (St.compare g c v p).1.mark = p.1.mark := by
  unfold St.compare
  split <;> rfl

@[simp] theorem compare_cnt : (St.compare g c v p).1.cnt = p.1.cnt := by
  unfold St.compare
  split <;> rfl

@[simp] theorem compare_toA : (St.compare g c v p).1.toA = p.1.toA := by
  unfold St.compare
  split <;> rfl

@[simp] theorem compare_fromB : (St.compare g c v p).1.fromB = p.1.fromB := by
  unfold St.compare
  split <;> rfl

@[simp] theorem compare_stk : (St.compare g c v p).1.stk = p.1.stk := by
  unfold St.compare
  split <;> rfl

@[simp] theorem iter_mark : ((St.compare g c v)^[k] p).1.mark = p.1.mark := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', compare_mark, ih]

@[simp] theorem iter_cnt : ((St.compare g c v)^[k] p).1.cnt = p.1.cnt := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', compare_cnt, ih]

@[simp] theorem iter_toA : ((St.compare g c v)^[k] p).1.toA = p.1.toA := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', compare_toA, ih]

@[simp] theorem iter_fromB : ((St.compare g c v)^[k] p).1.fromB = p.1.fromB := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', compare_fromB, ih]

@[simp] theorem iter_stk : ((St.compare g c v)^[k] p).1.stk = p.1.stk := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', compare_stk, ih]

end Compare

/-- Passing on along another arc, with another head, keeps the condition. -/
theorem PassOk.pass {x y : WithTop ℤ} {i j : Fin (2 * m)} {top : ℕ} (h : PassOk M g x y σ j)
    (hij : j ≠ i) (hh : g.head j ≠ g.head i) :
    PassOk M g x y (St.pass g x y (σ, top) i).1 j := by
  unfold St.pass
  dsimp only
  split_ifs
  · exact h
  refine ⟨fun u => ?_, fun k => ?_, ?_, h.left, h.right, h.toA, h.fromB⟩
  · by_cases hu : u = g.head i
    · subst hu
      simp [hij, h.lst]
    · simpa [hu] using h.lst u
  · by_cases hk : k = σ.cnt (g.head i) + 1
    · subst hk
      simp [hij, h.stk]
    · simpa [hk] using h.stk k
  · simpa [hh] using h.cnt

@[simp] private theorem pass_mark (x y : WithTop ℤ) (p : St n m × ℕ) (j : Fin (2 * m)) :
    (St.pass g x y p j).1.mark = p.1.mark := by
  unfold St.pass
  dsimp only
  split_ifs <;> rfl

/-- The heads of the arcs from a vertex differ. -/
def Arrays.Simple (g : Arrays n m) (v : Fin n) : Prop := ((g.out v).map g.head).Nodup

private theorem passes_triple {x y : WithTop ℤ} (hw : Room w M) (v : Fin n) (hg : g.Simple v)
    (top : ℕ) (h : Holds w g σ s)
    (hP : ∀ j ∈ g.out v, σ.mark (g.head j) = false → PassOk M g x y σ j) :
    HT w s (forRangeFoldProg passStep (⟨n, m⟩, g.start v, encodeDist x, encodeDist y)
        (g.out v).length top) (19 * (g.out v).length)
      fun r t => r = ((g.out v).foldl (St.pass g x y) (σ, top)).2 ∧
        Holds w g ((g.out v).foldl (St.pass g x y) (σ, top)).1 t := by
  let S (i : ℕ) := ((g.out v).take i).foldl (St.pass g x y) (σ, top)
  have hS (i : ℕ) (hi : i < (g.out v).length) :
      S (i + 1) = St.pass g x y (S i) (g.out v)[i] := by
    simp only [S, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hmark (i : ℕ) (hi : i ≤ (g.out v).length) : (S i).1.mark = σ.mark := by
    induction i with
    | zero => rfl
    | succ i ih => rw [hS i hi, pass_mark, ih (by omega)]
  have hok (i : ℕ) (hi : i ≤ (g.out v).length) : ∀ k (hk : k < (g.out v).length), i ≤ k →
      σ.mark (g.head (g.out v)[k]) = false → PassOk M g x y (S i).1 (g.out v)[k] := by
    induction i with
    | zero => exact fun k hk _ hm => hP _ (List.getElem_mem hk) hm
    | succ i ih =>
      intro k hk hik hm
      have hne : g.head (g.out v)[k] ≠ g.head (g.out v)[i] := fun e => by
        have := (List.Nodup.getElem_inj_iff hg (i := k) (j := i)
          (hi := by simpa) (hj := by simp; omega)).mp
          (by simpa using e)
        omega
      rw [hS i hi]
      exact (ih (by omega) k hk (by omega) hm).pass (fun e => hne (congrArg _ e)) hne
  refine foldLoop (fun i r t => r = (S i).2 ∧ Holds w g (S i).1 t) ⟨rfl, h⟩ ?_ ?_
  · rintro z b t ⟨rfl, ht⟩
    rw [hS z z.isLt]
    exact pass_triple ht hw v z _ z.isLt fun hm =>
      hok z z.isLt.le z z.isLt le_rfl (by rwa [hmark z z.isLt.le] at hm)
  · rintro b t ⟨rfl, ht⟩
    have e : S (g.out v).length = (g.out v).foldl (St.pass g x y) (σ, top) := by simp [S]
    exact ⟨congrArg _ e, e ▸ ht⟩

/-- The cost of a visit, given whether it is a full one. -/
def visitCost (g : Arrays n m) (v : Fin n) (σ : St n m) (full : Prop) [Decidable full] : ℕ :=
  6 + 14 * σ.cnt v + if full then 19 * (g.out v).length else 0

/-- The conditions of a visit. -/
structure VisitOk (M : ℕ) (g : Arrays n m) (c : WithTop ℤ) (v : Fin n) (ch : ℕ) (σ : St n m) :
    Prop where
  small : Small M c σ
  simple : g.Simple v
  pass : (σ.compared g c v ch).2 = 1 → ∀ j ∈ g.out v,
    (σ.compared g c v ch).1.mark (g.head j) = false →
      PassOk M g (σ.toA v) (σ.fromB v) (σ.compared g c v ch).1 j

theorem visit_triple (h : Holds w g σ s) {c : WithTop ℤ} (hw : Room w M) (v : Fin n) (ch top : ℕ)
    (hV : VisitOk M g c v ch σ) :
    HT w s (visitP (⟨n, m⟩, encodeDist c, v, ch, top))
      (visitCost g v σ ((σ.compared g c v ch).2 = 1))
      fun r t => r = (St.visit g c v ch (σ, top)).2 ∧
        Holds w g (St.visit g c v ch (σ, top)).1 t := by
  have hv := v.isLt
  have h₁ := h.setMark v (v := true) (hw.fits.of_le (by simp))
  unfold visitP visitCost
  refine wr h.lt (hw.fits.of_le (by omega)) <|
    rd h.lt (h₁.cnt v) <| rd h.lt (h₁.toA v) <|
    rd h.lt (h₁.fromB v) ?_
  simp only [swapTopP, pure_bind, swapTop_swapTop]
  let σ₁ : St n m := { σ with mark := Function.update σ.mark v true }
  have hloop : HT w ⟨Function.update s.mem (Lay.mark ⟨n, m⟩ + v) 1, s.frontier⟩
      (forRangeFoldProg compareStep (⟨n, m⟩, encodeDist c, v, encodeDist (σ.toA v),
        encodeDist (σ.fromB v)) (σ.cnt v) ch) (14 * σ.cnt v)
      fun r t => r = (σ.compared g c v ch).2 ∧ Holds w g (σ.compared g c v ch).1 t := by
    refine foldLoop (fun i r t => r = ((St.compare g c v)^[i] (σ₁, ch)).2 ∧
      Holds w g ((St.compare g c v)^[i] (σ₁, ch)).1 t) ⟨rfl, h₁⟩ ?_ fun _ _ h => h
    rintro z b t ⟨rfl, ht⟩
    rw [Function.iterate_succ_apply']
    have hS : Small M c ((St.compare g c v)^[(z : ℕ)] (σ₁, ch)).1 :=
      ⟨hV.small.bound, by simpa [σ₁] using hV.small.toA, by simpa [σ₁] using hV.small.fromB,
        by simpa [σ₁] using hV.small.sum⟩
    have := compare_triple ht hw hS v z ((St.compare g c v)^[(z : ℕ)] (σ₁, ch)).2
    simpa [σ₁] using this
  refine cl hloop fun _ t ⟨hr, ht⟩ => ?_
  subst hr
  unfold St.visit
  dsimp only
  split_ifs with hfull
  · refine rd ht.lt (ht.start v) <|
      rd ht.lt (ht.stop v) ?_
    split_ifs with hlt
    · rw [Nat.add_sub_cancel_left]
      exact (passes_triple hw v hV.simple top ht (hV.pass hfull)).mono (by omega) fun _ _ h => h
    · have : g.out v = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [this]
      exact .pure ⟨rfl, ht⟩
  · exact .pure ⟨rfl, ht⟩

/-- The state after the first arc of the stack `k` was taken off. -/
def St.pop (σ : St n m) (k : ℕ) : St n m :=
  { σ with stk := Function.update σ.stk k (σ.stk k).tail }

/-- The cost of a round. -/
def roundCost (g : Arrays n m) (c : WithTop ℤ) (p : St n m × ℕ) : ℕ :=
  match p.1.stk p.2 with
  | [] => 1
  | j :: _ => 5 + if p.1.mark (g.head j) then 0 else
      visitCost g (g.head j) p.1 (((p.1.pop p.2).compared g c (g.head j) 0).2 = 1)

private theorem round_triple (h : Holds w g σ s) {c : WithTop ℤ} (hw : Room w M) {top : ℕ}
    (ht : top ≤ n)
    (hV : ∀ j ∈ (σ.stk top).head?, σ.mark (g.head j) = false →
      VisitOk M g c (g.head j) 0 (σ.pop top)) :
    HT w s (roundP ((⟨n, m⟩, encodeDist c), top)) (roundCost g c (σ, top))
      fun r t => r = (St.round g c (σ, top)).2 ∧ Holds w g (St.round g c (σ, top)).1 t := by
  let k : Fin (n + 1) := ⟨top, by omega⟩
  have hk : (k : ℕ) = top := rfl
  have hL := h.stk k
  unfold roundP roundCost St.round
  dsimp only at hL ⊢
  rw [hk] at hL
  unfold St.pop at hV ⊢
  generalize hl : σ.stk top = L at hL hV ⊢
  cases L with
  | nil =>
    dsimp only
    refine rd h.lt (show _ = 0 from hL) ?_
    exact .pure ⟨rfl, h⟩
  | cons j L =>
    obtain ⟨he, hL⟩ := hL
    have hj := j.isLt
    have hb := pairSwap_lt_two_mul j.isLt
    have hu := (g.head j).isLt
    dsimp only
    refine rd h.lt he ?_
    rw [ite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel]
    have h₁ := h.setStk k (h.fit _) hL
    refine rd h.lt rfl <| wr h.lt (h.fit _) ?_
    simp only [revP, pure_bind]
    refine rd (v := (g.head j : ℕ)) h.lt (h₁.tail (back j)) <|
      rd h.lt (h₁.mark _) ?_
    dsimp only
    cases hm : σ.mark (g.head j) with
    | true => exact .pure ⟨rfl, h₁⟩
    | false =>
      rw [ite_eq_right (by simp)]
      exact (visit_triple h₁ hw _ 0 top (hV j rfl hm)).mono
        (by
          simp only [Bool.false_eq_true, ite_false]
          exact (by omega : ∀ x, x ≤ 5 + x - 1 - 1 - 1 - 1 - 1) _)
        fun _ _ h => h

/-! ### The loop -/

/-- At most `N` rounds. -/
def St.run (g : Arrays n m) (c : WithTop ℤ) : ℕ → St n m × ℕ → St n m × ℕ
  | 0, p => p
  | N + 1, p => if 1 < p.2 then St.run g c N (St.round g c p) else p

/-- The cost of at most `N` rounds. -/
def runCost (g : Arrays n m) (c : WithTop ℤ) : ℕ → St n m × ℕ → ℕ
  | 0, _ => 0
  | N + 1, p => if 1 < p.2 then roundCost g c p + runCost g c N (St.round g c p) else 0

/-- What a round needs. -/
def RoundOk (M : ℕ) (g : Arrays n m) (c : WithTop ℤ) (p : St n m × ℕ) : Prop :=
  p.2 ≤ n ∧ ∀ j ∈ (p.1.stk p.2).head?, p.1.mark (g.head j) = false →
    VisitOk M g c (g.head j) 0 (p.1.pop p.2)

theorem run_triple {c : WithTop ℤ} (hw : Room w M) (I : St n m × ℕ → Prop)
    (hI : ∀ p, I p → 1 < p.2 → RoundOk M g c p ∧ I (St.round g c p)) :
    ∀ (N : ℕ) (p : St n m × ℕ) (s : Memory.State), I p → Holds w g p.1 s →
      (St.run g c N p).2 ≤ 1 →
      whileSafe (fun _ top => 1 < top) roundP (fun w q _ => Fits w 4 ∧ 1 ≤ q.2) w
        ((⟨n, m⟩ : Lay), encodeDist c) N p.2 s ∧
      HT w s (boundedWhile (fun _ top => 1 < top) roundP ((⟨n, m⟩ : Lay), encodeDist c) N p.2)
        (runCost g c N p) fun _ t => Holds w g (St.run g c N p).1 t
  | 0, p, s, _, h, hN => ⟨not_lt.mpr hN, .pure h⟩
  | N + 1, p, s, hp, h, hN => by
    unfold boundedWhile whileSafe
    unfold St.run at hN ⊢
    unfold runCost
    split_ifs at hN ⊢ with hlt
    · obtain ⟨hok, hp'⟩ := hI p hp hlt
      have hr := round_triple h hw hok.1 hok.2
      obtain ⟨-, -, -, hres, hs'⟩ := framedTriple_iff_realization.mp hr
      obtain ⟨hs, ht⟩ := run_triple hw I hI N _ _ hp' hs' hN
      refine ⟨⟨⟨hw.fits.of_le (by omega), hlt.le⟩, hres ▸ hs⟩, ?_⟩
      refine Memory.FramedTriple.seq hr subset_rfl ?_
      rw [hres]
      exact ht
    · exact ⟨trivial, .pure h⟩

end Cslib.Algorithms.WordRAM.ConstraintTightening
