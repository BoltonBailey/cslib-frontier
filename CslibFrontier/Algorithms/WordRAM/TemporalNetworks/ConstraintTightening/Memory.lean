/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ConstraintTightening.Program
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Rows
import CslibFrontier.Tactic.WramOmega

/-!
# The memory of the constraint-tightening program

`Holds w g σ s` says that the memory `s` represents the graph `g` and the entries, distances, lists
and stacks in `σ`. There is one lemma for each kind of write.
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.ConstraintTightening
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)
open EntryRemoval (HT rd cl foldLoop Bd Room cadd_eq cle_eq fit_add)
open Cslib.ForMathlib.Nat

variable {n m : ℕ}

/-- The arc in the other direction. -/
def back (j : Fin (2 * m)) : Fin (2 * m) := ⟨pairSwap j, pairSwap_lt_two_mul j.isLt⟩

@[simp] theorem back_back (j : Fin (2 * m)) : back (back j) = j := Fin.ext (pairSwap_pairSwap _)

theorem back_ne (j : Fin (2 * m)) : back j ≠ j := fun h => pairSwap_ne _ (congrArg Fin.val h)

/-- A graph as arrays: the tails of the arcs, the arcs from every vertex, and where these start in
the array of all arcs. -/
structure Arrays (n m : ℕ) where
  /-- The tail of an arc. -/
  tail : Fin (2 * m) → Fin n
  /-- The arcs from a vertex. -/
  out : Fin n → List (Fin (2 * m))
  /-- The position of the first arc from a vertex. -/
  start : Fin n → ℕ

/-- The head of an arc. -/
def Arrays.head (g : Arrays n m) (j : Fin (2 * m)) : Fin n := g.tail (back j)

/-- What the memory represents while the program runs, besides the graph. -/
structure St (n m : ℕ) where
  /-- The entries of the arcs. -/
  weight : Fin (2 * m) → WithTop ℤ
  /-- Whether a vertex was visited. -/
  mark : Fin n → Bool
  /-- The number of arcs that were put on the list of a vertex. -/
  cnt : Fin n → ℕ
  /-- The distance from a vertex to `a`. -/
  toA : Fin n → WithTop ℤ
  /-- The distance from `b` to a vertex. -/
  fromB : Fin n → WithTop ℤ
  /-- The list of a vertex. -/
  lst : Fin n → List (Fin (2 * m))
  /-- The stacks. -/
  stk : ℕ → List (Fin (2 * m))

/-- The number `e` stands for the linked list `L` with the links `next`: `0` for the empty list, and
`j + 1` for a list that starts with `j`. -/
def Links {k : ℕ} (next : Fin k → ℕ) : ℕ → List (Fin k) → Prop
  | e, [] => e = 0
  | e, j :: L => e = j + 1 ∧ Links next (next j) L

theorem Links.congr {k : ℕ} {f g : Fin k → ℕ} : ∀ {e : ℕ} {L : List (Fin k)}, Links f e L →
    (∀ j ∈ L, g j = f j) → Links g e L
  | _, [], h, _ => h
  | _, j :: _, h, hfg => ⟨h.1, hfg j List.mem_cons_self ▸
      h.2.congr fun i hi => hfg i (List.mem_cons_of_mem _ hi)⟩

/-- Lists that start in the array at `A`, with links in the array at `B`: one list is replaced. -/
private theorem Links.update_start {N k A B v : ℕ} {f : ℕ → ℕ} {l : Fin N → List (Fin k)}
    (h : ∀ y : Fin N, Links (fun j : Fin k => f (B + j)) (f (A + y)) (l y)) (x : Fin N)
    (hAB : ∀ j : Fin k, B + j ≠ A + x) {L : List (Fin k)}
    (hL : Links (fun j : Fin k => f (B + j)) v L) (y : Fin N) :
    Links (fun j : Fin k => Function.update f (A + x) v (B + j))
      (Function.update f (A + x) v (A + y)) (if y = x then L else l y) := by
  simp only [Function.update_of_ne (hAB _)]
  split_ifs with hy
  · simpa [hy] using hL
  · rw [Function.update_of_ne fun e => hy (Fin.ext (Nat.add_left_cancel e))]
    exact h y

/-- Lists that start in the array at `A`, with links in the array at `B`: the link of an unused
element is changed. -/
private theorem Links.update_next {N k A B v : ℕ} {f : ℕ → ℕ} {l : Fin N → List (Fin k)}
    (h : ∀ y : Fin N, Links (fun j : Fin k => f (B + j)) (f (A + y)) (l y)) (x : Fin k)
    (hAB : ∀ y : Fin N, A + y ≠ B + x) (hx : ∀ y, x ∉ l y) (y : Fin N) :
    Links (fun j : Fin k => Function.update f (B + x) v (B + j))
      (Function.update f (B + x) v (A + y)) (l y) := by
  rw [Function.update_of_ne (hAB y)]
  refine (h y).congr fun j hj => Function.update_of_ne (fun e => hx y ?_) _ _
  exact Fin.ext (Nat.add_left_cancel e) ▸ hj

/-- `s` represents `g` and `σ`. All cells fit into words of `w` bits. -/
structure Holds (w : ℕ) (g : Arrays n m) (σ : St n m) (s : Memory.State) : Prop where
  fit a : Fits w (s.mem a)
  fits : Fits w s.frontier
  fr : s.frontier = Lay.scratch ⟨n, m⟩ + 1
  start (v : Fin n) : s.mem (Lay.off ⟨n, m⟩ + v) = g.start v
  stop (v : Fin n) : s.mem (Lay.off ⟨n, m⟩ + (v + 1)) = g.start v + (g.out v).length
  out (v : Fin n) (i : ℕ) (hi : i < (g.out v).length) :
    s.mem (Lay.arcs ⟨n, m⟩ + (g.start v + i)) = (g.out v)[i]
  out_lt (v : Fin n) (i : ℕ) (hi : i < (g.out v).length) : g.start v + i < 2 * m
  tail (j : Fin (2 * m)) : s.mem (Lay.tail ⟨n, m⟩ + j) = g.tail j
  weight (j : Fin (2 * m)) : s.mem (Lay.wt ⟨n, m⟩ + j) = encodeDist (σ.weight j)
  mark (v : Fin n) : s.mem (Lay.mark ⟨n, m⟩ + v) = (σ.mark v).toNat
  cnt (v : Fin n) : s.mem (Lay.cnt ⟨n, m⟩ + v) = σ.cnt v
  toA (v : Fin n) : s.mem (Lay.toA ⟨n, m⟩ + v) = swapTop (encodeDist (σ.toA v))
  fromB (v : Fin n) : s.mem (Lay.fromB ⟨n, m⟩ + v) = swapTop (encodeDist (σ.fromB v))
  lst (v : Fin n) : Links (fun j : Fin (2 * m) => s.mem (Lay.lstNext ⟨n, m⟩ + j))
    (s.mem (Lay.lst ⟨n, m⟩ + v)) (σ.lst v)
  stk (k : Fin (n + 1)) : Links (fun j : Fin (2 * m) => s.mem (Lay.stkNext ⟨n, m⟩ + j))
    (s.mem (Lay.stk ⟨n, m⟩ + k)) (σ.stk k)

/-- The program only uses cells up to the scratch cell. -/
theorem Holds.lt {w : ℕ} {g : Arrays n m} {σ : St n m} {s : Memory.State} (h : Holds w g σ s)
    {a : ℕ} (ha : a ≤ Lay.scratch ⟨n, m⟩ := by wram_omega) : a < s.frontier :=
  h.fr ▸ Nat.lt_succ_of_le ha

theorem Holds.fits_le {w : ℕ} {g : Arrays n m} {σ : St n m} {s : Memory.State}
    (h : Holds w g σ s) {a : ℕ} (ha : a ≤ Lay.scratch ⟨n, m⟩ := by wram_omega) : Fits w a :=
  h.fits.of_le h.lt.le

section Writes

variable {w : ℕ} {g : Arrays n m} {σ : St n m} {s : Memory.State}

/-- The fields that a write leaves alone. -/
local macro "frame " h:term:max : tactic => `(tactic| first
  | (intro v; have := v.isLt
     first
     | exact (Function.update_of_ne (by wram_omega) _ _).trans (Holds.start $h v)
     | exact (Function.update_of_ne (by wram_omega) _ _).trans (Holds.stop $h v)
     | exact (Function.update_of_ne (by wram_omega) _ _).trans (Holds.tail $h v)
     | exact (Function.update_of_ne (by wram_omega) _ _).trans (Holds.weight $h v)
     | exact (Function.update_of_ne (by wram_omega) _ _).trans (Holds.mark $h v)
     | exact (Function.update_of_ne (by wram_omega) _ _).trans (Holds.cnt $h v)
     | exact (Function.update_of_ne (by wram_omega) _ _).trans (Holds.toA $h v)
     | exact (Function.update_of_ne (by wram_omega) _ _).trans (Holds.fromB $h v))
  | (intro v i hi; have := Holds.out_lt $h v i hi
     exact (Function.update_of_ne (by wram_omega) _ _).trans (Holds.out $h v i hi))
  | (intro v; have := v.isLt
     refine Eq.mpr (congrArg (Links _ · _) (Function.update_of_ne (by wram_omega) _ _)) ?_
     first
     | refine (Holds.lst $h v).congr fun j _ => ?_
       have := j.isLt; exact Function.update_of_ne (by wram_omega) _ _
     | refine (Holds.stk $h v).congr fun j _ => ?_
       have := j.isLt; exact Function.update_of_ne (by wram_omega) _ _))

/-- The array with one new value. -/
local macro "change₁ " h:term:max x:ident : tactic => `(tactic|
  (intro j
   refine (Function.update_apply _ _ _ _).trans ?_
   by_cases hj : j = $x
   · subst hj; simp
   · rw [ite_eq_right fun e => hj (Fin.ext (by omega))]; simpa [hj] using $h j))

private theorem Holds.fit_update (h : Holds w g σ s) {v : ℕ} (hv : Fits w v) (a b : ℕ) :
    Fits w (Function.update s.mem a v b) := by
  rw [Function.update_apply]
  split_ifs
  exacts [hv, h.fit b]

theorem Holds.setWeight (h : Holds w g σ s) (x : Fin (2 * m)) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    Holds w g { σ with weight := Function.update σ.weight x v }
      ⟨Function.update s.mem (Lay.wt ⟨n, m⟩ + x) (encodeDist v), s.frontier⟩ := by
  have hx := x.isLt
  refine Holds.mk (h.fit_update hv _) h.fits h.fr ?start ?stop ?out h.out_lt ?tail ?weight ?mark
    ?cnt ?toA ?fromB ?lst ?stk
  case weight => change₁ h.weight x
  all_goals frame h

theorem Holds.setMark (h : Holds w g σ s) (x : Fin n) {v : Bool}
    (hv : Fits w v.toNat) :
    Holds w g { σ with mark := Function.update σ.mark x v }
      ⟨Function.update s.mem (Lay.mark ⟨n, m⟩ + x) v.toNat, s.frontier⟩ := by
  have hx := x.isLt
  refine Holds.mk (h.fit_update hv _) h.fits h.fr ?start ?stop ?out h.out_lt ?tail ?weight ?mark
    ?cnt ?toA ?fromB ?lst ?stk
  case mark => change₁ h.mark x
  all_goals frame h

theorem Holds.setCnt (h : Holds w g σ s) (x : Fin n) {v : ℕ}
    (hv : Fits w v) :
    Holds w g { σ with cnt := Function.update σ.cnt x v }
      ⟨Function.update s.mem (Lay.cnt ⟨n, m⟩ + x) v, s.frontier⟩ := by
  have hx := x.isLt
  refine Holds.mk (h.fit_update hv _) h.fits h.fr ?start ?stop ?out h.out_lt ?tail ?weight ?mark
    ?cnt ?toA ?fromB ?lst ?stk
  case cnt => change₁ h.cnt x
  all_goals frame h

theorem Holds.setToA (h : Holds w g σ s) (x : Fin n) {v : WithTop ℤ}
    (hv : Fits w (swapTop (encodeDist v))) :
    Holds w g { σ with toA := Function.update σ.toA x v }
      ⟨Function.update s.mem (Lay.toA ⟨n, m⟩ + x) (swapTop (encodeDist v)), s.frontier⟩ := by
  have hx := x.isLt
  refine Holds.mk (h.fit_update hv _) h.fits h.fr ?start ?stop ?out h.out_lt ?tail ?weight ?mark
    ?cnt ?toA ?fromB ?lst ?stk
  case toA => change₁ h.toA x
  all_goals frame h

theorem Holds.setFromB (h : Holds w g σ s) (x : Fin n) {v : WithTop ℤ}
    (hv : Fits w (swapTop (encodeDist v))) :
    Holds w g { σ with fromB := Function.update σ.fromB x v }
      ⟨Function.update s.mem (Lay.fromB ⟨n, m⟩ + x) (swapTop (encodeDist v)), s.frontier⟩ := by
  have hx := x.isLt
  refine Holds.mk (h.fit_update hv _) h.fits h.fr ?start ?stop ?out h.out_lt ?tail ?weight ?mark
    ?cnt ?toA ?fromB ?lst ?stk
  case fromB => change₁ h.fromB x
  all_goals frame h

theorem Holds.setLst (h : Holds w g σ s) (x : Fin n) {v : ℕ} {L : List (Fin (2 * m))}
    (hv : Fits w v) (hL : Links (fun j : Fin (2 * m) => s.mem (Lay.lstNext ⟨n, m⟩ + j)) v L) :
    Holds w g { σ with lst := Function.update σ.lst x L }
      ⟨Function.update s.mem (Lay.lst ⟨n, m⟩ + x) v, s.frontier⟩ := by
  have hx := x.isLt
  refine Holds.mk (h.fit_update hv _) h.fits h.fr ?start ?stop ?out h.out_lt ?tail ?weight ?mark
    ?cnt ?toA ?fromB ?lst ?stk
  case lst =>
    intro y
    simpa [Function.update_apply, Fin.ext_iff] using
      Links.update_start h.lst x (fun j => by wram_omega) hL y
  all_goals frame h

theorem Holds.setLstNext (h : Holds w g σ s) (x : Fin (2 * m)) {v : ℕ} (hv : Fits w v)
    (hf : ∀ y, x ∉ σ.lst y) :
    Holds w g σ
      ⟨Function.update s.mem (Lay.lstNext ⟨n, m⟩ + x) v, s.frontier⟩ := by
  have hx := x.isLt
  refine Holds.mk (h.fit_update hv _) h.fits h.fr ?start ?stop ?out h.out_lt ?tail ?weight ?mark
    ?cnt ?toA ?fromB ?lst ?stk
  case lst => exact Links.update_next h.lst x (fun y => by wram_omega) fun y => hf y
  all_goals frame h

theorem Holds.setStk (h : Holds w g σ s) (x : Fin (n + 1)) {v : ℕ} {L : List (Fin (2 * m))}
    (hv : Fits w v) (hL : Links (fun j : Fin (2 * m) => s.mem (Lay.stkNext ⟨n, m⟩ + j)) v L) :
    Holds w g { σ with stk := Function.update σ.stk x L }
      ⟨Function.update s.mem (Lay.stk ⟨n, m⟩ + x) v, s.frontier⟩ := by
  have hx := x.isLt
  refine Holds.mk (h.fit_update hv _) h.fits h.fr ?start ?stop ?out h.out_lt ?tail ?weight ?mark
    ?cnt ?toA ?fromB ?lst ?stk
  case stk =>
    intro y
    simpa [Function.update_apply, Fin.ext_iff] using
      Links.update_start h.stk x (fun j => by wram_omega) hL y
  all_goals frame h

theorem Holds.setStkNext (h : Holds w g σ s) (x : Fin (2 * m)) {v : ℕ} (hv : Fits w v)
    (hf : ∀ y, x ∉ σ.stk y) :
    Holds w g σ
      ⟨Function.update s.mem (Lay.stkNext ⟨n, m⟩ + x) v, s.frontier⟩ := by
  have hx := x.isLt
  refine Holds.mk (h.fit_update hv _) h.fits h.fr ?start ?stop ?out h.out_lt ?tail ?weight ?mark
    ?cnt ?toA ?fromB ?lst ?stk
  case stk => exact Links.update_next h.stk x (fun y => by wram_omega) fun y => hf y
  all_goals frame h

theorem Holds.setScratch (h : Holds w g σ s) {v : ℕ} (hv : Fits w v) :
    Holds w g σ
      ⟨Function.update s.mem (Lay.scratch ⟨n, m⟩) v, s.frontier⟩ := by
  refine Holds.mk (h.fit_update hv _) h.fits h.fr ?start ?stop ?out h.out_lt ?tail ?weight ?mark
    ?cnt ?toA ?fromB ?lst ?stk
  all_goals frame h

end Writes
end Cslib.Algorithms.WordRAM.ConstraintTightening
