/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.BellmanFord
public import CslibFrontier.Computability.WordRAM.Realization.ForRange
public import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
public import CslibFrontier.Computability.WordRAM.Realization.Signed
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.Copy
public import CslibFrontier.Tactic.WramOmega.Init
import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
import CslibFrontier.Computability.WordRAM.Realization.QueryPaid
import CslibFrontier.Tactic.Realize

/-!
# A cubic-time program that removes entries from networks with uncertain durations

This is the program for `ExtendedSTNU.quickShrink`, with the certificate that it compiles to a fixed
word-RAM program. Numbers have the codes of `Signed.encode`, and `1` stands for `⊤`.

The program fills a matrix with the distances along nonnegative entries by Floyd–Warshall. Then each
round finishes one time-point: one from which negative entries lead to finished ones only. After
that it tests every entry once, in place.
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Realization.Signed

/-! ### Operations on codes

The code of `⊤` is `1`, of `z ≥ 0` it is `2 z`, and of `z < 0` it is `2 |z| + 1`. The operations
on finite numbers are those of `Cslib.WordRAM.Realization.Signed`. -/

/-- Whether the first number is at most the second, from their codes: `1` for yes, `0` for no. -/
def cle (a b : ℕ) : ℕ :=
  if b = 1 then 1 else if a = 1 then 0 else if SignedLtWord b a then 0 else 1

/-- The code of the minimum. -/
def cmin (a b : ℕ) : ℕ := if cle a b = 1 then a else b

/-- The code of the maximum. -/
def cmax (a b : ℕ) : ℕ := if cle a b = 1 then b else a

/-- The code of the sum: the result of `signedAddProg`, unless a summand is `⊤`. -/
def cadd (a b : ℕ) : ℕ :=
  if a = 1 then 1 else if b = 1 then 1
  else (Memory.spec 0).clientResult ⟨fun _ => 0, 0⟩ (signedAddProg (a, b))

/-- The code of `-z`, from that of `z`: the result of `signedNegProg`. -/
def cneg (a : ℕ) : ℕ := (Memory.spec 0).clientResult ⟨fun _ => 0, 0⟩ (signedNegProg a)

/-- `cmin` as a call. -/
def minP (a b : ℕ) : Memory.Prog ℕ := pure (cmin a b)

/-- `cmax` as a call. -/
def maxP (a b : ℕ) : Memory.Prog ℕ := pure (cmax a b)

/-- `signedAddProg` with `1` for `⊤`. The write to the scratch cell `c` shows that the sum fits a
word. -/
def addP (c a b : ℕ) : Memory.Prog ℕ := do
  Memory.write c (a + b + 1)
  if a = 1 then pure 1 else if b = 1 then pure 1 else signedAddProg (a, b)

/-- `signedNegProg`. The write to the scratch cell `c` shows that the result fits a word. -/
def negP (c a : ℕ) : Memory.Prog ℕ := do
  Memory.write c (a + 1)
  signedNegProg a

theorem addP_eq (c a b : ℕ) :
    addP c a b = Memory.write c (a + b + 1) >>= fun _ => pure (cadd a b) := by
  unfold addP cadd signedAddProg
  congr 1; funext _
  dsimp only
  split_ifs <;> rfl

theorem negP_eq (c a : ℕ) :
    negP c a = Memory.write c (a + 1) >>= fun _ => pure (cneg a) := by
  unfold negP cneg signedNegProg
  congr 1; funext _
  split_ifs <;> rfl

/-- `cle` as a call. -/
def leP (a b : ℕ) : Memory.Prog ℕ := pure (cle a b)

/-- What determines the addresses of all arrays. -/
structure Lay where
  /-- The number of time-points. -/
  n : ℕ
  /-- The number of links. -/
  m : ℕ
  /-- The first cell of the workspace, after the input. -/
  ws : ℕ

/-- The first cell of the requirements, row by row. -/
@[wram_arith] abbrev Lay.req (_ : Lay) := 3
/-- The first cell of the activations. -/
@[wram_arith] abbrev Lay.act (l : Lay) := 3 + l.n * l.n
/-- The first cell of the ends of the links. -/
@[wram_arith] abbrev Lay.tgt (l : Lay) := l.act + l.m
/-- The first cell of the least durations. -/
@[wram_arith] abbrev Lay.low (l : Lay) := l.tgt + l.m
/-- The first cell of the greatest durations. -/
@[wram_arith] abbrev Lay.upp (l : Lay) := l.low + l.m
/-- The first cell of the waits, row by row. -/
@[wram_arith] abbrev Lay.wait (l : Lay) := l.upp + l.m
/-- The first cell of the distances along nonnegative entries. -/
@[wram_arith] abbrev Lay.P (l : Lay) := l.ws
/-- The first cell of the table for `ExtendedSTNU.worstDist`. -/
@[wram_arith] abbrev Lay.T (l : Lay) := l.ws + l.n * l.n
/-- The first cell of the table for `ExtendedSTNU.waitDist`. -/
@[wram_arith] abbrev Lay.Q (l : Lay) := l.T + l.n * l.n
/-- The first cell of the marks of the finished time-points. -/
@[wram_arith] abbrev Lay.done (l : Lay) := l.Q + l.n * l.m
/-- The first cell of a row of negative entries. -/
@[wram_arith] abbrev Lay.rowN (l : Lay) := l.done + l.n
/-- The first cell of a row of nonnegative entries. -/
@[wram_arith] abbrev Lay.rowP (l : Lay) := l.rowN + l.n
/-- The first cell of the output. Before the output is written, it is a scratch cell. -/
@[wram_arith] abbrev Lay.out (l : Lay) := l.rowP + l.n
/-- A layout as three words, so that it can be an argument of a call. -/
word_enc_structure layWords : Lay where
  n : wordWords, m : wordWords, ws : wordWords

instance : WordEncoding Lay := ⟨3, layWords⟩

/-- memory cell := min of itself and `v` -/
def minAt (a v : ℕ) : Memory.Prog Unit := do
  let c ← Memory.read a
  let r ← minP c v
  Memory.write a r

/-- Copies the requirement from `x` to `z` to both rows. -/
def rowReq (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), z) := q
  let r ← Memory.read (l.req + x * l.n + z)
  Memory.write (l.rowN + z) r
  Memory.write (l.rowP + z) r

/-- the wait `wt` for a link that starts at `a` and takes from `lo` to `up` -/
def linkWait (q : Lay × ℕ × ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let (l, a, wt, lo, up) := q
  let lo' ← negP l.out lo
  let u ← maxP wt lo'
  minAt (l.rowN + a) u
  let up' ← negP l.out up
  let v ← maxP wt up'
  minAt (l.rowP + a) v

/-- the end of a link -/
def linkEnd (q : Lay × ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let (l, a, lo, up) := q
  let lo' ← negP l.out lo
  minAt (l.rowN + a) lo'
  let up' ← negP l.out up
  minAt (l.rowP + a) up'

/-- the start of a link -/
def linkStart (q : Lay × ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let (l, t, lo, up) := q
  minAt (l.rowN + t) lo
  minAt (l.rowP + t) up

/-- the links: `x = act k`, `x = tgt k`, and the wait of `x` -/
def rowLink (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), k) := q
  let a ← Memory.read (l.act + k)
  let t ← Memory.read (l.tgt + k)
  let lo ← Memory.read (l.low + k)
  let up ← Memory.read (l.upp + k)
  let wt ← Memory.read (l.wait + x * l.m + k)
  if a = x then linkStart (l, t, lo, up) else pure ()
  if t = x then linkEnd (l, a, lo, up) else pure ()
  linkWait (l, a, wt, lo, up)

/-- Leaves only the negative entries in the one row and the nonnegative ones in the other. -/
def rowSign (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, _), z) := q
  let a ← Memory.read (l.rowN + z)
  Memory.write (l.rowN + z) (if a % 2 = 1 then a else 1)
  let b ← Memory.read (l.rowP + z)
  Memory.write (l.rowP + z) (if b % 2 = 0 then b else 1)

/-- negative and nonnegative entries from `x` -/
def rowProg (l : Lay) (x : ℕ) : Memory.Prog Unit := do
  let _ ← Memory.read 0
  forRangeProg rowReq (l, x) l.n
  forRangeProg rowLink (l, x) l.m
  forRangeProg rowSign (l, x) l.n

/-- Copies one nonnegative entry of the row to the matrix `P`. -/
def copyP (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), z) := q
  let b ← Memory.read (l.rowP + z)
  Memory.write (l.P + x * l.n + z) b

/-- Fills one row of `P` with the nonnegative entries. -/
def initP (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, x) := q
  let _ ← Memory.read 0
  rowProg l x
  forRangeProg copyP (l, x) l.n

/-- One entry of a round of Floyd–Warshall. -/
def fwCell (q : (Lay × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, k, i), j) := q
  let a ← Memory.read (l.P + i * l.n + k)
  let b ← Memory.read (l.P + k * l.n + j)
  let v ← addP l.out a b
  minAt (l.P + i * l.n + j) v

/-- One row of a round of Floyd–Warshall. -/
def fwRow (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, k), i) := q
  let _ ← Memory.read 0
  forRangeProg fwCell (l, k, i) l.n

/-- A round of Floyd–Warshall. -/
def fwPivot (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, k) := q
  let _ ← Memory.read 0
  forRangeProg fwRow (l, k) l.n

/-- Sets one diagonal entry of `P` to `0`. -/
def diag (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, x) := q
  Memory.write (l.P + x * l.n + x) 0

/-- is `x` unfinished with all negative steps finished? -/
def readyStep (q : ((Lay × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((l, _), z), ok) := q
  let a ← Memory.read (l.rowN + z)
  let d ← Memory.read (l.done + z)
  if a = 1 then pure ok else if d = 0 then pure 0 else pure ok

/-- Keeps the candidate, or replaces it by an unfinished time-point whose negative entries lead to
finished ones only. -/
def findStep (q : (Lay × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((l, x), best) := q
  let d ← Memory.read (l.done + x)
  if d = 0 then do
    rowProg l x
    let ok ← forRangeFoldProg readyStep (l, x) l.n 1
    if ok = 1 then pure x else pure best
  else pure best

/-- Lowers the entry for `x` and `y` of a table with the negative entry from `x` to `z`. The table
starts at `base` and has rows of `cols` cells. -/
def stepNeg (q : (Lay × ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, base, cols, x, y), z) := q
  let a ← Memory.read (l.rowN + z)
  let t ← Memory.read (base + z * cols + y)
  let v ← addP l.out a t
  minAt (base + x * cols + y) v

/-- Lowers the entry of `T` for `x` and `y` with the wait of `x` for a link. -/
def stepW (q : (Lay × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x, y), k) := q
  let a ← Memory.read (l.act + k)
  let t ← Memory.read (l.tgt + k)
  let w ← Memory.read (l.wait + x * l.m + k)
  let p ← Memory.read (l.P + t * l.n + y)
  let r ← Memory.read (l.T + a * l.n + y)
  let u ← addP l.out w r
  let v ← maxP p u
  minAt (l.T + x * l.n + y) v

/-- Computes one entry of the row of `x` in `T`. -/
def fillT (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), y) := q
  let p ← Memory.read (l.P + x * l.n + y)
  Memory.write (l.T + x * l.n + y) p
  forRangeProg stepNeg (l, l.T, l.n, x, y) l.n
  forRangeProg stepW (l, x, y) l.m

/-- Computes one entry of the row of `x` in `Q`. -/
def fillQ (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), k) := q
  let w ← Memory.read (l.wait + x * l.m + k)
  let t ← Memory.read (l.tgt + k)
  let up ← Memory.read (l.upp + k)
  let u ← negP l.out up
  let v ← minP w u
  Memory.write (l.Q + x * l.m + k) (if t = x then v else w)
  forRangeProg stepNeg (l, l.Q, l.m, x, k) l.n

/-- Marks a time-point as finished. -/
def mark (q : Lay × ℕ) : Memory.Prog Unit := Memory.write (q.1.done + q.2) 1

/-- Finishes one time-point, if one is left. -/
def round (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, _) := q
  let _ ← Memory.read 0
  let x ← forRangeFoldProg findStep l l.n l.n
  if x = l.n then pure () else do
    rowProg l x
    forRangeProg fillT (l, x) l.n
    forRangeProg fillQ (l, x) l.m
    mark (l, x)

/-- One entry from `i` to `z` in `ExtendedSTNU.firstStep`. -/
def testReqStep (q : ((Lay × ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((l, i, j), z), best) := q
  let a ← Memory.read (l.rowN + z)
  let b ← Memory.read (l.rowP + z)
  let t ← Memory.read (l.T + z * l.n + j)
  let u ← addP l.out a t
  let t' ← maxP t 0
  let v ← addP l.out b t'
  let u' ← minP u v
  let r ← minP best u'
  if z = i then pure best else pure r

/-- One wait of `i` in `ExtendedSTNU.firstStep`. -/
def testReqLink (q : ((Lay × ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((l, i, j), k), best) := q
  let a ← Memory.read (l.act + k)
  let t ← Memory.read (l.tgt + k)
  let w ← Memory.read (l.wait + i * l.m + k)
  let p ← Memory.read (l.T + t * l.n + j)
  let r ← Memory.read (l.T + a * l.n + j)
  let p' ← maxP p 0
  let u ← addP l.out w r
  let v ← maxP p' u
  let r' ← minP best v
  if t = i then pure best else pure r'

/-- Removes a requirement, tests it, and writes it back if it is needed. -/
def testReq (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, i), j) := q
  let d ← Memory.read (l.req + i * l.n + j)
  Memory.write (l.req + i * l.n + j) 1
  rowProg l i
  let b ← forRangeFoldProg testReqStep (l, i, j) l.n 1
  let c ← forRangeFoldProg testReqLink (l, i, j) l.m b
  let e ← leP c d
  if i = j then pure () else if e = 1 then pure () else Memory.write (l.req + i * l.n + j) d

/-- Tests one row of requirements. -/
def testReqRow (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, i) := q
  let _ ← Memory.read 0
  forRangeProg testReq (l, i) l.n

/-- One negative entry from `x` to `z` in the test of a wait. -/
def testWaitStep (q : ((Lay × ℕ × ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((l, k, a, nt), z), best) := q
  let c ← Memory.read (l.rowN + z)
  let t ← Memory.read (l.T + z * l.n + a)
  let r ← Memory.read (l.Q + z * l.m + k)
  let u ← maxP r nt
  let u' ← minP t u
  let v ← addP l.out c u'
  minP best v

/-- Removes a wait, tests it, and writes it back if it is needed. -/
def testWait (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), k) := q
  let d ← Memory.read (l.wait + x * l.m + k)
  Memory.write (l.wait + x * l.m + k) 1
  let a ← Memory.read (l.act + k)
  let t ← Memory.read (l.tgt + k)
  let lo ← Memory.read (l.low + k)
  let up ← Memory.read (l.upp + k)
  -- minus the time: between minus the greatest and minus the least duration
  let lo' ← negP l.out lo
  let up' ← negP l.out up
  let u ← maxP up' d
  let nt ← minP lo' u
  rowProg l x
  let c ← forRangeFoldProg testWaitStep (l, k, a, nt) l.n 1
  let g ← maxP d nt
  let e ← leP c g
  if d = 1 then pure () else if t = x then pure ()
  else if e = 1 then pure () else Memory.write (l.wait + x * l.m + k) d

/-- Tests one row of waits. -/
def testWaitRow (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, x) := q
  let _ ← Memory.read 0
  forRangeProg testWait (l, x) l.m

/-- the size of the workspace: three matrices, three rows, the output -/
@[wram_arith] abbrev wsSize (n m : ℕ) : ℕ := 3 * (n * n) + 2 * (n * m) + 3 * n + 1
/-- Computes the tables and tests every entry. -/
def solve (l : Lay) : Memory.Prog Unit := do
  let _ ← Memory.read 0
  forRangeProg initP l l.n
  forRangeProg diag l l.n
  forRangeProg fwPivot l l.n
  forRangeProg round l l.n
  forRangeProg testReqRow l l.n
  forRangeProg testWaitRow l l.n

/-- Writes the length of the output, the requirements and the waits. -/
def writeOut (l : Lay) : Memory.Prog ℕ := do
  Memory.write l.out (l.n * l.n + l.n * l.m)
  Memory.copy l.req (l.out + 1) (l.n * l.n)
  Memory.copy l.wait (l.out + 1 + l.n * l.n) (l.n * l.m)
  pure l.out

/-- The program. Its arguments are the numbers of time-points and links. The rest of the input is in
memory. The workspace starts with zeros, so all values that the program reads are bounded. -/
def shrinkProg (q : ℕ × ℕ) : Memory.Prog ℕ := do
  let ws ← Memory.allocBlock (wsSize q.1 q.2)
  solve ⟨q.1, q.2, ws.base⟩
  writeOut ⟨q.1, q.2, ws.base⟩

/-! ### Codes -/

open Cslib.WordRAM.Signed (encode)
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe encode_ne_one)

theorem cle_eq (a b : WithTop ℤ) : cle (encodeDist a) (encodeDist b) = 1 ↔ a ≤ b := by
  cases b with
  | top => simp [cle]
  | coe y => cases a with
    | top => simp [cle, encodeDist_coe, encode_ne_one]
    | coe x =>
      rw [encodeDist_coe, encodeDist_coe, WithTop.coe_le_coe]
      unfold cle
      simp only [encode_ne_one, ite_false, signedLtWord_iff]
      split_ifs with h <;> simp [h, not_lt.mp, not_le.mpr]

theorem cmin_eq (a b : WithTop ℤ) : cmin (encodeDist a) (encodeDist b) = encodeDist (a ⊓ b) := by
  unfold cmin
  by_cases h : a ≤ b
  · rw [ite_eq_left ((cle_eq a b).mpr h), inf_eq_left.mpr h]
  · rw [ite_eq_right (mt (cle_eq a b).mp h), inf_eq_right.mpr (le_of_not_ge h)]

theorem cmax_eq (a b : WithTop ℤ) : cmax (encodeDist a) (encodeDist b) = encodeDist (a ⊔ b) := by
  unfold cmax
  by_cases h : a ≤ b
  · rw [ite_eq_left ((cle_eq a b).mpr h), sup_eq_right.mpr h]
  · rw [ite_eq_right (mt (cle_eq a b).mp h), sup_eq_left.mpr (le_of_not_ge h)]

theorem cadd_eq (a b : WithTop ℤ) : cadd (encodeDist a) (encodeDist b) = encodeDist (a + b) := by
  cases a with
  | top => simp [cadd]
  | coe x => cases b with
    | top => simp [cadd]
    | coe y =>
      rw [← WithTop.coe_add, encodeDist_coe, encodeDist_coe, encodeDist_coe]
      unfold cadd
      simp only [encode_ne_one, ite_false]
      exact clientResult_signedAddProg _ x y

theorem cneg_eq (z : ℤ) : cneg (encodeDist z) = encodeDist ((-z : ℤ) : WithTop ℤ) := by
  rw [encodeDist_coe, encodeDist_coe]; exact clientResult_signedNegProg _ z

theorem codd_eq (a : WithTop ℤ) : (if encodeDist a % 2 = 1 then encodeDist a else 1) =
    encodeDist (if a < 0 then a else ⊤) := by
  cases a with
  | top => simp
  | coe z =>
    rw [encodeDist_coe]
    have h₀ : ((z : WithTop ℤ) < 0) ↔ z < 0 := by exact_mod_cast Iff.rfl
    rw [Signed.encode_mod_two]
    by_cases h : z < 0 <;> simp [h₀, h, encodeDist_coe]

theorem ceven_eq (a : WithTop ℤ) : (if encodeDist a % 2 = 0 then encodeDist a else 1) =
    encodeDist (if 0 ≤ a then a else ⊤) := by
  cases a with
  | top => simp
  | coe z =>
    rw [encodeDist_coe]
    have h₀ : (0 ≤ (z : WithTop ℤ)) ↔ 0 ≤ z := by exact_mod_cast Iff.rfl
    rw [Signed.encode_mod_two]
    by_cases h : z < 0
    · simp [h₀, h, not_le.mpr h]
    · simp [h₀, h, not_lt.mp h, encodeDist_coe]

/-! ### The operations never leave the range of their arguments by much -/

theorem cadd_le (a b : ℕ) : cadd a b ≤ a + b + 1 := by
  unfold cadd signedAddProg
  dsimp only
  split_ifs <;> (try simp only [client_simps]) <;> omega

/-! ### Certificates -/
local macro "unpack_hv" : tactic => `(tactic|
  simp_all only [ite_true, ite_false, and_self, true_and, and_false, false_and,
    ne_eq, not_false_eq_true, not_true_eq_false, true_implies,
    StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift_bind',
    StateTransitionSpec.runClient_lift, StateTransitionSpec.validHistory_cons,
    StateTransitionSpec.stepFn, Memory.read, Memory.write, Memory.step_read,
    Memory.step_write, Memory.valid])

local macro "cert_close" : tactic => `(tactic| (
  try simp only [addP_eq, negP_eq, minAt, minP, maxP, leP, bind_assoc, pure_bind] at *
  try unpack_hv
  try (have := ‹Memory.WellFormed _ _›.frontier_fits; grind [Fits])))

private theorem realizes_minP : Realizes .exact (fun q : ℕ × ℕ => minP q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold minP cmin cle
  realize
  all_goals grind [Fits]

private theorem realizes_maxP : Realizes .exact (fun q : ℕ × ℕ => maxP q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold maxP cmax cle
  realize
  all_goals grind [Fits]

private theorem realizes_leP : Realizes .exact (fun q : ℕ × ℕ => leP q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold leP cle
  realize
  all_goals grind [Fits]

private theorem realizes_addP : Realizes .exact (fun q : ℕ × ℕ × ℕ => addP q.1 q.2.1 q.2.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold addP
  realize [signedAddProg_realizes] with hv
  all_goals cert_close

private theorem realizes_negP : Realizes .exact (fun q : ℕ × ℕ => negP q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold negP
  realize [signedNegProg_realizes] with hv
  all_goals cert_close

private theorem realizes_minAt : Realizes .exact (fun q : ℕ × ℕ => minAt q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold minAt
  realize [realizes_minP]
  assumption

private theorem realizes_rowReq : Realizes .exact rowReq
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold rowReq
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_linkWait : Realizes .exact linkWait
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold linkWait
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_linkEnd : Realizes .exact linkEnd
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold linkEnd
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_linkStart : Realizes .exact linkStart
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold linkStart
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_rowLink : Realizes .exact rowLink
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold rowLink
  realize [realizes_linkWait, realizes_linkEnd, realizes_linkStart] with hv
  all_goals cert_close

private theorem realizes_rowSign : Realizes .exact rowSign
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold rowSign
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_copyP : Realizes .exact copyP
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold copyP
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_fwCell : Realizes .exact fwCell
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold fwCell
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_diag : Realizes .exact diag
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold diag
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  cert_close

private theorem realizes_stepNeg : Realizes .exact stepNeg
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold stepNeg
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_stepW : Realizes .exact stepW
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold stepW
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_readyStep : Realizes .exact readyStep
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold readyStep
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_testReqStep : Realizes .exact testReqStep
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testReqStep
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_testReqLink : Realizes .exact testReqLink
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testReqLink
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_testWaitStep : Realizes .exact testWaitStep
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testWaitStep
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

/-! ### Loops -/

private theorem query_rowReq (x) (s : Memory.State) : 1 ≤ memoryCost (rowReq x) s := by
  unfold rowReq
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_rowReq_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg rowReq env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_rowReq (fun x _ => query_rowReq x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_rowLink (x) (s : Memory.State) : 1 ≤ memoryCost (rowLink x) s := by
  unfold rowLink
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_rowLink_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg rowLink env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_rowLink (fun x _ => query_rowLink x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_rowSign (x) (s : Memory.State) : 1 ≤ memoryCost (rowSign x) s := by
  unfold rowSign
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_rowSign_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg rowSign env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_rowSign (fun x _ => query_rowSign x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_copyP (x) (s : Memory.State) : 1 ≤ memoryCost (copyP x) s := by
  unfold copyP
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_copyP_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg copyP env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_copyP (fun x _ => query_copyP x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_fwCell (x) (s : Memory.State) : 1 ≤ memoryCost (fwCell x) s := by
  unfold fwCell
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_fwCell_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ × ℕ) × ℕ) => forRangeProg fwCell env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_fwCell (fun x _ => query_fwCell x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_stepNeg (x) (s : Memory.State) : 1 ≤ memoryCost (stepNeg x) s := by
  unfold stepNeg
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_stepNeg_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ × ℕ × ℕ × ℕ) × ℕ) => forRangeProg stepNeg env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_stepNeg (fun x _ => query_stepNeg x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_stepW (x) (s : Memory.State) : 1 ≤ memoryCost (stepW x) s := by
  unfold stepW
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_stepW_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ × ℕ) × ℕ) => forRangeProg stepW env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_stepW (fun x _ => query_stepW x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_readyStep (x) (s : Memory.State) : 1 ≤ memoryCost (readyStep x) s := by
  unfold readyStep
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_readyStep_loop :
    Realizes .exact (fun (((env, n), init) : ((Lay × ℕ) × ℕ) × ℕ) =>
      forRangeFoldProg readyStep env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_readyStep fun x _ => query_readyStep x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem realizes_rowProg : Realizes .exact (fun q : Lay × ℕ => rowProg q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold rowProg
  realize [realizes_rowReq_loop, realizes_rowLink_loop, realizes_rowSign_loop] with hv
  cert_close

private theorem realizes_initP : Realizes .exact initP
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold initP
  realize [realizes_rowProg, realizes_copyP_loop] with hv
  cert_close

private theorem query_initP (x) (s : Memory.State) : 1 ≤ memoryCost (initP x) s := by
  unfold initP
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_initP_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg initP env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_initP (fun x _ => query_initP x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_fwRow : Realizes .exact fwRow
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold fwRow
  realize [realizes_fwCell_loop] with hv
  cert_close

private theorem query_fwRow (x) (s : Memory.State) : 1 ≤ memoryCost (fwRow x) s := by
  unfold fwRow
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_fwRow_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg fwRow env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_fwRow (fun x _ => query_fwRow x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_fwPivot : Realizes .exact fwPivot
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold fwPivot
  realize [realizes_fwRow_loop] with hv
  cert_close

private theorem query_fwPivot (x) (s : Memory.State) : 1 ≤ memoryCost (fwPivot x) s := by
  unfold fwPivot
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_fwPivot_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg fwPivot env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_fwPivot (fun x _ => query_fwPivot x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_diag (x) (s : Memory.State) : 1 ≤ memoryCost (diag x) s := by
  unfold diag
  exact le_rfl

private theorem realizes_diag_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg diag env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_diag (fun x _ => query_diag x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_findStep : Realizes .exact findStep
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold findStep
  realize [realizes_rowProg, realizes_readyStep_loop] with hv
  all_goals cert_close

private theorem query_findStep (x) (s : Memory.State) : 1 ≤ memoryCost (findStep x) s := by
  unfold findStep
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_findStep_loop :
    Realizes .exact (fun (((env, n), init) : (Lay × ℕ) × ℕ) => forRangeFoldProg findStep env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_findStep fun x _ => query_findStep x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem realizes_fillT : Realizes .exact fillT
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold fillT
  realize [realizes_stepNeg_loop, realizes_stepW_loop] with hv
  all_goals cert_close

private theorem query_fillT (x) (s : Memory.State) : 1 ≤ memoryCost (fillT x) s := by
  unfold fillT
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_fillT_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg fillT env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_fillT (fun x _ => query_fillT x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_fillQ : Realizes .exact fillQ
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold fillQ
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP,
    realizes_leP, realizes_stepNeg_loop] with hv
  all_goals cert_close

private theorem query_fillQ (x) (s : Memory.State) : 1 ≤ memoryCost (fillQ x) s := by
  unfold fillQ
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_fillQ_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg fillQ env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_fillQ (fun x _ => query_fillQ x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_mark : Realizes .exact mark
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold mark
  realize with hv
  all_goals cert_close

private theorem realizes_round : Realizes .exact round
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold round
  realize [realizes_findStep_loop, realizes_rowProg, realizes_fillT_loop, realizes_fillQ_loop,
    realizes_mark] with hv
  all_goals cert_close

private theorem query_round (x) (s : Memory.State) : 1 ≤ memoryCost (round x) s := by
  unfold round
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_round_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg round env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_round (fun x _ => query_round x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_testReqStep (x) (s : Memory.State) : 1 ≤ memoryCost (testReqStep x) s := by
  unfold testReqStep
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testReqStep_loop :
    Realizes .exact (fun (((env, n), init) : ((Lay × ℕ × ℕ) × ℕ) × ℕ) =>
      forRangeFoldProg testReqStep env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_testReqStep fun x _ => query_testReqStep x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem query_testReqLink (x) (s : Memory.State) : 1 ≤ memoryCost (testReqLink x) s := by
  unfold testReqLink
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testReqLink_loop :
    Realizes .exact (fun (((env, n), init) : ((Lay × ℕ × ℕ) × ℕ) × ℕ) =>
      forRangeFoldProg testReqLink env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_testReqLink fun x _ => query_testReqLink x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem realizes_testReq : Realizes .exact testReq
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testReq
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP,
    realizes_leP, realizes_rowProg, realizes_testReqStep_loop, realizes_testReqLink_loop] with hv
  all_goals cert_close

private theorem query_testReq (x) (s : Memory.State) : 1 ≤ memoryCost (testReq x) s := by
  unfold testReq
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testReq_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg testReq env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_testReq (fun x _ => query_testReq x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_testReqRow : Realizes .exact testReqRow
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testReqRow
  realize [realizes_testReq_loop] with hv
  cert_close

private theorem query_testReqRow (x) (s : Memory.State) : 1 ≤ memoryCost (testReqRow x) s := by
  unfold testReqRow
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testReqRow_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg testReqRow env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_testReqRow (fun x _ => query_testReqRow x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_testWaitStep (x) (s : Memory.State) : 1 ≤ memoryCost (testWaitStep x) s := by
  unfold testWaitStep
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testWaitStep_loop :
    Realizes .exact (fun (((env, n), init) : ((Lay × ℕ × ℕ × ℕ) × ℕ) × ℕ) =>
      forRangeFoldProg testWaitStep env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_testWaitStep fun x _ => query_testWaitStep x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem realizes_testWait : Realizes .exact testWait
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testWait
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP,
    realizes_leP, realizes_rowProg, realizes_testWaitStep_loop] with hv
  all_goals cert_close

private theorem query_testWait (x) (s : Memory.State) : 1 ≤ memoryCost (testWait x) s := by
  unfold testWait
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testWait_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg testWait env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_testWait (fun x _ => query_testWait x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_testWaitRow : Realizes .exact testWaitRow
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testWaitRow
  realize [realizes_testWait_loop] with hv
  cert_close

private theorem query_testWaitRow (x) (s : Memory.State) : 1 ≤ memoryCost (testWaitRow x) s := by
  unfold testWaitRow
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testWaitRow_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg testWaitRow env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_testWaitRow (fun x _ => query_testWaitRow x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_solve : Realizes .exact solve
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold solve
  realize [realizes_initP_loop, realizes_fwPivot_loop, realizes_diag_loop, realizes_round_loop,
    realizes_testReqRow_loop, realizes_testWaitRow_loop] with hv
  cert_close

private theorem realizes_writeOut : Realizes .exact writeOut
    WordEncoding.encode WordEncoding.encode
    (fun w l s => Fits w 4 ∧ l.out + 1 + l.n * l.n + l.n * l.m ≤ s.frontier ∧
      l.wait + l.n * l.m ≤ s.frontier)
    (fun _ _ => 0) := by
  unfold writeOut
  realize [realizes_copy] with hv
  all_goals
    obtain ⟨h4, h5, h6⟩ := h
    have hf := hmem.frontier_fits
    first
    | exact h4.of_le (by omega)
    | exact hf.of_le (by grind)
    | exact le_trans (by grind) (Memory.frontier_le_clientState _ _)
    | grind

theorem realizes_shrinkProg : Realizes .exact shrinkProg
    WordEncoding.encode WordEncoding.encode
    (fun w q s => Fits w 4 ∧ Fits w (s.frontier + wsSize q.1 q.2) ∧
      3 + q.1 * q.1 + 4 * q.2 + q.1 * q.2 ≤ s.frontier) (fun _ _ => 0) := by
  unfold shrinkProg
  realize [realizes_allocBlock, realizes_solve, realizes_writeOut] with hv
  all_goals
    obtain ⟨h4, h5, h6⟩ := h
    first
    | exact h4
    | exact h5.of_le (by grind)
    | refine le_trans ?_ (Memory.frontier_le_clientState _ _)
      first
      | change (⟨d.1, d.2, s.frontier⟩ : Lay).out + 1 + d.1 * d.1 + d.1 * d.2 ≤
          s.frontier + wsSize d.1 d.2
        grind
      | change (⟨d.1, d.2, s.frontier⟩ : Lay).wait + d.1 * d.2 ≤ s.frontier + wsSize d.1 d.2
        grind

end Cslib.Algorithms.WordRAM.EntryRemoval
