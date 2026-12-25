/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Interpolation
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Data.List.GetD
import Std.Data.HashSet

/-!
# Extracting interpolants from resolution refutations

Feasible interpolation (`Cslib.Logic.PL.CNF.IsProof.exists_interpolant`) proves that a resolution
refutation of `A(x, y) ∧ B(x, z)` with `s` lines has an interpolant computed by a De Morgan
circuit with at most `4 s` gates. Refutations are propositions there, so the circuit is obtained
by induction rather than computed. This file computes it: `Cslib.Logic.PL.CNF.interpolantCode`
reads the lines of a refutation and writes the code of the interpolant circuit as a list of gates
(`Cslib.Circuits.Circuit.code`). It follows Pudlák's construction
[Pudlák, Theorem 1][Pudlak1997], [Krajíček, Theorem 6.1][Krajicek1997], with the justification of
each line found by search, since the refutation records only its clauses.

The shared variables are natural numbers; shared variable `i` is input wire `i` of a circuit with
`n` inputs. The lines are read from the first to the last, and line `k` gets a fixed block of gates
(four in the De Morgan basis, two in the monotone basis of `MonotoneExtraction.lean`), with the
value of the line on the block's last wire (`Cslib.Logic.PL.Interpolant.lineGatesOf`,
`Cslib.Logic.PL.Interpolant.gatesOf`, `Cslib.Logic.PL.Interpolant.outputWireOf`):

* a clause of `A` gets the constant `false`, and otherwise a clause of `B` the constant `true`;
* otherwise the earlier lines are searched (`Cslib.Logic.PL.Interpolant.findStep`) for `c₁`, `c₂`
  and `v` with `(v, true) ∈ c₁`, `(v, false) ∈ c₂` and `c₁.resolvent c₂ v` equal to the line. In
  the De Morgan basis, a resolution on an `A`-private variable gets the disjunction of the values
  of `c₁` and `c₂`, one on a `B`-private variable their conjunction, and one on a shared variable
  `xᵢ` the selector `(¬xᵢ ∧ c₁) ∨ (xᵢ ∧ c₂)`, which takes all four gates;
* a line with no justification gets the constant `false`.

Gates that compute nothing are padded with constants. The output is the wire of the first empty
line. So the code always has `4 s` gates for `s` lines, each reading only earlier gates and the
input wires of the shared variables it meets (`Cslib.Logic.PL.Interpolant.length_gates`,
`Cslib.Logic.PL.Interpolant.isCodeFrom_gates`). On a refutation whose shared variables are below
`n`, it is the code of a circuit with `4 s` gates computing an interpolant
(`Cslib.Logic.PL.CNF.IsProof.ofCode_interpolantCode`, an instance of the signature-polymorphic
`Cslib.Logic.PL.Interpolant.ofCode_gatesOf`). The proof reuses the invariant of the non-computable
construction (`Cslib.Logic.PL.CNF.IsInterpolantAt`). On a list without an empty line, the output
wire is out of range and the code does not decode.

## Main definitions

* `Cslib.Logic.PL.Interpolant.Step`: a candidate resolution step, with its premises' positions.
* `Cslib.Logic.PL.Interpolant.findStep`, `Cslib.Logic.PL.Interpolant.lineGatesOf`,
  `Cslib.Logic.PL.Interpolant.gatesOf`, `Cslib.Logic.PL.Interpolant.gatesOfImpl`,
  `Cslib.Logic.PL.Interpolant.outputWireOf`: signature- and stride-polymorphic resolution
  interpolant extraction, together with its hash-indexed compiled implementation.
* `Cslib.Logic.PL.Interpolant.lineGates`: the four De Morgan gates of one line.
* `Cslib.Logic.PL.Interpolant.gates`: the De Morgan gates of all lines.
* `Cslib.Logic.PL.CNF.interpolantCode`: the code of the interpolant circuit of a refutation.

## Main results

* `Cslib.Logic.PL.Interpolant.gatesOf_eq_gatesOfImpl`: proved `@[csimp]` replacement of
  `gatesOf` by `gatesOfImpl`.
* `Cslib.Logic.PL.Interpolant.ofCode_outputWireOf`,
  `Cslib.Logic.PL.Interpolant.ofCode_gatesOf`: signature- and stride-polymorphic soundness and
  decoding theorems for fixed-stride interpolant code builders.
* `Cslib.Logic.PL.Interpolant.length_gates`, `Cslib.Logic.PL.Interpolant.isCodeFrom_gates`: the
  code has four gates per line and is well formed.
* `Cslib.Logic.PL.CNF.IsProof.ofCode_interpolantCode`: on a refutation, the code decodes to a
  circuit with four gates per line computing an interpolant.

## References

* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/

@[expose] public section

namespace Cslib.Logic.PL

open Cslib.Circuits Cslib.Circuits.Boolean

namespace Interpolant

variable {V Y Z : Type*}

/-- A candidate resolution step: two lines with their positions, and the variable resolved on.
It justifies `left.resolvent right pivot` when `(pivot, true) ∈ left` and
`(pivot, false) ∈ right`. -/
structure Step (V : Type*) where
  /-- The premise containing the positive literal of `pivot`. -/
  left : Clause V
  /-- The position of `left` among the lines. -/
  leftIndex : ℕ
  /-- The premise containing the negative literal of `pivot`. -/
  right : Clause V
  /-- The position of `right` among the lines. -/
  rightIndex : ℕ
  /-- The variable resolved on. -/
  pivot : V

/-- Candidate resolution steps among `lines`: two lines, each with its position, and the variable
of a literal of the first. -/
def candidates (lines : List (Clause V)) : List (Step V) :=
  lines.zipIdx.flatMap fun (c₁, i₁) => lines.zipIdx.flatMap fun (c₂, i₂) =>
    c₁.map fun (v, _) => ⟨c₁, i₁, c₂, i₂, v⟩

/-- The first candidate resolution step among `lines` deriving `c`, if any. -/
def findStep [DecidableEq V] (lines : List (Clause V)) (c : Clause V) : Option (Step V) :=
  (candidates lines).find? fun t =>
    decide ((t.pivot, true) ∈ t.left ∧ (t.pivot, false) ∈ t.right ∧
      t.left.resolvent t.right t.pivot = c)

/-- Fixed-stride gates for one line `c` read after `earlier`, allocating `s` gates per line
starting at wire `n + s * earlier.length`, with each line's value on its last wire
`n + s * k + (s - 1)`. -/
def lineGatesOf {Op : Type*} [DecidableEq Y] [DecidableEq Z] (s : ℕ) (constOp : Bool → Op)
    (step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (Op × List ℕ))
    (n : ℕ) (A : CNF (ℕ ⊕ Y)) (B : CNF (ℕ ⊕ Z))
    (earlier : List (Clause (ℕ ⊕ (Y ⊕ Z)))) (c : Clause (ℕ ⊕ (Y ⊕ Z))) : List (Op × List ℕ) :=
  if c ∈ A.relabel (Sum.map id Sum.inl) then List.replicate s (constOp false, [])
  else if c ∈ B.relabel (Sum.map id Sum.inr) then List.replicate s (constOp true, [])
  else (findStep earlier c).elim (List.replicate s (constOp false, [])) fun t =>
    step (n + s * earlier.length) (n + s * t.leftIndex + (s - 1)) (n + s * t.rightIndex + (s - 1))
      t.pivot

/-- Fixed-stride gates of all lines `lines`, listed from first to last, in program order. -/
def gatesOf {Op : Type*} [DecidableEq Y] [DecidableEq Z] (s : ℕ) (constOp : Bool → Op)
    (step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (Op × List ℕ))
    (n : ℕ) (A : CNF (ℕ ⊕ Y)) (B : CNF (ℕ ⊕ Z))
    (lines : List (Clause (ℕ ⊕ (Y ⊕ Z)))) : List (Op × List ℕ) :=
  lines.zipIdx.flatMap fun (c, k) => lineGatesOf s constOp step n A B (lines.take k) c

end Interpolant

end Cslib.Logic.PL

end

public section

namespace Cslib.Logic.PL.Interpolant

/-! ### Indexed compiled implementation of `gatesOf` -/

private def findIdxRev {α : Type*} [DecidableEq α] (arr : Array α) (x : α) :
    (i : ℕ) → i ≤ arr.size → Option (Fin arr.size)
  | 0, _ => none
  | i + 1, hi =>
    have hlt : i < arr.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi
    if arr[i] = x then some ⟨i, hlt⟩ else findIdxRev arr x i (Nat.le_of_lt hlt)

private def internElem {α : Type*} [DecidableEq α] (arr : Array α) (x : α) : ℕ × Array α :=
  match findIdxRev arr x arr.size (Nat.le_refl _) with
  | some j => (j.val, arr)
  | none => (arr.size, arr.push x)

private structure InternState (Y Z : Type*) where
  ys : Array Y := #[]
  zs : Array Z := #[]

private def InternState.dec {Y Z : Type*} (st : InternState Y Z) (id : ℕ) :
    Option (ℕ ⊕ (Y ⊕ Z)) :=
  match id % 3 with
  | 0 => some (.inl (id / 3))
  | 1 => (st.ys[id / 3]?).map fun y => .inr (.inl y)
  | _ => (st.zs[id / 3]?).map fun z => .inr (.inr z)

private def internVar {Y Z : Type*} [DecidableEq Y] [DecidableEq Z] (st : InternState Y Z) :
    ℕ ⊕ (Y ⊕ Z) → ℕ × InternState Y Z
  | .inl i => (3 * i, st)
  | .inr (.inl y) =>
    let (j, ys') := internElem st.ys y
    (3 * j + 1, { st with ys := ys' })
  | .inr (.inr z) =>
    let (j, zs') := internElem st.zs z
    (3 * j + 2, { st with zs := zs' })

private def internClause {V Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (f : V → ℕ ⊕ (Y ⊕ Z)) (st : InternState Y Z) (c : Clause V) :
    Clause ℕ × InternState Y Z :=
  let (acc, st') := c.foldl (fun (acc, st) (v, b) =>
    let (id, st') := internVar st (f v)
    (acc.push (id, b), st')) (#[], st)
  (acc.toList, st')

private def internCNF {V Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (f : V → ℕ ⊕ (Y ⊕ Z)) (st : InternState Y Z) (φ : CNF V) :
    Array (Clause ℕ) × InternState Y Z :=
  φ.foldl (fun (acc, st) c =>
    let (c', st') := internClause f st c
    (acc.push c', st')) (#[], st)

private def insertKeyOnce (v : ℕ) (p : Clause ℕ) (val : ℕ)
    (m : Std.HashMap (ℕ × Clause ℕ) ℕ) (vs : Std.HashMap (Clause ℕ) (Array ℕ)) :
    Std.HashMap (ℕ × Clause ℕ) ℕ × Std.HashMap (Clause ℕ) (Array ℕ) :=
  if m.contains (v, p) then (m, vs)
  else (m.insert (v, p) val, vs.insert p ((vs.getD p #[]).push v))

private def insertSideLoop (pol : Bool) (k : ℕ) (c : Clause ℕ) :
    Clause ℕ → Std.HashSet ℕ →
    Std.HashMap (ℕ × Clause ℕ) ℕ × Std.HashMap (Clause ℕ) (Array ℕ) →
    Std.HashMap (ℕ × Clause ℕ) ℕ × Std.HashMap (Clause ℕ) (Array ℕ)
  | [], _, acc => acc
  | (v, b) :: rest, seen, (byKey, vars) =>
    if b == pol && !seen.contains v then
      insertSideLoop pol k c rest (seen.insert v)
        (insertKeyOnce v (c.filter (· ≠ (v, pol))) k byKey vars)
    else
      insertSideLoop pol k c rest seen (byKey, vars)

private structure StepIndex where
  leftByKey : Std.HashMap (ℕ × Clause ℕ) ℕ := ∅
  leftVars : Std.HashMap (Clause ℕ) (Array ℕ) := ∅
  rightByKey : Std.HashMap (ℕ × Clause ℕ) ℕ := ∅
  rightVars : Std.HashMap (Clause ℕ) (Array ℕ) := ∅

private def StepIndex.insert (idx : StepIndex) (k : ℕ) (c : Clause ℕ) : StepIndex :=
  let (lb, lv) := insertSideLoop true k c c ∅ (idx.leftByKey, idx.leftVars)
  let (rb, rv) := insertSideLoop false k c c ∅ (idx.rightByKey, idx.rightVars)
  ⟨lb, lv, rb, rv⟩

private def candLt (a b : ℕ × ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)

private def pickBetter (best : Option (ℕ × ℕ × ℕ)) (cand : ℕ × ℕ × ℕ) :
    Option (ℕ × ℕ × ℕ) :=
  match best with
  | none => some cand
  | some cur => if candLt cand cur then some cand else some cur

private def findBestSplit (idx : StepIndex) (p₁ p₂ : Clause ℕ)
    (best : Option (ℕ × ℕ × ℕ)) : Option (ℕ × ℕ × ℕ) :=
  let vs₁ := idx.leftVars.getD p₁ #[]
  let vs₂ := idx.rightVars.getD p₂ #[]
  let scan (vs : Array ℕ) :=
    vs.foldl (fun acc v =>
      match idx.leftByKey[(v, p₁)]?, idx.rightByKey[(v, p₂)]? with
      | some i₁, some i₂ => pickBetter acc (i₁, i₂, v)
      | _, _ => acc) best
  if vs₁.size ≤ vs₂.size then scan vs₁ else scan vs₂

private def StepIndex.findBest (idx : StepIndex) (c : Clause ℕ) : Option (ℕ × ℕ × ℕ) :=
  (List.range (c.length + 1)).foldl (fun acc r =>
    findBestSplit idx (c.take r) (c.drop r) acc) none

private def lineGatesFast {Y Z Op : Type*} (s : ℕ) (constOp : Bool → Op)
    (step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (Op × List ℕ))
    (n : ℕ) (st : InternState Y Z) (setA setB : Std.HashSet (Clause ℕ))
    (k : ℕ) (idx : StepIndex) (c : Clause ℕ) : List (Op × List ℕ) :=
  if setA.contains c then List.replicate s (constOp false, [])
  else if setB.contains c then List.replicate s (constOp true, [])
  else
    match idx.findBest c with
    | none => List.replicate s (constOp false, [])
    | some (i₁, i₂, v) =>
      match st.dec v with
      | none => List.replicate s (constOp false, [])
      | some origV =>
        step (n + s * k) (n + s * i₁ + (s - 1)) (n + s * i₂ + (s - 1)) origV

private def gatesLoop {Y Z Op : Type*} (s : ℕ) (constOp : Bool → Op)
    (step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (Op × List ℕ))
    (n : ℕ) (st : InternState Y Z)
    (setA setB : Std.HashSet (Clause ℕ)) (encLines : Array (Clause ℕ))
    (k : ℕ) (idx : StepIndex) (acc : Array (Op × List ℕ)) : List (Op × List ℕ) :=
  if hk : k < encLines.size then
    let c := encLines[k]
    let lg := lineGatesFast s constOp step n st setA setB k idx c
    gatesLoop s constOp step n st setA setB encLines (k + 1) (idx.insert k c) (acc ++ lg)
  else acc.toList
termination_by encLines.size - k

/-- Hash-indexed compiled implementation of `gatesOf`. Interns variables to `ℕ` once, stores
`A.relabel` and `B.relabel` in hash sets, and indexes earlier clauses incrementally by pivot
variable and left/right residuals while preserving the exact first-match order of `findStep`. -/
def gatesOfImpl {Y Z Op : Type*} [DecidableEq Y] [DecidableEq Z] (s : ℕ) (constOp : Bool → Op)
    (step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (Op × List ℕ))
    (n : ℕ) (A : CNF (ℕ ⊕ Y)) (B : CNF (ℕ ⊕ Z))
    (lines : List (Clause (ℕ ⊕ (Y ⊕ Z)))) : List (Op × List ℕ) :=
  let (encA, st₁) := internCNF (Sum.map id Sum.inl) {} A
  let (encB, st₂) := internCNF (Sum.map id Sum.inr) st₁ B
  let (encLines, st₃) := internCNF id st₂ lines
  let setA := encA.foldl (fun acc c => acc.insert c) ∅
  let setB := encB.foldl (fun acc c => acc.insert c) ∅
  gatesLoop s constOp step n st₃ setA setB encLines 0 {} #[]

/-! #### Equivalence proofs for `gatesOfImpl` -/

private def InternState.Valid {Y Z : Type*} (st : InternState Y Z) : Prop :=
  st.ys.toList.Nodup ∧ st.zs.toList.Nodup

private def InternState.Le {Y Z : Type*} (st₁ st₂ : InternState Y Z) : Prop :=
  st₁.ys.toList <+: st₂.ys.toList ∧ st₁.zs.toList <+: st₂.zs.toList

private def EncClause {Y Z : Type*} (st : InternState Y Z) (c' : Clause ℕ)
    (c : Clause (ℕ ⊕ (Y ⊕ Z))) : Prop :=
  List.Forall₂ (fun (id, b₁) (v, b₂) => st.dec id = some v ∧ b₁ = b₂) c' c

private theorem findIdxRev_some {α : Type*} [DecidableEq α] {arr : Array α} {x : α} :
    ∀ {k : ℕ} (hk : k ≤ arr.size) {j : Fin arr.size},
      findIdxRev arr x k hk = some j → arr[j] = x
  | 0, _, _, h => by simp [findIdxRev] at h
  | k + 1, hk, j, h => by
    simp only [findIdxRev] at h
    split at h
    · cases h; assumption
    · exact findIdxRev_some _ h

private theorem findIdxRev_none {α : Type*} [DecidableEq α] {arr : Array α} {x : α} :
    ∀ {k : ℕ} (hk : k ≤ arr.size),
      findIdxRev arr x k hk = none → ∀ j (hj : j < k), arr[j]'(Nat.lt_of_lt_of_le hj hk) ≠ x
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk, h, j, hj => by
    simp only [findIdxRev] at h
    split at h
    · cases h
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
      · exact findIdxRev_none _ h j hlt
      · assumption

private theorem internElem_spec {α : Type*} [DecidableEq α] {arr : Array α} {x : α}
    (hnd : arr.toList.Nodup) :
    let r := internElem arr x
    arr.toList <+: r.2.toList ∧ r.2.toList.Nodup ∧ r.2[r.1]? = some x := by
  unfold internElem
  cases hfind : findIdxRev arr x arr.size (Nat.le_refl _) with
  | some j =>
    exact ⟨List.prefix_rfl, hnd, by
      rw [Array.getElem?_eq_getElem j.isLt]
      exact congrArg some (findIdxRev_some _ hfind)⟩
  | none =>
    have hx : x ∉ arr.toList := fun hmem => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
      exact findIdxRev_none _ hfind j (by simpa using hj) rfl
    refine ⟨by simp, ?_, ?_⟩
    · simp only [Array.toList_push, List.nodup_append, hnd, List.nodup_singleton,
        List.mem_singleton, true_and]
      intro a ha b hb heq
      rw [hb] at heq
      exact hx (heq ▸ ha)
    · rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq]

private theorem getElem?_eq_of_prefix {α : Type*} {a b : Array α} {i : ℕ} {x : α}
    (hp : a.toList <+: b.toList) (h : a[i]? = some x) : b[i]? = some x := by
  obtain ⟨t, ht⟩ := hp
  have hi : i < a.size := (Array.getElem?_eq_some_iff.1 h).1
  have h1 : a.toList[i]? = some x := by simpa [Array.getElem?_toList] using h
  rw [← Array.getElem?_toList, ← ht, List.getElem?_append_left (by simpa using hi), h1]

private theorem InternState.dec_mono {Y Z : Type*} {st₁ st₂ : InternState Y Z}
    (hle : st₁.Le st₂) {vid : ℕ} {v : ℕ ⊕ (Y ⊕ Z)} (h : st₁.dec vid = some v) :
    st₂.dec vid = some v := by
  unfold InternState.dec at h ⊢
  have hm : vid % 3 = 0 ∨ vid % 3 = 1 ∨ vid % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;> simp only [hm] at h ⊢
  · exact h
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [getElem?_eq_of_prefix hle.1 hy]
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [getElem?_eq_of_prefix hle.2 hz]

private theorem nodup_getElem?_inj {α : Type*} {a : Array α} (hnd : a.toList.Nodup)
    {i j : ℕ} {x : α} (hi : a[i]? = some x) (hj : a[j]? = some x) : i = j := by
  obtain ⟨hlt₁, he₁⟩ := Array.getElem?_eq_some_iff.1 hi
  obtain ⟨hlt₂, he₂⟩ := Array.getElem?_eq_some_iff.1 hj
  exact (List.Nodup.getElem_inj_iff hnd (i := i) (j := j)
    (hi := by simpa using hlt₁) (hj := by simpa using hlt₂)).1 (by
    simpa [Array.getElem_toList] using he₁.trans he₂.symm)

private theorem InternState.dec_inj {Y Z : Type*} {st : InternState Y Z} (hv : st.Valid)
    {id₁ id₂ : ℕ} {v : ℕ ⊕ (Y ⊕ Z)} (h₁ : st.dec id₁ = some v) (h₂ : st.dec id₂ = some v) :
    id₁ = id₂ := by
  unfold InternState.dec at h₁ h₂
  have hm₁ : id₁ % 3 = 0 ∨ id₁ % 3 = 1 ∨ id₁ % 3 = 2 := by omega
  have hm₂ : id₂ % 3 = 0 ∨ id₂ % 3 = 1 ∨ id₂ % 3 = 2 := by omega
  rcases hm₁ with hm₁ | hm₁ | hm₁ <;> rcases hm₂ with hm₂ | hm₂ | hm₂ <;>
    simp only [hm₁, hm₂, Option.map_eq_some_iff] at h₁ h₂
  · have := Sum.inl.inj (Option.some.inj (h₁.trans h₂.symm))
    omega
  · rcases h₂ with ⟨_, _, h⟩
    exact absurd ((Option.some.inj h₁).trans h.symm) (by simp)
  · rcases h₂ with ⟨_, _, h⟩
    exact absurd ((Option.some.inj h₁).trans h.symm) (by simp)
  · rcases h₁ with ⟨_, _, h⟩
    exact absurd (h.trans (Option.some.inj h₂).symm) (by simp)
  · rcases h₁ with ⟨_, hy₁, rfl⟩
    rcases h₂ with ⟨_, hy₂, h⟩
    cases h
    have := nodup_getElem?_inj hv.1 hy₁ hy₂
    omega
  · rcases h₁ with ⟨_, _, h₁⟩
    rcases h₂ with ⟨_, _, h₂⟩
    exact absurd (h₁.trans h₂.symm) (by simp)
  · rcases h₁ with ⟨_, _, h⟩
    exact absurd (h.trans (Option.some.inj h₂).symm) (by simp)
  · rcases h₁ with ⟨_, _, h₁⟩
    rcases h₂ with ⟨_, _, h₂⟩
    exact absurd (h₁.trans h₂.symm) (by simp)
  · rcases h₁ with ⟨_, hz₁, rfl⟩
    rcases h₂ with ⟨_, hz₂, h⟩
    cases h
    have := nodup_getElem?_inj hv.2 hz₁ hz₂
    omega

private theorem internVar_spec {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    {st : InternState Y Z} (hv : st.Valid) (v : ℕ ⊕ (Y ⊕ Z)) :
    let r := internVar st v
    r.2.Valid ∧ st.Le r.2 ∧ r.2.dec r.1 = some v := by
  rcases v with i | y | z
  · exact ⟨hv, ⟨List.prefix_rfl, List.prefix_rfl⟩, by simp [internVar, InternState.dec]⟩
  · obtain ⟨hp, hnd, hget⟩ := internElem_spec (x := y) hv.1
    exact ⟨⟨hnd, hv.2⟩, ⟨hp, List.prefix_rfl⟩, by
      simp [internVar, InternState.dec, show ∀ k, (3 * k + 1) % 3 = 1 by omega,
        show ∀ k, (3 * k + 1) / 3 = k by omega, hget]⟩
  · obtain ⟨hp, hnd, hget⟩ := internElem_spec (x := z) hv.2
    exact ⟨⟨hv.1, hnd⟩, ⟨List.prefix_rfl, hp⟩, by
      simp [internVar, InternState.dec, show ∀ k, (3 * k + 2) % 3 = 2 by omega,
        show ∀ k, (3 * k + 2) / 3 = k by omega, hget]⟩

private theorem EncClause.mono {Y Z : Type*} {st₁ st₂ : InternState Y Z} (hle : st₁.Le st₂)
    {c' : Clause ℕ} {c : Clause (ℕ ⊕ (Y ⊕ Z))} (h : EncClause st₁ c' c) : EncClause st₂ c' c :=
  h.imp fun _ _ ⟨hd, hb⟩ => ⟨InternState.dec_mono hle hd, hb⟩

private theorem EncClause.eq_iff {Y Z : Type*} {st : InternState Y Z} (hv : st.Valid)
    {c₁' c₂' : Clause ℕ} {c₁ c₂ : Clause (ℕ ⊕ (Y ⊕ Z))}
    (h₁ : EncClause st c₁' c₁) (h₂ : EncClause st c₂' c₂) : c₁' = c₂' ↔ c₁ = c₂ := by
  induction h₁ generalizing c₂' c₂ with
  | nil => cases h₂ <;> simp
  | @cons a₁ b₁ _ _ hx₁ _ ih =>
    cases h₂ with
    | nil => simp
    | @cons a₂ b₂ _ _ hx₂ ht₂ =>
      rcases a₁ with ⟨id₁, p₁⟩; rcases b₁ with ⟨v₁, q₁⟩
      rcases a₂ with ⟨id₂, p₂⟩; rcases b₂ with ⟨v₂, q₂⟩
      simp only [List.cons.injEq, Prod.mk.injEq, ih ht₂]
      exact ⟨fun ⟨⟨hid, hb⟩, h⟩ => ⟨⟨Option.some.inj (hx₁.1.symm.trans (hid ▸ hx₂.1)),
          hx₁.2.symm.trans (hb.trans hx₂.2)⟩, h⟩,
        fun ⟨⟨hveq, hb⟩, h⟩ => ⟨⟨InternState.dec_inj hv hx₁.1 (hveq ▸ hx₂.1),
          hx₁.2.trans (hb.trans hx₂.2.symm)⟩, h⟩⟩

private theorem EncClause.mem_iff {Y Z : Type*} {st : InternState Y Z} (hv : st.Valid)
    {c' : Clause ℕ} {c : Clause (ℕ ⊕ (Y ⊕ Z))} (hc : EncClause st c' c)
    {vid : ℕ} {v : ℕ ⊕ (Y ⊕ Z)} (hid : st.dec vid = some v) (b : Bool) :
    (vid, b) ∈ c' ↔ (v, b) ∈ c := by
  induction hc with
  | nil => simp
  | @cons a x _ _ hx _ ih =>
    rcases a with ⟨id', p⟩; rcases x with ⟨v', q⟩
    simp only [List.mem_cons, Prod.mk.injEq, ih]
    exact ⟨fun h => h.imp (fun ⟨hi, hb⟩ => ⟨Option.some.inj (hid.symm.trans (hi ▸ hx.1)),
        hb.trans hx.2⟩) id,
      fun h => h.imp (fun ⟨hveq, hb⟩ => ⟨InternState.dec_inj hv hid (hveq ▸ hx.1),
        hb.trans hx.2.symm⟩) id⟩

private theorem EncClause.dec_of_mem_left {Y Z : Type*} {st : InternState Y Z}
    {c' : Clause ℕ} {c : Clause (ℕ ⊕ (Y ⊕ Z))} (hc : EncClause st c' c)
    {vid : ℕ} {b : Bool} (hmem : (vid, b) ∈ c') : ∃ v, st.dec vid = some v := by
  obtain ⟨pos, hpos, hlit⟩ := List.getElem_of_mem hmem
  exact ⟨(c[pos]'(hc.length_eq ▸ hpos)).1,
    by simpa [hlit] using (hc.get hpos (hc.length_eq ▸ hpos)).1⟩

private theorem EncClause.enc_of_mem_right {Y Z : Type*} {st : InternState Y Z}
    {c' : Clause ℕ} {c : Clause (ℕ ⊕ (Y ⊕ Z))} (hc : EncClause st c' c)
    {v : ℕ ⊕ (Y ⊕ Z)} {b : Bool} (hmem : (v, b) ∈ c) : ∃ vid, st.dec vid = some v := by
  obtain ⟨pos, hpos, hlit⟩ := List.getElem_of_mem hmem
  exact ⟨(c'[pos]'(hc.length_eq.symm ▸ hpos)).1,
    by simpa [hlit] using (hc.get (hc.length_eq.symm ▸ hpos) hpos).1⟩

private theorem EncClause.filter_ne {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    {st : InternState Y Z} (hv : st.Valid) {c' : Clause ℕ} {c : Clause (ℕ ⊕ (Y ⊕ Z))}
    (hc : EncClause st c' c) {vid : ℕ} {v : ℕ ⊕ (Y ⊕ Z)} (hid : st.dec vid = some v) (b : Bool) :
    EncClause st (c'.filter (· ≠ (vid, b))) (c.filter (· ≠ (v, b))) := by
  induction hc with
  | nil => exact .nil
  | @cons l' l _ _ hx _ ih =>
    have hiff : l' ≠ (vid, b) ↔ l ≠ (v, b) := by
      rcases l' with ⟨id', b'⟩; rcases l with ⟨v', b''⟩
      simp only [ne_eq, Prod.mk.injEq, not_and]
      exact ⟨fun h hveq hb => h (InternState.dec_inj hv hx.1 (hveq ▸ hid)) (hx.2.trans hb),
        fun h hid' hb => h (Option.some.inj (hx.1.symm.trans (hid' ▸ hid))) (hx.2.symm.trans hb)⟩
    simp only [List.filter_cons, decide_eq_true_iff]
    by_cases h : l' ≠ (vid, b)
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]; exact .cons hx ih
    · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h)]; exact ih

private theorem internClause_spec {V Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (f : V → ℕ ⊕ (Y ⊕ Z)) {st : InternState Y Z} (hv : st.Valid) (c : Clause V) :
    let r := internClause f st c
    r.2.Valid ∧ st.Le r.2 ∧ EncClause r.2 r.1 (c.relabel f) := by
  suffices h : ∀ (l : Clause V) (acc : Array (Literal ℕ)) (pre : Clause (ℕ ⊕ (Y ⊕ Z)))
      (st : InternState Y Z), st.Valid → EncClause st acc.toList pre →
      let r := l.foldl (fun (acc, st) (v, b) =>
        let (vid, st') := internVar st (f v)
        (acc.push (vid, b), st')) (acc, st)
      r.2.Valid ∧ st.Le r.2 ∧ EncClause r.2 r.1.toList (pre ++ l.relabel f) by
    simpa [internClause] using h c #[] [] st hv .nil
  intro l
  induction l with
  | nil =>
    intro acc pre st hv hpre
    exact ⟨hv, ⟨List.prefix_rfl, List.prefix_rfl⟩, by simpa [Clause.relabel] using hpre⟩
  | cons x l ih =>
    intro acc pre st hv hpre
    rcases x with ⟨v, b⟩
    obtain ⟨hv₁, hle₁, hdec₁⟩ := internVar_spec hv (f v)
    have hpre₁ : EncClause (internVar st (f v)).2
        (acc.push ((internVar st (f v)).1, b)).toList (pre ++ [(f v, b)]) := by
      rw [Array.toList_push]
      exact List.rel_append (hpre.mono hle₁) (.cons ⟨hdec₁, rfl⟩ .nil)
    obtain ⟨hv₂, hle₂, henc⟩ := ih _ _ _ hv₁ hpre₁
    refine ⟨hv₂, ⟨hle₁.1.trans hle₂.1, hle₁.2.trans hle₂.2⟩, ?_⟩
    simpa [Clause.relabel, List.append_assoc] using henc

private theorem internCNF_spec {V Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (f : V → ℕ ⊕ (Y ⊕ Z)) {st : InternState Y Z} (hv : st.Valid) (φ : CNF V) :
    let r := internCNF f st φ
    r.2.Valid ∧ st.Le r.2 ∧ List.Forall₂ (EncClause r.2) r.1.toList (φ.relabel f) := by
  suffices h : ∀ (l : CNF V) (acc : Array (Clause ℕ)) (pre : CNF (ℕ ⊕ (Y ⊕ Z)))
      (st : InternState Y Z), st.Valid → List.Forall₂ (EncClause st) acc.toList pre →
      let r := l.foldl (fun (acc, st) c =>
        let (c', st') := internClause f st c
        (acc.push c', st')) (acc, st)
      r.2.Valid ∧ st.Le r.2 ∧ List.Forall₂ (EncClause r.2) r.1.toList (pre ++ l.relabel f) by
    simpa [internCNF] using h φ #[] [] st hv .nil
  intro l
  induction l with
  | nil =>
    intro acc pre st hv hpre
    exact ⟨hv, ⟨List.prefix_rfl, List.prefix_rfl⟩, by simpa [CNF.relabel] using hpre⟩
  | cons c l ih =>
    intro acc pre st hv hpre
    obtain ⟨hv₁, hle₁, hc₁⟩ := internClause_spec f hv c
    have hpre₁ : List.Forall₂ (EncClause (internClause f st c).2)
        (acc.push (internClause f st c).1).toList (pre ++ [c.relabel f]) := by
      rw [Array.toList_push]
      exact List.rel_append (hpre.imp fun _ _ h => EncClause.mono hle₁ h) (.cons hc₁ .nil)
    obtain ⟨hv₂, hle₂, henc⟩ := ih _ _ _ hv₁ hpre₁
    refine ⟨hv₂, ⟨hle₁.1.trans hle₂.1, hle₁.2.trans hle₂.2⟩, ?_⟩
    simpa [CNF.relabel, List.append_assoc] using henc

private theorem contains_setOfArray {α : Type*} [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α] (arr : Array α) (x : α) :
    (arr.foldl (fun acc c => acc.insert c) (∅ : Std.HashSet α)).contains x = true ↔
      x ∈ arr.toList := by
  rw [← Array.foldl_toList,
    ← (Std.HashSet.insertMany_list_equiv_foldl (m := (∅ : Std.HashSet α))
      (l := arr.toList)).contains_eq,
    Std.HashSet.contains_insertMany_list]
  simp

private theorem resolvent_pivot_unique {V : Type*} [DecidableEq V] {c₁ c₂ : Clause V} {v₁ v₂ : V}
    (h₁ : (v₁, true) ∈ c₁) (heq : c₁.resolvent c₂ v₁ = c₁.resolvent c₂ v₂) : v₁ = v₂ := by
  by_contra hne
  have hc : (c₁.filter (· ≠ (v₁, true))).count (v₁, true) = c₁.count (v₁, true) := by
    simpa [Clause.resolvent, List.count_filter, hne] using congrArg (List.count (v₁, true)) heq
  rw [List.count_eq_zero.2 (by simp), eq_comm, List.count_eq_zero] at hc
  exact hc h₁

private def IsValidCand {V : Type*} [DecidableEq V] (earlier : List (Clause V)) (c : Clause V)
    (i₁ i₂ : ℕ) (v : V) : Prop :=
  ∃ (h₁ : i₁ < earlier.length) (h₂ : i₂ < earlier.length),
    (v, true) ∈ earlier[i₁] ∧ (v, false) ∈ earlier[i₂] ∧
    earlier[i₁].resolvent earlier[i₂] v = c

private def CandLe (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≤ b.2.1)

private theorem candLt_iff {a b : ℕ × ℕ × ℕ} :
    candLt a b = true ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1) := by
  simp [candLt, Bool.or_eq_true, Bool.and_eq_true]

private theorem candLe_of_candLt {a b : ℕ × ℕ × ℕ} (h : candLt a b = true) : CandLe a b := by
  rcases candLt_iff.1 h with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, Nat.le_of_lt h2⟩

private theorem candLe_of_not_candLt {a b : ℕ × ℕ × ℕ} (h : candLt a b = false) : CandLe b a := by
  have h' : ¬ (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1)) :=
    fun hc => by rw [candLt_iff.2 hc] at h; cases h
  by_cases h1 : b.1 < a.1
  · exact Or.inl h1
  · exact Or.inr ⟨by omega, by omega⟩

private theorem candLe_trans {a b c : ℕ × ℕ × ℕ} (h₁ : CandLe a b) (h₂ : CandLe b c) :
    CandLe a c := by
  rcases h₁ with _ | ⟨_, _⟩ <;> rcases h₂ with _ | ⟨_, _⟩
  all_goals first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩

private theorem candLe_antisymm_pair {a b : ℕ × ℕ × ℕ} (h₁ : CandLe a b) (h₂ : CandLe b a) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 := by
  rcases h₁ with _ | ⟨_, _⟩ <;> rcases h₂ with _ | ⟨_, _⟩ <;> exact ⟨by omega, by omega⟩

private def StepIndex.SideInv (pol : Bool) (earlier : List (Clause ℕ))
    (byKey : Std.HashMap (ℕ × Clause ℕ) ℕ) (vars : Std.HashMap (Clause ℕ) (Array ℕ)) : Prop :=
  (∀ v p i, byKey[(v, p)]? = some i →
    ∃ (hi : i < earlier.length),
      (v, pol) ∈ earlier[i] ∧ earlier[i].filter (· ≠ (v, pol)) = p ∧
      v ∈ (vars.getD p #[]).toList) ∧
  (∀ (i : ℕ) (hi : i < earlier.length) (v : ℕ),
    (v, pol) ∈ earlier[i] →
    let p := earlier[i].filter (· ≠ (v, pol))
    ∃ i', byKey[(v, p)]? = some i' ∧ v ∈ (vars.getD p #[]).toList ∧ i' ≤ i)

private def StepIndex.Inv (earlier : List (Clause ℕ)) (idx : StepIndex) : Prop :=
  StepIndex.SideInv true earlier idx.leftByKey idx.leftVars ∧
  StepIndex.SideInv false earlier idx.rightByKey idx.rightVars

private theorem insertKeyOnce_spec (v : ℕ) (p : Clause ℕ) (val : ℕ)
    (m : Std.HashMap (ℕ × Clause ℕ) ℕ) (vs : Std.HashMap (Clause ℕ) (Array ℕ)) :
    let r := insertKeyOnce v p val m vs
    (∀ (w : ℕ) (q : Clause ℕ) (u : ℕ), r.1[(w, q)]? = some u →
      m[(w, q)]? = some u ∨ (w = v ∧ q = p ∧ u = val ∧ v ∈ (r.2.getD p #[]).toList)) ∧
    (∀ (w : ℕ) (q : Clause ℕ) (u : ℕ), m[(w, q)]? = some u → r.1[(w, q)]? = some u) ∧
    (∀ (q : Clause ℕ) (w : ℕ), w ∈ (vs.getD q #[]).toList → w ∈ (r.2.getD q #[]).toList) ∧
    ((∃ u, m[(v, p)]? = some u ∧ r.1[(v, p)]? = some u) ∨
      (r.1[(v, p)]? = some val ∧ v ∈ (r.2.getD p #[]).toList)) := by
  unfold insertKeyOnce
  by_cases hmem : m.contains (v, p) = true
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1
      (Std.HashMap.contains_eq_isSome_getElem?.symm.trans hmem)
    rw [ite_eq_left hmem]
    exact ⟨fun _ _ _ => Or.inl, fun _ _ _ => id, fun _ _ => id, Or.inl ⟨u, hu, hu⟩⟩
  · rw [ite_eq_right hmem]
    have hnone := Std.HashMap.getElem?_eq_none_of_contains_eq_false (Bool.eq_false_iff.2 hmem)
    refine ⟨fun w q u hg => ?_, fun w q u hg => ?_, fun q w hw => ?_, Or.inr ⟨by simp, by simp⟩⟩
    · rcases eq_or_ne (v, p) (w, q) with heq | hne
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inr ⟨rfl, rfl, by simpa using hg.symm, by simp⟩
      · exact Or.inl (by simpa [Std.HashMap.getElem?_insert, hne] using hg)
    · have hne : (v, p) ≠ (w, q) := fun h => Option.some_ne_none _ (hg.symm.trans (h ▸ hnone))
      simpa [Std.HashMap.getElem?_insert, hne] using hg
    · rcases eq_or_ne p q with rfl | hq
      exacts [by simp [hw], by simpa [Std.HashMap.getD_insert, hq] using hw]

private def SideStepInv (pol : Bool) (earlier : List (Clause ℕ)) (c : Clause ℕ)
    (seen : Std.HashSet ℕ) (byKey : Std.HashMap (ℕ × Clause ℕ) ℕ)
    (vars : Std.HashMap (Clause ℕ) (Array ℕ)) : Prop :=
  (∀ v p i, byKey[(v, p)]? = some i →
    ∃ (hi : i < (earlier ++ [c]).length),
      (v, pol) ∈ (earlier ++ [c])[i] ∧ (earlier ++ [c])[i].filter (· ≠ (v, pol)) = p ∧
      v ∈ (vars.getD p #[]).toList) ∧
  (∀ (i : ℕ) (hi : i < earlier.length) (v : ℕ),
    (v, pol) ∈ earlier[i] →
    let p := earlier[i].filter (· ≠ (v, pol))
    ∃ i', byKey[(v, p)]? = some i' ∧ v ∈ (vars.getD p #[]).toList ∧ i' ≤ i) ∧
  (∀ v, seen.contains v = true → (v, pol) ∈ c →
    let p := c.filter (· ≠ (v, pol))
    ∃ i', byKey[(v, p)]? = some i' ∧ v ∈ (vars.getD p #[]).toList ∧ i' ≤ earlier.length)

private theorem insertSideLoop_inv (pol : Bool) {earlier : List (Clause ℕ)} {c : Clause ℕ} :
    ∀ (rest : Clause ℕ), (∀ l ∈ rest, l ∈ c) →
      ∀ (seen : Std.HashSet ℕ)
      (byKey : Std.HashMap (ℕ × Clause ℕ) ℕ) (vars : Std.HashMap (Clause ℕ) (Array ℕ)),
      SideStepInv pol earlier c seen byKey vars →
      let r := insertSideLoop pol earlier.length c rest seen (byKey, vars)
      (∀ v p i, r.1[(v, p)]? = some i →
        ∃ (hi : i < (earlier ++ [c]).length),
          (v, pol) ∈ (earlier ++ [c])[i] ∧
          (earlier ++ [c])[i].filter (· ≠ (v, pol)) = p ∧ v ∈ (r.2.getD p #[]).toList) ∧
      (∀ (i : ℕ) (hi : i < earlier.length) (v : ℕ),
        (v, pol) ∈ earlier[i] →
        let p := earlier[i].filter (· ≠ (v, pol))
        ∃ i', r.1[(v, p)]? = some i' ∧ v ∈ (r.2.getD p #[]).toList ∧ i' ≤ i) ∧
      (∀ v, (seen.contains v = true ∨ (v, pol) ∈ rest) → (v, pol) ∈ c →
        let p := c.filter (· ≠ (v, pol))
        ∃ i', r.1[(v, p)]? = some i' ∧ v ∈ (r.2.getD p #[]).toList ∧ i' ≤ earlier.length)
  | [], _, _, _, _, hinv => ⟨hinv.1, hinv.2.1, fun v hv hc =>
      hinv.2.2 v (hv.resolve_right (by simp)) hc⟩
  | (v, b) :: rest, hsub, seen, byKey, vars, hinv => by
    have hsub' : ∀ l ∈ rest, l ∈ c := fun l hl => hsub l (List.mem_cons_of_mem _ hl)
    simp only [insertSideLoop]
    by_cases hcond : (b == pol && !seen.contains v) = true
    · rw [ite_eq_left hcond]
      obtain ⟨rfl, _⟩ : b = pol ∧ _ := by simpa [Bool.and_eq_true, beq_iff_eq] using hcond
      set p := c.filter (· ≠ (v, b))
      set r := insertKeyOnce v p earlier.length byKey vars
      obtain ⟨hcases, hpres, hpush, hnew⟩ := insertKeyOnce_spec v p earlier.length byKey vars
      have hinv' : SideStepInv b earlier c (seen.insert v) r.1 r.2 :=
        ⟨fun w q i hg => by
            rcases hcases w q i hg with hold | ⟨rfl, rfl, rfl, hvin⟩
            · obtain ⟨hi, hw', hf', hwi⟩ := hinv.1 w q i hold
              exact ⟨hi, hw', hf', hpush _ _ hwi⟩
            · exact ⟨by simp, by simpa using hsub (w, b) List.mem_cons_self, by simp [p], hvin⟩,
          fun i hi w hw => let ⟨i', hg, hvin, hle⟩ := hinv.2.1 i hi w hw
            ⟨i', hpres _ _ _ hg, hpush _ _ hvin, hle⟩,
          fun w hws hw => by
            rcases (by simpa [Std.HashSet.contains_insert] using hws : v = w ∨ _) with rfl | hws
            · rcases hnew with ⟨i', hold, hnow⟩ | ⟨hnow, hvin⟩
              · obtain ⟨hi', _, _, hvin⟩ := hinv.1 v p i' hold
                exact ⟨i', hnow, hpush _ _ hvin, by simp at hi'; omega⟩
              · exact ⟨earlier.length, hnow, hvin, Nat.le_refl _⟩
            · obtain ⟨i', hg, hvin, hle⟩ := hinv.2.2 w hws hw
              exact ⟨i', hpres _ _ _ hg, hpush _ _ hvin, hle⟩⟩
      obtain ⟨h1, h2, h3⟩ := insertSideLoop_inv b rest hsub' (seen.insert v) _ _ hinv'
      refine ⟨h1, h2, fun w hw => h3 w ?_⟩
      simp only [Std.HashSet.contains_insert, List.mem_cons, Prod.mk.injEq, and_true,
        Bool.or_eq_true, beq_iff_eq] at hw ⊢
      rcases hw with hs | rfl | hr
      exacts [Or.inl (Or.inr hs), Or.inl (Or.inl rfl), Or.inr hr]
    · rw [ite_eq_right hcond]
      obtain ⟨h1, h2, h3⟩ := insertSideLoop_inv pol rest hsub' seen byKey vars hinv
      refine ⟨h1, h2, fun w hw => h3 w (hw.elim Or.inl fun hcons => (List.mem_cons.1 hcons).elim
        (fun heq => Or.inl (by
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          cases hs' : seen.contains w <;> simp_all)) Or.inr)⟩

private theorem StepIndex.SideInv.insert {pol : Bool} {earlier : List (Clause ℕ)}
    {byKey : Std.HashMap (ℕ × Clause ℕ) ℕ} {vars : Std.HashMap (Clause ℕ) (Array ℕ)}
    (hinv : StepIndex.SideInv pol earlier byKey vars) (c : Clause ℕ) :
    let r := insertSideLoop pol earlier.length c c ∅ (byKey, vars)
    StepIndex.SideInv pol (earlier ++ [c]) r.1 r.2 := by
  have h0 : SideStepInv pol earlier c ∅ byKey vars :=
    ⟨fun v p i hg =>
      let ⟨hi, hv, hf, hvi⟩ := hinv.1 v p i hg
      ⟨by simpa using Nat.lt_succ_of_lt hi, by simpa [List.getElem_append_left hi] using hv,
        by simpa [List.getElem_append_left hi] using hf, hvi⟩,
    hinv.2, fun _ hs => by simp at hs⟩
  have h := insertSideLoop_inv pol c (fun _ h => h) ∅ byKey vars h0
  refine ⟨h.1, fun i hi v hv => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
  · simp only [List.getElem_append_left hlt] at hv ⊢
    exact h.2.1 i hlt v hv
  · simp only [List.getElem_concat_length] at hv ⊢
    exact h.2.2 v (Or.inr hv) hv

private theorem StepIndex.Inv.insert {earlier : List (Clause ℕ)} {idx : StepIndex}
    (hinv : idx.Inv earlier) (c : Clause ℕ) :
    (idx.insert earlier.length c).Inv (earlier ++ [c]) :=
  ⟨hinv.1.insert c, hinv.2.insert c⟩

private theorem pickBetter_sound {P : ℕ × ℕ × ℕ → Prop}
    {best : Option (ℕ × ℕ × ℕ)} {cand : ℕ × ℕ × ℕ}
    (hb : ∀ x, best = some x → P x) (hc : P cand) :
    ∀ x, pickBetter best cand = some x → P x := by
  cases best with
  | none => intro x hx; cases hx; exact hc
  | some cur =>
    intro x hx; unfold pickBetter at hx
    cases hlt : candLt cand cur
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hx; cases hx; exact hb cur rfl
    · simp only [hlt, ↓reduceIte] at hx; cases hx; exact hc

private theorem pickBetter_le_right (best : Option (ℕ × ℕ × ℕ)) (cand : ℕ × ℕ × ℕ) :
    ∃ x, pickBetter best cand = some x ∧ CandLe x cand := by
  cases best with
  | none => exact ⟨cand, rfl, Or.inr ⟨rfl, Nat.le_refl _⟩⟩
  | some cur =>
    unfold pickBetter
    cases hlt : candLt cand cur with
    | true => exact ⟨cand, by simp [hlt], Or.inr ⟨rfl, Nat.le_refl _⟩⟩
    | false => exact ⟨cur, by simp [hlt], candLe_of_not_candLt hlt⟩

private theorem pickBetter_le_left {best : Option (ℕ × ℕ × ℕ)} {x cand : ℕ × ℕ × ℕ}
    (hb : best = some x) : ∃ y, pickBetter best cand = some y ∧ CandLe y x := by
  subst hb; unfold pickBetter
  cases hlt : candLt cand x with
  | true => exact ⟨cand, by simp [hlt], candLe_of_candLt hlt⟩
  | false => exact ⟨x, by simp [hlt], Or.inr ⟨rfl, Nat.le_refl _⟩⟩

private theorem scan_sound {earlier : List (Clause ℕ)} {c p₁ p₂ : Clause ℕ} {idx : StepIndex}
    (hinv : idx.Inv earlier) (hp : p₁ ++ p₂ = c) (vs : List ℕ)
    {best : Option (ℕ × ℕ × ℕ)}
    (hb : ∀ x, best = some x → IsValidCand earlier c x.1 x.2.1 x.2.2) :
    ∀ x, vs.foldl (fun acc v =>
      match idx.leftByKey[(v, p₁)]?, idx.rightByKey[(v, p₂)]? with
      | some i₁, some i₂ => pickBetter acc (i₁, i₂, v)
      | _, _ => acc) best = some x →
      IsValidCand earlier c x.1 x.2.1 x.2.2 := by
  induction vs generalizing best with
  | nil => exact hb
  | cons v vs ih =>
    refine ih fun x hx => ?_
    dsimp only at hx
    rcases hl : idx.leftByKey[(v, p₁)]? with _ | i₁ <;> rw [hl] at hx
    · exact hb x hx
    · rcases hr : idx.rightByKey[(v, p₂)]? with _ | i₂ <;> rw [hr] at hx
      · exact hb x hx
      · obtain ⟨h₁, hvt, hf₁, _⟩ := hinv.1.1 v p₁ i₁ hl
        obtain ⟨h₂, hvf, hf₂, _⟩ := hinv.2.1 v p₂ i₂ hr
        exact pickBetter_sound hb
          ⟨h₁, h₂, hvt, hvf, by rw [Clause.resolvent, hf₁, hf₂, hp]⟩ x hx

private theorem scan_le_init (idx : StepIndex) (p₁ p₂ : Clause ℕ) (vs : List ℕ)
    {best : Option (ℕ × ℕ × ℕ)} {x : ℕ × ℕ × ℕ} (hb : best = some x) :
    ∃ y, vs.foldl (fun acc v =>
      match idx.leftByKey[(v, p₁)]?, idx.rightByKey[(v, p₂)]? with
      | some i₁, some i₂ => pickBetter acc (i₁, i₂, v)
      | _, _ => acc) best = some y ∧ CandLe y x := by
  induction vs generalizing best x with
  | nil => exact ⟨x, hb, Or.inr ⟨rfl, Nat.le_refl _⟩⟩
  | cons v vs ih =>
    simp only [List.foldl_cons]
    cases hl : idx.leftByKey[(v, p₁)]? with
    | none => exact ih hb
    | some i₁ =>
      cases hr : idx.rightByKey[(v, p₂)]? with
      | none => exact ih hb
      | some i₂ =>
        obtain ⟨z, hz, hzx⟩ := pickBetter_le_left (cand := (i₁, i₂, v)) hb
        obtain ⟨y, hy, hyz⟩ := ih hz
        exact ⟨y, hy, candLe_trans hyz hzx⟩

private theorem scan_le_of_mem (idx : StepIndex) (p₁ p₂ : Clause ℕ) (vs : List ℕ)
    {v i₁ i₂ : ℕ} (hv : v ∈ vs) (hl : idx.leftByKey[(v, p₁)]? = some i₁)
    (hr : idx.rightByKey[(v, p₂)]? = some i₂) (best : Option (ℕ × ℕ × ℕ)) :
    ∃ y, vs.foldl (fun acc v =>
      match idx.leftByKey[(v, p₁)]?, idx.rightByKey[(v, p₂)]? with
      | some i₁, some i₂ => pickBetter acc (i₁, i₂, v)
      | _, _ => acc) best = some y ∧ CandLe y (i₁, i₂, v) := by
  induction vs generalizing best with
  | nil => cases hv
  | cons w vs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hv with rfl | hmem
    · rw [hl, hr]
      obtain ⟨z, hz, hzc⟩ := pickBetter_le_right best (i₁, i₂, v)
      obtain ⟨y, hy, hyz⟩ := scan_le_init idx p₁ p₂ vs hz
      exact ⟨y, hy, candLe_trans hyz hzc⟩
    · exact ih hmem _

private theorem findBest_sound {earlier : List (Clause ℕ)} {c : Clause ℕ} {idx : StepIndex}
    (hinv : idx.Inv earlier) {x : ℕ × ℕ × ℕ} (hx : idx.findBest c = some x) :
    IsValidCand earlier c x.1 x.2.1 x.2.2 := by
  have h : ∀ (rs : List ℕ) (best : Option (ℕ × ℕ × ℕ)),
      (∀ y, best = some y → IsValidCand earlier c y.1 y.2.1 y.2.2) →
      ∀ y, rs.foldl (fun acc r => findBestSplit idx (c.take r) (c.drop r) acc) best = some y →
        IsValidCand earlier c y.1 y.2.1 y.2.2 := fun rs => by
    induction rs with
    | nil => exact fun _ hb => hb
    | cons r rs ih =>
      refine fun best hb => ih _ fun y hy => ?_
      unfold findBestSplit at hy; dsimp only at hy
      split at hy <;> rw [← Array.foldl_toList] at hy <;>
        exact scan_sound hinv (List.take_append_drop r c) _ hb y hy
  exact h (List.range (c.length + 1)) none (fun _ h => by cases h) x hx

private theorem findBest_min {earlier : List (Clause ℕ)} {c : Clause ℕ} {idx : StepIndex}
    (hinv : idx.Inv earlier) {i₁ i₂ v : ℕ} (hval : IsValidCand earlier c i₁ i₂ v) :
    ∃ y, idx.findBest c = some y ∧ CandLe y (i₁, i₂, v) := by
  obtain ⟨h₁, h₂, hvt, hvf, hres⟩ := hval
  set p₁ := earlier[i₁].filter (· ≠ (v, true))
  set p₂ := earlier[i₂].filter (· ≠ (v, false))
  have hp : p₁ ++ p₂ = c := hres
  have hr_le : p₁.length < c.length + 1 := by
    have := congrArg List.length hp; simp at this; omega
  have htake : c.take p₁.length = p₁ := by rw [← hp, List.take_left]
  have hdrop : c.drop p₁.length = p₂ := by rw [← hp, List.drop_left]
  obtain ⟨i₁', hl, hvin₁, hle₁⟩ := hinv.1.2 i₁ h₁ v hvt
  obtain ⟨i₂', hr, hvin₂, hle₂⟩ := hinv.2.2 i₂ h₂ v hvf
  have hcand : CandLe (i₁', i₂', v) (i₁, i₂, v) := by
    rcases Nat.lt_or_eq_of_le hle₁ with hlt₁ | rfl
    · exact Or.inl hlt₁
    · exact Or.inr ⟨rfl, hle₂⟩
  have hstep_init : ∀ (rs : List ℕ) (best : Option (ℕ × ℕ × ℕ)) (z : ℕ × ℕ × ℕ),
      best = some z →
      ∃ y, rs.foldl (fun acc r => findBestSplit idx (c.take r) (c.drop r) acc) best = some y ∧
        CandLe y z := by
    intro rs
    induction rs with
    | nil => intro _ z hz; exact ⟨z, hz, Or.inr ⟨rfl, Nat.le_refl _⟩⟩
    | cons r rs ih =>
      intro best z hz
      have h1 : ∃ w, findBestSplit idx (c.take r) (c.drop r) best = some w ∧ CandLe w z := by
        unfold findBestSplit; dsimp only
        split <;> rw [← Array.foldl_toList] <;> exact scan_le_init idx _ _ _ hz
      obtain ⟨w, hw, hwz⟩ := h1
      obtain ⟨y, hy, hyw⟩ := ih _ w hw
      exact ⟨y, hy, candLe_trans hyw hwz⟩
  have hmem_rs : ∀ (rs : List ℕ) (best : Option (ℕ × ℕ × ℕ)), p₁.length ∈ rs →
      ∃ y, rs.foldl (fun acc r => findBestSplit idx (c.take r) (c.drop r) acc) best = some y ∧
        CandLe y (i₁', i₂', v) := by
    intro rs
    induction rs with
    | nil => intro _ h; cases h
    | cons r rs ih =>
      intro best hmem
      rcases List.mem_cons.1 hmem with rfl | hmem'
      · have h1 : ∃ w, findBestSplit idx (c.take p₁.length) (c.drop p₁.length) best = some w ∧
            CandLe w (i₁', i₂', v) := by
          rw [htake, hdrop]; unfold findBestSplit; dsimp only
          split <;> rw [← Array.foldl_toList]
          · exact scan_le_of_mem idx p₁ p₂ _ hvin₁ hl hr best
          · exact scan_le_of_mem idx p₁ p₂ _ hvin₂ hl hr best
        obtain ⟨w, hw, hwc⟩ := h1
        obtain ⟨y, hy, hyw⟩ := hstep_init rs _ w hw
        exact ⟨y, hy, candLe_trans hyw hwc⟩
      · exact ih _ hmem'
  obtain ⟨y, hy, hyc⟩ := hmem_rs (List.range (c.length + 1)) none (List.mem_range.2 hr_le)
  exact ⟨y, hy, candLe_trans hyc hcand⟩

private theorem find?_flatMap_eq_some {α β : Type*} {l : List α} {f : α → List β} {p : β → Bool}
    {b : β} (h : (l.flatMap f).find? p = some b) :
    ∃ (k : ℕ) (hk : k < l.length),
      (f l[k]).find? p = some b ∧ ∀ j (hj : j < k), (f l[j]).find? p = none := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.flatMap_cons, List.find?_append] at h
    cases hfa : (f a).find? p with
    | some y =>
      rw [hfa] at h; cases h
      exact ⟨0, Nat.zero_lt_succ _, hfa, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | none =>
      rw [hfa, Option.none_or] at h
      obtain ⟨k, hk, hfk, hprev⟩ := ih h
      refine ⟨k + 1, Nat.succ_lt_succ hk, hfk, fun j hj => ?_⟩
      cases j with
      | zero => exact hfa
      | succ j => exact hprev j (Nat.lt_of_succ_lt_succ hj)

private theorem findStep_some_min {V : Type*} [DecidableEq V] {earlier : List (Clause V)}
    {c : Clause V} {t : Step V} (ht : findStep earlier c = some t) :
    IsValidCand earlier c t.leftIndex t.rightIndex t.pivot ∧
      ∀ j₁ j₂ w, IsValidCand earlier c j₁ j₂ w →
        CandLe (t.leftIndex, t.rightIndex, 0) (j₁, j₂, 0) := by
  unfold findStep candidates at ht
  obtain ⟨i₁, hi₁, hmid, hprev₁⟩ := find?_flatMap_eq_some ht
  have hi₁' : i₁ < earlier.length := by simpa using hi₁
  simp only [List.getElem_zipIdx, Nat.zero_add] at hmid
  obtain ⟨i₂, hi₂, hinn, hprev₂⟩ := find?_flatMap_eq_some hmid
  have hi₂' : i₂ < earlier.length := by simpa using hi₂
  simp only [List.getElem_zipIdx, Nat.zero_add] at hinn
  obtain ⟨⟨v, _⟩, _, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hinn)
  have hpred := List.find?_some hinn
  obtain ⟨hvt, hvf, hres⟩ := of_decide_eq_true hpred
  refine ⟨⟨hi₁', hi₂', hvt, hvf, hres⟩, fun j₁ j₂ w ⟨hj₁, hj₂, hwt, hwf, hwres⟩ => ?_⟩
  by_cases hlt₁ : j₁ < i₁
  · exfalso
    have hnone := hprev₁ j₁ hlt₁
    simp only [List.getElem_zipIdx, Nat.zero_add] at hnone
    have hmem : (⟨earlier[j₁], j₁, earlier[j₂], j₂, w⟩ : Step V) ∈
        earlier.zipIdx.flatMap fun (c₂, k₂) =>
          earlier[j₁].map fun (v, _) => ⟨earlier[j₁], j₁, c₂, k₂, v⟩ :=
      List.mem_flatMap.2 ⟨(earlier[j₂], j₂),
        List.mem_zipIdx_iff_getElem?.2 (by simp [hj₂]),
        List.mem_map.2 ⟨(w, true), hwt, rfl⟩⟩
    have hno := List.find?_eq_none.1 hnone _ hmem
    simp [hwt, hwf, hwres] at hno
  · by_cases heq₁ : i₁ = j₁
    · subst heq₁
      by_cases hlt₂ : j₂ < i₂
      · exfalso
        have hnone := hprev₂ j₂ hlt₂
        simp only [List.getElem_zipIdx, Nat.zero_add] at hnone
        have hmem : (⟨earlier[i₁], i₁, earlier[j₂], j₂, w⟩ : Step V) ∈
            earlier[i₁].map fun (v, _) => ⟨earlier[i₁], i₁, earlier[j₂], j₂, v⟩ :=
          List.mem_map.2 ⟨(w, true), hwt, rfl⟩
        have hno := List.find?_eq_none.1 hnone _ hmem
        simp [hwt, hwf, hwres] at hno
      · exact Or.inr ⟨rfl, by dsimp only; omega⟩
    · exact Or.inl (by dsimp only; omega)

private theorem findStep_ne_none_of_valid {V : Type*} [DecidableEq V] {earlier : List (Clause V)}
    {c : Clause V} {i₁ i₂ : ℕ} {v : V} (hval : IsValidCand earlier c i₁ i₂ v) :
    findStep earlier c ≠ none := by
  obtain ⟨h₁, h₂, hvt, hvf, hres⟩ := hval
  intro hnone
  have hmem : (⟨earlier[i₁], i₁, earlier[i₂], i₂, v⟩ : Step V) ∈ candidates earlier := by
    unfold candidates
    refine List.mem_flatMap.2 ⟨(earlier[i₁], i₁),
      List.mem_zipIdx_iff_getElem?.2 (by simp [h₁]),
      List.mem_flatMap.2 ⟨(earlier[i₂], i₂),
        List.mem_zipIdx_iff_getElem?.2 (by simp [h₂]),
        List.mem_map.2 ⟨(v, true), hvt, rfl⟩⟩⟩
  have hno := List.find?_eq_none.1 hnone _ hmem
  simp [hvt, hvf, hres] at hno

private theorem isValidCand_enc_iff {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    {st : InternState Y Z} (hv : st.Valid)
    {earlier' : List (Clause ℕ)} {earlier : List (Clause (ℕ ⊕ (Y ⊕ Z)))}
    {c' : Clause ℕ} {c : Clause (ℕ ⊕ (Y ⊕ Z))}
    (he : List.Forall₂ (EncClause st) earlier' earlier) (hc : EncClause st c' c)
    {i₁ i₂ vid : ℕ} {v : ℕ ⊕ (Y ⊕ Z)} (hdec : st.dec vid = some v) :
    IsValidCand earlier' c' i₁ i₂ vid ↔ IsValidCand earlier c i₁ i₂ v := by
  have hlen : earlier'.length = earlier.length := he.length_eq
  constructor
  · rintro ⟨h₁, h₂, hvt, hvf, hres⟩
    have h₁o : i₁ < earlier.length := hlen ▸ h₁
    have h₂o : i₂ < earlier.length := hlen ▸ h₂
    have hc₁ := he.get h₁ h₁o
    have hc₂ := he.get h₂ h₂o
    refine ⟨h₁o, h₂o, (hc₁.mem_iff hv hdec true).1 hvt, (hc₂.mem_iff hv hdec false).1 hvf, ?_⟩
    exact (EncClause.eq_iff hv
      (List.rel_append (hc₁.filter_ne hv hdec true) (hc₂.filter_ne hv hdec false)) hc).1 hres
  · rintro ⟨h₁, h₂, hvt, hvf, hres⟩
    have h₁' : i₁ < earlier'.length := hlen ▸ h₁
    have h₂' : i₂ < earlier'.length := hlen ▸ h₂
    have hc₁ := he.get h₁' h₁
    have hc₂ := he.get h₂' h₂
    refine ⟨h₁', h₂', (hc₁.mem_iff hv hdec true).2 hvt, (hc₂.mem_iff hv hdec false).2 hvf, ?_⟩
    exact (EncClause.eq_iff hv
      (List.rel_append (hc₁.filter_ne hv hdec true) (hc₂.filter_ne hv hdec false)) hc).2 hres

private theorem findBest_eq_findStep {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    {st : InternState Y Z} (hv : st.Valid)
    {earlier' : List (Clause ℕ)} {earlier : List (Clause (ℕ ⊕ (Y ⊕ Z)))}
    {c' : Clause ℕ} {c : Clause (ℕ ⊕ (Y ⊕ Z))} {idx : StepIndex}
    (hinv : idx.Inv earlier')
    (he : List.Forall₂ (EncClause st) earlier' earlier) (hc : EncClause st c' c) :
    (idx.findBest c' = none ∧ findStep earlier c = none) ∨
      ∃ i₁ i₂ vid t, idx.findBest c' = some (i₁, i₂, vid) ∧
        findStep earlier c = some t ∧
        i₁ = t.leftIndex ∧ i₂ = t.rightIndex ∧ st.dec vid = some t.pivot := by
  rcases hfb : idx.findBest c' with _ | ⟨i₁, i₂, vid⟩
  · refine Or.inl ⟨rfl, ?_⟩
    cases hfs : findStep earlier c with
    | none => rfl
    | some t =>
      obtain ⟨hval, _⟩ := findStep_some_min hfs
      have ⟨h₁, _, hvt, _⟩ := hval
      obtain ⟨_, hdec_t⟩ := (he.get (he.length_eq ▸ h₁) h₁).enc_of_mem_right hvt
      obtain ⟨_, hy, _⟩ := findBest_min hinv ((isValidCand_enc_iff hv he hc hdec_t).2 hval)
      exact absurd (hfb.symm.trans hy) (by simp)
  · have hval' := findBest_sound hinv hfb
    have ⟨h₁', _, hvt', _⟩ := hval'
    obtain ⟨v, hdec⟩ := (he.get h₁' (he.length_eq ▸ h₁')).dec_of_mem_left hvt'
    have hval := (isValidCand_enc_iff hv he hc hdec).1 hval'
    obtain ⟨t, hfs⟩ := Option.ne_none_iff_exists'.1 (findStep_ne_none_of_valid hval)
    obtain ⟨hval_t, hmin_t⟩ := findStep_some_min hfs
    have ⟨h₁t, _, hvt_t, _, hres_t⟩ := hval_t
    obtain ⟨_, hdec_t⟩ := (he.get (he.length_eq ▸ h₁t) h₁t).enc_of_mem_right hvt_t
    obtain ⟨_, hb₂, hle_fb⟩ := findBest_min hinv ((isValidCand_enc_iff hv he hc hdec_t).2 hval_t)
    cases hfb.symm.trans hb₂
    obtain ⟨hi₁, hi₂⟩ := candLe_antisymm_pair hle_fb (hmin_t i₁ i₂ v hval)
    obtain ⟨_, _, hvt, _, hres⟩ := hval
    have hveq : v = t.pivot := by
      subst hi₁ hi₂
      exact resolvent_pivot_unique hvt (hres.trans hres_t.symm)
    exact Or.inr ⟨i₁, i₂, vid, t, rfl, hfs, hi₁, hi₂, hveq ▸ hdec⟩

private theorem mem_relabel_iff_enc {Y Z : Type*} {st : InternState Y Z} (hv : st.Valid)
    {encF : List (Clause ℕ)} {F : CNF (ℕ ⊕ (Y ⊕ Z))}
    (hF : List.Forall₂ (EncClause st) encF F) {c' : Clause ℕ} {c : Clause (ℕ ⊕ (Y ⊕ Z))}
    (hc : EncClause st c' c) : c' ∈ encF ↔ c ∈ F := by
  induction hF with
  | nil => simp
  | cons hhead _ ih =>
    simp only [List.mem_cons, ih, hc.eq_iff hv hhead]

private theorem gatesLoop_eq {Y Z Op : Type*} [DecidableEq Y] [DecidableEq Z]
    (s : ℕ) (constOp : Bool → Op)
    (step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (Op × List ℕ))
    (n : ℕ) (A : CNF (ℕ ⊕ Y)) (B : CNF (ℕ ⊕ Z))
    (lines : List (Clause (ℕ ⊕ (Y ⊕ Z))))
    {st : InternState Y Z} (hv : st.Valid)
    {setA setB : Std.HashSet (Clause ℕ)} {encLines : Array (Clause ℕ)}
    (hA : ∀ c' c, EncClause st c' c →
      (setA.contains c' = true ↔ c ∈ A.relabel (Sum.map id Sum.inl)))
    (hB : ∀ c' c, EncClause st c' c →
      (setB.contains c' = true ↔ c ∈ B.relabel (Sum.map id Sum.inr)))
    (hL : List.Forall₂ (EncClause st) encLines.toList lines)
    (k : ℕ) (idx : StepIndex)
    (hidx : idx.Inv (encLines.toList.take k)) (acc : Array (Op × List ℕ)) :
    gatesLoop s constOp step n st setA setB encLines k idx acc =
      acc.toList ++
        (lines.zipIdx.drop k).flatMap fun (c, j) =>
          lineGatesOf s constOp step n A B (lines.take j) c := by
  have hlen : encLines.size = lines.length := by simpa using hL.length_eq
  by_cases hlt : k < encLines.size
  · rw [gatesLoop, dite_eq_left hlt]
    have hlt_l : k < lines.length := hlen ▸ hlt
    have hc : EncClause st encLines[k] lines[k] := hL.get (by simpa using hlt) hlt_l
    have hlg : lineGatesFast s constOp step n st setA setB k idx encLines[k] =
        lineGatesOf s constOp step n A B (lines.take k) lines[k] := by
      unfold lineGatesFast lineGatesOf
      by_cases hmemA : setA.contains encLines[k] = true
      · rw [ite_eq_left hmemA, ite_eq_left ((hA _ _ hc).1 hmemA)]
      · rw [ite_eq_right hmemA, ite_eq_right (mt (hA _ _ hc).2 hmemA)]
        by_cases hmemB : setB.contains encLines[k] = true
        · rw [ite_eq_left hmemB, ite_eq_left ((hB _ _ hc).1 hmemB)]
        · rw [ite_eq_right hmemB, ite_eq_right (mt (hB _ _ hc).2 hmemB)]
          rcases findBest_eq_findStep hv hidx (List.forall₂_take k hL) hc with ⟨hfb, hfs⟩ |
            ⟨_, _, _, _, hfb, hfs, rfl, rfl, hdec⟩
          · simp [hfb, hfs]
          · simp [hfb, hfs, hdec, List.length_take_of_le (Nat.le_of_lt hlt_l)]
    have hidx' : (idx.insert k encLines[k]).Inv (encLines.toList.take (k + 1)) := by
      have hlen_take : (encLines.toList.take k).length = k :=
        List.length_take_of_le (by simpa using Nat.le_of_lt hlt)
      rw [List.take_succ_eq_append_getElem (by simpa using hlt)]
      simpa [hlen_take] using hidx.insert encLines[k]
    dsimp only
    rw [hlg, gatesLoop_eq s constOp step n A B lines hv hA hB hL (k + 1) _ hidx',
      Array.toList_appendList, List.append_assoc,
      show lines.zipIdx.drop k = (lines[k], k) :: lines.zipIdx.drop (k + 1) by
        rw [← show lines.zipIdx[k]'(by simpa using hlt_l) = (lines[k], k) by simp,
          List.cons_getElem_drop_succ],
      List.flatMap_cons]
  · rw [gatesLoop, dite_eq_right hlt,
      List.drop_eq_nil_of_le (by simpa [hlen] using Nat.le_of_not_lt hlt)]
    simp
termination_by encLines.size - k

/-- Proved compiler replacement of `gatesOf` by `gatesOfImpl`. -/
@[csimp] theorem gatesOf_eq_gatesOfImpl : @gatesOf = @gatesOfImpl := by
  funext Y Z Op _ _ s constOp step n A B lines
  unfold gatesOfImpl
  set rA := internCNF (Sum.map id Sum.inl) ({} : InternState Y Z) A
  set rB := internCNF (Sum.map id Sum.inr) rA.2 B
  set rL := internCNF id rB.2 lines
  have hv0 : ({} : InternState Y Z).Valid := ⟨by simp, by simp⟩
  obtain ⟨hv₁, _, hA₁⟩ := internCNF_spec (Sum.map id Sum.inl) hv0 A
  obtain ⟨hv₂, hle₂, hB₂⟩ := internCNF_spec (Sum.map id Sum.inr) hv₁ B
  obtain ⟨hv₃, hle₃, hL₃⟩ := internCNF_spec id hv₂ lines
  have hle₁₃ : rA.2.Le rL.2 := ⟨hle₂.1.trans hle₃.1, hle₂.2.trans hle₃.2⟩
  have hA₃ : List.Forall₂ (EncClause rL.2) rA.1.toList (A.relabel (Sum.map id Sum.inl)) :=
    hA₁.imp fun _ _ h => EncClause.mono hle₁₃ h
  have hB₃ : List.Forall₂ (EncClause rL.2) rB.1.toList (B.relabel (Sum.map id Sum.inr)) :=
    hB₂.imp fun _ _ h => EncClause.mono hle₃ h
  have hL₃' : List.Forall₂ (EncClause rL.2) rL.1.toList lines := by simpa using hL₃
  have hside0 (pol : Bool) : StepIndex.SideInv pol [] ∅ ∅ :=
    ⟨fun _ _ _ h => by simp at h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hidx0 : ({} : StepIndex).Inv [] := ⟨hside0 true, hside0 false⟩
  have hloop := gatesLoop_eq s constOp step n A B lines hv₃
    (setA := rA.1.foldl (fun acc c => acc.insert c) ∅)
    (setB := rB.1.foldl (fun acc c => acc.insert c) ∅)
    (fun c' c hc => by rw [contains_setOfArray]; exact mem_relabel_iff_enc hv₃ hA₃ hc)
    (fun c' c hc => by rw [contains_setOfArray]; exact mem_relabel_iff_enc hv₃ hB₃ hc)
    hL₃' 0 {} (by simpa using hidx0) #[]
  simpa [gatesOf] using hloop.symm

end Cslib.Logic.PL.Interpolant

end

@[expose] public section

namespace Cslib.Logic.PL

open Cslib.Circuits Cslib.Circuits.Boolean

namespace Interpolant

variable {V Y Z : Type*}

/-- The last wire `n + s * k + (s - 1)` of the first empty line `k` among `lines`, listed from
first to last; past the last gate if there is none. -/
def outputWireOf (s n : ℕ) (lines : List (Clause V)) : ℕ :=
  n + s * (lines.map List.isEmpty).idxOf true + (s - 1)

/-- The gate `g` after three constant gates. -/
def padGate (g : Op × List ℕ) : List (Op × List ℕ) :=
  [(.const false, []), (.const false, []), (.const false, []), g]

/-- The four gates of a resolution step on `v`, starting at wire `base`, given the wires `w₁` and
`w₂` of its premises. On a shared variable `xᵢ` they compute the selector `(¬xᵢ ∧ w₁) ∨ (xᵢ ∧ w₂)`;
on an `A`-private variable the disjunction, and on a `B`-private variable the conjunction, of
`w₁` and `w₂`. -/
def resolventGates (base w₁ w₂ : ℕ) : ℕ ⊕ (Y ⊕ Z) → List (Op × List ℕ)
  | .inl i => [(.not, [i]), (.and, [base, w₁]), (.and, [i, w₂]), (.or, [base + 1, base + 2])]
  | .inr (.inl _) => padGate (.or, [w₁, w₂])
  | .inr (.inr _) => padGate (.and, [w₁, w₂])

variable [DecidableEq Y] [DecidableEq Z]

/-- The four gates of a line `c` read after the lines `earlier`, on wires `n + 4k` to `n + 4k + 3`
where `k` is the number of earlier lines. A clause of `A` gets `false` and a clause of `B` gets
`true`; otherwise the first candidate step among the earlier lines resolving to `c` gets its
`resolventGates`, and a line with no such step gets `false`. -/
def lineGates (n : ℕ) (A : CNF (ℕ ⊕ Y)) (B : CNF (ℕ ⊕ Z))
    (earlier : List (Clause (ℕ ⊕ (Y ⊕ Z)))) (c : Clause (ℕ ⊕ (Y ⊕ Z))) : List (Op × List ℕ) :=
  lineGatesOf 4 Op.const resolventGates n A B earlier c

/-- The gates of all the lines `lines`, listed from first to last, in program order. -/
def gates (n : ℕ) (A : CNF (ℕ ⊕ Y)) (B : CNF (ℕ ⊕ Z)) (lines : List (Clause (ℕ ⊕ (Y ⊕ Z)))) :
    List (Op × List ℕ) :=
  gatesOf 4 Op.const resolventGates n A B lines

/-- The wire of the first empty line among `lines`, listed from first to last; past the last gate
if there is none. -/
def outputWire (n : ℕ) (lines : List (Clause V)) : ℕ :=
  outputWireOf 4 n lines

end Interpolant

variable {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]

/-- **The interpolant circuit of a refutation**, as a code (`Cslib.Circuits.Circuit.code`). The
lines `ls` of a resolution refutation of `A.appendShared B` are listed from the last to the first,
as in `Cslib.Logic.PL.CNF.IsProof`; shared variable `i` is input wire `i` of a circuit with `n`
inputs. The gates are those of `Cslib.Logic.PL.Interpolant.gates` on the lines from the first to
the last, and the output is the wire of the first empty line. -/
def CNF.interpolantCode (n : ℕ) (A : CNF (ℕ ⊕ Y)) (B : CNF (ℕ ⊕ Z))
    (ls : List (Clause (ℕ ⊕ (Y ⊕ Z)))) : List (Op × List ℕ) × List ℕ :=
  (Interpolant.gates n A B ls.reverse, [Interpolant.outputWire n ls.reverse])

end Cslib.Logic.PL

end

public section

namespace Cslib.Logic.PL

open Cslib.Circuits Cslib.Circuits.Boolean

universe v

namespace CNF.IsProof

variable {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]

/-- If the shared variables of `A` and `B` are below `n`, so are those of every line of a
refutation of `A.appendShared B`. -/
theorem shared_lt {n : ℕ} {A : CNF (ℕ ⊕ Y)} {B : CNF (ℕ ⊕ Z)}
    {ls : List (Clause (ℕ ⊕ (Y ⊕ Z)))} (h : (A.appendShared B).IsProof ls)
    (hA : ∀ d ∈ A, ∀ i b, (.inl i, b) ∈ d → i < n) (hB : ∀ d ∈ B, ∀ i b, (.inl i, b) ∈ d → i < n) :
    ∀ d ∈ ls, ∀ i b, (.inl i, b) ∈ d → i < n := by
  intro d hd i b hl
  obtain ⟨e, he, s, hle⟩ := CNF.mem_vars.1 (h.fst_mem_vars hd hl)
  rcases List.mem_append.1 he with he | he <;> obtain ⟨d', hd', rfl⟩ := List.mem_map.1 he <;>
    obtain ⟨_ | _, hl', hi⟩ := Clause.mem_relabel_iff.1 hle <;> cases hi
  exacts [hA d' hd' _ s hl', hB d' hd' _ s hl']

end CNF.IsProof

namespace Interpolant

/-! ### Polymorphic fixed-stride extraction -/

section Polymorphic

variable {V Y Z : Type*}

/-- Membership in `candidates lines`: valid indexed premises with a literal on `pivot` in `left`. -/
private theorem mem_candidates_iff {lines : List (Clause V)} {t : Step V} :
    t ∈ candidates lines ↔
      ∃ (h₁ : t.leftIndex < lines.length) (h₂ : t.rightIndex < lines.length),
        lines[t.leftIndex] = t.left ∧ lines[t.rightIndex] = t.right ∧
          ∃ b, (t.pivot, b) ∈ t.left := by
  rcases t with ⟨c₁, i₁, c₂, i₂, v⟩
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?,
    List.getElem?_eq_some_iff, Step.mk.injEq, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨h₁, hc₁⟩, _, _, ⟨h₂, hc₂⟩, _, b, hb, rfl, rfl, rfl, rfl, rfl⟩ =>
      ⟨h₁, h₂, hc₁, hc₂, b, hb⟩,
    fun ⟨h₁, h₂, hc₁, hc₂, b, hb⟩ =>
      ⟨c₁, i₁, ⟨h₁, hc₁⟩, c₂, i₂, ⟨h₂, hc₂⟩, v, b, hb, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A found step resolves its indexed premises to the requested clause. -/
private theorem findStep_spec [DecidableEq V] {lines : List (Clause V)} {c : Clause V}
    {t : Step V} (ht : findStep lines c = some t) :
    ∃ (h₁ : t.leftIndex < lines.length) (h₂ : t.rightIndex < lines.length),
      lines[t.leftIndex] = t.left ∧ lines[t.rightIndex] = t.right ∧
        (t.pivot, true) ∈ t.left ∧ (t.pivot, false) ∈ t.right ∧
        t.left.resolvent t.right t.pivot = c :=
  let ⟨h₁, h₂, hc₁, hc₂, _⟩ := mem_candidates_iff.1 (List.mem_of_find?_eq_some ht)
  let htest := List.find?_some ht
  ⟨h₁, h₂, hc₁, hc₂, of_decide_eq_true htest⟩

private theorem wire_lt_of_lt {s n m k : ℕ} (hs : 0 < s) (hk : k < m) :
    n + s * k + (s - 1) < n + s * m := by
  have := Nat.mul_succ s k ▸ Nat.mul_le_mul_left s hk
  omega

variable {σ : Signature.{v}} [DecidableEq Y] [DecidableEq Z]

/-- Every line gets `s` gates when each resolution step produces `s` gates. -/
theorem length_lineGatesOf {Op : Type*} {s : ℕ} (constOp : Bool → Op)
    {step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (Op × List ℕ)}
    (hstep : ∀ base w₁ w₂ v, (step base w₁ w₂ v).length = s)
    (n : ℕ) (A : CNF (ℕ ⊕ Y)) (B : CNF (ℕ ⊕ Z))
    (lines : List (Clause (ℕ ⊕ (Y ⊕ Z)))) (c : Clause (ℕ ⊕ (Y ⊕ Z))) :
    (lineGatesOf s constOp step n A B lines c).length = s := by
  unfold lineGatesOf
  split_ifs <;> cases findStep lines c <;> simp [hstep]

/-- Reading one more line appends its gates. -/
theorem gatesOf_append_singleton {Op : Type*} (s : ℕ) (constOp : Bool → Op)
    (step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (Op × List ℕ))
    (n : ℕ) (A : CNF (ℕ ⊕ Y)) (B : CNF (ℕ ⊕ Z))
    (lines : List (Clause (ℕ ⊕ (Y ⊕ Z)))) (c : Clause (ℕ ⊕ (Y ⊕ Z))) :
    gatesOf s constOp step n A B (lines ++ [c]) =
      gatesOf s constOp step n A B lines ++ lineGatesOf s constOp step n A B lines c := by
  rw [gatesOf, List.zipIdx_append, List.flatMap_append, gatesOf]
  simp only [List.zipIdx_singleton, Nat.zero_add, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.take_left']
  exact congrArg (· ++ _) <| List.flatMap_congr fun ⟨d, k⟩ he =>
    congrArg (lineGatesOf s constOp step n A B · d) <|
      List.take_append_of_le_length
        (Nat.le_of_lt (by simpa only [Nat.zero_add] using (List.mem_zipIdx he).2.1))

/-- Fixed-stride extraction emits `s * lines.length` gates. -/
theorem length_gatesOf {Op : Type*} {s : ℕ} (constOp : Bool → Op)
    {step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (Op × List ℕ)}
    (hstep : ∀ base w₁ w₂ v, (step base w₁ w₂ v).length = s)
    (n : ℕ) (A : CNF (ℕ ⊕ Y)) (B : CNF (ℕ ⊕ Z))
    (lines : List (Clause (ℕ ⊕ (Y ⊕ Z)))) :
    (gatesOf s constOp step n A B lines).length = s * lines.length := by
  induction lines using List.reverseRecOn with
  | nil => rfl
  | append_singleton _ _ ih =>
    simp [gatesOf_append_singleton, ih, length_lineGatesOf constOp hstep, Nat.mul_succ]

/-- Replicated nullary gates read no wires and are well formed from any index. -/
private theorem isCodeFrom_replicate_const {op : σ.Op} (hop : σ.Arity op = 0) (n m k : ℕ) :
    Program.IsCodeFrom σ n k (List.replicate m (op, [])) := by
  induction m generalizing k with
  | zero => trivial
  | succ m ih => exact ⟨⟨hop.symm, by simp⟩, ih (k + 1)⟩

/-- The gates of one line are well formed when the shared variables of earlier lines are below
`n`. -/
theorem isCodeFrom_lineGatesOf {s n : ℕ} {constOp : Bool → σ.Op}
    {step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (σ.Op × List ℕ)}
    {A : CNF (ℕ ⊕ Y)} {B : CNF (ℕ ⊕ Z)}
    {lines : List (Clause (ℕ ⊕ (Y ⊕ Z)))} {c : Clause (ℕ ⊕ (Y ⊕ Z))}
    (hs : 0 < s) (hconst : ∀ b, σ.Arity (constOp b) = 0)
    (hstep_code : ∀ {m w₁ w₂ : ℕ} {v : ℕ ⊕ (Y ⊕ Z)},
      w₁ < n + m → w₂ < n + m → (∀ i, v = .inl i → i < n) →
        Program.IsCodeFrom σ n m (step (n + m) w₁ w₂ v))
    (hvars : ∀ d ∈ lines, ∀ i b, (.inl i, b) ∈ d → i < n) :
    Program.IsCodeFrom σ n (s * lines.length) (lineGatesOf s constOp step n A B lines c) := by
  unfold lineGatesOf
  split_ifs <;> try exact isCodeFrom_replicate_const (hconst _) _ _ _
  rcases hfind : findStep lines c with _ | t
  · exact isCodeFrom_replicate_const (hconst _) _ _ _
  obtain ⟨h₁, h₂, hc₁, -, hpivot, -, -⟩ := findStep_spec hfind
  exact hstep_code (wire_lt_of_lt hs h₁) (wire_lt_of_lt hs h₂)
    fun i hi => hvars t.left (hc₁ ▸ List.getElem_mem _) i true (hi ▸ hpivot)

/-- All extracted gates are well formed when the shared variables of `lines` are below `n`. -/
theorem isCodeFrom_gatesOf {s n : ℕ} {constOp : Bool → σ.Op}
    {step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (σ.Op × List ℕ)}
    {A : CNF (ℕ ⊕ Y)} {B : CNF (ℕ ⊕ Z)} {lines : List (Clause (ℕ ⊕ (Y ⊕ Z)))}
    (hs : 0 < s) (hconst : ∀ b, σ.Arity (constOp b) = 0)
    (hstep_len : ∀ base w₁ w₂ v, (step base w₁ w₂ v).length = s)
    (hstep_code : ∀ {m w₁ w₂ : ℕ} {v : ℕ ⊕ (Y ⊕ Z)},
      w₁ < n + m → w₂ < n + m → (∀ i, v = .inl i → i < n) →
        Program.IsCodeFrom σ n m (step (n + m) w₁ w₂ v))
    (hvars : ∀ d ∈ lines, ∀ i b, (.inl i, b) ∈ d → i < n) :
    Program.IsCodeFrom σ n 0 (gatesOf s constOp step n A B lines) := by
  induction lines using List.reverseRecOn with
  | nil => trivial
  | append_singleton lines c ih =>
    have hv d hd := hvars d (List.mem_append_left _ hd)
    simpa only [gatesOf_append_singleton, Program.isCodeFrom_append,
      length_gatesOf constOp hstep_len, Nat.zero_add] using
      ⟨ih hv, isCodeFrom_lineGatesOf hs hconst hstep_code hv⟩

/-- The value of wire `w` after evaluating the gates `G` under `I` with the `n` inputs set by
`a`. -/
def wireValue (I : Interpretation σ Bool) (n : ℕ) (G : List (σ.Op × List ℕ)) (w : ℕ)
    (a : ℕ → Bool) : Bool :=
  (evalCode I false (List.ofFn fun i : Fin n => a i) G).getD w false

/-- Further gates leave the values of existing wires unchanged. -/
theorem wireValue_append_of_lt {I : Interpretation σ Bool} {n : ℕ}
    {G G' : List (σ.Op × List ℕ)} {w : ℕ} (hw : w < n + G.length) (a : ℕ → Bool) :
    wireValue I n (G ++ G') w a = wireValue I n G w a := by
  obtain ⟨t, ht⟩ := prefix_evalCode I false (evalCode I false (List.ofFn fun i : Fin n => a i) G) G'
  simpa only [wireValue, evalCode_append, ← ht] using
    List.getD_append _ t false w (by simpa using hw)

/-- Input wire `i` carries shared variable `i`. -/
theorem wireValue_input {I : Interpretation σ Bool} {n : ℕ} {G : List (σ.Op × List ℕ)} {i : ℕ}
    (hi : i < n) (a : ℕ → Bool) : wireValue I n G i a = a i := by
  obtain ⟨t, ht⟩ := prefix_evalCode I false (List.ofFn fun i : Fin n => a i) G
  simpa [wireValue, ← ht, hi] using
    List.getD_append (List.ofFn fun i : Fin n => a i) t false i (by simpa using hi)

/-- The value of a gate of a well-formed code is its operation applied to the values of its
arguments. -/
private theorem wireValue_gate (I : Interpretation σ Bool) {n : ℕ} {G : List (σ.Op × List ℕ)}
    (hG : Program.IsCodeFrom σ n 0 G) {j : ℕ} {op : σ.Op} {args : List ℕ}
    (hg : G[j]? = some (op, args)) (a : ℕ → Bool) :
    wireValue I n G (n + j) a =
      I op fun k => args[k.val]?.elim false fun v => wireValue I n G v a := by
  simpa only [wireValue, List.length_ofFn] using
    getD_evalCode I false (List.ofFn fun i : Fin n => a i) (by simpa using hG) hg

/-- The value of gate `j` of a block appended to well-formed gates. -/
theorem wireValue_block (I : Interpretation σ Bool) {n : ℕ} {G blk : List (σ.Op × List ℕ)}
    (hcode : Program.IsCodeFrom σ n 0 (G ++ blk)) {j : ℕ} {op : σ.Op} {args : List ℕ}
    (hg : blk[j]? = some (op, args)) (a : ℕ → Bool) :
    wireValue I n (G ++ blk) (n + G.length + j) a =
      I op fun k => args[k.val]?.elim false fun v => wireValue I n (G ++ blk) v a :=
  Nat.add_assoc n G.length j ▸ wireValue_gate I hcode (by simp [List.getElem?_append_right, hg]) a

/-- Evaluating a binary gate `(op, [w₁, w₂])` at offset `j` in an appended block when both wires
come from earlier gates or inputs (`w₁, w₂ < n + G.length`). -/
theorem wireValue_block_two (I : Interpretation σ Bool) (j : ℕ) (op : σ.Op) {n : ℕ}
    {G blk : List (σ.Op × List ℕ)} {w₁ w₂ : ℕ} (hcode : Program.IsCodeFrom σ n 0 (G ++ blk))
    (hg : blk[j]? = some (op, [w₁, w₂])) (hw₁ : w₁ < n + G.length) (hw₂ : w₂ < n + G.length)
    (a : ℕ → Bool) :
    wireValue I n (G ++ blk) (n + G.length + j) a =
      I op fun k => [wireValue I n G w₁ a, wireValue I n G w₂ a][k.val]?.getD false :=
  (wireValue_block I hcode hg a).trans <| congrArg (I op) <| funext fun k =>
    match k.val with
    | 0 => wireValue_append_of_lt hw₁ a
    | 1 => wireValue_append_of_lt hw₂ a
    | _ + 2 => rfl

/-- The last wire of an appended block of `s > 0` replicated constant gates evaluates to that
constant. -/
theorem wireValue_replicate_const {I : Interpretation σ Bool} {s n : ℕ}
    {constOp : Bool → σ.Op} {G : List (σ.Op × List ℕ)} (hs : 0 < s)
    (hconst_eval : ∀ b f, I (constOp b) f = b) (b : Bool)
    (hcode : Program.IsCodeFrom σ n 0 (G ++ List.replicate s (constOp b, []))) :
    wireValue I n (G ++ List.replicate s (constOp b, [])) (n + G.length + (s - 1)) =
      fun _ => b :=
  funext fun a => by
    rw [wireValue_block I hcode (op := constOp b) (args := [])
        (by simp [Nat.sub_lt hs Nat.one_pos]), hconst_eval]

omit [DecidableEq Y] [DecidableEq Z] in
/-- Decoding a well-formed fixed-stride gate list `G` of length `s * clauses.length` at
`outputWireOf s n clauses` when `[] ∈ clauses` yields a circuit of size `s * clauses.length`
computing an interpolant from any clause-level invariant `Inv`. -/
theorem ofCode_outputWireOf {I : Interpretation σ Bool} {s n : ℕ}
    {A : CNF (ℕ ⊕ Y)} {B : CNF (ℕ ⊕ Z)} {clauses : List (Clause V)}
    {G : List (σ.Op × List ℕ)} {Inv : Clause V → ((ℕ → Bool) → Bool) → Prop}
    (hs : 0 < s) (hlen : G.length = s * clauses.length)
    (hwf : Program.IsCodeFrom σ n 0 G) (hnil : [] ∈ clauses)
    (hInv_empty : ∀ {f}, Inv [] f → A.IsInterpolant B f)
    (hinv : ∀ k (hk : k < clauses.length),
      Inv clauses[k] (wireValue I n G (n + s * k + (s - 1)))) :
    ∃ C : Circuit σ n 1,
      Circuit.ofCode n 1 (G, [outputWireOf s n clauses]) = some C ∧
      C.size = s * clauses.length ∧
      A.IsInterpolant B fun a => C.eval I (fun i => a i) 0 := by
  have hk := List.idxOf_lt_length_of_mem
    ((List.mem_map (f := List.isEmpty)).2 ⟨[], hnil, List.isEmpty_nil⟩)
  have hk' := List.length_map (f := List.isEmpty) ▸ hk
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 <| (Circuit.isSome_ofCode_iff (σ := σ) (n := n)
    (m := 1) (code := (G, [outputWireOf s n clauses]))).2 ⟨hwf, rfl, by
      simpa only [outputWireOf, List.mem_singleton, forall_eq, hlen] using wire_lt_of_lt hs hk'⟩
  have hCcode := Circuit.code_of_ofCode_eq_some hC
  have hout : (C.outputs 0).toNat = outputWireOf s n clauses :=
    (List.cons.inj (congrArg Prod.snd hCcode)).1
  exact ⟨C, hC, by simpa only [hCcode, hlen] using C.length_code_fst.symm,
    (funext fun (a : ℕ → Bool) => by
      simpa only [hout, outputWireOf, hCcode, wireValue] using
        C.eval_eq_getD I false (fun i => a i) 0).symm ▸
      hInv_empty ((List.isEmpty_iff.1 ((List.getElem_map _).symm.trans (List.getElem_idxOf hk))) ▸
        hinv _ hk')⟩

/-- **Polymorphic soundness and decoding for fixed-stride interpolant code builders.** Given a
clause-level invariant `Inv` preserved by `step` on resolution steps, `gatesOf` and `outputWireOf`
decode on any refutation `ls` whose shared variables are below `n` to a circuit of size
`s * ls.length` computing an interpolant of `A` and `B`. -/
theorem ofCode_gatesOf {I : Interpretation σ Bool} {s n : ℕ} {constOp : Bool → σ.Op}
    {step : ℕ → ℕ → ℕ → ℕ ⊕ (Y ⊕ Z) → List (σ.Op × List ℕ)}
    {A : CNF (ℕ ⊕ Y)} {B : CNF (ℕ ⊕ Z)} {ls : List (Clause (ℕ ⊕ (Y ⊕ Z)))}
    {Inv : Clause (ℕ ⊕ (Y ⊕ Z)) → ((ℕ → Bool) → Bool) → Prop}
    (hs : 0 < s) (hconst : ∀ b, σ.Arity (constOp b) = 0)
    (hconst_eval : ∀ b f, I (constOp b) f = b)
    (hstep_len : ∀ base w₁ w₂ v, (step base w₁ w₂ v).length = s)
    (hstep_code : ∀ {m w₁ w₂ : ℕ} {v : ℕ ⊕ (Y ⊕ Z)},
      w₁ < n + m → w₂ < n + m → (∀ i, v = .inl i → i < n) →
        Program.IsCodeFrom σ n m (step (n + m) w₁ w₂ v))
    (hInv_inl : ∀ {d}, d ∈ A → Inv (d.map (Prod.map (Sum.map id Sum.inl) id)) (fun _ => false))
    (hInv_inr : ∀ {d}, d ∈ B → Inv (d.map (Prod.map (Sum.map id Sum.inr) id)) (fun _ => true))
    (hInv_empty : ∀ {f}, Inv [] f → A.IsInterpolant B f)
    (hInv_step : ∀ {G : List (σ.Op × List ℕ)} {w₁ w₂ : ℕ} {c₁ c₂ : Clause (ℕ ⊕ (Y ⊕ Z))}
      {v : ℕ ⊕ (Y ⊕ Z)},
      w₁ < n + G.length → w₂ < n + G.length → (∀ i, v = .inl i → i < n) →
      Program.IsCodeFrom σ n 0 (G ++ step (n + G.length) w₁ w₂ v) →
      Inv c₁ (wireValue I n G w₁) →
      Inv c₂ (wireValue I n G w₂) →
      Inv (c₁.resolvent c₂ v)
        (wireValue I n (G ++ step (n + G.length) w₁ w₂ v) (n + G.length + (s - 1))))
    (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls)
    (hA : ∀ d ∈ A, ∀ i b, (.inl i, b) ∈ d → i < n)
    (hB : ∀ d ∈ B, ∀ i b, (.inl i, b) ∈ d → i < n) :
    ∃ C : Circuit σ n 1,
      Circuit.ofCode n 1
        (gatesOf s constOp step n A B ls.reverse, [outputWireOf s n ls.reverse]) = some C ∧
      C.size = s * ls.length ∧
      A.IsInterpolant B fun a => C.eval I (fun i => a i) 0 := by
  let G := gatesOf s constOp step n A B
  let P (ls' : List _) := ∀ k (hk : k < ls'.reverse.length),
    Inv ls'.reverse[k] (wireValue I n (G ls'.reverse) (n + s * k + (s - 1)))
  have hwf {ls'} (hp : (A.appendShared B).IsProof ls') :
      Program.IsCodeFrom σ n 0 (gatesOf s constOp step n A B ls'.reverse) :=
    isCodeFrom_gatesOf hs hconst hstep_len hstep_code
      (hp.shared_lt hA hB · <| List.mem_reverse.1 ·)
  have hrep {G'} b := wireValue_replicate_const (n := n) (G := G') hs hconst_eval b
  have hstep {ls' c} (hp : (A.appendShared B).IsProof (c :: ls')) (hinv : P ls')
      (hc : c ∉ A.relabel (Sum.map id Sum.inl) → c ∉ B.relabel (Sum.map id Sum.inr) →
        findStep ls'.reverse c ≠ none) : P (c :: ls') := fun k hk => by
    simp only [P, G, List.reverse_cons, List.length_append, List.length_singleton] at hinv hk ⊢
    have hG := length_gatesOf constOp hstep_len n A B ls'.reverse
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · simpa only [List.getElem_append_left hk, gatesOf_append_singleton,
        funext (wireValue_append_of_lt (hG ▸ wire_lt_of_lt hs hk))] using hinv k hk
    · have hcode := gatesOf_append_singleton s constOp step n A B ls'.reverse c ▸
        List.reverse_cons (a := c) (as := ls') ▸ hwf hp
      simp only [List.getElem_concat_length, gatesOf_append_singleton, lineGatesOf] at hcode ⊢
      split_ifs at hcode ⊢ with hcA hcB
      · obtain ⟨_, hd, rfl⟩ := List.mem_map.1 hcA
        simpa only [← hG, hrep false hcode, Clause.relabel] using hInv_inl hd
      · obtain ⟨_, hd, rfl⟩ := List.mem_map.1 hcB
        simpa only [← hG, hrep true hcode, Clause.relabel] using hInv_inr hd
      · obtain ⟨t, hfind⟩ := Option.ne_none_iff_exists'.1 (hc hcA hcB)
        obtain ⟨h₁, h₂, hc₁, hc₂, hpivot, -, hres⟩ := findStep_spec hfind
        simp only [hfind, Option.elim_some, ← hG] at hcode ⊢
        exact hres ▸ hInv_step (hG ▸ wire_lt_of_lt hs h₁) (hG ▸ wire_lt_of_lt hs h₂)
          (fun i hi => hp.shared_lt hA hB _
            (.tail c (List.mem_reverse.1 (hc₁ ▸ List.getElem_mem _))) i true (hi ▸ hpivot))
          hcode (hc₁ ▸ hinv _ h₁) (hc₂ ▸ hinv _ h₂)
  have hinv_ls : ∀ {ls'}, (A.appendShared B).IsProof ls' → P ls' := fun hp => by
    induction hp with
    | nil => exact fun _ hk => absurd hk (Nat.not_lt_zero _)
    | @mem _ _ hp hc ih => exact hstep (hp.mem hc) ih fun a b _ => (List.mem_append.1 hc).elim a b
    | @resolvent _ c₁ c₂ v hp h₁ h₂ hv₁ hv₂ ih =>
      obtain ⟨k₁, hk₁, hc₁⟩ := List.getElem_of_mem (List.mem_reverse.2 h₁)
      obtain ⟨k₂, hk₂, hc₂⟩ := List.getElem_of_mem (List.mem_reverse.2 h₂)
      exact hstep (hp.resolvent v h₁ h₂ hv₁ hv₂) ih fun _ _ hnone =>
        List.find?_eq_none.1 hnone ⟨c₁, k₁, c₂, k₂, v⟩
          (mem_candidates_iff.2 ⟨hk₁, hk₂, hc₁, hc₂, true, hv₁⟩)
          (by simpa only [decide_eq_true_eq] using ⟨hv₁, hv₂, trivial⟩)
  simpa only [List.length_reverse] using
    ofCode_outputWireOf hs (length_gatesOf constOp hstep_len n A B ls.reverse) (hwf h)
      (List.mem_reverse.2 hnil) hInv_empty (hinv_ls h)

end Polymorphic

/-! ### De Morgan interpolant extraction -/

variable {Y Z : Type*} {n : ℕ} {A : CNF (ℕ ⊕ Y)} {B : CNF (ℕ ⊕ Z)}
  {lines : List (Clause (ℕ ⊕ (Y ⊕ Z)))} {c : Clause (ℕ ⊕ (Y ⊕ Z))}

/-- A resolution step has four gates. -/
@[simp] theorem length_resolventGates (base w₁ w₂ : ℕ) (v : ℕ ⊕ (Y ⊕ Z)) :
    (resolventGates base w₁ w₂ v).length = 4 := by
  rcases v with _ | _ | _ <;> rfl

private theorem isCodeFrom_resolventGates {m w₁ w₂ : ℕ} {v : ℕ ⊕ (Y ⊕ Z)}
    (h₁ : w₁ < n + m) (h₂ : w₂ < n + m) (hv : ∀ i, v = .inl i → i < n) :
    Program.IsCodeFrom signature n m (resolventGates (n + m) w₁ w₂ v) := by
  rcases v with i | _ | _
  · have hi := hv i rfl
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, trivial⟩ <;> (simp; omega)
  all_goals exact ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp; omega⟩, trivial⟩

variable [DecidableEq Y] [DecidableEq Z]

/-- Every line has four gates. -/
@[simp] theorem length_lineGates : (lineGates n A B lines c).length = 4 :=
  length_lineGatesOf Op.const length_resolventGates n A B lines c

/-- Reading one more line appends its gates. -/
theorem gates_append_singleton :
    gates n A B (lines ++ [c]) = gates n A B lines ++ lineGates n A B lines c :=
  gatesOf_append_singleton 4 Op.const resolventGates n A B lines c

/-- **The code has four gates per line.** -/
@[simp] theorem length_gates : (gates n A B lines).length = 4 * lines.length :=
  length_gatesOf Op.const length_resolventGates n A B lines

/-- **The gates of a line are well formed**, when the shared variables of the earlier lines are
below `n`. -/
theorem isCodeFrom_lineGates (hvars : ∀ d ∈ lines, ∀ i b, (.inl i, b) ∈ d → i < n) :
    Program.IsCodeFrom signature n (4 * lines.length) (lineGates n A B lines c) :=
  isCodeFrom_lineGatesOf (by decide) (fun _ => rfl) isCodeFrom_resolventGates hvars

/-- **The code is well formed** when the shared variables of the lines are below `n`: each gate
has the arity of its operation and reads only the shared-variable inputs and earlier gates. -/
theorem isCodeFrom_gates (hvars : ∀ d ∈ lines, ∀ i b, (.inl i, b) ∈ d → i < n) :
    Program.IsCodeFrom signature n 0 (gates n A B lines) :=
  isCodeFrom_gatesOf (by decide) (fun _ => rfl) length_resolventGates isCodeFrom_resolventGates
    hvars

end Interpolant

variable {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]

/-- **Extracting the interpolant of a refutation.** If `ls` is a resolution refutation of
`A(x, y) ∧ B(x, z)` whose shared variables are below `n`, then `interpolantCode n A B ls` is the
code of a De Morgan circuit with `n` inputs and four gates per line of the refutation, computing an
interpolant of `A` and `B` [Pudlák, Theorem 1][Pudlak1997], [Krajíček, Theorem 6.1][Krajicek1997].
-/
theorem CNF.IsProof.ofCode_interpolantCode {n : ℕ} {A : CNF (ℕ ⊕ Y)} {B : CNF (ℕ ⊕ Z)}
    {ls : List (Clause (ℕ ⊕ (Y ⊕ Z)))} (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls)
    (hA : ∀ d ∈ A, ∀ i b, (.inl i, b) ∈ d → i < n) (hB : ∀ d ∈ B, ∀ i b, (.inl i, b) ∈ d → i < n) :
    ∃ C : Circuit signature n 1, Circuit.ofCode n 1 (CNF.interpolantCode n A B ls) = some C ∧
      C.size = 4 * ls.length ∧
      A.IsInterpolant B fun a => C.eval interpretation (fun i => a i) 0 := by
  refine Interpolant.ofCode_gatesOf (Inv := A.IsInterpolantAt B) (by decide) (fun _ => rfl)
    (fun _ _ => rfl) Interpolant.length_resolventGates Interpolant.isCodeFrom_resolventGates
    (fun hd => CNF.isInterpolantAt_relabel_inl hd) (fun hd => CNF.isInterpolantAt_relabel_inr hd)
    (fun h0 => h0.isInterpolant) (fun {G w₁ w₂ _ _ v} hw₁ hw₂ hv hcode hg₁ hg₂ => ?_) h hnil hA hB
  rcases v with i | j | k
  · convert hg₁.resolvent_inl i hg₂ using 1
    funext a
    have b {j op args}
        (hg : (Interpolant.resolventGates (n + G.length) w₁ w₂ (.inl i))[j]? = some (op, args)) :=
      Interpolant.wireValue_block interpretation hcode hg a
    simp only [b (j := 3) rfl, b (j := 1) rfl, b (j := 2) rfl,
      Nat.add_zero (n + G.length) ▸ b (j := 0) rfl, interpretation, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.elim, Fin.isValue, Fin.val_zero, Fin.val_one,
      Interpolant.wireValue_input (hv i rfl), Interpolant.wireValue_append_of_lt hw₁,
      Interpolant.wireValue_append_of_lt hw₂]
  · exact (funext (Interpolant.wireValue_block_two interpretation 3 .or hcode rfl hw₁ hw₂)).symm ▸
      hg₁.resolvent_inr_inl j hg₂
  · exact (funext (Interpolant.wireValue_block_two interpretation 3 .and hcode rfl hw₁ hw₂)).symm ▸
      hg₁.resolvent_inr_inr k hg₂

end Cslib.Logic.PL
