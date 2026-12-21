/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routing
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.List.Swap

/-!
# Indexed compilation of a Plesník relay column

Read the input lanes in order. At a swap index, emit a crossing for that lane and the
next one, then skip the second lane of the crossing. This scan agrees with the recursive
decomposition of a layer of disjoint swaps.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.ForMathlib.List (map_sub_add_cancel)

variable {A : Type}

private def withSuccessor (xs : List A) : List (A × Option A) :=
  xs.zip (xs.tail.map some ++ [none])

private theorem withSuccessor_cons (a : A) (xs : List A) :
    withSuccessor (a :: xs) = (a, xs.head?) :: withSuccessor xs := by
  cases xs <;> rfl

private def pieceAt (ks : List ℕ) (i : ℕ) (a : A) (next : Option A) : List (ColumnPiece A) :=
  if ks.contains i then
    match next with
    | some b => [.crossing a b]
    | none => [.straight a]
  else if (ks.map (· + 1)).contains i then [] else [.straight a]

private def indexedPiecesAt (ks : List ℕ) (start : ℕ) (xs : List A) : List (ColumnPiece A) :=
  ((withSuccessor xs).zipIdx start).flatMap fun ((a, b), i) => pieceAt ks i a b

private theorem indexedPiecesAt_cons (ks : List ℕ) (start : ℕ) (a : A) (xs : List A) :
    indexedPiecesAt ks start (a :: xs) =
      pieceAt ks start a xs.head? ++ indexedPiecesAt ks (start + 1) xs := by
  simp only [indexedPiecesAt, withSuccessor_cons, List.zipIdx_cons, List.flatMap_cons]

private theorem zipIdx_shift {B : Type*} (xs : List B) (start : ℕ) :
    xs.zipIdx start = (xs.zipIdx).map fun (x, i) => (x, i + start) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  congr 1
  omega

private theorem mem_shift (ks : List ℕ) (i d : ℕ) :
    i + d ∈ ks.map (· + d) ↔ i ∈ ks := by
  constructor
  · intro h
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp h
    exact (Nat.add_right_cancel heq) ▸ hj
  · intro h
    exact List.mem_map.mpr ⟨i, h, rfl⟩

private theorem indexedPiecesAt_shift (ks earlier : List ℕ) (d : ℕ)
    (early : ∀ k ∈ earlier, k + 1 < d) (xs : List A) :
    indexedPiecesAt (earlier ++ ks.map (· + d)) d xs = indexedPiecesAt ks 0 xs := by
  simp only [indexedPiecesAt]
  rw [zipIdx_shift (withSuccessor xs) d, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨⟨a, b⟩, i⟩ _
  have skip : i + d ∉ earlier := fun hm => by have := early _ hm; omega
  have nextSkip : i + d ∉ earlier.map (· + 1) := by
    intro hm
    obtain ⟨k, hk, eq⟩ := List.mem_map.mp hm
    have := early _ hk
    omega
  have hs : (ks.map (· + d)).map (· + 1) = (ks.map (· + 1)).map (· + d) := by
    simp only [List.map_map, Function.comp_def, Nat.add_right_comm]
  simp only [pieceAt, List.contains_iff_mem, List.map_append, hs, List.mem_append, skip,
    nextSkip, false_or, mem_shift]

private theorem indexedPieces_eq (ks : List ℕ) (xs : List A)
    (disjoint : ks.Pairwise (fun k l => k + 1 < l)) :
    indexedPiecesAt ks 0 xs = columnPieces ks xs := by
  match ks, xs with
  | ks, [] =>
    cases ks with
    | nil => rfl
    | cons k ks => cases k <;> rfl
  | [], a :: tail =>
    have shifted : indexedPiecesAt [] 1 tail = indexedPiecesAt [] 0 tail :=
      indexedPiecesAt_shift [] [] 1 (by simp) tail
    rw [indexedPiecesAt_cons, Nat.zero_add, shifted, indexedPieces_eq [] tail disjoint]
    simp [pieceAt, columnPieces]
  | 0 :: ks, [a] =>
    simp [indexedPiecesAt, withSuccessor, pieceAt, columnPieces]
  | 0 :: ks, a :: b :: tail =>
    have hmin (k) (hk : k ∈ ks) : 2 ≤ k := (List.pairwise_cons.mp disjoint).1 k hk
    have hn : 1 ∉ ks := fun h => by have := hmin 1 h; omega
    have hne : 0 ∉ ks := fun h => by have := hmin 0 h; omega
    have htranslated : (ks.map (· - 2)).Pairwise (fun k l => k + 1 < l) := by
      rw [List.pairwise_map]
      apply (List.pairwise_cons.mp disjoint).2.imp_of_mem
      intro k l hk hl hlt
      have := hmin k hk
      have := hmin l hl
      omega
    have shifted := indexedPiecesAt_shift (ks.map (· - 2)) [0] 2 (by simp) tail
    rw [map_sub_add_cancel hmin] at shifted
    have hshift : indexedPiecesAt (0 :: ks) 2 tail = _ := shifted
    rw [indexedPiecesAt_cons, indexedPiecesAt_cons, Nat.zero_add, hshift,
      indexedPieces_eq _ tail htranslated]
    simp [pieceAt, hn, hne, columnPieces]
  | (k + 1) :: ks, a :: tail =>
    let starts := (k + 1) :: ks
    have hmin (j) (hj : j ∈ starts) : 1 ≤ j := by
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · have := (List.pairwise_cons.mp disjoint).1 j hj
        omega
    have hne : 0 ∉ starts := fun h => by have := hmin 0 h; omega
    have hd : (starts.map (· - 1)).Pairwise (fun k l => k + 1 < l) := by
      rw [List.pairwise_map]
      apply disjoint.imp_of_mem
      intro i j hi hj hlt
      have := hmin i hi
      have := hmin j hj
      omega
    have shifted := indexedPiecesAt_shift (starts.map (· - 1)) [] 1 (by simp) tail
    rw [map_sub_add_cancel hmin] at shifted
    rw [indexedPiecesAt_cons]
    change pieceAt starts 0 a tail.head? ++ indexedPiecesAt starts 1 tail = _
    rw [show indexedPiecesAt starts 1 tail = _ from shifted, indexedPieces_eq _ tail hd]
    have hzero : (starts.map (· + 1)).contains 0 = false := by
      simp
    have hstart : starts.contains 0 = false := by simpa using hne
    simp only [pieceAt, hstart, hzero, Bool.false_eq_true, ite_false, List.singleton_append]
    rfl
termination_by xs.length

/-- Decompose a layer by testing each lane index against the swap starts and ends. -/
def indexedColumnPieces (ks : List ℕ) (xs : List A) : List (ColumnPiece A) :=
  indexedPiecesAt ks 0 xs

/-- On a separated layer the indexed scan returns the pieces of the recursive decomposition. -/
theorem indexedColumnPieces_eq (ks : List ℕ) (xs : List A)
    (disjoint : ks.Pairwise (fun k l => k + 1 < l)) :
    indexedColumnPieces ks xs = columnPieces ks xs :=
  indexedPieces_eq ks xs disjoint

private def columnPieceCode : ColumnPiece A ≃ A ⊕ (A × A) where
  toFun
    | .straight a => .inl a
    | .crossing a b => .inr (a, b)
  invFun
    | .inl a => .straight a
    | .inr (a, b) => .crossing a b
  left_inv := by intro a; cases a <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

/-- The straight case has tag zero and one lane. The crossing case has tag one and
two lanes, with the lower lane framed before the upper lane. -/
def encColumnPiece (enc : A ↪ List Bool) : ColumnPiece A ↪ List Bool :=
  encOfEquiv columnPieceCode (encSum enc (encProd enc enc))

/-- Compile the straight and crossing pieces with separate polynomial-time handlers
that both read the original input. -/
theorem computableInPolyTime_columnPieceElim {X Y : Type} {ex : X ↪ List Bool}
    {ey : Y ↪ List Bool} {enc : A ↪ List Bool} {straight : X → A → Y}
    {crossing : X → A → A → Y}
    (hs : ComputableInPolyTime (fun p : X × A => straight p.1 p.2) (encProd ex enc) ey)
    (hc : ComputableInPolyTime (fun p : X × (A × A) => crossing p.1 p.2.1 p.2.2)
      (encProd ex (encProd enc enc)) ey) :
    ComputableInPolyTime
      (fun p : X × ColumnPiece A => match p.2 with
        | .straight a => straight p.1 a
        | .crossing a b => crossing p.1 a b)
      (encProd ex (encColumnPiece enc)) ey := by
  let code := encSum enc (encProd enc enc)
  have unpack : ComputableInPolyTime (fun p : X × ColumnPiece A => (p.1, columnPieceCode p.2))
      (encProd ex (encColumnPiece enc)) (encProd ex code) :=
    ComputableInPolyTime.of_eq (fun _ => rfl)
  have applyHandlers := sumElimSnd (left := straight)
    (right := fun x (args : A × A) => crossing x args.1 args.2) hs hc
  refine (applyHandlers.comp unpack).of_enc_eq ?_
  rintro ⟨x, p⟩
  cases p <;> simp only [Function.comp_apply, columnPieceCode, Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr]

private theorem computableInPolyTime_withSuccessor (enc : A ↪ List Bool) :
    ComputableInPolyTime (withSuccessor (A := A)) (encList enc)
      (encList (encProd enc (encSilentOption enc))) := by
  have tail := (map (optionSome enc)).comp (listTail enc)
  have rhs := (listAppend (encSilentOption enc)).comp
    (tail.prod (const [none]))
  exact (zip enc (encSilentOption enc)).comp (id'.prod rhs)

/-- Compute the pieces of a column in polynomial time from binary swap indices and framed lanes. -/
theorem computableInPolyTime_indexedColumnPieces (enc : A ↪ List Bool) :
    ComputableInPolyTime
      (fun p : List ℕ × List A => indexedColumnPieces p.1 p.2)
      (encProd (encList encNat) (encList enc)) (encList (encColumnPiece enc)) := by
  let input := encProd (encList encNat) (encList enc)
  let lane := encProd enc (encSilentOption enc)
  let indexed := encProd lane encUnary
  let arg := encProd input indexed
  let out := encColumnPiece enc
  have encodeLeft : ComputableInPolyTime (ColumnPiece.straight (A := A)) enc out :=
    (sumInl enc (encProd enc enc)).of_enc_eq (fun _ => rfl)
  have encodeRight : ComputableInPolyTime (fun p : A × A => ColumnPiece.crossing p.1 p.2)
      (encProd enc enc) out :=
    (sumInr enc (encProd enc enc)).of_enc_eq (fun _ => rfl)
  have read := snd input indexed
  have atLane := read.fst'
  have starts := (fst input indexed).fst'
  have ends := (map (binary_add' id' (const 1))).comp starts
  have pos := unary_to_binary.comp read.snd'
  have hit := contains starts pos
  have skip := contains ends pos
  have fallback := (cons out).comp ((encodeLeft.comp atLane.fst').prod (const []))
  have someCase : ComputableInPolyTime (fun p : ((List ℕ × List A) × ((A × Option A) × ℕ)) × A =>
      [ColumnPiece.crossing p.1.2.1.1 p.2]) (encProd arg enc) (encList out) := by
    have p := fst arg enc
    have crossed := encodeRight.comp ((atLane.fst'.comp p).prod (snd arg enc))
    exact (cons out).comp (crossed.prod (const []))
  have found := optionElimWithInput (body := fun p b => [ColumnPiece.crossing p.2.1.1 b])
    atLane.snd' fallback someCase
  have emit := hit.ite' found (skip.ite' (const []) fallback)
  have lanes := (zipIdx lane).comp ((computableInPolyTime_withSuccessor enc).comp
    (snd (encList encNat) (encList enc)))
  let step (_p : List ℕ × List A) (t : (A × Option A) × ℕ) :=
    pieceAt _p.1 t.2 t.1.1 t.1.2
  refine flatMapWithInput (f := step) lanes (emit.of_enc_eq ?_)
  rintro ⟨p, ⟨a, b⟩, i⟩
  cases b <;> rfl

end Cslib.Complexity.Plesnik.Layout
