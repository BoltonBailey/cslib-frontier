/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.WrappedDeBruijnSwitchSchedule
public import CslibFrontier.Computability.PolyTime.BitGateSchedule
public import CslibFrontier.Foundations.Data.BitString.List.ZModTwo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Tactic.PolyTime

/-!
# Wrapped routing from an executable permutation table

`wrappedDeBruijnPermutationTableSwitch` turns a complete little-endian word
permutation table into a static switch setting for the wrapped de Bruijn graph.
The descending gate schedule supplies the controls. Any remaining steps rotate
the word, which determines the endpoint adjustment needed for a longer clock.

## Main results

* `Cslib.PCP.wrappedDeBruijnRoute_permutationTableSwitch`: distinct starting words
  reach distinct vertices at each fixed step. The endpoint word is the specified
  permutation followed by rotation. Over a full clock cycle an endpoint can meet
  another route's starting vertex.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnTableBit`: native lookup in
  the precomputed gate tables from the unary stage and the little-endian word.
* `Cslib.PCP.wrappedDeBruijnTableRouteWord_eq`: the raw traversal gives the physical
  word reached by the typed route within one clock cycle.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnTableRouteWord`: native traversal
  from framed gate tables, a unary step count, and a raw word.
* `Cslib.PCP.wrappedDeBruijnRoute_rotateTable`: rotating the table entries in advance
  gives the desired endpoint permutation for the chosen number of physical steps.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnRotateTable`: native endpoint
  adjustment for a unary width and step count.
* `Cslib.PCP.wrappedDeBruijnRoutingEndpoint_eq`: the compiled and traversed table
  returns the little-endian bits of the desired destination.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnRoutingEndpoint`: native compilation
  and traversal from the framed permutation table and unary step count.
* `Cslib.PCP.wrappedDeBruijnTableWire_eq_some_iff`: a wire is emitted exactly at
  the selected routes' vertices before their endpoints.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnTableWire`: native wire lookup
  from precomputed gate tables and a framed list of source words.
* `Cslib.PCP.wrappedDeBruijnTableLayerWire_eq`: wire lookup against the staged
  routed-source array `Cslib.PCP.wrappedDeBruijnTableRouteLayers` agrees with
  `Cslib.PCP.wrappedDeBruijnTableWire`.
* `Cslib.PCP.exists_color_wrappedDeBruijnSelectedWire`: the executable wires
  carry each selected source color to its specified destination.
-/

public section

namespace Cslib.PCP

open Turing.MultiTapeTM ComputableInPolyTime

/-- Build the wrapped switch setting from a binary word table and a starting layer. -/
def wrappedDeBruijnPermutationTableSwitch {k m : ℕ} (perm : List ℕ) (ℓ₀ : Fin (m + 1)) :
    WrappedDeBruijnVertex k m → ZMod 2 :=
  wrappedDeBruijnTableSwitch (BitString.zmodEquivFin (k + 1)) (bitGateDownTables (k + 1) perm) ℓ₀

/-- A complete word permutation table routes every word from the chosen layer.
The endpoint includes the rotation by the elapsed number of steps. At each fixed
step through the endpoint the reached vertex is injective in the starting word. -/
theorem wrappedDeBruijnRoute_permutationTableSwitch {k m : ℕ} (perm : List ℕ)
    (π : Equiv.Perm (Fin (k + 1) → ZMod 2)) (ℓ₀ : Fin (m + 1)) (t : ℕ)
    (hmin : (k + 1) ^ 2 ≤ t) (hmax : t ≤ m + 1) (hlen : perm.length = 2 ^ (k + 1))
    (hperm : ∀ w, perm.getD (BitString.zmodEquivFin (k + 1) w).val 0 =
      (BitString.zmodEquivFin (k + 1) (π w)).val) :
    let dir := wrappedDeBruijnPermutationTableSwitch perm ℓ₀
    (∀ w j, (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ t).word j = π w (j - Fin.ofNat (k + 1) t)) ∧
      ∀ s ≤ t, Function.Injective fun w => wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s := by
  obtain ⟨hrows, hfold⟩ := bitGateDownTables_spec π perm hlen hperm
  exact wrappedDeBruijnRoute_tableSwitch (BitString.zmodEquivFin (k + 1)) _ π ℓ₀ t hmin hmax
    (hrows.imp fun _ _ h => h.2) hfold

/-- The raw bit lookup implements the switch setting of the compiled permutation
table, using the gate rows as precomputed input. -/
theorem wrappedDeBruijnPermutationTableSwitch_bit {k m : ℕ} (perm : List ℕ)
    (ℓ₀ : Fin (m + 1)) (v : WrappedDeBruijnVertex k m) :
    BitString.bitEquiv (wrappedDeBruijnPermutationTableSwitch perm ℓ₀ v) =
      wrappedDeBruijnTableBit (bitGateDownTables (k + 1) perm) (v.layer - ℓ₀).val
        (List.ofFn fun i => BitString.bitEquiv (v.word i)) :=
  bitEquiv_wrappedDeBruijnTableSwitch (bitGateDownTables (k + 1) perm) ℓ₀ v

private theorem polyTime_rotateBits {α : Type} {inp : α ↪ List Bool}
    {word : α → List Bool} {steps : α → ℕ}
    (hword : ComputableInPolyTime word inp encBits)
    (hsteps : ComputableInPolyTime steps inp encUnary) :
    ComputableInPolyTime (fun x => (word x).rotate (steps x)) inp encBits := by
  simp only [List.rotate_eq_drop_append_take_mod]
  polytime

/-- A framed list of gate rows in stage order. Each row is a framed list of binary
destination indices in word-index order. -/
abbrev encWrappedDeBruijnRoutingTables : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Native switch lookup in framed binary gate rows, a unary stage, and a raw
physical word. The algorithm is total on arbitrary tables and word lengths. -/
theorem computableInPolyTime_wrappedDeBruijnTableBit :
    ComputableInPolyTime
      (fun p : List (List ℕ) × (ℕ × List Bool) => wrappedDeBruijnTableBit p.1 p.2.1 p.2.2)
      (encProd encWrappedDeBruijnRoutingTables (encProd encUnary encBits)) encBool := by
  let input := encProd encWrappedDeBruijnRoutingTables (encProd encUnary encBits)
  have hrows := ComputableInPolyTime.fst encWrappedDeBruijnRoutingTables (encProd encUnary encBits)
  have hstage : ComputableInPolyTime (fun p => p.2.1) input encUnary := by
    polytime [input]
  have hrotate := polyTime_rotateBits (by polytime [input] :
    ComputableInPolyTime (fun p => p.2.2) input encBits) hstage
  have hkey := ComputableInPolyTime.bitsToNat.comp hrotate
  have hbit : ComputableInPolyTime
      (fun p => p.2.2.length - 1 - p.2.1 % p.2.2.length) input encUnary := by
    polytime [input]
  have hrow := ComputableInPolyTime.listGetDWithInput hrows hstage []
  have hout := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hrow hkey
  have hxor := ComputableInPolyTime.bool_xor.comp
    ((ComputableInPolyTime.binary_testBit hkey hbit).prod
      (ComputableInPolyTime.binary_testBit hout hbit))
  have htest : ComputableInPolyTime (fun p => decide (p.2.1 < p.1.length)) input encBool := by
    polytime [input]
  simpa only [wrappedDeBruijnTableBit, Function.comp_apply, ofBits_eq_lsbValue] using
    ComputableInPolyTime.ite_decide htest hxor (ComputableInPolyTime.const false)

private def tableWordStep (rows : List (List ℕ)) (word : List Bool) (stage : ℕ) : List Bool :=
  if word.isEmpty then [] else
    let last := word.length - 1
    (word.getD last false ^^ wrappedDeBruijnTableBit rows stage word) :: word.take last

/-- Follow the successive gate-table rows on a little-endian word. After the last
row, each further step is a zero-switch rotation. The empty word stays empty. -/
def wrappedDeBruijnTableRouteWord (rows : List (List ℕ)) (steps : ℕ) (word : List Bool) :
    List Bool :=
  (List.range steps).foldl (tableWordStep rows) word

private theorem tableWordStep_eq {k : ℕ} (rows : List (List ℕ)) (s : ℕ)
    (word : Fin (k + 1) → ZMod 2) (b : ZMod 2)
    (hb : wrappedDeBruijnTableBit rows s (List.ofFn (fun i => BitString.bitEquiv (word i))) =
      BitString.bitEquiv b) :
    tableWordStep rows (List.ofFn (fun i => BitString.bitEquiv (word i))) s =
      List.ofFn (fun i => BitString.bitEquiv (wrappedDeBruijnWordStep b word i)) := by
  have hp : List.ofFn (fun i => BitString.bitEquiv (word i)) =
      (List.ofFn fun i : Fin k => BitString.bitEquiv (word i.castSucc)) ++
        [BitString.bitEquiv (word (Fin.last k))] := by
    rw [List.ofFn_succ', List.concat_eq_append]
  simp only [tableWordStep, List.length_ofFn, Nat.add_sub_cancel, hb, wrappedDeBruijnWordStep]
  rw [hp]
  simp [Bool.add_eq_xor]

/-- Starting at any layer, the raw words match the corresponding route through
at most one clock cycle. The table at step zero belongs to the starting layer. -/
theorem wrappedDeBruijnTableRouteWord_eq {k m : ℕ} (rows : List (List ℕ))
    (ℓ₀ : Fin (m + 1)) (w : Fin (k + 1) → ZMod 2) (steps : ℕ) (hsteps : steps ≤ m + 1) :
    let dir := wrappedDeBruijnTableSwitch (BitString.zmodEquivFin (k + 1)) rows ℓ₀
    wrappedDeBruijnTableRouteWord rows steps (List.ofFn fun i => BitString.bitEquiv (w i)) =
      List.ofFn (fun i =>
        BitString.bitEquiv ((wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ steps).word i)) := by
  intro dir
  induction steps with
  | zero => rfl
  | succ s ih =>
    have hs : s < m + 1 := hsteps
    let v := wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s
    have hb : BitString.bitEquiv (dir v) = wrappedDeBruijnTableBit rows (v.layer - ℓ₀).val
        (List.ofFn fun i => BitString.bitEquiv (v.word i)) :=
      bitEquiv_wrappedDeBruijnTableSwitch rows ℓ₀ v
    rw [show (v.layer - ℓ₀).val = s by
      exact (val_wrappedDeBruijnRoute_sub_start dir ⟨w, ℓ₀⟩ s).trans (Nat.mod_eq_of_lt hs)] at hb
    unfold wrappedDeBruijnTableRouteWord at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih hs.le]
    exact tableWordStep_eq rows s v.word (dir v) hb.symm

/-- The raw traversal is native polynomial time in the framed binary gate
tables, unary step count, and raw word. Each step keeps the word length. -/
theorem computableInPolyTime_wrappedDeBruijnTableRouteWord :
    ComputableInPolyTime
      (fun p : List (List ℕ) × (ℕ × List Bool) => wrappedDeBruijnTableRouteWord p.1 p.2.1 p.2.2)
      (encProd encWrappedDeBruijnRoutingTables (encProd encUnary encBits)) encBits := by
  let input := encProd encWrappedDeBruijnRoutingTables (encProd encUnary encBits)
  have hrows := fst encWrappedDeBruijnRoutingTables (encProd encUnary encBits)
  have hcount : ComputableInPolyTime (fun p => p.2.1) input encUnary := by polytime [input]
  have hword : ComputableInPolyTime (fun p => p.2.2) input encBits := by polytime [input]
  let encStep := encProd (encProd encWrappedDeBruijnRoutingTables encBits) encUnary
  have hbit : ComputableInPolyTime
      (fun p => wrappedDeBruijnTableBit p.1.1 p.2 p.1.2) encStep encBool :=
    computableInPolyTime_wrappedDeBruijnTableBit.comp
      (encIn := encStep) (g := fun p => (p.1.1, p.2, p.1.2)) (by polytime [encStep])
  have hstep : ComputableInPolyTime
      (fun p => tableWordStep p.1.1 p.1.2 p.2) encStep encBits := by
    polytime [tableWordStep, encStep]
  refine foldlWith_of_bounded_growth hrows (range.comp hcount) hword hstep
    (growth := fun _ => 0) (PolyBounded.const 0) ?_
  intro p word s _
  cases word with
  | nil => rfl
  | cons a rest => simp [encBits_apply, tableWordStep]

/-- Rotate each destination word left by the number of routing steps. The
physical route rotates it back to the desired endpoint. -/
def wrappedDeBruijnRotateTable (width steps : ℕ) (perm : List ℕ) : List ℕ :=
  perm.map fun v => ofBits ((BitString.lowBits width v).rotate steps)

/-- Compile the endpoint permutation to descending gate tables for the chosen horizon. -/
def wrappedDeBruijnRoutingTables (width steps : ℕ) (perm : List ℕ) : List (List ℕ) :=
  bitGateDownTables width (wrappedDeBruijnRotateTable width steps perm)

/-- Compiling the adjusted table reaches the desired permutation exactly.
Different starting words reach different vertices at each fixed step. -/
theorem wrappedDeBruijnRoute_rotateTable {k m : ℕ} (perm : List ℕ)
    (π : Equiv.Perm (Fin (k + 1) → ZMod 2)) (ℓ₀ : Fin (m + 1)) (t : ℕ)
    (hmin : (k + 1) ^ 2 ≤ t) (hmax : t ≤ m + 1) (hlen : perm.length = 2 ^ (k + 1))
    (hperm : ∀ w, perm.getD (BitString.zmodEquivFin (k + 1) w).val 0 =
      (BitString.zmodEquivFin (k + 1) (π w)).val) :
    let dir := wrappedDeBruijnTableSwitch (BitString.zmodEquivFin (k + 1))
      (wrappedDeBruijnRoutingTables (k + 1) t perm) ℓ₀
    (∀ w, (wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ t).word = π w) ∧
      ∀ s ≤ t, Function.Injective fun w => wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s := by
  let δ := Fin.ofNat (k + 1) t
  let undo := Equiv.piCongrLeft' (fun _ : Fin (k + 1) => ZMod 2) (Equiv.subRight δ)
  let index := BitString.zmodEquivFin (k + 1)
  let table := wrappedDeBruijnRotateTable (k + 1) t perm
  have htable : ∀ w, table.getD (index w).val 0 = (index (π.trans undo w)).val := by
    intro w
    have hi : (index w).val < perm.length := by
      rw [hlen]
      exact (index w).isLt
    change (perm.map _).getD (index w).val 0 = _
    rw [List.getD_map_of_lt _ _ 0 0 hi, hperm]
    calc
      _ = ofBits ((List.ofFn fun j => BitString.bitEquiv (π w j)).rotate t) := by
        have hbits := BitString.zmodToBits_zmodEquivFin_symm (index (π w))
        rw [Equiv.symm_apply_apply] at hbits
        exact congrArg (fun bits : List Bool => ofBits (bits.rotate t)) hbits.symm
      _ = _ := by
        rw [List.rotate_ofFn, ofBits_ofFn]
        rfl
  have h := wrappedDeBruijnRoute_permutationTableSwitch table (π.trans undo) ℓ₀ t hmin hmax
    (by simpa only [table, wrappedDeBruijnRotateTable, List.length_map] using hlen) htable
  refine ⟨fun w => funext fun j => (h.1 w j).trans ?_, h.2⟩
  change π w (j - δ + δ) = π w j
  rw [sub_add_cancel]

/-- Adjust the framed list of binary destination indices in native polynomial
time, given the width and step count in unary. -/
theorem computableInPolyTime_wrappedDeBruijnRotateTable :
    ComputableInPolyTime (fun p => wrappedDeBruijnRotateTable p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encNat)) (encList encNat) := by
  let encPar := encProd encUnary encUnary
  let encRow := encProd encPar encNat
  have hbits : ComputableInPolyTime
      (fun p => BitString.lowBits p.1.1 p.2) encRow encBits := by polytime [encRow, encPar]
  have hsteps : ComputableInPolyTime (fun p => p.1.2) encRow encUnary := by
    polytime [encRow, encPar]
  exact mapWith (bitsToNat.comp (polyTime_rotateBits hbits hsteps))
    (fst encPar (encList encNat)) (snd encPar (encList encNat))

/-- Compile the framed list of binary destination indices in native polynomial
time from its unary word width and step count. -/
theorem computableInPolyTime_wrappedDeBruijnRoutingTables :
    ComputableInPolyTime (fun p => wrappedDeBruijnRoutingTables p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encNat)) encWrappedDeBruijnRoutingTables := by
  have hwidth : ComputableInPolyTime (fun p => p.1.1)
      (encProd (encProd encUnary encUnary) (encList encNat)) encUnary := by polytime
  exact computableInPolyTime_bitGateDownTables.comp
    (hwidth.prod computableInPolyTime_wrappedDeBruijnRotateTable)

/-- Compute the endpoint of the compiled route. The starting word supplies the
width and the output uses the same little-endian representation. -/
def wrappedDeBruijnRoutingEndpoint (steps : ℕ) (perm : List ℕ) (word : List Bool) : List Bool :=
  wrappedDeBruijnTableRouteWord (wrappedDeBruijnRoutingTables word.length steps perm) steps word

/-- After enough steps to read every gate table, an encoded permutation sends each
raw starting word to the bits of its specified destination. -/
theorem wrappedDeBruijnRoutingEndpoint_eq {k : ℕ} (perm : List ℕ)
    (π : Equiv.Perm (Fin (k + 1) → ZMod 2)) (t : ℕ) (hmin : (k + 1) ^ 2 ≤ t)
    (hlen : perm.length = 2 ^ (k + 1))
    (hperm : ∀ w, perm.getD (BitString.zmodEquivFin (k + 1) w).val 0 =
      (BitString.zmodEquivFin (k + 1) (π w)).val)
    (w : Fin (k + 1) → ZMod 2) :
    wrappedDeBruijnRoutingEndpoint t perm (List.ofFn fun i => BitString.bitEquiv (w i)) =
      List.ofFn (fun i => BitString.bitEquiv (π w i)) := by
  let rows := wrappedDeBruijnRoutingTables (k + 1) t perm
  have h := wrappedDeBruijnTableRouteWord_eq rows (0 : Fin (t + 1)) w t (Nat.le_succ t)
  change wrappedDeBruijnTableRouteWord rows t (List.ofFn fun i => BitString.bitEquiv (w i)) =
    List.ofFn (fun i => BitString.bitEquiv
      ((wrappedDeBruijnRoute (wrappedDeBruijnTableSwitch (BitString.zmodEquivFin (k + 1)) rows 0)
        ⟨w, (0 : Fin (t + 1))⟩ t).word i)) at h
  rw [(wrappedDeBruijnRoute_rotateTable perm π (0 : Fin (t + 1)) t hmin (Nat.le_succ t) hlen
    hperm).1 w] at h
  simpa only [wrappedDeBruijnRoutingEndpoint, List.length_ofFn, rows] using h

/-- Compile the tables once and traverse a native route. The step count is unary,
the table consists of framed binary indices, and the input word is a raw bit string. -/
theorem computableInPolyTime_wrappedDeBruijnRoutingEndpoint :
    ComputableInPolyTime (fun p => wrappedDeBruijnRoutingEndpoint p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) encBits)) encBits := by
  let inp := encProd encUnary (encProd (encList encNat) encBits)
  have hsteps := fst encUnary (encProd (encList encNat) encBits)
  have hperm : ComputableInPolyTime (fun p => p.2.1) inp (encList encNat) := by polytime [inp]
  have hword : ComputableInPolyTime (fun p => p.2.2) inp encBits := by polytime [inp]
  have hrows := computableInPolyTime_wrappedDeBruijnRoutingTables.comp
    ((hword.length_bits_comp.prod hsteps).prod hperm)
  exact computableInPolyTime_wrappedDeBruijnTableRouteWord.comp (hrows.prod (hsteps.prod hword))

/-- A wire query for a set of selected starting words in one routing segment. -/
structure WrappedDeBruijnTableWireQuery where
  /-- Precomputed descending gate rows. -/
  rows : List (List ℕ)
  /-- The selected starting words in little-endian order. -/
  sources : List (List Bool)
  /-- The number of steps in the segment. -/
  steps : ℕ
  /-- The queried layer's offset from the starting layer. -/
  stage : ℕ
  /-- The physical word at the queried vertex. -/
  word : List Bool

/-- Frame the binary gate rows and source words, then the unary segment length,
unary layer offset and raw queried word. -/
enc_structure encWrappedDeBruijnTableWireQuery : WrappedDeBruijnTableWireQuery where
  rows : encWrappedDeBruijnRoutingTables, sources : (encList encBits),
  steps : encUnary, stage : encUnary, word : encBits

/-- Look up the outgoing wire at a vertex on a selected route before its endpoint. -/
def wrappedDeBruijnTableWire (q : WrappedDeBruijnTableWireQuery) : Option Bool :=
  if decide (q.stage < q.steps) &&
      q.sources.any (fun w => decide (wrappedDeBruijnTableRouteWord q.rows q.stage w = q.word)) then
    some (wrappedDeBruijnTableBit q.rows q.stage q.word)
  else none

/-- At a zero-step horizon no stage precedes the endpoint, so no wire is emitted. -/
@[simp]
theorem wrappedDeBruijnTableWire_zero (rows : List (List ℕ)) (sources : List (List Bool))
    (stage : ℕ) (word : List Bool) :
    wrappedDeBruijnTableWire ⟨rows, sources, 0, stage, word⟩ = none := by
  simp [wrappedDeBruijnTableWire]

/-- The raw query returns the typed switch bit precisely when a selected source
reaches the queried vertex at a step strictly before the end of the segment. -/
theorem wrappedDeBruijnTableWire_eq_some_iff {k m : ℕ} (rows : List (List ℕ))
    (sources : List (Fin (k + 1) → ZMod 2)) (ℓ₀ : Fin (m + 1)) (steps : ℕ)
    (hsteps : steps ≤ m + 1) (v : WrappedDeBruijnVertex k m) (b : Bool) :
    let dir := wrappedDeBruijnTableSwitch (BitString.zmodEquivFin (k + 1)) rows ℓ₀
    wrappedDeBruijnTableWire
      ⟨rows, sources.map BitString.zmodToBits, steps, (v.layer - ℓ₀).val,
        BitString.zmodToBits v.word⟩ = some b ↔
      (∃ w ∈ sources, ∃ s < steps, wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s = v) ∧
      b = BitString.bitEquiv (dir v) := by
  intro dir
  let stage := (v.layer - ℓ₀).val
  have hinj : Function.Injective (BitString.zmodToBits (k := k + 1)) :=
    Function.LeftInverse.injective BitString.bitsToZMod_zmodToBits
  have hguard : (decide (stage < steps) &&
      (sources.map BitString.zmodToBits).any
        (fun w => decide (wrappedDeBruijnTableRouteWord rows stage w =
          BitString.zmodToBits v.word))) = true ↔
      ∃ w ∈ sources, ∃ s < steps, wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s = v := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro ⟨hs, w, hw, he⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      have hword := wrappedDeBruijnTableRouteWord_eq rows ℓ₀ u stage (hs.le.trans hsteps)
      refine ⟨u, hu, stage, hs, WrappedDeBruijnVertex.ext (hinj (hword.symm.trans he)) ?_⟩
      have hl : (wrappedDeBruijnRoute dir ⟨u, ℓ₀⟩ stage).layer - ℓ₀ = v.layer - ℓ₀ :=
        Fin.ext ((val_wrappedDeBruijnRoute_sub_start dir ⟨u, ℓ₀⟩ stage).trans
          (Nat.mod_eq_of_lt (hs.trans_le hsteps)))
      simpa only [sub_add_cancel] using congrArg (· + ℓ₀) hl
    · rintro ⟨u, hu, s, hs, he⟩
      have hstage : stage = s := by
        change (v.layer - ℓ₀).val = s
        rw [← he, val_wrappedDeBruijnRoute_sub_start, Nat.mod_eq_of_lt (hs.trans_le hsteps)]
      refine ⟨hstage ▸ hs, BitString.zmodToBits u, List.mem_map_of_mem hu, ?_⟩
      rw [hstage]
      exact (wrappedDeBruijnTableRouteWord_eq rows ℓ₀ u s (hs.le.trans hsteps)).trans
        (congrArg (BitString.zmodToBits ∘ WrappedDeBruijnVertex.word) he)
  have hbit : BitString.bitEquiv (dir v) =
      wrappedDeBruijnTableBit rows stage (BitString.zmodToBits v.word) :=
    bitEquiv_wrappedDeBruijnTableSwitch rows ℓ₀ v
  unfold wrappedDeBruijnTableWire
  split_ifs with h
  · rw [Option.some.injEq, ← hbit, iff_true_intro (hguard.mp h), true_and, eq_comm]
  · exact ⟨(fun hn => nomatch hn), fun hr => (h (hguard.mpr hr.1)).elim⟩

/-- Query wires in native polynomial time by scanning the selected sources.
Each comparison follows the precomputed tables for the unary stage offset. -/
theorem computableInPolyTime_wrappedDeBruijnTableWire :
    ComputableInPolyTime wrappedDeBruijnTableWire encWrappedDeBruijnTableWireQuery
      (encOption encBool) := by
  let par := encProd encWrappedDeBruijnRoutingTables (encProd encUnary encBits)
  let encTest := encProd par encBits
  have hroute : ComputableInPolyTime
      (fun p => wrappedDeBruijnTableRouteWord p.1.1 p.1.2.1 p.2) encTest encBits :=
    computableInPolyTime_wrappedDeBruijnTableRouteWord.comp
      (encIn := encTest) (g := fun p => (p.1.1, p.1.2.1, p.2))
      (by polytime [encTest, par])
  have hcmp : ComputableInPolyTime
      (fun p => decide (wrappedDeBruijnTableRouteWord p.1.1 p.1.2.1 p.2 = p.1.2.2))
      encTest encBool := decide_eq' hroute (by polytime [encTest, par])
  have hpar : ComputableInPolyTime (fun q => (q.rows, q.stage, q.word))
      encWrappedDeBruijnTableWireQuery par := by polytime [par]
  have hscan := anyWith hcmp hpar (encWrappedDeBruijnTableWireQuery_sources_polyTime id')
  have hstage : ComputableInPolyTime (fun q => decide (q.stage < q.steps))
      encWrappedDeBruijnTableWireQuery encBool := by polytime
  have hbit : ComputableInPolyTime (fun q => wrappedDeBruijnTableBit q.rows q.stage q.word)
      encWrappedDeBruijnTableWireQuery encBool :=
    computableInPolyTime_wrappedDeBruijnTableBit.comp hpar
  exact ite (bool_and.comp (hstage.prod hscan)) ((optionSome encBool).comp hbit) (const none)

private theorem wrappedDeBruijnTableRouteWord_succ (rows : List (List ℕ)) (s : ℕ)
    (word : List Bool) :
    wrappedDeBruijnTableRouteWord rows (s + 1) word =
      tableWordStep rows (wrappedDeBruijnTableRouteWord rows s word) s := by
  simp only [wrappedDeBruijnTableRouteWord, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

private def tableRouteLayersAux (rows : List (List ℕ)) :
    ℕ → List (List Bool) → ℕ → Array (List (List Bool)) → Array (List (List Bool))
  | _, _, 0, acc => acc
  | stage, cur, rem + 1, acc =>
    tableRouteLayersAux rows (stage + 1)
      (cur.map (tableWordStep rows · stage)) rem (acc.push cur)

/-- Precompute the routed source words at each stage below `steps` by advancing the active
word list one gate-table row at a time. -/
def wrappedDeBruijnTableRouteLayers (rows : List (List ℕ)) (sources : List (List Bool))
    (steps : ℕ) : Array (List (List Bool)) :=
  tableRouteLayersAux rows 0 sources steps (Array.mkEmpty steps)

private theorem tableRouteLayersAux_getElem? (rows : List (List ℕ))
    (sources : List (List Bool)) (stage rem : ℕ) (acc : Array (List (List Bool)))
    (hacc : acc.size = stage)
    (hprev : ∀ j < stage,
      acc[j]? = some (sources.map (wrappedDeBruijnTableRouteWord rows j))) :
    ∀ j < stage + rem,
      (tableRouteLayersAux rows stage
        (sources.map (wrappedDeBruijnTableRouteWord rows stage)) rem acc)[j]? =
        some (sources.map (wrappedDeBruijnTableRouteWord rows j)) := by
  induction rem generalizing stage acc with
  | zero => exact hprev
  | succ rem ih =>
    intro j hj
    rw [tableRouteLayersAux, List.map_map, Function.comp_def]
    simp only [← wrappedDeBruijnTableRouteWord_succ]
    refine ih (stage + 1) (acc.push _) (by simp [hacc]) (fun i hi => ?_) j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega)]
      exact hprev i hlt
    · simp [← hacc]

/-- Each stage below `steps` stores the selected source words routed to that stage. -/
theorem getElem?_wrappedDeBruijnTableRouteLayers (rows : List (List ℕ))
    (sources : List (List Bool)) {steps j : ℕ} (hj : j < steps) :
    (wrappedDeBruijnTableRouteLayers rows sources steps)[j]? =
      some (sources.map (wrappedDeBruijnTableRouteWord rows j)) := by
  have h0 : sources.map (wrappedDeBruijnTableRouteWord rows 0) = sources :=
    List.map_id sources
  simpa only [wrappedDeBruijnTableRouteLayers, h0] using
    tableRouteLayersAux_getElem? rows sources 0 steps (Array.mkEmpty steps)
      (by simp) (fun _ h => absurd h (Nat.not_lt_zero _)) j (by omega)

/-- Look up the outgoing wire at `(stage, word)` against a precomputed per-stage array of
routed source words from `wrappedDeBruijnTableRouteLayers`. -/
@[expose, inline]
def wrappedDeBruijnTableLayerWire (rows : List (List ℕ))
    (routeLayers : Array (List (List Bool))) (steps stage : ℕ) (word : List Bool) :
    Option Bool :=
  if decide (stage < steps) && (routeLayers[stage]?.getD []).any (fun w => decide (w = word)) then
    some (wrappedDeBruijnTableBit rows stage word)
  else none

/-- At a zero-step horizon the cached route-layer wire lookup always returns `none`. -/
@[simp]
theorem wrappedDeBruijnTableLayerWire_zero (rows : List (List ℕ))
    (routeLayers : Array (List (List Bool))) (stage : ℕ) (word : List Bool) :
    wrappedDeBruijnTableLayerWire rows routeLayers 0 stage word = none := by
  simp [wrappedDeBruijnTableLayerWire]

/-- Querying the precomputed route-layer array agrees unconditionally with
`wrappedDeBruijnTableWire` on any gate tables, source list, horizon, stage, and word. -/
@[simp]
theorem wrappedDeBruijnTableLayerWire_eq (rows : List (List ℕ))
    (sources : List (List Bool)) (steps stage : ℕ) (word : List Bool) :
    wrappedDeBruijnTableLayerWire rows
      (wrappedDeBruijnTableRouteLayers rows sources steps) steps stage word =
      wrappedDeBruijnTableWire ⟨rows, sources, steps, stage, word⟩ := by
  unfold wrappedDeBruijnTableLayerWire wrappedDeBruijnTableWire
  by_cases hs : stage < steps
  · simp only [hs, decide_true, Bool.true_and,
      getElem?_wrappedDeBruijnTableRouteLayers rows sources hs, Option.getD_some,
      List.any_map, Function.comp_def]
  · simp only [hs, decide_false, Bool.false_and]

/-- Use the raw wire query as a wire assignment on typed vertices. -/
def wrappedDeBruijnSelectedWire {k m : ℕ} (rows : List (List ℕ))
    (sources : List (Fin (k + 1) → ZMod 2)) (ℓ₀ : Fin (m + 1)) (steps : ℕ)
    (v : WrappedDeBruijnVertex k m) : Option (ZMod 2) :=
  let query : WrappedDeBruijnTableWireQuery :=
    ⟨rows, sources.map BitString.zmodToBits, steps, (v.layer - ℓ₀).val, BitString.zmodToBits v.word⟩
  (wrappedDeBruijnTableWire query).map BitString.bitEquiv.symm

/-- A typed selected-wire lookup reads the serialized vertex at its offset from the start. -/
theorem wrappedDeBruijnSelectedWire_apply {k m : ℕ} (rows : List (List ℕ))
    (sources : List (Fin (k + 1) → ZMod 2)) (ℓ₀ : Fin (m + 1)) (steps : ℕ)
    (v : WrappedDeBruijnVertex k m) :
    wrappedDeBruijnSelectedWire rows sources ℓ₀ steps v =
      (wrappedDeBruijnTableWire ⟨rows, sources.map BitString.zmodToBits, steps,
        (v.layer - ℓ₀).val, BitString.zmodToBits v.word⟩).map BitString.bitEquiv.symm := by
  unfold wrappedDeBruijnSelectedWire
  rfl

/-- A typed wire is present precisely at an occupied route step and points in
the direction of the compiled switch. -/
theorem wrappedDeBruijnSelectedWire_eq_some_iff {k m : ℕ} (rows : List (List ℕ))
    (sources : List (Fin (k + 1) → ZMod 2)) (ℓ₀ : Fin (m + 1)) (steps : ℕ)
    (hsteps : steps ≤ m + 1) (v : WrappedDeBruijnVertex k m) (d : ZMod 2) :
    let dir := wrappedDeBruijnTableSwitch (BitString.zmodEquivFin (k + 1)) rows ℓ₀
    wrappedDeBruijnSelectedWire rows sources ℓ₀ steps v = some d ↔
      (∃ w ∈ sources, ∃ s < steps, wrappedDeBruijnRoute dir ⟨w, ℓ₀⟩ s = v) ∧ d = dir v := by
  intro dir
  rw [wrappedDeBruijnSelectedWire, Option.map_eq_some_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hr, rfl⟩ :=
      (wrappedDeBruijnTableWire_eq_some_iff rows sources ℓ₀ steps hsteps v b).mp hb
    exact ⟨hr, BitString.bitEquiv.symm_apply_apply _⟩
  · rintro ⟨hr, rfl⟩
    refine ⟨BitString.bitEquiv (dir v), ?_, BitString.bitEquiv.symm_apply_apply _⟩
    exact (wrappedDeBruijnTableWire_eq_some_iff rows sources ℓ₀ steps hsteps v _).mpr ⟨hr, rfl⟩

/-- Before a full clock cycle, the compiled wire assignment carries each selected
starting color to its specified destination and admits a coloring satisfying every
wire constraint. The endpoint may wrap across layer zero. The strict bound
`steps ≤ m` keeps it off the source layer, where a permuted endpoint could
otherwise force two different source colors to agree. -/
theorem exists_color_wrappedDeBruijnSelectedWire {A : Type*} [Inhabited A] {k m : ℕ}
    (perm : List ℕ) (π : Equiv.Perm (Fin (k + 1) → ZMod 2))
    (sources : List (Fin (k + 1) → ZMod 2)) (ℓ₀ : Fin (m + 1)) (steps : ℕ)
    (hmin : (k + 1) ^ 2 ≤ steps) (hsteps : steps ≤ m) (hlen : perm.length = 2 ^ (k + 1))
    (hperm : ∀ w, perm.getD (BitString.zmodEquivFin (k + 1) w).val 0 =
      (BitString.zmodEquivFin (k + 1) (π w)).val)
    (val : {w // w ∈ sources} → A) :
    let rows := wrappedDeBruijnRoutingTables (k + 1) steps perm
    let wire := wrappedDeBruijnSelectedWire rows sources ℓ₀ steps
    ∃ color : WrappedDeBruijnVertex k m → A,
      (∀ w : {w // w ∈ sources}, color ⟨w.val, ℓ₀⟩ = val w) ∧
      (∀ v, (wrappedDeBruijnWireInstance A k m wire).Valid color v) ∧
      ∀ w : {w // w ∈ sources}, color ⟨π w.val, ℓ₀ + Fin.ofNat (m + 1) steps⟩ = val w := by
  intro rows wire
  let dir := wrappedDeBruijnTableSwitch (BitString.zmodEquivFin (k + 1)) rows ℓ₀
  let src (w : {w // w ∈ sources}) : WrappedDeBruijnVertex k m := ⟨w.val, ℓ₀⟩
  have hcycle := hsteps.trans (Nat.le_succ m)
  have hroute := wrappedDeBruijnRoute_rotateTable perm π ℓ₀ steps hmin hcycle hlen hperm
  have hon (w : {w // w ∈ sources}) (s : ℕ) (hs : s < steps) :
      wire (wrappedDeBruijnRoute dir (src w) s) = some (dir (wrappedDeBruijnRoute dir (src w) s)) :=
    (wrappedDeBruijnSelectedWire_eq_some_iff rows sources ℓ₀ steps hcycle _ _).mpr
      ⟨⟨w.val, w.property, s, hs, rfl⟩, rfl⟩
  have hoff (v : WrappedDeBruijnVertex k m) (hv : wire v ≠ none) :
      ∃ w : {w // w ∈ sources}, ∃ s < steps, wrappedDeBruijnRoute dir (src w) s = v := by
    cases h : wire v with
    | none => exact (hv h).elim
    | some d =>
      obtain ⟨w, hw, s, hs, hr⟩ :=
        ((wrappedDeBruijnSelectedWire_eq_some_iff rows sources ℓ₀ steps hcycle v d).mp h).1
      exact ⟨⟨w, hw⟩, s, hs, hr⟩
  obtain ⟨color, hsrc, hvalid⟩ := exists_color_wrappedDeBruijnWireInstance
    hsteps (fun _ _ => rfl) (fun s hs => (hroute.2 s hs).comp Subtype.val_injective) hon hoff val
  refine ⟨color, hsrc, hvalid, fun w => ?_⟩
  have he : wrappedDeBruijnRoute dir (src w) steps =
      ⟨π w.val, ℓ₀ + Fin.ofNat (m + 1) steps⟩ :=
    WrappedDeBruijnVertex.ext (hroute.1 w.val) (wrappedDeBruijnRoute_layer dir (src w) steps)
  rw [← he, color_wrappedDeBruijnRoute_eq (hon w) (fun s _ => hvalid _)]
  exact hsrc w

/-- Two selected words with different colors swap across the clock boundary in
one step on a two-layer graph. -/
private example :
    let index := BitString.zmodEquivFin 1
    let sources := [index.symm 0, index.symm 1]
    let rows := wrappedDeBruijnRoutingTables 1 1 [1, 0]
    let wire := wrappedDeBruijnSelectedWire rows sources (1 : Fin 2) 1
    ∃ color : WrappedDeBruijnVertex 0 1 → Bool,
      (∀ v, (wrappedDeBruijnWireInstance Bool 0 1 wire).Valid color v) ∧
      color ⟨index.symm 0, 1⟩ = false ∧ color ⟨index.symm 1, 0⟩ = false ∧
      color ⟨index.symm 1, 1⟩ = true ∧ color ⟨index.symm 0, 0⟩ = true := by
  intro index sources rows wire
  let swap := Equiv.swap (0 : Fin 2) 1
  let π := (index.trans swap).trans index.symm
  let val (w : {w // w ∈ sources}) := decide (index w.val = 1)
  have hraw : ∀ i : Fin 2, ([1, 0] : List ℕ).getD i.val 0 = (swap i).val := by
    decide +revert
  have hperm (w : Fin 1 → ZMod 2) :
      ([1, 0] : List ℕ).getD (index w).val 0 = (index (π w)).val := by
    simpa only [π, Equiv.trans_apply, Equiv.apply_symm_apply] using hraw (index w)
  obtain ⟨color, hsrc, hvalid, hdst⟩ := exists_color_wrappedDeBruijnSelectedWire
    [1, 0] π sources (1 : Fin 2) 1 (by decide) (by decide) (by decide) hperm val
  let lo : {w // w ∈ sources} := ⟨index.symm 0, List.mem_cons_self⟩
  let hi : {w // w ∈ sources} := ⟨index.symm 1, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have hlo : π lo.val = index.symm 1 := by simp [π, lo, swap]
  have hhi : π hi.val = index.symm 0 := by simp [π, hi, swap]
  refine ⟨color, hvalid, ?_, ?_, ?_, ?_⟩
  · simpa [val, lo] using hsrc lo
  · have h := hdst lo
    rw [hlo] at h
    simpa [val, lo] using h
  · simpa [val, hi] using hsrc hi
  · have h := hdst hi
    rw [hhi] at h
    simpa [val, hi] using h

/-- The selected source reaches the query word at step one. A different word
or a segment ending at that step has no outgoing wire. -/
private example :
    let q : WrappedDeBruijnTableWireQuery := ⟨[[2, 3, 0, 1]], [[false, false]], 2, 1, [true, false]⟩
    wrappedDeBruijnTableWire q = some false ∧
      wrappedDeBruijnTableWire {q with word := [false, true]} = none ∧
      wrappedDeBruijnTableWire {q with steps := 1} = none := by decide

/-- Ten steps rotate three-bit destinations by a single place. This distinguishes
the direction of the adjustment even when the input table is the identity. -/
private example : wrappedDeBruijnRotateTable 3 10 (List.range 8) =
    [0, 4, 1, 5, 2, 6, 3, 7] := by decide

/-- The first step uses the supplied switch and the remaining two steps rotate
after the table is exhausted. -/
private example : wrappedDeBruijnTableRouteWord [[2, 3, 0, 1]] 3 [false, false] =
    [true, false] := by decide

/-- The second row flips bit one of the rotated index three. Rotating the word
in the other direction gives a different lookup, and a missing stage reads zero. -/
private example :
    let rows := [[], [0, 3, 2, 1, 4, 5, 6, 7]]
    wrappedDeBruijnTableBit rows 1 [false, true, true] = true ∧
      wrappedDeBruijnTableBit rows 2 [false, true, true] = false := by decide

/-- Five steps on six layers wrap from layer four to layer three. The extra
rotation moves the set bit to the high position. The adjusted table reaches the
same destination word as the supplied swap. -/
private example :
    let index := BitString.zmodEquivFin 2
    let dir : WrappedDeBruijnVertex 1 5 → ZMod 2 :=
      wrappedDeBruijnPermutationTableSwitch [1, 0, 2, 3] 4
    let dest := wrappedDeBruijnRoute dir ⟨index.symm 0, 4⟩ 5
    (index dest.word).val = 2 ∧ dest.layer.val = 3 ∧
      wrappedDeBruijnRoutingEndpoint 5 [1, 0, 2, 3] [false, false] = [true, false] := by
  intro index dir dest
  let swap := Equiv.swap (0 : Fin 4) 1
  let π := (index.trans swap).trans index.symm
  have hraw : ∀ i : Fin 4, ([1, 0, 2, 3] : List ℕ).getD i.val 0 = (swap i).val := by
    decide +revert
  have hperm (w : Fin 2 → ZMod 2) :
      ([1, 0, 2, 3] : List ℕ).getD (index w).val 0 = (index (π w)).val := by
    simpa only [π, Equiv.trans_apply, Equiv.apply_symm_apply] using hraw (index w)
  have h := (wrappedDeBruijnRoute_permutationTableSwitch [1, 0, 2, 3] π (4 : Fin 6) 5
    (by decide) (by decide) (by decide) hperm).1 (index.symm 0)
  refine ⟨?_, ?_, ?_⟩
  · change (index (wrappedDeBruijnRoute dir ⟨index.symm 0, 4⟩ 5).word).val = 2
    rw [show (wrappedDeBruijnRoute dir ⟨index.symm 0, 4⟩ 5).word = _ from funext h]
    decide
  · change (wrappedDeBruijnRoute dir ⟨index.symm 0, 4⟩ 5).layer.val = 3
    rw [val_wrappedDeBruijnRoute_layer]
    decide
  · have h := wrappedDeBruijnRoutingEndpoint_eq [1, 0, 2, 3] π 5 (by decide)
      (by decide) hperm (index.symm 0)
    have hv : π (index.symm 0) = index.symm 1 := by
      change index.symm (swap (index (index.symm 0))) = index.symm 1
      rw [Equiv.apply_symm_apply]
      rfl
    change wrappedDeBruijnRoutingEndpoint 5 [1, 0, 2, 3] (BitString.zmodToBits (index.symm 0)) =
      BitString.zmodToBits (π (index.symm 0)) at h
    rw [hv, BitString.zmodToBits_zmodEquivFin_symm (k := 2) 0,
      BitString.zmodToBits_zmodEquivFin_symm (k := 2) 1] at h
    exact h

end Cslib.PCP
