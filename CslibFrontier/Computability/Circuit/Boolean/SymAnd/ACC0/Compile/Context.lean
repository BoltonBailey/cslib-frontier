/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compile.Spec
public import CslibFrontier.Foundations.Data.Finset.DecodeFinEquiv
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Context, unified subset enumeration, and slot invariants for `ACC⁰ → SYM ∘ AND` compilation

Shared data structures, polynomial-time enumerator/context builders, and semantic invariants
backing `Compile.Collapse` and `Compile`.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.sublistsLenLeCapped`: unified capped sublist
  enumerator.
* `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.CompileCtx`, `.encCompileCtx`, `.buildCtxWithLog`,
  `.CtxValid`: precomputed circuit compilation context and validity invariant.
* `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.slotOffset`, `.slotToNat`, `.slotEquiv`,
  `.decodeWList`, `.WListRep`: slot bijection and weighted gate-list representation.
* `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.topMulti`, `.initW0`, `.budgetExpOf`: unified initial
  multi-output top layer and budget-exponent envelope.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.computableInPolyTime_sublistsLenLeCapped`,
  `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.sublistsLenLeCapped_eq`,
  `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.map_decodeFinEquiv_sublists_filter`,
  `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.length_sublists_range_filter_le`,
  `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.ctxValid_buildCtxWithLog`,
  `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.computableInPolyTime_buildCtxWithLog`,
  `Cslib.Circuits.Boolean.SymAnd.ACC0Compile.wListRep_initW0`.

## References

* [R. Beigel, J. Tarui, *On ACC*][BeigelTarui1994]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ACC0Compile

open Finset BitString Turing.MultiTapeTM
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ACC0ToSymAnd
open Cslib.BinaryField

/-! ### 1. Unified budget-capped sublist enumerator (`sublistsLenLeCapped`) -/

private def sublistsLenStep (par : ℕ × ℕ) (acc : List (List ℕ)) (a : ℕ) : List (List ℕ) :=
  (acc ++ (acc.filter fun s => decide (s.length < par.1)).map (a :: ·)).take par.2

/-- Budget-capped enumeration of all sublists of `L` of length at most `D`, truncating intermediate
lists at length `U`. -/
def sublistsLenLeCapped (L : List ℕ) (D U : ℕ) : List (List ℕ) :=
  L.reverse.foldl (sublistsLenStep (D, U)) [[]]

private structure SublistArg where
  L : List ℕ
  D : ℕ
  U : ℕ

private enc_structure encSublistArg : SublistArg where
  L : (encList encUnary), D : encUnary, U : encUnary

/-- `sublistsLenLeCapped` runs in polynomial time in unary `L`, `D`, and `U`. -/
@[fun_prop]
theorem computableInPolyTime_sublistsLenLeCapped {α : Type} {encIn : α ↪ List Bool}
    {fL : α → List ℕ} {fD fU : α → ℕ}
    (hL : ComputableInPolyTime fL encIn (encList encUnary))
    (hD : ComputableInPolyTime fD encIn encUnary)
    (hU : ComputableInPolyTime fU encIn encUnary) :
    ComputableInPolyTime (fun a => sublistsLenLeCapped (fL a) (fD a) (fU a))
      encIn (encList (encList encUnary)) := by
  have hstep : ComputableInPolyTime (fun ⟨⟨par, acc⟩, a⟩ => sublistsLenStep par acc a)
      (encProd (encProd (encProd encUnary encUnary) (encList (encList encUnary))) encUnary)
      (encList (encList encUnary)) := by
    unfold sublistsLenStep
    polytime
  have hcore : ComputableInPolyTime (fun p : SublistArg => sublistsLenLeCapped p.L p.D p.U)
      encSublistArg (encList (encList encUnary)) :=
    ComputableInPolyTime.foldlWith_inv (par := fun p : SublistArg => (p.D, p.U))
      (list := fun p => p.L.reverse) (init := fun _ => [[]])
      (by fun_prop) (by polytime) (by fun_prop) hstep
      (fun p acc => acc.length ≤ p.U + 1 ∧ ∀ s ∈ acc, s.length ≤ p.D ∧ ∀ x ∈ s, x ∈ p.L)
      (fun _ => ⟨by simp, fun s hs => by simp [List.mem_singleton.1 hs]⟩)
      (fun p acc a ha ⟨_, hmem⟩ => by
        refine ⟨(List.length_take_le _ _).trans (Nat.le_succ _), fun s hs => ?_⟩
        rcases List.mem_append.1 (List.mem_of_mem_take hs) with hs | hs
        · exact hmem s hs
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
          obtain ⟨htA, hlt⟩ := List.mem_filter.1 ht
          exact ⟨by grind, fun x hx =>
            (List.mem_cons.1 hx).elim (· ▸ List.mem_reverse.1 ha) ((hmem t htA).2 x)⟩)
      (size := fun p => (p.U + 1) * (2 * (p.D * (2 * (encList encUnary p.L).length + 1)) + 1))
      (by growth_poly)
      (fun p acc ⟨hl, hmem⟩ =>
        length_encList_le_mul (encList encUnary) hl fun s hs =>
          length_encList_le_mul encUnary (hmem s hs).1 fun x hx =>
            SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) p.L x
              ((hmem s hs).2 x hx))
  exact hcore.comp (encSublistArg_mk_polyTime hL hD hU)

/-- When the exact filtered sublist count fits in `U`, `sublistsLenLeCapped L D U` equals
`L.sublists'.filter (fun s => decide (s.length ≤ D))`. -/
theorem sublistsLenLeCapped_eq {L : List ℕ} {D U : ℕ}
    (hU : (L.sublists'.filter fun s => decide (s.length ≤ D)).length ≤ U) :
    sublistsLenLeCapped L D U = L.sublists'.filter fun s => decide (s.length ≤ D) := by
  induction L with
  | nil => simp [sublistsLenLeCapped]
  | cons a L ih =>
    have hfilt : ((a :: L).sublists'.filter fun s => decide (s.length ≤ D)) =
        (L.sublists'.filter fun s => decide (s.length ≤ D)) ++
          ((L.sublists'.filter fun s => decide (s.length ≤ D)).filter
            fun s => decide (s.length < D)).map (a :: ·) := by
      rw [List.sublists'_cons, List.filter_append, List.filter_map, List.filter_filter]
      congr 2
      refine List.filter_congr fun s _ => ?_
      simp only [Function.comp_apply, List.length_cons]
      grind
    have hL_le : (L.sublists'.filter fun s => decide (s.length ≤ D)).length ≤ U := by
      rw [hfilt, List.length_append] at hU
      omega
    rw [sublistsLenLeCapped, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← sublistsLenLeCapped, ih hL_le, sublistsLenStep, ← hfilt, List.take_of_length_le hU]

private theorem nodup_sublists' {α : Type*} {L : List α} (hnd : L.Nodup) : L.sublists'.Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hndL⟩ := List.nodup_cons.1 hnd
    rw [List.sublists'_cons, List.nodup_append]
    refine ⟨ih hndL, (ih hndL).map fun _ _ h => (List.cons.inj h).2, fun x hx y hy hxy => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact ha ((List.mem_sublists'.1 hx).subset (hxy ▸ List.mem_cons_self))

private theorem sublist_eq_of_mem_iff {α : Type*} {L s₁ s₂ : List α} (hnd : L.Nodup)
    (h₁ : List.Sublist s₁ L) (h₂ : List.Sublist s₂ L) (heq : ∀ x, x ∈ s₁ ↔ x ∈ s₂) : s₁ = s₂ := by
  induction L generalizing s₁ s₂ with
  | nil => rw [List.sublist_nil.1 h₁, List.sublist_nil.1 h₂]
  | cons a L ih =>
    obtain ⟨ha, hndL⟩ := List.nodup_cons.1 hnd
    cases h₁ with
    | cons _ h₁' => cases h₂ with
      | cons _ h₂' => exact ih hndL h₁' h₂' heq
      | cons_cons _ _ => exact absurd (h₁'.subset ((heq a).2 List.mem_cons_self)) ha
    | cons_cons _ h₁' => cases h₂ with
      | cons _ h₂' => exact absurd (h₂'.subset ((heq a).1 List.mem_cons_self)) ha
      | cons_cons _ h₂' =>
        refine congrArg (a :: ·) (ih hndL h₁' h₂' fun x => ?_)
        by_cases hxa : x = a
        · subst hxa
          exact ⟨fun h => absurd (h₁'.subset h) ha, fun h => absurd (h₂'.subset h) ha⟩
        · simpa [List.mem_cons, hxa] using heq x

/-- Decoding `List.range N` via any `e : α ≃ Fin N` yields `Finset.univ`. -/
theorem decodeFinEquiv_range_eq_univ {α : Type*} [Fintype α] {N : ℕ} (e : α ≃ Fin N) :
    Finset.decodeFinEquiv e (List.range N) = Finset.univ := by
  ext a
  simp [Finset.mem_decodeFinEquiv, (e a).isLt]

/-- For a nodup list `L` of indices `< N` and any equivalence `e : α ≃ Fin N`, mapping
`L.sublists'.filter (·.length ≤ D)` through `Finset.decodeFinEquiv e` produces the exact
multiset of subsets of `Finset.decodeFinEquiv e L` of cardinality at most `D`. -/
theorem map_decodeFinEquiv_sublists_filter {α : Type*} {N : ℕ}
    (e : α ≃ Fin N) {L : List ℕ} {D : ℕ} (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < N) :
    ((L.sublists'.filter fun s => decide (s.length ≤ D) : Multiset (List ℕ)).map
      (Finset.decodeFinEquiv e)) =
    ((Finset.decodeFinEquiv e L).powerset.filter fun S => #S ≤ D).val := by
  classical
  rw [Multiset.map_coe]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 (((nodup_sublists' hnd).filter _).map_on
      fun s₁ hs₁ s₂ hs₂ heq => by
        have h₁ := List.mem_sublists'.1 (List.mem_filter.1 hs₁).1
        have h₂ := List.mem_sublists'.1 (List.mem_filter.1 hs₂).1
        exact sublist_eq_of_mem_iff hnd h₁ h₂ (Finset.mem_iff_of_decodeFinEquiv_eq
          (fun a ha => hlt a (h₁.subset ha)) (fun a ha => hlt a (h₂.subset ha)) heq)))
    (Finset.nodup _)).2 fun S => ?_
  simp only [Multiset.mem_coe, List.mem_map, List.mem_filter, List.mem_sublists',
    decide_eq_true_eq, Finset.mem_val, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨s, ⟨hsub, hsl⟩, hS⟩ => ⟨fun t ht => by
      rw [← hS, Finset.mem_decodeFinEquiv] at ht
      exact Finset.mem_decodeFinEquiv.2 (hsub.subset ht), by
      rwa [← hS, Finset.card_decodeFinEquiv (hsub.nodup hnd)
        fun a ha => hlt a (hsub.subset ha)]⟩, fun ⟨hsubS, hcard⟩ => ?_⟩
  have hs_eq : Finset.decodeFinEquiv e
      (L.filter fun a => decide (a ∈ S.image fun t => (e t).val)) = S := by
    ext t
    simp only [Finset.mem_decodeFinEquiv, List.mem_filter, decide_eq_true_eq, Finset.mem_image]
    exact ⟨fun ⟨_, t', ht', he⟩ => (e.injective (Fin.ext he)) ▸ ht', fun ht =>
      ⟨Finset.mem_decodeFinEquiv.1 (hsubS ht), t, ht, rfl⟩⟩
  refine ⟨_, ⟨List.filter_sublist, ?_⟩, hs_eq⟩
  rwa [← Finset.card_decodeFinEquiv (hnd.filter _)
    (fun a ha => hlt a (List.mem_of_mem_filter ha)), hs_eq]

/-- The number of sublists of `List.range N` of length at most `D` is at most `(N + 1) ^ D`. -/
theorem length_sublists_range_filter_le (N D : ℕ) :
    ((List.range N).sublists'.filter fun s => decide (s.length ≤ D)).length ≤ (N + 1) ^ D := by
  have h := congrArg Multiset.card (map_decodeFinEquiv_sublists_filter (Equiv.refl (Fin N))
    (D := D) List.nodup_range fun _ => List.mem_range.1)
  simp only [decodeFinEquiv_range_eq_univ, Finset.powerset_univ, Multiset.card_map,
    Multiset.coe_card, Finset.card_val] at h
  simpa only [← h, Fintype.card_fin] using card_filter_card_le_le_pow (ι := Fin N) D

/-! ### 2. Operations, schedules, and precomputed context (`CompileCtx`) -/

/-- Op tag of an extended operation: `0` = NOT, `1` = AND, `2` = OR, `3` = `MOD_m` gate. -/
@[expose] def extOpTag : Unbounded.ExtOp → ℕ
  | .ac .not => 0
  | .ac (.and _) => 1
  | .ac (.or _) => 2
  | .gate _ => 3

@[local fun_prop]
private theorem computableInPolyTime_extOpTag :
    ComputableInPolyTime extOpTag Unbounded.encExtOp encUnary := by
  have h : ComputableInPolyTime
      (fun op : Unbounded.ExtOp => if op.toNat = 0 then 0 else (op.toNat - 1) % 3 + 1)
      Unbounded.encExtOp encUnary := by
    have _ := Unbounded.computableInPolyTime_extOp_toNat
    fun_prop
  exact h.of_enc_eq fun op => congrArg encUnary (by
    rcases op with ((_ | k | k) | k) <;> simp [extOpTag, Unbounded.ExtOp.toNat])

/-- Precomputed unary-indexed context for compiling an encoded `ACC⁰[m]` circuit. -/
structure CompileCtx where
  /-- Number of Boolean inputs. -/
  n : ℕ
  /-- Number of gates. -/
  g : ℕ
  /-- Binary-field degree `2 * ℓ + 2`. -/
  w : ℕ
  /-- Number of seeds `min (2 ^ w) U`. -/
  nSeed : ℕ
  /-- Number of slots per seed `slotCount n g m`. -/
  nSlot : ℕ
  /-- `(extOpTag op, wires_in_unary)` for each gate of the circuit. -/
  gates : List (ℕ × List ℕ)
  /-- Deduplicated wire lists (in unary) for each gate of the circuit. -/
  gatesDedup : List (List ℕ)
  /-- `seedPows[r][i]` = `w`-bit power-basis coordinates of `(equivFin.symm r) ^ i` in `𝔽_{2^w}`. -/
  seedPows : List (List (List Bool))
  deriving DecidableEq

/-- Unary/framed binary-tape encoding of `CompileCtx`. -/
enc_structure encCompileCtx : CompileCtx where
  n : encUnary, g : encUnary, w : encUnary, nSeed : encUnary, nSlot : encUnary,
  gates : (encList (encProd encUnary (encList encUnary))),
  gatesDedup : (encList (encList encUnary)), seedPows : (encList (encList encBits))

attribute [local irreducible] encCompileCtx

/-- Weighted gate list entry `(S, mult)`: unary slot indices `S` and binary multiplicity `mult`. -/
abbrev WGate := List ℕ × ℕ

/-- Encoding of a weighted gate `(S, mult)`. -/
abbrev encWGate : WGate ↪ List Bool := encProd (encList encUnary) encNat

/-- Encoding of a weighted gate list. -/
abbrev encWList : List WGate ↪ List Bool := encList encWGate

/-- Number of slots per seed: `n + g` wire slots plus `g * (m + 1) ^ 2` digit-test slots. -/
abbrev slotCount (n g m : ℕ) : ℕ := n + g + g * ((m + 1) * (m + 1))

/-- Total number of `(seed, slot)` pairs across `2 ^ (2 * ℓ + 2)` seeds. -/
abbrev totalSlots (n g m ℓ : ℕ) : ℕ := 2 ^ (2 * ℓ + 2) * slotCount n g m

/-- The pairs `(p, i)` with `p ≤ m`, `i ≤ m`, `p` prime, and `p ^ (i + 1) ∣ m`. -/
@[expose] def relList (m : ℕ) : List (ℕ × ℕ) :=
  ((List.range (m + 1)).flatMap fun p => (List.range (m + 1)).map fun i => (p, i)).filter
    fun pi => decide (pi.1.Prime ∧ pi.1 ^ (pi.2 + 1) ∣ m)

/-- Membership characterization for `relList m`. -/
@[simp]
theorem mem_relList_iff {m p i : ℕ} :
    (p, i) ∈ relList m ↔ p < m + 1 ∧ i < m + 1 ∧ p.Prime ∧ p ^ (i + 1) ∣ m := by
  simp only [relList, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    decide_eq_true_eq]
  refine ⟨?_, fun ⟨hp, hi, hpr, hdvd⟩ => ⟨⟨p, hp, i, hi, rfl⟩, hpr, hdvd⟩⟩
  rintro ⟨⟨_, hp', _, hi', hpi⟩, hcond⟩
  cases hpi
  exact ⟨hp', hi', hcond⟩

/-- The layer schedule for `d` macro rounds and modulus `m`. -/
@[expose] def layerSpec (d m : ℕ) : List (Option ℕ) :=
  match d with
  | 0 => []
  | d + 1 => (none :: (primes m).map some) ++ layerSpec d m

/-- Exact length of `layerSpec d m`. -/
@[simp]
theorem length_layerSpec (d m : ℕ) :
    (layerSpec d m).length = d * ((primes m).length + 1) := by
  induction d with
  | zero => simp [layerSpec]
  | succ d ih =>
    simp only [layerSpec, List.length_append, List.length_cons, List.length_map, ih]
    ring

/-- Upper bound `(layerSpec d m).length ≤ d * (m + 2)`. -/
theorem length_layerSpec_le (d m : ℕ) : (layerSpec d m).length ≤ d * (m + 2) := by
  simpa using Nat.mul_le_mul_left d (Nat.add_le_add_right (length_primes_le m) 1)

/-! ### 3. Binary-field seed power table and context construction -/

private def seedPowStep (par : List (List (List Bool)) × List Bool)
    (st : List Bool × List (List Bool)) (_ : ℕ) : List Bool × List (List Bool) :=
  (fieldMul par.1 st.1 par.2, st.1 :: st.2)

/-- List `[1, r, r^2, …, r^(nWire - 1)]` in `w`-bit power-basis representation over `tab`. -/
def seedPowsForSeed (tab : List (List (List Bool))) (w nWire r : ℕ) : List (List Bool) :=
  let rBits := (List.range w).map fun j => r.testBit j
  let oneBits := true :: List.replicate (w - 1) false
  ((List.range nWire).foldl (seedPowStep (tab, rBits)) (oneBits, [])).2.reverse

/-- Correctness of `seedPowsForSeed (fieldTable w) w nWire r`: entry `i` decodes to `r ^ i`. -/
theorem seedPowsForSeed_spec {w : ℕ} (hw : w ≠ 0) (nWire : ℕ) {r : ℕ} (hr : r < 2 ^ w)
    {i : ℕ} (hi : i < nWire) :
    fieldOfBits (BinaryField.basis hw) ((seedPowsForSeed (fieldTable w) w nWire r).getD i []) =
      ((BinaryField.equivFin hw).symm ⟨r, hr⟩) ^ i := by
  set rBits := (List.range w).map fun j => r.testBit j
  set oneBits := true :: List.replicate (w - 1) false
  have hone : fieldOfBits (BinaryField.basis hw) oneBits = 1 := by
    rw [← fieldOfBits_one hw]
    unfold fieldOfBits
    exact Finset.sum_congr rfl fun ⟨v, _⟩ _ => by cases v <;> simp [oneBits]
  have hrBits : fieldOfBits (BinaryField.basis hw) rBits =
      (BinaryField.equivFin hw).symm ⟨r, hr⟩ := by
    apply (BinaryField.equivBits hw).injective
    ext j
    rw [equivBits_fieldOfBits hw rBits j, List.getD_eq_getElem _ _ (by simp [rBits])]
    simp [rBits, BinaryField.equivFin, BitString.equivFin_symm_apply]
  have hfold (k : ℕ) :
      let st := (List.range k).foldl (seedPowStep (fieldTable w, rBits)) (oneBits, [])
      fieldOfBits (BinaryField.basis hw) st.1 = ((BinaryField.equivFin hw).symm ⟨r, hr⟩) ^ k ∧
      st.2.reverse.map (fieldOfBits (BinaryField.basis hw)) =
        (List.range k).map fun j => ((BinaryField.equivFin hw).symm ⟨r, hr⟩) ^ j := by
    induction k with
    | zero => exact ⟨by simpa using hone, rfl⟩
    | succ k ih =>
      obtain ⟨hcur, hmap⟩ := ih
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, seedPowStep,
        fieldOfBits_fieldMul (isMulTable_fieldTable hw), hcur, hrBits, pow_succ,
        List.reverse_cons, List.map_append, List.map_singleton, hmap, and_self]
  have hmap := (hfold nWire).2
  have hlen : (seedPowsForSeed (fieldTable w) w nWire r).length = nWire := by
    simpa only [seedPowsForSeed, List.length_map, List.length_range] using congrArg List.length hmap
  rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hi)]
  have hget : (List.map (fieldOfBits (BinaryField.basis hw))
      (seedPowsForSeed (fieldTable w) w nWire r))[i]'(by simp [hlen, hi]) =
      ((List.range nWire).map fun j => ((BinaryField.equivFin hw).symm ⟨r, hr⟩) ^ j)[i]'(by
        simp [hi]) := by
    congr 1
  simpa only [List.getElem_map, List.getElem_range] using hget

private structure SeedPowArg where
  tab : List (List (List Bool))
  w : ℕ
  nWire : ℕ
  r : ℕ

private enc_structure encSeedPowArg : SeedPowArg where
  tab : encTable, w : encUnary, nWire : encUnary, r : encUnary

private theorem computableInPolyTime_seedPowsForSeed :
    ComputableInPolyTime (fun q : SeedPowArg => seedPowsForSeed q.tab q.w q.nWire q.r)
      encSeedPowArg (encList encBits) := by
  unfold seedPowsForSeed
  have hbit : ComputableInPolyTime (fun p : SeedPowArg × ℕ => p.1.r.testBit p.2)
      (encProd encSeedPowArg encUnary) encBool :=
    (ComputableInPolyTime.bitsGetDWithInput
      (ComputableInPolyTime.natBits.comp
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
      (by fun_prop) false).of_enc_eq
      fun p => congrArg encBool (BinarySub.bits_getD _ _).symm
  have _ : ComputableInPolyTime
      (fun q : SeedPowArg => (List.range q.w).map fun j => q.r.testBit j)
      encSeedPowArg encBits :=
    ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.mapWithInput (by polytime) hbit)
  have hstep : ComputableInPolyTime (fun ⟨⟨par, st⟩, a⟩ => seedPowStep par st a)
      (encProd (encProd (encProd encTable encBits) (encProd encBits (encList encBits))) encUnary)
      (encProd encBits (encList encBits)) := by
    unfold seedPowStep
    fun_prop
  have hfold : ComputableInPolyTime
      (fun q : SeedPowArg =>
        (List.range q.nWire).foldl
          (seedPowStep (q.tab, (List.range q.w).map fun j => q.r.testBit j))
          (true :: List.replicate (q.w - 1) false, []))
      encSeedPowArg (encProd encBits (encList encBits)) :=
    (ComputableInPolyTime.foldlWith_spec (by fun_prop) (by polytime) (by polytime) hstep
      (fun q consumed st =>
        st.2.length = consumed.length ∧ ∀ v ∈ st.1 :: st.2, v.length ≤ max q.tab.length q.w + 1)
      (fun _ => ⟨rfl, fun v hv => by
        rcases List.mem_cons.1 hv with rfl | h
        · simp
          omega
        · exact absurd h List.not_mem_nil⟩)
      (fun q _ st _ _ ⟨h2, h3⟩ =>
        ⟨by simp [seedPowStep, h2], fun v hv => by
          rcases List.mem_cons.1 hv with rfl | hv
          · simp only [seedPowStep, BinaryField.length_fieldMul]
            omega
          · exact h3 v hv⟩)
      (size := fun q =>
        q.nWire * (2 * (max q.tab.length q.w + 1) + 1) + (2 * (max q.tab.length q.w + 1) + 1))
      (by growth_poly)
      (fun q consumed st hpre ⟨h2, h3⟩ => by
        have hc : consumed.length ≤ q.nWire := by simpa using hpre.length_le
        have h1 : st.1.length ≤ max q.tab.length q.w + 1 := h3 st.1 List.mem_cons_self
        have hl2 := length_encList_le_mul encBits (h2.le.trans hc) fun v hv => by
          simpa only [encBits_apply] using h3 v (List.mem_cons_of_mem _ hv)
        enc_len)).1
  exact ComputableInPolyTime.listReverseWithInput hfold.snd'

/-- Construct a `CompileCtx` from raw gate encodings, seed-log parameter `ℓ`, and unary budget `U`.
-/
@[expose] def buildCtxWithLog (m : ℕ) (n : ℕ) (gatesRaw : List (Unbounded.ExtOp × List ℕ))
    (ℓ U : ℕ) : CompileCtx :=
  let g := gatesRaw.length
  let nWire := n + g
  let w := 2 * ℓ + 2
  let nSeed := min (2 ^ w) U
  let modBound := min (2 ^ (w + 1)) (2 * U)
  let tab := powerMulTable (leastIrreducibleCode modBound w).bits
  let nSlot := slotCount n g m
  let gatesU := gatesRaw.map fun line => (extOpTag line.1, line.2.map fun wire => min wire nWire)
  let gatesDedup := gatesU.map fun line => line.2.eraseDupsBy fun a b => decide (a = b)
  let seedPows := (List.range nSeed).map fun r => seedPowsForSeed tab w nWire r
  ⟨n, g, w, nSeed, nSlot, gatesU, gatesDedup, seedPows⟩

/-- Semantic validity invariant connecting a `CompileCtx` to a circuit program `P`. -/
structure CtxValid {n g : ℕ} (P : Program Unbounded.extSignature n g) (m ℓ : ℕ)
    (ctx : CompileCtx) : Prop where
  /-- Input count matches `n`. -/
  hn : ctx.n = n
  /-- Gate count matches `g`. -/
  hg : ctx.g = g
  /-- Field degree matches `2 * ℓ + 2`. -/
  hw : ctx.w = 2 * ℓ + 2
  /-- Seed count matches `2 ^ (2 * ℓ + 2)`. -/
  hnSeed : ctx.nSeed = 2 ^ (2 * ℓ + 2)
  /-- Per-seed slot count matches `slotCount n g m`. -/
  hnSlot : ctx.nSlot = slotCount n g m
  /-- Each gate entry stores `(extOpTag op, wires)`. -/
  hgates : ∀ k : Fin g, ctx.gates.getD k.val (0, []) =
    (extOpTag (P.lines k).op, List.ofFn fun a => ((P.lines k).wires a).toNat)
  /-- Each deduplicated gate entry matches `eraseDupsBy` on the wire list. -/
  hdedup : ∀ k : Fin g, ctx.gatesDedup.getD k.val [] =
    (List.ofFn fun a => ((P.lines k).wires a).toNat).eraseDupsBy fun a b => decide (a = b)
  /-- Each seed row stores `seedPowsForSeed` for `fieldTable (2 * ℓ + 2)`. -/
  hseedPows : ∀ r, r < 2 ^ (2 * ℓ + 2) →
    ctx.seedPows.getD r [] = seedPowsForSeed (fieldTable (2 * ℓ + 2)) (2 * ℓ + 2) (n + g) r

/-- Clamping wire indices `ws : Fin k → Wire n g` at `n + g` is the identity. -/
theorem map_min_ofFn_toNat {n g k : ℕ} (ws : Fin k → Wire n g) :
    (List.ofFn fun j => (ws j).toNat).map (fun o => min o (n + g)) =
      List.ofFn fun j => (ws j).toNat := by
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun j => Nat.min_eq_left (Wire.toNat_lt (ws j)).le)

/-- Whenever `2 ^ (2 * ℓ + 2) ≤ U`, `buildCtxWithLog` produces a valid `CompileCtx` for `C`. -/
theorem ctxValid_buildCtxWithLog {n k m ℓ U : ℕ} (C : Circuit Unbounded.extSignature n k)
    (hU : 2 ^ (2 * ℓ + 2) ≤ U) :
    CtxValid C.program m ℓ (buildCtxWithLog m n C.code.1 ℓ U) := by
  set ctx := buildCtxWithLog m n C.code.1 ℓ U
  have hlen : C.code.1.length = C.size := Circuit.length_code_fst C
  have hU2 : 2 ^ (2 * ℓ + 2 + 1) ≤ 2 * U := pow_succ' 2 _ ▸ Nat.mul_le_mul_left 2 hU
  have hnSeed : ctx.nSeed = 2 ^ (2 * ℓ + 2) := Nat.min_eq_left hU
  have hgates (j : Fin C.size) : ctx.gates.getD j.val (0, []) =
      (extOpTag (C.program.lines j).op,
        List.ofFn fun a => ((C.program.lines j).wires a).toNat) := by
    rw [List.getD_eq_getElem _ _ (by simp [ctx, buildCtxWithLog, hlen, j.isLt])]
    simp only [ctx, buildCtxWithLog, Circuit.code, Program.code_eq_ofFn_lines, List.getElem_ofFn,
      Line.code, List.length_ofFn, List.getElem_map]
    exact Prod.ext rfl (map_min_ofFn_toNat _)
  refine ⟨rfl, hlen, rfl, hnSeed, by simp [ctx, buildCtxWithLog, hlen], hgates, fun j =>
      (List.getD_map (l := ctx.gates) (d := (0, [])) (n := j.val) _).trans
        (congrArg (fun x => x.2.eraseDupsBy fun a b => decide (a = b)) (hgates j)),
    fun r hr => ?_⟩
  rw [List.getD_eq_getElem _ _ (by
    simp only [ctx, buildCtxWithLog, List.length_map, List.length_range]
    rwa [← hnSeed] at hr)]
  simp only [ctx, buildCtxWithLog, List.getElem_map, List.getElem_range, hlen, Nat.min_eq_left hU2]
  rfl

/-- `buildCtxWithLog m` runs in polynomial time in unary `n`, `gatesRaw`, `ℓ`, and `U`. -/
theorem computableInPolyTime_buildCtxWithLog (m : ℕ)
    {α : Type} {encIn : α ↪ List Bool}
    {fn fℓ fU : α → ℕ} {fgates : α → List (Unbounded.ExtOp × List ℕ)}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hgates : ComputableInPolyTime fgates encIn (encList (Circuit.encGate Unbounded.encExtOp)))
    (hℓ : ComputableInPolyTime fℓ encIn encUnary)
    (hU : ComputableInPolyTime fU encIn encUnary) :
    ComputableInPolyTime (fun a => buildCtxWithLog m (fn a) (fgates a) (fℓ a) (fU a))
      encIn encCompileCtx := by
  unfold buildCtxWithLog
  dsimp only
  have hg : ComputableInPolyTime (fun a => (fgates a).length) encIn encUnary := by fun_prop
  have hw : ComputableInPolyTime (fun a => 2 * fℓ a + 2) encIn encUnary := by polytime
  have hnWire : ComputableInPolyTime (fun a => fn a + (fgates a).length) encIn encUnary := by
    polytime
  have hnSeed : ComputableInPolyTime (fun a => min (2 ^ (2 * fℓ a + 2)) (fU a))
      encIn encUnary := binary_min_unary_left' (by polytime) hU
  have hmodBound : ComputableInPolyTime (fun a => min (2 ^ (2 * fℓ a + 2 + 1)) (2 * fU a))
      encIn encUnary := binary_min_unary_left' (by polytime) (by polytime)
  let ftab (a : α) := powerMulTable
    (leastIrreducibleCode (min (2 ^ (2 * fℓ a + 2 + 1)) (2 * fU a)) (2 * fℓ a + 2)).bits
  have htab : ComputableInPolyTime ftab encIn encTable :=
    (BinaryField.computableInPolyTime_powerMulTable.comp
      (BinaryField.computableInPolyTime_bits_unary.comp
        (BinaryField.computableInPolyTime_leastIrreducibleCode.comp (hmodBound.prod hw)))).of_enc_eq
      fun _ => rfl
  have hgatesU : ComputableInPolyTime
      (fun a => (fgates a).map fun line =>
        (extOpTag line.1, line.2.map fun wire => min wire (fn a + (fgates a).length)))
      encIn (encList (encProd encUnary (encList encUnary))) := by
    have _ := @binary_min_unary_left'
    polytime
  have hseedPows := ComputableInPolyTime.mapWithInput
    (f := fun a r => seedPowsForSeed (ftab a) (2 * fℓ a + 2) (fn a + (fgates a).length) r)
    (ComputableInPolyTime.range.comp hnSeed)
    ((computableInPolyTime_seedPowsForSeed.comp (encSeedPowArg_mk_polyTime
      (htab.comp (ComputableInPolyTime.fst _ _)) (hw.comp (ComputableInPolyTime.fst _ _))
      (hnWire.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))).of_enc_eq
      fun _ => rfl)
  exact encCompileCtx_mk_polyTime hn hg hw hnSeed (by polytime) hgatesU
    (ComputableInPolyTime.mapWithInput hgatesU (by fun_prop)) hseedPows

/-! ### 4. Slot bijection (`slotOffset`, `slotToNat`, `slotEquiv`) and `WListRep` -/

section Slots

variable {n g m ℓ : ℕ}

/-- Linear slot index within a single seed in `[0, slotCount n g m)`. -/
@[expose] def slotOffset (s : Slot n g m) : ℕ :=
  match s with
  | .inl (.input i) => i.val
  | .inl (.gate k) => n + k.val
  | .inr (k, pi) => n + g + (k.val * ((m + 1) * (m + 1)) + pi.1.val * (m + 1) + pi.2.val)

/-- Wire slots map to `Wire.toNat`. -/
@[simp, scoped grind =]
theorem slotOffset_inl (w : Wire n g) : slotOffset (m := m) (.inl w) = w.toNat := by
  cases w <;> rfl

/-- Mixed-radix decoding of an auxiliary `(k, p, i)` offset. -/
theorem inrOffset_div_mod {g m : ℕ} (k : Fin g) (p i : Fin (m + 1)) :
    let off := k.val * ((m + 1) * (m + 1)) + p.val * (m + 1) + i.val
    off / ((m + 1) * (m + 1)) = k.val ∧
    off % ((m + 1) * (m + 1)) / (m + 1) = p.val ∧
    off % ((m + 1) * (m + 1)) % (m + 1) = i.val := by
  have hrem : p.val * (m + 1) + i.val < (m + 1) * (m + 1) :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt p.isLt i.isLt
  have hk := (Nat.div_mod_unique (by positivity : 0 < (m + 1) * (m + 1))).2
    ⟨show p.val * (m + 1) + i.val + (m + 1) * (m + 1) * k.val =
        k.val * ((m + 1) * (m + 1)) + p.val * (m + 1) + i.val by ring, hrem⟩
  have hpi := (Nat.div_mod_unique (Nat.succ_pos m)).2
    ⟨show i.val + (m + 1) * p.val = p.val * (m + 1) + i.val by ring, i.isLt⟩
  exact ⟨hk.1, hk.2.symm ▸ hpi.1, hk.2.symm ▸ hpi.2⟩

/-- Every per-seed slot offset lies below `slotCount n g m`. -/
theorem slotOffset_lt (s : Slot n g m) : slotOffset s < slotCount n g m := by
  dsimp only [slotCount]
  rcases s with w | ⟨k, p, i⟩
  · have := Wire.toNat_lt w
    grind
  · have hrem : p.val * (m + 1) + i.val < (m + 1) * (m + 1) :=
      Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt p.isLt i.isLt
    have hoff : k.val * ((m + 1) * (m + 1)) + (p.val * (m + 1) + i.val) <
        g * ((m + 1) * (m + 1)) :=
      Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt k.isLt hrem
    simp only [slotOffset]
    omega

/-- Linear index of `(r, s) : Seed ℓ × Slot n g m` in `[0, totalSlots n g m ℓ)`. -/
@[expose] noncomputable def slotToNat (t : Seed ℓ × Slot n g m) : ℕ :=
  (BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega) t.1).val * slotCount n g m + slotOffset t.2

/-- Every `slotToNat t` lies below `totalSlots n g m ℓ`. -/
theorem slotToNat_lt (t : Seed ℓ × Slot n g m) : slotToNat t < totalSlots n g m ℓ := by
  simpa only [slotToNat, Nat.mul_comm (slotCount n g m)] using
    Nat.mul_add_lt_mul_of_lt_of_lt
      (BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega) t.1).isLt (slotOffset_lt t.2)

/-- Quotient of `slotToNat t` by `slotCount n g m` recovers the seed index. -/
@[simp]
theorem slotToNat_div (t : Seed ℓ × Slot n g m) :
    slotToNat t / slotCount n g m =
      (BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega) t.1).val := by
  have hs := slotOffset_lt t.2
  dsimp only [slotToNat]
  rw [Nat.mul_comm _ (slotCount n g m),
    Nat.mul_add_div ((Nat.zero_le _).trans_lt hs), Nat.div_eq_of_lt hs, Nat.add_zero]

/-- Remainder of `slotToNat t` modulo `slotCount n g m` recovers `slotOffset t.2`. -/
@[simp]
theorem slotToNat_mod (t : Seed ℓ × Slot n g m) :
    slotToNat t % slotCount n g m = slotOffset t.2 := by
  dsimp only [slotToNat]
  rw [Nat.mul_comm _ (slotCount n g m), Nat.mul_add_mod, Nat.mod_eq_of_lt (slotOffset_lt t.2)]

/-- `slotToNat` on a wire slot `(r, .inl w)`. -/
theorem slotToNat_inl (r : Seed ℓ) (w : Wire n g) :
    slotToNat (m := m) (r, (.inl w : Slot n g m)) =
      (BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega) r).val * slotCount n g m + w.toNat := by
  simp [slotToNat]

/-- `slotToNat` is injective. -/
theorem slotToNat_injective :
    Function.Injective (slotToNat (n := n) (g := g) (m := m) (ℓ := ℓ)) := by
  rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
  have hdiv : (BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega) r₁).val =
      (BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega) r₂).val := by
    simpa using congrArg (· / slotCount n g m) h
  have hmod : slotOffset s₁ = slotOffset s₂ := by
    simpa using congrArg (· % slotCount n g m) h
  refine Prod.ext
    ((BinaryField.equivFin (show 2 * ℓ + 2 ≠ 0 by omega)).injective (Fin.ext hdiv)) ?_
  have hne {w : Wire n g} {k : Fin g} {p i : Fin (m + 1)} :
      slotOffset (Sum.inl w : Slot n g m) ≠ slotOffset (Sum.inr (k, p, i) : Slot n g m) := by
    have := Wire.toNat_lt w
    rw [slotOffset_inl]
    simp only [slotOffset]
    omega
  rcases s₁ with w₁ | ⟨k₁, p₁, j₁⟩ <;> rcases s₂ with w₂ | ⟨k₂, p₂, j₂⟩
  · exact congrArg Sum.inl (Wire.toNat_injective (by grind))
  · exact absurd hmod hne
  · exact absurd hmod.symm hne
  · simp only [slotOffset, Nat.add_left_cancel_iff] at hmod
    obtain ⟨hk₁, hp₁, hj₁⟩ := inrOffset_div_mod k₁ p₁ j₁
    obtain ⟨hk₂, hp₂, hj₂⟩ := inrOffset_div_mod k₂ p₂ j₂
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by rw [← hk₁, ← hk₂, hmod]))
      (Prod.ext (Fin.ext (by rw [← hp₁, ← hp₂, hmod])) (Fin.ext (by rw [← hj₁, ← hj₂, hmod]))))

/-- Explicit equivalence `Seed ℓ × Slot n g m ≃ Fin (totalSlots n g m ℓ)`. -/
@[expose] noncomputable def slotEquiv (n g m ℓ : ℕ) :
    Seed ℓ × Slot n g m ≃ Fin (totalSlots n g m ℓ) :=
  Equiv.ofBijective (fun t => ⟨slotToNat t, slotToNat_lt t⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => slotToNat_injective (congrArg Fin.val h), by
        have hhw : 2 * ℓ + 2 ≠ 0 := by omega
        simp only [Fintype.card_prod, Seed, BinaryField.card hhw, Fintype.card_sum, Wire.card,
          Fintype.card_fin]⟩)

/-- `slotToNat` is left-inverse to `(slotEquiv n g m ℓ).symm`. -/
theorem slotToNat_slotEquiv_symm {a : ℕ} (ha : a < totalSlots n g m ℓ) :
    slotToNat ((slotEquiv n g m ℓ).symm ⟨a, ha⟩) = a :=
  congrArg Fin.val ((slotEquiv n g m ℓ).apply_symm_apply ⟨a, ha⟩)

/-- Cardinality of `Seed ℓ × Slot n g m`. -/
theorem card_seed_slot_eq (n g m ℓ : ℕ) :
    Fintype.card (Seed ℓ × Slot n g m) = totalSlots n g m ℓ := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (slotEquiv n g m ℓ)

/-- Decode a list of slot indices `< totalSlots n g m ℓ` into a `Finset (Seed ℓ × Slot n g m)`. -/
noncomputable abbrev decodeIdxSet (n g m ℓ : ℕ) (S : List ℕ) :
    Finset (Seed ℓ × Slot n g m) :=
  Finset.decodeFinEquiv (slotEquiv n g m ℓ) S

/-- Membership in `decodeIdxSet n g m ℓ S`. -/
theorem mem_decodeIdxSet {S : List ℕ} {t : Seed ℓ × Slot n g m} :
    t ∈ decodeIdxSet n g m ℓ S ↔ slotToNat t ∈ S :=
  Finset.mem_decodeFinEquiv

/-- Image of `decodeIdxSet n g m ℓ S` under `slotToNat` when all entries are in range. -/
theorem image_slotToNat_decodeIdxSet {S : List ℕ} (hlt : ∀ a ∈ S, a < totalSlots n g m ℓ) :
    (decodeIdxSet n g m ℓ S).image slotToNat = S.toFinset :=
  Finset.image_decodeFinEquiv (e := slotEquiv n g m ℓ) hlt

/-- Decode a weighted gate list `W` into a `Multiset (Finset (Seed ℓ × Slot n g m))`. -/
@[expose] noncomputable def decodeWList (n g m ℓ : ℕ) (W : List WGate) :
    Multiset (Finset (Seed ℓ × Slot n g m)) :=
  (W : Multiset WGate).bind fun e => Multiset.replicate e.2 (decodeIdxSet n g m ℓ e.1)

/-- Well-formedness invariant for a weighted gate list `W` representing `C.gates`. -/
@[expose] def WListRep (n g m ℓ : ℕ) (W : List WGate) (C : SymAnd (Seed ℓ × Slot n g m)) : Prop :=
  decodeWList n g m ℓ W = C.gates ∧
  ∀ e ∈ W, e.1.Nodup ∧ (∀ a ∈ e.1, a < totalSlots n g m ℓ) ∧ 0 < e.2

private theorem foldl_max_eq : ∀ (l : List ℕ) (init : ℕ),
    l.foldl max init = max init (l : Multiset ℕ).sup
  | [], _ => by simp
  | x :: xs, init => by
    rw [List.foldl_cons, foldl_max_eq xs]
    exact Multiset.sup_cons x xs ▸ max_assoc init x (xs : Multiset ℕ).sup

/-- Maximum list length in a well-formed weighted gate list equals `C.fanIn`. -/
theorem fanIn_eq_of_wListRep {W : List WGate} {C : SymAnd (Seed ℓ × Slot n g m)}
    (hW : WListRep n g m ℓ W C) :
    (W.map fun e => e.1.length).foldl max 0 = C.fanIn := by
  rw [foldl_max_eq, Nat.zero_max, SymAnd.fanIn, ← hW.1]
  refine le_antisymm (Multiset.sup_le.2 fun d hd => ?_) (Multiset.sup_le.2 fun d hd => ?_)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    obtain ⟨hnd, hlt, hpos⟩ := hW.2 e he
    rw [← Finset.card_decodeFinEquiv (e := slotEquiv _ _ _ _) hnd hlt]
    exact Multiset.le_sup (Multiset.mem_map_of_mem _
      (Multiset.mem_bind.2 ⟨e, he, Multiset.mem_replicate.2 ⟨hpos.ne', rfl⟩⟩))
  · obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hd
    obtain ⟨e, he, hSe⟩ := Multiset.mem_bind.1 hS
    obtain ⟨hnd, hlt, _⟩ := hW.2 e he
    rw [Multiset.eq_of_mem_replicate hSe,
      Finset.card_decodeFinEquiv (e := slotEquiv _ _ _ _) hnd hlt]
    exact Multiset.le_sup (Multiset.mem_coe.2 (List.mem_map_of_mem he))

end Slots

/-! ### 5. Unified initial layer (`topMulti`, `initW0`) and tower-budget parameters -/

/-- Seed-averaged top layer collecting all `M` output wires `outs : Fin M → Wire n g` across every
seed `r : Seed ℓ`. -/
@[expose] noncomputable def topMulti (ℓ : ℕ) {n g m M : ℕ} (outs : Fin M → Wire n g) :
    SymAnd (Seed ℓ × Slot n g m) where
  gates := (Finset.univ : Finset (Seed ℓ)).val.bind fun r =>
    (Finset.univ : Finset (Fin M)).val.map fun j => {(r, (Sum.inl (outs j) : Slot n g m))}
  out _ := false

/-- For `M = 1`, `topMulti` has the exact same gates as `ACC0ToSymAnd.top`. -/
theorem gates_topMulti_one (ℓ : ℕ) {n g m : ℕ} (outs : Fin 1 → Wire n g) :
    (topMulti (m := m) ℓ outs).gates = (top ℓ (Sum.inl (outs 0) : Slot n g m)).gates := by
  simp [topMulti, top, Finset.univ_unique]

/-- Number of gates in `topMulti ℓ outs`. -/
theorem size_topMulti (ℓ : ℕ) {n g m M : ℕ} (outs : Fin M → Wire n g) :
    (topMulti (m := m) ℓ outs).size = Fintype.card (Seed ℓ) * M := by
  rw [SymAnd.size, topMulti, Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]

/-- Every gate in `topMulti ℓ outs` is a singleton, so its fan-in is at most `1`. -/
theorem fanIn_topMulti_le (ℓ : ℕ) {n g m M : ℕ} (outs : Fin M → Wire n g) :
    (topMulti (m := m) ℓ outs).fanIn ≤ 1 := by
  rw [SymAnd.fanIn_le_iff]
  intro S hS
  obtain ⟨r, -, h⟩ := Multiset.mem_bind.1 hS
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 h
  simp

scoped grind_pattern fanIn_topMulti_le => topMulti (m := m) ℓ outs

/-- Satisfied-AND count of `topMulti ℓ outs` is the sum of output-wire indicators over seeds. -/
theorem count_topMulti (ℓ : ℕ) {n g m M : ℕ} (outs : Fin M → Wire n g)
    (v : Seed ℓ × Slot n g m → Bool) :
    (topMulti (m := m) ℓ outs).count v =
      ∑ r : Seed ℓ, ∑ j : Fin M, (v (r, Sum.inl (outs j))).toNat := by
  rw [SymAnd.count, topMulti, Multiset.countP_eq_card_filter, Multiset.filter_bind,
    Multiset.card_bind]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.comp_apply, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
    Finset.card_val, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mem_singleton, forall_eq]
  cases v (r, Sum.inl (outs j)) <;> rfl

/-- Initial weighted gate list placing every output wire `o ∈ outs` across every seed `r < nSeed`.
-/
@[expose] def initW0 (nSeed nSlot : ℕ) (outs : List ℕ) : List WGate :=
  (List.range nSeed).flatMap fun r => outs.map fun o => ([r * nSlot + o], 1)

/-- `initW0` runs in polynomial time in unary `nSeed`, `nSlot`, and `outs`. -/
@[fun_prop]
theorem computableInPolyTime_initW0 {α : Type} {encIn : α ↪ List Bool}
    {fnSeed fnSlot : α → ℕ} {fouts : α → List ℕ}
    (hnSeed : ComputableInPolyTime fnSeed encIn encUnary)
    (hnSlot : ComputableInPolyTime fnSlot encIn encUnary)
    (houts : ComputableInPolyTime fouts encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => initW0 (fnSeed a) (fnSlot a) (fouts a)) encIn encWList := by
  polytime [initW0]

/-- `initW0` represents `topMulti ℓ outs` for any `M`-output wire tuple `outs : Fin M → Wire n g`.
-/
theorem wListRep_initW0 {n g m ℓ M : ℕ} (outs : Fin M → Wire n g) :
    WListRep n g m ℓ
      (initW0 (2 ^ (2 * ℓ + 2)) (slotCount n g m) (List.ofFn fun j => (outs j).toNat))
      (topMulti (m := m) ℓ outs) := by
  have hhw : 2 * ℓ + 2 ≠ 0 := by omega
  refine ⟨?_, fun e he => ?_⟩
  · have hseed : (List.range (2 ^ (2 * ℓ + 2)) : Multiset ℕ) =
        (Finset.univ : Finset (Seed ℓ)).val.map fun r => (BinaryField.equivFin hhw r).val :=
      (Multiset.Nodup.ext (Multiset.coe_nodup.2 List.nodup_range)
        ((Finset.nodup _).map fun _ _ h => (BinaryField.equivFin hhw).injective (Fin.ext h))).2
        fun a => by
          simp only [Multiset.mem_coe, List.mem_range, Multiset.mem_map, Finset.mem_val,
            Finset.mem_univ, true_and]
          exact ⟨fun ha => ⟨(BinaryField.equivFin hhw).symm ⟨a, ha⟩, by simp⟩,
            fun ⟨r, hr⟩ => hr ▸ (BinaryField.equivFin hhw r).isLt⟩
    rw [decodeWList, topMulti, initW0, ← Multiset.coe_bind, Multiset.bind_assoc, hseed,
      Multiset.bind_map]
    refine Multiset.bind_congr fun r _ => ?_
    simp only [← Multiset.map_coe, Multiset.bind_map, Multiset.replicate_one,
      Multiset.bind_singleton]
    rw [show ((List.ofFn fun j : Fin M => (outs j).toNat) : Multiset ℕ) =
        (Finset.univ : Finset (Fin M)).val.map fun j => (outs j).toNat from by
          rw [List.ofFn_eq_map, ← Multiset.map_coe]
          rfl, Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, ← slotToNat_inl]
    exact Finset.decodeFinEquiv_singleton (slotEquiv n g m ℓ) (r, Sum.inl (outs j))
  · simp only [initW0, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_ofFn] at he
    obtain ⟨r, hr, _, ⟨j, rfl⟩, rfl⟩ := he
    refine ⟨List.nodup_singleton _, fun a ha => ?_, Nat.one_pos⟩
    have hslot := slotToNat_inl (m := m) (ℓ := ℓ) ((BinaryField.equivFin hhw).symm ⟨r, hr⟩) (outs j)
    simp only [Equiv.apply_symm_apply] at hslot
    exact List.mem_singleton.1 ha ▸ hslot ▸ slotToNat_lt _

/-- Base degree/size parameter `B₀ = 3 * ((m + 1) ^ 2 + ℓ + 1)` of the Beigel–Tarui tower. -/
@[expose] def baseBound (m ℓ : ℕ) : ℕ := 3 * ((m + 1) ^ 2 + ℓ + 1)

/-- Linear unfolding equation for `baseBound` exposed to `grind`. -/
@[scoped grind =]
theorem baseBound_eq (m ℓ : ℕ) : baseBound m ℓ = 3 * ((m + 1) ^ 2 + ℓ + 1) := rfl

/-- Binary budget exponent `(B₀ + 2) * (2 * B₀) ^ 5 ^ (d * (m + 2))` making all caps inactive. -/
@[expose] def budgetExpOf (d m ℓ : ℕ) : ℕ :=
  (baseBound m ℓ + 2) * (2 * baseBound m ℓ) ^ 5 ^ (d * (m + 2))

/-- `budgetExpOf d m` is polynomial-time in unary `ℓ`. -/
theorem computableInPolyTime_budgetExpOf (d m : ℕ) {α : Type} {encIn : α ↪ List Bool}
    {fℓ : α → ℕ} (hℓ : ComputableInPolyTime fℓ encIn encUnary) :
    ComputableInPolyTime (fun a => budgetExpOf d m (fℓ a)) encIn encNat := by
  polytime [budgetExpOf, baseBound]

/-- Every budget exponent is at least `baseBound m ℓ + 2`. -/
theorem baseBound_add_two_le_budgetExpOf (d m ℓ : ℕ) :
    baseBound m ℓ + 2 ≤ budgetExpOf d m ℓ :=
  Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by grind)))

scoped grind_pattern baseBound_add_two_le_budgetExpOf => budgetExpOf d m ℓ

/-- General `budgetExpOf` envelope from a linear upper bound `2 * baseBound m ℓ ≤ A₀ * L`. -/
theorem budgetExpOf_le_of_mul_le {d m ℓ A₀ L : ℕ} (h2B : 2 * baseBound m ℓ ≤ A₀ * L) :
    budgetExpOf d m ℓ ≤ A₀ ^ (5 ^ (d * (m + 2)) + 1) * L ^ (5 ^ (d * (m + 2)) + 1) := by
  have hB2 : baseBound m ℓ + 2 ≤ A₀ * L :=
    (by grind : baseBound m ℓ + 2 ≤ 2 * baseBound m ℓ).trans h2B
  calc budgetExpOf d m ℓ = (baseBound m ℓ + 2) * (2 * baseBound m ℓ) ^ 5 ^ (d * (m + 2)) := rfl
    _ ≤ (A₀ * L) * (A₀ * L) ^ 5 ^ (d * (m + 2)) := Nat.mul_le_mul hB2 (Nat.pow_le_pow_left h2B _)
    _ = A₀ ^ (5 ^ (d * (m + 2)) + 1) * L ^ (5 ^ (d * (m + 2)) + 1) := by
        rw [← pow_succ', Nat.mul_pow]

end Cslib.Circuits.Boolean.SymAnd.ACC0Compile
