/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.SymCircuitValue.Encoding

/-!
# Bit-level validation predicate and instance reconstruction

This module formalizes the structural bit-level validity predicate
`Cslib.Complexity.SymCircuitValue.ValidWord` on arbitrary binary words `w : List Bool` with parsed
header `(d, s, m, n, out)` and proves its exact correspondence with encoded
`SymCircuitValueInstance` values satisfying the logarithmic depth cap.

## Main definitions

* `Cslib.Complexity.SymCircuitValue.isLeafBit`, `Cslib.Complexity.SymCircuitValue.isInternalBit`:
  bit-level leaf vs. internal-gate classification from the thermometer depth table.
* `Cslib.Complexity.SymCircuitValue.ValidLeafCA`,
  `Cslib.Complexity.SymCircuitValue.ValidInternalCA`,
  `Cslib.Complexity.SymCircuitValue.ValidCAAt`: gate-level child and accepting-weight validity
  structures checked by the counter program's `valCABlock`.
* `Cslib.Complexity.SymCircuitValue.ValidWord`: full bit-level structural validity predicate for
  candidate encodings of depth at most `c * (Nat.log2 w.length + 1)`.

## Main results

* `Cslib.Complexity.SymCircuitValue.exists_instance_of_validWord`: every bitstring satisfying
  `ValidWord c w d s m n out` is the exact encoding of a reconstructed `SymCircuitValueInstance`.
* `Cslib.Complexity.SymCircuitValue.validWord_of_instance`: every depth-bounded
  `SymCircuitValueInstance` encodes to a word satisfying `ValidWord`.
* `Cslib.Complexity.SymCircuitValue.validWord_header_unique`: prefix-freeness of `headerBits`
  forces any two valid parses of the same word to agree on `(d, s, m, n, out)`.

## Implementation notes

Per-gate child and accepting-weight obligations are structured as named `Prop`-valued records
(`ValidLeafCA`, `ValidInternalCA`, `ValidCAAt`) rather than nested conjunctions so both the
verification proofs and the top-level membership theorem access individual invariants by field
name. Thermometer-code decoding and one-hot table verification use a local `List.range` helper
(`length_filter_range_le_one_iff`).
-/

public section

namespace Cslib.Complexity.SymCircuitValue

open Cslib.Catalytic
open SymCircuitValueInstance

/-! ### `List.range` helper -/

/-- Filtering `List.range n` leaves at most one element iff the predicate holds at most once. -/
theorem length_filter_range_le_one_iff {n : ℕ} {p : ℕ → Bool} :
    ((List.range n).filter p).length ≤ 1 ↔
      ∀ a < n, ∀ b < n, p a = true → p b = true → a = b := by
  have hnd : ((List.range n).filter p).Nodup := List.nodup_range.filter p
  match hfl : (List.range n).filter p with
  | [] =>
    refine ⟨fun _ a ha _ _ hpa _ => ?_, fun _ => Nat.zero_le _⟩
    exact absurd (hfl ▸ List.mem_filter.mpr ⟨List.mem_range.mpr ha, hpa⟩) List.not_mem_nil
  | [x] =>
    refine ⟨fun _ a ha b hb hpa hpb => ?_, fun _ => le_rfl⟩
    have hma : a = x :=
      List.mem_singleton.mp (hfl ▸ List.mem_filter.mpr ⟨List.mem_range.mpr ha, hpa⟩)
    have hmb : b = x :=
      List.mem_singleton.mp (hfl ▸ List.mem_filter.mpr ⟨List.mem_range.mpr hb, hpb⟩)
    exact hma.trans hmb.symm
  | a :: b :: rest =>
    rw [hfl] at hnd
    have ha := List.mem_filter.mp (hfl ▸ List.mem_cons_self)
    have hb := List.mem_filter.mp (hfl ▸ List.mem_cons_of_mem a List.mem_cons_self)
    refine ⟨fun h => by simp at h, fun huniq => ?_⟩
    have hab := huniq a (List.mem_range.mp ha.1) b (List.mem_range.mp hb.1) ha.2 hb.2
    exact absurd (hab ▸ List.mem_cons_self) (List.nodup_cons.mp hnd).1

/-! ### Bit-level table predicates and gate-level validity structures -/

/-- Bit-level predicate asserting that gate `g` has thermometer depth `0` (a leaf gate). -/
abbrev isLeafBit (w : List Bool) (d s m n out g : ℕ) : Prop :=
  d = 0 ∨ w.getD (depthOffset d s m n out + g * d) false = false

/-- Bit-level predicate asserting that gate `g` has positive thermometer depth (internal gate). -/
abbrev isInternalBit (w : List Bool) (d s m n out g : ℕ) : Prop :=
  0 < d ∧ w.getD (depthOffset d s m n out + g * d) false = true

theorem isInternalBit_iff_not_isLeafBit {w : List Bool} {d s m n out g : ℕ} :
    isInternalBit w d s m n out g ↔ ¬ isLeafBit w d s m n out g := by
  grind

/-- Whether child slot `p` of gate `g` has at least one `true` entry in `childBits`. -/
abbrev childSlotActive (w : List Bool) (d s m n out g p : ℕ) : Bool :=
  (List.range s).any fun h => w.getD (childOffset d s m n out + (g * m + p) * s + h) false

/-- Number of active child slots (fan-in) of gate `g` in `childBits`. -/
abbrev gateDegree (w : List Bool) (d s m n out g : ℕ) : ℕ :=
  ((List.range m).filter (childSlotActive w d s m n out g)).length

/-- Thermometer monotonicity of `depthBits` across all `s` gates. -/
abbrev DepthMono (w : List Bool) (d s m n out : ℕ) : Prop :=
  ∀ g < s, ∀ j, j + 1 < d →
    w.getD (depthOffset d s m n out + g * d + (j + 1)) false = true →
    w.getD (depthOffset d s m n out + g * d + j) false = true

/-- One-hot leaf-table count invariant across all `s` gates (`1` on leaves, `0` on internal
gates). -/
abbrev LeafCountValid (w : List Bool) (d s m n out : ℕ) : Prop :=
  ∀ g < s,
    ((List.range (n + 2)).filter fun t =>
        w.getD (leafOffset d s m n out + g * (n + 2) + t) false).length =
      if isLeafBit w d s m n out g then 1 else 0

/-- Child-table and accepting-weight-table validity for a depth-`0` (leaf) gate `g`. -/
structure ValidLeafCA (w : List Bool) (d s m n out g : ℕ) : Prop where
  /-- All `m * s` child bits of a leaf gate are `false`. -/
  child_zero : ∀ p < m, ∀ h < s,
    w.getD (childOffset d s m n out + (g * m + p) * s + h) false = false
  /-- All `m + 1` accepting-weight bits of a leaf gate are `false`. -/
  acc_zero : ∀ a < m + 1,
    w.getD (acceptOffset d s m n out + g * (m + 1) + a) false = false

/-- Child-table and accepting-weight-table validity for a positive-depth (internal) gate `g`. -/
structure ValidInternalCA (w : List Bool) (d s m n out g : ℕ) : Prop where
  /-- Each child slot `p < m` sets at most one target gate bit. -/
  child_unique : ∀ p < m,
    ((List.range s).filter fun h =>
      w.getD (childOffset d s m n out + (g * m + p) * s + h) false).length ≤ 1
  /-- Active child slots form a contiguous prefix of `0 .. m - 1`. -/
  child_prefix : ∀ p, p + 1 < m →
    (∃ h < s, w.getD (childOffset d s m n out + (g * m + (p + 1)) * s + h) false = true) →
    ∃ h < s, w.getD (childOffset d s m n out + (g * m + p) * s + h) false = true
  /-- Every referenced child gate `h` has strictly smaller thermometer depth than `g`. -/
  child_depth : ∀ p < m, ∀ h < s,
    w.getD (childOffset d s m n out + (g * m + p) * s + h) false = true →
    ∀ j < d, w.getD (depthOffset d s m n out + h * d + j) false = true →
      j + 1 < d ∧ w.getD (depthOffset d s m n out + g * d + (j + 1)) false = true
  /-- Accepting weights strictly above the gate's active fan-in are `false`. -/
  acc_le : ∀ a < m + 1, gateDegree w d s m n out g < a →
    w.getD (acceptOffset d s m n out + g * (m + 1) + a) false = false

/-- Gate-level validity predicate checked by `valCABlock` for gate `g < s`. -/
structure ValidCAAt (w : List Bool) (d s m n out g : ℕ) : Prop where
  /-- Leaf-gate child and accepting-weight zero checks. -/
  leaf_valid : isLeafBit w d s m n out g → ValidLeafCA w d s m n out g
  /-- Internal-gate child uniqueness, contiguity, DAG depth, and accepting-weight bound checks. -/
  internal_valid : isInternalBit w d s m n out g → ValidInternalCA w d s m n out g

/-- Structural bit-level validity predicate on an arbitrary binary word `w` with parsed header
`(d, s, m, n, out)`. Holds iff `w` is the exact encoding of some `SymCircuitValueInstance` with
depth at most `c * (Nat.log2 w.length + 1)`. -/
structure ValidWord (c : ℕ) (w : List Bool) (d s m n out : ℕ) : Prop where
  /-- Designated output gate index lies in `Fin s`. -/
  out_lt : out < s
  /-- Total bit length matches `encodedLength d s m n out`. -/
  len_eq : w.length = encodedLength d s m n out
  /-- Leading prefix matches the unary header `headerBits d s m n out`. -/
  hdr_eq : w.take (depthOffset d s m n out) = headerBits d s m n out
  /-- Circuit depth satisfies the logarithmic depth cap `c * (Nat.log2 w.length + 1)`. -/
  depth_cap : d ≤ c * (Nat.log2 w.length + 1)
  /-- Thermometer gate-depth rows are monotone non-increasing. -/
  depth_mono : DepthMono w d s m n out
  /-- One-hot leaf-source counts match gate leaf/internal status. -/
  leaf_count : LeafCountValid w d s m n out
  /-- Leaf gates have all-zero child tables. -/
  child_zero : ∀ g < s, isLeafBit w d s m n out g →
    ∀ p < m, ∀ h < s, w.getD (childOffset d s m n out + (g * m + p) * s + h) false = false
  /-- Internal gates have at most one target gate per child slot. -/
  child_pos_unique : ∀ g < s, isInternalBit w d s m n out g →
    ∀ p < m,
      ((List.range s).filter fun h =>
        w.getD (childOffset d s m n out + (g * m + p) * s + h) false).length ≤ 1
  /-- Internal gates occupy a contiguous prefix of child slots. -/
  child_pos_prefix : ∀ g < s, isInternalBit w d s m n out g →
    ∀ p, p + 1 < m →
      (∃ h < s, w.getD (childOffset d s m n out + (g * m + (p + 1)) * s + h) false = true) →
      ∃ h < s, w.getD (childOffset d s m n out + (g * m + p) * s + h) false = true
  /-- Internal gates strictly dominate the thermometer depths of all their children. -/
  child_pos_depth : ∀ g < s, isInternalBit w d s m n out g →
    ∀ p < m, ∀ h < s, w.getD (childOffset d s m n out + (g * m + p) * s + h) false = true →
      ∀ j < d, w.getD (depthOffset d s m n out + h * d + j) false = true →
        j + 1 < d ∧ w.getD (depthOffset d s m n out + g * d + (j + 1)) false = true
  /-- Leaf gates have all-zero accepting-weight rows. -/
  acc_zero : ∀ g < s, isLeafBit w d s m n out g →
    ∀ a < m + 1, w.getD (acceptOffset d s m n out + g * (m + 1) + a) false = false
  /-- Internal gates reject Hamming weights exceeding their active fan-in. -/
  acc_pos_le : ∀ g < s, isInternalBit w d s m n out g →
    ∀ a < m + 1, gateDegree w d s m n out g < a →
      w.getD (acceptOffset d s m n out + g * (m + 1) + a) false = false

section ValidWordHelpers

variable {c d s m n out : ℕ} {w : List Bool}

/-- Every `ValidWord` satisfies the per-gate `ValidCAAt` contract at every gate `g < s`. -/
theorem ValidWord.validCAAt (hv : ValidWord c w d s m n out) {g : ℕ} (hg : g < s) :
    ValidCAAt w d s m n out g where
  leaf_valid h0 :=
    { child_zero := hv.child_zero g hg h0
      acc_zero := hv.acc_zero g hg h0 }
  internal_valid hpos :=
    { child_unique := hv.child_pos_unique g hg hpos
      child_prefix := hv.child_pos_prefix g hg hpos
      child_depth := hv.child_pos_depth g hg hpos
      acc_le := hv.acc_pos_le g hg hpos }

/-- Any `ValidWord` on a word whose prefix equals `headerBits d s m n out` must have the exact
same five header parameters `(d, s, m, n, out)`. -/
theorem validWord_header_unique {d' s' m' n' out' : ℕ}
    (hhdr : w.take (depthOffset d s m n out) = headerBits d s m n out)
    (hv : ValidWord c w d' s' m' n' out') :
    d' = d ∧ s' = s ∧ m' = m ∧ n' = n ∧ out' = out := by
  have heq : headerBits d' s' m' n' out' ++ w.drop (depthOffset d' s' m' n' out') =
      headerBits d s m n out ++ w.drop (depthOffset d s m n out) := by
    rw [← hv.hdr_eq, List.take_append_drop, ← hhdr, List.take_append_drop]
  obtain ⟨hd, hs, hm, hn, ho, _⟩ := headerBits_prefix_inj heq
  exact ⟨hd, hs, hm, hn, ho⟩

end ValidWordHelpers

/-! ### Thermometer decoding and instance reconstruction -/

private theorem monotone_thermometer_eq {d : ℕ} (f : ℕ → Bool)
    (hmono : ∀ j, j + 1 < d → f (j + 1) = true → f j = true) :
    ((List.range d).filter f).length ≤ d ∧
      ∀ j < d, f j = decide (j < ((List.range d).filter f).length) := by
  refine ⟨(List.length_filter_le ..).trans (by simp), ?_⟩
  induction d with
  | zero => exact fun _ hj => (Nat.not_lt_zero _ hj).elim
  | succ d ih =>
    have ih' := ih fun j hj => hmono j (Nat.lt_succ_of_lt hj)
    have hle : ((List.range d).filter f).length ≤ d := (List.length_filter_le ..).trans (by simp)
    intro j hj
    rw [List.range_succ, List.filter_append, List.length_append]
    cases hfd : f d with
    | false =>
      simp only [List.filter_cons, hfd, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.length_nil, Nat.add_zero]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjd | rfl
      · exact ih' j hjd
      · simp [hfd, hle]
    | true =>
      have hlen : ((List.range d).filter f).length = d := by
        cases d with
        | zero => simp
        | succ d' =>
          have hlast := ih' d' (Nat.lt_succ_self d')
          rw [hmono d' (Nat.lt_succ_self _) hfd, eq_comm, decide_eq_true_eq] at hlast
          omega
      simp only [List.filter_cons_of_pos hfd, List.filter_nil, List.length_singleton, hlen, hj,
        decide_true]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjd | rfl
      · rw [ih' j hjd, hlen, decide_eq_true hjd]
      · exact hfd

/-- Reconstruct a normalized `SymCircuitValueInstance` from any bitstring satisfying
`ValidWord c w d s m n out`. -/
theorem exists_instance_of_validWord {c d s m n out : ℕ} {w : List Bool}
    (hv : ValidWord c w d s m n out) :
    ∃ I : SymCircuitValueInstance,
      encSymCircuitValue I = w ∧
      I.circuit.maxDepth ≤ c * (Nat.log2 w.length + 1) := by
  let offD := depthOffset d s m n out
  let offL := leafOffset d s m n out
  let offC := childOffset d s m n out
  let offA := acceptOffset d s m n out
  let offI := inputOffset d s m n out
  have hone_hot {N : ℕ} {f : ℕ → Bool} (h1 : ((List.range N).filter f).length = 1) :
      ∃ x < N, (List.range N).filter f = [x] ∧ ∀ k < N, f k = decide (x = k) := by
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    refine ⟨x, List.mem_range.mp (List.mem_filter.mp (hx ▸ List.mem_cons_self)).1, hx,
      fun k hk => ?_⟩
    have hm : k ∈ (List.range N).filter f ↔ k = x := by rw [hx, List.mem_singleton]
    simp only [List.mem_filter, List.mem_range, hk, true_and] at hm
    rw [Bool.eq_iff_iff, hm, decide_eq_true_eq, eq_comm]
  -- Phase 1: decode thermometer gate depths and characterize leaf vs. internal gates.
  let gd : Fin s → ℕ := fun g =>
    ((List.range d).filter fun j => w.getD (offD + g.val * d + j) false).length
  have hgd_spec (g : Fin s) : gd g ≤ d ∧
      ∀ j < d, w.getD (offD + g.val * d + j) false = decide (j < gd g) :=
    monotone_thermometer_eq _ (hv.depth_mono g.val g.isLt)
  have hgd_zero_iff (g : Fin s) : gd g = 0 ↔ isLeafBit w d s m n out g.val := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp [gd, isLeafBit]
    · have h0 := (hgd_spec g).2 0 (Nat.pos_of_ne_zero hd)
      simp only [Nat.add_zero] at h0
      simp only [isLeafBit, hd, false_or]
      change gd g = 0 ↔ w.getD (offD + g.val * d) false = false
      rw [h0]
      simp
  have hgd_pos_iff (g : Fin s) : 1 ≤ gd g ↔ isInternalBit w d s m n out g.val := by
    rw [isInternalBit_iff_not_isLeafBit, ← hgd_zero_iff g]
    omega
  -- Phase 2: decode one-hot leaf specifications on leaf gates.
  let decodeLeaf : ℕ → LeafSource n := fun t =>
    if t = 0 then .const false
    else if t = 1 then .const true
    else if h : t - 2 < n then .input ⟨t - 2, h⟩ else .const false
  have hdecodeLeaf_code (t : ℕ) (ht : t < n + 2) : leafCode (decodeLeaf t) = t := by
    rcases t with _ | _ | t'
    · rfl
    · rfl
    · simp only [decodeLeaf, leafCode, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.reduceEqDiff, show t' + 1 + 1 - 2 < n by omega, ↓reduceDIte]
      omega
  let ls : Fin s → LeafSource n := fun g =>
    if gd g = 0 then
      match ((List.range (n + 2)).filter fun t => w.getD (offL + g.val * (n + 2) + t) false) with
      | t :: _ => decodeLeaf t
      | [] => .const false
    else .const false
  have hls_bit (g : Fin s) (t : ℕ) (ht : t < n + 2) :
      w.getD (offL + g.val * (n + 2) + t) false =
        if gd g = 0 then decide (leafCode (ls g) = t) else false := by
    have hcnt := hv.leaf_count g.val g.isLt
    by_cases hg0 : gd g = 0
    · simp only [(hgd_zero_iff g).mp hg0, ↓reduceIte] at hcnt
      obtain ⟨t0, ht0, hfl, hf⟩ := hone_hot hcnt
      simp only [hg0, ↓reduceIte, ls, offL, hfl, hdecodeLeaf_code t0 ht0]
      exact hf t ht
    · simp only [show ¬ isLeafBit w d s m n out g.val from mt (hgd_zero_iff g).mpr hg0, ↓reduceIte,
        List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range] at hcnt
      simpa only [hg0, ↓reduceIte, Bool.eq_false_iff] using hcnt t ht
  -- Phase 3: decode contiguous slot-indexed child lists.
  let slotHas (g : Fin s) (p : ℕ) : Bool := childSlotActive w d s m n out g.val p
  let deg (g : Fin s) : ℕ := gateDegree w d s m n out g.val
  have hslot_spec (g : Fin s) (hg : 1 ≤ gd g) :
      deg g ≤ m ∧ ∀ p < m, slotHas g p = decide (p < deg g) :=
    monotone_thermometer_eq (slotHas g) fun p hp hnext => by
      simp only [slotHas, childSlotActive, List.any_eq_true, List.mem_range] at hnext ⊢
      exact hv.child_pos_prefix g.val g.isLt ((hgd_pos_iff g).mp hg) p hp hnext
  let slotChild (g : Fin s) (p : ℕ) : Fin s :=
    match (List.range s).filter fun h => w.getD (offC + (g.val * m + p) * s + h) false with
    | h :: _ => if hh : h < s then ⟨h, hh⟩ else ⟨out, hv.out_lt⟩
    | [] => ⟨out, hv.out_lt⟩
  let ch : Fin s → List (Fin s) := fun g =>
    if gd g = 0 then [] else (List.range (deg g)).map (slotChild g)
  have hch_len (g : Fin s) (hg : 1 ≤ gd g) : (ch g).length = deg g := by
    simp [ch, Nat.ne_of_gt hg]
  have hch_bit (g : Fin s) (p : ℕ) (h : Fin s) (hp : p < m) :
      w.getD (offC + (g.val * m + p) * s + h.val) false = decide ((ch g)[p]? = some h) := by
    by_cases hg0 : gd g = 0
    · rw [hv.child_zero g.val g.isLt ((hgd_zero_iff g).mp hg0) p hp h.val h.isLt]
      simp [ch, hg0]
    · have hgpos : 1 ≤ gd g := Nat.pos_of_ne_zero hg0
      have hss := (hslot_spec g hgpos).2 p hp
      by_cases hpd : p < deg g
      · have h1 : ((List.range s).filter fun h' =>
            w.getD (offC + (g.val * m + p) * s + h') false).length = 1 :=
          Nat.le_antisymm (hv.child_pos_unique g.val g.isLt ((hgd_pos_iff g).mp hgpos) p hp) <| by
            obtain ⟨h0, hh0, ht0⟩ := List.any_eq_true.mp (hss.trans (decide_eq_true hpd))
            exact List.length_pos_of_mem
              ((List.mem_filter (p := fun h' => w.getD (offC + (g.val * m + p) * s + h') false)).mpr
                ⟨hh0, ht0⟩)
        obtain ⟨h1, hh1, hfl, hf⟩ := hone_hot h1
        simp only [ch, hg0, ↓reduceIte, List.getElem?_map, List.getElem?_range hpd, Option.map_some,
          slotChild, offC, hfl, hh1, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]
        exact hf h.val h.isLt
      · rw [List.getElem?_eq_none (by simpa [ch, hg0] using Nat.le_of_not_lt hpd)]
        simp only [reduceCtorEq, decide_false, Bool.eq_false_iff]
        intro htr
        have htrue : slotHas g p = true :=
          List.any_eq_true.mpr ⟨h.val, List.mem_range.mpr h.isLt, htr⟩
        simp [hss, hpd] at htrue
  -- Phase 4: assemble the `SymLayerCircuit` and `SymCircuitValueInstance`, then verify encoding.
  let acc : Fin s → Finset ℕ := fun g =>
    (Finset.range (m + 1)).filter fun a => w.getD (offA + g.val * (m + 1) + a) false = true
  let C : SymLayerCircuit :=
    { numInputs := n, numGates := s, maxDepth := d, maxFanIn := m
      gateDepth := gd, leafSpec := ls, children := ch, acceptSet := acc
      gateDepth_le := fun g => (hgd_spec g).1
      child_depth_lt := fun g hg h hh => by
        have hg0 : gd g ≠ 0 := Nat.ne_of_gt hg
        simp only [ch, hg0, ↓reduceIte, List.mem_map, List.mem_range] at hh
        obtain ⟨p, hpd, rfl⟩ := hh
        have hpm : p < m := lt_of_lt_of_le hpd (hslot_spec g hg).1
        have hbit : w.getD (offC + (g.val * m + p) * s + (slotChild g p).val) false = true := by
          simpa [ch, hg0, hpd] using hch_bit g p (slotChild g p) hpm
        by_cases h0 : gd (slotChild g p) = 0
        · omega
        · have hjlt : gd (slotChild g p) - 1 < d :=
            lt_of_lt_of_le (by omega) (hgd_spec (slotChild g p)).1
          have ⟨h1, h2⟩ := hv.child_pos_depth g.val g.isLt ((hgd_pos_iff g).mp hg) p hpm
            _ (slotChild g p).isLt hbit _ hjlt
            (((hgd_spec (slotChild g p)).2 _ hjlt).trans (decide_eq_true (by omega)))
          rw [(hgd_spec g).2 _ h1, decide_eq_true_eq] at h2
          omega
      children_length_le := fun g hg => (hch_len g hg).symm ▸ (hslot_spec g hg).1
      acceptSet_le := fun g hg a ha => by
        simp only [acc, Finset.mem_filter, Finset.mem_range] at ha
        rw [hch_len g hg]
        by_contra hgt
        exact Bool.false_ne_true ((hv.acc_pos_le g.val g.isLt ((hgd_pos_iff g).mp hg) a ha.1
          (Nat.lt_of_not_le hgt)).symm.trans ha.2) }
  let I : SymCircuitValueInstance :=
    { circuit := C, input := fun i => w.getD (offI + i.val) false, outGate := ⟨out, hv.out_lt⟩
      leafSpec_of_pos := fun g hg => by
        dsimp only [C] at hg ⊢
        simp [ls, Nat.ne_of_gt hg]
      children_of_zero := fun g hg => by
        dsimp only [C] at hg ⊢
        simp [ch, hg]
      acceptSet_of_zero := fun g hg => Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
        dsimp only [C, acc] at ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        exact Bool.false_ne_true
          ((hv.acc_zero g.val g.isLt ((hgd_zero_iff g).mp hg) a ha.1).symm.trans ha.2) }
  refine ⟨I, ?_, hv.depth_cap⟩
  change I.encode = w
  refine List.ext_getElem (I.length_encode.trans hv.len_eq.symm) fun idx h1 h2 => ?_
  suffices hget : I.encode[idx]? = some (w.getD idx false) by
    simpa only [List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some, Option.some.injEq] using hget
  have hdecomp {x base rows cols : ℕ} (hpos : 0 < cols) (hlo : base ≤ x)
      (hhi : x < base + rows * cols) :
      ∃ r c, r < rows ∧ c < cols ∧ base + r * cols + c = x :=
    ⟨(x - base) / cols, (x - base) % cols,
      Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ by omega), Nat.mod_lt _ hpos, by
        have hdm := Nat.div_add_mod (x - base) cols
        rw [Nat.mul_comm] at hdm
        omega⟩
  by_cases hcA : idx < offD
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some,
      ← List.getElem?_eq_getElem h2]
    have hI : I.encode = headerBits d s m n out ++
        (I.depthBits ++ I.leafBits ++ I.childBits ++ I.acceptBits ++ I.inputBits) := by
      simp only [encode, List.append_assoc]
      rfl
    rw [hI, List.getElem?_append_left (by simpa [offD] using hcA), ← hv.hdr_eq,
      List.getElem?_take_of_lt hcA]
  · by_cases hcB : idx < offL
    · obtain ⟨g, j, hg, hj, rfl⟩ := hdecomp (Nat.pos_of_ne_zero fun hd =>
        hcA (by simpa [offD, offL, leafOffset, hd] using hcB)) (by omega) hcB
      rw [I.getElem?_encode_depth hg hj, (hgd_spec ⟨g, hg⟩).2 j hj]
    · by_cases hcC : idx < offC
      · obtain ⟨g, t, hg, ht, rfl⟩ := hdecomp (Nat.succ_pos _) (by omega) hcC
        rw [I.getElem?_encode_leaf hg ht, hls_bit ⟨g, hg⟩ t ht]
      · by_cases hcD : idx < offA
        · have hmpos : 0 < m := Nat.pos_of_ne_zero fun hm =>
            hcC (by simpa [offA, offC, acceptOffset, hm] using hcD)
          obtain ⟨q, h, hq, hh, rfl⟩ := hdecomp (Nat.zero_lt_of_lt hv.out_lt) (by omega) hcD
          obtain ⟨g, p, hg, hp, hqeq⟩ :=
            hdecomp hmpos (Nat.zero_le q) ((Nat.zero_add (s * m)).symm ▸ hq)
          rw [Nat.zero_add] at hqeq
          rw [← hqeq, I.getElem?_encode_child hg hp hh, hch_bit ⟨g, hg⟩ p ⟨h, hh⟩ hp]
        · by_cases hcE : idx < offI
          · obtain ⟨g, a, hg, ha, rfl⟩ := hdecomp (Nat.succ_pos _) (by omega) hcE
            rw [I.getElem?_encode_accept hg ha]
            dsimp only [I, C, acc]
            simp [ha, offA]
          · have hi : idx - offI < n := by
              rw [hv.len_eq, encodedLength] at h2
              omega
            rw [← Nat.add_sub_of_le (Nat.le_of_not_lt hcE), I.getElem?_encode_input hi]

/-- Every depth-bounded `SymCircuitValueInstance` encodes to a word satisfying `ValidWord`. -/
theorem validWord_of_instance {c : ℕ} (I : SymCircuitValueInstance)
    (hdepth : I.circuit.maxDepth ≤ c * (Nat.log2 I.encode.length + 1)) :
    ValidWord c I.encode I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn
      I.circuit.numInputs I.outGate.val := by
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let m := I.circuit.maxFanIn
  let n := I.circuit.numInputs
  let out := I.outGate.val
  let offD := depthOffset d s m n out
  let offL := leafOffset d s m n out
  let offC := childOffset d s m n out
  let offA := acceptOffset d s m n out
  -- Phase 1: `getD` accessors for each encoded section and leaf/internal classification.
  have hgetD_depth {g j : ℕ} (hg : g < s) (hj : j < d) :
      I.encode.getD (offD + g * d + j) false = decide (j < I.circuit.gateDepth ⟨g, hg⟩) :=
    (List.getD_eq_getElem?_getD ..).trans (congrArg (·.getD false) (I.getElem?_encode_depth hg hj))
  have hgetD_leaf {g t : ℕ} (hg : g < s) (ht : t < n + 2) :
      I.encode.getD (offL + g * (n + 2) + t) false =
        if I.circuit.gateDepth ⟨g, hg⟩ = 0 then decide (leafCode (I.circuit.leafSpec ⟨g, hg⟩) = t)
        else false :=
    (List.getD_eq_getElem?_getD ..).trans (congrArg (·.getD false) (I.getElem?_encode_leaf hg ht))
  have hgetD_child {g p h : ℕ} (hg : g < s) (hp : p < m) (hh : h < s) :
      I.encode.getD (offC + (g * m + p) * s + h) false =
        decide ((I.circuit.children ⟨g, hg⟩)[p]? = some ⟨h, hh⟩) :=
    (List.getD_eq_getElem?_getD ..).trans
      (congrArg (·.getD false) (I.getElem?_encode_child hg hp hh))
  have hgetD_acc {g a : ℕ} (hg : g < s) (ha : a < m + 1) :
      I.encode.getD (offA + g * (m + 1) + a) false = decide (a ∈ I.circuit.acceptSet ⟨g, hg⟩) :=
    (List.getD_eq_getElem?_getD ..).trans (congrArg (·.getD false) (I.getElem?_encode_accept hg ha))
  have hisLeaf {g : ℕ} (hg : g < s) :
      isLeafBit I.encode d s m n out g ↔ I.circuit.gateDepth ⟨g, hg⟩ = 0 := by
    rcases eq_or_ne d 0 with hd0 | hd0
    · have := I.circuit.gateDepth_le ⟨g, hg⟩
      simp only [isLeafBit, hd0, true_or, true_iff]
      omega
    · have h0 := hgetD_depth hg (Nat.pos_of_ne_zero hd0)
      simp only [Nat.add_zero] at h0
      simp only [isLeafBit, hd0, false_or]
      change I.encode.getD (offD + g * d) false = false ↔ _
      rw [h0]
      simp
  have hisPos {g : ℕ} (hg : g < s) :
      isInternalBit I.encode d s m n out g ↔ 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ := by
    rw [isInternalBit_iff_not_isLeafBit, hisLeaf hg]
    omega
  -- Phase 2: discharge all twelve `ValidWord` fields directly from the encoded tables.
  refine
    { out_lt := I.outGate.isLt, len_eq := I.length_encode, depth_cap := hdepth
      hdr_eq := by
        simp only [encode, List.append_assoc]
        exact List.take_left' (length_headerBits d s m n out)
      depth_mono := fun g hg j hj h1 => by
        rw [hgetD_depth hg hj, decide_eq_true_eq] at h1
        rw [hgetD_depth hg (by omega), decide_eq_true_eq]
        omega
      leaf_count := fun g hg => by
        rw [if_congr (hisLeaf hg) rfl rfl]
        by_cases hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0
        · simp only [hg0, ↓reduceIte]
          let t0 := leafCode (I.circuit.leafSpec ⟨g, hg⟩)
          have h1 : ((List.range (n + 2)).filter fun t =>
              I.encode.getD (offL + g * (n + 2) + t) false) =
              (List.range (n + 2)).filter (· == t0) :=
            List.filter_congr fun t ht => by
              rw [hgetD_leaf hg (List.mem_range.mp ht)]
              simp only [hg0, ↓reduceIte, t0]
              rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
              exact eq_comm
          rw [show (List.range (n + 2)).filter _ = _ from h1, ← List.count_eq_length_filter,
            List.Nodup.count List.nodup_range]
          simp [show t0 < n + 2 from leafCode_lt _]
        · simp only [hg0, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff,
            List.mem_range]
          intro t ht
          rw [hgetD_leaf hg ht]
          simp [hg0]
      child_zero := fun g hg h0 p hp h hh => by
        rw [hgetD_child hg hp hh, I.children_of_zero ⟨g, hg⟩ ((hisLeaf hg).mp h0)]
        rfl
      child_pos_unique := fun g hg _ p hp =>
        length_filter_range_le_one_iff.mpr fun a ha b hb hta htb => by
          rw [hgetD_child hg hp ha, decide_eq_true_eq] at hta
          rw [hgetD_child hg hp hb, decide_eq_true_eq] at htb
          exact congrArg Fin.val (Option.some.inj (hta.symm.trans htb))
      child_pos_prefix := fun g hg _ p hp ⟨h, hh, htr⟩ => by
        rw [hgetD_child hg hp hh, decide_eq_true_eq] at htr
        have hlen := (List.getElem?_eq_some_iff.mp htr).1
        let v := (I.circuit.children ⟨g, hg⟩)[p]'(by omega)
        refine ⟨v.val, v.isLt, ?_⟩
        rw [hgetD_child hg (by omega) v.isLt, List.getElem?_eq_getElem (by omega)]
        simp [v]
      child_pos_depth := fun g hg hpos p hp h hh htr j hj hjb => by
        rw [hgetD_child hg hp hh, decide_eq_true_eq] at htr
        have hlt := I.circuit.child_depth_lt ⟨g, hg⟩ ((hisPos hg).mp hpos) ⟨h, hh⟩
          (List.mem_of_getElem? htr)
        rw [hgetD_depth hh hj, decide_eq_true_eq] at hjb
        have hle := I.circuit.gateDepth_le ⟨g, hg⟩
        refine ⟨by omega, ?_⟩
        rw [hgetD_depth hg (by omega), decide_eq_true_eq]
        omega
      acc_zero := fun g hg h0 a ha => by
        rw [hgetD_acc hg ha, I.acceptSet_of_zero ⟨g, hg⟩ ((hisLeaf hg).mp h0)]
        rfl
      acc_pos_le := fun g hg hpos a ha hgt => by
        have hdeg : gateDegree I.encode d s m n out g = (I.circuit.children ⟨g, hg⟩).length := by
          have hcl := I.circuit.children_length_le ⟨g, hg⟩ ((hisPos hg).mp hpos)
          have hany (p : ℕ) (hp : p < m) :
              childSlotActive I.encode d s m n out g p =
                decide (p < (I.circuit.children ⟨g, hg⟩).length) := by
            rw [Bool.eq_iff_iff]
            simp only [childSlotActive, List.any_eq_true, List.mem_range, decide_eq_true_eq]
            refine ⟨fun ⟨h, hh, htr⟩ => ?_, fun hpl => ?_⟩
            · rw [hgetD_child hg hp hh, decide_eq_true_eq] at htr
              exact (List.getElem?_eq_some_iff.mp htr).1
            · let v := (I.circuit.children ⟨g, hg⟩)[p]'hpl
              refine ⟨v.val, v.isLt, ?_⟩
              rw [hgetD_child hg hp v.isLt, List.getElem?_eq_getElem hpl]
              simp [v]
          rw [gateDegree, List.filter_congr fun p hp => hany p (List.mem_range.mp hp)]
          obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show _ ≤ m from hcl)
          rw [hr, List.range_add, List.filter_append,
            List.filter_eq_self.mpr fun p hp => decide_eq_true (List.mem_range.mp hp),
            List.filter_eq_nil_iff.mpr fun p hp => by
              obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
              simp,
            List.append_nil, List.length_range]
        rw [hdeg] at hgt
        rw [hgetD_acc hg ha, decide_eq_false_iff_not]
        exact fun hmem =>
          absurd (I.circuit.acceptSet_le ⟨g, hg⟩ ((hisPos hg).mp hpos) a hmem) (by omega) }

end Cslib.Complexity.SymCircuitValue
