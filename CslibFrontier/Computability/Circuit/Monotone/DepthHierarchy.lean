/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Monotone.PebblingLifting
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation of the monotone NC hierarchy and `mNC ⊊ mP/poly`

This module defines the non-uniform monotone polylogarithmic-depth hierarchy
`MonotoneNC i := Boolean.PolylogDepth Monotone.interpretation i` (`mNCⁱ`), its union
`MonotoneNCAll := ⋃ i, MonotoneNC i` (`mNC`), and non-uniform polynomial-size monotone circuits
`MonotonePPoly` (`mP/poly`), and proves unconditional strict separations.

**Attribution and scope.** [RazMcKenzie1999] (Combinatorica 19(3):403–435; exact theorem/page
locators unverified against the journal PDF) separates the monotone `NC` hierarchy (`i ≥ 1`) and
`mNC ⊊ mP` via `DART`/`Gen` with an index-style gadget, and [GoosPitassiWatson2018] (Theorem 3)
proves index-gadget deterministic lifting. This formalization instead uses the low-discrepancy
inner-product-mod-2 lifting route of
`CslibFrontier/Computability/Circuit/Monotone/PebblingLifting.lean` (following
[ChattopadhyayFilmusKorothMeirPitassi2021], arXiv:1904.13056v4, Lemma 3.9 and Section 4.1; main
theorem locator unverified) on `PebblingSearch (pyramid h)` to separate the non-uniform classes
`MonotoneNC i` for every `i : ℕ` (including `i = 0`):

1. **Strict monotone NC hierarchy (`MonotoneNC_ssubset_succ`)**: for every `i : ℕ` (including
   `i = 0`, separating constant monotone depth from `mNC¹`, and `i = 1`, separating `mNC¹` from
   `mNC²`), `MonotoneNC i ⊂ MonotoneNC (i + 1)`.
   The witness language `monotoneHierarchyLang i` places `pyramidPebbleFn h b` at input lengths
   `hierInputLen i r` with `h = (r + 1) ^ i` and `b = r + 1 + 2048 * ⌈log₂ |V(Π_h)|⌉` (and
   constant `false` on all other input lengths). Every slice has a linear-size monotone circuit of
   at most `3 * n + 1` gates and depth at most `3 * (⌊log₂ n⌋ + 1) ^ (i + 1)`, while at
   `r + 1 = 2 ^ t` our lifted monotone KW bound forces depth `Ω((log₂ n) ^ (i + 1))` even for
   monotone circuits of unbounded size.
2. **Strict separation `mNC ⊊ mP/poly` (`MonotoneNCAll_ssubset_MonotonePPoly`)**: the witness
   language `monotonePolyLang` places `pyramidPebbleFn (r + 1) (2048 * ⌈log₂ |V(Π_{r+1})|⌉)` at
   input lengths `polyInputLen r` (and constant `false` elsewhere). Every slice has a strictly
   linear-size monotone circuit (`≤ 3 * n + 1` gates), yet infinitely many slices satisfy
   `n ≤ C.depth ^ 12291` for every monotone circuit `C` of arbitrary size
   (`poly_depth_lower_monotonePolyLang`), and exponential monotone formula leaf size
   `2 ^ (2 ^ t - 1) < F.leafSize` (`exp_formulaSize_lower_monotonePolyLang`).
   Consequently `monotonePolyLang ∈ MonotonePPoly` and `monotonePolyLang ∉ MonotoneNCAll`.

All classes here are **non-uniform** (matching `Cslib.Circuits.Boolean.NC` and
`Cslib.Circuits.Boolean.PPoly`), over the fan-in-two monotone basis `Monotone.signature` (constants,
binary AND, binary OR).

## Main definitions

* `Cslib.Circuits.Monotone.MonotoneNC`: non-uniform `mNCⁱ` (polynomial size, depth
  `O((log n) ^ i)` over `Monotone.interpretation`).
* `Cslib.Circuits.Monotone.MonotoneNCAll`: non-uniform `mNC = ⋃ i, mNCⁱ`.
* `Cslib.Circuits.Monotone.MonotonePPoly`: non-uniform `mP/poly` (polynomial-size monotone
  circuits).
* `Cslib.Circuits.Monotone.monotoneHierarchyLang`: witness language (`noncomputable` via
  `Classical.choose`, over computable `pyramidPebbleFn`) separating `MonotoneNC i` from
  `MonotoneNC (i + 1)`.
* `Cslib.Circuits.Monotone.monotonePolyLang`: linear-size monotone circuit witness language
  (`noncomputable` via `Classical.choose`, over computable `pyramidPebbleFn`) separating
  `MonotoneNCAll` from `MonotonePPoly`.

## Main results

* `Cslib.Circuits.Monotone.MonotoneNC_mono`, `Cslib.Circuits.Monotone.MonotoneNC_subset_NC`,
  `Cslib.Circuits.Monotone.MonotoneNC_subset_MonotoneNCAll`,
  `Cslib.Circuits.Monotone.MonotoneNCAll_subset_MonotonePPoly`,
  `Cslib.Circuits.Monotone.MonotonePPoly_subset_PPoly`: basic inclusions.
* `Cslib.Circuits.Monotone.slice_monotoneHierarchyLang_at`,
  `Cslib.Circuits.Monotone.monotone_slice_monotoneHierarchyLang`,
  `Cslib.Circuits.Monotone.monotoneHierarchyLang_mem_succ`,
  `Cslib.Circuits.Monotone.monotoneHierarchyLang_notMem`,
  `Cslib.Circuits.Monotone.MonotoneNC_ssubset_succ`: **`mNCⁱ ⊊ mNCⁱ⁺¹`** for all `i : ℕ`.
* `Cslib.Circuits.Monotone.slice_monotonePolyLang_at`,
  `Cslib.Circuits.Monotone.monotone_slice_monotonePolyLang`,
  `Cslib.Circuits.Monotone.monotonePolyLang_linear_size`,
  `Cslib.Circuits.Monotone.monotonePolyLang_mem_MonotonePPoly`,
  `Cslib.Circuits.Monotone.polyInputLen_two_pow_sub_one_le`,
  `Cslib.Circuits.Monotone.poly_depth_lower_monotonePolyLang`,
  `Cslib.Circuits.Monotone.exp_formulaSize_lower_monotonePolyLang`,
  `Cslib.Circuits.Monotone.monotonePolyLang_notMem_MonotoneNCAll`,
  `Cslib.Circuits.Monotone.MonotoneNCAll_ssubset_MonotonePPoly`: **`mNC ⊊ mP/poly`** with linear
  monotone circuit size, polynomial monotone circuit depth, and exponential monotone formula size.

## References

* [R. Raz and P. McKenzie, *Separation of the Monotone NC Hierarchy*][RazMcKenzie1999] (locator
  unverified)
* [M. Göös, T. Pitassi, and T. Watson, *Deterministic Communication vs. Partition
  Number*][GoosPitassiWatson2018], Theorem 3
* [A. Chattopadhyay, Y. Filmus, S. Koroth, O. Meir, and T. Pitassi, *Query-to-Communication Lifting
  Using Low-Discrepancy Gadgets*][ChattopadhyayFilmusKorothMeirPitassi2021], arXiv:1904.13056v4,
  Lemma 3.9 and Section 4.1 (main theorem locator unverified)
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.Circuits.Boolean Cslib.Pebbling

/-! ## Non-uniform monotone depth and size classes -/

/-- **Non-uniform `mNCⁱ`**: languages over `Bool` decided at each input length `n` by fan-in-two
monotone circuits of polynomially bounded size and depth at most `c * (⌊log₂ n⌋ + 1) ^ i`. -/
@[expose] def MonotoneNC (i : ℕ) : Set (Language Bool) :=
  PolylogDepth interpretation i

/-- **Non-uniform `mNC`**: the union `⋃ i, mNCⁱ` of all monotone polylogarithmic-depth classes. -/
@[expose] def MonotoneNCAll : Set (Language Bool) :=
  ⋃ i : ℕ, MonotoneNC i

/-- **Non-uniform `mP/poly`**: languages over `Bool` decided at each input length `n` by
fan-in-two monotone circuits of polynomially bounded size. -/
@[expose] def MonotonePPoly : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : Circuit signature n 1,
      C.Computes interpretation (single (L.slice n)) ∧ C.size ≤ s n}

/-- `MonotoneNC` is monotone in the depth exponent. -/
theorem MonotoneNC_mono {i j : ℕ} (hij : i ≤ j) : MonotoneNC i ⊆ MonotoneNC j :=
  PolylogDepth.mono_exponent hij

/-- Every monotone `NCⁱ` language lies in `NCⁱ`. -/
theorem MonotoneNC_subset_NC (i : ℕ) : MonotoneNC i ⊆ NC i :=
  PolylogDepth.mono toDeMorgan

/-- Every `MonotoneNC i` lies in `MonotoneNCAll`. -/
theorem MonotoneNC_subset_MonotoneNCAll (i : ℕ) : MonotoneNC i ⊆ MonotoneNCAll :=
  Set.subset_iUnion MonotoneNC i

/-- Every `MonotoneNC i` lies in `MonotonePPoly`. -/
theorem MonotoneNC_subset_MonotonePPoly (i : ℕ) : MonotoneNC i ⊆ MonotonePPoly := by
  rintro L ⟨_, s, hs, hC⟩
  exact ⟨s, hs, fun n => let ⟨C, hCc, _, hCs⟩ := hC n; ⟨C, hCc, hCs⟩⟩

/-- **`mNC ⊆ mP/poly`**. -/
theorem MonotoneNCAll_subset_MonotonePPoly : MonotoneNCAll ⊆ MonotonePPoly :=
  Set.iUnion_subset MonotoneNC_subset_MonotonePPoly

/-- **`mP/poly ⊆ P/poly`**. -/
theorem MonotonePPoly_subset_PPoly : MonotonePPoly ⊆ PPoly := by
  rintro L ⟨s, hs, hC⟩
  refine hs.mono_of_le fun n => ?_
  obtain ⟨C, hCc, hCs⟩ := hC n
  have hdm : (C.mapOp toDeMorgan).Computes Boolean.interpretation (single (L.slice n)) :=
    hCc.mapOp
  exact (complexity_le_of_computes _ hdm).trans (by simpa only [Circuit.size_mapOp] using hCs)

/-! ## Elementary arithmetic and constant-circuit helpers -/

private theorem pyramidVertexCount_mono {h₁ h₂ : ℕ} (h : h₁ ≤ h₂) :
    PyramidVertex.count h₁ ≤ PyramidVertex.count h₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

private theorem pyramidVertexCount_strictMono : StrictMono PyramidVertex.count := fun a b hab => by
  simp only [PyramidVertex.count]
  obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self (a + 1)).two_dvd
  have : (a + 1) * (a + 2) + 2 ≤ (b + 1) * (b + 2) := by nlinarith
  omega

private theorem pyramidVertexCount_two_pow_le (m : ℕ) :
    PyramidVertex.count (2 ^ m) ≤ 2 ^ (2 * m + 2) := by
  simp only [PyramidVertex.count]
  have h2 : 2 ^ (2 * m + 2) = 4 * (2 ^ m * 2 ^ m) := by rw [pow_add, two_mul, pow_add]; ring
  have : (2 ^ m + 1) * (2 ^ m + 2) ≤ 2 * 2 ^ (2 * m + 2) := by
    nlinarith [Nat.one_le_two_pow (n := m)]
  omega

private theorem exists_constFalse_monotoneCircuit (n : ℕ) :
    ∃ C : Circuit signature n 1,
      C.Computes interpretation (single (fun _ : BitString n => false)) ∧
      C.size ≤ 1 ∧ C.depth ≤ 1 := by
  let line : Line signature n 0 := ⟨.const false, Fin.elim0⟩
  refine ⟨{ program := Program.empty.gate line, outputs := fun _ => .gate 0 },
    fun x => funext fun j => by rw [Fin.eq_zero j]; rfl, le_rfl,
    (Circuit.depth_le_iff _).2 fun _ => ?_⟩
  change (Program.empty.gate line).depths (Fin.last 0) ≤ 1
  rw [Program.depths_gate_last, Line.depth_le_add_one_iff]
  exact fun a => a.elim0

/-! ## Strict separation of the monotone NC hierarchy (`mNCⁱ ⊊ mNCⁱ⁺¹`) -/

/-- Pyramid height schedule for separating `MonotoneNC i` from `MonotoneNC (i + 1)`. -/
@[expose] def hierHeight (i r : ℕ) : ℕ :=
  (r + 1) ^ i

/-- Gadget bit-length schedule for separating `MonotoneNC i` from `MonotoneNC (i + 1)`. -/
@[expose] def hierBits (i r : ℕ) : ℕ :=
  r + 1 + 2048 * Nat.clog 2 (PyramidVertex.count (hierHeight i r))

/-- Input-length schedule for `monotoneHierarchyLang i`. -/
@[expose] def hierInputLen (i r : ℕ) : ℕ :=
  pyramidInputSize (hierHeight i r) (hierBits i r)

private theorem hierBits_strictMono (i : ℕ) : StrictMono (hierBits i) := fun a b hab => by
  simp only [hierBits]
  have hh : hierHeight i a ≤ hierHeight i b := Nat.pow_le_pow_left (by omega) i
  have := Nat.clog_mono_right 2 (pyramidVertexCount_mono hh)
  omega

theorem hierInputLen_strictMono (i : ℕ) : StrictMono (hierInputLen i) := fun a b hab => by
  have hb := hierBits_strictMono i hab
  exact Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul (pyramidVertexCount_mono (Nat.pow_le_pow_left (by omega) i))
      (Nat.pow_le_pow_right (by decide) hb.le))
    (Nat.pow_lt_pow_right (by decide) hb)

open Classical in
/-- Monotone witness language (`noncomputable` via `Classical.choose`, over computable
`pyramidPebbleFn`) separating `MonotoneNC i` from `MonotoneNC (i + 1)`. -/
@[expose] noncomputable def monotoneHierarchyLang (i : ℕ) : Language Bool :=
  Language.ofSlices fun n =>
    if h : ∃ r : ℕ, hierInputLen i r = n then
      fun x =>
        pyramidPebbleFn (hierHeight i (Classical.choose h)) (hierBits i (Classical.choose h))
          (x ∘ Fin.cast (Classical.choose_spec h))
    else
      fun _ => false

/-- Active slices of `monotoneHierarchyLang i` equal `pyramidPebbleFn`. -/
@[simp] theorem slice_monotoneHierarchyLang_at (i r : ℕ) :
    (monotoneHierarchyLang i).slice (hierInputLen i r) =
      pyramidPebbleFn (hierHeight i r) (hierBits i r) := by
  rw [monotoneHierarchyLang, Language.slice_ofSlices]
  funext x
  simp only [show ∃ r' : ℕ, hierInputLen i r' = hierInputLen i r from ⟨r, rfl⟩, ↓reduceDIte]
  generalize_proofs hp pf
  have hcr : Classical.choose hp = r :=
    (hierInputLen_strictMono i).injective (Classical.choose_spec hp)
  generalize Classical.choose hp = c at pf hcr ⊢
  subst hcr
  rfl

/-- Every slice of `monotoneHierarchyLang i` is monotone. -/
theorem monotone_slice_monotoneHierarchyLang (i n : ℕ) :
    Monotone ((monotoneHierarchyLang i).slice n) := by
  by_cases h : ∃ r : ℕ, hierInputLen i r = n
  · obtain ⟨r, rfl⟩ := h
    exact slice_monotoneHierarchyLang_at i r ▸ monotone_pyramidPebbleFn _ _
  · rw [monotoneHierarchyLang, Language.slice_ofSlices]
    simp only [h, ↓reduceDIte]
    exact fun _ _ _ => le_rfl

/-- `monotoneHierarchyLang i` lies in `MonotoneNC (i + 1)` (with strictly linear gate count
`≤ 3 * n + 1` and depth `≤ 3 * (⌊log₂ n⌋ + 1) ^ (i + 1)`). -/
theorem monotoneHierarchyLang_mem_succ (i : ℕ) :
    monotoneHierarchyLang i ∈ MonotoneNC (i + 1) := by
  refine PolylogDepth.mem_iff.2 ⟨3, fun n => 3 * n + 1, by fun_prop, fun n => ?_⟩
  by_cases h : ∃ r : ℕ, hierInputLen i r = n
  · obtain ⟨r, rfl⟩ := h
    rw [slice_monotoneHierarchyLang_at]
    obtain ⟨C, hCc, hCs, hCd⟩ :=
      exists_monotoneCircuit_pyramidPebbleFn (hierHeight i r) (hierBits i r)
    have hlog_ge : hierBits i r ≤ Nat.log 2 (hierInputLen i r) := by
      simp only [hierInputLen, pyramidInputSize]
      nat_log
    have hH_le : hierHeight i r ≤ (Nat.log 2 (hierInputLen i r) + 1) ^ i :=
      Nat.pow_le_pow_left (by simp only [hierBits] at hlog_ge; omega) i
    have := Nat.one_le_pow i (Nat.log 2 (hierInputLen i r) + 1) (by omega)
    exact ⟨C, hCc, hCd.trans <|
      (Nat.mul_le_mul
        (show 2 * hierHeight i r + 1 ≤ 3 * (Nat.log 2 (hierInputLen i r) + 1) ^ i by omega)
        (show hierBits i r + 1 ≤ Nat.log 2 (hierInputLen i r) + 1 by omega)).trans_eq
        (by rw [pow_succ]; ring),
      by change C.size ≤ 3 * pyramidInputSize _ _ + 1; omega⟩
  · rw [monotoneHierarchyLang, Language.slice_ofSlices]
    simp only [h, ↓reduceDIte]
    obtain ⟨C, hCc, hCs, hCd⟩ := exists_constFalse_monotoneCircuit n
    have := Nat.one_le_pow (i + 1) (Nat.log 2 n + 1) (by omega)
    exact ⟨C, hCc, by omega, by omega⟩

private theorem hierInputLen_two_pow_sub_one_lt (i t : ℕ)
    (ht : 4096 * (i + 1) * (t + 1) < 2 ^ t) :
    hierInputLen i (2 ^ t - 1) < 2 ^ (8 * 2 ^ t) := by
  have hr1 : 2 ^ t - 1 + 1 = 2 ^ t := Nat.sub_add_cancel Nat.one_le_two_pow
  have hv_le : PyramidVertex.count (hierHeight i (2 ^ t - 1)) ≤ 2 ^ (2 * t * i + 2) := by
    simpa only [hierHeight, hr1, ← pow_mul, mul_assoc] using pyramidVertexCount_two_pow_le (t * i)
  have hclog_le : Nat.clog 2 (PyramidVertex.count (hierHeight i (2 ^ t - 1))) ≤ 2 * t * i + 2 := by
    nat_log
  have hB_le : hierBits i (2 ^ t - 1) ≤ 2 * 2 ^ t := by simp only [hierBits, hr1]; nlinarith
  have h2ti : 2 * t * i + 3 ≤ 2 ^ t := by nlinarith
  have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  simp only [hierInputLen, pyramidInputSize]
  nat_log

/-- `monotoneHierarchyLang i` cannot be computed by any family of monotone circuits (even of
unbounded size) of depth `c * (⌊log₂ n⌋ + 1) ^ i`. -/
theorem not_exists_monotoneCircuit_depth_le_monotoneHierarchyLang (i c : ℕ) :
    ¬ ∀ n, ∃ C : Circuit signature n 1,
        C.Computes interpretation (single ((monotoneHierarchyLang i).slice n)) ∧
        C.depth ≤ c * (Nat.log 2 n + 1) ^ i := by
  intro hall
  let K := max (4096 * (i + 1)) (768 * c * 8 ^ i + 1)
  obtain ⟨t, htK⟩ := (by fun_prop :
    PolynomiallyBounded fun t => K * (t + 1)).eventually_lt_two_pow.exists
  let r := 2 ^ t - 1
  have hr1 : r + 1 = 2 ^ t := Nat.sub_add_cancel Nat.one_le_two_pow
  have hH_eq : hierHeight i r = 2 ^ (t * i) := by simp only [hierHeight, hr1, ← pow_mul]
  have hN_lt := hierInputLen_two_pow_sub_one_lt i t
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left _ _)) htK)
  have hlog_le : Nat.log 2 (hierInputLen i r) + 1 ≤ 8 * 2 ^ t := Nat.succ_le_of_lt (by nat_log)
  obtain ⟨C, hCc, hCd⟩ := hall (hierInputLen i r)
  rw [slice_monotoneHierarchyLang_at] at hCc
  have hh : 1 ≤ hierHeight i r := Nat.one_le_pow _ _ (by omega)
  have hlb := le_mul_depth_of_computes_pyramidPebbleFn hh (by unfold hierBits; nat_log) C hCc
  have hub : C.depth ≤ c * 8 ^ i * 2 ^ (t * i) :=
    hCd.trans <| (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlog_le i)).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_assoc])
  have hcomb : 2 ^ (t * i) * 2 ^ t ≤ 2 ^ (t * i) * (768 * c * 8 ^ i) := by
    rw [← hH_eq]
    exact (Nat.mul_le_mul (by omega) (by simp only [hierBits, hr1]; omega)).trans <|
      hlb.trans <| (Nat.mul_le_mul_left 768 hub).trans_eq (by rw [hH_eq]; ring)
  have := Nat.le_of_mul_le_mul_left hcomb (Nat.two_pow_pos (t * i))
  have := (le_max_right (4096 * (i + 1)) (768 * c * 8 ^ i + 1)).trans_lt <|
    (Nat.le_mul_of_pos_right K (by omega)).trans_lt htK
  omega

/-- `monotoneHierarchyLang i ∉ MonotoneNC i`. -/
theorem monotoneHierarchyLang_notMem (i : ℕ) :
    monotoneHierarchyLang i ∉ MonotoneNC i := by
  intro hmem
  obtain ⟨c, _, _, hC⟩ := PolylogDepth.mem_iff.1 hmem
  exact not_exists_monotoneCircuit_depth_le_monotoneHierarchyLang i c
    fun n => let ⟨C, hCc, hCd, _⟩ := hC n; ⟨C, hCc, hCd⟩

/-- **Raz–McKenzie monotone NC hierarchy separation** [RazMcKenzie1999] (Combinatorica
19(3):403–435, locator unverified; proved here for non-uniform `MonotoneNC i` for all `i : ℕ`,
including `i = 0`, via low-discrepancy lifting on `pyramidPebbleFn`):
`MonotoneNC i ⊂ MonotoneNC (i + 1)` (`mNCⁱ ⊊ mNCⁱ⁺¹`). -/
theorem MonotoneNC_ssubset_succ (i : ℕ) : MonotoneNC i ⊂ MonotoneNC (i + 1) :=
  Set.ssubset_iff_subset_ne.2 ⟨MonotoneNC_mono (Nat.le_succ i), fun heq =>
    monotoneHierarchyLang_notMem i (heq ▸ monotoneHierarchyLang_mem_succ i)⟩

/-! ## Strict separation `mNC ⊊ mP/poly` (linear size vs. polynomial depth) -/

/-- Gadget bit-length schedule for the polynomial-depth monotone language `monotonePolyLang`. -/
@[expose] def polyBits (r : ℕ) : ℕ :=
  2048 * Nat.clog 2 (PyramidVertex.count (r + 1))

/-- Input-length schedule for `monotonePolyLang`. -/
@[expose] def polyInputLen (r : ℕ) : ℕ :=
  pyramidInputSize (r + 1) (polyBits r)

theorem polyInputLen_strictMono : StrictMono polyInputLen := fun a b hab => by
  have hv := pyramidVertexCount_strictMono (by omega : a + 1 < b + 1)
  have hb : polyBits a ≤ polyBits b := Nat.mul_le_mul_left 2048 (Nat.clog_mono_right 2 hv.le)
  exact Nat.add_lt_add_of_lt_of_le
    ((Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos (by decide))).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb)))
    (Nat.pow_le_pow_right (by decide) hb)

open Classical in
/-- Monotone witness language (`noncomputable` via `Classical.choose`, over computable
`pyramidPebbleFn`) with linear-size (`≤ 3 * n + 1`) monotone circuits and polynomial monotone
circuit depth (`n ≤ C.depth ^ 12291` on infinitely many slices). -/
@[expose] noncomputable def monotonePolyLang : Language Bool :=
  Language.ofSlices fun n =>
    if h : ∃ r : ℕ, polyInputLen r = n then
      fun x =>
        pyramidPebbleFn (Classical.choose h + 1) (polyBits (Classical.choose h))
          (x ∘ Fin.cast (Classical.choose_spec h))
    else
      fun _ => false

/-- Active slices of `monotonePolyLang` equal `pyramidPebbleFn`. -/
@[simp] theorem slice_monotonePolyLang_at (r : ℕ) :
    monotonePolyLang.slice (polyInputLen r) = pyramidPebbleFn (r + 1) (polyBits r) := by
  rw [monotonePolyLang, Language.slice_ofSlices]
  funext x
  simp only [show ∃ r' : ℕ, polyInputLen r' = polyInputLen r from ⟨r, rfl⟩, ↓reduceDIte]
  generalize_proofs hp pf
  have hcr : Classical.choose hp = r := polyInputLen_strictMono.injective (Classical.choose_spec hp)
  generalize Classical.choose hp = c at pf hcr ⊢
  subst hcr
  rfl

/-- Every slice of `monotonePolyLang` is monotone. -/
theorem monotone_slice_monotonePolyLang (n : ℕ) :
    Monotone (monotonePolyLang.slice n) := by
  by_cases h : ∃ r : ℕ, polyInputLen r = n
  · obtain ⟨r, rfl⟩ := h
    exact slice_monotonePolyLang_at r ▸ monotone_pyramidPebbleFn _ _
  · rw [monotonePolyLang, Language.slice_ofSlices]
    simp only [h, ↓reduceDIte]
    exact fun _ _ _ => le_rfl

/-- Every slice of `monotonePolyLang` has a monotone circuit of strictly linear size
`≤ 3 * n + 1`. -/
theorem monotonePolyLang_linear_size (n : ℕ) :
    ∃ C : Circuit signature n 1,
      C.Computes interpretation (single (monotonePolyLang.slice n)) ∧ C.size ≤ 3 * n + 1 := by
  by_cases h : ∃ r : ℕ, polyInputLen r = n
  · obtain ⟨r, rfl⟩ := h
    rw [slice_monotonePolyLang_at]
    obtain ⟨C, hCc, hCs, -⟩ := exists_monotoneCircuit_pyramidPebbleFn (r + 1) (polyBits r)
    exact ⟨C, hCc, by change C.size ≤ 3 * pyramidInputSize _ _ + 1; omega⟩
  · rw [monotonePolyLang, Language.slice_ofSlices]
    simp only [h, ↓reduceDIte]
    obtain ⟨C, hCc, hCs, -⟩ := exists_constFalse_monotoneCircuit n
    exact ⟨C, hCc, by omega⟩

/-- `monotonePolyLang ∈ MonotonePPoly`. -/
theorem monotonePolyLang_mem_MonotonePPoly : monotonePolyLang ∈ MonotonePPoly :=
  ⟨fun n => 3 * n + 1, by fun_prop, monotonePolyLang_linear_size⟩

/-- Upper bound on the active input lengths `polyInputLen (2 ^ t - 1)`, relating the pyramid
height `2 ^ t` to `n` (`2 ^ t = Ω(n ^ (1 / 12291))`) for callers of
`exp_formulaSize_lower_monotonePolyLang`. -/
theorem polyInputLen_two_pow_sub_one_le (t : ℕ) :
    polyInputLen (2 ^ t - 1) < 2 ^ (12291 * (t + 1)) := by
  have hr1 : 2 ^ t - 1 + 1 = 2 ^ t := Nat.sub_add_cancel Nat.one_le_two_pow
  simp only [polyInputLen, pyramidInputSize, polyBits, hr1]
  have hv_le := pyramidVertexCount_two_pow_le t
  have hclog_le : Nat.clog 2 (PyramidVertex.count (2 ^ t)) ≤ 2 * t + 2 :=
    Nat.clog_le_of_le_pow hv_le
  have h1 : PyramidVertex.count (2 ^ t) * 8 ^ (2048 * Nat.clog 2 (PyramidVertex.count (2 ^ t))) ≤
      2 ^ (12290 * (t + 1)) := by nat_log
  have h2 : 2 ^ (2048 * Nat.clog 2 (PyramidVertex.count (2 ^ t))) < 2 ^ (12290 * (t + 1)) := by
    nat_log
  have h3 : 2 ^ (12290 * (t + 1)) + 2 ^ (12290 * (t + 1)) ≤ 2 ^ (12291 * (t + 1)) := by nat_log
  omega

private theorem polyBits_ge_4096 (r : ℕ) : 4096 ≤ polyBits r := by
  have hv3 := PyramidVertex.three_le_count (by omega : 1 ≤ r + 1)
  have hclog2 : 2 ≤ Nat.clog 2 (PyramidVertex.count (r + 1)) := by nat_log
  simp only [polyBits]
  omega

private theorem two_mul_two_pow_le_depth_monotonePolyLang (t : ℕ)
    (C : Circuit signature (polyInputLen (2 ^ t - 1)) 1)
    (hC : C.Computes interpretation (single (monotonePolyLang.slice (polyInputLen (2 ^ t - 1))))) :
    2 * 2 ^ t ≤ C.depth := by
  let r := 2 ^ t - 1
  have hr1 : r + 1 = 2 ^ t := Nat.sub_add_cancel Nat.one_le_two_pow
  rw [slice_monotonePolyLang_at] at hC
  have hlb := le_mul_depth_of_computes_pyramidPebbleFn (by omega : 1 ≤ r + 1)
    (by nat_log : _ ≤ 2 ^ (2048 * Nat.clog 2 _)) C hC
  have hmul : (r + 1 + 1) * 4096 ≤ 768 * C.depth :=
    (Nat.mul_le_mul_left _ (polyBits_ge_4096 r)).trans hlb
  omega

/-- **Polynomial monotone circuit-depth lower bound on infinitely many slices**: for every `t`,
at input length `n = polyInputLen (2 ^ t - 1)` (which grows strictly with `t`), every monotone
circuit `C` of arbitrary size computing `monotonePolyLang.slice n` satisfies
`n ≤ C.depth ^ 12291`. -/
theorem poly_depth_lower_monotonePolyLang (t : ℕ)
    (C : Circuit signature (polyInputLen (2 ^ t - 1)) 1)
    (hC : C.Computes interpretation (single (monotonePolyLang.slice (polyInputLen (2 ^ t - 1))))) :
    polyInputLen (2 ^ t - 1) ≤ C.depth ^ 12291 := by
  have hpow : 2 ^ (12291 * (t + 1)) = (2 * 2 ^ t) ^ 12291 := by
    rw [mul_comm, pow_mul, pow_succ' 2 t]
  exact (polyInputLen_two_pow_sub_one_le t).le.trans <| hpow.trans_le <|
    pow_le_pow_left₀ (Nat.zero_le _) (two_mul_two_pow_le_depth_monotonePolyLang t C hC) 12291

/-- **Exponential monotone formula leaf-size lower bound on infinitely many slices**: at
`n = polyInputLen (2 ^ t - 1)`, every monotone formula `F` computing `monotonePolyLang.slice n`
has more than `2 ^ (2 ^ t - 1)` leaves (while `n < 2 ^ (12291 * (t + 1))`, so
`2 ^ t = Ω(n ^ (1 / 12291))`). -/
theorem exp_formulaSize_lower_monotonePolyLang (t : ℕ)
    {F : Formula signature (polyInputLen (2 ^ t - 1))}
    (hF : F.Computes interpretation (monotonePolyLang.slice (polyInputLen (2 ^ t - 1)))) :
    2 ^ (2 ^ t - 1) < F.leafSize := by
  let r := 2 ^ t - 1
  have hr1 : r + 1 = 2 ^ t := Nat.sub_add_cancel Nat.one_le_two_pow
  rw [slice_monotonePolyLang_at] at hF
  have h := two_pow_lt_leafSize_pyramidPebbleFn (by omega : 1 ≤ r + 1)
    (by nat_log : _ ≤ 2 ^ (2048 * Nat.clog 2 _)) hF
  have hq : 2 ^ t ≤ (r + 1 + 1) * polyBits r / 3072 := by
    have := Nat.mul_le_mul_left (r + 1 + 1) (polyBits_ge_4096 r)
    omega
  exact (by nat_log : 2 ^ (2 ^ t - 1) ≤ 2 ^ ((r + 1 + 1) * polyBits r / 3072 - 1)).trans_lt h

/-- `monotonePolyLang ∉ MonotoneNC i` for every `i : ℕ`. -/
private theorem monotonePolyLang_notMem_MonotoneNC (i : ℕ) :
    monotonePolyLang ∉ MonotoneNC i := by
  intro hmem
  obtain ⟨c, _, _, hall⟩ := PolylogDepth.mem_iff.1 hmem
  obtain ⟨t, ht⟩ := (by fun_prop :
    PolynomiallyBounded fun t => c * 12292 ^ i * (t + 1) ^ i).eventually_lt_two_pow.exists
  obtain ⟨C, hCc, hCd, _⟩ := hall (polyInputLen (2 ^ t - 1))
  have hN_lt := polyInputLen_two_pow_sub_one_le t
  have hub : C.depth < 2 ^ t :=
    (hCd.trans <| (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_of_lt (by nat_log :
      Nat.log 2 (polyInputLen (2 ^ t - 1)) < 12292 * (t + 1))) i)).trans_eq
      (by rw [mul_pow, mul_assoc])).trans_lt ht
  have := two_mul_two_pow_le_depth_monotonePolyLang t C hCc
  omega

/-- `monotonePolyLang ∉ MonotoneNCAll`. -/
theorem monotonePolyLang_notMem_MonotoneNCAll : monotonePolyLang ∉ MonotoneNCAll := by
  simp only [MonotoneNCAll, Set.mem_iUnion, not_exists]
  exact monotonePolyLang_notMem_MonotoneNC

/-- **Unconditional separation `mNC ⊊ mP/poly`** [RazMcKenzie1999] (Combinatorica 19(3):403–435,
locator unverified): non-uniform monotone `NC` is strictly contained in non-uniform monotone
`P/poly` (witnessed by `monotonePolyLang`, whose slices have strictly linear `≤ 3 * n + 1` monotone
circuits yet require polynomial monotone depth and exponential monotone formula leaf size). -/
theorem MonotoneNCAll_ssubset_MonotonePPoly : MonotoneNCAll ⊂ MonotonePPoly :=
  Set.ssubset_iff_subset_ne.2 ⟨MonotoneNCAll_subset_MonotonePPoly, fun heq =>
    monotonePolyLang_notMem_MonotoneNCAll (heq ▸ monotonePolyLang_mem_MonotonePPoly)⟩

end Cslib.Circuits.Monotone
