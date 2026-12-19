/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.FlatDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Split
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Outer/inner framing, 2-state DFA, token compaction, and syntax validity

Proves exactness of Layers 0–3 of the flat Boolean specification on raw `n`-bit words: framed
`delimit` bitstreams, the 2-state `AC⁰` parity-of-ones DFA, compacted token extraction
(`CompactedSpec`, `compacted_tokens_of_encFormulaValue`), slice balance (`balSum_eq_listBalSum`),
syntax validity (`validSyntax_eq_true_iff`), and monotonicity (`noNotTok_eq_true_iff_isMonotone`).
-/

public section

namespace Cslib.Circuits.Boolean.UniformNCFormulaBalance

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### Framed patterns and 2-state `AC⁰` inner-frame DFA -/

private theorem ofFn_inputPatBit (i : ℕ) :
    List.ofFn (fun k : Fin (inputPatLen i) => inputPatBit i k.val) =
      delimit (encFormulaToken (.input i)) := by
  have hlen_bits : i.bits.length = Nat.size i := Nat.size_eq_bits_len i
  have hlen : (delimit (encFormulaToken (.input i))).length = inputPatLen i := by
    enc_len [encFormulaToken, Function.Embedding.coeFn_mk, encNat_apply, hlen_bits, inputPatLen]
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun k hk _ => ?_
  rw [List.getElem_ofFn]
  have hk_lt : k < 5 + 2 * Nat.size i := by simpa only [List.length_ofFn, inputPatLen] using hk
  simp only [encFormulaToken, Function.Embedding.coeFn_mk, encNat_apply, delimit_cons]
  match k with
  | 0 | 1 | 2 | 3 => rfl
  | k + 4 =>
    simp only [List.getElem_cons_succ, inputPatBit, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, ↓reduceIte, show k + 4 ≠ 1 by omega, show k + 4 ≠ 2 by omega,
      show k + 4 ≠ 3 by omega]
    rw [getElem_delimit i.bits k (by enc_len [hlen_bits])]
    by_cases hlt : k < 2 * Nat.size i
    · simp only [hlt, show k + 4 < 4 + 2 * Nat.size i by omega, hlen_bits, ↓reduceDIte, ↓reduceIte,
        show (k + 4) % 2 = k % 2 by omega, show (k + 4 - 4) / 2 = k / 2 by omega]
      split_ifs with hmod
      · rfl
      · rw [Nat.testBit_eq_inth, List.getI_eq_getElem i.bits (by rw [hlen_bits]; omega)]
    · simp only [hlt, show ¬ (k + 4 < 4 + 2 * Nat.size i) by omega, hlen_bits, ↓reduceDIte,
        ↓reduceIte]

private theorem pat_eq_frame :
    patConst0 = delimit (encFormulaToken (.const false)) ∧
    patConst1 = delimit (encFormulaToken (.const true)) ∧
    patNot = delimit (encFormulaToken .not) ∧
    patAnd = delimit (encFormulaToken .and) ∧
    patOr = delimit (encFormulaToken .or) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Reconstruct a `delimit` prefix from `true` marks at even indices `< 2 * p` and `false` at
`2 * p`. -/
private theorem take_two_mul_add_one_eq_delimit (xs : List Bool) {p : ℕ}
    (hp : 2 * p < xs.length)
    (heven : ∀ q < p, xs.getD (2 * q) false = true)
    (hlast : xs.getD (2 * p) false = false) :
    xs.take (2 * p + 1) = delimit (List.ofFn fun q : Fin p => xs.getD (2 * q.val + 1) false) := by
  let c : List Bool := List.ofFn fun q : Fin p => xs.getD (2 * q.val + 1) false
  refine List.ext_getElem (by enc_len [List.length_take, c, List.length_ofFn]) fun i hi _ => ?_
  have hilt : i < 2 * p + 1 := by rw [List.length_take] at hi; omega
  rw [List.getElem_take, ← List.getD_eq_getElem xs false (by omega),
    getElem_delimit c i (by enc_len [c, List.length_ofFn])]
  by_cases h2p : i < 2 * p
  · simp only [c, List.length_ofFn, h2p, ↓reduceDIte]
    rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
    · simp only [Nat.mul_mod_right, ↓reduceIte]; exact heven q (by omega)
    · simp only [show (2 * q + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * q + 1) / 2 = q by omega, List.getElem_ofFn]
  · simp only [c, List.length_ofFn, h2p, ↓reduceDIte]
    simpa only [show i = 2 * p by omega] using hlast

private def dfaStep : Bool → Bool → Bool
  | false, true => true
  | false, false => false
  | true, _ => false

@[local simp] private theorem dfaStep_false (s : Bool) : dfaStep s false = false := by
  cases s <;> rfl

@[local simp] private theorem dfaStep_true (s : Bool) : dfaStep s true = !s := by
  cases s <;> rfl

private theorem exists_unique_trailing_true_run (T : List Bool) {j : ℕ}
    (hj : 0 < j) (hprev : T.getD (j - 1) false = true) :
    ∃ r₀ < j, (r₀ = 0 ∨ T.getD (r₀ - 1) false = false) ∧
      (∀ d < j - r₀, T.getD (r₀ + d) false = true) ∧
      ∀ r < j, (r = 0 ∨ T.getD (r - 1) false = false) →
        (∀ d < j - r, T.getD (r + d) false = true) → r = r₀ := by
  have hex0 : ∃ s < j, ∀ d < j - s, T.getD (s + d) false = true :=
    ⟨j - 1, by omega, fun d hd => by
      obtain rfl : d = 0 := by omega
      simpa using hprev⟩
  classical
  set r₀ := Nat.find hex0
  have hr₀ : r₀ < j ∧ ∀ d < j - r₀, T.getD (r₀ + d) false = true := Nat.find_spec hex0
  have hbd : r₀ = 0 ∨ T.getD (r₀ - 1) false = false := by
    by_cases hz : r₀ = 0
    · exact Or.inl hz
    · right
      by_contra hne
      have hrt := Bool.eq_true_of_not_eq_false hne
      refine Nat.find_min hex0 (show r₀ - 1 < r₀ by omega) ⟨by omega, fun d hd => ?_⟩
      cases d with
      | zero => simpa using hrt
      | succ d => rw [show r₀ - 1 + (d + 1) = r₀ + d by omega]; exact hr₀.2 d (by omega)
  have hle_of (r₁ r₂ : ℕ) (hr₂ : r₂ < j) (hb₂ : r₂ = 0 ∨ T.getD (r₂ - 1) false = false)
      (hall₁ : ∀ d < j - r₁, T.getD (r₁ + d) false = true) : r₂ ≤ r₁ := by
    by_contra hlt
    rcases hb₂ with rfl | hf
    · omega
    · have h1 := hall₁ (r₂ - 1 - r₁) (by omega)
      rw [show r₁ + (r₂ - 1 - r₁) = r₂ - 1 by omega, hf] at h1
      cases h1
  exact ⟨r₀, hr₀.1, hbd, hr₀.2, fun r hr hrb hrall =>
    le_antisymm (hle_of r₀ r hr hrb hr₀.2) (hle_of r r₀ hr₀.1 hbd hrall)⟩

/-- `AC⁰` parity-of-leading-ones characterization of `dfaStep` on any bit list `T`:
`foldl dfaStep false (T.take j) = true` iff the trailing run of `true`s before `j` is odd. -/
private theorem foldl_dfaStep_eq_true_iff (T : List Bool) :
    ∀ j ≤ T.length,
      (T.take j).foldl dfaStep false = true ↔
        ∃ r < j, (j - r) % 2 = 1 ∧ (r = 0 ∨ T.getD (r - 1) false = false) ∧
          ∀ d < j - r, T.getD (r + d) false = true := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hjlt : j < T.length := by omega
    have htk : T.take (j + 1) = T.take j ++ [T[j]'hjlt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hjlt, Option.toList_some]
    have hget : T.getD j false = T[j]'hjlt := List.getD_eq_getElem T false hjlt
    rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases hTj : T[j]'hjlt
    · simp only [dfaStep_false, Bool.false_eq_true, false_iff, not_exists]
      rintro r ⟨hr, _, _, hall⟩
      have h1 := hall (j - r) (by omega)
      rw [show r + (j - r) = j by omega, hget, hTj] at h1
      cases h1
    · rw [dfaStep_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih (by omega)]
      by_cases hprev : j = 0 ∨ T.getD (j - 1) false = false
      · refine ⟨fun _ => ⟨j, Nat.lt_succ_self j, by omega, hprev, fun d hd => by
            obtain rfl : d = 0 := by omega
            rw [Nat.add_zero, hget, hTj]⟩,
          fun _ ⟨r, hr, _, _, hall⟩ => hprev.elim (by omega) fun hpf => by
            have h1 := hall (j - 1 - r) (by omega)
            rw [show r + (j - 1 - r) = j - 1 by omega, hpf] at h1
            cases h1⟩
      · push Not at hprev
        obtain ⟨r₀, hr₀_lt, hr₀_bd, hr₀_all, hr₀_uniq⟩ :=
          exists_unique_trailing_true_run T (by omega) (Bool.eq_true_of_not_eq_false hprev.2)
        have huniq_succ (r : ℕ) (hr : r < j + 1) (hrb : r = 0 ∨ T.getD (r - 1) false = false)
            (hrall : ∀ d < j + 1 - r, T.getD (r + d) false = true) : r = r₀ :=
          if hrj : r = j then (hrj ▸ hrb).elim (by omega) (absurd · hprev.2)
          else hr₀_uniq r (by omega) hrb fun d hd => hrall d (by omega)
        refine ⟨fun hnot => ⟨r₀, by omega, by
            by_contra hodd
            exact hnot ⟨r₀, hr₀_lt, by omega, hr₀_bd, hr₀_all⟩, hr₀_bd, fun d hd =>
            if hdj : d < j - r₀ then hr₀_all d hdj
            else by rw [show r₀ + d = j by omega, hget, hTj]⟩,
          fun ⟨r, hr, hodd, hrb, hrall⟩ ⟨r', hr', hodd', hrb', hrall'⟩ => by
            have := huniq_succ r hr hrb hrall
            have := hr₀_uniq r' hr' hrb' hrall'
            omega⟩

private theorem foldl_dfaStep_frame (c : List Bool) :
    (delimit c).foldl dfaStep false = false := by
  induction c with
  | nil => rfl
  | cons b bs ih => simpa [delimit_cons, dfaStep] using ih

private theorem foldl_dfaStep_encList_chunks (chunks : List (List Bool)) :
    (encList encBits chunks).foldl dfaStep false = false := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => rw [encList_cons, List.foldl_append, encBits_apply, foldl_dfaStep_frame c, ih]

private theorem foldl_dfaStep_take_two_mul (T : List Bool) {p : ℕ}
    (hp : 2 * p ≤ T.length) (heven : ∀ q < p, T.getD (2 * q) false = true) :
    (T.take (2 * p)).foldl dfaStep false = false := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have h2p : 2 * p < T.length := by omega
    have h2p1 : 2 * p + 1 < T.length := by omega
    have htk : T.take (2 * (p + 1)) = T.take (2 * p) ++ [T[2 * p]'h2p, T[2 * p + 1]'h2p1] := by
      rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega, List.take_add_one, List.take_add_one,
        List.getElem?_eq_getElem h2p, List.getElem?_eq_getElem h2p1, Option.toList_some,
        Option.toList_some, List.append_assoc]; rfl
    have ht0 : T[2 * p]'h2p = true := by
      rw [← List.getD_eq_getElem T false h2p]; exact heven p (Nat.lt_succ_self p)
    rw [htk, List.foldl_append, ih (by omega) fun q hq => heven q (by omega), ht0]
    simp [dfaStep]

private theorem exists_chunks_of_dfaEnd :
    ∀ (k : ℕ) (T : List Bool), T.length = k → 0 < k →
      (T.take (k - 1)).foldl dfaStep false = false →
      T.getD (k - 1) false = false →
      ∃ chunks : List (List Bool), chunks ≠ [] ∧ T = encList encBits chunks := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hlen hk hprev hlast
    have hex_end : ∃ p, 2 * p < k ∧ T.getD (2 * p) false = false := by
      by_contra hall; push Not at hall
      have heven : ∀ q, 2 * q < k → T.getD (2 * q) false = true := fun q hq =>
        Bool.eq_true_of_not_eq_false (hall q hq)
      rcases Nat.even_or_odd' (k - 1) with ⟨p, hp | hp⟩
      · exact Bool.false_ne_true (hlast.symm.trans (hp ▸ heven p (by omega)))
      · have h2p : 2 * p < T.length := by omega
        have htk : T.take (k - 1) = T.take (2 * p) ++ [T[2 * p]'h2p] := by
          rw [hp, List.take_add_one, List.getElem?_eq_getElem h2p, Option.toList_some]
        have ht0 : T[2 * p]'h2p = true := by
          rw [← List.getD_eq_getElem T false h2p]; exact heven p (by omega)
        rw [htk, List.foldl_append,
          foldl_dfaStep_take_two_mul T (by omega) fun q hq => heven q (by omega), ht0] at hprev
        simp [dfaStep] at hprev
    classical
    set p := Nat.find hex_end
    have hp : 2 * p < k ∧ T.getD (2 * p) false = false := Nat.find_spec hex_end
    have hp_min : ∀ q < p, T.getD (2 * q) false = true := fun q hq =>
      Bool.eq_true_of_not_eq_false fun hf => Nat.find_min hex_end hq ⟨by omega, hf⟩
    let c : List Bool := List.ofFn fun q : Fin p => T.getD (2 * q.val + 1) false
    have hsplit : T = delimit c ++ T.drop (2 * p + 1) := by
      rw [← take_two_mul_add_one_eq_delimit T (by omega) hp_min hp.2, List.take_append_drop]
    by_cases hrem : 2 * p + 1 = k
    · refine ⟨[c], List.cons_ne_nil _ _, ?_⟩
      rw [hsplit, List.drop_eq_nil_of_le (by omega), List.append_nil, encList_cons, encList_nil,
        encBits_apply, List.append_nil]
    · set T' := T.drop (2 * p + 1)
      have hT'_len : T'.length = k - (2 * p + 1) := by simp [T', hlen]
      have hT'_prev : (T'.take (T'.length - 1)).foldl dfaStep false = false := by
        have htk : T.take (k - 1) = delimit c ++ T'.take (T'.length - 1) := by
          conv_lhs => rw [hsplit, List.take_append]
          rw [length_delimit, List.length_ofFn,
            List.take_of_length_le (by enc_len [c, List.length_ofFn]),
            show k - 1 - (2 * p + 1) = T'.length - 1 by omega]
        rwa [htk, List.foldl_append, foldl_dfaStep_frame c] at hprev
      have hT'_last : T'.getD (T'.length - 1) false = false := by
        rw [List.getD_eq_getElem T' false (by omega)]
        rw [List.getD_eq_getElem T false (by omega)] at hlast
        simpa only [T', List.getElem_drop, show 2 * p + 1 + (T'.length - 1) = k - 1 by omega]
          using hlast
      obtain ⟨cs, _, hcs⟩ := ih T'.length (by omega) T' rfl (by omega) hT'_prev hT'_last
      exact ⟨c :: cs, List.cons_ne_nil _ _, by rw [encList_cons, encBits_apply, ← hcs, ← hsplit]⟩

/-! ### Outer unframing and chunk boundary compaction -/

private structure OuterSpec {n : ℕ} (w : BitString n) (T v : List Bool) : Prop where
  hvo : validOuter w = true
  hisT : ∀ t, isTlen w t = true ↔ t = T.length
  hinT : ∀ j, inT w j = true ↔ j < T.length
  htBit : ∀ j, tBit w j = T.getD j false
  hltAr : ∀ i, ltArity w i = true ↔ i < v.length
  hvBit : ∀ i, vBit w i = v.getD i false

private theorem isTlen_eq_true_iff {n : ℕ} (w : BitString n) (t : ℕ) :
    isTlen w t = true ↔
      2 * t < n ∧ (∀ j < t, 2 * j < n ∧ wBit w (2 * j) = true) ∧ wBit w (2 * t) = false := by
  simp [isTlen, allMarks, and_assoc]

private theorem isTlen_unique {n : ℕ} (w : BitString n) {t1 t2 : ℕ}
    (h1 : isTlen w t1 = true) (h2 : isTlen w t2 = true) : t1 = t2 := by
  rw [isTlen_eq_true_iff] at h1 h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Bool.false_ne_true (h1.2.2.symm.trans (h2.2.1 t1 hlt).2)
  · exact Bool.false_ne_true (h2.2.2.symm.trans (h1.2.1 t2 hgt).2)

private theorem validOuter_of_eq {n : ℕ} (w : BitString n) (T v : List Bool)
    (hw : List.ofFn w = delimit T ++ v) : OuterSpec w T v := by
  have hlen : n = 2 * T.length + 1 + v.length := by
    simpa only [List.length_ofFn, List.length_append, length_delimit] using congrArg List.length hw
  have hget_even : ∀ j ≤ T.length, wBit w (2 * j) = decide (j < T.length) := fun j hj => by
    rw [wBit, hw, List.getD_append _ _ _ _ (by enc_len), getD_delimit_two_mul]
  have hget_odd : ∀ j < T.length, wBit w (2 * j + 1) = T.getD j false := fun j hj => by
    rw [wBit, hw, List.getD_append _ _ _ _ (by enc_len), getD_delimit_two_mul_add_one]
  have hTlen : isTlen w T.length = true := (isTlen_eq_true_iff w T.length).mpr
    ⟨by omega, fun j hj => ⟨by omega, by simp [hget_even j hj.le, hj]⟩,
      by simp [hget_even T.length le_rfl]⟩
  have hTlen_lt : T.length < innerLen n := by grind
  have hvo : validOuter w = true := by
    simp only [validOuter, List.any_eq_true, List.mem_range]
    exact ⟨T.length, hTlen_lt, hTlen⟩
  have hisT (t : ℕ) : isTlen w t = true ↔ t = T.length :=
    ⟨fun ht => isTlen_unique w ht hTlen, fun h => h ▸ hTlen⟩
  have hinT (j : ℕ) : inT w j = true ↔ j < T.length := by
    simp only [inT, hvo, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, allMarks,
      List.all_eq_true, List.mem_range]
    exact ⟨fun ⟨_, hall⟩ => by_contra fun hge => by
        have := (hall T.length (by omega)).2
        simp [hget_even T.length le_rfl] at this,
      fun hj => ⟨by omega, fun k hk =>
        ⟨by omega, by simp [hget_even k (by omega), Nat.lt_of_lt_of_le hk hj]⟩⟩⟩
  refine ⟨hvo, hisT, hinT, fun j => ?_, fun i => ?_, fun i => ?_⟩
  · by_cases hj : j < T.length
    · simp only [tBit, (hinT j).mpr hj, Bool.true_and, hget_odd j hj]
    · simp only [tBit, Bool.eq_false_iff.mpr (fun h => hj ((hinT j).mp h)), Bool.false_and]
      exact (List.getD_eq_default _ _ (by omega)).symm
  · simp only [ltArity, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hisT]
    exact ⟨fun ⟨t, _, ht, hlt⟩ => by omega, fun hi => ⟨T.length, hTlen_lt, rfl, by omega⟩⟩
  · have hget_v : wBit w (2 * T.length + 1 + i) = v.getD i false := by
      rw [wBit, hw, List.getD_append_right _ _ _ _ (by enc_len), length_delimit,
        Nat.add_sub_cancel_left]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [vBit, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hisT]
    exact ⟨fun ⟨_, _, ⟨rfl, _⟩, hwb⟩ => hget_v ▸ hwb, fun hv =>
      ⟨T.length, hTlen_lt, ⟨rfl, by_contra fun hge => by
        rw [List.getD_eq_default _ _ (by omega)] at hv
        cases hv⟩, hget_v.symm ▸ hv⟩⟩

private theorem exists_delimit_of_validOuter {n : ℕ} (w : BitString n) (hvo : validOuter w = true) :
    ∃ T v : List Bool, List.ofFn w = delimit T ++ v := by
  simp only [validOuter, List.any_eq_true, List.mem_range] at hvo
  obtain ⟨t, _, ht⟩ := hvo
  rw [isTlen_eq_true_iff] at ht
  refine ⟨List.ofFn fun j : Fin t => wBit w (2 * j.val + 1), (List.ofFn w).drop (2 * t + 1), ?_⟩
  simp only [wBit]
  rw [← take_two_mul_add_one_eq_delimit (List.ofFn w) (by rw [List.length_ofFn]; exact ht.1)
    (fun q hq => (ht.2.1 q hq).2) ht.2.2, List.take_append_drop]

private def chunkOff (chunks : List (List Bool)) (u : ℕ) : ℕ :=
  (encList encBits (chunks.take u)).length

@[local simp]
private theorem chunkOff_zero (chunks : List (List Bool)) : chunkOff chunks 0 = 0 := rfl

private theorem chunkOff_succ (chunks : List (List Bool)) {u : ℕ} (hu : u < chunks.length) :
    chunkOff chunks (u + 1) = chunkOff chunks u + (delimit chunks[u]).length := by
  simp only [chunkOff, List.take_add_one, List.getElem?_eq_getElem hu, Option.toList_some,
    encList_append, encList_cons, encList_nil, encBits_apply, List.append_nil, List.length_append]

private theorem chunkOff_le (chunks : List (List Bool)) (u : ℕ) :
    chunkOff chunks u ≤ (encList encBits chunks).length := by
  simp only [chunkOff]
  conv_rhs => rw [← List.take_append_drop u chunks]
  rw [encList_append, List.length_append]
  exact Nat.le_add_right _ _

private theorem chunkOff_strictMono (chunks : List (List Bool)) {u1 u2 : ℕ}
    (h12 : u1 < u2) (h2 : u2 ≤ chunks.length) : chunkOff chunks u1 < chunkOff chunks u2 := by
  induction u2 with
  | zero => omega
  | succ u2 ih =>
    have hstep := chunkOff_succ chunks (by omega : u2 < chunks.length)
    have hpos : 1 ≤ (delimit chunks[u2]).length := by enc_len
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h12) with hlt | rfl
    · have := ih hlt (by omega); omega
    · omega

private theorem dfaState_frame_inner (c : List Bool) {k : ℕ} (hk : k < (delimit c).length) :
    ((delimit c).take k).foldl dfaStep false = decide (k % 2 = 1) := by
  induction c generalizing k with
  | nil =>
    obtain rfl : k = 0 := by
      simp only [delimit_nil, List.length_singleton, Nat.lt_one_iff] at hk; exact hk
    rfl
  | cons b bs ih =>
    have hstep : ([true, b] : List Bool).foldl dfaStep false = false := by simp [dfaStep]
    match k with
    | 0 => rfl
    | 1 => simp [delimit_cons, dfaStep]
    | k + 2 =>
      simp only [delimit_cons, List.length_cons] at hk
      rw [delimit_cons, show true :: b :: delimit bs = [true, b] ++ delimit bs by rfl,
        List.take_append, List.take_of_length_le (by simp),
        show ([true, b] : List Bool).length = 2 by rfl, Nat.add_sub_cancel,
        List.foldl_append, hstep, ih (by omega), show k % 2 = (k + 2) % 2 by omega]

private theorem encList_chunks_take_and_getD (chunks : List (List Bool)) {u j : ℕ}
    (hu : u < chunks.length) (hlo : chunkOff chunks u ≤ j) (hhi : j < chunkOff chunks (u + 1)) :
    let off := j - chunkOff chunks u
    have hoff : off < (delimit chunks[u]).length := by
      have := chunkOff_succ chunks hu
      omega
    (encList encBits chunks).take j =
      encList encBits (chunks.take u) ++ (delimit chunks[u]).take off ∧
    (encList encBits chunks).getD j false = (delimit chunks[u])[off]'hoff := by
  intro off hoff
  have hsplit : encList encBits chunks = encList encBits (chunks.take u) ++
      (delimit chunks[u] ++ encList encBits (chunks.drop (u + 1))) := by
    rw [← List.append_assoc]
    simpa only [encBits_apply] using encList_split_at encBits chunks hu
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hsplit, List.take_append]
    rw [show (encList encBits (chunks.take u)).length = chunkOff chunks u from rfl,
      List.take_of_length_le hlo, List.take_append_of_le_length hoff.le]
  · rw [hsplit, List.getD_append_right _ _ _ _ (by simpa only [chunkOff] using hlo),
      show j - (encList encBits (chunks.take u)).length = off from rfl,
      List.getD_append _ _ _ _ hoff, List.getD_eq_getElem _ _ hoff]

private theorem dfaState_eq_foldl_of_outer {n : ℕ} (w : BitString n) (T v : List Bool)
    (hw : List.ofFn w = delimit T ++ v) {j : ℕ} (hj : j < T.length) :
    dfaState w j = (T.take j).foldl dfaStep false := by
  have ho := validOuter_of_eq w T v hw
  refine Bool.eq_iff_iff.mpr ?_
  rw [foldl_dfaStep_eq_true_iff T j hj.le]
  simp only [dfaState, (ho.hinT j).mpr hj, Bool.true_and, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    ho.htBit, and_assoc]

private theorem exists_chunk_containing (chunks : List (List Bool)) {j : ℕ}
    (hj : j < (encList encBits chunks).length) :
    ∃ u < chunks.length, chunkOff chunks u ≤ j ∧ j < chunkOff chunks (u + 1) := by
  have hge : ∃ u, u ≤ chunks.length ∧ j < chunkOff chunks u :=
    ⟨chunks.length, le_rfl, by simpa only [chunkOff, List.take_length] using hj⟩
  classical
  set u1 := Nat.find hge
  have hu1 : u1 ≤ chunks.length ∧ j < chunkOff chunks u1 := Nat.find_spec hge
  have hu1_pos : 0 < u1 := by
    by_contra h0; have := hu1.2; rw [show u1 = 0 by omega, chunkOff_zero] at this; omega
  refine ⟨u1 - 1, by omega, ?_, by rw [Nat.sub_add_cancel hu1_pos]; exact hu1.2⟩
  by_contra hlt; push Not at hlt
  exact Nat.find_min hge (show u1 - 1 < u1 by omega) ⟨by omega, hlt⟩

private structure ChunkCtx {n : ℕ} (w : BitString n) (chunks : List (List Bool))
    (v : List Bool) : Prop where
  hw : List.ofFn w = delimit (encList encBits chunks) ++ v
  ho : OuterSpec w (encList encBits chunks) v
  hTlen : (encList encBits chunks).length < innerLen n

section ChunkCtxLemmas

variable {n : ℕ} {w : BitString n} {chunks : List (List Bool)} {v : List Bool}

private theorem ChunkCtx.ofEq (w : BitString n) (chunks : List (List Bool))
    (v : List Bool) (hw : List.ofFn w = delimit (encList encBits chunks) ++ v) :
    ChunkCtx w chunks v :=
  ⟨hw, validOuter_of_eq w (encList encBits chunks) v hw, by
    have := congrArg List.length hw; enc_len [List.length_ofFn, innerLen] at this ⊢⟩

private theorem ChunkCtx.dfaState_and_tBit (cc : ChunkCtx w chunks v)
    {u j : ℕ} (hu : u < chunks.length) (hlo : chunkOff chunks u ≤ j)
    (hhi : j < chunkOff chunks (u + 1)) :
    let off := j - chunkOff chunks u
    have hoff : off < (delimit chunks[u]).length := by have := chunkOff_succ chunks hu; omega
    dfaState w j = decide (off % 2 = 1) ∧ tBit w j = (delimit chunks[u])[off]'hoff := by
  intro off hoff
  have hjlt : j < (encList encBits chunks).length := lt_of_lt_of_le hhi (chunkOff_le chunks (u + 1))
  obtain ⟨htk, hTj⟩ := encList_chunks_take_and_getD chunks hu hlo hhi
  exact ⟨by
      rw [dfaState_eq_foldl_of_outer w _ v cc.hw hjlt, htk, List.foldl_append,
        foldl_dfaStep_encList_chunks, dfaState_frame_inner chunks[u] hoff],
    by rw [cc.ho.htBit, hTj]⟩

private theorem ChunkCtx.isTokEnd_iff (cc : ChunkCtx w chunks v) :
    ∀ j, isTokEnd w j = true ↔ ∃ u < chunks.length, j + 1 = chunkOff chunks (u + 1) := by
  intro j; constructor
  · intro hj_end
    simp only [isTokEnd, Bool.and_eq_true, Bool.not_eq_true'] at hj_end
    obtain ⟨u, hu, hlo, hhi⟩ := exists_chunk_containing chunks ((cc.ho.hinT j).mp hj_end.1.1)
    have hstep := chunkOff_succ chunks hu; set off := j - chunkOff chunks u
    have hoff : off < (delimit chunks[u]).length := by omega
    obtain ⟨hdfa, ht⟩ := cc.dfaState_and_tBit hu hlo hhi
    rw [hdfa, ht, getElem_delimit chunks[u] off hoff] at hj_end
    have heven : off % 2 = 0 := by
      have : ¬ (off % 2 = 1) := by simpa using hj_end.1.2
      omega
    by_cases hlt : off < 2 * chunks[u].length
    · simp only [hlt, heven, ↓reduceDIte, ↓reduceIte, Bool.true_eq_false] at hj_end
      exact hj_end.2.elim
    · have : (delimit chunks[u]).length = 2 * chunks[u].length + 1 := length_delimit _
      exact ⟨u, hu, by omega⟩
  · rintro ⟨u, hu, heq⟩
    have hstep := chunkOff_succ chunks hu
    have hlen_f : (delimit chunks[u]).length = 2 * chunks[u].length + 1 := length_delimit _
    have hjlt : j < (encList encBits chunks).length :=
      lt_of_lt_of_le (by omega) (chunkOff_le chunks (u + 1))
    obtain ⟨hdfa, ht⟩ := cc.dfaState_and_tBit (j := j) hu (by omega) (by omega)
    have hoff_eq : j - chunkOff chunks u = 2 * chunks[u].length := by omega
    rw [hoff_eq] at hdfa; rw [getElem_delimit chunks[u] _ (by omega)] at ht
    simp [isTokEnd, (cc.ho.hinT j).mpr hjlt, hdfa, ht, hoff_eq]

private theorem ChunkCtx.isTokStart_iff (cc : ChunkCtx w chunks v) :
    ∀ j, isTokStart w j = true ↔ ∃ u < chunks.length, j = chunkOff chunks u := by
  intro j
  simp only [isTokStart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, cc.ho.hinT,
    cc.isTokEnd_iff]
  constructor
  · rintro ⟨hjlt, hj⟩
    by_cases hj0 : j = 0
    · subst hj0; cases chunks with
      | nil => simp at hjlt
      | cons _ _ => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · rcases hj with rfl | ⟨u, hu, heq⟩
      · exact absurd rfl hj0
      · have hne : u + 1 ≠ chunks.length := fun hlen => by
          have : j = (encList encBits chunks).length := by
            rw [show j = chunkOff chunks (u + 1) by omega, hlen, chunkOff, List.take_length]
          omega
        exact ⟨u + 1, by omega, by omega⟩
  · rintro ⟨u, hu, rfl⟩
    have h1 := chunkOff_succ chunks hu; have h2 := chunkOff_le chunks (u + 1)
    refine ⟨by enc_len at h1 ⊢, ?_⟩
    cases u with
    | zero => exact Or.inl rfl
    | succ u =>
      have : 0 < chunkOff chunks (u + 1) := by
        simpa only [chunkOff_zero] using chunkOff_strictMono chunks (Nat.zero_lt_succ u) hu.le
      exact Or.inr ⟨u, by omega, by omega⟩

private theorem ChunkCtx.tokIdx_chunkOff (cc : ChunkCtx w chunks v) :
    ∀ u ≤ chunks.length, tokIdx w (chunkOff chunks u) = u := by
  intro u hu; induction u with
  | zero => simp [tokIdx]
  | succ u ih =>
    have hstep := chunkOff_succ chunks (by omega : u < chunks.length)
    have hpos : 1 ≤ (delimit chunks[u]).length := by enc_len
    rw [tokIdx, show chunkOff chunks (u + 1) = (chunkOff chunks u + 1) +
        (chunkOff chunks (u + 1) - chunkOff chunks u - 1) by omega,
      List.range_add, List.range_succ, List.append_assoc, List.singleton_append,
      List.countP_append, List.countP_cons, (cc.isTokStart_iff _).mpr ⟨u, by omega, rfl⟩]
    have hrest : ((List.range (chunkOff chunks (u + 1) - chunkOff chunks u - 1)).map
        (chunkOff chunks u + 1 + ·)).countP (isTokStart w) = 0 := by
      rw [List.countP_eq_zero]; intro j hj hst
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hj; rw [List.mem_range] at hd
      obtain ⟨u', hu', heq⟩ := (cc.isTokStart_iff _).mp hst
      rcases lt_trichotomy u' u with hlt | rfl | hgt
      · have := chunkOff_strictMono chunks hlt (by omega); omega
      · omega
      · rcases eq_or_lt_of_le (show u + 1 ≤ u' by omega) with rfl | hlt'
        · omega
        · have := chunkOff_strictMono chunks hlt' hu'.le; omega
    rw [hrest]; simp only [↓reduceIte, Nat.zero_add]; exact congrArg (· + 1) (ih (by omega))

private theorem ChunkCtx.totalToks_eq (cc : ChunkCtx w chunks v) :
    totalToks w = chunks.length := by
  have hTlen : chunkOff chunks chunks.length < innerLen n := by
    simpa only [chunkOff, List.take_length] using cc.hTlen
  rw [totalToks, show innerLen n = chunkOff chunks chunks.length +
      (innerLen n - chunkOff chunks chunks.length) by omega, List.range_add, List.countP_append,
    ← tokIdx, cc.tokIdx_chunkOff chunks.length le_rfl,
    List.countP_eq_zero.mpr fun j hj hst => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hj; obtain ⟨u, hu, heq⟩ := (cc.isTokStart_iff _).mp hst
      have := chunkOff_strictMono chunks hu le_rfl; omega,
    Nat.add_zero]

private theorem ChunkCtx.matchFrame_iff (cc : ChunkCtx w chunks v)
    {u : ℕ} (hu : u < chunks.length) (s : List Bool) :
    matchPatAt w (chunkOff chunks u) (delimit s) = true ↔ chunks[u] = s := by
  set T := encList encBits chunks
  set j := chunkOff chunks u
  have hTeq : T.length = (encList encBits chunks).length := rfl
  have hstart_j : isTokStart w j = true := (cc.isTokStart_iff j).mpr ⟨u, hu, rfl⟩
  have hstep_u : chunkOff chunks (u + 1) = j + (delimit chunks[u]).length := chunkOff_succ chunks hu
  have hTlen : T.length < innerLen n := cc.hTlen
  have hflen : 1 ≤ (delimit s).length := by enc_len
  simp only [matchPatAt, hstart_j, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, cc.ho.hinT,
    List.all_eq_true, List.mem_range, beq_iff_eq, cc.ho.htBit]
  constructor
  · rintro ⟨⟨_, hjlen⟩, hall⟩
    have hdrop : T.drop j = delimit chunks[u] ++ encList encBits (chunks.drop (u + 1)) := by
      rw [show T = encList encBits chunks from rfl, encList_split_at encBits chunks hu,
        List.append_assoc, List.drop_append_of_le_length (by simp [j, chunkOff]),
        show j = (encList encBits (chunks.take u)).length from rfl, List.drop_length,
        List.nil_append, encBits_apply]
    have htake : (T.drop j).take (delimit s).length = delimit s :=
      List.ext_getElem (by simp only [List.length_take, List.length_drop]; omega) fun k hk _ => by
        have hklt : k < (delimit s).length := by simp only [List.length_take] at hk; omega
        rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem T false (by omega),
          ← List.getD_eq_getElem (delimit s) false hklt]
        exact hall k hklt
    exact (delimit_append_inj (by rw [← htake, ← hdrop, List.take_append_drop])).1.symm
  · rintro rfl
    have : chunkOff chunks (u + 1) ≤ T.length := chunkOff_le chunks (u + 1)
    refine ⟨⟨by omega, by omega⟩, fun k hk => ?_⟩
    rw [(encList_chunks_take_and_getD chunks hu (by omega : j ≤ j + k)
      (by omega : j + k < chunkOff chunks (u + 1))).2, List.getD_eq_getElem _ _ hk]
    congr 1
    omega

private theorem isInputAt_eq_and_matchPatAt {n : ℕ} (w : BitString n) (j i : ℕ) :
    isInputAt w j i = (ltArity w i && matchPatAt w j (delimit (encFormulaToken (.input i)))) := by
  have hpat := ofFn_inputPatBit i
  have hplen : (delimit (encFormulaToken (.input i))).length = inputPatLen i := by
    rw [← hpat, List.length_ofFn]
  have hpbit (k : ℕ) (hk : k < inputPatLen i) :
      inputPatBit i k = (delimit (encFormulaToken (.input i))).getD k false := by
    rw [← hpat, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]
  simp only [isInputAt, matchPatAt, hplen]
  rw [show (List.range (inputPatLen i)).all (fun k => tBit w (j + k) == inputPatBit i k) =
      (List.range (inputPatLen i)).all
        (fun k => tBit w (j + k) == (delimit (encFormulaToken (.input i))).getD k false) from
      Bool.eq_iff_iff.mpr (by
        simp only [List.all_eq_true, List.mem_range]
        exact forall_congr' fun k => imp_congr_right fun hk => by rw [hpbit k hk])]
  cases isTokStart w j <;> cases ltArity w i <;> simp

private theorem ChunkCtx.isInputAt_iff (cc : ChunkCtx w chunks v)
    {u : ℕ} (hu : u < chunks.length) (i : ℕ) :
    isInputAt w (chunkOff chunks u) i = true ↔
      i < v.length ∧ chunks[u] = encFormulaToken (.input i) := by
  rw [isInputAt_eq_and_matchPatAt, Bool.and_eq_true, cc.ho.hltAr, cc.matchFrame_iff hu]

private theorem ChunkCtx.chunk_valid_token_iff (cc : ChunkCtx w chunks v)
    {u : ℕ} (hu : u < chunks.length) :
    let j := chunkOff chunks u
    (isLeafAt w j || isNotAt w j || isAndAt w j || isOrAt w j) = true ↔
      ∃ t : FormulaToken, chunks[u] = encFormulaToken t ∧ (∀ i, t = .input i → i < v.length) := by
  have hv_le_n : v.length ≤ n := by
    have := congrArg List.length cc.hw
    rw [List.length_ofFn, List.length_append] at this
    omega
  have hmp (t : FormulaToken) (pat : List Bool) (hp : pat = delimit (encFormulaToken t)) :
      matchPatAt w (chunkOff chunks u) pat = true ↔ chunks[u] = encFormulaToken t :=
    hp ▸ cc.matchFrame_iff hu (encFormulaToken t)
  simp only [isLeafAt, isConst0At, isConst1At, isNotAt, isAndAt, isOrAt, isAnyInputAt,
    Bool.or_eq_true, List.any_eq_true, List.mem_range,
    hmp (.const false) patConst0 pat_eq_frame.1, hmp (.const true) patConst1 pat_eq_frame.2.1,
    hmp .not patNot pat_eq_frame.2.2.1, hmp .and patAnd pat_eq_frame.2.2.2.1,
    hmp .or patOr pat_eq_frame.2.2.2.2, cc.isInputAt_iff hu]
  constructor
  · rintro (((((h | h) | ⟨i, _, hi, h⟩) | h) | h) | h)
    · exact ⟨.const false, h, by simp⟩
    · exact ⟨.const true, h, by simp⟩
    · exact ⟨.input i, h, fun _ he => by cases he; exact hi⟩
    · exact ⟨.not, h, by simp⟩
    · exact ⟨.and, h, by simp⟩
    · exact ⟨.or, h, by simp⟩
  · rintro ⟨t, ht, hvar⟩
    cases t with
    | const b => cases b <;> simp [ht]
    | input i =>
      have hi := hvar i rfl
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by omega, hi, ht⟩)))
    | not | and | or => simp [ht]

end ChunkCtxLemmas

/-! ### Compacted token stream specification and exact syntax validity -/

/-- Bundled Layer 0–2 specification for a validly framed token stream `toks` and assignment `v`. -/
structure CompactedSpec {n : ℕ} (w : BitString n) (toks : List FormulaToken)
    (v : List Bool) : Prop where
  /-- Token count fits strictly below `maxToks n`. -/
  hmlt : toks.length < maxToks n
  /-- Outer framing succeeds. -/
  hvo : validOuter w = true
  /-- Inner framing succeeds. -/
  hvi : validInner w = true
  /-- Every framed token is syntactically valid with in-range variable index. -/
  hallv : allToksValid w = true
  /-- Total compacted token count equals `toks.length`. -/
  htot : totalToks w = toks.length
  /-- Active token indicator matches `u < toks.length`. -/
  hact : ∀ u, tokActive w u = decide (u < toks.length)
  /-- Leaf token indicator matches `tokIsLeaf`. -/
  hlf : ∀ u, tokLeaf w u = (decide (u < toks.length) && tokIsLeaf (toks.getD u (.const false)))
  /-- Leaf value matches constants and assignment lookups `v.getD i false`. -/
  hlv : ∀ u, tokLeafVal w u = (decide (u < toks.length) &&
    match toks.getD u (.const false) with
    | .const true => true
    | .input i => v.getD i false
    | _ => false)
  /-- `.not` token indicator matches `toks[u] == .not`. -/
  hnt : ∀ u, tokNot w u = (decide (u < toks.length) && (toks.getD u (.const false) == .not))
  /-- `.and` token indicator matches `toks[u] == .and`. -/
  had : ∀ u, tokAnd w u = (decide (u < toks.length) && (toks.getD u (.const false) == .and))
  /-- `.or` token indicator matches `toks[u] == .or`. -/
  hor : ∀ u, tokOr w u = (decide (u < toks.length) && (toks.getD u (.const false) == .or))
  /-- Binary gate indicator matches `tokIsBin`. -/
  hbn : ∀ u, tokBin w u = (decide (u < toks.length) && tokIsBin (toks.getD u (.const false)))
  /-- `noNotTok w` holds iff no `.not` token occurs in `toks`. -/
  hnoNot : noNotTok w = true ↔ ∀ t ∈ toks, t ≠ .not

private theorem encList_encFormulaToken_eq_chunks (toks : List FormulaToken) :
    encList encFormulaToken toks = encList encBits (toks.map fun t => encFormulaToken t) := by
  induction toks with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, encList_cons, encBits_apply, ih]

private theorem tokPred_compacted_eq {n : ℕ} (w : BitString n) (toks : List FormulaToken)
    (chunks : List (List Bool)) (hat : ∀ u j, atTok w u j = true ↔ ∃ _ : u < toks.length,
      j = chunkOff chunks u)
    (hco_lt : ∀ u < toks.length, chunkOff chunks u < innerLen n)
    (predAt : ℕ → Bool) (P : FormulaToken → Bool)
    (hpred : ∀ u (hu : u < toks.length), predAt (chunkOff chunks u) = true ↔ P toks[u] = true) :
    ∀ u, ((List.range (innerLen n)).any fun j => atTok w u j && predAt j) =
      (decide (u < toks.length) && P (toks.getD u (.const false))) := fun u => by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, hat, decide_eq_true_eq]
  exact ⟨fun ⟨_, _, ⟨hu, rfl⟩, hp⟩ => ⟨hu, by
      rw [List.getD_eq_getElem _ _ hu]; exact (hpred u hu).mp hp⟩,
    fun ⟨hu, hp⟩ => ⟨chunkOff chunks u, hco_lt u hu, ⟨hu, rfl⟩,
      (hpred u hu).mpr (by rwa [← List.getD_eq_getElem _ _ hu])⟩⟩

private theorem ChunkCtx.matchTok_iff {n : ℕ} {w : BitString n}
    {toks : List FormulaToken} {v : List Bool}
    (cc : ChunkCtx w (toks.map fun t => encFormulaToken t) v)
    {u : ℕ} (hu : u < toks.length) (t : FormulaToken) (pat : List Bool)
    (hp : pat = delimit (encFormulaToken t)) :
    matchPatAt w (chunkOff (toks.map fun t => encFormulaToken t) u) pat = true ↔ toks[u] = t := by
  rw [hp, cc.matchFrame_iff (by simp [hu])]; simp only [List.getElem_map]
  exact ⟨fun h => encFormulaToken.injective h, congrArg encFormulaToken⟩

private theorem ChunkCtx.leaf_preds_at {n : ℕ} {w : BitString n}
    {toks : List FormulaToken} {v : List Bool}
    (cc : ChunkCtx w (toks.map fun t => encFormulaToken t) v)
    (hv_le_n : v.length ≤ n) (hvar : ∀ t ∈ toks, ∀ i, t = .input i → i < v.length)
    {u : ℕ} (hu : u < toks.length) :
    let j := chunkOff (toks.map fun t => encFormulaToken t) u
    (isLeafAt w j = true ↔ tokIsLeaf toks[u] = true) ∧
    (leafValAt w j = true ↔
      (match toks[u] with | .const true => true | .input i => v.getD i false | _ => false) =
        true) := by
  have hin (i : ℕ) :
      isInputAt w (chunkOff (toks.map fun t => encFormulaToken t) u) i = true ↔
        toks[u] = .input i := by
    rw [cc.isInputAt_iff (by simp [hu]) i]; simp only [List.getElem_map]
    exact ⟨fun h => encFormulaToken.injective h.2,
      fun h => ⟨hvar _ (List.getElem_mem hu) i h, congrArg encFormulaToken h⟩⟩
  refine ⟨?_, ?_⟩
  · simp only [isLeafAt, isConst0At, isConst1At, isAnyInputAt, Bool.or_eq_true, List.any_eq_true,
      List.mem_range, cc.matchTok_iff hu (.const false) patConst0 pat_eq_frame.1,
      cc.matchTok_iff hu (.const true) patConst1 pat_eq_frame.2.1, hin]
    cases htu : toks[u]'hu with
    | const b => cases b <;> simp
    | input i =>
      have hi := hvar _ (List.getElem_mem hu) i htu
      simp only [tokIsLeaf, iff_true]; exact Or.inr ⟨i, by omega, rfl⟩
    | not | and | or => simp
  · simp only [leafValAt, isConst1At, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, cc.matchTok_iff hu (.const true) patConst1 pat_eq_frame.2.1, hin,
      cc.ho.hvBit]
    cases htu : toks[u]'hu with
    | const b => cases b <;> simp
    | input i =>
      have hi := hvar _ (List.getElem_mem hu) i htu
      exact ⟨fun h => h.elim (fun h => by cases h) fun ⟨_, _, heq, hv⟩ => by cases heq; exact hv,
        fun hv => Or.inr ⟨i, by omega, rfl, hv⟩⟩
    | not | and | or => simp

private theorem ChunkCtx.noNotTok_iff {n : ℕ} {w : BitString n}
    {toks : List FormulaToken} {v : List Bool}
    (cc : ChunkCtx w (toks.map fun t => encFormulaToken t) v)
    (hco_lt : ∀ u < toks.length, chunkOff (toks.map fun t => encFormulaToken t) u < innerLen n) :
    noNotTok w = true ↔ ∀ t ∈ toks, t ≠ .not := by
  let chunks := toks.map fun t => encFormulaToken t
  simp only [noNotTok, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  refine ⟨fun hall t ht hnot => ?_, fun hall j _ => ?_⟩
  · subst hnot; obtain ⟨u, hu, htu⟩ := List.getElem_of_mem ht
    have h1 := hall (chunkOff chunks u) (hco_lt u hu)
    rw [isNotAt, (cc.matchTok_iff hu .not patNot pat_eq_frame.2.2.1).mpr htu] at h1; cases h1
  · by_cases hst : isTokStart w j = true
    · obtain ⟨u, hu, rfl⟩ := (cc.isTokStart_iff j).mp hst
      have hu' : u < toks.length := by simpa [chunks] using hu
      rw [Bool.eq_false_iff, ne_eq, isNotAt, cc.matchTok_iff hu' .not patNot pat_eq_frame.2.2.1]
      exact hall _ (List.getElem_mem hu')
    · exact Bool.eq_false_iff.mpr fun hnot => by
        simp only [isNotAt, matchPatAt, Bool.and_eq_true] at hnot; exact hst hnot.1.1.1

private theorem compacted_tokens_spec {n : ℕ} (w : BitString n)
    (toks : List FormulaToken) (v : List Bool) (hne : toks ≠ [])
    (hvar : ∀ t ∈ toks, ∀ i, t = .input i → i < v.length)
    (hw : List.ofFn w = delimit (encList encFormulaToken toks) ++ v) :
    CompactedSpec w toks v := by
  let chunks : List (List Bool) := toks.map fun t => encFormulaToken t
  have hT_eq := encList_encFormulaToken_eq_chunks toks
  have hw' : List.ofFn w = delimit (encList encBits chunks) ++ v := by rwa [← hT_eq]
  have cc := ChunkCtx.ofEq w chunks v hw'
  have hlen_n : n = 2 * (encList encBits chunks).length + 1 + v.length := by
    have := congrArg List.length hw'
    simpa only [List.length_ofFn, List.length_append, length_delimit] using this
  have h5 : 5 * toks.length ≤ (encList encBits chunks).length :=
    hT_eq ▸ FormulaValue.five_mul_length_le_encList toks
  have hch_len : chunks.length = toks.length := by simp [chunks]
  have htoks_pos : 0 < toks.length := List.length_pos_of_ne_nil hne
  have hco_lt : ∀ u < toks.length, chunkOff chunks u < innerLen n := fun u hu =>
    lt_of_le_of_lt (chunkOff_le chunks u) cc.hTlen
  have hat (u j : ℕ) : atTok w u j = true ↔ ∃ _ : u < toks.length, j = chunkOff chunks u := by
    simp only [atTok, Bool.and_eq_true, decide_eq_true_eq, cc.isTokStart_iff]
    exact ⟨fun ⟨⟨u', hu', hj⟩, hti⟩ => by
        rw [hj, cc.tokIdx_chunkOff u' hu'.le] at hti
        exact ⟨hti ▸ by omega, hti ▸ hj⟩,
      fun ⟨hu, hj⟩ => ⟨⟨u, by omega, hj⟩, hj ▸ cc.tokIdx_chunkOff u (by omega)⟩⟩
  have hpat_tok (t : FormulaToken) (pat : List Bool) (hp : pat = delimit (encFormulaToken t)) :=
    tokPred_compacted_eq w toks chunks hat hco_lt (fun j => matchPatAt w j pat) (· == t)
      fun u hu => (cc.matchTok_iff hu t pat hp).trans beq_iff_eq.symm
  have hand_eq := hpat_tok .and patAnd pat_eq_frame.2.2.2.1
  have hor_eq := hpat_tok .or patOr pat_eq_frame.2.2.2.2
  refine ⟨by grind, cc.ho.hvo, ?_, ?_, cc.totalToks_eq.trans hch_len,
    fun u => by
      simpa only [tokActive, Bool.and_true] using tokPred_compacted_eq w toks chunks hat hco_lt
        (fun _ => true) (fun _ => true) (fun _ _ => Iff.rfl) u,
    tokPred_compacted_eq w toks chunks hat hco_lt (isLeafAt w) tokIsLeaf fun u hu =>
      (cc.leaf_preds_at (by omega) hvar hu).1,
    tokPred_compacted_eq w toks chunks hat hco_lt (leafValAt w)
      (fun t => match t with | .const true => true | .input i => v.getD i false | _ => false)
      fun u hu => (cc.leaf_preds_at (by omega) hvar hu).2,
    hpat_tok .not patNot pat_eq_frame.2.2.1, hand_eq, hor_eq, fun u => by
      simp only [tokBin, tokAnd, tokOr, isAndAt, isOrAt, hand_eq, hor_eq]
      cases decide (u < toks.length) <;> cases toks.getD u (.const false) <;> simp,
    cc.noNotTok_iff hco_lt⟩
  · simp only [validInner, cc.ho.hvo, Bool.true_and, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, cc.ho.hisT, cc.isTokEnd_iff]
    exact ⟨(encList encBits chunks).length, cc.hTlen, ⟨rfl, by omega⟩, chunks.length - 1, by omega,
      by rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega), chunkOff,
        List.take_length]⟩
  · simp only [allToksValid, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    intro j _
    by_cases hst : isTokStart w j = true
    · obtain ⟨u, hu, rfl⟩ := (cc.isTokStart_iff j).mp hst
      have hch := (cc.chunk_valid_token_iff hu).mpr
        ⟨toks[u]'(by omega), by simp [chunks], hvar _ (List.getElem_mem (by omega))⟩
      simp only [Bool.or_eq_true] at hch
      rcases hch with ((h | h) | h) | h <;> simp [h]
    · simp [Bool.eq_false_iff.mpr hst]

/-- Slice arity-balance sum `balSum w u v` agrees with `listBalSum` on compacted valid streams. -/
theorem balSum_eq_listBalSum {n : ℕ} (w : BitString n) (toks : List FormulaToken)
    (hbin : ∀ u, tokBin w u = (decide (u < toks.length) && tokIsBin (toks.getD u (.const false))))
    (hleaf : ∀ u, tokLeaf w u =
      (decide (u < toks.length) && tokIsLeaf (toks.getD u (.const false))))
    {u v : ℕ} (huv : u ≤ v) (hv : v ≤ toks.length) :
    balSum w u v = listBalSum ((toks.drop u).take (v - u)) := by
  have hfold : ∀ (len : ℕ), u + len ≤ toks.length →
      (List.range len).foldl
        (fun acc d => acc + (tokBin w (u + d)).toNat + (!(tokLeaf w (u + d))).toNat) 0 =
      listBalSum ((toks.drop u).take len) := by
    intro len
    induction len with
    | zero => intro _; simp
    | succ len ih =>
      intro hle
      have hlt : len < (toks.drop u).length := by rw [List.length_drop]; omega
      have hget : (toks.drop u)[len]'hlt = toks.getD (u + len) (.const false) := by
        rw [List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, listBalSum_append,
        listBalSum_cons, listBalSum_nil, add_zero, hget, hbin, hleaf,
        decide_eq_true (by omega : u + len < toks.length), Bool.true_and, Bool.true_and, tokBalWt]
      omega
  exact hfold (v - u) (by omega)

private theorem formula_tokens_input_lt {a : ℕ} (G : Formula Boolean.signature a) :
    ∀ t ∈ G.tokens, ∀ i, t = .input i → i < a := by
  induction G with
  | input j =>
    rintro _ ht _ rfl; simp only [Formula.tokens, List.mem_singleton] at ht; cases ht; exact j.isLt
  | gate op args ih =>
    cases op with
    | const _ => rintro _ ht _ rfl; simp [Formula.tokens] at ht
    | not =>
      rintro _ ht i rfl; simp only [Formula.tokens, List.mem_cons] at ht
      exact ht.elim (fun h => by cases h) fun h => ih 0 _ h i rfl
    | and | or =>
      rintro _ ht i rfl; simp only [Formula.tokens, List.mem_cons, List.mem_append] at ht
      exact ht.elim (fun h => by cases h) fun h => h.elim (ih 0 _ · i rfl) (ih 1 _ · i rfl)

/-- Every encoded `FormulaValueInstance` satisfies `CompactedSpec`. -/
theorem compacted_tokens_of_encFormulaValue {n : ℕ} (w : BitString n)
    (x : FormulaValueInstance) (hx : encFormulaValue x = List.ofFn w) :
    CompactedSpec w x.formula.tokens (List.ofFn x.input) :=
  compacted_tokens_spec w x.formula.tokens (List.ofFn x.input)
    (List.ne_nil_of_length_pos (FormulaValue.formula_tokens_pos x.formula))
    (fun t ht i hi => by rw [List.length_ofFn]; exact formula_tokens_input_lt x.formula t ht i hi)
    (by rw [← hx, encFormulaValue_apply, encFormula_apply])

private theorem validPrefix_iff_balance {n : ℕ} {w : BitString n}
    {toks : List FormulaToken} {v : List Bool} (hc : CompactedSpec w toks v) (hne : toks ≠ []) :
    validPrefix w = true ↔
      listBalSum toks + 1 = toks.length ∧
      ∀ u, 0 < u → u < toks.length → u ≤ listBalSum (toks.take u) := by
  have hpos : 0 < toks.length := List.length_pos_of_ne_nil hne
  have hbal0 (u : ℕ) (hu : u ≤ toks.length) : balSum w 0 u = listBalSum (toks.take u) := by
    simpa only [List.drop_zero, Nat.sub_zero] using
      balSum_eq_listBalSum w toks hc.hbn hc.hlf (Nat.zero_le u) hu
  simp only [validPrefix, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    balDropOne, balGe, List.all_eq_true, hc.htot]
  refine ⟨fun ⟨m', _, ⟨hm, hd1⟩, hpre⟩ => ?_, fun ⟨htot, hpre⟩ => ?_⟩
  · refine ⟨by
        have := hbal0 toks.length le_rfl
        rw [List.take_length] at this; rw [← hm] at hd1; omega,
      fun u hu hult => by
        have h1 := hpre (u - 1) (by omega); have h2 := hbal0 u hult.le
        rw [show u - 1 + 1 = u by omega] at h1; omega⟩
  · refine ⟨toks.length - 1, by have := hc.hmlt; omega, ⟨by omega, ?_⟩, fun u' hu' => ?_⟩
    · have := hbal0 toks.length le_rfl; rw [List.take_length] at this
      rw [Nat.sub_add_cancel hpos, this]; exact htot
    · rw [hbal0 (u' + 1) (by omega)]; exact hpre (u' + 1) (by omega) (by omega)

private theorem exists_of_validSyntax {n : ℕ} (w : BitString n) (hvs : validSyntax w = true) :
    ∃ x : FormulaValueInstance, encFormulaValue x = List.ofFn w := by
  simp only [validSyntax, Bool.and_eq_true] at hvs
  obtain ⟨⟨⟨hvo, hvi⟩, hallv⟩, hvpre⟩ := hvs
  obtain ⟨T, v, hw⟩ := exists_delimit_of_validOuter w hvo
  have ho := validOuter_of_eq w T v hw
  simp only [validInner, hvo, Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, ho.hisT] at hvi
  obtain ⟨t, _, ⟨rfl, htpos⟩, hend_last⟩ := hvi
  simp only [isTokEnd, Bool.and_eq_true, Bool.not_eq_true'] at hend_last
  obtain ⟨chunks, hch_ne, rfl⟩ := exists_chunks_of_dfaEnd T.length T rfl htpos
    ((dfaState_eq_foldl_of_outer w T v hw (by omega)).symm.trans hend_last.1.2)
    ((ho.htBit _).symm.trans hend_last.2)
  have cc := ChunkCtx.ofEq w chunks v hw
  have hdec (u : ℕ) (hu : u < chunks.length) :
      ∃ tok : FormulaToken, chunks[u]'hu = encFormulaToken tok ∧
        (∀ i, tok = .input i → i < v.length) := by
    have hall_u := (List.all_eq_true.mp hallv) (chunkOff chunks u)
      (List.mem_range.mpr (lt_of_le_of_lt (chunkOff_le chunks u) cc.hTlen))
    simp only [(cc.isTokStart_iff _).mpr ⟨u, hu, rfl⟩, Bool.not_true, Bool.false_or] at hall_u
    exact (cc.chunk_valid_token_iff hu).mp hall_u
  classical
  let toks : List FormulaToken :=
    List.ofFn fun u : Fin chunks.length => Classical.choose (hdec u.val u.isLt)
  have htoks_var : ∀ t ∈ toks, ∀ i, t = .input i → i < v.length := fun t ht i hi => by
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ht
    exact (Classical.choose_spec (hdec u (by simpa [toks] using hu))).2 i (by simpa [toks] using hi)
  have hchunks_eq : chunks = toks.map fun t => encFormulaToken t :=
    List.ext_getElem (by simp [toks]) fun u hu _ => by
      simpa only [List.getElem_map, toks, List.getElem_ofFn] using
        (Classical.choose_spec (hdec u hu)).1
  have hw_toks : List.ofFn w = delimit (encList encFormulaToken toks) ++ v := by
    rwa [encList_encFormulaToken_eq_chunks, ← hchunks_eq]
  have htoks_ne : toks ≠ [] := fun h0 =>
    hch_ne (by simpa [toks] using congrArg List.length h0)
  obtain ⟨hbal_tot, hbal_pre⟩ :=
    (validPrefix_iff_balance (compacted_tokens_spec w toks v htoks_ne htoks_var hw_toks)
      htoks_ne).mp hvpre
  obtain ⟨F, hF⟩ := exists_formula_of_balance toks htoks_var hbal_tot hbal_pre
  exact ⟨⟨v.length, F, fun i => v[i.val]'i.isLt⟩, by
    rw [encFormulaValue_apply, encFormula_apply, hF, List.ofFn_getElem, hw_toks]⟩

/-- **Exact syntax validity theorem**: `validSyntax w = true` iff `List.ofFn w` is the encoding
`encFormulaValue x` of some `x : FormulaValueInstance`. -/
theorem validSyntax_eq_true_iff {n : ℕ} (w : BitString n) :
    validSyntax w = true ↔ ∃ x : FormulaValueInstance, encFormulaValue x = List.ofFn w := by
  refine ⟨exists_of_validSyntax w, fun ⟨x, hx⟩ => ?_⟩
  have hc := compacted_tokens_of_encFormulaValue w x hx
  have hvpre := (validPrefix_iff_balance hc
    (List.ne_nil_of_length_pos (FormulaValue.formula_tokens_pos x.formula))).mpr
      (formula_tokens_balance x.formula)
  simp [validSyntax, hc.hvo, hc.hvi, hc.hallv, hvpre]

/-- On any encoded `FormulaValueInstance`, `noNotTok w = true` iff `x.formula.IsMonotone`. -/
theorem noNotTok_eq_true_iff_isMonotone {n : ℕ} (w : BitString n)
    (x : FormulaValueInstance) (hx : encFormulaValue x = List.ofFn w) :
    noNotTok w = true ↔ x.formula.IsMonotone := by
  rw [(compacted_tokens_of_encFormulaValue w x hx).hnoNot]
  induction x.formula with
  | input _ => simp [Formula.tokens, Formula.IsMonotone]
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.tokens, Formula.IsMonotone]
    | not =>
      simp only [Formula.tokens, List.mem_cons, forall_eq_or_imp, ne_eq, not_true_eq_false,
        false_and, Formula.IsMonotone]
    | and | or =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [Formula.tokens, List.mem_cons, List.mem_append, forall_eq_or_imp,
        Formula.IsMonotone, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      exact ⟨fun h => ⟨h0.mp fun t ht => h t (Or.inl ht), h1.mp fun t ht => h t (Or.inr ht)⟩,
        fun ⟨ha, hb⟩ t ht => ht.elim (h0.mpr ha t) (h1.mpr hb t)⟩

end Cslib.Circuits.Boolean.UniformNCFormulaBalance
