/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.FlatDefs
import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.FlatSyntax
import Mathlib.Data.List.GetD

/-!
# Exactness of flat heavy-path evaluation and `evalSpec`

Proves equivalence of Layers 3–8 of the flat Boolean specification (`isEndTok`, `isAnc`,
`isLightChild`, `isHead`, `headDepth`, `isChainHead`, `segBitAt`, `pathLenEq`, `pathBit`,
`matchesNode`, `tag*`, `nodeEvalB`, `evalSpec`) with the combinatorial heavy-path dyadic embedding
`recEmbed` and tree evaluator `evalTreeB` on every validly encoded `FormulaValueInstance`.

## Main results

* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.evalSpec_eq_true_iff`: exact equivalence of
  `evalSpec false` with `encFormulaValue '' FormulaValue`.
* `Cslib.Circuits.Boolean.UniformNCFormulaBalance.evalSpec_monotone_eq_true_iff`: exact
  equivalence of `evalSpec true` with `encFormulaValue '' MonotoneFormulaValue`.
-/

public section

namespace Cslib.Circuits.Boolean.UniformNCFormulaBalance

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-! ### Token tags, binary heavy/light split, and Layer 3 structural equivalences -/

private def instTokTag (x : FormulaValueInstance) (u : ℕ) : TreeTag :=
  match x.formula.tokens.getD u (.const false) with
  | .const false => .const0
  | .const true => .const1
  | .input i => if (List.ofFn x.input).getD i false then .const1 else .const0
  | .not => .not
  | .and => .andLeft
  | .or => .orLeft

private theorem instTokTag_of_head (x : FormulaValueInstance) {u : ℕ}
    (hu : u < x.formula.tokens.length) :
    instTokTag x u =
      match (subformulaAt x.formula u).tokens[0]'(FormulaValue.formula_tokens_pos _) with
      | .const false => .const0
      | .const true => .const1
      | .input i => if (List.ofFn x.input).getD i false then .const1 else .const0
      | .not => .not
      | .and => .andLeft
      | .or => .orLeft := by
  dsimp only [instTokTag]; rw [List.getD_eq_getElem _ _ hu, subformulaAt_head_tok x.formula hu]

private theorem binGate_inj {a : ℕ} {isOr1 isOr2 : Bool}
    {f0 f1 f0' f1' : Formula Boolean.signature a}
    (h : binGate isOr1 f0 f1 = binGate isOr2 f0' f1') : isOr1 = isOr2 ∧ f0 = f0' ∧ f1 = f1' := by
  cases isOr1 <;> cases isOr2 <;> simp only [binGate, Formula.and, Formula.or] at h
  · have ⟨_, hargs⟩ := Formula.gate.inj h
    have hargs' : ![f0, f1] = ![f0', f1'] := eq_of_heq hargs
    exact ⟨rfl, congrFun hargs' 0, congrFun hargs' 1⟩
  · cases h
  · cases h
  · have ⟨_, hargs⟩ := Formula.gate.inj h
    have hargs' : ![f0, f1] = ![f0', f1'] := eq_of_heq hargs
    exact ⟨rfl, congrFun hargs' 0, congrFun hargs' 1⟩

private theorem bool_eq_ite_of_iff {b c : Bool} {P : Prop} [Decidable P]
    (h : b = true ↔ P ∧ c = true) : b = if P then c else false := by
  split_ifs with hP
  · exact Bool.eq_iff_iff.mpr (by simpa only [hP, true_and] using h)
  · exact Bool.eq_false_iff.mpr fun hb => hP (h.mp hb).1

private def bHeavyOff {a : ℕ} (F : Formula Boolean.signature a) (u : ℕ)
    (f0 f1 : Formula Boolean.signature a) : ℕ :=
  if f1.tokens.length ≤ f0.tokens.length then u + 1 else endTok F (u + 1)

private def bLightOff {a : ℕ} (F : Formula Boolean.signature a) (u : ℕ)
    (f0 f1 : Formula Boolean.signature a) : ℕ :=
  if f1.tokens.length ≤ f0.tokens.length then endTok F (u + 1) else u + 1

private def bHeavyF {a : ℕ} (f0 f1 : Formula Boolean.signature a) :
    Formula Boolean.signature a :=
  if f1.tokens.length ≤ f0.tokens.length then f0 else f1

private def bLightF {a : ℕ} (f0 f1 : Formula Boolean.signature a) :
    Formula Boolean.signature a :=
  if f1.tokens.length ≤ f0.tokens.length then f1 else f0

private structure BinSplit {a : ℕ} (F : Formula Boolean.signature a) (u : ℕ)
    (f0 f1 : Formula Boolean.signature a) : Prop where
  uH_lt : bHeavyOff F u f0 f1 < F.tokens.length
  uL_lt : bLightOff F u f0 f1 < F.tokens.length
  subH : subformulaAt F (bHeavyOff F u f0 f1) = bHeavyF f0 f1
  subL : subformulaAt F (bLightOff F u f0 f1) = bLightF f0 f1
  uH_in : u < bHeavyOff F u f0 f1 ∧ bHeavyOff F u f0 f1 < endTok F u
  uL_in : u < bLightOff F u f0 f1 ∧ bLightOff F u f0 f1 < endTok F u
  len_eq : (subformulaAt F u).tokens.length =
    1 + (bHeavyF f0 f1).tokens.length + (bLightF f0 f1).tokens.length
  light_half : 2 * (bLightF f0 f1).tokens.length < (subformulaAt F u).tokens.length
  part : ∀ v, u < v → v < endTok F u →
    (bHeavyOff F u f0 f1 ≤ v ∧ v < endTok F (bHeavyOff F u f0 f1)) ∨
    (bLightOff F u f0 f1 ≤ v ∧ v < endTok F (bLightOff F u f0 f1))

private theorem binSplit_of_sub {a : ℕ} (F : Formula Boolean.signature a) {u : ℕ}
    (hu : u < F.tokens.length) {isOr : Bool} {f0 f1 : Formula Boolean.signature a}
    (hs : subformulaAt F u = binGate isOr f0 f1) : BinSplit F u f0 f1 := by
  obtain ⟨hl_lt, hr_lt, hsubL, hendL, hsubR, hendR, hend_u⟩ := subformulaAt_bin_children F hu hs
  have hpos0 := FormulaValue.formula_tokens_pos f0
  have hpos1 := FormulaValue.formula_tokens_pos f1
  have hlen : (subformulaAt F u).tokens.length = 1 + f0.tokens.length + f1.tokens.length := by
    rw [hs, tokens_binGate]; simp only [List.length_cons, List.length_append]; omega
  by_cases hle : f1.tokens.length ≤ f0.tokens.length <;>
    refine ⟨by simp [bHeavyOff, hle, hendL, hl_lt, hr_lt],
      by simp [bLightOff, hle, hendL, hl_lt, hr_lt],
      by simp [bHeavyOff, bHeavyF, hle, hendL, hsubL, hsubR],
      by simp [bLightOff, bLightF, hle, hendL, hsubL, hsubR],
      by simp [bHeavyOff, hle, hendL, hend_u]; omega,
      by simp [bLightOff, hle, hendL, hend_u]; omega,
      by simp [bHeavyF, bLightF, hle, hlen, add_right_comm],
      by simp [bLightF, hle, hlen]; omega, fun v hv1 hv2 => ?_⟩ <;>
    (simp only [bHeavyOff, bLightOff, hle, ↓reduceIte]
     by_cases h : v < endTok F (u + 1)
     · first | exact Or.inl ⟨by omega, h⟩ | exact Or.inr ⟨by omega, h⟩
     · first | exact Or.inr ⟨by omega, by rw [hendL, hendR]; exact hv2⟩
             | exact Or.inl ⟨by omega, by rw [hendL, hendR]; exact hv2⟩)

private structure Ctx {n : ℕ} (w : BitString n) (x : FormulaValueInstance) : Prop where
  spec : CompactedSpec w x.formula.tokens (List.ofFn x.input)

section CtxLemmas

variable {n : ℕ} {w : BitString n} {x : FormulaValueInstance}

private theorem Ctx.ofEnc (w : BitString n) (x : FormulaValueInstance)
    (hx : encFormulaValue x = List.ofFn w) : Ctx w x :=
  ⟨compacted_tokens_of_encFormulaValue w x hx⟩

private theorem Ctx.balSum_eq (c : Ctx w x) {u e : ℕ}
    (hue : u ≤ e) (he : e ≤ x.formula.tokens.length) :
    balSum w u e = listBalSum ((x.formula.tokens.drop u).take (e - u)) :=
  balSum_eq_listBalSum w x.formula.tokens c.spec.hbn c.spec.hlf hue he

private theorem Ctx.balGe_range_iff (c : Ctx w x) {u e : ℕ} (he : e ≤ x.formula.tokens.length) :
    ((List.range (e - u - 1)).all fun d => balGe w u (u + 1 + d)) = true ↔
      ∀ k, u < k → k < e → k - u ≤ listBalSum ((x.formula.tokens.drop u).take (k - u)) := by
  simp only [List.all_eq_true, List.mem_range, balGe, decide_eq_true_eq]
  refine ⟨fun h k huk hke => ?_, fun h d hd => ?_⟩
  · have h1 := h (k - u - 1) (by omega)
    rwa [show u + 1 + (k - u - 1) = k by omega, c.balSum_eq (by omega) (by omega)] at h1
  · rw [c.balSum_eq (by omega) (by omega)]; exact h (u + 1 + d) (by omega) (by omega)

private theorem Ctx.isEndTok_iff (c : Ctx w x) (u e : ℕ) :
    isEndTok w u e = true ↔ u < x.formula.tokens.length ∧ e = endTok x.formula u := by
  simp only [isEndTok, c.spec.hact, Bool.and_eq_true, decide_eq_true_eq, balDropOne]
  constructor
  · rintro ⟨⟨⟨hu, hue, _⟩, hdrop⟩, hpre⟩
    have he_le_m : e ≤ x.formula.tokens.length := by
      by_contra hgt; push Not at hgt
      have h1 := endTok_le_length x.formula hu; have h2 := lt_endTok_self x.formula u
      have h3 := (List.all_eq_true.mp hpre) (endTok x.formula u - u - 1)
        (List.mem_range.mpr (by omega))
      simp only [balGe, decide_eq_true_eq] at h3
      rw [show u + 1 + (endTok x.formula u - u - 1) = endTok x.formula u by omega,
        c.balSum_eq (by omega) h1, slice_eq_subformulaAt_tokens x.formula hu] at h3
      have := (formula_tokens_balance (subformulaAt x.formula u)).1; grind
    exact ⟨hu, (UniformNCFormulaBalance.isEndTok_iff x.formula hu).mpr
      ⟨by rwa [← c.balSum_eq hue.le he_le_m], (c.balGe_range_iff he_le_m).mp hpre⟩⟩
  · rintro ⟨hu, rfl⟩
    have hpos_e := lt_endTok_self x.formula u; have hle_m := endTok_le_length x.formula hu
    have hsp := (UniformNCFormulaBalance.isEndTok_iff x.formula hu).mp rfl
    have hmlt := c.spec.hmlt
    exact ⟨⟨⟨hu, hpos_e, by omega⟩, by rw [c.balSum_eq hpos_e.le hle_m]; exact hsp.1⟩,
      (c.balGe_range_iff hle_m).mpr hsp.2⟩

private theorem Ctx.isAnc_iff (c : Ctx w x) (u v' : ℕ) :
    isAnc w u v' = true ↔
      u < x.formula.tokens.length ∧ v' < x.formula.tokens.length ∧
        u ≤ v' ∧ v' < endTok x.formula u := by
  simp only [isAnc, c.spec.hact, Bool.and_eq_true, decide_eq_true_eq]
  have hmlt := c.spec.hmlt
  refine ⟨fun ⟨⟨⟨hu, hv'⟩, huv, _⟩, hall⟩ => ⟨hu, hv', huv, (lt_endTok_iff x.formula hu).mpr
      fun k h1 h2 => (c.balGe_range_iff (u := u) (e := v' + 1) (by omega)).mp
        (by rwa [show v' + 1 - u - 1 = v' - u by omega]) k h1 (by omega)⟩,
    fun ⟨hu, hv', huv, hlt⟩ => ⟨⟨⟨hu, hv'⟩, huv, by omega⟩, by
      have hge := (c.balGe_range_iff (u := u) (e := v' + 1) (by omega)).mpr fun k h1 h2 =>
        (lt_endTok_iff x.formula hu).mp hlt k h1 (by omega)
      rwa [show v' + 1 - u - 1 = v' - u by omega] at hge⟩⟩

private theorem Ctx.isAnc_self (c : Ctx w x) {u : ℕ} (hu : u < x.formula.tokens.length) :
    isAnc w u u = true :=
  (c.isAnc_iff u u).mpr ⟨hu, hu, le_rfl, lt_endTok_self x.formula u⟩

private theorem Ctx.rEq_iff (c : Ctx w x) (u r : ℕ) :
    rEq w u r = true ↔
      u < x.formula.tokens.length ∧ r = Nat.log 2 (subformulaAt x.formula u).tokens.length := by
  simp only [rEq, List.any_eq_true, List.mem_range, Bool.and_eq_true, c.isEndTok_iff,
    decide_eq_true_eq]
  have hmlt := c.spec.hmlt
  exact ⟨fun ⟨_, _, ⟨hu, h⟩, hr⟩ => ⟨hu, by
        subst h; dsimp only [endTok] at hr; rw [Nat.add_sub_cancel_left] at hr; exact hr.symm⟩,
    fun ⟨hu, hr⟩ => ⟨endTok x.formula u, by have := endTok_le_length x.formula hu; omega,
      ⟨hu, rfl⟩, by dsimp only [endTok]; rw [Nat.add_sub_cancel_left]; exact hr.symm⟩⟩

private theorem Ctx.tokBin_iff (c : Ctx w x) (u : ℕ) :
    tokBin w u = true ↔
      ∃ (_ : u < x.formula.tokens.length) (isOr : Bool)
        (f0 f1 : Formula Boolean.signature x.arity),
        subformulaAt x.formula u = binGate isOr f0 f1 := by
  rw [c.spec.hbn, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, htb⟩
    rw [List.getD_eq_getElem _ _ hu, subformulaAt_head_tok x.formula hu] at htb
    cases hs : subformulaAt x.formula u with
    | input _ => rw [hs] at htb; simp [Formula.tokens] at htb
    | gate op args =>
      cases op with
      | const _ | not => rw [hs] at htb; simp [Formula.tokens] at htb
      | and => exact ⟨hu, false, args 0, args 1, Formula.gate_and_eq args⟩
      | or => exact ⟨hu, true, args 0, args 1, Formula.gate_or_eq args⟩
  · rintro ⟨hu, isOr, f0, f1, hs⟩
    refine ⟨hu, ?_⟩
    rw [List.getD_eq_getElem _ _ hu, subformulaAt_head_tok x.formula hu, hs]; cases isOr <;> rfl

private theorem Ctx.leftHeavier_iff (c : Ctx w x) {u : ℕ} (hu : u < x.formula.tokens.length)
    {isOr : Bool} {f0 f1 : Formula Boolean.signature x.arity}
    (hs : subformulaAt x.formula u = binGate isOr f0 f1) :
    leftHeavier w u = true ↔ f1.tokens.length ≤ f0.tokens.length := by
  obtain ⟨hl_lt, _, _, hendL, _, _, hend_u⟩ := subformulaAt_bin_children x.formula hu hs
  have hpos1 := FormulaValue.formula_tokens_pos f1; have hmlt := c.spec.hmlt
  have hle_e1 := endTok_le_length x.formula hl_lt; have hle_e2 := endTok_le_length x.formula hu
  have hbin_u : tokBin w u = true := (c.tokBin_iff u).mpr ⟨hu, isOr, f0, f1, hs⟩
  simp only [leftHeavier, hbin_u, Bool.true_and, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, c.isEndTok_iff, decide_eq_true_eq]
  exact ⟨fun ⟨_, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, hle⟩ => by omega,
    fun hle => ⟨endTok x.formula (u + 1), by omega, ⟨hl_lt, rfl⟩, endTok x.formula u, by omega,
      ⟨hu, rfl⟩, by omega, by omega⟩⟩

private theorem Ctx.isLightChild_iff (c : Ctx w x) (u ch : ℕ) :
    isLightChild w u ch = true ↔
      ∃ (_ : u < x.formula.tokens.length) (isOr : Bool)
        (f0 f1 : Formula Boolean.signature x.arity),
        subformulaAt x.formula u = binGate isOr f0 f1 ∧ ch = bLightOff x.formula u f0 f1 := by
  have hmlt := c.spec.hmlt
  simp only [isLightChild, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, c.isEndTok_iff]
  constructor
  · rintro ⟨⟨hbin_u, _, _⟩, ⟨hlh, _, rfl⟩ | ⟨hnlh, rfl⟩⟩
    · obtain ⟨hu, isOr, f0, f1, hs⟩ := (c.tokBin_iff u).mp hbin_u
      exact ⟨hu, isOr, f0, f1, hs, by simp [bLightOff, (c.leftHeavier_iff hu hs).mp hlh]⟩
    · obtain ⟨hu, isOr, f0, f1, hs⟩ := (c.tokBin_iff u).mp hbin_u
      have hgt : ¬ (f1.tokens.length ≤ f0.tokens.length) := fun hle => by
        rw [(c.leftHeavier_iff hu hs).mpr hle] at hnlh; cases hnlh
      exact ⟨hu, isOr, f0, f1, hs, by simp [bLightOff, hgt]⟩
  · rintro ⟨hu, isOr, f0, f1, hs, rfl⟩
    have bs := binSplit_of_sub x.formula hu hs
    have hbin_u : tokBin w u = true := (c.tokBin_iff u).mpr ⟨hu, isOr, f0, f1, hs⟩
    have hL := bs.uL_in; have hLm := bs.uL_lt
    by_cases hle : f1.tokens.length ≤ f0.tokens.length
    · have hl_lt := (subformulaAt_bin_children x.formula hu hs).1
      simp only [bLightOff, hle, ↓reduceIte] at hL hLm ⊢
      exact ⟨⟨hbin_u, by omega, by omega⟩,
        Or.inl ⟨(c.leftHeavier_iff hu hs).mpr hle, hl_lt, trivial⟩⟩
    · simp only [bLightOff, hle, ↓reduceIte] at hL hLm ⊢
      exact ⟨⟨hbin_u, by omega, by omega⟩,
        Or.inr ⟨Bool.eq_false_iff.mpr fun h => hle ((c.leftHeavier_iff hu hs).mp h), trivial⟩⟩

private theorem Ctx.lightChild_anc_le (c : Ctx w x) {u ch a : ℕ}
    (hlc : isLightChild w u ch = true) (hanc : isAnc w a ch = true) (hac : a < ch) : a ≤ u := by
  obtain ⟨hu, _, f0, f1, hs, rfl⟩ := (c.isLightChild_iff u ch).mp hlc
  have hl_lt := (subformulaAt_bin_children x.formula hu hs).1
  obtain ⟨_, _, _, hc_lt_end⟩ := (c.isAnc_iff a _).mp hanc
  by_contra hgt; push Not at hgt
  by_cases hle : f1.tokens.length ≤ f0.tokens.length
  · simp only [bLightOff, hle, ↓reduceIte] at hac hc_lt_end
    have := subformulaAt_laminar x.formula hl_lt (by omega) hac; omega
  · simp only [bLightOff, hle, ↓reduceIte] at hac; omega

private theorem Ctx.lightChild_strict_anc (c : Ctx w x) {u ch a : ℕ}
    (hlc : isLightChild w u ch = true) :
    (a < ch ∧ isAnc w a ch = true) ↔ (a ≤ u ∧ isAnc w a u = true) := by
  obtain ⟨hu, _, f0, f1, hs, rfl⟩ := (c.isLightChild_iff u ch).mp hlc
  have bs := binSplit_of_sub x.formula hu hs
  constructor
  · rintro ⟨hac, hanc⟩
    have hau := c.lightChild_anc_le hlc hanc hac
    obtain ⟨ha_lt, _, _, hc_lt_a⟩ := (c.isAnc_iff a _).mp hanc
    exact ⟨hau, (c.isAnc_iff a u).mpr ⟨ha_lt, hu, hau, by have := bs.uL_in; omega⟩⟩
  · rintro ⟨hau, hanc⟩
    obtain ⟨ha_lt, _, _, hu_lt_a⟩ := (c.isAnc_iff a u).mp hanc
    have hlam := subformulaAt_laminar x.formula ha_lt hau hu_lt_a
    have := bs.uL_in; have := bs.uL_lt
    exact ⟨by omega, (c.isAnc_iff a _).mpr ⟨ha_lt, by omega, by omega, by omega⟩⟩

private theorem Ctx.lightChild_head (c : Ctx w x) {y h' : ℕ}
    (hlc : isLightChild w y h' = true) :
    y < h' ∧ h' < x.formula.tokens.length ∧ isHead w h' = true := by
  obtain ⟨hy_m, _, f0, f1, hs', rfl⟩ := (c.isLightChild_iff y h').mp hlc
  have bs := binSplit_of_sub x.formula hy_m hs'
  refine ⟨bs.uL_in.1, bs.uL_lt, ?_⟩
  simp only [isHead, c.spec.hact, decide_eq_true bs.uL_lt, Bool.true_and, Bool.or_eq_true,
    List.any_eq_true, List.mem_range]
  exact Or.inr ⟨y, bs.uL_in.1, hlc⟩

private theorem Ctx.noSeg_of_noHead (c : Ctx w x) {u₀ v : ℕ}
    (hno_h : ∀ h', u₀ < h' → h' ≤ v → headAnc w h' v = false) :
    ∀ y, u₀ ≤ y → y < v → inPathSeg w v y = false := fun y hy1 hy2 => by
  rw [Bool.eq_false_iff, ne_eq]; intro hin
  simp only [inPathSeg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at hin
  rcases hin.2 with rfl | ⟨_, h', _, hlc', hanc'⟩
  · omega
  · have ⟨hy_lt_h', _, hhead_h'⟩ := c.lightChild_head hlc'
    have h'_le := ((c.isAnc_iff h' v).mp hanc').2.2.1
    have hha' : headAnc w h' v = true := by simp [headAnc, hhead_h', hanc']
    rw [hno_h h' (by omega) h'_le] at hha'; cases hha'

private theorem Ctx.qEq_of_bin (c : Ctx w x) {u : ℕ} (hu : u < x.formula.tokens.length)
    {isOr : Bool} {f0 f1 : Formula Boolean.signature x.arity}
    (hs : subformulaAt x.formula u = binGate isOr f0 f1) (q : ℕ) :
    qEq w u q = true ↔ q = Nat.log 2 (bLightF f0 f1).tokens.length := by
  have bs := binSplit_of_sub x.formula hu hs; have hmlt := c.spec.hmlt
  have hbin : tokBin w u = true := (c.tokBin_iff u).mpr ⟨hu, isOr, f0, f1, hs⟩
  simp only [qEq, c.spec.hact, decide_eq_true hu, hbin, Bool.not_true, Bool.false_and,
    Bool.false_or, Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    c.isLightChild_iff, c.rEq_iff]
  constructor
  · rintro ⟨_, _, ⟨_, _, f0', f1', hs', rfl⟩, _, rfl⟩
    obtain ⟨_, rfl, rfl⟩ := binGate_inj (hs.symm.trans hs')
    rw [bs.subL]
  · rintro rfl
    exact ⟨_, lt_trans bs.uL_lt hmlt, ⟨hu, isOr, f0, f1, hs, rfl⟩, bs.uL_lt, by rw [bs.subL]⟩

private theorem Ctx.qEq_of_nonBin (c : Ctx w x) {u : ℕ} (hu : u < x.formula.tokens.length)
    (hnb : tokBin w u = false) (q : ℕ) : qEq w u q = true ↔ q = 0 := by
  simp [qEq, c.spec.hact, hu, hnb]

private theorem Ctx.not_head_heavy (c : Ctx w x) {u hChild : ℕ} (hu : u < x.formula.tokens.length)
    (hcase : (∃ f0 : Formula Boolean.signature x.arity,
        subformulaAt x.formula u = f0.not ∧ hChild = u + 1) ∨
      (∃ (isOr : Bool) (f0 f1 : Formula Boolean.signature x.arity),
        subformulaAt x.formula u = binGate isOr f0 f1 ∧ hChild = bHeavyOff x.formula u f0 f1)) :
    isHead w hChild = false := by
  rw [Bool.eq_false_iff, ne_eq]; intro hh
  simp only [isHead, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at hh
  have hpos_hc : u < hChild ∧ hChild < endTok x.formula u := by
    rcases hcase with ⟨f0, hs, rfl⟩ | ⟨_, f0, f1, hs, rfl⟩
    · obtain ⟨_, _, hend1⟩ := subformulaAt_not_child x.formula hu hs
      have := lt_endTok_self x.formula (u + 1); omega
    · exact (binSplit_of_sub x.formula hu hs).uH_in
  rcases hh.2 with h0 | ⟨u', _, hlc'⟩
  · omega
  · obtain ⟨hu', isOr', f0', f1', hs', hc_eq⟩ := (c.isLightChild_iff u' hChild).mp hlc'
    have hanc_u : isAnc w u hChild = true := (c.isAnc_iff u hChild).mpr
      ⟨hu, lt_of_lt_of_le hpos_hc.2 (endTok_le_length x.formula hu), hpos_hc.1.le, hpos_hc.2⟩
    rcases eq_or_lt_of_le (c.lightChild_anc_le hlc' hanc_u hpos_hc.1) with rfl | hlt_uu'
    · rcases hcase with ⟨f0, hs, _⟩ | ⟨isOr, f0, f1, hs, hEq⟩
      · have hne := hs.symm.trans hs'; cases isOr' <;> cases hne
      · obtain ⟨_, rfl, rfl⟩ := binGate_inj (hs.symm.trans hs')
        have := lt_endTok_self x.formula (u + 1)
        rw [hEq] at hc_eq
        simp only [bHeavyOff, bLightOff] at hc_eq
        split_ifs at hc_eq <;> omega
    · rcases hcase with ⟨_, _, rfl⟩ | ⟨_, f0, f1, hs, hEq⟩
      · omega
      · have hl_lt := (subformulaAt_bin_children x.formula hu hs).1
        by_cases hle : f1.tokens.length ≤ f0.tokens.length
        · simp only [bHeavyOff, hle, ↓reduceIte] at hEq; omega
        · simp only [bHeavyOff, hle, ↓reduceIte] at hEq
          have hlam := subformulaAt_laminar x.formula hl_lt (by omega : u + 1 ≤ u') (by omega)
          have hanc_u' := ((c.lightChild_strict_anc hlc').mpr ⟨le_rfl, c.isAnc_self hu'⟩).2
          have := ((c.isAnc_iff u' hChild).mp hanc_u').2.2.2; omega

private theorem Ctx.headDepth_of_lightChild (c : Ctx w x) {hp u_p h : ℕ}
    (hhp_lt_h : hp < h) (hhp_le_up : hp ≤ u_p) (hlc_p : isLightChild w u_p h = true)
    (hhp_head : isHead w hp = true) (hhp_isAnc : isAnc w hp u_p = true)
    (hno_mid : ∀ a, hp < a → a ≤ u_p → headAnc w a u_p = false) :
    headDepth w h = headDepth w hp + 1 := by
  have htail0 : ((List.range (h - hp - 1)).map (hp + 1 + ·)).countP (fun h0 => headAnc w h0 h) =
      0 := List.countP_eq_zero.mpr fun a ha hha => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    have hha' := (Bool.and_eq_true _ _).mp hha
    have h1 := (c.lightChild_strict_anc hlc_p).mp ⟨by rw [List.mem_range] at hd; omega, hha'.2⟩
    exact Bool.false_ne_true ((hno_mid _ (by omega) h1.1).symm.trans
      (by simp [headAnc, hha'.1, h1.2]))
  have hpref_eq : (List.range hp).countP (fun h0 => headAnc w h0 h) =
      (List.range hp).countP (fun h0 => headAnc w h0 hp) := List.countP_congr fun a ha => by
    have ha_lt : a < hp := List.mem_range.mp ha
    simp only [headAnc, Bool.and_eq_true]
    refine and_congr_right fun _ => ⟨fun hah => ?_, fun hahp => ?_⟩
    · obtain ⟨ha_m, _, _, hup_lt⟩ :=
        (c.isAnc_iff a u_p).mp ((c.lightChild_strict_anc hlc_p).mp ⟨by omega, hah⟩).2
      obtain ⟨hhp_m, _, _, _⟩ := (c.isAnc_iff hp u_p).mp hhp_isAnc
      exact (c.isAnc_iff a hp).mpr ⟨ha_m, hhp_m, ha_lt.le, by omega⟩
    · obtain ⟨ha_m, _, _, hhp_lt_a⟩ := (c.isAnc_iff a hp).mp hahp
      have hlam1 := subformulaAt_laminar x.formula ha_m ha_lt.le hhp_lt_a
      obtain ⟨_, hu_p_m, _, hup_lt_hp⟩ := (c.isAnc_iff hp u_p).mp hhp_isAnc
      exact ((c.lightChild_strict_anc hlc_p).mpr
        ⟨by omega, (c.isAnc_iff a u_p).mpr ⟨ha_m, hu_p_m, by omega, by omega⟩⟩).2
  rw [headDepth]
  conv_lhs =>
    arg 2
    rw [show h = (hp + 1) + (h - hp - 1) by omega, List.range_add, List.range_succ,
      List.append_assoc, List.singleton_append]
  rw [List.countP_append, List.countP_cons, hpref_eq, htail0,
    show headAnc w hp h = true by
      simp [headAnc, hhp_head, ((c.lightChild_strict_anc hlc_p).mpr ⟨hhp_le_up, hhp_isAnc⟩).2]]
  simp [headDepth]

private theorem Ctx.headDepth_add_log_le (c : Ctx w x) :
    ∀ h < x.formula.tokens.length, isHead w h = true →
      headDepth w h + Nat.log 2 (subformulaAt x.formula h).tokens.length ≤
        Nat.log 2 x.formula.tokens.length := by
  intro h; induction h using Nat.strong_induction_on with
  | ind h ihh =>
    intro hh_lt hh_head
    by_cases h0 : h = 0
    · subst h0; simp [headDepth]
    · simp only [isHead, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, h0, false_or,
        List.any_eq_true, List.mem_range] at hh_head
      obtain ⟨u_p, hu_p_lt, hlc_p⟩ := hh_head.2
      have hpos_m := FormulaValue.formula_tokens_pos x.formula
      set S := Finset.filter (fun a => headAnc w a u_p = true) (Finset.range (u_p + 1))
      have hfin : S.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp [headAnc, isHead, c.spec.hact, hpos_m,
          (c.isAnc_iff 0 u_p).mpr ⟨hpos_m, by omega, Nat.zero_le _, by simp [endTok]; omega⟩]⟩⟩
      set hp := S.max' hfin
      have hhp_mem : hp ∈ S := Finset.max'_mem S hfin
      have hhp_lt : hp < u_p + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hhp_mem).1
      have hhp_anc := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hhp_mem).2
      have hno_mid : ∀ a, hp < a → a ≤ u_p → headAnc w a u_p = false := fun a ha1 ha2 =>
        Bool.eq_false_iff.mpr fun hha => by
          have : a ≤ hp := Finset.le_max' S a (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hha⟩)
          omega
      have hcount_eq := c.headDepth_of_lightChild (by omega) (by omega) hlc_p hhp_anc.1 hhp_anc.2
        hno_mid
      have hsz_drop : 2 * (subformulaAt x.formula h).tokens.length <
          (subformulaAt x.formula hp).tokens.length := by
        obtain ⟨hu_p_m, _, f0, f1, hs, hc_eq⟩ := (c.isLightChild_iff u_p h).mp hlc_p
        have bs := binSplit_of_sub x.formula hu_p_m hs
        have h2_u : 2 * (subformulaAt x.formula h).tokens.length <
            (subformulaAt x.formula u_p).tokens.length := by
          rw [hc_eq, bs.subL]; exact bs.light_half
        obtain ⟨hhp_m, _, hhp_le_up, hup_lt_hp⟩ := (c.isAnc_iff hp u_p).mp hhp_anc.2
        have hlam := subformulaAt_laminar x.formula hhp_m hhp_le_up hup_lt_hp; grind
      have hlog_drop : Nat.log 2 (subformulaAt x.formula h).tokens.length <
          Nat.log 2 (subformulaAt x.formula hp).tokens.length := Nat.lt_of_succ_le
        ((Nat.log_mul_base (by decide) (FormulaValue.formula_tokens_pos _).ne').symm.trans_le
          (Nat.log_mono_right (by omega)))
      have := ihh hp (by omega) (by omega) hhp_anc.1; omega

/-! ### Layers 4–5: Structured heavy-chain invariants and flat-path equivalence -/

private def FlatPathEq (w : BitString n) (u : ℕ) (p : List Bool) : Prop :=
  (∀ d, pathLenEq w u d = true ↔ d = p.length) ∧
  (∀ t, (ht : t < p.length) → pathBit w u t = p[t]'ht)

private def BpBitsAt (w : BitString n) (u₀ u : ℕ) (basePath : List Bool) : Prop :=
  (∀ y < u₀, inPathSeg w u y = true → ∀ t ≥ basePath.length, segBitAt w y t = false) ∧
  (∀ t, (ht : t < basePath.length) →
    ((List.range u₀).any fun y => inPathSeg w u y && segBitAt w y t) = basePath[t]'ht)

private theorem BpBitsAt.any_prefix_false {u₀ u t : ℕ} {basePath : List Bool}
    (hbp : BpBitsAt w u₀ u basePath) (hge : basePath.length ≤ t) :
    (List.range u₀).any (fun y => inPathSeg w u y && segBitAt w y t) = false := by
  rw [List.any_eq_false]; intro y hy
  by_cases hin : inPathSeg w u y = true
  · simp [hbp.1 y (List.mem_range.mp hy) hin t hge]
  · simp [Bool.eq_false_iff.mpr hin]

private structure Ctx.HeadInv (c : Ctx w x) (u₀ : ℕ) (basePath : List Bool) : Prop where
  hu₀ : u₀ < x.formula.tokens.length
  hhead₀ : isHead w u₀ = true
  hbp_len : basePath.length =
    Nat.log 2 x.formula.tokens.length -
      Nat.log 2 (subformulaAt x.formula u₀).tokens.length + 3 * headDepth w u₀
  hbp_bits : ∀ u, u₀ ≤ u → u < endTok x.formula u₀ → BpBitsAt w u₀ u basePath

private structure Ctx.ChainNode (c : Ctx w x) (u₀ cur : ℕ) : Prop where
  hcur : cur < x.formula.tokens.length
  hcur_ge : u₀ ≤ cur
  hcur_lt : cur < endTok x.formula u₀
  hno_head : ∀ h', u₀ < h' → h' ≤ cur → headAnc w h' cur = false

private def HeadEmbedMatch (w : BitString n) (x : FormulaValueInstance) (u₀ : ℕ)
    (basePath : List Bool) : Prop :=
  (∀ u, u₀ ≤ u → u < endTok x.formula u₀ →
    ∃ p : List Bool, (p, instTokTag x u) ∈ recEmbed x.input (subformulaAt x.formula u₀) basePath ∧
      FlatPathEq w u p) ∧
  (∀ e ∈ recEmbed x.input (subformulaAt x.formula u₀) basePath,
    ∃ u, u₀ ≤ u ∧ u < endTok x.formula u₀ ∧ e.2 = instTokTag x u ∧ FlatPathEq w u e.1)

private def ChainEmbedMatch (w : BitString n) (x : FormulaValueInstance)
    (u₀ cur : ℕ) (basePath : List Bool) (f : Formula Boolean.signature x.arity) (a : ℕ) : Prop :=
  let sz := (subformulaAt x.formula u₀).tokens.length
  (∀ u, cur ≤ u → u < endTok x.formula cur →
    ∃ p : List Bool,
      (∃ item ∈ heavyChain x.input f a,
        let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
          (dyadicK (chainItemA item) (chainItemQ item))
        (p, instTokTag x u) = (p₀, chainItemTag item) ∨
          ∃ isOr a' light, item = .bin isOr a' light ∧
            (p, instTokTag x u) ∈ recEmbed x.input light (p₀ ++ [false])) ∧
      FlatPathEq w u p) ∧
  (∀ item ∈ heavyChain x.input f a,
    let p₀ := basePath ++ natBitsBE (Nat.log 2 sz + 2 - chainItemQ item)
      (dyadicK (chainItemA item) (chainItemQ item))
    ∀ e, (e = (p₀, chainItemTag item) ∨
        ∃ isOr a' light, item = .bin isOr a' light ∧
          e ∈ recEmbed x.input light (p₀ ++ [false])) →
      ∃ u, cur ≤ u ∧ u < endTok x.formula cur ∧ e.2 = instTokTag x u ∧ FlatPathEq w u e.1)

private theorem Ctx.isChainHead_and_off_spec (c : Ctx w x) {u₀ cur q_cur : ℕ}
    {basePath : List Bool} (hi : c.HeadInv u₀ basePath) (hn : c.ChainNode u₀ cur)
    (hq_cur : ∀ q, qEq w cur q = true ↔ q = q_cur)
    (hq_le : q_cur ≤ Nat.log 2 (subformulaAt x.formula u₀).tokens.length) :
    let rS := Nat.log 2 (subformulaAt x.formula u₀).tokens.length
    (∀ h, isChainHead w cur h = true ↔ h = u₀) ∧
    (∀ o, xOffEq w cur o = true ↔ o = basePath.length) ∧
    (∀ d, pathLenEq w cur d = true ↔ d = basePath.length + (rS + 2 - q_cur)) := by
  dsimp only
  have hpos_m := FormulaValue.formula_tokens_pos x.formula
  have hrS_le_r0 : Nat.log 2 (subformulaAt x.formula u₀).tokens.length ≤
      Nat.log 2 x.formula.tokens.length :=
    Nat.log_mono_right (by have := endTok_le_length x.formula hi.hu₀; grind)
  have hr0_le_K := log2_le_logMaxToks c.spec.hmlt.le
  have hj0_le := c.headDepth_add_log_le u₀ hi.hu₀ hi.hhead₀
  have hbp := hi.hbp_len; have hge := hn.hcur_ge
  have hbp_le_D : basePath.length ≤ treeHeight n := by grind
  have hu0_anc : headAnc w u₀ cur = true := by
    simp [headAnc, hi.hhead₀, (c.isAnc_iff u₀ cur).mpr ⟨hi.hu₀, hn.hcur, hn.hcur_ge, hn.hcur_lt⟩]
  have hch_cur : ∀ h, isChainHead w cur h = true ↔ h = u₀ := fun h => by
    simp only [isChainHead, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']
    constructor
    · rintro ⟨hh_anc, hnone_between⟩
      obtain ⟨_, _, hh_le_c, _⟩ := (c.isAnc_iff h cur).mp ((Bool.and_eq_true _ _).mp hh_anc).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hnone_between (u₀ - h - 1) (by omega)
        rw [show h + 1 + (u₀ - h - 1) = u₀ by omega, hu0_anc] at h1; cases h1
      · have := hn.hno_head h hgt hh_le_c; rw [hh_anc] at this; cases this
    · intro heq; rw [heq]
      exact ⟨hu0_anc, fun d hd => hn.hno_head (u₀ + 1 + d) (by omega) (by omega)⟩
  have hoff_u0 : ∀ o, offEq w u₀ o = true ↔ o = basePath.length := fun o => by
    simp only [offEq, hi.hhead₀, Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      c.rEq_iff, decide_eq_true_eq, subformulaAt_zero]
    exact ⟨fun ⟨_, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, _⟩ => by omega,
      fun ho => ho ▸ ⟨Nat.log 2 x.formula.tokens.length, by omega, ⟨hpos_m, rfl⟩,
        Nat.log 2 (subformulaAt x.formula u₀).tokens.length, by omega, ⟨hi.hu₀, rfl⟩,
        by omega, by omega, by omega⟩⟩
  have hxoff_cur : ∀ o, xOffEq w cur o = true ↔ o = basePath.length := fun o => by
    simp only [xOffEq, List.any_eq_true, List.mem_range, Bool.and_eq_true, hch_cur]
    exact ⟨fun ⟨_, _, hh_eq, ho⟩ => (hoff_u0 o).mp (hh_eq ▸ ho),
      fun ho => ⟨u₀, by omega, rfl, (hoff_u0 o).mpr ho⟩⟩
  refine ⟨hch_cur, hxoff_cur, fun d => ?_⟩
  simp only [pathLenEq, List.any_eq_true, List.mem_range, Bool.and_eq_true, hxoff_cur, hch_cur,
    c.rEq_iff, hq_cur, decide_eq_true_eq]
  exact ⟨fun ⟨_, _, rfl, _, _, rfl, _, _, ⟨_, rfl⟩, _, _, rfl, hd⟩ => hd.symm,
    fun hd => hd ▸ ⟨basePath.length, by omega, rfl, u₀, by omega, rfl,
      Nat.log 2 (subformulaAt x.formula u₀).tokens.length, by omega, ⟨hi.hu₀, rfl⟩,
      q_cur, by omega, rfl, rfl⟩⟩

private theorem Ctx.segBitAt_spec (c : Ctx w x) {u₀ cur q_cur : ℕ} {basePath : List Bool}
    (hi : c.HeadInv u₀ basePath) (hn : c.ChainNode u₀ cur)
    (hch_cur : ∀ h, isChainHead w cur h = true ↔ h = u₀)
    (hxoff_cur : ∀ o, xOffEq w cur o = true ↔ o = basePath.length)
    (hq_cur : ∀ q, qEq w cur q = true ↔ q = q_cur)
    (hq_le : q_cur ≤ Nat.log 2 (subformulaAt x.formula u₀).tokens.length) :
    let rS := Nat.log 2 (subformulaAt x.formula u₀).tokens.length
    let a := (subformulaAt x.formula u₀).tokens.length - (subformulaAt x.formula cur).tokens.length
    let seg := natBitsBE (rS + 2 - q_cur) (dyadicK a q_cur)
    let p_cur := basePath ++ seg
    ∀ t, segBitAt w cur t =
      if ht : basePath.length ≤ t ∧ t < p_cur.length then
        seg[t - basePath.length]'(by simp only [p_cur, List.length_append] at ht; omega)
      else false := by
  intro rS a seg p_cur
  have hmlt := c.spec.hmlt
  have hge := hn.hcur_ge
  have hend_u0 := endTok_le_length x.formula hi.hu₀
  have hend_cur := endTok_le_length x.formula hn.hcur
  have hrS_le_K : rS ≤ logMaxToks n :=
    (Nat.log_mono_right (by grind)).trans (log2_le_logMaxToks hmlt.le)
  have hp_len : p_cur.length = basePath.length + (rS + 2 - q_cur) := by simp [p_cur, seg]
  have hsub_u0 : endTok x.formula u₀ - u₀ = (subformulaAt x.formula u₀).tokens.length := by grind
  have hsub_cur : endTok x.formula cur - cur = (subformulaAt x.formula cur).tokens.length := by
    grind
  have hrel (δ : ℕ) : relBit w cur δ =
      if δ < rS + 2 - q_cur then (dyadicK a q_cur).testBit (rS + 1 - q_cur - δ) else false :=
    bool_eq_ite_of_iff (by
      simp only [relBit, List.any_eq_true, List.mem_range, Bool.and_eq_true, hch_cur,
        c.isEndTok_iff, hq_cur, decide_eq_true_eq]
      exact ⟨fun ⟨_, _, rfl, _, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨rfl, hδ⟩, htb⟩ =>
          ⟨by rwa [hsub_u0] at hδ, by rwa [hsub_u0, hsub_cur] at htb⟩,
        fun ⟨hδ, htb⟩ => ⟨u₀, by omega, rfl, endTok x.formula u₀, by omega, ⟨hi.hu₀, rfl⟩,
          endTok x.formula cur, by omega, ⟨hn.hcur, rfl⟩, q_cur, by omega,
          ⟨rfl, by rwa [hsub_u0]⟩, by rwa [hsub_u0, hsub_cur]⟩⟩)
  intro t
  have hseg_eq : segBitAt w cur t =
      if basePath.length ≤ t ∧ t < p_cur.length then
        (dyadicK a q_cur).testBit (rS + 1 - q_cur - (t - basePath.length))
      else false :=
    bool_eq_ite_of_iff (by
      simp only [segBitAt, List.any_eq_true, List.mem_range, Bool.and_eq_true, hxoff_cur,
        decide_eq_true_eq, hrel]
      exact ⟨fun ⟨_, _, ⟨rfl, _⟩, hrb⟩ => by
          split_ifs at hrb with hlt
          exact ⟨⟨by omega, by omega⟩, hrb⟩,
        fun ⟨⟨hlo, hhi⟩, htb⟩ => ⟨basePath.length, by omega, ⟨rfl, by omega⟩, by
          simp only [show t - basePath.length < rS + 2 - q_cur by omega, ↓reduceIte, htb]⟩⟩)
  rw [hseg_eq]
  split_ifs with ht
  · dsimp only [seg]
    rw [natBitsBE_getElem _ _ _ (by omega)]
    congr 1
    omega
  · rfl

private theorem Ctx.cur_path_spec (c : Ctx w x) {u₀ cur q_cur : ℕ} {basePath : List Bool}
    (hi : c.HeadInv u₀ basePath) (hn : c.ChainNode u₀ cur)
    (hq_cur : ∀ q, qEq w cur q = true ↔ q = q_cur)
    (hq_le : q_cur ≤ Nat.log 2 (subformulaAt x.formula u₀).tokens.length) :
    let rS := Nat.log 2 (subformulaAt x.formula u₀).tokens.length
    let a := (subformulaAt x.formula u₀).tokens.length - (subformulaAt x.formula cur).tokens.length
    let seg := natBitsBE (rS + 2 - q_cur) (dyadicK a q_cur)
    let p_cur := basePath ++ seg
    FlatPathEq w cur p_cur ∧
    (∀ t, segBitAt w cur t =
      if ht : basePath.length ≤ t ∧ t < p_cur.length then
        seg[t - basePath.length]'(by simp only [p_cur, List.length_append] at ht; omega)
      else false) := by
  intro rS a seg p_cur
  obtain ⟨hch_cur, hxoff_cur, hplen'⟩ := c.isChainHead_and_off_spec hi hn hq_cur hq_le
  have hseg := c.segBitAt_spec hi hn hch_cur hxoff_cur hq_cur hq_le
  have hno_seg := c.noSeg_of_noHead hn.hno_head
  have hbp := hi.hbp_bits cur hn.hcur_ge hn.hcur_lt
  refine ⟨⟨fun d => by simpa only [p_cur, seg, List.length_append, length_natBitsBE] using hplen' d,
    fun t ht => ?_⟩, hseg⟩
  have hcur_in : inPathSeg w cur cur = true := by
    simp [inPathSeg, c.spec.hact, show cur < x.formula.tokens.length from hn.hcur]
  rw [pathBit, List.range_succ, ← Nat.add_sub_cancel' hn.hcur_ge, List.range_add,
    Nat.add_sub_cancel' hn.hcur_ge, List.append_assoc, List.any_append, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false, hcur_in, Bool.true_and]
  have hmid_any : ((List.range (cur - u₀)).map (u₀ + ·)).any
      (fun y => inPathSeg w cur y && segBitAt w y t) = false := by
    rw [List.any_eq_false]; intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy; rw [List.mem_range] at hd
    simp [hno_seg (u₀ + d) (by omega) (by omega)]
  rw [hmid_any, Bool.false_or]
  by_cases htb : t < basePath.length
  · have hseg_f : segBitAt w cur t = false := by rw [hseg t]; simp [Nat.not_le.mpr htb]
    rw [hseg_f, Bool.or_false, hbp.2 t htb]
    simp only [p_cur, List.getElem_append_left htb]
  · have hge : basePath.length ≤ t := by omega
    rw [hbp.any_prefix_false hge, Bool.false_or, hseg t, dite_eq_left ⟨hge, ht⟩]
    simp only [p_cur, List.getElem_append_right hge]; rfl

private theorem Ctx.inPathSeg_mid_iff (c : Ctx w x) {u₀ cur uL u : ℕ} (hn : c.ChainNode u₀ cur)
    (huL_in : cur < uL ∧ uL < endTok x.formula cur)
    (hbin_cur : tokBin w cur = true) (hlc_cur : isLightChild w cur uL = true)
    (hu1 : uL ≤ u) (hu2 : u < endTok x.formula uL) :
    ∀ y, u₀ ≤ y → y < uL → (inPathSeg w u y = true ↔ y = cur) := fun y hy1 hy2 => by
  have huL_lt := (c.lightChild_head hlc_cur).2.1
  have hu_lt_m := lt_of_lt_of_le hu2 (endTok_le_length x.formula huL_lt)
  have hlamL := subformulaAt_laminar x.formula hn.hcur huL_in.1.le huL_in.2
  constructor
  · intro hiny
    simp only [inPathSeg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range] at hiny
    rcases hiny.2 with rfl | ⟨_, h', _, hlc', hanc'⟩
    · omega
    · have ⟨hy_lt_h', _, hhead_h'⟩ := c.lightChild_head hlc'
      by_cases hh'L : h' = uL
      · subst hh'L
        have h1 := c.lightChild_anc_le hlc_cur
          ((c.lightChild_strict_anc hlc').mpr ⟨le_rfl, c.isAnc_self (by omega)⟩).2 hy2
        have h2 := c.lightChild_anc_le hlc'
          ((c.lightChild_strict_anc hlc_cur).mpr ⟨le_rfl, c.isAnc_self hn.hcur⟩).2 huL_in.1
        omega
      · have hh'_lt_uL : h' < uL := by
          by_contra hgeL
          obtain ⟨h'm, _, _, _⟩ := (c.isAnc_iff h' u).mp hanc'
          have h2 := (c.isAnc_iff uL h').mpr ⟨huL_lt, h'm, by omega, by omega⟩
          have := ((c.isAnc_iff uL y).mp ((c.lightChild_strict_anc hlc').mp ⟨by omega, h2⟩).2).2.2.1
          omega
        obtain ⟨h'm, _, _, hu_h'⟩ := (c.isAnc_iff h' u).mp hanc'
        have h1 := (c.lightChild_strict_anc hlc_cur).mp
          ⟨hh'_lt_uL, (c.isAnc_iff h' uL).mpr ⟨h'm, huL_lt, hh'_lt_uL.le, by omega⟩⟩
        have hbad : headAnc w h' cur = true := by simp [headAnc, hhead_h', h1.2]
        rw [hn.hno_head h' (by omega) h1.1] at hbad; cases hbad
  · rintro rfl
    simp only [inPathSeg, c.spec.hact, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range]
    exact ⟨⟨hu_lt_m, by omega⟩, Or.inr ⟨hbin_cur, uL, by omega, hlc_cur,
      (c.isAnc_iff uL u).mpr ⟨huL_lt, hu_lt_m, hu1, hu2⟩⟩⟩

private theorem Ctx.lightChild_bp_bits (c : Ctx w x) {u₀ cur uL : ℕ} {basePath seg : List Bool}
    (hi : c.HeadInv u₀ basePath) (hn : c.ChainNode u₀ cur)
    (huL_in : cur < uL ∧ uL < endTok x.formula cur)
    (hbin_cur : tokBin w cur = true) (hlc_cur : isLightChild w cur uL = true)
    (hseg_cur : ∀ t, segBitAt w cur t =
      if ht : basePath.length ≤ t ∧ t < (basePath ++ seg).length then
        seg[t - basePath.length]'(by simp only [List.length_append] at ht; omega)
      else false) :
    let p_cur := basePath ++ seg
    ∀ u, uL ≤ u → u < endTok x.formula uL → BpBitsAt w uL u (p_cur ++ [false]) := by
  intro p_cur u hu1 hu2
  have hcur_lam := subformulaAt_laminar x.formula hi.hu₀ hn.hcur_ge hn.hcur_lt
  have hlamL := subformulaAt_laminar x.formula hn.hcur huL_in.1.le huL_in.2
  have hbp_u := hi.hbp_bits u (by have := hn.hcur_ge; omega) (by omega)
  have hmid_eq := c.inPathSeg_mid_iff hn huL_in hbin_cur hlc_cur hu1 hu2
  refine ⟨fun y hy hin t ht => ?_, fun t ht => ?_⟩
  · by_cases hy0 : y < u₀
    · exact hbp_u.1 y hy0 hin t
        (by simp only [p_cur, List.length_append, List.length_singleton] at ht; omega)
    · rw [(hmid_eq y (by omega) hy).mp hin, hseg_cur t]
      simp only [p_cur, List.length_append, List.length_singleton] at ht
      exact dite_eq_right (by simp only [List.length_append]; omega)
  · have hmid_any : ((List.range (uL - u₀)).map (u₀ + ·)).any
        (fun y => inPathSeg w u y && segBitAt w y t) = segBitAt w cur t := by
      refine Bool.eq_iff_iff.mpr ?_
      simp only [List.any_eq_true, List.mem_map, List.mem_range, Bool.and_eq_true]
      exact ⟨fun ⟨_, ⟨d, _, rfl⟩, hiny, hsy⟩ => (hmid_eq (u₀ + d) (by omega) (by omega)).mp
          hiny ▸ hsy,
        fun hsc => ⟨cur, ⟨cur - u₀, by have := hn.hcur_ge; omega, by have := hn.hcur_ge; omega⟩,
          (hmid_eq cur hn.hcur_ge huL_in.1).mpr rfl, hsc⟩⟩
    have hu0_le : u₀ ≤ uL := by have := hn.hcur_ge; omega
    rw [← Nat.add_sub_cancel' hu0_le, List.range_add, List.any_append, hmid_any]
    by_cases htb : t < basePath.length
    · have hsc_f : segBitAt w cur t = false := by rw [hseg_cur t]; simp [Nat.not_le.mpr htb]
      rw [hsc_f, Bool.or_false, hbp_u.2 t htb]
      simp only [List.getElem_append_left (show t < p_cur.length by simp [p_cur]; omega),
        p_cur, List.getElem_append_left htb]
    · have hge : basePath.length ≤ t := by omega
      rw [hbp_u.any_prefix_false hge, Bool.false_or, hseg_cur t]
      by_cases htp : t < p_cur.length
      · rw [dite_eq_left ⟨hge, htp⟩]
        simp only [List.getElem_append_left htp, p_cur, List.getElem_append_right hge]
      · have hteq : t = p_cur.length := by
          simp only [List.length_append, List.length_singleton] at ht; omega
        rw [dite_eq_right (by dsimp only [p_cur] at hteq; omega)]
        simp only [hteq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]

private theorem Ctx.heavyChild_noHead (c : Ctx w x) {u₀ cur hChild : ℕ} (hn : c.ChainNode u₀ cur)
    (hcase : (∃ f0 : Formula Boolean.signature x.arity,
        subformulaAt x.formula cur = f0.not ∧ hChild = cur + 1) ∨
      (∃ (isOr : Bool) (f0 f1 : Formula Boolean.signature x.arity),
        subformulaAt x.formula cur = binGate isOr f0 f1 ∧
        hChild = bHeavyOff x.formula cur f0 f1)) :
    ∀ h', u₀ < h' → h' ≤ hChild → headAnc w h' hChild = false := fun h' hh1 hh2 => by
  have hcur_lt_H : cur < hChild := by
    rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, _, hs, rfl⟩
    · omega
    · exact (binSplit_of_sub x.formula hn.hcur hs).uH_in.1
  by_cases heq : h' = hChild
  · subst heq; simp [headAnc, c.not_head_heavy hn.hcur hcase]
  · rw [Bool.eq_false_iff, ne_eq]; intro hha
    have ⟨hh_h, hh_a⟩ := (Bool.and_eq_true _ _).mp hha
    obtain ⟨hh_m, _, _, hH_lt_h⟩ := (c.isAnc_iff h' hChild).mp hh_a
    by_cases hle_c : h' ≤ cur
    · have hc_anc : headAnc w h' cur = true := by
        simp [headAnc, hh_h, (c.isAnc_iff h' cur).mpr ⟨hh_m, hn.hcur, hle_c, by omega⟩]
      rw [hn.hno_head h' hh1 hle_c] at hc_anc; cases hc_anc
    · rcases hcase with ⟨_, _, rfl⟩ | ⟨_, f0, f1, hs, rfl⟩
      · omega
      · have hl_lt := (subformulaAt_bin_children x.formula hn.hcur hs).1
        have hlam := subformulaAt_laminar x.formula hl_lt (v := h') (by omega)
          (by simp only [bHeavyOff] at hh2 heq; split_ifs at hh2 heq <;> omega)
        simp only [bHeavyOff] at hh2 heq hH_lt_h; split_ifs at hh2 heq hH_lt_h <;> omega

private theorem Ctx.lightChild_headInv (c : Ctx w x) {u₀ cur : ℕ} {basePath seg : List Bool}
    (hi : c.HeadInv u₀ basePath) (hn : c.ChainNode u₀ cur)
    {isOr : Bool} {f0 f1 : Formula Boolean.signature x.arity}
    (hSc : subformulaAt x.formula cur = binGate isOr f0 f1)
    (bs : BinSplit x.formula cur f0 f1)
    (hq_lt : Nat.log 2 (bLightF f0 f1).tokens.length <
      Nat.log 2 (subformulaAt x.formula u₀).tokens.length)
    (hseg_len : seg.length =
      Nat.log 2 (subformulaAt x.formula u₀).tokens.length + 2 -
        Nat.log 2 (bLightF f0 f1).tokens.length)
    (hseg_cur : ∀ t, segBitAt w cur t =
      if ht : basePath.length ≤ t ∧ t < (basePath ++ seg).length then
        seg[t - basePath.length]'(by simp only [List.length_append] at ht; omega)
      else false) :
    c.HeadInv (bLightOff x.formula cur f0 f1) (basePath ++ seg ++ [false]) := by
  have hge := hn.hcur_ge
  have huL_in := bs.uL_in
  have hlc : isLightChild w cur (bLightOff x.formula cur f0 f1) = true :=
    (c.isLightChild_iff cur _).mpr ⟨hn.hcur, isOr, f0, f1, hSc, rfl⟩
  have hhd := c.headDepth_of_lightChild (by omega) hge hlc hi.hhead₀
    ((c.isAnc_iff u₀ cur).mpr ⟨hi.hu₀, hn.hcur, hge, hn.hcur_lt⟩) hn.hno_head
  have hend_u0 := endTok_le_length x.formula hi.hu₀
  have hrS_le_r0 : Nat.log 2 (subformulaAt x.formula u₀).tokens.length ≤
      Nat.log 2 x.formula.tokens.length :=
    Nat.log_mono_right (by grind)
  have hbp := hi.hbp_len
  refine ⟨bs.uL_lt, (c.lightChild_head hlc).2.2, ?_,
    c.lightChild_bp_bits hi hn bs.uL_in
      ((c.tokBin_iff cur).mpr ⟨hn.hcur, isOr, f0, f1, hSc⟩) hlc hseg_cur⟩
  simp only [List.length_append, List.length_singleton, hseg_len, bs.subL, hhd]
  omega

private theorem Ctx.chain_bin_step (c : Ctx w x) {u₀ cur : ℕ} {basePath : List Bool}
    (hi : c.HeadInv u₀ basePath) (hn : c.ChainNode u₀ cur)
    (ih : ∀ u', u' < x.formula.tokens.length →
      (subformulaAt x.formula u').tokens.length < (subformulaAt x.formula u₀).tokens.length →
      ∀ bp', c.HeadInv u' bp' → HeadEmbedMatch w x u' bp')
    (ihc : ∀ cur', c.ChainNode u₀ cur' →
      (subformulaAt x.formula cur').tokens.length < (subformulaAt x.formula cur).tokens.length →
      ChainEmbedMatch w x u₀ cur' basePath (subformulaAt x.formula cur')
        ((subformulaAt x.formula u₀).tokens.length - (subformulaAt x.formula cur').tokens.length))
    {isOr : Bool} {f0 f1 : Formula Boolean.signature x.arity}
    (hSc : subformulaAt x.formula cur = binGate isOr f0 f1) :
    ChainEmbedMatch w x u₀ cur basePath (binGate isOr f0 f1)
      ((subformulaAt x.formula u₀).tokens.length - (subformulaAt x.formula cur).tokens.length) := by
  set S := subformulaAt x.formula u₀
  set csz := (subformulaAt x.formula cur).tokens.length
  set a := S.tokens.length - csz
  have bs := binSplit_of_sub x.formula hn.hcur hSc
  have ⟨huH_lt, huL_lt, hsubH, hsubLi, huH_in, huL_in, hlen_eq, hlight_half, hpart⟩ := bs
  have hge := hn.hcur_ge
  have hposL := FormulaValue.formula_tokens_pos (bLightF f0 f1)
  have hcur_lam := subformulaAt_laminar x.formula hi.hu₀ hge hn.hcur_lt
  have hSc_le_S : csz ≤ S.tokens.length := by
    dsimp only [csz, S, endTok] at hcur_lam ⊢
    omega
  have hq_lt_rS : Nat.log 2 (bLightF f0 f1).tokens.length < Nat.log 2 S.tokens.length :=
    Nat.lt_of_succ_le ((Nat.log_mul_base (by decide) hposL.ne').symm.trans_le
      (Nat.log_mono_right (by omega)))
  have htag_eq : instTokTag x cur = chainItemTag (.bin isOr a (bLightF f0 f1)) := by
    rw [instTokTag_of_head x hn.hcur, hSc]
    cases isOr <;> rfl
  have hchain_eq : heavyChain x.input (binGate isOr f0 f1) a =
      .bin isOr a (bLightF f0 f1) ::
        heavyChain x.input (bHeavyF f0 f1) (a + 1 + (bLightF f0 f1).tokens.length) := by
    rw [heavyChain_binGate]
    simp only [bHeavyF, bLightF]
    split_ifs <;> rfl
  obtain ⟨hcur_path, hseg_cur⟩ := c.cur_path_spec hi hn (c.qEq_of_bin hn.hcur hSc) hq_lt_rS.le
  set p_cur := basePath ++
    natBitsBE (Nat.log 2 S.tokens.length + 2 - Nat.log 2 (bLightF f0 f1).tokens.length)
      (dyadicK a (Nat.log 2 (bLightF f0 f1).tokens.length))
  have hlight_ih : HeadEmbedMatch w x (bLightOff x.formula cur f0 f1) (p_cur ++ [false]) :=
    ih _ huL_lt (by rw [hsubLi]; omega) (p_cur ++ [false])
      (c.lightChild_headInv hi hn hSc bs hq_lt_rS (length_natBitsBE _ _) hseg_cur)
  have hwalk := ihc _ ⟨huH_lt, by omega, by omega,
      c.heavyChild_noHead hn (Or.inr ⟨isOr, f0, f1, hSc, rfl⟩)⟩ (by rw [hsubH]; omega)
  rw [hsubH, show S.tokens.length - (bHeavyF f0 f1).tokens.length =
    a + 1 + (bLightF f0 f1).tokens.length by omega] at hwalk
  dsimp only [HeadEmbedMatch] at hlight_ih
  rw [hsubLi] at hlight_ih
  refine ⟨fun u hu1 hu2 => ?_, fun item hmem e he => ?_⟩
  · by_cases hue : u = cur
    · subst hue
      exact ⟨p_cur, ⟨.bin isOr a (bLightF f0 f1), hchain_eq ▸ List.mem_cons_self,
        Or.inl (by simp [htag_eq, p_cur, S])⟩, hcur_path⟩
    · rcases hpart u (by omega) hu2 with ⟨hH1, hH2⟩ | ⟨hL1, hL2⟩
      · obtain ⟨p, ⟨it, hit_m, hp_it⟩, hp_eq⟩ := hwalk.1 u hH1 hH2
        exact ⟨p, ⟨it, hchain_eq ▸ List.mem_cons_of_mem _ hit_m, hp_it⟩, hp_eq⟩
      · obtain ⟨p, hp_mem, hp_eq⟩ := hlight_ih.1 u hL1 hL2
        exact ⟨p, ⟨.bin isOr a (bLightF f0 f1), hchain_eq ▸ List.mem_cons_self,
          Or.inr ⟨isOr, a, bLightF f0 f1, rfl, hp_mem⟩⟩, hp_eq⟩
  · rw [hchain_eq, List.mem_cons] at hmem
    rcases hmem with rfl | hmem_tail
    · rcases he with rfl | ⟨_, _, _, hbin, he_rec⟩
      · exact ⟨cur, le_rfl, lt_endTok_self x.formula cur, htag_eq.symm, hcur_path⟩
      · cases hbin
        obtain ⟨u, hu1, hu2, htg, hp⟩ := hlight_ih.2 e he_rec
        have := subformulaAt_laminar x.formula hn.hcur huL_in.1.le huL_in.2
        exact ⟨u, by omega, by omega, htg, hp⟩
    · obtain ⟨u, hu1, hu2, htg, hp⟩ := hwalk.2 item hmem_tail e he
      have := subformulaAt_laminar x.formula hn.hcur huH_in.1.le huH_in.2
      exact ⟨u, by omega, by omega, htg, hp⟩

private theorem Ctx.chain_leaf_step (c : Ctx w x) {u₀ cur : ℕ} {basePath : List Bool} {b : Bool}
    {leafF : Formula Boolean.signature x.arity}
    (hi : c.HeadInv u₀ basePath) (hn : c.ChainNode u₀ cur)
    (hSc : subformulaAt x.formula cur = leafF) (hleaf_len : leafF.tokens.length = 1)
    (hnb : tokBin w cur = false) (hchain : ∀ a, heavyChain x.input leafF a = [.leaf b a])
    (htag : instTokTag x cur = chainItemTag (arity := x.arity) (.leaf b 0)) :
    ChainEmbedMatch w x u₀ cur basePath leafF
      ((subformulaAt x.formula u₀).tokens.length - leafF.tokens.length) := by
  have hend_cur : endTok x.formula cur = cur + 1 := by dsimp only [endTok]; rw [hSc, hleaf_len]
  obtain ⟨hcur_path, _⟩ := c.cur_path_spec hi hn (c.qEq_of_nonBin hn.hcur hnb) (Nat.zero_le _)
  simp only [hSc] at hcur_path
  refine ⟨fun u hu1 hu2 => ?_, fun item hmem e he => ?_⟩
  · obtain rfl : u = cur := by omega
    refine ⟨_, ⟨.leaf b _, by rw [hchain]; exact List.mem_singleton.mpr rfl, Or.inl ?_⟩, hcur_path⟩
    simp only [chainItemTag, chainItemA, chainItemQ, htag]; cases b <;> rfl
  · rw [hchain, List.mem_singleton] at hmem; subst hmem
    rcases he with rfl | ⟨_, _, _, h, _⟩
    · exact ⟨cur, le_rfl, by omega, by simp only [chainItemTag, htag]; cases b <;> rfl,
        by simpa only [chainItemQ, chainItemA] using hcur_path⟩
    · cases h

private theorem Ctx.chain_not_step (c : Ctx w x) {u₀ cur : ℕ} {basePath : List Bool}
    (hi : c.HeadInv u₀ basePath) (hn : c.ChainNode u₀ cur)
    (ihc : ∀ cur', c.ChainNode u₀ cur' →
      (subformulaAt x.formula cur').tokens.length < (subformulaAt x.formula cur).tokens.length →
      ChainEmbedMatch w x u₀ cur' basePath (subformulaAt x.formula cur')
        ((subformulaAt x.formula u₀).tokens.length - (subformulaAt x.formula cur').tokens.length))
    {f0 : Formula Boolean.signature x.arity}
    (hSc : subformulaAt x.formula cur = f0.not) :
    ChainEmbedMatch w x u₀ cur basePath f0.not
      ((subformulaAt x.formula u₀).tokens.length - (subformulaAt x.formula cur).tokens.length) := by
  set a := (subformulaAt x.formula u₀).tokens.length - (subformulaAt x.formula cur).tokens.length
  have hge := hn.hcur_ge
  have hcur_lam := subformulaAt_laminar x.formula hi.hu₀ hge hn.hcur_lt
  obtain ⟨h1_lt, hsub1, hend1⟩ := subformulaAt_not_child x.formula hn.hcur hSc
  have hlt1 := lt_endTok_self x.formula (cur + 1)
  have hnb : tokBin w cur = false := by
    rw [c.spec.hbn, decide_eq_true hn.hcur, Bool.true_and, List.getD_eq_getElem _ _ hn.hcur,
      subformulaAt_head_tok x.formula hn.hcur, hSc]
    rfl
  obtain ⟨hcur_path, _⟩ := c.cur_path_spec hi hn (c.qEq_of_nonBin hn.hcur hnb) (Nat.zero_le _)
  have htag_eq : instTokTag x cur = .not := by
    rw [instTokTag_of_head x hn.hcur, hSc]
    rfl
  have hlen_not : (subformulaAt x.formula cur).tokens.length = f0.tokens.length + 1 := by
    rw [hSc]
    simp [Formula.not, Formula.tokens]
  have hwalk := ihc (cur + 1)
    ⟨h1_lt, by omega, by omega, c.heavyChild_noHead hn (Or.inl ⟨f0, hSc, rfl⟩)⟩
    (by
      rw [hsub1]
      omega)
  have ha1 : (subformulaAt x.formula u₀).tokens.length - f0.tokens.length = a + 1 := by
    dsimp only [a, endTok] at hcur_lam ⊢
    omega
  rw [hsub1, ha1] at hwalk
  refine ⟨fun u hu1 hu2 => ?_, fun item hmem e he => ?_⟩
  · by_cases hue : u = cur
    · subst hue
      exact ⟨_, ⟨.not a, by simp [Formula.not, heavyChain],
        Or.inl (by simp [a, htag_eq])⟩, hcur_path⟩
    · obtain ⟨p, ⟨it, hit_m, hp_it⟩, hp_eq⟩ := hwalk.1 u (by omega) (by omega)
      exact ⟨p, ⟨it, List.mem_cons_of_mem _ hit_m, hp_it⟩, hp_eq⟩
  · simp only [Formula.not, heavyChain, Matrix.cons_val_fin_one, List.mem_cons] at hmem
    rcases hmem with rfl | hmem_tail
    · rcases he with rfl | ⟨_, _, _, h, _⟩
      · exact ⟨cur, le_rfl, lt_endTok_self x.formula cur, htag_eq.symm,
          by simpa only [chainItemQ, chainItemA] using hcur_path⟩
      · cases h
    · obtain ⟨u, hu1, hu2, htg, hp⟩ := hwalk.2 item hmem_tail e he
      exact ⟨u, by omega, by omega, htg, hp⟩

private theorem Ctx.flat_embed_iff (c : Ctx w x) :
    ∀ (sz u₀ : ℕ) (basePath : List Bool), (subformulaAt x.formula u₀).tokens.length = sz →
      c.HeadInv u₀ basePath → HeadEmbedMatch w x u₀ basePath := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro u₀ basePath hsz hi
    have hchain_walk : ∀ (csz cur : ℕ), (subformulaAt x.formula cur).tokens.length = csz →
        c.ChainNode u₀ cur →
        ChainEmbedMatch w x u₀ cur basePath (subformulaAt x.formula cur)
          ((subformulaAt x.formula u₀).tokens.length - csz) := by
      intro csz
      induction csz using Nat.strong_induction_on with
      | ind csz ihc =>
        intro cur hcsz hn
        let ihc' := fun cur' hn' hlt => ihc _ (hcsz ▸ hlt) cur' rfl hn'
        have hnb_of (h : tokIsBin
            ((subformulaAt x.formula cur).tokens[0]'(FormulaValue.formula_tokens_pos _)) =
            false) : tokBin w cur = false := by
          rw [c.spec.hbn, decide_eq_true hn.hcur, Bool.true_and, List.getD_eq_getElem _ _ hn.hcur,
            subformulaAt_head_tok x.formula hn.hcur, h]
        have hbin_step (isOr : Bool) {f f0 f1 : Formula Boolean.signature x.arity}
            (hSc : subformulaAt x.formula cur = f) (hbg : f = binGate isOr f0 f1) :
            ChainEmbedMatch w x u₀ cur basePath f
              ((subformulaAt x.formula u₀).tokens.length - csz) := by
          rw [← hcsz, hbg]
          exact c.chain_bin_step hi hn (fun u' _ hlt bp' => ih _ (hsz ▸ hlt) u' bp' rfl) ihc'
            (hSc.trans hbg)
        cases hSc : subformulaAt x.formula cur with
        | input idx =>
          subst hcsz
          rw [hSc]
          refine c.chain_leaf_step hi hn hSc rfl (hnb_of (by simp [hSc, Formula.tokens]))
            (fun _ => rfl) ?_
          rw [instTokTag_of_head x hn.hcur, hSc]
          simp only [Formula.tokens, List.getElem_cons_zero]
          rw [List.getD_eq_getElem _ _ (by simp [idx.isLt]), List.getElem_ofFn]
          cases x.input idx <;> rfl
        | gate op args =>
          cases op with
          | const b =>
            subst hcsz
            rw [hSc]
            refine c.chain_leaf_step hi hn hSc rfl (hnb_of (by simp [hSc, Formula.tokens]))
              (fun _ => rfl) (by rw [instTokTag_of_head x hn.hcur, hSc]; cases b <;> rfl)
          | not =>
            rw [← hcsz, Formula.gate_not_eq args]
            exact c.chain_not_step hi hn ihc' (hSc.trans (Formula.gate_not_eq args))
          | and => exact hbin_step false hSc (Formula.gate_and_eq args)
          | or => exact hbin_step true hSc (Formula.gate_or_eq args)
    have ⟨hw1, hw2⟩ := hchain_walk sz u₀ hsz
      ⟨hi.hu₀, le_rfl, lt_endTok_self x.formula u₀, fun _ h1 h2 => by omega⟩
    rw [← hsz, Nat.sub_self] at hw1 hw2
    exact ⟨fun u hu1 hu2 =>
        let ⟨p, hp_ex, hp_eq⟩ := hw1 u hu1 hu2
        ⟨p, (mem_recEmbed_iff x.input (subformulaAt x.formula u₀) basePath _).mpr hp_ex, hp_eq⟩,
      fun e he =>
        let ⟨item, hmem, he_it⟩ :=
          (mem_recEmbed_iff x.input (subformulaAt x.formula u₀) basePath e).mp he
        hw2 item hmem e he_it⟩

/-! ### Layers 6–8: Tag agreement, tree evaluation, and main `evalSpec` theorems -/

private theorem Ctx.tags_match_flatTag (c : Ctx w x) (flatTag : List Bool → TreeTag)
    (hflat_mem : ∀ e ∈ recEmbed x.input x.formula [], flatTag e.1 = e.2)
    (hflat_ex : ∀ p t, t ≠ .none → flatTag p = t → (p, t) ∈ recEmbed x.input x.formula [])
    (hroot : HeadEmbedMatch w x 0 []) (d q : ℕ) :
    tagConst0 w d q = decide (flatTag (natBitsBE d q) = .const0) ∧
    tagConst1 w d q = decide (flatTag (natBitsBE d q) = .const1) ∧
    tagNot w d q = decide (flatTag (natBitsBE d q) = .not) ∧
    tagAnd w d q = decide (flatTag (natBitsBE d q) = .andLeft) ∧
    tagOr w d q = decide (flatTag (natBitsBE d q) = .orLeft) := by
  simp only [HeadEmbedMatch, subformulaAt_zero, endTok, zero_add] at hroot
  have hmlt := c.spec.hmlt
  have htag_of_u (u : ℕ) (hu : u < x.formula.tokens.length) :
      ((tokLeaf w u && !(tokLeafVal w u)) = true ↔ instTokTag x u = .const0) ∧
      ((tokLeaf w u && tokLeafVal w u) = true ↔ instTokTag x u = .const1) ∧
      (tokNot w u = true ↔ instTokTag x u = .not) ∧
      (tokAnd w u = true ↔ instTokTag x u = .andLeft) ∧
      (tokOr w u = true ↔ instTokTag x u = .orLeft) := by
    simp only [c.spec.hlf, c.spec.hlv, c.spec.hnt, c.spec.had, c.spec.hor, decide_eq_true hu,
      Bool.true_and, instTokTag, List.getD_eq_getElem _ _ hu]
    cases x.formula.tokens[u]'hu with
    | const b => cases b <;> simp
    | input i => dsimp only; cases (List.ofFn x.input).getD i false <;> simp
    | not | and | or => simp
  have hmatch_tag (target : TreeTag) (pred : ℕ → Bool)
      (hpred : ∀ u (_ : u < x.formula.tokens.length), pred u = true ↔ instTokTag x u = target)
      (hne_none : target ≠ .none) :
      ((List.range (maxToks n)).any fun u => matchesNode w d q u && pred u) =
        decide (flatTag (natBitsBE d q) = target) := by
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, _, hm_u, hp_u⟩
      simp only [matchesNode, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
        at hm_u
      have hu_lt_m : u < x.formula.tokens.length := by
        simp only [pathLenEq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
          isChainHead, headAnc] at hm_u
        obtain ⟨_, _, _, h, _, ⟨⟨_, hanc⟩, _⟩, _⟩ := hm_u.1
        exact ((c.isAnc_iff h u).mp hanc).2.1
      obtain ⟨p, hp_mem, hp_len, hp_bit⟩ := hroot.1 u (Nat.zero_le _) hu_lt_m
      have hd_eq : d = p.length := (hp_len d).mp hm_u.1
      have hp_eq : natBitsBE d q = p := List.ext_getElem (by rw [length_natBitsBE, hd_eq])
        fun t ht _ => by
          have ht_d : t < d := by simpa only [length_natBitsBE] using ht
          rw [natBitsBE_getElem d q t ht_d, ← hm_u.2 t ht_d, hp_bit t (by omega)]
      rw [hp_eq, hflat_mem (p, instTokTag x u) hp_mem]; exact (hpred u hu_lt_m).mp hp_u
    · intro hft
      obtain ⟨u, _, hu_m, htg_u, hplen_u, hpbit_u⟩ :=
        hroot.2 _ (hflat_ex (natBitsBE d q) target hne_none hft)
      refine ⟨u, by omega, ?_, (hpred u hu_m).mpr htg_u.symm⟩
      simp only [matchesNode, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
      exact ⟨(hplen_u d).mpr (length_natBitsBE d q).symm, fun t ht => by
        rw [hpbit_u t (by rw [length_natBitsBE]; exact ht), natBitsBE_getElem d q t ht]⟩
  exact ⟨by simpa only [tagConst0, Bool.and_assoc] using
      (hmatch_tag .const0 (fun u => tokLeaf w u && !(tokLeafVal w u))
        (fun u hu => (htag_of_u u hu).1) (by decide)),
    by simpa only [tagConst1, Bool.and_assoc] using
      (hmatch_tag .const1 (fun u => tokLeaf w u && tokLeafVal w u)
        (fun u hu => (htag_of_u u hu).2.1) (by decide)),
    hmatch_tag .not (tokNot w) (fun u hu => (htag_of_u u hu).2.2.1) (by decide),
    hmatch_tag .andLeft (tokAnd w) (fun u hu => (htag_of_u u hu).2.2.2.1) (by decide),
    hmatch_tag .orLeft (tokOr w) (fun u hu => (htag_of_u u hu).2.2.2.2) (by decide)⟩

end CtxLemmas

private theorem nodeEvalB_root_eq_eval {n : ℕ} (w : BitString n) (x : FormulaValueInstance)
    (hx : encFormulaValue x = List.ofFn w) :
    (nodeEvalB w (treeHeight n) 0).1 = x.formula.eval Boolean.interpretation x.input := by
  have c := Ctx.ofEnc w x hx
  have hpos_m : 0 < x.formula.tokens.length := FormulaValue.formula_tokens_pos x.formula
  have hroot := c.flat_embed_iff x.formula.tokens.length 0 [] (by rw [subformulaAt_zero])
    ⟨hpos_m, by simp [isHead, c.spec.hact, hpos_m],
      by simp [headDepth], fun _ _ _ => ⟨fun _ hy => by omega, fun _ ht => by simp at ht⟩⟩
  let flatTag := recEmbedTag x.input x.formula []
  obtain ⟨hflat_mem, hflat_ex, hflat_none⟩ := recEmbedTag_spec x.input x.formula []
  have htags_match := c.tags_match_flatTag flatTag hflat_mem hflat_ex hroot
  have hnode_eq : ∀ lvl ≤ treeHeight n, ∀ q < 2 ^ (treeHeight n - lvl),
      nodeEvalB w lvl q = evalTreeB flatTag lvl (natBitsBE (treeHeight n - lvl) q) := by
    intro lvl
    induction lvl with
    | zero =>
      intro _ q _
      have ⟨hc0, hc1, hnt', _, _⟩ := htags_match (treeHeight n) q
      simp only [nodeEvalB, evalTreeB, Nat.sub_zero, hc0, hc1, hnt']
      cases flatTag (natBitsBE (treeHeight n) q) <;> rfl
    | succ lvl ihl =>
      intro hlvl q hq
      have hd_eq : treeHeight n - lvl = (treeHeight n - (lvl + 1)) + 1 := by omega
      have hchild (b : Bool) : nodeEvalB w lvl (2 * q + b.toNat) =
          evalTreeB flatTag lvl (natBitsBE (treeHeight n - (lvl + 1)) q ++ [b]) := by
        rw [← natBitsBE_succ_append (treeHeight n - (lvl + 1)) q b, ← hd_eq]
        exact ihl (by omega) (2 * q + b.toNat)
          (by rw [hd_eq, pow_succ']; cases b <;> simp <;> omega)
      have hL_eq := hchild false
      have hR_eq := hchild true
      simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at hL_eq hR_eq
      have ⟨hc0, hc1, hnt', had', hor'⟩ := htags_match (treeHeight n - (lvl + 1)) q
      simp only [nodeEvalB, evalTreeB, hL_eq, hR_eq, hc0, hc1, hnt', had', hor']
      generalize evalTreeB flatTag lvl (natBitsBE (treeHeight n - (lvl + 1)) q ++ [false]) = L
      generalize evalTreeB flatTag lvl (natBitsBE (treeHeight n - (lvl + 1)) q ++ [true]) = R
      generalize flatTag (natBitsBE (treeHeight n - (lvl + 1)) q) = t
      cases t <;> revert L R <;> decide
  have hroot_eval := hnode_eq (treeHeight n) le_rfl 0 (by simp)
  have hlog := log2_le_logMaxToks c.spec.hmlt.le
  simp only [Nat.sub_self, natBitsBE_zero] at hroot_eval
  rw [hroot_eval, evalTreeB_recEmbed_eq_eval x.input flatTag x.formula (treeHeight n) [] (by grind)
    hflat_mem (fun q _ hno => hflat_none q fun e he => by simpa using hno e he)]
  rfl

/-- **Intermediate flat-specification step for `FormulaValue`** (after [Buss1987Formula;
Buss1993; Lynch1977; Spira1971]; no `ALOGTIME` or `NC¹` circuit or complexity bound is proved
here, leaving the circuit/complexity endpoint open): `evalSpec false w = true` iff
`List.ofFn w ∈ encFormulaValue '' FormulaValue`. -/
theorem evalSpec_eq_true_iff {n : ℕ} (w : BitString n) :
    evalSpec false w = true ↔ List.ofFn w ∈ encFormulaValue '' FormulaValue := by
  simp only [evalSpec, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
    validSyntax_eq_true_iff, Set.mem_image, mem_FormulaValue]
  exact ⟨fun ⟨⟨x, hx⟩, hev⟩ => ⟨x, nodeEvalB_root_eq_eval w x hx ▸ hev, hx⟩,
    fun ⟨x, hev, hx⟩ => ⟨⟨x, hx⟩, (nodeEvalB_root_eq_eval w x hx).trans hev⟩⟩

/-- **Intermediate flat-specification step for `MonotoneFormulaValue`** (after [Buss1987Formula;
Buss1993; Lynch1977; Spira1971]; no `ALOGTIME` or `NC¹` circuit or complexity bound is proved
here, leaving the circuit/complexity endpoint open): `evalSpec true w = true` iff
`List.ofFn w ∈ encFormulaValue '' MonotoneFormulaValue`. -/
theorem evalSpec_monotone_eq_true_iff {n : ℕ} (w : BitString n) :
    evalSpec true w = true ↔ List.ofFn w ∈ encFormulaValue '' MonotoneFormulaValue := by
  simp only [evalSpec, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    validSyntax_eq_true_iff, Set.mem_image, mem_MonotoneFormulaValue, mem_FormulaValue]
  exact ⟨fun ⟨⟨⟨x, hx⟩, hmono⟩, hev⟩ =>
      ⟨x, ⟨nodeEvalB_root_eq_eval w x hx ▸ hev,
        (noNotTok_eq_true_iff_isMonotone w x hx).mp hmono⟩, hx⟩,
    fun ⟨x, ⟨hev, hmono⟩, hx⟩ =>
      ⟨⟨⟨x, hx⟩, (noNotTok_eq_true_iff_isMonotone w x hx).mpr hmono⟩,
        (nodeEvalB_root_eq_eval w x hx).trans hev⟩⟩

end Cslib.Circuits.Boolean.UniformNCFormulaBalance
