/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue

/-!
# Sizing parameters, prefix-token balance, and subformula geometry

Combinatorial foundations for heavy-path dyadic balancing of prefix-encoded De Morgan formulas:
sizing bounds (`innerLen`, `maxToks`, `logMaxToks`, `treeHeight`), shifted prefix-arity balance
characterization (`tokBalWt`, `listBalSum`, `formula_tokens_balance`, `exists_formula_of_balance`),
and subformula extraction with laminar end-offset geometry (`subformulaAt`, `endTok`,
`isEndTok_iff`, `lt_endTok_iff`).
-/

public section

namespace Cslib.Circuits.Boolean.UniformNCFormulaBalance

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-! ### Sizing parameters and elementary arithmetic helpers -/

/-- Number of inner-frame positions scanned inside an `n`-bit input word. -/
@[expose] def innerLen (n : ℕ) : ℕ := n / 2 + 1

/-- Strict upper bound on the number of prefix tokens in any `n`-bit `encFormulaValue` word. -/
@[expose] def maxToks (n : ℕ) : ℕ := n / 10 + 1

/-- Log bound `K = Nat.size (maxToks n) - 1 = Nat.log 2 (maxToks n)`. -/
@[expose] def logMaxToks (n : ℕ) : ℕ := Nat.size (maxToks n) - 1

/-- Height `D = 4 * K + 2` of the fixed complete binary evaluation tree. -/
@[expose] def treeHeight (n : ℕ) : ℕ := 4 * logMaxToks n + 2

attribute [scoped grind =] innerLen maxToks treeHeight

/-- Logarithmic token-count bound `Nat.log 2 s ≤ logMaxToks n` from `s ≤ maxToks n`. -/
theorem log2_le_logMaxToks {n s : ℕ} (hs : s ≤ maxToks n) :
    Nat.log 2 s ≤ logMaxToks n :=
  (Nat.log_mono_right hs).trans
    (Nat.le_sub_one_of_lt (Nat.lt_size.mpr (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))))

/-! ### Prefix-token balance and syntax characterization -/

/-- Predicate recognizing leaf tokens (`.input` or `.const`). -/
@[expose, simp] def tokIsLeaf : FormulaToken → Bool
  | .input _ => true
  | .const _ => true
  | _ => false

/-- Predicate recognizing binary gate tokens (`.and` or `.or`). -/
@[expose, simp] def tokIsBin : FormulaToken → Bool
  | .and => true
  | .or => true
  | _ => false

/-- Non-negative shifted balance weight of a token: `2` for binary, `1` for `.not`, `0` for leaf. -/
@[expose] def tokBalWt (t : FormulaToken) : ℕ :=
  (tokIsBin t).toNat + (!(tokIsLeaf t)).toNat

private theorem tokBalWt_not : tokBalWt .not = 1 := rfl

/-- Sum of `tokBalWt` over a token list. -/
@[expose] def listBalSum (toks : List FormulaToken) : ℕ :=
  (toks.map tokBalWt).sum

/-- `listBalSum` on the empty list is `0`. -/
@[simp, scoped grind =] theorem listBalSum_nil : listBalSum [] = 0 := rfl

/-- `listBalSum` peels off the head token's weight. -/
@[simp, scoped grind =] theorem listBalSum_cons (t : FormulaToken) (ts : List FormulaToken) :
    listBalSum (t :: ts) = tokBalWt t + listBalSum ts := rfl

/-- `listBalSum` is additive over list concatenation. -/
@[simp, scoped grind =] theorem listBalSum_append (a b : List FormulaToken) :
    listBalSum (a ++ b) = listBalSum a + listBalSum b := by
  simp only [listBalSum, List.map_append, List.sum_append]

/-- Unified binary De Morgan gate constructor parameterized by `isOr : Bool`. -/
@[expose] def binGate {arity : ℕ} (isOr : Bool)
    (f0 f1 : Formula Boolean.signature arity) : Formula Boolean.signature arity :=
  if isOr then f0.or f1 else f0.and f1

/-- Prefix token stream of `binGate isOr f0 f1`. -/
@[simp] theorem tokens_binGate {arity : ℕ} (isOr : Bool)
    (f0 f1 : Formula Boolean.signature arity) :
    (binGate isOr f0 f1).tokens = (if isOr then .or else .and) :: (f0.tokens ++ f1.tokens) := by
  cases isOr <;> rfl

scoped grind_pattern FormulaValue.formula_tokens_pos => F.tokens.length

private theorem listBalSum_bin_cons {tok : FormulaToken} (hw : tokBalWt tok = 2)
    {t0 t1 : List FormulaToken}
    (h0 : listBalSum t0 + 1 = t0.length ∧
      ∀ u, 0 < u → u < t0.length → u ≤ listBalSum (t0.take u))
    (h1 : listBalSum t1 + 1 = t1.length ∧
      ∀ u, 0 < u → u < t1.length → u ≤ listBalSum (t1.take u)) :
    listBalSum (tok :: (t0 ++ t1)) + 1 = (tok :: (t0 ++ t1)).length ∧
      ∀ u, 0 < u → u < (tok :: (t0 ++ t1)).length →
        u ≤ listBalSum ((tok :: (t0 ++ t1)).take u) := by
  refine ⟨by grind, fun u hu hlt => ?_⟩
  cases u with
  | zero => omega
  | succ u' =>
    simp only [List.length_cons, List.length_append, List.take_succ_cons, listBalSum_cons] at hlt ⊢
    rcases Nat.eq_zero_or_pos u' with rfl | hu'
    · grind
    · by_cases hle : u' < t0.length
      · rw [List.take_append_of_le_length hle.le]; have := h0.2 u' hu' hle; omega
      · by_cases heq : u' = t0.length
        · subst heq; rw [List.take_append_of_le_length le_rfl, List.take_length]; omega
        · rw [List.take_append, listBalSum_append, List.take_of_length_le (by omega)]
          have := h1.2 (u' - t0.length) (by omega) (by omega); omega

/-- Every valid De Morgan formula's prefix tokens satisfy
`listBalSum F.tokens + 1 = F.tokens.length` and every strict nonempty prefix `take u` satisfies
`u ≤ listBalSum (take u)`. -/
theorem formula_tokens_balance {arity : ℕ} (F : Formula Boolean.signature arity) :
    listBalSum F.tokens + 1 = F.tokens.length ∧
      ∀ u, 0 < u → u < F.tokens.length → u ≤ listBalSum (F.tokens.take u) := by
  induction F with
  | input i => exact ⟨rfl, fun u hu hlt => by simp [Formula.tokens] at hlt; omega⟩
  | gate op args ih =>
    cases op with
    | const b => exact ⟨rfl, fun u hu hlt => by simp [Formula.tokens] at hlt; omega⟩
    | not =>
      obtain ⟨hsum0, hpre0⟩ := ih 0
      refine ⟨by simp only [Formula.tokens, listBalSum_cons, tokBalWt_not, List.length_cons]; omega,
        fun u hu hlt => ?_⟩
      cases u with
      | zero => omega
      | succ u' =>
        simp only [Formula.tokens, List.length_cons, List.take_succ_cons,
          listBalSum_cons, tokBalWt_not] at hlt ⊢
        rcases Nat.eq_zero_or_pos u' with rfl | hu'
        · simp
        · have := hpre0 u' hu' (by omega); omega
    | and => exact listBalSum_bin_cons (tok := .and) rfl (ih 0) (ih 1)
    | or => exact listBalSum_bin_cons (tok := .or) rfl (ih 0) (ih 1)

private theorem exists_bal_drop {ts : List FormulaToken} {ub : ℕ}
    (hub : ub ≤ ts.length) (hlt : listBalSum (ts.take ub) < ub) :
    ∃ j, 0 < j ∧ j ≤ ub ∧ listBalSum (ts.take j) + 1 = j := by
  have hdrop : ∃ j, j ≤ ub ∧ listBalSum (ts.take j) < j := ⟨ub, le_rfl, hlt⟩
  classical
  set j := Nat.find hdrop
  have hj : j ≤ ub ∧ listBalSum (ts.take j) < j := Nat.find_spec hdrop
  have hj_pos : 0 < j := Nat.pos_of_ne_zero fun h0 => by have := hj.2; simp [h0] at this
  have hj_prev : j - 1 ≤ listBalSum (ts.take (j - 1)) := by
    by_contra hbad; push Not at hbad
    exact Nat.find_min hdrop (show j - 1 < j by omega) ⟨by omega, hbad⟩
  have htj : ts.take j = ts.take (j - 1) ++ [ts[j - 1]'(by omega)] := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  have := congrArg listBalSum htj; simp only [listBalSum_append, listBalSum_cons, listBalSum_nil,
    add_zero] at this
  exact ⟨j, hj_pos, hj.1, by omega⟩

private theorem exists_bin_split {tok : FormulaToken} {ts : List FormulaToken}
    (hw : tokBalWt tok = 2)
    (hsum : listBalSum (tok :: ts) + 1 = ts.length + 1)
    (hpre : ∀ u, 0 < u → u < ts.length + 1 → u ≤ listBalSum ((tok :: ts).take u)) :
    ∃ k, 0 < k ∧ k < ts.length ∧
      listBalSum (ts.take k) + 1 = k ∧
      (∀ u, 0 < u → u < k → u ≤ listBalSum (ts.take u)) ∧
      listBalSum (ts.drop k) + 1 = (ts.drop k).length ∧
      (∀ u, 0 < u → u < (ts.drop k).length → u ≤ listBalSum ((ts.drop k).take u)) := by
  rw [listBalSum_cons, hw] at hsum
  have hex : ∃ k, 0 < k ∧ k ≤ ts.length ∧ listBalSum (ts.take k) + 1 = k :=
    exists_bal_drop le_rfl (by rw [List.take_length]; omega)
  classical
  set k := Nat.find hex
  have hk : 0 < k ∧ k ≤ ts.length ∧ listBalSum (ts.take k) + 1 = k := Nat.find_spec hex
  have hk_min : ∀ u, 0 < u → u < k → u ≤ listBalSum (ts.take u) := fun u hu hult => by
    by_contra hbad; push Not at hbad
    obtain ⟨j, hj_pos, hj_le, hj_sum⟩ := exists_bal_drop (by omega : u ≤ ts.length) hbad
    exact Nat.find_min hex (show j < k by omega) ⟨hj_pos, by omega, hj_sum⟩
  have hts_split := (List.take_append_drop k ts).symm
  have hs : listBalSum ts = listBalSum (ts.take k) + listBalSum (ts.drop k) := by
    conv_lhs => rw [hts_split, listBalSum_append]
  have hdrop_len : (ts.drop k).length = ts.length - k := List.length_drop
  refine ⟨k, hk.1, by omega, hk.2.2, hk_min, by omega, fun u hu hult => ?_⟩
  have hfull := hpre (1 + k + u) (by omega) (by omega)
  have htk : (tok :: ts).take (1 + k + u) = tok :: (ts.take k ++ (ts.drop k).take u) := by
    rw [show 1 + k + u = (k + u) + 1 by omega, List.take_succ_cons]
    congr 1
    conv_lhs => rw [hts_split, List.take_append]
    rw [List.length_take, Nat.min_eq_left hk.2.1,
      List.take_of_length_le (by simp), Nat.add_sub_cancel_left]
  rw [htk, listBalSum_cons, listBalSum_append, hw] at hfull
  omega

/-- Converse prefix-balance characterization: any list of valid prefix tokens satisfying the
arity-balance condition is `F.tokens` for some De Morgan formula `F`. -/
theorem exists_formula_of_balance {arity : ℕ} (toks : List FormulaToken)
    (hvar : ∀ t ∈ toks, ∀ i, t = .input i → i < arity)
    (hsum : listBalSum toks + 1 = toks.length)
    (hpre : ∀ u, 0 < u → u < toks.length → u ≤ listBalSum (toks.take u)) :
    ∃ F : Formula Boolean.signature arity, F.tokens = toks := by
  obtain ⟨m, hlen⟩ : ∃ m, toks.length = m := ⟨_, rfl⟩
  revert toks hvar hsum hpre hlen
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro toks hvar hsum hpre hlen
    cases toks with
    | nil => simp at hsum
    | cons t ts =>
      simp only [List.length_cons] at hlen hsum hpre
      have hleaf : tokBalWt t = 0 → ts = [] := fun hw =>
        List.eq_nil_of_length_eq_zero (by_contra fun hne => by
          have h1 := hpre 1 Nat.one_pos (by omega)
          simp only [List.take_succ_cons, List.take_zero, listBalSum_cons, listBalSum_nil, hw,
            add_zero] at h1
          omega)
      have hbin : tokBalWt t = 2 →
          ∃ F0 F1 : Formula Boolean.signature arity, F0.tokens ++ F1.tokens = ts := fun hw => by
        obtain ⟨k, _, hk_lt, hk_sum, hk_min, hdrop_sum, hdrop_pre⟩ :=
          exists_bin_split hw (by omega) (fun u hu hlt => hpre u hu (by omega))
        have htk_len : (ts.take k).length = k := by rw [List.length_take]; omega
        obtain ⟨F0, hF0⟩ := ih k (by omega) (ts.take k)
          (fun x hx => hvar x (List.mem_cons_of_mem _ (List.mem_of_mem_take hx)))
          (hk_sum.trans htk_len.symm)
          (fun u hu hult => by
            rw [htk_len] at hult
            rw [List.take_take, Nat.min_eq_left hult.le]
            exact hk_min u hu hult) htk_len
        obtain ⟨F1, hF1⟩ := ih (ts.drop k).length (by rw [List.length_drop]; omega) (ts.drop k)
          (fun x hx => hvar x (List.mem_cons_of_mem _ (List.mem_of_mem_drop hx)))
          hdrop_sum hdrop_pre rfl
        exact ⟨F0, F1, by rw [hF0, hF1, List.take_append_drop]⟩
      cases t with
      | input i =>
        exact ⟨.input ⟨i, hvar (.input i) List.mem_cons_self i rfl⟩,
          congrArg (FormulaToken.input i :: ·) (hleaf rfl).symm⟩
      | const b => exact ⟨Formula.const b, congrArg (FormulaToken.const b :: ·) (hleaf rfl).symm⟩
      | not =>
        rw [listBalSum_cons, tokBalWt_not] at hsum
        obtain ⟨F0, hF0⟩ := ih ts.length (by omega) ts
          (fun x hx => hvar x (List.mem_cons_of_mem _ hx)) (by omega) (fun u hu hult => by
            have h := hpre (u + 1) (by omega) (by omega)
            simp only [List.take_succ_cons, listBalSum_cons, tokBalWt_not] at h
            omega) rfl
        exact ⟨F0.not, by simp [Formula.tokens, Formula.not, hF0]⟩
      | and =>
        obtain ⟨F0, F1, hF⟩ := hbin rfl
        exact ⟨F0.and F1, by simpa [Formula.and, Formula.tokens] using hF⟩
      | or =>
        obtain ⟨F0, F1, hF⟩ := hbin rfl
        exact ⟨F0.or F1, by simpa [Formula.or, Formula.tokens] using hF⟩

/-! ### Subformula extraction and exclusive end-offset geometry -/

/-- Subtree rooted at token offset `u` inside `F.tokens` (for `u < F.tokens.length`), whose
tokens form the slice `[u, endTok F u)`. -/
@[expose] def subformulaAt {arity : ℕ} :
    (F : Formula Boolean.signature arity) → (u : ℕ) → Formula Boolean.signature arity
  | .input i, _ => .input i
  | .gate (.const b) _, _ => Formula.const b
  | .gate .not args, 0 => .gate .not args
  | .gate .not args, u + 1 => subformulaAt (args 0) u
  | .gate .and args, 0 => .gate .and args
  | .gate .and args, u + 1 =>
      if u < (args 0).tokens.length then subformulaAt (args 0) u
      else subformulaAt (args 1) (u - (args 0).tokens.length)
  | .gate .or args, 0 => .gate .or args
  | .gate .or args, u + 1 =>
      if u < (args 0).tokens.length then subformulaAt (args 0) u
      else subformulaAt (args 1) (u - (args 0).tokens.length)

/-- Exclusive token end offset `endTok F u = u + (subformulaAt F u).tokens.length`. -/
@[expose] def endTok {arity : ℕ} (F : Formula Boolean.signature arity) (u : ℕ) : ℕ :=
  u + (subformulaAt F u).tokens.length

attribute [scoped grind =] endTok

/-- Offset `0` selects the root formula `F`. -/
@[simp]
theorem subformulaAt_zero {arity : ℕ} (F : Formula Boolean.signature arity) :
    subformulaAt F 0 = F := by
  cases F with
  | input _ => rfl
  | gate op args =>
    cases op with
    | const b => dsimp only [subformulaAt, Formula.const]; congr 1; funext j; exact Fin.elim0 j
    | not | and | or => rfl

/-- Every subformula has strictly positive token span, so `u < endTok F u`. -/
theorem lt_endTok_self {arity : ℕ} (F : Formula Boolean.signature arity) (u : ℕ) :
    u < endTok F u := by
  have := FormulaValue.formula_tokens_pos (subformulaAt F u); grind

scoped grind_pattern lt_endTok_self => endTok F u

private theorem subformulaAt_binGate_succ {arity : ℕ} (isOr : Bool)
    (f0 f1 : Formula Boolean.signature arity) (u : ℕ) :
    subformulaAt (binGate isOr f0 f1) (u + 1) =
      if u < f0.tokens.length then subformulaAt f0 u
      else subformulaAt f1 (u - f0.tokens.length) := by
  cases isOr <;> rfl

private theorem drop_eq_subformulaAt_append {arity : ℕ} (F : Formula Boolean.signature arity) :
    ∀ u < F.tokens.length,
      ∃ suf : List FormulaToken, F.tokens.drop u = (subformulaAt F u).tokens ++ suf := by
  induction F with
  | input _ =>
    intro u hu
    obtain rfl : u = 0 := by simpa [Formula.tokens] using hu
    exact ⟨[], by simp [Formula.tokens]⟩
  | gate op args ih =>
    cases op with
    | const _ =>
      intro u hu
      obtain rfl : u = 0 := by simpa [Formula.tokens] using hu
      exact ⟨[], by simp [Formula.tokens]⟩
    | not =>
      rintro (_ | u) hu
      · exact ⟨[], by simp⟩
      · simp only [Formula.tokens, List.length_cons, List.drop_succ_cons, subformulaAt] at hu ⊢
        exact ih 0 u (by omega)
    | and | or =>
      rintro (_ | u) hu
      · exact ⟨[], by simp⟩
      · simp only [Formula.tokens, List.length_cons, List.length_append, List.drop_succ_cons,
          subformulaAt] at hu ⊢
        by_cases h0 : u < (args 0).tokens.length
        · obtain ⟨suf, hsuf⟩ := ih 0 u h0
          exact ⟨suf ++ (args 1).tokens, by
            simp only [h0, ↓reduceIte, List.drop_append_of_le_length h0.le, hsuf,
              List.append_assoc]⟩
        · obtain ⟨suf, hsuf⟩ := ih 1 (u - (args 0).tokens.length) (by omega)
          exact ⟨suf, by
            simp only [h0, ↓reduceIte, List.drop_append,
              List.drop_eq_nil_of_le (Nat.le_of_not_lt h0), List.nil_append, hsuf]⟩

/-- Upper bound `endTok F u ≤ F.tokens.length` for valid token index `u`. -/
theorem endTok_le_length {arity : ℕ} (F : Formula Boolean.signature arity)
    {u : ℕ} (hu : u < F.tokens.length) : endTok F u ≤ F.tokens.length := by
  obtain ⟨suf, hsuf⟩ := drop_eq_subformulaAt_append F u hu
  have hlen := congrArg List.length hsuf
  simp only [List.length_drop, List.length_append] at hlen
  grind

scoped grind_pattern endTok_le_length => endTok F u

/-- The prefix token slice `[u, endTok F u)` equals `(subformulaAt F u).tokens`. -/
theorem slice_eq_subformulaAt_tokens {arity : ℕ} (F : Formula Boolean.signature arity)
    {u : ℕ} (hu : u < F.tokens.length) :
    (F.tokens.drop u).take (endTok F u - u) = (subformulaAt F u).tokens := by
  obtain ⟨suf, hsuf⟩ := drop_eq_subformulaAt_append F u hu
  rw [hsuf, endTok, Nat.add_sub_cancel_left, List.take_left]

/-- The token at offset `u` equals the head token of `subformulaAt F u`. -/
theorem subformulaAt_head_tok {arity : ℕ} (F : Formula Boolean.signature arity)
    {u : ℕ} (hu : u < F.tokens.length) :
    F.tokens[u]'hu = (subformulaAt F u).tokens[0]'(FormulaValue.formula_tokens_pos _) := by
  obtain ⟨suf, hsuf⟩ := drop_eq_subformulaAt_append F u hu
  have h0 : 0 < (F.tokens.drop u).length := by rw [List.length_drop]; omega
  have hpos : 0 < (subformulaAt F u).tokens.length := FormulaValue.formula_tokens_pos _
  calc F.tokens[u]'hu = (F.tokens.drop u)[0]'h0 := by simp [List.getElem_drop]
    _ = ((subformulaAt F u).tokens ++ suf)[0]'(by rw [← hsuf]; exact h0) := by simp only [hsuf]
    _ = (subformulaAt F u).tokens[0]'hpos := List.getElem_append_left hpos

/-- `endTok F u` is the unique `e` where the slice balance drops to `-1` for the first time. -/
theorem isEndTok_iff {arity : ℕ} (F : Formula Boolean.signature arity)
    {u e : ℕ} (hu : u < F.tokens.length) :
    e = endTok F u ↔
      listBalSum ((F.tokens.drop u).take (e - u)) + 1 = e - u ∧
      ∀ w, u < w → w < e → w - u ≤ listBalSum ((F.tokens.drop u).take (w - u)) := by
  obtain ⟨hbal, hpre⟩ := formula_tokens_balance (subformulaAt F u)
  obtain ⟨suf, hsuf⟩ := drop_eq_subformulaAt_append F u hu
  constructor
  · rintro rfl
    rw [slice_eq_subformulaAt_tokens F hu, show endTok F u - u = (subformulaAt F u).tokens.length
      by grind]
    refine ⟨hbal, fun w huw hwe => ?_⟩
    rw [hsuf, List.take_append_of_le_length (by grind)]
    exact hpre (w - u) (by omega) (by grind)
  · rintro ⟨hebal, hepre⟩
    rcases le_or_gt e u with hle | hue
    · rw [Nat.sub_eq_zero_of_le hle, List.take_zero, listBalSum_nil] at hebal; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hpre (e - u) (by omega) (by grind)
      rw [hsuf, List.take_append_of_le_length (by grind)] at hebal
      omega
    · have h1 := hepre (endTok F u) (lt_endTok_self F u) hgt
      rw [slice_eq_subformulaAt_tokens F hu] at h1
      grind

/-- Ancestor characterization via prefix balance: `v < endTok F u` (in particular,
`u ≤ v < endTok F u` when `u ≤ v`) iff balance stays non-negative on every nonempty prefix of
`F.tokens.drop u` up through `v`. -/
theorem lt_endTok_iff {arity : ℕ} (F : Formula Boolean.signature arity)
    {u v : ℕ} (hu : u < F.tokens.length) :
    v < endTok F u ↔
      ∀ w, u < w → w ≤ v → w - u ≤ listBalSum ((F.tokens.drop u).take (w - u)) := by
  have hspec := (isEndTok_iff F hu).mp rfl
  refine ⟨fun hlt w huw hwv => hspec.2 w huw (lt_of_le_of_lt hwv hlt), fun hall => ?_⟩
  by_contra hge; push Not at hge
  have := hall (endTok F u) (lt_endTok_self F u) hge
  omega

private theorem subformulaAt_subformulaAt {arity : ℕ} (F : Formula Boolean.signature arity) :
    ∀ {u v : ℕ}, u < F.tokens.length → u ≤ v → v < endTok F u →
      subformulaAt F v = subformulaAt (subformulaAt F u) (v - u) := by
  induction F with
  | input _ =>
    intro u v hu _ hlt
    simp [Formula.tokens, endTok, subformulaAt] at hu hlt ⊢
  | gate op args ih =>
    cases op with
    | const _ =>
      intro u v hu _ hlt
      simp [Formula.tokens, endTok, subformulaAt, Formula.const] at hu hlt ⊢
    | not =>
      rintro (_ | u) (_ | v) hu huv hlt
      · simp
      · simp
      · omega
      · simp only [Formula.tokens, List.length_cons] at hu
        simp only [subformulaAt, endTok, Nat.succ_sub_succ_eq_sub] at hlt ⊢
        exact ih 0 (by omega) (by omega) (by dsimp only [endTok]; omega)
    | and | or =>
      rintro (_ | u) (_ | v) hu huv hlt
      · simp
      · simp
      · omega
      · simp only [Formula.tokens, List.length_cons, List.length_append] at hu
        simp only [subformulaAt, endTok, Nat.succ_sub_succ_eq_sub] at hlt ⊢
        by_cases hu0 : u < (args 0).tokens.length
        · have hv0 : v < (args 0).tokens.length := by
            have := endTok_le_length (args 0) hu0
            simp only [hu0, ↓reduceIte] at hlt
            dsimp only [endTok] at this
            omega
          simp only [hu0, hv0, ↓reduceIte] at hlt ⊢
          exact ih 0 hu0 (by omega) (by dsimp only [endTok]; omega)
        · have hv0 : ¬ (v < (args 0).tokens.length) := by omega
          simp only [hu0, hv0, ↓reduceIte] at hlt ⊢
          rw [← show v - (args 0).tokens.length - (u - (args 0).tokens.length) = v - u by omega]
          exact ih 1 (by omega) (by omega) (by dsimp only [endTok]; omega)

/-- Laminarity of subformula intervals: `u ≤ v < endTok F u` implies `endTok F v ≤ endTok F u`. -/
theorem subformulaAt_laminar {arity : ℕ} (F : Formula Boolean.signature arity)
    {u v : ℕ} (hu : u < F.tokens.length) (huv : u ≤ v) (hlt : v < endTok F u) :
    endTok F v ≤ endTok F u := by
  have hsub := subformulaAt_subformulaAt F hu huv hlt
  have hle := endTok_le_length (subformulaAt F u) (u := v - u) (by grind)
  grind

/-- Child offset and end-offset equations for a `.not` subformula at `u`. -/
theorem subformulaAt_not_child {arity : ℕ} (F : Formula Boolean.signature arity)
    {u : ℕ} (hu : u < F.tokens.length) {f0 : Formula Boolean.signature arity}
    (h : subformulaAt F u = f0.not) :
    u + 1 < F.tokens.length ∧ subformulaAt F (u + 1) = f0 ∧ endTok F (u + 1) = endTok F u := by
  have hend_u : endTok F u = u + 1 + f0.tokens.length := by
    simp only [endTok, h, Formula.not, Formula.tokens, List.length_cons,
      Matrix.cons_val_fin_one]
    omega
  have h1 : subformulaAt F (u + 1) = f0 := by
    rw [subformulaAt_subformulaAt F hu (by omega : u ≤ u + 1) (by grind),
      show u + 1 - u = 1 by omega, h]
    simp [Formula.not, subformulaAt]
  exact ⟨by grind, h1, by grind⟩

/-- Child offsets, subformulas, and interval bounds for a binary (`binGate`) subformula at `u`. -/
theorem subformulaAt_bin_children {arity : ℕ} (F : Formula Boolean.signature arity)
    {u : ℕ} (hu : u < F.tokens.length) {isOr : Bool}
    {f0 f1 : Formula Boolean.signature arity}
    (h : subformulaAt F u = binGate isOr f0 f1) :
    let l := u + 1
    let r := u + 1 + f0.tokens.length
    l < F.tokens.length ∧ r < F.tokens.length ∧
    subformulaAt F l = f0 ∧ endTok F l = r ∧
    subformulaAt F r = f1 ∧ endTok F r = endTok F u ∧
    endTok F u = u + 1 + f0.tokens.length + f1.tokens.length := by
  dsimp only
  have hend_u : endTok F u = u + 1 + f0.tokens.length + f1.tokens.length := by
    simp only [endTok, h, tokens_binGate, List.length_cons, List.length_append]
    omega
  have hsubL : subformulaAt F (u + 1) = f0 := by
    rw [subformulaAt_subformulaAt F hu (by omega : u ≤ u + 1) (by grind),
      show u + 1 - u = 1 by omega, h, subformulaAt_binGate_succ,
      ite_eq_left (FormulaValue.formula_tokens_pos f0), subformulaAt_zero]
  have hsubR : subformulaAt F (u + 1 + f0.tokens.length) = f1 := by
    rw [subformulaAt_subformulaAt F hu (by omega : u ≤ u + 1 + f0.tokens.length) (by grind),
      show u + 1 + f0.tokens.length - u = f0.tokens.length + 1 by omega, h,
      subformulaAt_binGate_succ, ite_eq_right (lt_irrefl _), Nat.sub_self, subformulaAt_zero]
  exact ⟨by grind, by grind, hsubL, by grind, hsubR, by grind, hend_u⟩

end Cslib.Circuits.Boolean.UniformNCFormulaBalance
