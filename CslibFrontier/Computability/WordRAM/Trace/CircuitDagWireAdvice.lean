/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WireExprSupport
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import CslibFrontier.Tactic.StrideOmega

/-!
# The advice substitution of the memory checker as an arithmetic description

`Probe.adviceTraceCheck a w n advice` runs the sorting memory checker `Probe.traceCheck` after one
two-constant substitution. The substitution builds every timestamped record from a raw probe row
(`Probe.recordSources`: the address twice, the row number, the tag, the word and a blank initial
word), where the raw rows are the blank padding rows and one write row per advice entry
(`Probe.adviceRows`), followed by the live rows (`Probe.prefixSources`).

A circuit DAG stores this substitution as one `SubstExpr` of fixed shape:
`DagWires.adviceSubstExpr` is `DagWires.recordExpr` followed (`SubstExpr.bind`) by
`DagWires.advicePrefixExpr`. Its shape does not depend on the number of live rows or advice
entries. They enter only through numerals, and the advice addresses and values through the two
lists that `SubstExpr.adv` nodes read. The `len` and `base` arguments of
`DagWires.advicePrefixExpr` select a slice of those lists, which `SubstExpr.eval_adv_slice`
evaluates. `DagWires.adviceSubstSliceExpr` is the substitution for any such slice, and
`DagWires.adviceSubstExpr` is the slice of the whole lists (`advice.length` and `0`).

## Main definitions

* `DagWires.recordExpr`: the record wiring `Probe.recordSources`.
* `DagWires.advicePrefixExpr`: the padding, advice and live rows.
* `DagWires.adviceSubstSliceExpr`: the same substitution, reading a slice of the advice lists.
* `DagWires.adviceSubstExpr`: the substitution of `Probe.adviceTraceCheck`.
* `DagWires.adviceSubstSliceSources`: the substitution of a slice as a map to the input wires of
  the live rows and constants.

## Main results

* `DagWires.eval_recordExpr`: `DagWires.recordExpr` evaluates to `Probe.recordSources`.
* `DagWires.eval_adviceSubstExpr`: `DagWires.adviceSubstExpr` evaluates to the substitution of
  `Probe.adviceTraceCheck`.
* `DagWires.adviceSubstSliceExpr_inl_lt`: whatever the slice, the substitution reads only input
  wires of the live rows.
* `DagWires.eval_adviceSubstSliceExpr`: `DagWires.adviceSubstSliceExpr` evaluates to
  `DagWires.adviceSubstSliceSources`.
* `DagWires.adviceSubstSliceSources_full`: on the whole advice lists, `adviceSubstSliceSources` is
  the substitution of `Probe.adviceTraceCheck`.
* `DagWires.adviceSubstSliceExpr_eval_eq_of_covered`: if the record of an output lies before the
  advice rows, after them, or at an advice entry inside a slice, the substitution of that slice
  agrees there with the substitution of the whole lists.
* `DagWires.adviceSubstSliceExpr_eval_eq_of_not_advice_row`: if the record of an output lies before
  or after the advice rows, any two slices agree there.
* `DagWires.adviceSubstSliceExpr_eval_diff_inr`: where two slices disagree, both give constants.
* `DagWires.exists_adviceSubstSliceExpr_eval_eq_inr`: if `1 ≤ Nat.clog 2 (adviceLen + n)`, then
  for each bit `b` and each `q`, records `2 * q` and `2 * q + 1` contain an output that every
  slice evaluates to the constant `b`.
* `DagWires.exists_adviceSubstSliceExpr_eval_eq_inl`: for every `j`, every input wire of raw row
  `j` is read by some output of the record built from that row.
* `DagWires.adviceSubstExpr_nil_inputImage_bounds`: without advice, if a record row plus `2 + a`
  fits in `c` raw rows, the input image of a range of input wires lies within `c` record rows
  before and one after the raw rows holding them.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagWires

open Circuits Circuits.Boolean WireExpr

/-- `Probe.recordSources d a w`: each timestamped record reads the address, tag and word of its
raw probe row, and gets its row number and a blank initial word as constants. -/
def recordExpr (d a w : ℕ) : SubstExpr :=
  let RW := (a + d) + ((a + (w + w)) + 1)
  let raw := (a + w) + 1
  .cond RW a (.inp (digits RW (affine raw 1) idE))
    (.cond RW d (.bit (divE RW) (d - 1) (modE RW))
      (.cond RW 1 (.inp (digits RW (affine raw 0) (affine 0 0)))
        (.cond RW a (.inp (digits RW (affine raw 1) idE))
          (.cond RW w (.inp (digits RW (affine raw (1 + a)) idE))
            (.const false)))))

/-- The raw rows in front of the live rows: `Z` blank read rows, then `len` write rows with the
bits of an address and a value, then the live rows. Write row `q` reads entry `q` of the advice
lists from the slices `addrs` and `vals`, which start at entry `base`. -/
def advicePrefixExpr (a w Z len base : ℕ) (addrs vals : List ℕ) : SubstExpr :=
  let raw := (a + w) + 1
  .cond 0 ((Z + len) * raw)
    (.cond 0 (Z * raw) (.const false)
      (.cond raw 1 (.const true)
        (.cond raw a (.adv base addrs (divE raw) (a - 1) (modE raw))
          (.adv base vals (divE raw) (w - 1) (modE raw)))))
    (.inp idE)

/-- The substitution of `Probe.adviceTraceCheck` for `adviceLen` advice entries and `n` live
rows, with the advice addresses and values read from the slices `addrs` and `vals`, which start
at entry `base`. Moving the slice changes only `base`, `addrs` and `vals`. -/
def adviceSubstSliceExpr (a w adviceLen n base : ℕ) (addrs vals : List ℕ) : SubstExpr :=
  let d := Nat.clog 2 (adviceLen + n)
  .bind (recordExpr d a w)
    (advicePrefixExpr a w (2 ^ d - (adviceLen + n)) adviceLen base addrs vals)

/-- The substitution of `Probe.adviceTraceCheck a w n advice`: the full slice. -/
def adviceSubstExpr {a w : ℕ} (n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) : SubstExpr :=
  adviceSubstSliceExpr a w advice.length n 0 (advice.map (·.1.val)) (advice.map (·.2.val))

/-- `adviceSubstSliceExpr` is non-degenerate. -/
theorem nondeg_adviceSubstSliceExpr (a w adviceLen n base : ℕ) (addrs vals : List ℕ) :
    (adviceSubstSliceExpr a w adviceLen n base addrs vals).Nondeg := by
  simp [adviceSubstSliceExpr, recordExpr, advicePrefixExpr, SubstExpr.Nondeg, Nondeg]

/-- `adviceSubstSliceExpr` has fanout at most four times the record width. -/
theorem fanout_adviceSubstSliceExpr (a w adviceLen n base : ℕ) (addrs vals : List ℕ) :
    (adviceSubstSliceExpr a w adviceLen n base addrs vals).fanout ≤
      4 * ((a + Nat.clog 2 (adviceLen + n)) + ((a + (w + w)) + 1)) := by
  simp only [adviceSubstSliceExpr, advicePrefixExpr, recordExpr, SubstExpr.fanout, fanout]
  split_ifs <;> omega

/-- `recordExpr d a w` describes the record wiring `Probe.recordSources d a w`. -/
theorem eval_recordExpr (d a w : ℕ)
    (j : Fin (BitonicSort.arity d * ((a + d) + ((a + (w + w)) + 1)))) :
    (recordExpr d a w).eval j = (Probe.recordSources d a w j).map Fin.val id := by
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hk := k.isLt
  rw [Probe.recordSources_apply, finProdFinEquiv_apply_val]
  simp (disch := omega) only [recordExpr, SubstExpr.eval_cond_add_mul, SubstExpr.eval_inp,
    SubstExpr.eval_bit, SubstExpr.eval_const, eval_digits_add_mul, eval_affine, zero_mul,
    one_mul, add_zero, zero_add]
  split_ifs <;> first | rfl | (congr 1; omega) | (congr 2; omega)

private theorem probeBits_blank {a w : ℕ} (b : Fin ((a + w) + 1)) :
    Probe.probeBits (a := a) (w := w) false 0 0 b = false := by
  refine Fin.cases rfl (fun b => ?_) b
  refine Fin.addCases (fun s => ?_) (fun s => ?_) b <;>
    simp [Probe.probeBits, BitString.highBits_apply_testBit (Nat.two_pow_pos _)]

private theorem adviceRows_get_of_lt {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (n : ℕ) (i : Fin (Probe.adviceRows advice n).length)
    (h : (i : ℕ) < 2 ^ Nat.clog 2 (advice.length + n) - (advice.length + n)) :
    (Probe.adviceRows advice n).get i = Probe.probeBits false 0 0 := by
  rw [List.get_eq_getElem]
  simp [Probe.adviceRows, Probe.paddedAdviceRows, h]

private theorem adviceRows_get_of_le {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (n : ℕ) (i : Fin (Probe.adviceRows advice n).length)
    (h : 2 ^ Nat.clog 2 (advice.length + n) - (advice.length + n) ≤ i)
    (hq : (i : ℕ) - (2 ^ Nat.clog 2 (advice.length + n) - (advice.length + n)) < advice.length) :
    (Probe.adviceRows advice n).get i =
      Probe.probeBits true advice[(i : ℕ) - (2 ^ Nat.clog 2 (advice.length + n) -
        (advice.length + n))].1 advice[(i : ℕ) - (2 ^ Nat.clog 2 (advice.length + n) -
        (advice.length + n))].2 := by
  rw [List.get_eq_getElem]
  simp [Probe.adviceRows, Probe.paddedAdviceRows, List.getElem_append, Nat.not_lt.2 h]

private theorem eval_advicePrefixExpr {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (n : ℕ) (p : Fin (2 ^ Nat.clog 2 (advice.length + n) * ((a + w) + 1))) :
    (advicePrefixExpr a w (2 ^ Nat.clog 2 (advice.length + n) - (advice.length + n))
        advice.length 0 (advice.map (·.1.val)) (advice.map (·.2.val))).eval p =
      (Probe.prefixSources (Probe.adviceRows advice n) (Probe.length_adviceRows_add advice n)
        p).map Fin.val id := by
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [Probe.prefixSources, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
    Function.comp_apply, finProdFinEquiv_apply_val, advicePrefixExpr]
  have hL : (Probe.adviceRows advice n).length =
      2 ^ Nat.clog 2 (advice.length + n) - (advice.length + n) + advice.length := by
    simp [Probe.adviceRows, Probe.paddedAdviceRows]
  rw [show (i : ℕ) = (Fin.cast (Probe.length_adviceRows_add advice n).symm i : ℕ) from rfl]
  generalize Fin.cast (Probe.length_adviceRows_add advice n).symm i = I
  have hget₁ := adviceRows_get_of_lt advice n
  have hget₂ := adviceRows_get_of_le advice n
  generalize 2 ^ Nat.clog 2 (advice.length + n) - (advice.length + n) = Z at hL hget₁ hget₂ ⊢
  refine Fin.addCases (fun i₀ => ?_) (fun i₁ => ?_) I
  swap
  · rw [Fin.append_right, Fin.val_natAdd, show (b : ℕ) + (a + w + 1) *
      ((Probe.adviceRows advice n).length + i₁) = (Z + advice.length) * (a + w + 1) +
        (b + (a + w + 1) * i₁) by rw [hL]; ring, SubstExpr.eval_cond_zero_add]
    simp only [SubstExpr.eval_inp, eval_affine, Sum.map_inl, finProdFinEquiv_apply_val]
    congr 1
    ring
  rw [Fin.append_left, Fin.val_castAdd,
    SubstExpr.eval_cond_zero_of_lt (hL ▸ (finProdFinEquiv (i₀, b)).isLt)]
  by_cases hz : (i₀ : ℕ) < Z
  · have hblank : b.val + (a + w + 1) * i₀.val < Z * (a + w + 1) :=
      (finProdFinEquiv ((⟨i₀, hz⟩ : Fin Z), b)).isLt
    rw [SubstExpr.eval_cond_zero_of_lt hblank, hget₁ i₀ hz, probeBits_blank]
    rfl
  obtain ⟨q, hq'⟩ : ∃ q, (i₀ : ℕ) = Z + q := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  have hq : q < advice.length := by
    have := i₀.isLt
    omega
  rw [hget₂ i₀ (by omega) (by omega)]
  simp only [hq', Nat.add_sub_cancel_left]
  rw [show (b : ℕ) + (a + w + 1) * (Z + q) = Z * (a + w + 1) + (b + (a + w + 1) * q) by ring,
    SubstExpr.eval_cond_zero_add]
  refine Fin.cases ?_ (fun b => Fin.addCases (fun s => ?_) (fun s => ?_) b) b
  all_goals
    simp (disch := omega) only [SubstExpr.eval_cond_add_mul, ite_eq_left, ite_eq_right,
      Fin.val_zero, Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd, Probe.probeBits,
      Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, SubstExpr.eval_const,
      SubstExpr.eval_adv, eval_digits_add_mul, Sum.map_inr, id_eq]
  all_goals simp [eval_affine, BitString.highBits_apply_testBit advice[q].1.isLt,
    BitString.highBits_apply_testBit advice[q].2.isLt, Fin.val_rev, Nat.sub_sub, Nat.add_comm,
    List.getD_eq_getElem?_getD, hq]

/-- `adviceSubstExpr n advice` describes the substitution of `Probe.adviceTraceCheck`: each
timestamped record reads its raw row from the padding and advice rows or from the live input. -/
theorem eval_adviceSubstExpr {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) (n : ℕ)
    (j : Fin (BitonicSort.arity (Nat.clog 2 (advice.length + n)) *
      ((a + Nat.clog 2 (advice.length + n)) + ((a + (w + w)) + 1)))) :
    (adviceSubstExpr n advice).eval j =
      ((Probe.recordSources (Nat.clog 2 (advice.length + n)) a w j).elim
        (Probe.prefixSources (Probe.adviceRows advice n) (Probe.length_adviceRows_add advice n))
        Sum.inr).map Fin.val id := by
  rw [adviceSubstExpr, adviceSubstSliceExpr, SubstExpr.eval_bind, eval_recordExpr]
  rcases Probe.recordSources (Nat.clog 2 (advice.length + n)) a w j with p | b
  · exact eval_advicePrefixExpr advice n p
  · rfl

/-- Every input wire read by `adviceSubstSliceExpr` at a record wire lies among the `n` live rows,
whatever the slice. -/
theorem adviceSubstSliceExpr_inl_lt (a w adviceLen n base : ℕ) (addrs vals : List ℕ) (o : ℕ)
    (ho : o < BitonicSort.arity (Nat.clog 2 (adviceLen + n)) *
      ((a + Nat.clog 2 (adviceLen + n)) + ((a + (w + w)) + 1)))
    (p : ℕ) (he : (adviceSubstSliceExpr a w adviceLen n base addrs vals).eval o = .inl p) :
    p < n * ((a + w) + 1) := by
  set d := Nat.clog 2 (adviceLen + n)
  simp only [adviceSubstSliceExpr, SubstExpr.eval_bind] at he
  have hev := eval_recordExpr d a w ⟨o, ho⟩
  rcases hsrc : Probe.recordSources d a w ⟨o, ho⟩ with x | b <;>
    simp only [hsrc, Sum.map_inl, Sum.map_inr] at hev <;> rw [hev] at he
  · have hpow : adviceLen + n ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
    have hx := x.isLt
    simp only [Sum.elim_inl, advicePrefixExpr, SubstExpr.eval_cond, Nat.mod_zero] at he
    split_ifs at he <;> simp only [SubstExpr.eval_const, SubstExpr.eval_adv, SubstExpr.eval_inp,
      eval_affine, Sum.inl.injEq, reduceCtorEq] at he
    have hmul : (2 ^ d - (adviceLen + n) + adviceLen) * (a + w + 1) + n * (a + w + 1) =
        2 ^ d * (a + w + 1) := by
      rw [← Nat.add_mul, show 2 ^ d - (adviceLen + n) + adviceLen + n = 2 ^ d by omega]
    dsimp only [d] at hmul hx
    omega
  · cases he

/-- The substitution `adviceSubstSliceExpr` as a map from the record wires to the input wires of
the `n` live rows (`adviceSubstSliceExpr_inl_lt`) and constants. -/
def adviceSubstSliceSources (a w adviceLen n base : ℕ) (addrs vals : List ℕ)
    (o : Fin (BitonicSort.arity (Nat.clog 2 (adviceLen + n)) *
      ((a + Nat.clog 2 (adviceLen + n)) + ((a + (w + w)) + 1)))) :
    Fin (n * ((a + w) + 1)) ⊕ Bool :=
  match he : (adviceSubstSliceExpr a w adviceLen n base addrs vals).eval o with
  | .inl p => .inl ⟨p, adviceSubstSliceExpr_inl_lt a w adviceLen n base addrs vals o o.isLt p he⟩
  | .inr b => .inr b

/-- `adviceSubstSliceExpr` evaluates to `adviceSubstSliceSources`. -/
theorem eval_adviceSubstSliceExpr (a w adviceLen n base : ℕ) (addrs vals : List ℕ)
    (o : Fin (BitonicSort.arity (Nat.clog 2 (adviceLen + n)) *
      ((a + Nat.clog 2 (adviceLen + n)) + ((a + (w + w)) + 1)))) :
    (adviceSubstSliceExpr a w adviceLen n base addrs vals).eval o =
      (adviceSubstSliceSources a w adviceLen n base addrs vals o).map Fin.val id := by
  unfold adviceSubstSliceSources
  split <;> simp_all

/-- On the whole advice lists, `adviceSubstSliceSources` is the substitution of
`Probe.adviceTraceCheck a w n advice`. -/
theorem adviceSubstSliceSources_full {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (n : ℕ) :
    adviceSubstSliceSources a w advice.length n 0 (advice.map (·.1.val)) (advice.map (·.2.val)) =
      fun j => (Probe.recordSources (Nat.clog 2 (advice.length + n)) a w j).elim
        (Probe.prefixSources (Probe.adviceRows advice n) (Probe.length_adviceRows_add advice n))
        Sum.inr := by
  funext j
  refine Sum.map_injective.2 ⟨Fin.val_injective, Function.injective_id⟩ ?_
  rw [← eval_adviceSubstSliceExpr]
  exact eval_adviceSubstExpr advice n j

/-! ### Moving the slice -/

private theorem recordExpr_inl_div {d a w o p : ℕ} (he : (recordExpr d a w).eval o = .inl p) :
    p / ((a + w) + 1) = o / ((a + d) + ((a + (w + w)) + 1)) := by
  dsimp only [recordExpr] at he
  set RW := (a + d) + ((a + (w + w)) + 1)
  set raw := (a + w) + 1
  have hmod : o % RW < RW := Nat.mod_lt o (by omega)
  rw [← Nat.mod_add_div o RW] at he
  simp (disch := omega) only [SubstExpr.eval_cond_add_mul, SubstExpr.eval_inp,
    SubstExpr.eval_bit, SubstExpr.eval_const, eval_digits_add_mul, eval_affine, one_mul,
    zero_mul] at he
  split_ifs at he <;> cases he <;> stride_omega

/-- Two slices can differ only where output `o` reads an advice address or value of the raw row
`o / RW`. A relation that holds on those reads, and on equal values, holds at `o`. -/
private theorem adviceSubstSliceExpr_eval_rel {a w adviceLen n base₁ base₂ o : ℕ}
    {addrs₁ vals₁ addrs₂ vals₂ : List ℕ} (R : ℕ ⊕ Bool → ℕ ⊕ Bool → Prop)
    (same : ∀ x, R x x)
    (read :
      let d := Nat.clog 2 (adviceLen + n)
      let RW := (a + d) + ((a + (w + w)) + 1)
      let Z := 2 ^ d - (adviceLen + n)
      let row := o / RW
      Z ≤ row → row < Z + adviceLen →
      ∀ (f : WireExpr) (c : ℕ) (g : WireExpr) (j : ℕ), f.eval j = row - Z →
        R ((SubstExpr.adv base₁ addrs₁ f c g).eval j) ((SubstExpr.adv base₂ addrs₂ f c g).eval j) ∧
        R ((SubstExpr.adv base₁ vals₁ f c g).eval j) ((SubstExpr.adv base₂ vals₂ f c g).eval j)) :
    R ((adviceSubstSliceExpr a w adviceLen n base₁ addrs₁ vals₁).eval o)
      ((adviceSubstSliceExpr a w adviceLen n base₂ addrs₂ vals₂).eval o) := by
  set d := Nat.clog 2 (adviceLen + n)
  set RW := (a + d) + ((a + (w + w)) + 1)
  set raw := (a + w) + 1
  set Z := 2 ^ d - (adviceLen + n)
  have hraw : 0 < raw := Nat.succ_pos _
  simp only [adviceSubstSliceExpr, SubstExpr.eval_bind]
  cases hr : (recordExpr d a w).eval o with
  | inr b => exact same _
  | inl p =>
    have hdiv : p / raw = o / RW := recordExpr_inl_div hr
    simp only [Sum.elim_inl, advicePrefixExpr, SubstExpr.eval_cond 0, Nat.mod_zero]
    split_ifs with h₁ h₂
    · exact same _
    · have hlo : Z ≤ o / RW := hdiv ▸ (Nat.le_div_iff_mul_le hraw).2 (le_of_not_gt h₂)
      have hhi : o / RW < Z + adviceLen := hdiv ▸ (Nat.div_lt_iff_lt_mul hraw).2 h₁
      set j := p - Z * raw
      have idx (b : ℕ) (hb : b < raw) :
          (divE raw).eval (b + raw * (j / raw)) = o / RW - Z := by
        rw [divE, eval_digits_add_mul hb]
        simp only [eval_affine, zero_mul, one_mul, Nat.add_zero, j, Nat.mul_comm Z raw,
          Nat.sub_mul_div, hdiv]
      have hj := Nat.mod_lt j hraw
      rw [← Nat.mod_add_div j raw]
      dsimp only [raw] at hj ⊢
      simp (disch := omega) only [SubstExpr.eval_cond_add_mul]
      split_ifs
      · exact same _
      · exact (read hlo hhi _ _ _ _ (idx _ (by omega))).1
      · exact (read hlo hhi _ _ _ _ (idx _ (by omega))).2
    · exact same _

/-- Let `d = Nat.clog 2 (adviceLen + n)`, let `RW = (a + d) + ((a + (w + w)) + 1)` be the record
width and `Z = 2 ^ d - (adviceLen + n)` the number of padding rows. Output `o` belongs to record
`o / RW`, whose input wires all lie in raw row `o / RW`. If that row lies before the advice rows
(`o / RW < Z`), after them (`Z + adviceLen ≤ o / RW`), or at an advice entry `o / RW - Z` in
`[base, base + len)`, then output `o` is the same whether the substitution reads the whole advice
lists or their slice of length `len` from `base`. -/
theorem adviceSubstSliceExpr_eval_eq_of_covered {a w adviceLen n base len o : ℕ}
    {addrs vals : List ℕ}
    (hcov :
      let d := Nat.clog 2 (adviceLen + n)
      let RW := (a + d) + ((a + (w + w)) + 1)
      let Z := 2 ^ d - (adviceLen + n)
      let row := o / RW
      row < Z ∨ Z + adviceLen ≤ row ∨ (base ≤ row - Z ∧ row - Z < base + len)) :
    (adviceSubstSliceExpr a w adviceLen n base
        ((addrs.drop base).take len) ((vals.drop base).take len)).eval o =
      (adviceSubstSliceExpr a w adviceLen n 0 addrs vals).eval o := by
  refine adviceSubstSliceExpr_eval_rel Eq (fun _ => rfl) ?_
  intro d RW Z row hlo hhi f c g j hj
  have hidx := (hcov.resolve_left (not_lt.mpr hlo)).resolve_left (not_le.mpr hhi)
  rw [← hj] at hidx
  exact ⟨SubstExpr.eval_adv_slice hidx.1 hidx.2, SubstExpr.eval_adv_slice hidx.1 hidx.2⟩

/-- With `d`, `RW` and `Z` as in `adviceSubstSliceExpr_eval_eq_of_covered`, an output `o` whose
record `o / RW` lies before the advice rows (`o / RW < Z`) or after them
(`Z + adviceLen ≤ o / RW`) is the same for any two slices. -/
theorem adviceSubstSliceExpr_eval_eq_of_not_advice_row {a w adviceLen n base₁ base₂ o : ℕ}
    {addrs₁ vals₁ addrs₂ vals₂ : List ℕ}
    (hout :
      let d := Nat.clog 2 (adviceLen + n)
      let RW := (a + d) + ((a + (w + w)) + 1)
      let Z := 2 ^ d - (adviceLen + n)
      let row := o / RW
      row < Z ∨ Z + adviceLen ≤ row) :
    (adviceSubstSliceExpr a w adviceLen n base₁ addrs₁ vals₁).eval o =
      (adviceSubstSliceExpr a w adviceLen n base₂ addrs₂ vals₂).eval o := by
  refine adviceSubstSliceExpr_eval_rel Eq (fun _ => rfl) ?_
  intro _ _ _ _ hlo hhi
  exact hout.elim (fun h => absurd hlo (not_le.mpr h)) fun h => absurd h (not_le.mpr hhi)

/-- If two slices give different values at output `o`, both values are constants. -/
theorem adviceSubstSliceExpr_eval_diff_inr {a w adviceLen n base₁ base₂ o : ℕ}
    {addrs₁ vals₁ addrs₂ vals₂ : List ℕ}
    (hne : (adviceSubstSliceExpr a w adviceLen n base₁ addrs₁ vals₁).eval o ≠
      (adviceSubstSliceExpr a w adviceLen n base₂ addrs₂ vals₂).eval o) :
    (∃ b₁, (adviceSubstSliceExpr a w adviceLen n base₁ addrs₁ vals₁).eval o = .inr b₁) ∧
      ∃ b₂, (adviceSubstSliceExpr a w adviceLen n base₂ addrs₂ vals₂).eval o = .inr b₂ := by
  refine adviceSubstSliceExpr_eval_rel
    (fun x y => x ≠ y → (∃ b, x = .inr b) ∧ ∃ b, y = .inr b) (fun _ h => (h rfl).elim) ?_ hne
  intro _ _ _ _ _ _ _ _ _ _ _
  exact ⟨fun _ => ⟨⟨_, rfl⟩, _, rfl⟩, fun _ => ⟨⟨_, rfl⟩, _, rfl⟩⟩

/-- Let `d = Nat.clog 2 (adviceLen + n)` and let `RW = (a + d) + ((a + (w + w)) + 1)` be the
record width. If `1 ≤ d`, then for each bit `b` and each `q`, records `2 * q` and `2 * q + 1`
contain an output, the low bit of the row number of record `2 * q + b.toNat`, that every slice
evaluates to the constant `b`. -/
theorem exists_adviceSubstSliceExpr_eval_eq_inr {a w adviceLen n : ℕ}
    (hd : 1 ≤ Nat.clog 2 (adviceLen + n)) (b : Bool) (q : ℕ) :
    let d := Nat.clog 2 (adviceLen + n)
    let RW := (a + d) + ((a + (w + w)) + 1)
    ∃ u, 2 * q * RW ≤ u ∧ u < (2 * q + 2) * RW ∧
      ∀ base addrs vals,
        (adviceSubstSliceExpr a w adviceLen n base addrs vals).eval u = .inr b := by
  intro d RW
  have hrow : 2 * q + b.toNat < 2 * q + 2 := by cases b <;> simp
  refine ⟨a + (d - 1) + RW * (2 * q + b.toNat), ?_, ?_, fun base addrs vals => ?_⟩
  · rw [Nat.mul_comm _ RW]
    exact (Nat.mul_le_mul_left RW (Nat.le_add_right _ _)).trans (Nat.le_add_left ..)
  · rw [Nat.mul_comm _ RW]
    calc a + (d - 1) + RW * (2 * q + b.toNat) < RW * (2 * q + b.toNat + 1) := by
          rw [Nat.mul_succ]
          omega
      _ ≤ RW * (2 * q + 2) := Nat.mul_le_mul_left RW hrow
  · simp (disch := omega) only [d, RW, adviceSubstSliceExpr, recordExpr, SubstExpr.eval_bind,
      SubstExpr.eval_cond_add_mul, SubstExpr.eval_bit, eval_digits_add_mul, eval_affine]
    cases b <;> simp [Nat.lt_of_succ_le hd]

/-- Let `d = Nat.clog 2 (adviceLen + n)` and let `RW = (a + d) + ((a + (w + w)) + 1)` be the
record width. Record `Z + adviceLen + j`, after the `Z = 2 ^ d - (adviceLen + n)` padding rows and
the advice rows, is built from raw row `j`, for every `j`: each input wire
`col + ((a + w) + 1) * j` of that row is read by some output of the record, in every slice. -/
theorem exists_adviceSubstSliceExpr_eval_eq_inl {a w adviceLen n col : ℕ} (hcol : col < (a + w) + 1)
    (j : ℕ) :
    let d := Nat.clog 2 (adviceLen + n)
    let RW := (a + d) + ((a + (w + w)) + 1)
    ∃ rcol < RW, ∀ base addrs vals,
      (adviceSubstSliceExpr a w adviceLen n base addrs vals).eval
          (rcol + RW * (2 ^ d - (adviceLen + n) + adviceLen + j)) =
        .inl (col + ((a + w) + 1) * j) := by
  intro d RW
  have live (Z base : ℕ) (addrs vals : List ℕ) (k : ℕ) :
      (advicePrefixExpr a w Z adviceLen base addrs vals).eval
        ((a + w + 1) * (Z + adviceLen + j) + k) = .inl (k + (a + w + 1) * j) := by
    rw [show (a + w + 1) * (Z + adviceLen + j) + k =
      (Z + adviceLen) * (a + w + 1) + (k + (a + w + 1) * j) by ring,
      advicePrefixExpr, SubstExpr.eval_cond_zero_add]
    simp
  rcases Nat.lt_or_ge col (1 + a) with hc | hc
  · rcases Nat.eq_zero_or_pos col with rfl | hc0
    · refine ⟨a + d, by omega, fun base addrs vals => ?_⟩
      simp (disch := omega) only [RW, d, adviceSubstSliceExpr, recordExpr, SubstExpr.eval_bind,
        SubstExpr.eval_cond_add_mul, SubstExpr.eval_inp, eval_digits, eval_affine]
      simpa using live _ base addrs vals 0
    · refine ⟨col - 1, by omega, fun base addrs vals => ?_⟩
      simp (disch := omega) only [RW, d, adviceSubstSliceExpr, recordExpr, SubstExpr.eval_bind,
        SubstExpr.eval_cond_add_mul, SubstExpr.eval_inp, eval_digits_add_mul, eval_affine,
        show col - 1 < a by omega, ite_true, Sum.elim_inl]
      rw [Nat.add_assoc, live]
      congr 1
      omega
  · refine ⟨a + d + 1 + a + (col - 1 - a), by omega, fun base addrs vals => ?_⟩
    simp (disch := omega) only [RW, d, adviceSubstSliceExpr, recordExpr, SubstExpr.eval_bind,
      SubstExpr.eval_cond_add_mul, SubstExpr.eval_inp, eval_digits_add_mul, eval_affine]
    split_ifs <;> try omega
    simp only [Sum.elim_inl, Nat.one_mul, Nat.add_zero]
    rw [Nat.add_assoc, live]
    congr 1
    omega

/-! ### Input images without advice -/

-- A nonempty input image comes from a nonempty interval and lies in `[lower, upper)`.
private def ImageBounds (lo hi lower upper : ℕ) (r : ℕ × ℕ) : Prop :=
  r.1 < r.2 → lo < hi ∧ lower ≤ r.1 ∧ r.2 ≤ upper

private theorem ImageBounds.union {lo hi lower left right : ℕ} {x y : ℕ × ℕ}
    (hx : ImageBounds lo hi lower left x) (hy : ImageBounds lo hi lower right y) :
    ImageBounds lo hi lower (max left right) (intervalUnion x y) := by
  unfold ImageBounds intervalUnion at *; split_ifs <;> omega

private theorem ImageBounds.shift {lo hi lower upper : ℕ} {x : ℕ × ℕ}
    (hx : ImageBounds lo hi lower upper x) (c : ℕ) :
    ImageBounds lo hi lower (c + upper) (shiftInterval c x) := by
  unfold ImageBounds shiftInterval at *; split <;> omega

-- The records reading raw rows `[lo, hi)` lie in record rows `(lo - (2 + a + RW)) / raw` up to
-- `(hi + raw - 1) / raw`, the left end loosened by the columns before the address.
private theorem recordExpr_inputImage_bounds (d a w m lo hi : ℕ) :
    let RW := (a + d) + ((a + (w + w)) + 1)
    let raw := (a + w) + 1
    ImageBounds lo hi (((lo - (2 + a + RW)) / raw) * RW)
      ((a + d + 1 + a) + ((hi + raw - 1) / raw) * RW)
      ((recordExpr d a w).inputImage m lo hi) := by
  intro RW raw
  set lower := ((lo - (2 + a + RW)) / raw) * RW
  set upper := ((hi + raw - 1) / raw) * RW
  have hdig (m b : ℕ) (loE : WireExpr) (hb : b ≤ 1 + a) (hrb : loE.rangeBound RW ≤ RW + 1) :
      ImageBounds lo hi lower upper ((digits RW (affine raw b) loE).inputImage m lo hi) := by
    have hne : ¬ (RW = 0 ∨ raw = 0) := by omega
    simp only [ImageBounds, WireExpr.inputImage, WireExpr.digitsAffineImage, hne, ↓reduceIte]
    split_ifs <;> try omega
    exact fun _ => ⟨by omega, Nat.mul_le_mul_right RW (Nat.div_le_div_right (by omega)),
      (Nat.min_le_right _ _).trans (Nat.mul_le_mul_right RW (Nat.div_le_div_right (by omega)))⟩
  have addr (m : ℕ) := hdig m 1 idE (by omega) (by simp [WireExpr.rangeBound])
  have flag (m : ℕ) := hdig m 0 (affine 0 0) (by omega) (by simp [WireExpr.rangeBound])
  have value (m : ℕ) := hdig m (1 + a) idE le_rfl (by simp [WireExpr.rangeBound])
  have empty : ImageBounds lo hi lower upper (0, 0) := fun h => absurd h (Nat.lt_irrefl _)
  simp only [recordExpr, SubstExpr.inputImage]
  simp only [show (a + d) + ((a + (w + w)) + 1) = RW from rfl, show (a + w) + 1 = raw from rfl]
  rw [show shiftInterval w (0, 0) = (0, 0) by simp [shiftInterval]]
  have payload := (flag (m - a - d)).union
    (((addr (m - a - d - 1)).union (((value (m - a - d - 1 - a)).union empty).shift a)).shift 1)
  have recBounds := (addr m).union ((empty.union (payload.shift d)).shift a)
  intro h; obtain ⟨hne, hlo, hhi⟩ := recBounds h; exact ⟨hne, hlo, by omega⟩

/-- Let `d = Nat.clog 2 n`, let `RW = (a + d) + ((a + (w + w)) + 1)` be the record width and
`raw = (a + w) + 1` the raw row width, and suppose `2 + a + RW ≤ c * raw`. Without advice, the
records reading input wires in `[lo, hi)`, that is raw rows `lo / raw` up to `(hi - 1) / raw`, lie
in record rows `Z + lo / raw - c` up to `Z + (hi + raw - 1) / raw + 1`, after the
`Z = 2 ^ d - n` padding rows. -/
theorem adviceSubstExpr_nil_inputImage_bounds {a w n m lo hi c : ℕ}
    (hle : 2 + a + ((a + Nat.clog 2 n) + ((a + (w + w)) + 1)) ≤ c * ((a + w) + 1)) :
    let d := Nat.clog 2 n
    let RW := (a + d) + ((a + (w + w)) + 1)
    let raw := (a + w) + 1
    let Z := 2 ^ d - n
    let r := (adviceSubstExpr (a := a) (w := w) n []).inputImage m lo hi
    r.1 < r.2 →
      (Z + lo / raw - c) * RW ≤ r.1 ∧ r.2 ≤ (Z + (hi + raw - 1) / raw + 1) * RW := by
  intro d RW raw Z r hne
  have hraw : 0 < raw := by omega
  have hle' : 2 + a + RW ≤ c * raw := hle
  set r1 := (advicePrefixExpr a w Z 0 0 [] []).inputImage ((recordExpr d a w).rangeBound m) lo hi
  have hr : r = (recordExpr d a w).inputImage m r1.1 r1.2 := by
    simp [r, r1, adviceSubstExpr, adviceSubstSliceExpr, SubstExpr.inputImage, d, Z]
  rw [hr] at hne ⊢
  obtain ⟨h₁, hl, hr⟩ := recordExpr_inputImage_bounds d a w m r1.1 r1.2 hne
  have hpre : Z * raw + lo ≤ r1.1 ∧ r1.2 ≤ Z * raw + hi := by
    revert h₁
    simp only [r1, raw, advicePrefixExpr, Nat.add_zero, SubstExpr.inputImage, shiftInterval, le_rfl,
      ↓reduceIte, intervalUnion, WireExpr.inputImage, Nat.one_ne_zero, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one]
    split_ifs <;> omega
  constructor
  · refine (Nat.mul_le_mul_right RW ((Nat.le_div_iff_mul_le hraw).2 ?_)).trans hl
    have hmul : (Z + lo / raw) * raw ≤ r1.1 := by
      rw [Nat.add_mul]
      exact (Nat.add_le_add_left (Nat.div_mul_le_self lo raw) _).trans hpre.1
    rw [Nat.sub_mul]; omega
  · have hdiv : (r1.2 + raw - 1) / raw ≤ Z + (hi + raw - 1) / raw := by
      rw [← Nat.mul_add_div hraw]
      exact Nat.div_le_div_right (by rw [Nat.mul_comm raw]; omega)
    refine hr.trans ?_
    rw [Nat.succ_mul, Nat.add_comm _ RW]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right RW hdiv)

end Cslib.WordRAM.RegisterTrace.Compiler.DagWires
