/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Arithmetic wire maps and substitutions

`WireExpr.eval` maps a wire index to an input index by affine arithmetic, mixed-radix
selection, branching, composition or lookup. A table acts as the identity past its end.
At radix zero the quotient is zero and the remainder is the original index.

`SubstExpr.eval` can also produce a Boolean constant, including a bit of a stored
advice slice. Indices below the slice base select its first word by truncated subtraction.
Reading past the end returns the default word zero.

For either language, `cands` lists possible sources below the bound, with possible
repetitions and extraneous candidates. Filtering and removing duplicates gives
`preimages`. Under `Nondeg`, `fanout` bounds the list length independently of the
target index and search limit.

## Main results

* `WireExpr.mem_preimages`, `SubstExpr.mem_preimages`: membership characterizations.
* `WireExpr.length_preimages_le`, `SubstExpr.length_preimages_le`: the structural bounds.
* `WireExpr.length_preimages_le_one`: injective maps have at most one preimage.
* `WireExpr.injOn_eval_of_wiring`: a description that agrees with an injective wiring is
  injective on its outputs.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

/-! ### Wire expressions -/

/-- Descriptions of maps `ℕ → ℕ` built from affine maps, digit splits, range splits, composition
and tables. -/
inductive WireExpr where
  /-- `j ↦ a * j + b`. -/
  | affine (a b : ℕ)
  /-- `j ↦ hi (j / R) + lo (j % R)`. -/
  | digits (R : ℕ) (hi lo : WireExpr)
  /-- `j ↦ if j % R < c then lo j else hi (j - c)`. -/
  | cond (R c : ℕ) (lo hi : WireExpr)
  /-- `j ↦ f (g j)`. -/
  | comp (f g : WireExpr)
  /-- `j ↦ l[j]`, and `j ↦ j` past the end of `l`. -/
  | table (l : List ℕ)
  deriving DecidableEq, Inhabited

namespace WireExpr

/-- The map described by a wire expression. -/
def eval : WireExpr → ℕ → ℕ
  | affine a b, j => a * j + b
  | digits R hi lo, j => hi.eval (j / R) + lo.eval (j % R)
  | cond R c lo hi, j => if j % R < c then lo.eval j else hi.eval (j - c)
  | comp f g, j => f.eval (g.eval j)
  | table l, j => l.getD j j

/-- The identity map. -/
abbrev idE : WireExpr := affine 1 0

/-- Translation by `b`. -/
abbrev shiftE (b : ℕ) : WireExpr := affine 1 b

/-- `j ↦ j / R`. -/
abbrev divE (R : ℕ) : WireExpr := digits R idE (affine 0 0)

/-- `j ↦ j % R`. -/
abbrev modE (R : ℕ) : WireExpr := digits R (affine 0 0) idE

/-! #### Evaluation lemmas -/

@[simp] theorem eval_affine (a b j : ℕ) : (affine a b).eval j = a * j + b := rfl

@[simp] theorem eval_comp (f g : WireExpr) (j : ℕ) : (comp f g).eval j = f.eval (g.eval j) := rfl

theorem eval_digits (R : ℕ) (hi lo : WireExpr) (j : ℕ) :
    (digits R hi lo).eval j = hi.eval (j / R) + lo.eval (j % R) := rfl

theorem eval_cond (R c : ℕ) (lo hi : WireExpr) (j : ℕ) :
    (cond R c lo hi).eval j = if j % R < c then lo.eval j else hi.eval (j - c) := rfl

theorem eval_table (l : List ℕ) (j : ℕ) : (table l).eval j = l.getD j j := rfl

/-- A digit split evaluated at mixed-radix digits `s < R` and `q`. -/
theorem eval_digits_add_mul {R s : ℕ} (hs : s < R) (q : ℕ) (hi lo : WireExpr) :
    (digits R hi lo).eval (s + R * q) = hi.eval q + lo.eval s := by
  have hR : 0 < R := by omega
  rw [eval_digits, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hs, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

/-- A range split below its threshold. -/
theorem eval_cond_zero_of_lt {c j : ℕ} (h : j < c) (lo hi : WireExpr) :
    (cond 0 c lo hi).eval j = lo.eval j := by
  rw [eval_cond, Nat.mod_zero, ite_eq_left h]

/-- A range split past its threshold. -/
theorem eval_cond_zero_add (c i : ℕ) (lo hi : WireExpr) :
    (cond 0 c lo hi).eval (c + i) = hi.eval i := by
  rw [eval_cond, Nat.mod_zero, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A low-digit split below its threshold. -/
theorem eval_cond_of_lt {R c s : ℕ} (hs : s < c) (q : ℕ) (lo hi : WireExpr) :
    (cond R c lo hi).eval (s + R * q) = lo.eval (s + R * q) := by
  rw [eval_cond, Nat.add_mul_mod_self_left, ite_eq_left ((Nat.mod_le s R).trans_lt hs)]

/-- A low-digit split past its threshold. -/
theorem eval_cond_add {R c s : ℕ} (hR : c + s < R) (q : ℕ) (lo hi : WireExpr) :
    (cond R c lo hi).eval (c + s + R * q) = hi.eval (s + R * q) := by
  rw [eval_cond, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR, ite_eq_right (by omega)]
  congr 1
  omega

/-! #### Range bounds -/

/-- A strict upper bound for the values at arguments below `n`. -/
def rangeBound : WireExpr → ℕ → ℕ
  | affine a b, n => a * n + b + 1
  | digits R hi lo, n => hi.rangeBound n + lo.rangeBound (max R n)
  | cond _ _ lo hi, n => max (lo.rangeBound n) (hi.rangeBound n)
  | comp f g, n => f.rangeBound (g.rangeBound n)
  | table l, n => l.sum + n + 1

/-- Values at arguments below `n` are below `rangeBound`. -/
theorem eval_lt_rangeBound : ∀ (f : WireExpr) {n j : ℕ}, j < n → f.eval j < f.rangeBound n
  | affine a b, n, j, h => by
    simp only [eval_affine, rangeBound]
    have := Nat.mul_le_mul_left a h.le
    omega
  | digits R hi lo, n, j, h => by
    rw [eval_digits, rangeBound]
    have h₁ := eval_lt_rangeBound hi (n := n) (lt_of_le_of_lt (Nat.div_le_self j R) h)
    have h₂ : j % R < max R n := by
      rcases Nat.eq_zero_or_pos R with hR | hR
      · subst hR; rw [Nat.mod_zero]; omega
      · exact lt_of_lt_of_le (Nat.mod_lt j hR) (le_max_left _ _)
    have := eval_lt_rangeBound lo h₂
    omega
  | cond R c lo hi, n, j, h => by
    rw [eval_cond, rangeBound]
    split_ifs
    · exact lt_of_lt_of_le (eval_lt_rangeBound lo h) (le_max_left _ _)
    · exact lt_of_lt_of_le (eval_lt_rangeBound hi (by omega)) (le_max_right _ _)
  | comp f g, n, j, h => eval_lt_rangeBound f (eval_lt_rangeBound g h)
  | table l, n, j, h => by
    rw [eval_table, rangeBound]
    by_cases hj : j < l.length
    · rw [List.getD_eq_getElem _ _ hj]
      have := List.le_sum_of_mem (List.getElem_mem hj)
      omega
    · rw [List.getD_eq_default _ _ (by omega)]
      omega

/-! #### Preimages -/

/-- Candidate preimages of `y` among the arguments below `n`: a list containing all of them. -/
def cands : WireExpr → ℕ → ℕ → List ℕ
  | affine a b, y, n =>
    if a = 0 then (if y = b then List.range n else [])
    else if b ≤ y ∧ (y - b) % a = 0 then [(y - b) / a] else []
  | digits R hi lo, y, n =>
    if R = 0 then lo.cands (y - hi.eval 0) n
    else (List.range R).flatMap fun s => (hi.cands (y - lo.eval s) n).map (· * R + s)
  | cond _ c lo hi, y, n => lo.cands y n ++ (hi.cands y n).map (· + c)
  | comp f g, y, n => (f.cands y (g.rangeBound n)).flatMap fun z => g.cands z n
  | table l, y, _ => (List.range l.length).filter (fun i => l.getD i i = y) ++ [y]

/-- Every preimage below `n` is a candidate. -/
theorem mem_cands : ∀ (f : WireExpr) {y n j : ℕ}, j < n → f.eval j = y → j ∈ f.cands y n
  | affine a b, y, n, j, h, he => by
    simp only [eval_affine] at he
    subst he
    simp only [cands]
    split_ifs with ha hy
    · simpa using h
    · simp [ha] at hy
    · simp only [List.mem_singleton]
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]
    · rename_i hc
      exact absurd ⟨by omega, by simp⟩ hc
  | digits R hi lo, y, n, j, h, he => by
    rw [eval_digits] at he
    simp only [cands]
    split_ifs with hR
    · subst hR
      rw [Nat.div_zero] at he
      rw [Nat.mod_zero] at he
      exact mem_cands lo h (by omega)
    · refine List.mem_flatMap.2 ⟨j % R, List.mem_range.2 (Nat.mod_lt j (by omega)), ?_⟩
      refine List.mem_map.2 ⟨j / R, mem_cands hi (lt_of_le_of_lt (Nat.div_le_self j R) h)
        (by omega), Nat.div_add_mod' j R⟩
  | cond R c lo hi, y, n, j, h, he => by
    rw [eval_cond] at he
    simp only [cands, List.mem_append, List.mem_map]
    split_ifs at he with hc
    · exact Or.inl (mem_cands lo h he)
    · have hj : c ≤ j := le_trans (by omega) (Nat.mod_le j R)
      exact Or.inr ⟨j - c, mem_cands hi (by omega) he, by omega⟩
  | comp f g, y, n, j, h, he => by
    simp only [cands, List.mem_flatMap]
    exact ⟨g.eval j, mem_cands f (eval_lt_rangeBound g h) he, mem_cands g h rfl⟩
  | table l, y, n, j, h, he => by
    rw [eval_table] at he
    simp only [cands, List.mem_append, List.mem_filter, List.mem_range, List.mem_singleton]
    by_cases hj : j < l.length
    · exact Or.inl ⟨hj, by simpa using he⟩
    · rw [List.getD_eq_default _ _ (by omega)] at he
      exact Or.inr he

/-- The arguments below `n` mapped to `y`, without repetition. -/
def preimages (f : WireExpr) (y n : ℕ) : List ℕ :=
  ((f.cands y n).filter fun j => decide (j < n ∧ f.eval j = y)).dedup

/-- **Preimage enumeration.** -/
theorem mem_preimages {f : WireExpr} {y n j : ℕ} :
    j ∈ f.preimages y n ↔ j < n ∧ f.eval j = y := by
  simp only [preimages, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_cands f h.1 h.2, h⟩⟩

theorem nodup_preimages (f : WireExpr) (y n : ℕ) : (f.preimages y n).Nodup :=
  List.nodup_dedup _

/-- Descriptions whose inverted affine pieces have positive slope. Only the pieces whose
preimages are enumerated matter: the low part of a digit split is evaluated, not inverted. -/
def Nondeg : WireExpr → Prop
  | affine a _ => 0 < a
  | digits R hi lo => (R = 0 → lo.Nondeg) ∧ (R ≠ 0 → hi.Nondeg)
  | cond _ _ lo hi => lo.Nondeg ∧ hi.Nondeg
  | comp f g => f.Nondeg ∧ g.Nondeg
  | table _ => True

/-- The structural bound on the number of preimages. -/
def fanout : WireExpr → ℕ
  | affine .. => 1
  | digits R hi lo => if R = 0 then lo.fanout else R * hi.fanout
  | cond _ _ lo hi => lo.fanout + hi.fanout
  | comp f g => f.fanout * g.fanout
  | table l => l.length + 1

/-- The fanout is positive, also for degenerate descriptions. -/
theorem fanout_pos : ∀ f : WireExpr, 0 < f.fanout
  | affine .. => Nat.one_pos
  | digits R hi lo => by
    simp only [fanout]
    split_ifs with hR
    · exact fanout_pos lo
    · exact Nat.mul_pos (Nat.pos_of_ne_zero hR) (fanout_pos hi)
  | cond _ _ lo hi => Nat.add_pos_left (fanout_pos lo) _
  | comp f g => Nat.mul_pos (fanout_pos f) (fanout_pos g)
  | table l => Nat.succ_pos _

/-- The candidate list of a non-degenerate description has at most `fanout` entries. -/
theorem length_cands_le : ∀ (f : WireExpr), f.Nondeg → ∀ y n, (f.cands y n).length ≤ f.fanout
  | affine a b, h, y, n => by
    simp only [Nondeg] at h
    simp only [cands, fanout, ite_eq_right (Nat.pos_iff_ne_zero.1 h)]
    split_ifs <;> simp
  | digits R hi lo, h, y, n => by
    simp only [cands, fanout]
    split_ifs with hR
    · exact length_cands_le lo (h.1 hR) _ _
    · refine (List.length_flatMap_le (k := hi.fanout) fun s _ => ?_).trans (by simp)
      rw [List.length_map]
      exact length_cands_le hi (h.2 hR) _ _
  | cond R c lo hi, h, y, n => by
    simp only [cands, fanout, List.length_append, List.length_map]
    exact Nat.add_le_add (length_cands_le lo h.1 _ _) (length_cands_le hi h.2 _ _)
  | comp f g, h, y, n => by
    simp only [cands, fanout]
    exact (List.length_flatMap_le fun z _ => length_cands_le g h.2 z n).trans
      (Nat.mul_le_mul_right _ (length_cands_le f h.1 _ _))
  | table l, _, y, n => by
    simp only [cands, fanout, List.length_append, List.length_singleton]
    exact Nat.add_le_add_right ((List.length_filter_le _ _).trans (by simp)) 1

/-- **Structural preimage bound.** A non-degenerate description has at most `fanout` preimages
of any value, below any bound. -/
theorem length_preimages_le {f : WireExpr} (hf : f.Nondeg) (y n : ℕ) :
    (f.preimages y n).length ≤ f.fanout :=
  (List.dedup_sublist _).length_le.trans ((List.length_filter_le _ _).trans
    (length_cands_le f hf y n))

/-- A description injective below `n` has at most one preimage below `n`. -/
theorem length_preimages_le_one {f : WireExpr} {n : ℕ}
    (hf : ∀ i < n, ∀ j < n, f.eval i = f.eval j → i = j) (y : ℕ) :
    (f.preimages y n).length ≤ 1 := by
  have key : ∀ a ∈ f.preimages y n, ∀ b ∈ f.preimages y n, a = b := fun a ha b hb => by
    rw [mem_preimages] at ha hb
    exact hf a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  have hn := nodup_preimages f y n
  rcases hl : f.preimages y n with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp
  · simp
  · rw [hl] at hn key
    exact absurd (key a (by simp) b (by simp) ▸ List.mem_cons_self) (List.nodup_cons.1 hn).1

/-- A description that agrees with an injective wiring `wire : Fin m → Fin n` on its `m` outputs is
injective there. -/
theorem injOn_eval_of_wiring {m n : ℕ} {f : WireExpr} {wire : Fin m → Fin n}
    (eval : ∀ j : Fin m, f.eval j = (wire j).val) (hinj : Function.Injective wire) :
    Set.InjOn f.eval (Set.Iio m) := by
  intro a ha b hb hab
  have h : wire ⟨a, ha⟩ = wire ⟨b, hb⟩ :=
    Fin.ext ((eval ⟨a, ha⟩).symm.trans (hab.trans (eval ⟨b, hb⟩)))
  exact congrArg Fin.val (hinj h)

end WireExpr

/-! ### Substitution expressions -/

/-- Descriptions of maps `ℕ → ℕ ⊕ Bool`: each output reads an input (`.inl`) or a constant
(`.inr`). -/
inductive SubstExpr where
  /-- `j ↦ .inl (f j)`. -/
  | inp (f : WireExpr)
  /-- `j ↦ .inr b`. -/
  | const (b : Bool)
  /-- `j ↦ .inr ((f j).testBit (c - g j))`; `highBits c' z i` is this bit with `c = c' - 1`. -/
  | bit (f : WireExpr) (c : ℕ) (g : WireExpr)
  /-- `j ↦ .inr ((slice[f j - base]).testBit (c - g j))`, a bit of a stored word: `slice` is the
  part of an advice word list starting at index `base` (words past its end are `0`). -/
  | adv (base : ℕ) (slice : List ℕ) (f : WireExpr) (c : ℕ) (g : WireExpr)
  /-- `j ↦ .inr ((f j).testBit (g j))`: LSB-first bit extraction. -/
  | bitLsb (f g : WireExpr)
  /-- `j ↦ .inr ((slice[f j - base]).testBit (g j))`: LSB-first bit of a stored word. -/
  | advLsb (base : ℕ) (slice : List ℕ) (f g : WireExpr)
  /-- `j ↦ if j % R < c then lo j else hi (j - c)`. -/
  | cond (R c : ℕ) (lo hi : SubstExpr)
  /-- `j ↦ t p` when `s j = .inl p`, and the constant of `s j` otherwise: `t` after `s`. -/
  | bind (s t : SubstExpr)
  deriving DecidableEq, Inhabited

namespace SubstExpr

/-- The map described by a substitution expression. -/
def eval : SubstExpr → ℕ → ℕ ⊕ Bool
  | inp f, j => .inl (f.eval j)
  | const b, _ => .inr b
  | bit f c g, j => .inr ((f.eval j).testBit (c - g.eval j))
  | adv base sl f c g, j => .inr ((sl.getD (f.eval j - base) 0).testBit (c - g.eval j))
  | bitLsb f g, j => .inr ((f.eval j).testBit (g.eval j))
  | advLsb base sl f g, j => .inr ((sl.getD (f.eval j - base) 0).testBit (g.eval j))
  | cond R c lo hi, j => if j % R < c then lo.eval j else hi.eval (j - c)
  | bind s t, j => (s.eval j).elim t.eval .inr

/-- `t` after the wire map `g`. -/
abbrev comp (t : SubstExpr) (g : WireExpr) : SubstExpr := bind (inp g) t

@[simp] theorem eval_inp (f : WireExpr) (j : ℕ) : (inp f).eval j = .inl (f.eval j) := rfl

@[simp] theorem eval_const (b : Bool) (j : ℕ) : (const b).eval j = .inr b := rfl

@[simp] theorem eval_bit (f : WireExpr) (c : ℕ) (g : WireExpr) (j : ℕ) :
    (bit f c g).eval j = .inr ((f.eval j).testBit (c - g.eval j)) := rfl

@[simp] theorem eval_adv (base : ℕ) (sl : List ℕ) (f : WireExpr) (c : ℕ) (g : WireExpr)
    (j : ℕ) : (adv base sl f c g).eval j =
      .inr ((sl.getD (f.eval j - base) 0).testBit (c - g.eval j)) := rfl

@[simp] theorem eval_bitLsb (f g : WireExpr) (j : ℕ) :
    (bitLsb f g).eval j = .inr ((f.eval j).testBit (g.eval j)) := rfl

@[simp] theorem eval_advLsb (base : ℕ) (sl : List ℕ) (f g : WireExpr) (j : ℕ) :
    (advLsb base sl f g).eval j =
      .inr ((sl.getD (f.eval j - base) 0).testBit (g.eval j)) := rfl

theorem eval_cond (R c : ℕ) (lo hi : SubstExpr) (j : ℕ) :
    (cond R c lo hi).eval j = if j % R < c then lo.eval j else hi.eval (j - c) := rfl

theorem eval_bind (s t : SubstExpr) (j : ℕ) : (bind s t).eval j = (s.eval j).elim t.eval .inr :=
  rfl

@[simp] theorem eval_comp (t : SubstExpr) (g : WireExpr) (j : ℕ) :
    (comp t g).eval j = t.eval (g.eval j) := rfl

/-- A range split below its threshold. -/
theorem eval_cond_zero_of_lt {c j : ℕ} (h : j < c) (lo hi : SubstExpr) :
    (cond 0 c lo hi).eval j = lo.eval j := by
  rw [eval_cond, Nat.mod_zero, ite_eq_left h]

/-- A range split past its threshold. -/
theorem eval_cond_zero_add (c i : ℕ) (lo hi : SubstExpr) :
    (cond 0 c lo hi).eval (c + i) = hi.eval i := by
  rw [eval_cond, Nat.mod_zero, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A low-digit split below its threshold. -/
theorem eval_cond_of_lt {R c s : ℕ} (hs : s < c) (q : ℕ) (lo hi : SubstExpr) :
    (cond R c lo hi).eval (s + R * q) = lo.eval (s + R * q) := by
  rw [eval_cond, Nat.add_mul_mod_self_left, ite_eq_left ((Nat.mod_le s R).trans_lt hs)]

/-- A low-digit split past its threshold. -/
theorem eval_cond_add {R c s : ℕ} (hR : c + s < R) (q : ℕ) (lo hi : SubstExpr) :
    (cond R c lo hi).eval (c + s + R * q) = hi.eval (s + R * q) := by
  rw [eval_cond, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR, ite_eq_right (by omega)]
  congr 1
  omega

/-- A low-digit split at mixed-radix digits `col < R` and `row`. Unlike `eval_cond_of_lt` and
`eval_cond_add`, both branches keep the row digit apart, so nested splits rewrite by `simp`. -/
theorem eval_cond_add_mul {R c col row : ℕ} (hcol : col < R) (lo hi : SubstExpr) :
    (cond R c lo hi).eval (col + R * row) =
      if col < c then lo.eval (col + R * row) else hi.eval (col - c + R * row) := by
  rw [eval_cond, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcol]
  split
  · rfl
  · congr 1
    omega

/-- An advice node may read a slice `(full.drop base).take len` of its word list instead of the
whole list, at every argument whose word index lies in the slice. -/
theorem eval_adv_slice {base len : ℕ} {full : List ℕ} {f : WireExpr} {c : ℕ} {g : WireExpr}
    {j : ℕ} (h₁ : base ≤ f.eval j) (h₂ : f.eval j < base + len) :
    (adv base ((full.drop base).take len) f c g).eval j = (adv 0 full f c g).eval j := by
  rw [eval_adv, eval_adv, Nat.sub_zero,
    List.getD_take_drop full base (by omega : f.eval j - base < len), Nat.add_sub_of_le h₁]

/-- A strict upper bound for the inputs read at arguments below `n`. -/
def rangeBound : SubstExpr → ℕ → ℕ
  | inp f, n => f.rangeBound n
  | const _, _ | bit .., _ | adv .., _ | bitLsb .., _ | advLsb .., _ => 0
  | cond _ _ lo hi, n => max (lo.rangeBound n) (hi.rangeBound n)
  | bind s t, n => t.rangeBound (s.rangeBound n)

/-- Inputs read at arguments below `n` are below `rangeBound`. -/
theorem lt_rangeBound : ∀ (s : SubstExpr) {n j p : ℕ}, j < n → s.eval j = .inl p →
    p < s.rangeBound n
  | inp f, n, j, p, h, he => by
    cases he
    exact f.eval_lt_rangeBound h
  | const _, _, _, _, _, he | bit .., _, _, _, _, he | adv .., _, _, _, _, he
  | bitLsb .., _, _, _, _, he | advLsb .., _, _, _, _, he => by cases he
  | cond R c lo hi, n, j, p, h, he => by
    rw [eval_cond] at he
    rw [rangeBound]
    split_ifs at he
    · exact lt_of_lt_of_le (lt_rangeBound lo h he) (le_max_left _ _)
    · exact lt_of_lt_of_le (lt_rangeBound hi (by omega) he) (le_max_right _ _)
  | bind s t, n, j, p, h, he => by
    rw [eval_bind] at he
    rcases hs : s.eval j with q | b <;> rw [hs] at he
    · exact lt_rangeBound t (lt_rangeBound s h hs) he
    · cases he

/-- Candidate arguments below `n` reading input `y`: a list containing all of them. -/
def cands : SubstExpr → ℕ → ℕ → List ℕ
  | inp f, y, n => f.cands y n
  | const _, _, _ | bit .., _, _ | adv .., _, _ | bitLsb .., _, _ | advLsb .., _, _ => []
  | cond _ c lo hi, y, n => lo.cands y n ++ (hi.cands y n).map (· + c)
  | bind s t, y, n => (t.cands y (s.rangeBound n)).flatMap fun p => s.cands p n

/-- Every argument below `n` reading input `y` is a candidate. -/
theorem mem_cands : ∀ (s : SubstExpr) {y n j : ℕ}, j < n → s.eval j = .inl y → j ∈ s.cands y n
  | inp f, y, n, j, h, he => by
    cases he
    exact f.mem_cands h rfl
  | const _, _, _, _, _, he | bit .., _, _, _, _, he | adv .., _, _, _, _, he
  | bitLsb .., _, _, _, _, he | advLsb .., _, _, _, _, he => by cases he
  | cond R c lo hi, y, n, j, h, he => by
    rw [eval_cond] at he
    simp only [cands, List.mem_append, List.mem_map]
    split_ifs at he with hc
    · exact Or.inl (mem_cands lo h he)
    · have hj : c ≤ j := le_trans (by omega) (Nat.mod_le j R)
      exact Or.inr ⟨j - c, mem_cands hi (by omega) he, by omega⟩
  | bind s t, y, n, j, h, he => by
    rw [eval_bind] at he
    simp only [cands, List.mem_flatMap]
    rcases hs : s.eval j with p | b <;> rw [hs] at he
    · exact ⟨p, mem_cands t (lt_rangeBound s h hs) he, mem_cands s h hs⟩
    · cases he

/-- The arguments below `n` reading input `y`, without repetition. -/
def preimages (s : SubstExpr) (y n : ℕ) : List ℕ :=
  ((s.cands y n).filter fun j => decide (j < n ∧ s.eval j = .inl y)).dedup

/-- **Preimage enumeration** for substitutions: the outputs below `n` reading input `y`. -/
theorem mem_preimages {s : SubstExpr} {y n j : ℕ} :
    j ∈ s.preimages y n ↔ j < n ∧ s.eval j = .inl y := by
  simp only [preimages, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_cands s h.1 h.2, h⟩⟩

theorem nodup_preimages (s : SubstExpr) (y n : ℕ) : (s.preimages y n).Nodup :=
  List.nodup_dedup _

/-- Descriptions whose inverted wire maps are non-degenerate. -/
def Nondeg : SubstExpr → Prop
  | inp f => f.Nondeg
  | const _ | bit .. | adv .. | bitLsb .. | advLsb .. => True
  | cond _ _ lo hi => lo.Nondeg ∧ hi.Nondeg
  | bind s t => s.Nondeg ∧ t.Nondeg

/-- The structural bound on the number of outputs reading one input. -/
def fanout : SubstExpr → ℕ
  | inp f => f.fanout
  | const _ | bit .. | adv .. | bitLsb .. | advLsb .. => 0
  | cond _ _ lo hi => lo.fanout + hi.fanout
  | bind s t => t.fanout * s.fanout

theorem length_cands_le : ∀ (s : SubstExpr), s.Nondeg → ∀ y n, (s.cands y n).length ≤ s.fanout
  | inp f, h, y, n => f.length_cands_le h y n
  | const _, _, _, _ | bit .., _, _, _ | adv .., _, _, _
  | bitLsb .., _, _, _ | advLsb .., _, _, _ => by simp [cands, fanout]
  | cond R c lo hi, h, y, n => by
    simp only [cands, fanout, List.length_append, List.length_map]
    exact Nat.add_le_add (length_cands_le lo h.1 _ _) (length_cands_le hi h.2 _ _)
  | bind s t, h, y, n => by
    simp only [cands, fanout]
    exact (List.length_flatMap_le fun z _ => length_cands_le s h.1 z n).trans
      (Nat.mul_le_mul_right _ (length_cands_le t h.2 _ _))

/-- **Structural preimage bound** for substitutions. -/
theorem length_preimages_le {s : SubstExpr} (hs : s.Nondeg) (y n : ℕ) :
    (s.preimages y n).length ≤ s.fanout :=
  (List.dedup_sublist _).length_le.trans ((List.length_filter_le _ _).trans
    (length_cands_le s hs y n))

end SubstExpr

end Cslib.Circuits.Boolean
