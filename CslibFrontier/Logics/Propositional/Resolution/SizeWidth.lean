/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast

/-!
# The size–width tradeoff for resolution

[Ben-Sasson and Wigderson][BenSassonWigderson2001] showed that short resolution refutations can be
made narrow: a formula whose clauses have width at most `k`, over `N` variables, with a refutation
of `s` lines has a refutation of width at most `k + O(√(N log s))`
(`Cslib.Logic.PL.CNF.exists_refutableInWidth_le_of_refutableInSize`). Lower bounds on width thus
give lower bounds on size.

The proof fixes variables one at a time. Its core is a lemma about a single variable
(`Cslib.Logic.PL.CNF.RefutableInWidth.of_restrict`): if fixing `v` to `b` leaves a formula
refutable in width `w`, and fixing `v` to `!b` leaves one refutable in width `w + 1`, then the
formula is refutable in width `w + 1`, provided its clauses have width at most `w + 1`. Lifting the
first refutation derives the unit clause of `v` with the value `!b`, at the cost of one more
literal per line, or the empty clause outright. Resolving that unit clause with the clauses
containing `v` with the value `b` derives the clauses of the second restricted formula, and the
second refutation then replays on top.

A line of a refutation is *wide* when its width exceeds a threshold `d`. If a refutation has `f`
wide lines, some literal occurs in at least a `d / 2N` fraction of them, and fixing it to be true
satisfies those lines and leaves a refutation of the restricted formula with at most
`f (1 - d / 2N)` wide lines; fixing it to be false leaves at most `f` of them, over fewer variables.
By induction, if `f (2N - d) ^ b < (2N) ^ b` then the formula is refutable in width `max d k + b`
(`Cslib.Logic.PL.CNF.RefutableInWidth.of_refutableInSize`). Choosing `d` and `b` of order
`√(N log s)` gives the tradeoff.

## Main results

* `Cslib.Logic.PL.CNF.RefutableInWidth.of_restrict`: the key lemma on fixing one variable.
* `Cslib.Logic.PL.CNF.RefutableInWidth.of_refutableInSize`: refutations with few wide lines can be
  made narrow.
* `Cslib.Logic.PL.CNF.exists_refutableInWidth_le_of_refutableInSize`: **the size–width
  tradeoff**: a formula with clauses of width at most `k` over `N` variables, refutable with `s`
  lines, is refutable in width at most `k + 2 √(2 N log s) + 2`.
* `Cslib.Logic.PL.CNF.exp_le_of_refutableInSize`: the same as a size lower bound: if refutations
  need width `W ≥ k + 2`, they need `exp ((W - k - 2)² / 8N)` lines.

## References

* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
-/

public section

namespace Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

namespace CNF

variable {φ : CNF V}

/-! ### Fixing one variable -/

/-- Lines resolved from lines of a proof, or clauses of the formula, extend the proof. -/
theorem IsProof.append_of_forall {ls es : List (Clause V)} (h : φ.IsProof ls)
    (hes : ∀ e ∈ es, e ∈ φ ∨ ∃ c₁ ∈ ls, ∃ c₂ ∈ ls, ∃ u, (u, true) ∈ c₁ ∧ (u, false) ∈ c₂ ∧
      e = c₁.resolvent c₂ u) :
    φ.IsProof (es ++ ls) :=
  match es with
  | [] => h
  | e :: _ =>
    let ih := h.append_of_forall fun _ he => hes _ (List.mem_cons_of_mem _ he)
    (hes e List.mem_cons_self).elim ih.mem fun ⟨_, h₁, _, h₂, u, hu₁, hu₂, heq⟩ =>
      heq ▸ ih.resolvent u (List.mem_append_right _ h₁) (List.mem_append_right _ h₂) hu₁ hu₂

/-- Fixing a variable does not widen clauses. -/
theorem width_le_of_mem_restrict {v : V} {b : Bool} {k : ℕ} (hk : ∀ c ∈ φ, c.width ≤ k)
    {c : Clause V} (hc : c ∈ φ.restrict v b) : c.width ≤ k := by
  obtain ⟨d, hd, -, rfl⟩ := mem_restrict.1 hc
  exact (Clause.width_le_width fun l hl => (List.mem_filter.1 hl).1).trans (hk d hd)

/-- **Fixing one variable** [Ben-Sasson and Wigderson, Lemma 3.2][BenSassonWigderson2001]. If the
clauses of `φ` have width at most `w + 1`, `φ` with `v` fixed to `b` is refutable in width `w`, and
`φ` with `v` fixed to `!b` is refutable in width `w + 1`, then `φ` is refutable in width `w + 1`. -/
theorem RefutableInWidth.of_restrict {v : V} {b : Bool} {w : ℕ}
    (hφ : ∀ c ∈ φ, c.width ≤ w + 1) (h₁ : (φ.restrict v b).RefutableInWidth w)
    (h₂ : (φ.restrict v (!b)).RefutableInWidth (w + 1)) : φ.RefutableInWidth (w + 1) := by
  obtain ⟨ls₁, hp₁, hnil₁, hw₁⟩ := h₁
  obtain ⟨ls, hp, hup, hdown⟩ := hp₁.lift
  have hw : ∀ c ∈ ls, c.width ≤ w + 1 := fun c hc => by
    obtain ⟨c', hc', hsub⟩ := hdown c hc
    exact (Clause.width_le_width_add_one hsub).trans (Nat.succ_le_succ (hw₁ c' hc'))
  -- lifting the first refutation derives a clause `c₀` whose literals are all `(v, !b)`
  obtain ⟨c₀, hc₀, -, hc₀v⟩ := hup [] hnil₁
  have hc₀v : ∀ l ∈ c₀, l = (v, !b) := fun l hl => (hc₀v l hl).resolve_left List.not_mem_nil
  by_cases hx : (v, !b) ∈ c₀
  swap
  · exact ⟨ls, hp, List.eq_nil_iff_forall_not_mem.2 (fun l hl => hx (hc₀v l hl ▸ hl)) ▸ hc₀, hw⟩
  -- the clauses of the second restricted formula are clauses of `φ` or resolvents with `c₀`
  have hψ : φ.IsProof (φ.restrict v (!b) ++ (φ ++ ls)) := by
    refine ((IsProof.of_forall_mem fun _ => id).append hp).append_of_forall fun e he => ?_
    obtain ⟨d, hd, -, rfl⟩ := mem_restrict.1 he
    by_cases hvd : (v, b) ∈ d
    · refine Or.inr ?_
      cases b
      · refine ⟨c₀, List.mem_append_right _ hc₀, d, List.mem_append_left _ hd, v, hx, hvd, ?_⟩
        simp [Clause.resolvent]
        grind
      · refine ⟨d, List.mem_append_left _ hd, c₀, List.mem_append_right _ hc₀, v, hvd, hx, ?_⟩
        simp [Clause.resolvent]
        grind
    · refine Or.inl ?_
      rwa [Bool.not_not, List.filter_eq_self.2 fun l hl => by grind]
  obtain ⟨ls₂, hp₂, hnil₂, hw₂⟩ := h₂
  obtain ⟨_, hp'', hup'', hdown''⟩ := hp₂.comp hψ fun _ => List.mem_append_left _
  refine ⟨_, hp'', hup'' _ hnil₂, fun c hc => ?_⟩
  simp only [List.mem_append] at hc
  rcases hc with hc | (hc | (hc | hc))
  exacts [hw₂ c (hdown'' c hc), width_le_of_mem_restrict hφ hc, hφ c hc, hw c hc]

/-! ### Wide lines -/

/-- **Double counting**: summing over literals the number of clauses of a list containing them
gives the total width, when the literals of the clauses are among the summed literals. -/
private theorem sum_countP_mem_eq_sum_width (U : Finset (Literal V)) :
    ∀ F : List (Clause V), (∀ c ∈ F, ∀ l ∈ c, l ∈ U) →
      ∑ l ∈ U, F.countP (fun c => l ∈ c) = (F.map Clause.width).sum
  | [], _ => by simp
  | c :: F, hF => by
    simp only [List.countP_cons, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [sum_countP_mem_eq_sum_width U F fun c hc => hF c (List.mem_cons_of_mem _ hc), add_comm,
      Finset.sum_boole, Nat.cast_id, Clause.width]
    congr 2
    ext l
    simpa [Finset.mem_filter, List.mem_toFinset] using hF c List.mem_cons_self l

/-- **Some literal lies in many wide lines.** If the lines of a nonempty list are wider than `d`
and their literals are among the literals `U`, some literal of `U` occurs in more than a
`d / |U|` fraction of the lines. -/
private theorem exists_lt_countP_mem (U : Finset (Literal V)) (d : ℕ) (F : List (Clause V))
    (hF : ∀ c ∈ F, ∀ l ∈ c, l ∈ U) (hwide : ∀ c ∈ F, d < c.width) (hne : F ≠ []) :
    ∃ l ∈ U, d * F.length < F.countP (fun c => l ∈ c) * U.card := by
  by_contra! h
  have hle : (F.map Clause.width).sum * U.card ≤ U.card * (d * F.length) := by
    rw [← sum_countP_mem_eq_sum_width U F hF, Finset.sum_mul]
    exact (Finset.sum_le_sum h).trans (by simp)
  have hge : F.length * (d + 1) ≤ (F.map Clause.width).sum := List.length_mul_le_sum_map hwide
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil F hne
  have hU : 0 < U.card := by
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c fun hnil => by simpa [hnil] using hwide c hc
    exact Finset.card_pos.2 ⟨l, hF c hc l hl⟩
  have hlen : 0 < F.length := List.length_pos_iff.2 hne
  nlinarith

/-- The induction behind `RefutableInWidth.of_refutableInSize`, on a bound `n` on the number of
variables. -/
private theorem refutableInWidth_of_countP_wide (N d k : ℕ) :
    ∀ (n : ℕ) (φ : CNF V) (ls : List (Clause V)) (b : ℕ), φ.vars.toFinset.card ≤ n → n ≤ N →
      φ.IsProof ls → [] ∈ ls → (∀ c ∈ φ, c.width ≤ k) →
      ls.countP (fun c => d < c.width) * (2 * N - d) ^ b < (2 * N) ^ b →
      φ.RefutableInWidth (max d k + b) := by
  intro n
  induction n with
  | zero =>
    intro φ ls b hn _ h hnil _ _
    exact ⟨ls, h, hnil, fun c hc => (h.width_le hc).trans (by omega)⟩
  | succ n ih =>
    intro φ ls b hn hnN h hnil hk hcount
    set f := ls.countP (fun c => d < c.width) with hf
    rcases Nat.eq_zero_or_pos f with hf0 | hfpos
    · exact ⟨ls, h, hnil, fun c hc => by
        have := List.countP_eq_zero.1 hf0 c hc
        grind⟩
    -- the wide lines, and a literal `(v, β)` occurring in many of them
    set F := ls.filter (fun c => d < c.width)
    have hFne : F ≠ [] := List.ne_nil_of_length_pos (List.countP_eq_length_filter .. ▸ hfpos)
    obtain ⟨⟨v, β⟩, hU, hmany⟩ := exists_lt_countP_mem (φ.vars.toFinset ×ˢ Finset.univ) d F
      (fun _ hc _ hl => Finset.mem_product.2
        ⟨List.mem_toFinset.2 (h.fst_mem_vars (List.mem_filter.1 hc).1 hl), Finset.mem_univ _⟩)
      (fun c hc => by simpa using (List.mem_filter.1 hc).2) hFne
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool,
      ← List.countP_eq_length_filter] at hmany
    have hv : v ∈ φ.vars.toFinset := (Finset.mem_product.1 hU).1
    -- there are wide lines, so `d < 2N`, and `b` is positive
    have hdN : d < 2 * N := by
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil F hFne
      grind [h.width_le (List.mem_filter.1 hc).1]
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := b) fun hb => by
      simp only [hb, pow_zero, mul_one, Nat.lt_one_iff] at hcount
      omega
    have hvars (γ : Bool) : (φ.restrict v γ).vars.toFinset.card ≤ n := by
      finset_card [vars_restrict_subset (φ := φ) (v := v) (b := γ)]
    have hres (γ : Bool) : ∃ ls', (φ.restrict v γ).IsProof ls' ∧ [] ∈ ls' ∧
        ls'.countP (fun c => d < c.width) ≤
          ls.countP (fun c => (v, γ) ∉ c ∧ d < c.width) := by
      obtain ⟨ls', h', -, hsub, hcount'⟩ := h.restrict v γ
      obtain ⟨c', hc', hsub'⟩ := hsub [] hnil List.not_mem_nil
      exact ⟨ls', h',
        List.eq_nil_iff_forall_not_mem.2 (fun _ hl => List.not_mem_nil (hsub' _ hl)) ▸ hc',
        hcount' d⟩
    -- fixing the literal to be true removes the many wide lines; fixing it false keeps at most `f`
    obtain ⟨ls₁, h₁, hnil₁, hcount₁⟩ := hres β
    obtain ⟨ls₀, h₀, hnil₀, hcount₀⟩ := hres (!β)
    have hsplit := List.countP_and_not_add_countP_and (fun c => d < Clause.width c)
      (fun c => (v, β) ∈ c) ls
    have hcnt : F.countP (fun c => (v, β) ∈ c) = ls.countP (fun c => d < c.width ∧ (v, β) ∈ c) := by
      rw [List.countP_filter]
      congr 1 with c
      simp [Bool.and_comm]
    refine RefutableInWidth.of_restrict (w := max d k + b) (fun c hc => (hk c hc).trans (by omega))
      (ih _ ls₁ b (hvars β) (by omega) h₁ hnil₁ (fun _ hc => width_le_of_mem_restrict hk hc) ?_)
      (ih _ ls₀ (b + 1) (hvars _) (by omega) h₀ hnil₀
        (fun _ hc => width_le_of_mem_restrict hk hc) ?_)
    · have hf₁ : ls₁.countP (fun c => d < c.width) * (2 * N) < f * (2 * N - d) := by
        rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
        nlinarith [hcnt ▸ hmany]
      refine Nat.lt_of_mul_lt_mul_right (a := 2 * N) ?_
      rw [pow_succ, pow_succ] at hcount
      linarith [Nat.mul_lt_mul_of_pos_right hf₁ (Nat.pow_pos (n := b) (by omega : 0 < 2 * N - d))]
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _
        (hcount₀.trans (List.countP_mono_left fun _ _ hc => by grind))) hcount

/-- **Refutations with few wide lines can be made narrow** [Ben-Sasson and Wigderson, Theorem 3.5]
[BenSassonWigderson2001]. Let the clauses of `φ` have width at most `k`, and let `φ` have at most
`N` variables. If `φ` has a refutation of `s` lines, and `s (2N - d) ^ b < (2N) ^ b`, then `φ` is
refutable in width at most `max d k + b`. -/
theorem RefutableInWidth.of_refutableInSize {k s N d b : ℕ} (hk : ∀ c ∈ φ, c.width ≤ k)
    (hN : φ.vars.toFinset.card ≤ N) (hs : φ.RefutableInSize s)
    (hsdb : s * (2 * N - d) ^ b < (2 * N) ^ b) : φ.RefutableInWidth (max d k + b) := by
  obtain ⟨ls, h, hnil, hlen⟩ := hs
  refine refutableInWidth_of_countP_wide N d k N φ ls b hN le_rfl h hnil hk ?_
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (List.countP_le_length.trans hlen)) hsdb

/-! ### The size–width tradeoff -/

/-- **The size–width tradeoff** [Ben-Sasson and Wigderson, Theorem 3.5 and Corollary 3.6]
[BenSassonWigderson2001].
A formula whose clauses have width at most `k`, with at most `N` variables, that has a refutation
of `s` lines has a refutation of width at most `k + 2 √(2 N log s) + 2`. Equivalently, a formula
that needs width `w ≥ k + 2`, with `N > 0`, needs refutations of at least
`exp ((w - k - 2)² / 8N)` lines. -/
theorem exists_refutableInWidth_le_of_refutableInSize {k s N : ℕ} (hk : ∀ c ∈ φ, c.width ≤ k)
    (hN : φ.vars.toFinset.card ≤ N) (hs : φ.RefutableInSize s) :
    ∃ w : ℕ, φ.RefutableInWidth w ∧
      (w : ℝ) ≤ k + 2 * √(2 * N * Real.log s) + 2 := by
  obtain ⟨ls, h, hnil, hlen⟩ := hs
  -- without variables or with a single line, every line of the refutation is empty
  by_cases htriv : N = 0 ∨ s ≤ 1
  · refine ⟨0, ⟨ls, h, hnil, fun c hc => ?_⟩, ?_⟩
    · rcases htriv with rfl | hs1
      · exact (h.width_le hc).trans (by omega)
      · rcases ls with _ | ⟨c₀, _ | ⟨c₁, ls⟩⟩ <;> simp_all
        omega
    · rw [Nat.cast_zero]
      positivity
  push Not at htriv
  obtain ⟨hN0, hs1⟩ := htriv
  set L := 2 * (N : ℝ) * Real.log s
  have hLpos : 0 < L := by
    have : 0 < Real.log s := Real.log_pos (by exact_mod_cast hs1)
    positivity
  set d := ⌈√L⌉₊
  set b := ⌊L / d⌋₊ + 1
  have hsqrt : 0 < √L := Real.sqrt_pos.2 hLpos
  have hdpos : (0 : ℝ) < d := hsqrt.trans_le (Nat.le_ceil _)
  -- `s (2N - d)^b < (2N)^b`, from `(1 - d/2N)^b ≤ exp (-db/2N) < 1/s`
  have hsdb : s * (2 * N - d) ^ b < (2 * N) ^ b := by
    rcases le_or_gt (2 * N) d with hdN | hdN
    · rw [Nat.sub_eq_zero_of_le hdN, zero_pow (by omega), mul_zero]
      positivity
    have hdb : L < d * b := (div_lt_iff₀' hdpos).1 (by exact_mod_cast Nat.lt_floor_add_one (L / d))
    have h1 : ((2 * N - d : ℕ) : ℝ) ≤ 2 * N * Real.exp (-((d : ℝ) / (2 * N))) := by
      rw [Nat.cast_sub hdN.le, ← div_le_iff₀' (by positivity : (0 : ℝ) < 2 * N),
        Nat.cast_mul, Nat.cast_ofNat, sub_div, div_self (by positivity)]
      linarith [Real.add_one_le_exp (-((d : ℝ) / (2 * N)))]
    have hlt : (s : ℝ) * ((2 * N - d : ℕ) : ℝ) ^ b < (2 * N) ^ b := by
      calc (s : ℝ) * ((2 * N - d : ℕ) : ℝ) ^ b
          ≤ s * (2 * N * Real.exp (-((d : ℝ) / (2 * N)))) ^ b := by gcongr
        _ = (2 * N) ^ b * Real.exp (Real.log s - d * b / (2 * N)) := by
            rw [mul_pow, ← Real.exp_natCast_mul, sub_eq_add_neg, Real.exp_add,
              Real.exp_log (by positivity), mul_neg, ← mul_div_assoc, mul_comm (b : ℝ) d,
              mul_left_comm]
        _ < (2 * N) ^ b * Real.exp 0 := by
            gcongr
            rw [sub_neg, lt_div_iff₀ (by positivity)]
            linarith
        _ = (2 * N) ^ b := by simp
    exact_mod_cast hlt
  refine ⟨_, RefutableInWidth.of_refutableInSize hk hN ⟨ls, h, hnil, hlen⟩ hsdb, ?_⟩
  -- `max d k + b ≤ k + (√L + 1) + (√L + 1)`
  have hLd : L / d ≤ √L := (div_le_iff₀ hdpos).2 <|
    (Real.mul_self_sqrt hLpos.le).symm.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hsqrt.le)
  have hb' : (b : ℝ) ≤ √L + 1 := by
    dsimp only [b]
    cast_linarith [(Nat.floor_le (by positivity : 0 ≤ L / d)).trans hLd]
  cast_linarith [show max d k ≤ d + k by omega, (Nat.ceil_lt_add_one hsqrt.le).le]

/-- **Width lower bounds give size lower bounds** [Ben-Sasson and Wigderson, Corollary 3.6]
[BenSassonWigderson2001]. Let the clauses of `φ` have width at most `k`, and let `φ` have at most
`N` variables. If every resolution refutation of `φ` has width at least `W ≥ k + 2`, then every
resolution refutation of `φ` has at least `exp ((W - k - 2)² / 8N)` lines. -/
theorem exp_le_of_refutableInSize {k N W s : ℕ} (hk : ∀ c ∈ φ, c.width ≤ k)
    (hN : φ.vars.toFinset.card ≤ N) (hW : ∀ w, φ.RefutableInWidth w → W ≤ w)
    (hkW : k + 2 ≤ W) (hs : φ.RefutableInSize s) :
    Real.exp (((W : ℝ) - k - 2) ^ 2 / (8 * N)) ≤ s := by
  obtain ⟨w, hw, hwle⟩ := exists_refutableInWidth_le_of_refutableInSize hk hN hs
  have hs1 : (1 : ℝ) ≤ s := by
    obtain ⟨_, -, hnil, hlen⟩ := hs
    exact_mod_cast (List.length_pos_of_mem hnil).trans_le hlen
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simpa using hs1
  rw [← Real.exp_log (by positivity : (0 : ℝ) < s), Real.exp_le_exp, div_le_iff₀ (by positivity)]
  have hsq : ((W : ℝ) - k - 2) ^ 2 ≤ (2 * √(2 * N * Real.log s)) ^ 2 :=
    pow_le_pow_left₀ (by cast_linarith) (by cast_linarith [hW w hw]) 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg hs1))] at hsq
  linarith

end CNF

end Cslib.Logic.PL
