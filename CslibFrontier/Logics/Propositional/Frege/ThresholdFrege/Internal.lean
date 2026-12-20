/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Proof

/-!
# Internal depth-bounded `TC0Frege` derivation engine and threshold step combinators

Privately imported implementation helpers for `ThresholdFrege.PHP`: the depth-bounded proof state
(`Cslib.Logic.PL.TC0Frege.Internal.DepthProof`), monotone extension and iteration combinators
(`DepthProof.foldRange`, `DepthProof.foldRangeMem`, `DepthProof.foldChain`), disjunction subset
and membership implications (`step_or_subset`, `step_mem_imp_or`), automatic-depth cut chaining
(`step_cut_sub`), and constant-step depth-`3` threshold monotonicity and shift steps
(`step_atLeast_cons_mono`, `step_shift_zero`, `step_shift_succ`, `step_top_contradiction_cons`).
-/

public section

namespace Cslib.Logic.PL.TC0Frege.Internal

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Depth-bounded proof state and iteration combinators -/

/-- Local depth-bounded `TC0Frege` proof state. -/
structure DepthProof (Γ : List (TCFormula V)) (d : ℕ) where
  /-- Accumulated proof lines in reverse derivation order. -/
  lines : List (TCFormula V)
  /-- Proof validity certificate for `lines` from hypotheses `Γ`. -/
  proof : IsProof Γ lines
  /-- Depth bound `f.depth ≤ d` for every formula `f` in `lines`. -/
  depth_le : ∀ f ∈ lines, f.depth ≤ d

/-- Empty depth-bounded proof state. -/
@[expose] def DepthProof.empty {Γ : List (TCFormula V)} {d : ℕ} : DepthProof Γ d :=
  ⟨[], .nil, fun _ h => by cases h⟩

/-- Monotonic extension of a `DepthProof`, bounding the added tree-node size by `budget`. -/
structure DepthProof.Extends {Γ : List (TCFormula V)} {d : ℕ}
    (s t : DepthProof Γ d) (budget : ℕ) : Prop where
  /-- All previously derived lines remain present. -/
  subset : s.lines ⊆ t.lines
  /-- Added tree-node size bound. -/
  size_le : proofSize t.lines ≤ proofSize s.lines + budget

attribute [local grind ->] DepthProof.Extends.subset DepthProof.Extends.size_le

/-- Lift line membership across a `DepthProof.Extends`. -/
theorem DepthProof.Extends.mem {Γ : List (TCFormula V)} {d : ℕ}
    {s t : DepthProof Γ d} {b : ℕ} (e : s.Extends t b) {f : TCFormula V}
    (hf : f ∈ s.lines) : f ∈ t.lines := e.subset hf

/-- Reflexivity of `DepthProof.Extends` with zero added size. -/
theorem DepthProof.Extends.refl {Γ : List (TCFormula V)} {d : ℕ} (s : DepthProof Γ d) :
    s.Extends s 0 := ⟨List.Subset.refl _, Nat.le_refl _⟩

/-- Transitivity of `DepthProof.Extends`, summing size budgets. -/
theorem DepthProof.Extends.trans {Γ : List (TCFormula V)} {d : ℕ}
    {s t u : DepthProof Γ d} {b₁ b₂ : ℕ} (h₁ : s.Extends t b₁) (h₂ : t.Extends u b₂) :
    s.Extends u (b₁ + b₂) :=
  ⟨by grind, by grind⟩

/-- Monotonicity of `DepthProof.Extends` in the size budget. -/
theorem DepthProof.Extends.mono {Γ : List (TCFormula V)} {d : ℕ}
    {s t : DepthProof Γ d} {b₁ b₂ : ℕ} (h : s.Extends t b₁) (hb : b₁ ≤ b₂) : s.Extends t b₂ :=
  ⟨h.subset, h.size_le.trans (Nat.add_le_add_left hb _)⟩

/-- Push one depth-bounded formula and package the resulting `Extends` witness. -/
theorem DepthProof.stepPush {Γ : List (TCFormula V)} {d : ℕ} (st : DepthProof Γ d)
    {f : TCFormula V} (hp : IsProof Γ (f :: st.lines)) (hd : f.depth ≤ d) :
    ∃ st' : DepthProof Γ d, st.Extends st' f.subSize ∧ f ∈ st'.lines :=
  ⟨⟨f :: st.lines, hp, fun g hg => (List.mem_cons.mp hg).elim (fun h => h ▸ hd) (st.depth_le g)⟩,
    ⟨List.subset_cons_self _ _, by simp [Nat.add_comm]⟩, List.mem_cons_self⟩

/-- Thread an invariant `I r` from `r = 0` to `r = N` with per-step budget `stepBudget`. -/
theorem DepthProof.foldChain {Γ : List (TCFormula V)} {d : ℕ}
    (I : ℕ → List (TCFormula V) → Prop) (stepBudget N : ℕ) (st : DepthProof Γ d)
    (hbase : I 0 st.lines)
    (hstep : ∀ r < N, ∀ s : DepthProof Γ d, st.lines ⊆ s.lines → I r s.lines →
      ∃ s' : DepthProof Γ d, s.Extends s' stepBudget ∧ I (r + 1) s'.lines) :
    ∃ st' : DepthProof Γ d, st.Extends st' (N * stepBudget) ∧ I N st'.lines := by
  induction N with
  | zero => exact ⟨st, by simpa using DepthProof.Extends.refl st, hbase⟩
  | succ N ih =>
    obtain ⟨s₁, e₁, h₁⟩ := ih fun r hr => hstep r (Nat.lt_succ_of_lt hr)
    obtain ⟨s₂, e₂, h₂⟩ := hstep N (Nat.lt_succ_self N) s₁ e₁.subset h₁
    exact ⟨s₂, (e₁.trans e₂).mono (by rw [Nat.succ_mul]), h₂⟩

/-- Accumulate a monotone family `P k` for `k = 0, …, K - 1` with per-step budget `stepBudget`. -/
theorem DepthProof.foldRange {Γ : List (TCFormula V)} {d : ℕ}
    (P : ℕ → List (TCFormula V) → Prop)
    (hmono : ∀ {k L₁ L₂}, L₁ ⊆ L₂ → P k L₁ → P k L₂)
    (stepBudget K : ℕ) (st : DepthProof Γ d)
    (hstep : ∀ k < K, ∀ s : DepthProof Γ d, st.lines ⊆ s.lines → (∀ j < k, P j s.lines) →
      ∃ s' : DepthProof Γ d, s.Extends s' stepBudget ∧ P k s'.lines) :
    ∃ st' : DepthProof Γ d, st.Extends st' (K * stepBudget) ∧ ∀ k < K, P k st'.lines :=
  foldChain (fun m L => ∀ j < m, P j L) stepBudget K st (fun _ h => absurd h (Nat.not_lt_zero _))
    fun k hk s hs hprev => (hstep k hk s hs hprev).imp fun _ ⟨e', hk'⟩ =>
      ⟨e', fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
        (fun hlt => hmono e'.subset (hprev j hlt)) (· ▸ hk')⟩

/-- Specialization of `DepthProof.foldRange` accumulating lines `f 0, …, f (K - 1)`. -/
theorem DepthProof.foldRangeMem {Γ : List (TCFormula V)} {d : ℕ}
    (f : ℕ → TCFormula V) (stepBudget K : ℕ) (st : DepthProof Γ d)
    (hstep : ∀ k < K, ∀ s : DepthProof Γ d, st.lines ⊆ s.lines → (∀ j < k, f j ∈ s.lines) →
      ∃ s' : DepthProof Γ d, s.Extends s' stepBudget ∧ f k ∈ s'.lines) :
    ∃ st' : DepthProof Γ d, st.Extends st' (K * stepBudget) ∧ ∀ k < K, f k ∈ st'.lines :=
  foldRange (fun k L => f k ∈ L) (fun hsub hm => hsub hm) stepBudget K st hstep

private theorem DepthProof.mem_or_depth_le {Γ : List (TCFormula V)} {d : ℕ}
    {st : DepthProof Γ d} {fs : List (TCFormula V)} {x : TCFormula V}
    (hmem : .or fs ∈ st.lines) (hx : x ∈ fs) : x.depth + 1 ≤ d :=
  (TCFormula.depth_lt_of_mem_or hx).trans_le (st.depth_le (.or fs) hmem)

/-! ### Depth and size helper lemmas -/

/-- Every formula in `fs` has connective depth at most `1`. -/
abbrev Depth1 (fs : List (TCFormula V)) : Prop := ∀ x ∈ fs, x.depth ≤ 1

private theorem depth1_of_depth_atLeast_le_two {k : ℕ} {fs : List (TCFormula V)}
    (h : (TCFormula.atLeast k fs).depth ≤ 2) : Depth1 fs := fun x hx =>
  Nat.le_of_succ_le_succ ((TCFormula.depth_lt_of_mem_or hx).trans_le
    ((by cases fs <;> simp : (TCFormula.or fs).depth = (TCFormula.atLeast k fs).depth) ▸ h))

private theorem DepthProof.mem_or_atLeast_depth1 {Γ : List (TCFormula V)}
    {st : DepthProof Γ 3} {gs fs : List (TCFormula V)} {k : ℕ}
    (hmem : .or gs ∈ st.lines) (hx : .atLeast k fs ∈ gs) : Depth1 fs :=
  depth1_of_depth_atLeast_le_two (k := k) (Nat.le_of_succ_le_succ (st.mem_or_depth_le hmem hx))

private theorem DepthProof.mem_or_neg_atLeast_depth1 {Γ : List (TCFormula V)}
    {st : DepthProof Γ 3} {gs fs : List (TCFormula V)} {k : ℕ}
    (hmem : .or gs ∈ st.lines) (hx : (TCFormula.atLeast k fs).neg ∈ gs) : Depth1 fs :=
  depth1_of_depth_atLeast_le_two (k := k)
    (Nat.le_of_succ_le_succ (TCFormula.depth_neg _ ▸ st.mem_or_depth_le hmem hx))

/-- Depth bound preserved by negation. -/
theorem depth_neg_le {f : TCFormula V} {d : ℕ} (h : f.depth ≤ d) : f.neg.depth ≤ d :=
  TCFormula.depth_neg f ▸ h

private theorem depth_or_le_of_add_one_le {fs : List (TCFormula V)} {d : ℕ}
    (h : ∀ x ∈ fs, x.depth + 1 ≤ d) : (TCFormula.or fs).depth ≤ d := by
  cases fs with
  | nil => simp
  | cons x _ =>
    exact (TCFormula.depth_or_le (d := d - 1) fun y hy => Nat.le_sub_of_add_le (h y hy)).trans_eq
      (Nat.sub_add_cancel (Nat.one_le_of_lt (h x List.mem_cons_self)))

/-- Binary disjunction of depth-`≤ 2` formulas has depth `≤ 3`. -/
theorem depth_or_pair_le_three {x y : TCFormula V}
    (hx : x.depth ≤ 2) (hy : y.depth ≤ 2) : (TCFormula.or [x, y]).depth ≤ 3 :=
  TCFormula.depth_or_le (by grind)

private theorem depth_or_append_singleton_le_three {ls : List (TCFormula V)} {u : TCFormula V}
    (hls : Depth1 ls) (hu : u.depth ≤ 2) : (TCFormula.or (ls ++ [u])).depth ≤ 3 :=
  TCFormula.depth_or_le (by grind)

private theorem depth_atLeast_cons_le {m : ℕ} {a : TCFormula V} {as : List (TCFormula V)}
    (ha : a.depth ≤ 1) (has : Depth1 as) : (TCFormula.atLeast m (a :: as)).depth ≤ 2 :=
  TCFormula.depth_atLeast_le (by grind)

/-- Tree-node size of the empty disjunction `.or []`. -/
theorem subSize_or_nil : (TCFormula.or ([] : List (TCFormula V))).subSize = 1 := by simp

/-- Tree-node size of a cons disjunction `.or (a :: as)`. -/
theorem subSize_or_cons (a : TCFormula V) (as : List (TCFormula V)) :
    (TCFormula.or (a :: as)).subSize = a.subSize + (TCFormula.or as).subSize := by
  simp [Nat.add_left_comm]

private theorem subSize_or_append_singleton (ls : List (TCFormula V)) (u : TCFormula V) :
    (TCFormula.or (ls ++ [u])).subSize = (TCFormula.or ls).subSize + u.subSize := by
  simp [Nat.add_assoc]

/-- Every threshold gate has the same syntax-tree size as the disjunction of its inputs. -/
theorem subSize_atLeast_eq_or (m : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast m fs).subSize = (TCFormula.or fs).subSize := by
  simp only [TCFormula.subSize_atLeast, TCFormula.subSize_or]

attribute [local grind =] subSize_or_cons subSize_or_nil subSize_atLeast_eq_or

/-- Combined local size budget for a cons-step relating `(a :: as)` and `(b :: bs)` in context
`ctx`. -/
abbrev stepB (a b : TCFormula V) (as bs ctx : List (TCFormula V)) : ℕ :=
  a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
    (TCFormula.or ctx).subSize

/-! ### Generic depth-`3` rule and threshold derivation steps -/

section ThresholdSteps

variable {Γ : List (TCFormula V)} {a b pLit : TCFormula V} {as bs ctx ps fs gs : List (TCFormula V)}

/-- Weaken a disjunction already in `st` to `.or gs`, adding one line. -/
theorem step_weaken {d : ℕ} (st : DepthProof Γ d)
    (hmem : .or fs ∈ st.lines) (hsub : ∀ x ∈ fs, x ∈ gs) (hd : (TCFormula.or gs).depth ≤ d) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or gs).subSize ∧ .or gs ∈ st'.lines :=
  st.stepPush (st.proof.weaken hmem hsub) hd

private theorem step_weaken_sub {d : ℕ} (st : DepthProof Γ d) {s₀ : DepthProof Γ d}
    (hmem : .or fs ∈ s₀.lines) (hs₀ : s₀.lines ⊆ st.lines := by grind)
    (hsub : ∀ x ∈ fs, x ∈ gs := by grind) (hrev : ∀ x ∈ gs, x ∈ fs := by grind) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or gs).subSize ∧ .or gs ∈ st'.lines :=
  step_weaken st (hs₀ hmem) hsub
    (depth_or_le_of_add_one_le fun _ hx => st.mem_or_depth_le (hs₀ hmem) (hrev _ hx))

/-- Push the `Th₀(fs)` base axiom into a depth-`3` proof state. -/
theorem step_atLeastZero (st : DepthProof Γ 3) (hfs : Depth1 fs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (TCFormula.or [.atLeast 0 fs]).subSize ∧ .or [.atLeast 0 fs] ∈ st'.lines :=
  st.stepPush (st.proof.atLeastZero fs)
    (TCFormula.depth_or_le fun _ hx => (List.mem_singleton.mp hx) ▸ TCFormula.depth_atLeast_le hfs)

/-- Push the `¬Th_{k+1}([])` base axiom into a depth-`3` proof state. -/
theorem step_atLeastNil (st : DepthProof Γ 3) (k : ℕ) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' 2 ∧ .or [(TCFormula.atLeast (k + 1) []).neg] ∈ st'.lines := by
  obtain ⟨st', e, hm⟩ := st.stepPush (st.proof.atLeastNil k) (TCFormula.depth_or_le (by simp))
  exact ⟨st', e.mono (by simp), hm⟩

private theorem step_atLeastConsIntroRight (st : DepthProof Γ 3) (k : ℕ)
    (ha : a.depth ≤ 1) (hfs : Depth1 fs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)] ∈ st'.lines :=
  st.stepPush (st.proof.atLeastConsIntroRight k a fs) (TCFormula.depth_or_le (by
    grind [TCFormula.depth_neg, TCFormula.depth_atLeast_le (k := k + 1) hfs,
      depth_atLeast_cons_le (m := k + 1) ha hfs]))

private theorem step_atLeastConsIntroLeft (st : DepthProof Γ 3) (k : ℕ)
    (ha : a.depth ≤ 1) (hfs : Depth1 fs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)]).subSize ∧
      .or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)] ∈ st'.lines :=
  st.stepPush (st.proof.atLeastConsIntroLeft k a fs) (TCFormula.depth_or_le (by
    grind [TCFormula.depth_neg, TCFormula.depth_atLeast_le (k := k) hfs,
      depth_atLeast_cons_le (m := k + 1) ha hfs]))

private theorem step_atLeastConsElimHead (st : DepthProof Γ 3) (k : ℕ)
    (ha : a.depth ≤ 1) (hfs : Depth1 fs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
          .atLeast (k + 1) fs, a]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, a] ∈ st'.lines :=
  st.stepPush (st.proof.atLeastConsElimHead k a fs) (TCFormula.depth_or_le (by
    grind [TCFormula.depth_neg, TCFormula.depth_atLeast_le (k := k + 1) hfs,
      depth_atLeast_cons_le (m := k + 1) ha hfs]))

private theorem step_atLeastConsElimTail (st : DepthProof Γ 3) (k : ℕ)
    (ha : a.depth ≤ 1) (hfs : Depth1 fs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
          .atLeast (k + 1) fs, .atLeast k fs]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
        .atLeast (k + 1) fs, .atLeast k fs] ∈ st'.lines :=
  st.stepPush (st.proof.atLeastConsElimTail k a fs) (TCFormula.depth_or_le (by
    grind [TCFormula.depth_neg, TCFormula.depth_atLeast_le (k := k + 1) hfs,
      TCFormula.depth_atLeast_le (k := k) hfs, depth_atLeast_cons_le (m := k + 1) ha hfs]))

/-- Cut `c` out of `.or fs₁` and `.or fs₂`, deriving `.or target` in at most 4 lines with
automatic depth extraction from `st`. -/
theorem step_cut_sub {d : ℕ} (st : DepthProof Γ d) (c : TCFormula V)
    (target : List (TCFormula V)) {fs₁ fs₂ : List (TCFormula V)}
    (h1 : .or fs₁ ∈ st.lines) (h2 : .or fs₂ ∈ st.lines)
    (hsub1 : ∀ x ∈ fs₁, x = c ∨ x ∈ target := by grind)
    (hsub2 : ∀ x ∈ fs₂, x = c.neg ∨ x ∈ target := by grind)
    (ht : ∀ x ∈ target, x ∈ fs₁ ∨ x ∈ fs₂ := by grind) :
    ∃ st' : DepthProof Γ d,
      st.Extends st' (2 * c.subSize + 5 * (TCFormula.or target).subSize) ∧
      .or target ∈ st'.lines := by
  classical
  have ht_dep : ∀ x ∈ target, x.depth + 1 ≤ d := fun x hx =>
    (ht x hx).elim (st.mem_or_depth_le h1) (st.mem_or_depth_le h2)
  have hd_t : (TCFormula.or target).depth ≤ d := depth_or_le_of_add_one_le ht_dep
  by_cases hc : c ∈ fs₁
  · have hc_dep : c.depth + 1 ≤ d := st.mem_or_depth_le h1 hc
    obtain ⟨st₁, e₁, hm₁⟩ := step_weaken st h1 (gs := c :: target) (by grind)
      (depth_or_le_of_add_one_le (by grind))
    obtain ⟨st₂, e₂, hm₂⟩ := step_weaken st₁ (e₁.mem h2) (gs := c.neg :: target) (by grind)
      (depth_or_le_of_add_one_le (by grind [TCFormula.depth_neg]))
    obtain ⟨st₃, e₃, hm₃⟩ := st₂.stepPush (st₂.proof.cut (e₂.mem hm₁) hm₂)
      (depth_or_le_of_add_one_le (by grind))
    obtain ⟨st₄, e₄, hm₄⟩ := step_weaken st₃ hm₃ (gs := target) (by grind) hd_t
    exact ⟨st₄, ⟨by grind, by grind [TCFormula.subSize_or, TCFormula.subSize_neg]⟩, hm₄⟩
  · obtain ⟨st₁, e₁, hm₁⟩ := step_weaken st h1 (gs := target) (by grind) hd_t
    exact ⟨st₁, e₁.mono (by omega), hm₁⟩

private theorem cutAt {d : ℕ} (s : DepthProof Γ d) (c : TCFormula V)
    (target : List (TCFormula V)) {s₁ s₂ : DepthProof Γ d} {fs₁ fs₂ : List (TCFormula V)}
    (h1 : .or fs₁ ∈ s₁.lines) (h2 : .or fs₂ ∈ s₂.lines)
    (hs1 : s₁.lines ⊆ s.lines := by grind) (hs2 : s₂.lines ⊆ s.lines := by grind)
    (hsub1 : ∀ x ∈ fs₁, x = c ∨ x ∈ target := by grind)
    (hsub2 : ∀ x ∈ fs₂, x = c.neg ∨ x ∈ target := by grind)
    (ht : ∀ x ∈ target, x ∈ fs₁ ∨ x ∈ fs₂ := by grind) :
    ∃ s' : DepthProof Γ d,
      s.Extends s' (2 * c.subSize + 5 * (TCFormula.or target).subSize) ∧
      .or target ∈ s'.lines :=
  step_cut_sub s c target (hs1 h1) (hs2 h2) hsub1 hsub2 ht

private theorem step_unmerge_swap (st : DepthProof Γ 3) {u : TCFormula V}
    (hmem : .or (gs ++ [u]) ∈ st.lines) (hgs : Depth1 gs) (hu : u.depth ≤ 2) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (2 + 2 * u.subSize + 2 * (TCFormula.or gs).subSize) ∧
      .or [u, .or gs] ∈ st'.lines := by
  obtain ⟨s₁, e₁, hm₁⟩ := st.stepPush
    (st.proof.orUnmerge (fs₁ := []) (fs₂ := gs) (fs₃ := [u]) hmem)
    (depth_or_pair_le_three (TCFormula.depth_or_le hgs) hu)
  obtain ⟨s₂, e₂, hm₂⟩ := step_weaken_sub s₁ (gs := [u, .or gs]) hm₁
  exact ⟨s₂, ⟨by grind, by grind⟩, hm₂⟩

/-- Derive `¬(⋁ fs) ∨ (⋁ gs)` whenever `fs ⊆ gs` and every element of `gs` has depth `≤ 1`. -/
theorem step_or_subset (st : DepthProof Γ 3) (hsub : ∀ x ∈ fs, x ∈ gs) (hgs : Depth1 gs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (3 + 7 * (TCFormula.or fs).subSize + 3 * (TCFormula.or gs).subSize) ∧
      .or [(TCFormula.or fs).neg, .or gs] ∈ st'.lines := by
  have hfs : Depth1 fs := fun x hx => hgs x (hsub x hx)
  have hdf : (TCFormula.or fs).depth ≤ 2 := TCFormula.depth_or_le hfs
  have hd_nf : (TCFormula.or fs).neg.depth ≤ 2 := depth_neg_le hdf
  obtain ⟨s₁, e₁, hm₁⟩ := st.stepPush (st.proof.excludedMiddle (.or fs))
    (depth_or_pair_le_three hdf hd_nf)
  obtain ⟨s₂, e₂, hm₂⟩ := s₁.stepPush
    (s₁.proof.orMerge (fs₁ := []) (fs₂ := fs) (fs₃ := [(TCFormula.or fs).neg]) hm₁)
    (depth_or_append_singleton_le_three hfs hd_nf)
  obtain ⟨s₃, e₃, hm₃⟩ := step_weaken s₂ hm₂ (by grind)
    (depth_or_append_singleton_le_three hgs hd_nf)
  obtain ⟨s₄, e₄, hm₄⟩ := step_unmerge_swap s₃ hm₃ hgs hd_nf
  exact ⟨s₄, ⟨by grind, by grind [subSize_or_append_singleton, TCFormula.subSize_neg]⟩, hm₄⟩

/-- Derive `¬p ∨ (⋁ gs)` whenever `p ∈ gs` and every element of `gs` has depth `≤ 1`. -/
theorem step_mem_imp_or (st : DepthProof Γ 3) {p : TCFormula V}
    (hp : p ∈ gs) (hgs : Depth1 gs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (3 + 5 * p.subSize + 3 * (TCFormula.or gs).subSize) ∧
      .or [p.neg, .or gs] ∈ st'.lines := by
  have hdp : p.depth ≤ 2 := (hgs p hp).trans (by decide)
  have hd_np : p.neg.depth ≤ 2 := depth_neg_le hdp
  obtain ⟨s₁, e₁, hm₁⟩ := st.stepPush (st.proof.excludedMiddle p) (depth_or_pair_le_three hdp hd_np)
  obtain ⟨s₂, e₂, hm₂⟩ := step_weaken s₁ hm₁ (by grind)
    (depth_or_append_singleton_le_three hgs hd_np)
  obtain ⟨s₃, e₃, hm₃⟩ := step_unmerge_swap s₂ hm₂ hgs hd_np
  exact ⟨s₃, ⟨by grind, by grind [subSize_or_append_singleton, TCFormula.subSize_neg]⟩, hm₃⟩

/-- Generic constant-step monotonicity lemma for `atLeast` under cons:
from `a → b`, `Th_{k+1}(as) → Th_{l+1}(bs) ∨ ctx`, and `Th_k(as) → Th_l(bs) ∨ ctx`,
derive `Th_{k+1}(a :: as) → Th_{l+1}(b :: bs) ∨ ctx` in depth `≤ 3`. -/
theorem step_atLeast_cons_mono (st : DepthProof Γ 3) {k l : ℕ}
    (hab : .or [a.neg, b] ∈ st.lines)
    (h_hi : .or ((TCFormula.atLeast (k + 1) as).neg :: .atLeast (l + 1) bs :: ctx) ∈ st.lines)
    (h_lo : .or ((TCFormula.atLeast k as).neg :: .atLeast l bs :: ctx) ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (120 * stepB a b as bs ctx) ∧
      .or ((TCFormula.atLeast (k + 1) (a :: as)).neg ::
        .atLeast (l + 1) (b :: bs) :: ctx) ∈ st'.lines := by
  let A1 := TCFormula.atLeast (k + 1) (a :: as)
  let B1 := TCFormula.atLeast (l + 1) (b :: bs)
  let A := TCFormula.atLeast (k + 1) as
  let B := TCFormula.atLeast (l + 1) bs
  let A0 := TCFormula.atLeast k as
  let B0 := TCFormula.atLeast l bs
  have has_dep : Depth1 as := st.mem_or_neg_atLeast_depth1 h_hi List.mem_cons_self
  have hbs_dep : Depth1 bs :=
    st.mem_or_atLeast_depth1 h_hi (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s1, e1, hIR⟩ := step_atLeastConsIntroRight st l hb_dep hbs_dep
  obtain ⟨s2, e2, hEH⟩ := step_atLeastConsElimHead s1 k ha_dep has_dep
  obtain ⟨s3, e3, hIL⟩ := step_atLeastConsIntroLeft s2 l hb_dep hbs_dep
  obtain ⟨s4, e4, hET⟩ := step_atLeastConsElimTail s3 k ha_dep has_dep
  obtain ⟨s5, e5, hhi'⟩ := cutAt s4 B (A.neg :: B1 :: ctx) h_hi hIR
  obtain ⟨s6, e6, hm1⟩ := cutAt s5 A (A1.neg :: a :: B1 :: ctx) hEH hhi'
  obtain ⟨s7, e7, hm2⟩ := cutAt s6 a (A1.neg :: b :: B1 :: ctx) hm1 hab
  obtain ⟨s8, e8, hHead⟩ := cutAt s7 b (A1.neg :: B0.neg :: B1 :: ctx) hm2 hIL
  obtain ⟨s9, e9, ht1⟩ := cutAt s8 A (A1.neg :: A0 :: B1 :: ctx) hET hhi'
  obtain ⟨s10, e10, hTail⟩ := cutAt s9 A0 (A1.neg :: B0 :: B1 :: ctx) ht1 h_lo
  obtain ⟨s11, e11, hm⟩ := cutAt s10 B0 (A1.neg :: B1 :: ctx) hTail hHead
  exact ⟨s11, ⟨by grind, by grind [TCFormula.subSize_neg, TCFormula.subSize_pos]⟩, hm⟩

/-- Shifted-threshold cons step at threshold `k = 0`. -/
theorem step_shift_zero (st : DepthProof Γ 3)
    (h_p_b : .or [pLit.neg, b] ∈ st.lines)
    (hH0 : .or ((TCFormula.atLeast 0 as).neg :: .atLeast 1 bs :: (ps ++ [pLit])) ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (240 * stepB a b as bs (pLit :: ps)) ∧
      .or ((TCFormula.atLeast 0 (a :: as)).neg :: .atLeast 1 (b :: bs) :: ps) ∈ st'.lines := by
  let B1 := TCFormula.atLeast 1 (b :: bs)
  let B0 := TCFormula.atLeast 0 bs
  have has_dep : Depth1 as := st.mem_or_neg_atLeast_depth1 hH0 List.mem_cons_self
  have hbs_dep : Depth1 bs :=
    st.mem_or_atLeast_depth1 hH0 (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s1, e1, hIL⟩ := step_atLeastConsIntroLeft st 0 hb_dep hbs_dep
  obtain ⟨s2, e2, hm1⟩ := cutAt s1 b [pLit.neg, B0.neg, B1] h_p_b hIL
  obtain ⟨s3, e3, hZb⟩ := step_atLeastZero s2 hbs_dep
  obtain ⟨s4, e4, hmUT⟩ := cutAt s3 B0 [pLit.neg, B1] hZb hm1
  obtain ⟨s5, e5, hZa⟩ := step_atLeastZero s4 has_dep
  obtain ⟨s6, e6, hmUF1⟩ := cutAt s5 (.atLeast 0 as) (.atLeast 1 bs :: pLit :: ps) hZa hH0
  obtain ⟨s7, e7, hIR0⟩ := step_atLeastConsIntroRight s6 0 hb_dep hbs_dep
  obtain ⟨s8, e8, hmUF⟩ := cutAt s7 (.atLeast 1 bs) (B1 :: pLit :: ps) hmUF1 hIR0
  obtain ⟨s9, e9, hmPre⟩ := cutAt s8 pLit (B1 :: ps) hmUF hmUT
  obtain ⟨s10, e10, hmFin⟩ := step_weaken s9 hmPre
    (gs := (TCFormula.atLeast 0 (a :: as)).neg :: B1 :: ps) (fun _ => List.mem_cons_of_mem _)
    (depth_or_le_of_add_one_le fun x hx => (List.mem_cons.mp hx).elim
      (by grind [TCFormula.depth_neg, depth_atLeast_cons_le (m := 0) ha_dep has_dep])
      (s9.mem_or_depth_le hmPre))
  exact ⟨s10, ⟨by grind, by grind [TCFormula.subSize_neg, TCFormula.subSize_pos]⟩, hmFin⟩

/-- Shifted-threshold cons step at threshold `k = k' + 1`. -/
theorem step_shift_succ (st : DepthProof Γ 3) (k' : ℕ)
    (h_not_a : .or [a.neg, pLit.neg] ∈ st.lines)
    (h_a_b : .or [a.neg, b] ∈ st.lines) (h_p_b : .or [pLit.neg, b] ∈ st.lines)
    (h_mono : .or [(TCFormula.atLeast (k' + 1) as).neg, .atLeast (k' + 1) bs] ∈ st.lines)
    (hH_hi : .or ((TCFormula.atLeast (k' + 1) as).neg :: .atLeast (k' + 2) bs :: (ps ++ [pLit])) ∈
      st.lines)
    (hH_lo : .or ((TCFormula.atLeast k' as).neg :: .atLeast (k' + 1) bs :: (ps ++ [pLit])) ∈
      st.lines)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (240 * stepB a b as bs (pLit :: ps)) ∧
      .or ((TCFormula.atLeast (k' + 1) (a :: as)).neg ::
        .atLeast (k' + 2) (b :: bs) :: ps) ∈ st'.lines := by
  let A1 := TCFormula.atLeast (k' + 1) (a :: as)
  let B2 := TCFormula.atLeast (k' + 2) (b :: bs)
  let A := TCFormula.atLeast (k' + 1) as
  let B := TCFormula.atLeast (k' + 1) bs
  have has_dep : Depth1 as := st.mem_or_neg_atLeast_depth1 hH_hi List.mem_cons_self
  have hbs_dep : Depth1 bs :=
    st.mem_or_atLeast_depth1 hH_hi (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s1, e1, hIL⟩ := step_atLeastConsIntroLeft st (k' + 1) hb_dep hbs_dep
  obtain ⟨s2, e2, hm1⟩ := cutAt s1 b [pLit.neg, B.neg, B2] h_p_b hIL
  obtain ⟨s3, e3, hmU2⟩ := cutAt s2 B [pLit.neg, A.neg, B2] h_mono hm1
  obtain ⟨s4, e4, hEH⟩ := step_atLeastConsElimHead s3 k' ha_dep has_dep
  obtain ⟨s5, e5, hmUT1⟩ := cutAt s4 a [pLit.neg, A1.neg, A] hEH h_not_a
  obtain ⟨s6, e6, hmUT⟩ := cutAt s5 A [pLit.neg, A1.neg, B2] hmUT1 hmU2
  obtain ⟨s7, e7, hm_hi⟩ := step_weaken_sub s6 hH_hi
    (gs := A.neg :: .atLeast (k' + 2) bs :: pLit :: ps)
  obtain ⟨s8, e8, hm_lo⟩ := step_weaken_sub s7 hH_lo
    (gs := (TCFormula.atLeast k' as).neg :: B :: pLit :: ps)
  obtain ⟨s9, e9, hmUF⟩ := step_atLeast_cons_mono s8 (ctx := pLit :: ps)
    (by grind) (by grind) hm_lo ha_dep hb_dep
  obtain ⟨s10, e10, hmFin⟩ := cutAt s9 pLit (A1.neg :: B2 :: ps) hmUF hmUT
  exact ⟨s10, ⟨by grind, by grind [TCFormula.subSize_neg, TCFormula.subSize_pos]⟩, hmFin⟩

/-- One cons step for proving `¬Th_{k'+1}(a :: as)` from `¬Th_{k'+1}(as)` and `¬Th_{k'}(as)`. -/
theorem step_top_contradiction_cons (st : DepthProof Γ 3) (k' : ℕ)
    (h_hi : .or [(TCFormula.atLeast (k' + 1) as).neg] ∈ st.lines)
    (h_lo : .or [(TCFormula.atLeast k' as).neg] ∈ st.lines)
    (ha_dep : a.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (22 * (TCFormula.or (a :: as)).subSize) ∧
      .or [(TCFormula.atLeast (k' + 1) (a :: as)).neg] ∈ st'.lines := by
  have has_dep : Depth1 as := st.mem_or_neg_atLeast_depth1 h_hi List.mem_cons_self
  obtain ⟨s1, e1, hET⟩ := step_atLeastConsElimTail st k' ha_dep has_dep
  obtain ⟨s2, e2, hm1⟩ := cutAt s1 (.atLeast (k' + 1) as)
    [(TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast k' as] hET h_hi
  obtain ⟨s3, e3, hm2⟩ := cutAt s2 (.atLeast k' as)
    [(TCFormula.atLeast (k' + 1) (a :: as)).neg] hm1 h_lo
  exact ⟨s3, ⟨by grind, by grind [TCFormula.subSize_neg, TCFormula.subSize_pos]⟩, hm2⟩

end ThresholdSteps

end Cslib.Logic.PL.TC0Frege.Internal
