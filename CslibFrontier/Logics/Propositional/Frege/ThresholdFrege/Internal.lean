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
  ⟨h₁.subset.trans h₂.subset, by have := h₁.size_le; have := h₂.size_le; omega⟩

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
  foldChain (fun m L => ∀ j < m, P j L) stepBudget K st (fun _ h => by omega)
    fun k hk s hs hprev => by
      obtain ⟨s', e', hk'⟩ := hstep k hk s hs hprev
      exact ⟨s', e', fun j hj =>
        (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun hlt => hmono e'.subset (hprev j hlt))
          (fun heq => heq ▸ hk')⟩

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
    (h : (TCFormula.atLeast k fs).depth ≤ 2) : Depth1 fs := fun x hx => by
  have heq : (TCFormula.atLeast k fs).depth = (TCFormula.or fs).depth := by
    cases fs <;> simp
  have hlt := TCFormula.depth_lt_of_mem_or hx
  omega

private theorem DepthProof.mem_or_atLeast_depth1 {Γ : List (TCFormula V)}
    {st : DepthProof Γ 3} {gs fs : List (TCFormula V)} {k : ℕ}
    (hmem : .or gs ∈ st.lines) (hx : .atLeast k fs ∈ gs) : Depth1 fs :=
  depth1_of_depth_atLeast_le_two (k := k) (by have := st.mem_or_depth_le hmem hx; omega)

private theorem DepthProof.mem_or_neg_atLeast_depth1 {Γ : List (TCFormula V)}
    {st : DepthProof Γ 3} {gs fs : List (TCFormula V)} {k : ℕ}
    (hmem : .or gs ∈ st.lines) (hx : (TCFormula.atLeast k fs).neg ∈ gs) : Depth1 fs :=
  depth1_of_depth_atLeast_le_two (k := k) (by
    have := st.mem_or_depth_le hmem hx
    rw [TCFormula.depth_neg] at this
    omega)

/-- Depth bound preserved by negation. -/
theorem depth_neg_le {f : TCFormula V} {d : ℕ} (h : f.depth ≤ d) : f.neg.depth ≤ d :=
  TCFormula.depth_neg f ▸ h

private theorem depth_or_le_of_add_one_le {fs : List (TCFormula V)} {d : ℕ}
    (h : ∀ x ∈ fs, x.depth + 1 ≤ d) : (TCFormula.or fs).depth ≤ d := by
  cases d with
  | zero =>
    cases fs with
    | nil => simp
    | cons x _ =>
      have := h x List.mem_cons_self
      omega
  | succ d' =>
    exact TCFormula.depth_or_le fun x hx => by
      have := h x hx
      omega

/-- Binary disjunction of depth-`≤ 2` formulas has depth `≤ 3`. -/
theorem depth_or_pair_le_three {x y : TCFormula V}
    (hx : x.depth ≤ 2) (hy : y.depth ≤ 2) : (TCFormula.or [x, y]).depth ≤ 3 :=
  TCFormula.depth_or_le fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption

private theorem depth_or_triple_le_three {x y z : TCFormula V}
    (hx : x.depth ≤ 2) (hy : y.depth ≤ 2) (hz : z.depth ≤ 2) :
    (TCFormula.or [x, y, z]).depth ≤ 3 :=
  TCFormula.depth_or_le fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> assumption

private theorem depth_or_append_singleton_le_three {ls : List (TCFormula V)} {u : TCFormula V}
    (hls : Depth1 ls) (hu : u.depth ≤ 2) : (TCFormula.or (ls ++ [u])).depth ≤ 3 :=
  TCFormula.depth_or_le fun x hx =>
    (List.mem_append.mp hx).elim (fun h => (hls x h).trans (by omega))
      (fun h => (List.mem_singleton.mp h) ▸ hu)

private theorem depth_atLeast_cons_le {m : ℕ} {a : TCFormula V} {as : List (TCFormula V)}
    (ha : a.depth ≤ 1) (has : Depth1 as) : (TCFormula.atLeast m (a :: as)).depth ≤ 2 :=
  TCFormula.depth_atLeast_le fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha) (has x)

/-- Tree-node size of the empty disjunction `.or []`. -/
theorem subSize_or_nil : (TCFormula.or ([] : List (TCFormula V))).subSize = 1 := by simp

/-- Tree-node size of a cons disjunction `.or (a :: as)`. -/
theorem subSize_or_cons (a : TCFormula V) (as : List (TCFormula V)) :
    (TCFormula.or (a :: as)).subSize = a.subSize + (TCFormula.or as).subSize := by
  simp only [TCFormula.subSize_or, List.map_cons, List.sum_cons]
  omega

private theorem subSize_or_append_singleton (ls : List (TCFormula V)) (u : TCFormula V) :
    (TCFormula.or (ls ++ [u])).subSize = (TCFormula.or ls).subSize + u.subSize := by
  simp only [TCFormula.subSize_or, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-- Every threshold gate has the same syntax-tree size as the disjunction of its inputs. -/
theorem subSize_atLeast_eq_or (m : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast m fs).subSize = (TCFormula.or fs).subSize := by
  simp only [TCFormula.subSize_atLeast, TCFormula.subSize_or]

/-- Combined local size budget for a cons-step relating `(a :: as)` and `(b :: bs)` in context
`ctx`. -/
abbrev stepB (a b : TCFormula V) (as bs ctx : List (TCFormula V)) : ℕ :=
  a.subSize + b.subSize + (TCFormula.or as).subSize + (TCFormula.or bs).subSize +
    (TCFormula.or ctx).subSize

private theorem four_le_stepB (a b : TCFormula V) (as bs ctx : List (TCFormula V)) :
    4 ≤ stepB a b as bs ctx := by
  have := a.subSize_pos
  have := b.subSize_pos
  have := (TCFormula.or as).subSize_pos
  have := (TCFormula.or bs).subSize_pos
  dsimp only [stepB]
  omega

/-! ### Generic depth-`3` rule and threshold derivation steps -/

section ThresholdSteps

variable {Γ : List (TCFormula V)} {a b pLit : TCFormula V} {as bs ctx ps fs gs : List (TCFormula V)}

/-- Weaken a disjunction already in `st` to `.or gs`, adding one line. -/
theorem step_weaken {d : ℕ} (st : DepthProof Γ d)
    (hmem : .or fs ∈ st.lines) (hsub : ∀ x ∈ fs, x ∈ gs) (hd : (TCFormula.or gs).depth ≤ d) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or gs).subSize ∧ .or gs ∈ st'.lines :=
  st.stepPush (st.proof.weaken hmem hsub) hd

private theorem step_weaken_sub {d : ℕ} (st : DepthProof Γ d) (hmem : .or fs ∈ st.lines)
    (hsub : ∀ x ∈ fs, x ∈ gs := by grind) (hrev : ∀ x ∈ gs, x ∈ fs := by grind) :
    ∃ st' : DepthProof Γ d, st.Extends st' (TCFormula.or gs).subSize ∧ .or gs ∈ st'.lines :=
  step_weaken st hmem hsub
    (depth_or_le_of_add_one_le fun _ hx => st.mem_or_depth_le hmem (hrev _ hx))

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
  obtain ⟨st', e, hm⟩ := st.stepPush (st.proof.atLeastNil k)
    (TCFormula.depth_or_le fun _ hx => by rw [List.mem_singleton.mp hx]; simp)
  exact ⟨st', e.mono (by simp), hm⟩

private theorem step_atLeastConsIntroRight (st : DepthProof Γ 3) (k : ℕ)
    (ha : a.depth ≤ 1) (hfs : Depth1 fs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) fs).neg, .atLeast (k + 1) (a :: fs)] ∈ st'.lines :=
  st.stepPush (st.proof.atLeastConsIntroRight k a fs)
    (depth_or_pair_le_three (depth_neg_le (TCFormula.depth_atLeast_le hfs))
      (depth_atLeast_cons_le ha hfs))

private theorem step_atLeastConsIntroLeft (st : DepthProof Γ 3) (k : ℕ)
    (ha : a.depth ≤ 1) (hfs : Depth1 fs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)]).subSize ∧
      .or [a.neg, (TCFormula.atLeast k fs).neg, .atLeast (k + 1) (a :: fs)] ∈ st'.lines :=
  st.stepPush (st.proof.atLeastConsIntroLeft k a fs)
    (depth_or_triple_le_three (depth_neg_le (ha.trans (by omega)))
      (depth_neg_le (TCFormula.depth_atLeast_le hfs)) (depth_atLeast_cons_le ha hfs))

private theorem step_atLeastConsElimHead (st : DepthProof Γ 3) (k : ℕ)
    (ha : a.depth ≤ 1) (hfs : Depth1 fs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
          .atLeast (k + 1) fs, a]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg, .atLeast (k + 1) fs, a] ∈ st'.lines :=
  st.stepPush (st.proof.atLeastConsElimHead k a fs)
    (depth_or_triple_le_three (depth_neg_le (depth_atLeast_cons_le ha hfs))
      (TCFormula.depth_atLeast_le hfs) (ha.trans (by omega)))

private theorem step_atLeastConsElimTail (st : DepthProof Γ 3) (k : ℕ)
    (ha : a.depth ≤ 1) (hfs : Depth1 fs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st'
        (TCFormula.or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
          .atLeast (k + 1) fs, .atLeast k fs]).subSize ∧
      .or [(TCFormula.atLeast (k + 1) (a :: fs)).neg,
        .atLeast (k + 1) fs, .atLeast k fs] ∈ st'.lines :=
  st.stepPush (st.proof.atLeastConsElimTail k a fs)
    (depth_or_triple_le_three (depth_neg_le (depth_atLeast_cons_le ha hfs))
      (TCFormula.depth_atLeast_le hfs) (TCFormula.depth_atLeast_le hfs))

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
    have hd_c : (TCFormula.or (c :: target)).depth ≤ d :=
      depth_or_le_of_add_one_le fun x hx => (List.mem_cons.mp hx).elim (· ▸ hc_dep) (ht_dep x)
    have hd_nc : (TCFormula.or (c.neg :: target)).depth ≤ d :=
      depth_or_le_of_add_one_le fun x hx =>
        (List.mem_cons.mp hx).elim (fun h => h ▸ by rw [TCFormula.depth_neg]; exact hc_dep)
          (ht_dep x)
    have hd_tt : (TCFormula.or (target ++ target)).depth ≤ d :=
      depth_or_le_of_add_one_le fun x hx => (List.mem_append.mp hx).elim (ht_dep x) (ht_dep x)
    obtain ⟨st₁, e₁, hm₁⟩ := step_weaken st h1 (fun x hx =>
      (hsub1 x hx).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _)) hd_c
    obtain ⟨st₂, e₂, hm₂⟩ := step_weaken st₁ (e₁.mem h2) (fun x hx =>
      (hsub2 x hx).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _)) hd_nc
    obtain ⟨st₃, e₃, hm₃⟩ := st₂.stepPush (st₂.proof.cut (e₂.mem hm₁) hm₂) hd_tt
    obtain ⟨st₄, e₄, hm₄⟩ := step_weaken st₃ hm₃
      (fun _ hx => (List.mem_append.mp hx).elim id id) hd_t
    refine ⟨st₄, ((e₁.trans e₂).trans e₃ |>.trans e₄).mono ?_, hm₄⟩
    have hsz_c := subSize_or_cons c target
    have hsz_nc : (TCFormula.or (c.neg :: target)).subSize =
        c.subSize + (TCFormula.or target).subSize := by
      rw [subSize_or_cons, TCFormula.subSize_neg]
    have hsz_tt :
        (TCFormula.or (target ++ target)).subSize ≤ 2 * (TCFormula.or target).subSize := by
      simp only [TCFormula.subSize_or, List.map_append, List.sum_append]
      omega
    omega
  · obtain ⟨st₁, e₁, hm₁⟩ := step_weaken st h1 (fun x hx =>
      (hsub1 x hx).elim (fun h => absurd (h ▸ hx) hc) id) hd_t
    exact ⟨st₁, e₁.mono (by omega), hm₁⟩

private theorem step_unmerge_swap (st : DepthProof Γ 3) {u : TCFormula V}
    (hmem : .or (gs ++ [u]) ∈ st.lines) (hgs : Depth1 gs) (hu : u.depth ≤ 2) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (2 + 2 * u.subSize + 2 * (TCFormula.or gs).subSize) ∧
      .or [u, .or gs] ∈ st'.lines := by
  obtain ⟨s₁, e₁, hm₁⟩ := st.stepPush
    (st.proof.orUnmerge (fs₁ := []) (fs₂ := gs) (fs₃ := [u]) hmem)
    (depth_or_pair_le_three (TCFormula.depth_or_le hgs) hu)
  obtain ⟨s₂, e₂, hm₂⟩ := step_weaken_sub s₁ (gs := [u, .or gs]) hm₁
  refine ⟨s₂, (e₁.trans e₂).mono ?_, hm₂⟩
  simp only [List.nil_append, List.cons_append, subSize_or_cons, subSize_or_nil]
  omega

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
  obtain ⟨s₃, e₃, hm₃⟩ := step_weaken s₂ hm₂ (fun x hx =>
    (List.mem_append.mp hx).elim (fun h => List.mem_append_left _ (hsub x h))
      (List.mem_append_right _)) (depth_or_append_singleton_le_three hgs hd_nf)
  obtain ⟨s₄, e₄, hm₄⟩ := step_unmerge_swap s₃ hm₃ hgs hd_nf
  refine ⟨s₄, (((e₁.trans e₂).trans e₃).trans e₄).mono ?_, hm₄⟩
  simp only [List.nil_append, subSize_or_append_singleton, subSize_or_cons, subSize_or_nil,
    TCFormula.subSize_neg]
  omega

/-- Derive `¬p ∨ (⋁ gs)` whenever `p ∈ gs` and every element of `gs` has depth `≤ 1`. -/
theorem step_mem_imp_or (st : DepthProof Γ 3) {p : TCFormula V}
    (hp : p ∈ gs) (hgs : Depth1 gs) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (3 + 5 * p.subSize + 3 * (TCFormula.or gs).subSize) ∧
      .or [p.neg, .or gs] ∈ st'.lines := by
  have hdp : p.depth ≤ 2 := (hgs p hp).trans (by omega)
  have hd_np : p.neg.depth ≤ 2 := depth_neg_le hdp
  obtain ⟨s₁, e₁, hm₁⟩ := st.stepPush (st.proof.excludedMiddle p) (depth_or_pair_le_three hdp hd_np)
  obtain ⟨s₂, e₂, hm₂⟩ := step_weaken s₁ hm₁ (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ List.mem_cons_self)
    (depth_or_append_singleton_le_three hgs hd_np)
  obtain ⟨s₃, e₃, hm₃⟩ := step_unmerge_swap s₂ hm₂ hgs hd_np
  refine ⟨s₃, ((e₁.trans e₂).trans e₃).mono ?_, hm₃⟩
  simp only [subSize_or_append_singleton, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg]
  omega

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
  have has_dep : Depth1 as := st.mem_or_neg_atLeast_depth1 h_hi List.mem_cons_self
  have hbs_dep : Depth1 bs :=
    st.mem_or_atLeast_depth1 h_hi (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s1, e1, hIR⟩ := step_atLeastConsIntroRight st l hb_dep hbs_dep
  obtain ⟨s2, e2, hEH⟩ := step_atLeastConsElimHead s1 k ha_dep has_dep
  obtain ⟨s3, e3, hIL⟩ := step_atLeastConsIntroLeft s2 l hb_dep hbs_dep
  obtain ⟨s4, e4, hET⟩ := step_atLeastConsElimTail s3 k ha_dep has_dep
  have e04 := ((e1.trans e2).trans e3).trans e4
  have hIR4 : _ ∈ s4.lines := e4.mem (e3.mem (e2.mem hIR))
  -- Head-contributes branch: `¬Th_{k+1}(a::as) ∨ ¬Th_l(bs) ∨ Th_{l+1}(b::bs) ∨ ctx`.
  obtain ⟨s5, e5, hm1⟩ := step_cut_sub s4 a
    [(TCFormula.atLeast (k + 1) (a :: as)).neg, .atLeast (k + 1) as, b]
    (e4.mem (e3.mem hEH)) (e04.mem hab)
  obtain ⟨s6, e6, hm2⟩ := step_cut_sub s5 (.atLeast (k + 1) as)
    ((TCFormula.atLeast (k + 1) (a :: as)).neg :: b :: .atLeast (l + 1) bs :: ctx)
    hm1 (e5.mem (e04.mem h_hi))
  obtain ⟨s7, e7, hm3⟩ := step_cut_sub s6 (.atLeast (l + 1) bs)
    ((TCFormula.atLeast (k + 1) (a :: as)).neg :: b :: .atLeast (l + 1) (b :: bs) :: ctx)
    hm2 (e6.mem (e5.mem hIR4))
  obtain ⟨s8, e8, hHead⟩ := step_cut_sub s7 b
    ((TCFormula.atLeast (k + 1) (a :: as)).neg :: (TCFormula.atLeast l bs).neg ::
      .atLeast (l + 1) (b :: bs) :: ctx)
    hm3 (e7.mem (e6.mem (e5.mem (e4.mem hIL))))
  have e48 := ((e5.trans e6).trans e7).trans e8
  -- Tail-contributes branch: `¬Th_{k+1}(a::as) ∨ Th_l(bs) ∨ Th_{l+1}(b::bs) ∨ ctx`.
  obtain ⟨s9, e9, ht1⟩ := step_cut_sub s8 (.atLeast (k + 1) as)
    ((TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast k as :: .atLeast (l + 1) bs :: ctx)
    (e48.mem hET) (e48.mem (e04.mem h_hi))
  obtain ⟨s10, e10, ht2⟩ := step_cut_sub s9 (.atLeast (l + 1) bs)
    ((TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast k as ::
      .atLeast (l + 1) (b :: bs) :: ctx)
    ht1 (e9.mem (e48.mem hIR4))
  obtain ⟨s11, e11, hTail⟩ := step_cut_sub s10 (.atLeast k as)
    ((TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast l bs ::
      .atLeast (l + 1) (b :: bs) :: ctx)
    ht2 (e10.mem (e9.mem (e48.mem (e04.mem h_lo))))
  obtain ⟨s12, e12, hm⟩ := step_cut_sub s11 (.atLeast l bs)
    ((TCFormula.atLeast (k + 1) (a :: as)).neg :: .atLeast (l + 1) (b :: bs) :: ctx)
    hTail (e11.mem (e10.mem (e9.mem hHead)))
  refine ⟨s12, (((((e04.trans e48).trans e9).trans e10).trans e11).trans e12).mono ?_, hm⟩
  have hBpos := four_le_stepB a b as bs ctx
  simp only [stepB, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or] at hBpos ⊢
  omega

/-- Shifted-threshold cons step at threshold `k = 0`. -/
theorem step_shift_zero (st : DepthProof Γ 3)
    (h_p_b : .or [pLit.neg, b] ∈ st.lines)
    (hH0 : .or ((TCFormula.atLeast 0 as).neg :: .atLeast 1 bs :: (ps ++ [pLit])) ∈ st.lines)
    (ha_dep : a.depth ≤ 1) (hb_dep : b.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (240 * stepB a b as bs (pLit :: ps)) ∧
      .or ((TCFormula.atLeast 0 (a :: as)).neg :: .atLeast 1 (b :: bs) :: ps) ∈ st'.lines := by
  have has_dep : Depth1 as := st.mem_or_neg_atLeast_depth1 hH0 List.mem_cons_self
  have hbs_dep : Depth1 bs :=
    st.mem_or_atLeast_depth1 hH0 (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s1, e1, hIL⟩ := step_atLeastConsIntroLeft st 0 hb_dep hbs_dep
  obtain ⟨s2, e2, hm1⟩ := step_cut_sub s1 b
    [pLit.neg, (TCFormula.atLeast 0 bs).neg, .atLeast 1 (b :: bs)] (e1.mem h_p_b) hIL
  obtain ⟨s3, e3, hZb⟩ := step_atLeastZero s2 hbs_dep
  obtain ⟨s4, e4, hmUT⟩ := step_cut_sub s3 (.atLeast 0 bs)
    [pLit.neg, .atLeast 1 (b :: bs)] hZb (e3.mem hm1)
  have e04 := ((e1.trans e2).trans e3).trans e4
  obtain ⟨sZ, eZ, hZa⟩ := step_atLeastZero s4 has_dep
  obtain ⟨sF1, eF1, hmUF1⟩ := step_cut_sub sZ (.atLeast 0 as)
    (.atLeast 1 bs :: pLit :: ps) hZa (eZ.mem (e04.mem hH0))
  obtain ⟨sF2, eF2, hIR0⟩ := step_atLeastConsIntroRight sF1 0 hb_dep hbs_dep
  obtain ⟨sF3, eF3, hmUF⟩ := step_cut_sub sF2 (.atLeast 1 bs)
    (.atLeast 1 (b :: bs) :: pLit :: ps) (eF2.mem hmUF1) hIR0
  obtain ⟨sPre, ePre, hmPre⟩ := step_cut_sub sF3 pLit
    (.atLeast 1 (b :: bs) :: ps) hmUF (eF3.mem (eF2.mem (eF1.mem (eZ.mem hmUT))))
  have hdFin : (TCFormula.or ((TCFormula.atLeast 0 (a :: as)).neg ::
      .atLeast 1 (b :: bs) :: ps)).depth ≤ 3 :=
    depth_or_le_of_add_one_le fun x hx => (List.mem_cons.mp hx).elim
      (fun h => h ▸ Nat.succ_le_succ (depth_neg_le (depth_atLeast_cons_le ha_dep has_dep)))
      (sPre.mem_or_depth_le hmPre)
  obtain ⟨sFin, eFin, hmFin⟩ := step_weaken sPre hmPre (fun _ => List.mem_cons_of_mem _) hdFin
  have eAll := ((((e04.trans eZ).trans eF1).trans eF2).trans eF3).trans ePre
  refine ⟨sFin, (eAll.trans eFin).mono ?_, hmFin⟩
  have hBpos := four_le_stepB a b as bs (pLit :: ps)
  simp only [stepB, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or] at hBpos ⊢
  omega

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
  have has_dep : Depth1 as := st.mem_or_neg_atLeast_depth1 hH_hi List.mem_cons_self
  have hbs_dep : Depth1 bs :=
    st.mem_or_atLeast_depth1 hH_hi (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s1, e1, hIL⟩ := step_atLeastConsIntroLeft st (k' + 1) hb_dep hbs_dep
  obtain ⟨s2, e2, hm1⟩ := step_cut_sub s1 b
    [pLit.neg, (TCFormula.atLeast (k' + 1) bs).neg, .atLeast (k' + 2) (b :: bs)] (e1.mem h_p_b) hIL
  obtain ⟨sC, e3, hmU2⟩ := step_cut_sub s2 (.atLeast (k' + 1) bs)
    [pLit.neg, (TCFormula.atLeast (k' + 1) as).neg, .atLeast (k' + 2) (b :: bs)]
    (e2.mem (e1.mem h_mono)) hm1
  have eC := (e1.trans e2).trans e3
  obtain ⟨sT1, eT1, hEH⟩ := step_atLeastConsElimHead sC k' ha_dep has_dep
  obtain ⟨sT2, eT2, hmUT1⟩ := step_cut_sub sT1 a
    [pLit.neg, (TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast (k' + 1) as]
    hEH (eT1.mem (eC.mem h_not_a))
  obtain ⟨sT3, eT3, hmUT⟩ := step_cut_sub sT2 (.atLeast (k' + 1) as)
    [pLit.neg, (TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast (k' + 2) (b :: bs)]
    hmUT1 (eT2.mem (eT1.mem hmU2))
  have e0T := ((eC.trans eT1).trans eT2).trans eT3
  obtain ⟨sF1, eF1, hm_hi⟩ := step_weaken_sub sT3 (e0T.mem hH_hi)
    (gs := (TCFormula.atLeast (k' + 1) as).neg :: .atLeast (k' + 2) bs :: pLit :: ps)
  obtain ⟨sF2, eF2, hm_lo⟩ := step_weaken_sub sF1 (eF1.mem (e0T.mem hH_lo))
    (gs := (TCFormula.atLeast k' as).neg :: .atLeast (k' + 1) bs :: pLit :: ps)
  obtain ⟨sF3, eF3, hmUF⟩ := step_atLeast_cons_mono sF2 (ctx := pLit :: ps)
    (eF2.mem (eF1.mem (e0T.mem h_a_b))) (eF2.mem hm_hi) hm_lo ha_dep hb_dep
  obtain ⟨sFin, eFin, hmFin⟩ := step_cut_sub sF3 pLit
    ((TCFormula.atLeast (k' + 1) (a :: as)).neg :: .atLeast (k' + 2) (b :: bs) :: ps)
    hmUF (eF3.mem (eF2.mem (eF1.mem hmUT)))
  refine ⟨sFin, ((((e0T.trans eF1).trans eF2).trans eF3).trans eFin).mono ?_, hmFin⟩
  have hBpos := four_le_stepB a b as bs (pLit :: ps)
  simp only [stepB, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
    subSize_atLeast_eq_or] at hBpos ⊢
  omega

/-- One cons step for proving `¬Th_{k'+1}(a :: as)` from `¬Th_{k'+1}(as)` and `¬Th_{k'}(as)`. -/
theorem step_top_contradiction_cons (st : DepthProof Γ 3) (k' : ℕ)
    (h_hi : .or [(TCFormula.atLeast (k' + 1) as).neg] ∈ st.lines)
    (h_lo : .or [(TCFormula.atLeast k' as).neg] ∈ st.lines)
    (ha_dep : a.depth ≤ 1) :
    ∃ st' : DepthProof Γ 3,
      st.Extends st' (22 * (TCFormula.or (a :: as)).subSize) ∧
      .or [(TCFormula.atLeast (k' + 1) (a :: as)).neg] ∈ st'.lines := by
  have has_dep : Depth1 as := st.mem_or_neg_atLeast_depth1 h_hi List.mem_cons_self
  obtain ⟨sC, eC, hET⟩ := step_atLeastConsElimTail st k' ha_dep has_dep
  obtain ⟨sD, eD, hmU1⟩ := step_cut_sub sC (.atLeast (k' + 1) as)
    [(TCFormula.atLeast (k' + 1) (a :: as)).neg, .atLeast k' as] hET (eC.mem h_hi)
  obtain ⟨sE, eE, hmU2⟩ := step_cut_sub sD (.atLeast k' as)
    [(TCFormula.atLeast (k' + 1) (a :: as)).neg] hmU1 (eD.mem (eC.mem h_lo))
  refine ⟨sE, ((eC.trans eD).trans eE).mono ?_, hmU2⟩
  have ha_pos := a.subSize_pos
  simp only [subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg, subSize_atLeast_eq_or]
  omega

end ThresholdSteps

end Cslib.Logic.PL.TC0Frege.Internal
