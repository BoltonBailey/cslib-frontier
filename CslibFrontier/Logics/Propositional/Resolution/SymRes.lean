/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Tactic.Linarith

/-!
# Global Symmetry-Rule Resolution (`SymRes`) and Quadratic `PHP^{n+1}_n`

Propositional resolution augmented with Krishnamurthy's global variable-permutation symmetry rule
[Urquhart1999] [Krishnamurthy1985], defined directly as a `Cslib.Logic.PL.LineProof` system
extending `Cslib.Logic.PL.CNF.resolutionRules` with the unary symmetry rule
`Cslib.Logic.PL.CNF.symmetryRules`:

* A permutation `π : Equiv.Perm V` is a **global symmetry** of `φ` (`Cslib.Logic.PL.CNF.IsSymmetry`)
  when relabelling every clause of `φ` by `π` yields a clause of `φ` up to literal-set equality.
* `Cslib.Logic.PL.CNF.IsSymProof` is `LineProof (symResolutionRules φ) {c | c ∈ φ}`, so ordinary
  resolution proofs embed directly via `isProof_iff_lineProof` and `LineProof.mono_rules`
  (`Cslib.Logic.PL.CNF.IsProof.isSymProof`, `Cslib.Logic.PL.CNF.RefutableInSize.symRefutableInSize`)
  and soundness follows directly from `LineProof.holds` and `resolutionRules_sound`
  (`Cslib.Logic.PL.CNF.SymRefutableInSize.not_satisfiable`).
* **Support-rigid collapse** (`Cslib.Logic.PL.CNF.symRefutableInSize_iff_refutableInSize_of_rigid`):
  every line of a `SymRes` proof only mentions variables in `φ.vars`, so if every global symmetry
  of `φ` fixes all variables occurring in `φ.vars` (even if ambient unused variables can be
  permuted), every symmetry step is a no-op and `SymRes` refutation size coincides with ordinary
  resolution refutation size.
* **Quadratic upper bound on `PHP^{n+1}_n`**
  (`Cslib.Logic.PL.CNF.symRefutableInSize_pigeonhole_succ`): this construction yields an explicit
  `(2 * n ^ 2 + 2 * n + 1)`-line `SymRes` refutation of Lean's `CNF.pigeonhole (n + 1) n`
  (counting all proof lines, including axiom introductions, resolution steps, and symmetry
  applications, on the encoding with pigeon clauses and pairwise hole exclusions). Urquhart
  [Urquhart1999, §2 and §3 Theorem 3.2, pp. 178–180] formalizes the global variable-permutation
  symmetry rule and credits Krishnamurthy [Krishnamurthy1985] with the polynomial pigeonhole
  refutation, counting inferences on the bipartite perfect-matching CNF.

## Main definitions

* `Cslib.Logic.PL.CNF.IsSymmetry`: global variable-permutation symmetries of a CNF formula.
* `Cslib.Logic.PL.CNF.symmetryRules`, `Cslib.Logic.PL.CNF.symResolutionRules`: the unary
  global-symmetry rule set and the combined `SymRes` rule set.
* `Cslib.Logic.PL.CNF.IsSymProof`, `Cslib.Logic.PL.CNF.SymRefutableInSize`: `SymRes` proofs
  (as `LineProof` derivations) and line-bounded `SymRes` refutability.

## Main results

* `Cslib.Logic.PL.CNF.IsProof.isSymProof`,
  `Cslib.Logic.PL.CNF.RefutableInSize.symRefutableInSize`: ordinary resolution embeds into `SymRes`
  with identical line count.
* `Cslib.Logic.PL.CNF.SymRefutableInSize.not_satisfiable`: soundness of `SymRes`.
* `Cslib.Logic.PL.CNF.symRefutableInSize_iff_refutableInSize_of_rigid`: collapse of `SymRes` to
  ordinary resolution on formulas whose symmetries fix `φ.vars`.
* `Cslib.Logic.PL.CNF.symRefutableInSize_pigeonhole_succ`: `(2 * n ^ 2 + 2 * n + 1)`-line `SymRes`
  refutation upper bound for `CNF.pigeonhole (n + 1) n`.

## References

* [B. Krishnamurthy, *Short proofs for tricky formulas*][Krishnamurthy1985]
* [A. Urquhart, *The symmetry rule in propositional logic*][Urquhart1999]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL.CNF

variable {V : Type*}

/-! ### Global symmetries and the `SymRes` proof system -/

/-- Global variable-permutation symmetry `π : Equiv.Perm V` preserving `φ` up to literal-set
equality on clauses. -/
@[expose] def IsSymmetry [DecidableEq V] (φ : CNF V) (π : Equiv.Perm V) : Prop :=
  ∀ c ∈ φ, ∃ d ∈ φ, (c.relabel π).toFinset = d.toFinset

/-- The unary global-symmetry inference rules for `φ`: from `c`, infer `c.relabel π` for any
global symmetry `π` of `φ`. -/
@[expose] def symmetryRules [DecidableEq V] (φ : CNF V) : Set (LineRule (Clause V)) :=
  {r | ∃ (c : Clause V) (π : Equiv.Perm V), φ.IsSymmetry π ∧ r = ⟨[c], c.relabel π⟩}

/-- The inference rules of global-symmetry resolution (`SymRes`) for `φ`: ordinary resolution
together with the unary global-symmetry rule. -/
@[expose] def symResolutionRules [DecidableEq V] (φ : CNF V) : Set (LineRule (Clause V)) :=
  resolutionRules V ∪ symmetryRules φ

/-- A global-symmetry resolution (`SymRes`) proof from `φ`, defined as a `LineProof` derivation over
`symResolutionRules φ`. -/
abbrev IsSymProof [DecidableEq V] (φ : CNF V) (ls : List (Clause V)) : Prop :=
  LineProof (symResolutionRules φ) {c | c ∈ φ} ls

/-- `φ` has a `SymRes` refutation of at most `s` lines (counting axiom introductions, resolution
steps, and global symmetry applications). -/
@[expose] def SymRefutableInSize [DecidableEq V] (φ : CNF V) (s : ℕ) : Prop :=
  ∃ ls, φ.IsSymProof ls ∧ [] ∈ ls ∧ ls.length ≤ s

/-! ### Inclusion, soundness, and support-rigid collapse -/

/-- Ordinary resolution proofs are `SymRes` proofs. -/
theorem IsProof.isSymProof [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) : φ.IsSymProof ls :=
  (isProof_iff_lineProof.1 h).mono_rules Set.subset_union_left

/-- Ordinary resolution refutability within `s` lines implies `SymRes` refutability within `s`
lines. -/
theorem RefutableInSize.symRefutableInSize [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSize s) : φ.SymRefutableInSize s :=
  h.imp fun _ h => ⟨h.1.isSymProof, h.2⟩

private theorem eval_comp_of_isSymmetry [DecidableEq V] {φ : CNF V} {π : Equiv.Perm V}
    (hπ : φ.IsSymmetry π) {σ : V → Bool} (hσ : φ.eval σ = true) :
    φ.eval (σ ∘ π) = true :=
  (eval_eq_true_iff _ φ).2 fun c hc =>
    let ⟨d, hd, hfin⟩ := hπ c hc
    (Clause.eval_relabel _ _ _).symm ▸
      Clause.eval_eq_true_of_subset hfin.superset ((eval_eq_true_iff σ φ).1 hσ d hd)

/-- **Soundness of `SymRes`**: a `SymRes`-refutable formula is unsatisfiable. -/
theorem SymRefutableInSize.not_satisfiable [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : φ.SymRefutableInSize s) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ls, hp, hnil, -⟩ := h
  have hholds := hp.holds (Sem := fun c => ∀ τ, φ.eval τ = true → c.eval τ = true)
    (fun c hc τ hτ => (eval_eq_true_iff τ φ).1 hτ c hc) fun r hr hp' τ hτ => match r, hr with
      | _, .inl hr => resolutionRules_sound hr fun p hp'' => hp' p hp'' τ hτ
      | _, .inr ⟨c, π, hπ, rfl⟩ => (Clause.eval_relabel _ _ _).symm ▸
          hp' c (.head _) (τ ∘ π) (eval_comp_of_isSymmetry hπ hτ)
  simpa using hholds [] hnil σ hσ

private theorem IsSymmetry.map_mem_vars [DecidableEq V] {φ : CNF V} {π : Equiv.Perm V}
    (hπ : φ.IsSymmetry π) {v : V} (hv : v ∈ φ.vars) : π v ∈ φ.vars := by
  obtain ⟨c, hc, b, hvb⟩ := mem_vars.1 hv
  obtain ⟨d, hd, hfin⟩ := hπ c hc
  exact mem_vars.2 ⟨d, hd, b, List.mem_toFinset.1 <| hfin ▸ List.mem_toFinset.2 <|
    Clause.mem_relabel_iff.2 ⟨v, hvb, rfl⟩⟩

private theorem IsSymProof.fst_mem_vars [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsSymProof ls) {c : Clause V} (hc : c ∈ ls) {l : Literal V} (hl : l ∈ c) :
    l.1 ∈ φ.vars :=
  h.holds (Sem := fun d => ∀ x ∈ d, x.1 ∈ φ.vars)
    (fun d hd x hx => mem_vars.2 ⟨d, hd, x.2, hx⟩)
    (fun r hr hp' x hx => match r, hr with
      | _, .inl hr => resolutionRules_fst_mem hr hp' hx
      | _, .inr ⟨c₀, π, hπ, rfl⟩ =>
        let ⟨u, hu, heq⟩ := Clause.mem_relabel_iff.1 hx
        heq ▸ hπ.map_mem_vars (hp' c₀ (.head _) (u, x.2) hu))
    c hc l hl

/-- **Support-rigid collapse**: if every global symmetry of `φ` fixes all variables occurring in
`φ.vars`, then `SymRes` refutation size coincides with ordinary resolution refutation size. -/
theorem symRefutableInSize_iff_refutableInSize_of_rigid [DecidableEq V] {φ : CNF V} {s : ℕ}
    (hrigid : ∀ π : Equiv.Perm V, φ.IsSymmetry π → ∀ v ∈ φ.vars, π v = v) :
    φ.SymRefutableInSize s ↔ φ.RefutableInSize s := by
  refine ⟨fun ⟨ls, hp, hnil, hlen⟩ => ?_, RefutableInSize.symRefutableInSize⟩
  suffices ∀ {ls}, φ.IsSymProof ls →
      ∃ ls', φ.IsProof ls' ∧ ls'.length ≤ ls.length ∧ ∀ c ∈ ls, c ∈ ls' by
    obtain ⟨ls', hp', hlen', hsub⟩ := this hp
    exact ⟨ls', hp', hsub [] hnil, hlen'.trans hlen⟩
  intro ls hp
  induction hp
  · exact ⟨[], .nil, le_rfl, by simp⟩
  all_goals obtain ⟨ls', hp', hlen', hs⟩ := ‹∃ _, _›
  · exact ⟨_ :: ls', hp'.mem ‹_›, Nat.succ_le_succ hlen', by grind⟩
  · rename_i hp₀ hr hp _
    rcases hr with ⟨c₁, c₂, v, hv₁, hv₂, rfl⟩ | ⟨c, π, hπ, rfl⟩
    · exact ⟨_, hp'.resolvent v (hs _ (hp _ (.head _))) (hs _ (hp _ (.tail _ (.head _)))) hv₁ hv₂,
        Nat.succ_le_succ hlen', by grind⟩
    · have hrel : c.relabel π = c := by
        rw [Clause.relabel, List.map_congr_left (g := id) fun ⟨v, _⟩ hl => by
          simp [hrigid π hπ v (IsSymProof.fst_mem_vars hp₀ (hp c (.head _)) hl)], List.map_id]
      exact ⟨ls', hp', hlen'.trans (Nat.le_succ _), by grind [hp c (.head _)]⟩

/-! ### Quadratic `SymRes` upper bound on `PHP^{n+1}_n` -/

private theorem symRuleStep [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsSymProof ls) (π : Equiv.Perm V) (hπ : φ.IsSymmetry π) {c : Clause V} (hc : c ∈ ls) :
    φ.IsSymProof (c.relabel π :: ls) :=
  h.step (Or.inr ⟨c, π, hπ, rfl⟩) fun | _, .head _ => hc

private theorem isSymmetry_pigeonhole_prodCongr {m n : ℕ}
    (σP : Equiv.Perm (Fin m)) (σH : Equiv.Perm (Fin n)) :
    (pigeonhole m n).IsSymmetry (Equiv.prodCongr σP σH) := by
  intro c hc
  rcases mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
  · refine ⟨pigeonClause n (σP i), mem_pigeonhole.2 (.inl ⟨σP i, rfl⟩), ?_⟩
    ext ⟨⟨p, h⟩, b⟩
    simp only [List.mem_toFinset, Clause.mem_relabel_iff, pigeonClause, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, Equiv.prodCongr_apply]
    exact ⟨fun ⟨_, ⟨j₀, h1, h2⟩, h3⟩ => ⟨σH j₀, by grind⟩,
      fun ⟨j₀, h1, h2⟩ => ⟨(i, σH.symm j₀), ⟨σH.symm j₀, by grind⟩, by grind⟩⟩
  · rcases lt_or_gt_of_ne (σP.injective.ne hii'.ne) with h | h
    · exact ⟨holeClause (σP i) (σP i') (σH j), mem_pigeonhole.2 (.inr ⟨_, _, _, h, rfl⟩), by
        ext; simp [holeClause, Clause.relabel]⟩
    · exact ⟨holeClause (σP i') (σP i) (σH j), mem_pigeonhole.2 (.inr ⟨_, _, _, h, rfl⟩), by
        ext; simp [holeClause, Clause.relabel, or_comm]⟩

private def IsPHPTailClause (n k : ℕ) (c : Clause (Fin (n + 1) × Fin n)) : Prop :=
  ∀ l ∈ c, ∃ (i : Fin (n + 1)) (j : Fin n), i.val ≤ k ∧ k ≤ j.val ∧ l = ((i, j), true)

private def IsPHPHoleElim (n k : ℕ) (p₀ : Fin (n + 1)) (h : Fin n)
    (c : Clause (Fin (n + 1) × Fin n)) : Prop :=
  ∀ l ∈ c, l = ((p₀, h), false) ∨
    ∃ (i : Fin (n + 1)) (j : Fin n), i.val ≤ k ∧ k + 1 ≤ j.val ∧ l = ((i, j), true)

private theorem php_sym_elim_range {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls : List (Clause V)} (hp : φ.IsSymProof ls) {d₀ : Clause V} (hd₀_mem : d₀ ∈ ls)
    {Q : Literal V → Prop} {m a : ℕ} (v : ℕ → V)
    (hd₀ : ∀ l ∈ d₀, Q l ∨ ∃ i < m, l = (v i, true))
    (hstep : ∀ r < m, ∀ ls', φ.IsSymProof ls' → (∀ c ∈ ls, c ∈ ls') →
      ∃ ext, φ.IsSymProof (ext ++ ls') ∧ ext.length ≤ a ∧
        ∃ h ∈ ext ++ ls', ∀ l ∈ h, l = (v r, false) ∨ Q l) :
    ∃ ext, φ.IsSymProof (ext ++ ls) ∧ ext.length ≤ (a + 1) * m ∧
      ∃ d ∈ ext ++ ls, ∀ l ∈ d, Q l := by
  induction m generalizing Q with
  | zero => exact ⟨[], hp, by simp, d₀, hd₀_mem, fun l hl => (hd₀ l hl).resolve_right (by simp)⟩
  | succ m ih =>
    obtain ⟨ext₁, hp₁, hlen₁, d, hdm, hd⟩ := ih (Q := fun l => Q l ∨ l = (v m, true))
      (fun l hl => (hd₀ l hl).elim (fun h => .inl (.inl h)) fun ⟨i, hi, h⟩ =>
        if hm : i = m then .inl (.inr (hm ▸ h)) else .inr ⟨i, by omega, h⟩)
      (fun r hr ls' hp' hs =>
        let ⟨ext, hpE, hlenE, h, hh, hprop⟩ := hstep r (Nat.lt_succ_of_lt hr) ls' hp' hs
        ⟨ext, hpE, hlenE, h, hh, fun l hl => (hprop l hl).imp_right .inl⟩)
    if hmem : (v m, true) ∈ d then
      obtain ⟨ext₂, hp₂, hlen₂, h, hh, hp⟩ := hstep m (Nat.lt_succ_self m) _ hp₁
        fun _ hc => List.mem_append_right _ hc
      rw [← List.append_assoc] at hp₂ hh
      if hneg : (v m, false) ∈ h then
        exact ⟨d.resolvent h (v m) :: (ext₂ ++ ext₁),
          lineProof_resolvent Set.subset_union_left hp₂ (v m)
            (by simpa only [List.append_assoc] using List.mem_append_right ext₂ hdm) hh hmem hneg,
          by simp only [List.length_cons, List.length_append, Nat.mul_succ]; omega, _, .head _,
          fun l hl => (Clause.mem_resolvent.1 hl).elim
            (fun p => (hd l p.1).resolve_right p.2) (fun p => (hp l p.1).resolve_left p.2)⟩
      else exact ⟨ext₂ ++ ext₁, hp₂, by simp only [List.length_append, Nat.mul_succ]; omega,
        h, hh, fun l hl => (hp l hl).resolve_left fun e => hneg (e ▸ hl)⟩
    else exact ⟨ext₁, hp₁, by simp only [Nat.mul_succ]; omega, d, hdm,
      fun l hl => (hd l hl).resolve_right fun e => hmem (e ▸ hl)⟩

private theorem php_sym_elim_hole (n : ℕ) {k : ℕ} (hk : k < n)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (hp : (pigeonhole (n + 1) n).IsSymProof ls)
    {gk : Clause (Fin (n + 1) × Fin n)} (hgk_mem : gk ∈ ls) (hgk : IsPHPTailClause n k gk) :
    ∃ extA : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extA ++ ls) ∧ extA.length ≤ 2 * (k + 1) ∧
      ∃ hh₀ ∈ extA ++ ls, IsPHPHoleElim n k ⟨k + 1, by omega⟩ ⟨k, hk⟩ hh₀ := by
  let p₀ : Fin (n + 1) := ⟨k + 1, by omega⟩
  let h₀ : Fin n := ⟨k, hk⟩
  let v : ℕ → Fin (n + 1) × Fin n := fun r => (⟨min r n, by omega⟩, h₀)
  refine php_sym_elim_range hp hgk_mem (a := 1) (m := k + 1) v
    (fun l hl => ?_) fun r hr _ hp' _ => ?_
  · obtain ⟨i, j, hi, hj, rfl⟩ := hgk l hl
    if hjk : j.val = k then
      exact .inr ⟨i.val, by omega, by grind [Fin.ext_iff]⟩
    else exact .inl (.inr ⟨i, j, hi, by omega, rfl⟩)
  · let i₀ : Fin (n + 1) := ⟨r, by omega⟩
    have hax : holeClause i₀ p₀ h₀ ∈ pigeonhole (n + 1) n :=
      mem_pigeonhole.2 (.inr ⟨i₀, p₀, h₀, by simp [Fin.lt_def, i₀, p₀]; omega, rfl⟩)
    exact ⟨[holeClause i₀ p₀ h₀], hp'.hyp hax, le_rfl, holeClause i₀ p₀ h₀, .head _, fun l hl => by
      simp only [holeClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      exact hl.imp (fun h => by simp [v, i₀, h, show min r n = r by omega]) .inl⟩

private theorem php_sym_mirror_holes (n : ℕ) {k : ℕ} (hk : k < n)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (hp : (pigeonhole (n + 1) n).IsSymProof ls)
    {hh₀ : Clause (Fin (n + 1) × Fin n)} (hh₀_mem : hh₀ ∈ ls)
    (hh₀_elim : IsPHPHoleElim n k ⟨k + 1, by omega⟩ ⟨k, hk⟩ hh₀) :
    ∃ extB : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extB ++ ls) ∧ extB.length ≤ k ∧
      ∀ j : Fin n, j.val ≤ k →
        ∃ hj ∈ extB ++ ls, IsPHPHoleElim n k ⟨k + 1, by omega⟩ j hj := by
  let h₀ : Fin n := ⟨k, hk⟩
  suffices ∀ r ≤ k, ∃ extB, (pigeonhole (n + 1) n).IsSymProof (extB ++ ls) ∧ extB.length ≤ r ∧
      ∀ j : Fin n, j.val < r → ∃ hj ∈ extB ++ ls, IsPHPHoleElim n k ⟨k + 1, by omega⟩ j hj by
    obtain ⟨extB, hpB, hlenB, hcovB⟩ := this k le_rfl
    exact ⟨extB, hpB, hlenB, fun j hj => if hlt : j.val < k then hcovB j hlt
      else ⟨hh₀, List.mem_append_right _ hh₀_mem,
        (Fin.ext (by dsimp [h₀]; omega) : j = h₀) ▸ hh₀_elim⟩⟩
  intro r hr
  induction r with
  | zero => exact ⟨[], hp, le_rfl, fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨extB, hpB, hlenB, hcovB⟩ := ih (by omega)
    let j₀ : Fin n := ⟨r, by omega⟩
    let π := Equiv.prodCongr (Equiv.refl (Fin (n + 1))) (Equiv.swap j₀ h₀)
    refine ⟨hh₀.relabel π :: extB,
      symRuleStep hpB π (isSymmetry_pigeonhole_prodCongr _ _) (List.mem_append_right _ hh₀_mem),
      by simp only [List.length_cons]; omega, fun j hj =>
        if hjr : j.val < r then let ⟨c, hm, hc⟩ := hcovB j hjr; ⟨c, .tail _ hm, hc⟩
        else ⟨hh₀.relabel π, .head _, (Fin.ext (by dsimp [j₀]; omega) : j = j₀) ▸ fun _ hl => by
          obtain ⟨⟨p', q'⟩, hl₀, heq⟩ := Clause.mem_relabel_iff.1 hl
          rcases hh₀_elim _ hl₀ with hneg | ⟨i, j', hik, hkj', heq'⟩
          · exact .inl (by simp [π, h₀] at heq; grind)
          · have hsw : Equiv.swap j₀ h₀ j' = j' := Equiv.swap_apply_of_ne_of_ne
              (ne_of_apply_ne Fin.val (by dsimp [j₀]; omega))
              (ne_of_apply_ne Fin.val (by dsimp [h₀]; omega))
            exact .inr ⟨i, j', hik, hkj', by simp [π] at heq; grind⟩⟩⟩

private theorem php_sym_resolve_pigeon (n : ℕ) {k : ℕ} (hk : k < n)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (hp : (pigeonhole (n + 1) n).IsSymProof ls)
    (hcov : ∀ j : Fin n, j.val ≤ k →
      ∃ hj ∈ ls, IsPHPHoleElim n k ⟨k + 1, by omega⟩ j hj) :
    ∃ extC : List (Clause (Fin (n + 1) × Fin n)),
      (pigeonhole (n + 1) n).IsSymProof (extC ++ ls) ∧ extC.length ≤ k + 2 ∧
      ∃ gk' ∈ extC ++ ls, IsPHPTailClause n (k + 1) gk' := by
  let p₀ : Fin (n + 1) := ⟨k + 1, by omega⟩
  let pc := pigeonClause n p₀
  let v : ℕ → Fin (n + 1) × Fin n := fun r => (p₀, ⟨min r (n - 1), by omega⟩)
  obtain ⟨extC, hpC, hlenC, gk', hgk'_mem, hgk'⟩ :=
    php_sym_elim_range (Q := fun l => ∃ (i : Fin (n + 1)) (j : Fin n),
        i.val ≤ k + 1 ∧ k + 1 ≤ j.val ∧ l = ((i, j), true))
      (hp.hyp (mem_pigeonhole.2 (.inl ⟨p₀, rfl⟩))) (.head _) (a := 0) (m := k + 1) v
      (fun l hl => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
        if hjk : j.val ≤ k then
          exact .inr ⟨j.val, by omega, by simp [v, show min j.val (n - 1) = j.val by omega]⟩
        else exact .inl ⟨p₀, j, le_rfl, by omega, rfl⟩)
      (fun r hr _ hp' hs =>
        let ⟨hj, hhj_mem, hhj⟩ := hcov ⟨r, by omega⟩ (Nat.le_of_lt_succ hr)
        ⟨[], hp', le_rfl, hj, hs hj (.tail _ hhj_mem), fun l hl =>
          (hhj l hl).elim (fun h => .inl (by simp [v, p₀, h, show min r (n - 1) = r by omega]))
            fun ⟨i, j, _, hkj, h⟩ => .inr ⟨i, j, by omega, hkj, h⟩⟩)
  exact ⟨extC ++ [pc], by simpa only [List.append_assoc, List.singleton_append] using hpC,
    by simp only [List.length_append, List.length_singleton]; omega,
    gk', by simpa only [List.append_assoc, List.singleton_append] using hgk'_mem, hgk'⟩

/-- **Quadratic `(2 * n ^ 2 + 2 * n + 1)`-line `SymRes` refutation upper bound for `PHP^{n+1}_n`**
(adaptation of [Urquhart1999, §2 and §3 Theorem 3.2, pp. 178–180], which credits
[Krishnamurthy1985]): this construction yields a `SymRes` refutation of Lean's
`CNF.pigeonhole (n + 1) n` (pigeon clauses and pairwise hole exclusions, rather than Urquhart's
bipartite perfect-matching CNF) with at most `2 * n ^ 2 + 2 * n + 1` total proof lines under the
all-lines metric `SymRefutableInSize` (charging axiom introductions, resolution steps, and global
symmetry applications, rather than counting inferences only). -/
theorem symRefutableInSize_pigeonhole_succ (n : ℕ) :
    (CNF.pigeonhole (n + 1) n).SymRefutableInSize (2 * n ^ 2 + 2 * n + 1) := by
  suffices ∀ k ≤ n, ∃ ls, (pigeonhole (n + 1) n).IsSymProof ls ∧
      ls.length ≤ 2 * k ^ 2 + 2 * k + 1 ∧ ∃ gk ∈ ls, IsPHPTailClause n k gk by
    obtain ⟨ls, hp, hlen, gn, hgn_mem, hgn⟩ := this n le_rfl
    exact ⟨ls, hp, (List.eq_nil_iff_forall_not_mem.2 fun l hl =>
      let ⟨_, j, _, hnj, _⟩ := hgn l hl; absurd j.isLt (not_lt.2 hnj)) ▸ hgn_mem, hlen⟩
  intro k hk
  induction k with
  | zero =>
    exact ⟨[pigeonClause n 0], LineProof.nil.hyp (mem_pigeonhole.2 (.inl ⟨0, rfl⟩)), by simp,
      _, .head _, fun l hl =>
        let ⟨j, _, h⟩ := List.mem_map.1 hl
        ⟨0, j, le_rfl, Nat.zero_le _, h.symm⟩⟩
  | succ k ih =>
    obtain ⟨ls, hp, hlen, gk, hgk_mem, hgk⟩ := ih (by omega)
    obtain ⟨extA, hpA, _, hh₀, hh₀_mem, hh₀_elim⟩ := php_sym_elim_hole n hk hp hgk_mem hgk
    obtain ⟨extB, hpB, _, hcov⟩ := php_sym_mirror_holes n hk hpA hh₀_mem hh₀_elim
    obtain ⟨extC, hpC, _, gk', hgk'_mem, hgk'⟩ := php_sym_resolve_pigeon n hk hpB hcov
    exact ⟨extC ++ (extB ++ (extA ++ ls)), hpC, by simp only [List.length_append]; nlinarith,
      gk', hgk'_mem, hgk'⟩

end Cslib.Logic.PL.CNF
