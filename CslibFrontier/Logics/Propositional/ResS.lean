/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.Tautology
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof

/-!
# `Res(s)` Proofs and Branching `s`-Programs

This module formalizes Krajíček's `s`-DNF resolution system `Res(s)` and the dual branching
`s`-programs (search DAGs with `s`-CNF records) following
[DantchevGalesiMartin2019, §2 and §2.1, pp. 6:5–6:7]:

* `ResSIsProof s φ ls` and `ResSRefutableInSize s φ N` formalizing syntactic `Res(s)` derivations
  from a CNF formula `φ`, together with the term-length invariant `ResSIsProof.term_length_le` and
  soundness (`ResSIsProof.sound`, `ResSIsProof.not_satisfiable_of_refutable`);
* `SearchDAG s φ` and `SearchStep` formalizing branching `s`-programs with `s`-CNF records,
  soundness (`SearchDAG.not_satisfiable`), fixed-size partial-assignment restriction
  (`SearchDAG.restrictBy`), fixed-size syntactic tautology removal
  (`SearchDAG.stripTautologies`), and the exact size-preserving equivalence between `SearchDAG 1 φ`
  and ordinary `CNF.RefutableInSize` (`SearchDAG.exists_ofCNFIsProof`,
  `SearchDAG.toCNFRefutableInSize`, `CNF.refutableInSize_iff_exists_searchDAG`).

## Representation and size conventions

Compared with [DantchevGalesiMartin2019, §2 and §2.1]:

* **Syntactic lines and width.** Formulas are plain lists (`DNF V = List (Term V)` and
  `Term V = List (Literal V)`). Conjunction width in `ResSIsProof` is bounded by list length
  (`t.length ≤ s`, `(t₁ ++ t₂).length ≤ s`), and `ResSIsProof.weakenEquiv` adds an explicit
  structural-equivalence step allowing terms of a derived DNF to be reordered or deduplicated.
  The derivation rules otherwise mirror [DantchevGalesiMartin2019, §2, p. 6:5]: initial clauses
  `c ∈ φ` as `1`-DNFs (`mem`, requiring `1 ≤ s`), `∧`-introduction (`andIntro`), cut (`cut`),
  term addition (`weakenAdd`), and literal deletion within a term (`weakenDrop`).
* **Proof size.** `ResSRefutableInSize s φ N` counts all lines of the list `ls`, including initial
  `mem` clauses and any `weakenEquiv` steps, matching `Cslib.Logic.PL.CNF.RefutableInSize` rather
  than counting only inference nodes.
* **DAG edges and unit-aware weakening.** A `SearchDAG s φ` is an acyclic ordered DAG on
  `Fin size` with empty root record `⊤` and record clauses of list length at most `s`. The
  transitions mirror [DantchevGalesiMartin2019, §2.1, eqs. (1)–(3), pp. 6:6–6:7]: querying a new
  `s`-disjunction (`newQuery`, eq. (1)), splitting a recorded clause `J₁ ++ J₂` (`splitQuery`,
  eq. (2)), forgetting (`forget`, eq. (3)), and terminating at a falsified axiom `c ∈ φ` (`sink`)
  or at a `dead` node containing `[]`. Each edge condition uses `UnitWeakens Φ Ψ`, allowing both
  clause deletion and clause widening (eq. (3)) as well as dropping literals whose negation is
  recorded as a unit clause `[l.negate] ∈ Φ`, which preserves satisfaction of records.
* **Equivalence and restriction.** The proved size-preserving bridge is between `SearchDAG 1 φ`
  and ordinary `CNF.RefutableInSize` (`CNF.refutableInSize_iff_exists_searchDAG`), not directly
  with `ResSRefutableInSize`. Partial-assignment restriction is implemented on `SearchDAG s φ`
  (`SearchDAG.restrictBy`) at fixed allocated `size`, converting vertices whose record is killed
  (`[] ∈ (B.recs u).restrictBy ρ`) into `dead` vertices while restricting surviving records in
  place; `SearchDAG.stripTautologies` likewise preserves `size` while filtering out syntactically
  tautological clauses (`CNF.isTautClause`).

## References

* [S. Dantchev, N. Galesi, B. Martin, *Resolution and the Binary Encoding of Combinatorial
  Principles*][DantchevGalesiMartin2019]
-/

public section

namespace Cslib.Logic.PL

variable {V : Type*}

/-! ### Syntactic `Res(s)` refutation system -/

/-- A syntactic `Res(s)` proof from a CNF formula `φ`, listed from its last line to its first
[DantchevGalesiMartin2019, §2, p. 6:5]. Each line is a `DNF V` whose terms have list length at
most `s`; `weakenEquiv` provides explicit structural reordering/deduplication of terms. -/
inductive ResSIsProof (s : ℕ) (φ : CNF V) : List (DNF V) → Prop
  /-- The empty proof. -/
  | nil : ResSIsProof s φ []
  /-- An initial clause `c ∈ φ`, viewed as a `1`-DNF of singleton terms. -/
  | mem {ls : List (DNF V)} {c : Clause V} (h : ResSIsProof s φ ls) (hc : c ∈ φ)
      (hs : 1 ≤ s) : ResSIsProof s φ (c.map (fun l => [l]) :: ls)
  /-- The `∧`-introduction rule: conjoining distinguished terms `t₁` and `t₂` of two earlier
  lines provided `t₁ ++ t₂` has list length at most `s`. -/
  | andIntro {ls : List (DNF V)} {D₁ D₂ : DNF V} {t₁ t₂ : Term V} (h : ResSIsProof s φ ls)
      (h₁ : (t₁ :: D₁) ∈ ls) (h₂ : (t₂ :: D₂) ∈ ls) (hlen : (t₁ ++ t₂).length ≤ s) :
      ResSIsProof s φ (((t₁ ++ t₂) :: (D₁ ++ D₂)) :: ls)
  /-- The cut (resolution) rule: resolving `⋁_{l ∈ J} l` against `⋀_{l ∈ J} ¬l`. -/
  | cut {ls : List (DNF V)} {D₁ D₂ : DNF V} {J : List (Literal V)} (h : ResSIsProof s φ ls)
      (h₁ : (J.map (fun l => [l]) ++ D₁) ∈ ls)
      (h₂ : (J.map Std.Internal.Sat.Literal.negate :: D₂) ∈ ls) (hlen : J.length ≤ s) :
      ResSIsProof s φ ((D₁ ++ D₂) :: ls)
  /-- First weakening rule: adding a single term of list length at most `s`. -/
  | weakenAdd {ls : List (DNF V)} {D : DNF V} {t : Term V} (h : ResSIsProof s φ ls)
      (hD : D ∈ ls) (ht : t.length ≤ s) :
      ResSIsProof s φ ((t :: D) :: ls)
  /-- Second weakening rule: keeping a sub-term `t₂` of `t₁` of list length at most `s`. -/
  | weakenDrop {ls : List (DNF V)} {D : DNF V} {t₁ t₂ : Term V} (h : ResSIsProof s φ ls)
      (hD : (t₁ :: D) ∈ ls) (hsub : ∀ l ∈ t₂, l ∈ t₁) (ht₂ : t₂.length ≤ s) :
      ResSIsProof s φ ((t₂ :: D) :: ls)
  /-- Structural equivalence of DNFs (reordering and deduplicating terms). -/
  | weakenEquiv {ls : List (DNF V)} {D₁ D₂ : DNF V} (h : ResSIsProof s φ ls)
      (h₁ : D₁ ∈ ls) (heqv : ∀ t, t ∈ D₁ ↔ t ∈ D₂) :
      ResSIsProof s φ (D₂ :: ls)

/-- `φ` has a syntactic `Res(s)` refutation of at most `N` total list lines (counting initial
clauses and structural steps as well as inferences). -/
@[expose] def ResSRefutableInSize (s : ℕ) (φ : CNF V) (N : ℕ) : Prop :=
  ∃ ls, ResSIsProof s φ ls ∧ ([] : DNF V) ∈ ls ∧ ls.length ≤ N

namespace ResSIsProof

variable {s : ℕ} {φ ψ : CNF V} {ls : List (DNF V)}

/-- Monotonicity of `Res(s)` refutation line-count bounds. -/
theorem refutableInSize_mono {N M : ℕ} (h : ResSRefutableInSize s φ N) (hNM : N ≤ M) :
    ResSRefutableInSize s φ M :=
  let ⟨ls, hp, hnil, hlen⟩ := h
  ⟨ls, hp, hnil, hlen.trans hNM⟩

private theorem mono_both {s' : ℕ} (h : ResSIsProof s φ ls) (hss' : s ≤ s') (hφψ : φ ⊆ ψ) :
    ResSIsProof s' ψ ls := by
  induction h with
  | nil => exact .nil
  | mem _ hc hs ih => exact ih.mem (hφψ hc) (hs.trans hss')
  | andIntro _ h₁ h₂ hlen ih => exact ih.andIntro h₁ h₂ (hlen.trans hss')
  | cut _ h₁ h₂ hlen ih => exact ih.cut h₁ h₂ (hlen.trans hss')
  | weakenAdd _ hD ht ih => exact ih.weakenAdd hD (ht.trans hss')
  | weakenDrop _ hD hsub ht₂ ih => exact ih.weakenDrop hD hsub (ht₂.trans hss')
  | weakenEquiv _ h₁ heqv ih => exact ih.weakenEquiv h₁ heqv

/-- Proofs survive adding clauses to the formula. -/
theorem mono (h : ResSIsProof s φ ls) (hφψ : φ ⊆ ψ) : ResSIsProof s ψ ls :=
  h.mono_both le_rfl hφψ

/-- Increasing `s` preserves `Res(s)` proofs. -/
theorem mono_s {s' : ℕ} (h : ResSIsProof s φ ls) (hss' : s ≤ s') : ResSIsProof s' φ ls :=
  h.mono_both hss' fun _ => id

/-- Every term occurring in every line of a `Res(s)` proof has list length at most `s`. -/
theorem term_length_le (h : ResSIsProof s φ ls) {D : DNF V} (hD : D ∈ ls) {t : Term V}
    (ht : t ∈ D) : t.length ≤ s := by
  suffices ∀ D ∈ ls, ∀ t ∈ D, t.length ≤ s from this D hD t ht
  clear D hD t ht
  induction h with
  | nil => simp
  | mem _ _ hs ih =>
    simpa only [List.forall_mem_cons, List.forall_mem_map] using ⟨fun _ _ => hs, ih⟩
  | andIntro _ h₁ h₂ hlen ih =>
    simpa only [List.forall_mem_cons, List.forall_mem_append] using
      ⟨⟨hlen, fun _ ht => ih _ h₁ _ (.tail _ ht), fun _ ht => ih _ h₂ _ (.tail _ ht)⟩, ih⟩
  | cut _ h₁ h₂ _ ih =>
    simpa only [List.forall_mem_cons, List.forall_mem_append] using
      ⟨⟨fun _ ht => ih _ h₁ _ (List.mem_append_right _ ht),
        fun _ ht => ih _ h₂ _ (.tail _ ht)⟩, ih⟩
  | weakenAdd _ hD' ht' ih => simpa only [List.forall_mem_cons] using ⟨⟨ht', ih _ hD'⟩, ih⟩
  | weakenDrop _ hD' _ ht₂ ih =>
    simpa only [List.forall_mem_cons] using ⟨⟨ht₂, fun _ ht => ih _ hD' _ (.tail _ ht)⟩, ih⟩
  | weakenEquiv _ h₁ heqv ih =>
    simpa only [List.forall_mem_cons] using ⟨fun t ht => ih _ h₁ _ ((heqv t).mpr ht), ih⟩

/-- Soundness of syntactic `Res(s)` proofs: every derived line evaluates to `true` under any
assignment satisfying `φ`. -/
theorem sound (h : ResSIsProof s φ ls) {σ : V → Bool} (hφ : φ.eval σ = true) {D : DNF V}
    (hD : D ∈ ls) : D.eval σ = true := by
  suffices ∀ D ∈ ls, D.eval σ = true from this D hD
  clear D hD
  induction h with
  | nil => simp
  | mem _ hc _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    obtain ⟨l, hl, hσl⟩ :=
      (Clause.eval_eq_true_iff σ _).mp ((CNF.eval_eq_true_iff σ φ).mp hφ _ hc)
    exact (DNF.eval_eq_true_iff σ _).mpr ⟨[l], List.mem_map_of_mem hl, by simp [Literal.eval, hσl]⟩
  | andIntro _ h₁ h₂ _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    have e₁ := ih _ h₁
    have e₂ := ih _ h₂
    simp only [DNF.eval_cons, DNF.eval_append, Term.eval, List.all_append, Bool.or_eq_true,
      Bool.and_eq_true] at e₁ e₂ ⊢
    grind
  | cut _ h₁ h₂ _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    have e₁ := ih _ h₁
    have e₂ := ih _ h₂
    simp only [DNF.eval_append, DNF.eval_cons, Bool.or_eq_true, DNF.eval_eq_true_iff,
      Term.eval_eq_true_iff, List.mem_map] at e₁ e₂ ⊢
    rcases e₁ with ⟨_, ⟨l, hlJ, rfl⟩, hσl⟩ | hD₁
    · refine e₂.imp_left fun hneg => ?_
      have h1 := hσl l List.mem_cons_self
      have h2 := hneg _ ⟨l, hlJ, rfl⟩
      cases l with | mk _ b => cases b <;> simp [Std.Internal.Sat.Literal.negate, h1] at h2
    · exact .inl hD₁
  | weakenAdd _ hD' _ ih => exact List.forall_mem_cons.mpr ⟨by simp [ih _ hD'], ih⟩
  | weakenDrop _ hD' hsub _ ih =>
    have e := ih _ hD'
    simp only [DNF.eval_cons, Bool.or_eq_true, Term.eval_eq_true_iff] at e
    exact List.forall_mem_cons.mpr ⟨by
      simpa [Term.eval_eq_true_iff] using e.imp_left fun ht l hl => ht l (hsub l hl), ih⟩
  | weakenEquiv _ h₁ heqv ih =>
    exact List.forall_mem_cons.mpr ⟨by simpa [DNF.eval_eq_true_iff, heqv] using ih _ h₁, ih⟩

/-- Any CNF formula admitting a syntactic `Res(s)` refutation is unsatisfiable. -/
theorem not_satisfiable_of_refutable {N : ℕ} (h : ResSRefutableInSize s φ N) :
    ¬ φ.Satisfiable :=
  fun ⟨_, hσ⟩ => let ⟨_, hp, hnil, _⟩ := h; Bool.false_ne_true (hp.sound hσ hnil)

end ResSIsProof

/-! ### Branching `s`-programs (search DAGs with `s`-CNF records) -/

/-- Unit-aware clause weakening from source record `Φ` to target record `Ψ`: every clause `c ∈ Ψ`
follows from some `c' ∈ Φ` by keeping literals of `c` and dropping literals whose negation is
present as a unit clause in `Φ` (subsuming both forgetting rules in
[DantchevGalesiMartin2019, §2.1, eq. (3)]). -/
@[expose] def CNF.UnitWeakens (Φ Ψ : CNF V) : Prop :=
  ∀ c ∈ Ψ, ∃ c' ∈ Φ, ∀ l ∈ c', l ∈ c ∨ [Std.Internal.Sat.Literal.negate l] ∈ Φ

/-- A step out of vertex `u` in a branching `s`-program of `N` vertices for CNF `φ`, with
record `recs u : CNF V` [DantchevGalesiMartin2019, §2.1, eqs. (1)–(3), pp. 6:6–6:7]. -/
inductive SearchStep {N : ℕ} (s : ℕ) (φ : CNF V) (recs : Fin N → CNF V) (u : Fin N) : Type _
  /-- Dead node whose record already contains the empty clause. -/
  | dead (hdead : ([] : Clause V) ∈ recs u) : SearchStep s φ recs u
  /-- Sink node falsifying an initial clause `c ∈ φ` (each literal's negation is a unit clause in
  `recs u`). -/
  | sink (c : Clause V) (hc : c ∈ φ)
      (hkill : ∀ l ∈ c, [Std.Internal.Sat.Literal.negate l] ∈ recs u) :
      SearchStep s φ recs u
  /-- Forgetting/weakening step ([DantchevGalesiMartin2019, §2.1, eq. (3)]) with unit-aware
  clause weakening. -/
  | forget (next : Fin N) (hnext : u < next)
      (hweaken : CNF.UnitWeakens (recs u) (recs next)) : SearchStep s φ recs u
  /-- New `s`-disjunction query `? ⋁_{l ∈ J} l` ([DantchevGalesiMartin2019, §2.1, eq. (1)]):
  `yes` branch adjoins `J`, `no` branch adjoins `[l.negate]` for each `l ∈ J`. -/
  | newQuery (J : Clause V) (hJ : J.length ≤ s) (yes no : Fin N) (hy : u < yes) (hn : u < no)
      (hy_weaken : CNF.UnitWeakens (J :: recs u) (recs yes))
      (hn_weaken : CNF.UnitWeakens (J.map (fun l => [Std.Internal.Sat.Literal.negate l]) ++ recs u)
        (recs no)) : SearchStep s φ recs u
  /-- Splitting a recorded clause `J₁ ++ J₂ ∈ recs u` into nonempty parts by querying
  `? ⋁_{l ∈ J₁} l` ([DantchevGalesiMartin2019, §2.1, eq. (2)]). -/
  | splitQuery (J₁ J₂ : Clause V) (hJ₁ : 0 < J₁.length) (hJ₂ : 0 < J₂.length)
      (hmem : (J₁ ++ J₂) ∈ recs u) (yes no : Fin N) (hy : u < yes) (hn : u < no)
      (hy_weaken : CNF.UnitWeakens (J₁ :: recs u) (recs yes))
      (hn_weaken : CNF.UnitWeakens (J₂ :: recs u) (recs no)) : SearchStep s φ recs u

/-- A **branching `s`-program** solving the falsified-clause search problem for CNF `φ`,
represented as an ordered acyclic DAG on `Fin size` with root `0`
[DantchevGalesiMartin2019, §2.1, pp. 6:6–6:7]. -/
structure SearchDAG (s : ℕ) (φ : CNF V) where
  /-- Number of allocated vertices in the DAG. -/
  size : ℕ
  /-- The DAG is nonempty (has root `0`). -/
  size_pos : 0 < size
  /-- The `s`-CNF record at each vertex. -/
  recs : Fin size → CNF V
  /-- The root record is empty (`⊤`). -/
  root_eq : recs ⟨0, size_pos⟩ = []
  /-- Every clause in every record has list length at most `s`. -/
  clause_length_le : ∀ u, ∀ c ∈ recs u, c.length ≤ s
  /-- Transition rule at each vertex. -/
  step : ∀ u : Fin size, SearchStep s φ recs u

/-! ### Negated-literal helpers -/

@[local simp] private theorem negate_fst (l : Literal V) :
    (Std.Internal.Sat.Literal.negate l).1 = l.1 := by
  cases l with | mk _ b => cases b <;> rfl

@[local simp] private theorem negate_snd (l : Literal V) :
    (Std.Internal.Sat.Literal.negate l).2 = !l.2 := by
  cases l with | mk _ b => cases b <;> rfl

private theorem negate_ne_self (l : Literal V) : Std.Internal.Sat.Literal.negate l ≠ l :=
  fun h => by simpa using congrArg Prod.snd h

private theorem eq_negate_iff {l m : Literal V} :
    Std.Internal.Sat.Literal.negate m = l ↔ m = Std.Internal.Sat.Literal.negate l :=
  ⟨fun h => by rw [← h, negate_negate], fun h => by rw [h, negate_negate]⟩

namespace SearchDAG

/-- A literal `l` true under `σ` contradicts the unit clause `[l.negate]` holding under `σ`. -/
private theorem false_of_eval_negate_singleton {σ : V → Bool} {l : Literal V}
    (h1 : σ l.1 = l.2) (h2 : Clause.eval σ [Std.Internal.Sat.Literal.negate l] = true) : False := by
  simp [Clause.eval, Literal.eval, h1] at h2

/-- Unit-aware clause weakening preserves satisfaction under every assignment `σ`. -/
private theorem eval_of_unitWeakens {σ : V → Bool} {Φ Ψ : CNF V} (hΦ : Φ.eval σ = true)
    (hw : CNF.UnitWeakens Φ Ψ) : Ψ.eval σ = true := by
  rw [CNF.eval_eq_true_iff] at hΦ ⊢
  intro c hc
  obtain ⟨c', hc', hsub⟩ := hw c hc
  obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ c').mp (hΦ c' hc')
  exact (hsub l hl).elim (fun hlc => (Clause.eval_eq_true_iff σ c).mpr ⟨l, hlc, hσl⟩)
    fun hneg => (false_of_eval_negate_singleton hσl (hΦ _ hneg)).elim

/-- Soundness of branching `s`-programs: if `φ` admits a `SearchDAG s φ`, then `φ` is
unsatisfiable [DantchevGalesiMartin2019, §2.1]. -/
theorem not_satisfiable {s : ℕ} {φ : CNF V} (B : SearchDAG s φ) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  suffices ∀ d (u : Fin B.size), B.size - u.val = d → (B.recs u).eval σ = true → False from
    this _ ⟨0, B.size_pos⟩ rfl (by simp [B.root_eq])
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u rfl hrec
    have hgo {Φ : CNF V} {next : Fin B.size} (hlt : u < next) (hΦ : Φ.eval σ = true)
        (hw : CNF.UnitWeakens Φ (B.recs next)) : False :=
      ih (B.size - next.val) (Nat.sub_lt_sub_left u.isLt (Fin.lt_def.mp hlt)) next rfl
        (eval_of_unitWeakens hΦ hw)
    cases B.step u with
    | dead hdead => simpa using (CNF.eval_eq_true_iff σ _).mp hrec [] hdead
    | sink c hc hkill =>
      obtain ⟨l, hl, hσl⟩ :=
        (Clause.eval_eq_true_iff σ c).mp ((CNF.eval_eq_true_iff σ φ).mp hσ c hc)
      exact false_of_eval_negate_singleton hσl ((CNF.eval_eq_true_iff σ _).mp hrec _ (hkill l hl))
    | forget _ hnext hw => exact hgo hnext hrec hw
    | newQuery J _ _ _ hy hn hyw hnw =>
      by_cases hJ : J.eval σ = true
      · exact hgo hy (by simp [hJ, hrec]) hyw
      · refine hgo hn ?_ hnw
        simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff, hrec, and_true,
          Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval, negate_fst,
          negate_snd, beq_iff_eq]
        intro l hl
        have hne : σ l.1 ≠ l.2 := fun h => hJ ((Clause.eval_eq_true_iff σ J).mpr ⟨l, hl, h⟩)
        cases h1 : σ l.1 <;> cases h2 : l.2 <;> simp_all
    | splitQuery J₁ J₂ _ _ hmem _ _ hy hn hyw hnw =>
      obtain ⟨l, hl, hσl⟩ :=
        (Clause.eval_eq_true_iff σ _).mp ((CNF.eval_eq_true_iff σ _).mp hrec _ hmem)
      exact (List.mem_append.mp hl).elim
        (fun h1 => hgo hy (by simp [hrec, (Clause.eval_eq_true_iff σ J₁).mpr ⟨l, h1, hσl⟩]) hyw)
        (fun h2 => hgo hn (by simp [hrec, (Clause.eval_eq_true_iff σ J₂).mpr ⟨l, h2, hσl⟩]) hnw)

/-! ### Restricting a `SearchDAG` by a partial assignment -/

/-- If `l` is satisfied by `ρ` and `[l.negate] ∈ Φ`, then `[] ∈ Φ.restrictBy ρ`. -/
private theorem nil_mem_restrictBy_of_negate_unit {Φ : CNF V}
    {ρ : V → Option Bool} {l : Literal V} (hunit : [Std.Internal.Sat.Literal.negate l] ∈ Φ)
    (hρ : ρ l.fst = some l.snd) : [] ∈ Φ.restrictBy ρ :=
  CNF.mem_restrictBy.mpr ⟨_, hunit, by simp [hρ], by simp [hρ]⟩

/-- If `l` is unassigned by `ρ` and `[l.negate] ∈ Φ`, then `[l.negate] ∈ Φ.restrictBy ρ`. -/
private theorem negate_unit_mem_restrictBy {Φ : CNF V} {ρ : V → Option Bool}
    {l : Literal V} (hunit : [Std.Internal.Sat.Literal.negate l] ∈ Φ) (hρ : ρ l.fst = none) :
    [Std.Internal.Sat.Literal.negate l] ∈ Φ.restrictBy ρ :=
  CNF.mem_restrictBy.mpr ⟨_, hunit, by simp [hρ], by simp [hρ]⟩

/-- Unit-aware weakening commutes with `CNF.restrictBy ρ` whenever the source record is not
killed by `ρ`. -/
private theorem unitWeakens_restrictBy {Φ Ψ : CNF V} {ρ : V → Option Bool}
    (hnot : [] ∉ Φ.restrictBy ρ) (hw : CNF.UnitWeakens Φ Ψ) :
    CNF.UnitWeakens (Φ.restrictBy ρ) (Ψ.restrictBy ρ) := fun _ hc => by
  obtain ⟨d, hd, hnd, rfl⟩ := CNF.mem_restrictBy.mp hc
  obtain ⟨d', hd', hdsub⟩ := hw d hd
  by_cases hsat' : ∃ l ∈ d', ρ l.fst = some l.snd
  · obtain ⟨l, hl, hρl⟩ := hsat'
    exact (hdsub l hl).elim (fun hld => (hnd l hld hρl).elim)
      fun hlneg => (hnot (nil_mem_restrictBy_of_negate_unit hlneg hρl)).elim
  · exact ⟨d'.filter fun l => decide (ρ l.fst = none),
      CNF.mem_restrictBy.mpr ⟨d', hd', by simpa using hsat', rfl⟩, fun l hl =>
        let ⟨hld', hnone⟩ := List.mem_filter.mp hl
        (hdsub l hld').imp (fun hld => List.mem_filter.mpr ⟨hld, hnone⟩)
          fun hlneg => negate_unit_mem_restrictBy hlneg (of_decide_eq_true hnone)⟩

/-- Restricting `J :: Φ` when `J` contains a literal satisfied by `ρ` collapses to
`Φ.restrictBy ρ`, turning a branch edge from `J :: Φ` into a `forget` edge from
`Φ.restrictBy ρ`. -/
private theorem unitWeakens_restrictBy_of_sat {Φ Ψ : CNF V} {J : Clause V}
    {ρ : V → Option Bool} (hnot : [] ∉ Φ.restrictBy ρ) (hJ : ∃ l ∈ J, ρ l.fst = some l.snd)
    (hw : CNF.UnitWeakens (J :: Φ) Ψ) :
    CNF.UnitWeakens (Φ.restrictBy ρ) (Ψ.restrictBy ρ) := by
  have hdrop : CNF.restrictBy (J :: Φ) ρ = Φ.restrictBy ρ := by
    obtain ⟨l, hl, hρ⟩ := hJ
    simp [CNF.restrictBy,
      decide_eq_false (show ¬ ∀ m ∈ J, ρ m.1 ≠ some m.2 from fun h => h l hl hρ)]
  exact hdrop ▸ unitWeakens_restrictBy (hdrop.symm ▸ hnot) hw

/-- Restricting a branch `UnitWeakens (J :: Φ) Ψ` when `J'` is nonempty and `J` is unsatisfied. -/
private theorem unitWeakens_restrictBy_cons {Φ Ψ : CNF V} {J : Clause V}
    {ρ : V → Option Bool} (hnot : [] ∉ Φ.restrictBy ρ) (hJ : ∀ l ∈ J, ρ l.fst ≠ some l.snd)
    (hne : J.filter (fun l => decide (ρ l.fst = none)) ≠ [])
    (hw : CNF.UnitWeakens (J :: Φ) Ψ) :
    CNF.UnitWeakens (J.filter (fun l => decide (ρ l.fst = none)) :: Φ.restrictBy ρ)
      (Ψ.restrictBy ρ) := by
  have heq : CNF.restrictBy (J :: Φ) ρ =
      J.filter (fun l => decide (ρ l.fst = none)) :: Φ.restrictBy ρ := by
    simp [CNF.restrictBy, decide_eq_true hJ]
  exact heq ▸ unitWeakens_restrictBy (heq ▸ by simp [hne.symm, hnot]) hw

/-- When the restricted clause `J'` is already in `Φ.restrictBy ρ`, a branch edge from `J :: Φ`
collapses to a `forget` edge from `Φ.restrictBy ρ`. -/
private theorem unitWeakens_restrictBy_of_mem {Φ Ψ : CNF V} {J : Clause V}
    {ρ : V → Option Bool} (hnot : [] ∉ Φ.restrictBy ρ) (hJ : ∀ l ∈ J, ρ l.fst ≠ some l.snd)
    (hmem : J.filter (fun l => decide (ρ l.fst = none)) ∈ Φ.restrictBy ρ)
    (hw : CNF.UnitWeakens (J :: Φ) Ψ) :
    CNF.UnitWeakens (Φ.restrictBy ρ) (Ψ.restrictBy ρ) := fun c hc => by
  obtain ⟨c', hc', hsub⟩ := unitWeakens_restrictBy_cons hnot hJ (fun h0 => hnot (h0 ▸ hmem)) hw c hc
  have hdrop {x} (hx : x ∈ J.filter (fun l => decide (ρ l.fst = none)) :: Φ.restrictBy ρ) :
      x ∈ Φ.restrictBy ρ := (List.mem_cons.mp hx).elim (· ▸ hmem) id
  exact ⟨c', hdrop hc', fun l hl => (hsub l hl).imp_right hdrop⟩

/-- Restricting the negated-unit list `K.map (fun l => [l.negate])` when `K` has no literal
satisfied by `ρ` filters to the unassigned literals of `K`. -/
private theorem restrictBy_map_negate_singleton {K : Clause V}
    {ρ : V → Option Bool} (hK : ∀ l ∈ K, ρ l.fst ≠ some l.snd) :
    CNF.restrictBy (K.map fun l => [Std.Internal.Sat.Literal.negate l]) ρ =
      (K.filter fun l => decide (ρ l.fst = none)).map
        fun l => [Std.Internal.Sat.Literal.negate l] := by
  induction K with
  | nil => rfl
  | cons l _ ihr =>
    have hrs := ihr fun m hm => hK m (.tail _ hm)
    have hl := hK l List.mem_cons_self
    rcases hρ : ρ l.1 with _ | b <;> simp_all [CNF.restrictBy]

/-- Restricting one vertex transition of a `SearchDAG` under a partial assignment `ρ`. -/
private def restrictStep [DecidableEq V] {N s : ℕ} {φ : CNF V} {recs : Fin N → CNF V}
    (ρ : V → Option Bool) (u : Fin N) (st : SearchStep s φ recs u) :
    SearchStep s (φ.restrictBy ρ) (fun v => (recs v).restrictBy ρ) u :=
  if hdead : [] ∈ (recs u).restrictBy ρ then .dead hdead
  else match st with
    | .dead h' => absurd (CNF.mem_restrictBy.mpr ⟨[], h', by simp, rfl⟩) hdead
    | .sink c hc hkill =>
      have hnot : ∀ l ∈ c, ρ l.fst ≠ some l.snd := fun l hl hρ =>
        hdead (nil_mem_restrictBy_of_negate_unit (hkill l hl) hρ)
      .sink (c.filter fun l => decide (ρ l.fst = none))
        (CNF.mem_restrictBy.mpr ⟨c, hc, hnot, rfl⟩) fun l hl =>
          let ⟨hlc, hnone⟩ := List.mem_filter.mp hl
          negate_unit_mem_restrictBy (hkill l hlc) (of_decide_eq_true hnone)
    | .forget next hnext hw => .forget next hnext (unitWeakens_restrictBy hdead hw)
    | .newQuery J hJ yes no hy hn hyw hnw =>
      if hJsat : ∃ l ∈ J, ρ l.fst = some l.snd then
        .forget yes hy (unitWeakens_restrictBy_of_sat hdead hJsat hyw)
      else
        have hJ_not : ∀ l ∈ J, ρ l.fst ≠ some l.snd := by push Not at hJsat; exact hJsat
        let J' := J.filter fun l => decide (ρ l.fst = none)
        have hno_eq :
            CNF.restrictBy (J.map (fun l => [Std.Internal.Sat.Literal.negate l]) ++ recs u) ρ =
            J'.map (fun l => [Std.Internal.Sat.Literal.negate l]) ++ (recs u).restrictBy ρ := by
          simp only [CNF.restrictBy, List.filter_append, List.map_append]
          exact congrArg (· ++ (recs u).restrictBy ρ) (restrictBy_map_negate_singleton hJ_not)
        have hno_not :
            [] ∉ CNF.restrictBy
              (J.map (fun l => [Std.Internal.Sat.Literal.negate l]) ++ recs u) ρ := by
          rw [hno_eq]
          exact fun h => (List.mem_append.mp h).elim (by simp) hdead
        if hJ'nil : J' = [] then
          .forget no hn (by
            have hdrop :
                CNF.restrictBy
                  (J.map (fun l => [Std.Internal.Sat.Literal.negate l]) ++ recs u) ρ =
                (recs u).restrictBy ρ := by simp [hno_eq, hJ'nil]
            exact hdrop ▸ unitWeakens_restrictBy hno_not hnw)
        else
          .newQuery J' ((List.length_filter_le _ _).trans hJ) yes no hy hn
            (unitWeakens_restrictBy_cons hdead hJ_not hJ'nil hyw)
            (hno_eq ▸ unitWeakens_restrictBy hno_not hnw)
    | .splitQuery J₁ J₂ _ _ hmem yes no hy hn hyw hnw =>
      if h1 : ∃ l ∈ J₁, ρ l.fst = some l.snd then
        .forget yes hy (unitWeakens_restrictBy_of_sat hdead h1 hyw)
      else if h2 : ∃ l ∈ J₂, ρ l.fst = some l.snd then
        .forget no hn (unitWeakens_restrictBy_of_sat hdead h2 hnw)
      else
        have h1n : ∀ l ∈ J₁, ρ l.fst ≠ some l.snd := by push Not at h1; exact h1
        have h2n : ∀ l ∈ J₂, ρ l.fst ≠ some l.snd := by push Not at h2; exact h2
        let J₁' := J₁.filter fun l => decide (ρ l.fst = none)
        let J₂' := J₂.filter fun l => decide (ρ l.fst = none)
        have hmem' : J₁' ++ J₂' ∈ (recs u).restrictBy ρ := by
          simpa [J₁', J₂', List.filter_append] using CNF.mem_restrictBy.mpr ⟨J₁ ++ J₂, hmem,
            fun l hl => (List.mem_append.mp hl).elim (h1n l) (h2n l), rfl⟩
        if h1nil : J₁' = [] then
          .forget no hn (unitWeakens_restrictBy_of_mem hdead h2n (by simpa [h1nil] using hmem') hnw)
        else if h2nil : J₂' = [] then
          .forget yes hy
            (unitWeakens_restrictBy_of_mem hdead h1n (by simpa [h2nil] using hmem') hyw)
        else
          .splitQuery J₁' J₂' (List.length_pos_iff.mpr h1nil) (List.length_pos_iff.mpr h2nil)
            hmem' yes no hy hn (unitWeakens_restrictBy_cons hdead h1n h1nil hyw)
            (unitWeakens_restrictBy_cons hdead h2n h2nil hnw)

/-- Restricting a `SearchDAG s φ` by a partial assignment `ρ : V → Option Bool` yields a
`SearchDAG s (φ.restrictBy ρ)` of the same allocated `size`, converting vertices whose record is
killed by `ρ` (`[] ∈ (B.recs u).restrictBy ρ`) into `dead` vertices and restricting every
surviving vertex's record to `(B.recs u).restrictBy ρ`. -/
def restrictBy [DecidableEq V] {s : ℕ} {φ : CNF V} (B : SearchDAG s φ)
    (ρ : V → Option Bool) : SearchDAG s (φ.restrictBy ρ) where
  size := B.size
  size_pos := B.size_pos
  recs u := (B.recs u).restrictBy ρ
  root_eq := by simp [B.root_eq, CNF.restrictBy]
  clause_length_le u _ hc :=
    let ⟨d, hd, _, hfl⟩ := CNF.mem_restrictBy.mp hc
    hfl ▸ (List.length_filter_le _ _).trans (B.clause_length_le u d hd)
  step u := restrictStep ρ u (B.step u)

@[simp] theorem restrictBy_size [DecidableEq V] {s : ℕ} {φ : CNF V} (B : SearchDAG s φ)
    (ρ : V → Option Bool) : (B.restrictBy ρ).size = B.size := by rfl

@[simp] theorem restrictBy_recs [DecidableEq V] {s : ℕ} {φ : CNF V} (B : SearchDAG s φ)
    (ρ : V → Option Bool) (u : Fin (B.restrictBy ρ).size) :
    (B.restrictBy ρ).recs u =
      (B.recs ⟨u.val, B.restrictBy_size ρ ▸ u.isLt⟩).restrictBy ρ := by rfl

/-! ### Size-preserving equivalence between `SearchDAG 1` and `CNF.RefutableInSize` -/

private theorem isProof_drop [DecidableEq V] {φ : CNF V} :
    ∀ (u : ℕ) {ls : List (Clause V)}, φ.IsProof ls → φ.IsProof (ls.drop u)
  | 0, _, h => h
  | _ + 1, _, .nil => .nil
  | u + 1, _, .mem htail _ | u + 1, _, .resolvent _ htail _ _ _ _ => isProof_drop u htail

private theorem isProof_getElem [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    {u : ℕ} (hu : u < ls.length) (h : φ.IsProof ls) :
    ls[u] ∈ φ ∨ ∃ (j₁ j₂ : Fin ls.length) (v : V), u < j₁.val ∧ u < j₂.val ∧
      (v, true) ∈ ls[j₁.val] ∧ (v, false) ∈ ls[j₂.val] ∧
      ls[u] = ls[j₁.val].resolvent ls[j₂.val] v := by
  have hd : φ.IsProof (ls[u] :: ls.drop (u + 1)) :=
    List.drop_eq_getElem_cons hu ▸ isProof_drop u h
  generalize heq : ls[u] :: ls.drop (u + 1) = ds at hd
  cases hd with
  | nil => cases heq
  | mem _ hc => exact .inl ((List.cons.inj heq).1 ▸ hc)
  | resolvent v _ h₁ h₂ hv₁ hv₂ =>
    obtain ⟨hhead, rfl⟩ := List.cons.inj heq
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp h₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp h₂
    simp only [List.length_drop, List.getElem_drop] at hi₁ hi₂ hv₁ hv₂ hhead ⊢
    exact .inr ⟨⟨u + 1 + i₁, by omega⟩, ⟨u + 1 + i₂, by omega⟩, v,
      Nat.lt_add_right i₁ (Nat.lt_succ_self u), Nat.lt_add_right i₂ (Nat.lt_succ_self u),
      hv₁, hv₂, hhead⟩

/-- Branch weakening for a single premise `c` of a resolution step on variable `v` when querying
`[(v, true)]`: every negated literal `[l.negate]` with `l ∈ c` is either `[(v, !b)]` (if
`l = (v, b)`) or belongs to `parent.map (fun l => [l.negate])`. -/
private theorem unitWeakens_of_resolvent_branch {c parent : Clause V} {v : V} (b : Bool)
    (hsub : ∀ l ∈ c, l ≠ (v, b) → l ∈ parent) :
    CNF.UnitWeakens ([(v, !b)] :: parent.map fun l => [Std.Internal.Sat.Literal.negate l])
      (c.map fun l => [Std.Internal.Sat.Literal.negate l]) := fun _ hc => by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
  by_cases hlv : l = (v, b)
  · exact ⟨[(v, !b)], List.mem_cons_self, fun m hm =>
      .inl (by simp [hlv, List.mem_singleton.mp hm, Std.Internal.Sat.Literal.negate])⟩
  · exact ⟨[Std.Internal.Sat.Literal.negate l],
      List.mem_cons_of_mem _ (List.mem_map_of_mem (hsub l hl hlv)),
      fun m hm => .inl (List.mem_singleton.mp hm ▸ List.mem_cons_self)⟩

/-- Convert a resolution refutation `ls` (`[] ∈ ls`) into a `SearchDAG 1 φ` of exact vertex count
`ls.length` [DantchevGalesiMartin2019, §2.1]. -/
theorem exists_ofCNFIsProof [DecidableEq V] {φ : CNF V} {ls : List (Clause V)} (h : φ.IsProof ls)
    (hnil : [] ∈ ls) : ∃ B : SearchDAG 1 φ, B.size = ls.length := by
  have hpos : 0 < ls.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hnil)
  let recAt (u : Fin ls.length) : CNF V :=
    if u.val = 0 then [] else ls[u.val].map fun l => [Std.Internal.Sat.Literal.negate l]
  have hclause : ∀ u, ∀ c ∈ recAt u, c.length ≤ 1 := fun u c hc => by
    by_cases h0 : u.val = 0
    · simp [recAt, h0] at hc
    · obtain ⟨_, -, rfl⟩ := by simpa only [recAt, h0, ↓reduceIte, List.mem_map] using hc
      simp
  have hrec_pos {j : Fin ls.length} (hj : 0 < j.val) :
      recAt j = ls[j.val].map fun l => [Std.Internal.Sat.Literal.negate l] := by
    simp [recAt, hj.ne']
  have hbuild (u : Fin ls.length)
      (hrec : recAt u = ls[u.val].map (fun l => [Std.Internal.Sat.Literal.negate l])) :
      Nonempty (SearchStep 1 φ recAt u) := by
    rcases isProof_getElem u.isLt h with hc | ⟨j₁, j₂, v, hj₁, hj₂, -, -, hres⟩
    · exact ⟨.sink ls[u.val] hc fun l hl => hrec ▸ List.mem_map_of_mem hl⟩
    · have hy_w := unitWeakens_of_resolvent_branch (c := ls[j₂.val]) (parent := ls[u.val]) false
        fun l hl hne => hres ▸ Clause.mem_resolvent.mpr (.inr ⟨hl, hne⟩)
      have hn_w := unitWeakens_of_resolvent_branch (c := ls[j₁.val]) (parent := ls[u.val]) true
        fun l hl hne => hres ▸ Clause.mem_resolvent.mpr (.inl ⟨hl, hne⟩)
      exact ⟨.newQuery [(v, true)] (by simp) j₂ j₁ (Fin.lt_def.mpr hj₂) (Fin.lt_def.mpr hj₁)
        (by simpa [hrec, hrec_pos (j := j₂) (by omega)] using hy_w)
        (by simpa [Std.Internal.Sat.Literal.negate, hrec, hrec_pos (j := j₁) (by omega)]
          using hn_w)⟩
  have hstep (u : Fin ls.length) : Nonempty (SearchStep 1 φ recAt u) := by
    by_cases h0 : u.val = 0 ∧ ls[0] ≠ []
    · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hnil
      exact ⟨.forget ⟨idx, hidx_lt⟩ (Fin.lt_def.mpr (by grind)) fun c hc => by
        simp [recAt, show idx ≠ 0 from fun hz => h0.2 (hz ▸ hidx_eq), hidx_eq] at hc⟩
    · exact hbuild u (by by_cases hz : u.val = 0 <;> simp_all [recAt])
  exact ⟨⟨ls.length, hpos, recAt, by simp [recAt], hclause,
    fun u => Classical.choice (hstep u)⟩, rfl⟩

private def Consistent1CNF (Φ : CNF V) : Prop :=
  [] ∉ Φ ∧ ∀ l : Literal V, [l] ∈ Φ → [Std.Internal.Sat.Literal.negate l] ∉ Φ

private theorem consistent1CNF_of_unitWeakens {Φ Ψ : CNF V} (hΦ : Consistent1CNF Φ)
    (hlenΦ : ∀ c ∈ Φ, c.length ≤ 1) (hlenΨ : ∀ c ∈ Ψ, c.length ≤ 1)
    (hw : CNF.UnitWeakens Φ Ψ) : Consistent1CNF Ψ ∧ ∀ c ∈ Ψ, c ∈ Φ :=
  have hsub : ∀ c ∈ Ψ, c ∈ Φ := fun c hc =>
    let ⟨c', hc', hcw⟩ := hw c hc
    match c', hlenΦ c' hc', c, hlenΨ c hc with
    | [], _, _, _ => (hΦ.1 hc').elim
    | [m], _, [], _ =>
      ((hcw m List.mem_cons_self).elim (fun h => nomatch h) (hΦ.2 m hc')).elim
    | [m], _, [_], _ =>
      (hcw m List.mem_cons_self).elim (fun h => List.mem_singleton.mp h ▸ hc')
        fun hneg => (hΦ.2 m hc' hneg).elim
  ⟨⟨fun h => hΦ.1 (hsub [] h), fun l hl hneg => hΦ.2 l (hsub [l] hl) (hsub _ hneg)⟩, hsub⟩

/-- Adjoining a fresh unit clause `[a]` (whose negation `[a.negate]` is absent from `Φ`) preserves
`Consistent1CNF` and width `≤ 1`. -/
private theorem consistent1CNF_cons {Φ : CNF V} (hΦ : Consistent1CNF Φ) {a : Literal V}
    (hnot : [Std.Internal.Sat.Literal.negate a] ∉ Φ) : Consistent1CNF ([a] :: Φ) := by
  refine ⟨by simp [hΦ.1], fun m hm hmneg => ?_⟩
  simp only [List.mem_cons, List.singleton_inj] at hm hmneg
  have := hΦ.2 m
  grind [eq_negate_iff, negate_ne_self]

private abbrev ProofStep [DecidableEq V] (φ Φ : CNF V) (ls : List (Clause V)) : Prop :=
  ∃ ls' : List (Clause V), φ.IsProof ls' ∧ ls'.length ≤ ls.length + 1 ∧
    (∀ c ∈ ls, c ∈ ls') ∧ ∃ c ∈ ls', ∀ m ∈ c, [Std.Internal.Sat.Literal.negate m] ∈ Φ

/-- Resolve two branch clauses `cYes` (falsified under `[l] :: Φ`) and `cNo` (falsified under
`[l.negate] :: Φ`) into a single derived clause falsified under `Φ`, ordering the two premises
once according to the polarity `l.snd`. -/
private theorem exists_resolvent_of_query_branches [DecidableEq V] {φ Φ : CNF V}
    {ls : List (Clause V)} (hproof : φ.IsProof ls) (l : Literal V)
    {cYes cNo : Clause V} (hcYes : cYes ∈ ls) (hcNo : cNo ∈ ls)
    (hYes : ∀ m ∈ cYes, [Std.Internal.Sat.Literal.negate m] ∈ [l] :: Φ)
    (hNo : ∀ m ∈ cNo,
      [Std.Internal.Sat.Literal.negate m] ∈ [Std.Internal.Sat.Literal.negate l] :: Φ) :
    ProofStep φ Φ ls := by
  have hdrop {a m : Literal V} (hm : [Std.Internal.Sat.Literal.negate m] ∈ [a] :: Φ)
      (hne : m ≠ Std.Internal.Sat.Literal.negate a) : [Std.Internal.Sat.Literal.negate m] ∈ Φ :=
    (List.mem_cons.mp hm).elim (fun h => absurd (eq_negate_iff.mp (by simpa using h)) hne) id
  have hkeep {c : Clause V} {a : Literal V} (hc : c ∈ ls)
      (hall : ∀ m ∈ c, [Std.Internal.Sat.Literal.negate m] ∈ [a] :: Φ)
      (hnot : Std.Internal.Sat.Literal.negate a ∉ c) : ProofStep φ Φ ls :=
    ⟨ls, hproof, Nat.le_succ _, fun _ => id, c, hc,
      fun m hm => hdrop (hall m hm) fun heq => hnot (heq ▸ hm)⟩
  by_cases hl₁ : Std.Internal.Sat.Literal.negate l ∈ cYes
  · by_cases hl₂ : l ∈ cNo
    · have hres {cPos cNeg : Clause V} (hp : cPos ∈ ls) (hn : cNeg ∈ ls)
          (htp : (l.1, true) ∈ cPos) (hfn : (l.1, false) ∈ cNeg)
          (hkp : ∀ m ∈ cPos, [Std.Internal.Sat.Literal.negate m] ∈ [(l.1, false)] :: Φ)
          (hkn : ∀ m ∈ cNeg, [Std.Internal.Sat.Literal.negate m] ∈ [(l.1, true)] :: Φ) :
          ProofStep φ Φ ls :=
        ⟨cPos.resolvent cNeg l.1 :: ls, hproof.resolvent l.1 hp hn htp hfn, le_rfl,
          fun _ => List.mem_cons_of_mem _, cPos.resolvent cNeg l.1, List.mem_cons_self,
          fun m hm => (Clause.mem_resolvent.mp hm).elim
            (fun h => hdrop (hkp m h.1) (by simpa [Std.Internal.Sat.Literal.negate] using h.2))
            (fun h => hdrop (hkn m h.1) (by simpa [Std.Internal.Sat.Literal.negate] using h.2))⟩
      obtain ⟨v, b⟩ := l
      cases b
      · exact hres hcYes hcNo (by simpa [Std.Internal.Sat.Literal.negate] using hl₁) hl₂ hYes
          (by simpa [Std.Internal.Sat.Literal.negate] using hNo)
      · exact hres hcNo hcYes hl₂ (by simpa [Std.Internal.Sat.Literal.negate] using hl₁)
          (by simpa [Std.Internal.Sat.Literal.negate] using hNo) hYes
    · exact hkeep hcNo hNo (by rwa [negate_negate])
  · exact hkeep hcYes hYes hl₁

/-- Single backward-induction vertex step for `SearchDAG.toCNFRefutableInSize`. -/
private theorem toCNF_vertex_step [DecidableEq V] {φ : CNF V} (B : SearchDAG 1 φ)
    (u₀ : Fin B.size) {ls : List (Clause V)} (hproof : φ.IsProof ls)
    (hcon : Consistent1CNF (B.recs u₀))
    (hchild : ∀ {v : Fin B.size}, u₀ < v → Consistent1CNF (B.recs v) →
      ∃ c ∈ ls, ∀ l ∈ c, [Std.Internal.Sat.Literal.negate l] ∈ B.recs v) :
    ProofStep φ (B.recs u₀) ls := by
  have hdesc {Φ : CNF V} {v : Fin B.size} (hlt : u₀ < v) (hconΦ : Consistent1CNF Φ)
      (hlenΦ : ∀ c ∈ Φ, c.length ≤ 1) (hw : CNF.UnitWeakens Φ (B.recs v)) :
      ∃ c ∈ ls, ∀ m ∈ c, [Std.Internal.Sat.Literal.negate m] ∈ Φ :=
    let ⟨hcon', hsub'⟩ := consistent1CNF_of_unitWeakens hconΦ hlenΦ (B.clause_length_le _) hw
    let ⟨c, hc, hcl⟩ := hchild hlt hcon'
    ⟨c, hc, fun m hm => hsub' _ (hcl m hm)⟩
  have hfollow {Φ : CNF V} {v : Fin B.size} (hlt : u₀ < v) (hsub : ∀ c ∈ Φ, c ∈ B.recs u₀)
      (hw : CNF.UnitWeakens Φ (B.recs v)) : ProofStep φ (B.recs u₀) ls :=
    let ⟨c, hc, hcl⟩ := hdesc hlt
      ⟨fun h => hcon.1 (hsub [] h), fun m hm hn => hcon.2 m (hsub _ hm) (hsub _ hn)⟩
      (fun c hc => B.clause_length_le u₀ c (hsub c hc)) hw
    ⟨ls, hproof, Nat.le_succ _, fun _ => id, c, hc, fun m hm => hsub _ (hcl m hm)⟩
  cases B.step u₀ with
  | dead hdead => exact (hcon.1 hdead).elim
  | sink c hc hkill =>
    exact ⟨c :: ls, hproof.mem hc, le_rfl, fun _ => List.mem_cons_of_mem _, c,
      List.mem_cons_self, hkill⟩
  | forget _ hnext hw => exact hfollow hnext (fun _ => id) hw
  | newQuery J hJ _ no hy hn hyw hnw =>
    match J, hJ with
    | [], _ => exact hfollow hn (fun _ => id) (by simpa using hnw)
    | [l], _ =>
      have hnw' :
          CNF.UnitWeakens ([Std.Internal.Sat.Literal.negate l] :: B.recs u₀) (B.recs no) := by
        simpa using hnw
      have hlen (a : Literal V) : ∀ c ∈ [a] :: B.recs u₀, c.length ≤ 1 := fun c hc =>
        (List.mem_cons.mp hc).elim (fun h => by simp [h]) (B.clause_length_le u₀ c)
      by_cases hl_in : [l] ∈ B.recs u₀
      · exact hfollow hy (fun _ hc => (List.mem_cons.mp hc).elim (· ▸ hl_in) id) hyw
      · by_cases hlneg_in : [Std.Internal.Sat.Literal.negate l] ∈ B.recs u₀
        · exact hfollow hn (fun _ hc => (List.mem_cons.mp hc).elim (· ▸ hlneg_in) id) hnw'
        · obtain ⟨c₁, hc₁, hcl₁⟩ := hdesc hy (consistent1CNF_cons hcon hlneg_in) (hlen l) hyw
          obtain ⟨c₂, hc₂, hcl₂⟩ :=
            hdesc hn (consistent1CNF_cons hcon (by rwa [negate_negate])) (hlen _) hnw'
          exact exists_resolvent_of_query_branches hproof l hc₁ hc₂ hcl₁ hcl₂
  | splitQuery _ _ _ _ hmem =>
    exact absurd (List.length_append ▸ B.clause_length_le u₀ _ hmem) (by omega)

/-- Any branching `1`-program (`SearchDAG 1 φ`) converts into a syntactic ordinary resolution
refutation of `φ` with at most `B.size` lines [DantchevGalesiMartin2019, §2.1]. -/
theorem toCNFRefutableInSize [DecidableEq V] {φ : CNF V} (B : SearchDAG 1 φ) :
    φ.RefutableInSize B.size := by
  have hbuild : ∀ d ≤ B.size, ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ d ∧
      ∀ u : Fin B.size, B.size - d ≤ u.val → Consistent1CNF (B.recs u) →
        ∃ c ∈ ls, ∀ l ∈ c, [Std.Internal.Sat.Literal.negate l] ∈ B.recs u := fun d hd => by
    induction d with
    | zero => exact ⟨[], .nil, le_rfl, fun u hu _ => by omega⟩
    | succ d ih =>
      obtain ⟨ls, hproof, hlen, hmem⟩ := ih (Nat.le_of_succ_le hd)
      let u₀ : Fin B.size := ⟨B.size - (d + 1), by omega⟩
      by_cases hcon : Consistent1CNF (B.recs u₀)
      · obtain ⟨ls', hp', hlen', hsub', hu₀⟩ := toCNF_vertex_step B u₀ hproof hcon fun {v} hv =>
          hmem v (by have := Fin.lt_def.mp hv; dsimp only [u₀] at this; omega)
        exact ⟨ls', hp', hlen'.trans (Nat.succ_le_succ hlen), fun u hu hconu =>
          if heq : u.val = B.size - (d + 1) then (Fin.ext heq : u = u₀) ▸ hu₀
          else (hmem u (by omega) hconu).imp fun c ⟨hc, hcl⟩ => ⟨hsub' c hc, hcl⟩⟩
      · exact ⟨ls, hproof, hlen.trans (Nat.le_succ _), fun u hu hconu =>
          if heq : u.val = B.size - (d + 1) then (hcon ((Fin.ext heq : u = u₀) ▸ hconu)).elim
          else hmem u (by omega) hconu⟩
  obtain ⟨ls, hproof, hlen, hmem⟩ := hbuild B.size le_rfl
  obtain ⟨c, hc, hcl⟩ :=
    hmem ⟨0, B.size_pos⟩ (by omega) (by simp [Consistent1CNF, B.root_eq])
  exact ⟨ls, hproof, (List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
    simpa [B.root_eq] using hcl l hl) ▸ hc, hlen⟩

/-- Size-preserving equivalence between ordinary resolution refutations (`CNF.RefutableInSize`)
and branching `1`-programs (`SearchDAG 1 φ`) [DantchevGalesiMartin2019, §2.1]. -/
theorem _root_.Cslib.Logic.PL.CNF.refutableInSize_iff_exists_searchDAG [DecidableEq V]
    {φ : CNF V} {N : ℕ} : φ.RefutableInSize N ↔ ∃ B : SearchDAG 1 φ, B.size ≤ N :=
  ⟨fun ⟨_, hp, hnil, hlen⟩ => let ⟨B, hsz⟩ := exists_ofCNFIsProof hp hnil; ⟨B, hsz ▸ hlen⟩,
    fun ⟨B, hB⟩ => let ⟨ls, hp, hnil, hlen⟩ := B.toCNFRefutableInSize;
      ⟨ls, hp, hnil, hlen.trans hB⟩⟩

end SearchDAG

/-! ### Fixed-size syntactic tautology removal on `SearchDAG` -/

@[local simp] private theorem isTautClause_iff [DecidableEq V] {c : Clause V} :
    CNF.isTautClause c = true ↔ ∃ l ∈ c, Std.Internal.Sat.Literal.negate l ∈ c := by
  simp [CNF.isTautClause]

@[local simp] private theorem isTautClause_singleton [DecidableEq V] (l : Literal V) :
    CNF.isTautClause [l] = false :=
  Bool.eq_false_iff.mpr fun h => by simp [negate_ne_self] at h

private theorem isTautClause_eq_false_of_append [DecidableEq V] {J₁ J₂ : Clause V}
    (h : CNF.isTautClause (J₁ ++ J₂) = false) :
    CNF.isTautClause J₁ = false ∧ CNF.isTautClause J₂ = false := by
  simp only [Bool.eq_false_iff, ne_eq, isTautClause_iff] at h ⊢
  grind

private def stripTautRec [DecidableEq V] (Φ : CNF V) : CNF V :=
  Φ.filter (!CNF.isTautClause ·)

@[local simp] private theorem mem_stripTautRec [DecidableEq V] {Φ : CNF V} {c : Clause V} :
    c ∈ stripTautRec Φ ↔ c ∈ Φ ∧ CNF.isTautClause c = false := by
  simp [stripTautRec]

private theorem nil_mem_stripTautRec [DecidableEq V] {Φ : CNF V} :
    ([] : Clause V) ∈ stripTautRec Φ ↔ ([] : Clause V) ∈ Φ := by
  simp [CNF.isTautClause]

private theorem singleton_mem_stripTautRec [DecidableEq V] {Φ : CNF V} {l : Literal V} :
    [l] ∈ stripTautRec Φ ↔ [l] ∈ Φ := by
  simp

/-- Unit-aware weakening from a tautological clause `c'` to a non-tautological clause `c` factors
through a unit clause `[u] ∈ Φ`. -/
private theorem exists_unit_of_isTautClause [DecidableEq V] {Φ : CNF V} {c c' : Clause V}
    (htaut : CNF.isTautClause c' = true) (hc : CNF.isTautClause c = false)
    (hsub : ∀ l ∈ c', l ∈ c ∨ [Std.Internal.Sat.Literal.negate l] ∈ Φ) :
    ∃ u : Literal V, [u] ∈ Φ ∧ (u ∈ c ∨ [Std.Internal.Sat.Literal.negate u] ∈ Φ) := by
  obtain ⟨w, hw, hwneg⟩ := isTautClause_iff.mp htaut
  have := hsub w hw
  have := negate_negate w ▸ hsub _ hwneg
  have : ¬ (w ∈ c ∧ Std.Internal.Sat.Literal.negate w ∈ c) := fun ⟨h, hn⟩ =>
    Bool.false_ne_true (hc.symm.trans (isTautClause_iff.mpr ⟨w, h, hn⟩))
  grind

/-- `CNF.UnitWeakens` is preserved by `stripTautRec`. -/
private theorem unitWeakens_stripTautRec [DecidableEq V] {Φ Ψ : CNF V}
    (hw : CNF.UnitWeakens Φ Ψ) : CNF.UnitWeakens (stripTautRec Φ) (stripTautRec Ψ) := fun c hc => by
  obtain ⟨hcΨ, hc_nt⟩ := mem_stripTautRec.mp hc
  obtain ⟨c', hc'Φ, hsub⟩ := hw c hcΨ
  cases hc't : CNF.isTautClause c'
  · exact ⟨c', mem_stripTautRec.mpr ⟨hc'Φ, hc't⟩, fun l hl =>
      (hsub l hl).imp_right singleton_mem_stripTautRec.mpr⟩
  · obtain ⟨u, hu_mem, hu_sub⟩ := exists_unit_of_isTautClause hc't hc_nt hsub
    exact ⟨[u], singleton_mem_stripTautRec.mpr hu_mem, fun l hl =>
      List.mem_singleton.mp hl ▸ hu_sub.imp_right singleton_mem_stripTautRec.mpr⟩

private theorem unitWeakens_stripTautRec_of_taut [DecidableEq V] {Φ Ψ : CNF V} {J : Clause V}
    (hJt : CNF.isTautClause J = true) (hw : CNF.UnitWeakens (J :: Φ) Ψ) :
    CNF.UnitWeakens (stripTautRec Φ) (stripTautRec Ψ) :=
  (show stripTautRec (J :: Φ) = stripTautRec Φ by simp [stripTautRec, hJt]) ▸
    unitWeakens_stripTautRec hw

private theorem unitWeakens_stripTautRec_cons [DecidableEq V] {Φ Ψ : CNF V} {J : Clause V}
    (hJt : CNF.isTautClause J = false) (hw : CNF.UnitWeakens (J :: Φ) Ψ) :
    CNF.UnitWeakens (J :: stripTautRec Φ) (stripTautRec Ψ) :=
  (show stripTautRec (J :: Φ) = J :: stripTautRec Φ by simp [stripTautRec, hJt]) ▸
    unitWeakens_stripTautRec hw

/-- In a `splitQuery` whose combined clause `J₁ ++ J₂` contains a complementary pair `w ∈ J₁` and
`w.negate ∈ J₂`, the `no` branch edge from `J₂ :: Φ` weakens to the `newQuery J₁` `no` branch. -/
private theorem unitWeakens_stripTautRec_cross [DecidableEq V] {Φ Ψ : CNF V} {J₁ J₂ : Clause V}
    {w : Literal V} (hw1 : w ∈ J₁) (hw2 : Std.Internal.Sat.Literal.negate w ∈ J₂)
    (hw : CNF.UnitWeakens (J₂ :: Φ) Ψ) :
    CNF.UnitWeakens (J₁.map (fun l => [Std.Internal.Sat.Literal.negate l]) ++ stripTautRec Φ)
      (stripTautRec Ψ) := fun c hc => by
  obtain ⟨hc_no, hc_nt⟩ := mem_stripTautRec.mp hc
  obtain ⟨c', hc', hsub⟩ := hw c hc_no
  have hto {l : Literal V} (hl : [l] ∈ J₂ :: Φ) :
      [l] ∈ J₁.map (fun x => [Std.Internal.Sat.Literal.negate x]) ++ stripTautRec Φ :=
    (List.mem_cons.mp hl).elim
      (fun hJ => List.mem_append_left _ (List.mem_map.mpr
        ⟨w, hw1, congrArg List.singleton (List.mem_singleton.mp (hJ ▸ hw2))⟩))
      (fun hu => List.mem_append_right _ (singleton_mem_stripTautRec.mpr hu))
  cases hc't : CNF.isTautClause c'
  · rcases List.mem_cons.mp hc' with rfl | hc'u
    · exact ⟨[Std.Internal.Sat.Literal.negate w], List.mem_append_left _ (List.mem_map_of_mem hw1),
        fun l hl => List.mem_singleton.mp hl ▸
          (hsub _ hw2).imp_right fun hu => hto (by simpa using hu)⟩
    · exact ⟨c', List.mem_append_right _ (mem_stripTautRec.mpr ⟨hc'u, hc't⟩),
        fun l hl => (hsub l hl).imp_right hto⟩
  · obtain ⟨x, hx_mem, hx_sub⟩ := exists_unit_of_isTautClause hc't hc_nt hsub
    exact ⟨[x], hto hx_mem, fun l hl => List.mem_singleton.mp hl ▸ hx_sub.imp_right hto⟩

/-- Removing syntactically tautological clauses (`CNF.isTautClause`) from every vertex record of a
`SearchDAG s φ` yields a valid `SearchDAG s φ` of the exact same `size` with tautology-free
records. -/
def SearchDAG.stripTautologies [DecidableEq V] {s : ℕ} {φ : CNF V}
    (B : SearchDAG s φ) : SearchDAG s φ where
  size := B.size
  size_pos := B.size_pos
  recs u := (B.recs u).filter (!CNF.isTautClause ·)
  root_eq := by simp [B.root_eq]
  clause_length_le u c hc := B.clause_length_le u c (List.mem_of_mem_filter hc)
  step u := match B.step u with
    | .dead hdead => .dead (nil_mem_stripTautRec.mpr hdead)
    | .sink c hc hkill => .sink c hc fun l hl => singleton_mem_stripTautRec.mpr (hkill l hl)
    | .forget next hnext hw => .forget next hnext (unitWeakens_stripTautRec hw)
    | .newQuery J hJ yes no hy hn hyw hnw =>
      if hJt : CNF.isTautClause J = true then
        .forget yes hy (unitWeakens_stripTautRec_of_taut hJt hyw)
      else
        .newQuery J hJ yes no hy hn
          (unitWeakens_stripTautRec_cons (Bool.eq_false_iff.mpr hJt) hyw) (by
            have hno :
                stripTautRec
                  (J.map (fun l => [Std.Internal.Sat.Literal.negate l]) ++ B.recs u) =
                J.map (fun l => [Std.Internal.Sat.Literal.negate l]) ++
                  stripTautRec (B.recs u) := by
              simp only [stripTautRec, List.filter_append]
              refine congrArg (· ++ stripTautRec (B.recs u))
                (List.filter_eq_self.mpr fun d hd => ?_)
              obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd
              simp [isTautClause_singleton]
            exact hno ▸ unitWeakens_stripTautRec hnw)
    | .splitQuery J₁ J₂ hJ₁ hJ₂ hmem yes no hy hn hyw hnw =>
      if hmem_t : CNF.isTautClause (J₁ ++ J₂) = true then
        if h1 : CNF.isTautClause J₁ = true then
          .forget yes hy (unitWeakens_stripTautRec_of_taut h1 hyw)
        else if h2 : CNF.isTautClause J₂ = true then
          .forget no hn (unitWeakens_stripTautRec_of_taut h2 hnw)
        else
          have h1f : CNF.isTautClause J₁ = false := Bool.eq_false_iff.mpr h1
          have h2f : CNF.isTautClause J₂ = false := Bool.eq_false_iff.mpr h2
          have hex : ∃ w ∈ J₁, Std.Internal.Sat.Literal.negate w ∈ J₂ := by
            obtain ⟨w, hw, hwn⟩ := isTautClause_iff.mp hmem_t
            rcases List.mem_append.mp hw with hw1 | hw2 <;>
              rcases List.mem_append.mp hwn with hn1 | hn2
            · exact (h1 (isTautClause_iff.mpr ⟨w, hw1, hn1⟩)).elim
            · exact ⟨w, hw1, hn2⟩
            · exact ⟨Std.Internal.Sat.Literal.negate w, hn1, by simpa using hw2⟩
            · exact (h2 (isTautClause_iff.mpr ⟨w, hw2, hn2⟩)).elim
          have hlen1 : J₁.length ≤ s :=
            (Nat.le_add_right _ J₂.length).trans
              (List.length_append ▸ B.clause_length_le u _ hmem)
          .newQuery J₁ hlen1 yes no hy hn (unitWeakens_stripTautRec_cons h1f hyw)
            (by obtain ⟨_, hw1, hw2⟩ := hex; exact unitWeakens_stripTautRec_cross hw1 hw2 hnw)
      else
        have hmf : CNF.isTautClause (J₁ ++ J₂) = false := Bool.eq_false_iff.mpr hmem_t
        have h12 := isTautClause_eq_false_of_append hmf
        .splitQuery J₁ J₂ hJ₁ hJ₂ (mem_stripTautRec.mpr ⟨hmem, hmf⟩) yes no hy hn
          (unitWeakens_stripTautRec_cons h12.left hyw)
          (unitWeakens_stripTautRec_cons h12.right hnw)

@[simp] theorem SearchDAG.stripTautologies_size [DecidableEq V] {s : ℕ} {φ : CNF V}
    (B : SearchDAG s φ) : B.stripTautologies.size = B.size := by rfl

@[simp] theorem SearchDAG.stripTautologies_recs [DecidableEq V] {s : ℕ} {φ : CNF V}
    (B : SearchDAG s φ) (u : Fin B.stripTautologies.size) :
    B.stripTautologies.recs u =
      (B.recs ⟨u.val, B.stripTautologies_size ▸ u.isLt⟩).filter (!CNF.isTautClause ·) := by rfl

/-- No record clause in `B.stripTautologies` is a syntactic tautology (`CNF.isTautClause`). -/
theorem SearchDAG.isTautClause_eq_false_of_mem_stripTautologies [DecidableEq V] {s : ℕ}
    {φ : CNF V} (B : SearchDAG s φ) (u : Fin B.stripTautologies.size) {c : Clause V}
    (hc : c ∈ B.stripTautologies.recs u) : CNF.isTautClause c = false :=
  (mem_stripTautRec.mp hc).right

end Cslib.Logic.PL
