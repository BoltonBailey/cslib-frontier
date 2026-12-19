/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.QBF.QResolution.Defs
import CslibFrontier.Logics.Propositional.QBF.QResolution.Soundness

/-!
# The Kleine Büning–Karpinski–Flögel formula family `KBKF_n` and linear `QU-Resolution` refutations

Defines the `KBKF_n` formula family ([KleineBuningKarpinskiFlogel1995]), establishes its
well-formedness and quantifier-level API, constructs `O(n)`-size (`≤ 13 * n`) `QU-Resolution`
refutations (`kbkf_quRes_upperBound`), and concludes that `KBKF_n` evaluates to `false`
(`kbkfPCNF_eval_false`).

## Main definitions

* `Cslib.Logic.PL.QBF.KBKFVar`, `Cslib.Logic.PL.QBF.kbkfDE`, `Cslib.Logic.PL.QBF.kbkfBlocks`,
  `Cslib.Logic.PL.QBF.kbkfPref`, `Cslib.Logic.PL.QBF.kbkfRoot`, `Cslib.Logic.PL.QBF.kbkfTrans`,
  `Cslib.Logic.PL.QBF.kbkfBottom`, `Cslib.Logic.PL.QBF.kbkfFClause`,
  `Cslib.Logic.PL.QBF.kbkfMatrix`, `Cslib.Logic.PL.QBF.kbkfPCNF`: the `KBKF_n` prenex CNF family.

## Main results

* `Cslib.Logic.PL.QBF.kbkfPCNF_wellFormed`: every `KBKF_n` formula is well-formed.
* `Cslib.Logic.PL.QBF.kbkf_quRes_upperBound`: `KBKF_n` has `≤ 13 * n`-line `QU-Resolution`
  refutations for `1 ≤ n`.
* `Cslib.Logic.PL.QBF.kbkfPCNF_eval_false`: every `KBKF_n` formula evaluates to `false`.

## References

* [H. Kleine Büning, M. Karpinski, A. Flögel, *Resolution for Quantified Boolean Formulas*]
  [KleineBuningKarpinskiFlogel1995]
* [A. Van Gelder, *Contributions to the Theory of Practical Quantified Boolean Formula Solving*]
  [VanGelder2012]
-/

public section

namespace Cslib.Logic.PL.QBF

open Cslib.Logic.PL

/-- Variables of the Kleine Büning–Karpinski–Flögel formula `KBKF_n`: `d_i` and `e_i`
(existential at block `2 * i`), `x_i` (universal at block `2 * i + 1`), and `f_j` (existential in
the innermost block `2 * n`). -/
inductive KBKFVar (n : ℕ) : Type where
  | d (i : Fin n)
  | e (i : Fin n)
  | x (i : Fin n)
  | f (j : Fin n)
  deriving DecidableEq

/-- Unified constructor selecting `.d i` (`pol = true`) or `.e i` (`pol = false`). -/
@[expose] def kbkfDE {n : ℕ} (pol : Bool) (i : Fin n) : KBKFVar n :=
  if pol then .d i else .e i

/-- Equality characterization for `kbkfDE`. -/
@[simp] theorem kbkfDE_eq_iff {n : ℕ} {b₁ b₂ : Bool} {i₁ i₂ : Fin n} :
    kbkfDE b₁ i₁ = kbkfDE b₂ i₂ ↔ b₁ = b₂ ∧ i₁ = i₂ := by
  cases b₁ <;> cases b₂ <;> simp [kbkfDE]

/-- `kbkfDE` variables are distinct from universal `x` variables. -/
@[simp] theorem kbkfDE_ne_x {n : ℕ} (pol : Bool) (i j : Fin n) : kbkfDE pol i ≠ KBKFVar.x j := by
  cases pol <;> simp [kbkfDE]

/-- `kbkfDE` variables are distinct from innermost `f` variables. -/
@[simp] theorem kbkfDE_ne_f {n : ℕ} (pol : Bool) (i j : Fin n) : kbkfDE pol i ≠ KBKFVar.f j := by
  cases pol <;> simp [kbkfDE]

/-- Helper building the interleaved `∃ d_i e_i. ∀ x_i.` quantifier prefix blocks for `KBKF_n`. -/
@[expose] def kbkfBlocks {n : ℕ} (l : List (Fin n)) : List (Bool × List (KBKFVar n)) :=
  l.flatMap fun i => [(true, [.d i, .e i]), (false, [.x i])]

/-- Quantifier prefix `∃ d₀ e₀ ∀ x₀ ⋯ ∃ d_{n-1} e_{n-1} ∀ x_{n-1} ∃ f₀ ⋯ f_{n-1}` of `KBKF_n`. -/
@[expose] def kbkfPref (n : ℕ) : List (Bool × List (KBKFVar n)) :=
  kbkfBlocks (List.finRange n) ++ [(true, List.ofFn KBKFVar.f)]

/-- Root clause `¬d₀ ∨ ¬e₀` of `KBKF_n` (or empty clause when `n = 0`). -/
@[expose] def kbkfRoot (n : ℕ) : Clause (KBKFVar n) :=
  if hn : 0 < n then [(.d ⟨0, hn⟩, false), (.e ⟨0, hn⟩, false)] else []

/-- Transition clause for `d_i` (`d_i ∨ x_i ∨ ¬d_{i+1} ∨ ¬e_{i+1}`) or `e_i`
(`e_i ∨ ¬x_i ∨ ¬d_{i+1} ∨ ¬e_{i+1}`), indexed by `pol : Bool` and `i : Fin (n - 1)`. -/
@[expose] def kbkfTrans {n : ℕ} (pol : Bool) (i : Fin (n - 1)) : Clause (KBKFVar n) :=
  let i0 : Fin n := ⟨i.val, by omega⟩
  let i1 : Fin n := ⟨i.val + 1, by omega⟩
  [(kbkfDE pol i0, true), (.x i0, pol), (.d i1, false), (.e i1, false)]

/-- Bottom clause `d_{n-1} ∨ x_{n-1} ∨ ¬f₀ ∨ ⋯ ∨ ¬f_{n-1}` (`pol = true`) or
`e_{n-1} ∨ ¬x_{n-1} ∨ ¬f₀ ∨ ⋯ ∨ ¬f_{n-1}` (`pol = false`). -/
@[expose] def kbkfBottom {n : ℕ} (pol : Bool) (hn : 0 < n) : Clause (KBKFVar n) :=
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  [(kbkfDE pol last, true), (.x last, pol)] ++ (List.finRange n).map fun j => (.f j, false)

/-- Universal-extension `f`-clause `f_j ∨ x_j` (`pol = true`) or `f_j ∨ ¬x_j` (`pol = false`). -/
@[expose] def kbkfFClause {n : ℕ} (pol : Bool) (j : Fin n) : Clause (KBKFVar n) :=
  [(.f j, true), (.x j, pol)]

/-- CNF matrix of the Kleine Büning–Karpinski–Flögel formula `KBKF_n`. -/
@[expose] def kbkfMatrix (n : ℕ) : CNF (KBKFVar n) :=
  if hn : 0 < n then
    [kbkfRoot n] ++
      (List.finRange (n - 1)).flatMap (fun i => [kbkfTrans true i, kbkfTrans false i]) ++
      [kbkfBottom true hn, kbkfBottom false hn] ++
      (List.finRange n).flatMap fun j => [kbkfFClause true j, kbkfFClause false j]
  else
    [[]]

/-- The Kleine Büning–Karpinski–Flögel prenex CNF formula `KBKF_n`. -/
@[expose] def kbkfPCNF (n : ℕ) : PCNF (KBKFVar n) :=
  ⟨kbkfPref n, kbkfMatrix n⟩

private theorem mem_kbkfBlocks_prefVars {n : ℕ} {l : List (Fin n)} {v : KBKFVar n} :
    v ∈ PCNF.prefVarsList (kbkfBlocks l) ↔ ∃ i ∈ l, v = .d i ∨ v = .e i ∨ v = .x i := by
  simp only [PCNF.prefVarsList, kbkfBlocks, List.mem_flatten, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, ⟨_, ⟨i, hi, rfl | rfl⟩, rfl⟩, hv⟩ <;> simp only [List.mem_cons, List.not_mem_nil,
      or_false] at hv <;> exact ⟨i, hi, by grind⟩
  · rintro ⟨i, hi, rfl | rfl | rfl⟩
    · exact ⟨[.d i, .e i], ⟨(true, [.d i, .e i]), ⟨i, hi, Or.inl rfl⟩, rfl⟩, by simp⟩
    · exact ⟨[.d i, .e i], ⟨(true, [.d i, .e i]), ⟨i, hi, Or.inl rfl⟩, rfl⟩, by simp⟩
    · exact ⟨[.x i], ⟨(false, [.x i]), ⟨i, hi, Or.inr rfl⟩, rfl⟩, by simp⟩

private theorem kbkfBlocks_nodup {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) :
    (PCNF.prefVarsList (kbkfBlocks l)).Nodup := by
  induction l with
  | nil => simp [kbkfBlocks]
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    change (.d a :: .e a :: .x a :: PCNF.prefVarsList (kbkfBlocks rest)).Nodup
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, ih hl.2⟩⟩⟩ <;>
      simp [List.mem_cons, mem_kbkfBlocks_prefVars, hl.1]

/-- Every `KBKF_n` formula is well-formed. -/
theorem kbkfPCNF_wellFormed (n : ℕ) : (kbkfPCNF n).WellFormed := by
  constructor
  · simp only [PCNF.prefVars, kbkfPCNF, kbkfPref, PCNF.prefVarsList_append, PCNF.prefVarsList_cons,
      PCNF.prefVarsList_nil, List.append_nil]
    refine List.nodup_append.2 ⟨kbkfBlocks_nodup (List.nodup_finRange n),
      List.nodup_ofFn_ofInjective fun _ _ h => KBKFVar.f.inj h, fun v hv1 w hw heq => ?_⟩
    subst heq
    obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hw
    obtain ⟨_, _, hi⟩ := mem_kbkfBlocks_prefVars.1 hv1
    rcases hi with h | h | h <;> cases h
  · intro v _
    simp only [PCNF.prefVars, kbkfPCNF, kbkfPref, PCNF.prefVarsList_append, PCNF.prefVarsList_cons,
      PCNF.prefVarsList_nil, List.append_nil, List.mem_append, mem_kbkfBlocks_prefVars,
      List.mem_finRange, true_and, List.mem_ofFn]
    cases v <;> grind

private theorem quantOf?_kbkfBlocks {n : ℕ} :
    ∀ (l : List (Fin n)) (tail : List (Bool × List (KBKFVar n))) (v : KBKFVar n),
      (∀ j ∈ l, v ≠ .d j ∧ v ≠ .e j ∧ v ≠ .x j) →
      PCNF.quantOf? (kbkfBlocks l ++ tail) v =
        (PCNF.quantOf? tail v).map fun p => (p.1, 2 * l.length + p.2)
  | [], tail, v, _ => by simp [kbkfBlocks]
  | j :: rest, tail, v, hnot => by
    obtain ⟨hd, he, hx⟩ := hnot j List.mem_cons_self
    have ih := quantOf?_kbkfBlocks rest tail v fun k hk => hnot k (List.mem_cons_of_mem _ hk)
    have hcons : kbkfBlocks (j :: rest) =
        (true, [.d j, .e j]) :: (false, [.x j]) :: kbkfBlocks rest := rfl
    rw [hcons, List.cons_append, List.cons_append]
    simp only [PCNF.quantOf?, List.mem_cons, List.not_mem_nil, hd, he, hx, or_self,
      ↓reduceIte, ih, Option.map_map, Function.comp_def, List.length_cons]
    cases PCNF.quantOf? tail v
    · rfl
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      omega

private theorem kbkf_quantOf?_dex {n : ℕ} (i : Fin n) :
    PCNF.quantOf? (kbkfPref n) (.d i) = some (true, 2 * i.val) ∧
    PCNF.quantOf? (kbkfPref n) (.e i) = some (true, 2 * i.val) ∧
    PCNF.quantOf? (kbkfPref n) (.x i) = some (false, 2 * i.val + 1) := by
  let l1 := (List.finRange n).take i.val
  let l2 := (List.finRange n).drop (i.val + 1)
  have hpref : kbkfPref n = kbkfBlocks l1 ++
      ((true, [.d i, .e i]) :: (false, [.x i]) ::
        (kbkfBlocks l2 ++ [(true, List.ofFn KBKFVar.f)])) := by
    have hfr : List.finRange n = l1 ++ i :: l2 := by
      rw [← List.take_append_drop i.val (List.finRange n)]
      congr 1
      rw [List.drop_eq_getElem_cons (by simp), List.getElem_finRange]
      rfl
    rw [kbkfPref, hfr]
    simp only [kbkfBlocks, l1, l2, List.flatMap_append, List.flatMap_cons, List.cons_append,
      List.nil_append, List.append_assoc]
  have hl1 : l1.length = i.val := List.length_take_of_le (by simp [i.isLt.le])
  have hne {j : Fin n} (hj : j ∈ l1) : i ≠ j := fun heq => by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hj
    simp only [l1, List.length_take, List.length_finRange] at hk
    rw [List.getElem_take, List.getElem_finRange] at hget
    have hval := congrArg Fin.val (hget.trans heq.symm)
    simp at hval
    omega
  rw [hpref]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [quantOf?_kbkfBlocks l1 _ _ (fun j hj => by simp [hne hj]), hl1] <;>
    simp [PCNF.quantOf?]

private theorem kbkf_quantOf?_f {n : ℕ} (j : Fin n) :
    PCNF.quantOf? (kbkfPref n) (.f j) = some (true, 2 * n) := by
  rw [kbkfPref, quantOf?_kbkfBlocks _ _ _ (by simp), List.length_finRange]
  simp [PCNF.quantOf?, List.mem_ofFn]

/-- Every `d_i` variable is existential in `kbkfPCNF n`. -/
@[simp] theorem kbkf_isEx_d {n : ℕ} (i : Fin n) : (kbkfPCNF n).isEx (.d i) = true := by
  simp [PCNF.isEx, kbkfPCNF, (kbkf_quantOf?_dex i).1]

/-- Every `e_i` variable is existential in `kbkfPCNF n`. -/
@[simp] theorem kbkf_isEx_e {n : ℕ} (i : Fin n) : (kbkfPCNF n).isEx (.e i) = true := by
  simp [PCNF.isEx, kbkfPCNF, (kbkf_quantOf?_dex i).2.1]

/-- Every `kbkfDE pol i` variable is existential in `kbkfPCNF n`. -/
theorem kbkf_isEx_de {n : ℕ} (pol : Bool) (i : Fin n) :
    (kbkfPCNF n).isEx (kbkfDE pol i) = true := by
  cases pol <;> simp [kbkfDE]

/-- Every `f_j` variable is existential in `kbkfPCNF n`. -/
@[simp] theorem kbkf_isEx_f {n : ℕ} (j : Fin n) : (kbkfPCNF n).isEx (.f j) = true := by
  simp [PCNF.isEx, kbkfPCNF, kbkf_quantOf?_f j]

/-- Every `x_i` variable is not existential in `kbkfPCNF n`. -/
@[simp] theorem kbkf_isEx_x {n : ℕ} (i : Fin n) : (kbkfPCNF n).isEx (.x i) = false := by
  simp [PCNF.isEx, kbkfPCNF, (kbkf_quantOf?_dex i).2.2]

private theorem kbkf_isAll_x {n : ℕ} (i : Fin n) : (kbkfPCNF n).isAll (.x i) = true := by
  simp [PCNF.isAll, kbkfPCNF, (kbkf_quantOf?_dex i).2.2]

/-- Every universal variable of `kbkfPCNF n` has the form `.x k`. -/
theorem kbkf_exists_x_of_isAll {n : ℕ} {u : KBKFVar n}
    (hu : (kbkfPCNF n).isAll u = true) : ∃ k : Fin n, u = .x k := by
  cases u with
  | d i => simp [PCNF.isAll, kbkfPCNF, (kbkf_quantOf?_dex i).1] at hu
  | e i => simp [PCNF.isAll, kbkfPCNF, (kbkf_quantOf?_dex i).2.1] at hu
  | x i => exact ⟨i, rfl⟩
  | f j => simp [PCNF.isAll, kbkfPCNF, kbkf_quantOf?_f j] at hu

/-- Quantifier block level of `.d i` in `kbkfPCNF n`. -/
@[simp] theorem kbkf_level_d {n : ℕ} (i : Fin n) : (kbkfPCNF n).level (.d i) = 2 * i.val := by
  simp [PCNF.level, kbkfPCNF, (kbkf_quantOf?_dex i).1]

/-- Quantifier block level of `.e i` in `kbkfPCNF n`. -/
@[simp] theorem kbkf_level_e {n : ℕ} (i : Fin n) : (kbkfPCNF n).level (.e i) = 2 * i.val := by
  simp [PCNF.level, kbkfPCNF, (kbkf_quantOf?_dex i).2.1]

/-- Quantifier block level of `kbkfDE pol i` in `kbkfPCNF n`. -/
theorem kbkf_level_de {n : ℕ} (pol : Bool) (i : Fin n) :
    (kbkfPCNF n).level (kbkfDE pol i) = 2 * i.val := by
  cases pol <;> simp [kbkfDE]

/-- Quantifier block level of `.x i` in `kbkfPCNF n`. -/
theorem kbkf_level_x {n : ℕ} (i : Fin n) : (kbkfPCNF n).level (.x i) = 2 * i.val + 1 := by
  simp [PCNF.level, kbkfPCNF, (kbkf_quantOf?_dex i).2.2]

/-- Quantifier block level of `.f j` in `kbkfPCNF n`. -/
@[simp] theorem kbkf_level_f {n : ℕ} (j : Fin n) : (kbkfPCNF n).level (.f j) = 2 * n := by
  simp [PCNF.level, kbkfPCNF, kbkf_quantOf?_f j]

/-- Clause classification for `kbkfMatrix n` when `0 < n`. -/
theorem kbkf_mem_matrix_pos_iff {n : ℕ} (hn : 0 < n) {c : Clause (KBKFVar n)} :
    c ∈ kbkfMatrix n ↔
      c = kbkfRoot n ∨
      (∃ (pol : Bool) (i : Fin (n - 1)), c = kbkfTrans pol i) ∨
      (∃ pol : Bool, c = kbkfBottom pol hn) ∨
      (∃ (pol : Bool) (j : Fin n), c = kbkfFClause pol j) := by
  simp only [kbkfMatrix, hn, ↓reduceDIte, List.mem_append, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((rfl | ⟨i, rfl | rfl⟩) | (rfl | rfl)) | ⟨j, rfl | rfl⟩) <;> grind
  · rintro (rfl | ⟨_ | _, i, rfl⟩ | ⟨_ | _, rfl⟩ | ⟨_ | _, j, rfl⟩) <;> grind

private def kbkfNoOpp {V : Type*} (c : Clause V) : Prop :=
  ∀ l₁ ∈ c, ∀ l₂ ∈ c, l₁.1 = l₂.1 → l₁.2 = l₂.2

private theorem kbkf_isTautClause_eq_false_of_noOpp {V : Type*} [DecidableEq V]
    {c : Clause V} (h : kbkfNoOpp c) : CNF.isTautClause c = false :=
  PCNF.isTautClause_eq_false_iff.2 fun l hl hneg => by
    have heq := h l hl (l.1, !l.2) hneg rfl
    cases hb : l.2 <;> simp [hb] at heq

private theorem kbkf_matrix_noOpp {n : ℕ} (hn : 0 < n) {c : Clause (KBKFVar n)}
    (hc : c ∈ kbkfMatrix n) : kbkfNoOpp c := by
  intro l₁ hl₁ l₂ hl₂ hv
  rcases (kbkf_mem_matrix_pos_iff hn).1 hc with rfl | ⟨pol, i, rfl⟩ | ⟨pol, rfl⟩ | ⟨pol, j, rfl⟩
  · simp only [kbkfRoot, hn, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hl₁ hl₂
    rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl <;> rfl
  · simp only [kbkfTrans, List.mem_cons, List.not_mem_nil, or_false] at hl₁ hl₂
    rcases hl₁ with rfl | rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl | rfl
    all_goals first | rfl | (cases pol <;> simp [kbkfDE] at hv)
  · simp only [kbkfBottom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hl₁ hl₂
    rcases hl₁ with (rfl | rfl) | ⟨_, _, rfl⟩ <;> rcases hl₂ with (rfl | rfl) | ⟨_, _, rfl⟩
    all_goals first | rfl | (cases pol <;> simp [kbkfDE] at hv)
  · simp only [kbkfFClause, List.mem_cons, List.not_mem_nil, or_false] at hl₁ hl₂
    rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl
    all_goals first | rfl | exact absurd hv (by simp)

private def kbkfUnitPos {V : Type*} (v : V) (c : Clause V) : Prop :=
  (v, true) ∈ c ∧ ∀ l ∈ c, l = (v, true)

private structure KBKFProofState (n : ℕ) where
  ls : List (Clause (KBKFVar n))
  hpf : (kbkfPCNF n).IsProof true ls

private theorem KBKFProofState.resolveUnit {n : ℕ} (st : KBKFProofState n)
    {u c : Clause (KBKFVar n)} {v : KBKFVar n}
    (hu_mem : u ∈ st.ls) (hc_mem : c ∈ st.ls)
    (hv_ex : (kbkfPCNF n).isEx v = true) (hu : kbkfUnitPos v u)
    (hv_neg : (v, false) ∈ c) (hnoOpp : kbkfNoOpp c) :
    ∃ st' : KBKFProofState n,
      st'.ls = u.resolvent c v :: st.ls ∧
      (∀ l ∈ u.resolvent c v, l ∈ c ∧ l ≠ (v, false)) ∧
      kbkfNoOpp (u.resolvent c v) := by
  have hsub : ∀ l ∈ u.resolvent c v, l ∈ c ∧ l ≠ (v, false) := fun l hl =>
    (Clause.mem_resolvent.1 hl).elim (fun ⟨hlu, hne⟩ => absurd (hu.2 l hlu) hne) id
  have hno' : kbkfNoOpp (u.resolvent c v) := fun l₁ hl₁ l₂ hl₂ hv =>
    hnoOpp l₁ (hsub l₁ hl₁).1 l₂ (hsub l₂ hl₂).1 hv
  exact ⟨⟨u.resolvent c v :: st.ls, st.hpf.resolvent v hu_mem hc_mem (Or.inl hv_ex) hu.1 hv_neg
    (kbkf_isTautClause_eq_false_of_noOpp hno')⟩, rfl, hsub, hno'⟩

private theorem KBKFProofState.resolveAxiomDE {n : ℕ} (hn : 0 < n) (st : KBKFProofState n)
    {t0 ud ue : Clause (KBKFVar n)} {i : Fin n}
    (ht0_mem : t0 ∈ (kbkfPCNF n).matrix)
    (hd_in : (.d i, false) ∈ t0) (he_in : (.e i, false) ∈ t0)
    (hud_mem : ud ∈ st.ls) (hue_mem : ue ∈ st.ls)
    (hud : kbkfUnitPos (.d i) ud) (hue : kbkfUnitPos (.e i) ue) :
    ∃ st' : KBKFProofState n,
      st'.ls.length = st.ls.length + 3 ∧
      (∀ w ∈ st.ls, w ∈ st'.ls) ∧
      ∃ c ∈ st'.ls,
        (∀ l ∈ t0, l ≠ (.d i, false) → l ≠ (.e i, false) → l ∈ c) ∧
        (∀ l ∈ c, l ∈ t0 ∧ l ≠ (.d i, false) ∧ l ≠ (.e i, false)) := by
  have ht0_noOpp := kbkf_matrix_noOpp hn ht0_mem
  let st1 : KBKFProofState n :=
    ⟨t0 :: st.ls, st.hpf.axiom_ ht0_mem (kbkf_isTautClause_eq_false_of_noOpp ht0_noOpp)⟩
  obtain ⟨st2, hls2, ht1_sub, ht1_noOpp⟩ := st1.resolveUnit
    (List.mem_cons_of_mem _ hud_mem) List.mem_cons_self (kbkf_isEx_d i) hud hd_in ht0_noOpp
  obtain ⟨st3, hls3, ht2_sub, _⟩ := st2.resolveUnit
    (hls2 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hue_mem)) (hls2 ▸ List.mem_cons_self)
    (kbkf_isEx_e i) hue (Clause.mem_resolvent.2 (Or.inr ⟨he_in, by simp⟩)) ht1_noOpp
  exact ⟨st3, by simp only [hls3, hls2, st1, List.length_cons],
    fun w hw => hls3 ▸ List.mem_cons_of_mem _ (hls2 ▸ List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hw)),
    ue.resolvent (ud.resolvent t0 (.d i)) (.e i), hls3 ▸ List.mem_cons_self,
    fun l hl hnd hne =>
      Clause.mem_resolvent.2 (Or.inr ⟨Clause.mem_resolvent.2 (Or.inr ⟨hl, hnd⟩), hne⟩),
    fun l hl => ⟨(ht1_sub l (ht2_sub l hl).1).1, (ht1_sub l (ht2_sub l hl).1).2, (ht2_sub l hl).2⟩⟩

private theorem KBKFProofState.univRedDE {n : ℕ} (st : KBKFProofState n)
    {c : Clause (KBKFVar n)} {pol : Bool} {i : Fin n} (hc_mem : c ∈ st.ls)
    (hde : (kbkfDE pol i, true) ∈ c)
    (honly : ∀ l ∈ c, l = (kbkfDE pol i, true) ∨ l = (.x i, pol)) :
    ∃ st' : KBKFProofState n,
      st'.ls.length = st.ls.length + 1 ∧
      (∀ w ∈ st.ls, w ∈ st'.ls) ∧
      ∃ u ∈ st'.ls, kbkfUnitPos (kbkfDE pol i) u := by
  have hred : ∀ l ∈ c, (kbkfPCNF n).isEx l.1 = true →
      (kbkfPCNF n).level l.1 < (kbkfPCNF n).level (.x i) := fun l hl hlex => by
    rcases honly l hl with rfl | rfl
    · simp only [kbkf_level_de, kbkf_level_x]
      omega
    · simp at hlex
  let u := c.filter fun l => decide (l.1 ≠ .x i)
  refine ⟨⟨u :: st.ls, st.hpf.univRed (.x i) hc_mem (kbkf_isAll_x i) hred⟩, rfl,
    fun _ hw => List.mem_cons_of_mem _ hw, u, List.mem_cons_self,
    List.mem_filter.2 ⟨hde, decide_eq_true (kbkfDE_ne_x pol i i)⟩, fun l hl => ?_⟩
  rcases List.mem_filter.1 hl with ⟨hlc, hne⟩
  rcases honly l hlc with rfl | rfl
  · rfl
  · simp at hne

private theorem kbkf_deriveFUnits (n : ℕ) (hn : 0 < n) (js : List (Fin n)) :
    ∃ st : KBKFProofState n,
      st.ls.length = 3 * js.length ∧
      ∀ j ∈ js, ∃ u ∈ st.ls, kbkfUnitPos (.f j) u := by
  induction js with
  | nil => exact ⟨⟨[], .nil⟩, rfl, fun _ h => by simp at h⟩
  | cons j rest ih =>
    obtain ⟨st, hlen, hrest⟩ := ih
    let c1 := kbkfFClause true j
    let c2 := kbkfFClause false j
    let res := c1.resolvent c2 (.x j)
    have hpf2 : (kbkfPCNF n).IsProof true (c2 :: c1 :: st.ls) :=
      have h1 := (kbkf_mem_matrix_pos_iff hn).2 (Or.inr (Or.inr (Or.inr ⟨true, j, rfl⟩)))
      have h2 := (kbkf_mem_matrix_pos_iff hn).2 (Or.inr (Or.inr (Or.inr ⟨false, j, rfl⟩)))
      (st.hpf.axiom_ h1 (kbkf_isTautClause_eq_false_of_noOpp (kbkf_matrix_noOpp hn h1))).axiom_
        h2 (kbkf_isTautClause_eq_false_of_noOpp (kbkf_matrix_noOpp hn h2))
    have hres_sub : ∀ l ∈ res, l = (.f j, true) := fun l hl => by
      rcases Clause.mem_resolvent.1 hl with ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩ <;>
        simp only [c1, c2, kbkfFClause, List.mem_cons, List.not_mem_nil, or_false] at *
      · exact hl1.resolve_right hne1
      · exact hl2.resolve_right hne2
    have hpf3 : (kbkfPCNF n).IsProof true (res :: c2 :: c1 :: st.ls) :=
      hpf2.resolvent (.x j) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (Or.inr ⟨rfl, kbkf_isAll_x j⟩) (by simp [c1, kbkfFClause]) (by simp [c2, kbkfFClause])
        (kbkf_isTautClause_eq_false_of_noOpp fun l₁ h₁ l₂ h₂ _ => by
          rw [hres_sub l₁ h₁, hres_sub l₂ h₂])
    refine ⟨⟨res :: c2 :: c1 :: st.ls, hpf3⟩,
      by rw [List.length_cons, List.length_cons, List.length_cons, hlen, List.length_cons,
          Nat.mul_succ, Nat.add_comm],
      fun j' hj' => (List.mem_cons.1 hj').elim
        (· ▸ ⟨res, List.mem_cons_self,
          Clause.mem_resolvent.2 (Or.inl ⟨by simp [c1, kbkfFClause], by simp⟩), hres_sub⟩)
        fun hjrest =>
          let ⟨u, hu_mem, hu_unit⟩ := hrest j' hjrest
          ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu_mem)),
            hu_unit⟩⟩

private theorem kbkf_stripFUnits {n : ℕ} (st : KBKFProofState n)
    (hun : ∀ j : Fin n, ∃ u ∈ st.ls, kbkfUnitPos (.f j) u)
    {pol : Bool} {hn : 0 < n} (js : List (Fin n)) :
    ∃ st' : KBKFProofState n,
      st'.ls.length ≤ st.ls.length + 1 + js.length ∧
      (∀ u ∈ st.ls, u ∈ st'.ls) ∧
      ∃ c ∈ st'.ls,
        (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, true) ∈ c ∧
        (∀ l ∈ c, l ∈ kbkfBottom pol hn) ∧
        ∀ j ∈ js, (.f j, false) ∉ c := by
  induction js with
  | nil =>
    have hb_mem := (kbkf_mem_matrix_pos_iff hn).2 (Or.inr (Or.inr (Or.inl ⟨pol, rfl⟩)))
    exact ⟨⟨kbkfBottom pol hn :: st.ls,
        st.hpf.axiom_ hb_mem (kbkf_isTautClause_eq_false_of_noOpp (kbkf_matrix_noOpp hn hb_mem))⟩,
      by simp, fun _ hu => List.mem_cons_of_mem _ hu, kbkfBottom pol hn, List.mem_cons_self,
      by simp [kbkfBottom], fun _ hl => hl, fun _ h => by simp at h⟩
  | cons j rest ih =>
    obtain ⟨st1, hlen1, hsub1, c, hc_mem, hde_mem, hsub_bot, hnot_rest⟩ := ih
    by_cases hf_mem : (.f j, false) ∈ c
    · obtain ⟨u, hu_mem0, hu_unit⟩ := hun j
      have hbot_no := kbkf_matrix_noOpp hn
        ((kbkf_mem_matrix_pos_iff hn).2 (Or.inr (Or.inr (Or.inl ⟨pol, rfl⟩))))
      obtain ⟨st2, hls2, hc'_sub, _⟩ := st1.resolveUnit (hsub1 u hu_mem0) hc_mem (kbkf_isEx_f j)
        hu_unit hf_mem fun l₁ h₁ l₂ h₂ hv => hbot_no l₁ (hsub_bot l₁ h₁) l₂ (hsub_bot l₂ h₂) hv
      refine ⟨st2, by
          simp only [hls2, List.length_cons]
          omega,
        fun u' hu' => hls2 ▸ List.mem_cons_of_mem _ (hsub1 u' hu'),
        u.resolvent c (.f j), hls2 ▸ List.mem_cons_self,
        Clause.mem_resolvent.2 (Or.inr ⟨hde_mem, by simp⟩),
        fun l hl => hsub_bot l (hc'_sub l hl).1, fun j' hj' => ?_⟩
      rcases List.mem_cons.1 hj' with rfl | hjrest
      · exact fun hm => (hc'_sub _ hm).2 rfl
      · exact fun hm => hnot_rest j' hjrest (hc'_sub _ hm).1
    · refine ⟨st1, Nat.le_trans hlen1 (by simp), hsub1, c, hc_mem, hde_mem, hsub_bot,
        fun j' hj' => (List.mem_cons.1 hj').elim (· ▸ hf_mem) (hnot_rest j')⟩

private theorem kbkf_deriveBottomUnit {n : ℕ} (st : KBKFProofState n)
    (hun : ∀ j : Fin n, ∃ u ∈ st.ls, kbkfUnitPos (.f j) u)
    (pol : Bool) (hn : 0 < n) :
    ∃ st' : KBKFProofState n,
      st'.ls.length ≤ st.ls.length + (n + 2) ∧
      (∀ u ∈ st.ls, u ∈ st'.ls) ∧
      ∃ u ∈ st'.ls, kbkfUnitPos (kbkfDE pol ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) u := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  obtain ⟨st1, hlen1, hsub1, c, hc_mem, hde_mem, hsub_bot, hnot_all⟩ :=
    kbkf_stripFUnits st hun (pol := pol) (hn := hn) (List.finRange n)
  rw [List.length_finRange] at hlen1
  have hc_only : ∀ l ∈ c, l = (kbkfDE pol last, true) ∨ l = (.x last, pol) := fun l hl => by
    have hlb := hsub_bot l hl
    simp only [kbkfBottom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hlb
    exact hlb.resolve_right fun ⟨j, _, h⟩ => hnot_all j (List.mem_finRange j) (h ▸ hl)
  obtain ⟨st2, hlen2, hsub2, u, hu_mem, hu_unit⟩ := st1.univRedDE hc_mem hde_mem hc_only
  exact ⟨st2, by omega, fun w hw => hsub2 w (hsub1 w hw), u, hu_mem, hu_unit⟩

private theorem kbkf_deriveStepPair {n : ℕ} (hn : 0 < n) (st : KBKFProofState n)
    {k : ℕ} (hk : k < n - 1)
    {ud1 ue1 : Clause (KBKFVar n)} (hud1_mem : ud1 ∈ st.ls) (hue1_mem : ue1 ∈ st.ls)
    (hud1 : kbkfUnitPos (.d ⟨k + 1, by omega⟩) ud1)
    (hue1 : kbkfUnitPos (.e ⟨k + 1, by omega⟩) ue1)
    (pol : Bool) :
    ∃ st' : KBKFProofState n,
      st'.ls.length = st.ls.length + 4 ∧
      (∀ w ∈ st.ls, w ∈ st'.ls) ∧
      ∃ u ∈ st'.ls, kbkfUnitPos (kbkfDE pol ⟨k, by omega⟩) u := by
  let ik : Fin (n - 1) := ⟨k, hk⟩
  let i0 : Fin n := ⟨k, by omega⟩
  obtain ⟨st1, hlen1, hsub1, t2, ht2_mem, ht2_in, ht2_sub⟩ := st.resolveAxiomDE hn
    ((kbkf_mem_matrix_pos_iff hn).2 (Or.inr (Or.inl ⟨pol, ik, rfl⟩)))
    (by simp [kbkfTrans, ik]) (by simp [kbkfTrans, ik])
    hud1_mem hue1_mem hud1 hue1
  have ht2_only : ∀ l ∈ t2, l = (kbkfDE pol i0, true) ∨ l = (.x i0, pol) := fun l hl => by
    obtain ⟨h0, hnd, hne⟩ := ht2_sub l hl
    simp only [kbkfTrans, List.mem_cons, List.not_mem_nil, or_false] at h0
    exact h0.imp id fun h => h.resolve_right fun h' => h'.elim hnd hne
  obtain ⟨st2, hlen2, hsub2, u, hu_mem, hu_unit⟩ := st1.univRedDE ht2_mem
    (ht2_in _ (by simp [kbkfTrans, i0, ik]) (by simp) (by simp)) ht2_only
  exact ⟨st2, by omega, fun w hw => hsub2 w (hsub1 w hw), u, hu_mem, hu_unit⟩

private theorem kbkf_deriveDescend {n : ℕ} (hn : 0 < n) (st0 : KBKFProofState n)
    {udLast ueLast : Clause (KBKFVar n)} (hud_mem : udLast ∈ st0.ls)
    (hue_mem : ueLast ∈ st0.ls)
    (hud : kbkfUnitPos (.d ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) udLast)
    (hue : kbkfUnitPos (.e ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ueLast) :
    ∀ d : ℕ, d ≤ n - 1 →
      ∃ st : KBKFProofState n,
        st.ls.length = st0.ls.length + 8 * d ∧
        ∃ ud ue : Clause (KBKFVar n), ud ∈ st.ls ∧ ue ∈ st.ls ∧
          kbkfUnitPos (.d ⟨n - 1 - d, by omega⟩) ud ∧
          kbkfUnitPos (.e ⟨n - 1 - d, by omega⟩) ue := by
  intro d hd
  induction d with
  | zero => exact ⟨st0, by simp, udLast, ueLast, hud_mem, hue_mem, hud, hue⟩
  | succ d ih =>
    obtain ⟨st1, hlen1, ud1, ue1, hud1_mem, hue1_mem, hud1, hue1⟩ := ih (Nat.le_of_succ_le hd)
    let k := n - 1 - (d + 1)
    have hk : k < n - 1 := by omega
    have hi1 : (⟨k + 1, by omega⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ :=
      Fin.ext (show k + 1 = n - 1 - d by omega)
    rw [← hi1] at hud1 hue1
    obtain ⟨st2, hlen2, hsub2, ud0, hud0_mem, hud0⟩ :=
      kbkf_deriveStepPair hn st1 hk hud1_mem hue1_mem hud1 hue1 true
    obtain ⟨st3, hlen3, hsub3, ue0, hue0_mem, hue0⟩ :=
      kbkf_deriveStepPair hn st2 hk (hsub2 _ hud1_mem) (hsub2 _ hue1_mem) hud1 hue1 false
    exact ⟨st3, by omega, ud0, ue0, hsub3 _ hud0_mem, hue0_mem,
      by simpa only [kbkfDE, ↓reduceIte] using hud0,
      by simpa only [kbkfDE, Bool.false_eq_true, ↓reduceIte] using hue0⟩

/-- `KBKF_n` has linear-size `QU-Resolution` refutations (`≤ 13 * n`) for all `1 ≤ n`. -/
theorem kbkf_quRes_upperBound (n : ℕ) (hn : 1 ≤ n) :
    (kbkfPCNF n).RefutableInSize true (13 * n) := by
  have hn0 : 0 < n := hn
  obtain ⟨st1, hlen1, hF0⟩ := kbkf_deriveFUnits n hn0 (List.finRange n)
  rw [List.length_finRange] at hlen1
  have hF (j : Fin n) : ∃ u ∈ st1.ls, kbkfUnitPos (.f j) u := hF0 j (List.mem_finRange j)
  obtain ⟨st2, hlen2, hsub2, udLast, hudLast_mem, hudLast⟩ := kbkf_deriveBottomUnit st1 hF true hn0
  obtain ⟨st3, hlen3, hsub3, ueLast, hueLast_mem, hueLast⟩ := kbkf_deriveBottomUnit st2
    (fun j =>
      let ⟨u, hu, hunit⟩ := hF j
      ⟨u, hsub2 u hu, hunit⟩) false hn0
  obtain ⟨st4, hlen4, ud0, ue0, hud0_mem, hue0_mem, hud0, hue0⟩ :=
    kbkf_deriveDescend hn0 st3 (hsub3 _ hudLast_mem) hueLast_mem
      (by simpa only [kbkfDE, ↓reduceIte] using hudLast)
      (by simpa only [kbkfDE, Bool.false_eq_true, ↓reduceIte] using hueLast) (n - 1) le_rfl
  have hzero : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, hn0⟩ :=
    Fin.ext (show n - 1 - (n - 1) = 0 by omega)
  rw [hzero] at hud0 hue0
  obtain ⟨st5, hlen5, _, c, hc_mem, _, hc_sub⟩ := st4.resolveAxiomDE hn0
    ((kbkf_mem_matrix_pos_iff hn0).2 (Or.inl rfl))
    (by simp [kbkfRoot, hn0]) (by simp [kbkfRoot, hn0]) hud0_mem hue0_mem hud0 hue0
  have hc_nil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    obtain ⟨h0, hnd, hne⟩ := hc_sub l hl
    simp only [kbkfRoot, hn0, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at h0
    exact h0.elim hnd hne
  exact ⟨st5.ls, st5.hpf, hc_nil ▸ hc_mem, by omega⟩

/-- Every `KBKF_n` formula evaluates to `false`. -/
theorem kbkfPCNF_eval_false (n : ℕ) : (kbkfPCNF n).toQBF.eval (fun _ => false) = false := by
  by_cases hn : 1 ≤ n
  · obtain ⟨ls, hpf, hnil, _⟩ := kbkf_quRes_upperBound n hn
    exact PCNF.IsProof.soundness (kbkfPCNF_wellFormed n).1 hpf hnil
  · obtain rfl : n = 0 := by omega
    refine PCNF.eval_toQBF_eq_false_of_winningStrategy (kbkfPCNF_wellFormed 0).1
      (fun _ _ => false) fun _ => ?_
    have hmat0 : kbkfMatrix 0 = [[]] := by simp only [kbkfMatrix, Nat.not_lt_zero, ↓reduceDIte]
    simp [kbkfPCNF, hmat0, CNF.eval]

end Cslib.Logic.PL.QBF
