/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.DFA
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Universal-Start DFA Word Separation, Horner Automata, and Lower Bound

Given two distinct equal-length words `x, y : List α` over an alphabet `α`, the *universal-start
separating-word problem* [DemaineEisenstatShallitWilson2011; Tran2023; cf. Robson1989] asks for the
smallest number of states of a deterministic finite automaton (`DFA α σ`) ending in distinct states
on `x` and `y` from *every* start state `q : σ` (`ForallSeparates`). Following [Tran2023], Sections
3.1–3.2, this module formalizes:

* **Existential and universal-start DFA word separation** (`ExistsSeparates`, `ForallSeparates`,
  `forallSepDist`, `maxForallSepDist`; [Tran2023], Definition 2).
* **Binary-word polynomials and Horner automata** (`binaryPoly`, `hornerDFA`, `evalFrom_hornerDFA`,
  `hornerDist`, `hornerSepDist`; [Tran2023], §3.1, Lemma 1, p. 247 and Definition 3):
  `hornerDFA b m` acts on `Fin m` via `(i, a) ↦ (i * b + a) mod m`, evaluating to
  `(i * b ^ n + s(b)) mod m` so that existential and universal-start separation coincide on
  equal-length words (`hornerDFA_forallSeparates_iff_existsSeparates`).
* **Linear upper bound and Horner characterization** (`horner_separation_tfae`,
  `hornerDist_le_two_mul`, `hornerSepDist_le_two_mul`; [Tran2023], §3.1, Lemma 2, p. 248): two
  equal-length binary words are distinct iff they are existentially (equivalently, universally)
  separated by some `hornerDFA b m` with `0 ≤ b < m ≤ 2 * n`.
* **Alphabet-size independence** (`maxForallSepDist_le_hornerSepDist`, `maxForallSepDist_eq_bool`;
  [Tran2023], Introduction, p. 243; cf. precedent [DemaineEisenstatShallitWilson2011], §2,
  Proposition 2 for acceptance from a designated start state): under universal-start end-state
  separation, for every nontrivial alphabet `α` (finite or infinite),
  `maxForallSepDist α n = maxForallSepDist Bool n ≤ hornerSepDist n`.
* **Information-theoretic counting lower bound** (`hornerSepDist_lower_bound`,
  `hornerSepDist_isBigOmega`; [Tran2023], §3.2, Theorem 1, p. 249):
  `hornerSepDist n ∈ Ω(√(n / log₂ n))` as `n → ∞` (with explicit constant `√(4 ln 2 / 27)` against
  `√(n / ln n)` for all `n ≥ 2`).

## Main definitions

* `Cslib.Automata.ExistsSeparates`, `Cslib.Automata.ForallSeparates`,
  `Cslib.Automata.forallSepDist`, `Cslib.Automata.maxForallSepDist`: existential and universal-start
  DFA separation predicates and extremal universal-start state counts ([Tran2023], Definition 2).
* `Cslib.Automata.binaryPoly`: integer polynomial `∑_{j < n} s_j X^(n - 1 - j) ∈ ℤ[X]` of a binary
  word `s : List Bool`.
* `Cslib.Automata.hornerDFA`, `Cslib.Automata.hornerDist`, `Cslib.Automata.hornerSepDist`: Horner
  automaton on `Fin m`, pairwise Horner distance, and worst-case length-`n` Horner separation
  distance ([Tran2023], Section 3.1, Definition 3).

## Main results

* `Cslib.Automata.evalFrom_hornerDFA`: Horner evaluation identity ([Tran2023], §3.1, Lemma 1,
  p. 247).
* `Cslib.Automata.horner_separation_tfae`: equivalence of distinctness, existential Horner
  separation, and universal-start Horner separation with `m ≤ 2 * n` ([Tran2023], §3.1, Lemma 2,
  p. 248).
* `Cslib.Automata.hornerDist_le_two_mul`, `Cslib.Automata.hornerSepDist_le_two_mul`: linear `2 * n`
  upper bound on Horner separation distance ([Tran2023], §3.1, Lemma 2, p. 248).
* `Cslib.Automata.maxForallSepDist_le_hornerSepDist`, `Cslib.Automata.maxForallSepDist_eq_bool`:
  reduction to `hornerSepDist` and alphabet-size independence for universal-start end-state
  separation over arbitrary nontrivial alphabets ([Tran2023], p. 243; cf. precedent
  [DemaineEisenstatShallitWilson2011], §2, Proposition 2 for designated-start acceptance).
* `Cslib.Automata.hornerSepDist_lower_bound`, `Cslib.Automata.hornerSepDist_isBigOmega`: counting
  lower bound `hornerSepDist n ∈ Ω(√(n / log₂ n))` ([Tran2023], §3.2, Theorem 1, p. 249).

## References

* [E. D. Demaine, S. Eisenstat, J. Shallit, D. A. Wilson, *Remarks on Separating
  Words*][DemaineEisenstatShallitWilson2011], §2, Proposition 2.
* [J. M. Robson, *Separating strings with small automata*][Robson1989].
* [N. Q. Tran, *Separating Words from Every Start State with Horner Automata*][Tran2023],
  Introduction (p. 243), §3.1 (Definitions 2–3, Lemmas 1–2, pp. 247–248), and §3.2 (Theorem 1,
  p. 249).
-/

public section

open Asymptotics Filter Polynomial

namespace Cslib.Automata

section Separation

/-- A DFA `M` existentially separates words `x` and `y` if `M.evalFrom q x ≠ M.evalFrom q y` for
some state `q`. -/
@[expose] def ExistsSeparates {α : Type*} {σ : Type*} (M : DFA α σ) (x y : List α) : Prop :=
  ∃ q : σ, M.evalFrom q x ≠ M.evalFrom q y

/-- A DFA `M` universally separates words `x` and `y` if `M.evalFrom q x ≠ M.evalFrom q y` for
every state `q` ([Tran2023], Definition 2). -/
@[expose] def ForallSeparates {α : Type*} {σ : Type*} (M : DFA α σ) (x y : List α) : Prop :=
  ∀ q : σ, M.evalFrom q x ≠ M.evalFrom q y

theorem ForallSeparates.existsSeparates {α : Type*} {σ : Type*} {M : DFA α σ} {x y : List α}
    (h : ForallSeparates M x y) : ExistsSeparates M x y :=
  ⟨M.start, h M.start⟩

theorem ExistsSeparates.ne {α : Type*} {σ : Type*} {M : DFA α σ} {x y : List α}
    (h : ExistsSeparates M x y) : x ≠ y :=
  h.elim fun _ hq hxy ↦ hq (hxy ▸ rfl)

theorem ForallSeparates.ne {α : Type*} {σ : Type*} {M : DFA α σ} {x y : List α}
    (h : ForallSeparates M x y) : x ≠ y :=
  h.existsSeparates.ne

theorem forallSeparates_comap_iff {α α' : Type*} {σ : Type*} (f : α' → α) (M : DFA α σ)
    (x y : List α') :
    ForallSeparates (M.comap f) x y ↔ ForallSeparates M (x.map f) (y.map f) := by
  simp only [ForallSeparates, DFA.evalFrom_comap]

private theorem two_le_card_of_existsSeparates {α : Type*} {σ : Type*} [Fintype σ] {M : DFA α σ}
    {x y : List α} (h : ExistsSeparates M x y) : 2 ≤ Fintype.card σ :=
  h.elim fun _ hq ↦ Fintype.one_lt_card_iff.mpr ⟨_, _, hq⟩

/-- Minimum number of states of a DFA that universally separates `x` and `y` (`⊤` when `x = y`,
where no DFA separates them). -/
noncomputable def forallSepDist {α : Type*} (x y : List α) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
    (Fintype.card σ : ℕ∞) = m ∧ ForallSeparates M x y}

/-- Maximum universal-start separation distance over all distinct length-`n` words over `α`. -/
noncomputable def maxForallSepDist (α : Type*) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ x y : List α,
    x.length = n ∧ y.length = n ∧ x ≠ y ∧ forallSepDist x y = (m : ℕ∞)}

@[simp]
theorem forallSepDist_self {α : Type*} (x : List α) : forallSepDist x x = ⊤ :=
  sInf_eq_top.mpr fun _ ⟨_, _, _, _, h⟩ ↦ absurd rfl h.ne

theorem forallSepDist_le_of_forallSeparates {α : Type*} {σ : Type*} [Fintype σ] {M : DFA α σ}
    {x y : List α} (h : ForallSeparates M x y) : forallSepDist x y ≤ Fintype.card σ :=
  sInf_le ⟨Fin (Fintype.card σ), inferInstance, DFA.reindex (Fintype.equivFin σ) M, by simp,
    fun _ heq ↦ h _ ((Fintype.equivFin σ).injective (by simpa [DFA.evalFrom_reindex] using heq))⟩

theorem maxForallSepDist_le {α : Type*} {n k : ℕ}
    (hk : ∀ x y : List α, x.length = n → y.length = n → x ≠ y → forallSepDist x y ≤ k) :
    maxForallSepDist α n ≤ k :=
  csSup_le' fun _ ⟨_, _, hx, hy, hxy, hm⟩ ↦ ENat.natCast_le_natCast.mp (hm ▸ hk _ _ hx hy hxy)

@[simp]
theorem maxForallSepDist_zero (α : Type*) : maxForallSepDist α 0 = 0 := by
  simp [maxForallSepDist]

end Separation

section BinaryPolynomials

/-- Integer polynomial $\sum_{j=0}^{n-1} s_j X^{n-1-j} \in \mathbb{Z}[X]$ associated to a binary
word `s : List Bool`. -/
noncomputable def binaryPoly (s : List Bool) : ℤ[X] :=
  s.foldl (fun p b ↦ p * X + if b then 1 else 0) 0

@[simp]
theorem binaryPoly_nil : binaryPoly [] = 0 := by
  simp [binaryPoly]

@[simp]
theorem binaryPoly_append_singleton (s : List Bool) (a : Bool) :
    binaryPoly (s ++ [a]) = binaryPoly s * X + if a then 1 else 0 := by
  simp [binaryPoly, List.foldl_append]

@[simp]
theorem binaryPoly_singleton (a : Bool) :
    binaryPoly [a] = if a then 1 else 0 := by
  simpa using binaryPoly_append_singleton [] a

theorem binaryPoly_eq_sum (s : List Bool) :
    binaryPoly s =
      ∑ j : Fin s.length, (if s[j] then (1 : ℤ[X]) else 0) * X ^ (s.length - 1 - j.val) := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s a ih =>
    rw [binaryPoly_append_singleton, ih, Finset.sum_mul,
      ← (finCongr (by simp : s.length + 1 = (s ++ [a]).length)).sum_comp, Fin.sum_univ_castSucc]
    simp [List.getElem_append_left, ← pow_succ,
      show ∀ j : Fin s.length, s.length - 1 - j.val + 1 = s.length - j.val by grind]

theorem binaryPoly_coeff_of_lt (s : List Bool) {k : ℕ} (hk : k < s.length) :
    (binaryPoly s).coeff k = if s[s.length - 1 - k] then 1 else 0 := by
  induction s using List.reverseRecOn generalizing k with
  | nil => simp at hk
  | append_singleton s a ih =>
    cases k with
    | zero => cases a <;> simp
    | succ k =>
      cases a <;> simp [ih (by grind : k < s.length), coeff_one,
        List.getElem_append_left (by grind : s.length - (k + 1) < s.length), Nat.sub_sub, add_comm]

theorem binaryPoly_coeff_of_le (s : List Bool) {k : ℕ} (hk : s.length ≤ k) :
    (binaryPoly s).coeff k = 0 := by
  induction s using List.reverseRecOn generalizing k with
  | nil => simp
  | append_singleton s a ih =>
    cases k with
    | zero => simp at hk
    | succ k => cases a <;> simp [ih (by grind : s.length ≤ k), coeff_one]

theorem natDegree_binaryPoly_le (s : List Bool) :
    (binaryPoly s).natDegree ≤ s.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ binaryPoly_coeff_of_le s (by omega)

theorem binaryPoly_coeff_mem (s : List Bool) (k : ℕ) :
    (binaryPoly s).coeff k = 0 ∨ (binaryPoly s).coeff k = 1 := by
  by_cases hk : k < s.length
  · rw [binaryPoly_coeff_of_lt s hk]
    split_ifs <;> simp
  · exact Or.inl (binaryPoly_coeff_of_le s (le_of_not_gt hk))

theorem abs_coeff_sub_binaryPoly_le_one (s t : List Bool) (k : ℕ) :
    |(binaryPoly s - binaryPoly t).coeff k| ≤ 1 := by
  rw [coeff_sub]
  rcases binaryPoly_coeff_mem s k with hs | hs <;>
    rcases binaryPoly_coeff_mem t k with ht | ht <;> simp [hs, ht]

theorem binaryPoly_injective_of_length_eq {s t : List Bool} (hlen : s.length = t.length)
    (hpoly : binaryPoly s = binaryPoly t) : s = t := by
  refine List.ext_getElem hlen fun i hi1 _ ↦ ?_
  have hcoeff := congrArg (·.coeff (s.length - 1 - i)) hpoly
  rw [binaryPoly_coeff_of_lt s (by omega), binaryPoly_coeff_of_lt t (by omega)] at hcoeff
  cases hs : s[i] <;> cases ht : t[i] <;> grind

private theorem binaryPoly_eval_two_bounds (s : List Bool) :
    0 ≤ (binaryPoly s).eval 2 ∧ (binaryPoly s).eval 2 < (2 : ℤ) ^ s.length := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s a ih =>
    simp only [binaryPoly_append_singleton, eval_add, eval_mul, eval_X, apply_ite (eval (2 : ℤ)),
      eval_one, eval_zero, List.length_append, List.length_singleton, pow_succ]
    cases a <;> grind

end BinaryPolynomials

section HornerAutomata

/-- The Horner automaton $H_{b, m}$ on `m` states `Fin m` (`0 < m`) over `Bool`, with transition
function $\delta(i, a) = (ib + a) \bmod m$ ([Tran2023], Section 3.1). -/
@[expose] def hornerDFA (b m : ℕ) (hm : 0 < m) : DFA Bool (Fin m) where
  step i a := ⟨(i.val * b + a.toNat) % m, Nat.mod_lt _ hm⟩
  start := ⟨0, hm⟩
  accept := {⟨0, hm⟩}

@[simp]
theorem hornerDFA_step (b m : ℕ) (hm : 0 < m) (i : Fin m) (a : Bool) :
    ((hornerDFA b m hm).step i a).val = (i.val * b + a.toNat) % m :=
  rfl

/-- Starting from state `i : Fin m`, the Horner automaton `hornerDFA b m hm` ends in state
$(ib^n + s(b)) \bmod m$ after reading a binary word `s` of length `n` ([Tran2023], §3.1, Lemma 1,
p. 247). -/
theorem evalFrom_hornerDFA (b m : ℕ) (hm : 0 < m) (i : Fin m) (s : List Bool) :
    (((hornerDFA b m hm).evalFrom i s).val : ℤ) =
      ((i.val : ℤ) * (b : ℤ) ^ s.length + (binaryPoly s).eval (b : ℤ)) % (m : ℤ) := by
  induction s using List.reverseRecOn with
  | nil => simpa using (Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)).symm
  | append_singleton s a ih =>
    rw [DFA.evalFrom_append_singleton, hornerDFA_step, Int.natCast_emod, Nat.cast_add,
      Nat.cast_mul, ih, Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    congr 1
    cases a <;>
      simp only [List.length_append, List.length_singleton, binaryPoly_append_singleton, eval_add,
        eval_mul, eval_X, ↓reduceIte, Bool.false_eq_true, eval_one, eval_zero, Bool.toNat_true,
        Bool.toNat_false, Nat.cast_one, Nat.cast_zero, pow_succ] <;> ring

theorem hornerDFA_evalFrom_eq_iff (b m : ℕ) (hm : 0 < m) (i : Fin m) {s t : List Bool}
    (hlen : s.length = t.length) :
    (hornerDFA b m hm).evalFrom i s = (hornerDFA b m hm).evalFrom i t ↔
      (binaryPoly s).eval (b : ℤ) ≡ (binaryPoly t).eval (b : ℤ) [ZMOD m] := by
  rw [← Fin.val_inj, ← Nat.cast_inj (R := ℤ), evalFrom_hornerDFA, evalFrom_hornerDFA, hlen]
  exact ⟨Int.ModEq.add_left_cancel' _, Int.ModEq.add_left _⟩

theorem hornerDFA_existsSeparates_iff (b m : ℕ) (hm : 0 < m) {s t : List Bool}
    (hlen : s.length = t.length) :
    ExistsSeparates (hornerDFA b m hm) s t ↔
      ¬ ((binaryPoly s).eval (b : ℤ) ≡ (binaryPoly t).eval (b : ℤ) [ZMOD m]) :=
  ⟨fun ⟨i, hi⟩ ↦ (hornerDFA_evalFrom_eq_iff b m hm i hlen).not.mp hi,
   fun h ↦ ⟨⟨0, hm⟩, (hornerDFA_evalFrom_eq_iff b m hm ⟨0, hm⟩ hlen).not.mpr h⟩⟩

theorem hornerDFA_forallSeparates_iff_existsSeparates (b m : ℕ) (hm : 0 < m) {s t : List Bool}
    (hlen : s.length = t.length) :
    ForallSeparates (hornerDFA b m hm) s t ↔ ExistsSeparates (hornerDFA b m hm) s t :=
  ⟨ForallSeparates.existsSeparates,
   fun h i ↦ (hornerDFA_evalFrom_eq_iff b m hm i hlen).not.mpr
     ((hornerDFA_existsSeparates_iff b m hm hlen).mp h)⟩

/-- Minimum number of states `m` of a Horner automaton $H_{b, m}$ (`0 ≤ b < m`) separating binary
words `s` and `t` ([Tran2023], Definition 3; `⊤` when `s = t`, where no Horner automaton separates
them). -/
noncomputable def hornerDist (s t : List Bool) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ (n : ℕ) (hm : 0 < n) (b : ℕ),
    (n : ℕ∞) = m ∧ b < n ∧ ExistsSeparates (hornerDFA b n hm) s t}

/-- Maximum Horner separation distance $D_H(n)$ over distinct binary words of length `n`
([Tran2023], Definition 3). -/
noncomputable def hornerSepDist (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ s t : List Bool,
    s.length = n ∧ t.length = n ∧ s ≠ t ∧ hornerDist s t = (m : ℕ∞)}

@[simp]
theorem hornerDist_self (s : List Bool) : hornerDist s s = ⊤ :=
  sInf_eq_top.mpr fun _ ⟨_, _, _, _, _, h⟩ ↦ absurd rfl h.ne

theorem hornerDist_le_of_existsSeparates {b m : ℕ} (hm : 0 < m) (hbm : b < m) {s t : List Bool}
    (h : ExistsSeparates (hornerDFA b m hm) s t) : hornerDist s t ≤ m :=
  sInf_le ⟨m, hm, b, rfl, hbm, h⟩

theorem hornerSepDist_le {n k : ℕ}
    (hk : ∀ s t : List Bool, s.length = n → t.length = n → s ≠ t → hornerDist s t ≤ k) :
    hornerSepDist n ≤ k :=
  csSup_le' fun _ ⟨_, _, hs, ht, hst, hm⟩ ↦ ENat.natCast_le_natCast.mp (hm ▸ hk _ _ hs ht hst)

@[simp]
theorem hornerSepDist_zero : hornerSepDist 0 = 0 := by
  simp [hornerSepDist]

end HornerAutomata

section LinearUpperBound

private theorem exists_hornerDFA_existsSeparates_of_ne_aux {s t : List Bool}
    (hlen : s.length = t.length) (hne : s ≠ t) :
    ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
      b < m ∧ m ≤ 2 * s.length ∧ ExistsSeparates (hornerDFA b m hm) s t := by
  have hn : s.length ≠ 0 := fun h ↦
    hne (by simp [List.eq_nil_of_length_eq_zero h, List.eq_nil_of_length_eq_zero (hlen ▸ h)])
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul s.length hn
  let _ : Fact p.Prime := ⟨hp⟩
  set P : ℤ[X] := binaryPoly s - binaryPoly t
  have hP_ne : P ≠ 0 := fun h0 ↦ hne (binaryPoly_injective_of_length_eq hlen (sub_eq_zero.mp h0))
  have hP_deg : P.natDegree ≤ s.length - 1 :=
    (natDegree_sub_le _ _).trans
      (max_le (natDegree_binaryPoly_le s) (hlen ▸ natDegree_binaryPoly_le t))
  set Pbar : (ZMod p)[X] := P.map (Int.castRingHom (ZMod p))
  have hPbar_ne : Pbar ≠ 0 := fun h0 ↦ by
    have : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
    have : -1 ≤ P.coeff P.natDegree ∧ P.coeff P.natDegree ≤ 1 :=
      abs_le.mp (abs_coeff_sub_binaryPoly_le_one s t P.natDegree)
    rcases (show P.coeff P.natDegree = 1 ∨ P.coeff P.natDegree = -1 by omega) with h | h <;>
      simpa [Pbar, h] using congrArg (·.coeff P.natDegree) h0
  obtain ⟨x, -, hx⟩ := Polynomial.exists_mem_eval_ne_zero_of_natDegree_lt (s := Finset.univ)
    hPbar_ne (lt_of_le_of_lt (natDegree_map_le.trans hP_deg) (by simpa using by omega))
  refine ⟨p, hp.pos, x.val, ZMod.val_lt x, hp2n,
    (hornerDFA_existsSeparates_iff x.val p hp.pos hlen).mpr fun hmod ↦ hx ?_⟩
  rw [← show Int.castRingHom (ZMod p) (x.val : ℤ) = x by simp, Polynomial.eval_map_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    (by simpa [P, eval_sub] using Int.modEq_iff_dvd.mp hmod.symm)

/-- Characterization of distinct equal-length binary words via Horner automaton separation of
size at most `2n` ([Tran2023], §3.1, Lemma 2, p. 248). -/
theorem horner_separation_tfae {s t : List Bool} (hlen : s.length = t.length) :
    List.TFAE [
      s ≠ t,
      ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
        b < m ∧ m ≤ 2 * s.length ∧ ExistsSeparates (hornerDFA b m hm) s t,
      ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
        b < m ∧ m ≤ 2 * s.length ∧ ForallSeparates (hornerDFA b m hm) s t
    ] := by
  tfae_have 1 → 2 := exists_hornerDFA_existsSeparates_of_ne_aux hlen
  tfae_have 2 → 3 := fun ⟨m, hm, b, hbm, hm2n, hsep⟩ ↦
    ⟨m, hm, b, hbm, hm2n, (hornerDFA_forallSeparates_iff_existsSeparates b m hm hlen).mpr hsep⟩
  tfae_have 3 → 1 := fun ⟨_, _, _, _, _, hsep⟩ ↦ hsep.ne
  tfae_finish

theorem hornerDist_spec {s t : List Bool} (hne : s ≠ t) :
    ∃ (m : ℕ) (hm : 0 < m) (b : ℕ),
      hornerDist s t = m ∧ b < m ∧ ExistsSeparates (hornerDFA b m hm) s t := by
  have hne_set : {m : ℕ∞ | ∃ (n : ℕ) (hm : 0 < n) (b : ℕ),
      (n : ℕ∞) = m ∧ b < n ∧ ExistsSeparates (hornerDFA b n hm) s t}.Nonempty := by
    by_cases hlen : s.length = t.length
    · obtain ⟨m, hm, b, hbm, _, hsep⟩ := exists_hornerDFA_existsSeparates_of_ne_aux hlen hne
      exact ⟨m, m, hm, b, rfl, hbm, hsep⟩
    · let k := max s.length t.length + 1
      have hm4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k)
      refine ⟨(2 ^ k : ℕ), 2 ^ k, Nat.two_pow_pos k, 2, rfl, by omega, ⟨1, by omega⟩, fun heq ↦ ?_⟩
      have hpow {a b : ℕ} (h : a < b) : 2 * (2 : ℤ) ^ a ≤ (2 : ℤ) ^ b := by
        exact_mod_cast (pow_succ' 2 a ▸ Nat.pow_le_pow_right (by decide) h)
      have hmod (w : List Bool) (hw : w.length < k) :
          ((1 : ℤ) * 2 ^ w.length + (binaryPoly w).eval 2) % ((2 : ℤ) ^ k) =
            2 ^ w.length + (binaryPoly w).eval 2 := by
        obtain ⟨h0, h1⟩ := binaryPoly_eval_two_bounds w
        rw [one_mul, Int.emod_eq_of_lt (by positivity) (by linarith [hpow hw])]
      have hval := congrArg (fun x : Fin (2 ^ k) ↦ (x.val : ℤ)) heq
      simp only [evalFrom_hornerDFA, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow,
        hmod s (by omega), hmod t (by omega)] at hval
      rcases lt_or_gt_of_ne hlen with h | h <;>
        linarith [(binaryPoly_eval_two_bounds s).1, (binaryPoly_eval_two_bounds s).2,
          (binaryPoly_eval_two_bounds t).1, (binaryPoly_eval_two_bounds t).2, hpow h]
  obtain ⟨m, hm, b, hEq, hbm, hsep⟩ := csInf_mem hne_set
  exact ⟨m, hm, b, hEq.symm, hbm, hsep⟩

theorem hornerDist_eq_top_iff {s t : List Bool} : hornerDist s t = ⊤ ↔ s = t :=
  ⟨fun h ↦ by_contra fun hne ↦ let ⟨m, _, _, hm, _, _⟩ := hornerDist_spec hne
    ENat.natCast_ne_top m (hm.symm.trans h), fun h ↦ h ▸ hornerDist_self s⟩

theorem hornerDist_le_two_mul {s t : List Bool} (hlen : s.length = t.length) (hne : s ≠ t) :
    hornerDist s t ≤ (2 * s.length : ℕ) := by
  obtain ⟨m, hm, b, hbm, hm2n, hsep⟩ := exists_hornerDFA_existsSeparates_of_ne_aux hlen hne
  exact (hornerDist_le_of_existsSeparates hm hbm hsep).trans (ENat.natCast_le_natCast.mpr hm2n)

theorem two_le_hornerDist {s t : List Bool} : (2 : ℕ∞) ≤ hornerDist s t :=
  le_sInf fun _ ⟨_, _, _, hEq, _, hsep⟩ ↦ hEq ▸ ENat.natCast_le_natCast.mpr
    ((two_le_card_of_existsSeparates hsep).trans_eq (Fintype.card_fin _))

theorem eval_modEq_of_lt_hornerDist {s t : List Bool}
    {b m : ℕ} (hm : 0 < m) (hbm : b < m) (hlt : (m : ℕ∞) < hornerDist s t) :
    (binaryPoly s).eval (b : ℤ) ≡ (binaryPoly t).eval (b : ℤ) [ZMOD m] := by
  by_contra hne
  refine not_le_of_gt hlt (hornerDist_le_of_existsSeparates hm hbm ⟨⟨0, hm⟩, fun heq ↦ hne ?_⟩)
  simpa [Int.ModEq, evalFrom_hornerDFA] using congrArg (fun x : Fin m ↦ (x.val : ℤ)) heq

theorem forallSepDist_le_hornerDist {s t : List Bool} (hlen : s.length = t.length) :
    forallSepDist s t ≤ hornerDist s t := by
  by_cases hne : s = t
  · simp [hne]
  · obtain ⟨m, hm, b, hd, _, hsep⟩ := hornerDist_spec hne
    rw [hd]
    exact (forallSepDist_le_of_forallSeparates
      ((hornerDFA_forallSeparates_iff_existsSeparates b m hm hlen).mpr hsep)).trans_eq (by simp)

theorem hornerDist_le_hornerSepDist {s t : List Bool} (hlen : s.length = t.length) (hne : s ≠ t) :
    hornerDist s t ≤ hornerSepDist s.length := by
  obtain ⟨m, _, _, hm, _, _⟩ := hornerDist_spec hne
  rw [hm]
  refine ENat.natCast_le_natCast.mpr (le_csSup ⟨2 * s.length, ?_⟩ ⟨s, t, rfl, hlen.symm, hne, hm⟩)
  rintro _ ⟨a, b, ha, hb, hab, hk⟩
  exact ENat.natCast_le_natCast.mp (hk ▸ ha ▸ hornerDist_le_two_mul (ha.trans hb.symm) hab)

theorem hornerSepDist_le_two_mul (n : ℕ) : hornerSepDist n ≤ 2 * n :=
  hornerSepDist_le fun _ _ hs ht hne ↦ hs ▸ hornerDist_le_two_mul (hs.trans ht.symm) hne

theorem two_le_hornerSepDist {n : ℕ} (hn : 1 ≤ n) : 2 ≤ hornerSepDist n :=
  ENat.natCast_le_natCast.mp <| two_le_hornerDist.trans <| by
    simpa using hornerDist_le_hornerSepDist
      (by simp : (List.replicate n false).length = (List.replicate n true).length)
      (by cases n with | zero => omega | succ _ => simp)

end LinearUpperBound

section AlphabetIndependence

private lemma exists_bool_proj_ne {α : Type*} {x y : List α}
    (hlen : x.length = y.length) (hne : x ≠ y) :
    ∃ f : α → Bool, x.map f ≠ y.map f := by
  classical
  have ⟨i, hi, hxy⟩ : ∃ i, ∃ hi : i < x.length, x[i] ≠ y[i]'(hlen ▸ hi) := by
    by_contra h
    exact hne (List.ext_getElem hlen fun i hi _ ↦ by_contra fun hne' ↦ h ⟨i, hi, hne'⟩)
  refine ⟨fun a ↦ decide (a = x[i]), fun heq ↦ ?_⟩
  have hget := congrArg (·[i]?) heq
  simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi), Ne.symm hxy] at hget

theorem forallSepDist_spec {α : Type*} {x y : List α} (hne : x ≠ y) :
    ∃ (m : ℕ) (M : DFA α (Fin m)), forallSepDist x y = m ∧ ForallSeparates M x y := by
  have hne_set : {m : ℕ∞ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
      (Fintype.card σ : ℕ∞) = m ∧ ForallSeparates M x y}.Nonempty := by
    by_cases hlen : x.length = y.length
    · obtain ⟨f, hmap_ne⟩ := exists_bool_proj_ne hlen hne
      obtain ⟨m, hm, b, _, _, hsep⟩ :=
        ((horner_separation_tfae (s := x.map f) (t := y.map f) (by simp [hlen])).out 1 3).mp hmap_ne
      exact ⟨m, Fin m, inferInstance, (hornerDFA b m hm).comap f, by simp,
        (forallSeparates_comap_iff f _ x y).mpr hsep⟩
    · let n := max x.length y.length
      let M : DFA α (ZMod (n + 1)) := ⟨fun q _ ↦ q + 1, 0, ∅⟩
      have heval (w : List α) (q : ZMod (n + 1)) : M.evalFrom q w = q + w.length := by
        induction w generalizing q with
        | nil => simp
        | cons _ w ih => simpa [M, add_assoc, add_comm (1 : ZMod (n + 1))] using ih (q + 1)
      refine ⟨(n + 1 : ℕ), ZMod (n + 1), inferInstance, M, by simp, fun q heq ↦ hlen ?_⟩
      have hval := congrArg ZMod.val (add_left_cancel (a := q) (heval x q ▸ heval y q ▸ heq))
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  obtain ⟨σ, _, M, hcard, hM⟩ := csInf_mem hne_set
  exact ⟨Fintype.card σ, DFA.reindex (Fintype.equivFin σ) M, hcard.symm, fun _ heq ↦
    hM _ ((Fintype.equivFin σ).injective (by simpa [DFA.evalFrom_reindex] using heq))⟩

theorem forallSepDist_eq_top_iff {α : Type*} {x y : List α} : forallSepDist x y = ⊤ ↔ x = y :=
  ⟨fun h ↦ by_contra fun hne ↦ let ⟨m, _, hm, _⟩ := forallSepDist_spec hne
    ENat.natCast_ne_top m (hm.symm.trans h), fun h ↦ h ▸ forallSepDist_self x⟩

private theorem forallSepDist_map_le {α β : Type*} (f : α → β) {x y : List α}
    (hne : x.map f ≠ y.map f) :
    forallSepDist x y ≤ forallSepDist (x.map f) (y.map f) := by
  obtain ⟨m, M, hm, hM⟩ := forallSepDist_spec hne
  exact hm ▸ (forallSepDist_le_of_forallSeparates
    ((forallSeparates_comap_iff f M x y).mpr hM)).trans_eq (by simp)

theorem two_le_forallSepDist {α : Type*} {x y : List α} : (2 : ℕ∞) ≤ forallSepDist x y :=
  le_sInf fun _ ⟨_, _, _, hEq, hM⟩ ↦
    hEq ▸ ENat.natCast_le_natCast.mpr (two_le_card_of_existsSeparates hM.existsSeparates)

theorem forallSepDist_le_hornerSepDist {α : Type*} {x y : List α}
    (hlen : x.length = y.length) (hne : x ≠ y) :
    forallSepDist x y ≤ hornerSepDist x.length := by
  obtain ⟨f, hmap_ne⟩ := exists_bool_proj_ne hlen hne
  have hlen' : (x.map f).length = (y.map f).length := by simp [hlen]
  exact (forallSepDist_map_le f hmap_ne).trans <|
    (forallSepDist_le_hornerDist hlen').trans
      (by simpa using hornerDist_le_hornerSepDist hlen' hmap_ne)

theorem maxForallSepDist_le_hornerSepDist (α : Type*) (n : ℕ) :
    maxForallSepDist α n ≤ hornerSepDist n :=
  maxForallSepDist_le fun _ _ hx hy hne ↦
    hx ▸ forallSepDist_le_hornerSepDist (hx.trans hy.symm) hne

theorem forallSepDist_le_maxForallSepDist {α : Type*} {x y : List α}
    (hlen : x.length = y.length) (hne : x ≠ y) :
    forallSepDist x y ≤ maxForallSepDist α x.length := by
  obtain ⟨m, _, hm, _⟩ := forallSepDist_spec hne
  rw [hm]
  refine ENat.natCast_le_natCast.mpr (le_csSup ⟨2 * x.length, ?_⟩ ⟨x, y, rfl, hlen.symm, hne, hm⟩)
  rintro _ ⟨a, b, ha, hb, hab, hk⟩
  exact ENat.natCast_le_natCast.mp <| hk ▸
    (forallSepDist_le_hornerSepDist (ha.trans hb.symm) hab).trans
      (ENat.natCast_le_natCast.mpr (ha ▸ hornerSepDist_le_two_mul x.length))

/-- Independence of alphabet size under universal-start end-state separation ([Tran2023],
Introduction, p. 243): for any nontrivial alphabet `α` (finite or infinite),
`maxForallSepDist α n = maxForallSepDist Bool n`.

This formalizes universal-start end-state inequality from every common start state and generalizes
the alphabet parameter to arbitrary `[Nontrivial α]`, as distinct from the designated-start
acceptance precedent in [DemaineEisenstatShallitWilson2011], §2, Proposition 2. -/
theorem maxForallSepDist_eq_bool (α : Type*) [Nontrivial α] (n : ℕ) :
    maxForallSepDist α n = maxForallSepDist Bool n := by
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne α
  refine le_antisymm (maxForallSepDist_le fun x y hx hy hxy ↦ ?_)
    (maxForallSepDist_le fun s t hs ht hst ↦ ?_)
  · obtain ⟨f, hmap_ne⟩ := exists_bool_proj_ne (hx.trans hy.symm) hxy
    exact (forallSepDist_map_le f hmap_ne).trans
      (by simpa [hx] using forallSepDist_le_maxForallSepDist (by simp [hx, hy]) hmap_ne)
  · let g : Bool → α := fun b ↦ if b then a₁ else a₀
    have hmap_ne : s.map g ≠ t.map g := fun heq ↦ hst (List.map_injective_iff.mpr
      (fun b₁ b₂ hb ↦ by cases b₁ <;> cases b₂ <;> simp_all [g, ha.symm]) heq)
    exact (forallSepDist_map_le g hmap_ne).trans
      (by simpa [hs] using forallSepDist_le_maxForallSepDist (by simp [hs, ht]) hmap_ne)

end AlphabetIndependence

section LowerBound

/-- Residue-table counting inequality for `hornerSepDist` ([Tran2023], Section 3.2): since every
pair of distinct length-`n` binary words is distinguished by `(b, m)` with
`0 ≤ b < m ≤ hornerSepDist n`, `2 ^ n ≤ (hornerSepDist n + 1) ^ (hornerSepDist n + 1) ^ 2`. -/
private theorem two_pow_le_hornerSepDist_succ_pow (n : ℕ) :
    2 ^ n ≤ (hornerSepDist n + 1) ^ ((hornerSepDist n + 1) * (hornerSepDist n + 1)) := by
  set M := hornerSepDist n
  let sig : (Fin n → Bool) → (Fin (M + 1) → Fin (M + 1) → Fin (M + 1)) := fun f m b ↦
    if hm : 0 < m.val then
      ⟨(((binaryPoly (List.ofFn f)).eval (b.val : ℤ)) % (m.val : ℤ)).toNat, by
        have := Int.emod_lt_of_pos ((binaryPoly (List.ofFn f)).eval (b.val : ℤ))
          (by omega : (0 : ℤ) < m.val)
        omega⟩
    else ⟨0, Nat.succ_pos M⟩
  have hsig_inj : Function.Injective sig := fun f g hfg ↦ by_contra fun hne ↦ by
    obtain ⟨d, hm, b, hd_eq, hbm, hsep⟩ := hornerDist_spec (List.ofFn_injective.ne hne)
    have hdM : d ≤ M := ENat.natCast_le_natCast.mp
      (by simpa [M, hd_eq] using hornerDist_le_hornerSepDist (by simp) (List.ofFn_injective.ne hne))
    have hpt := congrArg (fun k ↦ ((k ⟨d, by omega⟩ ⟨b, by omega⟩).val : ℤ)) hfg
    simp only [sig, hm, ↓reduceDIte,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hm.ne'))] at hpt
    exact (hornerDFA_existsSeparates_iff b d hm (by simp)).mp hsep hpt
  simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.pow_mul] using
    Fintype.card_le_of_injective sig hsig_inj

/-- Quantitative lower bound `hornerSepDist n ≥ c * √(n / ln n)` for `2 ≤ n` (with explicit constant
`c = √(4 ln 2 / 27)`; [Tran2023], §3.2, Theorem 1, p. 249). -/
theorem hornerSepDist_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (hornerSepDist n : ℝ) := by
  refine ⟨Real.sqrt (4 * Real.log 2 / 27),
    Real.sqrt_pos.mpr (by positivity [Real.log_pos one_lt_two]), fun n hn ↦ ?_⟩
  set M := hornerSepDist n
  have hM2 : 2 ≤ M := two_le_hornerSepDist (by omega)
  have hM2n : M ≤ 2 * n := hornerSepDist_le_two_mul n
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlog_card : (n : ℝ) * Real.log 2 ≤ ((M : ℝ) + 1) ^ 2 * Real.log ((M : ℝ) + 1) := by
    real_log [show (2 : ℝ) ^ n ≤ ((M : ℝ) + 1) ^ ((M + 1) * (M + 1)) by
      exact_mod_cast two_pow_le_hornerSepDist_succ_pow n]
  have hlog_M1 : Real.log ((M : ℝ) + 1) ≤ 3 * Real.log (n : ℝ) := by
    real_log [show (M : ℝ) + 1 ≤ (n : ℝ) ^ 3 by
      exact_mod_cast (by nlinarith [Nat.pow_le_pow_left hn 2] : M + 1 ≤ n ^ 3)]
  have hineq : (n : ℝ) * Real.log 2 ≤ (27 / 4 : ℝ) * (M : ℝ) ^ 2 * Real.log (n : ℝ) :=
    hlog_card.trans <| (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by cast_linarith : (M : ℝ) + 1 ≤ 3 / 2 * (M : ℝ)) 2)
      hlog_M1 (Real.log_nonneg (by cast_linarith)) (by positivity)).trans_eq (by ring)
  rw [← Real.sqrt_mul (by positivity [Real.log_pos one_lt_two])]
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (Nat.cast_nonneg M))
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith

/-- Counting lower bound `hornerSepDist n ∈ Ω(√(n / log₂ n))` as `n → ∞`
([Tran2023], §3.2, Theorem 1, p. 249). -/
theorem hornerSepDist_isBigOmega :
    (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (hornerSepDist n : ℝ)) := by
  obtain ⟨c, hc, hbound⟩ := hornerSepDist_lower_bound
  refine IsBigO.of_bound (Real.sqrt (Real.log 2) / c) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hsqrt_eq : Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ)) =
      (Real.sqrt (Real.log 2) / c) * (c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) := by
    rw [show Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ)) =
      Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) by
      real_log [Real.logb, Real.log_pos one_lt_two]]
    field_simp [hc.ne']
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), hsqrt_eq]
  exact mul_le_mul_of_nonneg_left (hbound n hn) (by positivity [Real.log_pos one_lt_two])

end LowerBound

end Cslib.Automata
