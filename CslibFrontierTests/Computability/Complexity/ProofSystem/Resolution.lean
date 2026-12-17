/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.ProofSystem.Resolution

/-!
# Tests for the canonical Cook–Reckhow Resolution proof system

Executable witnesses and parametric regression tests exercising `ResRule`, `ResLine`, `ProofCert`,
`checkCert`, `evalCert`, and `proofSystem` (both accepted certificates and `[[]]` fallback on
invalid inputs), including a `d`-diamond DAG chain verifying that deduplicated resolution avoids
the `2 ^ d` literal-multiplicity blowup of raw `Clause.resolvent`.
-/

namespace CslibFrontierTests.ProofSystemResolution

open Cslib.Logic.PL Cslib.Logic.PL.Resolution

example :
    checkCert
      ⟨[[(0, true)], [(0, false)]],
        [⟨[(0, true)], none⟩, ⟨[(0, false)], none⟩, ⟨[], some ⟨0, 1, 0⟩⟩]⟩ = true := by
  decide

example :
    checkCert ⟨[[(0, true)], [(0, false)]], [⟨[(0, true)], none⟩, ⟨[(0, false)], none⟩]⟩ = false ∧
    checkCert ⟨[[(0, true)], [(0, false)]], [⟨[], some ⟨0, 0, 0⟩⟩]⟩ = false ∧
    checkCert ⟨[[(0, true)]], [⟨[], none⟩]⟩ = false := by
  decide

example :
    let validCert : ProofCert :=
      ⟨[[(0, true)], [(0, false)]],
        [⟨[(0, true)], none⟩, ⟨[(0, false)], none⟩, ⟨[], some ⟨0, 1, 0⟩⟩]⟩
    let badCert : ProofCert :=
      ⟨[[(0, true)], [(0, false)]], [⟨[], some ⟨0, 0, 0⟩⟩]⟩
    proofSystem (encProofCert validCert) = [[(0, true)], [(0, false)]] ∧
    proofSystem (encProofCert badCert) = [[]] := by
  intro validCert badCert
  have hv : checkCert validCert = true := by decide
  have hf : checkCert badCert = false := by decide
  simp only [proofSystem_apply, proofCertDecoder.decode_enc, evalCert, hv, hf, ↓reduceIte,
    Bool.false_eq_true, and_true]
  rfl

/-! ### Diamond-chain deduplication regression test -/

private def diamondLeft (d i : ℕ) : Clause ℕ :=
  [(i + 1, false), (d + 3 + i, true), (i + 2, true)]

private def diamondRight (d i : ℕ) : Clause ℕ :=
  [(i + 1, false), (d + 3 + i, false), (i + 2, true)]

/-- Unsatisfiable `d`-diamond CNF family carrying a shared side literal `(0, true)` across `d`
chained diamonds. -/
public def diamondCNF (d : ℕ) : CNF ℕ :=
  [[(0, true), (1, true)], [(d + 1, false)], [(0, false)]] ++
    (List.range d).flatMap fun i => [diamondLeft d i, diamondRight d i]

private def diamondStepLines (d k : ℕ) : List ResLine :=
  [ ⟨diamondLeft d k, none⟩,
    ⟨diamondRight d k, none⟩,
    ⟨[(0, true), (d + 3 + k, true), (k + 2, true)], some ⟨5 * k, 5 * k + 1, k + 1⟩⟩,
    ⟨[(0, true), (d + 3 + k, false), (k + 2, true)], some ⟨5 * k, 5 * k + 2, k + 1⟩⟩,
    ⟨[(0, true), (k + 2, true)], some ⟨5 * k + 3, 5 * k + 4, d + 3 + k⟩⟩ ]

private def diamondPrefix (d : ℕ) : ℕ → List ResLine
  | 0 => [⟨[(0, true), (1, true)], none⟩]
  | k + 1 => diamondPrefix d k ++ diamondStepLines d k

private def diamondCloseLines (d : ℕ) : List ResLine :=
  [ ⟨[(d + 1, false)], none⟩,
    ⟨[(0, true)], some ⟨5 * d, 5 * d + 1, d + 1⟩⟩,
    ⟨[(0, false)], none⟩,
    ⟨[], some ⟨5 * d + 2, 5 * d + 3, 0⟩⟩ ]

/-- Deduplicated `(5 * d + 5)`-line `ProofCert` refuting `diamondCNF d`. -/
public def diamondCert (d : ℕ) : ProofCert :=
  ⟨diamondCNF d, diamondPrefix d d ++ diamondCloseLines d⟩

/-- The `k`-th diamond clause under raw non-deduplicating `Clause.resolvent`. -/
public def diamondRawClause (d : ℕ) : ℕ → Clause ℕ
  | 0 => [(0, true), (1, true)]
  | k + 1 =>
    let c := diamondRawClause d k
    let p := c.resolvent (diamondLeft d k) (k + 1)
    let q := c.resolvent (diamondRight d k) (k + 1)
    p.resolvent q (d + 3 + k)

private theorem count_filter_of_ne (c : Clause ℕ) (l t : Literal ℕ) (hne : l ≠ t) :
    (c.filter (· ≠ t)).count l = c.count l := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxt : x = t
    · subst hxt
      rw [List.filter_cons_of_neg (by simp), List.count_cons_of_ne hne.symm, ih]
    · rw [List.filter_cons_of_pos (by simp [hxt])]
      by_cases hxl : x = l
      · subst hxl
        rw [List.count_cons_self, List.count_cons_self, ih]
      · rw [List.count_cons_of_ne hxl, List.count_cons_of_ne hxl, ih]

private theorem diamondRawClause_count_zero (d k : ℕ) :
    (diamondRawClause d k).count (0, true) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne1 : (0, true) ≠ (k + 1, true) := by simp
    have hne2 : (0, true) ≠ (d + 3 + k, true) := by
      simp only [ne_eq, Prod.mk.injEq, and_true]; omega
    have hne3 : (0, true) ≠ (d + 3 + k, false) := by simp
    have hfltL : ((diamondLeft d k).filter (· ≠ (k + 1, false))).count (0, true) = 0 := by
      have hneL1 : (d + 3 + k, true) ≠ (k + 1, false) := by simp
      have hneL2 : (k + 2, true) ≠ (k + 1, false) := by simp
      have h0a : (0, true) ≠ (d + 3 + k, true) := hne2
      have h0b : (0, true) ≠ (k + 2, true) := by simp
      simp [diamondLeft, hneL1, hneL2, h0a.symm, h0b.symm]
    have hfltR : ((diamondRight d k).filter (· ≠ (k + 1, false))).count (0, true) = 0 := by
      have hneR1 : (d + 3 + k, false) ≠ (k + 1, false) := by
        simp only [ne_eq, Prod.mk.injEq, and_true]; omega
      have hneR2 : (k + 2, true) ≠ (k + 1, false) := by simp
      have h0b : (0, true) ≠ (k + 2, true) := by simp
      simp [diamondRight, hneR1, hneR2, h0b.symm]
    simp only [diamondRawClause, Clause.resolvent, List.count_append,
      count_filter_of_ne _ _ _ hne1, count_filter_of_ne _ _ _ hne2,
      count_filter_of_ne _ _ _ hne3, hfltL, hfltR, ih, pow_succ]
    omega

/-- Without deduplication, `Clause.resolvent` along a `d`-diamond DAG chain blows up the length of
the `d`-th clause to at least `2 ^ d` copies of the shared literal `(0, true)`. -/
public theorem diamondRawClause_length_ge (d : ℕ) : 2 ^ d ≤ (diamondRawClause d d).length := by
  rw [← diamondRawClause_count_zero d d]
  exact List.count_le_length

private theorem length_diamondPrefix (d k : ℕ) : (diamondPrefix d k).length = 5 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [diamondPrefix, List.length_append, ih, diamondStepLines, List.length_cons,
      List.length_nil]
    omega

private theorem clause_getElem_diamondPrefix_last (d k : ℕ) :
    ((diamondPrefix d k)[5 * k]'(by rw [length_diamondPrefix]; omega)).clause =
      [(0, true), (k + 1, true)] := by
  cases k with
  | zero => rfl
  | succ k =>
    have hlen : (diamondPrefix d k).length = 5 * k + 1 := length_diamondPrefix d k
    have hge : (diamondPrefix d k).length ≤ 5 * (k + 1) := by omega
    have hsub : 5 * (k + 1) - (diamondPrefix d k).length = 4 := by omega
    simp only [diamondPrefix, List.getElem_append_right hge, hsub, diamondStepLines,
      List.getElem_cons_succ, List.getElem_cons_zero]

private theorem mem_diamondCNF_left {d k : ℕ} (hk : k < d) :
    diamondLeft d k ∈ diamondCNF d := by
  simp only [diamondCNF, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, hk, List.mem_cons_self⟩

private theorem mem_diamondCNF_right {d k : ℕ} (hk : k < d) :
    diamondRight d k ∈ diamondCNF d := by
  simp only [diamondCNF, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, hk, List.mem_cons_of_mem _ List.mem_cons_self⟩

private theorem validLineAt_append_of_lt {φ : CNF ℕ} {ls tail : List ResLine} {e : ResLine}
    {idx : ℕ} (hlt : idx < ls.length) (h : validLineAt φ ls e idx = true) :
    validLineAt φ (ls ++ tail) e idx = true := by
  unfold validLineAt at h ⊢
  cases hrule : e.rule with
  | none => rw [hrule] at h; exact h
  | some r =>
    rw [hrule] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨h₁, h₂⟩, hv₁⟩, hv₂⟩, hres⟩ := h
    have hd₁ : (ls ++ tail).getD r.leftIdx default = ls.getD r.leftIdx default := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (h₁.trans hlt)]
    have hd₂ : (ls ++ tail).getD r.rightIdx default = ls.getD r.rightIdx default := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (h₂.trans hlt)]
    rw [hd₁, hd₂]
    exact ⟨⟨⟨⟨h₁, h₂⟩, hv₁⟩, hv₂⟩, hres⟩

private theorem eraseDups_diamond_left (d k : ℕ) :
    (Clause.resolvent [(0, true), (k + 1, true)] (diamondLeft d k) (k + 1)).eraseDups =
      [(0, true), (d + 3 + k, true), (k + 2, true)] := by
  have h1 : (0, true) ≠ (k + 1, true) := by simp
  have h2 : (d + 3 + k, true) ≠ (k + 1, false) := by simp
  have h3 : (k + 2, true) ≠ (k + 1, false) := by simp
  have h4' : ((d + 3 + k, true) == (0, true)) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, and_true]; omega
  have h5' : ((k + 2, true) == (0, true)) = false := by simp
  have h6' : ((k + 2, true) == (d + 3 + k, true)) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, and_true]; omega
  simp [Clause.resolvent, diamondLeft, h1, h2, h3, List.eraseDups_cons, h4', h5', h6']

private theorem eraseDups_diamond_right (d k : ℕ) :
    (Clause.resolvent [(0, true), (k + 1, true)] (diamondRight d k) (k + 1)).eraseDups =
      [(0, true), (d + 3 + k, false), (k + 2, true)] := by
  have h1 : (0, true) ≠ (k + 1, true) := by simp
  have h2 : (d + 3 + k, false) ≠ (k + 1, false) := by
    simp only [ne_eq, Prod.mk.injEq, and_true]; omega
  have h3 : (k + 2, true) ≠ (k + 1, false) := by simp
  have h4 : ((d + 3 + k, false) == (0, true)) = false := by simp
  have h5 : ((k + 2, true) == (0, true)) = false := by simp
  have h6 : ((k + 2, true) == (d + 3 + k, false)) = false := by simp
  simp [Clause.resolvent, diamondRight, h1, h2, h3, List.eraseDups_cons, h4, h5, h6]

private theorem eraseDups_diamond_join (d k : ℕ) :
    (Clause.resolvent [(0, true), (d + 3 + k, true), (k + 2, true)]
      [(0, true), (d + 3 + k, false), (k + 2, true)] (d + 3 + k)).eraseDups =
      [(0, true), (k + 2, true)] := by
  have h1 : (0, true) ≠ (d + 3 + k, true) := by
    simp only [ne_eq, Prod.mk.injEq, and_true]; omega
  have h2 : (k + 2, true) ≠ (d + 3 + k, true) := by
    simp only [ne_eq, Prod.mk.injEq, and_true]; omega
  have h3 : (0, true) ≠ (d + 3 + k, false) := by simp
  have h4 : (k + 2, true) ≠ (d + 3 + k, false) := by simp
  have h5 : ((k + 2, true) == (0, true)) = false := by simp
  simp [Clause.resolvent, h1, h2, h3, h4, List.eraseDups_cons, h5]

private theorem getElem_diamondPrefix_step (d k j : ℕ) (hj : j < 5) :
    (diamondPrefix d (k + 1))[5 * k + 1 + j]'(by rw [length_diamondPrefix]; omega) =
      (diamondStepLines d k)[j]'(by
        simp only [diamondStepLines, List.length_cons, List.length_nil]; omega) := by
  have hlen : (diamondPrefix d k).length = 5 * k + 1 := length_diamondPrefix d k
  have hge : (diamondPrefix d k).length ≤ 5 * k + 1 + j := by omega
  have hsub : 5 * k + 1 + j - (diamondPrefix d k).length = j := by omega
  simp only [diamondPrefix, List.getElem_append_right hge, hsub]

private theorem valid_diamondPrefix (d : ℕ) :
    ∀ k ≤ d, ∀ p ∈ (diamondPrefix d k).zipIdx,
      validLineAt (diamondCNF d) (diamondPrefix d k) p.1 p.2 = true := by
  intro k hk
  induction k with
  | zero =>
    rintro ⟨e, idx⟩ hp
    simp only [diamondPrefix, List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton,
      Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    simp [validLineAt, diamondCNF]
  | succ k ih =>
    have hkd : k < d := Nat.lt_of_succ_le hk
    have hprev := ih hkd.le
    rintro ⟨e, idx⟩ hp
    have hsome := List.mem_zipIdx_iff_getElem?.1 hp
    have hlt : idx < (diamondPrefix d (k + 1)).length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsome; cases hsome
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hsome
    subst hsome
    have hlen : (diamondPrefix d k).length = 5 * k + 1 := length_diamondPrefix d k
    by_cases hpre : idx < (diamondPrefix d k).length
    · have hget_pre : (diamondPrefix d (k + 1))[idx] = (diamondPrefix d k)[idx] := by
        simp only [diamondPrefix, List.getElem_append_left hpre]
      rw [hget_pre, diamondPrefix]
      exact validLineAt_append_of_lt hpre
        (hprev ((diamondPrefix d k)[idx], idx)
          (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hpre)))
    · have hlen_next : (diamondPrefix d (k + 1)).length = 5 * (k + 1) + 1 :=
        length_diamondPrefix d (k + 1)
      have hget_last : ((diamondPrefix d (k + 1)).getD (5 * k) default).clause =
          [(0, true), (k + 1, true)] := by
        rw [diamondPrefix, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact clause_getElem_diamondPrefix_last d k
      have hget_step (j : ℕ) (hj : j < 5) :
          (diamondPrefix d (k + 1)).getD (5 * k + 1 + j) default =
            (diamondStepLines d k)[j]'(by
              simp only [diamondStepLines, List.length_cons, List.length_nil]; omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact getElem_diamondPrefix_step d k j hj
      have hidx_cases : idx = 5 * k + 1 ∨ idx = 5 * k + 2 ∨ idx = 5 * k + 3 ∨
          idx = 5 * k + 4 ∨ idx = 5 * k + 5 := by omega
      rcases hidx_cases with rfl | rfl | rfl | rfl | rfl
      · have he : (diamondPrefix d (k + 1))[5 * k + 1] = ⟨diamondLeft d k, none⟩ := by
          simpa [diamondStepLines] using getElem_diamondPrefix_step d k 0 (by omega)
        rw [he]; simp [validLineAt, mem_diamondCNF_left hkd]
      · have he : (diamondPrefix d (k + 1))[5 * k + 2] = ⟨diamondRight d k, none⟩ := by
          simpa [diamondStepLines] using getElem_diamondPrefix_step d k 1 (by omega)
        rw [he]; simp [validLineAt, mem_diamondCNF_right hkd]
      · have he : (diamondPrefix d (k + 1))[5 * k + 3] =
            ⟨[(0, true), (d + 3 + k, true), (k + 2, true)], some ⟨5 * k, 5 * k + 1, k + 1⟩⟩ := by
          simpa [diamondStepLines] using getElem_diamondPrefix_step d k 2 (by omega)
        have h1 : ((diamondPrefix d (k + 1)).getD (5 * k + 1) default).clause =
            diamondLeft d k := by
          simpa [diamondStepLines] using congrArg ResLine.clause (hget_step 0 (by omega))
        rw [he]
        simp only [validLineAt, hget_last, h1, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨by omega, by omega⟩, by simp⟩, by simp [diamondLeft]⟩,
          eraseDups_diamond_left d k⟩
      · have he : (diamondPrefix d (k + 1))[5 * k + 4] =
            ⟨[(0, true), (d + 3 + k, false), (k + 2, true)], some ⟨5 * k, 5 * k + 2, k + 1⟩⟩ := by
          simpa [diamondStepLines] using getElem_diamondPrefix_step d k 3 (by omega)
        have h2 : ((diamondPrefix d (k + 1)).getD (5 * k + 2) default).clause =
            diamondRight d k := by
          simpa [diamondStepLines, show 5 * k + 1 + 1 = 5 * k + 2 by omega] using
            congrArg ResLine.clause (hget_step 1 (by omega))
        rw [he]
        simp only [validLineAt, hget_last, h2, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨by omega, by omega⟩, by simp⟩, by simp [diamondRight]⟩,
          eraseDups_diamond_right d k⟩
      · have he : (diamondPrefix d (k + 1))[5 * k + 5] =
            ⟨[(0, true), (k + 2, true)], some ⟨5 * k + 3, 5 * k + 4, d + 3 + k⟩⟩ := by
          simpa [diamondStepLines] using getElem_diamondPrefix_step d k 4 (by omega)
        have h3 : ((diamondPrefix d (k + 1)).getD (5 * k + 3) default).clause =
            [(0, true), (d + 3 + k, true), (k + 2, true)] := by
          simpa [diamondStepLines, show 5 * k + 1 + 2 = 5 * k + 3 by omega] using
            congrArg ResLine.clause (hget_step 2 (by omega))
        have h4 : ((diamondPrefix d (k + 1)).getD (5 * k + 4) default).clause =
            [(0, true), (d + 3 + k, false), (k + 2, true)] := by
          simpa [diamondStepLines, show 5 * k + 1 + 3 = 5 * k + 4 by omega] using
            congrArg ResLine.clause (hget_step 3 (by omega))
        rw [he]
        simp only [validLineAt, h3, h4, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨by omega, by omega⟩, by simp⟩, by simp⟩, eraseDups_diamond_join d k⟩

private theorem getElem_diamondCert_close (d j : ℕ) (hj : j < 4) :
    (diamondCert d).lines[5 * d + 1 + j]'(by
      simp only [diamondCert, List.length_append, length_diamondPrefix, diamondCloseLines,
        List.length_cons, List.length_nil]
      omega) =
      (diamondCloseLines d)[j]'(by
        simp only [diamondCloseLines, List.length_cons, List.length_nil]; omega) := by
  have hlen : (diamondPrefix d d).length = 5 * d + 1 := length_diamondPrefix d d
  have hge : (diamondPrefix d d).length ≤ 5 * d + 1 + j := by omega
  have hsub : 5 * d + 1 + j - (diamondPrefix d d).length = j := by omega
  simp only [diamondCert, List.getElem_append_right hge, hsub]

/-- **Diamond-chain regression theorem**: for every `d : ℕ`, the `d`-diamond DAG formula
`diamondCNF d` has an accepted `(5 * d + 5)`-line deduplicated certificate `diamondCert d` in
`Resolution.proofSystem` whose clauses all have length at most `3` (avoiding the `2 ^ d` literal
blowup of raw `Clause.resolvent`). -/
public theorem diamondCert_accepted_and_bounded (d : ℕ) :
    checkCert (diamondCert d) = true ∧
    proofSystem (encProofCert (diamondCert d)) = diamondCNF d ∧
    (diamondCert d).lines.length = 5 * d + 5 ∧
    ∀ e ∈ (diamondCert d).lines, e.clause.length ≤ 3 := by
  have hlen_pre : (diamondPrefix d d).length = 5 * d + 1 := length_diamondPrefix d d
  have hlen_all : (diamondCert d).lines.length = 5 * d + 5 := by
    simp only [diamondCert, List.length_append, hlen_pre, diamondCloseLines, List.length_cons,
      List.length_nil]
  have hck : checkCert (diamondCert d) = true := by
    simp only [checkCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    refine ⟨?_, ⟨[], some ⟨5 * d + 2, 5 * d + 3, 0⟩⟩, ?_, rfl⟩
    · rintro ⟨e, idx⟩ hp
      have hsome := List.mem_zipIdx_iff_getElem?.1 hp
      have hlt : idx < (diamondCert d).lines.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsome; cases hsome
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hsome
      subst hsome
      by_cases hpre : idx < (diamondPrefix d d).length
      · have hget_pre : (diamondCert d).lines[idx] = (diamondPrefix d d)[idx] := by
          simp only [diamondCert, List.getElem_append_left hpre]
        rw [hget_pre, diamondCert]
        exact validLineAt_append_of_lt hpre
          (valid_diamondPrefix d d le_rfl ((diamondPrefix d d)[idx], idx)
            (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hpre)))
      · have hget_last : ((diamondCert d).lines.getD (5 * d) default).clause =
            [(0, true), (d + 1, true)] := by
          rw [diamondCert, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact clause_getElem_diamondPrefix_last d d
        have hget_close (j : ℕ) (hj : j < 4) :
            (diamondCert d).lines.getD (5 * d + 1 + j) default =
              (diamondCloseLines d)[j]'(by
                simp only [diamondCloseLines, List.length_cons, List.length_nil]; omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact getElem_diamondCert_close d j hj
        have hidx_cases : idx = 5 * d + 1 ∨ idx = 5 * d + 2 ∨ idx = 5 * d + 3 ∨
            idx = 5 * d + 4 := by omega
        rcases hidx_cases with rfl | rfl | rfl | rfl
        · have he : (diamondCert d).lines[5 * d + 1] = ⟨[(d + 1, false)], none⟩ := by
            simpa [diamondCloseLines] using getElem_diamondCert_close d 0 (by omega)
          rw [he]; simp [validLineAt, diamondCert, diamondCNF]
        · have he : (diamondCert d).lines[5 * d + 2] =
              ⟨[(0, true)], some ⟨5 * d, 5 * d + 1, d + 1⟩⟩ := by
            simpa [diamondCloseLines] using getElem_diamondCert_close d 1 (by omega)
          have h1 : ((diamondCert d).lines.getD (5 * d + 1) default).clause =
              [(d + 1, false)] := by
            simpa [diamondCloseLines] using congrArg ResLine.clause (hget_close 0 (by omega))
          rw [he]
          simp only [validLineAt, hget_last, h1, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨by omega, by omega⟩, by simp⟩, by simp⟩, ?_⟩
          have hne : (0, true) ≠ (d + 1, true) := by simp
          simp [Clause.resolvent, hne, List.eraseDups_cons]
        · have he : (diamondCert d).lines[5 * d + 3] = ⟨[(0, false)], none⟩ := by
            simpa [diamondCloseLines] using getElem_diamondCert_close d 2 (by omega)
          rw [he]; simp [validLineAt, diamondCert, diamondCNF]
        · have he : (diamondCert d).lines[5 * d + 4] =
              ⟨[], some ⟨5 * d + 2, 5 * d + 3, 0⟩⟩ := by
            simpa [diamondCloseLines] using getElem_diamondCert_close d 3 (by omega)
          have h2 : ((diamondCert d).lines.getD (5 * d + 2) default).clause = [(0, true)] := by
            simpa [diamondCloseLines, show 5 * d + 1 + 1 = 5 * d + 2 by omega] using
              congrArg ResLine.clause (hget_close 1 (by omega))
          have h3 : ((diamondCert d).lines.getD (5 * d + 3) default).clause = [(0, false)] := by
            simpa [diamondCloseLines, show 5 * d + 1 + 2 = 5 * d + 3 by omega] using
              congrArg ResLine.clause (hget_close 2 (by omega))
          rw [he]
          simp only [validLineAt, h2, h3, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨by omega, by omega⟩, by simp⟩, by simp⟩, by decide⟩
    · simp [diamondCert, diamondCloseLines]
  have hcl_pre : ∀ k, ∀ e ∈ diamondPrefix d k, e.clause.length ≤ 3 := by
    intro k
    induction k with
    | zero => intro e he; simp only [diamondPrefix, List.mem_singleton] at he; subst he; decide
    | succ k ih =>
      intro e he
      rcases List.mem_append.1 he with h | h
      · exact ih e h
      · simp only [diamondStepLines, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;>
          simp [diamondLeft, diamondRight]
  refine ⟨hck, ?_, hlen_all, fun e he => ?_⟩
  · rw [proofSystem_apply, proofCertDecoder.decode_enc, evalCert, hck]
    rfl
  · rcases List.mem_append.1 he with h | h
    · exact hcl_pre d e h
    · simp only [diamondCloseLines, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp

/-- Concrete executable witness at `d = 12`: raw `Clause.resolvent` would create `2 ^ 12 = 4096`
copies of `(0, true)`, while `diamondCert 12` is accepted by `checkCert` with every clause of
length at most `3`. -/
example :
    checkCert (diamondCert 12) = true ∧
    (diamondCert 12).lines.all (fun e => decide (e.clause.length ≤ 3)) = true := by
  decide

end CslibFrontierTests.ProofSystemResolution
