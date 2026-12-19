/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.OrderingPrinciple
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.ResK
public import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy.BlockRestriction
public import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy.XorLift
public import CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound.SwitchingLemma
public import CslibFrontier.Logics.Propositional.Resolution.Restrict
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrincipleWidth
import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy.Internal.Switching
import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy.Internal.UpperBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict infinite exponential hierarchy `Res(k) ⊊ Res(k + 1)` for `k`-DNF Resolution

This module formalizes the strict infinite exponential separation between consecutive levels
`Res(k)` and `Res(k + 1)` of Krajíček's `k`-DNF resolution hierarchy [Krajicek2001], building on
Segerlind, Buss, and Impagliazzo's covering-number switching-lemma framework and decision-tree
bottleneck [SegerlindBussImpagliazzo2004], Esteban, Galesi, and Messner's `Res(k)` framework
[EstebanGalesiMessner2004], and the Bonet–Galesi / Stålmarck `3`-CNF extended ordering principle
`EGT_n` (`Cslib.Logic.PL.CNF.orderingExt`) [Stalmarck1996] [BonetGalesi2001]
[AtseriasDalmau2008]:

* `ResKHierarchy.XorLift`: `(k + 1)`-ary XOR gadget substitution (`xorLiftClause`, `xorLiftCNF`),
  evaluation and unsatisfiability preservation (`not_satisfiable_xorLiftCNF`), and size/width/var
  bounds.
* `ResKHierarchy.BlockRestriction`: block-projecting random restriction space (`BlockSample`,
  `blockRestrict`, `blockProb`) and depth bounds (`xorHeight`, `xorHeightConst`, `xorHeight_le`).
* `ResKHierarchy.Internal.UpperBound` and `ResKHierarchy.Internal.Switching`: internal proof-only
  `Res(k + 1)` proof lifting, block-projection / pebble-strategy lifting, and block-disjoint
  term-satisfaction / cover-query primitives.
* This module re-exports `XorLift` and `BlockRestriction` and proves the main upper-bound, width
  preservation, switching-lemma, parametric lower-bound, and strict hierarchy theorems.

The primary texts of [Krajicek2001], [SegerlindBussImpagliazzo2004], and
[EstebanGalesiMessner2004] were not directly consulted for theorem-level locators; the statements
below are presented as self-contained formalizations in this library's exact models.

## Main definitions

* `Cslib.Logic.PL.ResKHierarchy.xorLiftClause`, `Cslib.Logic.PL.ResKHierarchy.xorLiftCNF`:
  `(k + 1)`-ary XOR gadget substitution on clauses and CNFs.
* `Cslib.Logic.PL.ResKHierarchy.BlockSample`, `Cslib.Logic.PL.ResKHierarchy.blockRestrict`,
  `Cslib.Logic.PL.ResKHierarchy.blockProb`: block-projecting random restriction space.
* `Cslib.Logic.PL.ResKHierarchy.xorHeight`, `Cslib.Logic.PL.ResKHierarchy.xorHeightConst`: depth
  bounds in the block-projecting switching lemma.
* `Cslib.Logic.PL.ResKHierarchy.resKHierarchyCNF`: the explicit separating `(3 * (k + 1))`-CNF
  family `xorLiftCNF k (CNF.orderingExt n)`.

## Main results

* `Cslib.Logic.PL.ResKHierarchy.refutableInSize_xorLiftCNF_of_res1`: linear-factor `Res(k + 1)`
  simulation of canonical resolution refutations on `xorLiftCNF k φ`.
* `Cslib.Logic.PL.ResKHierarchy.le_of_refutableInWidth_restrictBy_xorLiftCNF`: deterministic
  width lower-bound preservation under every block-projecting restriction.
* `Cslib.Logic.PL.ResKHierarchy.blockSwitching_prob_le`: block-projecting covering-number
  switching lemma for `j`-DNFs (`j ≤ k`).
* `Cslib.Logic.PL.ResKHierarchy.resK_size_lower_bound_xorLiftCNF`: parametric `2 ^ b` DAG-like
  `Res(k)` size lower bound from a `W`-pebble `DuplicatorStrategy`.
* `Cslib.Logic.PL.ResKHierarchy.resK_strict_hierarchy_exponential`: for every `n ≥ 1`,
  `O_k(n³)` `Res(k + 1)` refutation vs. `2 ^ Ω_k(n)` DAG-like `Res(k)` lower bound on
  `resKHierarchyCNF k n`.
* `Cslib.Logic.PL.ResKHierarchy.resK_strict_hierarchy_superpolynomial`: strict infinite separation
  `Res(k) ⊊ Res(k + 1)` (`k ≥ 1`) against every polynomial degree `d`.
* `Cslib.Logic.PL.ResKHierarchy.resolution_vs_res2_exponential_separation`: explicit `k = 1`,
  `n ≥ 1` exponential separation between canonical Resolution and `Res(2)`.

## References

* [J. Krajíček, *On the weak pigeonhole principle*][Krajicek2001]
* [N. Segerlind, S. Buss, R. Impagliazzo, *A switching lemma for small restrictions and lower
  bounds for k-DNF resolution*][SegerlindBussImpagliazzo2004]
* [J. L. Esteban, N. Galesi, J. Messner, *On the complexity of resolution with bounded
  conjunctions*][EstebanGalesiMessner2004]
* [G. Stålmarck, *Short resolution proofs for a sequence of tricky formulas*][Stalmarck1996]
* [M. L. Bonet, N. Galesi, *Optimality of size-width tradeoffs for resolution*][BonetGalesi2001]
* [A. Atserias, V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
-/

public section

namespace Cslib.Logic.PL

namespace ResKHierarchy

open Internal

/-- **Polynomial-size `Res(k + 1)` simulation of canonical resolution on `xorLiftCNF k φ`**:
any `Res(1)` refutation of a `w`-CNF `φ` of size `s` lifts to a `Res(k + 1)` refutation of
`xorLiftCNF k φ` of size at most
`((4 * k + 15) * 2 ^ (k + 1) * (2 ^ k + 1) ^ w + 3 * 2 ^ k + 4) * s`. -/
theorem refutableInSize_xorLiftCNF_of_res1 {V : Type*} [DecidableEq V] {k w s : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.length ≤ w) (h : φ.RefutableInSize s) :
    ResK.RefutableInSize (k + 1) (xorLiftCNF k φ)
      (((4 * k + 15) * 2 ^ (k + 1) * (2 ^ k + 1) ^ w + 3 * 2 ^ k + 4) * s) := by
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  obtain ⟨ls', hpf', hbot, hlen'⟩ := lift_refutation_to_resK hw hpf hnil
  exact ⟨ls', hpf', hbot, hlen'.trans (Nat.mul_le_mul_left _ hlen)⟩

/-- Every block-projecting restriction collapses clause width of `xorLiftCNF k φ` back to `w`. -/
theorem width_le_of_mem_restrictBy_xorLiftCNF {V : Type*} [DecidableEq V] {k w : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.width ≤ w) (ω : V → BlockSample k)
    {c' : Clause (V × Fin (k + 1))} (hc' : c' ∈ (xorLiftCNF k φ).restrictBy (blockRestrict ω)) :
    c'.width ≤ w := by
  obtain ⟨c, hc, rfl⟩ := mem_restrictBy_xorLiftCNF ω hc'
  calc Clause.width (c.map (projectedLiteral ω))
      = (c.toFinset.image (projectedLiteral ω)).card := by simp [Clause.width, List.toFinset_map]
    _ ≤ c.width := Finset.card_image_le
    _ ≤ w := hw c hc

/-- Resolution width lower bound for every block-projecting restriction of `xorLiftCNF k φ`. -/
theorem le_of_refutableInWidth_restrictBy_xorLiftCNF {V : Type*} [DecidableEq V] {k W w : ℕ}
    {φ : CNF V} (S : CNF.DuplicatorStrategy φ W) (ω : V → BlockSample k)
    (h : ((xorLiftCNF k φ).restrictBy (blockRestrict ω)).RefutableInWidth w) :
    W ≤ w := by
  by_contra hlt
  have hpos : 0 < W := by omega
  have hS : CNF.DuplicatorStrategy
      ((xorLiftCNF k φ).restrictBy (blockRestrict ω)) ((W - 1) + 1) :=
    Nat.sub_add_cancel hpos ▸ liftDuplicatorStrategy S ω
  exact hS.not_refutableInWidth (h.mono (by omega : w ≤ W - 1))

/-- Block-cover threshold at level `j` for XOR arity `k + 1` and failure exponent `b`. -/
private def xorCover (k j b : ℕ) : ℕ :=
  j * b * (2 * (k + 1)) ^ j

/-- **Block-projecting covering-number switching lemma**: for every `k`, every `j ≤ k`, every
`b : ℕ`, and every `j`-DNF `F` over `V × Fin (k + 1)`, the fraction of block-projecting
restrictions `ω : V → BlockSample k` under which `F ↾ blockRestrict ω` fails to have a decision
tree of depth at most `xorHeight k j b` is at most `(1 / 2) ^ b`. -/
theorem blockSwitching_prob_le {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    ∀ (j : ℕ), j ≤ k → ∀ (b : ℕ) (F : DNF (V × Fin (k + 1))),
      DNF.termWidth F ≤ j →
      blockProb (fun ω => ¬ SBI.HasShallowTree F (blockRestrict ω) (xorHeight k j b)) ≤
        (1 / 2 : ℝ) ^ b
  | 0, _, b, F, hj => by
    rw [xorHeight, blockProb_eq_zero_of_not fun ω =>
      not_not.mpr (SBI.hasShallowTree_zero_of_termWidth_zero hj (blockRestrict ω))]
    positivity
  | j + 1, hj, b, F, hFw => by
    classical
    let F' := SBI.normalizeDNF F
    obtain ⟨hF'spec, hF'eval⟩ := SBI.normalizeDNF_spec hFw
    rw [blockProb_eq_of_iff fun ω =>
      not_congr (SBI.hasShallowTree_iff_of_eval_eq (fun σ => (hF'eval σ).symm)
        (blockRestrict ω) (xorHeight k (j + 1) b))]
    by_cases hnil : [] ∈ F'
    · rw [blockProb_eq_zero_of_not fun ω => not_not.mpr
        (SBI.hasShallowTree_of_termSatisfiedBy hnil fun _ hl => (List.not_mem_nil hl).elim)]
      positivity
    · rcases SBI.exists_disjoint_or_cover_by (fun l => l.1.1) (fun t ht => (hF'spec t ht).2) hnil
          (xorCover k (j + 1) b) with ⟨ts, hts_sub, hts_pw, hts_len⟩ | ⟨B, hBcard, hBcov⟩
      · have hm : b * (2 * (k + 1)) ^ (j + 1) ≤ ts.length := by
          simp only [xorCover] at hts_len
          exact Nat.le_of_mul_le_mul_left (by linarith) (Nat.succ_pos j)
        calc blockProb (fun ω => ¬ SBI.HasShallowTree F' (blockRestrict ω) (xorHeight k (j + 1) b))
            ≤ blockProb (fun ω => ∀ t ∈ ts, ¬ SBI.termSatisfiedBy (blockRestrict ω) t) :=
              blockProb_mono fun ω hbad t ht hsat =>
                hbad (SBI.hasShallowTree_of_termSatisfiedBy (hts_sub t ht) hsat)
          _ ≤ (1 - (1 / (2 * (k + 1) : ℝ)) ^ (j + 1)) ^ ts.length :=
              blockProb_forall_not_termSatBy_le hj ts
                (fun t ht => hF'spec t (hts_sub t ht)) hts_pw
          _ ≤ (1 / 2 : ℝ) ^ b :=
              SBI.one_sub_inv_pow_le_half_pow
                (by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))) (by exact_mod_cast hm)
      · let b' := b + (k + 1) * xorCover k (j + 1) b
        calc blockProb (fun ω => ¬ SBI.HasShallowTree F' (blockRestrict ω) (xorHeight k (j + 1) b))
            ≤ blockProb (fun ω => ∃ α : B → Fin (k + 1) → Bool,
                ¬ SBI.HasShallowTree (substBlocks F' B α) (blockRestrict ω) (xorHeight k j b')) :=
              blockProb_mono fun ω hbad => by
                by_contra hall
                push Not at hall
                exact hbad (hasShallowTree_of_blockCover hBcard hall)
          _ ≤ ∑ α : B → Fin (k + 1) → Bool, blockProb (fun ω =>
                ¬ SBI.HasShallowTree (substBlocks F' B α) (blockRestrict ω) (xorHeight k j b')) :=
              blockProb_exists_le _
          _ ≤ ∑ _α : B → Fin (k + 1) → Bool, (1 / 2 : ℝ) ^ b' :=
              Finset.sum_le_sum fun α _ =>
                blockSwitching_prob_le k j (by omega) b' (substBlocks F' B α)
                  (substBlocks_termWidth_le (fun t ht => (hF'spec t ht).2) hBcov α)
          _ ≤ (1 / 2 : ℝ) ^ b := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
                Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, ← pow_mul]
              exact SBI.two_pow_mul_half_pow_add_le (Nat.mul_le_mul_left (k + 1) hBcard)

/-- **Parametric DAG-like `Res(k)` lower bound on `xorLiftCNF k φ`**: if `φ` is a `w`-CNF
admitting a `W`-pebble `DuplicatorStrategy` with `max w (3 * xorHeight k k b) < W`, then every
DAG-like `Res(k)` refutation of `xorLiftCNF k φ` has size at least `2 ^ b`. -/
theorem resK_size_lower_bound_xorLiftCNF {V : Type*} [Finite V] [DecidableEq V]
    {k w W b s : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.width ≤ w) (S : CNF.DuplicatorStrategy φ W)
    (hdepth : max w (3 * xorHeight k k b) < W)
    (href : ResK.RefutableInSize k (xorLiftCNF k φ) s) :
    2 ^ b ≤ s := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨ls, hpf, hbot, hlen⟩ := href
  by_contra hlt
  have hlsR : (ls.length : ℝ) < ((2 ^ b : ℕ) : ℝ) := by
    exact_mod_cast (by omega : ls.length < 2 ^ b)
  have hunion :
      blockProb (fun ω : V → BlockSample k =>
          ∃ idx : Fin ls.length, ¬ SBI.HasShallowTree ls[idx] (blockRestrict ω) (xorHeight k k b)) <
        1 :=
    calc blockProb _
        ≤ ∑ idx : Fin ls.length, blockProb (fun ω : V → BlockSample k =>
            ¬ SBI.HasShallowTree ls[idx] (blockRestrict ω) (xorHeight k k b)) :=
          blockProb_exists_le _
      _ ≤ ∑ _idx : Fin ls.length, (1 / 2 : ℝ) ^ b :=
          Finset.sum_le_sum fun idx _ =>
            blockSwitching_prob_le k k le_rfl b ls[idx]
              (hpf.termWidth_le ls[idx] (List.getElem_mem idx.isLt))
      _ = (ls.length : ℝ) * (1 / 2 : ℝ) ^ b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < 1 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
          simpa using hlsR
  obtain ⟨ω, hω⟩ := exists_not_of_blockProb_lt_one hunion
  push Not at hω
  have hwid := ResK.exists_refutableInWidth_restrictBy_of_decisionTree hpf hbot
    (fun _ hc' => width_le_of_mem_restrictBy_xorLiftCNF hw ω hc') fun F hF => by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hF
      exact hω ⟨idx, hidx⟩
  have hlb := le_of_refutableInWidth_restrictBy_xorLiftCNF S ω hwid
  omega

/-- The explicit separating `(3 * (k + 1))`-CNF family: the `(k + 1)`-ary XOR lift of the
Bonet–Galesi `3`-CNF extended ordering principle `EGT_n`. -/
@[expose] def resKHierarchyCNF (k n : ℕ) : CNF (CNF.OrdExtVar n × Fin (k + 1)) :=
  xorLiftCNF k (CNF.orderingExt n)

/-- Cubic coefficient for the `Res(k + 1)` refutation size of `resKHierarchyCNF k n`. -/
@[expose] def resKUpperConst (k : ℕ) : ℕ :=
  5 * ((4 * k + 15) * 2 ^ (k + 1) * (2 ^ k + 1) ^ 3 + 3 * 2 ^ k + 4)

theorem not_satisfiable_resKHierarchyCNF {k n : ℕ} (hn : 1 ≤ n) :
    ¬ (resKHierarchyCNF k n).Satisfiable :=
  not_satisfiable_xorLiftCNF k (CNF.not_satisfiable_orderingExt hn)

theorem width_le_resKHierarchyCNF (k n : ℕ) {c : Clause (CNF.OrdExtVar n × Fin (k + 1))}
    (hc : c ∈ resKHierarchyCNF k n) : c.width ≤ 3 * (k + 1) :=
  width_le_of_mem_xorLiftCNF (fun _ h => CNF.length_le_three_of_mem_orderingExt h) hc

theorem length_resKHierarchyCNF_le (k n : ℕ) :
    (resKHierarchyCNF k n).length ≤ 2 ^ (3 * k) * (CNF.orderingExt n).length :=
  length_xorLiftCNF_le fun _ h => CNF.length_le_three_of_mem_orderingExt h

/-- `resKHierarchyCNF k n` mentions at most `2 * (k + 1) * n ^ 2` distinct variables. -/
theorem card_vars_resKHierarchyCNF_le (k n : ℕ) :
    (resKHierarchyCNF k n).vars.toFinset.card ≤ 2 * (k + 1) * n ^ 2 := by
  calc (resKHierarchyCNF k n).vars.toFinset.card
      ≤ (k + 1) * (CNF.orderingExt n).vars.toFinset.card := card_vars_xorLiftCNF_le k _
    _ ≤ (k + 1) * (2 * n ^ 2) := Nat.mul_le_mul_left _ (CNF.card_vars_orderingExt_le n)
    _ = 2 * (k + 1) * n ^ 2 := by ring

/-- **`O_k(n³)` `Res(k + 1)` upper bound** on `resKHierarchyCNF k n`. -/
theorem refutableInSize_resKHierarchyCNF {k n : ℕ} (hn : 1 ≤ n) :
    ResK.RefutableInSize (k + 1) (resKHierarchyCNF k n) (resKUpperConst k * n ^ 3) := by
  have h := refutableInSize_xorLiftCNF_of_res1 (k := k) (w := 3)
    (fun _ hc => CNF.length_le_three_of_mem_orderingExt hc) (CNF.refutableInSize_orderingExt hn)
  simpa [resKHierarchyCNF, resKUpperConst, mul_assoc, mul_left_comm, mul_comm] using h

/-- DAG-like `Res(k)` size lower bound on `resKHierarchyCNF k n`. For `n < 8`, the bound is
`1`: a refutation contains the empty DNF and therefore at least one line. -/
theorem resKHierarchyCNF_resK_size_ge {k n s : ℕ}
    (href : ResK.RefutableInSize k (resKHierarchyCNF k n) s) :
    2 ^ ((n / 2 - 1) / (3 * xorHeightConst k)) ≤ s := by
  let b := (n / 2 - 1) / (3 * xorHeightConst k)
  by_cases hn : 8 ≤ n
  · have h3h : 3 * xorHeight k k b < n / 2 := by
      have h1 := xorHeight_le k b
      have h2 : 3 * xorHeight k k b ≤ b * (3 * xorHeightConst k) := by nlinarith
      have h3 : b * (3 * xorHeightConst k) ≤ n / 2 - 1 := Nat.div_mul_le_self _ _
      omega
    exact resK_size_lower_bound_xorLiftCNF
      (fun _ hc => CNF.width_le_three_of_mem_orderingExt hc)
      (CNF.orderingExtStrategy n) (max_lt (by omega) h3h) href
  · have hC : 0 < xorHeightConst k := by
      unfold xorHeightConst
      positivity
    have hb : b = 0 := Nat.div_eq_of_lt (by omega)
    obtain ⟨ls, _, hbot, hlen⟩ := href
    have hls : 1 ≤ ls.length := List.length_pos_of_mem hbot
    simpa [b, hb] using hls.trans hlen

/-- **Finite quantitative `Res(k)` versus `Res(k + 1)` bounds**: for every `n ≥ 1`,
`resKHierarchyCNF k n` is an explicit unsatisfiable `(3 * (k + 1))`-CNF that admits
a cubic-in-`n` DAG-like `Res(k + 1)` refutation (`≤ resKUpperConst k * n ^ 3` lines), while every
DAG-like `Res(k)` refutation requires exponential size at least
`2 ^ ((n / 2 - 1) / (3 * xorHeightConst k))`. -/
theorem resK_strict_hierarchy_exponential {k n : ℕ} (hn : 1 ≤ n) :
    ¬ (resKHierarchyCNF k n).Satisfiable ∧
    (∀ c ∈ resKHierarchyCNF k n, c.width ≤ 3 * (k + 1)) ∧
    ResK.RefutableInSize (k + 1) (resKHierarchyCNF k n) (resKUpperConst k * n ^ 3) ∧
    ∀ s, ResK.RefutableInSize k (resKHierarchyCNF k n) s →
      2 ^ ((n / 2 - 1) / (3 * xorHeightConst k)) ≤ s :=
  ⟨not_satisfiable_resKHierarchyCNF hn,
    fun _ hc => width_le_resKHierarchyCNF k n hc,
    refutableInSize_resKHierarchyCNF hn,
    fun _ href => resKHierarchyCNF_resK_size_ge href⟩

/-- **Explicit `k = 1` exponential separation between canonical Resolution and `Res(2)`**: for
every `n ≥ 1`, `resKHierarchyCNF 1 n` is an unsatisfiable `6`-CNF admitting an `O(n³)` `Res(2)`
refutation while every canonical resolution refutation of size `s` satisfies
`2 ^ ((n / 2 - 1) / 108) ≤ 3 * s`. -/
theorem resolution_vs_res2_exponential_separation {n : ℕ} (hn : 1 ≤ n) :
    ¬ (resKHierarchyCNF 1 n).Satisfiable ∧
    (∀ c ∈ resKHierarchyCNF 1 n, c.width ≤ 6) ∧
    ResK.RefutableInSize 2 (resKHierarchyCNF 1 n) (resKUpperConst 1 * n ^ 3) ∧
    ∀ s, (resKHierarchyCNF 1 n).RefutableInSize s →
      2 ^ ((n / 2 - 1) / 108) ≤ 3 * s := by
  have hC : 3 * xorHeightConst 1 = 108 := by decide
  refine ⟨not_satisfiable_resKHierarchyCNF hn,
    fun _ hc => width_le_resKHierarchyCNF 1 n hc,
    refutableInSize_resKHierarchyCNF hn,
    fun s href => ?_⟩
  rw [← hC]
  exact resKHierarchyCNF_resK_size_ge href.toResK

/-- **Superpolynomial `Res(k) ⊊ Res(k + 1)` hierarchy separation**: for every `k ≥ 1` and every
polynomial degree `d : ℕ`, for all sufficiently large `n`, `resKHierarchyCNF k n` has a cubic
`Res(k + 1)` refutation (`≤ resKUpperConst k * n ^ 3`) yet no DAG-like `Res(k)` refutation of
size `≤ n ^ d`. The positive-level guard records the non-vacuous scope of the registered
hierarchy separation; it is not needed to show that the denominator is positive. -/
theorem resK_strict_hierarchy_superpolynomial {k : ℕ} (_hk : 1 ≤ k) (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ¬ (resKHierarchyCNF k n).Satisfiable ∧
      (∀ c ∈ resKHierarchyCNF k n, c.width ≤ 3 * (k + 1)) ∧
      ResK.RefutableInSize (k + 1) (resKHierarchyCNF k n) (resKUpperConst k * n ^ 3) ∧
      ¬ ResK.RefutableInSize k (resKHierarchyCNF k n) (n ^ d) := by
  let D := 3 * xorHeightConst k
  have hDpos : 1 ≤ D := by
    have : 0 < D := by
      simp only [D, xorHeightConst]
      positivity
    omega
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow (((2 * D + 4 : ℕ) : ℝ) ^ d) d (by norm_num : (1 : ℝ) < 2))
  refine ⟨max 8 (2 * (D * m₀ + 2)), fun n hn => ?_⟩
  obtain ⟨hunsat, hwidth, hupper, hlower⟩ :=
    resK_strict_hierarchy_exponential (k := k) (n := n) (by omega)
  refine ⟨hunsat, hwidth, hupper, fun href => ?_⟩
  let m := (n / 2 - 1) / D
  have hm0 : m₀ ≤ m := by
    have h1 : 2 * (D * m₀ + 2) ≤ n := (le_max_right _ _).trans hn
    refine (Nat.le_div_iff_mul_le hDpos).2 ?_
    rw [mul_comm]
    omega
  have hn_ub : n ≤ (2 * D + 4) * (m + 1) := by
    have hdiv : n / 2 - 1 < D * (m + 1) := by
      have := Nat.lt_div_mul_add (a := n / 2 - 1) (b := D) hDpos
      have hmul : (n / 2 - 1) / D * D + D = D * (m + 1) := by
        simp only [m]
        ring
      omega
    have h2n : n ≤ 2 * (n / 2) + 1 := by omega
    have hdiv' : n / 2 ≤ D * (m + 1) := by omega
    nlinarith [Nat.succ_pos m]
  have hm_lt : ((2 * D + 4) * (m + 1)) ^ d < 2 ^ m := by
    have hR := hm₀ m hm0
    rw [← mul_pow] at hR
    exact_mod_cast hR
  exact absurd ((hlower _ href).trans_lt ((Nat.pow_le_pow_left hn_ub d).trans_lt hm_lt))
    (lt_irrefl _)

end ResKHierarchy

end Cslib.Logic.PL
