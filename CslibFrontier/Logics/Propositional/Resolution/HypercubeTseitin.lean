/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Tseitin
import CslibFrontier.Foundations.BooleanAnalysis.EdgeIsoperimetry
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Exponential Resolution Lower Bound for Hypercube Tseitin Formulas

Constructs the explicit `d`-dimensional Boolean hypercube multigraph `hypercubeEnds d` on
`Fin d → Bool` with `d * 2 ^ (d - 1)` edges and single-charged Tseitin CNF `hypercubeTseitin d`
(`Cslib.Logic.PL.CNF.tseitinFormula`), deriving unconditional exponential Resolution width and size
lower bounds by combining the Hamming-cube edge-isoperimetric inequality
(`Cslib.BitString.sum_card_filter_update_mem_le`) with Ben-Sasson–Wigderson's Tseitin framework
(`Cslib.Logic.PL.Tseitin.exp_le_of_refutableInSize`) [BenSassonWigderson2001] [Tseitin1983]:

1. **Hypercube cut isoperimetry (`card_edgeCut_hypercubeEnds_ge`):** every subset `S` of `Q_d` with
   `#S ≤ 2 ^ (d - 1)` has `#(edgeCut (hypercubeEnds d) S) ≥ #S`.
2. **Connectivity and balanced expansion (`connected_hypercubeEnds`,
   `two_pow_le_three_mul_minBalancedCut_hypercubeEnds`):** `Q_d` is connected for all `d ≥ 1` and
   satisfies `2 ^ d ≤ 3 * minBalancedCut (hypercubeEnds d)`.
3. **Constructive exponential Resolution lower bound (`hypercubeTseitin_not_satisfiable`,
   `hypercubeTseitin_width_ge`, `hypercubeTseitin_size_ge`):** for every `d ≥ 6`,
   `hypercubeTseitin d` is unsatisfiable on `d * 2 ^ (d - 1)` variables with at most `2 ^ (2 * d)`
   clauses of width `≤ d`, requires Resolution width `≥ 2 ^ d / 3`, and requires Resolution size
   `≥ exp (2 ^ d / (183 * d))`.

## Main definitions

* `Cslib.Logic.PL.HypercubeTseitin.HypercubeEdge`: undirected edges of the `d`-cube `Q_d`.
* `Cslib.Logic.PL.HypercubeTseitin.hypercubeEnds`: endpoint map
  `HypercubeEdge d → Sym2 (Fin d → Bool)`.
* `Cslib.Logic.PL.HypercubeTseitin.hypercubeCharge`: single odd charge at `0^d`.
* `Cslib.Logic.PL.HypercubeTseitin.hypercubeTseitin`: explicit hypercube Tseitin CNF `H_d`.

## Main results

* `Cslib.Logic.PL.HypercubeTseitin.card_hypercubeEdge`: `|HypercubeEdge d| = d * 2 ^ (d - 1)`.
* `Cslib.Logic.PL.HypercubeTseitin.connected_hypercubeEnds`: connectivity of `Q_d`.
* `Cslib.Logic.PL.HypercubeTseitin.two_pow_le_three_mul_minBalancedCut_hypercubeEnds`: balanced cut
  lower bound `2 ^ d ≤ 3 * e(Q_d)`.
* `Cslib.Logic.PL.HypercubeTseitin.hypercubeTseitin_not_satisfiable`: unsatisfiability of `H_d`.
* `Cslib.Logic.PL.HypercubeTseitin.hypercubeTseitin_width_ge`,
  `Cslib.Logic.PL.HypercubeTseitin.hypercubeTseitin_size_ge`: explicit exponential Resolution width
  and size lower bounds for `H_d` (`d ≥ 6`).

## References

* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

public section

namespace Cslib.Logic.PL.HypercubeTseitin

open Cslib Cslib.BitString Cslib.Logic.PL Finset Function

/-- Undirected edges of the `d`-dimensional Boolean hypercube `Q_d`, represented canonically by
pairs `(x, i)` where `x i = false` (linking `x` and `update x i true`). -/
abbrev HypercubeEdge (d : ℕ) : Type :=
  {p : (Fin d → Bool) × Fin d // p.1 p.2 = false}

/-- Endpoint map of the `d`-dimensional hypercube multigraph. -/
@[expose] def hypercubeEnds (d : ℕ) (e : HypercubeEdge d) : Sym2 (Fin d → Bool) :=
  s(e.val.1, update e.val.1 e.val.2 true)

/-- Single odd vertex charge on `Q_d`: `true` at `0^d`, `false` elsewhere. -/
@[expose] def hypercubeCharge (d : ℕ) (v : Fin d → Bool) : Bool :=
  decide (v = fun _ => false)

/-- Explicit hypercube Tseitin CNF `H_d`. -/
@[expose] noncomputable def hypercubeTseitin (d : ℕ) : CNF (HypercubeEdge d) :=
  CNF.tseitinFormula (hypercubeEnds d) (hypercubeCharge d)

/-- `Q_d` has `d * 2 ^ (d - 1)` edges (`2 * |E(Q_d)| = d * 2 ^ d`). -/
theorem two_mul_card_hypercubeEdge (d : ℕ) :
    2 * Fintype.card (HypercubeEdge d) = d * 2 ^ d := by
  let e : HypercubeEdge d × Bool ≃ (Fin d → Bool) × Fin d :=
    { toFun := fun ⟨⟨⟨x, i⟩, _⟩, b⟩ => (update x i b, i)
      invFun := fun ⟨x, i⟩ => (⟨(update x i false, i), by simp⟩, x i)
      left_inv := fun ⟨⟨⟨x, i⟩, hx⟩, b⟩ => by simp [← hx]
      right_inv := fun ⟨x, i⟩ => by simp }
  simpa [mul_comm] using Fintype.card_congr e

/-- Exact edge count `|HypercubeEdge d| = d * 2 ^ (d - 1)`. -/
theorem card_hypercubeEdge (d : ℕ) :
    Fintype.card (HypercubeEdge d) = d * 2 ^ (d - 1) := by
  cases d with
  | zero => simp
  | succ d =>
    exact Nat.eq_of_mul_eq_mul_left two_pos
      ((two_mul_card_hypercubeEdge (d + 1)).trans (by simp; ring))

/-- Every vertex of `Q_d` has exactly `d` incident edges. -/
theorem card_incidence_hypercubeEnds (d : ℕ) (v : Fin d → Bool) :
    #(Multigraph.incidence (hypercubeEnds d) v) = d := by
  refine (Finset.card_bij' (fun (e : HypercubeEdge d) _ => e.val.2)
    (fun i _ => ⟨(update v i false, i), by simp⟩)
    (fun _ _ => mem_univ _)
    (fun i _ => Multigraph.mem_incidence.2 ⟨?_, ?_⟩)
    (fun e he => ?_) (fun _ _ => rfl)).trans (by simp)
  · simp only [hypercubeEnds, Sym2.mem_iff, Function.update_idem]
    cases hv : v i <;> simp [← hv]
  · simp only [hypercubeEnds, Sym2.mk_isDiag_iff, Function.update_idem]
    intro h
    have := congrFun h i
    simp at this
  · have hv : v = e.val.1 ∨ v = update e.val.1 e.val.2 true := by
      simpa [hypercubeEnds] using (Multigraph.mem_incidence.1 he).1
    rcases hv with rfl | rfl <;> simp [← e.property]

private lemma card_edgeCut_hypercubeEnds_eq (d : ℕ) (S : Finset (Fin d → Bool)) :
    #(Multigraph.edgeCut (hypercubeEnds d) S) =
      ∑ x ∈ S, #{i : Fin d | update x i (!x i) ∉ S} := by
  classical
  let T : Finset ((_ : Fin d → Bool) × Fin d) :=
    S.sigma fun x => univ.filter fun i : Fin d => update x i (!x i) ∉ S
  rw [show ∑ x ∈ S, #{i : Fin d | update x i (!x i) ∉ S} = #T from (Finset.card_sigma _ _).symm]
  refine Finset.card_bij'
    (fun (e : HypercubeEdge d) _ =>
      if e.val.1 ∈ S then ⟨e.val.1, e.val.2⟩ else ⟨update e.val.1 e.val.2 true, e.val.2⟩)
    (fun p _ => ⟨(update p.1 p.2 false, p.2), by simp⟩)
    (fun e he => ?_) (fun ⟨x, i⟩ hp => ?_) (fun e _ => ?_) (fun ⟨x, i⟩ hp => ?_)
  · obtain ⟨v, hv, w, hw, hvw⟩ := Multigraph.mem_edgeCut.1 he
    rw [mem_compl] at hw
    simp only [hypercubeEnds, Sym2.eq_iff] at hvw
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [T, hv, hw, e.property]
    · simp [T, hv, hw, ← e.property]
  · simp only [T, mem_sigma, mem_filter, mem_univ, true_and] at hp
    refine Multigraph.mem_edgeCut.2 ⟨x, hp.1, update x i (!x i), mem_compl.2 hp.2, ?_⟩
    have hfx : update x i (x i) = x := Function.update_eq_self i x
    cases hxi : x i <;> simp_all [hypercubeEnds]
  · split_ifs <;> simp [← e.property]
  · simp only [T, mem_sigma, mem_filter, mem_univ, true_and] at hp
    cases hxi : x i
    · simp [← hxi, hp.1]
    · have hnot : update x i false ∉ S := by simpa [hxi] using hp.2
      simp [hnot, ← hxi]

/-- **Hypercube edge-isoperimetric cut bound:** every subset `S ⊆ Q_d` with `#S ≤ 2 ^ (d - 1)`
has at least `#S` boundary edges. -/
theorem card_edgeCut_hypercubeEnds_ge {d : ℕ} (hd : 1 ≤ d) {S : Finset (Fin d → Bool)}
    (hle : #S ≤ 2 ^ (d - 1)) :
    #S ≤ #(Multigraph.edgeCut (hypercubeEnds d) S) := by
  by_cases hne : 1 ≤ #S
  · have hisop := Cslib.BitString.sum_card_filter_update_mem_le S
    have hnat : (∑ x ∈ S, #{i : Fin d | update x i (!x i) ∈ S}) +
        #(Multigraph.edgeCut (hypercubeEnds d) S) = #S * d := by
      rw [card_edgeCut_hypercubeEnds_eq, ← Finset.sum_add_distrib]
      simp [card_filter_add_card_filter_not]
    have hlog : Real.logb 2 (#S : ℝ) ≤ (d - 1 : ℕ) := by
      simpa [Real.logb_pow] using Real.logb_le_logb_of_le (b := 2) (x := (#S : ℝ))
        (y := (2 : ℝ) ^ (d - 1 : ℕ)) one_lt_two (by exact_mod_cast hne) (by exact_mod_cast hle)
    have hreal : (#S : ℝ) ≤ (#(Multigraph.edgeCut (hypercubeEnds d) S) : ℝ) := by
      cast_nlinarith [Nat.sub_add_cancel hd]
    exact_mod_cast hreal
  · omega

/-- The `d`-dimensional hypercube `Q_d` is connected for every `d ≥ 1`. -/
theorem connected_hypercubeEnds {d : ℕ} (hd : 1 ≤ d) :
    (Multigraph.toSimpleGraph (hypercubeEnds d)).Connected := by
  rw [Multigraph.connected_toSimpleGraph_iff]
  refine ⟨⟨fun _ => false⟩, fun S hSne hSuniv => ?_⟩
  have htot : #S + #Sᶜ = 2 ^ d := by simp
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have hlt : #S < 2 ^ d := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.2 hSuniv)
  have hpos : 0 < #S := card_pos.2 hSne
  by_cases hle : #S ≤ 2 ^ (d - 1)
  · exact card_pos.1 (hpos.trans_le (card_edgeCut_hypercubeEnds_ge hd hle))
  · rw [← Multigraph.edgeCut_compl]
    exact card_pos.1 (lt_of_lt_of_le (by omega) (card_edgeCut_hypercubeEnds_ge hd (by omega)))

/-- Balanced edge expansion of `Q_d`: `2 ^ d ≤ 3 * minBalancedCut (hypercubeEnds d)` for `d ≥ 1`. -/
theorem two_pow_le_three_mul_minBalancedCut_hypercubeEnds {d : ℕ} (hd : 1 ≤ d) :
    (2 ^ d : ℕ∞) ≤ 3 * Multigraph.minBalancedCut (hypercubeEnds d) := by
  have hV : 2 ≤ Fintype.card (Fin d → Bool) := by
    simpa using Nat.le_self_pow (by omega) 2
  obtain ⟨S, h₁, h₂, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut (hypercubeEnds d) hV
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h₁ h₂
  have htot : #S + #Sᶜ = 2 ^ d := by simp
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [← hS]
  have hnat : 2 ^ d ≤ 3 * #(Multigraph.edgeCut (hypercubeEnds d) S) := by
    by_cases hle : #S ≤ 2 ^ (d - 1)
    · have hge := card_edgeCut_hypercubeEnds_ge hd hle
      omega
    · have hge := card_edgeCut_hypercubeEnds_ge hd (S := Sᶜ) (by omega)
      rw [Multigraph.edgeCut_compl] at hge
      omega
  exact_mod_cast hnat

/-- `H_d` is unsatisfiable for every `d : ℕ`. -/
theorem hypercubeTseitin_not_satisfiable (d : ℕ) : ¬ (hypercubeTseitin d).Satisfiable :=
  CNF.not_satisfiable_tseitinFormula (ends := hypercubeEnds d) (χ := hypercubeCharge d) <| by
    simp [parityOn, hypercubeCharge, Finset.filter_eq']

/-- `H_d` has at most `2 ^ (2 * d)` clauses, each of length at most `d`. -/
theorem hypercubeTseitin_length_le (d : ℕ) :
    (hypercubeTseitin d).length ≤ 2 ^ (2 * d) ∧
    ∀ c ∈ hypercubeTseitin d, c.length ≤ d := by
  refine ⟨?_, fun c hc =>
    CNF.length_le_of_mem_tseitinFormula (fun v => (card_incidence_hypercubeEnds d v).le) hc⟩
  simpa [hypercubeTseitin, two_mul, pow_add] using
    CNF.length_tseitinFormula_le (ends := hypercubeEnds d) (χ := hypercubeCharge d)
      (k := d) fun v => (card_incidence_hypercubeEnds d v).le

/-- Resolution width lower bound for `H_d`: `2 ^ d ≤ 3 * w` for every `d ≥ 1`. -/
theorem hypercubeTseitin_width_ge {d w : ℕ} (hd : 1 ≤ d)
    (hw : (hypercubeTseitin d).RefutableInWidth w) : 2 ^ d ≤ 3 * w := by
  have hV : 2 ≤ Fintype.card (Fin d → Bool) := by
    simpa using Nat.le_self_pow (by omega) 2
  have h := (two_pow_le_three_mul_minBalancedCut_hypercubeEnds hd).trans <|
    mul_le_mul_right
      (Tseitin.minBalancedCut_le_of_refutableInWidth (connected_hypercubeEnds hd) hV hw) 3
  exact_mod_cast h

private lemma eight_mul_add_two_le_two_pow {d : ℕ} (hd : 6 ≤ d) : 8 * (d + 2) ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ]
    omega

/-- **Constructive exponential Resolution size lower bound for `H_d` (`d ≥ 6`):**
every DAG-like Resolution refutation of `hypercubeTseitin d` has at least
`Real.exp (2 ^ d / (183 * d))` lines. -/
theorem hypercubeTseitin_size_ge {d s : ℕ} (hd : 6 ≤ d)
    (hs : (hypercubeTseitin d).RefutableInSize s) :
    Real.exp ((2 ^ d : ℝ) / (183 * d)) ≤ s := by
  have hV : 2 ≤ Fintype.card (Fin d → Bool) := by
    simpa using Nat.le_self_pow (by omega) 2
  obtain ⟨S, -, -, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut (hypercubeEnds d) hV
  have hcut : 2 ^ d ≤ 3 * #(Multigraph.edgeCut (hypercubeEnds d) S) := by
    exact_mod_cast hS ▸ two_pow_le_three_mul_minBalancedCut_hypercubeEnds (by omega : 1 ≤ d)
  have h8 := eight_mul_add_two_le_two_pow hd
  have hexp := Tseitin.exp_le_of_refutableInSize (connected_hypercubeEnds (by omega)) hV
    (fun v => (card_incidence_hypercubeEnds d v).le) (card_hypercubeEdge d).le hS.le (by omega) hs
  refine le_trans (Real.exp_le_exp.2 ?_) hexp
  have hdiff : (5 / 24 : ℝ) * (2 ^ d : ℝ) ≤
      (#(Multigraph.edgeCut (hypercubeEnds d) S) : ℝ) - d - 2 := by
    cast_linarith
  have hden : 8 * ((d * 2 ^ (d - 1) : ℕ) : ℝ) = 4 * (d : ℝ) * (2 : ℝ) ^ d := by
    have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    push_cast
    rw [hpow]
    ring
  rw [hden, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : ((5 / 24 : ℝ) * (2 ^ d : ℝ)) ^ 2 ≤
      ((#(Multigraph.edgeCut (hypercubeEnds d) S) : ℝ) - d - 2) ^ 2 := by
    gcongr
  have hpos : (0 : ℝ) < (d : ℝ) * (2 ^ d : ℝ) ^ 2 := by positivity
  nlinarith

end Cslib.Logic.PL.HypercubeTseitin
