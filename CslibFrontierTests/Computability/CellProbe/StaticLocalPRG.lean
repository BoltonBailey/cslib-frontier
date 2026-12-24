/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.CellProbe.StaticLocalPRG
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for static cell-probe local-map duality and space lower bounds

Exercises `ProbeTree.adaptiveCellCap`, `NonAdaptiveStaticScheme.toStaticScheme`,
`exists_nonAdaptive_solves_iff_exists_wordLocal_covers`, `polyEvalModP_isKSurjective`,
`siegel_cell_sampling_pow_lb`, `staticScheme_cell_sampling_lb_of_adaptiveCellCap`,
a genuinely adaptive depth-2 `StaticScheme` (`adaptiveMuxScheme`), the degenerate
`2 ^ w ≥ N, t ≥ 2` regime of naive adaptive flattening, and
`polyEvalModP_twoProbe_quadratic_break_lb` on concrete instances.
-/

@[expose] public section

namespace CslibFrontierTests.Computability.CellProbe.StaticLocalPRG

open Cslib Cslib.CellProbe

theorem adaptiveCellCap_concrete :
    ProbeTree.adaptiveCellCap 2 3 = 21 := by
  decide

theorem polyEvalModP_concrete_eval :
    polyEvalModP 5 2 3 (fun i => if i = 0 then 1 else 2) 0 = true ∧
      polyEvalModP 5 2 3 (fun i => if i = 0 then 1 else 2) 1 = false := by
  decide

theorem polyEvalModP_five_isTwoSurjective :
    IsKSurjective (polyEvalModP 5 2 3) 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact polyEvalModP_isKSurjective (p := 5) (K := 2) (N := 3) (by decide)

/-- Trivial 1-bit static scheme storing a `BitString 3` directly in `3` cells of width `1`. -/
def directBitScheme : NonAdaptiveStaticScheme (BitString 3) (Fin 3) Bool 3 1 1 where
  encode d := boolToMem d
  cells q _ := q
  decode _ vals := vals 0 == 1#1

theorem directBitScheme_solves :
    directBitScheme.Solves id ∧ directBitScheme.toStaticScheme.DepthBounded 1 ∧
      directBitScheme.toStaticScheme.IsNonAdaptive 1 := by
  refine ⟨fun d q => ?_, directBitScheme.toStaticScheme_depthBounded,
    directBitScheme.toStaticScheme_isNonAdaptive⟩
  change memToBool (boolToMem d) q = d q
  rw [memToBool_boolToMem]

theorem directBitScheme_wordLocal_covers :
    ∃ G : Mem 3 1 → BitString 3, IsWordLocal G 1 ∧ Set.range id ⊆ Set.range G :=
  (exists_nonAdaptive_solves_iff_exists_wordLocal_covers (D := BitString 3) (Q := Fin 3)
    (A := Bool) (S := 3) (w := 1) (t := 1) (Or.inl (by decide)) id).mp
    ⟨directBitScheme, directBitScheme_solves.1⟩

/-- Non-trivial `t = 2, w = 1` quadratic-break witness with `K = 30 < 34 ≤ S` and `K < N = 100`
(`p = 101` prime, `4 * (log₂ 100 + 1) + 2 = 30 ≤ 30`), where `100 ≤ 3 * S` strictly beats the
`K`-surjectivity bound `S ≥ 30`. -/
theorem polyEvalModP_twoProbe_concrete_lb {S : ℕ}
    (P : NonAdaptiveStaticScheme (Fin 30 → ZMod 101) (Fin 100) Bool S 1 2)
    (hsol : P.Solves (polyEvalModP 101 30 100)) :
    100 ≤ 3 * S := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact polyEvalModP_twoProbe_quadratic_break_lb (by decide) P hsol (by decide)

/-- Non-trivial Siegel cell-sampling witness with `N = 100, K = 10, p = 101, r = 9`:
`100 * 8 ^ 2 < 10 * S ^ 2` forces `S ≥ 26`, which strictly beats both `r = 9` (the `hS` hypothesis)
and `K = 10` (`K`-surjectivity). -/
theorem polyEvalModP_siegel_concrete_lb {S : ℕ}
    (P : NonAdaptiveStaticScheme (Fin 10 → ZMod 101) (Fin 100) Bool S 1 2)
    (hsol : P.Solves (polyEvalModP 101 10 100)) (hS : 9 ≤ S) :
    100 * 8 ^ 2 < 10 * S ^ 2 := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact siegel_cell_sampling_pow_lb
    (polyEvalModP_isKSurjective (p := 101) (K := 10) (N := 100) (by decide))
    P hsol (r := 9) (by decide) hS (by decide)

/-- Non-trivial witness for `staticScheme_cell_sampling_lb_of_adaptiveCellCap` in the small-`(w, t)`
regime (`w = 1, t = 2, T = adaptiveCellCap 1 2 = 3, r = 10, K = 11, N = 10^6, p = 1000003`):
`10^6 * 8^3 < 11 * S^3` forces `S ≥ 360`, strictly beating `r = 10`, `K = 11`, and the pigeonhole
bound `log₂ |D| < 220 < 231`. -/
theorem polyEvalModP_adaptiveCellCap_concrete_lb {S : ℕ}
    (P : StaticScheme (Fin 11 → ZMod 1000003) (Fin 1000000) Bool S 1)
    (hsol : P.Solves (polyEvalModP 1000003 11 1000000)) (hdep : P.DepthBounded 2)
    (hS : 10 ≤ S) :
    360 ≤ S ∧ Fintype.card (Fin 11 → ZMod 1000003) < 2 ^ 220 := by
  have hp : Fact (Nat.Prime 1000003) := ⟨by norm_num1⟩
  have hlb := staticScheme_cell_sampling_lb_of_adaptiveCellCap
    (polyEvalModP_isKSurjective (p := 1000003) (K := 11) (N := 1000000) (by omega))
    P hsol hdep (r := 10) (by decide) hS (by omega)
  have hT : ProbeTree.adaptiveCellCap 1 2 = 3 := by decide
  rw [hT] at hlb
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hle : S ≤ 359 := by omega
    have hpow : S ^ 3 ≤ 359 ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  · rw [card_domain_polyEvalModP]
    have hbase : (1000003 : ℕ) < 2 ^ 20 := by omega
    calc 1000003 ^ 11 < (2 ^ 20) ^ 11 := Nat.pow_lt_pow_left hbase (by omega)
      _ = 2 ^ 220 := by rw [← pow_mul]

/-- 1-bit 2-to-1 multiplexer query on 3 bits (`if d 0 then d 2 else d 1`): requires reading cell `0`
adaptively to choose between cell `1` and cell `2` in 2 probes. -/
def adaptiveMuxProblem (d : BitString 3) (_ : Fin 1) : Bool :=
  if d 0 then d 2 else d 1

/-- Concrete genuinely adaptive depth-2 read-only `StaticScheme` solving `adaptiveMuxProblem` on
`S = 3` 1-bit cells (`adaptiveCellCap 1 2 = 3`). -/
def adaptiveMuxScheme : StaticScheme (BitString 3) (Fin 1) Bool 3 1 where
  encode d := boolToMem d
  query _ := ProbeTree.read 0 >>= fun v =>
    if v == 1#1 then (· == 1#1) <$> ProbeTree.read 2 else (· == 1#1) <$> ProbeTree.read 1

/-- Positive adaptive depth-2 solver witness: `adaptiveMuxScheme` is read-only, has depth at most
`2`, solves `adaptiveMuxProblem`, touches all `3 = adaptiveCellCap 1 2` cells across its branches,
and is strictly adaptive (`¬ adaptiveMuxScheme.IsNonAdaptive 2`). -/
theorem adaptiveMuxScheme_witness :
    adaptiveMuxScheme.Solves adaptiveMuxProblem ∧
      adaptiveMuxScheme.DepthBounded 2 ∧
      adaptiveMuxScheme.ReadOnly ∧
      (adaptiveMuxScheme.query 0).allPossibleCells.card = ProbeTree.adaptiveCellCap 1 2 ∧
      ¬ adaptiveMuxScheme.IsNonAdaptive 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d q
    cases h0 : d 0
    · simp only [StaticScheme.answer, adaptiveMuxScheme, adaptiveMuxProblem, ProbeTree.eval,
        boolToMem, h0, Bool.false_eq_true, ↓reduceIte, ProbeTree.run_bind, ProbeTree.run_read,
        show (BitVec.ofBool false == 1#1) = false by decide, ProbeTree.run_map]
      cases d 1 <;> decide
    · simp only [StaticScheme.answer, adaptiveMuxScheme, adaptiveMuxProblem, ProbeTree.eval,
        boolToMem, h0, ↓reduceIte, ProbeTree.run_bind, ProbeTree.run_read,
        show (BitVec.ofBool true == 1#1) = true by decide, ProbeTree.run_map]
      cases d 2 <;> decide
  · intro q
    refine (ProbeTree.depth_bind_le (ProbeTree.read 0) _ (d := 1) fun v => ?_).trans (by decide)
    split_ifs <;> simp
  · intro q
    change ∀ v : BitVec 1,
      (if v == 1#1 then (· == 1#1) <$> ProbeTree.read (S := 3) (w := 1) 2
        else (· == 1#1) <$> ProbeTree.read (S := 3) (w := 1) 1).IsReadOnly
    intro v
    split_ifs <;> exact ProbeTree.isReadOnly_map _ (ProbeTree.isReadOnly_read _)
  · decide
  · rintro hna
    obtain ⟨I, hIcard, hdep⟩ := hna 0
    have hnot_all : ¬ (∀ i : Fin 3, i ∈ I) := by
      intro hall
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ I := fun i _ => hall i
      have hcard : 3 ≤ I.card := by simpa using Finset.card_le_card hsub
      omega
    have hmiss : (0 : Fin 3) ∉ I ∨ (1 : Fin 3) ∉ I ∨ (2 : Fin 3) ∉ I := by
      by_contra h
      push Not at h
      refine hnot_all fun i => ?_
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    rcases hmiss with h0 | h1 | h2
    · have heq := hdep (x := boolToMem (fun i : Fin 3 => i = 2))
        (y := boolToMem (fun i : Fin 3 => i ≠ 1)) fun i hi => by
          fin_cases i
          · exact absurd hi h0
          · rfl
          · rfl
      have hfalse : (adaptiveMuxScheme.query 0).eval (boolToMem (fun i : Fin 3 => i = 2)) =
          false := by decide
      have htrue : (adaptiveMuxScheme.query 0).eval (boolToMem (fun i : Fin 3 => i ≠ 1)) =
          true := by decide
      dsimp only at heq
      rw [hfalse, htrue] at heq
      cases heq
    · have heq := hdep (x := boolToMem (fun _ : Fin 3 => false))
        (y := boolToMem (fun i : Fin 3 => i = 1)) fun i hi => by
          fin_cases i
          · rfl
          · exact absurd hi h1
          · rfl
      have hfalse : (adaptiveMuxScheme.query 0).eval (boolToMem (fun _ : Fin 3 => false)) =
          false := by decide
      have htrue : (adaptiveMuxScheme.query 0).eval (boolToMem (fun i : Fin 3 => i = 1)) =
          true := by decide
      dsimp only at heq
      rw [hfalse, htrue] at heq
      cases heq
    · have heq := hdep (x := boolToMem (fun i : Fin 3 => i = 0))
        (y := boolToMem (fun i : Fin 3 => i ≠ 1)) fun i hi => by
          fin_cases i
          · rfl
          · rfl
          · exact absurd hi h2
      have hfalse : (adaptiveMuxScheme.query 0).eval (boolToMem (fun i : Fin 3 => i = 0)) =
          false := by decide
      have htrue : (adaptiveMuxScheme.query 0).eval (boolToMem (fun i : Fin 3 => i ≠ 1)) =
          true := by decide
      dsimp only at heq
      rw [hfalse, htrue] at heq
      cases heq

/-- Degenerate-regime boundary witness for `staticScheme_cell_sampling_lb_of_adaptiveCellCap`:
at standard word size `2 ^ w = N` (`N = 1024, w = 10`) and `t = 2`,
`T = adaptiveCellCap 10 2 = 1025 > N`, so the hypotheses `T ≤ r ≤ S` and `r * w < K` already force
`S > N` and the inequality `N * (r + 1 - T) ^ T < K * S ^ T` purely by arithmetic without any
`StaticScheme` or `IsKSurjective` premise. -/
theorem adaptiveCellCap_degenerate_regime_trivial {S K r : ℕ}
    (hTr : ProbeTree.adaptiveCellCap 10 2 ≤ r) (hrS : r ≤ S) (hrw : r * 10 < K) :
    1024 < S ∧
      1024 * (r + 1 - ProbeTree.adaptiveCellCap 10 2) ^ ProbeTree.adaptiveCellCap 10 2 <
        K * S ^ ProbeTree.adaptiveCellCap 10 2 := by
  have hT : ProbeTree.adaptiveCellCap 10 2 = 1025 := by decide
  have hS1024 : 1024 < S := by omega
  have hSpos : 0 < S := by omega
  have hK : 1024 < K := by omega
  have hbase : r + 1 - ProbeTree.adaptiveCellCap 10 2 ≤ S := by omega
  refine ⟨hS1024, ?_⟩
  have hpow : (r + 1 - ProbeTree.adaptiveCellCap 10 2) ^ ProbeTree.adaptiveCellCap 10 2 ≤
      S ^ ProbeTree.adaptiveCellCap 10 2 := Nat.pow_le_pow_left hbase _
  have hpos : 0 < S ^ ProbeTree.adaptiveCellCap 10 2 := pow_pos hSpos _
  calc 1024 * (r + 1 - ProbeTree.adaptiveCellCap 10 2) ^ ProbeTree.adaptiveCellCap 10 2
      ≤ 1024 * S ^ ProbeTree.adaptiveCellCap 10 2 := Nat.mul_le_mul_left 1024 hpow
    _ < K * S ^ ProbeTree.adaptiveCellCap 10 2 := Nat.mul_lt_mul_of_pos_right hK hpos

end CslibFrontierTests.Computability.CellProbe.StaticLocalPRG
