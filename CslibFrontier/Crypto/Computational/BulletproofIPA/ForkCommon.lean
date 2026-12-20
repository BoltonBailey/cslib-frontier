/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Extract
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Shared Word-Level Forking and Vector-Relation Helpers for Bulletproofs IPA

Low-level shared definitions and lemmas used across `BulletproofIPA.Security`,
`BulletproofIPA.Concrete`, and `BulletproofIPA.MultiRoundSound`:

* `ipaDecompWordToVectorRel` and `isVectorRelation_ipaDecompWordToVectorRel`: flattening a
  word-level `IPABasisDecompWord` `(a, b, z)` into a `VectorRelWord` for `g ++ h ++ [u]`.
* `allFourSquaresDistinct`, `allFourSquaresDistinct_of_units`,
  `exists_units_of_allFourSquaresDistinct`, `four_distinct_sq_false_of_prime_le_seven`, and
  `allFourSquaresDistinct_false_of_le_seven`: decidable 4-challenge nonzero distinct-squares check
  and its `q ≤ 7` pigeonhole impossibility.
* `badFourPairs_units_le`, `badFourPairs_units_toReal_le`, and
  `sum_uniformUnits_four_prod_le`: uniform-unit `12 / (q - 1)` union and product bounds for
  4-fold colliding-squares challenges.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Crypto.Protocols.BulletproofIPA Cslib.Encoding Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal

/-! ### Flattening `IPABasisDecompWord` into `VectorRelWord` -/

/-- Convert an `IPABasisDecompWord` `(a, b, z)` for `IPAGens _ _ len` into a `VectorRelWord` for
the flattened generator vector `g ++ h ++ [u]` (`gCoeff = 0`, `coeffs = a ++ b ++ [z]`). -/
@[expose] def ipaDecompWordToVectorRel (r : IPABasisDecompWord) : VectorRelWord :=
  ⟨0, r.a ++ r.b ++ [r.z]⟩

private theorem ipaDecompWord_spec (F : PrimeOrderGroupFamily) {d : F.Desc} {m : ℕ}
    {vec : Fin (2 * m + 1) → F.Carrier d} {rel : DLRelation (F.ipaGensOfVec d m vec)}
    {relWord : IPABasisDecompWord} (hword : rel.coeffs.toWord = relWord) :
    relWord.a.length = m ∧ relWord.b.length = m ∧
      (∀ i : Fin m, (relWord.a ++ relWord.b ++ [relWord.z]).getD i.val 0 = (rel.coeffs.a i).val) ∧
      (∀ i : Fin m, (relWord.a ++ relWord.b ++ [relWord.z]).getD (m + i.val) 0 =
        (rel.coeffs.b i).val) ∧
      (relWord.a ++ relWord.b ++ [relWord.z]).getD (2 * m) 0 = rel.coeffs.z.val := by
  have ha : relWord.a.length = m := by rw [← hword, IPABasisDecomp.toWord, List.length_ofFn]
  have hb : relWord.b.length = m := by rw [← hword, IPABasisDecomp.toWord, List.length_ofFn]
  refine ⟨ha, hb, fun i => ?_, fun i => ?_, ?_⟩
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega), ← hword]
    simp [IPABasisDecomp.toWord]
  · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
      show m + i.val - relWord.a.length = i.val by omega,
      List.getD_append _ _ _ _ (by omega), ← hword]
    simp [IPABasisDecomp.toWord]
  · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
      show 2 * m - relWord.a.length = m by omega,
      List.getD_append_right _ _ _ _ (by omega), show m - relWord.b.length = 0 by omega, ← hword]
    simp [IPABasisDecomp.toWord]

private theorem ipaBasisCommit_ofVec_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (vec : Fin (2 * m + 1) → F.Carrier d)
    {rel : DLRelation (F.ipaGensOfVec d m vec)} {relWord : IPABasisDecompWord}
    (hword : rel.coeffs.toWord = relWord) :
    (∑ j : Fin (2 * m + 1),
      (((relWord.a ++ relWord.b ++ [relWord.z]).getD j.val 0 : ℕ) :
        ZMod (F.order d)) • vec j) =
      ipaBasisCommit (F.ipaGensOfVec d m vec) rel.coeffs := by
  obtain ⟨_, _, hga, hgb, hgz⟩ := F.ipaDecompWord_spec hword
  rw [Fin.sum_univ_castSucc]
  have hsum2m : (∑ j : Fin (2 * m),
      (((relWord.a ++ relWord.b ++ [relWord.z]).getD j.castSucc.val 0 : ℕ) :
        ZMod (F.order d)) • vec j.castSucc) =
      (∑ i : Fin m, rel.coeffs.a i • (F.ipaGensOfVec d m vec).g i) +
        (∑ i : Fin m, rel.coeffs.b i • (F.ipaGensOfVec d m vec).h i) := by
    rw [← Equiv.sum_comp (finCongr (show m + m = 2 * m by omega)), Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hvec : vec (Fin.cast (by omega) (Fin.castAdd m i)).castSucc =
          (F.ipaGensOfVec d m vec).g i := by
        simp only [ipaGensOfVec]
        congr 1
      change (((relWord.a ++ relWord.b ++ [relWord.z]).getD i.val 0 : ℕ) :
          ZMod (F.order d)) • vec (Fin.cast (by omega) (Fin.castAdd m i)).castSucc = _
      rw [hvec, hga i, ZMod.natCast_zmod_val]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hvec : vec (Fin.cast (by omega) (Fin.natAdd m i)).castSucc =
          (F.ipaGensOfVec d m vec).h i := by
        simp only [ipaGensOfVec]
        congr 1
      change (((relWord.a ++ relWord.b ++ [relWord.z]).getD (m + i.val) 0 : ℕ) :
          ZMod (F.order d)) • vec (Fin.cast (by omega) (Fin.natAdd m i)).castSucc = _
      rw [hvec, hgb i, ZMod.natCast_zmod_val]
  have hlast : (((relWord.a ++ relWord.b ++ [relWord.z]).getD (Fin.last (2 * m)).val 0 : ℕ) :
      ZMod (F.order d)) • vec (Fin.last (2 * m)) = rel.coeffs.z • (F.ipaGensOfVec d m vec).u := by
    simp only [Fin.val_last]
    rw [hgz, ZMod.natCast_zmod_val]
    rfl
  rw [hsum2m, hlast]
  rfl

/-- Any `DLRelation` over `F.ipaGensOfVec d m vec` flattens via `ipaDecompWordToVectorRel` to a
valid `IsVectorRelation d vec`. -/
theorem isVectorRelation_ipaDecompWordToVectorRel (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (vec : Fin (2 * m + 1) → F.Carrier d)
    {rel : DLRelation (F.ipaGensOfVec d m vec)} {relWord : IPABasisDecompWord}
    (hword : rel.coeffs.toWord = relWord) :
    F.IsVectorRelation d vec (ipaDecompWordToVectorRel relWord) := by
  obtain ⟨haLen, hbLen, hga, hgb, hgz⟩ := F.ipaDecompWord_spec hword
  refine ⟨?_, ?_, ?_⟩
  · simp [ipaDecompWordToVectorRel, haLen, hbLen]
    omega
  · right
    rcases rel.nontrivial with ⟨i, hi⟩ | ⟨i, hi⟩ | hz
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      simpa only [ipaDecompWordToVectorRel, hga i, ZMod.natCast_zmod_val] using hi
    · refine ⟨⟨m + i.val, by omega⟩, ?_⟩
      simpa only [ipaDecompWordToVectorRel, hgb i, ZMod.natCast_zmod_val] using hi
    · refine ⟨⟨2 * m, by omega⟩, ?_⟩
      simpa only [ipaDecompWordToVectorRel, hgz, ZMod.natCast_zmod_val] using hz
  · simp only [ipaDecompWordToVectorRel, Nat.cast_zero, zero_smul, zero_add]
    exact (F.ipaBasisCommit_ofVec_eq d m vec hword).trans rel.sum_eq_zero

/-! ### Nonzero distinct-square 4-challenge validation and `q ≤ 7` impossibility -/

/-- Pure Boolean test checking that `xs` has length `4`, all entries are nonzero modulo `q`, and
their squares modulo `q` are pairwise distinct. -/
@[expose] def allFourSquaresDistinct (q : ℕ) (xs : List ℕ) : Bool :=
  let s0 := (xs.getD 0 0 * xs.getD 0 0) % q
  let s1 := (xs.getD 1 0 * xs.getD 1 0) % q
  let s2 := (xs.getD 2 0 * xs.getD 2 0) % q
  let s3 := (xs.getD 3 0 * xs.getD 3 0) % q
  decide (xs.length = 4 ∧ s0 ≠ s1 ∧ s0 ≠ s2 ∧ s0 ≠ s3 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 ∧
    xs.getD 0 0 % q ≠ 0 ∧ xs.getD 1 0 % q ≠ 0 ∧ xs.getD 2 0 % q ≠ 0 ∧ xs.getD 3 0 % q ≠ 0)

/-- Any 4-tuple of units in `ZMod q` with pairwise distinct squares passes
`allFourSquaresDistinct`. -/
theorem allFourSquaresDistinct_of_units {q : ℕ} [NeZero q] (x : Fin 4 → (ZMod q)ˣ)
    (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) {xs : List ℕ} (hlen : xs.length = 4)
    (hch : ∀ j : Fin 4, (xs.getD j.val 0 : ZMod q) = (x j).val) :
    allFourSquaresDistinct q xs = true := by
  have hq1 : 1 < q := by
    have := NeZero.pos q; by_contra hle; have hqeq : q = 1 := by omega
    subst hqeq; exact hx (by decide : (0 : Fin 4) ≠ 1) (Subsingleton.elim _ _)
  have : Fact (1 < q) := ⟨hq1⟩
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hv (j : Fin 4) : xs.getD j.val 0 % q = (x j).val.val := by
    simpa [ZMod.val_natCast] using congrArg ZMod.val (hch j)
  have hnz (j : Fin 4) : xs.getD j.val 0 % q ≠ 0 := fun hmod => by
    have hz : ((x j).val : ZMod q) = 0 := by
      rw [← hch j, ← ZMod.natCast_mod, hmod, Nat.cast_zero]
    exact h10 (by simpa [hz] using (x j).val_inv.symm)
  have hsq (i j : Fin 4) (hij : i ≠ j) :
      (xs.getD i.val 0 * xs.getD i.val 0) % q ≠ (xs.getD j.val 0 * xs.getD j.val 0) % q := by
    rw [Nat.mul_mod (xs.getD i.val 0), hv i, ← ZMod.val_mul, ← sq,
      Nat.mul_mod (xs.getD j.val 0), hv j, ← ZMod.val_mul, ← sq]
    intro heq
    exact hx hij (ZMod.val_injective q heq)
  simpa only [allFourSquaresDistinct, decide_eq_true_eq] using
    ⟨hlen, hsq 0 1 (by decide), hsq 0 2 (by decide), hsq 0 3 (by decide),
      hsq 1 2 (by decide), hsq 1 3 (by decide), hsq 2 3 (by decide),
      hnz 0, hnz 1, hnz 2, hnz 3⟩

/-- Recover four units in `(ZMod q)ˣ` with pairwise distinct squares whenever
`allFourSquaresDistinct q xs = true`. -/
theorem exists_units_of_allFourSquaresDistinct {q : ℕ} [Fact q.Prime] {xs : List ℕ}
    (h : allFourSquaresDistinct q xs = true) :
    ∃ x : Fin 4 → (ZMod q)ˣ, (∀ j : Fin 4, (x j).val = (xs.getD j.val 0 : ZMod q)) ∧
      Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2 := by
  simp only [allFourSquaresDistinct, decide_eq_true_eq] at h
  rcases h with ⟨_, h01, h02, h03, h12, h13, h23, hz0, hz1, hz2, hz3⟩
  have hnz (j : Fin 4) : ((xs.getD j.val 0 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hmod := Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff (xs.getD j.val 0) q).mp h0)
    fin_cases j <;> contradiction
  let x : Fin 4 → (ZMod q)ˣ := fun j => Units.mk0 (xs.getD j.val 0 : ZMod q) (hnz j)
  refine ⟨x, fun j => rfl, fun i j hij heq => ?_⟩
  have hc : (xs.getD i.val 0 * xs.getD i.val 0) % q = (xs.getD j.val 0 * xs.getD j.val 0) % q := by
    simpa [x, sq, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod] using
      congrArg ZMod.val heq
  fin_cases i <;> fin_cases j <;> simp_all

/-- Pigeonhole bound: in any prime field `ZMod q` with `q ≤ 7`, every nonzero square lies in
`{1, 2, 4}`, so no four units can have pairwise distinct squares. -/
theorem four_distinct_sq_false_of_prime_le_seven {q : ℕ} (hq : q.Prime) (hq7 : q ≤ 7)
    (x : Fin 4 → (ZMod q)ˣ) (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) : False := by
  have : Fact q.Prime := ⟨hq⟩
  have hmem : ∀ u : (ZMod q)ˣ, u.val ^ 2 = 1 ∨ u.val ^ 2 = 2 ∨ u.val ^ 2 = 4 := by
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
      interval_cases q <;> first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | exact absurd hq (by decide)
    rcases hq_mem with rfl | rfl | rfl | rfl <;> decide +revert
  have hinj : Function.Injective (fun i : Fin 4 => (x i).val ^ 2) := fun i j hij =>
    by_contra fun hne => hx hne hij
  have hcard : 4 ≤ Fintype.card ({1, 2, 4} : Finset (ZMod q)) := by
    have hsub : (Finset.univ.image fun i : Fin 4 => (x i).val ^ 2) ⊆
        ({1, 2, 4} : Finset (ZMod q)) := fun _ hy => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      rcases hmem (x i) with h | h | h <;> simp [h]
    calc 4 = (Finset.univ : Finset (Fin 4)).card := by simp
      _ = (Finset.univ.image fun i : Fin 4 => (x i).val ^ 2).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ({1, 2, 4} : Finset (ZMod q)).card := Finset.card_le_card hsub
      _ = Fintype.card ({1, 2, 4} : Finset (ZMod q)) := (Fintype.card_coe _).symm
  have h3 : Fintype.card ({1, 2, 4} : Finset (ZMod q)) ≤ 3 :=
    (Fintype.card_coe _).symm ▸ Finset.card_le_three
  omega

/-- For any prime `q ≤ 7`, `allFourSquaresDistinct q xs` is identically `false`. -/
theorem allFourSquaresDistinct_false_of_le_seven {q : ℕ} (hp : q.Prime) (hq7 : q ≤ 7)
    (xs : List ℕ) : allFourSquaresDistinct q xs = false := by
  have : Fact q.Prime := ⟨hp⟩
  by_contra h
  obtain ⟨x, -, hx⟩ := exists_units_of_allFourSquaresDistinct (Bool.eq_true_of_not_eq_false h)
  exact four_distinct_sq_false_of_prime_le_seven hp hq7 x hx

/-! ### `12 / (q - 1)` colliding-squares union bound -/

private theorem badPair_uniformUnits_le (q : ℕ) [Fact q.Prime] (a : (ZMod q)ˣ) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun b =>
      PMF.pure (decide (a.val ^ 2 = b.val ^ 2))) true ≤
      (2 : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞) := by
  classical
  let s : Finset (ZMod q)ˣ := {a, -a}
  rw [show ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun b =>
      PMF.pure (decide (a.val ^ 2 = b.val ^ 2))) =
      (PMF.uniformOfFintype (ZMod q)ˣ).map (fun b => decide (a.val ^ 2 = b.val ^ 2)) from
    PMF.bind_pure_comp _ _]
  have hle := Probability.PMF.map_true_le_sum (PMF.uniformOfFintype (ZMod q)ˣ) s
    (E := fun b => decide (a.val ^ 2 = b.val ^ 2)) (F := fun u b => decide (u = b))
    fun b _ hb => by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (of_decide_eq_true hb).symm with h | h
      · exact ⟨a, by simp [s], decide_eq_true (Units.ext h).symm⟩
      · exact ⟨-a, by simp [s], decide_eq_true (Units.ext h).symm⟩
  refine hle.trans ?_
  simp only [← PMF.bind_pure_comp, Function.comp_def,
    Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true,
    ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_le_two) zero_le

open Classical in
private theorem badFourPairs_map_uniform_le (q : ℕ) [Fact q.Prime] :
    ((PMF.uniformOfFintype (Fin 4 → (ZMod q)ˣ)).map (fun f => decide (¬ Pairwise
      fun i j : Fin 4 => (f i).val ^ 2 ≠ (f j).val ^ 2))) true ≤
      (12 : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞) := by
  classical
  let P := PMF.uniformOfFintype (Fin 4 → (ZMod q)ˣ)
  let s : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2
  have hs : s.card = 6 := by decide
  have hunion := Probability.PMF.map_true_le_sum P s
    (E := fun f => decide (¬ Pairwise fun i j : Fin 4 => (f i).val ^ 2 ≠ (f j).val ^ 2))
    (F := fun p f => decide ((f p.1).val ^ 2 = (f p.2).val ^ 2)) fun f _ hf => by
      simp only [decide_eq_true_eq, Pairwise, not_forall, not_not] at hf
      obtain ⟨i, j, hij, heq⟩ := hf
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, decide_eq_true heq⟩
      · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, decide_eq_true heq.symm⟩
  calc (P.map (fun f => decide (¬ Pairwise fun i j : Fin 4 =>
        (f i).val ^ 2 ≠ (f j).val ^ 2))) true
      ≤ ∑ p ∈ s, (P.map (fun f => decide ((f p.1).val ^ 2 = (f p.2).val ^ 2))) true := hunion
    _ ≤ ∑ _p ∈ s, (2 : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞) := Finset.sum_le_sum fun p hp => by
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
        let emb : Bool ↪ Fin 4 := ⟨fun b => bif b then p.1 else p.2, fun b1 b2 h => by
          cases b1 <;> cases b2 <;> simp_all⟩
        have hmarg : (P.map (fun f => decide ((f p.1).val ^ 2 = (f p.2).val ^ 2))) =
            ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun a =>
              (PMF.uniformOfFintype (ZMod q)ˣ).bind fun b =>
                PMF.pure (decide (a.val ^ 2 = b.val ^ 2))) := by
          calc (P.map (fun f => decide ((f p.1).val ^ 2 = (f p.2).val ^ 2)))
              = (P.map (fun f u => f (emb u))).map fun g =>
                  decide ((g true).val ^ 2 = (g false).val ^ 2) := by
                rw [PMF.map_comp]; rfl
            _ = (PMF.uniformOfFintype ((ZMod q)ˣ × (ZMod q)ˣ)).map fun p =>
                  decide (p.1.val ^ 2 = p.2.val ^ 2) := by
                rw [Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb,
                  ← Probability.PMF.uniformOfFintype_map_equiv
                    ((Equiv.boolArrowEquivProd _).trans (Equiv.prodComm _ _)), PMF.map_comp]
                rfl
            _ = _ := by
                rw [← Probability.PMF.uniformOfFintype_prod, ← PMF.bind_pure_comp, PMF.bind_bind]
                simp only [PMF.bind_map, Function.comp_def]
        rw [hmarg]
        exact Probability.PMF.bind_apply_le_on_support _ fun a _ => badPair_uniformUnits_le q a
    _ = (12 : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞) := by
        simp [hs, mul_div_assoc', show (6 : ℝ≥0∞) * 2 = 12 by norm_num]

open Classical in
/-- Union bound over four uniform unit challenges `(ZMod q)ˣ`: the probability of two distinct
indices having equal squares is at most `12 / (q - 1)` in `ℝ≥0∞`. -/
theorem badFourPairs_units_le (q : ℕ) [Fact q.Prime] :
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x3 =>
      PMF.pure (decide (¬ Pairwise fun i j : Fin 4 =>
        ((![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2)))) true ≤
      (12 : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞) := by
  rw [← Probability.PMF.bind_uniformOfFintype_fin_four]
  have hvec : ∀ f : Fin 4 → (ZMod q)ˣ, ![f 0, f 1, f 2, f 3] = f := fun f => by
    ext i; fin_cases i <;> rfl
  simp_rw [hvec]
  rw [show ((PMF.uniformOfFintype (Fin 4 → (ZMod q)ˣ)).bind fun f => PMF.pure (decide (¬ Pairwise
      fun i j : Fin 4 => (f i).val ^ 2 ≠ (f j).val ^ 2))) =
      (PMF.uniformOfFintype (Fin 4 → (ZMod q)ˣ)).map (fun f => decide (¬ Pairwise
      fun i j : Fin 4 => (f i).val ^ 2 ≠ (f j).val ^ 2)) from PMF.bind_pure_comp _ _]
  exact badFourPairs_map_uniform_le q

open Classical in
/-- Real-valued union bound over uniform 4-tuples in `(ZMod q)ˣ` for colliding squares. -/
theorem badFourPairs_units_toReal_le (q : ℕ) [Fact q.Prime] :
    (∑ f : Fin 4 → (ZMod q)ˣ,
      ((Probability.PMF.uniformOfFintype (Fin 4 → (ZMod q)ˣ)) f).toReal *
        if Pairwise (fun i j : Fin 4 => (f i : ZMod q) ^ 2 ≠ (f j : ZMod q) ^ 2)
        then (0 : ℝ) else 1) ≤ 12 / ((q : ℝ) - 1) := by
  have hq1 : (q - 1 : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : Nat.Prime q).one_lt
  have htop : (12 : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.coe_ne_top (Nat.cast_ne_zero.mpr hq1)
  have henn := ENNReal.toReal_mono htop (badFourPairs_map_uniform_le q)
  ennreal_to_real at henn
  rw [Nat.cast_sub (Fact.out : Nat.Prime q).one_lt.le, Nat.cast_one] at henn
  have hsum : (∑ f : Fin 4 → (ZMod q)ˣ,
      ((Probability.PMF.uniformOfFintype (Fin 4 → (ZMod q)ˣ)) f).toReal *
        if Pairwise (fun i j : Fin 4 => (f i : ZMod q) ^ 2 ≠ (f j : ZMod q) ^ 2)
        then (0 : ℝ) else 1) =
      ((Probability.PMF.uniformOfFintype (Fin 4 → (ZMod q)ˣ)).map (fun f => decide (¬ Pairwise
        fun i j : Fin 4 => (f i : ZMod q) ^ 2 ≠ (f j : ZMod q) ^ 2)) true).toReal := by
    rw [← PMF.bind_pure_comp, Probability.PMF.bind_apply_toReal_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun f _ => congrArg (_ * ·) ?_
    by_cases hp : Pairwise fun i j : Fin 4 => (f i : ZMod q) ^ 2 ≠ (f j : ZMod q) ^ 2
    · simp only [Function.comp_apply, hp, ↓reduceIte, not_true_eq_false, decide_false,
        PMF.pure_apply, Bool.true_eq_false, ENNReal.toReal_zero]
    · simp only [Function.comp_apply, hp, ↓reduceIte, not_false_eq_true, decide_true,
        PMF.pure_apply_self, ENNReal.toReal_one]
  exact hsum ▸ henn

open Classical in
/-- Lift a distinct-squares pointwise bound on `4`-products of `PMF Bool` unit-challenge
scores to a mapped-uniform `4`-tuple kernel expectation plus `12 / (q - 1)`. -/
theorem sum_uniformUnits_four_prod_le (q : ℕ) [Fact q.Prime]
    (br : (ZMod q)ˣ → PMF Bool) (K : (Fin 4 → ZMod q) → PMF Bool)
    (hK : ∀ f : Fin 4 → (ZMod q)ˣ,
      Pairwise (fun i j : Fin 4 => (f i : ZMod q) ^ 2 ≠ (f j : ZMod q) ^ 2) →
      (∏ i : Fin 4, ((br (f i)) true).toReal) ≤ (K (fun i => (f i : ZMod q)) true).toReal) :
    (∑ f : Fin 4 → (ZMod q)ˣ,
      ((Probability.PMF.uniformOfFintype (Fin 4 → (ZMod q)ˣ)) f).toReal *
        ∏ i : Fin 4, ((br (f i)) true).toReal) ≤
      ((((Probability.PMF.uniformOfFintype (Fin 4 → (ZMod q)ˣ)).map
        fun f i => (f i : ZMod q)).bind K) true).toReal + 12 / ((q : ℝ) - 1) := by
  rw [PMF.bind_map, Probability.PMF.bind_apply_toReal_tsum, tsum_fintype]
  have m1 : ∀ {x y : ℝ}, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 :=
    fun hx hy0 hy1 => (mul_le_of_le_one_left hy0 hx).trans hy1
  have hb (x : (ZMod q)ˣ) : 0 ≤ (br x true).toReal ∧ (br x true).toReal ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ true⟩
  have hsplit (f : Fin 4 → (ZMod q)ˣ) : (∏ i : Fin 4, (br (f i) true).toReal) ≤
      (K (fun i => (f i : ZMod q)) true).toReal +
        if Pairwise (fun i j : Fin 4 => (f i : ZMod q) ^ 2 ≠ (f j : ZMod q) ^ 2)
        then 0 else 1 := by
    by_cases hsq : Pairwise fun i j : Fin 4 => (f i : ZMod q) ^ 2 ≠ (f j : ZMod q) ^ 2
    · simpa [hsq] using hK f hsq
    · simp only [hsq, ↓reduceIte]
      have h1 : (∏ i : Fin 4, (br (f i) true).toReal) ≤ 1 := by
        rw [Fin.prod_univ_four]
        exact m1 (m1 (m1 (hb _).2 (hb _).1 (hb _).2) (hb _).1 (hb _).2) (hb _).1 (hb _).2
      exact le_add_of_nonneg_of_le ENNReal.toReal_nonneg h1
  refine (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hsplit f)
    ENNReal.toReal_nonneg).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add le_rfl (badFourPairs_units_toReal_le q)

end Cslib.Crypto.PrimeOrderGroupFamily
