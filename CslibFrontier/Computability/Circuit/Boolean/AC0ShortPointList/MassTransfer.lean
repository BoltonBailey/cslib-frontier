/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import CslibFrontier.Logics.Propositional.Resolution.Restrict
public import Mathlib.Basic.ENNReal.Real
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restriction Transfer via Expected CNF Mass

This module formalizes restriction transfer without clause-count loss via expected CNF mass
([Li and Zhong][LiZhong2026], `TR26-261` / `arXiv:2610.27127`; [Chukhin et al.][Chukhin2026],
`TR26-248`):

1. **Signed width-`b` CNF mass (`cnfMass`)**: for `f : BitString m → ℝ`, `cnfMass b f : ℝ≥0∞` is
   the infimum of `ENNReal.ofReal (∑ i, |c i|)` over all exact expansions
   `f = ∑ i, c i · 1_{J_i}` where each `J_i` is a width-`b` CNF (and `⊤` when no such expansion
   exists, such as at `b = 0` for non-constant `f`).
2. **Product random restrictions (`Cslib.BitString.rpWeight`)**: each coordinate `i : Fin m` is
   independently left free (`none`) with probability `p`, fixed to `false` with probability
   `(1 - p) / 2`, or fixed to `true` with probability `(1 - p) / 2`.
3. **Expected CNF Mass Bound (`expect_cnfMass_restrict_le_one`)**:
   for every width-`k` CNF `H` on `Fin m` (`1 ≤ b ≤ k`) and `p ∈ [0, 1)` satisfying
   `∑_{b < j ≤ k} C(k, j) · (2p / (1 - p)) ^ j ≤ 1` (in particular, `p ≤ b / (64 * k)`),
   `∑ ρ, ENNReal.ofReal (rpWeight p ρ) * cnfMass b (cnfInd (H.restrictBy ρ)) ≤ 1`.
   The proof is a direct induction on `H.length`: peeling one clause `C` drops the expected mass
   by `((1 - p) / 2) ^ r · (1 - ∑_{j > b} C(r, j) (2p / (1 - p)) ^ j) · E[Mass_b((H'|_{¬C})|_ρ)]`,
   which is nonnegative, with zero dependence on the number of clauses in `H`.
4. **Circuit-wire conversion (`exists_cnf_of_wire_depth_le`)**: after `Hastad.Sharp` switches every
   gate of AND/OR-depth `≤ d - 2` to `s`-shallow, every argument wire of a depth-`d` top gate
   computes either a width-`s` CNF `H` or its negation `¬H`.

## Main definitions

* `Cslib.Circuits.Boolean.AC0ShortPointList.cnfInd`: `{0, 1}`-valued real indicator of a CNF.
* `Cslib.Circuits.Boolean.AC0ShortPointList.cnfMass`: signed `ℓ₁` mass `Mass_b(f)` over exact
  expansions into width-`b` CNFs.

## Main results

* `Cslib.Circuits.Boolean.AC0ShortPointList.expect_cnfMass_restrict_le_one`: expected
  width-`b` CNF mass bound under random restrictions (`𝔼_{ρ ~ R_p}[Mass_b(H|_ρ)] ≤ 1`).
* `Cslib.Circuits.Boolean.AC0ShortPointList.expect_cnfMass_restrict_le_one_of_le`: specialization
  to `p ≤ b / (64 * k)`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.abs_sum_mul_le_cnfMass_mul`: bounding signed inner
  products `|∑ x, g x * f x|` by `cnfMass b f` times the maximum width-`b` CNF correlation of `g`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.exists_cnf_of_wire_depth_le`: converting every argument
  wire of a top gate (above `s`-shallow gates) into a width-`s` CNF up to polarity.

## References

* [X. Li, Y. Zhong, *Short Point Lists for CNFs and Stronger Constant-Depth Circuit
  Hardness*][LiZhong2026]
* [N. Chukhin, X. Li, I. Mihajlin, Y. Zhong, *Breaking the Parity Barrier for Constant-Depth
  Circuits*][Chukhin2026]
-/

public section

namespace Cslib.Circuits.Boolean.AC0ShortPointList

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Finset
open scoped ENNReal

/-! ### Signed width-`b` CNF mass `Mass_b` -/

/-- `{0, 1}`-valued real indicator of a CNF `H`. -/
@[expose] def cnfInd {m : ℕ} (H : CNF (Fin m)) (x : BitString m) : ℝ :=
  if H.eval x = true then 1 else 0

private def HasCnfMassLe {m : ℕ} (b : ℕ) (f : BitString m → ℝ) (M : ℝ) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℝ) (J : Fin r → CNF (Fin m)),
    (∀ i, ∀ cl ∈ J i, cl.length ≤ b) ∧
    (∑ i : Fin r, |c i|) ≤ M ∧
    ∀ x : BitString m, f x = ∑ i : Fin r, c i * cnfInd (J i) x

/-- Signed `ℓ₁` mass `Mass_b(f)` of a real function `f : BitString m → ℝ` over exact expansions
into width-`b` CNFs, valued in `ℝ≥0∞` ([Li and Zhong][LiZhong2026], [Chukhin et al.][Chukhin2026]).

When `f` admits no exact expansion into width-`b` CNFs (for example, at `b = 0` when `f` is
non-constant), the infimum is empty and equals `⊤`. For `1 ≤ b`, every function admits a
point-CNF expansion, so `cnfMass b f ≠ ⊤` (`cnfMass_ne_top`). -/
noncomputable def cnfMass {m : ℕ} (b : ℕ) (f : BitString m → ℝ) : ℝ≥0∞ :=
  ⨅ (M : ℝ) (_ : HasCnfMassLe b f M), ENNReal.ofReal M

private theorem hasCnfMassLe_nonempty {m b : ℕ} (hb : 1 ≤ b) (f : BitString m → ℝ) :
    {M : ℝ | HasCnfMassLe b f M}.Nonempty := by
  let pt (a : BitString m) : CNF (Fin m) := (List.finRange m).map fun i => [(i, a i)]
  have heval (a x : BitString m) : (pt a).eval x = decide (x = a) := by
    rw [Bool.eq_iff_iff]
    simp [pt, CNF.eval_map_eq_true_iff, funext_iff]
  let e := (Fintype.equivFin (BitString m)).symm
  refine ⟨∑ i, |f (e i)|, _, fun i => f (e i), fun i => pt (e i), fun _ _ hcl => ?_, le_rfl,
    fun x => ?_⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hcl
    simpa using hb
  · have hiff (i : Fin (Fintype.card (BitString m))) : x = e i ↔ i = e.symm x := by
      rw [eq_comm, ← Equiv.eq_symm_apply]
    simp [cnfInd, heval, hiff]

theorem cnfMass_ne_top {m b : ℕ} (hb : 1 ≤ b) (f : BitString m → ℝ) : cnfMass b f ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hasCnfMassLe_nonempty hb f
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le M hM)

theorem cnfMass_le_of_decomp {m b r : ℕ} {f : BitString m → ℝ} {c : Fin r → ℝ}
    {J : Fin r → CNF (Fin m)} (hJ : ∀ i, ∀ cl ∈ J i, cl.length ≤ b)
    (hf : ∀ x : BitString m, f x = ∑ i : Fin r, c i * cnfInd (J i) x) :
    cnfMass b f ≤ ENNReal.ofReal (∑ i : Fin r, |c i|) :=
  iInf₂_le _ ⟨r, c, J, hJ, le_rfl, hf⟩

/-- Lower bound on `cnfMass b f`: if every exact width-`b` CNF expansion of `f` has `ℓ₁` weight at
least `L`, then `L ≤ cnfMass b f`. In particular, if no such expansion exists, `cnfMass b f = ⊤`. -/
theorem le_cnfMass {m b : ℕ} {f : BitString m → ℝ} {L : ℝ≥0∞}
    (hL : ∀ (r : ℕ) (c : Fin r → ℝ) (J : Fin r → CNF (Fin m)),
      (∀ i, ∀ cl ∈ J i, cl.length ≤ b) →
      (∀ x : BitString m, f x = ∑ i : Fin r, c i * cnfInd (J i) x) →
      L ≤ ENNReal.ofReal (∑ i : Fin r, |c i|)) :
    L ≤ cnfMass b f :=
  le_iInf₂ fun _ ⟨r, c, J, hJ, hsum, hf⟩ => (hL r c J hJ hf).trans (ENNReal.ofReal_le_ofReal hsum)

theorem cnfMass_zero {m b : ℕ} : cnfMass b (fun _ : BitString m => (0 : ℝ)) = 0 :=
  le_antisymm (by
    simpa using cnfMass_le_of_decomp (b := b) (r := 0) (f := fun _ : BitString m => (0 : ℝ))
      (c := Fin.elim0) (J := Fin.elim0) (fun i => i.elim0) (fun _ => by simp)) zero_le

theorem cnfMass_widthCNF_le_one {m b : ℕ} {H : CNF (Fin m)} (hH : ∀ c ∈ H, c.length ≤ b) :
    cnfMass b (cnfInd H) ≤ 1 := by
  simpa using cnfMass_le_of_decomp (b := b) (r := 1) (f := cnfInd H) (c := fun _ => (1 : ℝ))
    (J := fun _ => H) (fun _ => hH) (fun _ => by simp)

theorem cnfMass_sub_le {m b : ℕ} (f₁ f₂ : BitString m → ℝ) :
    cnfMass b (fun x => f₁ x - f₂ x) ≤ cnfMass b f₁ + cnfMass b f₂ := by
  unfold cnfMass
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun M₂ ⟨r₂, c₂, J₂, hJ₂, hM₂', hf₂⟩ =>
    le_iInf₂ fun M₁ ⟨r₁, c₁, J₁, hJ₁, hM₁', hf₁⟩ =>
    (cnfMass_le_of_decomp (c := Fin.append c₁ (fun i => -c₂ i)) (J := Fin.append J₁ J₂)
      (Fin.addCases (fun i₁ => by simpa [Fin.append_left] using hJ₁ i₁)
        (fun i₂ => by simpa [Fin.append_right] using hJ₂ i₂))
      (fun x => by
        simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hf₁ x, hf₂ x, sub_eq_add_neg,
          Finset.sum_neg_distrib])).trans <|
      (ENNReal.ofReal_le_ofReal (by
        simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, abs_neg]
        linarith)).trans ENNReal.ofReal_add_le

theorem cnfMass_mul_cnfInd_le {m b : ℕ} {H : CNF (Fin m)}
    (hH : ∀ c ∈ H, c.length ≤ b) (f : BitString m → ℝ) :
    cnfMass b (fun x => cnfInd H x * f x) ≤ cnfMass b f :=
  le_iInf₂ fun _ ⟨r, c, J, hJ, hsum, hf⟩ =>
    (cnfMass_le_of_decomp (r := r) (c := c) (J := fun i => H ++ J i)
      (fun i cl hcl => (List.mem_append.1 hcl).elim (hH cl) (hJ i cl)) fun x => by
        rw [hf x, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [cnfInd, CNF.eval_append, Bool.and_eq_true]
        grind).trans (ENNReal.ofReal_le_ofReal hsum)

/-- Bounding the signed correlation `|∑ x, g x * f x|` by `cnfMass b f` times any uniform bound `κ`
over width-`b` CNFs. -/
theorem abs_sum_mul_le_cnfMass_mul {m b : ℕ} (hb : 1 ≤ b) (g f : BitString m → ℝ) {κ : ℝ}
    (hκ : ∀ H : CNF (Fin m), (∀ c ∈ H, c.length ≤ b) → |∑ x : BitString m, g x * cnfInd H x| ≤ κ) :
    ENNReal.ofReal |∑ x : BitString m, g x * f x| ≤ cnfMass b f * ENNReal.ofReal κ := by
  have hbound {r : ℕ} {c : Fin r → ℝ} {J : Fin r → CNF (Fin m)} {M : ℝ}
      (hJ : ∀ i, ∀ cl ∈ J i, cl.length ≤ b) (hsum : (∑ i, |c i|) ≤ M)
      (hf : ∀ x, f x = ∑ i, c i * cnfInd (J i) x) (hκ_nn : 0 ≤ κ) :
      |∑ x, g x * f x| ≤ M * κ := by
    rw [show ∑ x, g x * f x = ∑ i, c i * ∑ x, g x * cnfInd (J i) x by
      simp_rw [hf, Finset.mul_sum, mul_left_comm (g _)]
      rw [Finset.sum_comm]]
    refine (abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum fun i _ => (abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hκ (J i) (hJ i)) (abs_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum hκ_nn
  have hκ_nn : 0 ≤ κ := (abs_nonneg _).trans (hκ [] fun _ h => by simp at h)
  rcases hκ_nn.eq_or_lt with rfl | hκ_pos
  · obtain ⟨_, _, _, _, hJ, hsum, hf⟩ := hasCnfMassLe_nonempty hb f
    have h0 : ∑ x, g x * f x = 0 := by simpa using hbound hJ hsum hf le_rfl
    simp [h0]
  · rw [← ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hκ_pos).ne' ENNReal.ofReal_ne_top]
    refine le_iInf₂ fun M ⟨_, _, _, hJ, hsum, hf⟩ => ?_
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hκ_pos).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hsum)]
    exact ENNReal.ofReal_le_ofReal (hbound hJ hsum hf hκ_pos.le)

/-! ### Chukhin's Expected CNF Mass Bound -/

/-- Exact `R_p`-weight on `S` of restrictions that avoid satisfying polarities `val : S → Bool`
while leaving strictly more than `b` coordinates of `S` free. -/
private theorem sum_rpCoordWeight_wide_eq {m b : ℕ} (p : ℝ) (S : Finset (Fin m))
    (val : S → Bool) :
    ∑ ρS ∈ univ.filter (fun ρS : S → Option Bool =>
        (∀ i : S, ρS i ≠ some (val i)) ∧ b < #(univ.filter fun i : S => ρS i = none)),
      ∏ i : S, rpCoordWeight p (ρS i) =
    ∑ j ∈ Ioc b #S, ((#S).choose j : ℝ) * p ^ j * ((1 - p) / 2) ^ (#S - j) := by
  let toSet (ρS : S → Option Bool) : Finset S := univ.filter fun i : S => ρS i = none
  let fromSet (W : Finset S) : S → Option Bool := fun i => if i ∈ W then none else some (!(val i))
  have hts (W : Finset S) : toSet (fromSet W) = W := by
    ext i
    by_cases hi : i ∈ W <;> simp [toSet, fromSet, hi]
  have hbij : ∑ ρS ∈ univ.filter (fun ρS : S → Option Bool =>
        (∀ i : S, ρS i ≠ some (val i)) ∧ b < #(toSet ρS)),
        ∏ i : S, rpCoordWeight p (ρS i) =
      ∑ W ∈ (univ : Finset (Finset S)).filter (fun W => b < #W),
        p ^ #W * ((1 - p) / 2) ^ (#S - #W) :=
    sum_nbij' toSet fromSet
      (fun _ hρ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hρ).2.2⟩)
      (fun W hW => mem_filter.2 ⟨mem_univ _, fun i => by
          dsimp only [fromSet]
          split_ifs <;> cases val i <;> simp,
        by simpa only [hts] using (mem_filter.1 hW).2⟩)
      (fun ρ hρ => funext fun i => by
        have := (mem_filter.1 hρ).2.1 i
        rcases h : ρ i with _ | (_ | _) <;> cases hval : val i <;> simp_all [fromSet, toSet])
      (fun W _ => hts W)
      (fun ρ _ => by
        rw [← prod_mul_prod_compl (toSet ρ),
          prod_congr rfl (g := fun _ => p) fun i hi => by simp [(mem_filter.1 hi).2, rpCoordWeight],
          prod_const,
          prod_congr rfl (g := fun _ => (1 - p) / 2) fun i hi => by
            have : ρ i ≠ none := by simpa [toSet] using hi
            cases h : ρ i <;> simp_all [rpCoordWeight],
          prod_const, card_compl, Fintype.card_coe])
  rw [hbij, ← sum_fiberwise_of_maps_to (g := Finset.card) (t := Ioc b #S)
    (fun W hW => mem_Ioc.2 ⟨(mem_filter.1 hW).2, (card_le_univ W).trans (by simp)⟩)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_congr rfl fun _ hW => by rw [(mem_filter.1 hW).2], sum_const,
    show ((univ.filter fun W : Finset S => b < #W).filter fun W => #W = j) =
        powersetCard j univ by
      ext W
      have := (mem_Ioc.1 hj).1
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      grind,
    card_powersetCard, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_assoc]

/-- Pointwise single-clause peeling bound for a non-tautological clause `C` with variable set `S`
and unique polarities `val : S → Bool`. -/
private theorem cnfMass_cons_restrictBy_le {m b : ℕ} (hb : 1 ≤ b) (C : Clause (Fin m))
    (H' : CNF (Fin m)) (S : Finset (Fin m)) (val : S → Bool)
    (hval_mem : ∀ i : S, (i.val, val i) ∈ C)
    (hval_uniq : ∀ l ∈ C, ∃ hi : l.1 ∈ S, l.2 = val ⟨l.1, hi⟩)
    (comb : (S → Option Bool) → PartialAssignment (Fin m))
    (hcomb : ∀ σS (i : S), comb σS i.val = σS i)
    (hcomb_out : ∀ σ₁ σ₂ j, j ∉ S → comb σ₁ j = comb σ₂ j)
    (ρS : S → Option Bool) :
    cnfMass b (cnfInd (CNF.restrictBy (C :: H') (comb ρS))) ≤
      if ρS = fun i => some (!(val i)) then 0
      else if (∀ i : S, ρS i ≠ some (val i)) ∧ b < #(univ.filter fun i : S => ρS i = none) then
        cnfMass b (cnfInd (H'.restrictBy (comb ρS))) +
          cnfMass b (cnfInd (H'.restrictBy (comb fun i => some (!(val i)))))
      else cnfMass b (cnfInd (H'.restrictBy (comb ρS))) := by
  have hC_eval (σS : S → Option Bool) (x : BitString m) :
      C.eval ((comb σS).fill x) = true ↔ ∃ i : S, (σS i).getD (x i.val) = val i := by
    rw [Clause.eval_eq_true_iff]
    exact ⟨fun ⟨l, hlc, hxl⟩ =>
        let ⟨hi, hv⟩ := hval_uniq l hlc
        ⟨⟨l.1, hi⟩, by
          simp only [PartialAssignment.fill, hcomb σS ⟨l.1, hi⟩] at hxl
          exact hv ▸ hxl⟩,
      fun ⟨i, hi⟩ =>
        ⟨(i.val, val i), hval_mem i, by simpa [PartialAssignment.fill, hcomb] using hi⟩⟩
  have hget (hsat : ∀ i : S, ρS i ≠ some (val i)) (x : BitString m) (i : S) :
      (ρS i).getD (x i.val) = val i ↔ ρS i = none ∧ x i.val = val i := by
    have := hsat i
    cases h : ρS i <;> simp_all
  split_ifs with hfals hwide
  · subst hfals
    rw [show cnfInd (CNF.restrictBy (C :: H') (comb _)) = fun _ => 0 from funext fun x => by
      have : C.eval ((comb fun i => some (!(val i))).fill x) = false := by
        simp [Bool.eq_false_iff, hC_eval]
      simp [cnfInd, CNF.eval_restrictBy_fill, CNF.eval_cons, this], cnfMass_zero]
  · let negC : CNF (Fin m) :=
      (univ.filter fun i : S => ρS i = none).toList.map fun i => [(i.val, !(val i))]
    have hneg_iff (x : BitString m) :
        negC.eval x = true ↔ ∀ i : S, ρS i = none → x i.val = !(val i) := by
      simp [negC, CNF.eval_map_eq_true_iff]
    have hC_iff (x : BitString m) : C.eval ((comb ρS).fill x) = false ↔ negC.eval x = true := by
      simp only [Bool.eq_false_iff, ne_eq, hC_eval, hget hwide.1, hneg_iff, not_exists, not_and]
      exact forall_congr' fun i => imp_congr_right fun _ => by
        cases x i.val <;> cases val i <;> simp
    have hfill_neg (x : BitString m) (hneg : negC.eval x = true) :
        (comb ρS).fill x = (comb fun i => some (!(val i))).fill x := funext fun j => by
      by_cases hj : j ∈ S
      · have := hwide.1 ⟨j, hj⟩
        have := (hneg_iff x).1 hneg ⟨j, hj⟩
        rcases h : ρS ⟨j, hj⟩ with _ | (_ | _) <;> cases hval : val ⟨j, hj⟩ <;>
          simp_all [PartialAssignment.fill]
      · simp only [PartialAssignment.fill, hcomb_out ρS (fun i => some (!(val i))) j hj]
    rw [show cnfInd (CNF.restrictBy (C :: H') (comb ρS)) =
        fun x => cnfInd (H'.restrictBy (comb ρS)) x -
          cnfInd negC x * cnfInd (H'.restrictBy (comb fun i => some (!(val i)))) x from
        funext fun x => by
      by_cases hneg : negC.eval x = true
      · rw [cnfInd, CNF.eval_restrictBy_fill, CNF.eval_cons, (hC_iff x).2 hneg, Bool.false_and]
        simp [cnfInd, CNF.eval_restrictBy_fill, hfill_neg x hneg, hneg]
      · have hct : C.eval ((comb ρS).fill x) = true :=
          Bool.eq_true_of_not_eq_false fun hc => hneg ((hC_iff x).1 hc)
        simp [cnfInd, CNF.eval_restrictBy_fill, CNF.eval_cons, hneg, hct]]
    exact (cnfMass_sub_le _ _).trans (add_le_add le_rfl (cnfMass_mul_cnfInd_le
      (fun _ hcl => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hcl
        simpa using hb) _))
  · by_cases hsat : ∃ i : S, ρS i = some (val i)
    · obtain ⟨i, hi⟩ := hsat
      rw [show cnfInd (CNF.restrictBy (C :: H') (comb ρS)) = cnfInd (H'.restrictBy (comb ρS)) from
        funext fun x => by
          have hct : C.eval ((comb ρS).fill x) = true := (hC_eval _ _).2 ⟨i, by simp [hi]⟩
          simp [cnfInd, CNF.eval_restrictBy_fill, CNF.eval_cons, hct]]
    · push Not at hsat
      let c' : Clause (Fin m) :=
        (univ.filter fun i : S => ρS i = none).toList.map fun i => (i.val, val i)
      rw [show cnfInd (CNF.restrictBy (C :: H') (comb ρS)) =
          fun x => cnfInd [c'] x * cnfInd (H'.restrictBy (comb ρS)) x from funext fun x => by
        have hc'_eval : c'.eval x = C.eval ((comb ρS).fill x) := by
          rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, hC_eval]
          simp [c', hget hsat, eq_comm]
        simp only [cnfInd, CNF.eval_restrictBy_fill, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
          hc'_eval]
        cases C.eval ((comb ρS).fill x) <;> cases H'.eval ((comb ρS).fill x) <;> simp]
      exact cnfMass_mul_cnfInd_le (fun cl hcl => by
        rw [List.mem_singleton.1 hcl, List.length_map, Finset.length_toList]
        exact Nat.le_of_not_lt fun hgt => hwide ⟨hsat, hgt⟩) _

/-- Core single-clause peeling inequality for expected CNF mass: adding one width-`≤ k` clause
`C` does not increase the expected width-`b` CNF mass under `R_p`. -/
private theorem expect_cnfMass_cons_le {m b k : ℕ} (hb : 1 ≤ b) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hϑ : ∑ j ∈ Ioc b k, (k.choose j : ℝ) * (2 * p / (1 - p)) ^ j ≤ 1)
    (C : Clause (Fin m)) (hC : C.length ≤ k) (H' : CNF (Fin m)) :
    ∑ ρ : PartialAssignment (Fin m),
        ENNReal.ofReal (rpWeight p ρ) * cnfMass b (cnfInd (CNF.restrictBy (C :: H') ρ)) ≤
      ∑ ρ : PartialAssignment (Fin m),
        ENNReal.ofReal (rpWeight p ρ) * cnfMass b (cnfInd (H'.restrictBy ρ)) := by
  by_cases htaut : ∃ l₁ ∈ C, ∃ l₂ ∈ C, l₁.1 = l₂.1 ∧ l₁.2 ≠ l₂.2
  · obtain ⟨l₁, h1, l₂, h2, hfst, hsnd⟩ := htaut
    refine le_of_eq (sum_congr rfl fun ρ _ => congrArg _ (congrArg _ (funext fun x => ?_)))
    have hct : C.eval (ρ.fill x) = true := (Clause.eval_eq_true_iff _ _).2 <|
      if hx : ρ.fill x l₁.1 = l₁.2 then ⟨l₁, h1, hx⟩
      else ⟨l₂, h2, by
        rw [← hfst]
        cases h : ρ.fill x l₁.1 <;> cases h1' : l₁.2 <;> cases h2' : l₂.2 <;> simp_all⟩
    simp [cnfInd, CNF.eval_restrictBy_fill, CNF.eval_cons, hct]
  · push Not at htaut
    let S : Finset (Fin m) := (C.map Prod.fst).toFinset
    have hS_le : #S ≤ k :=
      (List.toFinset_card_le _).trans (by simpa only [List.length_map] using hC)
    choose valLit hvalLit_mem hvalLit_fst using fun i : S =>
      List.mem_map.1 (List.mem_toFinset.1 i.property)
    let val (i : S) : Bool := (valLit i).2
    have hval_mem (i : S) : (i.val, val i) ∈ C := by
      simpa only [val, ← hvalLit_fst i] using hvalLit_mem i
    have hval_uniq : ∀ l ∈ C, ∃ hi : l.1 ∈ S, l.2 = val ⟨l.1, hi⟩ := fun l hlc =>
      have hi : l.1 ∈ S := List.mem_toFinset.2 (List.mem_map.2 ⟨l, hlc, rfl⟩)
      ⟨hi, htaut l hlc (l.1, val ⟨l.1, hi⟩) (hval_mem ⟨l.1, hi⟩) rfl⟩
    let comb (ρS : S → Option Bool) (ρR : {i : Fin m // i ∉ S} → Option Bool) :
        PartialAssignment (Fin m) := fun j => if h : j ∈ S then ρS ⟨j, h⟩ else ρR ⟨j, h⟩
    let wS (ρS : S → Option Bool) : ℝ≥0∞ := ENNReal.ofReal (∏ i : S, rpCoordWeight p (ρS i))
    let wR (ρR : {i : Fin m // i ∉ S} → Option Bool) : ℝ≥0∞ :=
      ENNReal.ofReal (∏ i, rpCoordWeight p (ρR i))
    have hsplit (F : PartialAssignment (Fin m) → ℝ≥0∞) :
        ∑ ρ : PartialAssignment (Fin m), ENNReal.ofReal (rpWeight p ρ) * F ρ =
          ∑ ρS, wS ρS * ∑ ρR, wR ρR * F (comb ρS ρR) := by
      let e : (S → Option Bool) × ({i : Fin m // i ∉ S} → Option Bool) ≃
          PartialAssignment (Fin m) :=
        ⟨fun pr => comb pr.1 pr.2, fun ρ => (fun i => ρ i.val, fun i => ρ i.val),
         fun ⟨_, _⟩ => Prod.ext (funext fun i => dite_eq_left i.property)
           (funext fun i => dite_eq_right i.property),
         fun _ => funext fun _ => by
           simp only [comb]
           split_ifs <;> rfl⟩
      rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_prod_type]
      refine sum_congr rfl fun ρS _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun ρR _ => ?_
      have hprod : rpWeight p (e (ρS, ρR)) =
          (∏ i : S, rpCoordWeight p (ρS i)) *
            ∏ i : {i : Fin m // i ∉ S}, rpCoordWeight p (ρR i) := by
        rw [rpWeight, ← Fintype.prod_equiv (Equiv.sumCompl (· ∈ S)) _ _ (fun _ => rfl),
          Fintype.prod_sum_type]
        congr 1
        · exact prod_congr rfl fun i _ => congrArg (rpCoordWeight p) (dite_eq_left i.property)
        · exact prod_congr rfl fun i _ => congrArg (rpCoordWeight p) (dite_eq_right i.property)
      rw [hprod,
        ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => rpCoordWeight_nonneg hp0 hp1.le _),
        mul_assoc]
      rfl
    rw [hsplit, hsplit]
    let ρFals : S → Option Bool := fun i => some (!(val i))
    let EF : ℝ≥0∞ := ∑ ρR, wR ρR * cnfMass b (cnfInd (H'.restrictBy (comb ρFals ρR)))
    let isWide (ρS : S → Option Bool) : Prop :=
      (∀ i : S, ρS i ≠ some (val i)) ∧ b < #(univ.filter fun i : S => ρS i = none)
    have hterm (ρS : S → Option Bool) :
        wS ρS * ∑ ρR, wR ρR * cnfMass b (cnfInd (CNF.restrictBy (C :: H') (comb ρS ρR))) +
            (if ρS = ρFals then wS ρS * EF else 0) ≤
          wS ρS * ∑ ρR, wR ρR * cnfMass b (cnfInd (H'.restrictBy (comb ρS ρR))) +
            (if isWide ρS then wS ρS * EF else 0) := by
      have hpt (ρR : {i : Fin m // i ∉ S} → Option Bool) :=
        cnfMass_cons_restrictBy_le hb C H' S val hval_mem hval_uniq (fun σS => comb σS ρR)
          (fun _ i => dite_eq_left i.property) (fun _ _ j hj => by simp [comb, hj]) ρS
      by_cases hfals : ρS = ρFals
      · subst hfals
        have h0 : ∑ ρR, wR ρR * cnfMass b (cnfInd (CNF.restrictBy (C :: H') (comb ρFals ρR))) = 0 :=
          nonpos_iff_eq_zero.1 <| (sum_le_sum fun ρR _ => mul_le_mul_right
            ((hpt ρR).trans_eq (ite_eq_left rfl)) (wR ρR)).trans_eq (by simp)
        simp [h0, show ¬ isWide ρFals by simp [isWide, ρFals], EF]
      · by_cases hwide : isWide ρS
        · simp only [hfals, hwide, ↓reduceIte, add_zero]
          exact (mul_le_mul_right ((sum_le_sum fun ρR _ => mul_le_mul_right
            ((hpt ρR).trans_eq ((ite_eq_right hfals).trans (ite_eq_left hwide))) (wR ρR)).trans_eq
            (by simp only [mul_add, sum_add_distrib, EF, ρFals])) (wS ρS)).trans_eq (mul_add _ _ _)
        · simp only [hfals, hwide, ↓reduceIte, add_zero]
          exact mul_le_mul_right (sum_le_sum fun ρR _ => mul_le_mul_right
            ((hpt ρR).trans_eq ((ite_eq_right hfals).trans (ite_eq_right hwide))) (wR ρR)) (wS ρS)
    have hsum_step :
        (∑ ρS, wS ρS * ∑ ρR, wR ρR * cnfMass b (cnfInd (CNF.restrictBy (C :: H') (comb ρS ρR)))) +
            wS ρFals * EF ≤
          (∑ ρS, wS ρS * ∑ ρR, wR ρR * cnfMass b (cnfInd (H'.restrictBy (comb ρS ρR)))) +
            (∑ ρS ∈ univ.filter isWide, wS ρS) * EF := by
      simpa only [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← sum_filter,
        ← Finset.sum_mul] using sum_le_sum (s := univ) fun ρS _ => hterm ρS
    have hwide_le : ∑ ρS ∈ univ.filter isWide, wS ρS ≤ wS ρFals := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        Finset.prod_nonneg fun _ _ => rpCoordWeight_nonneg hp0 hp1.le _]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1p_pos : 0 < 1 - p := sub_pos.2 hp1
      rw [show ∏ i : S, rpCoordWeight p (ρFals i) = ((1 - p) / 2) ^ #S by
          simp only [ρFals, rpCoordWeight, prod_const, card_univ, Fintype.card_coe],
        sum_rpCoordWeight_wide_eq p S val,
        show ∑ j ∈ Ioc b #S, ((#S).choose j : ℝ) * p ^ j * ((1 - p) / 2) ^ (#S - j) =
            ((1 - p) / 2) ^ #S * ∑ j ∈ Ioc b #S, ((#S).choose j : ℝ) * (2 * p / (1 - p)) ^ j by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [show ((1 - p) / 2) ^ #S = ((1 - p) / 2) ^ j * ((1 - p) / 2) ^ (#S - j) by
              rw [← pow_add, Nat.add_sub_of_le (mem_Ioc.1 hj).2],
            show p ^ j = ((1 - p) / 2) ^ j * (2 * p / (1 - p)) ^ j by
              rw [← mul_pow]
              congr 1
              field_simp [h1p_pos.ne']]
          ring]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.choose_le_choose j hS_le) (by positivity)).trans
          ((sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hS_le) fun _ _ _ => by
            positivity).trans hϑ)) (by positivity)
    have hcancel_ne_top : (∑ ρS ∈ univ.filter isWide, wS ρS) * EF ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top)
        (ENNReal.sum_ne_top.2 fun _ _ =>
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cnfMass_ne_top hb _))
    exact (ENNReal.add_le_add_iff_right hcancel_ne_top).1
      ((add_le_add le_rfl (mul_le_mul_left hwide_le EF)).trans hsum_step)

/-- **Expected CNF Mass under Random Restrictions** ([Chukhin et al.][Chukhin2026],
[Li and Zhong][LiZhong2026]): for any width-`k` CNF `H` on `Fin m`, any `b ≥ 1`, and
any `p ∈ [0, 1)` with `∑_{j ∈ Ioc b k} C(k, j) (2p / (1 - p)) ^ j ≤ 1`,
`𝔼_{ρ ~ R_p}[Mass_b(H|_ρ)] ≤ 1`. -/
theorem expect_cnfMass_restrict_le_one {m b k : ℕ} (hb : 1 ≤ b) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hϑ : ∑ j ∈ Ioc b k, (k.choose j : ℝ) * (2 * p / (1 - p)) ^ j ≤ 1)
    (H : CNF (Fin m)) (hH : ∀ c ∈ H, c.length ≤ k) :
    ∑ ρ : PartialAssignment (Fin m),
        ENNReal.ofReal (rpWeight p ρ) * cnfMass b (cnfInd (H.restrictBy ρ)) ≤ 1 := by
  induction H with
  | nil =>
    refine (sum_le_sum fun ρ _ => by
      simpa only [mul_one] using mul_le_mul_right
        (cnfMass_widthCNF_le_one (b := b) (H := CNF.restrictBy [] ρ) (by simp [CNF.mem_restrictBy]))
        (ENNReal.ofReal (rpWeight p ρ))).trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun ρ _ => rpWeight_nonneg hp0 hp1.le ρ,
      sum_rpWeight p, ENNReal.ofReal_one]
  | cons C H' ih =>
    exact (expect_cnfMass_cons_le hb hp0 hp1 hϑ C (hH C List.mem_cons_self) H').trans
      (ih fun c hc => hH c (List.mem_cons_of_mem _ hc))

/-- Specialization of `expect_cnfMass_restrict_le_one` to `p ≤ b / (64 * k)`. -/
theorem expect_cnfMass_restrict_le_one_of_le {m b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ (b : ℝ) / (64 * (k : ℝ)))
    (H : CNF (Fin m)) (hH : ∀ c ∈ H, c.length ≤ k) :
    ∑ ρ : PartialAssignment (Fin m),
        ENNReal.ofReal (rpWeight p ρ) * cnfMass b (cnfInd (H.restrictBy ρ)) ≤ 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (hb.trans hbk)
  have hbkR : (b : ℝ) ≤ k := by exact_mod_cast hbk
  have hp_half : p ≤ 1 / 2 := hp.trans <| by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hratio : 2 * p / (1 - p) ≤ (b : ℝ) / (16 * (k : ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * k)).1 hp
    nlinarith
  refine expect_cnfMass_restrict_le_one hb hp0 (by linarith) ?_ H hH
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have hterm (j : ℕ) (hj : j ∈ Ioc b k) :
      (k.choose j : ℝ) * (2 * p / (1 - p)) ^ j ≤ (1 / 4 : ℝ) ^ j := by
    have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 (Nat.zero_lt_of_lt (hb.trans_lt (mem_Ioc.1 hj).1))
    have hbj : (b : ℝ) ≤ j := by exact_mod_cast (mem_Ioc.1 hj).1.le
    refine (mul_le_mul (Nat.choose_le_three_mul_div_pow k j)
      (pow_le_pow_left₀ (by positivity) hratio j) (by positivity) (by positivity)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ j
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith
  refine (sum_le_sum hterm).trans <|
    (sum_le_sum_of_subset_of_nonneg (t := (range (k + 1)).erase 0) (fun j hj => by
      have := mem_Ioc.1 hj
      simp only [mem_erase, mem_range]
      omega) fun _ _ _ => by positivity).trans ?_
  rw [sum_erase_eq_sub (mem_range.2 (Nat.succ_pos k)), pow_zero, geom_sum_eq (by norm_num),
    show ((1 / 4 : ℝ) ^ k.succ - 1) / (1 / 4 - 1) - 1 =
      1 / 3 - 4 / 3 * (1 / 4 : ℝ) ^ k.succ by ring]
  have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k.succ := by positivity
  linarith

/-! ### Converting shallow-argument wires into width-`s` CNFs (up to polarity) -/

/-- Under a restriction `ρ` making every gate of AND/OR-depth `≤ j` `s`-shallow, every wire of
AND/OR-depth `≤ j + 1` computes a width-`s` CNF up to a Boolean polarity `pol`. -/
theorem exists_cnf_of_wire_depth_le {m g s j : ℕ} {p : Program Unbounded.signature m g}
    {ρ : PartialAssignment (Fin m)} (hs : 2 ≤ s)
    (hshallow : ∀ k : Fin g, p.depthsWith Unbounded.andOrCost k ≤ j →
      Shallow s ρ fun x => p.eval Unbounded.interpretation x k)
    (w : Wire m g) (hw : p.wireDepthsWith Unbounded.andOrCost w ≤ j + 1) :
    ∃ (H : CNF (Fin m)) (pol : Bool), (∀ c ∈ H, c.length ≤ s) ∧
      ∀ y : BitString m,
        p.trace Unbounded.interpretation (ρ.fill y) w = (H.eval y != pol) := by
  refine p.wire_induction
    (P := fun w => p.wireDepthsWith Unbounded.andOrCost w ≤ j + 1 →
      ∃ (H : CNF (Fin m)) (pol : Bool), (∀ c ∈ H, c.length ≤ s) ∧
        ∀ y : BitString m, p.trace Unbounded.interpretation (ρ.fill y) w = (H.eval y != pol))
    (fun i _ => ⟨CNF.restrictBy [[(i, true)]] ρ, false,
      CNF.length_le_of_mem_restrictBy fun c' hc' => by
        rw [List.mem_singleton.1 hc']
        simpa using (by omega : 1 ≤ s),
      fun y => by
        rw [CNF.eval_restrictBy_fill, Bool.bne_false]
        simp [CNF.eval, Clause.eval, Literal.eval]⟩)
    (fun k ih hk => ?_) w hw
  by_cases hop : (p.lines k).op = .not
  · obtain ⟨H, pol, hH, heval⟩ := ih ⟨0, by simp [hop]⟩
      ((Nat.le_add_right _ _).trans
        ((p.wireDepthsWith_lines_add_le Unbounded.andOrCost k _).trans hk))
    refine ⟨H, !pol, hH, fun y => ?_⟩
    rw [p.trace_gate, Unbounded.interpretation_of_op_eq_not hop, heval y]
    cases H.eval y <;> cases pol <;> rfl
  · have hargs : ∀ a, Shallow s ρ fun x =>
        p.trace Unbounded.interpretation x ((p.lines k).wires a) := fun a => by
      have hlt := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k a
      rw [Unbounded.andOrCost_eq_one_of_ne_not hop] at hlt
      cases hwa : (p.lines k).wires a with
      | input i => exact shallow_proj hs ρ i
      | gate k' =>
        rw [hwa, Program.wireDepthsWith_gateWire] at hlt
        change p.depthsWith Unbounded.andOrCost k ≤ j + 1 at hk
        exact hshallow k' (by omega)
    obtain ⟨D, b', hD, heval⟩ := Unbounded.exists_dnf_of_shallow hop hargs
    refine ⟨D.negate, !b', fun c hc => ?_, fun y => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
      exact (Term.length_negate t).symm ▸ (hD t ht).1.le
    · rw [p.trace_gate, DNF.eval_negate, heval y]
      cases Unbounded.interpretation (p.lines k).op
          (fun a => p.trace Unbounded.interpretation (ρ.fill y) ((p.lines k).wires a)) <;>
        cases b' <;> rfl

end Cslib.Circuits.Boolean.AC0ShortPointList
