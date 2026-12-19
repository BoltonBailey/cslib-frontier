/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.BalancedFlow.Balanced
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rationality and polynomial bit-length bounds for linear Fisher equilibria

Formalizes **Lemma 5.12** ([Vazirani2007], Section 5.10, pp. 118–119) and **Theorem 5.1 part 4**
([Vazirani2007], Section 5.2, pp. 107–108):

* `exists_rat_price_of_isTightSet` (**Lemma 5.12**): in a unit-supply linear Fisher market with
  integer utilities `u ≤ U` and integer budgets, prices in any tight set `S` are rational with
  denominator at most `S.card * U ^ (S.card - 1) ≤ Fintype.card G * U ^ Fintype.card G`.
* `exists_rational_equilibrium_of_nat` (**Theorem 5.1, part 4, integer inputs**): existence of a
  rational equilibrium `(xQ, pQ)` with explicit polynomial-bit numerator and denominator bounds.
* `exists_rational_equilibrium_of_rat` (**Theorem 5.1, part 4, general rational inputs**):
  existence of a rational equilibrium with polynomial-bit bounds via denominator clearing.

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market.LinearFisherMarket

section Rationality

variable {I G : Type*}

private theorem rat_eq_natAbs_div_den {q : ℚ} (hq : 0 ≤ q) :
    q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.2 hq), Rat.num_div_den]

private theorem rat_div_nat_bounds {a b : ℕ} (hb : 0 < b) :
    let q : ℚ := (a : ℚ) / (b : ℚ)
    q.den ≤ b ∧ q.num.natAbs ≤ a := by
  simpa using ⟨Rat.den_intCast_div_le a (Int.natCast_ne_zero.2 hb.ne'),
    Rat.natAbs_num_intCast_div_le a b⟩

private theorem natAbs_num_mul_div_den {q : ℚ} (hq : 0 ≤ q) {L : ℕ} (hL : q.den ∣ L) :
    ((q.num.natAbs * (L / q.den) : ℕ) : ℝ) = L * (q : ℝ) := by
  obtain ⟨k, rfl⟩ := hL
  rw [Nat.mul_div_cancel_left _ q.den_pos, ← Rat.cast_natCast, ← Rat.cast_natCast (q.den * k),
    ← Rat.cast_mul]
  congr 1
  push_cast
  rw [Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 hq), ← Rat.mul_den_eq_num]
  ring

private theorem reflTransGen_boundary {α : Type*} {R : α → α → Prop} {P : α → Prop} {x y : α}
    (hxy : Relation.ReflTransGen R x y) (hx : P x) (hy : ¬ P y) :
    ∃ u v, P u ∧ ¬ P v ∧ R u v := by
  classical
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hx hy
  | @head a b hab _ ih => exact if hb : P b then ih hb else ⟨a, b, hx, hb, hab⟩

private def eqAdj (M : LinearFisherMarket I G) (p : G → ℝ) (S : Finset G) (g₁ g₂ : G) : Prop :=
  g₁ ∈ S ∧ g₂ ∈ S ∧ ∃ i : I, M.IsEqualityEdge p i g₁ ∧ M.IsEqualityEdge p i g₂

private noncomputable def eqComp (M : LinearFisherMarket I G) (p : G → ℝ) (S : Finset G)
    (g₀ : G) : Finset G :=
  open scoped Classical in S.filter fun g => Relation.ReflTransGen (eqAdj M p S) g₀ g

private theorem mem_eqComp_self {M : LinearFisherMarket I G} {p : G → ℝ} {S : Finset G} {g : G}
    (hg : g ∈ S) : g ∈ eqComp M p S g := by
  classical exact Finset.mem_filter.2 ⟨hg, .refl⟩

private theorem eqComp_eq_of_mem {M : LinearFisherMarket I G} {p : G → ℝ} {S : Finset G}
    {g₁ g₂ : G} (h : g₂ ∈ eqComp M p S g₁) : eqComp M p S g₂ = eqComp M p S g₁ := by
  classical
  have : Std.Symm (eqAdj M p S) := ⟨fun _ _ ⟨h1, h2, i, hE1, hE2⟩ => ⟨h2, h1, i, hE2, hE1⟩⟩
  have h12 := (Finset.mem_filter.1 h).2
  ext g
  simp only [eqComp, Finset.mem_filter]
  exact and_congr_right fun _ => ⟨h12.trans, (Std.Symm.symm _ _ h12).trans⟩

private theorem spanning_tree_price_ratios
    {M : LinearFisherMarket I G} {u : I → G → ℕ} (hu : ∀ i g, M.utility i g = (u i g : ℝ))
    {U : ℕ} (hU : ∀ i g, u i g ≤ U) (hbuyer : ∀ i, ∃ g, 0 < M.utility i g)
    {p : G → ℝ} (hp : ∀ g, 0 < p g) {S : Finset G} {g₀ : G} (hg₀ : g₀ ∈ S) :
    let C : Finset G := eqComp M p S g₀
    ∀ k, k + 1 ≤ C.card →
      ∃ (T : Finset G) (D : ℕ) (N : G → ℕ),
        T ⊆ C ∧ g₀ ∈ T ∧ T.card = k + 1 ∧ 0 < D ∧ D ≤ U ^ k ∧
        ∀ g ∈ T, 0 < N g ∧ N g ≤ U ^ k ∧ (D : ℝ) * p g = (N g : ℝ) * p g₀ := by
  classical
  intro C k
  have hg₀C : g₀ ∈ C := mem_eqComp_self hg₀
  induction k with
  | zero =>
    intro _
    exact ⟨{g₀}, 1, fun _ => 1, Finset.singleton_subset_iff.2 hg₀C, Finset.mem_singleton_self g₀,
      Finset.card_singleton g₀, Nat.one_pos, by simp, fun g hg => by
        simp [Finset.mem_singleton.1 hg]⟩
  | succ k ih =>
    intro hkC
    obtain ⟨T, D, N, hTC, hg₀T, hTcard, hDpos, hDle, hTspec⟩ := ih (by omega)
    obtain ⟨g_out, hg_out⟩ : (C \ T).Nonempty := Finset.sdiff_nonempty.2 fun hCT => by
      have := Finset.card_le_card hCT
      omega
    obtain ⟨hg_outC, hg_outNotT⟩ := Finset.mem_sdiff.1 hg_out
    obtain ⟨g_in, g_new, hg_inT, hg_newNotT, -, hg_newS, i, hE_in, hE_new⟩ :=
      reflTransGen_boundary (P := fun g => g ∈ T) (Finset.mem_filter.1 hg_outC).2 hg₀T hg_outNotT
    have hg_newC : g_new ∈ C := Finset.mem_filter.2 ⟨hg_newS,
      (Finset.mem_filter.1 (hTC hg_inT)).2.tail ⟨(Finset.mem_filter.1 (hTC hg_inT)).1, hg_newS, i,
        hE_in, hE_new⟩⟩
    set a := u i g_in
    set b := u i g_new
    have ha_pos : 0 < a :=
      Nat.cast_pos.1 (hu i g_in ▸ utility_pos_of_isEqualityEdge hp (hbuyer i) hE_in)
    have hb_pos : 0 < b :=
      Nat.cast_pos.1 (hu i g_new ▸ utility_pos_of_isEqualityEdge hp (hbuyer i) hE_new)
    have hratio : (a : ℝ) * p g_new = (b : ℝ) * p g_in := by
      have heq := le_antisymm (hE_new g_in) (hE_in g_new)
      simp only [bangPerBuck_eq, hu] at heq
      exact (div_eq_div_iff (hp g_in).ne' (hp g_new).ne').1 heq
    have hpow_step {m n : ℕ} (hm : m ≤ U) (hn : n ≤ U ^ k) : m * n ≤ U ^ (k + 1) :=
      (Nat.mul_le_mul hm hn).trans (pow_succ' U k).ge
    let N' : G → ℕ := fun g => if g = g_new then b * N g_in else a * N g
    refine ⟨insert g_new T, a * D, N', Finset.insert_subset hg_newC hTC,
      Finset.mem_insert_of_mem hg₀T, by rw [Finset.card_insert_of_notMem hg_newNotT, hTcard],
      Nat.mul_pos ha_pos hDpos, hpow_step (hU i g_in) hDle, fun g hg => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hgT
    · obtain ⟨hpos, hle, heq⟩ := hTspec g_in hg_inT
      refine ⟨by simp [N', Nat.mul_pos hb_pos hpos], by simpa [N'] using hpow_step (hU i g) hle, ?_⟩
      simp only [N', ↓reduceIte, Nat.cast_mul]
      rw [mul_comm (a : ℝ), mul_assoc, hratio, ← mul_assoc, mul_comm (D : ℝ), mul_assoc, heq,
        mul_assoc]
    · have hne : g ≠ g_new := fun h => hg_newNotT (h ▸ hgT)
      obtain ⟨hpos, hle, heq⟩ := hTspec g hgT
      refine ⟨by simp [N', hne, Nat.mul_pos ha_pos hpos],
        by simpa [N', hne] using hpow_step (hU i g_in) hle, ?_⟩
      simp only [N', hne, ↓reduceIte, Nat.cast_mul, mul_assoc, heq]

variable [Fintype I] [Fintype G]

private structure ComponentRatData [DecidableEq I] [DecidableEq G] (M : LinearFisherMarket I G)
    (U : ℕ) (e : I → ℕ) (p : G → ℝ) (C : Finset G) where
  den : ℕ
  weight : G → ℕ
  den_pos : 0 < den
  den_le : den ≤ C.card * U ^ (C.card - 1)
  den_eq_sum : den = ∑ g ∈ C, weight g
  U_pos : 1 ≤ U
  budget_pos : 0 < ∑ i ∈ M.buyerNeighborhood p C, e i
  weight_pos : ∀ g ∈ C, 0 < weight g
  weight_le : ∀ g ∈ C, weight g ≤ U ^ (C.card - 1)
  price_eq : ∀ g ∈ C,
    (den : ℝ) * p g = ((weight g * ∑ i ∈ M.buyerNeighborhood p C, e i : ℕ) : ℝ)

private theorem isTightSet_component [DecidableEq I] [DecidableEq G] {M : LinearFisherMarket I G}
    {p : G → ℝ} (hp : ∀ g, 0 < p g) (hinv : M.SatisfiesInvariant p)
    {S : Finset G} (hStight : M.IsTightSet p S) (g₀ : G) :
    M.IsTightSet p (eqComp M p S g₀) := by
  classical
  set C : Finset G := eqComp M p S g₀
  have hC_sub : C ⊆ S := Finset.filter_subset _ _
  have hdisj_nbr : Disjoint (M.buyerNeighborhood p C) (M.buyerNeighborhood p (S \ C)) :=
    Finset.disjoint_left.2 fun i hiC hiSC => by
      obtain ⟨g₁, hg₁C, hE₁⟩ := mem_buyerNeighborhood.1 hiC
      obtain ⟨g₂, hg₂SC, hE₂⟩ := mem_buyerNeighborhood.1 hiSC
      obtain ⟨hg₁S, hreach₁⟩ := Finset.mem_filter.1 hg₁C
      obtain ⟨hg₂S, hg₂NotC⟩ := Finset.mem_sdiff.1 hg₂SC
      exact hg₂NotC (Finset.mem_filter.2 ⟨hg₂S, hreach₁.tail ⟨hg₁S, hg₂S, i, hE₁, hE₂⟩⟩)
  have hall := (satisfiesInvariant_iff fun g => (hp g).le).1 hinv
  have hval_add : M.goodValue p S = M.goodValue p C + M.goodValue p (S \ C) := by
    simp only [goodValue]
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hC_sub]
  have hbud_add : M.budgetSum (M.buyerNeighborhood p S) =
      M.budgetSum (M.buyerNeighborhood p C) + M.budgetSum (M.buyerNeighborhood p (S \ C)) := by
    rw [budgetSum, budgetSum, budgetSum, ← Finset.sum_union hdisj_nbr, buyerNeighborhood,
      buyerNeighborhood, buyerNeighborhood, ← bipNbr_union, Finset.union_sdiff_of_subset hC_sub]
  unfold IsTightSet at hStight ⊢
  linarith [hall C, hall (S \ C)]

private theorem tightSet_component_rat [DecidableEq I] [DecidableEq G] {M : LinearFisherMarket I G}
    (hsup : ∀ g, M.supply g = 1)
    {u : I → G → ℕ} (hu : ∀ i g, M.utility i g = (u i g : ℝ))
    {U : ℕ} (hU : ∀ i g, u i g ≤ U)
    {e : I → ℕ} (he : ∀ i, M.budget i = (e i : ℝ))
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g)
    {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hinv : M.SatisfiesInvariant p)
    {S : Finset G} (hStight : M.IsTightSet p S) {g₀ : G} (hg₀ : g₀ ∈ S) :
    Nonempty (ComponentRatData M U e p (eqComp M p S g₀)) := by
  classical
  set C : Finset G := eqComp M p S g₀
  set M_C : ℕ := ∑ i ∈ M.buyerNeighborhood p C, e i
  have hg₀C : g₀ ∈ C := mem_eqComp_self hg₀
  have hsumC_eq : ∑ g ∈ C, p g = (M_C : ℝ) := by
    simpa only [IsTightSet, goodValue, budgetSum, hsup, mul_one, he, Nat.cast_sum, M_C]
      using isTightSet_component hp hinv hStight g₀
  have hMC_pos : 0 < M_C := by
    exact_mod_cast (hsumC_eq ▸ (hp g₀).trans_le (Finset.single_le_sum (fun g _ => (hp g).le) hg₀C))
  have hU_ge1 : 1 ≤ U := by
    obtain ⟨i₀, _⟩ : (M.buyerNeighborhood p C).Nonempty := Finset.nonempty_of_ne_empty fun h => by
      simp [M_C, h] at hMC_pos
    obtain ⟨g₁, hg₁⟩ := hbuyer i₀
    exact (Nat.cast_pos.1 (hu i₀ g₁ ▸ hg₁)).trans_le (hU i₀ g₁)
  have hC_pos : 1 ≤ C.card := Finset.one_le_card.2 ⟨g₀, hg₀C⟩
  obtain ⟨T, D, N, hTC, -, hTcard, hDpos, -, hTspec⟩ :=
    spanning_tree_price_ratios hu hU hbuyer hp hg₀ (C.card - 1)
      (show C.card - 1 + 1 ≤ C.card by omega)
  obtain rfl : T = C := Finset.eq_of_subset_of_card_le hTC (by omega)
  let c : ℕ := ∑ g ∈ C, N g
  have hsum_rel : (D : ℝ) * (M_C : ℝ) = (c : ℝ) * p g₀ := by
    rw [← hsumC_eq, Finset.mul_sum, Finset.sum_congr rfl fun g hg => (hTspec g hg).2.2,
      ← Finset.sum_mul]
    simp [c]
  refine ⟨⟨c, N, (hTspec g₀ hg₀C).1.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg₀C),
    (Finset.sum_le_sum fun g hg => (hTspec g hg).2.1).trans_eq (by simp), rfl, hU_ge1, hMC_pos,
    fun g hg => (hTspec g hg).1, fun g hg => (hTspec g hg).2.1, fun g hg => ?_⟩⟩
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hDpos.ne') ?_
  push_cast
  rw [mul_left_comm, (hTspec g hg).2.2, mul_left_comm, ← hsum_rel]
  simp only [M_C, Nat.cast_sum]
  ring

/-- **Lemma 5.12** ([Vazirani2007], Section 5.10, pp. 118–119): in a unit-supply linear Fisher
market with integer utilities `u i g ≤ U` and integer budgets `e i`, at any positive price vector
`p` satisfying the Invariant, every good `g` in a tight set `S` has a rational price `q : ℚ` with
denominator at most `S.card * U ^ (S.card - 1)` (hence at most
`Fintype.card G * U ^ Fintype.card G`, matching `Δ = n U ^ n` in [Vazirani2007], p. 118). -/
theorem exists_rat_price_of_isTightSet [DecidableEq I] [DecidableEq G] {M : LinearFisherMarket I G}
    (hsup : ∀ g, M.supply g = 1)
    {u : I → G → ℕ} (hu : ∀ i g, M.utility i g = (u i g : ℝ))
    {U : ℕ} (hU : ∀ i g, u i g ≤ U)
    {e : I → ℕ} (he : ∀ i, M.budget i = (e i : ℝ))
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g)
    {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hinv : M.SatisfiesInvariant p)
    {S : Finset G} (hStight : M.IsTightSet p S) {g : G} (hg : g ∈ S) :
    ∃ q : ℚ, (q : ℝ) = p g ∧
      q.den ≤ S.card * U ^ (S.card - 1) ∧
      q.den ≤ Fintype.card G * U ^ Fintype.card G := by
  classical
  obtain ⟨d⟩ := tightSet_component_rat hsup hu hU he hbuyer hp hinv hStight hg
  set C : Finset G := eqComp M p S g
  let q : ℚ := ((d.weight g * ∑ i ∈ M.buyerNeighborhood p C, e i : ℕ) : ℚ) / (d.den : ℚ)
  have hCS : C.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hc_le_S : d.den ≤ S.card * U ^ (S.card - 1) :=
    d.den_le.trans (Nat.mul_le_mul hCS (Nat.pow_le_pow_right d.U_pos (Nat.sub_le_sub_right hCS 1)))
  have hq_le_S : q.den ≤ S.card * U ^ (S.card - 1) := (rat_div_nat_bounds d.den_pos).1.trans hc_le_S
  refine ⟨q, ?_, hq_le_S, hq_le_S.trans (Nat.mul_le_mul (Finset.card_le_univ S)
    (Nat.pow_le_pow_right d.U_pos ((Nat.sub_le _ _).trans (Finset.card_le_univ S))))⟩
  simp only [q, Rat.cast_div, Rat.cast_natCast]
  exact (div_eq_iff (Nat.cast_ne_zero.2 d.den_pos.ne')).2
    (by linarith [d.price_eq g (mem_eqComp_self hg)])

private theorem exists_int_component_flow [DecidableEq I] [DecidableEq G]
    {M : LinearFisherMarket I G} (hsup : ∀ g, M.supply g = 1)
    {e : I → ℕ} (he : ∀ i, M.budget i = (e i : ℝ))
    {p : G → ℝ} (hp : ∀ g, 0 < p g) (hinv : M.SatisfiesInvariant p)
    {C : Finset G} {c : ℕ} {N : G → ℕ} (hc_sum : c = ∑ g ∈ C, N g)
    (hpg : ∀ g ∈ C, (c : ℝ) * p g = ((N g * (∑ i ∈ M.buyerNeighborhood p C, e i) : ℕ) : ℝ)) :
    let B := M.buyerNeighborhood p C
    let M_C := ∑ i ∈ B, e i
    ∃ F : G → I → ℕ,
      (∀ g i, 0 < F g i → g ∈ C ∧ i ∈ B ∧ M.IsEqualityEdge p i g) ∧
      (∀ g ∈ C, ∑ i ∈ B, F g i = N g * M_C) ∧
      (∀ i ∈ B, ∑ g ∈ C, F g i = c * e i) := by
  classical
  intro B M_C
  obtain ⟨F, hF, hrow⟩ := exists_nat_bipFlow (A := C) (B := B) (a := fun g => N g * M_C)
    (b := fun i => c * e i) (E := fun g i => M.IsEqualityEdge p i g) fun S hS => by
      have hinvS := (satisfiesInvariant_iff fun g => (hp g).le).1 hinv S
      simp only [goodValue, budgetSum, hsup, mul_one, he] at hinvS
      rw [bipNbr_sub_eq_buyerNeighborhood hS]
      calc ∑ g ∈ S, ((N g * M_C : ℕ) : ℝ) = c * ∑ g ∈ S, p g := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun g hg => (hpg g (hS hg)).symm
        _ ≤ c * ∑ i ∈ M.buyerNeighborhood p S, (e i : ℝ) := by gcongr
        _ = ∑ i ∈ M.buyerNeighborhood p S, ((c * e i : ℕ) : ℝ) := by
            push_cast
            rw [Finset.mul_sum]
  refine ⟨F, fun g i h => hF.2.1 g i (Nat.cast_pos.2 h), hrow,
    (Finset.sum_eq_sum_iff_of_le fun i hi => by
      have := hF.2.2.2 i hi
      dsimp only at this
      exact_mod_cast this).1 ?_⟩
  rw [Finset.sum_comm, Finset.sum_congr rfl hrow, ← Finset.sum_mul, ← hc_sum, ← Finset.mul_sum]

private theorem isTightSet_univ_of_isEquilibrium [DecidableEq I] [DecidableEq G]
    {M : LinearFisherMarket I G} (hnd : M.IsNonDegenerate) {x : I → G → ℝ} {p : G → ℝ}
    (heq : M.IsEquilibrium x p) :
    (∀ g, 0 < p g) ∧ M.SatisfiesInvariant p ∧ (∀ i, ∃ g, M.IsEqualityEdge p i g) ∧
      M.IsTightSet p Finset.univ := by
  obtain ⟨hp, hx_nn, -, hexp, hmax_bb⟩ :=
    (isEquilibrium_iff_bangPerBuck hnd.buyer_nonsatiated hnd.good_desired).1 heq
  have hbuyer_edge (i : I) : ∃ g : G, M.IsEqualityEdge p i g := by
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ g : G, p g * x i g ≠ 0 by
      rw [← expenditure_eq_sum, hexp i]
      exact (hnd.budget_pos i).ne')
    exact ⟨g, hmax_bb i g ((hx_nn i g).lt_of_ne' (right_ne_zero_of_mul hg))⟩
  have hnbr : M.buyerNeighborhood p Finset.univ = Finset.univ :=
    Finset.eq_univ_of_forall fun i => by simpa [mem_buyerNeighborhood] using hbuyer_edge i
  refine ⟨hp, ((exists_isEquilibrium_iff_minCut hp hnd.buyer_nonsatiated hnd.good_desired).1
    ⟨x, heq⟩).1, hbuyer_edge, ?_⟩
  rw [IsTightSet, hnbr, goodValue, budgetSum]
  simpa [expenditure_eq_sum, FisherMarket.totalBudget_eq_sum] using
    (heq.isEisenbergGaleKKT hnd.budget_pos hnd.buyer_nonsatiated
      hnd.good_desired).expenditure_supply_eq_totalBudget

private theorem exists_rational_equilibrium_of_not_nonempty {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (hG : ¬ Nonempty G) {P : (G → ℚ) → Prop} {Q : (I → G → ℚ) → Prop}
    (hP : ∀ [IsEmpty G], P 0) (hQ : ∀ [IsEmpty I] [IsEmpty G], Q 0) :
    ∃ (xQ : I → G → ℚ) (pQ : G → ℚ),
      M.IsEquilibrium (fun i g => (xQ i g : ℝ)) (fun g => (pQ g : ℝ)) ∧ P pQ ∧ Q xQ := by
  have : IsEmpty G := not_nonempty_iff.1 hG
  have : IsEmpty I := ⟨fun i =>
    let ⟨g, _⟩ := hnd.buyer_nonsatiated i
    isEmptyElim g⟩
  exact ⟨0, 0, (isEquilibrium_iff_bangPerBuck hnd.buyer_nonsatiated hnd.good_desired).2
    ⟨fun g => isEmptyElim g, fun i => isEmptyElim i, fun g => isEmptyElim g,
      fun i => isEmptyElim i, fun i => isEmptyElim i⟩, hP, hQ⟩

/-- **Theorem 5.1, part 4 (integer inputs)** ([Vazirani2007], Section 5.2, p. 107; Section 5.10,
Lemma 5.12, pp. 118–119): every non-degenerate unit-supply linear Fisher market with integer
utilities `u i g ≤ U` and integer budgets `e i` (total budget `E = ∑ i, e i`) admits a rational
equilibrium `(xQ, pQ)` with explicit polynomial-bit bounds:
* `(pQ g).den ≤ n * U ^ n` and `(pQ g).num.natAbs ≤ E * U ^ n`,
* `(xQ i g).den ≤ E * U ^ n` and `(xQ i g).num.natAbs ≤ E * U ^ n`,
where `n = Fintype.card G`. -/
theorem exists_rational_equilibrium_of_nat {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (hsup : ∀ g, M.supply g = 1)
    {u : I → G → ℕ} (hu : ∀ i g, M.utility i g = (u i g : ℝ))
    {U : ℕ} (hU : ∀ i g, u i g ≤ U)
    {e : I → ℕ} (he : ∀ i, M.budget i = (e i : ℝ)) :
    let n := Fintype.card G
    let E := ∑ i : I, e i
    ∃ (xQ : I → G → ℚ) (pQ : G → ℚ),
      M.IsEquilibrium (fun i g => (xQ i g : ℝ)) (fun g => (pQ g : ℝ)) ∧
      (∀ g, (pQ g).den ≤ n * U ^ n ∧ (pQ g).num.natAbs ≤ E * U ^ n) ∧
      (∀ i g, (xQ i g).den ≤ E * U ^ n ∧ (xQ i g).num.natAbs ≤ E * U ^ n) := by
  classical
  intro n E
  by_cases hG : Nonempty G
  · obtain ⟨x, p, heq⟩ := hnd.exists_isEquilibrium
    obtain ⟨hp, hinv, hbuyer_edge, huniv_tight⟩ := isTightSet_univ_of_isEquilibrium hnd heq
    let comp : G → Finset G := eqComp M p Finset.univ
    have hdata (C : Finset G) (h : ∃ g₀, C = comp g₀) :
        ∃ d : ComponentRatData M U e p C, ∃ F : G → I → ℕ,
          (∀ g i, 0 < F g i → g ∈ C ∧ i ∈ M.buyerNeighborhood p C ∧ M.IsEqualityEdge p i g) ∧
          (∀ g ∈ C, ∑ i ∈ M.buyerNeighborhood p C, F g i =
            d.weight g * ∑ i ∈ M.buyerNeighborhood p C, e i) ∧
          (∀ i ∈ M.buyerNeighborhood p C, ∑ g ∈ C, F g i = d.den * e i) := by
      obtain ⟨g₀, rfl⟩ := h
      obtain ⟨d⟩ := tightSet_component_rat hsup hu hU he hnd.buyer_nonsatiated hp hinv huniv_tight
        (Finset.mem_univ g₀)
      obtain ⟨F, hF⟩ := exists_int_component_flow hsup he hp hinv d.den_eq_sum d.price_eq
      exact ⟨d, F, hF⟩
    let dOf (g : G) := (hdata (comp g) ⟨g, rfl⟩).choose
    let FOf (g : G) := (hdata (comp g) ⟨g, rfl⟩).choose_spec.choose
    have hFspec (g : G) := (hdata (comp g) ⟨g, rfl⟩).choose_spec.choose_spec
    have hd_eq {g₁ g₂ : G} (h : g₂ ∈ comp g₁) :
        (dOf g₂).den = (dOf g₁).den ∧ FOf g₂ = FOf g₁ :=
      (show ∀ {C₁ C₂ : Finset G} (h₁ : _) (h₂ : _), C₁ = C₂ →
        (hdata C₁ h₁).choose.den = (hdata C₂ h₂).choose.den ∧
          (hdata C₁ h₁).choose_spec.choose = (hdata C₂ h₂).choose_spec.choose from by
        rintro _ _ _ _ rfl
        exact ⟨rfl, rfl⟩) ⟨g₂, rfl⟩ ⟨g₁, rfl⟩ (eqComp_eq_of_mem h)
    let MOf (C : Finset G) : ℕ := ∑ i ∈ M.buyerNeighborhood p C, e i
    let pQ : G → ℚ := fun g => (((dOf g).weight g * MOf (comp g) : ℕ) : ℚ) / ((dOf g).den : ℚ)
    let xQ : I → G → ℚ := fun i g =>
      (FOf g g i : ℚ) / (((dOf g).weight g * MOf (comp g) : ℕ) : ℚ)
    let f : G → I → ℝ := fun g i => (FOf g g i : ℝ) / ((dOf g).den : ℝ)
    have hpQ_eq (g : G) : (pQ g : ℝ) = p g := by
      simp only [pQ, MOf, Rat.cast_div, Rat.cast_natCast,
        ← (dOf g).price_eq g (mem_eqComp_self (Finset.mem_univ g))]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (dOf g).den_pos.ne')
    have hrow (g : G) : ∑ i, FOf g g i = (dOf g).weight g * MOf (comp g) :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        Nat.eq_zero_of_not_pos fun h => hi ((hFspec g).1 g i h).2.1).symm.trans
        ((hFspec g).2.1 g (mem_eqComp_self (Finset.mem_univ g)))
    have hcol (i : I) : ∑ g, f g i = M.budget i := by
      obtain ⟨g_i, hE_i⟩ := hbuyer_edge i
      rw [← Finset.sum_subset (Finset.subset_univ (comp g_i)) fun g _ hg => by
          have h0 : FOf g g i = 0 := Nat.eq_zero_of_not_pos fun hpos => hg (Finset.mem_filter.2
            ⟨Finset.mem_univ g, .single ⟨Finset.mem_univ _, Finset.mem_univ _, i, hE_i,
              ((hFspec g).1 g i hpos).2.2⟩⟩)
          simp [f, h0],
        Finset.sum_congr rfl (g := fun g => (FOf g_i g i : ℝ) / (dOf g_i).den) fun g hg => by
          simp only [f, (hd_eq hg).1, (hd_eq hg).2], ← Finset.sum_div, ← Nat.cast_sum,
        (hFspec g_i).2.2 i
          (mem_buyerNeighborhood.2 ⟨g_i, mem_eqComp_self (Finset.mem_univ g_i), hE_i⟩),
        Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (dOf g_i).den_pos.ne'), he]
    have hxQ_eq : (fun i g => (xQ i g : ℝ)) = moneyFlowToAlloc f p := funext₂ fun i g => by
      simp only [xQ, f, moneyFlowToAlloc, ← hpQ_eq g, pQ, Rat.cast_div, Rat.cast_natCast]
      rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 (dOf g).den_pos.ne')]
    have hpow (g : G) : U ^ ((comp g).card - 1) ≤ U ^ n :=
      Nat.pow_le_pow_right (dOf g).U_pos ((Nat.sub_le _ _).trans (Finset.card_le_univ _))
    have hNM_le (g : G) : (dOf g).weight g * MOf (comp g) ≤ E * U ^ n :=
      Nat.mul_comm _ _ ▸ Nat.mul_le_mul (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
        (((dOf g).weight_le g (mem_eqComp_self (Finset.mem_univ g))).trans (hpow g))
    refine ⟨xQ, pQ, ?_, fun g => ?_, fun i g => ?_⟩
    · rw [hxQ_eq, funext hpQ_eq]
      exact isEquilibrium_moneyFlowToAlloc hp hnd.buyer_nonsatiated hnd.good_desired
        (fun _ _ => by positivity) (fun g i hpos =>
          ((hFspec g).1 g i (Nat.pos_of_ne_zero fun h => by simp [f, FOf, h] at hpos)).2.2)
        (fun g => by
          rw [hsup, mul_one, ← hpQ_eq g]
          simp only [f, pQ, ← Finset.sum_div, ← Nat.cast_sum, hrow g, Rat.cast_div,
            Rat.cast_natCast])
        hcol
    · obtain ⟨hden, hnum⟩ :=
        rat_div_nat_bounds (a := (dOf g).weight g * MOf (comp g)) (dOf g).den_pos
      exact ⟨hden.trans ((dOf g).den_le.trans (Nat.mul_le_mul (Finset.card_le_univ _) (hpow g))),
        hnum.trans (hNM_le g)⟩
    · obtain ⟨hden, hnum⟩ := rat_div_nat_bounds (a := FOf g g i)
        (Nat.mul_pos ((dOf g).weight_pos g (mem_eqComp_self (Finset.mem_univ g)))
          (dOf g).budget_pos)
      exact ⟨hden.trans (hNM_le g), hnum.trans ((hrow g ▸ Finset.single_le_sum
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hNM_le g))⟩
  · exact exists_rational_equilibrium_of_not_nonempty hnd hG
      (fun g => isEmptyElim g) (fun i => isEmptyElim i)

/-- **Theorem 5.1, part 4 (general rational inputs)** ([Vazirani2007], Section 5.2, pp. 107–108;
Section 5.10, Lemma 5.12, pp. 118–119): every non-degenerate unit-supply linear Fisher market with
rational utilities `uQ i g` and rational budgets `eQ i` whose numerators are bounded by `B_num` and
denominators by `B_den` admits a rational equilibrium `(xQ, pQ)` whose numerators and denominators
satisfy explicit polynomial-bit bounds in `m = Fintype.card I`, `n = Fintype.card G`, `B_num`, and
`B_den`. -/
theorem exists_rational_equilibrium_of_rat {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (hsup : ∀ g, M.supply g = 1)
    {uQ : I → G → ℚ} (hu : ∀ i g, M.utility i g = (uQ i g : ℝ))
    {eQ : I → ℚ} (he : ∀ i, M.budget i = (eQ i : ℝ))
    {B_num B_den : ℕ}
    (hnum_u : ∀ i g, (uQ i g).num.natAbs ≤ B_num)
    (hden_u : ∀ i g, (uQ i g).den ≤ B_den)
    (hnum_e : ∀ i, (eQ i).num.natAbs ≤ B_num)
    (hden_e : ∀ i, (eQ i).den ≤ B_den) :
    let m := Fintype.card I
    let n := Fintype.card G
    let U := B_num * B_den ^ n
    let E := m * B_num * B_den ^ m
    ∃ (xQ : I → G → ℚ) (pQ : G → ℚ),
      M.IsEquilibrium (fun i g => (xQ i g : ℝ)) (fun g => (pQ g : ℝ)) ∧
      (∀ g, (pQ g).den ≤ n * U ^ n * B_den ^ m ∧ (pQ g).num.natAbs ≤ E * U ^ n) ∧
      (∀ i g, (xQ i g).den ≤ E * U ^ n ∧ (xQ i g).num.natAbs ≤ E * U ^ n) := by
  classical
  intro m n U E
  by_cases hG : Nonempty G
  · let L_u : I → ℕ := fun i => ∏ g : G, (uQ i g).den
    let L_e : ℕ := ∏ i : I, (eQ i).den
    have hLu_pos (i : I) : 0 < L_u i := Finset.prod_pos fun g _ => (uQ i g).den_pos
    have hLe_pos : 0 < L_e := Finset.prod_pos fun i _ => (eQ i).den_pos
    have hLe_le : L_e ≤ B_den ^ m := Finset.prod_le_pow_card _ _ _ fun i _ => hden_e i
    let uN : I → G → ℕ := fun i g => (uQ i g).num.natAbs * (L_u i / (uQ i g).den)
    let eN : I → ℕ := fun i => (eQ i).num.natAbs * (L_e / (eQ i).den)
    have huN_eq (i : I) (g : G) : (uN i g : ℝ) = (L_u i : ℝ) * M.utility i g :=
      hu i g ▸ natAbs_num_mul_div_den (Rat.cast_nonneg.1 (hu i g ▸ M.utility_nonneg i g))
        (Finset.dvd_prod_of_mem (fun g' => (uQ i g').den) (Finset.mem_univ g))
    have heN_eq (i : I) : (eN i : ℝ) = (L_e : ℝ) * M.budget i :=
      he i ▸ natAbs_num_mul_div_den (Rat.cast_nonneg.1 (he i ▸ M.budget_nonneg i))
        (Finset.dvd_prod_of_mem (fun j => (eQ j).den) (Finset.mem_univ i))
    have heN_sum_le : ∑ i : I, eN i ≤ E :=
      (Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (hnum_e i) ((Nat.div_le_self _ _).trans hLe_le)).trans_eq
        (by simp [E, m, mul_assoc])
    let M_int : LinearFisherMarket I G :=
      unitSupply (fun i => (eN i : ℝ)) (fun i g => (uN i g : ℝ))
        (fun _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    have hnd_int : M_int.IsNonDegenerate :=
      ⟨fun i => by simpa [M_int, heN_eq] using mul_pos (Nat.cast_pos.2 hLe_pos) (hnd.budget_pos i),
        fun _ => by simp [M_int],
        fun i => let ⟨g, hg⟩ := hnd.buyer_nonsatiated i
          ⟨g, by simpa [M_int, huN_eq] using mul_pos (Nat.cast_pos.2 (hLu_pos i)) hg⟩,
        fun g => let ⟨i, hi⟩ := hnd.good_desired g
          ⟨i, by simpa [M_int, huN_eq] using mul_pos (Nat.cast_pos.2 (hLu_pos i)) hi⟩⟩
    obtain ⟨xQ, pIntQ, hEq_int, hpInt_bounds, hxQ_bounds⟩ :=
      exists_rational_equilibrium_of_nat (M := M_int) hnd_int (fun _ => by simp [M_int])
        (u := uN) (fun _ _ => by simp [M_int])
        (fun i g => Nat.mul_le_mul (hnum_u i g) ((Nat.div_le_self _ _).trans
          (Finset.prod_le_pow_card _ _ _ fun g' _ => hden_u i g')))
        (e := eN) (fun _ => by simp [M_int])
    obtain ⟨hpInt_pos, hxQ_nn, hxQ_clear, hxQ_exp_int, hxQ_bb_int⟩ :=
      (isEquilibrium_iff_bangPerBuck hnd_int.buyer_nonsatiated hnd_int.good_desired).1 hEq_int
    let pQ : G → ℚ := fun g => pIntQ g / (L_e : ℚ)
    have hLe_pos_r : (0 : ℝ) < (L_e : ℝ) := Nat.cast_pos.2 hLe_pos
    refine ⟨xQ, pQ, (isEquilibrium_iff_bangPerBuck hnd.buyer_nonsatiated hnd.good_desired).2
      ⟨fun g => by simpa [pQ] using div_pos (hpInt_pos g) hLe_pos_r, hxQ_nn,
        fun g => by rw [hxQ_clear g, unitSupply_supply, hsup g], fun i => ?_,
        fun i g hpos g' => ?_⟩, fun g => ?_, fun i g =>
      ⟨(hxQ_bounds i g).1.trans (Nat.mul_le_mul_right _ heN_sum_le),
        (hxQ_bounds i g).2.trans (Nat.mul_le_mul_right _ heN_sum_le)⟩⟩
    · have hexp_i := hxQ_exp_int i
      simp only [expenditure_eq_sum, M_int, unitSupply_budget, heN_eq] at hexp_i ⊢
      simp only [pQ, Rat.cast_div, Rat.cast_natCast, div_mul_eq_mul_div, ← Finset.sum_div, hexp_i]
      exact mul_div_cancel_left₀ _ hLe_pos_r.ne'
    · have hscale (g₀ : G) : M_int.bangPerBuck (fun g₁ => (pIntQ g₁ : ℝ)) i g₀ =
          ((L_u i : ℝ) / (L_e : ℝ)) * M.bangPerBuck (fun g₁ => (pQ g₁ : ℝ)) i g₀ := by
        simp only [bangPerBuck_eq, M_int, unitSupply_utility, huN_eq, pQ, Rat.cast_div,
          Rat.cast_natCast]
        field_simp [hLe_pos_r.ne', (hpInt_pos g₀).ne']
      exact le_of_mul_le_mul_left (hscale g' ▸ hscale g ▸ hxQ_bb_int i g hpos g')
        (div_pos (Nat.cast_pos.2 (hLu_pos i)) hLe_pos_r)
    · have hpQ_frac : pQ g = ((pIntQ g).num.natAbs : ℚ) / (((pIntQ g).den * L_e : ℕ) : ℚ) :=
        (congrArg (· / (L_e : ℚ))
          (rat_eq_natAbs_div_den (by exact_mod_cast (hpInt_pos g).le))).trans
          (by rw [div_div, Nat.cast_mul])
      obtain ⟨hden_le, hnum_le⟩ :=
        hpQ_frac ▸ rat_div_nat_bounds (a := (pIntQ g).num.natAbs)
          (Nat.mul_pos (pIntQ g).den_pos hLe_pos)
      exact ⟨hden_le.trans (Nat.mul_le_mul (hpInt_bounds g).1 hLe_le),
        hnum_le.trans ((hpInt_bounds g).2.trans (Nat.mul_le_mul_right _ heN_sum_le))⟩
  · exact exists_rational_equilibrium_of_not_nonempty hnd hG
      (fun g => isEmptyElim g) (fun i => isEmptyElim i)

end Rationality

end Cslib.GameTheory.Market.LinearFisherMarket
