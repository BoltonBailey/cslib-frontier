/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KLocality
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.KLocality.Exposure

/-!
# Direct products from matching column counts

Suppose that each of several outputs of a function has a list of `t` preimages,
and each input coordinate contains the same number of ones in every list.
Pairwise localization of the graph requires at least the base-`t` logarithm of
the number of outputs. The numbers of outputs multiply across independent tests.

For each list choose supported extensions and record the hidden column counts
modulo `t`. A collision lets us exchange the output columns and all hidden
columns of residue zero between the two lists. Exchanged columns are constant
within each list, and all other columns have identical counts. This preserves
the sum of every quadratic, so all the new words must be supported. For a
function graph, this forces the two output labels to agree.

With two rows the hidden residues are XORs. With more rows the argument can
use lists that contain no matching pair of two-row sublists. Repetitions are allowed.

## Main results

* `Cslib.BitString.card_le_pow_of_column_counts` bounds the number of tables for
  relations where no two tables can both take each other's output label.
* `Cslib.BitString.prod_card_le_pow_of_graph` gives the direct product bound for
  function graphs.

## References

* Hidden-bit localization complexity follows [Schlesinger and Grochow][SchlesingerGrochow2026];
  the column-count exchange lower bound in this module is original.
-/

public section

namespace Cslib.BitString

variable {ι κ : Type*} {t m : ℕ}

private theorem constant_of_residue_zero (x : BitString t) (hx : weight x % t = 0)
    (i j : Fin t) : x i = x j := by
  rcases (weight_le_length x).eq_or_lt with he | hlt
  · have h := Finset.eq_univ_of_card {r : Fin t | x r = true} (by simpa [weight] using he)
    have htrue (r : Fin t) : x r = true := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (Finset.ext_iff.mp h r).mpr
        (Finset.mem_univ r)
    rw [htrue i, htrue j]
  · rw [Nat.mod_eq_of_lt hlt, weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx
    have hfalse (r : Fin t) : x r = false := Bool.eq_false_iff.mpr (hx (Finset.mem_univ r))
    rw [hfalse i, hfalse j]

private theorem weight_eq_of_residue_ne_zero (x y : BitString t)
    (he : weight x % t = weight y % t) (h : weight x % t ≠ 0) :
    weight x = weight y := by
  have lt (z : BitString t) (hz : weight z % t ≠ 0) : weight z < t :=
    (weight_le_length z).lt_of_ne fun e => hz (by rw [e, Nat.mod_self])
  have hy : weight y % t ≠ 0 := he ▸ h
  rwa [Nat.mod_eq_of_lt (lt x h), Nat.mod_eq_of_lt (lt y hy)] at he

private def exchangeColumns (d : ι → Bool) (X Y : Fin t → ι → Bool) (r : Fin t) (i : ι) :=
  if d i then Y r i else X r i

private theorem exchange_quadratic (d : ι → Bool) (X Y : Fin t → ι → Bool) (s : Fin t)
    (hc : ∀ i, d i = true → ∀ r, X r i = X s i ∧ Y r i = Y s i)
    (hn : ∀ i, d i = false → weight (fun r => X r i) = weight (fun r => Y r i))
    {E : (ι → Bool) → ℝ} (hE : E ∈ lowDegree ℝ ι 2) :
    ∑ r, E (X r) + ∑ r, E (Y r) =
      ∑ r, E (exchangeColumns d X Y r) + ∑ r, E (exchangeColumns d Y X r) := by
  classical
  have hv (i) (hi : d i = false) : ∑ r, bitVal ℝ (X r i) = ∑ r, bitVal ℝ (Y r i) := by
    have cast (b : Bool) : (b.toNat : ℝ) = bitVal ℝ b := by cases b <;> simp
    simpa only [weight_eq_sum_toNat, Nat.cast_sum, cast] using
      congrArg (Nat.cast : ℕ → ℝ) (hn i hi)
  induction hE using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    change S.card ≤ 2 at hS
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h | h | h
    · simp [Finset.card_eq_zero.mp h]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      cases hi : d i <;> simp [monomial_singleton, exchangeColumns, hi, add_comm]
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
      simp only [monomial, Finset.prod_pair hij, exchangeColumns]
      cases hi : d i <;> cases hj : d j
      · simp
      · simp only [Bool.false_eq_true, ite_false, ite_true, fun r => (hc j hj r).1,
          fun r => (hc j hj r).2, ← Finset.sum_mul, hv i hi, add_comm]
      · simp only [Bool.false_eq_true, ite_false, ite_true, fun r => (hc i hi r).1,
          fun r => (hc i hi r).2, ← Finset.mul_sum, hv j hj, add_comm]
      · simp [add_comm]
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [add_add_add_comm, hf, hg, add_add_add_comm]
  | smul r f _ hf =>
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mul_add, hf]

/-- A family of `t`-row input tables has the same column counts and a distinct
output label for each table. If no two tables can both take each other's label,
the number of tables is at most `t ^ m`. The masses on supported words are arbitrary. -/
theorem card_le_pow_of_column_counts [Finite ι] [Finite κ] {U : Type*} [Fintype U]
    {p : PMF (ι ⊕ κ → Bool)} (ht : 0 < t) (a : U → Fin t → ι → Bool) (b : U → κ → Bool)
    (ha : ∀ u r, Sum.elim (a u r) (b u) ∈ p.support)
    (hc : ∀ u v i, ∑ r, (a u r i).toNat = ∑ r, (a v r i).toNat)
    (hs : ∀ u v, (∀ r, Sum.elim (a u r) (b v) ∈ p.support) →
      (∀ r, Sum.elim (a v r) (b u) ∈ p.support) → u = v)
    (h : localizationComplexity 2 p ≤ m) : Fintype.card U ≤ t ^ m := by
  classical
  obtain ⟨l, hl, q, hq, rfl⟩ := localizationComplexity_le_iff.mp h
  obtain ⟨E, hd, hn, hz, _⟩ := hq.exists_support_energy
  simp only [PMF.support_map, Set.mem_image] at ha
  choose X hX eX using ha
  have vis (u r i) : X u r (.inl i) = Sum.elim (a u r) (b u) i := congrFun (eX u r) i
  let col (u : U) (i : Fin l) (r) := X u r (.inr i)
  let tag (u : U) (i : Fin l) : Fin t := ⟨weight (col u i) % t, Nat.mod_lt _ ht⟩
  have cross (u v) (he : tag u = tag v) (r : Fin t) :
      Sum.elim (a u r) (b v) ∈ (q.map fun x => x ∘ Sum.inl).support := by
    let d : (ι ⊕ κ) ⊕ Fin l → Bool :=
      Sum.elim (Sum.elim (fun _ => false) (fun _ => true))
        (fun i => decide (weight (col u i) % t = 0))
    have eq (i) : weight (col u i) % t = weight (col v i) % t := congrArg Fin.val (congrFun he i)
    have hsum := exchange_quadratic d (X u) (X v) r (by
      rintro ((i | i) | i) hi j
      · contradiction
      · simp [vis]
      · have hu := of_decide_eq_true hi
        exact ⟨constant_of_residue_zero _ hu j r,
          constant_of_residue_zero _ ((eq i).symm.trans hu) j r⟩) (by
      rintro ((i | i) | i) hi
      · simpa only [vis, Sum.elim_inl, weight_eq_sum_toNat] using hc u v i
      · contradiction
      · exact weight_eq_of_residue_ne_zero _ _ (eq i) (of_decide_eq_false hi)) hd
    simp only [fun j => (hz _).mpr (hX u j), fun j => (hz _).mpr (hX v j),
      Finset.sum_const_zero, add_zero] at hsum
    have hzero := (add_eq_zero_iff_of_nonneg_left (Finset.sum_nonneg fun _ _ => hn _)
      (Finset.sum_nonneg fun _ _ => hn _)).mp hsum.symm
    refine (PMF.support_map _ _).symm ▸ ⟨exchangeColumns d (X u) (X v) r, (hz _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hn _).mp hzero.1 r (Finset.mem_univ _)),
      funext fun i => by cases i <;> simp [exchangeColumns, d, vis]⟩
  have hcard := Fintype.card_le_of_injective tag fun u v e =>
    hs u v (cross u v e) (cross v u e.symm)
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  exact hcard.trans (Nat.pow_le_pow_right ht hl)

/-- **Direct product for graph distributions.** For each function take a family of
distinct outputs and, for each selected output, `t` preimages whose column counts
do not depend on that output. The product of the family sizes is at most `t ^ m`.
A Boolean function with matching lists of positive and negative examples contributes
a factor of two. -/
theorem prod_card_le_pow_of_graph [Finite ι] [Finite κ] {J : Type*} [Fintype J]
    {U : J → Type*} [∀ j, Fintype (U j)] {p : PMF ((J × ι) ⊕ (J × κ) → Bool)}
    (f : J → (ι → Bool) → κ → Bool)
    (hp : ∀ x, x ∈ p.support ↔
      ∀ j, f j (fun i => x (.inl (j, i))) = fun k => x (.inr (j, k)))
    (ht : 0 < t) (a : ∀ j, U j → Fin t → ι → Bool) (b : ∀ j, U j → κ → Bool)
    (hb : ∀ j, Function.Injective (b j)) (hf : ∀ j u r, f j (a j u r) = b j u)
    (hc : ∀ j u v i, ∑ r, (a j u r i).toNat = ∑ r, (a j v r i).toNat)
    (h : localizationComplexity 2 p ≤ m) : ∏ j, Fintype.card (U j) ≤ t ^ m := by
  classical
  let A (u : ∀ j, U j) (r : Fin t) (ji : J × ι) := a ji.1 (u ji.1) r ji.2
  let B (u : ∀ j, U j) (jk : J × κ) := b jk.1 (u jk.1) jk.2
  rw [← Fintype.card_pi]
  refine card_le_pow_of_column_counts ht A B
    (fun u r => (hp _).mpr fun j => hf j (u j) r)
    (fun u v ji => hc ji.1 (u ji.1) (v ji.1) ji.2) ?_ h
  intro u v huv _
  funext j
  exact hb j ((hf j (u j) ⟨0, ht⟩).symm.trans ((hp _).mp (huv ⟨0, ht⟩) j))

-- Concrete regime witness: two copies of 2-bit XOR cannot be localized with one hidden bit
-- (`2 ^ 2 = 4 ≰ 2 ^ 1`), verifying joint satisfiability and non-triviality of the bound.
private example :
    let p : PMF ((Fin 2 × Fin 2) ⊕ (Fin 2 × Unit) → Bool) :=
      (Cslib.Probability.PMF.uniformOfFintype (Fin 2 × Fin 2 → Bool)).map fun x =>
        Sum.elim x fun jk => x (jk.1, 0) ^^ x (jk.1, 1)
    ¬ localizationComplexity 2 p ≤ (1 : ℕ) := by
  intro p h
  have hp : ∀ x, x ∈ p.support ↔
      ∀ j : Fin 2, (fun _ : Unit => x (.inl (j, 0)) ^^ x (.inl (j, 1))) =
        fun k => x (.inr (j, k)) := by
    intro x
    rw [PMF.support_map, Set.mem_image]
    constructor
    · rintro ⟨y, _, rfl⟩ j
      rfl
    · intro hx
      refine ⟨fun ji => x (.inl ji), ?_, ?_⟩
      · simp [Cslib.Probability.PMF.uniformOfFintype]
      · funext z
        cases z with
        | inl ji => rfl
        | inr jk => exact congrFun (hx jk.1) jk.2
  have hle := prod_card_le_pow_of_graph (J := Fin 2) (ι := Fin 2) (κ := Unit)
    (U := fun _ => Bool) (t := 2) (m := 1)
    (fun _ x _ => x 0 ^^ x 1) hp (by decide)
    (fun _ u r i => if i = 0 then decide (r = 1) else (decide (r = 1) ^^ u))
    (fun _ u _ => u)
    (fun _ _ _ he => congrFun he ())
    (by decide) (by decide) h
  norm_num at hle

end Cslib.BitString
