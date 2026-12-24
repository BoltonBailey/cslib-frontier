/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Averaging
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Density
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Tables
public import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Probability.PMF.Anticoncentration
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.EfronStein
import CslibFrontier.Probability.Product.Resample
public import Mathlib.Basic.Finite.Prod

/-!
# Long tables hide their true entries

A function of a table cannot be strongly correlated with many of its entries. So if the position of
the true entry is random, then
that entry makes almost no difference. These are the estimates at one node in Lemmas 4.6 and 4.7.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Function Cslib.Probability

/-- The variance of `f` that is explained by the entry `l` alone, when the entries are independent
with the laws `μ`. -/
def explained {L Λ : Type} [Fintype L] [DecidableEq L] [Fintype Λ] (μ : L → PMF Λ)
    (f : (L → Λ) → ℝ) (l : L) : ℝ :=
  PMF.variance (μ l) fun a => PMF.expect (PMF.pi μ) fun x => f (update x l a)

/-- Inequality (3.2), for any independent entries: the variances explained by the single entries
add up to at most the second moment (`Cslib.Probability.PMF.sum_variance_expect_update_le`). -/
theorem sum_explained_le {L Λ : Type} [Fintype L] [DecidableEq L] [Fintype Λ] (μ : L → PMF Λ)
    (f : (L → Λ) → ℝ) :
    ∑ l, explained μ f l ≤ PMF.expect (PMF.pi μ) fun x => f x ^ 2 :=
  (PMF.sum_variance_expect_update_le μ f).trans (PMF.variance_le_expect_sq _ f)

/-- To hide the true entry, it is enough that the table has bounded density, and that the mean of
every function is close to a number that does not depend on the true entry. -/
private theorem Hides.of_center {Ω I X : Type} [Fintype Ω] [Fintype X] {ω : PMF Ω}
    {τ : Ω → I → PMF X} {ν : PMF X} {K δ : ℝ}
    (density : ∀ i (f : X → ℝ), (∀ x, 0 ≤ f x) →
      (PMF.expect ω fun r => PMF.expect (τ r i) f) ≤ K * PMF.expect ν f)
    (center : ∀ f : X → ℝ, ∃ m : Ω → ℝ, ∀ i, (PMF.expect ω fun r =>
        (PMF.expect (τ r i) f - m r) ^ 2) ≤ K * (δ / 4) * PMF.expect ν fun x => f x ^ 2) :
    Hides ω τ ν K δ where
  bounded f i := (PMF.expect_mono ω fun _ => PMF.sq_expect_le_expect_sq _ f).trans
    (density i _ fun _ => sq_nonneg _)
  close f i i' := by
    obtain ⟨m, near⟩ := center f
    refine (PMF.expect_mono ω (g := fun r => 2 * (PMF.expect (τ r i) f - m r) ^ 2 +
        2 * (PMF.expect (τ r i') f - m r) ^ 2) fun r => ?_).trans ?_
    · linarith [sq_nonneg (PMF.expect (τ r i) f + PMF.expect (τ r i') f - 2 * m r)]
    · rw [PMF.expect_add, PMF.expect_const_mul, PMF.expect_const_mul]
      linarith [near i, near i']

/-! ## Tables with uniform decoys -/

section Decoys
variable {J Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ] [Nonempty Λ]

private theorem expect_tableWith (j : J) (f : (J → Λ) → ℝ) :
    (PMF.expect (PMF.uniformOfFintype Λ) fun a => PMF.expect (tableWith (j, a)) f) =
      PMF.expect (PMF.uniformOfFintype (J → Λ)) f := by
  have row (a : Λ) : PMF.expect (tableWith (j, a)) f =
      PMF.expect (PMF.uniformOfFintype (J → Λ)) fun x => f (update x j a) :=
    PMF.sum_map_mul _ _ f
  simp only [row]
  rw [PMF.expect_comm, ← PMF.pi_uniformOfFintype]
  exact (PMF.sum_pi_mul_update (fun _ => PMF.uniformOfFintype Λ) j f).symm

/-- If the position and the true entry have bounded density, then a table of length `J` hides the
true entry up to `4 / J`. -/
theorem hides_tableWith [Nonempty J] {Ω I : Type} [Fintype Ω] {ω : PMF Ω} {y : Ω → I → J × Λ}
    {K : ℝ} (hK : 0 ≤ K)
    (density : ∀ i, DensityAtMost K (ω.map (y · i)) (PMF.uniformOfFintype (J × Λ))) :
    Hides ω (fun r i => tableWith (y r i)) (PMF.uniformOfFintype (J → Λ)) K
      (4 / Fintype.card J) := by
  have pair (g : J × Λ → ℝ) : PMF.expect (PMF.uniformOfFintype (J × Λ)) g =
      PMF.expect (PMF.uniformOfFintype J) fun j =>
        PMF.expect (PMF.uniformOfFintype Λ) fun a => g (j, a) := by
    rw [← PMF.uniformOfFintype_prod]
    simp only [PMF.expect, PMF.sum_bind_mul, PMF.sum_map_mul]
  refine .of_center (fun i f hf => ?_) fun f =>
    ⟨fun _ => PMF.expect (PMF.uniformOfFintype (J → Λ)) f, fun i => ?_⟩
  · refine (PMF.sum_map_mul ω (y · i) _).symm.trans_le
      (((density i).expect_le (f := fun y => PMF.expect (tableWith y) f) fun y =>
        PMF.sum_toReal_mul_nonneg _ fun x _ => hf x).trans_eq ?_)
    simp only [pair, expect_tableWith, PMF.expect_const]
  · have entry (j : J) :
        (PMF.expect (PMF.uniformOfFintype Λ) fun a =>
            (PMF.expect (tableWith (j, a)) f -
              PMF.expect (PMF.uniformOfFintype (J → Λ)) f) ^ 2) =
          explained (fun _ => PMF.uniformOfFintype Λ) f j := by
      have row (a : Λ) : PMF.expect (tableWith (j, a)) f =
          PMF.expect (PMF.pi fun _ : J => PMF.uniformOfFintype Λ) fun x => f (update x j a) := by
        rw [PMF.pi_uniformOfFintype]
        exact PMF.sum_map_mul _ _ f
      rw [← expect_tableWith j f, explained]
      simp only [row]
      rfl
    calc _ ≤ K * PMF.expect (PMF.uniformOfFintype (J × Λ)) fun y =>
            (PMF.expect (tableWith y) f - PMF.expect (PMF.uniformOfFintype (J → Λ)) f) ^ 2 :=
          (PMF.sum_map_mul _ _ _).symm.trans_le ((density i).expect_le fun _ => sq_nonneg _)
      _ = K * ((∑ j, explained (fun _ => PMF.uniformOfFintype Λ) f j) / Fintype.card J) := by
          rw [pair]
          simp only [entry]
          rw [PMF.expect_uniformOfFintype, Fintype.expect_eq_sum_div_card]
      _ ≤ K * ((PMF.expect (PMF.uniformOfFintype (J → Λ)) fun x => f x ^ 2) / Fintype.card J) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (PMF.pi_uniformOfFintype (α := fun _ : J => Λ) ▸ sum_explained_le _ f)
            (Nat.cast_nonneg _)) hK
      _ = _ := by ring

end Decoys

/-! ## Tables of allowed values -/

/-- The parameter `κ` at one node: which `J` of the `L` blocks are external, and the values that are
allowed at the internal ones. -/
structure Layout (J L W : Type) where
  /-- The blocks that are external. -/
  external : J ↪ L
  /-- The values that are allowed at each block. -/
  allowed : L → Allowed W

instance {J L W : Type} [Fintype J] [Fintype L] [DecidableEq L] [Fintype W] :
    Fintype (Layout J L W) :=
  Fintype.ofEquiv ((J ↪ L) × (L → Allowed W))
    ⟨fun p => ⟨p.1, p.2⟩, fun κ => (κ.external, κ.allowed), fun _ => rfl, fun _ => rfl⟩

section AllowedValues
variable {J L W : Type} [DecidableEq L]

open Classical in
/-- The paper's sets `Y`. The external block `j` is active and has the allowed values `a`, and the
other external blocks are empty. -/
def Layout.showing (κ : Layout J L W) (j : J) (a : Allowed W) : L → Allowed W :=
  update (fun l => if l ∈ Set.range κ.external then .empty else κ.allowed l) (κ.external j) a

variable [Fintype L] [Fintype W]

private theorem expect_tableIn_update (y : L → Allowed W) (l : L) (a : Allowed W)
    (f : (L → Option W) → ℝ) :
    PMF.expect (tableIn (update y l a)) f =
      PMF.expect a.sample fun b => PMF.expect (tableIn y) fun x => f (update x l b) := by
  have : (fun l' => (update y l a l').sample) = update (fun l' => (y l').sample) l a.sample :=
    funext fun l' => by by_cases h : l' = l <;> simp [h]
  rw [tableIn, this, ← PMF.bind_pure (PMF.pi (update _ l _)), ← PMF.bind_pi_function_update]
  simp only [PMF.expect, PMF.sum_bind_mul, PMF.sum_pure_toReal_mul (mem_univ _)]
  rfl

private theorem expect_sample_either (w : W) (g : Option W → ℝ) :
    PMF.expect (Allowed.sample (.either w)) g = (g none + g (some w)) / 2 := by
  rw [Allowed.sample]
  exact (PMF.sum_map_mul _ _ g).trans (PMF.expect_uniformOfFintype_bool _)

/-- The difference that an entry `w` makes is measured by the variance that it explains when it may
be either `⊥` or `w`. -/
private theorem sq_sub_eq_explained (y : L → Allowed W) (l : L) (w : W) (f : (L → Option W) → ℝ) :
    (PMF.expect (tableIn (update y l (.only w))) f -
        PMF.expect (tableIn (update y l .empty)) f) ^ 2 =
      4 * explained (fun l' => (update y l (.either w) l').sample) f l := by
  have others (b) :
      (PMF.expect (tableIn (update y l (.either w))) fun x => f (update x l b)) =
        PMF.expect (tableIn y) fun x => f (update x l b) := by
    simp only [expect_tableIn_update, update_idem, PMF.expect_const]
  rw [explained, ← tableIn, funext others, update_self, expect_tableIn_update,
    expect_tableIn_update]
  change _ = 4 * PMF.expect _ fun b => (_ - PMF.expect _ _) ^ 2
  simp only [expect_sample_either]
  simp only [Allowed.sample, PMF.expect_pure]
  ring

variable [Fintype J] [Nonempty W]

private theorem one_le_mass_allowedLaw (a : Allowed W) :
    1 ≤ 4 * Fintype.card W * (allowedLaw W a).toReal := by
  obtain ⟨p, hp⟩ : ∃ p : W × Fin 4, ![.empty, .only p.1, .either p.1, .either p.1] p.2 = a := by
    cases a with
    | empty => exact ⟨(Classical.arbitrary W, 0), rfl⟩
    | only w => exact ⟨(w, 1), rfl⟩
    | either w => exact ⟨(w, 2), rfl⟩
  have lower : PMF.uniformOfFintype W p.1 * PMF.uniformOfFintype (Fin 4) p.2 ≤ allowedLaw W a := by
    rw [allowedLaw, PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ p.1)
    gcongr
    rw [← hp]
    exact PMF.le_map_apply _ _ _
  have := ENNReal.toReal_mono ((allowedLaw W).apply_ne_top a) lower
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Fintype.card_fin] at this
  have card : (0 : ℝ) < Fintype.card W := Nat.cast_pos.2 Fintype.card_pos
  calc (1 : ℝ) = 4 * Fintype.card W * ((Fintype.card W : ℝ)⁻¹ * ((4 : ℕ) : ℝ)⁻¹) := by
        field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- Fixing the allowed values at the external blocks costs a factor that does not depend on `L`. -/
private theorem density_showing (ι : J ↪ L) (j : J) (a : Allowed W) :
    DensityAtMost ((4 * Fintype.card W) ^ Fintype.card J)
      ((PMF.pi fun _ : L => allowedLaw W).map fun y => Layout.showing ⟨ι, y⟩ j a)
      (PMF.pi fun _ : L => allowedLaw W) := by
  classical
  have fixed (b : Allowed W) : DensityAtMost (4 * Fintype.card W) (.pure b) (allowedLaw W) :=
    fun c => (PMF.toReal_apply_le_one _ _).trans (one_le_mass_allowedLaw c)
  have const (b : Allowed W) : (allowedLaw W).map (fun _ => b) = PMF.pure b :=
    PMF.map_const _ b
  have same : (allowedLaw W).map (fun b => b) = allowedLaw W := PMF.map_id _
  have entry (l : L) : DensityAtMost (if l ∈ univ.map ι then 4 * Fintype.card W else 1)
      ((allowedLaw W).map fun b => Layout.showing ⟨ι, fun _ => b⟩ j a l) (allowedLaw W) := by
    by_cases external : ∃ j', ι j' = l
    · by_cases active : l = ι j <;>
        simpa [Layout.showing, active, external, const] using fixed _
    · simpa [Layout.showing, external, Ne.symm (not_exists.1 external j), same] using
        DensityAtMost.of_eq rfl
  have := DensityAtMost.pi entry
  rw [prod_ite_mem, univ_inter, prod_const, card_map, card_univ, PMF.pi_map] at this
  exact this

/-- The external blocks are uniform, and the allowed values are independent. -/
def layoutLaw (J L W : Type) [Fintype J] [Fintype L] [Nonempty (J ↪ L)] [Fintype W] [Nonempty W] :
    PMF (Layout J L W) :=
  (PMF.uniformOfFintype (J ↪ L)).bind fun ι =>
    (PMF.pi fun _ : L => allowedLaw W).map fun y => ⟨ι, y⟩

variable [Nonempty (J ↪ L)]

theorem density_layoutLaw (j : J) (a : Allowed W) :
    DensityAtMost ((4 * Fintype.card W) ^ Fintype.card J)
      ((layoutLaw J L W).map (·.showing j a)) (PMF.pi fun _ : L => allowedLaw W) :=
  fun y => by
    rw [layoutLaw, PMF.map_bind, PMF.bind_apply_toReal]
    exact PMF.sum_toReal_mul_le_of_support _ fun ι _ => by
      rw [PMF.map_comp]
      exact density_showing ι j a y

/-- A table of `L` allowed values hides the entry of its active block up to `16 / L`. -/
theorem hides_tableIn {I : Type} (j : J) (w : I → W) {K : ℝ}
    (hK : (4 * Fintype.card W) ^ Fintype.card J ≤ K) :
    Hides (layoutLaw J L W) (fun κ i => tableIn (κ.showing j (.only (w i))))
      ((PMF.pi fun _ : L => allowedLaw W).bind tableIn) K (16 / Fintype.card L) := by
  have K₀ : 0 ≤ K := (pow_nonneg (mul_nonneg zero_le_four (Nat.cast_nonneg _)) _).trans hK
  have : Nonempty L := ⟨Classical.arbitrary (J ↪ L) j⟩
  -- The active block is uniform.
  have active (g : L → ℝ) : (PMF.expect (PMF.uniformOfFintype (J ↪ L)) fun ι => g (ι j)) =
      (∑ l, g l) / Fintype.card L := by
    refine (PMF.sum_map_mul _ (fun ι : J ↪ L => ι j) g).symm.trans ?_
    rw [PMF.uniformOfFintype_map_eq_uniformOfFinset_of_equiv _ univ
      univ_nonempty (fun _ => mem_univ _) fun l _ l' _ =>
        ⟨(Equiv.refl J).embeddingCongr (Equiv.swap l l'), fun ι => by
          simp [Equiv.swap_apply_eq_iff]⟩]
    exact (PMF.expect_uniformOfFintype g).trans (Fintype.expect_eq_sum_div_card g)
  refine .of_center (fun i f hf => by
      simpa only [PMF.expect, PMF.sum_map_mul, PMF.sum_bind_mul] using
        ((density_layoutLaw j (.only (w i))).mono hK).expect_le fun y =>
          PMF.sum_toReal_mul_nonneg (tableIn y) fun x _ => hf x)
    fun f => ⟨fun κ => PMF.expect (tableIn (κ.showing j .empty)) f, fun i => ?_⟩
  let D (l : L) (y : L → Allowed W) := 4 * explained (fun l' => (y l').sample) f l
  calc _ = PMF.expect (layoutLaw J L W) fun κ =>
        D (κ.external j) (κ.showing j (.either (w i))) :=
        PMF.sum_toReal_mul_congr_support _ fun κ _ => sq_sub_eq_explained _ _ _ _
    _ = PMF.expect (PMF.uniformOfFintype (J ↪ L)) fun ι =>
      PMF.expect (PMF.pi fun _ : L => allowedLaw W) fun y =>
        D (ι j) (Layout.showing ⟨ι, y⟩ j (.either (w i))) := by
        simp only [layoutLaw, PMF.expect, PMF.sum_bind_mul, PMF.sum_map_mul]
    _ ≤ PMF.expect (PMF.uniformOfFintype (J ↪ L)) fun ι =>
        K * PMF.expect (PMF.pi fun _ : L => allowedLaw W) (D (ι j)) :=
        PMF.expect_mono _ fun ι => (PMF.sum_map_mul _ _ _).symm.trans_le
          (((density_showing ι j (.either (w i))).mono hK).expect_le
            (f := D (ι j)) fun _ => mul_nonneg zero_le_four (PMF.variance_nonneg _ _))
    _ = K * ((PMF.expect (PMF.pi fun _ : L => allowedLaw W) fun y => ∑ l, D l y) /
        Fintype.card L) := by
        rw [PMF.expect_const_mul, active fun l => PMF.expect (PMF.pi fun _ => allowedLaw W) (D l),
          PMF.expect_sum]
    _ ≤ K * ((PMF.expect (PMF.pi fun _ : L => allowedLaw W) fun y =>
        4 * PMF.expect (tableIn y) fun x => f x ^ 2) / Fintype.card L) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (PMF.expect_mono _ fun y =>
            ?_) (Nat.cast_nonneg _)) K₀
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_explained_le _ f) zero_le_four
    _ = _ := by
        rw [PMF.expect_const_mul]
        simp only [PMF.expect, PMF.sum_bind_mul]
        simp only [← PMF.expect.eq_1]
        ring

end AllowedValues

end MonotoneMatching

end Cslib.CryptoNotes
