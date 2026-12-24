/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Anticoncentration
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.Product.Resample
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset

/-!
# Averaging and conical juntas

Each node `u` has a table in `X u`, and `τ u i` is a random table whose true entry is `i`. Let `F s`
be the mean of a function
`f` of all the tables, when the true entries are `s`. At one node, we split the mean into its least
value over all true
entries, and an excess. Doing so at every node in turn writes `F` as a sum of nonnegative weights,
one for each subcube. If
the position of the true entry is random, every excess is small, so that subcubes which fix many
nodes have almost no weight.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Function Cslib.Probability

/-! ## One node -/

section OneNode
variable {Ω I X : Type} [Fintype Ω] [Fintype X]

/-- For a random position `r`, the table `τ r i` hides its true entry `i`. In mean square, the mean
of a function over this
table is not much larger than the function is under `ν`, and it hardly depends on `i`. -/
structure Hides (ω : PMF Ω) (τ : Ω → I → PMF X) (ν : PMF X) (K δ : ℝ) : Prop where
  bounded : ∀ (f : X → ℝ) i,
    (PMF.expect ω fun r => PMF.expect (τ r i) f ^ 2) ≤ K * PMF.expect ν fun x => f x ^ 2
  close : ∀ (f : X → ℝ) i i', (PMF.expect ω fun r =>
      (PMF.expect (τ r i) f - PMF.expect (τ r i') f) ^ 2) ≤
    K * δ * PMF.expect ν fun x => f x ^ 2

variable [Fintype I] [Nonempty I]

/-- The least mean of `f` over all true entries (for `none`), and the excess of the mean over it
when the true entry is `i`. -/
private def part (τ : I → PMF X) (f : X → ℝ) : Option I → ℝ
  | none => univ.inf' univ_nonempty fun i => PMF.expect (τ i) f
  | some i => PMF.expect (τ i) f - univ.inf' univ_nonempty fun i => PMF.expect (τ i) f

private theorem part_add_part (τ : I → PMF X) (f : X → ℝ) (i : I) :
    part τ f none + part τ f (some i) = PMF.expect (τ i) f := add_sub_cancel ..

private theorem part_nonneg (τ : I → PMF X) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : ∀ o, 0 ≤ part τ f o
  | none => le_inf' univ_nonempty _ fun _ _ => PMF.sum_toReal_mul_nonneg _ fun x _ => hf x
  | some i => sub_nonneg.2 (inf'_le (fun i => PMF.expect (τ i) f) (mem_univ i))

/-- In mean square, the least mean is bounded and the excess is small. -/
private theorem Hides.part_sq_le {ω : PMF Ω} {τ : Ω → I → PMF X} {ν : PMF X} {K δ : ℝ}
    (h : Hides ω τ ν K δ) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (o : Option I) :
    (PMF.expect ω fun r => part (τ r) f o ^ 2) ≤
      K * (if o.isSome then Fintype.card I * δ else 1) * PMF.expect ν fun x => f x ^ 2 := by
  cases o with
  | none =>
    obtain ⟨i⟩ := ‹Nonempty I›
    refine le_trans (PMF.expect_mono ω fun r => ?_) ((h.bounded f i).trans_eq (by simp))
    exact pow_le_pow_left₀ (part_nonneg _ hf none)
      (inf'_le (fun i => PMF.expect (τ r i) f) (mem_univ i)) 2
  | some i =>
    calc (PMF.expect ω fun r => part (τ r) f (some i) ^ 2)
        ≤ PMF.expect ω fun r => ∑ i', (PMF.expect (τ r i) f - PMF.expect (τ r i') f) ^ 2 :=
          PMF.expect_mono ω fun r => by
          obtain ⟨i', mem, least⟩ :=
            exists_mem_eq_inf' univ_nonempty fun i => PMF.expect (τ r i) f
          rw [part, least]
          exact single_le_sum (f := fun i' =>
              (PMF.expect (τ r i) f - PMF.expect (τ r i') f) ^ 2) (fun _ _ => sq_nonneg _) mem
      _ ≤ ∑ _i' : I, K * δ * PMF.expect ν fun x => f x ^ 2 :=
          (PMF.expect_sum _ _ _).trans_le (sum_le_sum fun i' _ => h.close f i i')
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, Option.isSome_some, ite_true]; ring

end OneNode

/-! ## Conical juntas -/

variable {V : Type} [DecidableEq V] {I I' X Ω : V → Type}

/-- The partial assignment that fixes the nodes in `T` to their values in `s`. -/
@[expose] def fixOn (T : Finset V) (s : ∀ u, I u) (u : V) : Option (I u) :=
  if u ∈ T then some (s u) else none

/-- A conical junta of degree `k` is a nonnegative combination of the indicators of subcubes that
fix at most `k` nodes. -/
@[expose] def IsConicalJunta [Fintype V] (k : ℕ) (g : (∀ u, I u) → ℝ) : Prop :=
  ∃ c : (∀ u, Option (I u)) → ℝ, (∀ σ, 0 ≤ c σ) ∧ ∀ s, g s = ∑ T : Finset V with #T ≤ k,
      c (fixOn T s)

/-- The random function `F` exceeds a conical junta of degree `k` by an error whose expectation is
at most `ε`. -/
@[expose] def NearConicalJunta [Fintype V] {R : Type} [Fintype R] (ρ : PMF R) (F : R → (∀ u,
    I u) → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ error : R → ℝ, PMF.expect ρ error ≤ ε ∧ ∀ r, ∃ g, IsConicalJunta k g ∧ ∀ s,
      g s ≤ F r s ∧ F r s ≤ g s + error r

/-- The values at each node may be renamed, in a way that depends on the randomness. -/
theorem NearConicalJunta.rename [Fintype V] {R : Type} [Fintype R] {ρ : PMF R} {F : R → (∀ u,
    I u) → ℝ} {k : ℕ} {ε : ℝ}
    (h : NearConicalJunta ρ F k ε) (φ : R → ∀ u, I' u → I u) : NearConicalJunta ρ (fun r s =>
        F r fun u => φ r u (s u)) k ε := by
  obtain ⟨error, small, near⟩ := h
  refine ⟨error, small, fun r => ?_⟩
  obtain ⟨g, ⟨c, nonneg, eq⟩, between⟩ := near r
  refine ⟨fun s =>
      g fun u =>
      φ r u (s u), ⟨fun σ => c fun u => (σ u).map (φ r u), fun _ => nonneg _, fun s => ?_⟩,
    fun _ => between _⟩
  refine (eq _).trans (sum_congr rfl fun T _ => congrArg c (funext fun u => ?_))
  by_cases hu : u ∈ T <;> simp [fixOn, hu]

/-! ## The weights of the subcubes -/

variable [∀ u, Fintype (I u)] [∀ u, Nonempty (I u)] [∀ u, Fintype (X u)] {f : (∀ u, X u) → ℝ}

/-- The weight of the subcube `σ` after the nodes in the list have been expanded, from last to
first. It is still a function
of the tables `x` at the other nodes. -/
def weight (τ : ∀ u, I u → PMF (X u)) (σ : ∀ u, Option (I u)) (f : (∀ u, X u) → ℝ) : List V → (∀ u,
    X u) → ℝ
  | [], x => f x
  | u :: l, x => part (τ u) (fun y => weight τ σ f l (update x u y)) (σ u)

private theorem weight_nonneg (τ : ∀ u, I u → PMF (X u)) (σ : ∀ u, Option (I u)) (hf : ∀ x,
    0 ≤ f x) : ∀ l x, 0 ≤ weight τ σ f l x
  | [], x => hf x
  | _ :: l, _ => part_nonneg _ (fun _ => weight_nonneg τ σ hf l _) _

private theorem weight_congr {τ τ' : ∀ u, I u → PMF (X u)} {σ σ' : ∀ u, Option (I u)} {l : List V}
    (h : ∀ u ∈ l, τ u = τ' u ∧ σ u = σ' u) : weight τ σ f l = weight τ' σ' f l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    funext x
    simp only [weight, ih fun w hw => h w (.tail _ hw), h u (.head _)]

variable [Fintype V]

/-- The weights of the subcubes that contain `s` add up to the mean of `f` when the true entries are
`s`. -/
private theorem sum_weight (τ : ∀ u, I u → PMF (X u)) (s : ∀ u, I u) {l : List V} (hl : l.Nodup)
    (x : ∀ u, X u) :
    ∑ T ∈ l.toFinset.powerset, weight τ (fixOn T s) f l x =
      PMF.expect (PMF.pi fun u => τ u (s u)) fun y => f fun u => if u ∈ l then y u else x u := by
  induction l generalizing x with
  | nil => simp [weight, PMF.expect_const]
  | cons u l ih =>
    obtain ⟨new, hl⟩ := List.nodup_cons.1 hl
    have pair (T) (hT : T ∈ l.toFinset.powerset) :
        weight τ (fixOn T s) f (u :: l) x + weight τ (fixOn (insert u T) s) f (u :: l) x =
          PMF.expect (τ u (s u)) fun a => weight τ (fixOn T s) f l (update x u a) := by
      have free : fixOn T s u = none := ite_eq_right fun hu =>
          new (List.mem_toFinset.1 (mem_powerset.1 hT hu))
      have fixed : fixOn (insert u T) s u = some (s u) := ite_eq_left (mem_insert_self u T)
      have same : weight τ (fixOn (insert u T) s) f l = weight τ (fixOn T s) f l :=
        weight_congr fun w hw => by simp [fixOn, ne_of_mem_of_not_mem hw new]
      rw [weight, weight, free, fixed, same, part_add_part]
    rw [List.toFinset_cons, sum_powerset_insert (mt List.mem_toFinset.1 new), ← sum_add_distrib,
        sum_congr rfl pair, ← PMF.expect_sum]
    simp only [ih hl]
    rw [PMF.expect_comm]
    refine .trans ?_ (PMF.sum_pi_mul_update _ u _).symm
    refine PMF.sum_toReal_mul_congr_support _ fun y _ =>
      PMF.sum_toReal_mul_congr_support _ fun a _ => congrArg f (funext fun w => ?_)
    obtain rfl | ne := eq_or_ne w u
    · simp [new]
    · simp [ne]

variable [∀ u, Fintype (Ω u)] {ρ : ∀ u, PMF (Ω u)} {τ : (∀ u, Ω u) → ∀ u, I u → PMF (X u)}
  {ν : ∀ u, PMF (X u)} {K ε : ℝ} {δ : V → ℝ}

/-- Inequality (3.1): a weight picks up a small factor from every node that its subcube fixes. -/
theorem weight_sq_le (hides : ∀ ω u, Hides (ρ u) (fun r =>
    τ (update ω u r) u) (ν u) K (δ u)) (hK : 0 ≤ K) (hδ : ∀ u, 0 ≤ δ u)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (σ : ∀ u, Option (I u)) {l : List V}
    (order : l.Pairwise fun u w => ∀ ω r, τ (update ω u r) w = τ ω w) :
    (PMF.expect (PMF.pi ρ) fun ω => PMF.expect (PMF.pi ν) fun x => weight (τ ω) σ f l x ^ 2) ≤
      (l.map fun u => K * if (σ u).isSome then Fintype.card (I u) * δ u else 1).prod := by
  induction order with
  | nil => exact PMF.sum_toReal_mul_le_of_support _ fun _ _ =>
      PMF.sum_toReal_mul_le_of_support _ fun x _ => pow_le_one₀ (hf x).1 (hf x).2
  | @cons u l independent _ ih =>
    rw [List.map_cons, List.prod_cons]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (mul_nonneg hK ?_))
    -- What has been expanded so far does not depend on the position at `u`, which we can therefore
    -- draw last.
    · have same (ω r) : weight (τ (update ω u r)) σ f l = weight (τ ω) σ f l :=
        weight_congr fun w hw => ⟨independent w hw ω r, rfl⟩
      refine (PMF.sum_pi_mul_update ρ u _).trans_le ?_
      rw [← PMF.expect_const_mul]
      refine PMF.expect_mono _ fun ω => ?_
      change PMF.expect (ρ u) _ ≤ _
      rw [PMF.expect_comm]
      refine (PMF.expect_mono _ fun x => ?_).trans_eq ((PMF.expect_const_mul _ _ _).trans
        (congrArg (_ * ·) (PMF.sum_pi_mul_update ν u fun x => weight (τ ω) σ f l x ^ 2).symm))
      simp only [weight, same]
      exact (hides ω u).part_sq_le (fun _ => weight_nonneg _ _ (fun x => (hf x).1) _ _) (σ u)
    · split_ifs
      exacts [mul_nonneg (Nat.cast_nonneg _) (hδ u), zero_le_one]

/-- The same bound for the expectation of a weight, by Jensen's inequality. -/
private theorem weight_le (hides : ∀ ω u, Hides (ρ u) (fun r =>
    τ (update ω u r) u) (ν u) K (δ u)) (hK : 1 ≤ K) (hε : 0 ≤ ε)
    (hδ : ∀ u, 0 ≤ δ u ∧ Fintype.card (I u) ^ 3 * δ u ≤ ε ^ 2) (hf : ∀ x,
        0 ≤ f x ∧ f x ≤ 1) (σ : ∀ u, Option (I u))
    {l : List V} (nodup : l.Nodup) (order : l.Pairwise fun u w =>
        ∀ ω r, τ (update ω u r) w = τ ω w) :
    (PMF.expect (PMF.pi ρ) fun ω => PMF.expect (PMF.pi ν) (weight (τ ω) σ f l)) ≤
      ∏ u ∈ l.toFinset, K * if (σ u).isSome then ε / Fintype.card (I u) else 1 := by
  have K₀ : 0 ≤ K := zero_le_one.trans hK
  have factor (u) : 0 ≤ if (σ u).isSome then ε / Fintype.card (I u) else 1 := by
    split_ifs
    exacts [div_nonneg hε (Nat.cast_nonneg _), zero_le_one]
  have excess (u) : 0 ≤ if (σ u).isSome then Fintype.card (I u) * δ u else 1 := by
    split_ifs
    exacts [mul_nonneg (Nat.cast_nonneg _) (hδ u).1, zero_le_one]
  have moment := weight_sq_le hides K₀ (fun u => (hδ u).1) hf σ order
  refine (abs_le_of_sq_le_sq' ?_ (prod_nonneg fun u _ => mul_nonneg K₀ (factor u))).2
  refine ((PMF.sq_expect_le_expect_sq _ _).trans ((PMF.expect_mono _ fun ω =>
      PMF.sq_expect_le_expect_sq _ _).trans moment)).trans ?_
  rw [← List.prod_toFinset _ nodup, ← prod_pow]
  refine prod_le_prod₀ (fun u _ => mul_nonneg K₀ (excess u)) fun u _ => ?_
  rw [mul_pow]
  refine mul_le_mul (le_self_pow₀ hK two_ne_zero) ?_ (excess u) (sq_nonneg K)
  split_ifs
  · rw [div_pow, le_div_iff₀ (pow_pos (Nat.cast_pos.2 Fintype.card_pos) 2)]
    linarith [(hδ u).2]
  · simp

/-- The partial assignments with the domain `T`. -/
private def withDomain (I : V → Type) [∀ u, Fintype (I u)] (T : Finset V) :
    Finset (∀ u, Option (I u)) :=
  Fintype.piFinset fun u => if u ∈ T then univ.map .some else {none}

/-- The sum of these bounds over the subcubes that fix the nodes in `T`. -/
private theorem sum_withDomain (T : Finset V) :
    (∑ σ ∈ withDomain I T, ∏ u,
        K * if (σ u).isSome then ε / Fintype.card (I u) else 1) = K ^ Fintype.card V * ε ^ #T := by
  rw [withDomain, ← prod_univ_sum _ fun u (o : Option (I u)) =>
      K * if o.isSome then ε / Fintype.card (I u) else 1,
    prod_congr rfl (g := fun u => K * if u ∈ T then ε else 1), prod_mul_distrib, prod_ite_mem]
  · simp
  · intro u _
    have : (Fintype.card (I u) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    by_cases hu : u ∈ T <;> simp [hu]
    field_simp

private theorem exists_list_sorted_by (rank : V → ℕ) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = univ ∧ l.Pairwise fun u w => rank u ≤ rank w := by
  let le (u w) := decide (rank u ≤ rank w)
  refine ⟨univ.toList.mergeSort le, (List.mergeSort_perm _ _).nodup_iff.2 (nodup_toList _),
      by ext; simp, ?_⟩
  simpa [le] using List.pairwise_mergeSort (le :=
      le) (by simp [le]; omega) (by simp [le]; omega) (univ : Finset V).toList

/-- **Lemma 3.1.** Let the positions `ω u` be independent. The table at a node may depend on its own
position and on those of
the nodes of higher rank. If every table hides its true entry well, then the mean of `f` is close to
a conical junta of the
true entries. -/
theorem averaging (rank : V → ℕ) (order : ∀ u w, u ≠ w → rank u ≤ rank w → ∀ ω r,
    τ (update ω u r) w = τ ω w)
    (hides : ∀ ω u, Hides (ρ u) (fun r =>
        τ (update ω u r) u) (ν u) K (δ u)) (hK : 1 ≤ K) (hε : 0 ≤ ε ∧ ε ≤ 1)
    (hδ : ∀ u, 0 ≤ δ u ∧ Fintype.card (I u) ^ 3 * δ u ≤ ε ^ 2) (hf : ∀ x,
        0 ≤ f x ∧ f x ≤ 1) (k : ℕ) :
    NearConicalJunta (PMF.pi ρ) (fun ω s =>
        PMF.expect (PMF.pi fun u => τ ω u (s u)) f) k ((2 * K) ^ Fintype.card V * ε ^ (k + 1)) :=
    by
  have K₀ : 0 ≤ K ^ Fintype.card V := pow_nonneg (zero_le_one.trans hK) _
  -- Expand the nodes in the order of decreasing rank.
  obtain ⟨l, nodup, all, sorted⟩ := exists_list_sorted_by rank
  have independent := (List.Pairwise.and nodup sorted).imp fun h => order _ _ h.1 h.2
  let c (ω σ) := PMF.expect (PMF.pi ν) (weight (τ ω) σ f l)
  have nonneg (ω σ) : 0 ≤ c ω σ :=
    PMF.sum_toReal_mul_nonneg _ fun x _ => weight_nonneg _ _ (fun x => (hf x).1) l x
  have total (ω s) : PMF.expect (PMF.pi fun u => τ ω u (s u)) f = ∑ T, c ω (fixOn T s) := by
    have mem (u) : u ∈ l := List.mem_toFinset.1 (all ▸ mem_univ u)
    rw [← PMF.expect_sum, ← powerset_univ, ← all]
    simp [sum_weight (τ ω) s nodup, mem, PMF.expect_const]
  have one_domain (T : Finset V) : (PMF.expect (PMF.pi ρ) fun ω =>
      ∑ σ ∈ withDomain I T, c ω σ) ≤ K ^ Fintype.card V * ε ^ #T := by
    rw [PMF.expect_sum, ← sum_withDomain (I := I), ← all]
    exact sum_le_sum fun σ _ => weight_le hides hK hε.1 hδ hf σ nodup independent
  -- The error is the total weight of the subcubes that are not narrow.
  refine ⟨fun ω => ∑ T : Finset V with ¬#T ≤ k, ∑ σ ∈ withDomain I T, c ω σ, ?_,
    fun ω => ⟨_, ⟨c ω, nonneg ω, fun _ => rfl⟩, fun s => ?_⟩⟩
  · calc _ ≤ ∑ _T : Finset V with ¬#_T ≤ k, K ^ Fintype.card V * ε ^ (k + 1) := by
          rw [PMF.expect_sum]
          refine sum_le_sum fun T hT => (one_domain T).trans (mul_le_mul_of_nonneg_left ?_ K₀)
          exact pow_le_pow_of_le_one hε.1 hε.2 (not_le.1 (mem_filter.1 hT).2)
      _ ≤ ∑ _T : Finset V, K ^ Fintype.card V * ε ^ (k + 1) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
              mul_nonneg K₀ (pow_nonneg hε.1 _)
      _ = _ := by simp [mul_pow, mul_assoc]
  · dsimp only
    rw [total, ← sum_filter_add_sum_filter_not univ fun T : Finset V => #T ≤ k]
    refine ⟨le_add_of_nonneg_right (sum_nonneg fun _ _ =>
        nonneg _ _), add_le_add le_rfl (sum_le_sum fun T _ => ?_)⟩
    refine single_le_sum (fun σ _ => nonneg ω σ) (Fintype.mem_piFinset.2 fun u => ?_)
    by_cases hu : u ∈ T <;> simp [fixOn, hu]

end MonotoneMatching

end Cslib.CryptoNotes
