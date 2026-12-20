/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.MatchingIPGraph
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.BalancedRectangleCover
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.MatchingCrossEdges
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.PermMatrixLower
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-`ℤ` Lindsey Bound and All-`k` Syntactic Read-`k` Lower Bounds for `matchingIP`

Proves the pure-`ℤ` two-sided inner-product Lindsey bound (`boolIP_mono_rect_bound`), the
matching-induced `permIP` balanced-rectangle density bound
(`two_pow_sub_one_le_feet_of_permIP_cover`), and the all-`k` exponential lower bounds for
`matchingIP m` against syntactic read-`k` `NBP ∪ coNBP`
(`matchingIP_readK_nbp_coNbp_lower_bound` and `matchingIP_readK_nbp_coNbp_log_lower_bound`,
after Borodin–Razborov–Smolensky 1993, Jukna 1995, and Savický–Žák 2000).

## Main definitions

* `Cslib.BranchingPrograms.permIP`: `𝔽₂` inner product of a vertex payload `y : Fin (2 * m) → Bool`
  across the unordered edges of a permutation `μ : Equiv.Perm (Fin (2 * m))`.

## Main results

* `Cslib.BranchingPrograms.two_pow_sub_one_le_feet_of_permIP_cover`: reusable cover-size lower
  bound (`2 ^ (q - 1) ≤ feet.length`) whenever a left slice equals `permIP μP.val` and every
  balanced-rectangle foot contains at least `r ≥ q + 1` cross-edges of `μP`.
* `Cslib.BranchingPrograms.matchingIP_readK_nbp_coNbp_lower_bound`: for all `k ≥ 1`,
  `m ≥ 2176 * 4 ^ k`, and `b : Bool`, every syntactic read-`k` `NBP` computing
  `matchingIP m · = b` satisfies
  `2 ^ (m / (2176 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)`.
* `Cslib.BranchingPrograms.matchingIP_readK_nbp_coNbp_log_lower_bound`: logarithmic form
  `Nat.log 2 (m / (S + 1)) ≤ 2 * k + 2 * Nat.log 2 k + 15`.

## Implementation notes

* The Lindsey bound `boolIP_mono_rect_bound` works entirely in `ℤ` via `boolChi : Bool → ℤ`
  (`±1` characters), Mathlib's Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`), and character
  orthogonality (`sum_boolChi_boolIP`), avoiding `Real` or `Matrix` imports.
* Both `matchingIP` and `hamPathIP` share `permIP`, `two_pow_sub_one_le_feet_of_permIP_cover`,
  and the parameter-arithmetic lemmas (`two_pow_mul_sub_pow_le`, `feet_mul_sub_pow_lt`,
  `div_sixteen_mul_two_pow`, `readK_two_pow_setup`, `readK_matching_params`).
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Pure-`ℤ` Lindsey bound for shifted Boolean inner product -/

section BoolIPLindsey

private def boolChi (b : Bool) : ℤ := if b then -1 else 1

private theorem boolChi_xor (a b : Bool) : boolChi (xor a b) = boolChi a * boolChi b := by
  cases a <;> cases b <;> rfl

private theorem boolChi_sq (b : Bool) : boolChi b ^ 2 = 1 := by
  cases b <;> rfl

private theorem foldl_xor_add {α : Type*} (l : List α) (t₁ t₂ : α → Bool) :
    l.foldl (fun a p => if xor (t₁ p) (t₂ p) then !a else a) false =
      xor (l.foldl (fun a p => if t₁ p then !a else a) false)
        (l.foldl (fun a p => if t₂ p then !a else a) false) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rw [foldl_xor_bool rest (fun q => xor (t₁ q) (t₂ q)),
      foldl_xor_bool rest t₁, foldl_xor_bool rest t₂, ih]
    cases t₁ p <;> cases t₂ p <;>
      cases rest.foldl (fun a q => if t₁ q then !a else a) false <;>
      cases rest.foldl (fun a q => if t₂ q then !a else a) false <;> rfl

private theorem foldl_xor_flip_single {α : Type*}
    (l : List α) (hnd : l.Nodup) (f g : α → Bool) (a₀ : α) (ha₀ : a₀ ∈ l)
    (hdiff : f a₀ = !g a₀) (hsame : ∀ a ∈ l, a ≠ a₀ → f a = g a) :
    l.foldl (fun acc x => if f x then !acc else acc) false =
      !(l.foldl (fun acc x => if g x then !acc else acc) false) := by
  classical
  induction l with
  | nil => cases ha₀
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rw [foldl_xor_bool t f, foldl_xor_bool t g]
    by_cases ha : a = a₀
    · subst ha
      have heq_t : t.foldl (fun acc x => if f x then !acc else acc) false =
          t.foldl (fun acc x => if g x then !acc else acc) false := by
        rw [foldl_xor_eq_decide_countP, foldl_xor_eq_decide_countP]
        congr 3
        rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
        exact congrArg List.length <| List.filter_congr fun x hx =>
          hsame x (List.mem_cons_of_mem _ hx) (fun h => hnd.1 (h ▸ hx))
      rw [heq_t, hdiff]
      cases g a <;> cases t.foldl (fun acc x => if g x then !acc else acc) false <;> rfl
    · have ha₀t : a₀ ∈ t := (List.mem_cons.mp ha₀).resolve_left (Ne.symm ha)
      rw [hsame a (List.mem_cons_self ..) ha,
        ih hnd.2 ha₀t (fun x hx hne => hsame x (List.mem_cons_of_mem _ hx) hne)]
      cases g a <;> cases t.foldl (fun acc x => if g x then !acc else acc) false <;> rfl

private def boolIP {r : ℕ} (x y : Fin r → Bool) : Bool :=
  (List.finRange r).foldl (fun a i => if x i && y i then !a else a) false

private theorem boolIP_xor_right {r : ℕ} (x y₁ y₂ : Fin r → Bool) :
    boolIP x (fun i => xor (y₁ i) (y₂ i)) = xor (boolIP x y₁) (boolIP x y₂) := by
  simp only [boolIP]
  rw [← foldl_xor_add (List.finRange r) (fun i => x i && y₁ i) (fun i => x i && y₂ i)]
  congr 1
  funext a i
  rw [Bool.and_xor_distrib_left]

private theorem boolIP_update_true {r : ℕ} (x y : Fin r → Bool) (i₀ : Fin r) (hy : y i₀ = true) :
    boolIP (Function.update x i₀ (!x i₀)) y = !(boolIP x y) :=
  foldl_xor_flip_single (List.finRange r) (List.nodup_finRange r)
    (fun i => Function.update x i₀ (!x i₀) i && y i) (fun i => x i && y i) i₀
    (List.mem_finRange i₀) (by simp [hy]) fun i _ hne => by simp [Function.update_of_ne hne]

private theorem sum_boolChi_boolIP {r : ℕ} (d : Fin r → Bool) :
    (∑ x : Fin r → Bool, boolChi (boolIP x d)) = if d = fun _ => false then (2 ^ r : ℤ) else 0 := by
  by_cases hd : d = fun _ => false
  · subst hd
    have h0 : ∀ x : Fin r → Bool, boolIP x (fun _ => false) = false := fun x => by
      rw [boolIP, foldl_xor_eq_decide_countP]
      simp
    simp [h0, boolChi]
  · rw [ite_eq_right hd]
    have hex : ∃ i₀ : Fin r, d i₀ = true := by
      by_contra hall
      push Not at hall
      exact hd (funext fun i => Bool.eq_false_iff.mpr (hall i))
    obtain ⟨i₀, hi₀⟩ := hex
    let flip (x : Fin r → Bool) : Fin r → Bool := Function.update x i₀ (!x i₀)
    have hflip_invol : Function.Involutive flip := fun x =>
      funext fun i => by by_cases h : i = i₀ <;> simp [flip, h]
    have hneg : ∑ x : Fin r → Bool, boolChi (boolIP x d) =
        -(∑ x : Fin r → Bool, boolChi (boolIP x d)) := by
      calc ∑ x : Fin r → Bool, boolChi (boolIP x d)
          = ∑ x : Fin r → Bool, boolChi (boolIP (flip x) d) :=
            (Equiv.sum_comp (hflip_invol.toPerm flip) fun x => boolChi (boolIP x d)).symm
        _ = ∑ x : Fin r → Bool, -boolChi (boolIP x d) :=
            Finset.sum_congr rfl fun x _ => by
              rw [boolIP_update_true x d i₀ hi₀]
              cases boolIP x d <;> rfl
        _ = -(∑ x : Fin r → Bool, boolChi (boolIP x d)) := by rw [Finset.sum_neg_distrib]
    omega

/-- Pure-`ℤ` Lindsey lemma: any monochromatic rectangle `P × Q` for a shifted Boolean inner product
`xor (f x) (xor (g y) (boolIP x y))` satisfies `P.card * Q.card ≤ 2 ^ r`. -/
private theorem boolIP_mono_rect_bound {r : ℕ} (P Q : Finset (Fin r → Bool))
    (f g : (Fin r → Bool) → Bool) (b : Bool)
    (hmono : ∀ x ∈ P, ∀ y ∈ Q, xor (f x) (xor (g y) (boolIP x y)) = b) :
    P.card * Q.card ≤ 2 ^ r := by
  let S : ℤ := ∑ x ∈ P, ∑ y ∈ Q, boolChi (f x) * (boolChi (g y) * boolChi (boolIP x y))
  have hS_sq : S ^ 2 = ((P.card : ℤ) * (Q.card : ℤ)) ^ 2 := by
    have hS_eq : S = boolChi b * ((P.card : ℤ) * (Q.card : ℤ)) := by
      calc S = ∑ _x ∈ P, ∑ _y ∈ Q, boolChi b :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
              rw [← boolChi_xor, ← boolChi_xor, hmono x hx y hy]
        _ = boolChi b * ((P.card : ℤ) * (Q.card : ℤ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            ring
    rw [hS_eq, mul_pow, boolChi_sq, one_mul]
  -- Apply Cauchy–Schwarz over `x ∈ P` and Parseval over all `x : Fin r → Bool`.
  have hcs : S ^ 2 ≤ (P.card : ℤ) * ∑ x ∈ P,
      (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 :=
    (sq_sum_le_card_mul_sum_sq (s := P)
      (f := fun x => ∑ y ∈ Q, boolChi (f x) * (boolChi (g y) * boolChi (boolIP x y)))).trans
      (mul_le_mul_of_nonneg_left (le_of_eq <| Finset.sum_congr rfl fun x _ => by
        rw [← Finset.mul_sum, mul_pow, boolChi_sq, one_mul]) (Nat.cast_nonneg _))
  have hparseval : ∑ x : Fin r → Bool, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 =
      (Q.card : ℤ) * (2 ^ r : ℤ) := by
    rw [show (∑ x : Fin r → Bool, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2) =
        ∑ y₁ ∈ Q, ∑ y₂ ∈ Q, boolChi (g y₁) * boolChi (g y₂) *
          ∑ x : Fin r → Bool, boolChi (boolIP x (fun i => xor (y₁ i) (y₂ i))) by
      sum_ring [boolIP_xor_right, boolChi_xor]]
    have hdiag : ∀ y₁ ∈ Q, ∑ y₂ ∈ Q, boolChi (g y₁) * boolChi (g y₂) *
        (∑ x : Fin r → Bool, boolChi (boolIP x (fun i => xor (y₁ i) (y₂ i)))) = (2 ^ r : ℤ) :=
      fun y₁ hy₁ => by
        rw [Finset.sum_eq_single y₁]
        · rw [show (fun i => xor (y₁ i) (y₁ i)) = fun _ => false
              from funext fun _ => Bool.xor_self _,
            sum_boolChi_boolIP, ite_eq_left rfl, ← sq, boolChi_sq, one_mul]
        · intro y₂ _ hne
          have hne0 : (fun i => xor (y₁ i) (y₂ i)) ≠ fun _ => false := fun h =>
            hne (funext fun i => by
              have hi := congrFun h i
              revert hi
              cases y₁ i <;> cases y₂ i <;> decide)
          rw [sum_boolChi_boolIP, ite_eq_right hne0, mul_zero]
        · exact fun hnot => absurd hy₁ hnot
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
  have hsq_le : ((P.card : ℤ) * (Q.card : ℤ)) ^ 2 ≤ ((P.card : ℤ) * (Q.card : ℤ)) * (2 ^ r : ℤ) :=
    calc ((P.card : ℤ) * (Q.card : ℤ)) ^ 2 = S ^ 2 := hS_sq.symm
      _ ≤ (P.card : ℤ) * ∑ x ∈ P, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 := hcs
      _ ≤ (P.card : ℤ) * ∑ x : Fin r → Bool, (∑ y ∈ Q, boolChi (g y) * boolChi (boolIP x y)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
            (Nat.cast_nonneg _)
      _ = ((P.card : ℤ) * (Q.card : ℤ)) * (2 ^ r : ℤ) := by
          rw [hparseval]
          ring
  rcases Nat.eq_zero_or_pos (P.card * Q.card) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · have hposZ : (0 : ℤ) < (P.card : ℤ) * (Q.card : ℤ) := by exact_mod_cast hpos
    have hleZ : (P.card : ℤ) * (Q.card : ℤ) ≤ (2 ^ r : ℤ) :=
      le_of_mul_le_mul_left (by rwa [← sq]) hposZ
    exact_mod_cast hleZ

end BoolIPLindsey

/-! ### Involution inner product `permIP` and balanced-rectangle cover bound -/

/-- `𝔽₂` inner product of a vertex payload `y` summed over all ordered pairs `u < v` with
`μ u = v`. -/
@[expose]
def permIP {m : ℕ} (μ : Equiv.Perm (Fin (2 * m))) (y : Fin (2 * m) → Bool) : Bool :=
  (List.finRange (2 * m)).foldl (fun acc v =>
    (List.finRange (2 * m)).foldl (fun a u =>
      if u < v then
        if decide (μ u = v) && y u && y v then !a else a
      else a) acc) false

/-- The Cartesian product list of all ordered pairs `(u, v)` in `Fin n × Fin n` is nodup. -/
theorem nodup_finRange_pairs (n : ℕ) :
    ((List.finRange n).flatMap fun v => (List.finRange n).map fun u => (u, v)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).left), ?_⟩
  refine (List.nodup_finRange _).imp_of_mem fun {_ _} _ _ hne p hp1 hp2 => ?_
  rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hp2 with ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).right.symm

section PermIPDensity

variable {m : ℕ}

private theorem permIP_eq_flat (μ : Equiv.Perm (Fin (2 * m))) (y : Fin (2 * m) → Bool) :
    permIP μ y =
      ((List.finRange (2 * m)).flatMap fun v => (List.finRange (2 * m)).map fun u => (u, v)).foldl
        (fun a p => if (if p.1 < p.2 then decide (μ p.1 = p.2) && y p.1 && y p.2 else false)
          then !a else a) false := by
  dsimp only [permIP]
  rw [List.foldl_flatMap]
  congr 1
  funext acc v
  rw [List.foldl_map]
  congr 1
  funext a u
  by_cases h : u < v <;> simp [h]

/-- Flipping `y (μ 0)` while `y 0 = true` flips `permIP μ y`. -/
private theorem permIP_update_partner_zero (hm : 1 ≤ m) (μ : PerfMatch m)
    (y : Fin (2 * m) → Bool) (hya : y ⟨0, by omega⟩ = true) :
    permIP μ.val (Function.update y (μ.val ⟨0, by omega⟩) (!y (μ.val ⟨0, by omega⟩))) =
      !(permIP μ.val y) := by
  let a₀ : Fin (2 * m) := ⟨0, by omega⟩
  let b₀ : Fin (2 * m) := μ.val a₀
  have hab_ne : a₀ ≠ b₀ := (μ.property a₀).2.symm
  have hab_lt : a₀ < b₀ := Fin.lt_def.mpr (lt_of_le_of_ne (Nat.zero_le _) (Fin.val_ne_of_ne hab_ne))
  rw [permIP_eq_flat, permIP_eq_flat]
  refine foldl_xor_flip_single _ (nodup_finRange_pairs (2 * m)) _ _ (a₀, b₀)
    (by simp) ?_ fun ⟨u, v⟩ _ hne => ?_
  · simp only [hab_lt, ↓reduceIte, decide_true, Bool.true_and, b₀, a₀]
    rw [Function.update_of_ne hab_ne, Function.update_self, hya]
    cases y (μ.val a₀) <;> rfl
  · by_cases hlt : u < v
    · by_cases hmu : μ.val u = v
      · have hu_ne : u ≠ b₀ := fun h => by
          have hv0 : v = a₀ := hmu.symm.trans (by
            rw [h]
            exact (μ.property a₀).1)
          rw [hv0] at hlt
          exact absurd hlt (Nat.not_lt_zero _)
        have hv_ne : v ≠ b₀ := fun h =>
          hne (Prod.ext (μ.val.injective (hmu.trans h)) h)
        dsimp only [b₀, a₀] at hu_ne hv_ne
        simp [hlt, hmu, Function.update_of_ne hu_ne, Function.update_of_ne hv_ne]
      · simp [hlt, hmu]
    · simp [hlt]

private theorem card_permIP_eq_ge (hm : 1 ≤ m) (μ : PerfMatch m) (b : Bool) :
    2 ^ (2 * m - 2) ≤ #{y : Fin (2 * m) → Bool | permIP μ.val y = b} := by
  classical
  let a₀ : Fin (2 * m) := ⟨0, by omega⟩
  let b₀ : Fin (2 * m) := μ.val a₀
  have hab_ne : a₀ ≠ b₀ := (μ.property a₀).2.symm
  let H : Finset (Fin (2 * m) → Bool) := univ.filter fun y => y a₀ = true
  have hH_card : H.card = 2 ^ (2 * m - 1) := by
    let eH : {y : Fin (2 * m) → Bool // y ∈ H} ≃ ({i : Fin (2 * m) // i ≠ a₀} → Bool) :=
      { toFun := fun y i => y.val i.val
        invFun := fun g => ⟨fun i => if h : i = a₀ then true else g ⟨i, h⟩,
          mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
        left_inv := fun y => Subtype.ext <| funext fun i => by
          by_cases h : i = a₀
          · subst h
            simp [(mem_filter.mp y.property).2]
          · simp [h]
        right_inv := fun g => funext fun i => by simp [i.property] }
    rw [← Fintype.card_coe, Fintype.card_congr eH, Fintype.card_fun, Fintype.card_bool]
    have hc : Fintype.card {i : Fin (2 * m) // i ≠ a₀} = 2 * m - 1 := by
      have h1 : Fintype.card {i : Fin (2 * m) // i ≠ a₀} = #(univ.erase a₀) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
      rw [h1, Finset.card_erase_of_mem (mem_univ a₀), Finset.card_univ, Fintype.card_fin]
    rw [hc]
  -- Pair up `y ∈ H` with `Function.update y b₀ (!y b₀)` to split `H` evenly between `b` and `!b`.
  let flip (y : Fin (2 * m) → Bool) : Fin (2 * m) → Bool := Function.update y b₀ (!y b₀)
  have hflip_invol : Function.Involutive flip := fun y =>
    funext fun i => by by_cases h : i = b₀ <;> simp [flip, h]
  have hflip_H : ∀ y ∈ H, flip y ∈ H := fun y hy =>
    mem_filter.mpr ⟨mem_univ _, by simp [flip, hab_ne, (mem_filter.mp hy).2]⟩
  have hflip_ip : ∀ y ∈ H, permIP μ.val (flip y) = !(permIP μ.val y) := fun y hy =>
    permIP_update_partner_zero hm μ y (mem_filter.mp hy).2
  let Hb := H.filter fun y => permIP μ.val y = b
  let Hnb := H.filter fun y => permIP μ.val y = !b
  have hbij : Hb.card = Hnb.card := by
    refine Finset.card_bij (fun y _ => flip y) (fun y hy => ?_)
      (fun y₁ _ y₂ _ h => by rw [← hflip_invol y₁, ← hflip_invol y₂, h])
      (fun y hy => ⟨flip y, ?_, hflip_invol y⟩)
    · rcases mem_filter.mp hy with ⟨hyH, hyb⟩
      exact mem_filter.mpr ⟨hflip_H y hyH, by rw [hflip_ip y hyH, hyb]⟩
    · rcases mem_filter.mp hy with ⟨hyH, hynb⟩
      exact mem_filter.mpr ⟨hflip_H y hyH, by rw [hflip_ip y hyH, hynb, Bool.not_not]⟩
  have hsum : Hb.card + Hnb.card = H.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun y h1 h2 => by
      have e1 := (mem_filter.mp h1).2
      have e2 := (mem_filter.mp h2).2
      rw [e1] at e2
      cases b <;> cases e2)]
    congr 1
    ext y
    simp only [Finset.mem_union, Hb, Hnb, mem_filter]
    cases permIP μ.val y <;> cases b <;> simp
  have hpow : 2 ^ (2 * m - 1) = 2 * 2 ^ (2 * m - 2) := by
    rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, pow_succ']
  have hle := Finset.card_le_card (show Hb ⊆ univ.filter fun y => permIP μ.val y = b from
    fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩)
  omega

private def glueSplit {r : ℕ} {U V : Finset (Fin (2 * m))} (eU : Fin r ≃ U) (eV : Fin r ≃ V)
    (z : ↥((U ∪ V)ᶜ : Finset (Fin (2 * m))) → Bool) (x y : Fin r → Bool) :
    Fin (2 * m) → Bool := fun i =>
  if hU : i ∈ U then x (eU.symm ⟨i, hU⟩)
  else if hV : i ∈ V then y (eV.symm ⟨i, hV⟩)
  else z ⟨i, Finset.mem_compl.mpr (not_or.mpr ⟨hU, hV⟩ ∘ Finset.mem_union.mp)⟩

/-- Restricting `permIP μ` to `r` matched cross-pairs `(U, V)` while fixing `(U ∪ V)ᶜ` to `z`
decomposes as a shifted `r`-bit Boolean inner product `xor (fz x) (xor (gz y) (boolIP x y))`. -/
private theorem permIP_glueSplit {r : ℕ} (μ : PerfMatch m)
    {U V : Finset (Fin (2 * m))} (hUV : Disjoint U V) (eU : Fin r ≃ U) (eV : Fin r ≃ V)
    (heV : ∀ i : Fin r, (eV i).val = μ.val (eU i).val)
    (hVeq : V = U.image μ.val)
    (z : ↥((U ∪ V)ᶜ : Finset (Fin (2 * m))) → Bool) :
    ∃ (fz gz : (Fin r → Bool) → Bool),
      ∀ x y : Fin r → Bool,
        permIP μ.val (glueSplit eU eV z x y) = xor (fz x) (xor (gz y) (boolIP x y)) := by
  classical
  let fz (x : Fin r → Bool) : Bool := permIP μ.val (glueSplit eU eV z x (fun _ => false))
  let gz (y : Fin r → Bool) : Bool :=
    xor (permIP μ.val (glueSplit eU eV z (fun _ => false) y))
      (permIP μ.val (glueSplit eU eV z (fun _ => false) (fun _ => false)))
  refine ⟨fz, gz, fun x y => ?_⟩
  have heV_symm : ∀ (u : Fin (2 * m)) (hU : u ∈ U) (hV : μ.val u ∈ V),
      eV.symm ⟨μ.val u, hV⟩ = eU.symm ⟨u, hU⟩ := fun u hU hV =>
    eV.injective <| Subtype.ext <| by rw [Equiv.apply_symm_apply, heV, Equiv.apply_symm_apply]
  have hmem_V_iff : ∀ u, u ∈ V ↔ μ.val u ∈ U := fun u => by
    rw [hVeq, Finset.mem_image]
    exact ⟨fun ⟨a, ha, he⟩ => by simpa [← he, (μ.property a).1] using ha,
      fun hu => ⟨μ.val u, hu, (μ.property u).1⟩⟩
  -- Pointwise XOR identity on each matched pair `(u, μ u)`.
  have hpair_xor : ∀ u v : Fin (2 * m), μ.val u = v →
      (glueSplit eU eV z x y u && glueSplit eU eV z x y v) =
        xor (glueSplit eU eV z x (fun _ => false) u && glueSplit eU eV z x (fun _ => false) v)
          (xor (xor (glueSplit eU eV z (fun _ => false) y u &&
                  glueSplit eU eV z (fun _ => false) y v)
                (glueSplit eU eV z (fun _ => false) (fun _ => false) u &&
                  glueSplit eU eV z (fun _ => false) (fun _ => false) v))
            (if hU : u ∈ U then x (eU.symm ⟨u, hU⟩) && y (eU.symm ⟨u, hU⟩)
             else if hV : u ∈ V then x (eV.symm ⟨u, hV⟩) && y (eV.symm ⟨u, hV⟩)
             else false)) := by
    rintro u _ rfl
    by_cases huU : u ∈ U
    · have hvV : μ.val u ∈ V := hVeq ▸ Finset.mem_image_of_mem μ.val huU
      simp [glueSplit, huU, Finset.disjoint_right.mp hUV hvV, hvV, heV_symm u huU hvV]
    · by_cases huV : u ∈ V
      · have hvU : μ.val u ∈ U := (hmem_V_iff u).mp huV
        have heq_idx : eU.symm ⟨μ.val u, hvU⟩ = eV.symm ⟨u, huV⟩ :=
          (heV_symm (μ.val u) hvU (by rwa [(μ.property u).1])).symm.trans
            (by simp [(μ.property u).1])
        simp [glueSplit, huU, huV, hvU, heq_idx, Bool.and_comm]
      · have hvnotU : μ.val u ∉ U := fun h => huV ((hmem_V_iff u).mpr h)
        have hvnotV : μ.val u ∉ V := fun h =>
          huU (by simpa [(μ.property u).1] using (hmem_V_iff _).mp h)
        simp [glueSplit, huU, huV, hvnotU, hvnotV]
  let term (y' : Fin (2 * m) → Bool) (p : Fin (2 * m) × Fin (2 * m)) : Bool :=
    if p.1 < p.2 then decide (μ.val p.1 = p.2) && y' p.1 && y' p.2 else false
  let crossTerm (p : Fin (2 * m) × Fin (2 * m)) : Bool :=
    if p.1 < p.2 then
      decide (μ.val p.1 = p.2) &&
        (if hU : p.1 ∈ U then x (eU.symm ⟨p.1, hU⟩) && y (eU.symm ⟨p.1, hU⟩)
         else if hV : p.1 ∈ V then x (eV.symm ⟨p.1, hV⟩) && y (eV.symm ⟨p.1, hV⟩)
         else false)
    else false
  let allPairs : List (Fin (2 * m) × Fin (2 * m)) :=
    (List.finRange (2 * m)).flatMap fun v => (List.finRange (2 * m)).map fun u => (u, v)
  -- Match the cross-term fold with `boolIP x y` via `i ↦ (min (eU i) (eV i), max (eU i) (eV i))`.
  have hcross_eq_ip : allPairs.foldl (fun a p => if crossTerm p then !a else a) false =
      boolIP x y := by
    rw [foldl_xor_eq_decide_countP allPairs crossTerm, boolIP,
      foldl_xor_eq_decide_countP (List.finRange r) (fun i => x i && y i)]
    congr 3
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((nodup_finRange_pairs (2 * m)).filter _),
      ← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
    let pairOf (i : Fin r) : Fin (2 * m) × Fin (2 * m) :=
      if (eU i).val < (eV i).val then ((eU i).val, (eV i).val) else ((eV i).val, (eU i).val)
    refine (Finset.card_bij (fun i _ => pairOf i) (fun i hi => ?_)
      (fun i₁ _ i₂ _ h => ?_) (fun p hp => ?_)).symm
    · have hxy := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨by simp, ?_⟩
      have hne : (eU i).val ≠ (eV i).val := by
        rw [heV]
        exact (μ.property _).2.symm
      dsimp only [pairOf, crossTerm]
      by_cases hlt : (eU i).val < (eV i).val
      · simp [hlt, (eU i).property, (heV i).symm, hxy]
      · have hgt : (eV i).val < (eU i).val := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have hmu : μ.val (eV i).val = (eU i).val := by
          rw [heV]
          exact (μ.property _).1
        simp [hlt, hgt, Finset.disjoint_right.mp hUV (eV i).property, (eV i).property, hmu, hxy]
    · dsimp only [pairOf] at h
      split_ifs at h
      · exact eU.injective (Subtype.ext (Prod.mk.inj h).1)
      · exact absurd ((Prod.mk.inj h).1 ▸ (eU i₁).property)
          (Finset.disjoint_right.mp hUV (eV i₂).property)
      · exact absurd ((Prod.mk.inj h).1.symm ▸ (eU i₂).property)
          (Finset.disjoint_right.mp hUV (eV i₁).property)
      · exact eV.injective (Subtype.ext (Prod.mk.inj h).1)
    · have hc := (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
      dsimp only [crossTerm] at hc
      split_ifs at hc with hlt hU hV
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨eU.symm ⟨p.1, hU⟩,
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hc.2]⟩), ?_⟩
        have heV_eq : (eV (eU.symm ⟨p.1, hU⟩)).val = p.2 := by
          rw [heV, Equiv.apply_symm_apply]
          exact hc.1
        simp [pairOf, heV_eq, hlt]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨eV.symm ⟨p.1, hV⟩,
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hc.2]⟩), ?_⟩
        have heU_eq : (eU (eV.symm ⟨p.1, hV⟩)).val = p.2 := by
          have h1 := congrArg μ.val (heV (eV.symm ⟨p.1, hV⟩))
          rw [Equiv.apply_symm_apply, (μ.property _).1] at h1
          exact h1.symm.trans hc.1
        simp [pairOf, heU_eq, not_lt.mpr hlt.le]
      · simp at hc
  dsimp only [fz, gz]
  rw [permIP_eq_flat, permIP_eq_flat, permIP_eq_flat, permIP_eq_flat,
    ← hcross_eq_ip, ← foldl_xor_add, ← foldl_xor_add, ← foldl_xor_add]
  congr 1
  funext a ⟨u, v⟩
  by_cases hlt : u < v
  · by_cases huv : μ.val u = v
    · simp only [hlt, huv, ↓reduceIte, decide_true, Bool.true_and, crossTerm]
      rw [hpair_xor u v huv]
    · simp [hlt, huv, crossTerm]
  · simp [hlt, crossTerm]

private theorem balancedRectangle_card_mul_two_pow_le_of_permIP {s r : ℕ}
    (R : BalancedRectangle (2 * m) Bool s) [DecidablePred (· ∈ R.toSet)]
    (μ : PerfMatch m) (b : Bool)
    (hcross : r ≤ #(R.left.filter fun u => μ.val u ∈ R.right))
    (hsub : R.toSet ⊆ {y | permIP μ.val y = b}) :
    #(univ.filter fun y => y ∈ R.toSet) * 2 ^ r ≤ 2 ^ (2 * m) := by
  classical
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcross
  let V : Finset (Fin (2 * m)) := U.image μ.val
  have hU_sub_L : U ⊆ R.left := fun u hu => (mem_filter.mp (hUsub hu)).1
  have hV_sub_R : V ⊆ R.right := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact (mem_filter.mp (hUsub hu)).2
  have hUV_disj : Disjoint U V := R.disjoint.mono hU_sub_L hV_sub_R
  let eU : Fin r ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
  let eV : Fin r ≃ V :=
    { toFun := fun i => ⟨μ.val (eU i).val, Finset.mem_image_of_mem μ.val (eU i).property⟩
      invFun := fun v => eU.symm ⟨μ.val v.val, by
        rcases Finset.mem_image.mp v.property with ⟨u, hu, huv⟩
        rw [← huv, (μ.property u).1]
        exact hu⟩
      left_inv := fun i => eU.injective <| Subtype.ext <| by
        change (eU (eU.symm ⟨μ.val (μ.val (eU i).val), _⟩)).val = (eU i).val
        rw [Equiv.apply_symm_apply]
        exact (μ.property (eU i).val).1
      right_inv := fun v => Subtype.ext <| by
        change μ.val (eU (eU.symm ⟨μ.val v.val, _⟩)).val = v.val
        rw [Equiv.apply_symm_apply]
        exact (μ.property v.val).1 }
  let Z : Finset (Fin (2 * m)) := (U ∪ V)ᶜ
  have hZcard : Z.card + r + r = 2 * m := by
    have h1 := Finset.card_compl_add_card (U ∪ V)
    rw [Finset.card_union_of_disjoint hUV_disj, Finset.card_image_of_injective U μ.val.injective,
      hUcard, Fintype.card_fin] at h1
    change Z.card + (r + r) = 2 * m at h1
    omega
  let splitEquiv : (Fin (2 * m) → Bool) ≃ (Z → Bool) × (Fin r → Bool) × (Fin r → Bool) :=
    { toFun := fun w => (fun k => w k.val, fun i => w (eU i).val, fun i => w (eV i).val)
      invFun := fun p => glueSplit eU eV p.1 p.2.1 p.2.2
      left_inv := fun w => funext fun i => by
        dsimp only [glueSplit]
        split_ifs <;> simp
      right_inv := fun ⟨z, x, y⟩ =>
        Prod.ext (funext fun k => by
          have hk := not_or.mp (Finset.mem_union.not.mp (Finset.mem_compl.mp k.property))
          dsimp only [glueSplit]
          rw [dite_eq_right hk.1, dite_eq_right hk.2])
          (Prod.ext (funext fun i => by
            dsimp only [glueSplit]
            rw [dite_eq_left (eU i).property, Equiv.symm_apply_apply])
            (funext fun i => by
              dsimp only [glueSplit]
              rw [dite_eq_right (Finset.disjoint_right.mp hUV_disj (eV i).property),
                dite_eq_left (eV i).property, Equiv.symm_apply_apply])) }
  let Pz (z : Z → Bool) : Finset (Fin r → Bool) :=
    univ.filter fun x => R.predLeft (glueSplit eU eV z x (fun _ => false))
  let Qz (z : Z → Bool) : Finset (Fin r → Bool) :=
    univ.filter fun y => R.predRight (glueSplit eU eV z (fun _ => false) y)
  have hmem_slice : ∀ z x y, glueSplit eU eV z x y ∈ R.toSet ↔ x ∈ Pz z ∧ y ∈ Qz z :=
    fun z x y => by
    simp only [BalancedRectangle.toSet, Set.mem_ofPred_eq, Pz, Qz, mem_filter, mem_univ, true_and]
    refine and_congr
      (R.indepLeft _ _ fun i hiR => by
        dsimp only [glueSplit]
        split_ifs with hU hV
        · rfl
        · exact absurd (hV_sub_R hV) hiR
        · rfl)
      (R.indepRight _ _ fun i hiL => by
        dsimp only [glueSplit]
        split_ifs with hU hV
        · exact absurd (hU_sub_L hU) hiL
        · rfl
        · rfl)
  have hcard_R : #(univ.filter fun y => y ∈ R.toSet) =
      ∑ z : Z → Bool, (Pz z).card * (Qz z).card := by
    let T := univ.filter fun p : (Z → Bool) × (Fin r → Bool) × (Fin r → Bool) =>
      p.2.1 ∈ Pz p.1 ∧ p.2.2 ∈ Qz p.1
    have h1 : #(univ.filter fun y => y ∈ R.toSet) = #T :=
      Finset.card_bij (fun w _ => splitEquiv w)
        (fun w hw => mem_filter.mpr ⟨mem_univ _,
          (hmem_slice _ _ _).mp (by
            rw [show glueSplit eU eV (splitEquiv w).1 (splitEquiv w).2.1 (splitEquiv w).2.2 = w
              from splitEquiv.symm_apply_apply w]
            exact (mem_filter.mp hw).2)⟩)
        (fun _ _ _ _ h => splitEquiv.injective h)
        (fun p hp => ⟨splitEquiv.symm p,
          mem_filter.mpr ⟨mem_univ _, (hmem_slice _ _ _).mpr (mem_filter.mp hp).2⟩,
          splitEquiv.apply_symm_apply p⟩)
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type]
    trans ∑ x : Fin r → Bool, if x ∈ Pz z then (Qz z).card else 0
    · exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ Pz z <;> simp [hx]
    · simp
  have hslice_le : ∀ z : Z → Bool, (Pz z).card * (Qz z).card ≤ 2 ^ r := fun z => by
    obtain ⟨fz, gz, hsp⟩ := permIP_glueSplit μ hUV_disj eU eV (fun _ => rfl) rfl z
    exact boolIP_mono_rect_bound (Pz z) (Qz z) fz gz b fun x hx y hy =>
      hsp x y ▸ hsub ((hmem_slice z x y).mpr ⟨hx, hy⟩)
  calc #(univ.filter fun y => y ∈ R.toSet) * 2 ^ r
      = (∑ z : Z → Bool, (Pz z).card * (Qz z).card) * 2 ^ r := by rw [hcard_R]
    _ ≤ (∑ _z : Z → Bool, 2 ^ r) * 2 ^ r :=
        Nat.mul_le_mul_right _ (Finset.sum_le_sum fun z _ => hslice_le z)
    _ = 2 ^ (Z.card + r + r) := by simp [pow_add]
    _ = 2 ^ (2 * m) := by rw [hZcard]

end PermIPDensity

/-! ### Reusable cover-size and parameter-arithmetic lemmas -/

/-- If a balanced-rectangle cover on `feet` covers a left slice agreeing with `permIP μP.val` and
each foot contains at least `r ≥ q + 1` cross-edges of `μP`, then `2 ^ (q - 1) ≤ feet.length`. -/
theorem two_pow_sub_one_le_feet_of_permIP_cover {κ : Type*} {m V s r q : ℕ}
    (hm1 : 1 ≤ m) (hqr : q + 1 ≤ r) (b : Bool)
    (f : (κ ⊕ Fin (2 * m) → Bool) → Bool)
    (P : NBP (κ ⊕ Fin (2 * m)) Bool V) (hcomp : ∀ w, P.Accepts w ↔ f w = b)
    (feet : List (Finset (Fin (2 * m)) × Finset (Fin (2 * m))))
    (μP : PerfMatch m) (xL : κ → Bool) (hxL : ∀ y, f (Sum.elim xL y) = permIP μP.val y)
    (hcross : ∀ idx (h : idx < feet.length),
      r ≤ #((feet[idx]).fst.filter fun u => μP.val u ∈ (feet[idx]).snd))
    (cover : List (BalancedRectangle (2 * m) Bool s))
    (hcov_len : cover.length = feet.length)
    (hcov_left : ∀ idx (h : idx < cover.length) (h' : idx < feet.length),
      (cover[idx]).left = (feet[idx]).fst)
    (hcov_right : ∀ idx (h : idx < cover.length) (h' : idx < feet.length),
      (cover[idx]).right = (feet[idx]).snd)
    (hcov_sub : ∀ R ∈ cover, R.toSet ⊆ {xR | P.Accepts (Sum.elim xL xR)})
    (hcov_all : ∀ xR, P.Accepts (Sum.elim xL xR) → ∃ R ∈ cover, xR ∈ R.toSet) :
    2 ^ (q - 1) ≤ feet.length := by
  classical
  have hcov_card : #{y : Fin (2 * m) → Bool | permIP μP.val y = b} ≤
      ∑ idx : Fin cover.length,
        #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet) :=
    (Finset.card_le_card fun y hy => by
      obtain ⟨R, hRmem, hyR⟩ := hcov_all y ((hcomp _).mpr ((hxL y).trans (mem_filter.mp hy).2))
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hRmem
      exact Finset.mem_biUnion.mpr
        ⟨⟨idx, hidx⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hyR⟩⟩).trans
      Finset.card_biUnion_le
  have hrect_le : ∀ idx : Fin cover.length,
      #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet) * 2 ^ r ≤ 2 ^ (2 * m) :=
    fun idx =>
    balancedRectangle_card_mul_two_pow_le_of_permIP _ μP b
      (by
        rw [hcov_left idx.val idx.isLt (hcov_len ▸ idx.isLt),
          hcov_right idx.val idx.isLt (hcov_len ▸ idx.isLt)]
        exact hcross idx.val (hcov_len ▸ idx.isLt))
      (fun y hy => (hxL y).symm.trans ((hcomp _).mp (hcov_sub _ (List.getElem_mem idx.isLt) hy)))
  have hmul_le : 2 ^ (2 * m - 2) * 2 ^ r ≤ feet.length * 2 ^ (2 * m) :=
    calc 2 ^ (2 * m - 2) * 2 ^ r
        ≤ #{y : Fin (2 * m) → Bool | permIP μP.val y = b} * 2 ^ r :=
          Nat.mul_le_mul_right _ (card_permIP_eq_ge hm1 μP b)
      _ ≤ (∑ idx : Fin cover.length,
            #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet)) * 2 ^ r :=
          Nat.mul_le_mul_right _ hcov_card
      _ = ∑ idx : Fin cover.length,
            #(univ.filter fun y => y ∈ (cover[idx.val]'idx.isLt).toSet) * 2 ^ r :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _idx : Fin cover.length, 2 ^ (2 * m) := Finset.sum_le_sum fun idx _ => hrect_le idx
      _ = feet.length * 2 ^ (2 * m) := by simp [hcov_len]
  have h4 : 2 ^ (2 * m) = 2 ^ (2 * m - 2) * 4 := by
    rw [show 2 * m = (2 * m - 2) + 2 by omega, pow_add]
    rfl
  rw [h4, ← mul_assoc, mul_comm feet.length, mul_assoc] at hmul_le
  have h2r : 2 ^ r ≤ 4 * feet.length := by
    have := Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos two_pos)
    linarith
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right two_pos hqr
    simp only [Nat.zero_sub, pow_zero]
    omega
  have h1 : 4 * 2 ^ (q - 1) ≤ 4 * feet.length :=
    calc 4 * 2 ^ (q - 1) = 2 ^ (q + 1) := by
          rw [show q + 1 = (q - 1) + 2 by omega, pow_add]
          ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right two_pos hqr
      _ ≤ 4 * feet.length := h2r
  omega

/-- Pure-`ℕ` exponential decay `(1 - s / (8m))^T ≤ 2^(-g)` when `8m ≤ K * s` and `g * K ≤ T`. -/
theorem two_pow_mul_sub_pow_le {m s K g T : ℕ} (hK : 1 ≤ K)
    (hKs : 8 * m ≤ K * s) (hgK : g * K ≤ T) :
    2 ^ g * (8 * m - s) ^ T ≤ (8 * m) ^ T := by
  rcases Nat.eq_or_lt_of_le hK with rfl | hK2
  · cases T with
    | zero =>
      have hg0 : g = 0 := by omega
      subst hg0
      simp
    | succ T' => simp [show 8 * m - s = 0 by omega]
  have hstep : 2 * (8 * m - s) ^ K ≤ (8 * m) ^ K := by
    have hlin : K * (8 * m - s) ≤ (K - 1) * (8 * m) := by
      by_cases hs : s ≤ 8 * m
      · have h1 : K * (8 * m - s) + K * s = K * (8 * m) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hs]
        have h2 : (K - 1) * (8 * m) + 8 * m = K * (8 * m) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ K)]
        omega
      · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]
        exact Nat.zero_le _
    have h2K_base : 2 * (K - 1) ^ K ≤ K ^ K := by
      obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
      have hbin : ∑ i ∈ Finset.range (k + 2), k ^ i * 1 ^ (k + 1 - i) * (k + 1).choose i =
          (k + 1) ^ (k + 1) := by simpa using (add_pow k 1 (k + 1)).symm
      have hsum := Finset.sum_le_sum_of_subset
        (f := fun i => k ^ i * 1 ^ (k + 1 - i) * (k + 1).choose i)
        (show ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) from fun i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
          omega)
      rw [Finset.sum_pair (by omega), hbin] at hsum
      simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_succ_self_right,
        Nat.add_sub_cancel] at hsum ⊢
      have hpow_eq : k ^ k * k = k ^ (k + 1) := (pow_succ k k).symm
      have hle : k ^ k * k ≤ k ^ k * (k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ k)
      omega
    have hpow := Nat.pow_le_pow_left hlin K
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have h2K : 2 * (K ^ K * (8 * m - s) ^ K) ≤ K ^ K * (8 * m) ^ K :=
      calc 2 * (K ^ K * (8 * m - s) ^ K)
          ≤ 2 * ((K - 1) ^ K * (8 * m) ^ K) := Nat.mul_le_mul_left 2 hpow
        _ = (2 * (K - 1) ^ K) * (8 * m) ^ K := by ring
        _ ≤ K ^ K * (8 * m) ^ K := Nat.mul_le_mul_right _ h2K_base
    exact Nat.le_of_mul_le_mul_left (by linarith) (Nat.pow_pos (by omega : 0 < K))
  have hpowg : 2 ^ g * (8 * m - s) ^ (g * K) ≤ (8 * m) ^ (g * K) :=
    calc 2 ^ g * (8 * m - s) ^ (g * K)
        = (2 * (8 * m - s) ^ K) ^ g := by rw [Nat.mul_pow, ← pow_mul, mul_comm K g]
      _ ≤ ((8 * m) ^ K) ^ g := Nat.pow_le_pow_left hstep g
      _ = (8 * m) ^ (g * K) := by rw [← pow_mul, mul_comm K g]
  calc 2 ^ g * (8 * m - s) ^ T
      = (2 ^ g * (8 * m - s) ^ (g * K)) * (8 * m - s) ^ (T - g * K) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hgK]
    _ ≤ (8 * m) ^ (g * K) * (8 * m) ^ (T - g * K) :=
        Nat.mul_le_mul hpowg (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    _ = (8 * m) ^ T := by rw [← pow_add, Nat.add_sub_of_le hgK]

private theorem sq_le_two_mul_two_pow (k : ℕ) : k ^ 2 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases le_or_gt k 2 with hk | hk
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> decide
    · calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        _ ≤ 2 * (2 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (k + 1) := by rw [pow_succ']

/-- Union-bound arithmetic step linking `L < 2 ^ (g / 2)` and `2 ^ g * (8M - s)^T ≤ (8M)^T`. -/
theorem feet_mul_sub_pow_lt {L g M s T : ℕ} (hsm : s < 8 * M)
    (hL : L < 2 ^ (g / 2)) (h2g : 2 ^ g * (8 * M - s) ^ T ≤ (8 * M) ^ T) :
    L * 2 ^ (g / 2 + 1 - 1) * (8 * M - s) ^ T < (8 * M) ^ T := by
  calc L * 2 ^ (g / 2 + 1 - 1) * (8 * M - s) ^ T
      < 2 ^ (g / 2) * 2 ^ (g / 2) * (8 * M - s) ^ T := by
        rw [Nat.add_sub_cancel]
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right hL (Nat.pow_pos two_pos)) (Nat.pow_pos (by omega))
    _ = 2 ^ (g / 2 + g / 2) * (8 * M - s) ^ T := by rw [← pow_add]
    _ ≤ 2 ^ g * (8 * M - s) ^ T :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))
    _ ≤ (8 * M) ^ T := h2g

theorem div_sixteen_mul_two_pow (m k : ℕ) :
    2 * m / (16 * 2 ^ k) = m / (8 * 2 ^ k) := by
  rw [show 16 * 2 ^ k = 2 * (8 * 2 ^ k) by ring]
  exact Nat.mul_div_mul_left m (8 * 2 ^ k) two_pos

/-- Common parameter setup for base-`2^k` balanced-rectangle covers on `2 * m` right variables. -/
theorem readK_two_pow_setup {m k c : ℕ} (hk : 1 ≤ k) (hc : 8 ≤ c)
    (hm : 8 * c * 4 ^ k ≤ m) :
    2 ≤ 2 ^ k ∧ 4 ^ k = 2 ^ k * 2 ^ k ∧ 64 * k ^ 2 * 2 ^ k ≤ 2 * m ∧
      c * 2 ^ k ≤ 2 * m / (16 * 2 ^ k) := by
  have h4k : 4 ^ k = 2 ^ k * 2 ^ k := Nat.mul_pow 2 2 k
  refine ⟨by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk, h4k, ?_, ?_⟩
  · have hsq := sq_le_two_mul_two_pow k
    calc 64 * k ^ 2 * 2 ^ k ≤ 64 * (2 * 2 ^ k) * 2 ^ k := by gcongr
      _ = 128 * 4 ^ k := by
          rw [h4k]
          ring
      _ ≤ 2 * (8 * c * 4 ^ k) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right (4 ^ k) (by omega)
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hm
  · rw [div_sixteen_mul_two_pow]
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    calc c * 2 ^ k * (8 * 2 ^ k) = 8 * c * 4 ^ k := by
          rw [h4k]
          ring
      _ ≤ m := hm

/-- Common threshold relations for `q ≤ (T / K) / 2` and `(T / K) / 2 + 1 ≤ T`. -/
theorem readK_matching_params {K T q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q)
    (hTK : 2 * K * q ≤ T) :
    q ≤ (T / K) / 2 ∧ (T / K) / 2 + 1 ≤ T := by
  have hgq : 2 * q ≤ T / K := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hg_le : T / K ≤ T := Nat.div_le_self T K
  have hT_ge : 2 ≤ T := by nlinarith
  exact ⟨by omega, by omega⟩

/-! ### All-`k` exponential lower bounds for `matchingIP` -/

private noncomputable def perfMatchEdgeBits {m : ℕ} (μ : PerfMatch m) :
    Fin (m * (2 * m - 1)) → Bool := by
  classical
  exact fun e =>
    decide (∃ u : Fin (2 * m), matchingEdgeIdx u (μ.val u) (μ.property u).right.symm = e)

private theorem matchingIP_of_perfMatch {m : ℕ} (μ : PerfMatch m) (y : Fin (2 * m) → Bool) :
    matchingIP m (Sum.elim (perfMatchEdgeBits μ) y) = permIP μ.val y := by
  classical
  have hxL_edge : ∀ (u v : Fin (2 * m)) (hne : u ≠ v),
      perfMatchEdgeBits μ (matchingEdgeIdx u v hne) = decide (μ.val u = v) := fun u v hne => by
    simp only [perfMatchEdgeBits, decide_eq_decide]
    refine ⟨fun ⟨w, hw⟩ => ?_, fun h => by
      subst h
      exact ⟨u, rfl⟩⟩
    rcases (matchingEdgeIdx_eq_iff (μ.property w).2.symm hne).mp hw with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · rfl
    · rw [← h2, ← h1]
      exact (μ.property w).1
  have honeReg : ((List.finRange (2 * m)).all fun u =>
      (((List.finRange (2 * m)).filter fun v =>
        if h : u ≠ v then Sum.elim (perfMatchEdgeBits μ) y (Sum.inl (matchingEdgeIdx u v h))
        else false).length) == 1) = true := by
    rw [List.all_eq_true]
    intro u _
    rw [beq_iff_eq, show (fun v =>
        if h : u ≠ v then Sum.elim (perfMatchEdgeBits μ) y (Sum.inl (matchingEdgeIdx u v h))
        else false) = fun v => decide (v = μ.val u) from funext fun v => by
      by_cases h : u ≠ v
      · rw [dite_eq_left h, Sum.elim_inl, hxL_edge u v h, decide_eq_decide, eq_comm]
      · rw [dite_eq_right h, not_not.mp h]
        exact (decide_eq_false (Ne.symm (μ.property v).2)).symm, filter_finRange_eq_singleton]
    rfl
  dsimp only [matchingIP, permIP]
  rw [honeReg, Bool.true_and]
  congr 1
  funext acc v
  congr 1
  funext a u
  by_cases h : u < v
  · simp only [h, ↓reduceDIte, ↓reduceIte, Sum.elim_inl, Sum.elim_inr,
      hxL_edge u v (Fin.ne_of_lt h)]
  · simp [h]

/-- **All-`k` exponential separation between linear-size deterministic semantic read-`2` and
syntactic read-`k` `NBP ∪ coNBP`** (after Borodin, Razborov, and Smolensky 1993; Jukna 1995;
Savický and Žák 2000): for every `k ≥ 1`, every `m ≥ 2176 * 4 ^ k`, and both output
polarities `b : Bool`, every syntactic read-`k` `NBP` recognizing `{w | matchingIP m w = b}`
satisfies `2 ^ (m / (2176 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)`. -/
theorem matchingIP_readK_nbp_coNbp_lower_bound {m V k : ℕ} (hk : 1 ≤ k)
    (hm : 2176 * 4 ^ k ≤ m) (b : Bool)
    (P : NBP (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool V) (hread : P.IsReadK k)
    (hcomp : ∀ w, P.Accepts w ↔ matchingIP m w = b) :
    2 ^ (m / (2176 * 4 ^ k) - 1) ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := by
  classical
  -- Step 1: obtain an `xL`-independent balanced-rectangle cover on the `2 * m` payload bits.
  obtain ⟨h2k_pos, h4k_eq, h2m_ge, hs_ge⟩ := readK_two_pow_setup (c := 272) hk (by decide) hm
  obtain ⟨feet, hfeet_len, hfeet_spec, hcover⟩ :=
    NBP.exists_right_balancedRectangle_cover_of_isReadK_two_pow P hk
      (fun l hl i => by convert hread l hl (Sum.inr i)) h2m_ge
  set s := (2 * m) / (16 * 2 ^ k)
  have hs_eq : s = m / (8 * 2 ^ k) := div_sixteen_mul_two_pow m k
  have hsm : s ≤ m := hs_eq ▸ Nat.div_le_self m _
  set T := (s + 1) / 2
  set K := 68 * 2 ^ k
  set g := T / K
  have hKs : 8 * m ≤ K * s := by
    have hlt : m < 8 * 2 ^ k * (s + 1) := hs_eq ▸ Nat.lt_mul_div_succ m (by positivity)
    have : 4 * 2 ^ k * 16 ≤ 4 * 2 ^ k * s := Nat.mul_le_mul_left _ (by omega)
    dsimp only [K]
    nlinarith
  have h2g : 2 ^ g * (8 * m - s) ^ T ≤ (8 * m) ^ T :=
    two_pow_mul_sub_pow_le (by omega) hKs (Nat.div_mul_le_self T K)
  set q := m / (2176 * 4 ^ k)
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hm)
  have hTq : 2 * K * q ≤ T := by
    have hmq : 2176 * 4 ^ k * q ≤ m := Nat.mul_div_le m _
    have hsq : 272 * 2 ^ k * q ≤ s := by
      rw [hs_eq]
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by
        calc 272 * 2 ^ k * q * (8 * 2 ^ k) = 2176 * 4 ^ k * q := by
              rw [h4k_eq]
              ring
          _ ≤ m := hmq)
    have : 2 * (2 * K * q) = 272 * 2 ^ k * q := by
      dsimp only [K]
      ring
    dsimp only [T]
    omega
  obtain ⟨hq_le_g2, hrs⟩ := readK_matching_params (by omega) hq_ge1 hTq
  -- Step 2: either `feet` is already large, or a matching hits every foot `≥ r` times.
  by_cases hbig : 2 ^ (g / 2) ≤ feet.length
  · exact (Nat.pow_le_pow_right two_pos (by omega)).trans (hbig.trans hfeet_len)
  · push Not at hbig
    obtain ⟨μ, hμ_prop, hμ_cross⟩ :=
      exists_perfectMatching_crossEdges_ge hsm (Nat.succ_pos _) hrs feet
        (fun p hp => (hfeet_spec p hp).1) (fun p hp => (hfeet_spec p hp).2.1)
        (fun p hp => (hfeet_spec p hp).2.2) (feet_mul_sub_pow_lt (by omega) hbig h2g)
    let μP : PerfMatch m := ⟨μ, hμ_prop⟩
    obtain ⟨cover, hcov_len, hcov_feet, hcov_sub, hcov_all⟩ := hcover (perfMatchEdgeBits μP)
    have hm1 : 1 ≤ m := by
      have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    exact (two_pow_sub_one_le_feet_of_permIP_cover hm1 (by omega) b (matchingIP m) P hcomp
      feet μP (perfMatchEdgeBits μP) (matchingIP_of_perfMatch μP)
      (fun idx hidx => hμ_cross _ (List.getElem_mem hidx)) cover hcov_len
      (fun idx h h' => (hcov_feet idx h h').1) (fun idx h h' => (hcov_feet idx h h').2)
      hcov_sub hcov_all).trans hfeet_len

/-- Fixed-family logarithmic form of `matchingIP_readK_nbp_coNbp_lower_bound`, remaining
superpolynomial for every growing `k ≤ (1 / 2 - ε) * log₂ m`. -/
theorem matchingIP_readK_nbp_coNbp_log_lower_bound {m V k S : ℕ} (hk : 1 ≤ k) (b : Bool)
    (P : NBP (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool V) (hread : P.IsReadK k)
    (hS : P.wireCount + 1 ≤ 2 ^ S)
    (hcomp : ∀ w, P.Accepts w ↔ matchingIP m w = b) :
    Nat.log 2 (m / (S + 1)) ≤ 2 * k + 2 * Nat.log 2 k + 15 := by
  by_contra hgt
  push Not at hgt
  set ℓ := Nat.log 2 k
  have hge16 : 2 * k + 2 * ℓ + 16 ≤ Nat.log 2 (m / (S + 1)) := hgt
  have hdiv_ne : m / (S + 1) ≠ 0 := fun h0 => by
    rw [h0, Nat.log_zero_right] at hge16
    omega
  have hmul_le_m : (S + 1) * 2 ^ (2 * k + 2 * ℓ + 16) ≤ m := by
    have := (Nat.le_div_iff_mul_le (Nat.succ_pos S)).mp
      ((Nat.pow_le_pow_right two_pos hge16).trans (Nat.pow_log_le_self 2 hdiv_ne))
    linarith
  have hk_sq : k ^ 2 ≤ 2 ^ (2 * ℓ + 2) :=
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two k).le 2).trans_eq (by
      rw [← pow_mul]
      congr 1
      omega)
  have hbig_pow : 16384 * k ^ 2 * 4 ^ k ≤ 2 ^ (2 * k + 2 * ℓ + 16) :=
    calc 16384 * k ^ 2 * 4 ^ k = 2 ^ 14 * k ^ 2 * 2 ^ (2 * k) := by
          rw [show (4 : ℕ) ^ k = 2 ^ (2 * k) from (pow_mul 2 2 k).symm]
          rfl
      _ ≤ 2 ^ 14 * 2 ^ (2 * ℓ + 2) * 2 ^ (2 * k) := by gcongr
      _ = 2 ^ (2 * k + 2 * ℓ + 16) := by
          rw [← pow_add, ← pow_add]
          congr 1
          ring
  have hm_ge_big : (S + 1) * (16384 * k ^ 2 * 4 ^ k) ≤ m :=
    (Nat.mul_le_mul_left (S + 1) hbig_pow).trans hmul_le_m
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  have hm_ge : 2176 * 4 ^ k ≤ m :=
    (Nat.mul_le_mul_right _ (by nlinarith : 2176 ≤ 16384 * k ^ 2)).trans <|
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos S)).trans hm_ge_big
  have hpow_ub : 2 ^ (m / (2176 * 4 ^ k) - 1) ≤ 2 ^ (4 * k ^ 2 * S) :=
    (matchingIP_readK_nbp_coNbp_lower_bound hk hm_ge b P hread hcomp).trans
      ((Nat.pow_le_pow_left hS _).trans_eq (by rw [← pow_mul, mul_comm]))
  have hexp_le : m / (2176 * 4 ^ k) - 1 ≤ 4 * k ^ 2 * S :=
    (Nat.pow_le_pow_iff_right one_lt_two).mp hpow_ub
  have hm_lt : m < (4 * k ^ 2 * S + 2) * (2176 * 4 ^ k) := by
    have h1 := Nat.lt_mul_div_succ m (by positivity : 0 < 2176 * 4 ^ k)
    have h2 := Nat.mul_le_mul_left (2176 * 4 ^ k)
      (show m / (2176 * 4 ^ k) + 1 ≤ 4 * k ^ 2 * S + 2 by omega)
    linarith
  have hcontra : (4 * k ^ 2 * S + 2) * (2176 * 4 ^ k) ≤ (S + 1) * (16384 * k ^ 2 * 4 ^ k) := by
    have hcoef := Nat.mul_le_mul_right (4 ^ k)
      (by nlinarith : (4 * k ^ 2 * S + 2) * 2176 ≤ (S + 1) * (16384 * k ^ 2))
    linarith
  omega

end Cslib.BranchingPrograms
