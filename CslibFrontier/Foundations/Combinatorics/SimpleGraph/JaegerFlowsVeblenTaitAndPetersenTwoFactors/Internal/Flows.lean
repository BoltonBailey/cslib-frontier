/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Multigraph
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Connectivity
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import Mathlib.Combinatorics.Hall.Finite

/-!
# Internal Kirchhoff Flow, Eulerian Peeling, Binary Lifting, Co-Tree, and Hall Matching Helpers

Shared internal infrastructure for Veblen's `2`-flow theorem, Jaeger's `4`- and `8`-flow theorems,
Tait's theorem, Petersen's snark, and Petersen's `2`-factorization. Imported privately by sibling
submodules and never re-exported publicly from the umbrella barrel.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors.Internal

open scoped BigOperators
open Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors

universe u

/-! ### 1. Subgraph degrees, Kirchhoff functoriality, cut-sum, and orientation flips -/

/-- Degree of vertex `v` within edge subset `F` (self-loops contribute `2`). -/
@[expose] def subDeg {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) (v : Fin n) : ℕ :=
  (F.filter fun e => G.tail e = v).card + (F.filter fun e => G.head e = v).card

/-- Splitting a filtered cardinality across a subset and its complement. -/
theorem card_filter_add_card_filter_sdiff {α : Type u} [DecidableEq α]
    {C F : Finset α} (hsub : C ⊆ F) (P : α → Prop) [DecidablePred P] :
    (C.filter P).card + ((F \ C).filter P).card = (F.filter P).card := by
  rw [← Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.disjoint_sdiff),
    ← Finset.filter_union, Finset.union_sdiff_of_subset hsub]

/-- Additivity of `subDeg` across a subset and its complement. -/
theorem subDeg_add_sdiff {n m : ℕ} (G : FinLoopMultigraph n m)
    {C F : Finset (Fin m)} (hsub : C ⊆ F) (v : Fin n) :
    subDeg G C v + subDeg G (F \ C) v = subDeg G F v := by
  unfold subDeg
  have h1 := card_filter_add_card_filter_sdiff hsub (fun e => G.tail e = v)
  have h2 := card_filter_add_card_filter_sdiff hsub (fun e => G.head e = v)
  omega

private theorem subDeg_eq_sum {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (v : Fin n) :
    subDeg G F v =
      ∑ e ∈ F, ((if G.tail e = v then 1 else 0) + (if G.head e = v then 1 else 0)) := by
  simp only [subDeg, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]

/-- Reversing edge orientations leaves `subDeg` invariant. -/
theorem subDeg_flipEdgeOrient {n m : ℕ} (G : FinLoopMultigraph n m)
    (R F : Finset (Fin m)) (v : Fin n) :
    subDeg (flipEdgeOrient G R) F v = subDeg G F v := by
  rw [subDeg_eq_sum, subDeg_eq_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only [flipEdgeOrient]
  split_ifs <;> omega

private theorem subDeg_insert_of_notMem {n m : ℕ} (G : FinLoopMultigraph n m)
    {F : Finset (Fin m)} {e : Fin m} (he : e ∉ F) (x : Fin n) :
    subDeg G (insert e F) x =
      subDeg G F x + (if G.tail e = x then 1 else 0) + (if G.head e = x then 1 else 0) := by
  rw [subDeg_eq_sum, subDeg_eq_sum, Finset.sum_insert he]
  omega

private theorem subDeg_erase {n m : ℕ} (G : FinLoopMultigraph n m)
    {F : Finset (Fin m)} {e : Fin m} (he : e ∈ F) (x : Fin n) :
    subDeg G F x =
      subDeg G (F.erase e) x + (if G.tail e = x then 1 else 0) +
        (if G.head e = x then 1 else 0) := by
  simpa only [Finset.insert_erase he] using subDeg_insert_of_notMem G (Finset.notMem_erase e F) x

/-- Two-torsion cancellation: if every element has order dividing `2`, then `a + b = 0 → a = b`. -/
theorem eq_of_add_eq_zero_two_torsion {A : Type u} [AddCommGroup A]
    (h2 : ∀ x : A, x + x = 0) {a b : A} (hab : a + b = 0) : a = b := by
  calc
    a = a + (b + b) := by rw [h2 b, add_zero]
    _ = (a + b) + b := by rw [add_assoc]
    _ = b := by rw [hab, zero_add]

/-- Signed-difference form of Kirchhoff flow conservation. -/
theorem isKirchhoffFlow_iff_sum_sub_eq_zero {n m : ℕ} (G : FinLoopMultigraph n m)
    {A : Type u} [AddCommGroup A] (φ : Fin m → A) :
    IsKirchhoffFlow G φ ↔
      ∀ v : Fin n,
        (∑ e : Fin m, ((if G.tail e = v then φ e else 0) -
          (if G.head e = v then φ e else 0))) = 0 :=
  forall_congr' fun _ => by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero]

/-- Post-composition by an additive group homomorphism preserves Kirchhoff flow conservation. -/
theorem isKirchhoffFlow_map {n m : ℕ} {G : FinLoopMultigraph n m} {A B : Type u}
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) {φ : Fin m → A} (hK : IsKirchhoffFlow G φ) :
    IsKirchhoffFlow G (fun e => f (φ e)) := fun v => by
  rw [← map_sum f, hK v, map_sum f]

private theorem isKirchhoffFlow_add {n m : ℕ} {G : FinLoopMultigraph n m} {A : Type u}
    [AddCommGroup A] {φ₁ φ₂ : Fin m → A} (h1 : IsKirchhoffFlow G φ₁)
    (h2 : IsKirchhoffFlow G φ₂) : IsKirchhoffFlow G (fun e => φ₁ e + φ₂ e) := fun v => by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1 v, h2 v]

private theorem isKirchhoffFlow_const_mul {n m : ℕ} {G : FinLoopMultigraph n m} (c : ℤ)
    {φ : Fin m → ℤ} (hK : IsKirchhoffFlow G φ) : IsKirchhoffFlow G (fun e => c * φ e) := fun v => by
  rw [← Finset.mul_sum, ← Finset.mul_sum, hK v]

/-- Product pairing of two Kirchhoff flows is a Kirchhoff flow. -/
theorem isKirchhoffFlow_prod {n m : ℕ} {G : FinLoopMultigraph n m}
    {A B : Type u} [AddCommGroup A] [AddCommGroup B] {φ₁ : Fin m → A} {φ₂ : Fin m → B}
    (h1 : IsKirchhoffFlow G φ₁) (h2 : IsKirchhoffFlow G φ₂) :
    IsKirchhoffFlow G (fun e => (φ₁ e, φ₂ e)) := fun v =>
  Prod.ext (by simp only [Prod.fst_sum, h1 v]) (by simp only [Prod.snd_sum, h2 v])

/-- Cut-sum conservation for any Kirchhoff flow across any vertex set `S`. -/
theorem kirchhoff_cut_sum {n m : ℕ} {G : FinLoopMultigraph n m} {A : Type u}
    [AddCommGroup A] {φ : Fin m → A} (hφ : IsKirchhoffFlow G φ) (S : Finset (Fin n)) :
    (∑ e ∈ Finset.univ.filter (fun e => G.tail e ∈ S ∧ G.head e ∉ S), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => G.tail e ∉ S ∧ G.head e ∈ S), φ e := by
  have h0 : ∑ v ∈ S, ∑ e : Fin m,
      ((if G.tail e = v then φ e else 0) - (if G.head e = v then φ e else 0)) = 0 :=
    Finset.sum_eq_zero fun v _ => (isKirchhoffFlow_iff_sum_sub_eq_zero G φ).mp hφ v
  rwa [Finset.sum_comm, Finset.sum_congr rfl fun e _ => show
      (∑ v ∈ S, ((if G.tail e = v then φ e else 0) - (if G.head e = v then φ e else 0))) =
        (if G.tail e ∈ S ∧ G.head e ∉ S then φ e else 0) -
          (if G.tail e ∉ S ∧ G.head e ∈ S then φ e else 0) by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;> simp [ht, hh],
    Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero] at h0

/-- Flipping edge orientations in `R` twice returns the original multigraph. -/
theorem flipEdgeOrient_involutive {n m : ℕ} (G : FinLoopMultigraph n m)
    (R : Finset (Fin m)) : flipEdgeOrient (flipEdgeOrient G R) R = G := by
  cases G
  simp only [flipEdgeOrient]
  congr 1 <;> funext e <;> by_cases he : e ∈ R <;> simp [he]

/-- Negating flow values on `R` transports a Kirchhoff flow across `flipEdgeOrient G R`. -/
theorem isKirchhoffFlow_flipEdgeOrient {n m : ℕ} {G : FinLoopMultigraph n m}
    {R : Finset (Fin m)} {A : Type u} [AddCommGroup A] {φ : Fin m → A}
    (hφ : IsKirchhoffFlow G φ) :
    IsKirchhoffFlow (flipEdgeOrient G R) (fun e => if e ∈ R then -φ e else φ e) := by
  rw [isKirchhoffFlow_iff_sum_sub_eq_zero] at hφ ⊢
  intro v
  refine (Finset.sum_congr rfl fun e _ => ?_).trans (hφ v)
  dsimp only [flipEdgeOrient]
  by_cases he : e ∈ R <;> by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [he, ht, hh]

/-! ### 2. Balanced ±1 orientations of even-degree subgraphs -/

/-- Every even-degree edge subset `F` admits a balanced `±1` Kirchhoff flow supported on `F`. -/
theorem exists_balanced_orient_of_even_degree {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (heven : ∀ v : Fin n, Even (subDeg G F v)) :
    ∃ φ : Fin m → ℤ, IsKirchhoffFlow G φ ∧
      (∀ e ∉ F, φ e = 0) ∧ (∀ e ∈ F, φ e = 1 ∨ φ e = -1) := by
  induction hk : F.card using Nat.strong_induction_on generalizing G F with
  | ind k ih =>
    rcases F.eq_empty_or_nonempty with rfl | ⟨e₁, he₁F⟩
    · exact ⟨0, fun _ => by simp, fun _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
    · by_cases hloop : G.tail e₁ = G.head e₁
      · rcases ih _ (hk ▸ Finset.card_erase_lt_of_mem he₁F) G (F.erase e₁) (fun x => by
          have := Nat.even_iff.mp (heven x)
          have := hloop ▸ subDeg_erase G he₁F x
          exact Nat.even_iff.mpr (by omega)) rfl with ⟨φ', hK', hz', hpm'⟩
        exact ⟨fun e => φ' e + if e = e₁ then 1 else 0,
          isKirchhoffFlow_add hK' (fun v => by simp [hloop]),
          fun e he => by simp [show e ≠ e₁ from fun h => he (h ▸ he₁F),
            hz' e fun h => he (Finset.mem_of_mem_erase h)],
          fun e he => if h : e = e₁ then Or.inl (by simp [h, hz' e₁ (Finset.notMem_erase e₁ F)])
            else by simpa [h] using hpm' e (Finset.mem_erase.mpr ⟨h, he⟩)⟩
      · have ⟨e₂, he₂_er, he₂_inc⟩ :
            ∃ e₂ ∈ F.erase e₁, G.tail e₂ = G.head e₁ ∨ G.head e₂ = G.head e₁ := by
          by_contra hno
          have hdeg := subDeg_erase G he₁F (G.head e₁)
          rw [subDeg_eq_sum G (F.erase e₁), Finset.sum_eq_zero fun e he => by grind] at hdeg
          have := Nat.even_iff.mp (heven (G.head e₁))
          simp only [hloop, ↓reduceIte] at hdeg; omega
        rcases Finset.mem_erase.mp he₂_er with ⟨he₂₁, he₂F⟩
        clear hloop
        wlog hjoin : G.tail e₂ = G.head e₁ generalizing G
        · have hh : (flipEdgeOrient G {e₂}).tail e₂ = (flipEdgeOrient G {e₂}).head e₁ := by
            simp [flipEdgeOrient, he₂_inc.resolve_left hjoin, Ne.symm he₂₁]
          rcases this (flipEdgeOrient G {e₂})
              (fun x => (subDeg_flipEdgeOrient G {e₂} F x).symm ▸ heven x) (Or.inl hh) hh with
            ⟨φ, hK, hz, hpm⟩
          exact ⟨fun e => if e ∈ ({e₂} : Finset (Fin m)) then -φ e else φ e,
            flipEdgeOrient_involutive G {e₂} ▸ isKirchhoffFlow_flipEdgeOrient hK,
            fun e he => by simp [hz e he], fun e he => by
              rcases hpm e he with h | h <;> by_cases h2 : e ∈ ({e₂} : Finset _) <;> simp [h2, h]⟩
        let G' : FinLoopMultigraph n m := ⟨G.tail, fun e => if e = e₁ then G.head e₂ else G.head e⟩
        set F' := F.erase e₂ with hF'
        have he₁_er2 : e₁ ∈ F' := Finset.mem_erase.mpr ⟨Ne.symm he₂₁, he₁F⟩
        rcases ih _ (hk ▸ Finset.card_erase_lt_of_mem he₂F) G' F' (fun x => by
            have h1 := subDeg_erase G he₂F x
            rw [hjoin, ← hF'] at h1
            have := subDeg_erase G he₁_er2 x
            have h3 := subDeg_erase G' he₁_er2 x
            rw [(subDeg_eq_sum G' (F'.erase e₁) x).trans <| (Finset.sum_congr rfl fun e he => by
                  simp [G', (Finset.mem_erase.mp he).left]).trans (subDeg_eq_sum G _ x).symm,
              show G'.tail e₁ = G.tail e₁ from rfl, show G'.head e₁ = G.head e₂ by simp [G']] at h3
            have := Nat.even_iff.mp (heven x)
            exact Nat.even_iff.mpr (by omega)) rfl with ⟨φ', hK', hz', hpm'⟩
        let φ (e : Fin m) : ℤ := if e = e₂ then φ' e₁ else φ' e
        refine ⟨φ, (isKirchhoffFlow_iff_sum_sub_eq_zero G φ).mpr fun x =>
            (sub_eq_zero.mp ?_).trans ((isKirchhoffFlow_iff_sum_sub_eq_zero G' φ').mp hK' x),
          fun e he => by simp [φ, show e ≠ e₂ from fun h => he (h ▸ he₂F),
            hz' e fun h => he (Finset.mem_of_mem_erase h)],
          fun e he => if h : e = e₂ then by simpa [φ, h] using hpm' e₁ he₁_er2
            else by simpa [φ, h] using hpm' e (Finset.mem_erase.mpr ⟨h, he⟩)⟩
        rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ {e₁, e₂}) fun e _ he
            => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
                  simp [φ, G', he.left, he.right], Finset.sum_pair he₂₁.symm]
        simp only [φ, G', he₂₁, hjoin, hz' e₂ (Finset.notMem_erase e₂ F), ↓reduceIte,
          ite_self, sub_self]; omega

/-! ### 3. Binary lifting and co-tree fundamental-cycle `ZMod 2` flows -/

private theorem exists_int_sign_flow_of_zmod2 {n m : ℕ} {G : FinLoopMultigraph n m}
    {ψ : Fin m → ZMod 2} (hK : IsKirchhoffFlow G ψ) :
    ∃ φ : Fin m → ℤ, IsKirchhoffFlow G φ ∧
      ∀ e : Fin m, (φ e = 0 ∨ φ e = 1 ∨ φ e = -1) ∧ (φ e = 0 ↔ ψ e = 0) := by
  let F : Finset (Fin m) := Finset.univ.filter fun e => ψ e ≠ 0
  rcases exists_balanced_orient_of_even_degree G F (fun v => by
      have hv := hK v
      simp only [ForMathlib.sum_zmodTwo_eq_card_filter] at hv
      exact ZMod.natCast_eq_zero_iff_even.mp (by
        rw [subDeg, Finset.filter_comm (p := fun e => ψ e ≠ 0),
          Finset.filter_comm (p := fun e => ψ e ≠ 0), Nat.cast_add, hv,
          CharTwo.add_self_eq_zero])) with ⟨φ, hKφ, hzero, hpm⟩
  exact ⟨φ, hKφ, fun e => if h0 : ψ e = 0 then by simp [h0, hzero e (by simp [F, h0])]
    else by rcases hpm e (by simp [F, h0]) with h | h <;> simp [h, h0]⟩

/-- Binary lifting from a nowhere-zero `ZMod 2 × ZMod 2` flow to a nowhere-zero integer `4`-flow. -/
theorem exists_int_four_flow_of_zmod2_prod {n m : ℕ} {G : FinLoopMultigraph n m}
    (h : HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2)) : HasNowhereZeroIntFlow G 4 := by
  rcases h with ⟨ψ, hK, hnz⟩
  rcases exists_int_sign_flow_of_zmod2 (isKirchhoffFlow_map (AddMonoidHom.fst _ _) hK) with
    ⟨φ₁, hK₁, hs₁⟩
  rcases exists_int_sign_flow_of_zmod2 (isKirchhoffFlow_map (AddMonoidHom.snd _ _) hK) with
    ⟨φ₂, hK₂, hs₂⟩
  refine ⟨fun e => φ₁ e + 2 * φ₂ e, isKirchhoffFlow_add hK₁ (isKirchhoffFlow_const_mul 2 hK₂),
    fun e => ?_⟩
  rcases (hs₁ e).left with h1 | h1 | h1 <;> rcases (hs₂ e).left with h2 | h2 | h2 <;>
    simp only [h1, h2] <;>
    first | exact absurd (Prod.ext ((hs₁ e).right.mp h1) ((hs₂ e).right.mp h2)) (hnz e) | decide

/-- Shorthand for the elementary abelian group `(ZMod 2)^3`. -/
abbrev Z2Cube := ZMod 2 × ZMod 2 × ZMod 2

/-- Binary lifting from a nowhere-zero `(ZMod 2)^3` flow to a nowhere-zero integer `8`-flow. -/
theorem exists_int_eight_flow_of_z2Cube {n m : ℕ} {G : FinLoopMultigraph n m}
    (h : HasNowhereZeroGroupFlow G Z2Cube) : HasNowhereZeroIntFlow G 8 := by
  rcases h with ⟨ψ, hK, hnz⟩
  rcases exists_int_sign_flow_of_zmod2 (isKirchhoffFlow_map (AddMonoidHom.fst _ _) hK) with
    ⟨φ₁, hK₁, hs₁⟩
  rcases exists_int_sign_flow_of_zmod2 (isKirchhoffFlow_map
      ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)) hK) with ⟨φ₂, hK₂, hs₂⟩
  rcases exists_int_sign_flow_of_zmod2 (isKirchhoffFlow_map
      ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)) hK) with ⟨φ₃, hK₃, hs₃⟩
  refine ⟨fun e => φ₁ e + 2 * φ₂ e + 4 * φ₃ e,
    isKirchhoffFlow_add (isKirchhoffFlow_add hK₁ (isKirchhoffFlow_const_mul 2 hK₂))
      (isKirchhoffFlow_const_mul 4 hK₃), fun e => ?_⟩
  rcases (hs₁ e).left with h1 | h1 | h1 <;> rcases (hs₂ e).left with h2 | h2 | h2 <;>
    rcases (hs₃ e).left with h3 | h3 | h3 <;> simp only [h1, h2, h3] <;>
    first
    | exact absurd (Prod.ext ((hs₁ e).right.mp h1)
        (Prod.ext ((hs₂ e).right.mp h2) ((hs₃ e).right.mp h3))) (hnz e)
    | decide

private theorem fundPath_deg_parity {n m : ℕ} (G : FinLoopMultigraph n m)
    (P : Finset (Fin m)) (u v : Fin n) (hfor : IsMultiForest G P) (hconn : MultiEdgeConn G P u v)
    (hmin : ∀ y ∈ P, ¬ MultiEdgeConn G (P.erase y) u v) (x : Fin n) :
    (subDeg G P x : ZMod 2) = (if x = u then (1 : ZMod 2) else 0) + (if x = v then 1 else 0) := by
  induction hk : P.card using Nat.strong_induction_on generalizing P u with
  | ind k ih =>
    by_cases huv : u = v
    · subst huv
      simp [Finset.eq_empty_of_forall_notMem fun y hy => hmin y hy (multiEdgeConn_refl G _ u),
        subDeg, CharTwo.add_self_eq_zero]
    · rcases exists_incident_of_conn_ne hconn huv with ⟨e₁, he₁P, hinc⟩
      have ⟨w, hends⟩ : ∃ w, (G.tail e₁ = u ∧ G.head e₁ = w) ∨ (G.tail e₁ = w ∧ G.head e₁ = u) :=
        hinc.elim (fun ht => ⟨G.head e₁, Or.inl ⟨ht, rfl⟩⟩)
          (fun hh => ⟨G.tail e₁, Or.inr ⟨rfl, hh⟩⟩)
      set P' := P.erase e₁
      have hP'_wv : MultiEdgeConn G P' w v := by
        have := isMultiForest_acyclic hfor he₁P
        have := hmin e₁ he₁P
        have := (multiEdgeConn_insert_iff G P' e₁ u v).mp (Finset.insert_erase he₁P ▸ hconn)
        simp only [← multiCompRep_eq_iff] at *
        grind
      have hP'_min : ∀ y ∈ P', ¬ MultiEdgeConn G (P'.erase y) w v := fun y hy hc =>
        hmin y (Finset.mem_of_mem_erase hy) <| multiEdgeConn_trans
          (multiEdgeConn_of_adj ⟨e₁, Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hy).left.symm, he₁P⟩, hends⟩)
          (multiEdgeConn_mono (fun z hz => by grind) hc)
      rw [subDeg_erase G he₁P,
        Nat.cast_add, Nat.cast_add, ih P'.card (hk ▸ Finset.card_erase_lt_of_mem he₁P) P' w
          (isMultiForest_subset hfor (Finset.erase_subset e₁ P)) hP'_wv hP'_min rfl,
        Nat.cast_ite, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp only [ht, hh, eq_comm (b := x)]
      · exact (by decide : ∀ a b c : ZMod 2, a + b + c + a = c + b) _ _ _
      · exact (by decide : ∀ a b c : ZMod 2, a + b + a + c = c + b) _ _ _

/-- For any spanning tree `S`, there is a `ZMod 2` Kirchhoff flow equal to `1` on every edge
outside `S`. -/
theorem exists_cotree_zmod2_flow {n m : ℕ} {G : FinLoopMultigraph n m}
    {S : Finset (Fin m)} (hS : IsMultiSpanningTree G S) :
    ∃ φ : Fin m → ZMod 2, IsKirchhoffFlow G φ ∧ ∀ e : Fin m, e ∉ S → φ e = 1 := by
  let cyc (e : Fin m) : Finset (Fin m) := insert e (fundPath G S (G.tail e) (G.head e))
  have hcyc_kir : ∀ e ∈ Finset.univ \ S,
      IsKirchhoffFlow G (fun x => if x ∈ cyc e then (1 : ZMod 2) else 0) := fun e he v => by
    set P := fundPath G S (G.tail e) (G.head e)
    have hfp := fundPath_spec hS.left
      (multiEdgeConn_of_compCount_eq_one hS.right (G.tail e) (G.head e))
    have hsum (Q : Fin m → Prop) [DecidablePred Q] :
        (∑ x ∈ Finset.univ.filter Q, if x ∈ cyc e then (1 : ZMod 2) else 0) =
          (((cyc e).filter Q).card : ZMod 2) := by
      rw [Finset.sum_boole, Finset.filter_comm, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum, hsum]
    refine eq_of_add_eq_zero_two_torsion CharTwo.add_self_eq_zero ?_
    rw [← Nat.cast_add, ← subDeg,
      subDeg_insert_of_notMem G (F := P)
        (fun h => (Finset.mem_sdiff.mp he).right (Finset.filter_subset _ _ h)) v,
      Nat.cast_add, Nat.cast_add, fundPath_deg_parity G P (G.tail e) (G.head e)
        (isMultiForest_subset hS.left (Finset.filter_subset _ _)) hfp.left hfp.right v,
      Nat.cast_ite, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    by_cases h1 : G.tail e = v <;> by_cases h2 : G.head e = v <;>
      simp [h1, h2, Ne.symm, CharTwo.add_self_eq_zero]
  exact ⟨fun x => ∑ e ∈ Finset.univ \ S, if x ∈ cyc e then (1 : ZMod 2) else 0, fun v => by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter (fun e => G.head e = v))]
    exact Finset.sum_congr rfl fun e he => hcyc_kir e he v,
    fun x hxS => (Finset.sum_eq_single x (fun e _ hne => by
      simp [cyc, Ne.symm hne, show x ∉ fundPath G S (G.tail e) (G.head e) from
        fun h => hxS (Finset.filter_subset _ _ h)])
      (fun h => absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩) h)).trans (by simp [cyc])⟩

/-! ### 4. Regular bipartite Hall matching peeling and cubic `3`-coloring helpers -/

/-- Peels a single perfect matching from an `r`-regular directed bipartite multigraph (`r ≥ 1`)
using Hall's marriage theorem. -/
theorem hall_peel_matching {n m : ℕ} (G : FinLoopMultigraph n m)
    (E : Finset (Fin m)) (S T : Finset (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (hE_src : ∀ e ∈ E, G.tail e ∈ S) (hE_dst : ∀ e ∈ E, G.head e ∈ T)
    (hout : ∀ v ∈ S, (E.filter fun e => G.tail e = v).card = r)
    (hin : ∀ w ∈ T, (E.filter fun e => G.head e = w).card = r) :
    ∃ M ⊆ E,
      (∀ v ∈ S, (M.filter fun e => G.tail e = v).card = 1) ∧
      (∀ w ∈ T, (M.filter fun e => G.head e = w).card = 1) := by
  have hfiber (g : Fin m → Fin n) (U : Finset (Fin n)) (hmem : ∀ e ∈ E, g e ∈ U)
      (hdeg : ∀ u ∈ U, (E.filter fun e => g e = u).card = r) : E.card = U.card * r :=
    (Finset.card_eq_sum_card_fiberwise hmem).trans (by
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul])
  have hST_card : S.card = T.card := Nat.eq_of_mul_eq_mul_right hr
    ((hfiber G.tail S hE_src hout).symm.trans (hfiber G.head T hE_dst hin))
  let nbr (v : {v : Fin n // v ∈ S}) : Finset (Fin n) :=
    (E.filter fun e => G.tail e = v.val).image G.head
  have hhall (A : Finset {v : Fin n // v ∈ S}) : A.card ≤ (A.biUnion nbr).card :=
    Nat.le_of_mul_le_mul_right (by
      let EA := A.biUnion fun v => E.filter fun e => G.tail e = v.val
      calc A.card * r
          = ∑ v ∈ A, (E.filter fun e => G.tail e = v.val).card := by
              rw [Finset.sum_congr rfl fun v _ => hout v.val v.property,
                Finset.sum_const, smul_eq_mul]
        _ = EA.card := (Finset.card_biUnion fun _ _ _ _ h => Finset.disjoint_left.mpr fun _ h1 h2 =>
              h (Subtype.ext ((Finset.mem_filter.mp h1).right.symm.trans
                (Finset.mem_filter.mp h2).right))).symm
        _ = ∑ w ∈ A.biUnion nbr, (EA.filter fun e => G.head e = w).card :=
              Finset.card_eq_sum_card_fiberwise fun e he => (Finset.mem_biUnion.mp he).elim
                fun v ⟨hv, hfv⟩ => Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem _ hfv⟩
        _ ≤ ∑ w ∈ A.biUnion nbr, (E.filter fun e => G.head e = w).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset_filter _
                (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _))
        _ = (A.biUnion nbr).card * r := by
              rw [Finset.sum_congr rfl fun w hw => hin w ((Finset.mem_biUnion.mp hw).elim fun _
                ⟨_, h⟩ => (Finset.mem_image.mp h).elim fun e ⟨he, hr⟩ => hr ▸ hE_dst e
                  (Finset.mem_filter.mp he).left), Finset.sum_const, smul_eq_mul]) hr
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hhall with ⟨f, hfinj, hfnbr⟩
  let pick (v : {v : Fin n // v ∈ S}) := (Finset.mem_image.mp (hfnbr v)).choose
  have hpick (v) : pick v ∈ E ∧ G.tail (pick v) = v.val ∧ G.head (pick v) = f v :=
    have h := (Finset.mem_image.mp (hfnbr v)).choose_spec
    ⟨(Finset.mem_filter.mp h.left).left, (Finset.mem_filter.mp h.left).right, h.right⟩
  have hf_img : Finset.univ.image f = T := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun v _ => (hpick v).right.right ▸ hE_dst _ (hpick v).left)
    (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hST_card])
  let M := Finset.univ.image pick
  have hcard_one (g : Fin m → Fin n) (x₀ : {v : Fin n // v ∈ S}) (w : Fin n)
      (hx₀ : g (pick x₀) = w) (huniq : ∀ x, g (pick x) = w → x = x₀) :
      (M.filter fun e => g e = w).card = 1 :=
    Finset.card_eq_one.mpr ⟨pick x₀, Finset.ext fun e => by
      simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨⟨x, hx⟩, hg⟩ => hx ▸ congrArg pick (huniq x (hx ▸ hg)),
        fun h => h ▸ ⟨⟨x₀, rfl⟩, hx₀⟩⟩⟩
  exact ⟨M, Finset.image_subset_iff.mpr fun v _ => (hpick v).left,
    fun v hvS => hcard_one G.tail ⟨v, hvS⟩ v (hpick ⟨v, hvS⟩).right.left
      (fun x hx => Subtype.ext ((hpick x).right.left.symm.trans hx)),
    fun w hwT => (Finset.mem_image.mp (hf_img.symm ▸ hwT)).elim fun v₀ ⟨_, hv₀⟩ =>
      hcard_one G.head v₀ w ((hpick v₀).right.right.trans hv₀)
        (fun x hx => hfinj ((hpick x).right.right.symm.trans (hx.trans hv₀.symm)))⟩

/-- Bijection between `Fin 3` colors and the three nonzero elements of `ZMod 2 × ZMod 2`. -/
@[expose] def colorToV4 : Fin 3 → ZMod 2 × ZMod 2
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 1)

/-- Two edges both incident to vertex `v` share an endpoint. -/
theorem multiEdge_share_vertex {n m : ℕ} {G : FinLoopMultigraph n m}
    {e₁ e₂ : Fin m} {v : Fin n}
    (h1 : G.tail e₁ = v ∨ G.head e₁ = v) (h2 : G.tail e₂ = v ∨ G.head e₂ = v) :
    G.tail e₁ = G.tail e₂ ∨ G.tail e₁ = G.head e₂ ∨
      G.head e₁ = G.tail e₂ ∨ G.head e₁ = G.head e₂ := by
  grind

private theorem loopless_inc_partition {n m : ℕ} {G : FinLoopMultigraph n m}
    (hloop : IsLooplessMulti G) (v : Fin n) :
    Disjoint (Finset.univ.filter fun e => G.tail e = v)
        (Finset.univ.filter fun e => G.head e = v) ∧
      (Finset.univ.filter fun e => G.tail e = v) ∪ (Finset.univ.filter fun e => G.head e = v) =
        Finset.univ.filter fun e => G.tail e = v ∨ G.head e = v :=
  ⟨Finset.disjoint_left.mpr fun e h1 h2 =>
      hloop e ((Finset.mem_filter.mp h1).right.trans (Finset.mem_filter.mp h2).right.symm),
   Finset.ext fun e => by simp⟩

/-- In a properly `3`-edge-colored loopless cubic multigraph, the `3` incident edges at `v` receive
all `3` colors bijectively. -/
theorem cubic_incident_color_bij {n m : ℕ} {G : FinLoopMultigraph n m}
    (hloop : IsLooplessMulti G) (hreg : ∀ v : Fin n, multiVertDegree G v = 3)
    {col : Fin m → Fin 3}
    (hcol : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
      (G.tail e₁ = G.tail e₂ ∨ G.tail e₁ = G.head e₂ ∨
        G.head e₁ = G.tail e₂ ∨ G.head e₁ = G.head e₂) → col e₁ ≠ col e₂)
    (v : Fin n) :
    let incSet := Finset.univ.filter fun e : Fin m => G.tail e = v ∨ G.head e = v
    Set.InjOn col (incSet : Set (Fin m)) ∧ incSet.image col = Finset.univ := by
  rcases loopless_inc_partition hloop v with ⟨hdisj, hunion⟩
  dsimp only
  set incSet := Finset.univ.filter fun e : Fin m => G.tail e = v ∨ G.head e = v
  have hinj : Set.InjOn col (incSet : Set (Fin m)) := fun e₁ h1 e₂ h2 hEq => by_contra fun hne =>
    hcol e₁ e₂ hne (multiEdge_share_vertex (Finset.mem_filter.mp h1).right
      (Finset.mem_filter.mp h2).right) hEq
  refine ⟨hinj, Finset.eq_univ_of_card _ ?_⟩
  rw [Finset.card_image_of_injOn hinj, ← hunion, Finset.card_union_of_disjoint hdisj,
    Fintype.card_fin]
  exact hreg v

/-- Converting a proper `3`-edge-coloring of a loopless cubic multigraph into a nowhere-zero
`ZMod 2 × ZMod 2` flow via `colorToV4`. -/
theorem colorToV4_flow_of_cubic_coloring {n m : ℕ} {G : FinLoopMultigraph n m}
    (hloop : IsLooplessMulti G) (hreg : ∀ v : Fin n, multiVertDegree G v = 3)
    {col : Fin m → Fin 3}
    (hcol : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
      (G.tail e₁ = G.tail e₂ ∨ G.tail e₁ = G.head e₂ ∨
        G.head e₁ = G.tail e₂ ∨ G.head e₁ = G.head e₂) → col e₁ ≠ col e₂) :
    IsNowhereZeroGroupFlow G (fun e => colorToV4 (col e)) := by
  refine ⟨fun v => ?_, fun e => (by decide : ∀ c : Fin 3, colorToV4 c ≠ 0) (col e)⟩
  rcases loopless_inc_partition hloop v with ⟨hdisj, hunion⟩
  rcases cubic_incident_color_bij hloop hreg hcol v with ⟨hinj, himg⟩
  exact eq_of_add_eq_zero_two_torsion (by decide) <| by
    rw [← Finset.sum_union hdisj, hunion, ← Finset.sum_image hinj, himg]
    decide

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors.Internal
