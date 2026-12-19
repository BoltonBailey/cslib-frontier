/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Pebbling.PaulTarjanCeloni.FanIn
public import CslibFrontier.Init
import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic concentrators, Valiant superconcentrators, and bipartite expanders

Self-contained probabilistic graph building blocks for the Paul–Tarjan–Celoni construction:

* `SCData`, `SCData.inIdx`, `SCData.outIdx`, and `valiantSCData`: linear-size (`≤ 108 * m`
  vertices) in-degree-`≤ 2` acyclic superconcentrators built from probabilistic
  `(m, ⌊3 * m / 4⌋)`-concentrators of out-degree `12` ([Pinsker1973]) via Valiant's recursive
  construction ([Valiant1976]) and `fanInTarget` binary fan-in trees.
* `exists_in_expander` and `exists_out_expander`: degree-`16` `(256·2^d, 512·2^d)` and degree-`8`
  `(512·2^d, 256·2^d)` bipartite vertex expanders used in the recursive Paul–Tarjan–Celoni step.
-/

public section

namespace Cslib.Pebbling.PaulTarjanCeloni

/-! ### 1. Pinsker `(m, ⌊3 * m / 4⌋)`-concentrators -/

private theorem choose_pred_mul_pow_le {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    r.choose (s - 1) * s ^ s ≤ (3 * r) ^ s := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos (s - 1))
  have hs_fac : s.factorial = s * (s - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, Nat.factorial_succ, Nat.sub_add_cancel hs]
  have hr_pow : r ^ (s - 1) * r = r ^ s := by rw [← pow_succ, Nat.sub_add_cancel hs]
  calc (r.choose (s - 1) * s ^ s) * (s - 1).factorial
      = ((s - 1).factorial * r.choose (s - 1)) * s ^ s := by ring
    _ = r.descFactorial (s - 1) * s ^ s := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ r ^ (s - 1) * (3 ^ s * s.factorial) :=
        Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.pow_self_le_three_pow_mul_factorial s)
    _ = r ^ (s - 1) * s * 3 ^ s * (s - 1).factorial := by
        rw [hs_fac]
        ring
    _ ≤ r ^ (s - 1) * r * 3 ^ s * (s - 1).factorial := by gcongr
    _ = (3 * r) ^ s * (s - 1).factorial := by
        rw [hr_pow, mul_pow]
        ring

private def pinskerPolyCheck (m : ℕ) : Bool :=
  let r := 3 * m / 4
  (List.range (m / 2 + 1)).all fun s =>
    decide (s = 0 ∨ 36 * m * r * (s - 1) ^ 12 ≤ r ^ 12 * s ^ 2)

private theorem pinskerPolyCheck_small :
    (List.range 90).all (fun m => decide (m < 4) || pinskerPolyCheck m) = true := by
  decide

private theorem pinsker_poly_ineq {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : 2 * s ≤ m) :
    let r := 3 * m / 4
    36 * m * r * (s - 1) ^ 12 ≤ r ^ 12 * s ^ 2 := by
  intro r
  by_cases hm90 : m < 90
  · have hmem := List.all_eq_true.1 pinskerPolyCheck_small m (List.mem_range.2 hm90)
    rw [decide_eq_false (by omega : ¬ m < 4), Bool.false_or, pinskerPolyCheck] at hmem
    rcases of_decide_eq_true
      (List.all_eq_true.1 hmem s (List.mem_range.2 (by omega))) with h0 | hok
    · omega
    · exact hok
  · have hr_ge : 89 * m ≤ 120 * r := by
      dsimp only [r]
      omega
    have hs_le : 89 * s ≤ 60 * r := by omega
    have hcore : 36 * m * s ^ 10 ≤ r ^ 11 := by
      refine Nat.le_of_mul_le_mul_right ?_ (by decide : 0 < 89 ^ 11)
      calc (36 * m * s ^ 10) * 89 ^ 11
          = 36 * (89 * m) * (89 * s) ^ 10 := by
            rw [mul_pow]
            ring
        _ ≤ 36 * (120 * r) * (60 * r) ^ 10 := by gcongr
        _ = (36 * 120 * 60 ^ 10) * r ^ 11 := by
            rw [mul_pow]
            ring
        _ ≤ 89 ^ 11 * r ^ 11 := Nat.mul_le_mul_right _ (by decide)
        _ = r ^ 11 * 89 ^ 11 := by ring
    calc 36 * m * r * (s - 1) ^ 12
        ≤ 36 * m * r * s ^ 12 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le s 1) 12)
      _ = (36 * m * s ^ 10) * (r * s ^ 2) := by ring
      _ ≤ r ^ 11 * (r * s ^ 2) := Nat.mul_le_mul_right _ hcore
      _ = r ^ 12 * s ^ 2 := by ring

private theorem pinsker_term_le {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : 2 * s ≤ m) :
    let r := 3 * m / 4
    4 ^ s * (m.choose s * r.choose (s - 1) * (s - 1) ^ (12 * s)) ≤ r ^ (12 * s) := by
  intro r
  have h1 := Nat.choose_mul_pow_le_three_mul_pow m s
  have h2 := choose_pred_mul_pow_le hs1 (by omega : s ≤ r)
  have hpoly := pinsker_poly_ineq hm hs1 hsm
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < s) (2 * s))
  calc (4 ^ s * (m.choose s * r.choose (s - 1) * (s - 1) ^ (12 * s))) * s ^ (2 * s)
      = 4 ^ s * (m.choose s * s ^ s) * (r.choose (s - 1) * s ^ s) * (s - 1) ^ (12 * s) := by
          rw [show 2 * s = s + s by omega, pow_add]
          ring
    _ ≤ 4 ^ s * (3 * m) ^ s * (3 * r) ^ s * (s - 1) ^ (12 * s) := by gcongr
    _ = (36 * m * r * (s - 1) ^ 12) ^ s := by
          rw [show 36 * m * r = 4 * (3 * m) * (3 * r) by ring]
          simp only [mul_pow, ← pow_mul]
    _ ≤ (r ^ 12 * s ^ 2) ^ s := pow_le_pow_left₀ (Nat.zero_le _) hpoly s
    _ = r ^ (12 * s) * s ^ (2 * s) := by rw [mul_pow, ← pow_mul, ← pow_mul]

private theorem exists_matching_of_not_badMaps {m r : ℕ} (hmr : m / 2 ≤ r)
    {h : Fin m → Fin 12 → Fin r}
    (hh : ∀ s ∈ Finset.Ico 1 (m / 2 + 1), h ∉ Cslib.Bipartite.badMaps m r 12 s (s - 1))
    (S : Finset (Fin m)) (hS : S.card ≤ m / 2) :
    ∃ g : {x // x ∈ S} → Fin r, Function.Injective g ∧ ∀ x, ∃ t : Fin 12, h x.val t = g x := by
  classical
  have hHall : ∀ A : Finset ↥S,
      A.card ≤ (A.biUnion fun x => Finset.univ.image (h x.val)).card := fun A => by
    let B : Finset (Fin m) := A.image Subtype.val
    have hBcard : B.card = A.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hBsub : B ⊆ S := Finset.image_subset_iff.2 fun x _ => x.property
    have hbi : A.biUnion (fun x : ↥S => Finset.univ.image (h x.val)) =
        B.biUnion fun u => Finset.univ.image (h u) := by
      ext y
      simp [B]
    rw [hbi, ← hBcard]
    by_cases hBe : B.card = 0
    · simp [hBe]
    · have hBm : B.card ≤ m / 2 := (Finset.card_le_card hBsub).trans hS
      by_contra hlt
      obtain ⟨T, hsubT, hcardT⟩ := Finset.exists_superset_card_eq
        (by omega : (B.biUnion fun u => Finset.univ.image (h u)).card ≤ B.card - 1)
        (by rw [Fintype.card_fin]; omega)
      exact hh B.card (Finset.mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 hBe, by omega⟩)
        (Cslib.Bipartite.mem_badMaps.2 ⟨B, rfl, T, hcardT, fun u hu t =>
          hsubT (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)⟩)
  obtain ⟨g, hginj, hgmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun x : ↥S => Finset.univ.image (h x.val))).1 hHall
  refine ⟨g, hginj, fun x => ?_⟩
  obtain ⟨t, _, ht⟩ := Finset.mem_image.1 (hgmem x)
  exact ⟨t, ht⟩

private theorem exists_pinsker_concentrator {m : ℕ} (hm : 4 ≤ m) :
    ∃ h : Fin m → Fin 12 → Fin (3 * m / 4),
      ∀ S : Finset (Fin m), S.card ≤ m / 2 →
        ∃ g : {x // x ∈ S} → Fin (3 * m / 4),
          Function.Injective g ∧ ∀ x, ∃ t : Fin 12, h x.val t = g x := by
  classical
  let r := 3 * m / 4
  let Ω := Fin m → Fin 12 → Fin r
  let allBad : Finset Ω :=
    (Finset.Ico 1 (m / 2 + 1)).biUnion fun s => Cslib.Bipartite.badMaps m r 12 s (s - 1)
  have hM_pos : 0 < r ^ (12 * m) := pow_pos (by omega) (12 * m)
  have hterm : ∀ s ∈ Finset.Ico 1 (m / 2 + 1),
      4 ^ s * (Cslib.Bipartite.badMaps m r 12 s (s - 1)).card ≤ r ^ (12 * m) := fun s hs => by
    have ⟨hs1, hs2⟩ := Finset.mem_Ico.1 hs
    have ht := pinsker_term_le hm hs1 (by omega)
    dsimp only at ht
    calc 4 ^ s * (Cslib.Bipartite.badMaps m r 12 s (s - 1)).card
        ≤ 4 ^ s * (m.choose s * r.choose (s - 1) * ((s - 1) ^ (12 * s) * r ^ (12 * (m - s)))) :=
          Nat.mul_le_mul_left _ (Cslib.Bipartite.card_badMaps_le m r 12 s (s - 1))
      _ = (4 ^ s * (m.choose s * r.choose (s - 1) * (s - 1) ^ (12 * s))) *
            r ^ (12 * (m - s)) := by ring
      _ ≤ r ^ (12 * s) * r ^ (12 * (m - s)) := Nat.mul_le_mul_right _ ht
      _ = r ^ (12 * m) := by
          rw [← pow_add]
          congr 1
          omega
  have hallBad_lt : allBad.card < (Finset.univ : Finset Ω).card := by
    have hcard_univ : (Finset.univ : Finset Ω).card = r ^ (12 * m) := by
      simp only [Ω, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    rw [hcard_univ]
    exact Finset.card_biUnion_le.trans_lt
      (Nat.sum_Ico_lt_of_four_pow_mul_le (m / 2) _ hM_pos _ hterm)
  obtain ⟨h, _, hh_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  exact ⟨h, exists_matching_of_not_badMaps (by omega)
    fun s hs hbad => hh_not (Finset.mem_biUnion.2 ⟨s, hs, hbad⟩)⟩

/-! ### 2. Valiant recursive binarized superconcentrators (`C_SC = 108`) -/

/-- An `m`-input, `m`-output acyclic in-degree-`≤ 2` superconcentrator on `Fin nV` (`nV ≤ 108 * m`)
with inputs at `0 .. m - 1` (all sources) and outputs at `m .. 2 * m - 1`. -/
structure SCData (m : ℕ) where
  /-- Number of vertices. -/
  nV : ℕ
  /-- At least `2 * m` vertices for `m` inputs and `m` outputs. -/
  hm2 : 2 * m ≤ nV
  /-- Linear size bound `nV ≤ 108 * m`. -/
  nV_le : nV ≤ 108 * m
  /-- Directed predecessor relation. -/
  adj : Fin nV → Fin nV → Prop
  /-- Acyclicity. -/
  wf : WellFounded adj
  /-- Maximum in-degree at most `2`. -/
  indeg_le : ∀ v, {u | adj u v}.ncard ≤ 2
  /-- Input vertices `0 .. m - 1` are sources. -/
  in_src : ∀ i : Fin m, ∀ u, ¬ adj u ⟨i.val, by omega⟩
  /-- Superconcentrator Menger-avoiding property. -/
  sc_prop : ∀ (U : Finset (Fin nV)) (X Y : Finset (Fin m)),
    U.card < X.card → X.card ≤ Y.card →
    ∃ x ∈ X, ∃ y ∈ Y,
      AvoidingPath ⟨adj⟩ U ⟨x.val, by omega⟩ ⟨m + y.val, by omega⟩

/-- Input vertex `i` of `sc : SCData m` inside `Fin sc.nV`. -/
@[expose] def SCData.inIdx {m : ℕ} (sc : SCData m) (i : Fin m) : Fin sc.nV :=
  ⟨i.val, by have := sc.hm2; omega⟩

/-- Output vertex `j` of `sc : SCData m` inside `Fin sc.nV`. -/
@[expose] def SCData.outIdx {m : ℕ} (sc : SCData m) (j : Fin m) : Fin sc.nV :=
  ⟨m + j.val, by have := sc.hm2; omega⟩

private noncomputable def scEquivOfRest {V Rest : Type*} [Fintype Rest] {m nRest : ℕ}
    (hcard : Fintype.card Rest = nRest) (e1 : V ≃ Fin m ⊕ Fin m ⊕ Rest) :
    V ≃ Fin (m + m + nRest) :=
  let tri : Fin m ⊕ Fin m ⊕ Fin nRest ≃ Fin (m + m + nRest) :=
    ((Equiv.sumAssoc (Fin m) (Fin m) (Fin nRest)).symm.trans
      (Equiv.sumCongr finSumFinEquiv (.refl _))).trans finSumFinEquiv
  e1.trans ((Equiv.sumCongr (.refl _) (Equiv.sumCongr (.refl _)
    (Fintype.equivFinOfCardEq hcard))).trans tri)

private theorem scEquivOfRest_inl {V Rest : Type*} [Fintype Rest] {m nRest : ℕ}
    {hcard : Fintype.card Rest = nRest} {e1 : V ≃ Fin m ⊕ Fin m ⊕ Rest}
    {x : V} {i : Fin m} (hx : e1 x = .inl i) :
    scEquivOfRest hcard e1 x = ⟨i.val, by omega⟩ := by
  apply Fin.ext
  simp [scEquivOfRest, hx]

private theorem scEquivOfRest_inr_inl {V Rest : Type*} [Fintype Rest] {m nRest : ℕ}
    {hcard : Fintype.card Rest = nRest} {e1 : V ≃ Fin m ⊕ Fin m ⊕ Rest}
    {y : V} {j : Fin m} (hy : e1 y = .inr (.inl j)) :
    scEquivOfRest hcard e1 y = ⟨m + j.val, by omega⟩ := by
  apply Fin.ext
  simp [scEquivOfRest, hy, Nat.add_comm]

private theorem card_le_filter_not_mem_add {α β : Type*} [DecidableEq β]
    (S : Finset α) (U U0 : Finset β) (f : α → β) (hf : Function.Injective f)
    (hU : ∀ x, f x ∈ U → f x ∈ U0) :
    S.card ≤ (S.filter fun x => f x ∉ U).card + U0.card := by
  have hinj : (S.filter fun x => f x ∈ U).card ≤ U0.card :=
    Finset.card_le_card_of_injOn f (fun _ hx => hU _ (Finset.mem_filter.1 hx).2)
      fun _ _ _ _ h => hf h
  finset_card

/-- Base bipartite `K_{m, m}` binarized superconcentrator for `1 ≤ m < 8`. -/
private inductive SCBaseV (m : ℕ) : Type
  | inV (i : Fin m)
  | tree (b : Fin m) (h : Fin (m - 1))
  | outV (b : Fin m)
  deriving DecidableEq

private noncomputable def scBaseEquiv (m : ℕ) :
    SCBaseV m ≃ Fin (m + m + m * (m - 1)) :=
  scEquivOfRest (by simp [Fintype.card_prod, Fintype.card_fin])
    { toFun
        | .inV i => .inl i
        | .outV b => .inr (.inl b)
        | .tree b h => .inr (.inr (b, h))
      invFun
        | .inl i => .inV i
        | .inr (.inl b) => .outV b
        | .inr (.inr (b, h)) => .tree b h
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | _ | ⟨_, _⟩ <;> rfl }

private def scBaseAdj (m : ℕ) : SCBaseV m → SCBaseV m → Prop
  | _, .inV _ => False
  | u, .tree b h => ∃ bit : Bool, u = fanInTarget m (.tree b) .inV h bit
  | u, .outV b =>
      if hm : 2 ≤ m then u = .tree b ⟨0, by omega⟩
      else ∃ l : Fin m, u = .inV l

private theorem wf_scBaseAdj (m : ℕ) : WellFounded (scBaseAdj m) := by
  have hIn : ∀ i, Acc (scBaseAdj m) (.inV i) := fun _ => ⟨_, fun _ h => False.elim h⟩
  have hTree : ∀ b h, Acc (scBaseAdj m) (.tree b h) := fun b =>
    acc_fanIn (scBaseAdj m) m (.tree b) .inV (fun _ _ => id) hIn
  refine ⟨fun | .inV i => hIn i | .tree b h => hTree b h | .outV b => ⟨_, fun u hu => ?_⟩⟩
  dsimp only [scBaseAdj] at hu
  split_ifs at hu with hm
  · exact hu ▸ hTree b ⟨0, by omega⟩
  · rcases hu with ⟨l, rfl⟩
    exact hIn l

private theorem scBase_indeg_le (m : ℕ) (v : Fin (m + m + m * (m - 1))) :
    {u | scBaseAdj m ((scBaseEquiv m).symm u) ((scBaseEquiv m).symm v)}.ncard ≤ 2 := by
  refine ncard_equiv_preimage_le (scBaseEquiv m) (scBaseAdj m) v ?_
  cases (scBaseEquiv m).symm v with
  | inV _ => exact ncard_pred_eq_empty_le fun _ h => h
  | tree b h => exact ncard_fanInTarget_le_two (.tree b) .inV h _ fun _ => id
  | outV b =>
    by_cases hm : 2 ≤ m
    · refine ncard_eq_le_two (a := .tree b ⟨0, by omega⟩) fun u hu => ?_
      simpa only [scBaseAdj, hm, ↓reduceDIte] using hu
    · refine ncard_eq_le_two (a := .inV ⟨0, b.pos⟩) fun u hu => ?_
      simp only [scBaseAdj, hm, ↓reduceDIte] at hu
      rcases hu with ⟨l, rfl⟩
      exact congrArg SCBaseV.inV (Fin.ext (by omega))

private theorem scBase_sc_prop {m : ℕ} (U : Finset (Fin (m + m + m * (m - 1))))
    (X Y : Finset (Fin m)) (hUX : U.card < X.card) (hXY : X.card ≤ Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y,
      AvoidingPath ⟨fun u v => scBaseAdj m ((scBaseEquiv m).symm u) ((scBaseEquiv m).symm v)⟩ U
        ⟨x.val, by omega⟩ ⟨m + y.val, by omega⟩ := by
  let e := scBaseEquiv m
  let U' : Finset (SCBaseV m) := U.image e.symm
  have hU'_card : U'.card ≤ U.card := Finset.card_image_le
  have hX_le := card_le_filter_not_mem_add X U' U' SCBaseV.inV
    (fun _ _ h => SCBaseV.inV.inj h) fun _ => id
  obtain ⟨x, hxF⟩ := Finset.card_pos.1 (by omega : 0 < (X.filter fun x => .inV x ∉ U').card)
  obtain ⟨hxX, hxU⟩ := Finset.mem_filter.1 hxF
  let fam : Fin m → Option (Fin (m - 1)) → SCBaseV m
    | b, none => .outV b
    | b, some h => .tree b h
  obtain ⟨y, hyY, hyClean⟩ := exists_clean_of_card_lt Y U' fam
    (fun _ _ o₁ o₂ h => by cases o₁ <;> cases o₂ <;> cases h <;> rfl) (by omega)
  have hyOut : .outV y ∉ U' := hyClean none
  have hyTree : ∀ h, .tree y h ∉ U' := fun h => hyClean (some h)
  have hpath : AvoidingPath ⟨scBaseAdj m⟩ U' (.inV x) (.outV y) := by
    by_cases hm2 : 2 ≤ m
    · exact (fanInAvoiding (G := ⟨scBaseAdj m⟩) hm2 (.tree y) .inV
        (fun _ bit => ⟨bit, rfl⟩) hyTree x hxU).trans
        (.step (hyTree _) (by simp [scBaseAdj, hm2]) (.here hyOut))
    · exact .step hxU (by simp [scBaseAdj, hm2]) (.here hyOut)
  have he_in : e (.inV x) = ⟨x.val, by omega⟩ := scEquivOfRest_inl rfl
  have he_out : e (.outV y) = ⟨m + y.val, by omega⟩ := scEquivOfRest_inr_inl rfl
  exact ⟨x, hxX, y, hyY, he_in ▸ he_out ▸ AvoidingPath.map_equiv e hpath⟩

private noncomputable def scBase (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m < 8) : SCData m :=
  let e := scBaseEquiv m
  let nV := m + m + m * (m - 1)
  have he_in : ∀ i : Fin m, e (.inV i) = ⟨i.val, by omega⟩ := fun _ => scEquivOfRest_inl rfl
  { nV := nV
    hm2 := by dsimp only [nV]; omega
    nV_le := by
      dsimp only [nV]
      have : m - 1 ≤ 7 := by omega
      nlinarith
    adj := fun u v => scBaseAdj m (e.symm u) (e.symm v)
    wf := InvImage.wf e.symm (wf_scBaseAdj m)
    indeg_le := scBase_indeg_le m
    in_src := fun i u hadj => by
      rw [← he_in i, e.symm_apply_apply] at hadj
      exact hadj
    sc_prop := scBase_sc_prop }

private def leftDeg {m r : ℕ} (hL : Fin m → Fin 12 → Fin r) (j : Fin r) : ℕ :=
  Fintype.card {p : Fin m × Fin 12 // hL p.1 p.2 = j}

private theorem sum_leftDeg {m r : ℕ} (hL : Fin m → Fin 12 → Fin r) :
    ∑ j : Fin r, leftDeg hL j = 12 * m := by
  let eqv : ((j : Fin r) × {p : Fin m × Fin 12 // hL p.1 p.2 = j}) ≃ Fin m × Fin 12 :=
    { toFun := fun ⟨_, p, _⟩ => p
      invFun := fun p => ⟨hL p.1 p.2, p, rfl⟩
      left_inv := fun ⟨_, _, hp⟩ => by subst hp; rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr eqv
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  simpa only [leftDeg, mul_comm] using hc

private inductive SCStepV (m r nMid : ℕ) (deg : Fin r → ℕ) : Type
  | inV (i : Fin m)
  | outV (b : Fin m)
  | leftTree (p : (j : Fin r) × Fin (deg j - 1))
  | mid (v : Fin nMid)
  | rightTree (b : Fin m) (h : Fin 11)
  deriving DecidableEq

private noncomputable def scStepEquiv (m r nMid : ℕ) (deg : Fin r → ℕ) :
    SCStepV m r nMid deg ≃
      Fin (m + m + ((∑ j : Fin r, (deg j - 1)) + nMid + m * 11)) :=
  scEquivOfRest (Rest := ((j : Fin r) × Fin (deg j - 1)) ⊕ Fin nMid ⊕ (Fin m × Fin 11))
    (by
      simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
      omega)
    { toFun
        | .inV i => .inl i
        | .outV b => .inr (.inl b)
        | .leftTree p => .inr (.inr (.inl p))
        | .mid v => .inr (.inr (.inr (.inl v)))
        | .rightTree b h => .inr (.inr (.inr (.inr (b, h))))
      invFun
        | .inl i => .inV i
        | .inr (.inl b) => .outV b
        | .inr (.inr (.inl p)) => .leftTree p
        | .inr (.inr (.inr (.inl v))) => .mid v
        | .inr (.inr (.inr (.inr (b, h)))) => .rightTree b h
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | _ | _ | _ | ⟨_, _⟩ <;> rfl }

private noncomputable def scStepLeftSrc {m r : ℕ} (hL : Fin m → Fin 12 → Fin r)
    (j : Fin r) (l : Fin (leftDeg hL j)) : Fin m :=
  ((Fintype.equivFin {p : Fin m × Fin 12 // hL p.1 p.2 = j}).symm l).val.1

private def scStepKind {m r nMid : ℕ} {deg : Fin r → ℕ} : SCStepV m r nMid deg → Fin 5
  | .inV _ => 0
  | .outV _ => 1
  | .leftTree _ => 2
  | .mid _ => 3
  | .rightTree _ _ => 4

private def scFilter {m r nMid : ℕ} {deg : Fin r → ℕ}
    (U' : Finset (SCStepV m r nMid deg)) (k : Fin 5) : Finset (SCStepV m r nMid deg) :=
  U'.filter fun v => scStepKind v = k

private theorem mem_scFilter {m r nMid : ℕ} {deg : Fin r → ℕ}
    {U' : Finset (SCStepV m r nMid deg)} {k : Fin 5} {v : SCStepV m r nMid deg} :
    v ∈ scFilter U' k ↔ v ∈ U' ∧ scStepKind v = k :=
  Finset.mem_filter

private theorem scStep_partition_card {m r nMid : ℕ} {deg : Fin r → ℕ}
    (U' : Finset (SCStepV m r nMid deg)) :
    (scFilter U' 0).card + (scFilter U' 1).card + (scFilter U' 2).card +
      (scFilter U' 3).card + (scFilter U' 4).card = U'.card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := scStepKind) (s := U')
    (t := Finset.univ) fun _ _ => Finset.mem_univ _
  rw [Fin.sum_univ_five] at h
  exact h.symm

section SCStep

variable {m : ℕ} (sub : SCData (3 * m / 4)) (hL hR : Fin m → Fin 12 → Fin (3 * m / 4))

private noncomputable def scStepAdj :
    SCStepV m (3 * m / 4) sub.nV (leftDeg hL) →
      SCStepV m (3 * m / 4) sub.nV (leftDeg hL) → Prop
  | _, .inV _ => False
  | u, .leftTree ⟨j, h⟩ =>
      ∃ bit : Bool, u = fanInTarget (leftDeg hL j)
        (fun h' => .leftTree ⟨j, h'⟩) (fun l => .inV (scStepLeftSrc hL j l)) h bit
  | u, .mid w =>
      (∃ u' : Fin sub.nV, u = .mid u' ∧ sub.adj u' w) ∨
      (∃ hw : w.val < 3 * m / 4,
        let j : Fin (3 * m / 4) := ⟨w.val, hw⟩
        if hd : 2 ≤ leftDeg hL j then u = .leftTree ⟨j, ⟨0, by omega⟩⟩
        else if hd1 : leftDeg hL j = 1 then u = .inV (scStepLeftSrc hL j ⟨0, by omega⟩)
        else False)
  | u, .rightTree b h =>
      ∃ bit : Bool, u = fanInTarget 12 (.rightTree b) (fun t => .mid (sub.outIdx (hR b t))) h bit
  | u, .outV b => u = .inV b ∨ u = .rightTree b ⟨0, by decide⟩

private theorem wf_scStepAdj : WellFounded (scStepAdj sub hL hR) := by
  have hIn : ∀ i, Acc (scStepAdj sub hL hR) (.inV i) := fun _ => ⟨_, fun _ h => False.elim h⟩
  have hLeft : ∀ j h, Acc (scStepAdj sub hL hR) (.leftTree ⟨j, h⟩) := fun j =>
    acc_fanIn (scStepAdj sub hL hR) (leftDeg hL j) (fun h' => .leftTree ⟨j, h'⟩)
      (fun l => .inV (scStepLeftSrc hL j l)) (fun _ _ => id) fun _ => hIn _
  have hMid : ∀ w, Acc (scStepAdj sub hL hR) (.mid w) :=
    acc_of_embed sub.wf SCStepV.mid fun _ w hu =>
      hu.imp_right fun ⟨hw, h⟩ => by
        dsimp only at h
        split_ifs at h with hd hd1
        · exact h ▸ hLeft ⟨w.val, hw⟩ ⟨0, by omega⟩
        · exact h ▸ hIn _
  have hRight : ∀ b h, Acc (scStepAdj sub hL hR) (.rightTree b h) := fun b =>
    acc_fanIn (scStepAdj sub hL hR) 12 (.rightTree b)
      (fun t => .mid (sub.outIdx (hR b t))) (fun _ _ => id) fun _ => hMid _
  refine ⟨fun
    | .inV i => hIn i
    | .leftTree p => hLeft p.1 p.2
    | .mid w => hMid w
    | .rightTree b h => hRight b h
    | .outV b => ⟨_, fun _ hu => hu.elim (fun h => h ▸ hIn b) fun h => h ▸ hRight b ⟨0, by decide⟩⟩⟩

private theorem indeg_scStepAdj_mid (w : Fin sub.nV) :
    {u | scStepAdj sub hL hR u (.mid w)}.ncard ≤ 2 := by
  by_cases hw : w.val < 3 * m / 4
  · let j : Fin (3 * m / 4) := ⟨w.val, hw⟩
    have hpre : ∀ u, scStepAdj sub hL hR u (.mid w) →
        if hd : 2 ≤ leftDeg hL j then u = .leftTree ⟨j, ⟨0, by omega⟩⟩
        else if hd1 : leftDeg hL j = 1 then u = .inV (scStepLeftSrc hL j ⟨0, by omega⟩)
        else False := fun u hu => by
      rcases hu with ⟨u', _, h⟩ | ⟨_, h⟩
      · exact absurd (by convert h using 1) (sub.in_src j u')
      · exact h
    split_ifs at hpre with hd hd1
    · exact ncard_eq_le_two hpre
    · exact ncard_eq_le_two hpre
    · exact ncard_pred_eq_empty_le hpre
  · refine ncard_image_subset_le SCStepV.mid (fun _ _ h => SCStepV.mid.inj h) _
      {u' | sub.adj u' w} ?_ (sub.indeg_le w)
    rintro _ (⟨u', rfl, hu'⟩ | ⟨hw', _⟩)
    · exact ⟨u', hu', rfl⟩
    · exact absurd hw' hw

private theorem indeg_scStepAdj
    (v : Fin (m + m + ((∑ j : Fin (3 * m / 4), (leftDeg hL j - 1)) + sub.nV + m * 11))) :
    let e := scStepEquiv m (3 * m / 4) sub.nV (leftDeg hL)
    {u | scStepAdj sub hL hR (e.symm u) (e.symm v)}.ncard ≤ 2 := by
  intro e
  refine ncard_equiv_preimage_le e (scStepAdj sub hL hR) v ?_
  cases e.symm v with
  | inV _ => exact ncard_pred_eq_empty_le fun _ h => h
  | leftTree p =>
    exact ncard_fanInTarget_le_two (fun h' => .leftTree ⟨p.1, h'⟩)
      (fun l => .inV (scStepLeftSrc hL p.1 l)) p.2 _ fun _ => id
  | mid w => exact indeg_scStepAdj_mid sub hL hR w
  | rightTree b h =>
    exact ncard_fanInTarget_le_two (.rightTree b)
      (fun t => .mid (sub.outIdx (hR b t))) h _ fun _ => id
  | outV b =>
    exact ncard_subset_pair_le (a := .inV b) (b := .rightTree b ⟨0, by decide⟩) fun _ hu => hu

private theorem scStep_leftAvoidingPath
    (U' : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL)))
    {a : Fin m} {tL : Fin 12} {j0 : Fin (3 * m / 4)} (hj0 : hL a tL = j0)
    (ha_notU : .inV a ∉ U')
    (htreeL : ∀ h : Fin (leftDeg hL j0 - 1), .leftTree ⟨j0, h⟩ ∉ U')
    (hmid0 : .mid (sub.inIdx j0) ∉ U') :
    AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV a) (.mid (sub.inIdx j0)) := by
  let l : Fin (leftDeg hL j0) := Fintype.equivFin _ ⟨(a, tL), hj0⟩
  have hl_src : scStepLeftSrc hL j0 l = a := by simp [scStepLeftSrc, l]
  have hdeg_pos : 1 ≤ leftDeg hL j0 := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
  by_cases hd2 : 2 ≤ leftDeg hL j0
  · have hp1 := fanInAvoiding (G := ⟨scStepAdj sub hL hR⟩) hd2
      (fun h => .leftTree ⟨j0, h⟩) (fun k => .inV (scStepLeftSrc hL j0 k))
      (fun _ bit => ⟨bit, rfl⟩) htreeL l (hl_src.symm ▸ ha_notU)
    rw [hl_src] at hp1
    refine hp1.trans (.step (htreeL _) ?_ (.here hmid0))
    exact Or.inr ⟨j0.isLt, by simp only [SCData.inIdx, hd2, ↓reduceDIte]⟩
  · have hd1 : leftDeg hL j0 = 1 := by omega
    have hl0 : l = ⟨0, by omega⟩ := Fin.ext (by omega)
    refine .step ha_notU ?_ (.here hmid0)
    refine Or.inr ⟨j0.isLt, ?_⟩
    simp only [SCData.inIdx, hd1, ↓reduceDIte, show ¬ 2 ≤ 1 by decide]
    exact congrArg SCStepV.inV (hl_src.symm.trans (congrArg (scStepLeftSrc hL j0) hl0))

private theorem scStep_rightAvoidingPath
    (U' : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL)))
    {b : Fin m} {tR : Fin 12} {j1 : Fin (3 * m / 4)} (hj1 : hR b tR = j1)
    (hb_notU : .outV b ∉ U') (htreeR : ∀ h : Fin 11, .rightTree b h ∉ U')
    (hmid1 : .mid (sub.outIdx j1) ∉ U') :
    AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.mid (sub.outIdx j1)) (.outV b) := by
  have hpR : AvoidingPath ⟨scStepAdj sub hL hR⟩ U'
      (.mid (sub.outIdx j1)) (.rightTree b ⟨0, by decide⟩) := by
    simpa only [hj1] using fanInAvoiding (G := ⟨scStepAdj sub hL hR⟩) (by decide : 2 ≤ 12)
      (.rightTree b) (fun t => .mid (sub.outIdx (hR b t))) (fun _ bit => ⟨bit, rfl⟩) htreeR tR
      (by simpa only [hj1] using hmid1)
  exact hpR.trans (.step (htreeR _) (show scStepAdj sub hL hR _ (.outV b) from Or.inr rfl)
    (.here hb_notU))

private theorem scStep_lift_routed
    {U' : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL))}
    {U_mid : Finset (Fin sub.nV)} (hU_mid : ∀ w, .mid w ∈ U' → w ∈ U_mid)
    {a b : Fin m} {tL tR : Fin 12} {j0 j1 : Fin (3 * m / 4)}
    (hj0 : hL a tL = j0) (hj1 : hR b tR = j1)
    (ha : .inV a ∉ U') (hb : .outV b ∉ U')
    (hLclean : ∀ h, .leftTree ⟨j0, h⟩ ∉ scFilter U' 2)
    (hRclean : ∀ h, .rightTree b h ∉ scFilter U' 4)
    (hmid : AvoidingPath ⟨sub.adj⟩ U_mid (sub.inIdx j0) (sub.outIdx j1)) :
    AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV a) (.outV b) := by
  have hmid' : AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.mid (sub.inIdx j0)) (.mid (sub.outIdx j1)) :=
    AvoidingPath.map SCStepV.mid (H := ⟨scStepAdj sub hL hR⟩)
      (fun u _ hab => Or.inl ⟨u, rfl, hab⟩) hU_mid hmid
  exact ((scStep_leftAvoidingPath sub hL hR U' hj0 ha
      (fun h hm => hLclean h (mem_scFilter.2 ⟨hm, rfl⟩)) hmid'.source_notMem).trans
    hmid').trans
    (scStep_rightAvoidingPath sub hL hR U' hj1 hb
      (fun h hm => hRclean h (mem_scFilter.2 ⟨hm, rfl⟩)) hmid'.target_notMem)

private theorem scStep_sc_prop_routed {hL hR : Fin m → Fin 12 → Fin (3 * m / 4)}
    (hhL : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hL x.val t = g x)
    (hhR : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hR x.val t = g x)
    {U' : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL))}
    {X₁ Y₁ : Finset (Fin m)} (hdisj : Disjoint X₁ Y₁)
    (hX₁_clean : ∀ x ∈ X₁, .inV x ∉ U') (hY₁_clean : ∀ y ∈ Y₁, .outV y ∉ U')
    (hs_gt : (scFilter U' 2).card + (scFilter U' 3).card + (scFilter U' 4).card <
      min X₁.card Y₁.card) :
    ∃ x ∈ X₁, ∃ y ∈ Y₁, AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV x) (.outV y) := by
  classical
  let r := 3 * m / 4
  have hsum_XY : X₁.card + Y₁.card ≤ m := by finset_card
  obtain ⟨A, hAX, hAcard⟩ := Finset.exists_subset_card_eq (min_le_left X₁.card Y₁.card)
  obtain ⟨B, hBY, hBcard⟩ := Finset.exists_subset_card_eq (min_le_right X₁.card Y₁.card)
  obtain ⟨gL, hgL_inj, hgL_mem⟩ := hhL A (by omega)
  obtain ⟨gR, hgR_inj, hgR_mem⟩ := hhR B (by omega)
  let A' : Finset (Fin r) := Finset.univ.image gL
  have hA'_card : A'.card = min X₁.card Y₁.card := by
    rw [Finset.card_image_of_injective _ hgL_inj, Finset.card_univ, Fintype.card_coe, hAcard]
  let badL := A'.filter fun j => ∃ h, .leftTree ⟨j, h⟩ ∈ scFilter U' 2
  let badB := (Finset.univ : Finset ↥B).filter fun b => ∃ h, .rightTree b.val h ∈ scFilter U' 4
  have hbadL : badL.card ≤ (scFilter U' 2).card :=
    card_filter_exists_le A' (scFilter U' 2) (fun j h => .leftTree ⟨j, h⟩)
      fun _ _ _ _ h => by
        injection h with hp
        exact congrArg Sigma.fst hp
  have hbadB : badB.card ≤ (scFilter U' 4).card :=
    card_filter_exists_le Finset.univ (scFilter U' 4) (fun (b : ↥B) h => .rightTree b.val h)
      fun _ _ _ _ h => Subtype.ext (by injection h)
  let Agood := A' \ badL
  let B' : Finset (Fin r) := (Finset.univ \ badB).image gR
  have hB'_card : B'.card = (Finset.univ \ badB).card := Finset.card_image_of_injective _ hgR_inj
  let U_mid : Finset (Fin sub.nV) := Finset.univ.filter fun w => .mid w ∈ scFilter U' 3
  have hU_mid_card : U_mid.card ≤ (scFilter U' 3).card :=
    Finset.card_le_card_of_injOn SCStepV.mid (fun _ hw => (Finset.mem_filter.1 hw).2)
      fun _ _ _ _ h => SCStepV.mid.inj h
  have hAg : Agood.card + badL.card = A'.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A')
  have hBg : (Finset.univ \ badB).card + badB.card = B.card := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_coe]
  obtain ⟨A'', hAA'', hA''card⟩ := Finset.exists_subset_card_eq (min_le_left Agood.card B'.card)
  obtain ⟨B'', hBB'', hB''card⟩ := Finset.exists_subset_card_eq (min_le_right Agood.card B'.card)
  obtain ⟨j0, hj0, j1, hj1, hmidPath⟩ := sub.sc_prop U_mid A'' B'' (by omega) (by omega)
  obtain ⟨aSub, _, hj0_eq⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 (hAA'' hj0)).1
  obtain ⟨tL, htL⟩ := hgL_mem aSub
  obtain ⟨bSub, hbGood, hj1_eq⟩ := Finset.mem_image.1 (hBB'' hj1)
  obtain ⟨tR, htR⟩ := hgR_mem bSub
  exact ⟨aSub.val, hAX aSub.property, bSub.val, hBY bSub.property,
    scStep_lift_routed sub hL hR
      (fun _ hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_scFilter.2 ⟨hw, rfl⟩⟩)
      (htL.trans hj0_eq) (htR.trans hj1_eq)
      (hX₁_clean aSub.val (hAX aSub.property)) (hY₁_clean bSub.val (hBY bSub.property))
      (fun h hm => (Finset.mem_sdiff.1 (hAA'' hj0)).2
        (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (hAA'' hj0)).1, h, hm⟩))
      (fun h hm => (Finset.mem_sdiff.1 hbGood).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hm⟩))
      hmidPath⟩

private theorem scStep_sc_prop {hL hR : Fin m → Fin 12 → Fin (3 * m / 4)}
    (hhL : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hL x.val t = g x)
    (hhR : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hR x.val t = g x)
    (U : Finset (Fin (m + m + ((∑ j : Fin (3 * m / 4), (leftDeg hL j - 1)) + sub.nV + m * 11))))
    (X Y : Finset (Fin m)) (hUX : U.card < X.card) (hXY : X.card ≤ Y.card) :
    let e := scStepEquiv m (3 * m / 4) sub.nV (leftDeg hL)
    ∃ x ∈ X, ∃ y ∈ Y,
      AvoidingPath ⟨fun u v => scStepAdj sub hL hR (e.symm u) (e.symm v)⟩ U
        ⟨x.val, by omega⟩ ⟨m + y.val, by omega⟩ := by
  intro e
  let U' := U.image e.symm
  have hU'_card : U'.card ≤ U.card := Finset.card_image_le
  have hU_sum := scStep_partition_card U'
  let X₁ := X.filter fun x => .inV x ∉ U'
  let Y₁ := Y.filter fun y => .outV y ∉ U'
  have hX₁_card : X.card ≤ X₁.card + (scFilter U' 0).card :=
    card_le_filter_not_mem_add X U' (scFilter U' 0) .inV
      (fun _ _ h => SCStepV.inV.inj h) fun _ h => mem_scFilter.2 ⟨h, rfl⟩
  have hY₁_card : Y.card ≤ Y₁.card + (scFilter U' 1).card :=
    card_le_filter_not_mem_add Y U' (scFilter U' 1) .outV
      (fun _ _ h => SCStepV.outV.inj h) fun _ h => mem_scFilter.2 ⟨h, rfl⟩
  have hraw : ∃ x ∈ X, ∃ y ∈ Y, AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV x) (.outV y) := by
    by_cases hhit : ∃ i, i ∈ X₁ ∧ i ∈ Y₁
    · obtain ⟨i, hiX, hiY⟩ := hhit
      exact ⟨i, (Finset.mem_filter.1 hiX).1, i, (Finset.mem_filter.1 hiY).1,
        .step (Finset.mem_filter.1 hiX).2 (show scStepAdj sub hL hR (.inV i) (.outV i) from
          Or.inl rfl) (.here (Finset.mem_filter.1 hiY).2)⟩
    · obtain ⟨x, hx, y, hy, hp⟩ := scStep_sc_prop_routed sub hhL hhR
        (Finset.disjoint_left.2 fun i hx hy => hhit ⟨i, hx, hy⟩)
        (fun _ h => (Finset.mem_filter.1 h).2) (fun _ h => (Finset.mem_filter.1 h).2)
        (by omega)
      exact ⟨x, (Finset.mem_filter.1 hx).1, y, (Finset.mem_filter.1 hy).1, hp⟩
  obtain ⟨x, hxX, y, hyY, hpath⟩ := hraw
  have he_in : e (.inV x) = ⟨x.val, by omega⟩ := scEquivOfRest_inl rfl
  have he_out : e (.outV y) = ⟨m + y.val, by omega⟩ := scEquivOfRest_inr_inl rfl
  exact ⟨x, hxX, y, hyY, he_in ▸ he_out ▸ AvoidingPath.map_equiv e hpath⟩

end SCStep

private noncomputable def scStep {m : ℕ} (hm8 : 8 ≤ m) (sub : SCData (3 * m / 4)) :
    SCData m :=
  let r := 3 * m / 4
  let exL := exists_pinsker_concentrator (by omega : 4 ≤ m)
  let hL := Classical.choose exL
  let exR := exists_pinsker_concentrator (by omega : 4 ≤ m)
  let hR := Classical.choose exR
  let deg : Fin r → ℕ := leftDeg hL
  let e := scStepEquiv m r sub.nV deg
  let nV := m + m + ((∑ j : Fin r, (deg j - 1)) + sub.nV + m * 11)
  have he_in : ∀ i : Fin m, e (.inV i) = ⟨i.val, by omega⟩ := fun _ => scEquivOfRest_inl rfl
  { nV := nV
    hm2 := by
      dsimp only [nV]
      omega
    nV_le := by
      have hsum : ∑ j : Fin r, (deg j - 1) ≤ 12 * m :=
        (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans_eq (sum_leftDeg hL)
      have hsub := sub.nV_le
      dsimp only [nV, r] at *
      omega
    adj := fun u v => scStepAdj sub hL hR (e.symm u) (e.symm v)
    wf := InvImage.wf e.symm (wf_scStepAdj sub hL hR)
    indeg_le := indeg_scStepAdj sub hL hR
    in_src := fun i u hadj => by
      rw [← he_in i, e.symm_apply_apply] at hadj
      exact hadj
    sc_prop := scStep_sc_prop sub (Classical.choose_spec exL) (Classical.choose_spec exR) }

/-- Valiant recursive in-degree-`≤ 2` superconcentrator on `m ≥ 1` inputs and `m` outputs with at
most `108 * m` vertices. -/
noncomputable def valiantSCData (m : ℕ) (hm : 1 ≤ m) : SCData m :=
  if hm8 : m < 8 then scBase m hm hm8
  else scStep (by omega) (valiantSCData (3 * m / 4) (by omega))
termination_by m

/-! ### 3. Scaled bipartite expanders for the Paul–Tarjan–Celoni recursion -/

private lemma exists_scaled_bipartite_expander {L0 R0 deg s0 t0 p L R s t : ℕ}
    (hp : 1 ≤ p) (ht0 : 1 ≤ t0) (htR : 2 * t0 ≤ R0)
    (hL : L0 * p = L) (hR : R0 * p = R) (hs : s0 * p = s) (ht : t0 * p = t)
    (hbase : (3 * L0) ^ s0 * (3 * R0) ^ t0 * t0 ^ (deg * s0) <
      s0 ^ s0 * t0 ^ t0 * R0 ^ (deg * s0)) :
    ∃ f : Fin L → Fin deg → Fin R,
      ∀ S : Finset (Fin L), s ≤ S.card →
        t ≤ (S.biUnion fun x => Finset.univ.image (f x)).card := by
  subst hL hR hs ht
  set s := s0 * p
  set t := t0 * p
  have ht_pos : 0 < t := Nat.mul_pos ht0 hp
  have h2t_le : 2 * t ≤ R0 * p := by simpa only [t, mul_assoc] using Nat.mul_le_mul_right p htR
  have h1 := Nat.choose_mul_pow_le_three_mul_pow (L0 * p) s
  have h2 : (R0 * p).choose (t - 1) ≤ (R0 * p).choose t := by
    simpa only [Nat.sub_add_cancel ht_pos] using
      Nat.choose_le_succ_of_lt_half_left (n := R0 * p) (r := t - 1) (by omega)
  have h3 := Nat.choose_mul_pow_le_three_mul_pow (R0 * p) t
  have hLHS : Nat.choose (L0 * p) s * Nat.choose (R0 * p) (t - 1) * (t - 1) ^ (deg * s) *
      (s ^ s * t ^ t) ≤
      ((3 * L0) ^ s0 * (3 * R0) ^ t0 * t0 ^ (deg * s0)) ^ p *
        (p ^ s * p ^ t * p ^ (deg * s)) := by
    calc Nat.choose (L0 * p) s * Nat.choose (R0 * p) (t - 1) * (t - 1) ^ (deg * s) *
          (s ^ s * t ^ t)
        = (Nat.choose (L0 * p) s * s ^ s) *
            (Nat.choose (R0 * p) (t - 1) * t ^ t) * (t - 1) ^ (deg * s) := by ring
      _ ≤ (Nat.choose (L0 * p) s * s ^ s) * (Nat.choose (R0 * p) t * t ^ t) * t ^ (deg * s) := by
          gcongr
          exact Nat.sub_le t 1
      _ ≤ (3 * (L0 * p)) ^ s * (3 * (R0 * p)) ^ t * t ^ (deg * s) := by gcongr
      _ = ((3 * L0) ^ s0 * (3 * R0) ^ t0 * t0 ^ (deg * s0)) ^ p *
            (p ^ s * p ^ t * p ^ (deg * s)) := by
          simp only [s, t]
          rw [show 3 * (L0 * p) = (3 * L0) * p by ring,
              show 3 * (R0 * p) = (3 * R0) * p by ring]
          simp only [mul_pow, ← pow_mul]
          ring
  have hRHS : (s0 ^ s0 * t0 ^ t0 * R0 ^ (deg * s0)) ^ p * (p ^ s * p ^ t * p ^ (deg * s)) =
      (R0 * p) ^ (deg * s) * (s ^ s * t ^ t) := by
    simp only [s, t, mul_pow, ← pow_mul]
    ring
  have hineq : Nat.choose (L0 * p) s * Nat.choose (R0 * p) (t - 1) * (t - 1) ^ (deg * s) <
      (R0 * p) ^ (deg * s) :=
    Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hLHS (hRHS ▸ Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left hbase (by omega)) (by positivity)))
  obtain ⟨f, hf⟩ := Cslib.Bipartite.exists_bipartite_expander (L0 * p) (R0 * p) deg s (t - 1)
    (by omega) hineq
  exact ⟨f, fun S hS => Nat.le_of_lt_succ (by
    have := hf S hS
    omega)⟩

/-- Existence of a degree-`16` bipartite `(256 · 2^d, 2 · (256 · 2^d))`-expander expanding every
subset of size `≥ 20 · 2^d` to at least `96 · 2^d` neighbours. -/
theorem exists_in_expander (d : ℕ) :
    ∃ f : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)),
      ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
        96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (f x)).card :=
  exists_scaled_bipartite_expander (L0 := 64) (R0 := 128) (deg := 16) (s0 := 5) (t0 := 24)
    (p := 4 * 2 ^ d) (Nat.mul_pos (by decide) (Nat.two_pow_pos d)) (by decide) (by decide)
    (by ring) (by ring) (by ring) (by ring) (by decide)

/-- Existence of a degree-`8` bipartite `(2 · (256 · 2^d), 256 · 2^d)`-expander expanding every
subset of size `≥ 8 · 2^d` to at least `26 · 2^d` neighbours. -/
theorem exists_out_expander (d : ℕ) :
    ∃ f : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d),
      ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
        26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (f x)).card :=
  exists_scaled_bipartite_expander (L0 := 256) (R0 := 128) (deg := 8) (s0 := 4) (t0 := 13)
    (p := 2 * 2 ^ d) (Nat.mul_pos (by decide) (Nat.two_pow_pos d)) (by decide) (by decide)
    (by ring) (by ring) (by ring) (by ring) (by decide)

end Cslib.Pebbling.PaulTarjanCeloni
