/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.IPC
public import CslibFrontier.Init

import CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.Internal
import Mathlib.Data.Finset.Powerset

/-!
# Intuitionistic Kripke Models, Bounded FMP, Decidability, Countermodels, and Disjunction Property

Formalizes S. A. Kripke's (1963/1965) finite-poset Kripke semantics (`FinPosetKripke`,
`ipcKripkeForces`), monotonicity, soundness, explicit bounded `< 2 ^ |ipcSubforms|` finite-model
completeness (`ipc_kripke_fmp_completeness_iff`), computable decidability (`ipcDecideBool`,
`instDecidableIPCProvableNil`), countermodel unprovability of classical principles and M. Dummett's
(1959) linearity law, linear-frame Dummett validity, root-gluing (`gluePosetKripkeRoot`), and
K. Gödel (1932) and G. Gentzen's (1935) disjunction property (`ipc_disjunction_property_iff`).
-/

public section

assert_not_exists Real
assert_not_exists Complex
assert_not_exists TopologicalSpace

namespace Cslib.Logic.IntuitionisticHeytingAndKripke

open Cslib.Logic.PL
open Cslib.Logic.IntuitionisticHeytingAndKripke.Internal

/-! ### Finite poset Kripke models, monotonicity, and soundness -/

/-- Computable finite partially-ordered Kripke model for intuitionistic propositional logic on
`Fin m`. -/
structure FinPosetKripke (m : ℕ) where
  /-- Reflexive, transitive, antisymmetric accessibility relation on `Fin m`. -/
  leRel : Fin m → Fin m → Bool
  /-- Monotone Boolean valuation of atomic propositions. -/
  val : Fin m → ℕ → Bool
  /-- Reflexivity of `leRel`. -/
  refl : ∀ w : Fin m, leRel w w = true
  /-- Transitivity of `leRel`. -/
  trans : ∀ u v w : Fin m, leRel u v = true → leRel v w = true → leRel u w = true
  /-- Antisymmetry of `leRel`. -/
  antisymm : ∀ u v : Fin m, leRel u v = true → leRel v u = true → u = v
  /-- Heredity (monotonicity) of `val` along `leRel`. -/
  monotone_val : ∀ (u v : Fin m) (p : ℕ), leRel u v = true → val u p = true → val v p = true

/-- Computable intuitionistic Kripke forcing relation `M, w ⊨_IPC φ`. -/
@[expose] def ipcKripkeForces {m : ℕ} (M : FinPosetKripke m) (w : Fin m) : Proposition ℕ → Bool
  | .atom p => M.val w p
  | .falsum => false
  | .and φ ψ => ipcKripkeForces M w φ && ipcKripkeForces M w ψ
  | .or φ ψ => ipcKripkeForces M w φ || ipcKripkeForces M w ψ
  | .imp φ ψ =>
      decide (∀ v : Fin m, M.leRel w v = true →
        ipcKripkeForces M v φ = true → ipcKripkeForces M v ψ = true)

/-- Heredity (monotonicity) of `ipcKripkeForces` along the poset order of `FinPosetKripke m`. -/
theorem ipcKripkeForces_monotone {m : ℕ} (M : FinPosetKripke m) {u v : Fin m}
    (φ : Proposition ℕ) (huv : M.leRel u v = true) (hu : ipcKripkeForces M u φ = true) :
    ipcKripkeForces M v φ = true := by
  induction φ generalizing u v with
  | atom p => exact M.monotone_val u v p huv hu
  | falsum => cases hu
  | and _ _ iha ihb =>
    simp only [ipcKripkeForces, Bool.and_eq_true] at hu ⊢
    exact ⟨iha huv hu.left, ihb huv hu.right⟩
  | or _ _ iha ihb =>
    simp only [ipcKripkeForces, Bool.or_eq_true] at hu ⊢
    exact hu.elim (fun ha => Or.inl (iha huv ha)) (fun hb => Or.inr (ihb huv hb))
  | imp _ _ _ _ =>
    rw [ipcKripkeForces, decide_eq_true_eq] at hu ⊢
    exact fun w hvw hwa => hu w (M.trans u v w huv hvw) hwa

/-- Soundness of `IPCProvable` under `ipcKripkeForces` on every `FinPosetKripke m`. -/
theorem ipcKripkeForces_sound {m : ℕ} (M : FinPosetKripke m) (u : Fin m)
    {Γ : List (Proposition ℕ)} {φ : Proposition ℕ} (hprov : IPCProvable Γ φ)
    (hΓ : ∀ ψ ∈ Γ, ipcKripkeForces M u ψ = true) :
    ipcKripkeForces M u φ = true := by
  obtain ⟨hk, hs, hal, har, hai, hol, hor, hoe, hefq⟩ :=
    kripke_forces_ipc_axioms M.leRel M.refl M.trans (ipcKripkeForces M)
      (fun _ _ _ => ipcKripkeForces_monotone M _) (fun _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => decide_eq_true_iff)
  induction hprov with
  | ax hm => exact hΓ _ hm
  | mp _ _ ih₁ ih₂ =>
    rw [ipcKripkeForces, decide_eq_true_eq] at ih₁
    exact ih₁ u (M.refl u) ih₂
  | axK a b => exact hk u a b
  | axS a b c => exact hs u a b c
  | andElimL a b => exact hal u a b
  | andElimR a b => exact har u a b
  | andIntro a b => exact hai u a b
  | orIntroL a b => exact hol u a b
  | orIntroR a b => exact hor u a b
  | orElim a b c => exact hoe u a b c
  | exFalso a => exact hefq u a

/-! ### Bounded `< 2 ^ |ipcSubforms|` Kripke finite-model completeness -/

private def IsSPrime (S Δ : Finset (Proposition ℕ)) : Prop :=
  Δ ⊆ S ∧
    ¬ IPCProvable Δ.toList .falsum ∧
    (∀ ψ ∈ S, IPCProvable Δ.toList ψ → ψ ∈ Δ) ∧
    (∀ α β : Proposition ℕ, .or α β ∈ Δ → α ∈ Δ ∨ β ∈ Δ)

private theorem ipc_weaken_insert {Δ : Finset (Proposition ℕ)} {θ χ : Proposition ℕ}
    (hp : IPCProvable (insert θ Δ).toList χ) : IPCProvable (θ :: Δ.toList) χ := by
  refine ipc_weaken (fun η hη => ?_) hp
  rcases Finset.mem_insert.mp (Finset.mem_toList.mp hη) with rfl | hmem
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem θ (Finset.mem_toList.mpr hmem)

private theorem exists_sPrime_avoiding {φ : Proposition ℕ} {Δ₀ : Finset (Proposition ℕ)}
    {χ : Proposition ℕ} (hΔ₀S : Δ₀ ⊆ ipcSubforms φ) (hnot : ¬ IPCProvable Δ₀.toList χ) :
    ∃ Δ : Finset (Proposition ℕ), IsSPrime (ipcSubforms φ) Δ ∧ Δ₀ ⊆ Δ ∧
      ¬ IPCProvable Δ.toList χ := by
  classical
  obtain ⟨Δ, hΔS, hΔ₀Δ, hΔnot, hΔmax⟩ := exists_maximal_subset
    (P := fun T => ¬ IPCProvable T.toList χ) hΔ₀S hnot
  have hmax : ∀ θ ∈ ipcSubforms φ, θ ∉ Δ → IPCProvable (θ :: Δ.toList) χ := fun θ hθS hθΔ =>
    ipc_weaken_insert (by_contra fun h => hΔmax θ hθS hθΔ h)
  refine ⟨Δ, ⟨hΔS, ?_, ?_, ?_⟩, hΔ₀Δ, hΔnot⟩
  · exact fun hbot => hΔnot (.mp (.exFalso χ) hbot)
  · intro ψ hψS hprov
    by_contra hψΔ
    exact hΔnot (.mp ((ipc_deduction_iff _ ψ χ).mp (hmax ψ hψS hψΔ)) hprov)
  · intro α β hor
    rcases mem_ipcSubforms_of_or (hΔS hor) with ⟨hαS, hβS⟩
    by_contra hnor
    push Not at hnor
    have h1 := (ipc_deduction_iff _ α χ).mp (hmax α hαS hnor.left)
    have h2 := (ipc_deduction_iff _ β χ).mp (hmax β hβS hnor.right)
    exact hΔnot (.mp (.mp (.mp (.orElim α β χ) h1) h2) (.ax (Finset.mem_toList.mpr hor)))

/-- S. A. Kripke's soundness, completeness, and explicit bounded `< 2 ^ |ipcSubforms|`
finite-poset-model property (1965, `iff`, exact locator not verified offline). -/
theorem ipc_kripke_fmp_completeness_iff (φ : Proposition ℕ) :
    IPCProvable [] φ ↔
      ∀ (m : ℕ), 1 ≤ m → m < 2 ^ (ipcSubforms φ).card →
        ∀ (M : FinPosetKripke m) (w : Fin m), ipcKripkeForces M w φ = true := by
  refine ⟨fun h _ _ _ M w => ipcKripkeForces_sound M w h fun _ hm => (List.not_mem_nil hm).elim,
    fun hsem => ?_⟩
  by_contra hnot
  classical
  have hne : ∀ {x y : Proposition ℕ}, sizeOf x < sizeOf y → x ≠ y := fun h e =>
    Nat.lt_irrefl _ (e ▸ h)
  have hT : ∃ T ⊆ ipcSubforms φ, ¬ IsSPrime (ipcSubforms φ) T := by
    cases φ with
    | atom p =>
      let M₁ : FinPosetKripke 1 :=
        ⟨fun _ _ => true, fun _ _ => false, fun _ => rfl, fun _ _ _ _ _ => rfl,
          fun u v _ _ => Subsingleton.elim u v, fun _ _ _ _ h => h⟩
      exact Bool.noConfusion (hsem 1 le_rfl (by simp [ipcSubforms]) M₁ 0)
    | falsum =>
      exact ⟨{.falsum}, Finset.singleton_subset_iff.mpr (mem_ipcSubforms_self _),
        fun h => h.2.1 (.ax (by simp))⟩
    | and a b =>
      refine ⟨{.and a b}, Finset.singleton_subset_iff.mpr (mem_ipcSubforms_self _), fun h => ?_⟩
      exact hne (by grind [Proposition.and.sizeOf_spec]) <| Finset.mem_singleton.mp <|
        h.2.2.1 a (mem_ipcSubforms_of_and (mem_ipcSubforms_self _)).1
          (.mp (.andElimL a b) (.ax (by simp)))
    | or a b =>
      refine ⟨{.or a b}, Finset.singleton_subset_iff.mpr (mem_ipcSubforms_self _), fun h => ?_⟩
      rcases h.2.2.2 a b (Finset.mem_singleton_self _) with h' | h' <;>
        exact hne (by grind [Proposition.or.sizeOf_spec]) (Finset.mem_singleton.mp h')
    | imp a b =>
      by_cases hab : a = b
      · exact (hnot (hab ▸ (ipc_deduction_iff [] a a).mp (.ax List.mem_cons_self))).elim
      · have ⟨haS, hbS⟩ := mem_ipcSubforms_of_imp (mem_ipcSubforms_self (.imp a b))
        refine ⟨{a, .imp a b},
          Finset.insert_subset haS (Finset.singleton_subset_iff.mpr (mem_ipcSubforms_self _)),
          fun h => ?_⟩
        rcases Finset.mem_insert.mp
          (h.2.2.1 b hbS (.mp (φ := a) (.ax (by simp)) (.ax (by simp)))) with hba | hbe
        · exact hab hba.symm
        · exact hne (by grind [Proposition.imp.sizeOf_spec]) (Finset.mem_singleton.mp hbe)
  obtain ⟨T, hTS, hTnot⟩ := hT
  let S := ipcSubforms φ
  let W : Finset (Finset (Proposition ℕ)) := S.powerset.filter (IsSPrime S)
  obtain ⟨Δ₀, hΔ₀prime, _, hΔ₀not⟩ :=
    exists_sPrime_avoiding (Finset.empty_subset S) (by simpa only [Finset.toList_empty] using hnot)
  have hΔ₀W : Δ₀ ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΔ₀prime.1, hΔ₀prime⟩
  have hm_lt : W.card < 2 ^ S.card :=
    (Finset.card_lt_card <| (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨T, Finset.mem_powerset.mpr hTS, fun h => hTnot (Finset.mem_filter.mp h).2⟩).trans_eq
      (Finset.card_powerset S)
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe W)
  let M : FinPosetKripke W.card :=
    ⟨fun i j => decide ((e.symm i).val ⊆ (e.symm j).val),
     fun i p => decide (.atom p ∈ (e.symm i).val),
     fun _ => decide_eq_true (Finset.Subset.refl _),
     fun _ _ _ hij hjk => decide_eq_true ((of_decide_eq_true hij).trans (of_decide_eq_true hjk)),
     fun _ _ hij hji => e.symm.injective <| Subtype.ext <|
       Finset.Subset.antisymm (of_decide_eq_true hij) (of_decide_eq_true hji),
     fun _ _ _ hij hi => decide_eq_true ((of_decide_eq_true hij) (of_decide_eq_true hi))⟩
  have hprime : ∀ i, IsSPrime S (e.symm i).val :=
    fun i => (Finset.mem_filter.mp (e.symm i).property).2
  have hax : ∀ {i θ}, θ ∈ (e.symm i).val → IPCProvable (e.symm i).val.toList θ :=
    fun h => .ax (Finset.mem_toList.mpr h)
  have htruth : ∀ ψ ∈ S, ∀ i, ipcKripkeForces M i ψ = true ↔ ψ ∈ (e.symm i).val := by
    intro ψ
    induction ψ with
    | atom _ => exact fun _ i => by simp only [M, ipcKripkeForces, decide_eq_true_eq]
    | falsum => exact fun _ i => ⟨Bool.noConfusion, fun h => ((hprime i).2.1 (hax h)).elim⟩
    | and a b iha ihb =>
      intro hab i
      rcases mem_ipcSubforms_of_and hab with ⟨haS, hbS⟩
      simp only [ipcKripkeForces, Bool.and_eq_true, iha haS i, ihb hbS i]
      exact ⟨fun ⟨ha, hb⟩ => (hprime i).2.2.1 _ hab (.mp (.mp (.andIntro a b) (hax ha)) (hax hb)),
        fun h => ⟨(hprime i).2.2.1 a haS (.mp (.andElimL a b) (hax h)),
          (hprime i).2.2.1 b hbS (.mp (.andElimR a b) (hax h))⟩⟩
    | or a b iha ihb =>
      intro hab i
      rcases mem_ipcSubforms_of_or hab with ⟨haS, hbS⟩
      simp only [ipcKripkeForces, Bool.or_eq_true, iha haS i, ihb hbS i]
      exact ⟨fun h => h.elim (fun ha => (hprime i).2.2.1 _ hab (.mp (.orIntroL a b) (hax ha)))
          (fun hb => (hprime i).2.2.1 _ hab (.mp (.orIntroR a b) (hax hb))), (hprime i).2.2.2 a b⟩
    | imp a b iha ihb =>
      intro hab i
      rcases mem_ipcSubforms_of_imp hab with ⟨haS, hbS⟩
      rcases hprime i with ⟨hsubS, _, hded, _⟩
      rw [ipcKripkeForces, decide_eq_true_eq]
      refine ⟨fun hfor => ?_, fun hmem j hle hja => (ihb hbS j).mpr <| (hprime j).2.2.1 b hbS
        (.mp (hax ((of_decide_eq_true hle) hmem)) (hax ((iha haS j).mp hja)))⟩
      by_contra hnotmem
      have hnotb : ¬ IPCProvable (insert a (e.symm i).val).toList b := fun hp =>
        hnotmem (hded (.imp a b) hab ((ipc_deduction_iff _ a b).mp (ipc_weaken_insert hp)))
      obtain ⟨Δ', hΔ'prime, hsub', hΔ'notb⟩ :=
        exists_sPrime_avoiding (Finset.insert_subset haS hsubS) hnotb
      let j := e ⟨Δ', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΔ'prime.1, hΔ'prime⟩⟩
      have hj : (e.symm j).val = Δ' := congrArg Subtype.val (e.symm_apply_apply _)
      exact hΔ'notb (.ax (Finset.mem_toList.mpr <| hj ▸ (ihb hbS j).mp <|
        hfor j (decide_eq_true (hj ▸ (Finset.subset_insert a _).trans hsub'))
          ((iha haS j).mpr (hj ▸ hsub' (Finset.mem_insert_self a _)))))
  let i₀ := e ⟨Δ₀, hΔ₀W⟩
  have hi₀ : (e.symm i₀).val = Δ₀ := congrArg Subtype.val (e.symm_apply_apply _)
  exact hΔ₀not (.ax (Finset.mem_toList.mpr <| hi₀ ▸ (htruth φ (mem_ipcSubforms_self φ) i₀).mp
    (hsem W.card (Finset.one_le_card.mpr ⟨Δ₀, hΔ₀W⟩) hm_lt M i₀)))

/-! ### Computable decidability (`ipcDecideBool`, `instDecidableIPCProvableNil`) -/

/-- Computable duplicate-free list of propositional variable indices occurring in a
`Proposition ℕ` (used by `ipcDecideBool` for compressed valuation bitmasks). -/
@[expose] def ipcVarList : Proposition ℕ → List ℕ
  | .atom p => [p]
  | .falsum => []
  | .and φ ψ => (ipcVarList φ).foldr
      (fun x acc => if acc.contains x then acc else x :: acc) (ipcVarList ψ)
  | .or φ ψ => (ipcVarList φ).foldr
      (fun x acc => if acc.contains x then acc else x :: acc) (ipcVarList ψ)
  | .imp φ ψ => (ipcVarList φ).foldr
      (fun x acc => if acc.contains x then acc else x :: acc) (ipcVarList ψ)

private theorem mem_ipcVarList_iff (φ : Proposition ℕ) (p : ℕ) :
    p ∈ ipcVarList φ ↔ p ∈ ipcVars φ := by
  induction φ with
  | atom _ => simp only [ipcVarList, ipcVars, List.mem_singleton, Finset.mem_singleton]
  | falsum => simp only [ipcVarList, ipcVars, List.not_mem_nil, Finset.notMem_empty]
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp only [ipcVarList, ipcVars, mem_foldr_insertUnique, Finset.mem_union, iha, ihb]

/-- Computable Boolean decision function for `IPCProvable [] φ` via exhaustive finite-poset Kripke
model checking over `< 2 ^ (ipcSubforms φ).card` worlds, with valuations compressed to
`Fin (ipcVarList φ).length` (`= (ipcVars φ).card` distinct variables).

Note on complexity: this is a brute-force finite-model-property decision procedure enumerating up to
`2 ^ (n² + n · |ipcVars φ|)` bitmasks per world count `n < 2 ^ |ipcSubforms φ|` (worst-case
`O(2 ^ (4 ^ |ipcSubforms φ|))`), intended for decidability proofs and tiny formulas rather than
kernel evaluation on large formulas. -/
@[expose] def ipcDecideBool (φ : Proposition ℕ) : Bool :=
  let vars := ipcVarList φ
  let k := vars.length
  decide (∀ m : Fin (2 ^ (ipcSubforms φ).card - 1),
    let n := m.val + 1
    ∀ relMask : Fin (2 ^ (n * n)),
      let leRel : Fin n → Fin n → Bool := fun u v => relMask.val.testBit (u.val * n + v.val)
      ∀ (hrefl : ∀ w : Fin n, leRel w w = true)
        (htrans : ∀ u v w : Fin n, leRel u v = true → leRel v w = true → leRel u w = true)
        (hanti : ∀ u v : Fin n, leRel u v = true → leRel v u = true → u = v),
      ∀ valMask : Fin (2 ^ (n * k)),
        ∀ (hmonoFin : ∀ (u v : Fin n) (j : Fin k),
          leRel u v = true →
          valMask.val.testBit (u.val * k + j.val) = true →
          valMask.val.testBit (v.val * k + j.val) = true),
        let val : Fin n → ℕ → Bool := fun u p =>
          match vars.findIdx? (· == p) with
          | some j => valMask.val.testBit (u.val * k + j)
          | none => false
        let hmono : ∀ (u v : Fin n) (p : ℕ), leRel u v = true → val u p = true → val v p = true :=
          fun u v p huv hup => by
            dsimp only [val] at hup ⊢
            cases hidx : vars.findIdx? (· == p) with
            | none =>
              rw [hidx] at hup
              cases hup
            | some j =>
              rw [hidx] at hup
              exact hmonoFin u v ⟨j, (List.findIdx?_eq_some_iff_getElem.mp hidx).1⟩ huv hup
        ∀ w : Fin n,
          ipcKripkeForces ⟨leRel, val, hrefl, htrans, hanti, hmono⟩ w φ = true)

private theorem ipcKripkeForces_congr_val {m : ℕ} (M₁ M₂ : FinPosetKripke m)
    (hrel : M₁.leRel = M₂.leRel) (φ : Proposition ℕ)
    (hval : ∀ (u : Fin m) (p : ℕ), p ∈ ipcVars φ → M₁.val u p = M₂.val u p)
    (w : Fin m) : ipcKripkeForces M₁ w φ = ipcKripkeForces M₂ w φ := by
  induction φ generalizing w with
  | atom p => exact hval w p (Finset.mem_singleton_self p)
  | falsum => rfl
  | and _ _ iha ihb | or _ _ iha ihb =>
    simp only [ipcKripkeForces]
    rw [iha (fun u p hp => hval u p (Finset.mem_union_left _ hp)) w,
      ihb (fun u p hp => hval u p (Finset.mem_union_right _ hp)) w]
  | imp _ _ iha ihb =>
    rw [ipcKripkeForces, ipcKripkeForces, decide_eq_decide]
    refine forall_congr' fun v => ?_
    rw [hrel, iha (fun u p hp => hval u p (Finset.mem_union_left _ hp)) v,
      ihb (fun u p hp => hval u p (Finset.mem_union_right _ hp)) v]

/-- Exact soundness and completeness of the computable decision procedure `ipcDecideBool`. -/
theorem ipcDecideBool_eq_true_iff (φ : Proposition ℕ) :
    ipcDecideBool φ = true ↔ IPCProvable [] φ := by
  rw [ipc_kripke_fmp_completeness_iff φ, ipcDecideBool, decide_eq_true_eq]
  let vars := ipcVarList φ
  let k := vars.length
  constructor
  · intro h m hm1 hm2 M w
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    let m' : Fin (2 ^ (ipcSubforms φ).card - 1) := ⟨r, by omega⟩
    obtain ⟨relMask, valMask, hrelFun, hrefl, htrans, hvalBit, hvalEq⟩ :=
      exists_preorder_masks M.leRel M.val vars M.refl M.trans
    have hanti : ∀ x y : Fin (r + 1),
        relMask.val.testBit (x.val * (r + 1) + y.val) = true →
        relMask.val.testBit (y.val * (r + 1) + x.val) = true → x = y := fun x y hxy hyx =>
      M.antisymm x y (by rwa [← hrelFun]) (by rwa [← hrelFun])
    have hmonoFin : ∀ (x y : Fin (r + 1)) (j : Fin k),
        relMask.val.testBit (x.val * (r + 1) + y.val) = true →
        valMask.val.testBit (x.val * k + j.val) = true →
        valMask.val.testBit (y.val * k + j.val) = true := fun x y j hxy hx => by
      rw [hvalBit x j] at hx
      rw [hvalBit y j]
      exact M.monotone_val x y (vars.getD j.val 0) (by rwa [← hrelFun]) hx
    rw [← h m' relMask hrefl htrans hanti valMask hmonoFin w]
    exact (ipcKripkeForces_congr_val _ M hrelFun φ
      (fun u p hp => hvalEq u p ((mem_ipcVarList_iff φ p).mpr hp)) w).symm
  · intro h m
    dsimp only
    intro relMask hrefl htrans hanti valMask hmonoFin w
    have hpow : 1 ≤ 2 ^ (ipcSubforms φ).card := Nat.one_le_two_pow
    exact h (m.val + 1) (Nat.succ_pos m.val) (by omega) _ w

/-- Computable `Decidable` instance for intuitionistic theoremhood `IPCProvable [] φ` backed by
`ipcDecideBool` (worst-case doubly exponential in `|ipcSubforms φ|`; intended for decidability
proofs and tiny formulas). -/
instance instDecidableIPCProvableNil (φ : Proposition ℕ) : Decidable (IPCProvable [] φ) :=
  decidable_of_iff (ipcDecideBool φ = true) (ipcDecideBool_eq_true_iff φ)

/-! ### Classical/Dummett countermodels and linear-frame Dummett validity -/

private def twoWorldChain0 : FinPosetKripke 2 where
  leRel := fun u v => decide (u.val ≤ v.val)
  val := fun u r => decide (u.val = 1 ∧ r = 0)
  refl := by decide
  trans := by decide
  antisymm := by decide
  monotone_val := fun u v r huv hu => by
    have hle := of_decide_eq_true huv
    rcases of_decide_eq_true hu with ⟨hu1, hr0⟩
    exact decide_eq_true ⟨by omega, hr0⟩

private def threeWorldFork01 : FinPosetKripke 3 where
  leRel := fun u v => decide (u.val = 0 ∨ u = v)
  val := fun u r => decide ((u.val = 1 ∧ r = 0) ∨ (u.val = 2 ∧ r = 1))
  refl := by decide
  trans := by decide
  antisymm := by decide
  monotone_val := fun _ _ _ huv hu => by
    rcases of_decide_eq_true huv with hu0 | rfl
    · rcases of_decide_eq_true hu with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
    · exact hu

private def propMap (f : ℕ → ℕ) : Proposition ℕ → Proposition ℕ
  | .atom p => .atom (f p)
  | .falsum => .falsum
  | .and φ ψ => .and (propMap f φ) (propMap f ψ)
  | .or φ ψ => .or (propMap f φ) (propMap f ψ)
  | .imp φ ψ => .imp (propMap f φ) (propMap f ψ)

private def pullbackPosetKripke {m : ℕ} (M : FinPosetKripke m) (f : ℕ → ℕ) :
    FinPosetKripke m where
  leRel := M.leRel
  val := fun u r => M.val u (f r)
  refl := M.refl
  trans := M.trans
  antisymm := M.antisymm
  monotone_val := fun u v r huv h => M.monotone_val u v (f r) huv h

private theorem ipcKripkeForces_pullback {m : ℕ} (M : FinPosetKripke m) (f : ℕ → ℕ)
    (w : Fin m) (φ : Proposition ℕ) :
    ipcKripkeForces (pullbackPosetKripke M f) w φ = ipcKripkeForces M w (propMap f φ) := by
  induction φ generalizing w with
  | atom _ | falsum => rfl
  | and _ _ iha ihb | or _ _ iha ihb => simp only [ipcKripkeForces, propMap, iha w, ihb w]
  | imp _ _ iha ihb =>
    rw [propMap, ipcKripkeForces, ipcKripkeForces, decide_eq_decide]
    refine forall_congr' fun v => ?_
    rw [iha v, ihb v]
    rfl

private theorem ipc_not_provable_of_pullback {m : ℕ} (M : FinPosetKripke m) (f : ℕ → ℕ)
    (w : Fin m) {φ : Proposition ℕ} (h : ipcKripkeForces M w (propMap f φ) = false) :
    ¬ IPCProvable [] φ := fun hp => by
  have hs := ipcKripkeForces_sound (pullbackPosetKripke M f) w hp fun _ hm =>
    (List.not_mem_nil hm).elim
  rw [ipcKripkeForces_pullback, h] at hs
  cases hs

/-- Unprovability of the law of excluded middle `p ∨ ¬p` in `IPC`. -/
theorem ipc_not_provable_lem (p : ℕ) :
    ¬ IPCProvable [] (Proposition.or (.atom p) (Proposition.atom p).neg) :=
  ipc_not_provable_of_pullback twoWorldChain0 (fun r => if r = p then 0 else 1) 0 (by
    simp only [propMap, ↓reduceIte]
    decide)

/-- Unprovability of double-negation elimination `¬¬p → p` in `IPC`. -/
theorem ipc_not_provable_dne (p : ℕ) :
    ¬ IPCProvable [] (Proposition.imp (ipcDneg (.atom p)) (.atom p)) :=
  ipc_not_provable_of_pullback twoWorldChain0 (fun r => if r = p then 0 else 1) 0 (by
    simp only [ipcDneg, Proposition.neg, propMap, ↓reduceIte]
    decide)

/-- Unprovability of Peirce's law `((p → q) → p) → p` in `IPC` for distinct atoms `p ≠ q`. -/
theorem ipc_not_provable_peirce {p q : ℕ} (hpq : p ≠ q) :
    ¬ IPCProvable [] (Proposition.imp
      (.imp (.imp (.atom p) (.atom q)) (.atom p)) (.atom p)) :=
  ipc_not_provable_of_pullback twoWorldChain0 (fun r => if r = p then 0 else 1) 0 (by
    simp only [propMap, ↓reduceIte, hpq.symm]
    decide)

/-- Unprovability of M. Dummett's (1959, exact locator not verified offline) linearity law
`(p → q) ∨ (q → p)` in `IPC` for distinct atoms `p ≠ q`. -/
theorem ipc_not_provable_dummett {p q : ℕ} (hpq : p ≠ q) :
    ¬ IPCProvable [] (Proposition.or (.imp (.atom p) (.atom q)) (.imp (.atom q) (.atom p))) :=
  ipc_not_provable_of_pullback threeWorldFork01
    (fun r => if r = p then 0 else if r = q then 1 else 2) 0 (by
      simp only [propMap, ↓reduceIte, hpq.symm]
      decide)

/-- Unprovability of weak excluded middle `¬p ∨ ¬¬p` in `IPC`. -/
theorem ipc_not_provable_wem (p : ℕ) :
    ¬ IPCProvable [] (Proposition.or (Proposition.atom p).neg (ipcDneg (.atom p))) :=
  ipc_not_provable_of_pullback threeWorldFork01 (fun r => if r = p then 0 else 1) 0 (by
    simp only [ipcDneg, Proposition.neg, propMap, ↓reduceIte]
    decide)

/-- Validity of Dummett's linearity axiom `(φ → ψ) ∨ (ψ → φ)` on every finite total (linear)
Kripke poset. -/
theorem ipcKripkeForces_dummett_of_linear {m : ℕ} (M : FinPosetKripke m)
    (hlin : ∀ u v : Fin m, M.leRel u v = true ∨ M.leRel v u = true)
    (φ ψ : Proposition ℕ) (w : Fin m) :
    ipcKripkeForces M w (.or (.imp φ ψ) (.imp ψ φ)) = true := by
  rw [ipcKripkeForces, Bool.or_eq_true, ipcKripkeForces, ipcKripkeForces,
    decide_eq_true_eq, decide_eq_true_eq]
  by_contra h
  push Not at h
  rcases h with ⟨⟨u, _, huφ, huψ⟩, ⟨v, _, hvψ, hvφ⟩⟩
  rcases hlin u v with huv | hvu
  · exact hvφ (ipcKripkeForces_monotone M φ huv huφ)
  · exact huψ (ipcKripkeForces_monotone M ψ hvu hvψ)

/-! ### Root gluing and the Gödel–Gentzen disjunction property -/

/-- Glues two finite poset Kripke models `M₁` and `M₂` beneath a fresh bottom root world `0`
(`val 0 _ = false`), preserving each branch's forcing relation verbatim. -/
def gluePosetKripkeRoot {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) : FinPosetKripke (1 + m₁ + m₂) where
  leRel := glueRawRel M₁.leRel M₂.leRel
  val := glueRawVal M₁.val M₂.val
  refl := glueRaw_refl M₁.refl M₂.refl
  trans := glueRaw_trans M₁.trans M₂.trans
  antisymm := glueRaw_antisymm M₁.antisymm M₂.antisymm
  monotone_val := glueRaw_monotone_val M₁.monotone_val M₂.monotone_val

private theorem ipcKripkeForces_of_pMorphism {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) (emb : Fin m₁ → Fin m₂)
    (hval : ∀ x p, M₂.val (emb x) p = M₁.val x p)
    (hforth : ∀ x y, M₂.leRel (emb x) (emb y) = M₁.leRel x y)
    (hback : ∀ x v, M₂.leRel (emb x) v = true → ∃ y, v = emb y ∧ M₁.leRel x y = true)
    (φ : Proposition ℕ) (x : Fin m₁) :
    ipcKripkeForces M₂ (emb x) φ = ipcKripkeForces M₁ x φ := by
  induction φ generalizing x with
  | atom p => exact hval x p
  | falsum => rfl
  | and _ _ iha ihb | or _ _ iha ihb => simp only [ipcKripkeForces, iha x, ihb x]
  | imp _ _ iha ihb =>
    rw [ipcKripkeForces, ipcKripkeForces, decide_eq_decide]
    refine ⟨fun h y hxy hya => ?_, fun h v hxv hva => ?_⟩
    · rw [← ihb y]
      exact h (emb y) (by rwa [hforth x y]) (by rwa [iha y])
    · rcases hback x v hxv with ⟨y, rfl, hxy⟩
      rw [iha y] at hva
      rw [ihb y]
      exact h y hxy hva

/-- The fresh root world `0` of `gluePosetKripkeRoot M₁ M₂` lies below every world. -/
theorem gluePosetKripkeRoot_leRel_root {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) (w : Fin (1 + m₁ + m₂)) :
    (gluePosetKripkeRoot M₁ M₂).leRel
      ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one m₁) m₂⟩ w = true :=
  glueRawRel_zero M₁.leRel M₂.leRel w

/-- The fresh root world `0` of `gluePosetKripkeRoot M₁ M₂` falsifies every atom. -/
theorem gluePosetKripkeRoot_val_root {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) (p : ℕ) :
    (gluePosetKripkeRoot M₁ M₂).val
      ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one m₁) m₂⟩ p = false :=
  glueRawVal_zero M₁.val M₂.val p

/-- Exact forcing preservation on the left branch of `gluePosetKripkeRoot M₁ M₂`. -/
theorem gluePosetKripkeRoot_forces_left {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) (w₁ : Fin m₁) (φ : Proposition ℕ) :
    ipcKripkeForces (gluePosetKripkeRoot M₁ M₂)
      ⟨1 + w₁.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left w₁.isLt 1) (Nat.le_add_right _ m₂)⟩ φ =
      ipcKripkeForces M₁ w₁ φ := by
  rcases glueRaw_branch1 M₁.leRel M₂.leRel M₁.val M₂.val with ⟨hv1, hr1, hb1⟩
  exact ipcKripkeForces_of_pMorphism M₁ (gluePosetKripkeRoot M₁ M₂) glueEmb₁ hv1 hr1 hb1 φ w₁

/-- Exact forcing preservation on the right branch of `gluePosetKripkeRoot M₁ M₂`. -/
theorem gluePosetKripkeRoot_forces_right {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) (w₂ : Fin m₂) (φ : Proposition ℕ) :
    ipcKripkeForces (gluePosetKripkeRoot M₁ M₂)
      ⟨1 + m₁ + w₂.val, Nat.add_lt_add_left w₂.isLt (1 + m₁)⟩ φ =
      ipcKripkeForces M₂ w₂ φ := by
  rcases glueRaw_branch2 M₁.leRel M₂.leRel M₁.val M₂.val with ⟨hv2, hr2, hb2⟩
  exact ipcKripkeForces_of_pMorphism M₂ (gluePosetKripkeRoot M₁ M₂) glueEmb₂ hv2 hr2 hb2 φ w₂

/-- K. Gödel (1932) and G. Gentzen's (1935, exact locators not verified offline) exact
intuitionistic disjunction property (`iff`). -/
theorem ipc_disjunction_property_iff (φ ψ : Proposition ℕ) :
    IPCProvable [] (.or φ ψ) ↔ IPCProvable [] φ ∨ IPCProvable [] ψ := by
  refine ⟨fun hor => disjunction_property_of_fmp
      (Bound := fun χ m => 1 ≤ m ∧ m < 2 ^ (ipcSubforms χ).card)
      (fun χ h => (ipc_kripke_fmp_completeness_iff χ).mpr fun m h1 h2 => h m ⟨h1, h2⟩)
      fun {m₁ m₂} M₁ M₂ w₁ w₂ => ?_,
    fun h => h.elim (.mp (.orIntroL φ ψ)) (.mp (.orIntroR φ ψ))⟩
  let G := gluePosetKripkeRoot M₁ M₂
  let root : Fin (1 + m₁ + m₂) := ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one m₁) m₂⟩
  have hsound := ipcKripkeForces_sound G root hor fun _ hm => (List.not_mem_nil hm).elim
  rw [ipcKripkeForces, Bool.or_eq_true] at hsound
  refine hsound.imp (fun hφr => ?_) (fun hψr => ?_)
  · simpa only [G, glueEmb₁, gluePosetKripkeRoot_forces_left] using
      ipcKripkeForces_monotone G φ (gluePosetKripkeRoot_leRel_root M₁ M₂ (glueEmb₁ w₁)) hφr
  · simpa only [G, glueEmb₂, gluePosetKripkeRoot_forces_right] using
      ipcKripkeForces_monotone G ψ (gluePosetKripkeRoot_leRel_root M₁ M₂ (glueEmb₂ w₂)) hψr

end Cslib.Logic.IntuitionisticHeytingAndKripke
