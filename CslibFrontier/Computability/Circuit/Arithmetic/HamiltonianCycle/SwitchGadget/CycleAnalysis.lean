/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget.Graph
import CslibFrontier.Foundations.Data.List.ConsecutivePairs

/-!
# Structural Analysis of Valid Hamiltonian Cycles in the Switch-Gadget Graph

This module proves the converse (uniqueness and active-path extraction) half of the exact
bijection between valid Hamiltonian cycles of `GatedDAG.hcMatrix G` and active pairs `(α, S)` of a
Boolean assignment `α : Fin m → Bool` and an active internal-vertex set `S : Finset (Fin k)`.

Every valid Hamiltonian cycle `σ` is analyzed through local 3-vertex XOR switch forcing:

1. Each internal equality coupler `(eqSw1 i, eqSw2 i)` is forced into either active Mode A
   (master chain bypasses `dagIn i → dagOut i`) or inactive Mode B (master chain absorbs
   `dagIn i → dagOut i`).
2. Each gated-edge switch `varSw r l` is forced into one of three modes (Forward DAG edge,
   Reverse L→R spine detour, or Reverse R→L spine detour), ruling out `2`- and `4`-cycles using
   `|HCVertex| ≥ 11`.
3. Each variable diamond `r` forces consistent spine orientation according to `extractAssign G σ r`,
   disabling every `r`-gated DAG edge when `extractAssign G σ r = false`.
4. The active DAG edges form an injective order-preserving chain on
   `G.chainNodes (extractActive G σ)`, which forces
   `G.IsActivePath (extractAssign G σ) (extractActive G σ)` and determines `σ` uniquely.

## Main results

* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.validCycle_isActivePath`: every valid
  Hamiltonian cycle extracts an active `src → snk` path of `G`.
* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.validCycle_eq_of_extract_eq`: two valid
  Hamiltonian cycles with the same extracted assignment and active set are equal.

## Implementation notes

* The multi-equation switch and diamond dichotomies (`EqCouplerActive`, `EqCouplerInactive`,
  `VarSwForward`, `VarSwRevLR`, `VarSwRevRL`, `VarDiamondTrue`, `VarDiamondFalse`) are modeled as
  private `Prop`-valued structures with named fields rather than nested conjunctions.
* `hcInSpec` matches directly on the 3 switch ports (`⟨0, _⟩`, `⟨1, _⟩`, `⟨2, _⟩`), so every
  port-specific in-edge lemma is a one-line specialization of `hcAllow_hcInSpec`.
* All local forcing lemmas and the deterministic successor map `nextV` stay private; only the two
  high-level extraction and uniqueness theorems are exported to the umbrella module.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000],
  Chapter 2
-/

public section

namespace Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget

open Finset Equiv

universe u

/-! ### 1. General Hamiltonian-Cycle and 3-Node XOR Switch Lemmas -/

section CyclePrimitives

variable {V : Type*}

private theorem exists_enter_of_isCycleOn [Finite V] {σ : Perm V}
    (hσ : σ.IsCycleOn Set.univ) {T : Set V} {a b : V} (ha : a ∈ T) (hb : b ∉ T) :
    ∃ x ∉ T, σ x ∈ T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨t₀, _, ht₀⟩ :=
    ((Finset.coe_univ (α := V)).symm ▸ hσ).exists_pow_eq (mem_univ b) (mem_univ a)
  have hex : ∃ t : ℕ, (σ ^ t) b ∈ T := ⟨t₀, ht₀.symm ▸ ha⟩
  set t := Nat.find hex
  have ht_mem : (σ ^ t) b ∈ T := Nat.find_spec hex
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun ht0 =>
    hb (by simpa only [ht0, pow_zero, Perm.one_apply] using ht_mem)
  refine ⟨(σ ^ (t - 1)) b, Nat.find_min hex (by omega), ?_⟩
  rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel ht_pos]
  exact ht_mem

private theorem pow_ne_self_of_isCycleOn [Fintype V] {σ : Perm V}
    (hσ : σ.IsCycleOn Set.univ) {d : ℕ} (hd0 : 0 < d) (hd : d < Fintype.card V) (x : V) :
    (σ ^ d) x ≠ x := fun hfix => by
  have hdvd := (((Finset.coe_univ (α := V)).symm ▸ hσ).pow_apply_eq (mem_univ x) (n := d)).1 hfix
  have hle := Nat.le_of_dvd hd0 hdvd
  rw [Finset.card_univ] at hle
  omega

private theorem xorSwitch3 [Fintype V] {σ : Perm V}
    (hσ : σ.IsCycleOn Set.univ) (hcard : 3 ≤ Fintype.card V)
    {a b c : V} (hac : a ≠ c)
    (hout : σ b = a ∨ σ b = c)
    (hin : ∀ x, σ x = b → x = a ∨ x = c) :
    (σ b = c ∧ σ a = b ∧ σ c ≠ b ∧ ∀ x, σ x = a → x ≠ b) ∨
    (σ b = a ∧ σ c = b ∧ σ a ≠ b ∧ ∀ x, σ x = c → x ≠ b) := by
  have hhalf : ∀ {u w : V}, u ≠ w → σ b = w → (∀ x, σ x = b → x = u ∨ x = w) →
      σ b = w ∧ σ u = b ∧ σ w ≠ b ∧ ∀ x, σ x = u → x ≠ b := fun {u w} huw hbw hin' => by
    have hno2 : (σ ^ 2) b ≠ b := pow_ne_self_of_isCycleOn hσ (by omega) (by omega) b
    have hinv : σ.symm b = u := (hin' (σ.symm b) (σ.apply_symm_apply b)).resolve_right fun h =>
      hno2 (by rw [sq, Perm.mul_apply, hbw, ← h, σ.apply_symm_apply])
    have hub : σ u = b := (σ.symm_apply_eq.1 hinv).symm
    exact ⟨hbw, hub, fun h => huw (σ.injective (hub.trans h.symm)),
      fun x hx hb => huw (by rw [← hx, hb, hbw])⟩
  exact hout.elim (fun h => Or.inr (hhalf hac.symm h fun x hx => (hin x hx).symm))
    (fun h => Or.inl (hhalf hac h hin))

end CyclePrimitives

/-! ### 2. Edge Support and In-Edge Classification -/

section CycleAnalysis

variable {K : Type u} {n m k : ℕ} (G : GatedDAG K n m k)

private theorem isSome_ite_none {α : Type*} {P : Prop} [Decidable P] {w : α} :
    (if P then some w else none).isSome = true ↔ P := by
  split_ifs with h <;> simp [h]

private theorem gatedEdge_lt (r : Fin m) (l : Fin (segCount G r)) :
    (gatedEdge G r l).1.val < (gatedEdge G r l).2.val := by
  obtain ⟨wt, h⟩ := gatedEdge_spec G r l
  exact G.acyclic _ _ (by
    rw [h]
    rfl)

private theorem eleven_le_card_hcVertex :
    11 ≤ Fintype.card (HCVertex k m (segCount G)) := by
  rw [card_hcVertex]
  have := G.pos
  omega

private theorem dagSrcV_inj_of_le {u₁ u₂ : Fin (k + 2)} (hu₁ : u₁.val ≤ k) (hu₂ : u₂.val ≤ k)
    (h : dagSrcV (sc := segCount G) u₁ = dagSrcV (sc := segCount G) u₂) : u₁ = u₂ := by
  dsimp only [dagSrcV] at h
  split_ifs at h <;> first
    | exact Fin.ext (by omega)
    | cases h
    | (have hv := congrArg Fin.val (HCVertex.dagOut.inj h)
       dsimp only at hv
       exact Fin.ext (by omega))

private theorem dagSrcV_ne_varSw (u : Fin (k + 2)) (r : Fin m) (l : Fin (segCount G r))
    (p : Fin 3) : dagSrcV (sc := segCount G) u ≠ .varSw r l p := by
  dsimp only [dagSrcV]
  split_ifs <;> intro h <;> cases h

private theorem dagDstV_ne_varSw (v : Fin (k + 2)) (r : Fin m) (l : Fin (segCount G r))
    (p : Fin 3) : dagDstV (sc := segCount G) v ≠ .varSw r l p := by
  dsimp only [dagDstV]
  split_ifs <;> intro h <;> cases h

private theorem varSpine_inj {r : Fin m} {j₁ j₂ : Fin (max 1 (segCount G r) + 1)}
    (h : (HCVertex.varSpine r j₁ : HCVertex k m (segCount G)) = .varSpine r j₂) : j₁ = j₂ :=
  eq_of_heq (HCVertex.varSpine.inj h).2

variable [Zero K] [One K]

private theorem hcAllow_snk {y} (h : hcAllow G .snk y) : y = afterSnk G.pos :=
  isSome_ite_none.1 h

private theorem hcAllow_dagIn {i y} (h : hcAllow G (.dagIn i) y) : y = .dagOut i :=
  isSome_ite_none.1 h

private theorem hcAllow_varTop {r y} (h : hcAllow G (.varTop r) y) :
    y = .varSpine r 0 ∨ y = .varSpine r (spineLast r) :=
  isSome_ite_none.1 h

omit [Zero K] [One K] in
private def hcInSpec (x : HCVertex k m (segCount G)) : HCVertex k m (segCount G) → Prop
  | .eqSw1 i ⟨0, _⟩ => x = .master i ∨ x = .eqSw1 i 1
  | .eqSw1 i ⟨1, _⟩ => x = .eqSw1 i 0 ∨ x = .eqSw1 i 2
  | .eqSw1 i ⟨2, _⟩ => x = .master i ∨ x = .eqSw1 i 1
  | .eqSw2 i ⟨0, _⟩ => x = .dagOut i ∨ x = .eqSw2 i 1
  | .eqSw2 i ⟨1, _⟩ => x = .eqSw2 i 0 ∨ x = .eqSw2 i 2
  | .eqSw2 i ⟨2, _⟩ => x = .eqSw1 i 0 ∨ x = .eqSw2 i 1
  | .varSw r l ⟨0, _⟩ => x = dagSrcV (gatedEdge G r l).1 ∨ x = .varSw r l 1
  | .varSw r l ⟨1, _⟩ => x = .varSw r l 0 ∨ x = .varSw r l 2
  | .varSw r l ⟨2, _⟩ =>
    x = .varSw r l 1 ∨ x = .varSpine r (spineLeft l) ∨ x = .varSpine r (spineRight l)
  | .varSpine r j =>
    (x = .varTop r ∧ (j = 0 ∨ j = spineLast r)) ∨
    (segCount G r = 0 ∧
      ((j = spineLast r ∧ x = .varSpine r 0) ∨ (j = 0 ∧ x = .varSpine r (spineLast r)))) ∨
    (0 < segCount G r ∧
      ((∃ j' : Fin (max 1 (segCount G r) + 1), x = .varSpine r j' ∧ j'.val + 1 = j.val) ∨
       (∃ l : Fin (segCount G r), x = .varSw r l 0 ∧ (l.val = j.val ∨ l.val + 1 = j.val))))
  | _ => True

omit [Zero K] [One K] in
private theorem hcInSpec_nextMaster (x : HCVertex k m (segCount G)) (j : Fin k) :
    hcInSpec G x (nextMaster j) := by
  dsimp only [nextMaster]
  split_ifs <;> trivial

private theorem hcAllow_hcInSpec {x y : HCVertex k m (segCount G)} (h : hcAllow G x y) :
    hcInSpec G x y := by
  cases x with
  | src =>
    cases y with
    | dagIn _ => trivial
    | varSw r l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, hsrc⟩
      exact Or.inl (by rw [hsrc, dagSrcV_src])
    | _ => cases h
  | snk =>
    rw [hcAllow_snk G h]
    dsimp only [afterSnk]
    split_ifs <;> trivial
  | dagIn j => exact hcAllow_dagIn G h ▸ trivial
  | dagOut j =>
    cases y with
    | eqSw2 i p =>
      rcases isSome_ite_none.1 h with ⟨rfl, rfl⟩
      exact Or.inl rfl
    | dagIn _ | snk => trivial
    | varSw r l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, hint⟩
      exact Or.inl (by rw [hint, dagSrcV_internal])
    | _ => cases h
  | master j =>
    rcases isSome_ite_none.1 h with rfl | rfl <;> exact Or.inl rfl
  | eqSw1 j q =>
    fin_cases q <;> rcases isSome_ite_none.1 h with rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | trivial
  | eqSw2 j q =>
    fin_cases q <;> rcases isSome_ite_none.1 h with rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact hcInSpec_nextMaster G _ j
  | varTop r =>
    rcases hcAllow_varTop G h with rfl | rfl <;> simp [hcInSpec]
  | varSpine r' j' =>
    dsimp only [hcAllow, hcEdgeLabel] at h
    split_ifs at h with h1 h2 h3
    · rw [h1.1]
      dsimp only [varBot]
      split_ifs <;> trivial
    · rcases h3 with ⟨hj0, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨h2, Or.inl ⟨rfl, congrArg (HCVertex.varSpine r') (Fin.ext hj0)⟩⟩)
      · exact Or.inr (Or.inl ⟨h2, Or.inr ⟨rfl, rfl⟩⟩)
    · cases h
    · cases y with
      | varSpine r j =>
        rcases isSome_ite_none.1 h with ⟨rfl, hsucc⟩
        exact Or.inr (Or.inr ⟨Nat.pos_of_ne_zero h2, Or.inl ⟨j', rfl, hsucc⟩⟩)
      | varSw r l p =>
        rcases isSome_ite_none.1 h with ⟨rfl, rfl, hj | hj⟩
        · exact Or.inr (Or.inl (congrArg (HCVertex.varSpine r) (Fin.ext hj.symm)))
        · exact Or.inr (Or.inr (congrArg (HCVertex.varSpine r) (Fin.ext hj.symm)))
      | _ => cases h
  | varSw r' l' q =>
    fin_cases q
    · rcases isSome_ite_none.1 h with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨Nat.zero_lt_of_lt l'.isLt, Or.inr ⟨l', rfl, Or.inl rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨Nat.zero_lt_of_lt l'.isLt, Or.inr ⟨l', rfl, Or.inr rfl⟩⟩)
    · rcases isSome_ite_none.1 h with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl
    · rcases isSome_ite_none.1 h with rfl | rfl
      · exact Or.inr rfl
      · dsimp only [dagDstV]
        split_ifs <;> trivial

private theorem validCycle_pre_of_inSpec {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {u v w : HCVertex k m (segCount G)}
    (h : hcInSpec G (σ.symm v) v → σ.symm v = u ∨ σ.symm v = w)
    (hne : ∀ x, σ x = v → x ≠ w) : σ u = v := by
  have hallow := hv.allow (σ.symm v)
  rw [σ.apply_symm_apply] at hallow
  exact (σ.symm_apply_eq.1 ((h (hcAllow_hcInSpec G hallow)).resolve_right
    (hne _ (σ.apply_symm_apply _)))).symm

private theorem hcAllow_in_varSpine {x} {r : Fin m} {j : Fin (max 1 (segCount G r) + 1)}
    (h : hcAllow G x (.varSpine r j)) :
    (x = .varTop r ∧ (j = 0 ∨ j = spineLast r)) ∨
    (segCount G r = 0 ∧
      ((j = spineLast r ∧ x = .varSpine r 0) ∨ (j = 0 ∧ x = .varSpine r (spineLast r)))) ∨
    (0 < segCount G r ∧
      ((∃ j' : Fin (max 1 (segCount G r) + 1), x = .varSpine r j' ∧ j'.val + 1 = j.val) ∨
       (∃ l : Fin (segCount G r), x = .varSw r l 0 ∧ (l.val = j.val ∨ l.val + 1 = j.val)))) :=
  hcAllow_hcInSpec G h

/-! ### 3. Equality-Coupler and Variable-Switch Mode Dichotomies -/

omit [Zero K] [One K] in
/-- Mode A (active internal vertex `i`): the master chain traverses
`master i → eqSw1 i 2 → 1 → 0 → eqSw2 i 2 → 1 → 0 → nextMaster i`, leaving `dagIn i → dagOut i`
available for the DAG path. -/
private structure EqCouplerActive (σ : Perm (HCVertex k m (segCount G))) (i : Fin k) : Prop where
  eqSw1_mid : σ (.eqSw1 i 1) = .eqSw1 i 0
  master_eq : σ (.master i) = .eqSw1 i 2
  eqSw1_two : σ (.eqSw1 i 2) = .eqSw1 i 1
  eqSw1_zero : σ (.eqSw1 i 0) = .eqSw2 i 2
  eqSw2_two : σ (.eqSw2 i 2) = .eqSw2 i 1
  eqSw2_mid : σ (.eqSw2 i 1) = .eqSw2 i 0
  eqSw2_zero : σ (.eqSw2 i 0) = nextMaster i
  dagIn_eq : σ (.dagIn i) = .dagOut i
  dagOut_ne_eqSw2 : σ (.dagOut i) ≠ .eqSw2 i 0
  pre_dagIn_ne : ∀ x, σ x = .dagIn i → x ≠ .eqSw1 i 2

omit [Zero K] [One K] in
/-- Mode B (inactive internal vertex `i`): the master chain absorbs `dagIn i → dagOut i` via
`master i → eqSw1 i 0 → 1 → 2 → dagIn i → dagOut i → eqSw2 i 0 → 1 → 2 → nextMaster i`. -/
private structure EqCouplerInactive (σ : Perm (HCVertex k m (segCount G))) (i : Fin k) : Prop where
  eqSw1_mid : σ (.eqSw1 i 1) = .eqSw1 i 2
  master_eq : σ (.master i) = .eqSw1 i 0
  eqSw1_zero : σ (.eqSw1 i 0) = .eqSw1 i 1
  eqSw1_two : σ (.eqSw1 i 2) = .dagIn i
  dagIn_eq : σ (.dagIn i) = .dagOut i
  dagOut_eq : σ (.dagOut i) = .eqSw2 i 0
  eqSw2_zero : σ (.eqSw2 i 0) = .eqSw2 i 1
  eqSw2_mid : σ (.eqSw2 i 1) = .eqSw2 i 2
  eqSw2_two : σ (.eqSw2 i 2) = nextMaster i

/-- Mode A / Mode B dichotomy for the equality coupler at internal vertex `i : Fin k`. -/
private theorem eqCoupler_cases {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (i : Fin k) : EqCouplerActive G σ i ∨ EqCouplerInactive G σ i := by
  have hcard : 3 ≤ Fintype.card (HCVertex k m (segCount G)) :=
    (by omega : 3 ≤ 11).trans (eleven_le_card_hcVertex G)
  have hdagIn : σ (.dagIn i) = .dagOut i := hcAllow_dagIn G (hv.allow (.dagIn i))
  have hsw1 := xorSwitch3 hv.isCycle hcard (a := .eqSw1 i 0) (b := .eqSw1 i 1) (c := .eqSw1 i 2)
    (fun h => by cases h) (isSome_ite_none.1 (hv.allow (.eqSw1 i 1)))
    (fun x hx => hcAllow_hcInSpec G (y := .eqSw1 i 1) (hx ▸ hv.allow x))
  have hsw2 := xorSwitch3 hv.isCycle hcard (a := .eqSw2 i 0) (b := .eqSw2 i 1) (c := .eqSw2 i 2)
    (fun h => by cases h) (isSome_ite_none.1 (hv.allow (.eqSw2 i 1)))
    (fun x hx => hcAllow_hcInSpec G (y := .eqSw2 i 1) (hx ▸ hv.allow x))
  rcases hsw1 with ⟨h1b, h1a, h1c_ne, h1a_in⟩ | ⟨h1b, h1c, h1a_ne, h1c_in⟩
  · right
    rcases hsw2 with ⟨h2b, h2a, h2c_ne, h2a_in⟩ | ⟨_, _, _, h2c_in⟩
    · exact ⟨h1b, validCycle_pre_of_inSpec G hv id h1a_in, h1a,
        (isSome_ite_none.1 (hv.allow (.eqSw1 i 2))).resolve_left h1c_ne, hdagIn,
        validCycle_pre_of_inSpec G hv id h2a_in, h2a, h2b,
        (isSome_ite_none.1 (hv.allow (.eqSw2 i 2))).resolve_left h2c_ne⟩
    · exact nomatch h1a.symm.trans (validCycle_pre_of_inSpec G hv id h2c_in)
  · left
    have h1a_sw2 := (isSome_ite_none.1 (hv.allow (.eqSw1 i 0))).resolve_left h1a_ne
    rcases hsw2 with ⟨h2b, _, _, _⟩ | ⟨h2b, h2c, h2a_ne, _⟩
    · exact nomatch σ.injective (h1a_sw2.trans h2b.symm)
    · exact ⟨h1b, validCycle_pre_of_inSpec G hv id h1c_in, h1c, h1a_sw2, h2c, h2b,
        (isSome_ite_none.1 (hv.allow (.eqSw2 i 0))).resolve_left h2a_ne, hdagIn,
        (fun hd => nomatch σ.injective (hd.trans h2b.symm)),
        (fun _ hx hx2 => nomatch (hx2 ▸ hx).symm.trans h1c)⟩

private theorem eqCoupler_of_mem_extractActive {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {i : Fin k} (hi : i ∈ extractActive G σ) :
    EqCouplerActive G σ i :=
  (eqCoupler_cases G hv i).resolve_right fun hB => by
    cases (Finset.mem_filter.1 hi).2.symm.trans hB.eqSw1_mid

private theorem eqCoupler_of_not_mem_extractActive {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {i : Fin k} (hi : i ∉ extractActive G σ) :
    EqCouplerInactive G σ i :=
  (eqCoupler_cases G hv i).resolve_left fun hA =>
    hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hA.eqSw1_mid⟩)

section SwitchModes

omit [Zero K] [One K]

variable (σ : Perm (HCVertex k m (segCount G)))

/-- Forward (DAG-edge) traversal of gated-edge switch `varSw r l`:
`dagSrcV u → varSw r l 0 → varSw r l 1 → varSw r l 2 → dagDstV v`. -/
private structure VarSwForward (r : Fin m) (l : Fin (segCount G r)) : Prop where
  mid_eq : σ (.varSw r l 1) = .varSw r l 2
  src_eq : σ (dagSrcV (gatedEdge G r l).1) = .varSw r l 0
  zero_eq : σ (.varSw r l 0) = .varSw r l 1
  two_eq : σ (.varSw r l 2) = dagDstV (gatedEdge G r l).2

/-- Reverse left-to-right spine detour through `varSw r l`:
`varSpine r (spineLeft l) → varSw r l 2 → 1 → 0 → varSpine r (spineRight l)`. -/
private structure VarSwRevLR (r : Fin m) (l : Fin (segCount G r)) : Prop where
  mid_eq : σ (.varSw r l 1) = .varSw r l 0
  two_eq : σ (.varSw r l 2) = .varSw r l 1
  spine_enter : σ (.varSpine r (spineLeft l)) = .varSw r l 2
  zero_exit : σ (.varSw r l 0) = .varSpine r (spineRight l)

/-- Reverse right-to-left spine detour through `varSw r l`:
`varSpine r (spineRight l) → varSw r l 2 → 1 → 0 → varSpine r (spineLeft l)`. -/
private structure VarSwRevRL (r : Fin m) (l : Fin (segCount G r)) : Prop where
  mid_eq : σ (.varSw r l 1) = .varSw r l 0
  two_eq : σ (.varSw r l 2) = .varSw r l 1
  spine_enter : σ (.varSpine r (spineRight l)) = .varSw r l 2
  zero_exit : σ (.varSw r l 0) = .varSpine r (spineLeft l)

end SwitchModes

/-- 3-way dichotomy for each gated-edge switch `varSw r l`: Forward (DAG edge), Reverse L→R,
or Reverse R→L (4-cycles ruled out since `|V| ≥ 11`). -/
private theorem varSw_cases {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (l : Fin (segCount G r)) :
    VarSwForward G σ r l ∨ VarSwRevLR G σ r l ∨ VarSwRevRL G σ r l := by
  have hcard11 := eleven_le_card_hcVertex G
  have hsw := xorSwitch3 hv.isCycle (by omega)
    (a := .varSw r l 0) (b := .varSw r l 1) (c := .varSw r l 2)
    (fun h => by cases h) (isSome_ite_none.1 (hv.allow (.varSw r l 1)))
    (fun x hx => hcAllow_hcInSpec G (y := .varSw r l 1) (hx ▸ hv.allow x))
  rcases hsw with ⟨hb, ha, hc_ne, ha_in⟩ | ⟨hb, hc, ha_ne, hc_in⟩
  · exact Or.inl ⟨hb, validCycle_pre_of_inSpec G hv id ha_in, ha,
      (isSome_ite_none.1 (hv.allow (.varSw r l 2))).resolve_left hc_ne⟩
  · have ha_out := (isSome_ite_none.1 (hv.allow (.varSw r l 0))).resolve_left ha_ne
    have hc_pre : σ (.varSpine r (spineLeft l)) = .varSw r l 2 ∨
        σ (.varSpine r (spineRight l)) = .varSw r l 2 :=
      ((hcAllow_hcInSpec G (σ.apply_symm_apply (.varSw r l 2) ▸ hv.allow _)).resolve_left
        (hc_in _ (σ.apply_symm_apply _))).imp
        (fun h => (σ.symm_apply_eq.1 h).symm) (fun h => (σ.symm_apply_eq.1 h).symm)
    have hno4 {v} (h1 : σ v = .varSw r l 2) (h2 : σ (.varSw r l 0) = v) : False :=
      pow_ne_self_of_isCycleOn hv.isCycle (d := 4) (by omega) (by omega) (.varSw r l 2)
        (by simp only [pow_succ', pow_zero, mul_one, Perm.mul_apply, hc, hb, h2, h1])
    rcases hc_pre with h0 | h1 <;> rcases ha_out with ho0 | ho1
    · exact absurd h0 (fun h => hno4 h ho0)
    · exact Or.inr (Or.inl ⟨hb, hc, h0, ho1⟩)
    · exact Or.inr (Or.inr ⟨hb, hc, h1, ho0⟩)
    · exact absurd h1 (fun h => hno4 h ho1)

private theorem varSw_forward_of_mid {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    {r : Fin m} {l : Fin (segCount G r)} (h : σ (.varSw r l 1) = .varSw r l 2) :
    VarSwForward G σ r l :=
  (varSw_cases G hv r l).resolve_right fun
    | Or.inl hlr => nomatch h.symm.trans hlr.mid_eq
    | Or.inr hrl => nomatch h.symm.trans hrl.mid_eq

private theorem not_direct_of_varSwRevRL {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {r : Fin m} {l : Fin (segCount G r)}
    (hrl : VarSwRevRL G σ r l)
    (hdir : σ (.varSpine r (spineLeft l)) = .varSpine r (spineRight l)) : False :=
  pow_ne_self_of_isCycleOn hv.isCycle (d := 5) (by decide)
    (Nat.lt_of_lt_of_le (by decide : 5 < 11) (eleven_le_card_hcVertex G))
    (.varSpine r (spineLeft l)) (by
      simp only [pow_succ', pow_zero, mul_one, Perm.mul_apply, hdir, hrl.spine_enter,
        hrl.two_eq, hrl.mid_eq, hrl.zero_exit])

/-! ### 4. Variable-Diamond Orientation Forcing -/

private theorem varDiamond_zero_spec {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (h0 : segCount G r = 0) :
    (extractAssign G σ r = true ∧
      σ (.varTop r) = .varSpine r 0 ∧
      σ (.varSpine r 0) = .varSpine r (spineLast r) ∧
      σ (.varSpine r (spineLast r)) = varBot G.pos r) ∨
    (extractAssign G σ r = false ∧
      σ (.varTop r) = .varSpine r (spineLast r) ∧
      σ (.varSpine r (spineLast r)) = .varSpine r 0 ∧
      σ (.varSpine r 0) = varBot G.pos r) := by
  have hne := zero_ne_spineLast G r
  have hdir : ∀ {a b : Fin (max 1 (segCount G r) + 1)},
      (a = 0 ∧ b = spineLast r) ∨ (a = spineLast r ∧ b = 0) →
      σ (.varTop r) = .varSpine r a →
      σ (.varSpine r a) = .varSpine r b ∧ σ (.varSpine r b) = varBot G.pos r :=
      fun {a b} hpair hta => by
    have hab : a ≠ b :=
      hpair.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hne) (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hne.symm)
    have hstep : σ (.varSpine r a) = .varSpine r b := by
      rcases hcAllow_in_varSpine G (σ.apply_symm_apply (.varSpine r b) ▸ hv.allow _) with
        ⟨ht, _⟩ | ⟨_, ⟨hb1, hs0⟩ | ⟨hb0, hs1⟩⟩ | ⟨hpos, _⟩
      · exact absurd (varSpine_inj G (hta.symm.trans (σ.symm_apply_eq.1 ht).symm)) hab
      · rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact (σ.symm_apply_eq.1 hs0).symm
        · exact absurd hb1 hne
      · rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact absurd hb0.symm hne
        · exact (σ.symm_apply_eq.1 hs1).symm
      · omega
    refine ⟨hstep, Classical.byContradiction fun hb => ?_⟩
    have hout := hv.allow (.varSpine r b)
    dsimp only [hcAllow, hcEdgeLabel] at hout
    rw [ite_eq_right (fun h => hb h.1), ite_eq_left h0] at hout
    rcases isSome_ite_none.1 hout with ⟨hb0, hto1⟩ | ⟨hb1, hto0⟩ <;>
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (Fin.ext hb0.symm)
    · exact nomatch σ.injective (hta.trans hto1.symm)
    · exact nomatch σ.injective (hta.trans hto0.symm)
    · exact hne hb1
  rcases hcAllow_varTop G (hv.allow (.varTop r)) with ht0 | ht1
  · obtain ⟨h01, h1bot⟩ := hdir (Or.inl ⟨rfl, rfl⟩) ht0
    exact Or.inl ⟨decide_eq_true ht0, ht0, h01, h1bot⟩
  · obtain ⟨h10, h0bot⟩ := hdir (Or.inr ⟨rfl, rfl⟩) ht1
    exact Or.inr ⟨decide_eq_false fun h => hne (varSpine_inj G (ht1.symm.trans h)).symm,
      ht1, h10, h0bot⟩

private theorem varSw_rev_of_to_spine {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {r : Fin m} {l : Fin (segCount G r)}
    {u : Fin (max 1 (segCount G r) + 1)} (h : σ (.varSw r l 0) = .varSpine r u) :
    σ (.varSw r l 1) = .varSw r l 0 :=
  (varSw_cases G hv r l).elim (fun hfwd => nomatch hfwd.zero_eq.symm.trans h)
    fun h' => h'.elim VarSwRevLR.mid_eq VarSwRevRL.mid_eq

/-- Any spine cut `P` paired with reverse-mode switch indices `Q` satisfying `Q n → P n ∧ P (n+1)`
must be entered by `σ` from outside the cut directly into a spine vertex `varSpine r u` with
`P u.val` (never into a reverse-mode switch). -/
private theorem exists_enter_varSpine_cut {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) (r : Fin m) (P Q : ℕ → Prop)
    (hQP : ∀ n, Q n → P n ∧ P (n + 1)) {a : Fin (max 1 (segCount G r) + 1)} (ha : P a.val) :
    ∃ (x : HCVertex k m (segCount G)) (u : Fin (max 1 (segCount G r) + 1)),
      (∀ v : Fin (max 1 (segCount G r) + 1), P v.val → x ≠ .varSpine r v) ∧
      (∀ (l' : Fin (segCount G r)) (p : Fin 3),
        Q l'.val → σ (.varSw r l' 1) = .varSw r l' 0 → x ≠ .varSw r l' p) ∧
      P u.val ∧ σ x = .varSpine r u := by
  let T : Set (HCVertex k m (segCount G)) :=
    { x | (∃ u : Fin (max 1 (segCount G r) + 1), P u.val ∧ x = .varSpine r u) ∨
          (∃ (l' : Fin (segCount G r)) (p : Fin 3),
            Q l'.val ∧ x = .varSw r l' p ∧ σ (.varSw r l' 1) = .varSw r l' 0) }
  obtain ⟨x, hxnot, ⟨u, hu, hσx⟩ | ⟨l', p, hl', hσx, hrev⟩⟩ := exists_enter_of_isCycleOn
    hv.isCycle (T := T) (a := .varSpine r a) (b := .varTop r) (Or.inl ⟨a, ha, rfl⟩)
    (fun | Or.inl ⟨_, _, h⟩ | Or.inr ⟨_, _, _, h, _⟩ => by cases h)
  · exact ⟨x, u, fun v hv h => hxnot (Or.inl ⟨v, hv, h⟩),
      fun l' p hl' hr h => hxnot (Or.inr ⟨l', p, hl', h, hr⟩), hu, hσx⟩
  · exfalso
    rcases varSw_cases G hv r l' with hfwd | hlr | hrl
    · exact nomatch hrev.symm.trans hfwd.mid_eq
    · fin_cases p
      · exact hxnot (Or.inr ⟨l', 1, hl', σ.injective (hσx.trans hrev.symm), hrev⟩)
      · exact hxnot (Or.inr ⟨l', 2, hl', σ.injective (hσx.trans hlr.two_eq.symm), hrev⟩)
      · exact hxnot (Or.inl ⟨_, (hQP _ hl').1, σ.injective (hσx.trans hlr.spine_enter.symm)⟩)
    · fin_cases p
      · exact hxnot (Or.inr ⟨l', 1, hl', σ.injective (hσx.trans hrev.symm), hrev⟩)
      · exact hxnot (Or.inr ⟨l', 2, hl', σ.injective (hσx.trans hrl.two_eq.symm), hrev⟩)
      · exact hxnot (Or.inl ⟨_, (hQP _ hl').2, σ.injective (hσx.trans hrl.spine_enter.symm)⟩)

private theorem hcAllow_varSpine_out_of_pos {r : Fin m}
    {j : Fin (max 1 (segCount G r) + 1)} {y : HCVertex k m (segCount G)}
    (hpos : 0 < segCount G r) (h : hcAllow G (.varSpine r j) y) :
    y = varBot G.pos r ∨
    (∃ j' : Fin (max 1 (segCount G r) + 1), y = .varSpine r j' ∧ j.val + 1 = j'.val) ∨
    (∃ l : Fin (segCount G r), y = .varSw r l 2 ∧ (l.val = j.val ∨ l.val + 1 = j.val)) := by
  dsimp only [hcAllow, hcEdgeLabel] at h
  by_cases hb : y = varBot G.pos r
  · exact Or.inl hb
  · rw [ite_eq_right (fun h' => hb h'.1), ite_eq_right (Nat.ne_of_gt hpos)] at h
    cases y with
    | varSpine r' j' =>
      rcases isSome_ite_none.1 h with ⟨rfl, hj'⟩
      exact Or.inr (Or.inl ⟨j', rfl, hj'⟩)
    | varSw r' l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, rfl, hl⟩
      exact Or.inr (Or.inr ⟨l, rfl, hl⟩)
    | _ => cases h

omit [Zero K] [One K] in
/-- Forced left-to-right traversal structure of variable diamond `r` when
`extractAssign G σ r = true`. -/
private structure VarDiamondTrue (σ : Perm (HCVertex k m (segCount G))) (r : Fin m) : Prop where
  top_eq : σ (.varTop r) = .varSpine r 0
  exit_eq : σ (.varSpine r (spineLast r)) = varBot G.pos r
  seg : ∀ l : Fin (segCount G r),
    (σ (.varSw r l 1) = .varSw r l 2 ∧
      σ (.varSpine r (spineLeft l)) = .varSpine r (spineRight l)) ∨
    VarSwRevLR G σ r l

omit [Zero K] [One K] in
/-- Forced right-to-left traversal structure of variable diamond `r` when
`extractAssign G σ r = false`. -/
private structure VarDiamondFalse (σ : Perm (HCVertex k m (segCount G))) (r : Fin m) : Prop where
  top_eq : σ (.varTop r) = .varSpine r (spineLast r)
  exit_eq : σ (.varSpine r 0) = varBot G.pos r
  seg : ∀ l : Fin (segCount G r), VarSwRevRL G σ r l

/-- For `segCount G r > 0` and `α r = true`, every spine step `l → l + 1` is forced left-to-right
(direct bypass if `varSw r l` is Forward; reverse L→R detour if `varSw r l` is Reverse) and the
rightmost spine vertex exits to `varBot`. -/
private theorem varDiamond_pos_true {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (hpos : 0 < segCount G r) (htrue : extractAssign G σ r = true) :
    VarDiamondTrue G σ r := by
  have ht0 : σ (.varTop r) = .varSpine r 0 := of_decide_eq_true htrue
  have hseg : ∀ l : Fin (segCount G r),
      (σ (.varSw r l 1) = .varSw r l 2 ∧
        σ (.varSpine r (spineLeft l)) = .varSpine r (spineRight l)) ∨
      VarSwRevLR G σ r l := fun l => by
    obtain ⟨x, u, hxSp, hxSw, hu_ge, hσx⟩ := exists_enter_varSpine_cut G hv r
      (fun n => l.val + 1 ≤ n) (fun n => l.val + 1 ≤ n)
      (fun _ h => ⟨h, Nat.le_succ_of_le h⟩) (a := spineLast r) (by simp only [Fin.val_last]; omega)
    have hboundary :
        (x = .varSpine r (spineLeft l) ∧ σ x = .varSpine r (spineRight l)) ∨
        (x = .varSw r l 0 ∧ σ x = .varSpine r (spineRight l)) := by
      rcases hcAllow_in_varSpine G (hσx ▸ hv.allow x) with
        ⟨rfl, rfl | rfl⟩ | ⟨hz, _⟩ | ⟨_, ⟨j', rfl, hj'⟩ | ⟨l', rfl, hl' | hl'⟩⟩
      · simp only [Fin.val_zero] at hu_ge
        omega
      · exact absurd (varSpine_inj G (ht0.symm.trans hσx)) (zero_ne_spineLast G r)
      · omega
      · by_cases hj_eq : j'.val = l.val
        · exact Or.inl ⟨congrArg (HCVertex.varSpine r) (Fin.ext hj_eq),
            hσx.trans (congrArg (HCVertex.varSpine r)
              (Fin.ext (hj'.symm.trans (congrArg Nat.succ hj_eq))))⟩
        · exact absurd rfl (hxSp j' (by omega))
      · exact absurd rfl (hxSw l' 0 (by omega) (varSw_rev_of_to_spine G hv hσx))
      · by_cases hl'_eq : l'.val = l.val
        · cases Fin.ext hl'_eq
          exact Or.inr ⟨rfl, hσx.trans (congrArg (HCVertex.varSpine r) (Fin.ext hl'.symm))⟩
        · exact absurd rfl (hxSw l' 0 (by omega) (varSw_rev_of_to_spine G hv hσx))
    rcases hboundary with ⟨rfl, hdirect⟩ | ⟨rfl, hsw_exit⟩
    · rcases varSw_cases G hv r l with hfwd | hlr | hrl
      · exact Or.inl ⟨hfwd.mid_eq, hdirect⟩
      · exact nomatch hdirect.symm.trans hlr.spine_enter
      · exact absurd hdirect (not_direct_of_varSwRevRL G hv hrl)
    · rcases varSw_cases G hv r l with hfwd | hlr | hrl
      · exact nomatch hfwd.zero_eq.symm.trans hsw_exit
      · exact Or.inr hlr
      · have hval := congrArg Fin.val (varSpine_inj G (hrl.zero_exit.symm.trans hsw_exit))
        dsimp only at hval
        omega
  refine ⟨ht0, ?_, hseg⟩
  rcases hcAllow_varSpine_out_of_pos G hpos (hv.allow (.varSpine r (spineLast r))) with
    hb | ⟨j', _, hj'⟩ | ⟨l', hval, h1 | h2⟩
  · exact hb
  · simp only [Fin.val_last] at hj'
    omega
  · simp only [Fin.val_last] at h1
    omega
  · rcases hseg l' with ⟨hfwd, _⟩ | hlr
    · exact nomatch σ.injective (hval.trans hfwd.symm)
    · have hv' := congrArg Fin.val (varSpine_inj G (σ.injective (hval.trans hlr.spine_enter.symm)))
      simp only [Fin.val_last] at hv' h2
      omega

/-- For `segCount G r > 0` and `α r = false`, every gated switch `varSw r l` is forced into
Reverse R→L (disabling all `r`-gated DAG edges) and `varSpine r 0` exits to `varBot`. -/
private theorem varDiamond_pos_false {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    (r : Fin m) (hpos : 0 < segCount G r) (hfalse : extractAssign G σ r = false) :
    VarDiamondFalse G σ r := by
  have hnot0 : σ (.varTop r) ≠ .varSpine r 0 := of_decide_eq_false hfalse
  have htlast : σ (.varTop r) = .varSpine r (spineLast r) :=
    (hcAllow_varTop G (hv.allow (.varTop r))).resolve_left hnot0
  have hseg (l : Fin (segCount G r)) : VarSwRevRL G σ r l := by
    obtain ⟨x, u, hxSp, hxSw, hu_le, hσx⟩ := exists_enter_varSpine_cut G hv r
      (fun n => n ≤ l.val) (fun n => n < l.val)
      (fun _ h => ⟨Nat.le_of_lt h, Nat.succ_le_of_lt h⟩) (a := 0) (Nat.zero_le _)
    have hsw_enter : x = .varSw r l 0 ∧ σ x = .varSpine r (spineLeft l) := by
      rcases hcAllow_in_varSpine G (hσx ▸ hv.allow x) with
        ⟨rfl, rfl | rfl⟩ | ⟨hz, _⟩ | ⟨_, ⟨j', rfl, hj'⟩ | ⟨l', rfl, hl' | hl'⟩⟩
      · exact absurd hσx hnot0
      · simp only [Fin.val_last] at hu_le
        omega
      · omega
      · exact absurd rfl (hxSp j' (by omega))
      · by_cases hl'_eq : l'.val = l.val
        · cases Fin.ext hl'_eq
          exact ⟨rfl, hσx.trans (congrArg (HCVertex.varSpine r) (Fin.ext hl'.symm))⟩
        · exact absurd rfl (hxSw l' 0 (by omega) (varSw_rev_of_to_spine G hv hσx))
      · exact absurd rfl (hxSw l' 0 (by omega) (varSw_rev_of_to_spine G hv hσx))
    rcases hsw_enter with ⟨rfl, h0s0⟩
    rcases varSw_cases G hv r l with hfwd | hlr | hrl
    · exact nomatch hfwd.zero_eq.symm.trans h0s0
    · have hval := congrArg Fin.val (varSpine_inj G (hlr.zero_exit.symm.trans h0s0))
      dsimp only at hval
      omega
    · exact hrl
  refine ⟨htlast, ?_, hseg⟩
  rcases hcAllow_varSpine_out_of_pos G hpos (hv.allow (.varSpine r 0)) with
    hb | ⟨j', hval, hj'⟩ | ⟨l', hval, h1 | h2⟩
  · exact hb
  · exact absurd (hval.trans (congrArg _ (Fin.ext hj'.symm :
      j' = spineRight (⟨0, hpos⟩ : Fin (segCount G r)))))
      (not_direct_of_varSwRevRL G hv (hseg ⟨0, hpos⟩))
  · have hv' := congrArg Fin.val
      (varSpine_inj G (σ.injective (hval.trans (hseg l').spine_enter.symm)))
    simp only [Fin.val_zero] at hv'
    omega
  · simp only [Fin.val_zero] at h2
    omega

/-! ### 5. DAG Path Extraction and Cycle Uniqueness -/

omit [Zero K] [One K] in
private abbrev DagStepAt (σ : Perm (HCVertex k m (segCount G)))
    (u v : Fin (k + 2)) : Prop :=
  ((∃ wt, G.edge u v = some (wt, none)) ∧ σ (dagSrcV u) = dagDstV v) ∨
  (∃ (r : Fin m) (l : Fin (segCount G r)),
    gatedEdge G r l = (u, v) ∧ extractAssign G σ r = true ∧ VarSwForward G σ r l)

omit [Zero K] [One K] in
private abbrev DagStepExists (σ : Perm (HCVertex k m (segCount G)))
    (u : Fin (k + 2)) : Prop :=
  ∃ v : Fin (k + 2),
    G.IsActiveEdge (extractAssign G σ) u v ∧ u.val < v.val ∧
    (v = G.snk ∨ ∃ j ∈ extractActive G σ, v = G.internal j) ∧
    DagStepAt G σ u v

/-- Unified outgoing-edge classification from `dagSrcV u` for `u = src` or `u = internal i`
(excluding the inactive coupler return edge `.dagOut i → .eqSw2 i 0`). -/
private theorem hcAllow_dagSrcV {u : Fin (k + 2)} {y : HCVertex k m (segCount G)}
    (hu : u = G.src ∨ ∃ i : Fin k, u = G.internal i)
    (hne : ∀ i : Fin k, u = G.internal i → y ≠ .eqSw2 i 0)
    (h : hcAllow G (dagSrcV u) y) :
    (∃ v : Fin (k + 2), ∃ wt, (v = G.snk ∨ ∃ j : Fin k, v = G.internal j) ∧
      G.edge u v = some (wt, none) ∧ y = dagDstV v) ∨
    (∃ (r : Fin m) (l : Fin (segCount G r)), (gatedEdge G r l).1 = u ∧ y = .varSw r l 0) := by
  have hunpack (v : Fin (k + 2))
      (hm : (match G.edge u v with | some (wt, none) => some wt | _ => none).isSome = true) :
      ∃ wt, G.edge u v = some (wt, none) := by
    rcases he : G.edge u v with _ | ⟨wt, _ | _⟩ <;>
      first | exact ⟨wt, rfl⟩ | exact nomatch he ▸ hm
  rcases hu with rfl | ⟨i, rfl⟩ <;>
    [rw [dagSrcV_src] at h; rw [dagSrcV_internal] at h] <;>
    cases y with
    | dagIn j =>
      obtain ⟨wt, he⟩ := hunpack (G.internal j) h
      exact Or.inl ⟨G.internal j, wt, Or.inr ⟨j, rfl⟩, he, (dagDstV_internal G j).symm⟩
    | varSw r l p =>
      rcases isSome_ite_none.1 h with ⟨rfl, h1⟩
      exact Or.inr ⟨r, l, h1, rfl⟩
    | snk =>
      first
      | cases h
      | (obtain ⟨wt, he⟩ := hunpack G.snk h
         exact Or.inl ⟨G.snk, wt, Or.inl rfl, he, (dagDstV_snk G).symm⟩)
    | eqSw2 i' p =>
      first
      | cases h
      | (rcases isSome_ite_none.1 h with ⟨rfl, rfl⟩
         exact absurd rfl (hne i' rfl))
    | _ => cases h

/-- Every active DAG source vertex (`src` or `internal i` with `i ∈ extractActive G σ`) takes a
unique active DAG edge (direct ungated or Forward-mode gated) to an active target (`internal j`
with `j ∈ extractActive G σ` or `snk`). -/
private theorem dagStep_of_validCycle {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ)
    {u : Fin (k + 2)} (hu : u = G.src ∨ ∃ i ∈ extractActive G σ, u = G.internal i) :
    DagStepExists G σ u := by
  have hdagIn_active : ∀ j : Fin k, ∀ x : HCVertex k m (segCount G),
      σ x = .dagIn j → x ≠ .eqSw1 j 2 → j ∈ extractActive G σ := fun j x hx hne => by
    simp only [extractActive, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (eqCoupler_cases G hv j).elim (fun hA => hA.eqSw1_mid)
      fun hB => absurd (σ.injective (hx.trans hB.eqSw1_two.symm)) hne
  have hne_sw2 : ∀ i : Fin k, u = G.internal i → σ (dagSrcV u) ≠ .eqSw2 i 0 := fun i hui => by
    rcases hu with rfl | ⟨i', hi', hEq⟩
    · exact absurd (congrArg Fin.val hui) (Nat.succ_ne_zero _).symm
    · obtain rfl : i = i' := Fin.ext (Nat.succ.inj (congrArg Fin.val (hui.symm.trans hEq)))
      exact hui ▸ dagSrcV_internal G i ▸ (eqCoupler_of_mem_extractActive G hv hi').dagOut_ne_eqSw2
  rcases hcAllow_dagSrcV G (hu.imp id fun ⟨i, _, h⟩ => ⟨i, h⟩) hne_sw2 (hv.allow (dagSrcV u)) with
    ⟨v, wt, hv_kind, hedge, hσu⟩ | ⟨r, l, h1, hσu⟩
  · have hv_mem : v = G.snk ∨ ∃ j ∈ extractActive G σ, v = G.internal j :=
      hv_kind.imp id fun ⟨j, hvj⟩ =>
        ⟨j, hdagIn_active j (dagSrcV u) (hσu.trans (hvj ▸ dagDstV_internal G j)) (fun h =>
          hu.elim (fun h0 => nomatch (h0 ▸ dagSrcV_src G).symm.trans h)
            fun ⟨i, _, hi⟩ => nomatch (hi ▸ dagSrcV_internal G i).symm.trans h), hvj⟩
    exact ⟨v, ⟨wt, none, hedge, fun _ hr => by cases hr⟩, G.acyclic _ _ (hedge ▸ rfl), hv_mem,
      Or.inl ⟨⟨wt, hedge⟩, hσu⟩⟩
  · have hfwd : VarSwForward G σ r l := (varSw_cases G hv r l).resolve_right fun
      | Or.inl hlr => absurd (σ.injective (hσu.trans hlr.mid_eq.symm)) (dagSrcV_ne_varSw G u r l 1)
      | Or.inr hrl => absurd (σ.injective (hσu.trans hrl.mid_eq.symm)) (dagSrcV_ne_varSw G u r l 1)
    have hα : extractAssign G σ r = true := by
      cases hval : extractAssign G σ r with
      | true => rfl
      | false =>
        exact nomatch hfwd.mid_eq.symm.trans
          ((varDiamond_pos_false G hv r (Nat.zero_lt_of_lt l.isLt) hval).seg l).mid_eq
    set v := (gatedEdge G r l).2
    have huv : gatedEdge G r l = (u, v) := Prod.ext h1 rfl
    obtain ⟨wt, hedge⟩ := gatedEdge_spec G r l
    rw [huv] at hedge
    have hlt : u.val < v.val := G.acyclic u v (hedge ▸ rfl)
    have hv_mem : v = G.snk ∨ ∃ j ∈ extractActive G σ, v = G.internal j := by
      by_cases hvT : v.val = k + 1
      · exact Or.inl (Fin.ext hvT)
      · let j : Fin k := ⟨v.val - 1, by omega⟩
        have hvj : v = G.internal j := Fin.ext (Nat.sub_add_cancel (by omega)).symm
        exact Or.inr ⟨j, hdagIn_active j (.varSw r l 2)
          (hfwd.two_eq.trans ((congrArg dagDstV hvj).trans (dagDstV_internal G j)))
          (fun h => by cases h), hvj⟩
    exact ⟨v, ⟨wt, some r, hedge, fun _ hr' => Option.some.inj hr' ▸ hα⟩, hlt, hv_mem,
      Or.inr ⟨r, l, huv, hα, hfwd⟩⟩

/-- Core combinatorial theorem on a valid cycle `σ`: `(extractAssign G σ, extractActive G σ)` is
an active `src → snk` path of `G`, and `σ` traverses every consecutive edge of
`G.chainNodes (extractActive G σ)` directly (if ungated) or via its Forward-mode `varSw` (if
gated). -/
private theorem validCycle_dag_spec {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ) :
    G.IsActivePath (extractAssign G σ) (extractActive G σ) ∧
    (∀ (t : ℕ) (ht : t + 1 < (G.chainNodes (extractActive G σ)).length),
      DagStepAt G σ ((G.chainNodes (extractActive G σ))[t]'(by omega))
        ((G.chainNodes (extractActive G σ))[t + 1])) := by
  set S := extractActive G σ
  set L := G.chainNodes S
  have hlen2 : 2 ≤ L.length := chainNodes_length_ge_two G S
  have hpw : L.Pairwise (· < ·) := pairwise_lt_chainNodes G S
  have hsrc_mem : ∀ (t : Fin (L.length - 1)),
      L[t.val]'(by omega) = G.src ∨ ∃ i ∈ S, L[t.val]'(by omega) = G.internal i := fun t => by
    have ht : t.val < L.length := by omega
    refine ((mem_chainNodes_iff G S L[t.val]).1 (List.getElem_mem ht)).imp id fun h =>
      h.resolve_right fun hsnk => ?_
    have hlt := List.pairwise_iff_getElem.1 hpw _ _ ht (by omega)
      (show t.val < L.length - 1 by omega)
    rw [hsnk, chainNodes_getElem_last G S] at hlt
    exact lt_irrefl _ hlt
  choose f hf_act hf_lt hf_mem hf_step using fun t : Fin (L.length - 1) =>
    dagStep_of_validCycle G hv (hsrc_mem t)
  have hf_in_tail : ∀ t : Fin (L.length - 1),
      ∃ j : Fin (L.length - 1), L[j.val + 1]'(by omega) = f t := fun t => by
    have hmem : f t ∈ L := (mem_chainNodes_iff G S _).2
      ((hf_mem t).elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
    have hpos : 0 < idx := Nat.pos_of_ne_zero fun hi0 => by
      subst hi0
      exact Nat.not_lt_zero _ (chainNodes_getElem_zero G S ▸ hget.symm ▸ hf_lt t)
    exact ⟨⟨idx - 1, by omega⟩, by simpa only [Nat.sub_add_cancel hpos] using hget⟩
  choose g hg using hf_in_tail
  have hg_inj : Function.Injective g := fun t₁ t₂ hgeq => by
    have hfeq : f t₁ = f t₂ := (hg t₁).symm.trans (by rw [hgeq, hg t₂])
    have hle : ∀ t : Fin (L.length - 1), (L[t.val]'(by omega)).val ≤ k := fun t =>
      Nat.le_of_lt_succ ((hf_lt t).trans_le (Nat.le_of_lt_succ (f t).isLt))
    have hu_eq : L[t₁.val]'(by omega) = L[t₂.val]'(by omega) := by
      rcases hf_step t₁ with ⟨_, h1⟩ | ⟨r₁, l₁, he1, _, hfwd1⟩ <;>
        rcases hf_step t₂ with ⟨_, h2⟩ | ⟨r₂, l₂, he2, _, hfwd2⟩
      · exact dagSrcV_inj_of_le G (hle t₁) (hle t₂) (σ.injective (h1.trans (hfeq ▸ h2.symm)))
      · exact absurd (σ.injective (h1.trans (hfeq ▸ (he2 ▸ hfwd2.two_eq).symm)))
          (dagSrcV_ne_varSw G _ _ _ _)
      · exact absurd (σ.injective (h2.trans (hfeq.symm ▸ (he1 ▸ hfwd1.two_eq).symm)))
          (dagSrcV_ne_varSw G _ _ _ _)
      · obtain ⟨rfl, hl, _⟩ := HCVertex.varSw.inj
          (σ.injective ((he1 ▸ hfwd1.two_eq).trans (hfeq ▸ (he2 ▸ hfwd2.two_eq).symm)))
        obtain rfl : l₁ = l₂ := eq_of_heq hl
        exact (Prod.mk.inj (he1.symm.trans he2)).1
    exact Fin.ext ((List.Nodup.getElem_inj_iff (hpw.imp ne_of_lt)).1 hu_eq)
  have hg_le : ∀ t : Fin (L.length - 1), t.val ≤ (g t).val := fun t => by
    by_contra hlt'
    have hmono : L[(g t).val + 1]'(by omega) ≤ L[t.val]'(by omega) :=
      (eq_or_lt_of_le (show (g t).val + 1 ≤ t.val by omega)).elim
        (fun heq => le_of_eq (by congr 1))
        (fun hlt => le_of_lt (List.pairwise_iff_getElem.1 hpw _ _ (by omega) (by omega) hlt))
    exact absurd (hf_lt t) (not_lt.2 (hg t ▸ hmono))
  have hg_id : ∀ t : Fin (L.length - 1), g t = t := fun t => by
    let e := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg_inj)
    exact Fin.ext ((Finset.sum_eq_sum_iff_of_le (fun s _ => hg_le s)).1
      (Equiv.sum_comp e Fin.val).symm t (Finset.mem_univ t)).symm
  have hf_succ (t : ℕ) (ht : t + 1 < L.length) : f ⟨t, by omega⟩ = L[t + 1] :=
    (hg ⟨t, by omega⟩).symm.trans (by rw [hg_id ⟨t, by omega⟩])
  exact ⟨List.isChain_iff_getElem.2 fun t (ht : t + 1 < L.length) =>
      hf_succ t ht ▸ hf_act ⟨t, by omega⟩,
    fun t (ht : t + 1 < L.length) => hf_succ t ht ▸ hf_step ⟨t, by omega⟩⟩

omit [Zero K] [One K] in
/-- Any non-sink entry of `G.chainNodes S` has index strictly before the final position. -/
private theorem chainNodes_idx_lt_pred (S : Finset (Fin k)) {t : ℕ}
    (ht : t < (G.chainNodes S).length) {u : Fin (k + 2)} (hget : (G.chainNodes S)[t] = u)
    (hu : u.val ≤ k) : t + 1 < (G.chainNodes S).length := by
  by_contra hge
  have htlast : t = (G.chainNodes S).length - 1 := by omega
  subst htlast
  rw [chainNodes_getElem_last G S] at hget
  have : u.val = k + 1 := congrArg Fin.val hget.symm
  omega

/-- A gated switch `varSw r l` is in Forward mode iff its edge is traversed by `chainNodes S`. -/
private theorem validCycle_varSw_fwd_iff {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) (r : Fin m) (l : Fin (segCount G r)) :
    σ (.varSw r l 1) = .varSw r l 2 ↔
      gatedEdge G r l ∈
        (G.chainNodes (extractActive G σ)).zip (G.chainNodes (extractActive G σ)).tail := by
  have hspec := (validCycle_dag_spec G hv).2
  change _ ↔ ((gatedEdge G r l).1, (gatedEdge G r l).2) ∈
    (G.chainNodes (extractActive G σ)).consecutivePairs
  rw [List.mem_consecutivePairs_iff_exists_getElem]
  constructor
  · intro hfwd
    have hsw := varSw_forward_of_mid G hv hfwd
    set u := (gatedEdge G r l).1
    have hu_le : u.val ≤ k :=
      Nat.le_of_lt_succ ((gatedEdge_lt G r l).trans_le (Nat.le_of_lt_succ (gatedEdge G r l).2.isLt))
    have hu_mem : u = G.src ∨ ∃ i ∈ extractActive G σ, u = G.internal i := by
      by_cases hu0 : u.val = 0
      · exact Or.inl (Fin.ext hu0)
      · let i : Fin k := ⟨u.val - 1, by omega⟩
        have hui : u = G.internal i := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hu0)).symm
        refine Or.inr ⟨i, (Classical.byContradiction fun hni => nomatch
          (hui ▸ dagSrcV_internal G i ▸
            (eqCoupler_of_not_mem_extractActive G hv hni).dagOut_eq).symm.trans hsw.src_eq), hui⟩
    obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.1
      ((mem_chainNodes_iff G _ u).2 (hu_mem.imp id Or.inl))
    have ht1 := chainNodes_idx_lt_pred G _ ht hget hu_le
    refine ⟨t, ht1, hget, ?_⟩
    rcases hspec t ht1 with ⟨_, hdir⟩ | ⟨r', l', he', _, hfwd'⟩
    · exact absurd (hsw.src_eq.symm.trans (hget ▸ hdir)).symm (dagDstV_ne_varSw G _ r l 0)
    · obtain ⟨rfl, hl, _⟩ := HCVertex.varSw.inj
        (hsw.src_eq.symm.trans (by simpa only [he', hget] using hfwd'.src_eq))
      exact eq_of_heq hl ▸ (Prod.mk.inj he').2.symm
  · rintro ⟨t, ht1, h1, h2⟩
    rcases hspec t ht1 with ⟨⟨_, hnone⟩, _⟩ | ⟨r', l', he', _, hfwd'⟩
    · obtain ⟨_, hsome⟩ := gatedEdge_spec G r l
      exact nomatch (h1 ▸ h2 ▸ hnone).symm.trans hsome
    · have heq : gatedEdge G r' l' = gatedEdge G r l := he'.trans (Prod.ext h1 h2)
      obtain rfl : r' = r := gatedEdge_gate_eq G heq
      obtain rfl : l' = l := gatedEdge_inj_same G r' heq
      exact hfwd'.mid_eq

omit [Zero K] [One K] in
/-- Deterministic next vertex on the DAG path `G.chainNodes S` from `u`. -/
private def nextDagV (S : Finset (Fin k)) (u : Fin (k + 2)) : HCVertex k m (segCount G) :=
  let L := G.chainNodes S
  let v := L.getD (L.idxOf u + 1) G.snk
  match G.edge u v with
  | some (_, some r) =>
    match findGatedIdx G r (u, v) with
    | some l => .varSw r l 0
    | none => dagDstV v
  | _ => dagDstV v

omit [Zero K] [One K] in
/-- Deterministic successor map of the unique Hamiltonian cycle corresponding to `(α, S)`. -/
private def nextV (α : Fin m → Bool) (S : Finset (Fin k)) :
    HCVertex k m (segCount G) → HCVertex k m (segCount G)
  | .src => nextDagV G S G.src
  | .snk => afterSnk G.pos
  | .dagIn i => .dagOut i
  | .dagOut i => if i ∈ S then nextDagV G S (G.internal i) else .eqSw2 i 0
  | .master i => if i ∈ S then .eqSw1 i 2 else .eqSw1 i 0
  | .eqSw1 i p =>
    match p with
    | ⟨0, _⟩ => if i ∈ S then .eqSw2 i 2 else .eqSw1 i 1
    | ⟨1, _⟩ => if i ∈ S then .eqSw1 i 0 else .eqSw1 i 2
    | ⟨2, _⟩ => if i ∈ S then .eqSw1 i 1 else .dagIn i
  | .eqSw2 i p =>
    match p with
    | ⟨0, _⟩ => if i ∈ S then nextMaster i else .eqSw2 i 1
    | ⟨1, _⟩ => if i ∈ S then .eqSw2 i 0 else .eqSw2 i 2
    | ⟨2, _⟩ => if i ∈ S then .eqSw2 i 1 else nextMaster i
  | .varTop r => if α r then .varSpine r 0 else .varSpine r (spineLast r)
  | .varSpine r j =>
    if h0 : segCount G r = 0 then
      if α r then if j = 0 then .varSpine r (spineLast r) else varBot G.pos r
      else if j = spineLast r then .varSpine r 0 else varBot G.pos r
    else if α r then
      if h : j.val < segCount G r then
        if isUsedEdge G S (gatedEdge G r ⟨j.val, h⟩) then .varSpine r ⟨j.val + 1, by omega⟩
        else .varSw r ⟨j.val, h⟩ 2
      else varBot G.pos r
    else if h0' : j.val = 0 then varBot G.pos r
    else .varSw r ⟨j.val - 1, by omega⟩ 2
  | .varSw r l p =>
    match p with
    | ⟨0, _⟩ =>
      if isUsedEdge G S (gatedEdge G r l) then .varSw r l 1
      else if α r then .varSpine r (spineRight l)
      else .varSpine r (spineLeft l)
    | ⟨1, _⟩ => if isUsedEdge G S (gatedEdge G r l) then .varSw r l 2 else .varSw r l 0
    | ⟨2, _⟩ =>
      if isUsedEdge G S (gatedEdge G r l) then dagDstV (gatedEdge G r l).2 else .varSw r l 1

private theorem validCycle_apply_dagSrcV {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) {u : Fin (k + 2)}
    (hu : u = G.src ∨ ∃ i ∈ extractActive G σ, u = G.internal i) :
    σ (dagSrcV u) = nextDagV G (extractActive G σ) u := by
  set S := extractActive G σ
  set L := G.chainNodes S
  have ht : L.idxOf u < L.length :=
    List.idxOf_lt_length_of_mem ((mem_chainNodes_iff G S u).2 (hu.imp id Or.inl))
  have hget : L[L.idxOf u] = u := List.getElem_idxOf ht
  have ht1 := chainNodes_idx_lt_pred G S ht hget
    (hu.elim (fun h => h ▸ Nat.zero_le k) fun ⟨i, _, h⟩ => h ▸ i.isLt)
  have hs := hget ▸ (validCycle_dag_spec G hv).2 (L.idxOf u) ht1
  dsimp only [nextDagV]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some]
  rcases hs with ⟨⟨_, he⟩, hdir⟩ | ⟨r, l, he, _, hfwd⟩
  · rw [he]
    exact hdir
  · obtain ⟨_, hedge⟩ := gatedEdge_spec G r l
    have hf := findGatedIdx_gatedEdge G r l
    rw [he] at hedge hf
    rw [hedge]
    dsimp only
    rw [hf]
    simpa only [he] using hfwd.src_eq

/-- One-sided deterministic characterization of valid Hamiltonian cycles: every valid cycle `σ`
agrees pointwise with `nextV G (extractAssign G σ) (extractActive G σ)`. -/
private theorem validCycle_apply_eq_nextV {σ : Perm (HCVertex k m (segCount G))}
    (hv : ValidCycle G σ) (x : HCVertex k m (segCount G)) :
    σ x = nextV G (extractAssign G σ) (extractActive G σ) x := by
  have hfwd_eq (r : Fin m) (l : Fin (segCount G r)) :
      σ (.varSw r l 1) = .varSw r l 2 ↔
        isUsedEdge G (extractActive G σ) (gatedEdge G r l) = true := by
    rw [validCycle_varSw_fwd_iff G hv, isUsedEdge, decide_eq_true_eq]
  cases x with
  | src => simpa only [dagSrcV_src, nextV] using validCycle_apply_dagSrcV G hv (Or.inl rfl)
  | snk => exact hcAllow_snk G (hv.allow .snk)
  | dagIn i => exact hcAllow_dagIn G (hv.allow (.dagIn i))
  | dagOut i =>
    dsimp only [nextV]
    by_cases hi : i ∈ extractActive G σ
    · rw [ite_eq_left hi]
      simpa only [dagSrcV_internal] using validCycle_apply_dagSrcV G hv (Or.inr ⟨i, hi, rfl⟩)
    · rw [ite_eq_right hi]
      exact (eqCoupler_of_not_mem_extractActive G hv hi).dagOut_eq
  | master i | eqSw1 i p | eqSw2 i p =>
    dsimp only [nextV]
    by_cases hi : i ∈ extractActive G σ
    · have hA := eqCoupler_of_mem_extractActive G hv hi
      simp only [ite_eq_left hi]
      first
      | exact hA.master_eq
      | (fin_cases p <;>
          first | exact hA.eqSw1_zero | exact hA.eqSw1_mid | exact hA.eqSw1_two
                | exact hA.eqSw2_zero | exact hA.eqSw2_mid | exact hA.eqSw2_two)
    · have hB := eqCoupler_of_not_mem_extractActive G hv hi
      simp only [ite_eq_right hi]
      first
      | exact hB.master_eq
      | (fin_cases p <;>
          first | exact hB.eqSw1_zero | exact hB.eqSw1_mid | exact hB.eqSw1_two
                | exact hB.eqSw2_zero | exact hB.eqSw2_mid | exact hB.eqSw2_two)
  | varTop r =>
    dsimp only [nextV]
    cases hv1 : extractAssign G σ r with
    | true => exact (ite_eq_left rfl).symm ▸ of_decide_eq_true hv1
    | false =>
      exact (ite_eq_right (by decide : false ≠ true)).symm ▸
        (hcAllow_varTop G (hv.allow (.varTop r))).resolve_left (of_decide_eq_false hv1)
  | varSpine r j =>
    dsimp only [nextV]
    by_cases h0 : segCount G r = 0
    · rw [dite_eq_left h0]
      have h0ne := zero_ne_spineLast G r
      rcases varDiamond_zero_spec G hv r h0 with ⟨ha, _, h0s, hLs⟩ | ⟨ha, _, hLs, h0s⟩ <;>
        rcases spine_eq_zero_or_last G h0 j with rfl | rfl <;>
        simp only [ha, Bool.false_eq_true, ↓reduceIte, h0ne, h0ne.symm] <;> assumption
    · have hpos := Nat.pos_of_ne_zero h0
      rw [dite_eq_right h0]
      cases hv1 : extractAssign G σ r with
      | true =>
        rw [ite_eq_left rfl]
        have hD := varDiamond_pos_true G hv r hpos hv1
        by_cases hlt : j.val < segCount G r
        · rw [dite_eq_left hlt]
          rcases hD.seg ⟨j.val, hlt⟩ with ⟨hf, hs⟩ | hlr
          · exact (ite_eq_left ((hfwd_eq r ⟨j.val, hlt⟩).1 hf)).symm ▸ hs
          · exact (ite_eq_right fun hu =>
              nomatch hlr.mid_eq.symm.trans ((hfwd_eq r ⟨j.val, hlt⟩).2 hu)).symm ▸ hlr.spine_enter
        · exact (dite_eq_right hlt).symm ▸
            (Fin.ext (by simp only [Fin.val_last]; omega) : j = spineLast r).symm ▸ hD.exit_eq
      | false =>
        rw [ite_eq_right (by decide)]
        have hD := varDiamond_pos_false G hv r hpos hv1
        by_cases hj0 : j.val = 0
        · exact (dite_eq_left hj0).symm ▸ (Fin.ext hj0 : j = 0).symm ▸ hD.exit_eq
        · rw [dite_eq_right hj0]
          simpa only [show spineRight (⟨j.val - 1, by omega⟩ : Fin (segCount G r)) = j from
            Fin.ext (Nat.sub_add_cancel (by omega))] using
              (hD.seg ⟨j.val - 1, by omega⟩).spine_enter
  | varSw r l p =>
    dsimp only [nextV]
    have hpos := Nat.zero_lt_of_lt l.isLt
    by_cases hu : isUsedEdge G (extractActive G σ) (gatedEdge G r l) = true
    · have hsw := varSw_forward_of_mid G hv ((hfwd_eq r l).2 hu)
      fin_cases p <;> simp only [ite_eq_left hu] <;>
        first | exact hsw.zero_eq | exact hsw.mid_eq | exact hsw.two_eq
    · cases hv1 : extractAssign G σ r with
      | true =>
        have hlr := ((varDiamond_pos_true G hv r hpos hv1).seg l).resolve_left fun h =>
          hu ((hfwd_eq r l).1 h.1)
        fin_cases p <;> simp only [ite_eq_right hu] <;>
          first | exact hlr.zero_exit | exact hlr.mid_eq | exact hlr.two_eq
      | false =>
        have hrl := (varDiamond_pos_false G hv r hpos hv1).seg l
        fin_cases p <;> simp only [ite_eq_right hu, ite_eq_right (by decide : false ≠ true)] <;>
          first | exact hrl.zero_exit | exact hrl.mid_eq | exact hrl.two_eq

/-- Every valid Hamiltonian cycle in the switch-gadget graph extracts an active `src → snk` path
of `G`. -/
theorem validCycle_isActivePath {σ : Perm (HCVertex k m (segCount G))} (hv : ValidCycle G σ) :
    G.IsActivePath (extractAssign G σ) (extractActive G σ) :=
  (validCycle_dag_spec G hv).1

/-- Any two valid Hamiltonian cycles with the same extracted Boolean assignment and active internal
vertex set are identical. -/
theorem validCycle_eq_of_extract_eq {σ₁ σ₂ : Perm (HCVertex k m (segCount G))}
    (hv₁ : ValidCycle G σ₁) (hv₂ : ValidCycle G σ₂)
    (hα : extractAssign G σ₁ = extractAssign G σ₂)
    (hS : extractActive G σ₁ = extractActive G σ₂) : σ₁ = σ₂ :=
  Equiv.ext fun x => by
    rw [validCycle_apply_eq_nextV G hv₁ x, validCycle_apply_eq_nextV G hv₂ x, hα, hS]

end CycleAnalysis

end Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget
