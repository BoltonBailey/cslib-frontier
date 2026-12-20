/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.LinearMask
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Probability.PMF.UniformImage

/-!
# GF(2) Linear Algebra, Greedy Pairing, and Soundness Bounds for OT-Based `fHCom`

This module provides the elementary GF(2) combinatorics and finite-probability lemmas used by the
unconditional `fotFixedLen → fHCom` UC realization:

* **List-indexed XOR and linear-check algebra** (`xorList`, `linVec`, `dotMain`, `checkVal`):
  connects `UC.xorBits` on committed slot tables with `BitString` dot products and proves exact
  linearity across `listXor` and OT selection.
* **Affine GF(2) solution spaces** (`linSol`, `uniform_linSol_map_add`,
  `uniform_linSol_disintegrate`): exact translation invariance and 1-bit conditioning for the
  zero-error honest-committer (`0 ∉ C`) simulation.
* **Strict majority, greedy pairing, and soundness bounds** (`strictMajorityVec`,
  `exists_disjoint_pairs_of_count_le`, `badChallenges_measure_le`,
  `uniform_affSet_split`, `toOuterMeasure_affSet_match_eq`): proves that
  among `4 * κ` difference vectors either a unique strict-majority vector appears at least
  `2 * κ + 1` times or `κ` pairwise-disjoint differing pairs exist, yielding setup separation error
  `≤ κ * 2⁻¹ ^ κ` and exact `2⁻¹ ^ |S|` guessing probability on untouched uniform coordinates.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HCom.xorList`, `linVec`, `dotMain`, `checkVal`: GF(2) linear opening
  and setup-check evaluations.
* `Cslib.Crypto.Protocols.UC.HCom.linSol`: finite affine GF(2) solution set.
* `Cslib.Crypto.Protocols.UC.HCom.strictMajorityVec`: computable strict-majority finder.

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.linVec_dotProduct_ofList`,
  `Cslib.Crypto.Protocols.UC.HCom.checkVal_select`, `xorList_select`: GF(2) linearity laws.
* `Cslib.Crypto.Protocols.UC.HCom.uniform_linSol_map_add`,
  `Cslib.Crypto.Protocols.UC.HCom.uniform_linSol_disintegrate`: exact affine-space laws.
* `Cslib.Crypto.Protocols.UC.HCom.strictMajorityVec_eq_some_iff`,
  `Cslib.Crypto.Protocols.UC.HCom.exists_disjoint_pairs_of_count_le`,
  `Cslib.Crypto.Protocols.UC.HCom.badChallenges_measure_le`: majority/pairing dichotomy and setup
  soundness.
* `Cslib.Crypto.Protocols.UC.HCom.uniform_affSet_split`,
  `Cslib.Crypto.Protocols.UC.HCom.toOuterMeasure_affSet_match_eq`: lazy coordinate sampling and
  exact guessing probability on untouched coordinates.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open scoped ENNReal

/-! ### List-indexed XOR, linear indicator vectors, and setup-check evaluations -/

/-- XOR of the entries of bit-list `v` at indices `ids` (missing indices default to `false`). -/
@[expose] def xorList (v : List Bool) (ids : List ℕ) : Bool :=
  ids.foldl (fun acc id => acc ^^ v.getD id false) false

private theorem foldl_xorList_init (v : List Bool) (init : Bool) (ids : List ℕ) :
    ids.foldl (fun acc id => acc ^^ v.getD id false) init = (init ^^ xorList v ids) := by
  induction ids generalizing init with
  | nil => simp [xorList]
  | cons id rest ih =>
    simp only [xorList, List.foldl_cons, Bool.false_xor]
    rw [ih, ih (v.getD id false), Bool.xor_assoc]

/-- Unfolding equation for `xorList` on a nonempty index list. -/
@[simp] theorem xorList_cons (v : List Bool) (id : ℕ) (ids : List ℕ) :
    xorList v (id :: ids) = (v.getD id false ^^ xorList v ids) := by
  simp only [xorList, List.foldl_cons, Bool.false_xor]
  exact foldl_xorList_init v (v.getD id false) ids

/-- GF(2) indicator vector of index list `ids` in `BitString c` (coordinate `i` is the parity of
occurrences of `i.val` in `ids`). -/
@[expose] def linVec (c : ℕ) (ids : List ℕ) : BitString c :=
  ids.foldl (fun acc id => if h : id < c then acc + Pi.single ⟨id, h⟩ true else acc) 0

private theorem foldl_linVec_dotProduct {c : ℕ} (f : ℕ → Bool) :
    ∀ (ids : List ℕ) (init : BitString c), (∀ id ∈ ids, id < c) →
      (ids.foldl (fun acc id => if h : id < c then acc + Pi.single ⟨id, h⟩ true else acc) init) ⬝ᵥ
          (fun i : Fin c => f i.val) =
        ids.foldl (fun acc id => acc ^^ f id) (init ⬝ᵥ fun i : Fin c => f i.val)
  | [], _, _ => rfl
  | id :: rest, init, hids => by
    have hid := hids id List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons, dite_eq_left_of_eq_true (eq_true hid),
      foldl_linVec_dotProduct f rest _ fun x hx => hids x (List.mem_cons_of_mem _ hx),
      add_dotProduct, single_dotProduct, Bool.add_eq_xor, Bool.mul_eq_and, Bool.true_and]

/-- Dot product of `linVec c ids` with `ofList c w` equals `xorList w ids` on in-bounds indices. -/
theorem linVec_dotProduct_ofList {c : ℕ} (w : List Bool) {ids : List ℕ}
    (hids : ∀ id ∈ ids, id < c) :
    linVec c ids ⬝ᵥ ofList c w = xorList w ids := by
  rw [show ofList c w = fun i : Fin c => w.getD i.val false from funext fun i => by simp [ofList]]
  simpa only [linVec, xorList, zero_dotProduct, Bool.zero_eq_false] using
    foldl_linVec_dotProduct (w.getD · false) ids 0 hids

/-- Selection linearity for `xorList` over an OT message pair `(m₀, m₁)` at choice bit `δ`. -/
theorem xorList_select {L : ℕ} (m₀ m₁ : List Bool) (δ : Bool) {ids : List ℕ}
    (hids : ∀ id ∈ ids, id < L) :
    xorList (if δ then m₁ else m₀) ids =
      (xorList m₀ ids ^^ (δ && xorList (listXor L [m₀, m₁]) ids)) := by
  rw [← linVec_dotProduct_ofList (listXor L [m₀, m₁]) hids, ofList_listXor_pair, dotProduct_add,
    Bool.add_eq_xor, linVec_dotProduct_ofList _ hids, linVec_dotProduct_ofList _ hids]
  cases δ <;> simp

/-- Dot product of `linVec c ids` with a slot table equals `xorBits` on in-bounds indices. -/
theorem linVec_dotProduct_eq_xorBits {c : ℕ} (bits : ℕ → Option Bool) {ids : List ℕ}
    (hids : ∀ id ∈ ids, id < c) :
    linVec c ids ⬝ᵥ (fun i : Fin c => (bits i.val).getD false) = xorBits bits ids := by
  simpa only [linVec, xorBits, zero_dotProduct, Bool.zero_eq_false] using
    foldl_linVec_dotProduct (fun id => (bits id).getD false) ids 0 hids

/-- Any coordinate outside `ids` has value `false` in `linVec c ids`. -/
theorem linVec_apply_of_notMem {c : ℕ} {ids : List ℕ} {i : Fin c} (hi : i.val ∉ ids) :
    linVec c ids i = false := by
  have hfold (init : BitString c) :
      (ids.foldl (fun acc id => if h : id < c then acc + Pi.single ⟨id, h⟩ true else acc) init) i =
        init i := by
    induction ids generalizing init with
    | nil => rfl
    | cons id rest ih =>
      rw [List.foldl_cons, ih (fun h => hi (List.mem_cons_of_mem _ h))]
      split_ifs with h
      · have hne : i ≠ ⟨id, h⟩ := fun hf => hi (congrArg Fin.val hf ▸ List.mem_cons_self)
        simp [Pi.single_eq_of_ne hne]
      · rfl
  exact hfold 0

/-- Main-coordinate GF(2) dot product of the first `c` bits of `e` and `v`. -/
@[expose] def dotMain (c : ℕ) (e v : List Bool) : Bool :=
  ofList c e ⬝ᵥ ofList c v

/-- Setup linear check evaluation at mask index `t`: `v[c + t] ⊕ (e ⬝ᵥ v|_{< c})`. -/
@[expose] def checkVal (c t : ℕ) (e v : List Bool) : Bool :=
  v.getD (c + t) false ^^ dotMain c e v

/-- Truncation `ofList c` is additive over pairwise `listXor L` whenever `c ≤ L`. -/
theorem ofList_listXor_pair_le {c L : ℕ} (h : c ≤ L) (a b : List Bool) :
    ofList c (listXor L [a, b]) = ofList c a + ofList c b := by
  funext i
  simp only [ofList, Pi.add_apply, Bool.add_eq_xor]
  exact getD_listXor_pair L a b i.val (Nat.lt_of_lt_of_le i.isLt h)

/-- Selection linearity for `checkVal` over an OT message pair `(m₀, m₁)` at choice bit `δ`. -/
theorem checkVal_select {c κ t : ℕ} (ht : t < κ) (e m₀ m₁ : List Bool) (δ : Bool) :
    checkVal c t e (if δ then m₁ else m₀) =
      (checkVal c t e m₀ ^^ (δ && checkVal c t e (listXor (c + κ) [m₀, m₁]))) := by
  cases δ
  · simp
  · simp only [↓reduceIte, Bool.true_and, checkVal, dotMain,
      getD_listXor_pair (c + κ) m₀ m₁ (c + t) (by omega),
      ofList_listXor_pair_le (Nat.le_add_right c κ), dotProduct_add, Bool.add_eq_xor]
    exact (by decide : ∀ a b c d : Bool, (c ^^ d) = ((a ^^ b) ^^ ((a ^^ c) ^^ (b ^^ d)))) _ _ _ _

/-! ### Affine GF(2) solution spaces `linSol` -/

/-- Set of `c`-bit vectors satisfying all GF(2) linear equations `(a, t)` in `eqs`. -/
@[expose] def linSol (c : ℕ) (eqs : List (BitString c × Bool)) : Finset (BitString c) :=
  Finset.univ.filter fun x => eqs.all fun p => p.1 ⬝ᵥ x == p.2

/-- Membership characterization of the affine GF(2) solution set `linSol`. -/
@[simp]
theorem mem_linSol_iff {c : ℕ} {eqs : List (BitString c × Bool)} {x : BitString c} :
    x ∈ linSol c eqs ↔ ∀ p ∈ eqs, p.1 ⬝ᵥ x = p.2 := by
  simp [linSol]

/-- An empty list of linear equations imposes no constraints (`linSol c [] = Finset.univ`). -/
@[simp]
theorem linSol_nil (c : ℕ) : linSol c [] = Finset.univ := by
  ext x; simp

/-- Adding a linear equation `(a, b)` filters `linSol c eqs` by `a ⬝ᵥ x = b`. -/
theorem linSol_cons {c : ℕ} (a : BitString c) (b : Bool) (eqs : List (BitString c × Bool)) :
    linSol c ((a, b) :: eqs) = (linSol c eqs).filter fun x => a ⬝ᵥ x = b := by
  ext x
  simp [and_comm]

private theorem linSol_shift {c : ℕ} (eqs : List (BitString c × Bool)) (y : BitString c) :
    (linSol c eqs).image (· + y) =
      linSol c (eqs.map fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ y))) := by
  ext z
  simp only [Finset.mem_image, mem_linSol_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨x, hx, rfl⟩ p hp
    rw [dotProduct_add, hx p hp, Bool.add_eq_xor]
  · intro hz
    refine ⟨z + y, fun p hp => ?_, BitString.add_cancel_right z y⟩
    rw [dotProduct_add, hz p hp, Bool.add_eq_xor]
    grind

theorem linSol_shift_nonempty {c : ℕ} {eqs : List (BitString c × Bool)}
    (h : (linSol c eqs).Nonempty) (y : BitString c) :
    (linSol c (eqs.map fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ y)))).Nonempty :=
  linSol_shift eqs y ▸ h.image _

theorem uniform_linSol_map_add {c : ℕ} {eqs : List (BitString c × Bool)}
    (h : (linSol c eqs).Nonempty) (y : BitString c) :
    (PMF.uniformOfFinset (linSol c eqs) h).map (· + y) =
      PMF.uniformOfFinset (linSol c (eqs.map fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ y))))
        (linSol_shift_nonempty h y) := by
  rw [Probability.PMF.map_uniformOfFinset_of_injOn _ h (add_left_injective y).injOn]
  congr 1
  exact linSol_shift eqs y

private theorem card_linSol_cons_eq {c : ℕ} {eqs : List (BitString c × Bool)} {a : BitString c}
    (h₀ : (linSol c ((a, false) :: eqs)).Nonempty)
    (h₁ : (linSol c ((a, true) :: eqs)).Nonempty) :
    (linSol c ((a, false) :: eqs)).card = (linSol c ((a, true) :: eqs)).card := by
  obtain ⟨x₀, hx₀⟩ := h₀
  obtain ⟨x₁, hx₁⟩ := h₁
  rw [mem_linSol_iff] at hx₀ hx₁
  have hshift := linSol_shift ((a, false) :: eqs) (x₀ + x₁)
  have hmap : (((a, false) :: eqs).map fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ (x₀ + x₁)))) =
      (a, true) :: eqs := by
    simp only [List.map_cons, dotProduct_add, hx₀ _ List.mem_cons_self, hx₁ _ List.mem_cons_self,
      Bool.add_eq_xor, Bool.false_xor, List.cons.injEq, true_and]
    simpa only [List.map_id] using List.map_congr_left (g := id) fun p hp => by
      simp [hx₀ p (List.mem_cons_of_mem _ hp), hx₁ p (List.mem_cons_of_mem _ hp)]
  rw [hmap] at hshift
  rw [← hshift, Finset.card_image_of_injective _ (add_left_injective _)]

theorem uniform_linSol_disintegrate {c : ℕ} {eqs : List (BitString c × Bool)}
    (h : (linSol c eqs).Nonempty) (a : BitString c)
    (h₀ : (linSol c ((a, false) :: eqs)).Nonempty)
    (h₁ : (linSol c ((a, true) :: eqs)).Nonempty) :
    PMF.uniformOfFinset (linSol c eqs) h =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        PMF.uniformOfFinset (linSol c ((a, bit) :: eqs)) (by cases bit <;> assumption) := by
  have hfib (b : Bool) : ((linSol c eqs).filter fun x => a ⬝ᵥ x = b).card =
      (linSol c ((a, false) :: eqs)).card := by
    rw [← linSol_cons]
    cases b
    · rfl
    · exact (card_linSol_cons_eq h₀ h₁).symm
  simpa only [linSol_cons] using uniformOfFinset_bind_fibers (linSol c eqs) h (fun x => a ⬝ᵥ x)
    (linSol c ((a, false) :: eqs)).card h₀.card_pos hfib

theorem linSol_cons_eq_self_of_empty {c : ℕ} {eqs : List (BitString c × Bool)} {a : BitString c}
    {b : Bool} (hemp : ¬(linSol c ((a, !b) :: eqs)).Nonempty) :
    linSol c ((a, b) :: eqs) = linSol c eqs := by
  ext x
  simp only [linSol_cons, Finset.mem_filter, and_iff_left_iff_imp]
  intro hx
  by_contra hne
  exact hemp ⟨x, linSol_cons a (!b) eqs ▸ Finset.mem_filter.mpr ⟨hx, by grind⟩⟩

/-! ### Strict majority finder and greedy disjoint pairing -/

/-- Computable strict-majority finder over `P : Fin m → α`: returns `some u` if some value `u`
appears strictly more than `m / 2` times (`m < 2 * count u`), and `none` otherwise. -/
@[expose] def strictMajorityVec {m : ℕ} {α : Type} [DecidableEq α] (P : Fin m → α) : Option α :=
  (List.finRange m).findSome? fun j =>
    if m < 2 * (Finset.univ.filter fun i => P i = P j).card then some (P j) else none

private theorem strictMajorityVec_unique {m : ℕ} {α : Type} [DecidableEq α] (P : Fin m → α)
    {u v : α}
    (hu : m < 2 * (Finset.univ.filter fun i => P i = u).card)
    (hv : m < 2 * (Finset.univ.filter fun i => P i = v).card) : u = v := by
  by_contra hne
  have hdisj : Disjoint (Finset.univ.filter fun i => P i = u)
      (Finset.univ.filter fun i => P i = v) :=
    Finset.disjoint_left.mpr fun i h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hle : ((Finset.univ.filter fun i => P i = u) ∪
      (Finset.univ.filter fun i => P i = v)).card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

theorem strictMajorityVec_eq_some_iff {m : ℕ} {α : Type} [DecidableEq α] (P : Fin m → α) (u : α) :
    strictMajorityVec P = some u ↔ m < 2 * (Finset.univ.filter fun i => P i = u).card := by
  have hfwd {v : α} (h : strictMajorityVec P = some v) :
      m < 2 * (Finset.univ.filter fun i => P i = v).card := by
    rw [strictMajorityVec, List.findSome?_eq_some_iff] at h
    rcases h with ⟨_, j, _, _, hcond, _⟩
    split_ifs at hcond with hlt
    cases hcond
    exact hlt
  refine ⟨hfwd, fun hu => ?_⟩
  cases hm : strictMajorityVec P with
  | none =>
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i => P i = u).card)
    rw [strictMajorityVec, List.findSome?_eq_none_iff] at hm
    have hj' := hm j (List.mem_finRange j)
    simp [(Finset.mem_filter.mp hj).2, hu] at hj'
  | some v => exact congrArg some (strictMajorityVec_unique P (hfwd hm) hu)

theorem strictMajorityVec_eq_none_iff {m : ℕ} {α : Type} [DecidableEq α] (P : Fin m → α) :
    strictMajorityVec P = none ↔ ∀ u, 2 * (Finset.univ.filter fun i => P i = u).card ≤ m := by
  simp [Option.eq_none_iff_forall_ne_some, strictMajorityVec_eq_some_iff]

private theorem greedy_disjoint_pairs {m : ℕ} {α : Type} [DecidableEq α] (P : Fin m → α)
    (k : ℕ) (hk : 2 * k ≤ m)
    (hcount : ∀ u, (Finset.univ.filter fun i => P i = u).card ≤ m - 2 * k) :
    ∀ r ≤ k, ∃ f : Fin r × Bool → Fin m,
      (∀ i, P (f (i, false)) ≠ P (f (i, true))) ∧ Function.Injective f
  | 0, _ => ⟨fun ⟨i, _⟩ => Fin.elim0 i, fun i => Fin.elim0 i, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | r + 1, hr => by
    obtain ⟨f, hdiff, hinj⟩ := greedy_disjoint_pairs P k hk hcount r (Nat.le_of_succ_le hr)
    let S : Finset (Fin m) := Finset.univ.image f
    let R : Finset (Fin m) := Finset.univ \ S
    have hRcard : R.card = m - 2 * r := by
      simp [R, S, Finset.card_sdiff, Finset.card_image_of_injective _ hinj, Nat.mul_comm]
    obtain ⟨a, haR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hexB : ∃ b ∈ R, P b ≠ P a := by
      by_contra! hall
      have hle := Finset.card_le_card (s := R) (t := Finset.univ.filter fun i => P i = P a)
        fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, hall b hb⟩
      have := hcount (P a)
      omega
    obtain ⟨b, hbR, hPba⟩ := hexB
    have hnotS {x} (hx : x ∈ R) (p) : f p ≠ x := fun hp =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
    refine ⟨fun p => Fin.lastCases (if p.2 then b else a) (fun j => f (j, p.2)) p.1,
      fun i => Fin.lastCases (by simpa using hPba.symm) (by simpa using hdiff) i, ?_⟩
    rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ hEq
    cases i₁ using Fin.lastCases <;> cases i₂ using Fin.lastCases
    · cases c₁ <;> cases c₂ <;> simp_all [show a ≠ b from fun h => hPba (h ▸ rfl), Ne.symm]
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
      cases c₁ <;> [exact (hnotS haR _ hEq.symm).elim; exact (hnotS hbR _ hEq.symm).elim]
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
      cases c₂ <;> [exact (hnotS haR _ hEq).elim; exact (hnotS hbR _ hEq).elim]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj (by simpa using hEq))
      rfl

/-- **Greedy disjoint pairing:** among `4 * κ` vectors with no strict majority (`count u ≤ 2 * κ`
for every `u`), there exist `κ` pairwise-disjoint pairs `(a r, b r)` with `P (a r) ≠ P (b r)`. -/
theorem exists_disjoint_pairs_of_count_le {κ : ℕ} {α : Type} [DecidableEq α]
    (P : Fin (4 * κ) → α)
    (hcount : ∀ u, (Finset.univ.filter fun i => P i = u).card ≤ 2 * κ) :
    ∃ a b : Fin κ → Fin (4 * κ),
      (∀ r, P (a r) ≠ P (b r)) ∧
      Function.Injective fun p : Fin κ × Bool => if p.2 then b p.1 else a p.1 := by
  obtain ⟨f, hdiff, hinj⟩ := greedy_disjoint_pairs P κ (by omega)
    (fun u => (hcount u).trans (by omega)) κ le_rfl
  refine ⟨fun r => f (r, false), fun r => f (r, true), hdiff, ?_⟩
  convert hinj using 1
  funext ⟨r, b⟩
  cases b <;> rfl

/-! ### Setup challenge separation bound (`≤ κ * 2⁻¹ ^ κ`) -/

private theorem ennreal_pow_two_mul_inv {a b : ℕ} (h : a ≤ b) :
    ((2 ^ a : ℕ) : ℝ≥0∞) * ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ ^ (b - a) := by
  conv_lhs => rw [show b = (b - a) + a by omega, pow_add]
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by simp))),
    mul_left_comm, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by simp)),
    mul_one, ENNReal.inv_pow]

private theorem card_dotProduct_eq_bit {d : ℕ} {w : Fin d → Bool} (hw : w ≠ 0) (b : Bool) :
    (Finset.univ.filter fun x : Fin d → Bool => x ⬝ᵥ w = b).card = 2 ^ (d - 1) := by
  obtain ⟨j, hj⟩ : ∃ j, w j = true := by
    by_contra h
    simp only [not_exists, Bool.not_eq_true] at h
    exact hw (funext h)
  simpa [Cslib.BitString.dotProduct_eq_parityOn, Fintype.card_fin] using
    Cslib.card_filter_parityOn_eq ⟨j, by simpa using hj⟩ b

private theorem measure_unseparated_pair {κ c : ℕ} {u v : BitString c} (huv : u ≠ v)
    (mDiff : Fin κ → Bool) :
    (PMF.uniformOfFintype (Fin κ → BitString c)).toOuterMeasure
        { es | ∀ t : Fin κ, (mDiff t ^^ (es t ⬝ᵥ u)) = (es t ⬝ᵥ v) } =
      (2 : ℝ≥0∞)⁻¹ ^ κ := by
  have hw : u + v ≠ 0 := fun h => huv (by rw [← BitString.add_cancel_right u v, h, zero_add])
  have hcpos : 1 ≤ c := Nat.pos_of_ne_zero fun h => by
    subst h
    exact hw (Subsingleton.elim _ _)
  have hpi : (Finset.univ.filter fun es : Fin κ → BitString c =>
        ∀ t : Fin κ, (mDiff t ^^ (es t ⬝ᵥ u)) = (es t ⬝ᵥ v)) =
      Fintype.piFinset fun t : Fin κ =>
        Finset.univ.filter fun e : BitString c => e ⬝ᵥ (u + v) = mDiff t := by
    ext es
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun t => ?_
    rw [dotProduct_add, Bool.add_eq_xor]
    exact (by decide : ∀ x y z : Bool, (x ^^ y) = z ↔ (y ^^ z) = x) _ _ _
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_ofPred_eq, hpi, Fintype.card_piFinset,
    Finset.prod_congr rfl fun t _ => card_dotProduct_eq_bit hw (mDiff t), Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
  simpa [Nat.mul_sub_right_distrib, Nat.sub_sub_self (Nat.le_mul_of_pos_left κ hcpos)] using
    ennreal_pow_two_mul_inv (Nat.mul_le_mul_right κ (Nat.sub_le c 1))

/-- **Setup challenge separation bound:** for `κ` differing pairs `(a r, b r)` and arbitrary mask
differences `maskDiff`, the probability that `κ` independent uniform challenges `es` fail to
separate some pair is at most `κ * 2⁻¹ ^ κ`. -/
theorem badChallenges_measure_le {κ c : ℕ} (P : Fin (4 * κ) → BitString c)
    (maskDiff : Fin (4 * κ) → Fin κ → Bool) (a b : Fin κ → Fin (4 * κ))
    (hdiff : ∀ r, P (a r) ≠ P (b r)) :
    (PMF.uniformOfFintype (Fin κ → BitString c)).toOuterMeasure
        { es | ∃ r : Fin κ, ∀ t : Fin κ,
          (maskDiff (a r) t ^^ (es t ⬝ᵥ P (a r))) = (maskDiff (b r) t ^^ (es t ⬝ᵥ P (b r))) } ≤
      (κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
  let Bad (r : Fin κ) : Set (Fin κ → BitString c) :=
    { es | ∀ t : Fin κ,
      ((maskDiff (a r) t ^^ maskDiff (b r) t) ^^ (es t ⬝ᵥ P (a r))) = (es t ⬝ᵥ P (b r)) }
  have hEq : { es : Fin κ → BitString c | ∃ r : Fin κ, ∀ t : Fin κ,
      (maskDiff (a r) t ^^ (es t ⬝ᵥ P (a r))) = (maskDiff (b r) t ^^ (es t ⬝ᵥ P (b r))) } =
      ⋃ r : Fin κ, Bad r := by
    ext es
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Bad]
    exact exists_congr fun r => forall_congr' fun t =>
      (by decide : ∀ w x y z : Bool, (w ^^ y) = (x ^^ z) ↔ ((w ^^ x) ^^ y) = z) _ _ _ _
  rw [hEq]
  calc (PMF.uniformOfFintype (Fin κ → BitString c)).toOuterMeasure (⋃ r : Fin κ, Bad r)
      ≤ ∑ r : Fin κ, (PMF.uniformOfFintype (Fin κ → BitString c)).toOuterMeasure (Bad r) := by
        simpa [tsum_fintype] using
          MeasureTheory.measure_iUnion_le (μ := (PMF.uniformOfFintype _).toOuterMeasure) Bad
    _ = (κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
        rw [Finset.sum_congr rfl fun r _ => measure_unseparated_pair (hdiff r) _]
        simp

/-! ### Lazy coordinate splitting and exact guessing probability on `affSet` -/

/-- Membership characterization of the coordinate-fixed affine set `affSet K known`. -/
theorem mem_affSet_iff {m : ℕ} {K : Finset (Fin m)} {known Δ : BitString m} :
    Δ ∈ affSet K known ↔ ∀ j ∈ K, Δ j = known j := by
  simp [affSet]

private theorem card_affSet {m : ℕ} (K : Finset (Fin m)) (known : BitString m) :
    (affSet K known).card = 2 ^ (m - K.card) := by
  have hpi : affSet K known = Fintype.piFinset fun j : Fin m =>
      if j ∈ K then {known j} else Finset.univ := by
    ext Δ
    simp only [mem_affSet_iff, Fintype.mem_piFinset]
    grind
  rw [hpi, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ, Fintype.card_bool,
    Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin]

/-- Exact probability `2⁻¹ ^ |S|` that a uniform vector conditioned on `affSet K known` matches a
fixed `target` on a disjoint coordinate set `S`. -/
theorem toOuterMeasure_affSet_match_eq {m : ℕ} {K S : Finset (Fin m)} (hdisj : Disjoint K S)
    (known target : BitString m) :
    (PMF.uniformOfFinset (affSet K known) (affSet_nonempty K known)).toOuterMeasure
        { Δ | ∀ j ∈ S, Δ j = target j } =
      (2 : ℝ≥0∞)⁻¹ ^ S.card := by
  classical
  let combined : BitString m := fun j => if j ∈ K then known j else target j
  have hfilt : (affSet K known).filter (· ∈ { Δ : BitString m | ∀ j ∈ S, Δ j = target j }) =
      affSet (K ∪ S) combined := by
    ext Δ
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, mem_affSet_iff, Finset.mem_union, combined]
    have hnd := Finset.disjoint_right.mp hdisj
    grind
  rw [Probability.PMF.toOuterMeasure_uniformOfFinset, hfilt, card_affSet, card_affSet,
    Finset.card_union_of_disjoint hdisj]
  have hle : K.card + S.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  rw [ennreal_pow_two_mul_inv (by omega),
    show m - K.card - (m - (K.card + S.card)) = S.card by omega]

/-- Split uniform sampling on `affSet K known` by first sampling fresh uniform `w` to fix
coordinates in `S`, then sampling uniformly on `affSet (K ∪ S) ...`. -/
theorem uniform_affSet_split {m : ℕ} {K S : Finset (Fin m)} (known : BitString m) :
    PMF.uniformOfFinset (affSet K known) (affSet_nonempty K known) =
      (PMF.uniformOfFintype (BitString m)).bind fun w =>
        PMF.uniformOfFinset (affSet (K ∪ S) (fun j => if j ∈ K then known j else w j))
          (affSet_nonempty _ _) := by
  induction S using Finset.induction_on with
  | empty =>
    have haff (w : BitString m) :
        affSet K (fun j => if j ∈ K then known j else w j) = affSet K known := by
      ext Δ
      simp only [mem_affSet_iff]
      grind
    simp only [Finset.union_empty, haff]
    exact (PMF.bind_const _ _).symm
  | @insert a S ha ih =>
    by_cases haK : a ∈ K
    · simpa only [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left S haK)] using
        ih
    · have haKS : a ∉ K ∪ S := by simp [haK, ha]
      rw [ih]
      refine Eq.trans ?_ (Probability.PMF.bind_uniformOfFintype_update a _).symm
      rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
      simp only [uniform_affSet_eq_bind_insert haKS, Finset.union_insert]
      refine congrArg _ (funext fun w => congrArg _ (funext fun bit => ?_))
      congr 2
      funext j
      grind [Function.update_self, Function.update_of_ne]

end Cslib.Crypto.Protocols.UC.HCom
