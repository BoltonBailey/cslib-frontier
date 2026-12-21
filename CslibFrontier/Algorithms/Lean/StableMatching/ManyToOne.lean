/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.RuralHospitals
import Mathlib.Data.List.MinMax
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Many-to-one Hospitals–Residents markets and Roth's Rural Hospitals Theorem

In the **Hospitals–Residents** (or **college admissions**) model ([GaleShapley1962]; [Roth1986];
[RothSotomayor1990]; see also [SchummerVohra2007], Section 10.4.3, p. 261 for the quota-extension
background), `m` residents indexed by `Fin m` apply to `n` hospitals indexed by `Fin n`, where
hospital `h` can admit up to `I.quota h` residents. Preferences are strict and possibly incomplete
lists (`I.resPref r` and `I.hospPref h`), and hospital preferences over sets of residents are
responsive to their strict ranking of individual residents via individual acceptability, quota
bounds, and pairwise blocking: a resident–hospital pair `(r, h)` blocks a matching `M` when `r`
strictly prefers `h` to its assigned outcome `M.hospital r`, `h` finds `r` acceptable, and either
`h` has an unfilled seat (`(M.residents h).card < I.quota h`) or `h` strictly prefers `r` to some
currently assigned resident `r' ∈ M.residents h`.

Via a computable seat-cloning reduction to `IncompleteInstance` (kept internal to the proofs and
algorithm implementation so all public statements speak purely in terms of `ManyToOneInstance` and
`ManyToOneMatching`), we construct resident-proposing `ManyToOneInstance.deferredAcceptance`, prove
its stability and resident-optimality, and establish **Roth's (1986) Rural Hospitals Theorem**:

1. Every stable matching matches the exact same set of residents
   (`matchedResidents_eq_of_isStable`, `unmatchedResidents_eq_of_isStable`).
2. Every hospital fills the exact same number of positions across all stable matchings
   (`card_residents_eq_of_isStable`).
3. Every hospital that fails to fill its quota in some stable matching is assigned the **exact same
   set of residents** in every stable matching (`residents_eq_of_card_lt_quota`).

## Main definitions

* `Cslib.Algorithms.Lean.StableMatching.ManyToOneInstance`: Hospitals–Residents market with strict,
  possibly incomplete preference lists and hospital quotas.
* `Cslib.Algorithms.Lean.StableMatching.ManyToOneMatching`: assignment
  `hospital : Fin m → Option (Fin n)` with named accessors `residents` and `matchedResidents`.
* `ManyToOneInstance.IsFeasible`, `ManyToOneInstance.IsIndividuallyRational`,
  `ManyToOneInstance.IsBlockingPair`, `ManyToOneInstance.IsStable`: feasibility, acceptability,
  blocking pairs, and stability.
* `ManyToOneInstance.deferredAcceptance`: computable resident-proposing deferred acceptance.

## Main results

* `ManyToOneInstance.isStable_deferredAcceptance`, `ManyToOneInstance.exists_isStable`: existence of
  a stable many-to-one matching ([GaleShapley1962]; [RothSotomayor1990]).
* `ManyToOneInstance.resRank_deferredAcceptance_le_of_isStable`: resident-optimality of resident-
  proposing deferred acceptance ([RothSotomayor1990]).
* `ManyToOneInstance.matchedResidents_eq_of_isStable`,
  `ManyToOneInstance.card_residents_eq_of_isStable`: equal matched residents and hospital headcounts
  across all stable matchings ([Roth1986]; [RothSotomayor1990]).
* `ManyToOneInstance.residents_eq_of_card_lt_quota`: **Rural Hospitals Theorem** ([Roth1986];
  [RothSotomayor1990]): any hospital with unfilled capacity receives the exact same set of residents
  in every stable matching.

## References

* [GaleShapley1962] (primary PDF unverified)
* [Roth1986] (primary PDF unverified)
* [RothSotomayor1990] (primary PDF unverified)
* [SchummerVohra2007], Section 10.4.3, p. 261 (college-admissions quota model background)
-/

public section

namespace Cslib.Algorithms.Lean.StableMatching

/-- A many-to-one **Hospitals–Residents** market with `m` residents (`Fin m`) and `n` hospitals
(`Fin n`). Each agent lists acceptable partners on the other side from most to least preferred, and
hospital `h` has capacity `quota h`. -/
structure ManyToOneInstance (m n : ℕ) where
  /-- Acceptable hospitals for resident `r`, from most to least preferred. -/
  resPref : Fin m → List (Fin n)
  /-- Acceptable residents for hospital `h`, from most to least preferred. -/
  hospPref : Fin n → List (Fin m)
  /-- Maximum number of residents that hospital `h` can admit. -/
  quota : Fin n → ℕ

/-- A many-to-one assignment assigning each resident `r` an optional hospital `M.hospital r`. -/
@[ext]
structure ManyToOneMatching (m n : ℕ) where
  /-- Hospital assigned to resident `r`, or `none` if `r` remains unmatched. -/
  hospital : Fin m → Option (Fin n)

instance {m n : ℕ} : DecidableEq (ManyToOneMatching m n) :=
  fun M M' => decidable_of_iff (M.hospital = M'.hospital)
    ⟨ManyToOneMatching.ext, congrArg ManyToOneMatching.hospital⟩

namespace ManyToOneMatching

variable {m n : ℕ}

/-- Set of residents assigned to hospital `h` under `M`. -/
@[expose] def residents (M : ManyToOneMatching m n) (h : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun r => M.hospital r = some h

/-- Set of residents matched to some hospital under `M`. -/
@[expose] def matchedResidents (M : ManyToOneMatching m n) : Finset (Fin m) :=
  Finset.univ.filter fun r => (M.hospital r).isSome

@[simp] theorem mem_residents {M : ManyToOneMatching m n} {h : Fin n} {r : Fin m} :
    r ∈ M.residents h ↔ M.hospital r = some h := by
  simp [residents]

@[simp] theorem mem_matchedResidents {M : ManyToOneMatching m n} {r : Fin m} :
    r ∈ M.matchedResidents ↔ (M.hospital r).isSome := by
  simp [matchedResidents]

end ManyToOneMatching

namespace ManyToOneInstance

variable {m n : ℕ} (I : ManyToOneInstance m n)

/-! ### Ranks, feasibility, and stability -/

/-- Rank of outcome `o : Option (Fin n)` for resident `r` (`0` is favourite; `none` or an
unacceptable hospital has rank `(I.resPref r).length`). -/
@[expose] def resRank (r : Fin m) (o : Option (Fin n)) : ℕ :=
  match o with
  | some h => (I.resPref r).idxOf h
  | none => (I.resPref r).length

/-- Rank of resident `r` in hospital `h`'s preference list (`(I.hospPref h).length` if
unacceptable). -/
@[expose] def hospRank (h : Fin n) (r : Fin m) : ℕ :=
  (I.hospPref h).idxOf r

@[simp] theorem resRank_some (r : Fin m) (h : Fin n) :
    I.resRank r (some h) = (I.resPref r).idxOf h := rfl

@[simp] theorem resRank_none (r : Fin m) :
    I.resRank r none = (I.resPref r).length := rfl

theorem resRank_le_resRank_none (r : Fin m) (o : Option (Fin n)) :
    I.resRank r o ≤ I.resRank r none :=
  o.rec le_rfl fun _ => List.idxOf_le_length

theorem resRank_some_lt_none_iff (r : Fin m) (h : Fin n) :
    I.resRank r (some h) < I.resRank r none ↔ h ∈ I.resPref r :=
  List.idxOf_lt_length_iff

theorem eq_of_resRank_eq {r : Fin m} {h : Fin n} (hh : h ∈ I.resPref r) {o : Option (Fin n)}
    (heq : I.resRank r (some h) = I.resRank r o) : o = some h :=
  o.rec (fun h0 => absurd ((I.resRank_some_lt_none_iff r h).2 hh) (h0 ▸ lt_irrefl _))
    (fun _ h0 => congrArg some ((List.idxOf_inj hh).1 h0).symm) heq

/-- `M` is feasible when every hospital admits at most its quota of residents. -/
@[expose] def IsFeasible (M : ManyToOneMatching m n) : Prop :=
  ∀ h : Fin n, (M.residents h).card ≤ I.quota h

/-- `M` is individually rational when every assigned pair `(r, h)` is mutually acceptable. -/
@[expose] def IsIndividuallyRational (M : ManyToOneMatching m n) : Prop :=
  ∀ r h, M.hospital r = some h → h ∈ I.resPref r ∧ r ∈ I.hospPref h

/-- Resident `r` and hospital `h` form a **blocking pair** for `M` ([Roth1986];
[RothSotomayor1990]) when `r` strictly prefers `h` to `M.hospital r`, `h` finds `r` acceptable, and
either `h` has an unfilled position or `h` strictly prefers `r` to some resident currently in
`M.residents h`. -/
@[expose] def IsBlockingPair (M : ManyToOneMatching m n) (r : Fin m) (h : Fin n) : Prop :=
  I.resRank r (some h) < I.resRank r (M.hospital r) ∧
  r ∈ I.hospPref h ∧
  ((M.residents h).card < I.quota h ∨ ∃ r' ∈ M.residents h, I.hospRank h r < I.hospRank h r')

/-- `M` is **stable** when it is feasible, individually rational, and admits no blocking pair. -/
@[expose] def IsStable (M : ManyToOneMatching m n) : Prop :=
  I.IsFeasible M ∧ I.IsIndividuallyRational M ∧ ∀ r h, ¬ I.IsBlockingPair M r h

/-- `M` is **resident-optimal** when it is stable and every resident weakly prefers `M.hospital r`
to its outcome in every stable matching. -/
@[expose] def IsResidentOptimal (M : ManyToOneMatching m n) : Prop :=
  I.IsStable M ∧ ∀ M', I.IsStable M' → ∀ r, I.resRank r (M.hospital r) ≤ I.resRank r (M'.hospital r)

instance (M : ManyToOneMatching m n) : Decidable (I.IsFeasible M) :=
  inferInstanceAs (Decidable (∀ _, _))

instance (M : ManyToOneMatching m n) : Decidable (I.IsIndividuallyRational M) :=
  inferInstanceAs (Decidable (∀ _ _, _))

instance (M : ManyToOneMatching m n) (r : Fin m) (h : Fin n) :
    Decidable (I.IsBlockingPair M r h) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (M : ManyToOneMatching m n) : Decidable (I.IsStable M) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ### Seat-cloning reduction to `IncompleteInstance` -/

/-- Maximum hospital quota, computed over `List.finRange n` so kernel reduction is fast. -/
private def maxQuota : ℕ :=
  ((List.finRange n).map I.quota).foldr max 0

private theorem quota_le_maxQuota (h : Fin n) : I.quota h ≤ I.maxQuota :=
  List.le_max_of_le' 0 (List.mem_map_of_mem (f := I.quota) (List.mem_finRange h)) le_rfl

/-- Active cloned seat `j : Fin (I.quota h)` of hospital `h` in `Fin (n * I.maxQuota)`. -/
private def seat (h : Fin n) (j : Fin (I.quota h)) : Fin (n * I.maxQuota) :=
  finProdFinEquiv (h, ⟨j.val, Nat.lt_of_lt_of_le j.isLt (I.quota_le_maxQuota h)⟩)

private theorem seat_symm (h : Fin n) (j : Fin (I.quota h)) :
    finProdFinEquiv.symm (I.seat h j) =
      (h, ⟨j.val, Nat.lt_of_lt_of_le j.isLt (I.quota_le_maxQuota h)⟩) :=
  finProdFinEquiv.symm_apply_apply _

@[local simp] private theorem divNat_seat (h : Fin n) (j : Fin (I.quota h)) :
    (I.seat h j).divNat = h := by
  simpa using congrArg Prod.fst (I.seat_symm h j)

@[local simp] private theorem val_seat_mod (h : Fin n) (j : Fin (I.quota h)) :
    (I.seat h j).val % I.maxQuota = j.val := by
  simpa using congrArg (Fin.val ∘ Prod.snd) (I.seat_symm h j)

private theorem seat_inj_same {h : Fin n} {j₁ j₂ : Fin (I.quota h)}
    (heq : I.seat h j₁ = I.seat h j₂) : j₁ = j₂ :=
  Fin.ext (by simpa using congrArg (fun s => (finProdFinEquiv.symm s).snd.val) heq)

private theorem eq_seat_of_lt_quota (s : Fin (n * I.maxQuota)) {h : Fin n}
    (hfst : (finProdFinEquiv.symm s).fst = h)
    (hk : (finProdFinEquiv.symm s).snd.val < I.quota h) :
    s = I.seat h ⟨(finProdFinEquiv.symm s).snd.val, hk⟩ :=
  finProdFinEquiv.symm.injective <| (I.seat_symm h ⟨_, hk⟩).symm ▸ Prod.ext hfst (Fin.ext rfl)

/-- Ordered list of active seats of hospital `h`. -/
private def seats (h : Fin n) : List (Fin (n * I.maxQuota)) :=
  (List.finRange (I.quota h)).map (I.seat h)

private theorem mem_seats_iff {h : Fin n} {s : Fin (n * I.maxQuota)} :
    s ∈ I.seats h ↔ ∃ j : Fin (I.quota h), I.seat h j = s := by
  simp [seats]

private theorem seat_mem_seats_iff {h a : Fin n} {j : Fin (I.quota h)} :
    I.seat h j ∈ I.seats a ↔ h = a := by
  simp only [mem_seats_iff]
  refine ⟨fun ⟨j', hj'⟩ => by simpa using (congrArg (Prod.fst ∘ finProdFinEquiv.symm) hj').symm,
    fun hEq => hEq ▸ ⟨j, rfl⟩⟩

private theorem idxOf_seats (h : Fin n) (j : Fin (I.quota h)) :
    (I.seats h).idxOf (I.seat h j) = j.val := by
  have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (I.mem_seats_iff.2 ⟨j, rfl⟩))
  simp only [seats, List.getElem_map, List.getElem_finRange] at hget
  exact congrArg Fin.val (I.seat_inj_same hget)

/-- Cloned one-to-one `IncompleteInstance` associated to `I`. -/
private def cloneInstance : IncompleteInstance m (n * I.maxQuota) where
  propPref r := (I.resPref r).flatMap I.seats
  recvPref s :=
    let p := finProdFinEquiv.symm s
    if p.snd.val < I.quota p.fst then I.hospPref p.fst else []

@[local simp] private theorem mem_clone_propPref_iff {r : Fin m} {s : Fin (n * I.maxQuota)} :
    s ∈ I.cloneInstance.propPref r ↔
      (finProdFinEquiv.symm s).fst ∈ I.resPref r ∧
        (finProdFinEquiv.symm s).snd.val < I.quota (finProdFinEquiv.symm s).fst := by
  simp only [cloneInstance, List.mem_flatMap, mem_seats_iff]
  refine ⟨fun ⟨_, hh, j, hr⟩ => hr ▸ by simp [hh, j.isLt],
    fun ⟨hh, hk⟩ => ⟨_, hh, ⟨_, hk⟩, (I.eq_seat_of_lt_quota s rfl hk).symm⟩⟩

@[local simp] private theorem mem_clone_recvPref_iff {s : Fin (n * I.maxQuota)} {r : Fin m} :
    r ∈ I.cloneInstance.recvPref s ↔
      (finProdFinEquiv.symm s).snd.val < I.quota (finProdFinEquiv.symm s).fst ∧
        r ∈ I.hospPref (finProdFinEquiv.symm s).fst := by
  dsimp only [cloneInstance]
  split_ifs with hk <;> simp only [hk, true_and, false_and, List.not_mem_nil]

@[local simp] private theorem clone_recvPref_seat (h : Fin n) (j : Fin (I.quota h)) :
    I.cloneInstance.recvPref (I.seat h j) = I.hospPref h := by
  simp [cloneInstance, j.isLt]

private theorem idxOf_flatMap_seat_lt_iff (L : List (Fin n)) {h₁ h₂ : Fin n}
    (j₁ : Fin (I.quota h₁)) (j₂ : Fin (I.quota h₂)) :
    (L.flatMap I.seats).idxOf (I.seat h₁ j₁) < (L.flatMap I.seats).idxOf (I.seat h₂ j₂) ↔
      L.idxOf h₁ < L.idxOf h₂ ∨ (h₁ = h₂ ∧ h₁ ∈ L ∧ j₁.val < j₂.val) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hstep {h : Fin n} (j : Fin (I.quota h)) :
        (I.seats a ++ L.flatMap I.seats).idxOf (I.seat h j) =
          if a = h then j.val else I.quota a + (L.flatMap I.seats).idxOf (I.seat h j) := by
      split_ifs with ha
      · subst ha
        rw [List.idxOf_append_of_mem (I.seat_mem_seats_iff.2 rfl), I.idxOf_seats]
      · rw [List.idxOf_append_of_notMem (I.seat_mem_seats_iff.not.2 (Ne.symm ha))]
        simp [seats]
    rw [List.flatMap_cons, hstep j₁, hstep j₂, List.idxOf_cons, List.idxOf_cons]
    split_ifs with h1 h2 <;> simp_all [beq_iff_eq, Ne.symm] <;> omega

/-- Project a cloned one-to-one partial matching down to a many-to-one matching. -/
private def projectClone (μ : PartialMatching m (n * I.maxQuota)) : ManyToOneMatching m n where
  hospital r := (μ r).map (fun s => (finProdFinEquiv.symm s).fst)

private theorem matchedResidents_projectClone (μ : PartialMatching m (n * I.maxQuota)) :
    (I.projectClone μ).matchedResidents = PartialMatching.matchedProposers μ :=
  Finset.ext fun _ => by simp [projectClone, PartialMatching.matchedProposers]

private theorem card_residents_projectClone (μ : PartialMatching m (n * I.maxQuota)) (h : Fin n) :
    ((I.projectClone μ).residents h).card =
      ((PartialMatching.matchedReceivers μ).filter
        (fun s => (finProdFinEquiv.symm s).fst = h)).card :=
  (Finset.card_bij
    (fun s hs => (μ.symm s).get (PartialMatching.mem_matchedReceivers.1 (Finset.mem_filter.1 hs).1))
    (fun _ hs => by
      obtain ⟨hm, hf⟩ := Finset.mem_filter.1 hs
      have h' := μ.eq_some_iff.1 (Option.some_get (PartialMatching.mem_matchedReceivers.1 hm)).symm
      simpa [projectClone, h'] using hf)
    (fun _ _ _ _ heq => μ.symm.inj (Option.some_get _).symm (heq.symm ▸ (Option.some_get _).symm))
    fun _ hr => by
      obtain ⟨s, hs, hf⟩ := Option.map_eq_some_iff.1 (ManyToOneMatching.mem_residents.1 hr)
      exact ⟨s, Finset.mem_filter.2 ⟨PartialMatching.mem_matchedReceivers.2
        (by simp [μ.eq_some_iff.2 hs]), hf⟩, by simp [μ.eq_some_iff.2 hs]⟩).symm

private theorem isStable_projectClone {μ : PartialMatching m (n * I.maxQuota)}
    (hμ : I.cloneInstance.IsStable μ) : I.IsStable (I.projectClone μ) := by
  rcases hμ with ⟨hμ_ir, hμ_nb⟩
  have hseat {r s} (hs : μ r = some s) : ∃ h' j, s = I.seat h' j :=
    ⟨_, ⟨_, (I.mem_clone_recvPref_iff.1 (hμ_ir r s hs).2).1⟩, I.eq_seat_of_lt_quota s rfl _⟩
  have hcard_img (h : Fin n) : (Finset.univ.image (I.seat h)).card = I.quota h := by
    simp [Finset.card_image_of_injective _ fun _ _ => I.seat_inj_same]
  refine ⟨fun h => ?_, fun r h hr => ?_, fun r h ⟨hres_lt, hr_hosp, hcap_or⟩ => ?_⟩
  · rw [I.card_residents_projectClone μ h, ← hcard_img h]
    refine Finset.card_le_card fun s hs => ?_
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1
      (PartialMatching.mem_matchedReceivers.1 (Finset.mem_filter.1 hs).1)
    obtain ⟨h', j, rfl⟩ := hseat (μ.eq_some_iff.1 hr)
    exact (by simpa using (Finset.mem_filter.1 hs).2 : h' = h) ▸
      Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact ⟨(I.mem_clone_propPref_iff.1 (hμ_ir r s hs).1).1,
      (I.mem_clone_recvPref_iff.1 (hμ_ir r s hs).2).2⟩
  · have hprop_seat (j : Fin (I.quota h)) :
        I.cloneInstance.propRank r (some (I.seat h j)) < I.cloneInstance.propRank r (μ r) := by
      cases hμr : μ r with
      | none =>
        exact (I.cloneInstance.propRank_some_lt_none_iff r _).2 <| by
          simp [(I.resRank_some_lt_none_iff r h).1
            (lt_of_lt_of_le hres_lt (I.resRank_le_resRank_none r _))]
      | some s' =>
        obtain ⟨h', j', rfl⟩ := hseat hμr
        exact (I.idxOf_flatMap_seat_lt_iff (I.resPref r) j j').2
          (.inl (by simpa [projectClone, hμr] using hres_lt))
    rcases hcap_or with hlt_cap | ⟨r', hr'_mem, hr'_rank⟩
    · rw [I.card_residents_projectClone μ h, ← hcard_img h] at hlt_cap
      obtain ⟨_, hs_img, hs_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_cap
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs_img
      exact hμ_nb r (I.seat h j) ⟨hprop_seat j, by
        simp [show μ.symm (I.seat h j) = none by
          simpa [PartialMatching.mem_matchedReceivers, Option.not_isSome_iff_eq_none] using hs_not,
          List.idxOf_lt_length_iff, hr_hosp]⟩
    · obtain ⟨s, hs, hfst⟩ := Option.map_eq_some_iff.1 (ManyToOneMatching.mem_residents.1 hr'_mem)
      obtain ⟨h', j, rfl⟩ := hseat hs
      obtain rfl : h' = h := by simpa using hfst
      exact hμ_nb r (I.seat h' j) ⟨hprop_seat j, by
        simpa [μ.eq_some_iff.2 hs, hospRank] using hr'_rank⟩

/-! ### Lifting a stable `ManyToOneMatching` to `cloneInstance` -/

/-- Number of residents in `M.residents h` strictly preferred by `h` to `r`. -/
private def hospPos (M : ManyToOneMatching m n) (h : Fin n) (r : Fin m) : ℕ :=
  ((M.residents h).filter fun r' => I.hospRank h r' < I.hospRank h r).card

private theorem hospPos_lt_card {M : ManyToOneMatching m n} {h : Fin n} {r : Fin m}
    (hr : r ∈ M.residents h) : I.hospPos M h r < (M.residents h).card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => by simpa using hsub hr⟩

private theorem hospPos_strictMono {M : ManyToOneMatching m n} {h : Fin n} {r₁ r₂ : Fin m}
    (hr₁ : r₁ ∈ M.residents h) (hlt : I.hospRank h r₁ < I.hospRank h r₂) :
    I.hospPos M h r₁ < I.hospPos M h r₂ :=
  Finset.card_lt_card ⟨Finset.monotone_filter_right _ fun _ _ hx => hx.trans hlt,
    fun hsub => by simpa using hsub (Finset.mem_filter.2 ⟨hr₁, hlt⟩)⟩

private theorem hospPos_injOn {M : ManyToOneMatching m n} (hir : I.IsIndividuallyRational M)
    (h : Fin n) {r₁ r₂ : Fin m} (hr₁ : r₁ ∈ M.residents h) (hr₂ : r₂ ∈ M.residents h)
    (heq : I.hospPos M h r₁ = I.hospPos M h r₂) : r₁ = r₂ :=
  by_contra fun hne => (lt_or_gt_of_ne fun hrk => hne ((List.idxOf_inj
    (hir r₁ h (ManyToOneMatching.mem_residents.1 hr₁)).2).1 hrk)).elim
    (fun hlt => (I.hospPos_strictMono hr₁ hlt).ne heq)
    fun hgt => (I.hospPos_strictMono hr₂ hgt).ne' heq

private theorem exists_hospPos_eq {M : ManyToOneMatching m n} (hir : I.IsIndividuallyRational M)
    (h : Fin n) {k : ℕ} (hk : k < (M.residents h).card) :
    ∃ r' ∈ M.residents h, I.hospPos M h r' = k :=
  Finset.mem_image.1 ((Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun _ hr' => Finset.mem_range.2 (I.hospPos_lt_card hr'))
    (by rw [Finset.card_range,
          Finset.card_image_of_injOn fun _ h₁ _ h₂ => I.hospPos_injOn hir h h₁ h₂])) ▸
    Finset.mem_range.2 hk)

private def liftCloneFun {M : ManyToOneMatching m n} (hfeas : I.IsFeasible M) (r : Fin m) :
    Option (Fin (n * I.maxQuota)) :=
  match hMr : M.hospital r with
  | none => none
  | some h =>
    some (I.seat h ⟨I.hospPos M h r,
      Nat.lt_of_lt_of_le (I.hospPos_lt_card (ManyToOneMatching.mem_residents.2 hMr)) (hfeas h)⟩)

private theorem liftCloneFun_none {M : ManyToOneMatching m n} (hfeas : I.IsFeasible M)
    {r : Fin m} (hMr : M.hospital r = none) :
    I.liftCloneFun hfeas r = none := by
  unfold liftCloneFun
  split <;> simp_all

private theorem liftCloneFun_some {M : ManyToOneMatching m n} (hfeas : I.IsFeasible M)
    {r : Fin m} {h : Fin n} (hMr : M.hospital r = some h) :
    I.liftCloneFun hfeas r =
      some (I.seat h ⟨I.hospPos M h r,
        Nat.lt_of_lt_of_le (I.hospPos_lt_card (ManyToOneMatching.mem_residents.2 hMr))
          (hfeas h)⟩) := by
  unfold liftCloneFun
  split
  · simp_all
  · next hsome =>
    cases hMr.symm.trans hsome
    rfl

private def liftClone {M : ManyToOneMatching m n} (hM : I.IsStable M) :
    PartialMatching m (n * I.maxQuota) :=
  let ⟨hfeas, hir, _⟩ := hM
  PartialMatching.ofInjOn (I.liftCloneFun hfeas) (by
    intro r₁ r₂ s hs₁ hs₂
    cases h₁ : M.hospital r₁ with
    | none => simp [I.liftCloneFun_none hfeas h₁] at hs₁
    | some hA =>
      cases h₂ : M.hospital r₂ with
      | none => simp [I.liftCloneFun_none hfeas h₂] at hs₂
      | some hB =>
        rw [I.liftCloneFun_some hfeas h₁] at hs₁
        rw [I.liftCloneFun_some hfeas h₂] at hs₂
        have hseat := (Option.some_injective _ hs₁).trans (Option.some_injective _ hs₂).symm
        obtain rfl : hA = hB := by
          simpa using congrArg (fun x => (finProdFinEquiv.symm x).fst) hseat
        exact I.hospPos_injOn hir hA (ManyToOneMatching.mem_residents.2 h₁)
          (ManyToOneMatching.mem_residents.2 h₂) (congrArg Fin.val (I.seat_inj_same hseat)))

private theorem projectClone_liftClone {M : ManyToOneMatching m n} (hM : I.IsStable M) :
    I.projectClone (I.liftClone hM) = M := ManyToOneMatching.ext <| funext fun r => by
  cases hMr : M.hospital r with
  | none => simp [projectClone, liftClone, I.liftCloneFun_none hM.1 hMr]
  | some h => simp [projectClone, liftClone, I.liftCloneFun_some hM.1 hMr]

private theorem isStable_liftClone {M : ManyToOneMatching m n} (hM : I.IsStable M) :
    I.cloneInstance.IsStable (I.liftClone hM) := by
  obtain ⟨hfeas, hir, hnb⟩ := hM
  set μ := I.liftClone ⟨hfeas, hir, hnb⟩
  refine ⟨fun r s hs => ?_, fun r s ⟨hp_lt, hr_lt⟩ => ?_⟩
  · cases hMr : M.hospital r with
    | none => simp [μ, liftClone, I.liftCloneFun_none hfeas hMr] at hs
    | some h =>
      obtain rfl := Option.some.inj ((I.liftCloneFun_some hfeas hMr).symm.trans hs)
      simp [(hir r h hMr).1, (hir r h hMr).2,
        (I.hospPos_lt_card (ManyToOneMatching.mem_residents.2 hMr)).trans_le (hfeas h)]
  · obtain ⟨hh_res, hk_lt⟩ := I.mem_clone_propPref_iff.1
      (IncompleteInstance.IsBlockingPair.mem_propPref _ ⟨hp_lt, hr_lt⟩)
    have hr_hosp := (I.mem_clone_recvPref_iff.1
      (IncompleteInstance.IsBlockingPair.mem_recvPref _ ⟨hp_lt, hr_lt⟩)).2
    obtain ⟨h, j, rfl⟩ : ∃ h j, s = I.seat h j := ⟨_, ⟨_, hk_lt⟩, I.eq_seat_of_lt_quota s rfl hk_lt⟩
    simp only [finProdFinEquiv_symm_apply, divNat_seat] at hh_res hr_hosp
    have hres_or : I.resRank r (some h) < I.resRank r (M.hospital r) ∨
        (M.hospital r = some h ∧ j.val < I.hospPos M h r) := by
      cases hMr : M.hospital r with
      | none => exact .inl ((I.resRank_some_lt_none_iff r h).2 hh_res)
      | some h' =>
        rw [show μ r = _ from I.liftCloneFun_some hfeas hMr] at hp_lt
        exact ((I.idxOf_flatMap_seat_lt_iff (I.resPref r) j _).1 hp_lt).imp_right
          fun ⟨heq, _, hlt⟩ => ⟨heq ▸ rfl, heq ▸ hlt⟩
    rcases lt_or_ge j.val (M.residents h).card with hj_lt | hj_ge
    · obtain ⟨r', hr'_mem, hr'_pos⟩ := I.exists_hospPos_eq hir h hj_lt
      have hrk : I.hospRank h r < I.hospRank h r' := by
        simpa [μ.eq_some_iff.2 <| (I.liftCloneFun_some hfeas
          (ManyToOneMatching.mem_residents.1 hr'_mem)).trans
            (congrArg (some ∘ I.seat h) (Fin.ext hr'_pos)), hospRank] using hr_lt
      exact hres_or.elim (fun hlt => hnb r h ⟨hlt, hr_hosp, .inr ⟨r', hr'_mem, hrk⟩⟩)
        fun ⟨hMr_same, hj_lt_pos⟩ => absurd (I.hospPos_strictMono
          (ManyToOneMatching.mem_residents.2 hMr_same) hrk) (by omega)
    · exact hres_or.elim (fun hlt => hnb r h ⟨hlt, hr_hosp, .inl (hj_ge.trans_lt j.isLt)⟩)
        fun ⟨hMr_same, hj_lt_pos⟩ => absurd
          (I.hospPos_lt_card (ManyToOneMatching.mem_residents.2 hMr_same)) (by omega)

/-! ### Resident-proposing deferred acceptance and Roth's Rural Hospitals Theorem -/

/-- Computable resident-proposing **deferred acceptance** for a many-to-one Hospitals–Residents
market ([GaleShapley1962]; [RothSotomayor1990]). -/
def deferredAcceptance : ManyToOneMatching m n :=
  I.projectClone I.cloneInstance.deferredAcceptance

/-- Resident-proposing deferred acceptance produces a stable many-to-one matching
([GaleShapley1962]; [RothSotomayor1990]). -/
theorem isStable_deferredAcceptance : I.IsStable I.deferredAcceptance :=
  I.isStable_projectClone I.cloneInstance.isStable_deferredAcceptance

/-- Every Hospitals–Residents market with strict preferences admits a stable matching. -/
theorem exists_isStable : ∃ M : ManyToOneMatching m n, I.IsStable M :=
  ⟨I.deferredAcceptance, I.isStable_deferredAcceptance⟩

/-- Resident-optimality ([RothSotomayor1990]): every resident weakly prefers its outcome under
`I.deferredAcceptance` to its outcome in any stable matching `M`. -/
theorem resRank_deferredAcceptance_le_of_isStable {M : ManyToOneMatching m n} (hM : I.IsStable M)
    (r : Fin m) : I.resRank r (I.deferredAcceptance.hospital r) ≤ I.resRank r (M.hospital r) := by
  have hda_le :=
    I.cloneInstance.propRank_deferredAcceptance_le_of_isStable (I.isStable_liftClone hM) r
  cases hMr : M.hospital r with
  | none => exact I.resRank_le_resRank_none r _
  | some h₂ =>
    rw [show I.liftClone hM r = _ from I.liftCloneFun_some hM.1 hMr] at hda_le
    cases hdar : I.cloneInstance.deferredAcceptance r with
    | none =>
      exact absurd ((I.cloneInstance.propRank_some_lt_none_iff r _).2 <| by
        simp [(hM.2.1 r h₂ hMr).1,
          (I.hospPos_lt_card (ManyToOneMatching.mem_residents.2 hMr)).trans_le (hM.1 h₂)])
        (hdar ▸ hda_le).not_gt
    | some s₁ =>
      have hk₁ := (I.mem_clone_recvPref_iff.1
        (I.cloneInstance.isIndividuallyRational_deferredAcceptance r s₁ hdar).2).1
      exact le_of_not_gt fun hgt => (hdar ▸ hda_le).not_gt (I.eq_seat_of_lt_quota s₁ rfl hk₁ ▸
        (I.idxOf_flatMap_seat_lt_iff (I.resPref r) _ ⟨_, hk₁⟩).2
          (.inl (by simpa [deferredAcceptance, projectClone, hdar] using hgt)))

theorem isResidentOptimal_deferredAcceptance : I.IsResidentOptimal I.deferredAcceptance :=
  ⟨I.isStable_deferredAcceptance, fun _ hM r => I.resRank_deferredAcceptance_le_of_isStable hM r⟩

/-- **Rural Hospitals Theorem, Part 1** ([Roth1986]; [RothSotomayor1990]): the set of matched
residents is the same across all stable matchings. -/
theorem matchedResidents_eq_of_isStable {M₁ M₂ : ManyToOneMatching m n} (hM₁ : I.IsStable M₁)
    (hM₂ : I.IsStable M₂) : M₁.matchedResidents = M₂.matchedResidents := by
  simpa only [← I.matchedResidents_projectClone, I.projectClone_liftClone hM₁,
    I.projectClone_liftClone hM₂] using I.cloneInstance.matchedProposers_eq_of_isStable
    (I.isStable_liftClone hM₁) (I.isStable_liftClone hM₂)

/-- Equivalent form of `matchedResidents_eq_of_isStable`: the set of unmatched residents is the same
across all stable matchings. -/
theorem unmatchedResidents_eq_of_isStable {M₁ M₂ : ManyToOneMatching m n} (hM₁ : I.IsStable M₁)
    (hM₂ : I.IsStable M₂) : {r | M₁.hospital r = none} = {r | M₂.hospital r = none} :=
  Set.ext fun r => by
    simpa only [Set.mem_ofPred_eq, ManyToOneMatching.mem_matchedResidents, eq_iff_iff,
      Option.isSome_iff_ne_none, ne_eq, not_iff_not] using
      congrArg (r ∈ ·) (I.matchedResidents_eq_of_isStable hM₁ hM₂)

/-- **Rural Hospitals Theorem, Part 2** ([Roth1986]; [RothSotomayor1990]): every hospital fills the
exact same number of positions across all stable matchings. -/
theorem card_residents_eq_of_isStable {M₁ M₂ : ManyToOneMatching m n} (hM₁ : I.IsStable M₁)
    (hM₂ : I.IsStable M₂) (h : Fin n) : (M₁.residents h).card = (M₂.residents h).card := by
  rw [← I.projectClone_liftClone hM₁, ← I.projectClone_liftClone hM₂,
    I.card_residents_projectClone, I.card_residents_projectClone,
    I.cloneInstance.matchedReceivers_eq_of_isStable
      (I.isStable_liftClone hM₁) (I.isStable_liftClone hM₂)]

private theorem deferredAcceptance_residents_eq_of_card_lt_quota {M : ManyToOneMatching m n}
    (hM : I.IsStable M) {h : Fin n} (hlt : (M.residents h).card < I.quota h) :
    I.deferredAcceptance.residents h = M.residents h := by
  refine Finset.eq_of_subset_of_card_le (fun r hr => ManyToOneMatching.mem_residents.2 <|
    by_contra fun hne => ?_) (I.card_residents_eq_of_isStable hM I.isStable_deferredAcceptance h).le
  have hr' := ManyToOneMatching.mem_residents.1 hr
  have hda_ir := I.isStable_deferredAcceptance.2.1 r h hr'
  exact hM.2.2 r h ⟨lt_of_le_of_ne (hr' ▸ I.resRank_deferredAcceptance_le_of_isStable hM r)
    fun heq => hne (I.eq_of_resRank_eq hda_ir.1 heq), hda_ir.2, .inl hlt⟩

/-- **Rural Hospitals Theorem, Part 3** ([Roth1986]; [RothSotomayor1990]): any hospital `h` that
does not fill its quota in some stable matching is assigned the **exact same set of residents** in
every stable matching. -/
theorem residents_eq_of_card_lt_quota {M₁ M₂ : ManyToOneMatching m n} (hM₁ : I.IsStable M₁)
    (hM₂ : I.IsStable M₂) {h : Fin n} (hlt : (M₁.residents h).card < I.quota h) :
    M₁.residents h = M₂.residents h :=
  (I.deferredAcceptance_residents_eq_of_card_lt_quota hM₁ hlt).symm.trans
    (I.deferredAcceptance_residents_eq_of_card_lt_quota hM₂
      (I.card_residents_eq_of_isStable hM₁ hM₂ h ▸ hlt))

end ManyToOneInstance

end Cslib.Algorithms.Lean.StableMatching
