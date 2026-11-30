/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RE
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.SMN
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime

/-!
# Many-One Hardness Form of Rice's Theorem for Multi-Tape Turing Machines

For every nonempty proper subset `𝔸` of the class `{L : Set (List Bool) | IsRE L encBits}` of
recursively enumerable languages over `List Bool`, either the halting problem or its complement
many-one reduces to the index set of multi-tape Turing machine descriptions whose halted language
belongs to `𝔸` (`Turing.MultiTapeTM.rice_manyOne`). Undecidability of every nontrivial semantic
index set follows as an immediate corollary (`Turing.MultiTapeTM.rice_undecidable`).

## Source correspondence

This formalizes Rice's theorem [Rice][Rice1953] following the exposition and two-case many-one
reduction proof of [Odifreddi, Theorem II.2.9, Definitions II.2.8, II.5.18, and
III.2.1][Odifreddi1989] (printed pp. 150–151, 228–229, and 257; author PDF pp. 163–164, 241–242,
and 270):

* **Model and halting-domain convention**: native deterministic binary multi-tape Turing machines
  (`MultiTapeTM`) replace partial recursive functions `φ_e`. The halting domain
  `Turing.MultiTapeTM.langOfDesc w := {x | (decodeDesc w).Halts (x.map eBit)}` plays the role of
  the r.e. set `W_e = dom(φ_e)`, with total description decoding `decodeDesc : List Bool → Desc`
  assigning a machine description to every binary word. `isRE_iff_exists_langOfDesc` verifies that
  the languages `langOfDesc w` are precisely the recursively enumerable sets `IsRE · encBits`.
* **Index set**: `Turing.MultiTapeTM.langPropertySet 𝔸 := {w | langOfDesc w ∈ 𝔸}` corresponds to
  the index set of a class `𝔸` of r.e. sets (Definition II.5.18, pp. 228–229).
* **Halting problem and reduction**: `haltingProblem` on pairs `(w, x)` encoded via
  `encPair encBits encBits` corresponds to `K₀` (Theorem II.2.7, p. 150) rather than the
  self-halting diagonal `K` used in Odifreddi's proof of Theorem II.2.9 (p. 151); note
  `selfHaltingProblem_mappingReducible` already reduces self-halting to `haltingProblem`.
  `MappingReducible (encPair encBits encBits) encBits` corresponds to `≤_m` (Definition III.2.1,
  p. 257), with target machine descriptions encoded as raw bitstrings via `encBits`.
* **Conclusion**: `rice_manyOne` exposes the explicit many-one hardness dichotomy
  `haltingProblem ≤_m langPropertySet 𝔸 ∨ haltingProblemᶜ ≤_m langPropertySet 𝔸` from the two-case
  proof of Theorem II.2.9 (p. 151), according to whether `∅ ∈ 𝔸`; `rice_undecidable` recovers
  undecidability of `langPropertySet 𝔸` (Theorem II.2.9, pp. 150–151).

## Main definitions

* `Turing.MultiTapeTM.langOfDesc`: the language of binary words on which the multi-tape Turing
  machine described by a binary word `w` halts.
* `Turing.MultiTapeTM.langPropertySet`: the index set `{w | langOfDesc w ∈ 𝔸}` for a language
  property `𝔸`.

## Main results

* `Turing.MultiTapeTM.isRE_iff_exists_langOfDesc`: a language over `List Bool` satisfies
  `IsRE L encBits` if and only if `L = langOfDesc w` for some binary word `w`.
* `Turing.MultiTapeTM.rice_manyOne`: every nonempty proper subset `𝔸` of
  `{L : Set (List Bool) | IsRE L encBits}` has either `haltingProblem` or `haltingProblemᶜ`
  mapping-reducible to `langPropertySet 𝔸`.
* `Turing.MultiTapeTM.rice_undecidable`: every nonempty proper subset `𝔸` of
  `{L : Set (List Bool) | IsRE L encBits}` has an undecidable index set `langPropertySet 𝔸`.

## References

* [P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural
  Numbers*][Odifreddi1989]
* [H. G. Rice, *Classes of Recursively Enumerable Sets and Their Decision Problems*][Rice1953]
-/

public section

namespace Turing.MultiTapeTM

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- The language accepted (halted on) by the multi-tape Turing machine described by `w`. -/
def langOfDesc (w : List Bool) : Set (List Bool) :=
  {x | (decodeDesc w).Halts (x.map eBit)}

/-- Membership in `langOfDesc w`. -/
theorem mem_langOfDesc {w x : List Bool} :
    x ∈ langOfDesc w ↔ (decodeDesc w).Halts (x.map eBit) :=
  Iff.rfl

/-- The index set of machine descriptions whose accepted language belongs to `𝔸`. -/
def langPropertySet (𝔸 : Set (Set (List Bool))) : Set (List Bool) :=
  {w | langOfDesc w ∈ 𝔸}

/-- Membership in `langPropertySet 𝔸`. -/
theorem mem_langPropertySet {𝔸 : Set (Set (List Bool))} {w : List Bool} :
    w ∈ langPropertySet 𝔸 ↔ langOfDesc w ∈ 𝔸 :=
  Iff.rfl

section ReductionConstruction

private theorem computableInPolyTime_universal_halted {α : Type} {encIn : α ↪ List Bool}
    {f : α → Desc × List ℕ × ℕ} (hf : ComputableInPolyTime f encIn eInUnary) :
    ComputableInPolyTime (fun a => (universal (f a)).2) encIn encBool :=
  (ComputableInPolyTime.snd (encList encUnary) encBool).comp
    (computableInPolyTime_universal.comp hf)

private theorem exists_machine_halts_iff_exists {α : Type} {encIn : α ↪ List Bool}
    {P : α → ℕ → Bool}
    (hP : ComputableInPolyTime (fun p : α × ℕ => P p.1 p.2) (encPair encIn encUnary) encBool) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      ∀ a, tm.Halts (encIn a) ↔ ∃ t, P a t = true := by
  let encState : Option (α × ℕ) ↪ List Bool := encOption (encPair encIn encUnary)
  let stepSome : Option (α × ℕ) → α × ℕ → Option (α × ℕ) :=
    fun _ p => if P p.1 p.2 then none else some (p.1, p.2 + 1)
  let step : Option (α × ℕ) → Option (α × ℕ)
    | none => none
    | some p => stepSome none p
  have hnext : ComputableInPolyTime (fun p : α × ℕ => (some (p.1, p.2 + 1) : Option (α × ℕ)))
      (encPair encIn encUnary) encState := by
    fun_prop
  have hstep : ComputableInPolyTime step encState encState := by
    have hsome : ComputableInPolyTime (fun p : Option (α × ℕ) × (α × ℕ) => stepSome p.1 p.2)
        (encPair encState (encPair encIn encUnary)) encState :=
      (ComputableInPolyTime.ite hP (.const none) hnext).comp
        (ComputableInPolyTime.snd encState (encPair encIn encUnary))
    exact (ComputableInPolyTime.optionElimWithInput (body := stepSome)
      ComputableInPolyTime.id' (.const none) hsome).of_enc_eq fun s => by cases s <;> rfl
  let init : α → Option (α × ℕ) := fun a => some (a, 0)
  have hinit : ComputableInPolyTime init encIn encState := by
    unfold init
    fun_prop
  have hfin : ComputableInPolyTime (fun _ : Option (α × ℕ) => ([] : List Bool))
      encState encBits := .const []
  obtain ⟨k, State, hfinState, tm, _, _, hterm, hdiv⟩ :=
    exists_partial_iterateWhile hinit hstep hfin
  have hiter_not_done (a : α) : ∀ n : ℕ,
      (∀ t < n, P a t = false) → step^[n] (init a) = some (a, n) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      rw [Function.iterate_succ_apply', ih fun t ht => h t (Nat.lt_succ_of_lt ht)]
      simp [step, stepSome, h n (Nat.lt_succ_self n)]
  refine ⟨k, State, hfinState, tm, fun a => ?_⟩
  by_cases hex : ∃ t, P a t = true
  · classical
    let r := Nat.find hex
    have hr : P a r = true := Nat.find_spec hex
    have hmin : ∀ t < r, P a t ≠ true := fun t ht => Nat.find_min hex ht
    have hiter (n : ℕ) (hn : n ≤ r) : step^[n] (init a) = some (a, n) :=
      hiter_not_done a n fun t ht => Bool.eq_false_iff.mpr (hmin t (lt_of_lt_of_le ht hn))
    have hnil : encState (step^[r + 1] (init a)) = [] := by
      rw [Function.iterate_succ_apply', hiter r le_rfl]
      simp [step, stepSome, hr, encState]
    have hne : ∀ n < r, encState (step^[n + 1] (init a)) ≠ [] := fun n hn => by
      rw [hiter (n + 1) hn]
      simp [encState]
    let l := (encState (some (a, r))).length
    have hl : ∀ n ≤ r, (encState (step^[n] (init a))).length ≤ l := fun n hn => by
      rw [hiter n hn]
      simp only [l, encState, encOption_some, List.length_cons, length_encPair,
        encUnary_apply, List.length_replicate]
      omega
    exact ⟨fun _ => hex, fun _ => (hterm a r l hl hne hnil).1.halts⟩
  · have hne : ∀ n, encState (step^[n + 1] (init a)) ≠ [] := fun n => by
      rw [hiter_not_done a (n + 1) fun t _ => Bool.eq_false_iff.mpr fun ht => hex ⟨t, ht⟩]
      simp [encState]
    exact ⟨fun h => absurd h (hdiv a hne), fun h => absurd h hex⟩

private theorem simulate_snd_mono {d : Desc} {x : List ℕ} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : (simulate d x t₁).2 = true) : (simulate d x t₂).2 = true := by
  have hsim : simulate d x t₁ = ((simulate d x t₁).1, true) := Prod.ext rfl h
  exact congrArg Prod.snd (simulate_eq_of_halted ht hsim)

/-- A language over `List Bool` is recursively enumerable (`IsRE L encBits`) if and only if it is
the halting language `langOfDesc w` of some encoded multi-tape Turing machine description `w`. -/
theorem isRE_iff_exists_langOfDesc {L : Set (List Bool)} :
    IsRE L encBits ↔ ∃ w : List Bool, langOfDesc w = L := by
  constructor
  · rintro ⟨k, State, hfin, tm, htm⟩
    have := Fintype.ofFinite State
    let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
    refine ⟨eDesc (desc eS eBit tm), Set.ext fun x => ?_⟩
    rw [mem_langOfDesc, decodeDesc_eDesc, Desc.halts_desc]
    exact (htm x).symm
  · rintro ⟨w, rfl⟩
    let P : List Bool → ℕ → Bool := fun x t => (universal (decodeDesc w, x.map eBit, t)).2
    have hP : ComputableInPolyTime (fun p : List Bool × ℕ => P p.1 p.2)
        (encPair encBits encUnary) encBool :=
      computableInPolyTime_universal_halted (by fun_prop)
    obtain ⟨k, State, hfin, tm, htm⟩ := exists_machine_halts_iff_exists (P := P) hP
    exact ⟨k, State, hfin, tm, fun x => (htm x).symm⟩

private theorem exists_jointHalt_reduction (w₁ : List Bool) :
    ∃ f : List Bool × List Bool → List Bool,
      IsComputable f (encPair encBits encBits) encBits ∧
      ∀ p : List Bool × List Bool,
        (p ∈ haltingProblem → langOfDesc (f p) = langOfDesc w₁) ∧
        (p ∉ haltingProblem → langOfDesc (f p) = ∅) := by
  let P : ((List Bool × List Bool) × List Bool) → ℕ → Bool := fun q t =>
    (universal (decodeDesc q.1.1, q.1.2.map eBit, t)).2 &&
      (universal (decodeDesc w₁, q.2.map eBit, t)).2
  have h1 : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × ℕ =>
        (universal (decodeDesc q.1.1.1, q.1.1.2.map eBit, q.2)).2)
      (encPair (encPair (encPair encBits encBits) encBits) encUnary) encBool :=
    computableInPolyTime_universal_halted (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × ℕ =>
        (universal (decodeDesc w₁, q.1.2.map eBit, q.2)).2)
      (encPair (encPair (encPair encBits encBits) encBits) encUnary) encBool :=
    computableInPolyTime_universal_halted (by fun_prop)
  obtain ⟨k, State, _, tm, htm⟩ :=
    exists_machine_halts_iff_exists (P := P) (ComputableInPolyTime.bool_and' h1 h2)
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let tmDesc : Desc := desc eS eBit tm
  let f : List Bool × List Bool → List Bool :=
    fun p => eDesc (hardwire tmDesc (frame (encPair encBits encBits p)))
  have hf_pt : ComputableInPolyTime f (encPair encBits encBits) encBits := by
    have hencP : ComputableInPolyTime (encPair encBits encBits)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hcomp : ComputableInPolyTime
        (fun p : List Bool × List Bool => hardwire tmDesc (frame (encPair encBits encBits p)))
        (encPair encBits encBits) eDesc :=
      computableInPolyTime_hardwire.comp
        ((ComputableInPolyTime.const tmDesc).prod (ComputableInPolyTime.frame.comp hencP))
    exact (ComputableInPolyTime.of_eq (encIn := eDesc) (encOut := encBits) fun _ => rfl).comp hcomp
  refine ⟨f, hf_pt.isComputable, fun p => ?_⟩
  have hmem_iff (x : List Bool) :
      x ∈ langOfDesc (f p) ↔ p ∈ haltingProblem ∧ x ∈ langOfDesc w₁ := by
    rw [mem_langOfDesc]
    change (decodeDesc (eDesc (hardwire tmDesc (frame (encPair encBits encBits p))))).Halts
        (x.map eBit) ↔ _
    rw [decodeDesc_eDesc, Desc.halts_hardwire, Desc.halts_desc]
    have heq : frame (encPair encBits encBits p) ++ x =
        encPair (encPair encBits encBits) encBits (p, x) := rfl
    rw [heq, htm (p, x)]
    constructor
    · rintro ⟨t, ht⟩
      simp only [P, Bool.and_eq_true] at ht
      exact ⟨⟨t, ht.1⟩, ⟨t, ht.2⟩⟩
    · rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
      refine ⟨max t₁ t₂, ?_⟩
      simp only [P, Bool.and_eq_true]
      exact ⟨simulate_snd_mono (le_max_left t₁ t₂) ht₁,
        simulate_snd_mono (le_max_right t₁ t₂) ht₂⟩
  exact ⟨fun hp => Set.ext fun x => by simp [hmem_iff, hp],
    fun hp => Set.ext fun x => by simp [hmem_iff, hp]⟩

end ReductionConstruction

/-- **Rice's Theorem (many-one hardness form)**: for every nonempty proper subset `𝔸` of
`{L : Set (List Bool) | IsRE L encBits}`, either `haltingProblem` or `haltingProblemᶜ`
mapping-reduces (under `encPair encBits encBits` and `encBits`) to `{w | langOfDesc w ∈ 𝔸}`
[Odifreddi, Theorem II.2.9 and Definitions II.5.18, III.2.1][Odifreddi1989] [Rice][Rice1953]. -/
theorem rice_manyOne {𝔸 : Set (Set (List Bool))}
    (hsub : 𝔸 ⊆ {L : Set (List Bool) | IsRE L encBits})
    (hne : 𝔸.Nonempty) (hprop : 𝔸 ≠ {L : Set (List Bool) | IsRE L encBits}) :
    MappingReducible (encPair encBits encBits) encBits haltingProblem (langPropertySet 𝔸) ∨
      MappingReducible (encPair encBits encBits) encBits haltingProblemᶜ (langPropertySet 𝔸) := by
  by_cases hempty : (∅ : Set (List Bool)) ∈ 𝔸
  · right
    have hdiff : ({L : Set (List Bool) | IsRE L encBits} \ 𝔸).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      exact hprop (Set.Subset.antisymm hsub h)
    obtain ⟨L₀, hL₀_re, hL₀_not⟩ := hdiff
    obtain ⟨w₀, rfl⟩ := isRE_iff_exists_langOfDesc.mp hL₀_re
    obtain ⟨f, hf, hred⟩ := exists_jointHalt_reduction w₀
    refine ⟨f, hf, fun p => ?_⟩
    rw [Set.mem_compl_iff, mem_langPropertySet]
    by_cases hp : p ∈ haltingProblem
    · rw [(hred p).1 hp]
      simp [hp, hL₀_not]
    · rw [(hred p).2 hp]
      simp [hp, hempty]
  · left
    obtain ⟨L₁, hL₁⟩ := hne
    obtain ⟨w₁, rfl⟩ := isRE_iff_exists_langOfDesc.mp (hsub hL₁)
    obtain ⟨f, hf, hred⟩ := exists_jointHalt_reduction w₁
    refine ⟨f, hf, fun p => ?_⟩
    rw [mem_langPropertySet]
    by_cases hp : p ∈ haltingProblem
    · rw [(hred p).1 hp]
      simp [hp, hL₁]
    · rw [(hred p).2 hp]
      simp [hp, hempty]

/-- **Rice's Theorem (undecidability form)**: for every nonempty proper subset `𝔸` of
`{L : Set (List Bool) | IsRE L encBits}`, the index set `{w | langOfDesc w ∈ 𝔸}` is undecidable
[Odifreddi, Theorem II.2.9 and Definition II.5.18][Odifreddi1989] [Rice][Rice1953]. -/
theorem rice_undecidable {𝔸 : Set (Set (List Bool))}
    (hsub : 𝔸 ⊆ {L : Set (List Bool) | IsRE L encBits})
    (hne : 𝔸.Nonempty) (hprop : 𝔸 ≠ {L : Set (List Bool) | IsRE L encBits}) :
    ¬IsDecidable (langPropertySet 𝔸) encBits := by
  rcases rice_manyOne hsub hne hprop with h | h
  · exact h.not_isDecidable not_isDecidable_haltingProblem
  · exact h.not_isDecidable (mt isDecidable_compl_iff.mp not_isDecidable_haltingProblem)

end Turing.MultiTapeTM
