/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Resolution.Space
public import Cslib.Foundations.Semantics.LTS.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Support

/-!
# Monomial space of polynomial calculus and PCR refutations

A **configuration-style polynomial calculus refutation** keeps a finite set of polynomials in
memory and updates it one step at a time [AlekhnovichBenSassonRazborovWigderson2002]
[BonacinaGalesi2015] [GalesiKolodziejczykThapen2025]:

* *axiom download*: an input polynomial from `F` is added;
* *linear combination*: `C a * p + C b * q` is added for two polynomials `p, q` in memory;
* *variable multiplication*: `X v * p` is added for a polynomial `p` in memory;
* *erasure*: a polynomial is removed from memory.

These are the moves (`Cslib.Logic.PL.PC.ConfigMove`) of labelled transition systems on finite sets
of polynomials. Two standard monomial-space measures of a configuration `M` are defined:

* **distinct-monomial space** `Cslib.Logic.PL.PC.monomialSpace M`, counting the cardinality of the
  union of supports `M.biUnion MvPolynomial.support` (the monomial-space measure introduced by
  [AlekhnovichBenSassonRazborovWigderson2002] and used in [BonacinaGalesi2015] and
  [GalesiKolodziejczykThapen2025]);
* **total monomial space** `Cslib.Logic.PL.PC.totalMonomialSpace M`, summing `p.support.card` over
  `p ∈ M` (counting monomials with multiplicity across polynomials in memory, as in the refined
  measure discussed in [GalesiKolodziejczykThapen2025]).

Distinct-monomial space is always bounded above by total monomial space
(`Cslib.Logic.PL.PC.monomialSpace_le_totalMonomialSpace`), so upper bounds in total monomial space
imply upper bounds in distinct-monomial space
(`Cslib.Logic.PL.PC.RefutableInTotalSpace.refutableInSpace`) and lower bounds in distinct-monomial
space imply lower bounds in total monomial space.

Every reachable configuration consists of polynomials vanishing at every common zero of the input
system, giving soundness over any nontrivial commutative semiring
(`Cslib.Logic.PL.PC.RefutableInSpace.exists_eval_ne_zero`,
`Cslib.Logic.PL.CNF.not_satisfiable_of_pcr_refutableInSpace`). Replaying a size-`s` proof without
erasures yields a refutation in total monomial space at most `s`
(`Cslib.Logic.PL.PC.RefutableInSize.refutableInTotalSpace`). Finally, simulating each resolution
step in the twin-variable encoding `CNF.toPCRPolys` with immediate erasure of intermediate
polynomials gives a constant-overhead simulation of resolution clause space by PCR total monomial
space (`Cslib.Logic.PL.CNF.RefutableInSpace.pcr_refutableInTotalSpace`,
`Cslib.Logic.PL.CNF.RefutableInSpace.pcr_refutableInSpace`), realizing the space simulation of
[AlekhnovichBenSassonRazborovWigderson2002] with explicit additive overhead `8`.

## Main definitions

* `Cslib.Logic.PL.PC.ConfigMove`, `Cslib.Logic.PL.PC.ConfigStep`: configuration-style PC moves and
  their step relation.
* `Cslib.Logic.PL.PC.monomials`, `Cslib.Logic.PL.PC.monomialSpace`,
  `Cslib.Logic.PL.PC.totalMonomialSpace`: distinct-monomial and total-monomial configuration space.
* `Cslib.Logic.PL.PC.configLTS`, `Cslib.Logic.PL.PC.totalConfigLTS`: bounded-space PC as cslib
  labelled transition systems.
* `Cslib.Logic.PL.PC.RefutableInSpace`, `Cslib.Logic.PL.PC.RefutableInTotalSpace`: refutability in
  distinct-monomial and total-monomial space `s`.

## Main results

* `Cslib.Logic.PL.PC.monomialSpace_le_totalMonomialSpace`,
  `Cslib.Logic.PL.PC.RefutableInTotalSpace.refutableInSpace`: distinct-monomial space is at most
  total monomial space.
* `Cslib.Logic.PL.PC.RefutableInSpace.exists_eval_ne_zero`,
  `Cslib.Logic.PL.CNF.not_satisfiable_of_pcr_refutableInSpace`: soundness.
* `Cslib.Logic.PL.PC.RefutableInSize.refutableInTotalSpace`,
  `Cslib.Logic.PL.PC.RefutableInSize.refutableInSpace`: monomial space is at most proof size.
* `Cslib.Logic.PL.CNF.RefutableInSpace.pcr_refutableInTotalSpace`,
  `Cslib.Logic.PL.CNF.RefutableInSpace.pcr_refutableInSpace`: resolution refutations in clause
  space `s` translate to PCR refutations in monomial space `s + 8`.

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space complexity in propositional
  calculus*][AlekhnovichBenSassonRazborovWigderson2002]
* [I. Bonacina, N. Galesi, *A framework for space complexity in algebraic proof
  systems*][BonacinaGalesi2015]
* [N. Galesi, L. A. Kołodziejczyk, N. Thapen, *Polynomial calculus space and resolution
  width*][GalesiKolodziejczykThapen2025]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial

namespace PC

section CommSemiring

variable {V R : Type*} [CommSemiring R]

/-- A move of a configuration-style Polynomial Calculus refutation: download an input polynomial,
take a scalar linear combination of two polynomials in memory, multiply a polynomial in memory by
a variable, or erase a polynomial from memory. -/
inductive ConfigMove (V R : Type*) [CommSemiring R] where
  /-- Axiom download. -/
  | download (p : MvPolynomial V R)
  /-- Scalar linear combination `C a * p + C b * q`. -/
  | linear (a b : R) (p q : MvPolynomial V R)
  /-- Variable multiplication `X v * p`. -/
  | mulVar (v : V) (p : MvPolynomial V R)
  /-- Erasure from memory. -/
  | erase (p : MvPolynomial V R)

/-- The step relation of a **configuration-style Polynomial Calculus refutation** from `F`:
download an input polynomial, add a scalar linear combination of two polynomials in memory, add a
variable multiple of a polynomial in memory, or erase a polynomial. Membership conditions are
stated extensionally so the step relation is independent of `DecidableEq` instances. -/
inductive ConfigStep (F : List (MvPolynomial V R)) :
    Finset (MvPolynomial V R) → ConfigMove V R → Finset (MvPolynomial V R) → Prop
  /-- Axiom download: add an input polynomial of `F`. -/
  | download {M M' : Finset (MvPolynomial V R)} {p : MvPolynomial V R} (hp : p ∈ F)
      (hM' : ∀ x, x ∈ M' ↔ x = p ∨ x ∈ M) :
      ConfigStep F M (.download p) M'
  /-- Linear combination: add `C a * p + C b * q` for `p, q ∈ M`. -/
  | linear {M M' : Finset (MvPolynomial V R)} {p q : MvPolynomial V R} (a b : R)
      (hp : p ∈ M) (hq : q ∈ M) (hM' : ∀ x, x ∈ M' ↔ x = C a * p + C b * q ∨ x ∈ M) :
      ConfigStep F M (.linear a b p q) M'
  /-- Variable multiplication: add `X v * p` for `p ∈ M`. -/
  | mulVar {M M' : Finset (MvPolynomial V R)} {p : MvPolynomial V R} (v : V) (hp : p ∈ M)
      (hM' : ∀ x, x ∈ M' ↔ x = X v * p ∨ x ∈ M) :
      ConfigStep F M (.mulVar v p) M'
  /-- Erasure: remove a polynomial from memory. -/
  | erase {M M' : Finset (MvPolynomial V R)} (p : MvPolynomial V R)
      (hM' : ∀ x, x ∈ M' ↔ x ≠ p ∧ x ∈ M) :
      ConfigStep F M (.erase p) M'

/-- The finite set of distinct monomials supported by polynomials in a configuration `M`. -/
noncomputable def monomials (M : Finset (MvPolynomial V R)) : Finset (V →₀ ℕ) :=
  open Classical in M.biUnion MvPolynomial.support

/-- Membership in `monomials M`: a monomial occurs in the support of some polynomial in `M`. -/
theorem mem_monomials {M : Finset (MvPolynomial V R)} {μ : V →₀ ℕ} :
    μ ∈ monomials M ↔ ∃ p ∈ M, μ ∈ p.support :=
  open Classical in Finset.mem_biUnion

/-- The **distinct-monomial space** of a configuration `M`: the number of distinct monomials
appearing with nonzero coefficient in polynomials of `M`. -/
noncomputable def monomialSpace (M : Finset (MvPolynomial V R)) : ℕ :=
  (monomials M).card

/-- Distinct-monomial space equals the cardinality of `monomials M`. -/
theorem monomialSpace_eq_card (M : Finset (MvPolynomial V R)) :
    monomialSpace M = (monomials M).card := by rfl

/-- The **total monomial space** of a configuration `M`: the sum of support sizes across the
polynomials in `M`, counting monomials with multiplicity across distinct lines. -/
@[expose] def totalMonomialSpace (M : Finset (MvPolynomial V R)) : ℕ :=
  ∑ p ∈ M, p.support.card

/-- Distinct-monomial space is bounded above by total monomial space. -/
theorem monomialSpace_le_totalMonomialSpace (M : Finset (MvPolynomial V R)) :
    monomialSpace M ≤ totalMonomialSpace M :=
  open Classical in Finset.card_biUnion_le

/-- The empty configuration has distinct-monomial space `0`. -/
@[simp] theorem monomialSpace_empty : monomialSpace (∅ : Finset (MvPolynomial V R)) = 0 := by
  simp [monomialSpace, monomials]

/-- The empty configuration has total monomial space `0`. -/
@[simp] theorem totalMonomialSpace_empty :
    totalMonomialSpace (∅ : Finset (MvPolynomial V R)) = 0 := by
  simp [totalMonomialSpace]

/-- Distinct-monomial space is monotone under configuration inclusion. -/
theorem monomialSpace_mono {M N : Finset (MvPolynomial V R)} (h : M ⊆ N) :
    monomialSpace M ≤ monomialSpace N :=
  open Classical in Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ h)

/-- Total monomial space is monotone under configuration inclusion. -/
theorem totalMonomialSpace_mono {M N : Finset (MvPolynomial V R)} (h : M ⊆ N) :
    totalMonomialSpace M ≤ totalMonomialSpace N :=
  Finset.sum_le_sum_of_subset h

/-- Configuration-style Polynomial Calculus from `F` in distinct-monomial space at most `s`, as a
labelled transition system. -/
@[expose] noncomputable def configLTS (F : List (MvPolynomial V R)) (s : ℕ) :
    LTS (Finset (MvPolynomial V R)) (ConfigMove V R) where
  Tr M m M' := ConfigStep F M m M' ∧ monomialSpace M' ≤ s

/-- Configuration-style Polynomial Calculus from `F` in total monomial space at most `s`, as a
labelled transition system. -/
@[expose] noncomputable def totalConfigLTS (F : List (MvPolynomial V R)) (s : ℕ) :
    LTS (Finset (MvPolynomial V R)) (ConfigMove V R) where
  Tr M m M' := ConfigStep F M m M' ∧ totalMonomialSpace M' ≤ s

/-- `F` is **refutable in distinct-monomial space `s`**: some sequence of moves leads from the
empty configuration to one containing `1`, through configurations of at most `s` distinct
monomials. -/
@[expose] def RefutableInSpace (F : List (MvPolynomial V R)) (s : ℕ) : Prop :=
  ∃ (ms : List (ConfigMove V R)) (M : Finset (MvPolynomial V R)),
    (configLTS F s).MTr ∅ ms M ∧ (1 : MvPolynomial V R) ∈ M

/-- `F` is **refutable in total monomial space `s`**: some sequence of moves leads from the empty
configuration to one containing `1`, through configurations of total monomial space at most `s`. -/
@[expose] def RefutableInTotalSpace (F : List (MvPolynomial V R)) (s : ℕ) : Prop :=
  ∃ (ms : List (ConfigMove V R)) (M : Finset (MvPolynomial V R)),
    (totalConfigLTS F s).MTr ∅ ms M ∧ (1 : MvPolynomial V R) ∈ M

variable {F : List (MvPolynomial V R)} {s t : ℕ}

private theorem mTr_exists_trans {L : LTS (Finset (MvPolynomial V R)) (ConfigMove V R)}
    {A B C : Finset (MvPolynomial V R)}
    (h₁ : ∃ ms, L.MTr A ms B) (h₂ : ∃ ms, L.MTr B ms C) : ∃ ms, L.MTr A ms C :=
  h₁.elim fun _ h₁ => h₂.elim fun _ h₂ => ⟨_, h₁.comp _ h₂⟩

private theorem mTr_mono_of_tr {L₁ L₂ : LTS (Finset (MvPolynomial V R)) (ConfigMove V R)}
    {M M' : Finset (MvPolynomial V R)} {ms : List (ConfigMove V R)}
    (hrun : L₁.MTr M ms M') (h : ∀ M m M', L₁.Tr M m M' → L₂.Tr M m M') : L₂.MTr M ms M' :=
  hrun.rec .refl fun hstep _ ih => .stepL (h _ _ _ hstep) ih

/-- A run in distinct-monomial space `s` is a run in any larger space `t`. -/
theorem configLTS_mTr_mono (hst : s ≤ t) {M M' : Finset (MvPolynomial V R)}
    {ms : List (ConfigMove V R)} (h : (configLTS F s).MTr M ms M') :
    (configLTS F t).MTr M ms M' :=
  mTr_mono_of_tr h fun _ _ _ hstep => ⟨hstep.1, hstep.2.trans hst⟩

/-- A run in total monomial space `s` is a run in any larger space `t`. -/
theorem totalConfigLTS_mTr_mono (hst : s ≤ t) {M M' : Finset (MvPolynomial V R)}
    {ms : List (ConfigMove V R)} (h : (totalConfigLTS F s).MTr M ms M') :
    (totalConfigLTS F t).MTr M ms M' :=
  mTr_mono_of_tr h fun _ _ _ hstep => ⟨hstep.1, hstep.2.trans hst⟩

/-- Every run in total monomial space `s` is a run in distinct-monomial space `s`. -/
theorem totalConfigLTS_mTr_to_configLTS {M M' : Finset (MvPolynomial V R)}
    {ms : List (ConfigMove V R)} (h : (totalConfigLTS F s).MTr M ms M') :
    (configLTS F s).MTr M ms M' :=
  mTr_mono_of_tr h fun _ _ _ hstep =>
    ⟨hstep.1, (monomialSpace_le_totalMonomialSpace _).trans hstep.2⟩

/-- Refutability in total monomial space `s` implies refutability in distinct-monomial space `s`. -/
theorem RefutableInTotalSpace.refutableInSpace (h : RefutableInTotalSpace F s) :
    RefutableInSpace F s :=
  h.imp fun _ ⟨M, hM, h1⟩ => ⟨M, totalConfigLTS_mTr_to_configLTS hM, h1⟩

/-- Distinct-monomial space refutability is monotone in the space bound. -/
theorem RefutableInSpace.mono (h : RefutableInSpace F s) (hst : s ≤ t) :
    RefutableInSpace F t :=
  h.imp fun _ ⟨M, hM, h1⟩ => ⟨M, configLTS_mTr_mono hst hM, h1⟩

/-- Total-monomial space refutability is monotone in the space bound. -/
theorem RefutableInTotalSpace.mono (h : RefutableInTotalSpace F s) (hst : s ≤ t) :
    RefutableInTotalSpace F t :=
  h.imp fun _ ⟨M, hM, h1⟩ => ⟨M, totalConfigLTS_mTr_mono hst hM, h1⟩

/-- **Soundness**: over a nontrivial commutative semiring, a bounded-space PC refutation rules out
any common zero of the input polynomials. -/
theorem RefutableInSpace.exists_eval_ne_zero [Nontrivial R] (h : RefutableInSpace F s) (x : V → R) :
    ∃ f ∈ F, eval x f ≠ 0 := by
  obtain ⟨ms, M, hM, h1⟩ := h
  by_contra! hx
  suffices ∀ {A B ns}, (configLTS F s).MTr A ns B → (∀ p ∈ A, eval x p = 0) →
      ∀ p ∈ B, eval x p = 0 from by simpa using this hM (by simp) 1 h1
  exact fun htr => htr.rec id fun hstep _ ih hA => ih fun p hp =>
    match hstep.1 with
    | .download hf hM' => ((hM' p).1 hp).elim (· ▸ hx _ hf) (hA p)
    | .linear _ _ hp₁ hq₁ hM' =>
      ((hM' p).1 hp).elim (fun h => by simp [h, hA _ hp₁, hA _ hq₁]) (hA p)
    | .mulVar _ hp₁ hM' => ((hM' p).1 hp).elim (fun h => by simp [h, hA _ hp₁]) (hA p)
    | .erase _ hM' => hA p ((hM' p).1 hp).2

/-- Over a nontrivial commutative semiring, any distinct-monomial space refutation uses space at
least `1`, since the final configuration supports the constant monomial `1`. -/
theorem RefutableInSpace.one_le [Nontrivial R] (h : RefutableInSpace F s) : 1 ≤ s := by
  obtain ⟨ms, M, hM, h1⟩ := h
  suffices monomialSpace (∅ : Finset (MvPolynomial V R)) ≤ s → monomialSpace M ≤ s from
    (Finset.one_le_card.2 ⟨0, mem_monomials.2 ⟨1, h1, by simp⟩⟩).trans (this (by simp))
  exact hM.rec id fun hstep _ ih _ => ih hstep.2

/-- Erasing polynomials one at a time runs from a configuration to any subset in total monomial
space bounded by that of the starting configuration. -/
private theorem exists_totalConfigLTS_mTr_of_subset {M N : Finset (MvPolynomial V R)} (hNM : N ⊆ M)
    (hM : totalMonomialSpace M ≤ s) : ∃ ms, (totalConfigLTS F s).MTr M ms N := by
  classical
  induction h : M \ N using Finset.induction_on generalizing M with
  | empty => exact ⟨[], ((Finset.sdiff_eq_empty_iff_subset.1 h).antisymm hNM) ▸ .refl⟩
  | insert p D hpD ih =>
    have hle := (totalMonomialSpace_mono (Finset.erase_subset p M)).trans hM
    obtain ⟨ms, hms⟩ := ih
      (Finset.subset_erase.2 ⟨hNM, (Finset.mem_sdiff.1 (h ▸ Finset.mem_insert_self p D)).2⟩) hle
      (by rw [Finset.erase_sdiff_comm, h, Finset.erase_insert hpD])
    exact ⟨.erase p :: ms, .stepL ⟨.erase p (fun _ => Finset.mem_erase), hle⟩ hms⟩

/-- Total monomial space of `insert p M` is at most `totalMonomialSpace M + p.support.card`. -/
private theorem totalMonomialSpace_insert_le [DecidableEq (MvPolynomial V R)]
    (p : MvPolynomial V R) (M : Finset (MvPolynomial V R)) :
    totalMonomialSpace (insert p M) ≤ totalMonomialSpace M + p.support.card := by
  by_cases hp : p ∈ M <;> simp [totalMonomialSpace, hp, Nat.add_comm]

/-- **Total monomial space is at most proof size**: every PC refutation of monomial size `s` can be
replayed without erasures in total monomial space `s`. -/
theorem RefutableInSize.refutableInTotalSpace (h : RefutableInSize F s) :
    RefutableInTotalSpace F s := by
  classical
  obtain ⟨ls, hls, h1, hsize⟩ := h
  suffices ∃ ms, (totalConfigLTS F (size ls)).MTr ∅ ms ls.toFinset from
    this.elim fun ms hms =>
      ⟨ms, ls.toFinset, totalConfigLTS_mTr_mono hsize hms, List.mem_toFinset.2 h1⟩
  have hts : ∀ l : List (MvPolynomial V R), totalMonomialSpace l.toFinset ≤ size l :=
    List.rec (by simp [totalMonomialSpace, size]) fun p l ih => by
      rw [List.toFinset_cons, size_cons]
      exact (totalMonomialSpace_insert_le p l.toFinset).trans (by omega)
  have hstep {ls p m} (hms : ∃ ms, (totalConfigLTS F (size ls)).MTr ∅ ms ls.toFinset)
      (hs : ConfigStep F ls.toFinset m (insert p ls.toFinset)) :
      ∃ ms, (totalConfigLTS F (size (p :: ls))).MTr ∅ ms (p :: ls).toFinset :=
    hms.elim fun ms hms => ⟨ms ++ [m], (totalConfigLTS_mTr_mono (by simp [size_cons]) hms).stepR _
      ⟨by rwa [List.toFinset_cons], hts _⟩⟩
  exact hls.rec ⟨[], .refl⟩
    (fun _ hp ih => hstep ih (.download hp fun _ => Finset.mem_insert))
    (fun _ _ _ hp hq ih => hstep ih
      (.linear _ _ (List.mem_toFinset.2 hp) (List.mem_toFinset.2 hq) fun _ => Finset.mem_insert))
    (fun _ _ hp ih => hstep ih (.mulVar _ (List.mem_toFinset.2 hp) fun _ => Finset.mem_insert))

/-- **Distinct-monomial space is at most proof size**. -/
theorem RefutableInSize.refutableInSpace (h : RefutableInSize F s) : RefutableInSpace F s :=
  h.refutableInTotalSpace.refutableInSpace

end CommSemiring

/-! ### Simulation of resolution clause space by PCR monomial space -/

section PCRSimulation

variable {V R : Type*} [CommRing R]

/-- Multiplying a polynomial by `X v` does not increase its number of supported monomials. -/
private theorem card_support_X_mul_le (v : V) (p : MvPolynomial V R) :
    (X v * p).support.card ≤ p.support.card :=
  card_support_monomial_mul_le _ _ _

/-- Multiplying a polynomial by a product of variables `∏ a ∈ S, X (f a)` does not increase its
number of supported monomials. -/
private theorem card_support_prod_X_mul_le {ι : Type*} (S : Finset ι) (f : ι → V)
    (p : MvPolynomial V R) : ((∏ a ∈ S, X (f a)) * p).support.card ≤ p.support.card := by
  classical
  exact S.induction_on (by simp) fun a S haS ih => by
    rw [Finset.prod_insert haS, mul_assoc]
    exact (card_support_X_mul_le (f a) _).trans ih

/-- Perform a single step adding `r` to `M`, then erase down to any target subset
`N ⊆ insert r M`. -/
private theorem exists_totalConfigLTS_step_then_subset [DecidableEq (MvPolynomial V R)]
    {F : List (MvPolynomial V R)} {M N : Finset (MvPolynomial V R)}
    {m : ConfigMove V R} {r : MvPolynomial V R} {s : ℕ}
    (hstep : ConfigStep F M m (insert r M)) (hsub : N ⊆ insert r M)
    (hs : totalMonomialSpace (insert r M) ≤ s) :
    ∃ ms, (totalConfigLTS F s).MTr M ms N :=
  (exists_totalConfigLTS_mTr_of_subset (F := F) hsub hs).elim fun ms hms =>
    ⟨m :: ms, .stepL ⟨hstep, hs⟩ hms⟩

/-- Download an axiom `p ∈ F` into `Base` when `totalMonomialSpace Base + p.support.card ≤ s`. -/
private theorem exists_totalConfigLTS_download [DecidableEq (MvPolynomial V R)]
    {F : List (MvPolynomial V R)} {Base : Finset (MvPolynomial V R)} {p : MvPolynomial V R}
    (hp : p ∈ F) {s : ℕ} (hs : totalMonomialSpace Base + p.support.card ≤ s) :
    ∃ ms, (totalConfigLTS F s).MTr Base ms (insert p Base) :=
  ⟨[.download p], .stepL ⟨.download hp fun _ => Finset.mem_insert,
    (totalMonomialSpace_insert_le p Base).trans hs⟩ .refl⟩

/-- Combine `a` and `b` in `insert b (insert a P)` into `r = C c₁ * a + C c₂ * b` and erase both
temporaries outside `P`. -/
private theorem exists_totalConfigLTS_linear_replace [DecidableEq (MvPolynomial V R)]
    {F : List (MvPolynomial V R)} {P : Finset (MvPolynomial V R)} {a b r : MvPolynomial V R}
    (c₁ c₂ : R) (hr : C c₁ * a + C c₂ * b = r) {s : ℕ}
    (hs : totalMonomialSpace P + a.support.card + b.support.card + r.support.card ≤ s) :
    ∃ ms, (totalConfigLTS F s).MTr (insert b (insert a P)) ms (insert r P) :=
  exists_totalConfigLTS_step_then_subset
    (.linear c₁ c₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self a P))
      (Finset.mem_insert_self b _) fun _ => by rw [hr, Finset.mem_insert])
    (Finset.insert_subset_insert _ ((Finset.subset_insert a P).trans (Finset.subset_insert b _)))
    (by linarith [totalMonomialSpace_insert_le a P, totalMonomialSpace_insert_le b (insert a P),
      totalMonomialSpace_insert_le r (insert b (insert a P))])

/-- Multiply `p` sequentially by `X (f a)` for `a ∈ S`, erasing each intermediate polynomial
immediately after the next multiplication. Starting from `insert p Base`, this reaches
`insert ((∏ a ∈ S, X (f a)) * p) Base` in total monomial space at most
`totalMonomialSpace Base + 2 * p.support.card`. -/
private theorem exists_totalConfigLTS_prod_mul {ι : Type*} [DecidableEq (MvPolynomial V R)]
    {F : List (MvPolynomial V R)} (Base : Finset (MvPolynomial V R))
    (p : MvPolynomial V R) (S : Finset ι) (f : ι → V) {s : ℕ}
    (hs : totalMonomialSpace Base + 2 * p.support.card ≤ s) :
    ∃ ms, (totalConfigLTS F s).MTr (insert p Base) ms (insert ((∏ a ∈ S, X (f a)) * p) Base) := by
  classical
  refine S.induction_on ⟨[], by simp⟩ fun a S haS ih => ?_
  rw [Finset.prod_insert haS, mul_assoc]
  set cur := (∏ b ∈ S, X (f b)) * p
  exact mTr_exists_trans ih <| exists_totalConfigLTS_step_then_subset
    (.mulVar (f a) (Finset.mem_insert_self cur Base) fun _ => Finset.mem_insert)
    (Finset.insert_subset_insert _ (Finset.subset_insert cur Base))
    (by linarith [card_support_prod_X_mul_le S f p, card_support_X_mul_le (f a) cur,
      totalMonomialSpace_insert_le (X (f a) * cur) (insert cur Base),
      totalMonomialSpace_insert_le cur Base])

/-- Extend a clause polynomial `c.toPCRPoly R ∈ Base` to `∏ l ∈ T, X l.negate` for any superset
`c.toFinset ⊆ T`, using at most `2` extra total monomials. -/
private theorem exists_totalConfigLTS_extend_clause [DecidableEq V]
    [DecidableEq (MvPolynomial (Literal V) R)]
    {F : List (MvPolynomial (Literal V) R)} {Base : Finset (MvPolynomial (Literal V) R)}
    {c : Clause V} (hc : c.toPCRPoly R ∈ Base) (T : Finset (Literal V))
    (hsub : c.toFinset ⊆ T) {s : ℕ} (hBase : totalMonomialSpace Base + 2 ≤ s) :
    ∃ ms, (totalConfigLTS F s).MTr Base ms (insert (∏ l ∈ T, X l.negate) Base) := by
  have := c.card_support_toPCRPoly_le (R := R)
  have h := exists_totalConfigLTS_prod_mul (F := F) (s := s) Base (c.toPCRPoly R)
    (T \ c.toFinset) Std.Internal.Sat.Literal.negate (by omega)
  rwa [Finset.insert_eq_of_mem hc, Clause.toPCRPoly_eq_prod, Finset.prod_sdiff hsub] at h

/-- Simulate a single resolution inference `c₁.resolvent c₂ v` in configuration-style PCR,
transforming `P` (containing `c₁.toPCRPoly R` and `c₂.toPCRPoly R`) into
`insert ((c₁.resolvent c₂ v).toPCRPoly R) P` with additive total-monomial overhead at most `8`. -/
private theorem exists_totalConfigLTS_resolvent [DecidableEq V]
    [DecidableEq (MvPolynomial (Literal V) R)]
    {F : List (MvPolynomial (Literal V) R)} {P : Finset (MvPolynomial (Literal V) R)}
    {c₁ c₂ : Clause V} (v : V) (h₁ : c₁.toPCRPoly R ∈ P) (h₂ : c₂.toPCRPoly R ∈ P)
    (hcomp : PCR.complementAxiom v ∈ F) {s : ℕ} (hP : totalMonomialSpace P + 8 ≤ s) :
    ∃ ms, (totalConfigLTS F s).MTr P ms (insert ((c₁.resolvent c₂ v).toPCRPoly R) P) := by
  let S := (c₁.resolvent c₂ v).toFinset
  have hside (b₀ : Bool) : (cond b₀ c₁ c₂).toFinset ⊆ insert (v, b₀) S := fun l hl =>
    if h : l = (v, b₀) then h ▸ Finset.mem_insert_self _ _ else
      Finset.mem_insert_of_mem (by
        cases b₀ <;> simp only [cond, List.mem_toFinset] at hl <;>
          simp [S, Clause.mem_resolvent, h, hl])
  by_cases hposS : (v, true) ∈ S
  · exact exists_totalConfigLTS_extend_clause h₁ S
      (by simpa [Finset.insert_eq_of_mem hposS] using hside true) (by omega)
  by_cases hnegS : (v, false) ∈ S
  · exact exists_totalConfigLTS_extend_clause h₂ S
      (by simpa [Finset.insert_eq_of_mem hnegS] using hside false) (by omega)
  let Mpoly : MvPolynomial (Literal V) R := (c₁.resolvent c₂ v).toPCRPoly R
  let a : MvPolynomial (Literal V) R := X (v, false) * Mpoly
  let b : MvPolynomial (Literal V) R := X (v, true) * Mpoly
  have hMcard : Mpoly.support.card ≤ 1 := (c₁.resolvent c₂ v).card_support_toPCRPoly_le
  have : a.support.card ≤ 1 ∧ b.support.card ≤ 1 :=
    ⟨(card_support_X_mul_le _ _).trans hMcard, (card_support_X_mul_le _ _).trans hMcard⟩
  have hcomp_c := PCR.card_support_complementAxiom_le (R := R) v
  have := (card_support_add_le a b).trans (by omega : a.support.card + b.support.card ≤ 2)
  have := (card_support_prod_X_mul_le (R := R) S Std.Internal.Sat.Literal.negate _).trans hcomp_c
  have := totalMonomialSpace_insert_le (a + b) P
  have hext (b₀ : Bool) (hb₀ : (v, b₀) ∉ S) {Q} (hc : (cond b₀ c₁ c₂).toPCRPoly R ∈ Q)
      (hQ : totalMonomialSpace Q + 2 ≤ s) :
      ∃ ms, (totalConfigLTS F s).MTr Q ms (insert (cond b₀ a b) Q) := by
    cases b₀ <;> simpa only [Finset.prod_insert hb₀, Std.Internal.Sat.Literal.negate, Mpoly,
      Clause.toPCRPoly, S, a, b, Bool.not_true, Bool.not_false, Bool.cond_true,
      Bool.cond_false] using exists_totalConfigLTS_extend_clause (F := F) hc _ (hside _) hQ
  have h3 := mTr_exists_trans (B := insert b (insert a P))
    (mTr_exists_trans (B := insert a P) (hext true hposS h₁ (by omega))
      (hext false hnegS (Finset.mem_insert_of_mem h₂)
        (by linarith [totalMonomialSpace_insert_le a P])))
    (exists_totalConfigLTS_linear_replace (r := a + b) (1 : R) 1 (by simp) (by omega))
  have h4 := mTr_exists_trans
    (exists_totalConfigLTS_download (Base := insert (a + b) P) (s := s) hcomp (by omega))
    (exists_totalConfigLTS_prod_mul _ _ S Std.Internal.Sat.Literal.negate (by omega))
  exact mTr_exists_trans h3 <| mTr_exists_trans h4 <|
    exists_totalConfigLTS_linear_replace (r := Mpoly) (1 : R) (-1) (by
      simp only [map_one, map_neg, one_mul, neg_one_mul, a, b, Mpoly, Clause.toPCRPoly_eq_prod,
        S, PCR.complementAxiom]
      ring) (by omega)

end PCRSimulation

end PC

section CNF

variable {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R]

/-- **Soundness of PCR space refutations**: a CNF whose twin-variable PCR encoding is refutable
in bounded distinct-monomial space over any nontrivial commutative ring is unsatisfiable. -/
theorem CNF.not_satisfiable_of_pcr_refutableInSpace [Nontrivial R] {φ : CNF V} {s : ℕ}
    (h : PC.RefutableInSpace (φ.toPCRPolys R) s) : ¬ φ.Satisfiable :=
  fun ⟨σ, hσ⟩ =>
    let ⟨f, hf, hne⟩ := h.exists_eval_ne_zero (Literal.toPolyAssignment R σ)
    hne ((CNF.eval_eq_true_iff_forall_eval_toPCRPolys_eq_zero φ σ).1 hσ f hf)

/-- **Resolution clause space simulates in PCR total monomial space**
[AlekhnovichBenSassonRazborovWigderson2002]:
every resolution refutation of `φ` in clause space `s` translates to a PCR refutation of
`φ.toPCRPolys R` in total monomial space at most `s + 8`, over every commutative ring `R`. -/
theorem CNF.RefutableInSpace.pcr_refutableInTotalSpace {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSpace s) : PC.RefutableInTotalSpace (φ.toPCRPolys R) (s + 8) := by
  classical
  obtain ⟨ms, M, hM, hnil⟩ := h
  let img (A : Finset (Clause V)) := A.image fun c => c.toPCRPoly R
  suffices ∀ {A B : Finset (Clause V)} {ns : List (ConfigMove V)}, (φ.configLTS s).MTr A ns B →
      A.card ≤ s → ∃ ps, (PC.totalConfigLTS (φ.toPCRPolys R) (s + 8)).MTr (img A) ps (img B) from
    this hM (by simp) |>.elim fun ps hps =>
      ⟨ps, img M, by simpa [img] using hps, Finset.mem_image.2 ⟨[], hnil, Clause.toPCRPoly_nil⟩⟩
  exact fun htr => htr.rec (fun _ => ⟨[], .refl⟩) fun {A _ _ _ _} hstep _ ih hA =>
    have hcard : PC.totalMonomialSpace (img A) ≤ s :=
      (Finset.sum_le_card_nsmul _ _ 1 fun _ hp => (Finset.mem_image.1 hp).elim fun c ⟨_, hc⟩ =>
        hc ▸ c.card_support_toPCRPoly_le).trans
        (by simpa [img] using Finset.card_image_le.trans hA)
    PC.mTr_exists_trans (hstep.1.rec (motive := fun _ C _ =>
        ∃ ps, (PC.totalConfigLTS (φ.toPCRPolys R) (s + 8)).MTr (img A) ps (img C))
      (fun {c} hc => by
        simpa only [img, Finset.image_insert] using PC.exists_totalConfigLTS_download
          (Base := img A) (s := s + 8) (CNF.toPCRPoly_mem_toPCRPolys hc)
          (by linarith [c.card_support_toPCRPoly_le (R := R)]))
      (fun v h₁ h₂ _ _ => by
        simpa only [img, Finset.image_insert] using PC.exists_totalConfigLTS_resolvent
          (P := img A) (s := s + 8) v (Finset.mem_image_of_mem _ h₁) (Finset.mem_image_of_mem _ h₂)
          (φ.axioms_subset_toPCRPolys (PCR.complementAxiom_mem_axioms v)) (by omega))
      (fun c => PC.exists_totalConfigLTS_mTr_of_subset
        (Finset.image_subset_image (Finset.erase_subset c A)) (hcard.trans (Nat.le_add_right s 8))))
      (ih hstep.2)

/-- **Resolution clause space simulates in PCR distinct-monomial space**: every resolution
refutation of `φ` in clause space `s` translates to a PCR refutation in distinct-monomial space
at most `s + 8`. -/
theorem CNF.RefutableInSpace.pcr_refutableInSpace {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSpace s) : PC.RefutableInSpace (φ.toPCRPolys R) (s + 8) :=
  h.pcr_refutableInTotalSpace.refutableInSpace

end CNF

end Cslib.Logic.PL
