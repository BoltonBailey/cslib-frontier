/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Crypto.Protocols.MPC.TwoParty
public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Private Simultaneous Messages (FKN '94) and Kilian-Randomized `NC¹` Monoid-Program PSM

Formalizes the Private Simultaneous Messages (PSM) model of Feige, Kilian, and Naor
[FeigeKilianNaor1994] together with Kilian-style group randomization of `MonoidProgram`s
(`kilianMonoidPSM`) instantiated via Barrington's `S₅` permutation-program theorem
(`BarringtonClass`, [Barrington1989]) to obtain polynomial-length PSM protocols for `NC 1`
(`barrington_nc1_psm`), inspired by Ishai and Kushilevitz's branching-program PSM framework
[IshaiKushilevitz1997] (without formalizing PSM over general deterministic `BranchingProgram`
DAGs). Conditional Disclosure of Secrets (CDS) and `AccessScheme` bridges live in
`CslibFrontier/Crypto/Protocols/MPC/CDS.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.PSMScheme`, `PSMScheme.msg`, `PSMScheme.msgDist`, `PSMScheme.outDist`,
  `PSMScheme.IsCorrect`, `PSMScheme.IsPerfectlyPrivate`: non-interactive multiparty PSM model.
* `Cslib.Crypto.Protocols.MPC.psmOfEncScheme`: embedding of deterministic private-key encryption
  into 1-party PSM.
* `Cslib.Crypto.Protocols.MPC.fknAddPSM`, `fknEqPSM`, `fknTruthTablePSM`: additive PSM over any
  finite abelian group, equality PSM over any finite field `F` (`c ∈ Fˣ`), and universal 2-party
  truth-table PSM for arbitrary `f : X × Y → Bool` [FeigeKilianNaor1994].
* `Cslib.Crypto.Protocols.MPC.kilianMonoidPSM`, `kilianFiberEquiv`, `kilianSim`:
  Kilian-randomized group/monoid-program PSM with exact fiber bijection onto
  `{g | prod g = P.eval x}`.

## Main results

* `Cslib.Crypto.Protocols.MPC.PSMScheme.isPerfectlyPrivate_iff_eq_of_eval_eq`,
  `PSMScheme.isPerfectlyPrivate_iff_forall_toOuterMeasure`,
  `psmOfEncScheme_isPerfectlyPrivate_iff_perfectlySecret`: simulation privacy equivalences and
  connection to Shannon perfect secrecy ([BonehShoup2023], [KatzLindell2020]).
* `Cslib.Crypto.Protocols.MPC.fknAddPSM_correct`, `fknAddPSM_private`: exact correctness and
  perfect privacy for finite-abelian-group addition.
* `Cslib.Crypto.Protocols.MPC.fknEqPSM_correct`, `fknEqPSM_private`: exact correctness and perfect
  privacy for equality over any finite field `F` (guarded by `c ∈ Fˣ`).
* `Cslib.Crypto.Protocols.MPC.fknTruthTablePSM_correct`, `fknTruthTablePSM_private`: exact
  correctness and perfect privacy for universal 2-party truth-table PSM.
* `Cslib.Crypto.Protocols.MPC.kilianMonoidPSM_correct`, `kilianMonoidPSM_private`,
  `barrington_nc1_psm`: correctness and privacy for `MonoidProgram`s of arbitrary length `L ≥ 0`,
  and polynomial-length PSM for every language in `NC 1` via [Barrington1989] over
  `Equiv.Perm (Fin 5)`.

## Implementation notes

* Bibliographic metadata for [FeigeKilianNaor1994], [IshaiKushilevitz1997], and [Barrington1989]
  comes from Crossref and OpenAlex records; the primary PDFs were not inspected locally, so
  internal theorem, section, and page locators are omitted and `CslibFrontierResults` registration
  is deferred.

## References

* [U. Feige, J. Kilian, M. Naor, *A minimal model for secure computation (extended
  abstract)*][FeigeKilianNaor1994], STOC 1994, pp. 554–563.
* [Y. Ishai, E. Kushilevitz, *Private simultaneous messages protocols with
  applications*][IshaiKushilevitz1997], ISTCS 1997, pp. 174–183.
* [D. A. Mix Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989], J. Comput. Syst. Sci. 38(1), pp. 150–164, 1989.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.BranchingPrograms Cslib.Circuits.Boolean
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### 1. Private Simultaneous Messages (PSM) Model and Privacy Equivalences -/

/-- A Private Simultaneous Messages (PSM) protocol with party index set `ι`, input types `X`,
message types `M`, shared randomness `R` drawn from `randDist`, local encoders `enc`, and
referee decoder `dec` ([FeigeKilianNaor1994]). -/
structure PSMScheme (ι : Type*) (X M : ι → Type*) (R Y : Type*) where
  /-- Joint distribution of the common randomness shared among all parties. -/
  randDist : PMF R
  /-- Party `i`'s deterministic message encoder taking its private input and shared randomness. -/
  enc : ∀ i, X i → R → M i
  /-- Referee's deterministic decoder mapping the tuple of received messages to an output. -/
  dec : (∀ i, M i) → Y

namespace PSMScheme

variable {ι : Type*} {X M : ι → Type*} {R Y : Type*}

/-- Deterministic message tuple produced on input tuple `x` and randomness `r`. -/
@[expose] def msg (S : PSMScheme ι X M R Y) (x : ∀ i, X i) (r : R) : ∀ i, M i :=
  fun i => S.enc i (x i) r

/-- Distribution of the message tuple observed by the referee on input `x`. -/
@[expose] noncomputable def msgDist (S : PSMScheme ι X M R Y) (x : ∀ i, X i) :
    PMF (∀ i, M i) :=
  S.randDist.map (S.msg x)

/-- Distribution of the referee's decoded output on input `x`. -/
@[expose] noncomputable def outDist (S : PSMScheme ι X M R Y) (x : ∀ i, X i) : PMF Y :=
  (S.msgDist x).map S.dec

/-- Exact correctness of a PSM scheme for `f`: every message tuple in the support of `msgDist x`
decodes to `f x`. -/
@[expose] def IsCorrect (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) : Prop :=
  ∀ x m, m ∈ (S.msgDist x).support → S.dec m = f x

/-- Perfect simulation privacy of a PSM scheme for `f`: there exists a simulator `Sim` depending
only on the output `f x` whose output distribution equals `msgDist x` for every input `x`. -/
@[expose] def IsPerfectlyPrivate (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) : Prop :=
  ∃ Sim : Y → PMF (∀ i, M i), ∀ x, S.msgDist x = Sim (f x)

/-- Correctness holds iff every randomness outcome in `randDist.support` decodes to `f x`. -/
theorem isCorrect_iff_forall_support (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsCorrect f ↔ ∀ x r, r ∈ S.randDist.support → S.dec (S.msg x r) = f x := by
  simp only [IsCorrect, msgDist, PMF.mem_support_map_iff]
  exact ⟨fun h x r hr => h x _ ⟨r, hr, rfl⟩, fun h x _ ⟨r, hr, hrm⟩ => hrm ▸ h x r hr⟩

/-- Universal deterministic decoding implies exact PSM correctness. -/
theorem isCorrect_of_forall (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y)
    (h : ∀ x r, S.dec (S.msg x r) = f x) : S.IsCorrect f :=
  (S.isCorrect_iff_forall_support f).mpr fun x r _ => h x r

/-- Correctness is equivalent to the output distribution being the point mass at `f x`. -/
theorem isCorrect_iff_outDist_eq_pure (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsCorrect f ↔ ∀ x, S.outDist x = PMF.pure (f x) :=
  forall_congr' fun x => (map_eq_pure_iff (p := S.msgDist x) (f := S.dec) (b := f x)).symm

/-- Perfect privacy implies equal message distributions on inputs with equal outputs. -/
theorem msgDist_eq_of_isPerfectlyPrivate {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y}
    (hpriv : S.IsPerfectlyPrivate f) {x x' : ∀ i, X i} (hfx : f x = f x') :
    S.msgDist x = S.msgDist x' := by
  obtain ⟨Sim, hSim⟩ := hpriv
  rw [hSim x, hSim x', hfx]

/-- **PSM Privacy Characterization**: when the message tuple space is nonempty, perfect
simulation privacy is equivalent to identical message distributions on every pair of inputs
having the same function value. -/
theorem isPerfectlyPrivate_iff_eq_of_eval_eq [Nonempty (∀ i, M i)]
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsPerfectlyPrivate f ↔ ∀ x x', f x = f x' → S.msgDist x = S.msgDist x' := by
  refine ⟨fun h _ _ => S.msgDist_eq_of_isPerfectlyPrivate h, fun h => ?_⟩
  obtain ⟨m₀⟩ := ‹Nonempty (∀ i, M i)›
  exact ⟨Function.extend f S.msgDist (fun _ => PMF.pure m₀), fun x =>
    (Function.FactorsThrough.extend_apply (f := f) (g := S.msgDist) (fun _ _ => h _ _) _ x).symm⟩

/-- Event-probability characterization of PSM perfect privacy (cf. [BonehShoup2023], Theorem 2.3
and `EncScheme.ciphertextIndist_iff_forall_toOuterMeasure`). -/
theorem isPerfectlyPrivate_iff_forall_toOuterMeasure [Nonempty (∀ i, M i)]
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsPerfectlyPrivate f ↔
      ∀ (E : Set (∀ i, M i)) (x x' : ∀ i, X i), f x = f x' →
        (S.msgDist x).toOuterMeasure E = (S.msgDist x').toOuterMeasure E := by
  rw [S.isPerfectlyPrivate_iff_eq_of_eval_eq f]
  exact ⟨fun h E x x' hfx => h x x' hfx ▸ rfl,
    fun h x x' hfx => PMF.toOuterMeasure_injective (MeasureTheory.OuterMeasure.ext (h · x x' hfx))⟩

end PSMScheme

/-- Embed a deterministic private-key encryption scheme into a 1-party PSM protocol computing the
constant function `fun _ => ()`. -/
@[expose] def psmOfEncScheme {M K C : Type*} (gen : PMF K) (enc : K → M → C) :
    PSMScheme Unit (fun _ => M) (fun _ => C) K Unit where
  randDist := gen
  enc _ m r := enc r m
  dec _ := ()

/-- A deterministic Shannon cipher `EncScheme.ofPure gen enc dec h` is perfectly secret iff its
corresponding 1-party constant-output PSM is perfectly private. -/
theorem psmOfEncScheme_isPerfectlyPrivate_iff_perfectlySecret.{u} {M K C : Type u} [Nonempty C]
    (gen : PMF K) (enc : K → M → C) (dec : K → C → M)
    (h : ∀ k, Function.LeftInverse (dec k) (enc k)) :
    (psmOfEncScheme gen enc).IsPerfectlyPrivate (fun _ => ()) ↔
      (EncScheme.ofPure gen enc dec h).PerfectlySecret := by
  rw [(psmOfEncScheme gen enc).isPerfectlyPrivate_iff_eq_of_eval_eq (fun _ => ()),
    EncScheme.perfectlySecret_iff_ciphertextIndist]
  have hmap (x : Unit → M) :
      ((psmOfEncScheme gen enc).msgDist x).map (Equiv.funUnique Unit C) =
        (EncScheme.ofPure gen enc dec h).ciphertextDist (x ()) := by
    rw [EncScheme.ciphertextDist_ofPure, PSMScheme.msgDist, PMF.map_comp]
    rfl
  refine ⟨fun hpriv m₀ m₁ => ?_, fun hci x x' _ => map_injective (Equiv.funUnique Unit C).injective
    ((hmap x).trans ((hci _ _).trans (hmap x').symm))⟩
  rw [← hmap (fun _ => m₀), ← hmap (fun _ => m₁), hpriv (fun _ => m₀) (fun _ => m₁) rfl]

/-! ### 2. FKN '94 Primitives and Universal 2-Party PSM -/

section FKN94

/-- **FKN '94 Additive PSM**: over any finite abelian group `G`, Alice sends `x + r` and Bob
sends `y - r` for uniform shared `r : G`; the referee outputs their sum `x + y`. -/
@[expose] noncomputable def fknAddPSM (G : Type*) [AddCommGroup G] [Fintype G] :
    PSMScheme (Fin 2) (fun _ => G) (fun _ => G) G G where
  randDist := PMF.uniformOfFintype G
  enc
    | ⟨0, _⟩, x, r => x + r
    | ⟨1, _⟩, y, r => y - r
  dec m := m 0 + m 1

/-- `fknAddPSM` is exactly correct for group addition `x 0 + x 1`. -/
theorem fknAddPSM_correct (G : Type*) [AddCommGroup G] [Fintype G] :
    (fknAddPSM G).IsCorrect (fun x : Fin 2 → G => x 0 + x 1) :=
  (fknAddPSM G).isCorrect_of_forall _ fun x r => by
    change (x 0 + r) + (x 1 - r) = x 0 + x 1
    abel

/-- `fknAddPSM` is perfectly private for group addition `x 0 + x 1`. -/
theorem fknAddPSM_private (G : Type*) [AddCommGroup G] [Fintype G] :
    (fknAddPSM G).IsPerfectlyPrivate (fun x : Fin 2 → G => x 0 + x 1) := by
  refine ⟨fun s => (PMF.uniformOfFintype G).map (fun u => ![u, s - u]), fun x => ?_⟩
  dsimp only [PSMScheme.msgDist, fknAddPSM]
  relabel_uniform (Equiv.addLeft (x 0)) with r
  funext i
  fin_cases i <;> simp [PSMScheme.msg]

/-- **FKN '94 Equality PSM over any finite field `F`**: parties draw uniform shared
`(c, r) ∈ Fˣ × F` (`c` is a nonzero unit so `c * (x - y) = 0 ↔ x = y`), Alice sends `c * x + r`,
Bob sends `-c * y - r`, and the referee tests whether their sum is `0`. -/
@[expose] noncomputable def fknEqPSM (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    PSMScheme (Fin 2) (fun _ => F) (fun _ => F) (Fˣ × F) Bool where
  randDist := PMF.uniformOfFintype (Fˣ × F)
  enc
    | ⟨0, _⟩, x, cr => (cr.1 : F) * x + cr.2
    | ⟨1, _⟩, y, cr => -((cr.1 : F) * y) - cr.2
  dec m := decide (m 0 + m 1 = 0)

/-- `fknEqPSM` is exactly correct for equality `decide (x 0 = x 1)`. -/
theorem fknEqPSM_correct (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (fknEqPSM F).IsCorrect (fun x : Fin 2 → F => decide (x 0 = x 1)) :=
  (fknEqPSM F).isCorrect_of_forall _ fun x cr => by
    have hsum : ((cr.1 : F) * x 0 + cr.2) + (-((cr.1 : F) * x 1) - cr.2) =
        (cr.1 : F) * (x 0 - x 1) := by ring
    simp [PSMScheme.msg, fknEqPSM, hsum, cr.1.ne_zero, sub_eq_zero]

private noncomputable def fknEqSim (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (b : Bool) : PMF (Fin 2 → F) :=
  if b then
    (PMF.uniformOfFintype F).map (fun a => ![a, -a])
  else
    (PMF.uniformOfFintype (Fˣ × F)).map (fun p' => ![p'.2, (p'.1 : F) - p'.2])

/-- `fknEqPSM` is perfectly private for equality `decide (x 0 = x 1)`. -/
theorem fknEqPSM_private (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (fknEqPSM F).IsPerfectlyPrivate (fun x : Fin 2 → F => decide (x 0 = x 1)) := by
  refine ⟨fknEqSim F, fun x => ?_⟩
  by_cases hx : x 0 = x 1
  · simp only [PSMScheme.msgDist, fknEqPSM, fknEqSim, hx, decide_true, ↓reduceIte,
      ← PMF.uniformOfFintype_prod]
    drop_uniform with c
    relabel_uniform (Equiv.addLeft ((c : F) * x 1)) with r
    funext i
    fin_cases i <;> simp [PSMScheme.msg, hx]
    ring
  · simp only [PSMScheme.msgDist, fknEqPSM, fknEqSim, hx, decide_false, Bool.false_eq_true,
      ↓reduceIte, ← PMF.uniformOfFintype_prod]
    relabel_uniform (Equiv.mulRight (Units.mk0 (x 0 - x 1) (sub_ne_zero.mpr hx))) with c
    relabel_uniform (Equiv.addLeft ((c : F) * x 0)) with r
    funext i
    fin_cases i <;> simp [PSMScheme.msg]
    ring

/-- **FKN '94 Universal 2-Party Truth-Table PSM**: for any Boolean function `f : X × Y → Bool`
with finite `Y`, shared randomness is `(π, mask) ∈ Perm Y × (Y → Bool)`. Alice sends the masked
permuted row `z ↦ mask z ⊕ f (x, π⁻¹ z)` (alphabet `Y → Bool` of size `2 ^ |Y|`), Bob sends
`(π y, mask (π y))` (alphabet `Y × Bool` of size `2 * |Y|`), and the referee XORs `T (π y)` with
`mask (π y)`. -/
@[expose] noncomputable def fknTruthTablePSM.{u} {X Y : Type u} [Fintype Y] [DecidableEq Y]
    (f : X × Y → Bool) :
    PSMScheme (Fin 2) (TwoPartyFamily X Y) (TwoPartyFamily (Y → Bool) (Y × Bool))
      (Equiv.Perm Y × (Y → Bool)) Bool where
  randDist := PMF.uniformOfFintype (Equiv.Perm Y × (Y → Bool))
  enc
    | ⟨0, _⟩, x, rm => fun z => xor (rm.2 z) (f (x, rm.1.symm z))
    | ⟨1, _⟩, y, rm => (rm.1 y, rm.2 (rm.1 y))
  dec m := xor (m 0 (m 1).1) (m 1).2

/-- `fknTruthTablePSM` is exactly correct for any `f : X × Y → Bool`. -/
theorem fknTruthTablePSM_correct.{u} {X Y : Type u} [Fintype Y] [DecidableEq Y]
    (f : X × Y → Bool) :
    (fknTruthTablePSM f).IsCorrect (fun xy => f (xy 0, xy 1)) :=
  (fknTruthTablePSM f).isCorrect_of_forall _ fun xy rm => by
    let y : Y := xy 1
    change xor (xor (rm.2 (rm.1 y)) (f (xy 0, rm.1.symm (rm.1 y)))) (rm.2 (rm.1 y)) = f (xy 0, y)
    rw [Equiv.symm_apply_apply]
    cases rm.2 (rm.1 y) <;> cases f (xy 0, y) <;> rfl

private noncomputable def fknTruthTableSim.{u} (Y : Type u) [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (out : Bool) :
    PMF (∀ i : Fin 2, TwoPartyFamily (Y → Bool) (Y × Bool) i) :=
  (PMF.uniformOfFintype (Y × (Y → Bool))).map
    (fun zT => twoPartyTuple zT.2 (zT.1, xor (zT.2 zT.1) out))

/-- `fknTruthTablePSM` is perfectly private for any `f : X × Y → Bool` with nonempty `Y`. -/
theorem fknTruthTablePSM_private.{u} {X Y : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (f : X × Y → Bool) :
    (fknTruthTablePSM f).IsPerfectlyPrivate (fun xy => f (xy 0, xy 1)) := by
  refine ⟨fknTruthTableSim Y, fun xy => ?_⟩
  let y : Y := xy 1
  have hperm :
      (PMF.uniformOfFintype (Equiv.Perm Y)).map (fun π : Equiv.Perm Y => π y) =
        PMF.uniformOfFintype Y :=
    uniformOfFintype_map_eq_uniformOfFinset_of_equiv _ Finset.univ Finset.univ_nonempty
      (fun _ => Finset.mem_univ _) fun z₁ _ z₂ _ =>
        ⟨Equiv.mulLeft (Equiv.swap z₁ z₂), fun π => by simp [Equiv.swap_apply_eq_iff]⟩
  rw [PSMScheme.msgDist, fknTruthTablePSM, fknTruthTableSim, ← PMF.uniformOfFintype_prod,
    ← PMF.uniformOfFintype_prod, ← hperm]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  congr 1 with π : 1
  relabel_uniform (Function.Involutive.toPerm (fun mask z => xor (mask z) (f (xy 0, π.symm z)))
    fun mask => funext fun z => by simp) with mask
  funext i
  fin_cases i
  · rfl
  · change (π y, mask (π y)) = (π y, xor (xor (mask (π y)) (f (xy 0, π.symm (π y)))) (f (xy 0, y)))
    rw [Equiv.symm_apply_apply]
    cases mask (π y) <;> cases f (xy 0, y) <;> rfl

end FKN94

/-! ### 3. Kilian-Randomized Monoid-Program PSM and Barrington `NC¹` Corollary -/

section KilianIK97

/-- Boundary blinding element `r_{m-1}` for `0 < m < L`, and `1` at endpoints `m = 0` and
`m = L`. -/
@[expose] def kilianBoundary {G : Type*} [One G] {L : ℕ} (r : Fin (L - 1) → G) (m : ℕ) : G :=
  if _ : 0 < m ∧ m < L then r ⟨m - 1, by omega⟩ else 1

/-- Kilian-randomized instruction tuple: entry `j` is `r_{j-1}⁻¹ * a j * r_j`. -/
@[expose] def kilianStep {G : Type*} [Group G] {L : ℕ} (a : Fin L → G)
    (r : Fin (L - 1) → G) (j : Fin L) : G :=
  (kilianBoundary r j.val)⁻¹ * a j * kilianBoundary r (j.val + 1)

private def kilianPrefixProd {G : Type*} [Monoid G] {L : ℕ} (v : Fin L → G) (m : ℕ)
    (hm : m ≤ L) : G :=
  (List.ofFn (fun i : Fin m => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)).prod

private theorem kilianPrefixProd_succ {G : Type*} [Monoid G] {L : ℕ} (v : Fin L → G) {m : ℕ}
    (hm : m + 1 ≤ L) :
    kilianPrefixProd v (m + 1) hm =
      kilianPrefixProd v m (Nat.le_of_succ_le hm) * v ⟨m, hm⟩ := by
  simp only [kilianPrefixProd, List.ofFn_succ', List.prod_concat]
  rfl

private theorem kilianPrefixProd_step {G : Type*} [Group G] {L : ℕ} (a : Fin L → G)
    (r : Fin (L - 1) → G) : ∀ (m : ℕ) (hm : m ≤ L),
      kilianPrefixProd (kilianStep a r) m hm = kilianPrefixProd a m hm * kilianBoundary r m
  | 0, _ => by simp [kilianPrefixProd, kilianBoundary]
  | m + 1, hm => by
    simp only [kilianPrefixProd_succ, kilianPrefixProd_step a r m (Nat.le_of_succ_le hm),
      kilianStep]
    group

/-- Full telescoping product: `∏ (kilianStep a r) = ∏ a`. -/
theorem kilianStep_prod {G : Type*} [Group G] {L : ℕ} (a : Fin L → G) (r : Fin (L - 1) → G) :
    (List.ofFn (kilianStep a r)).prod = (List.ofFn a).prod := by
  simpa [kilianPrefixProd, kilianBoundary] using kilianPrefixProd_step a r L le_rfl

/-- Fiber of length-`L` group tuples whose ordered product equals `target`. -/
abbrev KilianFiber (G : Type*) [Monoid G] (L : ℕ) (target : G) : Type _ :=
  {g : Fin L → G // (List.ofFn g).prod = target}

/-- For `L ≥ 1`, every target element `target : G` has a witness in `KilianFiber G L target`. -/
theorem kilianFiber_nonempty {G : Type*} [Monoid G] {L : ℕ} (hL : 1 ≤ L) (target : G) :
    Nonempty (KilianFiber G L target) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  exact ⟨⟨fun j => if j.val = 0 then target else 1, by simp [List.ofFn_succ, List.prod_eq_one]⟩⟩

private theorem kilianFiberEquiv_left_inv {G : Type*} [Group G] {L : ℕ} (a : Fin L → G)
    (r : Fin (L - 1) → G) :
    (fun g : KilianFiber G L (List.ofFn a).prod => fun t : Fin (L - 1) =>
      (kilianPrefixProd a (t.val + 1) (by omega))⁻¹ *
        kilianPrefixProd g.val (t.val + 1) (by omega)) ⟨kilianStep a r, kilianStep_prod a r⟩ =
      r := funext fun t => by
  dsimp only
  rw [kilianPrefixProd_step a r (t.val + 1) (by omega)]
  simp only [kilianBoundary, Nat.succ_pos, show t.val + 1 < L by omega, and_self, ↓reduceDIte,
    Nat.add_sub_cancel]
  group

private theorem kilianFiberEquiv_right_inv {G : Type*} [Group G] {L : ℕ} (a : Fin L → G)
    (g : KilianFiber G L (List.ofFn a).prod) :
    (⟨kilianStep a fun t =>
        (kilianPrefixProd a (t.val + 1) (by omega))⁻¹ *
          kilianPrefixProd g.val (t.val + 1) (by omega),
      kilianStep_prod a _⟩ : KilianFiber G L (List.ofFn a).prod) = g := by
  apply Subtype.ext
  funext j
  have hbd (m : ℕ) (hm : m ≤ L) :
      kilianBoundary (fun t : Fin (L - 1) =>
        (kilianPrefixProd a (t.val + 1) (by omega))⁻¹ *
          kilianPrefixProd g.val (t.val + 1) (by omega)) m =
        (kilianPrefixProd a m hm)⁻¹ * kilianPrefixProd g.val m hm := by
    cases m with
    | zero => simp [kilianBoundary, kilianPrefixProd]
    | succ k =>
      by_cases hlt : k + 1 < L
      · simp [kilianBoundary, hlt]
      · obtain rfl : L = k + 1 := by omega
        simp only [kilianBoundary, lt_irrefl, and_false, ↓reduceDIte]
        change 1 = (List.ofFn a).prod⁻¹ * (List.ofFn g.val).prod
        rw [g.property, inv_mul_cancel]
  change (kilianBoundary _ j.val)⁻¹ * a j * kilianBoundary _ (j.val + 1) = g.val j
  rw [hbd j.val (Nat.le_of_lt j.isLt), hbd (j.val + 1) j.isLt,
    kilianPrefixProd_succ a j.isLt, kilianPrefixProd_succ g.val j.isLt]
  group

/-- **Exact Kilian fiber bijection**: for any sequence `a : Fin L → G`, Kilian randomization
maps `Fin (L - 1) → G` bijectively onto the product fiber `{g | prod g = prod a}`. -/
def kilianFiberEquiv {G : Type*} [Group G] {L : ℕ} (a : Fin L → G) :
    (Fin (L - 1) → G) ≃ KilianFiber G L (List.ofFn a).prod where
  toFun r := ⟨kilianStep a r, kilianStep_prod a r⟩
  invFun g t :=
    (kilianPrefixProd a (t.val + 1) (by omega))⁻¹ *
      kilianPrefixProd g.val (t.val + 1) (by omega)
  left_inv := kilianFiberEquiv_left_inv a
  right_inv := kilianFiberEquiv_right_inv a

/-- Forward evaluation equation of `kilianFiberEquiv`. -/
@[simp]
theorem kilianFiberEquiv_apply {G : Type*} [Group G] {L : ℕ} (a : Fin L → G)
    (r : Fin (L - 1) → G) :
    ((kilianFiberEquiv a) r).val = kilianStep a r := by
  rfl

/-- Party `i`'s message type in `kilianMonoidPSM`: one group element for each instruction of `P`
reading party `i`'s coordinate. -/
abbrev KilianMsg (k : ℕ) {α G : Type*} (P : MonoidProgram (Fin k) α G) (i : Fin k) : Type _ :=
  {j : Fin P.toList.length // (P.toList[j]).var = i} → G

/-- Equivalence assembling all parties' messages in `kilianMonoidPSM` into the full length-`L`
group tuple. -/
@[expose] def kilianAssemble {k : ℕ} {α G : Type*} (P : MonoidProgram (Fin k) α G) :
    (∀ i : Fin k, KilianMsg k P i) ≃ (Fin P.toList.length → G) where
  toFun m j := m (P.toList[j]).var ⟨j, rfl⟩
  invFun g _ j := g j.val
  left_inv m := by
    funext i ⟨j, hj⟩
    subst hj
    rfl
  right_inv _ := rfl

/-- **Kilian-Randomized Monoid-Program PSM**: given a `MonoidProgram` `P` over a finite group `G`
and target `σ : G`, parties share uniform `r : Fin (L - 1) → G`, party `I_j.var` sends
`r_{j-1}⁻¹ * I_j.eval x * r_j`, and the referee outputs `decide (∏ g_j = σ)`. -/
@[expose] noncomputable def kilianMonoidPSM {k : ℕ} {α G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (P : MonoidProgram (Fin k) α G) (σ : G) :
    PSMScheme (Fin k) (fun _ => α) (KilianMsg k P) (Fin (P.toList.length - 1) → G) Bool where
  randDist := PMF.uniformOfFintype (Fin (P.toList.length - 1) → G)
  enc _ xi r j :=
    (kilianBoundary r j.val.val)⁻¹ * (P.toList[j.val]).select xi *
      kilianBoundary r (j.val.val + 1)
  dec m := decide ((List.ofFn (kilianAssemble P m)).prod = σ)

private theorem kilian_ofFn_eval_prod {k : ℕ} {α G : Type*} [Monoid G]
    (P : MonoidProgram (Fin k) α G) (x : Fin k → α) :
    (List.ofFn (fun j : Fin P.toList.length => (P.toList[j]).eval x)).prod = P.eval x := by
  rw [MonoidProgram.eval_eq_prod]
  exact congrArg List.prod (List.ext_getElem (by simp) fun _ _ _ => by simp)

/-- Exact correctness of `kilianMonoidPSM` for any program `σ`-computing `f` with `σ ≠ 1`. -/
theorem kilianMonoidPSM_correct {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {P : MonoidProgram (Fin k) α G} {σ : G} {f : (Fin k → α) → Bool}
    (hσ : σ ≠ 1) (hcomp : P.Computes σ f) :
    (kilianMonoidPSM P σ).IsCorrect f :=
  (kilianMonoidPSM P σ).isCorrect_of_forall f fun x r => by
    change decide ((List.ofFn
      (kilianStep (fun j : Fin P.toList.length => (P.toList[j]).eval x) r)).prod = σ) = f x
    rw [kilianStep_prod, kilian_ofFn_eval_prod, hcomp x]
    cases f x <;> simp [hσ.symm]

/-- Explicit fiber-uniform simulator for `kilianMonoidPSM`: draws a uniformly random tuple in
`{g : Fin L → G | prod g = if b then σ else 1}` and dispatches entries to parties. -/
@[expose] noncomputable def kilianSim {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (P : MonoidProgram (Fin k) α G) (σ : G) (hL : 1 ≤ P.toList.length) (b : Bool) :
    PMF (∀ i : Fin k, KilianMsg k P i) :=
  haveI : Nonempty (KilianFiber G P.toList.length (if b then σ else 1)) :=
    kilianFiber_nonempty hL (if b then σ else 1)
  (PMF.uniformOfFintype (KilianFiber G P.toList.length (if b then σ else 1))).map
    (fun g => (kilianAssemble P).symm g.val)

/-- The message distribution of `kilianMonoidPSM` on input `x` equals the fiber-uniform simulator
evaluated at `f x` whenever `1 ≤ P.toList.length`. -/
theorem kilianMonoidPSM_msgDist_eq_sim {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {P : MonoidProgram (Fin k) α G} {σ : G} {f : (Fin k → α) → Bool}
    (hL : 1 ≤ P.toList.length) (hcomp : P.Computes σ f) (x : Fin k → α) :
    (kilianMonoidPSM P σ).msgDist x = kilianSim P σ hL (f x) := by
  let a : Fin P.toList.length → G := fun j => (P.toList[j]).eval x
  have : Nonempty (KilianFiber G P.toList.length (if f x then σ else 1)) :=
    kilianFiber_nonempty hL _
  dsimp only [PSMScheme.msgDist, kilianMonoidPSM, kilianSim]
  relabel_uniform ((kilianFiberEquiv a).trans
    (Equiv.subtypeEquivRight fun _ => by rw [kilian_ofFn_eval_prod, hcomp x])) with r
  exact (Equiv.symm_apply_apply (kilianAssemble P) _).symm

/-- Exact perfect privacy of `kilianMonoidPSM` for any program computing `f` (including the
empty program `P.toList.length = 0`, where the message space is a nonempty subsingleton). -/
theorem kilianMonoidPSM_private {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {P : MonoidProgram (Fin k) α G} {σ : G} {f : (Fin k → α) → Bool}
    (hcomp : P.Computes σ f) :
    (kilianMonoidPSM P σ).IsPerfectlyPrivate f := by
  by_cases hL : 1 ≤ P.toList.length
  · exact ⟨kilianSim P σ hL, kilianMonoidPSM_msgDist_eq_sim hL hcomp⟩
  · have h0 : P.toList.length = 0 := by omega
    have : Subsingleton (∀ i : Fin k, KilianMsg k P i) :=
      ⟨fun _ _ => funext fun _ => funext fun j => Fin.elim0 (h0 ▸ j.val)⟩
    let m₀ : ∀ i : Fin k, KilianMsg k P i := fun _ j => Fin.elim0 (h0 ▸ j.val)
    exact ⟨fun _ => PMF.pure m₀, fun _ => eq_of_subsingleton _ _⟩

/-- **Barrington–Kilian `NC¹` PSM Theorem**: every language `L ∈ NC 1` admits a polynomially
bounded function `s : ℕ → ℕ` such that for every input length `n ≥ 1`, there is a permutation
branching program `P` over `Equiv.Perm (Fin 5)` of length at most `s n` whose
`kilianMonoidPSM` is exactly correct and perfectly private for `L.slice n` ([Barrington1989],
[IshaiKushilevitz1997]). -/
theorem barrington_nc1_psm {L : Language Bool} (hL : L ∈ NC 1) :
    ∃ s : ℕ → ℕ, Cslib.PolynomiallyBounded s ∧
      ∀ (n : ℕ) [NeZero n],
        ∃ (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin 5))) (σ : Equiv.Perm (Fin 5)),
          P.toList.length ≤ s n ∧
          (kilianMonoidPSM P σ).IsCorrect (L.slice n) ∧
          (kilianMonoidPSM P σ).IsPerfectlyPrivate (L.slice n) := by
  obtain ⟨s, hs, hbar⟩ := exists_monoidProgram_computes_of_mem_NC_one hL
  let σ : Equiv.Perm (Fin 5) := List.formPerm ([0, 1, 2, 3, 4] : List (Fin 5))
  have hσ : Equiv.Perm.IsFiveCycle σ := Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
  refine ⟨s, hs, fun n _ => ?_⟩
  obtain ⟨P, hPlen, hPcomp⟩ := hbar n σ hσ
  exact ⟨P, σ, hPlen, kilianMonoidPSM_correct hσ.ne_one hPcomp, kilianMonoidPSM_private hPcomp⟩

end KilianIK97

end Cslib.Crypto.Protocols.MPC
