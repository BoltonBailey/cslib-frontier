/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Comp
public import CslibFrontier.Computability.CostedIR.SemEquiv
import CslibFrontier.Foundations.Control.Monad.FindM
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Traverse.FindM
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Machine-Free Map-Order Semantic Equivalence for `CostedIR.Comp`

Extends the machine-free semantic equivalence layer of
`CslibFrontier/Computability/CostedIR/SemEquiv.lean` from pure expressions to monadic programs
`CostedIR.Comp` (`CslibFrontier/Computability/CostedIR/Comp.lean`), establishing that the
association-list order of finite maps (`Ty.map cap k v`) is unobservable through admissible
coin-only programs (`Comp.UsesKeyOrd`), without referencing any `Cslib.WordRAM` representation,
word width, or register realization (`#2205`):

1. **Syntactic admissibility and sampler compatibility (`Comp.UsesKeyOrd`, `SampMapCompatible`):**
   `Comp.UsesKeyOrd keyOrd c` lifts expression-level `UsesKeyOrd` structurally across `Comp`
   constructors. `SampMapCompatible OI SI keyOrd` requires each coin-only sampler `SI.samp s` to
   preserve `WellFormedVal` on its support and to respect `SemEquiv` on well-formed inputs up to the
   quotient `toSemQuot?` (automatic whenever all sampler domains and codomains satisfy
   `Ty.mapFree = true`, via `SampMapCompatible.of_mapFree`).
2. **Quotiented values (`WFVal`, `semQuotSetoid`, `SemQuot`, `toSemQuot?`, `ofSemQuotOpt`):**
   `SemQuot OI keyOrd t` quotients well-formed values by `SemEquiv`, and `toSemQuot?` is the
   quotient map on well-formed values into `Option (SemQuot OI keyOrd t)`, identifying distinct
   well-formed association lists that represent the same finite map (and returning `none` off
   `WellFormedVal`). Specializing `toSemQuot?` to a map-free type makes it injective, with left
   inverse `ofSemQuotOpt` (`bool_pmf_eq_of_toSemQuot`).
3. **Well-formedness and annotation congruence (`Comp.eval_wellFormed`,
   `Comp.pureEval?_congr_envEquiv`, `Comp.costAt_congr_envEquiv`,
   `Comp.queriesAt_congr_envEquiv`):** every `Comp.UsesKeyOrd` coin-only program maps well-formed
   environments to well-formed support values and produces identical `Comp.pureEval?` quotients and
   identical declared input-specialized `Comp.costAt` / `Comp.queriesAt` annotations on `EnvEquiv`
   well-formed environments.
4. **Loop and program evaluation congruence (`Comp.eval_congr_envEquiv`):** `ProbComp.eval` of any
   `Comp.UsesKeyOrd` coin-only program modulo `toSemQuot?` is invariant under `EnvEquiv` on
   well-formed environments, derived from per-loop quotient congruence lemmas
   (`iterate_congr_envEquiv`, `findM_congr_semEquiv`, `anyM_congr_semEquiv`, `mapM_congr_semEquiv`,
   `consumeFirstML_congr_semEquiv`, `foldlM_congr_semEquiv`).

**Scope note:** This module proves no `Cslib.WordRAM` compilation or machine running-time bound
(tracked in `#2205`); `Comp.costAt` and `Comp.queriesAt` are the declared input-specialized
annotations from `Comp.lean`.

## Main definitions

* `Cslib.Computability.CostedIR.Comp.UsesKeyOrd`: syntactic comparator admissibility on `Comp`.
* `Cslib.Computability.CostedIR.WFVal`, `Cslib.Computability.CostedIR.semQuotSetoid`,
  `Cslib.Computability.CostedIR.SemQuot`, `Cslib.Computability.CostedIR.toSemQuot?`,
  `Cslib.Computability.CostedIR.ofSemQuotOpt`: `SemEquiv` quotient of well-formed values, its
  quotient map `toSemQuot?`, and its map-free left inverse `ofSemQuotOpt`.
* `Cslib.Computability.CostedIR.SampMapCompatible`: semantic well-formedness and quotient-congruence
  contract for coin-only samplers.

## Main results

* `Cslib.Computability.CostedIR.toSemQuot?_eq_some`,
  `Cslib.Computability.CostedIR.toSemQuot?_eq_of_semEquiv`,
  `Cslib.Computability.CostedIR.ofSemQuotOpt_toSemQuot?`,
  `Cslib.Computability.CostedIR.bool_pmf_eq_of_toSemQuot`,
  `Cslib.Computability.CostedIR.exists_mem_support_semEquiv_of_map_eq`: quotient and support laws.
* `Cslib.Computability.CostedIR.SampMapCompatible.of_mapFree`: automatic sampler compatibility for
  map-free sampler signatures.
* `Cslib.Computability.CostedIR.wellFormed_iterate`, `Cslib.Computability.CostedIR.wellFormed_mapM`,
  `Cslib.Computability.CostedIR.wellFormed_consumeFirstML`,
  `Cslib.Computability.CostedIR.wellFormed_foldlM`,
  `Cslib.Computability.CostedIR.Comp.eval_wellFormed`: well-formedness preservation for loops and
  coin-only `Comp.eval`.
* `Cslib.Computability.CostedIR.Comp.pureEval?_congr_envEquiv`,
  `Cslib.Computability.CostedIR.Comp.costAt_congr_envEquiv`,
  `Cslib.Computability.CostedIR.Comp.queriesAt_congr_envEquiv`: invariance of pure evaluation and
  input-specialized cost and query annotations on `EnvEquiv` well-formed environments.
* `Cslib.Computability.CostedIR.iterate_congr_envEquiv`,
  `Cslib.Computability.CostedIR.findM_congr_semEquiv`,
  `Cslib.Computability.CostedIR.anyM_congr_semEquiv`,
  `Cslib.Computability.CostedIR.mapM_congr_semEquiv`,
  `Cslib.Computability.CostedIR.consumeFirstML_congr_semEquiv`,
  `Cslib.Computability.CostedIR.foldlM_congr_semEquiv`,
  `Cslib.Computability.CostedIR.Comp.eval_congr_envEquiv`: list-order irrelevance of coin-only
  `Comp.eval` up to `toSemQuot?`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib
open Cslib.ForMathlib.List (findM?_nil findM?_cons)

/-! ## 1. Syntactic Admissibility and Quotiented Values -/

/-- Static admissibility of map comparators in a `CostedIR.Comp` program. -/
@[expose] def Comp.UsesKeyOrd {B : Type} {O : OpSig B} {I : IfaceSig B}
    (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → Prop
  | _, _, .ret e => CostedIR.UsesKeyOrd keyOrd e
  | _, _, .bind c k => c.UsesKeyOrd keyOrd ∧ k.UsesKeyOrd keyOrd
  | _, _, .ite b c d =>
      CostedIR.UsesKeyOrd keyOrd b ∧ c.UsesKeyOrd keyOrd ∧ d.UsesKeyOrd keyOrd
  | _, _, .caseOpt e n s =>
      CostedIR.UsesKeyOrd keyOrd e ∧ n.UsesKeyOrd keyOrd ∧ s.UsesKeyOrd keyOrd
  | _, _, .caseSum e l r =>
      CostedIR.UsesKeyOrd keyOrd e ∧ l.UsesKeyOrd keyOrd ∧ r.UsesKeyOrd keyOrd
  | _, _, .sample _ e | _, _, .query _ e => CostedIR.UsesKeyOrd keyOrd e
  | _, _, .iter _ e body => CostedIR.UsesKeyOrd keyOrd e ∧ body.UsesKeyOrd keyOrd
  | _, _, .findM _ l p | _, _, .anyM _ l p | _, _, .mapM _ l p =>
      CostedIR.UsesKeyOrd keyOrd l ∧ p.UsesKeyOrd keyOrd
  | _, _, .consumeFirstM _ l p mk =>
      CostedIR.UsesKeyOrd keyOrd l ∧ p.UsesKeyOrd keyOrd ∧ CostedIR.UsesKeyOrd keyOrd mk
  | _, _, .foldM _ l z f =>
      CostedIR.UsesKeyOrd keyOrd l ∧ CostedIR.UsesKeyOrd keyOrd z ∧ f.UsesKeyOrd keyOrd

/-- Bundled value together with well-formedness of all nested `.map` components. -/
structure WFVal {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) (t : Ty B) where
  /-- Underlying `CostedIR` value. -/
  val : t.denote S
  /-- Proof that every nested `.map` satisfies `WellFormedVal`. -/
  wf : WellFormedVal OI keyOrd t val

/-- `Setoid` on `WFVal OI keyOrd t` given by `SemEquiv`. -/
@[expose] def semQuotSetoid {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) (t : Ty B) :
    Setoid (WFVal OI keyOrd t) where
  r a b := SemEquiv OI keyOrd t a.val b.val
  iseqv :=
    { refl := fun a => SemEquiv.refl a.wf
      symm := SemEquiv.symm
      trans := SemEquiv.trans }

/-- Quotient of well-formed values by `SemEquiv`. -/
@[expose] def SemQuot {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) (t : Ty B) : Type :=
  Quotient (semQuotSetoid OI keyOrd t)

/-- Quotient map on well-formed values into `Option (SemQuot OI keyOrd t)`, identifying distinct
well-formed association lists that represent the same finite map (and returning `none` off
`WellFormedVal`). It becomes injective when specialized to a map-free type (`ofSemQuotOpt`,
`bool_pmf_eq_of_toSemQuot`). -/
@[expose] noncomputable def toSemQuot? {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) (t : Ty B)
    (v : t.denote S) : Option (SemQuot OI keyOrd t) :=
  letI : Decidable (WellFormedVal OI keyOrd t v) := Classical.propDecidable _
  if hwf : WellFormedVal OI keyOrd t v then
    some (Quotient.mk (semQuotSetoid OI keyOrd t) ⟨v, hwf⟩)
  else none

/-- `toSemQuot?` evaluates to `some` of the quotient class on every well-formed value. -/
theorem toSemQuot?_eq_some {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    {v : t.denote S} (hwf : WellFormedVal OI keyOrd t v) :
    toSemQuot? OI keyOrd t v = some (Quotient.mk (semQuotSetoid OI keyOrd t) ⟨v, hwf⟩) := by
  classical simp only [toSemQuot?, hwf, ↓reduceDIte]; rfl

/-- `toSemQuot?` equates `SemEquiv` well-formed values. -/
theorem toSemQuot?_eq_of_semEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    {v₁ v₂ : t.denote S} (hw₁ : WellFormedVal OI keyOrd t v₁)
    (hw₂ : WellFormedVal OI keyOrd t v₂) (heq : SemEquiv OI keyOrd t v₁ v₂) :
    toSemQuot? OI keyOrd t v₁ = toSemQuot? OI keyOrd t v₂ := by
  rw [toSemQuot?_eq_some hw₁, toSemQuot?_eq_some hw₂]
  exact congrArg some (Quotient.sound heq)

/-- Projects `Option (SemQuot OI keyOrd t)` back to `t.denote S` on map-free types using default
`d`. -/
@[expose] noncomputable def ofSemQuotOpt {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    (ht : t.mapFree = true) (d : t.denote S) (o : Option (SemQuot OI keyOrd t)) : t.denote S :=
  (o.map (Quotient.lift (fun a : WFVal OI keyOrd t => a.val)
    fun _ _ h => (SemEquiv.eq_of_mapFree ht).1 h)).getD d

/-- Projecting `toSemQuot? OI keyOrd t v` on a map-free type recovers `v`. -/
@[simp] theorem ofSemQuotOpt_toSemQuot? {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    (ht : t.mapFree = true) (d v : t.denote S) :
    ofSemQuotOpt (OI := OI) (keyOrd := keyOrd) ht d (toSemQuot? OI keyOrd t v) = v := by
  rw [toSemQuot?_eq_some (WellFormedVal.of_mapFree ht v)]
  rfl

/-- Quotient equality of Boolean `ProbComp` distributions yields equality of their `PMF Bool`
evaluations. -/
theorem bool_pmf_eq_of_toSemQuot {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {p₁ p₂ : ProbComp Bool}
    (h : p₁.eval.map (toSemQuot? OI keyOrd .bool) = p₂.eval.map (toSemQuot? OI keyOrd .bool)) :
    p₁.eval = p₂.eval := by
  have hinj : Function.Injective (toSemQuot? OI keyOrd .bool) := by
    intro a b hab
    have heq := congrArg (ofSemQuotOpt (OI := OI) (keyOrd := keyOrd) rfl false) hab
    exact (ofSemQuotOpt_toSemQuot? (OI := OI) (keyOrd := keyOrd) rfl false a).symm.trans
      (heq.trans (ofSemQuotOpt_toSemQuot? (OI := OI) (keyOrd := keyOrd) rfl false b))
  exact Probability.PMF.map_injective hinj h

/-- Extracting a `SemEquiv`-related point in `p₂.support` from equality of quotiented `PMF`s. -/
theorem exists_mem_support_semEquiv_of_map_eq {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    {p₁ p₂ : ProbComp (t.denote S)}
    (hp₁ : ∀ x ∈ p₁.support, WellFormedVal OI keyOrd t x)
    (hp₂ : ∀ x ∈ p₂.support, WellFormedVal OI keyOrd t x)
    (heq : p₁.eval.map (toSemQuot? OI keyOrd t) = p₂.eval.map (toSemQuot? OI keyOrd t))
    {x : t.denote S} (hx : x ∈ p₁.support) :
    ∃ y ∈ p₂.support, SemEquiv OI keyOrd t x y := by
  have h1 : toSemQuot? OI keyOrd t x ∈ (p₁.eval.map (toSemQuot? OI keyOrd t)).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨x, by rwa [ProbComp.support_eval], rfl⟩
  rw [heq, PMF.mem_support_map_iff] at h1
  obtain ⟨y, hy, hyq⟩ := h1
  rw [ProbComp.support_eval] at hy
  refine ⟨y, hy, ?_⟩
  rw [toSemQuot?_eq_some (hp₂ y hy), toSemQuot?_eq_some (hp₁ x hx)] at hyq
  exact (Quotient.exact (Option.some.inj hyq)).symm

/-! ## 2. Coin-Only Sampler Compatibility (`SampMapCompatible`) -/

/-- Semantic compatibility of a coin-only sampler interpretation `SI : SampInterp S X` with
registered key comparators `keyOrd` under `OI`: samplers preserve `WellFormedVal` on their support
and respect `SemEquiv` on well-formed inputs up to `toSemQuot?`. -/
structure SampMapCompatible {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    (OI : OpsInterp S O) (SI : SampInterp S X)
    (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) : Prop where
  /-- Sampler evaluations preserve `WellFormedVal` on their support. -/
  wellFormed_cod : ∀ s x, WellFormedVal OI keyOrd (X.sDom s) x →
    ∀ y ∈ (SI.samp s x).support, WellFormedVal OI keyOrd (X.sTy s) y
  /-- Sampler evaluations respect `SemEquiv` on well-formed inputs up to `toSemQuot?`. -/
  respects_equiv : ∀ s x y,
    WellFormedVal OI keyOrd (X.sDom s) x → WellFormedVal OI keyOrd (X.sDom s) y →
    SemEquiv OI keyOrd (X.sDom s) x y →
    (SI.samp s x).eval.map (toSemQuot? OI keyOrd (X.sTy s)) =
      (SI.samp s y).eval.map (toSemQuot? OI keyOrd (X.sTy s))

/-- Any `SampInterp` whose samplers have map-free domains and codomains is automatically
`SampMapCompatible`. -/
theorem SampMapCompatible.of_mapFree {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    (OI : OpsInterp S O) (SI : SampInterp S X)
    (keyOrd : (k : Ty B) → Option (MapKeyOrd O k))
    (hmf : ∀ s, (X.sDom s).mapFree = true ∧ (X.sTy s).mapFree = true) :
    SampMapCompatible OI SI keyOrd where
  wellFormed_cod s _ _ _ _ := WellFormedVal.of_mapFree (hmf s).2 _
  respects_equiv s x y _ _ h := by
    rw [SemEquiv.eq_of_mapFree (hmf s).1] at h
    rw [h]

/-! ## 3. Well-Formedness Preservation for Loops and Coin-Only `Comp.eval` -/

private theorem wellFormed_take {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    {xs : List (t.denote S)} (hxs : WellFormedVal OI keyOrd (.list t) xs) (K : ℕ) :
    WellFormedVal OI keyOrd (.list t) (xs.take K) :=
  fun a ha => hxs a (List.mem_of_mem_take ha)

/-- `OracleComp.iterate` preserves `WellFormedVal` when each step does. -/
theorem wellFormed_iterate {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    {step : t.denote S → ProbComp (t.denote S)}
    (hstep : ∀ s, WellFormedVal OI keyOrd t s →
      ∀ s' ∈ (step s).support, WellFormedVal OI keyOrd t s') :
    ∀ (n : ℕ) (s : t.denote S), WellFormedVal OI keyOrd t s →
      ∀ y ∈ (OracleComp.iterate n step s).support, WellFormedVal OI keyOrd t y :=
  fun _ _ hs y hy => OracleComp.iterate_invariant (fun _ => WellFormedVal OI keyOrd t) hs
    (fun _ s' _ hs' next hnext => hstep s' hs' next hnext) y hy

/-- `List.mapM` preserves `WellFormedVal` when its step function does. -/
theorem wellFormed_mapM {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t u : Ty B}
    {f : t.denote S → ProbComp (u.denote S)}
    (hf : ∀ x, WellFormedVal OI keyOrd t x → ∀ y ∈ (f x).support, WellFormedVal OI keyOrd u y) :
    ∀ (xs : List (t.denote S)), WellFormedVal OI keyOrd (.list t) xs →
      ∀ ys ∈ (xs.mapM f).support, WellFormedVal OI keyOrd (.list u) ys := by
  intro xs hxs ys hys y hy
  have hrel := (ProbComp.mem_support_mapM_iff f xs ys).1 (by rwa [ProbComp.support_eval])
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hy
  have hi : i.val < xs.length := hrel.length_eq.symm ▸ i.isLt
  have hsup : ys.get i ∈ (f (xs.get ⟨i.val, hi⟩)).support := by
    rw [← ProbComp.support_eval]
    simpa using hrel.get hi i.isLt
  exact hf _ (hxs _ (List.get_mem _ ⟨i.val, hi⟩)) _ hsup

/-- `consumeFirstML` preserves `WellFormedVal` when its marker function does. -/
theorem wellFormed_consumeFirstML {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    {p : t.denote S → ProbComp Bool} {mk : t.denote S → t.denote S}
    (hmk : ∀ x, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t (mk x)) :
    ∀ (xs : List (t.denote S)), WellFormedVal OI keyOrd (.list t) xs →
      ∀ r ∈ (consumeFirstML p mk xs).support,
        WellFormedVal OI keyOrd (.prod .bool (.list t)) r := by
  intro xs hxs r hr
  obtain ⟨_, hmem⟩ := mem_support_consumeFirstML hr
  refine ⟨trivial, fun y hy => ?_⟩
  rcases hmem y hy with h | ⟨x, hx, rfl⟩
  · exact hxs y h
  · exact hmk x (hxs x hx)

/-- `List.foldlM` preserves `WellFormedVal` when its step function does. -/
theorem wellFormed_foldlM {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t u : Ty B}
    {f : u.denote S → t.denote S → ProbComp (u.denote S)}
    (hf : ∀ acc x, WellFormedVal OI keyOrd u acc → WellFormedVal OI keyOrd t x →
      ∀ acc' ∈ (f acc x).support, WellFormedVal OI keyOrd u acc') :
    ∀ (xs : List (t.denote S)) (z : u.denote S),
      WellFormedVal OI keyOrd (.list t) xs → WellFormedVal OI keyOrd u z →
      ∀ y ∈ (xs.foldlM f z).support, WellFormedVal OI keyOrd u y :=
  fun xs z hxs hz y hy => OracleComp.foldlM_invariant (possible := fun _ => Set.univ) (f := f)
    (xs := xs) (init := z) (fun _ b => WellFormedVal OI keyOrd u b) hz
    (fun _ acc x hx hacc acc' hacc' => hf acc x hacc (hxs x hx) acc' hacc') y hy

/-- Every output in the support of `c.eval OI (IfaceInterp.coinOnly SI) ρ` is `WellFormedVal`. -/
theorem Comp.eval_wellFormed {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    (hsmp : SampMapCompatible OI SI keyOrd) :
    ∀ {Γ : List (Ty B)} {t : Ty B} (c : Comp O (IfaceSig.coinOnly X) Γ t),
      c.UsesKeyOrd keyOrd → ∀ {ρ : Env S Γ}, EnvWellFormed OI keyOrd ρ →
      ∀ y ∈ (c.eval OI (IfaceInterp.coinOnly SI) ρ).support, WellFormedVal OI keyOrd t y := by
  intro Γ t c
  induction c with
  | ret e =>
    intro hu ρ hρ y hy
    simp only [Comp.eval] at hy
    rw [OracleComp.eq_of_mem_supportWith_pure hy]
    exact Expr.eval_wellFormed hord hcompat e hu hρ
  | bind c k ihc ihk =>
    intro hu ρ hρ y hy
    simp only [Comp.eval, OracleComp.mem_supportWith_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact ihk hu.2 (ρ := .cons x ρ) ⟨ihc hu.1 hρ x hx, hρ⟩ y hy
  | ite b _ _ ihc ihd =>
    intro hu ρ hρ y hy; simp only [Comp.eval] at hy
    split at hy; exacts [ihc hu.2.1 hρ y hy, ihd hu.2.2 hρ y hy]
  | caseOpt e _ _ ihn ihs =>
    intro hu ρ hρ y hy; simp only [Comp.eval] at hy; cases h : e.eval OI ρ <;> rw [h] at hy
    · exact ihn hu.2.1 hρ y hy
    · rename_i a
      exact ihs hu.2.2 (ρ := .cons a ρ) ⟨Expr.eval_wellFormed hord hcompat e hu.1 hρ _ h, hρ⟩ y hy
  | caseSum e _ _ ihl ihr =>
    intro hu ρ hρ y hy; simp only [Comp.eval] at hy
    have he := Expr.eval_wellFormed hord hcompat e hu.1 hρ
    cases h : e.eval OI ρ <;> rw [h] at hy he
    · rename_i a; exact ihl hu.2.1 (ρ := .cons a ρ) ⟨he, hρ⟩ y hy
    · rename_i b; exact ihr hu.2.2 (ρ := .cons b ρ) ⟨he, hρ⟩ y hy
  | sample s e =>
    intro hu ρ hρ y hy
    simp only [Comp.eval, IfaceInterp.coinOnly, ProbComp.interpret_unifFin] at hy
    exact hsmp.wellFormed_cod s _ (Expr.eval_wellFormed hord hcompat e hu hρ) y hy
  | query g _ => exact g.elim
  | iter n e body ih =>
    intro hu ρ hρ y hy
    exact wellFormed_iterate (fun a hs _ => ih hu.2 (ρ := .cons a ρ) ⟨hs, hρ⟩ _) n _
      (Expr.eval_wellFormed hord hcompat e hu.1 hρ) y hy
  | findM K l _ _ =>
    intro hu ρ hρ y hy a ha
    have hl := Expr.eval_wellFormed hord hcompat l hu.1 hρ
    exact hl a (List.mem_of_mem_take
      (OracleComp.mem_of_some_mem_supportWith_findM? (Option.mem_def.1 ha ▸ hy)))
  | anyM _ _ _ _ => intro _ _ _ _ _; trivial
  | mapM K l f ih =>
    intro hu ρ hρ ys hys
    exact wellFormed_mapM (fun a hx _ => ih hu.2 (ρ := .cons a ρ) ⟨hx, hρ⟩ _) _
      (wellFormed_take (Expr.eval_wellFormed hord hcompat l hu.1 hρ) K) ys hys
  | consumeFirstM K l _ mk _ =>
    intro hu ρ hρ r hr
    exact wellFormed_consumeFirstML
      (fun x hx => Expr.eval_wellFormed hord hcompat mk hu.2.2 (ρ := .cons x ρ) ⟨hx, hρ⟩) _
      (wellFormed_take (Expr.eval_wellFormed hord hcompat l hu.1 hρ) K) r hr
  | foldM K l z f ih =>
    intro hu ρ hρ y hy
    exact wellFormed_foldlM
      (fun acc x ha hx _ => ih hu.2.2 (ρ := .cons x (.cons acc ρ)) ⟨hx, ha, hρ⟩ _) _ _
      (wellFormed_take (Expr.eval_wellFormed hord hcompat l hu.1 hρ) K)
      (Expr.eval_wellFormed hord hcompat z hu.2.1 hρ) y hy

/-! ## 4. Congruence of `pureEval?`, `costAt`, and `queriesAt` Modulo `EnvEquiv` -/

/-- `Comp.pureEval?` returns `none` on both sides or `SemEquiv` well-formed values on `EnvEquiv`
well-formed environments. -/
theorem Comp.pureEval?_congr_envEquiv {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd) :
    ∀ {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t),
      c.UsesKeyOrd keyOrd → ∀ {ρ₁ ρ₂ : Env S Γ},
      EnvWellFormed OI keyOrd ρ₁ → EnvWellFormed OI keyOrd ρ₂ → EnvEquiv OI keyOrd ρ₁ ρ₂ →
      (c.pureEval? OI ρ₁ = none ∧ c.pureEval? OI ρ₂ = none) ∨
        ∃ x₁ x₂, c.pureEval? OI ρ₁ = some x₁ ∧ c.pureEval? OI ρ₂ = some x₂ ∧
          WellFormedVal OI keyOrd t x₁ ∧ WellFormedVal OI keyOrd t x₂ ∧ SemEquiv OI keyOrd t x₁ x₂
  | _, _, .ret e, hu, _, _, hw₁, hw₂, heq =>
    Or.inr ⟨_, _, rfl, rfl, Expr.eval_wellFormed hord hcompat e hu hw₁,
      Expr.eval_wellFormed hord hcompat e hu hw₂,
      Expr.eval_congr_envEquiv hord hcompat e hu hw₁ hw₂ heq⟩
  | _, _, .bind c k, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    rcases Comp.pureEval?_congr_envEquiv hord hcompat c hu.1 hw₁ hw₂ heq with ⟨h1, h2⟩ |
        ⟨a₁, a₂, ha1, ha2, hwa1, hwa2, haeq⟩
    · exact Or.inl ⟨by simp [Comp.pureEval?, h1], by simp [Comp.pureEval?, h2]⟩
    · simp only [Comp.pureEval?, ha1, ha2, Option.bind_some]
      exact Comp.pureEval?_congr_envEquiv hord hcompat k hu.2
        (ρ₁ := .cons a₁ ρ₁) (ρ₂ := .cons a₂ ρ₂) ⟨hwa1, hw₁⟩ ⟨hwa2, hw₂⟩ ⟨haeq, heq⟩
  | _, _, .ite b c d, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    have hb := Expr.eval_congr_envEquiv hord hcompat b hu.1 hw₁ hw₂ heq
    simp only [SemEquiv] at hb; simp only [Comp.pureEval?, hb]
    cases b.eval OI ρ₂
    · exact Comp.pureEval?_congr_envEquiv hord hcompat d hu.2.2 hw₁ hw₂ heq
    · exact Comp.pureEval?_congr_envEquiv hord hcompat c hu.2.1 hw₁ hw₂ heq
  | _, _, .caseOpt e n s, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    simp only [Comp.pureEval?]
    exact SemEquiv.caseOpt_cases hw₁ hw₂ heq (Expr.eval_wellFormed hord hcompat e hu.1 hw₁)
      (Expr.eval_wellFormed hord hcompat e hu.1 hw₂)
      (Expr.eval_congr_envEquiv hord hcompat e hu.1 hw₁ hw₂ heq)
      (fun o₁ o₂ =>
        let r₁ := match o₁ with | none => n.pureEval? OI ρ₁ | some x => s.pureEval? OI (.cons x ρ₁)
        let r₂ := match o₂ with | none => n.pureEval? OI ρ₂ | some x => s.pureEval? OI (.cons x ρ₂)
        (r₁ = none ∧ r₂ = none) ∨
          ∃ x₁ x₂, r₁ = some x₁ ∧ r₂ = some x₂ ∧ WellFormedVal OI keyOrd _ x₁ ∧
            WellFormedVal OI keyOrd _ x₂ ∧ SemEquiv OI keyOrd _ x₁ x₂)
      (Comp.pureEval?_congr_envEquiv hord hcompat n hu.2.1 hw₁ hw₂ heq)
      fun hw₁' hw₂' heq' => Comp.pureEval?_congr_envEquiv hord hcompat s hu.2.2 hw₁' hw₂' heq'
  | _, _, .caseSum e l r, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    simp only [Comp.pureEval?]
    exact SemEquiv.caseSum_cases hw₁ hw₂ heq (Expr.eval_wellFormed hord hcompat e hu.1 hw₁)
      (Expr.eval_wellFormed hord hcompat e hu.1 hw₂)
      (Expr.eval_congr_envEquiv hord hcompat e hu.1 hw₁ hw₂ heq)
      (fun x₁ x₂ =>
        let r₁ := match x₁ with
          | .inl a => l.pureEval? OI (.cons a ρ₁) | .inr b => r.pureEval? OI (.cons b ρ₁)
        let r₂ := match x₂ with
          | .inl a => l.pureEval? OI (.cons a ρ₂) | .inr b => r.pureEval? OI (.cons b ρ₂)
        (r₁ = none ∧ r₂ = none) ∨
          ∃ y₁ y₂, r₁ = some y₁ ∧ r₂ = some y₂ ∧ WellFormedVal OI keyOrd _ y₁ ∧
            WellFormedVal OI keyOrd _ y₂ ∧ SemEquiv OI keyOrd _ y₁ y₂)
      (fun hw₁' hw₂' heq' => Comp.pureEval?_congr_envEquiv hord hcompat l hu.2.1 hw₁' hw₂' heq')
      fun hw₁' hw₂' heq' => Comp.pureEval?_congr_envEquiv hord hcompat r hu.2.2 hw₁' hw₂' heq'
  | _, _, .sample _ _, _, _, _, _, _, _ | _, _, .query _ _, _, _, _, _, _, _
  | _, _, .iter _ _ _, _, _, _, _, _, _ | _, _, .findM _ _ _, _, _, _, _, _, _
  | _, _, .anyM _ _ _, _, _, _, _, _, _ | _, _, .mapM _ _ _, _, _, _, _, _, _
  | _, _, .consumeFirstM _ _ _ _, _, _, _, _, _, _ | _, _, .foldM _ _ _ _, _, _, _, _, _, _ =>
    Or.inl ⟨rfl, rfl⟩

/-- Admissible `Comp` programs have identical `Comp.costAt` on `EnvEquiv` well-formed
environments. -/
theorem Comp.costAt_congr_envEquiv {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd) :
    ∀ {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t),
      c.UsesKeyOrd keyOrd → ∀ {ρ₁ ρ₂ : Env S Γ},
      EnvWellFormed OI keyOrd ρ₁ → EnvWellFormed OI keyOrd ρ₂ → EnvEquiv OI keyOrd ρ₁ ρ₂ →
      c.costAt OI ρ₁ = c.costAt OI ρ₂
  | _, _, .ret e, hu, _, _, hw₁, hw₂, heq => by
    simp only [Comp.costAt, Expr.costAt_congr_envEquiv hord hcompat e hu hw₁ hw₂ heq]
  | _, _, .bind c k, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    simp only [Comp.costAt, Comp.costAt_congr_envEquiv hord hcompat c hu.1 hw₁ hw₂ heq]
    rcases Comp.pureEval?_congr_envEquiv hord hcompat c hu.1 hw₁ hw₂ heq with ⟨h1, h2⟩ |
        ⟨a₁, a₂, ha1, ha2, hwa1, hwa2, haeq⟩
    · simp only [h1, h2]
    · simp only [ha1, ha2]
      rw [Comp.costAt_congr_envEquiv hord hcompat k hu.2
        (ρ₁ := .cons a₁ ρ₁) (ρ₂ := .cons a₂ ρ₂) ⟨hwa1, hw₁⟩ ⟨hwa2, hw₂⟩ ⟨haeq, heq⟩]
  | _, _, .ite b c d, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    have hb := Expr.eval_congr_envEquiv hord hcompat b hu.1 hw₁ hw₂ heq
    simp only [SemEquiv] at hb
    simp only [Comp.costAt, Expr.costAt_congr_envEquiv hord hcompat b hu.1 hw₁ hw₂ heq, hb]
    cases b.eval OI ρ₂ <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Comp.costAt_congr_envEquiv hord hcompat d hu.2.2 hw₁ hw₂ heq,
      Comp.costAt_congr_envEquiv hord hcompat c hu.2.1 hw₁ hw₂ heq]
  | _, _, .caseOpt e n s, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    simp only [Comp.costAt, Expr.costAt_congr_envEquiv hord hcompat e hu.1 hw₁ hw₂ heq]
    exact congrArg (e.costAt OI ρ₂ + · + 1) <|
      SemEquiv.caseOpt_cases hw₁ hw₂ heq (Expr.eval_wellFormed hord hcompat e hu.1 hw₁)
        (Expr.eval_wellFormed hord hcompat e hu.1 hw₂)
        (Expr.eval_congr_envEquiv hord hcompat e hu.1 hw₁ hw₂ heq)
        (fun o₁ o₂ =>
          (match o₁ with | none => n.costAt OI ρ₁ | some x => s.costAt OI (.cons x ρ₁)) =
          (match o₂ with | none => n.costAt OI ρ₂ | some x => s.costAt OI (.cons x ρ₂)))
        (Comp.costAt_congr_envEquiv hord hcompat n hu.2.1 hw₁ hw₂ heq)
        fun hw₁' hw₂' heq' => Comp.costAt_congr_envEquiv hord hcompat s hu.2.2 hw₁' hw₂' heq'
  | _, _, .caseSum e l r, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    simp only [Comp.costAt, Expr.costAt_congr_envEquiv hord hcompat e hu.1 hw₁ hw₂ heq]
    exact congrArg (e.costAt OI ρ₂ + · + 1) <|
      SemEquiv.caseSum_cases hw₁ hw₂ heq (Expr.eval_wellFormed hord hcompat e hu.1 hw₁)
        (Expr.eval_wellFormed hord hcompat e hu.1 hw₂)
        (Expr.eval_congr_envEquiv hord hcompat e hu.1 hw₁ hw₂ heq)
        (fun x₁ x₂ =>
          (match x₁ with
            | .inl x => l.costAt OI (.cons x ρ₁) | .inr y => r.costAt OI (.cons y ρ₁)) =
          (match x₂ with
            | .inl x => l.costAt OI (.cons x ρ₂) | .inr y => r.costAt OI (.cons y ρ₂)))
        (fun hw₁' hw₂' heq' => Comp.costAt_congr_envEquiv hord hcompat l hu.2.1 hw₁' hw₂' heq')
        fun hw₁' hw₂' heq' => Comp.costAt_congr_envEquiv hord hcompat r hu.2.2 hw₁' hw₂' heq'
  | _, _, .sample _ e, hu, _, _, hw₁, hw₂, heq | _, _, .query _ e, hu, _, _, hw₁, hw₂, heq => by
    simp only [Comp.costAt, Expr.costAt_congr_envEquiv hord hcompat e hu hw₁ hw₂ heq]
  | _, _, .iter _ e _, hu, _, _, hw₁, hw₂, heq | _, _, .findM _ e _, hu, _, _, hw₁, hw₂, heq
  | _, _, .anyM _ e _, hu, _, _, hw₁, hw₂, heq | _, _, .mapM _ e _, hu, _, _, hw₁, hw₂, heq
  | _, _, .consumeFirstM _ e _ _, hu, _, _, hw₁, hw₂, heq => by
    simp only [Comp.costAt, Expr.costAt_congr_envEquiv hord hcompat e hu.1 hw₁ hw₂ heq]
  | _, _, .foldM _ l z _, hu, _, _, hw₁, hw₂, heq => by
    simp only [Comp.costAt, Expr.costAt_congr_envEquiv hord hcompat l hu.1 hw₁ hw₂ heq,
      Expr.costAt_congr_envEquiv hord hcompat z hu.2.1 hw₁ hw₂ heq]

/-- Admissible `Comp` programs have identical `Comp.queriesAt` on `EnvEquiv` well-formed
environments. -/
theorem Comp.queriesAt_congr_envEquiv {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    (qw : I.Tag → ℕ) (qws : I.smp.Samp → ℕ) :
    ∀ {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t),
      c.UsesKeyOrd keyOrd → ∀ {ρ₁ ρ₂ : Env S Γ},
      EnvWellFormed OI keyOrd ρ₁ → EnvWellFormed OI keyOrd ρ₂ → EnvEquiv OI keyOrd ρ₁ ρ₂ →
      c.queriesAt OI qw qws ρ₁ = c.queriesAt OI qw qws ρ₂
  | _, _, .ret _, _, _, _, _, _, _ | _, _, .sample _ _, _, _, _, _, _, _
  | _, _, .query _ _, _, _, _, _, _, _ | _, _, .iter _ _ _, _, _, _, _, _, _
  | _, _, .findM _ _ _, _, _, _, _, _, _ | _, _, .anyM _ _ _, _, _, _, _, _, _
  | _, _, .mapM _ _ _, _, _, _, _, _, _ | _, _, .consumeFirstM _ _ _ _, _, _, _, _, _, _
  | _, _, .foldM _ _ _ _, _, _, _, _, _, _ => rfl
  | _, _, .bind c k, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    simp only [Comp.queriesAt,
      Comp.queriesAt_congr_envEquiv hord hcompat qw qws c hu.1 hw₁ hw₂ heq]
    rcases Comp.pureEval?_congr_envEquiv hord hcompat c hu.1 hw₁ hw₂ heq with ⟨h1, h2⟩ |
        ⟨a₁, a₂, ha1, ha2, hwa1, hwa2, haeq⟩
    · simp only [h1, h2]
    · simp only [ha1, ha2]
      rw [Comp.queriesAt_congr_envEquiv hord hcompat qw qws k hu.2
        (ρ₁ := .cons a₁ ρ₁) (ρ₂ := .cons a₂ ρ₂) ⟨hwa1, hw₁⟩ ⟨hwa2, hw₂⟩ ⟨haeq, heq⟩]
  | _, _, .ite b c d, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    have hb := Expr.eval_congr_envEquiv hord hcompat b hu.1 hw₁ hw₂ heq
    simp only [SemEquiv] at hb; simp only [Comp.queriesAt, hb]
    cases b.eval OI ρ₂
    · exact Comp.queriesAt_congr_envEquiv hord hcompat qw qws d hu.2.2 hw₁ hw₂ heq
    · exact Comp.queriesAt_congr_envEquiv hord hcompat qw qws c hu.2.1 hw₁ hw₂ heq
  | _, _, .caseOpt e n s, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    simp only [Comp.queriesAt]
    exact SemEquiv.caseOpt_cases hw₁ hw₂ heq (Expr.eval_wellFormed hord hcompat e hu.1 hw₁)
      (Expr.eval_wellFormed hord hcompat e hu.1 hw₂)
      (Expr.eval_congr_envEquiv hord hcompat e hu.1 hw₁ hw₂ heq)
      (fun o₁ o₂ =>
        (match o₁ with
          | none => n.queriesAt OI qw qws ρ₁
          | some x => s.queriesAt OI qw qws (.cons x ρ₁)) =
        (match o₂ with
          | none => n.queriesAt OI qw qws ρ₂
          | some x => s.queriesAt OI qw qws (.cons x ρ₂)))
      (Comp.queriesAt_congr_envEquiv hord hcompat qw qws n hu.2.1 hw₁ hw₂ heq)
      fun hw₁' hw₂' heq' =>
        Comp.queriesAt_congr_envEquiv hord hcompat qw qws s hu.2.2 hw₁' hw₂' heq'
  | _, _, .caseSum e l r, hu, ρ₁, ρ₂, hw₁, hw₂, heq => by
    simp only [Comp.queriesAt]
    exact SemEquiv.caseSum_cases hw₁ hw₂ heq (Expr.eval_wellFormed hord hcompat e hu.1 hw₁)
      (Expr.eval_wellFormed hord hcompat e hu.1 hw₂)
      (Expr.eval_congr_envEquiv hord hcompat e hu.1 hw₁ hw₂ heq)
      (fun x₁ x₂ =>
        (match x₁ with
          | .inl x => l.queriesAt OI qw qws (.cons x ρ₁)
          | .inr y => r.queriesAt OI qw qws (.cons y ρ₁)) =
        (match x₂ with
          | .inl x => l.queriesAt OI qw qws (.cons x ρ₂)
          | .inr y => r.queriesAt OI qw qws (.cons y ρ₂)))
      (fun hw₁' hw₂' heq' =>
        Comp.queriesAt_congr_envEquiv hord hcompat qw qws l hu.2.1 hw₁' hw₂' heq')
      fun hw₁' hw₂' heq' =>
        Comp.queriesAt_congr_envEquiv hord hcompat qw qws r hu.2.2 hw₁' hw₂' heq'

/-! ## 5. Loop Congruence and Coin-Only `Comp.eval` Congruence Modulo `toSemQuot?` -/

private theorem eval_bind_map_semQuot_side {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t u : Ty B}
    (p : ProbComp (t.denote S)) (k : t.denote S → ProbComp (u.denote S))
    (hp : ∀ x ∈ p.support, WellFormedVal OI keyOrd t x)
    (hk : ∀ x y, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t y →
      SemEquiv OI keyOrd t x y →
      (k x).eval.map (toSemQuot? OI keyOrd u) = (k y).eval.map (toSemQuot? OI keyOrd u)) :
    (p >>= k).eval.map (toSemQuot? OI keyOrd u) =
      (p.eval.map (toSemQuot? OI keyOrd t)).bind fun
        | none => PMF.pure none
        | some q => (k (Quotient.out q).val).eval.map (toSemQuot? OI keyOrd u) := by
  rw [ProbComp.eval_bind, PMF.map_bind, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  rw [ProbComp.support_eval] at hx
  have hxwf := hp x hx
  let qx : SemQuot OI keyOrd t := Quotient.mk (semQuotSetoid OI keyOrd t) ⟨x, hxwf⟩
  rw [Function.comp_apply, toSemQuot?_eq_some hxwf]
  exact (hk qx.out.val x qx.out.wf hxwf (Quotient.exact (Quotient.out_eq qx))).symm

private theorem eval_bind_map_semQuot {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t u : Ty B}
    (p₁ p₂ : ProbComp (t.denote S)) (k₁ k₂ : t.denote S → ProbComp (u.denote S))
    (hp₁ : ∀ x ∈ p₁.support, WellFormedVal OI keyOrd t x)
    (hp₂ : ∀ x ∈ p₂.support, WellFormedVal OI keyOrd t x)
    (hp : p₁.eval.map (toSemQuot? OI keyOrd t) = p₂.eval.map (toSemQuot? OI keyOrd t))
    (hk : ∀ x y, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t y →
      SemEquiv OI keyOrd t x y →
      (k₁ x).eval.map (toSemQuot? OI keyOrd u) = (k₂ y).eval.map (toSemQuot? OI keyOrd u)) :
    (p₁ >>= k₁).eval.map (toSemQuot? OI keyOrd u) =
      (p₂ >>= k₂).eval.map (toSemQuot? OI keyOrd u) := by
  have hk₁ : ∀ x y, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t y →
      SemEquiv OI keyOrd t x y →
      (k₁ x).eval.map (toSemQuot? OI keyOrd u) = (k₁ y).eval.map (toSemQuot? OI keyOrd u) :=
    fun x y hx hy hxy => (hk x y hx hy hxy).trans (hk y y hy hy (SemEquiv.refl hy)).symm
  have hk₂ : ∀ x y, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t y →
      SemEquiv OI keyOrd t x y →
      (k₂ x).eval.map (toSemQuot? OI keyOrd u) = (k₂ y).eval.map (toSemQuot? OI keyOrd u) :=
    fun x y hx hy hxy => (hk x x hx hx (SemEquiv.refl hx)).symm.trans (hk x y hx hy hxy)
  rw [eval_bind_map_semQuot_side p₁ k₁ hp₁ hk₁, eval_bind_map_semQuot_side p₂ k₂ hp₂ hk₂, hp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun o _ => ?_
  cases o with
  | none => rfl
  | some q => exact hk _ _ q.out.wf q.out.wf (SemEquiv.refl q.out.wf)

/-- `OracleComp.iterate` respects `SemEquiv` modulo `toSemQuot?` when its step does. -/
theorem iterate_congr_envEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    {step₁ step₂ : t.denote S → ProbComp (t.denote S)}
    (hwf₁ : ∀ s, WellFormedVal OI keyOrd t s →
      ∀ s' ∈ (step₁ s).support, WellFormedVal OI keyOrd t s')
    (hwf₂ : ∀ s, WellFormedVal OI keyOrd t s →
      ∀ s' ∈ (step₂ s).support, WellFormedVal OI keyOrd t s')
    (hstep : ∀ s₁ s₂, WellFormedVal OI keyOrd t s₁ → WellFormedVal OI keyOrd t s₂ →
      SemEquiv OI keyOrd t s₁ s₂ →
      (step₁ s₁).eval.map (toSemQuot? OI keyOrd t) =
        (step₂ s₂).eval.map (toSemQuot? OI keyOrd t)) :
    ∀ (n : ℕ) {s₁ s₂ : t.denote S},
      WellFormedVal OI keyOrd t s₁ → WellFormedVal OI keyOrd t s₂ → SemEquiv OI keyOrd t s₁ s₂ →
      (ProbComp.eval (OracleComp.iterate n step₁ s₁)).map (toSemQuot? OI keyOrd t) =
        (ProbComp.eval (OracleComp.iterate n step₂ s₂)).map (toSemQuot? OI keyOrd t)
  | 0, _, _, h1, h2, heq => by
    simp only [OracleComp.iterate_zero, ProbComp.eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (toSemQuot?_eq_of_semEquiv h1 h2 heq)
  | n + 1, s₁, s₂, h1, h2, heq => by
    simp only [OracleComp.iterate_succ_bind]
    exact eval_bind_map_semQuot (step₁ s₁) (step₂ s₂) _ _ (hwf₁ s₁ h1) (hwf₂ s₂ h2)
      (hstep s₁ s₂ h1 h2 heq) fun _ _ hy₁ hy₂ hy =>
        iterate_congr_envEquiv hwf₁ hwf₂ hstep n hy₁ hy₂ hy

/-- `List.findM?` respects `SemEquiv` modulo `toSemQuot?` when its predicate agrees. -/
theorem findM_congr_semEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    {p₁ p₂ : t.denote S → ProbComp Bool}
    (hp : ∀ x y, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t y →
      SemEquiv OI keyOrd t x y → (p₁ x).eval = (p₂ y).eval) :
    ∀ {xs₁ xs₂ : List (t.denote S)},
      WellFormedVal OI keyOrd (.list t) xs₁ → WellFormedVal OI keyOrd (.list t) xs₂ →
      SemEquiv OI keyOrd (.list t) xs₁ xs₂ →
      (xs₁.findM? p₁).eval.map (toSemQuot? OI keyOrd (.opt t)) =
        (xs₂.findM? p₂).eval.map (toSemQuot? OI keyOrd (.opt t))
  | [], [], _, _, .nil => by simp only [findM?_nil, ProbComp.eval_pure, PMF.pure_map]
  | a :: xs₁, b :: xs₂, h1, h2, .cons hab htl => by
    simp only [findM?_cons, ProbComp.eval_bind, PMF.map_bind]
    have ha1 := h1 a List.mem_cons_self
    have hb2 := h2 b List.mem_cons_self
    rw [hp a b ha1 hb2 hab]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun flag _ => ?_
    cases flag
    · exact findM_congr_semEquiv hp (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
        (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) htl
    · simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
      exact congrArg PMF.pure (toSemQuot?_eq_of_semEquiv (t := .opt t)
        (fun _ h => by cases h; exact ha1) (fun _ h => by cases h; exact hb2)
        (Or.inr ⟨a, b, rfl, rfl, hab⟩))

/-- `List.anyM` respects `SemEquiv` when its predicate agrees. -/
theorem anyM_congr_semEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    {p₁ p₂ : t.denote S → ProbComp Bool}
    (hp : ∀ x y, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t y →
      SemEquiv OI keyOrd t x y → (p₁ x).eval = (p₂ y).eval) :
    ∀ {xs₁ xs₂ : List (t.denote S)},
      WellFormedVal OI keyOrd (.list t) xs₁ → WellFormedVal OI keyOrd (.list t) xs₂ →
      SemEquiv OI keyOrd (.list t) xs₁ xs₂ → (xs₁.anyM p₁).eval = (xs₂.anyM p₂).eval
  | [], [], _, _, .nil => by simp only [List.anyM_nil]
  | a :: xs₁, b :: xs₂, h1, h2, .cons hab htl => by
    simp only [List.anyM_cons, ProbComp.eval_bind]
    rw [hp a b (h1 a List.mem_cons_self) (h2 b List.mem_cons_self) hab]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun flag _ => ?_
    cases flag
    · exact anyM_congr_semEquiv hp (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
        (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) htl
    · rfl

/-- `List.mapM` respects `SemEquiv` modulo `toSemQuot?` when its step function does. -/
theorem mapM_congr_semEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t u : Ty B}
    {f₁ f₂ : t.denote S → ProbComp (u.denote S)}
    (hwf₁ : ∀ x, WellFormedVal OI keyOrd t x → ∀ y ∈ (f₁ x).support, WellFormedVal OI keyOrd u y)
    (hwf₂ : ∀ x, WellFormedVal OI keyOrd t x → ∀ y ∈ (f₂ x).support, WellFormedVal OI keyOrd u y)
    (hf : ∀ x y, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t y →
      SemEquiv OI keyOrd t x y →
      (f₁ x).eval.map (toSemQuot? OI keyOrd u) = (f₂ y).eval.map (toSemQuot? OI keyOrd u)) :
    ∀ {xs₁ xs₂ : List (t.denote S)},
      WellFormedVal OI keyOrd (.list t) xs₁ → WellFormedVal OI keyOrd (.list t) xs₂ →
      SemEquiv OI keyOrd (.list t) xs₁ xs₂ →
      (xs₁.mapM f₁).eval.map (toSemQuot? OI keyOrd (.list u)) =
        (xs₂.mapM f₂).eval.map (toSemQuot? OI keyOrd (.list u))
  | [], [], _, _, .nil => by simp only [List.mapM_nil, ProbComp.eval_pure, PMF.pure_map]
  | a :: xs₁, b :: xs₂, h1, h2, .cons hab htl => by
    simp only [List.mapM_cons]
    refine eval_bind_map_semQuot (t := u) (u := .list u) (f₁ a) (f₂ b) _ _
      (hwf₁ a (h1 a List.mem_cons_self)) (hwf₂ b (h2 b List.mem_cons_self))
      (hf a b (h1 a List.mem_cons_self) (h2 b List.mem_cons_self) hab) fun y₁ y₂ hy₁ hy₂ hy => ?_
    refine eval_bind_map_semQuot (t := .list u) (u := .list u) (xs₁.mapM f₁) (xs₂.mapM f₂) _ _
      (wellFormed_mapM hwf₁ xs₁ (fun z hz => h1 z (List.mem_cons_of_mem _ hz)))
      (wellFormed_mapM hwf₂ xs₂ (fun z hz => h2 z (List.mem_cons_of_mem _ hz)))
      (mapM_congr_semEquiv hwf₁ hwf₂ hf (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
        (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) htl)
      fun ys₁ ys₂ hys₁ hys₂ hys => by
        simp only [ProbComp.eval_pure, PMF.pure_map]
        exact congrArg PMF.pure (toSemQuot?_eq_of_semEquiv (t := .list u)
          (fun z hz => by rcases List.mem_cons.1 hz with rfl | hz; exacts [hy₁, hys₁ z hz])
          (fun z hz => by rcases List.mem_cons.1 hz with rfl | hz; exacts [hy₂, hys₂ z hz])
          (List.Forall₂.cons hy hys))

/-- `consumeFirstML` respects `SemEquiv` modulo `toSemQuot?` when its predicate and marker do. -/
theorem consumeFirstML_congr_semEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t : Ty B}
    {p₁ p₂ : t.denote S → ProbComp Bool} {mk₁ mk₂ : t.denote S → t.denote S}
    (hwm₁ : ∀ x, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t (mk₁ x))
    (hwm₂ : ∀ x, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t (mk₂ x))
    (hp : ∀ x y, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t y →
      SemEquiv OI keyOrd t x y → (p₁ x).eval = (p₂ y).eval)
    (hmk : ∀ x y, WellFormedVal OI keyOrd t x → WellFormedVal OI keyOrd t y →
      SemEquiv OI keyOrd t x y → SemEquiv OI keyOrd t (mk₁ x) (mk₂ y)) :
    ∀ {xs₁ xs₂ : List (t.denote S)},
      WellFormedVal OI keyOrd (.list t) xs₁ → WellFormedVal OI keyOrd (.list t) xs₂ →
      SemEquiv OI keyOrd (.list t) xs₁ xs₂ →
      (consumeFirstML p₁ mk₁ xs₁).eval.map (toSemQuot? OI keyOrd (.prod .bool (.list t))) =
        (consumeFirstML p₂ mk₂ xs₂).eval.map (toSemQuot? OI keyOrd (.prod .bool (.list t)))
  | [], [], _, _, .nil => by simp only [consumeFirstML, ProbComp.eval_pure, PMF.pure_map]
  | a :: xs₁, b :: xs₂, h1, h2, .cons hab htl => by
    simp only [consumeFirstML, ProbComp.eval_bind, PMF.map_bind]
    have ha1 := h1 a List.mem_cons_self; have hb2 := h2 b List.mem_cons_self
    rw [hp a b ha1 hb2 hab]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun flag _ => ?_
    cases flag
    · refine eval_bind_map_semQuot (t := .prod .bool (.list t)) (u := .prod .bool (.list t))
        (consumeFirstML p₁ mk₁ xs₁) (consumeFirstML p₂ mk₂ xs₂) _ _
        (wellFormed_consumeFirstML hwm₁ xs₁ (fun z hz => h1 z (List.mem_cons_of_mem _ hz)))
        (wellFormed_consumeFirstML hwm₂ xs₂ (fun z hz => h2 z (List.mem_cons_of_mem _ hz)))
        (consumeFirstML_congr_semEquiv hwm₁ hwm₂ hp hmk
          (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
          (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) htl)
        fun r₁ r₂ hr₁ hr₂ hr => by
          simp only [ProbComp.eval_pure, PMF.pure_map]
          exact congrArg PMF.pure (toSemQuot?_eq_of_semEquiv (t := .prod .bool (.list t))
            ⟨trivial, fun z hz => by
              rcases List.mem_cons.1 hz with rfl | hz; exacts [ha1, hr₁.2 z hz]⟩
            ⟨trivial, fun z hz => by
              rcases List.mem_cons.1 hz with rfl | hz; exacts [hb2, hr₂.2 z hz]⟩
            ⟨hr.1, List.Forall₂.cons hab hr.2⟩)
    · simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
      refine congrArg PMF.pure (toSemQuot?_eq_of_semEquiv (t := .prod .bool (.list t))
        ⟨trivial, fun z hz => by
          rcases List.mem_cons.1 hz with rfl | hz
          exacts [hwm₁ a ha1, h1 z (List.mem_cons_of_mem _ hz)]⟩
        ⟨trivial, fun z hz => by
          rcases List.mem_cons.1 hz with rfl | hz
          exacts [hwm₂ b hb2, h2 z (List.mem_cons_of_mem _ hz)]⟩
        ⟨rfl, List.Forall₂.cons (hmk a b ha1 hb2 hab) htl⟩)

/-- `List.foldlM` respects `SemEquiv` modulo `toSemQuot?` when its step function does. -/
theorem foldlM_congr_semEquiv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {t u : Ty B}
    {f₁ f₂ : u.denote S → t.denote S → ProbComp (u.denote S)}
    (hwf₁ : ∀ acc x, WellFormedVal OI keyOrd u acc → WellFormedVal OI keyOrd t x →
      ∀ acc' ∈ (f₁ acc x).support, WellFormedVal OI keyOrd u acc')
    (hwf₂ : ∀ acc x, WellFormedVal OI keyOrd u acc → WellFormedVal OI keyOrd t x →
      ∀ acc' ∈ (f₂ acc x).support, WellFormedVal OI keyOrd u acc')
    (hf : ∀ acc₁ acc₂ x₁ x₂, WellFormedVal OI keyOrd u acc₁ → WellFormedVal OI keyOrd u acc₂ →
      WellFormedVal OI keyOrd t x₁ → WellFormedVal OI keyOrd t x₂ →
      SemEquiv OI keyOrd u acc₁ acc₂ → SemEquiv OI keyOrd t x₁ x₂ →
      (f₁ acc₁ x₁).eval.map (toSemQuot? OI keyOrd u) =
        (f₂ acc₂ x₂).eval.map (toSemQuot? OI keyOrd u)) :
    ∀ {xs₁ xs₂ : List (t.denote S)} {z₁ z₂ : u.denote S},
      WellFormedVal OI keyOrd (.list t) xs₁ → WellFormedVal OI keyOrd (.list t) xs₂ →
      WellFormedVal OI keyOrd u z₁ → WellFormedVal OI keyOrd u z₂ →
      SemEquiv OI keyOrd (.list t) xs₁ xs₂ → SemEquiv OI keyOrd u z₁ z₂ →
      (xs₁.foldlM f₁ z₁).eval.map (toSemQuot? OI keyOrd u) =
        (xs₂.foldlM f₂ z₂).eval.map (toSemQuot? OI keyOrd u)
  | [], [], z₁, z₂, _, _, hz1, hz2, .nil, hz => by
    simp only [List.foldlM_nil, ProbComp.eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (toSemQuot?_eq_of_semEquiv hz1 hz2 hz)
  | a :: xs₁, b :: xs₂, z₁, z₂, h1, h2, hz1, hz2, .cons hab htl, hz => by
    simp only [List.foldlM_cons]
    exact eval_bind_map_semQuot (f₁ z₁ a) (f₂ z₂ b) _ _
      (hwf₁ z₁ a hz1 (h1 a List.mem_cons_self)) (hwf₂ z₂ b hz2 (h2 b List.mem_cons_self))
      (hf z₁ z₂ a b hz1 hz2 (h1 a List.mem_cons_self) (h2 b List.mem_cons_self) hz hab)
      fun acc₁ acc₂ ha₁ ha₂ ha =>
        foldlM_congr_semEquiv hwf₁ hwf₂ hf (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
          (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) ha₁ ha₂ htl ha

private theorem eval_congr_consumeFirstM {B : Type} {S : SortInterp B} {O : OpSig B}
    {X : SampSig B} {OI : OpsInterp S O} {SI : SampInterp S X}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {a : Ty B} (K : ℕ) (l : Expr O Γ (.list a))
    (p : Comp O (IfaceSig.coinOnly X) (a :: Γ) .bool) (mk : Expr O (a :: Γ) a)
    {ρ₁ ρ₂ : Env S Γ} (hlUse : UsesKeyOrd keyOrd l) (hmkUse : UsesKeyOrd keyOrd mk)
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hp : ∀ {x₁ x₂ : a.denote S},
      WellFormedVal OI keyOrd a x₁ → WellFormedVal OI keyOrd a x₂ → SemEquiv OI keyOrd a x₁ x₂ →
      (ProbComp.eval (p.eval OI (IfaceInterp.coinOnly SI) (.cons x₁ ρ₁))).map
          (toSemQuot? OI keyOrd .bool) =
        (ProbComp.eval (p.eval OI (IfaceInterp.coinOnly SI) (.cons x₂ ρ₂))).map
          (toSemQuot? OI keyOrd .bool)) :
    (ProbComp.eval ((Comp.consumeFirstM K l p mk).eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd (.prod .bool (.list a))) =
      (ProbComp.eval ((Comp.consumeFirstM K l p mk).eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd (.prod .bool (.list a))) :=
  consumeFirstML_congr_semEquiv
    (fun x hx => Expr.eval_wellFormed hord hcompat mk hmkUse (ρ := .cons x ρ₁) ⟨hx, hw₁⟩)
    (fun x hx => Expr.eval_wellFormed hord hcompat mk hmkUse (ρ := .cons x ρ₂) ⟨hx, hw₂⟩)
    (fun _ _ h1 h2 hx => bool_pmf_eq_of_toSemQuot (hp h1 h2 hx))
    (fun x₁ x₂ h1 h2 hx => Expr.eval_congr_envEquiv hord hcompat mk hmkUse
      (ρ₁ := .cons x₁ ρ₁) (ρ₂ := .cons x₂ ρ₂) ⟨h1, hw₁⟩ ⟨h2, hw₂⟩ ⟨hx, heq⟩)
    (wellFormed_take (Expr.eval_wellFormed hord hcompat l hlUse hw₁) K)
    (wellFormed_take (Expr.eval_wellFormed hord hcompat l hlUse hw₂) K)
    (List.forall₂_take K (Expr.eval_congr_envEquiv hord hcompat l hlUse hw₁ hw₂ heq))

private theorem eval_congr_foldM {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    (hsmp : SampMapCompatible OI SI keyOrd) {Γ : List (Ty B)} {a b : Ty B} (K : ℕ)
    (l : Expr O Γ (.list a)) (z : Expr O Γ b)
    (f : Comp O (IfaceSig.coinOnly X) (a :: b :: Γ) b)
    {ρ₁ ρ₂ : Env S Γ} (hlUse : UsesKeyOrd keyOrd l) (hzUse : UsesKeyOrd keyOrd z)
    (hfUse : f.UsesKeyOrd keyOrd) (hw₁ : EnvWellFormed OI keyOrd ρ₁)
    (hw₂ : EnvWellFormed OI keyOrd ρ₂) (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hf : ∀ {x₁ x₂ : a.denote S} {acc₁ acc₂ : b.denote S},
      WellFormedVal OI keyOrd a x₁ → WellFormedVal OI keyOrd a x₂ →
      WellFormedVal OI keyOrd b acc₁ → WellFormedVal OI keyOrd b acc₂ →
      SemEquiv OI keyOrd a x₁ x₂ → SemEquiv OI keyOrd b acc₁ acc₂ →
      (ProbComp.eval (f.eval OI (IfaceInterp.coinOnly SI) (.cons x₁ (.cons acc₁ ρ₁)))).map
          (toSemQuot? OI keyOrd b) =
        (ProbComp.eval (f.eval OI (IfaceInterp.coinOnly SI) (.cons x₂ (.cons acc₂ ρ₂)))).map
          (toSemQuot? OI keyOrd b)) :
    (ProbComp.eval ((Comp.foldM K l z f).eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd b) =
      (ProbComp.eval ((Comp.foldM K l z f).eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd b) :=
  foldlM_congr_semEquiv
    (fun acc x ha hx _ =>
      Comp.eval_wellFormed hord hcompat hsmp f hfUse (ρ := .cons x (.cons acc ρ₁)) ⟨hx, ha, hw₁⟩ _)
    (fun acc x ha hx _ =>
      Comp.eval_wellFormed hord hcompat hsmp f hfUse (ρ := .cons x (.cons acc ρ₂)) ⟨hx, ha, hw₂⟩ _)
    (fun _ _ _ _ ha₁ ha₂ hx₁ hx₂ ha hx => hf hx₁ hx₂ ha₁ ha₂ hx ha)
    (wellFormed_take (Expr.eval_wellFormed hord hcompat l hlUse hw₁) K)
    (wellFormed_take (Expr.eval_wellFormed hord hcompat l hlUse hw₂) K)
    (Expr.eval_wellFormed hord hcompat z hzUse hw₁)
    (Expr.eval_wellFormed hord hcompat z hzUse hw₂)
    (List.forall₂_take K (Expr.eval_congr_envEquiv hord hcompat l hlUse hw₁ hw₂ heq))
    (Expr.eval_congr_envEquiv hord hcompat z hzUse hw₁ hw₂ heq)

private theorem eval_congr_findM {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {a : Ty B} (K : ℕ)
    (l : Expr O Γ (.list a)) (p : Comp O (IfaceSig.coinOnly X) (a :: Γ) .bool)
    {ρ₁ ρ₂ : Env S Γ} (hlUse : UsesKeyOrd keyOrd l)
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hp : ∀ {x₁ x₂ : a.denote S},
      WellFormedVal OI keyOrd a x₁ → WellFormedVal OI keyOrd a x₂ → SemEquiv OI keyOrd a x₁ x₂ →
      (ProbComp.eval (p.eval OI (IfaceInterp.coinOnly SI) (.cons x₁ ρ₁))).map
          (toSemQuot? OI keyOrd .bool) =
        (ProbComp.eval (p.eval OI (IfaceInterp.coinOnly SI) (.cons x₂ ρ₂))).map
          (toSemQuot? OI keyOrd .bool)) :
    (ProbComp.eval ((Comp.findM K l p).eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd (.opt a)) =
      (ProbComp.eval ((Comp.findM K l p).eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd (.opt a)) :=
  findM_congr_semEquiv
    (fun _ _ h1 h2 hx => bool_pmf_eq_of_toSemQuot (hp h1 h2 hx))
    (wellFormed_take (Expr.eval_wellFormed hord hcompat l hlUse hw₁) K)
    (wellFormed_take (Expr.eval_wellFormed hord hcompat l hlUse hw₂) K)
    (List.forall₂_take K (Expr.eval_congr_envEquiv hord hcompat l hlUse hw₁ hw₂ heq))

private theorem eval_congr_anyM {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {a : Ty B} (K : ℕ)
    (l : Expr O Γ (.list a)) (p : Comp O (IfaceSig.coinOnly X) (a :: Γ) .bool)
    {ρ₁ ρ₂ : Env S Γ} (hlUse : UsesKeyOrd keyOrd l)
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hp : ∀ {x₁ x₂ : a.denote S},
      WellFormedVal OI keyOrd a x₁ → WellFormedVal OI keyOrd a x₂ → SemEquiv OI keyOrd a x₁ x₂ →
      (ProbComp.eval (p.eval OI (IfaceInterp.coinOnly SI) (.cons x₁ ρ₁))).map
          (toSemQuot? OI keyOrd .bool) =
        (ProbComp.eval (p.eval OI (IfaceInterp.coinOnly SI) (.cons x₂ ρ₂))).map
          (toSemQuot? OI keyOrd .bool)) :
    (ProbComp.eval ((Comp.anyM K l p).eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd .bool) =
      (ProbComp.eval ((Comp.anyM K l p).eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd .bool) := by
  simp only [Comp.eval]
  have hl := anyM_congr_semEquiv
    (fun _ _ h1 h2 hx => bool_pmf_eq_of_toSemQuot (hp h1 h2 hx))
    (wellFormed_take (Expr.eval_wellFormed hord hcompat l hlUse hw₁) K)
    (wellFormed_take (Expr.eval_wellFormed hord hcompat l hlUse hw₂) K)
    (List.forall₂_take K (Expr.eval_congr_envEquiv hord hcompat l hlUse hw₁ hw₂ heq))
  exact congrArg (fun q => PMF.map (toSemQuot? OI keyOrd .bool) q) hl

private theorem eval_congr_mapM {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    (hsmp : SampMapCompatible OI SI keyOrd) {Γ : List (Ty B)} {a b : Ty B} (K : ℕ)
    (l : Expr O Γ (.list a)) (f : Comp O (IfaceSig.coinOnly X) (a :: Γ) b) {ρ₁ ρ₂ : Env S Γ}
    (hlUse : UsesKeyOrd keyOrd l) (hfUse : f.UsesKeyOrd keyOrd)
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hf : ∀ {x₁ x₂ : a.denote S},
      WellFormedVal OI keyOrd a x₁ → WellFormedVal OI keyOrd a x₂ → SemEquiv OI keyOrd a x₁ x₂ →
      (ProbComp.eval (f.eval OI (IfaceInterp.coinOnly SI) (.cons x₁ ρ₁))).map
          (toSemQuot? OI keyOrd b) =
        (ProbComp.eval (f.eval OI (IfaceInterp.coinOnly SI) (.cons x₂ ρ₂))).map
          (toSemQuot? OI keyOrd b)) :
    (ProbComp.eval ((Comp.mapM K l f).eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd (.list b)) =
      (ProbComp.eval ((Comp.mapM K l f).eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd (.list b)) :=
  mapM_congr_semEquiv
    (fun x hx _ => Comp.eval_wellFormed hord hcompat hsmp f hfUse (ρ := .cons x ρ₁) ⟨hx, hw₁⟩ _)
    (fun x hx _ => Comp.eval_wellFormed hord hcompat hsmp f hfUse (ρ := .cons x ρ₂) ⟨hx, hw₂⟩ _)
    (fun _ _ h1 h2 hx => hf h1 h2 hx)
    (wellFormed_take (Expr.eval_wellFormed hord hcompat l hlUse hw₁) K)
    (wellFormed_take (Expr.eval_wellFormed hord hcompat l hlUse hw₂) K)
    (List.forall₂_take K (Expr.eval_congr_envEquiv hord hcompat l hlUse hw₁ hw₂ heq))

private theorem eval_congr_caseOpt {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {a t : Ty B} (e : Expr O Γ (.opt a))
    (cNone : Comp O (IfaceSig.coinOnly X) Γ t) (cSome : Comp O (IfaceSig.coinOnly X) (a :: Γ) t)
    {ρ₁ ρ₂ : Env S Γ} (he : UsesKeyOrd keyOrd e)
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hNone : (ProbComp.eval (cNone.eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd t) =
      (ProbComp.eval (cNone.eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd t))
    (hSome : ∀ {x₁ x₂ : a.denote S},
      EnvWellFormed OI keyOrd (.cons x₁ ρ₁) → EnvWellFormed OI keyOrd (.cons x₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons x₁ ρ₁) (.cons x₂ ρ₂) →
      (ProbComp.eval (cSome.eval OI (IfaceInterp.coinOnly SI) (.cons x₁ ρ₁))).map
          (toSemQuot? OI keyOrd t) =
        (ProbComp.eval (cSome.eval OI (IfaceInterp.coinOnly SI) (.cons x₂ ρ₂))).map
          (toSemQuot? OI keyOrd t)) :
    (ProbComp.eval ((Comp.caseOpt e cNone cSome).eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd t) =
      (ProbComp.eval ((Comp.caseOpt e cNone cSome).eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd t) := by
  simp only [Comp.eval]
  exact SemEquiv.caseOpt_cases hw₁ hw₂ heq (Expr.eval_wellFormed hord hcompat e he hw₁)
    (Expr.eval_wellFormed hord hcompat e he hw₂)
    (Expr.eval_congr_envEquiv hord hcompat e he hw₁ hw₂ heq)
    (fun o₁ o₂ =>
      (ProbComp.eval (match o₁ with
        | none => cNone.eval OI (IfaceInterp.coinOnly SI) ρ₁
        | some x => cSome.eval OI (IfaceInterp.coinOnly SI) (.cons x ρ₁))).map
          (toSemQuot? OI keyOrd t) =
      (ProbComp.eval (match o₂ with
        | none => cNone.eval OI (IfaceInterp.coinOnly SI) ρ₂
        | some x => cSome.eval OI (IfaceInterp.coinOnly SI) (.cons x ρ₂))).map
          (toSemQuot? OI keyOrd t))
    hNone hSome

private theorem eval_congr_caseSum {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {a b t : Ty B} (e : Expr O Γ (.sum a b))
    (cL : Comp O (IfaceSig.coinOnly X) (a :: Γ) t)
    (cR : Comp O (IfaceSig.coinOnly X) (b :: Γ) t)
    {ρ₁ ρ₂ : Env S Γ} (he : UsesKeyOrd keyOrd e)
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hL : ∀ {x₁ x₂ : a.denote S},
      EnvWellFormed OI keyOrd (.cons x₁ ρ₁) → EnvWellFormed OI keyOrd (.cons x₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons x₁ ρ₁) (.cons x₂ ρ₂) →
      (ProbComp.eval (cL.eval OI (IfaceInterp.coinOnly SI) (.cons x₁ ρ₁))).map
          (toSemQuot? OI keyOrd t) =
        (ProbComp.eval (cL.eval OI (IfaceInterp.coinOnly SI) (.cons x₂ ρ₂))).map
          (toSemQuot? OI keyOrd t))
    (hR : ∀ {x₁ x₂ : b.denote S},
      EnvWellFormed OI keyOrd (.cons x₁ ρ₁) → EnvWellFormed OI keyOrd (.cons x₂ ρ₂) →
      EnvEquiv OI keyOrd (.cons x₁ ρ₁) (.cons x₂ ρ₂) →
      (ProbComp.eval (cR.eval OI (IfaceInterp.coinOnly SI) (.cons x₁ ρ₁))).map
          (toSemQuot? OI keyOrd t) =
        (ProbComp.eval (cR.eval OI (IfaceInterp.coinOnly SI) (.cons x₂ ρ₂))).map
          (toSemQuot? OI keyOrd t)) :
    (ProbComp.eval ((Comp.caseSum e cL cR).eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd t) =
      (ProbComp.eval ((Comp.caseSum e cL cR).eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd t) := by
  simp only [Comp.eval]
  exact SemEquiv.caseSum_cases hw₁ hw₂ heq (Expr.eval_wellFormed hord hcompat e he hw₁)
    (Expr.eval_wellFormed hord hcompat e he hw₂)
    (Expr.eval_congr_envEquiv hord hcompat e he hw₁ hw₂ heq)
    (fun x₁ x₂ =>
      (ProbComp.eval (match x₁ with
        | .inl a => cL.eval OI (IfaceInterp.coinOnly SI) (.cons a ρ₁)
        | .inr b => cR.eval OI (IfaceInterp.coinOnly SI) (.cons b ρ₁))).map
          (toSemQuot? OI keyOrd t) =
      (ProbComp.eval (match x₂ with
        | .inl a => cL.eval OI (IfaceInterp.coinOnly SI) (.cons a ρ₂)
        | .inr b => cR.eval OI (IfaceInterp.coinOnly SI) (.cons b ρ₂))).map
          (toSemQuot? OI keyOrd t))
    hL hR

private theorem eval_congr_ite {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t : Ty B} (b : Expr O Γ .bool)
    (c d : Comp O (IfaceSig.coinOnly X) Γ t) {ρ₁ ρ₂ : Env S Γ} (hb : UsesKeyOrd keyOrd b)
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hc : (ProbComp.eval (c.eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd t) =
      (ProbComp.eval (c.eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd t))
    (hd : (ProbComp.eval (d.eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd t) =
      (ProbComp.eval (d.eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd t)) :
    (ProbComp.eval ((Comp.ite b c d).eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd t) =
      (ProbComp.eval ((Comp.ite b c d).eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd t) := by
  have hbeq : b.eval OI ρ₁ = b.eval OI ρ₂ :=
    Expr.eval_congr_envEquiv hord hcompat b hb hw₁ hw₂ heq
  simp only [Comp.eval, hbeq]
  cases b.eval OI ρ₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hd
  · exact hc

private theorem eval_congr_iter {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    (hsmp : SampMapCompatible OI SI keyOrd) {Γ : List (Ty B)} {t : Ty B} (n : ℕ)
    (e : Expr O Γ t) (body : Comp O (IfaceSig.coinOnly X) (t :: Γ) t) {ρ₁ ρ₂ : Env S Γ}
    (he : UsesKeyOrd keyOrd e) (hbUse : body.UsesKeyOrd keyOrd)
    (hw₁ : EnvWellFormed OI keyOrd ρ₁) (hw₂ : EnvWellFormed OI keyOrd ρ₂)
    (heq : EnvEquiv OI keyOrd ρ₁ ρ₂)
    (hbody : ∀ {s₁ s₂ : t.denote S},
      WellFormedVal OI keyOrd t s₁ → WellFormedVal OI keyOrd t s₂ → SemEquiv OI keyOrd t s₁ s₂ →
      (ProbComp.eval (body.eval OI (IfaceInterp.coinOnly SI) (.cons s₁ ρ₁))).map
          (toSemQuot? OI keyOrd t) =
        (ProbComp.eval (body.eval OI (IfaceInterp.coinOnly SI) (.cons s₂ ρ₂))).map
          (toSemQuot? OI keyOrd t)) :
    (ProbComp.eval ((Comp.iter n e body).eval OI (IfaceInterp.coinOnly SI) ρ₁)).map
        (toSemQuot? OI keyOrd t) =
      (ProbComp.eval ((Comp.iter n e body).eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
        (toSemQuot? OI keyOrd t) :=
  iterate_congr_envEquiv
    (fun s hs _ => Comp.eval_wellFormed hord hcompat hsmp body hbUse (ρ := .cons s ρ₁) ⟨hs, hw₁⟩ _)
    (fun s hs _ => Comp.eval_wellFormed hord hcompat hsmp body hbUse (ρ := .cons s ρ₂) ⟨hs, hw₂⟩ _)
    (fun _ _ h1 h2 hs => hbody h1 h2 hs) n
    (Expr.eval_wellFormed hord hcompat e he hw₁)
    (Expr.eval_wellFormed hord hcompat e he hw₂)
    (Expr.eval_congr_envEquiv hord hcompat e he hw₁ hw₂ heq)

/-- Admissible coin-only `CostedIR.Comp` evaluations respect `EnvEquiv` modulo `toSemQuot?`. -/
theorem Comp.eval_congr_envEquiv {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    (hsmp : SampMapCompatible OI SI keyOrd) :
    ∀ {Γ : List (Ty B)} {t : Ty B} (c : Comp O (IfaceSig.coinOnly X) Γ t),
      c.UsesKeyOrd keyOrd → ∀ {ρ₁ ρ₂ : Env S Γ},
      EnvWellFormed OI keyOrd ρ₁ → EnvWellFormed OI keyOrd ρ₂ → EnvEquiv OI keyOrd ρ₁ ρ₂ →
      (ProbComp.eval (c.eval OI (IfaceInterp.coinOnly SI) ρ₁)).map (toSemQuot? OI keyOrd t) =
        (ProbComp.eval (c.eval OI (IfaceInterp.coinOnly SI) ρ₂)).map
          (toSemQuot? OI keyOrd t) := by
  intro Γ t c
  induction c with
  | ret e =>
    intro hu _ _ hw₁ hw₂ heq; simp only [Comp.eval, ProbComp.eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (toSemQuot?_eq_of_semEquiv
      (Expr.eval_wellFormed hord hcompat e hu hw₁) (Expr.eval_wellFormed hord hcompat e hu hw₂)
      (Expr.eval_congr_envEquiv hord hcompat e hu hw₁ hw₂ heq))
  | bind c k ihc ihk =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq
    exact eval_bind_map_semQuot _ _ _ _ (Comp.eval_wellFormed hord hcompat hsmp c hu.1 hw₁)
      (Comp.eval_wellFormed hord hcompat hsmp c hu.1 hw₂) (ihc hu.1 hw₁ hw₂ heq)
      fun _ _ hx₁ hx₂ hx =>
        ihk hu.2 (ρ₁ := .cons _ ρ₁) (ρ₂ := .cons _ ρ₂) ⟨hx₁, hw₁⟩ ⟨hx₂, hw₂⟩ ⟨hx, heq⟩
  | ite b c d ihc ihd =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq
    exact eval_congr_ite hord hcompat b c d hu.1 hw₁ hw₂ heq
      (ihc hu.2.1 hw₁ hw₂ heq) (ihd hu.2.2 hw₁ hw₂ heq)
  | caseOpt e cNone cSome ihn ihs =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq
    exact eval_congr_caseOpt hord hcompat e cNone cSome hu.1 hw₁ hw₂ heq (ihn hu.2.1 hw₁ hw₂ heq)
      fun h1 h2 hx => ihs hu.2.2 h1 h2 hx
  | caseSum e cL cR ihl ihr =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq
    exact eval_congr_caseSum hord hcompat e cL cR hu.1 hw₁ hw₂ heq
      (fun h1 h2 hx => ihl hu.2.1 h1 h2 hx) fun h1 h2 hx => ihr hu.2.2 h1 h2 hx
  | sample s e =>
    intro hu _ _ hw₁ hw₂ heq
    simp only [Comp.eval, IfaceInterp.coinOnly, ProbComp.interpret_unifFin]
    exact hsmp.respects_equiv s _ _ (Expr.eval_wellFormed hord hcompat e hu hw₁)
      (Expr.eval_wellFormed hord hcompat e hu hw₂)
      (Expr.eval_congr_envEquiv hord hcompat e hu hw₁ hw₂ heq)
  | query g _ => exact g.elim
  | iter n e body ih =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq
    exact eval_congr_iter hord hcompat hsmp n e body hu.1 hu.2 hw₁ hw₂ heq fun h1 h2 hs =>
      ih hu.2 (ρ₁ := .cons _ ρ₁) (ρ₂ := .cons _ ρ₂) ⟨h1, hw₁⟩ ⟨h2, hw₂⟩ ⟨hs, heq⟩
  | findM K l p ihp =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq; exact eval_congr_findM hord hcompat K l p hu.1 hw₁ hw₂ heq
      fun h1 h2 hx => ihp hu.2 (ρ₁ := .cons _ ρ₁) (ρ₂ := .cons _ ρ₂) ⟨h1, hw₁⟩ ⟨h2, hw₂⟩ ⟨hx, heq⟩
  | anyM K l p ihp =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq; exact eval_congr_anyM hord hcompat K l p hu.1 hw₁ hw₂ heq
      fun h1 h2 hx => ihp hu.2 (ρ₁ := .cons _ ρ₁) (ρ₂ := .cons _ ρ₂) ⟨h1, hw₁⟩ ⟨h2, hw₂⟩ ⟨hx, heq⟩
  | mapM K l f ihf =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq
    exact eval_congr_mapM hord hcompat hsmp K l f hu.1 hu.2 hw₁ hw₂ heq
      fun h1 h2 hx => ihf hu.2 (ρ₁ := .cons _ ρ₁) (ρ₂ := .cons _ ρ₂) ⟨h1, hw₁⟩ ⟨h2, hw₂⟩ ⟨hx, heq⟩
  | consumeFirstM K l p mk ihp =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq
    exact eval_congr_consumeFirstM hord hcompat K l p mk hu.1 hu.2.2 hw₁ hw₂ heq fun h1 h2 hx =>
      ihp hu.2.1 (ρ₁ := .cons _ ρ₁) (ρ₂ := .cons _ ρ₂) ⟨h1, hw₁⟩ ⟨h2, hw₂⟩ ⟨hx, heq⟩
  | foldM K l z f ihf =>
    intro hu ρ₁ ρ₂ hw₁ hw₂ heq
    exact eval_congr_foldM hord hcompat hsmp K l z f hu.1 hu.2.1 hu.2.2 hw₁ hw₂ heq
      fun hx₁ hx₂ ha₁ ha₂ hx ha => ihf hu.2.2 (ρ₁ := .cons _ (.cons _ ρ₁))
        (ρ₂ := .cons _ (.cons _ ρ₂)) ⟨hx₁, ha₁, hw₁⟩ ⟨hx₂, ha₂, hw₂⟩ ⟨hx, ha, heq⟩

end Cslib.Computability.CostedIR
