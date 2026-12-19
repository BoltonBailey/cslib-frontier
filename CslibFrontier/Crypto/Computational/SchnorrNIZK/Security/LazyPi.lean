/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrNIZK.Security.Extractors
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.UniformRelabel

/-!
# Exact lazy two-pass `PMF.pi` equivalence for Schnorr NIZK extractors

Proves the exact zero-error distributional equivalence between the explicit two-bank native
extractors (`schnorrNIZKSimPiExtractor`, `schnorrNIZKSimExtPiExtractor`) and the
`SimCoinSource.ofFintype` / `PMF.pi` forking extractor `fiatShamirNIZKSimExtract`
(`discreteLogGame_schnorrNIZKPiExtractorCore`), via two-pass lazy sampling (`pi_lazy_pass1`,
`pi_lazy_pass2`, `pi_lazy_twoPass`) on `rawPassProj` and `nizkTypedRunLog`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.discreteLogGame_schnorrNIZKPiExtractorCore`: exact
  `discreteLogGame` equality for the lazy `PMF.pi` two-pass extractor core (`decodeOuter = false`).
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability OracleComp Turing.MultiTapeTM Protocols Protocols.SigmaProtocol
  Protocols.ROMSignature PrimeOrderGroupFamily
open scoped ENNReal NNReal

section LazyPi

variable {F : DecodablePrimeOrderGroupFamily}

private abbrev SimTable (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) :=
  F.Carrier d → Option (F.Carrier d) × BitString m × ZMod (F.order d)

private abbrev ForkTable (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) :=
  List ((F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ)

private abbrev PointLog (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :=
  List (F.Carrier d × Option (F.Carrier d))

private abbrev RawProj (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) (α : Type) :=
  (α × ForkTable F d m × PointLog F d × ℕ) × PointLog F d

private abbrev RawReplay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (u : F.Carrier d) (tape : List Bool) :
    OracleComp RawWordSpec (List Bool × List Bool) :=
  savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    c e keyC keyD (n, F.encode d u, tape)

variable {d : F.Desc} {m Q : ℕ}

/-- Patch `f₂` from index `used` onwards using `g₁` on statements recorded in `log`. -/
private def patchFrom (used : ℕ) (g₁ : Fin Q → SimTable F d m)
    (log : List (Option (F.Carrier d))) (f₂ : Fin Q → SimTable F d m) :
    Fin Q → SimTable F d m :=
  fun i y =>
    if i.val < used then f₂ i y
    else match log[i.val - used]? with
      | some (some y₁) => if y = y₁ then g₁ i y₁ else f₂ i y
      | _ => f₂ i y

@[local simp]
private theorem patchFrom_nil (used : ℕ) (g₁ f₂ : Fin Q → SimTable F d m) :
    patchFrom used g₁ [] f₂ = f₂ := by
  funext i y
  by_cases hlt : i.val < used <;> simp [patchFrom, hlt]

@[local simp]
private theorem patchFrom_zero_apply (g₁ f₂ : Fin Q → SimTable F d m)
    (log : List (Option (F.Carrier d))) (i : Fin Q) (y : F.Carrier d) :
    patchFrom 0 g₁ log f₂ i y =
      match log[i.val]? with
      | some (some y₁) => if y = y₁ then g₁ i y₁ else f₂ i y
      | _ => f₂ i y := by
  simp [patchFrom]

private theorem patchFrom_cons_update {used : ℕ} (hused : used < Q)
    (g₁ f₂ : Fin Q → SimTable F d m) (g₁_0 g₂ : SimTable F d m)
    (opt : Option (F.Carrier d)) (log : List (Option (F.Carrier d))) :
    let idx : Fin Q := ⟨used, hused⟩
    patchFrom used (Function.update g₁ idx g₁_0) (opt :: log) (Function.update f₂ idx g₂) =
      patchFrom (used + 1) g₁ log
        (Function.update f₂ idx (opt.elim g₂ fun y₁ => Function.update g₂ y₁ (g₁_0 y₁))) := by
  funext i y
  by_cases hlt : i.val < used
  · have hne : i ≠ ⟨used, hused⟩ := fun h => by grind
    simp [patchFrom, hlt, Nat.lt_succ_of_lt hlt, Function.update_of_ne hne]
  · by_cases heq : i.val = used
    · have hi : i = ⟨used, hused⟩ := Fin.ext heq
      subst hi
      cases opt with
      | none => simp [patchFrom]
      | some y₁ => by_cases hy : y = y₁ <;> simp [patchFrom, hy]
    · have hne : i ≠ ⟨used, hused⟩ := fun h => by grind
      have hsub : i.val - used = (i.val - (used + 1)) + 1 := by omega
      simp [patchFrom, hlt, show ¬i.val < used + 1 by omega, hsub, Function.update_of_ne hne]

private theorem drop_ofFn_congr_ge (used : ℕ) {f g : Fin Q → SimTable F d m}
    (hfg : ∀ i : Fin Q, used ≤ i.val → f i = g i) :
    (List.ofFn f).drop used = (List.ofFn g).drop used := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
  simp only [List.getElem_drop, List.getElem_ofFn]
  exact hfg ⟨used + k, by grind⟩ (Nat.le_add_right used k)

private theorem drop_update_succ {used : ℕ} (hused : used < Q)
    (f : Fin Q → SimTable F d m) (g : SimTable F d m) :
    (List.ofFn (Function.update f ⟨used, hused⟩ g)).drop (used + 1) =
      (List.ofFn f).drop (used + 1) :=
  drop_ofFn_congr_ge (used + 1) fun i hi => Function.update_of_ne (fun h => by grind) _ _

@[local simp]
private theorem drop_patchFrom_update {used : ℕ} (hused : used < Q)
    (g₁ : Fin Q → SimTable F d m) (log₁ : List (Option (F.Carrier d)))
    (f : Fin Q → SimTable F d m) (g : SimTable F d m) :
    (List.ofFn (patchFrom 0 g₁ log₁ (Function.update f ⟨used, hused⟩ g))).drop (used + 1) =
      (List.ofFn (patchFrom 0 g₁ log₁ f)).drop (used + 1) :=
  drop_ofFn_congr_ge (used + 1) fun i hi => by
    funext y'
    simp [Function.update_of_ne (show i ≠ ⟨used, hused⟩ from fun h => by grind)]

private noncomputable abbrev indRawLaw (n : ℕ) (d : F.Desc) (m : ℕ) : PMF (BitString m × ℕ) :=
  (PMF.uniformOfFintype (BitString m)).bind fun c =>
    (ProbComp.eval (F.sampleExp n d)).map (c, ·)

private noncomputable abbrev indCoinLaw (n : ℕ) (d : F.Desc) (m : ℕ) : PMF (SimTable F d m) :=
  (indRawLaw (F := F) n d m).map (F.schnorrOptCoinEval d)

private theorem indCoinLaw_map_eval (n : ℕ) (y : F.Carrier d) :
    (indCoinLaw (F := F) n d m).map (fun g => g y) =
      simulateConversation (F.schnorrOptSampledSimulate n d) y := by
  have h := (F.schnorrOptSampledSimCoinSource n d m).map_eval y
  simp only [schnorrOptSampledSimCoinSource] at h
  simpa only [indCoinLaw, schnorrOptCoinEval, PMF.map_comp, Function.comp_def] using h

variable (n : ℕ) [Fintype (F.Carrier d)]

private noncomputable abbrev piSimSrc (n : ℕ) (d : F.Desc) (m : ℕ) [Fintype (F.Carrier d)] :=
  SimCoinSource.ofFintype (F.schnorrOptSampledSimulate n d (m := m))

private noncomputable abbrev piCoinLaw (n : ℕ) (d : F.Desc) (m : ℕ) [Fintype (F.Carrier d)] :
    PMF (SimTable F d m) :=
  PMF.pi fun y => simulateConversation (F.schnorrOptSampledSimulate n d (m := m)) y

private noncomputable abbrev piSigner (n : ℕ) (d : F.Desc) (m : ℕ) (cw : Bool)
    [Fintype (F.Carrier d)] :
    ForkingReduction.Signer (ZMod (F.order d) × F.Carrier d)
      (Option (Option (F.Carrier d) × ZMod (F.order d)))
      (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) (SimTable F d m) :=
  FiatShamirNIZK.signer (F.schnorrNIZKValid d cw)
    (piCoinLaw (F := F) n d m).support_nonempty.some (fun f _ y _ => f y)

private noncomputable def piTailDist (μ : PMF (SimTable F d m)) (used : ℕ)
    (pref : Fin Q → SimTable F d m) : PMF (Fin Q → SimTable F d m) :=
  PMF.pi fun i : Fin Q => if i.val < used then PMF.pure (pref i) else μ

private theorem piTailDist_zero (μ : PMF (SimTable F d m)) (pref : Fin Q → SimTable F d m) :
    piTailDist μ 0 pref = PMF.iid μ Q := by
  simpa [piTailDist] using (PMF.iid_eq_pi μ Q).symm

private theorem piTailDist_split (μ : PMF (SimTable F d m)) {used : ℕ} (hused : used < Q)
    (pref : Fin Q → SimTable F d m) :
    piTailDist μ used pref =
      μ.bind fun g => piTailDist μ (used + 1) (Function.update pref ⟨used, hused⟩ g) := by
  set idx : Fin Q := ⟨used, hused⟩
  have hnot : ¬(idx.val < used) := Nat.lt_irrefl _
  conv_lhs =>
    unfold piTailDist
    rw [← PMF.pi_bind_update _ idx]
  simp only [piTailDist, hnot, ↓reduceIte]
  refine congrArg (PMF.bind μ) (funext fun g => congrArg PMF.pi (funext fun i => ?_))
  by_cases hi : i = idx
  · subst hi
    simp [idx]
  · simp [Function.update_of_ne hi, show (i.val < used + 1) ↔ (i.val < used) by grind]

private theorem piTailDist_update_map (p : PMF (SimTable F d m)) {used : ℕ} (hused : used < Q)
    (pref pref' : Fin Q → SimTable F d m) (g : SimTable F d m)
    (hpr : ∀ i : Fin Q, i.val < used → pref' i = pref i) :
    piTailDist p (used + 1) (Function.update pref ⟨used, hused⟩ g) =
      (piTailDist p (used + 1) pref').map fun h => Function.update h ⟨used, hused⟩ g := by
  set idx : Fin Q := ⟨used, hused⟩
  unfold piTailDist
  rw [← PMF.pi_update_pure (fun i : Fin Q => if i.val < used + 1 then PMF.pure (pref' i) else p)
    idx g]
  congr 1
  funext i
  by_cases hi : i = idx
  · subst hi
    simp [idx]
  · simp only [Function.update_of_ne hi]
    by_cases hli : i.val < used
    · simp only [show i.val < used + 1 by omega, ↓reduceIte, hpr i hli]
    · simp only [show ¬i.val < used + 1 by grind, ↓reduceIte]

private theorem piTailDist_map_step {β : Type} (p : PMF (SimTable F d m)) {used : ℕ}
    (hlt : used < Q) (pref : Fin Q → SimTable F d m) (F₁ : (Fin Q → SimTable F d m) → β) :
    (piTailDist p used pref).map F₁ =
      p.bind fun g => (piTailDist p (used + 1) pref).map fun f =>
        F₁ (Function.update f ⟨used, hlt⟩ g) := by
  rw [piTailDist_split p hlt pref, PMF.map_bind]
  refine congrArg (PMF.bind p) (funext fun g => ?_)
  rw [piTailDist_update_map p hlt pref pref g (fun _ _ => rfl), PMF.map_comp]
  rfl

private theorem piTailDist_pi_resample {β : Type} {used : ℕ} (hlt : used < Q)
    (pref : Fin Q → SimTable F d m) (y : F.Carrier d) (F₁ : (Fin Q → SimTable F d m) → β) :
    (piTailDist (piCoinLaw (F := F) n d m) used pref).map F₁ =
      (indCoinLaw (F := F) n d m).bind fun g₁_0 =>
        (piCoinLaw (F := F) n d m).bind fun g₂ =>
          (piTailDist (piCoinLaw (F := F) n d m) (used + 1)
            (Function.update pref ⟨used, hlt⟩ (Function.update g₂ y (g₁_0 y)))).map F₁ := by
  let p := fun y' => simulateConversation (F.schnorrOptSampledSimulate n d (m := m)) y'
  have hres := PMF.bind_pi_function_update p y (p y) fun g =>
    (piTailDist (piCoinLaw (F := F) n d m) (used + 1) (Function.update pref ⟨used, hlt⟩ g)).map F₁
  simp only [Function.update_eq_self] at hres
  rw [piTailDist_split (piCoinLaw (F := F) n d m) hlt pref, PMF.map_bind, ← hres]
  dsimp only [p]
  rw [← indCoinLaw_map_eval n y, PMF.bind_map]
  rfl

section RawPass

variable (cw : Bool) (answers : List (BitString m)) (dflt : BitString m)

private theorem nizkTypedRunLog_query_bind {α : Type} (q : Bool × List Bool)
    (cont : List Bool → OracleComp RawWordSpec α)
    (st : ForkingReduction.State (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) (SimTable F d m)) :
    F.nizkTypedRunLog d cw (piSigner n d m cw) dflt answers (OracleComp.query q >>= cont) st =
      let ((reply, st'), _) := OracleComp.runWithAnswers dflt
        ((F.nizkTypedSimRawStep d cw (piSigner n d m cw) q).run st) (answers.drop st.count)
      F.nizkQuerySlotOf d cw q ++
        F.nizkTypedRunLog d cw (piSigner n d m cw) dflt answers (cont reply) st' := by
  change F.nizkTypedRunLog d cw (piSigner n d m cw) dflt answers (.liftBind q cont) st = _
  rw [nizkTypedRunLog.eq_def]

private noncomputable abbrev piRawStep (table : ForkTable F d m) (log : PointLog F d)
    (count used : ℕ) (q : Bool × List Bool) (g : Fin Q → SimTable F d m) :=
  OracleComp.runWithAnswers dflt
    ((F.nizkTypedSimRawStep d cw (piSigner n d m cw) q).run
      ⟨table, log, count, (List.ofFn g).drop used⟩) (answers.drop count)

private theorem piStep_cases (table : ForkTable F d m) (log : PointLog F d) (count used : ℕ)
    (hused : used < Q) (q : Bool × List Bool) :
    (∃ reply table' log' count' qs', count' = count + qs'.length ∧ F.nizkQuerySlotOf d cw q = [] ∧
      ∀ g : Fin Q → SimTable F d m, piRawStep n cw answers dflt table log count used q g =
        ((reply, ⟨table', log', count', (List.ofFn g).drop used⟩), qs')) ∨
    (∃ reply table' log' count' qs', count' = count + qs'.length ∧
      F.nizkQuerySlotOf d cw q = [none] ∧
      ∀ g : Fin Q → SimTable F d m, piRawStep n cw answers dflt table log count used q g =
        ((reply, ⟨table', log', count', (List.ofFn g).drop (used + 1)⟩), qs')) ∨
    (∃ y : F.Carrier d, F.nizkQuerySlotOf d cw q = [some y] ∧
      ∀ g : Fin Q → SimTable F d m,
        piRawStep n cw answers dflt table log count used q g =
          ((F.nizkProveOut d (g ⟨used, hused⟩ y),
            ⟨((y, (g ⟨used, hused⟩ y).1), (g ⟨used, hused⟩ y).2.1, none) :: table,
              (y, (g ⟨used, hused⟩ y).1) :: log, count, (List.ofFn g).drop (used + 1)⟩), [])) := by
  rcases F.runWithAnswers_nizkTypedSimRawStep_cases d cw (fun f y => f y)
      (piCoinLaw (F := F) n d m).support_nonempty.some answers dflt table log count q with
    ⟨hslot, hrun⟩ | ⟨hslot, ⟨_, y, t, -, -, hlook⟩ | ⟨_, _, -, -, -, hrun⟩⟩ |
      ⟨_, y, -, -, -, hslot, hrun⟩
  · exact Or.inl ⟨[], table, log, count, [], rfl, hslot, fun g => hrun _⟩
  · cases hlk : @List.lookup _ _ instBEqOfDecidableEq (y, some t) table with
    | some e =>
      rw [hlk] at hlook
      exact Or.inr (Or.inl ⟨List.ofFn e.1, table, log, count, [], rfl, hslot,
        fun g => by simpa [List.tail_drop] using hlook ((List.ofFn g).drop used)⟩)
    | none =>
      rw [hlk] at hlook
      exact Or.inr (Or.inl ⟨List.ofFn ((answers.drop count).headD dflt),
        ((y, some t), (answers.drop count).headD dflt, some count) :: table, log, count + 1,
        [(y, some t)], rfl, hslot,
        fun g => by simpa [List.tail_drop] using hlook ((List.ofFn g).drop used)⟩)
  · exact Or.inr (Or.inl ⟨[], table, log, count, [], rfl, hslot,
      fun g => by simpa [List.tail_drop] using hrun ((List.ofFn g).drop used)⟩)
  · refine Or.inr (Or.inr ⟨y, hslot, fun g => ?_⟩)
    have hhead : ((List.ofFn g).drop used).headD
        (piCoinLaw (F := F) n d m).support_nonempty.some = g ⟨used, hused⟩ := by
      simp [List.headD_eq_head?_getD, List.head?_drop, hused]
    have h := hrun ((List.ofFn g).drop used)
    rw [hhead, List.tail_drop] at h
    exact h

private noncomputable def rawPassProj {α : Type} (prog : OracleComp RawWordSpec α)
    (table : ForkTable F d m) (log : PointLog F d) (count used : ℕ)
    (f : Fin Q → SimTable F d m) : RawProj F d m α :=
  let ((out, st), qs) := OracleComp.runWithAnswers dflt
    ((OracleComp.interpret (F.nizkTypedSimRawStep d cw (piSigner n d m cw)) prog).run
      ⟨table, log, count, (List.ofFn f).drop used⟩) (answers.drop count)
  ((out, st.table, st.log, st.count), qs)

private theorem rawPassProj_query_bind {α : Type} {n cw answers dflt} {q : Bool × List Bool}
    {cont : List Bool → OracleComp RawWordSpec α} {table table' : ForkTable F d m}
    {log log' : PointLog F d} {count count' used used' : ℕ} {reply : List Bool}
    {qs' : PointLog F d} {f : Fin Q → SimTable F d m}
    (hstep : piRawStep n cw answers dflt table log count used q f =
      ((reply, ⟨table', log', count', (List.ofFn f).drop used'⟩), qs'))
    (hcnt : count' = count + qs'.length) :
    rawPassProj n cw answers dflt (OracleComp.query q >>= cont) table log count used f =
      let (x, qs) := rawPassProj n cw answers dflt (cont reply) table' log' count' used' f
      (x, qs' ++ qs) := by
  simp only [rawPassProj, interp_norm, OracleComp.runWithAnswers_bind, hstep, List.drop_drop,
    ← hcnt]

/-- Shared tail-reindexing step for both slot-consuming branches (`none` and `some y`) of
`pi_lazy_pass1`. -/
private theorem lazyPi_pass1_patch_tail {α : Type} (q : Bool × List Bool)
    (cont : List Bool → OracleComp RawWordSpec α) {table table' : ForkTable F d m}
    {log log' : PointLog F d} {count count' used : ℕ} (hlt : used < Q) (reply : List Bool)
    (qs' : PointLog F d) (opt : Option (F.Carrier d)) (pref : Fin Q → SimTable F d m)
    (g₁_0 g₂ : SimTable F d m) (hcnt : count' = count + qs'.length)
    (hslot : F.nizkQuerySlotOf d cw q = [opt])
    (hstep : ∀ f : Fin Q → SimTable F d m, f ⟨used, hlt⟩ = g₁_0 →
      piRawStep n cw answers dflt table log count used q f =
        ((reply, ⟨table', log', count', (List.ofFn f).drop (used + 1)⟩), qs')) :
    let idx : Fin Q := ⟨used, hlt⟩
    let pref' := Function.update pref idx (opt.elim g₂ fun y₁ => Function.update g₂ y₁ (g₁_0 y₁))
    (piTailDist (indCoinLaw (F := F) n d m) (used + 1) (Function.update pref idx g₁_0)).bind
      (fun g₁ =>
        let log₁ := F.nizkTypedRunLog d cw (piSigner n d m cw) dflt answers
          (OracleComp.query q >>= cont) ⟨table, log, count, (List.ofFn g₁).drop used⟩
        (piTailDist (piCoinLaw (F := F) n d m) (used + 1) (Function.update pref idx g₂)).map
          fun f₂ =>
            (rawPassProj n cw answers dflt (OracleComp.query q >>= cont) table log count used g₁,
              patchFrom used g₁ log₁ f₂)) =
    (piTailDist (indCoinLaw (F := F) n d m) (used + 1) pref').bind (fun g₁ =>
      let log₁ := F.nizkTypedRunLog d cw (piSigner n d m cw) dflt answers (cont reply)
        ⟨table', log', count', (List.ofFn g₁).drop (used + 1)⟩
      (piTailDist (piCoinLaw (F := F) n d m) (used + 1) pref').map fun f₂ =>
        let (x, qs) := rawPassProj n cw answers dflt (cont reply) table' log' count' (used + 1) g₁
        ((x, qs' ++ qs), patchFrom (used + 1) g₁ log₁ f₂)) := by
  intro idx pref'
  have hpr : ∀ i : Fin Q, i.val < used → pref' i = pref i :=
    fun i hi => Function.update_of_ne (Fin.ne_of_lt (show i < idx from hi)) _ _
  rw [piTailDist_update_map (indCoinLaw (F := F) n d m) hlt pref pref' g₁_0 hpr, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun g₁ => ?_)
  dsimp only [Function.comp_apply]
  have hs := hstep (Function.update g₁ idx g₁_0) (Function.update_self idx g₁_0 g₁)
  rw [rawPassProj_query_bind hs hcnt, nizkTypedRunLog_query_bind]
  simp only [hs, hslot, List.singleton_append, idx, drop_update_succ hlt]
  rw [piTailDist_update_map (piCoinLaw (F := F) n d m) hlt pref pref' g₂ hpr, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun f₂ hf₂ => Prod.ext
    (by simp only [Function.comp_apply, rawPassProj, drop_update_succ hlt]) ?_
  have hf₂idx : f₂ idx = opt.elim g₂ fun y₁ => Function.update g₂ y₁ (g₁_0 y₁) := by
    simpa [piTailDist, pref', idx] using (PMF.mem_support_pi_iff _ _).mp hf₂ idx
  dsimp only [Function.comp_apply]
  rw [patchFrom_cons_update hlt, ← hf₂idx, Function.update_eq_self]

/-- **Pass 1 lazy `PMF.pi` equivalence**. -/
private theorem pi_lazy_pass1 {α : Type} {prog : OracleComp RawWordSpec α} {k : ℕ}
    (hk : IsQueryBounded prog k) (table : ForkTable F d m) (log : PointLog F d) (count used : ℕ)
    (hused : used + k ≤ Q) (pref : Fin Q → SimTable F d m) :
    (piTailDist (piCoinLaw (F := F) n d m) used pref).map
      (fun f => (rawPassProj n cw answers dflt prog table log count used f, f)) =
    (piTailDist (indCoinLaw (F := F) n d m) used pref).bind fun g₁ =>
      let log₁ := F.nizkTypedRunLog d cw (piSigner n d m cw) dflt answers prog
        ⟨table, log, count, (List.ofFn g₁).drop used⟩
      (piTailDist (piCoinLaw (F := F) n d m) used pref).map fun f₂ =>
        (rawPassProj n cw answers dflt prog table log count used g₁,
          patchFrom used g₁ log₁ f₂) := by
  let μ := piCoinLaw (F := F) n d m
  let ν := indCoinLaw (F := F) n d m
  induction hk generalizing table log count used pref with
  | pure a n₀ =>
    have hnil (g₁ : Fin Q → SimTable F d m) :
        F.nizkTypedRunLog d cw (piSigner n d m cw) dflt answers (pure a)
          ⟨table, log, count, (List.ofFn g₁).drop used⟩ = [] := rfl
    simp [rawPassProj, OracleComp.interpret_pure, StateT.run_pure, OracleComp.runWithAnswers_pure,
      hnil, PMF.bind_const]
  | liftBind q cont n₀ hcont ih =>
    have hlt : used < Q := by omega
    let idx : Fin Q := ⟨used, hlt⟩
    rcases piStep_cases n cw answers dflt table log count used hlt q with
      ⟨reply, table', log', count', qs', hcnt, hslot, hstep⟩ |
      ⟨reply, table', log', count', qs', hcnt, hslot, hstep⟩ |
      ⟨y, hslot, hstep⟩
    · simpa only [rawPassProj_query_bind (hstep _) hcnt, nizkTypedRunLog_query_bind, hstep, hslot,
        List.nil_append, PMF.map_bind, PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map fun ((x, qs), f) => ((x, qs' ++ qs), f))
          (ih reply table' log' count' used (by omega) pref)
    · conv_lhs => rw [piTailDist_split μ hlt pref, PMF.map_bind]
      conv_rhs =>
        rw [piTailDist_split ν hlt pref, PMF.bind_bind]
        arg 2
        ext g₁_0
        arg 2
        ext g₁
        rw [piTailDist_split μ hlt pref, PMF.map_bind]
      drop_uniform ← with g₁_0
      peel_binds g₂
      rw [lazyPi_pass1_patch_tail n cw answers dflt q cont hlt reply qs' none pref g₁_0 g₂ hcnt
        hslot (fun f _ => hstep f)]
      simpa only [rawPassProj_query_bind (hstep _) hcnt, Option.elim_none, PMF.map_bind,
        PMF.map_comp, Function.comp_def, Prod.map, id_eq] using
        congrArg (PMF.map (Prod.map (Prod.map id (qs' ++ ·)) id))
          (ih reply table' log' count' (used + 1) (by omega) (Function.update pref idx g₂))
    · rw [piTailDist_pi_resample n hlt pref y, piTailDist_split ν hlt pref, PMF.bind_bind]
      refine congrArg (PMF.bind ν) (funext fun g₁_0 => ?_)
      conv_rhs =>
        arg 2
        ext g₁
        rw [piTailDist_split μ hlt pref, PMF.map_bind]
      peel_binds g₂
      rcases hv : g₁_0 y with ⟨t?, c, z⟩
      have htail := lazyPi_pass1_patch_tail n cw answers dflt q cont (table := table)
        (table' := ((y, t?), c, none) :: table) (log := log) (log' := (y, t?) :: log)
        (count := count) (count' := count) hlt (F.nizkProveOut d (t?, c, z)) [] (some y) pref
        g₁_0 g₂ rfl hslot (fun f hf => by simpa [hf, hv] using hstep f)
      simp only [Option.elim_some, hv, List.nil_append] at htail
      rw [htail, ← ih (F.nizkProveOut d (t?, c, z)) (((y, t?), c, none) :: table) ((y, t?) :: log)
        count (used + 1) (by omega) (Function.update pref idx (Function.update g₂ y (t?, c, z)))]
      refine PMF.map_congr_on_support _ _ _ fun f hf => ?_
      have hfidx : f ⟨used, hlt⟩ = Function.update g₂ y (t?, c, z) := by
        simpa [piTailDist, idx] using (PMF.mem_support_pi_iff _ _).mp hf ⟨used, hlt⟩
      simp only [rawPassProj_query_bind (hstep _) rfl, hfidx, Function.update_self,
        List.nil_append]

/-- **Pass 2 lazy `PMF.pi` equivalence**. -/
private theorem pi_lazy_pass2 {α : Type} (g₁ : Fin Q → SimTable F d m)
    (log₁ : List (Option (F.Carrier d))) {prog : OracleComp RawWordSpec α} {k : ℕ}
    (hk : IsQueryBounded prog k) (table : ForkTable F d m) (log : PointLog F d) (count used : ℕ)
    (hused : used + k ≤ Q) (pref : Fin Q → SimTable F d m) :
    (piTailDist (piCoinLaw (F := F) n d m) used pref).map
      (fun f => rawPassProj n cw answers dflt prog table log count used (patchFrom 0 g₁ log₁ f)) =
    (piTailDist (indCoinLaw (F := F) n d m) used pref).map
      (fun f => rawPassProj n cw answers dflt prog table log count used
        (patchFrom 0 g₁ log₁ f)) := by
  induction hk generalizing table log count used pref with
  | pure a n₀ =>
    simp only [rawPassProj, OracleComp.interpret_pure, StateT.run_pure,
      OracleComp.runWithAnswers_pure, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const]
  | liftBind q cont n₀ hcont ih =>
    have hlt : used < Q := by omega
    rcases piStep_cases n cw answers dflt table log count used hlt q with
      ⟨reply, table', log', count', qs', hcnt, -, hstep⟩ |
      ⟨reply, table', log', count', qs', hcnt, -, hstep⟩ |
      ⟨y, -, hstep⟩
    · simpa only [rawPassProj_query_bind (hstep _) hcnt, PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map fun (x, qs) => (x, qs' ++ qs))
          (ih reply table' log' count' used (by omega) pref)
    · have hstepP (p : PMF (SimTable F d m)) :
          (piTailDist p used pref).map (fun f =>
            rawPassProj n cw answers dflt (OracleComp.query q >>= cont) table log count used
              (patchFrom 0 g₁ log₁ f)) =
          (piTailDist p (used + 1) pref).map (fun f =>
            let (x, qs) := rawPassProj n cw answers dflt (cont reply) table' log' count' (used + 1)
              (patchFrom 0 g₁ log₁ f)
            (x, qs' ++ qs)) := by
        rw [piTailDist_map_step p hlt pref]
        drop_uniform with g
        refine congrArg (PMF.map · _) (funext fun f => ?_)
        rw [rawPassProj_query_bind (hstep _) hcnt]
        simp [rawPassProj]
      rw [hstepP _, hstepP _]
      simpa only [PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map fun (x, qs) => (x, qs' ++ qs))
          (ih reply table' log' count' (used + 1) (by omega) pref)
    · have hprove (p : PMF (SimTable F d m)) :
          (piTailDist p used pref).map (fun f =>
            rawPassProj n cw answers dflt (OracleComp.query q >>= cont) table log count used
              (patchFrom 0 g₁ log₁ f)) =
          (p.map fun g => g y).bind fun vy =>
            let v := match log₁[used]? with
              | some (some y₁) => if y = y₁ then g₁ ⟨used, hlt⟩ y₁ else vy
              | _ => vy
            (piTailDist p (used + 1) pref).map fun f =>
              rawPassProj n cw answers dflt (cont (F.nizkProveOut d v))
                (((y, v.1), v.2.1, none) :: table) ((y, v.1) :: log) count (used + 1)
                (patchFrom 0 g₁ log₁ f) := by
        rw [piTailDist_map_step p hlt pref, PMF.bind_map]
        refine congrArg (PMF.bind p) (funext fun g => congrArg (PMF.map · _) (funext fun f => ?_))
        rw [rawPassProj_query_bind (hstep _) rfl]
        simp [rawPassProj]
      rw [hprove _, hprove _, PMF.pi_map_eval _ y, indCoinLaw_map_eval n y]
      exact congrArg (PMF.bind _) (funext fun _ => ih _ _ _ count (used + 1) (by omega) pref)

/-- Combined two-pass lazy `PMF.pi` equivalence for any query-bounded raw program and adaptive
pass-2 answer schedule. -/
private theorem pi_lazy_twoPass {α β : Type} {prog : OracleComp RawWordSpec α} {B : ℕ}
    (hR : IsQueryBounded prog B) (ans₂ : RawProj F d m α → List (BitString m))
    (post : RawProj F d m α → RawProj F d m α → β) :
    (PMF.iid (piCoinLaw (F := F) n d m) (B + B)).map (fun f =>
      let raw₁ := rawPassProj n cw answers dflt prog [] [] 0 0 f
      post raw₁ (rawPassProj n cw (ans₂ raw₁) dflt prog [] [] 0 0 f)) =
    (PMF.iid (indRawLaw (F := F) n d m) (B + B)).bind fun s₁ =>
      (PMF.iid (indRawLaw (F := F) n d m) (B + B)).bind fun s₂ =>
        let g₁ : Fin (B + B) → SimTable F d m := fun i => F.schnorrOptCoinEval d (s₁ i)
        let g₂ : Fin (B + B) → SimTable F d m := fun i => F.schnorrOptCoinEval d (s₂ i)
        let log₁ := F.nizkTypedRunLog d cw (piSigner n d m cw) dflt answers prog
          ⟨[], [], 0, List.ofFn g₁⟩
        let raw₁ := rawPassProj n cw answers dflt prog [] [] 0 0 g₁
        PMF.pure (post raw₁ (rawPassProj n cw (ans₂ raw₁) dflt prog [] [] 0 0
          (patchFrom 0 g₁ log₁ g₂))) := by
  let pref₀ : Fin (B + B) → SimTable F d m :=
    fun _ => (piCoinLaw (F := F) n d m).support_nonempty.some
  have h1 := pi_lazy_pass1 n cw answers dflt hR [] [] 0 0 (by omega) pref₀
  simp only [piTailDist_zero, List.drop_zero] at h1
  have hpiMap : PMF.iid (indCoinLaw (F := F) n d m) (B + B) =
      (PMF.iid (indRawLaw (F := F) n d m) (B + B)).map (fun s i => F.schnorrOptCoinEval d (s i)) :=
    PMF.iid_map _ _ _
  trans (((PMF.iid (piCoinLaw (F := F) n d m) (B + B)).map fun f =>
      (rawPassProj n cw answers dflt prog [] [] 0 0 f, f)).map fun (raw₁, f) =>
        post raw₁ (rawPassProj n cw (ans₂ raw₁) dflt prog [] [] 0 0 f))
  · rw [PMF.map_comp]
    rfl
  rw [h1, PMF.map_bind, hpiMap, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun s₁ => ?_)
  dsimp only [Function.comp_apply]
  let g₁ : Fin (B + B) → SimTable F d m := fun i => F.schnorrOptCoinEval d (s₁ i)
  let log₁ := F.nizkTypedRunLog d cw (piSigner n d m cw) dflt answers prog ⟨[], [], 0, List.ofFn g₁⟩
  let raw₁ := rawPassProj n cw answers dflt prog [] [] 0 0 g₁
  have h2 := congrArg (PMF.map (post raw₁))
    (pi_lazy_pass2 n cw (ans₂ raw₁) dflt g₁ log₁ hR [] [] 0 0 (by omega) pref₀)
  simp only [piTailDist_zero] at h2
  rw [hpiMap, PMF.map_comp, PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp] at h2
  exact (PMF.map_comp _ _ _).trans h2

end RawPass

private theorem nizkBanksMatch_patched {B : ℕ} (s₁ s₂ : Fin Q → BitString m × ℕ)
    (log₁ : List (Option (F.Carrier d))) (answers : List (List Bool)) (hBQ : B ≤ Q) :
    F.NIZKBanksMatch d (piSimSrc (F := F) n d m).eval
      ⟨(List.ofFn s₁).map (fun c => ⟨List.ofFn c.1, c.2⟩),
        (List.ofFn s₂).map (fun c => ⟨List.ofFn c.1, c.2⟩),
        log₁.map (F.encodeQuerySlot d), answers⟩
      (List.ofFn (patchFrom 0 (fun i => F.schnorrOptCoinEval d (s₁ i)) log₁
        (fun i => F.schnorrOptCoinEval d (s₂ i))))
      (piSimSrc (F := F) n d m).coins.support_nonempty.some B := by
  intro i hi y
  have hiQ : i < Q := lt_of_lt_of_le hi hBQ
  have hgetP : (log₁.map (F.encodeQuerySlot d)).getD i ⟨false, []⟩ =
      (log₁[i]?).elim ⟨false, []⟩ (F.encodeQuerySlot d) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases log₁[i]? <;> rfl
  simp only [nizkSelectCoin, hgetP, piSimSrc, SimCoinSource.ofFintype, patchFrom_zero_apply,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn, hiQ, dite_true,
    Option.map_some, Option.getD_some]
  cases log₁[i]? with
  | none => exact nizkMatchCoin d y (s₂ ⟨i, hiQ⟩)
  | some oy =>
    cases oy with
    | none => simpa using nizkMatchCoin d y (s₂ ⟨i, hiQ⟩)
    | some y₁ =>
      by_cases hy : y = y₁
      · subst hy
        simpa using nizkMatchCoin d y (s₁ ⟨i, hiQ⟩)
      · simpa [hy, Ne.symm hy, (F.encode_injective d).eq_iff] using nizkMatchCoin d y (s₂ ⟨i, hiQ⟩)

section MachineBridge

variable {k : ℕ} {Control : Type} (cw : Bool)
  (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)

private noncomputable abbrev piForkProg (hm : 2 ^ m ≤ F.order d) (u : F.Carrier d) :=
  simForkingProg (F.schnorrOptSigma d hm) (piSimSrc (F := F) n d m)
    (F.schnorrNIZKValid d cw) (fun _ => true)
    (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u)

private noncomputable def simForkAlgOfRaw (hm : 2 ^ m ≤ F.order d) (u : F.Carrier d)
    (dflt : BitString m) {B : ℕ} (ans : Fin (B + 1) → BitString m)
    (r : RawProj F d m (List Bool × List Bool)) :=
  let ((out, table, log, count), qs) := r
  let fin := OracleComp.runWithAnswers dflt
    (ForkingReduction.finish (FiatShamirNIZK.check (F.schnorrOptSigma d hm) fun _ => true)
      (F.decodeNIZKOutput d false u out, ⟨table, log, count, ([] : List (SimTable F d m))⟩))
    ((List.ofFn ans).drop qs.length)
  (OracleComp.validIndex (B + 1) (qs ++ fin.2).length fin.1.1, (fin.1, qs ++ fin.2))

private theorem simForkingAlg_of_raw (hm : 2 ^ m ≤ F.order d) (u : F.Carrier d) (tape : List Bool)
    (f : Fin (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) → SimTable F d m)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (dflt : BitString m) :
    OracleComp.forkingAlgorithm dflt (savedCoinBudget c e keyC keyD n + 1)
        (piForkProg n cw machine c e keyC keyD hm u) (tape, List.ofFn f) answers =
      simForkAlgOfRaw hm u dflt answers
        (rawPassProj n cw (List.ofFn answers) dflt
          (RawReplay machine c e keyC keyD n d u tape) [] [] 0 0 f) := by
  have hprog :
      ForkingReduction.program (piSigner n d m cw)
        (FiatShamirNIZK.check (F.schnorrOptSigma d hm) fun _ => true)
        ((F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u).prove tape) (List.ofFn f) =
      (OracleComp.interpret (F.nizkTypedSimRawStep d cw (piSigner n d m cw))
        (RawReplay machine c e keyC keyD n d u tape)).run ⟨[], [], 0, List.ofFn f⟩ >>=
        fun (out, st) => ForkingReduction.finish
          (FiatShamirNIZK.check (F.schnorrOptSigma d hm) fun _ => true)
          (F.decodeNIZKOutput d false u out,
            ⟨st.table, st.log, st.count, ([] : List (SimTable F d m))⟩) := by
    simp only [ForkingReduction.program, schnorrNIZKSimProver, RawReplay]
    rw [savedWordReplay_eq_interpret, OracleComp.interpret_map, OracleComp.interpret_interpret,
      StateT.run_map, bind_map_left]
    refine congrArg (_ >>= ·) (funext fun ⟨out, st⟩ => ?_)
    simp [ForkingReduction.finish, ForkingReduction.verdict]
  have hgoal : OracleComp.runWithAnswers dflt
      (piForkProg n cw machine c e keyC keyD hm u (tape, List.ofFn f)) (List.ofFn answers) = _ :=
    congrArg (fun p => OracleComp.runWithAnswers dflt p (List.ofFn answers)) hprog
  dsimp only [OracleComp.forkingAlgorithm, simForkAlgOfRaw, rawPassProj]
  rw [hgoal, OracleComp.runWithAnswers_bind]
  simp only [List.drop_zero]

private theorem forkScalar_simForkingAlg_eq (hm : 2 ^ m ≤ F.order d) (u : F.Carrier d)
    (tape : List Bool)
    (f₁ f₂ : Fin (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) →
      SimTable F d m)
    (answers answers' : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m)
    (dflt : BitString m) :
    let B := savedCoinBudget c e keyC keyD n
    let r₁ := OracleComp.forkingAlgorithm dflt (B + 1)
      (piForkProg n cw machine c e keyC keyD hm u) (tape, List.ofFn f₁) answers
    let r₂ := OracleComp.forkingAlgorithm dflt (B + 1)
      (piForkProg n cw machine c e keyC keyD hm u) (tape, List.ofFn f₂)
      (Probability.Forking.splice (r₁.1.getD 0) answers answers')
    let s₁ := simForkAlgOfRaw hm u dflt answers
      (rawPassProj n cw (List.ofFn answers) dflt
        (RawReplay machine c e keyC keyD n d u tape) [] [] 0 0 f₁)
    let ans₂ := Probability.Forking.splice (s₁.1.getD 0) answers answers'
    forkScalar d hm answers answers' r₁ r₂ =
      forkScalar d hm answers answers' s₁
        (simForkAlgOfRaw hm u dflt ans₂
          (rawPassProj n cw (List.ofFn ans₂) dflt
            (RawReplay machine c e keyC keyD n d u tape) [] [] 0 0 f₂)) := by
  have h1 := simForkingAlg_of_raw n cw machine c e keyC keyD hm u tape f₁ answers dflt
  refine congrArg₂ (forkScalar d hm answers answers') h1 ?_
  have hspl := congrArg (fun x => Probability.Forking.splice (x.1.getD 0) answers answers') h1
  exact (congrArg (OracleComp.forkingAlgorithm dflt (savedCoinBudget c e keyC keyD n + 1)
    (piForkProg n cw machine c e keyC keyD hm u) (tape, List.ofFn f₂)) hspl).trans
    (simForkingAlg_of_raw n cw machine c e keyC keyD hm u tape f₂ _ dflt)

private theorem map_eval_schnorrNIZKPiExtractorCore (width : ℕ → ℕ)
    (hm : 2 ^ width n ≤ F.order d) (u : F.Carrier d) :
    (ProbComp.eval (F.schnorrNIZKTwoPassCore machine c e keyC keyD false cw width n
        (d, F.encode d u))).map (fun g => (ofBits g : ZMod (F.order d))) =
      ((Probability.Forking.fork
        (simForkCoins (SimCoinSource.ofFintype (F.schnorrOptSampledSimulate n d))
          (F.schnorrNIZKSimProver machine c e keyC keyD n d (width n) false cw u)
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n))
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n)))
          (savedCoinBudget c e keyC keyD n + 1)
          (simForkingProg (F.schnorrOptSigma d hm)
            (SimCoinSource.ofFintype (F.schnorrOptSampledSimulate n d))
            (F.schnorrNIZKValid d cw) (fun _ => true)
            (F.schnorrNIZKSimProver machine c e keyC keyD n d (width n) false cw u)))).map
        fun res =>
          res.map fun (_, (out, _), (out', _)) =>
            (out.2.message,
              F.schnorrOptExtract d hm out.2.message out.2.commitment out.2.challenge
                out.2.response out'.2.challenge out'.2.response)).map
        (fun r => (r.map Prod.snd).getD 0) := by
  let B := savedCoinBudget c e keyC keyD n
  let Q := B + B
  let m := width n
  let dflt := Classical.arbitrary (BitString m)
  let src := piSimSrc (F := F) n d m
  simp only [schnorrNIZKTwoPassCore, Bool.false_eq_true, ↓reduceIte, BitString.eval_sampleList,
    F.eval_replicate_sampleNIZKSimCoin, schnorrOptSampledSimCoinSource,
    ProbComp.eval_replicate_sampleList, Probability.Forking.fork, simForkCoins, pmf_norm]
  rw [show (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u).coins =
    BitString.uniformList B from rfl]
  peel_binds tape answers answers'
  let rawProg := RawReplay machine c e keyC keyD n d u tape
  have hR : IsQueryBounded rawProg B :=
    isQueryBounded_savedWordReplay machine _ (fun _ _ => IsCostBounded.query _) c e keyC keyD n
      (F.encode d u) tape
  let ans₂Of (raw₁ : RawProj F d m (List Bool × List Bool)) :=
    Probability.Forking.splice ((simForkAlgOfRaw hm u dflt answers raw₁).1.getD 0) answers answers'
  let post (raw₁ raw₂ : RawProj F d m (List Bool × List Bool)) :=
    forkScalar d hm answers answers' (simForkAlgOfRaw hm u dflt answers raw₁)
      (simForkAlgOfRaw hm u dflt (ans₂Of raw₁) raw₂)
  symm
  trans ((PMF.iid (piCoinLaw (F := F) n d m) Q).map fun f =>
    let raw₁ := rawPassProj n cw (List.ofFn answers) dflt rawProg [] [] 0 0 f
    post raw₁ (rawPassProj n cw (List.ofFn (ans₂Of raw₁)) dflt rawProg [] [] 0 0 f))
  · rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun f => congrArg PMF.pure ?_)
    exact (forkScalar_eq_onTapes d hm dflt (piForkProg n cw machine c e keyC keyD hm u)
      (tape, List.ofFn f) answers answers').symm.trans
      (forkScalar_simForkingAlg_eq n cw machine c e keyC keyD hm u tape f f answers answers' dflt)
  rw [pi_lazy_twoPass n cw (List.ofFn answers) dflt hR (fun raw₁ => List.ofFn (ans₂Of raw₁)) post]
  peel_binds s₁ s₂
  let cw₁ := (List.ofFn s₁).map fun coin => (⟨List.ofFn coin.1, coin.2⟩ : NIZKSimCoin)
  let cw₂ := (List.ofFn s₂).map fun coin => (⟨List.ofFn coin.1, coin.2⟩ : NIZKSimCoin)
  let g₁ : Fin Q → SimTable F d m := fun i => F.schnorrOptCoinEval d (s₁ i)
  let g₂ : Fin Q → SimTable F d m := fun i => F.schnorrOptCoinEval d (s₂ i)
  let log₁ := F.nizkTypedRunLog d cw (piSigner n d m cw) dflt (List.ofFn answers) rawProg
    ⟨[], [], 0, List.ofFn g₁⟩
  have hmatch₁ : F.NIZKBanksMatch d src.eval ⟨cw₁, cw₁, [], (List.ofFn answers).map List.ofFn⟩
      (List.ofFn g₁) src.coins.support_nonempty.some B := by
    simpa [cw₁, g₁] using nizkBanksMatch_patched n s₁ s₁ [] ((List.ofFn answers).map List.ofFn)
      (Nat.le_add_right B B)
  have hmatch₂ := nizkBanksMatch_patched n s₁ s₂ log₁
    ((List.ofFn (Probability.Forking.splice
      ((OracleComp.forkingAlgorithm dflt (B + 1) (piForkProg n cw machine c e keyC keyD hm u)
        (tape, List.ofFn g₁) answers).1.getD 0) answers answers')).map List.ofFn)
    (Nat.le_add_right B B)
  dsimp only [post, ans₂Of]
  rw [← forkScalar_simForkingAlg_eq n cw machine c e keyC keyD hm u tape g₁
    (patchFrom 0 g₁ log₁ g₂) answers answers' dflt]
  exact (eval_schnorrNIZKTwoPass_of_banksMatch machine c e keyC keyD n d hm false cw u tape src
    cw₁ cw₂ (List.ofFn g₁) (List.ofFn (patchFrom 0 g₁ log₁ g₂)) answers answers' dflt hmatch₁
    hmatch₂).symm

end MachineBridge

end LazyPi

/-- Exact `discreteLogGame` equality for the lazy `PMF.pi` two-pass extractor core
(`decodeOuter = false`), stated in unfolded `Probability.Forking.fork` form so the pinned
`fiatShamirNIZKSimExtract` consumers remain solely the named theorems in `Security.lean`. -/
theorem discreteLogGame_schnorrNIZKPiExtractorCore {F : DecodablePrimeOrderGroupFamily}
    {k : ℕ} {Control : Type} (cw : Bool)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ)
    [Fintype (F.Carrier (description n))] (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (if cw then F.schnorrNIZKSimPiExtractor machine c e keyC keyD width
          else F.schnorrNIZKSimExtPiExtractor machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => ((Probability.Forking.fork
          (simForkCoins (SimCoinSource.ofFintype (F.schnorrOptSampledSimulate n (description n)))
            (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) false cw u)
            (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n))
          (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n)))
            (savedCoinBudget c e keyC keyD n + 1)
            (simForkingProg (F.schnorrOptSigma (description n) hm)
              (SimCoinSource.ofFintype (F.schnorrOptSampledSimulate n (description n)))
              (F.schnorrNIZKValid (description n) cw) (fun _ => true)
              (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) false cw
                u)))).map fun res =>
            res.map fun (_, (out, _), (out', _)) =>
              (out.2.message,
                F.schnorrOptExtract (description n) hm out.2.message out.2.commitment
                  out.2.challenge out.2.response out'.2.challenge out'.2.response)).map
          (fun r => (r.map Prod.snd).getD 0)) := by
  rw [F.ite_schnorrNIZKPiExtractor_eq machine c e keyC keyD cw width]
  exact discreteLogGame_eq_oneWayGame_of_map_eval description _ n _
    (map_eval_schnorrNIZKPiExtractorCore n cw machine c e keyC keyD width hm)

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
