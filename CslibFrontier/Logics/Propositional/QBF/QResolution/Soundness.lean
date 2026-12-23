/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.QBF.Assignment
public import CslibFrontier.Logics.Propositional.QBF.QResolution.Defs
import CslibFrontier.Logics.Propositional.CNF.Restrict
import CslibFrontier.Logics.Propositional.QBF.Blocks

/-!
# Causal strategies, soundness, and refutation completeness for Q- and QU-Resolution

Develops causal universal strategies (`PCNF.evalPrefStrategy`), soundness of `QU-Resolution`
(`PCNF.IsProof.soundness`, `PCNF.IsProof.exists_winningStrategy`), and refutation completeness of
`Q-Resolution` (`PCNF.completeness_qRes`, `PCNF.refutable_iff_eval_false`).

## Main definitions

* `Cslib.Logic.PL.QBF.PCNF.evalPrefStrategy`: evaluate a quantifier prefix against a causal
  universal strategy.

## Main results

* `Cslib.Logic.PL.QBF.PCNF.eval_toQBF_eq_false_of_winningStrategy`: a winning causal universal
  strategy witnesses falsity of `Φ.toQBF`.
* `Cslib.Logic.PL.QBF.PCNF.IsProof.soundness`: soundness of `Q-Resolution` and `QU-Resolution`.
* `Cslib.Logic.PL.QBF.PCNF.IsProof.exists_winningStrategy`: existence of a winning causal strategy
  from any `QU-Resolution` refutation.
* `Cslib.Logic.PL.QBF.PCNF.completeness_qRes`: refutation completeness of `Q-Resolution`.
* `Cslib.Logic.PL.QBF.PCNF.refutable_iff_eval_false`: exact semantic characterization of
  `Q-Resolution` refutability for well-formed `PCNF`s.
-/

public section

namespace Cslib.Logic.PL.QBF

open Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-- Evaluate a quantifier prefix with existential choices given by `α` and universal choices given
by a causal strategy `S : V → (V → Bool) → Bool` (whose decision at universal `u` only observes
the assignment `σ` accumulated from outer blocks). -/
@[expose] def PCNF.evalPrefStrategy :
    List (Bool × List V) → (V → (V → Bool) → Bool) → (V → Bool) → (V → Bool) → V → Bool
  | [], _, _, σ => σ
  | (true, vs) :: rest, S, α, σ =>
      PCNF.evalPrefStrategy rest S α (QBF.updates σ vs (vs.map α))
  | (false, vs) :: rest, S, α, σ =>
      PCNF.evalPrefStrategy rest S α (QBF.updates σ vs (vs.map fun u => S u σ))

private theorem evalPrefStrategy_eq_of_eqOn {pref : List (Bool × List V)}
    {S : V → (V → Bool) → Bool} {α₁ α₂ σ : V → Bool}
    (h : ∀ v ∈ PCNF.prefVarsList pref, α₁ v = α₂ v) :
    PCNF.evalPrefStrategy pref S α₁ σ = PCNF.evalPrefStrategy pref S α₂ σ := by
  induction pref generalizing σ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨_ | _, vs⟩ <;> simp only [PCNF.prefVarsList_cons, List.mem_append] at h
    · exact ih fun v hv => h v (Or.inr hv)
    · simpa only [PCNF.evalPrefStrategy, List.map_congr_left fun v hv => h v (Or.inl hv)] using
        ih fun v hv => h v (Or.inr hv)

private theorem evalPrefStrategy_of_notMem {pref : List (Bool × List V)}
    {S : V → (V → Bool) → Bool} {α σ : V → Bool} {x : V}
    (hx : x ∉ PCNF.prefVarsList pref) :
    PCNF.evalPrefStrategy pref S α σ x = σ x := by
  induction pref generalizing σ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨_ | _, vs⟩ <;>
      simp only [PCNF.prefVarsList_cons, List.mem_append, not_or] at hx <;>
      rw [PCNF.evalPrefStrategy, ih hx.2, QBF.updates_of_notMem hx.1]

private theorem evalPrefStrategy_congr_strategy {pref : List (Bool × List V)}
    {S₁ S₂ : V → (V → Bool) → Bool} {α σ : V → Bool}
    (h : ∀ u ∈ PCNF.prefVarsList pref, ∀ τ : V → Bool,
      (∀ x, x ∉ PCNF.prefVarsList pref → τ x = σ x) → S₁ u τ = S₂ u τ) :
    PCNF.evalPrefStrategy pref S₁ α σ = PCNF.evalPrefStrategy pref S₂ α σ := by
  induction pref generalizing σ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨q, vs⟩
    simp only [PCNF.prefVarsList_cons, List.mem_append] at h
    have hstep (w : List Bool) :
        PCNF.evalPrefStrategy rest S₁ α (QBF.updates σ vs w) =
          PCNF.evalPrefStrategy rest S₂ α (QBF.updates σ vs w) :=
      ih fun u hu τ hτ => h u (Or.inr hu) τ fun x hx =>
        (hτ x fun hx' => hx (Or.inr hx')).trans
          (QBF.updates_of_notMem (fun hx' => hx (Or.inl hx')) _)
    cases q
    · simpa only [PCNF.evalPrefStrategy,
        List.map_congr_left fun u hu => h u (Or.inl hu) σ fun _ _ => rfl] using hstep _
    · exact hstep _

omit [DecidableEq V] in
private theorem nodup_prefVarsList_cons {q : Bool} {vs : List V} {rest : List (Bool × List V)}
    (h : (PCNF.prefVarsList ((q, vs) :: rest)).Nodup) :
    vs.Nodup ∧ (PCNF.prefVarsList rest).Nodup ∧ ∀ v ∈ vs, v ∉ PCNF.prefVarsList rest :=
  let ⟨h1, h2, h3⟩ := List.nodup_append.1 h
  ⟨h1, h2, fun v hv hmem => h3 v hv v hmem rfl⟩

private theorem winningStrategy_cons_ex {vs : List V} {rest : List (Bool × List V)} {ψ : QBF V}
    {σ : V → Bool} (hvs_nd : vs.Nodup) (hdisj : ∀ v ∈ vs, v ∉ PCNF.prefVarsList rest)
    (ih : ∀ σ', (PCNF.prefixQBF rest ψ).eval σ' = false ↔
      ∃ S, ∀ α, ψ.eval (PCNF.evalPrefStrategy rest S α σ') = false) :
    (PCNF.prefixQBF ((true, vs) :: rest) ψ).eval σ = false ↔
      ∃ S, ∀ α, ψ.eval (PCNF.evalPrefStrategy ((true, vs) :: rest) S α σ) = false := by
  constructor
  · intro hfalse
    have hw (w : List Bool) (hwlen : w.length = vs.length) :
        ∃ S_w, ∀ α, ψ.eval (PCNF.evalPrefStrategy rest S_w α (QBF.updates σ vs w)) = false :=
      (ih _).1 (Bool.eq_false_iff.2 fun ht =>
        Bool.noConfusion (hfalse.symm.trans ((QBF.eval_exs_iff_word vs _ σ).2 ⟨w, hwlen, ht⟩)))
    let chooseS (w : List Bool) : V → (V → Bool) → Bool :=
      if hlen : w.length = vs.length then Classical.choose (hw w hlen) else fun _ _ => false
    refine ⟨fun u τ => chooseS (vs.map τ) u τ, fun α => ?_⟩
    rw [PCNF.evalPrefStrategy, evalPrefStrategy_congr_strategy (S₂ := chooseS (vs.map α))
      fun _ _ τ hτ => by
        rw [show vs.map τ = vs.map α from
          (QBF.map_updates hvs_nd (List.length_map α)) ▸
            List.map_congr_left fun x hx => hτ x (hdisj x hx)]]
    simpa [chooseS] using Classical.choose_spec (hw (vs.map α) (List.length_map α)) α
  · rintro ⟨S, hS⟩
    refine Bool.eq_false_iff.2 fun htrue => ?_
    obtain ⟨w, hwlen, hbody⟩ := (QBF.eval_exs_iff_word vs _ σ).1 htrue
    let β : V → Bool := QBF.updates σ vs w
    refine Bool.noConfusion (((ih β).2 ⟨S, fun α' => ?_⟩).symm.trans hbody)
    let α'' : V → Bool := fun x => if x ∈ vs then β x else α' x
    have hmapα'' : vs.map α'' = w :=
      (QBF.map_updates hvs_nd hwlen (σ := σ)) ▸ List.map_congr_left fun x hx => by simp [α'', hx, β]
    rw [evalPrefStrategy_eq_of_eqOn (pref := rest) (S := S) (σ := β) (α₁ := α') (α₂ := α'')
      fun x hx => by simp [α'', show x ∉ vs from fun h => hdisj x h hx]]
    simpa only [PCNF.evalPrefStrategy, hmapα''] using hS α''

private theorem winningStrategy_cons_all {vs : List V} {rest : List (Bool × List V)} {ψ : QBF V}
    {σ : V → Bool} (hvs_nd : vs.Nodup) (hdisj : ∀ v ∈ vs, v ∉ PCNF.prefVarsList rest)
    (ih : ∀ σ', (PCNF.prefixQBF rest ψ).eval σ' = false ↔
      ∃ S, ∀ α, ψ.eval (PCNF.evalPrefStrategy rest S α σ') = false) :
    (PCNF.prefixQBF ((false, vs) :: rest) ψ).eval σ = false ↔
      ∃ S, ∀ α, ψ.eval (PCNF.evalPrefStrategy ((false, vs) :: rest) S α σ) = false := by
  constructor
  · intro hfalse
    obtain ⟨w, hwlen, hbody⟩ : ∃ w : List Bool, w.length = vs.length ∧
        (PCNF.prefixQBF rest ψ).eval (QBF.updates σ vs w) = false := by
      by_contra hnot
      push Not at hnot
      exact Bool.noConfusion (hfalse.symm.trans ((QBF.eval_alls_iff_word vs _ σ).2 fun w hw =>
        Bool.eq_true_of_not_eq_false (hnot w hw)))
    obtain ⟨S_rest, hS_rest⟩ := (ih _).1 hbody
    let β : V → Bool := QBF.updates σ vs w
    refine ⟨fun u τ => if u ∈ vs then β u else S_rest u τ, fun α => ?_⟩
    have hmap : (vs.map fun u => if u ∈ vs then β u else S_rest u σ) = w :=
      (QBF.map_updates hvs_nd hwlen (σ := σ)) ▸ List.map_congr_left fun u hu => by simp [hu, β]
    rw [PCNF.evalPrefStrategy, hmap,
      evalPrefStrategy_congr_strategy (S₂ := S_rest) fun u hu _ _ => by
        simp [show u ∉ vs from fun h => hdisj u h hu]]
    exact hS_rest α
  · rintro ⟨S, hS⟩
    exact Bool.eq_false_iff.2 fun htrue => Bool.noConfusion
      (((ih _).2 ⟨S, fun α => by simpa only [PCNF.evalPrefStrategy] using hS α⟩).symm.trans
        ((QBF.eval_alls_iff_word vs _ σ).1 htrue _ (List.length_map _)))

private theorem prefixQBF_eval_eq_false_iff_exists_winningStrategy :
    ∀ (pref : List (Bool × List V)) (_ : (PCNF.prefVarsList pref).Nodup)
      (ψ : QBF V) (σ : V → Bool),
      ((PCNF.prefixQBF pref ψ).eval σ = false ↔
        ∃ S : V → (V → Bool) → Bool,
          ∀ α : V → Bool, ψ.eval (PCNF.evalPrefStrategy pref S α σ) = false)
  | [], _, _, σ => ⟨fun h => ⟨fun _ _ => false, fun _ => h⟩, fun ⟨_, hS⟩ => hS σ⟩
  | (true, _) :: rest, hnd, ψ, _ =>
    let ⟨hvs_nd, hrest_nd, hdisj⟩ := nodup_prefVarsList_cons hnd
    winningStrategy_cons_ex hvs_nd hdisj
      (prefixQBF_eval_eq_false_iff_exists_winningStrategy rest hrest_nd ψ)
  | (false, _) :: rest, hnd, ψ, _ =>
    let ⟨hvs_nd, hrest_nd, hdisj⟩ := nodup_prefVarsList_cons hnd
    winningStrategy_cons_all hvs_nd hdisj
      (prefixQBF_eval_eq_false_iff_exists_winningStrategy rest hrest_nd ψ)

/-- If a causal universal strategy falsifies `Φ.matrix` for every existential assignment `α`, then
`Φ.toQBF` evaluates to `false`. -/
theorem PCNF.eval_toQBF_eq_false_of_winningStrategy {Φ : PCNF V} (hnd : Φ.prefVars.Nodup)
    (S : V → (V → Bool) → Bool)
    (hwin : ∀ α : V → Bool,
      Φ.matrix.eval (PCNF.evalPrefStrategy Φ.pref S α (fun _ => false)) = false) :
    Φ.toQBF.eval (fun _ => false) = false :=
  (prefixQBF_eval_eq_false_iff_exists_winningStrategy Φ.pref hnd (QBF.ofCNF Φ.matrix)
    (fun _ => false)).2 ⟨S, fun α => by simpa only [QBF.eval_ofCNF] using hwin α⟩

/-- A `∃ xs ∀ z ∃ ts` prenex CNF evaluates to `false` whenever every matrix-satisfying assignment
sets `z` to a value disagreeing with a function of the `xs`-coordinates. -/
theorem PCNF.eval_toQBF_eq_false_of_threeBlock {Φ : PCNF V} {xs ts : List V} {z : V}
    (hpref : Φ.pref = [(true, xs), (false, [z]), (true, ts)])
    (hnd : Φ.prefVars.Nodup) (f : (V → Bool) → Bool)
    (hf : ∀ σ₁ σ₂ : V → Bool, (∀ x ∈ xs, σ₁ x = σ₂ x) → f σ₁ = f σ₂)
    (hmat : ∀ τ : V → Bool, Φ.matrix.eval τ = true → τ z ≠ f τ) :
    Φ.toQBF.eval (fun _ => false) = false := by
  have hnd' : (xs ++ z :: ts).Nodup := by simpa [PCNF.prefVars, hpref] using hnd
  have hdisj := (List.nodup_append.1 hnd').2.2
  have hz_ts : z ∉ ts := (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1
  let S : V → (V → Bool) → Bool := fun v σ => if v = z then f σ else false
  refine PCNF.eval_toQBF_eq_false_of_winningStrategy hnd S fun α =>
    Bool.eq_false_iff.2 fun htrue => ?_
  let σ₁ := QBF.updates (fun _ => false) xs (xs.map α)
  let σ₂ := Function.update σ₁ z (f σ₁)
  let τ := PCNF.evalPrefStrategy Φ.pref S α (fun _ => false)
  have hτ_eq : τ = QBF.updates σ₂ ts (ts.map α) := by
    simp [τ, hpref, PCNF.evalPrefStrategy, S, QBF.updates, σ₁, σ₂]
  have hτ_xs : ∀ x ∈ xs, σ₁ x = τ x := fun x hx => by
    rw [hτ_eq, QBF.updates_of_notMem fun h => hdisj x hx x (List.mem_cons_of_mem z h) rfl]
    exact (Function.update_of_ne (fun h => hdisj x hx z List.mem_cons_self h) (f σ₁) σ₁).symm
  exact hmat τ htrue <|
    calc τ z = QBF.updates σ₂ ts (ts.map α) z := congrFun hτ_eq z
      _ = σ₂ z := QBF.updates_of_notMem hz_ts _
      _ = f σ₁ := Function.update_self z (f σ₁) σ₁
      _ = f τ := hf σ₁ τ hτ_xs

private def prefDual (pref : List (Bool × List V)) : List (Bool × List V) :=
  pref.map fun p => (!p.1, p.2)

omit [DecidableEq V] in
private theorem prefDual_cons (q : Bool) (vs : List V) (rest : List (Bool × List V)) :
    prefDual ((q, vs) :: rest) = (!q, vs) :: prefDual rest := rfl

omit [DecidableEq V] in
private theorem prefVarsList_prefDual (pref : List (Bool × List V)) :
    PCNF.prefVarsList (prefDual pref) = PCNF.prefVarsList pref := by
  simp [PCNF.prefVarsList, prefDual, List.map_map, Function.comp_def]

private theorem eval_prefixQBF_prefDual (pref : List (Bool × List V)) (ψ : QBF V) (σ : V → Bool) :
    (PCNF.prefixQBF (prefDual pref) (.not ψ)).eval σ = !(PCNF.prefixQBF pref ψ).eval σ := by
  induction pref generalizing σ with
  | nil => simp [prefDual]
  | cons p rest ih =>
    rcases p with ⟨_ | _, vs⟩ <;> apply Bool.eq_iff_iff.2
    · simp only [prefDual_cons, Bool.not_false, PCNF.prefixQBF_cons_true,
        PCNF.prefixQBF_cons_false, QBF.eval_exs_iff_word, Bool.not_eq_true', Bool.eq_false_iff,
        ne_eq, QBF.eval_alls_iff_word, ih, not_forall, exists_prop]
    · simp only [prefDual_cons, Bool.not_true, PCNF.prefixQBF_cons_false,
        PCNF.prefixQBF_cons_true, QBF.eval_alls_iff_word, Bool.not_eq_true', Bool.eq_false_iff,
        ne_eq, QBF.eval_exs_iff_word, ih, not_exists, not_and]

private theorem updates_map_apply_of_mem {vs : List V} (hnd : vs.Nodup) (σ α : V → Bool)
    {v : V} (hv : v ∈ vs) : QBF.updates σ vs (vs.map α) v = α v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hm := congrArg (fun l => l[i]?) (QBF.map_updates hnd (σ := σ) (List.length_map α))
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi] at hm
  exact Option.some.inj hm

private theorem evalPrefStrategy_prefDual_eq_of_nonEx :
    ∀ (rest : List (Bool × List V)) (_ : (PCNF.prefVarsList rest).Nodup)
      (E : V → (V → Bool) → Bool) (β₁ β₂ σ₁ σ₂ : V → Bool) (w : V),
      (∀ ke, PCNF.quantOf? rest w ≠ some (true, ke)) →
      (w ∉ PCNF.prefVarsList rest → σ₁ w = σ₂ w) →
      β₁ w = β₂ w →
      PCNF.evalPrefStrategy (prefDual rest) E β₁ σ₁ w =
        PCNF.evalPrefStrategy (prefDual rest) E β₂ σ₂ w
  | [], _, _, _, _, _, _, _, _, hσ, _ => hσ (by simp)
  | (q, vs) :: rest, hnd, E, β₁, β₂, σ₁, σ₂, w, hne, hσ, hβ => by
    obtain ⟨hvs_nd, hrest_nd, hdisj⟩ := nodup_prefVarsList_cons hnd
    simp only [PCNF.prefVarsList_cons, List.mem_append, not_or] at hσ
    have hne_rest (ke : ℕ) (hk : PCNF.quantOf? rest w = some (true, ke)) : False :=
      if hwvs : w ∈ vs then hdisj w hwvs (PCNF.mem_prefVarsList_iff_quantOf?.2 (hk ▸ rfl))
      else hne (ke + 1) (by simp [PCNF.quantOf?, hwvs, hk])
    by_cases hwvs : w ∈ vs
    · cases q
      · have hw_not : w ∉ PCNF.prefVarsList (prefDual rest) :=
          (prefVarsList_prefDual rest).symm ▸ hdisj w hwvs
        simp only [prefDual_cons, Bool.not_false, PCNF.evalPrefStrategy]
        rw [evalPrefStrategy_of_notMem hw_not, evalPrefStrategy_of_notMem hw_not,
          updates_map_apply_of_mem hvs_nd σ₁ β₁ hwvs, updates_map_apply_of_mem hvs_nd σ₂ β₂ hwvs,
          hβ]
      · exact (hne 0 (by simp [PCNF.quantOf?, hwvs])).elim
    · cases q <;>
        exact evalPrefStrategy_prefDual_eq_of_nonEx rest hrest_nd E β₁ β₂ _ _ w hne_rest
          (fun hnot => by
            rw [QBF.updates_of_notMem hwvs, QBF.updates_of_notMem hwvs]
            exact hσ ⟨hwvs, hnot⟩) hβ

private theorem evalPrefStrategy_prefDual_update_agree :
    ∀ (pref : List (Bool × List V)) (_ : (PCNF.prefVarsList pref).Nodup)
      (E : V → (V → Bool) → Bool) (β σ : V → Bool) (u : V) (b₀ : Bool) (k : ℕ),
      PCNF.quantOf? pref u = some (false, k) →
      (PCNF.evalPrefStrategy (prefDual pref) E (Function.update β u b₀) σ u = b₀) ∧
      (∀ w : V, w ≠ u →
        (∀ ke, PCNF.quantOf? pref w = some (true, ke) → ke < k) →
        PCNF.evalPrefStrategy (prefDual pref) E (Function.update β u b₀) σ w =
          PCNF.evalPrefStrategy (prefDual pref) E β σ w)
  | [], _, _, _, _, _, _, _, hq => by simp [PCNF.quantOf?] at hq
  | (q, vs) :: rest, hnd, E, β, σ, u, b₀, k, hq => by
    obtain ⟨hvs_nd, hrest_nd, hdisj⟩ := nodup_prefVarsList_cons hnd
    by_cases huvs : u ∈ vs
    · obtain ⟨rfl, rfl⟩ : q = false ∧ 0 = k := by simpa [PCNF.quantOf?, huvs] using hq
      have hu_not : u ∉ PCNF.prefVarsList (prefDual rest) :=
        (prefVarsList_prefDual rest).symm ▸ hdisj u huvs
      refine ⟨?_, fun w hwu hwlt =>
        evalPrefStrategy_prefDual_eq_of_nonEx ((false, vs) :: rest) hnd E
          (Function.update β u b₀) β σ σ w (fun ke hk => by
            have := hwlt ke hk
            omega)
          (fun _ => rfl) (Function.update_of_ne hwu b₀ β)⟩
      simp only [prefDual_cons, Bool.not_false, PCNF.evalPrefStrategy]
      rw [evalPrefStrategy_of_notMem hu_not,
        updates_map_apply_of_mem hvs_nd σ (Function.update β u b₀) huvs, Function.update_self]
    · simp only [PCNF.quantOf?, huvs, ↓reduceIte, Option.map_eq_some_iff] at hq
      rcases hq with ⟨⟨q', k'⟩, hqrest, hpair⟩
      obtain ⟨rfl, rfl⟩ : q' = false ∧ k' + 1 = k := by simpa [Prod.mk.injEq] using hpair
      have hmap_upd : vs.map (Function.update β u b₀) = vs.map β :=
        List.map_congr_left fun x hx =>
          Function.update_of_ne (fun h : x = u => huvs (h ▸ hx)) b₀ β
      cases q <;> simp only [prefDual_cons, Bool.not_false, Bool.not_true, PCNF.evalPrefStrategy,
        hmap_upd] <;>
      · refine ⟨(evalPrefStrategy_prefDual_update_agree rest hrest_nd E β _ u b₀ k' hqrest).1,
          fun w hwu hwlt => ?_⟩
        by_cases hwvs : w ∈ vs
        · have hwnot : w ∉ PCNF.prefVarsList (prefDual rest) :=
            (prefVarsList_prefDual rest).symm ▸ hdisj w hwvs
          rw [evalPrefStrategy_of_notMem hwnot, evalPrefStrategy_of_notMem hwnot]
        · exact (evalPrefStrategy_prefDual_update_agree rest hrest_nd E β _ u b₀ k' hqrest).2
            w hwu fun ke hke =>
              Nat.lt_of_succ_lt_succ (hwlt (ke + 1) (by simp [PCNF.quantOf?, hwvs, hke]))

private theorem exists_quantOf?_of_isAll {Φ : PCNF V} {u : V} (hu : Φ.isAll u = true) :
    ∃ ku, PCNF.quantOf? Φ.pref u = some (false, ku) := by
  rcases hq : PCNF.quantOf? Φ.pref u with _ | ⟨_ | _, ku⟩ <;> simp [PCNF.isAll, hq] at hu
  exact ⟨ku, rfl⟩

private theorem eval_univRed_of_prefDual {Φ : PCNF V} {c : Clause V} {u : V}
    {E : V → (V → Bool) → Bool} (hnd : Φ.prefVars.Nodup) (hnt : CNF.isTautClause c = false)
    (hu : Φ.isAll u = true)
    (hred : ∀ l ∈ c, Φ.isEx l.1 = true → Φ.level l.1 < Φ.level u)
    (hc_sat : ∀ β, c.eval (PCNF.evalPrefStrategy (prefDual Φ.pref) E β (fun _ => false)) = true)
    (β : V → Bool) :
    Clause.eval (PCNF.evalPrefStrategy (prefDual Φ.pref) E β (fun _ => false))
      (c.filter fun l => decide (l.1 ≠ u)) = true := by
  let b₀ : Bool := !decide ((u, true) ∈ c)
  obtain ⟨ku, hqu⟩ := exists_quantOf?_of_isAll hu
  have hagr := evalPrefStrategy_prefDual_update_agree Φ.pref hnd E β (fun _ => false) u b₀ ku hqu
  obtain ⟨⟨v, pol⟩, hl, hleval⟩ :=
    (Clause.eval_eq_true_iff _ _).1 (hc_sat (Function.update β u b₀))
  by_cases hlu : v = u
  · subst hlu
    rw [hagr.1] at hleval
    cases pol
    · by_cases hum : (v, true) ∈ c
      · exact (PCNF.isTautClause_eq_false_iff.1 hnt (v, false) hl hum).elim
      · simp [b₀, hum] at hleval
    · simp [b₀, hl] at hleval
  · have hweq := hagr.2 v hlu fun ke hqle => by
      simpa [PCNF.level, hqu, hqle] using hred (v, pol) hl (by simp [PCNF.isEx, hqle])
    exact (Clause.eval_eq_true_iff _ _).2
      ⟨(v, pol), List.mem_filter.2 ⟨hl, decide_eq_true hlu⟩, hweq ▸ hleval⟩

/-- **Soundness of Q-Resolution and QU-Resolution**: any `PCNF` with duplicate-free prefix
variables (`Φ.prefVars.Nodup`) that is refutable in `QU-Resolution` (and hence in
`Q-Resolution`) evaluates to `false` under the background assignment `fun _ => false`. -/
theorem PCNF.IsProof.soundness {allowUniv : Bool} {Φ : PCNF V} {ls : List (Clause V)}
    (hnd : Φ.prefVars.Nodup) (hpf : Φ.IsProof allowUniv ls) (hnil : [] ∈ ls) :
    Φ.toQBF.eval (fun _ => false) = false := by
  refine Bool.eq_false_iff.2 fun htrue => ?_
  have ht : (PCNF.prefixQBF (prefDual Φ.pref) (.not (QBF.ofCNF Φ.matrix))).eval (fun _ => false) =
      false := (eval_prefixQBF_prefDual _ _ _).trans (congrArg Bool.not htrue)
  obtain ⟨E, hE⟩ := (prefixQBF_eval_eq_false_iff_exists_winningStrategy (prefDual Φ.pref)
    (prefVarsList_prefDual Φ.pref ▸ hnd) (.not (QBF.ofCNF Φ.matrix)) (fun _ => false)).1 ht
  have hE_mat (β : V → Bool) :
      Φ.matrix.eval (PCNF.evalPrefStrategy (prefDual Φ.pref) E β (fun _ => false)) = true := by
    simpa only [QBF.eval, QBF.eval_ofCNF, Bool.not_eq_false'] using hE β
  have hnil_t := hpf.forall_mem
    (P := fun c =>
      ∀ β, c.eval (PCNF.evalPrefStrategy (prefDual Φ.pref) E β (fun _ => false)) = true)
    (fun hcm _ β => (CNF.eval_eq_true_iff _ _).1 (hE_mat β) _ hcm)
    (fun v _ _ _ _ _ _ _ _ _ ih₁ ih₂ β => Clause.eval_resolvent v (ih₁ β) (ih₂ β))
    (fun _ h hcin hu hred ih =>
      eval_univRed_of_prefDual hnd (h.isTautClause_eq_false hcin) hu hred ih)
    hnil (fun _ => false)
  exact Bool.noConfusion hnil_t

/-- Every `PCNF` with duplicate-free prefix variables (`Φ.prefVars.Nodup`) that is refutable in
`QU-Resolution` admits a causal universal winning strategy falsifying `Φ.matrix` under the
background assignment `fun _ => false`. -/
theorem PCNF.IsProof.exists_winningStrategy {allowUniv : Bool} {Φ : PCNF V} {ls : List (Clause V)}
    (hnd : Φ.prefVars.Nodup) (hpf : Φ.IsProof allowUniv ls) (hnil : [] ∈ ls) :
    ∃ S : V → (V → Bool) → Bool,
      ∀ α : V → Bool,
        Φ.matrix.eval (PCNF.evalPrefStrategy Φ.pref S α (fun _ => false)) = false := by
  obtain ⟨S, hS⟩ := (prefixQBF_eval_eq_false_iff_exists_winningStrategy Φ.pref hnd
    (QBF.ofCNF Φ.matrix) (fun _ => false)).1 (hpf.soundness hnd hnil)
  exact ⟨S, fun α => by simpa only [QBF.eval_ofCNF] using hS α⟩

private theorem quantOf?_cons_peel {q : Bool} {v : V} {vs : List V} {rest : List (Bool × List V)}
    {w : V} (hwv : w ≠ v) :
    PCNF.quantOf? ((q, vs) :: rest) w = PCNF.quantOf? ((q, v :: vs) :: rest) w := by
  simp only [PCNF.quantOf?, List.mem_cons, hwv, false_or]

private theorem eval_prefixQBF_eq_of_body {pref : List (Bool × List V)} {ψ₁ ψ₂ : QBF V}
    {σ : V → Bool} {v : V} {b : Bool} (hvnot : v ∉ PCNF.prefVarsList pref)
    (hσv : σ v = b)
    (hbody : ∀ τ : V → Bool, τ v = b → ψ₁.eval τ = ψ₂.eval τ) :
    (PCNF.prefixQBF pref ψ₁).eval σ = (PCNF.prefixQBF pref ψ₂).eval σ := by
  induction pref generalizing σ with
  | nil => exact hbody σ hσv
  | cons p rest ih =>
    rcases p with ⟨q, vs⟩
    simp only [PCNF.prefVarsList_cons, List.mem_append, not_or] at hvnot
    have ih' (w : List Bool) :
        (PCNF.prefixQBF rest ψ₁).eval (QBF.updates σ vs w) =
          (PCNF.prefixQBF rest ψ₂).eval (QBF.updates σ vs w) :=
      ih hvnot.2 (by rw [QBF.updates_of_notMem hvnot.1, hσv])
    apply Bool.eq_iff_iff.2
    cases q
    · simp only [PCNF.prefixQBF_cons_false, QBF.eval_alls_iff_word, ih']
    · simp only [PCNF.prefixQBF_cons_true, QBF.eval_exs_iff_word, ih']

private theorem isProof_lift_cons_nil {allowUniv : Bool} {q : Bool} {rest : List (Bool × List V)}
    {mat : CNF V} {ls : List (Clause V)}
    (h : (PCNF.mk rest mat).IsProof allowUniv ls) :
    (PCNF.mk ((q, []) :: rest) mat).IsProof allowUniv ls := by
  have hqnil (w : V) : PCNF.quantOf? ((q, []) :: rest) w =
      (PCNF.quantOf? rest w).map fun p => (p.1, p.2 + 1) := by simp [PCNF.quantOf?]
  have hisEx (w : V) : (PCNF.mk ((q, []) :: rest) mat).isEx w = (PCNF.mk rest mat).isEx w := by
    rcases hq : PCNF.quantOf? rest w with _ | ⟨_ | _, _⟩ <;> simp [PCNF.isEx, hqnil, hq]
  have hisAll (w : V) : (PCNF.mk ((q, []) :: rest) mat).isAll w = (PCNF.mk rest mat).isAll w := by
    rcases hq : PCNF.quantOf? rest w with _ | ⟨_ | _, _⟩ <;> simp [PCNF.isAll, hqnil, hq]
  induction h with
  | nil => exact .nil
  | axiom_ _ hc hnt ih => exact .axiom_ ih hc hnt
  | resolvent v _ h₁ h₂ hv hv₁ hv₂ hnt ih =>
    exact .resolvent v ih h₁ h₂
      (hv.imp ((hisEx v).trans ·) fun ⟨rfl, hall⟩ => ⟨rfl, (hisAll v).trans hall⟩) hv₁ hv₂ hnt
  | univRed u _ hc hu hred ih =>
    refine .univRed u ih hc ((hisAll u).trans hu) fun l hl hex => ?_
    have hex' := (hisEx l.1).symm.trans hex
    have hlv := hred l hl hex'
    rcases hql : PCNF.quantOf? rest l.1 with _ | ⟨_, _⟩
    · simp [PCNF.isEx, hql] at hex'
    · obtain ⟨_, hqu⟩ := exists_quantOf?_of_isAll hu
      simp only [PCNF.level, hqnil, hql, hqu, Option.map_some] at hlv ⊢
      omega

private theorem isTautClause_eq_false_of_subset_insert {c c' : Clause V} {v : V} {b : Bool}
    (hnt : CNF.isTautClause c = false) (hvb : (v, b) ∉ c')
    (hsup : ∀ l ∈ c', l ∈ c ∨ l = (v, !b)) : CNF.isTautClause c' = false :=
  have hmem {l : Literal V} (hl : l ∈ c') (hneg : Std.Internal.Sat.Literal.negate l ∈ c') : l ∈ c :=
    (hsup l hl).resolve_right fun h =>
      hvb (by simpa [h, Std.Internal.Sat.Literal.negate] using hneg)
  PCNF.isTautClause_eq_false_iff.2 fun l hl hneg =>
    PCNF.isTautClause_eq_false_iff.1 hnt l (hmem hl hneg)
      (hmem hneg (by rcases l with ⟨_, _ | _⟩ <;> exact hl))

private theorem isProof_lift_head_restrict {q : Bool} {v : V} {vs : List V}
    {rest : List (Bool × List V)} {mat : CNF V} {b : Bool} {ls_b : List (Clause V)}
    (hnd : (PCNF.prefVarsList ((q, v :: vs) :: rest)).Nodup)
    (h : (PCNF.mk ((q, vs) :: rest) (mat.restrict v b)).IsProof false ls_b) :
    ∃ ls' : List (Clause V), (PCNF.mk ((q, v :: vs) :: rest) mat).IsProof false ls' ∧
      ∀ c ∈ ls_b, ∃ c' ∈ ls', (∀ l ∈ c, l ∈ c') ∧ (∀ l ∈ c', l ∈ c ∨ l = (v, !b)) := by
  let Φ : PCNF V := ⟨(q, v :: vs) :: rest, mat⟩
  let Φ_b : PCNF V := ⟨(q, vs) :: rest, mat.restrict v b⟩
  have hnot_v {ls_cur : List (Clause V)} (hp : Φ_b.IsProof false ls_cur)
      {c : Clause V} (hc : c ∈ ls_cur) {l : Literal V} (hl : l ∈ c) : l.1 ≠ v :=
    Finset.ne_of_mem_erase
      (CNF.vars_restrict_subset (List.mem_toFinset.2 (hp.fst_mem_vars hc hl)))
  have hcons {d d' : Clause V} {ls_cur ls' : List (Clause V)}
      (hlift : ∀ c ∈ ls_cur, ∃ c' ∈ ls', (∀ l ∈ c, l ∈ c') ∧ (∀ l ∈ c', l ∈ c ∨ l = (v, !b)))
      (hsub : ∀ l ∈ d, l ∈ d') (hsup : ∀ l ∈ d', l ∈ d ∨ l = (v, !b)) :
      ∀ c ∈ d :: ls_cur, ∃ c' ∈ d' :: ls', (∀ l ∈ c, l ∈ c') ∧ (∀ l ∈ c', l ∈ c ∨ l = (v, !b)) :=
    fun c hc => (List.mem_cons.1 hc).elim (· ▸ ⟨d', List.mem_cons_self, hsub, hsup⟩)
      fun hc' =>
        let ⟨e, he, h1, h2⟩ := hlift c hc'
        ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
  induction h with
  | nil => exact ⟨[], .nil, by simp⟩
  | axiom_ _ hc hnt ih =>
    obtain ⟨ls', hpf', hlift⟩ := ih
    obtain ⟨d, hd_mem, hvb, rfl⟩ := CNF.mem_restrict.1 hc
    have hsup : ∀ l ∈ d, l ∈ d.filter (· ≠ (v, !b)) ∨ l = (v, !b) := fun l hl =>
      if heq : l = (v, !b) then Or.inr heq else Or.inl (List.mem_filter.2 ⟨hl, decide_eq_true heq⟩)
    exact ⟨d :: ls', .axiom_ hpf' hd_mem (isTautClause_eq_false_of_subset_insert hnt hvb hsup),
      hcons hlift (fun _ hl => (List.mem_filter.1 hl).1) hsup⟩
  | @resolvent _ c₁ c₂ w h_prev h₁ h₂ hw hv₁ hv₂ hnt_res ih =>
    obtain ⟨ls', hpf', hlift⟩ := ih
    obtain ⟨c₁', hc₁', h1_sub, h1_sup⟩ := hlift _ h₁
    obtain ⟨c₂', hc₂', h2_sub, h2_sup⟩ := hlift _ h₂
    have hq_w := (quantOf?_cons_peel (q := q) (vs := vs) (rest := rest)
      (hnot_v h_prev h₁ hv₁)).symm
    have hvb_not {c c' : Clause V} (hc : c ∈ _) (hsup : ∀ l ∈ c', l ∈ c ∨ l = (v, !b)) :
        (v, b) ∉ c' := fun hm =>
      (hsup _ hm).elim (fun hcm => hnot_v h_prev hc hcm rfl) (by cases b <;> simp)
    have hres_sup := Clause.resolvent_subset_resolvent_or_eq (v := w) h1_sup h2_sup
    have hvb_res : (v, b) ∉ c₁'.resolvent c₂' w := fun hm =>
      (Clause.mem_resolvent.1 hm).elim (fun ⟨h, _⟩ => hvb_not h₁ h1_sup h)
        (fun ⟨h, _⟩ => hvb_not h₂ h2_sup h)
    exact ⟨c₁'.resolvent c₂' w :: ls', .resolvent w hpf' hc₁' hc₂'
      (Or.inl (by simpa [PCNF.isEx, Φ, hq_w] using hw.resolve_right (by simp)))
      (h1_sub _ hv₁) (h2_sub _ hv₂)
      (isTautClause_eq_false_of_subset_insert hnt_res hvb_res hres_sup),
      hcons hlift (Clause.resolvent_subset_resolvent h1_sub h2_sub) hres_sup⟩
  | univRed u h_prev hc hu hred ih =>
    obtain ⟨ls', hpf', hlift⟩ := ih
    obtain ⟨c', hc', hsub, hsup⟩ := hlift _ hc
    obtain ⟨ku, hqu_b⟩ := exists_quantOf?_of_isAll hu
    have hu_not_v : u ≠ v := fun heq => (List.nodup_cons.1 hnd).1
      (heq ▸ PCNF.mem_prefVarsList_iff_quantOf?.2
        (by simpa [Φ_b] using congrArg Option.isSome hqu_b))
    have hq_u := (quantOf?_cons_peel (q := q) (vs := vs) (rest := rest) hu_not_v).symm
    have hred' : ∀ l ∈ c', Φ.isEx l.1 = true → Φ.level l.1 < Φ.level u := fun l hl hex_l => by
      rcases hsup l hl with hlc | rfl
      · have hq_l := (quantOf?_cons_peel (q := q) (vs := vs) (rest := rest)
          (hnot_v h_prev hc hlc)).symm
        simpa [PCNF.level, Φ, hq_l, hq_u] using
          hred l hlc (by simpa [PCNF.isEx, Φ, hq_l] using hex_l)
      · cases hq_val : q
        · simp [Φ, hq_val, PCNF.isEx, PCNF.quantOf?] at hex_l
        · have hu_not_vs : u ∉ vs := fun huvs => by
            simp [hq_val, PCNF.isAll, PCNF.quantOf?, huvs] at hu
          simp only [PCNF.quantOf?, hu_not_vs, ↓reduceIte, Option.map_eq_some_iff] at hqu_b
          rcases hqu_b with ⟨⟨_, k_rest⟩, hq_rest, _⟩
          simp [PCNF.level, Φ, hq_val, PCNF.quantOf?, hu_not_v, hu_not_vs, hq_rest]
    exact ⟨c'.filter (fun l => decide (l.1 ≠ u)) :: ls',
      .univRed u hpf' hc' (by simpa [PCNF.isAll, Φ, hq_u] using hu) hred',
      hcons hlift
        (fun l hl => List.mem_filter.2 ⟨hsub l (List.mem_filter.1 hl).1, (List.mem_filter.1 hl).2⟩)
        fun l hl => (hsup l (List.mem_filter.1 hl).1).imp_left
          fun hlc => List.mem_filter.2 ⟨hlc, (List.mem_filter.1 hl).2⟩⟩

private theorem wellFormed_restrict_head {q : Bool} {v : V} {vs : List V}
    {rest : List (Bool × List V)} {mat : CNF V}
    (hwf : (PCNF.mk ((q, v :: vs) :: rest) mat).WellFormed) (b : Bool) :
    (PCNF.mk ((q, vs) :: rest) (mat.restrict v b)).WellFormed := by
  refine ⟨(List.nodup_cons.1 hwf.1).2, fun w hw => ?_⟩
  have hwe := CNF.vars_restrict_subset (φ := mat) (v := v) (b := b) (List.mem_toFinset.2 hw)
  have hw_mem := hwf.2 w (List.mem_toFinset.1 (Finset.mem_of_mem_erase hwe))
  simp only [PCNF.prefVars, PCNF.prefVarsList_cons, List.mem_cons, List.mem_append] at hw_mem ⊢
  exact hw_mem.imp (fun h => h.resolve_left (Finset.ne_of_mem_erase hwe)) id

private theorem eval_toQBF_restrict_head_eq_false {q : Bool} {v : V} {vs : List V}
    {rest : List (Bool × List V)} {mat : CNF V} {b : Bool}
    (hwf : (PCNF.mk ((q, v :: vs) :: rest) mat).WellFormed)
    (hb : (PCNF.prefixQBF ((q, vs) :: rest) (QBF.ofCNF mat)).eval
      (Function.update (fun _ => false) v b) = false) :
    (PCNF.mk ((q, vs) :: rest) (mat.restrict v b)).toQBF.eval (fun _ => false) = false := by
  rw [QBF.eval_eq_of_closed (wellFormed_restrict_head hwf b).closed_toQBF _
    (Function.update (fun _ => false) v b)]
  exact (eval_prefixQBF_eq_of_body (b := b) (List.nodup_cons.1 hwf.1).1 (by simp)
    fun τ hτv => by rw [QBF.eval_ofCNF, QBF.eval_ofCNF, CNF.eval_restrict_of_eq hτv]).trans hb

private theorem completeness_qRes_head {q : Bool} {v : V} {vs' : List V}
    {rest : List (Bool × List V)} {mat : CNF V}
    (hfalse : (PCNF.mk ((q, v :: vs') :: rest) mat).toQBF.eval (fun _ => false) = false)
    (hlift : ∀ b : Bool,
      (PCNF.prefixQBF ((q, vs') :: rest) (QBF.ofCNF mat)).eval
        (Function.update (fun _ => false) v b) = false →
      ∃ ls', (PCNF.mk ((q, v :: vs') :: rest) mat).IsProof false ls' ∧
        ∃ c' ∈ ls', ∀ l ∈ c', l = (v, !b)) :
    ∃ ls : List (Clause V), (PCNF.mk ((q, v :: vs') :: rest) mat).IsProof false ls ∧ [] ∈ ls := by
  cases q
  · obtain ⟨b, hb⟩ : ∃ b : Bool, (PCNF.prefixQBF ((false, vs') :: rest) (QBF.ofCNF mat)).eval
        (Function.update (fun _ => false) v b) = false := by
      by_contra hnot
      push Not at hnot
      exact Bool.noConfusion (hfalse.symm.trans ((QBF.eval_all_eq_true_iff (fun _ => false) v _).2
        fun b => Bool.eq_true_of_not_eq_false (hnot b)))
    obtain ⟨ls', hpf', c', hc', honly⟩ := hlift b hb
    have hfilt : c'.filter (fun l => decide (l.1 ≠ v)) = [] :=
      List.filter_eq_nil_iff.2 fun l hl => by simp [honly l hl]
    exact ⟨[] :: ls', hfilt ▸ .univRed v hpf' hc' (by simp [PCNF.isAll, PCNF.quantOf?])
      (fun l hl hex_l => by simp [honly l hl, PCNF.isEx, PCNF.quantOf?] at hex_l),
      List.mem_cons_self⟩
  · have hall_b (b : Bool) : (PCNF.prefixQBF ((true, vs') :: rest) (QBF.ofCNF mat)).eval
        (Function.update (fun _ => false) v b) = false :=
      Bool.eq_false_iff.2 fun ht => Bool.noConfusion
        (hfalse.symm.trans ((QBF.eval_ex_eq_true_iff (fun _ => false) v _).2 ⟨b, ht⟩))
    obtain ⟨ls0, hpf0, c0, hc0, honly0⟩ := hlift false (hall_b false)
    obtain ⟨ls1, hpf1, c1, hc1, honly1⟩ := hlift true (hall_b true)
    match c0, hc0, honly0, c1, hc1, honly1 with
    | [], hc0, _, _, _, _ => exact ⟨ls0, hpf0, hc0⟩
    | _, _, _, [], hc1, _ => exact ⟨ls1, hpf1, hc1⟩
    | l0 :: t0, hc0, honly0, l1 :: t1, hc1, honly1 =>
      have hres_nil : Clause.resolvent (l0 :: t0) (l1 :: t1) v = [] := by
        rw [Clause.resolvent, List.append_eq_nil_iff, List.filter_eq_nil_iff,
          List.filter_eq_nil_iff]
        exact ⟨fun l hl => by simp [honly0 l hl], fun l hl => by simp [honly1 l hl]⟩
      exact ⟨[] :: (ls0 ++ ls1), hres_nil ▸ .resolvent v (hpf0.append hpf1)
        (List.mem_append_left _ hc0) (List.mem_append_right _ hc1)
        (Or.inl (by simp [PCNF.isEx, PCNF.quantOf?]))
        (honly0 l0 List.mem_cons_self ▸ List.mem_cons_self)
        (honly1 l1 List.mem_cons_self ▸ List.mem_cons_self)
        (by simp [hres_nil, CNF.isTautClause]), List.mem_cons_self⟩

/-- **Refutation completeness of Q-Resolution** ([KleineBuningKarpinskiFlogel1995]):
every false well-formed `PCNF` admits a `Q-Resolution` (`allowUniv = false`) refutation. -/
theorem PCNF.completeness_qRes {Φ : PCNF V} (hwf : Φ.WellFormed)
    (hfalse : Φ.toQBF.eval (fun _ => false) = false) :
    ∃ ls : List (Clause V), Φ.IsProof false ls ∧ [] ∈ ls := by
  suffices ∀ m : ℕ, ∀ Ψ : PCNF V, Ψ.pref.length + Ψ.prefVars.length = m → Ψ.WellFormed →
      Ψ.toQBF.eval (fun _ => false) = false → ∃ ls : List (Clause V), Ψ.IsProof false ls ∧ [] ∈ ls
    from this _ Φ rfl hwf hfalse
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rintro ⟨pref, mat⟩ hm hwfΨ hfalseΨ
    cases pref with
    | nil =>
      have hnil_mem : [] ∈ mat := by_contra fun hnot => by
        have hall : mat.eval (fun _ => false) = true :=
          (CNF.eval_eq_true_iff _ _).2 fun c hcm => by
            cases hc : c with
            | nil => exact absurd (hc ▸ hcm) hnot
            | cons l _ =>
              have hmem := hwfΨ.2 l.1 (List.mem_map.2
                ⟨l, List.mem_flatten.2 ⟨c, hcm, hc ▸ List.mem_cons_self⟩, rfl⟩)
              simp [PCNF.prefVars] at hmem
        simp [PCNF.toQBF, QBF.eval_ofCNF, hall] at hfalseΨ
      exact ⟨[[]], .axiom_ .nil hnil_mem (by simp [CNF.isTautClause]), List.mem_cons_self⟩
    | cons hd rest =>
      rcases hd with ⟨q, vs⟩
      cases vs with
      | nil =>
        have hfalse' : (PCNF.mk rest mat).toQBF.eval (fun _ => false) = false := by
          unfold PCNF.toQBF at hfalseΨ ⊢
          cases q <;> simpa [QBF.exs, QBF.alls] using hfalseΨ
        obtain ⟨ls, hpf', hnil'⟩ := ih _ (by
            simp only [PCNF.prefVars, PCNF.prefVarsList_cons, List.length_cons,
              List.nil_append] at hm ⊢
            omega)
          ⟨rest, mat⟩ rfl (by simpa [PCNF.WellFormed, PCNF.prefVars] using hwfΨ) hfalse'
        exact ⟨ls, isProof_lift_cons_nil hpf', hnil'⟩
      | cons v vs' =>
        refine completeness_qRes_head hfalseΨ fun b hb => ?_
        obtain ⟨ls_b, hpf_b, hnil_b⟩ := ih _ (by
            simp only [PCNF.prefVars, PCNF.prefVarsList_cons, List.length_cons,
              List.cons_append] at hm ⊢
            omega) _ rfl
          (wellFormed_restrict_head hwfΨ b) (eval_toQBF_restrict_head_eq_false hwfΨ hb)
        obtain ⟨ls', hpf', hlift⟩ := isProof_lift_head_restrict hwfΨ.1 hpf_b
        obtain ⟨c', hc', _, hsup⟩ := hlift [] hnil_b
        exact ⟨ls', hpf', c', hc', fun l hl => (hsup l hl).resolve_left (by simp)⟩

/-- A well-formed `PCNF` evaluates to `false` if and only if it is refutable in `Q-Resolution`
(and equivalently in `QU-Resolution`). -/
theorem PCNF.refutable_iff_eval_false {Φ : PCNF V} (hwf : Φ.WellFormed) :
    (∃ ls : List (Clause V), Φ.IsProof false ls ∧ [] ∈ ls) ↔
      Φ.toQBF.eval (fun _ => false) = false :=
  ⟨fun ⟨_, hpf, hnil⟩ => hpf.soundness hwf.1 hnil, PCNF.completeness_qRes hwf⟩

end Cslib.Logic.PL.QBF
