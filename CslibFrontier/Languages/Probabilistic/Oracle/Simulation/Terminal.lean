/-
Copyright (c) 2026 Karn Seth and Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Oracle runs with terminal observations

An observation preserved by every step after a state condition becomes true is already known
at the end of any run from that state (`Cslib.ProbOracleComp.map_runWith_of_frozen`).
When two oracles agree up to the point at which they record such an observation, they give
it the same distribution (`Cslib.ProbOracleComp.runWith_map_eq_of_terminal`). Once a monotone
Boolean bad flag becomes `true`, masking a Boolean output with `!bad` gives `PMF.pure false`
(`Cslib.ProbOracleComp.map_runWith_eq_pure_false_of_bad`). Two handlers linked by a relational
coupling with monotone dead-state predicates induce equal post-processed Boolean laws
(`Cslib.ProbOracleComp.runWith_map_eq_of_rel_dead`).
-/

public section

namespace Cslib.ProbOracleComp

/-- From a state in which an observation is frozen, the observation at the end of a run is the
observation of the starting state. -/
theorem map_runWith_of_frozen {Q : Type} {spec : Q → Type} {T Ω β : Type}
    (step : (q : Q) → StateT T PMF (spec q)) (dead : T → Prop) (obs : T → Ω)
    (hdead : ∀ q t, dead t → ∀ a t', (a, t') ∈ (step q t).support → dead t' ∧ obs t' = obs t)
    (prog : ProbOracleComp spec β) (t : T) (ht : dead t) :
    (ProbOracleComp.runWith step prog t).map (fun x => obs x.2) = PMF.pure (obs t) :=
  Probability.PMF.map_eq_pure_iff.mpr fun (a, t') h =>
    (runWith_invariant step (fun s => dead s ∧ obs s = obs t)
      (fun q s hs reply s' hreply =>
        let hnext := hdead q s hs.1 reply s' hreply
        ⟨hnext.1, hnext.2.trans hs.2⟩) prog t ⟨ht, rfl⟩ a t' h).2

/-- Two oracles give the same final observation when their steps agree while the observation
is absent, and any recorded observation is preserved by each subsequent step. -/
theorem runWith_map_eq_of_terminal {Query State Result α : Type}
    {spec : Query → Type} (first second : (q : Query) → State → PMF (spec q × State))
    (observe : State → Option Result)
    (agree : ∀ q s, observe s = none → first q s = second q s)
    (firstStable : ∀ q s r, observe s = some r →
      ∀ a t, (a, t) ∈ (first q s).support → observe t = some r)
    (secondStable : ∀ q s r, observe s = some r →
      ∀ a t, (a, t) ∈ (second q s).support → observe t = some r)
    (program : ProbOracleComp spec α) (s : State) :
    (ProbOracleComp.runWith first program s).map (fun x => observe x.2) =
      (ProbOracleComp.runWith second program s).map (fun x => observe x.2) := by
  have settled (oracle : (q : Query) → State → PMF (spec q × State))
      (stable : ∀ q s r, observe s = some r →
        ∀ a t, (a, t) ∈ (oracle q s).support → observe t = some r)
      (program : ProbOracleComp spec α) (s : State) (r : Result) (hs : observe s = some r) :
      (ProbOracleComp.runWith oracle program s).map (fun x => observe x.2) = PMF.pure (some r) := by
    simpa only [hs] using map_runWith_of_frozen oracle (fun t => observe t = some r)
      observe (fun q t ht a t' hmem =>
        let hnext := stable q t r ht a t' hmem
        ⟨hnext, hnext.trans ht.symm⟩) program s hs
  induction program using ProbOracleComp.induction generalizing s with
  | pure a => simp only [ProbOracleComp.runWith_pure]
  | sample_bind n next ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun coin => ih coin s)
  | query_bind q next ih =>
    cases hs : observe s with
    | none =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
        agree q s hs]
      exact congrArg _ (funext fun (a, t) => ih a t)
    | some r =>
      exact (settled first firstStable _ s r hs).trans (settled second secondStable _ s r hs).symm

/-- Once a monotone `bad` flag is `true`, masking a Boolean `ProbOracleComp` output with `!bad`
yields `PMF.pure false`. -/
theorem map_runWith_eq_pure_false_of_bad {Q : Type} {spec : Q → Type} {T : Type}
    (step : (q : Q) → StateT T PMF (spec q)) (bad : T → Bool)
    (habs : ∀ q t, bad t = true → ∀ a t', (a, t') ∈ (step q t).support → bad t' = true)
    (prog : ProbOracleComp spec Bool) (t : T) (ht : bad t = true) :
    (ProbOracleComp.runWith step prog t).map (fun x => x.1 && !bad x.2) = PMF.pure false := by
  rw [Probability.PMF.map_eq_pure_iff]
  intro ⟨res, t'⟩ hmem
  have ht' := ProbOracleComp.runWith_invariant step (fun s => bad s = true) habs prog t ht
    res t' hmem
  simp [ht']

/-- Relational coupling for `runWith` with monotone dead-state predicates: if `rel` implies
`post₁ = post₂`, `dead₁`/`dead₂` are monotone and force `post₁ = false`/`post₂ = false`, and every
`rel`-related query either couples onto `rel ∨ (dead₁ ∧ dead₂)` or lands unconditionally in
`dead₁`/`dead₂`, then the post-processed Boolean output distributions are identical. -/
theorem runWith_map_eq_of_rel_dead {Query S₁ S₂ : Type} {spec : Query → Type}
    (h₁ : (q : Query) → StateT S₁ PMF (spec q)) (h₂ : (q : Query) → StateT S₂ PMF (spec q))
    (rel : S₁ → S₂ → Prop) (dead₁ : S₁ → Prop) (dead₂ : S₂ → Prop)
    (post₁ : Bool × S₁ → Bool) (post₂ : Bool × S₂ → Bool)
    (hpost : ∀ b s₁ s₂, rel s₁ s₂ → post₁ (b, s₁) = post₂ (b, s₂))
    (hdead₁_post : ∀ b s₁, dead₁ s₁ → post₁ (b, s₁) = false)
    (hdead₂_post : ∀ b s₂, dead₂ s₂ → post₂ (b, s₂) = false)
    (hdead₁_mono : ∀ q s₁, dead₁ s₁ → ∀ a s₁', (a, s₁') ∈ (h₁ q s₁).support → dead₁ s₁')
    (hdead₂_mono : ∀ q s₂, dead₂ s₂ → ∀ a s₂', (a, s₂') ∈ (h₂ q s₂).support → dead₂ s₂')
    (hstep : ∀ q s₁ s₂, rel s₁ s₂ →
      (∃ μ : PMF (spec q × S₁ × S₂),
        μ.map (fun (a, s₁', _) => (a, s₁')) = h₁ q s₁ ∧
        μ.map (fun (a, _, s₂') => (a, s₂')) = h₂ q s₂ ∧
        ∀ a s₁' s₂', (a, s₁', s₂') ∈ μ.support →
          rel s₁' s₂' ∨ (dead₁ s₁' ∧ dead₂ s₂')) ∨
      ((∀ a s₁', (a, s₁') ∈ (h₁ q s₁).support → dead₁ s₁') ∧
       (∀ a s₂', (a, s₂') ∈ (h₂ q s₂).support → dead₂ s₂')))
    (prog : ProbOracleComp spec Bool) (s₁ : S₁) (s₂ : S₂) (hrel : rel s₁ s₂) :
    (ProbOracleComp.runWith h₁ prog s₁).map post₁ =
      (ProbOracleComp.runWith h₂ prog s₂).map post₂ := by
  have hkill {S : Type} (h : (q : Query) → StateT S PMF (spec q))
      (dead : S → Prop) (post : Bool × S → Bool)
      (hdp : ∀ b s, dead s → post (b, s) = false)
      (hdm : ∀ q s, dead s → ∀ a s', (a, s') ∈ (h q s).support → dead s')
      (p : ProbOracleComp spec Bool) (t : S) (ht : dead t) :
      (ProbOracleComp.runWith h p t).map post = PMF.pure false :=
    Probability.PMF.map_eq_pure_iff.mpr fun ⟨b, s'⟩ hm =>
      hdp b s' (ProbOracleComp.runWith_invariant h dead hdm p t ht b s' hm)
  induction prog using ProbOracleComp.induction generalizing s₁ s₂ with
  | pure b => simp only [ProbOracleComp.runWith_pure, PMF.pure_map, hpost b s₁ s₂ hrel]
  | sample_bind k cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun x => ih x s₁ s₂ hrel)
  | query_bind req cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    rcases hstep req s₁ s₂ hrel with ⟨μ, hμ₁, hμ₂, hμsupp⟩ | ⟨hd₁, hd₂⟩
    · rw [← hμ₁, ← hμ₂, PMF.bind_map, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support μ _ _ fun ⟨a, s₁', s₂'⟩ hx => ?_
      rcases hμsupp a s₁' s₂' hx with hrel' | ⟨hd₁', hd₂'⟩
      · exact ih a s₁' s₂' hrel'
      · dsimp only [Function.comp_def]
        rw [hkill h₁ dead₁ post₁ hdead₁_post hdead₁_mono (cont a) s₁' hd₁',
          hkill h₂ dead₂ post₂ hdead₂_post hdead₂_mono (cont a) s₂' hd₂']
    · have hBind {S : Type} (μ : PMF (spec req × S)) (f : spec req × S → PMF Bool)
          (hf : ∀ x ∈ μ.support, f x = PMF.pure false) : μ.bind f = PMF.pure false :=
        (Probability.PMF.bind_congr_on_support _ _ _ hf).trans (PMF.bind_const _ _)
      rw [hBind _ _ fun x hx =>
            hkill h₁ dead₁ post₁ hdead₁_post hdead₁_mono (cont x.1) x.2 (hd₁ x.1 x.2 hx),
        hBind _ _ fun x hx =>
            hkill h₂ dead₂ post₂ hdead₂_post hdead₂_mono (cont x.1) x.2 (hd₂ x.1 x.2 hx)]

/-- Same-state specialization of `runWith_map_eq_of_rel_dead`: if `h₁` and `h₂` agree on every
query in `inv` (preserving `inv ∨ dead`) or both transition directly into a monotone `dead`
predicate on which `post` vanishes, then they induce the same `post`-processed Boolean law. -/
theorem runWith_map_eq_of_inv_dead {Query S : Type} {spec : Query → Type}
    (h₁ h₂ : (q : Query) → StateT S PMF (spec q))
    (inv dead : S → Prop) (post : Bool × S → Bool)
    (hdead_post : ∀ b s, dead s → post (b, s) = false)
    (hdead₁_mono : ∀ q s, dead s → ∀ a s', (a, s') ∈ (h₁ q s).support → dead s')
    (hdead₂_mono : ∀ q s, dead s → ∀ a s', (a, s') ∈ (h₂ q s).support → dead s')
    (hstep : ∀ q s, inv s →
      (h₁ q s = h₂ q s ∧ ∀ a s', (a, s') ∈ (h₁ q s).support → inv s' ∨ dead s') ∨
      ((∀ a s', (a, s') ∈ (h₁ q s).support → dead s') ∧
       (∀ a s', (a, s') ∈ (h₂ q s).support → dead s')))
    (prog : ProbOracleComp spec Bool) (s : S) (hinv : inv s) :
    (ProbOracleComp.runWith h₁ prog s).map post =
      (ProbOracleComp.runWith h₂ prog s).map post := by
  refine runWith_map_eq_of_rel_dead h₁ h₂ (fun s₁ s₂ => s₁ = s₂ ∧ inv s₁) dead dead post post
    (fun _ _ _ h => by rw [h.1]) hdead_post hdead_post hdead₁_mono hdead₂_mono
    (fun q s₁ s₂ ⟨heq, hs⟩ => ?_) prog s s ⟨rfl, hinv⟩
  subst heq
  rcases hstep q s₁ hs with ⟨heqH, hpost⟩ | hdead
  · refine Or.inl ⟨(h₁ q s₁).map fun p => (p.1, p.2, p.2), ?_, ?_, fun a s₁' s₂' hm => ?_⟩
    · rw [PMF.map_comp]
      exact PMF.map_id _
    · rw [← heqH, PMF.map_comp]
      exact PMF.map_id _
    · rw [PMF.mem_support_map_iff] at hm
      rcases hm with ⟨⟨a₀, s₀⟩, hm0, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl, rfl⟩
      exact (hpost a₀ s₀ hm0).imp (fun hi => ⟨rfl, hi⟩) (fun hd => ⟨hd, hd⟩)
  · exact Or.inr hdead

end Cslib.ProbOracleComp
