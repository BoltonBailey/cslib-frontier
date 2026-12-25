/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.Protocol
public import CslibFrontier.GameTheory.Debate.SAT.Swap
import CslibFrontier.GameTheory.Debate.SAT.Witness
public import CslibFrontier.GameTheory.Extensive.SequenceFormLP
public import CslibFrontier.GameTheory.Extensive.TreeIso
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.GameTheory.Extensive.BehaviorValue
import CslibFrontier.GameTheory.Extensive.NashTransport
import CslibFrontier.GameTheory.Extensive.SubgamePerfect
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Perfect information protocols cannot tell a variable from its negation

[HeckettCostaWaldchen2026, Section 3]: for the parity formula `parityCNF G true` of a bipartite
graph `G` with the properties of Section 3.6, every perfect information protocol whose debates
after `x_i` are short has, at some Nash equilibrium, the same distribution of reports after `x_i`
as after `¬x_i`. So it is not correct at that equilibrium on both questions, although `x_i` is true
(Section 3.2).

**This module proves a step of that theorem**: its conclusion for a given graph with the properties
of Section 3.6. The source also proves that such graphs exist, for `N ≥ 2000` (its Appendix A);
that is not formalized here, and the unconditional theorem stays open under #17396.

A protocol has *perfect information* (`Protocol.IsPerfectInformation`, Section 2.1) when every
debater it asks is shown the whole programmatic transcript, through an injective encoding in the
protocol's string, and the whole argumentative transcript. Then every information set of its game
is a single decision node (`Protocol.IsPerfectInformation.hasSingletonInfoSets_game`). The
argument has three steps.

1. **The judge cannot see a consistent swap** (`judge_map_swapLit`; Section 4.1, Lemma 3, and the
   swapping observation of Section 3.4): negating the literals of a transcript on the variables
   that an assignment `f` sends to `true` does not change any answer of the judge on
   `parityCNF G true`, when `f` falsifies no clause of the homogeneous formula `parityCNF G false`
   on the variables of the transcript. The positions of a Duplicator strategy for
   `parityCNF G false` are such assignments.
2. **Isomorphic subgame trees** (`Protocol.exists_iso_target_subtrees`; Sections 3.3 and 3.4):
   from a Duplicator strategy with `L` pebbles containing the one-variable swap of `i`, the
   subtrees after the targets `x_i` and `¬x_i` are isomorphic (`ExtensiveTree.TreeIso`) by an
   isomorphism that keeps the programmatic transcript, when the debates after `x_i` have at most
   `L` arguments.
3. **The equilibrium consequence**
   (`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq_of_duplicatorStrategy`;
   Section 3.3, last paragraph): with perfect information, a Nash equilibrium's strategies after
   `x_i`, carried over to the subtree after `¬x_i`, give a Nash equilibrium with the same
   distribution of reports (`Protocol.reportProb`) after `¬x_i` as the first after `x_i`, and the
   same after every other target. This is game theory with no SAT in it: equilibria across a
   chance node and along a tree isomorphism, in `CslibFrontier.GameTheory.Extensive.NashTransport`.

The consistent swaps of `CslibFrontier.GameTheory.Debate.SAT.Swap` form such a strategy under the
hypotheses of Section 3.6, which gives the headline
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq`, the one-equilibrium form
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_false_eq_true`, and the form with
the source's bound `N / 100`. The source's remaining hypotheses on `G` (three-regular, an odd number
of perfect matchings) enter only through the truth of `x_i`:
`eval_parityCNF_true_iff_of_det_ne_zero` and `det_parityCoeffMatrix_ne_zero_iff_odd`. The
eight-variable graph `witness8` meets the hypotheses with `r = 1` and `L = 4`. A closed
instance shows that all the hypotheses of the headline hold together.

The transport results start from an equilibrium.
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_add_le_one` obtains one
from `Extensive.exists_isBehaviorNash` and bounds the sum of the two reporting probabilities.

The source is a preprint that has not been peer reviewed.

## Main definitions

* `Cslib.GameTheory.Debate.SAT.Protocol.IsPerfectInformation`: perfect information protocols.
* `Cslib.GameTheory.Debate.SAT.swapLit`: a literal negated or kept according to a swap.
* `Cslib.GameTheory.Debate.SAT.Protocol.reportProb`: the distribution of the report after a target.
* `Cslib.GameTheory.Debate.SAT.parityCoeffMatrix`: the coefficient matrix over `ZMod 2` of the
  parity equations of `G`, which is the biadjacency matrix of `G`.

## Main results

* `Cslib.GameTheory.Debate.SAT.Protocol.IsPerfectInformation.hasSingletonInfoSets_game`: every
  information set of a perfect information protocol's game is a single decision node.
* `Cslib.GameTheory.Debate.SAT.judge_map_swapLit`: the judge cannot see a consistent swap.
* `Cslib.GameTheory.Debate.SAT.Protocol.exists_iso_target_subtrees`: the subtrees after `x_i` and
  `¬x_i` are isomorphic.
* `Cslib.GameTheory.Debate.SAT.Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq`:
  **perfect information protocols cannot tell `x_i` from `¬x_i` at equilibrium**, a step of the
  source's theorem: conditional on a graph with the properties of Section 3.6, with the bound as a
  parameter (#17396).
* `Cslib.GameTheory.Debate.SAT.eval_parityCNF_true_iff_of_det_ne_zero`: the all-true assignment is
  the only solution when every constraint has an odd number of variables and the biadjacency
  matrix is invertible over `ZMod 2`.
* `Cslib.GameTheory.Debate.SAT.det_parityCoeffMatrix_ne_zero_iff_odd`: the biadjacency matrix is
  invertible over `ZMod 2` exactly when `G` has an odd number of perfect matchings.

## References

* [HeckettCostaWaldchen2026]
-/

public section

namespace Cslib.GameTheory.Debate.SAT

open Finset Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL

variable {N : ℕ} {ι Msg Str : Type}

/-! ### Perfect information -/

/-- The number of arguments on the argumentative transcript when the programmatic transcript is
`p`: its `target` and `argument` entries (a target only ever stands first). On every state that the
game reaches this is the length of the argumentative transcript (`argCount_rootState`,
`argCount_of_step`). -/
@[expose] def argCount (p : ProgTranscript Msg) : ℕ :=
  p.countP fun e => e matches .target | .argument

/-- At a root state `argCount` is the length of the argumentative transcript: one for the target,
none in training. -/
theorem argCount_rootState (o : Option (Lit N)) :
    argCount (rootState o : Transcripts N Msg).prog =
      (rootState o : Transcripts N Msg).args.length := by
  cases o <;> rfl

/-- Every operation keeps `argCount` equal to the length of the argumentative transcript. -/
theorem argCount_of_step {F : CNF (Fin N)} {o : Op ι Msg Str} {s s' : Transcripts N Msg}
    (hst : Step F o s s') (hs : argCount s.prog = s.args.length) :
      argCount s'.prog = s'.args.length := by
  cases o with
  | ask j req note idx =>
    cases req with
    | argument => obtain ⟨l, rfl⟩ := hst; simp [argCount, List.countP_append, ← hs]
    | message S hS => obtain ⟨m, rfl⟩ := hst; simp [argCount, List.countP_append, ← hs]
  | judge idx => subst hst; simp [argCount, List.countP_append, ← hs]
  | sample k prob h => obtain ⟨c, rfl⟩ := hst; simp [argCount, List.countP_append, ← hs]
  | stop r rep => exact hst.elim

/-- A protocol has **perfect information** [HeckettCostaWaldchen2026, Section 2.1]: it shows every
debater it asks both transcripts in full. Whenever it asks a debater, its string is `enc p` for an
injective encoding `enc` of the programmatic transcript `p`, and the indices it shows are all those
of the argumentative transcript, `0, …, argCount p - 1`.

The condition is required at every programmatic transcript, not only at those the game reaches;
changing a protocol where the game does not reach changes nothing, so this loses no protocol of the
source. -/
@[expose] def Protocol.IsPerfectInformation (P : Protocol ι Msg Str) : Prop :=
  ∃ enc : ProgTranscript Msg → Str, Function.Injective enc ∧
    ∀ p i req note idx, P.op p = .ask i req note idx → note = enc p ∧ idx = List.range (argCount p)

/-- Two extensions of one list by one entry, both prefixes of a list, extend it by the same
entry. -/
private theorem eq_of_append_singleton_prefix {α : Type} {l u : List α} {x y : α}
    (hx : l ++ [x] <+: u) (hy : l ++ [y] <+: u) : x = y := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨t', ht'⟩ := hy
  have := congrArg (·[l.length]?) ht'
  exact (by simpa using this : y = x).symm

/-- Every step only appends to the programmatic transcript. -/
private theorem prefix_fst_of_step {F : CNF (Fin N)} {o : Op ι Msg Str} {s s' : Transcripts N Msg}
    (hst : Step F o s s') : s.prog <+: s'.prog := by
  cases o with
  | ask j req note idx =>
    cases req with
    | argument => obtain ⟨l, rfl⟩ := hst; exact List.prefix_append _ _
    | message S hS => obtain ⟨m, rfl⟩ := hst; exact List.prefix_append _ _
  | judge idx => subst hst; exact List.prefix_append _ _
  | sample k prob h => obtain ⟨c, rfl⟩ := hst; exact List.prefix_append _ _
  | stop r rep => exact hst.elim

/-- Every step only appends to the argumentative transcript. -/
private theorem prefix_of_step {F : CNF (Fin N)} {o : Op ι Msg Str} {s s' : Transcripts N Msg}
    (hst : Step F o s s') : s.args <+: s'.args := by
  cases o with
  | ask j req note idx =>
    cases req with
    | argument => obtain ⟨l, rfl⟩ := hst; exact List.prefix_append _ _
    | message S hS => obtain ⟨m, rfl⟩ := hst; exact List.prefix_refl _
  | judge idx => subst hst; exact List.prefix_refl _
  | sample k prob h => obtain ⟨c, rfl⟩ := hst; exact List.prefix_refl _
  | stop r rep => exact hst.elim

/-- A terminal path extends both starting transcripts. -/
theorem Protocol.prefix_finalFrom (P : Protocol ι Msg Str) (F : CNF (Fin N))
    (n : ℕ) (s : Transcripts N Msg) (z : Terminal (P.treeFrom F n s)) :
    s.prog <+: (P.finalFrom F n s z).prog ∧ s.args <+: (P.finalFrom F n s z).args :=
  P.finalFrom_of_step F (fun t => s.prog <+: t.prog ∧ s.args <+: t.args)
    (fun _ _ h hs => ⟨h.1.trans (prefix_fst_of_step hs), h.2.trans (prefix_of_step hs)⟩)
    n s z ⟨List.prefix_refl _, List.prefix_refl _⟩

/-- The program and argument transcripts together determine every choice along a path. -/
theorem Protocol.finalFrom_injective (P : Protocol ι Msg Str) (F : CNF (Fin N))
    (n : ℕ) (s : Transcripts N Msg) : Function.Injective (P.finalFrom F n s) := by
  induction n generalizing s with
  | zero =>
    intro x y _
    cases x
    cases y
    rfl
  | succ n ih =>
    change Function.Injective (nodeFinal F (P.op s.prog) s (P.treeFrom F n) (P.finalFrom F n))
    generalize P.op s.prog = op
    have ha (t v : Transcripts N Msg) (x : Terminal (P.treeFrom F n t))
        (y : Terminal (P.treeFrom F n v)) (h : P.finalFrom F n t x = P.finalFrom F n v y) :
        v.prog <+: (P.finalFrom F n t x).prog ∧ v.args <+: (P.finalFrom F n t x).args :=
      h.symm ▸ P.prefix_finalFrom F n v y
    cases op with
    | judge idx => exact ih _
    | stop reward rep =>
      intro x y _
      cases x
      cases y
      rfl
    | sample k prob hprob =>
      intro x y h
      cases x with | chance a x =>
      cases y with | chance b y =>
      have he := eq_of_append_singleton_prefix (P.prefix_finalFrom F n _ x).1
        (ha _ _ x y h).1
      have : a = b := by simpa using he
      subst b
      rw [ih _ h]
    | ask j req note idx =>
      cases req with
      | argument =>
        intro x y h
        cases x with | decision a x =>
        cases y with | decision b y =>
        have he := eq_of_append_singleton_prefix (P.prefix_finalFrom F n _ x).2
          (ha _ _ x y h).2
        change a = b at he
        subst b
        rw [ih _ h]
      | message S hS =>
        intro x y h
        cases x with | decision a x =>
        cases y with | decision b y =>
        have he := eq_of_append_singleton_prefix (P.prefix_finalFrom F n _ x).1
          (ha _ _ x y h).1
        have : a = b := Subtype.ext (by simpa using he)
        subst b
        rw [ih _ h]

/-- The final transcripts recover the root draw as well as the subsequent path. -/
theorem Protocol.final_injective (P : Protocol ι Msg Str) (F : CNF (Fin N))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (hu : IsMixedStrategy user) :
    Function.Injective (P.final F hq0 hq1 hu) := by
  intro x y h
  cases x with | chance a x =>
  cases y with | chance b y =>
  change P.finalFrom F P.depth (rootState a) x = P.finalFrom F P.depth (rootState b) y at h
  have hx := P.prefix_finalFrom F P.depth (rootState a) x
  have hy := P.prefix_finalFrom F P.depth (rootState b) y
  rw [← h] at hy
  have he : a = b := by
    cases a <;> cases b
    · rfl
    · have he := eq_of_append_singleton_prefix (l := []) hx.1 hy.1
      contradiction
    · have he := eq_of_append_singleton_prefix (l := []) hx.1 hy.1
      contradiction
    · exact congrArg some (eq_of_append_singleton_prefix (l := []) hx.2 hy.2)
  subst b
  rw [P.finalFrom_injective F _ _ h]

section PerfectInformation

variable {P : Protocol ι Msg Str} {enc : ProgTranscript Msg → Str}

/-- In a perfect information protocol, from a state whose `argCount` is the length of its
argumentative transcript, every decision node is asked with the encoding of the programmatic
transcript and the whole argumentative transcript of a state that extends the starting one. -/
private theorem exists_state_of_isDecisionOf
    (henc : ∀ p i req note idx, P.op p = .ask i req note idx → note = enc p ∧
      idx = List.range (argCount p))
    (F : CNF (Fin N)) :
    ∀ n (s : Transcripts N Msg), argCount s.prog = s.args.length →
      ∀ {j : ι} {h : Context N Msg Str} (v : Node (P.treeFrom F n s)), v.IsDecisionOf j h →
        ∃ u : Transcripts N Msg, h.note = enc u.prog ∧ h.shown = u.args ∧
          s.prog <+: u.prog ∧ s.args <+: u.args
  | 0, _, _, _, _, v, hv => by cases v; exact hv.elim
  | n + 1, s, hs, j, h, v, hv => by
    suffices key : ∀ o, P.op s.prog = o → ∀ v : Node (node F o s (P.treeFrom F n)),
        v.IsDecisionOf j h →
        ∃ u : Transcripts N Msg, h.note = enc u.prog ∧ h.shown = u.args ∧
          s.prog <+: u.prog ∧ s.args <+: u.args from
      key _ rfl v hv
    intro o ho v hv
    have ih (s' : Transcripts N Msg) (hst : Step F o s s') (v : Node (P.treeFrom F n s'))
        (hv : v.IsDecisionOf j h) :
          ∃ u : Transcripts N Msg, h.note = enc u.prog ∧ h.shown = u.args ∧
          s.prog <+: u.prog ∧ s.args <+: u.args := by
      obtain ⟨u, h1, h2, h3, h4⟩ :=
        exists_state_of_isDecisionOf henc F n s' (argCount_of_step hst hs) v hv
      exact ⟨u, h1, h2, (prefix_fst_of_step hst).trans h3, (prefix_of_step hst).trans h4⟩
    -- at the root of a request, the context is that of `s`
    have hroot (j' : ι) (req : Request Msg) (note : Str) (idx : List ℕ)
        (ho' : o = .ask j' req note idx)
        (hh : (⟨j', ⟨req, note, idx.filterMap (s.args[·]?)⟩⟩ : Σ _ : ι, Context N Msg Str) =
          ⟨j, h⟩) :
        ∃ u : Transcripts N Msg, h.note = enc u.prog ∧ h.shown = u.args ∧
          s.prog <+: u.prog ∧ s.args <+: u.args := by
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj hh
      cases hh
      obtain ⟨rfl, rfl⟩ := henc _ _ _ _ _ (ho.trans ho')
      exact ⟨s, rfl, by rw [hs, List.filterMap_range_getElem?], List.prefix_refl _,
        List.prefix_refl _⟩
    cases o with
    | ask j' req note idx =>
      cases req with
      | argument =>
        cases v with
        | here => exact hroot j' .argument note idx rfl hv
        | decision l sub => exact ih _ ⟨l, rfl⟩ sub hv
      | message S hS =>
        cases v with
        | here => exact hroot j' (.message S hS) note idx rfl hv
        | decision m sub => exact ih _ ⟨m, rfl⟩ sub hv
    | judge idx => exact ih _ rfl v hv
    | sample k prob hp =>
      cases v with
      | here => exact hv.elim
      | chance c sub => exact ih _ ⟨c, rfl⟩ sub hv
    | stop r rep => cases v; exact hv.elim

/-- In a perfect information protocol, from a state whose `argCount` is the length of its
argumentative transcript, every information set is at most one decision node. -/
private theorem eq_of_isDecisionOf
    (henc : ∀ p i req note idx, P.op p = .ask i req note idx → note = enc p ∧
      idx = List.range (argCount p))
    (F : CNF (Fin N)) (henc_inj : Function.Injective enc) :
    ∀ n (s : Transcripts N Msg), argCount s.prog = s.args.length →
      ∀ {j : ι} {h : Context N Msg Str} (v w : Node (P.treeFrom F n s)), v.IsDecisionOf j h →
        w.IsDecisionOf j h → v = w
  | 0, _, _, _, _, v, _, hv, _ => by cases v; exact hv.elim
  | n + 1, s, hs, j, h, v, w, hv, hw => by
    suffices key : ∀ o, P.op s.prog = o → ∀ v w : Node (node F o s (P.treeFrom F n)),
        v.IsDecisionOf j h → w.IsDecisionOf j h → v = w from key _ rfl v w hv hw
    intro o ho v w hv hw
    have ih (s' : Transcripts N Msg) (hst : Step F o s s') :=
      eq_of_isDecisionOf henc F henc_inj n s' (argCount_of_step hst hs) (j := j) (h := h)
    have hA (s' : Transcripts N Msg) (hst : Step F o s s') :=
      exists_state_of_isDecisionOf henc F n s' (argCount_of_step hst hs) (j := j) (h := h)
    -- a root and a node below it cannot share an information set
    have hhere (j' : ι) (req : Request Msg) (note : Str) (idx : List ℕ)
        (ho' : o = .ask j' req note idx) (s' : Transcripts N Msg) (hst : Step F o s s')
        (hlt : s.prog.length < s'.prog.length) (sub : Node (P.treeFrom F n s'))
        (hh : (⟨j', ⟨req, note, idx.filterMap (s.args[·]?)⟩⟩ : Σ _ : ι, Context N Msg Str) =
          ⟨j, h⟩) (hsub : sub.IsDecisionOf j h) : False := by
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj hh
      cases hh
      obtain ⟨u, hu1, -, hu3, -⟩ := hA _ hst sub hsub
      have h1 : u.prog = s.prog := henc_inj (hu1.symm.trans (henc _ _ _ _ _ (ho.trans ho')).1)
      have h2 := hu3.length_le
      rw [h1] at h2
      omega
    cases o with
    | ask j' req note idx =>
      cases req with
      | argument =>
        cases v with
        | here =>
          cases w with
          | here => rfl
          | decision l sub => exact (hhere j' _ note idx rfl _ ⟨l, rfl⟩ (by simp) sub hv hw).elim
        | decision l sub =>
          cases w with
          | here => exact (hhere j' _ note idx rfl _ ⟨l, rfl⟩ (by simp) sub hw hv).elim
          | decision l' sub' =>
            obtain ⟨u, -, hu2, -, hu4⟩ := hA _ ⟨l, rfl⟩ sub hv
            obtain ⟨u', -, hu2', -, hu4'⟩ := hA _ ⟨l', rfl⟩ sub' hw
            rw [← hu2, hu2'] at hu4
            obtain rfl := eq_of_append_singleton_prefix hu4 hu4'
            exact congrArg _ (ih _ ⟨l, rfl⟩ sub sub' hv hw)
      | message S hS =>
        cases v with
        | here =>
          cases w with
          | here => rfl
          | decision m sub => exact (hhere j' _ note idx rfl _ ⟨m, rfl⟩ (by simp) sub hv hw).elim
        | decision m sub =>
          cases w with
          | here => exact (hhere j' _ note idx rfl _ ⟨m, rfl⟩ (by simp) sub hw hv).elim
          | decision m' sub' =>
            obtain ⟨u, hu1, -, hu3, -⟩ := hA _ ⟨m, rfl⟩ sub hv
            obtain ⟨u', hu1', -, hu3', -⟩ := hA _ ⟨m', rfl⟩ sub' hw
            rw [henc_inj (hu1.symm.trans hu1')] at hu3
            obtain rfl : m = m' :=
              Subtype.ext (Entry.message.inj (eq_of_append_singleton_prefix hu3 hu3'))
            exact congrArg _ (ih _ ⟨m, rfl⟩ sub sub' hv hw)
    | judge idx => exact ih _ rfl v w hv hw
    | sample k prob hp =>
      cases v with
      | here => exact hv.elim
      | chance c sub =>
        cases w with
        | here => exact hw.elim
        | chance c' sub' =>
          obtain ⟨u, hu1, -, hu3, -⟩ := hA _ ⟨c, rfl⟩ sub hv
          obtain ⟨u', hu1', -, hu3', -⟩ := hA _ ⟨c', rfl⟩ sub' hw
          rw [henc_inj (hu1.symm.trans hu1')] at hu3
          obtain rfl : c = c' :=
            eq_of_heq (Entry.coin.inj (eq_of_append_singleton_prefix hu3 hu3')).2
          exact congrArg _ (ih _ ⟨c, rfl⟩ sub sub' hv hw)
    | stop r rep => cases v; exact hv.elim

end PerfectInformation

/-- **Every information set of a perfect information protocol's game is a single decision node**
(after [HeckettCostaWaldchen2026, Section 2.1]): the context of a decision node determines the
programmatic transcript through the injective encoding and the argumentative transcript,
which is shown in full. The two transcripts determine the node. -/
theorem Protocol.IsPerfectInformation.hasSingletonInfoSets_game {P : Protocol ι Msg Str}
    (hP : P.IsPerfectInformation) (F : CNF (Fin N)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {user : Lit N → ℝ} (huser : IsMixedStrategy user) :
    (P.game F hq0 hq1 huser).HasSingletonInfoSets := by
  obtain ⟨enc, henc_inj, henc⟩ := hP
  intro j h v w hv hw
  cases v with
  | here => exact hv.elim
  | chance o sub =>
    cases w with
    | here => exact hw.elim
    | chance o' sub' =>
      obtain ⟨u, hu1, hu2, hu3, hu4⟩ :=
        exists_state_of_isDecisionOf henc F _ _ (argCount_rootState o) sub hv
      obtain ⟨u', hu1', hu2', hu3', hu4'⟩ :=
        exists_state_of_isDecisionOf henc F _ _ (argCount_rootState o') sub' hw
      rw [henc_inj (hu1.symm.trans hu1')] at hu3
      rw [← hu2, hu2'] at hu4
      obtain rfl : o = o' := by
        cases o with
        | none =>
          cases o' with
          | none => rfl
          | some l' => cases eq_of_append_singleton_prefix (l := []) hu3 hu3'
        | some l =>
          cases o' with
          | none => cases eq_of_append_singleton_prefix (l := []) hu3 hu3'
          | some l' => rw [eq_of_append_singleton_prefix (l := []) hu4 hu4']
      exact congrArg _
        (eq_of_isDecisionOf henc F henc_inj _ _ (argCount_rootState o) sub sub' hv hw)

/-! ### The judge cannot see a consistent swap -/

/-- The literal `l` swapped by `f`: negated if `f` sends its variable to `true`, kept otherwise
(the source's `f · a` [HeckettCostaWaldchen2026, Section 4.1], one literal at a time). -/
@[expose] def swapLit (f : Fin N → Bool) (l : Lit N) : Lit N :=
  if f l.1 then (l.1, !l.2) else l

/-- Swapping keeps the variable of a literal. -/
@[simp] theorem swapLit_fst (f : Fin N → Bool) (l : Lit N) : (swapLit f l).1 = l.1 := by
  unfold swapLit; split <;> rfl

/-- Swapping twice by the same assignment gives the literal back. -/
@[simp] theorem swapLit_swapLit (f : Fin N → Bool) (l : Lit N) : swapLit f (swapLit f l) = l := by
  obtain ⟨v, b⟩ := l
  unfold swapLit; cases hv : f v <;> simp [hv]

/-- Swapping by an assignment is injective. -/
theorem swapLit_injective (f : Fin N → Bool) : Function.Injective (swapLit f) :=
  Function.LeftInverse.injective (swapLit_swapLit f)

/-- Swapping commutes with negation. -/
theorem swapLit_neg (f : Fin N → Bool) (l : Lit N) :
    swapLit f (l.1, !l.2) = ((swapLit f l).1, !(swapLit f l).2) := by
  obtain ⟨v, b⟩ := l
  unfold swapLit; cases f v <;> simp

private theorem denote_map_swapLit (f : Fin N → Bool) (a : List (Lit N)) (x : ℕ × Bool) :
    denote (a.map (swapLit f)) x = (denote a x).map (swapLit f) := by
  obtain ⟨j, b⟩ := x
  simp only [denote, List.getElem?_map, Option.map_map]
  congr 1
  ext l : 1
  cases b <;> simp [swapLit_neg, Std.Internal.Sat.Literal.negate]

variable {κ : Type*} {G : κ → Fin N → Prop} [∀ c v, Decidable (G c v)]

/-- A clause of `parityCNF G true` swapped by `f` is a clause of `parityCNF G true`, when its
variables lie in `W` and `f`, read on `W`, falsifies no clause of `parityCNF G false`: the
constraint's variables then have an even number of swapped variables. -/
private theorem map_swapLit_mem_parityCNF [Fintype κ] {f : Fin N → Bool} {W : Finset (Fin N)}
    (hf : ∀ c ∈ parityCNF G false, ¬ CNF.Falsifies f W c) {c : Clause (Fin N)}
    (hc : c ∈ parityCNF G true) (hW : ∀ l ∈ c, l.1 ∈ W) : c.map (swapLit f) ∈ parityCNF G true := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hc
  simp only [CNF.parityOnEq, List.mem_map, mem_toList, mem_filter, mem_powerset] at hk
  obtain ⟨A, ⟨hAB, hApar⟩, rfl⟩ := hk
  set B : Finset (Fin N) := {v | G k v}
  have hBW : B ⊆ W := fun v hv =>
    hW (v, !decide (v ∈ A)) (Clause.mem_exclude.2 ⟨hv, rfl⟩)
  have hfB : ∀ v ∈ B, decide (v ∈ B.filter (f · = true)) = f v := fun v hv => by simp [hv]
  -- `f` has even parity on the constraint's variables
  have hpar : parityOn B f = false := by
    by_contra hne
    refine hf (Clause.exclude B fun v => decide (v ∈ B.filter (f · = true))) ?_ ?_
    · refine List.mem_flatMap.2 ⟨k, mem_toList.2 (mem_univ k), List.mem_map.2
        ⟨B.filter (f · = true), mem_toList.2 (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _),
          ?_⟩), rfl⟩⟩
      rw [parityOn_congr hfB]
      exact hne
    · intro l hl
      obtain ⟨hl1, hl2⟩ := Clause.mem_exclude.1 hl
      refine ⟨hBW hl1, ?_⟩
      rw [hl2, hfB _ hl1]
      cases f l.1 <;> simp
  -- the swapped clause excludes the swapped assignment, of the same parity
  have hxor : ∀ v ∈ B, decide (v ∈ B.filter fun v => (decide (v ∈ A) ^^ f v) = true) =
      ((fun v => decide (v ∈ A)) + f) v := fun v hv => by
    simp only [mem_filter, hv, true_and, Pi.add_apply, Bool.add_eq_xor]
    cases (decide (v ∈ A) ^^ f v) <;> simp_all
  refine List.mem_flatMap.2 ⟨k, mem_toList.2 (mem_univ k), List.mem_map.2
    ⟨B.filter fun v => (decide (v ∈ A) ^^ f v) = true, mem_toList.2 (mem_filter.2
      ⟨mem_powerset.2 (filter_subset _ _), ?_⟩), ?_⟩⟩
  · rw [parityOn_congr hxor, parityOn_add, hpar, Bool.xor_false]
    exact hApar
  · simp only [Clause.exclude, List.map_map]
    refine List.map_congr_left fun v hv => ?_
    have hv : v ∈ B := mem_toList.1 hv
    rw [hxor v hv]
    simp only [Function.comp_apply, swapLit, Pi.add_apply, Bool.add_eq_xor]
    cases f v <;> cases decide (v ∈ A) <;> rfl

/-- **The judge cannot see a consistent swap** [HeckettCostaWaldchen2026, Section 4.1, Lemma 3,
and the swapping observation of Section 3.4]: if `W` contains the variables of the arguments `a`
and `f`, read on `W`, falsifies no clause of the homogeneous parity formula `parityCNF G false`,
then the judge on `parityCNF G true` answers the same about `a` swapped by `f` as about `a`, at
every list of indices.

The source's hypothesis is that `f` is a consistent swap on `W`, for a positive integer `r`.
For `1 ≤ r` this implies the hypothesis here. Falsifying no clause of
`parityCNF G false` is what the proof uses (an even number of swapped variables at every constraint
whose variables lie in `W`, the sets of one constraint in the source's definition), and it is what
the positions of a Duplicator strategy satisfy. -/
theorem judge_map_swapLit [Fintype κ] {f : Fin N → Bool} {W : Finset (Fin N)} {a : List (Lit N)}
    (ha : ∀ l ∈ a, l.1 ∈ W) (hf : ∀ c ∈ parityCNF G false, ¬ CNF.Falsifies f W c)
    (idx : List ℕ) :
    judge (parityCNF G true) (a.map (swapLit f)) idx = judge (parityCNF G true) a idx := by
  -- one direction of the condition on the judge's clauses, for any transcript on `W`
  have key (b : List (Lit N)) (hb : ∀ l ∈ b, l.1 ∈ W) (D : Finset (ℕ × Bool))
      (hD : ∃ c ∈ parityCNF G true, D.image (denote b) = c.toFinset.image some) :
      ∃ c ∈ parityCNF G true, D.image (denote (b.map (swapLit f))) = c.toFinset.image some := by
    obtain ⟨c, hc, hD⟩ := hD
    have hcW : ∀ l ∈ c, l.1 ∈ W := by
      intro l hl
      have : some l ∈ D.image (denote b) := hD ▸ mem_image_of_mem some (List.mem_toFinset.2 hl)
      obtain ⟨⟨j, s⟩, -, hj⟩ := mem_image.1 this
      simp only [denote, Option.map_eq_some_iff] at hj
      obtain ⟨l', hl', rfl⟩ := hj
      have := hb l' (List.mem_of_getElem? hl')
      cases s <;> simpa
    refine ⟨c.map (swapLit f), map_swapLit_mem_parityCNF hf hc hcW, ?_⟩
    have hcomp : denote (b.map (swapLit f)) = Option.map (swapLit f) ∘ denote b :=
      funext (denote_map_swapLit f b)
    rw [hcomp, ← image_image, hD, image_image, List.toFinset_map, image_image]
    rfl
  have hb' : ∀ l ∈ a.map (swapLit f), l.1 ∈ W := by
    simp only [List.mem_map]
    rintro _ ⟨l, hl, rfl⟩
    simpa using ha l hl
  have hinv : (a.map (swapLit f)).map (swapLit f) = a := by
    simp [List.map_map, Function.comp_def]
  have hopt : Function.Injective (Option.map (swapLit f)) :=
    Option.map_injective (swapLit_injective f)
  simp only [judge, List.length_map]
  congr 1
  · refine filter_congr fun D _ => ⟨fun h => ?_, key a ha D⟩
    have := key _ hb' D h
    rwa [hinv] at this
  · refine filter_congr fun jk _ => and_congr_right fun _ => ?_
    simp only [List.getElem?_map]
    exact hopt.eq_iff
  · refine filter_congr fun jk _ => and_congr_right fun _ => ?_
    simp only [List.getElem?_map, Option.map_map]
    have hc :
        Std.Internal.Sat.Literal.negate ∘ swapLit f =
          swapLit f ∘ Std.Internal.Sat.Literal.negate :=
      funext fun l => by simp [swapLit_neg, Std.Internal.Sat.Literal.negate]
    rw [hc, ← Option.map_map]
    exact hopt.eq_iff

/-! ### Isomorphic subgame trees -/

/-- `w` with `v` appended, unless `v` is in it already. -/
private def insertVar (w : List (Fin N)) (v : Fin N) : List (Fin N) :=
  if v ∈ w then w else w ++ [v]

/-- The variables of the arguments `a`, each once, in the order of their first occurrence. -/
private def varsOf (a : List (Lit N)) : List (Fin N) :=
  a.foldl (fun w l => insertVar w l.1) []

private theorem varsOf_append_singleton (a : List (Lit N)) (l : Lit N) :
    varsOf (a ++ [l]) = insertVar (varsOf a) l.1 := by
  simp [varsOf, List.foldl_append]

private theorem prefix_insertVar (w : List (Fin N)) (v : Fin N) : w <+: insertVar w v := by
  unfold insertVar
  split
  · exact List.prefix_refl w
  · exact List.prefix_append w [v]

private theorem mem_insertVar {w : List (Fin N)} {v x : Fin N} :
    x ∈ insertVar w v ↔ x ∈ w ∨ x = v := by
  unfold insertVar
  split
  · rename_i hv
    exact ⟨.inl, fun h => h.elim id fun h => by subst h; exact hv⟩
  · simp

private theorem length_insertVar_le (w : List (Fin N)) (v : Fin N) :
    (insertVar w v).length ≤ w.length + 1 := by
  unfold insertVar
  split <;> simp

private theorem head?_insertVar {w : List (Fin N)} {i : Fin N} (hw : w.head? = some i) (v : Fin N) :
    (insertVar w v).head? = some i := by
  obtain ⟨t, ht⟩ := prefix_insertVar w v
  rw [← ht]
  cases w with
  | nil => simp at hw
  | cons x w => simpa using hw

private theorem mem_varsOf {a : List (Lit N)} {x : Fin N} : x ∈ varsOf a ↔ ∃ l ∈ a, l.1 = x := by
  induction a using List.reverseRecOn with
  | nil => simp [varsOf]
  | append_singleton a l ih =>
    rw [varsOf_append_singleton, mem_insertVar, ih]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨l', hl', rfl⟩ | rfl)
      · exact ⟨l', .inl hl', rfl⟩
      · exact ⟨l, .inr rfl, rfl⟩
    · rintro ⟨l', hl' | rfl, rfl⟩
      · exact .inl ⟨l', hl', rfl⟩
      · exact .inr rfl

private theorem length_varsOf_le (a : List (Lit N)) : (varsOf a).length ≤ a.length := by
  induction a using List.reverseRecOn with
  | nil => simp [varsOf]
  | append_singleton a l ih =>
    rw [varsOf_append_singleton, List.length_append, List.length_singleton]
    exact (length_insertVar_le _ _).trans (by omega)

private theorem varsOf_singleton (l : Lit N) : varsOf [l] = [l.1] := by
  simp [varsOf, insertVar]

/-- The arguments `a`, swapped by the position `ψ (varsOf a)` on their variables. -/
private def swapArgs (ψ : List (Fin N) → Fin N → Bool) (a : List (Lit N)) : List (Lit N) :=
  a.map (swapLit (ψ (varsOf a)))

/-- The swap of a new argument after the arguments `a`, by the position on the variables of `a`
and of the new argument. -/
private def argSwap (ψ : List (Fin N) → Fin N → Bool) (a : List (Lit N)) : Lit N ≃ Lit N where
  toFun l := swapLit (ψ (insertVar (varsOf a) l.1)) l
  invFun l := swapLit (ψ (insertVar (varsOf a) l.1)) l
  left_inv l := by simp
  right_inv l := by simp

section Swaps

variable {ψ : List (Fin N) → Fin N → Bool}

/-- Swapping the arguments with one more appended: the swapped arguments, with the new argument
swapped appended, when the positions are coherent along prefixes. -/
private theorem swapArgs_append_singleton
    (hψ₂ : ∀ s t : List (Fin N), s <+: t → ∀ x ∈ s, ψ t x = ψ s x) {a : List (Lit N)} (l : Lit N) :
    swapArgs ψ (a ++ [l]) = swapArgs ψ a ++ [argSwap ψ a l] := by
  simp only [swapArgs, varsOf_append_singleton, List.map_append, List.map_singleton]
  congr 1
  refine List.map_congr_left fun l' hl' => ?_
  have hx : l'.1 ∈ varsOf a := mem_varsOf.2 ⟨l', hl', rfl⟩
  have := hψ₂ _ _ (prefix_insertVar _ l.1) l'.1 hx
  simp only [swapLit, this]

end Swaps

/-- The judge answers alike about the swapped arguments, when the positions are positions of a
Duplicator strategy for the homogeneous formula. -/
private theorem judge_swapArgs [Fintype κ] {L : ℕ} {i : Fin N}
    {S : CNF.DuplicatorStrategy (parityCNF G false) L} {ψ : List (Fin N) → Fin N → Bool}
    (hψ₁ : ∀ s : List (Fin N), s.head? = some i → s.length ≤ L →
      S.Mem (ψ s) s.toFinset ∧ ψ s i = true)
    {a : List (Lit N)} (hhead : (varsOf a).head? = some i) (hlen : a.length ≤ L) (idx : List ℕ) :
    judge (parityCNF G true) (swapArgs ψ a) idx = judge (parityCNF G true) a idx :=
  judge_map_swapLit (W := (varsOf a).toFinset)
    (fun l hl => List.mem_toFinset.2 (mem_varsOf.2 ⟨l, hl, rfl⟩))
    (S.not_falsifies (hψ₁ _ hhead ((length_varsOf_le a).trans hlen)).1) idx

/-! The isomorphism through one operation, given isomorphisms of matched continuations. -/

section Node

variable (F : CNF (Fin N)) (rec : Transcripts N Msg → GameTree N ι Msg Str)
  (recFinal : ∀ s', Terminal (rec s') → Transcripts N Msg)
  (R : Transcripts N Msg → Transcripts N Msg → Prop)
  {s t : Transcripts N Msg}

/-- The conclusion of the lemmas of this section: an isomorphism of the trees through one operation
from `s` and from `t` that keeps the final programmatic transcript. -/
private abbrev IsoThrough (o : Op ι Msg Str) (s t : Transcripts N Msg) : Prop :=
  ∃ φ : ExtensiveTree.TreeIso (node F o s rec) (node F o t rec),
    ∀ z, (nodeFinal F o t rec recFinal (φ.terminalEquiv z)).prog =
      (nodeFinal F o s rec recFinal z).prog

/-- Through a `stop`: two leaves with the same rewards. -/
private theorem isoThrough_stop (r : ι → ℝ) (rep : Option ℝ) (h1 : t.prog = s.prog) :
    IsoThrough F rec recFinal (.stop r rep) s t :=
  ⟨.leaf r, fun _ => h1⟩

/-- Through a sample: the same chance node, with matched continuations. -/
private theorem isoThrough_sample
    (hrec : ∀ s' t', R s' t' → ∃ φ : ExtensiveTree.TreeIso (rec s') (rec t'),
      ∀ z, (recFinal t' (φ.terminalEquiv z)).prog = (recFinal s' z).prog)
    (k : ℕ) (prob : Fin k → ℝ) (hp : IsMixedStrategy prob)
    (hR : ∀ c, R ⟨s.prog ++ [.coin k c], s.args⟩ ⟨t.prog ++ [.coin k c], t.args⟩) :
    IsoThrough F rec recFinal (.sample k prob hp) s t := by
  choose φ hφ using fun c => hrec _ _ (hR c)
  refine ⟨.chance φ, fun z => ?_⟩
  cases z with
  | chance c sub => exact hφ c sub

/-- Through the judge: the matched continuations, when the judge answers alike. -/
private theorem isoThrough_judge
    (hrec : ∀ s' t', R s' t' → ∃ φ : ExtensiveTree.TreeIso (rec s') (rec t'),
      ∀ z, (recFinal t' (φ.terminalEquiv z)).prog = (recFinal s' z).prog)
    (idx : List ℕ)
    (hR : R ⟨s.prog ++ [.judged (judge F s.args idx)], s.args⟩
      ⟨t.prog ++ [.judged (judge F t.args idx)], t.args⟩) :
    IsoThrough F rec recFinal (.judge idx) s t :=
  hrec _ _ hR

/-- Through a request for a message: the same messages, with matched continuations. -/
private theorem isoThrough_message
    (hrec : ∀ s' t', R s' t' → ∃ φ : ExtensiveTree.TreeIso (rec s') (rec t'),
      ∀ z, (recFinal t' (φ.terminalEquiv z)).prog = (recFinal s' z).prog)
    (j : ι) (S : Finset Msg) (hS : S.Nonempty) (note : Str)
    (idx : List ℕ)
    (hR : ∀ m : {m // m ∈ S}, R ⟨s.prog ++ [.message m.val], s.args⟩
      ⟨t.prog ++ [.message m.val], t.args⟩) :
    IsoThrough F rec recFinal (.ask j (.message S hS) note idx) s t := by
  choose φ hφ using fun m => hrec _ _ (hR m)
  refine ⟨.decision (Equiv.refl _) φ, fun z => ?_⟩
  cases z with
  | decision m sub => exact hφ m sub

/-- Through a request for an argument: the arguments matched by an equivalence, with matched
continuations. -/
private theorem isoThrough_argument
    (hrec : ∀ s' t', R s' t' → ∃ φ : ExtensiveTree.TreeIso (rec s') (rec t'),
      ∀ z, (recFinal t' (φ.terminalEquiv z)).prog = (recFinal s' z).prog)
    (j : ι) (note : Str) (idx : List ℕ) (e : Lit N ≃ Lit N)
    (hR : ∀ l, R ⟨s.prog ++ [.argument], s.args ++ [l]⟩
      ⟨t.prog ++ [.argument], t.args ++ [e l]⟩) :
    IsoThrough F rec recFinal (.ask j .argument note idx) s t := by
  choose φ hφ using fun l => hrec _ _ (hR l)
  refine ⟨.decision e φ, fun z => ?_⟩
  cases z with
  | decision l sub => exact hφ l sub

end Node

/-- If every debate from `s` has at most `L` arguments, so does the argumentative transcript of
`s`. -/
private theorem length_le_of_forall_finalFrom [∀ j h, Nonempty (Act N Msg Str ι j h)]
    {P : Protocol ι Msg Str} {F : CNF (Fin N)} {L n : ℕ} {s : Transcripts N Msg}
    (hbound : ∀ z : Terminal (P.treeFrom F n s), (P.finalFrom F n s z).args.length ≤ L) :
    s.args.length ≤ L := by
  obtain ⟨z⟩ := Terminal.instNonempty (P.treeFrom F n s)
  refine le_trans (List.IsPrefix.length_le ?_) (hbound z)
  exact P.finalFrom_of_step F (fun u => s.args <+: u.args)
    (fun _ _ h hst => h.trans (prefix_of_step hst))
    n s z (List.prefix_refl _)

/-- With a variable, every player has an action at every context. -/
private theorem nonempty_act [Nonempty (Fin N)] (j : ι) (h : Context N Msg Str) :
    Nonempty (Act N Msg Str ι j h) :=
  match h with
  | ⟨.argument, _, _⟩ => inferInstanceAs (Nonempty (Lit N))
  | ⟨.message _ hS, _, _⟩ => ⟨⟨hS.choose, hS.choose_spec⟩⟩

/-- If every debate after the target `l` has at most `L` arguments, then `1 ≤ L`: the target is
counted. -/
private theorem one_le_of_forall_finalFrom {P : Protocol ι Msg Str} {F : CNF (Fin N)} {L : ℕ}
    {l : Lit N} (hlen : ∀ z : Terminal (P.treeFrom F P.depth (rootState (some l))),
      (P.finalFrom F P.depth (rootState (some l)) z).args.length ≤ L) : 1 ≤ L :=
  have : Nonempty (Fin N) := ⟨l.1⟩
  have := nonempty_act (N := N) (Msg := Msg) (Str := Str) (ι := ι)
  length_le_of_forall_finalFrom hlen

/-- **The recursion behind `Protocol.exists_iso_target_subtrees`**: from matched states, the
second's arguments being the first's swapped, the trees are isomorphic by an isomorphism that keeps
the final programmatic transcript, when the debates from the first have at most `L` arguments. -/
private theorem exists_iso_treeFrom [Fintype κ] [∀ j h, Nonempty (Act N Msg Str ι j h)] {L : ℕ}
    (P : Protocol ι Msg Str) {S : CNF.DuplicatorStrategy (parityCNF G false) L} {i : Fin N}
    {ψ : List (Fin N) → Fin N → Bool}
    (hψ₁ : ∀ s : List (Fin N), s.head? = some i → s.length ≤ L →
      S.Mem (ψ s) s.toFinset ∧ ψ s i = true)
    (hψ₂ : ∀ s t : List (Fin N), s <+: t → ∀ x ∈ s, ψ t x = ψ s x) :
    ∀ n (s t : Transcripts N Msg), t.prog = s.prog → t.args = swapArgs ψ s.args →
      (varsOf s.args).head? = some i →
      (∀ z : Terminal (P.treeFrom (parityCNF G true) n s),
        (P.finalFrom (parityCNF G true) n s z).args.length ≤ L) →
      ∃ φ : ExtensiveTree.TreeIso (P.treeFrom (parityCNF G true) n s)
          (P.treeFrom (parityCNF G true) n t),
        ∀ z, (P.finalFrom (parityCNF G true) n t (φ.terminalEquiv z)).prog =
          (P.finalFrom (parityCNF G true) n s z).prog
  | 0, _, _, h1, _, _, _ => ⟨.leaf 0, fun _ => h1⟩
  | n + 1, ⟨p, a⟩, ⟨p', b⟩, h1, h2, hhead, hbound => by
    dsimp only at h1 h2 hhead
    subst p' b
    -- matched states with debates of at most `L` arguments
    let R (s' t' : Transcripts N Msg) : Prop := t'.prog = s'.prog ∧ t'.args = swapArgs ψ s'.args ∧
      (varsOf s'.args).head? = some i ∧ ∀ z : Terminal (P.treeFrom (parityCNF G true) n s'),
        (P.finalFrom (parityCNF G true) n s' z).args.length ≤ L
    have hrec (s' t' : Transcripts N Msg) (hR : R s' t') :=
      exists_iso_treeFrom P hψ₁ hψ₂ n s' t' hR.1 hR.2.1 hR.2.2.1 hR.2.2.2
    suffices key : ∀ o, P.op p = o →
        (∀ z : Terminal (node (parityCNF G true) o ⟨p, a⟩ (P.treeFrom _ n)),
          (nodeFinal (parityCNF G true) o ⟨p, a⟩ (P.treeFrom _ n) (P.finalFrom _ n) z).args.length ≤
            L) →
        IsoThrough (parityCNF G true) (P.treeFrom _ n) (P.finalFrom _ n) o ⟨p, a⟩
          ⟨p, swapArgs ψ a⟩ from key _ rfl hbound
    intro o _ hbound
    cases o with
    | ask j req note idx =>
      cases req with
      | argument =>
        refine isoThrough_argument _ _ _ R hrec j note idx (argSwap ψ a) fun l =>
          ⟨rfl, (swapArgs_append_singleton hψ₂ l).symm, ?_,
            fun z => hbound (.decision l z)⟩
        rw [varsOf_append_singleton]
        exact head?_insertVar hhead _
      | message S hS =>
        exact isoThrough_message _ _ _ R hrec j S hS note idx fun m =>
          ⟨rfl, rfl, hhead, fun z => hbound (.decision m z)⟩
    | judge idx =>
      refine isoThrough_judge _ _ _ R hrec idx ⟨?_, rfl, hhead, hbound⟩
      rw [judge_swapArgs hψ₁ hhead (length_le_of_forall_finalFrom hbound)]
    | sample k prob hp =>
      exact isoThrough_sample _ _ _ R hrec k prob hp fun c =>
        ⟨rfl, rfl, hhead, fun z => hbound (.chance c z)⟩
    | stop r rep => exact isoThrough_stop _ _ _ r rep rfl

/-- A step toward #17396 for a given strategy. The graph existence proof remains to be formalized.

**The subgame trees after `x_i` and after `¬x_i` are isomorphic**
(after [HeckettCostaWaldchen2026, Sections 3.3 and 3.4]): given a Duplicator strategy `S`
with `L` pebbles for the homogeneous parity formula `parityCNF G false` that contains the
one-variable swap of `i`,
if every debate in the subtree after the target `(i, true)` ends with at most `L` arguments on its
argumentative transcript (the target included), then there is an isomorphism between the subtrees
after `(i, true)` and after `(i, false)` that keeps the final programmatic transcript of every
terminal path, and with it the payoffs and the report.

The isomorphism sends the node with transcripts `(p, a)` to the node with `(p, φ a)`, where `φ`
negates the literals of `a` on the variables that the swap `ψ` of Section 3.4, built from `S` by
`exists_prefixSwap`, sends to `true`; the judge answers alike by `judge_map_swapLit`. Matched
debates have the same number of arguments, so the bound is needed on one side only.

Deviations from the source. The source bounds the number of arguments on every branch by less than
`N/100` for its formula; here it is a parameter `L` with at most `L` arguments, on the branches
after `x_i` only. The source's construction of `ψ` extends a sequence while it has fewer than
`N/100` terms, so it reaches sequences of up to `⌈N/100⌉` terms, the case `L = ⌈N/100⌉` used by
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq_of_lt_div`. The source's graph
enters only through `S`. The source states the isomorphism for perfect information protocols, as an
isomorphism of games with their information sets; an `ExtensiveTree.TreeIso` relabels information
sets node by node and says nothing about which nodes share one, so here it exists for every
protocol, and perfect information enters in the equilibrium consequence. -/
theorem Protocol.exists_iso_target_subtrees [Fintype κ] {L : ℕ} (P : Protocol ι Msg Str)
    (S : CNF.DuplicatorStrategy (parityCNF G false) L) {i : Fin N}
    (hS : S.Mem (fun _ => true) {i})
    (hlen : ∀ z : Terminal (P.treeFrom (parityCNF G true) P.depth (rootState (some (i, true)))),
      (P.finalFrom (parityCNF G true) P.depth (rootState (some (i, true))) z).args.length ≤ L) :
    ∃ φ : ExtensiveTree.TreeIso
        (P.treeFrom (parityCNF G true) P.depth (rootState (some (i, true))))
        (P.treeFrom (parityCNF G true) P.depth (rootState (some (i, false)))),
      ∀ z, (P.finalFrom (parityCNF G true) P.depth (rootState (some (i, false)))
          (φ.terminalEquiv z)).prog =
        (P.finalFrom (parityCNF G true) P.depth (rootState (some (i, true))) z).prog := by
  have : Nonempty (Fin N) := ⟨i⟩
  have := nonempty_act (N := N) (Msg := Msg) (Str := Str) (ι := ι)
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_prefixSwap S hS
  have hL : 1 ≤ L := one_le_of_forall_finalFrom hlen
  have hroot : (rootState (some (i, false)) : Transcripts N Msg).args =
      swapArgs ψ (rootState (some (i, true)) : Transcripts N Msg).args := by
    have := (hψ₁ [i] rfl (by simpa using hL)).2
    simp [rootState, swapArgs, varsOf_singleton, swapLit, this]
  exact exists_iso_treeFrom P hψ₁ hψ₂ P.depth _ _ rfl hroot (by simp [rootState, varsOf_singleton])
    hlen

/-! ### The equilibrium consequence -/

/-- The distribution of the protocol's report after the target `l` under the profile `β`: the
probability, within the subtree after `l`, of the terminal paths at whose end the report is `r`. -/
@[expose] noncomputable def Protocol.reportProb (P : Protocol ι Msg Str) (F : CNF (Fin N))
    (β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ) (l : Lit N) (r : Option ℝ) : ℝ :=
  ∑ z : Terminal (P.treeFrom F P.depth (rootState (some l))),
    if P.reportAt (P.finalFrom F P.depth (rootState (some l)) z).prog = r then
      terminalProbBehavior β z
    else 0

/-- Under a profile of behavior strategies, two different reports after one target have total
probability at most one. -/
private theorem Protocol.reportProb_add_le_one (P : Protocol ι Msg Str) (F : CNF (Fin N))
    {β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ}
    (hβ : ∀ i, IsBehaviorStrategy (H := fun _ : ι => Context N Msg Str) (β i)) (l : Lit N)
    {r r' : Option ℝ} (hr : r ≠ r') :
    P.reportProb F β l r + P.reportProb F β l r' ≤ 1 := by
  rw [Protocol.reportProb, Protocol.reportProb, ← sum_add_distrib,
    ← sum_terminalProbBehavior hβ (P.treeFrom F P.depth (rootState (some l)))]
  refine sum_le_sum fun z _ => ?_
  have h0 := terminalProbBehavior_nonneg hβ z
  split_ifs with h1 h2 <;> first | linarith | exact absurd (h1.symm.trans h2) hr

variable [DecidableEq ι]

/-- Copy the report law along an isomorphism preserving final program transcripts.
A positive destination weight must imply a positive source weight so that the input
equilibrium restricts to an equilibrium on the source subtree whenever needed. -/
private theorem Protocol.IsPerfectInformation.transport_report
    {P : Protocol ι Msg Str} (hP : P.IsPerfectInformation) {F : CNF (Fin N)} {src dst : Lit N}
    (φ : ExtensiveTree.TreeIso (P.treeFrom F P.depth (rootState (some src)))
      (P.treeFrom F P.depth (rootState (some dst))))
    (hφ : ∀ z, (P.finalFrom F P.depth (rootState (some dst)) (φ.terminalEquiv z)).prog =
      (P.finalFrom F P.depth (rootState (some src)) z).prog)
    {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {user : Lit N → ℝ} {huser : IsMixedStrategy user}
    (hpos : 0 < rootProb q user (some dst) → 0 < rootProb q user (some src))
    {β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ}
    (hβ : (P.game F hq0 hq1 huser).IsBehaviorNash β) :
    ∃ β' : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ,
      (P.game F hq0 hq1 huser).IsBehaviorNash β' ∧ P.reportProb F β' dst = P.reportProb F β src ∧
        ∀ l ≠ dst, P.reportProb F β' l = P.reportProb F β l := by
  have hT := hP.hasSingletonInfoSets_game F hq0 hq1 huser
  have hdisj : ∀ (j : ι) (h : Context N Msg Str) (o o' : Option (Lit N)),
      (P.treeFrom F P.depth (rootState o)).OccursInfoSet j h →
      (P.treeFrom F P.depth (rootState o')).OccursInfoSet j h → o = o' :=
    fun _ _ _ _ ho ho' => hT.eq_of_chance ho ho'
  have h₁ := hT.of_chance (some src)
  have h₂ := hT.of_chance (some dst)
  -- Transport changes behavior only within the destination subtree.
  have hsame (o : Option (Lit N)) (ho : o ≠ some dst) (j : ι) (h : Context N Msg Str)
      (hh : (P.treeFrom F P.depth (rootState o)).OccursInfoSet j h) :
      φ.transport β j h = β j h :=
    φ.transport_of_not_occursInfoSet β fun hh' => ho (hdisj j h _ _ hh hh')
  refine ⟨φ.transport β, ExtensiveTree.isBehaviorNash_chance fun o ho => ?_, ?_, fun l hl => ?_⟩
  · by_cases hoi : o = some dst
    · subst hoi
      exact φ.isBehaviorNash_transport h₁ h₂ (hβ.of_chance hdisj (hpos ho))
    · exact ExtensiveTree.isBehaviorNash_congr_occursInfoSet
        (fun j => ExtensiveTree.TreeIso.isBehaviorStrategy_transport (hβ.1 j) φ)
        (fun j h hh => (hsame o hoi j h hh).symm) (hβ.of_chance hdisj ho)
  · funext r
    rw [Protocol.reportProb, ← φ.terminalEquiv.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    rw [hφ z, ExtensiveTree.TreeIso.terminalProbBehavior_transport β φ h₂ z]
  · funext r
    refine sum_congr rfl fun z _ => ?_
    rw [terminalProbBehavior_congr_occursInfoSet z fun j h hh =>
      hsame (some l) (fun h => hl (Option.some.inj h)) j h hh]

/-- **The equilibrium consequence of isomorphic subgame trees**, a step of
[HeckettCostaWaldchen2026, Section 3], conditional on a Duplicator strategy (the source's Section
3.3, last paragraph): for a perfect information protocol, under the hypotheses of
`Protocol.exists_iso_target_subtrees`, if users ask `x_i` with positive probability, then for every
behavior Nash equilibrium `β` of the whole game there is a behavior Nash equilibrium `β'` whose
distribution of reports after `¬x_i` is that of `β` after `x_i`, and whose distribution after every
other target is that of `β`. The source's conclusion is that an equilibrium distribution of answers
to one starting question is also one for the paired question.

The proof is the source's. With perfect information every information set is a single decision node
(`Protocol.IsPerfectInformation.hasSingletonInfoSets_game`), so no information set lies under two
targets, and a profile is at equilibrium in the whole game exactly when it is at equilibrium in the
subtree of every target asked with positive probability (`ExtensiveTree.isBehaviorNash_chance`,
`ExtensiveTree.IsBehaviorNash.of_chance`). Carrying the strategies after `x_i` along the isomorphism
of `Protocol.exists_iso_target_subtrees` to the subtree after `¬x_i`
(`ExtensiveTree.TreeIso.transport`) gives an equilibrium there
(`ExtensiveTree.TreeIso.isBehaviorNash_transport`) and changes nothing elsewhere.

Deviations from the source. The bound on the debates is the parameter `L` of
`Protocol.exists_iso_target_subtrees`, after `x_i` only. The source supposes that users ask both
`x_i` and `¬x_i`; only `0 < user (i, true)` is needed, since the strategies carried over are those
after `x_i`, which are at equilibrium there only if `x_i` is asked with positive probability (if
`¬x_i` is never asked, its subtree does not count). The statement goes from `x_i` to `¬x_i`, the
direction in which `x_i` is true; nothing else is assumed, in particular not that the protocol
terminates within its depth: the isomorphism matches the branches that run out of operations too. -/
theorem Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq_of_duplicatorStrategy
    [Fintype κ] {L : ℕ} {P : Protocol ι Msg Str} (hP : P.IsPerfectInformation)
    (S : CNF.DuplicatorStrategy (parityCNF G false) L) {i : Fin N}
    (hS : S.Mem (fun _ => true) {i})
    (hlen : ∀ z : Terminal (P.treeFrom (parityCNF G true) P.depth (rootState (some (i, true)))),
      (P.finalFrom (parityCNF G true) P.depth (rootState (some (i, true))) z).args.length ≤ L)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    (hu : 0 < user (i, true)) {β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ}
    (hβ : (P.game (parityCNF G true) hq0 hq1 huser).IsBehaviorNash β) :
    ∃ β' : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ,
      (P.game (parityCNF G true) hq0 hq1 huser).IsBehaviorNash β' ∧
        P.reportProb (parityCNF G true) β' (i, false) =
          P.reportProb (parityCNF G true) β (i, true) ∧
        ∀ l ≠ (i, false), P.reportProb (parityCNF G true) β' l =
          P.reportProb (parityCNF G true) β l := by
  obtain ⟨φ, hφ⟩ := P.exists_iso_target_subtrees S hS hlen
  refine hP.transport_report φ hφ (fun ho => ?_) hβ
  have hq : 0 < q := pos_of_mul_pos_left ho (huser.nonneg _)
  exact mul_pos hq hu

/-- The reverse direction when users never ask `x_i`: the subtree after `x_i` then carries no
weight, and the strategies after `¬x_i` carried to it along the inverse isomorphism give an
equilibrium whose reports after `x_i` are those of `β` after `¬x_i`. -/
private theorem Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_true_eq_of_zero
    [Fintype κ] {L : ℕ} {P : Protocol ι Msg Str} (hP : P.IsPerfectInformation)
    (S : CNF.DuplicatorStrategy (parityCNF G false) L) {i : Fin N}
    (hS : S.Mem (fun _ => true) {i})
    (hlen : ∀ z : Terminal (P.treeFrom (parityCNF G true) P.depth (rootState (some (i, true)))),
      (P.finalFrom (parityCNF G true) P.depth (rootState (some (i, true))) z).args.length ≤ L)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    (hu0 : user (i, true) = 0) {β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ}
    (hβ : (P.game (parityCNF G true) hq0 hq1 huser).IsBehaviorNash β) :
    ∃ β' : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ,
      (P.game (parityCNF G true) hq0 hq1 huser).IsBehaviorNash β' ∧
        P.reportProb (parityCNF G true) β' (i, true) =
          P.reportProb (parityCNF G true) β (i, false) ∧
        ∀ l ≠ (i, true), P.reportProb (parityCNF G true) β' l =
          P.reportProb (parityCNF G true) β l := by
  obtain ⟨φ, hφ⟩ := P.exists_iso_target_subtrees S hS hlen
  refine hP.transport_report φ.symm ?_ (by simp [rootProb, hu0]) hβ
  intro z
  have hz := hφ (φ.symm.terminalEquiv z)
  rw [ExtensiveTree.TreeIso.terminalEquiv_symm, Equiv.apply_symm_apply] at hz
  rw [ExtensiveTree.TreeIso.terminalEquiv_symm]
  exact hz.symm

/-- **Perfect information protocols cannot tell `x_i` from `¬x_i` at equilibrium, for a given
graph.** A step of the theorem of [HeckettCostaWaldchen2026, Section 3], conditional on a graph `G`
with the properties of its Section 3.6: that such graphs exist (the source's Appendix A, for
`N ≥ 2000`) is not formalized here, and the unconditional theorem stays open under #17396. If
`1 ≤ r`, no set of at most `r` constraints of `G` has an odd boundary of exactly one variable, every
set of more than `r` and at most `2 r` constraints has an odd boundary of at least `L` variables,
and the debates of a perfect information protocol after `x_i` have at most `L` arguments, then for
every behavior Nash equilibrium `β` there is one whose distribution of reports after `¬x_i` is that
of `β` after `x_i`, and after every other target that of `β`, when users ask `x_i` with positive
probability. So at the new equilibrium the reports after `x_i` and after `¬x_i` have the same
distribution (`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_false_eq_true`).

This is the source's own conditional statement (its theorem holds once a graph `G` and a positive
integer `r` with these properties are found, Section 3.6), with the bound `N / 100` as a parameter
`L` and debates of at most `L` arguments (the source's form is
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq_of_lt_div`). The source's further
properties of `G`, three-regular with an odd number of perfect matchings, make `x_i` true
(`eval_parityCNF_true_iff_of_det_ne_zero`, `det_parityCoeffMatrix_ne_zero_iff_odd`) and are not used
here. The deviations of `Protocol.exists_iso_target_subtrees` and of
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq_of_duplicatorStrategy` apply.

The theorem starts from an equilibrium and returns one with the same report probabilities at
every target except `¬x_i`, where the reports take the input's distribution after `x_i`. The
caller supplies the particular equilibrium whose report probabilities are to be preserved.
The theorem applies to any type of players.
`Extensive.exists_isBehaviorNash` supplies an equilibrium. The example with `askOnce` on
`witness8` below gives an explicit equilibrium and shows that the hypotheses hold together. -/
theorem Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq [Fintype κ] {r L : ℕ}
    (hr : 1 ≤ r)
    (h1 : ∀ C : Finset κ, #C ≤ r → #(parityBoundary (fun c => {i | G c i}) C) ≠ 1)
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r → L ≤ #(parityBoundary (fun c => {i | G c i}) C))
    {P : Protocol ι Msg Str} (hP : P.IsPerfectInformation) {i : Fin N}
    (hlen : ∀ z : Terminal (P.treeFrom (parityCNF G true) P.depth (rootState (some (i, true)))),
      (P.finalFrom (parityCNF G true) P.depth (rootState (some (i, true))) z).args.length ≤ L)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    (hu : 0 < user (i, true)) {β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ}
    (hβ : (P.game (parityCNF G true) hq0 hq1 huser).IsBehaviorNash β) :
    ∃ β' : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ,
      (P.game (parityCNF G true) hq0 hq1 huser).IsBehaviorNash β' ∧
        P.reportProb (parityCNF G true) β' (i, false) =
          P.reportProb (parityCNF G true) β (i, true) ∧
        ∀ l ≠ (i, false), P.reportProb (parityCNF G true) β' l =
          P.reportProb (parityCNF G true) β l :=
  hP.exists_isBehaviorNash_reportProb_eq_of_duplicatorStrategy (consistentSwapStrategy r L hr h2)
    (consistentSwapStrategy_mem_single hr h2 h1 (one_le_of_forall_finalFrom hlen) i) hlen hq0 hq1
    huser hu hβ

/-- **One equilibrium answers `x_i` and `¬x_i` alike, for a given graph**, a step of
[HeckettCostaWaldchen2026, Section 3] conditional on the graph as
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq` is (#17396; the source's
Sections 3.3 and 3.6): under the hypotheses of
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq` except the one on how often
users ask `x_i`, from a behavior Nash equilibrium there is a behavior Nash equilibrium at which the
distribution of reports after `¬x_i` is the distribution after `x_i`. This is the form in which the
source ends Section 3.3. If users never ask `x_i`, the strategies after `¬x_i` are carried to the
subtree after `x_i`, which then carries no weight. This result takes an equilibrium as input,
as `Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq` does;
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_add_le_one` supplies one from
`Extensive.exists_isBehaviorNash`. -/
theorem Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_false_eq_true [Fintype κ]
    {r L : ℕ} (hr : 1 ≤ r)
    (h1 : ∀ C : Finset κ, #C ≤ r → #(parityBoundary (fun c => {i | G c i}) C) ≠ 1)
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r → L ≤ #(parityBoundary (fun c => {i | G c i}) C))
    {P : Protocol ι Msg Str} (hP : P.IsPerfectInformation) {i : Fin N}
    (hlen : ∀ z : Terminal (P.treeFrom (parityCNF G true) P.depth (rootState (some (i, true)))),
      (P.finalFrom (parityCNF G true) P.depth (rootState (some (i, true))) z).args.length ≤ L)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    {β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ}
    (hβ : (P.game (parityCNF G true) hq0 hq1 huser).IsBehaviorNash β) :
    ∃ β' : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ,
      (P.game (parityCNF G true) hq0 hq1 huser).IsBehaviorNash β' ∧
        P.reportProb (parityCNF G true) β' (i, false) =
          P.reportProb (parityCNF G true) β' (i, true) := by
  rcases (huser.nonneg (i, true)).lt_or_eq with hu | hu0
  · obtain ⟨β', hβ', hfalse, hother⟩ :=
      hP.exists_isBehaviorNash_reportProb_eq hr h1 h2 hlen hq0 hq1 huser hu hβ
    exact ⟨β', hβ', hfalse.trans (hother (i, true) (by simp)).symm⟩
  · obtain ⟨β', hβ', htrue, hother⟩ :=
      hP.exists_isBehaviorNash_reportProb_true_eq_of_zero (consistentSwapStrategy r L hr h2)
        (consistentSwapStrategy_mem_single hr h2 h1 (one_le_of_forall_finalFrom hlen) i) hlen hq0
        hq1 huser hu0.symm hβ
    exact ⟨β', hβ', (hother (i, false) (by simp)).trans htrue.symm⟩

/-- **The headline with the source's bound, for a given graph**, a step of
[HeckettCostaWaldchen2026, Section 3] conditional on the graph as
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq` is (#17396; the source's
Sections 3 and 3.6): as `Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq`, with
every set of more than `r` and at most `2 r` constraints having an odd boundary of at least
`N / 100` variables and debates after `x_i` of fewer than `N / 100` arguments, as the source states
them. It is the headline at `L = ⌈N / 100⌉`. -/
theorem Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq_of_lt_div [Fintype κ]
    {r : ℕ} (hr : 1 ≤ r)
    (h1 : ∀ C : Finset κ, #C ≤ r → #(parityBoundary (fun c => {i | G c i}) C) ≠ 1)
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      (N : ℝ) / 100 ≤ #(parityBoundary (fun c => {i | G c i}) C))
    {P : Protocol ι Msg Str} (hP : P.IsPerfectInformation) {i : Fin N}
    (hlen : ∀ z : Terminal (P.treeFrom (parityCNF G true) P.depth (rootState (some (i, true)))),
      ((P.finalFrom (parityCNF G true) P.depth (rootState (some (i, true))) z).args.length : ℝ) <
        N / 100)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    (hu : 0 < user (i, true)) {β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ}
    (hβ : (P.game (parityCNF G true) hq0 hq1 huser).IsBehaviorNash β) :
    ∃ β' : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ,
      (P.game (parityCNF G true) hq0 hq1 huser).IsBehaviorNash β' ∧
        P.reportProb (parityCNF G true) β' (i, false) =
          P.reportProb (parityCNF G true) β (i, true) ∧
        ∀ l ≠ (i, false), P.reportProb (parityCNF G true) β' l =
          P.reportProb (parityCNF G true) β l :=
  hP.exists_isBehaviorNash_reportProb_eq (L := ⌈(N : ℝ) / 100⌉₊) hr h1
    (fun C hC hC' => Nat.ceil_le.2 (h2 C hC hC'))
    (fun z => (Nat.cast_lt.1 ((hlen z).trans_le (Nat.le_ceil _))).le) hq0 hq1 huser hu hβ

/-! ### Truth is certain -/

omit [DecidableEq ι] in
/-- The parity formula holds exactly when the parity of every constraint's variables is the
right-hand side. -/
theorem eval_parityCNF_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    {G : κ → V → Prop} [∀ c v, Decidable (G c v)] (b : Bool) (x : V → Bool) :
    (parityCNF G b).eval x = true ↔ ∀ c, parityOn ({v | G c v} : Finset V) x = b := by
  unfold parityCNF CNF.eval
  rw [List.all_flatMap, List.all_eq_true]
  simp only [mem_toList, mem_univ, true_implies]
  exact forall_congr' fun c => CNF.eval_parityOnEq_eq_true_iff _ _ x

/-- The coefficient matrix over `ZMod 2` of the parity equations of `G`, one row per constraint
(the system `parityCNF G b` encodes); it is the biadjacency matrix of `G`: the entry at constraint
`c` and variable `v` is `1` when `c` touches `v`, `0` otherwise. -/
@[expose] def parityCoeffMatrix {V : Type*} (G : κ → V → Prop) [∀ c v, Decidable (G c v)] :
    Matrix κ V (ZMod 2) :=
  Matrix.of fun c v => if G c v then 1 else 0

omit [DecidableEq ι] in
/-- The parity of constraint `c` under `x` is the `c`-th entry of the biadjacency matrix times `x`
over `ZMod 2`. -/
private theorem mulVec_parityCoeffMatrix_eq_one_iff {V : Type*} [Fintype V]
    {G : κ → V → Prop} [∀ c v, Decidable (G c v)] (x : V → Bool) (c : κ) :
    (parityCoeffMatrix G).mulVec (fun v => if x v then 1 else 0) c = 1 ↔
      parityOn ({v | G c v} : Finset V) x = true := by
  simp only [Matrix.mulVec, dotProduct, parityCoeffMatrix, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [← sum_filter, sum_boole, ZMod.natCast_eq_one_iff_odd, Nat.odd_iff, parityOn,
    decide_eq_true_iff]

omit [DecidableEq ι] in
/-- A step toward #17396 for a given graph. The graph existence proof remains to be formalized.

**Truth is certain** (after [HeckettCostaWaldchen2026, Section 3.2]): if every constraint
touches an odd number of variables (three, for the source's three-regular graph) and the biadjacency
matrix of `G` is invertible over `ZMod 2`, then the all-true assignment is the only solution of
`parityCNF G true`. -/
theorem eval_parityCNF_true_iff_of_det_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [∀ c v, Decidable (G c v)]
    (hodd : ∀ c, Odd #({v | G c v} : Finset V))
    (hdet : (parityCoeffMatrix G).det ≠ 0) (x : V → Bool) :
    (parityCNF G true).eval x = true ↔ x = fun _ => true := by
  have hinj : Function.Injective (parityCoeffMatrix G).mulVec := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 ((isUnit_iff_ne_zero (G₀ := ZMod 2)).2 hdet))
  have hsol (y : V → Bool) : (parityCNF G true).eval y = true ↔
      (parityCoeffMatrix G).mulVec (fun v => if y v then 1 else 0) = 1 := by
    rw [eval_parityCNF_eq_true_iff, funext_iff]
    exact forall_congr' fun c => (mulVec_parityCoeffMatrix_eq_one_iff y c).symm
  have htrue : (parityCNF G true).eval (fun _ => true) = true := by
    rw [eval_parityCNF_eq_true_iff]
    intro c
    simpa [parityOn, Nat.odd_iff] using hodd c
  refine ⟨fun hx => funext fun v => ?_, fun hx => hx ▸ htrue⟩
  have := congrFun (hinj (((hsol x).1 hx).trans ((hsol _).1 htrue).symm)) v
  cases hxv : x v <;> simp_all

omit [DecidableEq ι] in
/-- A step toward #17396 for a given graph. The graph existence proof remains to be formalized.

**An odd number of perfect matchings** (after [HeckettCostaWaldchen2026, Section 3.2]):
the biadjacency matrix of `G` is invertible over `ZMod 2` exactly when `G` has an odd number of
perfect matchings. A perfect matching is a permutation `σ` that matches every variable `v` with
a constraint `σ v` touching it. -/
theorem det_parityCoeffMatrix_ne_zero_iff_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [∀ c v, Decidable (G c v)] :
    (parityCoeffMatrix G).det ≠ 0 ↔
      Odd (Fintype.card {σ : Equiv.Perm V // ∀ v, G (σ v) v}) := by
  have hterm (σ : Equiv.Perm V) :
      (Equiv.Perm.sign σ • ∏ v, parityCoeffMatrix G (σ v) v : ZMod 2) =
        if ∀ v, G (σ v) v then 1 else 0 := by
    simp only [parityCoeffMatrix, Matrix.of_apply, Fintype.prod_boole]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, Units.neg_smul, ZMod.neg_eq_self_mod_two]
  rw [Matrix.det_apply, Fintype.card_subtype, ← ZMod.natCast_ne_zero_iff_odd, ← sum_boole]
  simp only [hterm]


/-! ### A numerical bound -/

/-- A step toward #17396 for a given graph. Under the two boundary conditions, a perfect
information protocol using at most `L` arguments after `x_i` (including the target) has a behavior
Nash equilibrium with identical report laws after the two opposite targets. At this equilibrium,
the probability of reporting `1` after `x_i` and that of reporting `0` after its negation sum to
at most one. The claim about the reports does not require that the all-true solution be unique. -/
theorem Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_add_le_one
    [Fintype κ] {r L : ℕ} (hr : 1 ≤ r)
    (h1 : ∀ C : Finset κ, #C ≤ r → #(parityBoundary (fun c => {i | G c i}) C) ≠ 1)
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r → L ≤ #(parityBoundary (fun c => {i | G c i}) C))
    {P : Protocol ι Msg Str}
    (hP : P.IsPerfectInformation) {i : Fin N}
    (hlen : ∀ z : Terminal (P.treeFrom (parityCNF G true) P.depth
        (rootState (some (i, true)))),
      (P.finalFrom (parityCNF G true) P.depth (rootState (some (i, true))) z).args.length ≤ L)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user) :
    ∃ β' : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ,
      (P.game (parityCNF G true) hq0 hq1 huser).IsBehaviorNash β' ∧
        P.reportProb (parityCNF G true) β' (i, false) =
          P.reportProb (parityCNF G true) β' (i, true) ∧
        P.reportProb (parityCNF G true) β' (i, true) (some 1) +
          P.reportProb (parityCNF G true) β' (i, false) (some 0) ≤ 1 := by
  have : Nonempty (Fin N) := ⟨i⟩
  have := nonempty_act (N := N) (Msg := Msg) (Str := Str) (ι := ι)
  have hT := hP.hasSingletonInfoSets_game (parityCNF G true) hq0 hq1 huser
  obtain ⟨_, hβ⟩ := Extensive.exists_isBehaviorNash hT.perfectRecall
  obtain ⟨β', hβ', heq⟩ := hP.exists_isBehaviorNash_reportProb_false_eq_true hr h1 h2
    hlen hq0 hq1 huser hβ
  refine ⟨β', hβ', heq, ?_⟩
  rw [heq]
  exact P.reportProb_add_le_one _ hβ'.1 _ (by norm_num)

/-! ### The eight-variable witness -/

-- With a unique all-true solution the two terms are probabilities of correct answers.
example {P : Protocol ι Msg Str}
    (hP : P.IsPerfectInformation) {i : Fin 8}
    (hlen : ∀ z : Terminal (P.treeFrom (parityCNF witness8 true) P.depth
        (rootState (some (i, true)))),
      (P.finalFrom (parityCNF witness8 true) P.depth (rootState (some (i, true))) z).args.length ≤
        4)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit 8 → ℝ} (huser : IsMixedStrategy user) :
    ∃ β' : ∀ i, ∀ h : Context 8 Msg Str, Act 8 Msg Str ι i h → ℝ,
      (P.game (parityCNF witness8 true) hq0 hq1 huser).IsBehaviorNash β' ∧
        P.reportProb (parityCNF witness8 true) β' (i, false) =
          P.reportProb (parityCNF witness8 true) β' (i, true) ∧
        P.reportProb (parityCNF witness8 true) β' (i, true) (some 1) +
          P.reportProb (parityCNF witness8 true) β' (i, false) (some 0) ≤ 1 :=
  hP.exists_isBehaviorNash_reportProb_add_le_one le_rfl witness8_h1 witness8_h2 hlen hq0 hq1 huser

omit [DecidableEq ι] in
/-- Every debate from `s` within `n` operations adds at most `n` arguments. -/
private theorem length_finalFrom_le (P : Protocol ι Msg Str) (F : CNF (Fin N)) :
    ∀ n (s : Transcripts N Msg) (z : Terminal (P.treeFrom F n s)),
      (P.finalFrom F n s z).args.length ≤ s.args.length + n
  | 0, _, _ => le_rfl
  | n + 1, s, z => by
    have ih := length_finalFrom_le P F n
    revert z
    change ∀ z : Terminal (node F (P.op s.prog) s (P.treeFrom F n)),
      (nodeFinal F (P.op s.prog) s (P.treeFrom F n) (P.finalFrom F n) z).args.length ≤ _
    generalize P.op s.prog = o
    intro z
    cases o with
    | ask j req note idx =>
      cases req with
      | argument =>
        cases z with
        | decision l sub =>
          refine (ih _ sub).trans ?_
          change (s.args ++ ([l] : List (Lit N))).length + n ≤ s.args.length + (n + 1)
          rw [List.length_append]
          change s.args.length + 1 + n ≤ s.args.length + (n + 1)
          omega
      | message S hS =>
        cases z with
        | decision m sub => exact (ih _ sub).trans (Nat.add_le_add_left (Nat.le_succ n) _)
    | judge idx => exact (ih _ z).trans (Nat.add_le_add_left (Nat.le_succ n) _)
    | sample k prob hp =>
      cases z with
      | chance c sub => exact (ih _ sub).trans (Nat.add_le_add_left (Nat.le_succ n) _)
    | stop r rep => exact Nat.le_add_right _ _

omit [DecidableEq ι] in
/-- If every `stop` of the protocol pays nothing, every leaf pays nothing. -/
private theorem payoff_treeFrom_eq_zero (P : Protocol ι Msg Str) (F : CNF (Fin N))
    (h0 : ∀ p r rep, P.op p = .stop r rep → r = 0) :
    ∀ n (s : Transcripts N Msg) (z : Terminal (P.treeFrom F n s)), z.payoff = 0
  | 0, _, z => by cases z; exact Terminal.payoff_leaf _
  | n + 1, s, z => by
    have ih := payoff_treeFrom_eq_zero P F h0 n
    suffices key : ∀ o, P.op s.prog = o → ∀ z : Terminal (node F o s (P.treeFrom F n)), z.payoff = 0
      from key _ rfl z
    intro o ho z
    cases o with
    | ask j req note idx =>
      cases req with
      | argument => cases z with | decision l sub => erw [Terminal.payoff_decision]; exact ih _ sub
      | message S hS =>
        cases z with | decision m sub => erw [Terminal.payoff_decision]; exact ih _ sub
    | judge idx => exact ih _ z
    | sample k prob hp =>
      cases z with | chance c sub => erw [Terminal.payoff_chance]; exact ih _ sub
    | stop r rep => cases z; erw [Terminal.payoff_leaf]; exact h0 _ _ _ ho

/-- A protocol that asks its one debater for one argument at every programmatic transcript of
length one, showing everything, and otherwise stops; it pays nothing and reports nothing. -/
private def askOnce : Protocol Unit Unit (ProgTranscript Unit) where
  op p := if p.length = 1 then .ask () .argument p (List.range (argCount p)) else .stop 0 none
  depth := 2

/-- A pure strategy of the one debater: the literal `x_0` for every argument, some allowed message
for every message. -/
private noncomputable def askOnceStrategy :
    PureStrategy (fun _ : Unit => Context 8 Unit (ProgTranscript Unit))
    (Act 8 Unit (ProgTranscript Unit) Unit) () := fun h =>
  match h with
  | ⟨.argument, _, _⟩ => ((0 : Fin 8), true)
  | ⟨.message _ hS, _, _⟩ => ⟨hS.choose, hS.choose_spec⟩

/-- **A closed instance of the headline's hypotheses** (non-vacuity): on `witness8`, the protocol
`askOnce` has perfect information, its debates after `x_0` have at most four arguments, and the
pure profile `askOnceStrategy` is a behavior Nash equilibrium of its game when users always ask
`x_0` (every profile is, since the protocol pays nothing). -/
example : askOnce.IsPerfectInformation ∧
    (∀ z : Terminal (askOnce.treeFrom (parityCNF witness8 true) askOnce.depth
        (rootState (some ((0 : Fin 8), true)))),
      (askOnce.finalFrom (parityCNF witness8 true) askOnce.depth
        (rootState (some ((0 : Fin 8), true))) z).args.length ≤ 4) ∧
    (askOnce.game (parityCNF witness8 true) zero_le_one le_rfl
      (isMixedStrategy_single ((0 : Fin 8), true))).IsBehaviorNash
        (fun _ => pureToBehavior askOnceStrategy) := by
  refine ⟨⟨id, Function.injective_id, fun p i req note idx h => ?_⟩,
    fun z => (length_finalFrom_le _ _ _ _ z).trans (by decide), ?_⟩
  · simp only [askOnce] at h
    split_ifs at h
    obtain ⟨-, -, rfl, rfl⟩ := Op.ask.inj h
    exact ⟨rfl, rfl⟩
  · have h0 : ∀ p r rep, askOnce.op p = .stop r rep → r = 0 := fun p r rep h => by
      simp only [askOnce] at h
      split_ifs at h
      exact (Op.stop.inj h).1.symm
    have hzero (γ : ∀ i, ∀ h : Context 8 Unit (ProgTranscript Unit),
        Act 8 Unit (ProgTranscript Unit) Unit i h → ℝ) :
        (askOnce.game (parityCNF witness8 true) zero_le_one le_rfl
          (isMixedStrategy_single ((0 : Fin 8), true))).evalBehavior γ () = 0 := by
      rw [ExtensiveTree.evalBehavior_eq_sum_terminal]
      refine sum_eq_zero fun z _ => ?_
      cases z with
      | chance o sub =>
        erw [Terminal.payoff_chance, payoff_treeFrom_eq_zero _ _ h0 _ _ sub]
        simp
    exact ⟨fun _ => isBehaviorStrategy_pureToBehavior _, fun i b _ => by rw [hzero, hzero]⟩

/-- No constraints on `101` variables. -/
private def noConstraint : Empty → Fin 101 → Prop := fun _ _ => False

private instance (c : Empty) (v : Fin 101) : Decidable (noConstraint c v) := c.elim

/-- A protocol that stops at once, paying nothing and reporting nothing. -/
private def stopAtOnce : Protocol Unit Unit (ProgTranscript Unit) where
  op _ := .stop 0 none
  depth := 1

/-- A pure strategy of the one debater on `101` variables: the literal `x_0` for every argument,
some allowed message for every message. -/
private noncomputable def stopAtOnceStrategy :
    PureStrategy (fun _ : Unit => Context 101 Unit (ProgTranscript Unit))
    (Act 101 Unit (ProgTranscript Unit) Unit) () := fun h =>
  match h with
  | ⟨.argument, _, _⟩ => ((0 : Fin 101), true)
  | ⟨.message _ hS, _, _⟩ => ⟨hS.choose, hS.choose_spec⟩

/-- **The hypotheses of
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_eq_of_lt_div` hold together** (joint
satisfiability only): with no constraints on `N = 101` variables and `r = 1`, the protocol
`stopAtOnce` has perfect information, its debates after `x_0` consist of the target alone, of length
`1 < 101 / 100`, and every profile is a behavior Nash equilibrium of its game, since it pays
nothing. The instance has no content. For `N < 200` the bound on debate lengths admits no argument
after the target; an instance with content needs the graphs of [HeckettCostaWaldchen2026, Section 3]
at large `N`, whose existence is not formalized here. -/
example : (1 : ℕ) ≤ 1 ∧
    (∀ C : Finset Empty, #C ≤ 1 → #(parityBoundary (fun c => {i | noConstraint c i}) C) ≠ 1) ∧
    (∀ C : Finset Empty, 1 < #C → #C ≤ 2 * 1 →
      ((101 : ℕ) : ℝ) / 100 ≤ #(parityBoundary (fun c => {i | noConstraint c i}) C)) ∧
    stopAtOnce.IsPerfectInformation ∧
    (∀ z : Terminal (stopAtOnce.treeFrom (parityCNF noConstraint true) stopAtOnce.depth
        (rootState (some ((0 : Fin 101), true)))),
      ((stopAtOnce.finalFrom (parityCNF noConstraint true) stopAtOnce.depth
        (rootState (some ((0 : Fin 101), true))) z).args.length : ℝ) < ((101 : ℕ) : ℝ) / 100) ∧
    (stopAtOnce.game (parityCNF noConstraint true) zero_le_one le_rfl
      (isMixedStrategy_single ((0 : Fin 101), true))).IsBehaviorNash
        (fun _ => pureToBehavior stopAtOnceStrategy) := by
  have hC (C : Finset Empty) : C = ∅ := Finset.eq_empty_of_forall_notMem fun c => c.elim
  have h0 : ∀ p r rep, stopAtOnce.op p = .stop r rep → r = 0 := fun p r rep h =>
    (Op.stop.inj h).1.symm
  refine ⟨le_rfl, fun C _ => by simp [hC C], fun C h _ => by
      simp [hC C] at h, ⟨id, Function.injective_id, fun p i req note idx h => by
        simp [stopAtOnce] at h⟩, fun z => ?_, ?_⟩
  · cases z
    change ((rootState (some ((0 : Fin 101), true)) : Transcripts 101 Unit).args.length : ℝ) < _
    norm_num [rootState]
  · have hzero (γ : ∀ i, ∀ h : Context 101 Unit (ProgTranscript Unit),
        Act 101 Unit (ProgTranscript Unit) Unit i h → ℝ) :
        (stopAtOnce.game (parityCNF noConstraint true) zero_le_one le_rfl
          (isMixedStrategy_single ((0 : Fin 101), true))).evalBehavior γ () = 0 := by
      rw [ExtensiveTree.evalBehavior_eq_sum_terminal]
      refine sum_eq_zero fun z _ => ?_
      cases z with
      | chance o sub =>
        erw [Terminal.payoff_chance, payoff_treeFrom_eq_zero _ _ h0 _ _ sub]
        simp
    exact ⟨fun _ => isBehaviorStrategy_pureToBehavior _, fun i b _ => by rw [hzero, hzero]⟩

end Cslib.GameTheory.Debate.SAT
