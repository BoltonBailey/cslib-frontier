/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Tree
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.CodeEdge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Savitch
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Tactic.PolyTime

/-!
# The configuration chain of a polynomial-space machine

[Fortnow2026, Section 5.1]. A deterministic machine `M` that runs in polynomial space has
configurations of `s(n)` bits, a polynomial-time step relation between them, and halts within
`2 ^ s(n)` steps, and its answer can be read from the last configuration. This file packages the
parts of these facts that the win-win lemma (Lemma 10) uses as `ConfigChain`, and proves them for
every problem in `PSPACE`.

The paper uses the step *function* `Next_x`. Here the step is a polynomial-time *test* `edge` of
two codes, which is all that the checking program needs, and the codes need not be canonical: a
code of a configuration is any word that decodes to it, `rep x i c` says that `c` is a code of the
`i`th configuration. The word `start x` is a code of the first configuration, which may have other
codes, and `edge` is sound (an edge from a code of `cᵢ` leads to a code of `cᵢ₊₁`) and serial (a
code of `cᵢ` has an edge to some code of `cᵢ₊₁`) without being required to hold between every pair
of codes of consecutive configurations. The length `width x` of the codes is computed in unary from
`x` and need not be a function of `|x|` alone.

## Main definitions

* `Cslib.Complexity.TwoQueries.ConfigChain`: the interface.

## Main results

* `Cslib.Complexity.TwoQueries.ConfigChain.of_mem_PSPACE`: every problem in `PSPACE` has a
  configuration chain.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

/-- **The configuration chain of a decision problem** [Fortnow2026, Section 5.1]. On an input `x`
the configurations `c₀, c₁, …` of a deterministic machine are coded by words of `width x` bits.
The word `start x` is a code of `c₀`; the polynomial-time test `edge` leads from a code of `cᵢ` only
to codes of `cᵢ₊₁` and from every code of `cᵢ` to some code of `cᵢ₊₁`; and the test `done` reads
the answer `x ∈ A` from the codes of the `2 ^ width x`th configuration. -/
structure ConfigChain (A : Set Str) where
  /-- The bit-length of the codes on the input `x`, in unary. -/
  width : Str → ℕ
  /-- A code of the first configuration. -/
  start : Str → Str
  /-- `edge (x, c, c')`: the configuration coded by `c'` follows that coded by `c`. -/
  edge : Str × Str × Str → Bool
  /-- `done (x, c)`: the answer read from the code `c` is `true`. -/
  done : Str × Str → Bool
  /-- `rep x i c`: the word `c` codes the `i`th configuration. -/
  rep : Str → ℕ → Str → Prop
  width_polyTime : ComputableInPolyTime width encBits encUnary
  start_polyTime : ComputableInPolyTime start encBits encBits
  edge_polyTime : ComputableInPolyTime edge (encProd encBits (encProd encBits encBits)) encBool
  done_polyTime : ComputableInPolyTime done (encProd encBits encBits) encBool
  /-- The codes have the stated length. -/
  length_rep {x i c} : rep x i c → c.length = width x
  /-- The first configuration is coded by `start x`. -/
  rep_start (x : Str) : rep x 0 (start x)
  /-- An edge leads from a code of `cᵢ` to a code of `cᵢ₊₁`. -/
  rep_edge {x i c c'} : rep x i c → edge (x, c, c') = true → rep x (i + 1) c'
  /-- Every code of `cᵢ` has an edge to a code of `cᵢ₊₁`. -/
  exists_edge {x i c} : rep x i c → ∃ c', edge (x, c, c') = true
  /-- The answer is read from the codes of the `2 ^ width x`th configuration. -/
  done_iff {x c} : rep x (2 ^ width x) c → (x ∈ A ↔ done (x, c) = true)

section Machine

variable {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)

/-- The view that follows a view of a deterministic machine. -/
private noncomputable def nextView (v : FiniteCfg k Bool State) : FiniteCfg k Bool State :=
  match v.state with
  | none => v
  | some q => (v.step (tm.tr q v.inputSymbol v.workTapeSymbols)).summarizeOutput

/-- The `i`th view of a deterministic machine on an input. -/
private noncomputable def views (x : List Bool) (i : ℕ) : FiniteCfg k Bool State :=
  (nextView tm)^[i] (tm.toMultiTapeNTM.initView x)

variable {tm}

private theorem viewStep_iff_eq_nextView {v w : FiniteCfg k Bool State} :
    tm.toMultiTapeNTM.ViewStep v w ↔ w = nextView tm v := by
  unfold MultiTapeNTM.ViewStep nextView
  rcases hq : v.state with _ | q
  · simp
  · simp [MultiTapeTM.tr_iff]

private theorem reflTransGen_views (x : List Bool) (i : ℕ) :
    Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep (tm.toMultiTapeNTM.initView x)
      (views tm x i) := by
  induction i with
  | zero => exact .refl
  | succ i ih =>
    refine ih.tail (viewStep_iff_eq_nextView.mpr ?_)
    rw [views, views, Function.iterate_succ_apply']

private theorem eq_views_of_relatesInSteps {x : List Bool} {v : FiniteCfg k Bool State} {m : ℕ}
    (h : Relation.RelatesInSteps tm.toMultiTapeNTM.ViewStep (tm.toMultiTapeNTM.initView x) v m) :
    v = views tm x m := by
  induction h with
  | refl => rfl
  | tail _ _ _ _ hstep ih =>
    rw [views, Function.iterate_succ_apply', ← views, ← ih]
    exact viewStep_iff_eq_nextView.mp hstep

/-- A halted view stays. -/
private theorem views_add_of_halted {x : List Bool} {m : ℕ}
    (h : (views tm x m).state = none) (n : ℕ) :
    views tm x (m + n) = views tm x m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, views, Function.iterate_succ_apply', ← views, ih]
    unfold nextView
    rw [h]

variable [Finite State] (tm) (c d : ℕ)

/-- `code` codes the `i`th view: a code of the right length with tag zero that decodes to it. -/
private noncomputable def chainRep (x : Str) (i : ℕ) (code : Str) : Prop :=
  code.length = tm.toMultiTapeNTM.viewCodeWidth c d x ∧ code.headD true = false ∧
    MultiTapeNTM.decodeView code = some (views tm x i)

/-- The edge test of the chain: an edge between codes of views, to a word of the right length. -/
private noncomputable def chainEdge (t : Str × Str × Str) : Bool :=
  tm.toMultiTapeNTM.codeEdge t.2.1 t.2.2 &&
    decide (t.2.2.length = tm.toMultiTapeNTM.viewCodeWidth c d t.1) && !t.2.2.headD true

/-- The test that a code is that of a view that halted with output `[true]`. -/
private noncomputable def chainDone (t : Str × Str) : Bool :=
  tm.toMultiTapeNTM.codeEdge t.2 (MultiTapeNTM.acceptCode (tm.toMultiTapeNTM.codeWidth c d t.1))

/-- The code of the initial view. -/
private noncomputable def chainStart (x : Str) : Str :=
  MultiTapeNTM.viewCode (tm.toMultiTapeNTM.codeWidth c d x) (tm.toMultiTapeNTM.initView x)

variable {tm c d}

/-- Every reachable view is small enough for the codes. -/
private def SmallViews (tm : MultiTapeTM k Bool State) (c d : ℕ) : Prop :=
  ∀ x v, Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep (tm.toMultiTapeNTM.initView x) v →
    (encFiniteCfg v).length ≤ tm.toMultiTapeNTM.codeWidth c d x

private theorem chainRep_start (hw : SmallViews tm c d) (x : Str) :
    chainRep tm c d x 0 (chainStart tm c d x) := by
  refine ⟨?_, by simp [chainStart, MultiTapeNTM.viewCode], ?_⟩
  · exact MultiTapeNTM.length_viewCode (hw x _ .refl)
  · exact MultiTapeNTM.decodeView_viewCode _ _

private theorem chainRep_edge {x : Str} {i : ℕ} {code code' : Str} (h : chainRep tm c d x i code)
    (he : chainEdge tm c d (x, code, code') = true) : chainRep tm c d x (i + 1) code' := by
  obtain ⟨-, -, hdec⟩ := h
  simp only [chainEdge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at he
  obtain ⟨⟨hedge, hlen'⟩, htag'⟩ := he
  refine ⟨hlen', htag', ?_⟩
  rcases code' with _ | ⟨b, rest⟩
  · simp at htag'
  · have hb : b = false := by simpa using htag'
    subst hb
    simp only [MultiTapeNTM.codeEdge, hdec, List.headD_cons, Bool.false_eq_true,
      ↓reduceIte] at hedge
    cases hn : (MultiTapeNTM.decodeView (false :: rest) :
        Option (FiniteCfg k Bool State)) with
    | none => rw [hn] at hedge; simp at hedge
    | some nx =>
      rw [hn] at hedge
      have hstep := (tm.toMultiTapeNTM.viewStepB_iff).mp hedge
      rw [viewStep_iff_eq_nextView] at hstep
      rw [hstep]
      simp only [views, Function.iterate_succ_apply']

private theorem exists_chainEdge (hw : SmallViews tm c d) {x : Str} {i : ℕ} {code : Str}
    (h : chainRep tm c d x i code) : ∃ code', chainEdge tm c d (x, code, code') = true := by
  obtain ⟨-, -, hdec⟩ := h
  refine ⟨MultiTapeNTM.viewCode (tm.toMultiTapeNTM.codeWidth c d x) (views tm x (i + 1)), ?_⟩
  have hlen := MultiTapeNTM.length_viewCode (hw x _ (reflTransGen_views x (i + 1)))
  simp only [chainEdge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨?_, hlen⟩, by simp [MultiTapeNTM.viewCode]⟩
  simp only [MultiTapeNTM.codeEdge, hdec, MultiTapeNTM.viewCode, List.headD_cons,
    Bool.false_eq_true, ↓reduceIte]
  have := MultiTapeNTM.decodeView_viewCode (k := k) (State := State)
    (tm.toMultiTapeNTM.codeWidth c d x) (views tm x (i + 1))
  simp only [MultiTapeNTM.viewCode] at this
  rw [this]
  refine (tm.toMultiTapeNTM.viewStepB_iff).mpr (viewStep_iff_eq_nextView.mpr ?_)
  simp only [views, Function.iterate_succ_apply']

private theorem chainDone_iff {x : Str} {i : ℕ} {code : Str} (h : chainRep tm c d x i code) :
    chainDone tm c d (x, code) = true ↔
      (views tm x i).state = none ∧ (views tm x i).output = [true] := by
  obtain ⟨-, -, hdec⟩ := h
  simp [chainDone, MultiTapeNTM.codeEdge, hdec, MultiTapeNTM.acceptCode, List.replicate_succ]

/-- **The answer is read from the `2 ^ viewCodeWidth`th view.** A deterministic machine that
accepts does so within the number of words that code a view. -/
private theorem accepts_iff_views (hw : SmallViews tm c d) (x : Str) :
    tm.toMultiTapeNTM.Accepts x ↔
      (views tm x (2 ^ tm.toMultiTapeNTM.viewCodeWidth c d x)).state = none ∧
        (views tm x (2 ^ tm.toMultiTapeNTM.viewCodeWidth c d x)).output = [true] := by
  rw [MultiTapeNTM.accepts_iff_reflTransGen_viewStep]
  constructor
  · rintro ⟨v, hv, hstate, hout⟩
    -- the reachable views have encodings of fewer than `w + 1` bits, so there are few of them
    have hcard : {v | Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep
        (tm.toMultiTapeNTM.initView x) v}.encard ≤
        ((2 ^ (tm.toMultiTapeNTM.codeWidth c d x + 1) : ℕ) : ℕ∞) + 1 := by
      calc _ = (encFiniteCfg '' {v | Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep
              (tm.toMultiTapeNTM.initView x) v}).encard :=
            (encFiniteCfg.injective.injOn.encard_image).symm
        _ ≤ {p : List Bool | p.length < tm.toMultiTapeNTM.codeWidth c d x + 1}.encard :=
            Set.encard_le_encard (by
              rintro _ ⟨v, hv, rfl⟩
              exact Nat.lt_succ_of_le (hw x v hv))
        _ ≤ _ + 1 := le_self_add
        _ = ((2 ^ (tm.toMultiTapeNTM.codeWidth c d x + 1) : ℕ) : ℕ∞) := by
            rw [Cslib.BitString.encard_setOf_length_lt_add_one]
            push_cast
            rfl
        _ ≤ _ := le_self_add
    obtain ⟨m, hm, hrel⟩ := hv.relatesWithinSteps_of_encard_le hcard
    have hvm := eq_views_of_relatesInSteps hrel
    subst hvm
    have hmJ : m ≤ 2 ^ tm.toMultiTapeNTM.viewCodeWidth c d x :=
      hm.trans (Nat.pow_le_pow_right (by norm_num) (by unfold MultiTapeNTM.viewCodeWidth; omega))
    have := views_add_of_halted (tm := tm) (x := x) hstate
      (2 ^ tm.toMultiTapeNTM.viewCodeWidth c d x - m)
    rw [Nat.add_sub_cancel' hmJ] at this
    rw [this]
    exact ⟨hstate, hout⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, reflTransGen_views x _, h1, h2⟩

end Machine

/-- **Every problem in `PSPACE` has a configuration chain** [Fortnow2026, Section 5.1]: the codes
of the views of a deterministic machine deciding it within polynomial space
(`Turing.MultiTapeNTM.viewCode`), with the edge test of
`Turing.MultiTapeNTM.codeEdge`. -/
theorem ConfigChain.of_mem_PSPACE {A : Set Str} (hA : A ∈ PSPACE encBits) :
    Nonempty (ConfigChain A) := by
  obtain ⟨f, ⟨t, s, hs, hf, -⟩, hfA⟩ := hA
  obtain ⟨k, State, hfin, tm, htm⟩ := hf
  have hdec := htm.decidesInSpace hfA
  obtain ⟨c, d, hcd⟩ :=
    (PolyBounded.of_polynomiallyBounded (fun a : Str => (encBits a).length) hs).exists_le
  have hw : SmallViews tm c d := fun x v h =>
    ((MultiTapeNTM.length_encFiniteCfg_le (hdec.recognizesInSpace x).1 h).trans
      (MultiTapeNTM.viewLengthBound_mono k State _ (hcd x))).trans (Nat.le_add_left _ _)
  -- the polynomial-time certificates
  have hwidth : ComputableInPolyTime (fun x : Str => tm.toMultiTapeNTM.codeWidth c d x)
      encBits encUnary :=
    MultiTapeNTM.computableInPolyTime_codeWidth (ntm := tm.toMultiTapeNTM) (enc := encBits) c d
  have hviewWidth : ComputableInPolyTime (tm.toMultiTapeNTM.viewCodeWidth c d) encBits encUnary :=
    MultiTapeNTM.computableInPolyTime_viewCodeWidth (ntm := tm.toMultiTapeNTM) c d
  have hstart : ComputableInPolyTime (chainStart tm c d) encBits encBits :=
    MultiTapeNTM.computableInPolyTime_viewCode_initView (ntm := tm.toMultiTapeNTM)
      (width := fun x : Str => tm.toMultiTapeNTM.codeWidth c d x) (word := fun x : Str => x)
      hwidth ComputableInPolyTime.id'
  have hedge : ComputableInPolyTime (chainEdge tm c d)
      (encProd encBits (encProd encBits encBits)) encBool := by
    have hwid : ComputableInPolyTime
        (fun t : Str × Str × Str => tm.toMultiTapeNTM.viewCodeWidth c d t.1)
        (encProd encBits (encProd encBits encBits)) encUnary :=
      hviewWidth.comp (ComputableInPolyTime.fst encBits (encProd encBits encBits))
    have hce : ComputableInPolyTime
        (fun t : Str × Str × Str => tm.toMultiTapeNTM.codeEdge t.2.1 t.2.2)
        (encProd encBits (encProd encBits encBits)) encBool :=
      MultiTapeNTM.computableInPolyTime_codeEdge (ntm := tm.toMultiTapeNTM)
        (code := fun t : Str × Str × Str => t.2.1) (next := fun t : Str × Str × Str => t.2.2)
        (by polytime) (by polytime)
    unfold chainEdge
    polytime
  have hdone : ComputableInPolyTime (chainDone tm c d) (encProd encBits encBits) encBool := by
    have hw2 : ComputableInPolyTime
        (fun t : Str × Str => tm.toMultiTapeNTM.codeWidth c d t.1) (encProd encBits encBits)
        encUnary := hwidth.comp (ComputableInPolyTime.fst encBits encBits)
    exact MultiTapeNTM.computableInPolyTime_codeEdge (ntm := tm.toMultiTapeNTM)
      (code := fun t : Str × Str => t.2)
      (next := fun t : Str × Str =>
        MultiTapeNTM.acceptCode (tm.toMultiTapeNTM.codeWidth c d t.1))
      (ComputableInPolyTime.snd encBits encBits) (MultiTapeNTM.computableInPolyTime_acceptCode hw2)
  refine ⟨⟨tm.toMultiTapeNTM.viewCodeWidth c d, chainStart tm c d, chainEdge tm c d,
    chainDone tm c d, chainRep tm c d, hviewWidth, hstart, hedge, hdone, fun h => h.1,
    chainRep_start hw, fun h he => chainRep_edge h he, fun h => exists_chainEdge hw h,
    fun {x code} h => ?_⟩⟩
  rw [chainDone_iff h, ← accepts_iff_views hw x]
  exact (hdec.recognizesInSpace x).2

end Cslib.Complexity.TwoQueries
