/-
Copyright (c) 2026 Phillipp Schoppmann, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Crypto.Computational.TwoStage
import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.Garbling.Rerandomizable
import CslibFrontier.Crypto.Primitives.Garbling.RerandomizableAsymptotic
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.PPT
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

/-!
# Rerandomizable garbling finite and asymptotic tests
-/

set_option linter.privateModule false

/-!
## Asymptotic rerandomizable garbling tests

Positive and negative nonvacuity tests for `Cslib.Crypto.Garbling.WordRerandomizableGarbling`
and the asymptotic explainability reductions of
`CslibFrontier.Crypto.Primitives.Garbling.RerandomizableAsymptotic`:

* `xorToyFamily`: a 1-input XOR-parity projective garbling scheme over `(k + 1)`-bit labels and
  coins that is correct, efficient, admits polynomial-time invertible randomness composition, and
  satisfies unconditional zero-advantage rerandomization privacy, triggering both
  `explainGbSecure_of_rerandPrivacy` and `explainRerandSecure_of_rerandPrivacy`.
* `leakyRerandFamily`: a correct, efficient, invertible-composition family whose `rerand` is the
  identity on the circuit and emits the zero permutation, together with explicit uniform
  strict-PPT distinguishers attaining advantage `1 / 2` in both `rerandWordExperiment` and
  `explainGbWordExperiment` and verifying exact advantage transfer across
  `explainGbReductionWord`.
-/

section

namespace CslibFrontierTests.Crypto.RerandomizableGarblingAsymptotic

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability
open Turing.MultiTapeTM

/-! ### Bitwise XOR helpers and polytime certificates -/

private def xorWords (a b : List Bool) : List Bool :=
  a.zipWith Bool.xor b

private theorem xorWords_length (a b : List Bool) :
    (xorWords a b).length = min a.length b.length :=
  List.length_zipWith

private theorem xorWords_comm (a b : List Bool) : xorWords a b = xorWords b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => exact congrArg₂ (· :: ·) (Bool.xor_comm x y) (ih ys)

private theorem xorWords_assoc (a b c : List Bool) :
    xorWords (xorWords a b) c = xorWords a (xorWords b c) := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => cases c <;> rfl
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs => exact congrArg₂ (· :: ·) (Bool.xor_assoc x y z) (ih ys zs)

private theorem xorWords_replicate_false {a : List Bool} {n : ℕ} (h : a.length = n) :
    xorWords a (List.replicate n false) = a := by
  induction a generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ _ => simp at h
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ m =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [xorWords, List.replicate_succ, List.zipWith_cons_cons, Bool.xor_false]
      exact congrArg (x :: ·) (ih h)

private theorem bitsHeadD_poly :
    ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := by
  have h := ComputableInPolyTime.listHeadDWithInput
    (encA := encBool) (encIn := encBits)
    (ComputableInPolyTime.bitsToList) (ComputableInPolyTime.const false)
  exact h

private theorem bitsSingleton_poly :
    ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
  ComputableInPolyTime.of_finite _

private theorem boolXor_poly :
    ComputableInPolyTime (fun p : Bool × Bool => Bool.xor p.1 p.2)
      (encProd encBool encBool) encBool :=
  ComputableInPolyTime.of_finite _

private theorem xorWords_poly :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorWords p.1 p.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.bitsZipWith Bool.xor

/-! ### Positive XOR parity rerandomizable family -/

private def xorDelta (k : ℕ) : List Bool :=
  true :: List.replicate k false

private theorem xorDelta_length (k : ℕ) : (xorDelta k).length = k + 1 := by
  simp [xorDelta]

/-- Positive word-level rerandomizable garbling family computing 1-bit parity `f ^^^ x[0]`
with `(k + 1)`-bit labels and coins. -/
def xorToyFamily : WordRerandomizableGarbling Bool where
  inLen _ := 1
  coinLen k _ := k + 1
  rerandCoinLen k _ := k + 1
  ValidGC k _ gc := gc.length = k + 1
  ValidLabel k _ L := L.length = k + 1
  ValidPerm k _ π := π.length = k + 1
  evalFn f x := [Bool.xor f (x.headD false)]
  gb k f r :=
    (xorWords r (f :: List.replicate k false), [(r, xorWords r (xorDelta k))])
  rerand _ gc r' := (xorWords gc r', [r'])
  act _ π L := xorWords L π
  comp _ p q := xorWords p q
  evaluate _ gc Ls := [Bool.xor ((Ls.headD []).headD false) (gc.headD false)]
  validGC_gb k f r hr := by
    simp [xorWords_length, hr]
  labels_length_gb _ _ _ _ := rfl
  validLabel_gb k _ r hr p hp := by
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨hr, by simp [xorWords_length, xorDelta_length, hr]⟩
  validGC_rerand k _ gc r' hgc hr' := by
    simp [xorWords_length, hgc, hr']
  perm_length_rerand _ _ _ _ _ _ := rfl
  validPerm_rerand _ _ _ r' _ hr' π hπ := by
    simp only [List.mem_singleton] at hπ
    subst hπ
    exact hr'
  validLabel_act k _ π L hπ hL := by
    simp [xorWords_length, hL, hπ]
  validPerm_comp k _ p q hp hq := by
    simp [xorWords_length, hp, hq]

theorem xorToyFamily_correct : xorToyFamily.Correct := by
  intro k f x r hx hr
  rcases List.length_eq_one_iff.mp hx with ⟨x0, rfl⟩
  dsimp [xorToyFamily] at hr
  cases r with
  | nil => simp at hr
  | cons b rs =>
    dsimp [WordRerandomizableGarbling.Correct, xorToyFamily,
      WordRerandomizableGarbling.encodeWords, xorWords, xorDelta]
    cases x0 <;> cases b <;> cases f <;> simp

theorem xorToyFamily_isEfficient : xorToyFamily.IsEfficient encBool where
  inLen := ComputableInPolyTime.const 1
  coinLen := by
    dsimp [xorToyFamily]
    fun_prop
  rerandCoinLen := by
    dsimp [xorToyFamily]
    fun_prop
  gb := by
    let hbase : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => p.2.2)
        (encProd encUnary (encProd encBool encBits)) encBits := by fun_prop
    let hrep : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => List.replicate p.1 false)
        (encProd encUnary (encProd encBool encBits)) encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.fst _ _)
    let hmask : ComputableInPolyTime
        (fun p : ℕ × Bool × List Bool => p.2.1 :: List.replicate p.1 false)
        (encProd encUnary (encProd encBool encBits)) encBits :=
      ComputableInPolyTime.bitsCons
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) hrep
    let hdelta : ComputableInPolyTime (fun p : ℕ × Bool × List Bool => xorDelta p.1)
        (encProd encUnary (encProd encBool encBits)) encBits :=
      ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) hrep
    let hcirc : ComputableInPolyTime
        (fun p : ℕ × Bool × List Bool => xorWords p.2.2 (p.2.1 :: List.replicate p.1 false))
        (encProd encUnary (encProd encBool encBits)) encBits :=
      xorWords_poly.comp (hbase.prod hmask)
    let hL1 : ComputableInPolyTime
        (fun p : ℕ × Bool × List Bool => xorWords p.2.2 (xorDelta p.1))
        (encProd encUnary (encProd encBool encBits)) encBits :=
      xorWords_poly.comp (hbase.prod hdelta)
    let hpair : ComputableInPolyTime
        (fun p : ℕ × Bool × List Bool => (p.2.2, xorWords p.2.2 (xorDelta p.1)))
        (encProd encUnary (encProd encBool encBits)) (encProd encBits encBits) :=
      hbase.prod hL1
    let hlist : ComputableInPolyTime
        (fun p : ℕ × Bool × List Bool => [(p.2.2, xorWords p.2.2 (xorDelta p.1))])
        (encProd encUnary (encProd encBool encBits)) (encList (encProd encBits encBits)) :=
      (ComputableInPolyTime.cons (encProd encBits encBits)).comp
        (hpair.prod (ComputableInPolyTime.const []))
    exact hcirc.prod hlist
  rerand := by
    let hgc : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1)
        (encProd encUnary (encProd encBits encBits)) encBits := by fun_prop
    let hr' : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
        (encProd encUnary (encProd encBits encBits)) encBits := by fun_prop
    let hcirc := xorWords_poly.comp (hgc.prod hr')
    let hlist := (ComputableInPolyTime.cons encBits).comp
      (hr'.prod (ComputableInPolyTime.const []))
    exact hcirc.prod hlist
  act := xorWords_poly.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    |>.prod ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  comp := xorWords_poly.comp
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  evaluate := by
    let hgc : ComputableInPolyTime (fun p : ℕ × List Bool × List (List Bool) => p.2.1.headD false)
        (encProd encUnary (encProd encBits (encList encBits))) encBool :=
      bitsHeadD_poly.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    let hLs : ComputableInPolyTime (fun p : ℕ × List Bool × List (List Bool) => p.2.2.headD [])
        (encProd encUnary (encProd encBits (encList encBits))) encBits :=
      ComputableInPolyTime.listHeadDWithInput
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const [])
    let hL0 : ComputableInPolyTime
        (fun p : ℕ × List Bool × List (List Bool) => (p.2.2.headD []).headD false)
        (encProd encUnary (encProd encBits (encList encBits))) encBool :=
      bitsHeadD_poly.comp hLs
    exact bitsSingleton_poly.comp (boolXor_poly.comp (hL0.prod hgc))
  evalFn := by
    let hf : ComputableInPolyTime (fun p : Bool × List Bool => p.1)
        (encProd encBool encBits) encBool := ComputableInPolyTime.fst _ _
    let hx : ComputableInPolyTime (fun p : Bool × List Bool => p.2.headD false)
        (encProd encBool encBits) encBool :=
      bitsHeadD_poly.comp (ComputableInPolyTime.snd _ _)
    exact bitsSingleton_poly.comp (boolXor_poly.comp (hf.prod hx))

/-- Randomness composition for `xorToyFamily`. -/
def xorToyRC : xorToyFamily.RandomnessComposition where
  explainGb _ _ r r' := xorWords r r'
  explainRerand _ _ r₁ r₂ := xorWords r₁ r₂
  explainGb_length k _ r r' hr hr' := by
    simp [xorToyFamily, xorWords_length, hr, hr']
  explainRerand_length k _ r₁ r₂ hr₁ hr₂ := by
    simp [xorToyFamily, xorWords_length, hr₁, hr₂]
  gb_explainGb_circuit k f r r' _ _ := by
    dsimp [xorToyFamily]
    rw [xorWords_assoc, xorWords_comm r', ← xorWords_assoc]
  gb_explainGb_labels k _ r r' _ _ := by
    dsimp [xorToyFamily, WordRerandomizableGarbling.permEncodingWords]
    simp only [List.map_cons, List.map_nil]
    rw [xorWords_assoc, xorWords_comm r', ← xorWords_assoc]
  rerand_explainRerand_circuit _ _ r r₁ r₂ _ _ _ := by
    dsimp [xorToyFamily]
    rw [← xorWords_assoc]
  rerand_explainRerand_perm _ _ _ _ _ _ _ _ := rfl

/-- Invertible randomness composition data for `xorToyFamily`. -/
def xorToyInvertible : xorToyFamily.WordInvertible xorToyRC where
  unexplainGb _ _ r r' := xorWords r r'
  unexplainGb_length k _ r r' hr hr' := by
    simp [xorToyFamily, xorWords_length, hr, hr']
  unexplainGb_explainGb _ _ r r' hr hr' := BitString.zipWith_xor_self_right r r' (hr.trans hr'.symm)
  explainGb_unexplainGb _ _ r r' hr hr' := BitString.zipWith_xor_self_right r r' (hr.trans hr'.symm)
  explainRerand_inj _ _ r₁ r₁' r₂ hr₁ hr₁' hr₂ h := by
    have := congrArg (fun w => xorWords w r₂) h
    dsimp [xorToyRC, xorWords] at this
    rw [BitString.zipWith_xor_self_right r₁ r₂ (hr₁.trans hr₂.symm),
      BitString.zipWith_xor_self_right r₁' r₂ (hr₁'.trans hr₂.symm)] at this
    exact this
  invRerand _ _ r' := r'
  invRerand_length _ _ _ h := h
  invRerand_inj _ _ _ _ _ _ h := h
  rerand_invRerand _ _ gc r' hgc hr' := BitString.zipWith_xor_self_right gc r' (hgc.trans hr'.symm)
  act_invRerand k _ _ r' i L _ hr' hL := by
    dsimp [xorToyFamily]
    fin_cases i
    exact BitString.zipWith_xor_self_right L r' (hL.trans hr'.symm)

theorem xorToyFamily_rerandCorrect : xorToyFamily.RerandCorrect :=
  xorToyFamily.rerandCorrect_of_correct xorToyRC xorToyFamily_correct

private theorem xorToy_rerandWordView_eq (k : ℕ) (q : Query Bool) (hx : q.input.length = 1) :
    ProbComp.eval (xorToyFamily.rerandWordView k q true) =
      ProbComp.eval (xorToyFamily.rerandWordView k q false) := by
  rcases List.length_eq_one_iff.mp hx with ⟨x0, hx0⟩
  dsimp only [WordRerandomizableGarbling.rerandWordView,
    WordRerandomizableGarbling.permInputWords, xorToyFamily]
  simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure]
  conv_lhs => arg 1; rw [BitString.uniformList]
  conv_rhs => arg 1; rw [BitString.uniformList]
  rw [PMF.bind_map, PMF.bind_map]
  refine congrArg _ (funext fun rFn => ?_)
  let r := List.ofFn rFn
  have heq : (fun r' : List Bool => PMF.pure
      ({ coins := r
         circuit := xorWords (xorWords r (q.fn :: List.replicate k false)) r'
         input :=
           ([r'].zip (WordRerandomizableGarbling.encodeWords
             [(r, xorWords r (xorDelta k))] q.input)).map
             fun p => xorWords p.2 p.1 } : WordRerandView)) =
      (fun s : List Bool => PMF.pure
        ({ coins := r
           circuit := xorWords s (q.fn :: List.replicate k false)
           input := WordRerandomizableGarbling.encodeWords
             [(s, xorWords s (xorDelta k))] q.input } : WordRerandView)) ∘
        (fun r' => xorWords r' r) := by
    funext r'
    dsimp only [Function.comp_def, WordRerandomizableGarbling.encodeWords]
    rw [hx0]
    congr 1
    refine WordRerandView.ext rfl ?_ ?_
    · dsimp only
      rw [xorWords_comm (xorWords r _) r', ← xorWords_assoc, xorWords_comm r' r]
    · dsimp only
      cases x0
      · simp [xorWords_comm]
      · simp [xorWords_comm (xorWords r _) r', ← xorWords_assoc, xorWords_comm r' r]
  have hrlen : r.length = k + 1 := List.length_ofFn
  dsimp only [Function.comp_def]
  rw [heq]
  dsimp only [xorWords]
  have hmap := BitString.uniformList_map_zipWith_xor r
  rw [hrlen] at hmap
  rw [← PMF.bind_map, hmap]

theorem xorToyFamily_rerandPrivacy :
    ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A k => ProbComp.eval (xorToyFamily.rerandWordExperiment k (A k) true))
        (fun A k => ProbComp.eval (xorToyFamily.rerandWordExperiment k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Bool encBool) (encSilentOption encWordRerandView)
          encBool encσ) := by
  intro σ encσ A _
  have hzero : ∀ k,
      Game.advantage (ProbComp.eval (xorToyFamily.rerandWordExperiment k (A k) true))
        (ProbComp.eval (xorToyFamily.rerandWordExperiment k (A k) false)) = 0 := by
    intro k
    have hev : ProbComp.eval (xorToyFamily.rerandWordExperiment k (A k) true) =
        ProbComp.eval (xorToyFamily.rerandWordExperiment k (A k) false) := by
      simp only [WordRerandomizableGarbling.rerandWordExperiment, ProbComp.eval_bind]
      refine congrArg _ (funext fun p => ?_)
      split_ifs with hv
      · simp only [ProbComp.eval_bind, xorToy_rerandWordView_eq k p.1 hv]
      · rfl
    rw [hev, Game.advantage_self]
  simp [hzero, negligible_zero]

theorem xorToyFamily_explainGbSecure :
    ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A k => ProbComp.eval (xorToyFamily.explainGbWordExperiment xorToyRC k (A k) true))
        (fun A k => ProbComp.eval (xorToyFamily.explainGbWordExperiment xorToyRC k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Bool encBool) (encSilentOption encWordExplainGbView)
          encBool encσ) :=
  xorToyFamily.explainGbSecure_of_rerandPrivacy encBool xorToyRC xorToyInvertible
    xorToyFamily_isEfficient xorToyFamily_rerandPrivacy

theorem xorToyFamily_explainRerandSecure :
    ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A k => ProbComp.eval (xorToyFamily.explainRerandWordExperiment xorToyRC k (A k) true))
        (fun A k => ProbComp.eval (xorToyFamily.explainRerandWordExperiment xorToyRC k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Bool encBool)
          (encSilentOption encWordExplainRerandView) encBool encσ) :=
  xorToyFamily.explainRerandSecure_of_rerandPrivacy encBool xorToyRC xorToyInvertible
    xorToyFamily_isEfficient
    (xorWords_poly.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      |>.prod ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
      |>.comp (ComputableInPolyTime.snd _ _))
    (fun _ _ p q L _ _ _ => (xorWords_assoc L p q).symm)
    xorToyFamily_rerandPrivacy

-- Direct PPT certificates on finite `toFinite` slices for all three explainability reductions
-- (using single-stage PPT distinguishers and unfolding the exposed `encFiniteRerandView`).
example {σ : Type} {encσ : σ ↪ List Bool}
    {D₁ : ℕ → σ → WordExplainGbView → ProbComp Bool}
    {D₂ : ℕ → σ → WordExplainRerandView → ProbComp Bool}
    (hD₁ : IsPPTOn (encProd encUnary (encProd encσ encWordExplainGbView)) encBool
      (fun p => D₁ p.1 p.2.1 p.2.2))
    (hD₂ : IsPPTOn (encProd encUnary (encProd encσ encWordExplainRerandView)) encBool
      (fun p => D₂ p.1 p.2.1 p.2.2)) :
    IsPPTOn (xorToyFamily.encFiniteRerandView encBool encσ) encBool
        (fun ⟨k, f, st, v⟩ => (xorToyFamily.toFinite k f).explainGbReduction ()
          (fun view => D₁ k st (xorToyFamily.toWordExplainGbView view)) v) ∧
      IsPPTOn (xorToyFamily.encFiniteRerandView encBool encσ) encBool
        (fun ⟨k, f, st, v⟩ => (xorToyFamily.toFinite k f).explainRerandReductionLeft
          (xorToyFamily.toFiniteInvertible xorToyInvertible k f) ()
          (fun view => D₂ k st (xorToyFamily.toWordExplainRerandView view)) v) ∧
      IsPPTOn (xorToyFamily.encFiniteRerandView encBool encσ) encBool
        (fun ⟨k, f, st, v⟩ => (xorToyFamily.toFinite k f).explainRerandReductionRight ()
          (fun view => D₂ k st (xorToyFamily.toWordExplainRerandView view)) v) :=
  ⟨xorToyFamily.isPPTOn_explainGbReduction xorToyFamily_isEfficient hD₁,
    xorToyFamily.isPPTOn_explainRerandReductionLeft xorToyRC xorToyInvertible
      xorToyFamily_isEfficient
      (xorWords_poly.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
        |>.prod ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
        |>.comp (ComputableInPolyTime.snd _ _)) hD₂,
    xorToyFamily.isPPTOn_explainRerandReductionRight xorToyFamily_isEfficient hD₂⟩

example {σ : Type} (encσ : σ ↪ List Bool) (k : ℕ) (f : Bool) (st : σ)
    (v : (xorToyFamily.toFinite k f).RerandView) :
    xorToyFamily.encFiniteRerandView encBool encσ ⟨k, f, st, v⟩ =
      encProd encUnary (encProd encBool (encProd encσ encWordRerandView))
        (k, f, st, xorToyFamily.toWordRerandView v) :=
  rfl

/-! ### External-module projection witnesses for `toFiniteRC` and `toFiniteInvertible` -/

example {Fn : Type} (W : WordRerandomizableGarbling Fn) (rc : W.RandomnessComposition)
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn)
    (r : BitString (W.coinLen k f)) (r₁ r₂ : BitString (W.rerandCoinLen k f)) :
    (W.toFiniteRC rc k f).explainGb r r₁ =
        BitString.ofList (W.coinLen k f) (rc.explainGb k f (List.ofFn r) (List.ofFn r₁)) ∧
      (W.toFiniteRC rc k f).explainRerand r₁ r₂ =
        BitString.ofList (W.rerandCoinLen k f)
          (rc.explainRerand k f (List.ofFn r₁) (List.ofFn r₂)) ∧
      (W.toFiniteInvertible hinv k f).unexplainGb r r₁ =
        BitString.ofList (W.coinLen k f) (hinv.unexplainGb k f (List.ofFn r) (List.ofFn r₁)) ∧
      (W.toFiniteInvertible hinv k f).invRerand r₁ =
        BitString.ofList (W.rerandCoinLen k f) (hinv.invRerand k f (List.ofFn r₁)) := by
  simp only [WordRerandomizableGarbling.toFiniteRC_explainGb,
    WordRerandomizableGarbling.toFiniteRC_explainRerand,
    WordRerandomizableGarbling.toFiniteInvertible_unexplainGb,
    WordRerandomizableGarbling.toFiniteInvertible_invRerand]
  exact ⟨rfl, rfl, rfl, rfl⟩

example (k : ℕ) (f : Bool) (r : BitString (xorToyFamily.coinLen k f))
    (r' : BitString (xorToyFamily.rerandCoinLen k f)) :
    (xorToyFamily.toFiniteInvertible xorToyInvertible k f).unexplainGb r r' =
        BitString.ofList (k + 1) (xorWords (List.ofFn r) (List.ofFn r')) ∧
      (xorToyFamily.toFiniteInvertible xorToyInvertible k f).invRerand r' = r' := by
  simp only [WordRerandomizableGarbling.toFiniteInvertible_unexplainGb,
    WordRerandomizableGarbling.toFiniteInvertible_invRerand]
  exact ⟨rfl, BitString.ofList_ofFn r'⟩

example {Fn : Type} (W : WordRerandomizableGarbling Fn) (rc : W.RandomnessComposition)
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn)
    (v : (W.toFinite k f).RerandView) (s : (W.toFinite k f).RerandCoins) :
    List.ofFn ((W.toFiniteInvertible hinv k f).unexplainGb v.coins s) =
      hinv.unexplainGb k f (List.ofFn v.coins) (List.ofFn s) := by
  dsimp only [WordRerandomizableGarbling.toFinite] at v s ⊢
  rw [WordRerandomizableGarbling.toFiniteInvertible_unexplainGb]
  exact BitString.ofFn_ofList (hinv.unexplainGb_length k f (List.ofFn v.coins) (List.ofFn s)
    List.length_ofFn List.length_ofFn)

/-! ### Negative nonvacuity tests on a leaky rerandomizable family -/

/-- A word-level family that is correct, efficient, and has invertible randomness composition,
but whose `rerand` leaks by returning the base circuit unchanged and outputting an all-zero
permutation. -/
def leakyRerandFamily : WordRerandomizableGarbling Unit where
  inLen _ := 1
  coinLen k _ := k + 1
  rerandCoinLen k _ := k + 1
  ValidGC k _ gc := gc.length = k + 1
  ValidLabel k _ L := L.length = k + 1
  ValidPerm k _ π := π.length = k + 1
  evalFn _ x := [x.headD false]
  gb k _ r := (r, [(r, xorWords r (xorDelta k))])
  rerand k gc _ := (gc, [List.replicate (k + 1) false])
  act _ π L := xorWords L π
  comp _ p q := xorWords p q
  evaluate _ gc Ls := [Bool.xor ((Ls.headD []).headD false) (gc.headD false)]
  validGC_gb _ _ _ hr := hr
  labels_length_gb _ _ _ _ := rfl
  validLabel_gb k _ r hr p hp := by
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨hr, by simp [xorWords_length, xorDelta_length, hr]⟩
  validGC_rerand _ _ _ _ hgc _ := hgc
  perm_length_rerand _ _ _ _ _ _ := rfl
  validPerm_rerand k _ _ _ _ _ π hπ := by
    simp only [List.mem_singleton] at hπ
    subst hπ
    simp
  validLabel_act k _ π L hπ hL := by
    simp [xorWords_length, hL, hπ]
  validPerm_comp k _ p q hp hq := by
    simp [xorWords_length, hp, hq]

/-- Trivial randomness composition for `leakyRerandFamily`. -/
def leakyRC : leakyRerandFamily.RandomnessComposition where
  explainGb _ _ r _ := r
  explainRerand _ _ r₁ _ := r₁
  explainGb_length _ _ _ _ hr _ := hr
  explainRerand_length _ _ _ _ hr₁ _ := hr₁
  gb_explainGb_circuit _ _ _ _ _ _ := rfl
  gb_explainGb_labels k _ r _ hr _ := by
    dsimp [leakyRerandFamily, WordRerandomizableGarbling.permEncodingWords] at hr ⊢
    simp only [List.map_cons, List.map_nil]
    rw [xorWords_replicate_false hr,
      xorWords_replicate_false (by simp [xorWords_length, xorDelta_length, hr])]
  rerand_explainRerand_circuit _ _ _ _ _ _ _ _ := rfl
  rerand_explainRerand_perm k _ _ _ _ _ _ _ := by
    dsimp [leakyRerandFamily]
    congr 1
    exact (xorWords_replicate_false (by simp)).symm

/-- Trivial inverse data for `leakyRC` on `leakyRerandFamily`. -/
def leakyInvertible : leakyRerandFamily.WordInvertible leakyRC where
  unexplainGb _ _ r _ := r
  unexplainGb_length _ _ _ _ hr _ := hr
  unexplainGb_explainGb _ _ _ _ _ _ := rfl
  explainGb_unexplainGb _ _ _ _ _ _ := rfl
  explainRerand_inj _ _ _ _ _ _ _ _ h := h
  invRerand _ _ r' := r'
  invRerand_length _ _ _ h := h
  invRerand_inj _ _ _ _ _ _ h := h
  rerand_invRerand _ _ _ _ _ _ := rfl
  act_invRerand k _ _ _ i L _ _ hL := by
    dsimp [leakyRerandFamily]
    fin_cases i
    change xorWords (xorWords L (List.replicate (k + 1) false))
      (List.replicate (k + 1) false) = L
    rw [xorWords_replicate_false hL, xorWords_replicate_false hL]

/-- Explicit uniform strict-PPT adversary breaking rerandomization privacy of `leakyRerandFamily`
with advantage `1 / 2`. -/
def leakyRerandDistinguisher :
    ℕ → TwoStage Unit (Query Unit) (Option WordRerandView) Bool Unit :=
  fun _ =>
    { choose := fun _ => pure ({ fn := (), input := [false] }, ())
      guess := fun _ opt =>
        pure (opt.elim false fun v => v.circuit.headD false == v.coins.headD false) }

theorem isPPT_leakyRerandDistinguisher :
    TwoStage.IsPPT encUnit (encQuery Unit encUnit) (encSilentOption encWordRerandView)
      encBool encUnit leakyRerandDistinguisher where
  choose := by
    dsimp only [leakyRerandDistinguisher]
    ppt
  guess := by
    dsimp only [leakyRerandDistinguisher]
    let EIn := encProd encUnary (encProd encUnit (encSilentOption encWordRerandView))
    have hOpt : ComputableInPolyTime
        (fun x : ℕ × Unit × Option WordRerandView => x.2.2) EIn
        (encSilentOption encWordRerandView) := by fun_prop
    have hNone : IsPPTOn EIn encBool (fun _ => pure false) := by ppt
    let onSome : ℕ × Unit × Option WordRerandView → WordRerandView → ProbComp Bool :=
      fun _ v => pure (v.circuit.headD false == v.coins.headD false)
    have hDet : ComputableInPolyTime (fun p : (ℕ × Unit × Option WordRerandView) × WordRerandView =>
        p.2.circuit.headD false == p.2.coins.headD false)
        (encProd EIn encWordRerandView) encBool := by
      let hc : ComputableInPolyTime
          (fun p : (ℕ × Unit × Option WordRerandView) × WordRerandView => p.2.circuit.headD false)
          (encProd EIn encWordRerandView) encBool :=
        bitsHeadD_poly.comp (by fun_prop)
      let hr : ComputableInPolyTime
          (fun p : (ℕ × Unit × Option WordRerandView) × WordRerandView => p.2.coins.headD false)
          (encProd EIn encWordRerandView) encBool :=
        bitsHeadD_poly.comp (by fun_prop)
      exact ComputableInPolyTime.beq hc hr
    have hSome : IsPPTOn (encProd EIn encWordRerandView) encBool (fun p => onSome p.1 p.2) := by
      dsimp only [onSome]
      ppt
    refine (IsPPTOn.optionElim hOpt hNone hSome).congr fun x => ?_
    rcases x with ⟨_, _, _ | _⟩ <;> rfl

/-- Explicit uniform strict-PPT adversary breaking explainable garbling of `leakyRerandFamily`
with advantage `1 / 2`. -/
def leakyExplainGbDistinguisher :
    ℕ → TwoStage Unit (Query Unit) (Option WordExplainGbView) Bool Unit :=
  fun _ =>
    { choose := fun _ => pure ({ fn := (), input := [false] }, ())
      guess := fun _ opt =>
        pure (opt.elim false fun v => v.base.headD false == v.candidate.headD false) }

theorem isPPT_leakyExplainGbDistinguisher :
    TwoStage.IsPPT encUnit (encQuery Unit encUnit) (encSilentOption encWordExplainGbView)
      encBool encUnit leakyExplainGbDistinguisher where
  choose := by
    dsimp only [leakyExplainGbDistinguisher]
    ppt
  guess := by
    dsimp only [leakyExplainGbDistinguisher]
    let EIn := encProd encUnary (encProd encUnit (encSilentOption encWordExplainGbView))
    have hOpt : ComputableInPolyTime
        (fun x : ℕ × Unit × Option WordExplainGbView => x.2.2) EIn
        (encSilentOption encWordExplainGbView) := by fun_prop
    have hNone : IsPPTOn EIn encBool (fun _ => pure false) := by ppt
    let onSome : ℕ × Unit × Option WordExplainGbView → WordExplainGbView → ProbComp Bool :=
      fun _ v => pure (v.base.headD false == v.candidate.headD false)
    have hDet :
        ComputableInPolyTime (fun p : (ℕ × Unit × Option WordExplainGbView) × WordExplainGbView =>
          p.2.base.headD false == p.2.candidate.headD false)
          (encProd EIn encWordExplainGbView) encBool := by
      let hb : ComputableInPolyTime
          (fun p : (ℕ × Unit × Option WordExplainGbView) × WordExplainGbView =>
            p.2.base.headD false)
          (encProd EIn encWordExplainGbView) encBool :=
        bitsHeadD_poly.comp (by fun_prop)
      let hc : ComputableInPolyTime
          (fun p : (ℕ × Unit × Option WordExplainGbView) × WordExplainGbView =>
            p.2.candidate.headD false)
          (encProd EIn encWordExplainGbView) encBool :=
        bitsHeadD_poly.comp (by fun_prop)
      exact ComputableInPolyTime.beq hb hc
    have hSome : IsPPTOn (encProd EIn encWordExplainGbView) encBool (fun p => onSome p.1 p.2) := by
      dsimp only [onSome]
      ppt
    refine (IsPPTOn.optionElim hOpt hNone hSome).congr fun x => ?_
    rcases x with ⟨_, _, _ | _⟩ <;> rfl

private theorem uniformList_headD_beq_eq_half (n : ℕ) (b0 : Bool) :
    ((BitString.uniformList (n + 1)).bind fun s =>
      PMF.pure (s.headD false == b0)) true = (1 / 2 : ENNReal) := by
  let flipHead : BitString (n + 1) → BitString (n + 1) :=
    fun f i => if i = 0 then !(f 0) else f i
  have hflipInv : Function.Involutive flipHead := by
    intro f
    ext i
    dsimp [flipHead]
    split_ifs with h <;> simp [h]
  let e : BitString (n + 1) ≃ BitString (n + 1) :=
    { toFun := flipHead
      invFun := flipHead
      left_inv := hflipInv
      right_inv := hflipInv }
  have hequiv :
      ((BitString.uniformList (n + 1)).bind fun s => PMF.pure (s.headD false == b0)) =
        ((BitString.uniformList (n + 1)).bind fun s =>
          PMF.pure (!(s.headD false == b0))) := by
    have hu : (BitString.uniformList (n + 1)).map
        (fun s => s.headD false == b0) =
        (BitString.uniformList (n + 1)).map (fun s => !(s.headD false == b0)) := by
      calc (BitString.uniformList (n + 1)).map (fun s => s.headD false == b0)
          = (PMF.uniformOfFintype (BitString (n + 1))).map
              ((fun s => s.headD false == b0) ∘ List.ofFn) := by
            rw [BitString.uniformList, PMF.map_comp]
        _ = ((PMF.uniformOfFintype (BitString (n + 1))).map e).map
              ((fun s => s.headD false == b0) ∘ List.ofFn) := by
            rw [Probability.PMF.uniformOfFintype_map_equiv]
        _ = (PMF.uniformOfFintype (BitString (n + 1))).map
              (((fun s => s.headD false == b0) ∘ List.ofFn) ∘ e) := by
            rw [PMF.map_comp]
        _ = (BitString.uniformList (n + 1)).map (fun s => !(s.headD false == b0)) := by
            rw [BitString.uniformList, PMF.map_comp]
            congr 1
            funext f
            simp only [Function.comp_def, List.ofFn_succ, List.headD_cons]
            change (flipHead f 0 == b0) = !(f 0 == b0)
            dsimp [flipHead]
            cases f 0 <;> cases b0 <;> rfl
    simpa only [PMF.map, Function.comp_def] using hu
  have htrue :
      ((BitString.uniformList (n + 1)).bind fun s => PMF.pure (s.headD false == b0)) true =
        ((BitString.uniformList (n + 1)).bind fun s =>
          PMF.pure (s.headD false == b0)) false := by
    calc _ = ((BitString.uniformList (n + 1)).bind fun s =>
              PMF.pure (!(s.headD false == b0))) true :=
            congrFun (congrArg DFunLike.coe hequiv) true
      _ = _ := by
          simp only [PMF.bind_apply]
          refine tsum_congr fun s => ?_
          cases s.headD false == b0 <;> simp
  have hsum :
      ((BitString.uniformList (n + 1)).bind fun s => PMF.pure (s.headD false == b0)) true +
        ((BitString.uniformList (n + 1)).bind fun s =>
          PMF.pure (s.headD false == b0)) false = 1 := by
    have htot := PMF.tsum_coe
      ((BitString.uniformList (n + 1)).bind fun s => PMF.pure (s.headD false == b0))
    simpa [tsum_bool, add_comm] using htot
  rw [← htrue] at hsum
  have hhalf :
      (2 : ENNReal) * ((BitString.uniformList (n + 1)).bind fun s =>
        PMF.pure (s.headD false == b0)) true = 1 := by
    rwa [two_mul]
  calc ((BitString.uniformList (n + 1)).bind fun s => PMF.pure (s.headD false == b0)) true
      = ((2 : ENNReal)⁻¹ * 2) * ((BitString.uniformList (n + 1)).bind fun s =>
          PMF.pure (s.headD false == b0)) true := by
        rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ENNReal)⁻¹ * 1 := by rw [mul_assoc, hhalf]
    _ = 1 / 2 := by simp [one_div]

theorem leakyRerand_advantage_eq (k : ℕ) :
    Game.advantage
        (ProbComp.eval
          (leakyRerandFamily.rerandWordExperiment k (leakyRerandDistinguisher k) true))
        (ProbComp.eval
          (leakyRerandFamily.rerandWordExperiment k (leakyRerandDistinguisher k) false)) =
      1 / 2 := by
  have h1 :
      Game.succProbability
          (ProbComp.eval
            (leakyRerandFamily.rerandWordExperiment k (leakyRerandDistinguisher k) true)) =
        1 := by
    dsimp only [WordRerandomizableGarbling.rerandWordExperiment,
      WordRerandomizableGarbling.rerandWordView, leakyRerandDistinguisher, leakyRerandFamily]
    simp only [Game.succProbability, List.length_singleton, ↓reduceIte, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, Option.elim,
      beq_self_eq_true]
    simp
  have h2 :
      Game.succProbability
          (ProbComp.eval
            (leakyRerandFamily.rerandWordExperiment k (leakyRerandDistinguisher k) false)) =
        1 / 2 := by
    dsimp only [WordRerandomizableGarbling.rerandWordExperiment,
      WordRerandomizableGarbling.rerandWordView, leakyRerandDistinguisher, leakyRerandFamily]
    simp only [Game.succProbability, List.length_singleton, ↓reduceIte, Bool.false_eq_true,
      bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      Option.elim]
    have hinner :
        ∀ r : List Bool,
          ((BitString.uniformList (k + 1)).bind fun s =>
            PMF.pure (s.headD false == r.headD false)) true = (1 / 2 : ENNReal) :=
      fun r => uniformList_headD_beq_eq_half k (r.headD false)
    rw [PMF.bind_apply]
    simp only [hinner]
    have htsum : (∑' r : List Bool, BitString.uniformList (k + 1) r * (1 / 2 : ENNReal)) =
        1 / 2 := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [htsum]
    simp [one_div, ENNReal.toNNReal_ofNat]
  apply NNReal.eq
  rw [Game.coe_advantage, h1, h2]
  norm_num

theorem leakyRerand_not_indistinguishable :
    ¬ Game.Indistinguishable
        (fun A k => ProbComp.eval (leakyRerandFamily.rerandWordExperiment k (A k) true))
        (fun A k => ProbComp.eval (leakyRerandFamily.rerandWordExperiment k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Unit encUnit) (encSilentOption encWordRerandView)
          encBool encUnit) := by
  intro h
  have hneg := h leakyRerandDistinguisher isPPT_leakyRerandDistinguisher
  simp_rw [leakyRerand_advantage_eq] at hneg
  exact not_negligible_const (by norm_num) hneg

theorem leakyExplainGb_advantage_eq (k : ℕ) :
    Game.advantage
        (ProbComp.eval
          (leakyRerandFamily.explainGbWordExperiment leakyRC k
            (leakyExplainGbDistinguisher k) true))
        (ProbComp.eval
          (leakyRerandFamily.explainGbWordExperiment leakyRC k (leakyExplainGbDistinguisher k)
            false)) =
      1 / 2 := by
  have h1 :
      Game.succProbability
          (ProbComp.eval (leakyRerandFamily.explainGbWordExperiment leakyRC k
            (leakyExplainGbDistinguisher k) true)) = 1 := by
    dsimp only [WordRerandomizableGarbling.explainGbWordExperiment,
      WordRerandomizableGarbling.explainGbWordView, leakyExplainGbDistinguisher, leakyRerandFamily,
      leakyRC]
    simp only [Game.succProbability, List.length_singleton, ↓reduceIte, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, Option.elim,
      beq_self_eq_true]
    simp
  have h2 :
      Game.succProbability
          (ProbComp.eval (leakyRerandFamily.explainGbWordExperiment leakyRC k
            (leakyExplainGbDistinguisher k) false)) = 1 / 2 := by
    dsimp only [WordRerandomizableGarbling.explainGbWordExperiment,
      WordRerandomizableGarbling.explainGbWordView, leakyExplainGbDistinguisher, leakyRerandFamily]
    simp only [Game.succProbability, List.length_singleton, ↓reduceIte, Bool.false_eq_true,
      bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      Option.elim]
    have hinner :
        ∀ r : List Bool,
          ((BitString.uniformList (k + 1)).bind fun s =>
            PMF.pure (r.headD false == s.headD false)) true = (1 / 2 : ENNReal) := by
      intro r
      simpa only [Bool.beq_comm] using uniformList_headD_beq_eq_half k (r.headD false)
    rw [PMF.bind_apply]
    simp only [hinner]
    have htsum : (∑' r : List Bool, BitString.uniformList (k + 1) r * (1 / 2 : ENNReal)) =
        1 / 2 := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [htsum]
    simp [one_div, ENNReal.toNNReal_ofNat]
  apply NNReal.eq
  rw [Game.coe_advantage, h1, h2]
  norm_num

theorem leakyExplainGb_reduction_advantage_eq (k : ℕ) :
    Game.advantage
        (ProbComp.eval (leakyRerandFamily.rerandWordExperiment k
          (leakyRerandFamily.explainGbReductionWord leakyExplainGbDistinguisher k) true))
        (ProbComp.eval (leakyRerandFamily.rerandWordExperiment k
          (leakyRerandFamily.explainGbReductionWord leakyExplainGbDistinguisher k) false)) =
      1 / 2 := by
  have hL :
      ProbComp.eval (leakyRerandFamily.rerandWordExperiment k
          (leakyRerandFamily.explainGbReductionWord leakyExplainGbDistinguisher k) true) =
        ProbComp.eval (leakyRerandFamily.explainGbWordExperiment leakyRC k
          (leakyExplainGbDistinguisher k) true) := by
    rw [leakyRerandFamily.eval_rerandWordExperiment_explainGbReductionWord]
    dsimp only [WordRerandomizableGarbling.explainGbWordExperiment,
      WordRerandomizableGarbling.explainGbWordView,
      RerandomizableGarbling.rerandRealExperiment, RerandomizableGarbling.rerandRealView,
      RerandomizableGarbling.explainGbReduction, WordRerandomizableGarbling.toFinite,
      WordRerandomizableGarbling.toWordExplainGbView, leakyRerandFamily, leakyRC,
      leakyExplainGbDistinguisher]
    simp only [List.length_singleton, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, BitString.eval_sampleList, BitString.uniformList, bind_assoc,
      pure_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, Option.elim, beq_self_eq_true]
  have hR :
      ProbComp.eval (leakyRerandFamily.rerandWordExperiment k
          (leakyRerandFamily.explainGbReductionWord leakyExplainGbDistinguisher k) false) =
        ProbComp.eval (leakyRerandFamily.explainGbWordExperiment leakyRC k
          (leakyExplainGbDistinguisher k) false) := by
    rw [leakyRerandFamily.eval_rerandWordExperiment_explainGbReductionWord]
    dsimp only [WordRerandomizableGarbling.explainGbWordExperiment,
      WordRerandomizableGarbling.explainGbWordView,
      RerandomizableGarbling.rerandIdealExperiment, RerandomizableGarbling.rerandIdealView,
      RerandomizableGarbling.explainGbReduction, WordRerandomizableGarbling.toFinite,
      WordRerandomizableGarbling.toWordExplainGbView, leakyRerandFamily,
      leakyExplainGbDistinguisher]
    simp only [List.length_singleton, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_uniform, BitString.eval_sampleList, BitString.uniformList,
      bind_assoc, pure_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, Option.elim]
    refine congrArg _ (funext fun r => congrArg _ (funext fun s => congrArg PMF.pure ?_))
    exact Bool.beq_comm
  rw [hL, hR]
  exact leakyExplainGb_advantage_eq k

end CslibFrontierTests.Crypto.RerandomizableGarblingAsymptotic

end

/-! ## Rerandomizable garbling: checked instances

A one-input toy scheme over `ZMod 3` computing `f xor x₀`: garbling with coins `r` puts the
labels `r` and `r + 1` on the input wire and publishes `[f] - r`; rerandomizing with coins `r'`
shifts the circuit by `-r'` and every label by `r'`. It is correct, satisfies randomness
composition with additive explanations, carries the inverse data of
`RandomnessComposition.Invertible`, and its label action respects composition, so the hypotheses
of both reductions are satisfiable. Its explanation maps are bijective in the second argument,
so rerandomization privacy and fixed-coin explainability hold with zero error. -/

namespace CslibFrontierTests.RerandomizableGarbling

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Crypto.Garbling.RerandomizableGarbling

/-- The toy scheme. The garbled circuit `[f] - r` together with the label `r + x₀` determines
`f xor x₀`, and nothing else is published. -/
abbrev toy : RerandomizableGarbling Bool 1 where
  GC := ZMod 3
  Label := ZMod 3
  Perm := ZMod 3
  Coins := ZMod 3
  RerandCoins := ZMod 3
  Out := Bool
  evalFn f x := xor f (x 0)
  garble f r := { circuit := (if f then 1 else 0) - r, labels := fun _ => (r, r + 1) }
  rerand gc r' := { circuit := gc - r', perm := fun _ => r' }
  act p L := L + p
  comp p q := p + q
  evaluate gc X := decide (gc + X 0 = 1)

-- Fresh garblings are correct, by computation.
example : toy.Correct := by
  intro f x r
  revert f x r
  decide

/-- Additive explanations. -/
noncomputable def toyRC : toy.RandomnessComposition where
  explainGb r r' := r + r'
  explainRerand r₁ r₂ := r₁ + r₂
  garble_explainGb f r r' := by
    refine Garbled.ext ?_ (funext fun _ => Prod.ext ?_ ?_) <;>
      simp only [rerandGarbled, permEncoding] <;> ring
  rerand_explainRerand f r r₁ r₂ := by
    refine Rerandomized.ext ?_ rfl
    simp only [rerandTwice]
    ring

-- Rerandomized garblings are correct, from randomness composition.
example : toy.RerandCorrect :=
  rerandCorrect_of_correct toyRC (by intro f x r; revert f x r; decide)

/-- The inverse data: subtract the explanation, and undo rerandomization by negating its coins. -/
noncomputable def toyInvertible : toyRC.Invertible where
  unexplainGb r r' := r - r'
  unexplainGb_explainGb r r' := add_sub_cancel_right r r'
  explainGb_unexplainGb r r' := sub_add_cancel r r'
  explainRerand_bijective r₂ := (Equiv.addRight r₂).bijective
  invRerand := Equiv.neg (ZMod 3)
  rerand_invRerand gc r' := by
    change gc - r' - -r' = gc
    ring
  act_invRerand gc r' i L := by
    change L + r' + -r' = L
    ring

-- The label action respects composition.
example (p q L : ZMod 3) : toy.act (toy.comp p q) L = toy.act q (toy.act p L) := by
  change L + (p + q) = L + p + q
  ring

-- Both reductions apply to the toy scheme.
example (f : Bool) (x : Fin 1 → Bool)
    (D : toy.ExplainGbView → ProbComp Bool) :
    Game.advantage (ProbComp.eval (toy.explainGbRealExperiment toyRC f x D))
        (ProbComp.eval (toy.explainGbIdealExperiment f x D)) =
      Game.advantage (ProbComp.eval (toy.rerandRealExperiment f x (toy.explainGbReduction f D)))
        (ProbComp.eval (toy.rerandIdealExperiment f x (toy.explainGbReduction f D))) :=
  explainGbAdvantage_eq toyRC toyInvertible f x D

example (f : Bool) (x : Fin 1 → Bool)
    (D : toy.ExplainRerandView → ProbComp Bool) :
    Game.advantage (ProbComp.eval (toy.explainRerandRealExperiment toyRC f x D))
        (ProbComp.eval (toy.explainRerandIdealExperiment f x D)) ≤
      Game.advantage
          (ProbComp.eval (toy.rerandRealExperiment f x
            (toy.explainRerandReductionLeft toyInvertible f D)))
          (ProbComp.eval (toy.rerandIdealExperiment f x
            (toy.explainRerandReductionLeft toyInvertible f D))) +
        Game.advantage
          (ProbComp.eval (toy.rerandRealExperiment f x (toy.explainRerandReductionRight f D)))
          (ProbComp.eval (toy.rerandIdealExperiment f x (toy.explainRerandReductionRight f D))) :=
  explainRerandAdvantage_le toyRC toyInvertible
    (fun p q L => show L + (p + q) = L + p + q by ring) f x D

-- Rerandomization privacy holds with zero error.
example (f : Bool) (x : Fin 1 → Bool) :
    ProbComp.eval (toy.rerandRealView f x) = ProbComp.eval (toy.rerandIdealView f x) :=
  eval_rerandRealView toyRC (fun r => (Equiv.addLeft r).bijective) f x

-- Fixed-coin explainability holds with zero error.
example (f : Bool) (x : Fin 1 → Bool) (r r₁ : ZMod 3) :
    ProbComp.eval (toy.explainGbFixedRealView toyRC f x r) =
        ProbComp.eval (toy.explainGbFixedIdealView f x r) ∧
      ProbComp.eval (toy.explainRerandFixedRealView toyRC f x r r₁) =
        ProbComp.eval (toy.explainRerandFixedIdealView f x r r₁) :=
  ⟨eval_explainGbFixedRealView toyRC f x r (Equiv.addLeft r).bijective,
    eval_explainRerandFixedRealView toyRC f x r r₁ (Equiv.addLeft r₁).bijective⟩

end CslibFrontierTests.RerandomizableGarbling
