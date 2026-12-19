/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Front-end polynomial-time certificates for Tal `#FormulaSAT` stages

Native `MultiTapeTM` `ComputableInPolyTime` certificates for the Tal `#FormulaSAT` parameter
schedule (`talM`), `FormulaToken → NnfTok` translation (`formulaTokensToNnf`), NNF token
operations (`leafCountToks`, `simplifyNnfToks`, `talGuardBool`), small-subformula canonicalizer
(`buildMinNnfTable`), macro-tree decomposition, integer conditional-expectation chooser
(`chooseFreeSet`), and cross-submodule stage-step helpers under `PolyCompile.Internal` consumed by
`PolyCompile.Streaming`.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Finset Function
open scoped BigOperators

private enc_structure encSpineState : SpineState where
  done : encBool,
  isBranch : encBool,
  isOr : encBool,
  ctxL : encNnfToks,
  ctxR : encNnfToks,
  cur : encNnfToks,
  u1 : encNnfToks,
  u2 : encNnfToks

private abbrev encDec : List (ℕ × Bool) ↪ List Bool := encList (encProd encNat encBool)

private enc_structure encChooseFreeState : ChooseFreeState where
  dec : encDec,
  freeCount : encUnary,
  rem : encUnary

attribute [local irreducible] encNnfTok encMinNnfEntry encMacroTok encRoundEnv encFixParam
  encSpineState encChooseFreeState encNat encUnary

/-! ### Shared encoding-bound and parameter helpers -/

namespace PolyCompile.Internal

/-- Joint list-length and per-element encoded-length bound `≤ M`. -/
abbrev ListEncBounded {α : Type} (enc : α ↪ List Bool) (M : ℕ) (l : List α) : Prop :=
  l.length ≤ M ∧ ∀ a ∈ l, (enc a).length ≤ M

/-- Derive `ListEncBounded enc M l` from `(encList enc l).length ≤ M`. -/
theorem listEncBounded_of_length_le {α : Type} {enc : α ↪ List Bool} {M : ℕ} {l : List α}
    (h : (encList enc l).length ≤ M) : ListEncBounded enc M l :=
  ⟨(SizedListEncoding.length_le (encA := enc) (encL := encList enc) l).trans h,
   fun a ha =>
     (SizedListEncoding.length_elem_le (encA := enc) (encL := encList enc) l a ha).trans h⟩

/-- Re-encode a `ListEncBounded` list within `M * (2 * M + 1)` bits. -/
theorem ListEncBounded.enc_length_le {α : Type} {enc : α ↪ List Bool} {M : ℕ} {l : List α}
    (h : ListEncBounded enc M l) : (encList enc l).length ≤ M * (2 * M + 1) :=
  length_encList_le_mul enc h.1 h.2

/-- Dropping the head preserves `ListEncBounded`. -/
theorem ListEncBounded.tail {α : Type} {enc : α ↪ List Bool} {M : ℕ}
    {v : α} {vs : List α} (h : ListEncBounded enc M (v :: vs)) : ListEncBounded enc M vs :=
  ⟨Nat.le_of_succ_le h.1, fun u hu => h.2 u (List.mem_cons_of_mem _ hu)⟩

end PolyCompile.Internal

open PolyCompile.Internal

private theorem polyBounded_enc {α : Type*} (enc : α ↪ List Bool) (bound : ℕ → ℕ)
    (hb : PolynomiallyBounded bound) :
    PolyBounded (fun x : α => (enc x).length) (fun x => bound (enc x).length) :=
  PolyBounded.of_polynomiallyBounded (fun x => (enc x).length) hb

private theorem two_mul_talK_le (n : ℕ) : 2 * talK n ≤ n + 4 := by
  have := two_pow_two_mul_talK_le n
  have := @Nat.lt_two_pow_self (2 * talK n)
  omega

/-! ### Parameter schedule and NNF token engine -/

@[local fun_prop]
private theorem pt_talK : ComputableInPolyTime talK encUnary encUnary := by polytime [talK]

@[local fun_prop]
private theorem pt_talA : ComputableInPolyTime talA encUnary encUnary := by polytime [talA]

/-- Projecting `Formula.tokens` from `encDeMorganFormula` runs in polynomial time. -/
@[fun_prop]
theorem pt_encDeMorgan_toks :
    ComputableInPolyTime (fun x : Σ n, Formula signature n => x.2.tokens)
      encDeMorganFormula (encList encFormulaToken) :=
  (snd encUnary (encList encFormulaToken)).comp
    (sigmaView encUnary (encList encFormulaToken)
      (fun _ (F : Formula signature _) => F.tokens) fun _ _ => rfl)

/-- Polynomial-time certificate for `talM q` (`1 ≤ q`). -/
@[fun_prop]
theorem pt_talM (q : ℕ) (hq : 1 ≤ q) : ComputableInPolyTime (talM q) encUnary encUnary := by
  have _ : ComputableInPolyTime (Nat.nthRoot q) encUnary encUnary :=
    binary_to_unary_bounded (binary_nthRoot' (const q) unary_to_binary) id'
      (Nat.nthRoot_le_self (by omega))
  polytime [talM]

@[local fun_prop]
private theorem pt_negateNnfToks : ComputableInPolyTime negateNnfToks encNnfToks encNnfToks := by
  polytime [negateNnfToks, negateNnfTok]

private theorem pt_toNnfStep :
    ComputableInPolyTime (fun p : List (List NnfTok) × FormulaToken => toNnfStep p.1 p.2)
      (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks) := by
  have hb : ComputableInPolyTime (fun t => encFormulaToken t) encFormulaToken encBits :=
    of_eq fun _ => rfl
  have bit (k : ℕ) : ComputableInPolyTime (fun t => (encFormulaToken t)[k]?.getD false)
      encFormulaToken encBool := optionGetDWithInput (bitsGetElem? hb (const k)) (const false)
  have _ := bit 0
  have _ := bit 1
  have _ := bit 2
  have _ : ComputableInPolyTime
      (fun t => match t with | .input i => i | _ => 0) encFormulaToken encNat :=
    ((bool_and' (bool_not.comp (bit 0)) (bit 1)).ite
      (bitsDropWithInput hb (const 2)) (const [])).of_enc_eq fun t => by
      cases t with
      | input _ => simp [encFormulaToken, encBits_apply]
      | const b => cases b <;> simp [encFormulaToken, encNat_apply, encBits_apply]
      | not | and | or => simp [encFormulaToken, encNat_apply, encBits_apply]
  refine (by polytime : ComputableInPolyTime (fun p : List (List NnfTok) × FormulaToken =>
      if (encFormulaToken p.2)[0]?.getD false then
        if (encFormulaToken p.2)[1]?.getD false then
          if p.1.isEmpty || p.1.tail.isEmpty then p.1
          else (⟨if (encFormulaToken p.2)[2]?.getD false then 5 else 4, 0⟩ ::
            p.1.headD [] ++ p.1.tail.headD []) :: p.1.tail.tail
        else if p.1.isEmpty then p.1 else negateNnfToks (p.1.headD []) :: p.1.tail
      else if (encFormulaToken p.2)[1]?.getD false then
        [⟨1, match p.2 with | .input i => i | _ => 0⟩] :: p.1
      else [⟨if (encFormulaToken p.2)[2]?.getD false then 3 else 2, 0⟩] :: p.1)
    (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks)).of_enc_eq fun ⟨stk, tok⟩ =>
      congrArg (encList encNnfToks) (by
        cases tok with
        | input _ => rfl
        | const b => cases b <;> rfl
        | not => cases stk <;> rfl
        | and | or => cases stk with | nil => rfl | cons _ r => cases r <;> rfl)

private theorem pt_foldl_nnfStack {α : Type} (encA : α ↪ List Bool)
    (step : List (List NnfTok) → α → List (List NnfTok))
    (hstep : ComputableInPolyTime (fun p : List (List NnfTok) × α => step p.1 p.2)
      (encProd (encList encNnfToks) encA) (encList encNnfToks))
    (hbounds : ∀ (l : List α) (B : ℕ), (∀ a ∈ l, (encA a).length ≤ B) →
      let res := l.foldl step []
      res.length ≤ l.length ∧ (res.map List.length).sum ≤ l.length ∧
      ∀ a ∈ res, ∀ t ∈ a, (encNnfTok t).length ≤ B + 11) :
    ComputableInPolyTime (fun toks : List α => (toks.reverse.foldl step []).headD [⟨2, 0⟩])
      (encList encA) encNnfToks := by
  refine listHeadDWithInput (foldl' (listReverse encA) (const []) hstep
    (B := fun toks => let L := (encList encA toks).length
      L * (2 * (L * (2 * (L + 11) + 1)) + 1))
    (polyBounded_enc (encList encA) (fun L => L * (2 * (L * (2 * (L + 11) + 1)) + 1))
      (by fun_prop))
    fun toks i _ => ?_) (const ([⟨2, 0⟩] : List NnfTok))
  have hL := listEncBounded_of_length_le (enc := encA) (le_refl (encList encA toks).length)
  obtain ⟨h1, h2, h3⟩ := hbounds (toks.reverse.take i) (encList encA toks).length fun a ha =>
    hL.2 a (List.mem_reverse.1 (List.mem_of_mem_take ha))
  have hti : (toks.reverse.take i).length ≤ (encList encA toks).length :=
    (List.length_take_le' _ _).trans (by rw [List.length_reverse]; exact hL.1)
  exact length_encList_le_mul encNnfToks (h1.trans hti) fun a ha =>
    length_encList_le_mul encNnfTok
      (((List.le_sum_of_mem (List.mem_map_of_mem ha)).trans h2).trans hti) (h3 a ha)

private theorem toNnfStep_bounds (l : List FormulaToken) {B : ℕ}
    (hl : ∀ f ∈ l, (encFormulaToken f).length ≤ B) :
    ∀ (stk : List (List NnfTok)),
      (∀ a ∈ stk, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B) →
      let res := l.foldl toNnfStep stk
      res.length ≤ stk.length + l.length ∧
      (res.map List.length).sum ≤ (stk.map List.length).sum + l.length ∧
      ∀ a ∈ res, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B := by
  let Step (s₁ s₂ : List (List NnfTok)) : Prop :=
    s₂.length ≤ s₁.length + 1 ∧ (s₂.map List.length).sum ≤ (s₁.map List.length).sum + 1 ∧
      ∀ a ∈ s₂, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B
  induction l with
  | nil => exact fun _ htok => ⟨le_rfl, le_rfl, htok⟩
  | cons f fs ih =>
    intro stk htok
    have hpush (t0 : NnfTok) (ht0 : t0.tag ≤ 5 ∧ t0.varIdx.size ≤ B) : Step stk ([t0] :: stk) :=
      ⟨le_rfl, by simp; omega, fun c hc t ht =>
        (List.mem_cons.1 hc).elim (fun h => (List.mem_singleton.1 (h ▸ ht)) ▸ ht0)
          fun hc' => htok c hc' t ht⟩
    have hstep : Step stk (toNnfStep stk f) := by
      have hf := hl f (List.mem_cons_self ..)
      cases f with
      | input v =>
        simp only [encFormulaToken, Function.Embedding.coeFn_mk, List.length_cons,
          encNat_apply, Nat.size_eq_bits_len] at hf
        exact hpush ⟨1, v⟩ ⟨by simp, by dsimp only; omega⟩
      | const b => cases b <;> exact hpush _ ⟨by decide, by simp⟩
      | not =>
        cases stk with
        | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
        | cons a rest =>
          refine ⟨by simp [toNnfStep], by simp [toNnfStep, negateNnfToks], fun c hc t ht => ?_⟩
          rcases List.mem_cons.1 hc with rfl | hc'
          · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
            obtain ⟨_, hv0⟩ := htok a (List.mem_cons_self ..) t₀ ht₀
            unfold negateNnfTok
            split_ifs <;> exact ⟨by simp, by simp [hv0]⟩
          · exact htok c (List.mem_cons_of_mem _ hc') t ht
      | and | or =>
        cases stk with
        | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
        | cons a r =>
          cases r with
          | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
          | cons b r' =>
            refine ⟨by simp [toNnfStep], by simp only [toNnfStep, List.map_cons, List.sum_cons,
              List.length_cons, List.length_append]; omega, fun c hc t ht => ?_⟩
            rcases List.mem_cons.1 hc with rfl | hc'
            · simp only [List.cons_append, List.mem_cons, List.mem_append] at ht
              rcases ht with rfl | ht | ht
              · exact ⟨by decide, by simp⟩
              · exact htok a (List.mem_cons_self ..) t ht
              · exact htok b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) t ht
            · exact htok c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')) t ht
    obtain ⟨h1, h2, h3⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (toNnfStep stk f) hstep.2.2
    exact ⟨by simp only [List.foldl_cons, List.length_cons]; omega,
      by simp only [List.foldl_cons, List.length_cons]; omega, h3⟩

/-- Polynomial-time certificate for `formulaTokensToNnf`. -/
@[fun_prop]
theorem pt_formulaTokensToNnf :
    ComputableInPolyTime formulaTokensToNnf (encList encFormulaToken) encNnfToks :=
  pt_foldl_nnfStack encFormulaToken toNnfStep pt_toNnfStep fun l B hl => by
    obtain ⟨h1, h2, h3⟩ := toNnfStep_bounds l hl [] (fun _ h => by simp at h)
    refine ⟨by simpa using h1, by simpa using h2, fun a ha t ht => ?_⟩
    obtain ⟨ht1, ht2⟩ := h3 a ha t ht
    rw [length_encNnfTok]
    omega

/-- Polynomial-time certificate for `leafCountToks`. -/
@[fun_prop]
theorem pt_leafCountToks : ComputableInPolyTime leafCountToks encNnfToks encUnary := by
  polytime [leafCountToks]

/-- Polynomial-time certificate for `talGuardBool q`. -/
@[fun_prop]
theorem pt_talGuardBool (q : ℕ) :
    ComputableInPolyTime (talGuardBool q) encDeMorganFormula encBool := by
  have _ : ComputableInPolyTime (fun x : Σ n, Formula signature n => x.1)
      encDeMorganFormula encNat :=
    unary_to_binary.comp (sigmaFst encUnary fun n => encFormula (n := n))
  have _ : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => leafCountToks (formulaTokensToNnf x.2.tokens))
      encDeMorganFormula encNat :=
    unary_to_binary.comp (pt_leafCountToks.comp (pt_formulaTokensToNnf.comp pt_encDeMorgan_toks))
  polytime [talGuardBool]

private theorem pt_simplifyNnfStep :
    ComputableInPolyTime (fun p : List (List NnfTok) × NnfTok => simplifyNnfStep p.1 p.2)
      (encProd (encList encNnfToks) encNnfTok) (encList encNnfToks) :=
  (by polytime [mkAndNnfToks, mkOrNnfToks] :
      ComputableInPolyTime (fun p : List (List NnfTok) × NnfTok =>
        if p.2.tag = 4 then
          if p.1.isEmpty || p.1.tail.isEmpty then p.1
          else mkAndNnfToks (p.1.headD []) (p.1.tail.headD []) :: p.1.tail.tail
        else if p.2.tag = 5 then
          if p.1.isEmpty || p.1.tail.isEmpty then p.1
          else mkOrNnfToks (p.1.headD []) (p.1.tail.headD []) :: p.1.tail.tail
        else [p.2] :: p.1)
      (encProd (encList encNnfToks) encNnfTok) (encList encNnfToks)).of_enc_eq fun ⟨stk, _⟩ =>
    congrArg (encList encNnfToks) (by
      dsimp only [simplifyNnfStep]
      cases stk with | nil => simp | cons _ r => cases r <;> simp)

/-- Polynomial-time certificate for `simplifyNnfToks`. -/
@[fun_prop]
theorem pt_simplifyNnfToks : ComputableInPolyTime simplifyNnfToks encNnfToks encNnfToks :=
  pt_foldl_nnfStack encNnfTok simplifyNnfStep pt_simplifyNnfStep fun l B hl => by
    obtain ⟨h1, h2, h3⟩ := simplifyNnfStep_bounds l hl [] (fun _ h => by simp at h)
    exact ⟨by simpa using h1, by simpa using h2, fun a ha t ht => (h3 a ha t ht).trans (by omega)⟩

private theorem pt_evalNnfStep :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × NnfTok => evalNnfStep p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) encNnfTok) encBits := by
  have _ : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × NnfTok => p.1.1.getD p.2.varIdx false)
      (encProd (encProd encBits encBits) encNnfTok) encBool :=
    listGetD_binary false (by polytime) (by polytime)
  refine (by polytime : ComputableInPolyTime (fun p : (List Bool × List Bool) × NnfTok =>
      let b := p.1.1.getD p.2.varIdx false
      if p.2.tag = 0 then (!b) :: p.1.2 else if p.2.tag = 1 then b :: p.1.2
      else if p.2.tag = 2 then false :: p.1.2 else if p.2.tag = 3 then true :: p.1.2
      else if p.2.tag = 4 then
        if p.1.2.isEmpty || p.1.2.tail.isEmpty then p.1.2
        else (p.1.2.headD false && p.1.2.tail.headD false) :: p.1.2.tail.tail
      else if p.1.2.isEmpty || p.1.2.tail.isEmpty then p.1.2
      else (p.1.2.headD false || p.1.2.tail.headD false) :: p.1.2.tail.tail)
    (encProd (encProd encBits encBits) encNnfTok) encBits).of_enc_eq fun ⟨⟨_, stk⟩, _⟩ =>
      congrArg encBits (by
        dsimp only [evalNnfStep]
        cases stk with | nil => simp | cons _ r => cases r <;> simp)

/-- Polynomial-time certificate for `evalNnfToks`. -/
@[local fun_prop]
theorem PolyCompile.Internal.pt_evalNnfToks :
    ComputableInPolyTime (fun p : List Bool × List NnfTok => evalNnfToks p.1 p.2)
      (encProd encBits encNnfToks) encBool := by
  have _ : ComputableInPolyTime
      (fun p : List Bool × List NnfTok => p.2.reverse.foldl (evalNnfStep p.1) [])
      (encProd encBits encNnfToks) encBits := by
    refine foldlWith_of_bounded_growth (encA := encNnfTok) (encL := encNnfToks)
      (par := fun p : List Bool × List NnfTok => p.1)
      (list := fun p : List Bool × List NnfTok => p.2.reverse) (init := fun _ => [])
      (step := evalNnfStep) (by polytime) (by polytime) (by polytime) pt_evalNnfStep
      (growth := fun _ => 1) (.const 1) fun _ stk _ _ => ?_
    simp only [encBits_apply, evalNnfStep]
    split_ifs <;> (cases stk with | nil => simp | cons _ r => cases r <;> simp)
  polytime [evalNnfToks]

@[local fun_prop]
private theorem pt_varsOfNnfToks :
    ComputableInPolyTime varsOfNnfToks encNnfToks (encList encNat) :=
  eraseDupsByWithInput (by polytime) (decide_eq' (fst _ _).snd' (snd _ _))

@[local fun_prop]
private theorem pt_substTok :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × NnfTok => substTok p.1 p.2)
      (encProd encDec encNnfTok) encNnfTok :=
  (by polytime : ComputableInPolyTime (fun p : List (ℕ × Bool) × NnfTok =>
      if p.2.tag = 0 || p.2.tag = 1 then
        (p.1.find? fun q => decide (q.1 = p.2.varIdx)).elim p.2 fun q =>
          if q.2 == decide (p.2.tag = 1) then ⟨3, 0⟩ else ⟨2, 0⟩
      else p.2)
    (encProd encDec encNnfTok) encNnfTok).of_enc_eq fun ⟨rho, t⟩ =>
      congrArg encNnfTok (by
        dsimp only [substTok]
        split_ifs
        · cases rho.find? (fun q => decide (q.1 = t.varIdx)) <;> simp
        · rfl)

@[local fun_prop]
private theorem pt_restrictNnfToks :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × List NnfTok => restrictNnfToks p.1 p.2)
      (encProd encDec encNnfToks) encNnfToks := by
  polytime [restrictNnfToks]

@[local fun_prop]
private theorem pt_renameNnfToks :
    ComputableInPolyTime (fun p : List ℕ × List NnfTok => renameNnfToks p.1 p.2)
      (encProd (encList encNat) encNnfToks) encNnfToks := by
  have _ : ComputableInPolyTime (fun p : List ℕ × NnfTok => renameTok p.1 p.2)
      (encProd (encList encNat) encNnfTok) encNnfTok := by
    have _ := unary_to_binary.comp (idxOfWithInput (fst (encList encNat) encNnfTok)
      (encNnfTok_varIdx_polyTime (snd _ _)))
    polytime [renameTok]
  polytime [renameNnfToks]

@[local fun_prop]
private theorem pt_unrenameNnfToks :
    ComputableInPolyTime (fun p : List ℕ × List NnfTok => unrenameNnfToks p.1 p.2)
      (encProd (encList encNat) encNnfToks) encNnfToks := by
  have _ : ComputableInPolyTime (fun p : List ℕ × NnfTok => unrenameTok p.1 p.2)
      (encProd (encList encNat) encNnfTok) encNnfTok := by
    have _ := listGetD_binary (encA := encNat) 0 (fst (encList encNat) encNnfTok)
      (encNnfTok_varIdx_polyTime (snd _ _))
    polytime [unrenameTok]
  polytime [unrenameNnfToks]

/-! ### Small-subformula canonicalizer (`buildMinNnfTable`) -/

@[local fun_prop]
private theorem pt_enumList_talK :
    ComputableInPolyTime (fun n : ℕ => BitString.enumList (2 * talK n))
      encUnary (encList encBits) := by
  refine bitsEnumList (by polytime) (size := fun n => (n + 4) * (2 * (n + 4) + 1)) (by fun_prop)
    fun n => ?_
  have := two_pow_two_mul_talK_le n
  have := two_mul_talK_le n
  simp only [encUnary_apply, List.length_replicate]
  exact Nat.mul_le_mul (by omega) (by omega)

@[local fun_prop]
private theorem pt_nnfTruthTable_talK :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => nnfTruthTable (2 * talK p.1) p.2)
      (encProd encUnary encNnfToks) encBits :=
  mapToBitsWithInput (pt_enumList_talK.comp (by polytime)) (by polytime)

@[local fun_prop]
private theorem pt_minNnfStep :
    ComputableInPolyTime (fun p : (ℕ × List MinNnfEntry) × ℕ => minNnfStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encMinNnfEntry)) encUnary) (encList encMinNnfEntry) := by
  have _ : ComputableInPolyTime (fun p : List Bool × List Bool => ttAnd p.1 p.2)
      (encProd encBits encBits) encBits := bitsZipWithInput (· && ·) (fst _ _) (snd _ _)
  have _ : ComputableInPolyTime (fun p : List Bool × List Bool => ttOr p.1 p.2)
      (encProd encBits encBits) encBits := bitsZipWithInput (· || ·) (fst _ _) (snd _ _)
  exact listTakeWithInput (listAppend' (fst _ _).snd'
    (eraseDupsByWithInput (by polytime [minNnfLevelCandidates]) (by polytime))) (fst _ _).fst'

private def MinNnfEntryOK (n : ℕ) (e : MinNnfEntry) : Prop :=
  e.tt.length ≤ n + 4 ∧ e.leafSz ≤ n + 4 ∧
  e.toks.length ≤ max 1 (2 * e.leafSz - 1) ∧ ∀ t ∈ e.toks, t.tag ≤ 5 ∧ t.varIdx ≤ n + 4

private theorem minNnfEntryOK_enc_le {n : ℕ} {e : MinNnfEntry} (he : MinNnfEntryOK n e) :
    (encMinNnfEntry e).length ≤ 10 * (n + 4) ^ 2 + 100 * (n + 4) + 100 := by
  obtain ⟨htt, hsz, hlen, htok⟩ := he
  have htl : (encNnfToks e.toks).length ≤ (2 * (n + 4) + 1) * (2 * (n + 15) + 1) :=
    length_encList_le_mul encNnfTok (by omega) fun t ht => by
      obtain ⟨h1, h2⟩ := htok t ht
      have := Nat.size_le_self t.varIdx
      rw [length_encNnfTok]
      omega
  have henc : (encMinNnfEntry e).length =
      2 * e.tt.length + 1 + (2 * e.leafSz + 1 + (encNnfToks e.toks).length) := by
    simp only [encMinNnfEntry_apply, encMinNnfEntryFields, length_encProd, encBits_apply,
      encUnary_apply, List.length_replicate]
  nlinarith

private theorem minNnfStep_inv (n ℓ : ℕ) (seen : List MinNnfEntry) (hℓ : ℓ ≤ 2 * talK n)
    (hseen : ∀ e ∈ seen, MinNnfEntryOK n e) :
    (minNnfStep (n + 64) seen ℓ).length ≤ n + 64 ∧
    ∀ e ∈ minNnfStep (n + 64) seen ℓ, MinNnfEntryOK n e := by
  have hk := two_mul_talK_le n
  refine ⟨by simp [minNnfStep], fun e he => ?_⟩
  rcases List.mem_append.1 (List.mem_of_mem_take he) with hs | hd
  · exact hseen e hs
  · obtain ⟨ℓ₁, hℓ₁r, hcand⟩ :=
      List.mem_flatMap.1 (List.mem_filter.1 (List.eraseDupsBy_sublist.subset hd)).1
    have hℓ₁_lt := List.mem_range.1 hℓ₁r
    split_ifs at hcand with h0
    · simp at hcand
    · obtain ⟨e₁, he₁, hcand⟩ := List.mem_flatMap.1 hcand
      obtain ⟨e₂, he₂, hmem2⟩ := List.mem_flatMap.1 hcand
      have h1s : e₁.leafSz = ℓ₁ := of_decide_eq_true (List.mem_filter.1 he₁).2
      have h2s : e₂.leafSz = ℓ - ℓ₁ := of_decide_eq_true (List.mem_filter.1 he₂).2
      obtain ⟨h1t, _, h1l, h1k⟩ := hseen e₁ (List.mem_filter.1 he₁).1
      obtain ⟨h2t, _, h2l, h2k⟩ := hseen e₂ (List.mem_filter.1 he₂).1
      have hcomb (tag : ℕ) (htag : tag ≤ 5) (tt : List Bool) (htt : tt.length ≤ n + 4) :
          MinNnfEntryOK n ⟨tt, ℓ, ⟨tag, 0⟩ :: e₁.toks ++ e₂.toks⟩ :=
        ⟨htt, by dsimp only; omega, by simp only [List.length_cons, List.length_append]; omega,
          fun t ht => by
            simp only [List.cons_append, List.mem_cons, List.mem_append] at ht
            rcases ht with rfl | ht | ht
            · exact ⟨htag, by simp⟩
            · exact h1k t ht
            · exact h2k t ht⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem2
      rcases hmem2 with rfl | rfl <;>
        exact hcomb _ (by decide) _ (by simp only [ttAnd, ttOr, List.length_zipWith]; omega)

/-- Polynomial-time certificate for `buildMinNnfTable (2 * talK n) (n + 64)`. -/
@[fun_prop]
theorem pt_buildMinNnfTable_talK :
    ComputableInPolyTime (fun n : ℕ => buildMinNnfTable (2 * talK n) (n + 64))
      encUnary (encList encMinNnfEntry) := by
  have hpow : ComputableInPolyTime (fun n : ℕ => 2 ^ (2 * talK n)) encUnary encUnary :=
    ((length encBits).comp pt_enumList_talK).of_enc_eq fun n => by simp [BitString.length_enumList]
  have hbase : ComputableInPolyTime (fun n : ℕ => minNnfBase (2 * talK n))
      encUnary (encList encMinNnfEntry) := by
    have _ := (bitsReplicate false).comp hpow
    have _ := (bitsReplicate true).comp hpow
    have _ : ComputableInPolyTime (fun n : ℕ => (List.range (2 * talK n)).flatMap fun j =>
          [⟨nnfTruthTable (2 * talK n) [⟨0, j⟩], 1, [⟨0, j⟩]⟩,
           ⟨nnfTruthTable (2 * talK n) [⟨1, j⟩], 1, [⟨1, j⟩]⟩])
        encUnary (encList encMinNnfEntry) := by
      refine flatMapWithInput (range.comp (by polytime)) ?_
      have _ := unary_to_binary.comp (snd encUnary encUnary)
      have ht (tag : ℕ) := pt_nnfTruthTable_talK.comp ((fst encUnary encUnary).prod
        (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => ([⟨tag, p.2⟩] : List NnfTok))
          (encProd encUnary encUnary) encNnfToks))
      have _ := ht 0
      have _ := ht 1
      polytime
    polytime [minNnfBase]
  let polyB (k : ℕ) := (k + 64) * (2 * (10 * (k + 4) ^ 2 + 100 * (k + 4) + 100) + 1)
  unfold buildMinNnfTable
  refine foldlWith_inv (par := fun n : ℕ => n + 64)
    (list := fun n : ℕ => (List.range (2 * talK n + 1)).drop 2) (step := minNnfStep)
    (by polytime) (by polytime)
    (listTakeWithInput (eraseDupsByWithInput hbase (by polytime)) (by polytime)) pt_minNnfStep
    (fun n acc => acc.length ≤ n + 64 ∧ ∀ e ∈ acc, MinNnfEntryOK n e) (fun n => ?_)
    (fun n acc ℓ hℓ hacc => minNnfStep_inv n ℓ acc
      (Nat.le_of_lt_succ (List.mem_range.1 (List.mem_of_mem_drop hℓ))) hacc.2)
    (size := polyB)
    ((polyBounded_enc encUnary polyB (by fun_prop)).mono fun n => by simp [encUnary_apply])
    fun _ _ hacc =>
      length_encList_le_mul encMinNnfEntry hacc.1 fun _ he => minNnfEntryOK_enc_le (hacc.2 _ he)
  have h2k := two_mul_talK_le n
  refine ⟨by simp, fun e he => ?_⟩
  rcases List.mem_append.1 (List.eraseDupsBy_sublist.subset (List.mem_of_mem_take he)) with h0 | h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
    rcases h0 with rfl | rfl <;> exact ⟨by simp [two_pow_two_mul_talK_le], by simp, by simp,
      fun t ht => (List.mem_singleton.1 ht) ▸ ⟨by decide, by simp⟩⟩
  · obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.1 h1
    have hjlt := List.mem_range.1 hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      exact ⟨by simpa only [length_nnfTruthTable] using two_pow_two_mul_talK_le n, by simp, by simp,
        fun t ht => (List.mem_singleton.1 ht) ▸ ⟨by simp, hjlt.le.trans (by omega)⟩⟩

private theorem pt_canonFind_talK :
    ComputableInPolyTime
      (fun p : RoundEnv × List NnfTok =>
        p.1.table.find? fun e =>
          decide (e.tt = nnfTruthTable (2 * talK p.1.n) (renameNnfToks (varsOfNnfToks p.2) p.2)))
      (encProd encRoundEnv encNnfToks) (encOption encMinNnfEntry) :=
  findWithInput (by polytime)
    (decide_eq' (by polytime) (pt_nnfTruthTable_talK.comp (by polytime :
      ComputableInPolyTime
        (fun p : (RoundEnv × List NnfTok) × MinNnfEntry =>
          (p.1.1.n, renameNnfToks (varsOfNnfToks p.1.2) p.1.2))
        (encProd (encProd encRoundEnv encNnfToks) encMinNnfEntry) (encProd encUnary encNnfToks))))

private theorem pt_canonWithTable_talK :
    ComputableInPolyTime
      (fun p : RoundEnv × List NnfTok => canonWithTable (2 * talK p.1.n) p.1.table p.2)
      (encProd encRoundEnv encNnfToks) encNnfToks :=
  (optionElimWithInput
    (body := fun (p : RoundEnv × List NnfTok) (e : MinNnfEntry) =>
      unrenameNnfToks (varsOfNnfToks p.2) e.toks)
    pt_canonFind_talK (snd _ _) (by polytime)).of_enc_eq fun ⟨env, _⟩ => by
    dsimp only [canonWithTable]
    cases env.table.find? _ <;> rfl

private theorem pt_canonLeafSize_talK :
    ComputableInPolyTime
      (fun p : RoundEnv × List NnfTok => canonLeafSize (2 * talK p.1.n) p.1.table p.2)
      (encProd encRoundEnv encNnfToks) encUnary :=
  (optionElimWithInput (fallback := fun p : RoundEnv × List NnfTok => leafCountToks p.2)
    (body := fun (_ : RoundEnv × List NnfTok) (e : MinNnfEntry) => e.leafSz)
    pt_canonFind_talK (by polytime) (by polytime)).of_enc_eq fun ⟨env, _⟩ => by
    dsimp only [canonLeafSize]
    cases env.table.find? _ <;> rfl

/-! ### Macro-tree decomposition and canonicalizing reassembly -/

@[local fun_prop]
private theorem pt_prefixSpan :
    ComputableInPolyTime prefixSpan encNnfToks encUnary := by
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × NnfTok => prefixSpanStep p.1 p.2)
      (encProd (encProd encUnary encUnary) encNnfTok) (encProd encUnary encUnary) := by
    polytime [prefixSpanStep]
  exact (foldl_of_bounded_growth (encA := encNnfTok) (encL := encNnfToks) (growth := 3)
    id' (const (1, 0)) hstep fun _ _ => by unfold prefixSpanStep; split_ifs <;> enc_len).snd'

private theorem pt_spineWalkStep :
    ComputableInPolyTime (fun p : ℕ × SpineState => spineWalkStep p.1 p.2)
      (encProd encUnary encSpineState) encSpineState :=
  (by polytime : ComputableInPolyTime (fun p : ℕ × SpineState =>
      let k := p.1
      let st := p.2
      if st.done then st
      else if st.cur.isEmpty then ⟨true, false, st.isOr, st.ctxL, st.ctxR, st.cur, [], st.u2⟩
      else
        let op := st.cur.headD ⟨0, 0⟩
        let rest := st.cur.tail
        if op.tag = 4 || op.tag = 5 then
          let sp := prefixSpan rest
          let a := rest.take sp
          let b := rest.drop sp
          let la := leafCountToks a
          let lb := leafCountToks b
          let lc := leafCountToks st.ctxL + leafCountToks st.ctxR
          if k < la && k < lb then
            ⟨true, true, decide (op.tag = 5), st.ctxL, st.ctxR, st.cur, a, b⟩
          else if la ≤ k then
            let ctxL' := st.ctxL ++ (op :: a)
            if lc + la ≤ k then
              ⟨st.done, st.isBranch, st.isOr, ctxL', st.ctxR, b, st.u1, st.u2⟩
            else ⟨true, false, st.isOr, ctxL', st.ctxR, st.cur, b, st.u2⟩
          else
            let ctxL' := st.ctxL ++ [op]
            let ctxR' := b ++ st.ctxR
            if lc + lb ≤ k then
              ⟨st.done, st.isBranch, st.isOr, ctxL', ctxR', a, st.u1, st.u2⟩
            else ⟨true, false, st.isOr, ctxL', ctxR', st.cur, a, st.u2⟩
        else ⟨true, false, st.isOr, st.ctxL, st.ctxR, st.cur, st.cur, st.u2⟩)
    (encProd encUnary encSpineState) encSpineState).of_enc_eq fun ⟨_, st⟩ =>
      congrArg encSpineState (by
        cases st with
        | mk done _ _ _ _ cur _ _ =>
          dsimp only [spineWalkStep]
          cases done
          · cases cur <;> rfl
          · rfl)

@[local fun_prop]
private theorem pt_heavySpineToks :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => heavySpineToks p.1 p.2)
      (encProd encUnary encNnfToks) encSpineState := by
  unfold heavySpineToks
  refine iterateWith (par := Prod.fst) (count := fun p => p.2.length)
    (init := fun p => ⟨false, false, false, [], [], p.2, [], []⟩) (step := spineWalkStep)
    (fst _ _) ((length encNnfTok).comp (snd _ _)) (by polytime) pt_spineWalkStep
    (bound := fun p => let L := (encProd encUnary encNnfToks p).length
      20 + 20 * (L * (2 * L + 1)))
    (polyBounded_enc (encProd encUnary encNnfToks) (fun L => 20 + 20 * (L * (2 * L + 1)))
      (by fun_prop))
    fun p i _ => ?_
  set L := (encProd encUnary encNnfToks p).length with hL_def
  have hp2 := listEncBounded_of_length_le (by rw [hL_def]; enc_len : (encNnfToks p.2).length ≤ L)
  obtain ⟨_, hLR, hcurLen, hu1, hu2, h1, h2, h3, h4, h5⟩ := spineWalkStep_bounds p.1 p.2 i
  set st := (spineWalkStep p.1)^[i] ⟨false, false, false, [], [], p.2, [], []⟩
  have hb (xs : List NnfTok) (hxl : xs.length ≤ p.2.length) (hxm : ∀ t ∈ xs, t ∈ p.2) :
      (encNnfToks xs).length ≤ L * (2 * L + 1) :=
    length_encList_le_mul encNnfTok (hxl.trans hp2.1) fun t ht => hp2.2 t (hxm t ht)
  have _ := hb st.ctxL (by omega) h1
  have _ := hb st.ctxR (by omega) h2
  have _ := hb st.cur hcurLen h3
  have _ := hb st.u1 hu1 h4
  have _ := hb st.u2 hu2 h5
  enc_len [encSpineState_apply, encSpineStateFields]

private theorem pt_macroDecompStep :
    ComputableInPolyTime
      (fun p : ℕ × (List MacroTok × List MacroTok) => macroDecompStep p.1 p.2)
      (encProd encUnary (encProd (encList encMacroTok) (encList encMacroTok)))
      (encProd (encList encMacroTok) (encList encMacroTok)) :=
  (by polytime : ComputableInPolyTime (fun p : ℕ × (List MacroTok × List MacroTok) =>
      if p.2.2.isEmpty then p.2
      else
        let item := p.2.2.headD default
        let rest := p.2.2.tail
        if item.tag ≠ 0 || leafCountToks item.comp ≤ 2 * p.1 then (p.2.1 ++ [item], rest)
        else
          let sp := heavySpineToks p.1 item.comp
          let b0 := simplifyNnfToks (sp.ctxL ++ [⟨2, 0⟩] ++ sp.ctxR)
          let b1 := simplifyNnfToks (sp.ctxL ++ [⟨3, 0⟩] ++ sp.ctxR)
          if sp.isBranch then
            (p.2.1, ⟨2, []⟩ :: ⟨1, []⟩ :: (if sp.isOr then ⟨2, []⟩ else ⟨1, []⟩) ::
              ⟨0, sp.u1⟩ :: ⟨0, sp.u2⟩ :: ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest)
          else (p.2.1, ⟨2, []⟩ :: ⟨1, []⟩ :: ⟨0, sp.u1⟩ :: ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest))
    (encProd encUnary (encProd (encList encMacroTok) (encList encMacroTok)))
    (encProd (encList encMacroTok) (encList encMacroTok))).of_enc_eq fun ⟨_, _, work⟩ => by
      cases work <;> rfl

private theorem macroDecompStep_inv (k : ℕ) (toks : List NnfTok) {B : ℕ}
    (hB : ∀ t ∈ toks, (encNnfTok t).length ≤ B) (i : ℕ) :
    let st := (macroDecompStep k)^[i] ([], [⟨0, toks⟩])
    st.1.length + st.2.length ≤ 1 + 6 * i ∧
    ∀ m ∈ st.1 ++ st.2, m.tag ≤ 2 ∧ m.comp.length ≤ max 1 toks.length + i ∧
      ∀ t ∈ m.comp, (encNnfTok t).length ≤ B + 11 := by
  let ok (j : ℕ) (m : MacroTok) : Prop :=
    m.tag ≤ 2 ∧ m.comp.length ≤ max 1 toks.length + j ∧
      ∀ t ∈ m.comp, (encNnfTok t).length ≤ B + 11
  have ok_mono {j : ℕ} {m : MacroTok} (h : ok j m) : ok (j + 1) m := ⟨h.1, by omega, h.2.2⟩
  change _ ∧ ∀ m ∈ _, ok i m
  induction i with
  | zero =>
    exact ⟨by simp, fun m hm => (by simpa using hm : m = ⟨0, toks⟩) ▸
      ⟨by simp, by simp, fun t ht => (hB t ht).trans (by omega)⟩⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set st := (macroDecompStep k)^[i] ([], [⟨0, toks⟩])
    obtain ⟨hl, hm⟩ := ih
    dsimp only [macroDecompStep]
    cases hwork : st.2 with
    | nil =>
      exact ⟨by simp [hwork] at hl ⊢; omega,
        fun _ hmem => ok_mono (hm _ (by simpa [hwork] using hmem))⟩
    | cons item rest =>
      rw [hwork] at hl hm
      have hitem := hm item (List.mem_append_right _ (List.mem_cons_self ..))
      have hrest (m : MacroTok) (hmem : m ∈ st.1 ∨ m ∈ rest) : ok (i + 1) m :=
        ok_mono (hm m (by simp only [List.mem_append, List.mem_cons]; tauto))
      by_cases hleaf : (item.tag ≠ 0 || leafCountToks item.comp ≤ 2 * k) = true
      · simp only [hleaf, ↓reduceIte]
        exact ⟨by simp at hl ⊢; omega, fun m hmem =>
          ok_mono (hm m (by simpa only [List.append_assoc, List.singleton_append] using hmem))⟩
      · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨_, hspLR, _, hspu1, hspu2, hspL, hspR, _, hspU1, hspU2⟩ :=
          spineWalkStep_bounds k item.comp item.comp.length
        set sp := heavySpineToks k item.comp
        have := hitem.2.1
        have hsp_b (tag : ℕ) (htag : tag ≤ 5) :
            ok (i + 1) ⟨0, simplifyNnfToks (sp.ctxL ++ [⟨tag, 0⟩] ++ sp.ctxR)⟩ :=
          ⟨by simp, (length_simplifyNnfToks_le _).trans (by
              simp only [List.length_append, List.length_singleton, sp, heavySpineToks]
              omega),
           fun t ht => (mem_simplifyNnfToks_enc_le _ (fun u hu => by
             simp only [List.mem_append, List.mem_singleton] at hu
             rcases hu with (hu | rfl) | hu
             · exact hitem.2.2 u (hspL u hu)
             · simp only [length_encNnfTok, Nat.size_zero]; omega
             · exact hitem.2.2 u (hspR u hu)) t ht).trans (by omega)⟩
        have htok (m : MacroTok) : m = ⟨2, []⟩ ∨ m = ⟨1, []⟩ ∨ m = ⟨0, sp.u1⟩ ∨ m = ⟨0, sp.u2⟩ ∨
            m = ⟨0, simplifyNnfToks (sp.ctxL ++ [⟨3, 0⟩] ++ sp.ctxR)⟩ ∨
            m = ⟨0, simplifyNnfToks (sp.ctxL ++ [⟨2, 0⟩] ++ sp.ctxR)⟩ → ok (i + 1) m := by
          rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> first
            | exact ⟨by decide, by simp, fun _ h => by simp at h⟩
            | exact hsp_b _ (by decide)
            | exact ⟨by simp, by dsimp only [sp, heavySpineToks]; omega,
                fun t ht => hitem.2.2 t (hspU1 t ht)⟩
            | exact ⟨by simp, by dsimp only [sp, heavySpineToks]; omega,
                fun t ht => hitem.2.2 t (hspU2 t ht)⟩
        split_ifs <;> refine ⟨by simp only [List.length_cons] at hl ⊢; omega, fun m hmem => ?_⟩
        all_goals
          simp only [List.mem_append, List.mem_cons] at hmem
          exact (by tauto : (m ∈ st.1 ∨ m ∈ rest) ∨ _).elim (hrest m) (htok m)

@[local fun_prop]
private theorem pt_macroTreeDecompToks :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => macroTreeDecompToks p.1 p.2)
      (encProd encUnary encNnfToks) (encList encMacroTok) := by
  let polyB (L : ℕ) :=
    3 * ((120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1)) + 5
  unfold macroTreeDecompToks
  refine (iterateWith (par := Prod.fst) (count := fun p => 20 * leafCountToks p.2 + 2)
    (init := fun p => ([], [⟨0, p.2⟩])) (step := macroDecompStep)
    (fst _ _) (by polytime) (by polytime) pt_macroDecompStep
    (bound := fun p => polyB (encProd encUnary encNnfToks p).length)
    (polyBounded_enc (encProd encUnary encNnfToks) polyB (by fun_prop)) fun p i hi => ?_).fst'
  set L := (encProd encUnary encNnfToks p).length with hL_def
  have hp2 := listEncBounded_of_length_le (by rw [hL_def]; enc_len : (encNnfToks p.2).length ≤ L)
  have hlc_le : leafCountToks p.2 ≤ p.2.length := List.countP_le_length
  have hi_le : i ≤ 20 * L + 2 := by have := hp2.1; omega
  obtain ⟨hsl, hsm⟩ := macroDecompStep_inv p.1 p.2 hp2.2 i
  set st := (macroDecompStep p.1)^[i] ([], [⟨0, p.2⟩])
  have hb_list (xs : List MacroTok) (hxl : xs.length ≤ 120 * L + 20)
      (hxm : ∀ m ∈ xs, m ∈ st.1 ++ st.2) :
      (encList encMacroTok xs).length ≤
        (120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1) :=
    length_encList_le_mul encMacroTok hxl fun m hm => by
      obtain ⟨ht, hc, hct⟩ := hsm m (hxm m hm)
      have _ : (encNnfToks m.comp).length ≤ (21 * L + 10) * (2 * (L + 11) + 1) :=
        length_encList_le_mul encNnfTok (by have := hp2.1; omega) hct
      enc_len [encMacroTok_apply, encMacroTokFields]
  have _ := hb_list st.1 (by omega) fun _ hm => List.mem_append_left _ hm
  have _ := hb_list st.2 (by omega) fun _ hm => List.mem_append_right _ hm
  enc_len [polyB]

private abbrev EnvDec := RoundEnv × List (ℕ × Bool)
private abbrev encEnvDec : EnvDec ↪ List Bool := encProd encRoundEnv encDec

private theorem pt_reassembleMacroTok_talK :
    ComputableInPolyTime
      (fun q : EnvDec × MacroTok => reassembleMacroTok (2 * talK q.1.1.n) q.1.1.table q.1.2 q.2)
      (encProd encEnvDec encMacroTok) encNnfToks := by
  have _ : ComputableInPolyTime
      (fun q : EnvDec × MacroTok =>
        canonWithTable (2 * talK q.1.1.n) q.1.1.table (restrictNnfToks q.1.2 q.2.comp))
      (encProd encEnvDec encMacroTok) encNnfToks :=
    (pt_canonWithTable_talK.comp ((fst _ _).fst'.prod
      (pt_restrictNnfToks.comp
        ((fst _ _).snd'.prod (encMacroTok_comp_polyTime (snd _ _)))))).of_enc_eq fun _ => rfl
  exact (by polytime : ComputableInPolyTime (fun q : EnvDec × MacroTok =>
      if q.2.tag = 0 then
        canonWithTable (2 * talK q.1.1.n) q.1.1.table (restrictNnfToks q.1.2 q.2.comp)
      else if q.2.tag = 1 then [⟨4, 0⟩] else [⟨5, 0⟩])
    (encProd encEnvDec encMacroTok) encNnfToks).of_enc_eq fun _ => rfl

private theorem pt_reassembleMacroTree_talK :
    ComputableInPolyTime
      (fun p : EnvDec × List MacroTok =>
        reassembleMacroTree (2 * talK p.1.1.n) p.1.1.table p.1.2 p.2)
      (encProd encEnvDec (encList encMacroTok)) encNnfToks := by
  have _ : ComputableInPolyTime
      (fun p : (EnvDec × List MacroTok) × MacroTok =>
        reassembleMacroTok (2 * talK p.1.1.1.n) p.1.1.1.table p.1.1.2 p.2)
      (encProd (encProd encEnvDec (encList encMacroTok)) encMacroTok) encNnfToks :=
    pt_reassembleMacroTok_talK.comp ((fst _ _).fst'.prod (snd _ _))
  polytime [reassembleMacroTree]

/-! ### Conditional-expectation chooser and deterministic free-set selection -/

@[local fun_prop]
private theorem pt_ternEnum_talK :
    ComputableInPolyTime (fun p : ℕ × ℕ => ternEnum (min p.1 (2 * talK p.2)))
      (encProd encUnary encUnary) (encList (encList encUnary)) := by
  let step (l : List (List ℕ)) : List (List ℕ) := l.flatMap fun s => [0 :: s, 1 :: s, 2 :: s]
  have hit_eq (r : ℕ) : step^[r] [[]] = ternEnum r := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl
  have h := iterate (encIn := encProd encUnary encUnary) (encState := encList (encList encUnary))
    (count := fun p : ℕ × ℕ => min p.1 (2 * talK p.2)) (init := fun _ => [[]]) (step := step)
    (unary_min.comp ((fst encUnary encUnary).prod
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * talK p.2)
        (encProd encUnary encUnary) encUnary)))
    (const [[]]) (by polytime [step])
    (bound := fun p => let L := (encProd encUnary encUnary p).length
      (L + 16) * (2 * ((2 * (L + 4)) * 5) + 1))
    (polyBounded_enc (encProd encUnary encUnary)
      (fun L => (L + 16) * (2 * ((2 * (L + 4)) * 5) + 1)) (by fun_prop))
    fun p i hi => by
      rw [hit_eq]
      have h2k' : i ≤ 2 * talK p.2 := hi.trans (Nat.min_le_right _ _)
      have h3 := (Nat.pow_le_pow_right (by decide) h2k').trans (three_pow_two_mul_talK_le p.2)
      have hp2 : p.2 ≤ (encProd encUnary encUnary p).length := by enc_len
      have hik : i ≤ 2 * (p.2 + 4) := h2k'.trans (by have := talK_le p.2; omega)
      refine (length_encList_le_mul (encList encUnary) (n := 3 ^ i) (b := i * 5)
        (by rw [length_ternEnum]) fun t ht => ?_).trans (Nat.mul_le_mul (by omega) (by omega))
      obtain ⟨htl, htc⟩ := mem_ternEnum_iff.1 ht
      exact length_encList_unary_le (b := 2) htl.le fun c hc => by
        rcases htc c hc with rfl | rfl | rfl <;> omega
  simpa only [hit_eq] using h

@[local fun_prop]
private theorem pt_coordWeight {α : Type} {encIn : α ↪ List Bool}
    {a : α → ℕ} {dec : α → List (ℕ × Bool)} {u c : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) (hdec : ComputableInPolyTime dec encIn encDec)
    (hu : ComputableInPolyTime u encIn encNat) (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => coordWeight (a x) (dec x) (u x) (c x)) encIn encNat :=
  (by polytime : ComputableInPolyTime (fun x =>
      ((dec x).find? fun q => decide (q.1 = u x)).elim
        (if c x = 0 then 2 else 2 ^ a x - 1)
        fun q => if q.2 then (if c x = 0 then 2 ^ (a x + 1) else 0)
          else (if c x = 0 then 0 else 2 ^ a x)) encIn encNat).of_enc_eq fun x =>
    congrArg encNat (by
      dsimp only [coordWeight]
      rcases h : (dec x).find? fun q => decide (q.1 = u x) with _ | ⟨_, _ | _⟩ <;> simp [h])

@[local fun_prop]
private theorem pt_ternWeight {α : Type} {encIn : α ↪ List Bool}
    {a : α → ℕ} {us : α → List ℕ} {dec : α → List (ℕ × Bool)} {t : α → List ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hus : ComputableInPolyTime us encIn (encList encNat))
    (hdec : ComputableInPolyTime dec encIn encDec)
    (ht : ComputableInPolyTime t encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => ternWeight (a x) (us x) (dec x) (t x)) encIn encNat :=
  binary_prod.comp (by polytime)

private theorem pt_compExpScaled_talK :
    ComputableInPolyTime
      (fun p : EnvDec × List NnfTok =>
        compExpScaled (2 * talK p.1.1.n) p.1.1.table (talA p.1.1.n) p.1.2 p.2)
      (encProd encEnvDec encNnfToks) encNat := by
  have htern : ComputableInPolyTime
      (fun p : EnvDec × List NnfTok =>
        ternEnum (min (varsOfNnfToks p.2).length (2 * talK p.1.1.n)))
      (encProd encEnvDec encNnfToks) (encList (encList encUnary)) :=
    pt_ternEnum_talK.comp (((length encNat).comp (pt_varsOfNnfToks.comp (snd _ _))).prod
      (encRoundEnv_n_polyTime (fst _ _).fst'))
  have _ : ComputableInPolyTime (fun p : List ℕ × List ℕ => ternToPartial p.1 p.2)
      (encProd (encList encNat) (encList encUnary)) encDec := by polytime [ternToPartial]
  have hcl : ComputableInPolyTime
      (fun q : (EnvDec × List NnfTok) × List ℕ =>
        canonLeafSize (2 * talK q.1.1.1.n) q.1.1.1.table
          (restrictNnfToks (ternToPartial ((varsOfNnfToks q.1.2).take (2 * talK q.1.1.1.n)) q.2)
            q.1.2))
      (encProd (encProd encEnvDec encNnfToks) (encList encUnary)) encUnary :=
    (pt_canonLeafSize_talK.comp ((fst _ _).fst'.fst'.prod
      (by polytime : ComputableInPolyTime
        (fun q : (EnvDec × List NnfTok) × List ℕ =>
          restrictNnfToks (ternToPartial ((varsOfNnfToks q.1.2).take (2 * talK q.1.1.1.n)) q.2)
            q.1.2)
        (encProd (encProd encEnvDec encNnfToks) (encList encUnary)) encNnfToks))).of_enc_eq
      fun _ => rfl
  have heq : (fun p : EnvDec × List NnfTok =>
      compExpScaled (2 * talK p.1.1.n) p.1.1.table (talA p.1.1.n) p.1.2 p.2) = fun p =>
      let us := (varsOfNnfToks p.2).take (2 * talK p.1.1.n)
      2 ^ ((talA p.1.1.n + 1) * (2 * talK p.1.1.n - us.length)) *
        ((ternEnum (min (varsOfNnfToks p.2).length (2 * talK p.1.1.n))).map fun t =>
          ternWeight (talA p.1.1.n) us p.1.2 t *
            canonLeafSize (2 * talK p.1.1.n) p.1.1.table
              (restrictNnfToks (ternToPartial us t) p.2)).sum := by
    funext ⟨⟨_, _⟩, _⟩
    dsimp only [compExpScaled]
    rw [List.length_take, Nat.min_comm]
  rw [heq]
  exact binary_mul' (by polytime)
    (binary_sum.comp (mapWithInput htern (binary_mul' (by polytime) (unary_to_binary.comp hcl))))

private theorem pt_totalExpScaled_talK :
    ComputableInPolyTime
      (fun p : EnvDec × List (List NnfTok) =>
        totalExpScaled (2 * talK p.1.1.n) p.1.1.table (talA p.1.1.n) p.1.2 p.2)
      (encProd encEnvDec (encList encNnfToks)) encNat :=
  binary_sum.comp (mapWithInput (by polytime)
    ((pt_compExpScaled_talK.comp ((fst _ _).fst'.prod (snd _ _))).of_enc_eq fun _ => rfl))

@[local fun_prop]
private theorem pt_binomRow :
    ComputableInPolyTime (fun p : ℕ × ℕ => binomRow p.1 p.2)
      (encProd encUnary encUnary) (encList encNat) := by
  have hstep : ComputableInPolyTime (fun p : ℕ × List ℕ => binomRowStep p.1 p.2)
      (encProd encUnary (encList encNat)) (encList encNat) := by polytime [binomRowStep]
  unfold binomRow
  refine iterateWith (par := Prod.fst) (count := Prod.snd) (init := fun _ => [1])
    (step := binomRowStep) (fst _ _) (snd _ _) (const [1]) hstep
    (bound := fun p => let L := (encProd encUnary encUnary p).length
      (L + 1) * (2 * (L * L + 1) + 1))
    (polyBounded_enc (encProd encUnary encUnary) (fun L => (L + 1) * (2 * (L * L + 1) + 1))
      (by fun_prop))
    fun p i hi => ?_
  set L := (encProd encUnary encUnary p).length with hL_def
  have ha : p.1 ≤ L := by rw [hL_def]; enc_len
  have hr : p.2 ≤ L := by rw [hL_def]; enc_len
  change (encList encNat (binomRow p.1 i)).length ≤ _
  refine length_encList_le_mul encNat (by rw [length_binomRow]; omega) fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  have hget : (binomRow p.1 i)[j] = i.choose j * (2 ^ p.1 - 1) ^ (i - j) := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using getD_binomRow p.1 i j
  rw [hget, encNat_apply, Nat.size_eq_bits_len]
  have hle_sum : i.choose j * (2 ^ p.1 - 1) ^ (i - j) ≤ (2 ^ p.1) ^ i := by
    have hbin := add_pow 1 (2 ^ p.1 - 1) i
    rw [Nat.add_sub_of_le Nat.one_le_two_pow] at hbin
    rw [hbin]
    simpa [Nat.mul_comm] using Finset.single_le_sum
      (f := fun k => (2 ^ p.1 - 1) ^ (i - k) * i.choose k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (length_binomRow p.1 i ▸ hj))
  exact Nat.size_le.2 (lt_of_le_of_lt hle_sum <| by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith))

@[local fun_prop]
private theorem pt_binomTailScaled {α : Type} {encIn : α ↪ List Bool}
    {a n' c r mLo : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) (hn' : ComputableInPolyTime n' encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) (hr : ComputableInPolyTime r encIn encUnary)
    (hmLo : ComputableInPolyTime mLo encIn encUnary) :
    ComputableInPolyTime (fun x => binomTailScaled (a x) (n' x) (c x) (r x) (mLo x))
      encIn encNat :=
  binary_mul' (by polytime) (binary_sum.comp (by polytime))

private abbrev ChoosePar := (FixParam × List (List NnfTok)) × ℕ

private abbrev encChoosePar : ChoosePar ↪ List Bool :=
  encProd (encProd encFixParam (encList encNnfToks)) encUnary

private theorem pt_condPot_talK :
    ComputableInPolyTime
      (fun p : ChoosePar × ChooseFreeState =>
        condPot (2 * talK p.1.1.1.env.n) p.1.1.1.env.table (talA p.1.1.1.env.n)
          p.1.2 p.1.1.1.bX p.1.1.1.mLo p.1.1.2 p.2.dec p.2.freeCount p.2.rem)
      (encProd encChoosePar encChooseFreeState) encNat := by
  have htot := pt_totalExpScaled_talK.comp
    (((encFixParam_env_polyTime (fst encChoosePar encChooseFreeState).fst'.fst').prod
      (encChooseFreeState_dec_polyTime (snd encChoosePar encChooseFreeState))).prod
        (fst encChoosePar encChooseFreeState).fst'.snd')
  unfold condPot
  exact binary_add' (binary_mul' htot (by polytime)) (binary_mul' (by polytime) (by polytime))

private theorem pt_chooseFreeStep_talK :
    ComputableInPolyTime
      (fun p : (ChoosePar × ChooseFreeState) × ℕ =>
        chooseFreeStep (2 * talK p.1.1.1.1.env.n) p.1.1.1.1.env.table (talA p.1.1.1.1.env.n)
          p.1.1.2 p.1.1.1.1.bX p.1.1.1.1.mLo p.1.1.1.2 p.1.2 p.2)
      (encProd (encProd encChoosePar encChooseFreeState) encNat) encChooseFreeState := by
  let encP := encProd (encProd encChoosePar encChooseFreeState) encNat
  have hstIn : ComputableInPolyTime
      (fun p : (ChoosePar × ChooseFreeState) × ℕ =>
        (⟨(p.2, true) :: p.1.2.dec, p.1.2.freeCount + 1, p.1.2.rem - 1⟩ : ChooseFreeState))
      encP encChooseFreeState := by polytime
  have hstOut : ComputableInPolyTime
      (fun p : (ChoosePar × ChooseFreeState) × ℕ =>
        (⟨(p.2, false) :: p.1.2.dec, p.1.2.freeCount, p.1.2.rem - 1⟩ : ChooseFreeState))
      encP encChooseFreeState := by polytime
  exact ((binary_le' (pt_condPot_talK.comp ((fst _ _).fst'.prod hstIn))
    (pt_condPot_talK.comp ((fst _ _).fst'.prod hstOut))).ite hstIn hstOut).of_enc_eq fun _ =>
    congrArg encChooseFreeState (by simp [chooseFreeStep])

private theorem pt_listNotMem :
    ComputableInPolyTime (fun q : List ℕ × ℕ => !(q.1.contains q.2))
      (encProd (encList encNat) encNat) encBool := by polytime

private theorem pt_chooseFreeSet_talK :
    ComputableInPolyTime
      (fun p : (FixParam × List (List NnfTok)) × List ℕ =>
        chooseFreeSet (2 * talK p.1.1.env.n) p.1.1.env.table (talA p.1.1.env.n)
          p.1.1.bX p.1.1.mLo p.2 p.1.2)
      (encProd (encProd encFixParam (encList encNnfToks)) (encList encNat))
      (encProd (encList encNat) (encList encNat)) := by
  let encIn := encProd (encProd encFixParam (encList encNnfToks)) (encList encNat)
  let parFn (p : (FixParam × List (List NnfTok)) × List ℕ) : ChoosePar := (p.1, p.2.length)
  let stepFn (par : ChoosePar) (st : ChooseFreeState) (u : ℕ) : ChooseFreeState :=
    chooseFreeStep (2 * talK par.1.1.env.n) par.1.1.env.table (talA par.1.1.env.n)
      par.2 par.1.1.bX par.1.1.mLo par.1.2 st u
  let resFn (p : (FixParam × List (List NnfTok)) × List ℕ) :=
    p.2.foldl (stepFn (parFn p)) ⟨[], 0, p.2.length⟩
  have hfold : ComputableInPolyTime resFn encIn encChooseFreeState := by
    refine (foldlWith_spec (par := parFn) (list := Prod.snd)
      (init := fun p => ⟨[], 0, p.2.length⟩) (step := stepFn)
      (by polytime [parFn]) (snd _ _) (by polytime) pt_chooseFreeStep_talK
      (fun p pre st => st.dec.length ≤ pre.length ∧ (∀ q ∈ st.dec, q.1 ∈ p.2) ∧
        st.freeCount ≤ pre.length ∧ st.rem ≤ p.2.length)
      (fun _ => ⟨by simp, fun _ h => by simp at h, by simp, le_rfl⟩)
      (fun p pre st u hpre hinv => ?_)
      (size := fun p => let L := (encIn p).length; 3 * (L * (2 * (2 * L + 2) + 1)) + 3 * L + 5)
      (polyBounded_enc encIn (fun L => 3 * (L * (2 * (2 * L + 2) + 1)) + 3 * L + 5) (by fun_prop))
      fun p pre st hpre hinv => ?_).1
    · obtain ⟨h1, h2, h3, h4⟩ := hinv
      have hu : u ∈ p.2 := hpre.subset (by simp)
      dsimp only [stepFn, chooseFreeStep]
      split_ifs <;> refine ⟨by simp; omega, fun q hq => ?_, by simp; omega, by simp; omega⟩ <;>
        (rcases List.mem_cons.1 hq with rfl | hq'
         · exact hu
         · exact h2 q hq')
    · set L := (encIn p).length with hL_def
      have hvL := listEncBounded_of_length_le (by rw [hL_def]; enc_len [encIn] :
        (encList encNat p.2).length ≤ L)
      have _ := hpre.length_le
      obtain ⟨h1, h2, h3, h4⟩ := hinv
      have _ : (encDec st.dec).length ≤ L * (2 * (2 * L + 2) + 1) :=
        length_encList_le_mul (encProd encNat encBool) (by have := hvL.1; omega) fun q hq => by
          have := hvL.2 q.1 (h2 q hq)
          enc_len
      have := hvL.1
      enc_len [encChooseFreeState_apply, encChooseFreeStateFields]
  have hJ := listTakeWithInput
    ((filterWith (by polytime : ComputableInPolyTime
        (fun q : List (ℕ × Bool) × ℕ => (q.1.find? fun r => decide (r.1 = q.2)).elim false Prod.snd)
        (encProd encDec encNat) encBool)
      (encChooseFreeState_dec_polyTime hfold) (snd _ _)).of_enc_eq fun p =>
      congrArg (encList encNat) (List.filter_congr fun u _ => by
        rcases h : (resFn p).dec.find? (fun q => decide (q.1 = u)) with _ | ⟨_, _ | _⟩ <;>
          simp [h]) :
      ComputableInPolyTime (fun p => p.2.filter fun u =>
        match (resFn p).dec.find? fun q => decide (q.1 = u) with
        | some (_, true) => true
        | _ => false) encIn (encList encNat))
    (encFixParam_mLo_polyTime (fst _ _).fst')
  exact (hJ.prod (filterWith pt_listNotMem hJ (snd _ _))).of_enc_eq fun _ => rfl

/-! ### Cross-submodule stage step and round-header polynomial-time certificates -/

namespace PolyCompile.Internal

/-- Polynomial-time certificate for `branchWeightedStep`. -/
theorem pt_branchWeightedStep :
    ComputableInPolyTime branchWeightedStep encWeightedNode (encList encWeightedNode) :=
  (by polytime : ComputableInPolyTime (fun p : WeightedNode =>
      if p.vars.isEmpty then [p]
      else [⟨p.vars.tail, restrictNnfToks [(p.vars.headD 0, false)] p.toks, p.weight⟩,
            ⟨p.vars.tail, restrictNnfToks [(p.vars.headD 0, true)] p.toks, p.weight⟩])
    encWeightedNode (encList encWeightedNode)).of_enc_eq fun ⟨vs, _, _⟩ => by cases vs <;> rfl

/-- Polynomial-time certificate for `splitHeavyNode`. -/
theorem pt_splitHeavyNode :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × FormulaNode => splitHeavyNode p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encFormulaNode) encHeavyNode := by
  have hheavy : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × FormulaNode =>
        (((p.2.vars.filter fun v => decide (p.1.2 < varDegToks v p.2.toks)) ++
          p.2.vars).eraseDupsBy fun a b => decide (a = b)).take p.1.1)
      (encProd (encProd encUnary encUnary) encFormulaNode) (encList encNat) :=
    listTakeWithInput
      (eraseDupsByWithInput
        (listAppend' (by polytime [varDegToks]) (encFormulaNode_vars_polyTime (snd _ _)))
        (by polytime)) (fst _ _).fst'
  exact (encHeavyNode_mk_polyTime hheavy
    (filterWith pt_listNotMem hheavy (encFormulaNode_vars_polyTime (snd _ _)))
    (encFormulaNode_toks_polyTime (snd _ _))).of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for `heavyBranchStep`. -/
theorem pt_heavyBranchStep :
    ComputableInPolyTime heavyBranchStep encHeavyNode (encList encHeavyNode) :=
  (by polytime : ComputableInPolyTime (fun p : HeavyNode =>
      if p.heavyVars.isEmpty then [p]
      else [⟨p.heavyVars.tail, p.lightVars, restrictNnfToks [(p.heavyVars.headD 0, false)] p.toks⟩,
            ⟨p.heavyVars.tail, p.lightVars, restrictNnfToks [(p.heavyVars.headD 0, true)] p.toks⟩])
    encHeavyNode (encList encHeavyNode)).of_enc_eq fun ⟨hv, _, _⟩ => by cases hv <;> rfl

/-- Polynomial-time certificate for `fixBranchStep`. -/
theorem pt_fixBranchStep :
    ComputableInPolyTime fixBranchStep encFixNode (encList encFixNode) :=
  (by polytime : ComputableInPolyTime (fun p : FixNode =>
      if p.fixVars.isEmpty then [p]
      else [⟨p.macroToks, p.freeVars, p.fixVars.tail, (p.fixVars.headD 0, false) :: p.rho⟩,
            ⟨p.macroToks, p.freeVars, p.fixVars.tail, (p.fixVars.headD 0, true) :: p.rho⟩])
    encFixNode (encList encFixNode)).of_enc_eq fun ⟨_, _, fv, _⟩ => by cases fv <;> rfl

/-- Polynomial-time certificate for `decompAndChoose` keyed directly by `FixParam`. -/
theorem pt_decompAndChoose :
    ComputableInPolyTime
      (fun p : FixParam × FormulaNode => decompAndChoose p.1.env.n p.1.env.table p.1.bX p.1.mLo p.2)
      (encProd encFixParam encFormulaNode) encFixNode :=
  have hmt : ComputableInPolyTime
      (fun p : FixParam × FormulaNode => macroTreeDecompToks (talK p.1.env.n) p.2.toks)
      (encProd encFixParam encFormulaNode) (encList encMacroTok) := by polytime
  have hjf := pt_chooseFreeSet_talK.comp
    (((fst _ _).prod
      ((by polytime [macroLeafComps] : ComputableInPolyTime macroLeafComps
        (encList encMacroTok) (encList encNnfToks)).comp hmt)).prod
      (encFormulaNode_vars_polyTime (snd _ _)))
  (encFixNode_mk_polyTime hmt hjf.fst' hjf.snd' (const [])).of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for reassembling a `FixNode` into a `FormulaNode`. -/
theorem pt_reassembleFixNode :
    ComputableInPolyTime
      (fun p : RoundEnv × FixNode =>
        (⟨p.2.freeVars,
          reassembleMacroTree (2 * talK p.1.n) p.1.table p.2.rho p.2.macroToks⟩ : FormulaNode))
      (encProd encRoundEnv encFixNode) encFormulaNode := by
  have _ : ComputableInPolyTime
      (fun p : RoundEnv × FixNode =>
        reassembleMacroTree (2 * talK p.1.n) p.1.table p.2.rho p.2.macroToks)
      (encProd encRoundEnv encFixNode) encNnfToks :=
    (pt_reassembleMacroTree_talK.comp
      (((fst _ _).prod (encFixNode_rho_polyTime (snd _ _))).prod
        (encFixNode_macroToks_polyTime (snd _ _)))).of_enc_eq fun _ => rfl
  polytime

@[local fun_prop]
private theorem pt_two_pow_talA_unary :
    ComputableInPolyTime (fun n : ℕ => 2 ^ talA n) encUnary encUnary :=
  binary_to_unary_bounded (binary_two_pow.comp pt_talA)
    (by polytime : ComputableInPolyTime (fun n => n + 4) encUnary encUnary)
    fun n => (two_pow_talA_le n).trans (two_mul_talK_le n)

@[local fun_prop]
private theorem pt_two_pow_eShrink_unary (q : ℕ) :
    ComputableInPolyTime (fun n : ℕ => 2 ^ (2 * talA n - (talA n / (2 * q) + 1)))
      encUnary encUnary :=
  binary_to_unary_bounded (by polytime)
    (by polytime : ComputableInPolyTime (fun n => (n + 4) ^ 2) encUnary encUnary) fun n =>
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans <| by
        rw [show 2 * talA n = talA n * 2 by ring, pow_mul]
        exact Nat.pow_le_pow_left ((two_pow_talA_le n).trans (two_mul_talK_le n)) 2

/-- Bundled polynomial-time certificates for the round-header parameter projections. -/
structure RoundHdrPolyTime (q C_nat : ℕ) : Prop where
  /-- Stopping flag `roundStopFlag q`. -/
  stopFlag : ComputableInPolyTime (roundStopFlag q) encRoundHdr encBool
  /-- Heavy-variable count `h.nCur / 10`. -/
  hCnt : ComputableInPolyTime (fun h : RoundHdr => h.nCur / 10) encRoundHdr encUnary
  /-- Heavy-variable degree threshold `10 * h.lCur / h.nCur`. -/
  dMax : ComputableInPolyTime (fun h : RoundHdr => 10 * h.lCur / h.nCur) encRoundHdr encUnary
  /-- Stage B–D parameter bundle `FixParam`. -/
  fixParam : ComputableInPolyTime
    (fun h : RoundHdr =>
      (⟨h.env, roundBX q C_nat h, (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n),
        (h.nCur - h.nCur / 10) - (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n)⟩ : FixParam))
    encRoundHdr encFixParam
  /-- Next leaf-size threshold `2 * roundBX q C_nat h`. -/
  lNext : ComputableInPolyTime (fun h : RoundHdr => 2 * roundBX q C_nat h) encRoundHdr encUnary
  /-- Surviving free-variable count `mLo` in binary `encNat`. -/
  mLoBin : ComputableInPolyTime
    (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n)) encRoundHdr encNat
  /-- Surviving free-variable count `mLo` in unary `encUnary`. -/
  mLoUnary : ComputableInPolyTime
    (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n)) encRoundHdr encUnary

/-- Construct all round-header polynomial-time certificates for `1 ≤ q`. -/
theorem pt_roundHdrParams (q C_nat : ℕ) (hq : 1 ≤ q) : RoundHdrPolyTime q C_nat := by
  have pt_n := encRoundEnv_n_polyTime (encRoundHdr_env_polyTime id')
  have _ := pt_two_pow_talA_unary.comp pt_n
  have _ := (pt_talM q hq).comp pt_n
  have _ := (pt_two_pow_eShrink_unary q).comp pt_n
  have pt_bX_u : ComputableInPolyTime (roundBX q C_nat) encRoundHdr encUnary := by
    polytime [roundBX]
  have pt_mLo : ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n))
      encRoundHdr encUnary := by polytime
  exact ⟨by polytime [roundStopFlag, talStop], by polytime, by polytime,
    encFixParam_mk_polyTime (by polytime) (unary_to_binary.comp pt_bX_u) pt_mLo (by polytime),
    by polytime, unary_to_binary.comp pt_mLo, pt_mLo⟩

/-- Polynomial-time certificate for keying a `WeightedNode` by its renamed NNF tokens. -/
theorem pt_weightedToKeyTok :
    ComputableInPolyTime
      (fun q : WeightedNode =>
        (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks))
      encWeightedNode (encProd encBits encNnfToks) := by
  have _ : ComputableInPolyTime toksKey encNnfToks encBits :=
    bitsAppend (of_eq fun _ => rfl) (const [true])
  polytime

end PolyCompile.Internal

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
