/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate
-- Preserve the compiler and bounds from crei:crei/tidy-universal @9cce4cc7.
-- vendored: `spaceUsed` is `space` since cslib #1133; `transformsTapes_inputFromWord` is
-- `transformsTapes_inputFromWord_fun`, as the name is taken by a run-path lemma here; `flagWord`
-- is `stepFlagWord`, as `Encodings/MultiPass` declares the same function

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.StepMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
public import CslibFrontier.Computability.Machines.Turing.MultiTape.StepMachine.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Foundations.Data.Fin.Embedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Step machines with plain resource certificates

The halting test, step and initial state have charged plain resource certificates. Their
realizing machines are normalized only within this internal compiler proof. The input head stays
where the step machine has it between rounds, so each round pays for its callbacks and state,
not a new traversal of the whole input.

Whole-run conclusions use independent, uncharged `ComputableInO` bounds. An emitter may write
an unbounded output with constant workspace; no bound on the whole output is added.

## Main definitions

* `Turing.MultiTapeTM.encPeek`: the unchanged encoding used by the compiler.
* `Turing.StepMachine.encAction`: the action encoding with a framed state and move.
* `Turing.StepMachine.ResourceCertificate`: charged plain certificates for halt and step.

## Main results

* `Turing.StepMachine.ResourceCertificate.computableInO_of_init`: compile a computed initial
  state, retaining the original time/workspace formulas and halting/output hypotheses.
* `Turing.StepMachine.ResourceCertificate.computableInO`: the fixed-initial-state case.
-/

namespace Turing.StepMachine

open MultiTapeTM

variable {σ : Type}

/-- The framed next state and framed head movement, followed by the emitted Boolean word. -/
enc_structure encAction (encS : σ ↪ List Bool) : Action σ Bool where
  state : encS,
  move : encSign,
  emit : encBits

end Turing.StepMachine

namespace Turing.MultiTapeTM

open StepMachine

/-! ### A flag as a word -/

/-- A flag as a word: `[true]` if set, blank otherwise. -/
@[expose] public def stepFlagWord (b : Bool) : List Bool := if b then [true] else []

public lemma linear_stepFlagWord :
    ComputableInDegree stepFlagWord encBool encBits 1 1 :=
  (ComputableInDegree.of_finite stepFlagWord).mono

@[simp] public lemma moveOfCell_encSign (m : SignType) : moveOfCell (encSign m).head? = m := by
  cases m <;> rfl

/-- A value behind the symbol under the input head, recorded by `peekWord`. -/
@[expose] public def encPeek {τ : Type*} (enc : τ ↪ List Bool) : Option Bool × τ ↪ List Bool :=
  ⟨fun p => peekWord p.1 ++ enc p.2, fun p q h => by
    have h₂ := List.append_inj h rfl
    exact Prod.ext (peekWord_injective h₂.1) (enc.injective h₂.2)⟩

@[simp] public lemma encPeek_apply {τ : Type*} (enc : τ ↪ List Bool) (p : Option Bool × τ) :
    encPeek enc p = peekWord p.1 ++ enc p.2 := rfl

/-! ### Converting to and from `encPeek` -/

/-- Reads the symbol recorded in the first two cells. -/
@[simps q₀ step final]
def peekSymT : Transducer Bool (Fin 4) where
  q₀ := 0
  step q b := match q, b with
    | 0, false => (1, [])
    | 0, true => (2, [])
    | 2, b => (3, [true, b])
    | _, _ => (3, [])
  final _ := []
  length_step_le q b := by split <;> simp
  length_final_le _ := by simp

lemma peekSymT_run_three (w : List Bool) : peekSymT.run 3 w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]

/-- Puts the two cells of `slot` in front, with one symbol of delay. -/
@[simps q₀ step final]
def slotT : Transducer Bool (Option Bool) where
  q₀ := none
  step q b := (some b, q.elim [false, false] fun c => [c])
  final q := q.elim [false, false] fun c => [c]
  length_step_le q b := by cases q <;> simp
  length_final_le q := by cases q <;> simp

lemma slotT_run_some (c : Bool) (w : List Bool) : slotT.run (some c) w = c :: w := by
  induction w generalizing c with
  | nil => rfl
  | cons b w ih => simp [ih]

open ComputableInOWithOutput

variable {τ : Type} {enc : τ ↪ List Bool}

/-- The value behind the recorded symbol. -/
public lemma peek_snd : ComputableInOWithOutput Prod.snd (encPeek enc) enc
    (fun p => (encPeek enc p).length) fun p => (encPeek enc p).length :=
  of_linear (ComputableInDegree.of_transducer (Transducer.dropPrefix 2) fun p => by
    rw [Transducer.run_dropPrefix]
    obtain ⟨_ | b, t⟩ := p <;> rfl)

/-- The recorded symbol. -/
public lemma peek_fst : ComputableInOWithOutput Prod.fst (encPeek enc) (encSilentOption encBool)
    (fun p => (encPeek enc p).length) fun p => (encPeek enc p).length :=
  of_linear (ComputableInDegree.of_transducer peekSymT fun p => by
    obtain ⟨_ | b, t⟩ := p <;> simp [peekWord, peekSymT_run_three])

/-- No symbol recorded in front of a value. -/
public lemma peek_none :
    ComputableInOWithOutput (fun t => ((none : Option Bool), t)) enc (encPeek enc)
    (fun t => (enc t).length) fun t => (enc t).length :=
  of_linear (ComputableInDegree.of_transducer slotT fun t => by
    cases h : enc t with
    | nil => simp [h, peekWord]
    | cons b w => simp [h, peekWord, slotT_run_some])

/-! ### The parts of a round -/

section Parts

variable {σ : Type} {encS : σ ↪ List Bool} {halt : σ → Bool}
  {step : σ → Option Bool → StepMachine.Action σ Bool} {TH SH : σ → ℕ}
  {TS SS : σ × Option Bool → ℕ}

/-- The state and its pending move. -/
public abbrev encAug (encS : σ ↪ List Bool) : σ × SignType ↪ List Bool := encProd encS encSign

/-- The step, read from the state behind the symbol under the input head. -/
lemma step_peek_inO
    (hstep : ComputableInOWithOutput (fun p : σ × Option Bool => step p.1 p.2)
      (encProd encS (encSilentOption encBool)) (encAction encS) TS SS) :
    ComputableInOWithOutput (fun p : Option Bool × (σ × SignType) => step p.2.1 p.1)
      (encPeek (encAug encS)) (encAction encS)
      (fun p => (encPeek (encAug encS) p).length + (encPeek (encAug encS) p).length +
        TS (p.2.1, p.1))
      fun p => (encPeek (encAug encS) p).length + (encPeek (encAug encS) p).length +
        SS (p.2.1, p.1) :=
  hstep.comp (peek_snd.fst'.prod peek_fst)

end Parts

/-- The time of a step machine, simplified. -/
lemma step_time_le (cI D TI w R Tm L P₁ P₂ S : ℕ) (hcI : cI ≤ D) (hD : 100 ≤ D)
    (hP₁ : P₁ ≤ 2 * L + 4) (hP₂ : P₂ ≤ 2 * L + 4) (hS : S ≤ R * (100 * (D * (Tm + L + 1)))) :
    cI * (TI + w + 1) + P₁ + 2 + (D * (Tm + 2 * L + 5) + 7) + (S + 1 + (3 * (P₂ + 1) + (w + 2)))
      ≤ 1000 * D * D * (TI + (R + 1) * (Tm + L + 1) + w) := by
  set Y := TI + (R + 1) * (Tm + L + 1) + w
  have hX : Tm + L + 1 ≤ Y := by grind
  have hRX : R * (Tm + L + 1) ≤ Y := by grind
  have h₁ : cI * (TI + w + 1) ≤ D * (2 * Y) := Nat.mul_le_mul hcI (by omega)
  have h₂ : D * (Tm + 2 * L + 5) ≤ D * (5 * Y) := Nat.mul_le_mul_left _ (by omega)
  have h₃ : S ≤ 100 * (D * Y) := hS.trans (by
    calc R * (100 * (D * (Tm + L + 1))) = 100 * (D * (R * (Tm + L + 1))) := by ring
      _ ≤ 100 * (D * Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRX))
  have hY : 1 ≤ Y := by omega
  have h₄ : D * Y ≤ D * D * Y := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h₅ : Y ≤ D * Y := Nat.le_mul_of_pos_left _ (by omega)
  have e : D * (2 * Y) = 2 * (D * Y) := by ring
  have e' : D * (5 * Y) = 5 * (D * Y) := by ring
  have e'' : 1000 * D * D * Y = 1000 * (D * D * Y) := by ring
  rw [e'']
  omega

/-- The space of a step machine, simplified. -/
lemma step_space_le (cI D SI Sm L K P P₂ sR : ℕ) (hcI : cI ≤ D) (hD : 100 ≤ D) (hK : K ≤ D)
    (hP : P ≤ 2 * L + 4) (hP₂ : P₂ ≤ 2 * L + 4) (hsR : sR ≤ 200 * (D * (Sm + L + 1))) :
    cI * (SI + 0 + 1) + 2 * P + 2 * K + 3 + (D * (Sm + 2 * L + 5) + 4 * L + 30 + 4 * K) +
      (2 * K * sR + K + (P₂ + 1 + K + K)) ≤ 1000 * D * D * (SI + Sm + L + 1) := by
  set Y := SI + Sm + L + 1
  have h₁ : cI * (SI + 0 + 1) ≤ D * Y := Nat.mul_le_mul hcI (by omega)
  have h₂ : D * (Sm + 2 * L + 5) ≤ D * (5 * Y) := Nat.mul_le_mul_left _ (by omega)
  have h₃ : 2 * K * sR ≤ 2 * D * (200 * (D * Y)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) (hsR.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (by omega))))
  have hY : 1 ≤ Y := by omega
  have h₅ : Y ≤ D * Y := Nat.le_mul_of_pos_left _ (by omega)
  have h₄ : D * Y ≤ D * D * Y := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have e : 2 * D * (200 * (D * Y)) = 400 * (D * D * Y) := by ring
  have e' : D * (5 * Y) = 5 * (D * Y) := by ring
  have e'' : 1000 * D * D * Y = 1000 * (D * D * Y) := by ring
  have h₆ : D ≤ D * Y := Nat.le_mul_of_pos_right _ hY
  rw [e] at h₃
  rw [e'] at h₂
  rw [e'']
  omega

/-! ### The theorem -/

/-- The step machine on words: write the initial state with `I` and the flag with `Cm`, run rounds
while the flag is not blank, then clear tape `V` and rewind the input. -/
private noncomputable def stepTM {K : ℕ} {SI SE SN SM SC : Type*} (I : MultiTapeTM K Bool SI)
    (E : MultiTapeTM K Bool SE) (Nm : MultiTapeTM K Bool SN) (Mm : MultiTapeTM K Bool SM)
    (Cm : MultiTapeTM K Bool SC) (V N F C M : Fin K) (hVN : V ≠ N) (hVF : V ≠ F) (hNF : N ≠ F) :=
  (I.seq Cm).seq ((whileCond (fun _ w => (w C).isSome) (stepRound E Nm Mm Cm V N F C M hVN hVF
    hNF)).seq (((clearWork Bool).extendTapes (tapeEmb V)).freezeInput.seq (rewindInputOn K Bool)))

/-- **The step machine on words.** If `I` writes the initial state `ws 0` and, for every round
`n`, from the state `ws n` behind the symbol under the input head at `ps n`, `E` emits `es n` and
`Nm` computes the next state, from which `Mm` writes the move `ms n` that takes the input head to
`ps (n + 1)`, and `Cm` writes from every state `ws n` a flag `cs n` that is blank exactly after the
last round `rounds`, then `stepTM` emits the words `es n`, tidily. -/
private theorem computesTidily_stepTM {K : ℕ} {SI SE SN SM SC : Type*} {I : MultiTapeTM K Bool SI}
    {E : MultiTapeTM K Bool SE} {Nm : MultiTapeTM K Bool SN} {Mm : MultiTapeTM K Bool SM}
    {Cm : MultiTapeTM K Bool SC} {V N F C M : Fin K}
    (hVN : V ≠ N) (hVF : V ≠ F) (hNF : N ≠ F) (hVC : V ≠ C)
    (hVM : V ≠ M) (x : List Bool) (rounds : ℕ) (ws es ms cs : ℕ → List Bool)
    (ps : ℕ → Fin (x.length + 2)) (hp₀ : ps 0 = 1)
    (hps : ∀ n < rounds, ps (n + 1) = moveInputPos (ps n) (moveOfCell (ms n).head?))
    (hcs : ∀ n < rounds, cs n ≠ []) (hlast : cs rounds = [])
    {tI sI sR : ℕ} {tE sE tN sN tM sM tC sC : ℕ → ℕ}
    (hI : TransformsTapes I (fun inp ws => inp = x ∧ ws = fun _ => [])
      (fun _ _ ws' em => ws' = Function.update (fun _ => []) V (slot ++ ws 0) ∧ em = []) tI sI)
    (hE : ∀ n < rounds, TransformsTapes E (fun _ v => v = Function.update (fun _ => []) V
        (peekWord (inputSymbolAt x (ps n)) ++ ws n))
      (fun _ v v' em => v' = v ∧ em = es n) (tE n) (sE n))
    (hN : ∀ n < rounds, TransformsTapes Nm (fun _ v => v = Function.update (fun _ => []) V
        (peekWord (inputSymbolAt x (ps n)) ++ ws n))
      (fun _ v v' em => v' = Function.update v N (slot ++ ws (n + 1)) ∧ em = []) (tN n) (sN n))
    (hM : ∀ n < rounds, TransformsTapes Mm
      (fun _ v => v = Function.update (fun _ => []) V (slot ++ ws (n + 1)))
      (fun _ v v' em => v' = Function.update v M (ms n) ∧ em = []) (tM n) (sM n))
    (hC : ∀ n ≤ rounds, TransformsTapes Cm
      (fun _ v => v = Function.update (fun _ => []) V (slot ++ ws n))
      (fun _ v v' em => v' = Function.update v C (cs n) ∧ em = []) (tC n) (sC n))
    (hsR : ∀ n < rounds, stepRoundSpace K (cs n).length
      (peekWord (inputSymbolAt x (ps n)) ++ ws n).length (slot ++ ws (n + 1)).length
        (ms n).length (sE n) (sN n) (sM n) (sC (n + 1)) ≤ sR) :
    (stepTM I E Nm Mm Cm V N F C M hVN hVF hNF).ComputesTidilyInTimeAndSpace x
      ((List.range rounds).map es).flatten
      ((tI + tC 0) + ((∑ n ∈ Finset.range rounds, (stepRoundTime (cs n).length
        (peekWord (inputSymbolAt x (ps n)) ++ ws n).length (slot ++ ws (n + 1)).length
          (ms n).length (tE n) (tN n) (tM n) (tC (n + 1)) + 1) + 1) +
        (3 * ((slot ++ ws rounds).length + 1) + (x.length + 2))))
      ((sI + sC 0) + ((2 * K * sR + K) + ((slot ++ ws rounds).length + 1 + K + K))) := by
  -- the rounds
  let P (n : ℕ) (inp : List Bool) (p : Fin (inp.length + 2)) (v : Fin K → List Bool)
      (em : List Bool) : Prop :=
    inp = x ∧ p.val = (ps n).val ∧ v = stepTapes V C (ws n) (cs n) ∧
      em = ((List.range n).map es).flatten
  have hround : ∀ n < rounds, ∀ acc, TransformsTapesAt (stepRound E Nm Mm Cm V N F C M hVN hVF hNF)
      (fun inp p v => P n inp p v acc) (fun inp _ _ p' v' e => P (n + 1) inp p' v' (acc ++ e))
      (stepRoundTime (cs n).length (peekWord (inputSymbolAt x (ps n)) ++ ws n).length
        (slot ++ ws (n + 1)).length (ms n).length (tE n) (tN n) (tM n) (tC (n + 1))) sR := by
    intro n hn acc
    refine (transformsTapesAt_stepRound hVN hVF hNF hVC hVM x (ps n) (c := cs n) (hE n hn)
      (hN n hn) (hM n hn) (hC (n + 1) hn)).imp (fun _ _ _ ⟨hin, hp, hv, _⟩ => ⟨hin, hp, hv⟩) ?_
      le_rfl (hsR n hn)
    rintro _ _ _ _ _ _ ⟨-, -, -, rfl⟩ ⟨hin, hp, hv, rfl⟩
    exact ⟨hin, by rw [hp, hps n hn], hv, by simp [List.range_succ]⟩
  have hmore : ∀ n < rounds, ∀ inp p v em, P n inp p v em →
      condAt (fun _ w => (w C).isSome) inp p v := by
    rintro n hn inp p v em ⟨-, -, rfl, -⟩
    obtain ⟨b, l, hbl⟩ := List.exists_cons_of_ne_nil (hcs n hn)
    simp [condAt, stepTapes, hbl]
  have hloop := transformsTapesAt_whileCond hround hmore
    (R := fun inp _ v em => inp = x ∧ v = Function.update (fun _ => []) V (slot ++ ws rounds) ∧
      em = ((List.range rounds).map es).flatten)
    (fun _ _ _ _ ⟨hin, _, hv, he⟩ => ⟨by simp [condAt, hv, stepTapes, hlast], hin,
      by simp [hv, stepTapes, hlast, hVC.symm], he⟩)
  -- clear the state and rewind the input
  have hclear := ((transformsTapes_clearWork_tapeEmb V (slot ++ ws rounds)).imp
    (P' := fun _ v => v = Function.update (fun _ => []) V (slot ++ ws rounds))
    (Q' := fun _ _ v' em => v' = (fun _ => []) ∧ em = []) (fun _ _ h => by simp [h])
    (fun _ _ _ _ hv ⟨h, he⟩ => ⟨by rw [h, hv]; simp, he⟩) le_rfl le_rfl).freezeInput.imp
    (P' := fun inp _ v => inp = x ∧ v = Function.update (fun _ => []) V (slot ++ ws rounds))
    (fun _ _ _ h => h.2) (fun _ _ _ _ _ _ _ h => h) le_rfl le_rfl
  have hend := transformsTapesAt_seq hclear (transformsTapesAt_rewindInput (k := K) x)
    fun _ _ _ _ _ _ h _ => h.1
  have hmain := transformsTapesAt_seq hloop hend fun _ _ _ _ _ _ _ ⟨hin, hv, _⟩ => ⟨hin, hv⟩
  -- the initial state and flag
  have hstart := transformsTapes_seq hI (hC 0 (Nat.zero_le _)) fun _ _ _ _ _ ⟨h, _⟩ => h
  have hall := transformsTapesAt_seq hstart.transformsTapesAt hmain
    fun _ _ _ p' _ _ ⟨_, hin, _⟩ ⟨hp', _, _, _, ⟨hv₁, _⟩, ⟨hv₂, _⟩, _⟩ =>
      ⟨hin, by simp [hp', hp₀], by rw [hv₂, hv₁]; rfl, by simp⟩
  refine (hall.transformsTapes ?_).imp (fun _ _ ⟨hin, hv⟩ => ⟨rfl, hin, hv⟩) ?_ ?_ ?_
  · rintro _ _ _ _ _ _ ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨hp, -⟩, -⟩, -⟩, -⟩
    exact hp
  · rintro _ _ _ _ _ ⟨_, _, _, _, ⟨-, -, _, _, ⟨-, rfl⟩, ⟨-, rfl⟩, rfl⟩, ⟨_, _, _, _, ⟨-, -, rfl⟩,
      ⟨_, _, _, _, ⟨-, hv, rfl⟩, ⟨-, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨hv, by simp⟩
  · omega
  · omega

/-- **Compile step machines with plain resource-certified components.** Let the step machine
`⟨init x, halt, step⟩` halt on the input `encIn x` after `rounds x` steps with the output
`encOut (g x)`. If `init`, `halt` and `step` have plain resource certificates, then `g` has a tidy
implementation, in time
`O(TI x + (rounds x + 1) * (tMax x + lMax x + 1) + n)` and space `O(SI x + sMax x + lMax x + 1)`,
where `tMax`, `sMax` bound the time and space of `halt` and `step` along the run and `lMax` the
size of the states. The input head is never rewound between steps. -/
private theorem Internal.compileStepMachine {σ γ ω : Type} {encS : σ ↪ List Bool}
    {encIn : γ ↪ List Bool} {encOut : ω ↪ List Bool} (init : γ → σ) (halt : σ → Bool)
    (step : σ → Option Bool → StepMachine.Action σ Bool) (g : γ → ω) (rounds : γ → ℕ)
    {TI SI : γ → ℕ} {TH SH : σ → ℕ} {TS SS : σ × Option Bool → ℕ}
    (hinit : ComputableInOWithOutput init encIn encS TI SI)
    (hhalt : ComputableInOWithOutput halt encS encBool TH SH)
    (hstep : ComputableInOWithOutput (fun p : σ × Option Bool => step p.1 p.2)
      (encProd encS (encSilentOption encBool)) (encAction encS) TS SS)
    (hrounds : ∀ x, (StepMachine.mk (init x) halt step).HaltsAt (encIn x) (rounds x))
    (hg : ∀ x, encOut (g x) =
      ((StepMachine.mk (init x) halt step).run (encIn x) (rounds x)).out)
    {tMax sMax lMax : γ → ℕ}
    (htMax : ∀ x, ∀ i ≤ rounds x,
      TS (((StepMachine.mk (init x) halt step).run (encIn x) i).state, inputSymbolAt (encIn x)
        ((StepMachine.mk (init x) halt step).run (encIn x) i).pos) +
      TH ((StepMachine.mk (init x) halt step).run (encIn x) i).state ≤ tMax x)
    (hsMax : ∀ x, ∀ i ≤ rounds x,
      SS (((StepMachine.mk (init x) halt step).run (encIn x) i).state, inputSymbolAt (encIn x)
        ((StepMachine.mk (init x) halt step).run (encIn x) i).pos) +
      SH ((StepMachine.mk (init x) halt step).run (encIn x) i).state ≤ sMax x)
    (hlMax : ∀ x, ∀ i ≤ rounds x,
      (encS ((StepMachine.mk (init x) halt step).run (encIn x) i).state).length ≤ lMax x) :
    ∃ c, ComputableTidilyInTimeAndSpace g encIn encOut
      (fun x => c * (TI x + (rounds x + 1) * (tMax x + lMax x + 1) + (encIn x).length))
      (fun x => c * (SI x + sMax x + lMax x + 1)) := by
  -- the parts, on the state behind the symbol under the input head
  have hS := step_peek_inO (encS := encS) hstep
  have fE := (encAction_emit_deg encS).inO_one.comp_linear hS
  have fS := (encAction_state_deg encS).inO_one.comp_linear hS
  have fD := (encAction_move_deg encS).inO_one.comp_linear hS
  have fN := peek_none.comp_linear (fS.prod fD)
  have fM := (peek_snd (enc := encAug encS)).snd'
  have fC := (of_linear linear_stepFlagWord).comp_linear
    ((of_linear (ComputableInDegree.of_finite
      (encIn := encBool) (encMid := encBool) fun b : Bool => !b)).comp_linear
      (hhalt.comp (peek_snd (enc := encAug encS)).fst'))
  have fI := (peek_none (enc := encAug encS)).comp_linear
    (hinit.prod (ComputableInOWithOutput.constZero (0 : SignType)))
  obtain ⟨cE, ⟨kE, SE, _, tmE, htmE⟩, -⟩ := Internal.NormalForm.inO fE
  obtain ⟨cN, ⟨kN, SN, _, tmN, htmN⟩, -⟩ := Internal.NormalForm.inO fN
  obtain ⟨cM, ⟨kM, SM, _, tmM, htmM⟩, -⟩ := Internal.NormalForm.inO fM
  obtain ⟨cC, ⟨kC, SC, _, tmC, htmC⟩, -⟩ := Internal.NormalForm.inO fC
  obtain ⟨cI, ⟨kI, SI', _, tmI, htmI⟩, -⟩ := Internal.NormalForm.inO fI
  -- the tapes: those of the machines, then the state `V`, the next state `N`, a flag `F` for
  -- copying, the flag `C` for another round and the move `Mv`
  obtain ⟨M, hM⟩ : ∃ M, M = kI + kE + kN + kM + kC + 8 := ⟨_, rfl⟩
  let V : Fin (M + 5) := ⟨M, by omega⟩
  let N : Fin (M + 5) := ⟨M + 1, by omega⟩
  let F : Fin (M + 5) := ⟨M + 2, by omega⟩
  let C : Fin (M + 5) := ⟨M + 3, by omega⟩
  let Mv : Fin (M + 5) := ⟨M + 4, by omega⟩
  have hVN : V ≠ N := by simp [V, N, Fin.ext_iff]
  have hVF : V ≠ F := by simp [V, F, Fin.ext_iff]
  have hNF : N ≠ F := by simp [N, F, Fin.ext_iff]
  have hVC : V ≠ C := by simp [V, C, Fin.ext_iff]
  have hVM : V ≠ Mv := by simp [V, Mv, Fin.ext_iff]
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (K := M + 5) (by omega) (Fin.last kI) V
  obtain ⟨eE, heE⟩ := Fin.exists_embedding_eq (K := M + 5) (by omega)
    (Fin.natAdd kE (0 : Fin 2)) V
  obtain ⟨eN, heN, heN'⟩ := Fin.exists_embedding_eq₂ (K := M + 5) (by omega)
    (i := Fin.natAdd (kN + 1) (0 : Fin 2)) (o := (Fin.last kN).castAdd 2)
    (by simp [Fin.ext_iff]) hVN
  obtain ⟨eM, heM, heM'⟩ := Fin.exists_embedding_eq₂ (K := M + 5) (by omega)
    (i := Fin.natAdd (kM + 1) (0 : Fin 2)) (o := (Fin.last kM).castAdd 2)
    (by simp [Fin.ext_iff]) hVM
  obtain ⟨eC, heC, heC'⟩ := Fin.exists_embedding_eq₂ (K := M + 5) (by omega)
    (i := Fin.natAdd (kC + 1) (0 : Fin 2)) (o := (Fin.last kC).castAdd 2)
    (by simp [Fin.ext_iff]) hVC
  have hI := transformsTapes_outputToWord htmI heI
  have hE := transformsTapes_inputFromWord_fun htmE heE
  have hN := transformsTapes_onWords htmN heN heN'
  have hMm := transformsTapes_onWords htmM heM heM'
  have hC := transformsTapes_onWords (encD := encBits) htmC heC heC'
  set D := cE + cN + cM + cC + cI + M + 100 with hD
  refine ⟨1000 * D * D, _, _, by set_option synthInstance.maxSize 1024 in infer_instance,
    stepTM (tmI.outputToWord.extendTapes eI) ((tmE.inputFromWord true).extendTapes eE)
      ((tmN.onWords true).extendTapes eN) ((tmM.onWords true).extendTapes eM)
      ((tmC.onWords true).extendTapes eC) V N F C Mv hVN hVF hNF, fun x => ?_⟩
  -- the run of the step machine on `x`
  set m := StepMachine.mk (init x) halt step with hm
  set R := rounds x
  set w := encIn x
  let q (i : ℕ) : σ := (m.run w i).state
  let a (i : ℕ) : Option Bool := inputSymbolAt w (m.run w i).pos
  let st (i : ℕ) : StepMachine.Action σ Bool := step (q i) (a i)
  let mv (i : ℕ) : SignType := if i = 0 then 0 else (st (i - 1)).move
  have hnh (i : ℕ) (hi : i < R) : halt (q i) = false := by
    simpa using (hrounds x).2 i hi
  have hrun (i : ℕ) (hi : i < R) : m.run w (i + 1) =
      (st i).apply (m.run w i) :=
    m.run_succ_of_not_halt (hnh i hi)
  have hq (i : ℕ) (hi : i < R) : q (i + 1) = (st i).state :=
    congrArg StepMachine.Cfg.state (hrun i hi)
  -- uniform bounds on the parts
  set L := lMax x
  set Tm := tMax x
  set Sm := sMax x
  have hDK : M + 5 ≤ D := by omega
  have hP (b : Option Bool) (n : ℕ) (hn : n ≤ R) (mm : SignType) :
      (encPeek (encAug encS) (b, (q n, mm))).length ≤ 2 * L + 4 := by
    have : (encS (q n)).length ≤ L := hlMax x n hn
    cases b <;> cases mm <;> simp [peekWord, encSign] <;> omega
  have hst (n : ℕ) (hn : n ≤ R) : TS (q n, a n) + TH (q n) ≤ Tm ∧ SS (q n, a n) + SH (q n) ≤ Sm :=
    ⟨htMax x n hn, hsMax x n hn⟩
  have hfl (n : ℕ) : (stepFlagWord (!halt (q n))).length ≤ 1 := by
    unfold stepFlagWord; split_ifs <;> simp
  have hmv (mm : SignType) : (encSign mm).length ≤ 1 := by cases mm <;> simp [encSign]
  have hPn1 (n : ℕ) (hn : n < R) :
      (encPeek (encProd encS encSign)
        (none, (step (q n) (a n)).state, (step (q n) (a n)).move)).length ≤ 2 * L + 4 := by
    simpa only [hq n hn] using hP none (n + 1) hn (step (q n) (a n)).move
  have hMmBound (n : ℕ) (hn : n < R) :
      cM * ((encPeek (encAug encS) (none, q (n + 1), mv (n + 1))).length + 1) ≤
        D * (2 * L + 5) := by
    have := hP none (n + 1) hn (mv (n + 1))
    exact Nat.mul_le_mul (by omega) (by omega)
  -- Emission reads the step result once. Preparing the next word computes two projections.
  have hstepCost (n : ℕ) (hn : n ≤ R) {v B : ℕ} (hv : v ≤ B) :
      let len := (encPeek (encAug encS) (a n, q n, mv n)).length
      let cost := len + len + v
      cE * (cost + 1) ≤ D * (B + 4 * L + 10) ∧
        cN * (cost + cost + 1) ≤ D * (2 * B + 8 * L + 20) := by
    have := hP (a n) n hn (mv n)
    dsimp only
    constructor <;> apply Nat.mul_le_mul <;> omega
  have hstepBounds (n : ℕ) (hn : n ≤ R) :=
    And.intro (hstepCost n hn (Nat.le_of_add_right_le (hst n hn).1))
      (hstepCost n hn (Nat.le_of_add_right_le (hst n hn).2))
  have hlengths (n : ℕ) (hn : n < R) :
      (peekWord (inputSymbolAt w (m.run w n).pos) ++ encAug encS (q n, mv n)).length ≤ 2 * L + 4 ∧
      (slot ++ encAug encS (q (n + 1), mv (n + 1))).length ≤ 2 * L + 4 ∧
      (stepFlagWord (!halt (q n))).length ≤ 1 ∧ (encSign (st n).move).length ≤ 1 :=
    ⟨hP (a n) n hn.le (mv n), hP none (n + 1) hn (mv (n + 1)), hfl n, hmv _⟩
  have hscaleL : L ≤ D * L := Nat.le_mul_of_pos_left _ (by omega)
  have h := computesTidily_stepTM hVN hVF hNF hVC hVM w R (fun n => encAug encS (q n, mv n))
    (fun n => (st n).emit) (fun n => encSign (st n).move) (fun n => stepFlagWord (!halt (q n)))
    (fun n => (m.run w n).pos) rfl
    (fun n hn => by simp only [hrun n hn, StepMachine.Action.apply, moveOfCell_encSign])
    (fun n hn => by simp [hnh n hn, stepFlagWord])
    (by simpa [stepFlagWord] using (hrounds x).1)
    (hI x)
    (tE := fun _ => D * (Tm + 4 * L + 10) + 4)
    (sE := fun _ => D * (Sm + 4 * L + 10) + 8 * L + 30 + 3 * (M + 5))
    (tN := fun _ => D * (2 * Tm + 8 * L + 20) + 2 * L + 10)
    (sN := fun _ => D * (2 * Sm + 8 * L + 20) + 12 * L + 40 + 4 * (M + 5))
    (tM := fun _ => D * (2 * L + 5) + 7)
    (sM := fun _ => D * (2 * L + 5) + 4 * L + 30 + 4 * (M + 5))
    (tC := fun _ => D * (Tm + 2 * L + 5) + 7)
    (sC := fun _ => D * (Sm + 2 * L + 5) + 4 * L + 30 + 4 * (M + 5))
    (fun n hn => by
      have hlen := hP (a n) n hn.le (mv n)
      obtain ⟨⟨htime, -⟩, ⟨hspace, -⟩⟩ := hstepBounds n hn.le
      refine (hE (a n, (q n, mv n))).mono ?_ ?_ <;>
        dsimp -zeta only <;> omega)
    (fun n hn => by
      have hlen := hP (a n) n hn.le (mv n)
      obtain ⟨⟨-, htime⟩, ⟨-, hspace⟩⟩ := hstepBounds n hn.le
      have hnext := hPn1 n hn
      refine (hN (a n, (q n, mv n))).imp (fun _ _ h => h)
        (fun _ _ _ _ _ ⟨h, he⟩ => ⟨by rw [h]; simp [hq n hn, mv, st, peekWord, slot], he⟩) ?_ ?_ <;>
        dsimp -zeta only [Function.comp_apply] <;> omega)
    (fun n hn => by
      have := hMmBound n hn
      have := hmv (mv (n + 1))
      have := hP none (n + 1) hn (mv (n + 1))
      refine (hMm (none, (q (n + 1), mv (n + 1)))).imp (fun _ _ h => by rw [h]; rfl)
        (fun _ _ _ _ _ ⟨h, he⟩ => ⟨by rw [h]; simp [mv], he⟩) ?_ ?_ <;> dsimp -zeta only <;> omega)
    (fun n hn => by
      let len := (encPeek (encAug encS) (none, q n, mv n)).length
      have hlen : len ≤ 2 * L + 4 := hP none n hn (mv n)
      have hcost {v B : ℕ} (hv : v ≤ B) : cC * (len + v + 1) ≤ D * (B + 2 * L + 5) :=
        Nat.mul_le_mul (by omega) (by omega)
      obtain ⟨ht, hs⟩ := hst n hn
      have htime := hcost (Nat.le_of_add_left_le ht)
      have hspace := hcost (Nat.le_of_add_left_le hs)
      have := hfl n
      dsimp only [len] at htime hspace hlen
      refine (hC (none, (q n, mv n))).imp (fun _ _ h => by rw [h]; rfl)
        (fun _ _ _ _ _ ⟨h, he⟩ => ⟨by rw [h]; rfl, he⟩) ?_ ?_ <;>
        dsimp -zeta only [Function.comp_apply, encBits_apply] <;> omega)
    (sR := 200 * (D * (Sm + L + 1))) (fun n hn => by
      obtain ⟨hu, hv, hc, hm⟩ := hlengths n hn
      simp only [stepRoundSpace, Nat.mul_add, Nat.mul_left_comm D, Nat.mul_one]
      omega)
  rw [hg x, m.out_run fun i hi => hnh i hi]
  -- the bounds
  have hP₁ : (encPeek (encAug encS) (none, (init x, 0))).length ≤ 2 * L + 4 :=
    hP none 0 (Nat.zero_le _) 0
  have hP₂ : (slot ++ encAug encS (q R, mv R)).length ≤ 2 * L + 4 := by
    simpa [slot, peekWord] using hP none R le_rfl (mv R)
  refine h.mono ?_ ?_
  · apply step_time_le cI D (TI x) w.length R Tm L _ _ _ (by omega) (by omega) hP₁ hP₂
    refine (Finset.sum_le_card_nsmul _ _ (100 * (D * (Tm + L + 1))) ?_).trans_eq (by simp)
    intro n hn
    obtain ⟨hu, hv, hc, hm⟩ := hlengths n (Finset.mem_range.mp hn)
    simp only [stepRoundTime, Nat.mul_add, Nat.mul_left_comm D, Nat.mul_one]
    omega
  · exact step_space_le cI D (SI x) Sm L (M + 5) _ _ _ (by omega) (by omega) hDK hP₁ hP₂ le_rfl

end Turing.MultiTapeTM

namespace Turing.StepMachine

open MultiTapeTM

/-- Plain certificates for the halting test and step. Each callback charges its encoded result
to `S`; the whole-run output is not charged to workspace. -/
public structure ResourceCertificate {σ : Type} (m : StepMachine σ Bool Bool) (encS : σ ↪ List Bool)
    (T S : σ → ℕ) : Prop where
  computable_halt : ComputableInOWithOutput m.halt encS encBool T S
  computable_step : ComputableInOWithOutput (fun p : σ × Option Bool => m.step p.1 p.2)
    (encProd encS (encSilentOption encBool)) (encAction encS)
    (fun p => T p.1) fun p => S p.1

/-- The step machine `m` started in the state `s`. -/
@[expose] public def withInit {σ Γ Out : Type*} (m : StepMachine σ Γ Out) (s : σ) :
    StepMachine σ Γ Out :=
  { m with init := s }

/-- **Compile a resource-certified step machine.** If `m`, started in the state
`init x` computed within `TI x` and `SI x`, halts on `encIn x` after `rounds x` steps with the
output `encOut (g x)`, and its steps along the run take time `tMax x` and space `sMax x`, then `g`
is computable in time `O(TI x + (rounds x + 1) * (tMax x + sMax x + SI x + 1) + n)` and
space `O(SI x + sMax x)`: the initial state bounds the states along the run, besides the steps.
-/
public theorem ResourceCertificate.computableInO_of_init {σ γ ω : Type} {encS : σ ↪ List Bool}
    {encIn : γ ↪ List Bool} {encOut : ω ↪ List Bool} {m : StepMachine σ Bool Bool} {T S : σ → ℕ}
    (hm : m.ResourceCertificate encS T S) {init : γ → σ} {TI SI : γ → ℕ}
    (hinit : ComputableInOWithOutput init encIn encS TI SI) (g : γ → ω) (rounds : γ → ℕ)
    (hrounds : ∀ x, (m.withInit (init x)).HaltsAt (encIn x) (rounds x))
    (hg : ∀ x, encOut (g x) = ((m.withInit (init x)).run (encIn x) (rounds x)).out)
    {tMax sMax : γ → ℕ}
    (hmax : ∀ x, ∀ i ≤ rounds x, T ((m.withInit (init x)).run (encIn x) i).state ≤ tMax x ∧
      S ((m.withInit (init x)).run (encIn x) i).state ≤ sMax x) :
    ComputableInO g encIn encOut
      (fun x => TI x + (rounds x + 1) * (tMax x + sMax x + SI x + 1) + (encIn x).length)
      fun x => SI x + sMax x := by
  obtain ⟨cS, hcS⟩ := hm.computable_step.length_le
  obtain ⟨cI, hcI⟩ := hinit.length_le
  -- the states along the run are within the space of the steps before them
  have hlen : ∀ x, ∀ i ≤ rounds x, (encS ((m.withInit (init x)).run (encIn x) i).state).length ≤
      cS * (sMax x + 1) + cI * (SI x + 1) := by
    intro x i hi
    cases i with
    | zero => exact (hcI x).trans (Nat.le_add_left _ _)
    | succ i =>
      have hh : (m.withInit (init x)).halt ((m.withInit (init x)).run (encIn x) i).state =
          false := by simpa using (hrounds x).2 i (by omega)
      rw [(m.withInit (init x)).run_succ_of_not_halt hh]
      have h₁ := hcS (((m.withInit (init x)).run (encIn x) i).state,
        inputSymbolAt (encIn x) ((m.withInit (init x)).run (encIn x) i).pos)
      have h₂ := encAction_state_length_le encS
        (m.step ((m.withInit (init x)).run (encIn x) i).state
          (inputSymbolAt (encIn x) ((m.withInit (init x)).run (encIn x) i).pos))
      have h₃ := Nat.mul_le_mul_left cS (Nat.add_le_add_right (hmax x i (by omega)).2 1)
      dsimp only [withInit, stepAt, Action.apply] at h₁ h₂ h₃ ⊢
      omega
  obtain ⟨c, hc⟩ := MultiTapeTM.Internal.compileStepMachine (encS := encS)
    init m.halt m.step g rounds hinit hm.computable_halt hm.computable_step hrounds hg
    (tMax := fun x => 2 * tMax x) (sMax := fun x => 2 * sMax x)
    (fun x i hi => (Nat.add_le_add (hmax x i hi).1 (hmax x i hi).1).trans_eq (two_mul _).symm)
    (fun x i hi => (Nat.add_le_add (hmax x i hi).2 (hmax x i hi).2).trans_eq (two_mul _).symm)
    hlen
  obtain ⟨k, State, hfinite, tm, htm⟩ := hc
  refine .of_bounds ⟨k, State, hfinite, tm, fun x => (htm x).computesInTimeAndSpace⟩ ?_
    (.const_mul c (.of_le_linear (cS + cI + 3) (cS + cI + 1) fun x => by nlinarith))
  have hR := BigOLe.mul_left (fun x => rounds x + 1)
    (v := fun x => 2 * tMax x + (cS * (sMax x + 1) + cI * (SI x + 1)) + 1)
    (w := fun x => tMax x + sMax x + SI x + 1)
    (.of_le_linear (cS + cI + 2) 0 fun x => by nlinarith) fun _ => by omega
  have hR' := hR.trans_le (w := fun x => TI x + (rounds x + 1) * (tMax x + sMax x + SI x + 1) +
    (encIn x).length) fun x => by omega
  have hTI : TI ≼ fun x => TI x + (rounds x + 1) * (tMax x + sMax x + SI x + 1) +
      (encIn x).length := .of_le fun x => by omega
  have hn : (fun x => (encIn x).length) ≼ fun x => TI x + (rounds x + 1) *
      (tMax x + sMax x + SI x + 1) + (encIn x).length := .of_le fun x => by omega
  bigO

/-- **Compile a resource-certified step machine**, from its initial state: as
`Turing.StepMachine.ResourceCertificate.computableInO_of_init`, in time
`O((rounds x + 1) * (tMax x + sMax x + 1) + n)` and space `O(sMax x)`. -/
public theorem ResourceCertificate.computableInO {σ γ ω : Type} {encS : σ ↪ List Bool}
    {encIn : γ ↪ List Bool} {encOut : ω ↪ List Bool} {m : StepMachine σ Bool Bool} {T S : σ → ℕ}
    (hm : m.ResourceCertificate encS T S) (g : γ → ω) (rounds : γ → ℕ)
    (hrounds : ∀ x, m.HaltsAt (encIn x) (rounds x))
    (hg : ∀ x, encOut (g x) = (m.run (encIn x) (rounds x)).out) {tMax sMax : γ → ℕ}
    (hmax : ∀ x, ∀ i ≤ rounds x,
      T (m.run (encIn x) i).state ≤ tMax x ∧ S (m.run (encIn x) i).state ≤ sMax x) :
    ComputableInO g encIn encOut
      (fun x => (rounds x + 1) * (tMax x + sMax x + 1) + (encIn x).length) sMax :=
  (hm.computableInO_of_init
    (ComputableInOWithOutput.constZero m.init) g rounds hrounds hg hmax).weaken
    (.of_le_linear 2 0 fun x => by simp only [Nat.add_zero]; omega) (.of_le fun x => by omega)

end Turing.StepMachine
