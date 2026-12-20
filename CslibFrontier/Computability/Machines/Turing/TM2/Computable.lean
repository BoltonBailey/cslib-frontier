/-
Copyright (c) 2026 Christian Reitwiessner, Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
public import CslibFrontier.Computability.Machines.Turing.TM2.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RE
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.RE
import CslibFrontier.Foundations.Data.Nat.Primrec
import CslibFrontier.Foundations.Computability.StateTransition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Computability.Machines.Turing.TM2.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Tactic.PolyTime

/-!
# Computable functions and recursively enumerable sets on multi-tape Turing machines

Every function that is `Computable` in Mathlib's sense is computed by a total binary multi-tape
Turing machine with finitely many states (`Computable.isComputable`), with the binary encoding
`encNat` of the `Encodable` index of its input and output. This is the converse of
`Turing.MultiTapeTM.IsComputable.computable`. Likewise, every predicate that is `REPred` in
Mathlib's sense is recognized by a binary multi-tape Turing machine with finitely many states
(`REPred.isRE`, `Turing.MultiTapeTM.isRE_iff_rePred`), the converse of
`Turing.MultiTapeTM.IsRE.rePred`.

The proof runs Mathlib's compiler of partial recursive codes to stack machines
(`Turing.PartrecToTM2`), on the finite set of labels its runs visit
(`Turing.PartrecToTM2.finProgram`). One step of a stack machine with finite labels, state and
alphabets is computed in polynomial time on encoded configurations
(`Turing.TM2.stepTotal_polyTime`).
A native loop repeats it until the configuration halts (`Turing.TM2.isComputable_of_eval` for
total functions, `Turing.TM2.isRE_of_eval_dom` for halting domains via partial iteration
`Turing.MultiTapeTM.exists_partial_iterateWhile`). The loop needs no bound on the number of steps
or the size of the stacks.

## Main results

* `Turing.TM2.isComputable_of_eval`: a halting run of a stack machine with finite labels, state
  and alphabets, from a configuration computed in polynomial time, is computed by a total machine.
* `Turing.TM2.isRE_of_eval_dom`: the halting domain of a stack machine with finite labels, state
  and alphabets, from a configuration computed in polynomial time, is recursively enumerable.
* `Computable.isComputable`: computable functions are computable by total multi-tape machines.
* `Turing.MultiTapeTM.isComputable_iff_computable`: with these encodings, computability by total
  multi-tape machines is Mathlib's computability.
* `REPred.isRE_comp`, `REPred.isRE`: recursively enumerable predicates are recognized by
  multi-tape machines.
* `Turing.MultiTapeTM.isRE_iff_rePred`: with these encodings, recursive enumerability by
  multi-tape machines is Mathlib's `REPred`.
-/

public section

namespace Turing.TM2

open MultiTapeTM ComputableInPolyTime StateTransition Cslib.ForMathlib.StateTransition
open Cslib.ForMathlib.StateTransition.EvalsTo (iterate_getD)

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {M : Λ → Stmt Γ Λ σ}

/-- **Halting stack-machine runs are natively computable.** Suppose a stack machine with finite
labels, state and alphabets halts from a configuration `start a` computed in polynomial time, and a
polynomial-time `read` of the halted configuration is the encoded value `f a`. Then `f` is computed
by a total binary multi-tape machine. No bound on the running time or the stacks is assumed. -/
theorem isComputable_of_eval [Fintype K] [Finite Λ] [Finite σ] [∀ k, Finite (Γ k)]
    {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {start : α → Cfg Γ Λ σ} {read : Cfg Γ Λ σ → List Bool}
    (hstart : ComputableInPolyTime start encIn encCfg)
    (hread : ComputableInPolyTime read encCfg encBits)
    (hf : ∀ a, ∃ b ∈ StateTransition.eval (step M) (start a), read b = encOut (f a)) :
    IsComputable f encIn encOut := by
  choose b hb hread_eq using hf
  have hrun (a : α) :
      ∃ T, (stepTotal M)^[T] (start a) = b a ∧
        ∀ n < T, ((stepTotal M)^[n] (start a)).l.isSome := by
    obtain ⟨run⟩ := reaches_iff_nonempty_evalsTo.mp (mem_eval.1 (hb a)).1
    rw [funext (stepTotal_of_step M)]
    exact ⟨run.steps, (iterate_getD run).1, fun n hn =>
      label_isSome_of_step ((iterate_getD run).2 n hn)⟩
  choose T hT hlt using hrun
  have hiter (a : α) := iterate_haltRound (M := M) (hlt a)
  have hhalt (a : α) : (b a).l = none := by
    rcases hba : b a with ⟨_ | _, _, _⟩
    · rfl
    · exact absurd (hba ▸ (mem_eval.1 (hb a)).2) (by simp [step])
  let fin : Option (Cfg Γ Λ σ) → List Bool := fun o => (o.map read).getD []
  have hfin : ComputableInPolyTime fin (encSilentOption encCfg) encBits :=
    optionGetDWithInput (optionMapWithInput (f := fun _ c => read c) id'
      (hread.comp (snd _ _))) (const [])
  obtain ⟨c, d, hc⟩ := exists_computableInTimeAndSpace_iterateWhile
    (init := fun a => some (start a)) (step := haltRound M) (fin := fin)
    ((optionSome encCfg).comp hstart) haltRound_polyTime hfin (r := T)
    (l := fun a => (Finset.range (T a + 1)).sup fun n =>
      (encSilentOption encCfg ((haltRound M)^[n] (some (start a)))).length)
    (fun a n hn => Finset.le_sup (f := fun n =>
      (encSilentOption encCfg ((haltRound M)^[n] (some (start a)))).length)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
    (fun a n hn => by rw [hiter a (n + 1) hn]; simp)
    (fun a => by
      rw [Function.iterate_succ_apply', hiter a (T a) le_rfl, hT a]
      simp [haltRound, hhalt a])
  obtain ⟨k, State, hState, tm, htm⟩ := hc
  exact ComputableInTimeAndSpace.isComputable ⟨k, State, hState, tm, fun a => by
    simpa [fin, hiter a (T a) le_rfl, hT a, hread_eq a] using htm a⟩

private lemma eval_dom_of_iterate_label_eq_none (c₀ : Cfg Γ Λ σ) {m : ℕ}
    (hm : ((stepTotal M)^[m] c₀).l = none) :
    (StateTransition.eval (step M) c₀).Dom := by
  obtain ⟨h, -⟩ := (iterate_getD_eq_iff_evalsToInTime (f := step M) (t := m)).mp
    (congrFun (congrArg (·^[m]) (funext (stepTotal_of_step M)).symm) c₀)
  refine Part.dom_iff_mem.mpr ⟨_, mem_eval.mpr ⟨reaches_iff_nonempty_evalsTo.mpr ⟨h.toEvalsTo⟩, ?_⟩⟩
  rcases hb : (stepTotal M)^[m] c₀ with ⟨_ | _, _, _⟩ <;> simp_all [step]

/-- **Stack-machine halting domains are recursively enumerable.** Suppose a stack machine with
finite labels, state and alphabets starts from a configuration `start a` computed in polynomial
time. Then the set of inputs `a` from which the run halts is recursively enumerable under `encIn`.
-/
theorem isRE_of_eval_dom [Fintype K] [Finite Λ] [Finite σ] [∀ k, Finite (Γ k)]
    {α : Type} {encIn : α ↪ List Bool} {start : α → Cfg Γ Λ σ}
    (hstart : ComputableInPolyTime start encIn encCfg) :
    IsRE {a | (StateTransition.eval (step M) (start a)).Dom} encIn := by
  obtain ⟨k, State, hState, tm, _, _, hterm, hdiv⟩ := exists_partial_iterateWhile
    (encState := encSilentOption encCfg) (encOut := encBits)
    (init := fun a => some (start a)) (step := haltRound M) (fin := fun _ => [])
    ((optionSome encCfg).comp hstart) haltRound_polyTime (const [])
  refine ⟨k, State, hState, tm, fun a => ⟨fun hdom => ?_, fun hhalt => ?_⟩⟩
  · obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨run⟩ := reaches_iff_nonempty_evalsTo.mp (mem_eval.1 hb).1
    have hT : (stepTotal M)^[run.steps] (start a) = b := by
      rw [funext (stepTotal_of_step M)]
      exact (iterate_getD run).1
    have hlt : ∀ n < run.steps, ((stepTotal M)^[n] (start a)).l.isSome := fun n hn => by
      rw [funext (stepTotal_of_step M)]
      exact label_isSome_of_step ((iterate_getD run).2 n hn)
    have hiter := iterate_haltRound (M := M) hlt
    have hhalt_b : b.l = none := by
      rcases hba : b with ⟨_ | _, _, _⟩
      · rfl
      · exact absurd (hba ▸ (mem_eval.1 hb).2) (by simp [step])
    exact (hterm a run.steps
      ((Finset.range (run.steps + 1)).sup fun n =>
        (encSilentOption encCfg ((haltRound M)^[n] (some (start a)))).length)
      (fun n hn => Finset.le_sup (f := fun n =>
        (encSilentOption encCfg ((haltRound M)^[n] (some (start a)))).length)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
      (fun n hn => by rw [hiter (n + 1) hn]; simp)
      (by
        rw [Function.iterate_succ_apply', hiter run.steps le_rfl, hT]
        simp [haltRound, hhalt_b])).1.halts
  · by_contra hndom
    have hsome : ∀ m, ((stepTotal M)^[m] (start a)).l.isSome := by
      intro m
      cases h : ((stepTotal M)^[m] (start a)).l with
      | none => exact absurd (eval_dom_of_iterate_label_eq_none (start a) h) hndom
      | some _ => rfl
    refine hdiv a (fun n => ?_) hhalt
    rw [iterate_haltRound (M := M) (T := n + 1) (fun m _ => hsome m) (n + 1) le_rfl]
    simp

end Turing.TM2

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Turing.PartrecToTM2

/-- The digits of an encoded number on the main stack, without the list separator. -/
private def readDigits (c : ToPartrec.Code) :
    TM2.Cfg (fun _ : K' => Γ') (Label c) (Option Γ') → List Bool :=
  fun cfg => ((cfg.stk K'.main).filter fun x => x != Γ'.cons).map fun x => x == Γ'.bit1

private theorem readDigits_halt (c : ToPartrec.Code) (n : ℕ)
    (cfg : TM2.Cfg (fun _ : K' => Γ') (Label c) (Option Γ'))
    (h : cfg.mapLabel Subtype.val = halt [n]) : readDigits c cfg = n.bits := by
  have hstk : cfg.stk K'.main = trList [n] := by
    simpa [halt, TM2.Cfg.mapLabel] using congrFun (congrArg TM2.Cfg.stk h) K'.main
  rw [readDigits, hstk, trList, trList, trNat_eq_map_bits]
  simp only [List.filter_append, List.map_append, List.filter_map, List.map_map]
  rw [List.filter_eq_self.2 fun b _ => by cases b <;> rfl,
    List.map_congr_left (g := id) fun b _ => by cases b <;> rfl]
  simp

private theorem finInit_polyTime {α : Type} {encIn : α ↪ List Bool}
    (c : ToPartrec.Code) {f : α → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun a : α => finInit c [f a]) encIn TM2.encCfg := by
  have hbits : ComputableInPolyTime (fun a : α => (f a).bits) encIn encBits :=
    hf.of_enc_eq fun _ => rfl
  refine TM2.cfg_mk (by polytime [init]) (by polytime [init])
    (ComputableInPolyTime.dpi fun k => ?_)
  cases k
  · simpa [finInit, init, TM2.Cfg.mapLabel, trList, trNat_eq_map_bits] using
      (by polytime : ComputableInPolyTime
        (fun a : α => (f a).bits.map (fun b => if b then Γ'.bit1 else Γ'.bit0) ++
          [Γ'.cons]) encIn (encList (encFinite Γ')))
  all_goals polytime [init]

/-- **Computable functions are computed by multi-tape Turing machines.** A function that is
`Computable` in Mathlib's sense is computed by a total binary multi-tape Turing machine with
finitely many states, from the binary digits `encNat` of the `Encodable` index of the input to
those of the output. This is the converse of `Turing.MultiTapeTM.IsComputable.computable`. -/
theorem Computable.isComputable {α β : Type} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Computable f) :
    IsComputable f ((Encodable.encode' α).trans encNat) ((Encodable.encode' β).trans encNat) := by
  let g : ℕ → ℕ := fun n =>
    ((Encodable.decode (α := α) n).map fun a => Encodable.encode (f a)).getD 0
  have hg : Computable g :=
    Computable.option_getD (Computable.option_map Computable.decode
      ((Computable.encode.comp hf).comp Computable.snd).to₂) (Computable.const 0)
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  have heval (a : α) : c.eval [Encodable.encode a] = pure [Encodable.encode (f a)] := by
    simpa [g, Encodable.encodek, List.Vector.head] using hc ⟨[Encodable.encode a], rfl⟩
  refine Turing.TM2.isComputable_of_eval (M := finProgram c)
    (start := fun a => finInit c [Encodable.encode a]) (read := readDigits c)
    (finInit_polyTime c (ComputableInPolyTime.of_eq fun _ => rfl))
    (by polytime [readDigits]) fun a => ?_
  have h : halt [Encodable.encode (f a)] ∈ halt <$> c.eval [Encodable.encode a] := by
    rw [heval a]
    exact Part.mem_map halt (Part.mem_some _)
  rw [← eval_finProgram] at h
  obtain ⟨b, hb, hbhalt⟩ := (Part.mem_map_iff _).1 h
  exact ⟨b, hb, readDigits_halt c _ b hbhalt⟩

/-- **Computability by multi-tape machines is computability.** With the binary digits `encNat` of
the `Encodable` index of the input and output, a function is computed by a total binary
multi-tape Turing machine with finitely many states exactly when it is `Computable`. -/
theorem Turing.MultiTapeTM.isComputable_iff_computable {α β : Type} [Primcodable α]
    [Primcodable β] {f : α → β} :
    IsComputable f ((Encodable.encode' α).trans encNat) ((Encodable.encode' β).trans encNat) ↔
      Computable f := by
  refine ⟨fun h => ?_, Computable.isComputable⟩
  have hbits := h.computable_enc (primrec_bits.comp Primrec.encode).to_comp
  exact Computable.encode_iff.1 ((Primrec.list_foldr_nat_bit.to_comp.comp hbits).of_eq fun a => by
    simp [encNat_apply, Encodable.encode'])

/-- **Preimages of `REPred` predicates along polynomial-time maps into `encNat` are natively
recursively enumerable.** -/
theorem REPred.isRE_comp {α β : Type} [Primcodable β] {encIn : α ↪ List Bool}
    {p : β → Prop} {f : α → β} (hp : REPred p)
    (hf : ComputableInPolyTime f encIn ((Encodable.encode' β).trans encNat)) :
    IsRE {a | p (f a)} encIn := by
  let g : ℕ →. ℕ := fun n =>
    (Part.ofOption (Encodable.decode (α := β) n)).bind fun b =>
      (Part.assert (p b) fun _ => Part.some ()).map fun _ => 0
  have hg : Partrec g :=
    Computable.decode.ofOption.bind
      ((hp.comp Computable.snd).map (Computable.const 0).to₂)
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  have hfNat : ComputableInPolyTime (fun a => Encodable.encode (f a)) encIn encNat :=
    hf.of_enc_eq fun _ => rfl
  convert Turing.TM2.isRE_of_eval_dom (M := finProgram c) (finInit_polyTime c hfNat) using 1
  ext a
  have hev := congrArg Part.Dom (eval_finProgram c [Encodable.encode (f a)])
  have hca : c.eval [Encodable.encode (f a)] = pure <$> g (Encodable.encode (f a)) := by
    simpa [List.Vector.head] using hc ⟨[Encodable.encode (f a)], rfl⟩
  change p (f a) ↔ (StateTransition.eval (TM2.step (finProgram c))
    (finInit c [Encodable.encode (f a)])).Dom
  rw [show (StateTransition.eval (TM2.step (finProgram c))
    (finInit c [Encodable.encode (f a)])).Dom =
    (TM2.Cfg.mapLabel Subtype.val <$> StateTransition.eval (TM2.step (finProgram c))
      (finInit c [Encodable.encode (f a)])).Dom from rfl, hev]
  change p (f a) ↔ (c.eval [Encodable.encode (f a)]).Dom
  rw [hca]
  change p (f a) ↔ (g (Encodable.encode (f a))).Dom
  simp [g, Encodable.encodek, Part.assert]

/-- **Recursively enumerable predicates are recognized by multi-tape Turing machines.** A predicate
that is `REPred` in Mathlib's sense is recognized by a binary multi-tape Turing machine with
finitely many states, with the binary digits `encNat` of the `Encodable` index of the input. This
is the converse of `Turing.MultiTapeTM.IsRE.rePred`. -/
theorem REPred.isRE {α : Type} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    IsRE {a | p a} ((Encodable.encode' α).trans encNat) :=
  hp.isRE_comp ComputableInPolyTime.id'

/-- **Recursive enumerability by multi-tape machines is Mathlib's `REPred`.** With the binary
digits `encNat` of the `Encodable` index, a set is recognized by a binary multi-tape Turing
machine with finitely many states exactly when membership in it is `REPred`. -/
theorem Turing.MultiTapeTM.isRE_iff_rePred {α : Type} [Primcodable α] {L : Set α} :
    IsRE L ((Encodable.encode' α).trans encNat) ↔ REPred (· ∈ L) :=
  ⟨fun h => h.rePred (primrec_bits.comp Primrec.encode).to_comp, REPred.isRE⟩
