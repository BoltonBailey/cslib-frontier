/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Decision
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCalls
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DecisionSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# The data of an instance as primitives of counter programs with calls

An evaluator of the estimates (`PairedTimeLayerFamily.EvaluatorInLogSpace`) can be given by a
function of the code of an environment and the instance
(`PairedTimeLayerFamily.EvaluatorInLogSpace.of_lists`). Here that function is the value of a
counter program with calls (`Turing.CounterProgram.WithCalls`) on the words of
`PairedTimeLayerFamily.encListsInput`: the code, a list of numbers, then the instance.

* The 24 coordinates of the environment are the initial global registers of the program
  (`PairedTimeLayerFamily.EvaluatorInLogSpace.of_withCalls`). They are charged once, as the list
  is in `of_lists`, and need no primitive.
* The data of the instance are primitives (`Turing.CounterProgram.WithCalls.Prim`), with their
  space on the words of `encListsInput` (`Turing.CounterProgram.WithCalls.Prim.InSpace`): the prime
  modulus `F.modulus c a`, found by prime search, the logarithmic size `F.logSize a`, the primary
  copy of the start vertex, the dimension, the reward (the acceptance bit) of a vertex, and the
  paired ports of a vertex.
* Arithmetic of `ZMod (F.modulus c a)` on representatives below the modulus is arithmetic of
  expressions (`Turing.CounterProgram.Expr`: sums, products and remainders) and needs no primitive.

A port lookup has an optional pair as value; a primitive returns one number, its code
`PairedTimeLayerFamily.portCode`, which a program decodes by a quotient and a remainder.

## Main definitions

* `PairedTimeLayerFamily.encListsInput`: the inputs of an evaluator from lists.
* `PairedTimeLayerFamily.portCode`: the code of an optional pair.
* `PairedTimeLayerFamily.modulusPrim`, `PairedTimeLayerFamily.logSizePrim`,
  `PairedTimeLayerFamily.startCopyPrim`, `PairedTimeLayerFamily.dimPrim`: the data of the instance.
* `PairedTimeLayerFamily.rewardPrim`, `PairedTimeLayerFamily.outCountPrim`,
  `PairedTimeLayerFamily.outPortPrim`, `PairedTimeLayerFamily.inPortPrim`: the reward and the ports
  of a vertex.

## Main results

* `PairedTimeLayerFamily.modulusPrim_inSpace` and the other `…Prim_inSpace`: the primitives are
  computed in the space of primitives.
* `PairedTimeLayerFamily.EvaluatorInLogSpace.of_withCalls`: an evaluator from a counter program
  with calls whose widths and budget are linear in the code and logarithmic in the instance.
-/

public section

open Matrix Cslib.LogSpaceDerandomization Turing Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInSpaceWithOutput Turing.CounterProgram.WithCalls
  Cslib.LogSpaceDerandomization.HierarchyParams
  Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

namespace Cslib.Complexity

variable {α : Type} {enc : α ↪ List Bool}

namespace PairedTimeLayerFamily

/-- The inputs of an evaluator from lists (`PairedTimeLayerFamily.EvaluatorInLogSpace.of_lists`):
a list of numbers, framed, then the instance under `enc`. -/
abbrev encListsInput (enc : α ↪ List Bool) : List ℕ × α ↪ List Bool := encProd (encList encNat) enc

/-! ### Primitives from functions of the instance and the arguments -/

/-- A function of the instance and of a value decoded from the arguments in linear space, computed
in space logarithmic in the length of its input, is a primitive on the words of `encListsInput`. -/
private theorem inSpace_ofArgs {β : Type} {encB : β ↪ List Bool} (d : List ℕ → β)
    (hd : ComputableInSpaceWithOutput d (encList encNat) encB fun l => (encList encNat l).length)
    {g : α × β → ℕ}
    (hg : ComputableInSpaceWithOutput g (encProd enc encB) encNat
      fun z => Nat.log2 (encProd enc encB z).length) :
    (Prim.ofEnc (encListsInput enc) fun z => g (z.2.2, d z.1)).InSpace (encListsInput enc) := by
  apply Prim.inSpace_ofEnc
  have h : CoversContext (encList encNat) (encListsInput enc) fun z =>
      (encList encNat z.1).length + Nat.log2 (encListsInput enc z.2).length := .refl _
  have hf := budget_comp_linear hd (budget_registers h)
  have hg' := hg.comp_logSpace (f := fun q : β × List ℕ × α => (q.2.2, q.1))
    (.pair ((ComputableInLogSpace.snd (encList encNat) enc).comp' (.snd encB _)) (.fst encB _))
  refine budget_let (S := fun x => Nat.log2 (encListsInput enc x).length) hf
    (hg'.weaken ⟨6, fun q => ?_⟩) h (.of_le fun _ => Nat.le_add_left _ _)
  obtain ⟨b, l, a⟩ := q
  dsimp only
  generalize hN : (encListsInput enc (l, a)).length = N
  have hA : (encProd enc encB (a, b)).length = 2 * (enc a).length + 1 + (encB b).length :=
    length_encProd _ _ _
  have hB : (encProd encB (encListsInput enc) (b, l, a)).length = 2 * (encB b).length + 1 + N := by
    rw [length_encProd, hN]
  have h₁ := Nat.log2_add_le_sum (2 * (enc a).length + 1) (encB b).length
  have h₂ := Nat.log2_add_le_sum (2 * (encB b).length + 1) N
  have h₃ := Nat.log2_add_le_sum N N
  have h₄ : 2 * (enc a).length + 1 ≤ N + N := by rw [← hN]; enc_len
  have h₅ := Nat.log2_mono_le h₄
  have h₆ := Nat.log2_le_self (encB b).length
  have h₇ := Nat.log2_le_self (2 * (encB b).length + 1)
  rw [hA, hB]
  omega

/-- A function of the instance, computed in space logarithmic in its length, as a primitive. -/
private theorem inSpace_ofInput {g : α → ℕ}
    (hg : ComputableInSpaceWithOutput g enc encNat fun a => Nat.log2 (enc a).length) :
    (Prim.ofEnc (encListsInput enc) fun z => g z.2.2).InSpace (encListsInput enc) := by
  have := inSpace_ofArgs (enc := enc) (encB := encUnit) (fun _ => ()) (budget_const ())
    (g := fun z => g z.1) ((hg.comp_logSpace (.fst enc encUnit)).weaken ⟨2, fun z => by
      have := Nat.log2_mono_le (show (enc z.1).length ≤ (encProd enc encUnit z).length by enc_len)
      dsimp only
      omega⟩)
  exact this

variable (F : PairedTimeLayerFamily enc)

/-- The length of a value below `2 ^ F.logSize a` is logarithmic in the length of a word that
contains the instance. -/
private theorem exists_length_le {γ : Type} {encC : γ ↪ List Bool} (inst : γ → α)
    (hinst : ∀ x, (enc (inst x)).length ≤ (encC x).length) :
    ∃ L, ∀ x, F.logSize (inst x) ≤ L * (Nat.log2 (encC x).length + 1) := by
  obtain ⟨c, hc⟩ := F.logSize_le
  exact ⟨c, fun x => (hc (inst x)).trans
    (Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.log2_mono_le (hinst x)) 1))⟩

/-! ### The data of the instance -/

/-- The prime modulus `F.modulus c a` of the instance. -/
noncomputable abbrev modulusPrim (c : StartParams) : Prim :=
  .ofEnc (encListsInput enc) fun (_, _, a) => F.modulus c a

theorem modulusPrim_inSpace (c : StartParams) :
    (F.modulusPrim c).InSpace (encListsInput enc) :=
  inSpace_ofInput (F.modulus_inSpace c)

/-- The logarithmic size `F.logSize a` of the instance. -/
noncomputable abbrev logSizePrim : Prim := .ofEnc (encListsInput enc) fun (_, _, a) => F.logSize a

theorem logSizePrim_inSpace : F.logSizePrim.InSpace (encListsInput enc) :=
  inSpace_ofInput F.logSize_inSpace

/-- The primary copy `F.startCopy HP a` of the start vertex. -/
noncomputable abbrev startCopyPrim (HP : FourthRootHierarchyParams 16 1 16 32 8) : Prim :=
  .ofEnc (encListsInput enc) fun (_, _, a) => F.startCopy HP a

theorem startCopyPrim_inSpace (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    (F.startCopyPrim HP).InSpace (encListsInput enc) :=
  inSpace_ofInput (F.startCopy_inSpace HP)

/-- The dimension `F.dim a`: the vertices are the numbers below it. -/
noncomputable abbrev dimPrim : Prim := .ofEnc (encListsInput enc) fun (_, _, a) => F.dim a

theorem dimPrim_inSpace : F.dimPrim.InSpace (encListsInput enc) := by
  refine inSpace_ofInput (g := F.dim) (F.computableInLogSpace_dim.inSpace_of_length_log ?_)
  obtain ⟨L, hL⟩ := F.exists_length_le (encC := enc) id fun _ => le_rfl
  refine ⟨L + 1, fun a => ?_⟩
  have h₁ := length_encNat_le_of_lt_two_pow ((F.dim_le_two_pow a).trans_lt
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self (F.logSize a))))
  have h₂ := hL a
  rw [Nat.succ_mul]
  dsimp only [id] at h₂
  omega

/-! ### The reward and the ports of a vertex -/

/-- The reward of the vertex `args[0]`, the acceptance bit `F.acceptBool a u`: `1` or `0`. -/
noncomputable abbrev rewardPrim : Prim :=
  .ofEnc (encListsInput enc) fun (args, _, a) => (F.acceptBool a (args.getD 0 0)).toNat

theorem rewardPrim_inSpace : F.rewardPrim.InSpace (encListsInput enc) := by
  have hb := F.computableInLogSpace_acceptBool.inSpace_of_length_log
    ⟨1, fun _ => by simp [encBool_apply]⟩
  exact inSpace_ofArgs (encB := encNat) (g := fun z => (F.acceptBool z.1 z.2).toNat)
    (fun l => l.getD 0 0) (by space) (budget_finite Bool.toNat hb)

/-- The multiplicity `F.outCount a u p` of the outgoing port `p = args[1]` of the vertex
`u = args[0]`: `0`, `1` or `2` halves. -/
noncomputable abbrev outCountPrim : Prim :=
  .ofEnc (encListsInput enc) fun (args, _, a) => F.outCount a (args.getD 0 0) (args.getD 1 0)

theorem outCountPrim_inSpace : F.outCountPrim.InSpace (encListsInput enc) := by
  have hc := F.computableInLogSpace_outCount.inSpace_of_length_log ⟨2, fun x => by
    obtain ⟨a, u, p⟩ := x
    have := length_encNat_mono (F.outCount_le_two a u p)
    have h2 : (encNat 2).length = 2 := rfl
    dsimp only
    omega⟩
  exact inSpace_ofArgs (encB := encProd encNat encNat)
    (g := fun z => F.outCount z.1 z.2.1 z.2.2) (fun l => (l.getD 0 0, l.getD 1 0)) (by space) hc

/-- The code of an optional pair: `0` for `none` and `v * m + q + 1` for `some (v, q)`. With
`q < m`, the pair is the quotient and the remainder of the code minus one by `m`. -/
@[expose] def portCode (m : ℕ) : Option (ℕ × ℕ) → ℕ
  | none => 0
  | some (v, q) => v * m + q + 1

/-- The vertex of a port is the quotient, and the index the remainder, of its code minus one. -/
theorem portCode_some_sub_one {m q : ℕ} (v : ℕ) (hq : q < m) :
    (portCode m (some (v, q)) - 1) / m = v ∧ (portCode m (some (v, q)) - 1) % m = q := by
  have hm : 0 < m := by omega
  simp only [portCode, Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hq, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

private theorem portCode_eq (m : ℕ) (o : Option (ℕ × ℕ)) :
    portCode m o = if o.isSome then (o.getD (0, 0)).1 * m + (o.getD (0, 0)).2 + 1 else 0 := by
  cases o <;> rfl

private theorem portCode_inSpace (m : ℕ) :
    ComputableInSpaceWithOutput (portCode m) (encSilentOption (encProd encNat encNat)) encNat
      fun o => (encSilentOption (encProd encNat encNat) o).length := by
  have h := budget_registers (encR := encSilentOption (encProd encNat encNat)) (encA := encUnit)
    (Bs := fun p => (encSilentOption (encProd encNat encNat) p.1).length +
      Nat.log2 (encUnit p.2).length) (.refl _)
  have hs := budget_optionIsSome h
  have hg := budget_optionGetD (0, 0) h
  have : ComputableInSpaceWithOutput (fun p : Option (ℕ × ℕ) × Unit => portCode m p.1)
      (encProd (encSilentOption (encProd encNat encNat)) encUnit) encNat fun p =>
        (encSilentOption (encProd encNat encNat) p.1).length + Nat.log2 (encUnit p.2).length := by
    simp only [portCode_eq]
    space
  refine (this.comp_logSpace (f := fun o => (o, ()))
    (.pair (.of_eq (f := id) fun _ => rfl) (.const _))).weaken ⟨2, fun o => ?_⟩
  have := Nat.log2_le_self (encSilentOption (encProd encNat encNat) o).length
  simp [encUnit_apply]
  omega

/-- The length of a port lookup with a vertex below the dimension and an index below `m`. -/
private theorem exists_length_port_le {γ : Type} {encC : γ ↪ List Bool} (inst : γ → α)
    (hinst : ∀ x, (enc (inst x)).length ≤ (encC x).length) (m : ℕ) (o : γ → Option (ℕ × ℕ))
    (ho : ∀ x v q, o x = some (v, q) → v < F.dim (inst x) ∧ q < m) :
    ∃ L, ∀ x, (encSilentOption (encProd encNat encNat) (o x)).length ≤
      L * (Nat.log2 (encC x).length + 1) := by
  obtain ⟨L, hL⟩ := F.exists_length_le inst hinst
  refine ⟨2 * L + 2 * (encNat m).length + 3, fun x => ?_⟩
  cases h : o x with
  | none => simp
  | some vq =>
    obtain ⟨v, q⟩ := vq
    obtain ⟨hv, hq⟩ := ho x v q h
    have h₁ := length_encNat_le_of_lt_two_pow (hv.trans_le (F.dim_le_two_pow (inst x)))
    have h₂ := length_encNat_mono hq.le
    have h₃ := hL x
    simp only [encSilentOption_some, List.length_cons, length_encProd]
    nlinarith

/-- The outgoing port `p = args[1]` of the vertex `u = args[0]`: the code
`portCode F.dIn (F.outPortNat a u p)` of its target vertex and incoming port. -/
noncomputable abbrev outPortPrim : Prim :=
  .ofEnc (encListsInput enc) fun (args, _, a) =>
    portCode F.dIn (F.outPortNat a (args.getD 0 0) (args.getD 1 0))

theorem outPortPrim_inSpace : F.outPortPrim.InSpace (encListsInput enc) := by
  have ho := F.computableInLogSpace_outPortNat.inSpace_of_length_log
    (F.exists_length_port_le (encC := encPortQuery enc) Prod.fst
      (fun x => by enc_len) F.dIn _ fun x v q h => by
        obtain ⟨-, -, hv, hq⟩ := F.bounds_of_outPortNat_eq_some x.1 h
        exact ⟨hv, hq⟩)
  exact inSpace_ofArgs (encB := encProd encNat encNat)
    (g := fun z => portCode F.dIn (F.outPortNat z.1 z.2.1 z.2.2))
    (fun l => (l.getD 0 0, l.getD 1 0)) (by space) (budget_comp_linear (portCode_inSpace _) ho)

/-- The incoming port `q = args[1]` of the vertex `v = args[0]`: the code
`portCode 2 (F.inPortNat a v q)` of its source vertex and outgoing port. -/
noncomputable abbrev inPortPrim : Prim :=
  .ofEnc (encListsInput enc) fun (args, _, a) =>
    portCode 2 (F.inPortNat a (args.getD 0 0) (args.getD 1 0))

theorem inPortPrim_inSpace : F.inPortPrim.InSpace (encListsInput enc) := by
  have ho := F.computableInLogSpace_inPortNat.inSpace_of_length_log
    (F.exists_length_port_le (encC := encPortQuery enc) Prod.fst
      (fun x => by enc_len) 2 _ fun x u p h => by
        obtain ⟨hu, hp, -, -⟩ := F.bounds_of_outPortNat_eq_some x.1
          ((F.outPortNat_eq_some_iff x.1 u p x.2.1 x.2.2).2 h)
        exact ⟨hu, hp⟩)
  exact inSpace_ofArgs (encB := encProd encNat encNat)
    (g := fun z => portCode 2 (F.inPortNat z.1 z.2.1 z.2.2))
    (fun l => (l.getD 0 0, l.getD 1 0)) (by space) (budget_comp_linear (portCode_inSpace _) ho)

/-! ### The evaluator -/

variable {F} {HP : FourthRootHierarchyParams 16 1 16 32 8} {c : StartParams}

/-- **An evaluator from a counter program with calls.** Let procedure `p` of `P`, started with the
list `l` as its global registers and no arguments, return `v (l, a)` on the word of `(l, a)`
within widths and a budget that are linear in the length of the list and logarithmic in that of
the instance, and let its primitives be computed on these words. If the value `1` on the codes of
the environments is an evaluator, then the estimates are evaluated in logarithmic space. -/
theorem EvaluatorInLogSpace.of_withCalls (P : CounterProgram.WithCalls) (p : ℕ)
    (hP : ∀ q ∈ P.prims, q.InSpace (encListsInput enc)) {W G B v : List ℕ × α → ℕ}
    (h : ∀ z, P.Returns (encListsInput enc z) (W z) (G z) p z.1 [] (B z) (v z))
    (hW : W ≼ fun z => (encList encNat z.1).length + Nat.log2 (enc z.2).length)
    (hG : G ≼ fun z => (encList encNat z.1).length + Nat.log2 (enc z.2).length)
    (hB : B ≼ fun z => (encList encNat z.1).length + Nat.log2 (enc z.2).length)
    (hv : F.IsEvaluator HP c fun q => decide (v (environmentCode q.2, q.1) = 1)) :
    F.EvaluatorInLogSpace HP c := by
  let S (z : List ℕ × α) : ℕ := (encList encNat z.1).length + Nat.log2 (enc z.2).length
  have hglob : ComputableInSpaceWithOutput (fun z : List ℕ × α => z.1) (encListsInput enc)
      (encList encNat)
      S := budget_registers (.refl _)
  have hv' := P.computableInSpace p hP hglob (budget_const []) h
  have hlog : (fun z : List ℕ × α => Nat.log2 (encListsInput enc z).length) ≼ S :=
    ⟨3, fun z => by
      have := log2_length_encProd_le (encList encNat) enc z
      dsimp only [S, encListsInput] at this ⊢
      omega⟩
  have hdec := budget_comp_linear (g := fun n : ℕ => decide (n = 1)) (by space)
    (hv'.weaken (((((BigOLe.refl S).add hW).add hG).add hB).add hlog))
  exact EvaluatorInLogSpace.of_lists _ hdec hv

end PairedTimeLayerFamily

end Cslib.Complexity
