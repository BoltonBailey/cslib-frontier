/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO

import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.PolyCompile.FrontEnd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Streaming complexity certificates for Tal `#FormulaSAT` stages

Native `MultiTapeTM` streaming `ComputableInOWithOutput` certificates for `bruteForceWeighted`,
`shrinkRound`, and `talFinalStage`, built on private `linearPolyBox` combinators and
branching-stage encoding bounds.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Function
open PolyCompile.Internal

attribute [local irreducible] encNnfTok encMinNnfEntry encMacroTok encNat encUnary

/-! ### Shared `linearPolyBox`, polynomial-growth, and branching-stage helpers -/

private abbrev BoxInO {ι α : Type} (f : ι → α) (encIn : ι ↪ List Bool) (encOut : α ↪ List Bool)
    (E N W : ι → ℕ) (d : ℕ) : Prop :=
  ComputableInOWithOutput f encIn encOut
    (fun x => linearPolyBox (E x) (N x) (W x) d)
    (fun x => linearPolyBox (E x) (N x) (W x) d)

private theorem flatMap_iterate_inv {α : Type*} (step : α → List α) (P : α → Prop)
    (hlen : ∀ q, (step q).length ≤ 2) (hpres : ∀ q, P q → ∀ r ∈ step q, P r)
    {L : List α} (hL : ∀ q ∈ L, P q) (k : ℕ) :
    ((fun l => l.flatMap step)^[k] L).length ≤ L.length * 2 ^ k ∧
    ∀ q ∈ (fun l => l.flatMap step)^[k] L, P q := by
  induction k with
  | zero => exact ⟨by simp, hL⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hl, hall⟩ := ih
    have hstep : (((fun l => l.flatMap step)^[k] L).flatMap step).length ≤
        ((fun l => l.flatMap step)^[k] L).length * 2 := by
      rw [List.length_flatMap]
      simpa only [List.length_map, smul_eq_mul] using List.sum_le_length_nsmul
        (((fun l => l.flatMap step)^[k] L).map fun q => (step q).length) 2 fun x hx => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
          exact hlen q
    exact ⟨hstep.trans (by rw [pow_succ]; nlinarith), fun q hq => by
      obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.1 hq
      exact hpres r (hall r hr) q hqr⟩

private theorem poly_bound_of_pow {c d c₁ D₁ S a b : ℕ}
    (hf : b ≤ c * (a + 1) ^ d) (ha : a ≤ c₁ * ((S + 1) ^ D₁ + 1)) :
    b ≤ c * (2 * c₁ + 1) ^ d * ((S + 1) ^ (D₁ * d) + 1) := by
  have _ : 1 ≤ (S + 1) ^ D₁ := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have ha' : a + 1 ≤ (2 * c₁ + 1) * (S + 1) ^ D₁ := by nlinarith
  calc b ≤ c * ((2 * c₁ + 1) * (S + 1) ^ D₁) ^ d :=
        hf.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha' d))
    _ = c * (2 * c₁ + 1) ^ d * (S + 1) ^ (D₁ * d) := by rw [Nat.mul_pow, ← pow_mul, ← Nat.mul_assoc]
    _ ≤ c * (2 * c₁ + 1) ^ d * ((S + 1) ^ (D₁ * d) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem poly_lift_exp {a c S d D : ℕ} (h : a ≤ c * ((S + 1) ^ d + 1)) (hd : d ≤ D) :
    a ≤ c * ((S + 1) ^ D + 1) :=
  h.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.succ_pos _) hd) 1))

private theorem poly_pow_step {a c x k B d D' : ℕ} (ha : a ≤ c * (x ^ d + 1)) (hx : x ≤ k * B)
    (hB : 1 ≤ B) (hd : d ≤ D') (hk : 1 ≤ k) : a ≤ c * k ^ d * (B ^ D' + 1) := by
  have _ := (Nat.pow_le_pow_left hx d).trans_eq (Nat.mul_pow k B d)
  have _ := Nat.mul_le_mul_left (k ^ d) (Nat.pow_le_pow_right hB hd)
  have _ : 1 ≤ k ^ d := Nat.one_le_pow _ _ hk
  nlinarith

private theorem encWeightedNode_unit_le (r : FormulaNode) :
    (encWeightedNode ⟨r.vars, r.toks, 1⟩).length ≤ 2 * (encFormulaNode r).length + 2 := by
  enc_len [encWeightedNode_apply, encWeightedNodeFields, encFormulaNode_apply,
    encFormulaNodeFields, encNat_apply, Nat.size_eq_bits_len, Nat.size_one]

private theorem BigOLe.le_succ_pow {ι : Type*} {S : ι → ℕ} {d : ℕ} (hd : 1 ≤ d) :
    S ≼ fun x => (S x + 1) ^ d :=
  BigOLe.of_le fun _ => (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)

private theorem BigOLe.of_le_pow {ι : Type*} {f S : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ x, f x ≤ S x) : f ≼ fun x => (S x + 1) ^ d :=
  (BigOLe.of_le h).trans (BigOLe.le_succ_pow hd)

private theorem BigOLe.encNat_le_mul_two_pow {ι : Type*} {M B k W : ι → ℕ}
    (hM : ∀ x, M x ≤ B x * 2 ^ k x) (hB : (fun x => (B x).size) ≼ W) (hk : k ≼ W) :
    (fun x => (encNat (M x)).length) ≼ W :=
  (BigOLe.of_le fun x => (length_encNat_eq_size (M x)).le).trans
    (BigOLe.size_of_le_mul_two_pow hM hB hk)

private theorem BigOLe.encProd_list_linearPolyBox {ι α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    {E N W : ι → ℕ} {d : ℕ} {f : ι → α} {g : ι → List β}
    (hf : (fun x => (encA (f x)).length) ≼ W) (hgLen : (fun x => (g x).length) ≼ N)
    (hgMem : ∃ c, ∀ x, ∀ b ∈ g x, (encB b).length ≤ c * (W x + 1)) (hd : 1 ≤ d) :
    (fun x => (encProd encA (encList encB) (f x, g x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) d :=
  (BigOLe.of_le fun _ => by enc_len).trans
    (((BigOLe.width_linearPolyBox hf hd).const_mul 2).add
      ((BigOLe.encList_linearPolyBox encB hgLen hgMem hd).add (BigOLe.const 1 _)))

private theorem BoxInO.weaken_N_pow {ι α : Type} {encIn : ι ↪ List Bool} {encOut : α ↪ List Bool}
    {E N₁ N₂ S : ι → ℕ} {d k : ℕ} {f : ι → α} (hf : BoxInO f encIn encOut E N₁ S d)
    (hN : ∀ x, N₁ x ≤ N₂ x) (hk : 1 ≤ k) :
    BoxInO f encIn encOut E N₂ (fun x => (S x + 1) ^ k) d :=
  let h := BigOLe.of_le fun x =>
    linearPolyBox_mono le_rfl (hN x) ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)) le_rfl
  hf.weaken h h

private theorem toBox0 {ι α : Type} {encIn : ι ↪ List Bool} {encOut : α ↪ List Bool}
    {N W : ι → ℕ} {f : ι → α}
    (hf : ComputableInOWithOutput f encIn encOut
      (fun x => (encIn x).length) (fun x => (encIn x).length)) :
    BoxInO f encIn encOut (fun x => (encIn x).length) N W 0 :=
  hf.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

private theorem liftBox0 {ι σ α : Type} {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool}
    {encOut : α ↪ List Bool} {N W : ι → ℕ} {g : ι → σ} {f : σ → α}
    (hg : ComputableInOWithOutput g encIn encS
      (fun x => (encIn x).length) (fun x => (encIn x).length))
    (hglen : ∀ x, (encS (g x)).length ≤ (encIn x).length)
    (hf : ComputableInOWithOutput f encS encOut
      (fun s => (encS s).length) (fun s => (encS s).length)) :
    BoxInO (fun x => f (g x)) encIn encOut (fun x => (encIn x).length) N W 0 :=
  let h : (fun x => (encIn x).length + (encS (g x)).length) ≼ fun x => (encIn x).length :=
    ⟨2, fun x => (Nat.add_le_add_left (hglen x) _).trans (by dsimp only; omega)⟩
  toBox0 ((hf.comp hg).weaken h h)

private theorem collapse_pow_box_eq {ι α : Type} {encIn : ι ↪ List Bool} {encOut : α ↪ List Bool}
    {E N S : ι → ℕ} {k d : ℕ} {f g : ι → α}
    (hf : BoxInO f encIn encOut E N (fun x => (S x + 1) ^ k) d) (hfg : ∀ x, f x = g x) :
    ∃ D, BoxInO g encIn encOut E N S D :=
  let h := BigOLe.linearPolyBox_of_pow_width BigOLe.linearPolyBox_base (BigOLe.refl N)
    (BigOLe.refl _) (le_refl (k * d))
  ⟨k * d, (hf.of_enc_eq fun x => congrArg encOut (hfg x).symm).weaken h h⟩

private theorem computableInO_comp_box {ι α β : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {E N W : ι → ℕ} {N₂ W₂ : α → ℕ} {d₁ d₂ : ℕ} {g : ι → α} {h : α → β}
    (hg : BoxInO g encIn encA E N W d₁)
    (hh : BoxInO h encA encB (fun a => (encA a).length) N₂ W₂ d₂)
    (hEg : (fun x => (encA (g x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) (max (max d₁ d₂) 1))
    (hN : (fun x => N₂ (g x)) ≼ N) (hW : (fun x => W₂ (g x)) ≼ W) :
    BoxInO (fun x => h (g x)) encIn encB E N W (max (max d₁ d₂) 1) :=
  let D := max (max d₁ d₂) 1
  let hstep : (fun x => linearPolyBox (E x) (N x) (W x) d₁ +
      linearPolyBox (encA (g x)).length (N₂ (g x)) (W₂ (g x)) d₂) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (linearPolyBox_exp_le (by omega : d₁ ≤ D)).add
      (BigOLe.linearPolyBox_of_pow_width (k := 1) hEg hN
        (hW.trans (BigOLe.of_le fun _ => by rw [pow_one]; exact Nat.le_succ _))
        (by rw [Nat.one_mul]; omega))
  (hh.comp hg).weaken hstep hstep

private theorem box_unary_to_bin {ι : Type} {encIn : ι ↪ List Bool} {E N W : ι → ℕ} {d : ℕ}
    {f : ι → ℕ} (hf : BoxInO f encIn encUnary E N W d) (hW : f ≼ W) :
    ∃ d', BoxInO f encIn encNat E N W d' :=
  computableInO_comp_polyTime_box (g := f) (h := id) hf unary_to_binary
    ((BigOLe.of_le fun _ => by rw [encUnary_apply, List.length_replicate]).trans hW)

private theorem iterFlatMap_box_bound {ι α : Type} {enc : α ↪ List Bool}
    {cnt N W : ι → ℕ} {L : ι → ℕ → List α} {c : ℕ}
    (h : ∀ x k, k ≤ cnt x →
      (L x k).length ≤ N x ∧ ∀ q ∈ L x k, (enc q).length ≤ c * (W x + 1)) :
    ∃ C, ∀ x k, k ≤ cnt x →
      (L x k).length ≤ C * (N x + 1) ∧ ∀ q ∈ L x k, (enc q).length ≤ C * (W x + 1) :=
  ⟨c + 1, fun x k hk =>
    ⟨(h x k hk).1.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))),
     fun q hq => ((h x k hk).2 q hq).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))⟩⟩

private theorem mem_le_of_listMax_le {ι α : Type} {enc : α ↪ List Bool}
    {L : ι → List α} {S : ι → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hS : ∀ x, listMax (fun a => (enc a).length) (L x) ≤ S x) :
    ∃ c, ∀ x, ∀ a ∈ L x, (enc a).length ≤ c * ((S x + 1) ^ d + 1) :=
  ⟨1, fun x a ha => by
    have _ := (le_listMax (f := fun r => (enc r).length) ha).trans (hS x)
    have _ : S x + 1 ≤ (S x + 1) ^ d := Nat.le_self_pow (by omega) _
    omega⟩

private theorem listEncBounded_restrict_single {M : ℕ} {toks : List NnfTok}
    (h : ListEncBounded encNnfTok (M + 11) toks) (v : ℕ) (b : Bool) :
    ListEncBounded encNnfTok (M + 11) (restrictNnfToks [(v, b)] toks) := by
  have hmap : ∀ u ∈ toks.map (substTok [(v, b)]), (encNnfTok u).length ≤ M + 11 := by
    intro u hu
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 hu
    have h0 := h.2 t₀ ht₀
    unfold substTok
    split_ifs
    · cases [(v, b)].find? fun q => decide (q.1 = t₀.varIdx) with
      | none => exact h0
      | some _ =>
        dsimp only
        split_ifs <;> simp only [length_encNnfTok, Nat.size_zero] <;> omega
    · exact h0
  refine ⟨(length_simplifyNnfToks_le _).trans ?_, mem_simplifyNnfToks_enc_le _ hmap⟩
  rw [List.length_map]
  have := h.1
  omega

private theorem iter_map_branch_enc_bound {ι α β π : Type}
    {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (param : ι → π) (nodes : ι → List α) (cnt S : ι → ℕ) (init : π → α → β) (step : β → List β)
    (hinit_pt : ComputableInPolyTime (fun p : π × α => init p.1 p.2) (encProd encP encA) encB)
    (hpar : ∀ x, ∀ a ∈ nodes x, (encProd encP encA (param x, a)).length ≤ 5 * ((S x + 1) ^ 1 + 1))
    (P : ℕ → β → Prop) (hfan : ∀ q, (step q).length ≤ 2)
    (hinit_P : ∀ x M, ∀ a ∈ nodes x, (encB (init (param x) a)).length ≤ M → P M (init (param x) a))
    (hstep_P : ∀ M r, P M r → ∀ q ∈ step r, P M q)
    (henc : ∀ M q, P M q → (encB q).length ≤ 16 * (M + 12) ^ 2) :
    ∃ c d, 1 ≤ d ∧ ∀ (x : ι) (k : ℕ), k ≤ cnt x →
      ((fun L => L.flatMap step)^[k] ((nodes x).map (init (param x)))).length ≤
        (nodes x).length * 2 ^ cnt x ∧
      ∀ q ∈ (fun L => L.flatMap step)^[k] ((nodes x).map (init (param x))),
        (encB q).length ≤ c * ((S x + 1) ^ d + 1) := by
  obtain ⟨c0, d0, hc0⟩ := hinit_pt.polyBounded_length.exists_le
  let c' := c0 * 11 ^ d0
  refine ⟨16 * (2 * (c' + 11) + 1) ^ 2, 2 * d0 + 1, by omega, fun x k hk => ?_⟩
  let M0 := c' * ((S x + 1) ^ d0 + 1)
  obtain ⟨hl, hall⟩ := flatMap_iterate_inv step (P M0) hfan (hstep_P M0) (fun q hq => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    exact hinit_P x M0 a ha
      (by simpa only [Nat.one_mul] using poly_bound_of_pow (hc0 (param x, a)) (hpar x a ha))) k
  rw [List.length_map] at hl
  refine ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), fun q hq => ?_⟩
  have hM : M0 + 11 ≤ (c' + 11) * ((S x + 1) ^ d0 + 1) := by
    dsimp only [M0]
    nlinarith [Nat.succ_pos ((S x + 1) ^ d0)]
  exact poly_lift_exp (poly_bound_of_pow (henc M0 q (hall q hq)) hM) (by omega)

/-! ### Sorted run-length deduplication -/

private abbrev encKT : KeyTok ↪ List Bool := encProd encBits encNnfToks
private abbrev encDedupSt : DedupSt ↪ List Bool := encOption (encProd encKT encNat)

private theorem dedupNext_inv (L : List KeyTok) (xs : List (Option KeyTok)) (st : DedupSt)
    (hxs : ∀ o ∈ xs, ∀ kt, o = some kt → kt ∈ L)
    (hst : ∀ kt0 c, st = some (kt0, c) → kt0 ∈ L) :
    ∀ kt0 c, xs.foldl (fun s a => dedupNext (s, a)) st = some (kt0, c) →
      kt0 ∈ L ∧ c ≤ st.elim 0 Prod.snd + xs.length := by
  induction xs generalizing st with
  | nil =>
    exact fun kt0 c hEq => ⟨hst kt0 c hEq, (by simpa using hEq : st = some (kt0, c)) ▸ by simp⟩
  | cons a xs ih =>
    intro kt0 c hEq
    have hstep : (∀ kt1 c1, dedupNext (st, a) = some (kt1, c1) → kt1 ∈ L) ∧
        (dedupNext (st, a)).elim 0 Prod.snd ≤ st.elim 0 Prod.snd + 1 := by
      cases a with
      | none => exact ⟨fun _ _ h => by simp [dedupNext] at h, by simp [dedupNext]⟩
      | some kt =>
        have hkt := hxs (some kt) (List.mem_cons_self ..) kt rfl
        cases st with
        | none =>
          exact ⟨fun _ _ h => (Prod.mk.inj (Option.some.inj h)).1 ▸ hkt, by simp [dedupNext]⟩
        | some q =>
          dsimp only [dedupNext, Option.elim]
          split_ifs
          · exact ⟨fun _ _ h => (Prod.mk.inj (Option.some.inj h)).1 ▸ hst q.1 q.2 rfl, le_rfl⟩
          · exact ⟨fun _ _ h => (Prod.mk.inj (Option.some.inj h)).1 ▸ hkt, by dsimp only; omega⟩
    obtain ⟨h1, h2⟩ := ih (dedupNext (st, a))
      (fun o ho => hxs o (List.mem_cons_of_mem _ ho)) hstep.1 kt0 c (by simpa using hEq)
    have _ := hstep.2
    exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩

private theorem pt_dedupNext :
    ComputableInPolyTime dedupNext (encProd encDedupSt (encOption encKT)) encDedupSt :=
  (by polytime : ComputableInPolyTime (fun p : DedupSt × Option KeyTok =>
      p.2.elim none fun kt => p.1.elim (some (kt, 1)) fun q =>
        if kt.1 = q.1.1 then some (q.1, q.2 + 1) else some (kt, 1))
    (encProd encDedupSt (encOption encKT)) encDedupSt).of_enc_eq fun ⟨st, o⟩ =>
      congrArg encDedupSt (by cases o <;> cases st <;> simp [dedupNext])

private theorem pt_dedupEmit :
    ComputableInPolyTime dedupEmit (encProd encDedupSt (encOption encKT))
      (encList (encProd encNnfToks encNat)) :=
  (by polytime : ComputableInPolyTime (fun p : DedupSt × Option KeyTok =>
      p.2.elim (p.1.elim [] fun q => [(q.1.2, q.2)]) fun kt =>
        p.1.elim [] fun q => if kt.1 = q.1.1 then [] else [(q.1.2, q.2)])
    (encProd encDedupSt (encOption encKT)) (encList (encProd encNnfToks encNat))).of_enc_eq
      fun ⟨st, o⟩ => congrArg _ (by cases o <;> cases st <;> simp [dedupEmit])

private theorem dedupStream_state_bounds (L : List KeyTok) :
    let lMax := 4 * (L.length.size + listMax (fun p => (encKT p).length) L) + 10
    (∀ j ≤ (L.map some ++ [none]).length,
      (encDedupSt (streamState none dedupNext (L.map some ++ [none]) j)).length ≤ lMax) ∧
    (∀ (j : ℕ) (hj : j < (L.map some ++ [none]).length),
      (encOption encKT (L.map some ++ [none])[j]).length ≤ lMax) := by
  intro lMax
  refine ⟨fun j _ => ?_, fun j hj => ?_⟩
  · cases hst : streamState none dedupNext (L.map some ++ [none]) j with
    | none => simp [encDedupSt, encOption_none]
    | some q =>
      have htake_mem : ∀ o ∈ (L.map some ++ [none]).take j, ∀ kt, o = some kt → kt ∈ L := by
        rintro _ ho kt rfl
        simpa using List.mem_of_mem_take ho
      unfold streamState at hst
      obtain ⟨hkt, hc⟩ := dedupNext_inv L ((L.map some ++ [none]).take j) none htake_mem
        (fun _ _ h => nomatch h) q.1 q.2 hst
      have _ := le_listMax (f := fun p => (encKT p).length) hkt
      have hc_le : q.2 ≤ L.length + 1 :=
        hc.trans (by simpa only [Option.elim, Nat.zero_add] using
          (List.length_take_le' j (L.map some ++ [none])).trans (by simp))
      have _ : (encNat q.2).length ≤ L.length.size + 1 :=
        (length_encNat_eq_size q.2).le.trans <| (Nat.size_le_size hc_le).trans
          (Nat.size_le.2 (by have := Nat.lt_size_self L.length; rw [pow_succ]; omega))
      rw [encDedupSt, encOption_some, List.length_cons, length_encProd]
      dsimp only [lMax]
      omega
  · by_cases hjl : j < L.length
    · rw [List.getElem_append_left (by simp [hjl]), List.getElem_map, encOption_some,
        List.length_cons]
      have _ := le_listMax (f := fun p => (encKT p).length) (List.getElem_mem hjl)
      dsimp only [lMax]
      omega
    · have hj_eq : j = L.length := Nat.le_antisymm (Nat.le_of_lt_succ (by simpa using hj))
        (Nat.not_lt.1 hjl)
      subst hj_eq
      simp [encOption_none]

private theorem computableInO_dedupSorted :
    ∃ d, BoxInO dedupSorted (encList encKT) (encList (encProd encNnfToks encNat))
      (fun L => (encList encKT L).length) List.length
      (fun L => L.length.size + listMax (fun p => (encKT p).length) L) d := by
  let W (L : List KeyTok) := L.length.size + listMax (fun p => (encKT p).length) L
  obtain ⟨_, hmap⟩ := computableInO_streamMap_box
    (toBox0 (N := List.length) (W := W) ComputableInOWithOutput.id') (optionSome encKT)
    (BigOLe.refl _)
    ⟨1, fun L a ha => (le_listMax (f := fun p => (encKT p).length) ha).trans
      (by dsimp only [W]; omega)⟩
  have hcons := computableInO_append_box hmap
    (computableInO_const_box (encIn := encList encKT) (encA := encList (encOption encKT))
      (N := List.length) (W := W) 0 ([none] : List (Option KeyTok)))
  obtain ⟨d, hded⟩ := computableInO_streamFold_emit_box
    (computableInO_const_box (encIn := encList encKT) (encA := encDedupSt)
      (N := List.length) (W := W) 0 (none : DedupSt))
    hcons pt_dedupNext pt_dedupEmit (g := dedupSorted)
    (fun L => encList_dedupRun none (L.map some ++ [none]))
    ⟨2, fun _ => by simp only [List.length_append, List.length_map, List.length_singleton]; omega⟩
    ⟨10, fun L j hj => ((dedupStream_state_bounds L).1 j hj).trans (by dsimp only [W]; omega)⟩
    ⟨10, fun L a ha => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      exact ((dedupStream_state_bounds L).2 j hj).trans (by dsimp only [W]; omega)⟩
    (BigOLe.of_le length_dedupSorted_le)
    ⟨10, fun L u hu => by
      obtain ⟨hm, hc⟩ := dedupSorted_mem_and_cnt L u hu
      obtain ⟨kt, hkt, hu1⟩ := List.mem_map.1 hm
      have _ := le_listMax (f := fun q => (encKT q).length) hkt
      have _ : (encNnfToks u.1).length ≤ (encKT kt).length := hu1 ▸ by enc_len [encKT]
      have _ := (length_encNat_eq_size u.2).le.trans (Nat.size_le_size hc)
      rw [length_encProd]
      dsimp only [W]
      omega⟩
  exact ⟨d, hded⟩

/-! ### `bruteForceWeighted`, `heavyStage`, and `fixStage` streaming bounds -/

private theorem branchWeightedPass_enc_bound (L : List WeightedNode) (M k : ℕ)
    (hL : ∀ q ∈ L, (encWeightedNode q).length ≤ M) :
    (branchWeightedPass^[k] L).length ≤ L.length * 2 ^ k ∧
    ∀ q ∈ branchWeightedPass^[k] L, (encWeightedNode q).length ≤ 16 * (M + 12) ^ 2 := by
  let P (q : WeightedNode) : Prop :=
    ListEncBounded encNat M q.vars ∧ ListEncBounded encNnfTok (M + 11) q.toks ∧
      (encNat q.weight).length ≤ M
  obtain ⟨hl, hall⟩ := flatMap_iterate_inv branchWeightedStep P
    (fun q => by cases h : q.vars <;> simp [branchWeightedStep, h])
    (fun r ⟨h1, h2, h3⟩ q hqr => by
      cases hvs : r.vars with
      | nil =>
        simp only [branchWeightedStep, hvs, List.mem_singleton] at hqr
        exact hqr ▸ ⟨h1, h2, h3⟩
      | cons v vs =>
        simp only [branchWeightedStep, hvs, List.mem_cons, List.not_mem_nil, or_false] at hqr
        rw [hvs] at h1
        rcases hqr with rfl | rfl <;> exact ⟨h1.tail, listEncBounded_restrict_single h2 v _, h3⟩)
    (fun q hq => ⟨listEncBounded_of_length_le ((encWeightedNode_vars_length_le q).trans (hL q hq)),
      listEncBounded_of_length_le
        (((encWeightedNode_toks_length_le q).trans (hL q hq)).trans (Nat.le_add_right _ _)),
      (encWeightedNode_weight_length_le q).trans (hL q hq)⟩) k
  refine ⟨hl, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall q hq
  have _ := h1.enc_length_le
  have _ := h2.enc_length_le
  simp only [encWeightedNode_apply, encWeightedNodeFields, length_encProd]
  nlinarith

private theorem pt_unitWeighted :
    ComputableInPolyTime (fun p : FormulaNode => (⟨p.vars, p.toks, 1⟩ : WeightedNode))
      encFormulaNode encWeightedNode := by polytime

private theorem computableInO_bruteForceWeighted_box :
    ∃ d, BoxInO (fun p : ℕ × List WeightedNode => bruteForceWeighted p.1 p.2)
      (encProd encNat (encList encWeightedNode)) encNat
      (fun p => (encProd encNat (encList encWeightedNode) p).length)
      (fun p => p.2.length * 2 ^ p.1)
      (fun p => p.1 + p.2.length.size + listMax (fun q => (encWeightedNode q).length) p.2) d := by
  let N (p : ℕ × List WeightedNode) := p.2.length * 2 ^ p.1
  let S (p : ℕ × List WeightedNode) :=
    p.1 + p.2.length.size + listMax (fun q => (encWeightedNode q).length) p.2
  let W (p : ℕ × List WeightedNode) := (S p + 1) ^ 2
  have hinv (p : ℕ × List WeightedNode) (k : ℕ) (hk : k ≤ p.1) :
      (branchWeightedPass^[k] p.2).length ≤ N p ∧
      ∀ q ∈ branchWeightedPass^[k] p.2, (encWeightedNode q).length ≤ 2400 * (W p + 1) := by
    obtain ⟨hl, hm⟩ := branchWeightedPass_enc_bound p.2
      (listMax (fun r => (encWeightedNode r).length) p.2) k fun q hq =>
        le_listMax (f := fun r => (encWeightedNode r).length) hq
    refine ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)),
      fun q hq => (hm q hq).trans ?_⟩
    have _ : listMax (fun r => (encWeightedNode r).length) p.2 + 12 ≤ 12 * (S p + 1) := by
      dsimp only [S]; omega
    dsimp only [W]; nlinarith
  obtain ⟨_, hiter⟩ := computableInO_iterFlatMap_box (N := N) (W := W)
    (toBox0 (ComputableInOWithOutput.fst encNat (encList encWeightedNode)))
    (toBox0 (ComputableInOWithOutput.snd encNat (encList encWeightedNode)))
    pt_branchWeightedStep (BigOLe.of_le_pow (by decide) fun _ => by dsimp only [S]; omega)
    (iterFlatMap_box_bound hinv)
  have _ := pt_evalNnfToks
  obtain ⟨_, hev⟩ := computableInO_streamMap_box hiter
    (by polytime : ComputableInPolyTime
      (fun q : WeightedNode => if evalNnfToks [] q.toks then q.weight else 0)
      encWeightedNode encNat)
    (BigOLe.of_le fun p => (hinv p p.1 le_rfl).1) ⟨2400, fun p => (hinv p p.1 le_rfl).2⟩
  obtain ⟨d3, hsum⟩ := computableInO_streamSum_box hev
    (BigOLe.of_le fun p => (List.length_map ..).le.trans (hinv p p.1 le_rfl).1)
    ((BigOLe.size_of_le_mul_two_pow (B := fun p => p.2.length) (k := fun p => p.1)
      (fun p => (List.length_map ..).le.trans (hinv p p.1 le_rfl).1)
      (BigOLe.of_le fun _ => by dsimp only [S]; omega)
      (BigOLe.of_le fun _ => by dsimp only [S]; omega)).trans (BigOLe.le_succ_pow (by decide)))
    ⟨2400, fun p x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      split_ifs
      · exact (encWeightedNode_weight_length_le q).trans ((hinv p p.1 le_rfl).2 q hq)
      · simp [encNat_apply]⟩
  exact collapse_pow_box_eq hsum fun _ => rfl

/-- Native `MultiTapeTM` streaming `ComputableInOWithOutput` bound for `bruteForceWeighted`. -/
theorem computableInO_bruteForceWeighted :
    ∃ d, ComputableInOWithOutput (fun p : ℕ × List WeightedNode => bruteForceWeighted p.1 p.2)
      (encProd encNat (encList encWeightedNode)) encNat
      (fun p => (encProd encNat (encList encWeightedNode) p).length +
        (p.1 + 1) * (p.2.length * 2 ^ p.1 + 1) *
          (p.1 + p.2.length.size +
            listMax (fun q => (encWeightedNode q).length) p.2 + 1) ^ d)
      (fun p => (encProd encNat (encList encWeightedNode) p).length +
        (p.2.length * 2 ^ p.1 + 1) *
          (p.1 + p.2.length.size +
            listMax (fun q => (encWeightedNode q).length) p.2 + 1) ^ d) := by
  obtain ⟨d, hbox⟩ := computableInO_bruteForceWeighted_box
  refine ⟨d, hbox.weaken (BigOLe.of_le fun p => ?_) (BigOLe.refl _)⟩
  dsimp only [linearPolyBox]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.1))) _

private theorem computableInO_add_bruteForceWeighted_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N P : ι → ℕ} {dBad dM dW : ℕ} {badFn mFn : ι → ℕ} {wFn : ι → List WeightedNode}
    (co_bad : BoxInO badFn encIn encNat E N P dBad) (co_m : BoxInO mFn encIn encNat E N P dM)
    (co_w : BoxInO wFn encIn (encList encWeightedNode) E N P dW)
    (hbad_P : (fun x => (encNat (badFn x)).length) ≼ P) (hm_P : mFn ≼ P)
    (hw_len : (fun x => (wFn x).length) ≼ N) (hw_work : (fun x => (wFn x).length * 2 ^ mFn x) ≼ N)
    (hw_sz : (fun x => (wFn x).length.size) ≼ P)
    {cW : ℕ} (hw_mem : ∀ x, ∀ q ∈ wFn x, (encWeightedNode q).length ≤ cW * (P x + 1))
    (hbf_P : (fun x => (encNat (bruteForceWeighted (mFn x) (wFn x))).length) ≼ P) :
    ∃ d, BoxInO (fun x => badFn x + bruteForceWeighted (mFn x) (wFn x)) encIn encNat E N P d := by
  obtain ⟨_, io_bf⟩ := computableInO_bruteForceWeighted_box
  have co_bf := computableInO_comp_box (computableInO_prod_box co_m co_w) io_bf
    (BigOLe.encProd_list_linearPolyBox encNat encWeightedNode
      ((BigOLe.of_le fun x => length_encNat_le_self (mFn x)).trans hm_P)
      hw_len ⟨cW, hw_mem⟩ (by omega))
    hw_work ((hm_P.add hw_sz).add (BigOLe.listMax_of_mem_le hw_mem))
  exact computableInO_comp_polyTime_box (computableInO_prod_box co_bad co_bf) binary_add
    ((BigOLe.of_le fun _ => by enc_len).trans
      ((hbad_P.const_mul 2).add (hbf_P.add (BigOLe.const 1 P))))

private theorem heavyStage_iter_enc :
    ∃ c d, 1 ≤ d ∧ ∀ (p : HeavyStageIn) (k : ℕ), k ≤ p.hCnt →
      let S := p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes
      (heavyBranchPass^[k] (p.nodes.map (splitHeavyNode p.hCnt p.dMax))).length ≤
        p.nodes.length * 2 ^ p.hCnt ∧
      ∀ q ∈ heavyBranchPass^[k] (p.nodes.map (splitHeavyNode p.hCnt p.dMax)),
        (encHeavyNode q).length ≤ c * ((S + 1) ^ d + 1) :=
  iter_map_branch_enc_bound (fun p : HeavyStageIn => (p.hCnt, p.dMax)) HeavyStageIn.nodes
    HeavyStageIn.hCnt
    (fun p => p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes)
    (fun par => splitHeavyNode par.1 par.2) heavyBranchStep pt_splitHeavyNode
    (fun _ _ hnd => by
      have _ := le_listMax (f := fun r => (encFormulaNode r).length) hnd
      rw [pow_one]
      enc_len [encUnary_apply])
    (fun M q => ListEncBounded encNat M q.heavyVars ∧ ListEncBounded encNat M q.lightVars ∧
      ListEncBounded encNnfTok (M + 11) q.toks)
    (fun q => by cases h : q.heavyVars <;> simp [heavyBranchStep, h])
    (fun _ _ _ _ hq =>
      ⟨listEncBounded_of_length_le ((encHeavyNode_heavyVars_length_le _).trans hq),
       listEncBounded_of_length_le ((encHeavyNode_lightVars_length_le _).trans hq),
       listEncBounded_of_length_le
         (((encHeavyNode_toks_length_le _).trans hq).trans (Nat.le_add_right _ _))⟩)
    (fun _ r ⟨h1, h2, h3⟩ q hqr => by
      cases hhv : r.heavyVars with
      | nil =>
        simp only [heavyBranchStep, hhv, List.mem_singleton] at hqr
        exact hqr ▸ ⟨h1, h2, h3⟩
      | cons v vs =>
        simp only [heavyBranchStep, hhv, List.mem_cons, List.not_mem_nil, or_false] at hqr
        rw [hhv] at h1
        rcases hqr with rfl | rfl <;> exact ⟨h1.tail, h2, listEncBounded_restrict_single h3 v _⟩)
    (fun _ q ⟨h1, h2, h3⟩ => by
      have _ := h1.enc_length_le
      have _ := h2.enc_length_le
      have _ := h3.enc_length_le
      simp only [encHeavyNode_apply, encHeavyNodeFields, length_encProd]
      nlinarith)

private theorem heavyStage_bounds :
    ∃ c d, 1 ≤ d ∧ ∀ p : HeavyStageIn,
      let S := p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes
      (heavyStage p).length ≤ p.nodes.length * 2 ^ p.hCnt ∧
      ∀ q ∈ heavyStage p, (encFormulaNode q).length ≤ c * ((S + 1) ^ d + 1) := by
  obtain ⟨c, d, hd1, h⟩ := heavyStage_iter_enc
  refine ⟨c, d, hd1, fun p => ?_⟩
  obtain ⟨hl, hm⟩ := h p p.hCnt le_rfl
  refine ⟨by unfold heavyStage; rw [List.length_map]; exact hl, fun q hq => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  exact (by enc_len [encHeavyNode_apply, encHeavyNodeFields, encFormulaNode_apply,
    encFormulaNodeFields] : (encFormulaNode ⟨r.lightVars, r.toks⟩).length ≤
      (encHeavyNode r).length).trans (hm r hr)

private theorem computableInO_heavyStage :
    ∃ D, BoxInO heavyStage encHeavyStageIn (encList encFormulaNode)
      (fun p => (encHeavyStageIn p).length) (fun p => p.nodes.length * 2 ^ p.hCnt)
      (fun p => p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes) D := by
  obtain ⟨c, d, hd1, hiter_enc⟩ := heavyStage_iter_enc
  let N (p : HeavyStageIn) := p.nodes.length * 2 ^ p.hCnt
  let S (p : HeavyStageIn) := p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes
  let W (p : HeavyStageIn) := (S p + 1) ^ d
  have hCnt_W : HeavyStageIn.hCnt ≼ W := BigOLe.of_le_pow hd1 fun _ => by dsimp only [S]; omega
  obtain ⟨_, hmap0⟩ := computableInO_streamMapWith_box
    (computableInO_prod_box (toBox0 (N := N) (W := W) encHeavyStageIn_hCnt_inO)
      (toBox0 (N := N) (W := W) encHeavyStageIn_dMax_inO))
    (toBox0 (N := N) (W := W) encHeavyStageIn_nodes_inO) pt_splitHeavyNode
    ((BigOLe.of_le_linear 2 2 fun _ => by dsimp only [S]; enc_len [encUnary_apply]).trans
      (BigOLe.le_succ_pow hd1))
    (BigOLe.of_le fun _ => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    (mem_le_of_listMax_le hd1 fun _ => by dsimp only [S]; omega)
  obtain ⟨_, hcnt⟩ := box_unary_to_bin (toBox0 (N := N) (W := W) encHeavyStageIn_hCnt_inO) hCnt_W
  obtain ⟨_, hiter⟩ := computableInO_iterFlatMap_box hcnt hmap0 pt_heavyBranchStep hCnt_W
    (iterFlatMap_box_bound hiter_enc)
  obtain ⟨dm, hproj⟩ := computableInO_streamMap_box hiter
    (encFormulaNode_mk_polyTime (encHeavyNode_lightVars_polyTime id')
      (encHeavyNode_toks_polyTime id'))
    (BigOLe.of_le fun p => (hiter_enc p p.hCnt le_rfl).1)
    ⟨c, fun p => (hiter_enc p p.hCnt le_rfl).2⟩
  exact collapse_pow_box_eq hproj fun _ => rfl

private theorem fixStage_iter_enc :
    ∃ c d, 1 ≤ d ∧ ∀ (p : FixStageIn) (k : ℕ), k ≤ p.param.fCnt →
      let S := (encFixParam p.param).length +
        listMax (fun r => (encFormulaNode r).length) p.nodes
      (fixBranchPass^[k] (p.nodes.map
          (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo))).length ≤
        p.nodes.length * 2 ^ p.param.fCnt ∧
      ∀ q ∈ fixBranchPass^[k] (p.nodes.map
          (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)),
        (encFixNode q).length ≤ c * ((S + 1) ^ d + 1) :=
  iter_map_branch_enc_bound FixStageIn.param FixStageIn.nodes (fun p => p.param.fCnt)
    (fun p => (encFixParam p.param).length + listMax (fun r => (encFormulaNode r).length) p.nodes)
    (fun par => decompAndChoose par.env.n par.env.table par.bX par.mLo) fixBranchStep
    pt_decompAndChoose
    (fun _ _ hnd => by
      have _ := le_listMax (f := fun r => (encFormulaNode r).length) hnd
      rw [pow_one]
      enc_len)
    (fun M q => (encList encMacroTok q.macroToks).length ≤ M ∧
      (encList encNat q.freeVars).length ≤ M ∧ q.fixVars.length + q.rho.length ≤ M ∧
      (∀ u ∈ q.fixVars, (encNat u).length ≤ M) ∧ (∀ a ∈ q.rho, (encNat a.1).length ≤ M))
    (fun q => by cases h : q.fixVars <;> simp [fixBranchStep, h])
    (fun _ _ _ _ hq =>
      have hfv := listEncBounded_of_length_le ((encFixNode_fixVars_length_le _).trans hq)
      ⟨(encFixNode_macroToks_length_le _).trans hq, (encFixNode_freeVars_length_le _).trans hq,
        by simpa [decompAndChoose] using hfv.1, hfv.2, fun _ ha => by simp [decompAndChoose] at ha⟩)
    (fun M r ⟨h1a, h1b, h2, h3, h4⟩ q hqr => by
      cases hfv : r.fixVars with
      | nil =>
        simp only [fixBranchStep, hfv, List.mem_singleton] at hqr
        exact hqr ▸ ⟨h1a, h1b, h2, h3, h4⟩
      | cons v vs =>
        simp only [fixBranchStep, hfv, List.mem_cons, List.not_mem_nil, or_false] at hqr
        have hv_enc : (encNat v).length ≤ M := h3 v (hfv ▸ List.mem_cons_self ..)
        have hvs_enc : ∀ u ∈ vs, (encNat u).length ≤ M := fun u hu =>
          h3 u (hfv ▸ List.mem_cons_of_mem _ hu)
        have hsum : vs.length + (r.rho.length + 1) ≤ M := by
          rw [hfv, List.length_cons] at h2
          omega
        rcases hqr with rfl | rfl <;>
          exact ⟨h1a, h1b, by simpa using hsum, hvs_enc, fun a ha =>
            (List.mem_cons.1 ha).elim (fun h => h ▸ hv_enc) (h4 a)⟩)
    (fun M q ⟨h1a, h1b, h2, h3, h4⟩ => by
      have _ := length_encList_le_mul encNat (by omega : q.fixVars.length ≤ M) h3
      have _ := length_encList_le_mul (encProd encNat encBool) (by omega : q.rho.length ≤ M)
        (b := 2 * M + 2) fun a ha => by have := h4 a ha; enc_len
      simp only [encFixNode_apply, encFixNodeFields, length_encProd]
      nlinarith)

private theorem fixStage_bounds :
    ∃ c d, 1 ≤ d ∧ ∀ p : FixStageIn,
      let S := (encFixParam p.param).length +
        listMax (fun r => (encFormulaNode r).length) p.nodes
      (fixStage p).length ≤ p.nodes.length * 2 ^ p.param.fCnt ∧
      ∀ q ∈ fixStage p, (encFormulaNode q).length ≤ c * ((S + 1) ^ d + 1) := by
  obtain ⟨c1, d1, hd1, hiter⟩ := fixStage_iter_enc
  obtain ⟨cre, dre, hcre⟩ := pt_reassembleFixNode.polyBounded_length.exists_le
  refine ⟨cre * (2 * (c1 + 3) + 1) ^ dre, d1 * dre + 1, by omega, fun p => ?_⟩
  intro S
  obtain ⟨hl, hall⟩ := hiter p p.param.fCnt le_rfl
  refine ⟨by unfold fixStage; rw [List.length_map]; exact hl, fun q hq => ?_⟩
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hq
  have _ : (encRoundEnv p.param.env).length ≤ S :=
    (encFixParam_env_length_le p.param).trans (Nat.le_add_right _ _)
  have _ := (Nat.le_succ S).trans (Nat.le_self_pow (by omega : d1 ≠ 0) (S + 1))
  have _ : 1 ≤ (S + 1) ^ d1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have _ : (encFixNode fn).length ≤ c1 * ((S + 1) ^ d1 + 1) := hall fn hfn
  exact poly_lift_exp (poly_bound_of_pow (hcre (p.param.env, fn))
    (by nlinarith [@length_encProd _ _ encRoundEnv encFixNode (p.param.env, fn)] :
      (encProd encRoundEnv encFixNode (p.param.env, fn)).length ≤
        (c1 + 3) * ((S + 1) ^ d1 + 1))) (Nat.le_succ _)

private theorem computableInO_fixStage :
    ∃ D, BoxInO fixStage encFixStageIn (encList encFormulaNode)
      (fun p => (encFixStageIn p).length) (fun p => p.nodes.length * 2 ^ p.param.fCnt)
      (fun p => (encFixParam p.param).length +
        listMax (fun r => (encFormulaNode r).length) p.nodes) D := by
  obtain ⟨c, d, hd1, hiter_enc⟩ := fixStage_iter_enc
  let N (p : FixStageIn) := p.nodes.length * 2 ^ p.param.fCnt
  let S (p : FixStageIn) :=
    (encFixParam p.param).length + listMax (fun r => (encFormulaNode r).length) p.nodes
  let W (p : FixStageIn) := (S p + 1) ^ d
  have hfCnt_W : (fun p : FixStageIn => p.param.fCnt) ≼ W :=
    BigOLe.of_le_pow hd1 fun p => Nat.le_trans
      (by simpa only [encUnary_apply, List.length_replicate] using
        encFixParam_fCnt_length_le p.param)
      (Nat.le_add_right _ _)
  obtain ⟨_, hfix0_raw⟩ := computableInO_streamMapWith_box
    (toBox0 (N := N) (W := W) encFixStageIn_param_inO)
    (toBox0 (N := N) (W := W) encFixStageIn_nodes_inO) pt_decompAndChoose
    (BigOLe.of_le_pow hd1 fun _ => Nat.le_add_right _ _)
    (BigOLe.of_le fun _ => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    (mem_le_of_listMax_le hd1 fun _ => Nat.le_add_left _ _)
  let liftPar {α : Type} {encOut : α ↪ List Bool} {f : FixParam → α}
      (hf : ComputableInOWithOutput f encFixParam encOut
        (fun s => (encFixParam s).length) (fun s => (encFixParam s).length)) :=
    liftBox0 (N := N) (W := W) encFixStageIn_param_inO encFixStageIn_param_length_le hf
  obtain ⟨_, hcnt⟩ := box_unary_to_bin (liftPar encFixParam_fCnt_inO) hfCnt_W
  obtain ⟨_, hiter⟩ := computableInO_iterFlatMap_box hcnt hfix0_raw
    pt_fixBranchStep hfCnt_W (iterFlatMap_box_bound hiter_enc)
  obtain ⟨dr, hreass⟩ := computableInO_streamMapWith_box (liftPar encFixParam_env_inO)
    hiter pt_reassembleFixNode
    (BigOLe.of_le_pow hd1 fun p => (encFixParam_env_length_le p.param).trans (Nat.le_add_right _ _))
    (BigOLe.of_le fun p => (hiter_enc p p.param.fCnt le_rfl).1)
    ⟨c, fun p => (hiter_enc p p.param.fCnt le_rfl).2⟩
  exact collapse_pow_box_eq hreass fun _ => rfl

/-! ### `shrinkRound` streaming bound -/

private abbrev roundHCnt (st : RoundState) : ℕ := st.nCur / 10
private abbrev roundDMax (st : RoundState) : ℕ := 10 * st.lCur / st.nCur
private abbrev roundMLo (st : RoundState) : ℕ :=
  (st.nCur - roundHCnt st) / (2 * 2 ^ talA st.env.n)
private abbrev roundFCnt (st : RoundState) : ℕ := (st.nCur - roundHCnt st) - roundMLo st
private abbrev roundLNext (q C_nat : ℕ) (st : RoundState) : ℕ := 2 * roundBX q C_nat (roundHdr st)
private abbrev roundFixParam (q C_nat : ℕ) (st : RoundState) : FixParam :=
  ⟨st.env, roundBX q C_nat (roundHdr st), roundMLo st, roundFCnt st⟩
private abbrev roundLight (st : RoundState) : List FormulaNode :=
  heavyStage ⟨roundHCnt st, roundDMax st, st.good⟩
private abbrev roundBadNodes (q C_nat : ℕ) (st : RoundState) : List FormulaNode :=
  (roundReassembled q C_nat st).filter fun p =>
    decide (roundLNext q C_nat st < leafCountToks p.toks)
private abbrev roundBadWeighted (q C_nat : ℕ) (st : RoundState) : List WeightedNode :=
  (roundBadNodes q C_nat st).map fun p => ⟨p.vars, p.toks, 1⟩

private def roundElseWork (q C_nat : ℕ) (st : RoundState) : ℕ :=
  st.good.length * 2 ^ (st.nCur - roundMLo st) +
    (roundBadNodes q C_nat st).length * 2 ^ roundMLo st

private abbrev roundElseWidth (st : RoundState) : ℕ :=
  (encRoundHdr (roundHdr st)).length + listMax (fun r => (encFormulaNode r).length) st.good +
    st.good.length.size + (encNat st.bad).length

private theorem roundHdr_size_le (st : RoundState) :
    roundHCnt st ≤ roundElseWidth st ∧ roundDMax st ≤ 10 * roundElseWidth st ∧
    roundMLo st ≤ roundElseWidth st ∧ st.nCur ≤ roundElseWidth st ∧
    st.lCur ≤ roundElseWidth st ∧ (encRoundHdr (roundHdr st)).length ≤ roundElseWidth st := by
  have hw : (encRoundHdr (roundHdr st)).length ≤ roundElseWidth st := by
    dsimp only [roundElseWidth]
    omega
  have hn : st.nCur ≤ roundElseWidth st :=
    Nat.le_trans (by simpa only [roundHdr, encUnary_apply, List.length_replicate] using
      encRoundHdr_nCur_length_le (roundHdr st)) hw
  have hl : st.lCur ≤ roundElseWidth st :=
    Nat.le_trans (by simpa only [roundHdr, encUnary_apply, List.length_replicate] using
      encRoundHdr_lCur_length_le (roundHdr st)) hw
  exact ⟨(Nat.div_le_self _ _).trans hn, (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left 10 hl),
    ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans hn, hn, hl, hw⟩

private theorem roundHCnt_add_roundFCnt (st : RoundState) :
    roundHCnt st + roundFCnt st = st.nCur - roundMLo st := by
  have _ := Nat.div_le_self st.nCur 10
  have _ := Nat.div_le_self (st.nCur - st.nCur / 10) (2 * 2 ^ talA st.env.n)
  dsimp only [roundHCnt, roundFCnt, roundMLo]
  omega

private theorem roundLNext_enc_le (q C_nat : ℕ) (st : RoundState) :
    (encUnary (roundLNext q C_nat st)).length ≤ (6 * C_nat + 32) * (roundElseWidth st + 1) := by
  have _ : roundBX q C_nat (roundHdr st) ≤ 3 * C_nat * roundElseWidth st + 16 :=
    Nat.add_le_add_right ((Nat.div_le_self _ _).trans
      (Nat.mul_le_mul_left _ (roundHdr_size_le st).2.2.2.2.1)) 16
  rw [encUnary_apply, List.length_replicate]
  dsimp only [roundLNext]
  nlinarith

private structure RoundElseInvs (q C_nat : ℕ) where
  D : ℕ
  hD : 1 ≤ D
  heavy_work : ∀ st, st.good.length * 2 ^ roundHCnt st ≤ roundElseWork q C_nat st
  light_len : ∀ st, (roundLight st).length ≤ roundElseWork q C_nat st
  fix_work : ∀ st, (roundLight st).length * 2 ^ roundFCnt st ≤ roundElseWork q C_nat st
  reass_len : ∀ st, (roundReassembled q C_nat st).length ≤ roundElseWork q C_nat st
  fpar_P : (fun st => (encFixParam (roundFixParam q C_nat st)).length) ≼
    fun st => (roundElseWidth st + 1) ^ D
  cL : ℕ
  light_P : ∀ st, ∀ r ∈ roundLight st,
    (encFormulaNode r).length ≤ cL * ((roundElseWidth st + 1) ^ D + 1)
  cR : ℕ
  reass_P : ∀ st, ∀ r ∈ roundReassembled q C_nat st,
    (encFormulaNode r).length ≤ cR * ((roundElseWidth st + 1) ^ D + 1)
  badN_sz : (fun st => (roundBadNodes q C_nat st).length.size) ≼ roundElseWidth
  badSat_sz :
    (fun st => (encNat (bruteForceWeighted (roundMLo st) (roundBadWeighted q C_nat st))).length) ≼
      roundElseWidth

private theorem shrinkRoundElse_size_invs (q C_nat : ℕ) (hq : 1 ≤ q) :
    Nonempty (RoundElseInvs q C_nat) := by
  obtain ⟨cfpar, dfpar, hcfpar⟩ :=
    (pt_roundHdrParams q C_nat hq).fixParam.polyBounded_length.exists_le
  obtain ⟨cHS, dHS, hdHS, hHS_b⟩ := heavyStage_bounds
  obtain ⟨cFS, dFS, hdFS, hFS_b⟩ := fixStage_bounds
  let D2 := max dfpar dHS + 1
  let D := D2 * dFS + 1
  have hfix_N (st : RoundState) :
      (roundLight st).length * 2 ^ roundFCnt st ≤ st.good.length * 2 ^ (st.nCur - roundMLo st) :=
    (Nat.mul_le_mul_right _ (hHS_b ⟨roundHCnt st, roundDMax st, st.good⟩).1).trans_eq
      (by rw [Nat.mul_assoc, ← pow_add, roundHCnt_add_roundFCnt])
  have hre_N (st : RoundState) :
      (roundReassembled q C_nat st).length ≤ st.good.length * 2 ^ (st.nCur - roundMLo st) :=
    (hFS_b ⟨roundFixParam q C_nat st, roundLight st⟩).1.trans (hfix_N st)
  have hD2_le : D2 ≤ D := (Nat.le_mul_of_pos_right D2 (by omega : 0 < dFS)).trans (Nat.le_succ _)
  have hfpar_D2 (st : RoundState) :
      (encFixParam (roundFixParam q C_nat st)).length ≤
        cfpar * ((roundElseWidth st + 1) ^ D2 + 1) :=
    poly_lift_exp ((hcfpar (roundHdr st)).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.add_le_add_right (roundHdr_size_le st).2.2.2.2.2 1) _).trans
        (Nat.le_succ _)))) (Nat.le_succ_of_le (le_max_left _ _))
  have hlight_D2 (st : RoundState) (r : FormulaNode) (hr : r ∈ roundLight st) :
      (encFormulaNode r).length ≤ cHS * 20 ^ dHS * ((roundElseWidth st + 1) ^ D2 + 1) :=
    poly_pow_step ((hHS_b ⟨roundHCnt st, roundDMax st, st.good⟩).2 r hr)
      (by
        obtain ⟨_, _, _, _, _, _⟩ := roundHdr_size_le st
        dsimp only [roundElseWidth] at *
        omega)
      (Nat.succ_pos _) (Nat.le_succ_of_le (le_max_right _ _)) (by decide)
  let cMid := cfpar + cHS * 20 ^ dHS
  have hreass_P (st : RoundState) (r : FormulaNode) (hr : r ∈ roundReassembled q C_nat st) :
      (encFormulaNode r).length ≤
        cFS * (2 * cMid + 1) ^ dFS * ((roundElseWidth st + 1) ^ D + 1) :=
    poly_lift_exp (by
      have h1 : 1 ≤ (roundElseWidth st + 1) ^ D2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      simpa only [← pow_mul] using poly_pow_step
        ((hFS_b ⟨roundFixParam q C_nat st, roundLight st⟩).2 r hr)
        (by dsimp only [cMid]; nlinarith [hfpar_D2 st, listMax_le (hlight_D2 st)]) h1 le_rfl
        (by omega)) (Nat.le_succ _)
  have hbadN_sz : (fun st => (roundBadNodes q C_nat st).length.size) ≼ roundElseWidth :=
    BigOLe.size_of_le_mul_two_pow (B := fun st => st.good.length) (k := fun st => st.nCur)
      (fun st => ((List.length_filter_le _ _).trans (hre_N st)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
      (BigOLe.of_le fun _ => by dsimp only [roundElseWidth]; omega)
      (BigOLe.of_le fun st => (roundHdr_size_le st).2.2.2.1)
  have hN_hs (st : RoundState) : st.good.length * 2 ^ roundHCnt st ≤ roundElseWork q C_nat st :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (roundHCnt_add_roundFCnt st ▸ Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
  exact ⟨⟨D, by omega, hN_hs,
    fun st => (hHS_b ⟨roundHCnt st, roundDMax st, st.good⟩).1.trans (hN_hs st),
    fun st => (hfix_N st).trans (Nat.le_add_right _ _),
    fun st => (hre_N st).trans (Nat.le_add_right _ _),
    ⟨cfpar, fun st => poly_lift_exp (hfpar_D2 st) hD2_le⟩,
    cHS * 20 ^ dHS, fun st r hr => poly_lift_exp (hlight_D2 st r hr) hD2_le,
    _, hreass_P, hbadN_sz,
    BigOLe.encNat_le_mul_two_pow (B := fun st => (roundBadNodes q C_nat st).length) (k := roundMLo)
      (fun st => by simpa [roundBadWeighted, Function.comp_def] using
        bruteForceWeighted_le_sum (roundMLo st) (roundBadWeighted q C_nat st))
      hbadN_sz (BigOLe.of_le fun st => (roundHdr_size_le st).2.2.1)⟩⟩

private theorem co_roundHdr :
    ComputableInOWithOutput roundHdr encRoundState encRoundHdr
      (fun st => (encRoundState st).length) (fun st => (encRoundState st).length) :=
  (encRoundHdr_mk_inO encRoundState_env_inO encRoundState_nCur_inO
    encRoundState_lCur_inO).weaken
    ⟨3, fun _ => by dsimp only; omega⟩ ⟨3, fun _ => by dsimp only; omega⟩

private theorem co_roundHdr_comp {q C_nat : ℕ} {α : Type} {encOut : α ↪ List Bool}
    {f : RoundHdr → α} {D : ℕ} (hD : 1 ≤ D)
    (hf : ComputableInPolyTime f encRoundHdr encOut) :
    ∃ d, BoxInO (fun st => f (roundHdr st)) encRoundState encOut
      (fun st => (encRoundState st).length) (roundElseWork q C_nat)
      (fun st => (roundElseWidth st + 1) ^ D) d :=
  computableInO_comp_polyTime_box (toBox0 co_roundHdr) hf
    (BigOLe.of_le_pow hD fun st => (roundHdr_size_le st).2.2.2.2.2)

private theorem computableInO_roundReassembled (q C_nat : ℕ) (hq : 1 ≤ q) :
    ∃ D, BoxInO (roundReassembled q C_nat) encRoundState (encList encFormulaNode)
      (fun st => (encRoundState st).length) (roundElseWork q C_nat) roundElseWidth D := by
  have hp := pt_roundHdrParams q C_nat hq
  obtain ⟨dHS, io_HS⟩ := computableInO_heavyStage
  obtain ⟨dFS, io_FS⟩ := computableInO_fixStage
  obtain ⟨inv⟩ := shrinkRoundElse_size_invs q C_nat hq
  let E (st : RoundState) := (encRoundState st).length
  let N (st : RoundState) := roundElseWork q C_nat st
  let P (st : RoundState) := (roundElseWidth st + 1) ^ inv.D
  have hS_P : roundElseWidth ≼ P := BigOLe.le_succ_pow inv.hD
  obtain ⟨d1, co_hCnt⟩ := co_roundHdr_comp (q := q) (C_nat := C_nat) inv.hD hp.hCnt
  obtain ⟨d2, co_dMax⟩ := co_roundHdr_comp (q := q) (C_nat := C_nat) inv.hD hp.dMax
  obtain ⟨d3, co_fpar⟩ := co_roundHdr_comp (q := q) (C_nat := C_nat) inv.hD hp.fixParam
  let dHIn := max (max d1 d2) 1
  have co_hsIn :
      BoxInO (fun st : RoundState => (⟨roundHCnt st, roundDMax st, st.good⟩ : HeavyStageIn))
        encRoundState encHeavyStageIn E N P dHIn :=
    let leH (k : ℕ) (hk : k ≤ dHIn) := linearPolyBox_exp_le (E := E) (N := N) (W := P) hk
    let hw := (leH d1 (by omega)).add ((leH d2 (by omega)).add (leH 0 (Nat.zero_le _)))
    (encHeavyStageIn_mk_inO co_hCnt co_dMax
      (toBox0 (N := N) (W := P) encRoundState_good_inO)).weaken hw hw
  have co_light := computableInO_comp_box co_hsIn io_HS
    ((BigOLe.of_le fun st => by
      have _ := encRoundState_good_length_le st
      obtain ⟨_, _, _, _, _, _⟩ := roundHdr_size_le st
      enc_len [encHeavyStageIn_apply, encHeavyStageInFields, encUnary_apply] :
        (fun st => (encHeavyStageIn _).length) ≼
          fun st => (encRoundState st).length + 22 * roundElseWidth st + 2).trans
      (BigOLe.linearPolyBox_base.add
        (((BigOLe.width_linearPolyBox hS_P (by omega)).const_mul 22).add (BigOLe.const 2 _))))
    (BigOLe.of_le inv.heavy_work)
    ((BigOLe.of_le_linear 12 0 fun st => by
      obtain ⟨_, _, _, _, _, _⟩ := roundHdr_size_le st
      dsimp only [roundElseWidth] at *
      omega :
        (fun st => roundHCnt st + roundDMax st +
          listMax (fun r => (encFormulaNode r).length) st.good) ≼ roundElseWidth).trans hS_P)
  let dFIn := max (max d3 (max (max dHIn dHS) 1)) 1
  have co_fsIn :
      BoxInO (fun st : RoundState => (⟨roundFixParam q C_nat st, roundLight st⟩ : FixStageIn))
        encRoundState encFixStageIn E N P dFIn :=
    let hw := (linearPolyBox_exp_le (E := E) (N := N) (W := P) (by omega : d3 ≤ dFIn)).add
      (linearPolyBox_exp_le (by omega : max (max dHIn dHS) 1 ≤ dFIn))
    (encFixStageIn_mk_inO co_fpar co_light).weaken hw hw
  have co_reass := computableInO_comp_box co_fsIn io_FS
    (by
      simpa only [encFixStageIn_apply, encFixStageInFields] using
        BigOLe.encProd_list_linearPolyBox encFixParam encFormulaNode inv.fpar_P
          (BigOLe.of_le inv.light_len) ⟨inv.cL, inv.light_P⟩ (by omega))
    (BigOLe.of_le inv.fix_work) (inv.fpar_P.add (BigOLe.listMax_of_mem_le inv.light_P))
  exact collapse_pow_box_eq co_reass fun _ => rfl

private theorem computableInO_shrinkRoundElse (q C_nat : ℕ) (hq : 1 ≤ q) :
    ∃ D, BoxInO (shrinkRoundElse q C_nat) encRoundState encRoundState
      (fun st => (encRoundState st).length) (roundElseWork q C_nat) roundElseWidth D := by
  have hp := pt_roundHdrParams q C_nat hq
  obtain ⟨_, co_reass_raw⟩ := computableInO_roundReassembled q C_nat hq
  obtain ⟨inv⟩ := shrinkRoundElse_size_invs q C_nat hq
  let E (st : RoundState) := (encRoundState st).length
  let N (st : RoundState) := roundElseWork q C_nat st
  let P (st : RoundState) := (roundElseWidth st + 1) ^ inv.D
  have hS_P : roundElseWidth ≼ P := BigOLe.le_succ_pow inv.hD
  have co_reass := co_reass_raw.weaken_N_pow (fun _ => le_rfl) inv.hD
  obtain ⟨dL, co_lNext⟩ := co_roundHdr_comp (q := q) (C_nat := C_nat) inv.hD hp.lNext
  obtain ⟨_, co_mLo⟩ := co_roundHdr_comp (q := q) (C_nat := C_nat) inv.hD hp.mLoBin
  obtain ⟨dMu, co_mLoU⟩ := co_roundHdr_comp (q := q) (C_nat := C_nat) inv.hD hp.mLoUnary
  have hlNext_P : (fun st => (encUnary (roundLNext q C_nat st)).length) ≼ P :=
    BigOLe.trans ⟨6 * C_nat + 32, roundLNext_enc_le q C_nat⟩ hS_P
  let filt (pred : ℕ × FormulaNode → Bool)
      (hpred : ComputableInPolyTime pred (encProd encUnary encFormulaNode) encBool) :=
    computableInO_streamFilterWith_box co_lNext co_reass hpred hlNext_P
      (BigOLe.of_le inv.reass_len) ⟨inv.cR, inv.reass_P⟩
  obtain ⟨dG, co_goodN⟩ := filt (fun p => decide (leafCountToks p.2.toks ≤ p.1)) (by polytime)
  obtain ⟨_, co_badN⟩ := filt (fun p => decide (p.1 < leafCountToks p.2.toks)) (by polytime)
  have hbadN_len (st : RoundState) : (roundBadNodes q C_nat st).length ≤ N st :=
    (List.length_filter_le _ _).trans (inv.reass_len st)
  obtain ⟨_, co_badW⟩ := computableInO_streamMap_box co_badN pt_unitWeighted
    (BigOLe.of_le hbadN_len) ⟨inv.cR, fun st r hr => inv.reass_P st r (List.mem_filter.1 hr).1⟩
  obtain ⟨dAdd, co_badTot⟩ := computableInO_add_bruteForceWeighted_box
    (toBox0 (N := N) (W := P) encRoundState_bad_inO) co_mLo co_badW
    (BigOLe.of_le_pow inv.hD fun _ => by dsimp only [roundElseWidth]; omega)
    (BigOLe.of_le_pow inv.hD fun st => (roundHdr_size_le st).2.2.1)
    (BigOLe.of_le fun st => (List.length_map ..).le.trans (hbadN_len st))
    (BigOLe.of_le fun _ => (Nat.mul_le_mul_right _ (List.length_map ..).le).trans
      (Nat.le_add_left _ _))
    ((by simpa only [List.length_map] using inv.badN_sz :
      (fun st => (roundBadWeighted q C_nat st).length.size) ≼ roundElseWidth).trans hS_P)
    (cW := 3 * inv.cR + 3) (fun st u hu => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
      have _ := inv.reass_P st r (List.mem_filter.1 hr).1
      dsimp only [P]
      nlinarith [encWeightedNode_unit_le r, Nat.zero_le ((roundElseWidth st + 1) ^ inv.D)])
    (inv.badSat_sz.trans hS_P)
  let Dfin := max (max dMu dL) (max dG dAdd)
  let leF (k : ℕ) (hk : k ≤ Dfin) := linearPolyBox_exp_le (E := E) (N := N) (W := P) hk
  have hw := (leF 0 (Nat.zero_le _)).add
    ((leF dMu (by omega)).add ((leF dL (by omega)).add
      ((leF dG (by omega)).add (leF dAdd (by omega)))))
  exact collapse_pow_box_eq ((encRoundState_mk_inO (toBox0 (N := N) (W := P)
    encRoundState_env_inO) co_mLoU co_lNext co_goodN co_badTot).weaken hw hw) fun _ => rfl

/-- Native `MultiTapeTM` streaming `ComputableInOWithOutput` bound for `shrinkRound`. -/
theorem computableInO_shrinkRound (q C_nat : ℕ) (hq : 1 ≤ q) :
    ∃ D, ComputableInOWithOutput (shrinkRound q C_nat) encRoundState encRoundState
      (fun st => (encRoundState st).length +
        (roundWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D)
      (fun st => (encRoundState st).length +
        (roundWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D) := by
  obtain ⟨dStop, io_stop⟩ := (pt_roundHdrParams q C_nat hq).stopFlag.exists_computableInO_pow
  obtain ⟨dElse, io_else⟩ := computableInO_shrinkRoundElse q C_nat hq
  have co_ite : ComputableInOWithOutput (shrinkRound q C_nat) encRoundState encRoundState _ _ :=
    ((io_stop.comp co_roundHdr).ite (ComputableInOWithOutput.of_eq fun _ => rfl) io_else).of_enc_eq
      fun _ => rfl
  refine ⟨dStop + dElse, (fun hb => co_ite.weaken hb hb) ⟨4, fun st => ?_⟩⟩
  dsimp only [Function.comp_apply, linearPolyBox, roundElseWidth]
  set S := (encRoundHdr (roundHdr st)).length +
    listMax (fun r => (encFormulaNode r).length) st.good +
    st.good.length.size + (encNat st.bad).length
  have _ : ((encRoundHdr (roundHdr st)).length + 1) ^ dStop ≤
      (roundWork q C_nat st + 1) * (S + 1) ^ (dStop + dElse) :=
    ((Nat.pow_le_pow_left (by omega) dStop).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _))).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  by_cases hfl : roundStopFlag q (roundHdr st) = true
  · rw [ite_eq_left hfl]
    omega
  · rw [ite_eq_right hfl]
    have hW : roundElseWork q C_nat st = roundWork q C_nat st := by
      unfold roundWork roundElseWork roundBadNext
      simp [hfl]
    have _ := Nat.mul_le_mul_left (roundWork q C_nat st + 1)
      (Nat.pow_le_pow_right (by omega : 0 < S + 1) (Nat.le_add_left dElse dStop))
    rw [hW]
    omega

/-! ### `talFinalStage` streaming bound -/

private abbrev finalWidth (p : FinalIn) : ℕ :=
  p.m + p.bKey + p.state.nCur + p.state.good.length.size +
    listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length

private abbrev finalUnitNodes (p : FinalIn) : List WeightedNode :=
  p.state.good.map fun q => ⟨q.vars, q.toks, 1⟩
private abbrev finalLeaves (p : FinalIn) : List WeightedNode :=
  branchWeightedPass^[p.state.nCur - p.m] (finalUnitNodes p)
private abbrev finalKeyed (p : FinalIn) : List KeyTok :=
  (finalLeaves p).map fun q =>
    (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks)
private abbrev finalSorted (p : FinalIn) : List KeyTok := radixSortLSB p.bKey (finalKeyed p)
private abbrev finalWeightedUniq (p : FinalIn) : List WeightedNode :=
  (talFinalUniq p.m p.bKey p.state).map fun q => ⟨List.range p.m, q.1, q.2⟩

private theorem talFinalStage_leaves_enc (p : FinalIn) (k : ℕ) (hk : k ≤ p.state.nCur - p.m) :
    (branchWeightedPass^[k] (finalUnitNodes p)).length ≤
      p.state.good.length * 2 ^ (p.state.nCur - p.m) ∧
    ∀ q ∈ branchWeightedPass^[k] (finalUnitNodes p),
      (encWeightedNode q).length ≤ 4100 * ((finalWidth p + 1) ^ 2 + 1) := by
  let M := listMax (fun r => (encFormulaNode r).length) p.state.good
  obtain ⟨hl, hm⟩ := branchWeightedPass_enc_bound (finalUnitNodes p) (2 * M + 2) k fun q hq => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    have _ := le_listMax (f := fun x => (encFormulaNode x).length) hr
    exact (encWeightedNode_unit_le r).trans (by dsimp only [M]; omega)
  rw [List.length_map] at hl
  refine ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), fun q hq => ?_⟩
  have _ : 2 * M + 14 ≤ 16 * (finalWidth p + 1) := by dsimp only [M, finalWidth]; omega
  nlinarith [hm q hq]

private theorem finalLeaves_len (p : FinalIn) :
    (finalLeaves p).length ≤ p.state.good.length * 2 ^ (p.state.nCur - p.m) :=
  (talFinalStage_leaves_enc p (p.state.nCur - p.m) le_rfl).1

private theorem finalSorted_length (p : FinalIn) :
    (finalSorted p).length = (finalLeaves p).length :=
  ((perm_radixSortLSB p.bKey (finalKeyed p)).length_eq).trans (List.length_map ..)

private theorem liftFinalState {α : Type} {encOut : α ↪ List Bool} {N W : FinalIn → ℕ}
    {f : RoundState → α}
    (hf : ComputableInOWithOutput f encRoundState encOut
      (fun s => (encRoundState s).length) (fun s => (encRoundState s).length)) :
    BoxInO (fun p : FinalIn => f p.state) encFinalIn encOut
      (fun p => (encFinalIn p).length) N W 0 :=
  liftBox0 encFinalIn_state_inO encFinalIn_state_length_le hf

private structure FinalStageInvs where
  D : ℕ
  hD : 2 ≤ D
  cK : ℕ
  key_el : ∀ p, ∀ kt ∈ finalKeyed p, (encKT kt).length ≤ cK * ((finalWidth p + 1) ^ D + 1)
  sort_el : ∀ p, ∀ kt ∈ finalSorted p, (encKT kt).length ≤ cK * ((finalWidth p + 1) ^ D + 1)
  sort_sz : (fun p => (finalSorted p).length.size) ≼ finalWidth
  cU : ℕ
  uniq_el : ∀ p, ∀ u ∈ talFinalUniq p.m p.bKey p.state,
    (encProd encNnfToks encNat u).length ≤ cU * ((finalWidth p + 1) ^ D + 1)
  cW : ℕ
  wU_el : ∀ p, ∀ q ∈ finalWeightedUniq p,
    (encWeightedNode q).length ≤ cW * ((finalWidth p + 1) ^ D + 1)
  fSat_sz : (fun p => (encNat (bruteForceWeighted p.m (finalWeightedUniq p))).length) ≼ finalWidth

private theorem talFinalStage_size_invs : Nonempty FinalStageInvs := by
  obtain ⟨cKey, dKey, hcKey⟩ := pt_weightedToKeyTok.polyBounded_length.exists_le
  let D := 2 * dKey + 2
  let P (p : FinalIn) := (finalWidth p + 1) ^ D
  let cK := cKey * (2 * 4100 + 1) ^ dKey
  have hkey_el (p : FinalIn) (kt : KeyTok) (hkt : kt ∈ finalKeyed p) :
      (encKT kt).length ≤ cK * (P p + 1) := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hkt
    exact poly_lift_exp (poly_bound_of_pow (hcKey q)
      ((talFinalStage_leaves_enc p (p.state.nCur - p.m) le_rfl).2 q hq)) (by dsimp only [D]; omega)
  have hsort_el (p : FinalIn) (kt : KeyTok) (hkt : kt ∈ finalSorted p) :
      (encKT kt).length ≤ cK * (P p + 1) :=
    hkey_el p kt ((perm_radixSortLSB p.bKey (finalKeyed p)).mem_iff.1 hkt)
  have hsort_sz : (fun p => (finalSorted p).length.size) ≼ finalWidth :=
    BigOLe.size_of_le_mul_two_pow (B := fun p => p.state.good.length) (k := fun p => p.state.nCur)
      (fun p => ((finalSorted_length p).le.trans (finalLeaves_len p)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
      (BigOLe.of_le fun _ => by dsimp only [finalWidth]; omega)
      (BigOLe.of_le fun _ => by dsimp only [finalWidth]; omega)
  have ⟨cs, hcs⟩ := hsort_sz
  have huniq_el (p : FinalIn) (u : List NnfTok × ℕ) (hu : u ∈ talFinalUniq p.m p.bKey p.state) :
      (encProd encNnfToks encNat u).length ≤ (2 * cK + cs + 1) * (P p + 1) := by
    obtain ⟨hmem, hcnt⟩ := dedupSorted_mem_and_cnt (finalSorted p) u hu
    obtain ⟨kt, hkt, hu1⟩ := List.mem_map.1 hmem
    have _ := hsort_el p kt hkt
    have _ : (encNnfToks u.1).length ≤ (encKT kt).length := hu1 ▸ by enc_len [encKT]
    have _ : (encNat u.2).length ≤ cs * (finalWidth p + 1) :=
      (length_encNat_eq_size u.2).le.trans ((Nat.size_le_size hcnt).trans (hcs p))
    have _ : finalWidth p + 1 ≤ P p :=
      Nat.le_self_pow (by dsimp only [D]; omega : D ≠ 0) (finalWidth p + 1)
    nlinarith [@length_encProd _ _ encNnfToks encNat u]
  have hwU_el (p : FinalIn) (q : WeightedNode) (hq : q ∈ finalWeightedUniq p) :
      (encWeightedNode q).length ≤ (2 * cK + cs + 8) * (P p + 1) := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    have _ := huniq_el p u hu
    have _ : (encList encNat (List.range p.m)).length ≤ p.m * (2 * p.m + 1) :=
      length_encList_le_mul encNat (by rw [List.length_range]) fun _ hv =>
        (length_encNat_eq_size _).le.trans ((Nat.size_le_self _).trans (List.mem_range.1 hv).le)
    have _ : p.m ≤ finalWidth p := by dsimp only [finalWidth]; omega
    have _ : (finalWidth p + 1) ^ 2 ≤ P p :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D]; omega)
    rw [encWeightedNode_apply, encWeightedNodeFields, length_encProd]
    nlinarith
  have hfSat_sz : (fun p => (encNat (bruteForceWeighted p.m (finalWeightedUniq p))).length) ≼
      finalWidth :=
    BigOLe.encNat_le_mul_two_pow (B := fun p => (finalSorted p).length) (k := fun p => p.m)
      (fun p => (bruteForceWeighted_le_sum p.m (finalWeightedUniq p)).trans_eq (by
        have hmem_k (x : KeyTok) (hx : x ∈ finalSorted p) :=
          List.mem_map.1 ((perm_radixSortLSB p.bKey (finalKeyed p)).mem_iff.1 hx)
        simpa [finalWeightedUniq, talFinalUniq, List.map_map, Function.comp_def] using
          dedupSorted_weighted_sum (fun _ => 1) (finalSorted p) fun a ha b hb heq => by
            obtain ⟨_, _, rfl⟩ := hmem_k a ha
            obtain ⟨_, _, rfl⟩ := hmem_k b hb
            exact encNnfToks.injective (List.append_cancel_right heq)))
      hsort_sz (BigOLe.of_le fun _ => by dsimp only [finalWidth]; omega)
  exact ⟨⟨D, by omega, cK, hkey_el, hsort_el, hsort_sz, _, huniq_el, _, hwU_el, hfSat_sz⟩⟩

private theorem computableInO_talFinalUniq :
    ∃ D, BoxInO (fun p : FinalIn => talFinalUniq p.m p.bKey p.state)
      encFinalIn (encList (encProd encNnfToks encNat))
      (fun p => (encFinalIn p).length) (fun p => p.state.good.length * 2 ^ (p.state.nCur - p.m))
      finalWidth D := by
  obtain ⟨inv⟩ := talFinalStage_size_invs
  obtain ⟨_, io_ded⟩ := computableInO_dedupSorted
  let E (p : FinalIn) := (encFinalIn p).length
  let N (p : FinalIn) := p.state.good.length * 2 ^ (p.state.nCur - p.m)
  let P (p : FinalIn) := (finalWidth p + 1) ^ inv.D
  have hD1 : 1 ≤ inv.D := by have := inv.hD; omega
  have hS_P : finalWidth ≼ P := BigOLe.le_succ_pow hD1
  have hlv_mem (p : FinalIn) (k : ℕ) (hk : k ≤ p.state.nCur - p.m) (q : WeightedNode)
      (hq : q ∈ branchWeightedPass^[k] (finalUnitNodes p)) :
      (encWeightedNode q).length ≤ 4100 * (P p + 1) :=
    poly_lift_exp ((talFinalStage_leaves_enc p k hk).2 q hq) inv.hD
  obtain ⟨_, co_sub⟩ := computableInO_comp_polyTime_box
    (computableInO_prod_box (liftFinalState (N := N) (W := P) encRoundState_nCur_inO)
      (toBox0 (N := N) (W := P) encFinalIn_m_inO))
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - p.2)
      (encProd encUnary encUnary) encNat)
    ((BigOLe.of_le_linear 4 2 fun _ => by dsimp only [finalWidth]; enc_len [encUnary_apply] :
      (fun p : FinalIn => (encProd encUnary encUnary (p.state.nCur, p.m)).length) ≼
        finalWidth).trans hS_P)
  obtain ⟨_, co_att1⟩ := computableInO_streamMap_box
    (liftFinalState (N := N) (W := P) encRoundState_good_inO) pt_unitWeighted
    (BigOLe.of_le fun _ => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    (mem_le_of_listMax_le hD1 fun _ => by dsimp only [finalWidth]; omega)
  obtain ⟨_, co_leaves⟩ := computableInO_iterFlatMap_box co_sub co_att1 pt_branchWeightedStep
    (BigOLe.of_le_pow hD1 fun _ => by dsimp only [Function.comp_apply, finalWidth]; omega)
    (iterFlatMap_box_bound fun p k hk => ⟨(talFinalStage_leaves_enc p k hk).1, hlv_mem p k hk⟩)
  obtain ⟨_, co_keyed⟩ := computableInO_streamMap_box co_leaves pt_weightedToKeyTok
    (BigOLe.of_le finalLeaves_len) ⟨4100, fun p => hlv_mem p (p.state.nCur - p.m) le_rfl⟩
  have hbKey_P : FinalIn.bKey ≼ P := BigOLe.of_le_pow hD1 fun _ => by dsimp only [finalWidth]; omega
  obtain ⟨_, co_bKey⟩ := box_unary_to_bin (toBox0 (N := N) (W := P) encFinalIn_bKey_inO) hbKey_P
  obtain ⟨_, _, co_sorted⟩ := computableInO_radixSortLSB_box co_bKey
    (co_keyed.of_enc_eq fun _ => rfl) (BigOLe.refl E) hbKey_P
    (BigOLe.of_le fun p => (List.length_map ..).le.trans (finalLeaves_len p)) ⟨inv.cK, inv.key_el⟩
  have hsort_N : (fun p : FinalIn => (finalSorted p).length) ≼ N :=
    BigOLe.of_le fun p => (finalSorted_length p).le.trans (finalLeaves_len p)
  have co_uniq := computableInO_comp_box co_sorted io_ded
    (BigOLe.encList_linearPolyBox encKT hsort_N ⟨inv.cK, inv.sort_el⟩ (by omega))
    hsort_N ((inv.sort_sz.trans hS_P).add (BigOLe.listMax_of_mem_le inv.sort_el))
  exact collapse_pow_box_eq co_uniq fun _ => rfl

/-- Native `MultiTapeTM` streaming `ComputableInOWithOutput` bound for `talFinalStage`. -/
theorem computableInO_talFinalStage :
    ∃ D,
      ComputableInOWithOutput
      (fun p : FinalIn => talFinalStage p.m p.bKey p.state) encFinalIn encNat
      (fun p =>
        let L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
        let U_len := (talFinalUniq p.m p.bKey p.state).length
        let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
        (encFinalIn p).length + (L_len + U_len * 2 ^ p.m + 1) * (S + 1) ^ D)
      (fun p =>
        let L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
        let U_len := (talFinalUniq p.m p.bKey p.state).length
        let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
        (encFinalIn p).length + (L_len + U_len * 2 ^ p.m + 1) * (S + 1) ^ D) := by
  obtain ⟨inv⟩ := talFinalStage_size_invs
  obtain ⟨_, co_uniq_raw⟩ := computableInO_talFinalUniq
  let N (p : FinalIn) :=
    p.state.good.length * 2 ^ (p.state.nCur - p.m) +
      (talFinalUniq p.m p.bKey p.state).length * 2 ^ p.m
  let P (p : FinalIn) := (finalWidth p + 1) ^ inv.D
  have hD1 : 1 ≤ inv.D := by have := inv.hD; omega
  have hS_P : finalWidth ≼ P := BigOLe.le_succ_pow hD1
  have co_uniq := co_uniq_raw.weaken_N_pow (N₂ := N) (fun _ => Nat.le_add_right _ _) hD1
  have pt_attM : ComputableInPolyTime
      (fun q : ℕ × (List NnfTok × ℕ) => (⟨List.range q.1, q.2.1, q.2.2⟩ : WeightedNode))
      (encProd encUnary (encProd encNnfToks encNat)) encWeightedNode := by
    have _ := (reencodeList range unary_to_binary).comp (fst encUnary (encProd encNnfToks encNat))
    polytime
  have huniq_N : (fun p => (talFinalUniq p.m p.bKey p.state).length) ≼ N :=
    BigOLe.of_le fun p =>
      (((length_dedupSorted_le (finalSorted p)).trans_eq (finalSorted_length p)).trans
        (finalLeaves_len p)).trans (Nat.le_add_right _ _)
  have hm_P : FinalIn.m ≼ P := BigOLe.of_le_pow hD1 fun _ => by dsimp only [finalWidth]; omega
  obtain ⟨_, co_wU⟩ := computableInO_streamMapWith_box
    (toBox0 (N := N) (W := P) encFinalIn_m_inO) co_uniq pt_attM
    (BigOLe.of_le_pow hD1 fun _ => by dsimp only [finalWidth]; enc_len [encUnary_apply])
    huniq_N ⟨inv.cU, inv.uniq_el⟩
  obtain ⟨_, co_mBin⟩ := box_unary_to_bin (toBox0 (N := N) (W := P) encFinalIn_m_inO) hm_P
  obtain ⟨dAdd, co_tot⟩ := computableInO_add_bruteForceWeighted_box
    (liftFinalState (N := N) (W := P) encRoundState_bad_inO) co_mBin co_wU
    (BigOLe.of_le_pow hD1 fun _ => by dsimp only [finalWidth]; omega) hm_P
    (by simpa only [List.length_map] using huniq_N)
    (BigOLe.of_le fun _ => (Nat.mul_le_mul_right _ (List.length_map ..).le).trans
      (Nat.le_add_left _ _))
    (((BigOLe.of_le fun p => Nat.size_le_size
      ((List.length_map ..).le.trans (length_dedupSorted_le (finalSorted p)))).trans
        inv.sort_sz).trans hS_P)
    inv.wU_el (inv.fSat_sz.trans hS_P)
  exact collapse_pow_box_eq co_tot fun _ => rfl

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
