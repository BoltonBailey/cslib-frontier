/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Point
public import CslibFrontier.Computability.Circuit.Boolean.XorPower
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Design
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField.Bits
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Circuit.Boolean.XorLemma
import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Foundations.Data.BitString.MajorityVote
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basis-independent combinatorial core for depth-preserving BFNW (internal)

Provides the basis-independent probabilistic and counting lemmas driving the four depth-preserving
BFNW reconstruction stages:

* `exists_forall_strictMajority_eq`: elementary Adleman majority amplification over `4 * K + 3`
  samples.
* `flipBit`, `exists_mask_card_hadamardDecode_ne_le`: Hadamard self-correction by mask averaging.
* `exists_strictMajority_singleBlock_err_lt`: predicate-parametric Impagliazzo hard-core boosting
  combined with Yao XOR reconstruction.
* `bfnw_xor_gap_lt`: exponential-decay gap bound for the BFNW repetition count.
* `exists_sign_nw_break`: sign selection for Nisan–Wigderson distinguishing advantage.
-/

public section

namespace Cslib.Complexity.DepthPreservingBFNW.Internal

open Finset Cslib Cslib.BitString Cslib.BinaryField Cslib.Circuits.Boolean
open Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson

/-- **Elementary Adleman majority amplification**: if for every `x ∈ S` (`#S ≤ 2 ^ K`), at most
`1 / 6` of the outcomes `ω : Ω` err on `x`, then some tuple of `4 * K + 3` outcomes makes
`strictMajority` exact on every `x ∈ S`. -/
theorem exists_forall_strictMajority_eq {X Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Finset X) (val : X → Ω → Bool) (target : X → Bool) {K : ℕ} (hS : #S ≤ 2 ^ K)
    (hbad : ∀ x ∈ S, 6 * #{ω : Ω | val x ω ≠ target x} ≤ Fintype.card Ω) :
    ∃ V : Fin (4 * K + 3) → Ω, ∀ x ∈ S,
      strictMajority (4 * K + 3) (fun i => val x (V i)) = target x := by
  classical
  set M := 4 * K + 3
  set R := 2 * K + 2
  set N := Fintype.card Ω
  by_contra hnone
  push Not at hnone
  have hcov : N ^ M ≤
      ∑ x ∈ S, #{V : Fin M → Ω | strictMajority M (fun i => val x (V i)) ≠ target x} := by
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
      (card_le_card (s := (univ : Finset (Fin M → Ω))) fun V _ =>
        let ⟨x, hx, hne⟩ := hnone V
        mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ _, hne⟩⟩).trans card_biUnion_le
  have hsum : 6 ^ R * N ^ M ≤ #S * (2 ^ M * N ^ M) := by
    refine (Nat.mul_le_mul_left _ hcov).trans ?_
    rw [mul_sum]
    refine (sum_le_sum fun x hx => ?_).trans_eq (by rw [sum_const, smul_eq_mul])
    have h := BitString.pow_mul_card_strictMajority_ne_le (val x) (target x) (hbad x hx) M
    rw [show M - M / 2 = R by omega] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow M R))
  have hstrict : 2 ^ K * 2 ^ M < 6 ^ R := by
    have hpow : 2 ^ K * 2 ^ M = 8 * 32 ^ K := by
      rw [← pow_add, show K + M = 3 + 5 * K by omega, pow_add, pow_mul]
      norm_num
    have h6 : 6 ^ R = 36 * 36 ^ K := by
      rw [show R = 2 + 2 * K by omega, pow_add, pow_mul]
      norm_num
    have h32 := Nat.pow_le_pow_left (by decide : 32 ≤ 36) K
    have h36p := Nat.one_le_pow K 36 (by decide)
    omega
  have hlt : #S * (2 ^ M * N ^ M) < 6 ^ R * N ^ M :=
    ((Nat.mul_le_mul_right _ hS).trans_eq (mul_assoc _ _ _).symm).trans_lt
      (Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos Fintype.card_pos))
  omega

/-- Flip bit `j` of a `w`-bit mask without introducing `BooleanRing` `Add`/`Zero` diamonds. -/
@[expose] def flipBit {w : ℕ} (j : Fin w) (s : BitString w) : BitString w :=
  fun l => s l ^^ decide (l = j)

private theorem flipBit_involutive {w : ℕ} (j : Fin w) :
    Function.Involutive (flipBit j) := fun s => funext fun l => by
  dsimp only [flipBit]
  cases s l <;> cases decide (l = j) <;> rfl

private theorem dotProduct_xor_flipBit {w : ℕ} (a s : BitString w) (j : Fin w) :
    ((a ⬝ᵥ s) ^^ (a ⬝ᵥ flipBit j s)) = a j := by
  have hsingle : flipBit j s = s + Pi.single j true := funext fun l => by
    simp only [flipBit, Pi.add_apply, Pi.single_apply]
    split_ifs with h <;> simp only [h, decide_true, decide_false] <;> cases s l <;> rfl
  rw [hsingle]
  change (a ⬝ᵥ s) + (a ⬝ᵥ (s + Pi.single j true)) = a j
  rw [dotProduct_add, dotProduct_single]
  cases a ⬝ᵥ s <;> cases a j <;> rfl

/-- **Hadamard self-correction by mask averaging**: if `C₂` errs on at most a `δ` fraction of
`BitString (u * w + w)` against `equivBits (Q x) ⬝ s`, then some single fixed mask `s₀` yields
`C₁(x)_j = C₂(x, s₀) ^^ C₂(x, flipBit j s₀)` erring on at most a `2 * w * δ` fraction of
`Fin u → BinaryField w`. -/
theorem exists_mask_card_hadamardDecode_ne_le {u w : ℕ} (hw : w ≠ 0)
    (Q : (Fin u → BinaryField w) → BinaryField w) (C₂ : BooleanFunction (u * w + w))
    {δ : ℝ} (herr : (#{y : BitString (u * w + w) |
      C₂ y ≠ BinaryField.equivBits hw
        (Q ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm
          fun i => y (Fin.castAdd w i))) ⬝ᵥ fun j => y (Fin.natAdd (u * w) j)} : ℝ) ≤
      δ * 2 ^ (u * w + w)) :
    ∃ s₀ : BitString w,
      (#{x : Fin u → BinaryField w |
        (BinaryField.equivBits hw).symm (fun j =>
          C₂ (Fin.append (BitString.pointBits (BinaryField.equivBits hw).toEquiv x) s₀) ^^
          C₂ (Fin.append (BitString.pointBits (BinaryField.equivBits hw).toEquiv x)
            (flipBit j s₀))) ≠ Q x} : ℝ) ≤
      2 * w * δ * (Fintype.card (Fin u → BinaryField w) : ℝ) := by
  classical
  let enc := (BinaryField.equivBits hw).toEquiv
  let E : (Fin u → BinaryField w) → BitString w → Prop := fun x s =>
    C₂ (Fin.append (BitString.pointBits enc x) s) ≠ enc (Q x) ⬝ᵥ s
  let dec : BitString w → (Fin u → BinaryField w) → BinaryField w := fun s x =>
    enc.symm fun j =>
      C₂ (Fin.append (BitString.pointBits enc x) s) ^^
      C₂ (Fin.append (BitString.pointBits enc x) (flipBit j s))
  have hE_card : ∑ s : BitString w, #{x : Fin u → BinaryField w | E x s} =
      #{y : BitString (u * w + w) |
        C₂ y ≠ enc (Q ((BitString.pointEquiv enc).symm fun i => y (Fin.castAdd w i))) ⬝ᵥ
          fun j => y (Fin.natAdd (u * w) j)} := by
    have hprod : ∑ s : BitString w, #{x : Fin u → BinaryField w | E x s} =
        #{p : (Fin u → BinaryField w) × BitString w | E p.1 p.2} := by
      rw [card_filter, Fintype.sum_prod_type_right]
      exact sum_congr rfl fun s _ => card_filter (fun x => E x s) univ
    refine hprod.trans (Finset.card_equiv
      ((Equiv.prodCongr (BitString.pointEquiv enc) (Equiv.refl _)).trans
        (Fin.appendEquiv (u * w) w)) fun ⟨x, s⟩ => ?_)
    simp only [mem_filter, mem_univ, true_and, E, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, Fin.appendEquiv_apply, Fin.append_left,
      Fin.append_right, Equiv.symm_apply_apply]
    rfl
  have hpt (s : BitString w) :
      #{x : Fin u → BinaryField w | dec s x ≠ Q x} ≤
        ∑ j : Fin w, (#{x | E x s} + #{x | E x (flipBit j s)}) := by
    refine (card_le_card (t := univ.biUnion fun j : Fin w =>
        ({x | E x s} : Finset _) ∪ ({x | E x (flipBit j s)} : Finset _)) fun x hx => ?_).trans
      (card_biUnion_le.trans (sum_le_sum fun j _ => card_union_le _ _))
    by_contra hnot
    simp only [mem_biUnion, mem_univ, true_and, mem_union, mem_filter, not_exists, not_or,
      E, not_not] at hnot
    refine (mem_filter.1 hx).2 (enc.injective ?_)
    simp only [dec, Equiv.apply_symm_apply]
    funext j
    rw [(hnot j).1, (hnot j).2, dotProduct_xor_flipBit]
  have hsum_le :
      ∑ s : BitString w, #{x : Fin u → BinaryField w | dec s x ≠ Q x} ≤
        2 * w * ∑ s : BitString w, #{x : Fin u → BinaryField w | E x s} :=
    (sum_le_sum fun s _ => hpt s).trans_eq <| by
      rw [sum_comm]
      simp_rw [sum_add_distrib, Fintype.sum_equiv (flipBit_involutive _).toPerm
        (fun s => #{x | E x (flipBit _ s)}) (fun s => #{x | E x s}) fun _ => rfl,
        ← two_mul, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (BitString w)))
    univ_nonempty (f := fun s => (#{x | dec s x ≠ Q x} : ℝ))
    (g := fun _ => 2 * w * δ * (Fintype.card (Fin u → BinaryField w) : ℝ)) <| by
      have hcast : (∑ s : BitString w, (#{x | dec s x ≠ Q x} : ℝ)) ≤
          (2 * w : ℝ) * (∑ s : BitString w, #{x | E x s} : ℕ) := by exact_mod_cast hsum_le
      rw [hE_card] at hcast
      rw [sum_const, card_univ, nsmul_eq_mul, BitString.card, Fintype.card_fun, Fintype.card_fin,
        BinaryField.card hw]
      exact hcast.trans <| (mul_le_mul_of_nonneg_left herr (by positivity)).trans_eq <| by
        push_cast
        rw [← pow_mul, mul_comm w u, pow_add]
        ring
  exact ⟨s₀, hs₀⟩

/-- **Basis-independent depth-preserving Yao XOR reconstruction**: if `C₃` agrees with
`xorPower g₀ t` on more than a `1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ t` fraction of inputs, and
`1 ≤ 3 * ε ^ 2 * δ ^ 2 * T`, then some `strictMajority` of `j < T` single-block restrictions
(optionally negated) of `C₃` errs on fewer than a `δ` fraction of inputs of `g₀`. -/
theorem exists_strictMajority_singleBlock_err_lt {n₀ t T : ℕ}
    (g₀ : BooleanFunction n₀) (C₃ : BooleanFunction (t * n₀)) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hT : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T)
    (hagree : (1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ t) * 2 ^ (t * n₀) <
      (#{x | C₃ x = xorPower g₀ t x} : ℝ)) :
    ∃ (j : ℕ) (idx : Fin j → Fin t) (fill : Fin j → Fin t → BitString n₀) (flip : Fin j → Bool),
      j < T ∧
      (#{y : BitString n₀ |
        strictMajority j (fun l =>
          C₃ (BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y)) ^^ flip l) ≠
          g₀ y} : ℝ) < δ * 2 ^ n₀ := by
  let Adm : BooleanFunction n₀ → Prop := fun h =>
    ∃ (i : Fin t) (fill : Fin t → BitString n₀) (b : Bool),
      h = fun y => C₃ (BitString.blocksEquiv.symm (Function.update fill i y)) ^^ b
  by_cases hG : ∃ (j : ℕ) (gs : Fin j → BooleanFunction n₀),
      j < T ∧ (∀ l, Adm (gs l)) ∧
      (#{x | strictMajority j (fun l => gs l x) ≠ g₀ x} : ℝ) < δ * 2 ^ n₀
  · obtain ⟨j, gs, hjT, hgsAdm, hfew⟩ := hG
    choose idx fill flip hgs_eq using hgsAdm
    refine ⟨j, idx, fill, flip, hjT, ?_⟩
    simpa only [show ∀ y, (strictMajority j fun l =>
        C₃ (BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y)) ^^ flip l) =
        (strictMajority j fun l => gs l y) from fun y =>
      congrArg (strictMajority j) (funext fun l => (congrFun (hgs_eq l) y).symm)] using hfew
  · exfalso
    push Not at hG
    obtain ⟨_, hM⟩ := exists_hardCoreMeasure_of_strictMajority_closed (Small := Adm)
      (Large := fun h => ∃ (j : ℕ) (gs : Fin j → BooleanFunction n₀),
        j < T ∧ (∀ l, Adm (gs l)) ∧ h = fun x => strictMajority j fun l => gs l x)
      hδ hε hT (fun j _ hj gs hgs => ⟨j, gs, hj, hgs, rfl⟩) fun _ ⟨j, gs, hj, hgs, hEq⟩ => by
        subst hEq
        have hne := hG j gs hj hgs
        have hsplit := card_filter_add_card_filter_not (s := univ)
          fun x : BitString n₀ => strictMajority j (fun l => gs l x) = g₀ x
        simp only [card_univ, BitString.card] at hsplit
        rw [div_le_iff₀ (by positivity)]
        cast_linarith [hsplit, hne]
    have hle := hM.card_eq_xorPower_div_le hε' t fun i v b => ⟨i, v, b, rfl⟩
    rw [div_le_iff₀ (by positivity)] at hle
    linarith

/-- Arithmetic check that the BFNW repetition count `t` beats `1 / (24 * m)` error. -/
theorem bfnw_xor_gap_lt {Nδ m : ℕ} (hNδ : 1 ≤ Nδ) (hm : 1 ≤ m) :
    (1 : ℝ) / 2 + 1 / (24 * m) +
      (1 / 2 - 1 / (24 * m)) * (1 - 1 / (Nδ : ℝ)) ^ (Nδ * (Nat.log 2 (24 * m) + 2)) <
    1 / 2 + 1 / (12 * m) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < Nδ := by exact_mod_cast hNδ
  have hbase_nn : 0 ≤ (1 : ℝ) - 1 / Nδ := by
    rw [sub_nonneg, div_le_one hNpos]
    exact_mod_cast hNδ
  have hexp : (1 - (1 : ℝ) / Nδ) ^ Nδ ≤ 1 / 2 := by
    have h1 : 1 - (1 : ℝ) / Nδ ≤ Real.exp (-(1 / (Nδ : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (Nδ : ℝ)))]
    refine (pow_le_pow_left₀ hbase_nn h1 Nδ).trans ?_
    rw [← Real.exp_natCast_mul, show (Nδ : ℝ) * -(1 / (Nδ : ℝ)) = -1 by field_simp,
      Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hlt : (1 - 1 / (Nδ : ℝ)) ^ (Nδ * (Nat.log 2 (24 * m) + 2)) < 1 / (48 * m) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg hbase_nn Nδ) hexp _).trans_lt ?_
    rw [one_div_pow, one_div_lt_one_div (by positivity) (by positivity)]
    have hpow2 : 48 * m < 2 ^ (Nat.log 2 (24 * m) + 2) := by
      have := Nat.lt_pow_succ_log_self Nat.one_lt_two (24 * m)
      rw [pow_succ]
      omega
    exact_mod_cast hpow2
  have hpos_coeff : (0 : ℝ) < 1 / 2 - 1 / (24 * m) := by
    have : 1 / (24 * (m : ℝ)) ≤ 1 / 24 :=
      one_div_le_one_div_of_le (by norm_num) (by cast_linarith [hm])
    linarith
  have hprod := mul_lt_mul_of_pos_left hlt hpos_coeff
  have hpos_inv : (0 : ℝ) < 1 / (48 * m) := by positivity
  nlinarith [show (1 : ℝ) / (12 * m) = 2 * (1 / (24 * m)) by ring,
    show (1 : ℝ) / (24 * m) = 2 * (1 / (48 * m)) by ring]

/-- Sign-selection lemma for Nisan–Wigderson distinguishing advantage (parameterized by an
abstract `Design` so elaboration never unfolds `greedyMasks`). -/
theorem exists_sign_nw_break {ℓ n a m : ℕ} (D : Design ℓ n a m)
    (g : BooleanFunction n) (test : BooleanFunction m) {ε : ℝ}
    (hbreak : ε <
      |(#{z : BitString ℓ | test (generator D g z) = true} : ℝ) / 2 ^ ℓ -
        (#{r : BitString m | test r = true} : ℝ) / 2 ^ m|) :
    ∃ negC : Bool,
      ε ≤ ((generator D g).realExperiment
            (fun y => PMF.pure (if negC then !test y else test y)) true).toReal -
          (Generator.idealExperiment
            (fun y => PMF.pure (if negC then !test y else test y)) true).toReal := by
  have hcomp {k : ℕ} (p : BooleanFunction k) :
      (#{z : BitString k | (!p z) = true} : ℝ) / 2 ^ k =
        1 - (#{z : BitString k | p z = true} : ℝ) / 2 ^ k := by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (BitString k)))
      (fun z => p z = true)
    have hne : #{z | (!p z) = true} = #{z | ¬ p z = true} :=
      congrArg Finset.card (filter_congr fun _ _ => by simp)
    rw [card_univ, BitString.card] at hsp
    rw [hne, eq_sub_iff_add_eq, add_comm, ← add_div, div_eq_one_iff_eq (by positivity)]
    exact_mod_cast hsp
  rcases lt_abs.1 hbreak with hpos | hneg
  · exact ⟨false, by
      simpa only [Bool.false_eq_true, ↓reduceIte, Generator.toReal_realExperiment_pure,
        Generator.toReal_idealExperiment_pure, nnratCast_dens, BitString.card, Nat.cast_pow,
        Nat.cast_ofNat] using hpos.le⟩
  · refine ⟨true, ?_⟩
    simp only [↓reduceIte, Generator.toReal_realExperiment_pure,
      Generator.toReal_idealExperiment_pure, nnratCast_dens, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat, hcomp (fun z => test (generator D g z)), hcomp test]
    linarith

end Cslib.Complexity.DepthPreservingBFNW.Internal
