/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.CountingTreeBound
import CslibFrontier.Computability.Complexity.FineGrained.CountingSparsifyContext
import CslibFrontier.Computability.Complexity.FineGrained.SearchStep
import CslibFrontier.Computability.PolyTime.CNF.DeclaredInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform resources for counting sparsification

Resource composition for the existing captured-context search. The threshold and leaf machines
are fixed before the runtime context and formula. The original occurring-support accumulator is
retained; the declared-variable wrapper applies its final correction exactly once.

The polynomial numerical-depth premise is explicit. A short binary parameter encoding alone does
not establish that premise. This module does not construct the leaf counter or establish the final
subexponential counting endpoint of [OpenAI2026ETH], Section 6.4 (pp. 43–44).

## Main results

* `Cslib.Complexity.CountingSparsify.computableInPolyTime_roundsWith`: the binary loop clock
  with a runtime binary divisor, without materializing the number of rounds in unary.
* `Cslib.Complexity.CountingSparsify.exists_computableInO_normalizeDeclaredLeaf`: independent
  time and workspace for exact leaf normalization, charging the intermediate declared count.
* `Cslib.Complexity.CountingSparsify.length_encNat_searchDeclaredWith_le`: the final output
  occupies at most the externally declared count plus one bits.
* `Cslib.Complexity.CountingSparsify.exists_computableInO_searchDeclaredWith`: one plain search
  certificate on the full context, unary declared size and formula, with independent resources.
* `Cslib.Complexity.CountingSparsify.exists_declaredCounterOfSchedule`: the same search for a
  caller-supplied threshold schedule and real exponent, with the round and leaf allowances
  absorbed into that exponent.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Section 6.4 and Appendix A.
-/

public section

namespace Cslib.Complexity.CountingSparsify

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification Turing.MultiTapeTM
open Cslib.Logic.PL.CNF (validDeclaredInput validDeclaredInput_eq_true_iff normalizeDeclaredLeaf
  computableInPolyTime_validDeclaredInput)
open Sparsify (rounds)

variable {P : Type} {encP : P ↪ List Bool}

private theorem computableInPolyTime_init_uniform (k : ℕ) :
    ComputableInPolyTime (fun x : P × CNF ℕ => (x.1, init k x.2))
      (encProd encP encCNF) (encProd encP encState) := by
  have := computableInPolyTime_countingNormalize encNat
  unfold init root encCNF
  fun_prop

private theorem div_min_succ (m b : ℕ) : m / min (m + 1) b = m / b := by
  by_cases h : b ≤ m + 1
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega), Nat.div_eq_of_lt (by omega),
      Nat.div_eq_of_lt (by omega)]

/-- Compute the existing search clock with a runtime binary divisor. Saturating the divisor at
the unary support size plus one preserves the quotient, so no unary exponential is produced. -/
theorem computableInPolyTime_roundsWith {BOf : P → ℕ}
    (hB : ComputableInPolyTime BOf encP encNat) :
    ComputableInPolyTime (fun x : P × CNF ℕ => rounds (BOf x.1) x.2)
      (encProd encP encCNF) encNat := by
  have heq : (fun x : P × CNF ℕ => rounds (BOf x.1) x.2) =
      fun x => 2 ^ (x.2.distinctVars.length / min (x.2.distinctVars.length + 1) (BOf x.1) + 2) :=
    funext fun x => by simp only [rounds, div_min_succ]
  rw [heq]
  polytime

private theorem length_context_iterate_le {MOf : P → ℕ} {K k B D : ℕ} {p : P}
    (hK : 1 ≤ K) (hM2 : 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : CountingTreeBound (MOf p) K B D ((by decide : 1 ≤ 2).trans hM2) hK) (g : P × CNF ℕ → ℕ)
    (φ : CNF ℕ) (i : ℕ) :
    (encProd encP encState
      ((stepWith (fun q => countingThreshold (MOf q)) K g)^[i] (p, init k φ))).length ≤
      2 * (encP p).length + 1 + stateBound K D φ := by
  rw [iterate_stepWith_countingThreshold, length_encProd]
  exact Nat.add_le_add_left
    (iterate_step_prefix_bounds ((by decide : 1 ≤ 2).trans hM2) hK hM2 hkK hTB
      (fun ψ => g (p, ψ)) φ i).2.1 _

private theorem polyTime_inO {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ∃ d, ComputableInOWithOutput f encA encB
      (fun x => ((encA x).length + 1) ^ d) (fun x => ((encA x).length + 1) ^ d) := by
  obtain ⟨d, _, h⟩ := hf.exists_degree
  exact ⟨d, h.inO⟩

private theorem computableInPolyTime_finish {NOf : P → ℕ}
    (hN : ComputableInPolyTime NOf encP encUnary) :
    ComputableInPolyTime (fun x : P × State => x.2.acc <<< (NOf x.1 - x.2.numVars))
      (encProd encP encState) encNat := by
  simpa only [Nat.shiftLeft_eq] using
    (by polytime : ComputableInPolyTime
      (fun x : P × State => x.2.acc * 2 ^ (NOf x.1 - x.2.numVars))
      (encProd encP encState) encNat)

/-- Normalize one total declared-count leaf implementation. The intermediate declared count is
charged explicitly in both resource bounds; semantic correctness still requires the support and
counting promises of `Cslib.Logic.PL.CNF.normalizeDeclaredLeaf_eq_modelCount`. -/
theorem exists_computableInO_normalizeDeclaredLeaf {NOf : P → ℕ}
    (hN : ComputableInPolyTime NOf encP encUnary)
    {h : P × CNF ℕ → ℕ} {t s : P × CNF ℕ → ℕ}
    (hh : ComputableInOWithOutput h (encProd encP encCNF) encNat t s) :
    ∃ d, ComputableInOWithOutput (normalizeDeclaredLeaf NOf h) (encProd encP encCNF) encNat
      (fun x => t x + ((encProd encP encCNF x).length + (encNat (h x)).length + 1) ^ d)
      (fun x => s x + ((encProd encP encCNF x).length + (encNat (h x)).length + 1) ^ d) := by
  have hpost : ComputableInPolyTime
      (fun x : (P × CNF ℕ) × ℕ => x.2 >>> (NOf x.1.1 - x.1.2.distinctVars.length))
      (encProd (encProd encP encCNF) encNat) encNat := by
    polytime
  obtain ⟨d, hd⟩ := polyTime_inO hpost
  have hc := hd.comp ((ComputableInOWithOutput.of_eq (f := id) (encIn := encProd encP encCNF)
    fun _ => rfl).prod hh)
  have hbound (v : P × CNF ℕ → ℕ) (x : P × CNF ℕ) :
      (encProd encP encCNF x).length + v x +
        ((encProd (encProd encP encCNF) encNat (x, h x)).length + 1) ^ d ≤
      (2 ^ d + 1) *
        (v x + ((encProd encP encCNF x).length + (encNat (h x)).length + 1) ^ (d + 1)) := by
    let W := (encProd encP encCNF x).length + (encNat (h x)).length + 1
    have hL : (encProd encP encCNF x).length ≤ W ^ (d + 1) :=
      (by dsimp [W]; omega : (encProd encP encCNF x).length ≤ W).trans
        (Nat.le_self_pow (by omega) W)
    have hp : ((encProd (encProd encP encCNF) encNat (x, h x)).length + 1) ^ d ≤
        2 ^ d * W ^ (d + 1) := calc
      _ ≤ (2 * W) ^ d := Nat.pow_le_pow_left (by rw [length_encProd]; dsimp [W]; omega) d
      _ = 2 ^ d * W ^ d := mul_pow _ _ _
      _ ≤ 2 ^ d * W ^ (d + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by dsimp [W]; omega) (by omega))
    dsimp only [W] at hL hp
    nlinarith [Nat.zero_le (2 ^ d * v x)]
  exact ⟨d + 1, (hc.mono (2 ^ d + 1)
    (fun x => (hbound t x).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    (fun x => (hbound s x).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))).of_enc_eq fun _ => rfl⟩

private theorem declared_resources_of_step
    {NOf MOf BOf D : P → ℕ} {K k d : ℕ}
    (hN : ComputableInPolyTime NOf encP encUnary)
    (hB : ComputableInPolyTime BOf encP encNat)
    (hK : 1 ≤ K) (hM2 : ∀ p, 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : ∀ p, CountingTreeBound (MOf p) K (BOf p) (D p) ((by decide : 1 ≤ 2).trans (hM2 p)) hK)
    (hD : PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length) (fun x => D x.1))
    {g t s : P × CNF ℕ → ℕ} {R Q : P × CNF ℕ → ℕ}
    (hstep : ComputableInOWithOutput (stepWith (fun p => countingThreshold (MOf p)) K g)
      (encProd encP encState) (encProd encP encState)
      (searchStepCost (encProd encP encState) encNat (fun x => x.2.stack.isEmpty)
        (fun x => isSparse (countingThreshold (MOf x.1)) K (x.2.stack.headD []))
        (fun x => (x.1, x.2.stack.headD [])) g d t)
      (searchStepCost (encProd encP encState) encNat (fun x => x.2.stack.isEmpty)
        (fun x => isSparse (countingThreshold (MOf x.1)) K (x.2.stack.headD []))
        (fun x => (x.1, x.2.stack.headD [])) g d s))
    (hg : ∀ x : P × CNF ℕ, validDeclaredInput k (NOf x.1) x.2 = true →
      ∀ i ≤ rounds (BOf x.1) x.2,
      let st := (step (MOf x.1) K (fun ψ => g (x.1, ψ)))^[i] (init k x.2)
      st.stack.isEmpty = false ∧
        isSparse (countingThreshold (MOf x.1)) K (st.stack.headD []) = true →
      g (x.1, st.stack.headD []) ≤ 2 ^ (st.stack.headD []).numVars)
    (ht : ∀ x : P × CNF ℕ, validDeclaredInput k (NOf x.1) x.2 = true →
      ∀ i ≤ rounds (BOf x.1) x.2,
      let st := (step (MOf x.1) K (fun ψ => g (x.1, ψ)))^[i] (init k x.2)
      st.stack.isEmpty = false ∧
        isSparse (countingThreshold (MOf x.1)) K (st.stack.headD []) = true →
      t (x.1, st.stack.headD []) ≤ R x)
    (hs : ∀ x : P × CNF ℕ, validDeclaredInput k (NOf x.1) x.2 = true →
      ∀ i ≤ rounds (BOf x.1) x.2,
      let st := (step (MOf x.1) K (fun ψ => g (x.1, ψ)))^[i] (init k x.2)
      st.stack.isEmpty = false ∧
        isSparse (countingThreshold (MOf x.1)) K (st.stack.headD []) = true →
      s (x.1, st.stack.headD []) ≤ Q x) :
    ∃ c e, ComputableInOWithOutput
      (fun x : P × CNF ℕ => searchDeclaredWith NOf MOf BOf K k g x.1 x.2)
      (encProd encP encCNF) encNat
      (fun x => c * ((encProd encP encCNF x).length + 1) ^ e +
        if validDeclaredInput k (NOf x.1) x.2 then
          (rounds (BOf x.1) x.2 + 1) * (c * ((encProd encP encCNF x).length + 1) ^ e + R x)
        else 0)
      (fun x => c * ((encProd encP encCNF x).length + 1) ^ e + Q x) := by
  let L (x : P × CNF ℕ) := (encProd encP encCNF x).length
  let q (x : P × CNF ℕ) := rounds (BOf x.1) x.2
  let B (x : P × CNF ℕ) := 2 * (encP x.1).length + 1 + stateBound K (D x.1) x.2
  let run (x : P × CNF ℕ) (i : ℕ) :=
    (stepWith (fun p => countingThreshold (MOf p)) K g)^[i] (x.1, init k x.2)
  let A (x : P × CNF ℕ) := 2 * (2 * B x + 1) ^ d
  let clock (x : P × CNF ℕ) := (encNat (q x)).length
  have hstate (x : P × CNF ℕ) (i : ℕ) : (encProd encP encState (run x i)).length ≤ B x :=
    length_context_iterate_le hK (hM2 x.1) hkK (hTB x.1) g x.2 i
  obtain ⟨dn, di, Tloop, Sloop, hloop, hTloop, hSloop⟩ := exists_computableInO_searchIterate
    (Valid := fun x : P × CNF ℕ => validDeclaredInput k (NOf x.1) x.2 = true)
    (B := B) (R := R) (Q := Q)
    (computableInPolyTime_roundsWith hB) (computableInPolyTime_init_uniform (encP := encP) k)
    hstep (fun x _ i _ => hstate x i)
    (fun x hx i hi hc => by
      have hprefix := iterate_step_prefix_bounds ((by decide : 1 ≤ 2).trans (hM2 x.1)) hK
        (hM2 x.1) hkK (hTB x.1) (fun ψ => g (x.1, ψ)) x.2 i
      rw [iterate_stepWith_countingThreshold] at hc ⊢
      have hglen := length_encNat_le_of_le_two_pow ((hg x hx i hi hc).trans
        (Nat.pow_le_pow_right (by decide) (hprefix.2.2.2 hc).2.2.1))
      have := hprefix.2.2.1
      dsimp only [B]
      omega)
    (fun x hx i hi hc => by rw [iterate_stepWith_countingThreshold] at hc ⊢; exact ht x hx i hi hc)
    (fun x hx i hi hc => by rw [iterate_stepWith_countingThreshold] at hc ⊢; exact hs x hx i hi hc)
  let I (x : P × CNF ℕ) := (L x + 1) ^ dn + (L x + 1) ^ di
  obtain ⟨df, hf⟩ := polyTime_inO (computableInPolyTime_finish hN)
  let F (x : P × CNF ℕ) := (B x + 1) ^ df
  have hscaled := (hf.comp hloop).mono_le
    (fun x => Nat.add_le_add_left
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hstate x (q x)) 1) df) _)
    (fun x => Nat.add_le_add_left
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hstate x (q x)) 1) df) _)
  obtain ⟨dc, hc⟩ := polyTime_inO (computableInPolyTime_validDeclaredInput k hN)
  have hwhole := hc.ite hscaled (ComputableInOWithOutput.const (encIn := encProd encP encCNF) 0)
  let W (x : P × CNF ℕ) := (L x + 1) ^ dc + I x + A x + B x +
    (clock x + 1) ^ 2 + clock x + F x + L x + 1
  have hW : PolyBounded L W := by
    have hnum (x : P × CNF ℕ) : x.2.numVars ≤ (encCNF x.2).length :=
      x.2.numVars_le_length_vars.trans (SAT.length_vars_le x.2)
    have hnode := nodeBound_polyBounded K (φ := Prod.snd) (by growth_poly) hD
    have hclk := (computableInPolyTime_roundsWith hB).polyBounded_length
    dsimp only [W, I, A, B, F, clock, stateBound]
    growth_poly [hnode, hnum, hclk]
  obtain ⟨c, e, hce⟩ := hW.exists_le
  refine ⟨c, e, (hwhole.mono_le
    (T' := fun x => c * (L x + 1) ^ e +
      if validDeclaredInput k (NOf x.1) x.2 then (q x + 1) * (c * (L x + 1) ^ e + R x) else 0)
    (fun x => ?_) (fun x => ?_)).of_enc_eq fun x => ?_⟩
  · have hWx := hce x
    split_ifs with hx
    · have hTl := hTloop x hx
      have hin : A x + B x + (clock x + 1) ^ 2 ≤ W x := by dsimp [W]; omega
      have hmul : (q x + 1) * (A x + B x + (clock x + 1) ^ 2 + R x) ≤
          (q x + 1) * (c * (L x + 1) ^ e + R x) := by gcongr; omega
      dsimp only [W, I, A, F, L, q, clock] at hTl hWx hmul ⊢
      omega
    · dsimp only [W, L] at hWx ⊢; omega
  · have hWx := hce x
    split_ifs with hx
    · have hSl := hSloop x hx
      dsimp only [W, I, A, F, L, q, clock] at hSl hWx ⊢
      omega
    · dsimp only [W, L] at hWx ⊢; omega
  · have hret : (run x (q x)).2.numVars = x.2.distinctVars.length := by
      dsimp only [run]
      rw [iterate_stepWith_countingThreshold]
      exact (iterate_step_prefix_bounds ((by decide : 1 ≤ 2).trans (hM2 x.1)) hK (hM2 x.1) hkK
        (hTB x.1) (fun ψ => g (x.1, ψ)) x.2 (q x)).1
    simp only [searchDeclaredWith, Function.comp_apply]
    split_ifs
    · change encNat (searchWith MOf BOf K k g x.1 x.2 <<< (NOf x.1 - x.2.distinctVars.length)) =
        encNat ((run x (q x)).2.acc <<< (NOf (run x (q x)).1 - (run x (q x)).2.numVars))
      rw [hret, iterate_stepWith_fst]
      rfl
    · rfl

/-- The declared wrapper's binary output fits in `NOf p + 1` bits, even when the supplied leaf
routine is only a diagnostic. The old accumulator cap and the support guard suffice. -/
theorem length_encNat_searchDeclaredWith_le {NOf MOf BOf : P → ℕ} {K k D : ℕ} {p : P}
    (hK : 1 ≤ K) (hM2 : 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : CountingTreeBound (MOf p) K (BOf p) D ((by decide : 1 ≤ 2).trans hM2) hK)
    (g : P × CNF ℕ → ℕ) (φ : CNF ℕ) :
    (encNat (searchDeclaredWith NOf MOf BOf K k g p φ)).length ≤ NOf p + 1 := by
  rw [searchDeclaredWith_eq_ite_mul]
  split_ifs with hvalid
  · have hn : φ.numVars ≤ NOf p := by
      simpa only [CNF.numVars, Finset.card_range] using
        Finset.card_le_card (validDeclaredInput_eq_true_iff.mp hvalid).2
    obtain ⟨W, _, heq⟩ :=
      (iterate_step ((by decide : 1 ≤ 2).trans hM2) hK hM2 hkK hTB (fun ψ => g (p, ψ)) φ).1
    have hcount : search (MOf p) K k (BOf p) (fun ψ => g (p, ψ)) φ ≤ 2 ^ φ.numVars := by
      unfold search
      rw [heq]
      simpa only [CNF.length_distinctVars] using Nat.min_le_left (2 ^ φ.distinctVars.length) _
    apply length_encNat_le_of_le_two_pow
    calc _ ≤ 2 ^ (NOf p - φ.numVars) * 2 ^ φ.numVars := by gcongr
      _ = 2 ^ NOf p := by rw [← pow_add, Nat.sub_add_cancel hn]
  · change 0 ≤ NOf p + 1
    omega

private theorem declared_resources_input {C : Type} {encC : C ↪ List Bool}
    {MOf BOf : C × ℕ → ℕ} {K k c e : ℕ}
    {g R Q : (C × ℕ) × CNF ℕ → ℕ}
    (hcore : ComputableInOWithOutput
      (fun x : (C × ℕ) × CNF ℕ => searchDeclaredWith Prod.snd MOf BOf K k g x.1 x.2)
      (encProd (encProd encC encUnary) encCNF) encNat
      (fun x => c * ((encProd (encProd encC encUnary) encCNF x).length + 1) ^ e +
        if validDeclaredInput k (Prod.snd x.1) x.2 then
          (rounds (BOf x.1) x.2 + 1) *
            (c * ((encProd (encProd encC encUnary) encCNF x).length + 1) ^ e + R x)
        else 0)
      (fun x => c * ((encProd (encProd encC encUnary) encCNF x).length + 1) ^ e + Q x)) :
    ∃ a d, ComputableInOWithOutput
      (fun x : C × ℕ × CNF ℕ =>
        searchDeclaredWith Prod.snd MOf BOf K k g (x.1, x.2.1) x.2.2)
      (encProd encC (encProd encUnary encCNF)) encNat
      (fun x =>
        let (context, declared, formula) := x
        a * ((encProd encC (encProd encUnary encCNF) x).length + 1) ^ d +
          if validDeclaredInput k declared formula then
            (rounds (BOf (context, declared)) formula + 1) *
              (a * ((encProd encC (encProd encUnary encCNF) x).length + 1) ^ d +
                R ((context, declared), formula))
          else 0)
      (fun x => a * ((encProd encC (encProd encUnary encCNF) x).length + 1) ^ d +
        Q ((x.1, x.2.1), x.2.2)) := by
  let rearrange (x : C × ℕ × CNF ℕ) := ((x.1, x.2.1), x.2.2)
  let L (x : C × ℕ × CNF ℕ) := (encProd encC (encProd encUnary encCNF) x).length
  let L' (x : C × ℕ × CNF ℕ) := (encProd (encProd encC encUnary) encCNF (rearrange x)).length
  have hp : ComputableInPolyTime rearrange (encProd encC (encProd encUnary encCNF))
      (encProd (encProd encC encUnary) encCNF) := by unfold rearrange; fun_prop
  obtain ⟨da, ha⟩ := polyTime_inO hp
  have hlen (x : C × ℕ × CNF ℕ) : L' x + 1 ≤ 2 * (L x + 1) := by
    dsimp only [L, L', rearrange]
    enc_len
  have hpoly (x : C × ℕ × CNF ℕ) :
      (L x + 1) ^ da + c * (L' x + 1) ^ e ≤ (1 + c * 2 ^ e) * (L x + 1) ^ (da + e) := by
    have h1 : 1 ≤ L x + 1 := Nat.le_add_left 1 _
    have ha' : (L x + 1) ^ da ≤ (L x + 1) ^ (da + e) :=
      Nat.pow_le_pow_right h1 (Nat.le_add_right ..)
    have hL' : (L' x + 1) ^ e ≤ 2 ^ e * (L x + 1) ^ (da + e) := calc
      _ ≤ (2 * (L x + 1)) ^ e := Nat.pow_le_pow_left (hlen x) e
      _ = 2 ^ e * (L x + 1) ^ e := mul_pow _ _ _
      _ ≤ 2 ^ e * (L x + 1) ^ (da + e) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (Nat.le_add_left e da))
    nlinarith
  refine ⟨1 + c * 2 ^ e, da + e, ((hcore.comp ha).mono_le (fun x => ?_) (fun x => ?_)).of_enc_eq
    fun _ => rfl⟩
  · obtain ⟨context, declared, formula⟩ := x
    let x : C × ℕ × CNF ℕ := (context, declared, formula)
    let W := (1 + c * 2 ^ e) * (L x + 1) ^ (da + e)
    let q := rounds (BOf (context, declared)) formula
    let valid := validDeclaredInput k declared formula
    change (L x + 1) ^ da + (c * (L' x + 1) ^ e +
      (if valid then (q + 1) * (c * (L' x + 1) ^ e + R (rearrange x)) else 0)) ≤
      W + (if valid then (q + 1) * (W + R (rearrange x)) else 0)
    rw [← Nat.add_assoc]
    refine Nat.add_le_add (hpoly x) ?_
    split_ifs
    · have hinside : c * (L' x + 1) ^ e ≤ W := (Nat.le_add_left _ _).trans (hpoly x)
      gcongr
    · exact le_rfl
  · have hsum := Nat.add_le_add_right (hpoly x) (Q (rearrange x))
    dsimp only [Function.comp_apply, rearrange, L, L'] at hsum ⊢
    omega

/-- Independent resources for the existing declared-variable search on one full runtime input.
The threshold-comparison and leaf certificates precede every input `(context, N, formula)`;
`N` is encoded in unary. The numerical depth envelope is polynomial in that complete encoded
input, and the leaf promises concern every active prefix `i ≤ rounds`, including the terminal
prefix. The original occurring-support state and cap are unchanged.

The time bound charges a polynomial in the encoded input and, on valid inputs, the round
count times a per-step allowance. The workspace bound contains the independent leaf-workspace
allowance and a polynomial for initialization, retained context, all prefix states, binary clock,
leaf output and final declared-variable scaling. It has no factor of the number of rounds or
the leaf time, and is polynomial if the leaf-workspace allowance is polynomial. Any prior
preparation of a larger context must be composed separately and charged against its own
original external input. -/
theorem exists_computableInO_searchDeclaredWith {C : Type} {encC : C ↪ List Bool}
    {MOf BOf D : C × ℕ → ℕ} {K k : ℕ}
    (hB : ComputableInPolyTime BOf (encProd encC encUnary) encNat)
    (hθ : ComputableInPolyTime
      (fun (p, j, count) => decide (countingThreshold (MOf p) j ≤ count))
      (encProd (encProd encC encUnary) (encProd encUnary encUnary)) encBool)
    (hM : ∀ p, 1 ≤ MOf p) (hK : 1 ≤ K) (hM2 : ∀ p, 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : ∀ p, CountingTreeBound (MOf p) K (BOf p) (D p) (hM p) hK)
    (hD : PolyBounded
      (fun x : C × ℕ × CNF ℕ => (encProd encC (encProd encUnary encCNF) x).length)
      (fun (context, declared, _) => D (context, declared)))
    {g t s : (C × ℕ) × CNF ℕ → ℕ} {R Q : C × ℕ × CNF ℕ → ℕ}
    (hcounter : ComputableInOWithOutput g (encProd (encProd encC encUnary) encCNF) encNat t s)
    (hg : ∀ x : C × ℕ × CNF ℕ,
      let (context, declared, formula) := x
      validDeclaredInput k declared formula = true →
      ∀ i ≤ rounds (BOf (context, declared)) formula,
      let p := (context, declared)
      let st := (step (MOf p) K (fun ψ => g (p, ψ)))^[i] (init k formula)
      st.stack.isEmpty = false ∧
        isSparse (countingThreshold (MOf p)) K (st.stack.headD []) = true →
      g (p, st.stack.headD []) ≤ 2 ^ (st.stack.headD []).numVars)
    (ht : ∀ x : C × ℕ × CNF ℕ,
      let (context, declared, formula) := x
      validDeclaredInput k declared formula = true →
      ∀ i ≤ rounds (BOf (context, declared)) formula,
      let p := (context, declared)
      let st := (step (MOf p) K (fun ψ => g (p, ψ)))^[i] (init k formula)
      st.stack.isEmpty = false ∧
        isSparse (countingThreshold (MOf p)) K (st.stack.headD []) = true →
      t (p, st.stack.headD []) ≤ R x)
    (hs : ∀ x : C × ℕ × CNF ℕ,
      let (context, declared, formula) := x
      validDeclaredInput k declared formula = true →
      ∀ i ≤ rounds (BOf (context, declared)) formula,
      let p := (context, declared)
      let st := (step (MOf p) K (fun ψ => g (p, ψ)))^[i] (init k formula)
      st.stack.isEmpty = false ∧
        isSparse (countingThreshold (MOf p)) K (st.stack.headD []) = true →
      s (p, st.stack.headD []) ≤ Q x) :
    ∃ c e, ComputableInOWithOutput
      (fun (context, declared, formula) =>
        searchDeclaredWith Prod.snd MOf BOf K k g (context, declared) formula)
      (encProd encC (encProd encUnary encCNF)) encNat
      (fun x =>
        let (context, declared, formula) := x
        c * ((encProd encC (encProd encUnary encCNF) x).length + 1) ^ e +
          if validDeclaredInput k declared formula then
            (rounds (BOf (context, declared)) formula + 1) *
              (c * ((encProd encC (encProd encUnary encCNF) x).length + 1) ^ e + R x)
          else 0)
      (fun x => c * ((encProd encC (encProd encUnary encCNF) x).length + 1) ^ e + Q x) ∧
      (PolyBounded (fun x => (encProd encC (encProd encUnary encCNF) x).length) Q →
        PolyBounded (fun x => (encProd encC (encProd encUnary encCNF) x).length)
          (fun x => c * ((encProd encC (encProd encUnary encCNF) x).length + 1) ^ e + Q x)) := by
  let toFull (x : (C × ℕ) × CNF ℕ) := (x.1.1, x.1.2, x.2)
  have hfull : ComputableInPolyTime toFull (encProd (encProd encC encUnary) encCNF)
      (encProd encC (encProd encUnary encCNF)) := by unfold toFull; fun_prop
  have hD' := hD.comp hfull.polyBounded_length
  obtain ⟨d, hstep⟩ := exists_computableInO_stepWith
    (θ := fun p => countingThreshold (MOf p)) hθ K hcounter
  obtain ⟨c, e, hcore⟩ := declared_resources_of_step
    (show ComputableInPolyTime (Prod.snd : C × ℕ → ℕ) (encProd encC encUnary) encUnary by
      fun_prop)
    hB hK hM2 hkK hTB hD' hstep
    (fun x hx i hi => hg (toFull x) hx i hi)
    (fun x hx i hi => ht (toFull x) hx i hi)
    (fun x hx i hi => hs (toFull x) hx i hi)
  obtain ⟨a, d, hcert⟩ := declared_resources_input hcore
  exact ⟨a, d, hcert, fun hQ => by growth_poly⟩

/-! ## Schedule-parametric declared search -/

/-! The `Unit` tag is an adapter for `exists_computableInO_searchDeclaredWith`.
Public statements quantify over the declared size `ℕ`. The adapter is the pattern
`((), n)` inside this module. -/

/-- Unary declared size, then the formula. -/
private abbrev encDeclared := encProd encUnary encCNF

/-- The unit tag, then `encDeclared`. -/
private abbrev encTagged := encProd encUnit encDeclared

/-- The unit tag and declared size, then the formula. -/
private abbrev encLeafTag := encProd (encProd encUnit encUnary) encCNF

/-- Encoding-length allowance for one prefix. Private: its arguments are the unit adapter. -/
private def scheduleLeafSize (K : ℕ) (D : (Unit × ℕ) → ℕ)
    (x : Unit × ℕ × CNF ℕ) : ℕ :=
  2 * x.2.1 + 3 + nodeBound K (D (x.1, x.2.1)) x.2.2

private theorem polyBounded_scheduleLeafSize {K : ℕ} {D : (Unit × ℕ) → ℕ}
    (hD : PolyBounded (fun x : (Unit × ℕ × CNF ℕ) => (encTagged x).length)
      (fun x => D (x.1, x.2.1))) :
    PolyBounded (fun x : (Unit × ℕ × CNF ℕ) => (encTagged x).length) (scheduleLeafSize K D) := by
  have hnode := nodeBound_polyBounded K (φ := fun x : (Unit × ℕ × CNF ℕ) => x.2.2)
    (by growth_poly) hD
  unfold scheduleLeafSize
  growth_poly

private theorem computableInPolyTime_schedulePrepare :
    ComputableInPolyTime (fun x : (ℕ × CNF ℕ) => ((), x)) encDeclared encTagged := by
  polytime

/-- A valid declared formula's occurring variables lie in the declared range. -/
theorem schedule_numVars_le {k : ℕ} {x : (ℕ × CNF ℕ)}
    (hx : validDeclaredInput k x.1 x.2 = true) : x.2.numVars ≤ x.1 := by
  have hsub := (validDeclaredInput_eq_true_iff.mp hx).2
  simpa only [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub

/-- Every active prefix, including the terminal one, meets the schedule's clause cap, and its
leaf encoding is at most `scheduleLeafSize`. -/
private theorem schedule_prefix_bounds {k K : ℕ} {MOf BOf : (Unit × ℕ) → ℕ}
    {D : (Unit × ℕ) → ℕ} {g : (Unit × ℕ) × CNF ℕ → ℕ}
    (hK : 1 ≤ K) (hM2 : ∀ p, 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : ∀ p, CountingTreeBound (MOf p) K (BOf p) (D p) ((by decide : 1 ≤ 2).trans (hM2 p)) hK)
    (x : (Unit × ℕ × CNF ℕ)) (hx : validDeclaredInput k x.2.1 x.2.2 = true) (i : ℕ)
    (hactive : let p := (x.1, x.2.1)
      let st := (step (MOf p) K (fun ψ => g (p, ψ)))^[i] (init k x.2.2)
      st.stack.isEmpty = false ∧
        isSparse (countingThreshold (MOf p)) K (st.stack.headD []) = true) :
    let p := (x.1, x.2.1)
    let ψ := ((step (MOf p) K (fun ψ => g (p, ψ)))^[i] (init k x.2.2)).stack.headD []
    ψ.length ≤ occBound K (MOf p) * x.2.1 + 1 ∧
      (encLeafTag (p, ψ)).length ≤ scheduleLeafSize K D x := by
  have hb := (iterate_step_prefix_bounds ((by decide : 1 ≤ 2).trans (hM2 (x.1, x.2.1))) hK
    (hM2 (x.1, x.2.1)) hkK (hTB (x.1, x.2.1)) (fun ψ => g ((x.1, x.2.1), ψ)) x.2.2 i).2.2.2 hactive
  have hn := schedule_numVars_le (x := (x.2.1, x.2.2)) hx
  refine ⟨hb.2.2.2.1.trans (by gcongr), ?_⟩
  have := hb.2.2.2.2
  enc_len [encLeafTag, encUnit_apply, scheduleLeafSize]

/-- Absorb a polynomial prepare cost, a polynomial per-round cost and a leaf envelope
`2 ^ (Aₜ · scale n)` into `2 ^ ((Aₜ + Aq) · scale n)`, using a caller-supplied round bound
`Cq · 2 ^ ((Aq : ℝ) · scale n)`. -/
private theorem declaredScheduleTimeEnvelope (k : ℕ) (scale : ℕ → ℝ)
    (BOf : (Unit × ℕ) → ℕ) (K : ℕ) (D : (Unit × ℕ) → ℕ) (hscale : ∀ n, 0 ≤ scale n)
    (hD : PolyBounded (fun x : (Unit × ℕ × CNF ℕ) =>
        (encProd encUnit (encProd encUnary encCNF) x).length)
      (fun (u, n, _) => D (u, n)))
    (d c e Cₜ dₜ Aₜ Aq Cq : ℕ)
    (hrounds : ∀ x : (ℕ × CNF ℕ), validDeclaredInput k x.1 x.2 = true →
      ((rounds (BOf ((), x.1)) x.2 + 1 : ℕ) : ℝ) ≤
        (Cq : ℝ) * (2 : ℝ) ^ ((Aq : ℝ) * scale x.1)) :
    let U : ℕ × CNF ℕ → ℕ := fun (n, φ) =>
      Cₜ * (2 * n + 3 + nodeBound K (D ((), n)) φ + 1) ^ dₜ
    let R : ℕ × CNF ℕ → ℕ := fun (n, φ) =>
      ⌈((U (n, φ) : ℕ) : ℝ) * (2 : ℝ) ^ ((Aₜ : ℝ) * scale n)⌉₊
    let W : ℕ × CNF ℕ → ℕ := fun x =>
      c * ((encProd encUnit (encProd encUnary encCNF) ((), x)).length + 1) ^ e
    ∃ C E : ℕ, ∀ x : (ℕ × CNF ℕ),
      ((((encProd encUnary encCNF x).length + 1) ^ d + (W x +
        if validDeclaredInput k x.1 x.2 then
          (rounds (BOf ((), x.1)) x.2 + 1) * (W x + R x) else 0) : ℕ) : ℝ) ≤
        (C : ℝ) * ((2 : ℝ) ^ (((Aₜ + Aq : ℕ) : ℝ) * scale x.1) *
          (((encProd encUnary encCNF x).length : ℝ) + 1) ^ E) + C := by
  extract_lets U R W
  let size (x : (ℕ × CNF ℕ)) := (encProd encUnary encCNF x).length
  let P (x : (ℕ × CNF ℕ)) := (size x + 1) ^ d + W x + U x + 1
  have hP : PolyBounded size P := by
    have hleaf := polyBounded_scheduleLeafSize (K := K) hD
    have hU : ∀ x : ℕ × CNF ℕ, U x = Cₜ * (scheduleLeafSize K D ((), x) + 1) ^ dₜ := fun _ => rfl
    simp only [hU, P, W]
    unfold size
    growth_poly [computableInPolyTime_schedulePrepare]
  obtain ⟨Cₚ, E, hP⟩ := hP.exists_le
  refine ⟨(Cq + 1) * Cₚ, E, fun x => ?_⟩
  let X : ℝ := (2 : ℝ) ^ ((Aₜ : ℝ) * scale x.1)
  let Y : ℝ := (2 : ℝ) ^ ((Aq : ℝ) * scale x.1)
  let p : ℝ := Cₚ * ((size x : ℝ) + 1) ^ E
  have hX : 1 ≤ X := Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg Aₜ) (hscale _))
  have hY : 1 ≤ Y := Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg Aq) (hscale _))
  have hp : 0 ≤ p := mul_nonneg (Nat.cast_nonneg Cₚ) (by positivity)
  have hPXY : p ≤ p * (X * Y) := le_mul_of_one_le_right hp (one_le_mul_of_one_le_of_one_le hX hY)
  have hPr : (P x : ℝ) ≤ p := by
    dsimp only [p]
    exact_mod_cast hP x
  have hceil : (R x : ℝ) ≤ (U x : ℝ) * X + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (U x : ℝ) * X)).le
  have hjoin : X * Y = (2 : ℝ) ^ (((Aₜ + Aq : ℕ) : ℝ) * scale x.1) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have htarget : (Cq + 1 : ℝ) * p * (X * Y) ≤
      (((Cq + 1) * Cₚ : ℕ) : ℝ) *
        ((2 : ℝ) ^ (((Aₜ + Aq : ℕ) : ℝ) * scale x.1) * ((size x : ℝ) + 1) ^ E) +
        ((Cq + 1) * Cₚ : ℕ) := by
    rw [hjoin]
    dsimp only [p]
    cast_nlinarith
  have hpol : (((size x + 1) ^ d + W x : ℕ) : ℝ) ≤ p := by
    dsimp only [P] at hPr
    cast_linarith
  split_ifs with hx
  · have hround : ((rounds (BOf ((), x.1)) x.2 + 1 : ℕ) : ℝ) ≤ Cq * Y := by
      simpa only [Y] using hrounds x hx
    have hinside : ((W x + R x : ℕ) : ℝ) ≤ p * X := by
      have hWU : ((W x + U x + 1 : ℕ) : ℝ) ≤ p := by
        dsimp only [P] at hPr
        cast_linarith [show (0 : ℝ) ≤ ((size x : ℝ) + 1) ^ d by positivity]
      cast_nlinarith [hX, mul_le_mul_of_nonneg_right hWU (by positivity : 0 ≤ X)]
    have hprod := mul_le_mul hround hinside (by positivity) (by positivity)
    rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_mul]
    nlinarith
  · rw [Nat.add_zero]
    have hstep : p * (X * Y) ≤ (Cq + 1 : ℝ) * p * (X * Y) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) Cq]
    exact hpol.trans (hPXY.trans (hstep.trans htarget))

/-- `P + T ≤ (C' + 1) · L ^ d · Y` when `P ≤ L ^ d · Y` and `T ≤ C' · L ^ e · Y` for `e ≤ d`. -/
theorem poly_add_rpow_le {P T L Y C' : ℝ} {d e : ℕ}
    (hL : 1 ≤ L) (hY : 0 ≤ Y) (hC : 0 ≤ C') (hd : e ≤ d)
    (hP : P ≤ L ^ d * Y) (hT : T ≤ C' * L ^ e * Y) :
    P + T ≤ (C' + 1) * (L ^ d * Y) := by
  have : L ^ e ≤ L ^ d := pow_le_pow_right₀ hL hd
  calc P + T ≤ L ^ d * Y + C' * L ^ e * Y := add_le_add hP hT
    _ ≤ L ^ d * Y + C' * L ^ d * Y := by gcongr
    _ = (C' + 1) * (L ^ d * Y) := by ring

/-- The leaf counter's time, plus the polynomial cost of reading its tagged encoding, fits in the
schedule's ceiling once the tagged encoding and the declared encoding are at most `L`. -/
private theorem declaredLeafTime_le {L leaf inner dProj dₜ denv Cₜ Cenv Aₜ t : ℕ} {s : ℝ}
    (hdenvL : dProj ≤ denv) (hdenvT : dₜ ≤ denv) (hCenv : Cenv = Cₜ + 1) (hs : 0 ≤ s)
    (hleaf : leaf + 1 ≤ L) (hinner : inner + 1 ≤ L)
    (ht : (t : ℝ) ≤ (Cₜ : ℝ) * ((inner : ℝ) + 1) ^ dₜ * (2 : ℝ) ^ ((Aₜ : ℝ) * s)) :
    (leaf + 1) ^ dProj + t ≤
      ⌈((Cenv * L ^ denv : ℕ) : ℝ) * (2 : ℝ) ^ ((Aₜ : ℝ) * s)⌉₊ := by
  have hdegT : ((inner : ℝ) + 1) ^ dₜ ≤ (L : ℝ) ^ denv := by
    exact_mod_cast (Nat.pow_le_pow_left hinner _).trans (Nat.pow_le_pow_right (by omega) hdenvT)
  have hdegP : (((leaf + 1) ^ dProj : ℕ) : ℝ) ≤ (L : ℝ) ^ denv := by
    exact_mod_cast (Nat.pow_le_pow_left hleaf _).trans (Nat.pow_le_pow_right (by omega) hdenvL)
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ ((Aₜ : ℝ) * s) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hs)
  suffices hcast : (((leaf + 1) ^ dProj + t : ℕ) : ℝ) ≤
      ((Cenv * L ^ denv : ℕ) : ℝ) * (2 : ℝ) ^ ((Aₜ : ℝ) * s) from
    Nat.cast_le.mp (hcast.trans (Nat.le_ceil _))
  have hreal : (t : ℝ) ≤ (Cₜ : ℝ) * (L : ℝ) ^ denv * (2 : ℝ) ^ ((Aₜ : ℝ) * s) :=
    ht.trans (by gcongr)
  have hpolyR : (((leaf + 1) ^ dProj : ℕ) : ℝ) ≤ (L : ℝ) ^ denv * (2 : ℝ) ^ ((Aₜ : ℝ) * s) :=
    hdegP.trans (le_mul_of_one_le_right (by positivity) htwo)
  rw [Nat.cast_add, hCenv]
  push_cast at hpolyR ⊢
  linarith

/-- **Declared counter for a caller-supplied schedule and real exponent.**
`MOf`, `BOf` and `D` are functions of the declared size. On every sparse prefix whose clause
count is at most `occBound K (MOf n) * n + 1`, `g` returns the model count. Its time on those
prefixes is at most `Cₜ · (encoding + 1) ^ dₜ · 2 ^ (Aₜ · scale n)`, and the round count on a
valid input is at most `Cq · 2 ^ ((Aq : ℝ) · scale n)`. The resulting counter is the
declared-variable model count, its time is `2 ^ ((Aₜ + Aq) · scale n)` up to a polynomial in the
encoded input, and its workspace is polynomial in that encoding. The unit tag of the
captured-context search is built inside the proof. -/
theorem exists_declaredCounterOfSchedule (k : ℕ) (BOf MOf D : ℕ → ℕ) (K : ℕ) (scale : ℕ → ℝ)
    (hB : ComputableInPolyTime BOf encUnary encNat)
    (hθ : ComputableInPolyTime
      (fun (n, j, count) => decide (countingThreshold (MOf n) j ≤ count))
      (encProd encUnary (encProd encUnary encUnary)) encBool)
    (hK : 1 ≤ K) (hM2 : ∀ n, 2 ≤ MOf n) (hkK : k ≤ K)
    (hTB : ∀ n, CountingTreeBound (MOf n) K (BOf n) (D n)
      ((by decide : 1 ≤ 2).trans (hM2 n)) hK)
    (hD : PolyBounded (fun x : (ℕ × CNF ℕ) =>
      ((encProd encUnary encCNF) x).length) (fun x => D x.1))
    (hscale : ∀ n, 0 ≤ scale n)
    {g t s : (ℕ × CNF ℕ) → ℕ}
    (hcounter : ComputableInOWithOutput g (encProd encUnary encCNF) encNat t s)
    (hcorrect : ∀ n ψ, (∀ cl ∈ ψ, cl.length ≤ k) →
      ψ.vars.toFinset ⊆ Finset.range n →
      ψ.length ≤ occBound K (MOf n) * n + 1 → g (n, ψ) = ψ.modelCount)
    (hcap : ∀ x : (ℕ × CNF ℕ), g x ≤ 2 ^ x.2.numVars)
    (hspace : PolyBounded (fun x : (ℕ × CNF ℕ) => ((encProd encUnary encCNF) x).length) s)
    (Cₜ dₜ Aₜ Aq Cq : ℕ)
    (htime : ∀ x : (ℕ × CNF ℕ), x.2.length ≤ occBound K (MOf x.1) * x.1 + 1 →
      (t x : ℝ) ≤ Cₜ * ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ dₜ *
        (2 : ℝ) ^ ((Aₜ : ℝ) * scale x.1))
    (hrounds : ∀ x : (ℕ × CNF ℕ), validDeclaredInput k x.1 x.2 = true →
      ((rounds (BOf x.1) x.2 + 1 : ℕ) : ℝ) ≤
        (Cq : ℝ) * (2 : ℝ) ^ ((Aq : ℝ) * scale x.1)) :
    ∃ (count : (ℕ × CNF ℕ) → ℕ) (T S : (ℕ × CNF ℕ) → ℕ) (A c e a b : ℕ),
      ComputableInOWithOutput count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        x.2.modelCountOn (Finset.range x.1) else 0) ∧
      (∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * scale x.1) *
        ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ e) + c) ∧
      (∀ x, S x ≤ a * (((encProd encUnary encCNF) x).length + 1) ^ b) := by
  have hM1 : ∀ n, 1 ≤ MOf n := fun n => (by decide : 1 ≤ 2).trans (hM2 n)
  let BCtx : (Unit × ℕ) → ℕ := fun p => BOf p.2
  let MCtx : (Unit × ℕ) → ℕ := fun p => MOf p.2
  let DCtx : (Unit × ℕ) → ℕ := fun p => D p.2
  have hBCtx : ComputableInPolyTime BCtx (encProd encUnit encUnary) encNat :=
    hB.comp (by polytime : ComputableInPolyTime (fun ((), n) => n)
      (encProd encUnit encUnary) encUnary)
  have hθCtx : ComputableInPolyTime
      (fun (((), n), j, count) => decide (countingThreshold (MCtx ((), n)) j ≤ count))
      (encProd (encProd encUnit encUnary) (encProd encUnary encUnary)) encBool :=
    hθ.comp (by polytime : ComputableInPolyTime
      (fun (((), n), rest) => (n, rest))
      (encProd (encProd encUnit encUnary) (encProd encUnary encUnary))
      (encProd encUnary (encProd encUnary encUnary)))
  have hdrop : ComputableInPolyTime (fun ((), n, φ) => (n, φ))
      encTagged encDeclared := by polytime
  have hDfull : PolyBounded (fun x : Unit × ℕ × CNF ℕ => (encTagged x).length)
      (fun x => DCtx (x.1, x.2.1)) := by
    simpa only [DCtx] using hD.comp hdrop.polyBounded_length
  have hproj : ComputableInPolyTime (fun (((), n), φ) => (n, φ))
      encLeafTag encDeclared := by polytime
  obtain ⟨dProj, _, hp⟩ := hproj.exists_degree
  have hcounterCtx := hcounter.comp hp.inO
  let denv := max dProj dₜ
  let Cenv := Cₜ + 1
  let R (x : (Unit × ℕ × CNF ℕ)) := ⌈((Cenv * (scheduleLeafSize K DCtx x + 1) ^ denv : ℕ) : ℝ) *
    (2 : ℝ) ^ ((Aₜ : ℝ) * scale x.2.1)⌉₊
  obtain ⟨Cₛ, dₛ, hsle⟩ := hspace.exists_le
  let dspace := max dProj dₛ
  let Cspace := Cₛ + 1
  let Q (x : (Unit × ℕ × CNF ℕ)) := Cspace * (scheduleLeafSize K DCtx x + 1) ^ dspace
  have hQ : PolyBounded (fun x : (Unit × ℕ × CNF ℕ) => (encTagged x).length) Q := by
    growth_poly [polyBounded_scheduleLeafSize hDfull]
  obtain ⟨c, e, hsearch, hS⟩ := exists_computableInO_searchDeclaredWith
    (C := Unit) (encC := encUnit) hBCtx hθCtx (fun p => hM1 p.2) hK
    (fun p => hM2 p.2) hkK
    (fun p => hTB p.2) hDfull hcounterCtx
    (fun _ _ _ _ _ => hcap _) (R := R) (Q := Q)
    (fun x hx i _ ha => by
      obtain ⟨hclause, hlen⟩ := schedule_prefix_bounds hK (fun p => hM2 p.2) hkK
        (fun p => hTB p.2) x hx i ha
      let p := (x.1, x.2.1)
      let ψ := ((step (MCtx p) K (fun φ => g (p.2, φ)))^[i] (init k x.2.2)).stack.headD []
      have henc : (encDeclared (p.2, ψ)).length ≤ (encLeafTag (p, ψ)).length := by enc_len
      have hleaf : (encLeafTag (p, ψ)).length + 1 ≤ scheduleLeafSize K DCtx x + 1 :=
        Nat.add_le_add_right hlen 1
      exact declaredLeafTime_le (Nat.le_max_left dProj dₜ) (Nat.le_max_right dProj dₜ) rfl
        (hscale x.2.1) hleaf ((Nat.add_le_add_right henc 1).trans hleaf) (htime (p.2, ψ) hclause))
    (fun x hx i _ ha => by
      obtain ⟨_, hlen⟩ := schedule_prefix_bounds hK (fun p => hM2 p.2) hkK
        (fun p => hTB p.2) x hx i ha
      let p := (x.1, x.2.1)
      let ψ := ((step (MCtx p) K (fun φ => g (p.2, φ)))^[i] (init k x.2.2)).stack.headD []
      have henc : (encDeclared (p.2, ψ)).length ≤ (encLeafTag (p, ψ)).length := by enc_len
      set L := scheduleLeafSize K DCtx x + 1
      have hleaf : (encLeafTag (p, ψ)).length + 1 ≤ L := Nat.add_le_add_right hlen 1
      have h1 : ((encLeafTag (p, ψ)).length + 1) ^ dProj ≤ L ^ dspace :=
        (Nat.pow_le_pow_left hleaf _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left ..))
      have h2 : s (p.2, ψ) ≤ Cₛ * L ^ dspace :=
        (hsle (p.2, ψ)).trans <| Nat.mul_le_mul_left _ <|
          (Nat.pow_le_pow_left ((Nat.add_le_add_right henc 1).trans hleaf) _).trans
            (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right ..))
      change ((encLeafTag (p, ψ)).length + 1) ^ dProj + s (p.2, ψ) ≤ (Cₛ + 1) * L ^ dspace
      nlinarith)
  obtain ⟨d, _, hp⟩ := computableInPolyTime_schedulePrepare.exists_degree
  obtain ⟨a, b, hab⟩ := (((PolyBounded.self.add (.const 1)).pow d).add
    ((hS hQ).comp computableInPolyTime_schedulePrepare.polyBounded_length)).exists_le
  obtain ⟨C, E, hT⟩ := declaredScheduleTimeEnvelope k scale BCtx K DCtx hscale hDfull
    d c e Cenv denv Aₜ Aq Cq hrounds
  refine ⟨_, _, _, Aₜ + Aq, C, E, a, b, hsearch.comp hp.inO, fun x =>
    searchDeclaredWith_eq_ite_modelCountOn_of_normalized
      (NOf := Prod.snd) (MOf := MCtx) (BOf := BCtx) (p := ((), x.1))
      (hM1 x.1) hK (hM2 x.1) hkK (hTB x.1)
      (fun ψ _ hw _ hsub hlen => hcorrect x.1 ψ hw hsub hlen) x.2,
    fun ⟨declared, formula⟩ => hT (declared, formula), hab⟩

end Cslib.Complexity.CountingSparsify
