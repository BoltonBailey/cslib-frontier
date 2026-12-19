/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.GenericRAM.Native.BooleanFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Exponential
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded accepting counts in exponential time

A polynomial-time predicate `f : β × List Bool → Bool` can have its accepting count
`Cslib.Complexity.acceptCount f x (ℓ x)` over all words of a polynomial-time unary length `ℓ x`
computed in binary within time and space `2 ^ O(|encB x| + ℓ x)`
(`Cslib.Complexity.exists_computableInO_acceptCount`), and tested against strict minority
`2 * acceptCount f x (ℓ x) < 2 ^ ℓ x` within the same bound
(`Cslib.Complexity.exists_computableInO_minority_acceptCount`).

The candidates are streamed in place by `Cslib.GenericRAM.BooleanFold.certificate`, retaining only
the context `x` and a binary accumulator bounded by `2 ^ ℓ x`. Like
`Cslib.Complexity.exists_computableInO_any_enumList` in
`CslibFrontier.Computability.Complexity.Classes.Time.BoundedExists`, every polynomial overhead is
absorbed into the exponential bound. This is the deterministic brute-force counting primitive used
at the end of each interval in delayed diagonalization for `PromiseBPTIME` [He][He2025].

## Main results

* `Cslib.Complexity.exists_computableInO_acceptCount`: compute `acceptCount f x (ℓ x)` in binary
  within time and space `2 ^ O(|encB x| + ℓ x)`.
* `Cslib.Complexity.exists_computableInO_minority_acceptCount`: decide
  `2 * acceptCount f x (ℓ x) < 2 ^ ℓ x` within time and space `2 ^ O(|encB x| + ℓ x)`.

## References

* [S. He, *A note on a hierarchy theorem for promise-BPTIME*][He2025]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.GenericRAM

section StreamingCount

variable {β : Type}

/-- One streaming `BooleanFold` step counting words satisfying `f`: keep the context `x` and
increment the binary accumulator whenever `f (x, word)` holds. -/
private def countFoldBody (f : β × List Bool → Bool)
    (s : BooleanFold.CallbackInput (β × ℕ)) : β × ℕ :=
  (s.acc.1, if f (s.acc.1, s.word) then s.acc.2 + 1 else s.acc.2)

private theorem foldl_countFoldBody (f : β × List Bool → Bool) (x : β) (n : ℕ)
    (words : List (List Bool)) (acc₀ : ℕ) :
    words.foldl (fun st w => countFoldBody f ⟨⟨n, w⟩, st⟩) (x, acc₀) =
      (x, acc₀ + words.countP fun w => f (x, w)) := by
  induction words generalizing acc₀ with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons, List.countP_cons]
    change ws.foldl (fun st u => countFoldBody f ⟨⟨n, u⟩, st⟩)
      (x, if f (x, w) then acc₀ + 1 else acc₀) = _
    cases h : f (x, w)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih acc₀
    · simp only [↓reduceIte]
      rw [ih (acc₀ + 1)]
      exact congrArg (Prod.mk x) (by omega)

private theorem runPrefix_countFoldBody_eq (f : β × List Bool → Bool) (x : β) (n j : ℕ) :
    (BooleanFold.runPrefix (countFoldBody f) n j (x, 0)).2.acc =
      (x, ((List.range j).map (Cslib.BitString.lowBits n)).countP fun w => f (x, w)) := by
  rw [BooleanFold.prefix_accumulator,
    ← List.foldl_map (f := Cslib.BitString.lowBits n)
      (g := fun st w => countFoldBody f ⟨⟨n, w⟩, st⟩),
    foldl_countFoldBody, Nat.zero_add]

private theorem run_countFoldBody_snd (f : β × List Bool → Bool) (x : β) (n : ℕ) :
    (BooleanFold.run (countFoldBody f) n (x, 0)).2.acc.2 = acceptCount f x n := by
  rw [BooleanFold.run_accumulator, foldl_countFoldBody, Nat.zero_add,
    Cslib.BitString.countP_enumList]
  rfl

end StreamingCount

/-- **Bounded accepting counts in exponential time.** If a predicate `f` is computable within time
and space polynomial in its encoded input, and `ℓ` is computable in unary in polynomial time, then
`acceptCount f x (ℓ x)` is computable in binary within time and space
`2 ^ (K * ((encB x).length + ℓ x))` for a constant `K`. The streaming traversal reuses workspace
and visits every candidate once. -/
theorem exists_computableInO_acceptCount {β : Type} {encB : β ↪ List Bool}
    {f : β × List Bool → Bool} {Tf Sf : β × List Bool → ℕ}
    (hf : ComputableInOWithOutput f (encProd encB encBits) encBool Tf Sf)
    (hTf : PolyBounded (fun q => (encProd encB encBits q).length) Tf)
    (hSf : PolyBounded (fun q => (encProd encB encBits q).length) Sf)
    {ℓ : β → ℕ} (hℓ : ComputableInPolyTime ℓ encB encUnary) :
    ∃ K, ComputableInOWithOutput (fun x => acceptCount f x (ℓ x)) encB encNat
      (fun x => 2 ^ (K * ((encB x).length + ℓ x)))
      (fun x => 2 ^ (K * ((encB x).length + ℓ x))) := by
  have hf_pt : ComputableInPolyTime f (encProd encB encBits) encBool :=
    hf.computableInPolyTime hTf hSf
  have hbody_pt : ComputableInPolyTime (countFoldBody f)
      (BooleanFold.encCallbackInput (encProd encB encNat)) (encProd encB encNat) := by
    open scoped BooleanFold in
    fun_prop [countFoldBody]
  have hinit_pt : ComputableInPolyTime (fun x : β => (x, (0 : ℕ))) encB (encProd encB encNat) :=
    ComputableInPolyTime.id'.prod
      (ComputableInPolyTime.const (encIn := encB) (encOut := encNat) (0 : ℕ))
  let cn := NativeCertificate.ofPolyTime hℓ
  let ci := NativeCertificate.ofPolyTime hinit_pt
  let cb := NativeCertificate.ofPolyTime hbody_pt
  let base := BooleanFold.certificate cn ci cb
  have hℓ_poly : PolyBounded (fun x => (encB x).length) ℓ := by
    simpa only [encUnary_apply, List.length_replicate] using hℓ.polyBounded_length
  have hB : PolyBounded (fun x => (encB x).length) fun x => 2 * (encB x).length + ℓ x + 2 := by
    growth_poly
  obtain ⟨hSpace, T, hT, hTime⟩ := BooleanFold.certificate_bounds
    (NativeCertificate.ofPolyTime_isPolynomial hℓ)
    (NativeCertificate.ofPolyTime_isPolynomial hinit_pt)
    (NativeCertificate.ofPolyTime_isPolynomial hbody_pt) hB fun x j hj => by
      rw [runPrefix_countFoldBody_eq]
      have hcnt : ((List.range j).map (Cslib.BitString.lowBits (ℓ x))).countP
          (fun w => f (x, w)) ≤ 2 ^ ℓ x :=
        List.countP_le_length.trans (by simp [hj])
      have hnat := length_encNat_le_of_le_two_pow hcnt
      enc_len at hnat ⊢
  obtain ⟨CT, hCT⟩ := PolyBounded.exists_le_mul_two_pow hT
  obtain ⟨CS, hCS⟩ := PolyBounded.exists_le_mul_two_pow hSpace
  have hextract : ComputableInOWithOutput (fun x : β => acceptCount f x (ℓ x)) encB encNat
      base.time base.space :=
    ((((ComputableInOWithOutput.snd encB encNat).comp_linear
      ((BooleanFold.encStreamAcc_acc_inO (encProd encB encNat)).comp_linear
        ((ComputableInOWithOutput.snd encNat
          (BooleanFold.encStreamAcc (encProd encB encNat))).comp_linear
          base.computes)))).of_enc_eq fun x =>
      congrArg encNat (run_countFoldBody_snd f x (ℓ x)).symm)
  refine ⟨2, hextract.mono (2 * (CT + CS + 1)) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set n := (encB x).length
    set L := ℓ x
    set X := 2 ^ (2 * (n + L))
  · have hmul : (2 ^ L + 1) * 2 ^ n ≤ 2 * X := by
      have h1 : 2 ^ L + 1 ≤ 2 * 2 ^ L := by have := Nat.one_le_two_pow (n := L); omega
      calc (2 ^ L + 1) * 2 ^ n ≤ (2 * 2 ^ L) * 2 ^ n := Nat.mul_le_mul_right _ h1
        _ = 2 * 2 ^ (L + n) := by rw [mul_assoc, pow_add]
        _ ≤ 2 * X := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right Nat.one_lt_two.le (by omega))
    calc base.time x ≤ (2 ^ L + 1) * T x := hTime x
      _ ≤ (2 ^ L + 1) * (CT * 2 ^ n) := Nat.mul_le_mul_left _ (hCT x)
      _ = CT * ((2 ^ L + 1) * 2 ^ n) := by ring
      _ ≤ CT * (2 * X) := Nat.mul_le_mul_left _ hmul
      _ = (2 * CT) * X := by ring
      _ ≤ 2 * (CT + CS + 1) * (X + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)
  · have hnX : 2 ^ n ≤ X := Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
    calc base.space x ≤ CS * 2 ^ n := hCS x
      _ ≤ CS * X := Nat.mul_le_mul_left _ hnX
      _ ≤ 2 * (CT + CS + 1) * (X + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)

/-- **Strict-minority test on bounded accepting counts in exponential time.** Under the same
hypotheses as `Cslib.Complexity.exists_computableInO_acceptCount`, deciding
`2 * acceptCount f x (ℓ x) < 2 ^ ℓ x` is computable within time and space
`2 ^ (K * ((encB x).length + ℓ x))` for a constant `K`. -/
theorem exists_computableInO_minority_acceptCount {β : Type} {encB : β ↪ List Bool}
    {f : β × List Bool → Bool} {Tf Sf : β × List Bool → ℕ}
    (hf : ComputableInOWithOutput f (encProd encB encBits) encBool Tf Sf)
    (hTf : PolyBounded (fun q => (encProd encB encBits q).length) Tf)
    (hSf : PolyBounded (fun q => (encProd encB encBits q).length) Sf)
    {ℓ : β → ℕ} (hℓ : ComputableInPolyTime ℓ encB encUnary) :
    ∃ K, ComputableInOWithOutput (fun x => decide (2 * acceptCount f x (ℓ x) < 2 ^ ℓ x)) encB
      encBool (fun x => 2 ^ (K * ((encB x).length + ℓ x)))
      (fun x => 2 ^ (K * ((encB x).length + ℓ x))) := by
  obtain ⟨K₀, hcnt⟩ := exists_computableInO_acceptCount hf hTf hSf hℓ
  have hpow : ComputableInPolyTime (fun x => 2 ^ ℓ x) encB encNat :=
    (BooleanFold.clock.polyTime BooleanFold.clock_isPolynomial).comp hℓ
  obtain ⟨Tp, Sp, hTp, hSp, hpowO⟩ := hpow.exists_computableInO
  have hcmp : ComputableInPolyTime (fun p : ℕ × ℕ => decide (2 * p.1 < p.2))
      (encProd encNat encNat) encBool := by polytime
  obtain ⟨Tc, Sc, hTc, hSc, hcmpO⟩ := hcmp.exists_computableInO
  obtain ⟨Cp, hCp⟩ := PolyBounded.exists_le_mul_two_pow hTp
  obtain ⟨Cps, hCps⟩ := PolyBounded.exists_le_mul_two_pow hSp
  obtain ⟨Cc, hCc⟩ := PolyBounded.exists_le_mul_two_pow hTc
  obtain ⟨Ccs, hCcs⟩ := PolyBounded.exists_le_mul_two_pow hSc
  refine ⟨K₀ + 4, (hcmpO.comp (hcnt.prod hpowO)).mono (16 * (Cp + Cps + Cc + Ccs + 2))
    (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set n := (encB x).length
    set L := ℓ x
    set X := 2 ^ ((K₀ + 4) * (n + L))
    have hlen_c : (encNat (acceptCount f x L)).length ≤ L + 1 :=
      length_encNat_le_of_le_two_pow acceptCount_le_two_pow
    have hpair_len : (encProd encNat encNat (acceptCount f x L, 2 ^ L)).length ≤ 3 * L + 4 := by
      enc_len [length_encNat_two_pow] at hlen_c ⊢
    have h1 : 2 ^ n ≤ X := Nat.pow_le_pow_right Nat.one_lt_two.le (by nlinarith)
    have h2 : 2 ^ (K₀ * (n + L)) ≤ X := Nat.pow_le_pow_right Nat.one_lt_two.le (by nlinarith)
    have h3 : 2 ^ (encProd encNat encNat (acceptCount f x L, 2 ^ L)).length ≤ 16 * X := by
      calc 2 ^ (encProd encNat encNat (acceptCount f x L, 2 ^ L)).length
          ≤ 2 ^ (3 * L + 4) := Nat.pow_le_pow_right Nat.one_lt_two.le hpair_len
        _ = 16 * 2 ^ (3 * L) := by rw [pow_add]; ring
        _ ≤ 16 * X := Nat.mul_le_mul_left 16
            (Nat.pow_le_pow_right Nat.one_lt_two.le (by nlinarith))
    have hlin : n ≤ X := Nat.lt_two_pow_self.le.trans h1
  · have hp : Tp x ≤ Cp * X := (hCp x).trans (Nat.mul_le_mul_left _ h1)
    have hc : Tc (acceptCount f x L, 2 ^ L) ≤ Cc * (16 * X) :=
      (hCc _).trans (Nat.mul_le_mul_left _ h3)
    nlinarith
  · have hp : Sp x ≤ Cps * X := (hCps x).trans (Nat.mul_le_mul_left _ h1)
    have hc : Sc (acceptCount f x L, 2 ^ L) ≤ Ccs * (16 * X) :=
      (hCcs _).trans (Nat.mul_le_mul_left _ h3)
    nlinarith

private example :
    ∃ K, ComputableInOWithOutput
      (fun x : List Bool => acceptCount (fun _ : List Bool × List Bool => true) x x.length)
      encBits encNat
      (fun x => 2 ^ (K * (x.length + x.length)))
      (fun x => 2 ^ (K * (x.length + x.length))) :=
  exists_computableInO_acceptCount
    (hf := ComputableInOWithOutput.const (encIn := encProd encBits encBits) (encMid := encBool)
      true)
    (hTf := PolyBounded.self) (hSf := PolyBounded.self)
    (hℓ := by fun_prop)

private example :
    ∃ K, ComputableInOWithOutput
      (fun x : List Bool =>
        decide (2 * acceptCount (fun _ : List Bool × List Bool => false) x x.length < 2 ^ x.length))
      encBits encBool
      (fun x => 2 ^ (K * (x.length + x.length)))
      (fun x => 2 ^ (K * (x.length + x.length))) :=
  exists_computableInO_minority_acceptCount
    (hf := ComputableInOWithOutput.const (encIn := encProd encBits encBits) (encMid := encBool)
      false)
    (hTf := PolyBounded.self) (hSf := PolyBounded.self)
    (hℓ := by fun_prop)

end Cslib.Complexity
