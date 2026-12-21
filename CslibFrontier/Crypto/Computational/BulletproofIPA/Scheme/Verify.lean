/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Bulletproofs IPA: Recursive `k`-Round Verifier

Word-level realization of the `k`-round recursive inner-product argument verifier `ipaVerify` from
`CslibFrontier/Crypto/Protocols/BulletproofIPA.lean` over any `F : PrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ipaVerifyWord`: single-pass multi-scalar-multiplication
  word-level verifier checking `ipaVerify` for arbitrary depth `k`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.ipaVerifyWord_toWord`: exact faithfulness of
  `ipaVerifyWord` to `Protocols.BulletproofIPA.ipaVerify` on canonical word encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_ipaVerifyWord_on`: uniform
  `ComputableInPolyTime` certificate for `ipaVerifyWord` on valid generator and round encodings.

## Implementation notes

* Instead of folding group elements round by round (which would re-encode intermediate group
  elements at every depth), `ipaVerifyWord` folds scalar weights via `ipaStepWeights` and evaluates
  a single `groupMsmWord` over the initial generators `gens.g` and `gens.h`.
* `ipaVerifyOkLen` checks `pow2Capped gens.g.length xs = gens.g.length` before running the weight
  fold so the folded weight list length never exceeds `gens.g.length + 1`, giving a polynomial
  encoding-length bound for `ComputableInPolyTime.foldlWith`.
* `sqModNat` and `invSqModNat` factor the repeated modular squaring `x^2 mod q` and
  `(x⁻¹)^2 mod q` used by the `L` and `R` cross-term multi-scalar multiplications.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped BigOperators

/-! ## Verifier definitions -/

variable (F : PrimeOrderGroupFamily)

/-- Square of `x` reduced modulo `q`. -/
private def sqModNat (q x : ℕ) : ℕ :=
  let xm := x % q
  (xm * xm) % q

/-- Square of the modular inverse `invModNat q x` reduced modulo `q`. -/
private def invSqModNat (q x : ℕ) : ℕ :=
  let xi := invModNat q x
  (xi * xi) % q

/-- Update scalar generator weights `(gWeights, hWeights)` for one IPA challenge `x : ℕ`. -/
private def ipaStepWeights (q : ℕ) (st : List ℕ × List ℕ) (x : ℕ) : List ℕ × List ℕ :=
  let xm := x % q
  let xi := invModNat q x
  (st.1.flatMap fun c => [(c * xi) % q, (c * xm) % q],
    st.2.flatMap fun c => [(c * xm) % q, (c * xi) % q])

/-- Length and power-of-two guard checked before folding challenge weights in `ipaVerifyWord`. -/
private def ipaVerifyOkLen (gens : IPAGensWord) (xs : List ℕ) (pf : IPAProofWord) : Bool :=
  decide (0 < gens.g.length) && decide (gens.g.length = gens.h.length) &&
  decide (xs.length = pf.rounds.length) &&
  decide (PrimeOrderGroupFamily.pow2Capped gens.g.length xs = gens.g.length)

/-- Guarded challenge-weight fold `(gWeights, hWeights)` computed by `ipaVerifyWord`. -/
private def ipaVerifyWeights (q : ℕ) (gens : IPAGensWord) (xs : List ℕ)
    (pf : IPAProofWord) : List ℕ × List ℕ :=
  (if ipaVerifyOkLen gens xs pf then xs else []).foldl (ipaStepWeights q) ([1 % q], [1 % q])

/-- Folded scalar weights over typed challenges `xs : Fin k → (ZMod q)ˣ` starting from
`(cG, cH)`. -/
private def ipaFinalWeights (q : ℕ) {k : ℕ} (xs : Fin k → (ZMod q)ˣ)
    (cG cH : ZMod q) : List ℕ × List ℕ :=
  (List.ofFn fun i => (xs i).val.val).foldl (ipaStepWeights q) ([cG.val], [cH.val])

/-- Word-level `k`-round IPA verifier matching `ipaVerify` for arbitrary depth `k`. -/
def ipaVerifyWord (d : F.Desc) (gens : IPAGensWord) (P : List Bool) (xs : List ℕ)
    (pf : IPAProofWord) : Bool :=
  let q := F.order d
  let okLen := ipaVerifyOkLen gens xs pf
  let okXs := xs.all fun x => decide (x % q ≠ 0)
  let wt := ipaVerifyWeights q gens xs pf
  let lhs := F.add (d, F.add (d,
    F.groupMsmWord d (wt.1.map fun c => (c * pf.finalA) % q) gens.g,
    F.groupMsmWord d (wt.2.map fun c => (c * pf.finalB) % q) gens.h),
    F.smul (d, (pf.finalA * pf.finalB) % q, gens.u))
  let lSum := F.groupMsmWord d (xs.map (sqModNat q))
    (pf.rounds.map IPARoundWord.leftCommit)
  let rSum := F.groupMsmWord d (xs.map (invSqModNat q))
    (pf.rounds.map IPARoundWord.rightCommit)
  let rhs := F.add (d, F.add (d, lSum, P), rSum)
  okLen && okXs && decide (lhs = rhs)

/-! ## Algebraic bridge -/

section AlgebraicBridge

variable {K G : Type*} [Field K] [AddCommGroup G] [Module K G]

private theorem ipaFinalGens_g_linear :
    ∀ {k : ℕ} (xs : Fin k → Kˣ) (α β : K) (g₁ g₂ : Fin (2 ^ k) → G)
      (h h₁ h₂ : Fin (2 ^ k) → G) (u : G),
      (ipaFinalGens ⟨fun i => α • g₁ i + β • g₂ i, h, u⟩ xs).g 0 =
        α • (ipaFinalGens ⟨g₁, h₁, u⟩ xs).g 0 + β • (ipaFinalGens ⟨g₂, h₂, u⟩ xs).g 0
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, xs, α, β, _, _, _, _, _, u => by
    simp only [ipaFinalGens, ipaFoldGenerators, leftHalf, rightHalf]
    convert ipaFinalGens_g_linear (Fin.tail xs) α β _ _ _ _ _ u using 4
    ext i
    simp only [smul_add, smul_smul, mul_comm]
    abel

private theorem ipaFinalGens_h_eq_g :
    ∀ {k : ℕ} (gens : IPAGens K G (2 ^ k)) (xs : Fin k → Kˣ),
      (ipaFinalGens gens xs).h = (ipaFinalGens ⟨gens.h, gens.g, gens.u⟩ (fun i => (xs i)⁻¹)).g
  | 0, _, _ => rfl
  | _ + 1, gens, xs => by
    simp only [ipaFinalGens, ipaFoldGenerators, inv_inv]
    exact ipaFinalGens_h_eq_g (ipaFoldGenerators gens (xs 0)) (Fin.tail xs)

private theorem ipaFinalTarget_eq_sum :
    ∀ {k : ℕ} (P : G) (rnds : Fin k → IPARound G) (xs : Fin k → Kˣ),
      (∑ j : Fin k, (xs j).val ^ 2 • (rnds j).L) + P +
          (∑ j : Fin k, (xs j)⁻¹.val ^ 2 • (rnds j).R) =
        ipaFinalTarget P rnds xs
  | 0, _, _, _ => by simp [ipaFinalTarget]
  | _ + 1, P, rnds, xs => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ipaFinalTarget,
      ← ipaFinalTarget_eq_sum _ (Fin.tail rnds) (Fin.tail xs)]
    simp only [Fin.tail, ipaFoldTarget]
    abel

private theorem ipaFinalGens_u :
    ∀ {k : ℕ} (gens : IPAGens K G (2 ^ k)) (xs : Fin k → Kˣ),
      (ipaFinalGens gens xs).u = gens.u
  | 0, _, _ => rfl
  | _ + 1, gens, xs => ipaFinalGens_u (ipaFoldGenerators gens (xs 0)) (Fin.tail xs)

end AlgebraicBridge

/-! ## Verifier correctness -/

private theorem ipaStepWeights_append (q : ℕ) :
    ∀ (xs l₁ l₂ r₁ r₂ : List ℕ),
      xs.foldl (ipaStepWeights q) (l₁ ++ l₂, r₁ ++ r₂) =
        ((xs.foldl (ipaStepWeights q) (l₁, r₁)).1 ++ (xs.foldl (ipaStepWeights q) (l₂, r₂)).1,
         (xs.foldl (ipaStepWeights q) (l₁, r₁)).2 ++ (xs.foldl (ipaStepWeights q) (l₂, r₂)).2)
  | [], _, _, _, _ => rfl
  | _ :: xs, _, _, _, _ => by
    simp only [List.foldl_cons, ipaStepWeights, List.flatMap_append]
    exact ipaStepWeights_append q xs _ _ _ _

private theorem ipaStepWeights_length (q : ℕ) :
    ∀ (xs l r : List ℕ),
      (xs.foldl (ipaStepWeights q) (l, r)).1.length = l.length * 2 ^ xs.length ∧
        (xs.foldl (ipaStepWeights q) (l, r)).2.length = r.length * 2 ^ xs.length
  | [], _, _ => by simp
  | x :: xs, l, r => by
    obtain ⟨h1, h2⟩ := ipaStepWeights_length q xs
      (l.flatMap fun c => [(c * invModNat q x) % q, (c * (x % q)) % q])
      (r.flatMap fun c => [(c * (x % q)) % q, (c * invModNat q x) % q])
    simp only [List.foldl_cons, ipaStepWeights, List.length_cons, List.length_nil, Nat.pow_succ,
      List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul] at h1 h2 ⊢
    exact ⟨h1.trans (by ring), h2.trans (by ring)⟩

private theorem ipaStepWeights_lt {q : ℕ} (hq : 0 < q) :
    ∀ (xs l r : List ℕ), (∀ v ∈ l, v < q) → (∀ v ∈ r, v < q) →
      (∀ v ∈ (xs.foldl (ipaStepWeights q) (l, r)).1, v < q) ∧
        (∀ v ∈ (xs.foldl (ipaStepWeights q) (l, r)).2, v < q)
  | [], _, _, hl, hr => ⟨hl, hr⟩
  | _ :: xs, _, _, _, _ => by
    refine ipaStepWeights_lt hq xs _ _ ?_ ?_ <;>
      · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        rintro _ ⟨_, _, rfl | rfl⟩ <;> exact Nat.mod_lt _ hq

private lemma ipaFinalWeights_succ (d : F.Desc) {k : ℕ}
    (xs : Fin (k + 1) → (ZMod (F.order d))ˣ) (cG cH : ZMod (F.order d)) :
    ipaFinalWeights (F.order d) xs cG cH =
      ((ipaFinalWeights (F.order d) (Fin.tail xs) (cG * (xs 0)⁻¹.val) (cH * (xs 0).val)).1 ++
        (ipaFinalWeights (F.order d) (Fin.tail xs) (cG * (xs 0).val) (cH * (xs 0)⁻¹.val)).1,
       (ipaFinalWeights (F.order d) (Fin.tail xs) (cG * (xs 0)⁻¹.val) (cH * (xs 0).val)).2 ++
        (ipaFinalWeights (F.order d) (Fin.tail xs) (cG * (xs 0).val) (cH * (xs 0)⁻¹.val)).2) := by
  simp only [ipaFinalWeights, List.ofFn_succ, List.foldl_cons, ipaStepWeights, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, invModNat_unit_val (F.prime_order d) (xs 0),
    Nat.mod_eq_of_lt (ZMod.val_lt _), ← ZMod.val_mul]
  exact ipaStepWeights_append (F.order d) _ [(cG * (xs 0)⁻¹.val).val] [(cG * (xs 0).val).val]
    [(cH * (xs 0).val).val] [(cH * (xs 0)⁻¹.val).val]

private theorem ipaFinalWeights_snd (d : F.Desc) :
    ∀ {k : ℕ} (xs : Fin k → (ZMod (F.order d))ˣ) (cG cH : ZMod (F.order d)),
      (ipaFinalWeights (F.order d) xs cG cH).2 =
        (ipaFinalWeights (F.order d) (fun i => (xs i)⁻¹) cH cG).1
  | 0, _, _, _ => rfl
  | _ + 1, xs, cG, cH => by
    simp only [F.ipaFinalWeights_succ d, inv_inv]
    rw [ipaFinalWeights_snd d (Fin.tail xs), ipaFinalWeights_snd d (Fin.tail xs)]
    rfl

private theorem ipaFinalGens_weights_g (d : F.Desc) :
    ∀ {k : ℕ} (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
      (xs : Fin k → (ZMod (F.order d))ˣ) (cG cH a : ZMod (F.order d)),
      F.groupMsmWord d
          ((ipaFinalWeights (F.order d) xs cG cH).1.map fun c => (c * a.val) % F.order d)
          (List.ofFn fun i => F.encode d (gens.g i)) =
        F.encode d ((cG * a) • (ipaFinalGens gens xs).g 0)
  | 0, gens, _, cG, _, a => by
    simpa [ipaFinalWeights, ipaFinalGens, ZMod.val_mul, Finset.univ_unique] using
      F.groupMsmWord_ofFn d (fun _ : Fin 1 => cG * a) (fun _ : Fin 1 => gens.g 0)
  | k + 1, gens, xs, cG, cH, a => by
    rw [F.ipaFinalWeights_succ d xs cG cH, List.map_append,
      show (List.ofFn fun i => F.encode d (gens.g i)) = (List.ofFn gens.g).map (F.encode d) from
        (List.map_ofFn ..).symm,
      ← List.take_append_drop (2 ^ k) (List.ofFn gens.g),
      PrimeOrderGroupFamily.take_ofFn_leftIdx, PrimeOrderGroupFamily.drop_ofFn_rightIdx,
      F.groupMsmWord_append _ _ _ _ _ (by
        simpa only [List.length_map, ipaFinalWeights, List.length_singleton, one_mul,
          List.length_ofFn] using (ipaStepWeights_length (F.order d)
            (List.ofFn fun i : Fin k => (Fin.tail xs i).val.val) [_] [_]).1),
      List.map_ofFn, List.map_ofFn]
    dsimp only [Function.comp_def]
    rw [ipaFinalGens_weights_g d ⟨fun i => gens.g (leftIdx i), gens.h ∘ leftIdx, gens.u⟩
        (Fin.tail xs) (cG * (xs 0)⁻¹.val) (cH * (xs 0).val) a,
      ipaFinalGens_weights_g d ⟨fun i => gens.g (rightIdx i), gens.h ∘ rightIdx, gens.u⟩
        (Fin.tail xs) (cG * (xs 0).val) (cH * (xs 0)⁻¹.val) a, F.add_encode]
    congr 1
    simp only [ipaFinalGens, ipaFoldGenerators, leftHalf, rightHalf,
      ipaFinalGens_g_linear (Fin.tail xs) _ _ _ _ _ (gens.h ∘ leftIdx) (gens.h ∘ rightIdx),
      smul_add, smul_smul, mul_right_comm cG a]

/-- `ipaVerifyWord` agrees identically with `ipaVerify` on canonical word encodings. -/
theorem ipaVerifyWord_toWord (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
    (P : F.Carrier d) (xs : Fin k → (ZMod (F.order d))ˣ)
    (pf : IPAProof (ZMod (F.order d)) (F.Carrier d) k) :
    F.ipaVerifyWord d (gens.toWord F d) (F.encode d P)
        (List.ofFn fun i => (xs i).val.val) (pf.toWord F d) =
      ipaVerify gens P xs pf := by
  have hxsAll : (List.ofFn fun i : Fin k => (xs i).val.val).all
      (fun x => decide (x % F.order d ≠ 0)) = true := List.all_eq_true.mpr fun _ h => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    simp [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.val_eq_zero]
  have hokLen : ipaVerifyOkLen (gens.toWord F d) (List.ofFn fun i => (xs i).val.val)
      (pf.toWord F d) = true := by
    simp [ipaVerifyOkLen, IPAGens.toWord, IPAProof.toWord, PrimeOrderGroupFamily.pow2Capped_eq_pow
      (2 ^ k) (List.ofFn fun i : Fin k => (xs i).val.val) (by simp)]
  have hwtEq : ipaVerifyWeights (F.order d) (gens.toWord F d)
      (List.ofFn fun i => (xs i).val.val) (pf.toWord F d) = ipaFinalWeights (F.order d) xs 1 1 := by
    simp [ipaVerifyWeights, ipaFinalWeights, hokLen, ← ZMod.val_natCast (n := F.order d) 1]
  simp only [ipaVerifyWord, hokLen, hxsAll, Bool.true_and, hwtEq, ipaVerify, decide_eq_decide]
  simp only [IPAGens.toWord, IPAProof.toWord, IPARound.toWord, List.map_ofFn, Function.comp_def,
    sqModNat, invSqModNat, invModNat_unit_val (F.prime_order d), Nat.mod_eq_of_lt (ZMod.val_lt _),
    ← ZMod.val_mul, F.groupMsmWord_ofFn]
  rw [F.ipaFinalWeights_snd d xs 1 1,
    F.ipaFinalGens_weights_g d gens xs 1 1 pf.finalA,
    F.ipaFinalGens_weights_g d ⟨gens.h, gens.g, gens.u⟩ (fun i => (xs i)⁻¹) 1 1 pf.finalB,
    ← ipaFinalGens_h_eq_g gens xs, one_mul, one_mul,
    F.add_encode, F.smul_encode, F.add_encode, F.add_encode, F.add_encode,
    (F.encode_injective d).eq_iff]
  simp_rw [← sq]
  rw [ipaFinalTarget_eq_sum]
  simp [ipaCommit, Finset.univ_unique, ipaFinalGens_u, dotProduct]

/-! ## Verifier polynomial-time certification -/

private theorem computableInPolyTime_ipaStepWeights_step :
    ComputableInPolyTime
      (fun ⟨⟨d, st⟩, x⟩ => ipaStepWeights (F.order d) st x)
      (encProd (encProd F.encDesc (encProd (encList encNat) (encList encNat))) encNat)
      (encProd (encList encNat) (encList encNat)) := by
  realize_ppt [ipaStepWeights]

private theorem computableInPolyTime_ipaVerifyWord_weights {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {xs : α → List ℕ} {pf : α → IPAProofWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hpf : ComputableInPolyTime pf enc encIPAProofWord) :
    ComputableInPolyTime
      (fun a => ipaVerifyWeights (F.order (d a)) (gens a) (xs a) (pf a))
      enc (encProd (encList encNat) (encList encNat)) := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  have hgl : ComputableInPolyTime (fun a => (gens a).g.length) enc encUnary := by realize_ppt
  have hql : PolyBounded (fun a => (enc a).length) (fun a => (F.order (d a)).bits.length) := by
    simpa only [encNat_apply] using hq.polyBounded_length
  refine ComputableInPolyTime.foldlWith (step := fun d => ipaStepWeights (F.order d))
    hd (by realize_ppt [ipaVerifyOkLen]) (by realize_ppt) F.computableInPolyTime_ipaStepWeights_step
    (B := fun a => 3 * (((gens a).g.length + 1) * (2 * (encNat (F.order (d a))).length + 1)) + 1)
    (by growth_poly [hql]) fun a i _ => ?_
  set l := (if ipaVerifyOkLen (gens a) (xs a) (pf a) then xs a else []).take i
  have hpow : 2 ^ l.length ≤ (gens a).g.length + 1 := by
    by_cases hokT : ipaVerifyOkLen (gens a) (xs a) (pf a) = true
    · have htake : l.length ≤ (xs a).length := by simp [l, hokT]
      simp only [ipaVerifyOkLen, Bool.and_eq_true, decide_eq_true_eq] at hokT
      have := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) htake).trans_eq
        (PrimeOrderGroupFamily.pow_eq_of_pow2Capped_eq hokT.2).symm
      omega
    · simp [l, hokT]
  have hlen := ipaStepWeights_length (F.order (d a)) l [1 % F.order (d a)] [1 % F.order (d a)]
  have hinitLt : ∀ v ∈ [1 % F.order (d a)], v < F.order (d a) := by
    simp [Nat.mod_lt _ (F.prime_order (d a)).pos]
  have hlt := ipaStepWeights_lt (F.prime_order (d a)).pos l _ _ hinitLt hinitLt
  have hside {u : List ℕ} (hu : u.length = [1 % F.order (d a)].length * 2 ^ l.length)
      (hlu : ∀ v ∈ u, v < F.order (d a)) :=
    length_encList_le_mul encNat (by simpa only [hu, List.length_singleton, one_mul] using hpow)
      fun v hv => length_encNat_mono (hlu v hv).le
  have _ := hside hlen.1 hlt.1
  have _ := hside hlen.2 hlt.2
  enc_len

/-- `ipaVerifyWord` is uniformly computable in polynomial time on valid generators and rounds. -/
theorem computableInPolyTime_ipaVerifyWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {P : α → List Bool} {xs : α → List ℕ}
    {pf : α → IPAProofWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hP : ComputableInPolyTime P enc encBits)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hpf : ComputableInPolyTime pf enc encIPAProofWord)
    (hgens_valid : ∀ a, (gens a).IsValid F (d a))
    (hrnds_valid : ∀ a, ∀ r ∈ (pf a).rounds, r.IsValid F (d a)) :
    ComputableInPolyTime (fun a => F.ipaVerifyWord (d a) (gens a) (P a) (xs a) (pf a))
      enc encBool := by
  have hok : ComputableInPolyTime (fun a => ipaVerifyOkLen (gens a) (xs a) (pf a) &&
      (xs a).all (fun x => decide (x % F.order (d a) ≠ 0))) enc encBool := by
    realize_ppt [ipaVerifyOkLen]
  have _ := F.computableInPolyTime_ipaVerifyWord_weights hd hgens hxs hpf
  exact ComputableInPolyTime.bool_and' hok
    ((F.computableInPolyTime_add_comp hd (F.computableInPolyTime_add_comp hd
        (F.computableInPolyTime_groupMsmWord_on hd (by realize_ppt) (by realize_ppt)
          fun a => (hgens_valid a).g_mem_range)
        (F.computableInPolyTime_groupMsmWord_on hd (by realize_ppt) (by realize_ppt)
          fun a => (hgens_valid a).h_mem_range))
        (F.computableInPolyTime_smul_comp hd (by realize_ppt) (by realize_ppt))).decide_eq'
      (F.computableInPolyTime_add_comp hd (F.computableInPolyTime_add_comp hd
        (F.computableInPolyTime_groupMsmWord_on hd (by realize_ppt [sqModNat]) (by realize_ppt)
          fun a _ h => (List.mem_map.mp h).elim fun r ⟨hr, e⟩ =>
            e ▸ (hrnds_valid a r hr).leftCommit_mem_range) hP)
        (F.computableInPolyTime_groupMsmWord_on hd (by realize_ppt [invSqModNat]) (by realize_ppt)
          fun a _ h => (List.mem_map.mp h).elim fun r ⟨hr, e⟩ =>
            e ▸ (hrnds_valid a r hr).rightCommit_mem_range)))

end Cslib.Crypto.PrimeOrderGroupFamily
