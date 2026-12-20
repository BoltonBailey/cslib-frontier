/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.TreeEval.Ary.IterativeEncoding
public import CslibFrontier.Computability.TreeEval.Ary.Packed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.TreeEval.LagrangeUnmasking
public import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cook–Mertz catalytic register reuse and `(D + 1)`-point interpolation compression

In `Ary.proc_zero` and `Ary.procWith` (following [CookMertz2024], [Goldreich2024TreeEval], and
[Williams2025]), unmasking sums unweighted evaluations over **all** `|K| - 1` units of a finite
field `K`, each stack frame stores a full field scalar `coeff : K`, and register initialization
places all `(d + 1) * ℓ` unpacked coordinates (or `(d + 1) * r` packed coordinates) in clean
workspace. When `K` is a binary extension field `GaloisField 2 k` (needed so each `k`-bit catalytic
cell is in exact `2^k`-state bijection with `K` for binary catalytic memory
[BuhrmanCleveKouckyLoffSpeelman2014], [CookMertz2022]), its unit group has order `2^k - 1` (below
`2 * (m + 1)` at minimal `k = Nat.clog 2 (m + 1)`, or larger for fixed wider `k`, with any
`((2^k - 1) / m)` per-gate excess compounding across `H` levels as `((2^k - 1) / m)^H`—for instance
when `2^k - 1` is prime and has no proper nontrivial subgroups), while keeping the register bank in
clean memory costs `Θ(d · b)` clean bits.

This module proves four self-contained compression steps on `Cslib.TreeEval.Ary.Tree`:

1. **Characteristic-free `(D + 1)`-node Lagrange and finite-subgroup unmasking**:
   * Given any `m` distinct nonzero nodes `α : Fin m ↪ Kˣ` over an arbitrary (possibly infinite)
     field `K` of any characteristic, weighting round `s` by
     `lagrangeZeroWeight α s = (Lagrange.basis univ (fun j => (α j : K)) s).eval 0` unmasks any
     multivariate polynomial of total degree `< m` (`sum_lagrangeZeroWeight_eval_mul_add`), any
     low-degree extension with `n * (|H| - 1) < m` (`sum_lagrangeZeroWeight_lowDegreeExtension`),
     and any packed gate extension with `d * r * (|H| - 1) < m`
     (`sum_lagrangeZeroWeight_gateExtension`).
   * Over any finite multiplicative subgroup `G : Subgroup Kˣ` `[Fintype G]` [CookMertz2024],
     `(Fintype.card G : K) ≠ 0` holds unconditionally in every field characteristic
     (`card_subgroup_units_ne_zero`), and uniform `(Fintype.card G : K)⁻¹` weighting unmasks every
     polynomial of total degree `< Fintype.card G` (`sum_subgroup_eval_mul_add`).
2. **Compressed `(D + 1)`-round register-reuse procedure and full-bank catalytic extraction**:
   * `compressedProc` runs only `m` weighted rounds per internal node (`compressedProc_eq`,
     `compressedProc_gateExtension_eq`, `compressedProc_embed_eq`).
   * `catalyticReadCoord` places **all** `d + 1` vector registers (including the target register
     `t`) in borrowed catalytic memory with arbitrary unknown initial contents `S` and uses a
     single clean scalar accumulator via a two-pass `+1` / `-1` excursion, restoring every
     coordinate of `S` identically while adding `e T.eval coord` to the clean scalar
     (`catalyticReadCoord_eq`).
3. **Field-free `1`-bit-sign iterative stack controller with exact closed-form step count**:
   * Because recursive Cook–Mertz calls pass only `+1` or `-1`, `SignFrame d m` and `SignMode d`
     store a `1`-bit `neg : Bool` flag in place of `coeff : K`, so each frame takes
     `O(log m + log d)` bits (coupled only logarithmically to `r` when
     `d * r * (|H_alph| - 1) < m`, rather than storing a field element per frame).
   * `signStep` evaluates any `T : Ary.Tree d b H` in **exact** deterministic step count
     `compressedSteps d m H` (`runSignSteps_root_eq`), satisfying the closed-form identity
     `(2 * d * m - 1) * compressedSteps d m H + (2 * d * m + 1) = 2 * (2 * d * m) ^ (H + 1)`
     (`compressedSteps_closed_form`) while keeping `stack.length ≤ H` at every intermediate clock
     (`stack_length_runSign_le`).
4. **Bijective binary-catalytic bank over `GaloisField 2 k` and clean-vs-catalytic bit bounds**:
   * For every `k > 0`, `GaloisField 2 k` admits an exact bit bijection
     `galoisFieldBitsEquiv k hk : GaloisField 2 k ≃ (Fin k → Bool)` and `m` distinct unit nodes
     whenever `m ≤ 2 ^ k - 1` (`galoisFieldUnitNodes`), realizing an infinite family of binary
     extension fields for `k = Nat.clog 2 (m + 1)`.
   * Along any `bitEquiv : K ≃ (Fin k → Bool)`, `runBinaryCatalyticCoord` restores every raw binary
     catalytic tape `τ : Fin ((d + 1) * r * k) → Bool` bit-for-bit (`runBinaryCatalyticCoord_eq`),
     while `encCleanSignState` bounds the entire clean state at every clock by
     `cleanSignSpaceBound d m k H = O(H · (log m + log d) + k)` bits—growing only logarithmically
     in `r` as `Θ(H · log(d · r · |H_alph|))` under `d * r * (|H_alph| - 1) < m ≤ 2 ^ k - 1`, vs.
     `(d + 1) * r * k` catalytic bank bits (`length_encCleanSignState_runSign_le`,
     `cleanSignSpaceBound_lt_catalyticBankBits`).

## Scope

These theorems establish exact algebraic unmasking, deterministic clocked stack-machine execution,
bijective binary-catalytic register restoration, and `Turing.MultiTapeTM` clean-state encoding
bounds. Compiling implicit gate queries into a `MultiTapeTM` transition table for `CSPACE` / `CL`
endpoints remains a separate machine-lowering step.

## Main definitions

* `Cslib.TreeEval.lagrangeZeroWeight`: Lagrange interpolation weight at `0` for `α : Fin m ↪ Kˣ`.
* `Cslib.TreeEval.weightedGateUpdate`, `Cslib.TreeEval.weightedGateRound`,
  `Cslib.TreeEval.compressedProc`: `(D + 1)`-round weighted Cook–Mertz register-reuse procedure.
* `Cslib.TreeEval.CatalyticScalarState`, `Cslib.TreeEval.catalyticReadCoord`: full-bank two-pass
  catalytic coordinate extractor.
* `Cslib.TreeEval.signCoeff`, `Cslib.TreeEval.SignFrame`, `Cslib.TreeEval.SignMode`,
  `Cslib.TreeEval.SignCfg`, `Cslib.TreeEval.signPath`, `Cslib.TreeEval.beginSignRound`,
  `Cslib.TreeEval.signStep`, `Cslib.TreeEval.compressedSteps`: field-free `1`-bit-sign iterative
  stack controller and exact step count.
* `Cslib.TreeEval.CleanSignState`, `Cslib.TreeEval.encSignFrame`, `Cslib.TreeEval.encSignMode`,
  `Cslib.TreeEval.encCleanSignState`, `Cslib.TreeEval.signFrameBits`,
  `Cslib.TreeEval.cleanSignSpaceBound`: `MultiTapeTM`-encoded clean state and bit budget.
* `Cslib.TreeEval.bankBitsEquiv`, `Cslib.TreeEval.galoisFieldBitsEquiv`,
  `Cslib.TreeEval.galoisFieldUnitNodes`, `Cslib.TreeEval.BinaryCatalyticBuf`,
  `Cslib.TreeEval.runBinaryCatalyticCoord`: bijective binary-catalytic bank realization and
  `GaloisField 2 k` instances.

## Main results

* `Cslib.TreeEval.sum_lagrangeZeroWeight_eval_mul_add`,
  `Cslib.TreeEval.sum_lagrangeZeroWeight_lowDegreeExtension`,
  `Cslib.TreeEval.sum_lagrangeZeroWeight_gateExtension`: characteristic-free `(D + 1)`-node
  Lagrange unmasking over any field.
* `Cslib.TreeEval.card_subgroup_units_ne_zero`, `Cslib.TreeEval.sum_subgroup_pow_eq_zero`,
  `Cslib.TreeEval.sum_subgroup_eval_mul_add`: unconditional nonvanishing of `(|G| : K)` and uniform
  unmasking over any finite subgroup `G ≤ Kˣ`.
* `Cslib.TreeEval.compressedProc_eq`, `Cslib.TreeEval.compressedProc_gateExtension_eq`,
  `Cslib.TreeEval.compressedProc_embed_eq`, `Cslib.TreeEval.catalyticReadCoord_eq`: packed
  `(D + 1)`-round correctness and exact full-bank catalytic coordinate extraction.
* `Cslib.TreeEval.runSignSteps_call_eq`, `Cslib.TreeEval.runSignSteps_root_eq`,
  `Cslib.TreeEval.compressedSteps_closed_form`, `Cslib.TreeEval.compressedSteps_le`,
  `Cslib.TreeEval.stack_length_runSign_le`: exact clocked iterative execution, closed-form step
  identity, and stack-height invariant.
* `Cslib.TreeEval.runBinaryCatalyticCoord_eq`,
  `Cslib.TreeEval.length_encCleanSignState_runSign_le`,
  `Cslib.TreeEval.cleanSignSpaceBound_lt_catalyticBankBits`: exact bit-for-bit restoration of
  binary catalytic memory, per-step clean-state bit bound, and coupled clean-vs-catalytic space
  compression under `m = d * r * (s - 1) + 1` and `k = Nat.clog 2 (m + 1)`.

## References

* [J. Cook and I. Mertz, *Trading Time and Space in Catalytic Branching Programs*][CookMertz2022]
* [J. Cook and I. Mertz, *Tree Evaluation is in Space O(log n · log log n)*][CookMertz2024]
* [O. Goldreich, *On the Cook–Mertz Tree Evaluation procedure*][Goldreich2024TreeEval]
* [R. Williams, *Simulating Time With Square-Root Space*][Williams2025]
* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.TreeEval

open MvPolynomial

/-! ### Section 1: `(D + 1)`-node Lagrange and finite-subgroup unmasking -/

section Unmasking

variable {K ι : Type*} [Field K]

/-- Compressed `(D + 1)`-point unmasking for packed Cook–Mertz gate extensions
(`Ary.Packed.gateExtension`). -/
theorem sum_lagrangeZeroWeight_gateExtension {H : Type*} [Fintype H] [DecidableEq H]
    {b d r m : ℕ} (α : Fin m ↪ Kˣ) (emb : H ↪ K)
    (encode : (Fin b → Bool) → Fin r → H)
    (decode : (Fin r → H) → Fin b → Bool) (hdecode : Function.LeftInverse decode encode)
    (hD : d * r * (Fintype.card H - 1) < m)
    (f : Ary.Gate d b) (v : Fin d → Fin b → Bool) (τ : Fin d → Fin r → K) (i : Fin r) :
    ∑ s : Fin m, lagrangeZeroWeight α s *
      Ary.Packed.gateExtension emb encode decode f
        (fun j k => (α s : K) * τ j k + emb (encode (v j) k)) i =
      emb (encode (f v) i) := by
  have hsum := sum_lagrangeZeroWeight_lowDegreeExtension α emb
    (fun z : Fin (d * r) → H =>
      emb (encode (f fun j => decode (Cslib.BitString.blocksEquiv z j)) i))
    hD (Cslib.BitString.blocksEquiv.symm τ)
    (Cslib.BitString.blocksEquiv.symm fun j => encode (v j))
  change (∑ s : Fin m, lagrangeZeroWeight α s *
    Code.lowDegreeExtension emb
      (fun z => emb (encode (f fun j => decode (Cslib.BitString.blocksEquiv z j)) i))
      (fun p => (α s : K) * Cslib.BitString.blocksEquiv.symm τ p +
        emb (Cslib.BitString.blocksEquiv.symm (fun j => encode (v j)) p))) = _
  rw [hsum]
  simp only [Equiv.apply_symm_apply]
  exact congrArg (fun w => emb (encode (f w) i)) (funext fun j => hdecode (v j))

/-- **Every finite subgroup of `Kˣ` has cardinality invertible in `K`.** In characteristic `p > 0`,
no element of `Kˣ` can have multiplicative order `p` because `(x - 1)^p = x^p - 1`, so `p` never
divides `Fintype.card G`. -/
theorem card_subgroup_units_ne_zero (G : Subgroup Kˣ) [Fintype G] :
    (Fintype.card G : K) ≠ 0 := by
  obtain ⟨p, hchar⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · intro hzero
    have hdvd : p ∣ Fintype.card G := (CharP.cast_eq_zero_iff K p (Fintype.card G)).mp hzero
    obtain ⟨q, hq⟩ := hdvd
    have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
      rw [hq0, mul_zero] at hq
      omega
    obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    rw [Nat.card_eq_fintype_card] at hγ
    let g : G := γ ^ q
    have hg_pow : g ^ p = 1 := by
      dsimp only [g]
      rw [← pow_mul, mul_comm, ← hq, ← hγ, pow_orderOf_eq_one]
    have hg_ne_one : g ≠ 1 := by
      intro hg1
      have hle : orderOf γ ≤ q := orderOf_le_of_pow_eq_one hq_pos hg1
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith [hγ]
    have hval_pow : (((g.val : Kˣ) : K) - 1) ^ p = 0 := by
      have : Fact p.Prime := ⟨hp⟩
      rw [sub_pow_char, one_pow]
      have hgp : ((g.val : Kˣ) : K) ^ p = 1 := by
        have h1 : ((g ^ p : G).val : Kˣ) = 1 := by
          rw [hg_pow]
          rfl
        have h2 : (((g ^ p : G).val : Kˣ) : K) = 1 := by
          rw [h1]
          rfl
        simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val] using h2
      rw [hgp, sub_self]
    have hval_eq : ((g.val : Kˣ) : K) = 1 :=
      sub_eq_zero.mp ((pow_eq_zero_iff hp.ne_zero).mp hval_pow)
    exact hg_ne_one (Subtype.ext (Units.ext hval_eq))
  · have : CharZero K := CharP.charP_to_charZero K
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Nonconstant power sums below `Fintype.card G` vanish over any finite subgroup `G ≤ Kˣ`. -/
theorem sum_subgroup_pow_eq_zero (G : Subgroup Kˣ) [Fintype G] {k : ℕ}
    (hk0 : 0 < k) (hk : k < Fintype.card G) :
    ∑ g : G, ((g.val : Kˣ) : K) ^ k = 0 := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  rw [Nat.card_eq_fintype_card] at hγ
  have hγk_ne : γ ^ k ≠ 1 := fun h1 => by
    have hle := orderOf_le_of_pow_eq_one hk0 h1
    omega
  have hc_ne : ((γ.val : Kˣ) : K) ^ k - 1 ≠ 0 := by
    refine sub_ne_zero.mpr fun hc1 => hγk_ne (Subtype.ext (Units.ext ?_))
    simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one,
      Units.val_one] using hc1
  set S : K := ∑ g : G, ((g.val : Kˣ) : K) ^ k
  have hshift : (((γ.val : Kˣ) : K) ^ k) * S = S := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun g => ?_
    change ((γ.val : Kˣ) : K) ^ k * ((g.val : Kˣ) : K) ^ k =
      (((γ * g : G).val : Kˣ) : K) ^ k
    simp only [Subgroup.coe_mul, Units.val_mul, mul_pow]
  have hdiff : ((((γ.val : Kˣ) : K) ^ k) - 1) * S = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left hc_ne

/-- **Subgroup / root-of-unity uniform unmasking** [CookMertz2024].
For any finite subgroup `G ≤ Kˣ` and any polynomial `p` of total degree `< Fintype.card G`,
averaging `p(g • τ + x)` uniformly over `G` recovers `p(x)`. -/
theorem sum_subgroup_eval_mul_add (G : Subgroup Kˣ) [Fintype G]
    {p : MvPolynomial ι K} (hp : p.totalDegree < Fintype.card G) (τ x : ι → K) :
    (Fintype.card G : K)⁻¹ *
      ∑ g : G, MvPolynomial.eval (fun i => ((g.val : Kˣ) : K) * τ i + x i) p =
      MvPolynomial.eval x p := by
  set qpoly : Polynomial K := p.eval₂ Polynomial.C
    (fun i => Polynomial.C (τ i) * Polynomial.X + Polynomial.C (x i))
  have hdeg : qpoly.natDegree < Fintype.card G :=
    (Cslib.ForMathlib.FiniteField.natDegree_eval₂_line_le p τ x).trans_lt hp
  have hsum : ∑ g : G, qpoly.eval ((g.val : Kˣ) : K) = (Fintype.card G : K) * qpoly.eval 0 := by
    rw [Polynomial.eval_eq_sum_range' hdeg]
    simp_rw [Polynomial.eval_eq_sum_range' hdeg]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
    · rw [sum_subgroup_pow_eq_zero G (Nat.pos_of_ne_zero hk0) (Finset.mem_range.mp hk),
        zero_pow hk0, mul_zero, mul_zero]
  have hgeval (g : G) :
      MvPolynomial.eval (fun i => ((g.val : Kˣ) : K) * τ i + x i) p =
        qpoly.eval ((g.val : Kˣ) : K) :=
    (Cslib.ForMathlib.FiniteField.eval_eval₂_line p τ x ((g.val : Kˣ) : K)).symm
  have hg0 : qpoly.eval 0 = MvPolynomial.eval x p := by
    simpa only [zero_mul, zero_add] using Cslib.ForMathlib.FiniteField.eval_eval₂_line p τ x 0
  simp_rw [hgeval]
  rw [hsum, hg0, inv_mul_cancel_left₀ (card_subgroup_units_ne_zero G)]

end Unmasking

/-! ### Section 2: Compressed `(D + 1)`-round register reuse and full-bank extraction -/

section CompressedProc

variable {K : Type*} [Field K] {d b r m : ℕ}

/-- Add `w` times the gate extension `E f` at the child registers `Ary.reg t j` to register `t`. -/
@[expose] def weightedGateUpdate
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (f : Ary.Gate d b) (w : K) (t : Fin (d + 1))
    (S : Ary.State K d r) : Ary.State K d r :=
  Function.update S t fun i => S t i + w * E f (fun j => S (Ary.reg t j)) i

/-- One round of the `(D + 1)`-point Cook–Mertz procedure at unit node `α s`, weighted by
`c * lagrangeZeroWeight α s`. -/
@[expose] noncomputable def weightedGateRound (α : Fin m ↪ Kˣ)
    (p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (f : Ary.Gate d b) (c : K) (t : Fin (d + 1)) (s : Fin m)
    (S : Ary.State K d r) : Ary.State K d r :=
  let u := α s
  let S := (List.finRange d).foldl
    (fun S j => p j 1 (Ary.reg t j) (Ary.scale (Ary.reg t j) (u : K) S)) S
  let S := weightedGateUpdate E f (c * lagrangeZeroWeight α s) t S
  (List.finRange d).foldl
    (fun S j => Ary.scale (Ary.reg t j) ((u⁻¹ : Kˣ) : K) (p j (-1) (Ary.reg t j) S)) S

/-- **Compressed `(D + 1)`-round Cook–Mertz procedure** on `Ary.Tree d b h`, iterating only over
the `m` interpolation nodes `α : Fin m ↪ Kˣ`. -/
@[expose] noncomputable def compressedProc (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K) :
    {h : ℕ} → Ary.Tree d b h → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r
  | _, .leaf v, c, t, S => Function.update S t (S t + c • e v)
  | _, .node f ch, c, t, S =>
      (List.finRange m).foldl
        (fun S s => weightedGateRound α (fun j => compressedProc α e E (ch j)) E f c t s S) S

private theorem ary_reg_ne (t : Fin (d + 1)) (j : Fin d) : Ary.reg t j ≠ t := by
  simp only [Ary.reg, ne_eq, add_eq_left, Fin.succ_ne_zero, not_false_eq_true]

private theorem ary_reg_injective (t : Fin (d + 1)) : Function.Injective (Ary.reg t) := by
  intro j₁ j₂ h
  simp only [Ary.reg, add_right_inj, Fin.succ_inj] at h
  exact h

omit [Field K] in
private theorem foldl_reg_update
    (op : Fin d → (Fin r → K) → Fin r → K)
    (stepFn : Ary.State K d r → Fin d → Ary.State K d r)
    (t : Fin (d + 1))
    (hstep : ∀ S j, stepFn S j = Function.update S (Ary.reg t j) (op j (S (Ary.reg t j))))
    (l : List (Fin d)) (hl : l.Nodup) (S : Ary.State K d r) (rIdx : Fin (d + 1)) :
    (l.foldl stepFn S) rIdx =
      if hr : ∃ j ∈ l, Ary.reg t j = rIdx then
        op hr.choose (S rIdx)
      else S rIdx := by
  induction l generalizing S with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, ↓reduceDIte]
  | cons j js ih =>
    obtain ⟨hj_nin, hjs_nd⟩ := List.nodup_cons.mp hl
    rw [List.foldl_cons, ih hjs_nd, hstep]
    by_cases hjs_ex : ∃ j' ∈ js, Ary.reg t j' = rIdx
    · have hex : ∃ k ∈ j :: js, Ary.reg t k = rIdx := by
        obtain ⟨j', hj'm, hj'eq⟩ := hjs_ex
        exact ⟨j', List.mem_cons_of_mem j hj'm, hj'eq⟩
      simp only [hjs_ex, hex, ↓reduceDIte]
      have hne_j : rIdx ≠ Ary.reg t j := fun h => by
        obtain ⟨j', hj'm, hj'eq⟩ := hjs_ex
        exact hj_nin (ary_reg_injective t (hj'eq.trans h) ▸ hj'm)
      have hchoose_eq : hex.choose = hjs_ex.choose :=
        ary_reg_injective t (hex.choose_spec.right.trans hjs_ex.choose_spec.right.symm)
      rw [Function.update_of_ne hne_j, hchoose_eq]
    · simp only [hjs_ex, ↓reduceDIte]
      by_cases hjeq : Ary.reg t j = rIdx
      · subst rIdx
        have hex : ∃ k ∈ j :: js, Ary.reg t k = Ary.reg t j := ⟨j, List.mem_cons_self, rfl⟩
        simp only [hex, ↓reduceDIte, Function.update_self]
        have hchoose_eq : hex.choose = j := ary_reg_injective t hex.choose_spec.right
        rw [hchoose_eq]
      · have hn : ¬ ∃ k ∈ j :: js, Ary.reg t k = rIdx := by
          rintro ⟨k, hk, hkeq⟩
          rcases List.mem_cons.mp hk with rfl | hkm
          · exact hjeq hkeq
          · exact hjs_ex ⟨k, hkm, hkeq⟩
        simp only [hn, ↓reduceDIte, Function.update_of_ne (Ne.symm hjeq)]

private theorem not_exists_ary_reg_eq_self (t : Fin (d + 1)) :
    ¬ ∃ j' ∈ List.finRange d, Ary.reg t j' = t := by
  rintro ⟨j', _, hj'⟩
  exact ary_reg_ne t j' hj'

private theorem foldl_reg_fwd_apply
    {p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r}
    {v : Fin d → Fin r → K}
    (hp : ∀ j c t S, p j c t S = Function.update S t (S t + c • v j))
    (u : Kˣ) (t : Fin (d + 1)) (S : Ary.State K d r) (r' : Fin (d + 1)) :
    ((List.finRange d).foldl
        (fun S' j => p j 1 (Ary.reg t j) (Ary.scale (Ary.reg t j) (u : K) S')) S) r' =
      if hr : ∃ j' ∈ List.finRange d, Ary.reg t j' = r' then
        (u : K) • S r' + v hr.choose
      else S r' :=
  foldl_reg_update (fun j x => (u : K) • x + v j)
    (fun S' j => p j 1 (Ary.reg t j) (Ary.scale (Ary.reg t j) (u : K) S')) t
    (fun S' j' => by
      simp only [hp, Ary.scale, Function.update_self, one_smul, Function.update_idem])
    (List.finRange d) (List.nodup_finRange d) S r'

private theorem weightedGateRound_eq_of_child
    (α : Fin m ↪ Kˣ)
    {p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r}
    {v : Fin d → Fin r → K}
    (hp : ∀ j c t S, p j c t S = Function.update S t (S t + c • v j))
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (f : Ary.Gate d b) (c : K) (t : Fin (d + 1)) (s : Fin m) (S : Ary.State K d r) :
    weightedGateRound α p E f c t s S = Function.update S t fun i =>
      S t i + c * (lagrangeZeroWeight α s *
        E f (fun j k => (α s : K) * S (Ary.reg t j) k + v j k) i) := by
  set u := α s
  set S_fwd := (List.finRange d).foldl
    (fun S' j => p j 1 (Ary.reg t j) (Ary.scale (Ary.reg t j) (u : K) S')) S
  have hSfwd_child (j : Fin d) : S_fwd (Ary.reg t j) = (u : K) • S (Ary.reg t j) + v j := by
    have hex : ∃ j' ∈ List.finRange d, Ary.reg t j' = Ary.reg t j :=
      ⟨j, List.mem_finRange j, rfl⟩
    have hch : hex.choose = j := ary_reg_injective t hex.choose_spec.right
    simpa only [hex, ↓reduceDIte, hch] using foldl_reg_fwd_apply hp u t S (Ary.reg t j)
  have hSfwd_t : S_fwd t = S t := by
    simpa only [not_exists_ary_reg_eq_self t, ↓reduceDIte] using foldl_reg_fwd_apply hp u t S t
  set S_mid := weightedGateUpdate E f (c * lagrangeZeroWeight α s) t S_fwd
  funext rIdx i
  have hbwd := foldl_reg_update (fun j x => ((u⁻¹ : Kˣ) : K) • (x + (-1 : K) • v j))
    (fun S' j => Ary.scale (Ary.reg t j) ((u⁻¹ : Kˣ) : K) (p j (-1) (Ary.reg t j) S')) t
    (fun S' j' => by
      simp only [hp, Ary.scale, Function.update_self, Function.update_idem])
    (List.finRange d) (List.nodup_finRange d) S_mid rIdx
  change ((List.finRange d).foldl
    (fun S' j => Ary.scale (Ary.reg t j) ((u⁻¹ : Kˣ) : K) (p j (-1) (Ary.reg t j) S')) S_mid)
      rIdx i = _
  rw [hbwd]
  rcases eq_or_ne rIdx t with rfl | hr
  · simp only [not_exists_ary_reg_eq_self rIdx, ↓reduceDIte, S_mid, weightedGateUpdate,
      Function.update_self, hSfwd_t, hSfwd_child]
    have harg : (fun j : Fin d => (u : K) • S (Ary.reg rIdx j) + v j) =
        (fun j k => (u : K) * S (Ary.reg rIdx j) k + v j k) := rfl
    rw [harg, mul_assoc]
  · rw [Function.update_of_ne hr]
    have hmid_r : S_mid rIdx = S_fwd rIdx := by
      simp only [S_mid, weightedGateUpdate, Function.update_of_ne hr]
    by_cases hex : ∃ j' ∈ List.finRange d, Ary.reg t j' = rIdx
    · simp only [hex, ↓reduceDIte]
      set j := hex.choose
      rw [hmid_r, ← hex.choose_spec.right, hSfwd_child j]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have huinv : ((u⁻¹ : Kˣ) : K) * (u : K) = 1 := Units.inv_mul u
      calc ((u⁻¹ : Kˣ) : K) * ((u : K) * S (Ary.reg t j) i + v j i + -1 * v j i)
          = (((u⁻¹ : Kˣ) : K) * (u : K)) * S (Ary.reg t j) i := by ring
        _ = S (Ary.reg t j) i := by rw [huinv, one_mul]
    · simp only [hex, ↓reduceDIte]
      have hf' : S_fwd rIdx = S rIdx := by
        simpa only [hex, ↓reduceDIte] using foldl_reg_fwd_apply hp u t S rIdx
      rw [hmid_r, hf']

private theorem foldl_weightedGateRound_eq
    (α : Fin m ↪ Kˣ)
    {p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r}
    {v : Fin d → Fin r → K}
    (hp : ∀ j c t S, p j c t S = Function.update S t (S t + c • v j))
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (f : Ary.Gate d b) (c : K) (t : Fin (d + 1)) (ss : List (Fin m)) (S : Ary.State K d r) :
    ss.foldl (fun S s => weightedGateRound α p E f c t s S) S =
      Function.update S t fun i => S t i + c *
        (ss.map fun s => lagrangeZeroWeight α s *
          E f (fun j k => (α s : K) * S (Ary.reg t j) k + v j k) i).sum := by
  induction ss generalizing S with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, mul_zero, add_zero,
      Function.update_eq_self]
  | cons s ss ih =>
    rw [List.foldl_cons, weightedGateRound_eq_of_child α hp, ih,
      Function.update_idem, Function.update_self]
    congr 1
    funext i
    have hreg (j : Fin d) :
        Function.update S t (fun i' => S t i' + c * (lagrangeZeroWeight α s *
          E f (fun j' k => (α s : K) * S (Ary.reg t j') k + v j' k) i')) (Ary.reg t j) =
        S (Ary.reg t j) :=
      Function.update_of_ne (ary_reg_ne t j) _ _
    simp only [hreg, List.map_cons, List.sum_cons]
    ring

/-- **Correctness of `compressedProc` from weighted unmasking.** For any initial catalytic register
bank `S`, `compressedProc` adds `c • e T.eval` to register `t` and restores all other `d`
registers. -/
theorem compressedProc_eq (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (hE : ∀ (f : Ary.Gate d b) (v : Fin d → Fin b → Bool) (τ : Fin d → Fin r → K) (i : Fin r),
      ∑ s : Fin m, lagrangeZeroWeight α s *
        E f (fun j k => (α s : K) * τ j k + e (v j) k) i = e (f v) i)
    {h : ℕ} (T : Ary.Tree d b h) (c : K) (t : Fin (d + 1)) (S : Ary.State K d r) :
    compressedProc α e E T c t S = Function.update S t (S t + c • e T.eval) := by
  induction T generalizing c t S with
  | leaf v => rfl
  | node f ch ih =>
    rw [compressedProc, foldl_weightedGateRound_eq α (v := fun j => e (ch j).eval) (fun j => ih j)]
    congr 1
    funext i
    rw [← Fin.sum_univ_def, hE, Ary.Tree.eval_node]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Packed `(D + 1)`-round Cook–Mertz register reuse.** Over any field `K` (finite or infinite,
arbitrary characteristic), `m` distinct unit nodes suffice whenever
`d * r * (Fintype.card H - 1) < m`. -/
theorem compressedProc_gateExtension_eq {H : Type*} [Fintype H] [DecidableEq H]
    (α : Fin m ↪ Kˣ) (emb : H ↪ K)
    (encode : (Fin b → Bool) → Fin r → H)
    (decode : (Fin r → H) → Fin b → Bool) (hdecode : Function.LeftInverse decode encode)
    (hD : d * r * (Fintype.card H - 1) < m)
    {h : ℕ} (T : Ary.Tree d b h) (c : K) (t : Fin (d + 1)) (S : Ary.State K d r) :
    compressedProc α (fun v i => emb (encode v i))
      (Ary.Packed.gateExtension emb encode decode) T c t S =
      Function.update S t (S t + c • fun i => emb (encode T.eval i)) :=
  compressedProc_eq α _ _
    (sum_lagrangeZeroWeight_gateExtension α emb encode decode hdecode hD) T c t S

/-- Specialization to 1-bit multilinear extensions (`d * b < m`, so `m = d * b + 1` suffices). -/
theorem compressedProc_embed_eq (α : Fin m ↪ Kˣ) (hD : d * b < m)
    {h : ℕ} (T : Ary.Tree d b h) (c : K) (t : Fin (d + 1)) (S : Ary.State K d b) :
    compressedProc α TreeEval.embed
      (fun f x i => MvPolynomial.eval (fun q => x q.fst q.snd) (Ary.gatePoly f i)) T c t S =
      Function.update S t (S t + c • TreeEval.embed T.eval) := by
  refine compressedProc_eq α _ _ (fun f v τ i => ?_) T c t S
  have hdeg : (Ary.gatePoly (K := K) f i).totalDegree < m :=
    (Cslib.BitString.totalDegree_multilinearExtension_le _).trans_lt
      (by simpa only [Fintype.card_prod, Fintype.card_fin] using hD)
  have hsum := sum_lagrangeZeroWeight_eval_mul_add α hdeg
    (fun q : Fin d × Fin b => τ q.fst q.snd)
    (fun q : Fin d × Fin b => Cslib.BitString.bitVal K (v q.fst q.snd))
  simpa only [Ary.gatePoly, Cslib.BitString.eval_multilinearExtension, TreeEval.embed] using hsum

/-- Joint state pairing a borrowed catalytic register bank `bank : Ary.State K d r` with a single
clean scalar accumulator `acc : K`. -/
structure CatalyticScalarState (K : Type*) (d r : ℕ) where
  /-- Borrowed `(d + 1) × r` catalytic register bank with arbitrary initial contents. -/
  bank : Ary.State K d r
  /-- Single clean scalar accumulator. -/
  acc : K

/-- **Full-bank two-pass catalytic coordinate extractor.** All `d + 1` registers (including target
`t`) reside in borrowed catalytic memory; a single clean scalar `st.acc` subtracts `st.bank t coord`
before the `+1` pass, adds `S₁ t coord` after the `+1` pass, and runs the `-1` pass to restore all
`d + 1` registers identically. -/
@[expose] noncomputable def catalyticReadCoord (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    {h : ℕ} (T : Ary.Tree d b h) (t : Fin (d + 1)) (coord : Fin r)
    (st : CatalyticScalarState K d r) : CatalyticScalarState K d r :=
  let acc₁ := st.acc - st.bank t coord
  let S₁ := compressedProc α e E T 1 t st.bank
  let acc₂ := acc₁ + S₁ t coord
  let S₂ := compressedProc α e E T (-1) t S₁
  ⟨S₂, acc₂⟩

/-- **Exact full-bank catalytic restoration and coordinate readout.** Every register of `st.bank`
(including `t`) is restored identically, while `st.acc` gains `e T.eval coord`. -/
theorem catalyticReadCoord_eq (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (hE : ∀ (f : Ary.Gate d b) (v : Fin d → Fin b → Bool) (τ : Fin d → Fin r → K) (i : Fin r),
      ∑ s : Fin m, lagrangeZeroWeight α s *
        E f (fun j k => (α s : K) * τ j k + e (v j) k) i = e (f v) i)
    {h : ℕ} (T : Ary.Tree d b h) (t : Fin (d + 1)) (coord : Fin r)
    (st : CatalyticScalarState K d r) :
    catalyticReadCoord α e E T t coord st = ⟨st.bank, st.acc + e T.eval coord⟩ := by
  simp only [catalyticReadCoord, compressedProc_eq α e E hE]
  congr 1
  · funext rIdx i
    rcases eq_or_ne rIdx t with rfl | hr
    · simp only [Function.update_self, one_smul, neg_smul, add_neg_cancel_right]
    · simp only [Function.update_of_ne hr]
  · simp only [Function.update_self, Pi.add_apply, one_smul]
    ring

end CompressedProc

/-! ### Section 3: Field-free `1`-bit-sign iterative stack machine & exact step count -/

section SignController

/-- Sign coefficient `false ↦ 1`, `true ↦ -1` in any ring `R`. -/
@[expose] def signCoeff (R : Type*) [Ring R] (neg : Bool) : R :=
  if neg then -1 else 1

@[simp] theorem signCoeff_false (R : Type*) [Ring R] : signCoeff R false = 1 := rfl
@[simp] theorem signCoeff_true (R : Type*) [Ring R] : signCoeff R true = -1 := rfl

/-- Field-free stack frame for `(D + 1)`-round Cook–Mertz: stores a `1`-bit `neg` flag in place of
`coeff : K`, using `O(log m + log d)` bits per frame (logarithmic in `d * r * (|H_alph| - 1)` when
coupled via `m`). -/
structure SignFrame (d m : ℕ) where
  /-- Current unit-node round index in `0, …, m - 1`. -/
  round : Fin m
  /-- Child index currently being evaluated or returning. -/
  child : Fin d
  /-- `false` during forward `+1` child calls; `true` during undo `-1` child calls. -/
  undo : Bool
  /-- `false` when the suspended call adds `+e(T.eval)`; `true` when it adds `-e(T.eval)`. -/
  neg : Bool
  /-- Target register of the suspended call. -/
  target : Fin (d + 1)
  deriving DecidableEq

/-- Field-free call/return mode for the sign-compressed Cook–Mertz controller. -/
inductive SignMode (d : ℕ) where
  /-- Evaluate the current subtree into `target` with sign `signCoeff K neg`. -/
  | call (neg : Bool) (target : Fin (d + 1))
  /-- Return to the innermost suspended `SignFrame`, or halt when the stack is empty. -/
  | ret
  deriving DecidableEq

/-- Complete state of the sign-compressed `(D + 1)`-round iterative Cook–Mertz machine. -/
structure SignCfg (K : Type*) (d r m : ℕ) where
  /-- Shared `(d + 1) × r` register bank. -/
  regs : Ary.State K d r
  /-- Suspended field-free control frames, innermost first. -/
  stack : List (SignFrame d m)
  /-- Current call or return mode. -/
  mode : SignMode d
  deriving DecidableEq

/-- Root-to-current-node path read directly from the suspended `SignFrame` stack. -/
@[expose] def signPath {d m : ℕ} (st : List (SignFrame d m)) : List (Fin d) :=
  st.reverse.map SignFrame.child

@[simp] theorem signPath_nil {d m : ℕ} : signPath ([] : List (SignFrame d m)) = [] := rfl

@[simp] theorem signPath_cons {d m : ℕ} (fr : SignFrame d m) (st : List (SignFrame d m)) :
    signPath (fr :: st) = signPath st ++ [fr.child] := by
  simp only [signPath, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]

@[simp] theorem length_signPath {d m : ℕ} (st : List (SignFrame d m)) :
    (signPath st).length = st.length := by
  simp only [signPath, List.length_map, List.length_reverse]

/-- Begin round `s : Fin m` at an internal node by scaling child `0`'s register and calling child
`0` with `+1` (`neg = false`). -/
@[expose] def beginSignRound {K : Type*} [Field K] {d r m : ℕ} (hd : 0 < d)
    (α : Fin m ↪ Kˣ) (s : Fin m) (neg : Bool) (t : Fin (d + 1))
    (S : Ary.State K d r) (st : List (SignFrame d m)) : SignCfg K d r m :=
  ⟨Ary.scale (Ary.reg t ⟨0, hd⟩) (α s : K) S,
    ⟨s, ⟨0, hd⟩, false, neg, t⟩ :: st,
    .call false (Ary.reg t ⟨0, hd⟩)⟩

/-- One deterministic control step of the `(D + 1)`-round sign-compressed Cook–Mertz machine. -/
@[expose] noncomputable def signStep {K : Type*} [Field K] {d b r m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (read : List (Fin d) → Ary.Tree.Node d b) (q : SignCfg K d r m) : SignCfg K d r m :=
  match q.mode with
  | .call neg t =>
      match read (signPath q.stack) with
      | .leaf v => ⟨Function.update q.regs t (q.regs t + signCoeff K neg • e v), q.stack, .ret⟩
      | .gate _ => beginSignRound hd α ⟨0, hm⟩ neg t q.regs q.stack
      | .none => ⟨q.regs, q.stack, .ret⟩
  | .ret =>
      match q.stack with
      | [] => q
      | fr :: st =>
          if fr.undo then
            let S' := Ary.scale (Ary.reg fr.target fr.child) (((α fr.round)⁻¹ : Kˣ) : K) q.regs
            if hj : fr.child.val + 1 < d then
              ⟨S', { fr with child := ⟨fr.child.val + 1, hj⟩ } :: st,
                .call true (Ary.reg fr.target ⟨fr.child.val + 1, hj⟩)⟩
            else if hr : fr.round.val + 1 < m then
              beginSignRound hd α ⟨fr.round.val + 1, hr⟩ fr.neg fr.target S' st
            else
              ⟨S', st, .ret⟩
          else
            if hj : fr.child.val + 1 < d then
              let nextC : Fin d := ⟨fr.child.val + 1, hj⟩
              ⟨Ary.scale (Ary.reg fr.target nextC) (α fr.round : K) q.regs,
                { fr with child := nextC } :: st,
                .call false (Ary.reg fr.target nextC)⟩
            else
              let w := signCoeff K fr.neg * lagrangeZeroWeight α fr.round
              let S' := match read (signPath st) with
                | .gate f => weightedGateUpdate E f w fr.target q.regs
                | _ => q.regs
              ⟨S', { fr with child := ⟨0, hd⟩, undo := true } :: st,
                .call true (Ary.reg fr.target ⟨0, hd⟩)⟩

/-- Exact deterministic step count executed by `signStep` on a height-`h` `d`-ary tree with `m`
unit interpolation rounds per gate. -/
@[expose] def compressedSteps (d m : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => 1 + 2 * d * m * (compressedSteps d m h + 1)

@[simp] theorem compressedSteps_zero (d m : ℕ) : compressedSteps d m 0 = 1 := rfl

theorem compressedSteps_succ (d m h : ℕ) :
    compressedSteps d m (h + 1) = 1 + 2 * d * m * (compressedSteps d m h + 1) := rfl

/-- **Exact closed-form algebraic identity for `compressedSteps`.** -/
theorem compressedSteps_closed_form {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (h : ℕ) :
    (2 * d * m - 1) * compressedSteps d m h + (2 * d * m + 1) =
      2 * (2 * d * m) ^ (h + 1) := by
  have hR : 2 ≤ 2 * d * m := by nlinarith
  induction h with
  | zero =>
    rw [compressedSteps_zero, pow_one]
    omega
  | succ h ih =>
    rw [compressedSteps_succ, pow_succ']
    set R := 2 * d * m
    have hR1 : 1 ≤ R := by omega
    zify [hR1] at ih ⊢
    linear_combination R * ih

/-- Explicit geometric upper bound `compressedSteps d m h ≤ 4 * (2 * d * m) ^ h`. -/
theorem compressedSteps_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (h : ℕ) :
    compressedSteps d m h ≤ 4 * (2 * d * m) ^ h := by
  have hcf := compressedSteps_closed_form hd hm h
  set R := 2 * d * m
  have hR : 2 ≤ R := by
    dsimp only [R]
    nlinarith
  have hpos : 0 < R - 1 := by omega
  rw [pow_succ'] at hcf
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have h2R : 2 * R ≤ 4 * (R - 1) := by omega
  have hmul := Nat.mul_le_mul_right (R ^ h) h2R
  nlinarith

private theorem foldl_finRange_take_succ {d : ℕ} {β : Type*}
    (step : β → Fin d → β) (init : β) {j : ℕ} (hj : j < d) :
    ((List.finRange d).take (j + 1)).foldl step init =
      step (((List.finRange d).take j).foldl step init) ⟨j, hj⟩ := by
  have hj' : j < (List.finRange d).length := by simpa only [List.length_finRange] using hj
  rw [List.take_succ_eq_append_getElem hj', List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getElem_finRange]
  rfl

private theorem signStep_run_childLoop {K : Type*} [Field K] {d b r m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (read : List (Fin d) → Ary.Tree.Node d b)
    (p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r)
    (st : List (SignFrame d m)) (N : ℕ) (s : Fin m) (undo neg : Bool) (t : Fin (d + 1))
    (hp : ∀ (fr : SignFrame d m) (neg' : Bool) (t' : Fin (d + 1)) (S : Ary.State K d r),
      (signStep hd hm α e E read)^[N] ⟨S, fr :: st, .call neg' t'⟩ =
        ⟨p fr.child (signCoeff K neg') t' S, fr :: st, .ret⟩)
    (preCall : Fin d → Ary.State K d r)
    (hstep : ∀ (j : ℕ) (hj : j + 1 < d),
      signStep hd hm α e E read
        ⟨p ⟨j, Nat.lt_of_succ_lt hj⟩ (signCoeff K undo) (Ary.reg t ⟨j, Nat.lt_of_succ_lt hj⟩)
            (preCall ⟨j, Nat.lt_of_succ_lt hj⟩),
          ⟨s, ⟨j, Nat.lt_of_succ_lt hj⟩, undo, neg, t⟩ :: st, .ret⟩ =
        ⟨preCall ⟨j + 1, hj⟩, ⟨s, ⟨j + 1, hj⟩, undo, neg, t⟩ :: st,
          .call undo (Ary.reg t ⟨j + 1, hj⟩)⟩)
    (j : ℕ) (hj : j < d) :
    (signStep hd hm α e E read)^[j * (N + 1) + N]
      ⟨preCall ⟨0, hd⟩, ⟨s, ⟨0, hd⟩, undo, neg, t⟩ :: st, .call undo (Ary.reg t ⟨0, hd⟩)⟩ =
      ⟨p ⟨j, hj⟩ (signCoeff K undo) (Ary.reg t ⟨j, hj⟩) (preCall ⟨j, hj⟩),
        ⟨s, ⟨j, hj⟩, undo, neg, t⟩ :: st, .ret⟩ := by
  induction j with
  | zero =>
    simpa only [Nat.zero_mul, Nat.zero_add] using
      hp ⟨s, ⟨0, hd⟩, undo, neg, t⟩ undo (Ary.reg t ⟨0, hd⟩) (preCall ⟨0, hd⟩)
  | succ j ih =>
    have hcnt : (j + 1) * (N + 1) + N = N + (1 + (j * (N + 1) + N)) := by ring
    rw [hcnt, Function.iterate_add_apply, Function.iterate_add_apply,
      ih (Nat.lt_of_succ_lt hj), Function.iterate_one, hstep j hj, hp]

private theorem signStep_run_round {K : Type*} [Field K] {d b r m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (read : List (Fin d) → Ary.Tree.Node d b)
    (p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r)
    (f : Ary.Gate d b) (st : List (SignFrame d m)) (neg : Bool) (t : Fin (d + 1))
    (N : ℕ) (s : Fin m)
    (hgate : read (signPath st) = .gate f)
    (hp : ∀ (fr : SignFrame d m) (neg' : Bool) (t' : Fin (d + 1)) (S : Ary.State K d r),
      (signStep hd hm α e E read)^[N] ⟨S, fr :: st, .call neg' t'⟩ =
        ⟨p fr.child (signCoeff K neg') t' S, fr :: st, .ret⟩)
    (S : Ary.State K d r) :
    (signStep hd hm α e E read)^[2 * d * (N + 1)] (beginSignRound hd α s neg t S st) =
      if hr : s.val + 1 < m then
        beginSignRound hd α ⟨s.val + 1, hr⟩ neg t
          (weightedGateRound α p E f (signCoeff K neg) t s S) st
      else
        ⟨weightedGateRound α p E f (signCoeff K neg) t s S, st, .ret⟩ := by
  set stepFn := signStep hd hm α e E read
  set u := α s
  let fStep : Ary.State K d r → Fin d → Ary.State K d r :=
    fun S' j' => p j' 1 (Ary.reg t j') (Ary.scale (Ary.reg t j') (u : K) S')
  let F (j : ℕ) := ((List.finRange d).take j).foldl fStep S
  have hfwd := signStep_run_childLoop hd hm α e E read p st N s false neg t hp
    (fun j => Ary.scale (Ary.reg t j) (u : K) (F j.val))
    (fun j hj => by
      have hFj : F (j + 1) = fStep (F j) ⟨j, Nat.lt_of_succ_lt hj⟩ :=
        foldl_finRange_take_succ fStep S (Nat.lt_of_succ_lt hj)
      simp only [signStep, Bool.false_eq_true, ↓reduceIte, hj, ↓reduceDIte, signCoeff_false,
        hFj, fStep, u])
    (d - 1) (by omega)
  set G := weightedGateUpdate E f (signCoeff K neg * lagrangeZeroWeight α s) t (F d)
  let bStep : Ary.State K d r → Fin d → Ary.State K d r :=
    fun S' j' => Ary.scale (Ary.reg t j') ((u⁻¹ : Kˣ) : K) (p j' (-1) (Ary.reg t j') S')
  let B (j : ℕ) := ((List.finRange d).take j).foldl bStep G
  have hlastEq : d - 1 + 1 = d := by omega
  have hnotLt : ¬ (d - 1 + 1 < d) := by omega
  have hmid : stepFn^[d * (N + 1)] (beginSignRound hd α s neg t S st) =
      ⟨B 0, ⟨s, ⟨0, hd⟩, true, neg, t⟩ :: st, .call true (Ary.reg t ⟨0, hd⟩)⟩ := by
    have hcnt : d * (N + 1) = 1 + ((d - 1) * (N + 1) + N) := by
      calc d * (N + 1) = ((d - 1) + 1) * (N + 1) := by rw [hlastEq]
        _ = 1 + ((d - 1) * (N + 1) + N) := by ring
    have hFlast : F (d - 1 + 1) =
        p ⟨d - 1, by omega⟩ 1 (Ary.reg t ⟨d - 1, by omega⟩)
          (Ary.scale (Ary.reg t ⟨d - 1, by omega⟩) (u : K) (F (d - 1))) :=
      foldl_finRange_take_succ fStep S (by omega)
    rw [hcnt, Function.iterate_add_apply]
    change stepFn^[1] (stepFn^[(d - 1) * (N + 1) + N] (beginSignRound hd α s neg t S st)) = _
    rw [show beginSignRound hd α s neg t S st =
        ⟨Ary.scale (Ary.reg t ⟨0, hd⟩) (u : K) (F 0),
          ⟨s, ⟨0, hd⟩, false, neg, t⟩ :: st, .call false (Ary.reg t ⟨0, hd⟩)⟩ from rfl,
      hfwd, Function.iterate_one, signCoeff_false, ← hFlast, hlastEq]
    simp only [stepFn, signStep, Bool.false_eq_true, ↓reduceIte, hnotLt, ↓reduceDIte, hgate,
      B, List.take_zero, List.foldl_nil, G]
  have hbwd := signStep_run_childLoop hd hm α e E read p st N s true neg t hp
    (fun j => B j.val)
    (fun j hj => by
      have hBj : B (j + 1) = bStep (B j) ⟨j, Nat.lt_of_succ_lt hj⟩ :=
        foldl_finRange_take_succ bStep G (Nat.lt_of_succ_lt hj)
      simp only [signStep, ↓reduceIte, hj, ↓reduceDIte, signCoeff_true, hBj, bStep, u])
    (d - 1) (by omega)
  have hBdone : B d = weightedGateRound α p E f (signCoeff K neg) t s S := by
    dsimp only [B, bStep, G, F, fStep, weightedGateRound, u]
    rw [List.take_of_length_le (by simp only [List.length_finRange, le_refl])]
  have htot : 2 * d * (N + 1) = 1 + ((d - 1) * (N + 1) + N) + d * (N + 1) := by
    calc 2 * d * (N + 1) = d * (N + 1) + ((d - 1) + 1) * (N + 1) := by
          rw [hlastEq]
          ring
      _ = 1 + ((d - 1) * (N + 1) + N) + d * (N + 1) := by ring
  rw [htot, Function.iterate_add_apply, hmid, Function.iterate_add_apply, hbwd,
    Function.iterate_one, signCoeff_true]
  have hscaleLast : bStep (B (d - 1)) ⟨d - 1, by omega⟩ = B d :=
    (foldl_finRange_take_succ bStep G (by omega)).symm.trans (congrArg B hlastEq)
  simp only [stepFn, signStep, ↓reduceIte, hnotLt, ↓reduceDIte, u, show Ary.scale
      (Ary.reg t ⟨d - 1, by omega⟩) ((u⁻¹ : Kˣ) : K)
      (p ⟨d - 1, by omega⟩ (-1) (Ary.reg t ⟨d - 1, by omega⟩) (B (d - 1))) = B d from hscaleLast,
    hBdone]

private theorem signStep_run_rounds {K : Type*} [Field K] {d b r m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (read : List (Fin d) → Ary.Tree.Node d b)
    (p : Fin d → K → Fin (d + 1) → Ary.State K d r → Ary.State K d r)
    (f : Ary.Gate d b) (st : List (SignFrame d m)) (neg : Bool) (t : Fin (d + 1))
    (N : ℕ) (S : Ary.State K d r)
    (hgate : read (signPath st) = .gate f)
    (hp : ∀ (fr : SignFrame d m) (neg' : Bool) (t' : Fin (d + 1)) (S' : Ary.State K d r),
      (signStep hd hm α e E read)^[N] ⟨S', fr :: st, .call neg' t'⟩ =
        ⟨p fr.child (signCoeff K neg') t' S', fr :: st, .ret⟩)
    (k : ℕ) (hk : k ≤ m) :
    (signStep hd hm α e E read)^[1 + k * (2 * d * (N + 1))] ⟨S, st, .call neg t⟩ =
      let F_round := fun S' (s : Fin m) =>
        weightedGateRound α p E f (signCoeff K neg) t s S'
      if hlt : k < m then
        beginSignRound hd α ⟨k, hlt⟩ neg t (((List.finRange m).take k).foldl F_round S) st
      else
        ⟨((List.finRange m).take k).foldl F_round S, st, .ret⟩ := by
  dsimp only
  let F_round := fun S' (s : Fin m) =>
    weightedGateRound α p E f (signCoeff K neg) t s S'
  induction k with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero, Function.iterate_one, signStep, hgate,
      hm, ↓reduceDIte, List.take_zero, List.foldl_nil]
  | succ k ihk =>
    have hklt : k < m := by omega
    have hcnt : 1 + (k + 1) * (2 * d * (N + 1)) =
        2 * d * (N + 1) + (1 + k * (2 * d * (N + 1))) := by ring
    rw [hcnt, Function.iterate_add_apply, ihk (by omega)]
    simp only [hklt, ↓reduceDIte]
    rw [signStep_run_round hd hm α e E read p f st neg t N ⟨k, hklt⟩ hgate hp,
      foldl_finRange_take_succ F_round S hklt]

/-- **Exact clocked subtree specification of `signStep`.** On any subtree of height `h` agreed upon
by `read` below `signPath st`, `signStep` evaluates `compressedProc` and returns to `st` in
**exact** step count `compressedSteps d m h`. -/
theorem runSignSteps_call_eq {K : Type*} [Field K] {d b r m h : ℕ}
    (hd : 0 < d) (hm : 0 < m) (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (read : List (Fin d) → Ary.Tree.Node d b)
    (T : Ary.Tree d b h) (st : List (SignFrame d m))
    (hread : ∀ P, read (signPath st ++ P) = T.nodeAt P)
    (S : Ary.State K d r) (neg : Bool) (t : Fin (d + 1)) :
    (signStep hd hm α e E read)^[compressedSteps d m h] ⟨S, st, .call neg t⟩ =
      ⟨compressedProc α e E T (signCoeff K neg) t S, st, .ret⟩ := by
  induction T generalizing st S neg t with
  | leaf v =>
    have hv : read (signPath st) = .leaf v := by
      simpa only [List.append_nil, Ary.Tree.nodeAt_leaf_nil] using hread []
    simp only [compressedSteps_zero, Function.iterate_one, signStep, hv, compressedProc]
  | @node h' f ch ih =>
    have hgate : read (signPath st) = .gate f := by
      simpa only [List.append_nil, Ary.Tree.nodeAt_node_nil] using hread []
    have hchild : ∀ (fr : SignFrame d m) (neg' : Bool) (t' : Fin (d + 1)) (S' : Ary.State K d r),
        (signStep hd hm α e E read)^[compressedSteps d m h'] ⟨S', fr :: st, .call neg' t'⟩ =
          ⟨compressedProc α e E (ch fr.child) (signCoeff K neg') t' S', fr :: st, .ret⟩ := by
      intro fr neg' t' S'
      refine ih fr.child (fr :: st) (fun P => ?_) S' neg' t'
      simpa only [signPath_cons, List.append_assoc, List.singleton_append,
        Ary.Tree.nodeAt_node_cons] using hread (fr.child :: P)
    have hdone := signStep_run_rounds hd hm α e E read (fun j => compressedProc α e E (ch j))
      f st neg t (compressedSteps d m h') S hgate hchild m le_rfl
    have hcnt_eq : compressedSteps d m (h' + 1) =
        1 + m * (2 * d * (compressedSteps d m h' + 1)) := by
      rw [compressedSteps_succ]
      ring
    have htake_all : (List.finRange m).take m = List.finRange m :=
      List.take_of_length_le (by simp only [List.length_finRange, le_refl])
    rw [hcnt_eq]
    simpa only [lt_self_iff_false, ↓reduceDIte, htake_all, compressedProc] using hdone

/-- **Exact root termination of `signStep`.** Starting from `⟨S, [], .call neg t⟩`, `signStep`
halts at `⟨compressedProc α e E T (signCoeff K neg) t S, [], .ret⟩` in **exact** step count
`compressedSteps d m H`. -/
theorem runSignSteps_root_eq {K : Type*} [Field K] {d b r m H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (T : Ary.Tree d b H) (S : Ary.State K d r) (neg : Bool) (t : Fin (d + 1)) :
    (signStep hd hm α e E T.nodeAt)^[compressedSteps d m H] ⟨S, [], .call neg t⟩ =
      ⟨compressedProc α e E T (signCoeff K neg) t S, [], .ret⟩ :=
  runSignSteps_call_eq hd hm α e E T.nodeAt T [] (fun _ => rfl) S neg t

/-- One step of `signStep` preserves the stack-depth bound `q.stack.length ≤ H`. -/
theorem stack_length_signStep_le {K : Type*} [Field K] {d b r m H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (T : Ary.Tree d b H) {q : SignCfg K d r m} (hq : q.stack.length ≤ H) :
    (signStep hd hm α e E T.nodeAt q).stack.length ≤ H := by
  rcases q with ⟨S, st, mode⟩
  cases mode with
  | call neg t =>
    cases hread : T.nodeAt (signPath st) with
    | leaf v =>
      simp only [signStep, hread]
      exact hq
    | none =>
      simp only [signStep, hread]
      exact hq
    | gate f =>
      have hlt : st.length < H :=
        length_signPath st ▸ T.length_lt_of_nodeAt_gate hread
      simp only [signStep, hread, beginSignRound, List.length_cons]
      omega
  | ret =>
    cases st with
    | nil =>
      simp only [signStep]
      exact hq
    | cons fr st' =>
      simp only [List.length_cons] at hq
      cases hu : fr.undo
      · by_cases hj : fr.child.val + 1 < d
        · simp only [signStep, hu, Bool.false_eq_true, ↓reduceIte, hj, ↓reduceDIte,
            List.length_cons]
          omega
        · simp only [signStep, hu, Bool.false_eq_true, ↓reduceIte, hj, ↓reduceDIte,
            List.length_cons]
          omega
      · by_cases hj : fr.child.val + 1 < d
        · simp only [signStep, hu, ↓reduceIte, hj, ↓reduceDIte, List.length_cons]
          omega
        · by_cases hr : fr.round.val + 1 < m
          · simp only [signStep, hu, ↓reduceIte, hj, hr, ↓reduceDIte, beginSignRound,
              List.length_cons]
            omega
          · simp only [signStep, hu, ↓reduceIte, hj, hr, ↓reduceDIte]
            omega

/-- **Stack-depth invariant along every clocked prefix.** Starting from `[]`, the clean stack
height never exceeds `H` at any clock `n : ℕ`. -/
theorem stack_length_runSign_le {K : Type*} [Field K] {d b r m H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (T : Ary.Tree d b H) (S : Ary.State K d r) (neg : Bool) (t : Fin (d + 1)) (n : ℕ) :
    ((signStep hd hm α e E T.nodeAt)^[n] ⟨S, [], .call neg t⟩).stack.length ≤ H := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, List.length_nil, Nat.zero_le]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact stack_length_signStep_le hd hm α e E T ih

end SignController

/-! ### Section 4: Bijective binary-catalytic bank (`GaloisField 2 k`) & clean-space compression -/

section BinaryCatalytic

open Turing.MultiTapeTM

/-- Bijection packing a `(d + 1) × r` field register bank along `bitEquiv : K ≃ (Fin k → Bool)`
into a flat strictly binary catalytic tape `Fin ((d + 1) * r * k) → Bool`. -/
@[expose] def bankBitsEquiv {K : Type*} {d r k : ℕ} (bitEquiv : K ≃ (Fin k → Bool)) :
    Ary.State K d r ≃ (Fin ((d + 1) * r * k) → Bool) :=
  (Equiv.curry (Fin (d + 1)) (Fin r) K).symm.trans <|
    (Equiv.piCongr finProdFinEquiv (fun _ => bitEquiv)).trans <|
      (Equiv.curry (Fin ((d + 1) * r)) (Fin k) Bool).symm.trans <|
        Equiv.piCongrLeft' (fun _ => Bool) finProdFinEquiv

/-- **Infinite family of binary-field codecs via `GaloisField 2 k`.** Every positive bit-width
`k > 0` admits a finite field `GaloisField 2 k` in exact bijection with `Fin k → Bool` (`2^k`
elements, zero out-of-range states). -/
@[expose] noncomputable def galoisFieldBitsEquiv (k : ℕ) (hk : 0 < k) :
    GaloisField 2 k ≃ (Fin k → Bool) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 k) := Fintype.ofFinite (GaloisField 2 k)
  Fintype.equivOfCardEq <| by
    have hcard := GaloisField.card 2 k hk.ne'
    rw [Nat.card_eq_fintype_card] at hcard
    simp only [hcard, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- Noncomputable injection of `m` distinct unit nodes into `(GaloisField 2 k)ˣ` whenever
`m ≤ 2 ^ k - 1` (in particular at `k = Nat.clog 2 (m + 1)` for `0 < m`). -/
@[expose] noncomputable def galoisFieldUnitNodes {k m : ℕ} (hk : 0 < k) (hm : m ≤ 2 ^ k - 1) :
    Fin m ↪ (GaloisField 2 k)ˣ :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : DecidableEq (GaloisField 2 k) := Classical.decEq (GaloisField 2 k)
  letI : Fintype (GaloisField 2 k) := Fintype.ofFinite (GaloisField 2 k)
  have hu : m ≤ Fintype.card (GaloisField 2 k)ˣ := by
    have hc := GaloisField.card 2 k hk.ne'
    rw [Nat.card_eq_fintype_card] at hc
    rw [Fintype.card_units, hc]
    exact hm
  (Fin.castLEOrderEmb hu).toEmbedding.trans
    (Fintype.equivFin (GaloisField 2 k)ˣ).symm.toEmbedding

/-- Canonical logarithmic bit-width `k = Nat.clog 2 (m + 1)` satisfies `0 < k` and `m ≤ 2 ^ k - 1`
for every `m > 0`, with `k ≤ (m + 1).size`. -/
theorem clog_unit_nodes_bounds {m : ℕ} (hm : 0 < m) :
    0 < Nat.clog 2 (m + 1) ∧ m ≤ 2 ^ Nat.clog 2 (m + 1) - 1 ∧
      Nat.clog 2 (m + 1) ≤ (m + 1).size := by
  refine ⟨Nat.clog_pos (b := 2) (by decide) (by omega), ?_, ?_⟩
  · have hle := Nat.le_pow_clog (b := 2) (by decide) (m + 1)
    omega
  · exact Nat.clog_le_of_le_pow (Nat.lt_size_self (m + 1)).le

/-- Raw binary catalytic configuration pairing a `(d + 1) * r * k`-bit borrowed binary catalytic
tape with a `k`-bit clean accumulator. -/
structure BinaryCatalyticBuf (d r k : ℕ) where
  /-- Borrowed strictly binary catalytic tape of `(d + 1) * r * k` bits. -/
  catTape : Fin ((d + 1) * r * k) → Bool
  /-- Clean `k`-bit scalar output buffer. -/
  cleanAcc : Fin k → Bool

/-- Clocked two-pass binary-catalytic evaluator running `compressedSteps d m H` steps of `signStep`
with `neg = false` followed by `compressedSteps d m H` steps with `neg = true`, restoring `catTape`
bit-for-bit on every packed `Ary.Tree`. -/
@[expose] noncomputable def runBinaryCatalyticCoord {K H_alph : Type*} [Field K]
    [Fintype H_alph] [DecidableEq H_alph] {d b r m k H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (bitEquiv : K ≃ (Fin k → Bool)) (α : Fin m ↪ Kˣ)
    (emb : H_alph ↪ K) (encode : (Fin b → Bool) → Fin r → H_alph)
    (decode : (Fin r → H_alph) → Fin b → Bool)
    (T : Ary.Tree d b H) (t : Fin (d + 1)) (coord : Fin r)
    (buf : BinaryCatalyticBuf d r k) : BinaryCatalyticBuf d r k :=
  let e := fun v i => emb (encode v i)
  let E := Ary.Packed.gateExtension emb encode decode
  let S₀ := (bankBitsEquiv bitEquiv).symm buf.catTape
  let acc₀ := bitEquiv.symm buf.cleanAcc
  let acc₁ := acc₀ - S₀ t coord
  let q₁ := (signStep hd hm α e E T.nodeAt)^[compressedSteps d m H] ⟨S₀, [], .call false t⟩
  let acc₂ := acc₁ + q₁.regs t coord
  let q₂ := (signStep hd hm α e E T.nodeAt)^[compressedSteps d m H] ⟨q₁.regs, [], .call true t⟩
  ⟨bankBitsEquiv bitEquiv q₂.regs, bitEquiv acc₂⟩

/-- **Exact bit-for-bit binary-catalytic restoration and packed coordinate readout.** For every
initial binary catalytic string `buf.catTape` (`2 ^ ((d + 1) * r * k)` states), the clocked
two-pass evaluator restores `buf.catTape` identically and adds `emb (encode T.eval coord)` to
`buf.cleanAcc`. -/
theorem runBinaryCatalyticCoord_eq {K H_alph : Type*} [Field K]
    [Fintype H_alph] [DecidableEq H_alph] {d b r m k H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (bitEquiv : K ≃ (Fin k → Bool)) (α : Fin m ↪ Kˣ)
    (emb : H_alph ↪ K) (encode : (Fin b → Bool) → Fin r → H_alph)
    (decode : (Fin r → H_alph) → Fin b → Bool) (hdecode : Function.LeftInverse decode encode)
    (hD : d * r * (Fintype.card H_alph - 1) < m)
    (T : Ary.Tree d b H) (t : Fin (d + 1)) (coord : Fin r)
    (buf : BinaryCatalyticBuf d r k) :
    runBinaryCatalyticCoord hd hm bitEquiv α emb encode decode T t coord buf =
      ⟨buf.catTape, bitEquiv (bitEquiv.symm buf.cleanAcc + emb (encode T.eval coord))⟩ := by
  have hE := sum_lagrangeZeroWeight_gateExtension α emb encode decode hdecode hD
  simp only [runBinaryCatalyticCoord, runSignSteps_root_eq, signCoeff_false, signCoeff_true]
  have hcat := catalyticReadCoord_eq α (fun v i => emb (encode v i))
    (Ary.Packed.gateExtension emb encode decode) hE T t coord
    ⟨(bankBitsEquiv bitEquiv).symm buf.catTape, bitEquiv.symm buf.cleanAcc⟩
  simp only [catalyticReadCoord] at hcat
  have hregs : compressedProc α (fun v i => emb (encode v i))
      (Ary.Packed.gateExtension emb encode decode) T (-1) t
      (compressedProc α (fun v i => emb (encode v i))
        (Ary.Packed.gateExtension emb encode decode) T 1 t
        ((bankBitsEquiv bitEquiv).symm buf.catTape)) =
      (bankBitsEquiv bitEquiv).symm buf.catTape :=
    congrArg CatalyticScalarState.bank hcat
  have hacc : bitEquiv.symm buf.cleanAcc -
      (bankBitsEquiv bitEquiv).symm buf.catTape t coord +
      compressedProc α (fun v i => emb (encode v i))
        (Ary.Packed.gateExtension emb encode decode) T 1 t
        ((bankBitsEquiv bitEquiv).symm buf.catTape) t coord =
      bitEquiv.symm buf.cleanAcc + emb (encode T.eval coord) :=
    congrArg CatalyticScalarState.acc hcat
  rw [hregs, Equiv.apply_symm_apply, hacc]

section CleanEncoding

variable {d m k : ℕ}

/-- Multi-tape binary encoding of a `SignFrame d m` (`round`, `child`, `undo`, `neg`, `target` in
declaration order). -/
enc_structure encSignFrame : SignFrame d m where
  round : (Ary.Iter.encIndex m),
  child : (Ary.Iter.encIndex d),
  undo : encBool,
  neg : encBool,
  target : (Ary.Iter.encIndex (d + 1))

/-- Multi-tape binary encoding of `SignMode d` (`none` for `.ret`, `some (neg, target)` for
`.call neg target`). -/
@[expose] def encSignMode : SignMode d ↪ List Bool where
  toFun mode := encSilentOption (encProd encBool (Ary.Iter.encIndex (d + 1))) (match mode with
    | .call neg t => some (neg, t)
    | .ret => none)
  inj' := by
    intro a b h
    have heq := (encSilentOption (encProd encBool (Ary.Iter.encIndex (d + 1)))).injective h
    cases a <;> cases b <;> simp_all only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq]

/-- Clean workspace record held alongside the borrowed binary catalytic register bank: the
field-free `SignFrame` stack, the current `SignMode`, and the single `k`-bit clean accumulator. -/
structure CleanSignState (d m k : ℕ) where
  /-- Suspended field-free control frames (`length ≤ H`). -/
  stack : List (SignFrame d m)
  /-- Current call or return mode. -/
  mode : SignMode d
  /-- Single `k`-bit clean scalar buffer. -/
  cleanAcc : Fin k → Bool

/-- Multi-tape binary encoding of `CleanSignState d m k`. -/
enc_structure encCleanSignState : CleanSignState d m k where
  stack : (encList (encSignFrame (d := d) (m := m))),
  mode : (encSignMode (d := d)),
  cleanAcc : (encBitString k)

/-- Bit budget for one `SignFrame d m` under `encSignFrame` (`O(log m + log d)` bits, with no
explicit `k` term and coupled to `r` only logarithmically through `m`). -/
@[expose] def signFrameBits (d m : ℕ) : ℕ :=
  2 * m.size + 2 * d.size + (d + 1).size + 8

/-- Explicit upper bound `O(H · (log m + log d) + k)` on the `MultiTapeTM` binary encoding of
`CleanSignState d m k`; under the packed unmasking constraints
`d * r * (|H_alph| - 1) < m ≤ 2 ^ k - 1` (with `k = Nat.clog 2 (m + 1)`), this grows
logarithmically in `r` as `Θ(H · log(d · r · |H_alph|))`. -/
@[expose] def cleanSignSpaceBound (d m k H : ℕ) : ℕ :=
  2 * (H * (2 * signFrameBits d m + 1)) + 2 * (d + 1).size + k + 12

theorem length_encSignFrame_le (fr : SignFrame d m) :
    (encSignFrame fr).length ≤ signFrameBits d m := by
  have hr := Nat.size_le_size fr.round.isLt.le
  have hc := Nat.size_le_size fr.child.isLt.le
  have ht := Nat.size_le_size fr.target.isLt.le
  rw [encSignFrame_apply]
  change (encProd (Ary.Iter.encIndex m) (encProd (Ary.Iter.encIndex d)
    (encProd encBool (encProd encBool (Ary.Iter.encIndex (d + 1)))))
      (fr.round, fr.child, fr.undo, fr.neg, fr.target)).length ≤ _
  simp only [length_encProd, Ary.Iter.length_encIndex, encBool_apply, List.length_singleton]
  unfold signFrameBits
  omega

theorem length_encSignMode_le (mode : SignMode d) :
    (encSignMode mode).length ≤ (d + 1).size + 4 := by
  cases mode with
  | ret =>
    change (encSilentOption (encProd encBool (Ary.Iter.encIndex (d + 1))) none).length ≤ _
    enc_len
  | call neg t =>
    have ht := Nat.size_le_size t.isLt.le
    change (encSilentOption (encProd encBool (Ary.Iter.encIndex (d + 1)))
      (some (neg, t))).length ≤ _
    enc_len [Ary.Iter.length_encIndex]

/-- Any `CleanSignState` with `st.stack.length ≤ H` encodes into at most
`cleanSignSpaceBound d m k H` bits. -/
theorem length_encCleanSignState_le {H : ℕ} (st : CleanSignState d m k)
    (hst : st.stack.length ≤ H) :
    (encCleanSignState st).length ≤ cleanSignSpaceBound d m k H := by
  have hstack := length_encList_le encSignFrame st.stack (fun fr _ => length_encSignFrame_le fr)
  have hmul := Nat.mul_le_mul_right (2 * signFrameBits d m + 1) hst
  have hmode := length_encSignMode_le st.mode
  rw [encCleanSignState_apply]
  change (encProd (encList encSignFrame) (encProd encSignMode (encBitString k))
    (st.stack, st.mode, st.cleanAcc)).length ≤ _
  simp only [length_encProd, encBitString_apply, List.length_ofFn]
  unfold cleanSignSpaceBound
  omega

/-- **Clean-workspace bound at every clock tick.** Along any root call of `signStep` on
`T : Ary.Tree d b H`, the clean state `(q.stack, q.mode, acc)` stays within
`cleanSignSpaceBound d m k H` bits—coupled to `r` only logarithmically
(`Θ(H · log(d · r · |H_alph|))`) when `d * r * (|H_alph| - 1) < m ≤ 2 ^ k - 1`. -/
theorem length_encCleanSignState_runSign_le {K : Type*} [Field K] {b r H : ℕ}
    (hd : 0 < d) (hm : 0 < m) (α : Fin m ↪ Kˣ)
    (e : (Fin b → Bool) → Fin r → K)
    (E : Ary.Gate d b → (Fin d → Fin r → K) → Fin r → K)
    (T : Ary.Tree d b H) (S : Ary.State K d r) (neg : Bool) (t : Fin (d + 1))
    (acc : Fin k → Bool) (n : ℕ) :
    let q := (signStep hd hm α e E T.nodeAt)^[n] ⟨S, [], .call neg t⟩
    (encCleanSignState (⟨q.stack, q.mode, acc⟩ : CleanSignState d m k)).length ≤
      cleanSignSpaceBound d m k H :=
  length_encCleanSignState_le
    (⟨((signStep hd hm α e E T.nodeAt)^[n] ⟨S, [], .call neg t⟩).stack,
      ((signStep hd hm α e E T.nodeAt)^[n] ⟨S, [], .call neg t⟩).mode, acc⟩ :
      CleanSignState d m k)
    (stack_length_runSign_le hd hm α e E T S neg t n)

/-- Generic coupled clean-vs-catalytic space compression: for `m = d * r * (s - 1) + 1` and
`k = Nat.clog 2 (m + 1)`, whenever `2 ^ (kMin - 1) ≤ d * r + 1`, `8 * H + 1 + Δ ≤ (d + 1) * r`,
and `bound m k < 8 * H * m.size + k + kMin * Δ`, the coupled parameters satisfy `0 < k`,
`d * r * (s - 1) < m`, `m ≤ 2 ^ k - 1`, and `bound m k < (d + 1) * r * k`. -/
theorem cleanSpaceBound_lt_catalyticBankBits {d s r : ℕ} (H kMin Δ : ℕ) {bound : ℕ → ℕ → ℕ}
    (hs : 2 ≤ s) (hdr : 2 ^ (kMin - 1) ≤ d * r + 1)
    (hr : 8 * H + 1 + Δ ≤ (d + 1) * r)
    (hbound : ∀ m k, bound m k < 8 * H * m.size + k + kMin * Δ) :
    let m := d * r * (s - 1) + 1
    let k := Nat.clog 2 (m + 1)
    0 < k ∧ d * r * (s - 1) < m ∧ m ≤ 2 ^ k - 1 ∧ bound m k < (d + 1) * r * k := by
  dsimp only
  set m := d * r * (s - 1) + 1
  set k := Nat.clog 2 (m + 1)
  have hds : d * r ≤ d * r * (s - 1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left (d * r) (by omega : 1 ≤ s - 1)
  have hm_pow_min : 2 ^ (kMin - 1) ≤ m := by omega
  have hm_ge : 1 ≤ m := by omega
  obtain ⟨hk_pos, hm_pow, _⟩ := clog_unit_nodes_bounds (m := m) hm_ge
  change 0 < k at hk_pos
  change m ≤ 2 ^ k - 1 at hm_pow
  have hk_ge : kMin ≤ k := by
    by_contra hlt
    have hpow : 2 ^ k ≤ 2 ^ (kMin - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hclog : m + 1 ≤ 2 ^ k := Nat.le_pow_clog (b := 2) (by decide) (m + 1)
    omega
  have hclog : m + 1 ≤ 2 ^ k := Nat.le_pow_clog (b := 2) (by decide) (m + 1)
  have hmsize : m.size ≤ k := Nat.size_le.mpr (by omega)
  refine ⟨hk_pos, by omega, hm_pow, ?_⟩
  have hm_term : 8 * H * m.size ≤ 8 * H * k := Nat.mul_le_mul_left (8 * H) hmsize
  have hΔ_mul : kMin * Δ ≤ Δ * k := by
    calc kMin * Δ = Δ * kMin := Nat.mul_comm kMin Δ
      _ ≤ Δ * k := Nat.mul_le_mul_left Δ hk_ge
  have hbank : (8 * H + 1 + Δ) * k ≤ (d + 1) * r * k := Nat.mul_le_mul_right k hr
  have hbd := hbound m k
  nlinarith

/-- **Coupled clean-vs-catalytic space compression.** Setting `m = d * r * (s - 1) + 1` and
`k = Nat.clog 2 (m + 1)` for fan-in `0 < d` and alphabet size `2 ≤ s`, both `m` and `k` depend on
`r` (`k = Θ(log(d · r · s))`), yet `m.size ≤ k` bounds the `H`-frame clean stack by
`(8 * H + 1) * k` plus `(d, H)`-only overhead; hence whenever `(d + 1) * r` exceeds an explicit
`O(H · log d)` threshold (independent of `s`), the coupled parameters jointly satisfy `0 < k`,
`d * r * (s - 1) < m`, `m ≤ 2 ^ k - 1`, and `cleanSignSpaceBound d m k H < (d + 1) * r * k`. -/
theorem cleanSignSpaceBound_lt_catalyticBankBits {d s r H : ℕ}
    (hd : 0 < d) (hs : 2 ≤ s)
    (hr : H * (2 * d.size + (d + 1).size + 17) + (d + 1).size + 12 ≤ (d + 1) * r) :
    let m := d * r * (s - 1) + 1
    let k := Nat.clog 2 (m + 1)
    0 < k ∧ d * r * (s - 1) < m ∧ m ≤ 2 ^ k - 1 ∧
      cleanSignSpaceBound d m k H < (d + 1) * r * k := by
  have hd1_size : 2 ≤ (d + 1).size := (by decide : (2 : ℕ).size = 2) ▸ Nat.size_le_size (by omega)
  have hdr_mul : (d + 1) * r ≤ 2 * (d * r) := by nlinarith
  exact cleanSpaceBound_lt_catalyticBankBits H 4
    (H * (2 * d.size + (d + 1).size + 9) + (d + 1).size + 11)
    (bound := fun m k => cleanSignSpaceBound d m k H) hs
    (by change 8 ≤ d * r + 1; omega) (by linarith) fun m k => by
      unfold cleanSignSpaceBound signFrameBits; nlinarith

end CleanEncoding

end BinaryCatalytic

end Cslib.TreeEval
