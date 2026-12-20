/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BlumGoldwasser.Scheme
public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordDecoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Probability.PMF.PowerExpect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Goldreich–Levin hard-core bit for Rabin squaring on Blum moduli

This module proves that for any Blum-modulus generator `gen : BlumGen` whose prime factors have
at least `n` bits at security parameter `n`, the inner product `listDot mask s.bits` is a
hard-core predicate for Rabin squaring `s ↦ s ^ 2 mod N` on uniform quadratic residues
`s ← uniformQR d`, directly under the existing standard `Cslib.Crypto.RabinOneWay` assumption
(and hence under `Cslib.Crypto.FactoringHard`).

For any uniform strict-PPT parity predictor `P` on `((N, y), mask)`, extracting a deterministic
seeded evaluator via `IsPPTOn.exists_seeded_evaluator` yields a uniform strict-PPT Rabin inverter
`rabinGLInverter` built directly from `GoldreichLevin.wordCandidates` and candidate squaring checks.
For every fixed modulus `N = d.p * d.q`, quadratic residue `s`, and saved coin tape,
`GoldreichLevin.invertFixed_success_ge_half` applies pointwise to the `|N|`-bit representation
`BitString.ofList |N| s.val.bits` of `s`, and the dyadic sampling law of `rabinInversionGame` is
within `5 / 2 ^ n` of uniform quadratic-residue squaring (`advantage_rabinSample_qr_le`).

## Main definitions

* `Cslib.Crypto.BlumGoldwasser.encRabinPredictorInput`: input encoding `(1ⁿ, ((N, y), mask))`.
* `Cslib.Crypto.BlumGoldwasser.uniformQR`: uniform distribution on quadratic residues modulo `d`.
* `Cslib.Crypto.BlumGoldwasser.rabinParityGame`: the parity-prediction game on uniform quadratic
  residues modulo Blum integers drawn from `gen`.
* `Cslib.Crypto.BlumGoldwasser.rabinGLInverter`: the uniform strict-PPT Goldreich–Levin Rabin
  inverter.

## Main results

* `Cslib.Crypto.BlumGoldwasser.uniformQR_map_sq`: squaring preserves uniform quadratic residues
  modulo a Blum integer.
* `Cslib.Crypto.BlumGoldwasser.advantage_rabinSample_qr_le`: the dyadic Rabin challenge law is
  within `5 / 2 ^ n` of uniform quadratic-residue squaring.
* `Cslib.Crypto.BlumGoldwasser.isPPTOn_rabinGLInverter`: uniform strict-PPT certificate for
  `rabinGLInverter`.
* `Cslib.Crypto.BlumGoldwasser.RabinOneWay.negligible_rabinParityGame`: `RabinOneWay` implies
  negligible parity-prediction bias.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989].
* Context: Goldreich–Levin inner-product mask variant of M. Blum and S. Goldwasser, *An Efficient
  Probabilistic Public-Key Encryption Scheme Which Hides All Partial Information*, CRYPTO 1984
  (using the Goldreich–Levin inner product in place of Blum–Goldwasser's LSB extraction).
-/

public section

namespace Cslib.Crypto.BlumGoldwasser

open Probability BitString Turing.MultiTapeTM GoldreichLevin
open scoped ENNReal NNReal

/-- Input encoding `(1ⁿ, ((N, y), mask))` for a Rabin parity predictor: unary security parameter
`n` (`encUnary`, framed) paired with `((N, y), mask)`, where `(N, y)` is framed (`N` and `y` in
binary `encNat`, with `N` framed inside `(N, y)`) and `mask` is an unframed raw bit list
(`encBits`). -/
abbrev encRabinPredictorInput : (ℕ × (ℕ × ℕ) × List Bool) ↪ List Bool :=
  encProd encUnary (encProd (encProd encNat encNat) encBits)

/-! ### Fixed-width bit representations and inner products -/

/-- The list inner product of an `L`-bit query with `a.bits` equals
`BitString.ofList L a.bits ⬝ᵥ query`. -/
private theorem listDot_ofFn_bits {L : ℕ} (a : ℕ) (query : BitString L) :
    listDot (List.ofFn query) a.bits = BitString.ofList L a.bits ⬝ᵥ query := by
  rw [listDot_eq_sum_getD, dotProduct]
  refine Finset.sum_equiv (finCongr (List.length_ofFn (f := query))) (by simp) fun i _ => ?_
  have hi : i.val < L := by simpa [List.length_ofFn] using i.isLt
  simp only [finCongr_apply, Fin.val_cast, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    BitString.ofList, hi, ↓reduceDIte, Option.getD_some]
  exact mul_comm _ _

/-! ### Uniformity of quadratic residues under squaring -/

/-- Uniform distribution on the quadratic residues in `(ZMod d.modulus)ˣ`. -/
@[expose] noncomputable def uniformQR (d : BlumDesc) : PMF (ZMod d.modulus)ˣ :=
  letI : NeZero (d.p * d.q) := ⟨d.modulus_pos.ne'⟩
  PMF.uniformOfFinset (quadResidueSet d.p d.q) (quadResidueSet_nonempty d.p d.q)

/-- Squaring preserves the uniform distribution on quadratic residues modulo a Blum integer. -/
theorem uniformQR_map_sq (d : BlumDesc) :
    (uniformQR d).map (fun s => s ^ 2) = uniformQR d := by
  have : NeZero (d.p * d.q) := ⟨d.modulus_pos.ne'⟩
  have hblum : IsBlumModulus d.p d.q := ⟨⟨d.hp, d.hp3⟩, ⟨d.hq, d.hq3⟩, d.hpq⟩
  have hbij := sq_bijOn_quadResidueSet d.p d.q hblum
  have : Nonempty ↥(quadResidueSet d.p d.q) := ⟨⟨1, by
    rw [mem_quadResidueSet_iff, Subgroup.mem_square]
    exact ⟨1, (mul_one 1).symm⟩⟩⟩
  have hval : (PMF.uniformOfFintype (quadResidueSet d.p d.q)).map Subtype.val = uniformQR d := by
    unfold uniformQR
    exact Probability.PMF.uniformOfFintype_finset_map_val (quadResidueSet d.p d.q)
  rw [← hval]
  relabel_uniform (fun s : quadResidueSet d.p d.q =>
    (⟨s.val ^ 2, hbij.mapsTo s.property⟩ : quadResidueSet d.p d.q))
  exact fun a b hab => Subtype.ext (hbij.injOn a.property b.property (congrArg Subtype.val hab))

/-- For a Blum modulus with `n`-bit primes, `N / 2 ^ (2 * N.bits.length) ≤ 1 / 2 ^ n`. -/
private theorem modulus_div_two_pow_two_mul_bits_le (d : BlumDesc) {n : ℕ}
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    (d.modulus : ℝ≥0) / 2 ^ (2 * d.modulus.bits.length) ≤ 1 / 2 ^ n := by
  have hNlt : d.modulus < 2 ^ d.modulus.bits.length :=
    Nat.size_eq_bits_len d.modulus ▸ Nat.lt_size_self d.modulus
  have h2n : 2 ^ n ≤ 2 ^ d.modulus.bits.length := by
    cases n with
    | zero => exact Nat.one_le_pow _ _ (by omega)
    | succ m =>
      have hp : 2 ^ m ≤ d.p := Nat.lt_size.mp (by omega)
      have hNge : 2 ^ (m + 1) ≤ d.modulus := by
        rw [pow_succ]
        exact Nat.mul_le_mul hp d.hq.two_le
      exact le_trans hNge hNlt.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, two_mul, pow_add]
  exact_mod_cast Nat.mul_le_mul hNlt.le h2n

/-- Replacing the dyadic Rabin challenge `r ← sampleList (2 * |N|); y = rabinEval N (ofBits r)`
by squaring a uniform quadratic residue `s ← uniformQR d` changes advantage by at most
`5 / 2 ^ n`. -/
theorem advantage_rabinSample_qr_le (d : BlumDesc) {n : ℕ}
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) (K : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (BitString.sampleList (2 * d.modulus.bits.length))).bind fun r =>
        K (rabinEval d.modulus (ofBits r)))
      ((uniformQR d).bind fun s =>
        K ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val) ≤
      5 / 2 ^ n := by
  have : NeZero (d.p * d.q) := ⟨d.modulus_pos.ne'⟩
  have hsample :
      (ProbComp.eval (BitString.sampleList (2 * d.modulus.bits.length))).bind (fun r =>
        K (rabinEval d.modulus (ofBits r))) =
      (ProbComp.eval (ProbComp.sampleModNat (2 * d.modulus.bits.length) d.modulus)).bind fun x =>
        K (rabinEval d.modulus x) := by
    rw [BitString.eval_sampleList, ProbComp.eval_sampleModNat, BitString.uniformList]
    relabel_uniform (BitString.equivFin _).symm with x
    simp only [ofBits_ofFn, Equiv.apply_symm_apply, rabinEval]
    exact congrArg K (Nat.pow_mod x.val 2 d.modulus).symm
  have hqr :
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind (fun u =>
        K (rabinEval d.modulus (u : ZMod d.modulus).val)) =
      (uniformQR d).bind fun s =>
        K ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val := by
    have hsq : ((uniformQR d).bind fun s =>
          K ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val) =
        ((uniformQR d).map fun s : (ZMod d.modulus)ˣ => s ^ 2).bind fun s =>
          K (s : ZMod d.modulus).val :=
      (PMF.bind_map (uniformQR d) (fun s : (ZMod d.modulus)ˣ => s ^ 2)
        (fun s => K (s : ZMod d.modulus).val)).symm
    rw [hsq, uniformQR_map_sq d, uniformQR, ← uniform_units_map_sq d.p d.q, PMF.bind_map]
    congr 1 with u : 1
    simp only [Function.comp_def, rabinEval, Units.val_pow_eq_pow_val, ← ZMod.val_natCast,
      Nat.cast_pow, ZMod.natCast_zmod_val]
  rw [hsample, ← hqr]
  let f : ℕ → Game := fun x => K (rabinEval d.modulus x)
  have h1 := (Game.advantage_bind_sampleModNat_fin_le (2 * d.modulus.bits.length) d.modulus f).trans
    (modulus_div_two_pow_two_mul_bits_le d hsize)
  rw [Probability.PMF.uniformOfFintype_fin_bind (M := d.modulus) (f := f)] at h1
  have h2 := (Game.advantage_bind_units_le d.modulus fun x => f x.val).trans
    (sub_totient_div_lt d.hp d.hq d.hpq hsize.1 hsize.2).le
  game_trans [(PMF.uniformOfFintype (ZMod d.modulus)).bind fun x => f x.val] using [h1, h2]

/-! ### Parity-prediction game and Goldreich–Levin Rabin inverter -/

/-- The Rabin parity-prediction game on uniform quadratic residues modulo Blum integers drawn from
`gen`: draw `d ← gen n`, uniform `s ← uniformQR d`, and uniform `|N|`-bit `mask`, and test whether
`P n ((N, s ^ 2), mask)` equals `listDot mask s.bits`. -/
@[expose] noncomputable def rabinParityGame (gen : BlumGen)
    (P : ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool) (n : ℕ) : Game :=
  (gen n).bind fun d =>
    (uniformQR d).bind fun s =>
      (BitString.uniformList d.modulus.bits.length).bind fun mask =>
        (ProbComp.eval (P n ((d.modulus, ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val),
          mask))).map fun guess => guess == listDot mask (s : ZMod d.modulus).val.bits

/-- Coin tape length for a seeded Rabin parity predictor evaluated on `(n, ((N, y), query))` with
`query.length = (encNat N).length`. -/
private def rabinCoinBudget (c d n N y : ℕ) : ℕ :=
  c * (2 * n + 1 + (2 * (2 * (encNat N).length + 1 + (encNat y).length) + 1 +
    (encNat N).length) + 1) ^ d

/-- Exact encoded length of `(n, ((N, y), query))` under `encRabinPredictorInput` when
`query.length = (encNat N).length`. -/
private theorem length_encRabinPredictorInput (n N y : ℕ) (query : List Bool)
    (hq : query.length = (encNat N).length) :
    (encRabinPredictorInput (n, (N, y), query)).length + 1 =
      2 * n + 1 + (2 * (2 * (encNat N).length + 1 + (encNat y).length) + 1 +
        (encNat N).length) + 1 := by
  simp only [encRabinPredictorInput, length_encProd, encUnary_apply, encBits_apply,
    List.length_replicate, hq]

/-- Return the first candidate `cand` satisfying `powMod N (ofBits cand) 2 = y`, decoded via
`ofBits`, defaulting to `0`. -/
private def rabinCheckCandidates (N y : ℕ) (candidates : List (List Bool)) : ℕ :=
  ofBits ((candidates.find? (fun cand => powMod N (ofBits cand) 2 == y)).getD [])

/-- Uniform Goldreich–Levin Rabin inverter built from a deterministic seeded evaluator
`evaluate` of a parity predictor. -/
noncomputable def rabinGLInverter
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d degree : ℕ)
    (n : ℕ) (Ny : ℕ × ℕ) : ProbComp ℕ := do
  let dim := (encNat Ny.1).length
  let k := maskCount dim (precision degree dim)
  let flip ← ProbComp.uniform Bool
  let coins ← BitString.sampleList (rabinCoinBudget c d n Ny.1 Ny.2)
  let masks ← BitString.sampleList (k * dim)
  let rows := listRows k dim masks
  let guesses := enumList k
  let cands := wordCandidates (fun query => evaluate (n, Ny, query) coins ^^ flip) dim rows guesses
  return rabinCheckCandidates Ny.1 Ny.2 cands

attribute [local fun_prop] computableInPolyTime_powMod

/-- `rabinGLInverter` is uniform strict PPT whenever `evaluate` is polynomial-time. -/
theorem isPPTOn_rabinGLInverter
    {evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool}
    (hevaluate : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ) × List Bool) × List Bool =>
      evaluate p.1 p.2) (encProd encRabinPredictorInput encBits) encBool)
    (c d degree : ℕ) :
    IsPPTOn encModulusChallengeInput encNat
      (fun input => rabinGLInverter evaluate c d degree input.1 input.2) := by
  have hbudget : ComputableInPolyTime (fun (n, N, y) => rabinCoinBudget c d n N y)
      encModulusChallengeInput encUnary := by
    realize_ppt [rabinCoinBudget]
  have hcheck : ComputableInPolyTime (fun (N, y, cands) => rabinCheckCandidates N y cands)
      (encProd encNat (encProd encNat (encList encBits))) encNat := by
    have := ComputableInPolyTime.bitsToNat
    realize_ppt [rabinCheckCandidates]
  have := ComputableInPolyTime.bool_xor
  realize_ppt [rabinGLInverter]

/-! ### Pointwise Goldreich–Levin decoding on quadratic residues -/

/-- Decoding `ofBits` on `checkCandidates` agrees with `rabinCheckCandidates` on `map List.ofFn`. -/
private theorem ofBits_ofFn_checkCandidates {dim : ℕ} (N y : ℕ) (clist : List (BitString dim)) :
    ofBits (List.ofFn (checkCandidates (fun bits : BitString dim =>
        powMod N (ofBits (List.ofFn bits)) 2) y clist)) =
      rabinCheckCandidates N y (clist.map List.ofFn) := by
  have hzero : ofBits (List.ofFn (0 : BitString dim)) = 0 := by
    have hrep : List.ofFn (0 : BitString dim) = List.replicate dim false := by
      change List.ofFn (fun _ : Fin dim => false) = _
      simp
    rw [hrep, ofBits_replicate_false]
  simp only [checkCandidates, rabinCheckCandidates, List.find?_map, Function.comp_def]
  cases h : clist.find? (fun bits => powMod N (ofBits (List.ofFn bits)) 2 == y) with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    exact hzero
  | some c => simp

/-- For any Blum modulus with `n`-bit primes, `n ≤ N.bits.length`. -/
private theorem le_bits_length_of_size (d : BlumDesc) {n : ℕ}
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) : n ≤ d.modulus.bits.length := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hp : 2 ^ m ≤ d.p := Nat.lt_size.mp (by omega)
    have hNge : 2 ^ (m + 1) ≤ d.modulus := by rw [pow_succ]; exact Nat.mul_le_mul hp d.hq.two_le
    have hNlt : d.modulus < 2 ^ d.modulus.bits.length :=
      Nat.size_eq_bits_len d.modulus ▸ Nat.lt_size_self d.modulus
    exact ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hNge hNlt)).le

/-- Pointwise decoding bound for a fixed Blum modulus `d`, quadratic residue `s`, and deterministic
predictor `pred`. -/
private theorem agreement_le_half_add_two_mul_decode (d : BlumDesc) {n degree : ℕ}
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) (s : (ZMod d.modulus)ˣ)
    (pred : List Bool → Bool) :
    let N := d.modulus
    let dim := N.bits.length
    let y := ((s ^ 2 : (ZMod N)ˣ) : ZMod N).val
    let k := maskCount dim (precision degree dim)
    agreement (fun q : BitString dim => pred (List.ofFn q))
      (BitString.ofList dim (s : ZMod N).val.bits) ≤
      1 / 2 + (1 / (precision degree n : ℝ)) / 2 +
        2 * (((BitString.uniformList (k * dim)).map fun masks =>
          decide (rabinEval N (rabinCheckCandidates N y
            (wordCandidates pred dim (listRows k dim masks) (enumList k))) = y)) true).toReal := by
  intro N dim y k
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  have hN0 : N ≠ 0 := d.modulus_pos.ne'
  have hprec_le : (precision degree n : ℝ) ≤ (precision degree dim : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_left
      (Nat.add_le_add_right (le_bits_length_of_size d hsize) 1) degree
  have heps_le : (1 / (precision degree dim : ℝ)) / 2 ≤ (1 / (precision degree n : ℝ)) / 2 := by
    have hp1 : (0 : ℝ) < (precision degree n : ℝ) := by exact_mod_cast precision_pos degree n
    have hp2 : (0 : ℝ) < (precision degree dim : ℝ) := by exact_mod_cast precision_pos degree dim
    gcongr
  have heps_nn : (0 : ℝ) ≤ (1 / (precision degree n : ℝ)) / 2 := by positivity
  have hslen : (s : ZMod N).val.bits.length ≤ dim := by
    dsimp only [dim]
    rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    exact Nat.size_le_size (ZMod.val_lt (s : ZMod N)).le
  let x : BitString dim := BitString.ofList dim (s : ZMod N).val.bits
  let f : BitString dim → ℕ := fun bits => powMod N (ofBits (List.ofFn bits)) 2
  have hfx : f x = y := by
    simp only [f, x, ofBits_ofFn_ofList _ dim hslen, powMod_of_ne_zero hN0, y,
      Units.val_pow_eq_pow_val, ← ZMod.val_natCast, Nat.cast_pow]
    rw [ofBits, Nat.foldr_bit_bits, ZMod.natCast_zmod_val]
  change agreement (fun q : BitString dim => pred (List.ofFn q)) x ≤ _
  by_cases hg : 1 / 2 + (1 / (precision degree dim : ℝ)) / 2 ≤
      agreement (fun q : BitString dim => pred (List.ofFn q)) x
  · have hhalf := invertFixed_success_ge_half f (fun q => pred (List.ofFn q)) x
      ((1 / (precision degree dim : ℝ)) / 2)
      (by have := precision_pos degree dim; positivity) (maskCount_pos _ _) hg
      (maskCount_sufficient dim _ (precision_pos degree dim))
    have hlaw : ((invertFixed f (fun q => pred (List.ofFn q)) k (f x)).map
          (fun z => f z == f x)) =
        (BitString.uniformList (k * dim)).map fun masks =>
          decide (rabinEval N (rabinCheckCandidates N y
            (wordCandidates pred dim (listRows k dim masks) (enumList k))) = y) := by
      rw [hfx, invertFixed, ← uniformList_blocks, PMF.map_comp, PMF.map_comp]
      congr 1 with masks : 1
      simp only [Function.comp_def, listRows_eq_ofFn, wordCandidates_eq_map,
        ← ofBits_ofFn_checkCandidates, f, rabinEval, powMod_of_ne_zero hN0, beq_eq_decide]
    rw [hlaw] at hhalf
    linarith [agreement_le_one (fun q : BitString dim => pred (List.ofFn q)) x]
  · linarith [ENNReal.toReal_nonneg (a := ((BitString.uniformList (k * dim)).map fun masks =>
      decide (rabinEval N (rabinCheckCandidates N y
        (wordCandidates pred dim (listRows k dim masks) (enumList k))) = y)) true)]

/-- The QR-world Rabin inversion game for a fixed sign bit `flip`. -/
private noncomputable def qrInvertFlip (gen : BlumGen)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d degree : ℕ)
    (flip : Bool) (n : ℕ) : Game :=
  (gen n).bind fun desc =>
    (uniformQR desc).bind fun s =>
      let N := desc.modulus
      let dim := N.bits.length
      let y := ((s ^ 2 : (ZMod N)ˣ) : ZMod N).val
      let k := maskCount dim (precision degree dim)
      (BitString.uniformList (rabinCoinBudget c d n N y)).bind fun coins =>
        (BitString.uniformList (k * dim)).map fun masks =>
          decide (rabinEval N (rabinCheckCandidates N y
            (wordCandidates (fun query => evaluate (n, (N, y), query) coins ^^ flip)
              dim (listRows k dim masks) (enumList k))) = y)

/-- Expressing `rabinParityGame` with a fixed sign `flip` through the seeded evaluator. -/
private theorem eval_rabinParityGame_flip (gen : BlumGen)
    (P : ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ inp, ProbComp.eval (P inp.1 inp.2) =
      (BitString.uniformList (c * ((encRabinPredictorInput inp).length + 1) ^ d)).map
        (evaluate inp))
    (flip : Bool) (n : ℕ) :
    ((rabinParityGame gen P n).map (fun b => b ^^ flip) true).toReal =
      ∑' desc : BlumDesc, (gen n desc).toReal *
        ∑' s : (ZMod desc.modulus)ˣ, (uniformQR desc s).toReal *
          ∑' coins : List Bool,
            (BitString.uniformList (rabinCoinBudget c d n desc.modulus
              ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val) coins).toReal *
            agreement (fun q : BitString desc.modulus.bits.length =>
              evaluate (n, (desc.modulus,
                ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val),
                List.ofFn q) coins ^^ flip)
              (BitString.ofList desc.modulus.bits.length (s : ZMod desc.modulus).val.bits) := by
  have hinner : ∀ (desc : BlumDesc) (s : (ZMod desc.modulus)ˣ),
      let N := desc.modulus
      let dim := N.bits.length
      let y := ((s ^ 2 : (ZMod N)ˣ) : ZMod N).val
      (((BitString.uniformList dim).bind fun mask =>
          (ProbComp.eval (P n ((N, y), mask))).map fun guess =>
            (guess == listDot mask (s : ZMod N).val.bits) ^^ flip) true).toReal =
        ∑' coins : List Bool,
          (BitString.uniformList (rabinCoinBudget c d n N y) coins).toReal *
            agreement (fun q : BitString dim => evaluate (n, (N, y), List.ofFn q) coins ^^ flip)
              (BitString.ofList dim (s : ZMod N).val.bits) := by
    intro desc s N dim y
    have hstep :
        ((BitString.uniformList dim).bind fun mask =>
          (ProbComp.eval (P n ((N, y), mask))).map fun guess =>
            (guess == listDot mask (s : ZMod N).val.bits) ^^ flip) =
        (BitString.uniformList (rabinCoinBudget c d n N y)).bind fun coins =>
          (PMF.uniformOfFintype (BitString dim)).map fun q =>
            (evaluate (n, (N, y), List.ofFn q) coins ^^ flip) ==
              BitString.ofList dim (s : ZMod N).val.bits ⬝ᵥ q := by
      rw [BitString.uniformList, PMF.bind_map]
      have hbody : (fun q : BitString dim =>
          (ProbComp.eval (P n ((N, y), List.ofFn q))).map fun guess =>
            (guess == listDot (List.ofFn q) (s : ZMod N).val.bits) ^^ flip) =
          (fun q : BitString dim =>
            (BitString.uniformList (rabinCoinBudget c d n N y)).bind fun coins =>
              PMF.pure ((evaluate (n, (N, y), List.ofFn q) coins ^^ flip) ==
                BitString.ofList dim (s : ZMod N).val.bits ⬝ᵥ q)) := funext fun q => by
        rw [hrealize (n, (N, y), List.ofFn q),
          length_encRabinPredictorInput n N y (List.ofFn q) (by simp [dim, encNat_apply]),
          PMF.map_comp]
        simp only [PMF.map, Function.comp_def, listDot_ofFn_bits, rabinCoinBudget]
        congr 1 with coins : 1
        cases evaluate (n, (N, y), List.ofFn q) coins <;>
          cases BitString.ofList dim (s : ZMod N).val.bits ⬝ᵥ q <;> cases flip <;> rfl
      change (PMF.uniformOfFintype (BitString dim)).bind (fun q =>
          (ProbComp.eval (P n ((N, y), List.ofFn q))).map fun guess =>
            (guess == listDot (List.ofFn q) (s : ZMod N).val.bits) ^^ flip) = _
      rw [hbody, PMF.bind_comm]
      rfl
    rw [hstep, Probability.PMF.bind_apply_toReal_tsum]
    refine tsum_congr fun coins => ?_
    rw [agreement_eq_probability]
  unfold rabinParityGame
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [Probability.PMF.bind_apply_toReal_tsum]
  refine tsum_congr fun desc => ?_
  rw [Probability.PMF.bind_apply_toReal_tsum]
  congr 1
  refine tsum_congr fun s => ?_
  congr 1
  exact hinner desc s

/-- Iterated `tsum` expansion of `qrInvertFlip`. -/
private theorem eval_qrInvertFlip_tsum (gen : BlumGen)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d degree : ℕ)
    (flip : Bool) (n : ℕ) :
    (qrInvertFlip gen evaluate c d degree flip n true).toReal =
      ∑' desc : BlumDesc, (gen n desc).toReal *
        ∑' s : (ZMod desc.modulus)ˣ, (uniformQR desc s).toReal *
          ∑' coins : List Bool,
            (BitString.uniformList (rabinCoinBudget c d n desc.modulus
              ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val) coins).toReal *
            (((BitString.uniformList (maskCount desc.modulus.bits.length
                (precision degree desc.modulus.bits.length) * desc.modulus.bits.length)).map
              fun masks => decide (rabinEval desc.modulus
                (rabinCheckCandidates desc.modulus
                  ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val
                  (wordCandidates (fun query => evaluate (n, (desc.modulus,
                    ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val),
                    query) coins ^^ flip) desc.modulus.bits.length
                    (listRows (maskCount desc.modulus.bits.length
                      (precision degree desc.modulus.bits.length)) desc.modulus.bits.length masks)
                    (enumList (maskCount desc.modulus.bits.length
                      (precision degree desc.modulus.bits.length))))) =
                ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val)) true).toReal := by
  unfold qrInvertFlip
  rw [Probability.PMF.bind_apply_toReal_tsum]
  refine tsum_congr fun desc => ?_
  rw [Probability.PMF.bind_apply_toReal_tsum]
  congr 1
  refine tsum_congr fun s => ?_
  rw [Probability.PMF.bind_apply_toReal_tsum]

/-- One-sided Goldreich–Levin bound for a fixed sign bit `flip`. -/
private theorem rabinParityGame_flip_le {gen : BlumGen}
    (hsize : ∀ n, ∀ d ∈ (gen n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (P : ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ inp, ProbComp.eval (P inp.1 inp.2) =
      (BitString.uniformList (c * ((encRabinPredictorInput inp).length + 1) ^ d)).map
        (evaluate inp))
    (degree : ℕ) (flip : Bool) (n : ℕ) :
    ((rabinParityGame gen P n).map (fun b => b ^^ flip) true).toReal ≤
      1 / 2 + (1 / (precision degree n : ℝ)) / 2 +
        2 * (qrInvertFlip gen evaluate c d degree flip n true).toReal := by
  rw [eval_rabinParityGame_flip gen P evaluate c d hrealize flip n,
    eval_qrInvertFlip_tsum gen evaluate c d degree flip n]
  have hagr0 : ∀ (L : ℕ) (p : BitString L → Bool) (x : BitString L), 0 ≤ agreement p x :=
    fun _ p x => by rw [agreement_eq_probability]; exact ENNReal.toReal_nonneg
  have hsum_le_one : ∀ {α : Type} (μ : PMF α) {g : α → ℝ},
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) → ∑' x, (μ x).toReal * g x ≤ 1 := fun μ _ hg0 hg1 =>
    Probability.PMF.tsum_toReal_mul_le_of_support μ
      ((Probability.PMF.summable_toReal μ).of_nonneg_of_le
        (fun x => mul_nonneg ENNReal.toReal_nonneg (hg0 x))
        fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg1 x)) fun x _ => hg1 x
  have hsum_nonneg : ∀ {α : Type} (μ : PMF α) {g : α → ℝ},
      (∀ x, 0 ≤ g x) → 0 ≤ ∑' x, (μ x).toReal * g x :=
    fun μ _ hg0 => Probability.PMF.tsum_toReal_mul_nonneg μ fun x _ => hg0 x
  refine Probability.PMF.tsum_toReal_mul_le_affine_of_unit (gen n)
    (fun desc => hsum_nonneg (uniformQR desc) fun s => hsum_nonneg _ fun coins => hagr0 _ _ _)
    (fun desc => hsum_le_one (uniformQR desc)
      (fun s => hsum_nonneg _ fun coins => hagr0 _ _ _)
      fun s => hsum_le_one _ (fun coins => hagr0 _ _ _) fun coins => agreement_le_one _ _)
    (fun desc => hsum_nonneg (uniformQR desc) fun s => hsum_nonneg _ fun coins =>
      ENNReal.toReal_nonneg)
    (fun desc => hsum_le_one (uniformQR desc)
      (fun s => hsum_nonneg _ fun coins => ENNReal.toReal_nonneg)
      fun s => hsum_le_one _ (fun coins => ENNReal.toReal_nonneg)
        fun coins => Probability.PMF.toReal_apply_le_one _ _)
    fun desc hdesc => ?_
  refine Probability.PMF.tsum_toReal_mul_le_affine_of_unit (uniformQR desc)
    (fun s => hsum_nonneg _ fun coins => hagr0 _ _ _)
    (fun s => hsum_le_one _ (fun coins => hagr0 _ _ _) fun coins => agreement_le_one _ _)
    (fun s => hsum_nonneg _ fun coins => ENNReal.toReal_nonneg)
    (fun s => hsum_le_one _ (fun coins => ENNReal.toReal_nonneg)
      fun coins => Probability.PMF.toReal_apply_le_one _ _)
    fun s _ => ?_
  refine Probability.PMF.tsum_toReal_mul_le_affine_of_unit _
    (fun coins => hagr0 _ _ _) (fun coins => agreement_le_one _ _)
    (fun coins => ENNReal.toReal_nonneg) (fun coins => Probability.PMF.toReal_apply_le_one _ _)
    fun coins _ => ?_
  exact agreement_le_half_add_two_mul_decode desc (hsize n desc hdesc) s
    (fun query => evaluate (n, (desc.modulus,
      ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val), query) coins ^^ flip)

/-- The QR-world inversion game for `rabinGLInverter` averages the two sign-bit games `flip`. -/
private theorem qrSigned_eq_flip_mix (gen : BlumGen)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d degree n : ℕ) :
    let inv := rabinGLInverter evaluate c d degree
    let qrSigned : Game := (gen n).bind fun desc =>
      (uniformQR desc).bind fun s =>
        (ProbComp.eval (inv n (desc.modulus,
          ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val))).map fun x' =>
            decide (rabinEval desc.modulus x' =
              ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val)
    (qrSigned true).toReal =
      (1 / 2) * (qrInvertFlip gen evaluate c d degree false n true).toReal +
        (1 / 2) * (qrInvertFlip gen evaluate c d degree true n true).toReal := by
  intro inv qrSigned
  have hstep : qrSigned = (PMF.uniformOfFintype Bool).bind fun flip =>
      qrInvertFlip gen evaluate c d degree flip n := by
    simp only [qrSigned, qrInvertFlip, inv, rabinGLInverter, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, BitString.eval_sampleList, PMF.map_bind,
      PMF.pure_map, encNat_apply]
    have hinner : ∀ desc : BlumDesc,
        ((uniformQR desc).bind fun s =>
          (PMF.uniformOfFintype Bool).bind fun flip =>
            (BitString.uniformList (rabinCoinBudget c d n desc.modulus
              ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val)).bind fun coins =>
              (BitString.uniformList (maskCount desc.modulus.bits.length
                (precision degree desc.modulus.bits.length) * desc.modulus.bits.length)).bind
                fun masks =>
                  PMF.pure (decide (rabinEval desc.modulus (rabinCheckCandidates desc.modulus
                    ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val
                    (wordCandidates (fun query => evaluate (n, (desc.modulus,
                      ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val),
                      query) coins ^^ flip) desc.modulus.bits.length
                      (listRows (maskCount desc.modulus.bits.length
                        (precision degree desc.modulus.bits.length)) desc.modulus.bits.length masks)
                      (enumList (maskCount desc.modulus.bits.length
                        (precision degree desc.modulus.bits.length))))) =
                    ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val))) =
        (PMF.uniformOfFintype Bool).bind fun flip =>
          (uniformQR desc).bind fun s =>
            (BitString.uniformList (rabinCoinBudget c d n desc.modulus
              ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val)).bind fun coins =>
              (BitString.uniformList (maskCount desc.modulus.bits.length
                (precision degree desc.modulus.bits.length) * desc.modulus.bits.length)).map
                fun masks =>
                  decide (rabinEval desc.modulus (rabinCheckCandidates desc.modulus
                    ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val
                    (wordCandidates (fun query => evaluate (n, (desc.modulus,
                      ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val),
                      query) coins ^^ flip) desc.modulus.bits.length
                      (listRows (maskCount desc.modulus.bits.length
                        (precision degree desc.modulus.bits.length)) desc.modulus.bits.length masks)
                      (enumList (maskCount desc.modulus.bits.length
                        (precision degree desc.modulus.bits.length))))) =
                    ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val) := fun desc => by
      rw [PMF.bind_comm (uniformQR desc)]
      rfl
    simp_rw [hinner]
    rw [PMF.bind_comm (gen n)]
  rw [hstep, Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  simp [PMF.uniformOfFintype_apply, one_div, add_comm]

/-- Combining both sign bits bounds the guessing advantage of `rabinParityGame` by
`1 / precision + 4 * (succProbability (rabinInversionGame ...) + 5 / 2 ^ n)`. -/
private theorem guessingAdvantage_rabinParityGame_le {gen : BlumGen}
    (hsize : ∀ n, ∀ d ∈ (gen n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (P : ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ inp, ProbComp.eval (P inp.1 inp.2) =
      (BitString.uniformList (c * ((encRabinPredictorInput inp).length + 1) ^ d)).map
        (evaluate inp))
    (degree n : ℕ) :
    Game.guessingAdvantage (rabinParityGame gen P n) ≤
      (1 : ℝ≥0) / (precision degree n : ℝ≥0) +
        4 * (Game.succProbability
          (rabinInversionGame gen (rabinGLInverter evaluate c d degree) n) + 5 / 2 ^ n) := by
  let inv := rabinGLInverter evaluate c d degree
  let qrSigned : Game := (gen n).bind fun desc =>
    (uniformQR desc).bind fun s =>
      (ProbComp.eval (inv n (desc.modulus,
        ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val))).map fun x' =>
          decide (rabinEval desc.modulus x' =
            ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val)
  have hsplit := qrSigned_eq_flip_mix gen evaluate c d degree n
  have hadv : Game.advantage (rabinInversionGame gen inv n) qrSigned ≤ 5 / 2 ^ n := by
    unfold rabinInversionGame qrSigned
    peel_binds desc
    exact advantage_rabinSample_qr_le desc (hsize n desc desc_mem) fun y =>
      (ProbComp.eval (inv n (desc.modulus, y))).bind fun x' =>
        PMF.pure (decide (rabinEval desc.modulus x' = y))
  have hadv_r : |(rabinInversionGame gen inv n true).toReal - (qrSigned true).toReal| ≤
      5 / 2 ^ n := by
    have hcoe : (Game.advantage (rabinInversionGame gen inv n) qrSigned : ℝ) ≤ 5 / 2 ^ n := by
      exact_mod_cast hadv
    simpa only [Game.coe_advantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using hcoe
  have hclose_r : (qrSigned true).toReal ≤
      (rabinInversionGame gen (rabinGLInverter evaluate c d degree) n true).toReal + 5 / 2 ^ n := by
    dsimp only [inv] at hadv_r
    linarith [(abs_le.mp hadv_r).1]
  have hf := rabinParityGame_flip_le hsize P evaluate c d hrealize degree false n
  have ht := rabinParityGame_flip_le hsize P evaluate c d hrealize degree true n
  have hm_false : (rabinParityGame gen P n).map (fun b => b ^^ false) =
      rabinParityGame gen P n := by
    have hid : (fun b : Bool => b ^^ false) = id := funext fun b => by cases b <;> rfl
    rw [hid, PMF.map_id]
  have hm_true : ((rabinParityGame gen P n).map (fun b => b ^^ true) true).toReal =
      1 - (rabinParityGame gen P n true).toReal := by
    have hnot : (fun b : Bool => b ^^ true) = Bool.not := funext fun b => by cases b <;> rfl
    rw [hnot]
    change (Game.succProbability ((rabinParityGame gen P n).map Bool.not) : ℝ) = _
    rw [Game.succProbability_not, Game.failProbability_eq,
      NNReal.coe_sub (Game.succProbability_le_one _)]
    rfl
  rw [hm_false] at hf
  rw [hm_true] at ht
  have hnn_f : 0 ≤ (qrInvertFlip gen evaluate c d degree false n true).toReal :=
    ENNReal.toReal_nonneg
  have hnn_t : 0 ≤ (qrInvertFlip gen evaluate c d degree true n true).toReal :=
    ENNReal.toReal_nonneg
  have heps_nn : (0 : ℝ) ≤ 1 / (precision degree n : ℝ) := by positivity
  rw [← NNReal.coe_le_coe, Game.coe_guessingAdvantage]
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- **Goldreich–Levin hard-core bit for Rabin squaring on Blum moduli**: under `RabinOneWay gen`
(for generators whose prime factors have at least `n` bits), no uniform strict-PPT predictor can
predict `listDot mask s.bits` from `(N, s ^ 2 mod N, mask)` with nonnegligible bias. -/
theorem RabinOneWay.negligible_rabinParityGame {gen : BlumGen}
    (hsize : ∀ n, ∀ d ∈ (gen n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hRabin : RabinOneWay gen)
    {P : ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool}
    (hP : IsPPTOn encRabinPredictorInput encBool (fun input => P input.1 input.2)) :
    Negligible fun n => Game.guessingAdvantage (rabinParityGame gen P n) := by
  obtain ⟨c, d, evaluate, heval, hrealize⟩ := hP.exists_seeded_evaluator
  rw [negligible_iff_coe]
  intro k
  let inv := rabinGLInverter evaluate c d (k + 1)
  have _ := hRabin _ (isPPTOn_rabinGLInverter heval c d (k + 1))
  have hInv : Negligible fun n =>
      4 * (Game.succProbability (rabinInversionGame gen inv n) + 5 / 2 ^ n) := by negligible
  have htail : Filter.Tendsto (fun n : ℕ =>
      (n : ℝ) ^ k * (1 / (precision (k + 1) n : ℝ))) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : (n : ℝ) ^ k ≤ ((n : ℝ) + 1) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k
    have hprec : (precision (k + 1) n : ℝ) = ((n : ℝ) + 1) ^ (k + 1) := by
      simp [precision]
    rw [hprec, pow_succ]
    calc (n : ℝ) ^ k * (1 / (((n : ℝ) + 1) ^ k * ((n : ℝ) + 1)))
        ≤ ((n : ℝ) + 1) ^ k * (1 / (((n : ℝ) + 1) ^ k * ((n : ℝ) + 1))) := by gcongr
      _ = 1 / ((n : ℝ) + 1) := by field_simp
  have hsum := htail.add (negligible_iff_coe.mp hInv k)
  rw [add_zero] at hsum
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hsum
  have hbound : (Game.guessingAdvantage (rabinParityGame gen P n) : ℝ) ≤
      1 / (precision (k + 1) n : ℝ) +
        (4 * (Game.succProbability (rabinInversionGame gen inv n) + 5 / 2 ^ n) : ℝ) := by
    exact_mod_cast guessingAdvantage_rabinParityGame_le hsize P evaluate c d hrealize (k + 1) n
  calc (n : ℝ) ^ k * (Game.guessingAdvantage (rabinParityGame gen P n) : ℝ)
      ≤ (n : ℝ) ^ k * (1 / (precision (k + 1) n : ℝ) +
          (4 * (Game.succProbability (rabinInversionGame gen inv n) + 5 / 2 ^ n) : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (n : ℝ) ^ k * (1 / (precision (k + 1) n : ℝ)) +
          (n : ℝ) ^ k *
            (4 * (Game.succProbability (rabinInversionGame gen inv n) + 5 / 2 ^ n) : ℝ) := by
        ring

end Cslib.Crypto.BlumGoldwasser
