/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Security.Reduction
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Internal Statistical Oracle Hops, Tape Equivalence, and Uniform-Average Calculus for BBS+

Internal definitions and lemmas under `Cslib.Crypto.BBSPlusSig.Internal` providing the uniform
`ℝ≥0∞` average combinator `uAvg`, structured public-key exponent tuples `BBSKeyTuple`, unified
signing-response and forgery predicates (`bbsSignResp`, `bbsWinBase`, `bbsWinType`, `bbsUnusedE`),
statistical hops to `bbsUniformWordGame` and `bbsTapeFunctionOracle`, and tape-invariance /
unused-nonce probability bounds.

## Main definitions

* `Cslib.Crypto.BBSPlusSig.Internal.uAvg`: uniform `ℝ≥0∞` average over a finite type.
* `Cslib.Crypto.BBSPlusSig.Internal.BBSKeyTuple`: structured key-exponent tuple `(w₀, w₁, wi)` for
  `g₀, h₀, h_i`.
* `Cslib.Crypto.BBSPlusSig.Internal.bbsUniformWordGame`,
  `Cslib.Crypto.BBSPlusSig.Internal.bbsUniformWordGameType`: ideal-key uniform-nonce EUF-CMA game
  and its Type-1 / Type-2 split.
* `Cslib.Crypto.BBSPlusSig.Internal.bbsTapeFunctionOracle`: signing oracle reading nonces from a
  pre-sampled `Fin Q → ZMod q` tape.

## Main results

* `Cslib.Crypto.BBSPlusSig.Internal.bbsVectorEufCmaFixed_closeTo_uniform`: statistical distance
  from the real fixed-group EUF-CMA game to `bbsUniformWordGame`.
* `Cslib.Crypto.BBSPlusSig.Internal.runWith_bbsTapeWord_eq_uniform`: exact equivalence between
  uniform per-query nonces and a pre-sampled uniform tape.
* `Cslib.Crypto.BBSPlusSig.Internal.succProbability_type1_unused_le`: `qMax / q` bound on hitting
  any unused tape entry.
-/

public section

namespace Cslib.Crypto.BBSPlusSig.Internal

open Cslib.Crypto.BBSPlusSig Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF BonehBoyenSig

/-! ### Uniform `ℝ≥0∞` average calculus (`uAvg`) -/

/-- Uniform average of an `ℝ≥0∞`-valued function over a finite type `α`. -/
@[expose] noncomputable def uAvg (α : Type) [Fintype α] (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ a : α, (↑(Fintype.card α) : ℝ≥0∞)⁻¹ * f a

/-- Uniform average of a constant equals that constant on any nonempty finite type. -/
@[scoped simp]
theorem uAvg_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ≥0∞) :
    uAvg α (fun _ => c) = c := by
  dsimp only [uAvg]
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

/-- Uniform average of zero is zero. -/
@[scoped simp]
theorem uAvg_zero (α : Type) [Fintype α] : uAvg α (fun _ => 0) = 0 := by
  simp [uAvg]

/-- Uniform average distributes over addition. -/
@[scoped simp]
theorem uAvg_add {α : Type} [Fintype α] (f g : α → ℝ≥0∞) :
    uAvg α (fun a => f a + g a) = uAvg α f + uAvg α g := by
  simp [uAvg, mul_add, Finset.sum_add_distrib]

/-- Uniform average pulls out a constant left factor. -/
theorem uAvg_const_mul {α : Type} [Fintype α] (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    uAvg α (fun a => c * f a) = c * uAvg α f := by
  dsimp only [uAvg]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Pointwise monotonicity of `uAvg`. -/
theorem uAvg_mono {α : Type} [Fintype α] {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) :
    uAvg α f ≤ uAvg α g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) zero_le

/-- Pointwise congruence of `uAvg`. -/
theorem uAvg_congr {α : Type} [Fintype α] {f g : α → ℝ≥0∞} (h : ∀ a, f a = g a) :
    uAvg α f = uAvg α g :=
  Finset.sum_congr rfl fun a _ => congrArg _ (h a)

/-- A uniform average of terms bounded by `c` is at most `c`. -/
theorem uAvg_le_const {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : ∀ a, f a ≤ c) : uAvg α f ≤ c :=
  (uAvg_mono hf).trans_eq (uAvg_const c)

/-- Commuting two nested uniform averages. -/
theorem uAvg_comm {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ≥0∞) :
    uAvg α (fun a => uAvg β (f a)) = uAvg β (fun b => uAvg α (fun a => f a b)) := by
  dsimp only [uAvg]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Commuting a uniform average with a finite sum. -/
theorem uAvg_sum_comm {α ι : Type} [Fintype α] [Fintype ι] (f : α → ι → ℝ≥0∞) :
    uAvg α (fun a => ∑ j : ι, f a j) = ∑ j : ι, uAvg α (fun a => f a j) := by
  dsimp only [uAvg]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Commuting a weighted `tsum` with a uniform average. -/
theorem uAvg_tsum_comm {ι α : Type} [Fintype α] (p : ι → ℝ≥0∞) (f : ι → α → ℝ≥0∞) :
    (∑' i : ι, p i * uAvg α (f i)) = uAvg α (fun a => ∑' i : ι, p i * f i a) := by
  simp_rw [uAvg, Finset.mul_sum, mul_left_comm (p _)]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact Finset.sum_congr rfl fun _ _ => ENNReal.tsum_mul_left

/-- Reindexing a uniform average along an equivalence `e : α ≃ β`. -/
theorem uAvg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ≥0∞) :
    uAvg β f = uAvg α (fun a => f (e a)) := by
  dsimp only [uAvg]
  rw [Fintype.card_congr e.symm]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

/-- Expressing `((PMF.uniformOfFintype α).bind f) y` as a `uAvg`. -/
theorem uAvg_bind_apply {α β : Type} [Fintype α] [Nonempty α] (f : α → PMF β) (y : β) :
    ((PMF.uniformOfFintype α).bind f) y = uAvg α (fun a => f a y) := by
  simp [uAvg, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]

/-- Product factorization of `uAvg` over `α × β`. -/
theorem uAvg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ≥0∞) :
    uAvg (α × β) f = uAvg α (fun a => uAvg β (fun b => f (a, b))) := by
  dsimp only [uAvg]
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  by_cases ha : Fintype.card α = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp ha
    simp
  · rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr ha)) (Or.inl (ENNReal.natCast_ne_top _))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _

/-- Re-randomizing coordinate `i₀` inside a uniform average over `Fin m → α`. -/
theorem uAvg_pi_update {α : Type} [Fintype α] [Nonempty α] {m : ℕ} (i₀ : Fin m)
    (f : (Fin m → α) → ℝ≥0∞) :
    uAvg (Fin m → α) f =
      uAvg (Fin m → α) (fun x => uAvg α (fun v => f (Function.update x i₀ v))) := by
  let swap : (Fin m → α) × α ≃ (Fin m → α) × α :=
    ⟨fun ⟨x, v⟩ => (Function.update x i₀ v, x i₀),
     fun ⟨x, v⟩ => (Function.update x i₀ v, x i₀),
     fun ⟨_, _⟩ => Prod.ext (by simp) (by simp),
     fun ⟨_, _⟩ => Prod.ext (by simp) (by simp)⟩
  rw [← uAvg_congr fun x => uAvg_const (α := α) (f x),
    ← uAvg_prod (fun p : (Fin m → α) × α => f p.1),
    uAvg_equiv swap (fun p : (Fin m → α) × α => f p.1), uAvg_prod]
  rfl

/-- Excluding at most one bad value `vBad` in `ZMod q` costs at most `q⁻¹ * c`. -/
theorem uAvg_zmod_le_of_one_bad {q : ℕ} [NeZero q] (c : ℝ≥0∞) (P : ZMod q → Bool)
    (vBad : ZMod q) (hgood : ∀ v : ZMod q, v ≠ vBad → P v = true) :
    c ≤ uAvg (ZMod q) (fun v => if P v = true then c else 0) + (q : ℝ≥0∞)⁻¹ * c := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ =>
    show (q : ℝ≥0∞)⁻¹ * c ≤ (q : ℝ≥0∞)⁻¹ * (if P v = true then c else 0) +
        if v = vBad then (q : ℝ≥0∞)⁻¹ * c else 0 by
      by_cases hv : v = vBad <;> simp [hv, hgood]
  rw [show (∑ _v : ZMod q, (q : ℝ≥0∞)⁻¹ * c) = c from by
        simpa [uAvg, ZMod.card] using uAvg_const (α := ZMod q) c,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ vBad] at hs
  simpa [uAvg, ZMod.card] using hs

/-- Union bound for a uniform `Fin qMax → ZMod q` tape avoiding `-x`. -/
theorem uAvg_badGood_es_le {q : ℕ} [NeZero q] (qMax : ℕ) (x : ZMod q) :
    uAvg (Fin qMax → ZMod q) (fun es => if ∀ j : Fin qMax, x + es j ≠ 0 then 0 else 1) ≤
      (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  refine (uAvg_mono fun es => show _ ≤ ∑ j : Fin qMax, if x + es j = 0 then (1 : ℝ≥0∞) else 0 by
    by_cases h : ∀ j : Fin qMax, x + es j ≠ 0
    · simp [h]
    · push Not at h
      rcases h with ⟨j, hj⟩
      rw [ite_eq_right fun hall => hall j hj]
      exact (le_of_eq (by simp [hj])).trans
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))).trans ?_
  rw [uAvg_sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => (q : ℝ≥0∞)⁻¹) fun j _ => ?_).trans_eq (by simp)
  rw [uAvg_pi_update j]
  exact uAvg_le_const fun es => by
    simp only [uAvg, ZMod.card, Function.update_self, add_eq_zero_iff_eq_neg', mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]

/-! ### Structured key tuples, unified signing responses, and forgery predicates -/

/-- Key-exponent tuple `(w₀, w₁, wi)` determining `(g₀, h₀, h_1, …, h_r)` in `G₀`. -/
@[ext]
structure BBSKeyTuple (q r : ℕ) where
  /-- Exponent of `g₀`. -/
  w₀ : ZMod q
  /-- Exponent of `h₀`. -/
  w₁ : ZMod q
  /-- Exponents of `h_1, …, h_r`. -/
  wi : Fin r → ZMod q

/-- Product equivalence witnessing finiteness of `BBSKeyTuple q r`. -/
@[expose] def bbsKeyTupleProdEquiv (q r : ℕ) :
    BBSKeyTuple q r ≃ ZMod q × ZMod q × (Fin r → ZMod q) where
  toFun w := (w.w₀, w.w₁, w.wi)
  invFun := fun ⟨w₀, w₁, wi⟩ => ⟨w₀, w₁, wi⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (q r : ℕ) [NeZero q] : Fintype (BBSKeyTuple q r) :=
  Fintype.ofEquiv _ (bbsKeyTupleProdEquiv q r).symm

instance (q r : ℕ) : Nonempty (BBSKeyTuple q r) := ⟨⟨0, 0, fun _ => 0⟩⟩

/-- Encoded `(d, pkWord)` input handed to a BBS+ word forger. -/
@[expose] noncomputable def bbsAdvInput (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pkWord : List Bool) : List Bool :=
  encProd P.G₀.encDesc encBits (d, pkWord)

/-- Extract a `BBSKeyTuple` from a flat `Fin (r + 3) → ZMod q` keygen vector. -/
@[expose] def bbsKeyVecToTuple {q r : ℕ} (v : Fin (r + 3) → ZMod q) : BBSKeyTuple q r :=
  ⟨v 0, v 1, fun i => v ⟨i.val + 3, by omega⟩⟩

/-- Predicate classifying a forged signature word as Type-1 (`x + e = 0` or `e ∉ queriedEs`). -/
@[expose] def bbsIsType1E (q : ℕ) (x : ZMod q) (sigWord : List Bool)
    (queriedEs : List (ZMod q)) : Bool :=
  match sigPayloadDecoder.decode sigWord with
  | none => false
  | some ⟨_, eNat, _⟩ =>
    let e : ZMod q := (eNat : ZMod q)
    decide (x + e = 0 ∨ e ∉ queriedEs)

/-- Predicate indicating that the forged signature's exponent collides with an unused tape entry. -/
@[expose] def bbsUnusedE (q : ℕ) {qMax : ℕ} (es : Fin qMax → ZMod q) :
    (List Bool × List Bool) × List (ZMod q × List Bool) → Bool
  | ⟨⟨_, sigWord⟩, queried⟩ =>
    (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
      decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)

section KeyAndGames

variable (P : BiDecodablePairingGroupFamily)

/-- Algebraic BBS+ parameters for key-exponent tuple `w`. -/
@[expose] noncomputable def bbsRedKeyParams (d : P.G₀.Desc) {r : ℕ}
    (w : BBSKeyTuple (P.G₀.order d) r) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r :=
  toBBSParams P.toPairingGroupFamily d r (w.w₀ • P.G₀.generator d)
    (w.w₁ • P.G₀.generator d) (fun i => w.wi i • P.G₀.generator d)

/-- Encoded BBS+ public-key payload for secret exponent `x` and key-exponent tuple `w`. -/
@[expose] noncomputable def bbsRedKeyPK (d : P.G₀.Desc) {r : ℕ}
    (x : ZMod (P.G₀.order d)) (w : BBSKeyTuple (P.G₀.order d) r) : List Bool :=
  let params := bbsRedKeyParams P d w
  encPKPayloadWord ⟨⟨P.G₀.encode d params.g₀, P.G₀.encode d params.h₀,
    List.ofFn fun i => P.G₀.encode d (params.h i)⟩, P.G₁.encode d (x • P.G₁.generator d)⟩

/-- Forger instantiated on the public key for secret `x` and key-exponent tuple `w`. -/
@[expose] noncomputable def bbsAdvAt (d : P.G₀.Desc) {r : ℕ} (n : ℕ) (adversary : Forger)
    (x : ZMod (P.G₀.order d)) (w : BBSKeyTuple (P.G₀.order d) r) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  adversary n (bbsAdvInput P.toPairingGroupFamily d (bbsRedKeyPK P d x w))

/-- Query-bound hypothesis for a BBS+ word forger on all key tuples `(x, w)` at descriptor `d`. -/
@[expose] def BBSKeyQB (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger) : Prop :=
  ∀ (x : ZMod (P.G₀.order d)) (w : BBSKeyTuple (P.G₀.order d) r),
    (bbsAdvAt P d n adversary x w).IsQueryBounded qMax

private noncomputable def bbsRedKeySK (d : P.G₀.Desc) {r : ℕ}
    (x : ZMod (P.G₀.order d)) (w : BBSKeyTuple (P.G₀.order d) r) : List Bool :=
  let params := bbsRedKeyParams P d w
  encSKPayloadWord ⟨⟨P.G₀.encode d params.g₀, P.G₀.encode d params.h₀,
    List.ofFn fun i => P.G₀.encode d (params.h i)⟩, x.val⟩

/-- Word-level signature response for message `m`, exponent `e`, and raw blinding `sRaw`. -/
noncomputable def bbsSignResp (d : P.G₀.Desc) {r : ℕ}
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d))
    (e : ZMod (P.G₀.order d)) (sRaw : ℕ) : List Bool :=
  if x + e = 0 then []
  else
    let s : ZMod (P.G₀.order d) := (sRaw : ZMod (P.G₀.order d))
    encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e s).A, e.val, s.val⟩

/-- `bbsSignResp` returns the encoded signature word when `x + e ≠ 0`. -/
theorem bbsSignResp_of_ne (d : P.G₀.Desc) {r : ℕ}
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d))
    {e : ZMod (P.G₀.order d)} (h : x + e ≠ 0) (sRaw : ℕ) :
    let s : ZMod (P.G₀.order d) := (sRaw : ZMod (P.G₀.order d))
    bbsSignResp P d params x m e sRaw =
      encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e s).A, e.val, s.val⟩ := by
  simp [bbsSignResp, h]

/-- Base adaptive EUF-CMA winning predicate on a `(msgWord, sigWord)` forgery and queried list. -/
@[expose] noncomputable def bbsWinBase (d : P.G₀.Desc) (r : ℕ)
    (pkWord msgWord sigWord : List Bool) (queriedMsgs : List (List Bool)) : Bool :=
  isMsgVector (P.G₀.order d) r msgWord && !queriedMsgs.contains msgWord &&
    bbsVectorVerify P d r pkWord msgWord sigWord

/-- Type-stratified (`isType1 = true` for Type-1, `false` for Type-2) EUF-CMA winning predicate. -/
@[expose] noncomputable def bbsWinType (d : P.G₀.Desc) (r : ℕ) (pkWord : List Bool)
    (x : ZMod (P.G₀.order d)) (isType1 : Bool) :
    (List Bool × List Bool) × List (ZMod (P.G₀.order d) × List Bool) → Bool
  | ⟨⟨msgWord, sigWord⟩, queried⟩ =>
    bbsWinBase P d r pkWord msgWord sigWord (queried.map Prod.snd) &&
      (bbsIsType1E (P.G₀.order d) x sigWord (queried.map Prod.fst) == isType1)

/-! ### Statistical oracle hops from real EUF-CMA to uniform-nonce and tape games -/

/-- Ideal signing oracle drawing each query's nonce `e` uniformly from `ZMod q`. -/
noncomputable def bbsUniformFunctionOracle (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (req : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d) × List Bool)) PMF (List Bool) := fun queried =>
  let q := P.G₀.order d
  match decodeMsgVector q r req.2 with
  | none => PMF.pure ([], queried)
  | some m =>
    (PMF.uniformOfFintype (ZMod q)).bind fun e =>
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        (bbsSignResp P d params x m e sRaw, (e, req.2) :: queried)

/-- Ideal-key, uniform-nonce adaptive EUF-CMA game for word-level BBS+ vector signatures. -/
noncomputable def bbsUniformWordGame (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v =>
    let x := v 2
    let params := bbsRedKeyParams P d (bbsKeyVecToTuple v)
    let pkWord := bbsRedKeyPK P d x (bbsKeyVecToTuple v)
    (ProbOracleComp.runWith (bbsUniformFunctionOracle P n d r params x)
      (adversary n (bbsAdvInput P.toPairingGroupFamily d pkWord)) []).map
      fun ((msgWord, sigWord), queried) =>
        bbsWinBase P d r pkWord msgWord sigWord (queried.map Prod.snd)

/-- Type-1 (`isType1 = true`) and Type-2 (`isType1 = false`) sub-games of `bbsUniformWordGame`. -/
@[expose] noncomputable def bbsUniformWordGameType (d : P.G₀.Desc) (r : ℕ) (adversary : Forger)
    (n : ℕ) (isType1 : Bool) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v =>
    let x := v 2
    let params := bbsRedKeyParams P d (bbsKeyVecToTuple v)
    let pkWord := bbsRedKeyPK P d x (bbsKeyVecToTuple v)
    (ProbOracleComp.runWith (bbsUniformFunctionOracle P n d r params x)
      (adversary n (bbsAdvInput P.toPairingGroupFamily d pkWord)) []).map
      (bbsWinType P d r pkWord x isType1)

private theorem bbsUniformFunctionOracle_closeTo_signing (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    (w : BBSKeyTuple (P.G₀.order d) r) (x : ZMod (P.G₀.order d)) (req : Unit × List Bool)
    (st : List (ZMod (P.G₀.order d) × List Bool)) :
    let q := P.G₀.order d
    let params := bbsRedKeyParams P d w
    let skWord := encSKPayloadWord ⟨⟨P.G₀.encode d params.g₀, P.G₀.encode d params.h₀,
      List.ofFn fun i => P.G₀.encode d (params.h i)⟩, x.val⟩
    CloseTo ((bbsUniformFunctionOracle P n d r params x req st).map
        (Prod.map id (List.map Prod.snd)))
      (ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector q r)
        (bbsVectorSign P.toDecodablePairingGroupFamily n d r) skWord req (st.map Prod.snd)))
      ((1 / 2 ^ n + 1 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q params skWord
  dsimp only [bbsUniformFunctionOracle, SignatureScheme.signingOracleOn]
  rw [isMsgVector_eq_isSome_decodeMsgVector]
  cases hm : decodeMsgVector q r req.2 with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
    exact (CloseTo.refl _).mono bot_le
  | some m =>
    let f (e : ZMod q) : PMF (List Bool × List (List Bool)) :=
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        (bbsSignResp P d params x m e sRaw, req.2 :: st.map Prod.snd)
    let g (z : ZMod q) : PMF (List Bool × List (List Bool)) :=
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        let e := (if z + x = 0 then 1 else z + x) - x
        (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
          e.val, (sRaw : ZMod q).val⟩, req.2 :: st.map Prod.snd)
    have hmapL : ((PMF.uniformOfFintype (ZMod q)).bind fun e =>
          (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
            (bbsSignResp P d params x m e sRaw, (e, req.2) :: st)).map
          (Prod.map id (List.map Prod.snd)) = (PMF.uniformOfFintype (ZMod q)).bind f := by
      rw [PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun e => by rw [PMF.map_comp]; rfl)
    have hrhs : ProbComp.eval (do
          let sig ← bbsVectorSign P.toDecodablePairingGroupFamily n d r skWord req.2
          return (sig, req.2 :: st.map Prod.snd)) =
        ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)).bind g := by
      rw [ProbComp.eval_bind, congrArg (bbsVectorSign _ n d r skWord)
        (encodeMsgVector_eq_of_decode_eq_some hm), bbsVectorSign_eval_eq, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun _ => by
        simp only [ProbComp.eval_pure, g, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
        rfl)
    simp only [Option.isSome_some, ↓reduceIte]
    rw [hmapL, hrhs, ENNReal.coe_add, add_comm]
    have hhop1 : CloseTo ((PMF.uniformOfFintype (ZMod q)).bind f)
        ((PMF.uniformOfFintype (ZMod q)).bind g) (q : ℝ≥0∞)⁻¹ := by
      simpa only [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card] using
        Cslib.Interactive.CloseTo.bind_of_eq_on (PMF.uniformOfFintype (ZMod q)) f g {-x}
          fun e _ hne => by
            have h0 : x + e ≠ 0 := fun h => hne (add_eq_zero_iff_eq_neg'.mp h)
            simp [f, g, bbsSignResp_of_ne P d params x m h0, show e + x ≠ 0 by rwa [add_comm], q]
    exact (hhop1.trans ((P.G₀.closeTo_uniform_sampleExp n d).bind_left g)).mono (le_of_eq (by
      simp [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hprime.elim.ne_zero), add_comm, q]))

private noncomputable def bbsIdealKeyCont (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ)
    (x : ZMod (P.G₀.order d)) (w : BBSKeyTuple (P.G₀.order d) r) : Game :=
  let pkWord := bbsRedKeyPK P d x w
  (ProbOracleComp.runWith (fun req queried => ProbComp.eval
    (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
      (bbsVectorSign P.toDecodablePairingGroupFamily n d r)
      (bbsRedKeySK P d x w) req queried))
    (adversary n (bbsAdvInput P.toPairingGroupFamily d pkWord)) []).map
    fun ((msgWord, sigWord), queried) => bbsWinBase P d r pkWord msgWord sigWord queried

/-- Statistical closeness of `bbsUniformWordGame` and the real fixed-group adaptive EUF-CMA game
for a `Q`-query forger (accounting for the `1 / q` keygen remap of `x = 0` to `1`). -/
theorem bbsVectorEufCmaFixed_closeTo_uniform (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ)
    (adversary : Forger)
    (hQ : ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (x : ZMod (P.G₀.order d)),
      (adversary n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
        P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d (x • P.G₁.generator d)⟩))).IsQueryBounded Q) :
    CloseTo (bbsUniformWordGame P d r adversary n)
      ((ProbComp.eval (bbsVectorKeyGen P.toDecodablePairingGroupFamily d r n)).bind
        fun (pkWord, skWord) =>
          (ProbOracleComp.runWith
            (fun req queried => ProbComp.eval
              (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
                (bbsVectorSign P.toDecodablePairingGroupFamily n d r) skWord req queried))
            (adversary n (encProd P.G₀.encDesc encBits (d, pkWord))) []).map
            fun ((msgWord, sigWord), queried) =>
              isMsgVector (P.G₀.order d) r msgWord &&
                !queried.contains msgWord &&
                bbsVectorVerify P d r pkWord msgWord sigWord)
      ((((r + 3 : ℕ) : ℝ≥0) / 2 ^ n +
        (Q : ℝ≥0) * (1 / 2 ^ n + 1 / (P.G₀.order d : ℝ≥0)) +
        1 / (P.G₀.order d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let cont (x : ZMod q) (w : BBSKeyTuple q r) := bbsIdealKeyCont P d r adversary n x w
  have hhop1 : CloseTo (bbsUniformWordGame P d r adversary n)
      ((PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v => cont (v 2) (bbsKeyVecToTuple v))
      (((Q : ℝ≥0) * (1 / 2 ^ n + 1 / (q : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
    refine CloseTo.bind_right _ fun v _ => ?_
    let params := bbsRedKeyParams P d (bbsKeyVecToTuple v)
    have hrun := ProbOracleComp.closeTo_runWith_map_of_isQueryBounded
      (bbsUniformFunctionOracle P n d r params (v 2))
      (fun req queried => ProbComp.eval
        (SignatureScheme.signingOracleOn (isMsgVector q r)
          (bbsVectorSign P.toDecodablePairingGroupFamily n d r)
          (bbsRedKeySK P d (v 2) (bbsKeyVecToTuple v)) req queried))
      (List.map Prod.snd) _ (bbsUniformFunctionOracle_closeTo_signing P n d r _ (v 2))
      (hQ params.g₀ params.h₀ params.h (v 2)) []
    rw [List.map_nil] at hrun
    have hmap := CloseTo.map hrun (fun ((msgWord, sigWord), queried) =>
      bbsWinBase P d r (bbsRedKeyPK P d (v 2) (bbsKeyVecToTuple v)) msgWord sigWord queried)
    rw [PMF.map_comp] at hmap
    exact hmap.mono (by simp [ENNReal.coe_mul, q])
  have hhop2 : CloseTo
      ((PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v => cont (v 2) (bbsKeyVecToTuple v))
      ((PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v =>
        cont (if v 2 = 0 then 1 else v 2) (bbsKeyVecToTuple v))
      (q : ℝ≥0∞)⁻¹ := by
    have hmeas : (PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).toOuterMeasure {v | v 2 = 0} =
        (q : ℝ≥0∞)⁻¹ := by
      have hmap := congrArg (fun μ : PMF (ZMod q) => μ.toOuterMeasure {0})
        (PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (r + 3) => ZMod q) 2)
      rwa [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton,
        PMF.uniformOfFintype_apply, ZMod.card] at hmap
    exact (Cslib.Interactive.CloseTo.bind_of_eq_on (PMF.uniformOfFintype (Fin (r + 3) → ZMod q))
      _ _ {v | v 2 = 0} fun v _ hne => by rw [ite_eq_right (show v 2 ≠ 0 from hne)]).mono hmeas.le
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hprime.elim.ne_zero
  have hhop3 := (P.G₀.closeTo_replicateFin_sampleExp n d (r + 3)).bind_left
    fun v => cont (if v 2 = 0 then 1 else v 2) (bbsKeyVecToTuple v)
  rw [PMF.bind_map] at hhop3
  rw [bbsVectorKeyGen_eval_eq, ← ProbComp.eval_pi_eq_piFin, ← OracleComp.replicateFin_eq_pi,
    PMF.bind_map]
  exact ((hhop1.trans hhop2).trans hhop3).mono (le_of_eq (by
    simp only [ENNReal.coe_add, one_div, ENNReal.coe_inv hq0, q]
    ac_rfl))

/-- Splitting `bbsUniformWordGame` into its Type-1 and Type-2 forgery sub-games. -/
theorem bbsUniformWordGame_apply_true_le_type1_add_type2 (d : P.G₀.Desc) (r : ℕ)
    (adversary : Forger) (n : ℕ) :
    (bbsUniformWordGame P d r adversary n) true ≤
      (bbsUniformWordGameType P d r adversary n true) true +
        (bbsUniformWordGameType P d r adversary n false) true := by
  dsimp only [bbsUniformWordGame, bbsUniformWordGameType]
  simp_rw [uAvg_bind_apply, ← uAvg_add]
  refine uAvg_mono fun v => Probability.PMF.map_true_le_add _ fun ⟨⟨_, sW⟩, st⟩ _ h => ?_
  dsimp only [bbsWinType] at h ⊢
  cases hb : bbsIsType1E (P.G₀.order d) (v 2) sW (st.map Prod.fst) <;> simp [h]

end KeyAndGames

/-! ### Tape-based signing oracle, equivalence, invariants, and unused-index bound -/

/-- Membership of `eStar` in the queried-exponent log under the tape-prefix invariant. -/
theorem bbsTapeWord_queriedEs_iff {q Q : ℕ} (es : Fin Q → ZMod q)
    (st : List (ZMod q × List Bool))
    (hinv : (st.map Prod.fst).reverse = (List.ofFn fun i : Fin Q => es i).take st.length)
    (eStar : ZMod q) :
    eStar ∈ st.map Prod.fst ↔ ∃ k : Fin Q, k.val < st.length ∧ es k = eStar := by
  rw [← List.mem_reverse, hinv, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hei⟩
    simp only [List.length_take, List.length_ofFn, lt_min_iff] at hi
    exact ⟨⟨i, hi.2⟩, hi.1, by simpa [List.getElem_take, List.getElem_ofFn] using hei⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.val, by simp [List.length_take, List.length_ofFn, hk, k.isLt],
      by simp [List.getElem_take]⟩

section TapeOracle

variable (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
  (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
  (x : ZMod (P.G₀.order d))

private noncomputable def bbsTapeListOracle (req : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d) × List Bool) × List (ZMod (P.G₀.order d))) PMF
      (List Bool) := fun (queried, rest) =>
  match decodeMsgVector (P.G₀.order d) r req.2 with
  | none => PMF.pure ([], (queried, rest))
  | some m =>
    (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
      (bbsSignResp P d params x m (rest.headD 0) sRaw,
        ((rest.headD 0, req.2) :: queried, rest.tail))

/-- Signing oracle reading the `k`-th query exponent from a pre-sampled tape `es : Fin Q → ZMod q`.
-/
noncomputable def bbsTapeFunctionOracle {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    (req : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d) × List Bool)) PMF (List Bool) := fun queried =>
  match decodeMsgVector (P.G₀.order d) r req.2 with
  | none => PMF.pure ([], queried)
  | some m =>
    let e := if h : queried.length < Q then es ⟨queried.length, h⟩ else 0
    (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
      (bbsSignResp P d params x m e sRaw, (e, req.2) :: queried)

/-- `bbsTapeFunctionOracle` returns `([], queried)` on an ill-formed message word. -/
theorem bbsTapeFunctionOracle_none {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {req : Unit × List Bool} (hm : decodeMsgVector (P.G₀.order d) r req.2 = none)
    (queried : List (ZMod (P.G₀.order d) × List Bool)) :
    bbsTapeFunctionOracle P n d r params x es req queried = PMF.pure ([], queried) := by
  simp [bbsTapeFunctionOracle, hm]

/-- `bbsTapeFunctionOracle` step equation on a well-formed message word. -/
theorem bbsTapeFunctionOracle_some {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {req : Unit × List Bool} {m : Fin r → ZMod (P.G₀.order d)}
    (hm : decodeMsgVector (P.G₀.order d) r req.2 = some m)
    (queried : List (ZMod (P.G₀.order d) × List Bool)) :
    let e := if h : queried.length < Q then es ⟨queried.length, h⟩ else 0
    bbsTapeFunctionOracle P n d r params x es req queried =
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        (bbsSignResp P d params x m e sRaw, (e, req.2) :: queried) := by
  simp [bbsTapeFunctionOracle, hm]

private theorem runWith_bbsTapeList_take {α : Type} :
    ∀ {k : ℕ} {prog : FunctionOracleComp Unit α}, prog.IsQueryBounded k →
      ∀ (queried : List (ZMod (P.G₀.order d) × List Bool))
        (rest : List (ZMod (P.G₀.order d))), k ≤ rest.length →
      (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog (queried, rest)).map
          (fun (a, s') => (a, s'.1)) =
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
            (queried, rest.take k)).map
          (fun (a, s') => (a, s'.1))
  | _, _, hQ, queried, rest, hk => by
    induction hQ generalizing queried rest with
    | pure a k => simp
    | liftBind q cont k hq ih =>
      rcases q with m | extQ
      · simp only [Sum.elim_inl, add_zero, ProbOracleComp.runWith_eq_run_interpret, interp_norm,
          pmf_norm, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun v => by
          simpa only [← ProbOracleComp.runWith_eq_run_interpret] using ih v queried rest hk)
      · simp only [Sum.elim_inr] at hk ⊢
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeListOracle]
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none =>
          simp only [PMF.pure_bind]
          have h1 := ih [] queried rest (by omega)
          have h2 := ih [] queried (rest.take (k + 1)) (by rw [List.length_take]; omega)
          simp only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] at h1 h2
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ k)] at h2
          exact h1.trans h2.symm
        | some msg =>
          cases rest with
          | nil => simp at hk
          | cons a tl =>
            simp only [List.headD_cons, List.take_succ_cons, List.tail_cons, PMF.bind_map]
            refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun sRaw => ?_)
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run,
              Function.comp_def] using ih _ _ tl (Nat.le_of_succ_le_succ hk)

private theorem bbsTapeList_drop_last_uniform {α : Type} {k : ℕ}
    (prog : FunctionOracleComp Unit α) (hQ : prog.IsQueryBounded k)
    (queried : List (ZMod (P.G₀.order d) × List Bool)) :
    (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) =
      (PMF.uniformOfFintype (Fin k → ZMod (P.G₀.order d))).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) := by
  let e := Fin.snocEquiv (fun _ : Fin (k + 1) => ZMod (P.G₀.order d))
  rw [← show (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).map
        (fun es : Fin (k + 1) → ZMod (P.G₀.order d) => fun i : Fin k => es i.castSucc) =
        PMF.uniformOfFintype (Fin k → ZMod (P.G₀.order d)) by
      rw [show (fun es : Fin (k + 1) → ZMod (P.G₀.order d) =>
          fun i : Fin k => es i.castSucc) = Prod.snd ∘ e.symm from funext fun _ => rfl,
        ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e.symm, PMF.uniformOfFintype_prod_map_snd],
    PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun es => ?_)
  rw [runWith_bbsTapeList_take P n d r params x hQ queried (List.ofFn es) (by simp),
    show (List.ofFn es).take k = List.ofFn fun i : Fin k => es i.castSucc from
      List.ext_getElem (by simp) fun i _ _ => by
        simp only [List.getElem_take, List.getElem_ofFn]
        rfl]
  rfl

private theorem runWith_bbsTapeList_eq_uniform {α : Type} :
    ∀ {k : ℕ} {prog : FunctionOracleComp Unit α}, prog.IsQueryBounded k →
      ∀ (queried : List (ZMod (P.G₀.order d) × List Bool)),
      (PMF.uniformOfFintype (Fin k → ZMod (P.G₀.order d))).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) =
      ProbOracleComp.runWith (bbsUniformFunctionOracle P n d r params x) prog queried
  | _, _, hQ, queried => by
    induction hQ generalizing queried with
    | pure a k => simp
    | liftBind q cont k hq ih =>
      rcases q with m | extQ
      · rw [show k + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inl m) = k from rfl]
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        pmf_swap with v
        simpa only [← ProbOracleComp.runWith_eq_run_interpret] using ih v queried
      · rw [show k + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inr extQ) = k + 1 from rfl]
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeListOracle,
          bbsUniformFunctionOracle]
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none =>
          simp only [PMF.pure_bind]
          have hd := bbsTapeList_drop_last_uniform P n d r params x (cont []) (hq []) queried
          simp only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] at hd
          rw [hd]
          simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih [] queried
        | some msg =>
          dsimp only
          simp only [pmf_norm, Function.comp_def]
          let body (e₀ : ZMod (P.G₀.order d)) (rest : List (ZMod (P.G₀.order d))) :=
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun sRaw =>
              ((OracleComp.interpret (OracleComp.sumHandler
                (fun n => StateT.lift (ProbComp.unifOracle n))
                (bbsTapeListOracle P n d r params x))
                (cont (bbsSignResp P d params x msg e₀ sRaw))
                ((e₀, extQ.2) :: queried, rest)).map fun x => (x.1, x.2.1))
          rw [show ((PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).bind fun es =>
                body ((List.ofFn es).headD 0) (List.ofFn es).tail) =
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun e₀ =>
                (PMF.uniformOfFintype (Fin k → ZMod (P.G₀.order d))).bind fun es =>
                  body e₀ (List.ofFn es) by
            relabel_uniform ← (Fin.consEquiv (fun _ : Fin (k + 1) => ZMod (P.G₀.order d))) with p
            rcases p with ⟨e₀, es⟩
            simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
              List.headD_cons, List.tail_cons]]
          refine congrArg (PMF.bind _) (funext fun e₀ => ?_)
          dsimp only [body]
          pmf_swap with sRaw
          simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih _ _

private theorem runWith_bbsTapeList_eq_tapeWord {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {α : Type} (prog : FunctionOracleComp Unit α)
    (queried : List (ZMod (P.G₀.order d) × List Bool)) :
    (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
        (queried, (List.ofFn es).drop queried.length)).map (fun (a, s') => (a, s'.1)) =
      ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog queried := by
  refine ProbOracleComp.runWith_map_state_of_invariant _ _ Prod.fst
    (fun (q, rest) => rest = (List.ofFn es).drop q.length) ?_ ?_ prog _ rfl
  · rintro req ⟨q, rest⟩ rfl a ⟨q', rest'⟩ hmem
    dsimp only [bbsTapeListOracle] at hmem
    cases hm : decodeMsgVector (P.G₀.order d) r req.2 with
    | none =>
      simp only [hm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl, rfl⟩
      rfl
    | some msg =>
      simp only [hm, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨_, _, hs⟩
      rcases Prod.mk.inj (Prod.mk.inj hs).2 with ⟨rfl, rfl⟩
      simp [List.tail_drop]
  · rintro req ⟨q, rest⟩ rfl
    dsimp only [bbsTapeListOracle, bbsTapeFunctionOracle]
    cases decodeMsgVector (P.G₀.order d) r req.2 with
    | none => simp
    | some msg =>
      have hhd : ((List.ofFn es).drop q.length).headD 0 =
          if h : q.length < Q then es ⟨q.length, h⟩ else 0 := by
        rw [List.headD_eq_head?, List.head?_drop, List.getElem?_ofFn]
        split_ifs <;> rfl
      rw [hhd, List.tail_drop, PMF.map_comp]
      rfl

/-- Exact equivalence between uniform per-query nonces and a pre-sampled uniform `Fin Q` tape. -/
theorem runWith_bbsTapeWord_eq_uniform {Q : ℕ} {α : Type} (prog : FunctionOracleComp Unit α)
    (hQ : prog.IsQueryBounded Q) :
    (PMF.uniformOfFintype (Fin Q → ZMod (P.G₀.order d))).bind
        (fun es => ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []) =
      ProbOracleComp.runWith (bbsUniformFunctionOracle P n d r params x) prog [] := by
  rw [show (fun es : Fin Q → ZMod (P.G₀.order d) =>
      ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []) =
    fun es => (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
      ([], List.ofFn es)).map (fun (a, s') => (a, s'.1)) from funext fun es => by
    simpa using (runWith_bbsTapeList_eq_tapeWord P n d r params x es prog []).symm]
  exact runWith_bbsTapeList_eq_uniform P n d r params x hQ []

private theorem bbsTapeFunctionOracle_support_cases {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    (req : Unit × List Bool) (s : List (ZMod (P.G₀.order d) × List Bool))
    {a : List Bool} {s' : List (ZMod (P.G₀.order d) × List Bool)}
    (h : (a, s') ∈ (bbsTapeFunctionOracle P n d r params x es req s).support) :
    s' = s ∨ s' = (if h : s.length < Q then es ⟨s.length, h⟩ else 0, req.2) :: s := by
  dsimp only [bbsTapeFunctionOracle] at h
  cases hm : decodeMsgVector (P.G₀.order d) r req.2 with
  | none =>
    simp only [hm, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    exact Or.inl h.2
  | some msg =>
    simp only [hm, PMF.mem_support_map_iff] at h
    rcases h with ⟨_, -, hEq⟩
    exact Or.inr (Prod.mk.inj hEq).2.symm

/-- Tape-prefix invariant for `bbsTapeFunctionOracle`. -/
theorem runWith_bbsTapeWord_tapeInv {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {α : Type} {k : ℕ} {prog : FunctionOracleComp Unit α} (hQ : prog.IsQueryBounded k)
    (st : List (ZMod (P.G₀.order d) × List Bool)) (hk : st.length + k ≤ Q)
    (hinv : (st.map Prod.fst).reverse = (List.ofFn fun i : Fin Q => es i).take st.length)
    {out : α} {st' : List (ZMod (P.G₀.order d) × List Bool)}
    (hmem : (out, st') ∈ (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
      prog st).support) :
    st'.length ≤ Q ∧
      (st'.map Prod.fst).reverse = (List.ofFn fun i : Fin Q => es i).take st'.length := by
  let inv (rem : ℕ) (s : List (ZMod (P.G₀.order d) × List Bool)) : Prop :=
    s.length + rem ≤ Q ∧ (s.map Prod.fst).reverse = (List.ofFn fun i : Fin Q => es i).take s.length
  have hres : inv 0 st' :=
    hQ.run_interpret_invariant (bbsTapeFunctionOracle P n d r params x es) inv
      (fun _ _ h => ⟨by omega, h.2⟩) (fun rem q s hs a s₁ ha => by
        rcases bbsTapeFunctionOracle_support_cases P n d r params x es q s ha with rfl | rfl
        · exact ⟨by omega, hs.2⟩
        · have hlt : s.length < Q := by omega
          dsimp only [inv]
          refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          rw [List.map_cons, List.reverse_cons, List.length_cons, hs.2,
            List.take_succ_eq_append_getElem (by simp [hlt])]
          simp [hlt])
      ⟨hk, hinv⟩ out st' (by simpa only [← ProbOracleComp.runWith_eq_run_interpret] using hmem)
  exact ⟨by simpa using hres.1, hres.2⟩

/-- Every execution of `bbsTapeFunctionOracle` preserves the initial log as a suffix. -/
theorem runWith_bbsTapeWord_suffix {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {α : Type} (prog : FunctionOracleComp Unit α)
    (st : List (ZMod (P.G₀.order d) × List Bool)) {out : α}
    {st' : List (ZMod (P.G₀.order d) × List Bool)}
    (h : (out, st') ∈ (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
      prog st).support) :
    st <:+ st' :=
  ProbOracleComp.runWith_invariant _ (st <:+ ·) (fun q s hs _ _ hm =>
    (bbsTapeFunctionOracle_support_cases P n d r params x es q s hm).elim
      (fun hEq => hEq ▸ hs) (fun hEq => hEq ▸ hs.trans (List.suffix_cons _ _)))
    prog st (List.suffix_refl st) out st' h

private theorem runWith_bbsTapeWord_update_unused {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    (k₀ : Fin Q) (v : ZMod (P.G₀.order d)) {α : Type} (prog : FunctionOracleComp Unit α) :
    ∀ (st : List (ZMod (P.G₀.order d) × List Bool)) (out : α)
      (st' : List (ZMod (P.G₀.order d) × List Bool)), st'.length ≤ k₀.val →
      (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x
          (Function.update es k₀ v)) prog st) (out, st') =
        (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog st)
          (out, st') := by
  induction prog using OracleComp.induction with
  | pure a =>
    intro st out st' _
    simp [ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    intro st out st' hlen
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.bind_apply]
      refine tsum_congr fun w => congrArg _ ?_
      simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih w st out st' hlen
    | inr extQ =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
      dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeFunctionOracle]
      cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
      | none =>
        simp only [PMF.pure_bind]
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih [] st out st' hlen
      | some msg =>
        by_cases hltK : st.length < k₀.val
        · have hlt : st.length < Q := hltK.trans k₀.isLt
          have hne : (⟨st.length, hlt⟩ : Fin Q) ≠ k₀ := fun h => Nat.lt_irrefl _ (h ▸ hltK)
          simp only [hlt, ↓reduceDIte, Function.update_of_ne hne, PMF.bind_map, PMF.bind_apply]
          refine tsum_congr fun sRaw => congrArg (_ * ·) ?_
          simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, Function.comp_def] using
            ih _ _ out st' hlen
        · have hzero : ∀ (es' : Fin Q → ZMod (P.G₀.order d))
              (a : List Bool) (e : ZMod (P.G₀.order d)),
              (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es') (cont a)
                ((e, extQ.2) :: st)) (out, st') = 0 := fun es' a e => by
            by_contra hne
            have hlen2 := (runWith_bbsTapeWord_suffix P n d r params x es' (cont a)
              ((e, extQ.2) :: st) ((PMF.mem_support_iff _ _).mpr hne)).length_le
            simp only [List.length_cons] at hlen2
            omega
          simp only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] at hzero
          simp only [PMF.bind_map, PMF.bind_apply, Function.comp_def, hzero, mul_zero]

/-- Once `st.length > k₀`, updating tape coordinate `k₀` does not affect subsequent execution. -/
theorem bbsTapeWord_runWith_gt_update {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    (k₀ : Fin Q) (v : ZMod (P.G₀.order d)) {α : Type} (prog : FunctionOracleComp Unit α)
    (st : List (ZMod (P.G₀.order d) × List Bool)) (hlt : k₀.val < st.length) :
    ProbOracleComp.runWith
        (bbsTapeFunctionOracle P n d r params x (Function.update es k₀ v)) prog st =
      ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog st := by
  have hmap : ∀ {β : Type} (p : PMF β), p.map (fun x => x) = p := PMF.map_id
  simpa only [id_eq, Prod.eta, hmap] using ProbOracleComp.runWith_map_state_of_invariant
    (bbsTapeFunctionOracle P n d r params x (Function.update es k₀ v))
    (bbsTapeFunctionOracle P n d r params x es) id (fun s => k₀.val < s.length)
    (fun req s hs a s' hm =>
      (bbsTapeFunctionOracle_support_cases P n d r params x _ req s hm).elim
        (fun hEq => hEq ▸ hs) (fun hEq => by
          rw [hEq, List.length_cons]
          omega))
    (fun req s hs => by
      simp only [id_eq, Prod.eta, hmap]
      dsimp only [bbsTapeFunctionOracle]
      cases decodeMsgVector (P.G₀.order d) r req.2 with
      | none => rfl
      | some msg =>
        by_cases hlen : s.length < Q
        · simp only [hlen, ↓reduceDIte, Function.update_of_ne (show (⟨s.length, hlen⟩ : Fin Q) ≠ k₀
            from fun h => Nat.lt_irrefl _ (h ▸ hs))]
        · simp only [hlen, ↓reduceDIte])
    prog st hlt

private def bbsUnusedAt {q qMax : ℕ} (k₀ : Fin qMax) (v : ZMod q) :
    (List Bool × List Bool) × List (ZMod q × List Bool) → Bool
  | ⟨⟨_, sigWord⟩, queried⟩ =>
    (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
      decide (queried.length ≤ k₀.val ∧ (eNat : ZMod q) = v)

private theorem succProbability_type1_unused_k_le (qMax : ℕ)
    (prog : FunctionOracleComp Unit (List Bool × List Bool)) (k₀ : Fin qMax) :
    let q := P.G₀.order d
    ((PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
      (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []).map
        (bbsUnusedAt k₀ (es k₀))) true ≤ (q : ℝ≥0∞)⁻¹ := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  rw [uAvg_bind_apply, uAvg_pi_update k₀]
  refine uAvg_le_const fun es => ?_
  let p := ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []
  have hrewrite : ∀ v : ZMod q,
      ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es k₀ v))
          prog []).map (bbsUnusedAt k₀ (Function.update es k₀ v k₀))) true =
        ∑' y, p y * (if bbsUnusedAt k₀ v y then 1 else 0) := fun v => by
    rw [Probability.PMF.map_apply_true]
    refine tsum_congr fun ⟨⟨mW, sW⟩, st⟩ => ?_
    by_cases hl : st.length ≤ k₀.val
    · rw [runWith_bbsTapeWord_update_unused P n d r params x es k₀ v prog [] (mW, sW) st hl,
        Function.update_self]
    · have hf : ∀ w, bbsUnusedAt k₀ w ((mW, sW), st) = false := fun w => by
        cases hdec : sigPayloadDecoder.decode sW <;> simp [bbsUnusedAt, hdec, hl]
      simp [hf]
  simp_rw [hrewrite, ← uAvg_tsum_comm]
  have hpt : ∀ y, p y * uAvg (ZMod q) (fun v => if bbsUnusedAt k₀ v y then 1 else 0) ≤
      p y * (q : ℝ≥0∞)⁻¹ := fun ⟨⟨_, sW⟩, st⟩ =>
    mul_le_mul_of_nonneg_left (by
      cases hdec : sigPayloadDecoder.decode sW with
      | none => simp [uAvg, bbsUnusedAt, hdec]
      | some dec =>
        by_cases hl : st.length ≤ k₀.val
        · simp [uAvg, ZMod.card, bbsUnusedAt, hdec, hl]
        · simp [uAvg, bbsUnusedAt, hdec, hl]) zero_le
  exact (tsum_le_tsum hpt).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])

/-- Union bound `qMax / q` on a forged signature matching any unused tape coordinate. -/
theorem succProbability_type1_unused_le (qMax : ℕ)
    (prog : FunctionOracleComp Unit (List Bool × List Bool)) :
    let q := P.G₀.order d
    ((PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
      (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []).map
        (bbsUnusedE q es)) true ≤ (qMax : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  intro q
  rw [uAvg_bind_apply]
  let run (es : Fin qMax → ZMod q) :=
    ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []
  have hpt : ∀ es, ((run es).map (bbsUnusedE q es)) true ≤
      ∑ k₀ : Fin qMax, ((run es).map (bbsUnusedAt k₀ (es k₀))) true := fun es =>
    Probability.PMF.map_true_le_sum _ Finset.univ fun ⟨⟨_, sW⟩, st⟩ _ h => by
      dsimp only [bbsUnusedE] at h
      cases hdec : sigPayloadDecoder.decode sW with
      | none => simp [hdec] at h
      | some dec =>
        simp only [hdec, Option.elim_some, decide_eq_true_eq] at h
        rcases h with ⟨k₀, hk₀⟩
        exact ⟨k₀, Finset.mem_univ k₀, by simp [bbsUnusedAt, hdec, hk₀]⟩
  refine (uAvg_mono hpt).trans ?_
  rw [uAvg_sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => (P.G₀.order d : ℝ≥0∞)⁻¹) fun k₀ _ => ?_).trans_eq
    (by simp)
  rw [← uAvg_bind_apply]
  exact succProbability_type1_unused_k_le P n d r params x qMax prog k₀

end TapeOracle

/-- Running a BBS+ word forger under `bbsTapeFunctionOracle` at key `(x, w)` and tape `es`. -/
@[expose] noncomputable def bbsTapeRun (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {r qMax : ℕ} (x : ZMod (P.G₀.order d)) (w : BBSKeyTuple (P.G₀.order d) r)
    (es : Fin qMax → ZMod (P.G₀.order d))
    (prog : FunctionOracleComp Unit (List Bool × List Bool))
    (st : List (ZMod (P.G₀.order d) × List Bool)) :
    PMF ((List Bool × List Bool) × List (ZMod (P.G₀.order d) × List Bool)) :=
  ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r (bbsRedKeyParams P d w) x es) prog st

end Cslib.Crypto.BBSPlusSig.Internal
