/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Word.Internal.Arithmetic
public import CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Internal LWE-word reduction primitives and typed oracle bridge for MP12

Private implementation substrate for `MicciancioPeikertCCA.Word`: LWE word extraction, smudged
challenge ciphertext construction, unified word decryption oracle and phase runner with its PPT
certificate, and the exact oracle-simulation bridge to `mp12Scheme` and `mp12Reduction`.
-/

public section

namespace Cslib.Crypto.Protocols.MP12.WordInternal

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MP12
  Cslib.Crypto.LWE.Trapdoor Cslib.Probability Polynomial Turing.MultiTapeTM
open Cslib.Encoding (undelimit dropDelimited)
open scoped BigOperators _root_.Matrix WordInternal

/-! ### LWE word extraction and smudged challenge ciphertext -/

/-- Extract the first LWE row `uvec = M 0` as a `1 × n` binary word. -/
@[expose] def lweExtractUvec (n w : ℕ) (lweWord : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary 1 n w fun _ i =>
    Cslib.Matrix.binaryEntry (n + 1) w lweWord 0 (i + 1)

/-- Extract the remaining `mbar` LWE rows transposed into an `n × mbar` binary word `Abar`. -/
@[expose] def lweExtractAbar (n mbar w : ℕ) (lweWord : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary n mbar w fun i j =>
    Cslib.Matrix.binaryEntry (n + 1) w lweWord (j + 1) (i + 1)

/-- `lweExtractUvec` extracts row `0` of an encoded LWE augmented matrix. -/
theorem lweExtractUvec_toBinary {n mbar w : ℕ}
    (M : _root_.Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)))
    (b : Fin (mbar + 1) → ZMod (2 ^ w)) :
    lweExtractUvec n w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => M 0) :=
  buildBinary_eq_toBinary _ _ fun _ i => by
    simpa only [Fin.val_zero, _root_.Matrix.of_apply] using
      LWE.binaryEntry_toBinary_augmentedMatrix_succ M b 0 i

/-- `lweExtractAbar` extracts rows `1..mbar` transposed from an encoded LWE augmented matrix. -/
theorem lweExtractAbar_toBinary {n mbar w : ℕ}
    (M : _root_.Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)))
    (b : Fin (mbar + 1) → ZMod (2 ^ w)) :
    lweExtractAbar n mbar w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun i j => M j.succ i) :=
  buildBinary_eq_toBinary _ _ fun i j => by
    simpa only [Fin.val_succ, _root_.Matrix.of_apply] using
      LWE.binaryEntry_toBinary_augmentedMatrix_succ M b j.succ i

/-- Build the smudged challenge ciphertext word from an LWE word, trapdoor, bit `μ`, and dyadic
smudging coins `e1Raw`. -/
@[expose] def smudgedCtWord (n mbar w b1 : ℕ) (lweWord rWord : List Bool)
    (μ : Bool) (e1Raw : List ℕ) : List Bool :=
  Cslib.Matrix.buildBinary 1 (pkCols n mbar w) w fun _ k =>
    if k = 0 then
      (Cslib.Matrix.binaryEntry (n + 1) w lweWord 0 0 + μ.toNat * 2 ^ (w - 1)) % 2 ^ w
    else if k - 1 < mbar then
      Cslib.Matrix.binaryEntry (n + 1) w lweWord k 0
    else
      let off := k - 1 - mbar
      modSub w (e1Raw.getD off 0)
        (trapdoorMaskSum mbar (n * w) off rWord
          (fun j => Cslib.Matrix.binaryEntry (n + 1) w lweWord (j + 1) 0) + 2 ^ b1)

/-- `smudgedCtWord` serializes the typed smudged challenge ciphertext body. -/
theorem smudgedCtWord_toBinary {n mbar w b1 : ℕ}
    (M : _root_.Matrix (Fin (mbar + 1)) (Fin n) (ZMod (2 ^ w)))
    (b : Fin (mbar + 1) → ZMod (2 ^ w)) (rWord : List Bool) (μ : Bool) (e1Raw : List ℕ) :
    smudgedCtWord n mbar w b1 (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) rWord μ e1Raw =
      serializeCtBody
        ⟨Sum.elim (fun j => b j.succ)
            (-((fun j => b j.succ) ᵥ* (decodeTrapdoor mbar n w rWord).map Int.cast) +
              (Int.cast ∘ decodeDyadicBox n w b1 e1Raw : _ → ZMod (2 ^ w))),
          b 0 + LWE.encodeBit w μ⟩ := by
  refine buildBinary_eq_toBinary_packRow _ _ _ (fun _ => ?_) (fun _ j => ?_) (fun _ p => ?_)
  · simp only [↓reduceIte, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, LWE.encodeBit]
    simpa only [Fin.val_zero] using
      congrArg (· + _) (LWE.binaryEntry_toBinary_augmentedMatrix_zero M b 0)
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, Nat.add_sub_cancel_left,
      j.isLt, Sum.elim_inl]
    simpa only [Nat.add_comm 1 j.val, ← Fin.val_succ] using
      LWE.binaryEntry_toBinary_augmentedMatrix_zero M b j.succ
  · simp only [show ¬(1 + mbar + (finProdFinEquiv p).val = 0) by omega,
      show ¬(1 + mbar + (finProdFinEquiv p).val - 1 < mbar) by omega, ↓reduceIte,
      show 1 + mbar + (finProdFinEquiv p).val - 1 - mbar = (finProdFinEquiv p).val by omega,
      natCast_modSub, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat,
      Sum.elim_inr, Pi.add_apply, Pi.neg_apply, _root_.Matrix.vecMul, dotProduct,
      Function.comp_apply, decodeDyadicBox, Int.cast_sub, Int.cast_natCast]
    rw [natCast_trapdoorMaskSum rWord p _ (fun j => b j.succ) fun j => by
      simpa only [Fin.val_succ] using LWE.binaryEntry_toBinary_augmentedMatrix_zero M b j.succ]
    ring

/-! ### Unified word decryption oracle and reduction phase runner -/

/-- Parameterized word-level decryption oracle with tag shift `h0Coeffs` rejecting `tagWord`. -/
@[expose] def wordDecOracle (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (h0Coeffs : List ℕ) (tagWord rWord pkWord : List Bool) (req : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) := fun s =>
  let qTag := undelimit req.2
  pure (if qTag == tagWord then []
    else encSilentOption encBool
      (wordDecryptWithCore (n κ) (mbar κ) (w κ) (η κ) (2 ^ b1 κ) (flLift (w κ) (fCoeffs κ))
        h0Coeffs rWord pkWord qTag (dropDelimited req.2)), s)

/-- Unified caller context for running either `A.phase1` or `A.phase2` inside `wordReduction`. -/
structure RedPhaseCtx where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Challenge tag word committed by the adversary. -/
  tagWord : List Bool
  /-- Binary trapdoor word. -/
  rWord : List Bool
  /-- Punctured public-key word. -/
  pkWord : List Bool
  /-- Adversary state word (`st0` in phase 1, `st1` in phase 2). -/
  st : List Bool
  /-- Phase input word (`pkWord` in phase 1, `ctWord` in phase 2). -/
  arg : List Bool

/-- Framing encoding for `RedPhaseCtx`. -/
enc_structure encRedPhaseCtx : RedPhaseCtx where
  secParam : encUnary, tagWord : encBits, rWord : encBits,
  pkWord : encBits, st : encBits, arg : encBits

/-- Run an adversary oracle phase against the punctured decryption oracle (`H₀ = -H_{tag}`). -/
@[expose] def runRedPhase {β : Type} (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (phase : ℕ → List Bool → List Bool → FunctionOracleComp Unit β)
    (ctx : RedPhaseCtx) : ProbComp (β × Unit) :=
  let fl := flLift (w ctx.secParam) (fCoeffs ctx.secParam)
  let h0 := GaloisRingArith.neg (w ctx.secParam) fl (tagBitsToNat (n ctx.secParam) ctx.tagWord)
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (wordDecOracle n mbar w η b1 fCoeffs ctx.secParam h0 ctx.tagWord ctx.rWord ctx.pkWord))
    (phase ctx.secParam ctx.st ctx.arg)).run ()

/-- Uniform strict-PPT certificate for `runRedPhase` on any strict oracle-PPT adversary phase. -/
theorem isPPTOn_runRedPhase {β : Type} {encOut : β ↪ List Bool}
    {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits)
    {phase : ℕ → List Bool → List Bool → FunctionOracleComp Unit β}
    (hphase : IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) encOut
      (fun p => phase p.1 p.2.1 p.2.2)) :
    IsPPTOn encRedPhaseCtx (encProd encOut encUnit)
      (runRedPhase n mbar w η b1 fCoeffs phase) := by
  have horacle : IsPPTOn (encHandlerCall encRedPhaseCtx (encFinEnum Unit) encUnit)
      (encProd encBits encUnit)
      (fun p => wordDecOracle n mbar w η b1 fCoeffs p.1.secParam
        (GaloisRingArith.neg (w p.1.secParam) (flLift (w p.1.secParam) (fCoeffs p.1.secParam))
          (tagBitsToNat (n p.1.secParam) p.1.tagWord))
        p.1.tagWord p.1.rWord p.1.pkWord p.2.1 p.2.2) := by
    have _ : ComputableInPolyTime
        (fun p : RedPhaseCtx × (Unit × List Bool) × Unit => η p.1.secParam)
        (encHandlerCall encRedPhaseCtx (encFinEnum Unit) encUnit) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hη.comp (by fun_prop))
    have _ : ComputableInPolyTime
        (fun p : RedPhaseCtx × (Unit × List Bool) × Unit => 2 ^ b1 p.1.secParam)
        (encHandlerCall encRedPhaseCtx (encFinEnum Unit) encUnit) encNat :=
      ComputableInPolyTime.binary_two_pow.comp (hb1.comp (by fun_prop))
    have := ComputableInPolyTime.undelimit
    have := ComputableInPolyTime.dropDelimited
    realize_ppt [wordDecOracle, flLift, tagBitsToNat]
  exact hphase.run_interpret_preprocess_of_finite (input := encRedPhaseCtx)
    (operationEncoding := encFinEnum Unit) (stateEncoding := encUnit)
    (prepare := fun ctx => (ctx.secParam, ctx.st, ctx.arg))
    (initial := fun _ => ()) (by realize_ppt) horacle (ComputableInPolyTime.const ())

/-! ### Exact typed adversary lift and oracle-simulation bridge -/

/-- Lift a word-level oracle computation into a typed MP12 decryption-oracle computation. -/
@[expose] noncomputable def liftFunctionOracleComp {n mbar w : ℕ} {α : Type}
    (prog : FunctionOracleComp Unit α) :
    ProbOracleComp (fun _ : {u : Fin n → ZMod 2 // u ≠ 0} × CtBody n mbar w => Option Bool) α :=
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      let qTag := undelimit req.2
      let qCt := dropDelimited req.2
      if h : isValidTagWord n qTag = true ∧ qCt.length = pkCols n mbar w * w then
        encSilentOption encBool <$>
          ProbOracleComp.query
            (⟨decodeTag n qTag, decodeTag_ne_zero_of_isValidTagWord h.1⟩,
              decodeCtBody n mbar w qCt)
      else pure [])
    prog

/-- Typed `TagPKE.SelTagAdversary` obtained by wrapping a `WordSelTagAdversary` with the canonical
binary serialization codecs. -/
@[expose] noncomputable def typedSelTagAdv (n mbar w : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (A : WordSelTagAdversary) (κ : ℕ) (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ))) :
    TagPKE.SelTagAdversary (PublicKey (n κ) (mbar κ) (w κ))
      {u : Fin (n κ) → ZMod 2 // u ≠ 0} (CtBody (n κ) (mbar κ) (w κ)) where
  St := Option (List Bool × List Bool)
  commit := do
    let out ← A.commit κ
    if h : isValidTagWord (n κ) out.1 = true then
      return (⟨decodeTag (n κ) out.1, decodeTag_ne_zero_of_isValidTagWord h⟩, some out)
    else
      have hn : 0 < n κ := hdeg ▸ pos_length_of_irreducible_polyOfBits hirr
      return (⟨fun i => if i.val = 0 then 1 else 0, fun h0 => by
        have hval := congrFun h0 ⟨0, hn⟩
        simp at hval⟩, none)
  phase1 st0 pk :=
    match st0 with
    | none => pure none
    | some pair =>
      (fun st1 => some (pair.1, st1)) <$>
        liftFunctionOracleComp (n := n κ) (mbar := mbar κ) (w := w κ)
          (A.phase1 κ pair.2 (serializePublicKey pk))
  phase2 st1 ct :=
    match st1 with
    | none => ProbOracleComp.sample (ProbComp.uniform Bool)
    | some pair =>
      liftFunctionOracleComp (n := n κ) (mbar := mbar κ) (w := w κ)
        (A.phase2 κ pair.2 (serializeCtBody ct))

/-- Running `liftFunctionOracleComp prog` against the typed restricted decryption oracle matches
interpreting `prog` against `wordDecOracle`. -/
theorem eval_liftFunctionOracleComp_word {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool} {κ : ℕ}
    {α : Type} (hw : 1 ≤ w κ) (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    {tagWord : List Bool} (htag : isValidTagWord (n κ) tagWord = true)
    (h0Coeffs : List ℕ) (H0 : _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (hH0 : frdMatrixOfCols (w κ) (n κ) (frdCols (w κ) (flLift (w κ) (fCoeffs κ)) h0Coeffs) = H0)
    (hunit_ne : ∀ u : Fin (n κ) → ZMod 2, u ≠ 0 → u ≠ decodeTag (n κ) tagWord →
      IsUnit (H0 + frdMatrix (w κ) (polyOfBits (fCoeffs κ)) u))
    (Rbool : _root_.Matrix (Fin (mbar κ)) (Fin (n κ) × Fin (w κ)) Bool)
    (pk : PublicKey (n κ) (mbar κ) (w κ)) (prog : FunctionOracleComp Unit α) :
    ProbComp.eval ((liftFunctionOracleComp (n := n κ) (mbar := mbar κ) (w := w κ) prog).run
        fun q => pure (if q.1 = ⟨decodeTag (n κ) tagWord, decodeTag_ne_zero_of_isValidTagWord htag⟩
          then none else mp12DecryptWith (wordParams n mbar w η b1 fCoeffs κ) H0
            (Rbool.map fun b => (b.toNat : ℤ)) pk q.1.val q.2)) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (wordDecOracle n mbar w η b1 fCoeffs κ h0Coeffs tagWord (serializeTrapdoorBool Rbool)
            (serializePublicKey pk)))
        prog).run ())).map Prod.fst := by
  let f : Unit × List Bool → List Bool := fun req =>
    if undelimit req.2 == tagWord then [] else encSilentOption encBool
      (wordDecryptWithCore (n κ) (mbar κ) (w κ) (η κ) (2 ^ b1 κ) (flLift (w κ) (fCoeffs κ))
        h0Coeffs (serializeTrapdoorBool Rbool) (serializePublicKey pk)
        (undelimit req.2) (dropDelimited req.2))
  have hlift : (OracleComp.interpret (OracleComp.sumHandler
      (fun m => StateT.lift (ProbComp.unifFin m)) (fun req (s : Unit) => pure (f req, s)))
      prog).run () = (·, ()) <$> prog.run (fun req => pure (f req)) :=
    ProbOracleComp.runState_lift prog (fun req => pure (f req)) ()
  rw [← ProbComp.eval_map]
  refine congrArg ProbComp.eval ?_
  change _ = Prod.fst <$> (OracleComp.interpret (OracleComp.sumHandler
    (fun m => StateT.lift (ProbComp.unifFin m)) (fun req (s : Unit) => pure (f req, s)))
    prog).run ()
  rw [hlift]
  simp only [Functor.map_map, id_map', liftFunctionOracleComp, ProbOracleComp.run_simulate]
  congr 1
  funext req
  dsimp only [f]
  by_cases hvalid : isValidTagWord (n κ) (undelimit req.2) = true ∧
      (dropDelimited req.2).length = pkCols (n κ) (mbar κ) (w κ) * w κ
  · rw [dite_eq_left hvalid, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure]
    congr 1
    by_cases hsame : undelimit req.2 = tagWord
    · simp [hsame]
    · have hneq : decodeTag (n κ) (undelimit req.2) ≠ decodeTag (n κ) tagWord :=
        fun heq => hsame (decodeTag_inj_of_isValidTagWord hvalid.1 htag heq)
      have hsub_ne : (⟨decodeTag (n κ) (undelimit req.2),
            decodeTag_ne_zero_of_isValidTagWord hvalid.1⟩ :
              {u : Fin (n κ) → ZMod 2 // u ≠ 0}) ≠
          ⟨decodeTag (n κ) tagWord, decodeTag_ne_zero_of_isValidTagWord htag⟩ :=
        fun h => hneq (congrArg Subtype.val h)
      have hdec := wordDecryptWithCore_eq (wordParams n mbar w η b1 fCoeffs κ) hw hdeg rfl hirr
        h0Coeffs (serializeTrapdoorBool Rbool) (serializePublicKey pk)
        (undelimit req.2) (dropDelimited req.2) hvalid.1 hvalid.2
        (hH0.symm ▸ hunit_ne _ (decodeTag_ne_zero_of_isValidTagWord hvalid.1) hneq)
      simp only [hH0, decodePublicKey_serializePublicKey,
        decodeTrapdoor_serializeTrapdoorBool] at hdec
      simp only [beq_eq_false_iff_ne.mpr hsame, Bool.false_eq_true, ↓reduceIte, hsub_ne]
      exact congrArg (encSilentOption encBool) hdec.symm
  · rw [dite_eq_right hvalid, ProbOracleComp.run_pure]
    congr 1
    by_cases hsame : (undelimit req.2 == tagWord) = true
    · simp [hsame]
    · rw [ite_eq_right hsame, wordDecryptWithCore_of_invalid _ _ _ _ _ _ _ _ _ _ _
        ((not_and_or.mp hvalid).imp Bool.eq_false_iff.mpr id)]
      rfl

/-- Distribution of the binary trapdoor sampler in `wordParams`. -/
theorem eval_trapS_wordParams (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool) (κ : ℕ) :
    ProbComp.eval (wordParams n mbar w η b1 fCoeffs κ).trapS =
      (PMF.uniformOfFintype (_root_.Matrix (Fin (mbar κ)) (Fin (n κ) × Fin (w κ)) Bool)).map
        fun M => M.map fun b => (b.toNat : ℤ) := by
  simp [wordParams, sampleBinaryTrapdoor]

/-- Guessing a uniform hidden bit from an independent distribution yields a fair coin. -/
theorem uniform_bool_bind_beq {α : Type*} (p : PMF α) (f : α → Bool) :
    ((PMF.uniformOfFintype Bool).bind fun μ => p.bind fun a => PMF.pure (f a == μ)) =
      PMF.uniformOfFintype Bool := by
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
    Game.uniform_bool_bind_map_beq_const (p.map f)

/-- `mp12ErrS` at `wordParams` equals the product of `mbar + 1` copies of `LWE.noiseLaw`. -/
theorem eval_mp12ErrS_wordParams (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool) (κ : ℕ) :
    ProbComp.eval (mp12ErrS (wordParams n mbar w η b1 fCoeffs κ)) =
      PMF.pi fun _ : Fin (mbar κ + 1) => LWE.noiseLaw (w κ) (η κ) := by
  rw [PMF.pi_fin_succ (mbar κ) (LWE.noiseLaw (w κ) (η κ)),
    ← LWE.eval_errorVector_mod (mbar κ) (w κ) (η κ)]
  simp only [mp12ErrS, wordParams, LWE.noiseLaw, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_map, Function.comp_def]
  pmf_swap

end Cslib.Crypto.Protocols.MP12.WordInternal
