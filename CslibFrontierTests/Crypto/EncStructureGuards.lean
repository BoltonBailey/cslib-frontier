/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import all CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
import all CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.WordKEM
import all CslibFrontier.Crypto.Computational.ElGamal.MultiUser.Batch
import all CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.AdjacentPRF
import all CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import all CslibFrontier.Crypto.Computational.TreeSignature.ForgerEfficiency
import all CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHot.Asymptotic

/-!
# Checked-equality guards for private `enc_structure` migrations

Consolidated `import all` regression checks verifying that private `enc_structure` definitions
produce the exact bitstring layouts of their former tuple encodings across seven crypto modules.
-/

set_option linter.privateModule false

/-! ## BinaryToOneHotStepEnc -/

section BinaryToOneHotStepEncSection

namespace CslibFrontierTests.BinaryToOneHotStepEnc

open Cslib.Crypto.Garbling.BinaryToOneHot Turing.MultiTapeTM

example (p : StepParams) :
    encStepParams p = encProd encUnary encBits (p.secParam, p.indexBits) :=
  rfl

example (p : StepInput) :
    encStepInput p =
      encProd (encProd encUnary encBits) encBits
        ((p.params.secParam, p.params.indexBits), p.matrixBits) :=
  rfl

example (pos : StepPosition) :
    encStepPosition pos = encProd encUnary encUnary (pos.step, pos.hot) :=
  rfl

example (st : StepState) :
    encStepState st =
      encProd (encProd encUnary encUnary) (encProd (encList encBits) (encList encBits))
        ((st.pos.step, st.pos.hot), (st.evalLabels, st.ciphertexts)) :=
  rfl

end CslibFrontierTests.BinaryToOneHotStepEnc

end BinaryToOneHotStepEncSection

/-! ## CascadeRouterCall -/

section CascadeRouterCallSection

namespace CslibFrontierTests.Crypto.CascadeRouterCall

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

-- `encRouterCall` agrees bit-for-bit with the former `encHandlerCall` tuple encoding.
example (x : RouterCall) :
    encRouterCall x =
      encHandlerCall encRouterCaller (encFinEnum Unit) encRouterState
        (x.caller, x.request, x.state) := rfl

end CslibFrontierTests.Crypto.CascadeRouterCall

end CascadeRouterCallSection

/-! ## Computational/BonehBoyenSig/QSDHEnc -/

section Computational_BonehBoyenSig_QSDHEncSection

namespace Cslib.Crypto.BonehBoyenSig

open Turing.MultiTapeTM

example (p : ModPolyArg) :
    encModPolyArg p =
      encProd encNat (encProd encNat (encList encNat)) (p.modulus, p.point, p.coeffs) := rfl

end Cslib.Crypto.BonehBoyenSig

end Computational_BonehBoyenSig_QSDHEncSection

/-! ## Computational/DiffieHellman/GapCDH/WordKEMEnc -/

section Computational_DiffieHellman_GapCDH_WordKEMEncSection

namespace CslibFrontierTests.Crypto.Computational.DiffieHellman.GapCDH.WordKEMEnc

open Cslib.Crypto Turing.MultiTapeTM

example (F : DecodablePrimeOrderGroupFamily) (input : GapCDHInput F.toPrimeOrderGroupFamily)
    (op : DHKEMOp) (arg : List Bool) (table : List DHKEMSimEntry) :
    DecodablePrimeOrderGroupFamily.encSimCall F ⟨input, op, arg, table⟩ =
      encProd (encGapCDHInput F.toPrimeOrderGroupFamily)
        (encProd (encFinEnum DHKEMOp) (encProd encBits (encList encDHKEMSimEntry)))
        (input, op, arg, table) :=
  rfl

end CslibFrontierTests.Crypto.Computational.DiffieHellman.GapCDH.WordKEMEnc

end Computational_DiffieHellman_GapCDH_WordKEMEncSection

/-! ## Computational/ElGamal/MultiUserBatchEnc -/

section Computational_ElGamal_MultiUserBatchEncSection

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Turing.MultiTapeTM

example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (rawBlocks : List (List Bool × List (List Bool × List Bool))) :
    encRawMultiDDHInput F ⟨n, d, rawBlocks⟩ =
      encProd encUnary (encProd F.encDesc
        (encList (encProd encBits (encList (encProd encBits encBits))))) (n, (d, rawBlocks)) :=
  rfl

example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (rawBlocks : List (List Bool × List (List Bool × List Bool)))
    (choice : MultiUserChoiceOut) :
    encRawBatchPostIn F ⟨⟨n, d, rawBlocks⟩, choice⟩ =
      encProd (encProd encUnary (encProd F.encDesc
        (encList (encProd encBits (encList (encProd encBits encBits))))))
        encMultiUserChoiceOut ((n, (d, rawBlocks)), choice) :=
  rfl

example (F : PrimeOrderGroupFamily) (post : RawBatchPostIn F)
    (query : MultiUserChallengeQuery) (queryIdx : ℕ) :
    encBatchQueryStepIn F ⟨post, query, queryIdx⟩ =
      encProd (encRawBatchPostIn F) (encProd encMultiUserChallengeQuery encUnary)
        (post, (query, queryIdx)) :=
  rfl

end Cslib.Crypto.DecodablePrimeOrderGroupFamily

end Computational_ElGamal_MultiUserBatchEncSection

/-! ## Computational/SIS/Module/ApproximateSamplingEnc -/

section Computational_SIS_Module_ApproximateSamplingEncSection

namespace Cslib.Crypto

open Turing.MultiTapeTM

example (a : Params) :
    encParams a =
      encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encNat)))
        (a.rows, a.cols, a.degree, a.width, a.modulus) := rfl

end Cslib.Crypto

end Computational_SIS_Module_ApproximateSamplingEncSection

/-! ## Computational/TreeSignature/ForgerEfficiencyEnc -/

section Computational_TreeSignature_ForgerEfficiencyEncSection

namespace Cslib.Crypto.TreeSignature

open Turing.MultiTapeTM

example (c : ForgerCaller) :
    encForgerCaller c =
      encProd encUnary (encProd encUnary encKeys) (c.parameter, c.target, c.keys) := rfl

end Cslib.Crypto.TreeSignature

end Computational_TreeSignature_ForgerEfficiencyEncSection
