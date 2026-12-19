/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance
-- of private `enc_structure` declarations against their former tuple layouts.
import all CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.Kernel
import all CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.HintDecode
import all CslibFrontier.Computability.Complexity.Classes.FPAUS.FPRAS
import all CslibFrontier.Computability.Complexity.Classes.RangeAvoidance.HardTruthTable
import all CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.FewValues
import all CslibFrontier.Computability.Complexity.ExplicitObstructions
import all CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime

/-!
# Encoding-word regression tests for complexity-class and encoding-helper internal records

Checked `rfl` equalities verifying that private `enc_structure` encodings agree bit-for-bit
with their former nested `encProd` tuple encodings.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.BinaryFieldDecodingEnc

open Cslib.BinaryField Cslib.Complexity Turing.MultiTapeTM

example (p : KernelPar) :
    encKernelPar p =
      encProd encTable (encProd encUnary encUnary) (p.tab, p.width, p.dim) :=
  rfl

example (p : HenselPar) :
    encHenselPar p =
      encProd encTable (encProd encUnary (encProd encMonomialList
        (encProd (encList encBits) (encProd encBits (encProd encBits
          (encProd (encList encBits) encUnary))))))
        (p.tab, p.width, p.mons, p.coeffs, p.tau, p.lamInv, p.pts, p.fieldSize) :=
  rfl

end CslibFrontierTests.Computability.Complexity.Classes.BPP.BinaryFieldDecodingEnc

namespace Cslib.Complexity

open Turing.MultiTapeTM

example (n s : ℕ) (w : List Bool) :
    encCompactCircuitIn ⟨n, s, w⟩ =
      encProd encUnary (encProd encUnary encBits) (n, (s, w)) := rfl

end Cslib.Complexity

namespace CslibFrontierTests.Computability.Complexity.Classes.TFNP.PropositionQ.FewValuesEnc

open Cslib.Complexity Turing.MultiTapeTM

example (word value cert : List Bool) :
    encBelowVerifyIn ⟨word, value, cert⟩ =
      encProd encBits (encProd encBits encBits) (word, (value, cert)) :=
  rfl

end CslibFrontierTests.Computability.Complexity.Classes.TFNP.PropositionQ.FewValuesEnc

namespace CslibFrontierTests.Computability.Complexity.ExplicitObstructionsEnc

open Cslib.Complexity Turing.MultiTapeTM

example (p : FieldMulIn) :
    encFieldMulIn p =
      encProd encBits (encProd encBits encBits) (p.modulus, p.lhs, p.rhs) :=
  rfl

example (p : PolyHashIn) :
    encPolyHashIn p =
      encProd encBits (encProd encBits encBits) (p.modulus, p.point, p.msg) :=
  rfl

example (p : PolyHashStepIn) :
    encPolyHashStepIn p =
      encProd encBits (encProd encBits (encProd encBits (encProd encBits encBool)))
        (p.modulus, p.point, p.pow, p.acc, p.bit) :=
  rfl

example (p : HashLookupPar) :
    encHashLookupPar p =
      encProd encBits (encProd encBits encBits) (p.modulus, p.point, p.target) :=
  rfl

end CslibFrontierTests.Computability.Complexity.ExplicitObstructionsEnc

namespace CslibFrontierTests.FPAUSFprasEnc

open Cslib.Complexity.SelfReducible Turing.MultiTapeTM

example {α : Type} (enc : α ↪ List Bool) (x : α) (p t : ℕ) :
    encInput enc ⟨x, p, t⟩ = encProd enc (encProd encUnary encUnary) (x, p, t) := rfl

end CslibFrontierTests.FPAUSFprasEnc

namespace CslibFrontierTests.HardnessEncodingPolyTimeEnc

open Cslib.BinaryField Cslib.HardnessEncoding Turing.MultiTapeTM

example (tab : List (List (List Bool))) (w : ℕ) (a t : List Bool) :
    encLagrangePar ⟨tab, w, a, t⟩ =
      encProd encTable (encProd encUnary (encProd encBits encBits)) (tab, w, a, t) :=
  rfl

example (tab : List (List (List Bool))) (w : ℕ) (E : List (List Bool)) (a t : List Bool) :
    encLagrangeIn ⟨tab, w, E, a, t⟩ =
      encProd encTable (encProd encUnary (encProd (encList encBits) (encProd encBits encBits)))
        (tab, w, E, a, t) :=
  rfl

example (tab : List (List (List Bool))) (w b M : ℕ) (E xs : List (List Bool)) (z : List Bool) :
    encTermIn ⟨tab, w, b, M, E, xs, z⟩ =
      encProd encTable
        (encProd encUnary
          (encProd encUnary
            (encProd encUnary
              (encProd (encList encBits) (encProd (encList encBits) encBits)))))
        (tab, w, b, M, E, xs, z) :=
  rfl

end CslibFrontierTests.HardnessEncodingPolyTimeEnc
