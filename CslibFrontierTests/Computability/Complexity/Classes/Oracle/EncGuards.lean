/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance
-- of private `enc_structure` declarations against their former tuple layouts.
import all CslibFrontier.Computability.Complexity.Classes.Oracle.ParallelNP
import all CslibFrontier.Computability.Complexity.Classes.Oracle.QuantumPathSum
import all CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP

/-!
# Encoding-word regression tests for `Oracle` internal records

Checked `rfl` equalities verifying that private `enc_structure` encodings agree bit-for-bit
with their former nested `encProd` tuple encodings.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.OracleQuantumPathLoopState

open Cslib.Complexity Turing.MultiTapeTM

-- `encInstPathLoopState` agrees bit-for-bit with the right-nested tuple encoding.
example (Inst : Type) (encInst : Inst ↪ List Bool) (st : InstPathLoopState Inst) :
    encInstPathLoopState Inst encInst st =
      encProd (encList encInst)
        (encProd encBits (encProd encBits encBool))
        (st.gates, (st.state, (st.path, st.sign))) := rfl

end CslibFrontierTests.OracleQuantumPathLoopState

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

example (k : ℕ) (Control Operation : Type) [Finite Control] [Fintype Operation]
    (cfg : FiniteConfig k Bool Control Operation) (answers : List Bool)
    (queries : List (List Bool)) :
    encPopTraceState ⟨cfg, answers, queries⟩ =
      encProd (encFiniteConfig (k := k) (State := Control) (Oracle := Operation))
        (encProd encBits (encList encBits))
        (cfg, (answers, queries)) := rfl

end Cslib.Complexity

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

example (n : ℕ) (s : List Bool) :
    encZPPOracleParam ⟨n, s⟩ = encProd encUnary encBits (n, s) := rfl

example (n : ℕ) (s q : List Bool) :
    encZPPOracleQuery ⟨⟨n, s⟩, q⟩ =
      encProd (encProd encUnary encBits) encBits ((n, s), q) := rfl

end Cslib.Complexity
