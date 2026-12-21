/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.FLTS.Basic

/-!
# Tagged path encoders for regular labeled digraphs

At each state a tag selects one outgoing edge. Different edges can carry the same label.
Following [Roth2006], §14.1, equations (14.3)–(14.5), the start state and a string of tags
specify a path, whose output is the string of edge labels. The transition system
uses `FLTS.tr` and its extension to words `FLTS.mtr`. No start state is fixed.
-/

public section

namespace Cslib.Code.Trellis

/-- A regular labeled digraph with states `σ`, edge tags `α` and output alphabet `β`.
The outdegree at every state is the cardinality of `α`. -/
structure Encoder (σ α β : Type*) extends FLTS σ α where
  /-- The single label emitted on the transition with the given tag. -/
  label : σ → α → β

namespace Encoder

variable {σ α β : Type*} (G : Encoder σ α β)

/-- The sequence of labels along a path, in traversal order. -/
@[expose] def encode (s : σ) : List α → List β
  | [] => []
  | a :: u => G.label s a :: encode (G.tr s a) u

@[simp] theorem length_encode (s : σ) (u : List α) : (G.encode s u).length = u.length := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp [encode, ih]

/-- Losslessness [Roth2006], §14.1.2. Between fixed endpoints, labels determine the path.
The outgoing labels at a state need not be distinct. -/
@[expose] def Lossless : Prop :=
  ∀ s u v, G.mtr s u = G.mtr s v → G.encode s u = G.encode s v → u = v

end Encoder

end Cslib.Code.Trellis
