/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (explicit realization-certificate regression tests)

public import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
public import CslibFrontierTests.WordRAMRealizeGraded
public import CslibFrontier.DataStructure.Memory.Record
public import CslibFrontierTests.WordRAMGlueNamed

/-!
# Supplying certificates to `realize`

Opaque methods force use of the supplied proof applications: the hypotheses producing them
are functions, rather than certificates already visible to local lookup. The examples retain
genuine domains and computed-argument fit conditions, and pin ordinary local-certificate
priority, list order and boundedness. Scalar certificates additionally reuse the `fun_prop`
registry, without unfolding their functions or forgetting their domains and value envelopes.
-/

public section

namespace CslibFrontierTests.WordRAMRealizeCertificates

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private abbrev word : ℕ ↪ (Fin 1 → ℕ) := WordEncoding.encode
private abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) := WordEncoding.encode

/-- Its exposed arithmetic has a larger intermediate than its certified implementation. -/
private def cancelAddress (n : ℕ) : ℕ := (100 + n) - (100 + n)

private theorem cancelAddress_glue : GlueComputable .exact
    (fun v : Fin 1 → ℕ => cancelAddress (v 0)) (fun _ => True) (fun _ => 0) := by
  simp only [cancelAddress, Nat.sub_self]
  exact GlueComputable.const 0 (fun _ _ => le_rfl)

-- Interpreting a query preserves the named scalar certificate before normalizing its address.
-- Unfolding the helper instead would unnecessarily demand that `100 + n` fit.
example : Realizes .exact (fun n : ℕ =>
    PFunctor.FreeM.liftM (P := ⟨ℕ, fun _ => ℕ⟩)
      (fun a => Memory.read (cancelAddress a)) (PFunctor.FreeM.lift n))
    word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [cancelAddress_glue]
  exact fits_zero _

-- An imported scalar body is unavailable until its certificate is supplied. Its two arguments
-- are computed from the same live word, then used as a genuine memory address.
example : Realizes .exact
    (fun n : ℕ => Memory.read (WordRAMGlueNamed.weighted ![n + 1, n + n])) word word
    (fun w n _ => 5 * n + 1 ≤ 100 ∧ Fits w 100) (fun _ _ => 0) := by
  fail_if_success realize
  realize [WordRAMGlueNamed.weighted_glue] <;> dsimp [Fits] at * <;> omega

-- Neither the opaque helper's domain nor its internal envelope follows from result fitting.
example : True := by
  fail_if_success
    have _ : Realizes .exact (fun n : ℕ => pure (WordRAMGlueNamed.twice n)) word word
        (fun w _ _ => Fits w 100) (fun _ _ => 0) := by
      realize [WordRAMGlueNamed.twice_glue] <;> omega
  fail_if_success
    have _ : Realizes .exact (fun n : ℕ => pure (WordRAMGlueNamed.twice n)) word word
        (fun w n _ => 2 * n ≤ 100 ∧ Fits w (WordRAMGlueNamed.twice n)) (fun _ _ => 0) := by
      realize [WordRAMGlueNamed.twice_glue] <;> dsimp [Fits] at * <;> omega
  trivial

-- A pointwise family of constant emitters must not turn a runtime argument into a fixed
-- program parameter. There is no uniform certificate for the arbitrary function `f`.
example (f : ℕ → ℕ)
    (_hc : ∀ c, GlueComputable .exact (fun v : Fin 1 → ℕ => f c + v 0)
      (fun _ => True) (fun v => f c + v 0)) : True := by
  fail_if_success
    have _ : Realizes .exact (fun d : ℕ × ℕ => pure (f d.1 + d.2)) pairWords word
        (fun w d _ => Fits w (f d.1 + d.2)) (fun _ _ => 0) := by
      try realize
      all_goals assumption
  trivial

section

attribute [local fun_prop] WordRAMGlueNamed.twice_glue

-- Registered scalar facts are found with no list or local copy, including under arithmetic.
example : Realizes .exact (fun n : ℕ => pure (WordRAMGlueNamed.twice (n + 1) + n)) word word
    (fun w n _ => 2 * (n + 1) ≤ 100 ∧ Fits w 100 ∧
      Fits w (WordRAMGlueNamed.twice (n + 1) + n)) (fun _ _ => 0) := by
  realize <;> dsimp [Fits] at * <;> omega

end

/-- An empty certificate list retains the ordinary realization rules. -/
theorem read_with_empty_certificates : Realizes .exact (fun n : ℕ => Memory.read n)
    (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize []

-- A supplied theorem application is available for static wiring of an opaque method.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : True → Realizes .exact m word word P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ => m d.2) pairWords word
      (fun w d s => P w d.2 s) (fun _ _ => 0) := by
  realize [hm trivial]
  exact h

-- A mapped opaque call keeps its certificate, including its input-dependent work.
-- The mapper also uses the caller's argument and must fit at the actual reply.
example (m : ℕ → Memory.Prog ℕ) (hm : Realizes .exact m word word
    (fun _ n _ => 0 < n) (fun n _ => n)) :
    Realizes .exact (fun n => (fun a => n + a) <$> m n) word word
      (fun w n s => 0 < n ∧ Fits w (n + (Memory.spec 0).clientResult s (m n)))
      (fun n _ => n) := by
  realize [hm]
  all_goals first | exact h.1 | exact h.2

-- The explicit free-monad map also works inside a bind. The selected field is a live word.
example (m : ℕ → Memory.Prog (ℕ × ℕ))
    (hm : RealizesBounded .exact m word pairWords (fun _ _ _ => True) (fun _ _ => 0)) :
    RealizesBounded .exact (fun n => do Memory.read (← (m n).map Prod.snd)) word word
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hm]

-- A map over a `do` block is pushed to its return, so the intermediate answer, whose `Fin 3`
-- component has no word encoding, is never stored.
example : Realizes .exact
    (fun a : ℕ => Prod.snd <$> (do
      let v ← Memory.read a
      pure ((0 : Fin 3), v))) word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- A mapped optional answer is simplified at the return: the proof in the `Fin` handle is erased
-- and the dependent `if` becomes a word comparison.
example : Realizes .exact
    (fun d : ℕ × ℕ => (do
      let v ← Memory.read d.1
      if v = 0 then pure none else pure (if h : v < 3 then some ((⟨v, h⟩ : Fin 3), d.2) else none)
      : Memory.Prog (Option (Fin 3 × ℕ))).map (Option.map fun p => (p.1.val, p.2)))
    pairWords (WordEncoding.encode (α := Option (ℕ × ℕ))) (fun w _ _ => Fits w 3 ∧ Fits w 1)
    (fun _ _ => 0) := by
  realize
  all_goals first | exact h.1 | exact h.2

-- A map of a map of a certified call composes the two maps and keeps the certificate.
example (m : ℕ → Memory.Prog (ℕ × ℕ))
    (hm : Realizes .exact m word pairWords (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun n => (fun a => a) <$> (Prod.snd <$> m n)) word word
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hm]

-- A map over a conditional maps each alternative; only the chosen one must fit.
example : Realizes .exact
    (fun d : ℕ × ℕ => (· + 1) <$> (if d.1 < d.2 then pure d.1 else Memory.read d.2))
    pairWords word (fun w d s => if d.1 < d.2 then Fits w (d.1 + 1) else Fits w (s.mem d.2 + 1))
    (fun _ _ => 0) := by
  realize
  all_goals simpa [hc] using h

-- A map inside a loop body.
example : Realizes .exact
    (fun d : ℕ × ℕ => iterate (fun x : ℕ × ℕ => (fun v => v) <$> Memory.read x.2) d.1 d.2 d.1)
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Record cells at consecutive addresses from `b`, as a linked source for the map tests below.
private def offsetLayout (b : ℕ) : Record.Layout (fun _ : ℕ => True) :=
  ⟨fun i => b + i, fun _ _ _ _ h => by omega⟩

-- A map inside a linked source is pushed into the source, so the source's intermediate answer,
-- whose `Fin 3` component has no word encoding, is never stored.
example : Realizes .exact
    (fun b : ℕ => link ((offsetLayout b).methods 0) (Prod.snd <$> (do
      let v ← Record.read 1
      pure ((0 : Fin 3), v) : Record.Prog ℕ (Fin 3 × ℕ))))
    word word (fun w b _ => Fits w (b + 1)) (fun _ _ => 0) := by
  realize
  exact h

-- A map of a linked client moves into the source and composes with the map there.
example : Realizes .exact
    (fun b : ℕ => (fun a => a) <$> link ((offsetLayout b).methods 0) (Prod.snd <$> (do
      let v ← Record.read 1
      pure ((0 : Fin 3), v) : Record.Prog ℕ (Fin 3 × ℕ))))
    word word (fun w b _ => Fits w (b + 1)) (fun _ _ => 0) := by
  realize
  exact h

-- A map over a source operation moves out of the link and maps the operation's answer.
example : Realizes .exact
    (fun b : ℕ => link ((offsetLayout b).methods 0) ((fun v => v) <$> Record.read 1))
    word word (fun w b _ => Fits w (b + 1)) (fun _ _ => 0) := by
  realize
  exact h

-- A map over a certified linked call moves out of the link and keeps the certificate.
example (src : ℕ → Record.Prog ℕ ℕ)
    (hm : Realizes .exact (fun b => link ((offsetLayout b).methods 0) (src b)) word word
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun b => link ((offsetLayout b).methods 0) ((fun v => v) <$> src b))
      word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hm]

-- A certificate for a whole mapped client is used before the map is traversed: there is none
-- for `p` itself.
example (p : ℕ → Memory.Prog ℕ) (f : ℕ → ℕ)
    (hmap : Realizes .exact (fun n => f <$> p n) word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun n => f <$> p n) word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hmap]

example (p : ℕ → Memory.Prog ℕ) (f : ℕ → ℕ)
    (hmap : Realizes .exact (fun n => f <$> p n) word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun n => do Memory.read (← f <$> p n)) word word
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hmap]

-- The same for a whole mapped linked client, also when its source unfolds to the map.
example (p : ℕ → Record.Prog ℕ ℕ) (f : ℕ → ℕ)
    (hmap : Realizes .exact (fun b => link ((offsetLayout b).methods 0) (f <$> p b)) word word
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun b => do Memory.read (← link ((offsetLayout b).methods 0) (f <$> p b)))
      word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hmap]

private def mappedSource (p : ℕ → Record.Prog ℕ ℕ) (f : ℕ → ℕ) (b : ℕ) : Record.Prog ℕ ℕ :=
  f <$> p b

example (p : ℕ → Record.Prog ℕ ℕ) (f : ℕ → ℕ)
    (hmap : Realizes .exact (fun b => link ((offsetLayout b).methods 0) (f <$> p b)) word word
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun b => link ((offsetLayout b).methods 0) (mappedSource p f b)) word word
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hmap]

-- The client is restated before certification, here by unfolding a definition.
private def readTwice (a : ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read a
  Memory.read a

example : Realizes .exact (fun a => readTwice a) word word (fun _ _ _ => True)
    (fun _ _ => 0) := by
  realize rewriting [readTwice]

-- At address zero an arbitrary fitting word can still overflow when incremented.
example : True := by
  fail_if_success
    have _ : Realizes .exact (fun _ : ℕ => (· + 1) <$> Memory.read 0) word word
        (fun _ _ _ => True) (fun _ _ => 0) := by realize
  trivial

-- Supplying a certificate leaves the actual fit and callee-domain conditions visible.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : True → Realizes .exact m word word P (fun _ _ => 0)) :
    Realizes .exact (fun n : ℕ => m (n + 1)) word word
      (fun w n s => Fits w (n + 1) ∧ P w (n + 1) s) (fun _ _ => 0) := by
  realize [hm trivial]
  · exact h.1
  · exact h.2

-- Standard-basis subtraction can stage the argument without an exact-underflow premise.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : True → Realizes .standard m word word P (fun _ _ => 0)) :
    Realizes .standard (fun d : ℕ × ℕ => m (d.1 - d.2)) pairWords word
      (fun w d s => P w (d.1 - d.2) s) (fun _ _ => 0) := by
  realize [hm trivial]
  exact h

-- Both applications refer to the caller's `hcert`, despite the macro's generated local facts.
-- The first method's reply becomes a live argument of the independently supplied second method.
example (first : ℕ → Memory.Prog ℕ) (next : ℕ × ℕ → Memory.Prog ℕ) (hcert : True)
    (hFirst : True → Realizes .exact first word word (fun _ _ _ => True) (fun _ _ => 0))
    (hNext : True → Realizes .exact next pairWords word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun n : ℕ => do
      let a ← first n
      next (n, a)) word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hFirst hcert, hNext hcert]

-- The first matching supplied certificate has priority, including its genuine domain.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hRestricted : True → Realizes .exact m word word P (fun _ _ => 0))
    (hTotal : True → Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact m word word P (fun _ _ => 0) := by
  realize [hRestricted trivial, hTotal trivial]
  exact h

-- Reversing the list selects the total certificate, rather than the later restricted one.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hRestricted : True → Realizes .exact m word word P (fun _ _ => 0))
    (hTotal : True → Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hTotal trivial, hRestricted trivial]

-- A certificate already in the local context retains priority over a supplied alternative.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hLocal : Realizes .exact m word word P (fun _ _ => 0))
    (hTotal : True → Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact m word word P (fun _ _ => 0) := by
  realize [hTotal trivial]
  exact h

-- Supplied frontier-bounded certificates use the existing bounded frontend and static wiring.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : True → RealizesBounded .exact m word word P (fun _ _ => 0)) :
    RealizesBounded .exact (fun d : ℕ × ℕ => m d.1) pairWords word
      (fun w d s => P w d.1 s) (fun _ _ => 0) := by
  realize [hm trivial]
  exact h

-- Neither a callee domain nor a computed-argument fit can be discharged by listing a certificate.
example (m : ℕ → Memory.Prog ℕ)
    (_hm : True → Realizes .exact m word word (fun _ n _ => 0 < n) (fun _ _ => 0)) :
    True := by
  fail_if_success
    have _ : Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0) := by
      realize [_hm trivial]
  trivial

example (m : ℕ → Memory.Prog ℕ)
    (_hm : True → Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    True := by
  fail_if_success
    have _ : Realizes .exact (fun n : ℕ => m (n + 1)) word word
        (fun _ _ _ => True) (fun _ _ => 0) := by
      realize [_hm trivial]
  trivial

-- A concrete query-free method pays for every iteration and requires exact subtraction.
private def paidMethod (n : ℕ) : Memory.Prog ℕ :=
  iterate Cslib.WordRAM.Realization.Tests.identityBody () n (n - 1)

private theorem paidMethod_realizes : Realizes .exact paidMethod word word
    (fun _ n _ => 0 < n) (fun n _ => n) := by
  unfold paidMethod
  realize [CslibFrontierTests.WordRAMRealizeGraded.counted_bound_realizes]
  exact h

-- Generalization makes the method opaque; its supplied certificate is proved, not assumed.
-- The caller retains the staged argument's fit, genuine callee domain and paid work comparison.
example : Realizes .exact (fun d : ℕ × ℕ => paidMethod (d.1 + d.1)) pairWords word
    (fun w d _ => Fits w (d.1 + d.1) ∧ 0 < d.1 + d.1 ∧ d.1 + d.1 ≤ d.2)
    (fun d _ => d.2) := by
  generalize heq : paidMethod = m
  have hPaid : True → Realizes .exact m word word
      (fun _ n _ => 0 < n) (fun n _ => n) := by
    intro _
    rw [← heq]
    exact paidMethod_realizes
  fail_if_success realize
  realize [hPaid trivial]
  · exact h.1
  · exact h.2.1
  · exact h.2.2

-- At width two the caller domain is inhabited, and its positive-work method returns one.
example : Fits 2 (1 + 1) ∧ 0 < 1 + 1 ∧ 1 + 1 ≤ 2 ∧ paidMethod (1 + 1) = pure 1 := by
  exact ⟨by decide, by decide, by decide,
    Cslib.WordRAM.Realization.Tests.identity_iterate 2 1⟩

-- Listing a certificate with unpaid local work cannot establish a zero-work contract.
example (m : ℕ → Memory.Prog ℕ)
    (_hm : True → Realizes .exact m word word (fun _ _ _ => True) (fun n _ => n)) :
    True := by
  fail_if_success
    have _ : Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0) := by
      realize [_hm trivial]
  fail_if_success
    have _ : Realizes .exact (fun n => id <$> m n) word word (fun _ _ _ => True)
        (fun _ _ => 0) := by realize [_hm trivial]
  trivial

-- An ordinary certificate supplies no frontier-bounded witness for an opaque method.
example (m : ℕ → Memory.Prog ℕ)
    (_hm : True → Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    True := by
  fail_if_success
    have _ : RealizesBounded .exact m word word (fun _ _ _ => True) (fun _ _ => 0) := by
      realize [_hm trivial]
  trivial

end CslibFrontierTests.WordRAMRealizeCertificates
