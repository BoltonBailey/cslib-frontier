/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Absorb

/-!
# Static register-index wirings between `WordEncoding` types

Composable register-projection and tupling maps for pulling `Realizes` certificates back along
static parameter rearrangements without emitting runtime glue, together with sequencing when the
first client's answer is discarded.

## Main definitions

* `WordEncoding.Map`: a static register-index wiring between two `WordEncoding` types.
* `WordEncoding.Map.fst`, `WordEncoding.Map.snd`, `WordEncoding.Map.comp`, `WordEncoding.Map.pair`:
  projections, composition, and pairing of static register-index wirings.

## Main results

* `WordEncoding.Map.realizes`: pull a `Realizes` certificate back along a `WordEncoding.Map`.
* `WordEncoding.Map.pure`: zero-work realization of returning a wired value via `pure`.
* `Realizes.seq₀`: sequence two clients sharing an input environment while discarding the first
  answer, with control work absorbed.
* `Realizes.pureConst`, `Realizes.bindConst`, `Realizes.branchEq`: constant-word and
  word-equality branching helpers for symbolic `WordEncoding.Map` realization proofs.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

/-- A static register-index wiring between two `WordEncoding` types, certifying that `f` reads each
output word directly from a fixed input register without runtime glue. -/
structure WordEncoding.Map {α β : Type} [WordEncoding α] [WordEncoding β] (f : α → β) where
  /-- Source register index supplying each encoded word of `f a`. -/
  ix : Fin (WordEncoding.width β) → Fin (WordEncoding.width α)
  /-- Each encoded word of `f a` equals the selected input word of `a`. -/
  hw : ∀ a i, WordEncoding.encode (f a) i = WordEncoding.encode a (ix i)

/-- First projection of a word-encoded pair. -/
def WordEncoding.Map.fst {α β : Type} [WordEncoding α] [WordEncoding β] :
    WordEncoding.Map (Prod.fst : α × β → α) :=
  ⟨Fin.castAdd _, fun _ i => (Fin.append_left _ _ i).symm⟩

/-- Second projection of a word-encoded pair. -/
def WordEncoding.Map.snd {α β : Type} [WordEncoding α] [WordEncoding β] :
    WordEncoding.Map (Prod.snd : α × β → β) :=
  ⟨Fin.natAdd _, fun _ j => (Fin.append_right _ _ j).symm⟩

/-- Composition of static register-index wirings. -/
def WordEncoding.Map.comp {α β γ : Type} [WordEncoding α] [WordEncoding β] [WordEncoding γ]
    {g : β → γ} {f : α → β} (wg : WordEncoding.Map g) (wf : WordEncoding.Map f) :
    WordEncoding.Map (fun a => g (f a)) :=
  ⟨wf.ix ∘ wg.ix, fun a i => (wg.hw (f a) i).trans (wf.hw a (wg.ix i))⟩

/-- Pairing of two static register-index wirings out of the same source environment. -/
def WordEncoding.Map.pair {α β γ : Type} [WordEncoding α] [WordEncoding β] [WordEncoding γ]
    {f : α → β} {g : α → γ} (wf : WordEncoding.Map f) (wg : WordEncoding.Map g) :
    WordEncoding.Map (fun a => (f a, g a)) :=
  ⟨Fin.addCases wf.ix wg.ix, fun a =>
    Fin.addCases
      (fun i => (Fin.append_left _ _ i).trans ((wf.hw a i).trans (by rw [Fin.addCases_left])))
      (fun j => (Fin.append_right _ _ j).trans ((wg.hw a j).trans (by rw [Fin.addCases_right])))⟩

/-- Pull a `Realizes` certificate back along a static `WordEncoding.Map`. -/
theorem WordEncoding.Map.realizes {B : Basis} {α β γ : Type} [WordEncoding α] [WordEncoding β]
    {m : ℕ} {f : α → β} {p : β → Memory.Prog γ} {output : γ ↪ (Fin m → ℕ)}
    {safe : ℕ → β → Memory.State → Prop} {work : β → Memory.State → ℕ}
    (w : WordEncoding.Map f) (h : Realizes B p WordEncoding.encode output safe work) :
    Realizes B (fun a => p (f a)) WordEncoding.encode output
      (fun width a s => safe width (f a) s) (fun a s => work (f a) s) :=
  h.reindex f WordEncoding.encode w.ix w.hw

/-- Zero-work realization of returning a `WordEncoding.Map`-wired value via `pure`. -/
theorem WordEncoding.Map.pure {B : Basis} {α β : Type} [WordEncoding α] [WordEncoding β]
    {f : α → β} (w : WordEncoding.Map f) :
    Realizes B (fun a => (pure (f a) : Memory.Prog β))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  (Realizes.pure₀ WordEncoding.encode WordEncoding.encode f
    (fun i v => v (w.ix i)) (P := fun _ => True) (bound := fun v => Finset.univ.sup v)
    (fun _ _ => True) w.hw
    (fun i => GlueComputable.proj (w.ix i) (fun _ _ => Finset.le_sup (Finset.mem_univ (w.ix i))))
    (fun width _ hwords _ _ =>
      (Finset.sup_lt_iff (Nat.two_pow_pos width)).mpr fun j _ => hwords j)).consequence
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => le_rfl)

namespace Realizes

/-- Sequencing two clients that share an input environment, discarding the first answer, with
control work absorbed. -/
theorem seq₀ {B : Basis} {δ α β : Type} {k l m : ℕ}
    {p : δ → Memory.Prog α} {q : δ → Memory.Prog β}
    {input : δ ↪ (Fin k → ℕ)} {answer : α ↪ (Fin l → ℕ)} {output' : β ↪ (Fin m → ℕ)}
    {safeP : ℕ → δ → Memory.State → Prop} {safeQ : ℕ → δ → Memory.State → Prop}
    (hP : Realizes B p input answer safeP (fun _ _ => 0))
    (hQ : Realizes B q input output' safeQ (fun _ _ => 0)) :
    Realizes B (fun d => (p d).bind (fun _ => q d)) input output'
      (fun w d s => safeP w d s ∧ safeQ w d ((Memory.spec 0).clientState s (p d)))
      (fun _ _ => 0) :=
  hP.bind₀ (hQ.reindex Prod.fst _ (Fin.castAdd l) fun ⟨d, _⟩ i => by
    change input d i = Fin.append (input d) _ (Fin.castAdd l i)
    exact (Fin.append_left _ _ i).symm)

/-- Zero-work realization of returning a constant `ℕ` word `c`. -/
theorem pureConst {B : Basis} {δ : Type} [WordEncoding δ] (c : ℕ) :
    Realizes B (fun _ : δ => (pure c : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w c) (fun _ _ => 0) :=
  (pure₀ WordEncoding.encode WordEncoding.encode (fun _ => c)
    (fun _ _ => c) (P := fun _ => True) (bound := fun _ => c)
    (fun w _ => Fits w c) (fun _ _ => rfl)
    (fun _ => GlueComputable.const c (fun _ _ => le_rfl))
    (fun _ _ _ _ hc => hc)).consequence
    (fun _ _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ => le_rfl)

/-- Bind a constant `ℕ` word into a continuation, eliminating `clientResult`/`clientState` on
`pure c` from the continuation's precondition. -/
theorem bindConst {B : Basis} {ε α : Type} [WordEncoding ε] [WordEncoding α]
    (c : ℕ) {q : ε × ℕ → Memory.Prog α} {safeQ : ℕ → ε × ℕ → Memory.State → Prop}
    (hQ : Realizes B q WordEncoding.encode WordEncoding.encode safeQ (fun _ _ => 0)) :
    Realizes B (fun d => (pure c : Memory.Prog ℕ).bind (fun a => q (d, a)))
      WordEncoding.encode WordEncoding.encode
      (fun w d s => Fits w c ∧ safeQ w (d, c) s) (fun _ _ => 0) :=
  (pureConst (δ := ε) c).bind₀_of_run hQ (fun _ _ => c) (fun _ s => s)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Branch on equality of two wired `ℕ` words with absorbed control work. -/
theorem branchEq {B : Basis} {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {f₁ f₂ : ε → ℕ} {pos neg : ε → Memory.Prog α}
    {safePos safeNeg : ℕ → ε → Memory.State → Prop}
    (w₁ : WordEncoding.Map f₁) (w₂ : WordEncoding.Map f₂)
    (hp : Realizes B pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : Realizes B neg WordEncoding.encode WordEncoding.encode safeNeg (fun _ _ => 0)) :
    Realizes B (fun e => if f₁ e = f₂ e then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => (f₁ e = f₂ e → safePos w e s) ∧ (f₁ e ≠ f₂ e → safeNeg w e s))
      (fun _ _ => 0) := by
  have heq (e : ε) : test (Cond.eq (w₁.ix 0) (w₂.ix 0)) (WordEncoding.encode e) ↔ f₁ e = f₂ e := by
    change WordEncoding.encode e (w₁.ix 0) = WordEncoding.encode e (w₂.ix 0) ↔ _
    rw [← w₁.hw e 0, ← w₂.hw e 0]
    rfl
  refine ((branch₀ (Cond.eq (w₁.ix 0) (w₂.ix 0)) hp hn).congr fun e =>
    if_congr (heq e) rfl rfl).consequence (fun w e s _ _ h => ?_) (fun _ _ => le_rfl)
  grind

end Realizes

end Cslib.WordRAM.Realization
