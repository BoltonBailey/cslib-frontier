/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Classes.Space.Time
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Membership
import CslibFrontier.Computability.Complexity.Parameterized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SpaceInTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree
import CslibFrontier.Tactic.PolyTime
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id

/-! Plain computability within bounds up to constants, within a space bound, within polynomial
space and in fpt time. Upstream machines that are not tidy satisfy the plain notions;
`ComputableInO` and `ComputableInSpace` leave the write-only output uncharged, whereas
`ComputableInOWithOutput` and `ComputableInSpaceWithOutput` charge encoded output. Polynomial-space
clients, including the decider for `TQBF`, use the plain calculus directly. -/

open Lean Elab Command in
run_cmd do
  if (← getEnv).contains `Turing.MultiTapeTM.ComputableTidilyInPolySpace then
    throwError "The retired tidy polynomial-space calculus was imported"

run_elab do
  if (← Lean.getEnv).contains `Turing.MultiTapeTM.ComputableTidilyInO then
    throwError "unexpected derived tidy O predicate"

namespace CslibFrontierTests.ResourceBoundsPlain

universe u v

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Output growth is independent of transducer workspace -/

/-- The copy machine streams arbitrarily long words with zero workspace. -/
private theorem copy_uncharged :
    ComputableInO (id : List Bool → List Bool) encBits encBits (·.length) (fun _ => 0) :=
  ⟨1, computableInTimeAndSpace_id.mono (fun w => by simp [encBits_apply])
    (fun _ => Nat.zero_le _)⟩

/-- Unbounded streamed output does not satisfy a constant output-growth bound. -/
private theorem copy_output_not_constant :
    ¬BigOLe (fun w : List Bool => (encBits (id w)).length) (fun _ => 0) := by
  rintro ⟨c, hc⟩
  have h := hc (List.replicate (c + 1) true)
  simp [encBits_apply] at h

/-- Forgetting output growth admits streaming; it cannot reconstruct a constant charged bound.
Materializing the intermediate word explicitly pays its length in workspace. -/
example :
    ComputableInO (id : List Bool → List Bool) encBits encBits (·.length) (fun _ => 0) ∧
    ¬ComputableInOWithOutput (id : List Bool → List Bool) encBits encBits (·.length) (fun _ => 0) ∧
    ComputableInO (id ∘ id : List Bool → List Bool) encBits encBits
      (fun w => w.length + (id w).length) (fun w => (encBits (id w)).length) := by
  refine ⟨copy_uncharged, fun h => copy_output_not_constant h.length_le, ?_⟩
  simpa only [Nat.zero_add] using copy_uncharged.comp copy_uncharged

/-- A separate linear output bound reconstructs the charged certificate, with independently
chosen constants and the original same-machine time/workspace realization. -/
example :
    ComputableInOWithOutput (id : List Bool → List Bool) encBits encBits (·.length) (·.length) :=
  (copy_uncharged.weaken (.refl _) (.of_le fun _ => Nat.zero_le _)).with_output_bound
    (BigOLe.of_le fun _ => le_rfl)

/-- The factorization remains available at unrelated input and output universes, for both
time-space and space-only bounds. -/
example {α : Type u} {β : Type v} (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (T S : α → ℕ) :
    (ComputableInOWithOutput f encIn encOut T S ↔ ComputableInO f encIn encOut T S ∧
      BigOLe (fun a => (encOut (f a)).length) S) ∧
    (ComputableInSpaceWithOutput f encIn encOut S ↔ ComputableInSpace f encIn encOut S ∧
      BigOLe (fun a => (encOut (f a)).length) S) :=
  ⟨computableInOWithOutput_iff_computableInO_and_length_le,
    computableInSpaceWithOutput_iff_computableInSpace_and_length_le⟩

/-! ### Independent plain polynomial degrees -/

/-- A constant machine works on arbitrary encodings in unrelated universes, with zero degrees. -/
theorem constant_degree {α β : Type*} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (b : β) : ComputableInDegree (Function.const α b) encIn encOut 0 0 := by
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_const (encIn := encIn) (encOut := encOut) b
  exact ⟨⟨_, _, DegreeBounded.const c, DegreeBounded.const 0, hc⟩,
    DegreeBounded.const (encOut b).length⟩

/-- The actual copy machine needs no output charge on its zero-workspace realization. -/
theorem id_degree : ComputableInDegree (id : List Bool → List Bool) encBits encBits 1 1 :=
  .of_bounds (DegreeBounded.self.add_const 1) (DegreeBounded.const 0)
    computableInTimeAndSpace_id

/-- A small cumulative Stretch-shaped bound: quadratic rounds times linear callback cost give
cost degree three, while the seed plus emitted rounds have output degree two. The realization
is supplied once for both independent resource functions. -/
theorem degree_of_streaming_bounds {f : List Bool → List Bool} {c : ℕ}
    (hstream : ComputableInTimeAndSpace f encBits encBits
      (fun w => c * ((w.length + 1) ^ 2 + w.length + w.length ^ 2 +
        w.length ^ 2 * ((w.length + 1) + w.length + 1) + 1))
      (fun w => c * ((w.length + 1) ^ 2 + w.length + w.length ^ 2 + 1)))
    (hl : ∀ w, (f w).length ≤ w.length + w.length ^ 2) :
    ComputableInDegree f encBits encBits 3 2 := by
  have hn : DegreeBounded (fun w : List Bool => w.length) (fun w => w.length) 1 :=
    DegreeBounded.self
  have hp : DegreeBounded (fun w : List Bool => w.length) (fun w => (w.length + 1) ^ 2) 2 :=
    ⟨1, fun _ => by simp⟩
  have hround := ((hn.add_const 1).add hn).add_const 1
  have hn2 : DegreeBounded (fun w : List Bool => w.length) (fun w => w.length ^ 2) 2 := by
    simpa only [pow_two] using hn.mul hn
  have ht := ((((hp.mono_deg (by decide)).add (hn.mono_deg (by decide))).add
    (hn2.mono_deg (by decide))).add (hn2.mul hround)).add_const 1 |>.smul c
  have hs := (((hp.add (hn.mono_deg (by decide))).add hn2).add_const 1).smul c
  exact ⟨⟨_, _, ht, hs.mono_deg (by decide), hstream⟩,
    ((hn.mono_deg (by decide)).add hn2).mono hl⟩

/-- Constant and copy machines give independent plain polynomial degrees; cost degree two does not
authorize zero output degree; and the cumulative-bound client is inhabited by the copy machine. -/
example {α : Type u} {β : Type v} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (b : β) :
    ComputableInPolyTime (Function.const α b) encIn encOut ∧
    ComputableInDegree (id : List Bool → List Bool) encBits encBits 2 1 ∧
    ¬ComputableInDegree (id : List Bool → List Bool) encBits encBits 2 0 ∧
    ComputableInDegree (id : List Bool → List Bool) encBits encBits 3 2 := by
  refine ⟨(constant_degree encIn encOut b).computableInPolyTime, id_degree.mono, ?_, ?_⟩
  · rintro ⟨_, c, hl⟩
    have h := hl (List.replicate (c + 1) true)
    simp [encBits_apply] at h
  · have h : ComputableInDegree (id : List Bool → List Bool) encBits encBits 3 2 := by
      apply degree_of_streaming_bounds (c := 1)
      · exact computableInTimeAndSpace_id.mono (fun w => by simp [encBits_apply]; omega)
          (fun _ => Nat.zero_le _)
      · intro w
        exact Nat.le_add_right _ _
    fail_if_success
      have : ComputableInDegree (id : List Bool → List Bool) encBits encBits 2 2 := h.mono
    fail_if_success
      have : ComputableInDegree (id : List Bool → List Bool) encBits encBits 3 1 := h.mono
    exact h

/-! ### From upstream machines to tidy certificates -/

/-- Upstream's copy machine, which is not tidy and has no work tape, computes the identity within
linear time and space. -/
theorem id_computableInO :
    ComputableInOWithOutput (id : List Bool → List Bool) encBits encBits (·.length) (·.length) :=
  ⟨1, computableInTimeAndSpace_id.mono (fun w => by simp) fun _ => Nat.zero_le _,
    fun w => by simp [encBits_apply]⟩

/-- The copy machine computes the identity within linear space, in some time. -/
theorem id_computableInSpace :
    ComputableInSpaceWithOutput (id : List Bool → List Bool) encBits encBits (·.length) :=
  ⟨_, 1, computableInTimeAndSpace_id.mono (fun _ => le_rfl) fun _ => Nat.zero_le _,
    fun w => by simp [encBits_apply]⟩

/-- The copy machine computes the identity within polynomial space. -/
theorem id_computableInPolySpace :
    ComputableInPolySpace (id : List Bool → List Bool) encBits encBits :=
  ⟨_, fun n => n, by fun_prop,
    computableInTimeAndSpace_id.mono (fun _ => le_rfl) fun _ => Nat.zero_le _,
    fun w => by simp [encBits_apply]⟩

/-- Superlinear growth of `2 ^ (n + 2)` over `n * (n + 3)`, used to rule out logarithmic
output-length caps on linear-output transducers. -/
private theorem mul_add_three_lt_two_pow (n : ℕ) : n * (n + 3) < 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rcases m with _ | _ | m
    · norm_num
    · norm_num
    · rw [pow_succ]; nlinarith

/-- Plain charged bounds hold up to constants, while the value condition separates
`ComputableInSpaceWithOutput` from textbook uncharged `ComputableInSpace` and its `Nat.log2`
specialization `ComputableInLogSpace`. -/
example {α β : Type} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (hlog : ComputableInSpaceWithOutput f encIn encOut fun a => Nat.log2 (encIn a).length) :
    ComputableInOWithOutput (id : List Bool → List Bool) encBits encBits (·.length) (·.length) ∧
    ComputableInSpaceWithOutput (id : List Bool → List Bool) encBits encBits (·.length) ∧
    ComputableInSpace (id : List Bool → List Bool) encBits encBits (fun _ => 0) ∧
    (¬ComputableInSpaceWithOutput (id : List Bool → List Bool) encBits encBits fun _ => 0) ∧
    ComputableInLogSpace (id : List Bool → List Bool) encBits encBits ∧
    ComputableInSpace (id : List Bool → List Bool) encBits encBits (fun w => Nat.log2 w.length) ∧
    (¬ComputableInSpaceWithOutput (id : List Bool → List Bool) encBits encBits
      fun w => Nat.log2 w.length) ∧
    ComputableInLogSpace f encIn encOut ∧
    ComputableInPolySpace (id : List Bool → List Bool) encBits encBits := by
  refine ⟨id_computableInO, id_computableInSpace,
    ⟨_, 0, computableInTimeAndSpace_id.mono (fun _ => le_rfl) fun _ => Nat.zero_le _⟩, ?_,
    ComputableInLogSpace.id, ComputableInLogSpace.id, ?_, hlog.computableInSpace,
    id_computableInPolySpace⟩
  · rintro ⟨t, c, -, hl⟩
    simpa [encBits_apply] using hl (List.replicate (c + 1) true)
  · rintro ⟨t, c, -, hl⟩
    have h := hl (List.replicate (2 ^ (c + 2)) true)
    simp only [encBits_apply, id, List.length_replicate, Nat.log2_two_pow] at h
    nlinarith [mul_add_three_lt_two_pow c]

/-- A non-identity logspace transducer (`computableInLogSpace_delimit`, emitting `2 * |w| + 1`
bits per input word `w`) satisfies uncharged `ComputableInSpace` at `Nat.log2`, fails
output-charged `ComputableInSpaceWithOutput` at `Nat.log2`, and lifts through the
configuration-counting time-bound bridge (`ComputableInSpace.exists_time_two_pow`), the
logarithmic output-length bound (`ComputableInSpace.exists_log2_output_le`), and the
`ComputableInSpace` / `ComputableInO` equivalence. -/
example :
    ComputableInSpace (fun w : List Bool => encBits w) encBits (encDelimited encBits)
      (fun w => Nat.log2 w.length) ∧
    (¬ComputableInSpaceWithOutput (fun w : List Bool => encBits w) encBits (encDelimited encBits)
      (fun w => Nat.log2 w.length)) ∧
    (∃ c, ComputableInO (fun w : List Bool => encBits w) encBits (encDelimited encBits)
      (fun w => (w.length + 2) * 2 ^ (c * (Nat.log2 w.length + 1)))
      (fun w => Nat.log2 w.length)) ∧
    (∃ K, ∀ w : List Bool,
      Nat.log2 ((encDelimited encBits (encBits w)).length + 1) ≤
        K * (Nat.log2 w.length + Nat.log2 w.length + 1)) ∧
    (∃ T, ComputableInO (fun w : List Bool => encBits w) encBits (encDelimited encBits)
      T (fun w => Nat.log2 w.length)) ∧
    (∃ (t : ℕ → ℕ) (c : ℕ),
      ComputableInTimeAndSpaceOfLength (fun w : List Bool => encBits w) encBits
        (encDelimited encBits) t fun n => c * (Nat.log2 n + 1)) := by
  have hdel : ComputableInSpace (fun w : List Bool => encBits w) encBits (encDelimited encBits)
      (fun w => Nat.log2 w.length) :=
    computableInLogSpace_delimit encBits
  refine ⟨hdel, ?_, hdel.exists_time_two_pow, hdel.exists_log2_output_le,
    computableInSpace_iff_exists_computableInO.mp hdel, hdel.exists_time_of_length⟩
  rintro ⟨t, c, -, hl⟩
  have h := hl (List.replicate (2 ^ (c + 2)) true)
  simp only [encDelimited_apply, encBits_apply, length_delimit, List.length_replicate,
    Nat.log2_two_pow] at h
  nlinarith [mul_add_three_lt_two_pow c]

/-- Uncharged `ComputableInSpace` transports across equivalent encodings and weakens up to
constants without charging output length. -/
example :
    ComputableInSpace (id : List Bool → List Bool) encBits encBits (fun w => w.length) ∧
    ComputableInSpace (fun w : List Bool => w) encBits encBits (fun _ => 0) ∧
    ComputableInSpace (id ∘ (id : List Bool → List Bool)) encBits encBits (fun _ => 0) := by
  have h0 : ComputableInSpace (id : List Bool → List Bool) encBits encBits (fun _ => 0) :=
    ComputableInSpace.of_inO copy_uncharged
  exact ⟨h0.mono_le fun _ => Nat.zero_le _, h0.of_enc_eq fun _ => rfl,
    h0.of_encIn_eq id fun _ => rfl⟩

/-! ### Compositional automation within plain polynomial space -/

/-- The copy machine computes the identity in fpt time, for every parameter. -/
theorem id_computableInFPTTime (κ : List Bool → ℕ) :
    ComputableInFPTTime (id : List Bool → List Bool) encBits encBits κ :=
  ⟨fun _ => 1, 1, computableInTimeAndSpace_id.mono (fun w => by simp [encBits_apply])
    fun _ => Nat.zero_le _⟩

/-- Compose, pair, and branch functions mixing plain space and plain time
certificates; missing certificates fail cleanly; and a time bound alone suffices for fpt time. -/
example {α β γ : Type} (enc : α ↪ List Bool) {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → β} {g : β → γ} {g' h : α → γ} {c : α → Bool}
    (_u : List Bool → Bool)
    (hf : ComputableInPolySpace f encA encB) (hg : ComputableInPolySpace g encB encC)
    (hg' : ComputableInPolySpace g' encA encC)
    (hh : ComputableInPolyTime h encA encC) (hc : ComputableInPolyTime c encA encBool)
    (κ : List Bool → ℕ) :
    ComputableInPolySpace (id : α → α) enc enc ∧
    ComputableInPolySpace (fun a => g (f a)) encA encC ∧
    ComputableInPolySpace (fun a => if c a then (f a, g' a) else (f a, h a))
      encA (encProd encB encC) ∧
    ComputableInFPTTime (id : List Bool → List Bool) encBits encBits κ := by
  fail_if_success have : ComputableInPolySpace _u encBits encBool := by fun_prop
  exact ⟨by fun_prop, by fun_prop, by fun_prop,
    ComputableInTimeAndSpace.computableInFPTTime (F := fun _ => 1) (c := 1)
      (s := fun w => 2 ^ w.length)
      (computableInTimeAndSpace_id.mono (fun w => by simp) fun _ => Nat.zero_le _)⟩

/-! ### Classes through plain deciders -/

/-- The words equal to `[true]`, a problem on an infinite type. -/
private def single : Set (List Bool) := {[true]}

/-- Upstream's almost-constant machine decides `single` within constant time and zero space. -/
private theorem exists_computableInTimeAndSpace_single : ∃ c,
    ComputableInTimeAndSpace (fun w : List Bool => decide (w = [true])) encBits encBool
      (fun _ => c) fun _ => 0 :=
  computableInTimeAndSpace_of_exists_finite_ne
    ⟨false, (Set.finite_singleton [true]).subset fun w hw => by simpa using hw⟩

/-- Plain polynomial-space, uncharged `ComputableInSpace` (`DSPACE`), and fpt-time deciders give
membership in `PSPACE`, `DSPACE`, and `FPT`. -/
example (κ : List Bool → ℕ) :
    single ∈ PSPACE encBits ∧ single ∈ DSPACE encBits (fun _ => 0) ∧ single ∈ FPT encBits κ := by
  obtain ⟨c, h⟩ := exists_computableInTimeAndSpace_single
  have hf : ComputableInPolySpace (fun w : List Bool => decide (w = [true])) encBits encBool :=
    ⟨_, fun _ => 1, by fun_prop, h.mono (fun _ => le_rfl) fun _ => Nat.zero_le _,
      fun _ => by simp⟩
  have hsp : ComputableInSpace (fun w : List Bool => decide (w = [true])) encBits encBool
      (fun _ => 0) :=
    ComputableInSpace.of_bounds h (BigOLe.refl _)
  have hfpt : ComputableInFPTTime (fun w : List Bool => decide (w = [true])) encBits encBool κ :=
    ⟨fun _ => c, 0, h.mono (fun _ => by simp) fun _ => Nat.zero_le _⟩
  exact ⟨⟨_, hf, fun w => by simp [single]⟩,
    mem_DSPACE_iff_computableInSpace.mpr ⟨_, hsp, fun w => by simp [single]⟩,
    mem_FPT_iff_computableInFPTTime.mpr ⟨_, hfpt, fun w => by simp [single]⟩⟩

/-! ### From library certificates to plain ones -/

/-- Projection certificates, `polytime` list folds, and the plain deciders for `TQBF` and `SAT`
compose with plain preprocessing. -/
example {α : Type} {enc : α ↪ List Bool} {f : α → Logic.PL.QBF ℕ}
    (hf : ComputableInPolyTime f enc encQBF) :
    ComputableInOWithOutput Prod.fst (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) ∧
    ComputableInSpaceWithOutput Prod.fst (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length) ∧
    ComputableInPolySpace
      (fun word : List Bool => word.foldl (fun reversed bit => bit :: reversed) [])
      encBits encBits ∧
    (∃ dec, ComputableInPolySpace dec encQBF encBool ∧ ∀ φ, φ ∈ TQBF ↔ dec φ = true) ∧
    {a | f a ∈ TQBF} ∈ PSPACE enc ∧
    (∃ g, ComputableInFPTTime g encCNF encBool Logic.PL.CNF.numVars ∧
      ∀ φ, φ ∈ SAT ↔ g φ = true) := by
  obtain ⟨dec, hdec, hA⟩ := TQBF_mem_PSPACE
  have hcomp : ComputableInPolySpace (fun a => dec (f a)) enc encBool := by fun_prop
  obtain ⟨g, hg, hSAT⟩ := mem_FPT_iff_computableInFPTTime.mp SAT_mem_FPT
  exact ⟨(ComputableInOWithOutput.fst encBits encBits),
    ComputableInSpaceWithOutput.fst encBits encBits,
    ComputableInPolySpace.of_polyTime (by polytime),
    ⟨dec, hdec, hA⟩,
    ⟨_, hcomp, fun a => hA (f a)⟩,
    ⟨g, hg, hSAT⟩⟩

/-- `TQBF` frame and state encodings match the former right-nested tuple encodings. -/
example (f : TQBF.Frame) :
    TQBF.encFrame f =
      encProd TQBF.encToken (encProd (encSilentOption encBool) (encList TQBF.encToken))
        (f.token, f.first, f.rest) := rfl

example (s : TQBF.State) :
    TQBF.encState s =
      encProd (encList TQBF.encToken)
        (encProd (encList TQBF.encFrame) (encProd (encSilentOption encBool) encBool))
        (s.input, s.stack, s.value, s.ok) := rfl

end CslibFrontierTests.ResourceBoundsPlain
