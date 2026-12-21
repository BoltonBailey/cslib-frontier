/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.GenericRAM.Function
import CslibFrontier.Computability.GenericRAM.SparseMemory.FromList

/-!
# Slice output of an exact Real RAM

Dropping the first pair reuses the input payload. For a nonempty list the program writes a
new length header over the first pair's second coordinate and returns that address. For an
empty list it returns the original header. The two cases use seven and three instructions,
respectively, including halt.
-/

set_option linter.privateModule false

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

private noncomputable abbrev points : ValueEncoding real (List (ℝ × ℝ)) :=
  encList (encProd encReal encReal)

private noncomputable def dropFirst : Program real 3 :=
  [.op (.load 1 0),
   .branch (.test .wordEq ![1, 0]) 6,
   .op (.const 2 (.word 1)),
   .op (.alu .wordSub 1 ![1, 2]),
   .op (.const 2 (.word 2)),
   .op (.store 2 1),
   .halt 2]

private theorem dropFirst_correct (l : List (ℝ × ℝ)) (w : ℕ) (hw : 6 < 2 ^ w)
    (hi : InputFits w (points.encode l)) :
    ∃ n, ExecutesSlice w dropFirst (.initList (.inl 0) (points.encode l))
      (points.encode l.tail) n ∧ n ≤ 7 := by
  have hlen : l.length < 2 ^ w := by
    have h := hi.2 (.inl l.length) (by simp [points])
    simpa [admissible] using h
  let s : State real 3 := .initList (.inl 0) (points.encode l)
  let loaded := s.data.set 1 (.inl l.length)
  have hload : Next w dropFirst s ⟨1, loaded⟩ := by
    simp! [Next, step, dropFirst, s, loaded, Op.eval, Outcome.continue, real, model, address,
      State.initList, Data.init, Data.move, admissible, points, show 0 < 2 ^ w by omega,
      show 1 < 2 ^ w by omega, hlen]
  have hhalt {x : Data real 3} {ptr : ℕ} (hp : ptr < 2 ^ w) (hx : x.regs 2 = .inl ptr) :
      step w dropFirst ⟨6, x⟩ = .halt (.inl ptr) := by
    simp! [step, dropFirst, real, model, hw, hx, admissible, hp]
  cases l with
  | nil =>
    have hbranch : Next w dropFirst ⟨1, loaded⟩ ⟨6, loaded⟩ := by
      simp! [Next, step, dropFirst, Cond.eval, Outcome.continue, real, model,
        evalTest, admissible, Function.comp_def, Fin.forall_fin_two,
        loaded, s, Data.set, show 0 < 2 ^ w by omega, show 1 < 2 ^ w by omega, hw]
    have hr : Runs w dropFirst s ⟨6, loaded⟩ 2 :=
      (Relation.RelatesInSteps.single hbranch).head _ _ _ _ hload
    refine ⟨3, executesSlice_of_runs hr (hhalt (by omega) ?_) (by omega) ?_ ?_ ?_, by decide⟩
    · rfl
    · simpa [points] using (show 1 ≤ 2 ^ w by omega)
    · exact State.outputsSlice_initList (M := real) (r := 3) (.inl 0) (points.encode []) rfl
    · exact hi.2
  | cons p l =>
    let decrement := (loaded.set 2 (.inl 1)).set 1 (.inl l.length)
    let pointer := decrement.set 2 (.inl 2)
    let stored := pointer.write 2 (.inl l.length)
    have hlen' : l.length + 1 < 2 ^ w := hlen
    have hn : l.length < 2 ^ w := by omega
    have hbranch : Next w dropFirst ⟨1, loaded⟩ ⟨2, loaded⟩ := by
      simp! [Next, step, dropFirst, Cond.eval, Outcome.continue, real, model, evalTest,
        admissible, Function.comp_def, Fin.forall_fin_two, loaded, s, Data.set, hlen',
        show 0 < 2 ^ w by omega, show 1 < 2 ^ w by omega, show 2 < 2 ^ w by omega]
    have hone : Next w dropFirst ⟨2, loaded⟩ ⟨3, loaded.set 2 (.inl 1)⟩ := by
      simp! [Next, step, dropFirst, Op.eval, Outcome.continue, real, model, Data.put, constant,
        admissible, show 1 < 2 ^ w by omega, show 2 < 2 ^ w by omega, show 3 < 2 ^ w by omega]
    have hsub : Next w dropFirst ⟨3, loaded.set 2 (.inl 1)⟩ ⟨4, decrement⟩ := by
      simp! [Next, step, dropFirst, Op.eval, Outcome.continue, real, model, Data.put, Data.set,
        evalOp, admissible, Function.comp_def, Fin.forall_fin_two, decrement, loaded,
        hlen', hn, show 1 < 2 ^ w by omega, show 3 < 2 ^ w by omega, show 4 < 2 ^ w by omega]
    have htwo : Next w dropFirst ⟨4, decrement⟩ ⟨5, pointer⟩ := by
      simp! [Next, step, dropFirst, Op.eval, Outcome.continue, real, model, Data.put, constant,
        admissible, pointer, show 2 < 2 ^ w by omega, show 4 < 2 ^ w by omega,
        show 5 < 2 ^ w by omega]
    have hstore : Next w dropFirst ⟨5, pointer⟩ ⟨6, stored⟩ := by
      simp! [Next, step, dropFirst, Op.eval, Outcome.continue, real, model, address, admissible,
        pointer, decrement, stored, Data.set, hn, show 2 < 2 ^ w by omega,
        show 5 < 2 ^ w by omega, hw]
    have hr : Runs w dropFirst s ⟨6, stored⟩ 6 :=
      (((((Relation.RelatesInSteps.single hstore).head _ _ _ _ htwo).head _ _ _ _ hsub).head
        _ _ _ _ hone).head _ _ _ _ hbranch).head _ _ _ _ hload
    have hvalues : ∀ v ∈ points.encode l, admissible w v = true := by
      intro v hv
      rw [encList_encode] at hv
      rcases List.mem_cons.1 hv with rfl | hv
      · simp [admissible, hn]
      · exact hi.2 v (by simp [points, List.flatMap_cons, hv])
    have hroom : 2 + (points.encode l).length ≤ 2 ^ w := by
      have h := hi.1
      simp only [points, encList_encode, List.length_cons, List.flatMap_cons, encProd_encode,
        encField_encode, List.cons_append, List.nil_append] at h ⊢
      omega
    have hmem : OutputsSlice stored.mem 2 (points.encode l) := by
      have hin : OutputsSlice s.data.mem 0 (points.encode (p :: l)) :=
        State.outputsSlice_initList (M := real) (r := 3) (.inl 0) (points.encode (p :: l)) rfl
      have htail : OutputsSlice s.data.mem 3 (l.flatMap (encProd encReal encReal).encode) := by
        simp only [points, encList_encode, List.flatMap_cons, encProd_encode, encField_encode,
          List.cons_append, List.nil_append, outputsSlice_cons] at hin
        obtain ⟨_, _, _, htail⟩ := hin
        exact htail
      rw [encList_encode]
      refine outputsSlice_cons.mpr ⟨by simp [stored, Data.write], ?_⟩
      refine htail.congr fun j hj _ => ?_
      exact Function.update_of_ne (show j ≠ 2 by omega) _ _
    exact ⟨7, executesSlice_of_runs hr (hhalt (by omega) rfl) (by omega) hroom hmem hvalues,
      le_rfl⟩

private theorem dropFirst_at_logWidth {size : List (ℝ × ℝ) → ℕ} (l : List (ℝ × ℝ)) (w : ℕ)
    (hw : Cslib.WordRAM.logWidth 3 (size l) ≤ w) (hi : InputFits w (points.encode l)) :
    ∃ n, ExecutesSlice w dropFirst (.initList (.inl 0) (points.encode l))
      (points.encode l.tail) n ∧ n ≤ 7 := by
  have hw' : 3 ≤ w := by unfold Cslib.WordRAM.logWidth at hw; omega
  have hp : (2 : ℕ) ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw'
  exact dropFirst_correct l w (by omega) hi

example : UniformComputableInOLogWord points points List.tail List.length (fun _ => 1) := by
  exact UniformComputableInOLogWord.of_program (k := 3) (c := 7) dropFirst (by decide)
    (by decide) dropFirst_at_logWidth

example : RealComputableInO (List.tail (α := ℝ × ℝ)) (fun _ => 1) := by
  exact UniformComputableInOLogWord.of_program (k := 3) (c := 7) dropFirst (by decide)
    (by decide) dropFirst_at_logWidth

example : RealSearchComputableInO (fun l : List (ℝ × ℝ) => l ≠ [])
    (fun l out => ∃ p, l = p :: out) (fun _ => 1) (size := List.length) := by
  apply UniformSearchComputableInOLogWord.of_program (k := 3) (c := 7) dropFirst
    (by decide) (by decide)
  rintro (_ | ⟨p, l⟩) hl
  · exact (hl rfl).elim
  · exact ⟨l, ⟨p, rfl⟩, dropFirst_at_logWidth (p :: l)⟩

example :
    (HasValueEncoding.encoding (M := real) (α := Option (ℕ ⊕ Bool))).encode
      (some (.inr true)) = [.inl 1, .inl 1, .inl 1] := by
  change (encOption (encSum encRealWord encRealBool)).encode _ = _
  simp

example (mem : ℕ → real.Value) (ptr n : ℕ) (xs : List real.Value)
    (hword : mem ptr = .inl n) (hrest : OutputsSlice mem (ptr + 1) xs) :
    OutputsSlice mem ptr (encRealWord.encode n ++ xs) := by
  apply outputsSlice_append.mpr
  exact ⟨by simpa using hword, by simpa using hrest⟩

example (l : List (ℕ × ℝ)) :
    (encList (encProd encRealWord encReal)).size l = l.length * 2 + 1 :=
  encList_size_of_fixedLength _ (by simp) l

example {d : ℕ} (l : List (EuclideanSpace ℝ (Fin d))) :
    (encList (encEuclidean d)).size l = l.length * d + 1 :=
  encList_size_of_fixedLength _ (by simp) l

example {n w : ℕ} (hw : Cslib.WordRAM.logWidth 3 n ≤ w) : 3 * n < 2 ^ w :=
  Cslib.WordRAM.mul_lt_two_pow_of_logWidth_le (K := 3)
    (by simpa only [show Nat.log 2 3 + 2 = 3 by decide] using hw)

example (k : ℕ) : 1 ≤ 2 ^ Cslib.WordRAM.logWidth k 0 := by
  simpa using Cslib.WordRAM.two_pow_logWidth_ge_pow k 0

example {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (HasValueEncoding.encoding (M := real)).encode v =
      List.ofFn (fun i : Fin d => .inr (v i)) :=
  encEuclidean_encode v

example :
    ExecutesSlice (M := real) (r := 1) 0 [.halt 0] (.initList (.inl 0) []) [] 1 ∧
      Executes (M := real) (r := 1) 0 [.halt 0] (.initList (.inr 0) []) (.inr 0) 1 ∧
      ¬ ExecutesSlice (M := real) (r := 1) 0 [.halt 0] (.initList (.inr 0) []) [] 1 := by
  constructor
  · exact executesSlice_of_runs (ptr := 0) (.refl _) rfl (by decide) (by decide)
      (by simp) (by simp)
  · let s : State real 1 := .initList (.inr 0) []
    have hhalt : Executes (M := real) 0 [.halt 0] s (.inr 0) 1 := .halt rfl
    refine ⟨hhalt, ?_⟩
    rintro ⟨t, m, v, ptr, hr, hh, hn, haddr, _, _⟩
    have hv : Executes (M := real) 0 [.halt 0] s v 1 := ⟨t, m, hr, hh, hn⟩
    rw [(hv.unique hhalt).1] at haddr
    change none = some ptr at haddr
    cases haddr

example (l : List (ℝ × ℝ)) (i : ℕ) :
    (State.initList (M := real) (r := 3) (.inl 0) (points.encode l)).data.mem i =
      SparseMemory.read (.inl 0) i (SparseMemory.tabulateFrom 0 (points.encode l)) := by
  change (points.encode l).getD i (.inl 0) = _
  simp [SparseMemory.read_tabulateFrom]
