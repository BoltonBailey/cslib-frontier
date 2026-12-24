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
    (hi : InputFits w (points.encode l)) (mem : ℕ → real.Value)
    (hmem0 : InitialMemory w (points.encode l) mem) :
    ∃ n, ExecutesSlice w dropFirst ⟨0, Data.init (.inl 0) mem⟩
      (points.encode l.tail) n ∧ n ≤ 7 := by
  have hlen : l.length < 2 ^ w := by
    have h := hi.2 (.inl l.length) (by simp [points])
    simpa [admissible] using h
  have hhead : mem 0 = .inl l.length :=
    (hmem0.mem_eq_getElem (i := 0) (by simp [points])).trans (encList_getElem_zero _ l)
  let s : State real 3 := ⟨0, Data.init (.inl 0) mem⟩
  let loaded := s.data.set 1 (.inl l.length)
  have hload : Next w dropFirst s ⟨1, loaded⟩ := by
    simp! [Next, step, dropFirst, s, loaded, Op.eval, Outcome.continue, real, model, address,
      Data.init, Data.move, admissible, hhead, show 0 < 2 ^ w by omega,
      show 1 < 2 ^ w by omega, hlen]
  have hhalt {x : Data real 3} {ptr : ℕ} (hp : ptr < 2 ^ w) (hx : x.regs 2 = .inl ptr) :
      step w dropFirst ⟨6, x⟩ = .halt (.inl ptr) := by
    simp! [step, dropFirst, real, model, hw, hx, admissible, hp]
  cases l with
  | nil =>
    have hbranch : Next w dropFirst ⟨1, loaded⟩ ⟨6, loaded⟩ := by
      simp! [Next, step, dropFirst, Cond.eval, Outcome.continue, real, model,
        evalTest, admissible, Function.comp_def, Fin.forall_fin_two,
        loaded, s, Data.init, Data.set, show 0 < 2 ^ w by omega, show 1 < 2 ^ w by omega, hw]
    have hr : Runs w dropFirst s ⟨6, loaded⟩ 2 :=
      (Relation.RelatesInSteps.single hbranch).head _ _ _ _ hload
    refine ⟨3, executesSlice_of_runs hr (hhalt (by omega) ?_) (by omega) ?_ ?_ ?_, by decide⟩
    · rfl
    · simpa [points] using (show 1 ≤ 2 ^ w by omega)
    · exact hmem0.1
    · exact hi.2
  | cons p l =>
    let decrement := (loaded.set 2 (.inl 1)).set 1 (.inl l.length)
    let pointer := decrement.set 2 (.inl 2)
    let stored := pointer.write 2 (.inl l.length)
    have hlen' : l.length + 1 < 2 ^ w := hlen
    have hn : l.length < 2 ^ w := by omega
    have hbranch : Next w dropFirst ⟨1, loaded⟩ ⟨2, loaded⟩ := by
      simp! [Next, step, dropFirst, Cond.eval, Outcome.continue, real, model, evalTest,
        admissible, Function.comp_def, Fin.forall_fin_two, loaded, s, Data.init, Data.set, hlen',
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
      have hin : OutputsSlice s.data.mem 0 (points.encode (p :: l)) := hmem0.1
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

private theorem dropFirst_at_logWidth (size : List (ℝ × ℝ) → ℕ) (T : ℕ → ℕ)
    (l : List (ℝ × ℝ)) (w : ℕ) (hw : Cslib.WordRAM.logWidth 3 (size l) ≤ w)
    (hi : InputFits w (points.encode l)) (mem : ℕ → real.Value)
    (hmem0 : InitialMemory w (points.encode l) mem) :
    ∃ n, ExecutesSlice w dropFirst ⟨0, Data.init (.inl 0) mem⟩
      (points.encode l.tail) n ∧ n ≤ 7 * (T (size l) + 1) := by
  have hw' : 3 ≤ w := by unfold Cslib.WordRAM.logWidth at hw; omega
  have hp : (2 : ℕ) ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw'
  obtain ⟨n, hexec, hn⟩ := dropFirst_correct l w (by omega) hi mem hmem0
  exact ⟨n, hexec, hn.trans (Nat.le_mul_of_pos_right 7 (Nat.succ_pos _))⟩

example : UniformComputableInOLogWord points points List.tail List.length (fun _ => 1) := by
  exact UniformComputableInOLogWord.of_program (k := 3) (c := 7) dropFirst (by decide)
    (by decide) (dropFirst_at_logWidth List.length (fun _ => 1))

example : RealComputableInO (List.tail (α := ℝ × ℝ)) (fun _ => 1) := by
  exact UniformComputableInOLogWord.of_program (k := 3) (c := 7) dropFirst (by decide)
    (by decide) (dropFirst_at_logWidth points.size (fun _ => 1))

example : RealComputableInO (List.tail (α := ℝ × ℝ)) (fun n => n * Nat.log 2 n) := by
  exact UniformComputableInOLogWord.of_program (k := 3) (c := 7) dropFirst (by decide)
    (by decide) (dropFirst_at_logWidth points.size (fun n => n * Nat.log 2 n))

example : RealSearchComputableInO (fun l : List (ℝ × ℝ) => l ≠ [])
    (fun l out => ∃ p, l = p :: out) (fun _ => 1) (size := List.length) := by
  apply UniformSearchComputableInOLogWord.of_program (k := 3) (c := 7) dropFirst
    (by decide) (by decide)
  rintro (_ | ⟨p, l⟩) hl
  · exact (hl rfl).elim
  · exact ⟨l, ⟨p, rfl⟩, dropFirst_at_logWidth List.length (fun _ => 1) (p :: l)⟩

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

/-! ## Nonuniform width-bounded literal family and oversized-denominator boundary -/

private def unitDenRat (m : ℕ) (hm : 0 < m) : ℚ :=
  ⟨1, m, hm.ne', Nat.coprime_one_left m⟩

private noncomputable def boundedLiteralFamily (w : ℕ) : Program real 3 :=
  if h : 3 ≤ w then
    have hm : 0 < 2 ^ w - 1 := by
      have : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    [.op (.load 1 0),
     .op (.const 2 (.rational (unitDenRat (2 ^ w - 1) hm))),
     .op (.alu .sub 2 ![2, 2]),
     .op (.alu .add 1 ![1, 2]),
     .op (.store 0 1),
     .halt 0]
  else []

private theorem boundedLiteralFamily_literalsFit (w : ℕ) :
    ProgramLiteralsFit w (boundedLiteralFamily w) := by
  intro instr hinstr
  unfold boundedLiteralFamily at hinstr
  split_ifs at hinstr with hw
  · have hpow : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hinstr
    rcases hinstr with rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · change (1 : ℕ) < 2 ^ w ∧ 2 ^ w - 1 < 2 ^ w
      omega
    · trivial
    · trivial
    · trivial
    · trivial
  · simp at hinstr

example : ComputableInTime encReal encReal (fun x : ℝ => x) (fun _ _ => 6)
    (fun _ w => 3 ≤ w) := by
  refine ⟨3, boundedLiteralFamily, ⟨6, fun w => ?_⟩, boundedLiteralFamily_literalsFit,
    fun x _ => ⟨InputFits.exists_ge (encReal.encode x) 3, x, rfl, ?_⟩⟩
  · unfold boundedLiteralFamily
    split_ifs <;> simp
  · intro w hw _ mem hmem
    have hpow : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    have hm : 0 < 2 ^ w - 1 := by omega
    have hcell0 : mem 0 = .inr x := by simpa using hmem.mem_eq_getElem (i := 0) (by simp)
    let q : ℚ := unitDenRat (2 ^ w - 1) hm
    let qr : ℝ := (q.num : ℝ) / (q.den : ℝ)
    let s0 : State real 3 := ⟨0, Data.init (.inl 0) mem⟩
    let d1 := s0.data.set 1 (.inr x)
    let d2 := d1.set 2 (.inr qr)
    let d3 := d2.set 2 (.inr 0)
    let d4 := d3.set 1 (.inr x)
    let d5 := d4.write 0 (.inr x)
    have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hs1 : Next w (boundedLiteralFamily w) s0 ⟨1, d1⟩ := by
      simp! [Next, step, boundedLiteralFamily, hw, s0, d1, Op.eval, Outcome.continue, real, model,
        address, Data.init, Data.move, admissible, hcell0, show 0 < 2 ^ w by omega,
        show 1 < 2 ^ w by omega]
    have hs2 : Next w (boundedLiteralFamily w) ⟨1, d1⟩ ⟨2, d2⟩ := by
      simp! [Next, step, boundedLiteralFamily, hw, d2, Op.eval, Outcome.continue, real, model,
        constant, Data.put, admissible, q, qr, hqden, show 1 < 2 ^ w by omega,
        show 2 < 2 ^ w by omega]
    have hs3 : Next w (boundedLiteralFamily w) ⟨2, d2⟩ ⟨3, d3⟩ := by
      simp! [Next, step, boundedLiteralFamily, hw, d1, d2, d3, Op.eval, Outcome.continue, real,
        model, evalOp, Data.put, Data.set, admissible, Fin.forall_fin_two, Function.comp_def,
        sub_self, show 2 < 2 ^ w by omega, show 3 < 2 ^ w by omega]
    have hs4 : Next w (boundedLiteralFamily w) ⟨3, d3⟩ ⟨4, d4⟩ := by
      simp! [Next, step, boundedLiteralFamily, hw, d1, d2, d3, d4, Op.eval, Outcome.continue,
        real, model, evalOp, Data.put, Data.set, admissible, Fin.forall_fin_two, Function.comp_def,
        add_zero, show 3 < 2 ^ w by omega, show 4 < 2 ^ w by omega]
    have hs5 : Next w (boundedLiteralFamily w) ⟨4, d4⟩ ⟨5, d5⟩ := by
      simp! [Next, step, boundedLiteralFamily, hw, s0, d1, d2, d3, d4, d5, Op.eval,
        Outcome.continue, real, model, address, Data.init, Data.set, admissible,
        show 0 < 2 ^ w by omega, show 4 < 2 ^ w by omega, show 5 < 2 ^ w by omega]
    have hhalt : step w (boundedLiteralFamily w) ⟨5, d5⟩ = .halt (.inl 0) := by
      simp! [step, boundedLiteralFamily, hw, s0, d1, d2, d3, d4, d5, Data.write, Data.set,
        Data.init, real, model, admissible, show 0 < 2 ^ w by omega, show 5 < 2 ^ w by omega]
    have hruns : Runs w (boundedLiteralFamily w) s0 ⟨5, d5⟩ 5 :=
      ((((Relation.RelatesInSteps.single hs5).head _ _ _ _ hs4).head _ _ _ _ hs3).head
        _ _ _ _ hs2).head _ _ _ _ hs1
    refine ⟨6, executesSlice_of_runs hruns hhalt (by omega)
      (by simpa using (show 1 ≤ 2 ^ w by omega)) ?_ (by simp [admissible]), le_rfl⟩
    rw [encField_encode, outputsSlice_cons]
    exact ⟨by simp [d5, Data.write], by simp⟩

example (w : ℕ) :
    let q : ℚ := unitDenRat (2 ^ w) (Nat.two_pow_pos w)
    q.den = 2 ^ w ∧
      ¬ ProgramLiteralsFit (r := 2) w
          ([.op (.const 1 (.rational q)), .halt 0] : Program real 2) := by
  intro q
  refine ⟨rfl, fun hfit => ?_⟩
  exact Nat.not_lt_of_ge le_rfl (hfit (.op (.const 1 (.rational q))) List.mem_cons_self).2

/-! ## Uninitialized tail cells cannot be returned across arbitrary admissible padding -/

private noncomputable def uninitTail : Program real 2 :=
  [.op (.const 1 (.word 1)),
   .halt 1]

private noncomputable abbrev uninitInit (mem : ℕ → real.Value) : Data real 2 :=
  Data.init (.inl 0) mem

private theorem uninitTail_step (mem : ℕ → real.Value) :
    Next (M := real) 1 uninitTail ⟨0, uninitInit mem⟩ ⟨1, (uninitInit mem).set 1 (.inl 1)⟩ ∧
      step (M := real) 1 uninitTail ⟨1, (uninitInit mem).set 1 (.inl 1)⟩ = .halt (.inl 1) := by
  constructor
  · simp! [Next, step, uninitTail, uninitInit, Op.eval, Outcome.continue, real, model, constant,
      Data.put, Data.init, admissible]
  · simp! [step, uninitTail, uninitInit, Data.set, Data.init, real, model, admissible]

example :
    let inp := encReal.encode (0 : ℝ)
    let mem₀ : ℕ → real.Value := fun i => inp.getD i (.inl 0)
    let mem₁ : ℕ → real.Value := fun i => inp.getD i (.inr 0)
    InitialMemory 1 inp mem₀ ∧
      ExecutesSlice (M := real) 1 uninitTail ⟨0, uninitInit mem₀⟩ (encRealBool.encode false) 2 ∧
      InitialMemory 1 inp mem₁ ∧
      (¬ ∃ n, ExecutesSlice (M := real) 1 uninitTail ⟨0, uninitInit mem₁⟩
        (encRealBool.encode false) n) ∧
      ¬ ProgramsSolveInTime encReal encRealBool (fun _ => uninitTail) (fun _ => True)
        (fun _ b => b = false) (fun _ _ => 2) (fun _ w => 1 ≤ w) := by
  intro inp mem₀ mem₁
  obtain ⟨hstep₀, hhalt₀⟩ := uninitTail_step mem₀
  obtain ⟨hstep₁, hhalt₁⟩ := uninitTail_step mem₁
  have hexec₀ :
      ExecutesSlice (M := real) 1 uninitTail ⟨0, uninitInit mem₀⟩ (encRealBool.encode false) 2 :=
    executesSlice_of_runs (.single hstep₀) hhalt₀ (by decide) (by simp)
      (by simp [uninitInit, Data.set, Data.init, mem₀, inp]) (by simp [admissible])
  have hnot₁ :
      ¬ ∃ n, ExecutesSlice (M := real) 1 uninitTail ⟨0, uninitInit mem₁⟩
        (encRealBool.encode false) n := by
    rintro ⟨_, t, m, v, ptr, hruns, hhalt, rfl, haddr, hout, _⟩
    let s₁ : State real 2 := ⟨0, uninitInit mem₁⟩
    let u : State real 2 := ⟨1, (uninitInit mem₁).set 1 (.inl 1)⟩
    have hstop {w z : State real 2} {k : ℕ} (hr : Runs (M := real) 1 uninitTail w z k)
        (hw : w = u) (hh : step (M := real) 1 uninitTail z = .halt v) :
        z = u ∧ v = .inl 1 := by
      induction hr using Relation.RelatesInSteps.head_induction_on with
      | hrefl => subst hw; exact ⟨rfl, Outcome.halt.inj (hh.symm.trans hhalt₁)⟩
      | hhead hnext _ _ => subst hw; rw [Next, hhalt₁] at hnext; cases hnext
    have htu {w : State real 2} (hr : Runs (M := real) 1 uninitTail w t m) (hw : w = s₁) :
        t = u ∧ v = .inl 1 := by
      induction hr using Relation.RelatesInSteps.head_induction_on with
      | hrefl =>
        subst hw
        rw [show step (M := real) 1 uninitTail s₁ = .next u from hstep₁] at hhalt
        cases hhalt
      | hhead hnext hrest _ =>
        subst hw
        exact hstop hrest (Outcome.next.inj (hnext.symm.trans hstep₁)) hhalt
    obtain ⟨rfl, rfl⟩ := htu hruns rfl
    have hptr : ptr = 1 := by simpa [model, address] using haddr.symm
    subst hptr
    have hcell : u.data.mem 1 = .inl 0 := by
      rw [encBool_encode] at hout
      exact (outputsSlice_cons.mp hout).1
    simp [u, uninitInit, Data.set, Data.init, mem₁, inp] at hcell
  refine ⟨InitialMemory.initList 1 inp, hexec₀, InitialMemory.padField 1 inp 0, hnot₁, ?_⟩
  intro hsolve
  obtain ⟨_, _, rfl, hrun⟩ := hsolve 0 trivial
  have hfit : InputFits 1 inp := by simp [InputFits, inp, admissible]
  obtain ⟨n, hexec, _⟩ := hrun 1 le_rfl hfit mem₁ (InitialMemory.padField 1 inp 0)
  exact hnot₁ ⟨n, hexec⟩
