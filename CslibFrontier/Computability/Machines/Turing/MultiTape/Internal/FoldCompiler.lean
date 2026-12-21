/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/
module
-- upstream: candidate
-- vendored: existing fold assembly from crei/tidy-universal @7f7c0696.
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearCodecPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ConditionalMachine

/-! # The existing fold compiler from supplied machine witnesses -/
namespace Turing.MultiTapeTM.Internal.FoldCompiler
universe u
variable {α β : Type u} (step : β → α → β) (a₀ : α) (b₀ : β)
/-- The argument of `step` in a round: the accumulator and the head of the rest of the list. -/
def arg (o : Option (List α × β)) : β × α :=
  ((o.getD ([], b₀)).2, (o.getD ([], b₀)).1.headD a₀)

/-- The state after a round: the tail of the rest of the list, and the new accumulator. -/
def next (o : Option (List α × β)) : List α × β :=
  ((o.getD ([], b₀)).1.tail, step (arg a₀ b₀ o).1 (arg a₀ b₀ o).2)

/-- One round of the fold on the state `some (l, b)`: `some (l.tail, step b a)` for the head `a` of
`l`, or `none` if `l` is empty. Defaults `a₀` and `b₀` make it total. -/
def foldStep (o : Option (List α × β)) : Option (List α × β) :=
  if (o.getD ([], b₀)).1.isEmpty then none else some (next step a₀ b₀ o)

@[simp]
lemma foldStep_none : foldStep step a₀ b₀ none = none := by
  simp [foldStep]

@[simp]
lemma foldStep_cons (a : α) (l : List α) (b : β) :
    foldStep step a₀ b₀ (some (a :: l, b)) = some (l, step b a) := by
  simp [foldStep, next, arg]

lemma iterate_foldStep (l : List α) (b : β) {n : ℕ} (hn : n ≤ l.length) :
    (foldStep step a₀ b₀)^[n] (some (l, b)) = some (l.drop n, (l.take n).foldl step b) := by
  induction n generalizing l b with
  | zero => simp
  | succ n ih =>
    rcases l with _ | ⟨a, l⟩
    · simp at hn
    · simpa [Function.iterate_succ_apply, foldStep_cons] using ih l (step b a) (by simp_all)

/-- Wrap an option encoding as a silent encoding (`none ↦ []`, `some p ↦ true :: encO (some p)`),
so `iterateWhile` detects termination on the empty word for any `OptionEncoding`. -/
private def silentEmb {S : Type*} (encO : Option S ↪ List Bool) : Option S ↪ List Bool :=
  ⟨fun o => o.elim [] fun _ => true :: encO o, by
    rintro (_ | a) (_ | b) h <;> simp_all⟩

@[local simp]
private lemma silentEmb_apply {S : Type*} (encO : Option S ↪ List Bool) (o : Option S) :
    silentEmb encO o = o.elim [] fun _ => true :: encO o := rfl

private lemma encodeSilent {S : Type*} {enc₁ : S ↪ List Bool} {encO : Option S ↪ List Bool}
    [hOE : OptionEncoding enc₁ encO] :
    ComputableInDegree (id : Option S → Option S) encO (silentEmb encO) 1 1 := by
  convert ComputableInDegree.ite hOE.isNone
    ((ComputableInDegree.const (encIn := encO) (encMid := silentEmb encO)
      (none : Option S)).restrict _)
    (ComputableInDegree.of_cons_true (f := id ∘ Subtype.val)
      fun ⟨o, ho⟩ => by cases o <;> simp at ho ⊢) using 1
  · funext o
    cases o <;> rfl
  all_goals decide

private lemma decodeSilent {S : Type*} (encO : Option S ↪ List Bool) :
    ComputableInDegree (id : Option S → Option S) (silentEmb encO) encO 1 1 :=
  ComputableInDegree.of_isEmpty_ite none (fun o ho => by cases o <;> simp at ho ⊢)
    (ComputableInDegree.of_tail fun ⟨o, ho⟩ => by
      cases o with
      | none => simp at ho
      | some _ => rfl)

private lemma optionEncoding_silentEmb {S : Type*} {enc₁ : S ↪ List Bool}
    {encO : Option S ↪ List Bool} [hOE : OptionEncoding enc₁ encO] :
    OptionEncoding enc₁ (silentEmb encO) where
  isNone := ⟨(ComputableInDegree.of_isEmpty fun o => by cases o <;> rfl).1,
    ⟨1, fun _ => by simp⟩⟩
  some := (encodeSilent (enc₁ := enc₁) (encO := encO)).comp hOE.some
  getD d := (hOE.getD d).comp (decodeSilent encO)

/-- Compose two tidily computing machines, absorbing intermediate word length and fixed tape
overhead into one multiplicative constant. -/
private lemma tidy_comp {X : Type*} {x w y : X → List Bool} {T₁ S₁ T₂ S₂ L : X → ℕ}
    {c₁ c₂ cL : ℕ} {k₁ k₂ : ℕ} {Q₁ Q₂ : Type} [Finite Q₁] [Finite Q₂]
    {tm₁ : MultiTapeTM k₁ Bool Q₁} {tm₂ : MultiTapeTM k₂ Bool Q₂}
    (h₁ : ∀ a, tm₁.ComputesTidilyInTimeAndSpace (x a) (w a) (c₁ * (T₁ a + 1)) (c₁ * (S₁ a + 1)))
    (h₂ : ∀ a, tm₂.ComputesTidilyInTimeAndSpace (w a) (y a) (c₂ * (T₂ a + 1)) (c₂ * (S₂ a + 1)))
    (hl : ∀ a, (w a).length ≤ cL * (L a + 1)) :
    ∃ c, ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM k Bool Q), ∀ a,
      tm.ComputesTidilyInTimeAndSpace (x a) (y a)
        (c * (T₁ a + T₂ a + L a + 1)) (c * (S₁ a + S₂ a + L a + 1)) := by
  refine ⟨c₁ + c₂ + 5 * cL + 6 * max k₁ k₂ + 20, _, _, inferInstance, tm₂.comp tm₁ true,
    fun a => ((h₁ a).comp (h₂ a) true).mono ?_ ?_⟩
  all_goals
    have h5 := Nat.mul_le_mul_left 5 (hl a)
    ring_nf at h5 ⊢
    omega

/-- Compose a tidily computing machine with a linear-time machine on its output word. -/
private lemma tidy_comp_linear {X : Type*} {x w y : X → List Bool} {T₁ S₁ L : X → ℕ}
    {c₁ c₂ cL : ℕ} {k₁ k₂ : ℕ} {Q₁ Q₂ : Type} [Finite Q₁] [Finite Q₂]
    {tm₁ : MultiTapeTM k₁ Bool Q₁} {tm₂ : MultiTapeTM k₂ Bool Q₂}
    (h₁ : ∀ a, tm₁.ComputesTidilyInTimeAndSpace (x a) (w a) (c₁ * (T₁ a + 1)) (c₁ * (S₁ a + 1)))
    (h₂ : ∀ a, tm₂.ComputesTidilyInTimeAndSpace (w a) (y a)
      (c₂ * ((w a).length + 1)) (c₂ * ((w a).length + 1)))
    (hl : ∀ a, (w a).length ≤ cL * (L a + 1)) :
    ∃ c, ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM k Bool Q), ∀ a,
      tm.ComputesTidilyInTimeAndSpace (x a) (y a)
        (c * (T₁ a + L a + 1)) (c * (S₁ a + L a + 1)) := by
  refine ⟨c₁ + (c₂ + 5) * cL + c₂ + 6 * max k₁ k₂ + 20, _, _, inferInstance, tm₂.comp tm₁ true,
    fun a => ((h₁ a).comp (h₂ a) true).mono ?_ ?_⟩
  all_goals
    have h := Nat.mul_le_mul_left (c₂ + 5) (hl a)
    ring_nf at h ⊢
    omega

/-- The cost of a round beyond reading the state: `u` of the argument of `step` plus the length of
the next state, unless the list is empty. -/
def roundCost (encS : List α × β ↪ List Bool) (u : β × α → ℕ) (o : Option (List α × β)) : ℕ :=
  if (o.getD ([], b₀)).1.isEmpty then 0 else u (arg a₀ b₀ o) + (encS (next step a₀ b₀ o)).length


variable {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encL : List α ↪ List Bool}
  {encBA : β × α ↪ List Bool} {encS : List α × β ↪ List Bool}
  {encO : Option (List α × β) ↪ List Bool}

/-- Assemble one existing fold round, with independent callback clocks and workspace. -/
private theorem roundMachine [hLE : ListEncoding encA encL] [hBA : PairEncoding encB encA encBA]
    [hSE : PairEncoding encL encB encS] [hOE : OptionEncoding encS encO]
    {ts ss : β × α → ℕ} {ks : ℕ} {Qs : Type} [Finite Qs]
    {tms : MultiTapeTM ks Bool Qs}
    (hstep : ∀ p : β × α, tms.ComputesTidilyInTimeAndSpace (encBA p)
      (encB (step p.1 p.2)) (ts p) (ss p)) :
    ∃ c, ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM k Bool Q), ∀ o,
      tm.ComputesTidilyInTimeAndSpace (encO o) (encO (foldStep step a₀ b₀ o))
        (c * ((encO o).length + roundCost step a₀ b₀ encS ts o + 1))
        (c * ((encO o).length + roundCost step a₀ b₀ encS ss o + 1)) := by
  have hlist := hSE.fst.comp (hOE.getD ([], b₀))
  have harg : ComputableInDegree (arg a₀ b₀) encO encBA 1 1 :=
    (hSE.snd.comp (hOE.getD ([], b₀))).pair ((hLE.headD a₀).comp hlist)
  obtain ⟨ca, ka, Qa, _, tma, ha⟩ := Internal.NormalForm.linear harg
  obtain ⟨A, kA, QA, _, tmA, hA⟩ := tidy_comp (c₂ := 1)
    (T₂ := fun o => ts (arg a₀ b₀ o)) (S₂ := fun o => ss (arg a₀ b₀ o))
    ha (fun o => (hstep _).mono (by omega) (by omega)) fun o => (ha o).length_output_le
  obtain ⟨ct, kt, Qt, _, tmt, ht⟩ := Internal.NormalForm.linear (hLE.tail.comp hlist)
  obtain ⟨cn, hn⟩ := hSE.pair_mono
    (⟨kt, Qt, inferInstance, tmt, fun o => (ht o).computesInTimeAndSpace⟩ :
      ComputableInTimeAndSpace _ encO encL _ _)
    (⟨kA, QA, inferInstance, tmA, fun o => (hA o).computesInTimeAndSpace⟩ :
      ComputableInTimeAndSpace _ encO encB _ _)
  have hnext : ComputableInO (next step a₀ b₀) encO encS
      (fun o => (encO o).length + ts (arg a₀ b₀ o))
      (fun o => (encO o).length + ss (arg a₀ b₀ o) + (encS (next step a₀ b₀ o)).length) := by
    refine ⟨cn * (ct + 2 * A + 2), hn.mono (fun o => ?_) (fun o => ?_)⟩
    all_goals
      dsimp only [next, Function.comp_apply]
      ring_nf
      omega
  obtain ⟨cN, kN, QN, _, tmN, hN⟩ := Internal.NormalForm.bigO hnext
  obtain ⟨co, ko, Qo, _, tmo, ho⟩ := Internal.NormalForm.linear hOE.some
  obtain ⟨C, kC, QC, _, tmC, hC⟩ := tidy_comp_linear (cL := 1)
    (L := fun o => (encS (next step a₀ b₀ o)).length) hN (fun o => ho _) fun _ => by omega
  obtain ⟨ce, ke, Qe, _, tme, he⟩ := Internal.NormalForm.linear (hLE.isEmpty.comp hlist)
  obtain ⟨cz, kz, Qz, _, tmz, hz⟩ := Internal.NormalForm.linear
    (ComputableInDegree.const (encIn := encO) (encMid := encO) (none : Option (List α × β)))
  obtain ⟨ci, k, Q, hfinite, tm, htm⟩ := Internal.conditional
    (encOut := encO) (f := fun _ => (none : Option (List α × β)))
    (g := fun o => some (next step a₀ b₀ o))
    (tf := fun o => cz * ((encO o).length + 1)) (sf := fun o => cz * ((encO o).length + 1))
    (tg := fun o => C * ((encO o).length + ts (arg a₀ b₀ o) +
      (encS (next step a₀ b₀ o)).length + 1))
    (sg := fun o => C * ((encO o).length + ss (arg a₀ b₀ o) + (encS (next step a₀ b₀ o)).length +
      (encS (next step a₀ b₀ o)).length + 1))
    he
    (fun o : {o : Option (List α × β) // (o.getD ([], b₀)).1.isEmpty = true} => hz o)
    (fun o : {o : Option (List α × β) // (o.getD ([], b₀)).1.isEmpty = false} => hC o)
  refine ⟨ce + cz + 2 * C + ci + 1, k, Q, hfinite, tm, fun o => (htm o).mono ?_ ?_⟩
  all_goals
    dsimp only [foldStep, roundCost, Function.comp_apply]
    split_ifs <;> ring_nf <;> omega

/-- Compile a fold from supplied machines, with the original independent prefix bounds. -/
public theorem foldl {γ α β : Type u} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encL : List α ↪ List Bool}
    {encBA : β × α ↪ List Bool} {encS : List α × β ↪ List Bool}
    {encO : Option (List α × β) ↪ List Bool}
    [hLE : ListEncoding encA encL] [hBA : PairEncoding encB encA encBA]
    [hSE : PairEncoding encL encB encS] [hOE : OptionEncoding encS encO]
    {list : γ → List α} {init : γ → β} {step : β → α → β}
    {t s : γ → ℕ} {tStep sStep : β × α → ℕ} {tMax sMax lMax : γ → ℕ}
    {kl ki ks : ℕ} {Ql Qi Qs : Type} [Finite Ql] [Finite Qi] [Finite Qs]
    {tml : MultiTapeTM kl Bool Ql} {tmi : MultiTapeTM ki Bool Qi}
    {tms : MultiTapeTM ks Bool Qs}
    (hlist : ∀ x, tml.ComputesTidilyInTimeAndSpace (encIn x) (encL (list x)) (t x) (s x))
    (hinit : ∀ x, tmi.ComputesTidilyInTimeAndSpace (encIn x) (encB (init x)) (t x) (s x))
    (hstep : ∀ p : β × α, tms.ComputesTidilyInTimeAndSpace (encBA p)
      (encB (step p.1 p.2)) (tStep p) (sStep p))
    (htMax : ∀ x i (hi : i < (list x).length),
      tStep (((list x).take i).foldl step (init x), (list x)[i]) ≤ tMax x)
    (hsMax : ∀ x i (hi : i < (list x).length),
      sStep (((list x).take i).foldl step (init x), (list x)[i]) ≤ sMax x)
    (hlMax : ∀ x, ∀ i ≤ (list x).length,
      (encS ((list x).drop i, ((list x).take i).foldl step (init x))).length ≤ lMax x) :
    ∃ c, ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM k Bool Q), ∀ x,
      tm.ComputesTidilyInTimeAndSpace (encIn x) (encB ((list x).foldl step (init x)))
        (c * (t x + ((list x).length + 1) * (tMax x + lMax x + 1)))
        (c * (s x + sMax x + lMax x + 1)) := by
  rcases isEmpty_or_nonempty γ with hγ | ⟨⟨x₀⟩⟩
  · exact ⟨0, 0, _, inferInstance, tidyCopy Bool, isEmptyElim⟩
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · refine ⟨1, ki, Qi, inferInstance, tmi, fun x => ?_⟩
    simpa only [Subsingleton.elim (list x) [], List.foldl_nil, one_mul] using
      (hinit x).mono (by omega) (by omega)
  have : OptionEncoding encS (silentEmb encO) := optionEncoding_silentEmb
  obtain ⟨cF, kF, QF, _, tmF, hF⟩ := roundMachine (encA := encA) (encL := encL) (encS := encS)
    (encO := silentEmb encO) step a₀ (init x₀) hstep
  set g := foldStep step a₀ (init x₀)
  obtain ⟨cp, hp⟩ := hSE.pair
    (⟨kl, Ql, inferInstance, tml, fun x => (hlist x).computesInTimeAndSpace⟩ :
      ComputableInTimeAndSpace list encIn encL t s)
    (⟨ki, Qi, inferInstance, tmi, fun x => (hinit x).computesInTimeAndSpace⟩ :
      ComputableInTimeAndSpace init encIn encB t s)
  have hl0 (x) : (encS (list x, init x)).length ≤ lMax x := by
    simpa using hlMax x 0 (Nat.zero_le _)
  obtain ⟨cP, kP, QP, _, tmP, hP⟩ := Internal.NormalForm.bigO
    (⟨cp, hp.mono (fun _ => le_rfl) fun x =>
      Nat.mul_le_mul_left cp (Nat.add_le_add_right (Nat.add_le_add_left (hl0 x) _) 1)⟩ :
      ComputableInO (fun x => (list x, init x)) encIn encS t (fun x => s x + lMax x))
  obtain ⟨cs, kS, QS, _, tmS, hS⟩ := Internal.NormalForm.linear
    ((encodeSilent (enc₁ := encS) (encO := encO)).comp hOE.some)
  obtain ⟨cStart, kStart, QStart, _, tmStart, hstart⟩ := tidy_comp_linear (cL := 1) (L := lMax)
    hP (fun x => hS _) fun x => (Nat.one_mul _).symm ▸ (hl0 x).trans (Nat.le_succ _)
  have hstate (x : γ) {i : ℕ} (hi : i ≤ (list x).length) : g^[i] (some (list x, init x)) =
      some ((list x).drop i, ((list x).take i).foldl step (init x)) :=
    iterate_foldStep step a₀ (init x₀) _ _ hi
  have hlen (x : γ) {i : ℕ} (hi : i ≤ (list x).length) :
      (silentEmb encO (g^[i] (some (list x, init x)))).length ≤ cs * (lMax x + 1) :=
    hstate x hi ▸ ((hS _).length_output_le).trans
      (Nat.mul_le_mul_left cs (Nat.add_le_add_right (hlMax x i hi) 1))
  have hstep_le (x : γ) {u : β × α → ℕ} {U : ℕ}
      (hu : ∀ i (hi : i < (list x).length),
        u (((list x).take i).foldl step (init x), (list x)[i]) ≤ U)
      {i : ℕ} (hi : i ≤ (list x).length) :
      roundCost step a₀ (init x₀) encS u (g^[i] (some (list x, init x))) ≤ U + lMax x := by
    rw [roundCost, hstate x hi, Option.getD_some]
    split_ifs with h
    · exact Nat.zero_le _
    · have hi' : i < (list x).length := lt_of_le_of_ne hi fun he => by simp [he] at h
      have hhl := hlMax x (i + 1) hi'
      rw [List.take_succ_eq_append_getElem hi', List.foldl_append, List.foldl_cons,
        List.foldl_nil] at hhl
      simpa only [next, arg, Option.getD_some, List.drop_eq_getElem_cons hi', List.tail_cons,
        List.headD_cons] using Nat.add_le_add (hu i hi') hhl
  let ci := 2 * (kF + 3) * (6 * kF + 54) + (4 * kF + 42)
  let M := (ci * (cF + 1) + cF + 1) * (cs + 2)
  have hrun (x) : (tmF.iterateWhile true).ComputesTidilyInTimeAndSpace
      (silentEmb encO (some (list x, init x)))
      (silentEmb encO (some ([], (list x).foldl step (init x))))
      (M * (((list x).length + 1) * (tMax x + lMax x + 1) + 1))
      (M * (sMax x + lMax x + 1)) := by
    let Lx := cs * (lMax x + 1)
    have hloop := computesTidily_iterateWhile
      (w := fun n => silentEmb encO (g^[n] (some (list x, init x))))
      (r := (list x).length) (t := cF * (Lx + (tMax x + lMax x) + 1))
      (s := cF * (Lx + (sMax x + lMax x) + 1)) (l := Lx)
      (fun n hn => by
        simpa only [Function.iterate_succ_apply'] using (hF (g^[n] (some (list x, init x)))).mono
          (Nat.mul_le_mul_left cF (Nat.add_le_add_right
            (Nat.add_le_add (hlen x hn) (hstep_le x (htMax x) hn)) 1))
          (Nat.mul_le_mul_left cF (Nat.add_le_add_right
            (Nat.add_le_add (hlen x hn) (hstep_le x (hsMax x) hn)) 1)))
      (fun n hn => hlen x hn) (fun n hn => by simp [hstate x hn])
      (by simp [Function.iterate_succ_apply', hstate x le_rfl, g, foldStep]) true
    simp only [Function.iterate_zero_apply, hstate x le_rfl, List.drop_length,
      List.take_length] at hloop
    refine hloop.mono ?_ ?_
    · have hinner : cF * (Lx + (tMax x + lMax x) + 1) + 10 * Lx + 24 + (8 * Lx + 17) ≤
          M * (tMax x + lMax x + 1) := by
        dsimp only [M, ci, Lx]
        ring_nf
        omega
      calc _ ≤ ((list x).length + 1) * (cF * (Lx + (tMax x + lMax x) + 1) + 10 * Lx + 24) +
            ((list x).length + 1) * (8 * Lx + 17) := by
            rw [Nat.add_assoc]
            exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
        _ = ((list x).length + 1) * _ := (Nat.mul_add ..).symm
        _ ≤ ((list x).length + 1) * (M * (tMax x + lMax x + 1)) := Nat.mul_le_mul_left _ hinner
        _ ≤ _ := mul_left_comm ((list x).length + 1) M _ ▸ Nat.mul_le_mul_left M (Nat.le_succ _)
    · dsimp only [M, ci, Lx]
      ring_nf
      omega
  obtain ⟨cMid, kMid, QMid, _, tmMid, hMid⟩ := tidy_comp hstart hrun fun x => hlen x (Nat.zero_le _)
  obtain ⟨cf, kf, Qf, _, tmf, hf⟩ := Internal.NormalForm.linear
    ((hSE.snd.comp (hOE.getD ([], init x₀))).comp (decodeSilent encO))
  obtain ⟨cOut, kOut, QOut, _, tmOut, hOut⟩ := tidy_comp_linear hMid
    (fun x => hf (some ([], (list x).foldl step (init x))))
    fun x => by simpa [hstate x le_rfl] using hlen x le_rfl
  refine ⟨6 * cOut, kOut, QOut, inferInstance, tmOut, fun x => (hOut x).mono ?_ ?_⟩
  · have hm : lMax x + 1 ≤ ((list x).length + 1) * (tMax x + lMax x + 1) := by nlinarith
    have h4 := Nat.mul_le_mul_left (4 * cOut) hm
    ring_nf at h4 ⊢
    omega
  · ring_nf
    omega
end Turing.MultiTapeTM.Internal.FoldCompiler
