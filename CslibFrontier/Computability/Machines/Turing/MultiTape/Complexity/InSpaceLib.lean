/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Tactic.EncLen

/-!
# Basic functions within linear work space

Arithmetic on binary naturals and operations on lists, computable within work space linear in the
lengths of their encoded arguments, for `Turing.MultiTapeTM.ComputableInSpaceWithOutput`.
Combinators keep a
computation within a fixed space budget.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.natDivMod`: the quotient and the remainder.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.natMul`: multiplication.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.getD`: the element of a list at an index.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.set`: replacing the element at an index.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_natAdd`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_cons` and their siblings: arithmetic and
  list
  operations on values computed within a fixed budget stay within it.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_optionSome`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_optionGetD`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_optionIsSome`: building and reading
  options.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_dispatch`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.dispatch`: a case distinction on the element of a
  fixed list at a computed index.
-/

@[expose] public section

namespace Turing.MultiTapeTM

namespace ComputableInSpaceWithOutput

variable {α β γ δ : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
  {encC : γ ↪ List Bool} {Bs : α → ℕ}

/-! ### Computing within a space budget -/

/-- A multiple of the length of the argument, plus a constant, is linear in it. -/
theorem linear_mul (k : ℕ) : (fun b => k * ((encB b).length + 1)) ≼ fun b => (encB b).length :=
  ⟨k, fun _ => le_rfl⟩

theorem linear_succ : (fun b => (encB b).length + 1) ≼ fun b => (encB b).length :=
  ⟨1, fun _ => by dsimp only; omega⟩

/-- **Composition with a function computed in space linear in its argument**: no side condition,
as the argument is computed within the budget. -/
theorem budget_comp_lin {f : α → β} {g : β → γ} {Sg : β → ℕ}
    (hg : ComputableInSpaceWithOutput g encB encC Sg) (hSg : Sg ≼ fun b => (encB b).length)
    (hf : ComputableInSpaceWithOutput f encIn encB Bs) :
    ComputableInSpaceWithOutput (fun x => g (f x)) encIn encC Bs :=
  budget_comp_linear (hg.weaken hSg) hf

/-- A binary operation computed in space linear in its paired arguments, applied to two values
computed within the budget, stays within the budget. -/
private theorem budget_binop {f : α → β} {g : α → γ} {op : β × γ → δ} {encD : δ ↪ List Bool}
    {Sop : β × γ → ℕ} (hop : ComputableInSpaceWithOutput op (encProd encB encC) encD Sop)
    (hSop : Sop ≼ fun p => (encProd encB encC p).length)
    (hf : ComputableInSpaceWithOutput f encIn encB Bs)
    (hg : ComputableInSpaceWithOutput g encIn encC Bs) :
    ComputableInSpaceWithOutput (fun x => op (f x, g x)) encIn encD Bs :=
  budget_comp_lin hop hSop (budget_prod hf hg)

theorem budget_finite {f : α → β} [Finite β] (g : β → γ)
    (hf : ComputableInSpaceWithOutput f encIn encB Bs) :
    ComputableInSpaceWithOutput (fun x => g (f x)) encIn encC Bs :=
  budget_comp_linear (of_finite g) hf

/-- **Iterating a step computed in linear space**, a computed number of times, within a budget
that covers the states. -/
theorem budget_iterate [Inhabited β] {n : α → ℕ} {init : α → β} {step : β → β} {B : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hinit : ComputableInSpaceWithOutput init encIn encB Bs)
    (hstep : ComputableInSpaceWithOutput step encB encB fun b => (encB b).length)
    (hstate : ∀ x, ∀ k ≤ n x, (encB (step^[k] (init x))).length ≤ B x) (hB : B ≼ Bs) :
    ComputableInSpaceWithOutput (fun x => step^[n x] (init x)) encIn encB Bs :=
  (iterate hn hinit hstep hstate hstate).weaken
    ((((BigOLe.refl _).add (.refl _)).add hB).add hB |>.add hn.length_le)

/-! ### Direct linear list and framing helpers -/

/-- Prepending an element to an encoded list in linear space. -/
theorem cons {ε : Type} (enc : ε ↪ List Bool) :
    ComputableInSpaceWithOutput (fun p : ε × List ε => p.1 :: p.2) (encProd enc (encList enc))
      (encList enc) fun p => (encProd enc (encList enc) p).length :=
  of_inO (ComputableInOWithOutput.of_eq fun _ => rfl)

/-- Appending an element at the end of an encoded list in linear space. -/
theorem snoc {ε : Type} (enc : ε ↪ List Bool) :
    ComputableInSpaceWithOutput (fun p : List ε × ε => p.1 ++ [p.2]) (encProd (encList enc) enc)
      (encList enc) fun p => (encProd (encList enc) enc p).length :=
  of_inO (((ComputableInOWithOutput.fst (encList enc) enc).append
    ((ComputableInOWithOutput.of_linear (.of_delimit fun _ => rfl)).comp_linear
      (ComputableInOWithOutput.snd (encList enc) enc))
    (enc₂ := encDelimited enc) fun _ => by simp).mono
    (T' := fun p => (encProd (encList enc) enc p).length) 2
    (fun _ => by omega) (fun _ => by omega))

/-- Framing an encoded value in linear space. -/
theorem delimit {ε : Type} (enc : ε ↪ List Bool) :
    ComputableInSpaceWithOutput (fun a => Cslib.Encoding.delimit (enc a)) enc encBits
      fun a => (enc a).length :=
  of_inO (.of_linear (.of_delimit fun _ => rfl))

/-! ### Arithmetic -/

theorem natSucc : ComputableInSpaceWithOutput (· + 1) encNat encNat fun n =>
    (encNat n).length + 1 :=
  of_inO ComputableInOWithOutput.natSucc

theorem natPred : ComputableInSpaceWithOutput (· - 1) encNat encNat fun n =>
    (encNat n).length + 1 :=
  of_inO ComputableInOWithOutput.natPred

theorem natIsZero :
    ComputableInSpaceWithOutput (fun n => decide (n = 0)) encNat encBool fun n =>
      (encNat n).length :=
  of_inO ComputableInOWithOutput.natIsZero

theorem natEq :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encProd encNat encNat) encBool
      fun p => (encProd encNat encNat p).length :=
  of_inO (.of_linear ComputableInDegree.natEq)

theorem natLt :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encProd encNat encNat) encBool
      fun p => (encProd encNat encNat p).length + 1 :=
  of_inO ComputableInOWithOutput.natLt

/-- **Truncated subtraction.** -/
theorem natSub :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => p.1 - p.2) (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length :=
  of_inO (.of_linear ComputableInDegree.natSub)

theorem natAdd :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => p.1 + p.2) (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length + 1 :=
  of_inO ComputableInOWithOutput.natAdd

/-- A step of division: subtract the divisor from the remainder and count, while it fits. -/
def divStep : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (d, q, r) => if 0 < d ∧ d ≤ r then (d, q + 1, r - d) else (d, q, r)

theorem iterate_divStep (d r : ℕ) :
    ∀ k, divStep^[k] (d, 0, r) = (d, min k (r / d), r - d * min k (r / d)) := by
  intro k
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · induction k with
    | zero => simp
    | succ k ih => simp [Function.iterate_succ_apply', ih, divStep]
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, divStep]
      by_cases hk : k < r / d
      · have h₁ : (k + 1) * d ≤ r := (Nat.le_div_iff_mul_le hd).mp hk
        have h₂ : d ≤ r - d * k := by rw [Nat.add_mul, one_mul] at h₁; rw [Nat.mul_comm]; omega
        rw [Nat.min_eq_left hk.le, Nat.min_eq_left (show k + 1 ≤ r / d by omega)]
        simp only [hd, h₂, and_self, ↓reduceIte, Prod.mk.injEq, true_and]
        rw [Nat.mul_succ]
        omega
      · have h₁ : r - d * (r / d) < d := by
          rw [← Nat.mod_eq_sub_mul_div]; exact Nat.mod_lt _ hd
        rw [Nat.min_eq_right (show r / d ≤ k by omega),
          Nat.min_eq_right (show r / d ≤ k + 1 by omega)]
        simp only [hd, true_and, show ¬d ≤ r - d * (r / d) by omega, ↓reduceIte]

theorem iterate_divStep_self (d r : ℕ) : divStep^[r] (d, 0, r) = (d, r / d, r % d) := by
  rw [iterate_divStep]
  have : r / d ≤ r := Nat.div_le_self r d
  rw [Nat.min_eq_right this, Nat.mod_eq_sub_mul_div]

theorem divStep_inSpace :
    ComputableInSpaceWithOutput divStep encNat3 encNat3 fun s => (encNat3 s).length + 1 := by
  have hl : (fun s => (encNat3 s).length) ≼ fun s => (encNat3 s).length + 1 := .of_le fun _ => by
    omega
  have h₁ : ComputableInSpaceWithOutput (fun s : ℕ × ℕ × ℕ => s.1) encNat3 encNat
      fun s => (encNat3 s).length + 1 := (fst _ _).weaken hl
  have h₂₂ : ComputableInSpaceWithOutput (fun s : ℕ × ℕ × ℕ => s.2) encNat3 (encProd encNat encNat)
      fun s => (encNat3 s).length + 1 := (snd _ _).weaken hl
  have h₂ := fst' h₂₂
  have h₃ := snd' h₂₂
  have hz := budget_comp_lin natIsZero (.refl _) h₁
  have hlt := budget_binop natLt linear_succ h₃ h₁
  have hc := budget_finite (encC := encBool) (fun q : Bool × Bool => !q.1 && !q.2)
    (budget_prod hz hlt)
  have hsucc := budget_comp_lin natSucc linear_succ h₂
  have hsub := budget_binop natSub (.refl _) h₃ h₁
  have hnew := budget_prod h₁ (budget_prod hsucc hsub)
  have hall := budget_ite hc hnew ((ComputableInSpaceWithOutput.of_inO
    (ComputableInOWithOutput.of_eq (f := id) fun _ => rfl)).weaken hl)
  refine hall.of_enc_eq fun ⟨d, q, r⟩ => ?_
  apply congrArg encNat3
  simp only [divStep]
  by_cases h : 0 < d ∧ d ≤ r
  · simp [h, h.1.ne', show ¬r < d by omega]
  · rcases Nat.eq_zero_or_pos d with rfl | h0
    · simp
    · simp [h, h0.ne', show r < d by omega]

/-- **The quotient and the remainder**, `(r / d, r % d)` from `(r, d)`. -/
theorem natDivMod :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2)) (encProd encNat encNat)
      (encProd encNat encNat) fun p => 16 * ((encProd encNat encNat p).length + 1) := by
  have hinit : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (p.2, 0, p.1)) (encProd encNat encNat)
      encNat3 fun p => 2 * ((encProd encNat encNat p).length + 1) :=
    (budget_prod (snd _ _) (budget_prod (budget_const 0) (fst _ _))).weaken
      (.of_le fun p => by omega)
  have hlen (p : ℕ × ℕ) (k : ℕ) : (encNat3 (divStep^[k] (p.2, 0, p.1))).length ≤
      3 * ((encProd encNat encNat p).length + 1) := by
    rw [iterate_divStep]
    have h₁ := Turing.MultiTapeTM.length_encNat_mono (show min k (p.1 / p.2) ≤ p.1 from
      (Nat.min_le_right _ _).trans (Nat.div_le_self _ _))
    have h₂ := Turing.MultiTapeTM.length_encNat_mono
      (show p.1 - p.2 * min k (p.1 / p.2) ≤ p.1 from Nat.sub_le _ _)
    enc_len at h₁ h₂ ⊢
  have h := iterate (n := fun p : ℕ × ℕ => p.1) (fst _ _) hinit divStep_inSpace
    (Q := fun p => 3 * ((encProd encNat encNat p).length + 1) + 1)
    (B := fun p => 3 * ((encProd encNat encNat p).length + 1))
    (fun p k _ => by have := hlen p k; omega) (fun p k _ => hlen p k)
  refine (snd' h).mono_le (fun p => ?_) |>.of_enc_eq fun p => ?_
  · enc_len
  · rw [iterate_divStep_self]

/-- The quotient. -/
theorem natDiv :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => p.1 / p.2) (encProd encNat encNat) encNat
      fun p => 16 * ((encProd encNat encNat p).length + 1) :=
  fst' natDivMod

/-- The remainder. -/
theorem natMod :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => p.1 % p.2) (encProd encNat encNat) encNat
      fun p => 16 * ((encProd encNat encNat p).length + 1) :=
  snd' natDivMod

/-- **Multiplication in binary.** -/
theorem natMul :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => p.1 * p.2) (encProd encNat encNat) encNat
      fun p => 32 * ((encProd encNat encNat p).length + 1) :=
  (of_inO ComputableInOWithOutput.natMul).weaken (.of_le fun _ => by omega)

/-! ### Lists of naturals -/

/-- **The element at an index**, `l.getD i 0` from `(l, i)`. -/
theorem getD :
    ComputableInSpaceWithOutput (fun p : List ℕ × ℕ => p.1.getD p.2 0)
      (encProd (encList encNat) encNat) encNat
      fun p => 8 * ((encProd (encList encNat) encNat p).length + 1) := by
  have htail : ComputableInSpaceWithOutput List.tail (encList encNat) (encList encNat)
      fun l => (encList encNat l).length :=
    of_inO (.of_linear (ListEncoding.tail encNat))
  have hlen (p : List ℕ × ℕ) (k : ℕ) :
      (encList encNat (List.tail^[k] p.1)).length ≤ (encList encNat p.1).length := by
    rw [List.tail_iterate, ← p.1.take_append_drop k, encList_append, List.length_append]; simp
  have h := iterate (n := fun p : List ℕ × ℕ => p.2) (snd _ _) (fst _ _) htail
    (Q := fun p => (encList encNat p.1).length) (B := fun p => (encList encNat p.1).length)
    (fun p k _ => hlen p k) (fun p k _ => hlen p k)
  have hhead : ComputableInSpaceWithOutput (fun l : List ℕ => l.headD 0) (encList encNat) encNat
      fun l => (encList encNat l).length :=
    of_inO (.of_linear (ListEncoding.headD 0))
  refine (budget_comp_linear hhead h).mono_le (fun p => ?_) |>.of_enc_eq fun p => ?_
  · enc_len
  · rw [List.tail_iterate]
    simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

/-- A step of rebuilding a list with the element at `i` replaced by `v`. -/
def setStep : (ℕ × ℕ) × ℕ × List ℕ → ℕ → (ℕ × ℕ) × ℕ × List ℕ
  | ((i, v), j, acc), a => ((i, v), j + 1, acc ++ [if j = i then v else a])

theorem foldl_setStep (i v : ℕ) (l : List ℕ) (j : ℕ) (acc : List ℕ) :
    l.foldl setStep ((i, v), j, acc) =
      ((i, v), j + l.length, acc ++ l.mapIdx fun k a => if j + k = i then v else a) := by
  induction l generalizing j acc with
  | nil => simp
  | cons a l ih =>
    have hf : (fun k b => if j + 1 + k = i then v else b) =
        (fun k b => if j + (k + 1) = i then v else b) := by
      funext k b; rw [show j + 1 + k = j + (k + 1) by omega]
    rw [List.foldl_cons, setStep, ih, List.mapIdx_cons, hf]
    enc_len [List.append_assoc, List.singleton_append, add_zero, Prod.mk.injEq, true_and, and_true]

theorem set_eq_mapIdx (l : List ℕ) (i v : ℕ) :
    l.set i v = l.mapIdx fun k a => if k = i then v else a := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  rw [List.getElem_set, List.getElem_mapIdx]
  split_ifs with h₃ h₄ h₄ <;> first | rfl | omega

/-- The encoding of the states of `setStep`. -/
abbrev encSetState : (ℕ × ℕ) × ℕ × List ℕ ↪ List Bool :=
  encProd (encProd encNat encNat) (encProd encNat (encList encNat))

theorem setStep_inSpace :
    ComputableInSpaceWithOutput (fun q : ((ℕ × ℕ) × ℕ × List ℕ) × ℕ => setStep q.1 q.2)
      (encProd encSetState encNat) encSetState
      fun q => 4 * ((encProd encSetState encNat q).length + 1) := by
  have hl : (fun q => (encProd encSetState encNat q).length) ≼
      fun q => 4 * ((encProd encSetState encNat q).length + 1) := .of_le fun _ => by omega
  have hs := (fst encSetState encNat).weaken hl
  have ha := (snd encSetState encNat).weaken hl
  have hiv := fst' hs
  have hi := fst' hiv
  have hv := snd' hiv
  have hj := fst' (snd' hs)
  have hacc := snd' (snd' hs)
  have he := budget_binop natEq (.refl _) hj hi
  have hel := budget_ite he hv ha
  have happ := budget_binop (snoc encNat) (.refl _) hacc hel
  have hsucc := budget_comp_lin natSucc linear_succ hj
  refine (budget_prod hiv (budget_prod hsucc happ)).of_enc_eq fun ⟨⟨⟨i, v⟩, j, acc⟩, a⟩ => ?_
  apply congrArg encSetState
  simp only [setStep]
  by_cases h : j = i <;> simp [h]

/-- **Replacing the element at an index**, `l.set i v` from `(l, i, v)`. -/
theorem set :
    ComputableInSpaceWithOutput (fun p : List ℕ × ℕ × ℕ => p.1.set p.2.1 p.2.2)
      (encProd (encList encNat) (encProd encNat encNat)) (encList encNat)
      fun p => 128 * ((encProd (encList encNat) (encProd encNat encNat) p).length + 1) := by
  have hinit : ComputableInSpaceWithOutput (fun p : List ℕ × ℕ × ℕ => ((p.2.1, p.2.2), 0, []))
      (encProd (encList encNat) (encProd encNat encNat)) encSetState
      fun p => 4 * ((encProd (encList encNat) (encProd encNat encNat) p).length + 1) := by
    have hl : (fun p => (encProd (encList encNat) (encProd encNat encNat) p).length) ≼
        fun p => 4 * ((encProd (encList encNat) (encProd encNat encNat) p).length + 1) :=
      .of_le fun _ => by omega
    have h₂ := (snd (encList encNat) (encProd encNat encNat)).weaken hl
    exact budget_prod (budget_prod (fst' h₂) (snd' h₂))
      (budget_prod (budget_const 0) (budget_const []))
  have hstate (p : List ℕ × ℕ × ℕ) (k : ℕ) (hk : k ≤ p.1.length) :
      (encSetState ((p.1.take k).foldl setStep ((p.2.1, p.2.2), 0, []))).length ≤
        6 * ((encProd (encList encNat) (encProd encNat encNat) p).length + 1) := by
    rw [foldl_setStep]
    simp only [zero_add, List.nil_append, List.length_take, Nat.min_eq_left hk]
    have hset : (p.1.take k).mapIdx (fun k a => if k = p.2.1 then p.2.2 else a) =
        (p.1.take k).set p.2.1 p.2.2 := (set_eq_mapIdx _ _ _).symm
    have h₁ := length_encList_set_le encNat (p.1.take k) p.2.1 p.2.2
    have h₂ := length_encList_take_le encNat p.1 k
    have h₃ : (encNat k).length ≤ (encList encNat p.1).length :=
      (length_encNat_le_self k).trans (hk.trans (length_le_length_encList _ _))
    enc_len [hset] at h₁ ⊢
  have hmem (p : List ℕ × ℕ × ℕ) (i : ℕ) (hi : i < p.1.length) :
      (encNat p.1[i]).length ≤ (encList encNat p.1).length :=
    length_le_encList_of_mem encNat (List.getElem_mem hi)
  have h := foldl (list := fun p : List ℕ × ℕ × ℕ => p.1) (step := setStep)
    (fst (encList encNat) (encProd encNat encNat)) hinit setStep_inSpace
    (Q := fun p => 4 * (12 * ((encProd (encList encNat) (encProd encNat encNat) p).length + 1) +
      (encList encNat p.1).length + 4))
    (B := fun p => 6 * ((encProd (encList encNat) (encProd encNat encNat) p).length + 1))
    (fun p i hi => by
      have h₁ := hstate p i hi.le
      have h₂ := hmem p i hi
      rw [length_encProd]
      dsimp only
      omega)
    (fun p i hi => hstate p i hi)
  refine (snd' (snd' h)).mono_le (fun p => ?_) |>.of_enc_eq fun p => ?_
  · enc_len
  · rw [foldl_setStep, set_eq_mapIdx]
    simp

/-! ### Building and measuring lists -/

section Generic

variable {ε : Type} {enc : ε ↪ List Bool}

theorem iterate_cons (a : ε) (l : List ε) (k : ℕ) :
    (fun q : ε × List ε => (q.1, q.1 :: q.2))^[k] (a, l) = (a, List.replicate k a ++ l) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]; rfl

/-- **A list of copies**, `List.replicate p.1 p.2` from `p : ℕ × ε`; its work space bound
multiplies `p.1 + 1` by `(encProd encNat enc p).length + 1` (carrying the encoded-input factor
`(encProd encNat enc p).length`, rather than just the length of the output list). -/
theorem replicate [Inhabited ε] :
    ComputableInSpaceWithOutput (fun p : ℕ × ε => List.replicate p.1 p.2) (encProd encNat enc)
      (encList enc) fun p => 64 * ((p.1 + 1) * ((encProd encNat enc p).length + 1)) := by
  have hcons : ComputableInSpaceWithOutput (fun q : ε × List ε => (q.1, q.1 :: q.2))
      (encProd enc (encList enc)) (encProd enc (encList enc))
      fun q => 2 * ((encProd enc (encList enc) q).length + 1) := by
    have hl : (fun q => (encProd enc (encList enc) q).length) ≼
        fun q => 2 * ((encProd enc (encList enc) q).length + 1) := .of_le fun _ => by omega
    exact budget_prod ((fst _ _).weaken hl) ((cons enc).weaken hl)
  have hinit : ComputableInSpaceWithOutput (fun p : ℕ × ε => (p.2, ([] : List ε)))
      (encProd encNat enc) (encProd enc (encList enc))
      fun p => 2 * ((encProd encNat enc p).length + 1) :=
    (budget_prod (snd _ _) (budget_const [])).weaken (.of_le fun p => by omega)
  have hlen (p : ℕ × ε) (k : ℕ) (hk : k ≤ p.1) :
      (encProd enc (encList enc) ((fun q : ε × List ε => (q.1, q.1 :: q.2))^[k] (p.2, []))).length
        ≤ 3 * ((p.1 + 1) * ((encProd encNat enc p).length + 1)) := by
    rw [iterate_cons, List.append_nil, length_encProd, length_encList]
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul, length_encProd]
    have hmul := Nat.mul_le_mul_right (2 * (enc p.2).length + 1) hk
    nlinarith only [hmul]
  have h := iterate (n := fun p : ℕ × ε => p.1) (fst _ _) hinit hcons
    (Q := fun p => 2 * (3 * ((p.1 + 1) * ((encProd encNat enc p).length + 1)) + 1))
    (B := fun p => 3 * ((p.1 + 1) * ((encProd encNat enc p).length + 1)))
    (fun p k hk => by have := hlen p k hk; omega) hlen
  refine (snd' h).mono_le (fun p => ?_) |>.of_enc_eq fun p => by
    rw [iterate_cons, List.append_nil]
  have h₁ : (encProd encNat enc p).length ≤ (p.1 + 1) * ((encProd encNat enc p).length + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h₂ : (encNat p.1).length ≤ (encProd encNat enc p).length := by
    enc_len
  have h₃ : 1 ≤ (p.1 + 1) * ((encProd encNat enc p).length + 1) := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  omega

/-- **The length of a list.** -/
theorem length :
    ComputableInSpaceWithOutput (fun l : List ε => l.length) (encList enc) encNat
      fun l => 8 * ((encList enc l).length + 1) := by
  have hl := length_le_length_encList enc
  have hbits := length_encNat_le_self
  have hstep : ComputableInSpaceWithOutput (fun q : ℕ × ε => q.1 + 1) (encProd encNat enc) encNat
      fun q => (encProd encNat enc q).length + 1 :=
    budget_comp_lin natSucc linear_succ ((fst _ _).weaken (.of_le fun _ => by omega))
  have h := foldl (encL := encList enc) (list := fun l : List ε => l) (init := fun _ => 0)
    (step := fun n (_ : ε) => n + 1)
    (of_inO (ComputableInOWithOutput.of_eq (f := id) fun _ => rfl)) (const 0) hstep
    (Q := fun l => 3 * (encList enc l).length + 3) (B := fun l => (encList enc l).length)
    (fun l i hi => by
      have h₁ := hbits i
      have h₂ := length_le_encList_of_mem enc (List.getElem_mem hi)
      rw [length_encProd, List.foldl_const, List.length_take, Nat.min_eq_left hi.le,
        ComputableInOWithOutput.iterate_succ_eq, zero_add]
      have := hl l
      dsimp only
      omega)
    (fun l i hi => by
      rw [List.foldl_const, List.length_take, Nat.min_eq_left hi,
        ComputableInOWithOutput.iterate_succ_eq, zero_add]
      exact (hbits _).trans (hi.trans (hl l)))
  refine h.mono_le (fun l => by omega) |>.of_enc_eq fun l => by
    rw [List.foldl_const, ComputableInOWithOutput.iterate_succ_eq, zero_add]

/-- **Mapping with a parameter**, within the space of the parameter, of the list, of the mapped list
and of the largest application. -/
theorem mapWith {π κ : Type} {encP : π ↪ List Bool} {encK : κ ↪ List Bool} {f : π × ε → κ}
    {Sf : π × ε → ℕ} {par : α → π} {list : α → List ε} {Sp Sl : α → ℕ}
    (hf : ComputableInSpaceWithOutput f (encProd encP enc) encK Sf)
    (hpar : ComputableInSpaceWithOutput par encIn encP Sp)
    (hlist : ComputableInSpaceWithOutput list encIn (encList enc) Sl) :
    ComputableInSpaceWithOutput (fun x => (list x).map fun a => f (par x, a)) encIn (encList encK)
      fun x => (encIn x).length + Sp x + Sl x + (encP (par x)).length +
        (encList enc (list x)).length +
        (encList encK ((list x).map fun a => f (par x, a))).length +
        listMax (fun a => Sf (par x, a)) (list x) := by
  obtain ⟨_, hf⟩ := hf.exists_inO
  obtain ⟨_, hpar⟩ := hpar.exists_inO
  obtain ⟨_, hlist⟩ := hlist.exists_inO
  exact of_inO (ComputableInOWithOutput.mapWith hf hpar hlist)

end Generic

/-! ### Operations within a fixed budget -/

section BudgetOps

variable {ε : Type} {enc : ε ↪ List Bool}

/-- Adding an element in front of a list, within the budget. -/
theorem budget_cons {a : α → ε} {l : α → List ε} (ha : ComputableInSpaceWithOutput a encIn enc Bs)
    (hl : ComputableInSpaceWithOutput l encIn (encList enc) Bs) :
    ComputableInSpaceWithOutput (fun x => a x :: l x) encIn (encList enc) Bs :=
  budget_binop (cons enc) (.refl _) ha hl

/-- Appending an element at the end of a list, within the budget. -/
theorem budget_snoc {l : α → List ε} {a : α → ε}
    (hl : ComputableInSpaceWithOutput l encIn (encList enc) Bs)
    (ha : ComputableInSpaceWithOutput a encIn enc Bs) :
    ComputableInSpaceWithOutput (fun x => l x ++ [a x]) encIn (encList enc) Bs :=
  budget_binop (snoc enc) (.refl _) hl ha

/-- The head of a list, within the budget. -/
theorem budget_headD (d : ε) {l : α → List ε}
    (hl : ComputableInSpaceWithOutput l encIn (encList enc) Bs) :
    ComputableInSpaceWithOutput (fun x => (l x).headD d) encIn enc Bs :=
  budget_comp_linear (of_inO (.of_linear (ListEncoding.headD (enc := encList enc) d))) hl

/-- The tail of a list, within the budget. -/
theorem budget_tail {l : α → List ε} (hl : ComputableInSpaceWithOutput l encIn (encList enc) Bs) :
    ComputableInSpaceWithOutput (fun x => (l x).tail) encIn (encList enc) Bs :=
  budget_comp_linear (of_inO (.of_linear (ListEncoding.tail (enc₁ := enc)))) hl

/-- Whether a list is empty, within the budget. -/
theorem budget_isEmpty {l : α → List ε}
    (hl : ComputableInSpaceWithOutput l encIn (encList enc) Bs) :
    ComputableInSpaceWithOutput (fun x => (l x).isEmpty) encIn encBool Bs :=
  budget_comp_linear (of_inO (.of_linear (ListEncoding.isEmpty (enc₁ := enc)))) hl

/-- The length of a list, within the budget. -/
theorem budget_length {l : α → List ε} (hl : ComputableInSpaceWithOutput l encIn (encList enc) Bs) :
    ComputableInSpaceWithOutput (fun x => (l x).length) encIn encNat Bs :=
  budget_comp_lin length (linear_mul 8) hl

/-- Read an indexed binary natural, with zero as the default, within the caller's budget. -/
theorem budget_getD {l : α → List ℕ} {i : α → ℕ}
    (hl : ComputableInSpaceWithOutput l encIn (encList encNat) Bs)
    (hi : ComputableInSpaceWithOutput i encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => (l x).getD (i x) 0) encIn encNat Bs :=
  budget_binop getD (linear_mul 8) hl hi

/-- Replace an indexed binary natural within the caller's budget. -/
theorem budget_set {l : α → List ℕ} {i v : α → ℕ}
    (hl : ComputableInSpaceWithOutput l encIn (encList encNat) Bs)
    (hi : ComputableInSpaceWithOutput i encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => (l x).set (i x) (v x)) encIn (encList encNat) Bs :=
  budget_comp_lin set (linear_mul 128) (budget_prod hl (budget_prod hi hv))

end BudgetOps

/-- The successor, within the budget. -/
theorem budget_natSucc {a : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => a x + 1) encIn encNat Bs :=
  budget_comp_lin natSucc linear_succ ha

/-- The predecessor, within the budget. -/
theorem budget_natPred {a : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => a x - 1) encIn encNat Bs :=
  budget_comp_lin natPred linear_succ ha

/-- The zero test, within the budget. -/
theorem budget_natIsZero {a : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => decide (a x = 0)) encIn encBool Bs :=
  budget_comp_lin natIsZero (.refl _) ha

/-- **Dispatching within a budget** on the element of a fixed list at a computed index: if
`F x` is computed within the budget for every `x ∈ d :: l`, and so is the index, then so is
`F (l.getD (i a) d) a`. A finite case distinction, as on the instruction at the current label of
a program. -/
theorem budget_dispatch {κ : Type*} (l : List κ) (d : κ) (F : κ → α → β)
    (hF : ∀ x ∈ d :: l, ComputableInSpaceWithOutput (F x) encIn encB Bs) {i : α → ℕ}
    (hi : ComputableInSpaceWithOutput i encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun a => F (l.getD (i a) d) a) encIn encB Bs := by
  induction l generalizing i with
  | nil => simpa using hF d List.mem_cons_self
  | cons x l ih =>
    refine (budget_ite (budget_natIsZero hi) (hF x (by simp))
      (ih (fun y hy => hF y (List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right
        (List.mem_cons_of_mem x)))) (budget_natPred hi))).of_enc_eq fun a => ?_
    rcases i a with _ | c <;> simp

/-- `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_dispatch` in linear space. -/
theorem dispatch {κ : Type*} (l : List κ) (d : κ) (F : κ → α → β)
    (hF : ∀ x ∈ d :: l, ComputableInSpaceWithOutput (F x) encIn encB fun a => (encIn a).length)
    {i : α → ℕ}
    (hi : ComputableInSpaceWithOutput i encIn encNat fun a => (encIn a).length) :
    ComputableInSpaceWithOutput (fun a => F (l.getD (i a) d) a) encIn encB
      fun a => (encIn a).length :=
  budget_dispatch l d F hF hi

/-- Equality of numbers, within the budget. -/
theorem budget_natEq {a b : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => decide (a x = b x)) encIn encBool Bs :=
  budget_binop natEq (.refl _) ha hb

/-- The sum, within the budget. -/
theorem budget_natAdd {a b : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => a x + b x) encIn encNat Bs :=
  budget_binop natAdd linear_succ ha hb

/-- The product, within the budget. -/
theorem budget_natMul {a b : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => a x * b x) encIn encNat Bs :=
  budget_binop natMul (linear_mul 32) ha hb

/-- The quotient, within the budget. -/
theorem budget_natDiv {a b : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => a x / b x) encIn encNat Bs :=
  budget_binop natDiv (linear_mul 16) ha hb

/-- Truncated subtraction, within the budget. -/
theorem budget_natSub {a b : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => a x - b x) encIn encNat Bs :=
  budget_binop natSub (.refl _) ha hb

/-- The remainder, within the budget. -/
theorem budget_natMod {a b : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => a x % b x) encIn encNat Bs :=
  budget_binop natMod (linear_mul 16) ha hb

/-- The strict comparison, within the budget. -/
theorem budget_natLt {a b : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => decide (a x < b x)) encIn encBool Bs :=
  budget_binop natLt linear_succ ha hb

/-- A fixed natural power, within the budget. -/
theorem budget_natPow {a : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (d : ℕ) :
    ComputableInSpaceWithOutput (fun x => a x ^ d) encIn encNat Bs := by
  induction d with
  | zero => simpa using budget_const (encB := encNat) 1
  | succ d ih => simpa [pow_succ] using budget_natMul ih ha

/-- The remainder modulo a positive constant, as an element of `Fin w`. -/
theorem budget_finMod {w : ℕ} (hw : 0 < w) {m : α → ℕ}
    (hm : ComputableInSpaceWithOutput m encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => (⟨m x % w, Nat.mod_lt _ hw⟩ : Fin w)) encIn
      (Fin.valEmbedding.trans encNat) Bs :=
  (budget_natMod hm (budget_const (encB := encNat) w)).of_enc_eq fun _ => rfl

/-- `some` of a value, within the budget. -/
theorem budget_optionSome {a : α → β} (ha : ComputableInSpaceWithOutput a encIn encB Bs) :
    ComputableInSpaceWithOutput (fun x => some (a x)) encIn (encSilentOption encB) Bs :=
  budget_comp_linear (of_inO (ComputableInDegree.optionSome (enc₁ := encB)).inO_one) ha

/-- The value of an option with a fixed default, within the budget. -/
theorem budget_optionGetD {o : α → Option β} (d : β)
    (ho : ComputableInSpaceWithOutput o encIn (encSilentOption encB) Bs) :
    ComputableInSpaceWithOutput (fun x => (o x).getD d) encIn encB Bs :=
  budget_comp_linear (of_inO (ComputableInDegree.getD (enc₁ := encB) d).inO_one) ho

/-- Whether an option holds a value, within the budget. -/
theorem budget_optionIsSome {o : α → Option β}
    (ho : ComputableInSpaceWithOutput o encIn (encSilentOption encB) Bs) :
    ComputableInSpaceWithOutput (fun x => (o x).isSome) encIn encBool Bs :=
  budget_comp_linear (of_inO (ComputableInDegree.isSome encB).inO_one) ho

end ComputableInSpaceWithOutput

end Turing.MultiTapeTM
