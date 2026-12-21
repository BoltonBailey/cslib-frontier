/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Construction
import CslibFrontier.Logics.Propositional.CSP.Planar.NonSelfDual
import CslibFrontier.Foundations.Data.Nat.LeastGreatest

/-!
# Constants and disequality from ordered constructions

This is the semantic descent of [DvorakKupec2015], Lemma 3, printed pp. 437–438.
Equality restriction is always followed immediately by deletion of the first of the adjacent
ports, so minimum arity suffices. Unary constant operations are kept distinct from unary pin
relations. Different language symbols may witness the failures of the different polymorphisms.

The conclusions give finite `RelationMinor.Construction` trees, with all enabling relations
constructed from original symbols. Geometric interpretation and complexity are not claimed.

## Main results

* `Cslib.Logic.PL.CSP.RelationMinor.disequality_of_not_hasSchaeferPolymorphism`: disequality.
* `Cslib.Logic.PL.CSP.RelationMinor.constants_of_not_hasSchaeferPolymorphism`: both pins as well.
-/

public section

namespace Cslib.Logic.PL.CSP.RelationMinor

variable {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool} {m n : ℕ}

private theorem minimal_available (P : ∀ n, Set (Fin n → Bool) → Prop)
    (h0 : ∀ S : Set (Fin 0 → Bool), ¬P 0 S)
    {R : Set (Fin m → Bool)} (hR : Available arity sem R) (hp : P m R) :
    ∃ (n : ℕ) (S : Set (Fin (n + 1) → Bool)), Available arity sem S ∧ P (n + 1) S ∧
      ∀ (k : ℕ) (T : Set (Fin k → Bool)), Available arity sem T → k ≤ n → ¬P k T := by
  obtain ⟨_ | n, ⟨S, hc, hs⟩, hmin⟩ := Nat.exists_least (P := fun n =>
    ∃ S : Set (Fin n → Bool), Available arity sem S ∧ P n S) ⟨m, R, hR, hp⟩
  · exact (h0 S hs).elim
  · exact ⟨n, S, hc, hs, fun k T hT hk hp => hmin k (Nat.lt_succ_of_le hk) ⟨T, hT, hp⟩⟩

open Classical in
private theorem minimal_failure {k : ℕ} [NeZero k] {f : (Fin k → Bool) → Bool}
    {R : Set (Fin m → Bool)} (hR : Available arity sem R) (h : ¬IsPolymorphism f R) :
    ∃ (n : ℕ) (S : Set (Fin (n + 1) → Bool)), Available arity sem S ∧
      (∃ a : Fin k → Fin (n + 1) → Bool, (∀ q, a q ∈ S) ∧ (fun i => f (fun q => a q i)) ∉ S) ∧
      ∀ (l : ℕ) (T : Set (Fin l → Bool)), Available arity sem T → l ≤ n → IsPolymorphism f T :=
  let ⟨n, S, hS, hb, hmin⟩ := minimal_available (fun _ S => ¬IsPolymorphism f S)
    (fun _ h => h fun a ha => (Subsingleton.elim (a 0) fun i => f fun j => a j i) ▸ ha 0) hR h
  ⟨n, S, hS, by simpa only [IsPolymorphism, not_forall, exists_prop] using hb,
    fun l T hT hl => of_not_not (hmin l T hT hl)⟩

private def spike (b : Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !b else b

private theorem diseq_of_spikes {S : Set (Fin 2 → Bool)} {b : Bool}
    (hu : ∀ j, spike b j ∈ S) : disequality ⊆ S := fun x hx =>
  ((by decide : ∀ b (x : Fin 2 → Bool), x 0 ≠ x 1 → x = spike b 0 ∨ x = spike b 1)
    b x hx).elim (· ▸ hu 0) (· ▸ hu 1)

private theorem eq_pin {S : Set (Fin 1 → Bool)} {x y : Fin 1 → Bool}
    (hx : x ∈ S) (hy : y ∉ S) : S = pin (!(y 0)) := by
  have h : ∀ u v : Fin 1 → Bool, u = v ∨ u = fun i => !(v i) := by decide
  ext z
  rcases h x y with hxy | hxy <;> rcases h z y with rfl | rfl <;> simp_all [pin]

private theorem mem_adjacent {R : Set (Fin (n + 2) → Bool)} {a : Fin (n + 2) → Bool}
    (ha : a ∈ R) (d : Bool) (he : a 0 = (a 1 ^^ d)) : Fin.tail a ∈ adjacent R d := by
  simpa [adjacent, Fin.tail, ← he] using ha

private theorem spike_mem {R : Set (Fin (n + 1) → Bool)} (b : Bool)
    (hz : (fun _ => b) ∉ R) (j : Fin (n + 1))
    (hp : (fun _ => b) ∈ project R j) : spike b j ∈ R := by
  obtain ⟨v, hv⟩ := hp
  have h : j.insertNth v (fun _ : Fin n => b) = fun i => if i = j then v else b :=
    Fin.insertNth_eq_iff.2 ⟨by simp, funext fun k => by simp [Fin.removeNth, Fin.succAbove_ne]⟩
  cases v <;> cases b <;> first
    | exact (hz (by simpa [h] using hv)).elim
    | exact (h ▸ hv : (fun i => if i = j then _ else _) ∈ R)

/-- Failure of a unary constant yields disequality or the opposite unary pin, by projections
and immediate adjacent equality-deletions alone. This includes arbitrary and nullary arities. -/
theorem disequality_or_pin_of_missing_constant {R : Set (Fin m → Bool)}
    (hR : Available arity sem R) (b : Bool) (hne : R.Nonempty)
    (hz : (fun _ => b) ∉ R) :
    Available arity sem disequality ∨ Available arity sem (pin (!b)) := by
  obtain ⟨n, S, ⟨c⟩, ⟨⟨a, ha⟩, hz⟩, hmin⟩ := minimal_available
    (fun n S => S.Nonempty ∧ (fun _ : Fin n => b) ∉ S)
    (fun _ ⟨⟨a, ha⟩, hz⟩ => hz (Subsingleton.elim a (fun _ => b) ▸ ha)) hR ⟨hne, hz⟩
  have hu (j : Fin (n + 1)) : spike b j ∈ S := spike_mem b hz j <| of_not_not fun hh =>
    hmin n _ ⟨.project c j⟩ le_rfl ⟨⟨j.removeNth a, remove_mem_project ha j⟩, hh⟩
  rcases n with _ | n
  · exact .inr ⟨eq_pin ha hz ▸ c⟩
  · have hdrop {x} (hx : x ∈ S) (h01 : x 0 = x 1) : False := hmin (n + 1) _ ⟨.equalDrop c⟩ le_rfl
      ⟨⟨_, mem_adjacent hx false (h01.trans (Bool.xor_false _).symm)⟩, fun h => hz <| by
        simpa only [Bool.xor_false, Fin.cons_self_tail (fun _ : Fin (n + 2) => b)] using
          (show Fin.cons (b ^^ false) (Fin.tail fun _ : Fin (n + 2) => b) ∈ S from h)⟩
    rcases n with _ | _
    · exact .inl ⟨(Set.Subset.antisymm (fun _ => hdrop) (diseq_of_spikes hu) : _ = _) ▸ c⟩
    · exact (hdrop (hu ⟨2, by omega⟩) (by simp [spike, Fin.ext_iff])).elim

private theorem binary_minor_of_failure {R : Set (Fin m → Bool)}
    (hR : Available arity sem R) (pins : ∀ b, Available arity sem (pin b))
    (b : Bool) (f : (Fin 2 → Bool) → Bool)
    (hid : ∀ d, f (fun _ => d) = d)
    (hdiff : ∀ a, a 0 ≠ a 1 → f a = b)
    (h : ¬IsPolymorphism f R) :
    ∃ S : Set (Fin 2 → Bool), Available arity sem S ∧
      disequality ⊆ S ∧ (fun _ => b) ∉ S := by
  obtain ⟨n, S, ⟨c⟩, ⟨a, ha, hout⟩, hmin⟩ := minimal_failure hR h
  have hne (z : Fin 2 → Fin (n + 1) → Bool) (hz : ∀ q, z q ∈ S)
      (ho : (fun i => f (fun q => z q i)) ∉ S) (j : Fin (n + 1)) (heq : z 0 j = z 1 j) : False :=
    ho <| mem_of_cofactor_closure (hid _)
      (hmin n _ ⟨.cofactor c j _ (Classical.choice (pins _))⟩ le_rfl)
      z hz (Fin.forall_fin_two.2 ⟨rfl, heq.symm⟩)
  have heout : (fun i => f (fun q => a q i)) = fun _ => b :=
    funext fun i => hdiff _ (hne _ ha hout i)
  have hz : (fun _ : Fin (n + 1) => b) ∉ S := heout ▸ hout
  have hu (j : Fin (n + 1)) : spike b j ∈ S := spike_mem b hz j <|
    (show (fun i => f (fun q => j.removeNth (a q) i)) = fun _ => b from congrArg j.removeNth heout)
      ▸ hmin n _ ⟨.project c j⟩ le_rfl _ (fun q => remove_mem_project (ha q) j)
  rcases n with _ | _ | k
  · exact (hne _ ha hout 0 ((eq_pin (ha 0) hz ▸ ha 0).trans (eq_pin (ha 0) hz ▸ ha 1).symm)).elim
  · exact ⟨S, ⟨c⟩, diseq_of_spikes hu, hz⟩
  · let z (q : Fin 2) : Fin (k + 3) → Bool := spike b ⟨q.val, by omega⟩
    have hez : (fun p => f (fun q => z q p)) = fun _ => b := funext fun p =>
      if h : z 0 p = z 1 p then
        (congrArg f <| funext <| Fin.forall_fin_two.2 (by grind [spike])).trans (hid b)
      else hdiff _ h
    exact (hne z (fun _ => hu _) (hez.symm ▸ hz) ⟨2, by omega⟩
      (by simp [z, spike, Fin.ext_iff])).elim

/-- With actual unary pins, separate AND and OR failures construct disequality by the
specific binary intersection of Lemma 3. No ternary or unrestricted intersection is used. -/
theorem disequality_of_pins {R : Set (Fin m → Bool)} {S : Set (Fin n → Bool)}
    (hR : Available arity sem R) (hS : Available arity sem S)
    (pins : ∀ b, Available arity sem (pin b))
    (ha : ¬IsPolymorphism (fun a : Fin 2 → Bool => a 0 && a 1) R)
    (ho : ¬IsPolymorphism (fun a : Fin 2 → Bool => a 0 || a 1) S) :
    Available arity sem disequality := by
  obtain ⟨P, ⟨p⟩, hinP, hzP⟩ := binary_minor_of_failure hR pins false _ Bool.and_self (by decide) ha
  obtain ⟨Q, ⟨q⟩, hinQ, hzQ⟩ := binary_minor_of_failure hS pins true _ Bool.or_self (by decide) ho
  exact ⟨(Set.Subset.antisymm (fun x ⟨hp, hq⟩ he =>
    ((by decide : ∀ y : Fin 2 → Bool, y 0 = y 1 → y = (fun _ => false) ∨ y = fun _ => true)
      x he).elim (fun h => hzP (h ▸ hp)) (fun h => hzQ (h ▸ hq)))
    fun x hx => ⟨hinP hx, hinQ hx⟩ : P ∩ Q = disequality) ▸ Construction.binaryMeet p q⟩

/-- Disequality and failure of complement construct both unary pins. Each descent uses only
the first adjacent pair, with its first coordinate immediately deleted. -/
theorem pins_of_disequality {R : Set (Fin m → Bool)}
    (hR : Available arity sem R) (hd : Available arity sem disequality)
    (h : ¬IsPolymorphism (fun a : Fin 1 → Bool => !(a 0)) R) :
    ∀ b, Available arity sem (pin b) := by
  obtain ⟨_ | k, S, ⟨c⟩, ⟨a, ha, hnot⟩, hmin⟩ := minimal_failure hR h
  · have hp : Construction arity sem (pin (a 0 0)) := (Bool.not_not _ ▸ eq_pin (ha 0) hnot) ▸ c
    exact fun b => (by cases b <;> cases a 0 0 <;> simp : b = a 0 0 ∨ b = !(a 0 0)).elim (· ▸ ⟨hp⟩)
      (· ▸ ⟨(Set.ext fun y => by
          cases hy : y 0 <;> cases a 0 0 <;> simp [twist, pin, hy, Bool.add_eq_xor] :
          twist (pin (a 0 0)) (Pi.single 0 true) = pin (!(a 0 0)))
        ▸ Construction.flip hp 0 (Classical.choice hd)⟩)
  · let d := a 0 0 ^^ a 0 1
    have hd' : ∀ u v : Bool, u = (v ^^ (u ^^ v)) ∧ (!u) = (!v ^^ (u ^^ v)) := by decide
    exact (hnot <| (Fin.cons_self_tail (fun i => !(a 0 i))) ▸ (hd' (a 0 0) (a 0 1)).2.symm ▸
      (show Fin.cons (!(a 0 1) ^^ d) (Fin.tail fun i => !(a 0 i)) ∈ S from
        hmin (k + 1) (adjacent S d)
          (Bool.rec (motive := fun d => Available arity sem (adjacent S d))
            ⟨.equalDrop c⟩ ⟨.differentDrop c (Classical.choice hd)⟩ d)
          le_rfl (fun _ => Fin.tail (a 0)) (fun _ => mem_adjacent (ha 0) d (hd' _ _).1))).elim

open Classical in
/-- The non-Schaefer hypothesis constructs disequality from original language symbols.
The ZERO/ONE witnesses and the AND/OR witnesses are selected independently. -/
theorem disequality_of_not_hasSchaeferPolymorphism
    (h : ¬HasSchaeferPolymorphism arity sem) : Available arity sem disequality := by
  rw [HasSchaeferPolymorphism, hasPolymorphism_const_iff, hasPolymorphism_const_iff] at h
  simp only [HasPolymorphism, not_or, not_forall] at h
  obtain ⟨⟨r₀, hr₀, hz⟩, ⟨s₀, hs₀, ho⟩, ⟨r, hr⟩, ⟨s, hs⟩, -⟩ := h
  exact (disequality_or_pin_of_missing_constant ⟨.atom r₀⟩ false hr₀ hz).elim id fun h1 =>
    (disequality_or_pin_of_missing_constant ⟨.atom s₀⟩ true hs₀ ho).elim id fun h0 =>
    disequality_of_pins ⟨.atom r⟩ ⟨.atom s⟩ (Bool.rec h0 h1) hr hs

/-- Lemma 3's nonselfdual endpoint, with no adjoined-constant premise: disequality and both
unary pins have finite ordered constructions from the original language. Complement, constant,
AND and OR failures may belong to different symbols. -/
theorem constants_of_not_hasSchaeferPolymorphism
    (h : ¬HasSchaeferPolymorphism arity sem)
    (hn : ¬HasPolymorphism arity sem (fun a : Fin 1 → Bool => !(a 0))) :
    Available arity sem disequality ∧ ∀ b, Available arity sem (pin b) := by
  have hd := disequality_of_not_hasSchaeferPolymorphism h
  obtain ⟨r, hr⟩ := not_forall.1 hn
  exact ⟨hd, pins_of_disequality ⟨.atom r⟩ hd hr⟩

end Cslib.Logic.PL.CSP.RelationMinor
