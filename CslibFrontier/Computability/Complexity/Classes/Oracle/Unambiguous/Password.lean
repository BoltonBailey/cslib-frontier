/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
import CslibFrontier.Computability.Complexity.AcceptCount.Unique
import CslibFrontier.Foundations.Data.Polynomial.Countable

/-!
# An oracle making nondeterminism unambiguous

Each clocked verifier and exact witness polynomial gets a distinct constant tag.
On input `x` the new verifier guesses a long password and makes one tagged query.
Its length strictly exceeds the old clock, so the code can be defined by recursion
even when the old verifier itself reads codes.

## Main results

* `Cslib.Complexity.PasswordOracle.up_eq_np` holds for every choice of free bits and
  passwords, without computability assumptions on those choices.
-/

public section
namespace Cslib.Complexity.PasswordOracle

open Turing.MultiTapeTM Polynomial

/-- A verifier with its exact witness length polynomial. -/
structure Verifier where
  /-- Deterministic oracle computation on the encoded pair. -/
  machine : ClockedOracleMachine
  /-- Witness length as a function of input length. -/
  bound : Polynomial ℕ

instance : Countable Verifier :=
  Function.Injective.countable (f := fun v : Verifier => (v.machine, v.bound))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; simpa using h)

/-- Each clocked verifier with an exact witness length receives a distinct natural tag. -/
@[expose] noncomputable def tag : Verifier ↪ ℕ :=
  ⟨_, (Countable.exists_injective_nat Verifier).choose_spec⟩

/-- The password length polynomial. Its value exceeds the verifier clock on valid inputs. -/
@[expose] noncomputable def size (v : Verifier) : Polynomial ℕ :=
  let clock := C v.machine.clockCoeff * (2 * X + 1 + v.bound + 1) ^ v.machine.clockDegree
  3 * (clock + X + C (tag v) + 1) ^ 2

/-- Encode a verifier tag, input word, and proposed password after the leading one bit. -/
@[expose] noncomputable def request (v : Verifier) (z : List Bool × List Bool) : List Bool :=
  true :: encProd encUnary (encProd encBits encBits) (tag v, z)

private theorem request_pt (v : Verifier) : ComputableInPolyTime (request v)
    (encProd encBits encBits) encBits :=
  .bitsCons (.const true) ((ComputableInPolyTime.of_eq
    (encIn := encProd encUnary (encProd encBits encBits)) (encOut := encBits)
    (f := encProd encUnary (encProd encBits encBits)) fun _ => rfl).comp
      ((ComputableInPolyTime.const (tag v)).prod .id'))

/-- At each length, choose the free suffixes and the bits of the password at each address. -/
structure Block where
  /-- Free words, read following the tag bit zero. -/
  free : Set (List Bool)
  /-- The bit stream for each verifier and input. Only a finite prefix is used. -/
  key : Verifier → List Bool → ℕ → Bool

/-- Read the password at a verifier and input address from its length block. -/
@[expose] noncomputable def password (b : ℕ → Block) (v : Verifier) (x : List Bool) : List Bool :=
  List.ofFn fun i : Fin ((size v).eval x.length) =>
    (b ((size v).eval x.length)).key v x i.val

/-- The stored password has the prescribed polynomial length. -/
theorem password_length (b : ℕ → Block) (v : Verifier) (x : List Bool) :
    (password b v x).length = (size v).eval x.length := List.length_ofFn

/-- A verifier accepts if some witness of the prescribed length makes its machine accept. -/
@[expose] def accepts (A : Set (List Bool)) (v : Verifier) (x : List Bool) : Prop :=
  ∃ w : List Bool, w.length = v.bound.eval x.length ∧
    OracleComp.interpret (m := Id) (languageOracle A)
      (v.machine.accept (encProd encBits encBits (x, w))) = true

private theorem clock_lt (b : ℕ → Block) (v : Verifier) (x w : List Bool)
    (hw : w.length = v.bound.eval x.length) :
    v.machine.clock (encProd encBits encBits (x, w)).length <
      (request v (x, password b v x)).length := by
  simp only [request, List.length_cons, length_encProd, encBits_apply, hw, password_length,
    size, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, eval_ofNat,
    ClockedOracleMachine.clock]
  have h := Nat.le_self_pow (by decide : 2 ≠ 0)
    (v.machine.clockCoeff * (2 * x.length + 1 + v.bound.eval x.length + 1) ^
      v.machine.clockDegree + x.length + tag v + 1)
  omega

/-- The oracle with free words under a zero bit and password-protected projections under
a one bit. Only strictly shorter answers are consulted by the recursion. -/
private noncomputable def hasWord (b : ℕ → Block) (s : List Bool) : Prop :=
  (∃ x, s = false :: x ∧ x ∈ (b s.length).free) ∨
    ∃ v x, s = request v (x, password b v x) ∧
      accepts {y | if _h : y.length < s.length then hasWord b y else False} v x
termination_by s.length

/-- The oracle determined by all free words and password streams. -/
noncomputable def oracle (b : ℕ → Block) : Set (List Bool) := {s | hasWord b s}

/-- Agreement on queries within the verifier clock gives equivalent acceptance. -/
theorem accepts_congr {A B : Set (List Bool)} (v : Verifier) (x : List Bool)
    (h : ∀ w : List Bool, w.length = v.bound.eval x.length →
      ∀ y : List Bool, y.length ≤ v.machine.clock (encProd encBits encBits (x, w)).length →
        (y ∈ B ↔ y ∈ A)) : accepts B v x ↔ accepts A v x := by
  refine exists_congr fun w => and_congr_right fun hw => ?_
  let z := encProd encBits encBits (x, w)
  rw [(interpret_languageOracle_congr (v.machine.accept z) (A := A) (B := B) (fun q hq =>
    h w hw q.2 (v.machine.length_le_of_mem_queriesWith_run z _ q (by simpa using hq)))).1]

/-- A request succeeds exactly when it supplies the stored password and the verifier accepts. -/
theorem request_iff (b : ℕ → Block) (v : Verifier) (x y : List Bool) :
    request v (x, y) ∈ oracle b ↔ y = password b v x ∧ accepts (oracle b) v x := by
  rw [oracle, Set.mem_ofPred, hasWord]
  constructor
  · rintro (⟨_, h, _⟩ | ⟨v', x', h, ha⟩)
    · simp [request] at h
    have e := (encProd encUnary (encProd encBits encBits)).injective (List.cons.inj h).2
    obtain ⟨hv, hx, hy⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    obtain rfl := tag.injective hv
    subst x' y
    refine ⟨rfl, (accepts_congr v x (A := oracle b) (B := _) ?_).mp ha⟩
    intro w hw z hz
    simp only [Set.mem_ofPred, dite_eq_left (hz.trans_lt (clock_lt b v x w hw))]
    rfl
  · rintro ⟨rfl, ha⟩
    refine Or.inr ⟨v, x, rfl, (accepts_congr v x (A := oracle b) ?_).mpr ha⟩
    intro w hw z hz
    simp only [Set.mem_ofPred, dite_eq_left (hz.trans_lt (clock_lt b v x w hw))]
    rfl

/-- Each exact-length NP verifier has one accepting password on every yes instance
and none on no instances, in the library's relativized counting model. -/
theorem up_eq_np (b : ℕ → Block) :
    UPWithOracle (oracle b) encBits = NPWithOracle (oracle b) encBits := by
  classical
  refine Set.Subset.antisymm (UPWithOracle_subset_NPWithOracle _ _) ?_
  intro L hL
  obtain ⟨p, V, hV, hL⟩ := mem_NPWithOracle.mp hL
  obtain ⟨M, hM⟩ := ClockedOracleMachine.exists_interpret_accept_eq hV
  let v : Verifier := ⟨M, p⟩
  let W := fun z => decide (request v z ∈ oracle b)
  have hone (x : List Bool) : acceptCount W x ((size v).eval x.length) ≤ 1 :=
    acceptCount_le_one fun y y' _ _ hy hy' =>
      ((request_iff b v x y).mp (of_decide_eq_true hy)).1.trans
        ((request_iff b v x y').mp (of_decide_eq_true hy')).1.symm
  refine ⟨_, ⟨size v, W, (computableInPolyTimeWithOracle_mem (oracle b)).preprocess
    (request_pt v), fun _ => rfl⟩, hone, fun x => ?_⟩
  have he : x ∈ L ↔ accepts (oracle b) v x := by
    rw [hL x]
    exact exists_congr fun w => and_congr_right fun _ => by rw [← hM (x, w)]
  rw [he, encBits_apply, show acceptCount W x ((size v).eval x.length) = 1 ↔
    0 < acceptCount W x ((size v).eval x.length) from by have := hone x; omega,
    acceptCount_pos_iff]
  constructor
  · exact fun h => ⟨_, password_length b v x, decide_eq_true ((request_iff b v x _).mpr ⟨rfl, h⟩)⟩
  · rintro ⟨y, _, hy⟩
    exact ((request_iff b v x y).mp (of_decide_eq_true hy)).2

/-- The suffix after the zero tag is entirely unconstrained by the projection codes. -/
theorem mem_free (b : ℕ → Block) (x : List Bool) :
    false :: x ∈ oracle b ↔ x ∈ (b (x.length + 1)).free := by
  rw [oracle, Set.mem_ofPred, hasWord]
  simp [request]

/-- Oracle membership consists of a free word or a request for an accepting verifier
with its stored password. -/
theorem mem_iff (b : ℕ → Block) (s : List Bool) :
    s ∈ oracle b ↔ (∃ x, s = false :: x ∧ x ∈ (b s.length).free) ∨
      ∃ v x, s = request v (x, password b v x) ∧ accepts (oracle b) v x := by
  constructor
  · intro hs
    have h := hs
    rw [oracle, Set.mem_ofPred, hasWord] at h
    rcases h with h | ⟨v, x, rfl, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨v, x, rfl, ((request_iff b v x _).mp hs).2⟩
  · rintro (⟨x, rfl, hx⟩ | ⟨v, x, rfl, hx⟩)
    · exact (mem_free b x).mpr hx
    · exact (request_iff b v x _).mpr ⟨rfl, hx⟩

/-- Changing only the password at a rejecting verifier address preserves the oracle. -/
theorem oracle_eq_of_rejecting_password {b c : ℕ → Block} {v₀ : Verifier} {x₀ : List Bool}
    (hfree : ∀ i, (b i).free = (c i).free)
    (hpassword : ∀ v x, (v, x) ≠ (v₀, x₀) → password b v x = password c v x)
    (hreject : ¬ accepts (oracle b) v₀ x₀) : oracle b = oracle c := by
  ext s
  induction s using WellFounded.induction (measure (List.length (α := Bool))).wf with
  | h s ih =>
    rw [mem_iff, mem_iff, hfree]
    refine or_congr_right (exists_congr fun v => exists_congr fun x => ?_)
    have agree {d : ℕ → Block} (he : s = request v (x, password d v x)) :
        accepts (oracle c) v x ↔ accepts (oracle b) v x :=
      accepts_congr v x fun w hw y hy =>
        (ih y (hy.trans_lt (he ▸ clock_lt d v x w hw))).symm
    have pass (ha : accepts (oracle b) v x) : password b v x = password c v x := by
      apply hpassword
      rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hreject ha
    constructor
    · rintro ⟨he, ha⟩
      exact ⟨he.trans (congrArg (fun y => request v (x, y)) (pass ha)), (agree he).mpr ha⟩
    · rintro ⟨he, ha⟩
      have hb := (agree he).mp ha
      exact ⟨he.trans (congrArg (fun y => request v (x, y)) (pass hb).symm), hb⟩

/-- Freezing the choices through length `m` freezes every answer through that length,
including answers to queries embedded in other codes. -/
theorem mem_congr {b c : ℕ → Block} {m : ℕ} (h : ∀ i ≤ m, b i = c i)
    (s : List Bool) (hs : s.length ≤ m) : s ∈ oracle b ↔ s ∈ oracle c := by
  change hasWord b s ↔ hasWord c s
  induction s using WellFounded.induction (measure (List.length (α := Bool))).wf with
  | h s ih =>
    rw [hasWord, hasWord, h _ hs]
    refine or_congr_right <| exists_congr fun v => exists_congr fun x => ?_
    have he : s = request v (x, password b v x) ↔ s = request v (x, password c v x) := by
      by_cases hl : (size v).eval x.length ≤ m
      · simp only [password, h _ hl]
      · have hb : (request v (x, password b v x)).length > m := by
          simp only [request, List.length_cons, length_encProd, encBits_apply, password_length]
          omega
        have hc : (request v (x, password c v x)).length > m := by
          simp only [request, List.length_cons, length_encProd, encBits_apply, password_length]
          omega
        exact iff_of_false (fun e => hb.not_ge (e ▸ hs)) (fun e => hc.not_ge (e ▸ hs))
    rw [he]
    apply and_congr_right
    intro _
    apply accepts_congr
    intro w _ y _
    simp only [Set.mem_ofPred]
    split
    · next hy => exact ih y hy (hy.le.trans hs)
    · rfl

end Cslib.Complexity.PasswordOracle
