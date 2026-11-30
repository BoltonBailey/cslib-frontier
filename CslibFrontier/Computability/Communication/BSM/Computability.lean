/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Computability.RE
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Primrec
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring

/-!
# Computability in the Bounded Simultaneous Messages (BSM) Model

This module formalizes computability with preprocessing in the **Bounded Simultaneous Messages
(BSM)** model [BogdanovEtAl2023] (`arXiv:2310.00334v4`, Section 5). In this two-party simultaneous-
messages model, computationally unbounded senders Alice and Bob receive inputs `x, y ∈ {0, 1}*`
without knowing each other's input length and simultaneously send messages of lengths `m |x|` and
`m |y|` to a computationally bounded referee Carol. Here Carol is modeled as a partial computable
function (`Partrec carol`, corresponding to a Turing machine in Section 5 of [BogdanovEtAl2023])
that is required to halt on every valid encoded pair `(alice x, bob y)` (not on arbitrary invalid
message pairs) and decide whether `(x, y) ∈ L`.

We prove closure under complement (`BSMComputable.compl`) and formalize Proposition 5.1 of
[BogdanovEtAl2023]: every recursively enumerable language (`bsmComputable_of_re`), and hence every
co-recursively enumerable language (`bsmComputable_of_coRE`), is BSM-computable with message size
`2 * n + 1`.

## Main definitions

* `BSMComputable`: bounded simultaneous-messages computability of `L ⊆ {0, 1}* × {0, 1}*` with
  message size `m`, arbitrary encoders `alice` and `bob`, and a partial computable referee `carol`
  halting on all encoded pairs `(alice x, bob y)`.

## Main results

* `BSMComputable.compl`: closure of `BSMComputable` under complement
  ([BogdanovEtAl2023], §5).
* `bsmComputable_of_re`: every recursively enumerable binary language is `BSMComputable` with
  message size `2 * n + 1` ([BogdanovEtAl2023], Proposition 5.1).
* `bsmComputable_of_coRE`: every co-recursively enumerable binary language is `BSMComputable`
  with message size `2 * n + 1` ([BogdanovEtAl2023], §5, corollary of Proposition 5.1).

## References

* [A. Bogdanov, K. Dinesh, Y. Filmus, Y. Ishai, A. Kaplan, and S. Sekar,
  *Bounded Simultaneous Messages*][BogdanovEtAl2023]
-/

public section

namespace Cslib.Communication.BSM

/-- A language `L ⊆ {0, 1}* × {0, 1}*` is BSM-computable with message size `m : ℕ → ℕ` if
there exist arbitrary (not required to be computable) encoders `alice, bob : List Bool → List Bool`
mapping `x` to an `m |x|`-bit string and `y` to an `m |y|`-bit string, and a partial computable
referee `carol` that halts on every valid message pair `(alice x, bob y)` (not necessarily on
invalid message pairs) and outputs a Boolean `b` with `b = true ↔ (x, y) ∈ L`
([BogdanovEtAl2023], §5). -/
@[expose] def BSMComputable (m : ℕ → ℕ) (L : Set (List Bool × List Bool)) : Prop :=
  ∃ (alice bob : List Bool → List Bool) (carol : List Bool × List Bool →. Bool),
    (∀ x, (alice x).length = m x.length) ∧
    (∀ y, (bob y).length = m y.length) ∧
    Partrec carol ∧
    ∀ x y, ∃ b, b ∈ carol (alice x, bob y) ∧ (b = true ↔ (x, y) ∈ L)

/-- BSM-computability is closed under complement ([BogdanovEtAl2023], §5). -/
theorem BSMComputable.compl {m : ℕ → ℕ} {L : Set (List Bool × List Bool)}
    (h : BSMComputable m L) : BSMComputable m Lᶜ := by
  rcases h with ⟨alice, bob, carol, ha, hb, hcarol, hcorr⟩
  refine ⟨alice, bob, fun p => (carol p).map Bool.not, ha, hb,
    hcarol.map (Primrec.not.to_comp.comp Computable.snd), fun x y => ?_⟩
  obtain ⟨b, hb_mem, hb_iff⟩ := hcorr x y
  exact ⟨!b, Part.mem_map Bool.not hb_mem, by simp [Set.mem_compl_iff, ← hb_iff]⟩

/-! ### Enumeration of strings of length `≤ n` and message encoding -/

/-- All bitstrings of length at most `n`. -/
private def allStringsLe : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let prev := allStringsLe n
    [] :: (prev.map (false :: ·) ++ prev.map (true :: ·))

private lemma mem_allStringsLe {n : ℕ} {s : List Bool} :
    s ∈ allStringsLe n ↔ s.length ≤ n := by
  induction n generalizing s with
  | zero =>
    cases s <;> simp [allStringsLe]
  | succ n ih =>
    cases s with
    | nil => simp [allStringsLe]
    | cons b t =>
      cases b <;> simp [allStringsLe, ih]

private lemma length_allStringsLe (n : ℕ) : (allStringsLe n).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => simp [allStringsLe]
  | succ n ih =>
    simp only [allStringsLe, List.length_cons, List.length_append, List.length_map, ih]
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
    omega

private lemma primrec_allStringsLe : Primrec allStringsLe := by
  have hstep : Primrec₂ (fun (_ : ℕ) (prev : List (List Bool)) =>
      ([] : List Bool) :: (prev.map (false :: ·) ++ prev.map (true :: ·))) := by
    have hmapF : Primrec (fun p : ℕ × List (List Bool) => p.snd.map (false :: ·)) :=
      Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
    have hmapT : Primrec (fun p : ℕ × List (List Bool) => p.snd.map (true :: ·)) :=
      Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
    exact Primrec.list_cons.comp (Primrec.const ([] : List Bool))
      (Primrec.list_append.comp hmapF hmapT)
  refine (Primrec.nat_rec₁ ([[]] : List (List Bool)) hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [allStringsLe, ih]

private lemma length_filter_allStringsLe_lt (n : ℕ) (P : List Bool → Bool) :
    ((allStringsLe n).filter P).length < 2 ^ (n + 1) := by
  calc ((allStringsLe n).filter P).length
      ≤ (allStringsLe n).length := List.length_filter_le _ _
    _ = 2 ^ (n + 1) - 1 := length_allStringsLe n
    _ < 2 ^ (n + 1) := Nat.sub_lt (Nat.two_pow_pos _) (by omega)

/-- Encode an input `u` together with a count `cnt < 2 ^ (u.length + 1)` into `2 * u.length + 1`
bits by concatenating `u` with the `(u.length + 1)`-bit little-endian encoding of `cnt`. -/
private def encodeMsg (u : List Bool) (cnt : ℕ) : List Bool :=
  u ++ Cslib.BitString.lowBits (u.length + 1) cnt

private def decInput (msg : List Bool) : List Bool :=
  msg.take (msg.length / 2)

private def decCount (msg : List Bool) : ℕ :=
  Cslib.BitString.lsbValue (msg.drop (msg.length / 2))

private lemma length_encodeMsg (u : List Bool) (cnt : ℕ) :
    (encodeMsg u cnt).length = 2 * u.length + 1 := by
  simp only [encodeMsg, List.length_append, Cslib.BitString.length_lowBits]
  omega

private lemma decInput_encodeMsg (u : List Bool) (cnt : ℕ) :
    decInput (encodeMsg u cnt) = u := by
  have hhalf : (encodeMsg u cnt).length / 2 = u.length := by
    rw [length_encodeMsg]; omega
  rw [decInput, hhalf, encodeMsg, List.take_left]

private lemma decCount_encodeMsg (u : List Bool) {cnt : ℕ} (hcnt : cnt < 2 ^ (u.length + 1)) :
    decCount (encodeMsg u cnt) = cnt := by
  have hhalf : (encodeMsg u cnt).length / 2 = u.length := by
    rw [length_encodeMsg]; omega
  rw [decCount, hhalf, encodeMsg, List.drop_left]
  exact Cslib.BitString.lsbValue_lowBits hcnt

private lemma primrec_decInput : Primrec decInput :=
  Primrec.list_take.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)) Primrec.id

private lemma primrec_decCount : Primrec decCount :=
  have hlsb : Primrec Cslib.BitString.lsbValue :=
    Primrec.list_foldr_nat_bit.of_eq fun l => (Cslib.BitString.lsbValue_eq_foldr_bit l).symm
  hlsb.comp
    (Primrec.list_drop.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)) Primrec.id)

private lemma foldl_count_eq_length_filter {α : Type*} (l : List α) (P : α → Bool) (k : ℕ) :
    l.foldl (fun acc a => cond (P a) (acc + 1) acc) k = k + (l.filter P).length := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases P a
    · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [Bool.cond_true, ↓reduceIte, List.length_cons, ih]; omega

private lemma primrec_filter_allStringsLe_length {α : Type*} [Primcodable α]
    {len : α → ℕ} {P : α → List Bool → Bool}
    (hlen : Primrec len) (hP : Primrec₂ P) :
    Primrec fun a => ((allStringsLe (len a)).filter (P a)).length := by
  have hstep : Primrec₂ fun (a : α) (sb : ℕ × List Bool) =>
      cond (P a sb.snd) (sb.fst + 1) sb.fst :=
    Primrec.cond (hP.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl (primrec_allStringsLe.comp hlen) (Primrec.const 0) hstep).of_eq
    fun a => by simpa using foldl_count_eq_length_filter (allStringsLe (len a)) (P a) 0

private lemma length_filter_le_of_imp {α : Type*} {l : List α} {P Q : α → Bool}
    (himp : ∀ a ∈ l, P a = true → Q a = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih fun b hb => himp b (List.mem_cons_of_mem a hb)
    simp only [List.filter_cons]
    cases hPa : P a
    · cases Q a <;> simp <;> omega
    · simp [himp a List.mem_cons_self hPa, iht]

private lemma eq_of_imp_of_length_filter_le {α : Type*} {l : List α} {P Q : α → Bool}
    (himp : ∀ a ∈ l, P a = true → Q a = true)
    (hlen : (l.filter Q).length ≤ (l.filter P).length) :
    ∀ a ∈ l, P a = Q a := by
  induction l with
  | nil => intro _ ha; cases ha
  | cons a t ih =>
    have himp_t : ∀ b ∈ t, P b = true → Q b = true :=
      fun b hb => himp b (List.mem_cons_of_mem a hb)
    have hle_t : (t.filter P).length ≤ (t.filter Q).length := length_filter_le_of_imp himp_t
    simp only [List.filter_cons] at hlen
    have hhead : P a = Q a := by
      cases hPa : P a
      · cases hQa : Q a
        · rfl
        · simp only [hPa, hQa, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
          omega
      · exact (himp a List.mem_cons_self hPa).symm
    have hlen_t : (t.filter Q).length ≤ (t.filter P).length := by
      cases hPa : P a <;> simp only [hPa, ← hhead, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] at hlen <;> omega
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hbt
    · exact hhead
    · exact ih himp_t hlen_t b hbt

/-- **Bounded simultaneous-messages computability of RE languages**
([BogdanovEtAl2023], Proposition 5.1, `arXiv:2310.00334v4`, §5):
Every recursively enumerable language `L ⊆ {0, 1}* × {0, 1}*` is BSM-computable with message
size `2 * n + 1`. -/
theorem bsmComputable_of_re {L : Set (List Bool × List Bool)}
    (hL : REPred (fun p : List Bool × List Bool => p ∈ L)) :
    BSMComputable (fun n => 2 * n + 1) L := by
  classical
  have hcode_ex : ∃ c : Nat.Partrec.Code,
      ∀ p : List Bool × List Bool, p ∈ L ↔ (c.eval (Encodable.encode p)).Dom := by
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp hL)
    refine ⟨c, fun p => ?_⟩
    have h := congrArg Part.Dom (congrFun hc (Encodable.encode p))
    simpa [Encodable.decode₂_encode, Part.assert] using h.symm
  obtain ⟨c, hc⟩ := hcode_ex
  let accepts (t : ℕ) (p : List Bool × List Bool) : Bool :=
    (c.evaln t (Encodable.encode p)).isSome
  have haccepts_sound : ∀ t p, accepts t p = true → p ∈ L := by
    intro t p h
    simp only [accepts, Option.isSome_iff_exists] at h
    obtain ⟨v, hv⟩ := h
    exact (hc p).mpr (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)
  have haccepts_complete : ∀ p, p ∈ L → ∃ t, accepts t p = true := by
    intro p hp
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((hc p).mp hp)
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    exact ⟨t, by simp only [accepts, Option.isSome_iff_exists]; exact ⟨v, ht⟩⟩
  have haccepts_mono : ∀ {t₁ t₂ : ℕ} {p}, t₁ ≤ t₂ → accepts t₁ p = true → accepts t₂ p = true := by
    intro t₁ t₂ p hle h1
    simp only [accepts, Option.isSome_iff_exists] at h1 ⊢
    obtain ⟨v, hv⟩ := h1
    exact ⟨v, Nat.Partrec.Code.evaln_mono hle hv⟩
  let countA (x : List Bool) : ℕ :=
    ((allStringsLe x.length).filter fun y' => decide ((x, y') ∈ L)).length
  let countB (y : List Bool) : ℕ :=
    ((allStringsLe y.length).filter fun x' => decide ((x', y) ∈ L)).length
  let alice (x : List Bool) : List Bool := encodeMsg x (countA x)
  let bob (y : List Bool) : List Bool := encodeMsg y (countB y)
  have hcountA_lt : ∀ x, countA x < 2 ^ (x.length + 1) :=
    fun x => length_filter_allStringsLe_lt x.length _
  have hcountB_lt : ∀ y, countB y < 2 ^ (y.length + 1) :=
    fun y => length_filter_allStringsLe_lt y.length _
  let ready (p : List Bool × List Bool) (t : ℕ) : Bool :=
    let x := decInput p.fst
    let cntA := decCount p.fst
    let y := decInput p.snd
    let cntB := decCount p.snd
    if y.length ≤ x.length then
      decide (cntA ≤ ((allStringsLe x.length).filter fun y' => accepts t (x, y')).length)
    else
      decide (cntB ≤ ((allStringsLe y.length).filter fun x' => accepts t (x', y)).length)
  let carol (p : List Bool × List Bool) : Part Bool :=
    (Nat.rfind (fun t => (Part.some (ready p t) : Part Bool))).map fun t =>
      accepts t (decInput p.fst, decInput p.snd)
  have hprim_accepts : Primrec (fun q : ℕ × (List Bool × List Bool) => accepts q.fst q.snd) :=
    Primrec.option_isSome.comp
      (Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair Primrec.fst (Primrec.const c))
          (Primrec.encode.comp Primrec.snd)))
  have hprim_decA : Primrec (fun q : (List Bool × List Bool) × ℕ => decInput q.fst.fst) :=
    primrec_decInput.comp (Primrec.fst.comp Primrec.fst)
  have hprim_decB : Primrec (fun q : (List Bool × List Bool) × ℕ => decInput q.fst.snd) :=
    primrec_decInput.comp (Primrec.snd.comp Primrec.fst)
  have hprim_countA_step : Primrec (fun q : (List Bool × List Bool) × ℕ =>
      ((allStringsLe (decInput q.fst.fst).length).filter fun y' =>
        accepts q.snd (decInput q.fst.fst, y')).length) :=
    primrec_filter_allStringsLe_length (Primrec.list_length.comp hprim_decA)
      (hprim_accepts.comp
        (Primrec.pair (Primrec.snd.comp Primrec.fst)
          (Primrec.pair (hprim_decA.comp Primrec.fst) Primrec.snd)))
  have hprim_countB_step : Primrec (fun q : (List Bool × List Bool) × ℕ =>
      ((allStringsLe (decInput q.fst.snd).length).filter fun x' =>
        accepts q.snd (x', decInput q.fst.snd)).length) :=
    primrec_filter_allStringsLe_length (Primrec.list_length.comp hprim_decB)
      (hprim_accepts.comp
        (Primrec.pair (Primrec.snd.comp Primrec.fst)
          (Primrec.pair Primrec.snd (hprim_decB.comp Primrec.fst))))
  have hprim_ready : Primrec (fun q : (List Bool × List Bool) × ℕ => ready q.fst q.snd) :=
    Primrec.ite
      (Primrec.nat_le.comp (Primrec.list_length.comp hprim_decB)
        (Primrec.list_length.comp hprim_decA))
      (Primrec.nat_le.comp (primrec_decCount.comp (Primrec.fst.comp Primrec.fst))
        hprim_countA_step).decide
      (Primrec.nat_le.comp (primrec_decCount.comp (Primrec.snd.comp Primrec.fst))
        hprim_countB_step).decide
  have hcarol_partrec : Partrec carol := by
    have hrfind : Partrec (fun p : List Bool × List Bool =>
        Nat.rfind fun t => (Part.some (ready p t) : Part Bool)) :=
      Partrec.rfind hprim_ready.to_comp.partrec
    exact hrfind.map
      (hprim_accepts.comp (Primrec.pair Primrec.snd (Primrec.pair hprim_decA hprim_decB))).to_comp
  have hexists_ready_side : ∀ (n : ℕ) (f : List Bool → List Bool × List Bool),
      ∃ T : ℕ, ((allStringsLe n).filter fun z => decide (f z ∈ L)).length ≤
        ((allStringsLe n).filter fun z => accepts T (f z)).length := by
    intro n f
    have hexists_horizon : ∀ l : List (List Bool),
        ∃ T : ℕ, ∀ z ∈ l, f z ∈ L → accepts T (f z) = true := by
      intro l
      induction l with
      | nil => exact ⟨0, fun _ h => by simp at h⟩
      | cons a t ih =>
        obtain ⟨T, hT⟩ := ih
        by_cases ha : f a ∈ L
        · obtain ⟨Ta, hTa⟩ := haccepts_complete (f a) ha
          refine ⟨max T Ta, fun z hz hL' => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact haccepts_mono (le_max_right _ _) hTa
          · exact haccepts_mono (le_max_left _ _) (hT z hzt hL')
        · refine ⟨T, fun z hz hL' => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact (ha hL').elim
          · exact hT z hzt hL'
    obtain ⟨T, hT⟩ := hexists_horizon (allStringsLe n)
    exact ⟨T, length_filter_le_of_imp fun z hz h => hT z hz (of_decide_eq_true h)⟩
  refine ⟨alice, bob, carol, fun x => length_encodeMsg x _, fun y => length_encodeMsg y _,
    hcarol_partrec, fun x y => ?_⟩
  have hex_ready : ∃ t, ready (alice x, bob y) t = true := by
    by_cases hyx : y.length ≤ x.length
    · obtain ⟨T, hT⟩ := hexists_ready_side x.length (fun y' => (x, y'))
      exact ⟨T, by
        simp [ready, alice, bob, decInput_encodeMsg, decCount_encodeMsg _ (hcountA_lt x),
          hyx, countA, hT]⟩
    · obtain ⟨T, hT⟩ := hexists_ready_side y.length (fun x' => (x', y))
      exact ⟨T, by
        simp [ready, alice, bob, decInput_encodeMsg, decCount_encodeMsg _ (hcountB_lt y),
          hyx, countB, hT]⟩
  let pf : ℕ →. Bool := fun t => Part.some (ready (alice x, bob y) t)
  have hdom : (Nat.rfind pf).Dom := by
    rw [Nat.rfind_dom]
    obtain ⟨T, hT⟩ := hex_ready
    exact ⟨T, by simp [pf, hT], fun _ => trivial⟩
  let t0 := (Nat.rfind pf).get hdom
  have ht0_mem : t0 ∈ Nat.rfind pf := Part.get_mem hdom
  have ht0_ready : ready (alice x, bob y) t0 = true := by
    have := Nat.rfind_spec ht0_mem
    simpa [pf] using this
  have hres : accepts t0 (decInput (alice x), decInput (bob y)) = decide ((x, y) ∈ L) := by
    simp only [ready, alice, bob, decInput_encodeMsg, decCount_encodeMsg _ (hcountA_lt x),
      decCount_encodeMsg _ (hcountB_lt y)] at ht0_ready ⊢
    by_cases hyx : y.length ≤ x.length
    · simp only [hyx, ↓reduceIte] at ht0_ready
      exact eq_of_imp_of_length_filter_le
        (fun y' _ ha => decide_eq_true (haccepts_sound t0 (x, y') ha))
        (of_decide_eq_true ht0_ready) y (mem_allStringsLe.mpr hyx)
    · simp only [hyx, ↓reduceIte] at ht0_ready
      exact eq_of_imp_of_length_filter_le
        (fun x' _ ha => decide_eq_true (haccepts_sound t0 (x', y) ha))
        (of_decide_eq_true ht0_ready) x (mem_allStringsLe.mpr (by omega))
  refine ⟨accepts t0 (decInput (alice x), decInput (bob y)),
    Part.mem_map (fun t => accepts t (decInput (alice x), decInput (bob y))) ht0_mem, ?_⟩
  rw [hres, decide_eq_true_eq]

/-- Co-recursively enumerable dual: every co-r.e. language is BSM-computable with message size
`2 * n + 1` ([BogdanovEtAl2023], §5, corollary of Proposition 5.1). -/
theorem bsmComputable_of_coRE {L : Set (List Bool × List Bool)}
    (hL : REPred (fun p : List Bool × List Bool => p ∈ Lᶜ)) :
    BSMComputable (fun n => 2 * n + 1) L := by
  have h := (bsmComputable_of_re hL).compl
  simpa using h

end Cslib.Communication.BSM
