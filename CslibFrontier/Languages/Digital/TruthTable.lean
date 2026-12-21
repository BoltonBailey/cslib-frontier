/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Lanes
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import Mathlib.Data.List.GetD

/-!
# Truth tables of netlist signals over a few stable signals

In one clock cycle the value of a signal of a netlist (`Cslib.Digital.Netlist`) is a Boolean
function of the stable signals (inputs and flip-flop outputs). When all but `n` of them are fixed,
it is a function of `n` bits, and its **truth table** is a word of `2 ^ n` bits, bit `a` being the
value for the assignment in which stable signal `S[p]` has bit `p` of `a`. These tables are
computed bit-parallel, in `2 ^ n` lanes (`Cslib.Digital.Netlist.opLanes`), on a **cone** only: a
list of gates closed under operands down to the stable signals
(`Cslib.Digital.Netlist.coneClosed`), so that the cost is that of the cone, not of the netlist.

* `Cslib.Digital.Netlist.varWord n p`: the table of the `p`-th variable, bit `a` being bit `p` of
  `a` (`Cslib.Digital.Netlist.testBit_varWord`), built by doubling, one shift per level.
* `Cslib.Digital.Netlist.stableWord`: the table of a stable signal: a variable if it is in `S`, a
  constant given by the valuation `c` otherwise.
* `Cslib.Digital.Netlist.coneEval`: the tables of the gates of a cone, from the tables of the
  stable signals.

**Soundness** (`Cslib.Digital.Netlist.testBit_truthTable`): for a well-formed netlist and a closed
cone, bit `a < 2 ^ n` of the table of a signal of the cone (or a stable signal) is its value in
the cycle whose stable signals are given by `a` on `S` and by `c` elsewhere. So two signals whose
tables are equal have the same function of the variables, which the kernel checks by comparing two
natural numbers. The construction is generic in the netlist, the variables and the
valuation. A table depends on the valuation only on the stable signals the cone reads
(`Cslib.Digital.Netlist.truthTable_congr`).

**Cones of any elements.** The cone evaluation does not depend on what the elements compute:
element `j` reads the signals `args j` and computes its word `op j y` from the words `y` of its
operands (`Cslib.Digital.Netlist.coneEvalBy`, `Cslib.Digital.Netlist.coneClosedBy`,
`Cslib.Digital.Netlist.readsInBy`, and the table `Cslib.Digital.Netlist.truthTableBy`), with one
soundness lemma, lane by lane (`Cslib.Digital.Netlist.testBit_coneEvalBy`,
`Cslib.Digital.Netlist.testBit_truthTableBy`), and one congruence lemma
(`Cslib.Digital.Netlist.coneEvalBy_congr`, `Cslib.Digital.Netlist.truthTableBy_congr`). The gates
of a netlist are one instance (`Cslib.Digital.Netlist.coneEval`,
`Cslib.Digital.Netlist.truthTable`); other kinds of elements (library cells, for instance) reuse
the same evaluation and proofs.

**Assignments.** `Cslib.Digital.Netlist.encodeBits v L` is the assignment of the values `v` to the
variables `L` (`Cslib.Digital.Netlist.stableAssign_encodeBits`), and an assignment reads only its
low `|S|` bits (`Cslib.Digital.Netlist.stableAssign_mod_two_pow`).

## Main definitions

* `Cslib.Digital.Netlist.varWord`, `Cslib.Digital.Netlist.stableWord`,
  `Cslib.Digital.Netlist.coneEval`, `Cslib.Digital.Netlist.coneClosed`,
  `Cslib.Digital.Netlist.readsIn`, `Cslib.Digital.Netlist.truthTable`,
  `Cslib.Digital.Netlist.stableAssign`, `Cslib.Digital.Netlist.encodeBits`.
* `Cslib.Digital.Netlist.coneEvalBy`, `Cslib.Digital.Netlist.coneClosedBy`,
  `Cslib.Digital.Netlist.readsInBy`, `Cslib.Digital.Netlist.truthTableBy`: the generic cone
  evaluation.

## Main results

* `Cslib.Digital.Netlist.testBit_varWord`, `Cslib.Digital.Netlist.testBit_truthTable`,
  `Cslib.Digital.Netlist.truthTable_congr`.
* `Cslib.Digital.Netlist.testBit_coneEvalBy`, `Cslib.Digital.Netlist.coneEvalBy_congr`,
  `Cslib.Digital.Netlist.testBit_truthTableBy`, `Cslib.Digital.Netlist.truthTableBy_congr`.
* `Cslib.Digital.Netlist.stableAssign_mod_two_pow`, `Cslib.Digital.Netlist.stableAssign_encodeBits`.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

/-- **The table of variable `p` over `n` variables**: bit `a` is bit `p` of `a`, for `a < 2 ^ n`.
Built by doubling: a table over `n + 1` variables is the table over `n` variables twice (for
`p < n`), or `2 ^ n` zeros followed by `2 ^ n` ones (for `p = n`). -/
def varWord : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, p => if p < n then varWord n p ||| (varWord n p <<< 2 ^ n)
      else if p = n then (2 ^ 2 ^ n - 1) <<< 2 ^ n else 0

/-- `varWord n p` has at most `2 ^ n` bits. -/
theorem varWord_lt (n p : ℕ) : varWord n p < 2 ^ 2 ^ n := by
  induction n with
  | zero => simp [varWord]
  | succ n ih =>
    have h2 : 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by
      rw [← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ']
    have hsh (v : ℕ) (hv : v < 2 ^ 2 ^ n) : v <<< 2 ^ n < 2 ^ 2 ^ (n + 1) := by
      rw [Nat.shiftLeft_eq, h2]
      exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
    unfold varWord
    split_ifs
    · exact Nat.or_lt_two_pow (ih.trans_le (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by omega) (by omega)))) (hsh _ ih)
    · exact hsh _ (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
    · exact Nat.two_pow_pos _

/-- **The bits of `varWord`**: bit `a` of the table of variable `p` is bit `p` of `a`, for
`a < 2 ^ n`, and `false` beyond. -/
theorem testBit_varWord (n p a : ℕ) :
    (varWord n p).testBit a = (decide (a < 2 ^ n) && a.testBit p) := by
  induction n generalizing a with
  | zero =>
    rcases a with _ | a
    · simp [varWord]
    · simp [varWord]
  | succ n ih =>
    unfold varWord
    split_ifs with hp hpn
    · rw [Nat.testBit_or_shiftLeft (varWord_lt n p), ih, ih]
      split_ifs with ha
      · simp [ha, show a < 2 ^ (n + 1) by rw [Nat.pow_succ]; omega]
      · have hsub : (a - 2 ^ n).testBit p = a.testBit p := by
          have hge : 2 ^ n ≤ a := by omega
          conv_rhs => rw [show a = 2 ^ n + (a - 2 ^ n) by omega]
          rw [Nat.testBit_two_pow_add_gt hp]
        simp only [hsub]
        by_cases h2 : a < 2 ^ (n + 1)
        · simp [h2, show a - 2 ^ n < 2 ^ n by rw [Nat.pow_succ] at h2; omega]
        · simp [h2, show ¬ a - 2 ^ n < 2 ^ n by rw [Nat.pow_succ] at h2; omega]
    · subst hpn
      rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases ha : a < 2 ^ p
      · have : a.testBit p = false := Nat.testBit_lt_two_pow ha
        simp [this, show ¬ a ≥ 2 ^ p by omega]
      · have hge : 2 ^ p ≤ a := by omega
        by_cases h2 : a < 2 ^ (p + 1)
        · have : a.testBit p = true := by
            rw [show a = 2 ^ p + (a - 2 ^ p) by omega, Nat.testBit_two_pow_add_eq,
              Nat.testBit_lt_two_pow (show a - 2 ^ p < 2 ^ p by rw [Nat.pow_succ] at h2; omega)]
            rfl
          simp [h2, this, hge, show a - 2 ^ p < 2 ^ p by rw [Nat.pow_succ] at h2; omega]
        · simp [h2, show ¬ a - 2 ^ p < 2 ^ p by rw [Nat.pow_succ] at h2; omega]
    · have : a.testBit p = false ∨ ¬ a < 2 ^ (n + 1) := by
        by_cases h2 : a < 2 ^ (n + 1)
        · exact .inl (Nat.testBit_lt_two_pow (lt_of_lt_of_le h2
            (Nat.pow_le_pow_right (by omega) (by omega))))
        · exact .inr h2
      rcases this with h | h <;> simp [h]

/-- The value of stable signal `k` under assignment `a` of the variables `S` and the valuation
`c` of the other stable signals. -/
def stableAssign (S : List ℕ) (c : ℕ → Bool) (a k : ℕ) : Bool :=
  match S.idxOf? k with
  | some p => a.testBit p
  | none => c k

/-- **The table of stable signal `k`**: the table of its variable if `k ∈ S`, a constant table
otherwise. -/
def stableWord (n : ℕ) (S : List ℕ) (c : ℕ → Bool) (k : ℕ) : ℕ :=
  match S.idxOf? k with
  | some p => varWord n p
  | none => if c k then 2 ^ 2 ^ n - 1 else 0

/-- The bits of a stable signal's table. -/
theorem testBit_stableWord {n : ℕ} (S : List ℕ) (c : ℕ → Bool) (k : ℕ) {a : ℕ} (ha : a < 2 ^ n) :
    (stableWord n S c k).testBit a = stableAssign S c a k := by
  unfold stableWord stableAssign
  rcases S.idxOf? k with _ | p
  · split_ifs <;> simp [Nat.testBit_two_pow_sub_one, *]
  · simp [testBit_varWord, ha]

/-- **The bits of a stable signal's table are the stable values of a cycle**: for `k` below
`I + R`, bit `a` of the table of `k` is entry `k` of the `I` inputs followed by the `R`
flip-flop outputs that `stableAssign S c a` gives. -/
theorem testBit_stableWord_ofFn {I R : ℕ} (S : List ℕ) (c : ℕ → Bool) {a k : ℕ}
    (ha : a < 2 ^ S.length) (hk : k < I + R) :
    (stableWord S.length S c k).testBit a =
      (List.ofFn (fun i : Fin I => stableAssign S c a i) ++
        List.ofFn (fun r : Fin R => stableAssign S c a (I + r))).getD k false := by
  rw [testBit_stableWord S c k ha, List.getD_ofFn_append]
  split_ifs with h1 h2
  · rfl
  · simp [Nat.add_sub_cancel' (not_lt.1 h1)]
  · omega

/-- The assignment `a` of the variables `S` reads only bits below `|S|` of `a`. -/
theorem stableAssign_mod_two_pow (S : List ℕ) (c : ℕ → Bool) (a : ℕ) :
    stableAssign S c (a % 2 ^ S.length) = stableAssign S c a := by
  funext k
  unfold stableAssign
  split
  · next p hp =>
    rw [Nat.testBit_mod_two_pow, decide_eq_true (List.idxOf?_eq_some_iff.1 hp).1, Bool.true_and]
  · rfl

/-- The table of a stable signal depends on the valuation only off the variables. -/
theorem stableWord_congr {n : ℕ} {S : List ℕ} {c c' : ℕ → Bool} {k : ℕ}
    (h : k ∈ S ∨ c k = c' k) : stableWord n S c k = stableWord n S c' k := by
  unfold stableWord
  rcases hk : S.idxOf? k with _ | p
  · rcases h with h | h
    · exact absurd (List.idxOf?_eq_none_iff.1 hk) (not_not.2 h)
    · simp only [h]
  · rfl

/-- **The assignment of the values `v`** to the variables `L`: bit `p` is `v` at `L[p]`. -/
def encodeBits (v : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | x :: L => (if v x then 1 else 0) + 2 * encodeBits v L

/-- The assignment of `v` to `L` is an assignment of `|L|` bits. -/
theorem encodeBits_lt (v : ℕ → Bool) : ∀ L : List ℕ, encodeBits v L < 2 ^ L.length
  | [] => by simp [encodeBits]
  | x :: L => by
    have := encodeBits_lt v L
    simp only [encodeBits, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- Bit `p` of the assignment of `v` to `L` is `v` at `L[p]`. -/
theorem testBit_encodeBits (v : ℕ → Bool) :
    ∀ (L : List ℕ) (p : ℕ) (hp : p < L.length), (encodeBits v L).testBit p = v L[p]
  | [], _, hp => absurd hp (by simp)
  | x :: L, 0, _ => by
    simp only [encodeBits, Nat.testBit_zero, List.getElem_cons_zero]
    cases v x <;> simp
  | x :: L, p + 1, hp => by
    simp only [encodeBits, Nat.testBit_succ, List.getElem_cons_succ]
    rw [show ((if v x = true then 1 else 0) + 2 * encodeBits v L) / 2 = encodeBits v L by
      split <;> omega]
    exact testBit_encodeBits v L p (by simpa using hp)

/-- **The assignment of `v` to the variables gives them the values of `v`**; the other stable
signals follow the valuation. -/
theorem stableAssign_encodeBits (S : List ℕ) (c v : ℕ → Bool) (k : ℕ) :
    stableAssign S c (encodeBits v S) k = if k ∈ S then v k else c k := by
  unfold stableAssign
  rcases hk : S.idxOf? k with _ | p
  · simp [List.idxOf?_eq_none_iff.1 hk]
  · obtain ⟨hp, hx, -⟩ := List.idxOf?_eq_some_iff.1 hk
    simp only [testBit_encodeBits v S p hp, hx]
    split_ifs with h
    · rfl
    · exact absurd (hx ▸ List.getElem_mem hp) h

/-! ### Cones of any combinational elements

A cone is evaluated in the same way whatever its elements compute: element `j` reads the signals
`args j` and computes its word `op j y` from the words `y` of its operands. Gates of a
`Cslib.Digital.Netlist` and cells of a `Cslib.Digital.CellNetlist` are two instances. -/

section Cones

variable (st : ℕ) (args : ℕ → List ℕ) (op : ℕ → (ℕ → ℕ) → ℕ)

/-- The word of operand `k`: a stable signal (below `st`) reads `sw`, another signal reads the
words computed so far `acc`, a missing operand reads `0`. -/
def coneOperand (sw : ℕ → ℕ) (acc : List (ℕ × ℕ)) (as : List ℕ) (k : ℕ) : ℕ :=
  match as[k]? with
  | some a => if a < st then sw a else (acc.lookup a).getD 0
  | none => 0

/-- **The words of the elements of a cone**, from the words `sw` of the stable signals: each
element of the list, in order, is added with its word to `acc`. -/
def coneEvalBy (sw : ℕ → ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | j :: cone, acc => coneEvalBy sw cone ((j, op j (coneOperand st sw acc (args j))) :: acc)

/-- **Closure of a cone**: every element is between `st` and `n`, and every operand of it is a
stable signal or an element earlier in the list (`seen`, then the elements before it). -/
def coneClosedBy (n : ℕ) : List ℕ → List ℕ → Bool
  | _, [] => true
  | seen, j :: cone =>
    (decide (st ≤ j) && decide (j < n) &&
      (args j).all fun a => decide (a < st) || seen.contains a) &&
      coneClosedBy n (j :: seen) cone

/-- The signal `j` and the elements of `cone` read only stable signals of `L` (and elements). -/
def readsInBy (L cone : List ℕ) (j : ℕ) : Bool :=
  (decide (st ≤ j) || L.contains j) &&
    cone.all fun g => (args g).all fun a => decide (st ≤ a) || L.contains a

/-- **The truth table of signal `j`** over the variables `S`, with the valuation `c`, from the
cone `cone`, for elements whose word in `L` lanes is `ops L j y`: the table of a stable signal,
or the one `coneEvalBy` computed. -/
def truthTableBy (ops : ℕ → ℕ → (ℕ → ℕ) → ℕ) (S : List ℕ) (c : ℕ → Bool) (cone : List ℕ)
    (j : ℕ) : ℕ :=
  if j < st then stableWord S.length S c j
  else ((coneEvalBy st args (ops (2 ^ S.length)) (stableWord S.length S c) cone []).lookup j).getD 0

variable {st args op}

/-- The cone's words depend on the stable words only through the stable signals it reads. -/
theorem coneEvalBy_congr {sw sw' : ℕ → ℕ} :
    ∀ (cone : List ℕ) (acc : List (ℕ × ℕ)),
      (∀ g ∈ cone, ∀ a ∈ args g, a < st → sw a = sw' a) →
      coneEvalBy st args op sw cone acc = coneEvalBy st args op sw' cone acc
  | [], _, _ => rfl
  | g :: cone, acc, h => by
    have hop : coneOperand st sw acc (args g) = coneOperand st sw' acc (args g) := by
      funext k
      unfold coneOperand
      rcases hk : (args g)[k]? with _ | a
      · rfl
      · simp only
        split_ifs with ha
        · exact h g (by simp) a (List.mem_of_getElem? hk) ha
        · rfl
    simp only [coneEvalBy]
    rw [hop]
    exact coneEvalBy_congr cone _ fun g' hg' => h g' (by simp [hg'])

/-- **Soundness of the cone evaluation, in one lane `ℓ`**: if bit `ℓ` of each stable word is the
stable signal's value `val`, and each element's word has bit `ℓ` equal to its value whenever its
operands' words do, then after `coneEvalBy` every signal of `seen` and of the closed cone has a
word whose bit `ℓ` is its value. -/
theorem testBit_coneEvalBy {n ℓ : ℕ} {sw : ℕ → ℕ} {val : ℕ → Bool}
    (hst : ∀ k < st, (sw k).testBit ℓ = val k)
    (hop : ∀ j, st ≤ j → j < n → ∀ y : ℕ → ℕ,
      (∀ k, (y k).testBit ℓ = ((args j)[k]?).elim false val) → (op j y).testBit ℓ = val j) :
    ∀ (cone seen : List ℕ) (acc : List (ℕ × ℕ)), coneClosedBy st args n seen cone = true →
      (∀ s ∈ seen, ∃ w, acc.lookup s = some w ∧ w.testBit ℓ = val s) →
      ∀ s ∈ seen ++ cone, ∃ w, (coneEvalBy st args op sw cone acc).lookup s = some w ∧
        w.testBit ℓ = val s
  | [], _, _, _, h => by simpa [coneEvalBy] using h
  | j :: cone, seen, acc, hc, h => by
    simp only [coneClosedBy, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hj, hjn⟩, hops⟩, hrest⟩ := hc
    have step : ∀ s ∈ j :: seen, ∃ w,
        ((j, op j (coneOperand st sw acc (args j))) :: acc).lookup s = some w ∧
          w.testBit ℓ = val s := by
      intro s hs
      by_cases hsj : s = j
      · subst hsj
        refine ⟨_, by simp only [List.lookup, BEq.rfl]; rfl, hop s hj hjn _ fun k => ?_⟩
        unfold coneOperand
        rcases hk : (args s)[k]? with _ | a
        · simp
        · have hmem := List.all_eq_true.1 hops a (List.mem_of_getElem? hk)
          simp only [Option.elim]
          split_ifs with hab
          · exact hst a hab
          · simp only [hab, decide_false, Bool.false_or, List.contains_iff_mem] at hmem
            obtain ⟨w, hw, hwb⟩ := h a hmem
            rw [hw, Option.getD_some, hwb]
      · obtain ⟨w, hw, hwb⟩ := h s ((List.mem_cons.1 hs).resolve_left hsj)
        have hb : (s == j) = false := by simpa using hsj
        exact ⟨w, by simp only [List.lookup, hb, hw], hwb⟩
    intro s hs
    exact testBit_coneEvalBy hst hop cone (j :: seen) _ hrest step s
      (by simp only [List.mem_append, List.mem_cons] at hs ⊢; tauto)

/-- **Soundness of the truth table**: if bit `a` of each stable table is the stable signal's
value `val`, and each element's word in `2 ^ |S|` lanes has bit `a` equal to its value whenever
its operands' words do, then bit `a` of the table of a stable signal or of an element of a closed
cone is its value. -/
theorem testBit_truthTableBy {ops : ℕ → ℕ → (ℕ → ℕ) → ℕ} {n : ℕ} {S : List ℕ} {c : ℕ → Bool}
    {a : ℕ} {val : ℕ → Bool} (hst : ∀ k < st, (stableWord S.length S c k).testBit a = val k)
    (hop : ∀ j, st ≤ j → j < n → ∀ y : ℕ → ℕ,
      (∀ k, (y k).testBit a = ((args j)[k]?).elim false val) →
        (ops (2 ^ S.length) j y).testBit a = val j)
    {cone : List ℕ} (hc : coneClosedBy st args n [] cone = true) {j : ℕ}
    (hj : j < st ∨ j ∈ cone) : (truthTableBy st args ops S c cone j).testBit a = val j := by
  unfold truthTableBy
  split_ifs with hs
  · exact hst j hs
  · obtain ⟨w, hw, hwb⟩ := testBit_coneEvalBy hst hop cone [] [] hc (by simp) j
      (by simpa [hs] using hj)
    rw [hw, Option.getD_some, hwb]

/-- **The table depends on the valuation only on what the cone reads**: if the cone reads only
stable signals of `L`, and `c` and `c'` agree on the signals of `L` outside the variables `S`, the
tables are equal. -/
theorem truthTableBy_congr {ops : ℕ → ℕ → (ℕ → ℕ) → ℕ} {S L : List ℕ} {c c' : ℕ → Bool}
    {cone : List ℕ} {j : ℕ} (hr : readsInBy st args L cone j = true)
    (hc : ∀ k ∈ L, k ∉ S → c k = c' k) :
    truthTableBy st args ops S c cone j = truthTableBy st args ops S c' cone j := by
  simp only [readsInBy, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, List.all_eq_true] at hr
  obtain ⟨hj, hcone⟩ := hr
  have hw : ∀ k, (st ≤ k ∨ k ∈ L) → k < st →
      stableWord S.length S c k = stableWord S.length S c' k := by
    intro k hk hlt
    rcases hk with hk | hk
    · omega
    · by_cases hS : k ∈ S
      · exact stableWord_congr (.inl hS)
      · exact stableWord_congr (.inr (hc k hk hS))
  unfold truthTableBy
  split_ifs with hs
  · exact hw j hj hs
  · rw [coneEvalBy_congr cone [] fun g hg a ha hlt => hw a (hcone g hg a ha) hlt]

end Cones

variable (N : Netlist)

/-- The word of operand `k` of a gate: a stable operand reads `sw`, an operand gate reads the
words computed so far `acc`, a missing operand reads `0`. -/
def operandWord (sw : ℕ → ℕ) (acc : List (ℕ × ℕ)) (args : List ℕ) (k : ℕ) : ℕ :=
  coneOperand (N.inputs + N.regs) sw acc args k

/-- The operands of signal `j` (a gate). -/
def gateArgs (j : ℕ) : List ℕ := (N.gates.getD (j - (N.inputs + N.regs)) (.not, [])).2

/-- The word of gate `j` in `L` lanes, from the words `y` of its operands. -/
def gateWord (L j : ℕ) (y : ℕ → ℕ) : ℕ :=
  opLanes L (N.gates.getD (j - (N.inputs + N.regs)) (.not, [])).1 y % 2 ^ L

/-- **The tables of the gates of a cone**, in `L` lanes, from the tables `sw` of the stable signals:
each gate of the list, in order, is added with its table to `acc`. -/
def coneEval (L : ℕ) (sw : ℕ → ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) :=
  coneEvalBy (N.inputs + N.regs) N.gateArgs (N.gateWord L) sw

/-- **Closure of a cone**: every gate of the list is a gate of the netlist, and every operand of it
is a stable signal or a gate earlier in the list (`seen`, then the gates before it). -/
def coneClosed : List ℕ → List ℕ → Bool := coneClosedBy (N.inputs + N.regs) N.gateArgs N.signalCount

/-- The signal `j` and the gates of `cone` read only stable signals of `L` (and gates). -/
def readsIn (L cone : List ℕ) (j : ℕ) : Bool := readsInBy (N.inputs + N.regs) N.gateArgs L cone j

/-- **The truth table of signal `j`** over the variables `S`, with the valuation `c`, from the
cone `cone`: the table of a stable signal, or the one `coneEval` computed. -/
def truthTable (S : List ℕ) (c : ℕ → Bool) (cone : List ℕ) (j : ℕ) : ℕ :=
  truthTableBy (N.inputs + N.regs) N.gateArgs N.gateWord S c cone j

variable {N}

/-- A gate's value is its operation on its operands' values, in a well-formed netlist. -/
private theorem getD_signals_gate (hN : N.WellFormed = true) (u : BitString N.inputs)
    (x : BitString N.regs) {i : ℕ} (hi : i < N.gates.length) :
    (N.signals u x).getD (N.inputs + N.regs + i) false =
      interpretation N.gates[i].1 fun k =>
        N.gates[i].2[k.val]?.elim false ((N.signals u x).getD · false) := by
  have hcode : Cslib.Circuits.Program.IsCodeFrom signature
      (List.ofFn u ++ List.ofFn x).length 0 N.gates := by
    have := hN
    simp only [WellFormed, Bool.and_eq_true] at this
    simpa using (Cslib.Circuits.codeCheck_eq_true_iff).1 this.1
  have := Cslib.Circuits.getD_evalCode interpretation false (List.ofFn u ++ List.ofFn x) hcode
    (j := i) (List.getElem?_eq_getElem hi)
  simpa [signals] using this

/-- A stable signal's value is the input or the state bit. -/
private theorem getD_signals_stable (u : BitString N.inputs) (x : BitString N.regs) {k : ℕ}
    (hk : k < N.inputs + N.regs) :
    (N.signals u x).getD k false = (List.ofFn u ++ List.ofFn x).getD k false :=
  Cslib.Circuits.getD_evalCode_of_lt _ _ _ _ (by simpa using hk)

/-- **The truth table of a signal**: for a well-formed netlist and a closed cone, bit `a` of the
table of a stable signal or of a gate of the cone is the signal's value in the cycle whose stable
signals are `stableAssign S c a`. -/
theorem testBit_truthTable (hN : N.WellFormed = true) (S : List ℕ) (c : ℕ → Bool)
    {cone : List ℕ} (hc : N.coneClosed [] cone = true) {j : ℕ}
    (hj : j < N.inputs + N.regs ∨ j ∈ cone) {a : ℕ} (ha : a < 2 ^ S.length) :
    (N.truthTable S c cone j).testBit a = (N.signals (fun i : Fin N.inputs => stableAssign S c a i)
      (fun r : Fin N.regs => stableAssign S c a (N.inputs + r))).getD j false := by
  set u : BitString N.inputs := fun i => stableAssign S c a i
  set x : BitString N.regs := fun r => stableAssign S c a (N.inputs + r)
  rw [truthTable]
  refine testBit_truthTableBy (st := N.inputs + N.regs) (args := N.gateArgs) (ops := N.gateWord)
    (n := N.signalCount) (S := S) (c := c) (a := a) (val := fun j => (N.signals u x).getD j false)
    (fun k hk => ?_) (fun g hg hgn y hy => ?_) hc hj
  · rw [getD_signals_stable u x hk]
    exact testBit_stableWord_ofFn S c ha hk
  · have hi : g - (N.inputs + N.regs) < N.gates.length := by
      simp only [signalCount] at hgn; omega
    have hval := getD_signals_gate hN u x hi
    rw [Nat.add_sub_cancel' hg] at hval
    have hgg : N.gates.getD (g - (N.inputs + N.regs)) (.not, []) =
        N.gates[g - (N.inputs + N.regs)] := List.getD_eq_getElem _ _ hi
    simp only [gateWord, hgg, Nat.testBit_mod_two_pow, decide_eq_true ha, Bool.true_and,
      testBit_opLanes ha, hval]
    congr 1
    funext k
    have hk := hy k
    rw [show N.gateArgs g = N.gates[g - (N.inputs + N.regs)].2 by rw [gateArgs, hgg]] at hk
    exact hk

/-- **The table depends on the valuation only on what the cone reads**: if the cone reads only
stable signals of `L`, and `c` and `c'` agree on the signals of `L` outside the variables `S`, the
tables are equal. -/
theorem truthTable_congr {S L : List ℕ} {c c' : ℕ → Bool} {cone : List ℕ} {j : ℕ}
    (hr : N.readsIn L cone j = true) (hc : ∀ k ∈ L, k ∉ S → c k = c' k) :
    N.truthTable S c cone j = N.truthTable S c' cone j :=
  truthTableBy_congr (st := N.inputs + N.regs) (args := N.gateArgs) hr hc

/-! ### Example: a table does not depend on the stable signals the cone does not read -/

/-- Three inputs and one gate `x₀ ⊕ x₁` (signal `3`); input `2` is not read. -/
private def xorOf01 : Netlist := ⟨3, [], [(.xor, [0, 1])]⟩

private example : xorOf01.coneClosed [] [3] = true ∧ xorOf01.readsIn [0, 1] [3] 3 = true ∧
    xorOf01.truthTable [0, 1] (fun _ => false) [3] 3 =
      xorOf01.truthTable [0, 1] (fun _ => true) [3] 3 := by
  decide +kernel

end Cslib.Digital.Netlist
