/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.PrefixBalance

/-!
# Heavy-path dyadic decomposition and complete binary tree evaluation

Formalizes the `T₂` unary Boolean function monoid (`t2Id`, `t2Comp`, `t2Const`), dyadic indexing
and big-endian paths (`dyadicK`, `natBitsBE`), heavy-path decomposition (`ChainItem`,
`heavyChain`, `foldr_t2Comp_heavyChain`, `heavyChain_intervals`, `heavyChain_dyadic_spec`), and
recursive dyadic embedding into a complete binary tree of height `4 * Nat.log 2 |F| + 2`
(`TreeTag`, `evalTreeB`, `recEmbed`, `recEmbed_uniq`, `evalTreeB_recEmbed_eq_eval`).
-/

public section

namespace Cslib.Circuits.Boolean.UniformNCFormulaBalance

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-! ### The `T₂` monoid of unary Boolean functions -/

/-- The 4-element monoid `T₂ = Bool → Bool` encoded as `(f false, f true)`. -/
@[expose] def t2Id : Bool × Bool := (false, true)

/-- Associative composition `(g ∘ f)(b) = g (f b)` in `T₂`. -/
@[expose] def t2Comp (g f : Bool × Bool) : Bool × Bool :=
  (if f.1 then g.2 else g.1, if f.2 then g.2 else g.1)

/-- Associativity of `T₂` composition. -/
@[simp] theorem t2Comp_assoc (h g f : Bool × Bool) :
    t2Comp (t2Comp h g) f = t2Comp h (t2Comp g f) := by
  revert h g f; decide

/-- Left identity law for `t2Id` under `t2Comp`. -/
@[simp] theorem t2Comp_id_left (f : Bool × Bool) : t2Comp t2Id f = f := by
  revert f; decide

/-- Right identity law for `t2Id` under `t2Comp`. -/
@[simp] theorem t2Comp_id_right (f : Bool × Bool) : t2Comp f t2Id = f := by
  revert f; decide

/-- Constant unary function `fun _ => c` in `T₂`. -/
@[expose] def t2Const (c : Bool) : Bool × Bool := (c, c)

/-- Composition on a constant `T₂` element `t2Const c`. -/
@[simp] theorem t2Comp_const (g : Bool × Bool) (c : Bool) :
    t2Comp g (t2Const c) = t2Const (if c then g.2 else g.1) := by
  cases c <;> rfl

/-! ### Dyadic interval indexing and big-endian bitstrings -/

/-- Canonical dyadic interval index `⌈2 * a / 2 ^ q⌉` for heavy-path placement. -/
@[expose] def dyadicK (a q : ℕ) : ℕ := (2 * a + 2 ^ q - 1) / 2 ^ q

private theorem dyadicK_interval {a span q : ℕ} (hlen : 2 ^ q ≤ span) :
    2 * a ≤ dyadicK a q * 2 ^ q ∧ (dyadicK a q + 1) * 2 ^ q ≤ 2 * (a + span) := by
  have hdiv := Nat.div_add_mod (2 * a + 2 ^ q - 1) (2 ^ q)
  have hmod := Nat.mod_lt (2 * a + 2 ^ q - 1) (Nat.two_pow_pos q)
  have : dyadicK a q * 2 ^ q = 2 ^ q * ((2 * a + 2 ^ q - 1) / 2 ^ q) := mul_comm _ _
  have : (dyadicK a q + 1) * 2 ^ q = dyadicK a q * 2 ^ q + 2 ^ q := by ring
  omega

/-- Extract the big-endian bitstring of length `len` representing `k < 2 ^ len`. -/
@[expose] def natBitsBE (len k : ℕ) : List Bool :=
  (List.range len).map fun t => k.testBit (len - 1 - t)

/-- `natBitsBE` of length `0` is empty. -/
@[simp] theorem natBitsBE_zero (k : ℕ) : natBitsBE 0 k = [] := rfl

/-- Length of `natBitsBE len k` equals `len`. -/
@[simp] theorem length_natBitsBE (len k : ℕ) : (natBitsBE len k).length = len := by
  simp [natBitsBE]

/-- Element `t` of `natBitsBE len k` is bit `len - 1 - t` of `k`. -/
theorem natBitsBE_getElem (len k t : ℕ) (ht : t < len) :
    (natBitsBE len k)[t]'(by rw [length_natBitsBE]; exact ht) = k.testBit (len - 1 - t) := by
  simp [natBitsBE]

/-- Peeling the most-significant bit from `natBitsBE (len + 1) k`. -/
private theorem natBitsBE_succ_cons (len k : ℕ) :
    natBitsBE (len + 1) k = k.testBit len :: natBitsBE len (k % 2 ^ len) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  cases i with
  | zero => simp [natBitsBE]
  | succ i =>
    have hi' : i < len := by simp only [length_natBitsBE] at hi; omega
    simp only [natBitsBE, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
    rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
    congr 1; omega

/-- Appending the least-significant bit `b` to `natBitsBE d q` encodes `2 * q + b.toNat`. -/
theorem natBitsBE_succ_append (d q : ℕ) (b : Bool) :
    natBitsBE (d + 1) (2 * q + b.toNat) = natBitsBE d q ++ [b] := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi_lt : i < d + 1 := by simpa only [length_natBitsBE] using hi
  rw [natBitsBE_getElem (d + 1) (2 * q + b.toNat) i hi_lt]
  by_cases hlast : i < d
  · rw [List.getElem_append_left (by rw [length_natBitsBE]; exact hlast),
      natBitsBE_getElem d q i hlast, show d + 1 - 1 - i = (d - 1 - i) + 1 by omega]
    have hdiv : (2 * q + b.toNat) / 2 = q := by cases b <;> dsimp [Bool.toNat] <;> omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
  · have hieq : i = d := by omega
    rw [List.getElem_append_right (by rw [length_natBitsBE]; omega), List.getElem_singleton,
      hieq, show d + 1 - 1 - d = 0 by omega]
    cases b <;> simp

private def bitsBEVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat * 2 ^ bs.length + bitsBEVal bs

private theorem bitsBEVal_lt (p : List Bool) : bitsBEVal p < 2 ^ p.length := by
  induction p with
  | nil => simp [bitsBEVal]
  | cons b bs ih =>
    simp only [bitsBEVal, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private theorem bitsBEVal_append (p q : List Bool) :
    bitsBEVal (p ++ q) = bitsBEVal p * 2 ^ q.length + bitsBEVal q := by
  induction p with
  | nil => simp [bitsBEVal]
  | cons b bs ih =>
    simp only [List.cons_append, bitsBEVal, List.length_append, ih, pow_add]
    ring

private theorem bitsBEVal_natBitsBE (len k : ℕ) (hk : k < 2 ^ len) :
    bitsBEVal (natBitsBE len k) = k := by
  induction len generalizing k with
  | zero =>
    obtain rfl : k = 0 := by simpa using hk
    rfl
  | succ len ih =>
    rw [natBitsBE_succ_cons, bitsBEVal, length_natBitsBE,
      ih (k % 2 ^ len) (Nat.mod_lt _ (Nat.two_pow_pos len))]
    have hdiv : k / 2 ^ len < 2 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos len)).mpr (by simpa only [pow_succ'] using hk)
    have hbit : (k.testBit len).toNat = k / 2 ^ len := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      generalize k / 2 ^ len = q at hdiv ⊢
      rcases show q = 0 ∨ q = 1 by omega with rfl | rfl <;> simp
    rw [hbit, mul_comm, Nat.div_add_mod]

private theorem dyadic_prefix_interval {H l1 l2 a1 a2 : ℕ}
    (hl1 : l1 ≤ H) (hl2 : l2 ≤ H) (ha1 : a1 < 2 ^ l1) (ha2 : a2 < 2 ^ l2)
    (hp : natBitsBE l1 a1 <+: natBitsBE l2 a2) :
    a1 * 2 ^ (H - l1) ≤ a2 * 2 ^ (H - l2) ∧
    (a2 + 1) * 2 ^ (H - l2) ≤ (a1 + 1) * 2 ^ (H - l1) := by
  obtain ⟨suf, hsuf⟩ := hp
  have hlen := congrArg List.length hsuf
  simp only [List.length_append, length_natBitsBE] at hlen
  have hval := congrArg bitsBEVal hsuf
  rw [bitsBEVal_append, bitsBEVal_natBitsBE l1 a1 ha1, bitsBEVal_natBitsBE l2 a2 ha2] at hval
  have hpow : 2 ^ suf.length * 2 ^ (H - l2) = 2 ^ (H - l1) := by rw [← pow_add]; congr 1; omega
  have hsuf_lt := bitsBEVal_lt suf
  rw [← hval]
  refine ⟨by rw [← hpow, ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _), ?_⟩
  have : (a1 + 1) * 2 ^ (H - l1) = (a1 * 2 ^ suf.length + 2 ^ suf.length) * 2 ^ (H - l2) := by
    rw [← hpow]; ring
  rw [this]; exact Nat.mul_le_mul_right _ (by omega)

private theorem dyadic_disjoint_of_interval_lt {H len1 len2 k1 k2 : ℕ}
    (h1 : len1 ≤ H) (h2 : len2 ≤ H) (hk1 : k1 < 2 ^ len1) (hk2 : k2 < 2 ^ len2)
    (hsep : (k1 + 1) * 2 ^ (H - len1) ≤ k2 * 2 ^ (H - len2)) :
    ¬ (natBitsBE len1 k1 <+: natBitsBE len2 k2) ∧
    ¬ (natBitsBE len2 k2 <+: natBitsBE len1 k1) := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have ⟨_, hhi⟩ := dyadic_prefix_interval h1 h2 hk1 hk2 hp
    have := Nat.mul_lt_mul_of_pos_right (Nat.lt_add_one k2) (Nat.two_pow_pos (H - len2))
    omega
  · have ⟨hlo, _⟩ := dyadic_prefix_interval h2 h1 hk2 hk1 hp
    have := Nat.mul_lt_mul_of_pos_right (Nat.lt_add_one k1) (Nat.two_pow_pos (H - len1))
    omega

/-! ### Heavy-path chain decomposition -/

/-- An item along a heavy path of a De Morgan formula, recording a leaf value, negation, or binary
gate together with its token offset `a` and (for binary gates) its light child formula. -/
inductive ChainItem (arity : ℕ) where
  | leaf (val : Bool) (a : ℕ)
  | not (a : ℕ)
  | bin (isOr : Bool) (a : ℕ) (light : Formula Boolean.signature arity)

/-- Heavy-path chain decomposition of `F` under assignment `v`, starting at offset `a`. -/
@[expose] def heavyChain {arity : ℕ} (v : BitString arity) :
    (F : Formula Boolean.signature arity) → ℕ → List (ChainItem arity)
  | .input i, a => [.leaf (v i) a]
  | .gate (.const b) _, a => [.leaf b a]
  | .gate .not args, a => .not a :: heavyChain v (args 0) (a + 1)
  | .gate .and args, a =>
      if (args 1).tokens.length ≤ (args 0).tokens.length then
        .bin false a (args 1) :: heavyChain v (args 0) (a + 1 + (args 1).tokens.length)
      else
        .bin false a (args 0) :: heavyChain v (args 1) (a + 1 + (args 0).tokens.length)
  | .gate .or args, a =>
      if (args 1).tokens.length ≤ (args 0).tokens.length then
        .bin true a (args 1) :: heavyChain v (args 0) (a + 1 + (args 1).tokens.length)
      else
        .bin true a (args 0) :: heavyChain v (args 1) (a + 1 + (args 0).tokens.length)

/-- Action of a single `ChainItem` in the 4-element monoid `T₂`. -/
@[expose, simp] def chainItemT2 {arity : ℕ} (v : BitString arity) :
    ChainItem arity → Bool × Bool
  | .leaf b _ => t2Const b
  | .not _ => (true, false)
  | .bin false _ light => (false, light.eval Boolean.interpretation v)
  | .bin true _ light => (light.eval Boolean.interpretation v, true)

/-- Heavy-path step equation for a unified binary gate `binGate isOr f0 f1`. -/
theorem heavyChain_binGate {arity : ℕ} (v : BitString arity) (isOr : Bool)
    (f0 f1 : Formula Boolean.signature arity) (a : ℕ) :
    heavyChain v (binGate isOr f0 f1) a =
      if f1.tokens.length ≤ f0.tokens.length then
        .bin isOr a f1 :: heavyChain v f0 (a + 1 + f1.tokens.length)
      else
        .bin isOr a f0 :: heavyChain v f1 (a + 1 + f0.tokens.length) := by
  cases isOr <;> rfl

/-- Folding `t2Comp` along `heavyChain` evaluates `F` identically to `t2Const (F.eval v)`. -/
theorem foldr_t2Comp_heavyChain {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) (a : ℕ) :
    (heavyChain v F a).foldr (fun item acc => t2Comp (chainItemT2 v item) acc) t2Id =
      t2Const (F.eval Boolean.interpretation v) := by
  induction F generalizing a with
  | input i => simp [heavyChain, Formula.eval]
  | gate op args ih =>
    cases op with
    | const b => simp [heavyChain, Formula.eval, Boolean.interpretation]
    | not =>
      simp only [heavyChain, List.foldr_cons]
      rw [ih 0]
      simp only [chainItemT2, t2Comp_const, Formula.eval, Boolean.interpretation]
      cases (args 0).eval Boolean.interpretation v <;> rfl
    | and | or =>
      simp only [heavyChain]
      split_ifs <;>
        (simp only [List.foldr_cons]; first | rw [ih 0] | rw [ih 1]
         simp only [chainItemT2, t2Comp_const, Formula.eval, Boolean.interpretation]
         cases (args 0).eval Boolean.interpretation v <;>
           cases (args 1).eval Boolean.interpretation v <;> rfl)

/-- Dyadic scale exponent `q` of a `ChainItem`: `0` for leaves and `.not`, and
`Nat.log 2 light.tokens.length` for binary gates. -/
@[expose, simp] def chainItemQ {arity : ℕ} : ChainItem arity → ℕ
  | .leaf _ _ => 0
  | .not _ => 0
  | .bin _ _ light => Nat.log 2 light.tokens.length

/-- Starting token offset `a` associated with a `ChainItem`. -/
@[expose, simp] def chainItemA {arity : ℕ} : ChainItem arity → ℕ
  | .leaf _ a => a
  | .not a => a
  | .bin _ a _ => a

/-- Token span covered by a `ChainItem` along its heavy chain. -/
@[expose, simp] def chainItemSpan {arity : ℕ} : ChainItem arity → ℕ
  | .leaf _ _ => 1
  | .not _ => 1
  | .bin _ _ light => 1 + light.tokens.length

private theorem chainItem_pow_le_span {arity : ℕ} (item : ChainItem arity) :
    2 ^ chainItemQ item ≤ chainItemSpan item := by
  cases item with
  | leaf _ _ | not _ => simp
  | bin _ _ light =>
    have hle := Nat.pow_log_le_self 2 (FormulaValue.formula_tokens_pos light).ne'
    simp only [chainItemQ, chainItemSpan]; omega

/-- Bundled interval invariant for `heavyChain_intervals`. -/
private def ChainIntervalsOK {arity : ℕ} (a totalLen : ℕ) (ch : List (ChainItem arity)) : Prop :=
  (∀ x ∈ ch, a ≤ chainItemA x ∧ chainItemA x + chainItemSpan x ≤ a + totalLen) ∧
  (ch.Pairwise fun x y => chainItemA x + chainItemSpan x ≤ chainItemA y) ∧
  (∀ item ∈ ch, ∀ isOr a' light, item = .bin isOr a' light → 2 * light.tokens.length < totalLen)

private theorem chainIntervalsOK_cons {arity : ℕ} {a totalLen restLen : ℕ}
    {head : ChainItem arity} {rest : List (ChainItem arity)}
    (hheadA : chainItemA head = a) (hlen : totalLen = chainItemSpan head + restLen)
    (hheadLight : ∀ isOr a' light, head = .bin isOr a' light → 2 * light.tokens.length < totalLen)
    (hrest : ChainIntervalsOK (a + chainItemSpan head) restLen rest) :
    ChainIntervalsOK a totalLen (head :: rest) := by
  obtain ⟨hb, ho, hl⟩ := hrest
  refine ⟨List.forall_mem_cons.mpr ⟨by omega, fun x hx => by have := hb x hx; omega⟩,
    List.pairwise_cons.mpr ⟨fun x hx => by have := (hb x hx).1; omega, ho⟩,
    List.forall_mem_cons.mpr ⟨hheadLight, fun x hx isOr a' light heq => by
      have := hl x hx isOr a' light heq; omega⟩⟩

/-- Ordered subinterval invariant of `heavyChain v F a`: item spans
`[chainItemA item, chainItemA item + chainItemSpan item)` are ordered and pairwise disjoint inside
`[a, a + F.tokens.length)`, and every binary light child satisfies
`2 * light.tokens.length < F.tokens.length`. -/
theorem heavyChain_intervals {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) (a : ℕ) :
    (∀ i, (hi : i < (heavyChain v F a).length) →
      a ≤ chainItemA ((heavyChain v F a)[i]'hi) ∧
      chainItemA ((heavyChain v F a)[i]'hi) + chainItemSpan ((heavyChain v F a)[i]'hi) ≤
        a + F.tokens.length) ∧
    (∀ i j, (hi : i < (heavyChain v F a).length) → (hj : j < (heavyChain v F a).length) → i < j →
      chainItemA ((heavyChain v F a)[i]'hi) + chainItemSpan ((heavyChain v F a)[i]'hi) ≤
        chainItemA ((heavyChain v F a)[j]'hj)) ∧
    (∀ item ∈ heavyChain v F a, ∀ isOr a' light, item = .bin isOr a' light →
      2 * light.tokens.length < F.tokens.length) := by
  suffices h : ChainIntervalsOK a F.tokens.length (heavyChain v F a) from
    ⟨fun i hi => h.1 _ (List.getElem_mem hi), List.pairwise_iff_getElem.mp h.2.1, h.2.2⟩
  have hleaf (b : Bool) (a : ℕ) : ChainIntervalsOK (arity := arity) a 1 [.leaf b a] :=
    ⟨by simp, by simp, fun _ hm _ _ _ h => by
      simp only [List.mem_singleton] at hm; subst hm; cases h⟩
  induction F generalizing a with
  | input i => exact hleaf (v i) a
  | gate op args ih =>
    cases op with
    | const b => exact hleaf b a
    | not =>
      exact chainIntervalsOK_cons rfl (by simp [Formula.tokens]; omega)
        (fun _ _ _ h => by cases h) (ih 0 (a + 1))
    | and | or =>
      have hlen : (Formula.gate _ args).tokens.length =
          1 + (args 0).tokens.length + (args 1).tokens.length := by
        simp [Formula.tokens]; omega
      have hstep (isOr : Bool) (hi hj : Fin 2)
          (hle : (args hj).tokens.length ≤ (args hi).tokens.length)
          (hsum : 1 + (args 0).tokens.length + (args 1).tokens.length =
            1 + (args hi).tokens.length + (args hj).tokens.length) :
          ChainIntervalsOK a (1 + (args 0).tokens.length + (args 1).tokens.length)
            (.bin isOr a (args hj) :: heavyChain v (args hi) (a + 1 + (args hj).tokens.length)) :=
        chainIntervalsOK_cons (restLen := (args hi).tokens.length) rfl
          (by simp only [chainItemSpan]; omega) (fun _ _ _ h => by cases h; omega)
          (by simpa only [chainItemSpan, Nat.add_assoc] using
            ih hi (a + 1 + (args hj).tokens.length))
      rw [hlen]; simp only [heavyChain]
      split_ifs with hle
      · exact hstep _ 0 1 hle rfl
      · exact hstep _ 1 0 (by omega) (by omega)

private theorem heavyChain_q_le {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) {item : ChainItem arity}
    (hmem : item ∈ heavyChain v F 0) : chainItemQ item ≤ Nat.log 2 F.tokens.length := by
  cases item with
  | leaf _ _ | not _ => exact Nat.zero_le _
  | bin isOr a' light =>
    have hlt := (heavyChain_intervals v F 0).2.2 _ hmem isOr a' light rfl
    exact Nat.log_mono_right (by omega)

/-! ### Complete binary tree evaluation and dyadic fold -/

/-- Node tag in the fixed complete binary evaluation tree `B`. -/
inductive TreeTag where
  | none
  | const0
  | const1
  | not
  | andLeft
  | orLeft
  deriving @[expose] DecidableEq

/-- Bottom-up `T₂` evaluation of a subtree of remaining height `rem` rooted at path `p`, given
`tag : List Bool → TreeTag`. At leaves (`rem = 0`) children are unused; at internal nodes
(`rem + 1`), untagged nodes compose left child ∘ right child (`t2Comp`), while `.andLeft`/`.orLeft`
read bit 0 of the left child `p ++ [false]`. -/
@[expose] def evalTreeB (tag : List Bool → TreeTag) :
    (rem : ℕ) → List Bool → Bool × Bool
  | 0, p =>
      match tag p with
      | .const0 => t2Const false
      | .const1 => t2Const true
      | .not => (true, false)
      | _ => t2Id
  | rem + 1, p =>
      let L := evalTreeB tag rem (p ++ [false])
      let R := evalTreeB tag rem (p ++ [true])
      match tag p with
      | .none => t2Comp L R
      | .const0 => t2Const false
      | .const1 => t2Const true
      | .not => (true, false)
      | .andLeft => (false, L.1)
      | .orLeft => (L.1, true)

/-- If no node in the subtree rooted at `p` (of height `rem`) carries a non-`.none` tag, then
`evalTreeB` evaluates that subtree to `t2Id`. -/
theorem evalTreeB_eq_id_of_none (tag : List Bool → TreeTag) (rem : ℕ) (p : List Bool)
    (h : ∀ q, q.length ≤ rem → tag (p ++ q) = .none) :
    evalTreeB tag rem p = t2Id := by
  induction rem generalizing p with
  | zero =>
    have h0 := h [] (Nat.zero_le 0)
    simp only [List.append_nil] at h0
    simp [evalTreeB, h0]
  | succ rem ih =>
    have h0 := h [] (Nat.zero_le _)
    simp only [List.append_nil] at h0
    have hchild (b : Bool) : evalTreeB tag rem (p ++ [b]) = t2Id :=
      ih (p ++ [b]) fun q hq => by rw [List.append_assoc]; exact h (b :: q) (by simp; omega)
    simp [evalTreeB, h0, hchild false, hchild true]

/-- Typed dyadic-interval entry `(len, k, val)` for `evalTreeB_dyadic_fold`. -/
private structure DyadicItem where
  len : ℕ
  k : ℕ
  val : Bool × Bool

private def DyadicItem.lo (H : ℕ) (it : DyadicItem) : ℕ := it.k * 2 ^ (H - it.len)
private def DyadicItem.hi (H : ℕ) (it : DyadicItem) : ℕ := (it.k + 1) * 2 ^ (H - it.len)

private def DyadicItem.relPath (prefixLen : ℕ) (it : DyadicItem) : List Bool :=
  natBitsBE (it.len - prefixLen) (it.k % 2 ^ (it.len - prefixLen))

private def DyadicItem.InBox (H prefixLen prefixK : ℕ) (it : DyadicItem) : Prop :=
  prefixLen ≤ it.len ∧ it.len ≤ H ∧ it.k < 2 ^ it.len ∧
  prefixK * 2 ^ (H - prefixLen) ≤ it.lo H ∧ it.hi H ≤ (prefixK + 1) * 2 ^ (H - prefixLen)

private def DyadicOrdered (H : ℕ) (items : List DyadicItem) : Prop :=
  items.Pairwise fun x y => x.hi H ≤ y.lo H

private theorem dyadic_singleton_of_root {H prefixLen prefixK : ℕ}
    {items : List DyadicItem} {it : DyadicItem}
    (hit_mem : it ∈ items) (hit_len : it.len = prefixLen)
    (hmem : ∀ x ∈ items, x.InBox H prefixLen prefixK) (hord : DyadicOrdered H items) :
    items = [it] := by
  have h1 := hmem it hit_mem
  have hpos0 := Nat.two_pow_pos (H - prefixLen)
  have hk : it.k = prefixK := by
    have := Nat.le_of_mul_le_mul_right (by simpa [DyadicItem.lo, hit_len] using h1.2.2.2.1) hpos0
    have := Nat.le_of_mul_le_mul_right (by simpa [DyadicItem.hi, hit_len] using h1.2.2.2.2) hpos0
    omega
  have hsep_absurd (x : DyadicItem) (hx : x ∈ items) (h : it.hi H ≤ x.lo H ∨ x.hi H ≤ it.lo H) :
      False := by
    have hb := hmem x hx
    have := Nat.mul_lt_mul_of_pos_right (Nat.lt_add_one x.k) (Nat.two_pow_pos (H - x.len))
    dsimp only [DyadicItem.InBox, DyadicItem.hi, DyadicItem.lo] at h hb ⊢
    rw [hit_len, hk] at h; omega
  cases items with
  | nil => cases hit_mem
  | cons a as =>
    rw [List.mem_cons] at hit_mem
    rw [DyadicOrdered, List.pairwise_cons] at hord
    rcases hit_mem with rfl | hmem_as
    · cases as with
      | nil => rfl
      | cons b _ =>
        exact (hsep_absurd b (List.mem_cons_of_mem _ List.mem_cons_self)
          (Or.inl (hord.1 b List.mem_cons_self))).elim
    · exact (hsep_absurd a List.mem_cons_self (Or.inr (hord.1 it hmem_as))).elim

private theorem dyadic_item_split {H prefixLen prefixK d : ℕ}
    {it : DyadicItem} (hd : H - prefixLen = d + 1) (hgt : prefixLen + 1 ≤ it.len)
    (hbox : it.InBox H prefixLen prefixK) :
    let isL := decide (it.hi H ≤ (2 * prefixK + 1) * 2 ^ d)
    it.InBox H (prefixLen + 1) (2 * prefixK + (!isL).toNat) ∧
    it.relPath prefixLen = (!isL) :: it.relPath (prefixLen + 1) := by
  intro isL
  obtain ⟨_, hleH, hklt, hlo, hhi⟩ := hbox
  set s := it.len - (prefixLen + 1)
  set q := it.k / 2 ^ s
  have hdiv_d : 2 ^ s * 2 ^ (H - it.len) = 2 ^ d := by rw [← pow_add]; congr 1; omega
  have hmul (x : ℕ) : x * 2 ^ s * 2 ^ (H - it.len) = x * 2 ^ d := by rw [mul_assoc, hdiv_d]
  have hpow_d : 2 ^ (H - prefixLen) = 2 * 2 ^ d := by rw [hd, pow_succ']
  have hpos_it := Nat.two_pow_pos (H - it.len)
  have hlo_k : 2 * prefixK * 2 ^ s ≤ it.k := Nat.le_of_mul_le_mul_right
    (by rw [hmul]; rw [hpow_d, ← mul_assoc, mul_comm prefixK 2] at hlo; exact hlo) hpos_it
  have hhi_k : it.k + 1 ≤ (2 * prefixK + 2) * 2 ^ s := Nat.le_of_mul_le_mul_right (by
      rw [hmul]
      rw [hpow_d, ← mul_assoc, show (prefixK + 1) * 2 = 2 * prefixK + 2 by omega] at hhi
      exact hhi) hpos_it
  have hq_lo : 2 * prefixK ≤ q := (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr hlo_k
  have hq_hi : q < 2 * prefixK + 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr (by omega)
  have hq_lo_H : q * 2 ^ d ≤ it.lo H := hmul q ▸ Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hq_hi_H : it.hi H ≤ (q + 1) * 2 ^ d := hmul (q + 1) ▸ Nat.mul_le_mul_right _ (by
    have hdm : 2 ^ s * q + it.k % 2 ^ s = it.k := Nat.div_add_mod it.k (2 ^ s)
    have := Nat.mod_lt it.k (Nat.two_pow_pos s)
    have : (q + 1) * 2 ^ s = 2 ^ s * q + 2 ^ s := by ring
    omega)
  have hlt_it : it.lo H < it.hi H := Nat.mul_lt_mul_of_pos_right (Nat.lt_add_one it.k) hpos_it
  have hrel : it.relPath prefixLen =
      (it.k % 2 ^ (s + 1)).testBit s :: it.relPath (prefixLen + 1) := by
    simp only [DyadicItem.relPath, show it.len - prefixLen = s + 1 by omega, natBitsBE_succ_cons]
    congr 2
    exact Nat.mod_mod_of_dvd it.k (pow_dvd_pow 2 (Nat.le_succ s))
  have htb : (it.k % 2 ^ (s + 1)).testBit s = decide (q % 2 = 1) := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_succ_self s), Bool.true_and,
      Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [q, h]
  have hcase : q = 2 * prefixK + (!isL).toNat ∧ (it.k % 2 ^ (s + 1)).testBit s = !isL := by
    rcases show q = 2 * prefixK ∨ q = 2 * prefixK + 1 by omega with hq | hq
    · have hL : isL = true := by simp [isL, hq ▸ hq_hi_H]
      exact ⟨by simp [hq, hL], by simp [htb, hq, hL]⟩
    · have hR : isL = false := by
        have := hq ▸ hq_lo_H
        simp only [isL, decide_eq_false_iff_not]
        omega
      exact ⟨by simp [hq, hR], by simp [htb, hq, hR]⟩
  have hd_sub : H - (prefixLen + 1) = d := by omega
  exact ⟨⟨hgt, hleH, hklt, hd_sub ▸ hcase.1 ▸ hq_lo_H, hd_sub ▸ hcase.1 ▸ hq_hi_H⟩,
    hcase.2 ▸ hrel⟩

private theorem dyadic_items_partition_ordered {H mid : ℕ}
    (items : List DyadicItem) (hord : DyadicOrdered H items) :
    let isLeft : DyadicItem → Bool := fun it => decide (it.hi H ≤ mid)
    items = items.filter isLeft ++ items.filter (fun it => !(isLeft it)) := by
  intro isLeft
  induction items with
  | nil => rfl
  | cons a as ih =>
    rw [DyadicOrdered, List.pairwise_cons] at hord
    by_cases ha : isLeft a = true
    · simp only [List.filter_cons, ha, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact congrArg (a :: ·) (ih hord.2)
    · have haf : isLeft a = false := Bool.eq_false_iff.mpr ha
      have hall_f : ∀ x ∈ as, isLeft x = false := fun x hx => by
        have hs := hord.1 x hx
        have hlt : mid < a.hi H := by simpa [isLeft] using haf
        have : x.lo H ≤ x.hi H := Nat.mul_le_mul_right _ (Nat.le_succ _)
        simpa [isLeft] using (show mid < x.hi H by omega)
      rw [List.filter_cons_of_neg (by simp [haf]), List.filter_cons_of_pos (by simp [haf]),
        List.filter_eq_nil_iff.mpr fun x hx => by simp [hall_f x hx],
        List.filter_eq_self.mpr fun x hx => by simp [hall_f x hx], List.nil_append]

private theorem foldr_t2Comp_append (xs ys : List DyadicItem) :
    (xs ++ ys).foldr (fun it acc => t2Comp it.val acc) t2Id =
      t2Comp (xs.foldr (fun it acc => t2Comp it.val acc) t2Id)
        (ys.foldr (fun it acc => t2Comp it.val acc) t2Id) := by
  induction xs with
  | nil => simp
  | cons x xs ihx => simp [ihx]

private theorem evalTreeB_dyadic_root {H rem prefixLen prefixK : ℕ} {tag : List Bool → TreeTag}
    {p₀ : List Bool} {items : List DyadicItem} {it : DyadicItem}
    (hit_mem : it ∈ items) (hit_len : it.len = prefixLen)
    (hmem : ∀ x ∈ items, x.InBox H prefixLen prefixK) (hord : DyadicOrdered H items)
    (heval : ∀ x ∈ items, evalTreeB tag (rem - (x.len - prefixLen)) (p₀ ++ x.relPath prefixLen) =
      x.val) :
    evalTreeB tag rem p₀ = items.foldr (fun x acc => t2Comp x.val acc) t2Id := by
  rw [dyadic_singleton_of_root hit_mem hit_len hmem hord] at heval ⊢
  simpa only [DyadicItem.relPath, hit_len, Nat.sub_self, natBitsBE_zero, List.append_nil,
    Nat.sub_zero, List.foldr_cons, List.foldr_nil, t2Comp_id_right] using
    heval it List.mem_cons_self

/-- **Dyadic interval composition lemma**: if a sorted antichain of dyadic intervals sits below
root `p₀` with `.none` tags everywhere outside their subtrees, then `evalTreeB` at `p₀` computes
the left-to-right `t2Comp` product of all item values. -/
private theorem evalTreeB_dyadic_fold (H : ℕ) (tag : List Bool → TreeTag) :
    ∀ (rem : ℕ) (p₀ : List Bool) (prefixLen prefixK : ℕ) (items : List DyadicItem),
      H - prefixLen ≤ rem → prefixLen ≤ H → prefixK < 2 ^ prefixLen →
      (∀ it ∈ items, it.InBox H prefixLen prefixK) →
      DyadicOrdered H items →
      (∀ it ∈ items, evalTreeB tag (rem - (it.len - prefixLen)) (p₀ ++ it.relPath prefixLen) =
        it.val) →
      (∀ q : List Bool, q.length ≤ rem →
        (∀ it ∈ items, ¬ (it.relPath prefixLen <+: q)) → tag (p₀ ++ q) = .none) →
      evalTreeB tag rem p₀ = items.foldr (fun it acc => t2Comp it.val acc) t2Id := by
  intro rem p₀ prefixLen prefixK items hHrem hplen hpk hmem hord heval hnone
  induction hd : H - prefixLen generalizing rem p₀ prefixLen prefixK items with
  | zero =>
    cases items with
    | nil =>
      exact evalTreeB_eq_id_of_none tag rem p₀ fun q hq => hnone q hq (fun _ h => by cases h)
    | cons it _ =>
      have hbox := hmem it List.mem_cons_self
      exact evalTreeB_dyadic_root List.mem_cons_self
        (by dsimp only [DyadicItem.InBox] at hbox; omega) hmem hord heval
  | succ d ih =>
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0) with ⟨rem', rfl⟩
    by_cases hhere : ∃ it ∈ items, it.len = prefixLen
    · obtain ⟨it, hit_mem, hit_len⟩ := hhere
      exact evalTreeB_dyadic_root hit_mem hit_len hmem hord heval
    · push Not at hhere
      have hgt (it : DyadicItem) (hit : it ∈ items) : prefixLen + 1 ≤ it.len :=
        Nat.lt_of_le_of_ne (hmem it hit).1 (hhere it hit).symm
      have htag0 : tag p₀ = .none := by
        simpa only [List.append_nil] using hnone [] (Nat.zero_le _) fun it hit hp => by
          have hlen := List.IsPrefix.length_le hp
          have h1 := hgt it hit
          simp only [DyadicItem.relPath, length_natBitsBE, List.length_nil] at hlen
          omega
      let mid := (2 * prefixK + 1) * 2 ^ d
      let isLeft : DyadicItem → Bool := fun it => decide (it.hi H ≤ mid)
      have hsplit (it : DyadicItem) (hit : it ∈ items) :=
        dyadic_item_split hd (hgt it hit) (hmem it hit)
      have hchild (b : Bool) :
          evalTreeB tag rem' (p₀ ++ [b]) =
            (items.filter fun it => (!isLeft it) == b).foldr
              (fun it acc => t2Comp it.val acc) t2Id := by
        refine ih rem' (p₀ ++ [b]) (prefixLen + 1) (2 * prefixK + b.toNat)
          (items.filter fun it => (!isLeft it) == b) (by omega) (by omega)
          (by rw [pow_succ']; cases b <;> simp <;> omega) ?_ (hord.sublist List.filter_sublist)
          ?_ ?_ (by omega)
        · intro it hit
          obtain ⟨hit_in, hit_b⟩ := List.mem_filter.mp hit
          simpa only [isLeft, mid, beq_iff_eq.mp hit_b] using (hsplit it hit_in).1
        · intro it hit
          obtain ⟨hit_in, hit_b⟩ := List.mem_filter.mp hit
          have h1 := hgt it hit_in
          have he := heval it hit_in
          rw [(hsplit it hit_in).2, beq_iff_eq.mp hit_b,
            show rem' + 1 - (it.len - prefixLen) = rem' - (it.len - (prefixLen + 1)) by omega] at he
          simpa only [List.append_assoc, List.singleton_append] using he
        · intro q hq hnp
          rw [List.append_assoc]
          refine hnone (b :: q) (by simp only [List.length_cons]; omega) fun it hit hp => ?_
          obtain ⟨hh, ht⟩ := List.cons_prefix_cons.mp ((hsplit it hit).2 ▸ hp)
          exact hnp it (List.mem_filter.mpr ⟨hit, beq_iff_eq.mpr hh⟩) ht
      simp only [evalTreeB, htag0, hchild false, hchild true, beq_false, Bool.not_not, beq_true]
      conv_rhs =>
        rw [dyadic_items_partition_ordered (H := H) (mid := mid) items hord, foldr_t2Comp_append]

/-! ### Recursive heavy-path dyadic embedding `recEmbed` -/

/-- Tag assigned to a single `ChainItem` in the complete binary evaluation tree `B`. -/
@[expose, simp] def chainItemTag {arity : ℕ} : ChainItem arity → TreeTag
  | .leaf false _ => .const0
  | .leaf true _ => .const1
  | .not _ => .not
  | .bin false _ _ => .andLeft
  | .bin true _ _ => .orLeft

/-- Recursive heavy-path dyadic embedding of a De Morgan formula `F` below `basePath`, listing
all `(path, tag)` pairs assigned to nodes of `F`. -/
@[expose] def recEmbed {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) (basePath : List Bool) : List (List Bool × TreeTag) :=
  let r := Nat.log 2 F.tokens.length
  (heavyChain v F 0).attach.flatMap fun ⟨item, hmem⟩ =>
    let q := chainItemQ item
    let k := dyadicK (chainItemA item) q
    let p := basePath ++ natBitsBE (r + 2 - q) k
    match item, hmem with
    | .leaf false _, _ => [(p, .const0)]
    | .leaf true _, _ => [(p, .const1)]
    | .not _, _ => [(p, .not)]
    | .bin false a' light, hmem' =>
        have _ : light.tokens.length < F.tokens.length := by
          have hlt := (heavyChain_intervals v F 0).2.2 _ hmem' false a' light rfl; omega
        (p, .andLeft) :: recEmbed v light (p ++ [false])
    | .bin true a' light, hmem' =>
        have _ : light.tokens.length < F.tokens.length := by
          have hlt := (heavyChain_intervals v F 0).2.2 _ hmem' true a' light rfl; omega
        (p, .orLeft) :: recEmbed v light (p ++ [false])
termination_by F.tokens.length

/-- Membership characterization for `recEmbed v F basePath`. -/
theorem mem_recEmbed_iff {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) (basePath : List Bool) (e : List Bool × TreeTag) :
    e ∈ recEmbed v F basePath ↔
      ∃ item ∈ heavyChain v F 0,
        let p := basePath ++ natBitsBE (Nat.log 2 F.tokens.length + 2 - chainItemQ item)
          (dyadicK (chainItemA item) (chainItemQ item))
        e = (p, chainItemTag item) ∨
          ∃ isOr a' light, item = .bin isOr a' light ∧ e ∈ recEmbed v light (p ++ [false]) := by
  conv_lhs => rw [recEmbed]
  simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
  refine ⟨fun ⟨item, hmem, he⟩ => ⟨item, hmem, ?_⟩, fun ⟨item, hmem, he⟩ => ⟨item, hmem, ?_⟩⟩
  · cases item with
    | leaf b _ => cases b <;> simp only [List.mem_singleton] at he <;> exact Or.inl he
    | not _ => simp only [List.mem_singleton] at he; exact Or.inl he
    | bin isOr a' light =>
      cases isOr <;> simp only [List.mem_cons] at he <;>
        exact he.elim Or.inl (fun hrec => Or.inr ⟨_, a', light, rfl, hrec⟩)
  · cases item with
    | leaf b _ =>
      exact he.elim (fun h => h ▸ by cases b <;> simp) fun ⟨_, _, _, h, _⟩ => by cases h
    | not _ =>
      exact he.elim (fun h => h ▸ by simp) fun ⟨_, _, _, h, _⟩ => by cases h
    | bin isOr _ _ =>
      rcases he with rfl | ⟨_, _, _, h, hrec⟩
      · cases isOr <;> simp
      · cases h; cases isOr <;> exact List.mem_cons_of_mem _ hrec

private theorem recEmbed_prefix {arity : ℕ} (v : BitString arity) :
    ∀ (m : ℕ) (F : Formula Boolean.signature arity) (basePath : List Bool),
      F.tokens.length = m →
      ∀ e ∈ recEmbed v F basePath,
        basePath <+: e.1 ∧ basePath.length < e.1.length ∧
        e.1.length ≤ basePath.length + 4 * Nat.log 2 F.tokens.length + 2 ∧ e.2 ≠ .none := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F basePath hm e he
    obtain ⟨item, hmem, he_item⟩ := (mem_recEmbed_iff v F basePath e).mp he
    set r := Nat.log 2 F.tokens.length
    set q := chainItemQ item
    set p := basePath ++ natBitsBE (r + 2 - q) (dyadicK (chainItemA item) q)
    have hq_le : q ≤ r := heavyChain_q_le v F hmem
    have hp_len : p.length = basePath.length + (r + 2 - q) := by simp [p]
    rcases he_item with rfl | ⟨isOr, a', light, hitem, he_rec⟩
    · refine ⟨List.prefix_append _ _, by simp only [hp_len]; omega, by simp only [hp_len]; omega,
        ?_⟩
      cases item with
      | leaf b _ | bin b _ _ => cases b <;> simp
      | not _ => simp
    · have hlt2 := (heavyChain_intervals v F 0).2.2 _ hmem isOr a' light hitem
      have hq_eq : q = Nat.log 2 light.tokens.length := by simp [q, hitem]
      have hq_lt : q < r := hq_eq ▸ Nat.lt_of_succ_le
        ((Nat.log_mul_base (by decide) (FormulaValue.formula_tokens_pos light).ne').symm.trans_le
          (Nat.log_mono_right (by omega)))
      obtain ⟨hpre, hgt, hle, hne⟩ :=
        ih light.tokens.length (by omega) light (p ++ [false]) rfl e he_rec
      refine ⟨((List.prefix_append _ _).trans (List.prefix_append _ _)).trans hpre, ?_, ?_, hne⟩
      · simp only [List.length_append, List.length_singleton] at hgt; omega
      · simp only [List.length_append, List.length_singleton] at hle
        rw [hq_eq] at hp_len hq_lt; omega

/-- Dyadic-interval placement, separation, and prefix-freeness along `heavyChain v F 0`. -/
theorem heavyChain_dyadic_spec {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) :
    let r := Nat.log 2 F.tokens.length
    let H := r + 2
    let chain := heavyChain v F 0
    (∀ item ∈ chain, chainItemQ item ≤ r ∧
      dyadicK (chainItemA item) (chainItemQ item) < 2 ^ (H - chainItemQ item) ∧
      (dyadicK (chainItemA item) (chainItemQ item) + 1) * 2 ^ chainItemQ item ≤ 2 ^ H) ∧
    (∀ i j, (hi : i < chain.length) → (hj : j < chain.length) → i < j →
      (dyadicK (chainItemA (chain[i]'hi)) (chainItemQ (chain[i]'hi)) + 1) *
          2 ^ chainItemQ (chain[i]'hi) ≤
        dyadicK (chainItemA (chain[j]'hj)) (chainItemQ (chain[j]'hj)) *
          2 ^ chainItemQ (chain[j]'hj)) ∧
    (∀ i j, (hi : i < chain.length) → (hj : j < chain.length) → i ≠ j →
      let b1 := natBitsBE (H - chainItemQ (chain[i]'hi))
        (dyadicK (chainItemA (chain[i]'hi)) (chainItemQ (chain[i]'hi)))
      let b2 := natBitsBE (H - chainItemQ (chain[j]'hj))
        (dyadicK (chainItemA (chain[j]'hj)) (chainItemQ (chain[j]'hj)))
      ¬ (b1 <+: b2) ∧ ¬ (b2 <+: b1)) := by
  intro r H chain
  have h2F : 2 * F.tokens.length ≤ 2 ^ H := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) F.tokens.length
    dsimp only [H, r]
    rw [show Nat.log 2 F.tokens.length + 2 = (Nat.log 2 F.tokens.length + 1) + 1 by omega,
      pow_succ']
    omega
  obtain ⟨hbounds, horder, _⟩ := heavyChain_intervals v F 0
  have hint_of (item : ChainItem arity) :=
    dyadicK_interval (a := chainItemA item) (chainItem_pow_le_span item)
  have hitem (item : ChainItem arity) (hmem : item ∈ chain) : chainItemQ item ≤ r ∧
      dyadicK (chainItemA item) (chainItemQ item) < 2 ^ (H - chainItemQ item) ∧
      (dyadicK (chainItemA item) (chainItemQ item) + 1) * 2 ^ chainItemQ item ≤ 2 ^ H := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hb := hbounds i hi
    have hq := heavyChain_q_le v F hmem
    have hhi : (dyadicK (chainItemA (chain[i]'hi)) (chainItemQ (chain[i]'hi)) + 1) *
        2 ^ chainItemQ (chain[i]'hi) ≤ 2 ^ H := by
      have := (hint_of (chain[i]'hi)).2
      dsimp only [chain] at *
      omega
    have hpow : 2 ^ (H - chainItemQ (chain[i]'hi)) * 2 ^ chainItemQ (chain[i]'hi) = 2 ^ H := by
      rw [← pow_add]
      congr 1
      omega
    have hlt := Nat.le_of_mul_le_mul_right (hpow.symm ▸ hhi) (Nat.two_pow_pos _)
    exact ⟨hq, by omega, hhi⟩
  have hord' (i j : ℕ) (hi : i < chain.length) (hj : j < chain.length) (hij : i < j) := by
    have ho := horder i j hi hj hij
    have h1 := (hint_of (chain[i]'hi)).2
    have h2 := (hint_of (chain[j]'hj)).1
    exact show (dyadicK (chainItemA (chain[i]'hi)) (chainItemQ (chain[i]'hi)) + 1) *
        2 ^ chainItemQ (chain[i]'hi) ≤
      dyadicK (chainItemA (chain[j]'hj)) (chainItemQ (chain[j]'hj)) *
        2 ^ chainItemQ (chain[j]'hj) by dsimp only [chain] at *; omega
  refine ⟨hitem, hord', fun i j hi hj hne => ?_⟩
  have hdisj (a b : ℕ) (ha : a < chain.length) (hb : b < chain.length) (hab : a < b) :=
    dyadic_disjoint_of_interval_lt (H := H) (Nat.sub_le _ _) (Nat.sub_le _ _)
      (hitem _ (List.getElem_mem ha)).2.1 (hitem _ (List.getElem_mem hb)).2.1 (by
        have hqa := (hitem _ (List.getElem_mem ha)).1
        have hqb := (hitem _ (List.getElem_mem hb)).1
        rw [show H - (H - chainItemQ (chain[a]'ha)) = chainItemQ (chain[a]'ha) by omega,
          show H - (H - chainItemQ (chain[b]'hb)) = chainItemQ (chain[b]'hb) by omega]
        exact hord' a b ha hb hab)
  exact (lt_or_gt_of_ne hne).elim (hdisj i j hi hj) fun h => (hdisj j i hj hi h).symm

private abbrev chainItemSeg {arity : ℕ} (r : ℕ) (item : ChainItem arity) : List Bool :=
  natBitsBE (r + 2 - chainItemQ item) (dyadicK (chainItemA item) (chainItemQ item))

private theorem recEmbed_item_prefix {arity : ℕ} {v : BitString arity}
    {item : ChainItem arity} {p₀ : List Bool} {e : List Bool × TreeTag}
    (he : e = (p₀, chainItemTag item) ∨
      ∃ isOr a' light, item = .bin isOr a' light ∧ e ∈ recEmbed v light (p₀ ++ [false])) :
    p₀ <+: e.1 :=
  he.elim (fun h => h ▸ List.prefix_refl _) fun ⟨_, _, light, _, hrec⟩ =>
    (List.prefix_append _ _).trans (recEmbed_prefix v light.tokens.length light _ rfl e hrec).1

private theorem heavyChain_item_eq_of_common_ext {arity : ℕ} {v : BitString arity}
    {F : Formula Boolean.signature arity} {bp path : List Bool} {it1 it2 : ChainItem arity}
    (hm1 : it1 ∈ heavyChain v F 0) (hm2 : it2 ∈ heavyChain v F 0)
    (hp1 : bp ++ chainItemSeg (Nat.log 2 F.tokens.length) it1 <+: path)
    (hp2 : bp ++ chainItemSeg (Nat.log 2 F.tokens.length) it2 <+: path) : it1 = it2 := by
  obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hm1
  obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hm2
  by_contra hne
  have hdisj := (heavyChain_dyadic_spec v F).2.2 i1 i2 hi1 hi2 (fun h => hne (by subst h; rfl))
  exact ((List.prefix_or_prefix_of_prefix hp1 hp2).imp
    (List.prefix_append_right_inj _).mp (List.prefix_append_right_inj _).mp).elim hdisj.1 hdisj.2

/-- Functional tag consistency of `recEmbed`: any two entries in `recEmbed v G bp` with the
same tree path carry the same `TreeTag`. -/
theorem recEmbed_uniq {arity : ℕ} (v : BitString arity)
    (G : Formula Boolean.signature arity) (bp : List Bool)
    (e1 : List Bool × TreeTag) (he1 : e1 ∈ recEmbed v G bp)
    (e2 : List Bool × TreeTag) (he2 : e2 ∈ recEmbed v G bp)
    (hpeq : e1.1 = e2.1) : e1.2 = e2.2 := by
  revert e1 he1 e2 he2 hpeq
  obtain ⟨sz, hsz⟩ : ∃ sz, G.tokens.length = sz := ⟨_, rfl⟩
  revert G bp hsz
  induction sz using Nat.strong_induction_on with
  | ind sz ihu =>
    intro G bp hsz e1 he1 e2 he2 hpeq
    obtain ⟨it1, hm1, h1⟩ := (mem_recEmbed_iff v G bp e1).mp he1
    obtain ⟨it2, hm2, h2⟩ := (mem_recEmbed_iff v G bp e2).mp he2
    obtain rfl : it1 = it2 :=
      heavyChain_item_eq_of_common_ext hm1 hm2 (hpeq ▸ recEmbed_item_prefix h1)
        (recEmbed_item_prefix h2)
    rcases h1 with rfl | ⟨_, _, l1, hb1, hr1⟩ <;> rcases h2 with rfl | ⟨_, _, l2, hb2, hr2⟩
    · rfl
    · have hgt := (recEmbed_prefix v l2.tokens.length l2 _ rfl e2 hr2).2.1
      simp only [← hpeq, List.length_append, List.length_singleton] at hgt
      omega
    · have hgt := (recEmbed_prefix v l1.tokens.length l1 _ rfl e1 hr1).2.1
      simp only [hpeq, List.length_append, List.length_singleton] at hgt
      omega
    · cases hb1.symm.trans hb2
      have hlt := (heavyChain_intervals v G 0).2.2 _ hm1 _ _ l1 hb1
      exact ihu l1.tokens.length (by omega) l1 _ rfl e1 hr1 e2 hr2 hpeq

private theorem recEmbed_light_mem_of_path {arity : ℕ} {v : BitString arity}
    {F : Formula Boolean.signature arity} {basePath q' : List Bool}
    {isOr : Bool} {a' : ℕ} {light : Formula Boolean.signature arity}
    (hmem : ChainItem.bin isOr a' light ∈ heavyChain v F 0)
    {e : List Bool × TreeTag} (he_F : e ∈ recEmbed v F basePath)
    (he_eq : e.1 = basePath ++ chainItemSeg (Nat.log 2 F.tokens.length) (.bin isOr a' light) ++
      [false] ++ q') :
    e ∈ recEmbed v light (basePath ++
      chainItemSeg (Nat.log 2 F.tokens.length) (.bin isOr a' light) ++ [false]) := by
  obtain ⟨item2, hmem2, he2⟩ := (mem_recEmbed_iff v F basePath e).mp he_F
  obtain rfl : item2 = .bin isOr a' light := heavyChain_item_eq_of_common_ext hmem2 hmem
    (recEmbed_item_prefix he2)
    (by rw [he_eq, List.append_assoc]; exact List.prefix_append _ _)
  rcases he2 with rfl | ⟨_, _, _, hbin, he2_rec⟩
  · have := congrArg List.length he_eq
    simp only [List.length_append, List.length_singleton, length_natBitsBE] at this
    omega
  · cases hbin
    exact he2_rec

/-- Canonical total tag function induced by `recEmbed v F basePath`. -/
noncomputable def recEmbedTag {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) (basePath : List Bool) (p : List Bool) : TreeTag :=
  open Classical in
  if h : ∃ t, (p, t) ∈ recEmbed v F basePath then Classical.choose h else .none

/-- `recEmbedTag` agrees with every `(p, t)` entry of `recEmbed`, recovers membership from
non-`.none` values, and assigns `.none` outside `recEmbed`. -/
theorem recEmbedTag_spec {arity : ℕ} (v : BitString arity)
    (F : Formula Boolean.signature arity) (basePath : List Bool) :
    (∀ e ∈ recEmbed v F basePath, recEmbedTag v F basePath e.1 = e.2) ∧
    (∀ p t, t ≠ .none → recEmbedTag v F basePath p = t → (p, t) ∈ recEmbed v F basePath) ∧
    (∀ p, (∀ e ∈ recEmbed v F basePath, e.1 ≠ p) → recEmbedTag v F basePath p = .none) := by
  classical
  refine ⟨fun e he => ?_, fun p t hne hft => ?_,
    fun p hno => by simp [recEmbedTag, show ¬ ∃ t, (p, t) ∈ recEmbed v F basePath from
      fun ⟨t, ht⟩ => hno (p, t) ht rfl]⟩
  · have hex : ∃ t, (e.1, t) ∈ recEmbed v F basePath := ⟨e.2, he⟩
    simp only [recEmbedTag, hex, ↓reduceDIte]
    exact recEmbed_uniq v F basePath _ (Classical.choose_spec hex) e he rfl
  · by_cases hex : ∃ t', (p, t') ∈ recEmbed v F basePath
    · simp only [recEmbedTag, hex, ↓reduceDIte] at hft
      exact hft ▸ Classical.choose_spec hex
    · simp only [recEmbedTag, hex, ↓reduceDIte] at hft
      exact absurd hft.symm hne

private theorem evalTreeB_recEmbed_item {arity : ℕ} (v : BitString arity)
    (tag : List Bool → TreeTag) (F : Formula Boolean.signature arity)
    (rem : ℕ) (basePath : List Bool)
    (hrem : 4 * Nat.log 2 F.tokens.length + 2 ≤ rem)
    (hmatch : ∀ e ∈ recEmbed v F basePath, tag e.1 = e.2)
    (hnone : ∀ q : List Bool, q.length ≤ rem →
      (∀ e ∈ recEmbed v F basePath, e.1 ≠ basePath ++ q) → tag (basePath ++ q) = .none)
    (ih : ∀ m' < F.tokens.length, ∀ (G : Formula Boolean.signature arity) (rem' : ℕ)
      (bp' : List Bool), G.tokens.length = m' → 4 * Nat.log 2 G.tokens.length + 2 ≤ rem' →
      (∀ e ∈ recEmbed v G bp', tag e.1 = e.2) →
      (∀ q : List Bool, q.length ≤ rem' →
        (∀ e ∈ recEmbed v G bp', e.1 ≠ bp' ++ q) → tag (bp' ++ q) = .none) →
      evalTreeB tag rem' bp' = t2Const (G.eval Boolean.interpretation v))
    {item : ChainItem arity} (hmem : item ∈ heavyChain v F 0) :
    evalTreeB tag (rem - (Nat.log 2 F.tokens.length + 2 - chainItemQ item))
      (basePath ++ chainItemSeg (Nat.log 2 F.tokens.length) item) = chainItemT2 v item := by
  set H := Nat.log 2 F.tokens.length + 2
  set p := basePath ++ chainItemSeg (Nat.log 2 F.tokens.length) item
  have htag_p : tag p = chainItemTag item :=
    hmatch _ ((mem_recEmbed_iff v F basePath _).mpr ⟨item, hmem, Or.inl rfl⟩)
  cases hitem : item with
  | leaf b a' =>
    rw [hitem] at htag_p
    cases rem - (H - chainItemQ (.leaf b a')) <;> cases b <;> simp [evalTreeB, htag_p]
  | not a' =>
    rw [hitem] at htag_p
    cases rem - (H - chainItemQ (.not a')) <;> simp [evalTreeB, htag_p]
  | bin isOr a' light =>
    rw [hitem] at htag_p
    have hlt2 := (heavyChain_intervals v F 0).2.2 item hmem isOr a' light hitem
    have hq_lt : Nat.log 2 light.tokens.length < Nat.log 2 F.tokens.length := Nat.lt_of_succ_le
      ((Nat.log_mul_base (by decide) (FormulaValue.formula_tokens_pos light).ne').symm.trans_le
        (Nat.log_mono_right (by omega)))
    rcases Nat.exists_eq_succ_of_ne_zero
        (show rem - (H - Nat.log 2 light.tokens.length) ≠ 0 by omega) with ⟨remL, hremL⟩
    have hsub_eval : evalTreeB tag remL (p ++ [false]) =
        t2Const (light.eval Boolean.interpretation v) := by
      refine ih light.tokens.length (by omega) light remL (p ++ [false]) rfl (by omega)
        (fun e he => hmatch e ((mem_recEmbed_iff v F basePath e).mpr
          ⟨item, hmem, Or.inr ⟨isOr, a', light, hitem, he⟩⟩)) fun q' hq' hnot_l => ?_
      have hfull_eq : p ++ [false] ++ q' =
          basePath ++ (chainItemSeg (Nat.log 2 F.tokens.length) item ++ false :: q') := by
        simp only [p, List.append_assoc, List.singleton_append]
      rw [hfull_eq]
      refine hnone _ (by simp only [List.length_append, List.length_cons, chainItemSeg,
          length_natBitsBE, hitem, chainItemQ]; omega) fun e he_F he_eq => ?_
      have he_l := recEmbed_light_mem_of_path (hitem ▸ hmem) he_F (by
        simpa only [p, hitem, List.append_assoc, List.singleton_append] using he_eq)
      exact hnot_l e (by simpa only [p, hitem] using he_l) (hfull_eq.symm ▸ he_eq)
    change evalTreeB tag (rem - (H - Nat.log 2 light.tokens.length)) p = _
    rw [hremL]
    cases isOr <;> simp only [evalTreeB, htag_p, chainItemTag, hsub_eval, t2Const, chainItemT2]

/-- **Main heavy-path dyadic tree evaluation theorem**: if `tag : List Bool → TreeTag` matches
every `(p, t) ∈ recEmbed v F basePath` and assigns `.none` to every other path under `basePath` of
relative depth `≤ rem`, then for any `rem ≥ 4 * Nat.log 2 F.tokens.length + 2`,
`evalTreeB tag rem basePath = t2Const (F.eval Boolean.interpretation v)`. -/
theorem evalTreeB_recEmbed_eq_eval {arity : ℕ} (v : BitString arity)
    (tag : List Bool → TreeTag) (F : Formula Boolean.signature arity)
    (rem : ℕ) (basePath : List Bool)
    (hrem : 4 * Nat.log 2 F.tokens.length + 2 ≤ rem)
    (hmatch : ∀ e ∈ recEmbed v F basePath, tag e.1 = e.2)
    (hnone : ∀ q : List Bool, q.length ≤ rem →
      (∀ e ∈ recEmbed v F basePath, e.1 ≠ basePath ++ q) →
      tag (basePath ++ q) = .none) :
    evalTreeB tag rem basePath = t2Const (F.eval Boolean.interpretation v) := by
  revert hrem hmatch hnone
  obtain ⟨m, hm⟩ : ∃ m, F.tokens.length = m := ⟨_, rfl⟩
  revert F rem basePath hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F rem basePath hm hrem hmatch hnone
    set H := Nat.log 2 F.tokens.length + 2
    set chain := heavyChain v F 0
    obtain ⟨hitem_spec, hord_dyad, _⟩ := heavyChain_dyadic_spec v F
    let mkItem (item : ChainItem arity) : DyadicItem :=
      ⟨H - chainItemQ item, dyadicK (chainItemA item) (chainItemQ item), chainItemT2 v item⟩
    have hrel0 (item : ChainItem arity) (hmem : item ∈ chain) :
        (mkItem item).relPath 0 = chainItemSeg (Nat.log 2 F.tokens.length) item := by
      simp only [mkItem, DyadicItem.relPath, Nat.sub_zero, chainItemSeg]
      rw [Nat.mod_eq_of_lt (hitem_spec item hmem).2.1]
    have hdyad := evalTreeB_dyadic_fold H tag rem basePath 0 0 (chain.map mkItem)
      (by omega) (Nat.zero_le H) (by simp) ?_ ?_ ?_ ?_
    · rw [hdyad, List.foldr_map]
      exact foldr_t2Comp_heavyChain v F 0
    · intro it hit
      obtain ⟨item, hmem, rfl⟩ := List.mem_map.mp hit
      obtain ⟨hq, hklt, hhi⟩ := hitem_spec item hmem
      refine ⟨Nat.zero_le _, Nat.sub_le _ _, hklt, by simp [mkItem, DyadicItem.lo], ?_⟩
      simpa only [mkItem, DyadicItem.hi, Nat.zero_add, one_mul, Nat.sub_zero,
        show H - (H - chainItemQ item) = chainItemQ item by omega] using hhi
    · rw [DyadicOrdered, List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map, mkItem, DyadicItem.hi, DyadicItem.lo]
      have hqi := (hitem_spec _ (List.getElem_mem hi)).1
      have hqj := (hitem_spec _ (List.getElem_mem hj)).1
      rw [show H - (H - chainItemQ (chain[i]'hi)) = chainItemQ (chain[i]'hi) by omega,
        show H - (H - chainItemQ (chain[j]'hj)) = chainItemQ (chain[j]'hj) by omega]
      exact hord_dyad i j hi hj hij
    · intro it hit
      obtain ⟨item, hmem, rfl⟩ := List.mem_map.mp hit
      rw [hrel0 item hmem]
      exact evalTreeB_recEmbed_item v tag F rem basePath hrem hmatch hnone
        (fun m' hm' => ih m' (by omega)) hmem
    · intro q hq hnp
      refine hnone q hq fun e he heq => ?_
      obtain ⟨item, hmem, he_item⟩ := (mem_recEmbed_iff v F basePath e).mp he
      exact hnp _ (List.mem_map.mpr ⟨item, hmem, rfl⟩)
        (hrel0 item hmem ▸ (List.prefix_append_right_inj _).mp (heq ▸ recEmbed_item_prefix he_item))

end Cslib.Circuits.Boolean.UniformNCFormulaBalance
