/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.XORKRW
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Computability.Communication.DenseRestriction
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
# Unconditional `(3/2) n - O(log n)` lower bound for `U_n ⊞ KW_g`

Proves the unconditional communication lower bound of [MihajlinSmal2021] for the unshared vector
XOR-composition `urXorFuncCompose` (`U_n ⊞ KW_g`) and transfers it to `krwURFuncCompose`
(`U_n ⋄_{KRW} KW_G`) via `ecomplexity_urXorFuncCompose_le_krwURFuncCompose`.

Rather than formalizing partially half-duplex protocols and domain-graph pruning as in
[MihajlinSmal2021], the proof adapts the dense-restriction walk and auxiliary-formula predictor
method of [ChukhinKulikovMihajlinSmal2026] to the rejection-free relation `urXorFuncCompose`:
1. `Protocol.le_ecomplexity_of_dense` at `t = n - 1` reduces the problem to ruling out depth-`≤ d`
   protocols on subsets `X ⊆ BitString n × BitString n` of size `|X| ≥ 2 ^ (n + 1)`.
2. A protocol of depth `≤ d` solving `urXorFuncCompose n g` on `X × X` induces a depth-`d`
   binary skeleton (`UrXorSkel`) whose leaves split on one input coordinate `Fin n ⊕ Fin n` into
   at most two auxiliary slots `p_c`, referencing at most `2 ^ (d + 1)` distinct values `c` and
   predicting `x + g y` everywhere on `X`.
3. For each fixed `y` and candidate value `v`, at most `2 ^ (d + 1)` strings `x` can match `x + v`
   within the skeleton's auxiliary support. Applying the multiplicative Chernoff bound
   (`PMF.pi_sum_ge_one_add_mul_of_le_one`) and a union bound over skeletons yields a function
   `g : BitString n → BitString n` achieving the explicit lower bound
   `CC(urXorFuncCompose n g) ≥ n + (n - Nat.clog 2 n - 5) / 2` for every `n ≥ 8`.

## Main results

* `Cslib.Communication.exists_urXorFuncCompose_dense_ecomplexity_ge`: dense-subset protocol
  depth lower bound for `urXorFuncCompose` whenever `2 * d + Nat.clog 2 n + 5 ≤ n`.
* `Cslib.Communication.exists_urXorFuncCompose_ecomplexity_ge`: unconditional
  `(3 / 2) n - (1 / 2) ⌈log₂ n⌉ - O(1)` lower bound on `CC(urXorFuncCompose n g)` for `8 ≤ n`.
* `Cslib.Communication.exists_krwURFuncCompose_ecomplexity_ge`: transferred lower bound on
  `CC(krwURFuncCompose n (urXorScalarFn _ g))` for `8 ≤ n`.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin, and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026]
* [I. Mihajlin and A. V. Smal, *Toward Better Depth Lower Bounds: The XOR-KRW
  Conjecture*][MihajlinSmal2021]
-/

public section

namespace Cslib.Communication

open Cslib.Probability
open scoped BigOperators

section

private inductive LeafSlot (n : ℕ) : Type where
  | const (b : Bool)
  | aux (c : BitString n)
  deriving DecidableEq

private def LeafSlot.eval {n : ℕ} (p : BitString n → Bool) : LeafSlot n → Bool
  | .const b => b
  | .aux c => p c

private def LeafSlot.auxSupport {n : ℕ} : LeafSlot n → Finset (BitString n)
  | .const _ => ∅
  | .aux c => {c}

private theorem LeafSlot.card_auxSupport_le {n : ℕ} (s : LeafSlot n) :
    s.auxSupport.card ≤ 1 := by
  cases s
  · simp [LeafSlot.auxSupport]
  · simp [LeafSlot.auxSupport]

private theorem LeafSlot.eval_eq_of_eqOn {n : ℕ} {s : LeafSlot n} {p p' : BitString n → Bool}
    (h : ∀ c ∈ s.auxSupport, p c = p' c) : s.eval p = s.eval p' := by
  cases s with
  | const _ => rfl
  | aux c => exact h c (by simp [LeafSlot.auxSupport])

private def leafSlotEquiv (n : ℕ) : LeafSlot n ≃ Bool ⊕ BitString n where
  toFun := fun
    | .const b => .inl b
    | .aux c => .inr c
  invFun := Sum.elim LeafSlot.const LeafSlot.aux
  left_inv := fun x => by
    cases x
    · rfl
    · rfl
  right_inv := fun x => by
    cases x
    · rfl
    · rfl

@[instance_reducible] private def fintypeLeafSlot (n : ℕ) : Fintype (LeafSlot n) :=
  Fintype.ofEquiv (Bool ⊕ BitString n) (leafSlotEquiv n).symm

attribute [local instance] fintypeLeafSlot

private theorem card_leafSlot (n : ℕ) :
    Fintype.card (LeafSlot n) = 2 + 2 ^ n := by
  rw [Fintype.card_congr (leafSlotEquiv n), Fintype.card_sum, Fintype.card_bool, BitString.card]

private structure LeafAction (n : ℕ) : Type where
  coord : Fin n ⊕ Fin n
  q0 : LeafSlot n
  q1 : LeafSlot n
  deriving DecidableEq

private def coordBit {n : ℕ} (z : BitString n × BitString n) : Fin n ⊕ Fin n → Bool
  | .inl i => z.1 i
  | .inr j => z.2 j

private theorem coordBit_differsAt_iff {n : ℕ} {a b : BitString n × BitString n}
    {coord : Fin n ⊕ Fin n} :
    coordBit a coord ≠ coordBit b coord ↔
      match coord with
      | .inl i => DiffersAt a.1 b.1 i
      | .inr j => DiffersAt a.2 b.2 j := by
  cases coord
  · simp [coordBit, DiffersAt]
  · simp [coordBit, DiffersAt]

private def LeafAction.eval {n : ℕ} (z : BitString n × BitString n) (p : BitString n → Bool)
    (a : LeafAction n) : Bool :=
  cond (coordBit z a.coord) (a.q1.eval p) (a.q0.eval p)

private def LeafAction.auxSupport {n : ℕ} (a : LeafAction n) : Finset (BitString n) :=
  a.q0.auxSupport ∪ a.q1.auxSupport

private theorem LeafAction.card_auxSupport_le {n : ℕ} (a : LeafAction n) :
    a.auxSupport.card ≤ 2 :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add a.q0.card_auxSupport_le a.q1.card_auxSupport_le)

private theorem LeafAction.eval_eq_of_eqOn {n : ℕ} {a : LeafAction n}
    {z : BitString n × BitString n}
    {p p' : BitString n → Bool} (h : ∀ c ∈ a.auxSupport, p c = p' c) :
    a.eval z p = a.eval z p' := by
  simp only [LeafAction.eval,
    LeafSlot.eval_eq_of_eqOn fun c hc => h c (Finset.mem_union_left _ hc),
    LeafSlot.eval_eq_of_eqOn fun c hc => h c (Finset.mem_union_right _ hc)]

private def leafActionEquiv (n : ℕ) :
    LeafAction n ≃ (Fin n ⊕ Fin n) × LeafSlot n × LeafSlot n where
  toFun a := (a.coord, a.q0, a.q1)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

@[instance_reducible] private def fintypeLeafAction (n : ℕ) : Fintype (LeafAction n) :=
  Fintype.ofEquiv ((Fin n ⊕ Fin n) × LeafSlot n × LeafSlot n) (leafActionEquiv n).symm

attribute [local instance] fintypeLeafAction

private theorem card_leafAction (n : ℕ) :
    Fintype.card (LeafAction n) = (n + n) * (2 + 2 ^ n) ^ 2 := by
  rw [Fintype.card_congr (leafActionEquiv n), Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_prod, card_leafSlot, sq]

private inductive UrXorSkel (n : ℕ) : ℕ → Type where
  | leaf (act : LeafAction n) : UrXorSkel n 0
  | node {k : ℕ} (isAnd : Bool) (left right : UrXorSkel n k) : UrXorSkel n (k + 1)

private def UrXorSkel.eval {n : ℕ} :
    ∀ {d : ℕ}, UrXorSkel n d → (BitString n × BitString n) → (BitString n → Bool) → Bool
  | _, .leaf act, z, p => act.eval z p
  | _, .node isAnd l r, z, p => cond isAnd (l.eval z p && r.eval z p) (l.eval z p || r.eval z p)

private def UrXorSkel.auxSupport {n : ℕ} : ∀ {d : ℕ}, UrXorSkel n d → Finset (BitString n)
  | _, .leaf act => act.auxSupport
  | _, .node _ l r => l.auxSupport ∪ r.auxSupport

private theorem UrXorSkel.card_auxSupport_le {n : ℕ} : ∀ {d : ℕ} (s : UrXorSkel n d),
    s.auxSupport.card ≤ 2 ^ (d + 1)
  | 0, .leaf act => by
    simpa [UrXorSkel.auxSupport] using act.card_auxSupport_le
  | _ + 1, .node _ l r => by
    have := l.card_auxSupport_le
    have := r.card_auxSupport_le
    exact (Finset.card_union_le _ _).trans (by rw [pow_succ']; omega)

private theorem UrXorSkel.eval_eq_of_eqOn {n : ℕ} : ∀ {d : ℕ} {s : UrXorSkel n d}
    {z : BitString n × BitString n} {p p' : BitString n → Bool},
    (∀ c ∈ s.auxSupport, p c = p' c) → s.eval z p = s.eval z p'
  | 0, .leaf act, _, _, _, h => LeafAction.eval_eq_of_eqOn h
  | _ + 1, .node _ l r, _, _, _, h => by
    simp only [UrXorSkel.eval,
      l.eval_eq_of_eqOn fun c hc => h c (Finset.mem_union_left _ hc),
      r.eval_eq_of_eqOn fun c hc => h c (Finset.mem_union_right _ hc)]

private def urXorSkelSuccEquiv (n k : ℕ) :
    UrXorSkel n (k + 1) ≃ Bool × UrXorSkel n k × UrXorSkel n k where
  toFun := fun (.node b l r) => (b, l, r)
  invFun := fun (b, l, r) => .node b l r
  left_inv := fun (.node _ _ _) => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

@[instance_reducible] private def fintypeUrXorSkel (n : ℕ) : ∀ d : ℕ, Fintype (UrXorSkel n d)
  | 0 =>
    Fintype.ofEquiv (LeafAction n)
      { toFun := UrXorSkel.leaf
        invFun := fun (.leaf act) => act
        left_inv := fun _ => rfl
        right_inv := fun (.leaf _) => rfl }
  | d + 1 =>
    letI := fintypeUrXorSkel n d
    Fintype.ofEquiv (Bool × UrXorSkel n d × UrXorSkel n d) (urXorSkelSuccEquiv n d).symm

attribute [local instance] fintypeUrXorSkel

private theorem two_mul_card_urXorSkel_le (n : ℕ) : ∀ d : ℕ,
    2 * Fintype.card (UrXorSkel n d) ≤ (2 * Fintype.card (LeafAction n)) ^ (2 ^ d)
  | 0 => by
    let e : UrXorSkel n 0 ≃ LeafAction n :=
      { toFun := fun (.leaf act) => act
        invFun := UrXorSkel.leaf
        left_inv := fun (.leaf _) => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, pow_zero, pow_one]
  | d + 1 => by
    have hcard : Fintype.card (UrXorSkel n (d + 1)) = 2 * Fintype.card (UrXorSkel n d) ^ 2 := by
      rw [Fintype.card_congr (urXorSkelSuccEquiv n d), Fintype.card_prod, Fintype.card_bool,
        Fintype.card_prod, sq]
    have ih := two_mul_card_urXorSkel_le n d
    rw [hcard, show 2 * (2 * Fintype.card (UrXorSkel n d) ^ 2) =
      (2 * Fintype.card (UrXorSkel n d)) ^ 2 by ring]
    calc (2 * Fintype.card (UrXorSkel n d)) ^ 2
        ≤ ((2 * Fintype.card (LeafAction n)) ^ (2 ^ d)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ = (2 * Fintype.card (LeafAction n)) ^ (2 ^ (d + 1)) := by
          rw [← pow_mul, ← pow_succ]

private def UrXorSkel.pad {n : ℕ} (s : UrXorSkel n 0) : ∀ d : ℕ, UrXorSkel n d
  | 0 => s
  | d + 1 => .node true (s.pad d) (s.pad d)

private theorem UrXorSkel.eval_pad {n : ℕ} (s : UrXorSkel n 0) (z : BitString n × BitString n)
    (p : BitString n → Bool) : ∀ d : ℕ, (s.pad d).eval z p = s.eval z p
  | 0 => rfl
  | d + 1 => by
    simp [UrXorSkel.pad, UrXorSkel.eval, s.eval_pad z p d]

private noncomputable def urXorSlot {n : ℕ} (g : BitString n → BitString n)
    (A B : Finset (BitString n × BitString n)) (coord : Fin n ⊕ Fin n) (w : Bool) : LeafSlot n :=
  if hA : (A.filter fun a => coordBit a coord = w).Nonempty then
    if (B.filter fun b => coordBit b coord = w).Nonempty then
      LeafSlot.aux (hA.choose.1 + g hA.choose.2)
    else LeafSlot.const false
  else LeafSlot.const true

private noncomputable def urXorSkelOfProtocol {n : ℕ} (g : BitString n → BitString n) :
    ∀ (prot : Protocol (BitString n × BitString n) (BitString n × BitString n) (Fin n ⊕ Fin n))
      (_A _B : Finset (BitString n × BitString n)) (d : ℕ), prot.depth ≤ d → UrXorSkel n d
  | .output coord, A, B, d, _ =>
    UrXorSkel.pad (.leaf ⟨coord, urXorSlot g A B coord false, urXorSlot g A B coord true⟩) d
  | .alice send p₀ p₁, A, B, d + 1, hd =>
    have hd' : max p₀.depth p₁.depth ≤ d := by
      rw [Protocol.depth_alice] at hd
      omega
    .node true
      (urXorSkelOfProtocol g p₀ (A.filter fun a => send a = false) B d
        ((le_max_left _ _).trans hd'))
      (urXorSkelOfProtocol g p₁ (A.filter fun a => send a = true) B d
        ((le_max_right _ _).trans hd'))
  | .bob send p₀ p₁, A, B, d + 1, hd =>
    have hd' : max p₀.depth p₁.depth ≤ d := by
      rw [Protocol.depth_bob] at hd
      omega
    .node false
      (urXorSkelOfProtocol g p₀ A (B.filter fun b => send b = false) d
        ((le_max_left _ _).trans hd'))
      (urXorSkelOfProtocol g p₁ A (B.filter fun b => send b = true) d
        ((le_max_right _ _).trans hd'))
  | .alice _ _ _, _, _, 0, hd => absurd hd (by simp [Protocol.depth])
  | .bob _ _ _, _, _, 0, hd => absurd hd (by simp [Protocol.depth])

private theorem eval_urXorSlot {n : ℕ} {g : BitString n → BitString n}
    {A B : Finset (BitString n × BitString n)} {coord : Fin n ⊕ Fin n}
    (hp : ∀ a ∈ (A : Set _), ∀ b ∈ (B : Set _), urXorFuncCompose n g a b coord)
    (q : BitString n → Bool) (w : Bool) :
    (∀ a ∈ A, coordBit a coord = w → (urXorSlot g A B coord w).eval q ≤ q (a.1 + g a.2)) ∧
      (∀ b ∈ B, coordBit b coord = w → q (b.1 + g b.2) ≤ (urXorSlot g A B coord w).eval q) := by
  unfold urXorSlot
  split_ifs with hA hB
  · have heq : ∀ x ∈ A.filter (fun a => coordBit a coord = w),
        ∀ y ∈ B.filter (fun b => coordBit b coord = w), x.1 + g x.2 = y.1 + g y.2 := by
      intro x hx y hy
      rcases Finset.mem_filter.1 hx with ⟨hxA, hxw⟩
      rcases Finset.mem_filter.1 hy with ⟨hyB, hyw⟩
      by_contra hne
      exact (coordBit_differsAt_iff.2 ((urXorFuncCompose_iff.1 (hp x hxA y hyB)) hne))
        (hxw.trans hyw.symm)
    obtain ⟨y₀, hy₀⟩ := hB
    refine ⟨fun a ha haw => ?_, fun b hb hbw => ?_⟩
    · have hval := (heq hA.choose hA.choose_spec y₀ hy₀).trans
        (heq a (Finset.mem_filter.2 ⟨ha, haw⟩) y₀ hy₀).symm
      simp only [LeafSlot.eval, hval, le_rfl]
    · have hval := heq hA.choose hA.choose_spec b (Finset.mem_filter.2 ⟨hb, hbw⟩)
      simp only [LeafSlot.eval, hval, le_rfl]
  · exact ⟨fun _ _ _ => Bool.false_le _, fun b hb hbw =>
      (hB ⟨b, Finset.mem_filter.2 ⟨hb, hbw⟩⟩).elim⟩
  · exact ⟨fun a ha haw => (hA ⟨a, Finset.mem_filter.2 ⟨ha, haw⟩⟩).elim,
      fun _ _ _ => Bool.le_true _⟩

private theorem eval_urXorSkelOfProtocol {n : ℕ} {g : BitString n → BitString n}
    {prot : Protocol (BitString n × BitString n) (BitString n × BitString n) (Fin n ⊕ Fin n)}
    {A B : Finset (BitString n × BitString n)}
    (hp : prot.Solves (urXorFuncCompose n g) (A : Set _) (B : Set _))
    {d : ℕ} (hd : prot.depth ≤ d) (q : BitString n → Bool) :
    (∀ a ∈ A, (urXorSkelOfProtocol g prot A B d hd).eval a q ≤ q (a.1 + g a.2)) ∧
      (∀ b ∈ B, q (b.1 + g b.2) ≤ (urXorSkelOfProtocol g prot A B d hd).eval b q) := by
  induction prot generalizing A B d with
  | output coord =>
    simp only [urXorSkelOfProtocol, UrXorSkel.eval_pad, UrXorSkel.eval, LeafAction.eval]
    have h0 := eval_urXorSlot hp q false
    have h1 := eval_urXorSlot hp q true
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · cases hw : coordBit a coord
      · exact h0.1 a ha hw
      · exact h1.1 a ha hw
    · cases hw : coordBit b coord
      · exact h0.2 b hb hw
      · exact h1.2 b hb hw
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases d with
    | zero => exact absurd hd (by simp [Protocol.depth])
    | succ d =>
      have hd' : max p₀.depth p₁.depth ≤ d := by
        rw [Protocol.depth_alice] at hd
        omega
      have h₀ := ih₀ (A := A.filter fun a => send a = false) (B := B)
        (fun a ha b hb => by
          rcases Finset.mem_filter.1 ha with ⟨haA, has⟩
          simpa [Protocol.run, has] using hp a haA b hb)
        ((le_max_left _ _).trans hd')
      have h₁ := ih₁ (A := A.filter fun a => send a = true) (B := B)
        (fun a ha b hb => by
          rcases Finset.mem_filter.1 ha with ⟨haA, has⟩
          simpa [Protocol.run, has] using hp a haA b hb)
        ((le_max_right _ _).trans hd')
      simp only [urXorSkelOfProtocol, UrXorSkel.eval, cond, Bool.le_iff_imp, Bool.and_eq_true]
      refine ⟨fun a ha => ?_, fun b hb h =>
        ⟨Bool.le_iff_imp.1 (h₀.2 b hb) h, Bool.le_iff_imp.1 (h₁.2 b hb) h⟩⟩
      cases hsend : send a
      · exact fun h' => Bool.le_iff_imp.1 (h₀.1 a (Finset.mem_filter.2 ⟨ha, hsend⟩)) h'.1
      · exact fun h' => Bool.le_iff_imp.1 (h₁.1 a (Finset.mem_filter.2 ⟨ha, hsend⟩)) h'.2
  | bob send p₀ p₁ ih₀ ih₁ =>
    cases d with
    | zero => exact absurd hd (by simp [Protocol.depth])
    | succ d =>
      have hd' : max p₀.depth p₁.depth ≤ d := by
        rw [Protocol.depth_bob] at hd
        omega
      have h₀ := ih₀ (A := A) (B := B.filter fun b => send b = false)
        (fun a ha b hb => by
          rcases Finset.mem_filter.1 hb with ⟨hbB, hbs⟩
          simpa [Protocol.run, hbs] using hp a ha b hbB)
        ((le_max_left _ _).trans hd')
      have h₁ := ih₁ (A := A) (B := B.filter fun b => send b = true)
        (fun a ha b hb => by
          rcases Finset.mem_filter.1 hb with ⟨hbB, hbs⟩
          simpa [Protocol.run, hbs] using hp a ha b hbB)
        ((le_max_right _ _).trans hd')
      simp only [urXorSkelOfProtocol, UrXorSkel.eval, cond, Bool.le_iff_imp, Bool.or_eq_true]
      refine ⟨fun a ha h =>
        h.elim (Bool.le_iff_imp.1 (h₀.1 a ha)) (Bool.le_iff_imp.1 (h₁.1 a ha)), fun b hb => ?_⟩
      cases hsend : send b
      · exact fun h' => Or.inl (Bool.le_iff_imp.1 (h₀.2 b (Finset.mem_filter.2 ⟨hb, hsend⟩)) h')
      · exact fun h' => Or.inr (Bool.le_iff_imp.1 (h₁.2 b (Finset.mem_filter.2 ⟨hb, hsend⟩)) h')

private noncomputable def UrXorSkel.predictor {n d : ℕ} (s : UrXorSkel n d)
    (z : BitString n × BitString n) : Option (BitString n) :=
  if h : ∃ c : BitString n, ∀ p : BitString n → Bool, s.eval z p = p c
  then some h.choose else none

private theorem UrXorSkel.predictor_eq_some_iff {n d : ℕ} {s : UrXorSkel n d}
    {z : BitString n × BitString n} {c : BitString n} :
    s.predictor z = some c ↔ ∀ p : BitString n → Bool, s.eval z p = p c := by
  have huniq (c c' : BitString n)
      (hc : ∀ p, s.eval z p = p c) (hc' : ∀ p, s.eval z p = p c') : c = c' := by
    simpa [eq_comm] using (hc fun u => decide (u = c)).symm.trans (hc' fun u => decide (u = c))
  unfold UrXorSkel.predictor
  split_ifs with h
  · exact ⟨fun hs => Option.some_injective _ hs ▸ h.choose_spec,
      fun hc => congrArg some (huniq _ _ h.choose_spec hc)⟩
  · simp only [false_iff]
    exact fun hc => h ⟨c, hc⟩

private theorem UrXorSkel.predictor_mem_auxSupport {n d : ℕ} {s : UrXorSkel n d}
    {z : BitString n × BitString n} {c : BitString n}
    (hpred : s.predictor z = some c) : c ∈ s.auxSupport := by
  by_contra hc
  rw [UrXorSkel.predictor_eq_some_iff] at hpred
  let p : BitString n → Bool := fun _ => false
  let p' : BitString n → Bool := Function.update p c true
  have heq : s.eval z p = s.eval z p' := s.eval_eq_of_eqOn fun c' hc' => by
    simp [p', Function.update_of_ne (show c' ≠ c from fun he => hc (he ▸ hc'))]
  have h1 := hpred p
  have h2 := hpred p'
  simp only [p, p', Function.update_self] at h1 h2
  exact Bool.false_ne_true (h1.symm.trans (heq.trans h2))

private theorem predictor_urXorSkelOfProtocol {n : ℕ} {g : BitString n → BitString n}
    {prot : Protocol (BitString n × BitString n) (BitString n × BitString n) (Fin n ⊕ Fin n)}
    {X : Finset (BitString n × BitString n)}
    (hp : prot.Solves (urXorFuncCompose n g) (X : Set _) (X : Set _))
    {d : ℕ} (hd : prot.depth ≤ d) {z : BitString n × BitString n} (hz : z ∈ X) :
    (urXorSkelOfProtocol g prot X X d hd).predictor z = some (z.1 + g z.2) :=
  UrXorSkel.predictor_eq_some_iff.2 fun q =>
    le_antisymm
      ((eval_urXorSkelOfProtocol hp hd q).1 z hz)
      ((eval_urXorSkelOfProtocol hp hd q).2 z hz)

section FiberCounting

variable {n d : ℕ}

private noncomputable def hitCount (s : UrXorSkel n d) (y v : BitString n) : ℕ :=
  (Finset.univ.filter fun x : BitString n => s.predictor (x, y) = some (x + v)).card

private theorem hitCount_le (s : UrXorSkel n d) (y v : BitString n) :
    hitCount s y v ≤ 2 ^ (d + 1) :=
  (Finset.card_le_card_of_injOn (· + v)
    (fun _ hx => UrXorSkel.predictor_mem_auxSupport (Finset.mem_filter.1 hx).2)
    (add_left_injective v).injOn).trans s.card_auxSupport_le

private theorem sum_hitCount_le (s : UrXorSkel n d) (y : BitString n) :
    ∑ v : BitString n, hitCount s y v ≤ 2 ^ n := by
  have hswap : ∑ v : BitString n, hitCount s y v =
      ∑ x : BitString n, ∑ v : BitString n,
        if s.predictor (x, y) = some (x + v) then (1 : ℕ) else 0 := by
    simp only [hitCount, Finset.card_filter]
    exact Finset.sum_comm
  refine hswap.trans_le ((Finset.sum_le_sum (g := fun _ => 1) fun x _ => ?_).trans_eq (by simp))
  cases s.predictor (x, y) with
  | none => simp
  | some c =>
    have hiff (v : BitString n) : (c = x + v) ↔ (v = c + x) :=
      ⟨fun h => by rw [h, add_comm x v, add_assoc, BitString.add_self, add_zero],
       fun h => by rw [h, add_comm c x, ← add_assoc, BitString.add_self, zero_add]⟩
    simp [hiff]

private theorem sum_hitCount_ge_card {s : UrXorSkel n d} {g : BitString n → BitString n}
    {X : Finset (BitString n × BitString n)}
    (hX : ∀ z ∈ X, s.predictor z = some (z.1 + g z.2)) :
    X.card ≤ ∑ y : BitString n, hitCount s y (g y) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    fun z _ => Finset.mem_univ z.2]
  refine Finset.sum_le_sum fun y _ => Finset.card_le_card_of_injOn Prod.fst
    (fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rcases Finset.mem_filter.1 hz with ⟨hzX, rfl⟩
      exact hX z hzX⟩)
    fun a ha b hb h =>
      Prod.ext h ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)

end FiberCounting

section ChernoffAndUnion

private noncomputable def badSet {n d : ℕ} (s : UrXorSkel n d) :
    Finset (BitString n → BitString n) :=
  Finset.univ.filter fun g => 2 ^ (n + 1) ≤ ∑ y : BitString n, hitCount s y (g y)

private theorem param_bound_of_le {n d : ℕ} (hd : 2 * d + Nat.clog 2 n + 5 ≤ n) :
    3 * (2 ^ d * (2 * n + Nat.clog 2 n + 4) + 1) ≤ 2 ^ (n - (d + 1)) := by
  have hclog_le := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (Nat.lt_two_pow_self (n := n)).le
  have hpowlog := Nat.le_pow_clog (by decide : 1 < 2) n
  have hclog3 : 3 ≤ Nat.clog 2 n := by
    by_contra h
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show Nat.clog 2 n ≤ 2 by omega)
    omega
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  calc 3 * (2 ^ d * (2 * n + Nat.clog 2 n + 4) + 1)
      ≤ 2 ^ d * (12 * n) := by nlinarith
    _ ≤ 2 ^ d * (2 ^ 4 * 2 ^ Nat.clog 2 n) := Nat.mul_le_mul_left _
        ((by omega : 12 * n ≤ 2 ^ 4 * n).trans (Nat.mul_le_mul_left _ hpowlog))
    _ = 2 ^ (d + (Nat.clog 2 n + 4)) := by rw [← pow_add, ← pow_add, add_comm 4]
    _ ≤ 2 ^ (n - (d + 1)) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem card_urXorSkel_le_pow {n d : ℕ} (hn : 1 ≤ n) :
    Fintype.card (UrXorSkel n d) ≤ 2 ^ (2 ^ d * (2 * n + Nat.clog 2 n + 4)) := by
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have h1 : 2 + 2 ^ n ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) n
  have h2n : n + n ≤ 2 ^ (Nat.clog 2 n + 1) := by rw [pow_succ']; omega
  have h2act : 2 * Fintype.card (LeafAction n) ≤ 2 ^ (2 * n + Nat.clog 2 n + 4) := by
    rw [card_leafAction]
    calc 2 * ((n + n) * (2 + 2 ^ n) ^ 2)
        ≤ 2 * (2 ^ (Nat.clog 2 n + 1) * (2 ^ (n + 1)) ^ 2) := by gcongr
      _ = 2 ^ (2 * n + Nat.clog 2 n + 4) := by
          rw [← pow_mul, ← pow_add, ← pow_succ']
          congr 1
          omega
  exact ((Nat.le_mul_of_pos_left _ (by decide)).trans (two_mul_card_urXorSkel_le n d)).trans
    ((Nat.pow_le_pow_left h2act _).trans_eq (by rw [← pow_mul, mul_comm (2 ^ d)]))

private theorem sum_score_mean_le {n d : ℕ} (hdn : d + 1 ≤ n) (s : UrXorSkel n d) :
    ∑ y : BitString n, ∑ v : BitString n,
      (PMF.uniformOfFintype (BitString n) v).toReal *
        ((hitCount s y v : ℝ) / (2 : ℝ) ^ (d + 1)) ≤
      ((2 ^ (n - (d + 1)) : ℕ) : ℝ) := by
  have hpv (v : BitString n) : (PMF.uniformOfFintype (BitString n) v).toReal = ((2 : ℝ) ^ n)⁻¹ := by
    simp [PMF.uniformOfFintype_apply]
  calc ∑ y : BitString n, ∑ v : BitString n,
        (PMF.uniformOfFintype (BitString n) v).toReal *
          ((hitCount s y v : ℝ) / (2 : ℝ) ^ (d + 1))
      = (((2 : ℝ) ^ n)⁻¹ / (2 : ℝ) ^ (d + 1)) *
          ∑ y : BitString n, ∑ v : BitString n, (hitCount s y v : ℝ) := by
        simp only [hpv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ (((2 : ℝ) ^ n)⁻¹ / (2 : ℝ) ^ (d + 1)) * ∑ _y : BitString n, (2 : ℝ) ^ n := by
        gcongr with y _
        exact_mod_cast sum_hitCount_le s y
    _ = ((2 ^ (n - (d + 1)) : ℕ) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        conv_lhs => rw [← Nat.sub_add_cancel hdn, pow_add]
        field_simp

private theorem chernoff_single_urXorSkel {n d : ℕ} (hdn : d + 1 ≤ n) (s : UrXorSkel n d) :
    ((badSet s).card : ℝ) / (Fintype.card (BitString n → BitString n) : ℝ) ≤
      Real.exp (-(((2 ^ (n - (d + 1)) : ℕ) : ℝ) / 3)) := by
  classical
  let score : BitString n → BitString n → ℝ :=
    fun y v => (hitCount s y v : ℝ) / (2 : ℝ) ^ (d + 1)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  have htail := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
    (fun _ => PMF.uniformOfFintype (BitString n)) score
    (fun y v _ => ⟨by positivity, (div_le_one hpos).2 (by exact_mod_cast hitCount_le s y v)⟩)
    (sum_score_mean_le hdn s) zero_le_one le_rfl
  rw [Cslib.Probability.PMF.pi_uniformOfFintype] at htail
  have hsub : (badSet s : Set (BitString n → BitString n)) ⊆
      {g : BitString n → BitString n |
        (1 + 1) * ((2 ^ (n - (d + 1)) : ℕ) : ℝ) ≤ ∑ y, score y (g y)} := fun g hg => by
    have hmul : ((2 ^ (n + 1) : ℕ) : ℝ) =
        (1 + 1) * ((2 ^ (n - (d + 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) := by
      push_cast
      rw [show n + 1 = 1 + ((n - (d + 1)) + (d + 1)) by omega, pow_add, pow_add]
      ring
    change (1 + 1) * ((2 ^ (n - (d + 1)) : ℕ) : ℝ) ≤ ∑ y, score y (g y)
    dsimp only [score]
    rw [← Finset.sum_div, le_div_iff₀ hpos, ← hmul]
    exact_mod_cast (Finset.mem_filter.1 hg).2
  calc ((badSet s).card : ℝ) / (Fintype.card (BitString n → BitString n) : ℝ)
      = ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
          (badSet s : Set (BitString n → BitString n))).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
        simp
    _ ≤ ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
          {g : BitString n → BitString n |
            (1 + 1) * ((2 ^ (n - (d + 1)) : ℕ) : ℝ) ≤ ∑ y, score y (g y)}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono hsub)
    _ ≤ Real.exp (-(((2 ^ (n - (d + 1)) : ℕ) : ℝ) / 3)) := htail.trans_eq (by ring_nf)

private theorem card_totalBad_lt {n d : ℕ} (hd : 2 * d + Nat.clog 2 n + 5 ≤ n) :
    (Finset.univ.biUnion (badSet (n := n) (d := d))).card <
      (Finset.univ : Finset (BitString n → BitString n)).card := by
  classical
  let B : ℕ := 2 ^ d * (2 * n + Nat.clog 2 n + 4)
  have hexp : Real.exp (-(((2 ^ (n - (d + 1)) : ℕ) : ℝ) / 3)) ≤ (1 / 2 : ℝ) ^ (B + 1) :=
    Real.exp_le_half_pow (B + 1) (by
      have : (3 : ℝ) * ((B + 1 : ℕ) : ℝ) ≤ ((2 ^ (n - (d + 1)) : ℕ) : ℝ) := by
        exact_mod_cast param_bound_of_le hd
      linarith)
  have hpos : (0 : ℝ) < Fintype.card (BitString n → BitString n) := by
    exact_mod_cast Fintype.card_pos (α := BitString n → BitString n)
  have htot : ((Finset.univ.biUnion (badSet (n := n) (d := d))).card : ℝ) /
      (Fintype.card (BitString n → BitString n) : ℝ) < 1 :=
    calc ((Finset.univ.biUnion (badSet (n := n) (d := d))).card : ℝ) /
          (Fintype.card (BitString n → BitString n) : ℝ)
        ≤ ∑ s : UrXorSkel n d,
            ((badSet s).card : ℝ) / (Fintype.card (BitString n → BitString n) : ℝ) := by
          rw [← Finset.sum_div]
          gcongr
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _s : UrXorSkel n d, (1 / 2 : ℝ) ^ (B + 1) :=
          Finset.sum_le_sum fun s _ => (chernoff_single_urXorSkel (by omega) s).trans hexp
      _ ≤ (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ (B + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          gcongr
          exact_mod_cast card_urXorSkel_le_pow (by omega)
      _ < 1 := by
          rw [pow_succ, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          norm_num
  rw [Finset.card_univ]
  exact_mod_cast (div_lt_one hpos).1 htot

/-- **Dense-restriction lower bound for `U_n ⊞ KW_g`:** whenever
`2 * d + Nat.clog 2 n + 5 ≤ n`, some `g : BitString n → BitString n` defeats every depth-`≤ d`
protocol on every subset `X ⊆ BitString n × BitString n` of density at least `2 ^ (1 - n)`. -/
theorem exists_urXorFuncCompose_dense_ecomplexity_ge {n d : ℕ}
    (hd : 2 * d + Nat.clog 2 n + 5 ≤ n) :
    ∃ g : BitString n → BitString n,
      ∀ X : Finset (BitString n × BitString n),
        Fintype.card (BitString n × BitString n) ≤ 2 ^ (n - 1) * X.card →
        ((d + 1 : ℕ) : ℕ∞) ≤
          Protocol.ecomplexity (urXorFuncCompose n g) (X : Set _) (X : Set _) := by
  classical
  obtain ⟨g, -, hg_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card (card_totalBad_lt hd)
  refine ⟨g, fun X hX => Protocol.le_ecomplexity_iff.2 fun prot hsol => ?_⟩
  by_contra hlt_depth
  have hdepth : prot.depth ≤ d := Nat.lt_succ_iff.1 (by
    exact_mod_cast lt_of_not_ge (α := ℕ∞) hlt_depth)
  have hX_size : 2 ^ (n + 1) ≤ X.card := by
    have hU : Fintype.card (BitString n × BitString n) = 2 ^ (n - 1) * 2 ^ (n + 1) := by
      rw [Fintype.card_prod, BitString.card, ← pow_add, ← pow_add]
      congr 1
      omega
    exact Nat.le_of_mul_le_mul_left (hU ▸ hX) (by positivity)
  let s := urXorSkelOfProtocol g prot X X d hdepth
  have hhit : 2 ^ (n + 1) ≤ ∑ y : BitString n, hitCount s y (g y) :=
    hX_size.trans (sum_hitCount_ge_card fun z hz => predictor_urXorSkelOfProtocol hsol hdepth hz)
  exact hg_not_bad (Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hhit⟩⟩)

end ChernoffAndUnion

end

section MainTheorems

private theorem clog_add_five_le {n : ℕ} (hn : 8 ≤ n) : Nat.clog 2 n + 5 ≤ n := by
  have hpow : n ≤ 2 ^ (n - 5) := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hsub : m + 1 - 5 = (m - 5) + 1 := by omega
      rw [hsub, pow_succ']
      omega
  have hclog : Nat.clog 2 n ≤ n - 5 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hpow
  omega

/-- **Unconditional `(3 / 2) n - O(log n)` lower bound for `U_n ⊞ KW_g`** [MihajlinSmal2021]:
for every `n ≥ 8`, there exists `g : BitString n → BitString n` whose vector XOR-composition
`urXorFuncCompose n g` has deterministic communication complexity at least
`n + (n - Nat.clog 2 n - 5) / 2`. -/
theorem exists_urXorFuncCompose_ecomplexity_ge {n : ℕ} (hn : 8 ≤ n) :
    ∃ g : BitString n → BitString n,
      ((n + (n - Nat.clog 2 n - 5) / 2 : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (urXorFuncCompose n g) Set.univ Set.univ := by
  let d := (n - Nat.clog 2 n - 5) / 2
  have hclog : Nat.clog 2 n + 5 ≤ n := clog_add_five_le hn
  obtain ⟨g, hg⟩ := exists_urXorFuncCompose_dense_ecomplexity_ge (n := n) (d := d) (by omega)
  have hdense := Protocol.le_ecomplexity_of_dense (Nat.succ_pos d) hg
  rw [show n - 1 + (d + 1) = n + d by omega] at hdense
  exact ⟨g, hdense⟩

/-- Same `(3 / 2) n - (1 / 2) ⌈log₂ n⌉ - O(1)` lower bound transferred to the Boolean universal
composition `krwURFuncCompose n (urXorScalarFn _ g)` via
`ecomplexity_urXorFuncCompose_le_krwURFuncCompose`. -/
theorem exists_krwURFuncCompose_ecomplexity_ge {n : ℕ} (hn : 8 ≤ n) :
    ∃ g : BitString n → BitString n,
      ((n + (n - Nat.clog 2 n - 5) / 2 : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (krwURFuncCompose n (urXorScalarFn (by omega : 1 ≤ n) g))
          Set.univ Set.univ := by
  obtain ⟨g, hg⟩ := exists_urXorFuncCompose_ecomplexity_ge hn
  exact ⟨g, hg.trans (ecomplexity_urXorFuncCompose_le_krwURFuncCompose (by omega : 1 ≤ n) g)⟩

/-- Boundary non-vacuity witness at `n = 16`: some `g : BitString 16 → BitString 16` requires at
least `19 > 16` bits of communication for `urXorFuncCompose 16 g`. -/
private example :
    ∃ g : BitString 16 → BitString 16,
      (19 : ℕ∞) ≤ Protocol.ecomplexity (urXorFuncCompose 16 g) Set.univ Set.univ := by
  have hval : ((16 + (16 - Nat.clog 2 16 - 5) / 2 : ℕ) : ℕ∞) = 19 := by decide
  rw [← hval]
  exact exists_urXorFuncCompose_ecomplexity_ge (n := 16) (by decide)

end MainTheorems

end Cslib.Communication
