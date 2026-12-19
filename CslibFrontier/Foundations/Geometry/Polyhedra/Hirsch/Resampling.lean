/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Thinning

/-!
# Product laws, Boolean coin tables, and subset resampling

Constructs product probability laws (`Law.tensor`) and independent biased coin spaces (`Coins`)
over Boolean tables `Table Bit := Bit → Bool`. Establishes coordinate-dependence predicates
(`Table.Reads`), subset resampling (`Table.replace`) and swapping (`Table.swap`), invariance of the
coupled law `Coins.two` under coordinate swaps, independence of disjointly supported events, and
cylinder probabilities for `Coins.All` in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Law.tensor`: product of two finite probability laws.
* `Cslib.Polyhedra.Hirsch.Layer.Table`: Boolean assignment `Bit → Bool`.
* `Cslib.Polyhedra.Hirsch.Layer.Table.Reads`, `Cslib.Polyhedra.Hirsch.Layer.Table.replace`,
  `Cslib.Polyhedra.Hirsch.Layer.Table.swap`: coordinate dependence, subset replacement, and
  coupled coordinate swap on Boolean tables.
* `Cslib.Polyhedra.Hirsch.Layer.Coins`, `Cslib.Polyhedra.Hirsch.Layer.Coins.bit`,
  `Cslib.Polyhedra.Hirsch.Layer.Coins.law`, `Cslib.Polyhedra.Hirsch.Layer.Coins.two`: independent
  biased Bernoulli coins indexed by `Bit` together with their single-bit, product, and paired laws.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.All`, `Cslib.Polyhedra.Hirsch.Layer.Coins.weight`: event
  that all bits in a finite set are `true` and its product probability weight.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Law.tensor_prob`, `Cslib.Polyhedra.Hirsch.Layer.Law.tensor_first`,
  `Cslib.Polyhedra.Hirsch.Layer.Law.preserve`, `Cslib.Polyhedra.Hirsch.Layer.Law.event_loss`:
  Fubini, marginal, measure-preserving bijection, and failure-budget inequalities for finite laws.
* `Cslib.Polyhedra.Hirsch.Layer.Table.Reads.mono`, `Cslib.Polyhedra.Hirsch.Layer.Table.Reads.keep`:
  monotonicity of coordinate dependence and invariance under replacing complementary bits.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.preserve`, `Cslib.Polyhedra.Hirsch.Layer.Coins.marginal`,
  `Cslib.Polyhedra.Hirsch.Layer.Coins.independent`,
  `Cslib.Polyhedra.Hirsch.Layer.Coins.resample_both`: swap invariance, marginal preservation,
  independence on disjoint coordinate sets, and coupled resampling factorization.
* `Cslib.Polyhedra.Hirsch.Layer.Coins.reads_all`, `Cslib.Polyhedra.Hirsch.Layer.Coins.all_prob`:
  support and exact probability of the all-`true` cylinder event `All s`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Resampling` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

namespace Law

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (p : Law Ω) (q : Law Γ)

open Classical in
/-- Independent product of two finite probability laws `p` and `q`. -/
def tensor : Law (Ω × Γ) where
  mass x := p.mass x.1 * q.mass x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum, total]

open Classical in
/-- Fubini identity for expectations under the product law `p.tensor q`. -/
private theorem tensor_mean (f : Ω × Γ → ℝ) :
    (p.tensor q).mean f = p.mean (fun x => q.mean (fun y => f (x, y))) := by
  simp only [mean, Fintype.sum_prod_type, Finset.mul_sum, tensor, mul_assoc]

open Classical in
/-- Event probability under `p.tensor q` as the `p`-expectation of the slice `q`-probability. -/
theorem tensor_prob (e : Ω × Γ → Prop) :
    (p.tensor q).prob e = p.mean (fun x => q.prob (fun y => e (x, y))) := by
  simp only [← mean_ind, tensor_mean]

open Classical in
/-- Probability of a product event under `p.tensor q` factors as the product of probabilities. -/
private theorem tensor_both (e : Ω → Prop) (f : Γ → Prop) :
    (p.tensor q).prob (fun x => e x.1 ∧ f x.2) = p.prob e * q.prob f := by
  rw [← mean_ind, tensor_mean]
  simp only [← ind_mul, mean_scale, mean_ind]
  simp_rw [mul_comm _ (q.prob f)]
  rw [mean_scale, mean_ind]

open Classical in
/-- First marginal of `p.tensor q` agrees with `p`. -/
theorem tensor_first (e : Ω → Prop) : (p.tensor q).prob (fun x => e x.1) = p.prob e := by
  rw [← mean_ind, tensor_mean]
  simp only [mean_const, mean_ind]

open Classical in
/-- A mass-preserving bijection of `Ω` preserves event probabilities under `p`. -/
theorem preserve (f : Ω ≃ Ω) (hf : ∀ x, p.mass (f x) = p.mass x) (e : Ω → Prop) :
    p.prob (fun x => e (f x)) = p.prob e := by
  simpa only [prob, hf] using Equiv.sum_comp f (fun x => if e x then p.mass x else 0)

open Classical in
/-- If `start` implies `stop ∨ fail`, then `p.prob stop` is at least
`p.prob start - p.prob fail`. -/
theorem event_loss (start stop fail : Ω → Prop) (hh : ∀ x, start x → stop x ∨ fail x) :
    p.prob start - p.prob fail ≤ p.prob stop :=
      sub_le_iff_le_add.mpr ((p.mono hh).trans (p.either ..))

end Law

open Classical in
/-- A Boolean configuration assigning a bit to each coordinate in `Bit`. -/
abbrev Table (Bit : Type*) := Bit → Bool

namespace Table

variable {Bit Y : Type*}

open Classical in
/-- The function `f` depends only on the coordinates of the table lying in `s`. -/
def Reads (s : Set Bit) (f : Table Bit → Y) := ∀ x y, Set.EqOn x y s → f x = f y

open Classical in
/-- Coordinate dependence `Reads s f` is monotone in the support set `s`. -/
theorem Reads.mono {s t : Set Bit} {f : Table Bit → Y} (hf : Reads s f) (hs : s ⊆ t) :
    Reads t f := fun _ _ h => hf _ _ (h.mono hs)

open Classical in
/-- Overwrite the coordinates of `x` in `s` with the values from `y`, keeping `sᶜ` unchanged. -/
def replace (s : Set Bit) (x y : Table Bit) : Table Bit := fun b => if b ∈ s then y b else x b

open Classical in
/-- A function reading only `s` evaluates on `replace s x y` to its value on `y`. -/
private theorem Reads.replace {s : Set Bit} {f : Table Bit → Y} (hf : Reads s f) (x y) :
    f (Table.replace s x y) = f y := hf _ _ (fun _ h => by simp [Table.replace, h])

open Classical in
/-- A function reading only `sᶜ` is unchanged when coordinates in `s` are replaced. -/
theorem Reads.keep {s : Set Bit} {f : Table Bit → Y} (hf : Reads sᶜ f) (x y) :
    f (Table.replace s x y) = f x := hf _ _ (fun b h => by simp [Table.replace, show b ∉ s from h])

open Classical in
/-- Exchange the coordinates in `s` between a pair of Boolean tables. -/
def swap (s : Set Bit) (x : Table Bit × Table Bit) := (replace s x.1 x.2, replace s x.2 x.1)

open Classical in
/-- Swapping the coordinates in `s` is an involution on pairs of Boolean tables. -/
private theorem involution (s : Set Bit) : Function.Involutive (swap s) := by
  intro x
  ext b <;> by_cases h : b ∈ s <;> simp [swap, replace, h]

end Table

open Classical in
/-- Independent biased Bernoulli coins indexed by `Bit`, each having positive bias in `(0, 1]`. -/
structure Coins (Bit : Type*) where
  /-- Probability that each coordinate bit takes the value `true`. -/
  bias : Bit → ℝ
  /-- Every coin bias is strictly positive. -/
  pos : ∀ b, 0 < bias b
  /-- Every coin bias is at most `1`. -/
  le_one : ∀ b, bias b ≤ 1

namespace Coins

open Table

variable {Bit : Type*} [Fintype Bit] [DecidableEq Bit] (coin : Coins Bit)

open Classical in
/-- Bernoulli probability law on `Bool` for a single coordinate `b`. -/
def bit (b : Bit) : Law Bool where
  mass x := if x then coin.bias b else 1 - coin.bias b
  nonneg := by rintro (_ | _) <;> simp [coin.le_one, (coin.pos _).le]
  total := by simp

open Classical in
/-- Product probability law on `Table Bit` generated by independent flips of `coin`. -/
def law : Law (Table Bit) := Law.product coin.bit

open Classical in
/-- Coupled law of two independent draws from `coin.law`. -/
abbrev two := coin.law.tensor coin.law

open Classical in
/-- Permutation of `Table Bit × Table Bit` induced by `Table.swap s`. -/
private def swapped (s : Set Bit) := (involution s).toPerm (swap s)

open Classical in
/-- Swapping coordinates in `s` between two independent coin tables preserves `coin.two`. -/
theorem preserve (s : Set Bit) (e : Table Bit × Table Bit → Prop) :
    coin.two.prob (fun x => e (swap s x)) = coin.two.prob e := by
  apply coin.two.preserve (swapped s) _ e
  intro x
  change (∏ b, (coin.bit b).mass (Table.replace s x.1 x.2 b)) *
    (∏ b, (coin.bit b).mass (Table.replace s x.2 x.1 b)) =
    (∏ b, (coin.bit b).mass (x.1 b)) * (∏ b, (coin.bit b).mass (x.2 b))
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun b _ =>
    by by_cases h : b ∈ s <;> simp [Table.replace, h, mul_comm])

open Classical in
/-- Replacing coordinates in `s` using an independent copy preserves the marginal law `coin.law`. -/
theorem marginal (s : Set Bit) (e : Table Bit → Prop) :
    coin.two.prob (fun x => e (Table.replace s x.1 x.2)) = coin.law.prob e :=
  (coin.preserve s (fun x => e x.1)).trans (coin.law.tensor_first _ e)

open Classical in
/-- Events reading complementary coordinate sets `sᶜ` and `s` are independent under `coin.law`. -/
theorem independent {s : Set Bit} {e f : Table Bit → Prop}
    (he : Reads sᶜ e) (hf : Reads s f) : coin.law.Independent e f := by
  unfold Law.Independent
  rw [← coin.marginal s (fun x => e x ∧ f x)]
  simp only [he.keep, hf.replace]
  exact coin.law.tensor_both _ _ _

open Classical in
/-- If `f` reads only `s`, then an event on the `s`-resampled table is independent of `f` on the
original table. -/
theorem resample_both (s : Set Bit) {e f : Table Bit → Prop} (hf : Reads s f) :
    coin.two.prob (fun x => e (Table.replace s x.1 x.2) ∧ f x.1) = coin.law.prob e *
      coin.law.prob f := by
  rw [← coin.law.tensor_both, ← coin.preserve s (fun x => e x.1 ∧ f x.2)]
  simp only [swap, hf.replace]

open Classical in
/-- Cylinder event that every bit in `s` is `true` in the table `x`. -/
def All (s : Finset Bit) (x : Table Bit) := ∀ b ∈ s, x b = true

open Classical in
omit [Fintype Bit] [DecidableEq Bit] in
/-- The cylinder event `All s` depends only on the coordinates in `s`. -/
theorem reads_all (s : Finset Bit) : Reads (↑s) (All s) := fun _ _ he => propext
  ⟨fun h b hb => (he hb).symm.trans (h b hb), fun h b hb => (he hb).trans (h b hb)⟩

open Classical in
/-- Product of coin biases over a finite set of coordinates `s`. -/
def weight (s : Finset Bit) := ∏ b ∈ s, coin.bias b

open Classical in
/-- The probability of `All s` under `coin.law` equals `coin.weight s`. -/
theorem all_prob (s : Finset Bit) : coin.law.prob (All s) = coin.weight s := by
  unfold law All
  rw [Law.independent coin.bit (fun b x => b ∈ s → x = true)]
  have he : ∀ b,
    (coin.bit b).prob (fun x => b ∈ s → x = true) = if b ∈ s then coin.bias b else 1 := by
    intro b
    by_cases hb : b ∈ s <;> simp [hb, bit, Law.prob]
  simp [he, weight]

end Coins
end Cslib.Polyhedra.Hirsch.Layer
