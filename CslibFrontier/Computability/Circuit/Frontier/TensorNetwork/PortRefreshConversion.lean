/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshDemand
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshWidths
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireEnergyGrid
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WireWidthCover

/-!
# Uniform conversion on a fixed port graph

Choose the grid, a common tensor power, and all local tables in one coefficient field.
Every demand width then has a grouped contraction on the physical graph. Admission
uses only rational arithmetic on the announced supply widths, including the headers.

## Main definitions

* `RefreshTable` stores the widths and local maps for one direction.
* `RefreshTable.portParameterLabels` lists the indices, of type `RefreshTable.PortParameter`,
  of the base-table entries that a port map multiplies.
* `admitsRefresh` tests the normalized energy budget using rational arithmetic.

## Main results

* `RefreshTable.width_le` bounds each supplied width by the table maximum.
* `exists_uniform_binary_refresh` realizes every demand from one finite menu.
  This is the grouped identity and budget step only.

## References

* [OpenAI2026EuclideanSpectrum], “Restoring the degree”, `build/compressor.tex`
  lines 471–492, applying the conversion at lines 43–50 and 96–132. Here `|V|` is the
  paper’s `D`, `|D|` is `d_H` and the mass on an internal arc is `|V| / d₀`.
  The demand includes local self-pairs. External bundles are outside this identity.
-/

@[expose] public section

namespace Cslib.RotationMap

open Circuits.Frontier.PortRefresh
open Finset PartyTensor Circuits.Frontier.SixPartyLayout Filter

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Two layers of ordered internal ties between ports. -/
abbrev RefreshTie (V : Type) := Fin 2 × V × V

/-- The tables for a single direction of a fixed power, with their width vectors. -/
structure RefreshTable (G : RotationMap V D) (base : RefreshTie V → ℕ) (K : Type*) where
  /-- Number of terms in the base identity. -/
  count : ℕ
  /-- Supplied width for each term and arc. -/
  width : Fin count → V × D → ℕ
  /-- Local coefficient at each port. -/
  entry : (k : Fin count) → (v : V) → WireEnds tieSrc tieDst base v →
    ((e : G.PortArcs v) → BitString (width k e.val)) → K

/-- A dense tie argument is specified by its layer, its local end and the opposite
port. Each loop has a separate source and destination argument. -/
def tieEndNumbers (v : V) : Fin 2 × (V ⊕ V) ≃
    (e : RefreshTie V) × {j : Fin 2 // ![tieSrc e, tieDst e] j = v} where
  toFun
    | (t, .inl k) => ⟨(t, v, k), 0, rfl⟩
    | (t, .inr j) => ⟨(t, j, v), 1, rfl⟩
  invFun
    | ⟨(t, j, k), ⟨l, _⟩⟩ => (t, if l = 0 then .inl k else .inr j)
  left_inv := by rintro ⟨t, k | j⟩ <;> rfl
  right_inv := by
    rintro ⟨⟨t, j, k⟩, ⟨l, hl⟩⟩
    fin_cases l
    · change j = v at hl
      subst j
      rfl
    · change k = v at hl
      subst k
      rfl

omit [DecidableEq V] [DecidableEq D] in
/-- Number of demand and supply argument records in one refresh-table entry. -/
theorem card_refreshEntryFields (G : RotationMap V D) (v : V) (loopless : ∀ i, G.neighbor v i ≠ v) :
    Nat.card (((e : RefreshTie V) × {j : Fin 2 // ![tieSrc e, tieDst e] j = v}) ⊕
      G.PortArcs v) = 4 * Fintype.card V + 2 * Fintype.card D := by
  classical
  rw [Nat.card_sum, ← Nat.card_congr (tieEndNumbers v),
    ← Nat.card_congr (G.portArcNumbers v loopless)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
  omega

namespace RefreshTable

variable {G : RotationMap V D} {base : RefreshTie V → ℕ} {K : Type*} [CommSemiring K]

/-- The largest supplied width in the finite table. -/
def bound (S : RefreshTable G base K) : ℕ := univ.sup fun k => univ.sup (S.width k)

omit [DecidableEq V] [DecidableEq D] [CommSemiring K] in
/-- Each supplied arc width is bounded by the maximum over the table. -/
theorem width_le (S : RefreshTable G base K) (k : Fin S.count) (e : V × D) :
    S.width k e ≤ S.bound :=
  (le_sup (s := univ) (f := S.width k) (mem_univ e)).trans
    (le_sup (f := fun j => univ.sup (S.width j)) (mem_univ k))

/-- The one-copy entry identity on the actual half-wire fields. -/
def Represents (S : RefreshTable G base K) : Prop :=
  ∀ y, wireKernel tieSrc tieDst base y = ∑ k, ∑ z : (e : V × D) → BitString (S.width k e),
    ∏ v, S.entry k v (y v) (fun e => z e.val)

/-- One payload term of the grouped port contraction. The internal bit strings include
both the repeated selector header and the announced payload. -/
def grouped (S : RefreshTable G base K) (i₀ : D) (old : RefreshTie V → ℕ) (u s : ℕ)
    (x : (v : V) → WireEnds tieSrc tieDst old v)
    (p : V × D → ℕ) : K :=
  ∑ z : (e : V × D) → BitString (u * s + p e), ∏ v, G.portMap (u := u) (s := s) i₀ S.width p
    (fun i k v => S.entry k v (demandSlice (u := u) tieSrc tieDst old base x i v))
    v (fun e => z e.val)

open scoped Classical in
private theorem grouped_admitted (S : RefreshTable G base K) (hS : S.Represents)
    (conn : G.toSimpleGraph.Connected) (i₀ : D)
    (old : RefreshTie V → ℕ) {u s : ℕ}
    (hs : S.count ≤ 2 ^ s) (fits : ∀ a, old a ≤ ∑ _ : Fin u, base a)
    (admit : (V × D → ℕ) → Bool)
    (hcost : ∀ seq : Fin u → Fin S.count, admit (fun e => u * s + payloadWidth S.width seq e))
    (x : (v : V) → WireEnds tieSrc tieDst old v) :
    wireKernel tieSrc tieDst old x = ∑ p ∈ univ.filter
      (fun p : V × D → Fin (u * S.bound + 1) => admit (fun e => u * s + (p e).val)),
      S.grouped i₀ old u s x (fun e => (p e).val) := by
  classical
  rw [G.wireKernel_eq_grouped_ports conn i₀ tieSrc tieDst old base fits x S.width
    S.width_le hs S.entry hS]
  symm
  apply sum_subset (filter_subset _ _)
  intro p hp hout
  unfold grouped
  rw [G.contract_portMap conn i₀ _ _ hs]
  apply sum_eq_zero
  intro y _
  exact (hout (mem_filter.mpr ⟨hp, by simpa only [y.1.property] using hcost y.1.val⟩)).elim

omit [DecidableEq D] [CommSemiring K] in
/-- The index of one base-table entry: a term, the port where it is evaluated, and the demand
and supply arguments at that port. -/
structure PortParameter (S : RefreshTable G base K) where
  /-- The selected base term. -/
  term : Fin S.count
  /-- The port at which the table is evaluated. -/
  port : V
  /-- The demand bits at the port. -/
  demand : WireEnds tieSrc tieDst base port
  /-- The supply bits on the incident arcs. -/
  supply : (e : G.PortArcs port) → BitString (S.width term e.val)

section Labels

variable (S : RefreshTable G base K) (i₀ : D) {u s : ℕ} (old : RefreshTie V → ℕ)
  (payload : V × D → ℕ) (y : (v : V) → WireEnds tieSrc tieDst old v) (v : V)
  (bits : (e : G.PortArcs v) → BitString (u * s + payload e.val))

omit [DecidableEq D] [CommSemiring K] in
/-- The base-table entries that the port map at `v` multiplies, in copy order, or `none` when
its selector checks fail. Copy `i` reads the `i`-th demand slice of `y` and the `i`-th supply
slice of each incident word. -/
def portParameterLabels : Option (Fin u → S.PortParameter) :=
  (G.packedPortEntries i₀ S.width payload v bits).map fun entries i =>
    ⟨(entries i).term, v, demandSlice (u := u) tieSrc tieDst old base y i v, (entries i).supply⟩

omit [DecidableEq D] [CommSemiring K] in
/-- `portParameterLabels` for the demand family that is `exterior` at `v` and all-`false`
elsewhere. The decoder at `v` reads only the word at `v`. -/
def portParameterLabelsAt (exterior : WireEnds tieSrc tieDst old v) :
    Option (Fin u → S.PortParameter) :=
  S.portParameterLabels i₀ old payload (Function.update (fun _ _ _ _ => false) v exterior) v bits

omit [DecidableEq D] [CommSemiring K] in
/-- The port map is the product of the base-table entries at its decoded labels, and zero when
the selector checks fail. -/
theorem portMap_eq_evalEntry [CommMonoid K] [Zero K] :
    G.portMap (u := u) (s := s) i₀ S.width payload
        (fun i k j z => S.entry k j (demandSlice (u := u) tieSrc tieDst old base y i j) z) v bits =
      evalEntry (fun a => S.entry a.term a.port a.demand a.supply)
        (S.portParameterLabels i₀ old payload y v bits) := by
  unfold portParameterLabels portMap
  cases G.packedPortEntries i₀ S.width payload v bits <;> rfl

end Labels

end RefreshTable

/-- Exact admission budget for internal arcs, normalized by the old mass. -/
def admitsRefresh (d₀ : ℕ) (rate : ℚ) (A : ℕ) (old : RefreshTie V → ℕ)
    (w : V × D → ℕ) : Bool :=
  decide (∑ e, (w e : ℚ) ^ 2 / ((Fintype.card V : ℚ) / d₀) ≤
    rate * (∑ a, (old a : ℚ) ^ 2) + A)

omit [DecidableEq V] [DecidableEq D] in
/-- Exact rational admission is equivalent to the normalized real energy inequality. -/
theorem admitsRefresh_iff (d₀ : ℕ) (rate : ℚ) (A : ℕ) (old : RefreshTie V → ℕ)
    (w : V × D → ℕ) :
    admitsRefresh d₀ rate A old w = true ↔
      (∑ e, (w e : ℝ) ^ 2 / ((Fintype.card V : ℝ) / d₀)) ≤
        (rate : ℝ) * (∑ a, (old a : ℝ) ^ 2) + A := by
  rw [admitsRefresh, decide_eq_true_eq]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

omit [DecidableEq V] [DecidableEq D] in
private theorem energy_inv (q : ℝ) (w : V × D → ℕ) :
    WireEnergyGrid.energy (fun _ => 1 / q) w = ∑ e, (w e : ℝ) ^ 2 / q := by
  apply sum_congr rfl
  intro e _
  ring

open scoped Classical in
/-- The uniform binary port conversion. The rational rate is strictly below the
requested coefficient. The grid, coefficient field and additive cost are fixed before the
old demand. All admitted contractions use the same finite menu of tables. -/
theorem exists_uniform_binary_refresh {𝕜 : Type} [Field 𝕜] (𝒯 : TableFields 𝕜)
    {G : RotationMap V D} (conn : G.toSimpleGraph.Connected)
    (i₀ : D) {γ : ℝ} (hγ : 0 ≤ γ)
    (hG : G.HasWirePoincareBound 𝕜 γ)
    {d₀ : ℕ} (hd : 0 < d₀) {H : ℝ} (hH : 2 * γ * d₀ / Fintype.card D < H) :
    ∃ (B n d : ℕ) (S : (z : RefreshTie V → Fin (B + 1)) →
        RefreshTable G (fun a => n * (z a).val) (𝒯.carrier d)) (rate : ℚ) (A : ℕ),
      0 < B ∧ 0 < n ∧ 0 < d ∧ 2 * γ * d₀ / Fintype.card D < rate ∧ (rate : ℝ) < H ∧
      (∀ z, (S z).count ≤ 2 ^ n ∧ (S z).Represents) ∧
      ∀ old : RefreshTie V → ℕ, let M := univ.sup old
        let u := WireEnergyGrid.copies M B n
        ∃ z : RefreshTie V → Fin (B + 1),
          (∀ a, (z a).val = WireEnergyGrid.direction (old a) M B n) ∧
          (∀ a, old a ≤ ∑ _ : Fin u, n * (z a).val) ∧
          ∀ x, wireKernel tieSrc tieDst old x = ∑ p ∈ univ.filter
              (fun p : V × D → Fin (u * (S z).bound + 1) =>
                admitsRefresh d₀ rate A old (fun e => u * n + (p e).val)),
            (S z).grouped i₀ old u n x (fun e => (p e).val) := by
  classical
  let : Nonempty V := conn.nonempty
  let : Nonempty D := ⟨i₀⟩
  obtain ⟨rate, hr, hrH⟩ := exists_rat_btwn hH
  obtain ⟨h, hh, hhH⟩ := exists_between hr
  obtain ⟨C, _, hc⟩ := eventually_exists_refresh_cover 𝒯 hγ hG hd hh
  let q := (Fintype.card V : ℝ) / d₀
  have hq : 0 < q :=
    div_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hd)
  let M (b : RefreshTie V → ℕ) := univ.sup b
  have hM (b : RefreshTie V → ℕ) : (M b : ℝ) ^ 2 ≤ WireEnergyGrid.energy (fun _ => 1) b := by
    obtain ⟨a, ha, ham⟩ := exists_mem_eq_sup univ univ_nonempty b
    simp only [M, ham, WireEnergyGrid.energy, one_mul]
    exact single_le_sum (fun i _ => sq_nonneg (b i : ℝ)) ha
  obtain ⟨B, hB, hg⟩ := WireEnergyGrid.exists_grid_of_energy_slack (C := C)
    (fun _ : RefreshTie V => 1)
    (fun _ : V × D => 1 / q) (fun _ => by positivity) M
    (fun b e => le_sup (s := univ) (f := b) (mem_univ e)) hM hhH
  let dirs (z : RefreshTie V → Fin (B + 1)) (a : RefreshTie V) := (z a).val
  obtain ⟨n, hn, d, m, w, hd', hm, hw, hcov⟩ :=
    ((eventually_ge_atTop 1).and (hc dirs 1 zero_lt_one)).exists
  choose L hL using fun z => binaryWireProduct_coveredBy_iff.mp (hcov z)
  let S (z : RefreshTie V → Fin (B + 1)) :
      RefreshTable G (fun a => n * (z a).val) (𝒯.carrier d) :=
    ⟨m z, w z, L z⟩
  have hcount (z) : (S z).count ≤ 2 ^ n := by
    have he : (m z : ℝ) ≤ (2 : ℝ) ^ n := by simpa using hm z
    exact_mod_cast he
  obtain ⟨A, _, ha⟩ := hg n hn
  refine ⟨B, n, d, S, rate, ⌈A⌉₊, hB, hn, hd', hr, hrH, fun z => ⟨hcount z, hL z⟩,
    fun old => ?_⟩
  let u := WireEnergyGrid.copies (M old) B n
  obtain ⟨hz, hfit, hbudget⟩ := ha old
  let z (a : RefreshTie V) : Fin (B + 1) :=
    ⟨WireEnergyGrid.direction (old a) (M old) B n, Nat.lt_succ_of_le (hz a)⟩
  have fits (a) : old a ≤ ∑ _ : Fin u, n * (z a).val := by simpa [z, u] using hfit a
  refine ⟨z, fun _ => rfl, fits, fun x => (S z).grouped_admitted (hL z) conn i₀ old
    (hcount z) fits _ (fun seq => ?_) x⟩
  rw [admitsRefresh_iff]
  refine le_trans ?_ (add_le_add le_rfl (Nat.le_ceil A))
  rw [← energy_inv q]
  have one_energy (b : RefreshTie V → ℕ) : WireEnergyGrid.energy (fun _ => 1) b =
      ∑ a, (b a : ℝ) ^ 2 := by simp [WireEnergyGrid.energy]
  rw [← one_energy]
  apply hbudget
  have he := WireWidthCover.sum_width_energy (q := fun _ : V × D => q) (fun _ => hq)
    (fun i e => (w z (seq i) e : ℝ)) (fun _ => 1) (fun _ => zero_le_one)
    (fun i => hw z (seq i))
  rw [energy_inv]
  simpa only [Nat.cast_one, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, payloadWidth, Nat.cast_sum, WireEnergyGrid.energy, Nat.cast_mul, mul_pow, mul_assoc]
    using he

end Cslib.RotationMap
