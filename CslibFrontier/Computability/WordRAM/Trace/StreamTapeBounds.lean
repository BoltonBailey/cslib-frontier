/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamTapeInput
import CslibFrontier.Computability.WordRAM.Call

/-!
# A global word bound for the initialized native command writer

A checked append cannot exceed the space reserved at its begin command. Every command
advances the current chunk limit by at most one chunk, including on malformed tapes.
A single bound on that address span implies the fit conditions at every prefix.

## Main results

* `initialTape_prefix`: the prefix word and address bounds for the initialized state.
* `writeTapeCode_initialized`: the fixed native writer's linear clock from these bounds.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

open DispatchReg

local notation "core" => Data.comap bank

private structure Params (n : ℕ) (x : Data 19) : Prop where
  width : (core x).regs Reg.width = headerWidth n
  chunk : (core x).regs Reg.chunk = n / 8
  largest : (core x).regs Reg.largest = 1 + headerWidth n + n.sqrt
  one : (core x).regs Reg.one = 1
  cap : x.regs DispatchReg.cap = n.sqrt
  zero : x.regs DispatchReg.zero = 0
  two : x.regs DispatchReg.two = 2
  three : x.regs DispatchReg.three = 3

private structure Shape (n top : ℕ) (x : Data 19) : Prop where
  cursor : (core x).regs Reg.cursor ≤ (core x).regs Reg.limit
  length : (core x).regs Reg.len ≤ n.sqrt
  header : (core x).regs Reg.header + headerWidth n ≤ (core x).regs Reg.limit
  pending : x.regs active = 1 →
    (core x).regs Reg.cursor = (core x).regs Reg.header + headerWidth n + (core x).regs Reg.len ∧
      (core x).regs Reg.header + headerWidth n + n.sqrt ≤ (core x).regs Reg.limit
  limit : (core x).regs Reg.limit ≤ top

private theorem dispatch_core_params (x : Data 19) (r : Reg)
    (hr : r = Reg.width ∨ r = Reg.chunk ∨ r = Reg.largest ∨ r = Reg.one) :
    (core (dispatchData x)).regs r = (core x).regs r := by
  have hb : (core (openData x)).regs r = (core x).regs r := by
    rw [openData_core]
    rcases hr with rfl | rfl | rfl | rfl <;> apply beginData_reg <;> decide
  have hd : (core (bitData x)).regs r = (core x).regs r := by
    rw [bitData_core]
    rcases hr with rfl | rfl | rfl | rfl <;> apply appendData_reg <;> decide
  have he : (core (endData x)).regs r = (core x).regs r := by
    rw [endData_core]
    rcases hr with rfl | rfl | rfl | rfl <;> apply closeData_reg <;> decide
  have hf : core (x.set failed 1) = core x :=
    Data.comap_set_of_forall_ne (f := bank) _ _ _ (by decide)
  unfold dispatchData
  split
  · rfl
  · split
    · split
      · exact hb
      · rw [hf]
    · split
      · split
        · exact hd
        · rw [hf]
      · split
        · split
          · exact he
          · rw [hf]
        · rw [hf]

private theorem dispatch_params {n : ℕ} (x : Data 19) (h : Params n x) :
    Params n (dispatchData x) := by
  refine ⟨(dispatch_core_params x _ (.inl rfl)).trans h.width,
    (dispatch_core_params x _ (.inr (.inl rfl))).trans h.chunk,
    (dispatch_core_params x _ (.inr (.inr (.inl rfl)))).trans h.largest,
    (dispatch_core_params x _ (.inr (.inr (.inr rfl)))).trans h.one,
    ?_, ?_, ?_, ?_⟩
  · exact (dispatchData_external x (outside_bank (by decide)) (by decide) (by decide)).trans h.cap
  · exact (dispatchData_external x (outside_bank (by decide)) (by decide) (by decide)).trans h.zero
  · exact (dispatchData_external x (outside_bank (by decide)) (by decide) (by decide)).trans h.two
  · exact (dispatchData_external x (outside_bank (by decide)) (by decide) (by decide)).trans h.three

private theorem begin_shape {n top : ℕ} (x : Data 19) (hp : Params n x) (hs : Shape n top x)
    (hrec : 1 + headerWidth n + n.sqrt ≤ n / 8) : Shape n (top + n / 8) (openData x) := by
  obtain ⟨_, hheader, hcursor, hlen, hlim⟩ := beginData_fields (core x)
  have hpost : (beginData (core x)).regs Reg.limit ≤ top + n / 8 := by
    rw [hlim, hp.chunk]
    split <;> have h := hs.limit <;> omega
  have hroom : beginAddress (core x) + 1 + headerWidth n + n.sqrt ≤
      (beginData (core x)).regs Reg.limit := by
    rw [hlim, beginAddress, hp.chunk]
    split <;> have h := hp.largest <;> omega
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  · rw [openData_core, hcursor, hp.width]
    omega
  · rw [openData_core, hlen]
    omega
  · rw [openData_core, hheader]
    omega
  · rw [openData_core, hcursor, hheader, hp.width, hlen, Nat.add_zero]
    exact ⟨rfl, hroom⟩
  · rwa [openData_core]

private theorem append_shape {n top : ℕ} (x : Data 19) (hp : Params n x) (hs : Shape n top x)
    (ha : x.regs active = 1) (hl : (core x).regs Reg.len < x.regs cap) :
    Shape n (top + n / 8) (bitData x) := by
  obtain ⟨hc, hh⟩ := hs.pending ha
  obtain ⟨_, hnext, hlen⟩ := appendData_fields (core x)
  have hheader : (appendData (core x)).regs Reg.header = (core x).regs Reg.header := by
    apply appendData_reg <;> decide
  have hlimit : (appendData (core x)).regs Reg.limit = (core x).regs Reg.limit := by
    apply appendData_reg <;> decide
  rw [hp.cap] at hl
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  · rw [bitData_core, hnext, hlimit, hc]
    omega
  · rw [bitData_core, hlen]
    omega
  · rw [bitData_core, hheader, hlimit]
    exact hs.header
  · rw [bitData_core, hnext, hheader, hlen, hlimit, hc]
    exact ⟨by omega, hh⟩
  · rw [bitData_core, hlimit]
    exact hs.limit.trans (by omega)

private theorem end_shape {n top : ℕ} (x : Data 19) (hs : Shape n top x) :
    Shape n (top + n / 8) (endData x) := by
  have he (r : Reg) (hr : r = Reg.cursor ∨ r = Reg.len ∨ r = Reg.header ∨ r = Reg.limit) :
      (core (endData x)).regs r = (core x).regs r := by
    rw [endData_core]
    rcases hr with rfl | rfl | rfl | rfl <;> apply closeData_reg <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [he _ (.inl rfl), he _ (.inr (.inr (.inr rfl)))]
    exact hs.cursor
  · rw [he _ (.inr (.inl rfl))]
    exact hs.length
  · rw [he _ (.inr (.inr (.inl rfl))), he _ (.inr (.inr (.inr rfl)))]
    exact hs.header
  · simp [endData]
  · rw [he _ (.inr (.inr (.inr rfl)))]
    exact hs.limit.trans (by omega)

private theorem rejected_shape {n top : ℕ} (x : Data 19) (hs : Shape n top x) :
    Shape n (top + n / 8) (x.set failed 1) := by
  have hf : core (x.set failed 1) = core x :=
    Data.comap_set_of_forall_ne (f := bank) _ _ _ (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hf]
    exact hs.cursor
  · rw [hf]
    exact hs.length
  · rw [hf]
    exact hs.header
  · rw [hf]
    simpa [Function.update_of_ne (show active ≠ failed by decide)] using hs.pending
  · rw [hf]
    exact hs.limit.trans (by omega)

private theorem dispatch_shape {n top : ℕ} (x : Data 19) (hp : Params n x) (hs : Shape n top x)
    (hrec : 1 + headerWidth n + n.sqrt ≤ n / 8) : Shape n (top + n / 8) (dispatchData x) := by
  unfold dispatchData
  split
  · exact ⟨hs.cursor, hs.length, hs.header, hs.pending, hs.limit.trans (by omega)⟩
  · split
    · split
      · exact begin_shape x hp hs hrec
      · exact rejected_shape x hs
    · split
      · split
        · rename_i hb
          exact append_shape x hp hs hb.1 hb.2.1
        · exact rejected_shape x hs
      · split
        · split
          · exact end_shape x hs
          · exact rejected_shape x hs
        · exact rejected_shape x hs

private theorem params_feed {n : ℕ} (x : Data 23) (hp : Params n (x.comap tapeBank)) :
    Params n ((readPairData x).comap tapeBank) := by
  have ⟨ah, ac, al, ao, ap, az, atw, ath⟩ := hp
  simp only [Data.comap_regs] at ah ac al ao ap az atw ath
  constructor <;> wram_simp [Data.comap_regs, readPairData] <;> assumption

private theorem shape_feed {n top : ℕ} (x : Data 23) (hs : Shape n top (x.comap tapeBank)) :
    Shape n top ((readPairData x).comap tapeBank) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [Data.comap_regs, readPairData]
    exact hs.cursor
  · wram_simp [Data.comap_regs, readPairData]
    exact hs.length
  · wram_simp [Data.comap_regs, readPairData]
    exact hs.header
  · wram_simp [Data.comap_regs, readPairData]
    exact hs.pending
  · wram_simp [Data.comap_regs, readPairData]
    exact hs.limit

private theorem step_params {n : ℕ} (x : Data 23) (hp : Params n (x.comap tapeBank)) :
    Params n ((tapeStep x).comap tapeBank) := by
  rw [tapeStep_handler]
  exact dispatch_params _ (params_feed x hp)

private theorem tape_params {n : ℕ} (k : ℕ) (x : Data 23) (hp : Params n (x.comap tapeBank)) :
    Params n ((tapeData k x).comap tapeBank) := by
  induction k generalizing x with
  | zero => exact hp
  | succ k ih => exact ih (tapeStep x) (step_params x hp)

private theorem tape_shape {n top : ℕ} (k : ℕ) (x : Data 23)
    (hp : Params n (x.comap tapeBank)) (hs : Shape n top (x.comap tapeBank))
    (hrec : 1 + headerWidth n + n.sqrt ≤ n / 8) :
    Shape n (top + k * (n / 8))
      ((tapeData k x).comap tapeBank) := by
  induction k generalizing x top with
  | zero => simpa only [Nat.zero_mul, Nat.add_zero, tapeData] using hs
  | succ k ih =>
    have hs' : Shape n (top + n / 8) ((tapeStep x).comap tapeBank) := by
      rw [tapeStep_handler]
      exact dispatch_shape _ (params_feed x hp) (shape_feed x hs) hrec
    rw [show top + (k + 1) * (n / 8) = top + n / 8 + k * (n / 8) by
      rw [Nat.add_mul, Nat.one_mul]
      omega]
    exact ih (top := top + n / 8) (tapeStep x) (step_params x hp) hs'

open TapeReg

private theorem initial_params (n b a t : ℕ) (m : ℕ → ℕ) :
    Params n ((initialTape n b a t m).comap tapeBank) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem initial_shape (n b a t : ℕ) (m : ℕ → ℕ) (h : headerWidth n ≤ n / 8) :
    Shape n (b + n / 8) ((initialTape n b a t m).comap tapeBank) := by
  refine ⟨?_, ?_, ?_, ?_, le_rfl⟩
  · change b ≤ b + n / 8
    omega
  · exact Nat.zero_le _
  · change 0 + headerWidth n ≤ b + n / 8
    omega
  · change 0 = 1 → _
    intro h
    contradiction

/-- Reading a command preserves the initialized length cap at every step. -/
theorem initialTape_fed_cap (n b a t i : ℕ) (m : ℕ → ℕ) :
    ((readPairData (tapeData i (initialTape n b a t m))).comap tapeBank).regs cap = n.sqrt :=
  (params_feed _ (tape_params i _ (initial_params n b a t m))).cap

/-- The physical writer reaches the bounded arithmetic regime at every initialized tape
prefix. Only the output reservation needs a word bound for these prefix invariants. -/
theorem initialTape_prefix (w n b a t : ℕ) (m : ℕ → ℕ) (hn : 4096 ≤ n)
    (hfit : Fits w (b + (t + 2) * (n / 8) + 1))
    (i : ℕ) (hi : i < t) :
    let state := tapeData i (initialTape n b a t m)
    HandlerBounds w ((readPairData state).comap tapeBank) ∧
      state.regs (tapeBank (bank Reg.width)) ≤ headerWidth n := by
  let x := initialTape n b a t m
  let state := tapeData i x
  let fed := (readPairData state).comap tapeBank
  have hrec : 1 + headerWidth n + n.sqrt ≤ n / 8 := by
    have := maxRecord_half n hn
    omega
  have hp := initial_params n b a t m
  have hs := initial_shape n b a t m (by omega)
  have hps := tape_params i x hp
  have hss := tape_shape i x hp hs hrec
  have hpf : Params n fed := params_feed state hps
  have hsf : Shape n (b + (i + 1) * (n / 8)) fed := by
    have hf := shape_feed state hss
    rw [show b + (i + 1) * (n / 8) = b + n / 8 + i * (n / 8) by
      rw [Nat.add_mul, Nat.one_mul]
      omega]
    exact hf
  have hlim : (core fed).regs Reg.limit + n / 8 ≤ b + (t + 2) * (n / 8) := by
    have ht := Nat.mul_le_mul_right (n / 8) (show i + 1 + 1 ≤ t + 2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at ht
    have := hsf.limit
    omega
  have hcap : n.sqrt ≤ n / 8 := by omega
  constructor
  · refine ⟨hsf.cursor, ?_, ?_, ?_, ?_, ?_, hpf.one, hpf.zero, hpf.two, hpf.three⟩
    · change 1 + (core fed).regs Reg.width ≤ (core fed).regs Reg.largest
      rw [hpf.width, hpf.largest]
      omega
    · change (core fed).regs Reg.largest ≤ (core fed).regs Reg.chunk
      rwa [hpf.largest, hpf.chunk]
    · change Fits w ((core fed).regs Reg.limit + (core fed).regs Reg.chunk)
      rw [hpf.chunk]
      exact hfit.of_le (by omega)
    · have := hsf.length
      exact hfit.of_le (show (core fed).regs Reg.len + 1 ≤ _ by omega)
    · change Fits w ((core fed).regs Reg.header + (core fed).regs Reg.width)
      rw [hpf.width]
      have := hsf.header
      exact hfit.of_le (by omega)
  · exact hps.width.le

/-- The initialized fixed command writer has a linear native clock, with a single capacity
bound and no separately supplied prefix invariants. -/
theorem writeTapeCode_initialized (w n b a t : ℕ) (m : ℕ → ℕ) (dst : Fin 23)
    (hn : 4096 ≤ n) (hsep : a + 2 * t ≤ b)
    (hfit : Fits w (b + (t + 2) * (n / 8) + 1)) :
    let x := initialTape n b a t m
    let output := tapeData t x
    ExecWithin w (writeTapeCode dst) x (output.set dst (tapeVerdict output))
      ((6 * headerWidth n + 23) * t + 6) :=
  writeTapeCode_exec w (headerWidth n) t _ dst
    (hfit.lt_of_pow_le (k := 0) (by simp)).ne' rfl (fun _ => rfl) rfl
    (fun _ => hfit.of_le (show a + 2 * t ≤ _ by omega))
    (fun i hi => (initialTape_prefix w n b a t m hn hfit i hi).1)
    (fun i hi => (initialTape_prefix w n b a t m hn hfit i hi).2)

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
