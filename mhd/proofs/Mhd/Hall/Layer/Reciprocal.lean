import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Periodic reciprocal material on integer tick coordinates

A period has `C` equal phase bins of `W` ticks each. Heights are measured in
fixed reciprocal units. The endpoint formula counts whole periods, whole
bins of the last period and the remaining ticks of the current bin.
Only the bounding profiles must repeat. The enclosed material can vary
within each tick, and the values at tick boundaries are immaterial.
-/

namespace Mhd.HallLayer.Reciprocal

open Finset MeasureTheory

/-- Accumulated height from tick zero up to, but excluding, tick `t`. -/
def primitive (C W : ℕ) (h : ℕ → ℕ) (t : ℕ) : ℕ :=
  (t / W / C) * (∑ i ∈ range C, h i) * W +
    (∑ i ∈ range (t / W % C), h i) * W + t % W * h (t / W % C)

variable {C W len : ℕ} {lo hi : ℕ → ℕ} {H : ℝ → ℝ}

private theorem sum_blocks (f : ℕ → ℕ) (B t : ℕ) :
    ∑ i ∈ range t, f i =
      (∑ j ∈ range (t / B), ∑ i ∈ range B, f (B * j + i)) +
        ∑ i ∈ range (t % B), f (B * (t / B) + i) := by
  have blocks (k : ℕ) : ∑ i ∈ range (B * k), f i =
      ∑ j ∈ range k, ∑ i ∈ range B, f (B * j + i) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
  rw [← blocks, ← sum_range_add, Nat.div_add_mod]

private theorem sum_periodic (hC : 0 < C) (h : ℕ → ℕ) (t : ℕ) :
    ∑ i ∈ range t, h (i % C) =
      (t / C) * (∑ i ∈ range C, h i) + ∑ i ∈ range (t % C), h i := by
  have block (j k : ℕ) (hk : k ≤ C) :
      ∑ i ∈ range k, h ((C * j + i) % C) = ∑ i ∈ range k, h i := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hk)]
  rw [sum_blocks _ C]
  simp only [block _ C le_rfl, block _ _ (Nat.mod_lt t hC).le, sum_const, card_range,
    smul_eq_mul]

private theorem sum_ticks (hW : 0 < W) (h : ℕ → ℕ) (t : ℕ) :
    ∑ i ∈ range t, h (i / W) =
      (∑ i ∈ range (t / W), h i) * W + t % W * h (t / W) := by
  have block (j k : ℕ) (hk : k ≤ W) :
      ∑ i ∈ range k, h ((W * j + i) / W) = k * h j := by
    calc
      _ = ∑ _i ∈ range k, h j := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [Nat.mul_add_div hW, Nat.div_eq_of_lt ((mem_range.mp hi).trans_le hk), add_zero]
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  rw [sum_blocks _ W]
  simp only [block _ W le_rfl, block _ _ (Nat.mod_lt t hW).le, ← mul_sum]
  rw [mul_comm W]

/-- The closed endpoint formula agrees with direct tick-by-tick integration. -/
theorem primitive_eq_sum (hC : 0 < C) (hW : 0 < W) (h : ℕ → ℕ) (t : ℕ) :
    primitive C W h t = ∑ i ∈ range t, h (i / W % C) := by
  rw [sum_ticks hW (fun j ↦ h (j % C)), sum_periodic hC, add_mul]
  rfl

/-- Nonnegative heights make forward endpoint subtraction safe. -/
theorem primitive_mono (hC : 0 < C) (hW : 0 < W) (h : ℕ → ℕ) :
    Monotone (primitive C W h) := by
  intro a b hab
  rw [primitive_eq_sum hC hW, primitive_eq_sum hC hW]
  exact sum_le_sum_of_subset (range_mono hab)

/-- Difference in naturals is exact on every forward interval, including
intervals crossing an arbitrary number of period boundaries. -/
theorem primitive_sub_eq_sum (hC : 0 < C) (hW : 0 < W) (h : ℕ → ℕ) (a len : ℕ) :
    primitive C W h (a + len) - primitive C W h a =
      ∑ i ∈ range len, h ((a + i) / W % C) := by
  rw [primitive_eq_sum hC hW, primitive_eq_sum hC hW, sum_range_add, Nat.add_sub_cancel_left]

/-- Strictly positive bin heights give strictly positive resistance on each
nonempty interval. -/
theorem primitive_sub_pos (hC : 0 < C) (hW : 0 < W) (hlen : 0 < len)
    (hlo : ∀ i < C, 0 < lo i) (a : ℕ) :
    0 < primitive C W lo (a + len) - primitive C W lo a := by
  rw [primitive_sub_eq_sum hC hW]
  exact sum_pos (fun i _ ↦ hlo _ (Nat.mod_lt _ hC)) ⟨0, mem_range.mpr hlen⟩

/-- A reciprocal material in tick coordinates, with integrable variation
inside the repeated phase bands. -/
structure Compatible (C W : ℕ) (lo hi : ℕ → ℕ) (H : ℝ → ℝ) : Prop where
  integrable : ∀ i : ℕ, IntervalIntegrable H volume (i : ℝ) ↑(i + 1)
  band : ∀ i : ℕ, ∀ x ∈ Set.Ioo (i : ℝ) ↑(i + 1),
    (lo (i / W % C) : ℝ) ≤ H x ∧ H x ≤ (hi (i / W % C) : ℝ)

theorem Compatible.tick_bounds (hH : Compatible C W lo hi H) (i : ℕ) :
    (lo (i / W % C) : ℝ) ≤ (∫ x in (i : ℝ)..↑(i + 1), H x) ∧
      (∫ x in (i : ℝ)..↑(i + 1), H x) ≤ (hi (i / W % C) : ℝ) := by
  have hle : (i : ℝ) ≤ ↑(i + 1) := Nat.cast_le.mpr (Nat.le_succ i)
  have hlo := intervalIntegral.integral_mono_on_of_le_Ioo hle
    (intervalIntegrable_const (c := (lo (i / W % C) : ℝ))) (hH.integrable i)
    (fun x hx ↦ (hH.band i x hx).1)
  have hhi := intervalIntegral.integral_mono_on_of_le_Ioo hle
    (hH.integrable i) (intervalIntegrable_const (c := (hi (i / W % C) : ℝ)))
    (fun x hx ↦ (hH.band i x hx).2)
  simpa only [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
    smul_eq_mul, one_mul] using And.intro hlo hhi

/-- Endpoint differences enclose the true reciprocal integral for every
material consistent with the phase bands. -/
theorem integral_bounds (hC : 0 < C) (hW : 0 < W) (hH : Compatible C W lo hi H) (a len : ℕ) :
    ((primitive C W lo (a + len) - primitive C W lo a : ℕ) : ℝ) ≤
        (∫ x in (a : ℝ)..↑(a + len), H x) ∧
      (∫ x in (a : ℝ)..↑(a + len), H x) ≤
        ((primitive C W hi (a + len) - primitive C W hi a : ℕ) : ℝ) := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ ↦ ((a + i : ℕ) : ℝ)) (n := len) (fun i _ ↦ hH.integrable (a + i))
  rw [Nat.add_zero] at hsum
  rw [primitive_sub_eq_sum hC hW, primitive_sub_eq_sum hC hW, Nat.cast_sum, Nat.cast_sum, ← hsum]
  exact ⟨sum_le_sum fun i _ ↦ (hH.tick_bounds (a + i)).1,
    sum_le_sum fun i _ ↦ (hH.tick_bounds (a + i)).2⟩

/-- The reciprocal average on a link of positive tick length is bounded
by the two primitive differences divided by this same length. -/
theorem average_bounds (hC : 0 < C) (hW : 0 < W) (hlen : 0 < len)
    (hH : Compatible C W lo hi H) (a : ℕ) :
    ((primitive C W lo (a + len) - primitive C W lo a : ℕ) : ℝ) / len ≤
        (∫ x in (a : ℝ)..↑(a + len), H x) / len ∧
      (∫ x in (a : ℝ)..↑(a + len), H x) / len ≤
        ((primitive C W hi (a + len) - primitive C W hi a : ℕ) : ℝ) / len := by
  have hlen' : (0 : ℝ) < len := Nat.cast_pos.mpr hlen
  have h := integral_bounds hC hW hH a len
  exact ⟨div_le_div_of_nonneg_right h.1 hlen'.le, div_le_div_of_nonneg_right h.2 hlen'.le⟩

/-- The piecewise constant reciprocal material on nonnegative tick coordinates. -/
noncomputable def step (C W : ℕ) (h : ℕ → ℕ) (x : ℝ) : ℝ :=
  h (⌊x⌋₊ / W % C)

/-- Any choice of an enclosed height per bin gives a compatible material.
For ordered bounds either endpoint profile is such a choice. -/
theorem step_compatible (hC : 0 < C) (h : ℕ → ℕ)
    (hb : ∀ i < C, lo i ≤ h i ∧ h i ≤ hi i) :
    Compatible C W lo hi (step C W h) := by
  have hstep (i : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (i : ℝ) ↑(i + 1)) :
      step C W h x = (h (i / W % C) : ℝ) := by
    have hx' : x < (i : ℝ) + 1 := by simpa only [Nat.cast_add, Nat.cast_one] using hx.2
    rw [step, Nat.floor_eq_on_Ico i x ⟨hx.1.le, hx'⟩]
  constructor
  · intro i
    apply IntervalIntegrable.congr_uIoo (intervalIntegrable_const (c := (h (i / W % C) : ℝ)))
    rw [Set.uIoo_of_le (Nat.cast_le.mpr (Nat.le_succ i))]
    exact fun x hx ↦ (hstep i x hx).symm
  · intro i x hx
    rw [hstep i x hx]
    have hh := hb (i / W % C) (Nat.mod_lt _ hC)
    exact ⟨Nat.cast_le.mpr hh.1, Nat.cast_le.mpr hh.2⟩

/-- For an exact piecewise constant profile the enclosed integral is attained. -/
theorem integral_step (hC : 0 < C) (hW : 0 < W) (h : ℕ → ℕ) (a len : ℕ) :
    (∫ x in (a : ℝ)..↑(a + len), step C W h x) =
      ((primitive C W h (a + len) - primitive C W h a : ℕ) : ℝ) := by
  have hh : Compatible C W h h (step C W h) :=
    step_compatible hC h fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hb := integral_bounds hC hW hh a len
  exact le_antisymm hb.2 hb.1

end Mhd.HallLayer.Reciprocal
