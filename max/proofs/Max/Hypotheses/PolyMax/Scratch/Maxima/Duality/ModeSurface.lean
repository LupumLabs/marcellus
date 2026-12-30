import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModePositiveLine

/-! # A bivariate polynomial for the paired source sign

The eight weights enter linearly. The divided difference cancels exactly,
leaving a polynomial in x and y. The cancellation is justified first away
from the diagonal. Nonnegativity then extends to the whole closed quadrant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeSurface

open Angular ModeChord ModePositiveLine Filter Topology

set_option autoImplicit false
noncomputable section

/-- The divided difference of the force numerator. -/
def step (W : Weights) (x y : ℝ) :=
  W.m * (x + y) * (x ^ 2 + y ^ 2 - 1) + 2 * W.n * (x ^ 2 + x * y + y ^ 2)

/-- Numerator after removing x-y. -/
def delta (W : Weights) (x y : ℝ) :=
  step W x y * D y ^ 3 -
    gradient W y * (x + y) * (D x ^ 2 + D x * D y + D y ^ 2)

/-- Polynomial support on the quadrant. -/
def surface (W : Weights) (x y : ℝ) :=
  (1 + x * y) * (numerator W.a W.b W.c x * D y ^ 5 +
    numerator W.u W.v W.w y * D x ^ 5) +
  2 * x * y * D x ^ 2 * D y ^ 2 * delta W x y

variable {x y : ℝ} {W : Weights}

theorem cancel (W : Weights) (x y : ℝ) :
    gradient W x * D y ^ 3 - gradient W y * D x ^ 3 = (x - y) * delta W x y := by
  have h : gradient W x - gradient W y = (x - y) * step W x y := by
    unfold step ModePositiveLine.gradient
    ring
  have k : D x ^ 3 - D y ^ 3 =
      (x - y) * ((x + y) * (D x ^ 2 + D x * D y + D y ^ 2)) := by
    rw [← mul_assoc,show (x - y) * (x + y) = D x - D y by unfold D; ring]
    ring
  unfold delta
  linear_combination D y ^ 3 * h - gradient W y * k

theorem divided (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) (W : Weights) :
    chord W (t x) (t y) = 16 * x * y * delta W x y / ((1 + x * y) * D x ^ 3 * D y ^ 3) := by
  have dx := pos x
  have dy := pos y
  have u := sub_ne_zero.mpr hne
  rw [chord,force_eq hx,force_eq hy,difference hx hy]
  field_simp
  linear_combination 16 * cancel W x y

/-- On the physical chart the discarded factor is strictly positive. -/
theorem value (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) (W : Weights) :
    kernel W (t x) (t y) = 8 * surface W x y / ((1 + x * y) * D x ^ 5 * D y ^ 5) := by
  have dx := pos x
  have dy := pos y
  rw [kernel,left,right,block hx,block hy,divided hx hy hne]
  unfold surface
  field_simp
  ring

theorem factor (hx : 0 < x) (hy : 0 < y) : 0 < (1 + x * y) * D x ^ 5 * D y ^ 5 := by
  have := pos x
  have := pos y
  positivity

theorem sign (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 ≤ kernel W (t x) (t y) ↔ 0 ≤ surface W x y := by
  rw [value hx hy hne, le_div_iff₀ (factor hx hy), zero_mul,
    mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 8)]

theorem zero (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    kernel W (t x) (t y) = 0 ↔ surface W x y = 0 := by
  rw [value hx hy hne, div_eq_zero_iff, or_iff_left (factor hx hy).ne',
    mul_eq_zero, or_iff_right (by norm_num : (8 : ℝ) ≠ 0)]

theorem continuous (W : Weights) : Continuous (fun v : ℝ × ℝ => surface W v.1 v.2) := by
  unfold surface numerator delta step ModePositiveLine.gradient D
  fun_prop

/-- The positivity extension includes both faces, the origin and the
diagonal corresponding to the limit of a source going to infinity. -/
theorem quadrant :
    (∀ p q, p ≠ q → 0 ≤ kernel W p q) ↔ ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ surface W x y := by
  constructor
  · intro h x y hx hy
    have lim : Tendsto (fun u : ℝ => (x + u,y + 2*u)) (𝓝[>] 0) (𝓝 (x,y)) := by
      have c : Continuous (fun u : ℝ => (x + u,y + 2*u)) := by fun_prop
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have ev : ∀ᶠ u : ℝ in 𝓝[>] 0, x + u ≠ y + 2*u := by
      by_cases e : x = y
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have : 0 < u := hu
        linarith
      exact ((continuousAt_fst.ne_iff_eventually_ne continuousAt_snd).mp e).filter_mono
        (show Filter.map (fun u : ℝ => (x + u,y + 2*u)) (𝓝[>] 0) ≤ 𝓝 (x,y) from lim)
    apply ge_of_tendsto (((continuous W).tendsto _).comp lim)
    filter_upwards [self_mem_nhdsWithin,ev] with u hu e
    have : 0 < u := hu
    have a : 0 < x + u := by positivity
    have b : 0 < y + 2*u := by positivity
    exact (sign a b e).mp (h _ _ ((ne a b).mpr e))
  intro h p q hpq
  obtain ⟨x,hx,rfl⟩ := onto p
  obtain ⟨y,hy,rfl⟩ := onto q
  exact (sign hx hy ((ne hx hy).mp hpq)).mpr (h x y hx.le hy.le)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeSurface
