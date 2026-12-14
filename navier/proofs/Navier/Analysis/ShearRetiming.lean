import Navier.Analysis.ShearNonlinearTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
#. Moving a maximum from the exact linear peak

Write `e = ε²`. The curve `F` is the fixed-time optimized energy **divided**
by `e`. Only its derivative at the anchor, bounds on changes of the
derivative throughout a window, and a comparison with the complement are
needed. The conclusions about energy restore the factor `e`.
-/

namespace Navier.Shear.Nonlinear

open Set Real

set_option autoImplicit false
noncomputable section

/-- The implicit linear peak has zero derivative exactly. A fixed error
in evaluating this derivative would dominate the signal as ε tends to zero. -/
theorem LinearPeak.stationary {T : ℝ} (peak : LinearPeak T) : deriv G T = 0 := by
  have h : IsMaxOn G (Icc 0 1) T := fun _ ht => peak.max ht
  exact (h.isLocalMax (Icc_mem_nhds (by linarith [peak.time.1])
    (by linarith [peak.time.2]))).deriv_eq_zero

namespace Retiming

/-- Secant curvature, with the signs chosen so `0 < m ≤ M` gives concavity. -/
structure Curvature (F : ℝ → ℝ) (l r m M : ℝ) : Prop where
  smooth : ∀ x ∈ Icc l r, DifferentiableAt ℝ F x
  drop : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x < y →
    deriv F x - deriv F y ∈ Icc (m * (y - x)) (M * (y - x))

variable {F : ℝ → ℝ} {l r m M x y e T a b p t δ : ℝ}

/-- Recover both quadratic supports at every anchor, including endpoints.
Rolle's theorem is applied to a quadratic interpolant with prescribed slope
at the anchor, so no continuity of a second derivative is needed. -/
theorem Curvature.support (h : Curvature F l r m M) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    2 * (F x + deriv F x * (y - x) - F y) ∈ Icc (m * (y - x)^2) (M * (y - x)^2) := by
  let R := F x + deriv F x * (y - x) - F y
  let f (z : ℝ) := (F z - deriv F x * (z - x)) * (y - x)^2 + R * (z - x)^2
  have eq : f x = f y := by unfold f R; ring
  have df (z : ℝ) (hz : z ∈ Icc l r) :
      HasDerivAt f ((deriv F z - deriv F x) * (y - x)^2 + 2 * R * (z - x)) z := by
    have d := (hasDerivAt_id' z).sub_const x
    convert! (((h.smooth z hz).hasDerivAt.sub (d.const_mul (deriv F x))).mul_const
      ((y - x)^2)).add ((d.pow 2).const_mul R) using 1
    ring
  have cont : ContinuousOn f (Icc l r) := fun z hz => (df z hz).continuousAt.continuousWithinAt
  change 2 * R ∈ _
  rcases lt_trichotomy x y with lt | rfl | gt
  · have sub := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z, hz, zero⟩ := exists_hasDerivAt_eq_zero lt (cont.mono sub) eq
      (fun z hz => df z (sub (Ioo_subset_Icc_self hz)))
    obtain ⟨lo, hi⟩ := h.drop x hx z (sub (Ioo_subset_Icc_self hz)) hz.1
    constructor <;> apply le_of_mul_le_mul_right _ (sub_pos.mpr hz.1) <;>
      linarith only [zero, mul_le_mul_of_nonneg_right lo (sq_nonneg (y-x)),
        mul_le_mul_of_nonneg_right hi (sq_nonneg (y-x))]
  · simp [R]
  · have sub := Icc_subset_Icc hy.1 hx.2
    obtain ⟨z, hz, zero⟩ := exists_hasDerivAt_eq_zero gt (cont.mono sub) eq.symm
      (fun z hz => df z (sub (Ioo_subset_Icc_self hz)))
    obtain ⟨lo, hi⟩ := h.drop z (sub (Ioo_subset_Icc_self hz)) x hx hz.2
    constructor <;> apply le_of_mul_le_mul_right _ (sub_pos.mpr hz.2) <;>
      linarith only [zero, mul_le_mul_of_nonneg_right lo (sq_nonneg (y-x)),
        mul_le_mul_of_nonneg_right hi (sq_nonneg (y-x))]

private theorem Curvature.continuous (h : Curvature F l r m M) (hm : 0 < m) (hM : m ≤ M) :
    ContinuousOn (deriv F) (Icc l r) := by
  suffices LipschitzOnWith ⟨M, hm.le.trans hM⟩ (deriv F) (Icc l r) from this.continuousOn
  have bound (s : ℝ) (hs : s ∈ Icc l r) (t : ℝ) (ht : t ∈ Icc l r) (lt : s < t) :
      dist (deriv F s) (deriv F t) ≤ M * dist s t := by
    obtain ⟨lo, hi⟩ := h.drop s hs t ht lt
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg ((mul_pos hm (sub_pos.mpr lt)).le.trans lo),
      abs_sub_comm s, abs_of_pos (sub_pos.mpr lt)]
    exact hi
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rcases lt_trichotomy s t with lt | rfl | gt
  · exact bound s hs t ht lt
  · simp
  · rw [dist_comm, dist_comm s]
    exact bound t ht s hs gt

/-- The comparison uses a common feasible witness in the window. The outside
values need no regularity. A positive `δ` can be reserved for near winners. -/
def Excludes (F : ℝ → ℝ) (l r e δ : ℝ) : Prop :=
  ∃ w ∈ Icc l r, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc l r → e * F t + δ < e * F w

/-- Quantities available for an individual amplitude. -/
structure Bounds (F : ℝ → ℝ) (l r T e a b m M : ℝ) : Prop where
  window : Icc l r ⊆ Icc (0 : ℝ) 1
  anchor : T ∈ Ioo l r
  energy : 0 < e
  signal : 0 < a
  strong : 0 < m
  order : m ≤ M
  slope : -deriv F T ∈ Icc (a * e) (b * e)
  room : b * e < m * (T - l)
  curvature : Curvature F l r m M
  outside : Excludes F l r e 0

/-- The peak is attained in time. The `strict` field gives uniqueness even
when there is no unique disturbance realizing the fixed-time supremum. -/
structure Peak (F : ℝ → ℝ) (l r T e a b m M p : ℝ) : Prop where
  time : p ∈ Ioo l T
  admissible : p ∈ Icc (0 : ℝ) 1
  stationary : deriv F p = 0
  strict : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ p → e * F t < e * F p
  shift : T - p ∈ Icc (a * e / M) (b * e / m)
  gain : e * F p - e * F T ∈ Icc (a^2 * e^3 / (2*M)) (b^2 * e^3 / (2*m))
  loss : ∀ t ∈ Icc l r, 2 * (F p - F t) ∈ Icc (m * (t - p)^2) (M * (t - p)^2)

private theorem Bounds.root (h : Bounds F l r T e a b m M) :
    ∃ p ∈ Ioo l T, deriv F p = 0 := by
  obtain ⟨lt, tr⟩ := h.anchor
  have lo := (h.curvature.drop l ⟨le_rfl, (lt.trans tr).le⟩ T ⟨lt.le, tr.le⟩ lt).1
  apply intermediate_value_Ioo' lt.le
    ((h.curvature.continuous h.strong h.order).mono (Icc_subset_Icc le_rfl tr.le))
  exact ⟨by linarith only [h.slope.1, mul_pos h.signal h.energy],
    by linarith only [lo, h.room, h.slope.2]⟩

/-- A single trial at `x - A/M` captures the guaranteed improvement from
a measured negative slope. Both `A` and the step may be very small. -/
private theorem Curvature.improve (h : Curvature F l r m M) (hx : x ∈ Icc l r)
    {A : ℝ} (hA : 0 ≤ A) (hM : 0 < M) (slope : A ≤ -deriv F x)
    (step : x - A / M ∈ Icc l r) : A^2 ≤ 2 * M * (F (x - A / M) - F x) := by
  have eq := div_mul_cancel₀ A hM.ne'
  have trial := (h.support hx step).2
  have h₁ := mul_le_mul_of_nonneg_right slope hA
  have h₂ : M * (A / M)^2 * M = A^2 := by
    rw [show M * (A / M)^2 * M = (A / M * M)^2 by ring, eq]
  linarith only [mul_le_mul_of_nonneg_left trial hM.le, h₂, h₁,
    congrArg (fun z => deriv F x * z) eq]

/-- The change in energy is bounded by optimizing supports at `T`, not
by subtracting separate enclosures of the two optimal energies. -/
theorem Bounds.peak (h : Bounds F l r T e a b m M) :
    ∃ p, Peak F l r T e a b m M p := by
  obtain ⟨p, hp, zero⟩ := h.root
  have hT := Ioo_subset_Icc_self h.anchor
  have pin : p ∈ Icc l r := ⟨hp.1.le, hp.2.le.trans hT.2⟩
  have hm := h.strong
  have hM := hm.trans_le h.order
  have he := h.energy
  have ha := mul_pos h.signal he
  obtain ⟨lo, hi⟩ := h.curvature.drop p pin T hT hp.2
  have shift : T - p ∈ Icc (a * e / M) (b * e / m) := by
    rw [mem_Icc, div_le_iff₀ hM, le_div_iff₀ hm]
    exact ⟨by linarith only [zero, h.slope.1, hi], by linarith only [zero, h.slope.2, lo]⟩
  have loss (t : ℝ) (ht : t ∈ Icc l r) :
      2 * (F p - F t) ∈ Icc (m * (t - p)^2) (M * (t - p)^2) := by
    simpa only [zero, zero_mul, add_zero] using h.curvature.support pin ht
  have best (t : ℝ) (ht : t ∈ Icc l r) : F t ≤ F p := by
    linarith only [(loss t ht).1, mul_nonneg hm.le (sq_nonneg (t-p))]
  refine ⟨p, hp, h.window pin, zero, ?_, shift, ⟨?_, ?_⟩, loss⟩
  · intro t ht ne
    by_cases inside : t ∈ Icc l r
    · apply mul_lt_mul_of_pos_left _ he
      linarith only [(loss t inside).1, mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · obtain ⟨w, hw, outside⟩ := h.outside
      linarith only [outside t ht inside, mul_le_mul_of_nonneg_left (best w hw) he.le]
  · have step : T - a * e / M ∈ Icc l r := by
      exact ⟨by linarith only [pin.1, shift.1], (sub_le_self _ (div_pos ha hM).le).trans hT.2⟩
    have trial := h.curvature.improve hT ha.le hM h.slope.1 step
    rw [div_le_iff₀ (by positivity : 0 < 2*M)]
    linarith only [mul_le_mul_of_nonneg_left trial he.le,
      mul_le_mul_of_nonneg_left (best _ step) (mul_pos hM he).le]
  · have upper := (h.curvature.support hT pin).1
    have bound : 2 * m * (F p - F T) ≤ (b * e)^2 := by
      linarith only [mul_le_mul_of_nonneg_left upper hm.le,
        mul_le_mul_of_nonneg_right h.slope.2 (mul_pos hm (sub_pos.mpr hp.2)).le,
        sq_nonneg (m * (T - p) - b * e)]
    rw [le_div_iff₀ (by positivity : 0 < 2*m)]
    linarith only [mul_le_mul_of_nonneg_left bound he.le]

/-- The explicit winner realizes the physical free-time supremum. -/
theorem Peak.sup (h : Peak F l r T e a b m M p) :
    sSup ((fun t => e * F t) '' Icc (0 : ℝ) 1) = e * F p := by
  apply IsGreatest.csSup_eq
  refine ⟨mem_image_of_mem _ h.admissible, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_ne t p with rfl | ne
  · exact le_rfl
  · exact (h.strict t ht ne).le

/-- A trial value may be strictly below the fixed-time envelope. The
outside comparison must reserve the full absolute energy tolerance. -/
theorem Peak.near (h : Peak F l r T e a b m M p) (data : Bounds F l r T e a b m M)
    (ht : t ∈ Icc (0 : ℝ) 1) (outside : Excludes F l r e δ)
    {v : ℝ} (trial : v ≤ e * F t) (near : e * F p ≤ v + δ) :
    t ∈ Icc l r ∧ |t - p| ≤ √(2 * δ / (m * e)) ∧
      (δ < a^2 * e^3 / (2*M) → t < T) := by
  have inside : t ∈ Icc l r := by
    by_contra far
    obtain ⟨w, hw, gap⟩ := outside
    have lt := gap t ht far
    rcases eq_or_ne w p with rfl | ne
    · linarith only [lt, near, trial]
    · linarith only [lt, near, trial, h.strict w (data.window hw) ne]
  have he := data.energy
  have hm := data.strong
  refine ⟨inside, le_sqrt_of_sq_le ?_, ?_⟩
  · rw [sq_abs, le_div_iff₀ (mul_pos hm he)]
    linarith only [mul_le_mul_of_nonneg_left (h.loss t inside).1 he.le, near, trial]
  · intro small
    by_contra! late
    have stop : F t ≤ F T := by
      have slope : deriv F T ≤ 0 := by
        linarith only [data.slope.1, mul_pos data.signal he]
      linarith only [(data.curvature.support (Ioo_subset_Icc_self data.anchor) inside).1,
        mul_nonpos_of_nonpos_of_nonneg slope (sub_nonneg.mpr late),
        mul_nonneg hm.le (sq_nonneg (t-T))]
    linarith only [small, near, trial, h.gain.1, mul_le_mul_of_nonneg_left stop he.le]

/-- Sharp separate endpoints below the guaranteed retiming benefit. For the
latest admissible trial, use the slope still available at the trial itself.
This replaces `m` by `M` in the right-hand square root. -/
theorem Peak.near_interval (h : Peak F l r T e a b m M p) (data : Bounds F l r T e a b m M)
    (ht : t ∈ Icc (0 : ℝ) 1) (outside : Excludes F l r e δ)
    {v : ℝ} (trial : v ≤ e * F t) (near : e * F p ≤ v + δ)
    (small : δ < a^2 * e^3 / (2*M)) :
    t ∈ Icc (T - b * e / m - √(2 * δ / (m * e))) (T - a * e / M + √(2 * δ / (M * e))) ∧
      T - a * e / M + √(2 * δ / (M * e)) < T := by
  obtain ⟨inside, radius, early⟩ := h.near data ht outside trial near
  have he := data.energy
  have hM := data.strong.trans_le data.order
  have ha := mul_pos data.signal he
  specialize early small
  rw [lt_div_iff₀ (by positivity : 0 < 2*M)] at small
  refine ⟨⟨by linarith only [h.shift.2, (abs_le.mp radius).1], ?_⟩, ?_⟩
  · rcases le_total t (T - a * e / M) with le | le
    · exact le.trans (le_add_of_nonneg_right (sqrt_nonneg _))
    let A := a * e - M * (T - t)
    have eq : t - A / M = T - a * e / M := by unfold A; field_simp; ring
    have hA : 0 ≤ A := by
      unfold A
      linarith only [mul_le_mul_of_nonneg_left le hM.le, div_mul_cancel₀ (a * e) hM.ne']
    have slope : A ≤ -deriv F t := by
      unfold A
      linarith only [data.slope.1,
        (data.curvature.drop t inside T (Ioo_subset_Icc_self data.anchor) early).2]
    have step : t - A / M ∈ Icc l r := by
      rw [eq]
      exact ⟨by linarith only [h.time.1, h.shift.1], le.trans inside.2⟩
    have improvement := data.curvature.improve inside hA hM slope step
    have best : e * F (t - A / M) ≤ e * F p := by
      rcases eq_or_ne (t - A / M) p with same | ne
      · rw [same]
      · exact (h.strict _ (data.window step) ne).le
    have budget : e * A^2 ≤ 2 * M * δ := by
      linarith only [mul_le_mul_of_nonneg_left improvement he.le,
        mul_le_mul_of_nonneg_left best hM.le, mul_le_mul_of_nonneg_left trial hM.le,
        mul_le_mul_of_nonneg_left near hM.le]
    rw [← eq, ← sub_le_iff_le_add', sub_sub_cancel]
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ (mul_pos hM he), div_pow]
    field_simp
    linarith only [budget]
  · have tight : √(2 * δ / (M * e)) < a * e / M := by
      rw [sqrt_lt' (div_pos ha hM), div_pow, div_lt_div_iff₀ (mul_pos hM he) (sq_pos_of_pos hM)]
      linarith only [mul_lt_mul_of_pos_right small hM]
    linarith only [tight]

end Retiming

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.stationary

/-- info: 'Navier.Shear.Nonlinear.Retiming.Curvature.support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Retiming.Curvature.support

/-- info: 'Navier.Shear.Nonlinear.Retiming.Bounds.peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Retiming.Bounds.peak

/-- info: 'Navier.Shear.Nonlinear.Retiming.Peak.sup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Retiming.Peak.sup

/-- info: 'Navier.Shear.Nonlinear.Retiming.Peak.near' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Retiming.Peak.near

/-- info: 'Navier.Shear.Nonlinear.Retiming.Peak.near_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Retiming.Peak.near_interval
