import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration

/-! # Pointwise slope calibration

For a positive definite form `a + 2bu + cu²` in the graph slope `u`, `F = √(a + 2bu + cu²)` is
the length density of a graph of slope `u`. Cauchy and Schwarz in the form give the tangent
inequality for `F`, strict away from the point of tangency, so `F_u` is strictly increasing.
For `s² < c` the equation `F_u = s` has the root `-b/c + s√(ac - b²)/(c√(c - s²))`, and its
positive part minimizes `F - su` over `u ≥ 0`; it vanishes exactly when `s ≤ F_u(0) = b/√a`.
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Slope

noncomputable section

variable (a b c : ℝ)

/-- `a + 2bu + cu²`. -/
def quad (u : ℝ) : ℝ := a + 2 * b * u + c * u ^ 2

/-- `F(u) = √(a + 2bu + cu²)`, the length density of a graph of slope `u`. -/
def length (u : ℝ) : ℝ := Real.sqrt (quad a b c u)

/-- `F_u = (b + cu)/F`. -/
def momentum (u : ℝ) : ℝ := (b + c * u) / length a b c u

/-- `F_uu = (ac - b²)/F³`. -/
def curvature (u : ℝ) : ℝ := (a * c - b ^ 2) / length a b c u ^ 3

/-- The release threshold `F_u(0) = b/√a`. -/
def threshold : ℝ := b / Real.sqrt a

/-- The solution of `F_u = s`, for `s² < c`. -/
def root (s : ℝ) : ℝ := -b / c + s * Real.sqrt (a * c - b ^ 2) / (c * Real.sqrt (c - s ^ 2))

/-- The minimizer of `F - su` over `u ≥ 0`. -/
def slope (s : ℝ) : ℝ := max 0 (root a b c s)

/-- `min_{u ≥ 0} (F - su)`, attained at `slope`. -/
def cost (s : ℝ) : ℝ := length a b c (slope a b c s) - s * slope a b c s

/-- Positive definiteness of `[[a, b], [b, c]]`. -/
structure Elliptic : Prop where
  pos : 0 < a
  det : b ^ 2 < a * c

variable {a b c}

theorem length_zero : length a b c 0 = Real.sqrt a := by
  simp [length, quad]

theorem momentum_zero : momentum a b c 0 = threshold a b := by
  simp [momentum, threshold, length_zero]

namespace Elliptic

theorem c_pos (h : Elliptic a b c) : 0 < c := by
  have := h.pos
  nlinarith [h.det, sq_nonneg b]

theorem quad_pos (h : Elliptic a b c) (u : ℝ) : 0 < quad a b c u := by
  have hc := h.c_pos
  have e : c * quad a b c u = (b + c * u) ^ 2 + (a * c - b ^ 2) := by
    unfold quad
    ring
  have : 0 < c * quad a b c u := by
    rw [e]
    nlinarith [sq_nonneg (b + c * u), h.det]
  exact pos_of_mul_pos_right this hc.le

theorem length_pos (h : Elliptic a b c) (u : ℝ) : 0 < length a b c u :=
  Real.sqrt_pos.2 (h.quad_pos u)

theorem length_sq (h : Elliptic a b c) (u : ℝ) : length a b c u ^ 2 = quad a b c u :=
  Real.sq_sqrt (h.quad_pos u).le

/-- Tangent inequality `F(u) ≥ F(w) + (u - w) F_u(w)`, strict for `u ≠ w`: Cauchy and Schwarz
for the form, through Lagrange's identity. -/
theorem tangent_lt (h : Elliptic a b c) {u w : ℝ} (huw : u ≠ w) :
    length a b c w + (u - w) * momentum a b c w < length a b c u := by
  have pw := h.length_pos w
  have pu := h.length_pos u
  set m := a + b * (u + w) + c * u * w with hm
  have lagrange :
      (length a b c u * length a b c w) ^ 2 = m ^ 2 + (a * c - b ^ 2) * (u - w) ^ 2 := by
    rw [mul_pow, h.length_sq, h.length_sq]
    simp only [quad, hm]
    ring
  have gap : 0 < (a * c - b ^ 2) * (u - w) ^ 2 :=
    mul_pos (by linarith [h.det]) (pow_pos (abs_pos.2 (sub_ne_zero.2 huw)) 2 |>.trans_eq
      (sq_abs _))
  have lt : m < length a b c u * length a b c w :=
    (le_abs_self m).trans_lt (abs_lt_of_sq_lt_sq (by linarith) (by positivity))
  have e : length a b c w + (u - w) * momentum a b c w = m / length a b c w := by
    unfold momentum
    field_simp
    have := h.length_sq w
    simp only [quad] at this
    rw [hm]
    nlinarith [this]
  rw [e, div_lt_iff₀ pw]
  exact lt

theorem tangent_le (h : Elliptic a b c) (u w : ℝ) :
    length a b c w + (u - w) * momentum a b c w ≤ length a b c u := by
  rcases eq_or_ne u w with huw | huw
  · subst huw
    simp
  · exact (h.tangent_lt huw).le

/-- `F_u` is strictly increasing. -/
theorem momentum_strictMono (h : Elliptic a b c) : StrictMono (momentum a b c) := by
  intro u w huw
  have h₁ := h.tangent_lt (u := w) (w := u) huw.ne'
  have h₂ := h.tangent_lt (u := u) (w := w) huw.ne
  nlinarith

/-- `F_uu` is the derivative of `F_u`. -/
theorem momentum_hasDerivAt (h : Elliptic a b c) (u : ℝ) :
    HasDerivAt (momentum a b c) (curvature a b c u) u := by
  have hq : HasDerivAt (quad a b c) (2 * b + 2 * c * u) u := by
    have := ((hasDerivAt_id' u).const_mul (2 * b)).const_add a |>.add
      ((hasDerivAt_pow 2 u).const_mul c)
    refine this.congr_deriv ?_
    simp
    ring
  have hF : HasDerivAt (length a b c) ((2 * b + 2 * c * u) / (2 * length a b c u)) u :=
    hq.sqrt (h.quad_pos u).ne'
  have hn : HasDerivAt (fun v => b + c * v) c u := by
    simpa using ((hasDerivAt_id' u).const_mul c).const_add b
  refine (hn.div hF (h.length_pos u).ne').congr_deriv ?_
  have pF := h.length_pos u
  have sq := h.length_sq u
  unfold curvature
  simp only [quad] at sq
  field_simp
  rw [sq]
  ring

/-! ## The root of `F_u = s` -/

theorem root_spec (h : Elliptic a b c) {s : ℝ} (hs : s ^ 2 < c) :
    b + c * root a b c s = s * Real.sqrt (a * c - b ^ 2) / Real.sqrt (c - s ^ 2) ∧
      length a b c (root a b c s) = Real.sqrt (a * c - b ^ 2) / Real.sqrt (c - s ^ 2) := by
  have hc := h.c_pos
  have hσ : 0 < Real.sqrt (c - s ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hδ : 0 < Real.sqrt (a * c - b ^ 2) := Real.sqrt_pos.2 (by linarith [h.det])
  have σ2 := Real.sq_sqrt (show 0 ≤ c - s ^ 2 by linarith)
  have δ2 := Real.sq_sqrt (show 0 ≤ a * c - b ^ 2 by linarith [h.det])
  have first : b + c * root a b c s = s * Real.sqrt (a * c - b ^ 2) / Real.sqrt (c - s ^ 2) := by
    unfold root
    generalize Real.sqrt (a * c - b ^ 2) = δ
    generalize Real.sqrt (c - s ^ 2) = σ at hσ
    field_simp
    ring
  refine ⟨first, ?_⟩
  revert first σ2 δ2 hσ hδ
  generalize Real.sqrt (a * c - b ^ 2) = δ
  generalize Real.sqrt (c - s ^ 2) = σ
  intro hσ hδ σ2 δ2 first
  have q : quad a b c (root a b c s) = (δ / σ) ^ 2 := by
    have e : c * quad a b c (root a b c s) = (b + c * root a b c s) ^ 2 + (a * c - b ^ 2) := by
      unfold quad
      ring
    rw [first, ← δ2] at e
    apply mul_left_cancel₀ hc.ne'
    rw [e]
    field_simp
    linarith
  unfold length
  rw [q, Real.sqrt_sq (by positivity)]

/-- The root solves `F_u = s`. -/
theorem momentum_root (h : Elliptic a b c) {s : ℝ} (hs : s ^ 2 < c) :
    momentum a b c (root a b c s) = s := by
  obtain ⟨first, len⟩ := h.root_spec hs
  have hσ : 0 < Real.sqrt (c - s ^ 2) := Real.sqrt_pos.2 (by linarith [h.c_pos])
  have hδ : 0 < Real.sqrt (a * c - b ^ 2) := Real.sqrt_pos.2 (by linarith [h.det])
  unfold momentum
  rw [first, len]
  field_simp

theorem root_pos_iff (h : Elliptic a b c) {s : ℝ} (hs : s ^ 2 < c) :
    0 < root a b c s ↔ threshold a b < s := by
  rw [← momentum_zero, ← h.momentum_strictMono.lt_iff_lt, h.momentum_root hs]

theorem root_nonpos_iff (h : Elliptic a b c) {s : ℝ} (hs : s ^ 2 < c) :
    root a b c s ≤ 0 ↔ s ≤ threshold a b := by
  rw [← not_lt, h.root_pos_iff hs, not_lt]

theorem root_eq_zero_iff (h : Elliptic a b c) {s : ℝ} (hs : s ^ 2 < c) :
    root a b c s = 0 ↔ s = threshold a b := by
  rw [← momentum_zero, ← h.momentum_strictMono.injective.eq_iff, h.momentum_root hs]

theorem slope_eq_zero_iff (h : Elliptic a b c) {s : ℝ} (hs : s ^ 2 < c) :
    slope a b c s = 0 ↔ s ≤ threshold a b := by
  rw [slope, max_eq_left_iff, h.root_nonpos_iff hs]

theorem slope_pos_iff (h : Elliptic a b c) {s : ℝ} (hs : s ^ 2 < c) :
    0 < slope a b c s ↔ threshold a b < s := by
  rw [slope, lt_max_iff, h.root_pos_iff hs]
  simp

/-- The positive part of the root minimizes `F - su` on `u ≥ 0`, strictly. -/
theorem cost_lt (h : Elliptic a b c) {s : ℝ} (hs : s ^ 2 < c) {u : ℝ} (hu : 0 ≤ u)
    (hne : u ≠ slope a b c s) : cost a b c s < length a b c u - s * u := by
  unfold cost
  rcases le_or_gt (root a b c s) 0 with hr | hr
  · have e : slope a b c s = 0 := max_eq_left hr
    rw [e] at hne ⊢
    have t := h.tangent_lt hne
    have th : s ≤ momentum a b c 0 := by
      rw [momentum_zero]
      exact (h.root_nonpos_iff hs).1 hr
    nlinarith [mul_le_mul_of_nonneg_left th hu]
  · have e : slope a b c s = root a b c s := max_eq_right hr.le
    rw [e] at hne ⊢
    have t := h.tangent_lt hne
    rw [h.momentum_root hs] at t
    linarith

theorem cost_le (h : Elliptic a b c) {s : ℝ} (hs : s ^ 2 < c) {u : ℝ} (hu : 0 ≤ u) :
    cost a b c s ≤ length a b c u - s * u := by
  rcases eq_or_ne u (slope a b c s) with e | e
  · rw [e, cost]
  · exact (h.cost_lt hs hu e).le

/-- `cost` is the least value of `F - su` on `u ≥ 0`. -/
theorem cost_isLeast (h : Elliptic a b c) {s : ℝ} (hs : s ^ 2 < c) :
    IsLeast ((fun u => length a b c u - s * u) '' Set.Ici 0) (cost a b c s) :=
  ⟨⟨slope a b c s, Set.mem_Ici.2 (le_max_left _ _), rfl⟩, by
    rintro _ ⟨u, hu, rfl⟩
    exact h.cost_le hs hu⟩

/-- `√c F(u) ≥ b + cu` and `F(u) ≥ √((ac - b²)/c)`. -/
theorem length_bounds (h : Elliptic a b c) (u : ℝ) :
    b + c * u ≤ Real.sqrt c * length a b c u ∧
      Real.sqrt ((a * c - b ^ 2) / c) ≤ length a b c u := by
  have hc := h.c_pos
  have e : c * quad a b c u = (b + c * u) ^ 2 + (a * c - b ^ 2) := by
    unfold quad
    ring
  have hD : 0 < a * c - b ^ 2 := by linarith [h.det]
  constructor
  · have sq : (Real.sqrt c * length a b c u) ^ 2 = (b + c * u) ^ 2 + (a * c - b ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hc.le, h.length_sq, e]
    have pos : 0 ≤ Real.sqrt c * length a b c u :=
      mul_nonneg (Real.sqrt_nonneg _) (h.length_pos u).le
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq (by nlinarith) pos)
  · unfold length
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hc]
    nlinarith [sq_nonneg (b + c * u)]

/-- With `b ≥ 0` the minimum of `F - su` is nonnegative. -/
theorem cost_nonneg (h : Elliptic a b c) {s : ℝ} (hs : s ^ 2 < c) (hb : 0 ≤ b) :
    0 ≤ cost a b c s := by
  have hc := h.c_pos
  have u0 : 0 ≤ slope a b c s := le_max_left _ _
  have rc := Real.sqrt_pos.2 hc
  have hsc : s < Real.sqrt c := by
    rcases le_or_gt s 0 with h0 | h0
    · linarith
    · exact (Real.lt_sqrt h0.le).2 hs
  have sq := Real.sq_sqrt hc.le
  obtain ⟨b₁, -⟩ := h.length_bounds (slope a b c s)
  unfold cost
  have key : 0 ≤ Real.sqrt c * (length a b c (slope a b c s) - s * slope a b c s) := by
    nlinarith [mul_nonneg u0 (sub_nonneg.2 hsc.le), mul_nonneg u0 rc.le]
  exact (mul_nonneg_iff_of_pos_left rc).1 key

/-- With `s ≤ 0` the minimum of `F - su` is at least `√((ac - b²)/c)`. -/
theorem cost_ge (h : Elliptic a b c) {s : ℝ} (hs0 : s ≤ 0) :
    Real.sqrt ((a * c - b ^ 2) / c) ≤ cost a b c s := by
  have u0 : 0 ≤ slope a b c s := le_max_left _ _
  obtain ⟨-, b₂⟩ := h.length_bounds (slope a b c s)
  unfold cost
  nlinarith [mul_nonneg (neg_nonneg.2 hs0) u0]

end Elliptic

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Slope
