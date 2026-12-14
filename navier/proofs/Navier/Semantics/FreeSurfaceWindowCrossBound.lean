import Navier.Semantics.FreeSurfaceExposureCovarianceCross
import Navier.Semantics.FreeSurfaceFiniteFootprint
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Analytic bounds for the rectangle cross-moment decision.
`half_oscillation` is the polarization estimate behind the near block, `cosWindow_abs_le` the
window decay, and `inv_cube_tail` the reciprocal-cube tail.
The rectangle acceptance theorem assumes `RectangleCrossBound`. -/

namespace Navier.Semantics.FreeSurfaceExposureCovariance

open Set FreeSurfaceFiniteFootprint
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

noncomputable section

/-! ### Half oscillation -/

section HalfOscillation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Polarization: `0 ≤ B x x ≤ c ‖x‖²` gives
`|B f g - (c/2)⟪f, g⟫| ≤ (c/4)(‖f‖² + ‖g‖²)`. -/
theorem polarization_bound (B : LinearMap.BilinForm ℝ F) (hB : ∀ x y, B x y = B y x) {c : ℝ}
    (hlo : ∀ x, 0 ≤ B x x) (hhi : ∀ x, B x x ≤ c * ‖x‖ ^ 2) (f g : F) :
    |B f g - c / 2 * ⟪f, g⟫_ℝ| ≤ c / 4 * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  have hp : B (f + g) (f + g) = B f f + 2 * B f g + B g g := by
    simp only [map_add, LinearMap.add_apply, hB g f]
    ring
  have hm : B (f - g) (f - g) = B f f - 2 * B f g + B g g := by
    simp only [map_sub, LinearMap.sub_apply, hB g f]
    ring
  have h1 := hlo (f + g)
  have h2 := hhi (f + g)
  have h3 := hlo (f - g)
  have h4 := hhi (f - g)
  rw [norm_add_sq_real] at h2
  rw [norm_sub_sq_real] at h4
  rw [abs_le]
  constructor <;> nlinarith

/-- The quadratic bounds `0 ≤ B x x ≤ c ‖x‖²` give
`|B f g - (c/2)⟪f, g⟫| ≤ (c/2)‖f‖‖g‖`. -/
theorem half_oscillation_centered (B : LinearMap.BilinForm ℝ F) (hB : ∀ x y, B x y = B y x)
    {c : ℝ} (hlo : ∀ x, 0 ≤ B x x) (hhi : ∀ x, B x x ≤ c * ‖x‖ ^ 2) (f g : F) :
    |B f g - c / 2 * ⟪f, g⟫_ℝ| ≤ c / 2 * (‖f‖ * ‖g‖) := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  have hf' : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hg' : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hpos := mul_pos hf' hg'
  have h := polarization_bound B hB hlo hhi (‖g‖ • f) (‖f‖ • g)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hf', abs_of_pos hg'] at h
  have e : ‖f‖ * (‖g‖ * (B f) g) - c / 2 * (‖f‖ * (‖g‖ * ⟪f, g⟫_ℝ)) =
      (‖f‖ * ‖g‖) * (B f g - c / 2 * ⟪f, g⟫_ℝ) := by ring
  rw [e, abs_mul, abs_of_pos hpos] at h
  have h' : (‖f‖ * ‖g‖) * |B f g - c / 2 * ⟪f, g⟫_ℝ| ≤
      (‖f‖ * ‖g‖) * (c / 2 * (‖f‖ * ‖g‖)) := by nlinarith
  exact le_of_mul_le_mul_left h' hpos

/-- Half oscillation for orthogonal inputs: `|B f g| ≤ (c/2)‖f‖‖g‖`. -/
theorem half_oscillation (B : LinearMap.BilinForm ℝ F) (hB : ∀ x y, B x y = B y x) {c : ℝ}
    (hlo : ∀ x, 0 ≤ B x x) (hhi : ∀ x, B x x ≤ c * ‖x‖ ^ 2) {f g : F} (hfg : ⟪f, g⟫_ℝ = 0) :
    |B f g| ≤ c / 2 * (‖f‖ * ‖g‖) := by
  have h := half_oscillation_centered B hB hlo hhi f g
  rwa [hfg, mul_zero, sub_zero] at h

end HalfOscillation

/-! ### Window decay -/

theorem cosWindow_abs_le {n : ℤ} (hn : n ≠ 0) {a b : ℝ} (hab : a < b) :
    |cosWindow n a b| ≤ 2 / (|(n : ℝ)| * (b - a)) := by
  have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [cosWindow_nonzero n hn, abs_div, abs_mul, abs_of_pos hba,
    div_le_div_iff₀ (mul_pos hba hn') (mul_pos hn' hba)]
  have hs : |Real.sin ((n : ℝ) * b) - Real.sin ((n : ℝ) * a)| ≤ 2 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_sin ((n : ℝ) * b), Real.sin_le_one ((n : ℝ) * a)],
      by linarith [Real.sin_le_one ((n : ℝ) * b), Real.neg_one_le_sin ((n : ℝ) * a)]⟩
  nlinarith [mul_pos hba hn']

theorem sinWindow_abs_le {n : ℤ} (hn : n ≠ 0) {a b : ℝ} (hab : a < b) :
    |sinWindow n a b| ≤ 2 / (|(n : ℝ)| * (b - a)) := by
  have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [sinWindow_nonzero n hn, abs_div, abs_mul, abs_of_pos hba,
    div_le_div_iff₀ (mul_pos hba hn') (mul_pos hn' hba)]
  have hs : |Real.cos ((n : ℝ) * a) - Real.cos ((n : ℝ) * b)| ≤ 2 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_cos ((n : ℝ) * a), Real.cos_le_one ((n : ℝ) * b)],
      by linarith [Real.cos_le_one ((n : ℝ) * a), Real.neg_one_le_cos ((n : ℝ) * b)]⟩
  nlinarith [mul_pos hba hn']

/-! ### Reciprocal-cube tail -/

/-- Telescoped partial sums: `Σ_{p=M+1}^{M+K} p⁻³ ≤ 1/(2M²) - 1/(2(M+K)²)`. -/
theorem inv_cube_partial {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ p ∈ Finset.range K, 1 / (((M + 1 + p : ℕ) : ℝ)) ^ 3 ≤
      1 / (2 * (M : ℝ) ^ 2) - 1 / (2 * ((M + K : ℕ) : ℝ) ^ 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hx : (1 : ℝ) ≤ ((M + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + K)
    set x : ℝ := ((M + K : ℕ) : ℝ) with hxdef
    have e1 : (((M + 1 + K : ℕ) : ℝ)) = x + 1 := by rw [hxdef]; push_cast; ring
    have e2 : (((M + (K + 1) : ℕ) : ℝ)) = x + 1 := by rw [hxdef]; push_cast; ring
    have step : 1 / (x + 1) ^ 3 ≤ 1 / (2 * x ^ 2) - 1 / (2 * (x + 1) ^ 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (x + 1)) (by linarith : (0 : ℝ) ≤ 6 * x + 2)]
    rw [e1, e2]
    linarith

/-- `Σ_{p > M} p⁻³ ≤ 1/(2M²)`. -/
theorem inv_cube_tail {M : ℕ} (hM : 1 ≤ M) :
    ∑' p : ℕ, 1 / (((M + 1 + p : ℕ) : ℝ)) ^ 3 ≤ 1 / (2 * (M : ℝ) ^ 2) :=
  Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun K => by
    have h := inv_cube_partial hM K
    have h0 : 0 ≤ 1 / (2 * ((M + K : ℕ) : ℝ) ^ 2) := by positivity
    linarith

/-! ### Theorem 2 as a named premise -/

def harmonic (J : ℕ) : ℝ := ∑ k ∈ Finset.range J, 1 / ((k : ℝ) + 1)

/-- Operands for the rectangle cross bound under a square cutoff include cutoff `M`, split `J`, active axes
`d`, area fraction `α`, `Λ = Σ_active λ_j⁻¹`, `s⋆ ≤ min_active sin(π λ_j)` (a rational lower
bound such as `2 min(λ_j, 1 - λ_j)` may replace it), and the low mean weight `U_J`. -/
structure RectangleOperands where
  M : ℕ
  J : ℕ
  d : ℕ
  α : ℝ
  Λ : ℝ
  sStar : ℝ
  UJ : ℝ

namespace RectangleOperands

variable (o : RectangleOperands)

/-- `β = 1 - J/(M+1)`. -/
def β : ℝ := 1 - (o.J : ℝ) / ((o.M : ℝ) + 1)

/-- `a_M = 1/M² + 2/(s⋆ (M+1)³)`. -/
def aM : ℝ := 1 / (o.M : ℝ) ^ 2 + 2 / (o.sStar * ((o.M : ℝ) + 1) ^ 3)

/-- `T_J = 2 + 2 H_J + 1/s⋆ + 16 (d - 1)`. -/
def TJ : ℝ := 2 + 2 * harmonic o.J + 1 / o.sStar + 16 * ((o.d : ℝ) - 1)

/-- `A² = 1/(4 α² (J+1)(M+1))`. -/
def nearSq : ℝ := 1 / (4 * o.α ^ 2 * ((o.J : ℝ) + 1) * ((o.M : ℝ) + 1))

/-- `B = √(a_M T_J)/(2 π α)`. -/
def leading : ℝ := Real.sqrt (o.aM * o.TJ) / (2 * Real.pi * o.α)

/-- `E = √(d J (J+1)/2)/(π α M² β)`. -/
def expansion : ℝ :=
  Real.sqrt ((o.d : ℝ) * o.J * ((o.J : ℝ) + 1) / 2) / (Real.pi * o.α * (o.M : ℝ) ^ 2 * o.β)

/-- `F = √(d (1 + 2 H_J))/(π α M β)`. -/
def alternative : ℝ :=
  Real.sqrt ((o.d : ℝ) * (1 + 2 * harmonic o.J)) / (Real.pi * o.α * o.M * o.β)

/-- `C = √(U_J a_M Λ/(2 π² α))`. -/
def centering : ℝ := Real.sqrt (o.UJ * (o.aM * o.Λ / (2 * Real.pi ^ 2 * o.α)))

/-- `Q = A² + (min(B + E, F) + C)²`. -/
def Q : ℝ := o.nearSq + (min (o.leading + o.expansion) o.alternative + o.centering) ^ 2

/-- `θ = S₂/(α (M+1))`. -/
def theta (S2 : ℝ) : ℝ := S2 / (o.α * ((o.M : ℝ) + 1))

/-- Side conditions of the theorem. -/
structure Valid : Prop where
  J_pos : 1 ≤ o.J
  J_lt : o.J < o.M
  d_pos : 1 ≤ o.d
  α_pos : 0 < o.α
  α_le : o.α ≤ 1
  sStar_pos : 0 < o.sStar
  UJ_nonneg : 0 ≤ o.UJ
  UJ_le : o.UJ ≤ o.α⁻¹ - 1
  Λ_nonneg : 0 ≤ o.Λ

variable {o}

theorem Q_nonneg (h : o.Valid) : 0 ≤ o.Q := by
  have hα := h.α_pos
  have hn : 0 ≤ o.nearSq := by unfold nearSq; positivity
  unfold Q
  positivity

theorem theta_nonneg (h : o.Valid) {S2 : ℝ} (hS : 0 ≤ S2) : 0 ≤ o.theta S2 := by
  have hα := h.α_pos
  unfold theta
  positivity

end RectangleOperands

/-- Rectangle cross bound, supplied as a premise. A source
under the square cutoff with operands `o`, retained budget `H(r)² ≤ R₂` and omitted budget
`H(s)² ≤ S₂` has `m² ≤ R₂ S₂ Q` and `t ≤ S₂/(α(M+1))`. Not proved here: the infinite tail needs
a torus `L²` model the lane does not have, and contact with the acquisition stays a premise. -/
structure RectangleCrossBound (o : RectangleOperands) (R2 S2 v t m : ℝ) : Prop where
  valid : o.Valid
  retainedBudget : 0 ≤ R2
  omittedBudget : 0 ≤ S2
  admissible : Admissible v t m
  cross : m ^ 2 ≤ R2 * S2 * o.Q
  omitted : t ≤ o.theta S2

/-- The premise's role: with `v ≤ V` and the square-root-free test `θ ≤ eps`,
`4 R₂ S₂ Q ≤ (eps - θ)²`, the cross decision on `(V, R₂ S₂ Q, θ)` accepts and the source's change
is within `eps`. -/
theorem rectangleCross_accept {o : RectangleOperands} {R2 S2 v t m V eps : ℝ}
    (h : RectangleCrossBound o R2 S2 v t m) (hv : v ≤ V) (hθ : o.theta S2 ≤ eps)
    (htest : 4 * (R2 * S2 * o.Q) ≤ (eps - o.theta S2) ^ 2) :
    crossDecision V (R2 * S2 * o.Q) (o.theta S2) eps = .accept ∧ |2 * m + t| ≤ eps := by
  have hV : 0 ≤ V := h.admissible.retained.trans hv
  have hP : 0 ≤ R2 * S2 * o.Q :=
    mul_nonneg (mul_nonneg h.retainedBudget h.omittedBudget) (o.Q_nonneg h.valid)
  have hθ0 := o.theta_nonneg h.valid h.omittedBudget
  have hacc := (crossDecision_accept_iff hV hP hθ0 (hθ0.trans hθ)).mpr ⟨hθ, htest⟩
  exact ⟨hacc, crossDecision_accept_sound hacc h.admissible hv h.cross h.omitted⟩

/-- Under the premise the cross decision never proves a violation. -/
theorem rectangleCross_ne_violation (o : RectangleOperands) (R2 S2 V eps : ℝ) :
    crossDecision V (R2 * S2 * o.Q) (o.theta S2) eps ≠ .violation :=
  crossDecision_ne_violation _ _ _ _

end
end Navier.Semantics.FreeSurfaceExposureCovariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.polarization_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.polarization_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.half_oscillation_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.half_oscillation_centered

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.half_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.half_oscillation

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cosWindow_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cosWindow_abs_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.sinWindow_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.sinWindow_abs_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.inv_cube_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.inv_cube_partial

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.inv_cube_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.inv_cube_tail

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.RectangleOperands.Q_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.RectangleOperands.Q_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.RectangleOperands.theta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.RectangleOperands.theta_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.rectangleCross_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.rectangleCross_accept

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.rectangleCross_ne_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.rectangleCross_ne_violation
