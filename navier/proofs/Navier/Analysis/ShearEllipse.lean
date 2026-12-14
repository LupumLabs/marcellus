import Navier.Analysis.ShearMixing
import Navier.Analysis.ShearSupport
import Navier.Analysis.ShearStorage

/-!
# A global mixing bound from two scalar tests at the same reference

Align the second output with the pure winner. The first test can then
depend on the phase of the remaining first output. Keeping the tangent
component of the initial displacement avoids a factor of two in energy.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Real Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ε μ M ν X Y A D Q R T : ℝ} {h k φ : H}

/-- The radial drop b and the length a perpendicular to h are both
controlled by the second energy deficit. -/
private theorem disk {a b : ℝ} (hb : 0 ≤ b) (ball : a^2 + b^2 ≤ 2*b)
    (he : 0 < ε) (hn : 0 < ν) (floor : ε * ν ≤ M)
    (hy : 0 ≤ Y) (drop : ε * ν * b ≤ M - Y) :
    ε * ν * a ≤ √(M^2 - Y^2) ∧ ε * ν * b ≤ √(M^2 - Y^2) := by
  have scale := mul_pos he hn
  have bound := mul_nonneg scale.le hb
  have cap : Y ≤ M - ε * ν * b := by linarith only [drop]
  constructor
  · apply le_sqrt_of_sq_le
    linarith only [pow_le_pow_left₀ hy cap 2, mul_le_mul_of_nonneg_right floor bound,
      mul_le_mul_of_nonneg_left ball (sq_nonneg (ε * ν))]
  · apply le_sqrt_of_sq_le
    linarith only [pow_le_pow_left₀ bound drop 2, mul_nonneg hy (bound.trans drop)]

/-- ν is a common lower bound on M/ε and μ - 2εR. The first
initial adjoint may have a radial component of magnitude at most D. -/
theorem two_test_ellipse (he : 0 < ε) (unit : ‖h‖ = 1) (ball : ‖k‖ ≤ 1)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hq : 0 ≤ Q) (hr : 0 ≤ R)
    (hn : 0 < ν) (floor : ε * ν ≤ M) (margin : ν ≤ μ - 2 * ε * R)
    (size : ‖φ‖ ≤ A) (radial : |⟪φ,h⟫_ℝ| ≤ D)
    (first : X ≤ ⟪φ, ε • k - ε • h⟫_ℝ + Q * ‖ε • k - ε • h‖^2)
    (second : Y - M ≤ ⟪μ • h, ε • k - ε • h⟫_ℝ + R * ‖ε • k - ε • h‖^2) :
    Y ≤ M ∧ X^2 ≤ ((A + D + 2 * ε * Q) / ν)^2 * (M^2 - Y^2) := by
  let s := ⟪h,k⟫_ℝ
  have hb : 0 ≤ 1 - s := sub_nonneg.mpr ((real_inner_le_norm _ _).trans (by simpa [unit]))
  have ksq := pow_le_one₀ (norm_nonneg k) ball (n := 2)
  have tangent : ‖k - s • h‖^2 + (1-s)^2 ≤ 2*(1-s) := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm h k, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, unit]
    unfold s
    linarith only [ksq]
  have dist : ‖ε • k - ε • h‖^2 ≤ ε^2 * (2*(1-s)) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real,
      real_inner_comm h k, unit]
    exact mul_le_mul_of_nonneg_left (by unfold s; linarith only [ksq]) (sq_nonneg _)
  have drop : ε * ν * (1-s) ≤ M - Y := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, unit] at second
    change Y - M ≤ μ * (ε * s - ε * 1^2) + _ at second
    linarith only [second, mul_le_mul_of_nonneg_left dist hr,
      mul_le_mul_of_nonneg_right margin (mul_nonneg he.le hb)]
  have ym := sub_nonneg.mp ((mul_nonneg (mul_pos he hn).le hb).trans drop)
  obtain ⟨perp, along⟩ := disk hb tangent he hn floor hy drop
  have proj := (real_inner_le_norm φ (k - s • h)).trans
    (mul_le_mul_of_nonneg_right size (norm_nonneg _))
  rw [inner_sub_right, real_inner_smul_right] at proj
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right] at first
  have cap : X ≤ ε * (A * ‖k - s • h‖ + (D + 2 * ε * Q) * (1-s)) := by
    linarith only [first, mul_le_mul_of_nonneg_left dist hq, mul_le_mul_of_nonneg_left proj he.le,
      mul_le_mul_of_nonneg_right (abs_le.mp radial).1 (mul_nonneg he.le hb)]
  have hd := (abs_nonneg _).trans radial
  have scaled : X ≤ (A + D + 2 * ε * Q) / ν * √(M^2 - Y^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_right cap hn.le,
      mul_le_mul_of_nonneg_left perp ((norm_nonneg _).trans size),
      mul_le_mul_of_nonneg_left along (by positivity : 0 ≤ D + 2 * ε * Q)]
  have sq := pow_le_pow_left₀ hx scaled 2
  rw [mul_pow, sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hy ym 2))] at sq
  exact ⟨ym, sq⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {F : EnergyForms V H} {v W ψ : ℝ → H} {u w : ℝ → V}
  {S : Set (ℝ → H)} {C : H → ℂ × ℂ}

/-- The initial price is an upper bound on the signed stress along a
weak competitor. The joint inequality is on the whole form domain. -/
structure StoredTest (F : EnergyForms V H) (v W ψ : ℝ → H) (w : ℝ → V) (T Q : ℝ) : Prop where
  certificate : ∃ (a : ℝ → H) (B : ℝ → H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (p : ℝ → ℝ),
    AdjointTesting v W ψ a B T ∧ StorageWeight p T ∧ p 0 ≤ Q ∧
    ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x : V,
      B s (F.lift x) (F.lift x) + 2 * p s * (F.L x x + F.B x (w s) x) +
        deriv p s * ‖F.lift x‖^2 ≤ 0

theorem StoredTest.bound (s : StoredTest F v W ψ w T Q) (tests : EnergyTests F v W u w 0 T)
    (ht : 0 ≤ T) :
    ⟪ψ T, v T - W T⟫_ℝ ≤ ⟪ψ 0, v 0 - W 0⟫_ℝ + Q * ‖v 0 - W 0‖^2 := by
  obtain ⟨_, _, _, test, weight, cost, joint⟩ := s.certificate
  exact (tests.storage_exact test ht weight joint).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right cost (sq_nonneg _)) _)

/-- Each path supplies a phase-aligned representative for both readings.
The second adjoint is fixed. The first test can follow the first phase. -/
structure PureReference (F : EnergyForms V H) (S : Set (ℝ → H)) (C : H → ℂ × ℂ)
    (ε T M ν A D Q R : ℝ) where
  W : ℝ → H
  w : ℝ → V
  h : H
  ψ : ℝ → H
  μ : ℝ
  witness : W ∈ S
  pure : (C (W T)).1 = 0
  second : ‖(C (W T)).2‖ = M
  seed : W 0 = ε • h
  unit : ‖h‖ = 1
  radial : ψ 0 = μ • h
  floor : ε * ν ≤ M
  margin : ν ≤ μ - 2 * ε * R
  paths : ∀ v ∈ S, ∃ x ∈ S, ∃ k u χ, x 0 = ε • k ∧ ‖k‖ ≤ 1 ∧
    EnergyTests F x W u w 0 T ∧ StoredTest F x W χ w T Q ∧ StoredTest F x W ψ w T R ∧
    ‖χ 0‖ ≤ A ∧ |⟪χ 0,h⟫_ℝ| ≤ D ∧
    ⟪χ T, x T - W T⟫_ℝ = ‖(C (v T)).1‖ ∧ ⟪ψ T, x T - W T⟫_ℝ = ‖(C (v T)).2‖ - M

def readings (S : Set (ℝ → H)) (C : H → ℂ × ℂ) (T : ℝ) := (fun v : ℝ → H => C (v T)) '' S

theorem PureReference.ellipse (r : PureReference F S C ε T M ν A D Q R)
    (ht : 0 ≤ T) (he : 0 < ε) (hn : 0 < ν) (hq : 0 ≤ Q) (hr : 0 ≤ R) :
    PureBound (Support.pairs (readings S C T)) (M^2) (((A + D + 2 * ε * Q) / ν)^2) := by
  have cap (z : ℝ × ℝ) (hz : z ∈ Support.pairs (readings S C T)) :
      (0 ≤ z.1 ∧ z.2 ∈ Icc (0 : ℝ) (M^2)) ∧
      z.1 ≤ ((A + D + 2 * ε * Q) / ν)^2 * (M^2 - z.2) := by
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hz
    obtain ⟨x, _, k, u, χ, init, ball, energy, first, second, size, radial, one, two⟩ :=
      r.paths v hv
    have x₁ := first.bound energy ht
    have x₂ := second.bound energy ht
    rw [one, init, r.seed] at x₁
    rw [two, init, r.seed, r.radial] at x₂
    obtain ⟨le, bound⟩ := two_test_ellipse he r.unit ball (norm_nonneg _) (norm_nonneg _)
      hq hr hn r.floor r.margin size radial x₁ x₂
    exact ⟨⟨sq_nonneg _, sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) le 2⟩, bound⟩
  refine ⟨⟨_, ⟨r.W, r.witness, rfl⟩, ?_⟩, fun z hz => (cap z hz).1,
    sq_nonneg _, fun z hz => (cap z hz).2⟩
  simp [r.pure, r.second]

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.two_test_ellipse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.two_test_ellipse

/-- info: 'Navier.Shear.Nonlinear.Crossover.StoredTest.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.StoredTest.bound

/-- info: 'Navier.Shear.Nonlinear.Crossover.PureReference.ellipse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.PureReference.ellipse
