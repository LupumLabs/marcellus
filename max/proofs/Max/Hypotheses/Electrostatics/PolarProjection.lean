import Max.Hypotheses.Electrostatics.KernelJetsTailSeries
import Max.Hypotheses.Electrostatics.KernelLayerLinear
import Max.Hypotheses.Electrostatics.KernelLegendrePoisson

/-! # Harmonic gaps projected onto a polar axis

A polynomial solution of the Legendre equation agrees, up to scale,
with the monic zonal layer about any pole. Thus the same gap holds
for the moments of the projected finite measure. For two meridians
and a belt we also construct a pole with an explicit empty cap.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open JetControl Polynomial Latitude.Circle.Legendre
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- The polynomial moments of the heights measured along the axis `a`. -/
def projection (a : UnitNode Ambient) (x : ι → UnitNode Ambient) (w : ι → ℝ) :
    ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∑ i, w i * p.eval ⟪a.val, (x i).val⟫
  map_add' p q := by simp only [eval_add, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, Finset.mul_sum]

theorem projection_apply (a : UnitNode Ambient) (x : ι → UnitNode Ambient)
    (w : ι → ℝ) (p : ℝ[X]) :
    projection a x w p = ∑ i, w i * p.eval ⟪a.val, (x i).val⟫ := rfl

/-- The pole value fixes the scale, including the zero solution. -/
theorem proportional {n : ℕ} {p q : ℝ[X]} (hp : Eigen n p) (hq : Eigen n q)
    (hne : q.eval 1 ≠ 0) : ∃ c : ℝ, p = c • q := by
  let c := p.eval 1 / q.eval 1
  refine ⟨c, sub_eq_zero.mp ?_⟩
  have diff : Eigen n (p - c • q) := by
    unfold Eigen flux at *
    rw [map_sub, map_smul, mul_sub, mul_smul_comm, map_sub, map_smul, hp, hq,
      mul_sub, mul_smul_comm]
  by_contra h
  apply Meridian.Tail.pole_ne_zero diff h
  rw [eval_sub, eval_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]

theorem layer_of_eigen (a : UnitNode Ambient) {n : ℕ} {p : ℝ[X]}
    (hp : Eigen (n+1) p) : Band.Layer n (fun z => p.eval ⟪a.val, z⟫) := by
  have dim : Module.finrank ℝ Ambient = 3 := by simp [Ambient]
  obtain ⟨q, -, lead, layer, -⟩ := Latitude.exists_monic_layer dim a n
  have ne := Meridian.Tail.pole_ne_zero (eigen_of_layer dim a n q layer)
    (by intro h; simp [h] at lead)
  obtain ⟨c, rfl⟩ := proportional hp (eigen_of_layer dim a n q layer) ne
  simpa only [eval_smul, Pi.smul_def] using layer.smul c

/-- The spherical gap on layers indexed by `m ≤ n < D` kills all projected
Legendre moments of degrees `m < d ≤ D`. -/
theorem projection_gap {m D : ℕ} (a : UnitNode Ambient) {x : ι → UnitNode Ambient}
    {w : ι → ℝ} (gap : ∀ n < D, m ≤ n → ∀ f, Band.Layer n f → evaluate x w f = 0) :
    ∀ d : ℕ, m < d → d ≤ D → ∀ p : ℝ[X], p.natDegree ≤ d → Eigen d p →
      projection a x w p = 0 := by
  rintro (_ | n) lo hi p _ hp
  · omega
  exact gap n hi (Nat.le_of_lt_succ lo) _ (layer_of_eigen a hp)

/-- A pole between the two meridians, with half the horizontal radius
of the boundary of the belt, leaves an open cap empty. -/
theorem strip_axis {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ a : UnitNode Ambient, ∀ z : UnitNode Ambient,
      (xy z.val = 0 ∨ z.val 2 ^ 2 ≤ s) → ⟪a.val, z.val⟫ ≤ 1 - (1-s)/16 := by
  let r := Real.sqrt ((1-s)/8)
  let t := Real.sqrt (1-(1-s)/4)
  have hr : r^2 = (1-s)/8 := Real.sq_sqrt (by linarith)
  have ht : t^2 = 1-(1-s)/4 := Real.sq_sqrt (by linarith)
  let u : Ambient := WithLp.toLp 2 ![r, r, t]
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow]
    change r^2 + r^2 + t^2 = 1
    linarith
  refine ⟨⟨u, hu⟩, ?_⟩
  intro z hz
  have sep : (1-s)/8 ≤ (r - z.val 0)^2 + (r - z.val 1)^2 := by
    rcases hz with meridian | belt
    · change z.val 0 * z.val 1 = 0 at meridian
      rcases mul_eq_zero.mp meridian with h | h
      · rw [h, sub_zero, hr]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [h, sub_zero, hr]
        exact le_add_of_nonneg_left (sq_nonneg _)
    · linarith [Cubic.sphere_eq z, sq_nonneg (2*r - z.val 0), sq_nonneg (2*r - z.val 1)]
  have dist : (1-s)/8 ≤ ‖u - z.val‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact sep.trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [norm_sub_sq_real, hu, z.property] at dist
  change ⟪u, z.val⟫ ≤ _
  linarith

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
