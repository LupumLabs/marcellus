import Max.Hypotheses.Electrostatics.PolarResidual
import Max.Hypotheses.Electrostatics.PolarBuffered

/-! # From measured moments to a buffered support obstruction

A quadratic majorant on the interval trades one extra degree for an error
which is small at the nodes near the excluded endpoint.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial JetControl
open scoped RealInnerProductSpace

variable {m D N : ℕ} {L : ℝ[X] →ₗ[ℝ] ℝ} {R b τ δ : ℝ}

private theorem first_lower (hm : m ≤ D) (budget : residual L m D ≤ R)
    (square : ∀ f : ℝ[X], 0 ≤ L (f^2)) (f : ℝ[X]) (hf : 2*f.natDegree ≤ D) :
    -(R * ((∫ a in (-1:ℝ)..1, (f^2).eval a) / 2)) ≤
      (∫ a in (-1:ℝ)..1, (f^2*density L m).eval a) / 2 := by
  rw [← mean_apply, ← mean_apply]
  linarith [(abs_le.mp (square_error hm budget f hf)).2, square f]

/-- The global error bounds permit any buffer meeting both inequalities. -/
theorem measured_buffer (hm : m < D) (order : N = (D+m+1)/2)
    (small : residual L m D ≤ δ) (margin : (1+|b|)*residual L m D ≤ τ*δ)
    (hτ : 0 ≤ τ) (square : ∀ f : ℝ[X], 0 ≤ L (f^2))
    (localize : ∀ f : ℝ[X], 0 ≤ L ((C b-X)*f^2)) :
    ((legendre N).roots.toFinset.filter fun a => b+τ < a).card ≤
      m + ((legendre N).roots.toFinset.filter fun a => |(density L m).eval a| ≤ δ).card := by
  refine quadrature_buffer hm order (density_degree L m) ((residual_nonneg ..).trans small)
    hτ (first_lower hm.le small square) ?_
  intro f hf
  have err := (abs_le.mp (localized_error hm.le (le_refl (residual L m D)) b f hf)).2
  have nn : 0 ≤ mean (f^2) := by
    rw [mean_apply]
    exact div_nonneg (intervalIntegral.integral_nonneg (by norm_num)
      fun a _ => by rw [eval_pow]; exact sq_nonneg _) (by norm_num)
  rw [← mean_apply, ← mean_apply]
  linarith [localize f, mul_le_mul_of_nonneg_right margin nn]

/-- Control the absolute localized residual by a polynomial using
`2h |b-a| ≤ (b-a)²+h²`, with h equal to the missing interval length. -/
theorem edge_lower (hm : m ≤ D) (budget : residual L m D ≤ R) (hb : b < 1)
    (localize : ∀ f : ℝ[X], 0 ≤ L ((C b-X)*f^2))
    (f : ℝ[X]) (hf : 2*f.natDegree+1 ≤ D) :
    0 ≤ (∫ a in (-1:ℝ)..1,
      ((C (2*(1-b))*(C b-X)*density L m + C R*((C b-X)^2+C ((1-b)^2)))*f^2).eval a) / 2 := by
  let c := 2*(1-b)
  let g := (C b-X)*f^2
  let F := ((C b-X)^2+C ((1-b)^2))*f^2
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (sub_nonneg.mpr hb.le)
  have dg : (c • g).natDegree ≤ D := by
    have dx : (C b-X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have df : (f^2).natDegree ≤ 2*f.natDegree := natDegree_pow_le
    exact (natDegree_smul_le _ _).trans (natDegree_mul_le.trans (by omega))
  have majorant (a : ℝ) (_ : a ∈ Set.Icc (-1:ℝ) 1) : |(c • g).eval a| ≤ F.eval a := by
    simp only [g, F, eval_smul, smul_eq_mul, eval_mul, eval_add, eval_pow, eval_sub,
      eval_C, eval_X, abs_mul, abs_of_nonneg hc, abs_of_nonneg (sq_nonneg (f.eval a))]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold c
    nlinarith only [sq_nonneg (|b-a| - (1-b)), sq_abs (b-a)]
  have h := (abs_le.mp (transfer hm budget dg majorant)).2
  have eq : (C c*(C b-X)*density L m + C R*((C b-X)^2+C ((1-b)^2)))*f^2 =
      (c • g)*density L m + R • F := by
    simp only [smul_eq_C_mul, g, F]; ring
  rw [← mean_apply, eq, map_add, map_smul, smul_eq_mul]
  have pos : 0 ≤ L (c • g) := by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg hc (localize f)
  linarith

/-- The midpoint buffer costs a factor two on the density threshold,
independent of the length of the omitted interval. -/
theorem measured_edge (hm : m < D) (order : N = (D+m+1)/2)
    (budget : residual L m D ≤ R) (hb : b < 1)
    (square : ∀ f : ℝ[X], 0 ≤ L (f^2)) (localize : ∀ f : ℝ[X], 0 ≤ L ((C b-X)*f^2)) :
    ((legendre N).roots.toFinset.filter fun a => b+(1-b)/2 < a).card ≤
      max m 1 + ((legendre N).roots.toFinset.filter fun a => |(density L m).eval a| ≤ 2*R).card := by
  have hR := (residual_nonneg ..).trans budget
  have first := first_lower hm.le budget square
  have second := edge_lower hm.le budget hb localize
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · exact quadrature_edge_zero order (density_degree L 0) hR hb first second
  · rw [max_eq_left pos]
    exact quadrature_edge hm order (density_degree L m) hR hb pos first second

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : ι → UnitNode Ambient} {w : ι → ℝ} {y : κ → UnitNode Ambient} {v : κ → ℝ}

/-- A bound on the squared norm of each harmonic row, expressed on
all test functions in the layer, controls every normalized projection. -/
theorem projected_rows {ε : ℕ → ℝ} (a : UnitNode Ambient)
    (nonneg : ∀ d, m < d → d ≤ D → 0 ≤ ε d)
    (rows : ∀ j < D, m ≤ j → ∀ f, Band.Layer j f →
      evaluate x w f ^ 2 ≤ (2*((j+1:ℕ):ℝ)+1) * ε (j+1)^2 * Band.pair f f) :
    ∀ d, m < d → d ≤ D → |projection a x w (normalized d)| ≤ ε d := by
  rintro (_ | j) lo hi
  · omega
  let p := normalized (j+1)
  let f := fun z : Ambient => p.eval ⟪a.val,z⟫
  have hp := normalized_spec (j+1)
  have h := rows j hi (by omega) f (layer_of_eigen a hp.1)
  have norm : Band.pair f f = 1 / (2*((j+1:ℕ):ℝ)+1) := by
    have eq := eigen_norm hp.1
    rw [hp.2, one_pow, Latitude.Circle.height_integral (by simp [Ambient]) a] at eq
    simp only [eval_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at eq
    exact eq
  rw [norm, show (2*((j+1:ℕ):ℝ)+1) * ε (j+1)^2 * (1 / (2*((j+1:ℕ):ℝ)+1)) =
    ε (j+1)^2 by field_simp] at h
  exact (sq_le_sq.mp h).trans_eq (abs_of_nonneg (nonneg _ lo hi))

/-- Physical outer residuals inherit radial damping without dividing by
either shell mass. Even empty shells are covered. -/
theorem outer_rows {r : ℝ} (mom : TwoRadius x y w v r D) (a : UnitNode Ambient) :
    ∀ d, 0 < d → d ≤ D → |projection a x w (normalized d)| ≤ r^d * ∑ i, v i := by
  rintro (_ | j) hd hi
  · omega
  have hp := normalized_spec (j+1)
  have eq : projection a x w (normalized (j+1)) =
      -(r^(j+1) * projection a y v (normalized (j+1))) :=
    eq_neg_of_add_eq_zero_left (mom.balance j hi _ (layer_of_eigen a hp.1))
  rw [eq, abs_neg, abs_mul, abs_of_pos (pow_pos mom.radius.1 (j+1))]
  apply mul_le_mul_of_nonneg_left _ (pow_pos mom.radius.1 _).le
  rw [projection_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have ht : ⟪a.val,(y i).val⟫ ∈ Set.Icc (-1:ℝ) 1 :=
    abs_le.mp ((abs_real_inner_le_norm _ _).trans (by rw [a.property, (y i).property, one_mul]))
  have le := eigen_bound hp.1 ht
  rw [hp.2, abs_one] at le
  rw [abs_mul, abs_of_nonneg (mom.inner i)]
  exact mul_le_of_le_one_right (mom.inner i) le

/-- Only active directions constrain the support cutoff. -/
theorem projection_edge (hm : m < D) (order : N = (D+m+1)/2)
    (a : UnitNode Ambient) (hw : ∀ i, 0 ≤ w i)
    (hb : b < 1) (cap : ∀ i, 0 < w i → ⟪a.val,(x i).val⟫ ≤ b)
    (budget : residual (projection a x w) m D ≤ R) :
    ((legendre N).roots.toFinset.filter fun t => b+(1-b)/2 < t).card ≤
      max m 1 + ((legendre N).roots.toFinset.filter fun t =>
        |(density (projection a x w) m).eval t| ≤ 2*R).card := by
  obtain ⟨square, localize⟩ := projection_positive a hw cap
  exact measured_edge hm order budget hb square localize

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
