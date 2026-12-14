import Max.Hypotheses.Electrostatics.KernelJetsFourierCircle
import Max.Hypotheses.Electrostatics.KernelJetsOrbitLayer
import Max.Hypotheses.Electrostatics.KernelLatitudeAdjoint

/-! # Orthogonality of the two longitude profiles

Rotating a finite exact area rule around the first axis transfers its
integral to the ordinary height interval. A homogeneous horizontal test
isolates one cosine mode and supplies the second radius factor.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail

set_option autoImplicit false
noncomputable section

open JetControl Polynomial Latitude.Circle
open MeasureTheory hiding average
open scoped RealInnerProductSpace

private def rotate (θ : ℝ) : Ambient ≃ₗᵢ[ℝ] Ambient :=
  let T : Ambient →ₗᵢ[ℝ] Ambient :=
    { toFun := fun z => !₂[z 0, Real.cos θ * z 1 - Real.sin θ * z 2,
        Real.sin θ * z 1 + Real.cos θ * z 2]
      map_add' := by
        intro z w
        ext k
        fin_cases k <;> simp <;> ring
      map_smul' := by
        intro r z
        ext k
        fin_cases k <;> simp <;> ring
      norm_map' := by
        intro z
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        change z 0 ^ 2 + (Real.cos θ * z 1 - Real.sin θ * z 2)^2 +
          (Real.sin θ * z 1 + Real.cos θ * z 2)^2 = _
        linear_combination (z 1^2 + z 2^2) * Real.sin_sq_add_cos_sq θ }
  T.toLinearIsometryEquiv rfl

private theorem longitude (z : Ambient) (hz : ‖z‖ = 1) :
    ∃ φ, ∀ θ : ℝ, rotate θ z = circle (z 0) (θ+φ) := by
  let w : ℂ := ⟨z 1, z 2⟩
  have norm : ‖w‖ = Real.sqrt (1-z 0^2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    dsimp only [w]
    linarith [Cubic.sphere_eq ⟨z,hz⟩]
  refine ⟨w.arg, fun θ => ?_⟩
  have hc : ‖w‖ * Real.cos w.arg = z 1 := Complex.norm_mul_cos_arg w
  have hs : ‖w‖ * Real.sin w.arg = z 2 := Complex.norm_mul_sin_arg w
  ext k
  fin_cases k
  · rfl
  · change Real.cos θ * z 1 - Real.sin θ * z 2 = Real.sqrt (1-z 0^2) * Real.cos (θ+w.arg)
    rw [Real.cos_add, ← norm]
    linear_combination -Real.cos θ * hc + Real.sin θ * hs
  · change Real.sin θ * z 1 + Real.cos θ * z 2 = Real.sqrt (1-z 0^2) * Real.sin (θ+w.arg)
    rw [Real.sin_add, ← norm]
    linear_combination -Real.sin θ * hc - Real.cos θ * hs

private theorem average_rotate (f : Ambient → ℝ) (z : Ambient) (hz : ‖z‖ = 1) :
    average (fun θ => f (rotate θ z)) = average (fun θ => f (circle (z 0) θ)) := by
  obtain ⟨φ, hφ⟩ := longitude z hz
  simp_rw [hφ]
  apply average_shift (f := fun θ => f (circle (z 0) θ))
  intro θ
  simp [circle]

private theorem height_mem (q : ℝ[X]) :
    (fun z : Ambient => q.eval (z 0)) ∈ space Ambient q.natDegree := by
  have eq : (fun z : Ambient => q.eval (z 0)) =
      ∑ j ∈ Finset.range (q.natDegree+1), q.coeff j • (coord 0 ^ j) := by
    funext z
    simp only [eval_eq_sum_range, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply,
      smul_eq_mul, coord]
  rw [eq]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (mono ?_ (pow_mem (coord_mem 0) j))
  have := Finset.mem_range.mp hj
  omega

private theorem horizontal {m : ℕ} (hm : m = 0 ∨ m = 4) :
    ∃ a ∈ space Ambient m, ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ θ,
      a (circle t θ) = (1-t^2)^(m/2) * Real.cos (m*θ) := by
  rcases hm with rfl | rfl
  · exact ⟨_, const_mem 1, by simp⟩
  let y := coord 1
  let z := coord 2
  refine ⟨(y^2+z^2)^2 - (8:ℝ) • (y*z)^2, ?_, fun t ht θ => ?_⟩
  · exact Submodule.sub_mem _ (pow_mem (Submodule.add_mem _ (pow_mem (coord_mem 1) 2)
      (pow_mem (coord_mem 2) 2)) 2) (Submodule.smul_mem _ _
        (pow_mem (mul_mem (coord_mem 1) (coord_mem 2)) 2))
  · have hs : Real.sqrt (1-t^2)^2 = 1-t^2 :=
      Real.sq_sqrt (by nlinarith [ht.1, ht.2])
    have eq : Real.cos (4*θ) = 1 - 8 * (Real.sin θ^2 - Real.sin θ^4) := by
      have h := weight_eq θ
      unfold weight at h
      linarith
    norm_num [y, z, coord, circle, Matrix.cons_val_two, mul_pow, hs, eq, Real.cos_sq']
    ring

private theorem area_zero {n : ℕ} {f : Ambient → ℝ} (hf : f ∈ space Ambient n)
    (zero : (⨍ z, f z.val ∂(volume : Measure Ambient).toSphere) = 0) (p : ℝ[X])
    (agree : ∀ t ∈ Set.Icc (-1:ℝ) 1, average (fun θ => f (circle t θ)) = p.eval t) :
    (∫ t in (-1:ℝ)..1, p.eval t) = 0 := by
  have dim : Module.finrank ℝ Ambient = 3 := by simp [Ambient]
  let axis : UnitNode Ambient := ⟨EuclideanSpace.single 0 1, by simp⟩
  have axis_eq (z : Ambient) : ⟪axis.val,z⟫ = z 0 := by
    simp [axis, EuclideanSpace.inner_single_left]
  obtain ⟨k, _, z, _, unit, _, _, w, _, _, rule⟩ :=
    exists_area_quadrature (Rotation.basis dim) 0 (max n p.natDegree)
  have vanish (θ : ℝ) : ∑ j, w j * f (rotate θ (z j)) = 0 := by
    exact (rule _ (mono (le_max_left _ _) (precompose_mem (rotate θ) hf))).trans
      ((area_invariant (rotate θ) f (continuous_of_mem hf)).symm.trans zero)
  have cont (j : Fin k) : Continuous (fun θ => f (rotate θ (z j))) := by
    obtain ⟨φ, hφ⟩ := longitude _ (unit j)
    simp_rw [hφ]
    exact (continuous_of_mem hf).comp ((circle_cont _).comp (continuous_id.add continuous_const))
  rw [height_integral dim axis]
  simp only [axis_eq]
  rw [← rule _ (mono (le_max_right _ _) (height_mem p))]
  apply mul_eq_zero_of_right
  calc
    _ = average (fun θ => ∑ j, w j * f (rotate θ (z j))) := by
      unfold average
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        (Continuous.intervalIntegrable (by exact continuous_const.mul (cont j)) _ _)), Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have ht : z j 0 ∈ Set.Icc (-1:ℝ) 1 := by
        rw [← axis_eq]
        exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
          (by rw [axis.property, unit, one_mul]))
      rw [intervalIntegral.integral_const_mul, mul_div_assoc, ← agree _ ht,
        ← average_rotate _ _ (unit j)]
      rfl
    _ = 0 := by simp [average, vanish]

/-- Lower-degree tests against a layer remain orthogonal after extracting
a longitude coefficient and its radius factor. -/
theorem mode_orthogonal {i m : ℕ} {f : Ambient → ℝ} (hm : m = 0 ∨ m = 4)
    (hf : Band.Layer i f) {p : ℝ[X]}
    (agree : ∀ t ∈ Set.Icc (-1:ℝ) 1,
      average (fun θ => Real.cos (m*θ) * f (circle t θ)) = (1-t^2)^(m/2) * p.eval t)
    (q : ℝ[X]) (dq : q.natDegree < i+1-m) :
    (∫ t in (-1:ℝ)..1, (1-t^2)^m * p.eval t * q.eval t) = 0 := by
  obtain ⟨a, ha, eq⟩ := horizontal hm
  let b := fun z : Ambient => q.eval (z 0)
  have hb : a*b ∈ space Ambient i := mono (by omega) (mul_mem ha (height_mem q))
  let P := (1-X^2)^m * p * q
  have evalP (t : ℝ) : P.eval t = (1-t^2)^m * p.eval t * q.eval t := by simp [P]
  simp_rw [← evalP]
  refine area_zero (mul_mem hf.1 hb) (hf.2 _ hb) P ?_
  intro t ht
  have factor (θ : ℝ) : (f*(a*b)) (circle t θ) =
      ((1-t^2)^(m/2) * q.eval t) * (Real.cos (m*θ) * f (circle t θ)) := by
    simp only [Pi.mul_apply, eq t ht]
    change f _ * (_ * q.eval t) = _
    ring
  simp_rw [factor]
  rw [average, intervalIntegral.integral_const_mul, mul_div_assoc]
  change _ * average (fun θ => Real.cos (m*θ) * f (circle t θ)) = _
  rw [agree t ht, evalP]
  have even : m/2 + m/2 = m := by omega
  rw [mul_mul_mul_comm, ← pow_add, even]
  ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail
