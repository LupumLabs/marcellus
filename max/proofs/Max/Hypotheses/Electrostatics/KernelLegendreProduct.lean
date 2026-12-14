import Max.Hypotheses.Electrostatics.KernelLegendreProductPolynomial
import Max.Hypotheses.Electrostatics.KernelLatitudeCrossingLayers
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Legendre product formula for a height harmonic

Averaging the pole around a circle preserves orthogonality to all lower
degrees. A finite area quadrature makes the interchange with the longitude
integral a finite sum. The averaged polynomial is thus proportional to the
original one, including the case of a vanishing top coefficient.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle

set_option autoImplicit false
noncomputable section

open Polynomial Module MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (e : OrthonormalBasis (Fin 3) ℝ V) {c t : ℝ}

private def pole (t φ : ℝ) : V :=
  t • e 0 + (Real.sqrt (1-t^2) * Real.cos φ) • e 1 +
    (Real.sqrt (1-t^2) * Real.sin φ) • e 2

private theorem pole_unit (ht : t ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) : ‖pole e t φ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq]
  simp only [pole, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    e.inner_eq_ite]
  norm_num [Fin.ext_iff]
  linear_combination Real.sqrt (1-t^2)^2 * Real.sin_sq_add_cos_sq φ +
    Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith [ht.1, ht.2])

private theorem pole_height (t φ : ℝ) : ⟪e 0, pole e t φ⟫ = t := by
  norm_num [Fin.ext_iff, pole, inner_add_right, real_inner_smul_right, e.inner_eq_ite]

/-- Each admissible height occurs on the unit sphere about any prescribed axis. -/
theorem exists_height [FiniteDimensional ℝ V] (dim : finrank ℝ V = 3) (a : UnitNode V)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : ∃ z : V, ‖z‖ = 1 ∧ ⟪a.val,z⟫ = t := by
  let b := Rotation.basis dim
  let T := (ℝ ∙ (b 0 - a.val))ᗮ.reflection
  have h : T (b 0) = a.val := Submodule.reflection_sub ((b.orthonormal.1 0).trans a.property.symm)
  refine ⟨T (pole b t 0), (T.norm_map _).trans (pole_unit b ht 0), ?_⟩
  rw [← h, T.inner_map_map, pole_height]

private theorem pole_average (p : ℝ[X]) (c : ℝ) (z : V) (hz : ‖z‖ = 1) :
    (∫ φ in (0 : ℝ)..2 * Real.pi, p.eval ⟪pole e c φ, z⟫) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, p.eval (dot c ⟪e 0, z⟫ φ) := by
  let w : ℂ := ⟨⟪e 1,z⟫, ⟪e 2,z⟫⟩
  have norm : ‖w‖ = Real.sqrt (1 - ⟪e 0,z⟫^2) := by
    have h : ⟪e 0,z⟫^2 + ⟪e 1,z⟫^2 + ⟪e 2,z⟫^2 = 1 := by
      simpa only [LinearIsometryEquiv.norm_map, hz, one_pow, Fin.sum_univ_three,
        e.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
        (EuclideanSpace.norm_sq_eq (e.repr z)).symm
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    dsimp only [w]
    linarith
  let f := fun x => p.eval (c * ⟪e 0,z⟫ + Real.sqrt (1-c^2) * Real.sqrt (1-⟪e 0,z⟫^2) * x)
  refine Eq.trans ?_ (shift_cos f (-w.arg))
  apply intervalIntegral.integral_congr
  intro φ _
  simp only [pole, inner_add_left, real_inner_smul_left, f, ← sub_eq_add_neg, Real.cos_sub,
    ← norm]
  apply congrArg (fun x => p.eval x)
  have hc : ‖w‖ * Real.cos w.arg = ⟪e 1,z⟫ := Complex.norm_mul_cos_arg w
  have hs : ‖w‖ * Real.sin w.arg = ⟪e 2,z⟫ := Complex.norm_mul_sin_arg w
  linear_combination -Real.sqrt (1-c^2) * Real.cos φ * hc - Real.sqrt (1-c^2) * Real.sin φ * hs

private theorem eval_mem (u : V) (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n) :
    (fun z => p.eval ⟪u,z⟫) ∈ space V n := by
  have lin : ⇑(innerₗ V u) ∈ space V 1 := by
    rw [space_one]
    exact ⟨0, innerₗ V u, by simp⟩
  have h : (fun z => p.eval ⟪u,z⟫) =
      ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i • (⇑(innerₗ V u) ^ i) := by
    funext z
    simp only [eval_eq_sum_range, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
      innerₗ_apply_apply]
  rw [h]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (mono ?_ (pow_mem lin i))
  have := Finset.mem_range.mp hi
  omega

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ} {p q : ℝ[X]}

private theorem pole_orth (a : UnitNode V) (layer : Band.Layer n (fun z => p.eval ⟪a.val,z⟫))
    (u : V) (hu : ‖u‖ = 1) (v : V) (dq : q.natDegree ≤ n) :
    Band.pair (fun z => p.eval ⟪u,z⟫) (fun z => q.eval ⟪v,z⟫) = 0 := by
  let T := (ℝ ∙ (a.val - u))ᗮ.reflection
  have h : T a.val = u := Submodule.reflection_sub (a.property.trans hu.symm)
  have eq := area_invariant T (fun z => p.eval ⟪u,z⟫ * q.eval ⟪v,z⟫)
    ((p.continuous.comp (continuous_const.inner continuous_id)).mul
      (q.continuous.comp (continuous_const.inner continuous_id)))
  have h₁ (z : V) : ⟪u, T z⟫ = ⟪a.val,z⟫ := by rw [← h, T.inner_map_map]
  have h₂ (z : V) : ⟪v, T z⟫ = ⟪T.symm v,z⟫ := by rw [← T.inner_map_map (T.symm v), T.apply_symm_apply]
  simp only [h₁, h₂] at eq
  exact eq.trans (layer.2 _ (eval_mem _ _ dq))

private theorem average_orth (a : UnitNode V) (deg : p.natDegree ≤ n+1)
    (layer : Band.Layer n (fun z => p.eval ⟪a.val,z⟫)) (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (dq : q.natDegree ≤ n+1) (avg : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..2 * Real.pi, p.eval (dot c t φ)) / (2 * Real.pi) = q.eval t)
    {s : ℝ[X]} (ds : s.natDegree ≤ n) :
    Band.pair (fun z => q.eval ⟪e 0,z⟫) (fun z => s.eval ⟪e 0,z⟫) = 0 := by
  obtain ⟨m, _, x, _, unit, _, _, w, _, _, rule⟩ := exists_area_quadrature e 0 (n+1+n)
  have sum (u : V) (f : ℝ[X]) (df : f.natDegree ≤ n+1) :
      Band.pair (fun z => f.eval ⟪u,z⟫) (fun z => s.eval ⟪e 0,z⟫) =
        ∑ i, w i * (f.eval ⟪u,x i⟫ * s.eval ⟪e 0,x i⟫) :=
    (rule _ (mul_mem (eval_mem u f df) (eval_mem (e 0) s ds))).symm
  have zero (φ : ℝ) : ∑ i, w i * (p.eval ⟪pole e c φ,x i⟫ * s.eval ⟪e 0,x i⟫) = 0 := by
    rw [← sum _ p deg, pole_orth a layer _ (pole_unit e hc φ) _ ds]
  rw [sum _ q dq]
  calc
    _ = (∫ φ in (0 : ℝ)..2 * Real.pi, ∑ i, w i *
        (p.eval ⟪pole e c φ,x i⟫ * s.eval ⟪e 0,x i⟫)) / (2 * Real.pi) := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable
        (by unfold pole; fun_prop) _ _), Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have ht : ⟪e 0,x i⟫ ∈ Set.Icc (-1 : ℝ) 1 :=
        abs_le.mp ((abs_real_inner_le_norm _ _).trans (by rw [e.orthonormal.1, unit, one_mul]))
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        pole_average e p c _ (unit i), ← avg _ ht]
      ring
    _ = 0 := by simp [zero]

private theorem zonal_zero (dq : q.natDegree ≤ n)
    (orth : Band.pair (fun z => q.eval ⟪e 0,z⟫) (fun z => q.eval ⟪e 0,z⟫) = 0)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : q.eval t = 0 := by
  have h := square_detects (eval_mem (e 0) q dq) (by simpa only [Band.pair, sq] using orth)
    ⟨pole e t 0, pole_unit e ht 0⟩
  simpa only [pole_height] using h

include e in
private theorem proportional (a : UnitNode V) (deg : p.natDegree ≤ n+1)
    (layer : Band.Layer n (fun z => p.eval ⟪a.val,z⟫)) (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (dq : q.natDegree ≤ n+1) (avg : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..2 * Real.pi, p.eval (dot c t φ)) / (2 * Real.pi) = q.eval t) :
    ∃ k : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, q.eval t = k * p.eval t := by
  by_cases h : p.coeff (n+1) = 0
  · have low : p.natDegree ≤ n := natDegree_le_pred deg h
    have zero {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) : p.eval s = 0 :=
      zonal_zero e low (pole_orth a layer _ (e.orthonormal.1 0) _ low) hs
    refine ⟨0, fun t ht => ?_⟩
    rw [← avg _ ht]
    simp [fun φ => zero (dot_mem hc ht φ)]
  let k := q.coeff (n+1) / p.coeff (n+1)
  let s := q - C k * p
  have low : s.natDegree ≤ n := by
    have bound := (natDegree_sub_le q (C k * p)).trans
      (max_le dq ((natDegree_C_mul_le k p).trans deg))
    exact natDegree_le_pred bound (by rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h, sub_self])
  have ortho : Band.pair (fun z => s.eval ⟪e 0,z⟫) (fun z => s.eval ⟪e 0,z⟫) = 0 := by
    have eq : (fun z => s.eval ⟪e 0,z⟫) =
        (fun z => q.eval ⟪e 0,z⟫) - k • (fun z => p.eval ⟪e 0,z⟫) := by
      funext z
      simp [s]
    conv => lhs; arg 1; rw [eq]
    change Band.pairing (restrict (eval_mem (e 0) q dq) - k • restrict (eval_mem (e 0) p deg))
      (restrict (eval_mem (e 0) s low)) = 0
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    exact (congrArg₂ (fun x y : ℝ => x - k * y) (average_orth e a deg layer hc dq avg low)
      (pole_orth a layer _ (e.orthonormal.1 0) _ low)).trans (by simp)
  refine ⟨k, fun t ht => ?_⟩
  simpa only [s, eval_sub, eval_mul, eval_C, sub_eq_zero] using zonal_zero e low ortho ht

/-- Longitude averaging acts by a scalar on a height harmonic. The endpoint
identity determines the normalization without requiring division by its value. -/
theorem exists_multiplier (dim : finrank ℝ V = 3) (a : UnitNode V) (n : ℕ) (p : ℝ[X])
    (deg : p.natDegree ≤ n + 1) (layer : Band.Layer n (fun z => p.eval ⟪a.val, z⟫))
    {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ k : ℝ, k * p.eval 1 = p.eval c ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..2 * Real.pi, p.eval (dot c t φ)) / (2 * Real.pi) = k * p.eval t := by
  obtain ⟨q, dq, avg⟩ := average_polynomial c p
  obtain ⟨k, eq⟩ := proportional (Rotation.basis dim) a deg layer hc (dq.trans deg) avg
  refine ⟨k, ?_, fun t ht => (avg _ ht).trans (eq _ ht)⟩
  have h : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by simp
  rw [← eq 1 h, ← avg 1 h]
  simp [dot, intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel_left₀,
    Real.pi_ne_zero]

/-- Product formula for a height harmonic on the two-sphere. -/
theorem product_formula (dim : finrank ℝ V = 3) (a : UnitNode V) (n : ℕ) (p : ℝ[X])
    (deg : p.natDegree ≤ n + 1) (layer : Band.Layer n (fun z => p.eval ⟪a.val, z⟫))
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    p.eval 1 * ((∫ φ in (0 : ℝ)..2 * Real.pi, p.eval (dot c t φ)) / (2 * Real.pi)) =
      p.eval c * p.eval t := by
  obtain ⟨k, endpoint, eq⟩ := exists_multiplier dim a n p deg layer hc
  rw [eq _ ht, ← endpoint]
  ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle
