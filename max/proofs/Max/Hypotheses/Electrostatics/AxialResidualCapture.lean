import Max.Generated.AxialResidualSource
import Max.Hypotheses.Electrostatics.KernelLatitude

/-! # Axial moment obstructions for positive two-radius rules -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Axial

open Aeneas Aeneas.Std Result WP MaxAxialResidualSource.axial_residual
open core.convert.num.FromU128U32 Finset Module
open scoped RealInnerProductSpace

set_option autoImplicit false

/-- The subtraction is guarded. Even with inconsistent data the test returns a verdict. -/
theorem exact_verdict (m : AxialResidual) :
    let a := m.outer_mass.val
    let total := a + m.inner_mass.val
    let s := m.inner_triple_second.val
    let f := m.abs_inner_first.val
    m.test = ok (if total < s then AxialVerdict.NegativeSquare
      else if 3*a < total-s then .OutsideSphere
      else if a*(total-s) < 3*f*f then .NegativeVariance else .Inconclusive) := by
  dsimp only
  have ha : m.outer_mass.val ≤ U32.max := by scalar_tac
  have hf : m.abs_inner_first.val ≤ U32.max := by scalar_tac
  obtain ⟨t, add, vt⟩ := spec_imp_exists (U128.add_spec (x := «from» m.outer_mass)
    (y := «from» m.inner_mass) (by rw [from_val_eq, from_val_eq]; scalar_tac))
  rw [from_val_eq, from_val_eq] at vt
  simp only [AxialResidual.test, lift, add, bind_tc_ok, gt_iff_lt, UScalar.lt_equiv,
    from_val_eq, vt]
  split
  · rfl
  next h =>
    obtain ⟨s, sub, vs, -⟩ := spec_imp_exists (U128.sub_spec (x := t)
      (y := «from» m.inner_triple_second) (by rw [from_val_eq, vt]; omega))
    rw [from_val_eq, vt] at vs
    obtain ⟨b, mul, vb⟩ := spec_imp_exists (U128.mul_spec (x := 3#u128)
      (y := «from» m.outer_mass) (by rw [from_val_eq]; scalar_tac))
    have three : (3#u128).val = 3 := rfl
    rw [three, from_val_eq] at vb
    simp only [sub, mul, bind_tc_ok, vb, vs]
    split
    · rfl
    next upper =>
      obtain ⟨u, mul₁, vu⟩ := spec_imp_exists (U128.mul_spec (x := 3#u128)
        (y := «from» m.abs_inner_first) (by rw [from_val_eq]; scalar_tac))
      rw [three, from_val_eq] at vu
      have hu : u.val ≤ 3 * U32.max := by omega
      have hs : s.val ≤ 3 * U32.max := by omega
      obtain ⟨l, mul₂, vl⟩ := spec_imp_exists (U128.mul_spec (x := u)
        (y := «from» m.abs_inner_first) (by
          rw [from_val_eq]; exact (Nat.mul_le_mul hu hf).trans (by scalar_tac)))
      obtain ⟨r, mul₃, vr⟩ := spec_imp_exists (U128.mul_spec (x := «from» m.outer_mass)
        (y := s) (by rw [from_val_eq]; exact (Nat.mul_le_mul ha hs).trans (by scalar_tac)))
      simp only [mul₁, mul₂, mul₃, bind_tc_ok, vl, vr, vu, vs,
        from_val_eq, apply_ite (ok : AxialVerdict → _)]

private theorem compatible (m : AxialResidual) {u M F S : ℝ} (hu : 0 < u)
    (mass : m.outer_mass.val * u = M) (first : m.abs_inner_first.val * u = |F|)
    (second : (m.outer_mass.val + m.inner_mass.val : ℝ) * u -
      m.inner_triple_second.val * u = 3 * S)
    (lo : 0 ≤ S) (hi : S ≤ M) (cs : F^2 ≤ M*S) :
    m.test = ok .Inconclusive := by
  let n := m.outer_mass.val + m.inner_mass.val
  let s := m.inner_triple_second.val
  have fits : s ≤ n := by
    have h : (s : ℝ) * u ≤ n * u := by
      simp only [s, n, Nat.cast_add]
      linarith
    exact_mod_cast (le_of_mul_le_mul_right h hu)
  have residual : ((n-s : ℕ) : ℝ) * u = 3*S := by
    rw [Nat.cast_sub fits, sub_mul]
    simpa only [n, s, Nat.cast_add] using second
  have cap : n - s ≤ 3*m.outer_mass.val := by
    have h : ((n-s : ℕ) : ℝ) * u ≤ (3 * m.outer_mass.val : ℝ) * u := by
      rw [residual, mul_assoc, mass]
      exact mul_le_mul_of_nonneg_left hi (by norm_num)
    exact_mod_cast (le_of_mul_le_mul_right h hu)
  have det : 3*m.abs_inner_first.val*m.abs_inner_first.val ≤ m.outer_mass.val*(n-s) := by
    have h : (3 * m.abs_inner_first.val * m.abs_inner_first.val : ℝ) * u^2 ≤
        (m.outer_mass.val : ℝ) * ((n-s : ℕ) : ℝ) * u^2 := by
      calc
        _ = 3 * (m.abs_inner_first.val * u)^2 := by ring
        _ ≤ M * (3*S) := by rw [first, sq_abs]; linarith
        _ = _ := by rw [← residual, ← mass]; ring
    exact_mod_cast (le_of_mul_le_mul_right h (sq_pos_of_pos hu))
  rw [exact_verdict, if_neg fits.not_gt, if_neg cap.not_gt, if_neg det.not_gt]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r : ℝ} {D : ℕ}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem triple (x : κ → UnitNode V) (w : κ → ℝ) (z : V → ℝ) :
    evaluate x w (fun t => 3*z t^2-1) =
      3*evaluate x w (fun t => z t^2) - ∑ i, w i := by
  simp only [evaluate, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Any obstruction excludes every choice of positive outer atoms with these
inner data. The first moment is signed before taking its magnitude. -/
theorem of_rule (mom : TwoRadius x y w v r D) (dim : finrank ℝ V = 3)
    (budget : 2 ≤ D) (a : UnitNode V) (m : AxialResidual) {u : ℝ} (hu : 0 < u)
    (outer : m.outer_mass.val * u = ∑ i, w i)
    (inner : m.inner_mass.val * u = ∑ i, v i)
    (first : m.abs_inner_first.val * u = |r * evaluate y v (fun t => ⟪a.val,t⟫)|)
    (second : m.inner_triple_second.val * u =
      (1-r^2)*(∑ i, v i) + 3*r^2*evaluate y v (fun t => ⟪a.val,t⟫^2)) :
    m.test = ok .Inconclusive := by
  let z (t : V) := ⟪a.val,t⟫
  have h₁ := mom.balance 0 (by omega) _ (Latitude.one dim a)
  have h₂ := mom.balance 1 (by omega) _ (Latitude.two dim a)
  rw [triple x w z, triple y v z] at h₂
  apply compatible m hu outer (F := evaluate x w z) (S := evaluate x w (fun t => z t^2))
  · rw [first, eq_neg_of_add_eq_zero_left h₁, pow_one, abs_neg]
  · rw [add_mul, outer, inner, second]
    linear_combination -h₂
  · exact sum_nonneg fun i _ => mul_nonneg (mom.outer i) (sq_nonneg _)
  · apply sum_le_sum
    intro i _
    have bound : |z (x i).val| ≤ 1 := by
      simpa [z, a.property, (x i).property] using abs_real_inner_le_norm a.val (x i).val
    apply mul_le_of_le_one_right (mom.outer i)
    simpa using pow_le_pow_left₀ (abs_nonneg _) bound 2
  · have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * z (x i).val)
    simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (mom.outer _), evaluate] using cs

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Axial
