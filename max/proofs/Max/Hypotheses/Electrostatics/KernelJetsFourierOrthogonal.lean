import Max.Hypotheses.Electrostatics.KernelJetsControl
import Max.Hypotheses.Electrostatics.KernelLegendrePoisson
import Max.Hypotheses.Electrostatics.KernelLatitudeCrossingMoments

/-! # Orthogonal height polynomials for Fourier modes

The Legendre equation gives orthogonality at order zero. Moving one
derivative onto a test raises its degree by at most one and removes one
power of the latitude weight. This identifies every order by induction.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail

set_option autoImplicit false
noncomputable section

open Polynomial JetControl Latitude.Circle.Legendre Set

variable {n m : ℕ} {P p : ℝ[X]}

private theorem eigen_orthogonal (lt : m < n) (hP : Eigen n P) (hp : Eigen m p) :
    (∫ t in (-1:ℝ)..1, p.eval t * P.eval t) = 0 := by
  let w := P * flux p - flux P * p
  have d (t : ℝ) : (derivative w).eval t =
      (n*((n:ℝ)+1) - m*((m:ℝ)+1)) * (p.eval t * P.eval t) := by
    unfold Eigen at hp hP
    unfold w
    rw [map_sub, derivative_mul, derivative_mul, hp, hP]
    simp only [flux, eval_sub, eval_add, eval_mul, eval_natCast, eval_neg, eval_one]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1:ℝ)) (b := 1)
    (f := fun t => w.eval t) (fun t _ => w.hasDerivAt t)
    ((derivative w).continuous.intervalIntegrable _ _)
  simp_rw [d, intervalIntegral.integral_const_mul] at h
  have pos : 0 < n*((n:ℝ)+1) - m*((m:ℝ)+1) := by
    have bound : (m : ℝ) < n := by exact_mod_cast lt
    nlinarith
  apply (mul_eq_zero.mp _).resolve_left pos.ne'
  simpa [w, flux] using h

private theorem base_orthogonal (hP : Eigen n P) (q : ℝ[X]) (dq : q.natDegree < n) :
    (∫ t in (-1:ℝ)..1, q.eval t * P.eval t) = 0 := by
  have dim : Module.finrank ℝ Ambient = 3 := by simp [Ambient]
  let a : UnitNode Ambient := ⟨EuclideanSpace.single 2 1, by simp⟩
  refine Latitude.moments_ext dim a (F := Latitude.integralMoment _ P.continuousOn) (G := 0)
    (N := q.natDegree) ?_ ?_ q le_rfl
  · exact eigen_orthogonal (by omega : 0 < n) hP (p := 1) (by simp [Eigen, flux])
  · intro k hk u _ hu _
    exact eigen_orthogonal (by omega : k+1 < n) hP (eigen_of_layer dim a k u hu)

private def adjoint (m : ℕ) (q : ℝ[X]) :=
  derivative ((1-X^2)*q) - C (2*m:ℝ)*(X*q)

private theorem adjoint_degree (m : ℕ) (q : ℝ[X]) :
    (adjoint m q).natDegree ≤ q.natDegree + 1 := by
  have bound : ((1-X^2)*q).natDegree ≤ 2 + q.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right ((natDegree_sub_le _ _).trans (by simp)) _)
  refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans ?_))
  · rw [natDegree_derivative]
    omega
  · exact natDegree_mul_le.trans (by simp [add_comm])

private theorem by_parts (m : ℕ) (r q : ℝ[X]) :
    (∫ t in (-1:ℝ)..1, (1-t^2)^(m+1) * (derivative r).eval t * q.eval t) +
    (∫ t in (-1:ℝ)..1, (1-t^2)^m * r.eval t * (adjoint m q).eval t) = 0 := by
  let w := (1-X^2)^(m+1)*r*q
  have d (t : ℝ) : (derivative w).eval t =
      (1-t^2)^(m+1) * (derivative r).eval t * q.eval t +
      (1-t^2)^m * r.eval t * (adjoint m q).eval t := by
    simp [w, adjoint, derivative_mul, derivative_pow, pow_succ (1-t^2) m]
    ring
  rw [← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp_rw [← d]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => w.eval t) (fun t _ => w.hasDerivAt t)
    ((derivative w).continuous.intervalIntegrable _ _)]
  simp [w]

private theorem derivative_orthogonal (hP : Eigen n P) (m : ℕ) (q : ℝ[X])
    (dq : q.natDegree < n-m) :
    (∫ t in (-1:ℝ)..1, (1-t^2)^m * (derivative^[m] P).eval t * q.eval t) = 0 := by
  induction m generalizing q with
  | zero => simpa [mul_comm] using base_orthogonal hP q dq
  | succ m ih =>
    have h := by_parts m (derivative^[m] P) q
    rw [ih _ (by have := adjoint_degree m q; omega), add_zero] at h
    rw [Function.iterate_succ_apply']
    exact h

private theorem zero_of_orthogonal {k : ℕ} (dp : p.natDegree ≤ k) (top : p.coeff k = 0)
    (orth : ∀ q : ℝ[X], q.natDegree < k →
      (∫ t in (-1:ℝ)..1, (1-t^2)^m * p.eval t * q.eval t) = 0) : p = 0 := by
  by_contra ne
  have lt : p.natDegree < k := dp.lt_of_ne fun eq =>
    (leadingCoeff_ne_zero.mpr ne) (by rw [leadingCoeff, eq, top])
  obtain ⟨x,hx,hp⟩ := Latitude.exists_nonzero_product (W := fun _ => 1)
    continuousOn_const ⟨0, by norm_num, one_ne_zero⟩ ne
  rw [mul_one] at hp
  apply (orth p lt).not_gt
  refine intervalIntegral.integral_pos (by norm_num) (by fun_prop) ?_
    ⟨x, Ioo_subset_Icc_self hx, ?_⟩
  · intro t ht
    rw [mul_assoc, ← sq]
    exact mul_nonneg (pow_nonneg (by nlinarith [ht.1,ht.2]) _) (sq_nonneg _)
  · rw [mul_assoc, ← sq]
    exact mul_pos (pow_pos (by nlinarith [hx.1,hx.2]) _) (sq_pos_of_ne_zero hp)

/-- An order-m Fourier coefficient with the lower weighted moments zero
is proportional to the m-th derivative of the normalized height harmonic. -/
theorem fourier_proportional (hn : m ≤ n) (eig : Eigen n P) (deg : P.natDegree ≤ n)
    (norm : P.eval 1 = 1) (dp : p.natDegree ≤ n-m)
    (orth : ∀ q : ℝ[X], q.natDegree < n-m →
      (∫ t in (-1:ℝ)..1, (1-t^2)^m * p.eval t * q.eval t) = 0) :
    ∃ c : ℝ, ∀ t : ℝ, p.eval t = c * (derivative^[m] P).eval t := by
  have lead : P.coeff n ≠ 0 := by
    intro zero
    have vanish := zero_of_orthogonal (m := 0) deg zero (derivative_orthogonal eig 0)
    simp [vanish] at norm
  let r := derivative^[m] P
  have dr : r.natDegree ≤ n-m :=
    (natDegree_iterate_derivative P m).trans (Nat.sub_le_sub_right deg m)
  have top : r.coeff (n-m) ≠ 0 := by
    rw [show r = derivative^[m] P from rfl, coeff_iterate_derivative, Nat.sub_add_cancel hn,
      nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne') lead
  let c := p.coeff (n-m) / r.coeff (n-m)
  have eq : p - C c * r = 0 := by
    refine zero_of_orthogonal (m := m)
      ((natDegree_sub_le _ _).trans (max_le dp ((natDegree_C_mul_le _ _).trans dr))) ?_ ?_
    · rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ top, sub_self]
    · intro q dq
      have d (t : ℝ) :
          (1-t^2)^m * (p - C c * r).eval t * q.eval t =
            (1-t^2)^m * p.eval t * q.eval t - c * ((1-t^2)^m * r.eval t * q.eval t) := by
        rw [eval_sub, eval_mul, eval_C]
        ring
      simp_rw [d]
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
        orth q dq, derivative_orthogonal eig m q dq, mul_zero, sub_zero]
  refine ⟨c, fun t => ?_⟩
  rw [sub_eq_zero.mp eq, eval_mul, eval_C]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail
