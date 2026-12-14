import Max.Hypotheses.Electrostatics.KernelJetsTailCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Polynomial

/-! # Height polynomials of two longitude modes

A quarter turn rules out odd horizontal degree and removes all terms
below degree four from the fourth mode.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail

set_option autoImplicit false
noncomputable section

open JetControl Polynomial Latitude.Circle

theorem average_shift {f : ℝ → ℝ} (per : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    average (fun θ => f (θ + a)) = average f := by
  unfold average
  rw [intervalIntegral.integral_comp_add_right f, zero_add, add_comm _ a,
    per.intervalIntegral_add_eq a 0, zero_add]

private def trig (m b c : ℕ) (θ : ℝ) :=
  Real.cos (m*θ) * (Real.cos θ ^ b * Real.sin θ ^ c)

private def moment (m b c : ℕ) := average (trig m b c)

private theorem quarter {m : ℕ} (hm : m = 0 ∨ m = 4) (b c : ℕ) :
    moment m b c = (-1:ℝ)^b * moment m c b := by
  have per : Function.Periodic (trig m b c) (2 * Real.pi) := by
    intro θ
    unfold trig
    rw [Real.cos_periodic, Real.sin_periodic, mul_add,
      (Real.cos_periodic.nat_mul m) (m*θ)]
  have shift (θ : ℝ) : trig m b c (θ + Real.pi/2) = (-1:ℝ)^b * trig m c b θ := by
    have eq : Real.cos (m*(θ+Real.pi/2)) = Real.cos (m*θ) := by
      rcases hm with rfl | rfl
      · simp
      · norm_num
        rw [show 4*(θ+Real.pi/2) = 4*θ + 2*Real.pi by ring, Real.cos_periodic]
    rw [trig, eq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, trig, neg_eq_neg_one_mul,
      mul_pow]
    ring
  rw [moment, ← average_shift per (Real.pi/2)]
  simp only [shift, average, moment, intervalIntegral.integral_const_mul, mul_div_assoc]

private theorem low_four : moment 4 0 0 = 0 ∧ moment 4 2 0 = 0 := by
  have zero : moment 4 0 0 = 0 := by
    have h := density_mass 1
    unfold density average at h
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable
      (by fun_prop) _ _), add_div] at h
    have eq : (∫ _ in (0:ℝ)..2*Real.pi, (1:ℝ)) / (2*Real.pi) = 1 := by
      simp [Real.pi_ne_zero]
    rw [eq, add_eq_left] at h
    simpa [moment, trig, average] using h
  have two : moment 4 2 0 + moment 4 0 2 = moment 4 0 0 := by
    have eq : (fun θ => trig 4 2 0 θ + trig 4 0 2 θ) = trig 4 0 0 := by
      funext θ
      simp [trig, ← mul_add, Real.cos_sq_add_sin_sq]
    unfold moment average
    rw [← add_div, ← intervalIntegral.integral_add (Continuous.intervalIntegrable
      (by unfold trig; fun_prop) _ _) (Continuous.intervalIntegrable
      (by unfold trig; fun_prop) _ _), eq]
  refine ⟨zero, ?_⟩
  rw [quarter (Or.inr rfl) 0 2] at two
  norm_num at two
  linarith

private theorem surviving {m b c : ℕ} (hm : m = 0 ∨ m = 4) (h : moment m b c ≠ 0) :
    ∃ j : ℕ, b+c = m+2*j := by
  have ev : Even (b+c) := by
    rcases Nat.even_or_odd (b+c) with even | odd
    · exact even
    have eq := quarter hm b c
    rw [quarter hm c b, ← mul_assoc, ← pow_add, odd.neg_one_pow] at eq
    exact (h (by linarith)).elim
  obtain ⟨k, hk⟩ := ev
  rcases hm with rfl | rfl
  · exact ⟨k, by omega⟩
  by_cases lo : 4 ≤ b+c
  · exact ⟨k-2, by omega⟩
  have cases : b = 0 ∧ c = 0 ∨ b = 2 ∧ c = 0 ∨ b = 0 ∧ c = 2 ∨ b = 1 ∧ c = 1 := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (h low_four.1).elim
  · exact (h low_four.2).elim
  · exact (h (by rw [quarter (Or.inr rfl), low_four.2, mul_zero])).elim
  · have eq := quarter (m := 4) (Or.inr rfl) 1 1
    norm_num at eq
    exact (h (by linarith)).elim

private def Profile (m n : ℕ) (f : Ambient → ℝ) :=
  Continuous f ∧ ∃ p : ℝ[X], p.natDegree ≤ n-m ∧ ∀ t ∈ Set.Icc (-1:ℝ) 1,
    average (fun θ => Real.cos (m*θ) * f (circle t θ)) = (1-t^2)^(m/2) * p.eval t

variable {m n d : ℕ} {f g : Ambient → ℝ}

private theorem Profile.add (hf : Profile m n f) (hg : Profile m n g) :
    Profile m n (f+g) := by
  obtain ⟨cf, p, dp, hp⟩ := hf
  obtain ⟨cg, q, dq, hq⟩ := hg
  refine ⟨cf.add cg, p+q, (natDegree_add_le _ _).trans (max_le dp dq), fun t ht => ?_⟩
  simp only [Pi.add_apply, mul_add, eval_add, ← hp t ht, ← hq t ht, average]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), add_div]

private theorem Profile.scale (hf : Profile m n f) (r : ℝ) (le : n ≤ d) :
    Profile m d (r • f) := by
  obtain ⟨cf, p, dp, hp⟩ := hf
  refine ⟨(continuous_const (y := r)).mul cf, C r * p,
    (natDegree_C_mul_le _ _).trans (dp.trans (by omega)), fun t ht => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, eval_mul, eval_C]
  rw [← hp t ht]
  unfold average
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

private def times (f : Ambient → ℝ) (a b c : ℕ) (z : Ambient) :=
  f z * (z 0 ^ a * z 1 ^ b * z 2 ^ c)

private theorem constant_profile (hm : m = 0 ∨ m = 4) (r : ℝ) (a b c : ℕ) :
    Profile m (0+a+b+c) (times (fun _ => r) a b c) := by
  refine ⟨by unfold times; fun_prop, ?_⟩
  have eq (t : ℝ) : average (fun θ => Real.cos (m*θ) * times (fun _ => r) a b c (circle t θ)) =
      r * t^a * Real.sqrt (1-t^2)^(b+c) * moment m b c := by
    have h (θ : ℝ) : Real.cos (m*θ) * times (fun _ => r) a b c (circle t θ) =
        r * t^a * Real.sqrt (1-t^2)^(b+c) * trig m b c θ := by
      simp [times, circle, trig, mul_pow, pow_add]
      ring
    simp only [h, moment, average, intervalIntegral.integral_const_mul, mul_div_assoc]
  by_cases h : moment m b c = 0
  · exact ⟨0, by simp, fun t _ => by rw [eq, h]; simp⟩
  obtain ⟨j, hj⟩ := surviving hm h
  refine ⟨C (r * moment m b c) * (X^a * (1-X^2)^j), ?_, fun t ht => ?_⟩
  · have two : (1-X^2 : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (by simp)
    have deg := natDegree_pow_le.trans (Nat.mul_le_mul_left j two)
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  · rw [eq, show b+c = 2*(m/2+j) by omega, pow_mul,
      Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith [ht.1, ht.2]), pow_add]
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    ring

private theorem expand (l : Ambient →ₗ[ℝ] ℝ) (z : Ambient) :
    l z = z 0 * l (EuclideanSpace.single 0 1) + z 1 * l (EuclideanSpace.single 1 1) +
      z 2 * l (EuclideanSpace.single 2 1) := by
  have eq : z = z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1 +
      z 2 • EuclideanSpace.single 2 1 := by
    ext k
    fin_cases k <;> norm_num [PiLp.single_apply, Fin.ext_iff]
    rfl
  exact (congrArg l eq).trans (by simp)

/-- The cosine mode of order zero or four has the corresponding power of
the latitude radius as a factor, preserving the total degree bound. -/
theorem mode_polynomial (hm : m = 0 ∨ m = 4) (hf : f ∈ space Ambient n) :
    ∃ p : ℝ[X], p.natDegree ≤ n-m ∧ ∀ t ∈ Set.Icc (-1:ℝ) 1,
      average (fun θ => Real.cos (m*θ) * f (circle t θ)) = (1-t^2)^(m/2) * p.eval t := by
  suffices h : ∀ a b c : ℕ, Profile m (n+a+b+c) (times f a b c) by
    simpa [times] using (h 0 0 0).2
  refine Submodule.pow_induction_on_left' (affine Ambient)
    (C := fun k g _ => ∀ a b c : ℕ, Profile m (k+a+b+c) (times g a b c)) ?_ ?_ ?_ hf
  · exact constant_profile hm
  · intro g h _ _ _ hg hh a b c
    rw [show times (g+h) a b c = times g a b c + times h a b c by
      ext; simp [times, add_mul]]
    exact (hg a b c).add (hh a b c)
  · intro g hg k h _ ih a b c
    obtain ⟨r, l, eq⟩ := mem_affine.mp hg
    have step : times (g*h) a b c =
        r • times h a b c + l (EuclideanSpace.single 0 1) • times h (a+1) b c +
        l (EuclideanSpace.single 1 1) • times h a (b+1) c +
        l (EuclideanSpace.single 2 1) • times h a b (c+1) := by
      funext z
      simp only [times, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ, eq,
        expand l z]
      ring
    rw [step]
    exact (((((ih a b c).scale r (by omega)).add
      ((ih (a+1) b c).scale _ (by omega))).add
      ((ih a (b+1) c).scale _ (by omega))).add
      ((ih a b (c+1)).scale _ (by omega)))

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail
