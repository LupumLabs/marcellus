import Max.Hypotheses.Electrostatics.PolarDensity
import Max.Hypotheses.Electrostatics.PolarQuadratureRoots

/-! # Gauss-Legendre quadrature for normalized interval measure

Division by the monic Legendre polynomial leaves an orthogonal multiple
and a remainder determined by its values at the roots. Integrating the
Lagrange interpolant gives exactness, then applying exactness to each
squared basis polynomial gives strictly positive weights.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial

private def weight (s : Finset ℝ) (a : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, (Lagrange.basis s id a).eval x) / 2

private theorem integral_interpolate (s : Finset ℝ) (f : ℝ → ℝ) :
    (∫ x in (-1 : ℝ)..1, (Lagrange.interpolate s id f).eval x) / 2 =
      ∑ a ∈ s, weight s a * f a := by
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  rw [intervalIntegral.integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_const_mul, weight, div_mul_eq_mul_div, mul_comm (f a)]
  · exact fun a _ => (continuous_const.mul (Lagrange.basis s id a).continuous).intervalIntegrable _ _

private theorem exact_of_orthogonal {p : ℝ[X]} (hp : p.Monic)
    (hc : p.roots.toFinset.card = p.natDegree)
    (ho : ∀ q : ℝ[X], q.natDegree < p.natDegree → (∫ x in (-1 : ℝ)..1, (q*p).eval x) = 0)
    (g : ℝ[X]) (hg : g.natDegree < 2 * p.natDegree) :
    (∫ x in (-1 : ℝ)..1, g.eval x) / 2 =
      ∑ a ∈ p.roots.toFinset, weight p.roots.toFinset a * g.eval a := by
  have hdiv : (g /ₘ p).natDegree < p.natDegree := by
    rw [natDegree_divByMonic g hp]
    omega
  have hmod : (g %ₘ p).degree < (p.roots.toFinset.card : WithBot ℕ) := by
    rw [hc]
    exact (degree_modByMonic_lt g hp).trans_le degree_le_natDegree
  have he : g %ₘ p + (g /ₘ p) * p = g := by
    rw [mul_comm, modByMonic_add_div]
  have hr : g %ₘ p = Lagrange.interpolate p.roots.toFinset id (fun a => g.eval a) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) hmod fun a ha => ?_
    have hz := (mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp ha)
    simpa only [eval_add, eval_mul, hz.eq_zero, mul_zero, add_zero, id_eq] using
      congrArg (eval a) he
  rw [← integral_interpolate, ← hr]
  conv_lhs => rw [← he]
  simp only [eval_add]
  rw [intervalIntegral.integral_add ((g %ₘ p).continuous.intervalIntegrable _ _)
    (((g /ₘ p)*p).continuous.intervalIntegrable _ _), ho _ hdiv, add_zero]

private theorem positive_of_exact {s : Finset ℝ} {w : ℝ → ℝ}
    (he : ∀ g : ℝ[X], g.natDegree < 2 * s.card →
      (∫ x in (-1 : ℝ)..1, g.eval x) / 2 = ∑ a ∈ s, w a * g.eval a)
    (a : ℝ) (ha : a ∈ s) : 0 < w a := by
  have hne := Lagrange.basis_ne_zero (Set.injOn_id _) ha
  have hd : (Lagrange.basis s id a * Lagrange.basis s id a).natDegree < 2 * s.card := by
    rw [natDegree_mul hne hne, Lagrange.natDegree_basis (Set.injOn_id _) ha]
    have := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hpos := div_pos (square_pos hne) (by norm_num : (0 : ℝ) < 2)
  rw [he _ hd, Finset.sum_eq_single_of_mem a ha] at hpos
  · have hself : (Lagrange.basis s id a).eval a = 1 :=
      Lagrange.eval_basis_self (Set.injOn_id _) ha
    simpa only [eval_mul, hself, mul_one] using hpos
  · intro b hb hba
    have hz : (Lagrange.basis s id a).eval b = 0 :=
      Lagrange.eval_basis_of_ne (v := id) hba.symm hb
    rw [eval_mul, hz, mul_zero, mul_zero]

/-- An exact positive rule supported on all roots of a monic Legendre polynomial. -/
theorem exists_legendre_quadrature (N : ℕ) :
    ∃ (p : ℝ[X]) (w : ℝ → ℝ), p.natDegree = N ∧ p.Monic ∧
      Latitude.Circle.Legendre.Eigen N p ∧ p.roots.toFinset.card = N ∧
      (∀ a ∈ p.roots.toFinset, a ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ a ∈ p.roots.toFinset, 0 < w a) ∧
      ∀ g : ℝ[X], g.natDegree < 2*N →
        (∫ a in (-1 : ℝ)..1, g.eval a) / 2 = ∑ a ∈ p.roots.toFinset, w a * g.eval a := by
  obtain ⟨p, hp, hm, hE, ho⟩ := exists_monic N
  subst N
  obtain ⟨hc, hi⟩ := orthogonal_roots hm.ne_zero ho
  have he := exact_of_orthogonal hm hc ho
  refine ⟨p, weight p.roots.toFinset, rfl, hm, hE, hc, hi, positive_of_exact ?_, he⟩
  rw [hc]
  exact he

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
