import Max.Hypotheses.Electrostatics.PolarGap

/-! # Spacing of Legendre roots

Between two zeros, take a point of largest absolute value. The mean value
theorem applied first to the polynomial and then to its flux controls the
gap even when the coefficient of the second derivative approaches zero.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Latitude.Circle.Legendre

variable {N k : ℕ} {p : ℝ[X]} {a b : ℝ}

private theorem peak_between (hp : p ≠ 0) (ha : p.eval a = 0) (hb : p.eval b = 0)
    (lt : a < b) :
    ∃ c ∈ Set.Ioo a b, 0 < |p.eval c| ∧ (derivative p).eval c = 0 ∧
      ∀ t ∈ Set.Icc a b, |p.eval t| ≤ |p.eval c| := by
  obtain ⟨c, hc, best⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr lt.le)
    (p.continuous.pow 2).continuousOn
  have bound (t : ℝ) (ht : t ∈ Set.Icc a b) : |p.eval t| ≤ |p.eval c| :=
    sq_le_sq.mp (best ht)
  have ne : p.eval c ≠ 0 := by
    intro h
    apply hp
    apply p.eq_zero_of_infinite_isRoot
    refine (Set.Icc_infinite lt).mono fun t ht => ?_
    exact abs_eq_zero.mp (le_antisymm (by simpa [h] using bound t ht) (abs_nonneg _))
  have ac := hc.1.lt_of_ne (by rintro rfl; exact ne ha)
  have cb := hc.2.lt_of_ne (by rintro rfl; exact ne hb)
  refine ⟨c, ⟨ac, cb⟩, abs_pos.mpr ne, ?_, bound⟩
  have hz := (best.isLocalMax (Icc_mem_nhds ac cb)).hasDerivAt_eq_zero
    ((p.hasDerivAt c).pow 2)
  norm_num [ne] at hz
  exact hz

private theorem peak_estimate (eig : Eigen N p) {c : ℝ} (ha : p.eval a = 0)
    (ac : a < c) (pos : 0 < |p.eval c|) (crit : (derivative p).eval c = 0)
    (bound : ∀ t ∈ Set.Icc a c, |p.eval t| ≤ |p.eval c|) :
    ∃ u ∈ Set.Ioo a c, 1-u^2 ≤ (N:ℝ)*(N+1)*(c-u)*(c-a) := by
  obtain ⟨u, hu, slope⟩ := exists_hasDerivAt_eq_slope _ _ ac p.continuous.continuousOn
    (fun x _ => p.hasDerivAt x)
  obtain ⟨v, hv, slope'⟩ := exists_hasDerivAt_eq_slope _ _ hu.2 (flux p).continuous.continuousOn
    (fun x _ => (flux p).hasDerivAt x)
  refine ⟨u, hu, le_of_mul_le_mul_right ?_ pos⟩
  rw [ha, sub_zero, eq_div_iff (sub_pos.mpr ac).ne'] at slope
  rw [eq_div_iff (sub_pos.mpr hu.2).ne', show derivative (flux p) = _ from eig] at slope'
  simp only [flux, eval_mul, eval_neg, eval_natCast, eval_add, eval_one, eval_sub, eval_pow,
    eval_X, crit, mul_zero, zero_sub] at slope'
  have eq : (1-u^2) * p.eval c = (N:ℝ)*(N+1)*(c-u)*(c-a) * p.eval v := by
    rw [← slope]
    linear_combination (c-a) * slope'
  have coeff : 0 ≤ (N:ℝ)*(N+1)*(c-u)*(c-a) := by
    have := sub_pos.mpr hu.2
    have := sub_pos.mpr ac
    positivity
  calc
    _ ≤ |(1-u^2) * p.eval c| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) pos.le
    _ = (N:ℝ)*(N+1)*(c-u)*(c-a) * |p.eval v| := by
      rw [eq, abs_mul, abs_of_nonneg coeff]
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound _ ⟨(hu.1.trans hv.1).le, hv.2.le⟩) coeff

/-- On the side away from the left endpoint, the square of a gap controls
the distance from its left root to the right endpoint. -/
private theorem one_gap (hp : p ≠ 0) (eig : Eigen N p) (hn : 1 ≤ (N:ℝ))
    (ha : p.eval a = 0) (hb : p.eval b = 0) (lt : a < b)
    (lo : -(1/2:ℝ) ≤ a) (hi : b ≤ 1) :
    1-a ≤ 4*(N:ℝ)^2*(b-a)^2 := by
  obtain ⟨c, hc, pos, crit, bound⟩ := peak_between hp ha hb lt
  obtain ⟨u, hu, est⟩ := peak_estimate eig ha hc.1 pos crit
    (fun t ht => bound t ⟨ht.1, ht.2.trans hc.2.le⟩)
  have cu := sub_pos.mpr hu.2
  have ca := sub_pos.mpr hc.1
  have side : 1-u ≤ 4*(N:ℝ)^2*(c-u)*(c-a) := by
    calc
      _ ≤ 2*(1-u^2) := by
        nlinarith [lo.trans hu.1.le, hu.2.trans_le (hc.2.le.trans hi)]
      _ ≤ 2*((N:ℝ)*(N+1)*(c-u)*(c-a)) := by gcongr
      _ = 2*((N:ℝ)*(N+1))*(c-u)*(c-a) := by ring
      _ ≤ _ := by
        gcongr ?_ * _ * _
        nlinarith
  have step : 1 ≤ 4*(N:ℝ)^2*(c-a) := by
    apply le_of_mul_le_mul_right _ cu
    linear_combination side + hc.2.le + hi
  calc
    _ ≤ 4*(N:ℝ)^2*(c-a)^2 := by
      have := sub_pos.mpr hu.1
      linear_combination side + (u-a) * step
    _ ≤ _ := by gcongr; exact hc.2.le

/-- If the first gap δ controls the full span d, the bound for the
remaining k gaps extends to all k+1 gaps by completing the square. -/
private theorem extend_gap {A d δ : ℝ} (pos : 0 < δ) (sub : δ ≤ d)
    (first : d ≤ A*δ^2) (rest : (k:ℝ)^2 ≤ 4*A*(d-δ)) :
    ((k:ℝ)+1)^2 ≤ 4*A*d := by
  have unit : 1 ≤ A*δ := by
    apply le_of_mul_le_mul_right _ pos
    linear_combination sub + first
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (zero_le_one.trans unit) pos
  have linear : (k:ℝ) ≤ 2*A*δ-1 := by
    apply (sq_le_sq₀ (by positivity) (by linarith)).mp
    linear_combination rest + 4*A * first + (zero_le_one (α := ℝ))
  linear_combination rest + 2 * linear + (zero_le_one (α := ℝ))

private theorem chain_spacing (hp : p ≠ 0) (eig : Eigen N p) (hn : 1 ≤ (N:ℝ))
    {x : ℕ → ℝ} (roots : ∀ i ≤ k, p.eval (x i) = 0)
    (inc : ∀ i j, i < j → j ≤ k → x i < x j)
    (lo : -(1/2:ℝ) ≤ x 0) (hi : x k ≤ 1) :
    (k:ℝ)^2 ≤ 16*(N:ℝ)^2*(x k-x 0) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have lt := inc 0 1 (by omega) (by omega)
    have le : x 1 ≤ x (k+1) := by
      rcases (show 1 ≤ k+1 by omega).eq_or_lt with h | h
      · exact le_of_eq (congrArg x h)
      · exact (inc _ _ h le_rfl).le
    have first := one_gap hp eig hn (roots 0 (by omega)) (roots 1 (by omega)) lt lo
      (le.trans hi)
    have rest := ih (x := fun i => x (i+1)) (fun i h => roots _ (by omega))
      (fun i j h hj => inc _ _ (by omega) (by omega)) (lo.trans lt.le) hi
    rw [Nat.cast_succ, show 16*(N:ℝ)^2 = 4*(4*(N:ℝ)^2) by ring]
    apply extend_gap (sub_pos.mpr lt) (sub_le_sub_right le _)
    · exact (sub_le_sub_right hi _).trans first
    · linear_combination rest

theorem reflect_eigen (eig : Eigen N p) : Eigen N (p.comp (-X)) := by
  have h : flux (p.comp (-X)) = -(flux p).comp (-X) := by
    simp [flux, derivative_comp, mul_comp, sub_comp, pow_comp]
  rw [Eigen, h, map_neg, derivative_comp, show derivative (flux p) = _ from eig]
  simp [mul_comp, add_comp]

/-- The span of k gaps between increasing Legendre roots is at least
`(k / (4*N))^2`, even if the roots are not consecutive. -/
theorem legendre_spacing {x : ℕ → ℝ}
    (nodes : ∀ i ≤ k, x i ∈ (legendre N).roots.toFinset)
    (inc : ∀ i j, i < j → j ≤ k → x i < x j) :
    (k:ℝ)^2 ≤ 16*(N:ℝ)^2*(x k-x 0) := by
  obtain ⟨_, monic, eig, card⟩ := legendre_spec N
  have count : k+1 ≤ N := by
    rw [← card, ← Finset.card_range (k+1)]
    refine Finset.card_le_card_of_injOn x ?_ ?_
    · intro i hi
      exact nodes i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    · intro i hi j hj he
      rcases lt_trichotomy i j with lt | eq | gt
      · exact ((inc i j lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).ne he).elim
      · exact eq
      · exact ((inc j i gt (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).ne he.symm).elim
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have roots (i : ℕ) (hi : i ≤ k) : (legendre N).eval (x i) = 0 :=
    ((mem_roots monic.ne_zero).mp (Multiset.mem_toFinset.mp (nodes i hi))).eq_zero
  obtain ⟨_, _, _, _, _, interior, _⟩ := (exists_legendre_quadrature N).choose_spec
  rcases le_or_gt (-(1/2:ℝ)) (x 0) with lo | lo
  · exact chain_spacing monic.ne_zero eig hn roots inc lo (interior _ (nodes k le_rfl)).2.le
  rcases le_or_gt (x k) (1/2:ℝ) with hi | hi
  · have ne : (legendre N).comp (-X) ≠ 0 := by
      intro eq
      apply monic.ne_zero
      simpa [comp_assoc] using congrArg (fun q : ℝ[X] => q.comp (-X)) eq
    have h := chain_spacing ne (reflect_eigen eig) hn (k := k) (x := fun i => -x (k-i))
    rw [show x k - x 0 = -x (k-k) - -x (k-0) by simp; ring]
    apply h
    · intro i _
      simpa [eval_comp] using roots (k-i) (by omega)
    · intro i j lt hj
      exact neg_lt_neg (inc _ _ (by omega) (by omega))
    · simpa using neg_le_neg hi
    · simpa using neg_le_neg (interior _ (nodes 0 (by omega))).1.le
  · have le : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
    calc
      _ ≤ (N:ℝ)^2 := by gcongr
      _ ≤ _ := by
        have d : 1 ≤ x k-x 0 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg (N:ℝ))]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
