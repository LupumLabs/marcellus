import Max.Hypotheses.Electrostatics.PolarResidual

/-! # Sharpness controls for individual Legendre residuals

At cutoff zero the retained density is one. The tilt `1 + X` leaves just
one unmatched row. Powers of `1 - X` concentrate the square test near
the opposite pole. A second tilt aligns two rows at that pole.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap.ResidualControls

set_option autoImplicit false
noncomputable section

open Polynomial JetControl Latitude.Circle.Legendre
open scoped RealInnerProductSpace

/-- Each example has a finite spherical realization for any prescribed
finite set of moment and test degrees, about any prescribed axis. -/
theorem finite_rule (a : UnitNode Ambient) (D : ℕ) {q : ℝ[X]}
    (pos : ∀ t ∈ Set.Ioo (-1:ℝ) 1, 0 < q.eval t) (mass : mean q = 1) :
    ∃ (N : ℕ) (x : Fin N → UnitNode Ambient) (w : Fin N → ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ∀ p : ℝ[X], p.natDegree ≤ D → projection a x w p = mean (q*p) := by
  obtain ⟨P, W, -, -, -, -, interior, positive, quad⟩ :=
    exists_legendre_quadrature (D + q.natDegree + 1)
  let s := P.roots.toFinset
  let e := (Fintype.equivFin s).symm
  have dim : Module.finrank ℝ Ambient = 3 := by simp [Ambient]
  choose z hz h using fun t : s =>
    Latitude.Circle.exists_height dim a (Set.Ioo_subset_Icc_self (interior t t.property))
  let x := fun i => (⟨z (e i), hz (e i)⟩ : UnitNode Ambient)
  let w := fun i => W (e i) * q.eval (e i : ℝ)
  have exactQ (p : ℝ[X]) (dp : p.natDegree ≤ D) : projection a x w p = mean (q*p) := by
    rw [projection_apply, mean_apply, quad _ (natDegree_mul_le.trans_lt (by omega)),
      ← Finset.sum_coe_sort s, ← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [x, w, h, eval_mul, mul_assoc]
  refine ⟨_, x, w, fun i => mul_pos (positive _ (e i).property)
    (pos _ (interior _ (e i).property)), ?_, exactQ⟩
  simpa [projection_apply, mass] using exactQ 1 (by simp)

private theorem higher {q p : ℝ[X]} {d : ℕ} (hp : Eigen d p) (dq : q.natDegree < d) :
    mean (q*p) = 0 := by
  rw [mean_apply, (eigen_spec hp).2 q dq, zero_div]

private theorem x_eigen : Eigen 1 X := by
  norm_num [Eigen, flux, derivative_pow]
  rw [map_ofNat]

private theorem power (n : ℕ) : mean ((1-X)^n) = 2^n / ((n:ℝ)+1) := by
  rw [mean_apply]
  simp only [eval_pow, eval_sub, eval_one, eval_X]
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^n), integral_pow]
  norm_num [pow_succ]
  ring

private theorem linear_power (n : ℕ) :
    mean ((1+X)*(1-X)^n) = 2 * mean ((1-X)^n) - mean ((1-X)^(n+1)) := by
  rw [show (1+X : ℝ[X])*(1-X)^n = (1-X)^n + (1-X)^n - (1-X)^(n+1) by ring,
    map_sub, map_add, two_mul]

/-- All normalized rows of the tilted probability. The only nonzero
positive-degree row is the first, with weighted magnitude one. -/
theorem linear_rows :
    (∀ t ∈ Set.Ioo (-1:ℝ) 1, 0 < (1+X : ℝ[X]).eval t) ∧ mean (1+X) = 1 ∧
    ∀ d : ℕ, 0 < d → ∀ p : ℝ[X], Eigen d p → p.eval 1 = 1 →
      mean ((1+X)*p) = if d = 1 then 1/3 else 0 := by
  have mass := linear_power 0
  rw [power, power] at mass
  norm_num only [pow_zero, mul_one, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at mass
  refine ⟨fun t ht => by simp only [eval_add, eval_one, eval_X]; linarith [ht.1],
    mass, ?_⟩
  intro d hd p hp norm
  split
  · subst d
    obtain ⟨c, rfl⟩ := proportional hp x_eigen (by simp)
    simp at norm
    rw [norm, one_smul, show (1+X : ℝ[X])*X = (1+X) - (1+X)*(1-X)^1 by ring,
      map_sub, mass, linear_power, power, power]
    norm_num
  · exact higher hp ((natDegree_add_le _ _).trans_lt (by simp; omega))

/-- Both errors relative to the uniform square norm, with support bound one. -/
theorem linear_tests (k : ℕ) :
    let f : ℝ[X] := (1-X)^k
    let n := (2*k:ℝ)
    |mean ((1+X)*f^2) - mean (f^2)| = n/(n+2) * mean (f^2) ∧
    |mean ((1+X)*((1-X)*f^2)) - mean ((1-X)*f^2)| =
      2*(n+1)^2/((n+2)*(n+3)) * mean (f^2) := by
  dsimp only
  rw [← pow_mul, ← pow_succ', linear_power, linear_power, power, power, power]
  push_cast
  have neg {a b : ℝ} (h : 0 ≤ b) (eq : a = -b) : |a| = b := by
    rw [eq, abs_neg, abs_of_nonneg h]
  constructor <;> apply neg (by positivity) <;> field_simp <;> ring

/-- The raw row error fails already at degree one in the square root.
Even the weighted budget one needs enlargement for the localized test. -/
theorem raw_failure :
    let f : ℝ[X] := 1-X
    (1/3) * mean (f^2) < |mean ((1+X)*f^2) - mean (f^2)| ∧
    mean ((f^2)^2) <
      |mean ((1+X)*((1-X)*(f^2)^2)) - mean ((1-X)*(f^2)^2)| := by
  have h := (linear_tests 1).1
  simp only [pow_one] at h
  dsimp only
  rw [h, (linear_tests 2).2, ← pow_mul, power, power]
  norm_num

/-- No multiplier smaller than two suffices for all localized tests,
even when only one row contributes and its weighted error is one. -/
theorem localization_sharp {c : ℝ} (hc : c < 2) :
    ∃ k : ℕ, let f : ℝ[X] := (1-X)^k
      c * mean (f^2) < |mean ((1+X)*((1-X)*f^2)) - mean ((1-X)*f^2)| := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / (2-c))
  rw [div_lt_iff₀ (by linarith : 0 < 2-c)] at hk
  refine ⟨k, ?_⟩
  dsimp only
  rw [(linear_tests k).2]
  refine mul_lt_mul_of_pos_right ?_ (by rw [← pow_mul, power]; positivity)
  rw [lt_div_iff₀ (by positivity)]
  have h : 8 < (2-c)*(2*(k:ℝ)+2) := by linarith
  nlinarith only [mul_lt_mul_of_pos_right h (by positivity : 0 < 2*(k:ℝ)+3),
    Nat.cast_nonneg (α := ℝ) k]

private theorem second_eigen : Eigen 2 (3*X^2-1) := by
  norm_num [Eigen, flux, derivative_mul, derivative_pow]
  simp only [map_ofNat]
  ring

private theorem aligned_power (n : ℕ) :
    mean ((X^2 + (1/2:ℝ) • (1-X)^2)*(1-X)^n) =
      mean ((1-X)^n) - 2 * mean ((1-X)^(n+1)) + 3/2 * mean ((1-X)^(n+2)) := by
  rw [add_mul, smul_mul_assoc, ← pow_add, Nat.add_comm 2 n,
    show (X:ℝ[X])^2*(1-X)^n =
      (1-X)^n - ((1-X)^(n+1) + (1-X)^(n+1)) + (1-X)^(n+2) by ring,
    map_add, map_add, map_sub, map_add, map_smul, smul_eq_mul]
  ring

/-- The density `1 - P₁ + P₂` aligns two residuals at the left endpoint.
Each weighted magnitude is one, but the relative square error is 7/6. -/
theorem max_failure :
    let q : ℝ[X] := X^2 + (1/2:ℝ) • (1-X)^2
    let f : ℝ[X] := (1-X)^3
    (∀ t ∈ Set.Ioo (-1:ℝ) 1, 0 < q.eval t) ∧ mean q = 1 ∧
    (∀ d : ℕ, 0 < d → ∀ p : ℝ[X], Eigen d p → p.eval 1 = 1 →
      mean (q*p) = if d = 1 then -1/3 else if d = 2 then 1/5 else 0) ∧
    0 < mean (f^2) ∧ |mean (q*f^2) - mean (f^2)| = 7/6 * mean (f^2) := by
  intro q f
  have mass : mean q = 1 := by
    have h := aligned_power 0
    rw [power, power, power] at h
    norm_num only [pow_zero, mul_one] at h
    exact h.trans (by norm_num)
  refine ⟨?_, mass, ?_, ?_, ?_⟩
  · intro t ht
    simp only [q, eval_add, eval_pow, eval_X, eval_smul, smul_eq_mul, eval_sub, eval_one]
    have : 0 < 1-t := sub_pos.mpr ht.2
    positivity
  · intro d hd p hp norm
    split
    · subst d
      obtain ⟨c, rfl⟩ := proportional hp x_eigen (by simp)
      simp at norm
      rw [norm, one_smul, show q*X = q - q*(1-X)^1 by ring, map_sub, mass,
        aligned_power, power, power, power]
      norm_num
    split
    · subst d
      obtain ⟨c, rfl⟩ := proportional hp second_eigen (by norm_num)
      norm_num at norm
      have hc : c = 1/2 := by linarith
      have eq : q*(3*X^2-1) =
          (2:ℝ) • q - (6:ℝ) • (q*(1-X)^1) + (3:ℝ) • (q*(1-X)^2) := by
        simp only [smul_eq_C_mul, map_ofNat]
        ring
      rw [hc, mul_smul_comm, map_smul, eq, map_add, map_sub, map_smul, map_smul,
        map_smul, mass, aligned_power, aligned_power]
      norm_num only [power, smul_eq_mul]
    · apply higher hp
      have dt : (1-X:ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ((natDegree_smul_le _ _).trans_lt ?_))
      · rw [natDegree_pow, natDegree_X]; omega
      · rw [natDegree_pow]; omega
  · unfold f
    rw [← pow_mul, power]
    positivity
  · unfold f
    rw [← pow_mul, aligned_power, power, power, power]
    norm_num

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap.ResidualControls
