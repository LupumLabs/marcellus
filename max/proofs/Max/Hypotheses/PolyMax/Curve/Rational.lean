import Max.Hypotheses.PolyMax.Curve.Vector

/-! # Clearing a rational parametrization in the physical field

The usual real inverse cubes are retained. Removing the common scalar
factor requires a nonzero chart denominator. Sites are excluded explicitly
and no spurious equilibrium is admitted there.
-/

namespace Max.Hypotheses.PolyMax.Curve

open Electrostatics Filter Topology Polynomial Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {q : ι → ℝ} {d : ℕ}
  {a : Coordinates} {b : ℝ[X]} {t : ℝ}

/-- Use this chart only at parameters where the denominator is nonzero. -/
def rational (a : Coordinates) (b : ℝ[X]) (t : ℝ) : Space :=
  (b.eval t)⁻¹ • path a t

theorem rational_continuousAt (a : Coordinates) (ht : b.eval t ≠ 0) :
    ContinuousAt (rational a b) t :=
  ((analytic_eval b t).continuousAt.inv₀ ht).smul (continuous_path a).continuousAt

@[simp] theorem rational_one (a : Coordinates) : rational a 1 = path a := by
  ext t
  simp [rational]

def offset (a : Coordinates) (b : ℝ[X]) (p : ι → Space) (i : ι) : Coordinates :=
  fun j => a j - C (p i j) * b

def square (a : Coordinates) (b : ℝ[X]) (p : ι → Space) (i : ι) : ℝ[X] :=
  ∑ j, (offset a b p i j)^2

theorem offset_degree (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (p : ι → Space) (i : ι) (j : Fin 3) : (offset a b p i j).natDegree ≤ d :=
  natDegree_sub_le _ _ |>.trans (max_le (ha j) ((natDegree_C_mul_le _ _).trans hb))

theorem square_degree (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (p : ι → Space) (i : ι) : (square a b p i).natDegree ≤ 2 * d := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw [natDegree_pow]
  exact Nat.mul_le_mul_left 2 (offset_degree ha hb p i j)

theorem offset_eval (ht : b.eval t ≠ 0) (p : ι → Space) (i : ι) :
    path (offset a b p i) t = b.eval t • (rational a b t - p i) := by
  rw [rational, smul_sub, smul_inv_smul₀ ht]
  ext j
  simp [offset, mul_comm]

theorem square_eval (ht : b.eval t ≠ 0) (p : ι → Space) (i : ι) :
    (square a b p i).eval t = (|b.eval t| * dist (rational a b t) (p i))^2 := by
  rw [dist_eq_norm, ← Real.norm_eq_abs, ← norm_smul, ← offset_eval ht p i,
    EuclideanSpace.real_norm_sq_eq]
  simp [square, eval_finsetSum]

theorem positive_iff (ht : b.eval t ≠ 0) :
    t ∈ Positive (square a b p) ↔ ∀ i, rational a b t ≠ p i := by
  simp [Positive, square_eval ht, sq_pos_iff, ht, dist_eq_zero]

/-- Express inverse powers of distances using squared polynomial bases. -/
theorem inverse_power {r : ℝ} (hr : 0 ≤ r) {e : ℝ} {k : ℕ} (eq : 2 * e = -(k : ℝ)) :
    (r^2) ^ e = (r^k)⁻¹ := by
  rw [← Real.rpow_natCast_mul hr, show (↑(2 : ℕ) : ℝ) * e = -(k : ℝ) by simpa using eq,
    Real.rpow_neg hr, Real.rpow_natCast]

variable [Fintype ι]

private theorem cleared_field (ht : b.eval t ≠ 0) :
    vector (offset a b p) (square a b p) q (fun _ => -(3:ℝ)/2) t =
      (b.eval t / |b.eval t|^3) • field p q (rational a b t) := by
  rw [vector, field, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [offset_eval ht p i, square_eval ht p i,
    inverse_power (k := 3) (e := -3 / 2) (mul_nonneg (abs_nonneg _) dist_nonneg) (by norm_num),
    smul_smul, smul_smul]
  congr 1
  simp only [weight, div_eq_mul_inv, mul_pow, mul_inv_rev]
  ring

private theorem physical_iff (ht : b.eval t ≠ 0) :
    (b.eval t ≠ 0 ∧ Equilibrium p q (rational a b t)) ↔
      t ∈ Positive (square a b p) ∧
        vector (offset a b p) (square a b p) q (fun _ => -(3:ℝ)/2) t = 0 := by
  rw [positive_iff ht, cleared_field ht, smul_eq_zero, or_iff_right
    (div_ne_zero ht (pow_ne_zero _ (abs_ne_zero.mpr ht)))]
  exact and_iff_right ht

/-- Count isolated parameter values over all pole-free intervals at once.
A whole interval of equilibria contributes no isolated parameter. -/
theorem count_rational_parameters (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (s : Finset ℝ) (root : ∀ t ∈ s, Single
      (fun u => b.eval u ≠ 0 ∧ Equilibrium p q (rational a b u)) t) :
    s.card ≤ budget (2*d) (Fintype.card ι * (2*d)) (Fintype.card ι) := by
  refine count_vector (A := offset a b p) (fun i j =>
    (offset_degree ha hb p i j).trans (by omega)) (square_degree ha hb p) q
    (fun _ => -(3:ℝ)/2) ?_
  intro t h
  have zero := root t h
  have den := zero.1.1
  have pos := ((physical_iff den).mp zero.1).1
  refine ⟨pos, zero.congr ?_⟩
  filter_upwards [(analytic_eval b t).continuousAt.eventually_ne den,
    (positive_open _).mem_nhds pos] with u hu pu
  exact (physical_iff hu).trans (and_iff_right pu)

end
end Max.Hypotheses.PolyMax.Curve
