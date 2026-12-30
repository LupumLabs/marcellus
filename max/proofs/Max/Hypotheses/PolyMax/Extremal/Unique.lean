import Max.Hypotheses.PolyMax.Extremal.Distances

/-! # Uniqueness in the maximal-order case

A second equilibrium with proportional distances to the sites would make
the first exceptional. The weighted squared-distance identity then forces
the ratio to be one, since the potential is nonzero. The perpendicular
bisector of the two points cannot contain a site line through the first.
-/

namespace Max.Hypotheses.PolyMax.Extremal

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space}

private theorem dist_sq (x y a : Space) :
    dist y a ^ 2 = ‖y - x‖ ^ 2 + 2 * ⟪y - x, x - a⟫ + dist x a ^ 2 := by
  simpa [dist_eq_norm] using norm_add_sq_real (y - x) (x - a)

private theorem ratio_one (hx : Equilibrium p q x) (hy : Equilibrium p q y)
    (hne : x ≠ y) (hv : Kelvin.potential p q x ≠ 0)
    {r : ℝ} (hr : 0 < r) (ratio : ∀ i, dist y (p i) = r * dist x (p i)) : r = 1 := by
  let w := weight p q x
  have scale (i) : r ^ 3 * weight p q y i = w i := by
    unfold w weight
    rw [ratio, mul_pow]
    field_simp
  have mass : ∑ i, w i = 0 := by
    have h := congrArg (fun u : Space => r ^ 3 • u) hy.2
    simp only [field, smul_sum, smul_smul, scale, smul_zero] at h
    have diff : (∑ i, w i) • (y - x) = 0 := by
      rw [sum_smul]
      have e (i) : w i • (y - x) = w i • (y - p i) - w i • (x - p i) := by
        rw [← smul_sub, sub_sub_sub_cancel_right]
      simp_rw [e]
      rw [sum_sub_distrib, h, show ∑ i, w i • (x - p i) = 0 from hx.2, sub_zero]
    exact (smul_eq_zero.mp diff).resolve_right (sub_ne_zero.mpr hne.symm)
  have step (i) : r ^ 2 * (q i / dist x (p i)) =
      w i * ‖y - x‖ ^ 2 + 2 * ⟪y - x, w i • (x - p i)⟫ + q i / dist x (p i) := by
    have eq := dist_sq x y (p i)
    rw [ratio, mul_pow] at eq
    rw [real_inner_smul_right]
    unfold w weight
    have hd := dist_ne_zero.mpr (hx.1 i)
    field_simp
    linear_combination q i * eq
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => step i)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, mass, zero_mul, zero_add,
    ← mul_sum, ← inner_sum, show ∑ i, w i • (x - p i) = 0 from hx.2, inner_zero_right,
    mul_zero, zero_add] at eq
  have h : r ^ 2 * Kelvin.potential p q x = Kelvin.potential p q x := eq
  have sq : r ^ 2 = 1 := mul_right_cancel₀ hv (h.trans (one_mul _).symm)
  exact (pow_left_inj₀ hr.le zero_le_one (by decide : 2 ≠ 0)).mp (by simpa using sq)

private theorem same_dist (line : Collinear ℝ (insert x (Set.range p)))
    (eq : ∀ i, dist y (p i) = dist x (p i)) (hne : x ≠ y) (a b : Fin n) : p a = p b := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert x (Set.range p))).mp line
  obtain ⟨s, hs⟩ := hv _ (Set.mem_insert_of_mem _ (Set.mem_range_self a))
  obtain ⟨t, ht⟩ := hv _ (Set.mem_insert_of_mem _ (Set.mem_range_self b))
  have aux (i : Fin n) (r : ℝ) (h : p i = r • v +ᵥ x) :
      r * ⟪y - x, v⟫ = ‖y - x‖ ^ 2 / 2 := by
    have d := dist_sq x y (p i)
    rw [eq i, h, vadd_eq_add, sub_add_cancel_right, inner_neg_right, real_inner_smul_right] at d
    linarith
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hw : ⟪y - x, v⟫ ≠ 0 := by
    intro hz
    have h := aux a s hs
    rw [hz, mul_zero] at h
    nlinarith
  have st := mul_right_cancel₀ hw ((aux a s hs).trans (aux b t ht).symm)
  rw [hs, st, ht]

theorem unique (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (hx : Equilibrium p q x) (hy : Equilibrium p q y)
    (zx : ∀ k < n - 1, iteratedFDeriv ℝ k (field p q) x = 0)
    (zy : ∀ k < n - 1, iteratedFDeriv ℝ k (field p q) y = 0) : x = y := by
  by_contra hne
  obtain ⟨k, hk, hkn, _⟩ := exists_leading_coulomb_jet hp hq hx
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  obtain ⟨_, vx, line⟩ := rigidity_field hp hq hx.1 zx
  have vy := (rigidity_field hp hq hy.1 zy).2.1
  let R (i) := dist y (p i) / dist x (p i)
  have pos (i) : 0 < R i := div_pos (dist_pos.mpr (hy.1 _)) (dist_pos.mpr (hx.1 _))
  have power (i) : R i ^ n = |Kelvin.potential p q x| / |Kelvin.potential p q y| := by
    unfold R
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ (dist_ne_zero.mpr (hx.1 i))) (abs_ne_zero.mpr vy),
      mul_comm, ← distance_law hp hq hy.1 zy, distance_law hp hq hx.1 zx]
  have ratio (i) : dist y (p i) = R a * dist x (p i) :=
    (div_eq_iff (dist_ne_zero.mpr (hx.1 i))).mp
      ((pow_left_inj₀ (pos i).le (pos a).le (by omega : n ≠ 0)).mp
        ((power i).trans (power a).symm))
  have one := ratio_one hx hy hne vx (pos a) ratio
  simp only [one, one_mul] at ratio
  exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (hp (same_dist line ratio hne a b)))

end Max.Hypotheses.PolyMax.Extremal
