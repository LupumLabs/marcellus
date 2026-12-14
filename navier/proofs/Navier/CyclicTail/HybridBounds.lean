import Navier.CyclicTail.Hybrid

/-! A one-layer certificate for candidates and a uniform estimate for
the true compression. The retained matrix error is charged separately. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

/-- A supported vector feeds the exterior through its last occupied shell. -/
theorem outgoing_shell (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hc : 3 * (3 / 2 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * C ^ 2)
    {w : Lattice} (hw : exterior (n + 1) w = 0) :
    ‖exterior (n + 1) (operator w)‖ ≤ C * ‖exterior n w‖ := by
  cases n with
  | zero => norm_num at hc
  | succ n =>
    rw [Nat.cast_succ] at hc
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < ((n : ℝ) + 1) ^ 2 by positivity)
    rw [mul_pow, ← mul_assoc _ (C ^ 2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    rw [mul_assoc (3 : ℝ)]
    refine cube_bound _ _ (sq_nonneg _) fun i => ?_
    have hz : slab i (n + 2) w = 0 := by
      have hs := slab_le_exterior i (n + 2) w
      rw [hw, norm_zero] at hs
      exact norm_le_zero_iff.mp hs
    have h := slab_cross_sq i n w
    rw [hz, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (slab_le_exterior i (n + 1) w) 2) (sq_nonneg _))

/-- The surrogate B only needs to approximate the retained action on w.
The omitted rows need the last shell and a bound on the perturbation. -/
theorem hybrid_local (r d : ℕ) (E B : Lattice →L[ℝ] Lattice) {η D C δ : ℝ}
    (hE : ‖E‖ ≤ η) (hη : η < 16 / 25) (hD : 0 ≤ D)
    (hb : 3 * (25 / 16 : ℝ) ^ 2 ≤ attenuation .Adjoint r (d + 1) * D ^ 2)
    (hC : 0 ≤ C) (hc : 3 * (3 / 2 : ℝ) ^ 2 ≤ (r + d : ℝ) ^ 2 * C ^ 2)
    (f x w : Lattice) (hx : (operator + E) x = f)
    (hf : exterior (r + d + 1) f = 0) (hw : exterior (r + d + 1) w = 0)
    (hδ : ‖inside (r + d + 1) ((operator + E) w - B w)‖ ≤ δ) :
    ‖inside r (w - x)‖ ≤ (‖inside (r + d + 1) (B w - f)‖ + δ) / (16 / 25 - η) +
      (D + η * (25 / 16) / (16 / 25 - η)) * (C * ‖exterior (r + d) w‖ + η * ‖w‖) := by
  have hη₀ := (norm_nonneg E).trans hE
  have hγ := sub_pos.mpr hη
  refine (hybrid_error r d E hE hη hD hb f x w hx).trans (add_le_add
    (div_le_div_of_nonneg_right ?_ hγ.le) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · rw [← sub_add_sub_cancel ((operator + E) w) (B w) f, map_add, add_comm (‖_‖) δ]
    exact (norm_add_le _ _).trans (add_le_add hδ le_rfl)
  · rw [map_sub, hf, sub_zero, add_apply, map_add]
    refine (norm_add_le _ _).trans (add_le_add (outgoing_shell _ hC ?_ hw)
      ((norm_exterior_le _ _).trans ((E.le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hE (norm_nonneg _)))))
    rwa [Nat.cast_add]

private theorem reference_outgoing (r d : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (ha : 3 * ((3 / 2 : ℝ) ^ 2 * (25 / 16) ^ 2) ≤
      attenuation .Primal r d * (r + d : ℝ) ^ 2 * A ^ 2)
    {f z : Lattice} (hf : exterior r f = 0) (hz : Galerkin (r + d + 1) f z) :
    ‖operator z - f‖ ≤ A * ‖f‖ := by
  have pos := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) ha) (sq_nonneg _)
  have hn := finite_norm_of_floor operator (by norm_num) square_floor hz.supported hz.residual
  rw [inv_div] at hn
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ pos
  refine (hz.outgoing r d f z hf).trans ?_
  calc
    _ ≤ 3 * ((3 / 2 : ℝ) ^ 2 * (25 / 16 * ‖f‖) ^ 2) := by gcongr
    _ ≤ _ := by
      rw [mul_pow (25 / 16 : ℝ), mul_pow A, ← mul_assoc _ (A ^ 2),
        ← mul_assoc _ ((25 / 16 : ℝ) ^ 2), ← mul_assoc (3 : ℝ)]
      exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)

private theorem finite_difference (E : Lattice →L[ℝ] Lattice) {N : ℕ} {f z w : Lattice}
    (hz : Galerkin N f z) (hw : exterior N w = 0)
    (hr : exterior N ((operator + E) w - f) = (operator + E) w - f) :
    ‖w - z‖ ≤ 25 / 16 * ‖inside N (E w)‖ := by
  have hs : exterior N (w - z) = 0 := by rw [map_sub, hw, hz.supported, sub_zero]
  have h := finite_norm_of_floor operator (by norm_num) square_floor hs (f := -inside N (E w))
  rw [inv_div, norm_neg] at h
  apply h
  have eq : operator (w - z) - -inside N (E w) =
      ((operator + E) w - f) - (operator z - f) - exterior N (E w) := by
    rw [map_sub, inside, sub_apply, id_apply, add_apply]
    abel
  rw [eq, map_sub, map_sub, hr, hz.residual, exterior_idem]

/-- Interior and exterior perturbation costs draw on a single norm budget. -/
private theorem split_cost (N : ℕ) (v : Lattice) (a : ℝ) :
    a * ‖inside N v‖ + ‖exterior N v‖ ≤ Real.sqrt (1 + a ^ 2) * ‖v‖ := by
  have p : ⟪v, exterior N v⟫_ℝ = ‖exterior N v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, exterior_inner, exterior_idem]
  have mass : ‖v‖ ^ 2 = ‖inside N v‖ ^ 2 + ‖exterior N v‖ ^ 2 := by
    rw [inside, sub_apply, id_apply, norm_sub_sq_real, p]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mass]
  linarith only [sq_nonneg (‖inside N v‖ - a * ‖exterior N v‖)]

/-- Compare the true and reference finite solves. The perturbation can feed
omitted rows directly or change the retained solution before it exits. -/
theorem hybrid_outgoing (r d : ℕ) (E : Lattice →L[ℝ] Lattice) {C A : ℝ}
    (hC : 0 ≤ C) (hc : 3 * (3 / 2 : ℝ) ^ 2 ≤ (r + d : ℝ) ^ 2 * C ^ 2)
    (hA : 0 ≤ A) (ha : 3 * ((3 / 2 : ℝ) ^ 2 * (25 / 16) ^ 2) ≤
      attenuation .Primal r d * (r + d : ℝ) ^ 2 * A ^ 2)
    {f w : Lattice} (hf : exterior r f = 0) (hw : exterior (r + d + 1) w = 0)
    (hr : exterior (r + d + 1) ((operator + E) w - f) = (operator + E) w - f) :
    ‖exterior (r + d + 1) ((operator + E) w - f)‖ ≤ A * ‖f‖ +
      (C * (25 / 16) * ‖inside (r + d + 1) (E w)‖ + ‖exterior (r + d + 1) (E w)‖) := by
  let N := r + d + 1
  obtain ⟨z, hz⟩ := galerkin_exists N f
  have hs : exterior N (w - z) = 0 := by rw [map_sub, hw, hz.supported, sub_zero]
  have cross : ‖exterior N (operator (w - z))‖ ≤ C * (25 / 16) * ‖inside N (E w)‖ := by
    rw [mul_assoc]
    refine (outgoing_shell (r + d) hC ?_ hs).trans (mul_le_mul_of_nonneg_left
      ((norm_exterior_le _ _).trans (finite_difference E hz hw hr)) hC)
    rwa [Nat.cast_add]
  have eq : (operator + E) w - f = operator z - f + (operator (w - z) + E w) := by
    rw [add_apply, map_sub]
    abel
  rw [eq, map_add, map_add, hz.residual]
  exact (norm_add_le _ _).trans (add_le_add (reference_outgoing r d hA ha hf hz)
    ((norm_add_le _ _).trans (add_le_add cross le_rfl)))

/-- Product form retains both mixed terms and the quadratic term. At η = 0
the coefficient is D A, with the respective adjoint and primal products. -/
theorem hybrid_apriori (r d : ℕ) (E : Lattice →L[ℝ] Lattice) {η D C A : ℝ}
    (hE : ‖E‖ ≤ η) (hη : η < 16 / 25) (hD : 0 ≤ D)
    (hb : 3 * (25 / 16 : ℝ) ^ 2 ≤ attenuation .Adjoint r (d + 1) * D ^ 2)
    (hC : 0 ≤ C) (hc : 3 * (3 / 2 : ℝ) ^ 2 ≤ (r + d : ℝ) ^ 2 * C ^ 2)
    (hA : 0 ≤ A) (ha : 3 * ((3 / 2 : ℝ) ^ 2 * (25 / 16) ^ 2) ≤
      attenuation .Primal r d * (r + d : ℝ) ^ 2 * A ^ 2)
    (f x w : Lattice) (hx : (operator + E) x = f)
    (hf : exterior r f = 0) (hw : exterior (r + d + 1) w = 0)
    (hr : exterior (r + d + 1) ((operator + E) w - f) = (operator + E) w - f) :
    ‖inside r (w - x)‖ ≤ (D + η * (25 / 16) / (16 / 25 - η)) *
      (A + Real.sqrt (1 + (C * (25 / 16)) ^ 2) * η / (16 / 25 - η)) * ‖f‖ := by
  have hη₀ := (norm_nonneg E).trans hE
  have hγ := sub_pos.mpr hη
  have inner : inside (r + d + 1) ((operator + E) w - f) = 0 := by
    rw [inside, sub_apply, id_apply, hr, sub_self]
  have hn := finite_norm_of_floor _ hγ (hybrid_floor E hE) hw hr
  have he := (E.le_opNorm w).trans (mul_le_mul hE hn (norm_nonneg _) hη₀)
  refine (hybrid_error r d E hE hη hD hb f x w hx).trans ?_
  rw [inner, norm_zero, zero_div, zero_add, mul_assoc _ (A + _)]
  refine mul_le_mul_of_nonneg_left ((hybrid_outgoing r d E hC hc hA ha hf hw hr).trans ?_)
    (by positivity)
  rw [add_mul]
  refine add_le_add le_rfl ((split_cost _ _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans_eq (by ring)

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.hybrid_local' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.hybrid_local

/-- info: 'Navier.CyclicTail.Lattice.hybrid_apriori' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.hybrid_apriori
