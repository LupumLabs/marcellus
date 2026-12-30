import Max.Hypotheses.PolyMax.LocalSlice.Observation

/-! # Coefficient bounds for tilted Taylor terms

A multilinear diagonal evaluated at `x v + y w + d u` expands into at most
`3^n` terms. A bound on all monomial observations therefore bounds this
observation, including the difference from the untranslated term.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

private def first (r : Fin n → Fin 3) := #{j | r j = 0}
private def second (r : Fin n → Fin 3) := #{j ∈ univ.filter (fun j => r j ≠ 0) | r j = 1}
private def third (r : Fin n → Fin 3) := #{j ∈ univ.filter (fun j => r j ≠ 0) | r j ≠ 1}

private def scalar (z : ℝ × ℝ) (d : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then z.1 else if i = 1 then z.2 else d

private theorem prod_scalar (r : Fin n → Fin 3) (z : ℝ × ℝ) (d : ℝ) :
    ∏ j, scalar z d (r j) = z.1 ^ first r * (z.2 ^ second r * d ^ third r) := by
  unfold scalar
  rw [prod_ite, prod_ite, prod_const, prod_const, prod_const]
  rfl

private def factorTerm (p : Series) (v w u b : Space) (r : Fin n → Fin 3) : ℂ :=
  ↑⟪p n (fun j => ![v, w, u] (r j)), b⟫

private theorem sample_eq (p : Series) (n : ℕ) (v w u : Space) (d : ℝ) (b : Space) :
    sample p n v w u d b =
      ∑ r : Fin n → Fin 3, ((d : ℂ) ^ third r * factorTerm p v w u b r) •
        mon (first r) (second r) := by
  funext z
  have eq : planePoint v w u d z = ∑ j : Fin 3, scalar z d j • ![v, w, u] j := by
    rw [Fin.sum_univ_three]; rfl
  rw [sample, Leading.term, eq, (p n).map_sum (fun _ j => scalar z d j • ![v, w, u] j),
    sum_inner, Complex.ofReal_sum, Finset.sum_apply]
  apply sum_congr rfl
  intro r _
  rw [(p n).map_smul_univ (fun j => scalar z d (r j)) (fun j => ![v, w, u] (r j)),
    prod_scalar, real_inner_smul_left]
  simp only [Pi.smul_apply, smul_eq_mul, factorTerm, mon, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

variable {M R : ℝ} {L : Observation} {v w u : Space}

private theorem sum_bound (bound : ∀ i j, ‖L (mon i j)‖ ≤ M) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hu : ‖u‖ ≤ R) (p : Series) (b : Space) (c : (Fin n → Fin 3) → ℂ) {D : ℝ}
    (hc : ∀ r, ‖c r‖ ≤ D) :
    ‖∑ r : Fin n → Fin 3, (c r * factorTerm p v w u b r) * L (mon (first r) (second r))‖ ≤
      D * (‖p n‖ * (3 * R) ^ n) * ‖b‖ * M := by
  have hd : 0 ≤ D := (norm_nonneg _).trans (hc (fun _ => 0))
  have hr : 0 ≤ R := (norm_nonneg _).trans hv
  calc
    _ ≤ ∑ _r : Fin n → Fin 3, (D * (‖p n‖ * R ^ n * ‖b‖)) * M := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      rw [norm_mul, norm_mul]
      have hf : ‖factorTerm p v w u b r‖ ≤ ‖p n‖ * R ^ n * ‖b‖ := by
        rw [factorTerm, Complex.norm_real, Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        apply (p n).le_opNorm_mul_pow_of_le
        exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => by
          change ‖![v, w, u] (r i)‖ ≤ R
          generalize r i = j
          fin_cases j
          · exact hv
          · exact hw
          · exact hu
      exact mul_le_mul (mul_le_mul (hc r) hf (norm_nonneg _) hd) (bound _ _)
        (norm_nonneg _) (by positivity)
    _ = _ := by simp [sum_const, mul_pow]; ring

theorem sample_bound (bound : ∀ i j, ‖L (mon i j)‖ ≤ M) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hu : ‖u‖ ≤ R) (p : Series) (n : ℕ) (b : Space) {d : ℝ} (hd : 0 ≤ d) (small : d ≤ 1) :
    ‖L (sample p n v w u d b)‖ ≤ ‖p n‖ * (3 * R) ^ n * ‖b‖ * M := by
  simp only [sample_eq, map_sum, map_smul, smul_eq_mul]
  simpa only [one_mul] using sum_bound bound hv hw hu p b (n := n)
    (fun r => (d : ℂ) ^ third r) (D := 1) (fun r => by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hd]
      exact pow_le_one₀ hd small)

theorem sample_sub_bound (bound : ∀ i j, ‖L (mon i j)‖ ≤ M) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hu : ‖u‖ ≤ R) (p : Series) (n : ℕ) (b : Space) {d : ℝ} (hd : 0 ≤ d) (small : d ≤ 1) :
    ‖L (sample p n v w u d b) - L (sample p n v w u 0 b)‖ ≤
      d * (‖p n‖ * (3 * R) ^ n) * ‖b‖ * M := by
  simp only [sample_eq, map_sum, map_smul, smul_eq_mul, ← sum_sub_distrib, ← sub_mul,
    Complex.ofReal_zero]
  refine sum_bound bound hv hw hu p b (fun r => (d : ℂ) ^ third r - 0 ^ third r) (fun r => ?_)
  by_cases h : third r = 0
  · simpa [h] using hd
  rw [zero_pow h, sub_zero, norm_pow, Complex.norm_real, Real.norm_of_nonneg hd]
  exact pow_le_of_le_one hd small h

end
end Max.Hypotheses.PolyMax.LocalSlice
