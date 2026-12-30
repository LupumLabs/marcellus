import Max.Hypotheses.PolyMax.Annulus.Distance.Margin

/-! # Complex incidence with the lifted quadric

Pairing the lift with its complex conjugate controls the ordinary
Hermitian distance even when the bilinear squared distance is tiny. -/

namespace Max.Hypotheses.PolyMax.Annulus.Distance

open Filter Topology Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {M : ℝ}

/-- Bilinear squared distance to a real site. -/
def square (x : Fin 3 → ℂ) (a : Space) : ℂ := ∑ k, (x k - coords a k) ^ 2

def mirror (x : Fin 3 → ℂ) (k : Fin 3) := conj (x k)

/-- Evaluation of the polar linear form of the graph lift. -/
def gap (x : Fin 3 → ℂ) : Ambient →ₗ[ℂ] ℂ where
  toFun u := u.2.2 + u.1 * (∑ k, x k ^ 2) - 2 * ∑ k, x k * u.2.1 k
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (x _) c, ← Finset.mul_sum]
    ring

variable (x : Fin 3 → ℂ) (a : Space)

theorem gap_lift (y : Fin 3 → ℂ) :
    gap x (lift y) = ∑ k, (x k - y k) ^ 2 := by
  simp only [gap, lift, LinearMap.coe_mk, AddHom.coe_mk, one_mul, Finset.mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

@[simp] theorem gap_self : gap x (lift x) = 0 := by simp [gap_lift]

theorem gap_site : gap x (lift (coords a)) = square x a := gap_lift ..

theorem gap_site_mirror :
    gap (mirror x) (lift (coords a)) = conj (square x a) := by
  simp [gap_lift, square, mirror, coords]

theorem gap_symm (y : Fin 3 → ℂ) : gap x (lift y) = gap y (lift x) := by
  rw [gap_lift, gap_lift]
  exact sum_congr rfl fun _ _ => by ring

@[simp] theorem gap_infinity (p : Fin n → Space) :
    gap x (column p none) = 1 := by simp [gap, column]

theorem norm_lift_mirror : ‖lift (mirror x)‖ = ‖lift x‖ := by
  have h : ‖mirror x‖ = ‖x‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => by
        simpa [mirror] using norm_le_pi_norm x k
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => by
      simpa [mirror] using norm_le_pi_norm (mirror x) k
  have e : (∑ k, mirror x k ^ 2) = conj (∑ k, x k ^ 2) := by simp [mirror]
  simp only [lift, Prod.norm_def, h, e, RCLike.norm_conj]

theorem dist_sq_le :
    ‖x - coords a‖ ^ 2 ≤ ‖square x a‖ + ‖gap x (lift (mirror x))‖ := by
  have eq : 2 * (∑ k, ‖x k - coords a k‖ ^ 2) =
      2 * (square x a).re - (gap x (lift (mirror x))).re := by
    rw [gap_lift, square, Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [pow_two, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, mirror, Complex.conj_re, Complex.conj_im, coords, Complex.ofReal_im]
    ring
  obtain ⟨k, _, largest⟩ := univ.exists_max_image (fun j => ‖x j - coords a j‖) univ_nonempty
  have h : ‖x - coords a‖ ^ 2 ≤ ∑ j, ‖x j - coords a j‖ ^ 2 := by
    have le : ‖x - coords a‖ ≤ ‖x k - coords a k‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => largest j (mem_univ j)
    exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans
      (single_le_sum (f := fun j => ‖x j - coords a j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k))
  have lo := Complex.abs_re_le_norm (gap x (lift (mirror x)))
  linarith [Complex.re_le_norm (square x a), (abs_le.mp lo).1, norm_nonneg (gap x (lift (mirror x)))]

theorem square_le : ‖square x a‖ ≤ 3 * ‖x - coords a‖ ^ 2 := by
  refine (norm_sum_le_of_le univ (n := fun _ => ‖x - coords a‖^2) ?_).trans_eq ?_
  · intro k _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x - coords a) k) 2
  simp

end
end Max.Hypotheses.PolyMax.Annulus.Distance
