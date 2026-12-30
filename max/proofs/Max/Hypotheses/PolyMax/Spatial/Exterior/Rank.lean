import Max.Hypotheses.PolyMax.Spatial.Exterior.Pairing

/-! # Dimension of the exterior sample space

Take each signed frequency up to half the exactness degree. With an
odd cutoff the even modes admit one more latitude coefficient. On the
even frequencies the multiplier is common and positive at the nodes.
Only the nodes opposite in sign to the total mass are needed there.
-/

namespace Max.Hypotheses.PolyMax.Spatial.Exterior

open Finset Polynomial Module

set_option autoImplicit false
noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] {p : ι → Space} {w : ι → ℝ} {r : ℝ}

private def evaluate (p : ι → Space) (d s : ℕ) : Coeff d s →ₗ[ℂ] (ι → ℂ) where
  toFun c i := amplitude c (p i)
  map_add' c a := by
    funext i
    simp [amplitude, signal, component, series, add_mul, mul_add, sum_add_distrib]
  map_smul' u c := by
    funext i
    simp only [amplitude, signal, component, series, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

private theorem count_aux (t : ℕ) (ht : t ≤ 1) (s : ℕ) :
    2 * (∑ i ∈ range s, width (2*s+t) (i+1)) + s = s^2 + t*(2*(s/2)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have add : (∑ i ∈ range s, width (2*(s+1)+t) (i+1)) =
        (∑ i ∈ range s, width (2*s+t) (i+1)) + s := by
      have e : (∑ _i ∈ range s, 1 : ℕ) = s := by simp
      conv_rhs => rhs; rw [← e]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      unfold width
      omega
    rw [sum_range_succ, add, show (s+1)^2 = s^2 + 2*s + 1 by ring]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;>
      simp only [zero_mul, one_mul] at ih ⊢ <;> unfold width at * <;> omega

private theorem dimension_coeff (d s : ℕ) :
    finrank ℂ (Coeff d s) = width d 0 + 2 * ∑ i ∈ range (d/2), width d (s*(i+1)) := by
  rw [finrank_pi_fintype]
  have eq (j : Index d) : finrank ℂ (Fin (width d (s*order j)) → ℂ) = width d (s*order j) := by
    rw [finrank_pi, Fintype.card_fin]
  simp only [eq]
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ]
  simp only [order, Fin.val_zero, Fin.val_succ, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i => width d (s*(i+1))) (d/2)]
  omega

private theorem dimension_full (d : ℕ) :
    finrank ℂ (Coeff d 1) = (d/2)^2 + d%2 * (2*(d/4)+1) := by
  simp only [dimension_coeff, one_mul]
  have e := count_aux (d%2) (by omega) (d/2)
  rw [show 2*(d/2)+d%2 = d by omega] at e
  have h : width d 0 = d/2+d%2 := by unfold width; omega
  rw [h, mul_add, mul_one]
  rw [Nat.div_div_eq_div_mul, show 2*2 = 4 by decide] at e
  omega

private theorem count_even (s t : ℕ) (ht : t ≤ 2*s+1) :
    t + 2 * (∑ i ∈ range s, (t-2*(i+1))) = (t^2+1)/2 := by
  induction s generalizing t with
  | zero =>
    interval_cases t <;> simp
  | succ s ih =>
    match t with
    | 0 => simp
    | 1 =>
      have e (i : ℕ) : 1-2*(i+1) = 0 := by omega
      simp [e]
    | t+2 =>
      have sub (i : ℕ) : t+2-2*(i+1+1) = t-2*(i+1) := by omega
      rw [sum_range_succ', show (t+2)^2 = t^2 + 4*t + 4 by ring]
      simp only [sub]
      have := ih t (by omega)
      omega

private theorem dimension_even (d : ℕ) :
    finrank ℂ (Coeff d 2) = (((d+1)/2)^2+1)/2 := by
  simp only [dimension_coeff, width, Nat.zero_mod, Nat.mul_mod_right, Nat.sub_zero]
  exact count_even _ _ (by omega)

private theorem distance_nonneg (hr : 1 < r) {x : Space} (unit : ‖x‖ = 1) :
    0 ≤ (distancePoly r).eval (latitude x) := by
  have l : latitude x ≤ 1 := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm pole x).trans (by simp [unit_pole, unit]))
  simp only [distancePoly, eval_sub, eval_C, eval_mul, eval_X]
  nlinarith [sq_nonneg (r-1)]

theorem pole_support (unit : ∀ i, ‖p i‖ = 1) (h : Rule p w (r • pole) d)
    (hr : 1 < r) (mass : ∑ i, w i ≠ 0) :
    (d/2)^2 + d%2 * (2*(d/4)+1) ≤ Fintype.card {i // w i ≠ 0} := by
  let u : {i // w i ≠ 0} → Space := fun i => p i
  have inj : Function.Injective (evaluate u d 1) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra ne
    have neg := pairing_negative unit h hr mass (by decide) c ne
    have zero : ∑ i, (w i : ℂ) * pairing r c (p i) = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases hi : w i = 0
      · simp [hi]
      have z : amplitude c (p i) = 0 := congrFun hc ⟨i, hi⟩
      rw [pairing, z, zero_mul, mul_zero]
    simp [zero] at neg
  have b := LinearMap.finrank_le_finrank_of_injective inj
  rwa [dimension_full, finrank_pi] at b

theorem pole_opposite (unit : ∀ i, ‖p i‖ = 1) (h : Rule p w (r • pole) d)
    (hr : 1 < r) (mass : ∑ i, w i ≠ 0) :
    (((d+1)/2)^2+1)/2 ≤ Fintype.card {i // (∑ j, w j) * w i < 0} := by
  let u : {i // (∑ j, w j) * w i < 0} → Space := fun i => p i
  have inj : Function.Injective (evaluate u d 2) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra ne
    have neg := pairing_negative unit h hr mass (by decide) c ne
    apply neg.not_ge
    rw [Complex.re_sum, mul_sum]
    apply sum_nonneg
    intro i _
    rw [pairing_even, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc]
    by_cases hi : (∑ j, w j) * w i < 0
    · have z : amplitude c (p i) = 0 := congrFun hc ⟨i, hi⟩
      simp [z]
    exact mul_nonneg (not_lt.mp hi)
      (mul_nonneg (Complex.normSq_nonneg _) (distance_nonneg hr (unit i)))
  have b := LinearMap.finrank_le_finrank_of_injective inj
  rwa [dimension_even, finrank_pi] at b

end
end Max.Hypotheses.PolyMax.Spatial.Exterior
