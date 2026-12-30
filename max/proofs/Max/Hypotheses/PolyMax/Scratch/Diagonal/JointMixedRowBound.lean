import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSimple

/-! # The determinant row in the intrinsic space and time units -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRowBound

open Electrostatics Conditioned SignSpread EventModel Resolution.SplitScale
open JointMixedLinear JointMixedTide JointMixedTideStep JointMixedVolume
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem cofactor {L : ℝ} (A : Mat) (h : ∀ i j, |A i j| ≤ L) (i j : Axis) :
    |A.adjugate i j| ≤ 2*L^2 := by
  have hn := (abs_nonneg _).trans (h 0 0)
  have prod (a b c d : Axis) : |A a b * A c d| ≤ L^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (h ..) (h ..) (abs_nonneg _) hn
  have minor (a b c d e f g r : Axis) :
      |A a b * A c d - A e f * A g r| ≤ 2*L^2 := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (prod ..) (prod ..))
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp [neg_add_eq_sub] <;> apply minor

theorem estimate {L K : ℝ} {A B : Mat} (h : ∀ i j, |A i j| ≤ L)
    (k : ∀ i j, |B i j| ≤ K) : |volume A B| ≤ 18*L^2*K := by
  have single (i j) : |A.adjugate i j * B j i| ≤ 2*L^2*K := by
    rw [abs_mul]
    exact mul_le_mul (cofactor _ h _ _) (k ..) (abs_nonneg _) (by positivity)
  simp only [volume,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  calc
    _ ≤ ∑ _i : Axis, ∑ _j : Axis, 2*L^2*K :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => single i j))
    _ = _ := by simp [Axis]; ring

private theorem one (x a v : Space) (q : ℝ) (i j : Axis) (hd : 0 < dist x a) :
    |jet x a v q i j| ≤ 28 * (|q|/dist x a^3) * (‖v‖/dist x a) := by
  have h : |variation x a v i j| ≤ 8 * dist x a * ‖v‖ := by
    have a' := linear_bound x (x+v) a i j
    rwa [dist_comm x (x+v),dist_eq_norm (x+v) x,add_sub_cancel_left] at a'
  have k : |⟪x-a,v⟫| ≤ dist x a * ‖v‖ := by
    rw [dist_eq_norm]
    exact abs_real_inner_le_norm _ _
  rw [jet,abs_mul,abs_mul,abs_inv,abs_of_pos (pow_pos hd 5)]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
  rw [abs_mul,abs_div,abs_mul,abs_of_pos (pow_pos hd 2),abs_of_pos (by norm_num : (0:ℝ)<5)]
  calc
    _ ≤ |q| * (dist x a^5)⁻¹ *
        (8*dist x a*‖v‖ + 5*(dist x a*‖v‖)/dist x a^2 * (4*dist x a^2)) := by
      gcongr
      exact EventBounds.tide ..
    _ = _ := by field_simp; ring

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q b : Fin n → ℝ} {x : Space}

theorem spatial (off : ∀ k, x ≠ p k) (q : Fin n → ℝ) (v : Space) (i j : Axis) :
    |DJ p q x v i j| ≤ 28 * slope p q x * (‖v‖ / gap p x) := by
  rw [DJ,Matrix.of_apply,Conditioned.slope,Finset.mul_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  exact (one _ _ _ _ _ _ (dist_pos.mpr (off k))).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) (gap_pos off)
      (nearest p x k)) (by positivity))

theorem bound (off : ∀ k, x ≠ p k) (active : ∃ k, q k ≠ 0) (b : Fin n → ℝ) (u : ℝ) (v : Space) :
    |JointMixedVolume.linear p q b x u v| ≤
      16384 * JointMixedGain.radius p q b x u v * slope p q x ^ 3 := by
  let r := JointMixedGain.radius p q b x u v
  let s := slope p q x
  have sp : 0 < s := slope_pos active off
  have gp := gap_pos off
  have rp : 0 ≤ r := le_trans (by positivity : 0 ≤ ‖v‖/gap p x) (le_max_left ..)
  have first : ‖v‖ / gap p x ≤ r := le_max_left ..
  have second : |u| * slope p b x ≤ r * s := (div_le_iff₀ sp).mp (le_max_right ..)
  have total (i j : Axis) : |(DJ p q x v + u • J p b x) i j| ≤ 32*s*r := by
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have h := (spatial off q v i j).trans (mul_le_mul_of_nonneg_left first
      (show 0 ≤ 28*s by positivity))
    linarith only [h,mul_le_mul_of_nonneg_left (size off b i j) (abs_nonneg u),second]
  apply (estimate (size off q) total).trans
  change 18*(4*s)^2*(32*s*r) ≤ 16384*r*s^3
  linarith only [show 0 ≤ r*s^3 by positivity]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRowBound
