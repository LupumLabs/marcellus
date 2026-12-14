import Navier.Analysis.ShearFourierShiftEdge
import Navier.Analysis.ShearFourierReality

/-!
# Two neighboring shifts on the signed Fourier lattice

The shifts act on raw path coefficients. Translation preserves the
unweighted sum of time suprema, and a unit change of frequency costs
at most a factor two in the weighted sum.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

theorem proj_reflect (k : K) (x : Vec) : reflect (proj k x) = proj (-k) (reflect x) := by
  by_cases hk : k = 0
  · simp [hk]
  have hf : freq (-k) = -freq k := by
    ext i
    fin_cases i <;> simp [freq]
  have hd : d (-k) = d k := by simp [d]
  have hi : star ⟪freq k, x⟫_ℂ = ⟪freq k, reflect x⟫_ℂ := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, freq, reflect_apply]
  rw [proj_apply hk, proj_apply (neg_ne_zero.mpr hk), map_sub, reflect_smul, reflect_freq,
    hf, hd, inner_neg_left, neg_div, neg_smul, smul_neg, neg_neg, star_div₀, hi]
  simp

theorem edge_reflect (back : Bool) (k : K) (x : Vec) :
    reflect (edge back k x) = edge back (-k) (reflect x) := by
  cases back <;> simp only [edge_false, edge_true, proj_reflect, map_smul] <;>
    congr 2 <;> ext i <;> fin_cases i <;> simp [reflect_apply]

private theorem neighbors {f : K → ℝ} (hf : Summable f) (c : ℝ) :
    HasSum (fun k => c * (f (k - (0, 1)) + f (k + (0, 1)))) ((2 * c) * ∑' k, f k) := by
  have hm := (Equiv.subRight ((0, 1) : K) : K ≃ K).hasSum_iff.mpr hf.hasSum
  have hp := (Equiv.addRight ((0, 1) : K) : K ≃ K).hasSum_iff.mpr hf.hasSum
  rw [show 2 * c * (∑' k, f k) = c * ((∑' k, f k) + ∑' k, f k) by ring]
  exact (hm.add hp).mul_left c

variable {T : ℝ}

private def shiftMode (back : Bool) (x : Series T) (k : K) : Path T :=
  let e := (edge back k).mkContinuous 6 (edge_le back k)
  ⟨fun t => e (x (k - (0, 1)) t) + e (x (k + (0, 1)) t),
    (e.continuous.comp (x _).continuous).add (e.continuous.comp (x _).continuous)⟩

private theorem shiftMode_le (back : Bool) (x : Series T) (k : K) :
    ‖shiftMode back x k‖ ≤ 6 * (‖x (k - (0, 1))‖ + ‖x (k + (0, 1))‖) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((edge_le back k _).trans (mul_le_mul_of_nonneg_left
      ((x _).norm_coe_le_norm t) (by norm_num)))
    ((edge_le back k _).trans (mul_le_mul_of_nonneg_left
      ((x _).norm_coe_le_norm t) (by norm_num))))

private theorem shiftMode_summable (back : Bool) (x : Series T) :
    Summable fun k => ‖shiftMode back x k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (shiftMode_le back x)
    (neighbors (series_summable x) 6).summable

/-- The forward or adjoint shear contribution on unweighted coefficients. -/
def shift (back : Bool) : Series T →ₗ[ℝ] Series T where
  toFun x := seriesOf (shiftMode back x) (shiftMode_summable back x)
  map_add' x y := by
    apply lp.ext
    funext k
    apply ContinuousMap.ext
    intro t
    change edge back k (x (k - (0, 1)) t + y (k - (0, 1)) t) +
      edge back k (x (k + (0, 1)) t + y (k + (0, 1)) t) =
      (edge back k (x (k - (0, 1)) t) + edge back k (x (k + (0, 1)) t)) +
      (edge back k (y (k - (0, 1)) t) + edge back k (y (k + (0, 1)) t))
    rw [map_add, map_add, add_add_add_comm]
  map_smul' c x := by
    apply lp.ext
    funext k
    apply ContinuousMap.ext
    intro t
    change edge back k (c • x (k - (0, 1)) t) + edge back k (c • x (k + (0, 1)) t) =
      c • (edge back k (x (k - (0, 1)) t) + edge back k (x (k + (0, 1)) t))
    rw [map_smul, map_smul, smul_add]

theorem shift_apply (back : Bool) (x : Series T) (k : K) (t) :
    shift back x k t =
      edge back k (x (k - (0, 1)) t) + edge back k (x (k + (0, 1)) t) := rfl

theorem shift_le (back : Bool) (x : Series T) : ‖shift back x‖ ≤ 12 * ‖x‖ := by
  have h := neighbors (series_summable x) 6
  rw [← tsum_norm]
  refine ((series_summable (shift back x)).tsum_le_tsum (shiftMode_le back x)
    h.summable).trans_eq ?_
  rw [h.tsum_eq, tsum_norm]
  norm_num

theorem Hermitian.shift {x : Series T} (hx : Hermitian x) (back : Bool) :
    Hermitian (shift back x) := by
  intro k t
  rw [shift_apply, shift_apply, map_add, edge_reflect, edge_reflect, hx, hx,
    show -(k - (0, 1)) = -k + (0, 1) by abel, neg_add, ← sub_eq_add_neg, add_comm]

private theorem wt_near (k j : K) (h : ‖freq (k - j)‖ = 1) : wt k ≤ 2 * wt j := by
  have hs : freq k = freq (k - j) + freq j := by
    ext i
    fin_cases i <;> simp [freq]
  refine max_le (by linarith [one_le_wt j]) ?_
  rw [← freq_norm, hs]
  exact (norm_add_le _ _).trans (by linarith [freq_le j, one_le_wt j])

private theorem shiftMode_weighted_le (back : Bool) (x : Series T) (k : K) :
    wt k * ‖shift back x k‖ ≤ 12 * (wt (k - (0, 1)) * ‖x (k - (0, 1))‖ +
      wt (k + (0, 1)) * ‖x (k + (0, 1))‖) := by
  have hm := wt_near k (k - (0, 1)) (by simp [freq_norm, d])
  have hp := wt_near k (k + (0, 1)) (by simp [freq_norm, d])
  refine (mul_le_mul_of_nonneg_left (shiftMode_le back x k) (wt_pos k).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hm (norm_nonneg (x (k - (0, 1)))),
    mul_le_mul_of_nonneg_right hp (norm_nonneg (x (k + (0, 1))))]

theorem shift_weighted_summable (back : Bool) (x : Series T)
    (hx : Summable fun k => wt k * ‖x k‖) :
    Summable fun k => wt k * ‖shift back x k‖ :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (wt_pos k).le (norm_nonneg _))
    (shiftMode_weighted_le back x) (neighbors hx 12).summable

theorem shift_weighted_le (back : Bool) (x : Series T)
    (hx : Summable fun k => wt k * ‖x k‖) :
    (∑' k, wt k * ‖shift back x k‖) ≤ 24 * ∑' k, wt k * ‖x k‖ := by
  have h := neighbors hx 12
  refine ((shift_weighted_summable back x hx).tsum_le_tsum
    (shiftMode_weighted_le back x) h.summable).trans_eq ?_
  rw [h.tsum_eq]
  norm_num

@[simp] theorem shift_shift (back : Bool) (x : Series T) : shift back (shift back x) = 0 := by
  apply lp.ext
  funext k
  apply ContinuousMap.ext
  intro t
  change shift back (shift back x) k t = 0
  simp [shift_apply]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.proj_reflect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.proj_reflect

/-- info: 'Navier.Shear.Nonlinear.Fourier.Hermitian.shift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Hermitian.shift

/-- info: 'Navier.Shear.Nonlinear.Fourier.shift_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.shift_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.shift_weighted_summable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.shift_weighted_summable

/-- info: 'Navier.Shear.Nonlinear.Fourier.shift_weighted_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.shift_weighted_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.shift_shift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.shift_shift
