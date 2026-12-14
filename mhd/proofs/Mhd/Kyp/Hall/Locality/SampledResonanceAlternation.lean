import Mhd.Kyp.Hall.Locality.SampledInverse
import Mathlib.Order.Interval.Finset.Fin

/-!
# An alternation test on the cosine grid

Any n+1 contacts in increasing order of angle, starting at +1
and alternating in sign, certify the evaluation norm at zero.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset Polynomial Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m n : ℕ}

private theorem weight_sign {x : Fin (n+1) → ℝ} (hx : StrictAnti x)
    (hu : ∀ i, x i < 1) (i : Fin (n+1)) :
    weight x univ i * (-1:ℝ)^i.val = |weight x univ i| := by
  have he : (-1:ℝ)^i.val =
      ∏ j ∈ univ.erase i, if j < i then (-1:ℝ) else 1 := by
    have hs : (univ.erase i).filter (· < i) = Iio i := by
      ext j
      simp [and_iff_right_of_imp (show j < i → j ≠ i from fun h => h.ne)]
    rw [← prod_filter,hs,prod_const,Fin.card_Iio]
  rw [he,weight,Lagrange.basis,eval_prod,← prod_mul_distrib,Finset.abs_prod]
  refine prod_congr rfl fun j hj => ?_
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C]
  have h := sub_pos.mpr (hu j)
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hji|hij
  · have hn := inv_lt_zero.mpr (sub_neg.mpr (hx hji))
    rw [if_pos hji,abs_of_neg (mul_neg_of_neg_of_pos hn h),mul_neg_one]
  have hp := inv_pos.mpr (sub_pos.mpr (hx hij))
  rw [if_neg hij.not_gt,abs_of_pos (mul_pos hp h),mul_one]

/-- The extremizer is scaled to unit sample bound. Its value at zero
is the minimum mass, the reciprocal of the optimal normalized error. -/
theorem minimumMass_of_alternation (hd : n < m/2) {f : ℝ → ℝ}
    (hf : Harmonics n f) (hb : ∀ i, |f (angle m i)| ≤ 1)
    (s : Fin (n+1) → Fin (m/2)) (hs : StrictMono s)
    (hc : ∀ i, f (angle m (s i)) = (-1:ℝ)^i.val) :
    minimumMass m n = f 0 := by
  obtain ⟨a,ha⟩ := hf.to_coeff
  have hz : value a 1 = f 0 := by simpa using ha 0
  have hv (i) : value a (node m i) = f (angle m i) := ha _
  let x := node m ∘ s
  have hx : StrictAnti x := (node_strict m).comp_strictMono hs
  have hw : Moments n x (rule x univ) := rule_moments hx.injective (by simp)
  have he : f 0 = mass (rule x univ) := by
    rw [← hz,← hw.reproduce a,mass]
    refine sum_congr rfl fun i _ => ?_
    rw [rule,if_pos (mem_univ i)]
    change weight x univ i * value a (node m (s i)) = _
    rw [hv,hc,weight_sign hx (fun j => node_lt_one (s j))]
  obtain ⟨⟨w,hw',he'⟩,_,hm,b,hb₀,hb'⟩ := minimumMass_spec hd
  apply le_antisymm
  · have h := hw.bound (a := b) (η := bestError m n) ⟨hb₀,fun i => hb' (s i)⟩
    rw [bestError,if_pos hd,← div_eq_mul_inv,le_div_iff₀ (zero_lt_one.trans_le hm),one_mul] at h
    exact h.trans_eq he.symm
  rw [← hz,← hw'.reproduce a,← he',mass]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul,hv]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb i)

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
