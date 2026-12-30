import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveTail
import Mathlib.Analysis.Complex.TaylorSeries

/-! # Closing a disk from a bound on the odd coefficients

The first s odd terms cost at most s² times their common scale.
Decay by quarters thereafter suffices to bound the whole closed disk
by (s+1)² times that scale. The estimate includes the outer circle.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSeries

open Finset Metric

set_option autoImplicit false
noncomputable section

variable {s : ℕ} {B R : ℝ} {u : ℕ → ℂ} {f : ℂ → ℂ} {z : ℂ}

private theorem total (bp : 0 ≤ B) (series : Summable u)
    (le : ∀ j, ‖u j‖ ≤ ((j:ℝ)+1)*(1/4)^(j+1-s)*B) :
    ‖∑' j, u j‖ ≤ ((s:ℝ)+1)^2 * B := by
  have first : ‖∑ j ∈ range s, u j‖ ≤ (s:ℝ)^2 * B := by
    refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => (s:ℝ)*B) ?_).trans_eq ?_)
    · intro j hj
      have h := mem_range.mp hj
      refine (le j).trans ?_
      rw [Nat.sub_eq_zero_of_le h,pow_zero,mul_one]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) bp
    simp [sq,mul_assoc]
  let C := ((s:ℝ)+1)*(1/4)*B
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left C
  have step (j : ℕ) : ‖u (j+s)‖ ≤ C*(1/2)^j := by
    have st := HeightAdaptiveTail.step (by norm_num : (0:ℝ) ≤ 1/4) le_rfl (le_refl s) j
    rw [show s+1-s = 1 by omega,pow_one] at st
    apply (le _).trans
    exact (mul_le_mul_of_nonneg_right st bp).trans_eq (by unfold C; ring)
  have tail := (series.comp_injective (i := fun j => j+s) (by
    intro i j h
    exact Nat.add_right_cancel h)).hasSum.norm_le_of_bounded geom step
  rw [← series.sum_add_tsum_nat_add s]
  refine (norm_add_le ..).trans ((add_le_add first tail).trans ?_)
  unfold C
  nlinarith only [bp,mul_nonneg (Nat.cast_nonneg s) bp]

theorem odd (bp : 0 ≤ B) (series : HasSum u z) (even : ∀ j, u (2*j) = 0)
    (le : ∀ j, ‖u (2*j+1)‖ ≤ ((j:ℝ)+1)*(1/4)^(j+1-s)*B) :
    ‖z‖ ≤ ((s:ℝ)+1)^2 * B := by
  have right := series.summable.comp_injective (i := fun j => 2*j+1) (by
    intro i j eq
    change 2*i+1 = 2*j+1 at eq
    omega)
  have left : HasSum (fun j => u (2*j)) 0 := by simp [even]
  rw [series.unique (HasSum.even_add_odd left right.hasSum),zero_add]
  exact total bp right le

def size (f : ℂ → ℂ) (R : ℝ) (j : ℕ) :=
  R^j / (j.factorial:ℝ) * ‖iteratedDeriv j f 0‖

theorem disk (rp : 0 < R) (bp : 0 ≤ B) (hol : DifferentiableOn ℂ f (closedBall 0 R))
    (even : ∀ j, size f R (2*j) = 0)
    (le : ∀ j, size f R (2*j+1) ≤ ((j:ℝ)+1)*(1/4)^(j+1-s)*B)
    (inside : z ∈ closedBall (0:ℂ) R) : ‖f z‖ ≤ ((s:ℝ)+1)^2 * B := by
  have inner (y) (hy : y ∈ ball (0:ℂ) R) : ‖f y‖ ≤ ((s:ℝ)+1)^2 * B := by
    have hs := Complex.hasSum_taylorSeries_on_ball (hol.mono ball_subset_closedBall) hy
    have term (j : ℕ) :
        ‖(j.factorial:ℂ)⁻¹ • (y-0)^j • iteratedDeriv j f 0‖ ≤ size f R j := by
      rw [norm_smul,norm_smul,norm_inv,Complex.norm_natCast,norm_pow,sub_zero,size,
        div_eq_mul_inv,mul_comm (R^j),mul_assoc]
      rw [mem_ball,dist_zero_right] at hy
      gcongr
    exact odd bp hs (fun j => norm_eq_zero.mp (le_antisymm
      ((term _).trans_eq (even j)) (norm_nonneg _))) (fun j => (term _).trans (le j))
  apply le_on_closure inner _ continuousOn_const
  · rwa [closure_ball _ rp.ne']
  rw [closure_ball _ rp.ne']
  exact hol.continuousOn.norm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSeries
