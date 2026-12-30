import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveTaylor

/-! # A signed truncation bound with one term of initial data per site

Let w = 2nt/g, where t is the observation radius and g the gap.
The approximation uses all degrees below d. For d ≥ n, w ≤ 1/4, the
longitudinal remainder on the whole radius is at most 4(d+1)w^(d+1−n)
times the largest initial coefficient. With t ≤ g/(32n²) and d = n,
the loss is at most one half. No loss depends on weight ratios.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveTail

open Electrostatics HeightAdaptivePower HeightAdaptiveAxial HeightAdaptiveDecay SplitScale
open Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {w M s : ℝ}

theorem step (wp : 0 ≤ w) (small : w ≤ 1/4) (wide : n ≤ d) (j : ℕ) :
    ((↑(j+d:ℕ):ℝ)+1)*w^(j+d+1-n) ≤ ((d:ℝ)+1)*w^(d+1-n)*(1/2)^j := by
  have p : (↑(j+1:ℕ):ℝ) ≤ 2^j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
  push_cast at p ⊢
  have a : (j:ℝ)+d+1 ≤ ((d:ℝ)+1)*2^j := by
    calc
      _ ≤ ((d:ℝ)+1)*(j+1) := by linarith [show (0:ℝ) ≤ (d:ℝ)*j by positivity]
      _ ≤ _ := by gcongr
  rw [show j+d+1-n = d+1-n+j by omega,pow_add]
  calc
    _ ≤ ((d:ℝ)+1)*2^j*(w^(d+1-n)*(1/4)^j) := by gcongr
    _ = ((d:ℝ)+1)*w^(d+1-n)*(2*(1/4))^j := by rw [mul_pow]; ring
    _ = _ := by norm_num

theorem series {f : ℕ → ℝ} {y : ℝ} (wp : 0 ≤ w) (small : w ≤ 1/4) (wide : n ≤ d)
    (mp : 0 ≤ M) (limit : Tendsto (fun k => ∑ j ∈ range k, f j) atTop (𝓝 y))
    (le : ∀ k, |f k| ≤ 2*((k:ℝ)+1)*w^(k+1-n)*M) :
    |y - ∑ j ∈ range d, f j| ≤ 4*((d:ℝ)+1)*w^(d+1-n)*M := by
  let C := 2*((d:ℝ)+1)*w^(d+1-n)*M
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left C
  have maj (j : ℕ) : |f (j+d)| ≤ C*(1/2)^j := by
    refine (le _).trans ?_
    unfold C
    nlinarith only [mul_le_mul_of_nonneg_right (step wp small wide j) mp]
  have lim := ((limit.comp (tendsto_add_atTop_nat d)).sub_const (∑ j ∈ range d, f j)).abs
  refine (le_of_tendsto' lim (b := C*(1-(1/2:ℝ))⁻¹) (fun j => ?_)).trans_eq ?_
  · simp only [Function.comp_apply,add_comm j d,sum_range_add,add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun k _ => by simpa only [add_comm d k] using maj k)).trans ?_
    exact (geom.summable.sum_le_tsum _ (fun _ _ => by unfold C; positivity)).trans_eq
      geom.tsum_eq
  · unfold C
    ring

variable [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {t : ℝ}

theorem remainder (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (tp : 0 < t) (mp : 0 ≤ M)
    (h : Initial p q x t M) (room : 8*n*t ≤ gap p x) (wide : n ≤ d) (hs : |s| ≤ 1) :
    |curve p q x e (s*t) - ∑ j ∈ range d, s^j * coefficient p q x t j e| ≤
      4*((d:ℝ)+1)*(2*n*t/gap p x)^(d+1-n)*M := by
  have gp := gap_pos off
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have tiny : 8*|s*t| ≤ gap p x := by
    rw [abs_mul,abs_of_pos tp]
    nlinarith only [room,mul_le_mul_of_nonneg_right (hs.trans n1) tp.le]
  refine series (by positivity) ((div_le_iff₀ gp).mpr (by linarith)) wide mp ?_ ?_
  · convert HeightAdaptiveTaylor.convergence off one tiny q using 2
    exact sum_congr rfl fun j _ => by simp only [coefficient,mul_pow]; ring
  intro k
  rw [abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hs)).trans
    (adapted off tp mp h (by nlinarith) k one)

theorem half (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (tp : 0 < t) (mp : 0 ≤ M)
    (h : Initial p q x t M) (room : 32*(n:ℝ)^2*t ≤ gap p x) (hs : |s| ≤ 1) :
    |curve p q x e (s*t) - ∑ j ∈ range n, s^j * coefficient p q x t j e| ≤ M/2 := by
  have gp := gap_pos off
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have aux : (n:ℝ)*t ≤ n^2*t := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) tp.le
  refine (remainder off one tp mp h (by nlinarith) le_rfl hs).trans ?_
  rw [Nat.add_sub_cancel_left,pow_one]
  have le : 4*((n:ℝ)+1)*(2*n*t/gap p x) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ gp]
    nlinarith
  exact (mul_le_mul_of_nonneg_right le mp).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveTail
