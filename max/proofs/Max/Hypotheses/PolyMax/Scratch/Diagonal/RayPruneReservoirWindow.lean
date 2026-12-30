import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirField
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGain

/-! # An explicit distance and gain test at each original root

The center and truncation are shared. The derivative gain and radius
ratio can be chosen separately at every original equilibrium. The
whole boundary of its regularity ball is compared to the unchanged
physical field. The center itself need not be an equilibrium.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirWindow

open Electrostatics Conditioned Resolution.SplitScale RayPruneReservoirMoments
open RayPruneReservoirField

set_option autoImplicit false
noncomputable section

variable {n N L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x y c : Space} {η : ℝ}

structure Fits (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space)
    (N L : ℕ) (η : ℝ) : Prop where
  center : ∀ i, c ≠ p i
  gain : Gain p q x L
  small : η ≤ 1
  near : 4 * (dist c x + reach p x L) ≤ η * gap p c
  pays : (2:ℝ)^(2*L+29) * η^(N+1) ≤ 1

theorem compare (a : Fits p q c x N L η) (off : ∀ i, x ≠ p i) :
    0 < η ∧ gap p c ≤ 2 * gap p x ∧ slope p q c ≤ 8 * slope p q x := by
  have rp := reach_pos off L
  have gp := gap_pos a.center
  have low : 4 * dist c x ≤ gap p c := by
    linarith only [rp,a.near,mul_le_of_le_one_left gp.le a.small]
  have radii (i) : dist x (p i) ≤ 2 * dist c (p i) := by
    linarith only [dist_triangle_left x (p i) c,low,nearest p c i,
      dist_nonneg (x := c) (y := p i)]
  refine ⟨pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) a.near) gp.le,?_,?_⟩
  · obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist x (p i)
    rw [show gap p x = _ from eq]
    linarith only [nearest p c i,low,dist_triangle c x (p i),gp]
  rw [Conditioned.slope,Conditioned.slope,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have cp := dist_pos.mpr (a.center i)
  have xp := dist_pos.mpr (off i)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := pow_le_pow_left₀ xp.le (radii i) 3
  rw [mul_pow] at h
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg (q i))).trans_eq (by ring)

theorem bound (a : Fits p q c x N L η) (off : ∀ i, x ≠ p i)
    (ok : Same p q Q c (2*N+2)) (close : dist x y ≤ reach p x L) :
    ‖field p Q y - field p q y‖ ≤ 512 * η^(N+1) * (gap p x * slope p q x) := by
  have near : 4 * dist c y ≤ η * gap p c := by
    linarith only [dist_triangle c x y,close,a.near]
  obtain ⟨pos,gap_le,slope_le⟩ := compare a off
  apply (changed a.center ok a.small near).trans
  have nn : 0 ≤ slope p q c := Finset.sum_nonneg fun _ _ => by positivity
  have gp := gap_pos off
  exact (mul_le_mul (mul_le_mul_of_nonneg_left gap_le (by positivity)) slope_le
    nn (by positivity)).trans_eq (by ring)

theorem wall (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (a : Fits p q c x N L η) (ok : Same p q Q c (2*N+2))
    (edge : dist x y = reach p x L) :
    ‖field p Q y - field p q y‖ < ‖field p q y‖ := by
  have h := JointWeakDeleteGain.lower active root a.gain (y := y)
    (by linarith only [edge,reach_pos root.1 L])
  have gp := gap_pos root.1
  have sp := slope_pos active root.1
  rw [edge,reach,← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  apply (bound a root.1 ok edge.le).trans_lt
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^(2*L+19))
  have le := mul_le_mul_of_nonneg_right a.pays (mul_pos gp sp).le
  rw [pow_add,show 2*L = L+L by omega,pow_add]
  rw [pow_add,show 2*L = L+L by omega,pow_add] at le
  linarith only [le,h,mul_pos gp sp]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirWindow
