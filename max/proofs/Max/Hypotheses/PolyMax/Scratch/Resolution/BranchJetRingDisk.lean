import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetAxis
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetDisk
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRadical

/-! # A measured reduced disk at the four-site ring

The outer bound scales with the signed axial mass. Thus a nonzero
mass, however small, pays the signal at order one and price two.
The balanced case still has a disk, but no reduced signal.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingDisk

open Electrostatics BranchJetRing BranchJetAxis BranchJetDisk BranchJetRadical
open Metric

set_option autoImplicit false
noncomputable section

variable {ε : ℝ}

def continuation (ε : ℝ) (z : ℂ) := (2*(ε:ℂ)*z)*profile 1 z
def ceiling (ε : ℝ) := 40 * |ε| * width

theorem disk (C : Chart ε) : Disk C (continuation ε) width (ceiling ε) := by
  have room {z : ℂ} (hz : ‖z‖ ≤ 5*width) : |(1:ℝ)| * ‖z‖^2 ≤ 1/2 := by
    have le := pow_le_pow_left₀ (norm_nonneg z) hz 2
    norm_num [width] at le ⊢
    linarith
  refine ⟨width_pos,exact_width.ge,?_,?_,?_⟩
  · intro t ht
    rw [continuation,real (by norm_num),BranchJetRadical.sqrt (by norm_num),one_mul,
      reduced C ht,div_eq_mul_inv]
    push_cast
    rfl
  · intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact ((differentiableAt_const _).fun_mul (hasDerivAt_id' z).differentiableAt).fun_mul
      (smooth (room hz)) |>.differentiableWithinAt
  intro z hz
  rw [mem_sphere_iff_norm,sub_zero] at hz
  rw [continuation,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (bound (room hz.le)) (by positivity)).trans ?_
  rw [hz,ceiling]
  norm_num
  exact le_of_eq (by ring)

theorem first (ε : ℝ) : HasDerivAt (continuation ε) (2*(ε:ℂ)) 0 := by
  have h := ((hasDerivAt_id' (0:ℂ)).const_mul (2*(ε:ℂ))).fun_mul
    (smooth (a := 1) (z := 0) (by norm_num)).hasDerivAt
  simpa only [mul_one,at_zero,mul_zero,zero_mul,add_zero] using! h

theorem price (live : ε ≠ 0) : Signal (continuation ε) width (ceiling ε) 1 2 := by
  refine ⟨by unfold ceiling; have := width_pos; positivity,?_⟩
  rw [iteratedDeriv_one,(first ε).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num [ceiling]
  exact le_of_eq (by ring)

theorem count (C : Chart ε) (live : ε ≠ 0)
    {T : Finset Space} (roots : ∀ y ∈ T, Equilibrium p (q ε) y)
    (close : ∀ y ∈ T, ‖y‖ ≤ width) : T.card ≤ 5 := by
  apply BranchJetDisk.count (disk C) (price live) roots
  simpa only [dist_zero_left] using close

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRingDisk
