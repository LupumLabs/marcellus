import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspBounds
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspPair

/-! # Normalized directional forces along the lift

Transverse inversion costs 2^L in the velocity estimate. Evaluating
the normalized second and third derivatives on that velocity still
costs only one factor of 2^L in their variation on the chart.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspForces

open Electrostatics Conditioned SplitScale BranchChartLine BranchCuspSmooth BranchCuspImplicit
open BranchCuspBounds BranchCuspPair
open scoped BranchCuspTensor

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x e : Space} {t C : ℝ}

variable (c : Param p q x e L M)

/-- The normalized second directional field derivative. -/
def forceH (t : ℝ) : Space :=
  (gap p x / slope p q x) • H p q (path c t) (vel c t) (vel c t)

/-- The normalized third directional field derivative. -/
def forceT (t : ℝ) : Space :=
  (gap p x ^ 2 / slope p q x) • T p q (path c t) (vel c t) (vel c t) (vel c t)

theorem zero_mem : (0:ℝ) • e ∈ c.P.target := by
  apply axis_mem
  have rp := reach_pos c.root.1 M
  unfold BranchChartLine.segment BranchChartLine.radius
  constructor <;> linarith

theorem identity (v : Space) : linear c (path c 0) v = v := by
  have b := difference c x v
  rw [sub_self,map_zero] at b
  rw [center]
  exact (sub_eq_zero.mp b).symm

theorem central_velocity : vel c 0 = e := by
  have v := linear_vel c (zero_mem c)
  rwa [identity] at v

theorem velocities (ht : t • e ∈ c.P.target) :
    Pair (2^M) 2 (2^L) (vel c t) (vel c 0) := by
  have near := (inside c ht).le
  have norm := lower c near (vel c t)
  rw [linear_vel c ht,c.axis.1,mul_one] at norm
  rw [central_velocity]
  refine ⟨norm,by rw [c.axis.1]; norm_num,?_⟩
  have near' := change c near (vel c t)
  rw [linear_vel c ht] at near'
  linarith only [near',mul_le_mul_of_nonneg_left norm (by positivity : (0:ℝ) ≤ 2^L),
    show 0 < (2:ℝ)^L by positivity]

theorem second (ctrl : Control p q x M C) (ht : t • e ∈ c.P.target) :
    Pair (2^M) (4*C) (8*2^L*C) (forceH c t) (forceH c 0) := by
  have sp := slope_pos c.live c.root.1
  have gp := gap_pos c.root.1
  have mid : dist x x ≤ reach p x M := by simpa using (reach_pos c.root.1 M).le
  have near := (inside c ht).le
  have now := ctrl.second _ near
  have base := ctrl.second x mid
  rw [pow_one] at now base
  have b := scaled gp sp now base (ctrl.changeH _ near)
  rw [← congrArg (H p q) (center c)] at b
  have v := velocities c ht
  have pos : 0 ≤ (2:ℝ)^M := by positivity
  have both := evaluate pos (evaluate pos b v) v
  have one := ctrl.one
  have le := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L)
  apply widen both
  · linarith
  · nlinarith only [le,one]

theorem third (ctrl : Control p q x M C) (ht : t • e ∈ c.P.target) :
    Pair (2^M) (8*C) (20*2^L*C) (forceT c t) (forceT c 0) := by
  have sp := slope_pos c.live c.root.1
  have gp := gap_pos c.root.1
  have mid : dist x x ≤ reach p x M := by simpa using (reach_pos c.root.1 M).le
  have near := (inside c ht).le
  have b := scaled (pow_pos gp 2) sp (ctrl.third _ near) (ctrl.third x mid) (ctrl.changeT _ near)
  rw [← congrArg (T p q) (center c)] at b
  have v := velocities c ht
  have pos : 0 ≤ (2:ℝ)^M := by positivity
  have both := evaluate pos (evaluate pos (evaluate pos b v) v) v
  have one := ctrl.one
  have le := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L)
  apply widen both
  · linarith
  · nlinarith only [le,one]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspForces
