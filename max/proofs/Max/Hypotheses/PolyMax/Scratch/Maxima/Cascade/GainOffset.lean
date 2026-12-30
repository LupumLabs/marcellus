import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Limit

/-! # One offset exposing both transverse pairs

At h = 1 the two axial observations coincide. The strict transverse
inequality there factors as (k+4)(2k−1)². Move just to the right
of 1 to retain both transverse pairs and split the axial pair.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainOffset

open Electrostatics Scale Limit Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {h k l : ℝ}

def offset (h : ℝ) := 1+h+h^2
def charge (h : ℝ) := h^2*(1+h)^2

structure Window (k l h : ℝ) : Prop where
  right : 1 < h
  lower : k < 1/(h*(1+h))
  upper : h^2/(1+h) < l
  low : k*offset h^3 < charge h*(1+k)^3
  high : l*offset h^3 < charge h*(1+l)^3

private theorem margin (p : 0 < k) (ne : k ≠ 1/2) :
    ∀ᶠ h in 𝓝 (1 : ℝ), k*offset h^3 < charge h*(1+k)^3 := by
  apply (show Continuous (fun h => k*offset h^3) by unfold offset; fun_prop).continuousAt
    |>.eventually_lt (show ContinuousAt (fun h => charge h*(1+k)^3) 1 by unfold charge; fun_prop)
  have f := mul_pos (by linarith : 0 < k+4) (sq_pos_of_ne_zero (by
    intro e; apply ne; linarith : 2*k-1 ≠ 0))
  unfold offset charge
  linarith only [f]

theorem choose (p : 0 < k) (lk : k < 1/2) (hl : 1/2 < l) : ∃ h, Window k l h := by
  have lower : ∀ᶠ h in 𝓝 (1:ℝ), k < 1/(h*(1+h)) :=
    (show ContinuousAt (fun h : ℝ => 1/(h*(1+h))) 1 by fun_prop (disch := norm_num))
      |>.eventually (lt_mem_nhds (by norm_num; linarith))
  have upper : ∀ᶠ h in 𝓝 (1:ℝ), h^2/(1+h) < l :=
    (show ContinuousAt (fun h : ℝ => h^2/(1+h)) 1 by fun_prop (disch := norm_num))
      |>.eventually (gt_mem_nhds (by norm_num; linarith))
  have all := lower.and (upper.and ((margin p lk.ne).and (margin (by linarith) hl.ne')))
  have side : ∀ᶠ h in 𝓝[>] (1:ℝ), 1 < h := self_mem_nhdsWithin
  obtain ⟨h,right,a,b,c,d⟩ := (side.and (all.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨h,right,a,b,c,d⟩

theorem positive (hp : 1 < h) : 0 < charge h := by
  have : 0 < h := by linarith
  unfold charge
  positivity

theorem radius (hp : 1 < h) (kp : 0 < k)
    (lt : k*offset h^3 < charge h*(1+k)^3) :
    ∃ x b R : ℝ, 0 < R ∧ x^2 + b^2 = R^2 ∧ 0 < b ∧
      charge h / R^3 = k ∧ x + offset h + k*x = 0 := by
  let R := (charge h/k)^((3:ℝ)⁻¹)
  have cp := positive hp
  have rp : 0 < R := by unfold R; positivity
  have cube : R^3 = charge h/k :=
    Real.rpow_inv_natCast_pow (div_pos cp kp).le (by decide : (3:ℕ) ≠ 0)
  let d := offset h / (1+k)
  have dp : 0 < d := div_pos (by unfold offset; nlinarith) (by positivity)
  have cmp : d < R := by
    by_contra! bad
    have le := pow_le_pow_left₀ rp.le bad 3
    rw [cube,show d = offset h/(1+k) from rfl,div_pow] at le
    have no := (div_le_div_iff₀ kp (by positivity)).mp le
    linarith only [no,lt]
  have gap : 0 < R^2 - d^2 := sub_pos.mpr ((sq_lt_sq₀ dp.le rp.le).mpr cmp)
  refine ⟨-d,Real.sqrt (R^2-d^2),R,rp,?_,Real.sqrt_pos.mpr gap,?_,?_⟩
  · rw [Real.sq_sqrt gap.le]
    ring
  · rw [cube]
    field_simp
  · unfold d
    field_simp
    ring

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainOffset
