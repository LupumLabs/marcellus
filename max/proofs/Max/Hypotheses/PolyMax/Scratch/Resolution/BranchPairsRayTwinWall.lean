import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinSeven

/-! # Directional wall estimate at the two merging pairs

In both charts the dangerous radius is one. The fixed positive
two-coordinate strip pays a term linear in the imposed bias.
The two remaining components cost only its square.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinWall

open Electrostatics Electrostatics.ExteriorStability Cascade Cascade.Scale
open BranchPairsRayTwinSmooth Filter Topology Metric SignSpread.StableCompact
open BranchPairsRayTwinRadii BranchPairsRayTwinModel BranchPairsRayTwinOld
open Set hiding center
open BranchPairsRayTwinCount Diagonal JointPolynomialGate Level
open BranchPairsRayTwinBracket RaySurface RayAngle

set_option autoImplicit false
noncomputable section


def angles : Set Plane := Icc (1/32:ℝ) 1 ×ˢ Icc (1/32:ℝ) 1

def radii : Set ℝ := Icc (3/4 : ℝ) (5/4)

def wall (U : ℝ) :=
  {x : ℝ × ℝ | x ∈ radii ×ˢ Icc (0:ℝ) U ∧
    (x.1 = 3/4 ∨ x.1 = 5/4 ∨ x.2 = U)}

theorem compact (U : ℝ) : IsCompact (wall U) := by
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_snd continuous_const)))

variable {r u U v : ℝ}

theorem bound (hr : r ∈ radii) :
    0 < r ∧ 3*r ≤ 2+r^3 ∧ r^3 ≤ 125/64 := by
  have rp : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  refine ⟨rp,?_,(pow_le_pow_left₀ rp.le hr.2 3).trans (by norm_num)⟩
  nlinarith only [mul_nonneg (sq_nonneg (r-1)) (show 0 ≤ r+2 by positivity)]

theorem save (up : 0 < U) (small : U ≤ 1/10^8) (edge : (r,u) ∈ wall U)
    (hv : v ∈ Icc (1/32:ℝ) 1) :
    (32*u)^2 + (2*u)^2 + (r*(u*v-3)/(2+r^3))^2 < 1 := by
  obtain ⟨⟨hr,hu⟩,mem⟩ := edge
  obtain ⟨rp,size,_⟩ := bound hr
  rcases hu.1.eq_or_lt with zero|pos
  · change 0 = u at zero
    subst u
    change r = 3/4 ∨ r = 5/4 ∨ (0:ℝ) = U at mem
    rcases mem with h|h|h
    · rw [h]; norm_num
    · rw [h]; norm_num
    exact (up.ne h).elim
  have val : u*v ≤ u := mul_le_of_le_one_right pos.le hv.2
  have lim : u ≤ 1/10^8 := hu.2.trans small
  have lo : u/32 ≤ u*v := by
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hv.1 pos.le
  have b : r*(3-u*v)/(2+r^3) ≤ 1-u/96 := by
    rw [div_le_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left size (by linarith only [lim]))
    nlinarith only [mul_le_mul_of_nonneg_left lo rp.le]
  have sq := pow_le_pow_left₀ (by
    exact div_nonneg (mul_nonneg rp.le (by linarith only [lim,val])) (by positivity)) b 2
  rw [show u*v-3 = -(3-u*v) by ring,mul_neg,neg_div,neg_sq]
  nlinarith only [sq,pos,mul_le_mul_of_nonneg_left lim pos.le]

theorem first (hr : r ∈ radii) (up : 0 ≤ u) :
    (r*u/(r^3-2))^2 ≤ (32*u)^2 := by
  obtain ⟨rp,_,cube⟩ := bound hr
  rw [show r^3-2 = -(2-r^3) by ring,div_neg,neg_sq]
  have dp : 0 < 2-r^3 := by linarith
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ dp,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [cube,hr.2]) up

theorem second (hr : r ∈ radii) (up : 0 ≤ u) (hv : v ∈ Icc (1/32:ℝ) 1) :
    (r*(u*v)/r^3)^2 ≤ (2*u)^2 := by
  have rp := (bound hr).1
  have vp : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
  rw [show r*(u*v)/r^3 = (v/r^2)*u by field_simp]
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_right _ up
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hv.2,hr.1]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinWall
