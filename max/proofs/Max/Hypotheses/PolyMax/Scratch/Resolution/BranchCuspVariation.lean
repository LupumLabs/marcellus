import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspForces
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspQuartic

/-! # Variation of the reduced quartic

After normalization at the centre, the variation is bounded by
360 C² 2^(2L-M). One transverse inverse enters the acceleration and
a second enters its change. This is what allows the interval gain
test to be replaced by one inequality at the central point.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspVariation

open Electrostatics Conditioned SplitScale BranchChartLine BranchCuspImplicit BranchCuspSmooth
open BranchCuspBounds BranchCuspPair BranchCuspForces BranchCuspQuartic
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x e : Space} {t C : ℝ}

variable (c : Param p q x e L M)

/-- Acceleration in units of inverse distance to the nearest pole. -/
def bend (t : ℝ) := gap p x • acc c t

theorem solve (ht : t • e ∈ c.P.target) :
    linear c (path c t) (bend c t) = -(slope p q x • c.B (forceH c t)) := by
  have sp := slope_pos c.live c.root.1
  rw [bend,map_smul,linear_acc c ht,forceH,map_smul,smul_neg,smul_smul,
    mul_div_cancel₀ _ sp.ne']

private theorem size (ht : t • e ∈ c.P.target) (b : ‖forceH c t‖ ≤ 4*C) :
    ‖bend c t‖ ≤ 8*2^L*C := by
  apply (lower c (inside c ht).le _).trans
  rw [solve c ht,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (slope_pos c.live c.root.1)]
  have le := (c.inv.bound (forceH c t)).trans
    (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 2^L))
  linarith only [le]

theorem bends (ctrl : Control p q x M C) (ht : t • e ∈ c.P.target) :
    Pair (2^M) (8*2^L*C) (10*(2^L)^2*C) (bend c t) (bend c 0) := by
  have data := BranchCuspForces.second c ctrl ht
  have a := size c ht data.first
  refine ⟨a,size c (zero_mem c) data.last,?_⟩
  have base := solve c (zero_mem c)
  rw [identity] at base
  let u := linear c (path c t) (bend c t)
  have b : ‖u - bend c 0‖ ≤ (2:ℝ)^L * ‖forceH c t - forceH c 0‖ := by
    unfold u
    rw [solve c ht,base,neg_sub_neg,norm_sub_rev,← smul_sub,← map_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos (slope_pos c.live c.root.1)]
    exact c.inv.bound _
  have mp : 0 ≤ (2:ℝ)^M := by positivity
  have lp : 0 ≤ (2:ℝ)^L := by positivity
  have triangle := norm_sub_le_norm_sub_add_norm_sub (bend c t) u (bend c 0)
  have shift := change c (inside c ht).le (bend c t)
  linarith only [mul_le_mul_of_nonneg_left triangle mp,shift,mul_le_mul_of_nonneg_left a lp,
    mul_le_mul_of_nonneg_left b mp,mul_le_mul_of_nonneg_left data.diff lp]

/-- Dimensionless reduced quartic, normalized at the root. -/
def normalized (t : ℝ) : ℝ :=
  (gap p x ^ 2 / slope p q x) * quartic p q (path c t) (vel c t) (acc c t)

theorem formula (t : ℝ) : normalized c t =
    ⟪vel c t,forceT c t⟫ + 3 * ⟪bend c t,forceH c t⟫ := by
  rw [normalized,quartic,forceT,bend,forceH,real_inner_smul_right,real_inner_smul_left,
    real_inner_smul_right]
  ring

private theorem combine {a b c d D B : ℝ} (hd : 0 ≤ D) (hb : 1 ≤ B) (hc : 1 ≤ C)
    (one : D * |a-b| ≤ B*(8*C) + 2*(20*B*C))
    (two : D * |c-d| ≤ 10*B^2*C * (4*C) + 8*B*C * (8*B*C)) :
    D * |(a+3*c) - (b+3*d)| ≤ 360*B^2*C^2 := by
  have tri := abs_add_le (a-b) (3*(c-d))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)] at tri
  rw [show a+3*c-(b+3*d) = a-b+3*(c-d) by ring]
  have big : 1 ≤ B*C := one_le_mul_of_one_le_of_one_le hb hc
  linarith only [one,two,mul_le_mul_of_nonneg_left tri hd,
    mul_le_mul_of_nonneg_right big (by linarith : 0 ≤ B*C)]

theorem variation (ctrl : Control p q x M C) (ht : t • e ∈ c.P.target) :
    2^M * |normalized c t - normalized c 0| ≤ 360*((2:ℝ)^L)^2*C^2 := by
  have pos : 0 ≤ (2:ℝ)^M := by positivity
  rw [formula,formula]
  exact combine pos (one_le_pow₀ (by norm_num)) ctrl.one
    (pair pos (velocities c ht) (BranchCuspForces.third c ctrl ht))
    (pair pos (bends c ctrl ht) (BranchCuspForces.second c ctrl ht))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspVariation
