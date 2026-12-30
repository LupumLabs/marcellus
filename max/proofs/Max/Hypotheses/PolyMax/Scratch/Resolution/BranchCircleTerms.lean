import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleVariation

/-! # Three signed source moments determine the first variation

The letters A, B, Z are the coefficients of the varied potential
on the fixed circle, after multiplication by D³. Differentiating the
field directly gives the reduced response with denominator (1−8b)D⁵.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleTerms

open Electrostatics BranchCircleInverse BranchCircleFrame BranchCircleTangent
open BranchCircleVariation BranchCircleMove Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e u : Space}
  {t : ℝ}

def A (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (d : Data n) :=
  ∑ i, (d.2 i / dist x (p i) + weight p q x i * ⟪x-p i,d.1 i⟫)

def B (p : Fin n → Space) (q : Fin n → ℝ) (x u : Space) (d : Data n) :=
  ∑ i, (weight p q x i * ⟪u,d.1 i⟫ - 7/4 * (d.2 i / dist x (p i)))

def Z (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (d : Data n) :=
  ∑ i, weight p q x i * ⟪e,d.1 i⟫

def numerator (a b z t : ℝ) :=
  -(t*(21*a+8*b+7*b*bump t)+z*(1-9*bump t/2-7*bump t^2))

def den (t : ℝ) := (1-8*bump t)*BranchCircleFrame.scale t^5

private theorem simplify_atom {r D : ℝ} (rp : r ≠ 0) (dp : D ≠ 0)
    (hd : D^2 = 1-7*bump t/4) (ht : bump t ^ 2 + t^2 = bump t/4) (c f h y z : ℝ) :
    D^5 * (f/(r*D)^3 * (-7*t*r^2) - c/(r*D)^3 * ((1-8*bump t)*z+8*t*y) +
      3*c/(r*D)^5 * (h+(bump t*y+t*z)) * (-7*t*r^2)) =
      numerator (f/r+c/r^3*h) (c/r^3*y-7/4*(f/r)) (c/r^3*z) t := by
  rw [numerator]
  field_simp
  ring_nf
  rw [hd,show t^2 = bump t/4-bump t^2 by linarith]
  ring

theorem motion_eq (h : Frame p x e u) (q : Fin n → ℝ)
    (near : |t| ≤ 1/8) (d : Data n) :
    BranchCircleFrame.scale t ^ 5 * motion p q (point x e u t) (tangent e u t) d =
      numerator (A p q x d) (B p q x u d) (Z p q x e d) t := by
  have pos : 0 < BranchCircleFrame.scale t := lt_of_lt_of_le (by norm_num) (positive near).1
  have sq : BranchCircleFrame.scale t^2 = 1-7*bump t/4 :=
    Real.sq_sqrt (by linarith [(arc near).2.1])
  rw [motion,mul_sum,numerator,A,B,Z,mul_sum,mul_sum,mul_sum,sum_mul,sum_mul,
    ← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_add_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [atom,projection h,scaled h near,
    show point x e u t-p i = x-p i + (bump t • u+t • e) by unfold point; abel]
  simp only [tangent,inner_add_left,real_inner_smul_left]
  exact simplify_atom (dist_ne_zero.mpr (off h i)) pos.ne' sq (arc near).2.2 (q i)
    (d.2 i) ⟪x-p i,d.1 i⟫ ⟪u,d.1 i⟫ ⟪e,d.1 i⟫

variable {L M : ℕ} [NeZero n] {C : BranchChartLine.Param p q x e L M} (H : Chart C)

theorem formula (h : Frame p x e u) (zero : BranchCircleField.value p q x = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ d : Data n, den t * variation H d t =
      numerator (A p q x d) (B p q x u d) (Z p q x e d) t := by
  filter_upwards [identity H h zero,eventually_lt_nhds (show (0:ℝ) < 1/8 by norm_num),
    eventually_gt_nhds (show (-1:ℝ)/8 < 0 by norm_num)] with t ht hi lo
  intro d
  rw [den,mul_comm _ (_ ^ 5),mul_assoc,ht d,motion_eq h q (abs_le.mpr ⟨by linarith,hi.le⟩)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleTerms
