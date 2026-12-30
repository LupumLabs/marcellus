import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Eigen

/-! # A symmetric three-site source for the iteration

Mark −u and u with equal negative strengths. Place the only positive
source at −d w. The field on the positive w-axis is vertical, so its
vanishing reduces to equality of two scalar contributions. Once the
two weights are known the Hessian test uses only rational operations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Seed

open Electrostatics Challenge Filter Topology Offplane Scale Limit Types Frame
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u w v : Space} {d y R A B a b : ℝ}

def site (u w : Space) (d : ℝ) : Fin 3 → Space := ![-u,u,(-d) • w]

def strength (A B : ℝ) : Fin 3 → ℝ := ![A,A,B]

theorem flat (h : Axes u w v) (d : ℝ) : ∀ i, ⟪v,site u w d i⟫ = 0 := by
  intro i
  fin_cases i <;> simp [site,real_inner_smul_right,h.vu,h.vw]

theorem distinct (h : Axes u w v) (d : ℝ) : Function.Injective (site u w d) := by
  intro i j e
  have eq := congrArg (fun z => ⟪u,z⟫) e
  fin_cases i <;> fin_cases j <;>
    first | rfl | norm_num [site,real_inner_smul_right,h.first,h.uw] at eq

theorem dist_pair (h : Axes u w v) (y : ℝ) (rp : 0 < R) (sq : R^2 = 1+y^2) :
    dist (y • w) (-u) = R ∧ dist (y • w) u = R := by
  have wu : ⟪w,u⟫ = 0 := (real_inner_comm _ _).trans h.uw
  constructor <;> rw [← sq_eq_sq₀ dist_nonneg rp.le,dist_eq_norm,norm_sub_sq_real] <;>
    simp [real_inner_smul_left,h.first,h.second,wu,norm_smul,sq] <;> ring

def horiz (a b y : ℝ) := 2*a + b - 6*a / (1+y^2)
def vert (a b y : ℝ) := 2*a - 2*b - 6*a*y^2 / (1+y^2)

theorem observation (h : Axes u w v) (pos : 0 < y+d) (rp : 0 < R)
    (sq : R^2 = 1+y^2) (sa : A / R^3 = a) (sb : B / (y+d)^3 = b)
    (balance : 2*a*y + b*(y+d) = 0) :
    Equilibrium (site u w d) (strength A B) (y • w) ∧
    mass (site u w d) (strength A B) (y • w) = 2*a + b ∧
    (linear (site u w d) (strength A B) (y • w)).det =
      horiz a b y * vert a b y * (2*a+b) := by
  obtain ⟨dl,dr⟩ := dist_pair h y rp sq
  have ds : dist (y • w) ((-d) • w) = y+d := by
    rw [dist_eq_norm,← sub_smul,sub_neg_eq_add,norm_smul,h.second,mul_one,
      Real.norm_of_nonneg pos.le]
  have away : ∀ i, y • w ≠ site u w d i := by
    intro i
    fin_cases i
    · exact dist_pos.mp (dl.trans_gt rp)
    · exact dist_pos.mp (dr.trans_gt rp)
    · exact dist_pos.mp (ds.trans_gt pos)
  rw [neg_smul] at ds
  have wt : mass (site u w d) (strength A B) (y • w) = 2*a+b := by
    simp [mass,Fin.sum_univ_three,weight,site,strength,dl,dr,ds,sa,sb]
    ring
  refine ⟨⟨away,?_⟩,wt,?_⟩
  · simp [field,weight,Fin.sum_univ_three,site,strength,dl,dr,ds,sa,sb]
    linear_combination (norm := module) balance • w
  have a5 : 3*A/R^5 = 3*a/(1+y^2) := by rw [← sq,← sa]; field_simp
  have b5 : 3*B/(y+d)^5 * (y+d) * (y+d) = 3*b := by rw [← sb]; field_simp
  have wu : ⟪w,u⟫ = 0 := (real_inner_comm _ _).trans h.uw
  refine (h.diagonal ?_ ?_ ?_).1
  · rw [linear,fderiv_field away,jacobian_apply]
    simp [Fin.sum_univ_three,site,strength,dl,dr,ds,sa,sb,a5,
      inner_sub_left,real_inner_smul_left,h.first,wu,horiz]
    module
  · rw [linear,fderiv_field away,jacobian_apply]
    simp [Fin.sum_univ_three,site,strength,dl,dr,ds,sa,sb,a5,
      inner_sub_left,real_inner_smul_left,h.second,h.uw,vert]
    linear_combination (norm := module) -b5 • w
  · rw [Eigen.normal away (flat h d) (by rw [real_inner_smul_right,h.vw,mul_zero]),wt]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Seed
