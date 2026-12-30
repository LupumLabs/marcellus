import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSample

/-! # Two independent profile losses on a quadratic surface

On the spheroid with semiaxes 5,4,4 the distances to both foci
are affine functions. Neither is constant and their ratio is not
constant. Thus the plane and sphere classification cannot extend to
all quadratic surfaces. The surface projects onto a whole square.
The argument is geometric and makes no assertion that the spheroid
is occupied by equilibria.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSpheroid

open HeightApolloniusForm HeightApolloniusTransfer HeightApolloniusProfiles
open HeightApolloniusRestriction MvPolynomial Set

set_option autoImplicit false
noncomputable section

def shell : Set Space := {y | 16*(y 0)^2 + 25*((y 1)^2+(y 2)^2) = 400}

def point (a b c : ℝ) : Space := WithLp.toLp 2 ![a,b,c]
def axis (a : ℝ) := point a 0 0

def equation : Pol := C 16 * X 0 ^ 2 + C 25 * (X 1 ^ 2 + X 2 ^ 2) - C 400

theorem quadratic : equation.totalDegree ≤ 2 ∧ ∀ y, y ∈ shell ↔ read y equation = 0 := by
  constructor
  · apply (totalDegree_sub_C_le ..).trans
    apply (totalDegree_add ..).trans
    refine max_le ((totalDegree_mul ..).trans ?_) ((totalDegree_mul ..).trans ?_)
    · simp
    rw [totalDegree_C,zero_add]
    exact (totalDegree_add ..).trans (by simp)
  intro y
  simp only [equation,shell,mem_setOf_eq,HeightApolloniusRestriction.read,
    map_sub,map_add,map_mul,map_pow,eval_C,eval_X,sub_eq_zero]

theorem square (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    ∃ y ∈ shell, y 0 = a ∧ y 1 = b := by
  let d := (400-16*a^2-25*b^2)/25
  have ad := pow_le_one₀ ha.1 ha.2 (n := 2)
  have bd := pow_le_one₀ hb.1 hb.2 (n := 2)
  have hd : 0 ≤ d := by unfold d; linarith
  refine ⟨point a b (Real.sqrt d),?_,rfl,rfl⟩
  change 16*a^2 + 25*(b^2+(Real.sqrt d)^2) = 400
  rw [Real.sq_sqrt hd]
  unfold d
  ring

theorem distance {a : ℝ} (ha : a^2=9) {y : Space} (h : y ∈ shell) :
    dist y (axis a) = 5 - a*y 0/5 := by
  change 16*(y 0)^2 + 25*((y 1)^2+(y 2)^2) = 400 at h
  have small : (y 0)^2 ≤ 25 := by nlinarith [sq_nonneg (y 1),sq_nonneg (y 2)]
  have bound : (a*y 0)^2 ≤ 225 := by rw [mul_pow,ha]; linarith
  apply (sq_eq_sq₀ dist_nonneg (by nlinarith)).mp
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp only [PiLp.sub_apply,axis,point]
  change (y 0-a)^2+(y 1-0)^2+(y 2-0)^2 = _
  linear_combination h/25 + (1-(y 0)^2/25)*ha

def sheet (a : ℝ) : Pol := C 5-C (a/5)*X 0

theorem focus {a : ℝ} (ha : a^2=9) :
    (sheet a).totalDegree ≤ 1 ∧ ∀ y ∈ shell, read y (sheet a) = dist y (axis a) := by
  constructor
  · exact (totalDegree_sub ..).trans (max_le (by simp) ((totalDegree_mul ..).trans (by simp)))
  intro y hy
  rw [distance ha hy,sheet,HeightApolloniusRestriction.read,map_sub,map_mul,eval_C,eval_C,eval_X]
  ring

theorem separation :
    profile shell (axis 5) (axis 3) ≠ 1 ∧ profile shell (axis 5) (axis (-3)) ≠ 1 ∧
      profile shell (axis 5) (axis 3) ≠ profile shell (axis 5) (axis (-3)) := by
  have a : axis 5 ∈ shell := by norm_num [shell,axis,point,Matrix.cons_val_two]
  have b : axis (-5) ∈ shell := by norm_num [shell,axis,point,Matrix.cons_val_two]
  let z : shell := ⟨_,b⟩
  have l : profile shell (axis 5) (axis 3) z = 4 := by
    rw [profile,distance (by norm_num) b,distance (by norm_num) a]
    norm_num [axis,point]
  have r : profile shell (axis 5) (axis (-3)) z = 1/4 := by
    rw [profile,distance (by norm_num) b,distance (by norm_num) a]
    norm_num [axis,point]
  exact ⟨fun h => by rw [h,Pi.one_apply] at l; norm_num at l,
    fun h => by rw [h,Pi.one_apply] at r; norm_num at r,
    fun h => by rw [h,r] at l; norm_num at l⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSpheroid
