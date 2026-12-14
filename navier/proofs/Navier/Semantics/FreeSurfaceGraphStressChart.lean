import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! The concrete bottom-fixed vertical graph chart. Derivative data below are
certified by actual Frechet derivatives; no Piola, divergence or weak-work law
is assumed. Depth positivity is local, so affine-sloped graphs are legitimate
local controls. No Sobolev or periodic extension is asserted here. -/
namespace Navier.Semantics.FreeSurfaceGraphStressChart
open Matrix
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

local instance realGroup : AddCommGroup ℝ :=
  (inferInstance : NontriviallyNormedField ℝ).toNormedField.toNormedCommRing.toAddCommGroup

abbrev Horizontal := Fin 2 → ℝ
abbrev Point := Fin 3 → ℝ
abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

def linearForm {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, v i • ContinuousLinearMap.proj i

theorem linearForm_apply {n : ℕ} (v w : Fin n → ℝ) :
    linearForm v w=∑ i, v i*w i := by simp [linearForm]

def horizontal : Point →L[ℝ] Horizontal :=
  ContinuousLinearMap.pi (fun i : Fin 2 => ContinuousLinearMap.proj i.castSucc)

theorem horizontal_apply (x : Point) (i : Fin 2) : horizontal x i=x i.castSucc := rfl

def point (X : Horizontal) (s : ℝ) : Point := ![X 0,X 1,s]

theorem horizontal_point (X : Horizontal) (s : ℝ) : horizontal (point X s)=X := by
  funext i
  fin_cases i <;> rfl

theorem point_eta (x : Point) : point (horizontal x) (x 2)=x := by
  funext i
  fin_cases i <;> rfl

def basis (j : Fin 3) : Point := fun i => if i=j then 1 else 0

def line (x : Point) (j : Fin 3) (t : ℝ) : Point := Function.update x j t

/-- Use the product topology directly. This avoids changing the coordinate
carrier's module/topology instances to those of a separately chosen Pi norm. -/
theorem coordinates_hasDerivAt {n : ℕ} (f : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt f v t ↔ ∀ i, HasDerivAt (fun u => f u i) (v i) t := by
  simp [HasDerivAt,HasDerivAtFilter,hasFDerivAtFilter_iff_isLittleOTVS,
    Asymptotics.isLittleOTVS_pi,Function.comp_def]

theorem line_self (x : Point) (j : Fin 3) : line x j (x j)=x := by
  simp [line]

theorem line_hasDerivAt (x : Point) (j : Fin 3) (t : ℝ) :
    HasDerivAt (line x j) (basis j) t := by
  apply (coordinates_hasDerivAt _ _ _).mpr
  intro i
  by_cases same : i=j
  · subst i
    simp [line,basis,HasDerivAt,HasDerivAtFilter,hasFDerivAtFilter_iff_isLittleOTVS,
      Function.comp_def]
    exact Asymptotics.IsLittleOTVS.zero _ _
  · simpa [line,basis,same] using hasDerivAt_const t (x i)

def coordinatePartial (f : Point → ℝ) (j : Fin 3) (x : Point) : ℝ :=
  deriv (fun t => f (line x j t)) (x j)

theorem coordinatePartial_eq (f : Point → ℝ) (df : Point →L[ℝ] ℝ) (x : Point)
    (hf : HasFDerivAt f df x) (j : Fin 3) : coordinatePartial f j x=df (basis j) := by
  have atLine : HasFDerivAt f df (line x j (x j)) := by rwa [line_self]
  exact (atLine.comp_hasDerivAt (x j) (line_hasDerivAt x j (x j))).deriv

structure Chart where
  depth : ℝ
  depth_pos : 0<depth
  height : Horizontal → ℝ
  slope : Horizontal → Horizontal
  hessian : Horizontal → Matrix (Fin 2) (Fin 2) ℝ
  height_derivative : ∀ X, HasFDerivAt height (linearForm (slope X)) X
  slope_derivative : ∀ X i, HasFDerivAt (fun Y => slope Y i) (linearForm (hessian X i)) X

def r (g : Chart) (x : Point) : ℝ := 1+x 2/g.depth
def jacobian (g : Chart) (x : Point) : ℝ := 1+g.height (horizontal x)/g.depth

def phi (g : Chart) (x : Point) : Point :=
  point (horizontal x) (x 2+r g x*g.height (horizontal x))

def psi (g : Chart) (p : Point) : Point :=
  point (horizontal p) ((p 2-g.height (horizontal p))/jacobian g p)

def A (g : Chart) (x : Point) : Tensor :=
  !![1,0,0; 0,1,0;
    r g x*g.slope (horizontal x) 0,r g x*g.slope (horizontal x) 1,jacobian g x]

def inverseA (g : Chart) (x : Point) : Tensor :=
  !![1,0,0; 0,1,0;
    -r g x*g.slope (horizontal x) 0/jacobian g x,
    -r g x*g.slope (horizontal x) 1/jacobian g x,1/jacobian g x]

def normal (g : Chart) (X : Horizontal) : Point := ![-g.slope X 0,-g.slope X 1,1]

theorem phi_horizontal (g : Chart) (x : Point) : horizontal (phi g x)=horizontal x :=
  horizontal_point _ _

theorem psi_horizontal (g : Chart) (p : Point) : horizontal (psi g p)=horizontal p :=
  horizontal_point _ _

theorem jacobian_phi (g : Chart) (x : Point) : jacobian g (phi g x)=jacobian g x := by
  simp only [jacobian,phi_horizontal]

theorem jacobian_psi (g : Chart) (p : Point) : jacobian g (psi g p)=jacobian g p := by
  simp only [jacobian,psi_horizontal]

theorem psi_phi (g : Chart) (x : Point) (hj : jacobian g x≠0) : psi g (phi g x)=x := by
  rw [psi,phi_horizontal,jacobian_phi]
  have vertical : ((phi g x) 2-g.height (horizontal x))/jacobian g x=x 2 := by
    change (x 2+r g x*g.height (horizontal x)-g.height (horizontal x))/jacobian g x=x 2
    have numerator : x 2+r g x*g.height (horizontal x)-g.height (horizontal x)=
        x 2*jacobian g x := by dsimp [r,jacobian]; ring
    rw [numerator]
    exact mul_div_cancel_right₀ _ hj
  rw [vertical,point_eta]

theorem phi_psi (g : Chart) (p : Point) (hj : jacobian g p≠0) : phi g (psi g p)=p := by
  rw [phi,psi_horizontal]
  have vertical : (psi g p) 2+r g (psi g p)*g.height (horizontal p)=p 2 := by
    change (p 2-g.height (horizontal p))/jacobian g p+
      (1+((p 2-g.height (horizontal p))/jacobian g p)/g.depth)*g.height (horizontal p)=p 2
    calc
      _ = ((p 2-g.height (horizontal p))/jacobian g p)*jacobian g p+
          g.height (horizontal p) := by dsimp [jacobian]; ring
      _ = p 2 := by rw [div_mul_cancel₀ _ hj]; ring
  rw [vertical,point_eta]

theorem A_det (g : Chart) (x : Point) : (A g x).det=jacobian g x := by
  simp [A,Matrix.det_fin_three]

theorem A_inverseA (g : Chart) (x : Point) (hj : jacobian g x≠0) :
    A g x*inverseA g x=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A,inverseA,Matrix.mul_apply,Fin.sum_univ_succ,hj]
  all_goals field_simp [hj]
  all_goals ring

end
end Navier.Semantics.FreeSurfaceGraphStressChart
