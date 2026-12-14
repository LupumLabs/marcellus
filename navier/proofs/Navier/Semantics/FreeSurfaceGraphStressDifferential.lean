import Navier.Semantics.FreeSurfaceGraphStressChart

/-! Actual coordinate-line derivatives of the graph map and its inverse,
followed by the chain rule for a pulled scalar. These are pointwise smooth
calculus statements, not assumed transformed differential operators. -/
namespace Navier.Semantics.FreeSurfaceGraphStressDifferential
open FreeSurfaceGraphStressChart
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
noncomputable section

local instance realGroup : AddCommGroup ℝ :=
  (inferInstance : NontriviallyNormedField ℝ).toNormedField.toNormedCommRing.toAddCommGroup

def slope3 (g : Chart) (x : Point) : Point :=
  ![g.slope (horizontal x) 0,g.slope (horizontal x) 1,0]

theorem line_component_hasDerivAt (x : Point) (j i : Fin 3) (t : ℝ) :
    HasDerivAt (fun u => line x j u i) (basis j i) t := by
  exact (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt x j t)

theorem line_horizontal_hasDerivAt (x : Point) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun u => horizontal (line x j u)) (horizontal (basis j)) t :=
  horizontal.hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt x j t)

theorem height_line_hasDerivAt (g : Chart) (x : Point) (j : Fin 3) :
    HasDerivAt (fun u => g.height (horizontal (line x j u))) (slope3 g x j) (x j) := by
  have heightAt : HasFDerivAt g.height (linearForm (g.slope (horizontal x)))
      (horizontal (line x j (x j))) := by
    rw [line_self]
    exact g.height_derivative _
  have composed := heightAt.comp_hasDerivAt (x j) (line_horizontal_hasDerivAt x j (x j))
  have coefficient : linearForm (g.slope (horizontal x)) (horizontal (basis j))=slope3 g x j := by
    fin_cases j <;> simp [linearForm_apply,horizontal_apply,basis,slope3,Fin.sum_univ_succ]
  simpa only [Function.comp_def,coefficient] using composed

theorem jacobian_line_hasDerivAt (g : Chart) (x : Point) (j : Fin 3) :
    HasDerivAt (fun u => jacobian g (line x j u)) (slope3 g x j/g.depth) (x j) := by
  exact ((height_line_hasDerivAt g x j).div_const g.depth).const_add 1

theorem r_line_hasDerivAt (g : Chart) (x : Point) (j : Fin 3) :
    HasDerivAt (fun u => r g (line x j u)) (basis j 2/g.depth) (x j) := by
  exact ((line_component_hasDerivAt x j 2 (x j)).div_const g.depth).const_add 1

theorem phi_line_hasDerivAt (g : Chart) (x : Point) (j : Fin 3) :
    HasDerivAt (fun u => phi g (line x j u)) (fun i => A g x i j) (x j) := by
  apply (coordinates_hasDerivAt _ _ _).mpr
  intro i
  fin_cases i
  · have base := line_component_hasDerivAt x j 0 (x j)
    fin_cases j <;> simpa [phi,point,A,basis,horizontal_apply] using base
  · have base := line_component_hasDerivAt x j 1 (x j)
    fin_cases j <;> simpa [phi,point,A,basis,horizontal_apply] using base
  · have vertical := (line_component_hasDerivAt x j 2 (x j)).add
      ((r_line_hasDerivAt g x j).mul (height_line_hasDerivAt g x j))
    have coefficient : basis j 2+((basis j 2/g.depth)*g.height (horizontal x)+
        r g x*slope3 g x j)=A g x 2 j := by
      fin_cases j <;> simp [basis,slope3,A,jacobian]
      ring
    change HasDerivAt (fun u => line x j u 2+r g (line x j u)*
      g.height (horizontal (line x j u))) (A g x 2 j) (x j)
    simpa only [line_self,coefficient] using! vertical

theorem chart_derivative (g : Chart) (x : Point) (i j : Fin 3) :
    coordinatePartial (fun y => phi g y i) j x=A g x i j := by
  exact (((coordinates_hasDerivAt _ _ _).mp (phi_line_hasDerivAt g x j)) i).deriv

theorem psi_line_hasDerivAt (g : Chart) (x : Point) (j : Fin 3)
    (hj : jacobian g x≠0) :
    HasDerivAt (fun u => psi g (line (phi g x) j u)) (fun i => inverseA g x i j)
      ((phi g x) j) := by
  apply (coordinates_hasDerivAt _ _ _).mpr
  intro i
  fin_cases i
  · have base := line_component_hasDerivAt (phi g x) j 0 ((phi g x) j)
    fin_cases j <;> simpa [psi,point,inverseA,basis,horizontal_apply] using base
  · have base := line_component_hasDerivAt (phi g x) j 1 ((phi g x) j)
    fin_cases j <;> simpa [psi,point,inverseA,basis,horizontal_apply] using base
  · have denominator : jacobian g (line (phi g x) j ((phi g x) j))≠0 := by
      simpa only [line_self,jacobian_phi] using hj
    have vertical := ((line_component_hasDerivAt (phi g x) j 2 ((phi g x) j)).sub
      (height_line_hasDerivAt g (phi g x) j)).div
      (jacobian_line_hasDerivAt g (phi g x) j) denominator
    have coefficient :
        ((basis j 2-slope3 g (phi g x) j)*jacobian g x-
          ((phi g x) 2-g.height (horizontal x))*(slope3 g (phi g x) j/g.depth))/
            (jacobian g x)^2=inverseA g x 2 j := by
      have numerator : (phi g x) 2-g.height (horizontal x)=x 2*jacobian g x := by
        dsimp [phi,point,r,jacobian]
        ring
      rw [numerator]
      fin_cases j <;> simp [slope3,phi_horizontal,inverseA,basis]
      all_goals try dsimp [r]
      all_goals field_simp [hj,ne_of_gt g.depth_pos]
      all_goals ring
    change HasDerivAt (fun u => (line (phi g x) j u 2-
      g.height (horizontal (line (phi g x) j u)))/jacobian g (line (phi g x) j u))
      (inverseA g x 2 j) ((phi g x) j)
    simpa only [Pi.sub_apply,line_self,jacobian_phi,phi_horizontal,coefficient] using! vertical

def fromReference (g : Chart) (f : Point → ℝ) (p : Point) : ℝ := f (psi g p)

theorem basis_decomposition (v : Point) : v=∑ j, v j • basis j := by
  funext i
  fin_cases i <;> simp [basis]

theorem pullback_coordinatePartial (g : Chart) (f : Point → ℝ)
    (df : Point →L[ℝ] ℝ) (x : Point) (hf : HasFDerivAt f df x)
    (hj : jacobian g x≠0) (j : Fin 3) :
    coordinatePartial (fromReference g f) j (phi g x)=
      ∑ k, inverseA g x k j*coordinatePartial f k x := by
  have hf' : HasFDerivAt f df (psi g (line (phi g x) j ((phi g x) j))) := by
    rwa [line_self,psi_phi g x hj]
  have along := hf'.comp_hasDerivAt ((phi g x) j) (psi_line_hasDerivAt g x j hj)
  have derivative : coordinatePartial (fromReference g f) j (phi g x)=
      df (fun i => inverseA g x i j) := by
    simpa only [coordinatePartial,fromReference,Function.comp_def] using! along.deriv
  rw [derivative,basis_decomposition (fun i => inverseA g x i j)]
  simp only [map_sum,map_smul,smul_eq_mul]
  congr 1
  funext k
  rw [coordinatePartial_eq f df x hf]

theorem pullback_line_hasDerivAt (g : Chart) (f : Point → ℝ)
    (df : Point →L[ℝ] ℝ) (x : Point) (hf : HasFDerivAt f df x)
    (hj : jacobian g x≠0) (j : Fin 3) :
    HasDerivAt (fun u => fromReference g f (line (phi g x) j u))
      (∑ k, inverseA g x k j*coordinatePartial f k x) ((phi g x) j) := by
  have hf' : HasFDerivAt f df (psi g (line (phi g x) j ((phi g x) j))) := by
    rwa [line_self,psi_phi g x hj]
  have along := hf'.comp_hasDerivAt ((phi g x) j) (psi_line_hasDerivAt g x j hj)
  have coefficient : df (fun i => inverseA g x i j)=
      ∑ k, inverseA g x k j*coordinatePartial f k x := by
    rw [basis_decomposition (fun i => inverseA g x i j)]
    simp only [map_sum,map_smul,smul_eq_mul]
    congr 1
    funext k
    rw [coordinatePartial_eq f df x hf]
  simpa only [fromReference,Function.comp_def,coefficient] using! along

theorem horizontal_line_vertical (p : Point) (u : ℝ) :
    horizontal (line p 2 u)=horizontal p := by
  funext i
  fin_cases i <;> simp [horizontal_apply,line]

theorem inverse_depth_line_hasDerivAt (g : Chart) (x : Point)
    (hj : jacobian g x≠0) :
    HasDerivAt (fun u => r g (psi g (line (phi g x) 2 u)))
      (1/(jacobian g x*g.depth)) ((phi g x) 2) := by
  have component := (ContinuousLinearMap.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt
    ((phi g x) 2) (psi_line_hasDerivAt g x 2 hj)
  have radial := (component.div_const g.depth).const_add 1
  simpa [r,inverseA,div_mul_eq_div_mul_one_div] using! radial

end
end Navier.Semantics.FreeSurfaceGraphStressDifferential
