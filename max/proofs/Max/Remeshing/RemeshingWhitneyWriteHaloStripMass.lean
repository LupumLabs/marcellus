import Max.Remeshing.RemeshingWhitneyWriteHaloStripGeometry
import Max.Generated.WhitneyWriteHaloControlsSource

/-! The tensor-weighted Whitney mass in the full signed coordinates of both capped strip meshes. -/

namespace Max.RemeshingWhitneyWriteHaloStrip

open Matrix
open RemeshingWhitneyControls (Mat realMat realVec)
open WhitneyWriteHaloControlsGeometry (Tensor cellMass triangleDet whitneyQ barycentric affineMass)

set_option autoImplicit false

def material : Shape → Tensor
  | .lowerOne => !![3,7;7,17]
  | .lowerTwo => !![33,-4;-4,1]
  | .upperOne => !![102,10;10,2]
  | .upperTwo => !![10,17;17,59/2]
  | .leftLower => !![62/29,97/29;97/29,311/58]
  | .leftUpper => !![62/29,-97/29;-97/29,311/58]
  | .rightLower => !![9/2,-13/2;-13/2,19/2]
  | .rightUpper => !![9/2,13/2;13/2,19/2]
  | .rightMiddle => !![8,0;0,1]
  | .source | .childTop | .childBottom => !![2,0;0,2]

/-- Cartesian tensor moments on the three cyclically oriented local Whitney edges. -/
def gram (s : Shape) : Mat 3 3 :=
  of fun k l => cellMass (corners s) id (material s) (k,next k) (l,next l)

theorem shape_determinants (s : Shape) : triangleDet (corners s) =
    if s = .childTop ∨ s = .childBottom then 1/2 else 1 := by
  cases s <;> decide +kernel

private theorem det_translate (v : Fin 3 → PointQ) (o : PointQ) :
    triangleDet (fun i => o + v i) = triangleDet v := by
  simp [triangleDet]

private theorem gradient_translate (v : Fin 3 → PointQ) (o : PointQ) (i : Fin 3) :
    WhitneyWriteHaloControlsGeometry.gradient (fun j => o + v j) i = WhitneyWriteHaloControlsGeometry.gradient v i := by
  simp [WhitneyWriteHaloControlsGeometry.gradient, det_translate]

private theorem whitney_translate (v : Fin 3 → PointQ) (o x : PointQ) (k : Fin 3) :
    whitneyQ (fun j => o + v j) id (k,next k) (o+x) = whitneyQ v id (k,next k) x := by
  simp [whitneyQ, barycentric, gradient_translate]

private theorem cellMass_translate (v : Fin 3 → PointQ) (o : PointQ) (E : Tensor) (k l : Fin 3) :
    cellMass (fun j => o + v j) id E (k,next k) (l,next l) =
      cellMass v id E (k,next k) (l,next l) := by
  simp [cellMass, affineMass, det_translate, whitney_translate]

variable {n : ℕ}

theorem coarse_cellMass (c : Cell n) (k l : Fin 3) :
    cellMass (fun j => point (coarseVertices c j)) id (material (coarseShape c)) (k,next k) (l,next l) =
      gram (coarseShape c) k l := by
  simp only [coarse_corners, cellMass_translate]
  rfl

theorem fine_cellMass (c : FineCell n) (k l : Fin 3) :
    cellMass (fun j => point (fineVertices c j)) id (material (fineShape c)) (k,next k) (l,next l) =
      gram (fineShape c) k l := by
  simp only [fine_corners, cellMass_translate]
  rfl

noncomputable section

def localForm (s : Shape) : LinearMap.BilinForm ℝ (Fin 3 → ℝ) := (realMat (gram s)).toBilin'

def gather {E : Type*} (d : Fin 3 → E × Bool) : (E → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi fun k => if (d k).2 then LinearMap.proj (d k).1 else -LinearMap.proj (d k).1

theorem gather_apply {E : Type*} (d : Fin 3 → E × Bool) (x : E → ℝ) (k : Fin 3) :
    gather d x k = signed x (d k) := by
  by_cases h : (d k).2 <;> simp [gather, signed, h]

def coarseMass (n : ℕ) : LinearMap.BilinForm ℝ (Coarse n) :=
  ∑ c : Cell n, (localForm (coarseShape c)).compl₁₂ (gather (coarseIncidence c)) (gather (coarseIncidence c))

def fineMass (n : ℕ) : LinearMap.BilinForm ℝ (Fine n) :=
  ∑ c : FineCell n, (localForm (fineShape c)).compl₁₂ (gather (fineIncidence c)) (gather (fineIncidence c))

theorem coarseMass_apply (x y : Coarse n) : coarseMass n x y =
    ∑ c, localForm (coarseShape c) (coarseLocal x c) (coarseLocal y c) := by
  simp only [coarseMass, LinearMap.sum_apply, LinearMap.compl₁₂_apply]
  congr 1
  funext c
  have eq (w : Coarse n) : gather (coarseIncidence c) w = coarseLocal w c := funext (gather_apply _ _)
  rw [eq, eq]

theorem fineMass_apply (x y : Fine n) : fineMass n x y =
    ∑ c, localForm (fineShape c) (fineLocal x c) (fineLocal y c) := by
  simp only [fineMass, LinearMap.sum_apply, LinearMap.compl₁₂_apply]
  congr 1
  funext c
  have eq (w : Fine n) : gather (fineIncidence c) w = fineLocal w c := funext (gather_apply _ _)
  rw [eq, eq]

/-- Rational certification of both strict uniform material bounds using the two leading minors. -/
theorem material_minors (s : Shape) :
    let A := material s - (1/28 : ℚ) • (1 : Mat 2 2)
    let B := (104 : ℚ) • (1 : Mat 2 2) - material s
    A 0 1 = A 1 0 ∧ 0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 ∧
      B 0 1 = B 1 0 ∧ 0 < B 0 0 ∧ 0 < B 0 0 * B 1 1 - B 0 1 ^ 2 := by
  cases s <;> decide +kernel

end
end Max.RemeshingWhitneyWriteHaloStrip
