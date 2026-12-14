import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0.Layouts
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0.Physical

/-! The two exact-data projections minimize the full physical L² change.
The zero-data fibers are subspaces, so their least-change maps are ordinary
orthogonal projections when the input is in this same data fiber. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0

noncomputable section

private def gridLinear : Nodes →ₗ[ℝ] Grid where
  toFun := grid
  map_add' v w := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [grid]
  map_smul' t v := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [grid]

private def curlLinear : Grid →ₗ[ℝ] Edges where
  toFun := curlGrid
  map_add' g h := by
    apply Prod.ext <;> funext i j <;> simp [curlGrid] <;> ring
  map_smul' t g := by
    apply Prod.ext <;> funext i j <;> simp [curlGrid] <;> ring

private def rightLinear : Coordinates →ₗ[ℝ] Nodes where
  toFun := rightNodes
  map_add' t u := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [rightNodes] <;> ring
  map_smul' c t := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [rightNodes] <;> ring

private def unturnLinear : Nodes →ₗ[ℝ] Nodes where
  toFun := unturnNodes
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def layoutLinear : Layout → Coordinates →ₗ[ℝ] Nodes
  | .right => rightLinear
  | .bottom => unturnLinear.comp rightLinear

def fieldMap (l : Layout) : Coordinates →ₗ[ℝ] Physical :=
  realize.comp (curlLinear.comp (gridLinear.comp (layoutLinear l)))

theorem fieldMap_apply (l : Layout) (t : Coordinates) :
    fieldMap l t = realize (curl (layoutNodes l t)) := by cases l <;> rfl

def oldSpace (l : Layout) : Submodule ℝ Physical := (fieldMap l).range

instance (l : Layout) : FiniteDimensional ℝ (oldSpace l) := LinearMap.finiteDimensional_range _

theorem mem_oldSpace_iff (l : Layout) (q : Edges) :
    realize q ∈ oldSpace l ↔ retained q = 0 ∧ Fits l q := by
  rw [exact_fiber]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,realize_injective ((fieldMap_apply l t).symm.trans ht)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,fieldMap_apply l t⟩

/-- Physical L² least change on the complete exact zero-data fiber of the named mesh. -/
def project (l : Layout) : Physical →L[ℝ] Physical := (oldSpace l).starProjection

/-- The output has the prescribed data and old conformity. Every other old field
with those data incurs the additional squared physical distance to the output. -/
theorem project_exact_minimum (l : Layout) (x : Physical) :
    (∃ q, retained q = 0 ∧ Fits l q ∧ realize q = project l x) ∧
    ∀ q, retained q = 0 → Fits l q →
      ‖x - realize q‖ ^ 2 = ‖x - project l x‖ ^ 2 + ‖project l x - realize q‖ ^ 2 := by
  constructor
  · obtain ⟨t,ht⟩ := (oldSpace l).starProjection_apply_mem x
    have h := (exact_fiber l _).mpr ⟨t,rfl⟩
    exact ⟨_,h.1,h.2,(fieldMap_apply l t).symm.trans ht⟩
  · intro q hd hf
    have hm := (mem_oldSpace_iff l q).mpr ⟨hd,hf⟩
    have e := feasible_error_sq (oldSpace l) (a := 0) (q := x) (t := realize q) (by simpa using hm)
    simpa only [minimumError,affineMinimizer,sub_zero,zero_add,project] using e

/-- The physical field corresponding to the overlay nodal hat at `(1,1/2)`. -/
def sourceNodes : Nodes := ![0,![1,0,0],0]

def sourceField : Physical := realize (curl sourceNodes)

theorem source_bottom : project .bottom sourceField = sourceField := by
  apply (oldSpace .bottom).starProjection_eq_self_iff.mpr
  refine ⟨![0,0,0,1],?_⟩
  rw [fieldMap_apply]
  congr 2
  funext i j
  have a : (0:ℝ)/4 = 0 := by norm_num
  have b : (0:ℝ)/2 = 0 := by norm_num
  have c : (0:ℝ)/4 + 0 = 0 := by norm_num
  have d : (0:ℝ)/2 + 1 = 1 := by norm_num
  fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c | exact d | rfl

private abbrev Column := ℝ × ℝ × ℝ

private def column (v : Nodes) (i : Fin 3) : Column := (v i 0,v i 1,v i 2)

private def corners (sw se nw ne : ℝ) : OldOptimum.Faces :=
  ⟨2*(nw-sw),2*(ne-se),-2*(se-sw),-2*(ne-nw)⟩

private def cellTerm (a b c d A B C D : ℝ) : ℝ :=
  (1/4)*cellPair (corners a b c d) (corners A B C D)

/-- Four adjacent half-unit cells, between two columns of the zero-boundary nodal grid. -/
private def strip (a b A B : Column) : ℝ :=
  cellTerm 0 0 a.1 b.1 0 0 A.1 B.1 +
  cellTerm a.1 b.1 a.2.1 b.2.1 A.1 B.1 A.2.1 B.2.1 +
  cellTerm a.2.1 b.2.1 a.2.2 b.2.2 A.2.1 B.2.1 A.2.2 B.2.2 +
  cellTerm a.2.2 b.2.2 0 0 A.2.2 B.2.2 0 0

private def strips (a b c A B C : Column) : ℝ :=
  strip 0 a 0 A + strip a b A B + strip b c B C + strip c 0 C 0

private theorem assemble (v w : Nodes) :
    inner ℝ (realize (curl v)) (realize (curl w)) =
      strips (column v 0) (column v 1) (column v 2) (column w 0) (column w 1) (column w 2) := by
  rw [physical_pairing,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  rfl

private def leftColumn (t : Coordinates) : Column := (t 0/4,t 0/2,t 0/4)
private def centerColumn (t : Coordinates) : Column := (t 0/2,t 0,t 0/2)
private def rightColumn (t : Coordinates) : Column := (t 0/4+t 1,t 0/2+t 3,t 0/4+t 2)

/-- The four rows of the geometric Gram matrix, paired with arbitrary right-mesh coordinates. -/
theorem right_gram (t u : Coordinates) :
    6 * inner ℝ (fieldMap .right t) (fieldMap .right u) =
      (16*t 0+3*t 3)*u 0 + (16*t 1-2*t 3)*u 1 + (16*t 2-2*t 3)*u 2 +
      (3*t 0-2*t 1-2*t 2+16*t 3)*u 3 := by
  rw [fieldMap_apply,fieldMap_apply,assemble]
  change 6 * strips (leftColumn t) (centerColumn t) (rightColumn t)
    (leftColumn u) (centerColumn u) (rightColumn u) = _
  dsimp only [strips,strip,cellTerm,corners,cellPair,leftColumn,centerColumn,rightColumn,
    Prod.fst_zero,Prod.snd_zero]
  ring

/-- Direct physical pairings of the input hat with the four right-mesh fields. -/
theorem source_load (u : Coordinates) :
    6 * inner ℝ sourceField (fieldMap .right u) = 3*u 0 - 2*u 1 - 2*u 3 := by
  rw [sourceField,fieldMap_apply,assemble]
  change 6 * strips 0 (1,0,0) 0 (leftColumn u) (centerColumn u) (rightColumn u) = _
  dsimp only [strips,strip,cellTerm,corners,cellPair,leftColumn,centerColumn,rightColumn,
    Prod.fst_zero,Prod.snd_zero]
  ring

def NormalEquations (t : Coordinates) : Prop :=
  16*t 0 + 3*t 3 = 3 ∧ 16*t 1 - 2*t 3 = -2 ∧ 16*t 2 - 2*t 3 = 0 ∧
    3*t 0 - 2*t 1 - 2*t 2 + 16*t 3 = -2

/-- The four normal equations are necessary and sufficient for the physical minimizer. -/
theorem right_projection_iff (t : Coordinates) :
    project .right sourceField = fieldMap .right t ↔ NormalEquations t := by
  constructor
  · intro h
    have test (u : Coordinates) : inner ℝ (sourceField - fieldMap .right t) (fieldMap .right u) = 0 := by
      rw [← h]
      exact (oldSpace .right).starProjection_inner_eq_zero _ _ ⟨u,rfl⟩
    have eqn (u : Coordinates) :
        (16*t 0+3*t 3)*u 0 + (16*t 1-2*t 3)*u 1 + (16*t 2-2*t 3)*u 2 +
          (3*t 0-2*t 1-2*t 2+16*t 3)*u 3 = 3*u 0 - 2*u 1 - 2*u 3 := by
      have ht := test u
      rw [inner_sub_left] at ht
      linarith only [ht,right_gram t u,source_load u]
    exact ⟨by simpa using eqn ![1,0,0,0], by simpa using eqn ![0,1,0,0],
      by simpa using eqn ![0,0,1,0], by simpa using eqn ![0,0,0,1]⟩
  · rintro ⟨h0,h1,h2,h3⟩
    apply (oldSpace .right).eq_starProjection_of_mem_of_inner_eq_zero ⟨t,rfl⟩
    rintro _ ⟨u,rfl⟩
    rw [inner_sub_left]
    have h := right_gram t u
    rw [h0,h1,h2,h3] at h
    linarith only [h,source_load u]

def solution : Coordinates := ![213/956,-71/478,-45/1912,-45/239]

theorem normalEquations_iff (t : Coordinates) : NormalEquations t ↔ t = solution := by
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    funext i
    fin_cases i <;> dsimp [solution] <;> linarith only [h0,h1,h2,h3]
  · rintro rfl
    have a : solution 0 = 213/956 := rfl
    have b : solution 1 = -71/478 := rfl
    have c : solution 2 = -45/1912 := rfl
    have d : solution 3 = -45/239 := rfl
    norm_num [NormalEquations,a,b,c,d]

theorem right_projection : project .right sourceField = fieldMap .right solution :=
  (right_projection_iff _).mpr ((normalEquations_iff _).mpr rfl)

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0
