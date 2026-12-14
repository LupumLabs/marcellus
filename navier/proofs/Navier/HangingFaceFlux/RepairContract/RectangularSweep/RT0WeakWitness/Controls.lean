import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0BudgetWitness
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness.Soundness

/-! Controls for the weak witness, each stated on the physical fields. -/

open MeasureTheory InnerProductSpace

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness

open FiniteComparison (dualLower minimumError)
open FrozenTrace (Square)
open OldOptimum (Faces)
open Reflection (V square)
open RT0BudgetGeometry (faceField faceField_norm_sq faceField_inner_witness form)
open RT0Weak (weakKernel)

noncomputable section

/-! ### The frozen witness is the special case constant in y -/

/-- Nodal values `0, 1/8, 1/2, 3/4, 1, 19/16, 5/4` by x-index, constant in y. -/
def frozenNodes (i : Fin 7) (_ : Fin 5) : ℝ := ![0, 1/8, 1/2, 3/4, 1, 19/16, 5/4] i

private theorem frozen_piece (t : ℝ) (a : Fin 3) (b : Fin 2) (z : ℂ) :
    rectGrad (xLo a) (yLo b) (xWidth a) (1/2) (block (fun i j => t * frozenNodes i j) a b) z =
      t • (RT0BudgetWitness.faces (cellOf a b)).onSquare (square (cellOf a b)) z := by
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [rectGrad, block, frozenNodes, xIdx, quad, lin, d0, d1, xLo, xWidth, yLo,
      RT0BudgetWitness.faces, cellOf, square, Faces.onSquare, Faces.parent,
      PhysicalRT0.ParentRT0.eval] <;>
    ring

private theorem frozen_pointwise (t : ℝ) (i : Cell) {z : ℂ} (hz : z ∈ (square i).cell) :
    witnessGrad (fun i j => t * frozenNodes i j) z =
      t • (RT0BudgetWitness.faces i).onSquare (square i) z := by
  have p (a : Fin 3) (b : Fin 2) (h : z ∈ piece a b) :=
    (witnessGrad_piece _ a b h).trans (frozen_piece t a b z)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · rw [cell_zero] at hz
    rcases hz with h | h
    · exact p 0 0 h
    · exact p 0 1 h
  · exact p 1 0 hz
  · exact p 2 0 hz
  · exact p 2 1 hz
  · exact p 1 1 hz

/-- With amplitude `t`, the Q2 nodes `t · (0, 1/8, 1/2, 3/4, 1, 19/16, 5/4)` constant in y give
exactly `t` times the frozen witness `x, 1, 4 − 2x`. -/
theorem frozen_decode_amplitude (t : ℝ) :
    witnessField (fun i j => t * frozenNodes i j) = t • RT0BudgetWitness.field := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  have hm : MeasurableSet (square i).cell :=
    (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable
  rw [PiLp.smul_apply]
  filter_upwards [brokenField_ae _ (witness_gradientLimit (fun i j => t * frozenNodes i j)).memLp i,
    Lp.coeFn_smul t (RT0BudgetWitness.field i),
    RT0Representation.faceField_ae i (RT0BudgetWitness.faces i), ae_restrict_mem hm]
    with z h1 h2 h3 hz
  rw [witnessField, h1, h2, Pi.smul_apply]
  change _ = t • (RT0Representation.faceField i (RT0BudgetWitness.faces i) : ℂ → ℂ) z
  rw [h3]
  exact frozen_pointwise t i hz

theorem frozen_decode : witnessField frozenNodes = RT0BudgetWitness.field := by
  simpa only [one_mul, one_smul] using frozen_decode_amplitude 1

/-! ### Control numbers on the cellwise constant field `(y_c, x_c)` -/

/-- Face words over `65536` of the field equal on each cell to its centre `(y_c, x_c)`. -/
def xyWest : Cell → ℤ := ![32768, 16384, 16384, 49152, 49152]
def xySouth : Cell → ℤ := ![32768, 81920, 114688, 114688, 81920]

def xyFaces (i : Cell) : Faces :=
  ⟨xyWest i / 65536, xyWest i / 65536, xySouth i / 65536, xySouth i / 65536⟩

/-- The frozen nodes at amplitude `40960 / 65536`, as words. -/
def frozenWords (i : Fin 7) (_ : Fin 5) : ℤ := ![0, 5120, 20480, 30720, 40960, 48640, 51200] i

theorem frozenWords_eq : (fun i j => (frozenWords i j : ℝ) / 65536) =
    fun i j => (40960 / 65536 : ℝ) * frozenNodes i j := by
  funext i j
  fin_cases i <;> norm_num [frozenWords, frozenNodes]

/-- The frozen words decode to the frozen witness at amplitude `40960 / 65536` and score
`15 · 20132659200` over `180 · 65536²` on this field, that is `20132659200` over
`12 · 65536²`. The squared mismatch is `161061273600` over `12 · 65536²`. -/
theorem frozen_xy_control :
    scoreForm xyWest xyWest xySouth xySouth frozenWords = 15 * 20132659200 ∧
    dualLower (faceField xyFaces) (witnessField fun i j => (frozenWords i j : ℝ) / 65536) =
      15 * 20132659200 / (180 * 65536 ^ 2) ∧
    (witnessField fun i j => (frozenWords i j : ℝ) / 65536) =
      (40960 / 65536 : ℝ) • RT0BudgetWitness.field ∧
    ‖faceField xyFaces‖ ^ 2 = 161061273600 / (12 * 65536 ^ 2) := by
  have hs : scoreForm xyWest xyWest xySouth xySouth frozenWords = 15 * 20132659200 := by
    simp only [scoreForm, loadForm, energyForm, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [cross, rowMeans, colMeans, block, km, mk, mass, d0, d1, xWeight, yWeight,
      southEnd, northEnd, cellOf, xIdx, frozenWords, xyWest, xySouth]
  refine ⟨hs, ?_, by rw [frozenWords_eq, frozen_decode_amplitude], ?_⟩
  · rw [show xyFaces = fun i => (⟨xyWest i / 65536, xyWest i / 65536, xySouth i / 65536,
        xySouth i / 65536⟩ : Faces) from rfl, witness_dual_words, hs]
    norm_num
  · rw [faceField_norm_sq]
    simp [form, xyFaces, xyWest, xySouth]
    norm_num

/-! ### Conformity by construction: a tent mismatch with zero weak optimum -/

/-- Face values of the tent: zero on the coarse cell and circulating on the fine cells. -/
def tentFaces : Cell → Faces :=
  ![⟨0, 0, 0, 0⟩, ⟨0, 2, 0, -2⟩, ⟨2, 0, 0, 2⟩, ⟨-2, 0, 2, 0⟩, ⟨0, -2, -2, 0⟩]

private theorem sum_cells (f : Cell → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The tent field has zero weak divergence and exterior normal trace. -/
theorem tent_mem_weakKernel : faceField tentFaces ∈ weakKernel := by
  rw [RT0Weak.weakKernel_iff]
  intro φ hφ
  rw [PiLp.inner_apply, sum_cells]
  simp only [faceField, PiLp.toLp_apply, RT0Weak.cell_green]
  rw [show (2 : Cell) = ⟨2, by decide⟩ from rfl, show (3 : Cell) = ⟨3, by decide⟩ from rfl,
    show (4 : Cell) = ⟨4, by decide⟩ from rfl]
  norm_num [tentFaces, square, Square.right, Square.top, Faces.net]
  ring

/-- The load numerator vanishes on the tent words for every nodal array, in any
commutative ring. -/
theorem tent_loadForm_zero {R : Type*} [CommRing R] (c : Fin 7 → Fin 5 → R) :
    loadForm ![0, 0, 2, -2, 0] ![0, 2, 0, 0, -2] ![0, 0, 0, 2, -2] ![0, -2, 2, 0, 0] c = 0 := by
  simp only [loadForm, Fin.sum_univ_three, Fin.sum_univ_two, cross, rowMeans, colMeans, block,
    southEnd, northEnd, show cellOf 0 0 = 0 from rfl, show cellOf 0 1 = 0 from rfl,
    show cellOf 1 0 = 1 from rfl, show cellOf 2 0 = 2 from rfl, show cellOf 2 1 = 3 from rfl,
    show cellOf 1 1 = 4 from rfl]
  simp [xIdx, yIdx]
  ring

/-- A mismatch equal to the tent has zero weak optimum, zero load against every witness by
the load formula, and hence a nonpositive score for every witness. -/
theorem tent_control (a q : Broken V) (h : q - a = faceField tentFaces) :
    minimumError weakKernel a q = 0 ∧
      ∀ c, inner ℝ (q - a) (witnessField c) = 0 ∧ dualLower (q - a) (witnessField c) ≤ 0 := by
  refine ⟨(FiniteComparison.minimumError_eq_zero_iff weakKernel).mpr
    (h ▸ tent_mem_weakKernel), fun c => ?_⟩
  have hl : inner ℝ (q - a) (witnessField c) = 0 := by
    rw [h, witness_inner_eq]
    have h0 := tent_loadForm_zero c
    have e : load tentFaces c =
        loadForm ![0, 0, 2, -2, 0] ![0, 2, 0, 0, -2] ![0, 0, 0, 2, -2] ![0, -2, 2, 0, 0] c := by
      unfold load
      congr 1 <;> funext i <;> fin_cases i <;> rfl
    rw [e, h0, zero_div]
  refine ⟨hl, ?_⟩
  rw [dualLower, hl]
  nlinarith [sq_nonneg ‖witnessField c‖]

/-! ### A vertical mismatch that the frozen witness cannot certify -/

/-- The uniform vertical field `(0, 1)` on every cell. -/
def verticalFaces (_ : Cell) : Faces := ⟨0, 0, 1, 1⟩

/-- Nodal values of the scalar `y`. -/
def yNodes (_ : Fin 7) (j : Fin 5) : ℝ := (j : ℝ) / 4

/-- The witness `y` scores exactly the squared mismatch `2`, so squared factor `1` passes,
while every amplitude of the frozen witness scores at most zero. -/
theorem vertical_control :
    dualLower (faceField verticalFaces) (witnessField yNodes) = ‖faceField verticalFaces‖ ^ 2 ∧
      ‖faceField verticalFaces‖ ^ 2 = 2 ∧
      ∀ t : ℝ, dualLower (faceField verticalFaces) (t • RT0BudgetWitness.field) ≤ 0 := by
  have hn : ‖faceField verticalFaces‖ ^ 2 = 2 := by
    rw [faceField_norm_sq]
    norm_num [form, verticalFaces]
  refine ⟨?_, hn, fun t => ?_⟩
  · rw [hn, witness_dual_eq]
    simp only [scoreForm, loadForm, energyForm, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [cross, rowMeans, colMeans, block, km, mk, mass, d0, d1, xWeight, yWeight,
      southEnd, northEnd, yIdx, yNodes, verticalFaces]
    norm_num
  · have hi : inner ℝ (faceField verticalFaces) RT0BudgetWitness.field = 0 := by
      change inner ℝ _ (faceField RT0BudgetWitness.faces) = 0
      rw [RT0BudgetWitness.faces, faceField_inner_witness]
      norm_num [verticalFaces]
    rw [dualLower, real_inner_smul_right, hi]
    nlinarith [sq_nonneg ‖t • RT0BudgetWitness.field‖]

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness
