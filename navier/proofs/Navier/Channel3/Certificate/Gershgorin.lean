import Navier.Channel3.Certificate.StrainMatrix

/-! One-sided counted strain witnesses. Diagonal contributions keep signs. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate

open FaceTable CenteredSelectors CenteredFlux CenteredTransport
noncomputable section

def offPart (grid : ChannelLayout3) (matrix : Coefficients grid) (row column : Faces grid) : ℝ :=
  if row = column then 0 else matrix row column

def offMass (grid : ChannelLayout3) (matrix : Coefficients grid) (row : Faces grid) : ℝ :=
  ∑ column, |offPart grid matrix row column|

def rowPenalty (grid : ChannelLayout3) (matrix : Coefficients grid) (row : Faces grid) : ℝ :=
  offMass grid matrix row - matrix row row

def rowGamma (grid : ChannelLayout3) (matrix : Coefficients grid) : ℝ≥0 :=
  Finset.univ.sup (fun row => Real.toNNReal (rowPenalty grid matrix row))

theorem penalty_le_gamma (grid : ChannelLayout3) (matrix : Coefficients grid) (row : Faces grid) :
    rowPenalty grid matrix row ≤ (rowGamma grid matrix : ℝ) := by
  apply Real.toNNReal_le_iff_le_coe.mp
  exact Finset.le_sup (f := fun index => Real.toNNReal (rowPenalty grid matrix index)) (Finset.mem_univ row)

theorem quadratic_split (grid : ChannelLayout3) (matrix : Coefficients grid) (e : Faces grid → ℝ) :
    quadratic grid matrix e = (∑ row, matrix row row * e row ^ 2) + quadratic grid (offPart grid matrix) e := by
  classical
  have entries : matrix = (fun row column => if row = column then matrix row row else 0) + offPart grid matrix := by
    funext row column
    by_cases same : row = column <;> simp [offPart, same]
  calc
    quadratic grid matrix e = quadratic grid
        ((fun row column => if row = column then matrix row row else 0) + offPart grid matrix) e :=
      congrArg (fun value => quadratic grid value e) entries
    _ = quadratic grid (fun row column => if row = column then matrix row row else 0) e +
        quadratic grid (offPart grid matrix) e := quadratic_add grid _ _ e
    _ = _ := ?_
  congr 1
  simp only [quadratic, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq, mem_univ, ite_true]
  apply sum_congr rfl
  intro row _
  ring

theorem young_lower (coefficient first second : ℝ) :
    -|coefficient| * (first ^ 2 + second ^ 2) / 2 ≤ coefficient * first * second := by
  have lower : -(first ^ 2 + second ^ 2) / 2 ≤ first * second := by nlinarith [sq_nonneg (first + second)]
  have upper : first * second ≤ (first ^ 2 + second ^ 2) / 2 := by nlinarith [sq_nonneg (first - second)]
  by_cases positive : 0 ≤ coefficient
  · rw [abs_of_nonneg positive]
    nlinarith [mul_le_mul_of_nonneg_left lower positive]
  · have negative : coefficient ≤ 0 := le_of_not_ge positive
    rw [abs_of_nonpos negative]
    nlinarith [mul_le_mul_of_nonpos_left upper negative]

theorem off_quadratic_lower (grid : ChannelLayout3) (matrix : Coefficients grid)
    (symmetric : ∀ row column, matrix row column = matrix column row) (e : Faces grid → ℝ) :
    -(∑ row, offMass grid matrix row * e row ^ 2) ≤ quadratic grid (offPart grid matrix) e := by
  classical
  have symmetric_off (row column : Faces grid) :
      offPart grid matrix row column = offPart grid matrix column row := by
    by_cases same : row = column
    · simp [offPart, same]
    · simp only [offPart, same, Ne.symm same, ↓reduceIte, symmetric row column]
  have first : (∑ row, ∑ column, |offPart grid matrix row column| * e row ^ 2) =
      ∑ row, offMass grid matrix row * e row ^ 2 := by
    simp only [offMass, sum_mul]
  have second : (∑ row, ∑ column, |offPart grid matrix row column| * e column ^ 2) =
      ∑ row, offMass grid matrix row * e row ^ 2 := by
    rw [sum_comm]
    simp only [symmetric_off, offMass, sum_mul]
  have combined : (∑ row, ∑ column, -|offPart grid matrix row column| *
      (e row ^ 2 + e column ^ 2) / 2) = -(∑ row, offMass grid matrix row * e row ^ 2) := by
    simp only [mul_add, neg_mul, add_div, sum_add_distrib, ← sum_div]
    simp only [sum_neg_distrib]
    rw [first, second]
    ring
  rw [← combined]
  apply sum_le_sum
  intro row _
  apply sum_le_sum
  intro column _
  simpa only [mul_comm (e row) (offPart grid matrix row column)] using
    young_lower (offPart grid matrix row column) (e row) (e column)

theorem quadratic_row_bound (grid : ChannelLayout3) (matrix : Coefficients grid)
    (symmetric : ∀ row column, matrix row column = matrix column row)
    (bound : ℝ≥0) (rows : ∀ row, rowPenalty grid matrix row ≤ (bound : ℝ)) (e : Faces grid → ℝ) :
    -(bound : ℝ) * (∑ row, e row ^ 2) ≤ quadratic grid matrix e := by
  have row_sum := sum_le_sum (fun row (_ : row ∈ (univ : Finset (Faces grid))) =>
    mul_le_mul_of_nonneg_right (rows row) (sq_nonneg (e row)))
  have split : (∑ row, matrix row row * e row ^ 2) - (∑ row, offMass grid matrix row * e row ^ 2) =
      -(∑ row, rowPenalty grid matrix row * e row ^ 2) := by
    simp only [rowPenalty, sub_mul, sum_sub_distrib]
    ring
  rw [← mul_sum] at row_sum
  rw [quadratic_split]
  have off := off_quadratic_lower grid matrix symmetric e
  linarith

theorem strain_lower (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ) :
    -(rowGamma grid (strainMatrix grid admitted c x) : ℝ) * (∑ face, e face ^ 2) ≤ H grid admitted c x e := by
  rw [← strain_matrix_form]
  exact quadratic_row_bound grid _ (strain_matrix_symmetric grid admitted c x) _ (penalty_le_gamma grid _) e

def streamingPenalty (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : Faces grid → ℝ) (row : Faces grid) : ℝ :=
  (∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
    offMass grid (linkMatrix grid x (selected grid admitted origin (SourceBridge.axisOf direction) true)) row) -
  strainMatrix grid admitted c x row row

def streamingGamma (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : Faces grid → ℝ) : ℝ≥0 :=
  Finset.univ.sup (fun row => Real.toNNReal (streamingPenalty grid admitted c x row))

theorem cut_matrix_off (grid : ChannelLayout3) (x : Faces grid → ℝ) (boundary : Boundary grid)
    (row column : Faces grid) (different : row ≠ column) : cutMatrix grid x boundary row column = 0 := by
  classical
  cases boundary with
  | normalCut tag face =>
    simp only [cutMatrix, unitRow]
    split_ifs with first second
    · exact False.elim (different (first.trans second.symm))
    all_goals ring
  | interior minus plus first second => rfl
  | closedWall tag => rfl

theorem off_entry_bound (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : Faces grid → ℝ) (row column : Faces grid) :
    |offPart grid (strainMatrix grid admitted c x) row column| ≤
      ∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        |offPart grid (linkMatrix grid x (selected grid admitted origin (SourceBridge.axisOf direction) true)) row column| := by
  classical
  by_cases same : row = column
  · simp [offPart, same]
  · simp only [offPart, same, ↓reduceIte, strainMatrix, cut_matrix_off grid x _ row column same,
      sum_const_zero, mul_zero, add_zero, sub_zero]
    calc
      |∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
          linkMatrix grid x (selected grid admitted origin (SourceBridge.axisOf direction) true) row column| ≤
          ∑ direction : Fin 3, |∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
            linkMatrix grid x (selected grid admitted origin (SourceBridge.axisOf direction) true) row column| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ direction : Fin 3, ∑ origin, |(c (SourceBridge.axisOf direction) : ℝ) *
          linkMatrix grid x (selected grid admitted origin (SourceBridge.axisOf direction) true) row column| :=
        sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
      _ = _ := by simp only [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]

theorem penalty_le_streaming (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : Faces grid → ℝ) (row : Faces grid) :
    rowPenalty grid (strainMatrix grid admitted c x) row ≤ streamingPenalty grid admitted c x row := by
  have bound := sum_le_sum (fun column (_ : column ∈ (univ : Finset (Faces grid))) =>
    off_entry_bound grid admitted c x row column)
  have exchange : (∑ column : Faces grid, ∑ direction : Fin 3, ∑ origin : Faces grid,
      (c (SourceBridge.axisOf direction) : ℝ) *
        |offPart grid (linkMatrix grid x (selected grid admitted origin (SourceBridge.axisOf direction) true)) row column|) =
      ∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        offMass grid (linkMatrix grid x (selected grid admitted origin (SourceBridge.axisOf direction) true)) row := by
    rw [sum_comm]
    apply sum_congr rfl
    intro direction _
    rw [sum_comm]
    simp only [offMass, mul_sum]
  rw [exchange] at bound
  exact sub_le_sub_right bound _

theorem streaming_rows (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : Faces grid → ℝ) (row : Faces grid) :
    rowPenalty grid (strainMatrix grid admitted c x) row ≤ (streamingGamma grid admitted c x : ℝ) := by
  apply (penalty_le_streaming grid admitted c x row).trans
  apply Real.toNNReal_le_iff_le_coe.mp
  exact Finset.le_sup (f := fun index => Real.toNNReal (streamingPenalty grid admitted c x index)) (Finset.mem_univ row)

theorem streaming_strain_lower (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ) :
    -(streamingGamma grid admitted c x : ℝ) * (∑ face, e face ^ 2) ≤ H grid admitted c x e := by
  rw [← strain_matrix_form]
  exact quadratic_row_bound grid _ (strain_matrix_symmetric grid admitted c x) _ (streaming_rows grid admitted c x) e

theorem weighted_streaming_lower (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (nonnegative : 0 ≤ volume) (x e : Faces grid → ℝ) :
    -volume * (streamingGamma grid admitted c x : ℝ) * (∑ face, e face ^ 2) ≤ volume * H grid admitted c x e := by
  have scaled := mul_le_mul_of_nonneg_left (streaming_strain_lower grid admitted c x e) nonnegative
  nlinarith


def linkSupport (grid : ChannelLayout3) : Boundary grid → Finset (Faces grid)
  | .interior minus plus first second => {minus, plus, first, second}
  | _ => ∅

theorem link_outside (grid : ChannelLayout3) (x : Faces grid → ℝ) (boundary : Boundary grid)
    (row column : Faces grid)
    (outside : row ∉ linkSupport grid boundary ∨ column ∉ linkSupport grid boundary) :
    linkMatrix grid x boundary row column = 0 := by
  classical
  rcases outside with missing | missing
  all_goals cases boundary <;> simp_all [linkSupport, linkMatrix, averageRow, unitRow]

theorem off_mass_local (grid : ChannelLayout3) (x : Faces grid → ℝ) (boundary : Boundary grid)
    (row : Faces grid) : offMass grid (linkMatrix grid x boundary) row =
      ∑ column ∈ linkSupport grid boundary, |offPart grid (linkMatrix grid x boundary) row column| := by
  classical
  unfold offMass
  symm
  apply Finset.sum_subset (by intro column _; exact Finset.mem_univ column)
  intro column _ missing
  have zero := link_outside grid x boundary row column (Or.inr missing)
  simp [offPart, zero]

theorem streaming_penalty_local (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : Faces grid → ℝ) (row : Faces grid) :
    streamingPenalty grid admitted c x row =
      (∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        ∑ column ∈ linkSupport grid (selected grid admitted origin (SourceBridge.axisOf direction) true),
          |offPart grid (linkMatrix grid x (selected grid admitted origin (SourceBridge.axisOf direction) true)) row column|) -
      strainMatrix grid admitted c x row row := by
  simp only [streamingPenalty, off_mass_local]

theorem uniform_link_matrix (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (first last : ℝ) (origin : Faces grid) (direction : Axis3) (forward : Bool) :
    linkMatrix grid (uniformTangential grid admitted first last) (selected grid admitted origin direction forward) = 0 := by
  cases query : selected grid admitted origin direction forward with
  | interior minus plus a b =>
    have components := selected_components grid admitted origin minus plus a b direction forward query
    funext row column
    simp only [linkMatrix, uniformTangential, Viscosity.constant, components.1, components.2.1,
      sub_self, zero_div, zero_mul, Pi.zero_apply]
  | normalCut tag face => rfl
  | closedWall tag => rfl

theorem uniform_cut_matrix (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (first last : ℝ) (origin : Faces grid) (forward : Bool) :
    cutMatrix grid (uniformTangential grid admitted first last) (selected grid admitted origin .Y forward) = 0 := by
  cases query : selected grid admitted origin .Y forward with
  | normalCut tag face =>
    have meaning := selected_cut_meaning grid admitted origin face .Y forward tag query
    have same := meaning.2.1
    subst face
    funext row column
    simp only [cutMatrix, uniformTangential, Viscosity.constant, meaning.2.2.2.1,
      zero_div, zero_mul, Pi.zero_apply]
  | interior minus plus a b => rfl
  | closedWall tag => rfl

theorem uniform_strain_matrix (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (first last : ℝ) :
    strainMatrix grid admitted c (uniformTangential grid admitted first last) = 0 := by
  funext row column
  simp only [strainMatrix, uniform_link_matrix, uniform_cut_matrix, Pi.zero_apply, mul_zero,
    sum_const_zero, zero_add, sub_self]

theorem uniform_gamma_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (first last : ℝ) :
    rowGamma grid (strainMatrix grid admitted c (uniformTangential grid admitted first last)) = 0 ∧
      streamingGamma grid admitted c (uniformTangential grid admitted first last) = 0 := by
  simp [uniform_strain_matrix, rowGamma, rowPenalty, offMass, offPart, streamingGamma,
    streamingPenalty, uniform_link_matrix]
  exact le_antisymm (Finset.sup_le (fun _ _ => le_rfl)) bot_le

end
end Navier.Channel3.Certificate
