import Navier.Grid3.VortexStretching.Omission
import Navier.Grid3.Coordinates

/-! A divergence-free family on the admitted periodic 8×4×3 grid. A horizontal
checkerboard changes normal strain while its off-diagonal derivatives average
to zero. A shared vertical velocity supplies the centered curl. -/

namespace Navier.Grid3.VortexStretching.Counterexamples

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport PeriodicCurlHodge Navier.StretchingSource
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

def layout : Layout3 :=
  ⟨Std.Array.make 3#usize [8#usize, 4#usize, 3#usize], 96#usize, 288#usize⟩

theorem admitted : AdmittedIntegerLayout layout := by
  apply admitted_of_counts
  all_goals norm_num [layout, nx, ny, nz, component, Std.Array.make]

theorem layout_constructed : Layout3.new layout.shape = ok (some layout) := by
  apply (layout_new_success_iff _ _).mpr
  refine ⟨?_, rfl, admitted⟩
  constructor
  all_goals norm_num [layout, component, Std.Array.make]
  simpa [nx, ny, nz, layout, component, Std.Array.make] using admitted.count_safe

abbrev Point := Fin 8 × Fin 4 × Fin 3

def unitSpacing : Axis3 → ℝ≥0 := fun _ => 1

abbrev cellAt (p : Point) : Cells layout := Coordinates.flatten layout admitted p

private def rotate (n : ℕ) (positive : Bool) : Equiv.Perm (Fin n) :=
  if positive then finRotate n else (finRotate n).symm

private def move (direction : Fin 3) (positive : Bool) (p : Point) : Point :=
  match direction.val with
  | 0 => (rotate 8 positive p.1, p.2)
  | 1 => (p.1, rotate 4 positive p.2.1, p.2.2)
  | _ => (p.1, p.2.1, rotate 3 positive p.2.2)

private theorem shift_forward_at (direction : Fin 3) (p : Point) :
    shift layout admitted direction true (cellAt p) = cellAt (move direction true p) := by
  rw [shift, Coordinates.neighbor_flatten]
  congr 1
  fin_cases direction <;> rfl

private theorem shift_at (direction : Fin 3) (positive : Bool) (p : Point) :
    shift layout admitted direction positive (cellAt p) = cellAt (move direction positive p) := by
  cases positive
  · have inverse : move direction true (move direction false p) = p := by
      rcases p with ⟨x, y, z⟩
      fin_cases direction <;> simp only [move, rotate, ↓reduceIte, Bool.false_eq_true,
        Equiv.apply_symm_apply]
    have goForward := shift_forward_at direction (move direction false p)
    rw [inverse] at goForward
    rw [← goForward, shift_backward_forward]
  · exact shift_forward_at direction p

theorem verticalIndex_shift (direction : Fin 3) (positive : Bool) (cell : Cells layout) :
    (Coordinates.decode layout admitted (shift layout admitted direction positive cell)).2.2 =
      let z : Fin 3 := (Coordinates.decode layout admitted cell).2.2
      if direction = 2 then (if positive then finRotate 3 z else (finRotate 3).symm z) else z := by
  rw [← Coordinates.flatten_decode layout admitted cell, shift_at, Coordinates.decode_flatten,
    Coordinates.decode_flatten]
  fin_cases direction <;> cases positive <;> simp [move, rotate]

def alternating {n : ℕ} (i : Fin n) : ℝ := if i.val % 2 = 0 then 1 else -1

def checker (p : Point) : ℝ := alternating p.1 * alternating p.2.1

def verticalX (x : Fin 8) : ℝ := if x.val = 0 then 1 else if x.val = 4 then -1 else 0

def verticalY (y : Fin 4) : ℝ := if y.val = 1 then 1 else if y.val = 3 then -1 else 0

def centeredDifference {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  (f (finRotate n i) - f ((finRotate n).symm i)) / 2

private theorem rotate_alternating_x (positive : Bool) (x : Fin 8) :
    alternating (rotate 8 positive x) = -alternating x := by
  cases positive <;> fin_cases x <;>
    norm_num [rotate, alternating, finRotate_apply, finRotate_symm_apply, Fin.add_def, Fin.sub_def]

private theorem rotate_alternating_y (positive : Bool) (y : Fin 4) :
    alternating (rotate 4 positive y) = -alternating y := by
  cases positive <;> fin_cases y <;>
    norm_num [rotate, alternating, finRotate_apply, finRotate_symm_apply, Fin.add_def, Fin.sub_def]

private theorem moved_checker (direction : Fin 3) (positive : Bool) (p : Point) :
    checker (move direction positive p) =
      match direction.val with | 0 | 1 => -checker p | _ => checker p := by
  fin_cases direction <;> simp [checker, move, rotate_alternating_x, rotate_alternating_y]

def profile (amplitude : ℝ) (i : Fin 3) (p : Point) : ℝ :=
  match i.val with
  | 0 => amplitude * checker p
  | 1 => -amplitude * checker p
  | _ => verticalX p.1 * verticalY p.2.1

/-- The amplitude multiplies only the two horizontal velocity components. -/
def velocity (amplitude : ℝ) : Faces layout → ℝ :=
  fun face =>
    let entry := FaceTable.decode layout admitted face
    profile amplitude entry.1 (Coordinates.decode layout admitted entry.2)

theorem face_at (amplitude : ℝ) (i : Fin 3) (p : Point) :
    faceValue layout admitted (velocity amplitude) i (cellAt p) = profile amplitude i p := by
  simp only [faceValue, velocity, FaceTable.decode_encode, Coordinates.decode_flatten]

/-- The two horizontal normal derivatives survive common-center averaging. -/
def gradientProfile (amplitude : ℝ) (i j : Fin 3) (p : Point) : ℝ :=
  match i.val, j.val with
  | 0, 0 => 2 * amplitude * checker p
  | 1, 1 => -2 * amplitude * checker p
  | 2, 0 => centeredDifference verticalX p.1 * verticalY p.2.1
  | 2, 1 => verticalX p.1 * centeredDifference verticalY p.2.1
  | _, _ => 0

theorem centeredGradient_at (amplitude : ℝ) (i j : Fin 3) (p : Point) :
    centeredGradient layout admitted unitSpacing (velocity amplitude) i j (cellAt p) =
      gradientProfile amplitude i j p := by
  fin_cases i <;> fin_cases j
  all_goals
    first | rw [centeredGradient_diagonal] |
      rw [centeredGradient_off_diagonal _ _ _ _ _ _ _ (by decide)]
    simp only [edgeAverage, pairEdgeAnchors, forward, backward, shift_at, face_at,
      unitSpacing, NNReal.coe_one, one_mul, profile, moved_checker, gradientProfile]
    try simp only [move, rotate, ↓reduceIte, Bool.false_eq_true,
      Equiv.apply_symm_apply, centeredDifference]
    ring

theorem velocity_divergence_zero (amplitude : ℝ) (cell : Cells layout) :
    divergence layout admitted unitSpacing (velocity amplitude) cell = 0 := by
  rw [← Coordinates.flatten_decode layout admitted cell, ← trace_eq_divergence]
  simp [Fin.sum_univ_three, centeredGradient_at, gradientProfile]

theorem centeredCurl_at (amplitude : ℝ) (i : Fin 3) (p : Point) :
    centeredCurl layout admitted unitSpacing (velocity amplitude) i (cellAt p) =
      ![verticalX p.1 * centeredDifference verticalY p.2.1,
        -(centeredDifference verticalX p.1 * verticalY p.2.1), 0] i := by
  fin_cases i <;> simp [centeredCurl, centeredGradient_at, gradientProfile]

theorem centeredCurl_x_at_origin (amplitude : ℝ) :
    centeredCurl layout admitted unitSpacing (velocity amplitude) 0 (cellAt (0, 0, 0)) = 1 := by
  norm_num [centeredCurl_at, verticalX, verticalY, centeredDifference, finRotate_apply,
    finRotate_symm_apply, Fin.add_def, Fin.sub_def]

/-- The entire centered curl array is independent of the checkerboard amplitude. -/
theorem centeredCurl_velocity_eq (left right : ℝ) :
    centeredCurl layout admitted unitSpacing (velocity left) =
      centeredCurl layout admitted unitSpacing (velocity right) := by
  funext i cell
  rw [← Coordinates.flatten_decode layout admitted cell, centeredCurl_at, centeredCurl_at]

private def planarDensity (amplitude : ℝ) (x : Fin 8) (y : Fin 4) : ℝ :=
  2 * amplitude * alternating x * alternating y *
    ((verticalX x * centeredDifference verticalY y) ^ 2 -
      (centeredDifference verticalX x * verticalY y) ^ 2)

private theorem density_at (amplitude : ℝ) (x : Fin 8) (y : Fin 4) (z : Fin 3) :
    density layout admitted unitSpacing (velocity amplitude) (cellAt (x, y, z)) =
      planarDensity amplitude x y := by
  simp [density, contraction, Fin.sum_univ_three, centeredGradient_at, centeredCurl_at,
    gradientProfile, planarDensity, checker]
  ring

private theorem sum_x_profile : (∑ x : Fin 8, alternating x * verticalX x ^ 2) = 2 := by
  norm_num [Fin.sum_univ_succ, alternating, verticalX]

private theorem sum_x_difference :
    (∑ x : Fin 8, alternating x * centeredDifference verticalX x ^ 2) = -1 := by
  norm_num [Fin.sum_univ_succ, alternating, centeredDifference, verticalX, finRotate_apply,
    finRotate_symm_apply, Fin.add_def, Fin.sub_def]

private theorem sum_y_profile : (∑ y : Fin 4, alternating y * verticalY y ^ 2) = -2 := by
  norm_num [Fin.sum_univ_succ, alternating, verticalY]

private theorem sum_y_difference :
    (∑ y : Fin 4, alternating y * centeredDifference verticalY y ^ 2) = 2 := by
  norm_num [Fin.sum_univ_succ, alternating, centeredDifference, verticalY, finRotate_apply,
    finRotate_symm_apply, Fin.add_def, Fin.sub_def]

private theorem planarDensity_factor (amplitude : ℝ) (x : Fin 8) (y : Fin 4) :
    planarDensity amplitude x y = 2 * amplitude *
      ((alternating x * verticalX x ^ 2) * (alternating y * centeredDifference verticalY y ^ 2) -
        (alternating x * centeredDifference verticalX x ^ 2) * (alternating y * verticalY y ^ 2)) := by
  unfold planarDensity
  ring

private theorem planar_sum (amplitude : ℝ) :
    (∑ x : Fin 8, ∑ y : Fin 4, planarDensity amplitude x y) = 4 * amplitude := by
  simp only [planarDensity_factor, ← mul_sum, sum_sub_distrib, ← sum_mul,
    sum_x_profile, sum_x_difference, sum_y_profile, sum_y_difference]
  ring

/-- Mean stretching is linear in the amplitude that the centered curl cannot see. -/
theorem mean_velocity (amplitude : ℝ) :
    mean layout admitted unitSpacing (velocity amplitude) = amplitude / 8 := by
  rw [mean, Coordinates.cell_sum layout admitted]
  change (∑ x : Fin 8, ∑ y : Fin 4, ∑ z : Fin 3,
    density layout admitted unitSpacing (velocity amplitude) (cellAt (x, y, z))) / 96 = _
  simp only [density_at, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [← mul_sum, planar_sum]
  ring

private theorem profile_neg (amplitude : ℝ) (i : Fin 3) (p : Point) :
    profile (-amplitude) i p = if i = 2 then profile amplitude i p else -profile amplitude i p := by
  fin_cases i <;> simp [profile, neg_mul]

theorem face_squares_eq (amplitude : ℝ) :
    (fun face => velocity (-amplitude) face ^ 2) = fun face => velocity amplitude face ^ 2 := by
  funext face
  simp only [velocity, profile_neg]
  split <;> simp

theorem energy_eq (volume amplitude : ℝ) :
    energy layout volume (velocity (-amplitude)) = energy layout volume (velocity amplitude) := by
  unfold energy
  apply congrArg (fun x : ℝ => volume / 2 * x)
  apply sum_congr rfl
  intro face _
  exact congrFun (face_squares_eq amplitude) face

/-- Every squared entry of the common-center gradient agrees between the two fields. -/
theorem centeredGradient_squares_eq (amplitude : ℝ) :
    (fun i j cell => centeredGradient layout admitted unitSpacing (velocity (-amplitude)) i j cell ^ 2) =
      fun i j cell => centeredGradient layout admitted unitSpacing (velocity amplitude) i j cell ^ 2 := by
  funext i j cell
  rw [← Coordinates.flatten_decode layout admitted cell, centeredGradient_at, centeredGradient_at]
  fin_cases i <;> fin_cases j <;> simp [gradientProfile, mul_neg, neg_mul]

private def edgeCurlProfile (amplitude : ℝ) (i : Fin 3) (p : Point) : ℝ :=
  match i.val with
  | 0 => verticalX p.1 * (verticalY (finRotate 4 p.2.1) - verticalY p.2.1)
  | 1 => -(verticalX (finRotate 8 p.1) - verticalX p.1) * verticalY p.2.1
  | _ => 4 * amplitude * checker p

private theorem edgeCurl_at (amplitude : ℝ) (i : Fin 3) (p : Point) :
    curl layout admitted unitSpacing (velocity amplitude) i (cellAt p) = edgeCurlProfile amplitude i p := by
  fin_cases i
  all_goals
    simp only [curl, forward, shift_at, face_at, unitSpacing, NNReal.coe_one, one_mul,
      profile, moved_checker, edgeCurlProfile]
    simp [move, rotate]
    ring

theorem edgeCurl_squares_eq (amplitude : ℝ) :
    (fun i cell => curl layout admitted unitSpacing (velocity (-amplitude)) i cell ^ 2) =
      fun i cell => curl layout admitted unitSpacing (velocity amplitude) i cell ^ 2 := by
  funext i cell
  rw [← Coordinates.flatten_decode layout admitted cell, edgeCurl_at, edgeCurl_at]
  fin_cases i <;> simp [edgeCurlProfile, mul_neg, neg_mul]

/-- The signed edge curl distinguishes amplitudes before the common-center average. -/
theorem edgeCurl_velocity_injective :
    Function.Injective (fun amplitude => curl layout admitted unitSpacing (velocity amplitude)) := by
  intro left right same
  have comparison := congrFun (congrFun same (2 : Fin 3)) (cellAt (0, 0, 0))
  change curl layout admitted unitSpacing (velocity left) 2 (cellAt (0, 0, 0)) =
    curl layout admitted unitSpacing (velocity right) 2 (cellAt (0, 0, 0)) at comparison
  rw [edgeCurl_at, edgeCurl_at] at comparison
  norm_num [edgeCurlProfile, checker, alternating] at comparison
  linarith

private theorem edgeCurl_norm_eq (amplitude : ℝ) :
    curlNorm layout admitted unitSpacing (velocity (-amplitude)) =
      curlNorm layout admitted unitSpacing (velocity amplitude) := by
  unfold curlNorm
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro cell _
  exact congrFun (congrFun (edgeCurl_squares_eq amplitude) i) cell

theorem edge_enstrophy_eq (volume amplitude : ℝ) :
    enstrophy layout admitted unitSpacing volume (velocity (-amplitude)) =
      enstrophy layout admitted unitSpacing volume (velocity amplitude) := by
  simp only [enstrophy, edgeCurl_norm_eq]

theorem gradient_norm_eq (amplitude : ℝ) :
    gradientNorm layout admitted unitSpacing (velocity (-amplitude)) =
      gradientNorm layout admitted unitSpacing (velocity amplitude) := by
  simp only [hodge_identity, edgeCurl_norm_eq, divergenceNorm, velocity_divergence_zero, zero_pow
    (by decide : 2 ≠ 0), sum_const_zero]

structure Observation where
  centeredCurl : Fin 3 → Cells layout → ℝ
  faceSquares : Faces layout → ℝ
  centeredGradientSquares : Fin 3 → Fin 3 → Cells layout → ℝ
  edgeCurlSquares : Fin 3 → Cells layout → ℝ

def observe (u : Faces layout → ℝ) : Observation where
  centeredCurl := centeredCurl layout admitted unitSpacing u
  faceSquares := fun face => u face ^ 2
  centeredGradientSquares := fun i j cell => centeredGradient layout admitted unitSpacing u i j cell ^ 2
  edgeCurlSquares := fun i cell => curl layout admitted unitSpacing u i cell ^ 2

theorem observations_eq (amplitude : ℝ) : observe (velocity (-amplitude)) = observe (velocity amplitude) := by
  unfold observe
  rw [centeredCurl_velocity_eq (-amplitude) amplitude, face_squares_eq,
    centeredGradient_squares_eq, edgeCurl_squares_eq]

/-- Any single prediction on the shared observation has error at least half the target gap. -/
theorem estimator_error_ge (estimator : Observation → ℝ) (amplitude : ℝ) :
    |amplitude| / 8 ≤
      max |estimator (observe (velocity amplitude)) - mean layout admitted unitSpacing (velocity amplitude)|
        |estimator (observe (velocity (-amplitude))) - mean layout admitted unitSpacing (velocity (-amplitude))| := by
  rw [mean_velocity, mean_velocity, observations_eq]
  let prediction := estimator (observe (velocity amplitude))
  let plusError := |prediction - amplitude / 8|
  let minusError := |prediction - (-amplitude / 8)|
  change |amplitude| / 8 ≤ max plusError minusError
  have gap : |amplitude| / 4 ≤ plusError + minusError := by
    have triangle := abs_sub_le (amplitude / 8) prediction (-amplitude / 8)
    have difference : amplitude / 8 - (-amplitude / 8) = amplitude / 4 := by ring
    rw [difference, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_sub_comm (amplitude / 8) prediction] at triangle
    exact triangle
  linarith only [gap, le_max_left plusError minusError, le_max_right plusError minusError]

theorem zero_estimator_attains_bound (amplitude : ℝ) :
    max |mean layout admitted unitSpacing (velocity amplitude)|
      |mean layout admitted unitSpacing (velocity (-amplitude))| = |amplitude| / 8 := by
  simp [mean_velocity, abs_div]

/-- Fixing the entire centered curl leaves the signed mean unrestricted in this family. -/
theorem centeredCurl_any_mean (target : ℝ) :
    ∃ u : Faces layout → ℝ, (∀ cell, divergence layout admitted unitSpacing u cell = 0) ∧
      centeredCurl layout admitted unitSpacing u = centeredCurl layout admitted unitSpacing (velocity 0) ∧
      mean layout admitted unitSpacing u = target := by
  refine ⟨velocity (8 * target), velocity_divergence_zero _, centeredCurl_velocity_eq _ _, ?_⟩
  rw [mean_velocity]
  ring

theorem faceValue_ext {u v : Faces layout → ℝ}
    (same : ∀ i cell, faceValue layout admitted u i cell = faceValue layout admitted v i cell) : u = v := by
  funext face
  let entry := FaceTable.decode layout admitted face
  have values := same entry.1 entry.2
  change u (FaceTable.encode layout admitted entry) = v (FaceTable.encode layout admitted entry) at values
  simpa only [entry, FaceTable.encode_decode] using values

def halfPeriod (cell : Cells layout) : Cells layout :=
  (shift layout admitted 0 true)^[4] cell

theorem halfPeriod_at (x : Fin 8) (y : Fin 4) (z : Fin 3) :
    halfPeriod (cellAt (x, y, z)) = cellAt (x + 4, y, z) := by
  simp only [halfPeriod, Function.iterate_succ_apply', Function.iterate_zero_apply, shift_at]
  change cellAt (finRotate 8 (finRotate 8 (finRotate 8 (finRotate 8 x))), y, z) = _
  simp only [finRotate_apply, add_assoc]
  rfl

theorem halfPeriod_twice (cell : Cells layout) : halfPeriod (halfPeriod cell) = cell := by
  rw [← Coordinates.flatten_decode layout admitted cell]
  let p : Point := Coordinates.decode layout admitted cell
  change halfPeriod (halfPeriod (cellAt p)) = cellAt p
  rcases p with ⟨x, y, z⟩
  rw [halfPeriod_at, halfPeriod_at, add_assoc, show (4 : Fin 8) + 4 = 0 by decide, add_zero]

/-- Projection onto the fields that change sign under a half-period X shift. -/
def halfPeriodFilter (u : Faces layout → ℝ) : Faces layout → ℝ :=
  fun face =>
    let entry := FaceTable.decode layout admitted face
    (u face - faceValue layout admitted u entry.1 (halfPeriod entry.2)) / 2

theorem halfPeriodFilter_at (u : Faces layout → ℝ) (i : Fin 3) (cell : Cells layout) :
    faceValue layout admitted (halfPeriodFilter u) i cell =
      (faceValue layout admitted u i cell - faceValue layout admitted u i (halfPeriod cell)) / 2 := by
  simp only [faceValue, halfPeriodFilter, FaceTable.decode_encode]

theorem halfPeriodFilter_idempotent (u : Faces layout → ℝ) :
    halfPeriodFilter (halfPeriodFilter u) = halfPeriodFilter u := by
  apply faceValue_ext
  intro i cell
  simp only [halfPeriodFilter_at, halfPeriod_twice]
  ring

theorem halfPeriodFilter_velocity (amplitude : ℝ) :
    halfPeriodFilter (velocity amplitude) = velocity 0 := by
  have evenShift (x : Fin 8) : alternating (x + 4) = alternating x := by
    fin_cases x <;> norm_num [alternating, Fin.add_def]
  have oddShift (x : Fin 8) : verticalX (x + 4) = -verticalX x := by
    fin_cases x <;> norm_num [verticalX, Fin.add_def]
  apply faceValue_ext
  intro i cell
  rw [← Coordinates.flatten_decode layout admitted cell, halfPeriodFilter_at]
  let p : Point := Coordinates.decode layout admitted cell
  change (faceValue layout admitted (velocity amplitude) i (cellAt p) -
    faceValue layout admitted (velocity amplitude) i (halfPeriod (cellAt p))) / 2 =
      faceValue layout admitted (velocity 0) i (cellAt p)
  rcases p with ⟨x, y, z⟩
  rw [halfPeriod_at, face_at, face_at, face_at]
  fin_cases i <;> simp [profile, checker, evenShift, oddShift]

/-- The common retained velocity supplies no way to choose between the two targets. -/
theorem estimator_with_retained_error_ge (estimator : (Faces layout → ℝ) → Observation → ℝ)
    (amplitude : ℝ) :
    |amplitude| / 8 ≤ max
      |estimator (halfPeriodFilter (velocity amplitude)) (observe (velocity amplitude)) -
        mean layout admitted unitSpacing (velocity amplitude)|
      |estimator (halfPeriodFilter (velocity (-amplitude))) (observe (velocity (-amplitude))) -
        mean layout admitted unitSpacing (velocity (-amplitude))| := by
  simp only [halfPeriodFilter_velocity]
  exact estimator_error_ge (estimator (velocity 0)) amplitude

private theorem centeredCurl_zero :
    centeredCurl layout admitted unitSpacing (0 : Faces layout → ℝ) = 0 := by
  have zeroGradient (i j : Fin 3) (cell : Cells layout) :
      centeredGradient layout admitted unitSpacing 0 i j cell = 0 := by
    by_cases same : i = j
    · subst j
      simp [centeredGradient_diagonal, backward, faceValue]
    · rw [centeredGradient_off_diagonal _ _ _ _ _ _ _ same]
      simp [edgeAverage, forward, faceValue]
  funext i cell
  fin_cases i <;> simp [centeredCurl, zeroGradient]

/-- With a zero retained field, the retained-curl contraction vanishes while the
actual signed defect equals 1/8. The omitted field has its own centered curl. -/
theorem zero_retained_curl_rule_fails :
    mean layout admitted unitSpacing ((0 : Faces layout → ℝ) + velocity 1) -
      mean layout admitted unitSpacing 0 ≠
      cellAverage layout (fun cell => contraction (fun i => centeredCurl layout admitted unitSpacing 0 i cell)
        (fun i j => centeredStrain layout admitted unitSpacing (velocity 1) i j cell)) := by
  have zeroMean : mean layout admitted unitSpacing 0 = 0 := by
    simp [mean, density, contraction, centeredCurl_zero]
  simp [zeroMean, mean_velocity, cellAverage, contraction, centeredCurl_zero]

end
end Navier.Grid3.VortexStretching.Counterexamples
