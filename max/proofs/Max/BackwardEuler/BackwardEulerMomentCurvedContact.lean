import Max.BackwardEuler.BackwardEulerExposedContact
import Max.BackwardEuler.BackwardEulerMomentCharts
import Max.BackwardEuler.BackwardEulerMomentCurvedContactMasses
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Quadratic exterior contact of a physical Euler word

The seven-dimensional instance uses two positive semidefinite generators
and an affine input state with a raw rank change from six to seven. Dividing the
disappearing row by the affine parameter leaves a quadratic contact on both sides.
The lower bound covers the full joint domain, and the upper bound uses one finite law.
-/

namespace Max.BackwardEulerCoupled.CurvedContact

open Matrix Metric Set
open scoped InnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 7)

def inputPower : Fin 7 → Fin 4 := ![0, 1, 2, 3, 0, 1, 2]

def outputPower : Fin 7 → Fin 7 := ![0, 2, 3, 4, 1, 5, 6]

def steps : ℝ≥0 × ℝ≥0 := (1 / 3, 1 / 100)

def inputTarget (d : ℕ) : ℝ := (1 + (d : ℝ) / 3)⁻¹

/-- The overlap of the displayed input and output eigenbases is `diag(J, H₃)`. -/
def overlap : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1/2,  1/2,  1/2,  1/2,    0,    0,    0;
     1/2, -1/2,  1/2, -1/2,    0,    0,    0;
     1/2,  1/2, -1/2, -1/2,    0,    0,    0;
     1/2, -1/2, -1/2,  1/2,    0,    0,    0;
       0,    0,    0,    0,  1/3, -2/3, -2/3;
       0,    0,    0,    0, -2/3,  1/3, -2/3;
       0,    0,    0,    0, -2/3, -2/3,  1/3]

theorem overlap_orthogonal : overlap * overlapᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;>
    norm_num [overlap, Matrix.one_apply, Fin.sum_univ_succ, Matrix.cons_val, Fin.ext_iff]

def initial : Fin 7 → ℝ := ![1, 0, 0, 0, 2 * contactBase, 1, 0]

def direction : Fin 7 → ℝ := ![0, 23 / 8, -(25 / 6), 2, 0, 0, 3 / 2]

/-- The state is affine in the original physical parameter in the input basis. -/
def state (t : ℝ) : Fin 7 → ℝ := initial + t • direction

theorem direction_ne_zero : direction ≠ 0 := by
  intro h
  have entry := congrFun h (6 : Fin 7)
  change direction ⟨6, by decide⟩ = 0 at entry
  norm_num [direction, Matrix.cons_val] at entry

def firstBasis : OrthonormalBasis (Fin 7) ℝ Space := EuclideanSpace.basisFun (Fin 7) ℝ

private def outputVector (j : Fin 7) : Space := WithLp.toLp 2 (overlap j)

private theorem outputVector_orthonormal : Orthonormal ℝ outputVector := by
  rw [orthonormal_iff_ite]
  intro i j
  have h := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℝ => M i j) overlap_orthogonal
  simpa [outputVector, EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply,
    Matrix.one_apply, mul_comm] using h

def secondBasis : OrthonormalBasis (Fin 7) ℝ Space :=
  (basisOfOrthonormalOfCardEqFinrank outputVector_orthonormal (by simp)).toOrthonormalBasis
    (by simpa using outputVector_orthonormal)

private theorem secondBasis_apply (j : Fin 7) : secondBasis j = outputVector j := by
  simp [secondBasis]

theorem spectral_overlap (j i : Fin 7) : ⟪secondBasis j, firstBasis i⟫_ℝ = overlap j i := by
  rw [firstBasis, EuclideanSpace.inner_basisFun_real, secondBasis_apply]
  rfl

def firstGenerator : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.diagonal fun i => ((inputPower i).val : ℝ)

def secondGenerator : Matrix (Fin 7) (Fin 7) ℝ :=
  overlapᴴ * (Matrix.diagonal fun j => ((outputPower j).val : ℝ)) * overlap

theorem firstGenerator_psd : firstGenerator.PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ => Nat.cast_nonneg _

theorem secondGenerator_psd : secondGenerator.PosSemidef := by
  have h : (Matrix.diagonal fun j => ((outputPower j).val : ℝ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ => Nat.cast_nonneg _
  simpa only [secondGenerator, Matrix.conjTranspose_conjTranspose] using
    h.mul_mul_conjTranspose_same overlapᴴ

theorem firstGenerator_eigen (i : Fin 7) :
    firstGenerator.toEuclideanLin (firstBasis i) = ((inputPower i).val : ℝ) • firstBasis i := by
  rw [firstBasis, EuclideanSpace.basisFun_apply]
  apply WithLp.ofLp_injective 2
  change firstGenerator *ᵥ (EuclideanSpace.single i 1).ofLp =
    ((inputPower i).val : ℝ) • (EuclideanSpace.single i 1).ofLp
  funext j
  by_cases h : j = i
  · subst j
    simp [firstGenerator, Matrix.mulVec_diagonal]
  · simp [firstGenerator, Matrix.mulVec_diagonal, h]

theorem secondGenerator_eigen (j : Fin 7) :
    secondGenerator.toEuclideanLin (secondBasis j) = ((outputPower j).val : ℝ) • secondBasis j := by
  rw [secondBasis_apply]
  let D := Matrix.diagonal fun j => ((outputPower j).val : ℝ)
  have intertwine : secondGenerator * overlapᴴ = overlapᴴ * D := by
    change (overlapᴴ * D * overlap) * overlapᴴ = _
    rw [Matrix.mul_assoc _ overlap, overlap_orthogonal, Matrix.mul_one]
  apply WithLp.ofLp_injective 2
  funext i
  change (secondGenerator * overlapᴴ) i j = ((outputPower j).val : ℝ) * overlap j i
  rw [intertwine]
  dsimp only [D]
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, mul_comm]

/-- The chronological physical row polynomials at the original, unscaled state. -/
def rawRow (t : ℝ) (p : ℝ × ℝ) (j : Fin 7) : ℝ :=
  ∑ i, overlap j i * state t i *
    (p.1 ^ (inputPower i).val * p.2 ^ (outputPower j).val -
      inputTarget (inputPower i).val * secondTarget (outputPower j).val)

/-- The displayed polynomials are actual residuals between the coupled flows
and the Euler endpoint with step sizes `1/3` and `1/100`. -/
theorem rawRow_eq_stateRowResidual (t : ℝ) (p : ℝ × ℝ) (j : Fin 7) :
    rawRow t p j = stateRowResidual firstBasis secondBasis
      (fun i => (inputPower i).val) (fun j => (outputPower j).val)
      1 steps (WithLp.toLp 2 (state t)) p.1 p.2 j := by
  simp only [rawRow, stateRowResidual, coordinateRowResidual, spectral_overlap,
    show ∀ i : Fin 7, ⟪firstBasis i, WithLp.toLp 2 (state t)⟫_ℝ = state t i from
      fun i => EuclideanSpace.basisFun_inner _ _ _ i, steps, inputTarget, secondTarget, one_mul]
  apply Finset.sum_congr rfl
  intro i _
  norm_num [NNReal.coe_div, div_eq_mul_inv, mul_comm]

/-- The restored zero-exponent row has quadratic growth away from `u = 3/4`. -/
def exposingRow (u : ℝ) : ℝ := (u - contactBase) ^ 2 * (u - 7 / 12)

/-- The standing row of output exponent one. -/
def standingRow (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(2 / 3) * (p.1 - contactBase) * p.2 +
    t * ((3 / 5) * (100 / 101) - p.1 ^ 2 * p.2)

theorem rawRow_zero (t : ℝ) (p : ℝ × ℝ) : rawRow t p 0 = t * exposingRow p.1 := by
  norm_num [rawRow, exposingRow, overlap, state, initial, direction, inputPower, outputPower,
    inputTarget, secondTarget, contactBase, Fin.sum_univ_succ, Matrix.cons_val]
  ring

theorem rawRow_four (t : ℝ) (p : ℝ × ℝ) : rawRow t p 4 = standingRow t p := by
  change rawRow t p ⟨4, by decide⟩ = _
  norm_num [rawRow, standingRow, overlap, state, initial, direction, inputPower, outputPower,
    inputTarget, secondTarget, contactBase, Fin.sum_univ_succ, Matrix.cons_val]
  ring

/-- Only the row that vanishes at the axis is divided by `t`. -/
def atom (t : ℝ) (p : ℝ × ℝ) : Space :=
  WithLp.toLp 2 fun j => if j = 0 then exposingRow p.1 else rawRow t p j

@[simp] theorem atom_zero (t : ℝ) (p : ℝ × ℝ) : atom t p 0 = exposingRow p.1 := by
  simp [atom]

@[simp] theorem atom_four (t : ℝ) (p : ℝ × ℝ) : atom t p 4 = standingRow t p := by
  simpa [atom] using rawRow_four t p

def hull (t : ℝ) : Set Space := convexHull ℝ (atom t '' coupledBaseDomain cutoff)

private def rowScale (t : ℝ) (j : Fin 7) : ℝ := if j = 0 then t else 1

/-- The divided chart lifts diagonally to the physical row coordinates. -/
def lift (t : ℝ) : Space →ₗ[ℝ] (Fin 7 → ℝ) where
  toFun x j := rowScale t j * x j
  map_add' x y := by ext j; simp [PiLp.add_apply, mul_add]
  map_smul' r x := by ext j; simp [PiLp.smul_apply, mul_left_comm]

theorem chart_factor (t : ℝ) (p : ℝ × ℝ) : lift t (atom t p) = rawRow t p := by
  ext j
  by_cases h : j = 0
  · subst j
    simp [lift, rowScale, rawRow_zero]
  · simp [lift, rowScale, atom, h]

theorem lift_injective {t : ℝ} (ht : t ≠ 0) : Function.Injective (lift t) := by
  intro x y h
  ext j
  have row := congrFun h j
  have nz : rowScale t j ≠ 0 := by by_cases hj : j = 0 <;> simp [rowScale, hj, ht]
  exact mul_left_cancel₀ nz row

theorem chart_mean_iff_raw {K : Type*} [Fintype K] {t : ℝ} (ht : t ≠ 0)
    (p : K → ℝ × ℝ) (w : K → ℝ) :
    (∑ k, w k • atom t (p k)) = 0 ↔ ∀ j, ∑ k, w k * rawRow t (p k) j = 0 :=
  chart_mean_eq_zero_iff_rows_of_injective (lift t) (lift_injective ht) (atom t) (rawRow t)
    (chart_factor t) p w

private def exposingCoefficient : Fin 4 → ℝ := ![0, 23 / 16, -(25 / 12), 1]

/-- Columns label pairs of input degree and output row. The zero bidegree is
omitted by its zero coefficient. Distinct output exponents separate the rows. -/
def coefficients (t : ℝ) : Matrix (Fin 7) (Fin 7 × Fin 4) ℝ := fun j k =>
  if j = k.1 then
    if j = 0 then exposingCoefficient k.2
    else ∑ i, if inputPower i = k.2 then overlap j i * state t i else 0
  else 0

def centeredFeature (p : ℝ × ℝ) (k : Fin 7 × Fin 4) : ℝ :=
  p.1 ^ k.2.val * p.2 ^ (outputPower k.1).val -
    inputTarget k.2.val * secondTarget (outputPower k.1).val

def rawCoefficients (t : ℝ) : Matrix (Fin 7) (Fin 7 × Fin 4) ℝ :=
  Matrix.diagonal (rowScale t) * coefficients t

theorem coefficients_eval (t : ℝ) (p : ℝ × ℝ) :
    (coefficients t).mulVec (centeredFeature p) = (atom t p).ofLp := by
  ext j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · by_cases hj : j = 0
    · subst j
      norm_num [coefficients, centeredFeature, exposingCoefficient, atom, exposingRow, contactBase,
        outputPower, inputTarget, secondTarget, Fin.sum_univ_succ, Matrix.cons_val]
      ring
    · simp only [coefficients, if_true, if_neg hj, Finset.sum_mul, atom, WithLp.ofLp_toLp, rawRow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, centeredFeature]
  · intro j' _ h
    simp [coefficients, Ne.symm h]
  · simp

theorem rawCoefficients_eval (t : ℝ) (p : ℝ × ℝ) :
    (rawCoefficients t).mulVec (centeredFeature p) = rawRow t p := by
  rw [rawCoefficients, ← Matrix.mulVec_mulVec, coefficients_eval, ← chart_factor]
  ext j
  simp [Matrix.mulVec_diagonal, lift]

theorem outputPower_injective : Function.Injective outputPower := by
  change ∀ i j, outputPower i = outputPower j → i = j
  decide

private def minorColumn (j : Fin 7) : Fin 7 × Fin 4 := (j, if j = 0 then 1 else 0)

private def minorEntry : Fin 7 → ℝ := ![23 / 16, 1 / 2, 1 / 2, 1 / 2, 1 / 2, -1, -1]

private theorem zeroInputDegrees (f : Fin 7 → ℝ) :
    (∑ i, if inputPower i = 0 then f i else 0) = f 0 + f 4 := by
  have h : ∀ i, inputPower i = 0 ↔ i = 0 ∨ i = 4 := by decide
  calc
    _ = ∑ i, ((if i = 0 then f i else 0) + (if i = 4 then f i else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h i]
      by_cases hi : i = 0
      · subst i
        simp [show (0 : Fin 7) ≠ 4 by decide]
      · simp [hi]
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem diagonal_minor (t : ℝ) :
    (coefficients t).submatrix id minorColumn = Matrix.diagonal minorEntry := by
  ext i j
  by_cases h : i = j
  · subst j
    change coefficients t i (minorColumn i) = Matrix.diagonal minorEntry i i
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : i = 0
    · subst i
      norm_num [coefficients, minorColumn, exposingCoefficient, minorEntry, Matrix.cons_val]
    · simp only [coefficients, minorColumn, if_true, if_neg hi]
      rw [zeroInputDegrees]
      change overlap i 0 * state t 0 + overlap i ⟨4, by decide⟩ * state t ⟨4, by decide⟩ = _
      fin_cases i <;>
        first | exact (hi rfl).elim
              | norm_num [minorEntry, overlap, state, initial, direction, contactBase, Matrix.cons_val]
  · simp [coefficients, minorColumn, h]

private theorem minorEntry_ne_zero (j : Fin 7) : minorEntry j ≠ 0 := by
  fin_cases j <;> norm_num [minorEntry, Matrix.cons_val]

/-- The divided rows have full coefficient rank even at the axis. -/
theorem coefficient_rank (t : ℝ) : (coefficients t).rank = 7 := by
  have h := Matrix.rank_submatrix_le (coefficients t) id minorColumn
  have invertible : IsUnit (Matrix.diagonal minorEntry) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => minorEntry_ne_zero j
  have hrank : (Matrix.diagonal minorEntry).rank = 7 :=
    (Matrix.rank_of_isUnit _ invertible).trans (Fintype.card_fin 7)
  rw [diagonal_minor, hrank] at h
  exact le_antisymm (by simpa only [Fintype.card_fin] using (coefficients t).rank_le_card_height) h

private theorem raw_diagonal_minor (t : ℝ) :
    (rawCoefficients t).submatrix id minorColumn =
      Matrix.diagonal (fun j => rowScale t j * minorEntry j) := by
  have h : (rawCoefficients t).submatrix id minorColumn =
      Matrix.diagonal (rowScale t) * (coefficients t).submatrix id minorColumn := by
    ext i j
    simp only [rawCoefficients, Matrix.submatrix_apply, Matrix.diagonal_mul, id_eq]
  rw [h, diagonal_minor, Matrix.diagonal_mul_diagonal]

/-- The raw rank is exactly six on the axis and seven at every nonzero parameter. -/
theorem raw_coefficient_rank (t : ℝ) : (rawCoefficients t).rank = if t = 0 then 6 else 7 := by
  classical
  have h := Matrix.rank_submatrix_le (rawCoefficients t) id minorColumn
  rw [raw_diagonal_minor, Matrix.rank_diagonal] at h
  simp only [ne_eq, mul_eq_zero, minorEntry_ne_zero, or_false] at h
  have upper := Matrix.rank_mul_le_left (Matrix.diagonal (rowScale t)) (coefficients t)
  rw [Matrix.rank_diagonal] at upper
  change (rawCoefficients t).rank ≤ _ at upper
  have count : Fintype.card {j // rowScale t j ≠ 0} = if t = 0 then 6 else 7 := by
    rw [Fintype.card_subtype]
    by_cases ht : t = 0
    · have filt : (Finset.univ.filter fun j => rowScale t j ≠ 0) = Finset.univ.erase 0 := by
        ext j
        by_cases hj : j = 0 <;> simp [rowScale, ht, hj]
      rw [filt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        if_pos ht]
    · have filt : (Finset.univ.filter fun j => rowScale t j ≠ 0) = Finset.univ := by
        ext j
        by_cases hj : j = 0 <;> simp [rowScale, ht, hj]
      rw [filt, Finset.card_univ, Fintype.card_fin, if_neg ht]
  rw [← count]
  exact le_antisymm upper h

private theorem parameterRadius_le_one : parameterRadius ≤ 1 := by
  norm_num [parameterRadius]

private theorem exposing_lower {p : ℝ × ℝ} (hp : p ∈ coupledBaseDomain cutoff) :
    (p.1 - contactBase) ^ 2 / 60 ≤ exposingRow p.1 := by
  have hu := (mem_coupledBaseDomain_iff_slice (by norm_num [cutoff])).mp hp |>.1.1
  have factor : (1 : ℝ) / 60 ≤ p.1 - 7 / 12 := by
    norm_num [cutoff] at hu
    linarith only [hu]
  calc
    _ = (p.1 - contactBase) ^ 2 * (1 / 60) := by ring
    _ ≤ exposingRow p.1 := mul_le_mul_of_nonneg_left factor (sq_nonneg _)

/-- On the joint domain, the old supporting row vanishes precisely at `u = a`. -/
theorem exposing_zero_iff {p : ℝ × ℝ} (hp : p ∈ coupledBaseDomain cutoff) :
    exposingRow p.1 = 0 ↔ p.1 = contactBase := by
  constructor
  · intro h
    have hsq : (p.1 - contactBase) ^ 2 ≤ 0 := by linarith only [exposing_lower hp, h]
    have hz := le_antisymm hsq (sq_nonneg (p.1 - contactBase))
    rw [sq] at hz
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hz)
  · intro h
    simp [exposingRow, h]

/-- On the old exposed set the standing row has a first-order drift of
the same oriented sign on both sides. -/
theorem standing_at_exposed_set {t : ℝ} {p : ℝ × ℝ} (hp : p ∈ coupledBaseDomain cutoff)
    (hF : exposingRow p.1 = 0) : (51 / 1616) * t ^ 2 ≤ t * atom t p 4 := by
  rw [atom_four, standingRow, (exposing_zero_iff hp).mp hF]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (sq_nonneg contactBase) hp.2.1.2) (sq_nonneg t)
  norm_num [contactBase] at h ⊢
  nlinarith only [h]

private theorem standing_lower {t : ℝ} (ht : |t| ≤ parameterRadius)
    {p : ℝ × ℝ} (hp : p ∈ coupledBaseDomain cutoff) :
    (51 / 1616) * t ^ 2 - |t| * |p.1 - contactBase| ≤ t * standingRow t p := by
  have hu := hp.1
  have hv := hp.2.1
  have u_add_nonneg : 0 ≤ p.1 + contactBase := by norm_num [contactBase]; linarith only [hu.1]
  have square_bound : p.1 ^ 2 * p.2 ≤ contactBase ^ 2 + (7 / 4) * |p.1 - contactBase| := by
    have h : p.1 + contactBase ≤ 7 / 4 := by norm_num [contactBase]; linarith only [hu.2]
    calc
      p.1 ^ 2 * p.2 ≤ p.1 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hv.2
      _ = contactBase ^ 2 + (p.1 - contactBase) * (p.1 + contactBase) := by ring
      _ ≤ contactBase ^ 2 + (7 / 4) * |p.1 - contactBase| := by
        exact add_le_add le_rfl (mul_le_mul (le_abs_self _) h u_add_nonneg (abs_nonneg _) |>.trans_eq
          (mul_comm _ _))
  have product_bound : t * (p.1 - contactBase) * p.2 ≤ |t| * |p.1 - contactBase| := calc
    _ ≤ |t * (p.1 - contactBase) * p.2| := le_abs_self _
    _ = |t| * |p.1 - contactBase| * p.2 := by rw [abs_mul, abs_mul, abs_of_nonneg hv.1]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hv.2
  have small : (2 : ℝ) / 3 + (7 / 4) * |t| ≤ 1 := by
    norm_num [parameterRadius] at ht
    linarith only [ht]
  have drift := mul_le_mul_of_nonneg_right small (mul_nonneg (abs_nonneg t) (abs_nonneg (p.1 - contactBase)))
  have quadratic := mul_le_mul_of_nonneg_left square_bound (sq_nonneg t)
  have abs_square := congrArg (fun s : ℝ => s * |p.1 - (3 / 4 : ℝ)|) (sq_abs t)
  unfold standingRow
  norm_num [contactBase] at product_bound drift quadratic ⊢
  nlinarith only [product_bound, drift, quadratic, abs_square]

/-- The two nonzero entries of the rotating covector are `1` and `t / 1000`. -/
def separator (t : ℝ) : Space →ₗ[ℝ] ℝ where
  toFun x := x 0 + (t / 1000) * x 4
  map_add' x y := by simp only [PiLp.add_apply]; ring
  map_smul' r x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- An exact scalar certificate on the entire joint schedule domain. -/
theorem global_separator {t : ℝ} (ht : |t| ≤ parameterRadius)
    {p : ℝ × ℝ} (hp : p ∈ coupledBaseDomain cutoff) :
    t ^ 2 / 64000 ≤ separator t (atom t p) := by
  change t ^ 2 / 64000 ≤ atom t p 0 + t / 1000 * atom t p 4
  rw [atom_zero, atom_four]
  have square := sq_nonneg (|p.1 - contactBase| - (3 / 100 : ℝ) * |t|)
  nlinarith only [exposing_lower hp, standing_lower ht hp, square,
    sq_abs (p.1 - contactBase), sq_abs t, sq_nonneg t]

theorem hull_separator {t : ℝ} (ht : |t| ≤ parameterRadius) :
    ∀ x ∈ hull t, t ^ 2 / 64000 ≤ separator t x :=
  convexHull_min (by rintro _ ⟨p, hp, rfl⟩; exact global_separator ht hp)
    (convex_halfSpace_ge (separator t).isLinear _)

private def separatorVector (t : ℝ) : Space := firstBasis 0 + (t / 1000) • firstBasis 4

private theorem separator_inner (t : ℝ) (x : Space) :
    ⟪separatorVector t, x⟫_ℝ = separator t x := by
  simp only [separatorVector, inner_add_left, real_inner_smul_left, firstBasis,
    EuclideanSpace.basisFun_inner]
  rfl

/-- The normalized rotating covector certifies the lower gap in Euclidean norm. -/
theorem unit_separator {t : ℝ} (ht : |t| ≤ parameterRadius) :
    ∃ n : Space, ‖n‖ = 1 ∧ ∀ x ∈ hull t, t ^ 2 / 128000 ≤ ⟪n, x⟫_ℝ := by
  let z := separatorVector t
  have z_pos : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro h
    have h0 := congrArg (fun x : Space => x 0) h
    norm_num [z, separatorVector, firstBasis, EuclideanSpace.basisFun_apply, PiLp.add_apply,
      PiLp.smul_apply, show (0 : Fin 7) ≠ 4 by decide] at h0
  have cap : ‖z‖ ≤ 2 := by
    have h := norm_add_le (firstBasis 0) ((t / 1000) • firstBasis 4)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
      firstBasis.norm_eq_one, firstBasis.norm_eq_one, mul_one] at h
    change ‖z‖ ≤ _ at h
    linarith only [h, ht.trans parameterRadius_le_one]
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr z_pos), inv_mul_cancel₀ z_pos.ne']
  · intro x hx
    rw [real_inner_smul_left, show ⟪z, x⟫_ℝ = separator t x from separator_inner t x,
      ← div_eq_inv_mul, le_div_iff₀ z_pos]
    have h := mul_le_mul_of_nonneg_left cap (show 0 ≤ t ^ 2 / 128000 by positivity)
    linarith only [h, hull_separator ht x hx]

/-- The actual mean of all seven divided rows under the common affine law. -/
def residualMean (t : ℝ) : Space := ∑ k, weight t k • atom t (node t k)

private theorem centered_moment (t : ℝ) (d : ℕ) (e : Fin 7) :
    (∑ k, weight t k * (movingBase t ^ d * secondBase k ^ e.val -
      inputTarget d * secondTarget e.val)) =
    movingBase t ^ d * (secondTarget e.val + t * momentSlope e) -
      inputTarget d * secondTarget e.val := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, weight_sum, one_mul]
  congr 1
  rw [← weight_moment, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem residualMean_coordinate (t : ℝ) (j : Fin 7) :
    residualMean t j = if j = 0 then exposingRow (movingBase t) else
      ∑ i, overlap j i * state t i *
        (movingBase t ^ (inputPower i).val *
          (secondTarget (outputPower j).val + t * momentSlope (outputPower j)) -
          inputTarget (inputPower i).val * secondTarget (outputPower j).val) := by
  simp only [residualMean, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    atom]
  by_cases hj : j = 0
  · subst j
    simp only [if_true, node, ← Finset.sum_mul, weight_sum, one_mul]
  · simp only [if_neg hj, rawRow, node, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← centered_moment, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- Coefficients of the seven mean polynomials after dividing by `t²`, in
ascending order of degree. The expansion below checks their exact values. -/
def meanCoefficient : Matrix (Fin 7) (Fin 4) ℝ :=
  !![  27 / 51200,      729 / 4096000,              0,               0;
     4125 / 8704,      1641 / 17408,  5607 / 1392640,   243 / 4456448;
     1035 / 6592,     -(27 / 52736), -(729 / 4218880),              0;
     8985 / 26624,    7479 / 106496, 18279 / 4259840,  729 / 13631488;
    -(135 / 1616),   -(81 / 25856),              0,               0;
    -(267 / 2240),    -(81 / 8960),  -(81 / 358400),              0;
      423 / 13568,               0, -(243 / 4341760),              0]

private theorem momentSlope_in_row_order (j : Fin 7) :
    momentSlope (outputPower j) = (![0, -(125 / 408), 0, 125 / 416, 0, 1 / 14, -(15 / 424)] :
      Fin 7 → ℝ) j := by
  fin_cases j <;> rfl

set_option maxHeartbeats 600000 in
/-- Each coordinate of the actual common-law mean is exactly divisible by `t²`. -/
theorem residualMean_factor (t : ℝ) (j : Fin 7) :
    residualMean t j = t ^ 2 * ∑ d : Fin 4, meanCoefficient j d * t ^ d.val := by
  rw [residualMean_coordinate, momentSlope_in_row_order]
  by_cases hj : j = 0
  · subst j
    norm_num [meanCoefficient, exposingRow, movingBase, displacement, contactBase,
      Fin.sum_univ_succ, Matrix.cons_val]
    ring
  · rw [if_neg hj]
    fin_cases j <;>
      first | exact (hj rfl).elim
            | (norm_num [meanCoefficient, movingBase, displacement, contactBase, overlap, state,
                initial, direction, inputPower, outputPower, inputTarget, secondTarget,
                Fin.sum_univ_succ, Matrix.cons_val]; ring)

theorem mean_coefficient_budget : (∑ j, ∑ d, |meanCoefficient j d|) < 2 := by
  norm_num [meanCoefficient, Fin.sum_univ_succ, Matrix.cons_val]

private theorem norm_le_sum_abs (x : Space) : ‖x‖ ≤ ∑ j, |x j| := by
  have expand : x = ∑ j, (x j) • firstBasis j := by
    simpa only [firstBasis, EuclideanSpace.basisFun_inner] using (firstBasis.sum_repr' x).symm
  calc
    ‖x‖ = ‖∑ j, (x j) • firstBasis j‖ := congrArg norm expand
    _ ≤ ∑ j, ‖(x j) • firstBasis j‖ := norm_sum_le _ _
    _ = ∑ j, |x j| := by simp [norm_smul, Real.norm_eq_abs, firstBasis.norm_eq_one]

theorem residualMean_norm {t : ℝ} (ht : |t| ≤ parameterRadius) : ‖residualMean t‖ ≤ 2 * t ^ 2 := by
  have hsmall := ht.trans parameterRadius_le_one
  have coordinate (j : Fin 7) : |residualMean t j| ≤ t ^ 2 * ∑ d, |meanCoefficient j d| := by
    rw [residualMean_factor, abs_mul, abs_sq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hsmall)
  calc
    _ ≤ ∑ j, |residualMean t j| := norm_le_sum_abs _
    _ ≤ ∑ j, t ^ 2 * ∑ d, |meanCoefficient j d| := Finset.sum_le_sum fun j _ => coordinate j
    _ = t ^ 2 * ∑ j, ∑ d, |meanCoefficient j d| := by rw [Finset.mul_sum]
    _ ≤ 2 * t ^ 2 := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left mean_coefficient_budget.le (sq_nonneg t)

theorem residualMean_mem_hull {t : ℝ} (ht : |t| ≤ parameterRadius) : residualMean t ∈ hull t :=
  mem_convexHull_of_exists_fintype (weight t) (fun k => atom t (node t k))
    (fun k => (weight_pos ht k).le) (weight_sum t) (fun k => ⟨node t k, node_mem ht k, rfl⟩) rfl

/-- A single positive finite schedule law gives a quadratic residual on the
whole closed interval, including the zero parameter and both endpoints. -/
theorem residual_certificate {t : ℝ} (ht : |t| ≤ parameterRadius) :
    residualMean t ∈ hull t ∧ ‖residualMean t‖ ≤ 2 * t ^ 2 :=
  ⟨residualMean_mem_hull ht, residualMean_norm ht⟩

/-- The Euclidean distance is bounded above and below by the exact quadratic
comparisons on both sides of the rank change. -/
theorem quadratic_distance {t : ℝ} (ht : |t| ≤ parameterRadius) :
    t ^ 2 / 128000 ≤ infDist 0 (hull t) ∧ infDist 0 (hull t) ≤ 2 * t ^ 2 := by
  obtain ⟨hy, cap⟩ := residual_certificate ht
  obtain ⟨n, hn, gap⟩ := unit_separator ht
  refine ⟨(le_infDist ⟨residualMean t, hy⟩).mpr ?_, ?_⟩
  · intro x hx
    rw [dist_zero_left]
    calc
      t ^ 2 / 128000 ≤ ⟪n, x⟫_ℝ := gap x hx
      _ ≤ |⟪n, x⟫_ℝ| := le_abs_self _
      _ ≤ _ := by simpa only [hn, one_mul] using abs_real_inner_le_norm n x
  · simpa only [dist_zero_left] using (infDist_le_dist_of_mem (x := 0) hy).trans
      (by simpa only [dist_zero_left] using cap)

theorem strictly_exterior {t : ℝ} (hne : t ≠ 0) (ht : |t| ≤ parameterRadius) :
    (0 : Space) ∉ closure (hull t) := by
  intro h
  have pos : 0 < t ^ 2 / 128000 := div_pos (sq_pos_iff.mpr hne) (by norm_num)
  exact pos.not_ge ((quadratic_distance ht).1.trans_eq (infDist_zero_of_mem_closure h))

theorem axis_mean : residualMean 0 = 0 := by
  ext j
  simp [residualMean_factor]

theorem axis_mem_hull : (0 : Space) ∈ hull 0 := by
  simpa only [axis_mean] using residualMean_mem_hull (t := 0) (by norm_num [parameterRadius])

/-- The moving nodes leave the old exposed set linearly, and each incurs the
same quadratic height in the exposing coordinate. -/
theorem moving_node_height (t : ℝ) (k : Fin 7) :
    (node t k).1 - contactBase = (9 / 160) * t ∧
      atom t (node t k) 0 = t ^ 2 * (27 / 51200 + (729 / 4096000) * t) := by
  constructor
  · norm_num [node, movingBase, displacement, contactBase]
  · norm_num [atom_zero, node, exposingRow, movingBase, displacement, contactBase]
    ring

/-- The old face contains the origin, with exposing row `F` identically zero
on the support of the law at the axis. -/
theorem axis_boundary : (0 : Space) ∈ frontier (hull 0) := by
  refine ⟨subset_closure axis_mem_hull, ?_⟩
  intro hin
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hin)
  let x : Space := PiLp.single 2 0 (-r / 2)
  have hx : x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_div,
      abs_neg, abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hr]
  have h := hull_separator (t := 0) (by norm_num [parameterRadius]) x (ball hx)
  change (0 : ℝ) ^ 2 / 64000 ≤ x 0 + 0 / 1000 * x 4 at h
  norm_num [x] at h
  linarith only [h, hr]

private theorem cutoff_pos : 0 < cutoff := by norm_num [cutoff]

private theorem domain_compact : IsCompact (coupledBaseDomain cutoff) := by
  have eq : coupledBaseDomain cutoff =
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | cutoff ≤ p.1 * p.2} := by
    ext p
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    exact and_assoc.symm
  rw [eq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.mul continuous_snd))

private theorem atom_continuous (t : ℝ) : Continuous (atom t) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 7 => ℝ)).comp (continuous_pi fun j => ?_)
  by_cases hj : j = 0
  · simp only [if_pos hj, exposingRow]
    fun_prop
  · simp only [if_neg hj, rawRow]
    fun_prop

private theorem atom_image_nonempty (t : ℝ) :
    (atom t '' coupledBaseDomain cutoff).Nonempty := by
  have h : ((1, 1) : ℝ × ℝ) ∈ coupledBaseDomain cutoff := by
    norm_num [coupledBaseDomain, cutoff, mem_Icc]
  exact ⟨atom t (1, 1), ⟨(1, 1), h, rfl⟩⟩

/-- The report's optimized support in unit directions for the divided chart. -/
def signedMargin (t : ℝ) : ℝ :=
  sInf (contactSupport (atom t '' coupledBaseDomain cutoff) '' sphere (0 : Space) 1)

theorem signedMargin_at_axis : signedMargin 0 = 0 := by
  let S := atom 0 '' coupledBaseDomain cutoff
  have compact : IsCompact S := domain_compact.image (atom_continuous 0)
  have support (ξ : Space) := isGreatest_contactSupport compact (atom_image_nonempty 0) ξ
  have lower (ξ : Space) : 0 ≤ contactSupport S ξ := by
    simpa only [inner_zero_right] using inner_le_of_mem_contactHull
      (fun y hy => (support ξ).2 (mem_image_of_mem _ hy)) axis_mem_hull
  have upper : contactSupport S (-firstBasis 0) ≤ 0 := by
    obtain ⟨y, ⟨p, hp, rfl⟩, eq⟩ := (support (-firstBasis 0)).1
    rw [← eq, inner_neg_left, firstBasis, EuclideanSpace.basisFun_inner, atom_zero]
    exact neg_nonpos.mpr ((div_nonneg (sq_nonneg _) (by norm_num)).trans (exposing_lower hp))
  apply IsLeast.csInf_eq
  refine ⟨⟨-firstBasis 0, mem_sphere_zero_iff_norm.mpr ?_, le_antisymm upper (lower _)⟩, ?_⟩
  · rw [norm_neg, firstBasis.norm_eq_one]
  · rintro _ ⟨ξ, _, rfl⟩
    exact lower ξ

theorem signedMargin_eq_neg_infDist {t : ℝ} (hne : t ≠ 0) (ht : |t| ≤ parameterRadius) :
    signedMargin t = -infDist 0 (hull t) :=
  (isLeast_contactSupport_eq_neg_infDist (domain_compact.image (atom_continuous t))
    (atom_image_nonempty t) (fun h => strictly_exterior hne ht (subset_closure h))).csInf_eq

/-- The optimized signed margin has exact order two on both punctured sides of the axis. -/
theorem quadratic_signed_margin {t : ℝ} (ht : |t| ≤ parameterRadius) :
    t ^ 2 / 128000 ≤ -signedMargin t ∧ -signedMargin t ≤ 2 * t ^ 2 := by
  by_cases hz : t = 0
  · subst t
    simp [signedMargin_at_axis]
  · rw [signedMargin_eq_neg_infDist hz ht, neg_neg]
    exact quadratic_distance ht

/-- The actual Euler endpoint belongs to the chronological hull at deadline `-log q`. -/
def endpointFeasible (t : ℝ) : Prop :=
  let x := WithLp.toLp 2 (state t)
  eulerPair firstGenerator secondGenerator steps x ∈
    pointwiseTimeHull firstGenerator secondGenerator x (-Real.log cutoff)

theorem endpoint_feasible_of_hull {t : ℝ} (mean : (0 : Space) ∈ hull t) : endpointFeasible t := by
  obtain ⟨K, _, w, z, hw, mass, support, balanced⟩ := mem_convexHull_iff_exists_fintype.mp mean
  choose p hp ep using support
  have base (k : K) := (mem_coupledBaseDomain_iff_slice cutoff_pos).mp (hp k)
  have hu (k : K) : (p k).1 ∈ Ioc 0 1 := ⟨cutoff_pos.trans_le (base k).1.1, (base k).1.2⟩
  have hv (k : K) : (p k).2 ∈ Ioc 0 1 :=
    ⟨(div_pos cutoff_pos (hu k).1).trans_le (base k).2.1, (base k).2.2⟩
  have rows := rowResidual_of_chart_mean (lift t) (atom t) (rawRow t) (chart_factor t) p w
    (by simpa only [ep] using balanced)
  unfold endpointFeasible
  simpa only [div_one] using eulerPair_mem_pointwiseTimeHull_of_rowResidual
    firstGenerator_psd secondGenerator_psd firstBasis secondBasis
    (fun i => (inputPower i).val) (fun j => (outputPower j).val) (β := 1) (by norm_num)
    (fun i => by simpa only [one_mul] using firstGenerator_eigen i)
    (fun j => by simpa only [one_mul] using secondGenerator_eigen j)
    steps (WithLp.toLp 2 (state t)) w (fun k => (p k).1) (fun k => (p k).2) hu hv hw mass cutoff_pos
    (fun k _ => (hp k).2.2) (by simpa only [rawRow_eq_stateRowResidual] using rows)

theorem endpoint_feasible_iff_hull {t : ℝ} (ht : t ≠ 0) :
    endpointFeasible t ↔ (0 : Space) ∈ hull t := by
  refine ⟨fun feasible => ?_, endpoint_feasible_of_hull⟩
  unfold endpointFeasible at feasible
  obtain ⟨K, _, w, τ, hw, mass, times, eq⟩ := mem_pointwiseTimeHull_iff.mp feasible
  let p (k : K) := (scaledDecay 1 (τ k).1, scaledDecay 1 (τ k).2)
  have legal (k : K) : p k ∈ coupledBaseDomain cutoff :=
    (scaledDecay_pair_mem_iff (by norm_num) cutoff_pos (τ k)).mpr (by simpa only [div_one] using times k)
  have rows := (pointwise_mixture_iff_rowResidual firstGenerator_psd secondGenerator_psd
    firstBasis secondBasis (fun i => (inputPower i).val) (fun j => (outputPower j).val)
    (β := 1) (by norm_num) (fun i => by simpa only [one_mul] using firstGenerator_eigen i)
    (fun j => by simpa only [one_mul] using secondGenerator_eigen j)
    steps (WithLp.toLp 2 (state t)) w τ mass).mp eq
  exact mem_convexHull_of_exists_fintype w (fun k => atom t (p k)) hw mass
    (fun k => ⟨p k, legal k, rfl⟩) ((chart_mean_iff_raw ht p w).mpr
      (by simpa only [p, rawRow_eq_stateRowResidual] using rows))

/-- Within the certified interval, the physical deadline is feasible precisely at the axis. -/
theorem physical_quadratic_contact {t : ℝ} (ht : |t| ≤ parameterRadius) :
    endpointFeasible t ↔ t = 0 := by
  constructor
  · intro h
    by_contra hne
    exact strictly_exterior hne ht (subset_closure ((endpoint_feasible_iff_hull hne).mp h))
  · rintro rfl
    exact endpoint_feasible_of_hull axis_mem_hull

/-- info: 'Max.BackwardEulerCoupled.CurvedContact.raw_coefficient_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms raw_coefficient_rank

/-- info: 'Max.BackwardEulerCoupled.CurvedContact.global_separator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms global_separator

/-- info: 'Max.BackwardEulerCoupled.CurvedContact.residual_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_certificate

/-- info: 'Max.BackwardEulerCoupled.CurvedContact.quadratic_signed_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_signed_margin

/-- info: 'Max.BackwardEulerCoupled.CurvedContact.physical_quadratic_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physical_quadratic_contact

end

end Max.BackwardEulerCoupled.CurvedContact
