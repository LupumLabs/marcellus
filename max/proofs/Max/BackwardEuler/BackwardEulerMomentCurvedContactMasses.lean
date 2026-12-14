import Max.BackwardEuler.BackwardEulerPointwiseDual

/-! # Exact schedule law for the seven-dimensional quadratic contact -/

namespace Max.BackwardEulerCoupled.CurvedContact

open Set

set_option autoImplicit false
noncomputable section

/-- The closed parameter interval is `[-parameterRadius, parameterRadius]`. -/
def parameterRadius : ℝ := 1 / 100000000000

def cutoff : ℝ := 3 / 5

def contactBase : ℝ := 3 / 4

def displacement : ℝ := (3 / 2) * (3 / 5 - contactBase ^ 2)

def movingBase (t : ℝ) : ℝ := contactBase + displacement * t

/-- Fixed second bases, `1 - y / 100` for `y = (0, 4/5, 1, 3, 7/2, 7, 8)`. -/
def secondBase : Fin 7 → ℝ := ![1, 124 / 125, 99 / 100, 97 / 100, 193 / 200, 93 / 100, 23 / 25]

def node (t : ℝ) (k : Fin 7) : ℝ × ℝ := (movingBase t, secondBase k)

def secondTarget (e : ℕ) : ℝ := (1 + (e : ℝ) / 100)⁻¹

/-- Moment derivatives in order of ascending output exponent. -/
def momentSlope : Fin 7 → ℝ := ![0, 0, -(125 / 408), 0, 125 / 416, 1 / 14, -(15 / 424)]

/-- The baseline masses solving the moment equations at the fixed nodes. -/
def baseMass : Fin 7 → ℝ := ![
  583600131 / 2458509781,
  10039989453125 / 30290653921671,
  5352831040 / 17911999833,
  920294720 / 9382476103,
  942954536960 / 30468311715933,
  10892643200 / 3886903963761,
  706869455 / 1450871986473]

/-- The mass derivatives solving the second moment system on the same nodes. -/
def massSlope : Fin 7 → ℝ := ![
  -(14644553492265625 / 34031088),
  116867578968505859375 / 23293783656,
  -(26502295628875000 / 5165433),
  14908033835968750 / 8117109,
  -(3925241672936000000 / 2928800511),
  92161185858906250 / 1120898961,
  -(77436310752078125 / 2231467056)]

def weight (t : ℝ) (k : Fin 7) : ℝ := baseMass k + t * massSlope k

/-- Direct verification of both rational moment systems. -/
theorem mass_systems (e : Fin 7) :
    (∑ k, baseMass k * secondBase k ^ e.val) = secondTarget e.val ∧
    (∑ k, massSlope k * secondBase k ^ e.val) = momentSlope e := by
  fin_cases e <;>
    norm_num [baseMass, massSlope, secondBase, secondTarget, momentSlope, Fin.sum_univ_succ,
      Matrix.cons_val]

/-- The affine masses give every required output moment for the same law. -/
theorem weight_moment (t : ℝ) (e : Fin 7) :
    (∑ k, weight t k * secondBase k ^ e.val) = secondTarget e.val + t * momentSlope e := by
  simp_rw [weight, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    (mass_systems e).1, (mass_systems e).2]

theorem weight_sum (t : ℝ) : ∑ k, weight t k = 1 := by
  simpa [secondTarget, momentSlope] using weight_moment t 0

/-- Every mass stays positive on the whole closed parameter interval. -/
theorem weight_pos {t : ℝ} (ht : |t| ≤ parameterRadius) (k : Fin 7) : 0 < weight t k := by
  have strict : parameterRadius * |massSlope k| < baseMass k := by
    fin_cases k <;> norm_num [parameterRadius, massSlope, baseMass, Matrix.cons_val]
  have h := (abs_le.mp ((abs_mul t (massSlope k)).trans_le
      (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))).1
  unfold weight
  linarith only [strict, h]

/-- Both coordinate bounds and the product cutoff hold for every moving node. -/
theorem node_mem {t : ℝ} (ht : |t| ≤ parameterRadius) (k : Fin 7) :
    node t k ∈ coupledBaseDomain cutoff := by
  have hc : 0 ≤ displacement := by norm_num [displacement, contactBase]
  have lower : contactBase - displacement * parameterRadius ≤ movingBase t := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hc
    unfold movingBase
    linarith only [h]
  have upper : movingBase t ≤ contactBase + displacement * parameterRadius := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hc
    unfold movingBase
    linarith only [h]
  have hv : secondBase k ∈ Icc (0 : ℝ) 1 := by
    fin_cases k <;> norm_num [secondBase, Matrix.cons_val, mem_Icc]
  have product : cutoff ≤ (contactBase - displacement * parameterRadius) * secondBase k := by
    fin_cases k <;>
      norm_num [cutoff, contactBase, displacement, parameterRadius, secondBase, Matrix.cons_val]
  have base_lower : 0 ≤ contactBase - displacement * parameterRadius := by
    norm_num [contactBase, displacement, parameterRadius]
  exact ⟨⟨base_lower.trans lower,
    upper.trans (by norm_num [contactBase, displacement, parameterRadius])⟩,
    hv, product.trans (mul_le_mul_of_nonneg_right lower hv.1)⟩

/-- info: 'Max.BackwardEulerCoupled.CurvedContact.mass_systems' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mass_systems

end

end Max.BackwardEulerCoupled.CurvedContact
