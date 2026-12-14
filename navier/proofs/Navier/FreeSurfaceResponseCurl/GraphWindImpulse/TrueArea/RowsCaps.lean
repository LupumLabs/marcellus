import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Enclosure

/-! Cartesian coefficient bounds for an individual active wind-impulse test. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceCellCertificate (PhaseVector)
open Projection (BasisIndex)
open Set
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The absolute coefficient sum of a depth profile on the source graph's depth range. -/
def rowComponentCap (c : Trajectory) (k : BasisIndex) (a : Fin 3) : ℚ :=
  ∑ m : Fin 3, ∑ ph : Fin 2, ∑ d : Fin (c.depthDegree + 1),
    |(basisModal c k m a ph).coeff d.val| * depthCap c ^ d.val

def rowPairingCap (c : Trajectory) (k : BasisIndex) : ℚ :=
  2 * ∑ a, tractionCap c a * rowComponentCap c k a

/-- Rational error cap in the physical covector units of the indicated test row. -/
def rowCap (c : Trajectory) (k : BasisIndex) : ℚ :=
  c.duration * (5 * slopeCap c ^ 4 / 128) * rowPairingCap c k

private theorem depthCap_nonneg (c : Trajectory) : 0 ≤ depthCap c := by
  have bound := depthCap_bound c (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) 0
  exact_mod_cast (abs_nonneg _).trans bound

private theorem tractionCap_nonneg (c : Trajectory) (a : Fin 3) : 0 ≤ tractionCap c a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem rowComponentCap_nonneg (c : Trajectory) (k : BasisIndex) (a : Fin 3) :
    0 ≤ rowComponentCap c k a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (depthCap_nonneg c) _)

theorem rowCap_nonneg (c : Trajectory) (k : BasisIndex) : 0 ≤ rowCap c k := by
  have hD : 0 ≤ c.duration := by exact_mod_cast c.duration_pos.le
  unfold rowCap rowPairingCap
  exact mul_nonneg (mul_nonneg hD (by positivity))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (tractionCap_nonneg c a) (rowComponentCap_nonneg c k a)))

private theorem physicalHeight_abs (p : Parameters) (f : Fin 3 → PhaseVector)
    (b : Fin 3 → Fin 2 → ℝ) (bounds : ∀ m ph, |f m ph| ≤ b m ph) (x : Horizontal) :
    |physicalHeight p f x| ≤ Real.sqrt 2 * ∑ m, ∑ ph, b m ph := by
  unfold physicalHeight bandHeight
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m _
  simp only [height_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (2 : ℝ)), Fin.sum_univ_two]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (bounds m 0))
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (bounds m 1))

/-- The affine traction is bounded separately on each Cartesian axis. -/
theorem applied_abs_le (c : Trajectory) (a : Fin 3) {θ : ℝ} (h : θ ∈ Icc 0 1) (x : Horizontal) :
    |c.applied θ x a| ≤ Real.sqrt 2 * (tractionCap c a : ℝ) := by
  unfold Trajectory.applied tractionCap
  push_cast [phaseCap]
  apply physicalHeight_abs
  intro m ph
  change |Trajectory.powerValue θ (c.loadCoefficient m a ph)| ≤ _
  unfold Trajectory.powerValue
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (pow_nonneg h.1 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h.1 h.2)

private theorem evalQ_abs_le {n : ℕ} {p : Polynomial ℚ} (degree : p.natDegree ≤ n)
    {r R : ℝ} (depth : |r| ≤ R) :
    |Projection.evalQ r p| ≤ ∑ d : Fin (n + 1), |(p.coeff d.val : ℝ)| * R ^ d.val := by
  have eval : Projection.evalQ r p = ∑ d : Fin (n + 1), (p.coeff d.val : ℝ) * r ^ d.val := by
    change p.eval₂ (algebraMap ℚ ℝ) r = _
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le degree), ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [eval]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) depth _) (abs_nonneg _)

/-- The real basis trace uses the normalized cosine and sine phases of the
original Cartesian modal polynomials. The depth bound applies to both sectors. -/
theorem indexedBasis_abs_le (c : Trajectory) {k : BasisIndex} (active : c.active k)
    (a : Fin 3) {θ : ℝ} (h : θ ∈ Icc 0 1) (x : Horizontal) :
    |Projection.indexedBasis c.parameters k (c.graph θ x) x a| ≤
      Real.sqrt 2 * (rowComponentCap c k a : ℝ) := by
  change |physicalVelocity c.parameters (Projection.realProfiles (basisProfile k .poloidal))
    (Projection.realProfiles (basisProfile k .transverse)) (c.graph θ x) x a| ≤ _
  rw [Projection.physicalVelocity_polynomials c.parameters c.parametersQ.depth
    c.parametersQ.fundamental rfl rfl]
  push_cast [rowComponentCap]
  exact physicalHeight_abs c.parameters _ _ (fun m ph =>
    evalQ_abs_le (basisModal_degree c active m a ph) (depthCap_bound c h x)) x

theorem rowPairing_abs_le (c : Trajectory) {k : BasisIndex} (active : c.active k)
    {θ : ℝ} (h : θ ∈ Icc 0 1) (x : Horizontal) :
    |∑ a, c.applied θ x a * Projection.indexedBasis c.parameters k (c.graph θ x) x a| ≤
      (rowPairingCap c k : ℝ) := by
  simp only [rowPairingCap, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul]
  calc
    _ ≤ (Real.sqrt 2 * (tractionCap c a : ℝ)) * (Real.sqrt 2 * (rowComponentCap c k a : ℝ)) :=
      mul_le_mul (applied_abs_le c a h x) (indexedBasis_abs_le c active a h x) (abs_nonneg _)
        ((abs_nonneg _).trans (applied_abs_le c a h x))
    _ = _ := by
      rw [show Real.sqrt 2 * (tractionCap c a : ℝ) * (Real.sqrt 2 * (rowComponentCap c k a : ℝ)) =
        Real.sqrt 2 ^ 2 * ((tractionCap c a : ℝ) * (rowComponentCap c k a : ℝ)) by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea
