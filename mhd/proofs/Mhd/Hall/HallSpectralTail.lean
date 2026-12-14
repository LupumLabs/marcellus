import Mhd.Hall.HallMidpointBranchBounds

/-!
# Inverse-square spatial tail for signed native Hall exchange

On the range of the native curl, a hard spectral cutoff and a current-norm
bound for the Riesz representative of the signed guide form give a radius for
the omitted exchange. The cutoff applies both to the omitted state and to
the omitted output of the Riesz operator. All sizes use physical cell volume.
-/

namespace Mhd.HallSpectralTail

open MeasureTheory Set
open HallAdjoint (Triple)
open HallMidpoint (abs_metricPair_le nativeSize_nonneg nativeSize_sq)
open HallTerminalObservation (nativeGuideForm nativeGuideForm_apply nativeGuideForm_eq_rate
  nativeGuideRate nativeSize)
open NativeHallGuide

variable {Site : Type*} [Fintype Site]

/-- Native exact fluctuations on this grid. -/
noncomputable abbrev ExactSector (grid : Grid Site) := LinearMap.range (curl grid)

/-- Size of the ungathered native edge current in the cell-volume pairing. -/
noncomputable abbrev currentSize (grid : Grid Site) (v : Density Site) : ℝ :=
  nativeSize grid (current grid v)

/-- Physical witnesses for a single retained mask at cutoff `K`. The
omitted-space estimate applies to every sector input, including the output
of the compressed Riesz operator. -/
structure CutoffWitness (grid : Grid Site) (K : ℝ)
    (P : ExactSector grid →ₗ[ℝ] ExactSector grid) : Prop where
  idempotent (u : ExactSector grid) : P (P u) = P u
  selfAdjoint (u v : ExactSector grid) : metricPair grid (P u) v = metricPair grid u (P v)
  currentOrthogonal (u : ExactSector grid) :
    metricPair grid (current grid ((u - P u : ExactSector grid) : Density Site))
      (current grid (P u)) = 0
  omitted (u : ExactSector grid) :
    nativeSize grid ((u - P u : ExactSector grid) : Density Site) ≤
      currentSize grid ((u - P u : ExactSector grid) : Density Site) / K

/-- The Riesz map takes its values in the same exact sector as its inputs. -/
def RepresentsGuideForm (grid : Grid Site) (k : Site → ℝ) (guide : Triple)
    (C : ExactSector grid →ₗ[ℝ] ExactSector grid) : Prop :=
  ∀ u v : ExactSector grid, nativeGuideForm grid k guide u v = metricPair grid u (C v)

private theorem omitted_orthogonal {grid : Grid Site} {K : ℝ}
    {P : ExactSector grid →ₗ[ℝ] ExactSector grid} (hP : CutoffWitness grid K P)
    (u v : ExactSector grid) :
    metricPair grid ((u - P u : ExactSector grid) : Density Site) (P v) = 0 := by
  rw [Submodule.coe_sub, metricPair_sub_left, ← hP.selfAdjoint u v,
    ← hP.selfAdjoint (P u) v, hP.idempotent, sub_self]

/-- Polarization cancels the mixed terms. Orthogonality then projects the
output of `C` onto the omitted space, with `z + P z` as its full input. -/
theorem omitted_rate_eq {grid : Grid Site} {k : Site → ℝ} {guide : Triple} {K : ℝ}
    {P C : ExactSector grid →ₗ[ℝ] ExactSector grid}
    (hP : CutoffWitness grid K P) (hC : RepresentsGuideForm grid k guide C)
    (z : ExactSector grid) :
    nativeGuideRate grid k guide z - nativeGuideRate grid k guide (P z) =
      metricPair grid ((z - P z : ExactSector grid) : Density Site)
        ((C (z + P z) - P (C (z + P z)) : ExactSector grid) : Density Site) := by
  have hsym : nativeGuideForm grid k guide (P z) z = nativeGuideForm grid k guide z (P z) := by
    rw [nativeGuideForm_apply, nativeGuideForm_apply, add_comm]
  calc
    _ = nativeGuideForm grid k guide ((z - P z : ExactSector grid) : Density Site)
        ((z + P z : ExactSector grid) : Density Site) := by
      simp only [Submodule.coe_sub, Submodule.coe_add, map_sub, LinearMap.sub_apply,
        map_add, hsym, nativeGuideForm_eq_rate]
      ring
    _ = metricPair grid ((z - P z : ExactSector grid) : Density Site) (C (z + P z)) :=
      hC (z - P z) (z + P z)
    _ = _ := by
      let w := C (z + P z)
      change metricPair grid _ (w : Density Site) = metricPair grid _ ((w : Density Site) - (P w : Density Site))
      rw [metricPair_sub_right, omitted_orthogonal hP z w, sub_zero]

private theorem orthogonal_size_sq (grid : Grid Site) {u v : Density Site}
    (horth : metricPair grid u v = 0) (t : ℝ) :
    nativeSize grid (u + t • v) ^ 2 = nativeSize grid u ^ 2 + t ^ 2 * nativeSize grid v ^ 2 := by
  have hrev : metricPair grid v u = 0 := (metricPair_comm grid v u).trans horth
  simp only [nativeSize_sq, metricPair_add_left, metricPair_add_right, metricPair_smul_left,
    metricPair_smul_right, horth, hrev]
  ring

private theorem current_square_split {grid : Grid Site} {K : ℝ}
    {P : ExactSector grid →ₗ[ℝ] ExactSector grid} (hP : CutoffWitness grid K P)
    (z : ExactSector grid) :
    currentSize grid z ^ 2 = currentSize grid ((z - P z : ExactSector grid) : Density Site) ^ 2 +
      currentSize grid (P z) ^ 2 ∧
    currentSize grid ((z + P z : ExactSector grid) : Density Site) ^ 2 =
      currentSize grid ((z - P z : ExactSector grid) : Density Site) ^ 2 +
      4 * currentSize grid (P z) ^ 2 := by
  have split (t : ℝ) :
      currentSize grid ((z - P z + t • P z : ExactSector grid) : Density Site) ^ 2 =
      currentSize grid ((z - P z : ExactSector grid) : Density Site) ^ 2 +
        t ^ 2 * currentSize grid (P z) ^ 2 := by
    simpa only [currentSize, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul] using
      orthogonal_size_sq grid (hP.currentOrthogonal z) t
  constructor
  · simpa only [one_smul, sub_add_cancel, one_pow, one_mul] using split 1
  · have hsum : z - P z + (2 : ℝ) • P z = z + P z := by module
    simpa only [hsum, show (2 : ℝ) ^ 2 = 4 by norm_num] using split 2

private theorem omitted_current_le {grid : Grid Site} {K : ℝ}
    {P : ExactSector grid →ₗ[ℝ] ExactSector grid} (hP : CutoffWitness grid K P)
    (z : ExactSector grid) :
    currentSize grid ((z - P z : ExactSector grid) : Density Site) ≤ currentSize grid z := by
  apply le_of_sq_le_sq _ (nativeSize_nonneg grid _)
  rw [(current_square_split hP z).1]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The two squared current contributions give the factor `2 / √3`. -/
theorem sharp_split_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * (x + 4 * y)) ≤ (2 / Real.sqrt 3) * (x + y) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
  nlinarith only [sq_nonneg (x - 2 * y)]

/-- A split with twice as much omitted squared current as retained squared
current attains the scalar bound for every positive scale. -/
theorem sharp_split_attained {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt ((2 * y) * (2 * y + 4 * y)) = (2 / Real.sqrt 3) * (2 * y + y) := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
  ring

private theorem current_product_le {grid : Grid Site} {K : ℝ}
    {P : ExactSector grid →ₗ[ℝ] ExactSector grid} (hP : CutoffWitness grid K P)
    (z : ExactSector grid) :
    currentSize grid ((z - P z : ExactSector grid) : Density Site) *
      currentSize grid ((z + P z : ExactSector grid) : Density Site) ≤
      (2 / Real.sqrt 3) * currentSize grid z ^ 2 := by
  obtain ⟨hfull, hsum⟩ := current_square_split hP z
  rw [← Real.sqrt_sq (mul_nonneg (nativeSize_nonneg grid _) (nativeSize_nonneg grid _)),
    mul_pow, hsum, hfull]
  exact sharp_split_bound (sq_nonneg _) (sq_nonneg _)

/-- Use the high-mode gap separately on the omitted state and on the
omitted operator output. The derivative hypothesis uses the ungathered
current on every exact-sector input. -/
theorem native_rate_tail {grid : Grid Site} {k : Site → ℝ} {guide : Triple} {K C₁ : ℝ}
    {P C : ExactSector grid →ₗ[ℝ] ExactSector grid} (hK : 0 < K) (hC₁ : 0 ≤ C₁)
    (hP : CutoffWitness grid K P) (hC : RepresentsGuideForm grid k guide C)
    (hderiv : ∀ v : ExactSector grid, currentSize grid (C v) ≤ C₁ * currentSize grid v)
    (z : ExactSector grid) :
    |nativeGuideRate grid k guide z - nativeGuideRate grid k guide (P z)| ≤
      (2 / Real.sqrt 3) * C₁ * currentSize grid z ^ 2 / K ^ 2 := by
  let r := z - P z
  let v := z + P z
  let w := C v - P (C v)
  have hout : nativeSize grid w ≤ C₁ * currentSize grid v / K :=
    (hP.omitted (C v)).trans (div_le_div_of_nonneg_right
      ((omitted_current_le hP (C v)).trans (hderiv v)) hK.le)
  calc
    _ = |metricPair grid r w| := congrArg abs (omitted_rate_eq hP hC z)
    _ ≤ nativeSize grid r * nativeSize grid w := abs_metricPair_le grid r w
    _ ≤ (currentSize grid r / K) * (C₁ * currentSize grid v / K) :=
      mul_le_mul (hP.omitted z) hout (nativeSize_nonneg grid w)
        (div_nonneg (nativeSize_nonneg grid _) hK.le)
    _ = (C₁ / K ^ 2) * (currentSize grid r * currentSize grid v) := by ring
    _ ≤ (C₁ / K ^ 2) * ((2 / Real.sqrt 3) * currentSize grid z ^ 2) :=
      mul_le_mul_of_nonneg_left (current_product_le hP z) (div_nonneg hC₁ (sq_nonneg _))
    _ = _ := by ring

/-- One spatial allowance on the entire ordered window. The signed balance
identifies the full exchange. The retained rate uses exactly the same mask
as the cutoff witness. -/
theorem native_window_tail {grid : Grid Site} {k : Site → ℝ} {guide : Triple} {K C₁ : ℝ}
    {P C : ExactSector grid →ₗ[ℝ] ExactSector grid} (hK : 0 < K) (hC₁ : 0 ≤ C₁)
    (hP : CutoffWitness grid K P) (hC : RepresentsGuideForm grid k guide C)
    (hderiv : ∀ v : ExactSector grid, currentSize grid (C v) ≤ C₁ * currentSize grid v)
    (z : ℝ → ExactSector grid) {a b E exchange : ℝ} (hab : a ≤ b)
    (hfull : IntervalIntegrable (fun t ↦ nativeGuideRate grid k guide (z t)) volume a b)
    (hretained : IntervalIntegrable (fun t ↦ nativeGuideRate grid k guide (P (z t))) volume a b)
    (hcurrent : IntervalIntegrable (fun t ↦ currentSize grid (z t) ^ 2) volume a b)
    (hbudget : (∫ t in a..b, currentSize grid (z t) ^ 2) ≤ E)
    (hbalance : exchange = ∫ t in a..b, nativeGuideRate grid k guide (z t)) :
    |exchange - (∫ t in a..b, nativeGuideRate grid k guide (P (z t)))| ≤
      (2 / Real.sqrt 3) * C₁ * E / K ^ 2 := by
  let c := (2 / Real.sqrt 3) * C₁ / K ^ 2
  rw [hbalance, ← intervalIntegral.integral_sub hfull hretained]
  calc
    _ ≤ ∫ t in a..b, |nativeGuideRate grid k guide (z t) - nativeGuideRate grid k guide (P (z t))| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, c * currentSize grid (z t) ^ 2 := by
      apply intervalIntegral.integral_mono_on hab (hfull.sub hretained).abs (hcurrent.const_mul _)
      intro t _
      exact (native_rate_tail hK hC₁ hP hC hderiv (z t)).trans_eq (by dsimp [c]; ring)
    _ = c * (∫ t in a..b, currentSize grid (z t) ^ 2) := intervalIntegral.integral_const_mul _ _
    _ ≤ c * E := mul_le_mul_of_nonneg_left hbudget (by dsimp [c]; positivity)
    _ = _ := by dsimp [c]; ring

/-- info: 'Mhd.HallSpectralTail.omitted_rate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms omitted_rate_eq

/-- info: 'Mhd.HallSpectralTail.sharp_split_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_split_bound

/-- info: 'Mhd.HallSpectralTail.sharp_split_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_split_attained

/-- info: 'Mhd.HallSpectralTail.native_rate_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_rate_tail

/-- info: 'Mhd.HallSpectralTail.native_window_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_window_tail

end Mhd.HallSpectralTail
