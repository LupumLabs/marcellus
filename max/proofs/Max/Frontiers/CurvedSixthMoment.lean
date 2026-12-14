import Max.Frontiers.CurvedSixthMomentGeometry
import Max.Frontiers.ComplementSixthMoment
import Max.Frontiers.SixthMomentNative

/-! Exact bounds for the registered shared-edge space on the quadratic shear. -/

namespace Max.CurvedSixthMoment

open MeasureTheory Set Filter Matrix
open Max.MaskedPairing (volumeEnergy graphEnergy)
open Max.MaskedGradientPatch (gradient partialX partialY partialZ)
open Max.IndependentSlabGeometry (jacobian inverseJacobian fieldPiola fieldPiola_coordinates)
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

noncomputable section

private def leftValue (e : Fin 3 → ℝ) (x : ℝ) : ℝ := (1 - x) * e 0 + x * e 1

private def rightValue (e : Fin 3 → ℝ) (x : ℝ) : ℝ := (2 - x) * e 1 + (x - 1) * e 2

def amplitude (e : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then leftValue e x else rightValue e x

def slope (e : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then e 1 - e 0 else e 2 - e 1

def field (e : Fin 3 → ℝ) (p : Point) : Vector3 := !₂[0, amplitude e p.1, 0]

def curlField (e : Fin 3 → ℝ) (p : Point) : Vector3 := !₂[0, 0, slope e p.1]

private theorem amplitude_continuous (e : Fin 3 → ℝ) : Continuous (amplitude e) := by
  unfold amplitude
  apply Continuous.if_le (by unfold leftValue; fun_prop) (by unfold rightValue; fun_prop)
    continuous_id continuous_const
  intro x hx
  change x = 1 at hx
  subst x
  norm_num [leftValue, rightValue]

private theorem field_continuous (e : Fin 3 → ℝ) : Continuous (field e) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  rw [continuous_pi_iff]
  intro k
  fin_cases k
  · exact continuous_const
  · exact (amplitude_continuous e).comp continuous_fst
  · exact continuous_const

private theorem vector_norm_square (x y z : ℝ) : ‖!₂[x, y, z]‖ ^ 2 = x^2 + y^2 + z^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

private theorem field_norm_square (e : Fin 3 → ℝ) (p : Point) :
    ‖field e p‖ ^ 2 = amplitude e p.1 ^ 2 := by
  rw [field, vector_norm_square]
  ring

private theorem curl_norm_square (e : Fin 3 → ℝ) (p : Point) :
    ‖curlField e p‖ ^ 2 = slope e p.1 ^ 2 := by
  rw [curlField, vector_norm_square]
  ring

private theorem field_norm_sixth (e : Fin 3 → ℝ) (p : Point) :
    ‖field e p‖ ^ 6 = amplitude e p.1 ^ 6 := by
  calc
    _ = (‖field e p‖ ^ 2) ^ 3 := by rw [← pow_mul]
    _ = _ := by rw [field_norm_square, ← pow_mul]

/-- The reference mode on the left cell is covariantly mapped along the unit (y) direction. -/
theorem left_cell_pullback (e : Fin 3 → ℝ) (p : Point) (hp : p.1 ≤ 1) :
    field e (cellChart 0 p) =
      fieldPiola (p.1 / 2) !₂[0, (1 - p.1) * e 0 + p.1 * e 1, 0] := by
  simp [field, amplitude, leftValue, fieldPiola_coordinates, hp]

/-- The right cell uses the same middle coefficient at its left endpoint. -/
theorem right_cell_pullback (e : Fin 3 → ℝ) (p : Point) (hp : 0 ≤ p.1) :
    field e (cellChart 1 p) =
      fieldPiola ((1 + p.1) / 2) !₂[0, (1 - p.1) * e 1 + p.1 * e 2, 0] := by
  rcases lt_or_eq_of_le hp with positive | zero
  · have hx : ¬ (1 + p.1 ≤ 1) := by linarith
    have value : rightValue e (1 + p.1) = (1 - p.1) * e 1 + p.1 * e 2 := by
      unfold rightValue
      ring
    simp [field, amplitude, fieldPiola_coordinates, hx, value]
  · simp [← zero, field, amplitude, leftValue, fieldPiola_coordinates]

theorem shared_trace (e : Fin 3 → ℝ) (y z : ℝ) :
    field e (cellChart 0 (1, y, z)) = !₂[0, e 1, 0] ∧
    field e (cellChart 1 (0, y, z)) = !₂[0, e 1, 0] := by
  rw [left_cell_pullback _ _ le_rfl, right_cell_pullback _ _ le_rfl]
  simp [fieldPiola_coordinates]

/-- Each positively oriented unit (y)-edge has the registered circulation at both heights. -/
theorem oriented_edge_circulation (e : Fin 3 → ℝ) (i : Fin 3) (z : ℝ) :
    (∫ y in (0 : ℝ)..1, field e (chart ((i.val : ℝ), y, z)) 1) = e i := by
  have node : amplitude e (i.val : ℝ) = e i := by
    fin_cases i <;> norm_num [amplitude, leftValue, rightValue]
    rfl
  change (∫ y in (0 : ℝ)..1, amplitude e (chart ((i.val : ℝ), y, z)).1) = e i
  simp [node]

private theorem amplitude_derivative (e : Fin 3 → ℝ) {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (amplitude e) (slope e x) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have derivLeft := ((((hasDerivAt_id x).const_sub 1).mul_const (e 0)).add
      ((hasDerivAt_id x).mul_const (e 1)))
    have near : ∀ᶠ t in 𝓝 x, t ∈ Iio 1 := Iio_mem_nhds h
    have eqLeft : amplitude e =ᶠ[𝓝 x] leftValue e :=
      near.mono fun _ ht => if_pos (mem_Iio.mp ht).le
    simpa [slope, if_pos h.le, leftValue, sub_eq_add_neg, add_comm] using
      derivLeft.congr_of_eventuallyEq eqLeft
  · have derivRight := ((((hasDerivAt_id x).const_sub 2).mul_const (e 1)).add
      (((hasDerivAt_id x).sub_const 1).mul_const (e 2)))
    have near : ∀ᶠ t in 𝓝 x, t ∈ Ioi 1 := Ioi_mem_nhds h
    have eqRight : amplitude e =ᶠ[𝓝 x] rightValue e :=
      near.mono fun _ ht => if_neg (not_le.mpr (mem_Ioi.mp ht))
    simpa [slope, if_neg (not_le.mpr h), rightValue, sub_eq_add_neg, add_comm] using
      derivRight.congr_of_eventuallyEq eqRight

/-- The sole possible derivative discontinuity lies on the volume-null shared interface. -/
theorem curlField_eq_ae_curl (e : Fin 3 → ℝ) :
    curlField e =ᵐ[physicalMeasure] Max.MaskedGradientPatch.curl (field e) := by
  have hplane : volume {p : Point | p.1 = (1 : ℝ)} = 0 := by
    rw [show {p : Point | p.1 = (1 : ℝ)} = {(1 : ℝ)} ×ˢ (univ : Set (ℝ × ℝ)) by
      ext p
      simp, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hAway : ∀ᵐ p : Point ∂volume, p.1 ≠ (1 : ℝ) := ae_iff.mpr (by simpa using hplane)
  filter_upwards [ae_mono (Measure.restrict_le_self (s := domain)) hAway] with p hp
  have hderiv := (amplitude_derivative e hp).deriv
  simp [Max.MaskedGradientPatch.curl, field, curlField, partialX, partialY, partialZ, hderiv]

/-- The admitted gradients are exactly the constant-in-(x) modes obtained from multiples of (y). -/
theorem admitted_gradient (t : ℝ) (p : Point) :
    field (fun _ => t) p = gradient (fun x => t * x.2.1) p := by
  have value : amplitude (fun _ => t) p.1 = t := by
    unfold amplitude
    split <;> dsimp [leftValue, rightValue] <;> ring
  rw [field, value]
  simp [gradient, partialX, partialY, partialZ]

private theorem amplitude_integrable (e : Fin 3 → ℝ) (n : ℕ) (a b : ℝ) :
    IntegrableOn (fun p : Point => amplitude e p.1 ^ n) (slab a b) :=
  integrableOn_slab_of_continuous (((amplitude_continuous e).comp continuous_fst).pow n) a b

private theorem field_memLp (e : Fin 3 → ℝ) : MemLp (field e) 2 physicalMeasure := by
  apply (memLp_two_iff_integrable_sq_norm (field_continuous e).aestronglyMeasurable).mpr
  simp_rw [field_norm_square]
  exact amplitude_integrable e 2 0 2

private theorem field_sixth_integrable (e : Fin 3 → ℝ) :
    Integrable (fun p => ‖field e p‖ ^ 6) physicalMeasure := by
  simp_rw [field_norm_sixth]
  exact amplitude_integrable e 6 0 2

private def endpointSum (n : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), v ^ i * u ^ (n - i)

/-- Integrating the affine power leaves a polynomial in the endpoints, even at equal values. -/
private theorem integral_affine_power (n : ℕ) (a b l r : ℝ) :
    (∫ x in l..r, (a + b * x) ^ n) =
      (r - l) * endpointSum n (a + b * l) (a + b * r) / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  by_cases hb : b = 0
  · subst b
    have hsum : endpointSum n a a = ((n : ℝ) + 1) * a ^ n := by
      unfold endpointSum
      calc
        _ = ∑ i ∈ Finset.range (n + 1), a ^ n := by
          apply Finset.sum_congr rfl
          intro i hi
          have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          rw [← pow_add, Nat.add_sub_of_le hle]
        _ = _ := by simp
    simp only [zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul, hsum]
    field_simp
  · have hden : ((n : ℝ) + 1) * b ≠ 0 := mul_ne_zero hn hb
    have primitive (x : ℝ) : HasDerivAt
        (fun y => (a + b * y) ^ (n + 1) / (((n : ℝ) + 1) * b)) ((a + b * x) ^ n) x := by
      refine (((((hasDerivAt_id x).const_mul b).const_add a).pow (n + 1)).div_const _).congr_deriv ?_
      push_cast
      simp only [id_eq, mul_one]
      field_simp
    have hint : IntervalIntegrable (fun x : ℝ => (a + b * x) ^ n) volume l r :=
      (show Continuous (fun x : ℝ => (a + b * x) ^ n) by fun_prop).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive x) hint, ← sub_div]
    have diff : (a + b * r) ^ (n + 1) - (a + b * l) ^ (n + 1) =
        endpointSum n (a + b * l) (a + b * r) * (b * (r - l)) := by
      rw [← geom_sum₂_mul, endpointSum, Nat.add_sub_cancel]
      ring
    rw [diff]
    field_simp

private theorem integral_amplitude_left (e : Fin 3 → ℝ) (n : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ p in slab a b, amplitude e p.1 ^ n) =
      (b - a) * endpointSum n (leftValue e a) (leftValue e b) / ((n : ℝ) + 1) := by
  have affine (x : ℝ) : leftValue e x = e 0 + (e 1 - e 0) * x := by
    unfold leftValue
    ring
  calc
    _ = ∫ p in slab a b, leftValue e p.1 ^ n := by
      apply setIntegral_congr_fun (slab_measurable _ _)
      intro p hp
      change amplitude e p.1 ^ n = leftValue e p.1 ^ n
      rw [amplitude, if_pos ((mem_slab.mp hp).1.2.trans hb)]
    _ = _ := by
      rw [integral_slab (fun x => leftValue e x ^ n) hab]
      simp_rw [affine, integral_affine_power]

private theorem integral_amplitude_right (e : Fin 3 → ℝ) (n : ℕ) {a b : ℝ}
    (hab : a ≤ b) (ha : 1 ≤ a) :
    (∫ p in slab a b, amplitude e p.1 ^ n) =
      (b - a) * endpointSum n (rightValue e a) (rightValue e b) / ((n : ℝ) + 1) := by
  have affine (x : ℝ) : rightValue e x = (2 * e 1 - e 2) + (e 2 - e 1) * x := by
    unfold rightValue
    ring
  calc
    _ = ∫ p in slab a b, rightValue e p.1 ^ n := by
      apply setIntegral_congr_fun (slab_measurable _ _)
      intro p hp
      change amplitude e p.1 ^ n = rightValue e p.1 ^ n
      rw [amplitude, if_neg (not_le.mpr (ha.trans_lt (mem_slab.mp hp).1.1))]
    _ = _ := by
      rw [integral_slab (fun x => rightValue e x ^ n) hab]
      simp_rw [affine, integral_affine_power]

private theorem integral_amplitude_split (e : Fin 3 → ℝ) (n : ℕ) {a b : ℝ}
    (ha : a ≤ 1) (hb : 1 ≤ b) :
    (∫ p in slab a b, amplitude e p.1 ^ n) =
      (1 - a) * endpointSum n (leftValue e a) (e 1) / ((n : ℝ) + 1) +
      (b - 1) * endpointSum n (e 1) (rightValue e b) / ((n : ℝ) + 1) := by
  rw [slab_union ha hb, setIntegral_union (slab_disjoint le_rfl) (slab_measurable _ _)
    (amplitude_integrable e n a 1) (amplitude_integrable e n 1 b),
    integral_amplitude_left e n ha le_rfl, integral_amplitude_right e n hb le_rfl]
  norm_num [leftValue, rightValue]

/-- Total physical volume energy in the full three-edge space. -/
theorem volume_energy (e : Fin 3 → ℝ) :
    volumeEnergy physicalMeasure (field e) =
      ((e 0)^2 + e 0 * e 1 + 2 * (e 1)^2 + e 1 * e 2 + (e 2)^2) / 3 := by
  simp_rw [volumeEnergy, field_norm_square]
  change (∫ p in slab 0 2, amplitude e p.1 ^ 2) = _
  rw [integral_amplitude_split e 2 (by norm_num) (by norm_num)]
  norm_num [leftValue, rightValue, endpointSum, Finset.sum_range_succ]
  ring

theorem curl_energy (e : Fin 3 → ℝ) :
    volumeEnergy physicalMeasure (curlField e) = (e 1 - e 0)^2 + (e 2 - e 1)^2 := by
  simp_rw [volumeEnergy, curl_norm_square]
  change (∫ p in slab 0 2, slope e p.1 ^ 2) = _
  have leftEq : EqOn (fun p : Point => slope e p.1 ^ 2)
      (fun _ => (e 1 - e 0)^2) (slab 0 1) := by
    intro p hp
    simp [slope, (mem_slab.mp hp).1.2]
  have rightEq : EqOn (fun p : Point => slope e p.1 ^ 2)
      (fun _ => (e 2 - e 1)^2) (slab 1 2) := by
    intro p hp
    simp [slope, not_le.mpr (mem_slab.mp hp).1.1]
  have leftInt := (integrableOn_slab_of_continuous continuous_const 0 1).congr_fun
    leftEq.symm (slab_measurable _ _)
  have rightInt := (integrableOn_slab_of_continuous continuous_const 1 2).congr_fun
    rightEq.symm (slab_measurable _ _)
  rw [slab_union (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2),
    setIntegral_union (slab_disjoint le_rfl) (slab_measurable _ _) leftInt rightInt,
    setIntegral_congr_fun (slab_measurable _ _) leftEq,
    setIntegral_congr_fun (slab_measurable _ _) rightEq]
  norm_num [Measure.real, slab_volume, smul_eq_mul]

/-- The graph energy uses the unit physical length and the admitted curls. -/
def graph (e : Fin 3 → ℝ) : ℝ := graphEnergy physicalMeasure 1 (field e) (curlField e)

def sixth (e : Fin 3 → ℝ) : ℝ := ∫ p, ‖field e p‖ ^ 6 ∂physicalMeasure

def constraintRow (e : Fin 3 → ℝ) : ℝ := e 0 / 2 + e 1 + e 2 / 2

/-- This is the orthogonal complement to the admitted gradient of (y). -/
def InComplement (e : Fin 3 → ℝ) : Prop :=
  (∫ p, ⟪field (fun _ => 1) p, field e p⟫_ℝ ∂physicalMeasure) = 0

private theorem inner_amplitude (e : Fin 3 → ℝ) (p : Point) :
    ⟪field (fun _ => 1) p, field e p⟫_ℝ = amplitude e p.1 := by
  have unit : field (fun _ => 1) p = !₂[0, (1 : ℝ), 0] := by
    rw [admitted_gradient]
    simp [gradient, partialX, partialY, partialZ]
  rw [unit, field, PiLp.inner_apply, Fin.sum_univ_three]
  simp

theorem gradient_pairing (e : Fin 3 → ℝ) :
    (∫ p, ⟪field (fun _ => 1) p, field e p⟫_ℝ ∂physicalMeasure) = constraintRow e := by
  have integral : (∫ p, ⟪field (fun _ => 1) p, field e p⟫_ℝ ∂physicalMeasure) =
      ∫ p in slab 0 2, amplitude e p.1 ^ 1 := by
    simp [inner_amplitude, physicalMeasure, domain]
  rw [integral]
  rw [integral_amplitude_split e 1 (by norm_num) (by norm_num)]
  norm_num [leftValue, rightValue, endpointSum, Finset.sum_range_succ, constraintRow]
  ring

def coefficients (p q : ℝ) : Fin 3 → ℝ := ![p - q, -p, p + q]

/-- Both complement coordinates are free and the parametrization spans the true kernel. -/
theorem complement_iff (e : Fin 3 → ℝ) : InComplement e ↔ ∃ p q, e = coefficients p q := by
  rw [InComplement, gradient_pairing]
  constructor
  · intro h
    refine ⟨-e 1, (e 2 - e 0) / 2, ?_⟩
    funext i
    fin_cases i <;> simp [coefficients, constraintRow] at h ⊢ <;> linarith
  · rintro ⟨p, q, rfl⟩
    simp [constraintRow, coefficients]
    ring

theorem graph_coordinates (p q : ℝ) :
    graph (coefficients p q) = (26 * p^2 + 8 * q^2) / 3 := by
  rw [graph, graphEnergy, volume_energy, curl_energy]
  norm_num [coefficients, Matrix.cons_val_two]
  ring

theorem sixth_coordinates (p q : ℝ) :
    sixth (coefficients p q) = (2 * p^6 + 18 * p^4 * q^2 + 22 * p^2 * q^4 + 2 * q^6) / 7 := by
  simp_rw [sixth, field_norm_sixth]
  change (∫ x in slab 0 2, amplitude (coefficients p q) x.1 ^ 6) = _
  rw [integral_amplitude_split _ 6 (by norm_num) (by norm_num)]
  norm_num [leftValue, rightValue, endpointSum, Finset.sum_range_succ, coefficients, Matrix.cons_val_two]
  ring

def momentUpper : ℝ := 7633 / 500000

/-- The exact four-square witness for the joint residual. -/
theorem four_square_identity (p q : ℝ) :
    momentUpper * graph (coefficients p q)^3 - sixth (coefficients p q) =
      (114012907 / 11812500) * (p * (p^2 - (231 / 10000) * q^2))^2 +
      (138750773839 / 19687500000) * (q * (p^2 - (231 / 10000) * q^2))^2 +
      (42567450427 / 393750000000000) * (p * q^2)^2 +
      (80359871531363 / 5906250000000000000) * (q^3)^2 := by
  rw [graph_coordinates, sixth_coordinates, momentUpper]
  ring

theorem physical_sixth_bound (e : Fin 3 → ℝ) (he : InComplement e) :
    sixth e ≤ momentUpper * graph e ^ 3 := by
  obtain ⟨p, q, rfl⟩ := (complement_iff e).mp he
  apply sub_nonneg.mp
  rw [four_square_identity]
  positivity

private theorem graph_nonnegative (e : Fin 3 → ℝ) : 0 ≤ graph e :=
  add_nonneg (Max.MaskedPairing.volumeEnergy_nonnegative _ _)
    (mul_nonneg (sq_nonneg _) (Max.MaskedPairing.volumeEnergy_nonnegative _ _))

open Aeneas Aeneas.Std Result MaxSixthMomentSource

private def momentWord : Ratio := ⟨7633#u16, 15625#u16, (-5)#i8⟩
private def volumeWord : Ratio := ⟨1#u16, 1#u16, 0#i8⟩
private def alphaWord : Ratio := ⟨1#u16, 1#u16, (-2)#i8⟩

theorem cube_certified : check_cube momentWord volumeWord alphaWord = ok .Certified := rfl

open Max.SixthMomentNative in
theorem cube_check : momentUpper * (1 : ℝ)^2 ≤ (1 / 4 : ℝ)^3 := by
  have h := ((check_cube_certified_iff momentWord volumeWord alphaWord).mp cube_certified).2
  have hm : decode momentWord = momentUpper := by
    norm_num [decode, momentWord, momentUpper, show (7633#u16 : U16).val = 7633 from rfl,
      show (15625#u16 : U16).val = 15625 from rfl, show ((-5)#i8 : I8).val = -5 from rfl]
  have hv : decode volumeWord = 1 := by
    norm_num [decode, volumeWord, show (1#u16 : U16).val = 1 from rfl,
      show (0#i8 : I8).val = 0 from rfl]
  have ha : decode alphaWord = 1 / 4 := by
    norm_num [decode, alphaWord, show (1#u16 : U16).val = 1 from rfl,
      show ((-2)#i8 : I8).val = -2 from rfl]
  simpa only [hm, hv, ha] using h

def restrictedEnergy (cover : Set Point) (e : Fin 3 → ℝ) : ℝ :=
  volumeEnergy (physicalMeasure.restrict cover) (field e)

/-- The scalar native check certifies every cover of volume at most one for this space. -/
theorem unit_cover_bound (e : Fin 3 → ℝ) (he : InComplement e) (cover : Set Point)
    (hcover : physicalMeasure.real cover ≤ 1) :
    restrictedEnergy cover e ≤ (1 / 4) * graph e := by
  have finiteDomain : physicalMeasure Set.univ < ∞ := by
    rw [physicalMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter, domain, slab_volume]
    exact ENNReal.ofReal_lt_top
  have finiteCover : physicalMeasure cover < ∞ :=
    (measure_mono (subset_univ cover)).trans_lt finiteDomain
  exact Max.ComplementSixthMoment.restrictedVolumeEnergy_le_of_sixthMoment
    finiteCover hcover (field_memLp e) (field_sixth_integrable e) (physical_sixth_bound e he)
    (by norm_num [momentUpper]) (graph_nonnegative e) (by norm_num) cube_check

/-- An admitted vector witnesses failure of the sixth-moment target (1/1000). -/
theorem moment_lower_witness :
    InComplement (coefficients 3 20) ∧
    0 < graph (coefficients 3 20) ∧
    sixth (coefficients 3 20) / graph (coefficients 3 20)^3 = 2163572883 / 141732326764 ∧
    (1 / 1000) * graph (coefficients 3 20)^3 < sixth (coefficients 3 20) := by
  refine ⟨(complement_iff _).mpr ⟨3, 20, rfl⟩, ?_, ?_, ?_⟩ <;>
    norm_num [graph_coordinates, sixth_coordinates]

private theorem central_subset : central ⊆ domain := slab_mono (by norm_num) (by norm_num)

private theorem outer_left_subset : slab 0 (1 / 2) ⊆ domain :=
  slab_mono le_rfl (by norm_num)

private theorem outer_right_subset : slab (3 / 2) 2 ⊆ domain :=
  slab_mono (by norm_num) le_rfl

private theorem outer_subset : outer ⊆ domain :=
  union_subset outer_left_subset outer_right_subset

theorem central_volume : physicalMeasure.real central = 1 := by
  have measurable : MeasurableSet central := slab_measurable _ _
  rw [physicalMeasure, measureReal_restrict_apply measurable,
    inter_eq_left.mpr central_subset, Measure.real, central, slab_volume]
  norm_num

theorem outer_volume : physicalMeasure.real outer = 1 := by
  have measurable : MeasurableSet outer := (slab_measurable _ _).union (slab_measurable _ _)
  rw [physicalMeasure, measureReal_restrict_apply measurable,
    inter_eq_left.mpr outer_subset, Measure.real, outer,
    measure_union (slab_disjoint (by norm_num)) (slab_measurable _ _), slab_volume, slab_volume,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  norm_num

theorem central_energy_coordinates (p q : ℝ) :
    restrictedEnergy central (coefficients p q) = p^2 / 3 + q^2 / 12 := by
  rw [restrictedEnergy, physicalMeasure, Measure.restrict_restrict_of_subset central_subset]
  simp_rw [volumeEnergy, field_norm_square, central]
  rw [integral_amplitude_split _ 2 (by norm_num) (by norm_num)]
  norm_num [leftValue, rightValue, endpointSum, Finset.sum_range_succ, coefficients, Matrix.cons_val_two]
  ring

theorem outer_energy_coordinates (p q : ℝ) :
    restrictedEnergy outer (coefficients p q) = p^2 / 3 + 7 * q^2 / 12 := by
  rw [restrictedEnergy, physicalMeasure, Measure.restrict_restrict_of_subset outer_subset]
  simp_rw [volumeEnergy, field_norm_square, outer]
  rw [setIntegral_union (slab_disjoint (by norm_num)) (slab_measurable _ _)
    (amplitude_integrable _ 2 0 (1 / 2)) (amplitude_integrable _ 2 (3 / 2) 2),
    integral_amplitude_left _ 2 (by norm_num) (by norm_num),
    integral_amplitude_right _ 2 (by norm_num) (by norm_num)]
  norm_num [leftValue, rightValue, endpointSum, Finset.sum_range_succ, coefficients, Matrix.cons_val_two]
  ring

theorem central_bound (e : Fin 3 → ℝ) (he : InComplement e) :
    restrictedEnergy central e ≤ (1 / 26) * graph e := by
  obtain ⟨p, q, rfl⟩ := (complement_iff e).mp he
  rw [central_energy_coordinates, graph_coordinates]
  nlinarith [sq_nonneg q]

theorem outer_bound (e : Fin 3 → ℝ) (he : InComplement e) :
    restrictedEnergy outer e ≤ (7 / 32) * graph e := by
  obtain ⟨p, q, rfl⟩ := (complement_iff e).mp he
  rw [outer_energy_coordinates, graph_coordinates]
  nlinarith [sq_nonneg p]

theorem cover_bound_sharpness :
    restrictedEnergy central (coefficients 1 0) / graph (coefficients 1 0) = 1 / 26 ∧
    restrictedEnergy outer (coefficients 0 1) / graph (coefficients 0 1) = 7 / 32 := by
  norm_num [central_energy_coordinates, outer_energy_coordinates, graph_coordinates]

/-- Covers of the same physical volume give opposite decisions at (1/10). -/
theorem equal_volume_cover_decisions :
    physicalMeasure.real central = 1 ∧ physicalMeasure.real outer = 1 ∧
    (∀ e : Fin 3 → ℝ, InComplement e → restrictedEnergy central e ≤ (1 / 10) * graph e) ∧
    InComplement (coefficients 0 1) ∧
    (1 / 10) * graph (coefficients 0 1) < restrictedEnergy outer (coefficients 0 1) := by
  refine ⟨central_volume, outer_volume, ?_, (complement_iff _).mpr ⟨0, 1, rfl⟩, ?_⟩
  · intro e he
    exact (central_bound e he).trans (mul_le_mul_of_nonneg_right (by norm_num) (graph_nonnegative e))
  · norm_num [outer_energy_coordinates, graph_coordinates]

/-- The registered mask is positive on the left of the center cover and negative on its right. -/
def signedAction (e : Fin 3 → ℝ) : ℝ :=
  (∫ p in slab (1 / 2) 1, ⟪field (fun _ => 1) p, field e p⟫_ℝ) -
    ∫ p in slab 1 (3 / 2), ⟪field (fun _ => 1) p, field e p⟫_ℝ

theorem signed_action_coordinates (p q : ℝ) : signedAction (coefficients p q) = -q / 4 := by
  rw [signedAction]
  have leftInt : (∫ x in slab (1 / 2) 1, ⟪field (fun _ => 1) x, field (coefficients p q) x⟫_ℝ) =
      ∫ x in slab (1 / 2) 1, amplitude (coefficients p q) x.1 ^ 1 := by simp [inner_amplitude]
  have rightInt : (∫ x in slab 1 (3 / 2), ⟪field (fun _ => 1) x, field (coefficients p q) x⟫_ℝ) =
      ∫ x in slab 1 (3 / 2), amplitude (coefficients p q) x.1 ^ 1 := by simp [inner_amplitude]
  rw [leftInt, rightInt, integral_amplitude_left _ 1 (by norm_num) le_rfl,
    integral_amplitude_right _ 1 (by norm_num) le_rfl]
  norm_num [leftValue, rightValue, endpointSum, Finset.sum_range_succ, coefficients, Matrix.cons_val_two]
  ring

theorem registered_signed_decision :
    let action := signedAction (coefficients 0 1)
    let debitSq :=
      action^2 / (volumeEnergy physicalMeasure (field (fun _ => 1)) * graph (coefficients 0 1));
    -action = 1 / 4 ∧ debitSq = 3 / 256 ∧ (1 / 10 : ℝ)^2 < debitSq ∧ debitSq ≤ (1 / 9 : ℝ)^2 := by
  norm_num [signed_action_coordinates, graph_coordinates, volume_energy]

end

end Max.CurvedSixthMoment

/-- info: 'Max.CurvedSixthMoment.curlField_eq_ae_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSixthMoment.curlField_eq_ae_curl

/-- info: 'Max.CurvedSixthMoment.unit_cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSixthMoment.unit_cover_bound

/-- info: 'Max.CurvedSixthMoment.moment_lower_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSixthMoment.moment_lower_witness

/-- info: 'Max.CurvedSixthMoment.equal_volume_cover_decisions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSixthMoment.equal_volume_cover_decisions

/-- info: 'Max.CurvedSixthMoment.registered_signed_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSixthMoment.registered_signed_decision
