import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Order
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Coercivity

/-! # Controls on growth and endpoint comparison

In the metric `diag(1, 1 / (1 - y))`, the change of ordinate
`y ↦ 2 * (1 - √(1 - y))` makes lengths Euclidean. Two straight segments in these
coordinates can have an interior height gap greater than twice their terminal
height gap when compared at common physical progress `s = x + y`.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

open Join (GraphAdmissible GraphMinimal graphAction)

noncomputable section

/-- The Euclidean ordinate for the diagonal metric with vertical coefficient `1 / (1 - y)`. -/
def flatCoordinate (y : ℝ) : ℝ := 2 * (1 - Real.sqrt (1 - y))

theorem flatCoordinate_strictMono : StrictMonoOn flatCoordinate (Iic 1) := by
  intro y hy z hz hyz
  unfold flatCoordinate
  have h := Real.sqrt_lt_sqrt (sub_nonneg.mpr hz) (show 1 - z < 1 - y by linarith)
  linarith

/-- For positive transformed slope, the line equation determines a unique height below one. -/
theorem flatLine_root_unique {q s y z : ℝ} (hq : 0 < q) (hy : y ≤ 1) (hz : z ≤ 1)
    (hyline : flatCoordinate y = q * (s - y)) (hzline : flatCoordinate z = q * (s - z)) :
    y = z := by
  have hmono : StrictMonoOn (fun u => flatCoordinate u - q * (s - u)) (Iic 1) := by
    intro u hu v hv huv
    have hc := flatCoordinate_strictMono hu hv huv
    have hx := mul_lt_mul_of_pos_left (show s - v < s - u by linarith) hq
    change flatCoordinate u - q * (s - u) < flatCoordinate v - q * (s - v)
    linarith
  exact hmono.injOn hy hz (by rw [hyline, hzline, sub_self, sub_self])

/-- Solving the transformed line equation gives the square root of `1 - y`. -/
private def flatRoot (q s : ℝ) : ℝ := (Real.sqrt (1 + 2 * q + q ^ 2 * (1 - s)) - 1) / q

/-- Height at physical progress `s` on the transformed line of slope `q` from the origin. -/
def flatHeight (q s : ℝ) : ℝ := 1 - flatRoot q s ^ 2

private theorem flatRoot_left {q : ℝ} (hq : 0 < q) : flatRoot q 0 = 1 := by
  have he : 1 + 2 * q + q ^ 2 * (1 - 0) = (1 + q) ^ 2 := by ring
  rw [flatRoot, he, Real.sqrt_sq (by linarith : 0 ≤ 1 + q)]
  field_simp
  ring

private theorem flatRadicand_right {q X Y : ℝ} (hY : Y ≤ 1)
    (hline : flatCoordinate Y = q * X) :
    1 + 2 * q + q ^ 2 * (1 - (X + Y)) = (1 + q * Real.sqrt (1 - Y)) ^ 2 := by
  have hu := Real.sq_sqrt (sub_nonneg.mpr hY)
  calc
    _ = 1 + 2 * q + q ^ 2 * (1 - Y) - q * (q * X) := by ring
    _ = _ := by
      rw [← hline, flatCoordinate]
      linear_combination -q ^ 2 * hu

private theorem flatRoot_right {q X Y : ℝ} (hq : 0 < q) (hY : Y ≤ 1)
    (hline : flatCoordinate Y = q * X) : flatRoot q (X + Y) = Real.sqrt (1 - Y) := by
  rw [flatRoot, flatRadicand_right hY hline, Real.sqrt_sq (by positivity)]
  field_simp
  ring

private theorem flatRoot_antitone {q : ℝ} (hq : 0 < q) : Antitone (flatRoot q) := by
  intro s t hst
  unfold flatRoot
  refine (div_le_div_iff_of_pos_right hq).mpr (sub_le_sub_right (Real.sqrt_le_sqrt ?_) 1)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hst 1) (sq_nonneg q)) _

private theorem flatRadicand_pos {q X Y s : ℝ} (hq : 0 < q) (hY : Y < 1)
    (hline : flatCoordinate Y = q * X) (hs : s ≤ X + Y) :
    0 < 1 + 2 * q + q ^ 2 * (1 - s) := by
  calc
    0 < 1 + 2 * q + q ^ 2 * (1 - (X + Y)) := by
      rw [flatRadicand_right hY.le hline]
      positivity
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hs 1) (sq_nonneg q)) _

private theorem flatRoot_read {q s : ℝ} (hq : 0 < q) :
    1 + q * flatRoot q s = Real.sqrt (1 + 2 * q + q ^ 2 * (1 - s)) := by
  unfold flatRoot
  field_simp
  ring

/-- The line from the origin to the transformed endpoint stays in its physical endpoint box. -/
theorem flatHeight_on_segment {q X Y s : ℝ} (hq : 0 < q) (hY : Y < 1)
    (hline : flatCoordinate Y = q * X) (hs : s ∈ Icc 0 (X + Y)) :
    flatHeight q s ∈ Icc 0 Y ∧ s - flatHeight q s ∈ Icc 0 X ∧
      flatCoordinate (flatHeight q s) = q * (s - flatHeight q s) := by
  have hright := flatRoot_right hq hY.le hline
  have hu₁ : flatRoot q s ≤ 1 := (flatRoot_antitone hq hs.1).trans_eq (flatRoot_left hq)
  have hu₂ : Real.sqrt (1 - Y) ≤ flatRoot q s :=
    hright.symm.trans_le (flatRoot_antitone hq hs.2)
  have hu : 0 ≤ flatRoot q s := (Real.sqrt_nonneg _).trans hu₂
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hY.le)
  have hy₀ : 0 ≤ flatHeight q s := by
    unfold flatHeight
    nlinarith only [sq_le_sq' (show -(1 : ℝ) ≤ flatRoot q s by linarith) hu₁]
  have hyY : flatHeight q s ≤ Y := by
    unfold flatHeight
    nlinarith only [sq_le_sq' (show -flatRoot q s ≤ Real.sqrt (1 - Y) by
      linarith [Real.sqrt_nonneg (1 - Y)]) hu₂, hsq]
  have hsq' : (1 + q * flatRoot q s) ^ 2 = 1 + 2 * q + q ^ 2 * (1 - s) := by
    rw [flatRoot_read hq, Real.sq_sqrt (flatRadicand_pos hq hY hline hs.2).le]
  have hnull : q * (2 * (1 - flatRoot q s) - q * (s - (1 - flatRoot q s ^ 2))) = 0 := by
    linear_combination -hsq'
  have hroot : flatCoordinate (flatHeight q s) = q * (s - flatHeight q s) := by
    have he : 1 - flatHeight q s = flatRoot q s ^ 2 := by unfold flatHeight; ring
    rw [flatCoordinate, he, Real.sqrt_sq hu]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hnull).resolve_left hq.ne')
  have hlo : flatCoordinate 0 ≤ flatCoordinate (flatHeight q s) :=
    flatCoordinate_strictMono.monotoneOn (by norm_num) (hyY.trans hY.le) hy₀
  have hhi : flatCoordinate (flatHeight q s) ≤ flatCoordinate Y :=
    flatCoordinate_strictMono.monotoneOn (hyY.trans hY.le) hY.le hyY
  rw [show flatCoordinate 0 = 0 by norm_num [flatCoordinate], hroot] at hlo
  rw [hroot, hline] at hhi
  exact ⟨⟨hy₀, hyY⟩, ⟨nonneg_of_mul_nonneg_right hlo hq,
    (mul_le_mul_iff_right₀ hq).mp hhi⟩, hroot⟩

/-- The rectangular physical domain expressed in progress and height. -/
def flatRectangle (H : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 - p.2 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 H}

/-- The progress-graph length integrand of the metric `diag(1, 1 / (1 - y))`. -/
def flatLengthIntegrand (p : ℝ × ℝ) (w : ℝ) : ℝ :=
  Real.sqrt ((1 - w) ^ 2 + w ^ 2 / (1 - p.2))

private theorem flatCoordinate_hasDerivAt {y : ℝ} (hy : y < 1) :
    HasDerivAt flatCoordinate (1 / Real.sqrt (1 - y)) y := by
  have hp := Real.sqrt_pos.2 (sub_pos.2 hy)
  have hd := (((hasDerivAt_id' y).const_sub 1).sqrt (sub_ne_zero.mpr hy.ne')).const_sub 1
  have he : 2 * -((-1 : ℝ) / (2 * Real.sqrt (1 - y))) = 1 / Real.sqrt (1 - y) := by
    field_simp
  rw [← he]
  exact hd.const_mul 2

private theorem flatCoordinate_lipschitz {H : ℝ} (hH : H < 1) :
    LipschitzOnWith (1 / Real.sqrt (1 - H)).toNNReal flatCoordinate (Icc 0 H) := by
  have hD (y : ℝ) (hy : y ∈ Icc 0 H) := flatCoordinate_hasDerivAt (hy.2.trans_lt hH)
  refine (convex_Icc 0 H).lipschitzOnWith_of_nnnorm_deriv_le
    (fun y hy => (hD y hy).differentiableAt) (fun y hy => ?_)
  have hp := Real.sqrt_pos.2 (sub_pos.2 hH)
  have hpy := Real.sqrt_pos.2 (sub_pos.2 (hy.2.trans_lt hH))
  change ‖deriv flatCoordinate y‖ ≤ (1 / Real.sqrt (1 - H)).toNNReal.toReal
  rw [(hD y hy).deriv, Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hpy.le),
    Real.coe_toNNReal _ (one_div_nonneg.mpr hp.le)]
  exact one_div_le_one_div_of_le hp (Real.sqrt_le_sqrt (sub_le_sub_left hy.2 1))

private theorem flatRoot_pos {q X Y s : ℝ} (hq : 0 < q) (hY : Y < 1)
    (hline : flatCoordinate Y = q * X) (hs : s ≤ X + Y) : 0 < flatRoot q s := by
  have hh : 0 < Real.sqrt (1 - Y) := Real.sqrt_pos.2 (sub_pos.2 hY)
  rw [← flatRoot_right hq hY.le hline] at hh
  exact hh.trans_le (flatRoot_antitone hq hs)

private def flatSlope (q s : ℝ) : ℝ := q * flatRoot q s / (1 + q * flatRoot q s)

private theorem flatHeight_hasDerivAt {q X Y s : ℝ} (hq : 0 < q) (hY : Y < 1)
    (hline : flatCoordinate Y = q * X) (hs : s ≤ X + Y) :
    HasDerivAt (flatHeight q) (flatSlope q s) s := by
  have hb : HasDerivAt (fun t : ℝ => 1 + 2 * q + q ^ 2 * (1 - t)) (-(q ^ 2)) s := by
    simpa using (((hasDerivAt_id' s).const_sub 1).const_mul (q ^ 2)).const_add (1 + 2 * q)
  have hr := flatRadicand_pos hq hY hline hs
  have hd := ((((hb.sqrt hr.ne').sub_const 1).div_const q).pow 2).const_sub 1
  have hsqrt : Real.sqrt (1 + 2 * q + q ^ 2 * (1 - s)) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  rw [← flatRoot_read hq] at hsqrt
  have he : -(2 * flatRoot q s ^ ((2 : ℕ) - 1) *
      (-(q ^ 2) / (2 * Real.sqrt (1 + 2 * q + q ^ 2 * (1 - s))) / q)) = flatSlope q s := by
    rw [flatSlope, ← flatRoot_read hq]
    norm_num
    field_simp
  rw [← he]
  exact hd

private theorem flatSlope_mem {q X Y s : ℝ} (hq : 0 < q) (hY : Y < 1)
    (hline : flatCoordinate Y = q * X) (hs : s ≤ X + Y) : flatSlope q s ∈ Icc 0 1 := by
  have h := mul_pos hq (flatRoot_pos hq hY hline hs)
  have hd : 0 < 1 + q * flatRoot q s := by positivity
  exact ⟨div_nonneg h.le hd.le, (div_le_one hd).2 (by linarith)⟩

private theorem flatHeight_admissible {H q X Y : ℝ} (hq : 0 < q) (hH : H < 1)
    (hX : X ∈ Icc 0 1) (hY : Y ∈ Icc 0 H) (hline : flatCoordinate Y = q * X) :
    GraphAdmissible flatLengthIntegrand (flatRectangle H) 0 (X + Y) (flatHeight q) := by
  have hS : 0 ≤ X + Y := add_nonneg hX.1 hY.1
  have hY' : Y < 1 := hY.2.trans_lt hH
  have hd (s : ℝ) (hs : s ∈ Icc 0 (X + Y)) := flatHeight_hasDerivAt hq hY' hline hs.2
  have hrate (s : ℝ) (hs : s ∈ Icc 0 (X + Y)) := flatSlope_mem hq hY' hline hs.2
  have hmem (s : ℝ) (hs : s ∈ Icc 0 (X + Y)) := flatHeight_on_segment hq hY' hline hs
  have hlip : LipschitzOnWith 1 (flatHeight q) (Icc 0 (X + Y)) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnnorm_deriv_le
      (fun s hs => (hd s hs).differentiableAt) (fun s hs => ?_)
    change ‖deriv (flatHeight q) s‖ ≤ 1
    rw [(hd s hs).deriv, Real.norm_eq_abs, abs_of_nonneg (hrate s hs).1]
    exact (hrate s hs).2
  refine ⟨⟨1, hlip⟩, ?_, ?_, ?_, hS⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [(hd s (Ioo_subset_Icc_self hs)).deriv]
    exact hrate s (Ioo_subset_Icc_self hs)
  · intro s hs
    obtain ⟨hy, hx, -⟩ := hmem s hs
    exact ⟨⟨hx.1, hx.2.trans hX.2⟩, ⟨hy.1, hy.2.trans hY.2⟩⟩
  · have hroot : Continuous (flatRoot q) := by unfold flatRoot; fun_prop
    have hc : ContinuousOn (flatSlope q) (Icc 0 (X + Y)) := by
      have hqc := hroot.const_mul q
      exact hqc.continuousOn.div (continuous_const.add hqc).continuousOn (fun s hs =>
        (show 0 < 1 + q * flatRoot q s by
          have := flatRoot_pos hq hY' hline hs.2
          positivity).ne')
    have hdenom : ContinuousOn (fun s => 1 - flatHeight q s) (Icc 0 (X + Y)) :=
      continuousOn_const.sub hlip.continuousOn
    have hval : ContinuousOn (fun s => flatLengthIntegrand (s, flatHeight q s) (flatSlope q s))
        (Icc 0 (X + Y)) := by
      apply ContinuousOn.sqrt
      exact ((continuousOn_const.sub hc).pow 2).add
        ((hc.pow 2).div hdenom (fun s hs =>
          sub_ne_zero.mpr ((hmem s hs).1.2.trans_lt hY').ne'))
    rw [← uIcc_of_le hS] at hval
    exact (hval.congr fun s hs => by rw [(hd s (uIcc_of_le hS ▸ hs)).deriv]).intervalIntegrable

/-- The length integrand is the Euclidean norm of the velocity after flattening. -/
private theorem flatLength_eq_euclid {s y w : ℝ} (hy : y < 1) :
    flatLengthIntegrand (s, y) w = euclid (1 - w, w / Real.sqrt (1 - y)) := by
  simp only [flatLengthIntegrand, euclid, div_pow, Real.sq_sqrt (sub_nonneg.mpr hy.le)]

private theorem flatTangent_pos (q : ℝ) : 0 < euclid (1, q) := by
  exact Real.sqrt_pos.2 (by change 0 < (1 : ℝ) ^ 2 + q ^ 2; positivity)

/-- Projection of a transformed competitor onto the unit tangent of the straight segment. -/
private def flatProjection (q : ℝ) (Z : ℝ → ℝ) (s : ℝ) : ℝ :=
  (s - Z s + q * flatCoordinate (Z s)) / euclid (1, q)

private theorem flatProjection_ac {q H S : ℝ} (hH : H < 1) {Z : ℝ → ℝ}
    (hZ : GraphAdmissible flatLengthIntegrand (flatRectangle H) 0 S Z) :
    AbsolutelyContinuousOnInterval (flatProjection q Z) 0 S := by
  obtain ⟨K, hK⟩ := hZ.lipschitz
  have hB := (flatCoordinate_lipschitz hH).comp hK (fun s hs => (hZ.mem s hs).2)
  rw [← uIcc_of_le hZ.ordered] at hK hB
  have hId : AbsolutelyContinuousOnInterval (fun s : ℝ => s) 0 S :=
    (LipschitzWith.id.lipschitzOnWith (s := uIcc 0 S)).absolutelyContinuousOnInterval
  have hSum := (hId.fun_sub hK.absolutelyContinuousOnInterval).fun_add
    (hB.absolutelyContinuousOnInterval.const_mul q)
  unfold flatProjection
  simpa only [Function.comp_apply, div_eq_inv_mul] using
    hSum.const_mul (euclid (1, q))⁻¹

private theorem flatProjection_hasDerivAt {q : ℝ} {Z : ℝ → ℝ} {s w : ℝ}
    (hd : HasDerivAt Z w s) (hy : Z s < 1) :
    HasDerivAt (flatProjection q Z)
      ((1 - w + q * (w / Real.sqrt (1 - Z s))) / euclid (1, q)) s := by
  have hB := (flatCoordinate_hasDerivAt hy).comp s hd
  unfold flatProjection
  simpa [div_eq_mul_inv, mul_comm w] using
    (((hasDerivAt_id' s).sub hd).add (hB.const_mul q)).div_const (euclid (1, q))

private theorem flatProjection_le_length {q s y w : ℝ} (hy : y < 1) :
    (1 - w + q * (w / Real.sqrt (1 - y))) / euclid (1, q) ≤ flatLengthIntegrand (s, y) w := by
  have h := dot_le (1 - w, w / Real.sqrt (1 - y)) (1, q)
  change (1 - w) * 1 + (w / Real.sqrt (1 - y)) * q ≤
    euclid (1 - w, w / Real.sqrt (1 - y)) * euclid (1, q) at h
  rw [mul_one, mul_comm (w / Real.sqrt (1 - y)) q, ← flatLength_eq_euclid hy] at h
  exact (div_le_iff₀ (flatTangent_pos q)).2 h

private theorem flatProjection_eq_length {q X Y s : ℝ} (hq : 0 < q) (hY : Y < 1)
    (hline : flatCoordinate Y = q * X) (hs : s ∈ Icc 0 (X + Y)) :
    deriv (flatProjection q (flatHeight q)) s =
      flatLengthIntegrand (s, flatHeight q s) (deriv (flatHeight q) s) := by
  have hu := flatRoot_pos hq hY hline hs.2
  have hw := flatSlope_mem hq hY hline hs.2
  have hy := (flatHeight_on_segment hq hY hline hs).1.2.trans_lt hY
  have hd := flatHeight_hasDerivAt hq hY hline hs.2
  have he : Real.sqrt (1 - flatHeight q s) = flatRoot q s := by
    rw [show 1 - flatHeight q s = flatRoot q s ^ 2 by unfold flatHeight; ring, Real.sqrt_sq hu.le]
  have hvel : flatSlope q s / flatRoot q s = q * (1 - flatSlope q s) := by
    have hpos : 0 < 1 + q * flatRoot q s := by positivity
    rw [flatSlope]
    field_simp
    ring
  rw [(flatProjection_hasDerivAt hd hy).deriv, hd.deriv, flatLength_eq_euclid hy, he, hvel]
  have hpair : (1 - flatSlope q s, q * (1 - flatSlope q s)) =
      (1 - flatSlope q s) • ((1, q) : ℝ × ℝ) := by
    simp [Prod.smul_mk, smul_eq_mul, mul_comm]
  rw [hpair, euclid_smul, abs_of_nonneg (sub_nonneg.mpr hw.2)]
  apply (div_eq_iff (flatTangent_pos q).ne').2
  rw [mul_assoc, ← pow_two, euclid_sq]
  ring

/-- A feasible transformed line minimizes length over all admissible Lipschitz graphs with
its endpoints. The endpoint increment of its projection is a lower bound for every competitor. -/
theorem flatHeight_graphMinimal {H q X Y : ℝ} (hq : 0 < q) (hH : H < 1)
    (hX : X ∈ Icc 0 1) (hY : Y ∈ Icc 0 H) (hline : flatCoordinate Y = q * X) :
    GraphMinimal flatLengthIntegrand (flatRectangle H) 0 (X + Y) (flatHeight q) := by
  have hA := flatHeight_admissible hq hH hX hY hline
  refine ⟨hA, fun Z hZ hZ₀ hZ₁ => ?_⟩
  have hAac := flatProjection_ac (q := q) hH hA
  have hZac := flatProjection_ac (q := q) hH hZ
  have heq : (∫ s in 0..X + Y, deriv (flatProjection q (flatHeight q)) s) =
      graphAction flatLengthIntegrand 0 (X + Y) (flatHeight q) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hA.ordered]
    exact fun s hs => flatProjection_eq_length hq (hY.2.trans_lt hH) hline hs
  have hle : ∀ᵐ s ∂volume.restrict (Icc 0 (X + Y)),
      deriv (flatProjection q Z) s ≤ flatLengthIntegrand (s, Z s) (deriv Z s) := by
    have hDiff := hZ.ae_differentiableAt
    rw [ae_restrict_iff' measurableSet_Ioc] at hDiff
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hDiff, (volume : Measure ℝ).ae_ne 0] with s hd hs₀ hs
    have hs' : s ∈ Ioc 0 (X + Y) := ⟨lt_of_le_of_ne hs.1 hs₀.symm, hs.2⟩
    have hy := (hZ.mem s hs).2.2.trans_lt hH
    rw [(flatProjection_hasDerivAt (hd hs').hasDerivAt hy).deriv]
    exact flatProjection_le_length hy
  have hm := intervalIntegral.integral_mono_ae_restrict hA.ordered
    hZac.intervalIntegrable_deriv hZ.finite hle
  rw [hZac.integral_deriv_eq_sub] at hm
  rw [← heq, hAac.integral_deriv_eq_sub]
  simpa only [flatProjection, hZ₀, hZ₁, graphAction] using hm

/-- The two physical endpoints of the example have equal progress and a positive height gap. -/
theorem flat_amplification_endpoints :
    (1 / 2 : ℝ) + 575 / 576 = 152399 / 304704 + 528 / 529 ∧
    (575 / 576 : ℝ) - 528 / 529 = 47 / 304704 ∧ 0 < (47 / 304704 : ℝ) := by
  norm_num

private theorem flat_upper_endpoint :
    flatCoordinate (575 / 576) = (23 / 6 : ℝ) * (1 / 2) := by
  have he : (1 : ℝ) - 575 / 576 = (1 / 24) ^ 2 := by norm_num
  rw [flatCoordinate, he, Real.sqrt_sq (by norm_num : 0 ≤ (1 / 24 : ℝ))]
  norm_num

private theorem flat_lower_endpoint :
    flatCoordinate (528 / 529) = (582912 / 152399 : ℝ) * (152399 / 304704) := by
  have he : (1 : ℝ) - 528 / 529 = (1 / 23) ^ 2 := by norm_num
  rw [flatCoordinate, he, Real.sqrt_sq (by norm_num : 0 ≤ (1 / 23 : ℝ))]
  norm_num

/-- The point `(6 / 23, 3 / 4)` is on the upper line at progress `93 / 92`. -/
theorem flat_amplification_upper_sample :
    (93 / 92 : ℝ) - 3 / 4 = 6 / 23 ∧
      flatCoordinate (3 / 4) = (23 / 6 : ℝ) * (93 / 92 - 3 / 4) := by
  have he : (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 := by norm_num
  constructor
  · norm_num
  · rw [flatCoordinate, he, Real.sqrt_sq (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    norm_num

/-- The rational square test places the lower line strictly below the proposed gap threshold. -/
theorem flat_amplification_square :
    let R : ℝ := 1 - (582912 / 152399) * (6 / 23 + 2 * (47 / 304704)) / 2
    R = 1754373 / 3505177 ∧ 0 < R ∧
      R ^ 2 - (1 / 4 + 2 * (47 / 304704)) = 710757371017 / 3538444550782752 ∧
      0 < R ^ 2 - (1 / 4 + 2 * (47 / 304704)) := by
  norm_num

/-- Every lower-line root in the rectangle gives a gap strictly greater than twice the
terminal gap. -/
theorem flat_amplification_lower_root {y : ℝ} (hy : y ≤ 575 / 576)
    (hline : flatCoordinate y = (582912 / 152399 : ℝ) * (93 / 92 - y)) :
    2 * (47 / 304704 : ℝ) < 3 / 4 - y := by
  let y₀ : ℝ := 3 / 4 - 2 * (47 / 304704)
  let R : ℝ := 1 - (582912 / 152399) * (6 / 23 + 2 * (47 / 304704)) / 2
  have hsq : 1 - y₀ < R ^ 2 := by
    have hm := flat_amplification_square.2.2.2
    dsimp [R, y₀]
    linarith
  have hR : 0 < R := flat_amplification_square.2.1
  have hsqrt : Real.sqrt (1 - y₀) < R :=
    (Real.sqrt_lt (by positivity : 0 ≤ 1 - y₀) hR.le).2 hsq
  have htest : (582912 / 152399 : ℝ) * (93 / 92 - y₀) < flatCoordinate y₀ := by
    unfold flatCoordinate
    dsimp [R, y₀] at *
    linarith
  by_contra! hf
  have hm : flatCoordinate y₀ ≤ flatCoordinate y :=
    flatCoordinate_strictMono.monotoneOn (by dsimp [y₀]; norm_num)
      (hy.trans (by norm_num)) (show y₀ ≤ y by dsimp [y₀]; linarith)
  rw [hline] at hm
  have hx := mul_le_mul_of_nonneg_left (show (93 / 92 : ℝ) - y ≤ 93 / 92 - y₀ by
    dsimp [y₀]; linarith) (by norm_num : (0 : ℝ) ≤ 582912 / 152399)
  exact (not_lt_of_ge (hx.trans' hm)) htest

/-- A finite comparison at a common interior progress violates the factor-two height bound. -/
theorem flat_height_amplification :
    2 * (47 / 304704 : ℝ) < flatHeight (23 / 6) (93 / 92) -
      flatHeight (582912 / 152399) (93 / 92) := by
  have hu := flatHeight_on_segment (by norm_num : (0 : ℝ) < 23 / 6)
    (by norm_num : (575 / 576 : ℝ) < 1) flat_upper_endpoint
    (by norm_num : (93 / 92 : ℝ) ∈ Icc 0 (1 / 2 + 575 / 576))
  have hl := flatHeight_on_segment (by norm_num : (0 : ℝ) < 582912 / 152399)
    (by norm_num : (528 / 529 : ℝ) < 1) flat_lower_endpoint
    (by norm_num : (93 / 92 : ℝ) ∈ Icc 0 (152399 / 304704 + 528 / 529))
  rw [flatLine_root_unique (by norm_num : (0 : ℝ) < 23 / 6) (hu.1.2.trans (by norm_num))
    (by norm_num : (3 / 4 : ℝ) ≤ 1) hu.2.2 flat_amplification_upper_sample.2]
  exact flat_amplification_lower_root (hl.1.2.trans (by norm_num)) hl.2.2

private theorem flatHeight_left {q : ℝ} (hq : 0 < q) : flatHeight q 0 = 0 := by
  rw [flatHeight, flatRoot_left hq]
  norm_num

private theorem flatHeight_right {q X Y : ℝ} (hq : 0 < q) (hY : Y ≤ 1)
    (hline : flatCoordinate Y = q * X) : flatHeight q (X + Y) = Y := by
  rw [flatHeight, flatRoot_right hq hY hline, Real.sq_sqrt (sub_nonneg.mpr hY)]
  ring

/-- Two constrained minimizing graphs with a common start and terminal progress amplify
their positive terminal height gap by more than two at the indicated interior progress. -/
theorem flat_height_amplification_minimizers :
    ∃ upper lower : ℝ → ℝ,
      GraphMinimal flatLengthIntegrand (flatRectangle (575 / 576)) 0 (863 / 576) upper ∧
      GraphMinimal flatLengthIntegrand (flatRectangle (575 / 576)) 0 (863 / 576) lower ∧
      upper 0 = 0 ∧ lower 0 = 0 ∧
      upper (863 / 576) = 575 / 576 ∧ lower (863 / 576) = 528 / 529 ∧
      (93 / 92 : ℝ) ∈ Ioo 0 (863 / 576) ∧
      0 < upper (863 / 576) - lower (863 / 576) ∧
      2 * (upper (863 / 576) - lower (863 / 576)) < upper (93 / 92) - lower (93 / 92) := by
  have hS₀ : (863 / 576 : ℝ) = 1 / 2 + 575 / 576 := by norm_num
  have hS₁ := hS₀.trans flat_amplification_endpoints.1
  have hq₀ : (0 : ℝ) < 23 / 6 := by norm_num
  have hq₁ : (0 : ℝ) < 582912 / 152399 := by norm_num
  have hH : (575 / 576 : ℝ) < 1 := by norm_num
  have he₀ := flatHeight_right hq₀ hH.le flat_upper_endpoint
  have he₁ := flatHeight_right hq₁ (by norm_num : (528 / 529 : ℝ) ≤ 1) flat_lower_endpoint
  rw [← hS₀] at he₀
  rw [← hS₁] at he₁
  refine ⟨flatHeight (23 / 6), flatHeight (582912 / 152399), ?_, ?_, flatHeight_left hq₀,
    flatHeight_left hq₁, he₀, he₁, by norm_num, ?_, ?_⟩
  · rw [hS₀]
    exact flatHeight_graphMinimal hq₀ hH (by norm_num) (by norm_num) flat_upper_endpoint
  · rw [hS₁]
    exact flatHeight_graphMinimal hq₁ hH (by norm_num) (by norm_num) flat_lower_endpoint
  · rw [he₀, he₁, flat_amplification_endpoints.2.1]
    exact flat_amplification_endpoints.2.2
  · rw [he₀, he₁, flat_amplification_endpoints.2.1]
    exact flat_height_amplification

/-- The coefficient `(b - a) / 4` in the product bound fails with just one zero endpoint. -/
theorem product_bound_one_endpoint_counterexample :
    let h : ℝ → ℝ := fun s => s
    h 0 = 0 ∧ h 1 ≠ 0 ∧
      (∫ s in (0 : ℝ)..1, |h s * deriv h s|) = 1 / 2 ∧
      (∫ s in (0 : ℝ)..1, deriv h s ^ 2) = 1 ∧
        (1 / 4 : ℝ) * (∫ s in (0 : ℝ)..1, deriv h s ^ 2) <
          ∫ s in (0 : ℝ)..1, |h s * deriv h s| := by
  dsimp only
  have hp : (∫ s in (0 : ℝ)..1, |s|) = 1 / 2 := by
    calc
      _ = ∫ s in (0 : ℝ)..1, s := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le zero_le_one]
        intro s hs
        exact abs_of_nonneg hs.1
      _ = _ := by rw [integral_id]; norm_num
  norm_num [deriv_id'', hp]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
