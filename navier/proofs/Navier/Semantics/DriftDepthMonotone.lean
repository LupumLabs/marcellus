import Navier.Semantics.DriftDepthMonotoneGaussian
import Navier.Semantics.DriftDepthMonotoneMaximum
import Navier.Semantics.DriftShearBound

/-! The Gaussian cumulative envelope for a smooth absorbing slab. -/

namespace Navier.Semantics.DriftDepthMonotone

open Real Set MeasureTheory Filter
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

private def fraction (B : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := W t y / B t

private def defect (B : ℝ → ℝ) (W U : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  y * U t y - B t * envelope (fraction B W t y)

private def defect_y (B : ℝ → ℝ) (W U Uy : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  y * Uy t y + (1 - envelopePrime (fraction B W t y)) * U t y

private def defect_yy (B : ℝ → ℝ) (W U Uy Uyy : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  y * Uyy t y + (2 - envelopePrime (fraction B W t y)) * Uy t y -
    envelopeSecond (fraction B W t y) / B t * U t y ^ 2

private def defect_t (B q : ℝ → ℝ) (W Uy Uyy K Ky : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  y * (Ky t y * Uy t y + K t y * Uyy t y) -
    envelopePrime (fraction B W t y) * K t y * Uy t y -
    q t * injectionFactor (fraction B W t y)

/-- The reserved cumulative inequality at one time. -/
def ReservedEnvelope (h B : ℝ) (W U : ℝ → ℝ) : Prop :=
  ∀ y ∈ Icc 0 h, y * U y ≤ B * envelope (W y / B)

/-- The reserved comparison for nonnegative data on the closed strip.
The supplied cumulative equation includes the prescribed surface flux in q.
The time derivatives are from the current stage, including its right endpoint. -/
theorem preserve_reserved_envelope {h T : ℝ} {Q q : ℝ → ℝ} {W U Uy Uyy K Ky : ℝ → ℝ → ℝ}
    (depth : 0 < h) (reserve : ℝ) (reserve_pos : 0 < reserve)
    (contQ : ContinuousOn Q (Icc 0 T))
    (contW : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (Icc 0 T ×ˢ Icc 0 h))
    (contU : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Icc 0 T ×ˢ Icc 0 h))
    (mass : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, 0 ≤ W t y ∧ W t y ≤ Q t)
    (surface : ∀ t ∈ Icc 0 T, W t 0 = 0) (bed : ∀ t ∈ Icc 0 T, U t h = 0)
    (initial : ReservedEnvelope h (Q 0 + reserve) (W 0) (U 0))
    (positiveU : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, 0 ≤ U t y)
    (positiveQ : ∀ t ∈ Ioc 0 T, 0 ≤ q t)
    (positiveK : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, 0 ≤ K t y)
    (monotoneK : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, 0 ≤ Ky t y)
    (timeQ : ∀ t ∈ Ioc 0 T, HasDerivWithinAt Q (q t) (Icc 0 t) t)
    (timeW : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
      HasDerivWithinAt (fun s => W s y) (q t + K t y * Uy t y) (Icc 0 t) t)
    (timeU : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
      HasDerivWithinAt (fun s => U s y) (Ky t y * Uy t y + K t y * Uyy t y) (Icc 0 t) t)
    (depthW : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (W t) (U t y) y)
    (depthU : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (U t) (Uy t y) y)
    (depthUy : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (Uy t) (Uyy t y) y) :
    ∀ t ∈ Icc 0 T, ReservedEnvelope h (Q t + reserve) (W t) (U t) := by
  let B t := Q t + reserve
  let D := defect B W U
  have bpos {t y : ℝ} (ht : t ∈ Icc 0 T) (hy : y ∈ Icc 0 h) : 0 < B t := by
    exact add_pos_of_nonneg_of_pos ((mass t ht y hy).1.trans (mass t ht y hy).2) reserve_pos
  have unit {t y : ℝ} (ht : t ∈ Icc 0 T) (hy : y ∈ Icc 0 h) : fraction B W t y ∈ Ico 0 1 :=
    ⟨div_nonneg (mass t ht y hy).1 (bpos ht hy).le, (div_lt_one (bpos ht hy)).mpr
      ((mass t ht y hy).2.trans_lt (lt_add_of_pos_right _ reserve_pos))⟩
  have nonneg {t y : ℝ} (ht : t ∈ Icc 0 T) (hy : y ∈ Icc 0 h) :
      0 ≤ B t * envelope (fraction B W t y) :=
    mul_nonneg (bpos ht hy).le (envelope_nonneg (unit ht hy).1 (unit ht hy).2)
  have cjB : ContinuousOn (fun p : ℝ × ℝ => B p.1) (Icc 0 T ×ˢ Icc 0 h) :=
    (contQ.comp continuous_fst.continuousOn fun _ hp => hp.1).add continuousOn_const
  have cjfrac : ContinuousOn (fun p : ℝ × ℝ => fraction B W p.1 p.2) (Icc 0 T ×ˢ Icc 0 h) :=
    contW.div cjB fun _ hp => (bpos hp.1 hp.2).ne'
  have cenv : ContinuousOn envelope (Ico 0 1) :=
    fun _ hw => (hasDerivAt_envelope hw.1 hw.2).continuousAt.continuousWithinAt
  have cjD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc 0 T ×ˢ Icc 0 h) :=
    (continuous_snd.continuousOn.mul contU).sub
      (cjB.mul (cenv.comp cjfrac fun _ hp => unit hp.1 hp.2))
  have Dinitial (y : ℝ) (hy : y ∈ Icc 0 h) : D 0 y ≤ 0 := by
    exact sub_nonpos.mpr (initial y hy)
  have inside {t y : ℝ} (ht : t ∈ Ioc 0 T) (hy : y ∈ Ioo 0 h) :
      fraction B W t y ∈ Ico 0 1 := unit ⟨ht.1.le, ht.2⟩ ⟨hy.1.le, hy.2.le⟩
  have Bpos {t y : ℝ} (ht : t ∈ Ioc 0 T) (hy : y ∈ Ioo 0 h) : 0 < B t :=
    bpos ⟨ht.1.le, ht.2⟩ ⟨hy.1.le, hy.2.le⟩
  have dfrac (t : ℝ) (ht : t ∈ Ioc 0 T) (y : ℝ) (hy : y ∈ Ioo 0 h) :
      HasDerivAt (fraction B W t) (U t y / B t) y := (depthW t ht y hy).div_const (B t)
  have Dy (t : ℝ) (ht : t ∈ Ioc 0 T) (y : ℝ) (hy : y ∈ Ioo 0 h) :
      HasDerivAt (D t) (defect_y B W U Uy t y) y := by
    have hw := inside ht hy
    have dH := (hasDerivAt_envelope hw.1 hw.2).comp y (dfrac t ht y hy)
    refine (((hasDerivAt_id' y).mul (depthU t ht y hy)).sub (dH.const_mul (B t))).congr_deriv ?_
    dsimp only [id, defect_y]
    field_simp [(Bpos ht hy).ne']
    ring
  have Dyy (t : ℝ) (ht : t ∈ Ioc 0 T) (y : ℝ) (hy : y ∈ Ioo 0 h) :
      HasDerivAt (defect_y B W U Uy t) (defect_yy B W U Uy Uyy t y) y := by
    have hw := inside ht hy
    have dH := (hasDerivAt_envelopePrime hw.1 hw.2).comp y (dfrac t ht y hy)
    refine (((hasDerivAt_id' y).mul (depthUy t ht y hy)).add
      ((dH.const_sub 1).mul (depthU t ht y hy))).congr_deriv ?_
    dsimp only [id, Function.comp_apply, defect_yy]
    ring
  have Dt (t : ℝ) (ht : t ∈ Ioc 0 T) (y : ℝ) (hy : y ∈ Ioo 0 h) :
      HasDerivWithinAt (fun s => D s y) (defect_t B q W Uy Uyy K Ky t y) (Icc 0 t) t := by
    have hw := inside ht hy
    have dB : HasDerivWithinAt B (q t) (Icc 0 t) t := (timeQ t ht).add_const reserve
    have dw := (timeW t ht y hy).div dB (Bpos ht hy).ne'
    have dH := (hasDerivAt_envelope hw.1 hw.2).comp_hasDerivWithinAt t dw
    refine (((timeU t ht y hy).const_mul y).sub (dB.mul dH)).congr_deriv ?_
    dsimp only [Function.comp_apply, defect_t, injectionFactor, fraction]
    rw [show ((fun s => W s y) / B) t = W t y / B t from rfl]
    field_simp [(Bpos ht hy).ne']
    ring
  have interior (t : ℝ) (ht : t ∈ Ioc 0 T) (y : ℝ) (hy : y ∈ Ioo 0 h)
      (positive : 0 < D t y) (zero : defect_y B W U Uy t y = 0)
      (concave : defect_yy B W U Uy Uyy t y ≤ 0) : defect_t B q W Uy Uyy K Ky t y ≤ 0 := by
    let w := fraction B W t y
    have hw := inside ht hy
    have bp := Bpos ht hy
    have u₀ := positiveU t ⟨ht.1.le, ht.2⟩ y ⟨hy.1.le, hy.2.le⟩
    have k₀ := positiveK t ht y hy
    have scale : y * Uy t y = (envelopePrime w - 1) * U t y := by
      change y * Uy t y + (1 - envelopePrime w) * U t y = 0 at zero
      linarith
    have identity := envelope_identity w
    have formula : defect_t B q W Uy Uyy K Ky t y =
        K t y * defect_yy B W U Uy Uyy t y +
        (K t y * envelopeSecond w * U t y / (B t * y)) * D t y +
        Ky t y * (envelopePrime w - 1) * U t y - q t * injectionFactor w := by
      have uy : Uy t y = (envelopePrime w - 1) * U t y / y := (eq_div_iff hy.1.ne').mpr
        (by rw [← mul_comm y]; exact scale)
      unfold defect_t defect_yy injectionFactor
      change _ = _ + _ * (y * U t y - B t * envelope w) + _ - _
      rw [uy]
      field_simp [bp.ne', hy.1.ne']
      linear_combination K t y * U t y * (B t) * identity
    rw [formula]
    have diffusion := mul_nonpos_of_nonneg_of_nonpos k₀ concave
    have reaction : (K t y * envelopeSecond w * U t y / (B t * y)) * D t y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos k₀ (envelopeSecond_nonpos hw.1 hw.2)) u₀)
        (mul_nonneg bp.le hy.1.le)) positive.le
    have depth_order := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (monotoneK t ht y hy) (sub_nonpos.mpr (envelopePrime_le w))) u₀
    have forcing := mul_nonneg (positiveQ t ht) (injectionFactor_nonneg hw.1 hw.2)
    linarith
  have all := slab_nonpos cjD Dinitial
    (fun t ht => by simp [D, defect, fraction, surface t ht, envelope_zero])
    (fun t ht => by
      have hh : h ∈ Icc (0 : ℝ) h := ⟨depth.le, le_rfl⟩
      simpa only [D, defect, bed t ht, mul_zero, sub_nonpos, fraction] using nonneg ht hh)
    Dt Dy Dyy interior
  intro t ht y hy
  exact sub_nonpos.mp (all t ht y hy)

/-- A profile at rest satisfies the reserved inequality on the entire depth interval. -/
theorem reservedEnvelope_of_rest {h Q reserve : ℝ} {W U : ℝ → ℝ}
    (reserve_pos : 0 < reserve) (initial : ∀ y ∈ Icc 0 h, U y = 0)
    (mass : ∀ y ∈ Icc 0 h, 0 ≤ W y ∧ W y ≤ Q) : ReservedEnvelope h (Q + reserve) W U := by
  intro y hy
  have hw := mass y hy
  have budget : 0 < Q + reserve := add_pos_of_nonneg_of_pos (hw.1.trans hw.2) reserve_pos
  rw [initial y hy, mul_zero]
  exact mul_nonneg budget.le (envelope_nonneg (div_nonneg hw.1 budget.le)
    ((div_lt_one budget).mpr (hw.2.trans_lt (lt_add_of_pos_right _ reserve_pos))))

/-- The reserved comparison on a smooth strip that starts from rest. -/
theorem reserved_envelope {h T : ℝ} {Q q : ℝ → ℝ} {W U Uy Uyy K Ky : ℝ → ℝ → ℝ}
    (depth : 0 < h) (horizon : 0 ≤ T) (reserve : ℝ) (reserve_pos : 0 < reserve)
    (contQ : ContinuousOn Q (Icc 0 T))
    (contW : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (Icc 0 T ×ˢ Icc 0 h))
    (contU : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Icc 0 T ×ˢ Icc 0 h))
    (mass : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, 0 ≤ W t y ∧ W t y ≤ Q t)
    (surface : ∀ t ∈ Icc 0 T, W t 0 = 0) (bed : ∀ t ∈ Icc 0 T, U t h = 0)
    (initial : ∀ y ∈ Icc 0 h, U 0 y = 0)
    (positiveU : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, 0 ≤ U t y)
    (positiveQ : ∀ t ∈ Ioc 0 T, 0 ≤ q t)
    (positiveK : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, 0 ≤ K t y)
    (monotoneK : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, 0 ≤ Ky t y)
    (timeQ : ∀ t ∈ Ioc 0 T, HasDerivWithinAt Q (q t) (Icc 0 t) t)
    (timeW : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
      HasDerivWithinAt (fun s => W s y) (q t + K t y * Uy t y) (Icc 0 t) t)
    (timeU : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
      HasDerivWithinAt (fun s => U s y) (Ky t y * Uy t y + K t y * Uyy t y) (Icc 0 t) t)
    (depthW : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (W t) (U t y) y)
    (depthU : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (U t) (Uy t y) y)
    (depthUy : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (Uy t) (Uyy t y) y) :
    ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h,
      y * U t y ≤ (Q t + reserve) * envelope (W t y / (Q t + reserve)) :=
  preserve_reserved_envelope depth reserve reserve_pos contQ contW contU mass surface bed
    (reservedEnvelope_of_rest reserve_pos initial (mass 0 ⟨le_rfl, horizon⟩))
    positiveU positiveQ positiveK monotoneK timeQ timeW timeU depthW depthU depthUy

/-- The reserved envelope yields the exact Gaussian primitive of surviving mass. -/
theorem profileMoment_le_reserved {h B : ℝ} {W U : ℝ → ℝ} (depth : 0 ≤ h) (budget : 0 < B)
    (contW : ContinuousOn W (Icc 0 h)) (contU : ContinuousOn U (Icc 0 h))
    (surface : W 0 = 0) (mass : ∀ y ∈ Icc 0 h, 0 ≤ W y ∧ W y < B)
    (nonnegative : ∀ y ∈ Icc 0 h, 0 ≤ U y)
    (depthW : ∀ y ∈ Ioo 0 h, HasDerivAt W (U y) y)
    (bound : ∀ y ∈ Icc 0 h, y * U y ≤ B * envelope (W y / B)) :
    DriftShearBound.profileMoment h U ≤ B ^ 2 * primitive (W h / B) := by
  have frac : MapsTo (fun y => W y / B) (Icc 0 h) (Ico 0 1) := fun y hy =>
    ⟨div_nonneg (mass y hy).1 budget.le, (div_lt_one budget).mpr (mass y hy).2⟩
  have cf : ContinuousOn (fun y => W y / B) (Icc 0 h) := contW.div_const B
  have cenv : ContinuousOn envelope (Ico 0 1) := fun _ w =>
    (hasDerivAt_envelope w.1 w.2).continuousAt.continuousWithinAt
  have cprimitive : ContinuousOn primitive (Ico 0 1) := fun _ w =>
    (hasDerivAt_primitive w.1 w.2).continuousAt.continuousWithinAt
  have ci : ContinuousOn (fun y => B * envelope (W y / B) * U y) (Icc 0 h) :=
    (continuousOn_const.mul (cenv.comp cf frac)).mul contU
  have cp : ContinuousOn (fun y => B ^ 2 * primitive (W y / B)) (Icc 0 h) :=
    continuousOn_const.mul (cprimitive.comp cf frac)
  have derivative (y : ℝ) (hy : y ∈ Ioo 0 h) :
      HasDerivAt (fun z => B ^ 2 * primitive (W z / B)) (B * envelope (W y / B) * U y) y := by
    have hw := frac (Ioo_subset_Icc_self hy)
    have hd := (hasDerivAt_primitive hw.1 hw.2).comp y ((depthW y hy).div_const B)
    refine (hd.const_mul (B ^ 2)).congr_deriv ?_
    field_simp
  unfold DriftShearBound.profileMoment
  have larger := intervalIntegral.integral_mono_on (μ := volume) depth
    ((continuousOn_id.mul (contU.pow 2)).intervalIntegrable_of_Icc depth)
    (ci.intervalIntegrable_of_Icc depth) (fun y hy => ?_)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le depth cp derivative
      (ci.intervalIntegrable_of_Icc depth), surface, zero_div, primitive_zero, mul_zero, sub_zero] at larger
    exact larger
  · change y * U y ^ 2 ≤ B * envelope (W y / B) * U y
    simpa only [pow_two, ← mul_assoc] using mul_le_mul_of_nonneg_right (bound y hy) (nonnegative y hy)

/-- Taking the reserve to zero gives the bound on the actual shear moment. -/
theorem profileMoment_le_sq_div_pi {h Q : ℝ} {W U : ℝ → ℝ} (depth : 0 ≤ h) (q₀ : 0 ≤ Q)
    (contW : ContinuousOn W (Icc 0 h)) (contU : ContinuousOn U (Icc 0 h))
    (surface : W 0 = 0) (mass : ∀ y ∈ Icc 0 h, 0 ≤ W y ∧ W y ≤ Q)
    (nonnegative : ∀ y ∈ Icc 0 h, 0 ≤ U y)
    (depthW : ∀ y ∈ Ioo 0 h, HasDerivAt W (U y) y)
    (bound : ∀ reserve, 0 < reserve → ∀ y ∈ Icc 0 h,
      y * U y ≤ (Q + reserve) * envelope (W y / (Q + reserve))) :
    DriftShearBound.profileMoment h U ≤ Q ^ 2 / π := by
  have limit : Tendsto (fun reserve : ℝ => (Q + reserve) ^ 2 / π) (𝓝[>] 0) (𝓝 (Q ^ 2 / π)) := by
    have c : Continuous (fun reserve : ℝ => (Q + reserve) ^ 2 / π) := by fun_prop
    simpa only [add_zero] using
      ((c.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)).tendsto
  apply ge_of_tendsto limit
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with reserve reserve_pos
  have positive : 0 < reserve := reserve_pos
  have hr := profileMoment_le_reserved depth (add_pos_of_nonneg_of_pos q₀ positive) contW contU
    surface (fun y hy => ⟨(mass y hy).1, (mass y hy).2.trans_lt (lt_add_of_pos_right _ positive)⟩)
    nonnegative depthW (bound reserve positive)
  exact hr.trans ((mul_le_mul_of_nonneg_left (primitive_le _) (sq_nonneg _)).trans_eq (by ring))

/-- The actual drift moment on a smooth stage from rest. Positivity and the
comparison of surviving with injected mass are explicit premises. -/
theorem smooth_profileMoment_le {h T : ℝ} {Q q : ℝ → ℝ} {W U Uy Uyy K Ky : ℝ → ℝ → ℝ}
    (depth : 0 < h) (horizon : 0 ≤ T)
    (contQ : ContinuousOn Q (Icc 0 T))
    (contW : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (Icc 0 T ×ˢ Icc 0 h))
    (contU : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Icc 0 T ×ˢ Icc 0 h))
    (mass : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, 0 ≤ W t y ∧ W t y ≤ Q t)
    (surface : ∀ t ∈ Icc 0 T, W t 0 = 0) (bed : ∀ t ∈ Icc 0 T, U t h = 0)
    (initial : ∀ y ∈ Icc 0 h, U 0 y = 0)
    (positiveU : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, 0 ≤ U t y)
    (positiveQ : ∀ t ∈ Ioc 0 T, 0 ≤ q t)
    (positiveK : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, 0 ≤ K t y)
    (monotoneK : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, 0 ≤ Ky t y)
    (timeQ : ∀ t ∈ Ioc 0 T, HasDerivWithinAt Q (q t) (Icc 0 t) t)
    (timeW : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
      HasDerivWithinAt (fun s => W s y) (q t + K t y * Uy t y) (Icc 0 t) t)
    (timeU : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h,
      HasDerivWithinAt (fun s => U s y) (Ky t y * Uy t y + K t y * Uyy t y) (Icc 0 t) t)
    (depthW : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (W t) (U t y) y)
    (depthU : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (U t) (Uy t y) y)
    (depthUy : ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, HasDerivAt (Uy t) (Uyy t y) y) :
    ∀ t ∈ Icc 0 T, DriftShearBound.profileMoment h (U t) ≤ (Q t) ^ 2 / π := by
  intro t ht
  have q₀ : 0 ≤ Q t := (mass t ht 0 ⟨le_rfl, depth.le⟩).1.trans (mass t ht 0 ⟨le_rfl, depth.le⟩).2
  rcases eq_or_lt_of_le ht.1 with zero | openTime
  · subst t
    unfold DriftShearBound.profileMoment
    have zero_profile : (∫ y in (0 : ℝ)..h, y * U 0 y ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => by
        rw [uIcc_of_le depth.le] at hy
        simp [initial y hy])]
      exact intervalIntegral.integral_zero
    rw [zero_profile]
    positivity
  · have cW : ContinuousOn (W t) (Icc 0 h) :=
      contW.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ht, hy⟩
    have cU : ContinuousOn (U t) (Icc 0 h) :=
      contU.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ht, hy⟩
    exact profileMoment_le_sq_div_pi depth.le q₀ cW cU (surface t ht) (mass t ht) (positiveU t ht)
      (depthW t ⟨openTime, ht.2⟩) fun reserve reserve_pos =>
        reserved_envelope depth horizon reserve reserve_pos contQ contW contU mass surface bed initial
          positiveU positiveQ positiveK monotoneK timeQ timeW timeU depthW depthU depthUy t ht

end

end Navier.Semantics.DriftDepthMonotone

/-- info: 'Navier.Semantics.DriftDepthMonotone.preserve_reserved_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.preserve_reserved_envelope

/-- info: 'Navier.Semantics.DriftDepthMonotone.reserved_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.reserved_envelope

/-- info: 'Navier.Semantics.DriftDepthMonotone.profileMoment_le_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.profileMoment_le_reserved

/-- info: 'Navier.Semantics.DriftDepthMonotone.profileMoment_le_sq_div_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.profileMoment_le_sq_div_pi

/-- info: 'Navier.Semantics.DriftDepthMonotone.smooth_profileMoment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.smooth_profileMoment_le
