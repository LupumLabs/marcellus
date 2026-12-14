import Navier.Semantics.DriftNearUniformImplicitHistory
import Navier.Semantics.DriftDepthMonotoneMaximum

/-! Cumulative comparison for actual implicit steps on the physical slab. -/

namespace Navier.Semantics.DriftNearUniformStepComparison

open Filter MeasureTheory Set
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformSlab (SlabL2 inclusion inclusion_coe traceAt traceAt_eq_integral trace_bed_eq_zero)
open DriftNearUniformImplicitStep (fluxMap fluxMap_coe stepForm stepLoad step_weak_iff)
open scoped ENNReal Topology

set_option autoImplicit false

noncomputable section

variable {h : ℝ}

/-- The original velocity integral from the physical surface. -/
def cumulative (f : SlabL2 h) (y : ℝ) : ℝ := ∫ r in (0 : ℝ)..y, f r

private theorem profile_integrable (depth : 0 ≤ h) (f : SlabL2 h) :
    IntervalIntegrable f volume 0 h :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le depth).mpr ((Lp.memLp f).integrable (by norm_num))

private theorem cumulative_continuous (depth : 0 ≤ h) (f : SlabL2 h) :
    ContinuousOn (cumulative f) (Icc 0 h) := by
  rw [← uIcc_of_le depth]
  exact intervalIntegral.continuousOn_primitive_interval' (profile_integrable depth f) left_mem_uIcc

private theorem cumulative_eq_set (f : SlabL2 h) {y : ℝ} (inside : y ∈ Icc 0 h) :
    cumulative f y = ∫ r in Iic y, f r ∂depthMeasure h := by
  rw [cumulative, intervalIntegral.integral_of_le inside.1, ← integral_Icc_eq_integral_Ioc]
  change _ = ∫ r in Iic y, f r ∂volume.restrict (Icc 0 h)
  rw [Measure.restrict_restrict measurableSet_Iic]
  have exactSet : Iic y ∩ Icc 0 h = Icc 0 y := by
    ext r
    exact ⟨fun p => ⟨p.2.1, p.1⟩, fun p => ⟨p.2, p.1, p.2.trans inside.2⟩⟩
  rw [exactSet]

private theorem trace_eq_set (f : SlabL2 h) {y : ℝ} (inside : y ∈ Icc 0 h) :
    traceAt h y f = -(∫ r in Ici y, f r ∂depthMeasure h) := by
  rw [traceAt_eq_integral inside, show (∫ r in h..y, f r) = -(∫ r in y..h, f r) from
    intervalIntegral.integral_symm y h, intervalIntegral.integral_of_le inside.2, ← integral_Icc_eq_integral_Ioc]
  change _ = -(∫ r in Ici y, f r ∂volume.restrict (Icc 0 h))
  rw [Measure.restrict_restrict measurableSet_Ici]
  have exactSet : Ici y ∩ Icc 0 h = Icc y h := by
    ext r
    exact ⟨fun p => ⟨p.1, p.2.2⟩, fun p => ⟨p.1, inside.1.trans p.1, p.2⟩⟩
  rw [exactSet]

private theorem anchored_pairing (depth : 0 ≤ h) (f w : SlabL2 h) :
    inner ℝ f (inclusion h depth w) = -(∫ y, cumulative f y * w y ∂depthMeasure h) := by
  let triangle : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let g := triangle.indicator (fun p : ℝ × ℝ => f p.1 * w p.2)
  have triangleMeasurable : MeasurableSet triangle := measurableSet_le measurable_fst measurable_snd
  have gIntegrable : Integrable g ((depthMeasure h).prod (depthMeasure h)) :=
    (((Lp.memLp f).integrable (by norm_num)).mul_prod ((Lp.memLp w).integrable (by norm_num))).indicator
      triangleMeasurable
  have right (y : ℝ) : (∫ z, g (y, z) ∂depthMeasure h) =
      f y * ∫ z in Ici y, w z ∂depthMeasure h := by
    rw [← integral_indicator measurableSet_Ici, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      by_cases le : y ≤ z
      · have belongs : (y, z) ∈ triangle := le
        simp only [g, Set.indicator_of_mem belongs, Set.indicator_of_mem (show z ∈ Ici y from le)]
      · have misses : (y, z) ∉ triangle := le
        simp only [g, Set.indicator_of_notMem misses, Set.indicator_of_notMem (show z ∉ Ici y from le), mul_zero]
  have left (z : ℝ) : (∫ y, g (y, z) ∂depthMeasure h) =
      (∫ y in Iic z, f y ∂depthMeasure h) * w z := by
    rw [← integral_indicator measurableSet_Iic, ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases le : y ≤ z
      · have belongs : (y, z) ∈ triangle := le
        simp only [g, Set.indicator_of_mem belongs, Set.indicator_of_mem (show y ∈ Iic z from le)]
      · have misses : (y, z) ∉ triangle := le
        simp only [g, Set.indicator_of_notMem misses, Set.indicator_of_notMem (show y ∉ Iic z from le), zero_mul]
  have inSlab : ∀ᵐ y ∂depthMeasure h, y ∈ Icc 0 h := ae_restrict_mem measurableSet_Icc
  calc
    _ = -(∫ p, g p ∂(depthMeasure h).prod (depthMeasure h)) := by
      rw [L2.inner_def, integral_prod g gIntegrable, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [inclusion_coe depth w, inSlab] with y anchored inside
      rw [right, anchored, trace_eq_set w inside]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    _ = _ := by
      rw [integral_prod_symm g gIntegrable]
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [inSlab] with y inside
      rw [left, cumulative_eq_set f inside]

/-- The same bed anchoring has adjoint equal to minus the actual cumulative
integral. Both operators use the original depth measure. -/
theorem adjoint_coe_cumulative (depth : 0 ≤ h) (f : SlabL2 h) :
    ⇑((inclusion h depth).adjoint f) =ᵐ[depthMeasure h] fun y => -cumulative f y := by
  have cont := cumulative_continuous depth f
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have member : MemLp (cumulative f) 2 (depthMeasure h) := by
    refine (memLp_const C).mono' (cont.aestronglyMeasurable measurableSet_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y inside
    exact bound y inside
  let W := member.toLp (cumulative f)
  have relation : (inclusion h depth).adjoint f = -W := by
    apply ext_inner_right ℝ
    intro w
    rw [(inclusion h depth).adjoint_inner_left, inner_neg_left, anchored_pairing depth f w]
    congr 1
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [member.coeFn_toLp] with y actual
    simp only [W, actual, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [relation]
  filter_upwards [Lp.coeFn_neg W, member.coeFn_toLp] with y neg actual
  exact neg.trans (congrArg Neg.neg actual)

private def one (h : ℝ) : SlabL2 h := (memLp_const (1 : ℝ)).toLp (fun _ => 1)

private theorem surface_eq_inner_one (depth : 0 ≤ h) (w : SlabL2 h) :
    traceAt h 0 w = -inner ℝ (one h) w := by
  rw [trace_eq_set w ⟨le_rfl, depth⟩]
  apply congrArg Neg.neg
  rw [L2.inner_def, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  have actual := (memLp_const (μ := depthMeasure h) (p := 2) (1 : ℝ)).coeFn_toLp
  filter_upwards [actual, ae_restrict_mem (μ := volume) (s := Icc 0 h) measurableSet_Icc] with y unit inside
  have oneAt : one h y = 1 := unit
  rw [Set.indicator_of_mem (show y ∈ Ici (0 : ℝ) from inside.1)]
  simp only [RCLike.inner_apply, conj_trivial, oneAt, mul_one]

/-- One original backward-Euler step integrates to its cumulative
flux difference, with the original surface source and signed slope. -/
theorem step_integrated_balance {τ q : ℝ} (depth : 0 ≤ h)
    (K : Lp ℝ ∞ (depthMeasure h)) {x z : SlabL2 h}
    (equation : stepForm depth K τ z = stepLoad depth τ x q) :
    ∀ᵐ y ∂depthMeasure h,
      (cumulative (inclusion h depth z) y - cumulative x y) / τ = K y * z y + q := by
  let I := inclusion h depth
  let a := I.adjoint (I z) - I.adjoint x
  have equality : τ⁻¹ • a + fluxMap K z = -(q • one h) := by
    apply ext_inner_right ℝ
    intro w
    have tested := (step_weak_iff (τ := τ) depth K x z q).mp equation w
    change τ⁻¹ * inner ℝ (I z - x) (I w) + inner ℝ (fluxMap K z) w = q * traceAt h 0 w at tested
    rw [← I.adjoint_inner_left, map_sub, surface_eq_inner_one depth w] at tested
    rw [inner_add_left, real_inner_smul_left, inner_neg_left, real_inner_smul_left]
    linarith only [tested]
  have pointEq : ∀ y, (τ⁻¹ • a + fluxMap K z : SlabL2 h) y = (-(q • one h) : SlabL2 h) y :=
    fun y => congrArg (fun v : SlabL2 h => v y) equality
  have oneAt : ⇑(one h) =ᵐ[depthMeasure h] fun _ => (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  filter_upwards [Lp.coeFn_add (τ⁻¹ • a) (fluxMap K z), Lp.coeFn_smul τ⁻¹ a,
    Lp.coeFn_sub (I.adjoint (I z)) (I.adjoint x), adjoint_coe_cumulative depth (I z),
    adjoint_coe_cumulative depth x, fluxMap_coe K z, Lp.coeFn_neg (q • one h), Lp.coeFn_smul q (one h),
    oneAt] with y lhs timeAt diff new old flux rhs scale unit
  have scalar := pointEq y
  rw [lhs, Pi.add_apply, timeAt, Pi.smul_apply, smul_eq_mul, diff, Pi.sub_apply, new, old, flux,
    rhs, Pi.neg_apply, scale, Pi.smul_apply, smul_eq_mul, unit, mul_one] at scalar
  rw [div_eq_mul_inv]
  nlinarith only [scalar]


private theorem integral_eq_on_depth {f g : ℝ → ℝ} (same : f =ᵐ[depthMeasure h] g)
    {a b : ℝ} (left : a ∈ Icc 0 h) (right : b ∈ Icc 0 h) :
    (∫ r in a..b, f r) = ∫ r in a..b, g r := by
  apply intervalIntegral.integral_congr_ae_restrict
  exact ae_mono (Measure.restrict_mono_set _ (uIoc_subset_uIcc.trans (uIcc_subset_Icc left right))) same

private theorem trace_continuous (depth : 0 ≤ h) (z : SlabL2 h) :
    ContinuousOn (fun y => traceAt h y z) (Icc 0 h) := by
  have cont := intervalIntegral.continuousOn_primitive_interval' (profile_integrable depth z) right_mem_uIcc
  rw [uIcc_of_le depth] at cont
  exact cont.congr fun _ inside => traceAt_eq_integral inside z

private theorem primitive_deriv_within (depth : 0 ≤ h) {f : ℝ → ℝ}
    (cont : ContinuousOn f (Icc 0 h)) {a b : ℝ} (left : a ∈ Icc 0 h) (right : b ∈ Icc 0 h) :
    HasDerivWithinAt (fun y => ∫ r in a..y, f r) (f b) (Icc 0 h) b := by
  let clip (r : ℝ) := max 0 (min r h)
  have clipC : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have clipI (r : ℝ) : clip r ∈ Icc 0 h :=
    ⟨le_max_left _ _, max_le depth (min_le_right _ _)⟩
  have clipEq (r : ℝ) (inside : r ∈ Icc 0 h) : clip r = r := by
    simp only [clip, min_eq_left inside.2, max_eq_right inside.1]
  let g (r : ℝ) := f (clip r)
  have contG : Continuous g := cont.comp_continuous clipC clipI
  have same (x : ℝ) (inside : x ∈ Icc 0 h) : (∫ r in a..x, f r) = ∫ r in a..x, g r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [show g r = f r from congrArg f (clipEq r (uIcc_subset_Icc left inside hr))]
  have deriv := intervalIntegral.integral_hasDerivAt_right (contG.intervalIntegrable a b)
    contG.aestronglyMeasurable.stronglyMeasurableAtFilter contG.continuousAt
  simpa only [g, clipEq b right] using
    deriv.hasDerivWithinAt.congr same (same b right)

private theorem cumulative_deriv_within (depth : 0 ≤ h) (z : SlabL2 h)
    {y : ℝ} (inside : y ∈ Icc 0 h) :
    HasDerivWithinAt (cumulative (inclusion h depth z)) (traceAt h y z) (Icc 0 h) y := by
  have left : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, depth⟩
  have derivative := primitive_deriv_within depth (trace_continuous depth z) left inside
  exact derivative.congr
    (fun _ hy => integral_eq_on_depth (inclusion_coe depth z) left hy)
    (integral_eq_on_depth (inclusion_coe depth z) left inside)

private theorem trace_deriv_within (depth : 0 ≤ h) {z : SlabL2 h} {G : ℝ → ℝ}
    (cont : ContinuousOn G (Icc 0 h)) (same : ⇑z =ᵐ[depthMeasure h] G) {y : ℝ} (inside : y ∈ Icc 0 h) :
    HasDerivWithinAt (fun r => traceAt h r z) (G y) (Icc 0 h) y := by
  have bed : h ∈ Icc 0 h := ⟨depth, le_rfl⟩
  have contact (x : ℝ) (hx : x ∈ Icc 0 h) : traceAt h x z = ∫ r in h..x, G r :=
    (traceAt_eq_integral hx z).trans (integral_eq_on_depth same bed hx)
  exact (primitive_deriv_within depth cont bed inside).congr contact (contact y inside)

/-- Elliptic mixed comparison obtained from the existing scalar maximum
principle by applying it to the linear homotopy s times the depth field. -/
private theorem elliptic_nonpos_mixed (depth : 0 < h) {D D' D'' a : ℝ → ℝ}
    (cont : ContinuousOn D (Icc 0 h)) (surface : D 0 ≤ 0)
    (bed : HasDerivWithinAt D 0 (Icc 0 h) h)
    (first : ∀ y ∈ Ioo 0 h, HasDerivAt D (D' y) y)
    (second : ∀ y ∈ Ioo 0 h, HasDerivAt D' (D'' y) y)
    (inequality : ∀ y ∈ Ioo 0 h, 0 ≤ a y ∧ D y ≤ a y * D'' y) :
    ∀ y ∈ Icc 0 h, D y ≤ 0 := by
  have maximum := DriftDepthMonotone.slab_nonpos_mixed (T := 1)
    (D := fun s y => s * D y) (Dt := fun _ y => D y)
    (Dy := fun s y => s * D' y) (Dyy := fun s y => s * D'' y)
    (a := fun s y => a y / s) depth
  intro y hy
  have checked := maximum
    (continuous_fst.continuousOn.mul (cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)))
    (fun _ _ => by simp)
    (fun _ ht => mul_nonpos_of_nonneg_of_nonpos ht.1 surface)
    (fun s _ => ⟨0, le_rfl, by simpa only [mul_zero] using bed.const_mul s⟩)
    (fun s _ x _ => by simpa only [one_mul, id_eq] using
      (hasDerivWithinAt_id s (Icc 0 s)).mul_const (D x))
    (fun s _ x hx => (first x hx).const_mul s)
    (fun s _ x hx => (second x hx).const_mul s)
    (fun s hs x hx => by
      have ⟨nonnegative, bound⟩ := inequality x hx
      refine ⟨div_nonneg nonnegative hs.1.le, ?_⟩
      have exact : a x / s * (s * D'' x) = a x * D'' x := by field_simp [hs.1.ne']
      rwa [exact])
    1 ⟨zero_le_one, le_rfl⟩ y hy
  simpa only [one_mul] using checked

/-- The cumulative envelope, in the original dimensional depth. -/
def barrier (h κ q y : ℝ) : ℝ := (q / κ) * (h * y - y ^ 2 / 2)

private theorem shape_nonneg {y : ℝ} (inside : y ∈ Icc 0 h) : 0 ≤ h * y - y ^ 2 / 2 := by
  nlinarith only [mul_nonneg inside.1 (sub_nonneg.mpr inside.2), sq_nonneg y]

/-- The actual resolvent's cumulative profile stays below the current
parabola whenever the previous cumulative profile already lies below it. -/
theorem step_cumulative_le {τ κ q : ℝ} (depth : 0 < h) (step : 0 < τ) (positive : 0 < κ)
    (source : 0 ≤ q) (K : Lp ℝ ∞ (depthMeasure h)) {k : ℝ → ℝ}
    (coeK : ⇑K =ᵐ[depthMeasure h] k) (continuousK : ContinuousOn k (Icc 0 h))
    (elliptic : ∀ y ∈ Icc 0 h, κ ≤ k y) {x z : SlabL2 h}
    (equation : stepForm depth.le K τ z = stepLoad depth.le τ x q)
    (previous : ∀ y ∈ Icc 0 h, cumulative x y ≤ barrier h κ q y) :
    ∀ y ∈ Icc 0 h, cumulative (inclusion h depth.le z) y ≤ barrier h κ q y := by
  let W := cumulative (inclusion h depth.le z)
  let Wold := cumulative x
  let G (y : ℝ) := ((W y - Wold y) / τ - q) / k y
  have contW : ContinuousOn W (Icc 0 h) := cumulative_continuous depth.le _
  have contOld : ContinuousOn Wold (Icc 0 h) := cumulative_continuous depth.le _
  have kPos (y : ℝ) (inside : y ∈ Icc 0 h) : 0 < k y := positive.trans_le (elliptic y inside)
  have contG : ContinuousOn G (Icc 0 h) :=
    (((contW.sub contOld).div_const τ).sub continuousOn_const).div continuousK
      (fun y hy => (kPos y hy).ne')
  have observed : ⇑z =ᵐ[depthMeasure h] G := by
    filter_upwards [step_integrated_balance depth.le K equation, coeK,
      ae_restrict_mem (μ := volume) (s := Icc 0 h) measurableSet_Icc] with y actual coeff inside
    dsimp only [G, W, Wold]
    apply (eq_div_iff (kPos y inside).ne').mpr
    rw [coeff] at actual
    nlinarith only [actual]
  let D (y : ℝ) := W y - barrier h κ q y
  let D' (y : ℝ) := traceAt h y z - (q / κ) * (h - y)
  let D'' (y : ℝ) := G y + q / κ
  have par_deriv (y : ℝ) : HasDerivAt (barrier h κ q) ((q / κ) * (h - y)) y := by
    refine ((((hasDerivAt_id y).const_mul h).sub (((hasDerivAt_id y).pow 2).div_const 2)).const_mul
      (q / κ)).congr_deriv ?_
    simp only [id_eq]
    ring
  have first (y : ℝ) (inside : y ∈ Icc 0 h) : HasDerivWithinAt D (D' y) (Icc 0 h) y :=
    (cumulative_deriv_within depth.le z inside).sub (par_deriv y).hasDerivWithinAt
  have second (y : ℝ) (inside : y ∈ Ioo 0 h) : HasDerivAt D' (D'' y) y := by
    have u := (trace_deriv_within depth.le contG observed (Ioo_subset_Icc_self inside)).hasDerivAt
      (Icc_mem_nhds inside.1 inside.2)
    have p := ((hasDerivAt_id y).const_sub h).const_mul (q / κ)
    exact (u.sub p).congr_deriv (by dsimp only [D'']; ring)
  have bed : HasDerivWithinAt D 0 (Icc 0 h) h := by
    simpa only [D', trace_bed_eq_zero depth.le, sub_self, mul_zero] using first h ⟨depth.le, le_rfl⟩
  have contD : ContinuousOn D (Icc 0 h) := contW.sub (by unfold barrier; fun_prop)
  have surface : D 0 ≤ 0 := by simp [D, W, cumulative, barrier]
  have comparison := elliptic_nonpos_mixed depth contD surface bed
    (fun y inside => (first y (Ioo_subset_Icc_self inside)).hasDerivAt (Icc_mem_nhds inside.1 inside.2))
    second (a := fun y => τ * k y)
    (fun y inside => by
      have hy := Ioo_subset_Icc_self inside
      refine ⟨mul_nonneg step.le (kPos y hy).le, ?_⟩
      have charge : q ≤ k y * (q / κ) := by
        calc
          q = κ * (q / κ) := by field_simp [positive.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right (elliptic y hy) (div_nonneg source positive.le)
      have balance : k y * G y + q = (W y - Wold y) / τ := by
        dsimp only [G]
        field_simp [(kPos y hy).ne', step.ne']
        ring
      calc
        D y ≤ W y - Wold y := sub_le_sub_left (previous y hy) _
        _ = τ * (k y * G y + q) := by rw [balance]; field_simp [step.ne']
        _ ≤ τ * (k y * G y + k y * (q / κ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_refl _) charge) step.le
        _ = (τ * k y) * D'' y := by dsimp only [D'']; ring)
  intro y inside
  exact sub_nonpos.mp (comparison y inside)


open DriftNearUniformImplicitHistory
open FreeSurfaceHilbertTimeReconstruction (grid grid_zero grid_mono finish cellEnd start_le_finish)

private theorem grid_time_mem {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r}) (j : ℕ) (bound : j ≤ n) :
    grid steps 0 j bound ∈ Icc 0 (finish steps 0) := by
  refine ⟨?_, grid_mono steps 0 j n bound le_rfl bound⟩
  simpa only [grid_zero] using grid_mono steps 0 0 j (Nat.zero_le n) bound (Nat.zero_le j)

/-- The actual history keeps the upper cumulative envelope at all of its
original grid nodes for nonnegative increasing original surface flux. -/
theorem nodal_cumulative_le {κ B : ℝ} (data : Data h κ B) (depth : 0 < h)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r})
    (nonnegative : ∀ t ∈ Icc 0 (finish steps 0), 0 ≤ data.q t)
    (rising : MonotoneOn data.q (Icc 0 (finish steps 0)))
    (j : ℕ) (bound : j ≤ n) :
    ∀ y ∈ Icc 0 h,
      cumulative (state data steps j bound) y ≤ barrier h κ (data.q (grid steps 0 j bound)) y := by
  induction j with
  | zero =>
      intro y inside
      have rest : cumulative (0 : SlabL2 h) y = 0 := by
        unfold cumulative
        rw [integral_eq_on_depth (Lp.coeFn_zero ℝ 2 (depthMeasure h)) ⟨le_rfl, depth.le⟩ inside]
        simp
      rw [state_zero, rest, grid_zero]
      exact mul_nonneg (div_nonneg (nonnegative 0 ⟨le_rfl, start_le_finish steps 0⟩) data.positive.le)
        (shape_nonneg inside)
  | succ j ih =>
      let i : Fin n := ⟨j, Nat.lt_of_succ_le bound⟩
      have before := grid_time_mem steps j (Nat.le_of_succ_le bound)
      have after := grid_time_mem steps (j + 1) bound
      have qRising : data.q (grid steps 0 j (Nat.le_of_succ_le bound)) ≤ nodeSource data steps i :=
        rising before after (grid_mono steps 0 j (j + 1) (Nat.le_of_succ_le bound) bound (Nat.le_succ j))
      have oldBound (y : ℝ) (inside : y ∈ Icc 0 h) :
          cumulative (state data steps j (Nat.le_of_succ_le bound)) y ≤ barrier h κ (nodeSource data steps i) y :=
        (ih (Nat.le_of_succ_le bound) y inside).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right qRising data.positive.le) (shape_nonneg inside))
      have cont : ContinuousOn (data.K (cellEnd steps 0 i)) (Icc 0 h) :=
        (data.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      have next := step_cumulative_le depth (steps i).2 data.positive (nonnegative _ after)
        (nodeCoefficient data steps i) (nodeCoefficient_coe data steps i) cont
        (fun y _ => (data.band (cellEnd steps 0 i) y).1) (slope_equation data steps i) oldBound
      intro y inside
      change cumulative (state data steps (i + 1) (Nat.succ_le_of_lt i.isLt)) y ≤ barrier h κ (nodeSource data steps i) y
      rw [state_succ]
      exact next y inside

/-- The physical surviving mass on every actual node of the original
linear ramp is bounded by the current forcing times h squared over 2κ. -/
theorem ramp_nodal_survival {κ B T qEnd : ℝ} (data : Data h κ B)
    (depth : 0 < h) (horizon : 0 < T) (terminalNonnegative : 0 ≤ qEnd)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r}) (fixed : finish steps 0 = T)
    (ramp : ∀ t ∈ Icc 0 T, data.q t = qEnd * t / T) (j : ℕ) (bound : j ≤ n) :
    cumulative (state data steps j bound) h ≤ qEnd * grid steps 0 j bound * h ^ 2 / (2 * κ * T) := by
  have nonnegative : ∀ t ∈ Icc 0 (finish steps 0), 0 ≤ data.q t := by
    rw [fixed]
    intro t inside
    rw [ramp t inside]
    exact div_nonneg (mul_nonneg terminalNonnegative inside.1) horizon.le
  have rising : MonotoneOn data.q (Icc 0 (finish steps 0)) := by
    rw [fixed]
    intro s hs t ht order
    rw [ramp s hs, ramp t ht]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left order terminalNonnegative) horizon.le
  have answer := nodal_cumulative_le data depth steps nonnegative rising j bound h ⟨depth.le, le_rfl⟩
  have inside : grid steps 0 j bound ∈ Icc 0 T := by simpa only [fixed] using grid_time_mem steps j bound
  rw [ramp _ inside] at answer
  exact answer.trans_eq (by unfold barrier; field_simp [horizon.ne', data.positive.ne']; ring)


/-- The continuous representative recovered from the exact integrated flux
difference of the new and old anchored states. -/
def stepFluxProfile (depth : 0 ≤ h) (τ q : ℝ) (old z : SlabL2 h) (y : ℝ) : ℝ :=
  (cumulative (inclusion h depth z) y - cumulative (inclusion h depth old) y) / τ - q

/-- The executed variational step supplies the mixed elliptic flux equation
without a derivative of the diffusivity. The old and new velocities are
anchored from their actual slopes. -/
theorem step_flux_profile_law {τ q : ℝ} (depth : 0 ≤ h) (step : 0 < τ)
    (K : Lp ℝ ∞ (depthMeasure h)) {k : ℝ → ℝ}
    (coeK : ⇑K =ᵐ[depthMeasure h] k) (continuousK : ContinuousOn k (Icc 0 h))
    (positiveK : ∀ y ∈ Icc 0 h, 0 < k y)
    {old z : SlabL2 h} {oldRep : ℝ → ℝ}
    (oldContinuous : ContinuousOn oldRep (Icc 0 h)) (oldContact : ⇑old =ᵐ[depthMeasure h] oldRep)
    (equation : stepForm depth K τ z = stepLoad depth τ (inclusion h depth old) q) :
    let F := stepFluxProfile depth τ q old z
    let F' (y : ℝ) := (traceAt h y z - traceAt h y old) / τ
    let F'' (y : ℝ) := (F y / k y - oldRep y) / τ
    ContinuousOn F (Icc 0 h) ∧
      (⇑(fluxMap K z) =ᵐ[depthMeasure h] F) ∧
      (⇑z =ᵐ[depthMeasure h] fun y => F y / k y) ∧
      ContinuousOn (fun y => F y / k y) (Icc 0 h) ∧
      F 0 = -q ∧
      (∀ y ∈ Icc 0 h, HasDerivWithinAt F (F' y) (Icc 0 h) y) ∧
      HasDerivWithinAt F 0 (Icc 0 h) h ∧
      ∀ y ∈ Ioo 0 h, HasDerivAt F' (F'' y) y ∧ F y - τ * k y * F'' y = k y * oldRep y := by
  let F := stepFluxProfile depth τ q old z
  let F' (y : ℝ) := (traceAt h y z - traceAt h y old) / τ
  let F'' (y : ℝ) := (F y / k y - oldRep y) / τ
  change ContinuousOn F (Icc 0 h) ∧
    (⇑(fluxMap K z) =ᵐ[depthMeasure h] F) ∧
    (⇑z =ᵐ[depthMeasure h] fun y => F y / k y) ∧
    ContinuousOn (fun y => F y / k y) (Icc 0 h) ∧
    F 0 = -q ∧
    (∀ y ∈ Icc 0 h, HasDerivWithinAt F (F' y) (Icc 0 h) y) ∧
    HasDerivWithinAt F 0 (Icc 0 h) h ∧
    ∀ y ∈ Ioo 0 h, HasDerivAt F' (F'' y) y ∧ F y - τ * k y * F'' y = k y * oldRep y
  have fluxContinuous : ContinuousOn F (Icc 0 h) :=
    (((cumulative_continuous depth (inclusion h depth z)).sub
      (cumulative_continuous depth (inclusion h depth old))).div_const τ).sub continuousOn_const
  have fluxContact : ⇑(fluxMap K z) =ᵐ[depthMeasure h] F := by
    filter_upwards [step_integrated_balance depth K equation, fluxMap_coe K z] with y balance contact
    rw [contact]
    dsimp only [F, stepFluxProfile]
    linarith only [balance]
  have slopeContact : ⇑z =ᵐ[depthMeasure h] fun y => F y / k y := by
    filter_upwards [fluxContact, fluxMap_coe K z, coeK,
      ae_restrict_mem (μ := volume) (s := Icc 0 h) measurableSet_Icc] with y flux product coefficient inside
    rw [product, coefficient, mul_comm] at flux
    exact (eq_div_iff (positiveK y inside).ne').mpr flux
  have slopeContinuous : ContinuousOn (fun y => F y / k y) (Icc 0 h) :=
    fluxContinuous.div continuousK (fun y hy => (positiveK y hy).ne')
  have surface : F 0 = -q := by simp [F, stepFluxProfile, cumulative]
  have derivative (y : ℝ) (inside : y ∈ Icc 0 h) : HasDerivWithinAt F (F' y) (Icc 0 h) y :=
    (((cumulative_deriv_within depth z inside).sub (cumulative_deriv_within depth old inside)).div_const τ).sub_const q
  have bed : HasDerivWithinAt F 0 (Icc 0 h) h := by
    simpa only [F', trace_bed_eq_zero depth, sub_self, zero_div] using derivative h ⟨depth, le_rfl⟩
  refine ⟨fluxContinuous, fluxContact, slopeContact, slopeContinuous, surface, derivative, bed, ?_⟩
  intro y inside
  have hy := Ioo_subset_Icc_self inside
  have newDepth := (trace_deriv_within depth slopeContinuous slopeContact hy).hasDerivAt
    (Icc_mem_nhds inside.1 inside.2)
  have oldDepth := (trace_deriv_within depth oldContinuous oldContact hy).hasDerivAt
    (Icc_mem_nhds inside.1 inside.2)
  refine ⟨(newDepth.sub oldDepth).div_const τ, ?_⟩
  dsimp only [F'']
  field_simp [step.ne', (positiveK y hy).ne']
  ring

/-- A nonnegative original load propagates the nonpositive physical slope
from the preceding anchored state through the actual implicit solve. -/
theorem step_preserves_flux_and_slope_sign {τ q : ℝ} (depth : 0 < h) (step : 0 < τ)
    (nonnegative : 0 ≤ q) (K : Lp ℝ ∞ (depthMeasure h)) {k : ℝ → ℝ}
    (coeK : ⇑K =ᵐ[depthMeasure h] k) (continuousK : ContinuousOn k (Icc 0 h))
    (positiveK : ∀ y ∈ Icc 0 h, 0 < k y)
    {old z : SlabL2 h} {oldRep : ℝ → ℝ}
    (oldContinuous : ContinuousOn oldRep (Icc 0 h)) (oldContact : ⇑old =ᵐ[depthMeasure h] oldRep)
    (oldSign : ∀ y ∈ Icc 0 h, oldRep y ≤ 0)
    (equation : stepForm depth.le K τ z = stepLoad depth.le τ (inclusion h depth.le old) q) :
    (∀ y ∈ Icc 0 h, stepFluxProfile depth.le τ q old z y ≤ 0) ∧
      ∃ newRep : ℝ → ℝ, ContinuousOn newRep (Icc 0 h) ∧
        (⇑z =ᵐ[depthMeasure h] newRep) ∧ ∀ y ∈ Icc 0 h, newRep y ≤ 0 := by
  let F := stepFluxProfile depth.le τ q old z
  let F' (y : ℝ) := (traceAt h y z - traceAt h y old) / τ
  let F'' (y : ℝ) := (F y / k y - oldRep y) / τ
  obtain ⟨continuousF, _, actual, continuousG, surface, first, bed, second⟩ :=
    step_flux_profile_law depth.le step K coeK continuousK positiveK oldContinuous oldContact equation
  have surfaceSign : F 0 ≤ 0 := by
    change stepFluxProfile depth.le τ q old z 0 ≤ 0
    rw [surface]
    exact neg_nonpos.mpr nonnegative
  have fluxSign : ∀ y ∈ Icc 0 h, F y ≤ 0 :=
    elliptic_nonpos_mixed depth continuousF surfaceSign bed
      (fun y inside => (first y (Ioo_subset_Icc_self inside)).hasDerivAt (Icc_mem_nhds inside.1 inside.2))
      (fun y inside => (second y inside).1) (a := fun y => τ * k y)
      (fun y inside => by
        have hy := Ioo_subset_Icc_self inside
        refine ⟨mul_nonneg step.le (positiveK y hy).le, sub_nonpos.mp ?_⟩
        change F y - τ * k y * F'' y ≤ 0
        have law : F y - τ * k y * F'' y = k y * oldRep y := (second y inside).2
        rw [law]
        exact mul_nonpos_of_nonneg_of_nonpos (positiveK y hy).le (oldSign y hy))
  exact ⟨fluxSign, fun y => F y / k y, continuousG, actual,
    fun y hy => div_nonpos_of_nonpos_of_nonneg (fluxSign y hy) (positiveK y hy).le⟩

/-- At every executed step the actual slope has a continuous nonpositive
representative, beginning with the same zero previous state. -/
theorem nodal_slope_has_nonpos_rep {κ B : ℝ} (data : Data h κ B) (depth : 0 < h)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r})
    (nonnegative : ∀ t ∈ Icc 0 (finish steps 0), 0 ≤ data.q t) (i : Fin n) :
    ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 h) ∧
      (⇑(slope data steps i) =ᵐ[depthMeasure h] G) ∧ ∀ y ∈ Icc 0 h, G y ≤ 0 := by
  have advance (j : Fin n) {old : SlabL2 h} {G : ℝ → ℝ}
      (previous : state data steps j j.isLt.le = inclusion h data.depth old)
      (oldContinuous : ContinuousOn G (Icc 0 h)) (oldContact : ⇑old =ᵐ[depthMeasure h] G)
      (oldSign : ∀ y ∈ Icc 0 h, G y ≤ 0) :
      ∃ newRep : ℝ → ℝ, ContinuousOn newRep (Icc 0 h) ∧
        (⇑(slope data steps j) =ᵐ[depthMeasure h] newRep) ∧ ∀ y ∈ Icc 0 h, newRep y ≤ 0 := by
    have inWindow : cellEnd steps 0 j ∈ Icc 0 (finish steps 0) :=
      grid_time_mem steps (j + 1) (Nat.succ_le_of_lt j.isLt)
    have continuousK : ContinuousOn (data.K (cellEnd steps 0 j)) (Icc 0 h) :=
      (data.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have equation := slope_equation data steps j
    rw [previous] at equation
    exact (step_preserves_flux_and_slope_sign depth (steps j).2
      (nonnegative _ inWindow) (nodeCoefficient data steps j) (nodeCoefficient_coe data steps j)
      continuousK (fun y _ => data.positive.trans_le (data.band (cellEnd steps 0 j) y).1)
      oldContinuous oldContact oldSign equation).2
  have inductionAt : ∀ j (bound : j + 1 ≤ n),
      ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 h) ∧
        (⇑(slope data steps ⟨j, Nat.lt_of_succ_le bound⟩) =ᵐ[depthMeasure h] G) ∧
        ∀ y ∈ Icc 0 h, G y ≤ 0 := by
    intro j
    induction j with
    | zero =>
        intro bound
        let first : Fin n := ⟨0, Nat.lt_of_succ_le bound⟩
        have start : state data steps first first.isLt.le = inclusion h data.depth 0 := by
          change state data steps 0 (Nat.zero_le n) = inclusion h data.depth 0
          rw [state_zero, map_zero]
        exact advance first start continuousOn_const (Lp.coeFn_zero ℝ 2 (depthMeasure h)) (fun _ _ => le_rfl)
    | succ j ih =>
        intro bound
        let next : Fin n := ⟨j + 1, Nat.lt_of_succ_le bound⟩
        let old : Fin n := ⟨j, Nat.lt_of_succ_le (Nat.le_of_succ_le bound)⟩
        obtain ⟨_, continuous, contact, sign⟩ := ih (Nat.le_of_succ_le bound)
        exact advance next (state_succ data steps old) continuous contact sign
  exact inductionAt i (Nat.succ_le_of_lt i.isLt)

/-- The signed diffusive flux at the same actual node is nonpositive a.e. -/
theorem nodal_flux_nonpos {κ B : ℝ} (data : Data h κ B) (depth : 0 < h)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r})
    (nonnegative : ∀ t ∈ Icc 0 (finish steps 0), 0 ≤ data.q t) (i : Fin n) :
    ∀ᵐ y ∂depthMeasure h, flux data steps i y ≤ 0 := by
  obtain ⟨G, _, contact, sign⟩ := nodal_slope_has_nonpos_rep data depth steps nonnegative i
  filter_upwards [flux_coe data steps i, contact,
    ae_restrict_mem (μ := volume) (s := Icc 0 h) measurableSet_Icc] with y fluxAt slopeAt inside
  rw [fluxAt, slopeAt]
  exact mul_nonpos_of_nonneg_of_nonpos (data.positive.le.trans (data.band (cellEnd steps 0 i) y).1)
    (sign y inside)

/-- The actual anchored velocity of each step has the nonnegative
antitone representative with zero bed trace on the same physical slab. -/
theorem nodal_velocity_shape {κ B : ℝ} (data : Data h κ B) (depth : 0 < h)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r})
    (nonnegative : ∀ t ∈ Icc 0 (finish steps 0), 0 ≤ data.q t) (i : Fin n) :
    let U (y : ℝ) := traceAt h y (slope data steps i)
    (⇑(state data steps (i + 1) (Nat.succ_le_of_lt i.isLt)) =ᵐ[depthMeasure h] U) ∧
      ContinuousOn U (Icc 0 h) ∧ AntitoneOn U (Icc 0 h) ∧
      (∀ y ∈ Icc 0 h, 0 ≤ U y) ∧ U h = 0 := by
  let U (y : ℝ) := traceAt h y (slope data steps i)
  have continuousU : ContinuousOn U (Icc 0 h) := trace_continuous depth.le (slope data steps i)
  obtain ⟨G, continuousG, contact, sign⟩ := nodal_slope_has_nonpos_rep data depth steps nonnegative i
  have derivative (y : ℝ) (inside : y ∈ Ioo 0 h) : HasDerivAt U (G y) y :=
    (trace_deriv_within depth.le continuousG contact (Ioo_subset_Icc_self inside)).hasDerivAt
      (Icc_mem_nhds inside.1 inside.2)
  have antitone : AntitoneOn U (Icc 0 h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 h) continuousU
    · rw [interior_Icc]
      exact fun y hy => (derivative y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(derivative y hy).deriv]
      exact sign y (Ioo_subset_Icc_self hy)
  have bed : U h = 0 := trace_bed_eq_zero depth.le (slope data steps i)
  refine ⟨state_succ_coe data steps i, continuousU, antitone, ?_, bed⟩
  intro y inside
  rw [← bed]
  exact antitone inside ⟨depth.le, le_rfl⟩ inside.2

end
end Navier.Semantics.DriftNearUniformStepComparison

/-- info: 'Navier.Semantics.DriftNearUniformStepComparison.adjoint_coe_cumulative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformStepComparison.adjoint_coe_cumulative

/-- info: 'Navier.Semantics.DriftNearUniformStepComparison.step_integrated_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformStepComparison.step_integrated_balance

/-- info: 'Navier.Semantics.DriftNearUniformStepComparison.step_cumulative_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformStepComparison.step_cumulative_le

/-- info: 'Navier.Semantics.DriftNearUniformStepComparison.nodal_cumulative_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformStepComparison.nodal_cumulative_le

/-- info: 'Navier.Semantics.DriftNearUniformStepComparison.ramp_nodal_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformStepComparison.ramp_nodal_survival

/-- info: 'Navier.Semantics.DriftNearUniformStepComparison.step_flux_profile_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformStepComparison.step_flux_profile_law

/-- info: 'Navier.Semantics.DriftNearUniformStepComparison.step_preserves_flux_and_slope_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformStepComparison.step_preserves_flux_and_slope_sign

/-- info: 'Navier.Semantics.DriftNearUniformStepComparison.nodal_slope_has_nonpos_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformStepComparison.nodal_slope_has_nonpos_rep

/-- info: 'Navier.Semantics.DriftNearUniformStepComparison.nodal_flux_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformStepComparison.nodal_flux_nonpos

/-- info: 'Navier.Semantics.DriftNearUniformStepComparison.nodal_velocity_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformStepComparison.nodal_velocity_shape
