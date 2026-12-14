import Navier.Semantics.TractionCapBoundary
import Navier.Semantics.TractionCapWitness
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Conditional stationary work-to-scalar comparison.

The boundary field and top velocity use the same explicit measure. The scalar
ledger uses the same density, viscosity, Korn constant and full defect cap as
the polynomial witness. With squared radius `e = 2Z`, dissipation
`D = 2μ ||ε(v)||²` and signed boundary pairing `W = <Bη,vη>`, the stationary
balance is `e'/2 + D ≤ -W`.

This module proves the L2 pairing estimate and the algebraic composition. The
physical trace, Korn inequality, kinetic coercivity and energy balance remain
independent premises. A boundary cap allowing spatially varying pressure does
not by itself justify this stationary balance or zero bulk residual. No exact
solution, graph tube, initial compatibility or persistence from zero is inferred.
-/

namespace Navier.Semantics.TractionCapWork

open MeasureTheory Set Filter TractionCapBoundary TractionCap
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem cartesian_l2_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (B : X → Cartesian) (hB : MemLp B 2 μ) :
    ‖hB.toLp B‖ = Real.sqrt (∫ x, ‖B x‖ ^ 2 ∂μ) := by
  rw [Lp.norm_toLp, hB.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num [Real.sqrt_eq_rpow]

theorem cartesian_l2_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (B : X → Cartesian) (hB : MemLp B 2 μ) :
    ‖hB.toLp B‖ ^ 2 = ∫ x, ‖B x‖ ^ 2 ∂μ := by
  rw [cartesian_l2_norm, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

theorem boundary_work_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (B vTop : X → Cartesian) (hB : MemLp B 2 μ) (hv : MemLp vTop 2 μ) :
    Integrable (fun x => inner ℝ (B x) (vTop x)) μ := by
  have product_mem : MemLp (fun x => ‖B x‖ * ‖vTop x‖) 1 μ := hv.norm.mul hB.norm
  have product_integrable := memLp_one_iff_integrable.mp product_mem
  apply product_integrable.mono'
    (continuous_inner.comp_aestronglyMeasurable (hB.1.prodMk hv.1))
  exact Eventually.of_forall (fun x => norm_inner_le_norm (𝕜 := ℝ) (B x) (vTop x))

/-- The integral cap bounds the complete Cartesian pairing. The cap and top
velocity must use the identical projected-area measure. -/
theorem boundary_work_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : ℝ} (hG : 0 ≤ G) (B vTop : X → Cartesian)
    (hB : MemLp B 2 μ) (hv : MemLp vTop 2 μ)
    (cap : (∫ x, ‖B x‖ ^ 2 ∂μ) ≤ G ^ 2) :
    |∫ x, inner ℝ (B x) (vTop x) ∂μ| ≤ G * ‖hv.toLp vTop‖ := by
  have cap_norm : ‖hB.toLp B‖ ≤ G :=
    (sq_le_sq₀ (norm_nonneg _) hG).mp (by rwa [cartesian_l2_norm_sq])
  have product_mem : MemLp (fun x => ‖B x‖ * ‖vTop x‖) 1 μ := hv.norm.mul hB.norm
  have holder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hB)
    (by simpa only [ENNReal.ofReal_ofNat] using hv)
  have product_bound : (∫ x, ‖B x‖ * ‖vTop x‖ ∂μ) ≤ ‖hB.toLp B‖ * ‖hv.toLp vTop‖ := by
    rw [cartesian_l2_norm, cartesian_l2_norm, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    simpa only [Real.rpow_two, one_div] using holder
  calc
    _ = ‖∫ x, inner ℝ (B x) (vTop x) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖inner ℝ (B x) (vTop x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖B x‖ * ‖vTop x‖ ∂μ :=
      integral_mono_ae (boundary_work_integrable B vTop hB hv).norm
        (memLp_one_iff_integrable.mp product_mem)
        (Eventually.of_forall (fun x => norm_inner_le_norm (𝕜 := ℝ) (B x) (vTop x)))
    _ ≤ ‖hB.toLp B‖ * ‖hv.toLp vTop‖ := product_bound
    _ ≤ G * ‖hv.toLp vTop‖ := mul_le_mul_of_nonneg_right cap_norm (norm_nonneg _)

/-- A whole-graph cap supplies the preceding pairing bound at every sampled
height. Neither a gradient interpretation nor a physical trace is inferred. -/
theorem stationary_boundary_work_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {M G : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G)
    (restoring pressure : X → ℝ) (tau : X → Cartesian)
    (cap_integrable : Integrable (fun x => capSquared M (restoring x - pressure x) (tau x)) μ)
    (cap_bound : (∫ x, capSquared M (restoring x - pressure x) (tau x) ∂μ) ≤ G ^ 2)
    (height : X → ℝ) (slope : X → Horizontal)
    (admitted : ∀ᵐ x ∂μ, ‖slope x‖ ≤ M)
    (vTop : X → Cartesian)
    (hB : MemLp (fun x => stationaryBoundary (restoring x) (pressure x)
      (tau x) (height x) (slope x)) 2 μ)
    (hv : MemLp vTop 2 μ) :
    |∫ x, inner ℝ (stationaryBoundary (restoring x) (pressure x)
      (tau x) (height x) (slope x)) (vTop x) ∂μ| ≤ G * ‖hv.toLp vTop‖ := by
  apply boundary_work_le hG _ vTop hB hv
  apply stationary_all_graphs_cap hM restoring pressure tau cap_integrable cap_bound
    height slope admitted
  exact hB.integrable_norm_pow (by norm_num)

private theorem abs_fourth (W : ℝ) : |W| ^ 4 = W ^ 4 := by
  calc
    |W| ^ 4 = (|W| ^ 2) ^ 2 := by ring
    _ = (W ^ 2) ^ 2 := by rw [sq_abs]
    _ = W ^ 4 := by ring

/-- The factors 2 in the multiplicative trace and in the physical dissipation
give exactly the factor 2 on the right after e=2Z. All norm scalars are explicit. -/
theorem work_fourth_of_trace_korn {rho mu K G e D W V Vz Eps Tn : ℝ}
    (hrho : 0 < rho) (hmu : 0 < mu) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hV : 0 ≤ V) (hVz : 0 ≤ Vz) (hEps : 0 ≤ Eps) (hTn : 0 ≤ Tn)
    (kinetic : rho * V ^ 2 ≤ e) (dissipation : D = 2 * mu * Eps ^ 2)
    (trace : Tn ^ 2 ≤ 2 * V * Vz) (korn : Vz ≤ K * Eps)
    (work : |W| ≤ G * Tn) :
    W ^ 4 * rho * mu ≤ 2 * K ^ 2 * G ^ 4 * e * D := by
  have hK2 := pow_nonneg hK 2
  have hG4 := pow_nonneg hG 4
  have hV2 := pow_nonneg hV 2
  have hEps2 := pow_nonneg hEps 2
  have hTn2 := pow_nonneg hTn 2
  have work_fourth : W ^ 4 ≤ G ^ 4 * Tn ^ 4 := by
    have powered := pow_le_pow_left₀ (abs_nonneg W) work 4
    simpa only [abs_fourth, mul_pow] using powered
  have trace_fourth : Tn ^ 4 ≤ 4 * V ^ 2 * Vz ^ 2 := by
    calc
      _ = (Tn ^ 2) ^ 2 := by ring
      _ ≤ (2 * V * Vz) ^ 2 := pow_le_pow_left₀ hTn2 trace 2
      _ = _ := by ring
  have korn_squared : Vz ^ 2 ≤ K ^ 2 * Eps ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hVz korn 2
  have work_trace : W ^ 4 ≤ 4 * G ^ 4 * V ^ 2 * Vz ^ 2 := by
    calc
      _ ≤ G ^ 4 * Tn ^ 4 := work_fourth
      _ ≤ G ^ 4 * (4 * V ^ 2 * Vz ^ 2) := mul_le_mul_of_nonneg_left trace_fourth hG4
      _ = _ := by ring
  have work_korn : W ^ 4 ≤ 4 * K ^ 2 * G ^ 4 * V ^ 2 * Eps ^ 2 := by
    calc
      _ ≤ (4 * G ^ 4 * V ^ 2) * Vz ^ 2 := work_trace
      _ ≤ (4 * G ^ 4 * V ^ 2) * (K ^ 2 * Eps ^ 2) :=
        mul_le_mul_of_nonneg_left korn_squared (by positivity)
      _ = _ := by ring
  have scaled := mul_le_mul_of_nonneg_right work_korn (mul_pos hrho hmu).le
  have kinetic_scaled := mul_le_mul_of_nonneg_right kinetic (mul_nonneg hmu.le hEps2)
  calc
    W ^ 4 * rho * mu = W ^ 4 * (rho * mu) := by ring
    _ ≤ (4 * K ^ 2 * G ^ 4 * V ^ 2 * Eps ^ 2) * (rho * mu) := scaled
    _ = (4 * K ^ 2 * G ^ 4) * ((rho * V ^ 2) * (mu * Eps ^ 2)) := by ring
    _ ≤ (4 * K ^ 2 * G ^ 4) * (e * (mu * Eps ^ 2)) :=
      mul_le_mul_of_nonneg_left kinetic_scaled (by positivity)
    _ = 2 * K ^ 2 * G ^ 4 * e * D := by rw [dissipation]; ring

/-- Polynomial Young inequality retaining half the original dissipation. Its
proof never divides by the energy, dissipation, cap, Korn constant or work. -/
theorem quartic_young {W D s : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s)
    (quartic : W ^ 4 ≤ 2 * s ^ 3 * D) : |W| ≤ D / 2 + (3 / 4 : ℝ) * s := by
  have factorization :
      (2 * D + 3 * s) ^ 4 - 512 * D * s ^ 3 =
        (2 * D - s) ^ 2 * (4 * D ^ 2 + 28 * D * s + 81 * s ^ 2) := by ring
  have polynomial : 512 * D * s ^ 3 ≤ (2 * D + 3 * s) ^ 4 := by
    apply sub_nonneg.mp
    rw [factorization]
    positivity
  have fourth : (4 * |W|) ^ 4 ≤ (2 * D + 3 * s) ^ 4 := by
    calc
      _ = 256 * W ^ 4 := by rw [mul_pow, abs_fourth]; norm_num
      _ ≤ 256 * (2 * s ^ 3 * D) := mul_le_mul_of_nonneg_left quartic (by norm_num)
      _ = 512 * D * s ^ 3 := by ring
      _ ≤ _ := polynomial
  have base : 4 * |W| ≤ 2 * D + 3 * s :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp fourth
  linarith

/-- Signed stationary balance plus the scaled work cap imply the stronger
comparison retaining D on the left. Only positive rho*mu is canceled. -/
theorem stationary_dissipation_bound_of_work {rho mu K G e edot D W : ℝ}
    (hrho : 0 < rho) (hmu : 0 < mu) (he : 0 ≤ e) (hD : 0 ≤ D)
    (balance : edot / 2 + D ≤ -W)
    (quartic : W ^ 4 * rho * mu ≤ 2 * K ^ 2 * G ^ 4 * e * D) :
    edot + D ≤ (3 / 2 : ℝ) * capRate rho mu K G * e ^ (1 / 3 : ℝ) := by
  let c := capRate rho mu K G
  let s := c * e ^ (1 / 3 : ℝ)
  have hc : 0 ≤ c := capRate_nonneg hrho hmu
  have hs : 0 ≤ s := mul_nonneg hc (Real.rpow_nonneg he _)
  have coefficient : c ^ 3 * rho * mu = K ^ 2 * G ^ 4 := capRate_cube hrho hmu
  have root_cube : (e ^ (1 / 3 : ℝ)) ^ 3 = e := by
    rw [← Real.rpow_mul_natCast he]
    norm_num
  have s_cube : s ^ 3 = c ^ 3 * e := by dsimp [s]; rw [mul_pow, root_cube]
  have unscaled : W ^ 4 ≤ 2 * c ^ 3 * e * D := by
    apply (mul_le_mul_iff_of_pos_right (mul_pos hrho hmu)).mp
    calc
      W ^ 4 * (rho * mu) = W ^ 4 * rho * mu := by ring
      _ ≤ 2 * K ^ 2 * G ^ 4 * e * D := quartic
      _ = 2 * (K ^ 2 * G ^ 4) * e * D := by ring
      _ = (2 * c ^ 3 * e * D) * (rho * mu) := by rw [← coefficient]; ring
  have work_bound : |W| ≤ D / 2 + (3 / 4 : ℝ) * s :=
    quartic_young hD hs (by rw [s_cube]; simpa only [mul_assoc] using unscaled)
  have signed : -W ≤ |W| := neg_le_abs W
  calc
    edot + D ≤ (3 / 2 : ℝ) * s := by linarith
    _ = _ := by dsimp [s, c]; ring

theorem stationary_forcing_of_work {rho mu K G e edot D W : ℝ}
    (hrho : 0 < rho) (hmu : 0 < mu) (he : 0 ≤ e) (hD : 0 ≤ D)
    (balance : edot / 2 + D ≤ -W)
    (quartic : W ^ 4 * rho * mu ≤ 2 * K ^ 2 * G ^ 4 * e * D) :
    edot ≤ (3 / 2 : ℝ) * capRate rho mu K G * e ^ (1 / 3 : ℝ) := by
  have retained := stationary_dissipation_bound_of_work hrho hmu he hD balance quartic
  linarith

end

end Navier.Semantics.TractionCapWork

namespace Navier.Semantics.TractionCap

open Set TractionCapWork

set_option autoImplicit false

noncomputable section

/-- The forcing premise is derived from signed work and dissipation estimates
on every interior time. An a.e. time balance is not silently promoted to this
pointwise differentiability interface. -/
theorem PolynomialWitness.square_radius_bound_of_work
    {rho mu g K G T y0 q c yUpper N2 heightUpper : ℝ}
    (w : PolynomialWitness rho mu g K G T y0 q c yUpper N2 heightUpper)
    {e edot D W : ℝ → ℝ}
    (continuous : ContinuousOn e (Icc 0 T))
    (nonnegative : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (derivative : ∀ t ∈ Ioo 0 T, HasDerivAt e (edot t) t)
    (dissipation : ∀ t ∈ Ioo 0 T, 0 ≤ D t)
    (balance : ∀ t ∈ Ioo 0 T, edot t / 2 + D t ≤ -W t)
    (quartic : ∀ t ∈ Ioo 0 T,
      W t ^ 4 * rho * mu ≤ 2 * K ^ 2 * G ^ 4 * e t * D t)
    (initial : e 0 ≤ y0 ^ 2) : e T ≤ yUpper ^ 2 := by
  apply w.square_radius_bound continuous nonnegative derivative _ initial
  intro t ht
  exact stationary_forcing_of_work w.density_pos w.viscosity_pos
    (nonnegative t (Ioo_subset_Icc_self ht)) (dissipation t ht) (balance t ht) (quartic t ht)

end

end Navier.Semantics.TractionCap

/-- info: 'Navier.Semantics.TractionCapWork.cartesian_l2_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWork.cartesian_l2_norm

/-- info: 'Navier.Semantics.TractionCapWork.cartesian_l2_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWork.cartesian_l2_norm_sq

/-- info: 'Navier.Semantics.TractionCapWork.boundary_work_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWork.boundary_work_integrable

/-- info: 'Navier.Semantics.TractionCapWork.boundary_work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWork.boundary_work_le

/-- info: 'Navier.Semantics.TractionCapWork.stationary_boundary_work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWork.stationary_boundary_work_le

/-- info: 'Navier.Semantics.TractionCapWork.work_fourth_of_trace_korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWork.work_fourth_of_trace_korn

/-- info: 'Navier.Semantics.TractionCapWork.quartic_young' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWork.quartic_young

/-- info: 'Navier.Semantics.TractionCapWork.stationary_dissipation_bound_of_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWork.stationary_dissipation_bound_of_work

/-- info: 'Navier.Semantics.TractionCapWork.stationary_forcing_of_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapWork.stationary_forcing_of_work

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.square_radius_bound_of_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.square_radius_bound_of_work
