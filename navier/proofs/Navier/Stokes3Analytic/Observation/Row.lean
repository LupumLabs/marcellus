import Navier.Stokes3Analytic.Trace

/-! The static sharp terminal traction row is the zero-dual case of the adjoint identity.

For one component `i`, the traction difference of `u` and `v` (convection pressures plus a common
forcing pressure) is linear in `e = u - v` up to the diagonal pressure:

`(traction u - traction v) i = ∑_l ∑_k row l k * e l k + pressureTraction (pressure e e) i`,

no conjugation. The row is `rowVisc + rowPress`: the viscous row reads off
`(s W_l i nu shear e_l) i`; the pressure row collects the cross pressures `pressure e v` and
`pressure v e`, which reindex to the same double sum
`∑_j ∑_m W_{m+j} (kappa_{m+j} · v_m) (kappa_{m+j} · e_j) / |kappa_{m+j}|^2`, hence the factor `2`.
A solenoidal mean-zero `e` sees a row only through its Leray projection, so
`‖leray L l (row l)‖ <= M w_rho l` for every mode gives
`|(traction u - traction v) i| <= M A_rho(e) + area A_0(e)^2 / 2`, the quadratic term by
`Pressure.pressure_diag_le`; tangential components have no quadratic term. `M` is certified
outside Lean by enumeration on a box of modes and a tail bound, combined by `row_le_of_box`. -/

namespace Navier.Stokes3Analytic.Observation

open Bilinear Pressure Trace

/-! ### The pairing -/

/-- Bilinear pairing `∑_l ∑_k a l k * z l k` of a row family with coefficients, without
conjugation, as in `Bilinear.dot`. -/
noncomputable def pairing (a z : Coeff) : ℂ := ∑' l, ∑ k, a l k * z l k

/-- Componentwise conjugate. -/
noncomputable def conjugate (z : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun k => starRingEnd ℂ (z k)

theorem norm_conjugate (z : EuclideanSpace ℂ (Fin 3)) : ‖conjugate z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [conjugate]

/-- The bilinear contraction is the Hermitian inner product with the conjugate. -/
theorem contract_eq_inner (w z : EuclideanSpace ℂ (Fin 3)) :
    ∑ k, w k * z k = inner ℂ (conjugate z) w := by
  simp [conjugate, PiLp.inner_apply]

theorem norm_contract_le (w z : EuclideanSpace ℂ (Fin 3)) : ‖∑ k, w k * z k‖ ≤ ‖w‖ * ‖z‖ := by
  rw [contract_eq_inner, mul_comm, ← norm_conjugate z]
  exact norm_inner_le_norm _ _

theorem contract_tsum {f : Mode → EuclideanSpace ℂ (Fin 3)} (summable : Summable f)
    (z : EuclideanSpace ℂ (Fin 3)) : ∑ k, (∑' m, f m) k * z k = ∑' m, ∑ k, f m k * z k := by
  simp only [contract_eq_inner, ← innerSL_apply_apply, (innerSL ℂ (conjugate z)).map_tsum summable]

theorem contract_smul_kappaC (L : Lengths) (c : ℂ) (l : Mode) (z : EuclideanSpace ℂ (Fin 3)) :
    ∑ k, (c • kappaC L l) k * z k = c * dot L l z := by
  simp only [kappaC, PiLp.smul_apply, smul_eq_mul, dot, Finset.mul_sum, mul_assoc]

/-- Against `z` with `kappa l · z = 0`, `l ≠ 0`, a row is seen only through its Leray
projection. -/
theorem contract_leray (L : Lengths) {l : Mode} (nonzero : l ≠ 0) (w : EuclideanSpace ℂ (Fin 3))
    {z : EuclideanSpace ℂ (Fin 3)} (solenoidal : dot L l z = 0) :
    ∑ k, leray L l w k * z k = ∑ k, w k * z k := by
  have along : ∀ c : ℂ, ∑ k, c * ((kappa L l k : ℝ) : ℂ) * z k = c * dot L l z := fun c => by
    rw [dot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [leray_apply L nonzero, sub_mul, Finset.sum_sub_distrib, along, solenoidal, mul_zero,
    sub_zero]

/-- Hölder through Leray: a row whose projections are at most `M w_rho` pairs with a solenoidal
mean-zero `z` to at most `M ‖z‖_rho`. -/
theorem norm_pairing_le {ρ M : ℝ} {L : Lengths} {a z : Coeff} (finite : InX ρ L z)
    (solenoidal : Solenoidal L z) (mean : MeanZero z)
    (projected : ∀ l, ‖leray L l (a l)‖ ≤ M * weight ρ L l) :
    ‖pairing a z‖ ≤ M * normRho ρ L z := by
  rw [pairing, normRho, ← tsum_mul_left]
  refine tsum_of_norm_bounded (finite.mul_left M).hasSum fun l => ?_
  by_cases zero : l = 0
  · subst zero
    simp [show z 0 = 0 from mean]
  rw [← contract_leray L zero (a l) (solenoidal l), ← mul_assoc]
  exact (norm_contract_le _ _).trans (mul_le_mul_of_nonneg_right (projected l) (norm_nonneg _))

/-! ### The cross pressures on the patch -/

theorem summable_norm {L : Lengths} {z : Coeff} (finite : InX 0 L z) :
    Summable fun l => ‖z l‖ :=
  finite.congr fun l => by rw [weight_zero, one_mul]

/-- The patch-weighted pressure pair, reindexed by input modes `(p, q)`, `l = p + q`:
`W_l (kappa_l · a_p) (kappa_l · b_q) / |kappa_l|^2`, zero at `l = 0`. -/
noncomputable def kernel (L : Lengths) (P : Patch) (a b : Coeff) (x : Mode × Mode) : ℂ :=
  patchIntegral L P (x.1 + x.2) * (dot L (x.1 + x.2) (a x.1) * dot L (x.1 + x.2) (b x.2)) /
    ((‖kappa L (x.1 + x.2)‖ ^ 2 : ℝ) : ℂ)

theorem norm_kernel_le (L : Lengths) (P : Patch) (a b : Coeff) (x : Mode × Mode) :
    ‖kernel L P a b x‖ ≤ P.area * (‖a x.1‖ * ‖b x.2‖) := by
  rw [kernel, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_div_assoc]
  refine mul_le_mul (patch_integral_norm_le L P _) (div_le_of_le_mul₀ (by positivity)
    (by positivity) ?_) (by positivity) P.area_nonneg
  calc ‖dot L (x.1 + x.2) (a x.1)‖ * ‖dot L (x.1 + x.2) (b x.2)‖
      ≤ (‖kappa L (x.1 + x.2)‖ * ‖a x.1‖) * (‖kappa L (x.1 + x.2)‖ * ‖b x.2‖) :=
        mul_le_mul (norm_dot_le _ _ _) (norm_dot_le _ _ _) (norm_nonneg _) (by positivity)
    _ = ‖a x.1‖ * ‖b x.2‖ * ‖kappa L (x.1 + x.2)‖ ^ 2 := by ring

theorem kernel_summable {L : Lengths} (P : Patch) {a b : Coeff} (finite_a : InX 0 L a)
    (finite_b : InX 0 L b) : Summable (kernel L P a b) :=
  Summable.of_norm_bounded ((Summable.mul_of_nonneg (summable_norm finite_a)
    (summable_norm finite_b) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left P.area)
    (norm_kernel_le L P a b)

theorem tsum_kernel_comm (L : Lengths) (P : Patch) (a b : Coeff) :
    ∑' x, kernel L P b a x = ∑' x, kernel L P a b x := by
  rw [← (Equiv.prodComm Mode Mode).tsum_eq (kernel L P b a)]
  refine tsum_congr fun x => ?_
  simp only [kernel, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm x.2 x.1,
    mul_comm (dot L (x.1 + x.2) (b x.2))]

/-- `∑_l W_l pressure a b l = -∑_{(p,q)} kernel (p, q)`, by `Bilinear.shear`. -/
theorem tsum_patch_pressure {L : Lengths} (P : Patch) {a b : Coeff} (finite_a : InX 0 L a)
    (finite_b : InX 0 L b) :
    ∑' l, patchIntegral L P l * pressure L a b l = -∑' x, kernel L P a b x := by
  have sheared : Summable fun x => kernel L P a b (Bilinear.shear x) :=
    Bilinear.shear.summable_iff.mpr (kernel_summable P finite_a finite_b)
  rw [← Bilinear.shear.tsum_eq (kernel L P a b), sheared.tsum_prod, ← tsum_neg]
  refine tsum_congr fun l => ?_
  have fiber : ∀ m, kernel L P a b (Bilinear.shear (l, m)) =
      patchIntegral L P l * pair L a b l m / ((‖kappa L l‖ ^ 2 : ℝ) : ℂ) := fun m => by
    simp only [kernel, Bilinear.shear, Equiv.coe_fn_mk, sub_add_cancel, pair]
  rw [tsum_congr fiber, tsum_div_const, tsum_mul_left, pressure]
  ring

/-- `pressureTraction p` points along the normal. -/
theorem pressureTraction_apply (L : Lengths) (P : Patch) (p : Scalar) (i : Fin 3) :
    pressureTraction L P p i =
      if i = P.axis then -(P.sign * ∑' l, patchIntegral L P l * p l) else 0 := by
  rw [pressureTraction, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Tangential components carry no pressure. -/
theorem pressureTraction_tangent (L : Lengths) (P : Patch) (p : Scalar) {i : Fin 3}
    (tangential : i ≠ P.axis) : pressureTraction L P p i = 0 := by
  rw [pressureTraction_apply, if_neg tangential]

theorem pressureTraction_add {L : Lengths} (P : Patch) {p q : Scalar} (finite_p : InS 0 L p)
    (finite_q : InS 0 L q) :
    pressureTraction L P (p + q) = pressureTraction L P p + pressureTraction L P q := by
  have := pressureTraction_sub P (finite_p.add finite_q) finite_q
  rw [add_sub_cancel_right] at this
  rw [← this, sub_add_cancel]

/-! ### The row -/

/-- Viscous row of component `i`: `∑_k rowVisc l k * z k = (s W_l i nu shear z) i`. -/
noncomputable def rowVisc (nu : ℝ) (L : Lengths) (P : Patch) (i : Fin 3) (l : Mode) :
    EuclideanSpace ℂ (Fin 3) :=
  (P.sign * (patchIntegral L P l * (Complex.I * nu))) •
    (((kappa L l P.axis : ℝ) : ℂ) • EuclideanSpace.single i 1 +
      ((kappa L l i : ℝ) : ℂ) • EuclideanSpace.single P.axis 1)

/-- Pressure row of component `i` along the reference `v`:
`2 s [i = axis] ∑_m W_{m+j} (kappa_{m+j} · v_m) kappa_{m+j} / |kappa_{m+j}|^2`. -/
noncomputable def rowPress (L : Lengths) (P : Patch) (v : Coeff) (i : Fin 3) (j : Mode) :
    EuclideanSpace ℂ (Fin 3) :=
  (if i = P.axis then 2 * P.sign else 0) •
    ∑' m, (patchIntegral L P (m + j) * dot L (m + j) (v m) /
      ((‖kappa L (m + j)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (m + j)

/-- The static sharp row of component `i` along the reference `v`. -/
noncomputable def row (nu : ℝ) (L : Lengths) (P : Patch) (v : Coeff) (i : Fin 3) (l : Mode) :
    EuclideanSpace ℂ (Fin 3) :=
  rowVisc nu L P i l + rowPress L P v i l

/-- Off the normal the pressure row vanishes. -/
theorem row_tangent (nu : ℝ) (L : Lengths) (P : Patch) (v : Coeff) {i : Fin 3}
    (tangential : i ≠ P.axis) : row nu L P v i = rowVisc nu L P i := by
  funext l
  simp [row, rowPress, tangential]

theorem contract_rowVisc (nu : ℝ) (L : Lengths) (P : Patch) (i : Fin 3) (l : Mode)
    (z : EuclideanSpace ℂ (Fin 3)) :
    ∑ k, rowVisc nu L P i l k * z k =
      P.sign * ((patchIntegral L P l * (Complex.I * nu)) • Trace.shear L P.axis l z) i := by
  rw [contract_eq_inner, rowVisc, inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [conjugate, PiLp.toLp_apply, Complex.conj_conj, one_mul, Trace.shear, kappaC,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- The inner series of the pressure row converges absolutely: its terms are at most
`area |v_m|`. -/
theorem rowPress_summable (L : Lengths) (P : Patch) {v : Coeff} (finite_v : InX 0 L v)
    (j : Mode) :
    Summable fun m => (patchIntegral L P (m + j) * dot L (m + j) (v m) /
      ((‖kappa L (m + j)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (m + j) := by
  refine Summable.of_norm_bounded ((summable_norm finite_v).mul_left P.area) fun m => ?_
  rw [norm_smul, norm_kappaC, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have trade : ‖dot L (m + j) (v m)‖ * ‖kappa L (m + j)‖ ≤ ‖v m‖ * ‖kappa L (m + j)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (norm_dot_le L _ (v m)) (norm_nonneg _)).trans_eq (by ring)
  calc ‖patchIntegral L P (m + j)‖ * ‖dot L (m + j) (v m)‖ / ‖kappa L (m + j)‖ ^ 2 *
        ‖kappa L (m + j)‖
      = ‖patchIntegral L P (m + j)‖ *
          (‖dot L (m + j) (v m)‖ * ‖kappa L (m + j)‖ / ‖kappa L (m + j)‖ ^ 2) := by ring
    _ ≤ P.area * ‖v m‖ := mul_le_mul (patch_integral_norm_le L P _)
        (div_le_of_le_mul₀ (by positivity) (norm_nonneg _) trade) (by positivity) P.area_nonneg

theorem contract_rowPress {L : Lengths} (P : Patch) {v : Coeff} (finite_v : InX 0 L v)
    (e : Coeff) (i : Fin 3) (j : Mode) :
    ∑ k, rowPress L P v i j k * e j k =
      (if i = P.axis then 2 * P.sign else 0) * ∑' m, kernel L P v e (m, j) := by
  simp only [rowPress, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [contract_tsum (rowPress_summable L P finite_v j)]
  congr 1
  refine tsum_congr fun m => ?_
  rw [contract_smul_kappaC]
  simp only [kernel]
  ring

/-- The pressure row pairs with `e` to `2 s [i = axis] ∑_{(m,j)} kernel v e (m, j)`. -/
theorem hasSum_rowPress {L : Lengths} (P : Patch) {v e : Coeff} (finite_v : InX 0 L v)
    (finite_e : InX 0 L e) (i : Fin 3) :
    HasSum (fun j => ∑ k, rowPress L P v i j k * e j k)
      ((if i = P.axis then 2 * P.sign else 0) * ∑' x, kernel L P v e x) := by
  have swapped : Summable fun x : Mode × Mode => kernel L P v e x.swap :=
    (Equiv.prodComm Mode Mode).summable_iff.mpr (kernel_summable P finite_v finite_e)
  have total : ∑' x : Mode × Mode, kernel L P v e x.swap = ∑' x, kernel L P v e x :=
    (Equiv.prodComm Mode Mode).tsum_eq _
  have fibers := (swapped.hasSum.prod_fiberwise fun j => (swapped.prod_factor j).hasSum).mul_left
    (if i = P.axis then 2 * P.sign else 0)
  rw [total] at fibers
  have rows : (fun j => ∑ k, rowPress L P v i j k * e j k) = fun j =>
      (if i = P.axis then 2 * P.sign else 0) * ∑' m, kernel L P v e (j, m).swap :=
    funext (contract_rowPress P finite_v e i)
  rw [rows]
  exact fibers

/-! ### The exact identity -/

/-- The exact row identity: component `i` of the traction difference is the row pairing with
`u - v` plus the diagonal pressure traction. -/
theorem traction_sub_apply {nu ρ : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v)
    (i : Fin 3) :
    (traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) i =
      pairing (row nu L P v i) (u - v) + pressureTraction L P (pressure L (u - v) (u - v)) i := by
  have finite_e := finite_u.sub finite_v
  have zero_u := inX_zero radius.le finite_u
  have zero_v := inX_zero radius.le finite_v
  have zero_e := inX_zero radius.le finite_e
  have member := fun {a b : Coeff} (ha : InX 0 L a) (hb : InX 0 L b) =>
    (pressure_estimate le_rfl ha hb).2.1
  have split :
      traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f) =
        viscous nu L P (u - v) + (pressureTraction L P (pressure L (u - v) (u - v)) +
          (pressureTraction L P (pressure L (u - v) v) +
            pressureTraction L P (pressure L v (u - v)))) := by
    rw [traction, traction, add_sub_add_comm,
      viscous_sub P viscosity radius finite_u finite_v solenoidal_u solenoidal_v,
      pressureTraction_sub P ((member zero_u zero_u).add forcing)
        ((member zero_v zero_v).add forcing),
      add_sub_add_right_eq_sub, pressure_sub le_rfl zero_u zero_v,
      pressureTraction_add P ((member zero_e zero_e).add (member zero_e zero_v))
        (member zero_v zero_e),
      pressureTraction_add P (member zero_e zero_e) (member zero_e zero_v), add_assoc]
  have visc : HasSum (fun l => ∑ k, rowVisc nu L P i l k * (u - v) l k)
      (viscous nu L P (u - v) i) := by
    simp only [contract_rowVisc]
    rw [viscous, PiLp.smul_apply, smul_eq_mul]
    exact ((EuclideanSpace.proj i).hasSum (viscous_summable P viscosity radius finite_e
      (solenoidal_sub solenoidal_u solenoidal_v)).hasSum).mul_left P.sign
  have cross : pressureTraction L P (pressure L (u - v) v) i +
      pressureTraction L P (pressure L v (u - v)) i =
        (if i = P.axis then 2 * P.sign else 0) * ∑' x, kernel L P v (u - v) x := by
    rw [pressureTraction_apply, pressureTraction_apply, tsum_patch_pressure P zero_e zero_v,
      tsum_patch_pressure P zero_v zero_e, tsum_kernel_comm L P v (u - v)]
    split_ifs <;> ring
  have total := visc.add (hasSum_rowPress P zero_v zero_e i)
  have pairing_eq : pairing (row nu L P v i) (u - v) = viscous nu L P (u - v) i +
      (if i = P.axis then 2 * P.sign else 0) * ∑' x, kernel L P v (u - v) x := by
    rw [pairing, ← total.tsum_eq]
    refine tsum_congr fun l => ?_
    simp only [row, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  rw [split, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, cross, pairing_eq]
  ring

/-! ### The sharp row bound -/

/-- The static sharp terminal row: if the projected row of component `i` is at most `M w_rho`
mode by mode, then `|(traction u - traction v) i| <= M A_rho(e) + area A_0(e)^2 / 2`. -/
theorem bridge_row {nu ρ M : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v)
    (mean_u : MeanZero u) (mean_v : MeanZero v) (i : Fin 3)
    (projected : ∀ l, ‖leray L l (row nu L P v i l)‖ ≤ M * weight ρ L l) :
    ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) i‖ ≤
      M * normRho ρ L (u - v) + P.area * (1 / 2 * normRho 0 L (u - v) ^ 2) := by
  have finite_e := finite_u.sub finite_v
  have solenoidal_e := solenoidal_sub solenoidal_u solenoidal_v
  have mean_e := meanZero_sub mean_u mean_v
  have diagonal := pressure_diag_le le_rfl (inX_zero radius.le finite_e) solenoidal_e mean_e
  rw [traction_sub_apply P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v]
  refine (norm_add_le _ _).trans (add_le_add
    (norm_pairing_le finite_e solenoidal_e mean_e projected) ?_)
  exact ((PiLp.norm_apply_le _ i).trans (pressure_trace_le_normS P diagonal.1)).trans
    (mul_le_mul_of_nonneg_left diagonal.2 P.area_nonneg)

/-- Tangential components, `i ≠ axis`: no quadratic term. -/
theorem bridge_row_tangent {nu ρ M : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v)
    (mean_u : MeanZero u) (mean_v : MeanZero v) {i : Fin 3} (tangential : i ≠ P.axis)
    (projected : ∀ l, ‖leray L l (row nu L P v i l)‖ ≤ M * weight ρ L l) :
    ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) i‖ ≤
      M * normRho ρ L (u - v) := by
  rw [traction_sub_apply P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v,
    pressureTraction_tangent L P _ tangential, add_zero]
  exact norm_pairing_le (finite_u.sub finite_v) (solenoidal_sub solenoidal_u solenoidal_v)
    (meanZero_sub mean_u mean_v) projected

/-- The row bound at a certified radius `A_rho(u - v) <= r`: `M r + area r^2 / 2`. -/
theorem bridge_row_of_checks {nu ρ M r : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    {f : Scalar} (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u)
    (finite_v : InX ρ L v) (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u)
    (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u) (mean_v : MeanZero v) (i : Fin 3)
    (projected : ∀ l, ‖leray L l (row nu L P v i l)‖ ≤ M * weight ρ L l)
    (hR : normRho ρ L (u - v) ≤ r) :
    ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) i‖ ≤
      M * r + P.area * (1 / 2 * r ^ 2) := by
  have M_nonneg : 0 ≤ M := by
    have := projected 0
    rw [show leray L 0 (row nu L P v i 0) = 0 by simp [leray], norm_zero] at this
    exact nonneg_of_mul_nonneg_left this (weight_pos ρ L 0)
  have A0 := normRho_zero_le radius.le (finite_u.sub finite_v)
  have A0_nonneg := normRho_nonneg 0 L (u - v)
  refine (bridge_row P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v
    mean_u mean_v i projected).trans ?_
  have := P.area_nonneg
  have square : normRho 0 L (u - v) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ A0_nonneg (A0.trans hR) 2
  have linear := mul_le_mul_of_nonneg_left hR M_nonneg
  have quadratic := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left square
    (by norm_num : (0 : ℝ) ≤ 1 / 2)) this
  linarith

/-! ### Joint tangential bound -/

private theorem norm_sq_eq_axis (axis : Fin 3) (z : EuclideanSpace ℂ (Fin 3)) :
    ‖z‖ ^ 2 = ‖z axis‖ ^ 2 + (‖z (tangent axis 0)‖ ^ 2 + ‖z (tangent axis 1)‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases axis <;> simp [tangent, Fin.sum_univ_three] <;> ring

/-- The two tangential components together cost at most one viscous trace bound. -/
theorem bridge_row_tangents_sq_le {nu ρ : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    {f : Scalar} (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u)
    (finite_v : InX ρ L v) (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v) :
    let z := traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)
    ‖z (tangent P.axis 0)‖ ^ 2 + ‖z (tangent P.axis 1)‖ ^ 2 ≤
      (P.area * (nu / (Real.exp 1 * ρ)) * normRho ρ L (u - v)) ^ 2 := by
  dsimp only
  have off_axis (j : Fin 2) : tangent P.axis j ≠ P.axis := by
    generalize P.axis = axis
    fin_cases axis <;> fin_cases j <;> decide
  have tangential (j : Fin 2) :
      (traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f))
        (tangent P.axis j) = viscous nu L P (u - v) (tangent P.axis j) := by
    rw [PiLp.sub_apply, traction, traction, PiLp.add_apply, PiLp.add_apply,
      pressureTraction_tangent L P (pressure L u u + f) (off_axis j),
      pressureTraction_tangent L P (pressure L v v + f) (off_axis j), add_zero, add_zero,
      ← PiLp.sub_apply, viscous_sub P viscosity radius finite_u finite_v solenoidal_u solenoidal_v]
  rw [tangential 0, tangential 1]
  calc
    _ ≤ ‖viscous nu L P (u - v)‖ ^ 2 := by
      rw [norm_sq_eq_axis P.axis]
      exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _)
      (viscous_trace_le P viscosity radius (finite_u.sub finite_v)
        (solenoidal_sub solenoidal_u solenoidal_v)) 2

/-- Given the three component allowances, a checked radius can use the smaller of
the separate tangential squares and the joint bound from the pinned Euler lower bound. -/
theorem bridge_row_joint_of_checks {nu ρ r R : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    {f : Scalar} (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u)
    (finite_v : InX ρ L v) (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v)
    (bounds : Fin 3 → ℝ)
    (components : ∀ i,
      ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) i‖ ≤
        bounds i)
    (hR : normRho ρ L (u - v) ≤ r) (R_nonneg : 0 ≤ R)
    (check : bounds P.axis ^ 2 + min
      (bounds (tangent P.axis 0) ^ 2 + bounds (tangent P.axis 1) ^ 2)
      ((P.area * (nu / ((27182818283 / 10 ^ 10) * ρ)) * r) ^ 2) ≤ R ^ 2) :
    ‖traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)‖ ≤ R := by
  let z := traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)
  let eLo : ℝ := 27182818283 / 10 ^ 10
  let c := nu / (eLo * ρ)
  have eLo_pos : 0 < eLo := by norm_num [eLo]
  have denominator_pos := mul_pos eLo_pos radius
  have c_nonneg : 0 ≤ c := div_nonneg viscosity denominator_pos.le
  have c_check : c * eLo * ρ = nu := by
    rw [mul_assoc]
    exact div_mul_cancel₀ nu denominator_pos.ne'
  have eLo_le : eLo ≤ Real.exp 1 := by
    have lower := Real.exp_one_gt_d9.le
    norm_num [eLo] at lower ⊢
    exact lower
  have c_le := viscous_constant_le radius c_nonneg eLo_le c_check.symm.le
  have trace_nonneg : 0 ≤ P.area * (nu / (Real.exp 1 * ρ)) * normRho ρ L (u - v) :=
    mul_nonneg (mul_nonneg P.area_nonneg (div_nonneg viscosity (by positivity))) (normRho_nonneg ρ L _)
  have joint :
      ‖z (tangent P.axis 0)‖ ^ 2 + ‖z (tangent P.axis 1)‖ ^ 2 ≤ (P.area * c * r) ^ 2 := by
    refine (bridge_row_tangents_sq_le P viscosity radius finite_u finite_v
      solenoidal_u solenoidal_v).trans (pow_le_pow_left₀ trace_nonneg ?_ 2)
    exact mul_le_mul (mul_le_mul_of_nonneg_left c_le P.area_nonneg) hR
      (normRho_nonneg ρ L _) (mul_nonneg P.area_nonneg c_nonneg)
  have component_sq (i : Fin 3) : ‖z i‖ ^ 2 ≤ bounds i ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (components i) 2
  change ‖z‖ ≤ R
  apply (sq_le_sq₀ (norm_nonneg _) R_nonneg).mp
  rw [norm_sq_eq_axis P.axis]
  refine (add_le_add (component_sq P.axis)
    (le_min (add_le_add (component_sq _) (component_sq _)) joint)).trans ?_
  simpa only [c, eLo] using check

/-! ### Box split -/

/-- Modes in the box `|l a| <= N a`. -/
def InBox (N : Fin 3 → ℕ) (l : Mode) : Prop := ∀ a, |l a| ≤ N a

/-- A row bound from a box bound and a tail bound. -/
theorem row_le_of_box {ρ Mbox Mtail : ℝ} {L : Lengths} {a : Coeff} (N : Fin 3 → ℕ)
    (box : ∀ l, InBox N l → ‖leray L l (a l)‖ ≤ Mbox * weight ρ L l)
    (tail : ∀ l, ¬ InBox N l → ‖leray L l (a l)‖ ≤ Mtail * weight ρ L l) (l : Mode) :
    ‖leray L l (a l)‖ ≤ max Mbox Mtail * weight ρ L l := by
  by_cases inside : InBox N l
  · exact (box l inside).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_pos ρ L l).le)
  · exact (tail l inside).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_pos ρ L l).le)

end Navier.Stokes3Analytic.Observation

/-- info: 'Navier.Stokes3Analytic.Observation.norm_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_conjugate

/-- info: 'Navier.Stokes3Analytic.Observation.contract_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.contract_eq_inner

/-- info: 'Navier.Stokes3Analytic.Observation.norm_contract_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_contract_le

/-- info: 'Navier.Stokes3Analytic.Observation.contract_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.contract_tsum

/-- info: 'Navier.Stokes3Analytic.Observation.contract_smul_kappaC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.contract_smul_kappaC

/-- info: 'Navier.Stokes3Analytic.Observation.contract_leray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.contract_leray

/-- info: 'Navier.Stokes3Analytic.Observation.norm_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_pairing_le

/-- info: 'Navier.Stokes3Analytic.Observation.summable_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.summable_norm

/-- info: 'Navier.Stokes3Analytic.Observation.norm_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_kernel_le

/-- info: 'Navier.Stokes3Analytic.Observation.kernel_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.kernel_summable

/-- info: 'Navier.Stokes3Analytic.Observation.tsum_kernel_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.tsum_kernel_comm

/-- info: 'Navier.Stokes3Analytic.Observation.tsum_patch_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.tsum_patch_pressure

/-- info: 'Navier.Stokes3Analytic.Observation.pressureTraction_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.pressureTraction_apply

/-- info: 'Navier.Stokes3Analytic.Observation.pressureTraction_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.pressureTraction_tangent

/-- info: 'Navier.Stokes3Analytic.Observation.pressureTraction_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.pressureTraction_add

/-- info: 'Navier.Stokes3Analytic.Observation.row_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.row_tangent

/-- info: 'Navier.Stokes3Analytic.Observation.contract_rowVisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.contract_rowVisc

/-- info: 'Navier.Stokes3Analytic.Observation.rowPress_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.rowPress_summable

/-- info: 'Navier.Stokes3Analytic.Observation.contract_rowPress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.contract_rowPress

/-- info: 'Navier.Stokes3Analytic.Observation.hasSum_rowPress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.hasSum_rowPress

/-- info: 'Navier.Stokes3Analytic.Observation.traction_sub_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.traction_sub_apply

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row_tangent

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row_of_checks

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row_tangents_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row_tangents_sq_le

/-- info: 'Navier.Stokes3Analytic.Observation.bridge_row_joint_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.bridge_row_joint_of_checks

/-- info: 'Navier.Stokes3Analytic.Observation.row_le_of_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.row_le_of_box
