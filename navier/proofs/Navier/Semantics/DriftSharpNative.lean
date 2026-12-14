import Navier.Semantics.DriftSharp
import Navier.Semantics.FreeSurfaceModeTraction

/-! The drift shear production of the poloidal block, bounded by the scalar relaxation.

Native depth `s ∈ [0, 1]`, `0` at the bottom. With `κ = δ / h` the layer variable is
`x = (1 - s) / κ`, and the computational interval `x ∈ [0, L]` is `s ∈ [1 - κ L, 1]`. There the
shear is `g (1 - κ x) = S γ (x)`, and the phases `f_i (x) = φ_i' (1 - κ x)` carry
`∫_{1 - κ L}^1 g ⟨J φ', φ (1) - φ⟩ = κ² S β (f)` with `‖f‖² ≤ ‖φ'‖² / κ`, `‖f'‖² ≤ κ ‖φ''‖²`;
`|α S| δ ≤ a` and `b δ² ≤ d ν` place the cell's relaxation over the profile. Below `1 - κ L`,
Young and `(φ (1) - φ (s))² ≤ (1 - s) ‖φ'‖²` bound the production by the remote functional
`α² h² ∫_0^{1 - κ L} (1 - s) g² ≤ r²`. The strain split
`‖φ''‖² ≤ (1 + θ) ‖φ'' + (q h)² φ‖² + (1 + 1 / θ) (q h)⁴ ‖φ‖²`, `‖φ‖² ≤ ‖φ'‖² / 2`, then gives
the shape of `native_shear_le` with `2 (k + r)` in place of the P1 moment term. -/

namespace Navier.Semantics.DriftSharpNative

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive
open FreeSurfaceCellCertificate FreeSurfaceModeTraction DriftRelaxation DriftGalerkin DriftSharp

set_option autoImplicit false

noncomputable section

/-! ### Profile facts -/

private theorem slope_continuousOn (P : Profile) : ContinuousOn P.slope (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using P.slope_ac.continuousOn

private theorem value_continuousOn (P : Profile) : ContinuousOn P.value (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using P.value_ac.continuousOn

private theorem unit_integrable {f : ℝ → ℝ} (hf : Integrable f unitMeasure) :
    IntervalIntegrable f volume 0 1 := by
  have h : IntegrableOn f (Icc 0 1) volume := hf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (h.mono_set Ioc_subset_Icc_self)

private theorem second_integrable (P : Profile) : IntervalIntegrable P.second volume 0 1 :=
  unit_integrable (P.second_memLp.integrable one_le_two)

private theorem second_sq_integrable (P : Profile) :
    IntervalIntegrable (fun s => P.second s ^ 2) volume 0 1 :=
  unit_integrable P.second_memLp.integrable_sq

private theorem secondL2_sq (P : Profile) :
    ‖P.secondL2‖ ^ 2 = ∫ s in (0 : ℝ)..1, P.second s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (P.second_memLp.toLp P.second) (P.second_memLp.toLp P.second) = _
  rw [inner_toLp, unitIntegral_eq_interval]
  simp only [pow_two]

private theorem curvature_sq (P : Profile) (c : ℝ) :
    ‖P.secondL2 + c • P.valueL2‖ ^ 2 = ∫ s in (0 : ℝ)..1, (P.second s + c * P.value s) ^ 2 := by
  have memLp : MemLp (fun s => P.second s + c * P.value s) 2 unitMeasure :=
    P.second_memLp.add (P.value_memLp.const_mul c)
  have same : P.secondL2 + c • P.valueL2 = memLp.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add P.secondL2 (c • P.valueL2), Lp.coeFn_smul c P.valueL2,
      MemLp.coeFn_toLp P.second_memLp, MemLp.coeFn_toLp P.value_memLp,
      MemLp.coeFn_toLp memLp] with s sum smul second value whole
    have second' : (P.secondL2 : ℝ → ℝ) s = P.second s := second
    have value' : (P.valueL2 : ℝ → ℝ) s = P.value s := value
    rw [sum, whole, Pi.add_apply, smul, Pi.smul_apply, second', value', smul_eq_mul]
  rw [← real_inner_self_eq_norm_sq, same, inner_toLp, unitIntegral_eq_interval]
  simp only [pow_two]

private theorem tail_eq_integral (P : Profile) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.top - P.value s = ∫ t in s..1, P.slope t := by
  have whole := FreeSurfacePhysical.value_eq_integral P (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have part := FreeSurfacePhysical.value_eq_integral P hs
  have split := intervalIntegral.integral_add_adjacent_intervals
    (((slope_continuousOn P).mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc
      (μ := volume) hs.1)
    (((slope_continuousOn P).mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc
      (μ := volume) hs.2)
  unfold Profile.top
  rw [whole, part, ← split]
  ring

private theorem tail_sq_le (P : Profile) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (P.top - P.value s) ^ 2 ≤ (1 - s) * ‖P.slopeL2‖ ^ 2 := by
  have sub : Icc s 1 ⊆ Icc 0 1 := Icc_subset_Icc hs.1 le_rfl
  have cs := integral_sq_le hs.2
    (((slope_continuousOn P).mono sub).intervalIntegrable_of_Icc hs.2)
    ((((slope_continuousOn P).pow 2).mono sub).intervalIntegrable_of_Icc hs.2)
  rw [← tail_eq_integral P hs] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hs.2))
  rw [FreeSurfacePhysical.slopeL2_sq]
  exact intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
    (Filter.Eventually.of_forall fun t => sq_nonneg (P.slope t))
    (((slope_continuousOn P).pow 2).intervalIntegrable_of_Icc zero_le_one)

private theorem turn_inner (a b : PhaseVector) :
    inner ℝ (phaseTurn a) b = a 1 * b 0 - a 0 * b 1 := by
  simp [phaseTurn_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-! ### The layer variable -/

private theorem reflect_mem {κ L x : ℝ} (hκ : 0 < κ) (hx : x ∈ Icc 0 L) :
    1 - κ * x ∈ Icc (1 - κ * L) 1 :=
  ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩

private theorem reflect_unit {κ L x : ℝ} (hκ : 0 < κ) (inside : κ * L ≤ 1) (hx : x ∈ Icc 0 L) :
    1 - κ * x ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩

private theorem comp_reflect {G : ℝ → ℝ} {κ L : ℝ} (hκ : 0 < κ)
    (hG : IntervalIntegrable G volume (1 - κ * L) 1) :
    IntervalIntegrable (fun x => G (1 - κ * x)) volume 0 L := by
  have h1 := hG.comp_sub_left 1
  have h2 := h1.comp_mul_left (c := κ)
  have e1 : (1 - (1 - κ * L)) / κ = L := by field_simp; ring
  have e2 : ((1 : ℝ) - 1) / κ = 0 := by simp
  rw [e1, e2] at h2
  exact h2.symm

private theorem integral_reflect (G : ℝ → ℝ) {κ : ℝ} (hκ : 0 < κ) (L : ℝ) :
    ∫ s in (1 - κ * L)..1, G s = κ * ∫ x in (0 : ℝ)..L, G (1 - κ * x) := by
  rw [intervalIntegral.integral_comp_sub_mul _ hκ.ne', mul_zero, sub_zero, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]

/-- The two phases of the layer, `f_i (x) = φ_i' (1 - κ x)`, slope `-κ φ_i'' (1 - κ x)`. -/
def layerOf (P : Fin 2 → Profile) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) (inside : κ * L ≤ 1) :
    LayerProfile L where
  value i x := (P i).slope (1 - κ * x)
  slope i x := -κ * (P i).second (1 - κ * x)
  primitive := by
    intro i x hx
    have hs := reflect_unit hκ inside hx
    have Is := (second_integrable (P i)).mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le zero_le_one]; exact hs))
    have Is1 := (second_integrable (P i)).mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le zero_le_one]; exact hs) right_mem_uIcc)
    have split := intervalIntegral.integral_add_adjacent_intervals Is Is1
    have change := intervalIntegral.integral_comp_sub_mul (fun t => (P i).second t) hκ.ne' 1
      (a := 0) (b := x)
    simp only [mul_zero, sub_zero, smul_eq_mul] at change
    have h0 : (P i).slope (1 - κ * 0) = (P i).slope 1 := by simp
    rw [h0, intervalIntegral.integral_const_mul, change,
      FreeSurfacePrimitive.profile_slope_integral (P i) hs,
      FreeSurfacePrimitive.profile_slope_integral (P i) ⟨zero_le_one, le_rfl⟩, ← split]
    field_simp
    ring
  slope_integrable := fun i => (comp_reflect hκ ((second_integrable (P i)).mono_set
    (uIcc_subset_uIcc (by
      rw [uIcc_of_le zero_le_one]; exact ⟨by linarith, sub_le_self _ (mul_nonneg hκ.le hL)⟩)
      right_mem_uIcc))).const_mul (-κ)
  slope_sq_integrable := fun i => by
    have same : (fun t => (-κ * (P i).second (1 - κ * t)) ^ 2) =
        fun t => κ ^ 2 * (P i).second (1 - κ * t) ^ 2 := by funext t; ring
    rw [same]
    exact (comp_reflect hκ (G := fun s => (P i).second s ^ 2) ((second_sq_integrable (P i)).mono_set
      (uIcc_subset_uIcc (by
        rw [uIcc_of_le zero_le_one]; exact ⟨by linarith, sub_le_self _ (mul_nonneg hκ.le hL)⟩)
        right_mem_uIcc))).const_mul _

private theorem layer_primitive (P : Fin 2 → Profile) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (inside : κ * L ≤ 1) (i : Fin 2) {x : ℝ} (hx : x ∈ Icc 0 L) :
    surfacePrimitive ((layerOf P hκ hL inside).value i) x =
      κ⁻¹ * ((P i).top - (P i).value (1 - κ * x)) := by
  have change := intervalIntegral.integral_comp_sub_mul (fun t => (P i).slope t) hκ.ne' 1
    (a := 0) (b := x)
  simp only [mul_zero, sub_zero, smul_eq_mul] at change
  rw [tail_eq_integral (P i) (reflect_unit hκ inside hx), ← change]
  rfl

private theorem layer_norm_value (P : Fin 2 → Profile) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (inside : κ * L ≤ 1) :
    phaseNorm L (layerOf P hκ hL inside).value ≤ κ⁻¹ * ∑ i, ‖(P i).slopeL2‖ ^ 2 := by
  rw [phaseNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := integral_reflect (fun s => (P i).slope s ^ 2) hκ L
  have mono : ∫ s in (1 - κ * L)..1, (P i).slope s ^ 2 ≤ ‖(P i).slopeL2‖ ^ 2 := by
    rw [FreeSurfacePhysical.slopeL2_sq]
    exact intervalIntegral.integral_mono_interval (by linarith)
      (sub_le_self _ (mul_nonneg hκ.le hL)) le_rfl
      (Filter.Eventually.of_forall fun t => sq_nonneg _)
      (((slope_continuousOn (P i)).pow 2).intervalIntegrable_of_Icc zero_le_one)
  change ∫ x in (0 : ℝ)..L, (P i).slope (1 - κ * x) ^ 2 ≤ _
  rw [h] at mono
  rw [inv_mul_eq_div, le_div_iff₀ hκ]
  linarith

private theorem layer_norm_slope (P : Fin 2 → Profile) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (inside : κ * L ≤ 1) :
    phaseNorm L (layerOf P hκ hL inside).slope ≤ κ * ∑ i, ‖(P i).secondL2‖ ^ 2 := by
  rw [phaseNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := integral_reflect (fun s => (P i).second s ^ 2) hκ L
  have mono : ∫ s in (1 - κ * L)..1, (P i).second s ^ 2 ≤ ‖(P i).secondL2‖ ^ 2 := by
    rw [secondL2_sq]
    exact intervalIntegral.integral_mono_interval (by linarith)
      (sub_le_self _ (mul_nonneg hκ.le hL)) le_rfl
      (Filter.Eventually.of_forall fun t => sq_nonneg _)
      (second_sq_integrable (P i))
  change ∫ x in (0 : ℝ)..L, (-κ * (P i).second (1 - κ * x)) ^ 2 ≤ _
  have same : (fun x => (-κ * (P i).second (1 - κ * x)) ^ 2) =
      fun x => κ ^ 2 * (P i).second (1 - κ * x) ^ 2 := by funext x; ring
  rw [same, intervalIntegral.integral_const_mul]
  rw [h] at mono
  nlinarith

/-- The production on `[1 - κ L, 1]` is `κ² S β (f)` for the layer phases. -/
private theorem layer_shear (P : Fin 2 → Profile) {κ L S : ℝ} {γ g : ℝ → ℝ} (hκ : 0 < κ)
    (hL : 0 ≤ L) (inside : κ * L ≤ 1) (shape : ∀ x ∈ Icc 0 L, g (1 - κ * x) = S * γ x) :
    ∫ s in (1 - κ * L)..1, g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
        (P 0).slope s * ((P 1).top - (P 1).value s)) =
      κ ^ 2 * S * shearPair γ L (layerOf P hκ hL inside).value (layerOf P hκ hL inside).value := by
  rw [integral_reflect _ hκ, shearPair, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hL] at hx
  rw [layer_primitive P hκ hL inside 0 hx, layer_primitive P hκ hL inside 1 hx, shape x hx]
  change κ * (S * γ x * ((P 1).slope (1 - κ * x) * ((P 0).top - (P 0).value (1 - κ * x)) -
    (P 0).slope (1 - κ * x) * ((P 1).top - (P 1).value (1 - κ * x)))) = κ ^ 2 * S * (γ x *
      ((P 1).slope (1 - κ * x) * (κ⁻¹ * ((P 0).top - (P 0).value (1 - κ * x))) -
        (P 0).slope (1 - κ * x) * (κ⁻¹ * ((P 1).top - (P 1).value (1 - κ * x)))))
  field_simp

/-! ### Remote tail and strain -/

private theorem young_pair {G c f0 f1 d0 d1 : ℝ} (positive : 0 < c) :
    |G * (f1 * d0 - f0 * d1)| ≤ c * (f0 ^ 2 + f1 ^ 2) + G ^ 2 * (d0 ^ 2 + d1 ^ 2) / (4 * c) := by
  have upper : c * (f0 ^ 2 + f1 ^ 2) + G ^ 2 * (d0 ^ 2 + d1 ^ 2) / (4 * c) -
      G * (f1 * d0 - f0 * d1) =
        ((2 * c * f1 - G * d0) ^ 2 + (2 * c * f0 + G * d1) ^ 2) / (4 * c) := by
    field_simp
    ring
  have lower : c * (f0 ^ 2 + f1 ^ 2) + G ^ 2 * (d0 ^ 2 + d1 ^ 2) / (4 * c) +
      G * (f1 * d0 - f0 * d1) =
        ((2 * c * f1 + G * d0) ^ 2 + (2 * c * f0 - G * d1) ^ 2) / (4 * c) := by
    field_simp
    ring
  have one : 0 ≤ ((2 * c * f1 - G * d0) ^ 2 + (2 * c * f0 + G * d1) ^ 2) / (4 * c) := by positivity
  have two : 0 ≤ ((2 * c * f1 + G * d0) ^ 2 + (2 * c * f0 - G * d1) ^ 2) / (4 * c) := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Production below the layer, by Young with weight `c` and the suffix bound on the tail. -/
private theorem remote_le (P : Fin 2 → Profile) {g : ℝ → ℝ} {s0 c R : ℝ} (hs0 : s0 ∈ Icc (0 : ℝ) 1)
    (hc : 0 < c) (hg : IntervalIntegrable g volume 0 1)
    (hint : IntervalIntegrable (fun s => (1 - s) * g s ^ 2) volume 0 s0)
    (hR : ∫ s in (0 : ℝ)..s0, (1 - s) * g s ^ 2 ≤ R) :
    |∫ s in (0 : ℝ)..s0, g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
        (P 0).slope s * ((P 1).top - (P 1).value s))| ≤
      (c + R / (4 * c)) * (‖(P 0).slopeL2‖ ^ 2 + ‖(P 1).slopeL2‖ ^ 2) := by
  set Q := ‖(P 0).slopeL2‖ ^ 2 + ‖(P 1).slopeL2‖ ^ 2 with hQ
  have Q0 : 0 ≤ Q := by positivity
  have sub : Icc 0 s0 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hs0.2
  have bracket : ContinuousOn (fun s => (P 1).slope s * ((P 0).top - (P 0).value s) -
      (P 0).slope s * ((P 1).top - (P 1).value s)) (Icc 0 s0) :=
    (((slope_continuousOn (P 1)).mul (continuousOn_const.sub (value_continuousOn (P 0)))).sub
      ((slope_continuousOn (P 0)).mul (continuousOn_const.sub (value_continuousOn (P 1))))).mono sub
  have Wint : IntervalIntegrable (fun s => g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
      (P 0).slope s * ((P 1).top - (P 1).value s))) volume 0 s0 :=
    (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact hs0)))
      |>.mul_continuousOn (by rw [uIcc_of_le hs0.1]; exact bracket)
  have slopes : ContinuousOn (fun s => (P 0).slope s ^ 2 + (P 1).slope s ^ 2) (Icc 0 1) :=
    ((slope_continuousOn (P 0)).pow 2).add ((slope_continuousOn (P 1)).pow 2)
  have Sint : IntervalIntegrable (fun s => (P 0).slope s ^ 2 + (P 1).slope s ^ 2) volume 0 s0 :=
    (slopes.mono sub).intervalIntegrable_of_Icc hs0.1
  have point : ∀ s ∈ Icc 0 s0, |g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
      (P 0).slope s * ((P 1).top - (P 1).value s))| ≤
      c * ((P 0).slope s ^ 2 + (P 1).slope s ^ 2) + Q / (4 * c) * ((1 - s) * g s ^ 2) := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := sub hs
    refine (young_pair hc).trans ?_
    have t0 := tail_sq_le (P 0) hs'
    have t1 := tail_sq_le (P 1) hs'
    have bound : g s ^ 2 * (((P 0).top - (P 0).value s) ^ 2 + ((P 1).top - (P 1).value s) ^ 2) ≤
        g s ^ 2 * ((1 - s) * Q) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [hQ]; linarith
    have h4 : 0 < 4 * c := by positivity
    have : g s ^ 2 * (((P 0).top - (P 0).value s) ^ 2 + ((P 1).top - (P 1).value s) ^ 2) / (4 * c) ≤
        Q / (4 * c) * ((1 - s) * g s ^ 2) := by
      rw [div_le_iff₀ h4, div_mul_eq_mul_div, div_mul_cancel₀ _ h4.ne']
      nlinarith
    linarith
  have total := intervalIntegral.integral_mono_on hs0.1 Wint.abs ((Sint.const_mul c).add
    (hint.const_mul _)) point
  rw [intervalIntegral.integral_add (Sint.const_mul c) (hint.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at total
  have Sle : ∫ s in (0 : ℝ)..s0, (P 0).slope s ^ 2 + (P 1).slope s ^ 2 ≤ Q := by
    have whole : ∫ s in (0 : ℝ)..1, (P 0).slope s ^ 2 + (P 1).slope s ^ 2 = Q := by
      rw [intervalIntegral.integral_add
        (((slope_continuousOn (P 0)).pow 2).intervalIntegrable_of_Icc zero_le_one)
        (((slope_continuousOn (P 1)).pow 2).intervalIntegrable_of_Icc zero_le_one), hQ,
        FreeSurfacePhysical.slopeL2_sq, FreeSurfacePhysical.slopeL2_sq]
    rw [← whole]
    exact intervalIntegral.integral_mono_interval le_rfl hs0.1 hs0.2
      (Filter.Eventually.of_forall fun t => by positivity)
      (slopes.intervalIntegrable_of_Icc zero_le_one)
  have hcR : Q / (4 * c) * (∫ s in (0 : ℝ)..s0, (1 - s) * g s ^ 2) ≤ Q / (4 * c) * R :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  calc _ ≤ ∫ s in (0 : ℝ)..s0, |g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
        (P 0).slope s * ((P 1).top - (P 1).value s))| :=
        intervalIntegral.abs_integral_le_integral_abs hs0.1
    _ ≤ c * Q + Q / (4 * c) * R := by nlinarith
    _ = (c + R / (4 * c)) * Q := by ring

/-- The strain split on one profile. -/
private theorem second_le (P : Profile) {θ c : ℝ} (hθ : 0 < θ) :
    ‖P.secondL2‖ ^ 2 ≤
      (1 + θ) * ‖P.secondL2 + c • P.valueL2‖ ^ 2 + (1 + 1 / θ) * c ^ 2 * ‖P.valueL2‖ ^ 2 := by
  have point : ∀ s, P.second s ^ 2 ≤ (1 + θ) * (P.second s + c * P.value s) ^ 2 +
      (1 + 1 / θ) * c ^ 2 * P.value s ^ 2 := by
    intro s
    have square : (1 + θ) * (P.second s + c * P.value s) ^ 2 + (1 + 1 / θ) * c ^ 2 * P.value s ^ 2 -
        P.second s ^ 2 = (θ * (P.second s + c * P.value s) + c * P.value s) ^ 2 / θ := by
      field_simp
      ring
    have : 0 ≤ (θ * (P.second s + c * P.value s) + c * P.value s) ^ 2 / θ := by positivity
    linarith
  have I1 : IntervalIntegrable (fun s => (P.second s + c * P.value s) ^ 2) volume 0 1 :=
    unit_integrable (P.second_memLp.add (P.value_memLp.const_mul c)).integrable_sq
  have I2 : IntervalIntegrable (fun s => P.value s ^ 2) volume 0 1 :=
    ((value_continuousOn P).pow 2).intervalIntegrable_of_Icc zero_le_one
  rw [secondL2_sq, curvature_sq, FreeSurfacePhysical.valueL2_sq]
  have mono := intervalIntegral.integral_mono_on zero_le_one (second_sq_integrable P)
    ((I1.const_mul (1 + θ)).add (I2.const_mul ((1 + 1 / θ) * c ^ 2))) fun s _ => point s
  rw [intervalIntegral.integral_add (I1.const_mul _) (I2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
  linarith

/-! ### The sharp bound -/

/-- **Sharp drift shear bound.** Two native phases `P` over the drift shear `g`, at one time:
the layer scale `δ` places `x = h (1 - s) / δ ∈ [0, L]` inside the depth (`δ L ≤ h`), where
`g (1 - δ x / h) = S γ (x)` for a continuous shape `γ` with `∫_0^L x γ² ≤ C`. The cell supplies
the pencil bound of `a G - b K ≤ λ M` on `N` hats of `[0, L]` and the tail row
`TailRow λ k a* b c²`, with `|α S| δ ≤ a`, `b δ² ≤ d ν`, `a² C ≤ 4 a*²`, `(L / N)² / 6 ≤ c²`;
the remote functional obeys `α² h² ∫_0^{1 - δ L / h} (1 - s) g² ≤ r²`. Then the production is at
most `d (1 + θ) D + (2 (k + r) + d (1 + 1 / θ) ν q⁴ h²) K`, the shape of `native_shear_le`. -/
theorem sharp_main_le {ρ μ ν α q h θ δ L S a b lam k astar c2 C r d : ℝ} {N : ℕ}
    {γ g : ℝ → ℝ} (P : Fin 2 → Profile)
    (depth : 0 < h) (wave : 0 < q) (density : 0 < ρ) (viscosity : 0 < μ)
    (kinematic : ν = μ / ρ) (split : 0 < θ) (layer : 0 < δ) (hN : 0 < N) (hL : 0 < L)
    (inside : δ * L ≤ h) (shape : ∀ x ∈ Icc 0 L, g (1 - δ / h * x) = S * γ x)
    (hγ : ContinuousOn γ (Icc 0 L)) (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C)
    (hg : IntervalIntegrable g volume 0 1)
    (remote_integrable : IntervalIntegrable (fun s => (1 - s) * g s ^ 2) volume 0 (1 - δ / h * L))
    (remote : α ^ 2 * h ^ 2 * ∫ s in (0 : ℝ)..(1 - δ / h * L), (1 - s) * g s ^ 2 ≤ r ^ 2)
    (hr : 0 < r) (amplitude : |α * S| * δ ≤ a) (penalty : b * δ ^ 2 ≤ d * ν)
    (hstar : 0 < astar) (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) (hc2 : width N L ^ 2 / 6 ≤ c2)
    (finite : PencilBound γ N L a b lam) (tail : TailRow lam k astar b c2) :
    |ρ * α / q ^ 2 * ∫ s in (0 : ℝ)..1, g s *
        inner ℝ (phaseTurn (WithLp.toLp 2 fun i => (P i).slope s))
          (WithLp.toLp 2 fun i => (P i).top - (P i).value s)| ≤
      d * (1 + θ) * ∑ i, (4 * μ / h * ‖(P i).slopeL2‖ ^ 2 +
          μ / (q ^ 2 * h ^ 3) * ‖(P i).secondL2 + (q * h) ^ 2 • (P i).valueL2‖ ^ 2) +
        (2 * (k + r) + d * (1 + 1 / θ) * ν * q ^ 4 * h ^ 2) *
          ∑ i, ρ / 2 * (h * ‖(P i).valueL2‖ ^ 2 + ‖(P i).slopeL2‖ ^ 2 / (q ^ 2 * h)) := by
  -- constants
  have c2pos : 0 < c2 := lt_of_lt_of_le (by have := width_pos hN hL; positivity) hc2
  have b0 : 0 < b := lt_of_le_of_lt (mul_nonneg hstar.le c2pos.le) tail.gap
  have ν0 : 0 < ν := by rw [kinematic]; positivity
  have d0 : 0 < d := by
    have : 0 < d * ν := lt_of_lt_of_le (by positivity) penalty
    exact (pos_iff_pos_of_mul_pos this).mpr ν0
  have k0 : 0 ≤ k := (finite.lam_nonneg hN hL).trans (tail.lam_le c2pos.le)
  have a0 : 0 ≤ a := le_trans (by positivity) amplitude
  set κ := δ / h with hκ
  have κ0 : 0 < κ := div_pos layer depth
  have κL : κ * L ≤ 1 := by rw [hκ, div_mul_eq_mul_div, div_le_one depth]; exact inside
  set s0 := 1 - κ * L with hs0
  have s0mem : s0 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, sub_le_self _ (mul_nonneg κ0.le hL.le)⟩
  set Q := ∑ i, ‖(P i).slopeL2‖ ^ 2 with hQ
  set A := ∑ i, ‖(P i).secondL2‖ ^ 2 with hA
  set V := ∑ i, ‖(P i).valueL2‖ ^ 2 with hV
  set Cv := ∑ i, ‖(P i).secondL2 + (q * h) ^ 2 • (P i).valueL2‖ ^ 2 with hCv
  have Q0 : 0 ≤ Q := by positivity
  have A0 : 0 ≤ A := by positivity
  have V0 : 0 ≤ V := by positivity
  -- the integrand
  set W : ℝ → ℝ := fun s => g s * ((P 1).slope s * ((P 0).top - (P 0).value s) -
    (P 0).slope s * ((P 1).top - (P 1).value s)) with hW
  have integrand : (fun s => g s * inner ℝ (phaseTurn (WithLp.toLp 2 fun i => (P i).slope s))
      (WithLp.toLp 2 fun i => (P i).top - (P i).value s)) = W := by
    funext s
    rw [turn_inner]
  rw [integrand]
  have bracket : ContinuousOn (fun s => (P 1).slope s * ((P 0).top - (P 0).value s) -
      (P 0).slope s * ((P 1).top - (P 1).value s)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((slope_continuousOn (P 1)).mul (continuousOn_const.sub (value_continuousOn (P 0)))).sub
      ((slope_continuousOn (P 0)).mul (continuousOn_const.sub (value_continuousOn (P 1))))
  have Wint : IntervalIntegrable W volume 0 1 := hg.mul_continuousOn bracket
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (Wint.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact s0mem)))
    (Wint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact s0mem) right_mem_uIcc))
  rw [← hsplit, mul_add, layer_shear P κ0 hL.le κL shape]
  set f := layerOf P κ0 hL.le κL
  -- near part through the relaxation
  have relax := scalar_relaxation_of_fe hN hL hγ hC hstar hnorm hc2 finite tail f
  have nv := layer_norm_value P κ0 hL.le κL
  have ns := layer_norm_slope P κ0 hL.le κL
  set β := shearPair γ L f.value f.value
  have near : |ρ * α / q ^ 2 * (κ ^ 2 * S * β)| ≤
      d * μ / (q ^ 2 * h ^ 3) * A + ρ * k / (q ^ 2 * h) * Q := by
    have coef : 0 < ρ * κ ^ 2 / (q ^ 2 * δ) := by positivity
    have e : ρ * α / q ^ 2 * (κ ^ 2 * S * β) = ρ * κ ^ 2 / (q ^ 2 * δ) * (δ * ((α * S) * β)) := by
      field_simp
    have step1 : |δ * ((α * S) * β)| ≤ |a * β| := by
      rw [abs_mul, abs_mul, abs_mul a, abs_of_pos layer, abs_of_nonneg a0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [mul_comm δ |α * S|]) (abs_nonneg β)
    have step2 : |a * β| ≤ b * (κ * A) + k * (κ⁻¹ * Q) :=
      relax.trans (add_le_add (mul_le_mul_of_nonneg_left ns b0.le)
        (mul_le_mul_of_nonneg_left nv k0))
    have step3 : ρ * κ ^ 2 / (q ^ 2 * δ) * (b * (κ * A) + k * (κ⁻¹ * Q)) =
        ρ * (b * δ ^ 2) * A / (q ^ 2 * h ^ 3) + ρ * k / (q ^ 2 * h) * Q := by
      rw [hκ]
      field_simp
    have step4 : ρ * (b * δ ^ 2) * A / (q ^ 2 * h ^ 3) ≤ d * μ / (q ^ 2 * h ^ 3) * A := by
      have : ρ * (b * δ ^ 2) ≤ d * μ := by
        calc ρ * (b * δ ^ 2) ≤ ρ * (d * ν) := mul_le_mul_of_nonneg_left penalty density.le
          _ = d * μ := by rw [kinematic]; field_simp
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this A0) (by positivity)
    rw [e, abs_mul, abs_of_pos coef]
    calc _ ≤ ρ * κ ^ 2 / (q ^ 2 * δ) * (b * (κ * A) + k * (κ⁻¹ * Q)) :=
          mul_le_mul_of_nonneg_left (step1.trans step2) coef.le
      _ ≤ _ := by rw [step3]; linarith
  -- remote part
  have far : |ρ * α / q ^ 2 * ∫ s in (0 : ℝ)..s0, W s| ≤ ρ * r / (q ^ 2 * h) * Q := by
    by_cases hα : α = 0
    · simp only [hα, mul_zero, zero_div, zero_mul, abs_zero]
      positivity
    have hpos : 0 < |α| := abs_pos.mpr hα
    have hc : 0 < r / (2 * |α| * h) := by positivity
    have hR : ∫ s in (0 : ℝ)..s0, (1 - s) * g s ^ 2 ≤ r ^ 2 / (α ^ 2 * h ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_comm (α ^ 2 * h ^ 2) (∫ s in (0 : ℝ)..s0, (1 - s) * g s ^ 2)]
    have bound := remote_le P s0mem hc hg remote_integrable hR
    have hQ2 : ‖(P 0).slopeL2‖ ^ 2 + ‖(P 1).slopeL2‖ ^ 2 = Q := by rw [hQ, Fin.sum_univ_two]
    rw [hQ2] at bound
    have value : ρ * |α| / q ^ 2 * ((r / (2 * |α| * h) + r ^ 2 / (α ^ 2 * h ^ 2) /
        (4 * (r / (2 * |α| * h)))) * Q) = ρ * r / (q ^ 2 * h) * Q := by
      rw [← sq_abs α]
      field_simp
      ring
    rw [abs_mul, abs_div, abs_mul, abs_of_pos density, abs_of_pos (by positivity : (0 : ℝ) < q ^ 2),
      ← value]
    exact mul_le_mul_of_nonneg_left bound (by positivity)
  -- strain
  have strain : A ≤ (1 + θ) * Cv + (1 + 1 / θ) * (q * h) ^ 4 * V := by
    rw [hA, hCv, hV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (second_le (P i) (c := (q * h) ^ 2) split).trans (le_of_eq (by ring))
  have poincare : V ≤ Q / 2 := by
    rw [hV, hQ, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => FreeSurfacePhysical.value_poincare_sq (P i)
  -- assembly
  have hA' := mul_le_mul_of_nonneg_left strain (by positivity : 0 ≤ d * μ / (q ^ 2 * h ^ 3))
  have hV' := mul_le_mul_of_nonneg_left poincare
    (by positivity : 0 ≤ d * (1 + 1 / θ) * μ * q ^ 2 * h)
  have expand : d * μ / (q ^ 2 * h ^ 3) * ((1 + θ) * Cv + (1 + 1 / θ) * (q * h) ^ 4 * V) =
      d * (1 + θ) * (μ / (q ^ 2 * h ^ 3) * Cv) + d * (1 + 1 / θ) * μ * q ^ 2 * h * V := by
    field_simp
  have target : d * (1 + θ) * ∑ i, (4 * μ / h * ‖(P i).slopeL2‖ ^ 2 +
        μ / (q ^ 2 * h ^ 3) * ‖(P i).secondL2 + (q * h) ^ 2 • (P i).valueL2‖ ^ 2) +
      (2 * (k + r) + d * (1 + 1 / θ) * ν * q ^ 4 * h ^ 2) *
        ∑ i, ρ / 2 * (h * ‖(P i).valueL2‖ ^ 2 + ‖(P i).slopeL2‖ ^ 2 / (q ^ 2 * h)) =
      d * (1 + θ) * (4 * μ / h * Q) + d * (1 + θ) * (μ / (q ^ 2 * h ^ 3) * Cv) +
        (2 * (k + r) + d * (1 + 1 / θ) * ν * q ^ 4 * h ^ 2) * (ρ / 2 * h * V) +
        ρ * k / (q ^ 2 * h) * Q + ρ * r / (q ^ 2 * h) * Q +
        d * (1 + 1 / θ) * μ * q ^ 2 * h * (Q / 2) := by
    simp only [hQ, hV, hCv, Fin.sum_univ_two]
    rw [kinematic]
    field_simp
    ring
  have rest1 : 0 ≤ d * (1 + θ) * (4 * μ / h * Q) := by positivity
  have rest2 : 0 ≤ (2 * (k + r) + d * (1 + 1 / θ) * ν * q ^ 4 * h ^ 2) * (ρ / 2 * h * V) := by
    positivity
  rw [target]
  calc _ ≤ |ρ * α / q ^ 2 * ∫ s in (0 : ℝ)..s0, W s| + |ρ * α / q ^ 2 * (κ ^ 2 * S * β)| :=
        abs_add_le _ _
    _ ≤ _ := by linarith only [near, far, hA', hV', expand, rest1, rest2]

/-! ### Tie to the native production

`DriftShearNative` is not imported here. Its `nativeShear ρ α q g P`, `nativeDissipation μ q h`
and `nativeKinetic ρ q h` unfold to the integrals written out in `sharp_main_le`, so at
integration, with the hypotheses of `sharp_main_le` unchanged,

    theorem sharp_native_shear_le :
        |nativeShear ρ α q g P| ≤ d * (1 + θ) * ∑ i, nativeDissipation μ q h (P i) +
          (2 * (k + r) + d * (1 + 1 / θ) * ν * q ^ 4 * h ^ 2) * ∑ i, nativeKinetic ρ q h (P i) :=
      sharp_main_le P depth wave density viscosity kinematic split layer hN hL inside shape hγ hC
        hg remote_integrable remote hr amplitude penalty hstar hnorm hc2 finite tail

replaces `native_shear_le` (`e1 = d`, moment term `α² M / (2 e1 ν)` replaced by `2 (k + r)`). -/

end

end Navier.Semantics.DriftSharpNative
